module

public import DecidingAbstractFreenessFull.CodimensionOne
public import DecidingAbstractFreenessFull.CyclePresentation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# One-Marker Path Presentations and Binary Cubic Specialization

This file formalizes Section 6 ("Paths with one marker") of `the revised full manuscript`
(Proposition 6 and its binary cubic prefix-code specialization) via a unified `(d_tape, 1)`
weight architecture (`d_tape ≥ 1`):
- `d_tape = 1`: general one-marker subalgebras `R ⊆ K⟨X, z⟩` (`filteredHilbertSeries R` with
  reciprocal `1 - s*t - q*t^2 + (a*b)*t^3/(1 - m*t)`).
- `d_tape = 2`, `X = Fin 2`: binary cubic prefix-code specialization `0 ↦ xx, 1 ↦ xy, z ↦ y`
  (`filteredHilbertSeries R_bin` with reciprocal `1 - 2*t^2 - q*t^3 + (a*b)*t^5/(1 - m*t^2)`).
-/

namespace DecidingAbstractFreenessFull

/-! ### 1. Weighted Degree, Filtered Hilbert Series, and Geometric Series -/

section WeightedDegree
open scoped Classical

def wordWt {A : Type*} (g : A → ℕ) (w : List A) : ℕ :=
  (w.map g).sum

@[simp]
lemma wordWt_nil {A : Type*} (g : A → ℕ) : wordWt g [] = 0 := rfl

@[simp]
lemma wordWt_cons {A : Type*} (g : A → ℕ) (a : A) (w : List A) :
    wordWt g (a :: w) = g a + wordWt g w := rfl

@[simp]
lemma wordWt_singleton {A : Type*} (g : A → ℕ) (a : A) :
    wordWt g [a] = g a := by
  simp [wordWt]

lemma wordWt_append {A : Type*} (g : A → ℕ) (u v : List A) :
    wordWt g (u ++ v) = wordWt g u + wordWt g v := by
  simp [wordWt, List.map_append, List.sum_append]

lemma wordWt_one_eq_length {A : Type*} (w : List A) :
    wordWt (fun _ : A => 1) w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wordWt_cons, ih]; omega

lemma length_le_wordWt {A : Type*} {g : A → ℕ} (hg : ∀ a, 0 < g a) (w : List A) :
    w.length ≤ wordWt g w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, wordWt_cons]
    have ha := hg a
    omega

lemma wordWt_eq_zero_iff {A : Type*} {g : A → ℕ} (hg : ∀ a, 0 < g a) (w : List A) :
    wordWt g w = 0 ↔ w = [] := by
  constructor
  · intro h
    have hlen := length_le_wordWt hg w
    rw [h] at hlen
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
  · rintro rfl; rfl

noncomputable def wtDeg {K A : Type*} [CommSemiring K] (wt : List A → ℕ)
    (f : FreeAlgebra K A) : ℕ :=
  (toMA f).coeff.support.sup (fun w : FreeMonoid A => wt (FreeMonoid.toList w))

@[simp]
lemma wtDeg_List_length_eq_polyDeg {K A : Type*} [CommSemiring K] (f : FreeAlgebra K A) :
    wtDeg List.length f = polyDeg f := rfl

lemma wtDeg_congr {K A : Type*} [CommSemiring K] {wt₁ wt₂ : List A → ℕ}
    (h : ∀ w, wt₁ w = wt₂ w) (f : FreeAlgebra K A) :
    wtDeg wt₁ f = wtDeg wt₂ f := by
  unfold wtDeg
  congr 1
  ext w
  exact h (FreeMonoid.toList w)

@[simp]
lemma wtDeg_zero {K A : Type*} [CommSemiring K] (wt : List A → ℕ) :
    wtDeg wt (0 : FreeAlgebra K A) = 0 := by
  simp [wtDeg]

lemma wtDeg_le_iff {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    {f : FreeAlgebra K A} {d : ℕ} :
    wtDeg wt f ≤ d ↔ ∀ w : List A, d < wt w → coeff w f = 0 := by
  unfold wtDeg
  rw [Finset.sup_le_iff]
  constructor
  · intro h w hw
    by_contra hne
    have hmem : FreeMonoid.ofList w ∈ (toMA f).coeff.support :=
      Finsupp.mem_support_iff.mpr hne
    have hle := h (FreeMonoid.ofList w) hmem
    exact Nat.not_le.mpr hw hle
  · intro h w hw
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hw) (h (FreeMonoid.toList w) (Nat.lt_of_not_ge hlt))

lemma coeff_eq_zero_of_wtDeg_lt {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    {f : FreeAlgebra K A} {w : List A} (hw : wtDeg wt f < wt w) : coeff w f = 0 :=
  wtDeg_le_iff.mp le_rfl w hw

lemma wtDeg_algebraMap {K A : Type*} [CommSemiring K] {wt : List A → ℕ} (h0 : wt [] = 0)
    (c : K) : wtDeg wt (algebraMap K (FreeAlgebra K A) c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [wtDeg_le_iff]
  intro w hw
  rw [coeff_algebraMap]
  split_ifs with hnil
  · subst hnil; omega
  · rfl

@[simp]
lemma wtDeg_one {K A : Type*} [CommSemiring K] {wt : List A → ℕ} (h0 : wt [] = 0) :
    wtDeg wt (1 : FreeAlgebra K A) = 0 := by
  change wtDeg wt (algebraMap K (FreeAlgebra K A) 1) = 0
  exact wtDeg_algebraMap h0 1

lemma wtDeg_ι_le {K A : Type*} [CommSemiring K] (wt : List A → ℕ) (a : A) :
    wtDeg wt (FreeAlgebra.ι K a) ≤ wt [a] := by
  rw [wtDeg_le_iff]
  intro w hw
  rw [coeff_ι]
  split_ifs with h
  · subst h; omega
  · rfl

lemma wtDeg_evalWord_le {K A : Type*} [CommSemiring K] (wt : List A → ℕ) (w : List A) :
    wtDeg wt (evalWord (K := K) w) ≤ wt w := by
  rw [wtDeg_le_iff]
  intro u hu
  rw [coeff_evalWord]
  split_ifs with h
  · subst h; omega
  · rfl

lemma wtDeg_evalWord {K A : Type*} [Field K] (wt : List A → ℕ) (w : List A) :
    wtDeg wt (evalWord (K := K) w) = wt w := by
  apply le_antisymm (wtDeg_evalWord_le wt w)
  by_contra hlt
  have h0 := coeff_eq_zero_of_wtDeg_lt (wt := wt) (f := evalWord (K := K) w) (w := w)
    (Nat.lt_of_not_ge hlt)
  rw [coeff_evalWord_self] at h0
  exact one_ne_zero h0

lemma wtDeg_add_le {K A : Type*} [CommSemiring K] (wt : List A → ℕ)
    (f g : FreeAlgebra K A) :
    wtDeg wt (f + g) ≤ max (wtDeg wt f) (wtDeg wt g) := by
  rw [wtDeg_le_iff]
  intro w hw
  rw [coeff_add, coeff_eq_zero_of_wtDeg_lt (lt_of_le_of_lt (le_max_left _ _) hw),
    coeff_eq_zero_of_wtDeg_lt (lt_of_le_of_lt (le_max_right _ _) hw), add_zero]

lemma wtDeg_neg {K A : Type*} [CommRing K] (wt : List A → ℕ) (f : FreeAlgebra K A) :
    wtDeg wt (-f) = wtDeg wt f := by
  unfold wtDeg
  congr 1
  ext w
  simp [Finsupp.mem_support_iff]

lemma wtDeg_sub_le {K A : Type*} [CommRing K] (wt : List A → ℕ)
    (f g : FreeAlgebra K A) :
    wtDeg wt (f - g) ≤ max (wtDeg wt f) (wtDeg wt g) := by
  rw [sub_eq_add_neg]
  simpa [wtDeg_neg] using wtDeg_add_le wt f (-g)

lemma wtDeg_smul_le {K A : Type*} [CommSemiring K] (wt : List A → ℕ)
    (c : K) (f : FreeAlgebra K A) :
    wtDeg wt (c • f) ≤ wtDeg wt f := by
  rw [wtDeg_le_iff]
  intro w hw
  rw [coeff_smul, coeff_eq_zero_of_wtDeg_lt hw, mul_zero]

lemma wtDeg_sum_le {K A ι : Type*} [CommSemiring K] (wt : List A → ℕ)
    (s : Finset ι) (f : ι → FreeAlgebra K A) (d : ℕ)
    (h : ∀ i ∈ s, wtDeg wt (f i) ≤ d) :
    wtDeg wt (∑ i ∈ s, f i) ≤ d := by
  rw [wtDeg_le_iff]
  intro w hw
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi =>
    coeff_eq_zero_of_wtDeg_lt (lt_of_le_of_lt (h i hi) hw)

lemma wtDeg_mul_le {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    (hadd : ∀ u v : List A, wt (u ++ v) = wt u + wt v)
    (f g : FreeAlgebra K A) :
    wtDeg wt (f * g) ≤ wtDeg wt f + wtDeg wt g := by
  rw [wtDeg_le_iff]
  intro w hw
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlen : wt (w.take i) + wt (w.drop i) = wt w := by
    rw [← hadd, List.take_append_drop]
  by_cases h1 : wtDeg wt f < wt (w.take i)
  · rw [coeff_eq_zero_of_wtDeg_lt h1, zero_mul]
  · have h2 : wtDeg wt g < wt (w.drop i) := by omega
    rw [coeff_eq_zero_of_wtDeg_lt h2, mul_zero]

lemma exists_word_wt_eq_wtDeg {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    {f : FreeAlgebra K A} (hf : f ≠ 0) :
    ∃ w : List A, wt w = wtDeg wt f ∧ coeff w f ≠ 0 := by
  have hne : (toMA f).coeff.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hf
    apply ext_coeff
    intro w
    rw [coeff_zero]
    by_contra hnz
    have hm : FreeMonoid.ofList w ∈ (toMA f).coeff.support := Finsupp.mem_support_iff.mpr hnz
    rw [h] at hm
    simp at hm
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (toMA f).coeff.support
    (fun u => wt (FreeMonoid.toList u)) hne
  refine ⟨FreeMonoid.toList w, ?_, ?_⟩
  · apply le_antisymm
    · exact Finset.le_sup (f := fun u : FreeMonoid A => wt (FreeMonoid.toList u)) hw
    · exact Finset.sup_le fun u hu => hmax u hu
  · exact Finsupp.mem_support_iff.mp hw

noncomputable abbrev wtPart {K A : Type*} [CommSemiring K] (wt : List A → ℕ) (d : ℕ) :
    FreeAlgebra K A →ₗ[K] FreeAlgebra K A :=
  gradeProj wt d

lemma wtPart_eq_zero_of_lt {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    {f : FreeAlgebra K A} {d : ℕ} (hd : wtDeg wt f < d) :
    wtPart wt d f = 0 := by
  apply ext_coeff
  intro w
  rw [coeff_gradeProj, coeff_zero]
  split_ifs with hw
  · exact coeff_eq_zero_of_wtDeg_lt (hw ▸ hd)
  · rfl

lemma wtPart_ne_zero_of_ne_zero {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    {f : FreeAlgebra K A} (hf : f ≠ 0) :
    wtPart wt (wtDeg wt f) f ≠ 0 := by
  obtain ⟨w, hw, hnz⟩ := exists_word_wt_eq_wtDeg hf
  intro h0
  have := congrArg (coeff w) h0
  rw [coeff_gradeProj, ite_eq_left hw, coeff_zero] at this
  exact hnz this

lemma wtPart_mul_top {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    (hadd : ∀ u v : List A, wt (u ++ v) = wt u + wt v)
    {a b : ℕ} {f g : FreeAlgebra K A}
    (hf : wtDeg wt f ≤ a) (hg : wtDeg wt g ≤ b) :
    wtPart wt (a + b) (f * g) = wtPart wt a f * wtPart wt b g := by
  apply ext_coeff
  intro w
  rw [coeff_gradeProj, coeff_mul, coeff_mul]
  by_cases hw : wt w = a + b
  · rw [ite_eq_left hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_gradeProj, coeff_gradeProj]
    have hsplit : wt (w.take i) + wt (w.drop i) = a + b := by
      rw [← hadd, List.take_append_drop, hw]
    by_cases h1 : wt (w.take i) = a
    · have h2 : wt (w.drop i) = b := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · by_cases h1_gt : a < wt (w.take i)
      · have hc : coeff (w.take i) f = 0 := coeff_eq_zero_of_wtDeg_lt (lt_of_le_of_lt hf h1_gt)
        rw [hc, zero_mul, ite_eq_right h1, zero_mul]
      · have h2_gt : b < wt (w.drop i) := by omega
        have hc : coeff (w.drop i) g = 0 := coeff_eq_zero_of_wtDeg_lt (lt_of_le_of_lt hg h2_gt)
        rw [hc, mul_zero]
        split_ifs <;> simp
  · rw [ite_eq_right hw]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_gradeProj, coeff_gradeProj]
    split_ifs with h1 h2
    · exfalso
      apply hw
      rw [← List.take_append_drop i w, hadd, h1, h2]
    · simp
    · simp
    · simp

lemma sum_wtPart {K A : Type*} [CommSemiring K] (wt : List A → ℕ)
    (f : FreeAlgebra K A) :
    ∑ d ∈ Finset.range (wtDeg wt f + 1), wtPart wt d f = f := by
  apply ext_coeff
  intro w
  rw [coeff_sum]
  by_cases hw : wt w ≤ wtDeg wt f
  · have hmem : wt w ∈ Finset.range (wtDeg wt f + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hw)
    rw [Finset.sum_eq_single (wt w)]
    · simp [coeff_gradeProj]
    · intro d _ hne
      simp [coeff_gradeProj, Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  · have hgt : wtDeg wt f < wt w := Nat.lt_of_not_ge hw
    rw [coeff_eq_zero_of_wtDeg_lt hgt]
    apply Finset.sum_eq_zero
    intro d _
    rw [coeff_gradeProj]
    split_ifs
    · exact coeff_eq_zero_of_wtDeg_lt hgt
    · rfl

lemma wtDeg_sub_wtPart_lt {K A : Type*} [CommRing K] {wt : List A → ℕ}
    {f : FreeAlgebra K A} {n : ℕ} (hn : 0 < n) (hf : wtDeg wt f ≤ n) :
    wtDeg wt (f - wtPart wt n f) < n := by
  refine Nat.lt_of_le_pred hn ?_
  rw [wtDeg_le_iff, Nat.pred_eq_sub_one]
  intro w hw
  rw [coeff_sub, coeff_gradeProj]
  by_cases hwn : wt w = n
  · rw [ite_eq_left hwn, sub_self]
  · have hgt : n < wt w := by omega
    rw [ite_eq_right hwn, sub_zero]
    exact coeff_eq_zero_of_wtDeg_lt (lt_of_le_of_lt hf hgt)

def wtFilteredSubmodule {K A : Type*} [Field K] (wt : List A → ℕ)
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) : Submodule K R where
  carrier := { r : R | wtDeg wt r.1 ≤ n }
  zero_mem' := by simp
  add_mem' {a b} ha hb := (wtDeg_add_le wt a.1 b.1).trans (max_le ha hb)
  smul_mem' c {a} ha := (wtDeg_smul_le wt c a.1).trans ha

@[simp]
lemma mem_wtFilteredSubmodule_iff {K A : Type*} [Field K] (wt : List A → ℕ)
    (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) (r : R) :
    r ∈ wtFilteredSubmodule wt R n ↔ wtDeg wt r.1 ≤ n :=
  Iff.rfl

lemma wtFilteredSubmodule_mono {K A : Type*} [Field K] (wt : List A → ℕ)
    (R : Subalgebra K (FreeAlgebra K A)) {m n : ℕ} (hmn : m ≤ n) :
    wtFilteredSubmodule wt R m ≤ wtFilteredSubmodule wt R n :=
  fun _ hr => le_trans hr hmn

noncomputable def wtFilteredHilbertCoeff {K A : Type*} [Field K]
    (wt : List A → ℕ) (R : Subalgebra K (FreeAlgebra K A)) : ℕ → ℕ
  | 0 => Module.finrank K (wtFilteredSubmodule wt R 0)
  | n + 1 => Module.finrank K (wtFilteredSubmodule wt R (n + 1)) -
      Module.finrank K (wtFilteredSubmodule wt R n)

noncomputable def wtFilteredHilbertSeries {K A : Type*} [Field K]
    (wt : List A → ℕ) (R : Subalgebra K (FreeAlgebra K A)) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (wtFilteredHilbertCoeff wt R n : ℚ))

@[simp]
lemma coeff_wtFilteredHilbertSeries {K A : Type*} [Field K]
    (wt : List A → ℕ) (R : Subalgebra K (FreeAlgebra K A)) (n : ℕ) :
    PowerSeries.coeff n (wtFilteredHilbertSeries wt R) = (wtFilteredHilbertCoeff wt R n : ℚ) := by
  simp [wtFilteredHilbertSeries]

lemma wtFilteredHilbertSeries_length_eq {K A : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) :
    wtFilteredHilbertSeries List.length R = filteredHilbertSeries R := rfl

lemma wtFilteredHilbertSeries_congr {K A : Type*} [Field K]
    {wt₁ wt₂ : List A → ℕ} (h : ∀ w, wt₁ w = wt₂ w)
    (R : Subalgebra K (FreeAlgebra K A)) :
    wtFilteredHilbertSeries wt₁ R = wtFilteredHilbertSeries wt₂ R := by
  have hsub : ∀ n, wtFilteredSubmodule wt₁ R n = wtFilteredSubmodule wt₂ R n := fun n => by
    ext r
    simp only [mem_wtFilteredSubmodule_iff, wtDeg_congr h]
  apply PowerSeries.ext
  intro n
  rw [coeff_wtFilteredHilbertSeries, coeff_wtFilteredHilbertSeries]
  cases n with
  | zero => simp [wtFilteredHilbertCoeff]; rw [hsub 0]
  | succ n => simp [wtFilteredHilbertCoeff]; rw [hsub (n + 1), hsub n]

noncomputable def geomSeries (m d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if n % d = 0 then (m : ℚ) ^ (n / d) else 0)

@[simp]
lemma coeff_geomSeries (m d n : ℕ) :
    PowerSeries.coeff n (geomSeries m d) = if n % d = 0 then (m : ℚ) ^ (n / d) else 0 := by
  simp [geomSeries]

lemma geomSeries_one (m : ℕ) :
    geomSeries m 1 = PowerSeries.mk (fun k => (m : ℚ) ^ k) := by
  apply PowerSeries.ext
  intro k
  simp [Nat.mod_one]

lemma geomSeries_two (m : ℕ) :
    geomSeries m 2 = PowerSeries.mk (fun k => if k % 2 = 0 then (m : ℚ) ^ (k / 2) else 0) :=
  rfl

lemma geomSeries_mul_one_sub (m d : ℕ) (hd : 0 < d) :
    geomSeries m d * (1 - (m : PowerSeries ℚ) * PowerSeries.X ^ d) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, coeff_geomSeries]
  have hmul : PowerSeries.coeff n (geomSeries m d * ((m : PowerSeries ℚ) * PowerSeries.X ^ d)) =
      if d ≤ n then
        if (n - d) % d = 0 then (m : ℚ) ^ ((n - d) / d) * (m : ℚ) else 0
      else 0 := by
    have hcomm : geomSeries m d * ((m : PowerSeries ℚ) * PowerSeries.X ^ d) =
        (PowerSeries.C (m : ℚ) * geomSeries m d) * PowerSeries.X ^ d := by
      rw [← map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ) m]
      ring
    rw [hcomm, PowerSeries.coeff_mul_X_pow']
    split_ifs with hle hdiv
    · rw [PowerSeries.coeff_C_mul, coeff_geomSeries, ite_eq_left hdiv]; ring
    · rw [PowerSeries.coeff_C_mul, coeff_geomSeries, ite_eq_right hdiv, mul_zero]
    · rfl
  rw [hmul]
  by_cases hn0 : n = 0
  · subst hn0
    have hlt : ¬ d ≤ 0 := by omega
    simp [hlt]
  · rw [ite_eq_right hn0]
    by_cases hdn : d ≤ n
    · rw [ite_eq_left hdn]
      have hmod : (n - d) % d = n % d := by
        have h1 : n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
        conv_rhs => rw [h1]
        simp [Nat.add_mod_right]
      rw [hmod]
      split_ifs with hdiv
      · have hdiv_sub : n / d = (n - d) / d + 1 := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
          have hq_pos : 0 < q := by
            by_contra hq0
            have hq_eq : q = 0 := by omega
            subst hq_eq
            simp at hq
            exact hn0 hq
          have hnd : n - d = d * (q - 1) := by
            rw [hq]
            cases q with
            | zero => omega
            | succ q' => simp [Nat.mul_succ]
          have h1 : n / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
          have h2 : (n - d) / d = q - 1 := by rw [hnd, Nat.mul_div_cancel_left _ hd]
          omega
        rw [hdiv_sub, pow_succ, sub_self]
      · simp
    · rw [ite_eq_right hdn]
      have hmod : n % d ≠ 0 := by
        intro h0
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
        cases q with
        | zero => simp at hq; exact hn0 hq
        | succ q' =>
          have : d ≤ n := by rw [hq, Nat.mul_succ]; omega
          exact hdn this
      simp [hmod]

end WeightedDegree

/-! ### 2. One-Marker Subalgebra, Adapted Pure/Mixed Bases, and Affine Translation -/

section OneMarkerSetup
open scoped Classical

def markerZ (K X : Type*) [CommSemiring K] : FreeAlgebra K (X ⊕ Unit) :=
  FreeAlgebra.ι K (Sum.inr ())

noncomputable def embedTape {K X : Type*} [CommSemiring K] :
    FreeAlgebra K X →ₐ[K] FreeAlgebra K (X ⊕ Unit) :=
  FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x))

@[simp]
lemma embedTape_ι {K X : Type*} [CommSemiring K] (x : X) :
    embedTape (K := K) (FreeAlgebra.ι K x) = FreeAlgebra.ι K (Sum.inl x) :=
  FreeAlgebra.lift_ι_apply _ _

lemma embedTape_evalWord {K X : Type*} [CommSemiring K] (w : List X) :
    embedTape (K := K) (evalWord w) = evalWord (w.map Sum.inl) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons x w ih => simp [evalWord_cons, ih]

lemma embedTape_injective {K X : Type*} [CommSemiring K] :
    Function.Injective (embedTape (K := K) (X := X)) := by
  let proj : FreeAlgebra K (X ⊕ Unit) →ₐ[K] FreeAlgebra K X :=
    FreeAlgebra.lift K (Sum.elim (FreeAlgebra.ι K) (fun _ => 0))
  have hcomp : proj.comp (embedTape (K := K) (X := X)) = AlgHom.id K (FreeAlgebra K X) := by
    ext x
    simp [proj, embedTape]
  intro f g h
  have := congrArg proj h
  change (proj.comp embedTape) f = (proj.comp embedTape) g at this
  rwa [hcomp] at this

lemma coeff_embedTape {K X : Type*} [CommSemiring K] (w : List X) (f : FreeAlgebra K X) :
    coeff (w.map Sum.inl : List (X ⊕ Unit)) (embedTape f) = coeff w f := by
  conv_lhs => rw [← sum_coeff_evalWord f, map_sum, coeff_sum]
  conv_rhs => rw [← sum_coeff_evalWord f, coeff_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, coeff_smul, coeff_smul, embedTape_evalWord, coeff_evalWord, coeff_evalWord]
  have hinj : (FreeMonoid.toList u).map (Sum.inl : X → X ⊕ Unit) = w.map Sum.inl ↔
      FreeMonoid.toList u = w :=
    List.map_injective_iff.mpr Sum.inl_injective |>.eq_iff
  by_cases h : FreeMonoid.toList u = w
  · rw [ite_eq_left (hinj.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hinj.mp h), ite_eq_right h]

lemma coeff_embedTape_eq_zero_of_inrCount_pos {K X : Type*} [CommSemiring K]
    {w : List (X ⊕ Unit)} (hw : 0 < inrCount w) (f : FreeAlgebra K X) :
    coeff w (embedTape f) = 0 := by
  have hm0 : gradeProj inrCount 0 (embedTape f) = embedTape f := by
    rw [gradeProj_algHom (degX := fun _ : List X => 0) rfl (fun _ _ => rfl)
      rfl inrCount_append _ (fun x => by
        rw [embedTape_ι]
        exact gradeProj_eq_self_of_forall fun u hu => by
          rw [coeff_ι] at hu
          split_ifs at hu with h
          · subst h; rfl
          · exact absurd rfl hu)]
    congr 1
    exact gradeProj_eq_self_of_forall fun _ _ => rfl
  have := congrArg (coeff w) hm0
  rw [coeff_gradeProj, ite_eq_right (by omega)] at this
  exact this.symm

def leftMarkerSpace (K X : Type*) [Field K] :
    Submodule K (FreeAlgebra K (X ⊕ Unit)) :=
  Submodule.span K (Set.range (fun x : X => FreeAlgebra.ι K (Sum.inl x) * markerZ K X))

def rightMarkerSpace (K X : Type*) [Field K] :
    Submodule K (FreeAlgebra K (X ⊕ Unit)) :=
  Submodule.span K (Set.range (fun x : X => markerZ K X * FreeAlgebra.ι K (Sum.inl x)))

noncomputable def oneMarkerSubalgebra {K X : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K) :
    Subalgebra K (FreeAlgebra K (X ⊕ Unit)) :=
  Algebra.adjoin K
    (Set.range (fun x : X => FreeAlgebra.ι K (Sum.inl x)) ∪
     Set.range (fun w : W => w.1 + lam w • markerZ K X))

lemma oneMarkerSubalgebra_eq_adjoin_basis {K X ι : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K)
    (bW : Module.Basis ι K W) :
    oneMarkerSubalgebra W lam =
      Algebra.adjoin K
        (Set.range (fun x : X => FreeAlgebra.ι K (Sum.inl x)) ∪
         Set.range (fun j : ι => (bW j).1 + lam (bW j) • markerZ K X)) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro y (⟨x, rfl⟩ | ⟨w, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)
    · have hw : w = ∑ j ∈ (bW.repr w).support, bW.repr w j • bW j := by
        have h1 := (bW.linearCombination_repr w).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      have hy : w.1 + lam w • markerZ K X =
          ∑ j ∈ (bW.repr w).support,
            bW.repr w j • ((bW j).1 + lam (bW j) • markerZ K X) := by
        conv_lhs => rw [hw]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
          smul_eq_mul, Finset.sum_smul, smul_add, smul_smul]
        rw [Finset.sum_add_distrib]
      dsimp only
      rw [hy]
      refine Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ ?_ _
      exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro y (⟨x, rfl⟩ | ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨bW j, rfl⟩)

noncomputable def oneMarkerDisplayedEval {K X ι : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K)
    (bW : Module.Basis ι K W) :
    FreeAlgebra K (X ⊕ ι) →ₐ[K] oneMarkerSubalgebra W lam :=
  FreeAlgebra.lift K (fun g => match g with
    | Sum.inl x => ⟨FreeAlgebra.ι K (Sum.inl x),
        Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
    | Sum.inr j => ⟨(bW j).1 + lam (bW j) • markerZ K X,
        Algebra.subset_adjoin (Or.inr ⟨bW j, rfl⟩)⟩)

lemma oneMarkerDisplayedEval_surjective {K X ι : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K)
    (bW : Module.Basis ι K W) :
    Function.Surjective (oneMarkerDisplayedEval W lam bW) := by
  rintro ⟨r, hr⟩
  rw [oneMarkerSubalgebra_eq_adjoin_basis W lam bW] at hr
  have hmem : ∀ y, y ∈ Algebra.adjoin K
      (Set.range (fun x : X => FreeAlgebra.ι K (Sum.inl x)) ∪
       Set.range (fun j : ι => (bW j).1 + lam (bW j) • markerZ K X)) →
      ∃ z : FreeAlgebra K (X ⊕ ι), (oneMarkerDisplayedEval W lam bW z).1 = y := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ (⟨x, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨FreeAlgebra.ι K (Sum.inl x), by simp [oneMarkerDisplayedEval]⟩
      · exact ⟨FreeAlgebra.ι K (Sum.inr j), by simp [oneMarkerDisplayedEval]⟩
    · intro c
      exact ⟨algebraMap K _ c, by simp [AlgHom.commutes]⟩
    · rintro _ _ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      exact ⟨z₁ + z₂, by simp [map_add, hz₁, hz₂]⟩
    · rintro _ _ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      exact ⟨z₁ * z₂, by simp [map_mul, hz₁, hz₂]⟩
  obtain ⟨z, hz⟩ := hmem r hr
  exact ⟨z, Subtype.ext hz⟩

noncomputable def tapeVec {K X : Type*} [Field K] [Fintype X] :
    (X → K) →ₗ[K] FreeAlgebra K X where
  toFun v := ∑ x : X, v x • FreeAlgebra.ι K x
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

@[simp]
lemma coeff_tapeVec_singleton {K X : Type*} [Field K] [Fintype X] (v : X → K) (x : X) :
    coeff [x] (tapeVec v) = v x := by
  simp only [tapeVec, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_smul, coeff_ι]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hne
    simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ x) hnot

lemma tapeVec_pi_single {K X : Type*} [Field K] [Fintype X] [DecidableEq X] (x : X) :
    tapeVec (Pi.single x (1 : K)) = FreeAlgebra.ι K x := by
  dsimp only [tapeVec, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hnot; exact absurd (Finset.mem_univ x) hnot

lemma polyDeg_tapeVec_le {K X : Type*} [Field K] [Fintype X] (v : X → K) :
    polyDeg (tapeVec v) ≤ 1 := by
  dsimp only [tapeVec, LinearMap.coe_mk, AddHom.coe_mk]
  refine polyDeg_sum_le _ _ 1 fun x _ => ?_
  exact (polyDeg_smul_le _ _).trans (polyDeg_ι_le x)

noncomputable def mkLeft {K X : Type*} [Field K] [Fintype X] :
    (X → K) →ₗ[K] FreeAlgebra K (X ⊕ Unit) where
  toFun v := embedTape (tapeVec v) * markerZ K X
  map_add' u v := by simp [map_add, add_mul]
  map_smul' c v := by simp [map_smul]

noncomputable def mkRight {K X : Type*} [Field K] [Fintype X] :
    (X → K) →ₗ[K] FreeAlgebra K (X ⊕ Unit) where
  toFun v := markerZ K X * embedTape (tapeVec v)
  map_add' u v := by simp [map_add, mul_add]
  map_smul' c v := by simp [map_smul]

noncomputable def projLeft {K X : Type*} [Field K] :
    FreeAlgebra K (X ⊕ Unit) →ₗ[K] (X → K) where
  toFun f x := coeff [Sum.inl x, Sum.inr ()] f
  map_add' f g := by ext x; simp [coeff_add]
  map_smul' c f := by ext x; simp [coeff_smul]

noncomputable def projRight {K X : Type*} [Field K] :
    FreeAlgebra K (X ⊕ Unit) →ₗ[K] (X → K) where
  toFun f x := coeff [Sum.inr (), Sum.inl x] f
  map_add' f g := by ext x; simp [coeff_add]
  map_smul' c f := by ext x; simp [coeff_smul]

lemma mkLeft_mem_leftMarkerSpace {K X : Type*} [Field K] [Fintype X] (v : X → K) :
    mkLeft v ∈ leftMarkerSpace K X := by
  change embedTape (tapeVec v) * markerZ K X ∈ leftMarkerSpace K X
  change embedTape (∑ x : X, v x • FreeAlgebra.ι K x) * markerZ K X ∈ leftMarkerSpace K X
  rw [map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [map_smul, embedTape_ι, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

lemma mkRight_mem_rightMarkerSpace {K X : Type*} [Field K] [Fintype X] (v : X → K) :
    mkRight v ∈ rightMarkerSpace K X := by
  change markerZ K X * embedTape (tapeVec v) ∈ rightMarkerSpace K X
  change markerZ K X * embedTape (∑ x : X, v x • FreeAlgebra.ι K x) ∈ rightMarkerSpace K X
  rw [map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [map_smul, embedTape_ι, mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

@[simp]
lemma projLeft_mkLeft {K X : Type*} [Field K] [Fintype X] (v : X → K) :
    projLeft (mkLeft v) = v := by
  ext x
  dsimp only [projLeft, mkLeft, LinearMap.coe_mk, AddHom.coe_mk]
  rw [coeff_mul]
  rw [Finset.sum_eq_single 1]
  · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      markerZ, coeff_ι, ↓reduceIte, mul_one]
    have h1 : ([Sum.inl x] : List (X ⊕ Unit)) = [x].map Sum.inl := rfl
    rw [h1, coeff_embedTape, coeff_tapeVec_singleton]
  · intro i hi hne
    have hi_le : i ≤ ([Sum.inl x, Sum.inr ()] : List (X ⊕ Unit)).length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases i with _ | _ | _ | i
    · simp [markerZ, coeff_ι]
    · exact absurd rfl hne
    · have h0 : coeff [Sum.inl x, Sum.inr ()] (embedTape (tapeVec v)) = 0 :=
        coeff_embedTape_eq_zero_of_inrCount_pos (by simp) _
      simp [h0]
    · simp at hi_le
  · intro hnot; exact absurd (Finset.mem_range.mpr (by simp)) hnot

@[simp]
lemma projRight_mkLeft {K X : Type*} [Field K] [Fintype X] (v : X → K) :
    projRight (mkLeft v) = 0 := by
  ext x
  dsimp only [projRight, mkLeft, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ ([Sum.inr (), Sum.inl x] : List (X ⊕ Unit)).length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases i with _ | _ | _ | i
  · simp [markerZ, coeff_ι]
  · have h0 : coeff ([Sum.inr ()] : List (X ⊕ Unit)) (embedTape (tapeVec v)) = 0 :=
      coeff_embedTape_eq_zero_of_inrCount_pos (by simp) _
    simp [h0]
  · have h0 : coeff ([Sum.inr (), Sum.inl x] : List (X ⊕ Unit)) (embedTape (tapeVec v)) = 0 :=
      coeff_embedTape_eq_zero_of_inrCount_pos (by simp) _
    simp [h0]
  · simp at hi_le

@[simp]
lemma projRight_mkRight {K X : Type*} [Field K] [Fintype X] (v : X → K) :
    projRight (mkRight v) = v := by
  ext x
  dsimp only [projRight, mkRight, LinearMap.coe_mk, AddHom.coe_mk]
  rw [coeff_mul]
  rw [Finset.sum_eq_single 1]
  · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      markerZ, coeff_ι, ↓reduceIte, one_mul]
    have h1 : ([Sum.inl x] : List (X ⊕ Unit)) = [x].map Sum.inl := rfl
    rw [h1, coeff_embedTape, coeff_tapeVec_singleton]
  · intro i hi hne
    have hi_le : i ≤ ([Sum.inr (), Sum.inl x] : List (X ⊕ Unit)).length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases i with _ | _ | _ | i
    · simp [markerZ, coeff_ι]
    · exact absurd rfl hne
    · simp [markerZ, coeff_ι]
    · simp at hi_le
  · intro hnot; exact absurd (Finset.mem_range.mpr (by simp)) hnot

@[simp]
lemma projLeft_mkRight {K X : Type*} [Field K] [Fintype X] (v : X → K) :
    projLeft (mkRight v) = 0 := by
  ext x
  dsimp only [projLeft, mkRight, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ ([Sum.inl x, Sum.inr ()] : List (X ⊕ Unit)).length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases i with _ | _ | _ | i
  · simp [markerZ, coeff_ι]
  · simp [markerZ, coeff_ι]
  · simp [markerZ, coeff_ι]
  · simp at hi_le

lemma eq_mkLeft_of_mem_leftMarkerSpace {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {y : FreeAlgebra K (X ⊕ Unit)} (hy : y ∈ leftMarkerSpace K X) :
    y = mkLeft (projLeft y) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, rfl⟩
    dsimp only
    have hx : FreeAlgebra.ι K (Sum.inl x) * markerZ K X = mkLeft (Pi.single x 1) := by
      dsimp only [mkLeft, LinearMap.coe_mk, AddHom.coe_mk]
      rw [tapeVec_pi_single, embedTape_ι]
    rw [hx, projLeft_mkLeft]
  · simp
  · intro a b _ _ iha ihb
    rw [map_add, map_add, ← iha, ← ihb]
  · intro c a _ ih
    rw [map_smul, map_smul, ← ih]

lemma eq_mkRight_of_mem_rightMarkerSpace {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {y : FreeAlgebra K (X ⊕ Unit)} (hy : y ∈ rightMarkerSpace K X) :
    y = mkRight (projRight y) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, rfl⟩
    dsimp only
    have hx : markerZ K X * FreeAlgebra.ι K (Sum.inl x) = mkRight (Pi.single x 1) := by
      dsimp only [mkRight, LinearMap.coe_mk, AddHom.coe_mk]
      rw [tapeVec_pi_single, embedTape_ι]
    rw [hx, projRight_mkRight]
  · simp
  · intro a b _ _ iha ihb
    rw [map_add, map_add, ← iha, ← ihb]
  · intro c a _ ih
    rw [map_smul, map_smul, ← ih]

lemma eq_mkLeft_add_mkRight_of_mem_sup {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {y : FreeAlgebra K (X ⊕ Unit)} (hy : y ∈ leftMarkerSpace K X ⊔ rightMarkerSpace K X) :
    y = mkLeft (projLeft y) + mkRight (projRight y) := by
  rcases Submodule.mem_sup.mp hy with ⟨yL, hyL, yR, hyR, rfl⟩
  have hL := eq_mkLeft_of_mem_leftMarkerSpace hyL
  have hR := eq_mkRight_of_mem_rightMarkerSpace hyR
  conv_lhs => rw [hL, hR]
  conv_rhs => rw [hL, hR]
  simp only [map_add, projLeft_mkLeft, projLeft_mkRight, add_zero, projRight_mkLeft,
    projRight_mkRight, zero_add]

lemma leftMarkerSpace_inf_rightMarkerSpace {K X : Type*} [Field K] [Fintype X] [DecidableEq X] :
    leftMarkerSpace K X ⊓ rightMarkerSpace K X = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  have hL := eq_mkLeft_of_mem_leftMarkerSpace hy.1
  have hR := eq_mkRight_of_mem_rightMarkerSpace hy.2
  have h0 : projLeft y = 0 := by
    conv_lhs => rw [hR]
    exact projLeft_mkRight _
  rw [hL, h0, map_zero]

lemma mem_leftMarkerSpace_of_mem_sup_of_projRight_eq_zero {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {y : FreeAlgebra K (X ⊕ Unit)}
    (hy : y ∈ leftMarkerSpace K X ⊔ rightMarkerSpace K X) (h0 : projRight y = 0) :
    y ∈ leftMarkerSpace K X := by
  rw [eq_mkLeft_add_mkRight_of_mem_sup hy, h0, map_zero, add_zero]
  exact mkLeft_mem_leftMarkerSpace _

lemma mem_rightMarkerSpace_of_mem_sup_of_projLeft_eq_zero {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {y : FreeAlgebra K (X ⊕ Unit)}
    (hy : y ∈ leftMarkerSpace K X ⊔ rightMarkerSpace K X) (h0 : projLeft y = 0) :
    y ∈ rightMarkerSpace K X := by
  rw [eq_mkLeft_add_mkRight_of_mem_sup hy, h0, map_zero, zero_add]
  exact mkRight_mem_rightMarkerSpace _

instance leftMarkerSpace_finite {K X : Type*} [Field K] [Fintype X] :
    Module.Finite K (leftMarkerSpace K X) := by
  unfold leftMarkerSpace
  exact Module.Finite.span_of_finite K (Set.finite_range _)

instance rightMarkerSpace_finite {K X : Type*} [Field K] [Fintype X] :
    Module.Finite K (rightMarkerSpace K X) := by
  unfold rightMarkerSpace
  exact Module.Finite.span_of_finite K (Set.finite_range _)

lemma submodule_finite_of_le_sup {K X : Type*} [Field K] [Fintype X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    (hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X) :
    Module.Finite K W := by
  have _ : Module.Finite K ↥(leftMarkerSpace K X ⊔ rightMarkerSpace K X) :=
    inferInstance
  let incl : W →ₗ[K] ↥(leftMarkerSpace K X ⊔ rightMarkerSpace K X) :=
    Submodule.inclusion hW
  exact Module.Finite.of_injective incl (Submodule.inclusion_injective hW)

/-! #### Affine Basis Equivalence on `FreeAlgebra K X` -/

noncomputable def affineBasisGen {K X ι : Type*} [Field K] [Fintype X]
    (b : Module.Basis ι K (X → K)) (c : ι → K) (i : ι) : FreeAlgebra K X :=
  tapeVec (b i) + c i • 1

noncomputable def affineBasisInvGen {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    [Fintype ι] (b : Module.Basis ι K (X → K)) (c : ι → K) (x : X) : FreeAlgebra K ι :=
  (∑ i : ι, b.repr (Pi.single x 1) i • FreeAlgebra.ι K i) -
    (∑ i : ι, b.repr (Pi.single x 1) i * c i) • 1

noncomputable def affineBasisEquiv {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    [Fintype ι] (b : Module.Basis ι K (X → K)) (c : ι → K) :
    FreeAlgebra K ι ≃ₐ[K] FreeAlgebra K X :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift K (affineBasisGen b c))
    (FreeAlgebra.lift K (affineBasisInvGen b c))
    (by
      ext x
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        FreeAlgebra.lift_ι_apply, affineBasisInvGen, map_sub, map_sum, map_smul, map_one,
        affineBasisGen]
      have hsum : ∑ i : ι, b.repr (Pi.single x 1) i • (tapeVec (b i) + c i • 1) =
          tapeVec (∑ i : ι, b.repr (Pi.single x 1) i • b i) +
            (∑ i : ι, b.repr (Pi.single x 1) i * c i) • 1 := by
        simp only [smul_add, Finset.sum_add_distrib, map_sum, map_smul, smul_smul, Finset.sum_smul]
      have hrepr : ∑ i : ι, b.repr (Pi.single x 1) i • b i = Pi.single x (1 : K) := by
        simp
      rw [hsum, hrepr, tapeVec_pi_single, add_sub_cancel_right])
    (by
      ext i
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        FreeAlgebra.lift_ι_apply, affineBasisGen, map_add, map_smul, map_one]
      have ht : FreeAlgebra.lift K (affineBasisInvGen b c) (tapeVec (b i)) =
          FreeAlgebra.ι K i - c i • 1 := by
        dsimp only [tapeVec, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_sum]
        simp only [map_smul, FreeAlgebra.lift_ι_apply, affineBasisInvGen, smul_sub,
          Finset.sum_sub_distrib, smul_smul]
        have h1 : ∑ x : X, b i x • ∑ j : ι, b.repr (Pi.single x 1) j • FreeAlgebra.ι K j =
            FreeAlgebra.ι K i := by
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          have hcoeff : ∀ j : ι,
              ∑ x : X, b i x • (b.repr (Pi.single x 1) j • FreeAlgebra.ι K j) =
                if j = i then FreeAlgebra.ι K i else 0 := by
            intro j
            simp_rw [smul_smul, ← Finset.sum_smul]
            have hbi : ∑ x : X, b i x * b.repr (Pi.single x 1) j = b.repr (b i) j := by
              have hsum_bi : ∑ x : X, b i x • Pi.single x (1 : K) = b i := by
                ext y
                simp [Finset.sum_apply, Pi.single_apply]
              conv_rhs => rw [← hsum_bi, map_sum]
              simp
            rw [hbi, b.repr_self, Finsupp.single_apply]
            by_cases hij : j = i
            · subst hij; simp
            · simp [hij]
          rw [Finset.sum_congr rfl fun j _ => hcoeff j]
          simp
        have h2 : ∑ x : X, (b i x * ∑ j : ι, b.repr (Pi.single x 1) j * c j) •
            (1 : FreeAlgebra K ι) = c i • 1 := by
          rw [← Finset.sum_smul]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hcoeff : ∀ j : ι,
              ∑ x : X, b i x * (b.repr (Pi.single x 1) j * c j) =
                if j = i then c i else 0 := by
            intro j
            have hmul : ∀ x : X, b i x * (b.repr (Pi.single x 1) j * c j) =
                (b i x * b.repr (Pi.single x 1) j) * c j := fun x => by ring
            simp_rw [hmul, ← Finset.sum_mul]
            have hbi : ∑ x : X, b i x * b.repr (Pi.single x 1) j = b.repr (b i) j := by
              have hsum_bi : ∑ x : X, b i x • Pi.single x (1 : K) = b i := by
                ext y
                simp [Finset.sum_apply, Pi.single_apply]
              conv_rhs => rw [← hsum_bi, map_sum]
              simp
            rw [hbi, b.repr_self, Finsupp.single_apply]
            by_cases hij : j = i
            · subst hij; simp
            · simp [hij]
          rw [Finset.sum_congr rfl fun j _ => hcoeff j]
          simp
        rw [h1, h2]
      rw [ht, sub_add_cancel])

@[simp]
lemma affineBasisEquiv_ι {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X] [Fintype ι]
    (b : Module.Basis ι K (X → K)) (c : ι → K) (i : ι) :
    affineBasisEquiv b c (FreeAlgebra.ι K i) = tapeVec (b i) + c i • 1 := by
  simp [affineBasisEquiv, affineBasisGen]

lemma affineBasisEquiv_polyDeg {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X] [Fintype ι]
    (b : Module.Basis ι K (X → K)) (c : ι → K) (f : FreeAlgebra K ι) :
    polyDeg (affineBasisEquiv b c f) = polyDeg f := by
  refine polyDeg_map_eq_of_degOne_equiv (affineBasisEquiv b c) ?_ ?_ f
  · intro i
    rw [affineBasisEquiv_ι]
    refine (polyDeg_add_le _ _).trans (max_le (polyDeg_tapeVec_le _) ?_)
    have h1 : c i • (1 : FreeAlgebra K X) = algebraMap K (FreeAlgebra K X) (c i) := by
      rw [Algebra.smul_def, mul_one]
    rw [h1]
    simp
  · intro x
    change polyDeg (FreeAlgebra.lift K (affineBasisInvGen b c) (FreeAlgebra.ι K x)) ≤ 1
    rw [FreeAlgebra.lift_ι_apply]
    unfold affineBasisInvGen
    refine (polyDeg_sub_le _ _).trans (max_le ?_ ?_)
    · refine polyDeg_sum_le _ _ 1 fun i _ => ?_
      exact (polyDeg_smul_le _ _).trans (polyDeg_ι_le i)
    · have h1 : (∑ i : ι, b.repr (Pi.single x 1) i * c i) • (1 : FreeAlgebra K ι) =
          algebraMap K (FreeAlgebra K ι) (∑ i : ι, b.repr (Pi.single x 1) i * c i) := by
        rw [Algebra.smul_def, mul_one]
      rw [h1, polyDeg_algebraMap]
      exact Nat.zero_le 1

lemma polyDeg_affineBasisEquiv_sub_zero_evalWord {K X ι : Type*} [Field K] [Fintype X]
    [DecidableEq X] [Fintype ι] (b : Module.Basis ι K (X → K)) (c : ι → K) (w : List ι) :
    (w = [] → affineBasisEquiv b c (evalWord w) - affineBasisEquiv b 0 (evalWord w) = 0) ∧
    (w ≠ [] → polyDeg (affineBasisEquiv b c (evalWord w) - affineBasisEquiv b 0 (evalWord w)) <
      w.length) := by
  induction w with
  | nil =>
    refine ⟨fun _ => by simp [evalWord_nil], fun h => absurd rfl h⟩
  | cons i w ih =>
    refine ⟨fun h => absurd h (List.cons_ne_nil i w), fun _ => ?_⟩
    rw [evalWord_cons, map_mul, map_mul, affineBasisEquiv_ι, affineBasisEquiv_ι]
    simp only [Pi.zero_apply, zero_smul, add_zero]
    have hdiff : (tapeVec (b i) + c i • 1) * affineBasisEquiv b c (evalWord w) -
          tapeVec (b i) * affineBasisEquiv b 0 (evalWord w) =
        tapeVec (b i) * (affineBasisEquiv b c (evalWord w) - affineBasisEquiv b 0 (evalWord w)) +
          c i • affineBasisEquiv b c (evalWord w) := by
      rw [add_mul, mul_sub, smul_mul_assoc, one_mul]
      abel
    rw [hdiff]
    refine (polyDeg_add_le _ _).trans_lt (max_lt ?_ ?_)
    · by_cases hw : w = []
      · subst hw
        rw [ih.1 rfl, mul_zero, polyDeg_zero]
        simp
      · refine (polyDeg_mul_le _ _).trans_lt ?_
        have h1 := polyDeg_tapeVec_le (b i)
        have h2 := ih.2 hw
        rw [List.length_cons]
        omega
    · refine (polyDeg_smul_le _ _).trans_lt ?_
      rw [affineBasisEquiv_polyDeg, polyDeg_evalWord, List.length_cons]
      omega

lemma affineBasisEquiv_homogPart_top {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    [Fintype ι] (b : Module.Basis ι K (X → K)) (c : ι → K) {f : FreeAlgebra K ι} {n : ℕ}
    (hf : polyDeg f ≤ n) :
    homogPart n (affineBasisEquiv b c f) = affineBasisEquiv b 0 (homogPart n f) := by
  have hword : ∀ w : List ι, w.length ≤ n →
      homogPart n (affineBasisEquiv b c (evalWord w)) =
        affineBasisEquiv b 0 (homogPart n (evalWord w)) := by
    intro w hw
    rcases eq_or_lt_of_le hw with hweq | hwlt
    · subst hweq
      have hhom : homogPart w.length (affineBasisEquiv b 0 (evalWord w)) =
          affineBasisEquiv b 0 (evalWord w) := by
        have hhom_w : homogPart w.length (evalWord (K := K) w) = evalWord w :=
          homogPart_eq_self_of_forall_len fun u hu => by
            rw [coeff_evalWord] at hu
            split_ifs at hu with h
            · exact h.symm ▸ rfl
            · exact absurd rfl hu
        rw [homogPart_eq_gradeProj] at hhom_w ⊢
        change gradeProj List.length w.length
            ((affineBasisEquiv b 0).toAlgHom (evalWord w)) =
          (affineBasisEquiv b 0).toAlgHom (evalWord w)
        rw [gradeProj_algHom (degX := List.length) rfl (fun _ _ => List.length_append)
          rfl (fun _ _ => List.length_append) _ (fun i => by
            change gradeProj List.length [i].length
              ((affineBasisEquiv b 0) (FreeAlgebra.ι K i)) =
              (affineBasisEquiv b 0) (FreeAlgebra.ι K i)
            rw [affineBasisEquiv_ι]
            simp only [Pi.zero_apply, zero_smul, add_zero, List.length_singleton]
            rw [← homogPart_eq_gradeProj]
            apply homogPart_eq_self_of_forall_len
            intro u hu
            dsimp only [tapeVec, LinearMap.coe_mk, AddHom.coe_mk] at hu
            rw [coeff_sum] at hu
            obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
            rw [coeff_smul, coeff_ι] at hx
            split_ifs at hx with hux
            · subst hux; rfl
            · simp at hx)]
        exact congrArg (affineBasisEquiv b 0) hhom_w
      have hdiff_zero : homogPart w.length
          (affineBasisEquiv b c (evalWord w) - affineBasisEquiv b 0 (evalWord w)) = 0 := by
        by_cases hw0 : w = []
        · rw [(polyDeg_affineBasisEquiv_sub_zero_evalWord b c w).1 hw0, homogPart_zero]
        · exact homogPart_eq_zero_of_lt
            ((polyDeg_affineBasisEquiv_sub_zero_evalWord b c w).2 hw0)
      have heq_sub := congrArg (homogPart w.length)
        (sub_add_cancel (affineBasisEquiv b c (evalWord w)) (affineBasisEquiv b 0 (evalWord w)))
      rw [homogPart_add, hdiff_zero, zero_add] at heq_sub
      rw [← heq_sub, hhom]
      congr 1
      symm
      exact homogPart_eq_self_of_forall_len fun u hu => by
        rw [coeff_evalWord] at hu
        split_ifs at hu with h
        · exact h.symm ▸ rfl
        · exact absurd rfl hu
    · have h1 : polyDeg (affineBasisEquiv b c (evalWord w)) < n := by
        rwa [affineBasisEquiv_polyDeg, polyDeg_evalWord]
      rw [homogPart_eq_zero_of_lt h1, homogPart_eq_zero_of_lt (by simpa [polyDeg_evalWord] using hwlt),
        map_zero]
  conv_lhs => rw [← sum_coeff_evalWord f, map_sum, homogPart_sum]
  conv_rhs => rw [← sum_coeff_evalWord f, homogPart_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_smul, homogPart_smul, homogPart_smul, map_smul]
  congr 1
  exact hword (FreeMonoid.toList w)
    ((Finset.le_sup (f := fun u : FreeMonoid ι => (FreeMonoid.toList u).length) hw).trans hf)

/-! #### Adapted Pure/Mixed Decomposition Structure -/

noncomputable def basisOfSubmoduleIsCompl {K V ι₁ ι₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    {S₁ S₂ : Submodule K V} (hcompl : IsCompl S₁ S₂)
    (b₁ : Module.Basis ι₁ K S₁) (b₂ : Module.Basis ι₂ K S₂) :
    Module.Basis (ι₁ ⊕ ι₂) K V := by
  let v : ι₁ ⊕ ι₂ → V := Sum.elim (fun i => (b₁ i).1) (fun j => (b₂ j).1)
  have hv_indep : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s c hsum
    let s₁ : Finset ι₁ := s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let s₂ : Finset ι₂ := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    let z₁ : V := ∑ i ∈ s₁, c (Sum.inl i) • (b₁ i).1
    let z₂ : V := ∑ j ∈ s₂, c (Sum.inr j) • (b₂ j).1
    have hsplit : ∑ x ∈ s, c x • v x = z₁ + z₂ := by
      have h1 : z₁ = ∑ x ∈ s.filter (fun x => Sum.isLeft x), c x • v x := by
        dsimp only [z₁, s₁]
        refine Finset.sum_bij (fun i _ => Sum.inl i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_preimage.mp hi, rfl⟩
        · intro i₁ _ i₂ _ h; exact Sum.inl.inj h
        · intro x hx
          rw [Finset.mem_filter] at hx
          rcases x with i | j
          · exact ⟨i, Finset.mem_preimage.mpr hx.1, rfl⟩
          · simp at hx
        · intro i _; rfl
      have h2 : z₂ = ∑ x ∈ s.filter (fun x => ¬ Sum.isLeft x), c x • v x := by
        dsimp only [z₂, s₂]
        refine Finset.sum_bij (fun j _ => Sum.inr j) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_preimage.mp hj, by simp⟩
        · intro j₁ _ j₂ _ h; exact Sum.inr.inj h
        · intro x hx
          rw [Finset.mem_filter] at hx
          rcases x with i | j
          · simp at hx
          · exact ⟨j, Finset.mem_preimage.mpr hx.1, rfl⟩
        · intro j _; rfl
      rw [h1, h2]
      exact (Finset.sum_filter_add_sum_filter_not s (fun x => (Sum.isLeft x : Prop))
        (fun x => c x • v x)).symm
    have hz₁_mem : z₁ ∈ S₁ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b₁ i).2
    have hz₂_mem : z₂ ∈ S₂ := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b₂ j).2
    have hz_eq : z₁ + z₂ = 0 := hsplit.symm.trans hsum
    have hz₁_neg : z₁ = -z₂ := eq_neg_of_add_eq_zero_left hz_eq
    have hz₁_zero : z₁ = 0 := by
      have hmem : z₁ ∈ S₁ ⊓ S₂ := ⟨hz₁_mem, hz₁_neg ▸ Submodule.neg_mem _ hz₂_mem⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hz₂_zero : z₂ = 0 := by simpa [hz₁_zero] using hz_eq
    have hc₁ : ∀ i ∈ s₁, c (Sum.inl i) = 0 := by
      have hz₁_sub : ∑ i ∈ s₁, c (Sum.inl i) • b₁ i = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hz₁_zero
      exact linearIndependent_iff'.mp b₁.linearIndependent s₁ (fun i => c (Sum.inl i)) hz₁_sub
    have hc₂ : ∀ j ∈ s₂, c (Sum.inr j) = 0 := by
      have hz₂_sub : ∑ j ∈ s₂, c (Sum.inr j) • b₂ j = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hz₂_zero
      exact linearIndependent_iff'.mp b₂.linearIndependent s₂ (fun j => c (Sum.inr j)) hz₂_sub
    intro x hx
    rcases x with i | j
    · exact hc₁ i (Finset.mem_preimage.mpr hx)
    · exact hc₂ j (Finset.mem_preimage.mpr hx)
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    have hsup : x ∈ S₁ ⊔ S₂ := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hsup with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have hx₁_span : x₁ ∈ Submodule.span K (Set.range v) := by
      have hr : (⟨x₁, hx₁⟩ : S₁) = ∑ i ∈ (b₁.repr ⟨x₁, hx₁⟩).support,
          b₁.repr ⟨x₁, hx₁⟩ i • b₁ i := by
        have h1 := (b₁.linearCombination_repr ⟨x₁, hx₁⟩).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      have hr' := congrArg Subtype.val hr
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hr'
      rw [hr']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    have hx₂_span : x₂ ∈ Submodule.span K (Set.range v) := by
      have hr : (⟨x₂, hx₂⟩ : S₂) = ∑ j ∈ (b₂.repr ⟨x₂, hx₂⟩).support,
          b₂.repr ⟨x₂, hx₂⟩ j • b₂ j := by
        have h1 := (b₂.linearCombination_repr ⟨x₂, hx₂⟩).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      have hr' := congrArg Subtype.val hr
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hr'
      rw [hr']
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    exact Submodule.add_mem _ hx₁_span hx₂_span
  exact Module.Basis.mk hv_indep hv_span

@[simp]
lemma basisOfSubmoduleIsCompl_inl {K V ι₁ ι₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    {S₁ S₂ : Submodule K V} (hcompl : IsCompl S₁ S₂)
    (b₁ : Module.Basis ι₁ K S₁) (b₂ : Module.Basis ι₂ K S₂) (i : ι₁) :
    basisOfSubmoduleIsCompl hcompl b₁ b₂ (Sum.inl i) = (b₁ i).1 := by
  simp [basisOfSubmoduleIsCompl]

@[simp]
lemma basisOfSubmoduleIsCompl_inr {K V ι₁ ι₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    {S₁ S₂ : Submodule K V} (hcompl : IsCompl S₁ S₂)
    (b₁ : Module.Basis ι₁ K S₁) (b₂ : Module.Basis ι₂ K S₂) (j : ι₂) :
    basisOfSubmoduleIsCompl hcompl b₁ b₂ (Sum.inr j) = (b₂ j).1 := by
  simp [basisOfSubmoduleIsCompl]

structure OneMarkerDecomp {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X)
    (lam : W →ₗ[K] K) where
  W_mix : Submodule K W
  hWmix_compl : IsCompl (((W ⊓ leftMarkerSpace K X) ⊔ (W ⊓ rightMarkerSpace K X)).comap W.subtype) W_mix
  a : ℕ
  b : ℕ
  m : ℕ
  q : ℕ
  ha : a = Module.finrank K ↥(W ⊓ leftMarkerSpace K X)
  hb : b = Module.finrank K ↥(W ⊓ rightMarkerSpace K X)
  hm : m = Module.finrank K W_mix
  hq : q = Module.finrank K W
  hsum_dim : a + b + m = q
  bVL : Module.Basis (Fin a) K ↥(W ⊓ leftMarkerSpace K X)
  bVR : Module.Basis (Fin b) K ↥(W ⊓ rightMarkerSpace K X)
  bWmix : Module.Basis (Fin m) K W_mix
  pVec : Fin a → (X → K)
  qVec : Fin b → (X → K)
  lVec : Fin m → (X → K)
  rVec : Fin m → (X → K)
  hpVec : ∀ α, (bVL α).1 = mkLeft (pVec α)
  hqVec : ∀ β, (bVR β).1 = mkRight (qVec β)
  hWmixVec : ∀ i, (bWmix i).1.1 = mkLeft (lVec i) - mkRight (rVec i)
  L_comp : Submodule K (X → K)
  R_comp : Submodule K (X → K)
  bL : Module.Basis (Fin a ⊕ Fin m ⊕ Fin (Module.finrank K L_comp)) K (X → K)
  bR : Module.Basis (Fin b ⊕ Fin m ⊕ Fin (Module.finrank K R_comp)) K (X → K)
  hbL_inl : ∀ α, bL (Sum.inl α) = pVec α
  hbL_mix : ∀ i, bL (Sum.inr (Sum.inl i)) = lVec i
  hbR_inl : ∀ β, bR (Sum.inl β) = qVec β
  hbR_mix : ∀ i, bR (Sum.inr (Sum.inl i)) = rVec i
  cL : (Fin a ⊕ Fin m ⊕ Fin (Module.finrank K L_comp)) → K
  cR : (Fin b ⊕ Fin m ⊕ Fin (Module.finrank K R_comp)) → K
  hcL_inl : ∀ α, cL (Sum.inl α) = lam ⟨(bVL α).1, (bVL α).2.1⟩
  hcL_mix : ∀ i, cL (Sum.inr (Sum.inl i)) = lam (bWmix i).1
  hcL_ext : ∀ k, cL (Sum.inr (Sum.inr k)) = 0
  hcR_inl : ∀ β, cR (Sum.inl β) = lam ⟨(bVR β).1, (bVR β).2.1⟩
  hcR_mix : ∀ i, cR (Sum.inr (Sum.inl i)) = 0
  hcR_ext : ∀ k, cR (Sum.inr (Sum.inr k)) = 0

lemma isCompl_finrank_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {S₁ S₂ : Submodule K V} (hc : IsCompl S₁ S₂) :
    Module.finrank K S₁ + Module.finrank K S₂ = Module.finrank K V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
  exact h.symm

lemma sum_elim_left_linearIndependent {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    (hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X)
    {W_mix : Submodule K W}
    (hWmix_compl : IsCompl (((W ⊓ leftMarkerSpace K X) ⊔ (W ⊓ rightMarkerSpace K X)).comap W.subtype) W_mix)
    {a m : ℕ}
    (bVL : Module.Basis (Fin a) K ↥(W ⊓ leftMarkerSpace K X))
    (bWmix : Module.Basis (Fin m) K W_mix)
    (pVec : Fin a → (X → K)) (lVec : Fin m → (X → K))
    (hpVec : ∀ α, (bVL α).1 = mkLeft (pVec α))
    (hlVec : ∀ i, lVec i = projLeft (bWmix i).1.1) :
    LinearIndependent K (Sum.elim pVec lVec) := by
  let V_L := W ⊓ leftMarkerSpace K X
  let V_R := W ⊓ rightMarkerSpace K X
  let W_pure : Submodule K W := (V_L ⊔ V_R).comap W.subtype
  have hVL_inf_VR : V_L ⊓ V_R = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hmem : y ∈ leftMarkerSpace K X ⊓ rightMarkerSpace K X := ⟨hy.1.2, hy.2.2⟩
    rwa [leftMarkerSpace_inf_rightMarkerSpace] at hmem
  rw [linearIndependent_iff']
  intro s c hsum
  let sL := s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
  let sM := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
  let wL : W := ∑ α ∈ sL, c (Sum.inl α) • ⟨(bVL α).1, (bVL α).2.1⟩
  let wM : W := ∑ i ∈ sM, c (Sum.inr i) • (bWmix i).1
  have hwL_mem : wL ∈ W_pure := by
    change wL.1 ∈ V_L ⊔ V_R
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [SetLike.val_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (bVL α).2)
  have hwM_mem : wM ∈ W_mix :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bWmix i).2
  have hsplit : ∑ x ∈ s, c x • Sum.elim pVec lVec x = projLeft (wL.1 + wM.1) := by
    have h1 : projLeft wL.1 = ∑ α ∈ sL, c (Sum.inl α) • pVec α := by
      dsimp only [wL]
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [SetLike.val_smul, map_smul, hpVec α, projLeft_mkLeft]
    have h2 : projLeft wM.1 = ∑ i ∈ sM, c (Sum.inr i) • lVec i := by
      dsimp only [wM]
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SetLike.val_smul, map_smul, ← hlVec i]
    rw [map_add, h1, h2]
    have hL' : ∑ α ∈ sL, c (Sum.inl α) • pVec α =
        ∑ x ∈ s.filter (fun x => Sum.isLeft x), c x • Sum.elim pVec lVec x := by
      refine Finset.sum_bij (fun α _ => Sum.inl α)
        (fun α h => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp h, rfl⟩)
        (fun _ _ _ _ h => Sum.inl.inj h)
        (fun x hx => by
          rcases x with α | i
          · exact ⟨α, Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1, rfl⟩
          · simp at hx)
        (fun _ _ => rfl)
    have hM' : ∑ i ∈ sM, c (Sum.inr i) • lVec i =
        ∑ x ∈ s.filter (fun x => ¬ Sum.isLeft x), c x • Sum.elim pVec lVec x := by
      refine Finset.sum_bij (fun i _ => Sum.inr i)
        (fun i h => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp h, by simp⟩)
        (fun _ _ _ _ h => Sum.inr.inj h)
        (fun x hx => by
          rcases x with α | i
          · simp at hx
          · exact ⟨i, Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1, rfl⟩)
        (fun _ _ => rfl)
    rw [hL', hM', Finset.sum_filter_add_sum_filter_not]
  have hproj0 : projLeft (wL.1 + wM.1) = 0 := hsplit.symm.trans hsum
  have hw_VR : wL + wM ∈ W_pure := by
    change (wL + wM).1 ∈ V_L ⊔ V_R
    refine Submodule.mem_sup_right ⟨(wL + wM).2, ?_⟩
    exact mem_rightMarkerSpace_of_mem_sup_of_projLeft_eq_zero (hW (wL + wM).2) hproj0
  have hwM_pure : wM ∈ W_pure := by
    have heq : wM = (wL + wM) - wL := by abel
    rw [heq]
    exact Submodule.sub_mem _ hw_VR hwL_mem
  have hwM_zero : wM = 0 := by
    have hmem : wM ∈ W_pure ⊓ W_mix := ⟨hwM_pure, hwM_mem⟩
    rw [hWmix_compl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  have hwL_zero : wL = 0 := by
    have hwL_VR : wL.1 ∈ V_R := by
      refine ⟨wL.2, mem_rightMarkerSpace_of_mem_sup_of_projLeft_eq_zero (hW wL.2) ?_⟩
      simpa [hwM_zero] using hproj0
    have hwL_VL : wL.1 ∈ V_L := by
      dsimp only [wL]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Submodule.sum_mem _ fun α _ => ?_
      rw [SetLike.val_smul]
      exact Submodule.smul_mem _ _ (bVL α).2
    have hmem : wL.1 ∈ V_L ⊓ V_R := ⟨hwL_VL, hwL_VR⟩
    rw [hVL_inf_VR, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hcL : ∀ α ∈ sL, c (Sum.inl α) = 0 := by
    have hbVL_li : LinearIndependent K (fun α : Fin a => (bVL α).1) :=
      bVL.linearIndependent.map' (W ⊓ leftMarkerSpace K X).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hval : ∑ α ∈ sL, c (Sum.inl α) • (bVL α).1 = 0 := by
      have h0 : wL.1 = 0 := congrArg (fun z : W => z.1) hwL_zero
      dsimp only [wL] at h0
      rw [AddSubmonoidClass.coe_finsetSum] at h0
      simp_rw [SetLike.val_smul] at h0
      exact h0
    exact linearIndependent_iff'.mp hbVL_li sL (fun α => c (Sum.inl α)) hval
  have hcM : ∀ i ∈ sM, c (Sum.inr i) = 0 := by
    have hz : ∑ i ∈ sM, c (Sum.inr i) • bWmix i = 0 := by
      apply Subtype.ext
      have h0 : wM = 0 := hwM_zero
      dsimp only [wM] at h0
      change (∑ i ∈ sM, c (Sum.inr i) • bWmix i).1 = 0
      rw [AddSubmonoidClass.coe_finsetSum]
      simp_rw [SetLike.val_smul]
      exact h0
    intro i hi
    have hrep := congrArg (fun z => bWmix.repr z i) hz
    rw [map_sum, map_zero, FunLike.coe_sum, Finset.sum_apply] at hrep
    simp only [map_smul, bWmix.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply, FunLike.coe_zero, Pi.zero_apply] at hrep
    rw [Finset.sum_eq_single i] at hrep
    · simpa using hrep
    · intro j _ hne
      simp [hne, Ne.symm]
    · intro hnot; exact absurd hi hnot
  intro x hx
  rcases x with α | i
  · exact hcL α (Finset.mem_preimage.mpr hx)
  · exact hcM i (Finset.mem_preimage.mpr hx)

lemma sum_elim_right_linearIndependent {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    (hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X)
    {W_mix : Submodule K W}
    (hWmix_compl : IsCompl (((W ⊓ leftMarkerSpace K X) ⊔ (W ⊓ rightMarkerSpace K X)).comap W.subtype) W_mix)
    {b m : ℕ}
    (bVR : Module.Basis (Fin b) K ↥(W ⊓ rightMarkerSpace K X))
    (bWmix : Module.Basis (Fin m) K W_mix)
    (qVec : Fin b → (X → K)) (rVec : Fin m → (X → K))
    (hqVec : ∀ β, (bVR β).1 = mkRight (qVec β))
    (hrVec : ∀ i, rVec i = -projRight (bWmix i).1.1) :
    LinearIndependent K (Sum.elim qVec rVec) := by
  let V_L := W ⊓ leftMarkerSpace K X
  let V_R := W ⊓ rightMarkerSpace K X
  let W_pure : Submodule K W := (V_L ⊔ V_R).comap W.subtype
  have hVL_inf_VR : V_L ⊓ V_R = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hmem : y ∈ leftMarkerSpace K X ⊓ rightMarkerSpace K X := ⟨hy.1.2, hy.2.2⟩
    rwa [leftMarkerSpace_inf_rightMarkerSpace] at hmem
  rw [linearIndependent_iff']
  intro s c hsum
  let sR := s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
  let sM := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
  let wR : W := ∑ β ∈ sR, c (Sum.inl β) • ⟨(bVR β).1, (bVR β).2.1⟩
  let wM : W := ∑ i ∈ sM, c (Sum.inr i) • (bWmix i).1
  have hwR_mem : wR ∈ W_pure := by
    change wR.1 ∈ V_L ⊔ V_R
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun β _ => ?_
    rw [SetLike.val_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (bVR β).2)
  have hwM_mem : wM ∈ W_mix :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bWmix i).2
  have hsplit : ∑ x ∈ s, c x • Sum.elim qVec rVec x = projRight (wR.1 - wM.1) := by
    have h1 : projRight wR.1 = ∑ β ∈ sR, c (Sum.inl β) • qVec β := by
      dsimp only [wR]
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [SetLike.val_smul, map_smul, hqVec β, projRight_mkRight]
    have h2 : -projRight wM.1 = ∑ i ∈ sM, c (Sum.inr i) • rVec i := by
      dsimp only [wM]
      rw [AddSubmonoidClass.coe_finsetSum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SetLike.val_smul, map_smul, hrVec i, smul_neg]
    rw [map_sub, sub_eq_add_neg, h1, h2]
    have hR' : ∑ β ∈ sR, c (Sum.inl β) • qVec β =
        ∑ x ∈ s.filter (fun x => Sum.isLeft x), c x • Sum.elim qVec rVec x := by
      refine Finset.sum_bij (fun β _ => Sum.inl β)
        (fun β h => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp h, rfl⟩)
        (fun _ _ _ _ h => Sum.inl.inj h)
        (fun x hx => by
          rcases x with β | i
          · exact ⟨β, Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1, rfl⟩
          · simp at hx)
        (fun _ _ => rfl)
    have hM' : ∑ i ∈ sM, c (Sum.inr i) • rVec i =
        ∑ x ∈ s.filter (fun x => ¬ Sum.isLeft x), c x • Sum.elim qVec rVec x := by
      refine Finset.sum_bij (fun i _ => Sum.inr i)
        (fun i h => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp h, by simp⟩)
        (fun _ _ _ _ h => Sum.inr.inj h)
        (fun x hx => by
          rcases x with β | i
          · simp at hx
          · exact ⟨i, Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1, rfl⟩)
        (fun _ _ => rfl)
    rw [hR', hM', Finset.sum_filter_add_sum_filter_not]
  have hproj0 : projRight (wR.1 - wM.1) = 0 := hsplit.symm.trans hsum
  have hw_VL : wR - wM ∈ W_pure := by
    change (wR - wM).1 ∈ V_L ⊔ V_R
    refine Submodule.mem_sup_left ⟨(wR - wM).2, ?_⟩
    exact mem_leftMarkerSpace_of_mem_sup_of_projRight_eq_zero (hW (wR - wM).2) hproj0
  have hwM_pure : wM ∈ W_pure := by
    have heq : wM = wR - (wR - wM) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hwR_mem hw_VL
  have hwM_zero : wM = 0 := by
    have hmem : wM ∈ W_pure ⊓ W_mix := ⟨hwM_pure, hwM_mem⟩
    rw [hWmix_compl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  have hwR_zero : wR = 0 := by
    have hwR_VL : wR.1 ∈ V_L := by
      refine ⟨wR.2, mem_leftMarkerSpace_of_mem_sup_of_projRight_eq_zero (hW wR.2) ?_⟩
      simpa [hwM_zero] using hproj0
    have hwR_VR : wR.1 ∈ V_R := by
      dsimp only [wR]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Submodule.sum_mem _ fun β _ => ?_
      rw [SetLike.val_smul]
      exact Submodule.smul_mem _ _ (bVR β).2
    have hmem : wR.1 ∈ V_L ⊓ V_R := ⟨hwR_VL, hwR_VR⟩
    rw [hVL_inf_VR, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hcR : ∀ β ∈ sR, c (Sum.inl β) = 0 := by
    have hbVR_li : LinearIndependent K (fun β : Fin b => (bVR β).1) :=
      bVR.linearIndependent.map' (W ⊓ rightMarkerSpace K X).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hval : ∑ β ∈ sR, c (Sum.inl β) • (bVR β).1 = 0 := by
      have h0 : wR.1 = 0 := congrArg (fun z : W => z.1) hwR_zero
      dsimp only [wR] at h0
      rw [AddSubmonoidClass.coe_finsetSum] at h0
      simp_rw [SetLike.val_smul] at h0
      exact h0
    exact linearIndependent_iff'.mp hbVR_li sR (fun β => c (Sum.inl β)) hval
  have hcM : ∀ i ∈ sM, c (Sum.inr i) = 0 := by
    have hz : ∑ i ∈ sM, c (Sum.inr i) • bWmix i = 0 := by
      apply Subtype.ext
      have h0 : wM = 0 := hwM_zero
      dsimp only [wM] at h0
      change (∑ i ∈ sM, c (Sum.inr i) • bWmix i).1 = 0
      rw [AddSubmonoidClass.coe_finsetSum]
      simp_rw [SetLike.val_smul]
      exact h0
    intro i hi
    have hrep := congrArg (fun z => bWmix.repr z i) hz
    rw [map_sum, map_zero, FunLike.coe_sum, Finset.sum_apply] at hrep
    simp only [map_smul, bWmix.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply, FunLike.coe_zero, Pi.zero_apply] at hrep
    rw [Finset.sum_eq_single i] at hrep
    · simpa using hrep
    · intro j _ hne
      simp [hne, Ne.symm]
    · intro hnot; exact absurd hi hnot
  intro x hx
  rcases x with β | i
  · exact hcR β (Finset.mem_preimage.mpr hx)
  · exact hcM i (Finset.mem_preimage.mpr hx)

noncomputable def mkOneMarkerDecomp {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit)))
    (hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X)
    (lam : W →ₗ[K] K) : OneMarkerDecomp W hW lam := by
  classical
  have _ : Module.Finite K W := submodule_finite_of_le_sup hW
  let V_L := W ⊓ leftMarkerSpace K X
  let V_R := W ⊓ rightMarkerSpace K X
  have _ : Module.Finite K V_L := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have _ : Module.Finite K V_R := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hVL_inf_VR : V_L ⊓ V_R = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hmem : y ∈ leftMarkerSpace K X ⊓ rightMarkerSpace K X := ⟨hy.1.2, hy.2.2⟩
    rwa [leftMarkerSpace_inf_rightMarkerSpace] at hmem
  let W_pure : Submodule K W := (V_L ⊔ V_R).comap W.subtype
  have hWmix_ex := Submodule.exists_isCompl W_pure
  let W_mix : Submodule K W := Classical.choose hWmix_ex
  have hWmix_compl : IsCompl W_pure W_mix := Classical.choose_spec hWmix_ex
  have _ : Module.Finite K W_mix :=
    Module.Finite.of_injective W_mix.subtype Subtype.val_injective
  have _ : Module.Free K W_mix := Module.Free.of_divisionRing K W_mix
  have hWpure_finrank : Module.finrank K W_pure = Module.finrank K V_L + Module.finrank K V_R := by
    have hle : V_L ⊔ V_R ≤ W := sup_le inf_le_left inf_le_left
    let e : W_pure ≃ₗ[K] ↥(V_L ⊔ V_R) :=
      { toFun := fun w => ⟨w.1.1, w.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V_L V_R
    rw [hVL_inf_VR, finrank_bot, add_zero] at hadd
    exact hadd
  have hsum_dim : Module.finrank K V_L + Module.finrank K V_R + Module.finrank K W_mix =
      Module.finrank K W := by
    have hadd := isCompl_finrank_add hWmix_compl
    omega
  let a := Module.finrank K V_L
  let b := Module.finrank K V_R
  let m := Module.finrank K W_mix
  let q := Module.finrank K W
  let bVL : Module.Basis (Fin a) K V_L := Module.finBasis K V_L
  let bVR : Module.Basis (Fin b) K V_R := Module.finBasis K V_R
  let bWmix : Module.Basis (Fin m) K W_mix := Module.finBasis K W_mix
  let pVec : Fin a → (X → K) := fun α => projLeft (bVL α).1
  let qVec : Fin b → (X → K) := fun β => projRight (bVR β).1
  let lVec : Fin m → (X → K) := fun i => projLeft (bWmix i).1.1
  let rVec : Fin m → (X → K) := fun i => -projRight (bWmix i).1.1
  have hpVec : ∀ α, (bVL α).1 = mkLeft (pVec α) :=
    fun α => eq_mkLeft_of_mem_leftMarkerSpace (bVL α).2.2
  have hqVec : ∀ β, (bVR β).1 = mkRight (qVec β) :=
    fun β => eq_mkRight_of_mem_rightMarkerSpace (bVR β).2.2
  have hWmixVec : ∀ i, (bWmix i).1.1 = mkLeft (lVec i) - mkRight (rVec i) := fun i => by
    have hmem := hW (bWmix i).1.2
    have heq := eq_mkLeft_add_mkRight_of_mem_sup hmem
    dsimp only [lVec, rVec]
    rw [map_neg, sub_neg_eq_add]
    exact heq
  have hli_L : LinearIndependent K (Sum.elim pVec lVec) :=
    sum_elim_left_linearIndependent hW hWmix_compl bVL bWmix pVec lVec hpVec (fun _ => rfl)
  have hli_R : LinearIndependent K (Sum.elim qVec rVec) :=
    sum_elim_right_linearIndependent hW hWmix_compl bVR bWmix qVec rVec hqVec (fun _ => rfl)
  let L_sub := Submodule.span K (Set.range (Sum.elim pVec lVec))
  let R_sub := Submodule.span K (Set.range (Sum.elim qVec rVec))
  have hL_ex := Submodule.exists_isCompl L_sub
  have hR_ex := Submodule.exists_isCompl R_sub
  let L_comp : Submodule K (X → K) := Classical.choose hL_ex
  have hL_compl : IsCompl L_sub L_comp := Classical.choose_spec hL_ex
  let R_comp : Submodule K (X → K) := Classical.choose hR_ex
  have hR_compl : IsCompl R_sub R_comp := Classical.choose_spec hR_ex
  have _ : Module.Finite K L_comp :=
    Module.Finite.of_injective L_comp.subtype Subtype.val_injective
  have _ : Module.Free K L_comp := Module.Free.of_divisionRing K L_comp
  have _ : Module.Finite K R_comp :=
    Module.Finite.of_injective R_comp.subtype Subtype.val_injective
  have _ : Module.Free K R_comp := Module.Free.of_divisionRing K R_comp
  let bL_sub : Module.Basis (Fin a ⊕ Fin m) K L_sub := Module.Basis.span hli_L
  let bR_sub : Module.Basis (Fin b ⊕ Fin m) K R_sub := Module.Basis.span hli_R
  let bL_comp : Module.Basis (Fin (Module.finrank K L_comp)) K L_comp := Module.finBasis K L_comp
  let bR_comp : Module.Basis (Fin (Module.finrank K R_comp)) K R_comp := Module.finBasis K R_comp
  let bL_raw := basisOfSubmoduleIsCompl hL_compl bL_sub bL_comp
  let bR_raw := basisOfSubmoduleIsCompl hR_compl bR_sub bR_comp
  let eL : (Fin a ⊕ Fin m ⊕ Fin (Module.finrank K L_comp)) ≃ ((Fin a ⊕ Fin m) ⊕ Fin (Module.finrank K L_comp)) :=
    (Equiv.sumAssoc (Fin a) (Fin m) (Fin (Module.finrank K L_comp))).symm
  let eR : (Fin b ⊕ Fin m ⊕ Fin (Module.finrank K R_comp)) ≃ ((Fin b ⊕ Fin m) ⊕ Fin (Module.finrank K R_comp)) :=
    (Equiv.sumAssoc (Fin b) (Fin m) (Fin (Module.finrank K R_comp))).symm
  let bL := bL_raw.reindex eL.symm
  let bR := bR_raw.reindex eR.symm
  let cL : (Fin a ⊕ Fin m ⊕ Fin (Module.finrank K L_comp)) → K := fun idx => match idx with
    | Sum.inl α => lam ⟨(bVL α).1, (bVL α).2.1⟩
    | Sum.inr (Sum.inl i) => lam (bWmix i).1
    | Sum.inr (Sum.inr _) => 0
  let cR : (Fin b ⊕ Fin m ⊕ Fin (Module.finrank K R_comp)) → K := fun idx => match idx with
    | Sum.inl β => lam ⟨(bVR β).1, (bVR β).2.1⟩
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => 0
  exact
    { W_mix := W_mix
      hWmix_compl := hWmix_compl
      a := a
      b := b
      m := m
      q := q
      ha := rfl
      hb := rfl
      hm := rfl
      hq := rfl
      hsum_dim := hsum_dim
      bVL := bVL
      bVR := bVR
      bWmix := bWmix
      pVec := pVec
      qVec := qVec
      lVec := lVec
      rVec := rVec
      hpVec := hpVec
      hqVec := hqVec
      hWmixVec := hWmixVec
      L_comp := L_comp
      R_comp := R_comp
      bL := bL
      bR := bR
      hbL_inl := fun α => by
        dsimp only [bL, bL_raw, eL]
        rw [Module.Basis.reindex_apply]
        change basisOfSubmoduleIsCompl hL_compl bL_sub bL_comp (Sum.inl (Sum.inl α)) = pVec α
        rw [basisOfSubmoduleIsCompl_inl]
        exact congrArg Subtype.val (Module.Basis.span_apply hli_L (Sum.inl α))
      hbL_mix := fun i => by
        dsimp only [bL, bL_raw, eL]
        rw [Module.Basis.reindex_apply]
        change basisOfSubmoduleIsCompl hL_compl bL_sub bL_comp (Sum.inl (Sum.inr i)) = lVec i
        rw [basisOfSubmoduleIsCompl_inl]
        exact congrArg Subtype.val (Module.Basis.span_apply hli_L (Sum.inr i))
      hbR_inl := fun β => by
        dsimp only [bR, bR_raw, eR]
        rw [Module.Basis.reindex_apply]
        change basisOfSubmoduleIsCompl hR_compl bR_sub bR_comp (Sum.inl (Sum.inl β)) = qVec β
        rw [basisOfSubmoduleIsCompl_inl]
        exact congrArg Subtype.val (Module.Basis.span_apply hli_R (Sum.inl β))
      hbR_mix := fun i => by
        dsimp only [bR, bR_raw, eR]
        rw [Module.Basis.reindex_apply]
        change basisOfSubmoduleIsCompl hR_compl bR_sub bR_comp (Sum.inl (Sum.inr i)) = rVec i
        rw [basisOfSubmoduleIsCompl_inl]
        exact congrArg Subtype.val (Module.Basis.span_apply hli_R (Sum.inr i))
      cL := cL
      cR := cR
      hcL_inl := fun α => rfl
      hcL_mix := fun i => rfl
      hcL_ext := fun k => rfl
      hcR_inl := fun β => rfl
      hcR_mix := fun i => rfl
      hcR_ext := fun k => rfl }

end OneMarkerSetup

/-! ### 3. Bimodule Path Decomposition (`M → N`), Core Relations, and Strictness -/

section BimodulePaths
open scoped Classical

def listInl? {α β : Type*} : List (α ⊕ β) → Option (List α)
  | [] => some []
  | Sum.inl a :: w => (listInl? w).map (a :: ·)
  | Sum.inr _ :: _ => none

lemma listInl?_eq_some_iff {α β : Type*} (w : List (α ⊕ β)) (u : List α) :
    listInl? w = some u ↔ w = u.map Sum.inl := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => simp [listInl?]
    | cons a u => simp [listInl?]
  | cons x w ih =>
    cases x with
    | inl a =>
      cases u with
      | nil => simp [listInl?]
      | cons a' u' =>
        simp only [listInl?, Option.map_eq_some_iff, List.map_cons, List.cons.injEq,
          Sum.inl.injEq]
        constructor
        · rintro ⟨v, hv, rfl, rfl⟩
          exact ⟨rfl, (ih v).mp hv⟩
        · rintro ⟨rfl, hw⟩
          exact ⟨u', (ih u').mpr hw, rfl, rfl⟩
    | inr b =>
      cases u <;> simp [listInl?]

lemma listInl?_ne_none_of_inrCount_zero {α β : Type*} {w : List (α ⊕ β)}
    (hw : inrCount w = 0) : ∃ u : List α, listInl? w = some u := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x w ih =>
    cases x with
    | inl a =>
      obtain ⟨u, hu⟩ := ih hw
      exact ⟨a :: u, by simp [listInl?, hu]⟩
    | inr b =>
      simp at hw

def extractInrOne {α β : Type*} : List (α ⊕ β) → Option (List α × β × List α)
  | [] => none
  | Sum.inl a :: w => (extractInrOne w).map fun p => (a :: p.1, p.2.1, p.2.2)
  | Sum.inr b :: w => (listInl? w).map fun v => ([], b, v)

lemma extractInrOne_eq_some_iff {α β : Type*} (w : List (α ⊕ β)) (u : List α) (b : β)
    (v : List α) :
    extractInrOne w = some (u, b, v) ↔
      w = u.map Sum.inl ++ [Sum.inr b] ++ v.map Sum.inl := by
  induction w generalizing u with
  | nil =>
    cases u <;> simp [extractInrOne]
  | cons x w ih =>
    cases x with
    | inl a =>
      cases u with
      | nil => simp [extractInrOne]
      | cons a' u' =>
        simp only [extractInrOne, Option.map_eq_some_iff, List.map_cons, List.cons_append,
          List.cons.injEq, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨u₁, b₁, v₁⟩, hw, ⟨rfl, hu1⟩, hb1, hv1⟩
          dsimp only at hu1 hb1 hv1
          subst hu1 hb1 hv1
          exact ⟨rfl, (ih u₁).mp hw⟩
        · rintro ⟨rfl, hw⟩
          exact ⟨(u', b, v), (ih u').mpr hw, ⟨rfl, rfl⟩, rfl, rfl⟩
    | inr b' =>
      cases u with
      | nil =>
        simp only [extractInrOne, Option.map_eq_some_iff, List.map_nil, List.nil_append,
          List.singleton_append, List.cons.injEq, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨v', hv', -, rfl, rfl⟩
          exact ⟨rfl, (listInl?_eq_some_iff w v').mp hv'⟩
        · rintro ⟨rfl, hw⟩
          exact ⟨v, (listInl?_eq_some_iff w v).mpr hw, trivial, rfl, rfl⟩
      | cons a' u' =>
        simp [extractInrOne]

lemma extractInrOne_ne_none_of_inrCount_eq_one {α β : Type*} {w : List (α ⊕ β)}
    (hw : inrCount w = 1) : ∃ u b v, extractInrOne w = some (u, b, v) := by
  induction w with
  | nil => simp at hw
  | cons x w ih =>
    cases x with
    | inl a =>
      obtain ⟨u, b, v, huv⟩ := ih hw
      exact ⟨a :: u, b, v, by simp [extractInrOne, huv]⟩
    | inr b =>
      simp only [inrCount_inr, Nat.add_eq_right] at hw
      obtain ⟨v, hv⟩ := listInl?_ne_none_of_inrCount_zero hw
      exact ⟨[], b, v, by simp [extractInrOne, hv]⟩

lemma inrCount_eq_zero_of_mem_range_embedTape {K X : Type*} [CommSemiring K]
    (f : FreeAlgebra K X) :
    gradeProj inrCount 0 (embedTape f) = embedTape f := by
  rw [gradeProj_algHom (degX := fun _ : List X => 0) rfl (fun _ _ => rfl)
    rfl inrCount_append _ (fun x => by
      rw [embedTape_ι]
      exact gradeProj_eq_self_of_forall fun u hu => by
        rw [coeff_ι] at hu
        split_ifs at hu with h
        · subst h; rfl
        · exact absurd rfl hu)]
  congr 1
  exact gradeProj_eq_self_of_forall fun _ _ => rfl

lemma exists_embedTape_of_inrCount_zero {K X : Type*} [CommSemiring K]
    {f : FreeAlgebra K (X ⊕ Unit)} (hf : gradeProj inrCount 0 f = f) :
    ∃ s : FreeAlgebra K X, embedTape s = f := by
  have hterm : ∀ w ∈ (toMA f).coeff.support,
      ∃ u : List X, FreeMonoid.toList w = u.map Sum.inl := by
    intro w hw
    have hm : inrCount (FreeMonoid.toList w) = 0 :=
      forall_of_gradeProj_eq_self hf (FreeMonoid.toList w) (Finsupp.mem_support_iff.mp hw)
    obtain ⟨u, hu⟩ := listInl?_ne_none_of_inrCount_zero hm
    exact ⟨u, (listInl?_eq_some_iff _ u).mp hu⟩
  let s : FreeAlgebra K X :=
    ∑ w ∈ (toMA f).coeff.support.attach,
      (toMA f).coeff w.1 • evalWord (K := K) (hterm w.1 w.2).choose
  refine ⟨s, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← sum_coeff_evalWord f]
  rw [← Finset.sum_attach (toMA f).coeff.support]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, embedTape_evalWord, ← (hterm w.1 w.2).choose_spec]

/-! #### Weights `wtB` and `wtA` -/

def genWtB {X : Type*} (d_tape : ℕ) : (X ⊕ Unit) → ℕ
  | Sum.inl _ => d_tape
  | Sum.inr () => 1

def wtB {X : Type*} (d_tape : ℕ) : List (X ⊕ Unit) → ℕ :=
  wordWt (genWtB d_tape)

def genWtA {X Rule : Type*} (d_tape : ℕ) : (X ⊕ Rule) → ℕ
  | Sum.inl _ => d_tape
  | Sum.inr _ => d_tape + 1

def wtA {X Rule : Type*} (d_tape : ℕ) : List (X ⊕ Rule) → ℕ :=
  wordWt (genWtA d_tape)

lemma wtB_one_eq_length {X : Type*} (w : List (X ⊕ Unit)) :
    wtB 1 w = w.length := by
  unfold wtB
  have h : genWtB (X := X) 1 = fun _ => 1 := by
    ext x
    cases x <;> rfl
  rw [h, wordWt_one_eq_length]

lemma wtB_append {X : Type*} (d_tape : ℕ) (u v : List (X ⊕ Unit)) :
    wtB d_tape (u ++ v) = wtB d_tape u + wtB d_tape v :=
  wordWt_append _ u v

lemma wtA_append {X Rule : Type*} (d_tape : ℕ) (u v : List (X ⊕ Rule)) :
    wtA d_tape (u ++ v) = wtA d_tape u + wtA d_tape v :=
  wordWt_append _ u v

lemma wtB_pos {X : Type*} {d_tape : ℕ} (hd : 0 < d_tape) (g : X ⊕ Unit) :
    0 < genWtB d_tape g := by
  cases g <;> simp [genWtB, hd]

lemma wtA_pos {X Rule : Type*} {d_tape : ℕ} (hd : 0 < d_tape) (g : X ⊕ Rule) :
    0 < genWtA d_tape g := by
  cases g <;> simp [genWtA, hd]

lemma wtB_map_inl {X : Type*} (d_tape : ℕ) (w : List X) :
    wtB d_tape (w.map Sum.inl) = d_tape * w.length := by
  induction w with
  | nil => simp [wtB]
  | cons x w ih =>
    simp only [List.map_cons, wtB, wordWt_cons, genWtB, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_succ]
    omega

lemma wtA_map_inl {X Rule : Type*} (d_tape : ℕ) (w : List X) :
    wtA d_tape (w.map Sum.inl : List (X ⊕ Rule)) = d_tape * w.length := by
  induction w with
  | nil => simp [wtA]
  | cons x w ih =>
    simp only [List.map_cons, wtA, wordWt_cons, genWtA, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_succ]
    omega

lemma wtDeg_wtB_embedTape_le {K X : Type*} [CommSemiring K] (d_tape : ℕ)
    (s : FreeAlgebra K X) :
    wtDeg (wtB d_tape) (embedTape s) ≤ d_tape * polyDeg s := by
  rw [wtDeg_le_iff]
  intro w hw
  by_cases hm : inrCount w = 0
  · obtain ⟨u, hu⟩ := listInl?_ne_none_of_inrCount_zero hm
    have hwu := (listInl?_eq_some_iff w u).mp hu
    subst hwu
    rw [coeff_embedTape]
    apply coeff_eq_zero_of_polyDeg_lt
    rw [wtB_map_inl] at hw
    exact Nat.lt_of_mul_lt_mul_left hw
  · exact coeff_embedTape_eq_zero_of_inrCount_pos (Nat.pos_of_ne_zero hm) s

lemma wtPart_wtB_embedTape_mul {K X : Type*} [CommSemiring K] {d_tape : ℕ} (hd : 0 < d_tape)
    (n : ℕ) (s : FreeAlgebra K X) :
    wtPart (wtB d_tape) (d_tape * n) (embedTape s) = embedTape (homogPart n s) := by
  apply ext_coeff
  intro w
  rw [coeff_gradeProj]
  by_cases hm : inrCount w = 0
  · obtain ⟨u, hu⟩ := listInl?_ne_none_of_inrCount_zero hm
    have hwu := (listInl?_eq_some_iff w u).mp hu
    subst hwu
    rw [wtB_map_inl, coeff_embedTape, coeff_embedTape, coeff_homogPart]
    have hmul_eq : d_tape * u.length = d_tape * n ↔ u.length = n :=
      mul_right_inj' (Nat.ne_of_gt hd)
    simp [hmul_eq]
  · rw [coeff_embedTape_eq_zero_of_inrCount_pos (Nat.pos_of_ne_zero hm) _,
      coeff_embedTape_eq_zero_of_inrCount_pos (Nat.pos_of_ne_zero hm) _, ite_self]

lemma wtPart_wtB_embedTape_eq_self_of_homog {K X : Type*} [CommSemiring K] (d_tape : ℕ)
    {n : ℕ} {s : FreeAlgebra K X} (hs : homogPart n s = s) :
    wtPart (wtB d_tape) (d_tape * n) (embedTape s) = embedTape s := by
  apply gradeProj_eq_self_of_forall
  intro w hw
  have hm : inrCount w = 0 := by
    by_contra hm0
    exact hw (coeff_embedTape_eq_zero_of_inrCount_pos (Nat.pos_of_ne_zero hm0) s)
  obtain ⟨u, hu⟩ := listInl?_ne_none_of_inrCount_zero hm
  have hwu := (listInl?_eq_some_iff w u).mp hu
  subst hwu
  rw [coeff_embedTape] at hw
  rw [homogPart_eq_gradeProj] at hs
  have hlen : u.length = n := forall_of_gradeProj_eq_self hs u hw
  rw [wtB_map_inl, hlen]

/-! #### Adapted Evaluation and Bases `M`, `N` -/

namespace OneMarkerDecomp

abbrev LIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) : Type _ :=
  Fin D.a ⊕ Fin D.m ⊕ Fin (Module.finrank K D.L_comp)

abbrev RIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) : Type _ :=
  Fin D.b ⊕ Fin D.m ⊕ Fin (Module.finrank K D.R_comp)

abbrev RuleIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) : Type :=
  Fin D.a ⊕ Fin D.b ⊕ Fin D.m

abbrev CoreIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) : Type :=
  Fin D.a × List (Fin D.m) × Fin D.b

noncomputable instance instFintypeLIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) : Fintype D.LIdx := by
  unfold LIdx; infer_instance

noncomputable instance instDecidableEqLIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) : DecidableEq D.LIdx := by
  unfold LIdx; infer_instance

noncomputable instance instFintypeRIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) : Fintype D.RIdx := by
  unfold RIdx; infer_instance

noncomputable instance instDecidableEqRIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) : DecidableEq D.RIdx := by
  unfold RIdx; infer_instance

lemma card_LIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Fintype.card D.LIdx = Fintype.card X := by
  have h := Module.finrank_eq_card_basis D.bL
  rw [Module.finrank_pi] at h
  exact h.symm

lemma card_RIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Fintype.card D.RIdx = Fintype.card X := by
  have h := Module.finrank_eq_card_basis D.bR
  rw [Module.finrank_pi] at h
  exact h.symm

lemma card_RuleIdx {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Fintype.card D.RuleIdx = D.q := by
  have hsum := D.hsum_dim
  simp only [RuleIdx, Fintype.card_sum, Fintype.card_fin]
  omega

def pureL {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (α : Fin D.a) : D.LIdx :=
  Sum.inl α

def mixL {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (i : Fin D.m) : D.LIdx :=
  Sum.inr (Sum.inl i)

def pureR {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (β : Fin D.b) : D.RIdx :=
  Sum.inl β

def mixR {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (i : Fin D.m) : D.RIdx :=
  Sum.inr (Sum.inl i)

noncomputable def equivL {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    FreeAlgebra K D.LIdx ≃ₐ[K] FreeAlgebra K X :=
  affineBasisEquiv D.bL D.cL

noncomputable def equivL₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    FreeAlgebra K D.LIdx ≃ₐ[K] FreeAlgebra K X :=
  affineBasisEquiv D.bL 0

noncomputable def equivR {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    FreeAlgebra K D.RIdx ≃ₐ[K] FreeAlgebra K X :=
  affineBasisEquiv D.bR D.cR

noncomputable def equivR₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    FreeAlgebra K D.RIdx ≃ₐ[K] FreeAlgebra K X :=
  affineBasisEquiv D.bR 0

noncomputable def ruleBasis {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Module.Basis D.RuleIdx K W := by
  let V_L := W ⊓ leftMarkerSpace K X
  let V_R := W ⊓ rightMarkerSpace K X
  let W_pure : Submodule K W := (V_L ⊔ V_R).comap W.subtype
  let v : D.RuleIdx → W := fun ρ => match ρ with
    | Sum.inl α => ⟨(D.bVL α).1, (D.bVL α).2.1⟩
    | Sum.inr (Sum.inl β) => ⟨(D.bVR β).1, (D.bVR β).2.1⟩
    | Sum.inr (Sum.inr i) => (D.bWmix i).1
  have hVL_inf_VR : V_L ⊓ V_R = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hmem : y ∈ leftMarkerSpace K X ⊓ rightMarkerSpace K X := ⟨hy.1.2, hy.2.2⟩
    rwa [leftMarkerSpace_inf_rightMarkerSpace] at hmem
  have hv_indep : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s c hsum
    let sL := s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let sR := s.preimage (fun β => Sum.inr (Sum.inl β)) (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))
    let sM := s.preimage (fun i => Sum.inr (Sum.inr i)) (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))
    let wL : W := ∑ α ∈ sL, c (Sum.inl α) • ⟨(D.bVL α).1, (D.bVL α).2.1⟩
    let wR : W := ∑ β ∈ sR, c (Sum.inr (Sum.inl β)) • ⟨(D.bVR β).1, (D.bVR β).2.1⟩
    let wM : W := ∑ i ∈ sM, c (Sum.inr (Sum.inr i)) • (D.bWmix i).1
    have hwL_mem : wL.1 ∈ V_L := by
      dsimp only [wL]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Submodule.sum_mem _ fun α _ => ?_
      rw [SetLike.val_smul]
      exact Submodule.smul_mem _ _ (D.bVL α).2
    have hwR_mem : wR.1 ∈ V_R := by
      dsimp only [wR]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Submodule.sum_mem _ fun β _ => ?_
      rw [SetLike.val_smul]
      exact Submodule.smul_mem _ _ (D.bVR β).2
    have hwPure_mem : wL + wR ∈ W_pure :=
      Submodule.add_mem _ (Submodule.mem_sup_left hwL_mem) (Submodule.mem_sup_right hwR_mem)
    have hwM_mem : wM ∈ D.W_mix :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (D.bWmix i).2
    have hsplit : ∑ x ∈ s, c x • v x = (wL + wR) + wM := by
      have h1 : wL = ∑ x ∈ s.filter (fun x => Sum.isLeft x), c x • v x := by
        dsimp only [wL, sL]
        refine Finset.sum_bij (fun α _ => Sum.inl α)
          (fun α h => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp h, rfl⟩)
          (fun _ _ _ _ h => Sum.inl.inj h)
          (fun x hx => by
            rcases x with α | β | i
            · exact ⟨α, Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1, rfl⟩
            · simp at hx
            · simp at hx)
          (fun _ _ => rfl)
      have h2 : wR = ∑ x ∈ s.filter (fun x => match x with | Sum.inr (Sum.inl _) => True | _ => False),
          c x • v x := by
        dsimp only [wR, sR]
        refine Finset.sum_bij (fun β _ => Sum.inr (Sum.inl β))
          (fun β h => Finset.mem_filter.mpr
            ⟨(Finset.mem_preimage (f := fun β => Sum.inr (Sum.inl β))).mp h, by simp⟩)
          (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))
          (fun x hx => by
            rcases x with α | β | i
            · simp at hx
            · exact ⟨β, Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1, rfl⟩
            · simp at hx)
          (fun _ _ => rfl)
      have h3 : wM = ∑ x ∈ s.filter (fun x => match x with | Sum.inr (Sum.inr _) => True | _ => False),
          c x • v x := by
        dsimp only [wM, sM]
        refine Finset.sum_bij (fun i _ => Sum.inr (Sum.inr i))
          (fun i h => Finset.mem_filter.mpr
            ⟨(Finset.mem_preimage (f := fun i => Sum.inr (Sum.inr i))).mp h, by simp⟩)
          (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))
          (fun x hx => by
            rcases x with α | β | i
            · simp at hx
            · simp at hx
            · exact ⟨i, Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1, rfl⟩)
          (fun _ _ => rfl)
      rw [h1, h2, h3]
      have hpart : ∀ x ∈ s, (Sum.isLeft x : Prop) ∨
          (match x with | Sum.inr (Sum.inl _) => True | _ => False) ∨
          (match x with | Sum.inr (Sum.inr _) => True | _ => False) := by
        intro x _; rcases x with α | β | i <;> simp
      have hpart2 : ∑ x ∈ s, c x • v x =
          ∑ x ∈ s.filter (fun x => Sum.isLeft x), c x • v x +
          ∑ x ∈ s.filter (fun x => ¬ Sum.isLeft x), c x • v x :=
        (Finset.sum_filter_add_sum_filter_not s (fun x => (Sum.isLeft x : Prop)) _).symm
      rw [hpart2, add_assoc]
      congr 1
      have hsub_eq : s.filter (fun x => ¬ Sum.isLeft x) =
          (s.filter (fun x => match x with | Sum.inr (Sum.inl _) => True | _ => False)) ∪
          (s.filter (fun x => match x with | Sum.inr (Sum.inr _) => True | _ => False)) := by
        ext x
        rcases x with α | β | i <;> simp
      have hdisj_f : Disjoint
          (s.filter (fun x => match x with | Sum.inr (Sum.inl _) => True | _ => False))
          (s.filter (fun x => match x with | Sum.inr (Sum.inr _) => True | _ => False)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases x with α | β | i <;> simp at hx1 hx2
      rw [hsub_eq, Finset.sum_union hdisj_f]
    have hzero : (wL + wR) + wM = 0 := hsplit.symm.trans hsum
    have hwM_zero : wM = 0 := by
      have hmem : wM ∈ W_pure ⊓ D.W_mix := by
        refine ⟨?_, hwM_mem⟩
        have heq : wM = -(wL + wR) := eq_neg_of_add_eq_zero_right hzero
        rw [heq]
        exact Submodule.neg_mem _ hwPure_mem
      rw [D.hWmix_compl.inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hwLR_zero : wL + wR = 0 := by simpa [hwM_zero] using hzero
    have hwL_zero : wL = 0 := by
      have hmem : wL.1 ∈ V_L ⊓ V_R := by
        refine ⟨hwL_mem, ?_⟩
        have heq : wL.1 = -wR.1 := by
          have := congrArg (fun z : W => z.1) hwLR_zero
          exact eq_neg_of_add_eq_zero_left this
        rw [heq]
        exact Submodule.neg_mem _ hwR_mem
      rw [hVL_inf_VR, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hwR_zero : wR = 0 := by simpa [hwL_zero] using hwLR_zero
    have hcL : ∀ α ∈ sL, c (Sum.inl α) = 0 := by
      have hz : ∑ α ∈ sL, c (Sum.inl α) • D.bVL α = 0 := by
        apply Subtype.ext
        have h0 := congrArg (fun z : W => z.1) hwL_zero
        dsimp only [wL] at h0
        rw [AddSubmonoidClass.coe_finsetSum] at h0
        simp_rw [SetLike.val_smul] at h0
        change (∑ α ∈ sL, c (Sum.inl α) • D.bVL α).1 = 0
        rw [AddSubmonoidClass.coe_finsetSum]
        simp_rw [SetLike.val_smul]
        exact h0
      intro α hα
      have hrep := congrArg (fun z => D.bVL.repr z α) hz
      rw [map_sum, map_zero, FunLike.coe_sum, Finset.sum_apply] at hrep
      simp only [map_smul, D.bVL.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, FunLike.coe_zero, Pi.zero_apply] at hrep
      rw [Finset.sum_eq_single α] at hrep
      · simpa using hrep
      · intro α' _ hne; simp [hne, Ne.symm]
      · intro hnot; exact absurd hα hnot
    have hcR : ∀ β ∈ sR, c (Sum.inr (Sum.inl β)) = 0 := by
      have hz : ∑ β ∈ sR, c (Sum.inr (Sum.inl β)) • D.bVR β = 0 := by
        apply Subtype.ext
        have h0 := congrArg (fun z : W => z.1) hwR_zero
        dsimp only [wR] at h0
        rw [AddSubmonoidClass.coe_finsetSum] at h0
        simp_rw [SetLike.val_smul] at h0
        change (∑ β ∈ sR, c (Sum.inr (Sum.inl β)) • D.bVR β).1 = 0
        rw [AddSubmonoidClass.coe_finsetSum]
        simp_rw [SetLike.val_smul]
        exact h0
      intro β hβ
      have hrep := congrArg (fun z => D.bVR.repr z β) hz
      rw [map_sum, map_zero, FunLike.coe_sum, Finset.sum_apply] at hrep
      simp only [map_smul, D.bVR.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, FunLike.coe_zero, Pi.zero_apply] at hrep
      rw [Finset.sum_eq_single β] at hrep
      · simpa using hrep
      · intro β' _ hne; simp [hne.symm]
      · intro hnot; exact absurd hβ hnot
    have hcM : ∀ i ∈ sM, c (Sum.inr (Sum.inr i)) = 0 := by
      have hz : ∑ i ∈ sM, c (Sum.inr (Sum.inr i)) • D.bWmix i = 0 := by
        apply Subtype.ext
        have h0 := hwM_zero
        dsimp only [wM] at h0
        change (∑ i ∈ sM, c (Sum.inr (Sum.inr i)) • D.bWmix i).1 = 0
        rw [AddSubmonoidClass.coe_finsetSum]
        simp_rw [SetLike.val_smul]
        exact h0
      intro i hi
      have hrep := congrArg (fun z => D.bWmix.repr z i) hz
      rw [map_sum, map_zero, FunLike.coe_sum, Finset.sum_apply] at hrep
      simp only [map_smul, D.bWmix.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, FunLike.coe_zero, Pi.zero_apply] at hrep
      rw [Finset.sum_eq_single i] at hrep
      · simpa using hrep
      · intro j _ hne; simp [hne.symm]
      · intro hnot; exact absurd hi hnot
    intro x hx
    rcases x with α | β | i
    · exact hcL α (Finset.mem_preimage.mpr hx)
    · exact hcR β (Finset.mem_preimage.mpr hx)
    · exact hcM i (Finset.mem_preimage.mpr hx)
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro w _
    have hsup : w ∈ W_pure ⊔ D.W_mix := by rw [D.hWmix_compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hsup with ⟨wP, hwP, wM, hwM, rfl⟩
    have hwP' : wP.1 ∈ V_L ⊔ V_R := hwP
    rcases Submodule.mem_sup.mp hwP' with ⟨yL, hyL, yR, hyR, hyLR⟩
    have hyL_span : (⟨yL, hyL.1⟩ : W) ∈ Submodule.span K (Set.range v) := by
      have hr : (⟨yL, hyL⟩ : V_L) = ∑ α ∈ (D.bVL.repr ⟨yL, hyL⟩).support,
          D.bVL.repr ⟨yL, hyL⟩ α • D.bVL α := by
        have h1 := (D.bVL.linearCombination_repr ⟨yL, hyL⟩).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      have hval : (⟨yL, hyL.1⟩ : W) = ∑ α ∈ (D.bVL.repr ⟨yL, hyL⟩).support,
          D.bVL.repr ⟨yL, hyL⟩ α • v (Sum.inl α) := by
        apply Subtype.ext
        have hr' := congrArg Subtype.val hr
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hr' ⊢
        exact hr'
      rw [hval]
      exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl α, rfl⟩)
    have hyR_span : (⟨yR, hyR.1⟩ : W) ∈ Submodule.span K (Set.range v) := by
      have hr : (⟨yR, hyR⟩ : V_R) = ∑ β ∈ (D.bVR.repr ⟨yR, hyR⟩).support,
          D.bVR.repr ⟨yR, hyR⟩ β • D.bVR β := by
        have h1 := (D.bVR.linearCombination_repr ⟨yR, hyR⟩).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      have hval : (⟨yR, hyR.1⟩ : W) = ∑ β ∈ (D.bVR.repr ⟨yR, hyR⟩).support,
          D.bVR.repr ⟨yR, hyR⟩ β • v (Sum.inr (Sum.inl β)) := by
        apply Subtype.ext
        have hr' := congrArg Subtype.val hr
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hr' ⊢
        exact hr'
      rw [hval]
      exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr (Sum.inl β), rfl⟩)
    have hwP_eq : wP = ⟨yL, hyL.1⟩ + ⟨yR, hyR.1⟩ := Subtype.ext hyLR.symm
    have hwM_span : wM ∈ Submodule.span K (Set.range v) := by
      have hr : (⟨wM, hwM⟩ : D.W_mix) = ∑ i ∈ (D.bWmix.repr ⟨wM, hwM⟩).support,
          D.bWmix.repr ⟨wM, hwM⟩ i • D.bWmix i := by
        have h1 := (D.bWmix.linearCombination_repr ⟨wM, hwM⟩).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      have hval : wM = ∑ i ∈ (D.bWmix.repr ⟨wM, hwM⟩).support,
          D.bWmix.repr ⟨wM, hwM⟩ i • v (Sum.inr (Sum.inr i)) := by
        have hr' := congrArg Subtype.val hr
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hr' ⊢
        exact hr'
      rw [hval]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr (Sum.inr i), rfl⟩)
    rw [hwP_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hyL_span hyR_span) hwM_span
  exact Module.Basis.mk hv_indep hv_span

@[simp]
lemma ruleBasis_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (α : Fin D.a) :
    (D.ruleBasis (Sum.inl α)).1 = (D.bVL α).1 := by
  dsimp only [ruleBasis]
  rw [Module.Basis.mk_apply]

@[simp]
lemma ruleBasis_inr_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (β : Fin D.b) :
    (D.ruleBasis (Sum.inr (Sum.inl β))).1 = (D.bVR β).1 := by
  dsimp only [ruleBasis]
  rw [Module.Basis.mk_apply]

@[simp]
lemma ruleBasis_inr_inr {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (i : Fin D.m) :
    (D.ruleBasis (Sum.inr (Sum.inr i))).1 = (D.bWmix i).1.1 := by
  dsimp only [ruleBasis]
  rw [Module.Basis.mk_apply]

noncomputable def embedTapeA {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    FreeAlgebra K X →ₐ[K] FreeAlgebra K (X ⊕ D.RuleIdx) :=
  FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x))

@[simp]
lemma embedTapeA_ι {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (x : X) :
    D.embedTapeA (FreeAlgebra.ι K x) = FreeAlgebra.ι K (Sum.inl x) :=
  FreeAlgebra.lift_ι_apply _ _

lemma embedTapeA_evalWord {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (w : List X) :
    D.embedTapeA (evalWord w) = evalWord (w.map Sum.inl) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons x w ih => simp [evalWord_cons, ih]

lemma coeff_embedTapeA {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (w : List X) (f : FreeAlgebra K X) :
    coeff (w.map Sum.inl : List (X ⊕ D.RuleIdx)) (D.embedTapeA f) = coeff w f := by
  conv_lhs => rw [← sum_coeff_evalWord f, map_sum, coeff_sum]
  conv_rhs => rw [← sum_coeff_evalWord f, coeff_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, coeff_smul, coeff_smul, D.embedTapeA_evalWord, coeff_evalWord, coeff_evalWord]
  have hinj : (FreeMonoid.toList u).map (Sum.inl : X → X ⊕ D.RuleIdx) = w.map Sum.inl ↔
      FreeMonoid.toList u = w :=
    List.map_injective_iff.mpr Sum.inl_injective |>.eq_iff
  by_cases h : FreeMonoid.toList u = w
  · rw [ite_eq_left (hinj.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hinj.mp h), ite_eq_right h]

lemma wtDeg_wtA_embedTapeA_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ) (s : FreeAlgebra K X) :
    wtDeg (wtA d_tape) (D.embedTapeA s) ≤ d_tape * polyDeg s := by
  rw [wtDeg_le_iff]
  intro w hw
  by_cases hm : inrCount w = 0
  · obtain ⟨u, hu⟩ := listInl?_ne_none_of_inrCount_zero hm
    have hwu := (listInl?_eq_some_iff w u).mp hu
    subst hwu
    rw [D.coeff_embedTapeA]
    apply coeff_eq_zero_of_polyDeg_lt
    rw [wtA_map_inl] at hw
    exact Nat.lt_of_mul_lt_mul_left hw
  · have hm0 : gradeProj inrCount 0 (D.embedTapeA s) = D.embedTapeA s := by
      rw [gradeProj_algHom (degX := fun _ : List X => 0) rfl (fun _ _ => rfl)
        rfl inrCount_append _ (fun x => by
          rw [D.embedTapeA_ι]
          exact gradeProj_eq_self_of_forall fun u hu => by
            rw [coeff_ι] at hu
            split_ifs at hu with h
            · subst h; rfl
            · exact absurd rfl hu)]
      congr 1
      exact gradeProj_eq_self_of_forall fun _ _ => rfl
    have h0 := congrArg (coeff w) hm0
    rw [coeff_gradeProj, ite_eq_right (fun h => hm h)] at h0
    exact h0.symm

noncomputable def evalAdapted {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    FreeAlgebra K (X ⊕ D.RuleIdx) →ₐ[K] FreeAlgebra K (X ⊕ Unit) :=
  FreeAlgebra.lift K (fun g => match g with
    | Sum.inl x => FreeAlgebra.ι K (Sum.inl x)
    | Sum.inr ρ => (D.ruleBasis ρ).1 + lam (D.ruleBasis ρ) • markerZ K X)

noncomputable def evalAdapted₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    FreeAlgebra K (X ⊕ D.RuleIdx) →ₐ[K] FreeAlgebra K (X ⊕ Unit) :=
  FreeAlgebra.lift K (fun g => match g with
    | Sum.inl x => FreeAlgebra.ι K (Sum.inl x)
    | Sum.inr ρ => (D.ruleBasis ρ).1)

@[simp]
lemma evalAdapted_embedTapeA {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (s : FreeAlgebra K X) :
    D.evalAdapted (D.embedTapeA s) = embedTape s := by
  induction s using FreeAlgebra.induction with
  | grade0 c => simp [AlgHom.commutes]
  | grade1 x => simp [evalAdapted, embedTapeA, embedTape]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

@[simp]
lemma evalAdapted₀_embedTapeA {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (s : FreeAlgebra K X) :
    D.evalAdapted₀ (D.embedTapeA s) = embedTape s := by
  induction s using FreeAlgebra.induction with
  | grade0 c => simp [AlgHom.commutes]
  | grade1 x => simp [evalAdapted₀, embedTapeA, embedTape]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

lemma evalAdapted_mem_oneMarkerSubalgebra {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (f : FreeAlgebra K (X ⊕ D.RuleIdx)) :
    D.evalAdapted f ∈ oneMarkerSubalgebra W lam := by
  induction f using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | grade1 g =>
    cases g with
    | inl x =>
      simp only [evalAdapted, FreeAlgebra.lift_ι_apply]
      exact Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)
    | inr ρ =>
      simp only [evalAdapted, FreeAlgebra.lift_ι_apply]
      exact Algebra.subset_adjoin (Or.inr ⟨D.ruleBasis ρ, rfl⟩)
  | mul x y ihx ihy =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ihx ihy
  | add x y ihx ihy =>
    rw [map_add]
    exact Subalgebra.add_mem _ ihx ihy

lemma evalAdapted_inr_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (α : Fin D.a) :
    D.evalAdapted (FreeAlgebra.ι K (Sum.inr (Sum.inl α))) =
      embedTape (D.equivL (FreeAlgebra.ι K (D.pureL α))) * markerZ K X := by
  simp only [evalAdapted, FreeAlgebra.lift_ι_apply, ruleBasis_inl]
  have hsub : D.ruleBasis (Sum.inl α) = ⟨(D.bVL α).1, (D.bVL α).2.1⟩ :=
    Subtype.ext (D.ruleBasis_inl α)
  rw [hsub, ← D.hcL_inl α, D.hpVec α]
  dsimp only [mkLeft, LinearMap.coe_mk, AddHom.coe_mk, equivL, pureL]
  rw [affineBasisEquiv_ι, D.hbL_inl α, map_add, map_smul, map_one, add_mul, smul_mul_assoc, one_mul]

lemma evalAdapted_inr_inr_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (β : Fin D.b) :
    D.evalAdapted (FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β)))) =
      markerZ K X * embedTape (D.equivR (FreeAlgebra.ι K (D.pureR β))) := by
  simp only [evalAdapted, FreeAlgebra.lift_ι_apply, ruleBasis_inr_inl]
  have hsub : D.ruleBasis (Sum.inr (Sum.inl β)) = ⟨(D.bVR β).1, (D.bVR β).2.1⟩ :=
    Subtype.ext (D.ruleBasis_inr_inl β)
  rw [hsub, ← D.hcR_inl β, D.hqVec β]
  dsimp only [mkRight, LinearMap.coe_mk, AddHom.coe_mk, equivR, pureR]
  rw [affineBasisEquiv_ι, D.hbR_inl β, map_add, map_smul, map_one, mul_add, mul_smul_comm, mul_one]

lemma evalAdapted_inr_inr_inr {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (i : Fin D.m) :
    D.evalAdapted (FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr i)))) =
      embedTape (D.equivL (FreeAlgebra.ι K (D.mixL i))) * markerZ K X -
      markerZ K X * embedTape (D.equivR (FreeAlgebra.ι K (D.mixR i))) := by
  simp only [evalAdapted, FreeAlgebra.lift_ι_apply, ruleBasis_inr_inr]
  have hsub : D.ruleBasis (Sum.inr (Sum.inr i)) = (D.bWmix i).1 :=
    Subtype.ext (D.ruleBasis_inr_inr i)
  rw [hsub, ← D.hcL_mix i, D.hWmixVec i]
  dsimp only [mkLeft, mkRight, LinearMap.coe_mk, AddHom.coe_mk, equivL, equivR, mixL, mixR]
  rw [affineBasisEquiv_ι, affineBasisEquiv_ι, D.hbL_mix i, D.hbR_mix i, D.hcR_mix i]
  simp only [zero_smul, add_zero, map_add, map_smul, map_one, add_mul, smul_mul_assoc, one_mul]
  abel

lemma evalAdapted₀_inr_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (α : Fin D.a) :
    D.evalAdapted₀ (FreeAlgebra.ι K (Sum.inr (Sum.inl α))) =
      embedTape (D.equivL₀ (FreeAlgebra.ι K (D.pureL α))) * markerZ K X := by
  simp only [evalAdapted₀, FreeAlgebra.lift_ι_apply, ruleBasis_inl, D.hpVec α]
  dsimp only [mkLeft, LinearMap.coe_mk, AddHom.coe_mk, equivL₀, pureL]
  rw [affineBasisEquiv_ι, D.hbL_inl α]
  simp

lemma evalAdapted₀_inr_inr_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (β : Fin D.b) :
    D.evalAdapted₀ (FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β)))) =
      markerZ K X * embedTape (D.equivR₀ (FreeAlgebra.ι K (D.pureR β))) := by
  simp only [evalAdapted₀, FreeAlgebra.lift_ι_apply, ruleBasis_inr_inl, D.hqVec β]
  dsimp only [mkRight, LinearMap.coe_mk, AddHom.coe_mk, equivR₀, pureR]
  rw [affineBasisEquiv_ι, D.hbR_inl β]
  simp

lemma evalAdapted₀_inr_inr_inr {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (i : Fin D.m) :
    D.evalAdapted₀ (FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr i)))) =
      embedTape (D.equivL₀ (FreeAlgebra.ι K (D.mixL i))) * markerZ K X -
      markerZ K X * embedTape (D.equivR₀ (FreeAlgebra.ι K (D.mixR i))) := by
  simp only [evalAdapted₀, FreeAlgebra.lift_ι_apply, ruleBasis_inr_inr, D.hWmixVec i]
  dsimp only [mkLeft, mkRight, LinearMap.coe_mk, AddHom.coe_mk, equivL₀, equivR₀, mixL, mixR]
  rw [affineBasisEquiv_ι, affineBasisEquiv_ι, D.hbL_mix i, D.hbR_mix i]
  simp

lemma gradeProj_inrCount_evalAdapted {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (k : ℕ)
    (f : FreeAlgebra K (X ⊕ D.RuleIdx)) :
    gradeProj inrCount k (D.evalAdapted f) = D.evalAdapted (gradeProj inrCount k f) := by
  refine gradeProj_algHom rfl inrCount_append rfl inrCount_append D.evalAdapted ?_ k f
  intro g
  have h1_z : gradeProj inrCount 1 (markerZ K X) = markerZ K X :=
    gradeProj_eq_self_of_forall fun u hu => by
      rw [markerZ, coeff_ι] at hu
      split_ifs at hu with h
      · subst h; simp
      · exact absurd rfl hu
  have h0_L : ∀ s : FreeAlgebra K X, gradeProj inrCount 0 (embedTape s) = embedTape s :=
    inrCount_eq_zero_of_mem_range_embedTape
  cases g with
  | inl x =>
    simp only [evalAdapted, FreeAlgebra.lift_ι_apply]
    exact gradeProj_eq_self_of_forall fun u hu => by
      rw [coeff_ι] at hu
      split_ifs at hu with h
      · subst h; rfl
      · exact absurd rfl hu
  | inr ρ =>
    simp only [inrCount_inr, inrCount_nil, zero_add]
    rcases ρ with α | β | i
    · rw [D.evalAdapted_inr_inl]
      exact gradeProj_mul_of_add inrCount_append (h0_L _) h1_z
    · rw [D.evalAdapted_inr_inr_inl]
      exact gradeProj_mul_of_add inrCount_append h1_z (h0_L _)
    · rw [D.evalAdapted_inr_inr_inr, map_sub]
      rw [gradeProj_mul_of_add inrCount_append (h0_L _) h1_z,
        gradeProj_mul_of_add inrCount_append h1_z (h0_L _)]

lemma gradeProj_inrCount_evalAdapted₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (k : ℕ)
    (f : FreeAlgebra K (X ⊕ D.RuleIdx)) :
    gradeProj inrCount k (D.evalAdapted₀ f) = D.evalAdapted₀ (gradeProj inrCount k f) := by
  refine gradeProj_algHom rfl inrCount_append rfl inrCount_append D.evalAdapted₀ ?_ k f
  intro g
  have h1_z : gradeProj inrCount 1 (markerZ K X) = markerZ K X :=
    gradeProj_eq_self_of_forall fun u hu => by
      rw [markerZ, coeff_ι] at hu
      split_ifs at hu with h
      · subst h; simp
      · exact absurd rfl hu
  have h0_L : ∀ s : FreeAlgebra K X, gradeProj inrCount 0 (embedTape s) = embedTape s :=
    inrCount_eq_zero_of_mem_range_embedTape
  cases g with
  | inl x =>
    simp only [evalAdapted₀, FreeAlgebra.lift_ι_apply]
    exact gradeProj_eq_self_of_forall fun u hu => by
      rw [coeff_ι] at hu
      split_ifs at hu with h
      · subst h; rfl
      · exact absurd rfl hu
  | inr ρ =>
    simp only [inrCount_inr, inrCount_nil, zero_add]
    rcases ρ with α | β | i
    · rw [D.evalAdapted₀_inr_inl]
      exact gradeProj_mul_of_add inrCount_append (h0_L _) h1_z
    · rw [D.evalAdapted₀_inr_inr_inl]
      exact gradeProj_mul_of_add inrCount_append h1_z (h0_L _)
    · rw [D.evalAdapted₀_inr_inr_inr, map_sub]
      rw [gradeProj_mul_of_add inrCount_append (h0_L _) h1_z,
        gradeProj_mul_of_add inrCount_append h1_z (h0_L _)]

end OneMarkerDecomp

def M_sub (K X Rule : Type*) [Field K] : Submodule K (FreeAlgebra K (X ⊕ Rule)) where
  carrier := { x | gradeProj inrCount 1 x = x }
  zero_mem' := map_zero _
  add_mem' ha hb := by change gradeProj inrCount 1 _ = _; rw [map_add, ha, hb]
  smul_mem' c a ha := by change gradeProj inrCount 1 _ = _; rw [map_smul, ha]

def N_sub (K X : Type*) [Field K] : Submodule K (FreeAlgebra K (X ⊕ Unit)) :=
  M_sub K X Unit

lemma mem_M_sub_iff {K X Rule : Type*} [Field K] (x : FreeAlgebra K (X ⊕ Rule)) :
    x ∈ M_sub K X Rule ↔ gradeProj inrCount 1 x = x := Iff.rfl

noncomputable def coordN_gen {K X LIdx RIdx : Type*} [Field K]
    (eL : FreeAlgebra K LIdx ≃ₐ[K] FreeAlgebra K X)
    (eR : FreeAlgebra K RIdx ≃ₐ[K] FreeAlgebra K X)
    (u : List LIdx) (v : List RIdx) : FreeAlgebra K (X ⊕ Unit) →ₗ[K] K :=
  (FreeAlgebra.basisFreeMonoid K (X ⊕ Unit)).constr K fun w =>
    match extractInrOne (FreeMonoid.toList w) with
    | some (u₀, (), v₀) => coeff u (eL.symm (evalWord u₀)) * coeff v (eR.symm (evalWord v₀))
    | none => 0

lemma coordN_gen_embedTape_mul {K X LIdx RIdx : Type*} [Field K]
    (eL : FreeAlgebra K LIdx ≃ₐ[K] FreeAlgebra K X)
    (eR : FreeAlgebra K RIdx ≃ₐ[K] FreeAlgebra K X)
    (u : List LIdx) (v : List RIdx) (f g : FreeAlgebra K X) :
    coordN_gen eL eR u v (embedTape f * markerZ K X * embedTape g) =
      coeff u (eL.symm f) * coeff v (eR.symm g) := by
  have hword : ∀ u₀ v₀ : List X,
      coordN_gen eL eR u v (embedTape (evalWord u₀) * markerZ K X * embedTape (evalWord v₀)) =
        coeff u (eL.symm (evalWord u₀)) * coeff v (eR.symm (evalWord v₀)) := by
    intro u₀ v₀
    have hmul : embedTape (K := K) (evalWord u₀) * markerZ K X * embedTape (evalWord v₀) =
        evalWord (u₀.map Sum.inl ++ [Sum.inr ()] ++ v₀.map Sum.inl) := by
      rw [embedTape_evalWord, embedTape_evalWord, markerZ, ← evalWord_singleton,
        ← evalWord_append, ← evalWord_append]
    have hb : evalWord (K := K) (u₀.map Sum.inl ++ [Sum.inr ()] ++ v₀.map Sum.inl) =
        FreeAlgebra.basisFreeMonoid K (X ⊕ Unit)
          (FreeMonoid.ofList (u₀.map Sum.inl ++ [Sum.inr ()] ++ v₀.map Sum.inl)) := by
      apply toMA.injective
      rw [toMA_evalWord]
      simp [FreeAlgebra.basisFreeMonoid]
    rw [hmul, hb, coordN_gen, Module.Basis.constr_basis]
    have hex : extractInrOne (FreeMonoid.toList
        (FreeMonoid.ofList (u₀.map Sum.inl ++ [Sum.inr ()] ++ v₀.map Sum.inl))) =
        some (u₀, (), v₀) :=
      (extractInrOne_eq_some_iff _ u₀ () v₀).mpr (FreeMonoid.toList_ofList _)
    rw [hex]
  conv_lhs => rw [← sum_coeff_evalWord f, ← sum_coeff_evalWord g]
  rw [map_sum, map_sum]
  simp_rw [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, hword, smul_eq_mul]
  conv_rhs => rw [← sum_coeff_evalWord f, ← sum_coeff_evalWord g]
  simp_rw [map_sum, map_smul, coeff_sum, coeff_smul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun v₀ _ => ?_
  ring

noncomputable def coordM_gen {K X LIdx RIdx Rule : Type*} [Field K]
    (eL : FreeAlgebra K LIdx ≃ₐ[K] FreeAlgebra K X)
    (eR : FreeAlgebra K RIdx ≃ₐ[K] FreeAlgebra K X)
    (u : List LIdx) (ρ : Rule) (v : List RIdx) : FreeAlgebra K (X ⊕ Rule) →ₗ[K] K :=
  (FreeAlgebra.basisFreeMonoid K (X ⊕ Rule)).constr K fun w =>
    match extractInrOne (FreeMonoid.toList w) with
    | some (u₀, ρ', v₀) =>
        if ρ' = ρ then coeff u (eL.symm (evalWord u₀)) * coeff v (eR.symm (evalWord v₀)) else 0
    | none => 0

lemma coordM_gen_embedTape_mul {K X LIdx RIdx Rule : Type*} [Field K]
    (eL : FreeAlgebra K LIdx ≃ₐ[K] FreeAlgebra K X)
    (eR : FreeAlgebra K RIdx ≃ₐ[K] FreeAlgebra K X)
    (u : List LIdx) (ρ ρ' : Rule) (v : List RIdx) (f g : FreeAlgebra K X) :
    coordM_gen eL eR u ρ v
        (FreeAlgebra.lift K (fun x : X => FreeAlgebra.ι K (Sum.inl x)) f *
          FreeAlgebra.ι K (Sum.inr ρ') *
          FreeAlgebra.lift K (fun x : X => FreeAlgebra.ι K (Sum.inl x)) g) =
      if ρ' = ρ then coeff u (eL.symm f) * coeff v (eR.symm g) else 0 := by
  let emb : FreeAlgebra K X →ₐ[K] FreeAlgebra K (X ⊕ Rule) :=
    FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x))
  have hemb : ∀ w : List X, emb (evalWord w) = evalWord (w.map Sum.inl) := fun w => by
    induction w with
    | nil => simp [emb, evalWord_nil]
    | cons x w ih => simp [emb, evalWord_cons, ih]
  have hword : ∀ u₀ v₀ : List X,
      coordM_gen eL eR u ρ v
          (emb (evalWord u₀) * FreeAlgebra.ι K (Sum.inr ρ') * emb (evalWord v₀)) =
        if ρ' = ρ then coeff u (eL.symm (evalWord u₀)) * coeff v (eR.symm (evalWord v₀)) else 0 := by
    intro u₀ v₀
    have hmul : emb (evalWord u₀) * FreeAlgebra.ι K (Sum.inr ρ') * emb (evalWord v₀) =
        evalWord (u₀.map Sum.inl ++ [Sum.inr ρ'] ++ v₀.map Sum.inl) := by
      rw [hemb, hemb, ← evalWord_singleton, ← evalWord_append, ← evalWord_append]
    have hb : evalWord (K := K) (u₀.map Sum.inl ++ [Sum.inr ρ'] ++ v₀.map Sum.inl) =
        FreeAlgebra.basisFreeMonoid K (X ⊕ Rule)
          (FreeMonoid.ofList (u₀.map Sum.inl ++ [Sum.inr ρ'] ++ v₀.map Sum.inl)) := by
      apply toMA.injective
      rw [toMA_evalWord]
      simp [FreeAlgebra.basisFreeMonoid]
    rw [hmul, hb, coordM_gen, Module.Basis.constr_basis]
    have hex : extractInrOne (FreeMonoid.toList
        (FreeMonoid.ofList (u₀.map Sum.inl ++ [Sum.inr ρ'] ++ v₀.map Sum.inl))) =
        some (u₀, ρ', v₀) :=
      (extractInrOne_eq_some_iff _ u₀ ρ' v₀).mpr (FreeMonoid.toList_ofList _)
    rw [hex]
  change coordM_gen eL eR u ρ v (emb f * FreeAlgebra.ι K (Sum.inr ρ') * emb g) = _
  conv_lhs => rw [← sum_coeff_evalWord f, ← sum_coeff_evalWord g]
  rw [map_sum, map_sum]
  simp_rw [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, hword, smul_eq_mul]
  by_cases hρ : ρ' = ρ
  · simp only [ite_eq_left hρ]
    conv_rhs => rw [← sum_coeff_evalWord f, ← sum_coeff_evalWord g]
    simp_rw [map_sum, map_smul, coeff_sum, coeff_smul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun v₀ _ => ?_
    ring
  · simp [hρ]

noncomputable def basisN_gen {K X LIdx RIdx : Type*} [Field K]
    (eL : FreeAlgebra K LIdx ≃ₐ[K] FreeAlgebra K X)
    (eR : FreeAlgebra K RIdx ≃ₐ[K] FreeAlgebra K X)
    (u : List LIdx) (v : List RIdx) : N_sub K X :=
  ⟨embedTape (eL (evalWord u)) * markerZ K X * embedTape (eR (evalWord v)), by
    change gradeProj inrCount 1 (embedTape (eL (evalWord u)) * markerZ K X *
        embedTape (eR (evalWord v))) = _
    have h1_z : gradeProj inrCount 1 (markerZ K X) = markerZ K X :=
      gradeProj_eq_self_of_forall fun w hw => by
        rw [markerZ, coeff_ι] at hw
        split_ifs at hw with h
        · subst h; simp
        · exact absurd rfl hw
    exact gradeProj_mul_of_add inrCount_append
      (gradeProj_mul_of_add inrCount_append (inrCount_eq_zero_of_mem_range_embedTape _) h1_z)
      (inrCount_eq_zero_of_mem_range_embedTape _)⟩

noncomputable def basisN_mk {K X LIdx RIdx : Type*} [Field K]
    (eL : FreeAlgebra K LIdx ≃ₐ[K] FreeAlgebra K X)
    (eR : FreeAlgebra K RIdx ≃ₐ[K] FreeAlgebra K X) :
    Module.Basis (List LIdx × List RIdx) K (N_sub K X) := by
  let bFun : List LIdx × List RIdx → N_sub K X := fun p => basisN_gen eL eR p.1 p.2
  have hb_indep : LinearIndependent K bFun := by
    rw [linearIndependent_iff']
    intro s c hsum p hp
    have hval : (∑ p' ∈ s, c p' • (bFun p').1) = 0 := by
      have h0 := congrArg Subtype.val hsum
      simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h0
    have hcoord := congrArg (coordN_gen eL eR p.1 p.2) hval
    rw [map_sum, map_zero] at hcoord
    rw [Finset.sum_eq_single p] at hcoord
    · rw [map_smul, smul_eq_mul] at hcoord
      have h1 : coordN_gen eL eR p.1 p.2 (bFun p).1 = 1 := by
        dsimp only [bFun, basisN_gen]
        rw [coordN_gen_embedTape_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
          coeff_evalWord_self, coeff_evalWord_self, mul_one]
      simpa [h1] using hcoord
    · intro p' _ hne
      rw [map_smul, smul_eq_mul]
      dsimp only [bFun, basisN_gen]
      rw [coordN_gen_embedTape_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
        coeff_evalWord, coeff_evalWord]
      have : ¬ (p'.1 = p.1 ∧ p'.2 = p.2) := fun h => hne (Prod.ext h.1 h.2)
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ this
      · simp
      · simp
      · simp
    · intro hnot; exact absurd hp hnot
  have hb_span : ⊤ ≤ Submodule.span K (Set.range bFun) := by
    intro y _
    have hy1 : gradeProj inrCount 1 y.1 = y.1 := y.2
    have hword : ∀ w : List (X ⊕ Unit), inrCount w = 1 →
        (evalWord (K := K) w) ∈ Submodule.span K (Set.range (fun p => (bFun p).1)) := by
      intro w hw
      obtain ⟨u₀, ⟨⟩, v₀, huv⟩ := extractInrOne_ne_none_of_inrCount_eq_one hw
      have hw_eq := (extractInrOne_eq_some_iff w u₀ () v₀).mp huv
      have heval : evalWord (K := K) w =
          embedTape (evalWord u₀) * markerZ K X * embedTape (evalWord v₀) := by
        rw [hw_eq, evalWord_append, evalWord_append, embedTape_evalWord, embedTape_evalWord,
          evalWord_singleton, markerZ]
      rw [heval]
      have hu₀ : evalWord (K := K) u₀ =
          ∑ u ∈ (toMA (eL.symm (evalWord u₀))).coeff.support,
            (toMA (eL.symm (evalWord u₀))).coeff u • eL (evalWord (FreeMonoid.toList u)) := by
        have h := congrArg eL (sum_coeff_evalWord (eL.symm (evalWord (K := K) u₀)))
        rw [eL.apply_symm_apply, map_sum] at h
        simpa only [map_smul] using h.symm
      have hv₀ : evalWord (K := K) v₀ =
          ∑ v ∈ (toMA (eR.symm (evalWord v₀))).coeff.support,
            (toMA (eR.symm (evalWord v₀))).coeff v • eR (evalWord (FreeMonoid.toList v)) := by
        have h := congrArg eR (sum_coeff_evalWord (eR.symm (evalWord (K := K) v₀)))
        rw [eR.apply_symm_apply, map_sum] at h
        simpa only [map_smul] using h.symm
      rw [hu₀, hv₀, map_sum, map_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ => ?_
      rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(FreeMonoid.toList u, FreeMonoid.toList v), rfl⟩))
    have hy_sum : y.1 ∈ Submodule.span K (Set.range (fun p => (bFun p).1)) := by
      rw [← sum_coeff_evalWord y.1]
      refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
      exact hword (FreeMonoid.toList w)
        (forall_of_gradeProj_eq_self hy1 _ (Finsupp.mem_support_iff.mp hw))
    have hy_sub : (Submodule.span K (Set.range (fun p => (bFun p).1))).comap (N_sub K X).subtype =
        Submodule.span K (Set.range bFun) := by
      apply le_antisymm
      · intro z hz
        change z.1 ∈ Submodule.span K (Set.range ((N_sub K X).subtype ∘ bFun)) at hz
        rw [Set.range_comp, ← Submodule.map_span] at hz
        rcases hz with ⟨z', hz', hz_eq⟩
        rwa [← Subtype.ext (show z'.1 = z.1 from hz_eq)]
      · rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        exact Submodule.subset_span ⟨p, rfl⟩
    rw [← hy_sub]
    exact hy_sum
  exact Module.Basis.mk hb_indep hb_span

noncomputable def basisM_gen {K X LIdx RIdx Rule : Type*} [Field K]
    (eL : FreeAlgebra K LIdx ≃ₐ[K] FreeAlgebra K X)
    (eR : FreeAlgebra K RIdx ≃ₐ[K] FreeAlgebra K X)
    (u : List LIdx) (ρ : Rule) (v : List RIdx) : M_sub K X Rule :=
  let emb : FreeAlgebra K X →ₐ[K] FreeAlgebra K (X ⊕ Rule) :=
    FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x))
  ⟨emb (eL (evalWord u)) * FreeAlgebra.ι K (Sum.inr ρ) * emb (eR (evalWord v)), by
    change gradeProj inrCount 1 _ = _
    have h0 : ∀ s : FreeAlgebra K X, gradeProj inrCount 0 (emb s) = emb s := fun s => by
      rw [gradeProj_algHom (degX := fun _ : List X => 0) rfl (fun _ _ => rfl)
        rfl inrCount_append _ (fun x => by
          dsimp only [emb]
          rw [FreeAlgebra.lift_ι_apply]
          exact gradeProj_eq_self_of_forall fun w hw => by
            rw [coeff_ι] at hw
            split_ifs at hw with h
            · subst h; rfl
            · exact absurd rfl hw)]
      congr 1
      exact gradeProj_eq_self_of_forall fun _ _ => rfl
    have h1 : gradeProj inrCount 1 (FreeAlgebra.ι K (Sum.inr ρ : X ⊕ Rule)) =
        FreeAlgebra.ι K (Sum.inr ρ) :=
      gradeProj_eq_self_of_forall fun w hw => by
        rw [coeff_ι] at hw
        split_ifs at hw with h
        · subst h; simp
        · exact absurd rfl hw
    exact gradeProj_mul_of_add inrCount_append
      (gradeProj_mul_of_add inrCount_append (h0 _) h1) (h0 _)⟩

noncomputable def basisM_mk {K X LIdx RIdx Rule : Type*} [Field K]
    (eL : FreeAlgebra K LIdx ≃ₐ[K] FreeAlgebra K X)
    (eR : FreeAlgebra K RIdx ≃ₐ[K] FreeAlgebra K X) :
    Module.Basis (List LIdx × Rule × List RIdx) K (M_sub K X Rule) := by
  let emb : FreeAlgebra K X →ₐ[K] FreeAlgebra K (X ⊕ Rule) :=
    FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x))
  let bFun : List LIdx × Rule × List RIdx → M_sub K X Rule :=
    fun p => basisM_gen eL eR p.1 p.2.1 p.2.2
  have hb_indep : LinearIndependent K bFun := by
    rw [linearIndependent_iff']
    intro s c hsum p hp
    have hval : (∑ p' ∈ s, c p' • (bFun p').1) = 0 := by
      have h0 := congrArg Subtype.val hsum
      simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h0
    have hcoord := congrArg (coordM_gen eL eR p.1 p.2.1 p.2.2) hval
    rw [map_sum, map_zero] at hcoord
    rw [Finset.sum_eq_single p] at hcoord
    · rw [map_smul, smul_eq_mul] at hcoord
      have h1 : coordM_gen eL eR p.1 p.2.1 p.2.2 (bFun p).1 = 1 := by
        dsimp only [bFun, basisM_gen]
        rw [coordM_gen_embedTape_mul, ite_eq_left rfl, AlgEquiv.symm_apply_apply,
          AlgEquiv.symm_apply_apply, coeff_evalWord_self, coeff_evalWord_self, mul_one]
      simpa [h1] using hcoord
    · intro p' _ hne
      rw [map_smul, smul_eq_mul]
      dsimp only [bFun, basisM_gen]
      rw [coordM_gen_embedTape_mul]
      by_cases hρ : p'.2.1 = p.2.1
      · rw [ite_eq_left hρ, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
          coeff_evalWord, coeff_evalWord]
        have : ¬ (p'.1 = p.1 ∧ p'.2.2 = p.2.2) :=
          fun h => hne (Prod.ext h.1 (Prod.ext hρ h.2))
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ this
        · simp
        · simp
        · simp
      · rw [ite_eq_right hρ, mul_zero]
    · intro hnot; exact absurd hp hnot
  have hb_span : ⊤ ≤ Submodule.span K (Set.range bFun) := by
    intro y _
    have hy1 : gradeProj inrCount 1 y.1 = y.1 := y.2
    have hemb_word : ∀ w : List X, emb (evalWord w) = evalWord (w.map Sum.inl) := fun w => by
      induction w with
      | nil => simp [emb, evalWord_nil]
      | cons x w ih => simp [emb, evalWord_cons, ih]
    have hword : ∀ w : List (X ⊕ Rule), inrCount w = 1 →
        (evalWord (K := K) w) ∈ Submodule.span K (Set.range (fun p => (bFun p).1)) := by
      intro w hw
      obtain ⟨u₀, ρ, v₀, huv⟩ := extractInrOne_ne_none_of_inrCount_eq_one hw
      have hw_eq := (extractInrOne_eq_some_iff w u₀ ρ v₀).mp huv
      have heval : evalWord (K := K) w =
          emb (evalWord u₀) * FreeAlgebra.ι K (Sum.inr ρ) * emb (evalWord v₀) := by
        rw [hw_eq, evalWord_append, evalWord_append, hemb_word, hemb_word, evalWord_singleton]
      rw [heval]
      have hu₀ : evalWord (K := K) u₀ =
          ∑ u ∈ (toMA (eL.symm (evalWord u₀))).coeff.support,
            (toMA (eL.symm (evalWord u₀))).coeff u • eL (evalWord (FreeMonoid.toList u)) := by
        have h := congrArg eL (sum_coeff_evalWord (eL.symm (evalWord (K := K) u₀)))
        rw [eL.apply_symm_apply, map_sum] at h
        simpa only [map_smul] using h.symm
      have hv₀ : evalWord (K := K) v₀ =
          ∑ v ∈ (toMA (eR.symm (evalWord v₀))).coeff.support,
            (toMA (eR.symm (evalWord v₀))).coeff v • eR (evalWord (FreeMonoid.toList v)) := by
        have h := congrArg eR (sum_coeff_evalWord (eR.symm (evalWord (K := K) v₀)))
        rw [eR.apply_symm_apply, map_sum] at h
        simpa only [map_smul] using h.symm
      rw [hu₀, hv₀, map_sum, map_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ => ?_
      rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(FreeMonoid.toList u, ρ, FreeMonoid.toList v), rfl⟩))
    have hy_sum : y.1 ∈ Submodule.span K (Set.range (fun p => (bFun p).1)) := by
      rw [← sum_coeff_evalWord y.1]
      refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
      exact hword (FreeMonoid.toList w)
        (forall_of_gradeProj_eq_self hy1 _ (Finsupp.mem_support_iff.mp hw))
    have hy_sub : (Submodule.span K (Set.range (fun p => (bFun p).1))).comap (M_sub K X Rule).subtype =
        Submodule.span K (Set.range bFun) := by
      apply le_antisymm
      · intro z hz
        change z.1 ∈ Submodule.span K (Set.range ((M_sub K X Rule).subtype ∘ bFun)) at hz
        rw [Set.range_comp, ← Submodule.map_span] at hz
        rcases hz with ⟨z', hz', hz_eq⟩
        rwa [← Subtype.ext (show z'.1 = z.1 from hz_eq)]
      · rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        exact Submodule.subset_span ⟨p, rfl⟩
    rw [← hy_sub]
    exact hy_sum
  exact Module.Basis.mk hb_indep hb_span

namespace OneMarkerDecomp

noncomputable def basisN {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Module.Basis (List D.LIdx × List D.RIdx) K (N_sub K X) :=
  basisN_mk D.equivL D.equivR

noncomputable def basisN₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Module.Basis (List D.LIdx × List D.RIdx) K (N_sub K X) :=
  basisN_mk D.equivL₀ D.equivR₀

noncomputable def basisM {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx) :=
  basisM_mk D.equivL D.equivR

noncomputable def basisM₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx) :=
  basisM_mk D.equivL₀ D.equivR₀

lemma basisN_apply {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) (v : List D.RIdx) :
    (D.basisN (u, v)).1 = embedTape (D.equivL (evalWord u)) * markerZ K X *
      embedTape (D.equivR (evalWord v)) := by
  dsimp only [basisN, basisN_mk]
  rw [Module.Basis.mk_apply]
  rfl

lemma basisN₀_apply {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) (v : List D.RIdx) :
    (D.basisN₀ (u, v)).1 = embedTape (D.equivL₀ (evalWord u)) * markerZ K X *
      embedTape (D.equivR₀ (evalWord v)) := by
  dsimp only [basisN₀, basisN_mk]
  rw [Module.Basis.mk_apply]
  rfl

lemma basisM_apply {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) (ρ : D.RuleIdx)
    (v : List D.RIdx) :
    (D.basisM (u, ρ, v)).1 = D.embedTapeA (D.equivL (evalWord u)) * FreeAlgebra.ι K (Sum.inr ρ) *
      D.embedTapeA (D.equivR (evalWord v)) := by
  dsimp only [basisM, basisM_mk]
  rw [Module.Basis.mk_apply]
  rfl

lemma basisM₀_apply {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) (ρ : D.RuleIdx)
    (v : List D.RIdx) :
    (D.basisM₀ (u, ρ, v)).1 = D.embedTapeA (D.equivL₀ (evalWord u)) * FreeAlgebra.ι K (Sum.inr ρ) *
      D.embedTapeA (D.equivR₀ (evalWord v)) := by
  dsimp only [basisM₀, basisM_mk]
  rw [Module.Basis.mk_apply]
  rfl

lemma evalAdapted_basisM {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) (ρ : D.RuleIdx)
    (v : List D.RIdx) :
    D.evalAdapted (D.basisM (u, ρ, v)).1 = match ρ with
      | Sum.inl α => (D.basisN (u ++ [D.pureL α], v)).1
      | Sum.inr (Sum.inl β) => (D.basisN (u, D.pureR β :: v)).1
      | Sum.inr (Sum.inr i) => (D.basisN (u ++ [D.mixL i], v)).1 - (D.basisN (u, D.mixR i :: v)).1 := by
  rw [D.basisM_apply, map_mul, map_mul, D.evalAdapted_embedTapeA, D.evalAdapted_embedTapeA]
  rcases ρ with α | β | i
  · dsimp only
    rw [D.evalAdapted_inr_inl, D.basisN_apply, evalWord_append, evalWord_singleton]
    simp only [map_mul, mul_assoc]
  · dsimp only
    rw [D.evalAdapted_inr_inr_inl, D.basisN_apply, evalWord_cons]
    simp only [map_mul, mul_assoc]
  · dsimp only
    rw [D.evalAdapted_inr_inr_inr, D.basisN_apply, D.basisN_apply, mul_sub, sub_mul,
      evalWord_append, evalWord_singleton, evalWord_cons]
    simp only [map_mul, mul_assoc]

lemma evalAdapted₀_basisM₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) (ρ : D.RuleIdx)
    (v : List D.RIdx) :
    D.evalAdapted₀ (D.basisM₀ (u, ρ, v)).1 = match ρ with
      | Sum.inl α => (D.basisN₀ (u ++ [D.pureL α], v)).1
      | Sum.inr (Sum.inl β) => (D.basisN₀ (u, D.pureR β :: v)).1
      | Sum.inr (Sum.inr i) => (D.basisN₀ (u ++ [D.mixL i], v)).1 - (D.basisN₀ (u, D.mixR i :: v)).1 := by
  rw [D.basisM₀_apply, map_mul, map_mul, D.evalAdapted₀_embedTapeA, D.evalAdapted₀_embedTapeA]
  rcases ρ with α | β | i
  · dsimp only
    rw [D.evalAdapted₀_inr_inl, D.basisN₀_apply, evalWord_append, evalWord_singleton]
    simp only [map_mul, mul_assoc]
  · dsimp only
    rw [D.evalAdapted₀_inr_inr_inl, D.basisN₀_apply, evalWord_cons]
    simp only [map_mul, mul_assoc]
  · dsimp only
    rw [D.evalAdapted₀_inr_inr_inr, D.basisN₀_apply, D.basisN₀_apply, mul_sub, sub_mul,
      evalWord_append, evalWord_singleton, evalWord_cons]
    simp only [map_mul, mul_assoc]

/-! #### Path Component Decomposition and Core Relations -/

def splitLeadMix {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    List D.RIdx → List (Fin D.m) × List D.RIdx
  | Sum.inr (Sum.inl i) :: v =>
    let p := splitLeadMix D v
    (i :: p.1, p.2)
  | v => ([], v)

def splitLeadMixL {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    List D.LIdx → List (Fin D.m) × List D.LIdx
  | Sum.inr (Sum.inl i) :: u =>
    let p := splitLeadMixL D u
    (i :: p.1, p.2)
  | u => ([], u)

def splitTrailMix {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) :
    List D.LIdx × List (Fin D.m) :=
  let p := D.splitLeadMixL u.reverse
  (p.2.reverse, p.1.reverse)

lemma splitLeadMix_spec {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (v : List D.RIdx) :
    (D.splitLeadMix v).1.map D.mixR ++ (D.splitLeadMix v).2 = v ∧
    (D.splitLeadMix (D.splitLeadMix v).2).1 = [] := by
  induction v with
  | nil => simp [splitLeadMix]
  | cons x v ih =>
    rcases x with β | i | k
    · simp [splitLeadMix]
    · simp only [splitLeadMix, List.map_cons, List.cons_append]
      exact ⟨congrArg (D.mixR i :: ·) ih.1, ih.2⟩
    · simp [splitLeadMix]

lemma splitLeadMix_append_of_no_lead {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (s : List (Fin D.m))
    {v : List D.RIdx} (hv : (D.splitLeadMix v).1 = []) :
    D.splitLeadMix (s.map D.mixR ++ v) = (s, v) := by
  induction s with
  | nil =>
    cases v with
    | nil => simp [splitLeadMix]
    | cons x v' =>
      rcases x with β | i | k
      · simp [splitLeadMix]
      · simp [splitLeadMix] at hv
      · simp [splitLeadMix]
  | cons i s ih =>
    change D.splitLeadMix (Sum.inr (Sum.inl i) :: (s.map D.mixR ++ v)) = (i :: s, v)
    simp only [splitLeadMix, ih]

lemma splitLeadMixL_spec {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) :
    (D.splitLeadMixL u).1.map D.mixL ++ (D.splitLeadMixL u).2 = u ∧
    (D.splitLeadMixL (D.splitLeadMixL u).2).1 = [] := by
  induction u with
  | nil => simp [splitLeadMixL]
  | cons x u ih =>
    rcases x with α | i | k
    · simp [splitLeadMixL]
    · simp only [splitLeadMixL, List.map_cons, List.cons_append]
      exact ⟨congrArg (D.mixL i :: ·) ih.1, ih.2⟩
    · simp [splitLeadMixL]

lemma splitLeadMixL_append_of_no_lead {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (s : List (Fin D.m))
    {u : List D.LIdx} (hu : (D.splitLeadMixL u).1 = []) :
    D.splitLeadMixL (s.map D.mixL ++ u) = (s, u) := by
  induction s with
  | nil =>
    cases u with
    | nil => simp [splitLeadMixL]
    | cons x u' =>
      rcases x with α | i | k
      · simp [splitLeadMixL]
      · simp [splitLeadMixL] at hu
      · simp [splitLeadMixL]
  | cons i s ih =>
    change D.splitLeadMixL (Sum.inr (Sum.inl i) :: (s.map D.mixL ++ u)) = (i :: s, u)
    simp only [splitLeadMixL, ih]

lemma splitTrailMix_spec {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) :
    (D.splitTrailMix u).1 ++ (D.splitTrailMix u).2.map D.mixL = u ∧
    (D.splitTrailMix (D.splitTrailMix u).1).2 = [] := by
  have h := D.splitLeadMixL_spec u.reverse
  refine ⟨?_, ?_⟩
  · dsimp only [splitTrailMix]
    have hrev := congrArg List.reverse h.1
    simpa [List.reverse_append, List.map_reverse] using hrev
  · dsimp only [splitTrailMix]
    simp [List.reverse_reverse, h.2]

lemma splitTrailMix_append_of_no_trail {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {u : List D.LIdx}
    (hu : (D.splitTrailMix u).2 = []) (s : List (Fin D.m)) :
    D.splitTrailMix (u ++ s.map D.mixL) = (u, s) := by
  have hu' : (D.splitLeadMixL u.reverse).1 = [] := by
    dsimp only [splitTrailMix] at hu
    simpa using hu
  have h := D.splitLeadMixL_append_of_no_lead s.reverse hu'
  dsimp only [splitTrailMix]
  rw [List.reverse_append, ← List.map_reverse, h]
  simp

lemma splitLeadMix_pureR_cons {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (β : Fin D.b) (v : List D.RIdx) :
    D.splitLeadMix (D.pureR β :: v) = ([], D.pureR β :: v) := rfl

lemma splitTrailMix_append_pureL {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (u : List D.LIdx) (α : Fin D.a) :
    D.splitTrailMix (u ++ [D.pureL α]) = (u ++ [D.pureL α], []) := by
  dsimp only [splitTrailMix, pureL]
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  simp [splitLeadMixL]

def vertex {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (u_ext : List D.LIdx) (seq : List (Fin D.m)) (v_ext : List D.RIdx) (t : ℕ) :
    List D.LIdx × List D.RIdx :=
  (u_ext ++ (seq.take t).map D.mixL, (seq.drop t).map D.mixR ++ v_ext)

lemma vertex_inj {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    {u₁ u₂ : List D.LIdx} {s₁ s₂ : List (Fin D.m)} {v₁ v₂ : List D.RIdx} {t₁ t₂ : ℕ}
    (hu₁ : (D.splitTrailMix u₁).2 = []) (hv₁ : (D.splitLeadMix v₁).1 = [])
    (hu₂ : (D.splitTrailMix u₂).2 = []) (hv₂ : (D.splitLeadMix v₂).1 = [])
    (ht₁ : t₁ ≤ s₁.length) (ht₂ : t₂ ≤ s₂.length)
    (heq : D.vertex u₁ s₁ v₁ t₁ = D.vertex u₂ s₂ v₂ t₂) :
    u₁ = u₂ ∧ s₁ = s₂ ∧ v₁ = v₂ ∧ t₁ = t₂ := by
  have h1 := congrArg (fun p => D.splitTrailMix p.1) heq
  have h2 := congrArg (fun p => D.splitLeadMix p.2) heq
  dsimp only [vertex] at h1 h2
  rw [D.splitTrailMix_append_of_no_trail hu₁, D.splitTrailMix_append_of_no_trail hu₂] at h1
  rw [D.splitLeadMix_append_of_no_lead _ hv₁, D.splitLeadMix_append_of_no_lead _ hv₂] at h2
  obtain ⟨rfl, htake⟩ := Prod.mk.inj h1
  obtain ⟨hdrop, rfl⟩ := Prod.mk.inj h2
  have hs : s₁ = s₂ := by
    rw [← List.take_append_drop t₁ s₁, ← List.take_append_drop t₂ s₂, htake, hdrop]
  subst hs
  have hlen : (s₁.take t₁).length = (s₁.take t₂).length := congrArg List.length htake
  rw [List.length_take, min_eq_left ht₁, List.length_take, min_eq_left ht₂] at hlen
  exact ⟨rfl, rfl, rfl, hlen⟩

def compOfM {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (p : List D.LIdx × D.RuleIdx × List D.RIdx) :
    List D.LIdx × List (Fin D.m) × List D.RIdx :=
  match p.2.1 with
  | Sum.inl α => (p.1 ++ [D.pureL α], (D.splitLeadMix p.2.2).1, (D.splitLeadMix p.2.2).2)
  | Sum.inr (Sum.inl β) => ((D.splitTrailMix p.1).1, (D.splitTrailMix p.1).2, D.pureR β :: p.2.2)
  | Sum.inr (Sum.inr i) =>
      ((D.splitTrailMix p.1).1,
       (D.splitTrailMix p.1).2 ++ [i] ++ (D.splitLeadMix p.2.2).1,
       (D.splitLeadMix p.2.2).2)

lemma compOfM_valid {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (p : List D.LIdx × D.RuleIdx × List D.RIdx) :
    (D.splitTrailMix (D.compOfM p).1).2 = [] ∧ (D.splitLeadMix (D.compOfM p).2.2).1 = [] := by
  rcases p with ⟨u, ρ, v⟩
  rcases ρ with α | β | i
  · exact ⟨by simp [compOfM, splitTrailMix_append_pureL], (D.splitLeadMix_spec v).2⟩
  · exact ⟨(D.splitTrailMix_spec u).2, by simp [compOfM, splitLeadMix_pureR_cons]⟩
  · exact ⟨(D.splitTrailMix_spec u).2, (D.splitLeadMix_spec v).2⟩

noncomputable def coreRel {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (c : D.CoreIdx) :
    FreeAlgebra K (X ⊕ D.RuleIdx) :=
  let (α, seq, β) := c
  FreeAlgebra.ι K (Sum.inr (Sum.inl α)) *
      D.embedTapeA (D.equivR (evalWord (seq.map D.mixR ++ [D.pureR β])))
    - D.embedTapeA (D.equivL (evalWord ([D.pureL α] ++ seq.map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β)))
    + ∑ j : Fin seq.length,
        D.embedTapeA (D.equivL (evalWord ([D.pureL α] ++ (seq.take j.1).map D.mixL))) *
          FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr seq[j]))) *
          D.embedTapeA (D.equivR (evalWord ((seq.drop (j.1 + 1)).map D.mixR ++ [D.pureR β])))

noncomputable def coreRel₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (c : D.CoreIdx) :
    FreeAlgebra K (X ⊕ D.RuleIdx) :=
  let (α, seq, β) := c
  FreeAlgebra.ι K (Sum.inr (Sum.inl α)) *
      D.embedTapeA (D.equivR₀ (evalWord (seq.map D.mixR ++ [D.pureR β])))
    - D.embedTapeA (D.equivL₀ (evalWord ([D.pureL α] ++ seq.map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β)))
    + ∑ j : Fin seq.length,
        D.embedTapeA (D.equivL₀ (evalWord ([D.pureL α] ++ (seq.take j.1).map D.mixL))) *
          FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr seq[j]))) *
          D.embedTapeA (D.equivR₀ (evalWord ((seq.drop (j.1 + 1)).map D.mixR ++ [D.pureR β])))

noncomputable def coreBasisEl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    FreeAlgebra K (X ⊕ D.RuleIdx) :=
  D.embedTapeA (D.equivL (evalWord extL)) * D.coreRel c * D.embedTapeA (D.equivR (evalWord extR))

noncomputable def coreBasis₀El {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    FreeAlgebra K (X ⊕ D.RuleIdx) :=
  D.embedTapeA (D.equivL₀ (evalWord extL)) * D.coreRel₀ c * D.embedTapeA (D.equivR₀ (evalWord extR))

lemma coreBasisEl_eq_basisM {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (α : Fin D.a) (seq : List (Fin D.m)) (β : Fin D.b)
    (extR : List D.RIdx) :
    D.coreBasisEl extL (α, seq, β) extR =
      (D.basisM (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR)).1
      - (D.basisM (extL ++ [D.pureL α] ++ seq.map D.mixL, Sum.inr (Sum.inl β), extR)).1
      + ∑ j : Fin seq.length,
          (D.basisM (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
            Sum.inr (Sum.inr seq[j]),
            (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)).1 := by
  dsimp only [coreBasisEl, coreRel]
  simp only [add_mul, sub_mul, mul_add, mul_sub, D.basisM_apply, Finset.mul_sum, Finset.sum_mul]
  have h1 : D.embedTapeA (D.equivL (evalWord extL)) *
      (FreeAlgebra.ι K (Sum.inr (Sum.inl α)) *
        D.embedTapeA (D.equivR (evalWord (seq.map D.mixR ++ [D.pureR β])))) *
      D.embedTapeA (D.equivR (evalWord extR)) =
      D.embedTapeA (D.equivL (evalWord extL)) * FreeAlgebra.ι K (Sum.inr (Sum.inl α)) *
        D.embedTapeA (D.equivR (evalWord (seq.map D.mixR ++ D.pureR β :: extR))) := by
    have heq : (seq.map D.mixR ++ [D.pureR β]) ++ extR = seq.map D.mixR ++ D.pureR β :: extR := by
      simp
    rw [← heq]
    simp only [evalWord_append, map_mul, mul_assoc]
  have h2 : D.embedTapeA (D.equivL (evalWord extL)) *
      (D.embedTapeA (D.equivL (evalWord ([D.pureL α] ++ seq.map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β)))) *
      D.embedTapeA (D.equivR (evalWord extR)) =
      D.embedTapeA (D.equivL (evalWord (extL ++ [D.pureL α] ++ seq.map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β))) *
        D.embedTapeA (D.equivR (evalWord extR)) := by
    simp only [evalWord_append, map_mul, mul_assoc]
  have h3 : ∀ j : Fin seq.length,
      D.embedTapeA (D.equivL (evalWord extL)) *
        (D.embedTapeA (D.equivL (evalWord ([D.pureL α] ++ (seq.take j.1).map D.mixL))) *
          FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr seq[j]))) *
          D.embedTapeA (D.equivR (evalWord ((seq.drop (j.1 + 1)).map D.mixR ++ [D.pureR β])))) *
        D.embedTapeA (D.equivR (evalWord extR)) =
      D.embedTapeA (D.equivL (evalWord (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr seq[j]))) *
        D.embedTapeA (D.equivR (evalWord ((seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR))) := by
    intro j
    have heqR : ((seq.drop (j.1 + 1)).map D.mixR ++ [D.pureR β]) ++ extR =
        (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR := by simp
    rw [← heqR]
    simp only [evalWord_append, map_mul, mul_assoc]
  rw [h1, h2]
  simp_rw [h3]

lemma coreBasis₀El_eq_basisM₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (α : Fin D.a) (seq : List (Fin D.m)) (β : Fin D.b)
    (extR : List D.RIdx) :
    D.coreBasis₀El extL (α, seq, β) extR =
      (D.basisM₀ (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR)).1
      - (D.basisM₀ (extL ++ [D.pureL α] ++ seq.map D.mixL, Sum.inr (Sum.inl β), extR)).1
      + ∑ j : Fin seq.length,
          (D.basisM₀ (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
            Sum.inr (Sum.inr seq[j]),
            (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)).1 := by
  dsimp only [coreBasis₀El, coreRel₀]
  simp only [add_mul, sub_mul, mul_add, mul_sub, D.basisM₀_apply, Finset.mul_sum, Finset.sum_mul]
  have h1 : D.embedTapeA (D.equivL₀ (evalWord extL)) *
      (FreeAlgebra.ι K (Sum.inr (Sum.inl α)) *
        D.embedTapeA (D.equivR₀ (evalWord (seq.map D.mixR ++ [D.pureR β])))) *
      D.embedTapeA (D.equivR₀ (evalWord extR)) =
      D.embedTapeA (D.equivL₀ (evalWord extL)) * FreeAlgebra.ι K (Sum.inr (Sum.inl α)) *
        D.embedTapeA (D.equivR₀ (evalWord (seq.map D.mixR ++ D.pureR β :: extR))) := by
    have heq : (seq.map D.mixR ++ [D.pureR β]) ++ extR = seq.map D.mixR ++ D.pureR β :: extR := by
      simp
    rw [← heq]
    simp only [evalWord_append, map_mul, mul_assoc]
  have h2 : D.embedTapeA (D.equivL₀ (evalWord extL)) *
      (D.embedTapeA (D.equivL₀ (evalWord ([D.pureL α] ++ seq.map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β)))) *
      D.embedTapeA (D.equivR₀ (evalWord extR)) =
      D.embedTapeA (D.equivL₀ (evalWord (extL ++ [D.pureL α] ++ seq.map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β))) *
        D.embedTapeA (D.equivR₀ (evalWord extR)) := by
    simp only [evalWord_append, map_mul, mul_assoc]
  have h3 : ∀ j : Fin seq.length,
      D.embedTapeA (D.equivL₀ (evalWord extL)) *
        (D.embedTapeA (D.equivL₀ (evalWord ([D.pureL α] ++ (seq.take j.1).map D.mixL))) *
          FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr seq[j]))) *
          D.embedTapeA (D.equivR₀ (evalWord ((seq.drop (j.1 + 1)).map D.mixR ++ [D.pureR β])))) *
        D.embedTapeA (D.equivR₀ (evalWord extR)) =
      D.embedTapeA (D.equivL₀ (evalWord (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr seq[j]))) *
        D.embedTapeA (D.equivR₀ (evalWord ((seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR))) := by
    intro j
    have heqR : ((seq.drop (j.1 + 1)).map D.mixR ++ [D.pureR β]) ++ extR =
        (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR := by simp
    rw [← heqR]
    simp only [evalWord_append, map_mul, mul_assoc]
  rw [h1, h2]
  simp_rw [h3]

lemma coreBasisEl_mem_M {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    D.coreBasisEl extL c extR ∈ M_sub K X D.RuleIdx := by
  rcases c with ⟨α, seq, β⟩
  rw [D.coreBasisEl_eq_basisM]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (D.basisM _).2 (D.basisM _).2)
    (Submodule.sum_mem _ fun j _ => (D.basisM _).2)

lemma coreBasis₀El_mem_M {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    D.coreBasis₀El extL c extR ∈ M_sub K X D.RuleIdx := by
  rcases c with ⟨α, seq, β⟩
  rw [D.coreBasis₀El_eq_basisM₀]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (D.basisM₀ _).2 (D.basisM₀ _).2)
    (Submodule.sum_mem _ fun j _ => (D.basisM₀ _).2)

lemma evalAdapted_coreBasisEl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    D.evalAdapted (D.coreBasisEl extL c extR) = 0 := by
  rcases c with ⟨α, seq, β⟩
  rw [D.coreBasisEl_eq_basisM, map_add, map_sub, map_sum,
    D.evalAdapted_basisM, D.evalAdapted_basisM]
  dsimp only
  let f : ℕ → FreeAlgebra K (X ⊕ Unit) := fun t =>
    (D.basisN (extL ++ [D.pureL α] ++ (seq.take t).map D.mixL,
      (seq.drop t).map D.mixR ++ D.pureR β :: extR)).1
  have hf0 : f 0 = (D.basisN (extL ++ [D.pureL α], seq.map D.mixR ++ D.pureR β :: extR)).1 := by
    dsimp only [f]
    rw [List.take_zero, List.map_nil, List.append_nil, List.drop_zero]
  have hfL : f seq.length = (D.basisN (extL ++ [D.pureL α] ++ seq.map D.mixL, D.pureR β :: extR)).1 := by
    dsimp only [f]
    rw [List.take_length, List.drop_length, List.map_nil, List.nil_append]
  have hsum : ∑ j : Fin seq.length,
      D.evalAdapted (D.basisM (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
        Sum.inr (Sum.inr seq[j]), (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)).1 =
      f seq.length - f 0 := by
    have hterm : ∀ j : Fin seq.length,
        D.evalAdapted (D.basisM (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
          Sum.inr (Sum.inr seq[j]), (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)).1 =
          f (j.1 + 1) - f j.1 := by
      intro j
      rw [D.evalAdapted_basisM]
      dsimp only [f]
      have htake : (seq.take (j.1 + 1)).map D.mixL = (seq.take j.1).map D.mixL ++ [D.mixL seq[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem j.2]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
          Fin.getElem_fin]
      have hdrop : (seq.drop j.1).map D.mixR = D.mixR seq[j] :: (seq.drop (j.1 + 1)).map D.mixR := by
        rw [List.drop_eq_getElem_cons j.2, List.map_cons, Fin.getElem_fin]
      rw [htake, hdrop, List.append_assoc, List.cons_append]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun t => f (t + 1) - f t) seq.length,
      Finset.sum_range_sub f seq.length]
  rw [hsum, hf0, hfL]
  abel

lemma evalAdapted₀_coreBasis₀El {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    D.evalAdapted₀ (D.coreBasis₀El extL c extR) = 0 := by
  rcases c with ⟨α, seq, β⟩
  rw [D.coreBasis₀El_eq_basisM₀, map_add, map_sub, map_sum,
    D.evalAdapted₀_basisM₀, D.evalAdapted₀_basisM₀]
  dsimp only
  let f : ℕ → FreeAlgebra K (X ⊕ Unit) := fun t =>
    (D.basisN₀ (extL ++ [D.pureL α] ++ (seq.take t).map D.mixL,
      (seq.drop t).map D.mixR ++ D.pureR β :: extR)).1
  have hf0 : f 0 = (D.basisN₀ (extL ++ [D.pureL α], seq.map D.mixR ++ D.pureR β :: extR)).1 := by
    dsimp only [f]
    rw [List.take_zero, List.map_nil, List.append_nil, List.drop_zero]
  have hfL : f seq.length = (D.basisN₀ (extL ++ [D.pureL α] ++ seq.map D.mixL, D.pureR β :: extR)).1 := by
    dsimp only [f]
    rw [List.take_length, List.drop_length, List.map_nil, List.nil_append]
  have hsum : ∑ j : Fin seq.length,
      D.evalAdapted₀ (D.basisM₀ (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
        Sum.inr (Sum.inr seq[j]), (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)).1 =
      f seq.length - f 0 := by
    have hterm : ∀ j : Fin seq.length,
        D.evalAdapted₀ (D.basisM₀ (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
          Sum.inr (Sum.inr seq[j]), (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)).1 =
          f (j.1 + 1) - f j.1 := by
      intro j
      rw [D.evalAdapted₀_basisM₀]
      dsimp only [f]
      have htake : (seq.take (j.1 + 1)).map D.mixL = (seq.take j.1).map D.mixL ++ [D.mixL seq[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem j.2]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
          Fin.getElem_fin]
      have hdrop : (seq.drop j.1).map D.mixR = D.mixR seq[j] :: (seq.drop (j.1 + 1)).map D.mixR := by
        rw [List.drop_eq_getElem_cons j.2, List.map_cons, Fin.getElem_fin]
      rw [htake, hdrop, List.append_assoc, List.cons_append]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun t => f (t + 1) - f t) seq.length,
      Finset.sum_range_sub f seq.length]
  rw [hsum, hf0, hfL]
  abel

/-! #### Kernel Basis (`coreBasisEl` / `coreBasis₀El`), Bimodule Quotient, and Strictness -/

lemma compOfM_vertex_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (u : List D.LIdx) (α : Fin D.a) (v : List D.RIdx) :
    (u ++ [D.pureL α], v) =
      D.vertex (D.compOfM (u, Sum.inl α, v)).1
        (D.compOfM (u, Sum.inl α, v)).2.1
        (D.compOfM (u, Sum.inl α, v)).2.2 0 := by
  dsimp only [compOfM, vertex]
  simp only [List.take_zero, List.map_nil, List.append_nil, List.drop_zero]
  exact Prod.ext rfl (D.splitLeadMix_spec v).1.symm

lemma compOfM_vertex_inr_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (u : List D.LIdx) (β : Fin D.b) (v : List D.RIdx) :
    (u, D.pureR β :: v) =
      D.vertex (D.compOfM (u, Sum.inr (Sum.inl β), v)).1
        (D.compOfM (u, Sum.inr (Sum.inl β), v)).2.1
        (D.compOfM (u, Sum.inr (Sum.inl β), v)).2.2
        (D.compOfM (u, Sum.inr (Sum.inl β), v)).2.1.length := by
  dsimp only [compOfM, vertex]
  simp only [List.take_length, List.drop_length, List.map_nil, List.nil_append]
  exact Prod.ext (D.splitTrailMix_spec u).1.symm rfl

lemma compOfM_vertex_inr_inr {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (u : List D.LIdx) (i : Fin D.m) (v : List D.RIdx) :
    let t := (D.splitTrailMix u).2.length
    (u ++ [D.mixL i], v) =
        D.vertex (D.compOfM (u, Sum.inr (Sum.inr i), v)).1
          (D.compOfM (u, Sum.inr (Sum.inr i), v)).2.1
          (D.compOfM (u, Sum.inr (Sum.inr i), v)).2.2 (t + 1) ∧
    (u, D.mixR i :: v) =
        D.vertex (D.compOfM (u, Sum.inr (Sum.inr i), v)).1
          (D.compOfM (u, Sum.inr (Sum.inr i), v)).2.1
          (D.compOfM (u, Sum.inr (Sum.inr i), v)).2.2 t ∧
    t < (D.compOfM (u, Sum.inr (Sum.inr i), v)).2.1.length ∧
    (D.compOfM (u, Sum.inr (Sum.inr i), v)).2.1[t]? = some i := by
  dsimp only [compOfM, vertex]
  set sL := (D.splitTrailMix u).2
  set sR := (D.splitLeadMix v).1
  have hu := (D.splitTrailMix_spec u).1
  have hv := (D.splitLeadMix_spec v).1
  have hlenL : (sL.map D.mixL).length = sL.length := List.length_map _
  have htake1 : (sL ++ [i] ++ sR).take (sL.length + 1) = sL ++ [i] :=
    List.take_left' (by simp)
  have hdrop1 : (sL ++ [i] ++ sR).drop (sL.length + 1) = sR :=
    List.drop_left' (by simp)
  have htake0 : (sL ++ [i] ++ sR).take sL.length = sL := by
    rw [List.append_assoc, List.take_left]
  have hdrop0 : (sL ++ [i] ++ sR).drop sL.length = i :: sR := by
    rw [List.append_assoc, List.drop_left, List.singleton_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htake1, hdrop1, List.map_append, List.map_singleton, ← List.append_assoc, hu, hv]
  · rw [htake0, hdrop0, List.map_cons, List.cons_append, hu, hv]
  · simp [List.length_append]
  · rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl

lemma compOfM_eq_iff_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    {u₀ : List D.LIdx} {seq₀ : List (Fin D.m)} {v₀ : List D.RIdx}
    (hv₀ : (D.splitLeadMix v₀).1 = [])
    (u : List D.LIdx) (α : Fin D.a) (v : List D.RIdx) :
    D.compOfM (u, Sum.inl α, v) = (u₀, seq₀, v₀) ↔
      u ++ [D.pureL α] = u₀ ∧ v = seq₀.map D.mixR ++ v₀ := by
  dsimp only [compOfM]
  constructor
  · intro h
    rcases Prod.mk.inj h with ⟨hu, h2⟩
    rcases Prod.mk.inj h2 with ⟨hs, hv⟩
    rw [← hs, ← hv]
    exact ⟨hu, (D.splitLeadMix_spec v).1.symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [D.splitLeadMix_append_of_no_lead seq₀ hv₀]

lemma compOfM_eq_iff_inr_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    {u₀ : List D.LIdx} {seq₀ : List (Fin D.m)} {v₀ : List D.RIdx}
    (hu₀ : (D.splitTrailMix u₀).2 = [])
    (u : List D.LIdx) (β : Fin D.b) (v : List D.RIdx) :
    D.compOfM (u, Sum.inr (Sum.inl β), v) = (u₀, seq₀, v₀) ↔
      u = u₀ ++ seq₀.map D.mixL ∧ D.pureR β :: v = v₀ := by
  dsimp only [compOfM]
  constructor
  · intro h
    rcases Prod.mk.inj h with ⟨hu, h2⟩
    rcases Prod.mk.inj h2 with ⟨hs, hv⟩
    rw [← hu, ← hs]
    exact ⟨(D.splitTrailMix_spec u).1.symm, hv⟩
  · rintro ⟨rfl, rfl⟩
    rw [D.splitTrailMix_append_of_no_trail hu₀ seq₀]

lemma compOfM_eq_iff_inr_inr {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    {u₀ : List D.LIdx} {seq₀ : List (Fin D.m)} {v₀ : List D.RIdx}
    (hu₀ : (D.splitTrailMix u₀).2 = []) (hv₀ : (D.splitLeadMix v₀).1 = [])
    (u : List D.LIdx) (i : Fin D.m) (v : List D.RIdx) :
    D.compOfM (u, Sum.inr (Sum.inr i), v) = (u₀, seq₀, v₀) ↔
      ∃ j : Fin seq₀.length,
        u = u₀ ++ (seq₀.take j.1).map D.mixL ∧
        i = seq₀[j] ∧
        v = (seq₀.drop (j.1 + 1)).map D.mixR ++ v₀ := by
  constructor
  · intro h
    have hcomp := D.compOfM_vertex_inr_inr u i v
    rw [h] at hcomp
    set t := (D.splitTrailMix u).2.length
    have hlen : t < seq₀.length := hcomp.2.2.1
    have hi : seq₀[t] = i := by
      have hg := hcomp.2.2.2
      rw [List.getElem?_eq_getElem hlen] at hg
      exact Option.some.inj hg
    refine ⟨⟨t, hlen⟩, ?_, hi.symm, ?_⟩
    · have h1 := hcomp.2.1
      dsimp only [vertex] at h1
      exact Prod.mk.inj h1 |>.1
    · have h2 := hcomp.1
      dsimp only [vertex] at h2
      exact Prod.mk.inj h2 |>.2
  · rintro ⟨j, rfl, rfl, rfl⟩
    dsimp only [compOfM]
    rw [D.splitTrailMix_append_of_no_trail hu₀ (seq₀.take j.1),
      D.splitLeadMix_append_of_no_lead (seq₀.drop (j.1 + 1)) hv₀]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hdrop : seq₀.drop j.1 = seq₀[j] :: seq₀.drop (j.1 + 1) :=
      List.drop_eq_getElem_cons j.2
    rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]

lemma pureL_append_inj {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    {u₁ u₂ : List D.LIdx} {α₁ α₂ : Fin D.a}
    (h : u₁ ++ [D.pureL α₁] = u₂ ++ [D.pureL α₂]) :
    u₁ = u₂ ∧ α₁ = α₂ := by
  have h1 := List.append_inj_left' h rfl
  have h2 := List.append_inj_right' h rfl
  simp only [List.cons.injEq, and_true, pureL, Sum.inl.injEq] at h2
  exact ⟨h1, h2⟩

lemma pureR_cons_inj {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    {v₁ v₂ : List D.RIdx} {β₁ β₂ : Fin D.b}
    (h : D.pureR β₁ :: v₁ = D.pureR β₂ :: v₂) :
    β₁ = β₂ ∧ v₁ = v₂ := by
  obtain ⟨hβ, hv⟩ := List.cons.inj h
  exact ⟨Sum.inl.inj hβ, hv⟩

noncomputable def abstractCoreEl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (bM : Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx))
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    M_sub K X D.RuleIdx :=
  let (α, seq, β) := c
  bM (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR)
  - bM (extL ++ [D.pureL α] ++ seq.map D.mixL, Sum.inr (Sum.inl β), extR)
  + ∑ j : Fin seq.length,
      bM (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
        Sum.inr (Sum.inr seq[j]),
        (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)

lemma map_abstractCoreEl_eq_zero {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (bM : Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx))
    (bN : Module.Basis (List D.LIdx × List D.RIdx) K (N_sub K X))
    (T : M_sub K X D.RuleIdx →ₗ[K] N_sub K X)
    (hT : ∀ u ρ v, T (bM (u, ρ, v)) = match ρ with
      | Sum.inl α => bN (u ++ [D.pureL α], v)
      | Sum.inr (Sum.inl β) => bN (u, D.pureR β :: v)
      | Sum.inr (Sum.inr i) => bN (u ++ [D.mixL i], v) - bN (u, D.mixR i :: v))
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    T (D.abstractCoreEl bM extL c extR) = 0 := by
  rcases c with ⟨α, seq, β⟩
  dsimp only [abstractCoreEl]
  rw [map_add, map_sub, map_sum, hT, hT]
  dsimp only
  let f : ℕ → N_sub K X := fun t =>
    bN (extL ++ [D.pureL α] ++ (seq.take t).map D.mixL,
      (seq.drop t).map D.mixR ++ D.pureR β :: extR)
  have hf0 : f 0 = bN (extL ++ [D.pureL α], seq.map D.mixR ++ D.pureR β :: extR) := by
    dsimp only [f]
    rw [List.take_zero, List.map_nil, List.append_nil, List.drop_zero]
  have hfL : f seq.length = bN (extL ++ [D.pureL α] ++ seq.map D.mixL, D.pureR β :: extR) := by
    dsimp only [f]
    rw [List.take_length, List.drop_length, List.map_nil, List.nil_append]
  have hsum : ∑ j : Fin seq.length,
      T (bM (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
        Sum.inr (Sum.inr seq[j]), (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)) =
      f seq.length - f 0 := by
    have hterm : ∀ j : Fin seq.length,
        T (bM (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
          Sum.inr (Sum.inr seq[j]), (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR)) =
          f (j.1 + 1) - f j.1 := by
      intro j
      rw [hT]
      dsimp only [f]
      have htake : (seq.take (j.1 + 1)).map D.mixL = (seq.take j.1).map D.mixL ++ [D.mixL seq[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem j.2]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
          Fin.getElem_fin]
      have hdrop : (seq.drop j.1).map D.mixR = D.mixR seq[j] :: (seq.drop (j.1 + 1)).map D.mixR := by
        rw [List.drop_eq_getElem_cons j.2, List.map_cons, Fin.getElem_fin]
      rw [htake, hdrop, List.append_assoc, List.cons_append]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun t => f (t + 1) - f t) seq.length,
      Finset.sum_range_sub f seq.length]
  rw [hsum, hf0, hfL]
  abel

lemma repr_abstractCoreEl_inl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (bM : Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx))
    (extL extL' : List D.LIdx) (α α' : Fin D.a) (seq seq' : List (Fin D.m))
    (β β' : Fin D.b) (extR extR' : List D.RIdx) :
    bM.repr (D.abstractCoreEl bM extL (α, seq, β) extR)
        (extL', Sum.inl α', seq'.map D.mixR ++ D.pureR β' :: extR') =
      if extL = extL' ∧ α = α' ∧ seq = seq' ∧ β = β' ∧ extR = extR' then 1 else 0 := by
  dsimp only [abstractCoreEl]
  rw [map_add, map_sub, map_sum, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_sum,
    Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  have h2 : (extL ++ [D.pureL α] ++ seq.map D.mixL, (Sum.inr (Sum.inl β) : D.RuleIdx), extR) ≠
      (extL', Sum.inl α', seq'.map D.mixR ++ D.pureR β' :: extR') := by
    intro h
    have hρ := congrArg (fun p => p.2.1) h
    simp at hρ
  have h3 : ∀ j : Fin seq.length,
      (extL ++ [D.pureL α] ++ (seq.take j.1).map D.mixL,
        (Sum.inr (Sum.inr seq[j]) : D.RuleIdx),
        (seq.drop (j.1 + 1)).map D.mixR ++ D.pureR β :: extR) ≠
      (extL', Sum.inl α', seq'.map D.mixR ++ D.pureR β' :: extR') := by
    intro j h
    have hρ := congrArg (fun p => p.2.1) h
    simp at hρ
  rw [ite_eq_right (Ne.symm h2), Finset.sum_eq_zero (fun j _ => ite_eq_right (Ne.symm (h3 j))), sub_zero, add_zero]
  have h1 : (extL, (Sum.inl α : D.RuleIdx), seq.map D.mixR ++ D.pureR β :: extR) =
      (extL', Sum.inl α', seq'.map D.mixR ++ D.pureR β' :: extR') ↔
      extL = extL' ∧ α = α' ∧ seq = seq' ∧ β = β' ∧ extR = extR' := by
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨hextL, h2⟩
      rcases Prod.mk.inj h2 with ⟨hα, hv⟩
      have hα' : α = α' := Sum.inl.inj hα
      have hsp := congrArg D.splitLeadMix hv
      rw [D.splitLeadMix_append_of_no_lead seq (congrArg Prod.fst (D.splitLeadMix_pureR_cons β extR)),
        D.splitLeadMix_append_of_no_lead seq' (congrArg Prod.fst (D.splitLeadMix_pureR_cons β' extR'))] at hsp
      obtain ⟨hseq, hcons⟩ := Prod.mk.inj hsp
      obtain ⟨hβ, hextR⟩ := D.pureR_cons_inj hcons
      exact ⟨hextL, hα', hseq, hβ, hextR⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl
  by_cases hc : extL = extL' ∧ α = α' ∧ seq = seq' ∧ β = β' ∧ extR = extR'
  · rw [ite_eq_left (h1.mpr hc).symm, ite_eq_left hc]
  · rw [ite_eq_right (Ne.symm (mt h1.mp hc)), ite_eq_right hc]

lemma abstractCoreEl_linearIndependent {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (bM : Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx)) :
    LinearIndependent K (fun k : List D.LIdx × D.CoreIdx × List D.RIdx =>
      D.abstractCoreEl bM k.1 k.2.1 k.2.2) := by
  rw [linearIndependent_iff']
  intro s c hsum k hk
  rcases k with ⟨extL, ⟨α, seq, β⟩, extR⟩
  have hrep := congrArg
    (fun z => bM.repr z (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR)) hsum
  rw [map_sum, map_zero, FunLike.coe_sum, Finset.sum_apply] at hrep
  rw [Finset.sum_eq_single (extL, (α, seq, β), extR)] at hrep
  · rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      D.repr_abstractCoreEl_inl, ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩, mul_one] at hrep
    exact hrep
  · rintro ⟨extL', ⟨α', seq', β'⟩, extR'⟩ _ hne
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      D.repr_abstractCoreEl_inl]
    have hnot : ¬ (extL' = extL ∧ α' = α ∧ seq' = seq ∧ β' = β ∧ extR' = extR) := by
      rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact hne rfl
    rw [ite_eq_right hnot, mul_zero]
  · intro hnot; exact absurd hk hnot

private lemma zero_of_comp_eqs {K : Type*} [Field K]
    (L : ℕ) (aL aR : K) (c : ℕ → K)
    (h0 : aL + (if L = 0 then aR else 0) - (if 0 < L then c 0 else 0) = 0)
    (ht : ∀ t : ℕ, 0 < t → t ≤ L →
      (if t = L then aR else 0) + c (t - 1) - (if t < L then c t else 0) = 0)
    (haL : aL = 0) :
    aR = 0 ∧ ∀ t, t < L → c t = 0 := by
  have hc_lt : ∀ t, t < L → c t = 0 := by
    intro t
    induction t with
    | zero =>
      intro h0L
      have hne : L ≠ 0 := Nat.ne_of_gt h0L
      rw [haL, zero_add, ite_eq_right hne, ite_eq_left h0L, zero_sub, neg_eq_zero] at h0
      exact h0
    | succ t ih =>
      intro htL
      have h1 := ht (t + 1) (Nat.succ_pos t) (Nat.le_of_lt htL)
      have hprev : c t = 0 := ih (Nat.lt_of_succ_lt htL)
      have hne : t + 1 ≠ L := Nat.ne_of_lt htL
      simp only [Nat.add_sub_cancel, ite_eq_right hne, ite_eq_left htL, zero_add, hprev, zero_sub,
        neg_eq_zero] at h1
      exact h1
  refine ⟨?_, hc_lt⟩
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · simp [haL] at h0
    exact h0
  · have h1 := ht L hLpos (le_refl L)
    have hprev := hc_lt (L - 1) (Nat.sub_lt hLpos Nat.one_pos)
    simp only [lt_irrefl, ite_false, hprev, add_zero, sub_zero] at h1
    simpa using h1

private lemma zero_of_comp_eqs_noR {K : Type*} [Field K]
    (L : ℕ) (aL : K) (c : ℕ → K)
    (h0 : aL - (if 0 < L then c 0 else 0) = 0)
    (ht : ∀ t : ℕ, 0 < t → t ≤ L →
      c (t - 1) - (if t < L then c t else 0) = 0) :
    aL = 0 ∧ ∀ t, t < L → c t = 0 := by
  have hc_rev : ∀ k, k ≤ L → (k < L → c (L - 1 - k) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _ hL0
      have hLpos : 0 < L := hL0
      have h1 := ht L hLpos (le_refl L)
      simpa using h1
    | succ k ih =>
      intro hkL hL_lt
      have hpos : 0 < L - (k + 1) := Nat.sub_pos_of_lt hL_lt
      have hle : L - (k + 1) ≤ L := Nat.sub_le L (k + 1)
      have hlt : L - (k + 1) < L := Nat.sub_lt (lt_of_lt_of_le hpos hle) (Nat.succ_pos k)
      have h1 := ht (L - (k + 1)) hpos hle
      have hprev : c (L - (k + 1)) = 0 := by
        have hk_le : k ≤ L := Nat.le_of_succ_le hkL
        have hk_lt : k < L := Nat.lt_of_succ_le hkL
        have heq : L - 1 - k = L - (k + 1) := by omega
        rw [← heq]
        exact ih hk_le hk_lt
      rw [ite_eq_left hlt, hprev, sub_zero] at h1
      have heq2 : L - 1 - (k + 1) = L - (k + 1) - 1 := by omega
      rwa [heq2]
  have hc_lt : ∀ t, t < L → c t = 0 := by
    intro t htL
    have hk_le : L - 1 - t ≤ L := by omega
    have heq : L - 1 - (L - 1 - t) = t := by omega
    rw [← heq]
    exact hc_rev (L - 1 - t) hk_le (by omega)
  refine ⟨?_, hc_lt⟩
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · simpa using h0
  · rw [ite_eq_left hLpos, hc_lt 0 hLpos, sub_zero] at h0
    exact h0

private lemma repr_T_bM_vertex {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (bM : Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx))
    (bN : Module.Basis (List D.LIdx × List D.RIdx) K (N_sub K X))
    (T : M_sub K X D.RuleIdx →ₗ[K] N_sub K X)
    (hT : ∀ u ρ v, T (bM (u, ρ, v)) = match ρ with
      | Sum.inl α => bN (u ++ [D.pureL α], v)
      | Sum.inr (Sum.inl β) => bN (u, D.pureR β :: v)
      | Sum.inr (Sum.inr i) => bN (u ++ [D.mixL i], v) - bN (u, D.mixR i :: v))
    {u₀ : List D.LIdx} {seq₀ : List (Fin D.m)} {v₀ : List D.RIdx}
    (hu₀ : (D.splitTrailMix u₀).2 = []) (hv₀ : (D.splitLeadMix v₀).1 = [])
    {t : ℕ} (ht : t ≤ seq₀.length) (q : List D.LIdx × D.RuleIdx × List D.RIdx) :
    bN.repr (T (bM q)) (D.vertex u₀ seq₀ v₀ t) =
      match q.2.1 with
      | Sum.inl α =>
        if q = (q.1, Sum.inl α, seq₀.map D.mixR ++ v₀) ∧
            q.1 ++ [D.pureL α] = u₀ ∧ t = 0 then 1 else 0
      | Sum.inr (Sum.inl β) =>
        if q = (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β), q.2.2) ∧
            D.pureR β :: q.2.2 = v₀ ∧ t = seq₀.length then 1 else 0
      | Sum.inr (Sum.inr _i) =>
        (if ∃ _ht_prev : 0 < t,
            q = (u₀ ++ (seq₀.take (t - 1)).map D.mixL,
              Sum.inr (Sum.inr seq₀[t - 1]),
              (seq₀.drop t).map D.mixR ++ v₀) then 1 else 0) -
        (if ∃ _ht_lt : t < seq₀.length,
            q = (u₀ ++ (seq₀.take t).map D.mixL,
              Sum.inr (Sum.inr seq₀[t]),
              (seq₀.drop (t + 1)).map D.mixR ++ v₀) then 1 else 0) := by
  rcases q with ⟨u', ρ', v'⟩
  rw [hT]
  rcases ρ' with α' | β' | i'
  · dsimp only
    rw [bN.repr_self, Finsupp.single_apply, D.compOfM_vertex_inl]
    have hvc := D.compOfM_valid (u', Sum.inl α', v')
    have heq_iff : D.vertex (D.compOfM (u', Sum.inl α', v')).1
        (D.compOfM (u', Sum.inl α', v')).2.1
        (D.compOfM (u', Sum.inl α', v')).2.2 0 = D.vertex u₀ seq₀ v₀ t ↔
        (u', (Sum.inl α' : D.RuleIdx), v') = (u', Sum.inl α', seq₀.map D.mixR ++ v₀) ∧
          u' ++ [D.pureL α'] = u₀ ∧ t = 0 := by
      constructor
      · intro h
        obtain ⟨hc1, hc2, hc3, ht0⟩ :=
          D.vertex_inj hvc.1 hvc.2 hu₀ hv₀ (Nat.zero_le _) ht h
        have hcomp' : D.compOfM (u', Sum.inl α', v') = (u₀, seq₀, v₀) :=
          Prod.ext hc1 (Prod.ext hc2 hc3)
        obtain ⟨hu_eq, hv_eq⟩ := (D.compOfM_eq_iff_inl hv₀ u' α' v').mp hcomp'
        exact ⟨by simp [hv_eq], hu_eq, ht0.symm⟩
      · rintro ⟨hv_eq, hu_eq, rfl⟩
        have hv' : v' = seq₀.map D.mixR ++ v₀ := (Prod.mk.inj (Prod.mk.inj hv_eq).2).2
        have hcomp' : D.compOfM (u', Sum.inl α', v') = (u₀, seq₀, v₀) :=
          (D.compOfM_eq_iff_inl hv₀ u' α' v').mpr ⟨hu_eq, hv'⟩
        rw [hcomp']
    by_cases h1 : D.vertex (D.compOfM (u', Sum.inl α', v')).1
        (D.compOfM (u', Sum.inl α', v')).2.1
        (D.compOfM (u', Sum.inl α', v')).2.2 0 = D.vertex u₀ seq₀ v₀ t
    · rw [ite_eq_left h1.symm, ite_eq_left (heq_iff.mp h1)]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right (mt heq_iff.mpr h1)]
  · dsimp only
    rw [bN.repr_self, Finsupp.single_apply, D.compOfM_vertex_inr_inl]
    have hvc := D.compOfM_valid (u', Sum.inr (Sum.inl β'), v')
    have heq_iff : D.vertex (D.compOfM (u', Sum.inr (Sum.inl β'), v')).1
        (D.compOfM (u', Sum.inr (Sum.inl β'), v')).2.1
        (D.compOfM (u', Sum.inr (Sum.inl β'), v')).2.2
        (D.compOfM (u', Sum.inr (Sum.inl β'), v')).2.1.length = D.vertex u₀ seq₀ v₀ t ↔
        (u', (Sum.inr (Sum.inl β') : D.RuleIdx), v') =
            (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β'), v') ∧
          D.pureR β' :: v' = v₀ ∧ t = seq₀.length := by
      constructor
      · intro h
        obtain ⟨hc1, hc2, hc3, htl⟩ :=
          D.vertex_inj hvc.1 hvc.2 hu₀ hv₀ (le_refl _) ht h
        have hcomp' : D.compOfM (u', Sum.inr (Sum.inl β'), v') = (u₀, seq₀, v₀) :=
          Prod.ext hc1 (Prod.ext hc2 hc3)
        obtain ⟨hu_eq, hv_eq⟩ := (D.compOfM_eq_iff_inr_inl hu₀ u' β' v').mp hcomp'
        rw [hc2] at htl
        exact ⟨by simp [hu_eq], hv_eq, htl.symm⟩
      · rintro ⟨hu_eq, hv_eq, rfl⟩
        have hu' : u' = u₀ ++ seq₀.map D.mixL := (Prod.mk.inj hu_eq).1
        have hcomp' : D.compOfM (u', Sum.inr (Sum.inl β'), v') = (u₀, seq₀, v₀) :=
          (D.compOfM_eq_iff_inr_inl hu₀ u' β' v').mpr ⟨hu', hv_eq⟩
        rw [hcomp']
    by_cases h1 : D.vertex (D.compOfM (u', Sum.inr (Sum.inl β'), v')).1
        (D.compOfM (u', Sum.inr (Sum.inl β'), v')).2.1
        (D.compOfM (u', Sum.inr (Sum.inl β'), v')).2.2
        (D.compOfM (u', Sum.inr (Sum.inl β'), v')).2.1.length = D.vertex u₀ seq₀ v₀ t
    · rw [ite_eq_left h1.symm, ite_eq_left (heq_iff.mp h1)]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right (mt heq_iff.mpr h1)]
  · dsimp only
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, bN.repr_self, bN.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    have hcv := D.compOfM_vertex_inr_inr u' i' v'
    have hvc := D.compOfM_valid (u', Sum.inr (Sum.inr i'), v')
    set k := (D.splitTrailMix u').2.length
    rw [hcv.1, hcv.2.1]
    have h1_iff : D.vertex (D.compOfM (u', Sum.inr (Sum.inr i'), v')).1
        (D.compOfM (u', Sum.inr (Sum.inr i'), v')).2.1
        (D.compOfM (u', Sum.inr (Sum.inr i'), v')).2.2 (k + 1) = D.vertex u₀ seq₀ v₀ t ↔
        ∃ ht_prev : 0 < t,
          (u', (Sum.inr (Sum.inr i') : D.RuleIdx), v') =
            (u₀ ++ (seq₀.take (t - 1)).map D.mixL,
              Sum.inr (Sum.inr seq₀[t - 1]),
              (seq₀.drop t).map D.mixR ++ v₀) := by
      constructor
      · intro h
        obtain ⟨hc1, hc2, hc3, hk_eq⟩ :=
          D.vertex_inj hvc.1 hvc.2 hu₀ hv₀ (Nat.succ_le_of_lt hcv.2.2.1) ht h
        have hcomp' : D.compOfM (u', Sum.inr (Sum.inr i'), v') = (u₀, seq₀, v₀) :=
          Prod.ext hc1 (Prod.ext hc2 hc3)
        have htpos : 0 < t := by rw [← hk_eq]; exact Nat.succ_pos k
        obtain ⟨j, hj1, hj2, hj3⟩ := (D.compOfM_eq_iff_inr_inr hu₀ hv₀ u' i' v').mp hcomp'
        have hj_eq : j.1 = k := by
          have hsp_j := D.splitTrailMix_append_of_no_trail hu₀ (seq₀.take j.1)
          have hk' : k = (D.splitTrailMix u').2.length := rfl
          rw [hj1, hsp_j, List.length_take, min_eq_left (Nat.le_of_lt j.2)] at hk'
          exact hk'.symm
        have hjt : j.1 = t - 1 := by omega
        have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel htpos
        refine ⟨htpos, ?_⟩
        subst hj1 hj2 hj3
        simp only [Fin.getElem_fin, hjt, ht1]
      · rintro ⟨htpos, hq⟩
        have h_eq : D.compOfM (u', Sum.inr (Sum.inr i'), v') = (u₀, seq₀, v₀) := by
          refine (D.compOfM_eq_iff_inr_inr hu₀ hv₀ u' i' v').mpr ⟨⟨t - 1, by omega⟩, ?_⟩
          obtain ⟨hu', h2⟩ := Prod.mk.inj hq
          obtain ⟨hi', hv'⟩ := Prod.mk.inj h2
          have hi'' := Sum.inr.inj (Sum.inr.inj hi')
          have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel htpos
          exact ⟨hu', hi'', by simpa [ht1] using hv'⟩
        have hk_eq : k + 1 = t := by
          obtain ⟨hu', _⟩ := Prod.mk.inj hq
          have hk' : k = (D.splitTrailMix u').2.length := rfl
          rw [hu', D.splitTrailMix_append_of_no_trail hu₀, List.length_take,
            min_eq_left (by omega)] at hk'
          omega
        rw [h_eq, hk_eq]
    have h0_iff : D.vertex (D.compOfM (u', Sum.inr (Sum.inr i'), v')).1
        (D.compOfM (u', Sum.inr (Sum.inr i'), v')).2.1
        (D.compOfM (u', Sum.inr (Sum.inr i'), v')).2.2 k = D.vertex u₀ seq₀ v₀ t ↔
        ∃ ht_lt : t < seq₀.length,
          (u', (Sum.inr (Sum.inr i') : D.RuleIdx), v') =
            (u₀ ++ (seq₀.take t).map D.mixL,
              Sum.inr (Sum.inr seq₀[t]),
              (seq₀.drop (t + 1)).map D.mixR ++ v₀) := by
      constructor
      · intro h
        obtain ⟨hc1, hc2, hc3, hk_eq⟩ :=
          D.vertex_inj hvc.1 hvc.2 hu₀ hv₀ (le_of_lt hcv.2.2.1) ht h
        have hcomp' : D.compOfM (u', Sum.inr (Sum.inr i'), v') = (u₀, seq₀, v₀) :=
          Prod.ext hc1 (Prod.ext hc2 hc3)
        have htlt : t < seq₀.length := by
          rw [← hk_eq, ← hc2]; exact hcv.2.2.1
        obtain ⟨j, hj1, hj2, hj3⟩ := (D.compOfM_eq_iff_inr_inr hu₀ hv₀ u' i' v').mp hcomp'
        have hj_eq : j.1 = t := by
          have hk' : k = (D.splitTrailMix u').2.length := rfl
          rw [hj1, D.splitTrailMix_append_of_no_trail hu₀, List.length_take,
            min_eq_left (le_of_lt j.2)] at hk'
          omega
        refine ⟨htlt, ?_⟩
        subst hj1 hj2 hj3
        simp only [Fin.getElem_fin, hj_eq]
      · rintro ⟨htlt, hq⟩
        have h_eq : D.compOfM (u', Sum.inr (Sum.inr i'), v') = (u₀, seq₀, v₀) := by
          refine (D.compOfM_eq_iff_inr_inr hu₀ hv₀ u' i' v').mpr ⟨⟨t, htlt⟩, ?_⟩
          obtain ⟨hu', h2⟩ := Prod.mk.inj hq
          obtain ⟨hi', hv'⟩ := Prod.mk.inj h2
          exact ⟨hu', Sum.inr.inj (Sum.inr.inj hi'), hv'⟩
        have hk_eq : k = t := by
          obtain ⟨hu', _⟩ := Prod.mk.inj hq
          have hk' : k = (D.splitTrailMix u').2.length := rfl
          rw [hu', D.splitTrailMix_append_of_no_trail hu₀, List.length_take,
            min_eq_left (le_of_lt htlt)] at hk'
          exact hk'
        rw [h_eq, hk_eq]
    congr 1
    · by_cases h1 : D.vertex (D.compOfM (u', Sum.inr (Sum.inr i'), v')).1
          (D.compOfM (u', Sum.inr (Sum.inr i'), v')).2.1
          (D.compOfM (u', Sum.inr (Sum.inr i'), v')).2.2 (k + 1) = D.vertex u₀ seq₀ v₀ t
      · rw [ite_eq_left h1.symm, ite_eq_left (h1_iff.mp h1)]
      · rw [ite_eq_right (Ne.symm h1), ite_eq_right (mt h1_iff.mpr h1)]
    · by_cases h0 : D.vertex (D.compOfM (u', Sum.inr (Sum.inr i'), v')).1
          (D.compOfM (u', Sum.inr (Sum.inr i'), v')).2.1
          (D.compOfM (u', Sum.inr (Sum.inr i'), v')).2.2 k = D.vertex u₀ seq₀ v₀ t
      · rw [ite_eq_left h0.symm, ite_eq_left (h0_iff.mp h0)]
      · rw [ite_eq_right (Ne.symm h0), ite_eq_right (mt h0_iff.mpr h0)]

private lemma eq_zero_of_ker_of_inl_zero {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (bM : Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx))
    (bN : Module.Basis (List D.LIdx × List D.RIdx) K (N_sub K X))
    (T : M_sub K X D.RuleIdx →ₗ[K] N_sub K X)
    (hT : ∀ u ρ v, T (bM (u, ρ, v)) = match ρ with
      | Sum.inl α => bN (u ++ [D.pureL α], v)
      | Sum.inr (Sum.inl β) => bN (u, D.pureR β :: v)
      | Sum.inr (Sum.inr i) => bN (u ++ [D.mixL i], v) - bN (u, D.mixR i :: v))
    {z' : M_sub K X D.RuleIdx} (hz' : T z' = 0)
    (hzero_inl : ∀ (extL : List D.LIdx) (α : Fin D.a) (seq : List (Fin D.m))
      (β : Fin D.b) (extR : List D.RIdx),
      bM.repr z' (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR) = 0) :
    z' = 0 := by
  apply bM.repr.injective
  ext p
  rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
  rcases hcomp_eq : D.compOfM p with ⟨u₀, seq₀, v₀⟩
  have hvalid := D.compOfM_valid p
  have hu₀ : (D.splitTrailMix u₀).2 = [] := by simpa [hcomp_eq] using hvalid.1
  have hv₀ : (D.splitLeadMix v₀).1 = [] := by simpa [hcomp_eq] using hvalid.2
  have hNcoord : ∀ t : ℕ, t ≤ seq₀.length →
      bN.repr (T z') (D.vertex u₀ seq₀ v₀ t) = 0 := fun t _ => by
    rw [hz', map_zero, FunLike.coe_zero, Pi.zero_apply]
  have hdecomp_N : ∀ t : ℕ, t ≤ seq₀.length →
      bN.repr (T z') (D.vertex u₀ seq₀ v₀ t) =
        (∑ q ∈ (bM.repr z').support, bM.repr z' q *
          bN.repr (T (bM q)) (D.vertex u₀ seq₀ v₀ t)) := by
    intro t _
    conv_lhs => rw [← bM.linearCombination_repr z', Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  let aL : K := if h : ∃ extL α, u₀ = extL ++ [D.pureL α] then
    bM.repr z' (h.choose, Sum.inl h.choose_spec.choose, seq₀.map D.mixR ++ v₀) else 0
  let aR : K := if h : ∃ β extR, v₀ = D.pureR β :: extR then
    bM.repr z' (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl h.choose), h.choose_spec.choose) else 0
  let c : ℕ → K := fun t => if h : t < seq₀.length then
    bM.repr z' (u₀ ++ (seq₀.take t).map D.mixL, Sum.inr (Sum.inr seq₀[t]),
      (seq₀.drop (t + 1)).map D.mixR ++ v₀) else 0
  have hsplit_q : ∀ (t : ℕ) (ht : t ≤ seq₀.length) (q : List D.LIdx × D.RuleIdx × List D.RIdx),
      bM.repr z' q * bN.repr (T (bM q)) (D.vertex u₀ seq₀ v₀ t) =
      (if t = 0 ∧ ∃ extL α, u₀ = extL ++ [D.pureL α] ∧
          q = (extL, Sum.inl α, seq₀.map D.mixR ++ v₀) then bM.repr z' q else 0) +
      (if t = seq₀.length ∧ ∃ β extR, v₀ = D.pureR β :: extR ∧
          q = (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β), extR) then bM.repr z' q else 0) +
      (if _ : ∃ ht_prev : 0 < t, q = (u₀ ++ (seq₀.take (t - 1)).map D.mixL,
          Sum.inr (Sum.inr seq₀[t - 1]),
          (seq₀.drop t).map D.mixR ++ v₀) then bM.repr z' q else 0) -
      (if _ : ∃ ht_lt : t < seq₀.length, q = (u₀ ++ (seq₀.take t).map D.mixL,
          Sum.inr (Sum.inr seq₀[t]),
          (seq₀.drop (t + 1)).map D.mixR ++ v₀) then bM.repr z' q else 0) := by
    intro t ht q
    rw [D.repr_T_bM_vertex bM bN T hT hu₀ hv₀ ht q]
    rcases q with ⟨u', ρ', v'⟩
    rcases ρ' with α' | β' | i'
    · have hr1 : ¬ (t = seq₀.length ∧ ∃ β extR, v₀ = D.pureR β :: extR ∧
          (u', (Sum.inl α' : D.RuleIdx), v') = (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β), extR)) := by
        rintro ⟨_, _, _, _, hq⟩; exact absurd (congrArg (fun x => x.2.1) hq) (by simp)
      have hr2 : ¬ ∃ ht_prev : 0 < t, (u', (Sum.inl α' : D.RuleIdx), v') =
          (u₀ ++ (seq₀.take (t - 1)).map D.mixL, Sum.inr (Sum.inr seq₀[t - 1]),
            (seq₀.drop t).map D.mixR ++ v₀) := by
        rintro ⟨_, hq⟩; exact absurd (congrArg (fun x => x.2.1) hq) (by simp)
      have hr3 : ¬ ∃ ht_lt : t < seq₀.length, (u', (Sum.inl α' : D.RuleIdx), v') =
          (u₀ ++ (seq₀.take t).map D.mixL, Sum.inr (Sum.inr seq₀[t]),
            (seq₀.drop (t + 1)).map D.mixR ++ v₀) := by
        rintro ⟨_, hq⟩; exact absurd (congrArg (fun x => x.2.1) hq) (by simp)
      dsimp only
      rw [ite_eq_right hr1, dite_eq_right hr2, dite_eq_right hr3, add_zero, sub_zero]
      by_cases ha : (u', (Sum.inl α' : D.RuleIdx), v') = (u', Sum.inl α', seq₀.map D.mixR ++ v₀) ∧
          u' ++ [D.pureL α'] = u₀ ∧ t = 0
      · have hb : t = 0 ∧ ∃ extL α, u₀ = extL ++ [D.pureL α] ∧
            (u', (Sum.inl α' : D.RuleIdx), v') = (extL, Sum.inl α, seq₀.map D.mixR ++ v₀) :=
          ⟨ha.2.2, u', α', ha.2.1.symm, ha.1⟩
        rw [ite_eq_left ha, ite_eq_left hb, mul_one, add_zero]
      · have hb : ¬ (t = 0 ∧ ∃ extL α, u₀ = extL ++ [D.pureL α] ∧
            (u', (Sum.inl α' : D.RuleIdx), v') = (extL, Sum.inl α, seq₀.map D.mixR ++ v₀)) := by
          rintro ⟨ht0, extL, α, hu, hqq⟩
          obtain ⟨hu', h2⟩ := Prod.mk.inj hqq
          obtain ⟨hα', hv'⟩ := Prod.mk.inj h2
          obtain rfl := Sum.inl.inj hα'
          subst hu' hv'
          exact ha ⟨rfl, hu.symm, ht0⟩
        rw [ite_eq_right ha, ite_eq_right hb, mul_zero]
        simp
    · have ha_no : ¬ (t = 0 ∧ ∃ extL α, u₀ = extL ++ [D.pureL α] ∧
          (u', (Sum.inr (Sum.inl β') : D.RuleIdx), v') = (extL, Sum.inl α, seq₀.map D.mixR ++ v₀)) := by
        rintro ⟨_, _, _, _, hq⟩; exact absurd (congrArg (fun x => x.2.1) hq) (by simp)
      have hc_no : ¬ ∃ ht_prev : 0 < t, (u', (Sum.inr (Sum.inl β') : D.RuleIdx), v') =
          (u₀ ++ (seq₀.take (t - 1)).map D.mixL, Sum.inr (Sum.inr seq₀[t - 1]),
            (seq₀.drop t).map D.mixR ++ v₀) := by
        rintro ⟨_, hq⟩; exact absurd (congrArg (fun x => x.2.1) hq) (by simp)
      have hd_no : ¬ ∃ ht_lt : t < seq₀.length, (u', (Sum.inr (Sum.inl β') : D.RuleIdx), v') =
          (u₀ ++ (seq₀.take t).map D.mixL, Sum.inr (Sum.inr seq₀[t]),
            (seq₀.drop (t + 1)).map D.mixR ++ v₀) := by
        rintro ⟨_, hq⟩; exact absurd (congrArg (fun x => x.2.1) hq) (by simp)
      dsimp only
      rw [ite_eq_right ha_no, zero_add, dite_eq_right hc_no, dite_eq_right hd_no]
      by_cases ha : (u', (Sum.inr (Sum.inl β') : D.RuleIdx), v') =
          (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β'), v') ∧
          D.pureR β' :: v' = v₀ ∧ t = seq₀.length
      · have hb : t = seq₀.length ∧ ∃ β extR, v₀ = D.pureR β :: extR ∧
            (u', (Sum.inr (Sum.inl β') : D.RuleIdx), v') =
              (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β), extR) :=
          ⟨ha.2.2, β', v', ha.2.1.symm, ha.1⟩
        rw [ite_eq_left ha, ite_eq_left hb, mul_one, add_zero, sub_zero]
      · have hb : ¬ (t = seq₀.length ∧ ∃ β extR, v₀ = D.pureR β :: extR ∧
            (u', (Sum.inr (Sum.inl β') : D.RuleIdx), v') =
              (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β), extR)) := by
          rintro ⟨htL, β, extR, hv0, hq⟩
          have hβ : β' = β := Sum.inl.inj (Sum.inr.inj (congrArg (fun x => x.2.1) hq))
          subst hβ
          have hv' : v' = extR := (Prod.mk.inj (Prod.mk.inj hq).2).2
          subst hv'
          exact ha ⟨hq, hv0.symm, htL⟩
        rw [ite_eq_right ha, ite_eq_right hb, mul_zero, add_zero, sub_zero]
    · have ha_no : ¬ (t = 0 ∧ ∃ extL α, u₀ = extL ++ [D.pureL α] ∧
          (u', (Sum.inr (Sum.inr i') : D.RuleIdx), v') = (extL, Sum.inl α, seq₀.map D.mixR ++ v₀)) := by
        rintro ⟨_, _, _, _, hq⟩; exact absurd (congrArg (fun x => x.2.1) hq) (by simp)
      have hb_no : ¬ (t = seq₀.length ∧ ∃ β extR, v₀ = D.pureR β :: extR ∧
          (u', (Sum.inr (Sum.inr i') : D.RuleIdx), v') = (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β), extR)) := by
        rintro ⟨_, _, _, _, hq⟩; exact absurd (congrArg (fun x => x.2.1) hq) (by simp)
      dsimp only
      rw [ite_eq_right ha_no, ite_eq_right hb_no, zero_add, zero_add]
      by_cases hc : ∃ ht_prev : 0 < t, (u', (Sum.inr (Sum.inr i') : D.RuleIdx), v') =
          (u₀ ++ (seq₀.take (t - 1)).map D.mixL,
            Sum.inr (Sum.inr seq₀[t - 1]),
            (seq₀.drop t).map D.mixR ++ v₀)
      · obtain ⟨htp, hq⟩ := hc
        have hd_no : ¬ ∃ ht_lt : t < seq₀.length, (u', (Sum.inr (Sum.inr i') : D.RuleIdx), v') =
            (u₀ ++ (seq₀.take t).map D.mixL,
              Sum.inr (Sum.inr seq₀[t]),
              (seq₀.drop (t + 1)).map D.mixR ++ v₀) := by
          rintro ⟨hlt, hq2⟩
          rw [hq] at hq2
          have hu_len := congrArg (fun x => x.1.length) hq2
          simp only [List.length_append, List.length_map, List.length_take,
            min_eq_left (by omega : t - 1 ≤ seq₀.length),
            min_eq_left (le_of_lt hlt)] at hu_len
          omega
        rw [ite_eq_left ⟨htp, hq⟩, dite_eq_left ⟨htp, hq⟩, ite_eq_right hd_no, dite_eq_right hd_no]
        ring
      · rw [ite_eq_right hc, dite_eq_right hc]
        by_cases hd : ∃ ht_lt : t < seq₀.length, (u', (Sum.inr (Sum.inr i') : D.RuleIdx), v') =
            (u₀ ++ (seq₀.take t).map D.mixL,
              Sum.inr (Sum.inr seq₀[t]),
              (seq₀.drop (t + 1)).map D.mixR ++ v₀)
        · obtain ⟨hlt, hq⟩ := hd
          rw [ite_eq_left ⟨hlt, hq⟩, dite_eq_left ⟨hlt, hq⟩]
          ring
        · rw [ite_eq_right hd, dite_eq_right hd]
          ring
  have hsum_aL : ∀ t : ℕ,
      (∑ q ∈ (bM.repr z').support,
        if t = 0 ∧ ∃ extL α, u₀ = extL ++ [D.pureL α] ∧
            q = (extL, Sum.inl α, seq₀.map D.mixR ++ v₀) then bM.repr z' q else 0) =
      if t = 0 then aL else 0 := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      rw [ite_eq_left rfl]
      dsimp only [aL]
      by_cases hEx : ∃ extL α, u₀ = extL ++ [D.pureL α]
      · rw [dite_eq_left hEx]
        let q0 := (hEx.choose, (Sum.inl hEx.choose_spec.choose : D.RuleIdx),
          seq₀.map D.mixR ++ v₀)
        have huniq : ∀ q, (0 = 0 ∧ ∃ extL α, u₀ = extL ++ [D.pureL α] ∧
            q = (extL, Sum.inl α, seq₀.map D.mixR ++ v₀)) ↔ q = q0 := by
          intro q
          constructor
          · rintro ⟨_, extL, α, hu, rfl⟩
            obtain ⟨rfl, rfl⟩ := D.pureL_append_inj (hu.symm.trans hEx.choose_spec.choose_spec)
            rfl
          · rintro rfl
            exact ⟨rfl, hEx.choose, hEx.choose_spec.choose, hEx.choose_spec.choose_spec, rfl⟩
        by_cases hmem : q0 ∈ (bM.repr z').support
        · refine (Finset.sum_eq_single q0 ?_ (fun h => absurd hmem h)).trans ?_
          · intro q _ hne; exact ite_eq_right (fun h => hne ((huniq q).mp h))
          · exact ite_eq_left ((huniq q0).mpr rfl)
        · refine (Finset.sum_eq_zero ?_).trans ?_
          · intro q hq; exact ite_eq_right (fun h => hmem ((huniq q).mp h ▸ hq))
          · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · rw [dite_eq_right hEx]
        refine Finset.sum_eq_zero fun q _ => ite_eq_right ?_
        rintro ⟨_, extL, α, hu, _⟩
        exact hEx ⟨extL, α, hu⟩
    · rw [ite_eq_right ht0]
      refine Finset.sum_eq_zero fun q _ => ite_eq_right (fun h => ht0 h.1)
  have hsum_aR : ∀ t : ℕ,
      (∑ q ∈ (bM.repr z').support,
        if t = seq₀.length ∧ ∃ β extR, v₀ = D.pureR β :: extR ∧
            q = (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β), extR) then bM.repr z' q else 0) =
      if t = seq₀.length then aR else 0 := by
    intro t
    by_cases htL : t = seq₀.length
    · subst htL
      rw [ite_eq_left rfl]
      dsimp only [aR]
      by_cases hEx : ∃ β extR, v₀ = D.pureR β :: extR
      · rw [dite_eq_left hEx]
        let q0 := (u₀ ++ seq₀.map D.mixL,
          (Sum.inr (Sum.inl hEx.choose) : D.RuleIdx), hEx.choose_spec.choose)
        have huniq : ∀ q, (seq₀.length = seq₀.length ∧ ∃ β extR, v₀ = D.pureR β :: extR ∧
            q = (u₀ ++ seq₀.map D.mixL, Sum.inr (Sum.inl β), extR)) ↔ q = q0 := by
          intro q
          constructor
          · rintro ⟨_, β, extR, hv, rfl⟩
            obtain ⟨rfl, rfl⟩ := D.pureR_cons_inj (hv.symm.trans hEx.choose_spec.choose_spec)
            rfl
          · rintro rfl
            exact ⟨rfl, hEx.choose, hEx.choose_spec.choose, hEx.choose_spec.choose_spec, rfl⟩
        by_cases hmem : q0 ∈ (bM.repr z').support
        · refine (Finset.sum_eq_single q0 ?_ (fun h => absurd hmem h)).trans ?_
          · intro q _ hne; exact ite_eq_right (fun h => hne ((huniq q).mp h))
          · exact ite_eq_left ((huniq q0).mpr rfl)
        · refine (Finset.sum_eq_zero ?_).trans ?_
          · intro q hq; exact ite_eq_right (fun h => hmem ((huniq q).mp h ▸ hq))
          · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · rw [dite_eq_right hEx]
        refine Finset.sum_eq_zero fun q _ => ite_eq_right ?_
        rintro ⟨_, β, extR, hv, _⟩
        exact hEx ⟨β, extR, hv⟩
    · rw [ite_eq_right htL]
      refine Finset.sum_eq_zero fun q _ => ite_eq_right (fun h => htL h.1)
  have hsum_c_prev : ∀ (t : ℕ) (ht : t ≤ seq₀.length),
      (∑ q ∈ (bM.repr z').support,
        if _ : ∃ ht_prev : 0 < t, q = (u₀ ++ (seq₀.take (t - 1)).map D.mixL,
            Sum.inr (Sum.inr seq₀[t - 1]),
            (seq₀.drop t).map D.mixR ++ v₀) then bM.repr z' q else 0) =
      if 0 < t then c (t - 1) else 0 := by
    intro t ht
    by_cases htp : 0 < t
    · rw [ite_eq_left htp]
      dsimp only [c]
      rw [dite_eq_left (by omega : t - 1 < seq₀.length)]
      let q0 := (u₀ ++ (seq₀.take (t - 1)).map D.mixL,
        (Sum.inr (Sum.inr seq₀[t - 1]) : D.RuleIdx),
        (seq₀.drop t).map D.mixR ++ v₀)
      have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel htp
      have hq0_eq : (u₀ ++ (seq₀.take (t - 1)).map D.mixL,
          (Sum.inr (Sum.inr seq₀[t - 1]) : D.RuleIdx),
          (seq₀.drop ((t - 1) + 1)).map D.mixR ++ v₀) = q0 := by
        simp [q0, ht1]
      by_cases hmem : q0 ∈ (bM.repr z').support
      · refine (Finset.sum_eq_single q0 ?_ (fun h => absurd hmem h)).trans ?_
        · intro q _ hne; exact dite_eq_right (fun ⟨_, hq2⟩ => hne hq2)
        · rw [dite_eq_left ⟨htp, rfl⟩, hq0_eq]
      · refine (Finset.sum_eq_zero ?_).trans ?_
        · intro q hq
          refine dite_eq_right (fun ⟨_, hq2⟩ => hmem ?_)
          dsimp only [q0]
          exact hq2 ▸ hq
        · rw [hq0_eq]
          exact (Finsupp.notMem_support_iff.mp hmem).symm
    · rw [ite_eq_right htp]
      refine Finset.sum_eq_zero fun q _ => dite_eq_right (fun ⟨htp', _⟩ => htp htp')
  have hsum_c_curr : ∀ (t : ℕ),
      (∑ q ∈ (bM.repr z').support,
        if _ : ∃ ht_lt : t < seq₀.length, q = (u₀ ++ (seq₀.take t).map D.mixL,
            Sum.inr (Sum.inr seq₀[t]),
            (seq₀.drop (t + 1)).map D.mixR ++ v₀) then bM.repr z' q else 0) =
      if t < seq₀.length then c t else 0 := by
    intro t
    by_cases hlt : t < seq₀.length
    · rw [ite_eq_left hlt]
      dsimp only [c]
      rw [dite_eq_left hlt]
      let q0 := (u₀ ++ (seq₀.take t).map D.mixL,
        (Sum.inr (Sum.inr seq₀[t]) : D.RuleIdx),
        (seq₀.drop (t + 1)).map D.mixR ++ v₀)
      by_cases hmem : q0 ∈ (bM.repr z').support
      · refine (Finset.sum_eq_single q0 ?_ (fun h => absurd hmem h)).trans ?_
        · intro q _ hne; exact dite_eq_right (fun ⟨_, hq2⟩ => hne hq2)
        · exact dite_eq_left ⟨hlt, rfl⟩
      · refine (Finset.sum_eq_zero ?_).trans ?_
        · intro q hq
          refine dite_eq_right (fun ⟨_, hq2⟩ => hmem ?_)
          dsimp only [q0]
          exact hq2 ▸ hq
        · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · rw [ite_eq_right hlt]
      refine Finset.sum_eq_zero fun q _ => dite_eq_right (fun ⟨hlt', _⟩ => hlt hlt')
  have heq_rec : ∀ t : ℕ, t ≤ seq₀.length →
      (if t = 0 then aL else 0) + (if t = seq₀.length then aR else 0) +
      (if 0 < t then c (t - 1) else 0) - (if t < seq₀.length then c t else 0) = 0 := by
    intro t ht
    have hz0 := hNcoord t ht
    rw [hdecomp_N t ht] at hz0
    simp_rw [hsplit_q t ht] at hz0
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsum_aL t, hsum_aR t, hsum_c_prev t ht, hsum_c_curr t] at hz0
    exact hz0
  have haL_or_noR : (∀ t, t < seq₀.length → c t = 0) ∧ aL = 0 ∧
      (∀ β extR, v₀ = D.pureR β :: extR → aR = 0) := by
    by_cases hExR : ∃ β extR, v₀ = D.pureR β :: extR
    · obtain ⟨β, extR, hv_eq⟩ := hExR
      have haL0 : aL = 0 := by
        dsimp only [aL]
        split_ifs with hExL
        · rw [hv_eq]
          exact hzero_inl hExL.choose hExL.choose_spec.choose seq₀ β extR
        · rfl
      have h0 := heq_rec 0 (Nat.zero_le _)
      simp only [ite_true, lt_irrefl, ite_false, add_zero] at h0
      simp only [eq_comm (a := 0) (b := seq₀.length)] at h0
      have hrec := zero_of_comp_eqs seq₀.length aL aR c h0
        (fun t htp htle => by
          have h := heq_rec t htle
          have ht0 : t ≠ 0 := Nat.ne_of_gt htp
          simpa [ht0, htp] using h) haL0
      exact ⟨hrec.2, haL0, fun _ _ _ => hrec.1⟩
    · have haR0 : aR = 0 := by dsimp only [aR]; rw [dite_eq_right hExR]
      have h0 := heq_rec 0 (Nat.zero_le _)
      simp only [ite_true, haR0, ite_self, add_zero, lt_irrefl, ite_false] at h0
      have hrec := zero_of_comp_eqs_noR seq₀.length aL c h0
        (fun t htp htle => by
          have h := heq_rec t htle
          have ht0 : t ≠ 0 := Nat.ne_of_gt htp
          simpa [ht0, htp, haR0] using h)
      exact ⟨hrec.2, hrec.1, fun β extR hv => absurd ⟨β, extR, hv⟩ hExR⟩
  rcases p with ⟨u, ρ, v⟩
  rcases ρ with α | β | i
  · have hcomp_p := (D.compOfM_eq_iff_inl hv₀ u α v).mp hcomp_eq
    have hExL : ∃ extL α', u₀ = extL ++ [D.pureL α'] := ⟨u, α, hcomp_p.1.symm⟩
    have haL0 := haL_or_noR.2.1
    dsimp only [aL] at haL0
    rw [dite_eq_left hExL] at haL0
    obtain ⟨h1, h2⟩ := D.pureL_append_inj (hExL.choose_spec.choose_spec.symm.trans hcomp_p.1.symm)
    rw [hcomp_p.2]
    convert haL0 using 2
    exact Prod.ext h1.symm (Prod.ext (congrArg Sum.inl h2.symm) rfl)
  · have hcomp_p := (D.compOfM_eq_iff_inr_inl hu₀ u β v).mp hcomp_eq
    have haR0 := haL_or_noR.2.2 β v hcomp_p.2.symm
    dsimp only [aR] at haR0
    have hExR : ∃ β' extR', v₀ = D.pureR β' :: extR' := ⟨β, v, hcomp_p.2.symm⟩
    rw [dite_eq_left hExR] at haR0
    obtain ⟨h1, h2⟩ := D.pureR_cons_inj (hExR.choose_spec.choose_spec.symm.trans hcomp_p.2.symm)
    rw [hcomp_p.1]
    convert haR0 using 2
    exact Prod.ext rfl (Prod.ext (congrArg (fun x => Sum.inr (Sum.inl x)) h1.symm) h2.symm)
  · obtain ⟨j, rfl, rfl, rfl⟩ := (D.compOfM_eq_iff_inr_inr hu₀ hv₀ u i v).mp hcomp_eq
    have hc0 := haL_or_noR.1 j.1 j.2
    dsimp only [c] at hc0
    rw [dite_eq_left j.2] at hc0
    exact hc0

lemma mem_span_abstractCoreEl_of_ker {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (bM : Module.Basis (List D.LIdx × D.RuleIdx × List D.RIdx) K (M_sub K X D.RuleIdx))
    (bN : Module.Basis (List D.LIdx × List D.RIdx) K (N_sub K X))
    (T : M_sub K X D.RuleIdx →ₗ[K] N_sub K X)
    (hT : ∀ u ρ v, T (bM (u, ρ, v)) = match ρ with
      | Sum.inl α => bN (u ++ [D.pureL α], v)
      | Sum.inr (Sum.inl β) => bN (u, D.pureR β :: v)
      | Sum.inr (Sum.inr i) => bN (u ++ [D.mixL i], v) - bN (u, D.mixR i :: v))
    {z : M_sub K X D.RuleIdx} (hz : T z = 0) :
    z ∈ Submodule.span K (Set.range (fun k : List D.LIdx × D.CoreIdx × List D.RIdx =>
      D.abstractCoreEl bM k.1 k.2.1 k.2.2)) := by
  let supp := (bM.repr z).support
  let extractCore : List D.LIdx × D.RuleIdx × List D.RIdx →
      Option (List D.LIdx × D.CoreIdx × List D.RIdx) := fun p =>
    match p.2.1 with
    | Sum.inl α =>
      let sp := D.splitLeadMix p.2.2
      match sp.2 with
      | Sum.inl β :: extR => some (p.1, (α, sp.1, β), extR)
      | _ => none
    | _ => none
  let coreFin : Finset (List D.LIdx × D.CoreIdx × List D.RIdx) :=
    supp.filterMap extractCore (fun a b k ha hb => by
      rcases a with ⟨u1, ρ1, v1⟩
      rcases b with ⟨u2, ρ2, v2⟩
      rcases ρ1 with α1 | β1 | i1 <;> rcases ρ2 with α2 | β2 | i2 <;>
        simp [extractCore] at ha hb
      rcases hsp1 : D.splitLeadMix v1 with ⟨seq1, v1'⟩
      rcases hsp2 : D.splitLeadMix v2 with ⟨seq2, v2'⟩
      rw [hsp1] at ha; rw [hsp2] at hb
      cases v1' with
      | nil => simp at ha
      | cons x1 extR1 =>
        cases x1 with
        | inl β1 =>
          cases v2' with
          | nil => simp at hb
          | cons x2 extR2 =>
            cases x2 with
            | inl β2 =>
              simp only [Option.some.injEq] at ha hb
              subst ha
              rcases Prod.mk.inj hb with ⟨hu2, h2⟩
              rcases Prod.mk.inj h2 with ⟨hcore, hextR⟩
              rcases Prod.mk.inj hcore with ⟨hα, h3⟩
              rcases Prod.mk.inj h3 with ⟨hseq, hβ⟩
              subst hu2 hα hseq hβ hextR
              have hv1 := (D.splitLeadMix_spec v1).1
              have hv2 := (D.splitLeadMix_spec v2).1
              rw [hsp1] at hv1
              rw [hsp2] at hv2
              rw [← hv1, ← hv2]
            | inr _ => simp at hb
        | inr _ => simp at ha)
  let cSub : M_sub K X D.RuleIdx :=
    ∑ k ∈ coreFin,
      bM.repr z (k.1, Sum.inl k.2.1.1, k.2.1.2.1.map D.mixR ++ D.pureR k.2.1.2.2 :: k.2.2) •
        D.abstractCoreEl bM k.1 k.2.1 k.2.2
  have hcSub_mem : cSub ∈ Submodule.span K (Set.range
      (fun k : List D.LIdx × D.CoreIdx × List D.RIdx => D.abstractCoreEl bM k.1 k.2.1 k.2.2)) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let z' : M_sub K X D.RuleIdx := z - cSub
  have hz' : T z' = 0 := by
    dsimp only [z', cSub]
    rw [map_sub, hz, map_sum]
    simp only [map_smul, D.map_abstractCoreEl_eq_zero bM bN T hT, smul_zero, Finset.sum_const_zero,
      sub_zero]
  have hzero_inl : ∀ (extL : List D.LIdx) (α : Fin D.a) (seq : List (Fin D.m))
      (β : Fin D.b) (extR : List D.RIdx),
      bM.repr z' (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR) = 0 := by
    intro extL α seq β extR
    dsimp only [z', cSub]
    rw [map_sub, map_sum, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply]
    have hsum_val : (∑ k ∈ coreFin,
        bM.repr (bM.repr z (k.1, Sum.inl k.2.1.1,
          k.2.1.2.1.map D.mixR ++ D.pureR k.2.1.2.2 :: k.2.2) •
          D.abstractCoreEl bM k.1 k.2.1 k.2.2)
          (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR)) =
        if (extL, (α, seq, β), extR) ∈ coreFin then
          bM.repr z (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR) else 0 := by
      by_cases hmem : (extL, (α, seq, β), extR) ∈ coreFin
      · rw [ite_eq_left hmem, Finset.sum_eq_single (extL, (α, seq, β), extR)]
        · rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            D.repr_abstractCoreEl_inl, ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩, mul_one]
        · rintro ⟨extL', ⟨α', seq', β'⟩, extR'⟩ _ hne
          rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, D.repr_abstractCoreEl_inl]
          have hnot : ¬ (extL' = extL ∧ α' = α ∧ seq' = seq ∧ β' = β ∧ extR' = extR) := by
            rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; exact hne rfl
          rw [ite_eq_right hnot, mul_zero]
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right hmem]
        refine Finset.sum_eq_zero fun k hk => ?_
        rcases k with ⟨extL', ⟨α', seq', β'⟩, extR'⟩
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, D.repr_abstractCoreEl_inl]
        have hnot : ¬ (extL' = extL ∧ α' = α ∧ seq' = seq ∧ β' = β ∧ extR' = extR) := by
          rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; exact hmem hk
        rw [ite_eq_right hnot, mul_zero]
    rw [hsum_val]
    by_cases hmem : (extL, (α, seq, β), extR) ∈ coreFin
    · rw [ite_eq_left hmem, sub_self]
    · rw [ite_eq_right hmem, sub_zero]
      by_contra hnz
      have hsupp : (extL, (Sum.inl α : D.RuleIdx), seq.map D.mixR ++ D.pureR β :: extR) ∈ supp :=
        Finsupp.mem_support_iff.mpr hnz
      apply hmem
      rw [Finset.mem_filterMap]
      refine ⟨(extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR), hsupp, ?_⟩
      dsimp only [extractCore]
      rw [D.splitLeadMix_append_of_no_lead seq (v := D.pureR β :: extR) rfl]
      rfl
  have hz'_zero : z' = 0 := D.eq_zero_of_ker_of_inl_zero bM bN T hT hz' hzero_inl
  have heq_z : z = cSub := sub_eq_zero.mp hz'_zero
  rw [heq_z]
  exact hcSub_mem

noncomputable def J_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Submodule K (M_sub K X D.RuleIdx) :=
  LinearMap.ker (D.evalAdapted.toLinearMap.comp (M_sub K X D.RuleIdx).subtype)

noncomputable def J₀_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Submodule K (M_sub K X D.RuleIdx) :=
  LinearMap.ker (D.evalAdapted₀.toLinearMap.comp (M_sub K X D.RuleIdx).subtype)

noncomputable def evalAdaptedM {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    M_sub K X D.RuleIdx →ₗ[K] N_sub K X where
  toFun x := ⟨D.evalAdapted x.1, by
    change gradeProj inrCount 1 (D.evalAdapted x.1) = D.evalAdapted x.1
    rw [D.gradeProj_inrCount_evalAdapted, x.2]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

noncomputable def evalAdapted₀M {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    M_sub K X D.RuleIdx →ₗ[K] N_sub K X where
  toFun x := ⟨D.evalAdapted₀ x.1, by
    change gradeProj inrCount 1 (D.evalAdapted₀ x.1) = D.evalAdapted₀ x.1
    rw [D.gradeProj_inrCount_evalAdapted₀, x.2]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

lemma J_sub_eq_ker_evalAdaptedM {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    D.J_sub = LinearMap.ker D.evalAdaptedM := by
  ext x
  simp [J_sub, evalAdaptedM, Subtype.ext_iff]

lemma J₀_sub_eq_ker_evalAdapted₀M {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    D.J₀_sub = LinearMap.ker D.evalAdapted₀M := by
  ext x
  simp [J₀_sub, evalAdapted₀M, Subtype.ext_iff]

lemma coreBasisEl_eq_abstractCoreEl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    D.coreBasisEl extL c extR = (D.abstractCoreEl D.basisM extL c extR).1 := by
  rcases c with ⟨α, seq, β⟩
  rw [D.coreBasisEl_eq_basisM]
  dsimp only [abstractCoreEl]
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_add, Submodule.coe_sub]

lemma coreBasis₀El_eq_abstractCoreEl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    D.coreBasis₀El extL c extR = (D.abstractCoreEl D.basisM₀ extL c extR).1 := by
  rcases c with ⟨α, seq, β⟩
  rw [D.coreBasis₀El_eq_basisM₀]
  dsimp only [abstractCoreEl]
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_add, Submodule.coe_sub]

noncomputable def basisJ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Module.Basis (List D.LIdx × D.CoreIdx × List D.RIdx) K D.J_sub := by
  let v : List D.LIdx × D.CoreIdx × List D.RIdx → D.J_sub := fun k =>
    ⟨D.abstractCoreEl D.basisM k.1 k.2.1 k.2.2, by
      rw [D.J_sub_eq_ker_evalAdaptedM, LinearMap.mem_ker]
      apply Subtype.ext
      change D.evalAdapted (D.abstractCoreEl D.basisM k.1 k.2.1 k.2.2).1 = 0
      rw [← D.coreBasisEl_eq_abstractCoreEl]
      exact D.evalAdapted_coreBasisEl k.1 k.2.1 k.2.2⟩
  have hv_indep : LinearIndependent K v := by
    have hli := D.abstractCoreEl_linearIndependent D.basisM
    refine LinearIndependent.of_comp D.J_sub.subtype ?_
    exact hli
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    have hxker : D.evalAdaptedM x.1 = 0 := Subtype.ext x.2
    have hspanM := D.mem_span_abstractCoreEl_of_ker D.basisM D.basisN D.evalAdaptedM
      (fun u ρ v => Subtype.ext (by
        have h := D.evalAdapted_basisM u ρ v
        rcases ρ with α | β | i <;> exact h)) hxker
    have hsub : (Submodule.span K (Set.range
        (fun k : List D.LIdx × D.CoreIdx × List D.RIdx =>
          D.abstractCoreEl D.basisM k.1 k.2.1 k.2.2))).comap D.J_sub.subtype =
        Submodule.span K (Set.range v) := by
      apply le_antisymm
      · intro z hz
        change z.1 ∈ Submodule.span K (Set.range (D.J_sub.subtype ∘ v)) at hz
        rw [Set.range_comp, ← Submodule.map_span] at hz
        rcases hz with ⟨z', hz', hz_eq⟩
        rwa [← Subtype.ext (show z'.1 = z.1 from hz_eq)]
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, rfl⟩
    rw [← hsub]
    exact hspanM
  exact Module.Basis.mk hv_indep hv_span

noncomputable def basisJ₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Module.Basis (List D.LIdx × D.CoreIdx × List D.RIdx) K D.J₀_sub := by
  let v : List D.LIdx × D.CoreIdx × List D.RIdx → D.J₀_sub := fun k =>
    ⟨D.abstractCoreEl D.basisM₀ k.1 k.2.1 k.2.2, by
      rw [D.J₀_sub_eq_ker_evalAdapted₀M, LinearMap.mem_ker]
      apply Subtype.ext
      change D.evalAdapted₀ (D.abstractCoreEl D.basisM₀ k.1 k.2.1 k.2.2).1 = 0
      rw [← D.coreBasis₀El_eq_abstractCoreEl]
      exact D.evalAdapted₀_coreBasis₀El k.1 k.2.1 k.2.2⟩
  have hv_indep : LinearIndependent K v := by
    have hli := D.abstractCoreEl_linearIndependent D.basisM₀
    refine LinearIndependent.of_comp D.J₀_sub.subtype ?_
    exact hli
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    have hxker : D.evalAdapted₀M x.1 = 0 := Subtype.ext x.2
    have hspanM := D.mem_span_abstractCoreEl_of_ker D.basisM₀ D.basisN₀ D.evalAdapted₀M
      (fun u ρ v => Subtype.ext (by
        have h := D.evalAdapted₀_basisM₀ u ρ v
        rcases ρ with α | β | i <;> exact h)) hxker
    have hsub : (Submodule.span K (Set.range
        (fun k : List D.LIdx × D.CoreIdx × List D.RIdx =>
          D.abstractCoreEl D.basisM₀ k.1 k.2.1 k.2.2))).comap D.J₀_sub.subtype =
        Submodule.span K (Set.range v) := by
      apply le_antisymm
      · intro z hz
        change z.1 ∈ Submodule.span K (Set.range (D.J₀_sub.subtype ∘ v)) at hz
        rw [Set.range_comp, ← Submodule.map_span] at hz
        rcases hz with ⟨z', hz', hz_eq⟩
        rwa [← Subtype.ext (show z'.1 = z.1 from hz_eq)]
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, rfl⟩
    rw [← hsub]
    exact hspanM
  exact Module.Basis.mk hv_indep hv_span

lemma basisJ_apply {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    (D.basisJ (extL, c, extR)).1.1 = D.coreBasisEl extL c extR := by
  dsimp only [basisJ]
  rw [Module.Basis.mk_apply, D.coreBasisEl_eq_abstractCoreEl]

lemma basisJ₀_apply {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    (D.basisJ₀ (extL, c, extR)).1.1 = D.coreBasis₀El extL c extR := by
  dsimp only [basisJ₀]
  rw [Module.Basis.mk_apply, D.coreBasis₀El_eq_abstractCoreEl]

/-! #### Bimodule Quotient `J / (S_+ J + J S_+) ≃ₗ[K] (CoreIdx →₀ K)` -/

noncomputable def tapeAugSubmodule (K X Rule : Type*) [Field K] :
    Submodule K (FreeAlgebra K (X ⊕ Rule)) :=
  (LinearMap.ker (augHom K X).toLinearMap).map
    (FreeAlgebra.lift K (fun x : X => FreeAlgebra.ι K (Sum.inl x))).toLinearMap

noncomputable def bimodSubJ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Submodule K D.J_sub :=
  Submodule.span K { j : D.J_sub |
    ∃ s ∈ tapeAugSubmodule K X D.RuleIdx, ∃ j₀ : D.J_sub,
      j.1.1 = s * j₀.1.1 ∨ j.1.1 = j₀.1.1 * s }

noncomputable def coreQuotMap {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    D.J_sub →ₗ[K] (D.CoreIdx →₀ K) :=
  D.basisJ.constr K fun k =>
    Finsupp.single k.2.1
      (augHom K X (D.equivL (evalWord k.1)) * augHom K X (D.equivR (evalWord k.2.2)))

lemma coreQuotMap_basisJ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (extL : List D.LIdx) (c : D.CoreIdx) (extR : List D.RIdx) :
    D.coreQuotMap (D.basisJ (extL, c, extR)) =
      Finsupp.single c (augHom K X (D.equivL (evalWord extL)) *
        augHom K X (D.equivR (evalWord extR))) := by
  dsimp only [coreQuotMap]
  rw [Module.Basis.constr_basis]

lemma coreQuotMap_left_mul {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (s : FreeAlgebra K X) (j j' : D.J_sub) (hj' : j'.1.1 = D.embedTapeA s * j.1.1) :
    D.coreQuotMap j' = augHom K X s • D.coreQuotMap j := by
  have hs_de : s = ∑ u ∈ (toMA (D.equivL.symm s)).coeff.support,
      (toMA (D.equivL.symm s)).coeff u • D.equivL (evalWord (FreeMonoid.toList u)) := by
    have h := congrArg D.equivL (sum_coeff_evalWord (D.equivL.symm s))
    rw [D.equivL.apply_symm_apply, map_sum] at h
    simpa only [map_smul] using h.symm
  have hj_de : j = ∑ k ∈ (D.basisJ.repr j).support, D.basisJ.repr j k • D.basisJ k := by
    have h := (D.basisJ.linearCombination_repr j).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  have hprod : j'.1.1 =
      ∑ u ∈ (toMA (D.equivL.symm s)).coeff.support,
        ∑ k ∈ (D.basisJ.repr j).support,
          ((toMA (D.equivL.symm s)).coeff u * D.basisJ.repr j k) •
            (D.basisJ (FreeMonoid.toList u ++ k.1, k.2.1, k.2.2)).1.1 := by
    conv_lhs => rw [hj', hs_de, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, smul_mul_assoc]
    conv_lhs => rw [hj_de]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.mul_sum,
      Finset.smul_sum, mul_smul_comm, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with ⟨k1, c, k2⟩
    simp only [D.basisJ_apply, coreBasisEl, evalWord_append, map_mul, mul_assoc]
  have hj'_eq : j' =
      ∑ u ∈ (toMA (D.equivL.symm s)).coeff.support,
        ∑ k ∈ (D.basisJ.repr j).support,
          ((toMA (D.equivL.symm s)).coeff u * D.basisJ.repr j k) •
            D.basisJ (FreeMonoid.toList u ++ k.1, k.2.1, k.2.2) := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hprod]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rw [hj'_eq, map_sum]
  simp only [map_sum, map_smul, D.coreQuotMap_basisJ]
  have haug_s : augHom K X s =
      ∑ u ∈ (toMA (D.equivL.symm s)).coeff.support,
        (toMA (D.equivL.symm s)).coeff u * augHom K X (D.equivL (evalWord (FreeMonoid.toList u))) := by
    conv_lhs => rw [hs_de, map_sum]
    simp [map_smul, smul_eq_mul]
  have hRHS : augHom K X s • D.coreQuotMap j =
      ∑ u ∈ (toMA (D.equivL.symm s)).coeff.support,
        ∑ k ∈ (D.basisJ.repr j).support,
          ((toMA (D.equivL.symm s)).coeff u * D.basisJ.repr j k) •
            Finsupp.single k.2.1
              (augHom K X (D.equivL (evalWord (FreeMonoid.toList u ++ k.1))) *
                augHom K X (D.equivR (evalWord k.2.2))) := by
    conv_lhs => rw [hj_de, map_sum, haug_s, Finset.sum_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, D.coreQuotMap_basisJ, evalWord_append, map_mul, map_mul, Finsupp.smul_single,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  rw [hRHS]

lemma coreQuotMap_right_mul {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (s : FreeAlgebra K X) (j j' : D.J_sub) (hj' : j'.1.1 = j.1.1 * D.embedTapeA s) :
    D.coreQuotMap j' = augHom K X s • D.coreQuotMap j := by
  have hs_de : s = ∑ v ∈ (toMA (D.equivR.symm s)).coeff.support,
      (toMA (D.equivR.symm s)).coeff v • D.equivR (evalWord (FreeMonoid.toList v)) := by
    have h := congrArg D.equivR (sum_coeff_evalWord (D.equivR.symm s))
    rw [D.equivR.apply_symm_apply, map_sum] at h
    simpa only [map_smul] using h.symm
  have hj_de : j = ∑ k ∈ (D.basisJ.repr j).support, D.basisJ.repr j k • D.basisJ k := by
    have h := (D.basisJ.linearCombination_repr j).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  have hprod : j'.1.1 =
      ∑ v ∈ (toMA (D.equivR.symm s)).coeff.support,
        ∑ k ∈ (D.basisJ.repr j).support,
          ((toMA (D.equivR.symm s)).coeff v * D.basisJ.repr j k) •
            (D.basisJ (k.1, k.2.1, k.2.2 ++ FreeMonoid.toList v)).1.1 := by
    conv_lhs => rw [hj', hs_de, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, mul_smul_comm]
    conv_lhs => rw [hj_de]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_mul,
      Finset.smul_sum, smul_mul_assoc, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rcases k with ⟨k1, c, k2⟩
    simp only [D.basisJ_apply, coreBasisEl, evalWord_append, map_mul, mul_assoc]
  have hj'_eq : j' =
      ∑ v ∈ (toMA (D.equivR.symm s)).coeff.support,
        ∑ k ∈ (D.basisJ.repr j).support,
          ((toMA (D.equivR.symm s)).coeff v * D.basisJ.repr j k) •
            D.basisJ (k.1, k.2.1, k.2.2 ++ FreeMonoid.toList v) := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hprod]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rw [hj'_eq, map_sum]
  simp only [map_sum, map_smul, D.coreQuotMap_basisJ]
  have haug_s : augHom K X s =
      ∑ v ∈ (toMA (D.equivR.symm s)).coeff.support,
        (toMA (D.equivR.symm s)).coeff v * augHom K X (D.equivR (evalWord (FreeMonoid.toList v))) := by
    conv_lhs => rw [hs_de, map_sum]
    simp [map_smul, smul_eq_mul]
  have hRHS : augHom K X s • D.coreQuotMap j =
      ∑ v ∈ (toMA (D.equivR.symm s)).coeff.support,
        ∑ k ∈ (D.basisJ.repr j).support,
          ((toMA (D.equivR.symm s)).coeff v * D.basisJ.repr j k) •
            Finsupp.single k.2.1
              (augHom K X (D.equivL (evalWord k.1)) *
                augHom K X (D.equivR (evalWord (k.2.2 ++ FreeMonoid.toList v)))) := by
    conv_lhs => rw [hj_de, map_sum, haug_s, Finset.sum_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, D.coreQuotMap_basisJ, evalWord_append, map_mul, map_mul, Finsupp.smul_single,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  rw [hRHS]

lemma ker_coreQuotMap_eq_bimodSubJ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    LinearMap.ker D.coreQuotMap = D.bimodSubJ := by
  apply le_antisymm
  · intro j hj
    have hj_de : j = ∑ k ∈ (D.basisJ.repr j).support, D.basisJ.repr j k • D.basisJ k := by
      have h := (D.basisJ.linearCombination_repr j).symm
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
    have hc_zero : ∑ k ∈ (D.basisJ.repr j).support,
        (D.basisJ.repr j k * augHom K X (D.equivL (evalWord k.1)) *
          augHom K X (D.equivR (evalWord k.2.2))) • D.basisJ ([], k.2.1, []) = 0 := by
      have hq : D.coreQuotMap j = 0 := LinearMap.mem_ker.mp hj
      conv_lhs at hq => rw [hj_de, map_sum]
      simp only [map_smul, D.coreQuotMap_basisJ] at hq
      have hf_eq : ∀ c : D.CoreIdx,
          (∑ k ∈ (D.basisJ.repr j).support with k.2.1 = c,
            D.basisJ.repr j k * augHom K X (D.equivL (evalWord k.1)) *
              augHom K X (D.equivR (evalWord k.2.2))) = 0 := by
        intro c
        have hc := congrArg (fun g : D.CoreIdx →₀ K => g c) hq
        rw [FunLike.coe_zero, Pi.zero_apply, FunLike.coe_sum, Finset.sum_apply] at hc
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
          mul_ite, mul_zero] at hc
        rw [← Finset.sum_filter] at hc
        simpa [eq_comm, mul_assoc] using hc
      have hpart : (∑ k ∈ (D.basisJ.repr j).support,
          (D.basisJ.repr j k * augHom K X (D.equivL (evalWord k.1)) *
            augHom K X (D.equivR (evalWord k.2.2))) • D.basisJ ([], k.2.1, [])) =
          ∑ c ∈ ((D.basisJ.repr j).support.image (fun k => k.2.1)),
            (∑ k ∈ (D.basisJ.repr j).support with k.2.1 = c,
              D.basisJ.repr j k * augHom K X (D.equivL (evalWord k.1)) *
                augHom K X (D.equivR (evalWord k.2.2))) • D.basisJ ([], c, []) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := (D.basisJ.repr j).support)
          (t := (D.basisJ.repr j).support.image (fun k => k.2.1))
          (g := fun k => k.2.1) (fun _ hk => Finset.mem_image_of_mem _ hk)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
      rw [hpart]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hf_eq c, zero_smul]
    have hdiff : j = ∑ k ∈ (D.basisJ.repr j).support,
        D.basisJ.repr j k • (D.basisJ k -
          (augHom K X (D.equivL (evalWord k.1)) *
            augHom K X (D.equivR (evalWord k.2.2))) • D.basisJ ([], k.2.1, [])) := by
      apply Subtype.ext
      apply Subtype.ext
      have hj_val : j.1.1 =
          ∑ k ∈ (D.basisJ.repr j).support, D.basisJ.repr j k • (D.basisJ k).1.1 := by
        conv_lhs => rw [hj_de]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      have hcz_val : (∑ k ∈ (D.basisJ.repr j).support,
          (D.basisJ.repr j k * augHom K X (D.equivL (evalWord k.1)) *
            augHom K X (D.equivR (evalWord k.2.2))) • (D.basisJ ([], k.2.1, [])).1.1) = 0 := by
        have h := congrArg (fun x : D.J_sub => x.1.1) hc_zero
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using h
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Submodule.coe_sub, smul_sub,
        Finset.sum_sub_distrib, smul_smul, ← mul_assoc]
      rw [← hj_val, hcz_val, sub_zero]
    rw [hdiff]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    rcases k with ⟨extL, c, extR⟩
    let sL := D.equivL (evalWord extL) - augHom K X (D.equivL (evalWord extL)) • 1
    let sR := D.equivR (evalWord extR) - augHom K X (D.equivR (evalWord extR)) • 1
    have hsL : D.embedTapeA sL ∈ tapeAugSubmodule K X D.RuleIdx := by
      refine Submodule.mem_map.mpr ⟨sL, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      simp [sL]
    have hsR : D.embedTapeA sR ∈ tapeAugSubmodule K X D.RuleIdx := by
      refine Submodule.mem_map.mpr ⟨sR, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      simp [sR]
    let jMid : D.J_sub := D.basisJ ([], c, extR)
    have h1 : (D.basisJ (extL, c, extR) -
        augHom K X (D.equivL (evalWord extL)) • jMid) ∈ D.bimodSubJ := by
      refine Submodule.subset_span ⟨D.embedTapeA sL, hsL, jMid, Or.inl ?_⟩
      change (D.basisJ (extL, c, extR)).1.1 -
          augHom K X (D.equivL (evalWord extL)) • (D.basisJ ([], c, extR)).1.1 =
        D.embedTapeA sL * (D.basisJ ([], c, extR)).1.1
      rw [D.basisJ_apply, D.basisJ_apply, coreBasisEl, coreBasisEl, evalWord_nil, map_one,
        map_one, one_mul, map_sub, map_smul, map_one, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
    have h2 : (jMid - augHom K X (D.equivR (evalWord extR)) • D.basisJ ([], c, [])) ∈
        D.bimodSubJ := by
      refine Submodule.subset_span ⟨D.embedTapeA sR, hsR, D.basisJ ([], c, []), Or.inr ?_⟩
      change (D.basisJ ([], c, extR)).1.1 -
          augHom K X (D.equivR (evalWord extR)) • (D.basisJ ([], c, [])).1.1 =
        (D.basisJ ([], c, [])).1.1 * D.embedTapeA sR
      dsimp only [sR]
      simp only [D.basisJ_apply, coreBasisEl, evalWord_nil, map_one, one_mul, mul_one,
        map_sub, map_smul, mul_sub, mul_smul_comm]
    have hcomb : D.basisJ (extL, c, extR) -
        (augHom K X (D.equivL (evalWord extL)) * augHom K X (D.equivR (evalWord extR))) •
          D.basisJ ([], c, []) =
        (D.basisJ (extL, c, extR) - augHom K X (D.equivL (evalWord extL)) • jMid) +
        augHom K X (D.equivL (evalWord extL)) •
          (jMid - augHom K X (D.equivR (evalWord extR)) • D.basisJ ([], c, [])) := by
      module
    rw [hcomb]
    exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)
  · dsimp only [bimodSubJ]
    rw [Submodule.span_le]
    rintro j ⟨s, hs, j₀, hmul⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases Submodule.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    rw [LinearMap.mem_ker] at hs₀
    change augHom K X s₀ = 0 at hs₀
    rcases hmul with hL | hR
    · rw [D.coreQuotMap_left_mul s₀ j₀ j hL, hs₀, zero_smul]
    · rw [D.coreQuotMap_right_mul s₀ j₀ j hR, hs₀, zero_smul]

noncomputable def bimodQuotMk {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :=
  @Submodule.mkQ K D.J_sub _ _ _ D.bimodSubJ

noncomputable def bimoduleQuotientEquiv {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (R := K) (M := D.J_sub) (R₂ := K) (M₂ := D.CoreIdx →₀ K)
      D.bimodSubJ D.coreQuotMap (le_of_eq D.ker_coreQuotMap_eq_bimodSubJ.symm))
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, D.ker_coreQuotMap_eq_bimodSubJ,
        eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hx,
     fun f => by
      refine ⟨D.bimodQuotMk (∑ c ∈ f.support, f c • D.basisJ ([], c, [])), ?_⟩
      dsimp only [bimodQuotMk]
      simp only [Submodule.liftQ_apply, Submodule.mkQ_apply]
      rw [map_sum]
      ext c
      simp only [map_smul, D.coreQuotMap_basisJ, evalWord_nil, map_one, mul_one,
        FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      by_cases hc : c ∈ f.support
      · rw [Finset.sum_eq_single c (fun _ _ hne => by simp [hne.symm]) (fun h => absurd hc h)]
        simp
      · rw [Finset.sum_eq_zero (fun c' hc' => by
          have hne : c' ≠ c := fun h => hc (h ▸ hc')
          simp [hne.symm])]
        exact (Finsupp.notMem_support_iff.mp hc).symm⟩

lemma bimoduleQuotientEquiv_mkQ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (j : D.J_sub) :
    D.bimoduleQuotientEquiv (D.bimodQuotMk j) = D.coreQuotMap j :=
  rfl

/-! #### Strictness (`U := M.map evalAdapted`, `U₀ := M.map evalAdapted₀`) for `d_tape > 0` -/

lemma wtDeg_wtB_basisN {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (u : List D.LIdx) (v : List D.RIdx) :
    wtDeg (wtB d_tape) (D.basisN (u, v)).1 = d_tape * (u.length + v.length) + 1 ∧
    wtPart (wtB d_tape) (d_tape * (u.length + v.length) + 1) (D.basisN (u, v)).1 =
      (D.basisN₀ (u, v)).1 := by
  have hz_deg : wtDeg (wtB d_tape) (markerZ K X) = 1 := by
    rw [markerZ]
    have hle : wtDeg (wtB d_tape) (FreeAlgebra.ι K (Sum.inr () : X ⊕ Unit)) ≤ 1 := by
      simpa [wtB, genWtB] using wtDeg_ι_le (wtB d_tape) (Sum.inr () : X ⊕ Unit)
    apply le_antisymm hle
    by_contra hlt
    have hc0 := coeff_eq_zero_of_wtDeg_lt (wt := wtB d_tape)
      (f := FreeAlgebra.ι K (Sum.inr () : X ⊕ Unit)) (w := [Sum.inr ()])
      (by simpa [wtB, genWtB] using Nat.lt_of_not_ge hlt)
    rw [coeff_ι, ite_eq_left rfl] at hc0
    exact one_ne_zero hc0
  have hz_part : wtPart (wtB d_tape) 1 (markerZ K X) = markerZ K X :=
    gradeProj_eq_self_of_forall fun w hw => by
      rw [markerZ, coeff_ι] at hw
      split_ifs at hw with h
      · subst h; simp [wtB, genWtB]
      · exact absurd rfl hw
  have hL_deg : wtDeg (wtB d_tape) (embedTape (D.equivL (evalWord u))) ≤ d_tape * u.length := by
    refine (wtDeg_wtB_embedTape_le d_tape _).trans (Nat.mul_le_mul_left d_tape ?_)
    dsimp only [equivL]
    rw [affineBasisEquiv_polyDeg, polyDeg_evalWord]
  have hR_deg : wtDeg (wtB d_tape) (embedTape (D.equivR (evalWord v))) ≤ d_tape * v.length := by
    refine (wtDeg_wtB_embedTape_le d_tape _).trans (Nat.mul_le_mul_left d_tape ?_)
    dsimp only [equivR]
    rw [affineBasisEquiv_polyDeg, polyDeg_evalWord]
  have hhom_u : homogPart u.length (evalWord (K := K) u) = evalWord u :=
    homogPart_eq_self_of_forall_len fun w hw => by
      rw [coeff_evalWord] at hw
      split_ifs at hw with h
      · exact h.symm ▸ rfl
      · exact absurd rfl hw
  have hhom_v : homogPart v.length (evalWord (K := K) v) = evalWord v :=
    homogPart_eq_self_of_forall_len fun w hw => by
      rw [coeff_evalWord] at hw
      split_ifs at hw with h
      · exact h.symm ▸ rfl
      · exact absurd rfl hw
  have hL_part : wtPart (wtB d_tape) (d_tape * u.length)
      (embedTape (D.equivL (evalWord u))) = embedTape (D.equivL₀ (evalWord u)) := by
    rw [wtPart_wtB_embedTape_mul hd]
    dsimp only [equivL, equivL₀]
    rw [affineBasisEquiv_homogPart_top _ _ (le_of_eq (polyDeg_evalWord u)), hhom_u]
  have hR_part : wtPart (wtB d_tape) (d_tape * v.length)
      (embedTape (D.equivR (evalWord v))) = embedTape (D.equivR₀ (evalWord v)) := by
    rw [wtPart_wtB_embedTape_mul hd]
    dsimp only [equivR, equivR₀]
    rw [affineBasisEquiv_homogPart_top _ _ (le_of_eq (polyDeg_evalWord v)), hhom_v]
  have hle_mul : wtDeg (wtB d_tape) (D.basisN (u, v)).1 ≤ d_tape * (u.length + v.length) + 1 := by
    rw [D.basisN_apply]
    refine (wtDeg_mul_le (wtB_append d_tape) _ _).trans ?_
    refine (Nat.add_le_add (wtDeg_mul_le (wtB_append d_tape) _ _) hR_deg).trans ?_
    rw [hz_deg, Nat.mul_add]
    omega
  have hpart_eq : wtPart (wtB d_tape) (d_tape * (u.length + v.length) + 1)
      (D.basisN (u, v)).1 = (D.basisN₀ (u, v)).1 := by
    rw [D.basisN_apply, D.basisN₀_apply]
    have h1 : wtPart (wtB d_tape) (d_tape * u.length + 1)
        (embedTape (D.equivL (evalWord u)) * markerZ K X) =
        embedTape (D.equivL₀ (evalWord u)) * markerZ K X := by
      rw [wtPart_mul_top (wtB_append d_tape) hL_deg (le_of_eq hz_deg), hL_part, hz_part]
    have h1_deg : wtDeg (wtB d_tape) (embedTape (D.equivL (evalWord u)) * markerZ K X) ≤
        d_tape * u.length + 1 := by
      refine (wtDeg_mul_le (wtB_append d_tape) _ _).trans ?_
      rw [hz_deg]
      exact Nat.add_le_add_right hL_deg 1
    have heq_d : d_tape * (u.length + v.length) + 1 = (d_tape * u.length + 1) + d_tape * v.length := by
      ring
    rw [heq_d, wtPart_mul_top (wtB_append d_tape) h1_deg hR_deg, h1, hR_part]
  refine ⟨le_antisymm hle_mul ?_, hpart_eq⟩
  by_contra hlt
  have h0 : wtPart (wtB d_tape) (d_tape * (u.length + v.length) + 1) (D.basisN (u, v)).1 = 0 :=
    wtPart_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
  rw [hpart_eq] at h0
  exact D.basisN₀.ne_zero (u, v) (Subtype.ext h0)

lemma wtDeg_wtB_basisN₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (u : List D.LIdx) (v : List D.RIdx) :
    wtDeg (wtB d_tape) (D.basisN₀ (u, v)).1 = d_tape * (u.length + v.length) + 1 ∧
    wtPart (wtB d_tape) (d_tape * (u.length + v.length) + 1) (D.basisN₀ (u, v)).1 =
      (D.basisN₀ (u, v)).1 := by
  have h := D.wtDeg_wtB_basisN hd u v
  have hhom : wtPart (wtB d_tape) (d_tape * (u.length + v.length) + 1) (D.basisN₀ (u, v)).1 =
      (D.basisN₀ (u, v)).1 := by
    dsimp only [wtPart] at h ⊢
    rw [← h.2, gradeProj_idem]
  have hle : wtDeg (wtB d_tape) (D.basisN₀ (u, v)).1 ≤ d_tape * (u.length + v.length) + 1 := by
    rw [← h.2, wtDeg_le_iff]
    intro w hw
    rw [coeff_gradeProj, ite_eq_right (Nat.ne_of_lt hw).symm]
  refine ⟨le_antisymm hle ?_, hhom⟩
  by_contra hlt
  have h0 : wtPart (wtB d_tape) (d_tape * (u.length + v.length) + 1) (D.basisN₀ (u, v)).1 = 0 :=
    wtPart_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
  rw [hhom] at h0
  exact D.basisN₀.ne_zero (u, v) (Subtype.ext h0)

lemma wtDeg_wtA_basisM_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ)
    (u : List D.LIdx) (ρ : D.RuleIdx) (v : List D.RIdx) :
    wtDeg (wtA d_tape) (D.basisM (u, ρ, v)).1 ≤ d_tape * (u.length + v.length + 1) + 1 := by
  rw [D.basisM_apply]
  have hL : wtDeg (wtA d_tape) (D.embedTapeA (D.equivL (evalWord u))) ≤ d_tape * u.length := by
    refine (D.wtDeg_wtA_embedTapeA_le d_tape _).trans (Nat.mul_le_mul_left d_tape ?_)
    dsimp only [equivL]
    rw [affineBasisEquiv_polyDeg, polyDeg_evalWord]
  have hR : wtDeg (wtA d_tape) (D.embedTapeA (D.equivR (evalWord v))) ≤ d_tape * v.length := by
    refine (D.wtDeg_wtA_embedTapeA_le d_tape _).trans (Nat.mul_le_mul_left d_tape ?_)
    dsimp only [equivR]
    rw [affineBasisEquiv_polyDeg, polyDeg_evalWord]
  have hρ : wtDeg (wtA d_tape) (FreeAlgebra.ι K (Sum.inr ρ : X ⊕ D.RuleIdx)) ≤ d_tape + 1 := by
    simpa [wtA, genWtA] using wtDeg_ι_le (wtA d_tape) (Sum.inr ρ : X ⊕ D.RuleIdx)
  refine (wtDeg_mul_le (wtA_append d_tape) _ _).trans ?_
  refine (Nat.add_le_add (wtDeg_mul_le (wtA_append d_tape) _ _) hR).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add hL hρ) le_rfl).trans ?_
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

lemma wtDeg_wtA_basisM₀_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ)
    (u : List D.LIdx) (ρ : D.RuleIdx) (v : List D.RIdx) :
    wtDeg (wtA d_tape) (D.basisM₀ (u, ρ, v)).1 ≤ d_tape * (u.length + v.length + 1) + 1 := by
  rw [D.basisM₀_apply]
  have hL : wtDeg (wtA d_tape) (D.embedTapeA (D.equivL₀ (evalWord u))) ≤ d_tape * u.length := by
    refine (D.wtDeg_wtA_embedTapeA_le d_tape _).trans (Nat.mul_le_mul_left d_tape ?_)
    dsimp only [equivL₀]
    rw [affineBasisEquiv_polyDeg, polyDeg_evalWord]
  have hR : wtDeg (wtA d_tape) (D.embedTapeA (D.equivR₀ (evalWord v))) ≤ d_tape * v.length := by
    refine (D.wtDeg_wtA_embedTapeA_le d_tape _).trans (Nat.mul_le_mul_left d_tape ?_)
    dsimp only [equivR₀]
    rw [affineBasisEquiv_polyDeg, polyDeg_evalWord]
  have hρ : wtDeg (wtA d_tape) (FreeAlgebra.ι K (Sum.inr ρ : X ⊕ D.RuleIdx)) ≤ d_tape + 1 := by
    simpa [wtA, genWtA] using wtDeg_ι_le (wtA d_tape) (Sum.inr ρ : X ⊕ D.RuleIdx)
  refine (wtDeg_mul_le (wtA_append d_tape) _ _).trans ?_
  refine (Nat.add_le_add (wtDeg_mul_le (wtA_append d_tape) _ _) hR).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add hL hρ) le_rfl).trans ?_
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

def compLen {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (c : List D.LIdx × List (Fin D.m) × List D.RIdx) : ℕ :=
  c.1.length + c.2.1.length + c.2.2.length

lemma compLen_compOfM {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (u : List D.LIdx) (ρ : D.RuleIdx) (v : List D.RIdx) :
    D.compLen (D.compOfM (u, ρ, v)) = u.length + v.length + 1 := by
  dsimp only [compLen, compOfM]
  rcases ρ with α | β | i
  · have hv := congrArg List.length (D.splitLeadMix_spec v).1
    simp only [List.length_append, List.length_map, List.length_singleton] at hv ⊢
    omega
  · have hu := congrArg List.length (D.splitTrailMix_spec u).1
    simp only [List.length_append, List.length_map, List.length_cons] at hu ⊢
    omega
  · have hu := congrArg List.length (D.splitTrailMix_spec u).1
    have hv := congrArg List.length (D.splitLeadMix_spec v).1
    simp only [List.length_append, List.length_map, List.length_singleton] at hu hv ⊢
    omega

lemma wtDeg_wtB_basisN_repr_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (y : N_sub K X) {p : List D.LIdx × List D.RIdx}
    (hp : p ∈ (D.basisN.repr y).support) :
    d_tape * (p.1.length + p.2.length) + 1 ≤ wtDeg (wtB d_tape) y.1 := by
  by_contra hlt
  have hlt' : wtDeg (wtB d_tape) y.1 < d_tape * (p.1.length + p.2.length) + 1 :=
    Nat.lt_of_not_ge hlt
  let L_max := (D.basisN.repr y).support.sup (fun q => q.1.length + q.2.length)
  have hp_le : p.1.length + p.2.length ≤ L_max :=
    Finset.le_sup (f := fun q : List D.LIdx × List D.RIdx => q.1.length + q.2.length) hp
  have hn_lt : wtDeg (wtB d_tape) y.1 < d_tape * L_max + 1 := by
    refine lt_of_lt_of_le hlt' (Nat.add_le_add_right (Nat.mul_le_mul_left d_tape hp_le) 1)
  have hy_part0 : wtPart (wtB d_tape) (d_tape * L_max + 1) y.1 = 0 :=
    wtPart_eq_zero_of_lt hn_lt
  have hy_de : y.1 = ∑ q ∈ (D.basisN.repr y).support, D.basisN.repr y q • (D.basisN q).1 := by
    have h := (D.basisN.linearCombination_repr y).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    have h' := congrArg Subtype.val h
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h'
  rw [hy_de, map_sum] at hy_part0
  have hsum0 : (∑ q ∈ (D.basisN.repr y).support,
      D.basisN.repr y q • (if q.1.length + q.2.length = L_max then (D.basisN₀ q).1 else 0)) = 0 := by
    trans (∑ q ∈ (D.basisN.repr y).support,
        wtPart (wtB d_tape) (d_tape * L_max + 1) (D.basisN.repr y q • (D.basisN q).1))
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [map_smul]
      congr 1
      have hq_le : q.1.length + q.2.length ≤ L_max :=
        Finset.le_sup (f := fun r : List D.LIdx × List D.RIdx => r.1.length + r.2.length) hq
      rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
      · rw [ite_eq_left hq_eq, ← hq_eq, (D.wtDeg_wtB_basisN hd q.1 q.2).2]
      · rw [ite_eq_right (Nat.ne_of_lt hq_lt)]
        apply (wtPart_eq_zero_of_lt ?_).symm
        rw [(D.wtDeg_wtB_basisN hd q.1 q.2).1]
        exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hq_lt hd) 1
    · exact hy_part0
  have hsub : (∑ q ∈ (D.basisN.repr y).support,
      (if q.1.length + q.2.length = L_max then D.basisN.repr y q else 0) • D.basisN₀ q) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    simp only [SetLike.val_smul]
    convert hsum0 using 2 with q _
    split_ifs <;> simp
  obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_sup (D.basisN.repr y).support
    ⟨p, hp⟩ (fun q : List D.LIdx × List D.RIdx => q.1.length + q.2.length)
  have hq₀_max : q₀.1.length + q₀.2.length = L_max := hq₀_eq.symm
  have hrep := congrArg (fun z => D.basisN₀.repr z q₀) hsub
  rw [map_sum, map_zero, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single q₀] at hrep
  · simp only [map_smul, D.basisN₀.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, mul_one, ite_eq_left hq₀_max] at hrep
    exact (Finsupp.mem_support_iff.mp hq₀) hrep
  · intro q' _ hne
    split_ifs <;> simp [hne]
  · intro hnot; exact absurd hq₀ hnot

lemma evalAdapted_strict {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    {y : FreeAlgebra K (X ⊕ Unit)}
    (hyU : y ∈ Submodule.map D.evalAdapted.toLinearMap (M_sub K X D.RuleIdx))
    {n : ℕ} (hyn : wtDeg (wtB d_tape) y ≤ n) :
    (∃ x ∈ M_sub K X D.RuleIdx, wtDeg (wtA d_tape) x ≤ n ∧ D.evalAdapted x = y) ∧
      wtPart (wtB d_tape) n y ∈ Submodule.map D.evalAdapted₀.toLinearMap (M_sub K X D.RuleIdx) := by
  rcases Submodule.mem_map.mp hyU with ⟨x0, hx0M, rfl⟩
  let yN : N_sub K X := D.evalAdaptedM ⟨x0, hx0M⟩
  have hcomp_split : ∀ (u : List D.LIdx) (ρ : D.RuleIdx) (v : List D.RIdx)
      (pN : List D.LIdx × List D.RIdx),
      D.basisN.repr (D.evalAdaptedM (D.basisM (u, ρ, v))) pN ≠ 0 →
      pN.1.length + pN.2.length = u.length + v.length + 1 := by
    intro u ρ v pN hpN
    have heq : D.evalAdaptedM (D.basisM (u, ρ, v)) = match ρ with
        | Sum.inl α => D.basisN (u ++ [D.pureL α], v)
        | Sum.inr (Sum.inl β) => D.basisN (u, D.pureR β :: v)
        | Sum.inr (Sum.inr i) => D.basisN (u ++ [D.mixL i], v) - D.basisN (u, D.mixR i :: v) := by
      apply Subtype.ext
      have h := D.evalAdapted_basisM u ρ v
      rcases ρ with α | β | i <;> exact h
    rw [heq] at hpN
    rcases ρ with α | β | i
    · dsimp only at hpN
      rw [D.basisN.repr_self, Finsupp.single_apply] at hpN
      split_ifs at hpN with h
      · subst h; simp [List.length_append]; omega
      · exact absurd rfl hpN
    · dsimp only at hpN
      rw [D.basisN.repr_self, Finsupp.single_apply] at hpN
      split_ifs at hpN with h
      · subst h; simp [List.length_cons]; omega
      · exact absurd rfl hpN
    · dsimp only at hpN
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply, D.basisN.repr_self, D.basisN.repr_self,
        Finsupp.single_apply, Finsupp.single_apply] at hpN
      by_cases h1 : pN = (u ++ [D.mixL i], v)
      · subst h1; simp [List.length_append]; omega
      · rw [ite_eq_right h1, zero_sub, neg_ne_zero] at hpN
        by_cases h2 : pN = (u, D.mixR i :: v)
        · subst h2; simp [List.length_cons]; omega
        · rw [ite_eq_right h2] at hpN; exact absurd rfl hpN
  let xM : M_sub K X D.RuleIdx := ⟨x0, hx0M⟩
  let xLow : M_sub K X D.RuleIdx :=
    ∑ p ∈ (D.basisM.repr xM).support,
      if d_tape * (p.1.length + p.2.2.length + 1) + 1 ≤ n then
        D.basisM.repr xM p • D.basisM p else 0
  let xHigh : M_sub K X D.RuleIdx :=
    ∑ p ∈ (D.basisM.repr xM).support,
      if n < d_tape * (p.1.length + p.2.2.length + 1) + 1 then
        D.basisM.repr xM p • D.basisM p else 0
  have hx_split : xM = xLow + xHigh := by
    have hde : xM = ∑ p ∈ (D.basisM.repr xM).support, D.basisM.repr xM p • D.basisM p := by
      have h := (D.basisM.linearCombination_repr xM).symm
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
    conv_lhs => rw [hde]
    dsimp only [xLow, xHigh]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : d_tape * (p.1.length + p.2.2.length + 1) + 1 ≤ n
    · rw [ite_eq_left hp, ite_eq_right (not_lt.mpr hp), add_zero]
    · rw [ite_eq_right hp, ite_eq_left (lt_of_not_ge hp), zero_add]
  have hxHigh_ker : D.evalAdaptedM xHigh = 0 := by
    apply D.basisN.repr.injective
    ext pN
    rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases hlen : d_tape * (pN.1.length + pN.2.length) + 1 ≤ n
    · dsimp only [xHigh]
      rw [map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs with hgt
      · rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hzero : D.basisN.repr (D.evalAdaptedM (D.basisM p)) pN = 0 := by
          by_contra hnz
          have heq := hcomp_split p.1 p.2.1 p.2.2 pN hnz
          rw [heq] at hlen
          omega
        rw [hzero, mul_zero]
      · simp
    · have hN0 : D.basisN.repr yN pN = 0 := by
        by_contra hnz
        have hle := D.wtDeg_wtB_basisN_repr_le hd yN (Finsupp.mem_support_iff.mpr hnz)
        exact hlen (hle.trans hyn)
      have hyN_eq : D.basisN.repr yN pN =
          D.basisN.repr (D.evalAdaptedM xLow) pN + D.basisN.repr (D.evalAdaptedM xHigh) pN := by
        have h : yN = D.evalAdaptedM xLow + D.evalAdaptedM xHigh := by
          dsimp only [yN]
          rw [← map_add, ← hx_split]
        rw [h, map_add, FunLike.coe_add, Pi.add_apply]
      have hxLow0 : D.basisN.repr (D.evalAdaptedM xLow) pN = 0 := by
        dsimp only [xLow]
        rw [map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hle
        · rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hzero : D.basisN.repr (D.evalAdaptedM (D.basisM p)) pN = 0 := by
            by_contra hnz
            have heq := hcomp_split p.1 p.2.1 p.2.2 pN hnz
            rw [← heq] at hle
            exact hlen hle
          rw [hzero, mul_zero]
        · simp
      rw [hN0, hxLow0, zero_add] at hyN_eq
      exact hyN_eq.symm
  have hxLow_eval : D.evalAdapted xLow.1 = D.evalAdapted x0 := by
    have h := congrArg (fun z : N_sub K X => z.1) (congrArg D.evalAdaptedM hx_split)
    rw [map_add] at h
    have h0 : (D.evalAdaptedM xHigh).1 = 0 := by rw [hxHigh_ker]; rfl
    change D.evalAdapted xM.1 = D.evalAdapted xLow.1 + (D.evalAdaptedM xHigh).1 at h
    rw [h0, add_zero] at h
    exact h.symm
  have hxLow_deg : wtDeg (wtA d_tape) xLow.1 ≤ n := by
    dsimp only [xLow]
    rw [AddSubmonoidClass.coe_finsetSum]
    refine wtDeg_sum_le (wtA d_tape) _ _ n fun p _ => ?_
    split_ifs with hle
    · rw [SetLike.val_smul]
      exact (wtDeg_smul_le _ _ _).trans ((D.wtDeg_wtA_basisM_le d_tape p.1 p.2.1 p.2.2).trans hle)
    · simp
  let xTop₀ : M_sub K X D.RuleIdx :=
    ∑ p ∈ (D.basisM.repr xLow).support,
      if d_tape * (p.1.length + p.2.2.length + 1) + 1 = n then
        D.basisM.repr xLow p • D.basisM₀ p else 0
  have hxTop₀_eval : D.evalAdapted₀ xTop₀.1 = wtPart (wtB d_tape) n (D.evalAdapted x0) := by
    have hxLow_rest : D.evalAdapted xLow.1 =
        ∑ p ∈ (D.basisM.repr xLow).support,
          D.basisM.repr xLow p • D.evalAdapted (D.basisM p).1 := by
      have h := (D.basisM.linearCombination_repr xLow).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
      conv_lhs => rw [h, AddSubmonoidClass.coe_finsetSum, map_sum]
      simp [SetLike.val_smul, map_smul]
    have hxLow_wt : ∀ p ∈ (D.basisM.repr xLow).support,
        d_tape * (p.1.length + p.2.2.length + 1) + 1 ≤ n := by
      intro p hp
      rw [Finsupp.mem_support_iff] at hp
      dsimp only [xLow] at hp
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply] at hp
      by_contra hgt
      apply hp
      refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with hq
      · rw [map_smul, D.basisM.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_apply]
        split_ifs with hqp
        · subst hqp; exact absurd hq hgt
        · simp
      · simp
    rw [← hxLow_eval, hxLow_rest, map_sum]
    dsimp only [xTop₀]
    rw [AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hle := hxLow_wt p hp
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [ite_eq_left heq, SetLike.val_smul, map_smul, map_smul]
      congr 1
      rw [D.evalAdapted₀_basisM₀, D.evalAdapted_basisM]
      rcases p with ⟨u, ρ, v⟩
      dsimp only at heq hle
      rcases ρ with α | β | i
      · dsimp only
        have hbn := (D.wtDeg_wtB_basisN hd (u ++ [D.pureL α]) v).2
        have hlen : u.length + v.length + 1 = (u ++ [D.pureL α]).length + v.length := by
          simp [List.length_append]; omega
        rw [← heq, hlen]
        exact hbn.symm
      · dsimp only
        have hbn := (D.wtDeg_wtB_basisN hd u (D.pureR β :: v)).2
        have hlen : u.length + v.length + 1 = u.length + (D.pureR β :: v).length := by
          simp [List.length_cons]; omega
        rw [← heq, hlen]
        exact hbn.symm
      · dsimp only
        have hbn1 := (D.wtDeg_wtB_basisN hd (u ++ [D.mixL i]) v).2
        have hbn2 := (D.wtDeg_wtB_basisN hd u (D.mixR i :: v)).2
        have hlen1 : u.length + v.length + 1 = (u ++ [D.mixL i]).length + v.length := by
          simp [List.length_append]; omega
        have hlen2 : u.length + v.length + 1 = u.length + (D.mixR i :: v).length := by
          simp [List.length_cons]; omega
        rw [map_sub, ← heq]
        conv_rhs => arg 1; rw [hlen1, hbn1]
        conv_rhs => arg 2; rw [hlen2, hbn2]
    · rw [ite_eq_right (Nat.ne_of_lt hlt), ZeroMemClass.coe_zero, map_zero, map_smul]
      have hdeg_lt : wtDeg (wtB d_tape) (D.evalAdapted (D.basisM p).1) < n := by
        rw [D.evalAdapted_basisM]
        rcases p with ⟨u, ρ, v⟩
        dsimp only at hlt
        rcases ρ with α | β | i
        · dsimp only
          have hlen : (u ++ [D.pureL α]).length + v.length = u.length + v.length + 1 := by
            simp [List.length_append]; omega
          rw [(D.wtDeg_wtB_basisN hd (u ++ [D.pureL α]) v).1, hlen]
          exact hlt
        · dsimp only
          have hlen : u.length + (D.pureR β :: v).length = u.length + v.length + 1 := by
            simp [List.length_cons]; omega
          rw [(D.wtDeg_wtB_basisN hd u (D.pureR β :: v)).1, hlen]
          exact hlt
        · dsimp only
          refine lt_of_le_of_lt (wtDeg_sub_le (wtB d_tape) _ _) (max_lt ?_ ?_)
          · have hlen : (u ++ [D.mixL i]).length + v.length = u.length + v.length + 1 := by
              simp [List.length_append]; omega
            rw [(D.wtDeg_wtB_basisN hd (u ++ [D.mixL i]) v).1, hlen]
            exact hlt
          · have hlen : u.length + (D.mixR i :: v).length = u.length + v.length + 1 := by
              simp [List.length_cons]; omega
            rw [(D.wtDeg_wtB_basisN hd u (D.mixR i :: v)).1, hlen]
            exact hlt
      rw [wtPart_eq_zero_of_lt hdeg_lt, smul_zero]
  refine ⟨⟨xLow.1, xLow.2, hxLow_deg, hxLow_eval⟩, ?_⟩
  change wtPart (wtB d_tape) n (D.evalAdapted x0) ∈ _
  rw [← hxTop₀_eval]
  exact Submodule.mem_map.mpr ⟨xTop₀.1, xTop₀.2, rfl⟩

lemma evalAdapted₀_lift_strict {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    {y₀ : FreeAlgebra K (X ⊕ Unit)}
    (hy₀U : y₀ ∈ Submodule.map D.evalAdapted₀.toLinearMap (M_sub K X D.RuleIdx))
    {n : ℕ} (hy₀_hom : wtPart (wtB d_tape) n y₀ = y₀) :
    ∃ y ∈ Submodule.map D.evalAdapted.toLinearMap (M_sub K X D.RuleIdx),
      wtDeg (wtB d_tape) y ≤ n ∧ wtPart (wtB d_tape) n y = y₀ := by
  rcases Submodule.mem_map.mp hy₀U with ⟨x0, hx0M, rfl⟩
  let xM : M_sub K X D.RuleIdx := ⟨x0, hx0M⟩
  let xLift : M_sub K X D.RuleIdx :=
    ∑ p ∈ (D.basisM₀.repr xM).support,
      if d_tape * (p.1.length + p.2.2.length + 1) + 1 = n then
        D.basisM₀.repr xM p • D.basisM p else 0
  refine ⟨D.evalAdapted xLift.1, Submodule.mem_map.mpr ⟨xLift.1, xLift.2, rfl⟩, ?_, ?_⟩
  · dsimp only [xLift]
    rw [AddSubmonoidClass.coe_finsetSum, map_sum]
    refine wtDeg_sum_le (wtB d_tape) _ _ n fun p _ => ?_
    split_ifs with heq
    · rw [SetLike.val_smul, map_smul]
      refine (wtDeg_smul_le _ _ _).trans ?_
      rw [D.evalAdapted_basisM]
      rcases p with ⟨u, ρ, v⟩
      dsimp only at heq
      rcases ρ with α | β | i
      · dsimp only
        have hlen : (u ++ [D.pureL α]).length + v.length = u.length + v.length + 1 := by
          simp [List.length_append]; omega
        rw [(D.wtDeg_wtB_basisN hd (u ++ [D.pureL α]) v).1, hlen, heq]
      · dsimp only
        have hlen : u.length + (D.pureR β :: v).length = u.length + v.length + 1 := by
          simp [List.length_cons]; omega
        rw [(D.wtDeg_wtB_basisN hd u (D.pureR β :: v)).1, hlen, heq]
      · dsimp only
        refine le_trans (wtDeg_sub_le (wtB d_tape) _ _) (max_le ?_ ?_)
        · have hlen : (u ++ [D.mixL i]).length + v.length = u.length + v.length + 1 := by
            simp [List.length_append]; omega
          rw [(D.wtDeg_wtB_basisN hd (u ++ [D.mixL i]) v).1, hlen, heq]
        · have hlen : u.length + (D.mixR i :: v).length = u.length + v.length + 1 := by
            simp [List.length_cons]; omega
          rw [(D.wtDeg_wtB_basisN hd u (D.mixR i :: v)).1, hlen, heq]
    · simp
  · have hx0_de : D.evalAdapted₀ x0 =
        ∑ p ∈ (D.basisM₀.repr xM).support,
          D.basisM₀.repr xM p • D.evalAdapted₀ (D.basisM₀ p).1 := by
      have h := (D.basisM₀.linearCombination_repr xM).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
      conv_lhs => change D.evalAdapted₀ xM.1; rw [h, AddSubmonoidClass.coe_finsetSum, map_sum]
      simp [SetLike.val_smul, map_smul]
    rw [AlgHom.toLinearMap_apply] at hy₀_hom ⊢
    rw [← hy₀_hom, hx0_de, map_sum]
    dsimp only [xLift]
    rw [AddSubmonoidClass.coe_finsetSum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases heq : d_tape * (p.1.length + p.2.2.length + 1) + 1 = n
    · rw [ite_eq_left heq]
      simp only [SetLike.val_smul, map_smul]
      congr 1
      rw [D.evalAdapted_basisM, D.evalAdapted₀_basisM₀]
      rcases p with ⟨u, ρ, v⟩
      dsimp only at heq
      rcases ρ with α | β | i
      · dsimp only
        have h1 := (D.wtDeg_wtB_basisN hd (u ++ [D.pureL α]) v).2
        have h2 := (D.wtDeg_wtB_basisN₀ hd (u ++ [D.pureL α]) v).2
        have hlen : u.length + v.length + 1 = (u ++ [D.pureL α]).length + v.length := by
          simp [List.length_append]; omega
        rw [← heq, hlen, h1, h2]
      · dsimp only
        have h1 := (D.wtDeg_wtB_basisN hd u (D.pureR β :: v)).2
        have h2 := (D.wtDeg_wtB_basisN₀ hd u (D.pureR β :: v)).2
        have hlen : u.length + v.length + 1 = u.length + (D.pureR β :: v).length := by
          simp [List.length_cons]; omega
        rw [← heq, hlen, h1, h2]
      · dsimp only
        have h1 := (D.wtDeg_wtB_basisN hd (u ++ [D.mixL i]) v).2
        have h2 := (D.wtDeg_wtB_basisN hd u (D.mixR i :: v)).2
        have h1₀ := (D.wtDeg_wtB_basisN₀ hd (u ++ [D.mixL i]) v).2
        have h2₀ := (D.wtDeg_wtB_basisN₀ hd u (D.mixR i :: v)).2
        have hlen1 : u.length + v.length + 1 = (u ++ [D.mixL i]).length + v.length := by
          simp [List.length_append]; omega
        have hlen2 : u.length + v.length + 1 = u.length + (D.mixR i :: v).length := by
          simp [List.length_cons]; omega
        rw [map_sub, map_sub, ← heq]
        conv_lhs => arg 1; rw [hlen1, h1]
        conv_lhs => arg 2; rw [hlen2, h2]
        conv_rhs => arg 1; rw [hlen1, h1₀]
        conv_rhs => arg 2; rw [hlen2, h2₀]
    · rw [ite_eq_right heq, ZeroMemClass.coe_zero, map_zero, map_zero, map_smul]
      have h0 : wtPart (wtB d_tape) n (D.evalAdapted₀ (D.basisM₀ p).1) = 0 := by
        rw [D.evalAdapted₀_basisM₀]
        rcases p with ⟨u, ρ, v⟩
        dsimp only at heq
        rcases ρ with α | β | i
        · dsimp only
          have h := (D.wtDeg_wtB_basisN₀ hd (u ++ [D.pureL α]) v).2
          have hlen : u.length + v.length + 1 = (u ++ [D.pureL α]).length + v.length := by
            simp [List.length_append]; omega
          dsimp only [wtPart] at h ⊢
          rw [← h, gradeProj_gradeProj_ne _ (by rw [← hlen]; exact Ne.symm heq)]
        · dsimp only
          have h := (D.wtDeg_wtB_basisN₀ hd u (D.pureR β :: v)).2
          have hlen : u.length + v.length + 1 = u.length + (D.pureR β :: v).length := by
            simp [List.length_cons]; omega
          dsimp only [wtPart] at h ⊢
          rw [← h, gradeProj_gradeProj_ne _ (by rw [← hlen]; exact Ne.symm heq)]
        · dsimp only
          rw [map_sub]
          have h1 := (D.wtDeg_wtB_basisN₀ hd (u ++ [D.mixL i]) v).2
          have h2 := (D.wtDeg_wtB_basisN₀ hd u (D.mixR i :: v)).2
          have hlen1 : u.length + v.length + 1 = (u ++ [D.mixL i]).length + v.length := by
            simp [List.length_append]; omega
          have hlen2 : u.length + v.length + 1 = u.length + (D.mixR i :: v).length := by
            simp [List.length_cons]; omega
          dsimp only [wtPart] at h1 h2 ⊢
          conv_lhs => arg 1; rw [← h1, gradeProj_gradeProj_ne _ (by rw [← hlen1]; exact Ne.symm heq)]
          conv_lhs => arg 2; rw [← h2, gradeProj_gradeProj_ne _ (by rw [← hlen2]; exact Ne.symm heq)]
          simp
      rw [h0, smul_zero]

lemma evalAdapted₀_lift_strict_M {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    {y₀ : FreeAlgebra K (X ⊕ Unit)}
    (hy₀U : y₀ ∈ Submodule.map D.evalAdapted₀.toLinearMap (M_sub K X D.RuleIdx))
    {n : ℕ} (hy₀_hom : wtPart (wtB d_tape) n y₀ = y₀) :
    ∃ x ∈ M_sub K X D.RuleIdx,
      wtDeg (wtA d_tape) x ≤ n ∧
      wtDeg (wtB d_tape) (D.evalAdapted x) ≤ n ∧
      wtPart (wtB d_tape) n (D.evalAdapted x) = y₀ := by
  obtain ⟨y, hyU, hdeg, hpart⟩ := D.evalAdapted₀_lift_strict hd hy₀U hy₀_hom
  obtain ⟨⟨x, hxM, hxdeg, rfl⟩, _⟩ := D.evalAdapted_strict hd hyU hdeg
  exact ⟨x, hxM, hxdeg, hdeg, hpart⟩

end OneMarkerDecomp

end BimodulePaths

end DecidingAbstractFreenessFull

