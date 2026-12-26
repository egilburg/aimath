module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.CubicStructure
public import SharpCubicCodeCompletion.BalancedCharts
public import SharpCubicCodeCompletion.UnarySolver

/-!
# Order Transport, Cap-2 Completeness, and Sharpness (`thm:order`) (`SharpCubicCodeCompletion`)

This module formalizes Section 5 (`sec:transport`) and Theorem `thm:order` of
`sharp_cubic_code_completion`:
1. Top-down mixed-radix step decompositions (`evalMixedRadix_append_left`,
   `evalMixedRadix_append_right`) and lifted-complement transport primitives
   (deleting higher digits and shrinking the first large digit crossing `H`).
2. `UnaryRightData` and `UnaryRightData.transport_to_le_2H`: exact representation and
   order reduction to `≤ 2 * heightBound a X` for all unary-factor cases `(0, 0)`, `(1, 0)`,
   `(0, 1)`, `(2, 0)`, `(0, 2)`, preserving cap 2 when `nonADeg P + nonADeg Q ≤ 1`.
3. `BalancedChart.transport_to_le_2H`: exact order reduction to `≤ 2 * heightBound a X`
   for balanced charts `(1, 1)`.
4. `thm_order` (`thm:order`), `thm_order_cap2`, `solveCap2_iff_hasCapCompletion`, and
   `sharp_cap2_multiword_order_2H`.
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization Polynomial

section MixedRadixTopStep

lemma evalMixedRadix_append_left (rest : List MixedRadixStep) (r : ℕ) (hr : 2 ≤ r) :
    let st := evalMixedRadix rest
    evalMixedRadix (rest ++ [MixedRadixStep.left r hr]) =
      (st.1 * r, (st.2.1 ×ˢ Finset.range r).image (fun p => p.1 + st.1 * p.2), st.2.2) := by
  induction rest with
  | nil =>
    simp only [List.nil_append, evalMixedRadix, stepMixedRadix, mul_one, one_mul]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩
      exact ⟨0, a, ⟨rfl, ha⟩, by ring⟩
    · rintro ⟨a, b, ⟨rfl, hb⟩, rfl⟩
      exact ⟨b, 0, ⟨hb, rfl⟩, by ring⟩
  | cons s rest ih =>
    rcases s with ⟨r₀, hr₀⟩ | ⟨r₀, hr₀⟩
    · simp only [List.cons_append, evalMixedRadix, ih, stepMixedRadix]
      refine Prod.ext (by ring) (Prod.ext ?_ rfl)
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨ha, c, d, ⟨hc, hd⟩, rfl⟩, rfl⟩
        exact ⟨a + r₀ * c, d, ⟨⟨a, c, ⟨ha, hc⟩, rfl⟩, hd⟩, by ring⟩
      · rintro ⟨y, d, ⟨⟨a, c, ⟨ha, hc⟩, rfl⟩, hd⟩, rfl⟩
        exact ⟨a, c + (evalMixedRadix rest).1 * d, ⟨ha, c, d, ⟨hc, hd⟩, rfl⟩, by ring⟩
    · simp only [List.cons_append, evalMixedRadix, ih, stepMixedRadix]
      refine Prod.ext (by ring) (Prod.ext ?_ rfl)
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro ⟨y, ⟨a, c, ⟨ha, hc⟩, rfl⟩, rfl⟩
        exact ⟨r₀ * a, c, ⟨⟨a, ha, rfl⟩, hc⟩, by ring⟩
      · rintro ⟨y, c, ⟨⟨a, ha, rfl⟩, hc⟩, rfl⟩
        exact ⟨a + (evalMixedRadix rest).1 * c, ⟨a, c, ⟨ha, hc⟩, rfl⟩, by ring⟩

lemma evalMixedRadix_append_right (rest : List MixedRadixStep) (r : ℕ) (hr : 2 ≤ r) :
    let st := evalMixedRadix rest
    evalMixedRadix (rest ++ [MixedRadixStep.right r hr]) =
      (st.1 * r, st.2.1, (st.2.2 ×ˢ Finset.range r).image (fun p => p.1 + st.1 * p.2)) := by
  induction rest with
  | nil =>
    simp only [List.nil_append, evalMixedRadix, stepMixedRadix, mul_one, one_mul]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩
      exact ⟨0, a, ⟨rfl, ha⟩, by ring⟩
    · rintro ⟨a, b, ⟨rfl, hb⟩, rfl⟩
      exact ⟨b, 0, ⟨hb, rfl⟩, by ring⟩
  | cons s rest ih =>
    rcases s with ⟨r₀, hr₀⟩ | ⟨r₀, hr₀⟩
    · simp only [List.cons_append, evalMixedRadix, ih, stepMixedRadix]
      refine Prod.ext (by ring) (Prod.ext rfl ?_)
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro ⟨y, ⟨a, c, ⟨ha, hc⟩, rfl⟩, rfl⟩
        exact ⟨r₀ * a, c, ⟨⟨a, ha, rfl⟩, hc⟩, by ring⟩
      · rintro ⟨y, c, ⟨⟨a, ha, rfl⟩, hc⟩, rfl⟩
        exact ⟨a + (evalMixedRadix rest).1 * c, ⟨a, c, ⟨ha, hc⟩, rfl⟩, by ring⟩
    · simp only [List.cons_append, evalMixedRadix, ih, stepMixedRadix]
      refine Prod.ext (by ring) (Prod.ext rfl ?_)
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨ha, c, d, ⟨hc, hd⟩, rfl⟩, rfl⟩
        exact ⟨a + r₀ * c, d, ⟨⟨a, c, ⟨ha, hc⟩, rfl⟩, hd⟩, by ring⟩
      · rintro ⟨y, d, ⟨⟨a, c, ⟨ha, hc⟩, rfl⟩, hd⟩, rfl⟩
        exact ⟨a, c + (evalMixedRadix rest).1 * d, ⟨ha, c, d, ⟨hc, hd⟩, rfl⟩, by ring⟩

theorem IsIntervalFact.of_topStepLeft {m r : ℕ} (hm : 1 ≤ m) (_hr : 1 ≤ r) {I J : Finset ℕ}
    (hIJ : IsIntervalFact m I J) :
    IsIntervalFact (m * r)
      ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) J := by
  rw [isIntervalFact_iff_directSum]
  constructor
  · intro t
    constructor
    · intro ht
      have hdiv_r : t / m < r := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using ht)
      obtain ⟨i, hi, j, hj, hij⟩ := hIJ.exists_add (Nat.mod_lt t hm)
      refine ⟨i + m * (t / m), Finset.mem_image.mpr ⟨(i, t / m),
        Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr hdiv_r⟩, rfl⟩, j, hj, ?_⟩
      have hmod := Nat.mod_add_div t m
      linarith
    · rintro ⟨x, hx, j, hj, rfl⟩
      rw [Finset.mem_image] at hx
      obtain ⟨⟨i, s⟩, his, rfl⟩ := hx
      rw [Finset.mem_product, Finset.mem_range] at his
      have hij := hIJ.sum_lt his.1 hj
      have : i + m * s + j = (i + j) + m * s := by ring
      rw [this]
      nlinarith
  · intro x₁ hx₁ j₁ hj₁ x₂ hx₂ j₂ hj₂ heq
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨⟨i₁, s₁⟩, his₁, rfl⟩ := hx₁
    obtain ⟨⟨i₂, s₂⟩, his₂, rfl⟩ := hx₂
    rw [Finset.mem_product, Finset.mem_range] at his₁ his₂
    have hij₁ := hIJ.sum_lt his₁.1 hj₁
    have hij₂ := hIJ.sum_lt his₂.1 hj₂
    have hsum1 : i₁ + m * s₁ + j₁ = (i₁ + j₁) + m * s₁ := by ring
    have hsum2 : i₂ + m * s₂ + j₂ = (i₂ + j₂) + m * s₂ := by ring
    have heq' : (i₁ + j₁) + m * s₁ = (i₂ + j₂) + m * s₂ := by linarith
    have hm1 : ((i₁ + j₁) + m * s₁) % m = i₁ + j₁ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hij₁]
    have hm2 : ((i₂ + j₂) + m * s₂) % m = i₂ + j₂ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hij₂]
    have hsum_ij : i₁ + j₁ = i₂ + j₂ := hm1.symm.trans ((congrArg (· % m) heq').trans hm2)
    obtain ⟨rfl, rfl⟩ := hIJ.unique_sum his₁.1 hj₁ his₂.1 hj₂ hsum_ij
    have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left hm (by omega)
    subst hs
    exact ⟨rfl, rfl⟩

theorem IsIntervalFact.of_topStepRight {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) {I J : Finset ℕ}
    (hIJ : IsIntervalFact m I J) :
    IsIntervalFact (m * r)
      I ((J ×ˢ Finset.range r).image fun p => p.1 + m * p.2) :=
  (hIJ.comm.of_topStepLeft hm hr).comm

lemma mem_topStep_iff {m r : ℕ} (hm : 1 ≤ m) {I : Finset ℕ}
    (hI_lt : ∀ i ∈ I, i < m) (x : ℕ) :
    x ∈ ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) ↔
      x % m ∈ I ∧ x / m < r := by
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, s, ⟨hi, hs⟩, rfl⟩
    have hilt := hI_lt i hi
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hilt,
      Nat.add_mul_div_left i s hm, Nat.div_eq_of_lt hilt, zero_add]
    exact ⟨hi, hs⟩
  · rintro ⟨hmod, hdiv⟩
    exact ⟨x % m, x / m, ⟨hmod, hdiv⟩, Nat.mod_add_div x m⟩

lemma mem_topStep_lt_iff {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) {I : Finset ℕ}
    (hI_lt : ∀ i ∈ I, i < m) {x : ℕ} (hx : x < m) :
    x ∈ ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) ↔ x ∈ I := by
  rw [mem_topStep_iff hm hI_lt, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
  exact and_iff_left hr

lemma mem_topStep_shrink_iff {m r k' : ℕ} (hm : 1 ≤ m) (hk'r : k' ≤ r) {I : Finset ℕ}
    (hI_lt : ∀ i ∈ I, i < m) {x : ℕ} (hx : x < m * k') :
    x ∈ ((I ×ˢ Finset.range k').image fun p => p.1 + m * p.2) ↔
      x ∈ ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) := by
  have hx_div : x / m < k' := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hx)
  rw [mem_topStep_iff hm hI_lt, mem_topStep_iff hm hI_lt]
  exact ⟨fun h => ⟨h.1, lt_of_lt_of_le h.2 hk'r⟩, fun h => ⟨h.1, hx_div⟩⟩

end MixedRadixTopStep

section LiftedComplementTransport

private lemma coeff_finset_sum_X_pow_to (S : Finset ℕ) (t : ℕ) :
    (S.sum fun i => (X : ℤ[X]) ^ i).coeff t = if t ∈ S then 1 else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_X_pow, eq_comm (a := t)]
  rw [Finset.sum_ite_eq']

theorem IsLiftedComplement.of_topStep_fixed {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    {I J Y : Finset ℕ} (hIJ : IsIntervalFact m I J)
    (hY : IsLiftedComplement (m * r)
      ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) Y) :
    IsLiftedComplement m I Y := by
  have hI_lt : ∀ i ∈ I, i < m := fun i hi => hIJ.lt_of_mem_left hm hi
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + m * p.2) (I ×ˢ Finset.range r : Finset (ℕ × ℕ)) := by
    rintro ⟨i₁, s₁⟩ h1 ⟨i₂, s₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
    have hm1 : (i₁ + m * s₁) % m = i₁ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hI_lt i₁ h1.1)]
    have hm2 : (i₂ + m * s₂) % m = i₂ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hI_lt i₂ h2.1)]
    have hi : i₁ = i₂ := hm1.symm.trans ((congrArg (· % m) heq).trans hm2)
    subst hi
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel heq))
  have hcard_big : ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2).card = I.card * r := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  have hcard : I.card * Y.card = m := by
    have hc := hY.1
    rw [hcard_big] at hc
    have hmul : r * (I.card * Y.card) = r * m := by linarith
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨hcard, fun y₁ hy₁ i₁ hi₁ y₂ hy₂ i₂ hi₂ heqm => ?_⟩
  set q₁ := (y₁ + i₁) / m
  set q₂ := (y₂ + i₂) / m
  set s₁ := (r - q₁ % r) % r
  set s₂ := (r - q₂ % r) % r
  have hs₁ : s₁ < r := Nat.mod_lt _ hr
  have hs₂ : s₂ < r := Nat.mod_lt _ hr
  have hp₁ : i₁ + m * s₁ ∈ (I ×ˢ Finset.range r).image fun p => p.1 + m * p.2 :=
    Finset.mem_image.mpr ⟨(i₁, s₁), Finset.mem_product.mpr ⟨hi₁, Finset.mem_range.mpr hs₁⟩, rfl⟩
  have hp₂ : i₂ + m * s₂ ∈ (I ×ˢ Finset.range r).image fun p => p.1 + m * p.2 :=
    Finset.mem_image.mpr ⟨(i₂, s₂), Finset.mem_product.mpr ⟨hi₂, Finset.mem_range.mpr hs₂⟩, rfl⟩
  have hmod_step : ∀ y i s,
      (y + (i + m * s)) % (m * r) = (y + i) % m + m * (((y + i) / m + s) % r) := by
    intro y i s
    have hdiv := Nat.div_add_mod (y + i) m
    have hrem : (y + i) % m < m := Nat.mod_lt _ hm
    have heq1 : y + (i + m * s) = (y + i) % m + m * ((y + i) / m + s) := by linarith
    have hd2 := Nat.div_add_mod ((y + i) / m + s) r
    have hrem2 : ((y + i) / m + s) % r < r := Nat.mod_lt _ hr
    have heq2 : (y + i) % m + m * ((y + i) / m + s) =
        ((y + i) % m + m * (((y + i) / m + s) % r)) + (m * r) * (((y + i) / m + s) / r) := by
      calc (y + i) % m + m * ((y + i) / m + s)
          = (y + i) % m + m * (r * (((y + i) / m + s) / r) + ((y + i) / m + s) % r) := by rw [hd2]
        _ = ((y + i) % m + m * (((y + i) / m + s) % r)) + (m * r) * (((y + i) / m + s) / r) := by ring
    have hlt : (y + i) % m + m * (((y + i) / m + s) % r) < m * r := by nlinarith
    rw [heq1, heq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hs_zero : ∀ q, (q + (r - q % r) % r) % r = 0 := by
    intro q
    have hq_lt : q % r < r := Nat.mod_lt q hr
    calc (q + (r - q % r) % r) % r = (q % r + ((r - q % r) % r) % r) % r := Nat.add_mod _ _ r
      _ = (q % r + (r - q % r) % r) % r := by rw [Nat.mod_mod]
      _ = (q % r % r + (r - q % r) % r) % r := by rw [Nat.mod_mod]
      _ = (q % r + (r - q % r)) % r := (Nat.add_mod (q % r) (r - q % r) r).symm
      _ = r % r := by rw [show q % r + (r - q % r) = r by omega]
      _ = 0 := Nat.mod_self r
  have heq_mr : (y₁ + (i₁ + m * s₁)) % (m * r) = (y₂ + (i₂ + m * s₂)) % (m * r) := by
    rw [hmod_step, hmod_step, heqm, hs_zero q₁, hs_zero q₂]
  obtain ⟨hy, hp⟩ := hY.2 y₁ hy₁ _ hp₁ y₂ hy₂ _ hp₂ heq_mr
  refine ⟨hy, ?_⟩
  have hm1 : (i₁ + m * s₁) % m = i₁ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hI_lt i₁ hi₁)]
  have hm2 : (i₂ + m * s₂) % m = i₂ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hI_lt i₂ hi₂)]
  exact hm1.symm.trans ((congrArg (· % m) hp).trans hm2)

theorem IsLiftedComplement.to_topStep_fixed {m k' : ℕ} (hm : 1 ≤ m) (hk' : 1 ≤ k')
    {I J Y : Finset ℕ} (hIJ : IsIntervalFact m I J) (hY : IsLiftedComplement m I Y) :
    IsLiftedComplement (m * k')
      ((I ×ˢ Finset.range k').image fun p => p.1 + m * p.2) Y := by
  have hI_lt : ∀ i ∈ I, i < m := fun i hi => hIJ.lt_of_mem_left hm hi
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + m * p.2) (I ×ˢ Finset.range k' : Finset (ℕ × ℕ)) := by
    rintro ⟨i₁, s₁⟩ h1 ⟨i₂, s₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
    have hm1 : (i₁ + m * s₁) % m = i₁ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hI_lt i₁ h1.1)]
    have hm2 : (i₂ + m * s₂) % m = i₂ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hI_lt i₂ h2.1)]
    have hi : i₁ = i₂ := hm1.symm.trans ((congrArg (· % m) heq).trans hm2)
    subst hi
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel heq))
  have hcard_big : ((I ×ˢ Finset.range k').image fun p => p.1 + m * p.2).card = I.card * k' := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  refine ⟨by rw [hcard_big, mul_comm I.card k', mul_assoc, hY.1, mul_comm], ?_⟩
  intro y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ heq_mk
  rw [Finset.mem_image] at hp₁ hp₂
  obtain ⟨⟨i₁, s₁⟩, his₁, rfl⟩ := hp₁
  obtain ⟨⟨i₂, s₂⟩, his₂, rfl⟩ := hp₂
  rw [Finset.mem_product, Finset.mem_range] at his₁ his₂
  have heq_m : (y₁ + i₁) % m = (y₂ + i₂) % m := by
    have h1 := congrArg (· % m) heq_mk
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m k'), Nat.mod_mod_of_dvd _ (dvd_mul_right m k'),
      show y₁ + (i₁ + m * s₁) = (y₁ + i₁) + m * s₁ by ring,
      show y₂ + (i₂ + m * s₂) = (y₂ + i₂) + m * s₂ by ring,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
    exact h1
  obtain ⟨rfl, rfl⟩ := hY.2 y₁ hy₁ i₁ his₁.1 y₂ hy₂ i₂ his₂.1 heq_m
  have hs_mod : (m * s₁) % (m * k') = (m * s₂) % (m * k') := by
    have hc := congrArg (fun x => (x + (m * k' - (y₁ + i₁) % (m * k'))) % (m * k')) heq_mk
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at hc
    have hlt_mk : (y₁ + i₁) % (m * k') < m * k' := Nat.mod_lt _ (by nlinarith)
    have hdiv := Nat.div_add_mod (y₁ + i₁) (m * k')
    have hrew : ∀ s, y₁ + (i₁ + m * s) + (m * k' - (y₁ + i₁) % (m * k')) =
        m * s + (m * k') * ((y₁ + i₁) / (m * k') + 1) := by
      intro s
      have : (m * k') * ((y₁ + i₁) / (m * k') + 1) = (m * k') * ((y₁ + i₁) / (m * k')) + m * k' := by ring
      omega
    rw [hrew s₁, hrew s₂, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hc
    exact hc
  have hlt1 : m * s₁ < m * k' := Nat.mul_lt_mul_of_pos_left his₁.2 hm
  have hlt2 : m * s₂ < m * k' := Nat.mul_lt_mul_of_pos_left his₂.2 hm
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hs_mod
  have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left hm hs_mod
  subst hs
  exact ⟨rfl, rfl⟩

private def resSumM (m u B : ℕ) (F : ℤ[X]) : ℤ :=
  ∑ t ∈ Finset.range B, F.coeff (u + t * m)

private lemma resSumM_add (m u B : ℕ) (F G : ℤ[X]) :
    resSumM m u B (F + G) = resSumM m u B F + resSumM m u B G := by
  simp [resSumM, Finset.sum_add_distrib]

private lemma resSumM_X_pow {m u B k : ℕ} (hm : 1 ≤ m) (hu : u < m) (hB : k < B * m) :
    resSumM m u B ((X : ℤ[X]) ^ k) = if k % m = u then 1 else 0 := by
  rw [resSumM]
  simp_rw [coeff_X_pow]
  by_cases hkm : k % m = u
  · rw [ite_eq_left hkm]
    have hdiv_lt : k / m < B := by
      have := Nat.div_add_mod k m
      nlinarith
    rw [Finset.sum_eq_single (k / m)]
    · rw [ite_eq_left]; have := Nat.div_add_mod k m; linarith
    · intro t _ hne
      rw [ite_eq_right]
      intro heq
      have ht_eq := congrArg (· / m) heq
      rw [Nat.add_mul_div_right u t hm, Nat.div_eq_of_lt hu, zero_add] at ht_eq
      exact hne ht_eq
    · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
  · rw [ite_eq_right hkm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro heq
    have hmod_eq := congrArg (· % m) heq
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu] at hmod_eq
    exact hkm hmod_eq.symm

private lemma resSumM_X_pow_mul_X_pow_sub_one {m r u B k : ℕ} (hm : 1 ≤ m) (hu : u < m)
    (hB : k + m * r < B * m) :
    resSumM m u B ((X : ℤ[X]) ^ k * (X ^ (m * r) - 1)) = 0 := by
  rw [mul_sub, mul_one, ← pow_add]
  have hsub : ∀ F G : ℤ[X], resSumM m u B (F - G) = resSumM m u B F - resSumM m u B G := by
    intro F G; simp [resSumM, Finset.sum_sub_distrib]
  rw [hsub, resSumM_X_pow hm hu hB, resSumM_X_pow hm hu (by omega),
    Nat.add_mul_mod_self_left, sub_self]

private lemma resSumM_range_mul {m r u B : ℕ} (hm : 1 ≤ m) (_hr : 1 ≤ r) (hu : u < m)
    (hB : m * r < B * m) :
    resSumM m u B ((Finset.range (m * r)).sum fun t => (X : ℤ[X]) ^ t) = r := by
  rw [resSumM]
  simp_rw [coeff_finset_sum_X_pow_to, Finset.mem_range]
  have hr_eq : (∑ t ∈ Finset.range B, if u + t * m < m * r then (1 : ℤ) else 0) =
      ∑ t ∈ Finset.range r, (1 : ℤ) := by
    have hsub : Finset.range r ⊆ Finset.range B := by
      intro t ht
      rw [Finset.mem_range] at ht ⊢
      nlinarith
    rw [← Finset.sum_subset hsub (fun t _ hnot => by
      rw [Finset.mem_range] at hnot
      have hge : r ≤ t := by omega
      have hge_m : m * r ≤ u + t * m := by nlinarith
      rw [ite_eq_right (by omega)])]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hlt : u + t * m < m * r := by nlinarith
    rw [ite_eq_left hlt]
  rw [hr_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Projection of a lifted complement `Y` of `I` modulo `m * r` onto `m`:
    `r` divides the fiber cardinality of `Y` in every residue class mod `m`,
    `Y.image (· % m)` is a complement of `I` mod `m`, and `minPerMod m Y` (taking the
    least element of `Y` in each residue class mod `m`) is a lifted complement of `I` mod `m`. -/
def minPerMod (m : ℕ) (Y : Finset ℕ) : Finset ℕ :=
  (Y.image (· % m)).attach.image fun u =>
    (Y.filter (· % m = u.1)).min' (by
      obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp u.2
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyu⟩⟩)

lemma mem_minPerMod_iff {m : ℕ} {Y : Finset ℕ} (x : ℕ) :
    x ∈ minPerMod m Y ↔
      x ∈ Y ∧ ∀ y ∈ Y, y % m = x % m → x ≤ y := by
  classical
  simp only [minPerMod, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hne : (Y.filter (· % m = u)).Nonempty := by
      obtain ⟨y, hy, hyu⟩ := hu
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyu⟩⟩
    have hmem := Finset.min'_mem (Y.filter (· % m = u)) hne
    rw [Finset.mem_filter] at hmem
    refine ⟨hmem.1, fun y hy hym => ?_⟩
    exact Finset.min'_le (Y.filter (· % m = u)) y (Finset.mem_filter.mpr ⟨hy, hym.trans hmem.2⟩)
  · rintro ⟨hxY, hmin⟩
    have hne : (Y.filter (· % m = x % m)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨hxY, rfl⟩⟩
    refine ⟨x % m, ⟨x, hxY, rfl⟩, le_antisymm ?_ ?_⟩
    · exact Finset.min'_le (Y.filter (· % m = x % m)) x (Finset.mem_filter.mpr ⟨hxY, rfl⟩)
    · apply Finset.le_min'
      intro y hy
      rw [Finset.mem_filter] at hy
      exact hmin y hy.1 hy.2

lemma minPerMod_subset {m : ℕ} {Y : Finset ℕ} : minPerMod m Y ⊆ Y := fun x hx =>
  ((mem_minPerMod_iff x).mp hx).1

lemma mem_minPerMod_of_lt {m : ℕ} {Y : Finset ℕ} {x : ℕ} (hx : x ∈ Y) (hxm : x < m) :
    x ∈ minPerMod m Y := by
  rw [mem_minPerMod_iff]
  refine ⟨hx, fun y _ hym => ?_⟩
  have h1 : y % m = x := hym.trans (Nat.mod_eq_of_lt hxm)
  have h2 := Nat.mod_le y m
  omega

lemma minPerMod_lt_iff {m : ℕ} {Y : Finset ℕ} {x : ℕ} (hxm : x < m) :
    x ∈ minPerMod m Y ↔ x ∈ Y :=
  ⟨fun h => minPerMod_subset h, fun h => mem_minPerMod_of_lt h hxm⟩

theorem IsLiftedComplement.fiber_dvd_of_base {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    {I J Y : Finset ℕ} (hIJ : IsIntervalFact m I J) (hY : IsLiftedComplement (m * r) I Y) :
    (∀ u < m, r ∣ (Y.filter (· % m = u)).card) ∧
    IsLiftedComplement m I (Y.image (· % m)) ∧
    IsLiftedComplement m I (minPerMod m Y) := by
  have hmr : 1 ≤ m * r := by nlinarith
  let J_big : Finset ℕ := (J ×ˢ Finset.range r).image fun p => p.1 + m * p.2
  have hIJ_big : IsIntervalFact (m * r) I J_big := hIJ.of_topStepRight hm hr
  obtain ⟨P₁, hP1⟩ := (liftedComplement_iff_rowPoly hmr hIJ_big).mp hY
  have hJ_lt : ∀ j ∈ J, j < m := fun j hj => hIJ.lt_of_mem_right hm hj
  have hJ_big_poly : (J_big.sum fun q => (X : ℤ[X]) ^ q) =
      (J.sum fun j => (X : ℤ[X]) ^ j) * ∑ s ∈ Finset.range r, (X : ℤ[X]) ^ (m * s) := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + m * p.2) (J ×ˢ Finset.range r : Finset (ℕ × ℕ)) := by
      rintro ⟨j₁, s₁⟩ h1 ⟨j₂, s₂⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      have hm1 : (j₁ + m * s₁) % m = j₁ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hJ_lt j₁ h1.1)]
      have hm2 : (j₂ + m * s₂) % m = j₂ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hJ_lt j₂ h2.1)]
      have hj : j₁ = j₂ := hm1.symm.trans ((congrArg (· % m) heq).trans hm2)
      subst hj
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel heq))
    rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [pow_add]
  let W : ℤ[X] := (1 + (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
    (J.sum fun j => (X : ℤ[X]) ^ j)
  have hYW : (Y.sum fun y => (X : ℤ[X]) ^ y) =
      W * ∑ s ∈ Finset.range r, (X : ℤ[X]) ^ (m * s) := by
    rw [← hP1, hJ_big_poly]
    dsimp [W]; ring
  have hdvd : ∀ u < m, r ∣ (Y.filter (· % m = u)).card := by
    intro u hu
    set B : ℕ := Y.sup id + W.natDegree + m * r + 3
    have hL : resSumM m u B (Y.sum fun y => (X : ℤ[X]) ^ y) =
        ((Y.filter (· % m = u)).card : ℤ) := by
      rw [resSumM]
      simp_rw [coeff_finset_sum_X_pow_to]
      have hrew : ∀ t : ℕ, (if u + t * m ∈ Y then (1 : ℤ) else 0) =
          ∑ y ∈ Y, if u + t * m = y then 1 else 0 := by
        intro t
        by_cases ht : u + t * m ∈ Y
        · rw [ite_eq_left ht, Finset.sum_eq_single (u + t * m)]
          · simp
          · intro y _ hne; simp [hne.symm]
          · intro hnot; exact absurd ht hnot
        · rw [ite_eq_right ht]
          refine (Finset.sum_eq_zero fun y hy => ?_).symm
          exact ite_eq_right (fun heq : u + t * m = y => ht (heq ▸ hy))
      simp_rw [hrew]
      have hterm : ∀ y ∈ Y,
          (∑ t ∈ Finset.range B, if u + t * m = y then (1 : ℤ) else 0) =
            if y % m = u then 1 else 0 := by
        intro y hy
        have hy_le : y ≤ Y.sup id := Finset.le_sup (f := id) hy
        have hyB : y < B * m := by
          have : B ≤ B * m := Nat.le_mul_of_pos_right B hm
          dsimp [B] at *; omega
        by_cases hym : y % m = u
        · rw [ite_eq_left hym]
          have hdiv_lt : y / m < B := by have := Nat.div_add_mod y m; nlinarith
          rw [Finset.sum_eq_single (y / m)]
          · rw [ite_eq_left]; have := Nat.div_add_mod y m; linarith
          · intro t _ hne
            rw [ite_eq_right]
            intro heq
            have ht := congrArg (· / m) heq
            rw [Nat.add_mul_div_right u t hm, Nat.div_eq_of_lt hu, zero_add] at ht
            exact hne ht
          · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
        · rw [ite_eq_right hym]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [ite_eq_right]
          intro heq
          have hmod := congrArg (· % m) heq
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu] at hmod
          exact hym hmod.symm
      calc ∑ t ∈ Finset.range B, ∑ y ∈ Y, (if u + t * m = y then (1 : ℤ) else 0)
          = ∑ y ∈ Y, ∑ t ∈ Finset.range B, (if u + t * m = y then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ y ∈ Y, (if y % m = u then (1 : ℤ) else 0) := Finset.sum_congr rfl hterm
        _ = ∑ y ∈ Y.filter (· % m = u), (1 : ℤ) := by
            rw [Finset.sum_filter]
        _ = ((Y.filter (· % m = u)).card : ℤ) := by simp
    have hR : resSumM m u B (W * ∑ s ∈ Finset.range r, (X : ℤ[X]) ^ (m * s)) =
        (r : ℤ) * ∑ k ∈ Finset.range (W.natDegree + 1),
          (if k % m = u then W.coeff k else 0) := by
      have hW_mul : W * ∑ s ∈ Finset.range r, (X : ℤ[X]) ^ (m * s) =
          ∑ k ∈ Finset.range (W.natDegree + 1),
            ∑ s ∈ Finset.range r, C (W.coeff k) * (X : ℤ[X]) ^ (k + m * s) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow W]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_assoc, pow_add]
      rw [hW_mul, resSumM]
      simp_rw [finsetSum_coeff]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Finset.sum_comm]
      have hs_eq : ∀ s ∈ Finset.range r,
          (∑ t ∈ Finset.range B, (C (W.coeff k) * (X : ℤ[X]) ^ (k + m * s)).coeff (u + t * m)) =
            if k % m = u then W.coeff k else 0 := by
        intro s hs
        rw [Finset.mem_range] at hs
        have hkm : k + m * s < B * m := by
          have h1 : k ≤ W.natDegree := by omega
          have h2 : B ≤ B * m := Nat.le_mul_of_pos_right B hm
          have h3 : m * s < m * r := Nat.mul_lt_mul_of_pos_left hs hm
          dsimp [B] at *
          omega
        have hrs := resSumM_X_pow hm hu hkm
        rw [resSumM, Nat.add_mul_mod_self_left] at hrs
        simp_rw [coeff_C_mul, ← Finset.mul_sum]
        rw [hrs]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hs_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hLR : ((Y.filter (· % m = u)).card : ℤ) =
        (r : ℤ) * ∑ k ∈ Finset.range (W.natDegree + 1),
          (if k % m = u then W.coeff k else 0) := by
      rw [← hL, ← hR, hYW]
    exact Int.natCast_dvd_natCast.mp ⟨_, hLR⟩
  -- Now prove `IsLiftedComplement m I (Y.image (· % m))`
  let R : Finset ℕ := Y.image (· % m)
  have hIY_poly : (I.sum fun i => (X : ℤ[X]) ^ i) * (Y.sum fun y => (X : ℤ[X]) ^ y) =
      (Finset.range (m * r)).sum (fun t => (X : ℤ[X]) ^ t) +
        (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X ^ (m * r) - 1) := by
    have h1 := congrArg ((I.sum fun i => (X : ℤ[X]) ^ i) * ·) hP1
    have hIJb : (I.sum fun i => (X : ℤ[X]) ^ i) * (J_big.sum fun q => (X : ℤ[X]) ^ q) =
        (Finset.range (m * r)).sum fun t => (X : ℤ[X]) ^ t := hIJ_big
    have hNp : ((Finset.range (m * r)).sum fun t => (X : ℤ[X]) ^ t) * (X - 1) =
        X ^ (m * r) - 1 := geom_sum_mul (X : ℤ[X]) (m * r)
    calc (I.sum fun i => (X : ℤ[X]) ^ i) * (Y.sum fun y => (X : ℤ[X]) ^ y)
        = (I.sum fun i => (X : ℤ[X]) ^ i) *
            ((1 + (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
              (J_big.sum fun q => (X : ℤ[X]) ^ q)) := h1.symm
      _ = (I.sum fun i => (X : ℤ[X]) ^ i) * (J_big.sum fun q => (X : ℤ[X]) ^ q) +
            (P₁.sum fun k => (X : ℤ[X]) ^ k) *
              (((I.sum fun i => (X : ℤ[X]) ^ i) * (J_big.sum fun q => (X : ℤ[X]) ^ q)) *
                (X - 1)) := by ring
      _ = (Finset.range (m * r)).sum (fun t => (X : ℤ[X]) ^ t) +
            (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X ^ (m * r) - 1) := by rw [hIJb, hNp]
  have hsum_fiber : ∀ v < m,
      ∑ i ∈ I, (Y.filter (fun y => (y + i) % m = v)).card = r := by
    intro v hv
    set B : ℕ := I.sup id + Y.sup id + P₁.sup id + m * r + 3
    have hB : m * r < B * m := by
      have : B ≤ B * m := Nat.le_mul_of_pos_right B hm
      calc m * r < B := by dsimp [B]; omega
        _ ≤ B * m := this
    have hL : resSumM m v B ((I.sum fun i => (X : ℤ[X]) ^ i) * (Y.sum fun y => (X : ℤ[X]) ^ y)) =
        ((∑ i ∈ I, (Y.filter (fun y => (y + i) % m = v)).card : ℕ) : ℤ) := by
      rw [resSumM, Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← pow_add, finsetSum_coeff, coeff_X_pow]
      have hterm : ∀ i ∈ I, ∀ y ∈ Y,
          (∑ t ∈ Finset.range B, if v + t * m = i + y then (1 : ℤ) else 0) =
            if (y + i) % m = v then 1 else 0 := by
        intro i hi y hy
        have hi_le : i ≤ I.sup id := Finset.le_sup (f := id) hi
        have hy_le : y ≤ Y.sup id := Finset.le_sup (f := id) hy
        have hiyB : i + y < B * m := by
          have : B ≤ B * m := Nat.le_mul_of_pos_right B hm
          dsimp [B] at *; omega
        by_cases hmod : (y + i) % m = v
        · have hmod' : (i + y) % m = v := by rwa [add_comm]
          rw [ite_eq_left hmod]
          have hdiv_lt : (i + y) / m < B := by have := Nat.div_add_mod (i + y) m; nlinarith
          rw [Finset.sum_eq_single ((i + y) / m)]
          · rw [ite_eq_left]; have := Nat.div_add_mod (i + y) m; linarith
          · intro t _ hne
            rw [ite_eq_right]
            intro heq
            have ht := congrArg (· / m) heq
            rw [Nat.add_mul_div_right v t hm, Nat.div_eq_of_lt hv, zero_add] at ht
            exact hne ht
          · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
        · have hmod' : (i + y) % m ≠ v := by rwa [add_comm]
          rw [ite_eq_right hmod]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [ite_eq_right]
          intro heq
          have hm' := congrArg (· % m) heq
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv] at hm'
          exact hmod' hm'.symm
      calc ∑ t ∈ Finset.range B, ∑ i ∈ I, ∑ y ∈ Y, (if v + t * m = i + y then (1 : ℤ) else 0)
          = ∑ i ∈ I, ∑ t ∈ Finset.range B, ∑ y ∈ Y, (if v + t * m = i + y then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ i ∈ I, ∑ y ∈ Y, ∑ t ∈ Finset.range B, (if v + t * m = i + y then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i ∈ I, ∑ y ∈ Y, (if (y + i) % m = v then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun i hi =>
              Finset.sum_congr rfl fun y hy => hterm i hi y hy
        _ = ((∑ i ∈ I, (Y.filter (fun y => (y + i) % m = v)).card : ℕ) : ℤ) := by
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_filter, Nat.cast_sum]
            simp
    have hR : resSumM m v B ((Finset.range (m * r)).sum (fun t => (X : ℤ[X]) ^ t) +
        (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X ^ (m * r) - 1)) = r := by
      rw [resSumM_add, resSumM_range_mul hm hr hv hB]
      have hP1z : resSumM m v B ((P₁.sum fun k => (X : ℤ[X]) ^ k) * (X ^ (m * r) - 1)) = 0 := by
        rw [Finset.sum_mul, resSumM]
        simp_rw [finsetSum_coeff]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_le : k ≤ P₁.sup id := Finset.le_sup (f := id) hk
        have hkm : k + m * r < B * m := by
          have : B ≤ B * m := Nat.le_mul_of_pos_right B hm
          dsimp [B] at *; omega
        exact resSumM_X_pow_mul_X_pow_sub_one hm hv hkm
      rw [hP1z, add_zero]
    rw [hIY_poly] at hL
    have hLR := hL.symm.trans hR
    exact_mod_cast hLR
  have hfiber_dvd : ∀ i : ℕ, ∀ v < m, r ∣ (Y.filter (fun y => (y + i) % m = v)).card := by
    intro i v hv
    set u := (v + m - i % m) % m
    have hu : u < m := Nat.mod_lt _ hm
    have hfilt : Y.filter (fun y => (y + i) % m = v) = Y.filter (fun y => y % m = u) := by
      ext y
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor
      · intro h
        calc y % m = (y + i % m + (m - i % m)) % m := by
              have : y + i % m + (m - i % m) = y + m := by
                have := Nat.mod_lt i hm; omega
              rw [this, Nat.add_mod_right]
          _ = ((y + i) % m + (m - i % m)) % m := by
              calc (y + i % m + (m - i % m)) % m
                  = ((y + i % m) % m + (m - i % m) % m) % m := Nat.add_mod _ _ m
                _ = ((y % m + (i % m) % m) % m + (m - i % m) % m) % m := by
                    rw [Nat.add_mod y (i % m) m]
                _ = ((y % m + i % m) % m + (m - i % m) % m) % m := by rw [Nat.mod_mod]
                _ = ((y + i) % m + (m - i % m) % m) % m := by rw [← Nat.add_mod y i m]
                _ = (((y + i) % m) % m + (m - i % m) % m) % m := by rw [Nat.mod_mod]
                _ = ((y + i) % m + (m - i % m)) % m := (Nat.add_mod ((y + i) % m) (m - i % m) m).symm
          _ = (v + (m - i % m)) % m := by rw [h]
          _ = u := by
              dsimp [u]
              have := Nat.mod_lt i hm
              congr 1; omega
      · intro h
        calc (y + i) % m = (y % m + i % m) % m := Nat.add_mod y i m
          _ = (u + i % m) % m := by rw [h]
          _ = ((v + m - i % m) + i % m) % m := by
              dsimp [u]; rw [Nat.mod_add_mod]
          _ = (v + m) % m := by
              have := Nat.mod_lt i hm
              congr 1; omega
          _ = v := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    rw [hfilt]
    exact hdvd u hu
  have hY_card_fiber : ∀ u ∈ R, (Y.filter (· % m = u)).card = r := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    have h0I : 0 ∈ I := hIJ.zero_mem_left hm
    have hpos : 0 < (Y.filter (· % m = y % m)).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    have hdvd_y := hdvd (y % m) (Nat.mod_lt y hm)
    have hle_sum : (Y.filter (fun z => (z + 0) % m = y % m)).card ≤
        ∑ i ∈ I, (Y.filter (fun z => (z + i) % m = y % m)).card :=
      Finset.single_le_sum (f := fun i => (Y.filter (fun z => (z + i) % m = y % m)).card)
        (fun _ _ => Nat.zero_le _) h0I
    rw [hsum_fiber (y % m) (Nat.mod_lt y hm)] at hle_sum
    have hge_r : r ≤ (Y.filter (· % m = y % m)).card := Nat.le_of_dvd hpos hdvd_y
    simp only [add_zero] at hle_sum
    omega
  have hR_card : R.card * r = Y.card := by
    have hpart : Y = R.biUnion fun u => Y.filter (· % m = u) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, R, Finset.mem_image]
      exact ⟨fun hy => ⟨y % m, ⟨y, hy, rfl⟩, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hY_card_fiber, Finset.sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro y h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hIR_card : I.card * R.card = m := by
    have hmul : r * (I.card * R.card) = r * m := by
      calc r * (I.card * R.card) = I.card * (R.card * r) := by ring
        _ = I.card * Y.card := by rw [hR_card]
        _ = m * r := hY.1
        _ = r * m := by ring
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  have hR_lc : IsLiftedComplement m I R := by
    refine ⟨hIR_card, fun u₁ hu₁ i₁ hi₁ u₂ hu₂ i₂ hi₂ heqm => ?_⟩
    set v := (u₁ + i₁) % m
    have hv : v < m := Nat.mod_lt _ hm
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hu₂
    have hsum := hsum_fiber v hv
    have hc1 : (Y.filter (fun y => (y + i₁) % m = v)).card = r := by
      have hpos : 0 < (Y.filter (fun y => (y + i₁) % m = v)).card :=
        Finset.card_pos.mpr ⟨y₁, Finset.mem_filter.mpr ⟨hy₁, by simp [v, Nat.add_mod]⟩⟩
      have hle : (Y.filter (fun y => (y + i₁) % m = v)).card ≤ r := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun i => (Y.filter (fun y => (y + i) % m = v)).card)
          (fun _ _ => Nat.zero_le _) hi₁
      have hge := Nat.le_of_dvd hpos (hfiber_dvd i₁ v hv)
      omega
    have hc2 : (Y.filter (fun y => (y + i₂) % m = v)).card = r := by
      have hpos : 0 < (Y.filter (fun y => (y + i₂) % m = v)).card :=
        Finset.card_pos.mpr ⟨y₂, Finset.mem_filter.mpr ⟨hy₂, by
          have : (y₂ % m + i₂) % m = v := heqm.symm
          simpa [Nat.add_mod] using this⟩⟩
      have hle : (Y.filter (fun y => (y + i₂) % m = v)).card ≤ r := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun i => (Y.filter (fun y => (y + i) % m = v)).card)
          (fun _ _ => Nat.zero_le _) hi₂
      have hge := Nat.le_of_dvd hpos (hfiber_dvd i₂ v hv)
      omega
    have hi : i₁ = i₂ := by
      by_contra hne
      have hpair : (Y.filter (fun y => (y + i₁) % m = v)).card +
          (Y.filter (fun y => (y + i₂) % m = v)).card =
          ∑ i ∈ ({i₁, i₂} : Finset ℕ), (Y.filter (fun y => (y + i) % m = v)).card :=
        (Finset.sum_pair (f := fun i => (Y.filter (fun y => (y + i) % m = v)).card) hne).symm
      have hle : ∑ i ∈ ({i₁, i₂} : Finset ℕ), (Y.filter (fun y => (y + i) % m = v)).card ≤ r := by
        rw [← hsum]
        exact Finset.sum_le_sum_of_subset (Finset.insert_subset hi₁ (Finset.singleton_subset_iff.mpr hi₂))
      omega
    subst hi
    have hu : y₁ % m = y₂ % m := by
      have h1 : (y₁ % m + i₁) % m = (y₂ % m + i₁) % m := heqm
      have hmod1 : y₁ % m < m := Nat.mod_lt y₁ hm
      have hmod2 : y₂ % m < m := Nat.mod_lt y₂ hm
      have hc := congrArg (fun x => (x + (m - i₁ % m)) % m) h1
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at hc
      have hrew : ∀ z < m, (z + i₁ + (m - i₁ % m)) % m = z := by
        intro z hz
        have hi_lt : i₁ % m < m := Nat.mod_lt i₁ hm
        have hdiv := Nat.div_add_mod i₁ m
        have heq : z + i₁ + (m - i₁ % m) = z + m * (i₁ / m + 1) := by
          have : m * (i₁ / m + 1) = m * (i₁ / m) + m := by ring
          omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
      rw [hrew _ hmod1, hrew _ hmod2] at hc
      exact hc
    exact ⟨hu, rfl⟩
  refine ⟨hdvd, hR_lc, ?_⟩
  -- `minPerMod m Y` is obtained from `R` by lifting each `u ∈ R` to `min (Y.filter (· % m = u))`
  have hmin_eq : minPerMod m Y = R.image (fun u =>
      if h : (Y.filter (· % m = u)).Nonempty then (Y.filter (· % m = u)).min' h else 0) := by
    ext x
    rw [mem_minPerMod_iff, Finset.mem_image]
    constructor
    · rintro ⟨hxY, hmin⟩
      refine ⟨x % m, Finset.mem_image_of_mem _ hxY, ?_⟩
      have hne : (Y.filter (· % m = x % m)).Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨hxY, rfl⟩⟩
      rw [dite_eq_left hne]
      refine le_antisymm (Finset.min'_le (Y.filter (· % m = x % m)) x (Finset.mem_filter.mpr ⟨hxY, rfl⟩)) ?_
      apply Finset.le_min'
      intro y hy
      rw [Finset.mem_filter] at hy
      exact hmin y hy.1 hy.2
    · rintro ⟨u, hu, rfl⟩
      have hne : (Y.filter (· % m = u)).Nonempty := by
        obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hu
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyu⟩⟩
      rw [dite_eq_left hne]
      have hm_mem := Finset.min'_mem (Y.filter (· % m = u)) hne
      rw [Finset.mem_filter] at hm_mem
      refine ⟨hm_mem.1, fun y hy hym => ?_⟩
      exact Finset.min'_le (Y.filter (· % m = u)) y (Finset.mem_filter.mpr ⟨hy, hym.trans hm_mem.2⟩)
  rw [hmin_eq]
  apply hR_lc.lift_mod_congr hm
  intro u hu
  have hne : (Y.filter (· % m = u)).Nonempty := by
    obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hu
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyu⟩⟩
  rw [dite_eq_left hne]
  have hm_mem := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hm_mem
  have hu_lt : u < m := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.mod_lt y hm
  rw [hm_mem.2, Nat.mod_eq_of_lt hu_lt]

theorem IsLiftedComplement.full_fibers_of_base {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    {I J Y : Finset ℕ} (hIJ : IsIntervalFact m I J) (hY : IsLiftedComplement (m * r) I Y) :
    ∀ u ∈ Y.image (· % m), ∀ s < r, ∃! t ∈ Y, t % m = u ∧ (t / m) % r = s := by
  have hR_lc := (hY.fiber_dvd_of_base hm hr hIJ).2.1
  have h0I : 0 ∈ I := hIJ.zero_mem_left hm
  have hmr : 1 ≤ m * r := by nlinarith
  intro u hu s hs
  have hu_lt : u < m := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.mod_lt y hm
  have hus_lt : u + m * s < m * r := by nlinarith
  obtain ⟨⟨t, i⟩, ⟨htY, hiI, hmod⟩, huniq⟩ := hY.existsUnique_add_mod hmr (u + m * s) hus_lt
  have hti_m : (t % m + i) % m = u := by
    have h1 := congrArg (· % m) hmod
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m r), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hu_lt] at h1
    have h2 : (t + i) % m = (t % m + i) % m := by
      rw [Nat.add_mod t i m, Nat.add_mod (t % m) i m, Nat.mod_mod]
    exact h2.symm.trans h1
  have htu : t % m = u ∧ i = 0 := by
    have heq0 : (t % m + i) % m = (u + 0) % m := by rw [hti_m, add_zero, Nat.mod_eq_of_lt hu_lt]
    exact hR_lc.2 (t % m) (Finset.mem_image_of_mem _ htY) i hiI u hu 0 h0I heq0
  have hts : (t / m) % r = s := by
    rw [htu.2, add_zero] at hmod
    have ht_eq : t = u + m * (t / m) := by rw [← htu.1, Nat.mod_add_div t m]
    have hdiv := congrArg (· / m) hmod
    rw [Nat.add_mul_div_left u s hm, Nat.div_eq_of_lt hu_lt, zero_add] at hdiv
    have hd2 : (t % (m * r)) / m = (t / m) % r := by
      have h1 : t = u + m * (t / m) := ht_eq
      have h2 : t / m = (t / m) % r + r * ((t / m) / r) := (Nat.mod_add_div _ _).symm
      have hlt : u + m * ((t / m) % r) < m * r := by
        have := Nat.mod_lt (t / m) hr; nlinarith
      have h3 : t = (u + m * ((t / m) % r)) + (m * r) * ((t / m) / r) := by
        calc t = u + m * ((t / m) % r + r * ((t / m) / r)) := by conv_lhs => rw [h1, h2]
          _ = (u + m * ((t / m) % r)) + (m * r) * ((t / m) / r) := by ring
      conv_lhs =>
        rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
          Nat.add_mul_div_left u _ hm, Nat.div_eq_of_lt hu_lt, zero_add]
    exact hd2.symm.trans hdiv
  refine ⟨t, ⟨htY, htu.1, hts⟩, ?_⟩
  rintro t' ⟨ht'Y, ht'u, ht's⟩
  have hmod' : (t' + 0) % (m * r) = u + m * s := by
    rw [add_zero]
    have ht'_eq : t' = u + m * (t' / m) := by rw [← ht'u, Nat.mod_add_div t' m]
    have h2 : t' / m = (t' / m) % r + r * ((t' / m) / r) := (Nat.mod_add_div _ _).symm
    have h3 : t' = (u + m * s) + (m * r) * ((t' / m) / r) := by
      calc t' = u + m * (s + r * ((t' / m) / r)) := by conv_lhs => rw [ht'_eq, h2, ht's]
        _ = (u + m * s) + (m * r) * ((t' / m) / r) := by ring
    rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hus_lt]
  exact congrArg Prod.fst (huniq (t', 0) ⟨ht'Y, h0I, hmod'⟩)

lemma quotientSupport_step1_fixed {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    {I J Y : Finset ℕ} (hIJ : IsIntervalFact m I J)
    (hY : IsLiftedComplement (m * r) ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) Y)
    {k : ℕ} (hk : k < m) :
    k ∈ quotientSupport m I Y ↔
      k ∈ quotientSupport (m * r) ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) Y := by
  have hI_lt : ∀ i ∈ I, i < m := fun i hi => hIJ.lt_of_mem_left hm hi
  have hmr : 1 ≤ m * r := by nlinarith
  have hk_mr : k < m * r := by nlinarith
  have hY_m := hY.of_topStep_fixed hm hr hIJ
  rw [quotientSupport_lt_order_iff hm hIJ hY_m hk,
    quotientSupport_lt_order_iff hmr (hIJ.of_topStepLeft hm hr) hY hk_mr]
  constructor
  · rintro hnot ⟨p, hp, y, hy, hpy⟩
    have hp_lt : p < m := by omega
    rw [mem_topStep_lt_iff hm hr hI_lt hp_lt] at hp
    exact hnot ⟨p, hp, y, hy, hpy⟩
  · rintro hnot ⟨p, hp, y, hy, hpy⟩
    have hp_lt : p < m := hI_lt p hp
    rw [← mem_topStep_lt_iff hm hr hI_lt hp_lt] at hp
    exact hnot ⟨p, hp, y, hy, hpy⟩

lemma quotientSupport_step1_proj {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    {I J Y : Finset ℕ} (hIJ : IsIntervalFact m I J) (hY : IsLiftedComplement (m * r) I Y)
    {k : ℕ} (hk : k < m) :
    k ∈ quotientSupport m I (minPerMod m Y) ↔ k ∈ quotientSupport (m * r) I Y := by
  have hmr : 1 ≤ m * r := by nlinarith
  have hk_mr : k < m * r := by nlinarith
  have hY_min := (hY.fiber_dvd_of_base hm hr hIJ).2.2
  rw [quotientSupport_lt_order_iff hm hIJ hY_min hk,
    quotientSupport_lt_order_iff hmr (hIJ.of_topStepRight hm hr) hY hk_mr]
  constructor
  · rintro hnot ⟨p, hp, y, hy, hpy⟩
    have hy_lt : y < m := by omega
    exact hnot ⟨p, hp, y, mem_minPerMod_of_lt hy hy_lt, hpy⟩
  · rintro hnot ⟨p, hp, y, hy, hpy⟩
    exact hnot ⟨p, hp, y, minPerMod_subset hy, hpy⟩

lemma quotientSupport_step2_fixed {m r k' : ℕ} (hm : 1 ≤ m) (hk' : 1 ≤ k') (hk'r : k' ≤ r)
    {I J Y : Finset ℕ} (hIJ : IsIntervalFact m I J)
    (hY : IsLiftedComplement (m * r) ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) Y)
    {k : ℕ} (hk : k < m * k') :
    k ∈ quotientSupport (m * k') ((I ×ˢ Finset.range k').image fun p => p.1 + m * p.2) Y ↔
      k ∈ quotientSupport (m * r) ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) Y := by
  have hI_lt : ∀ i ∈ I, i < m := fun i hi => hIJ.lt_of_mem_left hm hi
  have hr : 1 ≤ r := le_trans hk' hk'r
  have hmk' : 1 ≤ m * k' := by nlinarith
  have hmr : 1 ≤ m * r := by nlinarith
  have hk_mr : k < m * r := by nlinarith
  have hY_m := hY.of_topStep_fixed hm hr hIJ
  have hY_new := hY_m.to_topStep_fixed hm hk' hIJ
  rw [quotientSupport_lt_order_iff hmk' (hIJ.of_topStepLeft hm hk') hY_new hk,
    quotientSupport_lt_order_iff hmr (hIJ.of_topStepLeft hm hr) hY hk_mr]
  constructor
  · rintro hnot ⟨p, hp, y, hy, hpy⟩
    have hp_lt : p < m * k' := by omega
    rw [← mem_topStep_shrink_iff hm hk'r hI_lt hp_lt] at hp
    exact hnot ⟨p, hp, y, hy, hpy⟩
  · rintro hnot ⟨p, hp, y, hy, hpy⟩
    have hp_lt : p < m * k' := by omega
    rw [mem_topStep_shrink_iff hm hk'r hI_lt hp_lt] at hp
    exact hnot ⟨p, hp, y, hy, hpy⟩

/-- Step 2b for shrinking a lifted complement `Y` of `I` (`IsIntervalFact m I J`) from
    order `m * r` to order `m * k'` (`k' ≤ r`), preserving all `y < m * k'` (hence all `y ≤ H`)
    and placing all remaining lifts strictly above `cutoff`. -/
noncomputable def shrinkLiftedComplementRight (m k' cutoff : ℕ) (Y : Finset ℕ) : Finset ℕ :=
  ((Y.image (· % m)) ×ˢ Finset.range k').image fun p =>
    if p.1 + m * p.2 ∈ Y then p.1 + m * p.2 else p.1 + m * (p.2 + k' * (cutoff + 1))

lemma shrinkLiftedComplementRight_spec {m r k' cutoff : ℕ} (hm : 1 ≤ m) (hk' : 1 ≤ k')
    (hk'r : k' ≤ r) {I J Y : Finset ℕ} (hIJ : IsIntervalFact m I J)
    (hY : IsLiftedComplement (m * r) I Y) :
    let Y' := shrinkLiftedComplementRight m k' cutoff Y
    IsLiftedComplement (m * k') I Y' ∧
    (∀ y ∈ Y, y < m * k' → y ∈ Y') ∧
    (∀ y' ∈ Y', y' ∈ Y ∨ cutoff < y') ∧
    (∀ y' ∈ Y', y' < m * k' → y' ∈ Y) ∧
    (∀ k < m * k', (∀ y' ∈ Y', y' ≤ k → y' ∈ Y) →
      (k ∈ quotientSupport (m * k') I Y' ↔ k ∈ quotientSupport (m * r) I Y)) := by
  classical
  intro Y'
  have hr : 1 ≤ r := le_trans hk' hk'r
  have hmk' : 1 ≤ m * k' := by nlinarith
  have hmr : 1 ≤ m * r := by nlinarith
  have hR_lc := (hY.fiber_dvd_of_base hm hr hIJ).2.1
  let R := Y.image (· % m)
  let f : ℕ × ℕ → ℕ := fun p =>
    if p.1 + m * p.2 ∈ Y then p.1 + m * p.2 else p.1 + m * (p.2 + k' * (cutoff + 1))
  have hf_mod_m : ∀ p ∈ R ×ˢ Finset.range k', f p % m = p.1 := by
    intro ⟨u, s⟩ hp
    rw [Finset.mem_product, Finset.mem_range] at hp
    have hu_lt : u < m := by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp.1
      exact Nat.mod_lt y hm
    dsimp only [f]
    split_ifs <;> rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
  have hf_mod_mk : ∀ p ∈ R ×ˢ Finset.range k', f p % (m * k') = p.1 + m * p.2 := by
    intro ⟨u, s⟩ hp
    rw [Finset.mem_product, Finset.mem_range] at hp
    have hu_lt : u < m := by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp.1
      exact Nat.mod_lt y hm
    have hlt : u + m * s < m * k' := by nlinarith
    dsimp only [f]
    split_ifs
    · exact Nat.mod_eq_of_lt hlt
    · have hrew : u + m * (s + k' * (cutoff + 1)) = (u + m * s) + (m * k') * (cutoff + 1) := by
        ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hf_inj : Set.InjOn f (R ×ˢ Finset.range k' : Finset (ℕ × ℕ)) := by
    rintro ⟨u₁, s₁⟩ h1 ⟨u₂, s₂⟩ h2 heq
    have hm1 := hf_mod_m (u₁, s₁) h1
    have hm2 := hf_mod_m (u₂, s₂) h2
    have hu : u₁ = u₂ := hm1.symm.trans ((congrArg (· % m) heq).trans hm2)
    subst hu
    have hmk1 := hf_mod_mk (u₁, s₁) h1
    have hmk2 := hf_mod_mk (u₁, s₂) h2
    have hmul := hmk1.symm.trans ((congrArg (· % (m * k')) heq).trans hmk2)
    have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel hmul)
    subst hs; rfl
  have hY'_card : I.card * Y'.card = m * k' := by
    dsimp only [Y', shrinkLiftedComplementRight]
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_product, Finset.card_range]
    calc I.card * (R.card * k') = (I.card * R.card) * k' := by ring
      _ = m * k' := by rw [hR_lc.1]
  have hY'_lc : IsLiftedComplement (m * k') I Y' := by
    refine ⟨hY'_card, fun y₁ hy₁ i₁ hi₁ y₂ hy₂ i₂ hi₂ heq_mk => ?_⟩
    dsimp only [Y', shrinkLiftedComplementRight] at hy₁ hy₂
    rw [Finset.mem_image] at hy₁ hy₂
    obtain ⟨⟨u₁, s₁⟩, hus₁, rfl⟩ := hy₁
    obtain ⟨⟨u₂, s₂⟩, hus₂, rfl⟩ := hy₂
    have hm1 := hf_mod_m (u₁, s₁) hus₁
    have hm2 := hf_mod_m (u₂, s₂) hus₂
    have hf1_eq := hf_mod_mk (u₁, s₁) hus₁
    have hf2_eq := hf_mod_mk (u₂, s₂) hus₂
    rw [Finset.mem_product, Finset.mem_range] at hus₁ hus₂
    have hu₁_lt : u₁ < m := by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hus₁.1; exact Nat.mod_lt y hm
    have hu₂_lt : u₂ < m := by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hus₂.1; exact Nat.mod_lt y hm
    have heq_m : (u₁ + i₁) % m = (u₂ + i₂) % m := by
      have h1 := congrArg (· % m) heq_mk
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m k'), Nat.mod_mod_of_dvd _ (dvd_mul_right m k'),
        Nat.add_mod (f (u₁, s₁)), Nat.add_mod (f (u₂, s₂))] at h1
      rw [hm1, hm2] at h1
      calc (u₁ + i₁) % m = (u₁ % m + i₁ % m) % m := Nat.add_mod u₁ i₁ m
        _ = (u₁ + i₁ % m) % m := by rw [Nat.mod_eq_of_lt hu₁_lt]
        _ = (u₂ + i₂ % m) % m := h1
        _ = (u₂ % m + i₂ % m) % m := by rw [Nat.mod_eq_of_lt hu₂_lt]
        _ = (u₂ + i₂) % m := (Nat.add_mod u₂ i₂ m).symm
    obtain ⟨rfl, rfl⟩ := hR_lc.2 u₁ hus₁.1 i₁ hi₁ u₂ hus₂.1 i₂ hi₂ heq_m
    have heq_f : f (u₁, s₁) % (m * k') = f (u₁, s₂) % (m * k') := by
      have hlt_mk : (u₁ + m * s₁ + i₁) % (m * k') = (u₁ + m * s₂ + i₁) % (m * k') := by
        have hf2_eq' := hf_mod_mk (u₁, s₂) (Finset.mem_product.mpr ⟨hus₁.1, Finset.mem_range.mpr hus₂.2⟩)
        have hrew1 : (f (u₁, s₁) % (m * k') + i₁) % (m * k') = (f (u₁, s₁) + i₁) % (m * k') := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hrew2 : (f (u₁, s₂) % (m * k') + i₁) % (m * k') = (f (u₁, s₂) + i₁) % (m * k') := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [← hf1_eq, ← hf2_eq', hrew1, hrew2, heq_mk]
      have hc := congrArg (fun x => (x + (m * k' - i₁ % (m * k'))) % (m * k')) hlt_mk
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at hc
      have hdiv := Nat.div_add_mod i₁ (m * k')
      have hlt_i : i₁ % (m * k') < m * k' := Nat.mod_lt _ hmk'
      have hs₁ : s₁ < k' := hus₁.2
      have hs₂ : s₂ < k' := hus₂.2
      have hlt_1 : u₁ + m * s₁ < m * k' := by nlinarith
      have hlt_2 : u₁ + m * s₂ < m * k' := by nlinarith
      have hrew : ∀ x < m * k', (x + i₁ + (m * k' - i₁ % (m * k'))) % (m * k') = x := by
        intro x hx
        have h2 : i₁ + (m * k' - i₁ % (m * k')) = (m * k') * (i₁ / (m * k') + 1) := by
          have : (m * k') * (i₁ / (m * k') + 1) = (m * k') * (i₁ / (m * k')) + m * k' := by ring
          omega
        calc (x + i₁ + (m * k' - i₁ % (m * k'))) % (m * k')
            = (x % (m * k') + ((m * k') * (i₁ / (m * k') + 1)) % (m * k')) % (m * k') := by
                rw [add_assoc, Nat.add_mod, h2]
          _ = x := by
                rw [Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]
      rw [hrew _ hlt_1, hrew _ hlt_2] at hc
      rw [hf1_eq, hf2_eq, hc]
    have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (hf1_eq.symm.trans (heq_f.trans hf2_eq)))
    exact ⟨by dsimp only; rw [hs], rfl⟩
  have hkeep : ∀ y ∈ Y, y < m * k' → y ∈ Y' := by
    intro y hy hylt
    have hy_div : y / m < k' := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hylt)
    dsimp only [Y', shrinkLiftedComplementRight]
    rw [Finset.mem_image]
    refine ⟨(y % m, y / m), Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hy,
      Finset.mem_range.mpr hy_div⟩, ?_⟩
    have hsum : y % m + m * (y / m) = y := Nat.mod_add_div y m
    simp [hsum, hy]
  have hcases : ∀ y' ∈ Y', y' ∈ Y ∨ cutoff < y' := by
    intro y' hy'
    dsimp only [Y', shrinkLiftedComplementRight] at hy'
    rw [Finset.mem_image] at hy'
    obtain ⟨⟨u, s⟩, _, rfl⟩ := hy'
    dsimp only
    split_ifs with hmem
    · exact Or.inl hmem
    · right
      have hle1 : cutoff + 1 ≤ k' * (cutoff + 1) := Nat.le_mul_of_pos_left _ hk'
      have hle2 : cutoff + 1 ≤ m * (s + k' * (cutoff + 1)) := by
        have : 1 ≤ m := hm
        nlinarith
      omega
  have hlt_in_Y : ∀ y' ∈ Y', y' < m * k' → y' ∈ Y := by
    intro y' hy' hylt
    dsimp only [Y', shrinkLiftedComplementRight] at hy'
    rw [Finset.mem_image] at hy'
    obtain ⟨⟨u, s⟩, _, rfl⟩ := hy'
    dsimp only at hylt ⊢
    split_ifs at hylt ⊢ with hmem
    · exact hmem
    · exfalso
      have hle : m * k' ≤ m * (s + k' * (cutoff + 1)) := by nlinarith
      omega
  refine ⟨hY'_lc, hkeep, hcases, hlt_in_Y, fun k hk hsub => ?_⟩
  have hk_mr : k < m * r := by nlinarith
  rw [quotientSupport_lt_order_iff hmk' (hIJ.of_topStepRight hm hk') hY'_lc hk,
    quotientSupport_lt_order_iff hmr (hIJ.of_topStepRight hm hr) hY hk_mr]
  constructor
  · rintro hnot ⟨p, hp, y, hy, hpy⟩
    exact hnot ⟨p, hp, y, hkeep y hy (by omega), hpy⟩
  · rintro hnot ⟨p, hp, y', hy', hpy⟩
    exact hnot ⟨p, hp, y', hsub y' hy' (by omega), hpy⟩

/-- Step 2b for `T` in `BalancedChart` (`sec:transport`, lines 574–624):
    given `IsIntervalFact m I J`, `IsLiftedComplement (m * r) J T` (`r ≥ 1`),
    `k' ≤ r`, and a finite set `D_low` of left representatives `v` such that
    `order_cond` holds at `(m * r, I, J, T)` for all `v ∈ D_low`, construct `T'`
    such that `IsLiftedComplement (m * k') J T'`, `T'` agrees with `T` below `m * k'`,
    and `order_cond` holds at `(m * k', I, J, T')` for all `v ∈ D_low`. -/
noncomputable def shrinkChartT (m r k' : ℕ) (T : Finset ℕ) : Finset ℕ :=
  let B : ℕ := T.sup id / m + 1
  let R : Finset ℕ := T.image (· % m)
  (R ×ˢ Finset.range k').image fun p =>
    let u := p.1
    let s := p.2
    let cands := (Finset.range (B + k' + 1)).filter fun q =>
      q % k' = s ∧ ∃ t ∈ T, t % m = u ∧
        ∃ c ≤ q, t / m ≤ c ∧ (t / m) % r = c % r ∧ c % k' = s
    let q_min := if h : cands.Nonempty then cands.min' h else 0
    u + m * q_min

lemma shrinkChartT_spec {m r k' : ℕ} (hm : 1 ≤ m) (hk' : 1 ≤ k') (hk'r : k' ≤ r)
    {I J T : Finset ℕ} (hIJ : IsIntervalFact m I J)
    (hT : IsLiftedComplement (m * r) J T) :
    let T' := shrinkChartT m r k' T
    IsLiftedComplement (m * k') J T' ∧
    (∀ t : ℕ, t < m * k' → (t ∈ T' ↔ t ∈ T)) ∧
    (∀ (D_low : Finset ℕ),
      (∀ v ∈ D_low, ∀ t ∈ T, ∀ t' ∈ T, ∀ b₀ ∈ J,
        (t + v) % (m * r) = (t' + b₀) % (m * r) → t' + b₀ ≤ t + v) →
      ∀ v ∈ D_low, ∀ t ∈ T', ∀ t' ∈ T', ∀ b₀ ∈ J,
        (t + v) % (m * k') = (t' + b₀) % (m * k') → t' + b₀ ≤ t + v) := by
  classical
  intro T'
  have hr : 1 ≤ r := le_trans hk' hk'r
  have hmk' : 1 ≤ m * k' := by nlinarith
  have hmr : 1 ≤ m * r := by nlinarith
  have hR_lc := (hT.fiber_dvd_of_base hm hr hIJ.comm).2.1
  have hfib := hT.full_fibers_of_base hm hr hIJ.comm
  let B : ℕ := T.sup id / m + 1
  let R : Finset ℕ := T.image (· % m)
  let cands : ℕ → ℕ → Finset ℕ := fun u s =>
    (Finset.range (B + k' + 1)).filter fun q =>
      q % k' = s ∧ ∃ t ∈ T, t % m = u ∧
        ∃ c ≤ q, t / m ≤ c ∧ (t / m) % r = c % r ∧ c % k' = s
  have hcands_ne : ∀ u ∈ R, ∀ s < k', (cands u s).Nonempty := by
    intro u hu s hs
    obtain ⟨q₀, hq₀_ge, hq₀_lt, hq₀_mod⟩ : ∃ q₀, B ≤ q₀ ∧ q₀ < B + k' ∧ q₀ % k' = s := by
      have hk_pos : 0 < k' := hk'
      let d := (s + k' - B % k') % k'
      refine ⟨B + d, by omega, by have := Nat.mod_lt (s + k' - B % k') hk_pos; omega, ?_⟩
      have hB_lt : B % k' < k' := Nat.mod_lt B hk_pos
      have hsum : B % k' + (s + k' - B % k') = s + k' := by omega
      calc (B + d) % k' = (B % k' + d % k') % k' := Nat.add_mod B d k'
        _ = (B % k' + (s + k' - B % k') % k') % k' := by dsimp [d]; rw [Nat.mod_mod]
        _ = (B % k' % k' + (s + k' - B % k') % k') % k' := by rw [Nat.mod_mod]
        _ = (B % k' + (s + k' - B % k')) % k' := (Nat.add_mod (B % k') (s + k' - B % k') k').symm
        _ = (s + k') % k' := by rw [hsum]
        _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    obtain ⟨t, ⟨htT, htu, htr⟩, _⟩ := hfib u hu (q₀ % r) (Nat.mod_lt q₀ hr)
    have ht_div : t / m < B := by
      have hle : t ≤ T.sup id := Finset.le_sup (f := id) htT
      have hdiv : t / m ≤ T.sup id / m := Nat.div_le_div_right hle
      dsimp [B]; omega
    refine ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq₀_mod,
      t, htT, htu, q₀, le_rfl, by omega, htr, hq₀_mod⟩⟩
  let q_min : ℕ → ℕ → ℕ := fun u s =>
    if h : (cands u s).Nonempty then (cands u s).min' h else 0
  have hq_min_spec : ∀ u ∈ R, ∀ s < k',
      q_min u s ∈ cands u s ∧ q_min u s < B + k' + 1 := by
    intro u hu s hs
    have hne := hcands_ne u hu s hs
    have hmem : q_min u s ∈ cands u s := by
      dsimp only [q_min]; rw [dite_eq_left hne]; exact Finset.min'_mem _ hne
    exact ⟨hmem, Finset.mem_range.mp (Finset.mem_filter.mp hmem).1⟩
  have hf_mod_m : ∀ u ∈ R, ∀ s < k', (u + m * q_min u s) % m = u := by
    intro u hu s _
    have hu_lt : u < m := by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
      exact Nat.mod_lt y hm
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
  have hf_mod_mk : ∀ u ∈ R, ∀ s < k', (u + m * q_min u s) % (m * k') = u + m * s := by
    intro u hu s hs
    have hu_lt : u < m := by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
      exact Nat.mod_lt y hm
    have hq_mod : q_min u s % k' = s := (Finset.mem_filter.mp (hq_min_spec u hu s hs).1).2.1
    have hq_eq : q_min u s = s + k' * (q_min u s / k') := by
      calc q_min u s = q_min u s % k' + k' * (q_min u s / k') := (Nat.mod_add_div _ _).symm
        _ = s + k' * (q_min u s / k') := by rw [hq_mod]
    have hrew : u + m * q_min u s = (u + m * s) + (m * k') * (q_min u s / k') := by
      conv_lhs => rw [hq_eq]
      ring
    have hlt : u + m * s < m * k' := by nlinarith
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hf_inj : Set.InjOn (fun p : ℕ × ℕ => p.1 + m * q_min p.1 p.2)
      (R ×ˢ Finset.range k' : Finset (ℕ × ℕ)) := by
    rintro ⟨u₁, s₁⟩ h1 ⟨u₂, s₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
    have hm1 := hf_mod_m u₁ h1.1 s₁ h1.2
    have hm2 := hf_mod_m u₂ h2.1 s₂ h2.2
    have hu : u₁ = u₂ := hm1.symm.trans ((congrArg (· % m) heq).trans hm2)
    subst hu
    have hmk1 := hf_mod_mk u₁ h1.1 s₁ h1.2
    have hmk2 := hf_mod_mk u₁ h2.1 s₂ h2.2
    have hmul := hmk1.symm.trans ((congrArg (· % (m * k')) heq).trans hmk2)
    have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel hmul)
    subst hs; rfl
  have hT'_eq : T' = (R ×ˢ Finset.range k').image (fun p => p.1 + m * q_min p.1 p.2) := rfl
  have hT'_card : J.card * T'.card = m * k' := by
    rw [hT'_eq, Finset.card_image_of_injOn hf_inj, Finset.card_product, Finset.card_range]
    calc J.card * (R.card * k') = (J.card * R.card) * k' := by ring
      _ = m * k' := by rw [hR_lc.1]
  have hT'_lc : IsLiftedComplement (m * k') J T' := by
    refine ⟨hT'_card, fun t₁ ht₁ j₁ hj₁ t₂ ht₂ j₂ hj₂ heq_mk => ?_⟩
    rw [hT'_eq, Finset.mem_image] at ht₁ ht₂
    obtain ⟨⟨u₁, s₁⟩, hus₁, rfl⟩ := ht₁
    obtain ⟨⟨u₂, s₂⟩, hus₂, rfl⟩ := ht₂
    rw [Finset.mem_product, Finset.mem_range] at hus₁ hus₂
    have hu₁_lt : u₁ < m := by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hus₁.1; exact Nat.mod_lt y hm
    have hu₂_lt : u₂ < m := by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hus₂.1; exact Nat.mod_lt y hm
    have hm1 := hf_mod_m u₁ hus₁.1 s₁ hus₁.2
    have hm2 := hf_mod_m u₂ hus₂.1 s₂ hus₂.2
    have heq_m : (u₁ + j₁) % m = (u₂ + j₂) % m := by
      have h1 := congrArg (· % m) heq_mk
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m k'), Nat.mod_mod_of_dvd _ (dvd_mul_right m k'),
        Nat.add_mod _ j₁ m, Nat.add_mod _ j₂ m] at h1
      dsimp only at h1
      rw [hm1, hm2] at h1
      calc (u₁ + j₁) % m = (u₁ % m + j₁ % m) % m := Nat.add_mod u₁ j₁ m
        _ = (u₁ + j₁ % m) % m := by rw [Nat.mod_eq_of_lt hu₁_lt]
        _ = (u₂ + j₂ % m) % m := h1
        _ = (u₂ % m + j₂ % m) % m := by rw [Nat.mod_eq_of_lt hu₂_lt]
        _ = (u₂ + j₂) % m := (Nat.add_mod u₂ j₂ m).symm
    obtain ⟨rfl, rfl⟩ := hR_lc.2 u₁ hus₁.1 j₁ hj₁ u₂ hus₂.1 j₂ hj₂ heq_m
    have hmk1 := hf_mod_mk u₁ hus₁.1 s₁ hus₁.2
    have hmk2 := hf_mod_mk u₁ hus₂.1 s₂ hus₂.2
    have hc := congrArg (fun x => (x + (m * k' - j₁ % (m * k'))) % (m * k')) heq_mk
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at hc
    have hdiv := Nat.div_add_mod j₁ (m * k')
    have hlt_j : j₁ % (m * k') < m * k' := Nat.mod_lt _ hmk'
    have hs1 : s₁ < k' := hus₁.2
    have hs2 : s₂ < k' := hus₂.2
    have hlt1 : u₁ + m * s₁ < m * k' := by nlinarith
    have hlt2 : u₁ + m * s₂ < m * k' := by nlinarith
    have hrew : ∀ t_val x, x < m * k' → t_val % (m * k') = x →
        (t_val + j₁ + (m * k' - j₁ % (m * k'))) % (m * k') = x := by
      intro t_val x hx htmod
      have h2 : j₁ + (m * k' - j₁ % (m * k')) = (m * k') * (j₁ / (m * k') + 1) := by
        have : (m * k') * (j₁ / (m * k') + 1) = (m * k') * (j₁ / (m * k')) + m * k' := by ring
        omega
      calc (t_val + j₁ + (m * k' - j₁ % (m * k'))) % (m * k')
          = (t_val % (m * k') + ((m * k') * (j₁ / (m * k') + 1)) % (m * k')) % (m * k') := by
              rw [add_assoc, Nat.add_mod, h2]
        _ = x := by
              rw [htmod, Nat.mul_mod_right, add_zero, Nat.mod_eq_of_lt hx]
    rw [hrew _ _ hlt1 hmk1, hrew _ _ hlt2 hmk2] at hc
    have hs : s₁ = s₂ := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel hc)
    exact ⟨by dsimp only; rw [hs], rfl⟩
  have hlt_iff : ∀ t : ℕ, t < m * k' → (t ∈ T' ↔ t ∈ T) := by
    intro t ht_lt
    have ht_div : t / m < k' := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using ht_lt)
    have ht_div_r : t / m < r := lt_of_lt_of_le ht_div hk'r
    constructor
    · intro ht'
      rw [hT'_eq, Finset.mem_image] at ht'
      obtain ⟨⟨u, s⟩, hus, heq⟩ := ht'
      rw [Finset.mem_product, Finset.mem_range] at hus
      have hu_lt : u < m := by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hus.1
        exact Nat.mod_lt y hm
      have hq_div : q_min u s = t / m := by
        have h1 := congrArg (· / m) heq
        rw [Nat.add_mul_div_left u _ hm, Nat.div_eq_of_lt hu_lt, zero_add] at h1
        exact h1
      have hq_lt : q_min u s < k' := by omega
      have hspec := (Finset.mem_filter.mp (hq_min_spec u hus.1 s hus.2).1).2
      obtain ⟨hq_mod, t₀, ht₀T, ht₀u, c, hc_le, htc_le, htc_mod, hc_mod⟩ := hspec
      have hc_lt_k' : c < k' := by omega
      have hc_eq : c = q_min u s := by
        have h1 : c % k' = c := Nat.mod_eq_of_lt hc_lt_k'
        have h2 : q_min u s % k' = q_min u s := Nat.mod_eq_of_lt hq_lt
        omega
      have ht₀_lt_r : t₀ / m < r := by omega
      have htm_eq : t₀ / m = c := by
        rw [← Nat.mod_eq_of_lt ht₀_lt_r, htc_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hc_lt_k' hk'r)]
      have ht_eq_t₀ : t = t₀ := by
        have hm1 : t % m = u := by
          have := congrArg (· % m) heq
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt] at this
          exact this.symm
        calc t = m * (t / m) + t % m := (Nat.div_add_mod t m).symm
          _ = m * c + u := by rw [← hq_div, hc_eq, hm1]
          _ = m * (t₀ / m) + t₀ % m := by rw [htm_eq, ht₀u]
          _ = t₀ := Nat.div_add_mod t₀ m
      rwa [ht_eq_t₀]
    · intro htT
      have hu : t % m ∈ R := Finset.mem_image_of_mem _ htT
      have hc_mem : t / m ∈ cands (t % m) (t / m) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.mod_eq_of_lt ht_div,
          t, htT, rfl, t / m, le_rfl, le_rfl, rfl, Nat.mod_eq_of_lt ht_div⟩
        have hle : t ≤ T.sup id := Finset.le_sup (f := id) htT
        have hdiv : t / m ≤ T.sup id / m := Nat.div_le_div_right hle
        dsimp [B]; omega
      have hq_le : q_min (t % m) (t / m) ≤ t / m := by
        have hne : (cands (t % m) (t / m)).Nonempty := ⟨t / m, hc_mem⟩
        dsimp only [q_min]; rw [dite_eq_left hne]
        exact Finset.min'_le _ _ hc_mem
      have hq_mod : q_min (t % m) (t / m) % k' = t / m :=
        (Finset.mem_filter.mp (hq_min_spec (t % m) hu (t / m) ht_div).1).2.1
      have hq_eq : q_min (t % m) (t / m) = t / m := by
        have hlt : q_min (t % m) (t / m) < k' := by omega
        rw [← Nat.mod_eq_of_lt hlt, hq_mod]
      rw [hT'_eq, Finset.mem_image]
      refine ⟨(t % m, t / m), Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr ht_div⟩, ?_⟩
      rw [hq_eq, Nat.mod_add_div]
  -- Now prove `order_cond` preservation for `v ∈ D_low`!
  refine ⟨hT'_lc, hlt_iff, fun D_low hcond v hv t ht t' ht' b₀ hb₀ heq_mk => ?_⟩
  rw [hT'_eq, Finset.mem_image] at ht ht'
  obtain ⟨⟨u, s⟩, hus, rfl⟩ := ht
  obtain ⟨⟨u', s'⟩, hus', rfl⟩ := ht'
  rw [Finset.mem_product, Finset.mem_range] at hus hus'
  have hu_lt : u < m := by obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hus.1; exact Nat.mod_lt y hm
  have hu'_lt : u' < m := by obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hus'.1; exact Nat.mod_lt y hm
  have hb₀_lt : b₀ < m := hIJ.lt_of_mem_right hm hb₀
  have heq_m : (u + v) % m = (u' + b₀) % m := by
    have h1 := congrArg (· % m) heq_mk
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m k'), Nat.mod_mod_of_dvd _ (dvd_mul_right m k'),
      show u + m * q_min u s + v = (u + v) + m * q_min u s by ring,
      show u' + m * q_min u' s' + b₀ = (u' + b₀) + m * q_min u' s' by ring,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
    exact h1
  have hm_dvd_diff : ((m : ℤ) ∣ (u : ℤ) + (v : ℤ) - ((u' : ℤ) + (b₀ : ℤ))) := by
    have hmod_z : ((u + v : ℕ) : ℤ) % (m : ℤ) = ((u' + b₀ : ℕ) : ℤ) % (m : ℤ) := by
      exact_mod_cast heq_m
    push_cast at hmod_z
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_z)
  obtain ⟨w_z, hw_z⟩ := hm_dvd_diff
  have hshift_U : ∀ t₀ ∈ T, t₀ % m = u →
      ∃ t₁ ∈ T, t₁ % m = u' ∧
        ((t₁ / m : ℤ) ≤ (t₀ / m : ℤ) + w_z) ∧
        (((t₀ / m : ℤ) + w_z) % (r : ℤ) = (t₁ / m : ℤ) % (r : ℤ)) := by
    intro t₀ ht₀ ht₀_u
    obtain ⟨⟨b₁, t₁⟩, ⟨hb₁J, ht₁T, hmod_mr⟩, _⟩ :=
      hT.comm.existsUnique_add_mod hmr ((t₀ + v) % (m * r)) (Nat.mod_lt _ hmr)
    dsimp only at hb₁J ht₁T hmod_mr
    rw [add_comm] at hmod_mr
    have hm_t1 : (t₁ % m + b₁) % m = (u' + b₀) % m := by
      have h1 := congrArg (· % m) hmod_mr
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m r),
        Nat.mod_mod_of_dvd _ (dvd_mul_right m r)] at h1
      calc (t₁ % m + b₁) % m = (t₁ + b₁) % m := by
            rw [Nat.add_mod (t₁ % m) b₁ m, Nat.mod_mod, ← Nat.add_mod]
        _ = (t₀ + v) % m := h1
        _ = (u + v) % m := by
            rw [Nat.add_mod t₀ v m, ht₀_u, Nat.add_mod u v m, Nat.mod_eq_of_lt hu_lt]
        _ = (u' + b₀) % m := heq_m
    have ht₁_memR : t₁ % m ∈ R := Finset.mem_image_of_mem _ ht₁T
    have hpair := hR_lc.2 (t₁ % m) ht₁_memR b₁ hb₁J u' hus'.1 b₀ hb₀ hm_t1
    have ht₁_u' : t₁ % m = u' := hpair.1
    have hb₁_eq : b₁ = b₀ := hpair.2
    rw [hb₁_eq] at hmod_mr
    have hle_tv : t₁ + b₀ ≤ t₀ + v := hcond v hv t₀ ht₀ t₁ ht₁T b₀ hb₀ hmod_mr.symm
    have hdiv0 : (t₀ : ℤ) = (u : ℤ) + (m : ℤ) * (t₀ / m : ℤ) := by
      have h0 : t₀ = u + m * (t₀ / m) := by
        rw [← ht₀_u]; exact (Nat.mod_add_div t₀ m).symm
      exact_mod_cast h0
    have hdiv1 : (t₁ : ℤ) = (u' : ℤ) + (m : ℤ) * (t₁ / m : ℤ) := by
      have h1 : t₁ = u' + m * (t₁ / m) := by
        rw [← ht₁_u']; exact (Nat.mod_add_div t₁ m).symm
      exact_mod_cast h1
    have hdiff_eq : (t₀ : ℤ) + (v : ℤ) - ((t₁ : ℤ) + (b₀ : ℤ)) =
        (m : ℤ) * ((t₀ / m : ℤ) + w_z - (t₁ / m : ℤ)) := by
      linarith [hw_z, hdiv0, hdiv1]
    have hmr_dvd : ((m * r : ℕ) : ℤ) ∣ (t₀ : ℤ) + (v : ℤ) - ((t₁ : ℤ) + (b₀ : ℤ)) := by
      have hmod_z : ((t₁ + b₀ : ℕ) : ℤ) % ((m * r : ℕ) : ℤ) =
          ((t₀ + v : ℕ) : ℤ) % ((m * r : ℕ) : ℤ) := by
        exact_mod_cast hmod_mr
      push_cast at hmod_z
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_z.symm)
    rw [hdiff_eq, Nat.cast_mul] at hmr_dvd
    have hr_dvd : (r : ℤ) ∣ ((t₀ / m : ℤ) + w_z - (t₁ / m : ℤ)) :=
      (mul_dvd_mul_iff_left (by positivity : (m : ℤ) ≠ 0)).mp hmr_dvd
    have hm_pos_z : (0 : ℤ) < m := by positivity
    have hmul_nonneg : 0 ≤ (m : ℤ) * ((t₀ / m : ℤ) + w_z - (t₁ / m : ℤ)) := by
      rw [← hdiff_eq]
      exact_mod_cast (by omega : 0 ≤ (t₀ + v : ℤ) - (t₁ + b₀ : ℤ))
    have hle_z : (t₁ / m : ℤ) ≤ (t₀ / m : ℤ) + w_z := by
      have : 0 ≤ (t₀ / m : ℤ) + w_z - (t₁ / m : ℤ) :=
        nonneg_of_mul_nonneg_right hmul_nonneg hm_pos_z
      omega
    have hmod_r_z : ((t₀ / m : ℤ) + w_z) % (r : ℤ) = (t₁ / m : ℤ) % (r : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hr_dvd)
    exact ⟨t₁, ht₁T, ht₁_u', hle_z, hmod_r_z⟩
  have hspec_u := (Finset.mem_filter.mp (hq_min_spec u hus.1 s hus.2).1).2
  obtain ⟨hq_mod_s, t₀, ht₀T, ht₀_u, c, hc_le, htc_le, htc_mod, hc_mod⟩ := hspec_u
  obtain ⟨t₁, ht₁T, ht₁_u', ht₁_le_z, ht₁_mod_z⟩ := hshift_U t₀ ht₀T ht₀_u
  have hmk_dvd : ((m * k' : ℕ) : ℤ) ∣
      ((u + m * q_min u s + v : ℕ) : ℤ) - ((u' + m * q_min u' s' + b₀ : ℕ) : ℤ) := by
    have hmod_z : ((u + m * q_min u s + v : ℕ) : ℤ) % ((m * k' : ℕ) : ℤ) =
        ((u' + m * q_min u' s' + b₀ : ℕ) : ℤ) % ((m * k' : ℕ) : ℤ) := by
      exact_mod_cast heq_mk
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_z)
  have hdiff_q : ((u + m * q_min u s + v : ℕ) : ℤ) - ((u' + m * q_min u' s' + b₀ : ℕ) : ℤ) =
      (m : ℤ) * ((q_min u s : ℤ) + w_z - (q_min u' s' : ℤ)) := by
    push_cast
    linarith [hw_z]
  rw [hdiff_q, Nat.cast_mul] at hmk_dvd
  have hk_dvd : (k' : ℤ) ∣ ((q_min u s : ℤ) + w_z - (q_min u' s' : ℤ)) :=
    (mul_dvd_mul_iff_left (by positivity : (m : ℤ) ≠ 0)).mp hmk_dvd
  let q_z : ℤ := (q_min u s : ℤ) + w_z
  let c_z : ℤ := (c : ℤ) + w_z
  have hc_nonneg : 0 ≤ c_z := by
    have h1 : (0 : ℤ) ≤ (t₁ / m : ℤ) := Int.natCast_nonneg _
    have h2 : (t₀ / m : ℤ) ≤ (c : ℤ) := by exact_mod_cast htc_le
    dsimp [c_z]; linarith
  have hq_nonneg : 0 ≤ q_z := by
    have h1 : (c : ℤ) ≤ (q_min u s : ℤ) := by exact_mod_cast hc_le
    dsimp [q_z, c_z] at *; linarith
  let q_nat : ℕ := q_z.toNat
  let c_nat : ℕ := c_z.toNat
  have hq_cast : (q_nat : ℤ) = q_z := Int.toNat_of_nonneg hq_nonneg
  have hc_cast : (c_nat : ℤ) = c_z := Int.toNat_of_nonneg hc_nonneg
  have hc_le_q : c_nat ≤ q_nat := by
    have : (c : ℤ) ≤ (q_min u s : ℤ) := by exact_mod_cast hc_le
    omega
  have ht₁_le_c : t₁ / m ≤ c_nat := by
    have : (t₀ / m : ℤ) ≤ (c : ℤ) := by exact_mod_cast htc_le
    omega
  have ht₁_mod_c : (t₁ / m) % r = c_nat % r := by
    have h1 : ((t₀ / m : ℤ) % (r : ℤ)) = ((c : ℤ) % (r : ℤ)) := by exact_mod_cast htc_mod
    have h2 : ((c_nat : ℤ) % (r : ℤ)) = ((t₁ / m : ℤ) % (r : ℤ)) := by
      rw [hc_cast]
      dsimp [c_z]
      have hdvd : (r : ℤ) ∣ ((t₀ / m : ℤ) + w_z - (t₁ / m : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ht₁_mod_z)
      have hcd : (r : ℤ) ∣ ((c : ℤ) - (t₀ / m : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1.symm)
      have hsum : (r : ℤ) ∣ ((c : ℤ) + w_z - (t₁ / m : ℤ)) := by
        have heq : (c : ℤ) + w_z - (t₁ / m : ℤ) =
            ((t₀ / m : ℤ) + w_z - (t₁ / m : ℤ)) + ((c : ℤ) - (t₀ / m : ℤ)) := by ring
        rw [heq]
        exact hdvd.add hcd
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsum)
    exact_mod_cast h2.symm
  have hq'_mod : q_min u' s' % k' = s' := (Finset.mem_filter.mp (hq_min_spec u' hus'.1 s' hus'.2).1).2.1
  have hq_nat_mod : q_nat % k' = s' := by
    have h1 : (q_nat : ℤ) % (k' : ℤ) = (q_min u' s' : ℤ) % (k' : ℤ) := by
      rw [hq_cast]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hk_dvd)
    have h2 : ((q_min u' s' : ℕ) : ℤ) % (k' : ℤ) = (s' : ℤ) := by
      exact_mod_cast hq'_mod
    exact_mod_cast (h1.trans h2)
  have hc_nat_mod : c_nat % k' = s' := by
    have h1 : ((q_min u s : ℕ) : ℤ) % (k' : ℤ) = ((c : ℕ) : ℤ) % (k' : ℤ) := by
      exact_mod_cast (hq_mod_s.trans hc_mod.symm)
    have h2 : (c_nat : ℤ) % (k' : ℤ) = (q_nat : ℤ) % (k' : ℤ) := by
      rw [hc_cast, hq_cast]
      dsimp [c_z, q_z]
      have hdvd : (k' : ℤ) ∣ ((q_min u s : ℤ) - (c : ℤ)) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
      have heq : (c : ℤ) + w_z - ((q_min u s : ℤ) + w_z) = -((q_min u s : ℤ) - (c : ℤ)) := by ring
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd (by rw [heq]; exact hdvd.neg_right))
    have h3 : c_nat % k' = q_nat % k' := by exact_mod_cast h2
    exact h3.trans hq_nat_mod
  have hq'_le_q : q_min u' s' ≤ q_nat := by
    by_cases hlt : q_nat < B + k' + 1
    · have hmem : q_nat ∈ cands u' s' :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hq_nat_mod,
          t₁, ht₁T, ht₁_u', c_nat, hc_le_q, ht₁_le_c, ht₁_mod_c, hc_nat_mod⟩
      have hne : (cands u' s').Nonempty := ⟨q_nat, hmem⟩
      dsimp only [q_min]; rw [dite_eq_left hne]
      exact Finset.min'_le _ _ hmem
    · have hq'_lt := (hq_min_spec u' hus'.1 s' hus'.2).2
      omega
  have hfinal_z : ((u' + m * q_min u' s' + b₀ : ℕ) : ℤ) ≤ ((u + m * q_min u s + v : ℕ) : ℤ) := by
    have hq_z_le : (q_min u' s' : ℤ) ≤ (q_min u s : ℤ) + w_z := by omega
    have hm_nonneg : (0 : ℤ) ≤ m := by positivity
    have hmul_le : (m : ℤ) * (q_min u' s' : ℤ) ≤ (m : ℤ) * ((q_min u s : ℤ) + w_z) :=
      mul_le_mul_of_nonneg_left hq_z_le hm_nonneg
    push_cast
    linarith [hw_z, hmul_le]
  exact_mod_cast hfinal_z

end LiftedComplementTransport

section UnaryRightTransport

open Polynomial

private lemma coeff_finset_sum_X_pow_to' (S : Finset ℕ) (k : ℕ) :
    (S.sum fun i => (X : ℤ[X]) ^ i).coeff k = if k ∈ S then 1 else 0 :=
  coeff_finset_sum_X_pow_to S k

private lemma poly_coeff_mul_range_to (f g : ℤ[X]) (n : ℕ) :
    (f * g).coeff n = ∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]

private lemma nonALayer_coeff_eq_self {A : Type*} [DecidableEq A] (a : A) (F : FPS A ℤ)
    {r : ℕ} {w : List A} (hw : nonACount a w = r) :
    (nonALayer a F r).coeff w = F.coeff w := by
  rw [nonALayer_coeff, ite_eq_left hw]

private lemma coeff_nonALayer_B_nonALayer0 {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    (P_fps Q_fps : FPS A ℤ) {d : ℕ} {u_pref : List A} (hu : nonACount a u_pref = d)
    {δ : A} (hδ : δ ≠ a) (j : ℕ) :
    (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff
        (u_pref ++ [δ] ++ List.replicate j a) =
      P_fps.coeff u_pref * Q_fps.coeff (List.replicate j a) := by
  let w := u_pref ++ [δ] ++ List.replicate j a
  have hw_len : w.length = u_pref.length + 1 + j := by dsimp [w]; simp; omega
  let L : ℕ := u_pref.length + 1
  have hL_le : L ≤ w.length := by dsimp [L]; omega
  have htakeL : w.take L = u_pref ++ [δ] := by
    dsimp [w, L]
    rw [List.take_append_of_le_length (by simp)]
    simp
  have hdropL : w.drop L = List.replicate j a := by
    dsimp [w, L]
    rw [List.drop_append_of_le_length (by simp)]
    simp
  rw [mul_coeff]
  have hsingle : (∑ p : Fin (w.length + 1),
      (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take p) *
        (nonALayer a Q_fps 0).coeff (w.drop p)) =
      (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take L) *
        (nonALayer a Q_fps 0).coeff (w.drop L) := by
    refine Finset.sum_eq_single (⟨L, Nat.lt_succ_of_le hL_le⟩ : Fin (w.length + 1)) ?_
      (fun h => absurd (Finset.mem_univ _) h)
    rintro ⟨pv, hpv⟩ _ hp
    by_cases hQ : (nonALayer a Q_fps 0).coeff (w.drop pv) = 0
    · rw [hQ, mul_zero]
    · have hQ_b : nonACount a (w.drop pv) = 0 := by
        by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
      refine mul_eq_zero_of_left ?_ _
      rw [mul_coeff]
      refine Finset.sum_eq_zero fun ⟨qv, hqv⟩ _ => ?_
      by_cases hP : (nonALayer a P_fps d).coeff ((w.take pv).take qv) = 0
      · rw [hP, zero_mul]
      · have hP_b : nonACount a ((w.take pv).take qv) = d := by
          by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
        by_cases hlen1 : ((w.take pv).drop qv).length = 1
        · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen1
          by_cases hca : c = a
          · subst hca; rw [hc]; simp
          · exfalso
            have hpv_ne : pv ≠ L := fun h => hp (Fin.ext h)
            rcases lt_or_gt_of_ne hpv_ne with hpv_lt | hpv_gt
            · have hle_u : pv ≤ u_pref.length := by dsimp [L] at hpv_lt; omega
              have hdrop_u : w.drop pv = u_pref.drop pv ++ [δ] ++ List.replicate j a := by
                dsimp [w]
                rw [List.drop_append_of_le_length (by simp; omega), List.drop_append_of_le_length hle_u]
              have hnc : nonACount a (w.drop pv) = nonACount a (u_pref.drop pv) + 1 := by
                rw [hdrop_u, nonACount_append, nonACount_append, nonACount_singleton_of_ne hδ,
                  nonACount_replicate_self, add_zero]
              omega
            · have hL_lt_pv : L < pv := hpv_gt
              have hle_pv : pv ≤ w.length := Nat.lt_succ_iff.mp hpv
              have hq_len : qv + 1 = pv := by
                rw [List.length_drop, List.length_take, Nat.min_eq_left hle_pv] at hlen1
                omega
              have hL_le_qv : L ≤ qv := by omega
              have hpref_take : ((w.take pv).take qv) = (u_pref ++ [δ]) ++ (w.take qv).drop L := by
                have htake_qv : (w.take pv).take qv = w.take qv := by
                  rw [List.take_take, Nat.min_eq_left (by omega)]
                rw [htake_qv]
                have htake_eq : w.take L = (w.take qv).take L := by
                  rw [List.take_take, Nat.min_eq_left hL_le_qv]
                conv_lhs => rw [← List.take_append_drop L (w.take qv), ← htake_eq, htakeL]
              have hnc : nonACount a ((w.take pv).take qv) =
                  d + 1 + nonACount a ((w.take qv).drop L) := by
                rw [hpref_take, nonACount_append, nonACount_append, hu, nonACount_singleton_of_ne hδ]
              omega
        · have hne_a : (w.take pv).drop qv ≠ [a] := fun h => hlen1 (by rw [h]; simp)
          rw [sub_coeff, FPS.alpha_coeff, ite_eq_right hlen1, FPS.single_coeff_of_ne hne_a,
            sub_zero, mul_zero]
  rw [hsingle, htakeL, hdropL, nonALayer_coeff, ite_eq_left (nonACount_replicate_self a j)]
  rw [mul_coeff]
  have hu_le : u_pref.length ≤ (u_pref ++ [δ]).length := by simp
  have hsingle2 : (∑ q : Fin ((u_pref ++ [δ]).length + 1),
      (nonALayer a P_fps d).coeff ((u_pref ++ [δ]).take q) *
        ((FPS.alpha A : FPS A ℤ) - FPS.single [a] (1 : ℤ)).coeff ((u_pref ++ [δ]).drop q)) =
      (nonALayer a P_fps d).coeff u_pref *
        ((FPS.alpha A : FPS A ℤ) - FPS.single [a] (1 : ℤ)).coeff [δ] := by
    refine Eq.trans (Finset.sum_eq_single (⟨u_pref.length, Nat.lt_succ_of_le hu_le⟩ :
        Fin ((u_pref ++ [δ]).length + 1)) ?_ (fun h => absurd (Finset.mem_univ _) h)) ?_
    · rintro ⟨qv, hqv⟩ _ hq
      have hlen1 : ((u_pref ++ [δ]).drop qv).length = 1 ∨
          ((u_pref ++ [δ]).drop qv).length ≠ 1 := em _
      rcases hlen1 with h1 | hne1
      · exfalso
        rw [List.length_drop, List.length_append, List.length_singleton] at h1
        apply hq; apply Fin.ext; dsimp; omega
      · have hne_a : (u_pref ++ [δ]).drop qv ≠ [a] := fun h => hne1 (by rw [h]; simp)
        rw [sub_coeff, FPS.alpha_coeff, ite_eq_right hne1, FPS.single_coeff_of_ne hne_a,
          sub_zero, mul_zero]
    · simp only [List.take_left, List.drop_left]
  rw [hsingle2, nonALayer_coeff, ite_eq_left hu, sub_coeff, FPS.alpha_coeff,
    FPS.single_coeff_of_ne (fun h => hδ (List.cons.inj h).1)]
  simp

private lemma coeff_nonALayer_singleA_sub_one_nonALayer0 {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (P_fps Q_fps : FPS A ℤ) {d : ℕ} {u_pref : List A} (hu : nonACount a u_pref = d)
    {δ : A} (hδ : δ ≠ a) (j : ℕ) (rowPoly : ℤ[X]) (Q₀ : Finset ℕ)
    (hrow : ∀ k ≤ j, rowPoly.coeff k = P_fps.coeff (u_pref ++ [δ] ++ List.replicate k a))
    (hQ₀ : ∀ m ≤ j, Q_fps.coeff (List.replicate m a) = if m ∈ Q₀ then 1 else 0) :
    (nonALayer a P_fps (d + 1) * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff
        (u_pref ++ [δ] ++ List.replicate j a) =
      ((X - 1 : ℤ[X]) * rowPoly * (Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j := by
  let w := u_pref ++ [δ] ++ List.replicate j a
  let L : ℕ := u_pref.length + 1
  have hw_len : w.length = L + j := by dsimp [w, L]; simp; omega
  have hsplit_fps : nonALayer a P_fps (d + 1) * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 =
      nonALayer a P_fps (d + 1) * (FPS.single [a] 1 * nonALayer a Q_fps 0) -
      nonALayer a P_fps (d + 1) * nonALayer a Q_fps 0 := by
    rw [mul_sub, mul_one, sub_mul, mul_assoc]
  have hsplit_poly : (X - 1 : ℤ[X]) * rowPoly * (Q₀.sum fun q => (X : ℤ[X]) ^ q) =
      X * (rowPoly * (Q₀.sum fun q => (X : ℤ[X]) ^ q)) -
      rowPoly * (Q₀.sum fun q => (X : ℤ[X]) ^ q) := by ring
  rw [hsplit_fps, sub_coeff, hsplit_poly, Polynomial.coeff_sub]
  have hP0_sum : (nonALayer a P_fps (d + 1) * nonALayer a Q_fps 0).coeff w =
      (rowPoly * (Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j := by
    rw [mul_coeff]
    have hsum_range : (∑ p : Fin (w.length + 1),
        (nonALayer a P_fps (d + 1)).coeff (w.take p) * (nonALayer a Q_fps 0).coeff (w.drop p)) =
      ∑ p ∈ Finset.range (w.length + 1),
        (nonALayer a P_fps (d + 1)).coeff (w.take p) * (nonALayer a Q_fps 0).coeff (w.drop p) :=
      Fin.sum_univ_eq_sum_range
        (fun p => (nonALayer a P_fps (d + 1)).coeff (w.take p) *
          (nonALayer a Q_fps 0).coeff (w.drop p))
        (w.length + 1)
    rw [hsum_range, hw_len]
    let S : Finset ℕ := (Finset.range (j + 1)).image (fun k => L + k)
    have hsub : S ⊆ Finset.range (L + j + 1) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢; omega
    rw [← Finset.sum_subset hsub (fun p hp hnot => by
      rw [Finset.mem_range] at hp
      have hle : p ≤ u_pref.length := by
        by_contra hgt; apply hnot
        exact Finset.mem_image.mpr ⟨p - L, Finset.mem_range.mpr (by dsimp [L] at *; omega), by dsimp [L]; omega⟩
      have htake_le : nonACount a (w.take p) ≤ nonACount a u_pref := by
        have h1 : (w.take p) = u_pref.take p := by
          dsimp [w]; rw [List.append_assoc, List.take_append_of_le_length hle]
        rw [h1]
        have h2 : nonACount a (u_pref.take p) + nonACount a (u_pref.drop p) = nonACount a u_pref := by
          rw [← nonACount_append, List.take_append_drop]
        omega
      rw [nonALayer_coeff, ite_eq_right (by omega), zero_mul])]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega), poly_coeff_mul_range_to]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkj : k ≤ j := by omega
    have htake : w.take (L + k) = u_pref ++ [δ] ++ List.replicate k a := by
      dsimp [w, L]
      have h1 : (u_pref ++ [δ]).length = u_pref.length + 1 := by simp
      rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
        Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hkj]
    have hdrop : w.drop (L + k) = List.replicate (j - k) a := by
      dsimp [w, L]
      have h1 : (u_pref ++ [δ]).length = u_pref.length + 1 := by simp
      rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
        h1, Nat.add_sub_cancel_left, List.drop_replicate]
    rw [htake, hdrop, nonALayer_coeff, ite_eq_left (by simp [hu, hδ]),
      nonALayer_coeff, ite_eq_left (nonACount_replicate_self a (j - k)),
      ← hrow k hkj, hQ₀ (j - k) (by omega), coeff_finset_sum_X_pow_to']
  have hP1_sum : (nonALayer a P_fps (d + 1) * (FPS.single [a] 1 * nonALayer a Q_fps 0)).coeff w =
      (X * (rowPoly * (Q₀.sum fun q => (X : ℤ[X]) ^ q))).coeff j := by
    rw [mul_coeff]
    have hsum_range : (∑ p : Fin (w.length + 1),
        (nonALayer a P_fps (d + 1)).coeff (w.take p) *
          (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 0).coeff (w.drop p)) =
      ∑ p ∈ Finset.range (w.length + 1),
        (nonALayer a P_fps (d + 1)).coeff (w.take p) *
          (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 0).coeff (w.drop p) :=
      Fin.sum_univ_eq_sum_range
        (fun p => (nonALayer a P_fps (d + 1)).coeff (w.take p) *
          (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 0).coeff (w.drop p))
        (w.length + 1)
    rw [hsum_range, hw_len]
    let S : Finset ℕ := (Finset.range (j + 1)).image (fun k => L + k)
    have hsub : S ⊆ Finset.range (L + j + 1) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢; omega
    rw [← Finset.sum_subset hsub (fun p hp hnot => by
      rw [Finset.mem_range] at hp
      have hle : p ≤ u_pref.length := by
        by_contra hgt; apply hnot
        exact Finset.mem_image.mpr ⟨p - L, Finset.mem_range.mpr (by dsimp [L] at *; omega), by dsimp [L]; omega⟩
      have htake_le : nonACount a (w.take p) ≤ nonACount a u_pref := by
        have h1 : (w.take p) = u_pref.take p := by
          dsimp [w]; rw [List.append_assoc, List.take_append_of_le_length hle]
        rw [h1]
        have h2 : nonACount a (u_pref.take p) + nonACount a (u_pref.drop p) = nonACount a u_pref := by
          rw [← nonACount_append, List.take_append_drop]
        omega
      rw [nonALayer_coeff, ite_eq_right (by omega), zero_mul])]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega), Finset.sum_range_succ]
    have hlast : (nonALayer a P_fps (d + 1)).coeff (w.take (L + j)) *
        (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 0).coeff (w.drop (L + j)) = 0 := by
      have hdrop : w.drop (L + j) = [] := by
        dsimp [w, L]; rw [List.drop_of_length_le (by simp; omega)]
      rw [hdrop, FPS.single_singleton_mul_nil, mul_zero]
    rw [hlast, add_zero]
    cases j with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Polynomial.coeff_X_mul_zero]
    | succ j' =>
      rw [Polynomial.coeff_X_mul, poly_coeff_mul_range_to]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hkj : k ≤ j' + 1 := by omega
      have htake : w.take (L + k) = u_pref ++ [δ] ++ List.replicate k a := by
        dsimp [w, L]
        have h1 : (u_pref ++ [δ]).length = u_pref.length + 1 := by simp
        rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
          Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hkj]
      have hdrop : w.drop (L + k) = List.replicate (j' + 1 - k) a := by
        dsimp [w, L]
        have h1 : (u_pref ++ [δ]).length = u_pref.length + 1 := by simp
        rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
          h1, Nat.add_sub_cancel_left, List.drop_replicate]
      have hsub1 : j' + 1 - k = (j' - k) + 1 := by omega
      rw [htake, hdrop, hsub1, List.replicate_succ, FPS.single_singleton_mul_cons, ite_eq_left rfl,
        nonALayer_coeff, ite_eq_left (by simp [hu, hδ]), nonALayer_coeff,
        ite_eq_left (nonACount_replicate_self a (j' - k)), one_mul,
        ← hrow k hkj, hQ₀ (j' - k) (by omega), coeff_finset_sum_X_pow_to']
  rw [hP0_sum, hP1_sum]

/-- Right-side unary completion data (`deg Q = 0`, `deg P ≤ 2`).
    Stores `(order, P₀, Q₀)` with `IsIntervalFact order P₀ Q₀`,
    first-layer lifted complements `Y₁ β i` of `P₀` (valid for `β ≠ a`, `i ∈ P₀`),
    and second-layer lifted complements `Y₂ β γ i k` of `P₀` (valid for `β ≠ a`, `γ ≠ a`,
    `i ∈ P₀`, `k ∈ P₁_row i β`, canonical `Y₂ β γ i k = Q₀` for `k ≥ Y₂_cutoff`). -/
structure UnaryRightData (A : Type*) [DecidableEq A] (a : A) where
  order : ℕ
  horder_pos : 1 ≤ order
  P₀ : Finset ℕ
  Q₀ : Finset ℕ
  interval_fact : IsIntervalFact order P₀ Q₀
  Y₁ : A → ℕ → Finset ℕ
  Y₁_comp : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ P₀ → IsLiftedComplement order P₀ (Y₁ β i)
  Y₂ : A → A → ℕ → ℕ → Finset ℕ
  Y₂_comp : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ}, i ∈ P₀ →
    k ∈ quotientSupport order P₀ (Y₁ β i) → IsLiftedComplement order P₀ (Y₂ β γ i k)
  Y₂_cutoff : ℕ
  Y₂_canonical : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ}, i ∈ P₀ →
    Y₂_cutoff ≤ k → k ∈ quotientSupport order P₀ (Y₁ β i) → Y₂ β γ i k = Q₀

namespace UnaryRightData

variable {A : Type*} [DecidableEq A] {a : A} (u : UnaryRightData A a)

/-- First-layer quotient row `P₁_row i β = {k | a^i β a^k ∈ P}` (empty outside `P₀` or at `a`). -/
def P₁_row (i : ℕ) (β : A) : Finset ℕ :=
  if i ∈ u.P₀ ∧ β ≠ a then quotientSupport u.order u.P₀ (u.Y₁ β i) else ∅

/-- Second-layer quotient row `P₂_row i k β γ = {m | a^i β a^k γ a^m ∈ P}`. -/
def P₂_row (i k : ℕ) (β γ : A) : Finset ℕ :=
  if k ∈ u.P₁_row i β ∧ γ ≠ a then quotientSupport u.order u.P₀ (u.Y₂ β γ i k) else ∅

/-- Cap-2 condition: no 2-marker words in `P` (every `Y₂` entry is canonical `Q₀`). -/
def isCap2 : Prop :=
  ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ}, i ∈ u.P₀ →
    k ∈ quotientSupport u.order u.P₀ (u.Y₁ β i) → u.Y₂ β γ i k = u.Q₀

lemma mem_P₁_row_iff {i : ℕ} {β : A} (hβ : β ≠ a) (k : ℕ) :
    k ∈ u.P₁_row i β ↔ i ∈ u.P₀ ∧ k ∈ quotientSupport u.order u.P₀ (u.Y₁ β i) := by
  by_cases hi : i ∈ u.P₀
  · simp [P₁_row, hi, hβ]
  · simp [P₁_row, hi]

lemma mem_P₂_row_iff {i k : ℕ} {β γ : A} (_hβ : β ≠ a) (hγ : γ ≠ a) (m : ℕ) :
    m ∈ u.P₂_row i k β γ ↔
      k ∈ u.P₁_row i β ∧ m ∈ quotientSupport u.order u.P₀ (u.Y₂ β γ i k) := by
  by_cases hk : k ∈ u.P₁_row i β
  · simp [P₂_row, hk, hγ]
  · simp [P₂_row, hk]

lemma P₂_row_eq_empty_of_isCap2 (hcap2 : u.isCap2) {i k : ℕ} {β γ : A}
    (hβ : β ≠ a) (hγ : γ ≠ a) : u.P₂_row i k β γ = ∅ := by
  ext m
  simp only [Finset.notMem_empty, iff_false]
  rw [u.mem_P₂_row_iff hβ hγ m, u.mem_P₁_row_iff hβ k]
  rintro ⟨⟨hi, hk⟩, hm⟩
  rw [hcap2 hβ hγ hi hk] at hm
  rw [mem_quotientSupport_iff u.horder_pos (IsLiftedComplement.of_isIntervalFact u.horder_pos u.interval_fact) m] at hm
  rcases hm with ⟨q, hq, p, hp, hmod, hlt⟩
  have hsum_lt : q + p < u.order := by rw [add_comm]; exact u.interval_fact.sum_lt hp hq
  have hm_lt : m < u.order := lt_trans hlt hsum_lt
  rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hm_lt] at hmod
  omega

lemma P₂_row_eq_empty_of_cutoff {i k : ℕ} {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a)
    (hk : u.Y₂_cutoff ≤ k) : u.P₂_row i k β γ = ∅ := by
  ext m
  simp only [Finset.notMem_empty, iff_false]
  rw [u.mem_P₂_row_iff hβ hγ m, u.mem_P₁_row_iff hβ k]
  rintro ⟨⟨hi, hkq⟩, hm⟩
  rw [u.Y₂_canonical hβ hγ hi hk hkq] at hm
  rw [mem_quotientSupport_iff u.horder_pos (IsLiftedComplement.of_isIntervalFact u.horder_pos u.interval_fact) m] at hm
  rcases hm with ⟨q, hq, p, hp, hmod, hlt⟩
  have hsum_lt : q + p < u.order := by rw [add_comm]; exact u.interval_fact.sum_lt hp hq
  have hm_lt : m < u.order := lt_trans hlt hsum_lt
  rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hm_lt] at hmod
  omega

/-- Membership predicate of the maximal code induced by `UnaryRightData`. -/
def memWord (w : List A) : Prop :=
  match nonACount a w with
  | 0 => w = List.replicate u.order a
  | 1 => ∃ (i : ℕ) (β : A) (j : ℕ),
      β ≠ a ∧ w = List.replicate i a ++ [β] ++ List.replicate j a ∧ i ∈ u.P₀ ∧ j ∈ u.Y₁ β i
  | 2 => ∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (j : ℕ),
      β ≠ a ∧ γ ≠ a ∧
      w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∧
      k ∈ u.P₁_row i β ∧ j ∈ u.Y₂ β γ i k
  | 3 => ∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (m : ℕ) (δ : A) (j : ℕ),
      β ≠ a ∧ γ ≠ a ∧ δ ≠ a ∧
      w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
        List.replicate m a ++ [δ] ++ List.replicate j a ∧
      m ∈ u.P₂_row i k β γ ∧ j ∈ u.Q₀
  | _ + 4 => False

/-- Explicit left factor finset `P` built from `UnaryRightData`. -/
noncomputable def toPFinset [Fintype A] : Finset (List A) :=
  (u.P₀.image fun i => List.replicate i a) ∪
    (((Finset.univ.erase a ×ˢ u.P₀).biUnion fun p =>
      (u.P₁_row p.2 p.1).image fun k => List.replicate p.2 a ++ [p.1] ++ List.replicate k a) ∪
    ((Finset.univ.erase a ×ˢ Finset.univ.erase a ×ˢ u.P₀).biUnion fun p =>
      (u.P₁_row p.2.2 p.1).biUnion fun k =>
        (u.P₂_row p.2.2 k p.1 p.2.1).image fun m =>
          List.replicate p.2.2 a ++ [p.1] ++ List.replicate k a ++ [p.2.1] ++ List.replicate m a))

/-- Explicit right factor finset `Q` built from `UnaryRightData`. -/
noncomputable def toQFinset : Finset (List A) :=
  u.Q₀.image fun j => List.replicate j a

private lemma mem_toQFinset_iff (v : List A) :
    v ∈ u.toQFinset ↔ ∃ j ∈ u.Q₀, v = List.replicate j a := by
  simp [toQFinset, eq_comm]

private lemma toQFinset_replicate_iff (j : ℕ) :
    List.replicate j a ∈ u.toQFinset ↔ j ∈ u.Q₀ := by
  rw [u.mem_toQFinset_iff]
  constructor
  · rintro ⟨j', hj', heq⟩
    have hl := congrArg List.length heq
    simp at hl
    rwa [hl]
  · intro hj; exact ⟨j, hj, rfl⟩

private lemma mem_toPFinset_iff [Fintype A] (x : List A) :
    x ∈ u.toPFinset ↔
      (∃ i ∈ u.P₀, x = List.replicate i a) ∨
      (∃ (i : ℕ) (β : A) (k : ℕ), β ≠ a ∧ k ∈ u.P₁_row i β ∧
        x = List.replicate i a ++ [β] ++ List.replicate k a) ∨
      (∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (m : ℕ), β ≠ a ∧ γ ≠ a ∧ m ∈ u.P₂_row i k β γ ∧
        x = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a) := by
  classical
  simp only [toPFinset, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro (⟨i, hi, rfl⟩ | (⟨β, i, ⟨hβ, _⟩, k, hk, rfl⟩ | ⟨β, γ, i, ⟨hβ, hγ, _⟩, k, _, m, hm, rfl⟩))
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, β, k, hβ, hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, β, k, γ, m, hβ, hγ, hm, rfl⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, β, k, hβ, hk, rfl⟩ | ⟨i, β, k, γ, m, hβ, hγ, hm, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · have hi : i ∈ u.P₀ := by
        by_contra hnot; simp [P₁_row, hnot] at hk
      exact Or.inr (Or.inl ⟨β, i, ⟨hβ, hi⟩, k, hk, rfl⟩)
    · have hk : k ∈ u.P₁_row i β := by
        by_contra hnot; simp [P₂_row, hnot] at hm
      have hi : i ∈ u.P₀ := by
        by_contra hnot; simp [P₁_row, hnot] at hk
      exact Or.inr (Or.inr ⟨β, γ, i, ⟨hβ, hγ, hi⟩, k, hk, m, hm, rfl⟩)

private lemma toPFinset_replicate_iff [Fintype A] (i : ℕ) :
    List.replicate i a ∈ u.toPFinset ↔ i ∈ u.P₀ := by
  rw [u.mem_toPFinset_iff]
  constructor
  · rintro (⟨i', hi', heq⟩ | ⟨_, β, _, hβ, _, heq⟩ | ⟨_, β, _, _, _, hβ, _, _, heq⟩)
    · have hl := congrArg List.length heq; simp at hl; rwa [hl]
    · exfalso; have hm : β ∈ List.replicate i a := by rw [heq]; simp
      exact hβ (List.mem_replicate.mp hm).2
    · exfalso; have hm : β ∈ List.replicate i a := by rw [heq]; simp
      exact hβ (List.mem_replicate.mp hm).2
  · intro hi; exact Or.inl ⟨i, hi, rfl⟩

private lemma toPFinset_mixed1_iff [Fintype A] {i : ℕ} {β : A} (hβ : β ≠ a) (k : ℕ) :
    List.replicate i a ++ [β] ++ List.replicate k a ∈ u.toPFinset ↔ k ∈ u.P₁_row i β := by
  rw [u.mem_toPFinset_iff]
  constructor
  · rintro (⟨i', _, heq⟩ | ⟨i', β', k', hβ', hk', heq⟩ | ⟨i', β', k', γ', m', hβ', hγ', _, heq⟩)
    · exfalso; have hm : β ∈ List.replicate i' a := by rw [← heq]; simp
      exact hβ (List.mem_replicate.mp hm).2
    · obtain ⟨hi, hβ_eq, htail⟩ := replicate_append_marker_inj hβ hβ' heq
      have hk := congrArg List.length htail; simp at hk
      subst hi hβ_eq hk; exact hk'
    · exfalso
      have heq' : List.replicate i a ++ [β] ++ List.replicate k a =
          List.replicate i' a ++ [β'] ++ (List.replicate k' a ++ [γ'] ++ List.replicate m' a) := by
        simpa [List.append_assoc] using heq
      obtain ⟨_, _, htail⟩ := replicate_append_marker_inj hβ hβ' heq'
      have hm : γ' ∈ List.replicate k a := by rw [htail]; simp
      exact hγ' (List.mem_replicate.mp hm).2
  · intro hk; exact Or.inr (Or.inl ⟨i, β, k, hβ, hk, rfl⟩)

private lemma toPFinset_mixed2_iff [Fintype A] {i k : ℕ} {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a)
    (m : ℕ) :
    List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∈ u.toPFinset ↔
      m ∈ u.P₂_row i k β γ := by
  rw [u.mem_toPFinset_iff]
  constructor
  · rintro (⟨i', _, heq⟩ | ⟨i', β', k', hβ', _, heq⟩ | ⟨i', β', k', γ', m', hβ', hγ', hm', heq⟩)
    · exfalso; have hm : β ∈ List.replicate i' a := by rw [← heq]; simp
      exact hβ (List.mem_replicate.mp hm).2
    · exfalso
      have heq' : List.replicate i' a ++ [β'] ++ List.replicate k' a =
          List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++ List.replicate m a) := by
        simpa [List.append_assoc] using heq.symm
      obtain ⟨_, _, htail⟩ := replicate_append_marker_inj hβ' hβ heq'
      have hm : γ ∈ List.replicate k' a := by rw [htail]; simp
      exact hγ (List.mem_replicate.mp hm).2
    · have heq' : List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++ List.replicate m a) =
          List.replicate i' a ++ [β'] ++ (List.replicate k' a ++ [γ'] ++ List.replicate m' a) := by
        simpa [List.append_assoc] using heq
      obtain ⟨hi, hβ_eq, htail1⟩ := replicate_append_marker_inj hβ hβ' heq'
      obtain ⟨hk, hγ_eq, htail2⟩ := replicate_append_marker_inj hγ hγ' htail1
      have hm_len := congrArg List.length htail2; simp at hm_len
      subst hi hβ_eq hk hγ_eq hm_len; exact hm'
  · intro hm; exact Or.inr (Or.inr ⟨i, β, k, γ, m, hβ, hγ, hm, rfl⟩)

theorem toCubicCompletion [Fintype A] :
    let C : Set (List A) := {w | u.memWord w}
    C.Finite ∧ IsMaximalCode C ∧ (∀ w ∈ C, nonACount a w ≤ 3) ∧
      (u.isCap2 → ∀ w ∈ C, nonACount a w ≤ 2) ∧
      List.replicate u.order a ∈ C := by
  classical
  let P := u.toPFinset
  let Q := u.toQFinset
  let P_fps : FPS A ℤ := FPS.char (P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (Q : Set (List A))
  let F : FPS A ℤ := 1 + P_fps * (FPS.alpha A - 1) * Q_fps
  have hP0 : [] ∈ P := (u.toPFinset_replicate_iff 0).mpr (u.interval_fact.zero_mem_left u.horder_pos)
  have hQ0 : [] ∈ Q := (u.toQFinset_replicate_iff 0).mpr (u.interval_fact.zero_mem_right u.horder_pos)
  have hPp : P_fps.IsPoly := FPS.isPoly_char_of_finite P.finite_toSet
  have hQp : Q_fps.IsPoly := FPS.isPoly_char_of_finite Q.finite_toSet
  have hPdeg : nonADeg a P_fps ≤ 2 := by
    refine nonADeg_le_of_forall_nonACount_gt a fun x hx => ?_
    rw [FPS.char_coeff, ite_eq_right]
    intro hxP
    rcases (u.mem_toPFinset_iff x).mp hxP with ⟨i, _, rfl⟩ | ⟨i, β, k, hβ, _, rfl⟩ |
        ⟨i, β, k, γ, m, hβ, hγ, _, rfl⟩
    · simp at hx
    · simp [hβ] at hx
    · simp [hβ, hγ] at hx
  have hQdeg : nonADeg a Q_fps ≤ 0 := by
    refine nonADeg_le_of_forall_nonACount_gt a fun v hv => ?_
    rw [FPS.char_coeff, ite_eq_right]
    intro hvQ
    rcases (u.mem_toQFinset_iff v).mp hvQ with ⟨j, _, rfl⟩
    simp at hv
  have hQ1 : nonALayer a Q_fps 1 = 0 := nonALayer_eq_zero_of_gt a hQp (by omega)
  have hQ2 : nonALayer a Q_fps 2 = 0 := nonALayer_eq_zero_of_gt a hQp (by omega)
  have hF_eval : ∀ w : List A, F.coeff w = if u.memWord w then 1 else 0 := by
    intro w
    have hF_deg : nonADeg a (P_fps * (FPS.alpha A - 1) * Q_fps) ≤ 3 := by
      have h1 := nonADeg_mul_le a (hPp.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) hQp
      have h2 := nonADeg_mul_le a hPp (FPS.isPoly_alpha.sub FPS.isPoly_one)
      have h3 := nonADeg_alpha_sub_one_le a
      omega
    rcases lt_or_ge 3 (nonACount a w) with hgt | hle
    · have hwne : w ≠ [] := by intro hnil; subst hnil; simp at hgt
      have hm0 : ¬ u.memWord w := by
        unfold memWord
        rcases hcw : nonACount a w with _ | _ | _ | _ | k
        all_goals (try omega)
        simp
      rw [ite_eq_right hm0]
      change (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = 0
      rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add]
      exact coeff_eq_zero_of_nonADeg_lt a ((hPp.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)).mul hQp)
        (lt_of_le_of_lt hF_deg hgt)
    · have hF0 : F.coeff [] = 0 := by
        have hPnil : P_fps.coeff [] = 1 := FPS.char_coeff_mem (Finset.mem_coe.mpr hP0)
        have hQnil : Q_fps.coeff [] = 1 := FPS.char_coeff_mem (Finset.mem_coe.mpr hQ0)
        change (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff [] = 0
        simp [hPnil, hQnil]
      have hQ0_rep : ∀ m : ℕ, Q_fps.coeff (List.replicate m a) = if m ∈ u.Q₀ then 1 else 0 :=
        fun m => by simp only [Q_fps, Q, FPS.char_coeff, Finset.mem_coe, u.toQFinset_replicate_iff]
      have hlt4 : nonACount a w < 4 := Nat.lt_succ_of_le hle
      interval_cases hcw : nonACount a w
      · obtain ⟨r, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hcw
        have hm0 : u.memWord (List.replicate r a) ↔ r = u.order := by
          simp only [memWord, nonACount_replicate_self]
          constructor
          · intro h; have hl := congrArg List.length h; simp at hl; exact hl
          · rintro rfl; rfl
        rw [if_congr hm0 rfl rfl]
        rcases eq_or_ne r 0 with rfl | hr_pos
        · simp only [List.replicate_zero, hF0]
          have hne0 : (0 : ℕ) ≠ u.order := by have := u.horder_pos; omega
          simp [hne0]
        · have hwne : List.replicate r a ≠ [] := by simp [hr_pos]
          have hlay0 : nonALayer a F 0 =
              1 + nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 := by
            have hPA0 : nonALayer a (P_fps * (FPS.alpha A - 1)) 0 =
                nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) := by
              rw [nonALayer_mul, Finset.sum_range_one, Nat.sub_zero, nonALayer_alpha_sub_one_zero]
            change nonALayer a (1 + P_fps * (FPS.alpha A - 1) * Q_fps) 0 = _
            rw [nonALayer_add, nonALayer_one_zero, nonALayer_mul, Finset.sum_range_one,
              Nat.sub_zero, hPA0]
          have hFc : F.coeff (List.replicate r a) = (nonALayer a F 0).coeff (List.replicate r a) := by
            rw [nonALayer_coeff, ite_eq_left (nonACount_replicate_self a r)]
          rw [hFc, hlay0, add_coeff, one_coeff, ite_eq_right hwne, zero_add]
          have hP0_rep : ∀ k : ℕ, (nonALayer a P_fps 0).coeff (List.replicate k a) =
              if k ∈ u.P₀ then 1 else 0 := fun k => by
            rw [nonALayer_coeff, ite_eq_left (nonACount_replicate_self a k)]
            simp only [P_fps, P, FPS.char_coeff, Finset.mem_coe, u.toPFinset_replicate_iff]
          have hQ0_lay : ∀ k : ℕ, (nonALayer a Q_fps 0).coeff (List.replicate k a) =
              if k ∈ u.Q₀ then 1 else 0 := fun k => by
            rw [nonALayer_coeff, ite_eq_left (nonACount_replicate_self a k), hQ0_rep]
          have hPQ_rep : (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff
              (List.replicate r a) =
              ((u.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
                (u.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff r := by
            have hPA_rep : ∀ k : ℕ, (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1)).coeff
                (List.replicate k a) =
                ((u.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1)).coeff k := by
              intro k
              rw [mul_sub, mul_one, sub_coeff, mul_sub, mul_one, Polynomial.coeff_sub,
                coeff_finset_sum_X_pow_to']
              cases k with
              | zero =>
                have h0 := hP0_rep 0; rw [List.replicate_zero] at h0
                rw [List.replicate_zero, FPS.mul_single_coeff, ite_eq_right (by simp),
                  Polynomial.coeff_mul_X_zero, h0]
              | succ k' =>
                rw [List.replicate_succ', FPS.mul_single_append_coeff, Polynomial.coeff_mul_X,
                  coeff_finset_sum_X_pow_to', ← List.replicate_succ', hP0_rep k', hP0_rep (k' + 1),
                  mul_one]
            rw [mul_coeff]
            refine Eq.trans (Fin.sum_univ_eq_sum_range (fun s =>
                (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1)).coeff ((List.replicate r a).take s) *
                  (nonALayer a Q_fps 0).coeff ((List.replicate r a).drop s))
                ((List.replicate r a).length + 1)) ?_
            rw [List.length_replicate, poly_coeff_mul_range_to]
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [Finset.mem_range] at hs
            have hs_le : s ≤ r := by omega
            have htake : (List.replicate r a).take s = List.replicate s a := by
              rw [List.take_replicate, Nat.min_eq_left hs_le]
            have hdrop : (List.replicate r a).drop s = List.replicate (r - s) a := by
              rw [List.drop_replicate]
            rw [htake, hdrop, hPA_rep, hQ0_lay, coeff_finset_sum_X_pow_to']
          rw [hPQ_rep]
          have hIF : (u.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
              (u.Q₀.sum fun q => (X : ℤ[X]) ^ q) = X ^ u.order - 1 := by
            have h1 : (u.P₀.sum fun p => (X : ℤ[X]) ^ p) *
                (u.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
                (Finset.range u.order).sum fun t => (X : ℤ[X]) ^ t := u.interval_fact
            have h2 := geom_sum_mul (X : ℤ[X]) u.order
            calc (u.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
                  (u.Q₀.sum fun q => (X : ℤ[X]) ^ q)
                = ((u.P₀.sum fun p => (X : ℤ[X]) ^ p) *
                    (u.Q₀.sum fun q => (X : ℤ[X]) ^ q)) * (X - 1) := by ring
              _ = X ^ u.order - 1 := by rw [h1, h2]
          rw [hIF, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
            ite_eq_right hr_pos, sub_zero]
      · -- `nonACount a w = 1`: `w = a^i ++ [β] ++ a^j`
        obtain ⟨i, β, j, hβ, rfl⟩ := (nonACount_eq_one_iff a w).mp hcw
        let w := List.replicate i a ++ [β] ++ List.replicate j a
        have hm1 : u.memWord w ↔ i ∈ u.P₀ ∧ j ∈ u.Y₁ β i := by
          simp only [memWord, w, nonACount_append, nonACount_replicate_self,
            nonACount_singleton_of_ne hβ, zero_add, add_zero]
          constructor
          · rintro ⟨i', β', j', hβ', heq, hi', hj'⟩
            obtain ⟨hi, hβ_eq, htail⟩ := replicate_append_marker_inj hβ hβ' heq
            have hj := congrArg List.length htail; simp at hj
            subst hi hβ_eq hj; exact ⟨hi', hj'⟩
          · rintro ⟨hi, hj⟩; exact ⟨i, β, j, hβ, rfl, hi, hj⟩
        rw [if_congr hm1 rfl rfl]
        have hwne : w ≠ [] := by simp [w]
        have hbw : nonACount a w = 1 := by simp [w, hβ]
        have hPA0 : nonALayer a (P_fps * (FPS.alpha A - 1)) 0 =
            nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) := by
          rw [nonALayer_mul, Finset.sum_range_one, Nat.sub_zero, nonALayer_alpha_sub_one_zero]
        have hPA1 : nonALayer a (P_fps * (FPS.alpha A - 1)) 1 =
            nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) +
            nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.sub_zero, Nat.sub_self, nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one]
        have hlay1 : nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 1 =
            nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
            nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.sub_zero, Nat.sub_self, hPA0, hPA1, hQ1, mul_zero, zero_add, add_mul]
        change (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = _
        rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add, ← nonALayer_coeff_eq_self a _ hbw,
          hlay1, add_coeff]
        have ht1 := coeff_nonALayer_B_nonALayer0 a P_fps Q_fps (nonACount_replicate_self a i) hβ j
        have ht2 := coeff_nonALayer_singleA_sub_one_nonALayer0 a P_fps Q_fps
          (nonACount_replicate_self a i) hβ j ((u.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) u.Q₀
          (fun k _ => by
            simp only [P_fps, P, FPS.char_coeff, Finset.mem_coe, u.toPFinset_mixed1_iff hβ k,
              coeff_finset_sum_X_pow_to'])
          (fun m _ => hQ0_rep m)
        dsimp [w] at ht1 ht2 ⊢
        rw [ht1, ht2]
        have hPi : P_fps.coeff (List.replicate i a) = if i ∈ u.P₀ then 1 else 0 := by
          simp only [P_fps, P, FPS.char_coeff, Finset.mem_coe, u.toPFinset_replicate_iff]
        rw [hPi, hQ0_rep]
        by_cases hi : i ∈ u.P₀
        · have hrow_eq : u.P₁_row i β = quotientSupport u.order u.P₀ (u.Y₁ β i) := by
            simp [P₁_row, hi, hβ]
          rw [ite_eq_left hi, one_mul, hrow_eq]
          have hpoly := quotientSupport_rowPoly u.horder_pos u.interval_fact (u.Y₁_comp hβ hi)
          have hrew : (if j ∈ u.Q₀ then (1 : ℤ) else 0) +
              ((X - 1 : ℤ[X]) * ((quotientSupport u.order u.P₀ (u.Y₁ β i)).sum fun k => (X : ℤ[X]) ^ k) *
                (u.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j =
              ((1 + ((quotientSupport u.order u.P₀ (u.Y₁ β i)).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
                (u.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j := by
            rw [← coeff_finset_sum_X_pow_to' u.Q₀ j, ← Polynomial.coeff_add]
            congr 1; ring
          rw [hrew, hpoly, coeff_finset_sum_X_pow_to']
          by_cases hj : j ∈ u.Y₁ β i <;> simp [hi, hj]
        · have hrow_0 : u.P₁_row i β = ∅ := by simp [P₁_row, hi]
          rw [ite_eq_right hi, zero_mul, hrow_0]
          by_cases hj : j ∈ u.Q₀ <;> simp [hi]
      · -- `nonACount a w = 2`: `w = a^i ++ [β] ++ a^k ++ [γ] ++ a^j`
        obtain ⟨i, β, k, γ, j, hβ, hγ, rfl⟩ := (nonACount_eq_two_iff a w).mp hcw
        let u_pref := List.replicate i a ++ [β] ++ List.replicate k a
        let w := u_pref ++ [γ] ++ List.replicate j a
        have hm2 : u.memWord w ↔ k ∈ u.P₁_row i β ∧ j ∈ u.Y₂ β γ i k := by
          simp only [memWord, w, u_pref, List.append_assoc, nonACount_append,
            nonACount_replicate_self, nonACount_singleton_of_ne hβ,
            nonACount_singleton_of_ne hγ, zero_add, add_zero]
          constructor
          · rintro ⟨i', β', k', γ', j', hβ', hγ', heq, hk', hj'⟩
            have heq' : List.replicate i a ++ [β] ++
                  (List.replicate k a ++ [γ] ++ List.replicate j a) =
                List.replicate i' a ++ [β'] ++
                  (List.replicate k' a ++ [γ'] ++ List.replicate j' a) := by
              simpa [List.append_assoc] using heq
            obtain ⟨hi, hβ_eq, htail1⟩ := replicate_append_marker_inj hβ hβ' heq'
            obtain ⟨hk_len, hγ_eq, htail2⟩ := replicate_append_marker_inj hγ hγ' htail1
            have hj_len := congrArg List.length htail2; simp at hj_len
            subst hi hβ_eq hk_len hγ_eq hj_len; exact ⟨hk', hj'⟩
          · rintro ⟨hk, hj⟩
            exact ⟨i, β, k, γ, j, hβ, hγ, rfl, hk, hj⟩
        rw [if_congr hm2 rfl rfl]
        have hwne : w ≠ [] := by simp [w]
        have hbw : nonACount a w = 2 := by simp [w, u_pref, hβ, hγ]
        have hu_b : nonACount a u_pref = 1 := by simp [u_pref, hβ]
        have hP3 : nonALayer a P_fps 3 = 0 := nonALayer_eq_zero_of_gt a hPp (by omega)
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
        have hlay2 : nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 2 =
            nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
            nonALayer a P_fps 2 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
            hPA0, hPA1, hPA2, hQ1, hQ2, mul_zero, add_zero, zero_add, add_mul]
        change (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = _
        rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add, ← nonALayer_coeff_eq_self a _ hbw,
          hlay2, add_coeff]
        have ht1 := coeff_nonALayer_B_nonALayer0 a P_fps Q_fps hu_b hγ j
        have ht2 := coeff_nonALayer_singleA_sub_one_nonALayer0 a P_fps Q_fps hu_b hγ j
          ((u.P₂_row i k β γ).sum fun m => (X : ℤ[X]) ^ m) u.Q₀
          (fun m _ => by
            simp only [P_fps, P, u_pref, FPS.char_coeff, Finset.mem_coe,
              u.toPFinset_mixed2_iff hβ hγ m, coeff_finset_sum_X_pow_to'])
          (fun m _ => hQ0_rep m)
        dsimp [w] at ht1 ht2 ⊢
        rw [ht1, ht2]
        have hPu : P_fps.coeff u_pref = if k ∈ u.P₁_row i β then 1 else 0 := by
          simp only [P_fps, P, u_pref, FPS.char_coeff, Finset.mem_coe, u.toPFinset_mixed1_iff hβ k]
        rw [hPu, hQ0_rep]
        by_cases hk : k ∈ u.P₁_row i β
        · have hi : i ∈ u.P₀ := ((u.mem_P₁_row_iff hβ k).mp hk).1
          have hkq : k ∈ quotientSupport u.order u.P₀ (u.Y₁ β i) := ((u.mem_P₁_row_iff hβ k).mp hk).2
          have hrow_eq : u.P₂_row i k β γ = quotientSupport u.order u.P₀ (u.Y₂ β γ i k) := by
            simp [P₂_row, hk, hγ]
          rw [ite_eq_left hk, one_mul, hrow_eq]
          have hpoly := quotientSupport_rowPoly u.horder_pos u.interval_fact (u.Y₂_comp hβ hγ hi hkq)
          have hrew : (if j ∈ u.Q₀ then (1 : ℤ) else 0) +
              ((X - 1 : ℤ[X]) * ((quotientSupport u.order u.P₀ (u.Y₂ β γ i k)).sum fun m => (X : ℤ[X]) ^ m) *
                (u.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j =
              ((1 + ((quotientSupport u.order u.P₀ (u.Y₂ β γ i k)).sum fun m => (X : ℤ[X]) ^ m) * (X - 1)) *
                (u.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j := by
            rw [← coeff_finset_sum_X_pow_to' u.Q₀ j, ← Polynomial.coeff_add]
            congr 1; ring
          rw [hrew, hpoly, coeff_finset_sum_X_pow_to']
          by_cases hj : j ∈ u.Y₂ β γ i k <;> simp [hk, hj]
        · have hrow_0 : u.P₂_row i k β γ = ∅ := by simp [P₂_row, hk]
          rw [ite_eq_right hk, zero_mul, hrow_0]
          by_cases hj : j ∈ u.Q₀ <;> simp [hk]
      · -- `nonACount a w = 3`: `w = a^i ++ [β] ++ a^k ++ [γ] ++ a^m ++ [δ] ++ a^j`
        obtain ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl⟩ := (nonACount_eq_three_iff a w).mp hcw
        let u_pref := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a
        let w := u_pref ++ [δ] ++ List.replicate j a
        have hm3 : u.memWord w ↔ m ∈ u.P₂_row i k β γ ∧ j ∈ u.Q₀ := by
          simp only [memWord, w, u_pref, List.append_assoc, nonACount_append,
            nonACount_replicate_self, nonACount_singleton_of_ne hβ,
            nonACount_singleton_of_ne hγ, nonACount_singleton_of_ne hδ, zero_add, add_zero]
          constructor
          · rintro ⟨i', β', k', γ', m', δ', j', hβ', hγ', hδ', heq, hm', hj'⟩
            have heq' : List.replicate i a ++ [β] ++
                  (List.replicate k a ++ [γ] ++ (List.replicate m a ++ [δ] ++ List.replicate j a)) =
                List.replicate i' a ++ [β'] ++
                  (List.replicate k' a ++ [γ'] ++ (List.replicate m' a ++ [δ'] ++ List.replicate j' a)) := by
              simpa [List.append_assoc] using heq
            obtain ⟨hi, hβ_eq, htail1⟩ := replicate_append_marker_inj hβ hβ' heq'
            obtain ⟨hk_len, hγ_eq, htail2⟩ := replicate_append_marker_inj hγ hγ' htail1
            obtain ⟨hm_len, hδ_eq, htail3⟩ := replicate_append_marker_inj hδ hδ' htail2
            have hj_len := congrArg List.length htail3; simp at hj_len
            subst hi hβ_eq hk_len hγ_eq hm_len hδ_eq hj_len; exact ⟨hm', hj'⟩
          · rintro ⟨hm', hj'⟩
            exact ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl, hm', hj'⟩
        rw [if_congr hm3 rfl rfl]
        have hwne : w ≠ [] := by simp [w]
        have hbw : nonACount a w = 3 := by simp [w, u_pref, hβ, hγ, hδ]
        have hu_b : nonACount a u_pref = 2 := by simp [u_pref, hβ, hγ]
        have hP3 : nonALayer a P_fps 3 = 0 := nonALayer_eq_zero_of_gt a hPp (by omega)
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
        have hlay3 : nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 3 =
            nonALayer a P_fps 2 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_one]
          simp only [show (3 : ℕ) - 0 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
            show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self, hQ1, hQ2, mul_zero, zero_add,
            nonALayer_eq_zero_of_gt a hQp (by omega : nonADeg a Q_fps < 3), hPA3]
        change (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = _
        rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add, ← nonALayer_coeff_eq_self a _ hbw, hlay3]
        have ht1 := coeff_nonALayer_B_nonALayer0 a P_fps Q_fps hu_b hδ j
        dsimp [w] at ht1 ⊢
        rw [ht1]
        have hPu : P_fps.coeff u_pref = if m ∈ u.P₂_row i k β γ then 1 else 0 := by
          simp only [P_fps, P, u_pref, FPS.char_coeff, Finset.mem_coe, u.toPFinset_mixed2_iff hβ hγ m]
        rw [hPu, hQ0_rep]
        by_cases hm : m ∈ u.P₂_row i k β γ <;> by_cases hj : j ∈ u.Q₀ <;> simp [hm, hj]
  let C : Set (List A) := {w | u.memWord w}
  have h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1 := fun w => by
    rw [hF_eval w]; split_ifs <;> simp
  have hC_char : C = {w | F.coeff w = 1} := by
    ext w; simp [C, hF_eval w]
  obtain ⟨hCfin, hCmax, _⟩ := char_maximalCode_of_factorization P Q hP0 hQ0 h01
  rw [← hC_char] at hCfin hCmax
  refine ⟨hCfin, hCmax, ?_, ?_, ?_⟩
  · intro w hw
    dsimp [C, memWord] at hw
    rcases hcw : nonACount a w with _ | _ | _ | _ | k
    all_goals try omega
    rw [hcw] at hw; exact False.elim hw
  · intro hcap2 w hw
    dsimp [C, memWord] at hw
    rcases hcw : nonACount a w with _ | _ | _ | _ | k
    all_goals try omega
    · rw [hcw] at hw
      rcases hw with ⟨i, β, k, γ, m, δ, j, hβ, hγ, _, _, hm, _⟩
      rw [u.P₂_row_eq_empty_of_isCap2 hcap2 hβ hγ] at hm
      simp at hm
    · rw [hcw] at hw; exact False.elim hw
  · dsimp [C, memWord]
    rw [nonACount_replicate_self]

theorem toCompletion [Fintype A] (X : Set (List A)) (hX : ∀ w ∈ X, u.memWord w) :
    HasCapCompletionOrder a 3 u.order X ∧
    (u.isCap2 → HasCapCompletionOrder a 2 u.order X) := by
  obtain ⟨hCfin, hCmax, hcap3, hcap2, hrep⟩ := u.toCubicCompletion
  refine ⟨⟨{w | u.memWord w}, hCfin, hCmax, hX, hcap3, hrep⟩, fun h =>
    ⟨{w | u.memWord w}, hCfin, hCmax, hX, hcap2 h, hrep⟩⟩

private lemma nonneg_01_poly_eval_one_zero {f : ℤ[X]} (hf01 : ∀ j, f.coeff j = 0 ∨ f.coeff j = 1)
    (heval : f.eval 1 = 0) : f = 0 := by
  have hsum : ∑ j ∈ Finset.range (f.natDegree + 1), f.coeff j = 0 := by
    rw [← heval, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hnonneg : ∀ j ∈ Finset.range (f.natDegree + 1), (0 : ℤ) ≤ f.coeff j := fun j _ => by
    rcases hf01 j with h | h <;> omega
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  ext j
  by_cases hj : j < f.natDegree + 1
  · exact hzero j (Finset.mem_range.mpr hj)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem ofCubicFactorization [Fintype A] {C : Set (List A)} (cf : CubicFactorization A a C)
    (hQdeg : nonADeg a (FPS.char (cf.Q : Set (List A))) = 0) :
    ∃ u : UnaryRightData A a,
      u.order = cf.order ∧ u.P₀ = cf.P₀ ∧ u.Q₀ = cf.Q₀ ∧
      (∀ w : List A, w ∈ C ↔ u.memWord w) ∧
      ((∀ w ∈ C, nonACount a w ≤ 2) → u.isCap2) := by
  classical
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  have hC_eq : (FPS.char C : FPS A ℤ) = 1 + P_fps * (FPS.alpha A - 1) * Q_fps := by
    rw [← sub_add_cancel (FPS.char C : FPS A ℤ) 1, cf.factor_eq, add_comm]
  have hQ0_rep : ∀ j : ℕ, Q_fps.coeff (List.replicate j a) = if j ∈ cf.Q₀ then 1 else 0 :=
    fun j => by simp only [Q_fps, FPS.char_coeff, Finset.mem_coe, cf.hQ₀_iff]
  have hQ1 : nonALayer a Q_fps 1 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
  have hQ2 : nonALayer a Q_fps 2 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
  let boundC : ℕ := FPS.deg (FPS.char C : FPS A ℤ) + 1
  let boundP : ℕ := FPS.deg P_fps + 1
  let Q₀_poly : ℤ[X] := cf.Q₀.sum fun q => (X : ℤ[X]) ^ q
  have hQ₀_ne : Q₀_poly ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℤ[X] => f.coeff 0) h0
    rw [coeff_finset_sum_X_pow_to', ite_eq_left (cf.interval_fact.zero_mem_right cf.horder_pos)] at hc
    simp at hc
  let Y₁ : A → ℕ → Finset ℕ := fun β i =>
    (Finset.range boundC).filter fun j => List.replicate i a ++ [β] ++ List.replicate j a ∈ C
  have hY₁_mem : ∀ β i j, j ∈ Y₁ β i ↔ List.replicate i a ++ [β] ++ List.replicate j a ∈ C := by
    intro β i j
    simp only [Y₁, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hmem
    by_contra hnot
    have hlt : FPS.deg (FPS.char C : FPS A ℤ) <
        (List.replicate i a ++ [β] ++ List.replicate j a).length := by
      simp; omega
    have h0 := FPS.coeff_eq_zero_of_deg_lt (FPS.isPoly_char_of_finite cf.finite) hlt
    rw [FPS.char_coeff_mem hmem] at h0
    exact one_ne_zero h0
  let P₁_set : A → ℕ → Finset ℕ := fun β i =>
    (Finset.range boundP).filter fun k => List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P
  have hP₁_set_poly : ∀ β i, ((P₁_set β i).sum fun k => (X : ℤ[X]) ^ k) = cf.leftRowPoly β i := by
    intro β i
    ext k
    rw [coeff_finset_sum_X_pow_to', cf.leftRowPoly_coeff]
    simp only [P₁_set, Finset.mem_filter, Finset.mem_range]
    by_cases hk : k < boundP
    · simp [hk]
    · have hnot_mem : List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P := by
        intro hmem
        have hlt : FPS.deg P_fps <
            (List.replicate i a ++ [β] ++ List.replicate k a).length := by
          simp; dsimp [boundP] at hk; omega
        have h0 := FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hlt
        change (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff _ = 0 at h0
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)] at h0
        exact one_ne_zero h0
      simp only [hk, false_and, ↓reduceIte]
      exact (ite_eq_right (by simpa using hnot_mem)).symm
  have hrow1_eq : ∀ {β : A}, β ≠ a → ∀ i : ℕ,
      ((Y₁ β i).sum fun j => (X : ℤ[X]) ^ j) =
        ((if i ∈ cf.P₀ then (1 : ℤ[X]) else 0) + cf.leftRowPoly β i * (X - 1)) * Q₀_poly := by
    intro β hβ i
    ext j
    rw [coeff_finset_sum_X_pow_to']
    have hmem_iff : (if j ∈ Y₁ β i then (1 : ℤ) else 0) =
        (FPS.char C : FPS A ℤ).coeff (List.replicate i a ++ [β] ++ List.replicate j a) := by
      simp only [FPS.char_coeff, hY₁_mem]
    rw [hmem_iff]
    let w := List.replicate i a ++ [β] ++ List.replicate j a
    have hbw : nonACount a w = 1 := by simp [w, hβ]
    have hlay1 := cf.nonALayer_char_1
    dsimp at hlay1
    change nonALayer a (FPS.char C : FPS A ℤ) 1 = _ at hlay1
    rw [hQ1, mul_zero, add_zero] at hlay1
    have hc : (FPS.char C : FPS A ℤ).coeff w = (nonALayer a (FPS.char C : FPS A ℤ) 1).coeff w := by
      rw [nonALayer_coeff, ite_eq_left hbw]
    rw [hc, hlay1, add_coeff]
    have ht1 := coeff_nonALayer_B_nonALayer0 a P_fps Q_fps (nonACount_replicate_self a i) hβ j
    have ht2 := coeff_nonALayer_singleA_sub_one_nonALayer0 a P_fps Q_fps
      (nonACount_replicate_self a i) hβ j (cf.leftRowPoly β i) cf.Q₀
      (fun k _ => by rw [cf.leftRowPoly_coeff]; simp only [P_fps, FPS.char_coeff, Finset.mem_coe])
      (fun m _ => hQ0_rep m)
    dsimp [w] at ht1 ht2 ⊢
    rw [ht1, ht2]
    have hPi : P_fps.coeff (List.replicate i a) = if i ∈ cf.P₀ then 1 else 0 := by
      simp only [P_fps, FPS.char_coeff, Finset.mem_coe, cf.hP₀_iff]
    rw [hPi]
    by_cases hi : i ∈ cf.P₀
    · rw [ite_eq_left hi, one_mul, hQ0_rep j, ← coeff_finset_sum_X_pow_to' cf.Q₀ j, ← Polynomial.coeff_add]
      exact congrArg (fun f : ℤ[X] => f.coeff j)
        (by dsimp [Q₀_poly]; simp only [hi, ↓reduceIte]; ring)
    · rw [ite_eq_right hi, zero_mul, zero_add]
      exact congrArg (fun f : ℤ[X] => f.coeff j)
        (by dsimp [Q₀_poly]; simp only [hi, ↓reduceIte]; ring)
  have hY₁_comp : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ cf.P₀ →
      IsLiftedComplement cf.order cf.P₀ (Y₁ β i) := by
    intro β hβ i hi
    refine (liftedComplement_iff_rowPoly cf.horder_pos cf.interval_fact).mpr ⟨P₁_set β i, ?_⟩
    have h := (hrow1_eq hβ i).symm
    rw [ite_eq_left hi] at h
    dsimp only [Q₀_poly] at h
    rw [hP₁_set_poly]
    exact h
  have hP₁_qs : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ cf.P₀ → ∀ k : ℕ,
      k ∈ quotientSupport cf.order cf.P₀ (Y₁ β i) ↔
        List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := by
    intro β hβ i hi k
    have hpoly : (1 + ((P₁_set β i).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
          (cf.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
        (Y₁ β i).sum fun y => (X : ℤ[X]) ^ y := by
      rw [hP₁_set_poly]
      have h := (hrow1_eq hβ i).symm
      rw [ite_eq_left hi] at h
      dsimp only [Q₀_poly] at h
      exact h
    have hmem := liftedComplement_rowPoly_unique cf.horder_pos cf.interval_fact hpoly k
    rw [mem_quotientSupport_iff cf.horder_pos (hY₁_comp hβ hi) k, ← hmem]
    simp only [P₁_set, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hmemP
    by_contra hnot
    have hlt : FPS.deg P_fps <
        (List.replicate i a ++ [β] ++ List.replicate k a).length := by
      simp; dsimp [boundP] at hnot; omega
    have h0 := FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hlt
    change (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff _ = 0 at h0
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmemP)] at h0
    exact one_ne_zero h0
  have hP₁_not_mem : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∉ cf.P₀ →
      (∀ j, j ∉ Y₁ β i) ∧ (∀ k, List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P) := by
    intro β hβ i hi
    have hpoly := hrow1_eq hβ i
    simp only [hi, ↓reduceIte, zero_add] at hpoly
    have h01 : ∀ j, (cf.leftRowPoly β i * (X - 1) * Q₀_poly).coeff j = 0 ∨
        (cf.leftRowPoly β i * (X - 1) * Q₀_poly).coeff j = 1 := by
      intro j
      rw [← hpoly, coeff_finset_sum_X_pow_to']
      split_ifs <;> simp
    have heval : (cf.leftRowPoly β i * (X - 1) * Q₀_poly).eval 1 = 0 := by simp
    have hzero := nonneg_01_poly_eval_one_zero h01 heval
    have hleft_zero : cf.leftRowPoly β i = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | hQ0
      · rcases mul_eq_zero.mp h1 with hL | hX1
        · exact hL
        · exfalso
          have := congrArg (fun f : ℤ[X] => f.coeff 0) hX1
          simp at this
      · exact absurd hQ0 hQ₀_ne
    rw [hleft_zero, zero_mul, zero_mul] at hpoly
    constructor
    · intro j hj
      have hc := congrArg (fun f : ℤ[X] => f.coeff j) hpoly
      rw [coeff_finset_sum_X_pow_to', ite_eq_left hj, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    · intro k hk
      have hc := congrArg (fun f : ℤ[X] => f.coeff k) hleft_zero
      rw [cf.leftRowPoly_coeff, ite_eq_left hk, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
  let Y₂ : A → A → ℕ → ℕ → Finset ℕ := fun β γ i k =>
    (Finset.range boundC).filter fun j =>
      List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∈ C
  let P₂_set : A → A → ℕ → ℕ → Finset ℕ := fun β γ i k =>
    (Finset.range boundP).filter fun m =>
      List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∈ cf.P
  let P₂_poly : A → A → ℕ → ℕ → ℤ[X] := fun β γ i k =>
    (P₂_set β γ i k).sum fun m => (X : ℤ[X]) ^ m
  have hP₂_poly_coeff : ∀ β γ i k m, (P₂_poly β γ i k).coeff m =
      if List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∈ cf.P
      then 1 else 0 := by
    intro β γ i k m
    dsimp [P₂_poly]
    rw [coeff_finset_sum_X_pow_to']
    simp only [P₂_set, Finset.mem_filter, Finset.mem_range]
    by_cases hm : m < boundP
    · simp [hm]
    · have hnot_mem : List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∉ cf.P := by
        intro hmem
        have hlt : FPS.deg P_fps <
            (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a).length := by
          simp; dsimp [boundP] at hm; omega
        have h0 := FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hlt
        change (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff _ = 0 at h0
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)] at h0
        exact one_ne_zero h0
      simp only [hm, false_and, ↓reduceIte]
      exact (ite_eq_right (by simpa using hnot_mem)).symm
  have hY₂_mem : ∀ β γ i k j, j ∈ Y₂ β γ i k ↔
      List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∈ C := by
    intro β γ i k j
    simp only [Y₂, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hmem
    by_contra hnot
    have hlt : FPS.deg (FPS.char C : FPS A ℤ) <
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a).length := by
      simp; omega
    have h0 := FPS.coeff_eq_zero_of_deg_lt (FPS.isPoly_char_of_finite cf.finite) hlt
    rw [FPS.char_coeff_mem hmem] at h0
    exact one_ne_zero h0
  have hrow2_eq : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ i k : ℕ,
      ((Y₂ β γ i k).sum fun j => (X : ℤ[X]) ^ j) =
        ((if List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P then (1 : ℤ[X]) else 0) +
          P₂_poly β γ i k * (X - 1)) * Q₀_poly := by
    intro β γ hβ hγ i k
    ext j
    rw [coeff_finset_sum_X_pow_to']
    have hmem_iff : (if j ∈ Y₂ β γ i k then (1 : ℤ) else 0) =
        (FPS.char C : FPS A ℤ).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) := by
      simp only [FPS.char_coeff, hY₂_mem]
    rw [hmem_iff]
    let u_pref := List.replicate i a ++ [β] ++ List.replicate k a
    let w := u_pref ++ [γ] ++ List.replicate j a
    have hbw : nonACount a w = 2 := by simp [w, u_pref, hβ, hγ]
    have hu_b : nonACount a u_pref = 1 := by simp [u_pref, hβ]
    have hlay2 := cf.nonALayer_char_2
    dsimp at hlay2
    change nonALayer a (FPS.char C : FPS A ℤ) 2 = _ at hlay2
    have hQ1' : nonALayer a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) 1 = 0 := hQ1
    have hQ2' : nonALayer a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) 2 = 0 := hQ2
    simp only [hQ1', hQ2', mul_zero, add_zero] at hlay2
    have hc : (FPS.char C : FPS A ℤ).coeff w = (nonALayer a (FPS.char C : FPS A ℤ) 2).coeff w := by
      rw [nonALayer_coeff, ite_eq_left hbw]
    rw [hc, hlay2, add_coeff]
    have ht1 := coeff_nonALayer_B_nonALayer0 a P_fps Q_fps hu_b hγ j
    have ht2 := coeff_nonALayer_singleA_sub_one_nonALayer0 a P_fps Q_fps hu_b hγ j
      (P₂_poly β γ i k) cf.Q₀
      (fun m _ => by
        rw [hP₂_poly_coeff]
        simp only [P_fps, u_pref, FPS.char_coeff, Finset.mem_coe])
      (fun m _ => hQ0_rep m)
    dsimp [w] at ht1 ht2 ⊢
    rw [ht1, ht2]
    have hPu : P_fps.coeff u_pref = if u_pref ∈ cf.P then 1 else 0 := by
      simp only [P_fps, FPS.char_coeff, Finset.mem_coe]
    rw [hPu]
    by_cases hk : u_pref ∈ cf.P
    · rw [ite_eq_left hk, one_mul, hQ0_rep j, ← coeff_finset_sum_X_pow_to' cf.Q₀ j, ← Polynomial.coeff_add]
      have hpeq : (cf.Q₀.sum (fun q => (X : ℤ[X]) ^ q) + (X - 1 : ℤ[X]) * P₂_poly β γ i k *
          cf.Q₀.sum (fun q => (X : ℤ[X]) ^ q)) =
          ((if u_pref ∈ cf.P then (1 : ℤ[X]) else 0) + P₂_poly β γ i k * (X - 1)) * Q₀_poly := by
        simp only [Q₀_poly, hk, ↓reduceIte]; ring
      exact congrArg (fun f : ℤ[X] => f.coeff j) hpeq
    · rw [ite_eq_right hk, zero_mul, zero_add]
      have hpeq : ((X - 1 : ℤ[X]) * P₂_poly β γ i k * cf.Q₀.sum (fun q => (X : ℤ[X]) ^ q)) =
          ((if u_pref ∈ cf.P then (1 : ℤ[X]) else 0) + P₂_poly β γ i k * (X - 1)) * Q₀_poly := by
        simp only [Q₀_poly, hk, ↓reduceIte]; ring
      exact congrArg (fun f : ℤ[X] => f.coeff j) hpeq
  have hY₂_comp : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ}, i ∈ cf.P₀ →
      k ∈ quotientSupport cf.order cf.P₀ (Y₁ β i) →
      IsLiftedComplement cf.order cf.P₀ (Y₂ β γ i k) := by
    intro β γ hβ hγ i k hi hkq
    have hkP : List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := (hP₁_qs hβ hi k).mp hkq
    refine (liftedComplement_iff_rowPoly cf.horder_pos cf.interval_fact).mpr ⟨P₂_set β γ i k, ?_⟩
    have h := (hrow2_eq hβ hγ i k).symm
    rw [ite_eq_left hkP] at h
    dsimp only [Q₀_poly] at h
    exact h
  have hP₂_qs : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ}, i ∈ cf.P₀ →
      k ∈ quotientSupport cf.order cf.P₀ (Y₁ β i) → ∀ m : ℕ,
      m ∈ quotientSupport cf.order cf.P₀ (Y₂ β γ i k) ↔
        List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∈ cf.P := by
    intro β γ hβ hγ i k hi hkq m
    have hkP : List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := (hP₁_qs hβ hi k).mp hkq
    have hpoly : (1 + P₂_poly β γ i k * (X - 1)) * (cf.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
        (Y₂ β γ i k).sum fun y => (X : ℤ[X]) ^ y := by
      have h := (hrow2_eq hβ hγ i k).symm
      rw [ite_eq_left hkP] at h
      dsimp only [Q₀_poly] at h
      exact h
    have hmem := liftedComplement_rowPoly_unique cf.horder_pos cf.interval_fact hpoly m
    rw [mem_quotientSupport_iff cf.horder_pos (hY₂_comp hβ hγ hi hkq) m, ← hmem]
    simp only [P₂_set, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hmemP
    by_contra hnot
    have hlt : FPS.deg P_fps <
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a).length := by
      simp; dsimp [boundP] at hnot; omega
    have h0 := FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hlt
    change (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff _ = 0 at h0
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmemP)] at h0
    exact one_ne_zero h0
  have hP₂_not_mem : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ},
      List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P →
      (∀ j, j ∉ Y₂ β γ i k) ∧
        (∀ m, List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∉ cf.P) := by
    intro β γ hβ hγ i k hkP
    have hpoly := hrow2_eq hβ hγ i k
    simp only [hkP, ↓reduceIte, zero_add] at hpoly
    have h01 : ∀ j, (P₂_poly β γ i k * (X - 1) * Q₀_poly).coeff j = 0 ∨
        (P₂_poly β γ i k * (X - 1) * Q₀_poly).coeff j = 1 := by
      intro j
      rw [← hpoly, coeff_finset_sum_X_pow_to']
      split_ifs <;> simp
    have heval : (P₂_poly β γ i k * (X - 1) * Q₀_poly).eval 1 = 0 := by simp
    have hzero := nonneg_01_poly_eval_one_zero h01 heval
    have hleft_zero : P₂_poly β γ i k = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | hQ0
      · rcases mul_eq_zero.mp h1 with hL | hX1
        · exact hL
        · exfalso
          have := congrArg (fun f : ℤ[X] => f.coeff 0) hX1
          simp at this
      · exact absurd hQ0 hQ₀_ne
    rw [hleft_zero, zero_mul, zero_mul] at hpoly
    constructor
    · intro j hj
      have hc := congrArg (fun f : ℤ[X] => f.coeff j) hpoly
      rw [coeff_finset_sum_X_pow_to', ite_eq_left hj, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    · intro m hm
      have hc := congrArg (fun f : ℤ[X] => f.coeff m) hleft_zero
      rw [hP₂_poly_coeff, ite_eq_left hm, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
  have hY₂_canon : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ}, i ∈ cf.P₀ →
      boundP ≤ k → k ∈ quotientSupport cf.order cf.P₀ (Y₁ β i) → Y₂ β γ i k = cf.Q₀ := by
    intro β γ hβ hγ i k hi hk hkq
    have hkP : List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := (hP₁_qs hβ hi k).mp hkq
    have hP2_0 : P₂_poly β γ i k = 0 := by
      ext m
      rw [hP₂_poly_coeff, Polynomial.coeff_zero, ite_eq_right]
      intro hm
      have hlt : FPS.deg P_fps <
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a).length := by
        simp; dsimp [boundP] at hk; omega
      have h0 := FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hlt
      change (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff _ = 0 at h0
      rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hm)] at h0
      exact one_ne_zero h0
    have hpoly := hrow2_eq hβ hγ i k
    simp only [hkP, ↓reduceIte, hP2_0, zero_mul, add_zero, one_mul, Q₀_poly] at hpoly
    ext j
    have hc := congrArg (fun f : ℤ[X] => f.coeff j) hpoly
    rw [coeff_finset_sum_X_pow_to', coeff_finset_sum_X_pow_to'] at hc
    by_cases hj1 : j ∈ Y₂ β γ i k <;> by_cases hj2 : j ∈ cf.Q₀ <;> simp [hj1, hj2] at hc ⊢
  let u : UnaryRightData A a :=
    { order := cf.order
      horder_pos := cf.horder_pos
      P₀ := cf.P₀
      Q₀ := cf.Q₀
      interval_fact := cf.interval_fact
      Y₁ := Y₁
      Y₁_comp := hY₁_comp
      Y₂ := Y₂
      Y₂_comp := hY₂_comp
      Y₂_cutoff := boundP
      Y₂_canonical := hY₂_canon }
  have hP₁_iff : ∀ {i : ℕ} {β : A}, β ≠ a → ∀ k,
      k ∈ u.P₁_row i β ↔ List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := by
    intro i β hβ k
    rw [u.mem_P₁_row_iff hβ k]
    constructor
    · rintro ⟨hi, hkq⟩; exact (hP₁_qs hβ hi k).mp hkq
    · intro hkP
      by_cases hi : i ∈ cf.P₀
      · exact ⟨hi, (hP₁_qs hβ hi k).mpr hkP⟩
      · exact absurd hkP ((hP₁_not_mem hβ hi).2 k)
  have hP₂_iff : ∀ {i k : ℕ} {β γ : A}, β ≠ a → γ ≠ a → ∀ m,
      m ∈ u.P₂_row i k β γ ↔
        List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∈ cf.P := by
    intro i k β γ hβ hγ m
    rw [u.mem_P₂_row_iff hβ hγ m, hP₁_iff hβ k]
    constructor
    · rintro ⟨hkP, hmq⟩
      have hi : i ∈ cf.P₀ := ((u.mem_P₁_row_iff hβ k).mp ((hP₁_iff hβ k).mpr hkP)).1
      have hkq : k ∈ quotientSupport cf.order cf.P₀ (Y₁ β i) :=
        ((u.mem_P₁_row_iff hβ k).mp ((hP₁_iff hβ k).mpr hkP)).2
      exact (hP₂_qs hβ hγ hi hkq m).mp hmq
    · intro hmP
      by_cases hkP : List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P
      · have hi : i ∈ cf.P₀ := ((u.mem_P₁_row_iff hβ k).mp ((hP₁_iff hβ k).mpr hkP)).1
        have hkq : k ∈ quotientSupport cf.order cf.P₀ (Y₁ β i) :=
          ((u.mem_P₁_row_iff hβ k).mp ((hP₁_iff hβ k).mpr hkP)).2
        exact ⟨hkP, (hP₂_qs hβ hγ hi hkq m).mpr hmP⟩
      · exact absurd hmP ((hP₂_not_mem hβ hγ hkP).2 m)
  refine ⟨u, rfl, rfl, rfl, fun w => ?_, fun hcap2 => ?_⟩
  · have hdegP : nonADeg a P_fps ≤ 2 := by
      have := cf.deg_sum_le; dsimp [P_fps]; omega
    have hP3 : nonALayer a P_fps 3 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_P (by dsimp [P_fps] at hdegP ⊢; omega)
    rcases lt_or_ge 3 (nonACount a w) with hgt | hle
    · constructor
      · intro hwC
        exfalso
        have hlt : 3 < nonACount a w := hgt
        exact absurd hwC (fun hw => by
          have := cf.nonACount_le_three hw; omega)
      · intro hw_u
        exfalso
        unfold memWord at hw_u
        rcases hcw : nonACount a w with _ | _ | _ | _ | k
        all_goals try omega
        rw [hcw] at hw_u; exact hw_u
    · have hlt4 : nonACount a w < 4 := Nat.lt_succ_of_le hle
      interval_cases hcw : nonACount a w
      · obtain ⟨r, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hcw
        simp only [memWord, nonACount_replicate_self, u]
        rw [cf.pure_mem_iff r]
        constructor
        · rintro rfl; rfl
        · intro h; have hl := congrArg List.length h; simp at hl; exact hl
      · obtain ⟨i, β, j, hβ, rfl⟩ := (nonACount_eq_one_iff a w).mp hcw
        let w := List.replicate i a ++ [β] ++ List.replicate j a
        simp only [memWord, nonACount_append, nonACount_replicate_self,
          nonACount_singleton_of_ne hβ, zero_add, add_zero, u]
        constructor
        · intro hwC
          have hjY : j ∈ Y₁ β i := (hY₁_mem β i j).mpr hwC
          have hi : i ∈ cf.P₀ := by
            by_contra hnot; exact (hP₁_not_mem hβ hnot).1 j hjY
          exact ⟨i, β, j, hβ, rfl, hi, hjY⟩
        · rintro ⟨i', β', j', hβ', heq, _, hj'⟩
          obtain ⟨hi, hβ_eq, htail⟩ := replicate_append_marker_inj hβ hβ' heq
          have hj_len := congrArg List.length htail; simp at hj_len
          subst hi hβ_eq hj_len
          exact (hY₁_mem β i j).mp hj'
      · obtain ⟨i, β, k, γ, j, hβ, hγ, rfl⟩ := (nonACount_eq_two_iff a w).mp hcw
        let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
        simp only [memWord, List.append_assoc, nonACount_append, nonACount_replicate_self,
          nonACount_singleton_of_ne hβ, nonACount_singleton_of_ne hγ, zero_add, add_zero, u]
        constructor
        · intro hwC
          have hjY : j ∈ Y₂ β γ i k := (hY₂_mem β γ i k j).mpr (by simpa [List.append_assoc] using hwC)
          have hkP : List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := by
            by_contra hnot; exact (hP₂_not_mem hβ hγ hnot).1 j hjY
          exact ⟨i, β, k, γ, j, hβ, hγ, by simp, (hP₁_iff hβ k).mpr hkP, hjY⟩
        · rintro ⟨i', β', k', γ', j', hβ', hγ', heq, _, hj'⟩
          have heq' : List.replicate i a ++ [β] ++
                (List.replicate k a ++ [γ] ++ List.replicate j a) =
              List.replicate i' a ++ [β'] ++
                (List.replicate k' a ++ [γ'] ++ List.replicate j' a) := by
            simpa [List.append_assoc] using heq
          obtain ⟨hi, hβ_eq, htail1⟩ := replicate_append_marker_inj hβ hβ' heq'
          obtain ⟨hk_len, hγ_eq, htail2⟩ := replicate_append_marker_inj hγ hγ' htail1
          have hj_len := congrArg List.length htail2; simp at hj_len
          subst hi hβ_eq hk_len hγ_eq hj_len
          simpa [List.append_assoc] using (hY₂_mem β γ i k j).mp hj'
      · obtain ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl⟩ := (nonACount_eq_three_iff a w).mp hcw
        let u_pref := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a
        let w := u_pref ++ [δ] ++ List.replicate j a
        have hbw : nonACount a w = 3 := by simp [w, u_pref, hβ, hγ, hδ]
        have hu_b : nonACount a u_pref = 2 := by simp [u_pref, hβ, hγ]
        have hlay3 := cf.nonALayer_char_3
        dsimp at hlay3
        change nonALayer a (FPS.char C : FPS A ℤ) 3 = _ at hlay3
        rw [nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega : nonADeg a (FPS.char (cf.Q : Set (List A))) < 1),
          hQ2, mul_zero, mul_zero, zero_add, add_zero] at hlay3
        have hw_coeff : (if w ∈ C then (1 : ℤ) else 0) =
            (if m ∈ u.P₂_row i k β γ then (1 : ℤ) else 0) * (if j ∈ cf.Q₀ then 1 else 0) := by
          rw [← FPS.char_coeff (R := ℤ), ← nonALayer_coeff_eq_self a (FPS.char C : FPS A ℤ) hbw, hlay3]
          have ht1 := coeff_nonALayer_B_nonALayer0 a P_fps Q_fps hu_b hδ j
          dsimp [w] at ht1 ⊢
          rw [ht1]
          have hPu : P_fps.coeff u_pref = if m ∈ u.P₂_row i k β γ then 1 else 0 := by
            simp only [P_fps, u_pref, FPS.char_coeff, Finset.mem_coe, hP₂_iff hβ hγ m]
          rw [hPu, hQ0_rep]
        simp only [memWord, List.append_assoc, nonACount_append,
          nonACount_replicate_self, nonACount_singleton_of_ne hβ,
          nonACount_singleton_of_ne hγ, nonACount_singleton_of_ne hδ, zero_add, add_zero, u]
        have hw_eq : (List.replicate i a ++ ([β] ++ (List.replicate k a ++ ([γ] ++ (List.replicate m a ++ ([δ] ++ List.replicate j a))))) ∈ C) ↔
            w ∈ C := by simp [w, u_pref, List.append_assoc]
        rw [hw_eq]
        constructor
        · intro hwC
          rw [ite_eq_left hwC] at hw_coeff
          have hmP : m ∈ u.P₂_row i k β γ := by
            by_contra hnot; simp [hnot] at hw_coeff
          have hjQ : j ∈ cf.Q₀ := by
            by_contra hnot; simp [hnot] at hw_coeff
          exact ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, by simp, hmP, hjQ⟩
        · rintro ⟨i', β', k', γ', m', δ', j', hβ', hγ', hδ', heq, hm', hj'⟩
          have heq' : List.replicate i a ++ [β] ++
                (List.replicate k a ++ [γ] ++ (List.replicate m a ++ [δ] ++ List.replicate j a)) =
              List.replicate i' a ++ [β'] ++
                (List.replicate k' a ++ [γ'] ++ (List.replicate m' a ++ [δ'] ++ List.replicate j' a)) := by
            simpa [List.append_assoc] using heq
          obtain ⟨hi, hβ_eq, htail1⟩ := replicate_append_marker_inj hβ hβ' heq'
          obtain ⟨hk_len, hγ_eq, htail2⟩ := replicate_append_marker_inj hγ hγ' htail1
          obtain ⟨hm_len, hδ_eq, htail3⟩ := replicate_append_marker_inj hδ hδ' htail2
          have hj_len := congrArg List.length htail3; simp at hj_len
          subst hi hβ_eq hk_len hγ_eq hm_len hδ_eq hj_len
          rw [ite_eq_left hm', ite_eq_left hj', mul_one] at hw_coeff
          by_contra hnot; rw [ite_eq_right hnot] at hw_coeff; exact zero_ne_one hw_coeff
  · intro β γ hβ hγ i k hi hkq
    have hP2_0 : P₂_poly β γ i k = 0 := by
      ext m
      rw [hP₂_poly_coeff, Polynomial.coeff_zero, ite_eq_right]
      intro hmP
      have h0Q : ([] : List A) ∈ cf.Q := cf.hQ0
      let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ++
        [β] ++ []
      have hwC : w ∈ C := by
        have hm' : m ∈ u.P₂_row i k β γ := (hP₂_iff hβ hγ m).mpr hmP
        have hw_b : nonACount a w = 3 := by simp [w, hβ, hγ]
        have hlay3 := cf.nonALayer_char_3
        dsimp at hlay3
        change nonALayer a (FPS.char C : FPS A ℤ) 3 = _ at hlay3
        rw [nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega : nonADeg a (FPS.char (cf.Q : Set (List A))) < 1),
          hQ2, mul_zero, mul_zero, zero_add, add_zero] at hlay3
        have ht1 := coeff_nonALayer_B_nonALayer0 a P_fps Q_fps (by simp [hβ, hγ] :
          nonACount a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a) = 2)
          hβ 0
        have hc : (FPS.char C : FPS A ℤ).coeff w = 1 := by
          rw [← nonALayer_coeff_eq_self a (FPS.char C : FPS A ℤ) hw_b, hlay3]
          simpa [w] using ht1.trans (by
            have hP1 : P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a) = 1 := by
              change (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff _ = 1
              exact FPS.char_coeff_mem (Finset.mem_coe.mpr hmP)
            have hQ1' : Q_fps.coeff (List.replicate 0 a) = 1 := by
              change (FPS.char (cf.Q : Set (List A)) : FPS A ℤ).coeff [] = 1
              exact FPS.char_coeff_mem (Finset.mem_coe.mpr h0Q)
            rw [hP1, hQ1', mul_one])
        by_contra hnot
        rw [FPS.char_coeff_not_mem hnot] at hc
        exact zero_ne_one hc
      have hle2 := hcap2 w hwC
      have h3 : nonACount a w = 3 := by simp [w, hβ, hγ]
      omega
    have hkP : List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := (hP₁_qs hβ hi k).mp hkq
    have hpoly := hrow2_eq hβ hγ i k
    simp only [hkP, ↓reduceIte, hP2_0, zero_mul, add_zero, one_mul, Q₀_poly] at hpoly
    ext j
    have hc := congrArg (fun f : ℤ[X] => f.coeff j) hpoly
    rw [coeff_finset_sum_X_pow_to', coeff_finset_sum_X_pow_to'] at hc
    dsimp only [u]
    by_cases hj1 : j ∈ Y₂ β γ i k <;> by_cases hj2 : j ∈ cf.Q₀ <;> simp [hj1, hj2] at hc ⊢

private lemma run_le_heightBound_one {A : Type*} [DecidableEq A] {a : A} {X : Set (List A)}
    (hX : X.Finite) {i j : ℕ} {β : A} (hβ : β ≠ a)
    (hw : List.replicate i a ++ [β] ++ List.replicate j a ∈ X) :
    i ≤ heightBound a X ∧ j ≤ heightBound a X := by
  have hwr : wordRuns a (List.replicate i a ++ [β] ++ List.replicate j a) = ([i, j], [β]) := by
    have h := wordRuns_buildWordFromRuns a [i, j] [β] rfl (fun b hb => by simp at hb; exact hb ▸ hβ)
    simpa [buildWordFromRuns, List.append_assoc] using h
  have hle := maxARun_le_heightBound (a := a) hX hw
  refine ⟨le_trans (mem_wordRuns_le_maxARun ?_) hle, le_trans (mem_wordRuns_le_maxARun ?_) hle⟩
  · rw [hwr]; simp
  · rw [hwr]; simp

private lemma run_le_heightBound_two {A : Type*} [DecidableEq A] {a : A} {X : Set (List A)}
    (hX : X.Finite) {i k j : ℕ} {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a)
    (hw : List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∈ X) :
    i ≤ heightBound a X ∧ k ≤ heightBound a X ∧ j ≤ heightBound a X := by
  have hwr : wordRuns a
      (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
      ([i, k, j], [β, γ]) := by
    have h := wordRuns_buildWordFromRuns a [i, k, j] [β, γ] rfl
      (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> assumption)
    simpa [buildWordFromRuns, List.append_assoc] using h
  have hle := maxARun_le_heightBound (a := a) hX hw
  refine ⟨le_trans (mem_wordRuns_le_maxARun ?_) hle,
    le_trans (mem_wordRuns_le_maxARun ?_) hle,
    le_trans (mem_wordRuns_le_maxARun ?_) hle⟩
  · rw [hwr]; simp
  · rw [hwr]; simp
  · rw [hwr]; simp

private lemma run_le_heightBound_three {A : Type*} [DecidableEq A] {a : A} {X : Set (List A)}
    (hX : X.Finite) {i k m j : ℕ} {β γ δ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (hδ : δ ≠ a)
    (hw : List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
        List.replicate m a ++ [δ] ++ List.replicate j a ∈ X) :
    i ≤ heightBound a X ∧ k ≤ heightBound a X ∧ m ≤ heightBound a X ∧ j ≤ heightBound a X := by
  have hwr : wordRuns a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
        List.replicate m a ++ [δ] ++ List.replicate j a) = ([i, k, m, j], [β, γ, δ]) := by
    have h := wordRuns_buildWordFromRuns a [i, k, m, j] [β, γ, δ] rfl
      (fun b hb => by simp at hb; rcases hb with rfl | rfl | rfl <;> assumption)
    simpa [buildWordFromRuns, List.append_assoc] using h
  have hle := maxARun_le_heightBound (a := a) hX hw
  refine ⟨le_trans (mem_wordRuns_le_maxARun ?_) hle,
    le_trans (mem_wordRuns_le_maxARun ?_) hle,
    le_trans (mem_wordRuns_le_maxARun ?_) hle,
    le_trans (mem_wordRuns_le_maxARun ?_) hle⟩
  · rw [hwr]; simp
  · rw [hwr]; simp
  · rw [hwr]; simp
  · rw [hwr]; simp

theorem transport_to_le_2H {A : Type*} [DecidableEq A] {a : A} {X : Set (List A)}
    (hXfin : X.Finite) (u : UnaryRightData A a) (hX : ∀ w ∈ X, u.memWord w) :
    ∃ u' : UnaryRightData A a,
      1 ≤ u'.order ∧ u'.order ≤ 2 * heightBound a X ∧
      (u.isCap2 → u'.isCap2) ∧ ∀ w ∈ X, u'.memWord w := by
  classical
  let H : ℕ := heightBound a X
  have hH : 1 ≤ H := one_le_heightBound a X
  suffices hgen : ∀ n : ℕ, ∀ u : UnaryRightData A a, u.order = n → (∀ w ∈ X, u.memWord w) →
      ∃ u' : UnaryRightData A a,
        1 ≤ u'.order ∧ u'.order ≤ 2 * H ∧ (u.isCap2 → u'.isCap2) ∧ ∀ w ∈ X, u'.memWord w from
    hgen u.order u rfl hX
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu_ord hXu
    subst hu_ord
    by_cases hle2H : u.order ≤ 2 * H
    · exact ⟨u, u.horder_pos, hle2H, id, hXu⟩
    have hgt2H : 2 * H < u.order := Nat.lt_of_not_ge hle2H
    have hord3 : 3 ≤ u.order := by omega
    obtain ⟨chain, hchain⟩ := (isIntervalFact_iff_mixedRadix u.order u.horder_pos u.P₀ u.Q₀).mp u.interval_fact
    have hchain_ne : chain ≠ [] := by
      intro hnil; subst hnil
      simp only [evalMixedRadix, Prod.mk.injEq] at hchain
      omega
    obtain ⟨rest, s, rfl⟩ := List.eq_nil_or_concat chain |>.resolve_left hchain_ne |> fun h => h
    have hrest_fact := (evalMixedRadix_isIntervalFact rest).2
    have hm : 1 ≤ (evalMixedRadix rest).1 := (evalMixedRadix_isIntervalFact rest).1
    let m : ℕ := (evalMixedRadix rest).1
    let I : Finset ℕ := (evalMixedRadix rest).2.1
    let J : Finset ℕ := (evalMixedRadix rest).2.2
    have hIJ : IsIntervalFact m I J := hrest_fact
    have hI_lt : ∀ i ∈ I, i < m := fun i hi => hIJ.lt_of_mem_left hm hi
    have hJ_lt : ∀ j ∈ J, j < m := fun j hj => hIJ.lt_of_mem_right hm hj
    -- Helper: transporting `u` to a strictly smaller `u'` preserving `≤ H` memberships
    have hreduce :
        ∀ (u' : UnaryRightData A a),
          u'.order < u.order →
          (∀ i ≤ H, i ∈ u'.P₀ ↔ i ∈ u.P₀) →
          (∀ j ≤ H, j ∈ u'.Q₀ ↔ j ∈ u.Q₀) →
          (∀ {β : A}, β ≠ a → ∀ i ≤ H, ∀ j ≤ H, i ∈ u.P₀ → (j ∈ u'.Y₁ β i ↔ j ∈ u.Y₁ β i)) →
          (∀ {β : A}, β ≠ a → ∀ i ≤ H, ∀ k ≤ H, k ∈ u'.P₁_row i β ↔ k ∈ u.P₁_row i β) →
          (∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ i ≤ H, ∀ k ≤ H, ∀ j ≤ H,
            k ∈ u.P₁_row i β → (j ∈ u'.Y₂ β γ i k ↔ j ∈ u.Y₂ β γ i k)) →
          (∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ i ≤ H, ∀ k ≤ H, ∀ m₀ ≤ H,
            m₀ ∈ u'.P₂_row i k β γ ↔ m₀ ∈ u.P₂_row i k β γ) →
          (u.isCap2 → u'.isCap2) →
          ∃ u'' : UnaryRightData A a,
            1 ≤ u''.order ∧ u''.order ≤ 2 * H ∧ (u.isCap2 → u''.isCap2) ∧ ∀ w ∈ X, u''.memWord w := by
      intro u' hord_lt hP₀_H hQ₀_H hY₁_H hP₁_H hY₂_H hP₂_H hcap2_pres
      have hXu' : ∀ w ∈ X, u'.memWord w := by
        intro w hwX
        have hwu := hXu w hwX
        dsimp only [memWord] at hwu ⊢
        rcases hcw : nonACount a w with _ | _ | _ | _ | k
        all_goals try (rw [hcw] at hwu; exact hwu)
        · rw [hcw] at hwu
          exfalso
          have hrep := hwu
          have hlen := congrArg List.length hrep
          simp only [List.length_replicate] at hlen
          have hmax : maxARun a w ≤ H := maxARun_le_heightBound hXfin hwX
          have hrun : w.length ≤ maxARun a w := by
            rw [hrep]
            have hwr : wordRuns a (List.replicate u.order a) = ([u.order], []) :=
              wordRuns_buildWordFromRuns a [u.order] [] rfl (by simp)
            have hm_le := mem_wordRuns_le_maxARun (a := a) (w := List.replicate u.order a) (r := u.order)
              (by rw [hwr]; simp)
            rw [List.length_replicate]; exact hm_le
          omega
        · rw [hcw] at hwu
          rcases hwu with ⟨i, β, j, hβ, rfl, hi, hj⟩
          obtain ⟨hiH, hjH⟩ := run_le_heightBound_one hXfin hβ hwX
          exact ⟨i, β, j, hβ, rfl, (hP₀_H i hiH).mpr hi, (hY₁_H hβ i hiH j hjH hi).mpr hj⟩
        · rw [hcw] at hwu
          rcases hwu with ⟨i, β, k, γ, j, hβ, hγ, rfl, hk, hj⟩
          obtain ⟨hiH, hkH, hjH⟩ := run_le_heightBound_two hXfin hβ hγ hwX
          exact ⟨i, β, k, γ, j, hβ, hγ, rfl,
            (hP₁_H hβ i hiH k hkH).mpr hk, (hY₂_H hβ hγ i hiH k hkH j hjH hk).mpr hj⟩
        · rw [hcw] at hwu
          rcases hwu with ⟨i, β, k, γ, m₀, δ, j, hβ, hγ, hδ, rfl, hm₀, hj⟩
          obtain ⟨hiH, hkH, hmH, hjH⟩ := run_le_heightBound_three hXfin hβ hγ hδ hwX
          exact ⟨i, β, k, γ, m₀, δ, j, hβ, hγ, hδ, rfl,
            (hP₂_H hβ hγ i hiH k hkH m₀ hmH).mpr hm₀, (hQ₀_H j hjH).mpr hj⟩
      obtain ⟨u'', hu''1, hu''2, hcap'', hXw''⟩ := ih u'.order hord_lt u' rfl hXu'
      exact ⟨u'', hu''1, hu''2, fun hc => hcap'' (hcap2_pres hc), hXw''⟩
    -- Now split on `s = MixedRadixStep.left r hr` vs `s = MixedRadixStep.right r hr`
    rw [List.concat_eq_append] at hchain
    cases s with
    | left r hr =>
      rw [evalMixedRadix_append_left] at hchain
      have hord_eq : u.order = m * r := (congrArg Prod.fst hchain).symm
      have hP₀_eq : u.P₀ = (I ×ˢ Finset.range r).image fun p => p.1 + m * p.2 :=
        (congrArg (fun x => x.2.1) hchain).symm
      have hQ₀_eq : u.Q₀ = J := (congrArg (fun x => x.2.2) hchain).symm
      have hY₁_mr : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ u.P₀ →
          IsLiftedComplement (m * r) ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) (u.Y₁ β i) := by
        intro β hβ i hi
        have := u.Y₁_comp hβ hi
        rwa [hord_eq, hP₀_eq] at this
      let k' : ℕ := H / m + 1
      have hk' : 1 ≤ k' := Nat.succ_pos _
      have hk'_lt_r : k' < r := by
        by_cases hmH : H < m
        · have hk'1 : k' = 1 := by dsimp [k']; rw [Nat.div_eq_of_lt hmH]
          omega
        · have hm_le_H : m ≤ H := Nat.le_of_not_lt hmH
          have hdiv := Nat.div_add_mod H m
          have hmk'_le : m * k' ≤ 2 * H := by
            dsimp [k', m] at hdiv hm_le_H ⊢
            rw [Nat.mul_add, mul_one]
            linarith [hdiv, hm_le_H, Nat.zero_le (H % (evalMixedRadix rest).1)]
          rw [hord_eq] at hgt2H
          by_contra hge
          have hle : r ≤ k' := by omega
          have : m * r ≤ m * k' := Nat.mul_le_mul_left m hle
          linarith
      have hk'r : k' ≤ r := le_of_lt hk'_lt_r
      have hH_lt_mk' : H < m * k' := by
        have hdiv := Nat.div_add_mod H m
        have hmod := Nat.mod_lt H hm
        dsimp [k']; nlinarith
      have hmk' : 1 ≤ m * k' := by nlinarith
      let P₀' : Finset ℕ := (I ×ˢ Finset.range k').image fun p => p.1 + m * p.2
      have hIJ' : IsIntervalFact (m * k') P₀' J := hIJ.of_topStepLeft hm hk'
      have hP₀_sub : ∀ i ∈ P₀', i ∈ u.P₀ := fun i hi => by
        have hi_lt : i < m * k' := hIJ'.lt_of_mem_left hmk' hi
        rw [hP₀_eq]
        exact (mem_topStep_shrink_iff hm hk'r hI_lt hi_lt).mp hi
      let Y₁' : A → ℕ → Finset ℕ := fun β i =>
        if i ∈ u.P₀ then u.Y₁ β i else J
      have hY₁'_comp : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ P₀' → IsLiftedComplement (m * k') P₀' (Y₁' β i) := by
        intro β hβ i hi'
        have hiP : i ∈ u.P₀ := hP₀_sub i hi'
        dsimp only [Y₁']
        rw [ite_eq_left hiP]
        exact ((hY₁_mr hβ hiP).of_topStep_fixed hm (by omega : 1 ≤ r) hIJ).to_topStep_fixed hm hk' hIJ
      have hP₁_H_aux : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ P₀' → ∀ k ≤ H,
          (k ∈ quotientSupport (m * k') P₀' (Y₁' β i) ↔ k ∈ quotientSupport u.order u.P₀ (u.Y₁ β i)) := by
        intro β hβ i hi' k hkH
        have hiP : i ∈ u.P₀ := hP₀_sub i hi'
        dsimp only [Y₁']
        rw [ite_eq_left hiP]
        have h2 := quotientSupport_step2_fixed hm hk' hk'r hIJ (hY₁_mr hβ hiP) (lt_of_le_of_lt hkH hH_lt_mk')
        simpa [hord_eq, hP₀_eq] using h2
      let Y₂' : A → A → ℕ → ℕ → Finset ℕ := fun β γ i k =>
        if hcond : k ≤ H ∧ i ∈ P₀' ∧ k ∈ quotientSupport (m * k') P₀' (Y₁' β i) then
          u.Y₂ β γ i k
        else J
      have hY₂'_comp : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ}, i ∈ P₀' →
          k ∈ quotientSupport (m * k') P₀' (Y₁' β i) → IsLiftedComplement (m * k') P₀' (Y₂' β γ i k) := by
        intro β γ hβ hγ i k hi' hkq
        dsimp only [Y₂']
        split_ifs with hcond
        · have hiP : i ∈ u.P₀ := hP₀_sub i hi'
          have hkq_old := (hP₁_H_aux hβ hi' k hcond.1).mp hkq
          have hY2 := u.Y₂_comp hβ hγ hiP hkq_old
          rw [hord_eq, hP₀_eq] at hY2
          exact (hY2.of_topStep_fixed hm (by omega : 1 ≤ r) hIJ).to_topStep_fixed hm hk' hIJ
        · exact IsLiftedComplement.of_isIntervalFact hmk' hIJ'
      let u' : UnaryRightData A a :=
        { order := m * k'
          horder_pos := hmk'
          P₀ := P₀'
          Q₀ := J
          interval_fact := hIJ'
          Y₁ := Y₁'
          Y₁_comp := hY₁'_comp
          Y₂ := Y₂'
          Y₂_comp := hY₂'_comp
          Y₂_cutoff := H + 1
          Y₂_canonical := fun _ _ _ _ _ hk _ => by
            dsimp only [Y₂']; split_ifs with hcond <;> [omega; rfl] }
      refine hreduce u' (by rw [hord_eq]; exact Nat.mul_lt_mul_of_pos_left hk'_lt_r hm)
        (fun i hiH => by
          rw [hP₀_eq]
          change i ∈ P₀' ↔ i ∈ ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2)
          dsimp only [P₀', m]
          exact mem_topStep_shrink_iff hm hk'r hI_lt (lt_of_le_of_lt hiH hH_lt_mk'))
        (fun j _ => by rw [hQ₀_eq])
        (fun {β} hβ i _ j _ hiP => by dsimp only [u', Y₁']; rw [ite_eq_left hiP])
        (fun {β} hβ i hiH k hkH => by
          rw [u'.mem_P₁_row_iff hβ k, u.mem_P₁_row_iff hβ k]
          have hi_iff : i ∈ P₀' ↔ i ∈ u.P₀ := by
            rw [hP₀_eq]
            dsimp only [P₀', m]
            exact mem_topStep_shrink_iff hm hk'r hI_lt (lt_of_le_of_lt hiH hH_lt_mk')
          constructor
          · rintro ⟨hi', hkq⟩; exact ⟨hi_iff.mp hi', (hP₁_H_aux hβ hi' k hkH).mp hkq⟩
          · rintro ⟨hiP, hkq⟩
            have hi' := hi_iff.mpr hiP
            exact ⟨hi', (hP₁_H_aux hβ hi' k hkH).mpr hkq⟩)
        (fun {β γ} hβ hγ i hiH k hkH j _ hk_row => by
          have hiP := ((u.mem_P₁_row_iff hβ k).mp hk_row).1
          have hkq_old := ((u.mem_P₁_row_iff hβ k).mp hk_row).2
          have hi' : i ∈ P₀' := by
            rw [hP₀_eq] at hiP
            exact (mem_topStep_shrink_iff hm hk'r hI_lt (lt_of_le_of_lt hiH hH_lt_mk')).mpr hiP
          have hkq_new := (hP₁_H_aux hβ hi' k hkH).mpr hkq_old
          dsimp only [u', Y₂']
          rw [dite_eq_left ⟨hkH, hi', hkq_new⟩])
        (fun {β γ} hβ hγ i hiH k hkH m₀ hm₀H => by
          rw [u'.mem_P₂_row_iff hβ hγ m₀, u.mem_P₂_row_iff hβ hγ m₀]
          have hi_iff : i ∈ P₀' ↔ i ∈ u.P₀ := by
            rw [hP₀_eq]
            dsimp only [P₀', m]
            exact mem_topStep_shrink_iff hm hk'r hI_lt (lt_of_le_of_lt hiH hH_lt_mk')
          have hp1_iff : k ∈ u'.P₁_row i β ↔ k ∈ u.P₁_row i β := by
            rw [u'.mem_P₁_row_iff hβ k, u.mem_P₁_row_iff hβ k]
            constructor
            · rintro ⟨hi', hkq⟩; exact ⟨hi_iff.mp hi', (hP₁_H_aux hβ hi' k hkH).mp hkq⟩
            · rintro ⟨hiP, hkq⟩
              have hi' := hi_iff.mpr hiP
              exact ⟨hi', (hP₁_H_aux hβ hi' k hkH).mpr hkq⟩
          constructor
          · rintro ⟨hk'_mem, hmq⟩
            have hk := hp1_iff.mp hk'_mem
            refine ⟨hk, ?_⟩
            have hi' := ((u'.mem_P₁_row_iff hβ k).mp hk'_mem).1
            have hiP := hP₀_sub i hi'
            have hkq_new := ((u'.mem_P₁_row_iff hβ k).mp hk'_mem).2
            dsimp only [u', Y₂'] at hmq
            rw [dite_eq_left ⟨hkH, hi', hkq_new⟩] at hmq
            have hkq_old := (hP₁_H_aux hβ hi' k hkH).mp hkq_new
            have hY2 := u.Y₂_comp hβ hγ hiP hkq_old
            rw [hord_eq, hP₀_eq] at hY2
            have h2 := quotientSupport_step2_fixed hm hk' hk'r hIJ hY2 (lt_of_le_of_lt hm₀H hH_lt_mk')
            rw [← hord_eq, ← hP₀_eq] at h2
            exact h2.mp hmq
          · rintro ⟨hk, hmq⟩
            have hk'_mem := hp1_iff.mpr hk
            refine ⟨hk'_mem, ?_⟩
            have hi' := ((u'.mem_P₁_row_iff hβ k).mp hk'_mem).1
            have hiP := hP₀_sub i hi'
            have hkq_new := ((u'.mem_P₁_row_iff hβ k).mp hk'_mem).2
            dsimp only [u', Y₂']
            rw [dite_eq_left ⟨hkH, hi', hkq_new⟩]
            have hkq_old := (hP₁_H_aux hβ hi' k hkH).mp hkq_new
            have hY2 := u.Y₂_comp hβ hγ hiP hkq_old
            rw [hord_eq, hP₀_eq] at hY2
            have h2 := quotientSupport_step2_fixed hm hk' hk'r hIJ hY2 (lt_of_le_of_lt hm₀H hH_lt_mk')
            rw [← hord_eq, ← hP₀_eq] at h2
            exact h2.mpr hmq)
        (fun hcap2 => by
          intro β γ hβ hγ i k hi' hkq
          dsimp only [u', Y₂']
          split_ifs with hcond
          · rw [hcap2 hβ hγ (hP₀_sub i hi') ((hP₁_H_aux hβ hi' k hcond.1).mp hkq), hQ₀_eq]
          · rfl)
    | right r hr =>
      rw [evalMixedRadix_append_right] at hchain
      have hord_eq : u.order = m * r := (congrArg Prod.fst hchain).symm
      have hP₀_eq : u.P₀ = I := (congrArg (fun x => x.2.1) hchain).symm
      have hQ₀_eq : u.Q₀ = (J ×ˢ Finset.range r).image fun p => p.1 + m * p.2 :=
        (congrArg (fun x => x.2.2) hchain).symm
      have hY₁_mr : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ I → IsLiftedComplement (m * r) I (u.Y₁ β i) := by
        intro β hβ i hiI
        have := u.Y₁_comp hβ (hP₀_eq ▸ hiI)
        rwa [hord_eq, hP₀_eq] at this
      let k' : ℕ := H / m + 1
      have hk' : 1 ≤ k' := Nat.succ_pos _
      have hH_lt_mk' : H < m * k' := by
        have := Nat.div_add_mod H m; have hmod := Nat.mod_lt H hm
        dsimp [k']; nlinarith
      have hk'_lt_r : k' < r := by
        by_cases hmH : H < m
        · have hk'1 : k' = 1 := by dsimp [k']; rw [Nat.div_eq_of_lt hmH]
          omega
        · have hm_le_H : m ≤ H := Nat.le_of_not_lt hmH
          have hdiv := Nat.div_add_mod H m
          have hmk'_le : m * k' ≤ 2 * H := by
            dsimp [k', m] at hdiv hm_le_H ⊢
            rw [Nat.mul_add, mul_one]
            linarith [hdiv, hm_le_H, Nat.zero_le (H % (evalMixedRadix rest).1)]
          rw [hord_eq] at hgt2H
          by_contra hge
          have hle : r ≤ k' := by omega
          have : m * r ≤ m * k' := Nat.mul_le_mul_left m hle
          linarith
      have hk'r : k' ≤ r := le_of_lt hk'_lt_r
      have hmk' : 1 ≤ m * k' := by nlinarith
      let Q₀' : Finset ℕ := (J ×ˢ Finset.range k').image fun p => p.1 + m * p.2
      have hIJ' : IsIntervalFact (m * k') I Q₀' := hIJ.of_topStepRight hm hk'
      let Y₁' : A → ℕ → Finset ℕ := fun β i => shrinkLiftedComplementRight m k' H (u.Y₁ β i)
      have hY₁'_spec : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ I →
          IsLiftedComplement (m * k') I (Y₁' β i) ∧
          (∀ y ∈ u.Y₁ β i, y < m * k' → y ∈ Y₁' β i) ∧
          (∀ y' ∈ Y₁' β i, y' ∈ u.Y₁ β i ∨ H < y') ∧
          (∀ y' ∈ Y₁' β i, y' < m * k' → y' ∈ u.Y₁ β i) ∧
          (∀ k < m * k', (∀ y' ∈ Y₁' β i, y' ≤ k → y' ∈ u.Y₁ β i) →
            (k ∈ quotientSupport (m * k') I (Y₁' β i) ↔ k ∈ quotientSupport (m * r) I (u.Y₁ β i))) :=
        fun hβ _ hiI => shrinkLiftedComplementRight_spec hm hk' hk'r hIJ (hY₁_mr hβ hiI)
      have hY₁'_comp : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ I → IsLiftedComplement (m * k') I (Y₁' β i) :=
        fun hβ _ hiI => (hY₁'_spec hβ hiI).1
      have hP₁_H_aux : ∀ {β : A}, β ≠ a → ∀ {i : ℕ}, i ∈ I → ∀ k ≤ H,
          (k ∈ quotientSupport (m * k') I (Y₁' β i) ↔ k ∈ quotientSupport u.order u.P₀ (u.Y₁ β i)) := by
        intro β hβ i hiI k hkH
        have hsp := hY₁'_spec hβ hiI
        have hsub : ∀ y' ∈ Y₁' β i, y' ≤ k → y' ∈ u.Y₁ β i := fun y' hy' hyk => by
          rcases hsp.2.2.1 y' hy' with hmem | hgt
          · exact hmem
          · omega
        have hq := hsp.2.2.2.2 k (lt_of_le_of_lt hkH hH_lt_mk') hsub
        simpa [hord_eq, hP₀_eq] using hq
      let Y₂' : A → A → ℕ → ℕ → Finset ℕ := fun β γ i k =>
        if hcond : k ≤ H ∧ i ∈ I ∧ k ∈ quotientSupport (m * k') I (Y₁' β i) then
          if u.Y₂ β γ i k = u.Q₀ then Q₀' else shrinkLiftedComplementRight m k' H (u.Y₂ β γ i k)
        else Q₀'
      have hY₂'_comp : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i k : ℕ}, i ∈ I →
          k ∈ quotientSupport (m * k') I (Y₁' β i) → IsLiftedComplement (m * k') I (Y₂' β γ i k) := by
        intro β γ hβ hγ i k hiI hkq
        dsimp only [Y₂']
        split_ifs with hcond hcanon
        · exact IsLiftedComplement.of_isIntervalFact hmk' hIJ'
        · have hkq_old := (hP₁_H_aux hβ hiI k hcond.1).mp hkq
          have hY2 := u.Y₂_comp hβ hγ (hP₀_eq ▸ hiI) hkq_old
          rw [hord_eq, hP₀_eq] at hY2
          exact (shrinkLiftedComplementRight_spec hm hk' hk'r hIJ hY2).1
        · exact IsLiftedComplement.of_isIntervalFact hmk' hIJ'
      let u' : UnaryRightData A a :=
        { order := m * k'
          horder_pos := hmk'
          P₀ := I
          Q₀ := Q₀'
          interval_fact := hIJ'
          Y₁ := Y₁'
          Y₁_comp := hY₁'_comp
          Y₂ := Y₂'
          Y₂_comp := hY₂'_comp
          Y₂_cutoff := H + 1
          Y₂_canonical := fun _ _ _ _ _ hk _ => by
            dsimp only [Y₂']; split_ifs with hcond hcanon <;> [omega; omega; rfl] }
      refine hreduce u' (by rw [hord_eq]; exact Nat.mul_lt_mul_of_pos_left hk'_lt_r hm)
        (fun i _ => by rw [hP₀_eq])
        (fun j hjH => by
          rw [hQ₀_eq]
          change j ∈ Q₀' ↔ j ∈ ((J ×ˢ Finset.range r).image fun p => p.1 + m * p.2)
          dsimp only [Q₀', m]
          exact mem_topStep_shrink_iff hm hk'r hJ_lt (lt_of_le_of_lt hjH hH_lt_mk'))
        (fun {β} hβ i _ j hjH hiP => by
          have hiI : i ∈ I := by rwa [← hP₀_eq]
          have hsp := hY₁'_spec hβ hiI
          have hj_lt := lt_of_le_of_lt hjH hH_lt_mk'
          exact ⟨fun hj' => hsp.2.2.2.1 j hj' hj_lt, fun hj => hsp.2.1 j hj hj_lt⟩)
        (fun {β} hβ i _ k hkH => by
          rw [u'.mem_P₁_row_iff hβ k, u.mem_P₁_row_iff hβ k, hP₀_eq]
          have haux : ∀ {hiI : i ∈ I},
              k ∈ quotientSupport (m * k') I (Y₁' β i) ↔ k ∈ quotientSupport u.order I (u.Y₁ β i) :=
            fun {hiI} => by simpa [hP₀_eq] using (hP₁_H_aux hβ hiI k hkH)
          constructor
          · rintro ⟨hiI, hkq⟩; exact ⟨hiI, (haux (hiI := hiI)).mp hkq⟩
          · rintro ⟨hiI, hkq⟩; exact ⟨hiI, (haux (hiI := hiI)).mpr hkq⟩)
        (fun {β γ} hβ hγ i _ k hkH j hjH hk_row => by
          have hiI : i ∈ I := by rw [← hP₀_eq]; exact ((u.mem_P₁_row_iff hβ k).mp hk_row).1
          have hkq_old := ((u.mem_P₁_row_iff hβ k).mp hk_row).2
          have hkq_new := (hP₁_H_aux hβ hiI k hkH).mpr hkq_old
          dsimp only [u', Y₂']
          rw [dite_eq_left ⟨hkH, hiI, hkq_new⟩]
          split_ifs with hcanon
          · rw [hcanon, hQ₀_eq]
            change j ∈ Q₀' ↔ j ∈ ((J ×ˢ Finset.range r).image fun p => p.1 + m * p.2)
            dsimp only [Q₀', m]
            exact mem_topStep_shrink_iff hm hk'r hJ_lt (lt_of_le_of_lt hjH hH_lt_mk')
          · have hY2 := u.Y₂_comp hβ hγ (hP₀_eq ▸ hiI) hkq_old
            rw [hord_eq, hP₀_eq] at hY2
            have hsp := shrinkLiftedComplementRight_spec hm hk' hk'r (cutoff := H) hIJ hY2
            have hj_lt := lt_of_le_of_lt hjH hH_lt_mk'
            exact ⟨fun hj' => hsp.2.2.2.1 j hj' hj_lt, fun hj => hsp.2.1 j hj hj_lt⟩)
        (fun {β γ} hβ hγ i _ k hkH m₀ hm₀H => by
          rw [u'.mem_P₂_row_iff hβ hγ m₀, u.mem_P₂_row_iff hβ hγ m₀]
          have hp1_iff : k ∈ u'.P₁_row i β ↔ k ∈ u.P₁_row i β := by
            rw [u'.mem_P₁_row_iff hβ k, u.mem_P₁_row_iff hβ k, hP₀_eq]
            have haux : ∀ {hiI : i ∈ I},
                k ∈ quotientSupport (m * k') I (Y₁' β i) ↔ k ∈ quotientSupport u.order I (u.Y₁ β i) :=
              fun {hiI} => by simpa [hP₀_eq] using (hP₁_H_aux hβ hiI k hkH)
            constructor
            · rintro ⟨hiI, hkq⟩; exact ⟨hiI, (haux (hiI := hiI)).mp hkq⟩
            · rintro ⟨hiI, hkq⟩; exact ⟨hiI, (haux (hiI := hiI)).mpr hkq⟩
          constructor
          · rintro ⟨hk'_mem, hmq⟩
            have hk := hp1_iff.mp hk'_mem
            refine ⟨hk, ?_⟩
            have hiI : i ∈ I := by rw [← hP₀_eq]; exact ((u.mem_P₁_row_iff hβ k).mp hk).1
            have hkq_old := ((u.mem_P₁_row_iff hβ k).mp hk).2
            have hkq_new := (hP₁_H_aux hβ hiI k hkH).mpr hkq_old
            dsimp only [u', Y₂'] at hmq
            rw [dite_eq_left ⟨hkH, hiI, hkq_new⟩] at hmq
            split_ifs at hmq with hcanon
            · exfalso
              rw [mem_quotientSupport_iff hmk' (IsLiftedComplement.of_isIntervalFact hmk' hIJ') m₀] at hmq
              rcases hmq with ⟨q, hq, p, hp, hmod, hlt⟩
              have hsum_lt : q + p < m * k' := by rw [add_comm]; exact hIJ'.sum_lt hp hq
              have hm_lt : m₀ < m * k' := lt_trans hlt hsum_lt
              rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hm_lt] at hmod
              omega
            · have hY2 := u.Y₂_comp hβ hγ (hP₀_eq ▸ hiI) hkq_old
              rw [hord_eq, hP₀_eq] at hY2
              have hsp := shrinkLiftedComplementRight_spec hm hk' hk'r (cutoff := H) hIJ hY2
              have hsub : ∀ y' ∈ shrinkLiftedComplementRight m k' H (u.Y₂ β γ i k),
                  y' ≤ m₀ → y' ∈ u.Y₂ β γ i k := fun y' hy' hym => by
                rcases hsp.2.2.1 y' hy' with hmem | hgt
                · exact hmem
                · omega
              have hq := hsp.2.2.2.2 m₀ (lt_of_le_of_lt hm₀H hH_lt_mk') hsub
              simpa [hord_eq, hP₀_eq] using hq.mp hmq
          · rintro ⟨hk, hmq⟩
            have hk'_mem := hp1_iff.mpr hk
            refine ⟨hk'_mem, ?_⟩
            have hiI : i ∈ I := by rw [← hP₀_eq]; exact ((u.mem_P₁_row_iff hβ k).mp hk).1
            have hkq_old := ((u.mem_P₁_row_iff hβ k).mp hk).2
            have hkq_new := (hP₁_H_aux hβ hiI k hkH).mpr hkq_old
            dsimp only [u', Y₂']
            rw [dite_eq_left ⟨hkH, hiI, hkq_new⟩]
            split_ifs with hcanon
            · exfalso
              rw [hcanon] at hmq
              rw [mem_quotientSupport_iff u.horder_pos (IsLiftedComplement.of_isIntervalFact u.horder_pos u.interval_fact) m₀] at hmq
              rcases hmq with ⟨q, hq, p, hp, hmod, hlt⟩
              have hsum_lt : q + p < u.order := by rw [add_comm]; exact u.interval_fact.sum_lt hp hq
              have hm_lt : m₀ < u.order := lt_trans hlt hsum_lt
              rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hm_lt] at hmod
              omega
            · have hY2 := u.Y₂_comp hβ hγ (hP₀_eq ▸ hiI) hkq_old
              rw [hord_eq, hP₀_eq] at hY2
              have hsp := shrinkLiftedComplementRight_spec hm hk' hk'r (cutoff := H) hIJ hY2
              have hsub : ∀ y' ∈ shrinkLiftedComplementRight m k' H (u.Y₂ β γ i k),
                  y' ≤ m₀ → y' ∈ u.Y₂ β γ i k := fun y' hy' hym => by
                rcases hsp.2.2.1 y' hy' with hmem | hgt
                · exact hmem
                · omega
              have hq := hsp.2.2.2.2 m₀ (lt_of_le_of_lt hm₀H hH_lt_mk') hsub
              rw [hP₀_eq] at hmq
              rw [← hord_eq] at hq
              exact hq.mpr hmq)
        (fun hcap2 => by
          intro β γ hβ hγ i k hiI hkq
          dsimp only [u', Y₂']
          split_ifs with hcond hcanon
          · rfl
          · exfalso; exact hcanon (hcap2 hβ hγ (hP₀_eq ▸ hiI) ((hP₁_H_aux hβ hiI k hcond.1).mp hkq))
          · rfl)

end UnaryRightData

end UnaryRightTransport

/-! ## Section 3: Balanced Chart Transport (`(1, 1)` case) -/

section BalancedChartTransport

private lemma coeff_finset_sum_X_pow_bc_to (S : Finset ℕ) (k : ℕ) :
    (S.sum fun i => (X : ℤ[X]) ^ i).coeff k = if k ∈ S then 1 else 0 :=
  coeff_finset_sum_X_pow_to S k

private lemma gapPoly_coeff_eq_of_le {L₁ L₂ M₁ M₂ : Finset ℕ} {bP₁ bP₂ bQ₁ bQ₂ : Prop}
    [Decidable bP₁] [Decidable bP₂] [Decidable bQ₁] [Decidable bQ₂] {k : ℕ}
    (hP : bP₁ ↔ bP₂) (hQ : bQ₁ ↔ bQ₂)
    (hL : ∀ r ≤ k, r ∈ L₁ ↔ r ∈ L₂) (hM : ∀ r ≤ k, r ∈ M₁ ↔ r ∈ M₂) :
    let lp₁ := L₁.sum fun r => (X : ℤ[X]) ^ r
    let mp₁ := M₁.sum fun r => (X : ℤ[X]) ^ r
    let lp₂ := L₂.sum fun r => (X : ℤ[X]) ^ r
    let mp₂ := M₂.sum fun r => (X : ℤ[X]) ^ r
    ((if bP₁ then mp₁ else 0) + (if bQ₁ then lp₁ else 0) + (X - 1) * lp₁ * mp₁).coeff k =
    ((if bP₂ then mp₂ else 0) + (if bQ₂ then lp₂ else 0) + (X - 1) * lp₂ * mp₂).coeff k := by
  intro lp₁ mp₁ lp₂ mp₂
  have hLc : ∀ r ≤ k, lp₁.coeff r = lp₂.coeff r := fun r hr => by
    simp only [lp₁, lp₂, coeff_finset_sum_X_pow_bc_to, hL r hr]
  have hMc : ∀ r ≤ k, mp₁.coeff r = mp₂.coeff r := fun r hr => by
    simp only [mp₁, mp₂, coeff_finset_sum_X_pow_bc_to, hM r hr]
  have hprod : ∀ t ≤ k, (lp₁ * mp₁).coeff t = (lp₂ * mp₂).coeff t := fun t ht => by
    rw [poly_coeff_mul_range_to, poly_coeff_mul_range_to]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [hLc r (by omega), hMc (t - r) (by omega)]
  have hsub1 : ((X - 1) * lp₁ * mp₁).coeff k = ((X - 1) * lp₂ * mp₂).coeff k := by
    have h1 : (X - 1) * lp₁ * mp₁ = X * (lp₁ * mp₁) - lp₁ * mp₁ := by ring
    have h2 : (X - 1) * lp₂ * mp₂ = X * (lp₂ * mp₂) - lp₂ * mp₂ := by ring
    rw [h1, h2, Polynomial.coeff_sub, Polynomial.coeff_sub, hprod k le_rfl]
    cases k with
    | zero => simp only [Polynomial.coeff_X_mul_zero]
    | succ k' => rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, hprod k' (by omega)]
  have hp1 : (if bP₁ then mp₁ else 0).coeff k = (if bP₂ then mp₂ else 0).coeff k := by
    by_cases hp : bP₁
    · simp only [hp, hP.mp hp, ↓reduceIte, hMc k le_rfl]
    · simp only [hp, mt hP.mpr hp, ↓reduceIte]
  have hq1 : (if bQ₁ then lp₁ else 0).coeff k = (if bQ₂ then lp₂ else 0).coeff k := by
    by_cases hq : bQ₁
    · simp only [hq, hQ.mp hq, ↓reduceIte, hLc k le_rfl]
    · simp only [hq, mt hQ.mpr hq, ↓reduceIte]
  simp only [Polynomial.coeff_add, hp1, hq1, hsub1]

private lemma C₂_cell_iff_gap_coeff {A : Type*} [DecidableEq A] {a : A}
    (bc : BalancedChart A a) {i j : ℕ} {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (k : ℕ) :
    let L : ℤ[X] := (bc.P₁_row i β).sum fun r => (X : ℤ[X]) ^ r
    let M : ℤ[X] := (bc.Q₁_col γ j).sum fun r => (X : ℤ[X]) ^ r
    let E : ℤ[X] := (if i ∈ bc.P₀ then M else 0) + (if j ∈ bc.Q₀ then L else 0) +
      (X - 1) * L * M
    E.coeff k = 1 ↔ bc.C₂_cell i β k γ j :=
  (bc.eq_gap_poly hβ hγ (i := i) (j := j)).2.2.2.2 k

private def shiftHighLifts (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (cutoff : ℕ)
    (Y : Finset ℕ) : Finset ℕ :=
  Y.image fun y => if P y then y else y + N * (cutoff + 1)

private lemma shiftHighLifts_spec {N : ℕ} (hN : 1 ≤ N) {I J Y : Finset ℕ}
    (hIJ : IsIntervalFact N I J) (hY : IsLiftedComplement N I Y)
    (P : ℕ → Prop) [DecidablePred P] (cutoff : ℕ) :
    let Y' := shiftHighLifts N P cutoff Y
    IsLiftedComplement N I Y' ∧
    (∀ y ∈ Y, P y → y ∈ Y') ∧
    (∀ y' ∈ Y', (y' ∈ Y ∧ P y') ∨ (cutoff < y' ∧ N ≤ y')) ∧
    (∀ y' ∈ Y', y' ≤ cutoff → y' ∈ Y ∧ P y') ∧
    (∀ k < N, (∀ y ∈ Y, y ≤ k → P y) →
      (k ∈ quotientSupport N I Y' ↔ k ∈ quotientSupport N I Y)) := by
  intro Y'
  have hY' : IsLiftedComplement N I Y' := by
    refine hY.lift_mod_congr hN (fun y => if P y then y else y + N * (cutoff + 1)) ?_
    intro y _
    split_ifs <;> simp [Nat.add_mul_mod_self_left]
  have hkeep : ∀ y ∈ Y, P y → y ∈ Y' := fun y hy hPy =>
    Finset.mem_image.mpr ⟨y, hy, ite_eq_left hPy⟩
  have hsplit : ∀ y' ∈ Y', (y' ∈ Y ∧ P y') ∨ (cutoff < y' ∧ N ≤ y') := by
    intro y' hy'
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    by_cases hPy : P y
    · simp only [ite_eq_left hPy]; exact Or.inl ⟨hy, hPy⟩
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [ite_eq_right hPy]
        have h1 : cutoff + 1 ≤ N * (cutoff + 1) := Nat.le_mul_of_pos_left (cutoff + 1) hN
        omega
      · simp only [ite_eq_right hPy]
        have h1 : N ≤ N * (cutoff + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos cutoff)
        omega
  have hlow : ∀ y' ∈ Y', y' ≤ cutoff → y' ∈ Y ∧ P y' := fun y' hy' hle => by
    rcases hsplit y' hy' with hmem | hgt
    · exact hmem
    · omega
  have hqs : ∀ k < N, (∀ y ∈ Y, y ≤ k → P y) →
      (k ∈ quotientSupport N I Y' ↔ k ∈ quotientSupport N I Y) := by
    intro k hk hPk
    rw [quotientSupport_lt_order_iff hN hIJ hY' hk,
      quotientSupport_lt_order_iff hN hIJ hY hk]
    constructor
    · rintro hnot ⟨p, hp, y, hy, hpy⟩
      have hPy := hPk y hy (by omega)
      exact hnot ⟨p, hp, y, hkeep y hy hPy, hpy⟩
    · rintro hnot ⟨p, hp, y', hy', hpy⟩
      rcases hsplit y' hy' with ⟨hy, _⟩ | ⟨_, hNle⟩
      · exact hnot ⟨p, hp, y', hy, hpy⟩
      · omega
  exact ⟨hY', hkeep, hsplit, hlow, hqs⟩

theorem BalancedChart.transport_to_le_2H {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    (X : Set (List A)) (hXfin : X.Finite)
    (bc : BalancedChart A a) (hX : ∀ w ∈ X, bc.memWord w) :
    ∃ bc' : BalancedChart A a,
      1 ≤ bc'.order ∧ bc'.order ≤ 2 * heightBound a X ∧ ∀ w ∈ X, bc'.memWord w := by
  classical
  let H : ℕ := heightBound a X
  have hH : 1 ≤ H := one_le_heightBound a X
  change ∃ bc' : BalancedChart A a, 1 ≤ bc'.order ∧ bc'.order ≤ 2 * H ∧ ∀ w ∈ X, bc'.memWord w
  have hind : ∀ N : ℕ, ∀ (bc : BalancedChart A a), bc.order = N → (∀ w ∈ X, bc.memWord w) →
      ∃ bc' : BalancedChart A a, 1 ≤ bc'.order ∧ bc'.order ≤ 2 * H ∧ ∀ w ∈ X, bc'.memWord w := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      rintro bc rfl hXbc
      by_cases hle2H : bc.order ≤ 2 * H
      · exact ⟨bc, bc.horder_pos, hle2H, hXbc⟩
      have hgt2H : 2 * H < bc.order := Nat.lt_of_not_ge hle2H
      obtain ⟨chain, hchain⟩ :=
        (isIntervalFact_iff_mixedRadix bc.order bc.horder_pos bc.P₀ bc.Q₀).mp bc.interval_fact
      have hchain_ne : chain ≠ [] := by
        intro hnil; subst hnil
        simp only [evalMixedRadix, Prod.mk.injEq] at hchain
        omega
      obtain ⟨rest, s, rfl⟩ := List.eq_nil_or_concat chain |>.resolve_left hchain_ne
      have hrest_fact := (evalMixedRadix_isIntervalFact rest).2
      have hm : 1 ≤ (evalMixedRadix rest).1 := (evalMixedRadix_isIntervalFact rest).1
      let m : ℕ := (evalMixedRadix rest).1
      let I : Finset ℕ := (evalMixedRadix rest).2.1
      let J : Finset ℕ := (evalMixedRadix rest).2.2
      have hIJ : IsIntervalFact m I J := hrest_fact
      have hI_lt : ∀ i ∈ I, i < m := fun i hi => hIJ.lt_of_mem_left hm hi
      have hJ_lt : ∀ j ∈ J, j < m := fun j hj => hIJ.lt_of_mem_right hm hj
      have hreduce :
          ∀ (bc' : BalancedChart A a),
            bc'.order < bc.order →
            (∀ i ≤ H, i ∈ bc'.P₀ ↔ i ∈ bc.P₀) →
            (∀ j ≤ H, j ∈ bc'.Q₀ ↔ j ∈ bc.Q₀) →
            (∀ {β : A}, β ≠ a → ∀ i ≤ H, ∀ j ≤ H, bc'.C₁_cell i β j ↔ bc.C₁_cell i β j) →
            (∀ {β : A}, β ≠ a → ∀ i ≤ H, ∀ k ≤ H, k ∈ bc'.P₁_row i β ↔ k ∈ bc.P₁_row i β) →
            (∀ {γ : A}, γ ≠ a → ∀ j ≤ H, ∀ m₀ ≤ H, m₀ ∈ bc'.Q₁_col γ j ↔ m₀ ∈ bc.Q₁_col γ j) →
            ∃ bc'' : BalancedChart A a,
              1 ≤ bc''.order ∧ bc''.order ≤ 2 * H ∧ ∀ w ∈ X, bc''.memWord w := by
        intro bc' hord_lt hP₀_H hQ₀_H hC₁_H hP₁_H hQ₁_H
        have hXbc' : ∀ w ∈ X, bc'.memWord w := by
          intro w hwX
          have hwb := hXbc w hwX
          dsimp only [BalancedChart.memWord] at hwb ⊢
          rcases hcw : nonACount a w with _ | _ | _ | _ | k
          all_goals try (rw [hcw] at hwb; exact hwb)
          · rw [hcw] at hwb
            exfalso
            have hrep := hwb
            have hlen := congrArg List.length hrep
            simp only [List.length_replicate] at hlen
            have hmax : maxARun a w ≤ H := maxARun_le_heightBound hXfin hwX
            have hrun : w.length ≤ maxARun a w := by
              rw [hrep]
              have hwr : wordRuns a (List.replicate bc.order a) = ([bc.order], []) :=
                wordRuns_buildWordFromRuns a [bc.order] [] rfl (by simp)
              have hm_le := mem_wordRuns_le_maxARun (a := a) (w := List.replicate bc.order a)
                (r := bc.order) (by rw [hwr]; simp)
              rw [List.length_replicate]; exact hm_le
            omega
          · rw [hcw] at hwb
            rcases hwb with ⟨i, β, j, hβ, rfl, hcell⟩
            obtain ⟨hiH, hjH⟩ := UnaryRightData.run_le_heightBound_one hXfin hβ hwX
            exact ⟨i, β, j, hβ, rfl, (hC₁_H hβ i hiH j hjH).mpr hcell⟩
          · rw [hcw] at hwb
            rcases hwb with ⟨i, β, k, γ, j, hβ, hγ, rfl, hcell⟩
            obtain ⟨hiH, hkH, hjH⟩ := UnaryRightData.run_le_heightBound_two hXfin hβ hγ hwX
            refine ⟨i, β, k, γ, j, hβ, hγ, rfl, ?_⟩
            refine (C₂_cell_iff_gap_coeff bc' hβ hγ k (i := i) (j := j)).mp ?_
            have hc := (C₂_cell_iff_gap_coeff bc hβ hγ k (i := i) (j := j)).mpr hcell
            rwa [gapPoly_coeff_eq_of_le (hP₀_H i hiH) (hQ₀_H j hjH)
              (fun r hr => hP₁_H hβ i hiH r (le_trans hr hkH))
              (fun r hr => hQ₁_H hγ j hjH r (le_trans hr hkH))]
          · rw [hcw] at hwb
            rcases hwb with ⟨i, β, k, γ, m₀, δ, j, hβ, hγ, hδ, rfl, hm_cell, hj_cell⟩
            obtain ⟨hiH, hkH, hmH, hjH⟩ := UnaryRightData.run_le_heightBound_three hXfin hβ hγ hδ hwX
            exact ⟨i, β, k, γ, m₀, δ, j, hβ, hγ, hδ, rfl,
              (hP₁_H hβ i hiH k hkH).mpr hm_cell, (hQ₁_H hδ j hjH m₀ hmH).mpr hj_cell⟩
        exact ih bc'.order hord_lt bc' rfl hXbc'
      rw [List.concat_eq_append] at hchain
      cases s with
      | left r hr =>
        rw [evalMixedRadix_append_left] at hchain
        have hord_eq : bc.order = m * r := (congrArg Prod.fst hchain).symm
        have hP₀_eq : bc.P₀ = (I ×ˢ Finset.range r).image fun p => p.1 + m * p.2 :=
          (congrArg (fun x => x.2.1) hchain).symm
        have hQ₀_eq : bc.Q₀ = J := (congrArg (fun x => x.2.2) hchain).symm
        have hT_mr : ∀ {γ : A}, γ ≠ a → ∀ {j : ℕ}, j ∈ J →
            IsLiftedComplement (m * r) J (bc.T γ j) := by
          intro γ hγ j hjJ
          have := bc.T_comp hγ (hQ₀_eq ▸ hjJ)
          rwa [hord_eq, hQ₀_eq] at this
        have hV_mr : ∀ {β : A}, β ≠ a → ∀ i : ℕ,
            IsLiftedComplement (m * r) ((I ×ˢ Finset.range r).image fun p => p.1 + m * p.2) (bc.V β i) := by
          intro β hβ i
          have := bc.V_comp hβ i
          rwa [hord_eq, hP₀_eq] at this
        let k' : ℕ := H / m + 1
        have hk' : 1 ≤ k' := Nat.succ_pos _
        have hk'_lt_r : k' < r := by
          by_cases hmH : H < m
          · have hk'1 : k' = 1 := by dsimp [k']; rw [Nat.div_eq_of_lt hmH]
            omega
          · have hm_le_H : m ≤ H := Nat.le_of_not_lt hmH
            have hdiv := Nat.div_add_mod H m
            have hmk'_le : m * k' ≤ 2 * H := by
              dsimp [k', m] at hdiv hm_le_H ⊢
              rw [Nat.mul_add, mul_one]
              linarith [hdiv, hm_le_H, Nat.zero_le (H % (evalMixedRadix rest).1)]
            rw [hord_eq] at hgt2H
            by_contra hge
            have hle : r ≤ k' := by omega
            have : m * r ≤ m * k' := Nat.mul_le_mul_left m hle
            linarith
        have hk'r : k' ≤ r := le_of_lt hk'_lt_r
        have hH_lt_mk' : H < m * k' := by
          have hdiv := Nat.div_add_mod H m
          have hmod := Nat.mod_lt H hm
          dsimp [k']; nlinarith
        have hmk' : 1 ≤ m * k' := by nlinarith
        have hmr : 1 ≤ m * r := by nlinarith
        obtain ⟨P₀', hP₀'_eq⟩ : ∃ P₀' : Finset ℕ,
            P₀' = (I ×ˢ Finset.range k').image fun p => p.1 + m * p.2 := ⟨_, rfl⟩
        have hIJ' : IsIntervalFact (m * k') P₀' J := by
          rw [hP₀'_eq]; exact hIJ.of_topStepLeft hm hk'
        obtain ⟨T', hT'_spec⟩ : ∃ T' : A → ℕ → Finset ℕ,
            ∀ {γ : A}, γ ≠ a → ∀ {j : ℕ}, j ∈ J →
              IsLiftedComplement (m * k') J (T' γ j) ∧
              (∀ t : ℕ, t < m * k' → (t ∈ T' γ j ↔ t ∈ bc.T γ j)) ∧
              (∀ (D_low : Finset ℕ),
                (∀ v ∈ D_low, ∀ t ∈ bc.T γ j, ∀ t' ∈ bc.T γ j, ∀ b₀ ∈ J,
                  (t + v) % (m * r) = (t' + b₀) % (m * r) → t' + b₀ ≤ t + v) →
                ∀ v ∈ D_low, ∀ t ∈ T' γ j, ∀ t' ∈ T' γ j, ∀ b₀ ∈ J,
                  (t + v) % (m * k') = (t' + b₀) % (m * k') → t' + b₀ ≤ t + v) :=
          ⟨fun γ j => shrinkChartT m r k' (bc.T γ j),
            fun hγ _ hjJ => shrinkChartT_spec hm hk' hk'r hIJ (hT_mr hγ hjJ)⟩
        obtain ⟨cutoff, hcut_gt_H, hcut_tb⟩ : ∃ cutoff : ℕ,
            H < cutoff ∧
            (∀ {γ : A}, γ ≠ a → ∀ {j : ℕ}, j ∈ J →
              ∀ t' ∈ T' γ j, ∀ b₀ ∈ J, t' + b₀ ≤ cutoff) := by
          refine ⟨H + (Finset.univ.erase a ×ˢ J).sup (fun p => (T' p.1 p.2).sup id) +
              J.sup id + 1, by omega, ?_⟩
          intro γ hγ j hjJ t' ht' b₀ hb₀
          have hmem_p : (γ, j) ∈ Finset.univ.erase a ×ˢ J :=
            Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hγ, Finset.mem_univ _⟩, hjJ⟩
          have ht'1 : t' ≤ (T' γ j).sup id := Finset.le_sup (f := id) ht'
          have ht'2 : (T' γ j).sup id ≤
              (Finset.univ.erase a ×ˢ J).sup (fun p => (T' p.1 p.2).sup id) :=
            Finset.le_sup (f := fun p : A × ℕ => (T' p.1 p.2).sup id) hmem_p
          have hb₀1 : b₀ ≤ J.sup id := Finset.le_sup (f := id) hb₀
          omega
        let P_pred : ℕ → Prop := fun y => y ≤ H ∨ y ∈ J
        obtain ⟨V', hV'_def⟩ : ∃ V' : A → ℕ → Finset ℕ,
            ∀ β i, V' β i = if i ≤ H then shiftHighLifts (m * k') P_pred cutoff (bc.V β i) else J :=
          ⟨_, fun _ _ => rfl⟩
        have hV'_base : ∀ {β : A}, β ≠ a → ∀ i : ℕ,
            IsLiftedComplement (m * k') P₀' (bc.V β i) := by
          intro β hβ i
          rw [hP₀'_eq]
          exact ((hV_mr hβ i).of_topStep_fixed hm (by omega : 1 ≤ r) hIJ).to_topStep_fixed hm hk' hIJ
        have hV'_comp : ∀ {β : A}, β ≠ a → ∀ i : ℕ, IsLiftedComplement (m * k') P₀' (V' β i) := by
          intro β hβ i
          rw [hV'_def]
          split_ifs
          · exact (shiftHighLifts_spec hmk' hIJ' (hV'_base hβ i) P_pred cutoff).1
          · exact IsLiftedComplement.of_isIntervalFact hmk' hIJ'
        have h_oneout : ∀ {β : A}, β ≠ a → ∀ (i : ℕ) {j : ℕ}, j ∈ J → i ∉ T' β j → j ∈ V' β i := by
          intro β hβ i j hjJ hi_not
          rw [hV'_def]
          split_ifs with hiH
          · have hi_lt : i < m * k' := lt_of_le_of_lt hiH hH_lt_mk'
            have hi_not_bc : i ∉ bc.T β j := by
              rwa [← (hT'_spec hβ hjJ).2.1 i hi_lt]
            have hjV : j ∈ bc.V β i := bc.oneout_fixed hβ i (hQ₀_eq ▸ hjJ) hi_not_bc
            exact (shiftHighLifts_spec hmk' hIJ' (hV'_base hβ i) P_pred cutoff).2.1 j hjV (Or.inr hjJ)
          · exact hjJ
        have h_order : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i : ℕ}, i ∉ P₀' → ∀ {j : ℕ}, j ∈ J →
            ∀ t ∈ T' γ j, ∀ v ∈ V' β i, ∀ t' ∈ T' γ j, ∀ b₀ ∈ J,
              (t + v) % (m * k') = (t' + b₀) % (m * k') → t' + b₀ ≤ t + v := by
          intro β γ hβ hγ i hiP' j hjJ t ht v hv t' ht' b₀ hb₀ heq_mod
          have hT'_comp := (hT'_spec hγ hjJ).1
          rw [hV'_def] at hv
          split_ifs at hv with hiH
          · have hi_lt : i < m * k' := lt_of_le_of_lt hiH hH_lt_mk'
            have hi_not_bc : i ∉ bc.P₀ := by
              rw [hP₀_eq]
              intro hi_mem
              apply hiP'
              rw [hP₀'_eq]
              exact (mem_topStep_shrink_iff hm hk'r hI_lt hi_lt).mpr hi_mem
            rcases (shiftHighLifts_spec hmk' hIJ' (hV'_base hβ i) P_pred cutoff).2.2.1 v hv with
              ⟨hvV, hPv⟩ | ⟨hcut_lt, _⟩
            · rcases hPv with hvH | hvJ
              · let D_low : Finset ℕ := (bc.V β i).filter (· ≤ H)
                have hvD : v ∈ D_low := Finset.mem_filter.mpr ⟨hvV, hvH⟩
                have hD_old : ∀ v₀ ∈ D_low, ∀ t₀ ∈ bc.T γ j, ∀ t₀' ∈ bc.T γ j, ∀ b₀' ∈ J,
                    (t₀ + v₀) % (m * r) = (t₀' + b₀') % (m * r) → t₀' + b₀' ≤ t₀ + v₀ := by
                  intro v₀ hv₀ t₀ ht₀ t₀' ht₀' b₀' hb₀' heq0
                  have hv₀V : v₀ ∈ bc.V β i := (Finset.mem_filter.mp hv₀).1
                  have heq_bc : (t₀ + v₀) % bc.order = (t₀' + b₀') % bc.order := by
                    simpa [hord_eq] using heq0
                  exact bc.order_cond hβ hγ hi_not_bc (hQ₀_eq ▸ hjJ) t₀ ht₀ v₀ hv₀V
                    t₀' ht₀' b₀' (hQ₀_eq ▸ hb₀') heq_bc
                exact (hT'_spec hγ hjJ).2.2 D_low hD_old v hvD t ht t' ht' b₀ hb₀ heq_mod
              · obtain ⟨ht_eq, hvb⟩ := hT'_comp.2 t ht v hvJ t' ht' b₀ hb₀ heq_mod
                subst ht_eq hvb; exact le_rfl
            · have hle_cut := hcut_tb hγ hjJ t' ht' b₀ hb₀
              omega
          · obtain ⟨ht_eq, hvb⟩ := hT'_comp.2 t ht v hv t' ht' b₀ hb₀ heq_mod
            subst ht_eq hvb; exact le_rfl
        let bc' : BalancedChart A a :=
          { order := m * k'
            horder_pos := hmk'
            P₀ := P₀'
            Q₀ := J
            interval_fact := hIJ'
            T := T'
            V := V'
            T_comp := @fun _ hγ _ hj => (hT'_spec hγ hj).1
            V_comp := hV'_comp
            V_cutoff := H + 1
            V_canonical := fun _ i hi => by rw [hV'_def, ite_eq_right (by omega)]
            oneout_fixed := h_oneout
            order_cond := h_order }
        refine hreduce bc' (by rw [hord_eq]; exact Nat.mul_lt_mul_of_pos_left hk'_lt_r hm)
          (fun i hiH => by
            change i ∈ P₀' ↔ i ∈ bc.P₀
            rw [hP₀_eq, hP₀'_eq]
            exact mem_topStep_shrink_iff hm hk'r hI_lt (lt_of_le_of_lt hiH hH_lt_mk'))
          (fun j _ => by change j ∈ J ↔ j ∈ bc.Q₀; rw [hQ₀_eq])
          (fun {β} hβ i hiH j hjH => by
            rw [bc'.C₁_cell_iff, bc.C₁_cell_iff]
            have hV_iff : j ∈ bc'.V β i ↔ j ∈ bc.V β i := by
              change j ∈ V' β i ↔ j ∈ bc.V β i
              rw [hV'_def, ite_eq_left hiH]
              have hsp := shiftHighLifts_spec hmk' hIJ' (hV'_base hβ i) P_pred cutoff
              constructor
              · intro hj'
                exact (hsp.2.2.2.1 j hj' (by omega)).1
              · intro hjV
                exact hsp.2.1 j hjV (Or.inl hjH)
            have hT_iff : j ∈ bc'.Q₀ → (i ∈ bc'.T β j ↔ i ∈ bc.T β j) := fun hjJ =>
              (hT'_spec hβ hjJ).2.1 i (lt_of_le_of_lt hiH hH_lt_mk')
            change (j ∈ V' β i ∧ ∀ h : j ∈ J, i ∈ T' β j) ↔
              (j ∈ bc.V β i ∧ ∀ h : j ∈ bc.Q₀, i ∈ bc.T β j)
            rw [hQ₀_eq, hV_iff]
            exact and_congr Iff.rfl (forall_congr' fun hjJ => hT_iff hjJ))
          (fun {β} hβ i hiH k hkH => by
            dsimp only [bc', BalancedChart.P₁_row]
            rw [hV'_def, ite_eq_left hiH]
            have hsp := shiftHighLifts_spec hmk' hIJ' (hV'_base hβ i) P_pred cutoff
            have hsub : ∀ y ∈ bc.V β i, y ≤ k → P_pred y := fun y _ hyk =>
              Or.inl (le_trans hyk hkH)
            have h1 := hsp.2.2.2.2 k (lt_of_le_of_lt hkH hH_lt_mk') hsub
            have h2 := quotientSupport_step2_fixed hm hk' hk'r hIJ (hV_mr hβ i)
              (lt_of_le_of_lt hkH hH_lt_mk')
            rw [hP₀'_eq] at h1
            rw [hP₀'_eq, hord_eq, hP₀_eq]
            exact h1.trans h2)
          (fun {γ} hγ j _ m₀ hm₀H => by
            dsimp only [bc', BalancedChart.Q₁_col]
            rw [hQ₀_eq]
            by_cases hjJ : j ∈ J
            · simp only [hjJ, ↓reduceIte]
              have hm₀_mk' : m₀ < m * k' := lt_of_le_of_lt hm₀H hH_lt_mk'
              have hm₀_mr : m₀ < m * r := lt_trans hm₀_mk' (Nat.mul_lt_mul_of_pos_left hk'_lt_r hm)
              have hIJ_mr : IsIntervalFact (m * r) bc.P₀ J := by
                rw [hP₀_eq]; exact hIJ.of_topStepLeft hm (by omega : 1 ≤ r)
              rw [hord_eq,
                quotientSupport_lt_order_iff hmk' hIJ'.comm (hT'_spec hγ hjJ).1 hm₀_mk',
                quotientSupport_lt_order_iff hmr hIJ_mr.comm (hT_mr hγ hjJ) hm₀_mr]
              refine not_congr ⟨?_, ?_⟩
              · rintro ⟨j', hj', t, ht', rfl⟩
                exact ⟨j', hj', t, ((hT'_spec hγ hjJ).2.1 t (by omega)).mp ht', rfl⟩
              · rintro ⟨j', hj', t, ht, rfl⟩
                exact ⟨j', hj', t, ((hT'_spec hγ hjJ).2.1 t (by omega)).mpr ht, rfl⟩
            · simp [hjJ])
      | right r hr =>
        rw [evalMixedRadix_append_right] at hchain
        have hord_eq : bc.order = m * r := (congrArg Prod.fst hchain).symm
        have hP₀_eq : bc.P₀ = I := (congrArg (fun x => x.2.1) hchain).symm
        have hQ₀_eq : bc.Q₀ = (J ×ˢ Finset.range r).image fun p => p.1 + m * p.2 :=
          (congrArg (fun x => x.2.2) hchain).symm
        have hT_mr : ∀ {γ : A}, γ ≠ a → ∀ {j : ℕ}, j ∈ bc.Q₀ →
            IsLiftedComplement (m * r) ((J ×ˢ Finset.range r).image fun p => p.1 + m * p.2) (bc.T γ j) := by
          intro γ hγ j hj
          have := bc.T_comp hγ hj
          rwa [hord_eq, hQ₀_eq] at this
        have hV_mr : ∀ {β : A}, β ≠ a → ∀ i : ℕ, IsLiftedComplement (m * r) I (bc.V β i) := by
          intro β hβ i
          have := bc.V_comp hβ i
          rwa [hord_eq, hP₀_eq] at this
        let k' : ℕ := H / m + 1
        have hk' : 1 ≤ k' := Nat.succ_pos _
        have hH_lt_mk' : H < m * k' := by
          have := Nat.div_add_mod H m; have hmod := Nat.mod_lt H hm
          dsimp [k']; nlinarith
        have hk'_lt_r : k' < r := by
          by_cases hmH : H < m
          · have hk'1 : k' = 1 := by dsimp [k']; rw [Nat.div_eq_of_lt hmH]
            omega
          · have hm_le_H : m ≤ H := Nat.le_of_not_lt hmH
            have hdiv := Nat.div_add_mod H m
            have hmk'_le : m * k' ≤ 2 * H := by
              dsimp [k', m] at hdiv hm_le_H ⊢
              rw [Nat.mul_add, mul_one]
              linarith [hdiv, hm_le_H, Nat.zero_le (H % (evalMixedRadix rest).1)]
            rw [hord_eq] at hgt2H
            by_contra hge
            have hle : r ≤ k' := by omega
            have : m * r ≤ m * k' := Nat.mul_le_mul_left m hle
            linarith
        have hk'r : k' ≤ r := le_of_lt hk'_lt_r
        have hmk' : 1 ≤ m * k' := by nlinarith
        have hmr : 1 ≤ m * r := by nlinarith
        obtain ⟨Q₀', hQ₀'_eq⟩ : ∃ Q₀' : Finset ℕ,
            Q₀' = (J ×ˢ Finset.range k').image fun p => p.1 + m * p.2 := ⟨_, rfl⟩
        have hIJ' : IsIntervalFact (m * k') I Q₀' := by
          rw [hQ₀'_eq]; exact hIJ.of_topStepRight hm hk'
        have hQ₀_sub : ∀ j ∈ Q₀', j ∈ bc.Q₀ := fun j hj => by
          have hj_lt : j < m * k' := hIJ'.lt_of_mem_right hmk' hj
          rw [hQ₀_eq]
          rw [hQ₀'_eq] at hj
          exact (mem_topStep_shrink_iff hm hk'r hJ_lt hj_lt).mp hj
        obtain ⟨cutoff, hcut_gt_H, hcut_tb⟩ : ∃ cutoff : ℕ,
            H < cutoff ∧
            (∀ {γ : A}, γ ≠ a → ∀ {j : ℕ}, j ∈ Q₀' →
              ∀ t' ∈ bc.T γ j, ∀ b₀ ∈ Q₀', t' + b₀ ≤ cutoff) := by
          refine ⟨H + (Finset.univ.erase a ×ˢ Q₀').sup (fun p => (bc.T p.1 p.2).sup id) +
              Q₀'.sup id + 1, by omega, ?_⟩
          intro γ hγ j hj' t' ht' b₀ hb₀
          have hmem_p : (γ, j) ∈ Finset.univ.erase a ×ˢ Q₀' :=
            Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hγ, Finset.mem_univ _⟩, hj'⟩
          have ht'1 : t' ≤ (bc.T γ j).sup id := Finset.le_sup (f := id) ht'
          have ht'2 : (bc.T γ j).sup id ≤
              (Finset.univ.erase a ×ˢ Q₀').sup (fun p => (bc.T p.1 p.2).sup id) :=
            Finset.le_sup (f := fun p : A × ℕ => (bc.T p.1 p.2).sup id) hmem_p
          have hb₀1 : b₀ ≤ Q₀'.sup id := Finset.le_sup (f := id) hb₀
          omega
        obtain ⟨V', hV'_def⟩ : ∃ V' : A → ℕ → Finset ℕ,
            ∀ β i, V' β i = if i ≤ H then shrinkLiftedComplementRight m k' cutoff (bc.V β i) else Q₀' :=
          ⟨_, fun _ _ => rfl⟩
        have hV'_spec : ∀ {β : A}, β ≠ a → ∀ i : ℕ,
            IsLiftedComplement (m * k') I (shrinkLiftedComplementRight m k' cutoff (bc.V β i)) ∧
            (∀ y ∈ bc.V β i, y < m * k' → y ∈ shrinkLiftedComplementRight m k' cutoff (bc.V β i)) ∧
            (∀ y' ∈ shrinkLiftedComplementRight m k' cutoff (bc.V β i),
              y' ∈ bc.V β i ∨ cutoff < y') ∧
            (∀ y' ∈ shrinkLiftedComplementRight m k' cutoff (bc.V β i),
              y' < m * k' → y' ∈ bc.V β i) ∧
            (∀ k < m * k',
              (∀ y' ∈ shrinkLiftedComplementRight m k' cutoff (bc.V β i), y' ≤ k → y' ∈ bc.V β i) →
              (k ∈ quotientSupport (m * k') I (shrinkLiftedComplementRight m k' cutoff (bc.V β i)) ↔
                k ∈ quotientSupport (m * r) I (bc.V β i))) :=
          fun hβ i => shrinkLiftedComplementRight_spec hm hk' hk'r hIJ (hV_mr hβ i)
        have hV'_comp : ∀ {β : A}, β ≠ a → ∀ i : ℕ, IsLiftedComplement (m * k') I (V' β i) := by
          intro β hβ i
          rw [hV'_def]
          split_ifs
          · exact (hV'_spec hβ i).1
          · exact IsLiftedComplement.of_isIntervalFact hmk' hIJ'
        have hT'_comp : ∀ {γ : A}, γ ≠ a → ∀ {j : ℕ}, j ∈ Q₀' →
            IsLiftedComplement (m * k') Q₀' (bc.T γ j) := by
          intro γ hγ j hj'
          have hj_bc := hQ₀_sub j hj'
          rw [hQ₀'_eq]
          exact ((hT_mr hγ hj_bc).of_topStep_fixed hm (by omega : 1 ≤ r) hIJ.comm).to_topStep_fixed hm hk' hIJ.comm
        have h_oneout : ∀ {β : A}, β ≠ a → ∀ (i : ℕ) {j : ℕ}, j ∈ Q₀' → i ∉ bc.T β j → j ∈ V' β i := by
          intro β hβ i j hj' hi_not
          rw [hV'_def]
          split_ifs with hiH
          · have hj_lt : j < m * k' := hIJ'.lt_of_mem_right hmk' hj'
            have hjV := bc.oneout_fixed hβ i (hQ₀_sub j hj') hi_not
            exact (hV'_spec hβ i).2.1 j hjV hj_lt
          · exact hj'
        have h_order : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i : ℕ}, i ∉ I → ∀ {j : ℕ}, j ∈ Q₀' →
            ∀ t ∈ bc.T γ j, ∀ v ∈ V' β i, ∀ t' ∈ bc.T γ j, ∀ b₀ ∈ Q₀',
              (t + v) % (m * k') = (t' + b₀) % (m * k') → t' + b₀ ≤ t + v := by
          intro β γ hβ hγ i hiI j hj' t ht v hv t' ht' b₀ hb₀ heq_mod
          have hT_comp' := hT'_comp hγ hj'
          rw [hV'_def] at hv
          split_ifs at hv with hiH
          · rcases (hV'_spec hβ i).2.2.1 v hv with hvV | hcut_lt
            · have hj_bc := hQ₀_sub j hj'
              have hT_m : IsLiftedComplement m J (bc.T γ j) :=
                (hT_mr hγ hj_bc).of_topStep_fixed hm (by omega : 1 ≤ r) hIJ.comm
              have hb₀_img : b₀ ∈ (J ×ˢ Finset.range k').image fun p => p.1 + m * p.2 := by
                rwa [← hQ₀'_eq]
              obtain ⟨⟨j₀, q₀⟩, hjq₀, hb₀_eq⟩ := Finset.mem_image.mp hb₀_img
              dsimp only at hb₀_eq
              rw [Finset.mem_product, Finset.mem_range] at hjq₀
              dsimp only at hjq₀
              rcases hjq₀ with ⟨hj₀J, hq₀_lt⟩
              obtain ⟨⟨t'', b''⟩, ⟨ht'', hb'', hmod_mr⟩, _⟩ :=
                (bc.T_comp hγ hj_bc).existsUnique_add_mod bc.horder_pos ((t + v) % bc.order)
                  (Nat.mod_lt _ bc.horder_pos)
              have hmod_mr' : (t + v) % bc.order = (t'' + b'') % bc.order := hmod_mr.symm
              have hle_mr : t'' + b'' ≤ t + v :=
                bc.order_cond hβ hγ (hP₀_eq ▸ hiI) hj_bc t ht v hvV t'' ht'' b'' hb'' hmod_mr'
              have hb''_mr : b'' ∈ (J ×ˢ Finset.range r).image fun p => p.1 + m * p.2 := by
                rwa [← hQ₀_eq]
              obtain ⟨⟨j'', h''⟩, hjh'', hb''_eq⟩ := Finset.mem_image.mp hb''_mr
              dsimp only at hb''_eq
              rw [Finset.mem_product, Finset.mem_range] at hjh''
              dsimp only at hjh''
              rcases hjh'' with ⟨hj''J, _⟩
              have hmod_m_1 : (t'' + j'') % m = (t + v) % m := by
                have hdvd : m ∣ bc.order := by rw [hord_eq]; exact dvd_mul_right m r
                have ha : (t'' + (j'' + m * h'')) % m = (t'' + j'') % m := by
                  rw [← add_assoc, Nat.add_mul_mod_self_left]
                rw [← ha, hb''_eq, ← Nat.mod_mod_of_dvd (t'' + b'') hdvd, hmod_mr,
                  Nat.mod_mod_of_dvd _ hdvd]
              have hmod_m_2 : (t' + j₀) % m = (t + v) % m := by
                have hdvd : m ∣ m * k' := dvd_mul_right m k'
                have ha : (t' + (j₀ + m * q₀)) % m = (t' + j₀) % m := by
                  rw [← add_assoc, Nat.add_mul_mod_self_left]
                rw [← ha, hb₀_eq, ← Nat.mod_mod_of_dvd (t' + b₀) hdvd, ← heq_mod,
                  Nat.mod_mod_of_dvd _ hdvd]
              have heq_m := hT_m.2 t'' ht'' j'' hj''J t' ht' j₀ hj₀J (hmod_m_1.trans hmod_m_2.symm)
              have ht_eq : t'' = t' := heq_m.1
              have hj_eq : j'' = j₀ := heq_m.2
              have hle_base : t' + j₀ ≤ t + v := by
                have hb''_ge : j'' ≤ b'' := by rw [← hb''_eq]; exact Nat.le_add_right j'' _
                omega
              let diff : ℕ := t + v - (t' + j₀)
              have hdvd_m : m ∣ diff := by
                rw [Nat.dvd_iff_mod_eq_zero]
                have hdiff_eq : (t' + j₀ + diff) % m = (t' + j₀) % m := by
                  have hsub : t' + j₀ + diff = t + v := Nat.add_sub_of_le hle_base
                  rw [hsub]; exact hmod_m_2.symm
                have h1 : ((t' + j₀) % m + diff % m) % m = (t' + j₀) % m := by
                  rw [← Nat.add_mod]; exact hdiff_eq
                by_cases hsum : (t' + j₀) % m + diff % m < m
                · rw [Nat.mod_eq_of_lt hsum] at h1; omega
                · have h2 : (t' + j₀) % m < m := Nat.mod_lt _ hm
                  have h3 : diff % m < m := Nat.mod_lt _ hm
                  have h4 : (t' + j₀) % m + diff % m - m < m := by omega
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h4] at h1
                  omega
              let D : ℕ := diff / m
              have hD_mul : m * D = diff := Nat.mul_div_cancel' hdvd_m
              have htv_eq : t + v = t' + j₀ + m * D := by omega
              rw [htv_eq, ← hb₀_eq] at heq_mod
              have hmk_eq : ((t' + j₀) + m * D) % (m * k') = ((t' + j₀) + m * q₀) % (m * k') := by
                simpa [add_assoc] using heq_mod
              have hdvd_z : (↑(m * k') : ℤ) ∣ ↑(t' + j₀ + m * D) - ↑(t' + j₀ + m * q₀) := by
                rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
                exact_mod_cast hmk_eq
              have hdvd_z2 : (↑m : ℤ) * ↑k' ∣ ↑m * (↑D - ↑q₀) := by
                have hcast1 : (↑(t' + j₀ + m * D) : ℤ) - ↑(t' + j₀ + m * q₀) = ↑m * (↑D - ↑q₀) := by
                  push_cast; ring
                have hcast2 : (↑(m * k') : ℤ) = ↑m * ↑k' := by push_cast; ring
                rwa [← hcast2, ← hcast1]
              have hk_dvd_z : (↑k' : ℤ) ∣ ↑D - ↑q₀ :=
                Int.dvd_of_mul_dvd_mul_left (by positivity : (↑m : ℤ) ≠ 0) hdvd_z2
              have hmod_k' : D % k' = q₀ % k' := by
                have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hk_dvd_z)
                exact_mod_cast hz
              have hq_le_D : q₀ ≤ D := by
                rw [Nat.mod_eq_of_lt hq₀_lt] at hmod_k'
                rw [← hmod_k']
                exact Nat.mod_le D k'
              have hmq_le : m * q₀ ≤ m * D := Nat.mul_le_mul_left m hq_le_D
              rw [← hb₀_eq]
              omega
            · have hle_cut := hcut_tb hγ hj' t' ht' b₀ hb₀
              omega
          · obtain ⟨ht_eq, hvb⟩ := hT_comp'.2 t ht v hv t' ht' b₀ hb₀ heq_mod
            subst ht_eq hvb; exact le_rfl
        let bc' : BalancedChart A a :=
          { order := m * k'
            horder_pos := hmk'
            P₀ := I
            Q₀ := Q₀'
            interval_fact := hIJ'
            T := bc.T
            V := V'
            T_comp := hT'_comp
            V_comp := hV'_comp
            V_cutoff := H + 1
            V_canonical := fun _ i hi => by rw [hV'_def, ite_eq_right (by omega)]
            oneout_fixed := h_oneout
            order_cond := h_order }
        refine hreduce bc' (by rw [hord_eq]; exact Nat.mul_lt_mul_of_pos_left hk'_lt_r hm)
          (fun i _ => by change i ∈ I ↔ i ∈ bc.P₀; rw [hP₀_eq])
          (fun j hjH => by
            change j ∈ Q₀' ↔ j ∈ bc.Q₀
            rw [hQ₀_eq, hQ₀'_eq]
            exact mem_topStep_shrink_iff hm hk'r hJ_lt (lt_of_le_of_lt hjH hH_lt_mk'))
          (fun {β} hβ i hiH j hjH => by
            rw [bc'.C₁_cell_iff, bc.C₁_cell_iff]
            have hV_iff : j ∈ bc'.V β i ↔ j ∈ bc.V β i := by
              change j ∈ V' β i ↔ j ∈ bc.V β i
              rw [hV'_def, ite_eq_left hiH]
              have hsp := hV'_spec hβ i
              have hj_lt := lt_of_le_of_lt hjH hH_lt_mk'
              exact ⟨fun hj' => hsp.2.2.2.1 j hj' hj_lt, fun hjV => hsp.2.1 j hjV hj_lt⟩
            have hQ_iff : j ∈ bc'.Q₀ ↔ j ∈ bc.Q₀ := by
              change j ∈ Q₀' ↔ j ∈ bc.Q₀
              rw [hQ₀_eq, hQ₀'_eq]
              exact mem_topStep_shrink_iff hm hk'r hJ_lt (lt_of_le_of_lt hjH hH_lt_mk')
            change (j ∈ bc'.V β i ∧ ∀ h : j ∈ Q₀', i ∈ bc.T β j) ↔
              (j ∈ bc.V β i ∧ ∀ h : j ∈ bc.Q₀, i ∈ bc.T β j)
            rw [hV_iff]
            exact and_congr Iff.rfl (forall_congr' fun _ => Iff.rfl) |>.trans
              (by rw [hQ_iff]))
          (fun {β} hβ i hiH k hkH => by
            dsimp only [bc', BalancedChart.P₁_row]
            rw [hV'_def, ite_eq_left hiH]
            have hsp := hV'_spec hβ i
            have hsub : ∀ y' ∈ shrinkLiftedComplementRight m k' cutoff (bc.V β i),
                y' ≤ k → y' ∈ bc.V β i := fun y' hy' hyk => by
              rcases hsp.2.2.1 y' hy' with hmem | hgt
              · exact hmem
              · omega
            have hq := hsp.2.2.2.2 k (lt_of_le_of_lt hkH hH_lt_mk') hsub
            rw [hord_eq, hP₀_eq]
            exact hq)
          (fun {γ} hγ j hjH m₀ hm₀H => by
            dsimp only [bc', BalancedChart.Q₁_col]
            have hQ_iff : j ∈ Q₀' ↔ j ∈ bc.Q₀ := by
              rw [hQ₀_eq, hQ₀'_eq]
              exact mem_topStep_shrink_iff hm hk'r hJ_lt (lt_of_le_of_lt hjH hH_lt_mk')
            by_cases hj' : j ∈ Q₀'
            · have hj_bc : j ∈ bc.Q₀ := hQ_iff.mp hj'
              rw [ite_eq_left hj', ite_eq_left hj_bc]
              have h2 := quotientSupport_step2_fixed hm hk' hk'r hIJ.comm (hT_mr hγ hj_bc)
                (lt_of_le_of_lt hm₀H hH_lt_mk')
              rw [hQ₀'_eq, hord_eq, hQ₀_eq]
              exact h2
            · have hj_not_bc : j ∉ bc.Q₀ := by rwa [← hQ_iff]
              rw [ite_eq_right hj', ite_eq_right hj_not_bc])
  exact hind bc.order bc rfl hX

end BalancedChartTransport

/-! ## Section 4: Order Bound (`thm_order`, `thm_order_cap2`), Solver Equivalence, and Sharpness -/

section OrderBoundAndSharpness

private lemma nonALayer_B_split_ne_zero {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (P_fps : FPS A ℤ) (d : ℕ) {t : List A}
    (ht : (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1)).coeff t ≠ 0) :
    ∃ t₀ c, t = t₀ ++ [c] ∧ c ≠ a ∧ nonACount a t₀ = d ∧ P_fps.coeff t₀ ≠ 0 := by
  rw [mul_coeff] at ht
  obtain ⟨p, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hP0 : (nonALayer a P_fps d).coeff (t.take p) ≠ 0 := left_ne_zero_of_mul hterm
  have hB0 : (FPS.alpha A - FPS.single [a] (1 : ℤ)).coeff (t.drop p) ≠ 0 :=
    right_ne_zero_of_mul hterm
  have hB : ∃ c : A, c ≠ a ∧ t.drop p = [c] := by
    rcases hd : t.drop p with _ | ⟨c, _ | ⟨d', s⟩⟩
    · simp [hd] at hB0
    · by_cases hca : c = a
      · subst hca; simp [hd] at hB0
      · exact ⟨c, hca, rfl⟩
    · have h1 : (FPS.alpha A : FPS A ℤ).coeff (c :: d' :: s) = 0 := by
        simp [FPS.alpha_coeff]
      have h2 : (FPS.single [a] (1 : ℤ)).coeff (c :: d' :: s) = 0 :=
        FPS.single_coeff_of_ne (by simp) (1 : ℤ)
      rw [hd, sub_coeff, h1, h2, sub_zero] at hB0
      exact absurd rfl hB0
  rcases hB with ⟨c, hca, hdrop⟩
  rw [nonALayer_coeff] at hP0
  split_ifs at hP0 with hc_cnt
  · exact ⟨t.take p, c, by rw [← hdrop, List.take_append_drop], hca, hc_cnt, hP0⟩
  · exact absurd rfl hP0

private lemma coeff_nonALayer_B_general {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (P_fps Q_fps : FPS A ℤ) {d e : ℕ} {u v : List A}
    (hu : nonACount a u = d) (hv : nonACount a v = e) {δ : A} (hδ : δ ≠ a) :
    (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps e).coeff
        (u ++ [δ] ++ v) = P_fps.coeff u * Q_fps.coeff v := by
  let w : List A := u ++ [δ] ++ v
  let L : ℕ := u.length + 1
  have hL_le : L ≤ w.length := by dsimp [w, L]; simp
  have hw_len : w.length = L + v.length := by dsimp [w, L]; simp; omega
  rw [mul_coeff]
  rw [Finset.sum_eq_single ⟨L, Nat.lt_succ_of_le hL_le⟩]
  · have htake : w.take L = u ++ [δ] := by
      dsimp [w, L]
      have hlen : (u ++ [δ]).length = u.length + 1 := by simp
      rw [← hlen]
      exact List.take_left
    have hdrop : w.drop L = v := by
      dsimp [w, L]
      have hlen : (u ++ [δ]).length = u.length + 1 := by simp
      rw [← hlen]
      exact List.drop_left
    rw [htake, hdrop, nonALayer_coeff, ite_eq_left hv]
    have hPB_u : (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1)).coeff (u ++ [δ]) =
        P_fps.coeff u := by
      rw [mul_coeff]
      let qu : Fin ((u ++ [δ]).length + 1) := ⟨u.length, by simp⟩
      rw [Finset.sum_eq_single qu]
      · have hqv : (qu : ℕ) = u.length := rfl
        rw [hqv, List.take_left, List.drop_left, nonALayer_coeff, ite_eq_left hu, sub_coeff,
          FPS.alpha_coeff_singleton, FPS.single_coeff_of_ne (by simp [hδ]) (1 : ℤ),
          sub_zero, mul_one]
      · intro q _ hq
        have hq_ne : q.val ≠ u.length := fun h => hq (Fin.ext h)
        have hdrop_len : ((u ++ [δ]).drop q).length ≠ 1 := by
          simp only [List.length_drop, List.length_append, List.length_singleton]
          omega
        have hB0 : (FPS.alpha A - FPS.single [a] (1 : ℤ)).coeff ((u ++ [δ]).drop q) = 0 := by
          rcases hd : (u ++ [δ]).drop q with _ | ⟨c, _ | ⟨d', s⟩⟩
          · simp
          · have h1 := congrArg List.length hd
            simp only [List.length_singleton] at h1
            exact absurd h1 hdrop_len
          · rw [sub_coeff]
            have h1 : (FPS.alpha A : FPS A ℤ).coeff (c :: d' :: s) = 0 := by
              simp [FPS.alpha_coeff]
            have h2 : (FPS.single [a] (1 : ℤ)).coeff (c :: d' :: s) = 0 :=
              FPS.single_coeff_of_ne (by simp) (1 : ℤ)
            rw [h1, h2, sub_zero]
        rw [hB0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hPB_u]
  · intro p _ hp
    have hp_ne : p.val ≠ L := fun h => hp (Fin.ext h)
    by_contra hnz
    have hPB0 : (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take p) ≠ 0 :=
      left_ne_zero_of_mul hnz
    obtain ⟨t₀, c, htake_eq, hc_ne, ht₀_cnt, _⟩ :=
      nonALayer_B_split_ne_zero a P_fps d hPB0
    have hcnt_take : nonACount a (w.take p) = d + 1 := by
      rw [htake_eq, nonACount_append, ht₀_cnt]
      simp [nonACount_cons, hc_ne]
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · have hp_le : p.val ≤ u.length := by dsimp [L] at hlt; omega
      let pk : ℕ := p.val
      have h1 : (u ++ [δ] ++ v).take pk = u.take pk := by
        have hlen : u.length ≤ (u ++ [δ]).length := by simp
        rw [List.append_assoc, List.take_append_of_le_length hp_le]
      have h2 : nonACount a (w.take p) ≤ nonACount a u := by
        change nonACount a ((u ++ [δ] ++ v).take pk) ≤ nonACount a u
        rw [h1]
        have := nonACount_append a (u.take pk) (u.drop pk)
        rw [List.take_append_drop] at this
        omega
      omega
    · have hdrop_nonempty : 0 < (v.take (p.val - L)).length := by
        have hp_le_w : p.val ≤ w.length := Nat.le_of_lt_succ p.isLt
        rw [List.length_take]
        dsimp [L] at *
        omega
      have htake_eq2 : w.take p = (u ++ [δ]) ++ v.take (p.val - L) := by
        change (u ++ [δ] ++ v).take (p : ℕ) = (u ++ [δ]) ++ v.take (p.val - L)
        have hlen : (u ++ [δ]).length = u.length + 1 := by simp
        rw [List.take_append, List.take_of_length_le (by rw [hlen]; dsimp [L] at hgt; omega), hlen]
      have hcnt_uδ : nonACount a (u ++ [δ]) = d + 1 := by
        rw [nonACount_append, hu]
        simp [nonACount_cons, hδ]
      have hcnt_vtake : nonACount a (v.take (p.val - L)) = 0 := by
        have h1 := congrArg (nonACount a) htake_eq2
        rw [hcnt_take, nonACount_append, hcnt_uδ] at h1
        omega
      obtain ⟨r, hr⟩ := (nonACount_eq_zero_iff_exists_replicate a _).mp hcnt_vtake
      have hr_pos : 1 ≤ r := by
        have := congrArg List.length hr
        rw [List.length_replicate] at this
        omega
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hlast : (w.take p).getLast (by rw [htake_eq]; simp) = c := by
        simp [htake_eq]
      have hlast2 : (w.take p).getLast (by rw [htake_eq]; simp) = a := by
        have : w.take p = ((u ++ [δ]) ++ List.replicate r' a) ++ [a] := by
          rw [htake_eq2, hr, List.replicate_succ']
          simp only [List.append_assoc]
        simp [this]
      exact hc_ne (hlast.symm.trans hlast2)
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma exists_mem_of_nonADeg_eq {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) {S : Finset (List A)} (hS0 : [] ∈ S)
    (hFpoly : (FPS.char (S : Set (List A)) : FPS A ℤ).IsPoly) {d : ℕ}
    (hd : nonADeg a (FPS.char (S : Set (List A)) : FPS A ℤ) = d) :
    ∃ w ∈ S, nonACount a w = d := by
  let F : FPS A ℤ := FPS.char (S : Set (List A))
  have hFne : F ≠ 0 := by
    intro h0
    have := congrArg (fun G : FPS A ℤ => G.coeff []) h0
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hS0), zero_coeff] at this
    exact one_ne_zero this
  have hLne : nonALayer a F d ≠ 0 := by
    rw [← hd]
    exact nonALayer_nonADeg_ne_zero a hFpoly hFne
  have hex : ∃ w, (nonALayer a F d).coeff w ≠ 0 := by
    by_contra h
    push Not at h
    exact hLne (by ext w; exact h w)
  obtain ⟨w, hw⟩ := hex
  rw [nonALayer_coeff] at hw
  split_ifs at hw with hcnt
  · have hwS : w ∈ S := by
      by_contra hnot
      exact hw (FPS.char_coeff_not_mem (by simpa using hnot))
    exact ⟨w, hwS, hcnt⟩
  · exact absurd rfl hw

/-- Any cap-2 `CubicFactorization` over an alphabet of size ≥ 2 satisfies
    `nonADeg a P + nonADeg a Q ≤ 1` (one side is purely `a*`). -/
theorem cap2_deg_sum_le_one {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    {C : Set (List A)} (cf : CubicFactorization A a C)
    (hcap2 : ∀ w ∈ C, nonACount a w ≤ 2) (hβ : ∃ β : A, β ≠ a) :
    nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) +
      nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) ≤ 1 := by
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  change nonADeg a P_fps + nonADeg a Q_fps ≤ 1
  by_contra hnot
  have hdeg_sum : nonADeg a P_fps + nonADeg a Q_fps ≤ 2 := cf.deg_sum_le
  have hsum2 : nonADeg a P_fps + nonADeg a Q_fps = 2 := by omega
  obtain ⟨β, hβ⟩ := hβ
  have h3 := cf.nonALayer_char_3
  dsimp only at h3
  have hcontra : ∀ (u v : List A), u ∈ cf.P → v ∈ cf.Q →
      nonACount a u = nonADeg a P_fps → nonACount a v = nonADeg a Q_fps →
      (nonALayer a (FPS.char C : FPS A ℤ) 3).coeff (u ++ [β] ++ v) = 1 → False := by
    intro u v _ _ hu hv hc1
    have hw_cnt : nonACount a (u ++ [β] ++ v) = 3 := by
      rw [nonACount_append, nonACount_append, hu, hv]
      simp [nonACount_cons, hβ]
      omega
    have hcC : (FPS.char C : FPS A ℤ).coeff (u ++ [β] ++ v) = 1 := by
      rwa [← nonALayer_coeff_eq_self a (FPS.char C : FPS A ℤ) hw_cnt]
    have hwC : u ++ [β] ++ v ∈ C := by
      by_contra hnotC
      rw [FPS.char_coeff_not_mem hnotC] at hcC
      exact zero_ne_one hcC
    have hle2 := hcap2 _ hwC
    omega
  by_cases hP2 : nonADeg a P_fps = 2
  · have hQ0 : nonADeg a Q_fps = 0 := by omega
    obtain ⟨u, huP, hu_cnt⟩ := exists_mem_of_nonADeg_eq a cf.hP0 cf.isPoly_P hP2
    have hQ0' : nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) = 0 := hQ0
    have hQ1 : nonALayer a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) 1 = 0 :=
      nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
    have hQ2 : nonALayer a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) 2 = 0 :=
      nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
    simp only [hQ1, hQ2, mul_zero, add_zero, zero_add] at h3
    have hc : (nonALayer a (FPS.char C : FPS A ℤ) 3).coeff (u ++ [β] ++ []) = 1 := by
      rw [h3, coeff_nonALayer_B_general a P_fps Q_fps hu_cnt (nonACount_nil a) hβ,
        FPS.char_coeff_mem (Finset.mem_coe.mpr huP),
        FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hQ0), mul_one]
    exact hcontra u [] huP cf.hQ0 (hu_cnt.trans hP2.symm) ((nonACount_nil a).trans hQ0.symm) hc
  · by_cases hQ2 : nonADeg a Q_fps = 2
    · have hP0 : nonADeg a P_fps = 0 := by omega
      obtain ⟨v, hvQ, hv_cnt⟩ := exists_mem_of_nonADeg_eq a cf.hQ0 cf.isPoly_Q hQ2
      have hP0' : nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) = 0 := hP0
      have hP1 : nonALayer a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) 1 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
      have hP2' : nonALayer a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) 2 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
      simp only [hP1, hP2', zero_mul, zero_add] at h3
      have hc : (nonALayer a (FPS.char C : FPS A ℤ) 3).coeff ([] ++ [β] ++ v) = 1 := by
        rw [h3, coeff_nonALayer_B_general a P_fps Q_fps (nonACount_nil a) hv_cnt hβ,
          FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hP0),
          FPS.char_coeff_mem (Finset.mem_coe.mpr hvQ), one_mul]
      exact hcontra [] v cf.hP0 hvQ ((nonACount_nil a).trans hP0.symm) (hv_cnt.trans hQ2.symm) hc
    · have hP1 : nonADeg a P_fps = 1 := by omega
      have hQ1 : nonADeg a Q_fps = 1 := by omega
      have hP1' : nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) = 1 := hP1
      have hQ1' : nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) = 1 := hQ1
      obtain ⟨u, huP, hu_cnt⟩ := exists_mem_of_nonADeg_eq a cf.hP0 cf.isPoly_P hP1
      obtain ⟨v, hvQ, hv_cnt⟩ := exists_mem_of_nonADeg_eq a cf.hQ0 cf.isPoly_Q hQ1
      have hP2' : nonALayer a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) 2 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
      have hQ2' : nonALayer a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) 2 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
      simp only [hP2', hQ2', zero_mul, mul_zero, add_zero] at h3
      have hc : (nonALayer a (FPS.char C : FPS A ℤ) 3).coeff (u ++ [β] ++ v) = 1 := by
        rw [h3, coeff_nonALayer_B_general a P_fps Q_fps hu_cnt hv_cnt hβ,
          FPS.char_coeff_mem (Finset.mem_coe.mpr huP),
          FPS.char_coeff_mem (Finset.mem_coe.mpr hvQ), mul_one]
      exact hcontra u v huP hvQ (hu_cnt.trans hP1.symm) (hv_cnt.trans hQ1.symm) hc

/-- Pure order bound `thm:order` at cap 3: any finite `X ⊆ A*` with a finite maximal
    cap-3 completion admits one of pure order `1 ≤ n ≤ 2 * heightBound a X`. -/
theorem thm_order {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) (hex : HasCapCompletion a 3 X) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 * heightBound a X ∧ HasCapCompletionOrder a 3 n X := by
  by_cases hsub : Subsingleton A
  · rw [subsingleton_alpha_cap_iff] at hex
    rcases hex with rfl | ⟨n, hn1, rfl⟩
    · refine ⟨1, le_rfl, ?_, ?_⟩
      · have := one_le_heightBound a (∅ : Set (List A)); omega
      · rw [subsingleton_alpha_cap_order_iff]
        exact ⟨le_rfl, Or.inl rfl⟩
    · have hn_le_H : n ≤ heightBound a ({List.replicate n a} : Set (List A)) := by
        have h1 := maxARun_le_heightBound (a := a) hXfin (Set.mem_singleton (List.replicate n a))
        simpa [maxARun_replicate_self] using h1
      refine ⟨n, hn1, by omega, ?_⟩
      rw [subsingleton_alpha_cap_order_iff]
      exact ⟨hn1, Or.inr rfl⟩
  · obtain ⟨C, hCfin, hCmax, hXC, hcap3⟩ := hex
    obtain ⟨cf⟩ := lem_structure a hCmax hCfin hcap3
    have hdeg_sum := cf.deg_sum_le
    by_cases hQ0 : nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) = 0
    · obtain ⟨u, _, _, _, hC_iff, _⟩ := UnaryRightData.ofCubicFactorization cf hQ0
      obtain ⟨u', hu1, hu2H, _, hXu'⟩ :=
        u.transport_to_le_2H hXfin (fun w hw => (hC_iff w).mp (hXC hw))
      exact ⟨u'.order, hu1, hu2H, (u'.toCompletion X hXu').1⟩
    · by_cases hP0 : nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) = 0
      · let cfR := cf.reverse
        have hQ0R : nonADeg a (FPS.char (cfR.Q : Set (List A)) : FPS A ℤ) = 0 := by
          change nonADeg a (FPS.char (cf.reverse.Q : Set (List A)) : FPS A ℤ) = 0
          rw [cf.nonADeg_reverse_Q, hP0]
        obtain ⟨u, _, _, _, hCR_iff, _⟩ := UnaryRightData.ofCubicFactorization cfR hQ0R
        have hXrev : ∀ w ∈ List.reverse '' X, u.memWord w := by
          rintro w ⟨x, hx, rfl⟩
          exact (hCR_iff x.reverse).mp ⟨x, hXC hx, rfl⟩
        obtain ⟨u', hu1, hu2H, _, hXu'⟩ :=
          u.transport_to_le_2H (hXfin.image List.reverse) hXrev
        rw [heightBound_reverse] at hu2H
        exact ⟨u'.order, hu1, hu2H,
          (hasCapCompletionOrder_reverse a 3 u'.order X).mp (u'.toCompletion _ hXu').1⟩
      · have hPd : nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) ≤ 1 := by omega
        have hQd : nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) ≤ 1 := by omega
        rcases lem_chart cf hPd hQd with
            ⟨bc, _, _, _, hC_iff⟩ | ⟨bc, _, _, _, hCR_iff⟩
        · obtain ⟨bc', hbc1, hbc2H, hXbc'⟩ :=
            bc.transport_to_le_2H X hXfin (fun w hw => (hC_iff w).mp (hXC hw))
          obtain ⟨hC'fin, hC'max, hC'cap, hC'pure, _⟩ := bc'.toCubicCompletion
          exact ⟨bc'.order, hbc1, hbc2H, _, hC'fin, hC'max, hXbc', hC'cap, hC'pure⟩
        · have hXrev : ∀ w ∈ List.reverse '' X, bc.memWord w := by
            rintro w ⟨x, hx, rfl⟩
            exact (hCR_iff x.reverse).mp ⟨x, hXC hx, rfl⟩
          obtain ⟨bc', hbc1, hbc2H, hXbc'⟩ :=
            bc.transport_to_le_2H (List.reverse '' X) (hXfin.image List.reverse) hXrev
          rw [heightBound_reverse] at hbc2H
          obtain ⟨hC'fin, hC'max, hC'cap, hC'pure, _⟩ := bc'.toCubicCompletion
          exact ⟨bc'.order, hbc1, hbc2H,
            (hasCapCompletionOrder_reverse a 3 bc'.order X).mp
              ⟨_, hC'fin, hC'max, hXbc', hC'cap, hC'pure⟩⟩

/-- Pure order bound at cap 2: any finite `X ⊆ A*` with a finite maximal
    cap-2 completion admits one of pure order `1 ≤ n ≤ 2 * heightBound a X`. -/
theorem thm_order_cap2 {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) (hex : HasCapCompletion a 2 X) :
    ∃ n, 1 ≤ n ∧ n ≤ 2 * heightBound a X ∧ HasCapCompletionOrder a 2 n X := by
  by_cases hsub : Subsingleton A
  · rw [subsingleton_alpha_cap_iff] at hex
    rcases hex with rfl | ⟨n, hn1, rfl⟩
    · refine ⟨1, le_rfl, ?_, ?_⟩
      · have := one_le_heightBound a (∅ : Set (List A)); omega
      · rw [subsingleton_alpha_cap_order_iff]
        exact ⟨le_rfl, Or.inl rfl⟩
    · have hn_le_H : n ≤ heightBound a ({List.replicate n a} : Set (List A)) := by
        have h1 := maxARun_le_heightBound (a := a) hXfin (Set.mem_singleton (List.replicate n a))
        simpa [maxARun_replicate_self] using h1
      refine ⟨n, hn1, by omega, ?_⟩
      rw [subsingleton_alpha_cap_order_iff]
      exact ⟨hn1, Or.inr rfl⟩
  · have hnt : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    have hβ : ∃ β : A, β ≠ a := exists_ne a
    obtain ⟨C, hCfin, hCmax, hXC, hcap2⟩ := hex
    obtain ⟨cf⟩ := lem_structure a hCmax hCfin (fun w hw => Nat.le_trans (hcap2 w hw) (by decide))
    have hdeg1 := cap2_deg_sum_le_one cf hcap2 hβ
    by_cases hQ0 : nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) = 0
    · obtain ⟨u, _, _, _, hC_iff, hcap_iff⟩ := UnaryRightData.ofCubicFactorization cf hQ0
      have hu_cap2 : u.isCap2 := hcap_iff hcap2
      obtain ⟨u', hu1, hu2H, hu'_cap2, hXu'⟩ :=
        u.transport_to_le_2H hXfin (fun w hw => (hC_iff w).mp (hXC hw))
      exact ⟨u'.order, hu1, hu2H, (u'.toCompletion X hXu').2 (hu'_cap2 hu_cap2)⟩
    · have hP0 : nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) = 0 := by omega
      let cfR := cf.reverse
      have hQ0R : nonADeg a (FPS.char (cfR.Q : Set (List A)) : FPS A ℤ) = 0 := by
        change nonADeg a (FPS.char (cf.reverse.Q : Set (List A)) : FPS A ℤ) = 0
        rw [cf.nonADeg_reverse_Q, hP0]
      have hcap2R : ∀ w ∈ List.reverse '' C, nonACount a w ≤ 2 := by
        rintro w ⟨x, hx, rfl⟩
        rw [nonACount_reverse]
        exact hcap2 x hx
      obtain ⟨u, _, _, _, hCR_iff, hcap_iff⟩ := UnaryRightData.ofCubicFactorization cfR hQ0R
      have hu_cap2 : u.isCap2 := hcap_iff hcap2R
      have hXrev : ∀ w ∈ List.reverse '' X, u.memWord w := by
        rintro w ⟨x, hx, rfl⟩
        exact (hCR_iff x.reverse).mp ⟨x, hXC hx, rfl⟩
      obtain ⟨u', hu1, hu2H, hu'_cap2, hXu'⟩ :=
        u.transport_to_le_2H (hXfin.image List.reverse) hXrev
      rw [heightBound_reverse] at hu2H
      exact ⟨u'.order, hu1, hu2H,
        (hasCapCompletionOrder_reverse a 2 u'.order X).mp
          ((u'.toCompletion _ hXu').2 (hu'_cap2 hu_cap2))⟩

private lemma nonACount_map_val {A_size : ℕ} (hA : 1 ≤ A_size) (w : List (Fin A_size)) :
    nonACount (0 : ℕ) (w.map Fin.val) = nonACount (⟨0, hA⟩ : Fin A_size) w := by
  induction w with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, nonACount_cons, ih]
    congr 1
    by_cases hc : c = ⟨0, hA⟩
    · subst hc; simp
    · have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [hc, hne]

private lemma replicate_isInfix_map_val_iff {A_size : ℕ} (hA : 1 ≤ A_size)
    (w : List (Fin A_size)) (k : ℕ) :
    List.replicate k (0 : ℕ) <:+: w.map Fin.val ↔
      List.replicate k (⟨0, hA⟩ : Fin A_size) <:+: w := by
  constructor
  · rintro ⟨u, v, huv⟩
    have htake : ((w.drop u.length).take k).map Fin.val = List.replicate k 0 := by
      have h1 := congrArg (fun l : List ℕ => (l.drop u.length).take k) huv
      simp only [List.append_assoc, List.drop_left] at h1
      simpa [List.map_drop, List.map_take] using h1.symm
    have hrep_eq : (w.drop u.length).take k = List.replicate k (⟨0, hA⟩ : Fin A_size) := by
      apply List.map_injective_iff.mpr Fin.val_injective
      simpa [List.map_replicate] using htake
    refine ⟨w.take u.length, w.drop (u.length + k), ?_⟩
    calc
      w.take u.length ++ List.replicate k (⟨0, hA⟩ : Fin A_size) ++ w.drop (u.length + k)
          = w.take u.length ++ ((w.drop u.length).take k ++ (w.drop u.length).drop k) := by
            rw [← hrep_eq, List.append_assoc, List.drop_drop, add_comm u.length k]
      _ = w := by rw [List.take_append_drop, List.take_append_drop]
  · rintro ⟨u, v, huv⟩
    refine ⟨u.map Fin.val, v.map Fin.val, ?_⟩
    have := congrArg (List.map Fin.val) huv
    simpa [List.map_append, List.map_replicate] using this

private lemma maxARun_map_val {A_size : ℕ} (hA : 1 ≤ A_size) (w : List (Fin A_size)) :
    maxARun (0 : ℕ) (w.map Fin.val) = maxARun (⟨0, hA⟩ : Fin A_size) w := by
  apply le_antisymm
  · rw [le_maxARun_iff_replicate_isInfix, ← replicate_isInfix_map_val_iff hA,
      ← le_maxARun_iff_replicate_isInfix]
  · rw [le_maxARun_iff_replicate_isInfix, replicate_isInfix_map_val_iff hA,
      ← le_maxARun_iff_replicate_isInfix]

private lemma heightBound_natWordList {A_size : ℕ} (hA : 1 ≤ A_size) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ c ∈ w, c < A_size) :
    heightBound (⟨0, hA⟩ : Fin A_size) {w : List (Fin A_size) | w.map Fin.val ∈ D} =
      finHeightBound 0 D := by
  let a0 : Fin A_size := ⟨0, hA⟩
  let X : Set (List (Fin A_size)) := {w | w.map Fin.val ∈ D}
  have himg : (maxARun a0) '' X = (maxARun 0) '' {w : List ℕ | w ∈ D} := by
    ext m
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.map Fin.val, hw, maxARun_map_val hA w⟩
    · rintro ⟨u, hu, rfl⟩
      have hex_w : ∃ w : List (Fin A_size), w.map Fin.val = u := by
        have hlt := hD u hu
        clear hu
        induction u with
        | nil => exact ⟨[], rfl⟩
        | cons c cs ih =>
          obtain ⟨ws, hws⟩ := ih (fun x hx => hlt x (by simp [hx]))
          exact ⟨⟨c, hlt c (by simp)⟩ :: ws, by simp [hws]⟩
      obtain ⟨w, rfl⟩ := hex_w
      exact ⟨w, hu, (maxARun_map_val hA w).symm⟩
  rw [← heightBound_eq_finHeightBound 0 D]
  change max 1 (sSup (insert 0 ((maxARun a0) '' X))) =
    max 1 (sSup (insert 0 ((maxARun 0) '' {w : List ℕ | w ∈ D})))
  rw [himg]

/-- Exact soundness and completeness of the polynomial-time cap-2 decision procedure `natSolveCap2`. -/
theorem solveCap2_iff_hasCapCompletion (A_size : ℕ) (hA : 1 ≤ A_size) (D : List (List ℕ))
    (hD : ∀ w ∈ D, ∀ c ∈ w, c < A_size) :
    (natSolveCap2 A_size D).isSome = true ↔
      HasCapCompletion (⟨0, hA⟩ : Fin A_size) 2 {w : List (Fin A_size) | w.map Fin.val ∈ D} := by
  let a0 : Fin A_size := ⟨0, hA⟩
  let X : Set (List (Fin A_size)) := {w | w.map Fin.val ∈ D}
  have hXfin : X.Finite :=
    (List.finite_toSet D).preimage (List.map_injective_iff.mpr Fin.val_injective).injOn
  constructor
  · intro hsome
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hCfin, hCmax, hDC, _, hCcap, _⟩ :=
      solveCap2_sound A_size hA D C hD hC
    refine ⟨{w : List (Fin A_size) | w.map Fin.val ∈ C}, hCfin, hCmax, ?_, ?_⟩
    · intro w hw
      exact hDC _ hw
    · intro w hw
      rw [← nonACount_map_val hA w]
      exact hCcap _ hw
  · intro hex
    obtain ⟨n, hn1, hn2H, hord⟩ := thm_order_cap2 a0 hXfin hex
    rw [heightBound_natWordList hA D hD] at hn2H
    obtain ⟨C, hCfin, hCmax, hXC, hCcap2, hn_mem⟩ := hord
    obtain ⟨cf⟩ := lem_structure a0 hCmax hCfin
      (fun w hw => Nat.le_trans (hCcap2 w hw) (by decide))
    have hcf_ord : cf.order = n := ((cf.pure_mem_iff n).mp hn_mem).symm
    have hdeg_sum_1 :
        nonADeg a0 (FPS.char (cf.P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) +
          nonADeg a0 (FPS.char (cf.Q : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) ≤ 1 := by
      by_cases hA1 : A_size = 1
      · subst hA1
        have hsub : Subsingleton (Fin 1) := inferInstance
        have hP0 : nonADeg a0 (FPS.char (cf.P : Set (List (Fin 1))) : FPS (Fin 1) ℤ) = 0 := by
          refine Nat.eq_zero_of_le_zero (nonADeg_le_of_forall_nonACount_gt a0 fun w hw => ?_)
          have hcnt : nonACount a0 w = 0 := by
            rw [nonACount_eq_zero_iff_exists_replicate]
            exact ⟨w.length, List.eq_replicate_iff.mpr ⟨rfl, fun c _ => Subsingleton.elim c a0⟩⟩
          omega
        have hQ0 : nonADeg a0 (FPS.char (cf.Q : Set (List (Fin 1))) : FPS (Fin 1) ℤ) = 0 := by
          refine Nat.eq_zero_of_le_zero (nonADeg_le_of_forall_nonACount_gt a0 fun w hw => ?_)
          have hcnt : nonACount a0 w = 0 := by
            rw [nonACount_eq_zero_iff_exists_replicate]
            exact ⟨w.length, List.eq_replicate_iff.mpr ⟨rfl, fun c _ => Subsingleton.elim c a0⟩⟩
          omega
        omega
      · have hA2 : 1 < A_size := by omega
        have hne : (⟨1, hA2⟩ : Fin A_size) ≠ a0 := by
          intro h
          have := congrArg Fin.val h
          simp [a0] at this
        exact cap2_deg_sum_le_one cf hCcap2 ⟨⟨1, hA2⟩, hne⟩
    have hdeg_split :
        ((∀ u ∈ cf.P, nonACount a0 u ≤ 1) ∧ (∀ v ∈ cf.Q, nonACount a0 v = 0)) ∨
          ((∀ u ∈ cf.P, nonACount a0 u = 0) ∧ (∀ v ∈ cf.Q, nonACount a0 v ≤ 1)) := by
      have hP_le : ∀ u ∈ cf.P,
          nonACount a0 u ≤ nonADeg a0 (FPS.char (cf.P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) := by
        intro u hu
        by_contra hgt
        have h0 := coeff_eq_zero_of_nonADeg_lt a0 cf.isPoly_P (Nat.lt_of_not_ge hgt)
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hu)] at h0
        exact one_ne_zero h0
      have hQ_le : ∀ v ∈ cf.Q,
          nonACount a0 v ≤ nonADeg a0 (FPS.char (cf.Q : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) := by
        intro v hv
        by_contra hgt
        have h0 := coeff_eq_zero_of_nonADeg_lt a0 cf.isPoly_Q (Nat.lt_of_not_ge hgt)
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hv)] at h0
        exact one_ne_zero h0
      by_cases hQ0 : nonADeg a0 (FPS.char (cf.Q : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) = 0
      · left
        refine ⟨fun u hu => by have := hP_le u hu; omega, fun v hv => by have := hQ_le v hv; omega⟩
      · right
        have hP0 : nonADeg a0 (FPS.char (cf.P : Set (List (Fin A_size))) : FPS (Fin A_size) ℤ) = 0 := by omega
        refine ⟨fun u hu => by have := hP_le u hu; omega, fun v hv => by have := hQ_le v hv; omega⟩
    exact solveCap2_complete_of_order_le A_size hA D hD hn1 hn2H cf.hP0 cf.hQ0 cf.factor_eq
      hdeg_split (hcf_ord ▸ cf.interval_fact) cf.hP₀_iff cf.hQ₀_iff (fun w hw => hXC hw)

private lemma replicate_append_nonA_inj {A : Type*} {a : A}
    {i₁ i₂ : ℕ} {β₁ β₂ : A} {s₁ s₂ : List A}
    (hβ₁ : β₁ ≠ a) (hβ₂ : β₂ ≠ a)
    (heq : List.replicate i₁ a ++ [β₁] ++ s₁ = List.replicate i₂ a ++ [β₂] ++ s₂) :
    i₁ = i₂ ∧ β₁ = β₂ ∧ s₁ = s₂ := by
  induction i₁ generalizing i₂ with
  | zero =>
    cases i₂ with
    | zero => simpa using heq
    | succ i₂' =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq] at heq
      exact absurd heq.1 hβ₁
  | succ i₁' ih =>
    cases i₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq] at heq
      exact absurd heq.1.symm hβ₂
    | succ i₂' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := ih heq.2
      exact ⟨rfl, rfl, rfl⟩

/-- Sharpness of the `2H` pure order bound even at cap 2 for a 2-word set `X`. -/
theorem sharp_cap2_multiword_order_2H (H : ℕ) (hH : 1 ≤ H) :
    let X : Set (List AB) :=
      {List.replicate H AB.a ++ [AB.b, AB.b], [AB.b, AB.b] ++ List.replicate (H - 1) AB.a}
    HasCapCompletionOrder AB.a 2 (2 * H) X ∧
    (2 ≤ H → ∀ n < 2 * H, ¬ HasCapCompletionOrder AB.a 2 n X) := by
  intro X
  have hba : AB.b ≠ AB.a := by decide
  constructor
  · have hbase : IsIntervalFact H ({0} : Finset ℕ) (Finset.range H) := by
      simp [IsIntervalFact]
    have hstep := hbase.of_topStepLeft hH (by decide : 1 ≤ 2)
    have hP₀_eq : (({0} : Finset ℕ) ×ˢ Finset.range 2).image (fun p => p.1 + H * p.2) = {0, H} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨rfl, hb⟩, rfl⟩
        have hb01 : b = 0 ∨ b = 1 := by omega
        rcases hb01 with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨(0, 0), ⟨rfl, by decide⟩, by simp⟩
        · exact ⟨(0, 1), ⟨rfl, by decide⟩, by simp⟩
    have hint : IsIntervalFact (2 * H) ({0, H} : Finset ℕ) (Finset.range H) := by
      rw [mul_comm H 2] at hstep
      rwa [hP₀_eq] at hstep
    have hY₁_comp : IsLiftedComplement (2 * H) ({0, H} : Finset ℕ)
        ((Finset.range H).image fun q => q + 2 * H) := by
      refine (IsLiftedComplement.of_isIntervalFact (by omega : 1 ≤ 2 * H) hint).lift_mod_congr
        (by omega : 1 ≤ 2 * H) (fun q => q + 2 * H) ?_
      intro q _
      simp [Nat.add_mod_right]
    have hY₂_comp : IsLiftedComplement (2 * H) ({0, H} : Finset ℕ) (Finset.range H) :=
      IsLiftedComplement.of_isIntervalFact (by omega : 1 ≤ 2 * H) hint
    let u : UnaryRightData AB AB.a :=
      { order := 2 * H
        horder_pos := by omega
        P₀ := {0, H}
        Q₀ := Finset.range H
        interval_fact := hint
        Y₁ := fun _ _ => (Finset.range H).image fun q => q + 2 * H
        Y₁_comp := @fun _ _ _ _ => hY₁_comp
        Y₂ := fun _ _ _ _ => Finset.range H
        Y₂_comp := @fun _ _ _ _ _ _ _ _ => hY₂_comp
        Y₂_cutoff := 0
        Y₂_canonical := @fun _ _ _ _ _ _ _ _ _ => rfl }
    have h0_qs : 0 ∈ quotientSupport (2 * H) ({0, H} : Finset ℕ)
        ((Finset.range H).image fun q => q + 2 * H) := by
      rw [quotientSupport_lt_order_iff (by omega : 1 ≤ 2 * H) hint hY₁_comp (by omega : 0 < 2 * H)]
      rintro ⟨p, _, y, hy, hpy⟩
      rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
      omega
    have hX_mem : ∀ w ∈ X, u.memWord w := by
      intro w hw
      rcases hw with rfl | rfl
      · have hcnt : nonACount AB.a (List.replicate H AB.a ++ [AB.b, AB.b]) = 2 := by
          rw [show List.replicate H AB.a ++ [AB.b, AB.b] =
              List.replicate H AB.a ++ [AB.b] ++ [AB.b] by simp,
            nonACount_append, nonACount_append, nonACount_replicate_self]
          simp [nonACount_cons, hba]
        rw [UnaryRightData.memWord, hcnt]
        refine ⟨H, AB.b, 0, AB.b, 0, hba, hba, by simp, ?_, ?_⟩
        · rw [u.mem_P₁_row_iff hba 0]
          exact ⟨by simp [u], h0_qs⟩
        · change 0 ∈ Finset.range H
          exact Finset.mem_range.mpr hH
      · have hcnt : nonACount AB.a ([AB.b, AB.b] ++ List.replicate (H - 1) AB.a) = 2 := by
          rw [show [AB.b, AB.b] ++ List.replicate (H - 1) AB.a =
              [AB.b] ++ ([AB.b] ++ List.replicate (H - 1) AB.a) by simp,
            nonACount_append, nonACount_append, nonACount_replicate_self]
          simp [nonACount_cons, hba]
        rw [UnaryRightData.memWord, hcnt]
        refine ⟨0, AB.b, 0, AB.b, H - 1, hba, hba, by simp, ?_, ?_⟩
        · rw [u.mem_P₁_row_iff hba 0]
          exact ⟨by simp [u], h0_qs⟩
        · change H - 1 ∈ Finset.range H
          exact Finset.mem_range.mpr (by omega)
    exact (u.toCompletion X hX_mem).2 (@fun _ _ _ _ _ _ _ _ => rfl)
  · intro _ n hn_lt hord
    obtain ⟨C, hCfin, hCmax, hXC, hCcap2, hn_mem⟩ := hord
    obtain ⟨cf⟩ := lem_structure AB.a hCmax hCfin
      (fun w hw => Nat.le_trans (hCcap2 w hw) (by decide))
    have hcf_ord : cf.order = n := ((cf.pure_mem_iff n).mp hn_mem).symm
    have hdeg1 := cap2_deg_sum_le_one cf hCcap2 ⟨AB.b, hba⟩
    have hw₁C : List.replicate H AB.a ++ [AB.b, AB.b] ∈ C := hXC (Or.inl rfl)
    have hw₂C : [AB.b, AB.b] ++ List.replicate (H - 1) AB.a ∈ C := hXC (Or.inr rfl)
    have hfrom_unary : ∀ (i₀ j₀ : ℕ) (u : UnaryRightData AB AB.a), u.order = n → u.isCap2 →
        u.memWord (List.replicate i₀ AB.a ++ [AB.b, AB.b]) →
        u.memWord ([AB.b, AB.b] ++ List.replicate j₀ AB.a) →
        i₀ + j₀ < n := by
      intro i₀ j₀ u hu_ord hu_cap2 hm₁ hm₂
      have hcnt₁ : nonACount AB.a (List.replicate i₀ AB.a ++ [AB.b, AB.b]) = 2 := by
        rw [show List.replicate i₀ AB.a ++ [AB.b, AB.b] =
            List.replicate i₀ AB.a ++ [AB.b] ++ [AB.b] by simp,
          nonACount_append, nonACount_append, nonACount_replicate_self]
        simp [nonACount_cons, hba]
      have hcnt₂ : nonACount AB.a ([AB.b, AB.b] ++ List.replicate j₀ AB.a) = 2 := by
        rw [show [AB.b, AB.b] ++ List.replicate j₀ AB.a =
            [AB.b] ++ ([AB.b] ++ List.replicate j₀ AB.a) by simp,
          nonACount_append, nonACount_append, nonACount_replicate_self]
        simp [nonACount_cons, hba]
      rw [UnaryRightData.memWord, hcnt₁] at hm₁
      rcases hm₁ with ⟨i₁, β₁, k₁, γ₁, j₁, hβ₁, hγ₁, heq₁, hk₁, _⟩
      have heq₁' : List.replicate i₀ AB.a ++ [AB.b] ++ ([AB.b] ++ List.replicate 0 AB.a) =
          List.replicate i₁ AB.a ++ [β₁] ++ (List.replicate k₁ AB.a ++ [γ₁] ++ List.replicate j₁ AB.a) := by
        simpa [List.append_assoc] using heq₁
      obtain ⟨rfl, _, hrest₁⟩ := replicate_append_nonA_inj hba hβ₁ heq₁'
      rw [u.mem_P₁_row_iff hβ₁ k₁] at hk₁
      have hi₀P₀ : i₀ ∈ u.P₀ := hk₁.1
      rw [UnaryRightData.memWord, hcnt₂] at hm₂
      rcases hm₂ with ⟨i₂, β₂, k₂, γ₂, j₂, hβ₂, hγ₂, heq₂, hk₂, hj₂⟩
      have heq₂' : List.replicate 0 AB.a ++ [AB.b] ++ (List.replicate 0 AB.a ++ [AB.b] ++ List.replicate j₀ AB.a) =
          List.replicate i₂ AB.a ++ [β₂] ++ (List.replicate k₂ AB.a ++ [γ₂] ++ List.replicate j₂ AB.a) := by
        simpa [List.append_assoc] using heq₂
      obtain ⟨hi₂_eq, _, hrest₂⟩ := replicate_append_nonA_inj hba hβ₂ heq₂'
      have hrest₂' : List.replicate 0 AB.a ++ [AB.b] ++ List.replicate j₀ AB.a =
          List.replicate k₂ AB.a ++ [γ₂] ++ List.replicate j₂ AB.a := hrest₂
      obtain ⟨hk₂_eq, _, hj₂_eq⟩ := replicate_append_nonA_inj hba hγ₂ hrest₂'
      have hj₂_eq' : j₀ = j₂ := by
        have := congrArg List.length hj₂_eq
        simpa using this
      rw [u.mem_P₁_row_iff hβ₂ k₂] at hk₂
      rw [hu_cap2 hβ₂ hγ₂ hk₂.1 hk₂.2, ← hj₂_eq'] at hj₂
      have hlt := u.interval_fact.sum_lt hi₀P₀ hj₂
      omega
    by_cases hQ0 : nonADeg AB.a (FPS.char (cf.Q : Set (List AB)) : FPS AB ℤ) = 0
    · obtain ⟨u, hu_ord, _, _, hC_iff, hcap_iff⟩ := UnaryRightData.ofCubicFactorization cf hQ0
      have hlt := hfrom_unary H (H - 1) u (hu_ord.trans hcf_ord) (hcap_iff hCcap2)
        ((hC_iff _).mp hw₁C) ((hC_iff _).mp hw₂C)
      omega
    · have hP0 : nonADeg AB.a (FPS.char (cf.P : Set (List AB)) : FPS AB ℤ) = 0 := by omega
      let cfR := cf.reverse
      have hQ0R : nonADeg AB.a (FPS.char (cfR.Q : Set (List AB)) : FPS AB ℤ) = 0 := by
        change nonADeg AB.a (FPS.char (cf.reverse.Q : Set (List AB)) : FPS AB ℤ) = 0
        rw [cf.nonADeg_reverse_Q, hP0]
      have hcap2R : ∀ w ∈ List.reverse '' C, nonACount AB.a w ≤ 2 := by
        rintro w ⟨x, hx, rfl⟩
        rw [nonACount_reverse]
        exact hCcap2 x hx
      obtain ⟨u, hu_ord, _, _, hCR_iff, hcap_iff⟩ := UnaryRightData.ofCubicFactorization cfR hQ0R
      have hrev₁ : List.replicate (H - 1) AB.a ++ [AB.b, AB.b] ∈ List.reverse '' C := by
        refine ⟨[AB.b, AB.b] ++ List.replicate (H - 1) AB.a, hw₂C, ?_⟩
        simp [List.reverse_replicate]
      have hrev₂ : [AB.b, AB.b] ++ List.replicate H AB.a ∈ List.reverse '' C := by
        refine ⟨List.replicate H AB.a ++ [AB.b, AB.b], hw₁C, ?_⟩
        simp [List.reverse_replicate]
      have hlt := hfrom_unary (H - 1) H u (hu_ord.trans hcf_ord) (hcap_iff hcap2R)
        ((hCR_iff _).mp hrev₁) ((hCR_iff _).mp hrev₂)
      omega

end OrderBoundAndSharpness

end SharpCubicCodeCompletion


