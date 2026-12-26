module

public import DecidingAbstractFreenessFull.FreeAlgebraBasics

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreenessFull

section KolotovProof
open scoped Classical

private lemma stripPrefix_mul_of_homog {K B : Type*} [CommSemiring K] (w₀ : List B)
    {f g : FreeAlgebra K B} (hf : ∀ u : List B, coeff u f ≠ 0 → u.length = w₀.length) :
    stripPrefix w₀ (f * g) = coeff w₀ f • g := by
  apply ext_coeff
  intro u
  rw [coeff_stripPrefix, coeff_mul, coeff_smul]
  rw [Finset.sum_eq_single w₀.length]
  · simp
  · intro i hi hne
    have hi_le : i ≤ (w₀ ++ u).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hc : coeff ((w₀ ++ u).take i) f = 0
    · rw [hc, zero_mul]
    · exfalso
      have hlen := hf _ hc
      rw [List.length_take, min_eq_left hi_le] at hlen
      exact hne hlen
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range, List.length_append]
    omega

private lemma stripPrefix_mul_of_min_len {K B : Type*} [CommSemiring K] (w₀ : List B)
    {f g : FreeAlgebra K B} (hf : ∀ u : List B, coeff u f ≠ 0 → w₀.length ≤ u.length) :
    stripPrefix w₀ (f * g) = stripPrefix w₀ f * g := by
  apply ext_coeff
  intro u
  rw [coeff_stripPrefix, coeff_mul, coeff_mul]
  have hlen : (w₀ ++ u).length + 1 = w₀.length + (u.length + 1) := by
    rw [List.length_append, add_assoc]
  rw [hlen, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range w₀.length,
      coeff ((w₀ ++ u).take i) f * coeff ((w₀ ++ u).drop i) g = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi_lt : i < w₀.length := Finset.mem_range.mp hi
    have htake_lt : ((w₀ ++ u).take i).length < w₀.length := by
      have : ((w₀ ++ u).take i).length ≤ i := List.length_take_le i (w₀ ++ u)
      omega
    have hcoeff0 : coeff ((w₀ ++ u).take i) f = 0 := by
      by_contra hne
      exact absurd (hf _ hne) (Nat.not_le.mpr htake_lt)
    rw [hcoeff0, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_stripPrefix]
  have htake : (w₀ ++ u).take (w₀.length + j) = w₀ ++ u.take j := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
    simp
  have hdrop : (w₀ ++ u).drop (w₀.length + j) = u.drop j := by
    rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append]
    simp
  rw [htake, hdrop]

private lemma weak_alg_two_term {K B : Type*} [Field K]
    {a₁ b₁ a₂ b₂ : FreeAlgebra K B}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : a₁ * b₁ = a₂ * b₂) (hle : polyDeg a₁ ≤ polyDeg a₂) :
    ∃ q : FreeAlgebra K B,
      a₂ - a₁ * q = 0 ∨ polyDeg (a₂ - a₁ * q) < polyDeg a₂ := by
  have hb₁ : b₁ ≠ 0 := by
    intro hb10
    rw [hb10, mul_zero] at heq
    exact mul_ne_zero ha₂ hb₂ heq.symm
  have hlead : leadingHomog a₁ * leadingHomog b₁ = leadingHomog a₂ * leadingHomog b₂ := by
    rw [← leadingHomog_mul ha₁ hb₁, ← leadingHomog_mul ha₂ hb₂, heq]
  obtain ⟨w₀, hw₀_len, hw₀_ne⟩ := exists_word_length_eq_polyDeg ha₁
  set c₀ : K := coeff w₀ (leadingHomog a₁)
  have hc₀ : c₀ ≠ 0 := by
    simpa [c₀, coeff_leadingHomog, hw₀_len] using hw₀_ne
  have ha₁_homog : ∀ u : List B, coeff u (leadingHomog a₁) ≠ 0 → u.length = w₀.length := by
    intro u hu
    rw [coeff_leadingHomog] at hu
    split_ifs at hu with h
    · exact h.trans hw₀_len.symm
    · exact absurd rfl hu
  have ha₂_min : ∀ u : List B, coeff u (leadingHomog a₂) ≠ 0 → w₀.length ≤ u.length := by
    intro u hu
    rw [coeff_leadingHomog] at hu
    split_ifs at hu with h
    · rw [hw₀_len, h]
      exact hle
    · exact absurd rfl hu
  have hstrip := congrArg (stripPrefix w₀) hlead
  rw [stripPrefix_mul_of_homog w₀ ha₁_homog,
    stripPrefix_mul_of_min_len w₀ ha₂_min] at hstrip
  set q : FreeAlgebra K B := c₀⁻¹ • stripPrefix w₀ (leadingHomog a₂)
  have hqb : leadingHomog b₁ = q * leadingHomog b₂ := by
    calc
      leadingHomog b₁ = c₀⁻¹ • (c₀ • leadingHomog b₁) := by
        rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul]
      _ = c₀⁻¹ • (stripPrefix w₀ (leadingHomog a₂) * leadingHomog b₂) := by rw [hstrip]
      _ = q * leadingHomog b₂ := by rw [smul_mul_assoc]
  have hmul_b2 : (leadingHomog a₁ * q) * leadingHomog b₂ = leadingHomog a₂ * leadingHomog b₂ := by
    rw [mul_assoc, ← hqb, hlead]
  have hq_lead : leadingHomog a₁ * q = leadingHomog a₂ :=
    mul_right_cancel₀ (leadingHomog_ne_zero hb₂) hmul_b2
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq_lead
    exact leadingHomog_ne_zero ha₂ hq_lead.symm
  have hq_homog : ∀ u : List B, coeff u q ≠ 0 → u.length = polyDeg a₂ - polyDeg a₁ := by
    intro u hu
    dsimp only [q] at hu
    rw [coeff_smul, coeff_stripPrefix, coeff_leadingHomog] at hu
    have hne : coeff (w₀ ++ u) a₂ ≠ 0 ∧ (w₀ ++ u).length = polyDeg a₂ := by
      split_ifs at hu with h
      · exact ⟨right_ne_zero_of_mul hu, h⟩
      · simp at hu
    have hlen : w₀.length + u.length = polyDeg a₂ := by
      simpa [List.length_append] using hne.2
    omega
  have hq_deg : polyDeg q = polyDeg a₂ - polyDeg a₁ := by
    obtain ⟨u, hu_len, hu_ne⟩ := exists_word_length_eq_polyDeg hq_ne
    rw [← hu_len]
    exact hq_homog u hu_ne
  have hlead_q : leadingHomog q = q := by
    apply homogPart_eq_self_of_forall_len
    intro u hu
    rw [hq_deg]
    exact hq_homog u hu
  have hdeg_aq : polyDeg (a₁ * q) = polyDeg a₂ := by
    rw [polyDeg_mul ha₁ hq_ne, hq_deg]
    omega
  have hlead_aq : leadingHomog (a₁ * q) = leadingHomog a₂ := by
    rw [leadingHomog_mul ha₁ hq_ne, hlead_q, hq_lead]
  have htop_zero : ∀ w : List B, polyDeg a₂ ≤ w.length → coeff w (a₂ - a₁ * q) = 0 := by
    intro w hw
    rw [coeff_sub]
    rcases eq_or_lt_of_le hw with hw_eq | hw_lt
    · have h1 : coeff w a₂ = coeff w (leadingHomog a₂) := by
        rw [coeff_leadingHomog, ite_eq_left hw_eq.symm]
      have h2 : coeff w (a₁ * q) = coeff w (leadingHomog (a₁ * q)) := by
        rw [coeff_leadingHomog, hdeg_aq, ite_eq_left hw_eq.symm]
      rw [h1, h2, hlead_aq, sub_self]
    · rw [coeff_eq_zero_of_polyDeg_lt hw_lt,
        coeff_eq_zero_of_polyDeg_lt (hdeg_aq.symm ▸ hw_lt), sub_zero]
  refine ⟨q, ?_⟩
  by_cases hdeg0 : polyDeg a₂ = 0
  · left
    apply ext_coeff
    intro w
    rw [coeff_zero]
    exact htop_zero w (by omega)
  · right
    refine Nat.lt_of_le_pred (Nat.pos_of_ne_zero hdeg0) ?_
    rw [polyDeg_le_iff, Nat.pred_eq_sub_one]
    intro w hw
    exact htop_zero w (by omega)

private lemma bezout_descent_aux {K B : Type*} [Field K] :
    ∀ (n : ℕ) (v₀ z₀ y₀ t₀ : FreeAlgebra K B),
      polyDeg v₀ + polyDeg z₀ ≤ n →
      v₀ * y₀ = z₀ * t₀ → v₀ ≠ 0 → t₀ ≠ 0 →
      ∃ d a b p₁₁ p₂₁ : FreeAlgebra K B,
        v₀ = d * a ∧ z₀ = d * b ∧ a * p₁₁ + b * p₂₁ = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v₀ z₀ y₀ t₀ hdeg heq hv₀ ht₀
    by_cases hz₀ : z₀ = 0
    · subst hz₀
      exact ⟨v₀, 1, 0, 1, 0, by simp, by simp, by simp⟩
    · by_cases hle : polyDeg v₀ ≤ polyDeg z₀
      · obtain ⟨q, hz'⟩ := weak_alg_two_term hv₀ hz₀ ht₀ heq hle
        set z' : FreeAlgebra K B := z₀ - v₀ * q
        by_cases hz'0 : z' = 0
        · refine ⟨v₀, 1, q, 1, 0, by simp, ?_, by simp⟩
          simpa [z'] using (sub_eq_zero.mp hz'0)
        · have hz'_lt : polyDeg z' < polyDeg z₀ := hz'.resolve_left hz'0
          set y' : FreeAlgebra K B := y₀ - q * t₀
          have heq' : v₀ * y' = z' * t₀ := by
            dsimp only [y', z']
            rw [mul_sub, sub_mul, heq, mul_assoc]
          have hm : polyDeg v₀ + polyDeg z' < n := by omega
          obtain ⟨d, a', b', p'₁₁, p'₂₁, hva, hzb, hbez⟩ :=
            ih (polyDeg v₀ + polyDeg z') hm v₀ z' y' t₀ le_rfl heq' hv₀ ht₀
          refine ⟨d, a', b' + a' * q, p'₁₁ - q * p'₂₁, p'₂₁, hva, ?_, ?_⟩
          · rw [mul_add, ← mul_assoc, ← hva, ← hzb]
            dsimp only [z']
            abel
          · calc
              a' * (p'₁₁ - q * p'₂₁) + (b' + a' * q) * p'₂₁
                  = a' * p'₁₁ - a' * (q * p'₂₁) + (b' * p'₂₁ + (a' * q) * p'₂₁) := by
                      rw [mul_sub, add_mul]
              _ = a' * p'₁₁ + b' * p'₂₁ := by
                      rw [mul_assoc a' q p'₂₁]
                      abel
              _ = 1 := hbez
      · have hlt : polyDeg z₀ < polyDeg v₀ := Nat.lt_of_not_ge hle
        have hy₀ : y₀ ≠ 0 := by
          intro hy0
          rw [hy0, mul_zero] at heq
          exact mul_ne_zero hz₀ ht₀ heq.symm
        obtain ⟨q, hv'⟩ := weak_alg_two_term hz₀ hv₀ hy₀ heq.symm (le_of_lt hlt)
        set v' : FreeAlgebra K B := v₀ - z₀ * q
        by_cases hv'0 : v' = 0
        · refine ⟨z₀, q, 1, 0, 1, ?_, by simp, by simp⟩
          simpa [v'] using (sub_eq_zero.mp hv'0)
        · have hv'_lt : polyDeg v' < polyDeg v₀ := hv'.resolve_left hv'0
          set t' : FreeAlgebra K B := t₀ - q * y₀
          have heq' : v' * y₀ = z₀ * t' := by
            dsimp only [v', t']
            rw [sub_mul, mul_sub, heq, mul_assoc]
          have ht' : t' ≠ 0 := by
            intro ht'0
            rw [ht'0, mul_zero] at heq'
            exact mul_ne_zero hv'0 hy₀ heq'
          have hm : polyDeg v' + polyDeg z₀ < n := by omega
          obtain ⟨d, a', b', p'₁₁, p'₂₁, hva, hzb, hbez⟩ :=
            ih (polyDeg v' + polyDeg z₀) hm v' z₀ y₀ t' le_rfl heq' hv'0 ht'
          refine ⟨d, a' + b' * q, b', p'₁₁, p'₂₁ - q * p'₁₁, ?_, hzb, ?_⟩
          · rw [mul_add, ← mul_assoc, ← hzb, ← hva]
            dsimp only [v']
            abel
          · calc
              (a' + b' * q) * p'₁₁ + b' * (p'₂₁ - q * p'₁₁)
                  = (a' * p'₁₁ + (b' * q) * p'₁₁) + (b' * p'₂₁ - b' * (q * p'₁₁)) := by
                      rw [add_mul, mul_sub]
              _ = a' * p'₁₁ + b' * p'₂₁ := by
                      rw [mul_assoc b' q p'₁₁]
                      abel
              _ = 1 := hbez

end KolotovProof

/-- **Kolotov's Anti-Ideal Theorem**: Any free subalgebra `R ⊆ K⟨A⟩` satisfies the
anti-ideal property: if `v, t ∈ R \ {0}` and `x ∈ K⟨A⟩` satisfy `v * x ∈ R` and
`x * t ∈ R`, then `x ∈ R`. -/
theorem kolotov_anti_ideal.{u, v, w} {K : Type u} {A : Type v} [Field K]
    (R : Subalgebra K (FreeAlgebra K A)) (hR : IsFreeAlgSubalgebra.{u, v, w} R)
    {v t : FreeAlgebra K A} (hvR : v ∈ R) (htR : t ∈ R) (hv0 : v ≠ 0) (ht0 : t ≠ 0)
    (x : FreeAlgebra K A) (hvx : v * x ∈ R) (hxt : x * t ∈ R) : x ∈ R := by
  by_cases hx0 : x = 0
  · subst hx0
    exact R.zero_mem
  let vR : R := ⟨v, hvR⟩
  let tR : R := ⟨t, htR⟩
  let zR : R := ⟨v * x, hvx⟩
  let yR : R := ⟨x * t, hxt⟩
  have hR_eq : vR * yR = zR * tR := by
    ext
    exact (mul_assoc v x t).symm
  rcases hR with ⟨B, ⟨e⟩⟩
  have hvR0 : e vR ≠ 0 := by
    intro h0
    apply hv0
    have : vR = 0 := e.injective (h0.trans (map_zero e).symm)
    exact congrArg Subtype.val this
  have htR0 : e tR ≠ 0 := by
    intro h0
    apply ht0
    have : tR = 0 := e.injective (h0.trans (map_zero e).symm)
    exact congrArg Subtype.val this
  have hS_eq : e vR * e yR = e zR * e tR := by
    rw [← map_mul, ← map_mul, hR_eq]
  obtain ⟨dS, aS, bS, p₁₁S, p₂₁S, hvaS, hzbS, hbezS⟩ :=
    bezout_descent_aux (polyDeg (e vR) + polyDeg (e zR))
      (e vR) (e zR) (e yR) (e tR) le_rfl hS_eq hvR0 htR0
  let dR : R := e.symm dS
  let aR : R := e.symm aS
  let bR : R := e.symm bS
  let p₁₁R : R := e.symm p₁₁S
  let p₂₁R : R := e.symm p₂₁S
  have hv_pull : v = dR.1 * aR.1 := by
    have h' : vR = dR * aR := by
      calc
        vR = e.symm (e vR) := (e.symm_apply_apply vR).symm
        _ = e.symm (dS * aS) := congrArg e.symm hvaS
        _ = dR * aR := map_mul e.symm dS aS
    exact congrArg Subtype.val h'
  have hz_pull : v * x = dR.1 * bR.1 := by
    have h' : zR = dR * bR := by
      calc
        zR = e.symm (e zR) := (e.symm_apply_apply zR).symm
        _ = e.symm (dS * bS) := congrArg e.symm hzbS
        _ = dR * bR := map_mul e.symm dS bS
    exact congrArg Subtype.val h'
  have hbez_pull : aR.1 * p₁₁R.1 + bR.1 * p₂₁R.1 = 1 := by
    have h' : aR * p₁₁R + bR * p₂₁R = 1 := by
      calc
        aR * p₁₁R + bR * p₂₁R = e.symm (aS * p₁₁S + bS * p₂₁S) := by
          rw [map_add, map_mul, map_mul]
        _ = e.symm 1 := congrArg e.symm hbezS
        _ = 1 := map_one e.symm
    exact congrArg Subtype.val h'
  have hd0 : dR.1 ≠ 0 := by
    intro hd
    apply hv0
    rw [hv_pull, hd, zero_mul]
  have hax : aR.1 * x = bR.1 := by
    apply mul_left_cancel₀ hd0
    calc
      dR.1 * (aR.1 * x) = (dR.1 * aR.1) * x := (mul_assoc _ _ _).symm
      _ = v * x := by rw [← hv_pull]
      _ = dR.1 * bR.1 := hz_pull
  have ha_right_inv : aR.1 * (p₁₁R.1 + x * p₂₁R.1) = 1 := by
    calc
      aR.1 * (p₁₁R.1 + x * p₂₁R.1) = aR.1 * p₁₁R.1 + (aR.1 * x) * p₂₁R.1 := by
        rw [mul_add, mul_assoc]
      _ = aR.1 * p₁₁R.1 + bR.1 * p₂₁R.1 := by rw [hax]
      _ = 1 := hbez_pull
  have ha0 : aR.1 ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at ha_right_inv
    exact zero_ne_one ha_right_inv
  have hinv0 : p₁₁R.1 + x * p₂₁R.1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha_right_inv
    exact zero_ne_one ha_right_inv
  have hdeg_a : polyDeg aR.1 = 0 := by
    have hdeg_sum : polyDeg aR.1 + polyDeg (p₁₁R.1 + x * p₂₁R.1) = 0 := by
      rw [← polyDeg_mul ha0 hinv0, ha_right_inv, polyDeg_one]
    exact Nat.eq_zero_of_add_eq_zero_right hdeg_sum
  obtain ⟨c, hc⟩ := (polyDeg_eq_zero_iff_mem_range_algebraMap aR.1).mp hdeg_a
  have hc0 : c ≠ 0 := by
    intro hc0
    apply ha0
    rw [← hc, hc0, map_zero]
  have hcx : c • x = bR.1 := by
    rw [Algebra.smul_def, hc, hax]
  have hx_eq : x = c⁻¹ • bR.1 := by
    calc
      x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • bR.1 := by rw [hcx]
  rw [hx_eq]
  exact R.smul_mem bR.2 c⁻¹

end DecidingAbstractFreenessFull
