module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.CubicStructure

/-!
# Balanced Charts (`lem:chart`, `eq:chart`, `eq:oneout`, `eq:order`) (`SharpCubicCodeCompletion`)

This module formalizes Section 4 (`sec:balanced`) of `sharp_cubic_code_completion`:
1. Right-anchored orientation for balanced cubic factorizations (`nonADeg P ≤ 1`, `nonADeg Q ≤ 1`):
   every such `CubicFactorization` is either right-anchored or its reversal `cf.reverse` is
   right-anchored.
2. General lifted-complement and progression-rule algebra:
   - `IsLiftedComplement.comm` and `IsLiftedComplement.pair_comp` (`T` and `V` tile modulo `n`);
   - `IsLiftedComplement.zero_one_of_nonneg_poly_eq`;
   - `progression_rule_iff` and `progression_rule_eval` for `(W - U) / (z^n - 1)`.
3. `BalancedChart`, `eq:chart`, `eq:oneout`, `eq:order`, `lem_chart`, and the converse
   `BalancedChart.toCubicCompletion`.
4. The worked chart `{aabb, aabbb, bb}` (`worked_chart_aabb_aabbb_bb`,
   `worked_chart_no_unary_cap3`).
-/

set_option autoImplicit false
set_option Elab.async false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization Polynomial

section WordSplittingHelpers

variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
theorem replicate_append_marker_inj {a β₁ β₂ : A} (hβ₁ : β₁ ≠ a) (hβ₂ : β₂ ≠ a)
    {i₁ i₂ : ℕ} {u₁ u₂ : List A}
    (h : List.replicate i₁ a ++ [β₁] ++ u₁ = List.replicate i₂ a ++ [β₂] ++ u₂) :
    i₁ = i₂ ∧ β₁ = β₂ ∧ u₁ = u₂ := by
  induction i₁ generalizing i₂ with
  | zero =>
    cases i₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.singleton_append, List.cons.injEq] at h
      exact ⟨rfl, h⟩
    | succ i₂' =>
      simp only [List.replicate_zero, List.nil_append,
        List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 hβ₁
  | succ i₁' ih =>
    cases i₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append,
        List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm hβ₂
    | succ i₂' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨hi, hβ, hu⟩ := ih h.2
      exact ⟨congrArg Nat.succ hi, hβ, hu⟩

omit [DecidableEq A] in
theorem append_marker_replicate_inj {a γ₁ γ₂ : A} (hγ₁ : γ₁ ≠ a) (hγ₂ : γ₂ ≠ a)
    {j₁ j₂ : ℕ} {u₁ u₂ : List A}
    (h : u₁ ++ [γ₁] ++ List.replicate j₁ a = u₂ ++ [γ₂] ++ List.replicate j₂ a) :
    u₁ = u₂ ∧ γ₁ = γ₂ ∧ j₁ = j₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.reverse_replicate, List.append_assoc] at hrev
  have hrev' : List.replicate j₁ a ++ [γ₁] ++ u₁.reverse =
      List.replicate j₂ a ++ [γ₂] ++ u₂.reverse := by
    simpa [List.append_assoc] using hrev
  obtain ⟨hj, hγ, hu⟩ := replicate_append_marker_inj hγ₁ hγ₂ hrev'
  exact ⟨List.reverse_injective hu, hγ, hj⟩

theorem nonACount_eq_one_iff (a : A) (w : List A) :
    nonACount a w = 1 ↔ ∃ (i : ℕ) (β : A) (j : ℕ),
      β ≠ a ∧ w = List.replicate i a ++ [β] ++ List.replicate j a := by
  constructor
  · intro hw
    have hlen1 := wordRuns_length a w
    have hlen2 := wordRuns_snd_length a w
    rw [hw] at hlen2
    rcases h1 : (wordRuns a w).1 with _ | ⟨i, _ | ⟨j, _ | _⟩⟩ <;>
      rcases h2 : (wordRuns a w).2 with _ | ⟨β, _ | _⟩
    all_goals
      simp [h1, h2] at hlen1 hlen2
    have hβ : β ≠ a := wordRuns_mem_snd_ne a w β (by rw [h2]; simp)
    have hbw := buildWordFromRuns_wordRuns a w
    rw [h1, h2] at hbw
    refine ⟨i, β, j, hβ, ?_⟩
    simpa [buildWordFromRuns, List.append_assoc] using hbw.symm
  · rintro ⟨i, β, j, hβ, rfl⟩
    simp [hβ]

theorem nonACount_eq_two_iff (a : A) (w : List A) :
    nonACount a w = 2 ↔ ∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (j : ℕ),
      β ≠ a ∧ γ ≠ a ∧
      w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a := by
  constructor
  · intro hw
    have hlen1 := wordRuns_length a w
    have hlen2 := wordRuns_snd_length a w
    rw [hw] at hlen2
    rcases h1 : (wordRuns a w).1 with _ | ⟨i, _ | ⟨k, _ | ⟨j, _ | _⟩⟩⟩ <;>
      rcases h2 : (wordRuns a w).2 with _ | ⟨β, _ | ⟨γ, _ | _⟩⟩
    all_goals
      simp [h1, h2] at hlen1 hlen2
    have hβ : β ≠ a := wordRuns_mem_snd_ne a w β (by rw [h2]; simp)
    have hγ : γ ≠ a := wordRuns_mem_snd_ne a w γ (by rw [h2]; simp)
    have hbw := buildWordFromRuns_wordRuns a w
    rw [h1, h2] at hbw
    refine ⟨i, β, k, γ, j, hβ, hγ, ?_⟩
    simpa [buildWordFromRuns, List.append_assoc] using hbw.symm
  · rintro ⟨i, β, k, γ, j, hβ, hγ, rfl⟩
    simp [hβ, hγ]

theorem nonACount_eq_three_iff (a : A) (w : List A) :
    nonACount a w = 3 ↔ ∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (m : ℕ) (δ : A) (j : ℕ),
      β ≠ a ∧ γ ≠ a ∧ δ ≠ a ∧
      w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a := by
  constructor
  · intro hw
    have hlen1 := wordRuns_length a w
    have hlen2 := wordRuns_snd_length a w
    rw [hw] at hlen2
    rcases h1 : (wordRuns a w).1 with _ | ⟨i, _ | ⟨k, _ | ⟨m, _ | ⟨j, _ | _⟩⟩⟩⟩ <;>
      rcases h2 : (wordRuns a w).2 with _ | ⟨β, _ | ⟨γ, _ | ⟨δ, _ | _⟩⟩⟩
    all_goals
      simp [h1, h2] at hlen1 hlen2
    have hβ : β ≠ a := wordRuns_mem_snd_ne a w β (by rw [h2]; simp)
    have hγ : γ ≠ a := wordRuns_mem_snd_ne a w γ (by rw [h2]; simp)
    have hδ : δ ≠ a := wordRuns_mem_snd_ne a w δ (by rw [h2]; simp)
    have hbw := buildWordFromRuns_wordRuns a w
    rw [h1, h2] at hbw
    refine ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, ?_⟩
    simpa [buildWordFromRuns, List.append_assoc] using hbw.symm
  · rintro ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl⟩
    simp [hβ, hγ, hδ]

end WordSplittingHelpers

section LiftedComplementAndProgression

private lemma coeff_finset_sum_X_pow_bc (S : Finset ℕ) (t : ℕ) :
    (S.sum fun i => (X : ℤ[X]) ^ i).coeff t = if t ∈ S then 1 else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_X_pow, eq_comm (a := t)]
  rw [Finset.sum_ite_eq']

private lemma coeff_mul_X_pow_sum_bc (A B : Finset ℕ) (t : ℕ) :
    ((A.sum fun a => (X : ℤ[X]) ^ a) * (B.sum fun b => (X : ℤ[X]) ^ b)).coeff t =
      (((A ×ˢ B).filter fun p : ℕ × ℕ => p.1 + p.2 = t).card : ℤ) := by
  classical
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add, finsetSum_coeff, coeff_X_pow]
  rw [← Finset.sum_product']
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 + p.2 = t
  · simp [h]
  · simp [h, ne_comm.mp h]

private lemma poly_coeff_mul_range_bc (p q : ℤ[X]) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) k

theorem IsLiftedComplement.comm {n : ℕ} {A B : Finset ℕ}
    (h : IsLiftedComplement n A B) : IsLiftedComplement n B A := by
  refine ⟨by rw [mul_comm, h.1], fun b₁ hb₁ a₁ ha₁ b₂ hb₂ a₂ ha₂ heq => ?_⟩
  have heq' : (a₁ + b₁) % n = (a₂ + b₂) % n := by rw [add_comm a₁ b₁, add_comm a₂ b₂]; exact heq
  obtain ⟨ha, hb⟩ := h.2 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq'
  exact ⟨hb, ha⟩

theorem IsLiftedComplement.trivial_range (n : ℕ) :
    IsLiftedComplement n {0} (Finset.range n) := by
  refine ⟨by simp, fun y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ heq => ?_⟩
  rw [Finset.mem_singleton] at hp₁ hp₂
  subst hp₁ hp₂
  rw [Finset.mem_range] at hy₁ hy₂
  rw [add_zero, add_zero, Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at heq
  exact ⟨heq, rfl⟩

/-- If `I, J` are an interval factorization of `[n]` and `T` is a lifted complement of `J`, `V` is
a lifted complement of `I`, then `T` and `V` form a lifted complement pair modulo `n`. -/
theorem IsLiftedComplement.pair_comp {n : ℕ} (hn : 1 ≤ n) {I J T V : Finset ℕ}
    (hIJ : IsIntervalFact n I J)
    (hT : IsLiftedComplement n J T)
    (hV : IsLiftedComplement n I V) :
    IsLiftedComplement n T V := by
  induction n using Nat.strong_induction_on generalizing I J T V with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · have h1 : n = 1 := by omega
      subst h1
      obtain ⟨rfl, rfl⟩ := hIJ.of_one
      have hTc : T.card = 1 := by simpa using hT.1
      have hVc : V.card = 1 := by simpa using hV.1
      refine ⟨by rw [hTc, hVc, mul_one], fun v₁ hv₁ t₁ ht₁ v₂ hv₂ t₂ ht₂ _ => ?_⟩
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hTc
      obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hVc
      rw [ht₀, Finset.mem_singleton] at ht₁ ht₂
      rw [hv₀, Finset.mem_singleton] at hv₁ hv₂
      exact ⟨hv₁.trans hv₂.symm, ht₁.trans ht₂.symm⟩
    · by_cases hI : I = {0}
      · have hJ : J = Finset.range n := hIJ.eq_trivial_of_left_singleton hn hI
        have hTc : T.card = 1 := by
          have h1 := hT.1
          rw [hJ, Finset.card_range] at h1
          nlinarith
        obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hTc
        have hVc : V.card = n := by
          have h1 := hV.1
          rw [hI, Finset.card_singleton, one_mul] at h1
          exact h1
        refine ⟨by rw [hTc, hVc, one_mul], fun v₁ hv₁ t₁ ht₁ v₂ hv₂ t₂ ht₂ heq => ?_⟩
        rw [ht₀, Finset.mem_singleton] at ht₁ ht₂
        have heq' : (v₁ + t₀) % n = (v₂ + t₀) % n := by rw [ht₁, ht₂] at heq; exact heq
        have h0I : (0 : ℕ) ∈ I := hIJ.zero_mem_left hn
        have hmod : (v₁ + 0) % n = (v₂ + 0) % n := by
          have h1 : (t₀ + v₁) % n = (t₀ + v₂) % n := by
            rw [add_comm t₀ v₁, add_comm t₀ v₂]; exact heq'
          have hv12 : v₁ % n = v₂ % n := by
            have := congrArg (fun x => (x + (n - t₀ % n)) % n) h1
            rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
            have hadd1 : (t₀ + v₁ + (n - t₀ % n)) % n = v₁ % n := by
              have hlt : t₀ % n < n := Nat.mod_lt t₀ (by omega)
              have hdiv := Nat.mod_add_div t₀ n
              have hsum : t₀ + v₁ + (n - t₀ % n) = v₁ + n * (t₀ / n + 1) := by
                have : n * (t₀ / n + 1) = n * (t₀ / n) + n := by ring
                omega
              rw [hsum, Nat.add_mul_mod_self_left]
            have hadd2 : (t₀ + v₂ + (n - t₀ % n)) % n = v₂ % n := by
              have hlt : t₀ % n < n := Nat.mod_lt t₀ (by omega)
              have hdiv := Nat.mod_add_div t₀ n
              have hsum : t₀ + v₂ + (n - t₀ % n) = v₂ + n * (t₀ / n + 1) := by
                have : n * (t₀ / n + 1) = n * (t₀ / n) + n := by ring
                omega
              rw [hsum, Nat.add_mul_mod_self_left]
            rw [hadd1, hadd2] at this
            exact this
          simpa using hv12
        exact ⟨(hV.2 v₁ hv₁ 0 h0I v₂ hv₂ 0 h0I hmod).1, ht₁.trans ht₂.symm⟩
      · by_cases hJ : J = {0}
        · have hI : I = Finset.range n := hIJ.eq_trivial_of_right_singleton hn hJ
          have hVc : V.card = 1 := by
            have h1 := hV.1
            rw [hI, Finset.card_range] at h1
            nlinarith
          obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hVc
          have hTc : T.card = n := by
            have h1 := hT.1
            rw [hJ, Finset.card_singleton, one_mul] at h1
            exact h1
          refine ⟨by rw [hTc, hVc, mul_one], fun v₁ hv₁ t₁ ht₁ v₂ hv₂ t₂ ht₂ heq => ?_⟩
          rw [hv₀, Finset.mem_singleton] at hv₁ hv₂
          have heq' : (v₀ + t₁) % n = (v₀ + t₂) % n := by rw [hv₁, hv₂] at heq; exact heq
          have h0J : (0 : ℕ) ∈ J := hIJ.zero_mem_right hn
          have hmod : (t₁ + 0) % n = (t₂ + 0) % n := by
            have hv12 : t₁ % n = t₂ % n := by
              have := congrArg (fun x => (x + (n - v₀ % n)) % n) heq'
              rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
              have hadd1 : (v₀ + t₁ + (n - v₀ % n)) % n = t₁ % n := by
                have hlt : v₀ % n < n := Nat.mod_lt v₀ (by omega)
                have hdiv := Nat.mod_add_div v₀ n
                have hsum : v₀ + t₁ + (n - v₀ % n) = t₁ + n * (v₀ / n + 1) := by
                  have : n * (v₀ / n + 1) = n * (v₀ / n) + n := by ring
                  omega
                rw [hsum, Nat.add_mul_mod_self_left]
              have hadd2 : (v₀ + t₂ + (n - v₀ % n)) % n = t₂ % n := by
                have hlt : v₀ % n < n := Nat.mod_lt v₀ (by omega)
                have hdiv := Nat.mod_add_div v₀ n
                have hsum : v₀ + t₂ + (n - v₀ % n) = t₂ + n * (v₀ / n + 1) := by
                  have : n * (v₀ / n + 1) = n * (v₀ / n) + n := by ring
                  omega
                rw [hsum, Nat.add_mul_mod_self_left]
              rw [hadd1, hadd2] at this
              exact this
            simpa using hv12
          exact ⟨hv₁.trans hv₂.symm, (hT.2 t₁ ht₁ 0 h0J t₂ ht₂ 0 h0J hmod).1⟩
        · obtain ⟨r, hr, hdvd, I', J', hIJ', hcase⟩ :=
            interval_factorization_step hn2 hIJ hI hJ
          have hm_pos : 1 ≤ n / r := by
            obtain ⟨k, rfl⟩ := hdvd
            rcases k with _ | k
            · simp at hn
            · rw [Nat.mul_div_cancel_left (k + 1) (by omega)]; omega
          have hm_lt : n / r < n := Nat.div_lt_self (by omega) (by omega)
          have hcard_TV : T.card * V.card = n := by
            have h1 := hIJ.card_mul
            have h2 := hT.1
            have h3 := hV.1
            nlinarith
          rcases hcase with ⟨_, hIeq, hJeq⟩ | ⟨_, hIeq, hJeq⟩
          · have hV' : IsLiftedComplement n
                ((Finset.range r ×ˢ I').image fun p => p.1 + r * p.2) V := hIeq ▸ hV
            obtain ⟨s₀, hs₀, hV_mod, hV_div⟩ :=
              (liftedComplement_block_left_iff hn hr hdvd hIJ' V).mp hV'
            have hT' : IsLiftedComplement n (J'.image fun j => r * j) T := hJeq ▸ hT
            have hT_div := (liftedComplement_block_right_iff hn hr hdvd J' T).mp hT'
            refine ⟨hcard_TV, fun v₁ hv₁ t₁ ht₁ v₂ hv₂ t₂ ht₂ heq => ?_⟩
            have hv1_m : v₁ % r = s₀ := hV_mod v₁ hv₁
            have hv2_m : v₂ % r = s₀ := hV_mod v₂ hv₂
            have ht_mod : t₁ % r = t₂ % r := by
              have hmod_r := congrArg (· % r) heq
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at hmod_r
              have h1 : (v₁ + t₁) % r = (s₀ + t₁ % r) % r := by
                rw [Nat.add_mod, hv1_m, Nat.add_mod s₀ (t₁ % r) r, Nat.mod_mod]
              have h2 : (v₂ + t₂) % r = (s₀ + t₂ % r) % r := by
                rw [Nat.add_mod, hv2_m, Nat.add_mod s₀ (t₂ % r) r, Nat.mod_mod]
              rw [h1, h2] at hmod_r
              have ht1_lt : t₁ % r < r := Nat.mod_lt t₁ (by omega)
              have ht2_lt : t₂ % r < r := Nat.mod_lt t₂ (by omega)
              rcases lt_or_ge (s₀ + t₁ % r) r with hlt1 | hge1 <;>
                rcases lt_or_ge (s₀ + t₂ % r) r with hlt2 | hge2
              · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_r; omega
              · have hsub2 : s₀ + t₂ % r - r < r := by omega
                rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod hge2,
                  Nat.mod_eq_of_lt hsub2] at hmod_r; omega
              · have hsub1 : s₀ + t₁ % r - r < r := by omega
                rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub1,
                  Nat.mod_eq_of_lt hlt2] at hmod_r; omega
              · have hsub1 : s₀ + t₁ % r - r < r := by omega
                have hsub2 : s₀ + t₂ % r - r < r := by omega
                rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub1,
                  Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub2] at hmod_r; omega
            set s := t₁ % r
            have hs_lt : s < r := Nat.mod_lt t₁ (by omega)
            have hTV_div : IsLiftedComplement (n / r)
                ((T.filter (· % r = s)).image (· / r)) (V.image (· / r)) :=
              ih (n / r) hm_lt hm_pos hIJ' (hT_div s hs_lt) hV_div
            have hv1_eq : v₁ = s₀ + r * (v₁ / r) := by rw [← hv1_m, Nat.mod_add_div v₁ r]
            have hv2_eq : v₂ = s₀ + r * (v₂ / r) := by rw [← hv2_m, Nat.mod_add_div v₂ r]
            have ht1_eq : t₁ = s + r * (t₁ / r) := by rw [Nat.mod_add_div t₁ r]
            have ht2_eq : t₂ = s + r * (t₂ / r) := by rw [ht_mod, Nat.mod_add_div t₂ r]
            have hdiv_m : (v₁ / r + t₁ / r) % (n / r) = (v₂ / r + t₂ / r) % (n / r) := by
              have hn_eq : n = r * (n / r) := (Nat.mul_div_cancel' hdvd).symm
              have heq_div := congrArg (· / r) heq
              rcases lt_or_ge (s₀ + s) r with hlt | hge
              · have hs1 : v₁ + t₁ = (s₀ + s) + r * (v₁ / r + t₁ / r) := by
                  conv_lhs => rw [hv1_eq, ht1_eq]
                  ring
                have hs2 : v₂ + t₂ = (s₀ + s) + r * (v₂ / r + t₂ / r) := by
                  conv_lhs => rw [hv2_eq, ht2_eq]
                  ring
                rw [hs1, hs2, hn_eq] at heq_div
                have hm1 : ((s₀ + s) + r * (v₁ / r + t₁ / r)) % (r * (n / r)) =
                    (s₀ + s) + r * ((v₁ / r + t₁ / r) % (n / r)) := by
                  have hrem : (v₁ / r + t₁ / r) = (v₁ / r + t₁ / r) % (n / r) +
                      (n / r) * ((v₁ / r + t₁ / r) / (n / r)) :=
                    (Nat.mod_add_div _ _).symm
                  have hlt' : (s₀ + s) + r * ((v₁ / r + t₁ / r) % (n / r)) < r * (n / r) := by
                    have hm_lt' : (v₁ / r + t₁ / r) % (n / r) + 1 ≤ n / r :=
                      Nat.mod_lt _ (by omega)
                    have hr_mul : r * ((v₁ / r + t₁ / r) % (n / r) + 1) ≤ r * (n / r) :=
                      Nat.mul_le_mul_left r hm_lt'
                    linarith
                  conv_lhs => rw [hrem, mul_add, ← add_assoc, ← mul_assoc,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
                have hm2 : ((s₀ + s) + r * (v₂ / r + t₂ / r)) % (r * (n / r)) =
                    (s₀ + s) + r * ((v₂ / r + t₂ / r) % (n / r)) := by
                  have hrem : (v₂ / r + t₂ / r) = (v₂ / r + t₂ / r) % (n / r) +
                      (n / r) * ((v₂ / r + t₂ / r) / (n / r)) :=
                    (Nat.mod_add_div _ _).symm
                  have hlt' : (s₀ + s) + r * ((v₂ / r + t₂ / r) % (n / r)) < r * (n / r) := by
                    have hm_lt' : (v₂ / r + t₂ / r) % (n / r) + 1 ≤ n / r :=
                      Nat.mod_lt _ (by omega)
                    have hr_mul : r * ((v₂ / r + t₂ / r) % (n / r) + 1) ≤ r * (n / r) :=
                      Nat.mul_le_mul_left r hm_lt'
                    linarith
                  conv_lhs => rw [hrem, mul_add, ← add_assoc, ← mul_assoc,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
                rw [hm1, hm2, Nat.add_mul_div_left _ _ (by omega),
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt,
                  zero_add, zero_add] at heq_div
                exact heq_div
              · set d := s₀ + s - r
                have hd_lt : d < r := by omega
                have hs1 : v₁ + t₁ = d + r * (v₁ / r + t₁ / r + 1) := by
                  have : r * (v₁ / r + t₁ / r + 1) = r * (v₁ / r) + r * (t₁ / r) + r := by ring
                  conv_lhs => rw [hv1_eq, ht1_eq]
                  omega
                have hs2 : v₂ + t₂ = d + r * (v₂ / r + t₂ / r + 1) := by
                  have : r * (v₂ / r + t₂ / r + 1) = r * (v₂ / r) + r * (t₂ / r) + r := by ring
                  conv_lhs => rw [hv2_eq, ht2_eq]
                  omega
                rw [hs1, hs2, hn_eq] at heq_div
                have hm1 : (d + r * (v₁ / r + t₁ / r + 1)) % (r * (n / r)) =
                    d + r * ((v₁ / r + t₁ / r + 1) % (n / r)) := by
                  have hrem : (v₁ / r + t₁ / r + 1) = (v₁ / r + t₁ / r + 1) % (n / r) +
                      (n / r) * ((v₁ / r + t₁ / r + 1) / (n / r)) :=
                    (Nat.mod_add_div _ _).symm
                  have hlt' : d + r * ((v₁ / r + t₁ / r + 1) % (n / r)) < r * (n / r) := by
                    have hm_lt' : (v₁ / r + t₁ / r + 1) % (n / r) + 1 ≤ n / r :=
                      Nat.mod_lt _ (by omega)
                    have hr_mul : r * ((v₁ / r + t₁ / r + 1) % (n / r) + 1) ≤ r * (n / r) :=
                      Nat.mul_le_mul_left r hm_lt'
                    linarith
                  conv_lhs => rw [hrem, mul_add, ← add_assoc, ← mul_assoc,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
                have hm2 : (d + r * (v₂ / r + t₂ / r + 1)) % (r * (n / r)) =
                    d + r * ((v₂ / r + t₂ / r + 1) % (n / r)) := by
                  have hrem : (v₂ / r + t₂ / r + 1) = (v₂ / r + t₂ / r + 1) % (n / r) +
                      (n / r) * ((v₂ / r + t₂ / r + 1) / (n / r)) :=
                    (Nat.mod_add_div _ _).symm
                  have hlt' : d + r * ((v₂ / r + t₂ / r + 1) % (n / r)) < r * (n / r) := by
                    have hm_lt' : (v₂ / r + t₂ / r + 1) % (n / r) + 1 ≤ n / r :=
                      Nat.mod_lt _ (by omega)
                    have hr_mul : r * ((v₂ / r + t₂ / r + 1) % (n / r) + 1) ≤ r * (n / r) :=
                      Nat.mul_le_mul_left r hm_lt'
                    linarith
                  conv_lhs => rw [hrem, mul_add, ← add_assoc, ← mul_assoc,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
                rw [hm1, hm2, Nat.add_mul_div_left _ _ (by omega),
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd_lt,
                  zero_add, zero_add] at heq_div
                have hadd1 : (v₁ / r + t₁ / r + 1) % (n / r) =
                    ((v₁ / r + t₁ / r) % (n / r) + 1) % (n / r) :=
                  (Nat.mod_add_mod _ (n / r) 1).symm
                have hadd2 : (v₂ / r + t₂ / r + 1) % (n / r) =
                    ((v₂ / r + t₂ / r) % (n / r) + 1) % (n / r) :=
                  (Nat.mod_add_mod _ (n / r) 1).symm
                have hm := congrArg (fun x => (x + (n / r - 1)) % (n / r)) heq_div
                rw [hadd1, hadd2, Nat.mod_add_mod, Nat.mod_add_mod,
                  add_assoc, show 1 + (n / r - 1) = n / r by omega, Nat.add_mod_right,
                  add_assoc, show 1 + (n / r - 1) = n / r by omega, Nat.add_mod_right,
                  Nat.mod_mod, Nat.mod_mod] at hm
                exact hm
            have h1 := hTV_div.2
              (v₁ / r) (Finset.mem_image_of_mem _ hv₁)
              (t₁ / r) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht₁, rfl⟩))
              (v₂ / r) (Finset.mem_image_of_mem _ hv₂)
              (t₂ / r) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht₂, ht_mod.symm⟩))
              hdiv_m
            exact ⟨by rw [hv1_eq, hv2_eq, h1.1], by rw [ht1_eq, ht2_eq, h1.2]⟩
          · have hT' : IsLiftedComplement n
                ((Finset.range r ×ˢ J').image fun p => p.1 + r * p.2) T := hJeq ▸ hT
            obtain ⟨s₀, hs₀, hT_mod, hT_div⟩ :=
              (liftedComplement_block_left_iff hn hr hdvd hIJ'.comm T).mp hT'
            have hV' : IsLiftedComplement n (I'.image fun i => r * i) V := hIeq ▸ hV
            have hV_div := (liftedComplement_block_right_iff hn hr hdvd I' V).mp hV'
            refine ⟨hcard_TV, fun v₁ hv₁ t₁ ht₁ v₂ hv₂ t₂ ht₂ heq => ?_⟩
            have ht1_m : t₁ % r = s₀ := hT_mod t₁ ht₁
            have ht2_m : t₂ % r = s₀ := hT_mod t₂ ht₂
            have hv_mod : v₁ % r = v₂ % r := by
              have hmod_r := congrArg (· % r) heq
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at hmod_r
              have h1 : (v₁ + t₁) % r = (s₀ + v₁ % r) % r := by
                rw [add_comm v₁ t₁, Nat.add_mod, ht1_m, Nat.add_mod s₀ (v₁ % r) r, Nat.mod_mod]
              have h2 : (v₂ + t₂) % r = (s₀ + v₂ % r) % r := by
                rw [add_comm v₂ t₂, Nat.add_mod, ht2_m, Nat.add_mod s₀ (v₂ % r) r, Nat.mod_mod]
              rw [h1, h2] at hmod_r
              have hv1_lt : v₁ % r < r := Nat.mod_lt v₁ (by omega)
              have hv2_lt : v₂ % r < r := Nat.mod_lt v₂ (by omega)
              rcases lt_or_ge (s₀ + v₁ % r) r with hlt1 | hge1 <;>
                rcases lt_or_ge (s₀ + v₂ % r) r with hlt2 | hge2
              · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_r; omega
              · have hsub2 : s₀ + v₂ % r - r < r := by omega
                rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod hge2,
                  Nat.mod_eq_of_lt hsub2] at hmod_r; omega
              · have hsub1 : s₀ + v₁ % r - r < r := by omega
                rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub1,
                  Nat.mod_eq_of_lt hlt2] at hmod_r; omega
              · have hsub1 : s₀ + v₁ % r - r < r := by omega
                have hsub2 : s₀ + v₂ % r - r < r := by omega
                rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub1,
                  Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub2] at hmod_r; omega
            set s := v₁ % r
            have hs_lt : s < r := Nat.mod_lt v₁ (by omega)
            have hTV_div : IsLiftedComplement (n / r)
                (T.image (· / r)) ((V.filter (· % r = s)).image (· / r)) :=
              ih (n / r) hm_lt hm_pos hIJ' hT_div (hV_div s hs_lt)
            have ht1_eq : t₁ = s₀ + r * (t₁ / r) := by rw [← ht1_m, Nat.mod_add_div t₁ r]
            have ht2_eq : t₂ = s₀ + r * (t₂ / r) := by rw [← ht2_m, Nat.mod_add_div t₂ r]
            have hv1_eq : v₁ = s + r * (v₁ / r) := by rw [Nat.mod_add_div v₁ r]
            have hv2_eq : v₂ = s + r * (v₂ / r) := by rw [hv_mod, Nat.mod_add_div v₂ r]
            have hdiv_m : (v₁ / r + t₁ / r) % (n / r) = (v₂ / r + t₂ / r) % (n / r) := by
              have hn_eq : n = r * (n / r) := (Nat.mul_div_cancel' hdvd).symm
              have heq_div := congrArg (· / r) heq
              rcases lt_or_ge (s₀ + s) r with hlt | hge
              · have hs1 : v₁ + t₁ = (s₀ + s) + r * (v₁ / r + t₁ / r) := by
                  conv_lhs => rw [hv1_eq, ht1_eq]
                  ring
                have hs2 : v₂ + t₂ = (s₀ + s) + r * (v₂ / r + t₂ / r) := by
                  conv_lhs => rw [hv2_eq, ht2_eq]
                  ring
                rw [hs1, hs2, hn_eq] at heq_div
                have hm1 : ((s₀ + s) + r * (v₁ / r + t₁ / r)) % (r * (n / r)) =
                    (s₀ + s) + r * ((v₁ / r + t₁ / r) % (n / r)) := by
                  have hrem : (v₁ / r + t₁ / r) = (v₁ / r + t₁ / r) % (n / r) +
                      (n / r) * ((v₁ / r + t₁ / r) / (n / r)) :=
                    (Nat.mod_add_div _ _).symm
                  have hlt' : (s₀ + s) + r * ((v₁ / r + t₁ / r) % (n / r)) < r * (n / r) := by
                    have hm_lt' : (v₁ / r + t₁ / r) % (n / r) + 1 ≤ n / r :=
                      Nat.mod_lt _ (by omega)
                    have hr_mul : r * ((v₁ / r + t₁ / r) % (n / r) + 1) ≤ r * (n / r) :=
                      Nat.mul_le_mul_left r hm_lt'
                    linarith
                  conv_lhs => rw [hrem, mul_add, ← add_assoc, ← mul_assoc,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
                have hm2 : ((s₀ + s) + r * (v₂ / r + t₂ / r)) % (r * (n / r)) =
                    (s₀ + s) + r * ((v₂ / r + t₂ / r) % (n / r)) := by
                  have hrem : (v₂ / r + t₂ / r) = (v₂ / r + t₂ / r) % (n / r) +
                      (n / r) * ((v₂ / r + t₂ / r) / (n / r)) :=
                    (Nat.mod_add_div _ _).symm
                  have hlt' : (s₀ + s) + r * ((v₂ / r + t₂ / r) % (n / r)) < r * (n / r) := by
                    have hm_lt' : (v₂ / r + t₂ / r) % (n / r) + 1 ≤ n / r :=
                      Nat.mod_lt _ (by omega)
                    have hr_mul : r * ((v₂ / r + t₂ / r) % (n / r) + 1) ≤ r * (n / r) :=
                      Nat.mul_le_mul_left r hm_lt'
                    linarith
                  conv_lhs => rw [hrem, mul_add, ← add_assoc, ← mul_assoc,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
                rw [hm1, hm2, Nat.add_mul_div_left _ _ (by omega),
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt,
                  zero_add, zero_add] at heq_div
                exact heq_div
              · set d := s₀ + s - r
                have hd_lt : d < r := by omega
                have hs1 : v₁ + t₁ = d + r * (v₁ / r + t₁ / r + 1) := by
                  have : r * (v₁ / r + t₁ / r + 1) = r * (v₁ / r) + r * (t₁ / r) + r := by ring
                  conv_lhs => rw [hv1_eq, ht1_eq]
                  omega
                have hs2 : v₂ + t₂ = d + r * (v₂ / r + t₂ / r + 1) := by
                  have : r * (v₂ / r + t₂ / r + 1) = r * (v₂ / r) + r * (t₂ / r) + r := by ring
                  conv_lhs => rw [hv2_eq, ht2_eq]
                  omega
                rw [hs1, hs2, hn_eq] at heq_div
                have hm1 : (d + r * (v₁ / r + t₁ / r + 1)) % (r * (n / r)) =
                    d + r * ((v₁ / r + t₁ / r + 1) % (n / r)) := by
                  have hrem : (v₁ / r + t₁ / r + 1) = (v₁ / r + t₁ / r + 1) % (n / r) +
                      (n / r) * ((v₁ / r + t₁ / r + 1) / (n / r)) :=
                    (Nat.mod_add_div _ _).symm
                  have hlt' : d + r * ((v₁ / r + t₁ / r + 1) % (n / r)) < r * (n / r) := by
                    have hm_lt' : (v₁ / r + t₁ / r + 1) % (n / r) + 1 ≤ n / r :=
                      Nat.mod_lt _ (by omega)
                    have hr_mul : r * ((v₁ / r + t₁ / r + 1) % (n / r) + 1) ≤ r * (n / r) :=
                      Nat.mul_le_mul_left r hm_lt'
                    linarith
                  conv_lhs => rw [hrem, mul_add, ← add_assoc, ← mul_assoc,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
                have hm2 : (d + r * (v₂ / r + t₂ / r + 1)) % (r * (n / r)) =
                    d + r * ((v₂ / r + t₂ / r + 1) % (n / r)) := by
                  have hrem : (v₂ / r + t₂ / r + 1) = (v₂ / r + t₂ / r + 1) % (n / r) +
                      (n / r) * ((v₂ / r + t₂ / r + 1) / (n / r)) :=
                    (Nat.mod_add_div _ _).symm
                  have hlt' : d + r * ((v₂ / r + t₂ / r + 1) % (n / r)) < r * (n / r) := by
                    have hm_lt' : (v₂ / r + t₂ / r + 1) % (n / r) + 1 ≤ n / r :=
                      Nat.mod_lt _ (by omega)
                    have hr_mul : r * ((v₂ / r + t₂ / r + 1) % (n / r) + 1) ≤ r * (n / r) :=
                      Nat.mul_le_mul_left r hm_lt'
                    linarith
                  conv_lhs => rw [hrem, mul_add, ← add_assoc, ← mul_assoc,
                    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
                rw [hm1, hm2, Nat.add_mul_div_left _ _ (by omega),
                  Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd_lt,
                  zero_add, zero_add] at heq_div
                have hadd1 : (v₁ / r + t₁ / r + 1) % (n / r) =
                    ((v₁ / r + t₁ / r) % (n / r) + 1) % (n / r) :=
                  (Nat.mod_add_mod _ (n / r) 1).symm
                have hadd2 : (v₂ / r + t₂ / r + 1) % (n / r) =
                    ((v₂ / r + t₂ / r) % (n / r) + 1) % (n / r) :=
                  (Nat.mod_add_mod _ (n / r) 1).symm
                have hm := congrArg (fun x => (x + (n / r - 1)) % (n / r)) heq_div
                rw [hadd1, hadd2, Nat.mod_add_mod, Nat.mod_add_mod,
                  add_assoc, show 1 + (n / r - 1) = n / r by omega, Nat.add_mod_right,
                  add_assoc, show 1 + (n / r - 1) = n / r by omega, Nat.add_mod_right,
                  Nat.mod_mod, Nat.mod_mod] at hm
                exact hm
            have h1 := hTV_div.2
              (v₁ / r) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv₁, rfl⟩))
              (t₁ / r) (Finset.mem_image_of_mem _ ht₁)
              (v₂ / r) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv₂, hv_mod.symm⟩))
              (t₂ / r) (Finset.mem_image_of_mem _ ht₂)
              hdiv_m
            exact ⟨by rw [hv1_eq, hv2_eq, h1.1], by rw [ht1_eq, ht2_eq, h1.2]⟩

private def resSumBC (n r B : ℕ) (F : ℤ[X]) : ℤ :=
  ∑ t ∈ Finset.range B, F.coeff (r + t * n)

private lemma resSumBC_add (n r B : ℕ) (F G : ℤ[X]) :
    resSumBC n r B (F + G) = resSumBC n r B F + resSumBC n r B G := by
  simp [resSumBC, Finset.sum_add_distrib]

private lemma resSumBC_X_pow_mul_X_pow_sub_one {n r B k : ℕ} (hn : 1 ≤ n) (hr : r < n)
    (hB : k + n < B * n) :
    resSumBC n r B ((X : ℤ[X]) ^ k * (X ^ n - 1)) = 0 := by
  have hmul : (X : ℤ[X]) ^ k * (X ^ n - 1) = X ^ (k + n) - X ^ k := by
    rw [mul_sub, mul_one, pow_add]
  rw [hmul, resSumBC]
  simp only [coeff_sub, coeff_X_pow, Finset.sum_sub_distrib]
  have h1 : (∑ t ∈ Finset.range B, if r + t * n = k + n then (1 : ℤ) else 0) =
      if k % n = r then 1 else 0 := by
    by_cases hkr : k % n = r
    · rw [ite_eq_left hkr]
      have hdiv_lt : k / n + 1 < B := by
        have hmod := Nat.div_add_mod k n
        nlinarith
      rw [Finset.sum_eq_single (k / n + 1)]
      · rw [ite_eq_left]; have hmod := Nat.div_add_mod k n; linarith
      · intro t _ hne
        rw [ite_eq_right]
        intro heq
        have ht_eq : (r + t * n) / n = (k + n) / n := congrArg (· / n) heq
        rw [Nat.add_mul_div_right r t (by omega), Nat.div_eq_of_lt hr, zero_add,
          Nat.add_div_right k (by omega)] at ht_eq
        exact hne ht_eq
      · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
    · rw [ite_eq_right hkr]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      intro heq
      have hmod_eq : (r + t * n) % n = (k + n) % n := congrArg (· % n) heq
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.add_mod_right] at hmod_eq
      exact hkr hmod_eq.symm
  have h2 : (∑ t ∈ Finset.range B, if r + t * n = k then (1 : ℤ) else 0) =
      if k % n = r then 1 else 0 := by
    by_cases hkr : k % n = r
    · rw [ite_eq_left hkr]
      have hdiv_lt : k / n < B := by
        have hmod := Nat.div_add_mod k n
        nlinarith
      rw [Finset.sum_eq_single (k / n)]
      · rw [ite_eq_left]; have hmod := Nat.div_add_mod k n; linarith
      · intro t _ hne
        rw [ite_eq_right]
        intro heq
        have ht_eq : (r + t * n) / n = k / n := congrArg (· / n) heq
        rw [Nat.add_mul_div_right r t (by omega), Nat.div_eq_of_lt hr, zero_add] at ht_eq
        exact hne ht_eq
      · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
    · rw [ite_eq_right hkr]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      intro heq
      have hmod_eq : (r + t * n) % n = k % n := congrArg (· % n) heq
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at hmod_eq
      exact hkr hmod_eq.symm
  rw [h1, h2, sub_self]

private lemma resSumBC_range {n r B : ℕ} (hr : r < n) (hB : 1 ≤ B) :
    resSumBC n r B ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) = 1 := by
  rw [resSumBC]
  simp_rw [coeff_finset_sum_X_pow_bc, Finset.mem_range]
  rw [Finset.sum_eq_single 0]
  · simp [hr]
  · intro t _ hne
    have hge : n ≤ r + t * n := by
      rcases t with _ | t
      · exact absurd rfl hne
      · nlinarith
    simp [not_lt.mpr hge]
  · intro hnot; exact absurd (Finset.mem_range.mpr hB) hnot

/-- If `P₀(z) * Y_poly(z) = [n]_z + (z^n - 1) * M(z)` with `0 ∈ P₀` and `Y_poly ≥ 0`, then
`Y_poly` has `{0, 1}` coefficients and its support is a lifted complement of `P₀` modulo `n`. -/
theorem IsLiftedComplement.of_nonneg_poly_eq {n : ℕ} (hn : 1 ≤ n)
    {P₀ : Finset ℕ} (h0P : 0 ∈ P₀) {Y_poly M_poly : ℤ[X]}
    (hYnn : ∀ k : ℕ, 0 ≤ Y_poly.coeff k)
    (heq : (P₀.sum fun p => (X : ℤ[X]) ^ p) * Y_poly =
      ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) + (X ^ n - 1) * M_poly) :
    (∀ k : ℕ, Y_poly.coeff k = 0 ∨ Y_poly.coeff k = 1) ∧
    (∃ Y : Finset ℕ, Y_poly = (Y.sum fun y => (X : ℤ[X]) ^ y) ∧ IsLiftedComplement n P₀ Y) := by
  let P0p : ℤ[X] := P₀.sum fun p => X ^ p
  let Np : ℤ[X] := (Finset.range n).sum fun t => X ^ t
  have hY01 : ∀ k : ℕ, Y_poly.coeff k = 0 ∨ Y_poly.coeff k = 1 := by
    intro k
    set r := k % n
    set t0 := k / n
    have hr : r < n := Nat.mod_lt k (by omega)
    set B : ℕ := P₀.sup id + Y_poly.natDegree + M_poly.natDegree + t0 + n + 3
    have hB1 : 1 ≤ B := Nat.succ_le_of_lt (Nat.add_pos_right _ (by decide))
    have hres_rhs : resSumBC n r B (Np + (X ^ n - 1) * M_poly) = 1 := by
      rw [resSumBC_add, resSumBC_range hr hB1]
      have hM : resSumBC n r B ((X ^ n - 1) * M_poly) = 0 := by
        rw [Polynomial.as_sum_range_C_mul_X_pow M_poly, Finset.mul_sum, resSumBC]
        simp_rw [finsetSum_coeff]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hm_le : m ≤ M_poly.natDegree := by omega
        have hmn : m + n < B := by
          change m + n < P₀.sup id + Y_poly.natDegree + M_poly.natDegree + t0 + n + 3
          linarith
        have hkn : m + n < B * n := lt_of_lt_of_le hmn (Nat.le_mul_of_pos_right B hn)
        have hterm : (X ^ n - 1 : ℤ[X]) * (C (M_poly.coeff m) * X ^ m) =
            C (M_poly.coeff m) * (X ^ m * (X ^ n - 1)) := by ring
        have hres0 := resSumBC_X_pow_mul_X_pow_sub_one hn hr hkn
        calc (∑ t ∈ Finset.range B, ((X ^ n - 1) * (C (M_poly.coeff m) * X ^ m)).coeff (r + t * n))
            = ∑ t ∈ Finset.range B, (C (M_poly.coeff m) * (X ^ m * (X ^ n - 1))).coeff (r + t * n) := by
              refine Finset.sum_congr rfl fun t _ => by rw [hterm]
          _ = M_poly.coeff m * resSumBC n r B (X ^ m * (X ^ n - 1)) := by
              simp [resSumBC, Finset.mul_sum]
          _ = 0 := by rw [hres0, mul_zero]
      rw [hM, add_zero]
    have hres_lhs : resSumBC n r B (P0p * Y_poly) = 1 := by rw [heq, hres_rhs]
    have hPY_nn : ∀ m : ℕ, 0 ≤ (P0p * Y_poly).coeff m := by
      intro m
      rw [poly_coeff_mul_range_bc]
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hYnn _)
      rw [coeff_finset_sum_X_pow_bc]
      split_ifs <;> norm_num
    have hle_sum : (P0p * Y_poly).coeff (r + t0 * n) ≤ resSumBC n r B (P0p * Y_poly) := by
      rw [resSumBC]
      exact Finset.single_le_sum (fun t _ => hPY_nn (r + t * n))
        (Finset.mem_range.mpr (by omega : t0 < B))
    have hY_le_PY : Y_poly.coeff k ≤ (P0p * Y_poly).coeff (r + t0 * n) := by
      have hk_eq : r + t0 * n = k := by
        dsimp [r, t0]
        rw [add_comm, mul_comm]
        exact Nat.div_add_mod k n
      rw [hk_eq, poly_coeff_mul_range_bc]
      have h0mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hs := Finset.single_le_sum (f := fun i => P0p.coeff i * Y_poly.coeff (k - i))
        (fun i _ => mul_nonneg (by
          rw [coeff_finset_sum_X_pow_bc]
          split_ifs <;> norm_num) (hYnn _)) h0mem
      have hP0_0 : P0p.coeff 0 = 1 := by
        dsimp [P0p]; rw [coeff_finset_sum_X_pow_bc, ite_eq_left h0P]
      simpa [hP0_0] using hs
    have hk_nn := hYnn k
    omega
  refine ⟨hY01, ?_⟩
  let Y : Finset ℕ := (Finset.range (Y_poly.natDegree + 1)).filter fun y => Y_poly.coeff y = 1
  have hY_eq : Y_poly = Y.sum fun y => (X : ℤ[X]) ^ y := by
    ext k
    rw [coeff_finset_sum_X_pow_bc]
    by_cases hk : k < Y_poly.natDegree + 1
    · rcases hY01 k with h0 | h1
      · have hnot : k ∉ Y := by simp [Y, h0]
        rw [ite_eq_right hnot, h0]
      · have hmem : k ∈ Y := by simp [Y, hk, h1]
        rw [ite_eq_left hmem, h1]
    · have hnot : k ∉ Y := by simp [Y]; omega
      rw [ite_eq_right hnot]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨Y, hY_eq, ?_⟩
  have heq' : (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Y.sum fun y => (X : ℤ[X]) ^ y) =
      Np + (X ^ n - 1) * M_poly := by
    rw [← hY_eq]; exact heq
  have hcard : P₀.card * Y.card = n := by
    have hev := congrArg (Polynomial.eval (1 : ℤ)) heq'
    simp only [Np, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one,
      eval_finsetSum, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_range, sub_self, zero_mul, add_zero] at hev
    exact_mod_cast hev
  set B : ℕ := P₀.sup id + Y.sup id + M_poly.natDegree + n + 3
  have hB1 : 1 ≤ B := by omega
  have hres_eq : ∀ r < n, ((P₀ ×ˢ Y).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = r).card = 1 := by
    intro r hr
    have hL : resSumBC n r B (P0p * (Y.sum fun y => (X : ℤ[X]) ^ y)) =
        (((P₀ ×ˢ Y).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = r).card : ℤ) := by
      rw [resSumBC]
      have hcoeff : ∀ t, (P0p * (Y.sum fun y => (X : ℤ[X]) ^ y)).coeff (r + t * n) =
          (((P₀ ×ˢ Y).filter fun q : ℕ × ℕ => q.1 + q.2 = r + t * n).card : ℤ) :=
        fun t => coeff_mul_X_pow_sum_bc P₀ Y (r + t * n)
      simp_rw [hcoeff, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_product] at hq
      have hp_le : q.1 ≤ P₀.sup id := Finset.le_sup (f := id) hq.1
      have hq_le : q.2 ≤ Y.sup id := Finset.le_sup (f := id) hq.2
      have hsum_lt : q.1 + q.2 < B * n := by
        have : B ≤ B * n := Nat.le_mul_of_pos_right B (by omega)
        omega
      by_cases hmod : (q.1 + q.2) % n = r
      · rw [ite_eq_left hmod, Nat.cast_one]
        have hdiv_lt : (q.1 + q.2) / n < B := by
          have := Nat.div_add_mod (q.1 + q.2) n
          nlinarith
        rw [Finset.sum_eq_single ((q.1 + q.2) / n)]
        · have heq_div : r + (q.1 + q.2) / n * n = q.1 + q.2 := by
            have := Nat.div_add_mod (q.1 + q.2) n
            linarith
          simp [heq_div]
        · intro t _ hne
          rw [ite_eq_right]
          · simp
          · intro heqt
            have hdiv := congrArg (· / n) heqt
            rw [Nat.add_mul_div_right r t (by omega), Nat.div_eq_of_lt hr, zero_add] at hdiv
            exact hne hdiv.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
      · rw [ite_eq_right hmod, Nat.cast_zero]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [ite_eq_right]
        · simp
        · intro heqt
          have hmod_eq := congrArg (· % n) heqt
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at hmod_eq
          exact hmod hmod_eq
    have hR : resSumBC n r B (Np + (X ^ n - 1) * M_poly) = 1 := by
      rw [resSumBC_add, resSumBC_range hr hB1]
      have hM : resSumBC n r B ((X ^ n - 1) * M_poly) = 0 := by
        rw [Polynomial.as_sum_range_C_mul_X_pow M_poly, Finset.mul_sum, resSumBC]
        simp_rw [finsetSum_coeff]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hm_le : m ≤ M_poly.natDegree := by omega
        have hkn : m + n < B * n :=
          lt_of_lt_of_le (by dsimp [B]; omega) (Nat.le_mul_of_pos_right B (by omega))
        have hterm : (X ^ n - 1 : ℤ[X]) * (C (M_poly.coeff m) * X ^ m) =
            C (M_poly.coeff m) * (X ^ m * (X ^ n - 1)) := by ring
        have hres0 := resSumBC_X_pow_mul_X_pow_sub_one hn hr hkn
        calc (∑ t ∈ Finset.range B, ((X ^ n - 1) * (C (M_poly.coeff m) * X ^ m)).coeff (r + t * n))
            = ∑ t ∈ Finset.range B, (C (M_poly.coeff m) * (X ^ m * (X ^ n - 1))).coeff (r + t * n) := by
              refine Finset.sum_congr rfl fun t _ => by rw [hterm]
          _ = M_poly.coeff m * resSumBC n r B (X ^ m * (X ^ n - 1)) := by
              simp [resSumBC, Finset.mul_sum]
          _ = 0 := by rw [hres0, mul_zero]
      rw [hM, add_zero]
    have hLR : resSumBC n r B (P0p * (Y.sum fun y => (X : ℤ[X]) ^ y)) =
        resSumBC n r B (Np + (X ^ n - 1) * M_poly) := by
      rw [heq']
    rw [hL, hR] at hLR
    exact_mod_cast hLR
  refine ⟨hcard, fun y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ heq_mod => ?_⟩
  set r := (y₁ + p₁) % n
  have hr : r < n := Nat.mod_lt _ (by omega)
  have hcard1 := hres_eq r hr
  rw [Finset.card_eq_one] at hcard1
  obtain ⟨q, hq⟩ := hcard1
  have hm1 : (p₁, y₁) ∈ (P₀ ×ˢ Y).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = r :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hy₁⟩, by simp [r, add_comm]⟩
  have hm2 : (p₂, y₂) ∈ (P₀ ×ˢ Y).filter fun q : ℕ × ℕ => (q.1 + q.2) % n = r :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₂, hy₂⟩, by
      rw [add_comm p₂ y₂, ← heq_mod]⟩
  rw [hq, Finset.mem_singleton] at hm1 hm2
  have h12 := hm1.trans hm2.symm
  exact ⟨congrArg Prod.snd h12, congrArg Prod.fst h12⟩

private lemma prog_sum_eq_sub (n u w : ℕ) (hle : u ≤ w) (hmod : u % n = w % n) :
    (X ^ n - 1 : ℤ[X]) *
      (∑ t ∈ Finset.range ((w - u) / n), (X : ℤ[X]) ^ (u + t * n)) =
    (X : ℤ[X]) ^ w - (X : ℤ[X]) ^ u := by
  have hdvd : n ∣ w - u := by
    have h1 := Nat.div_add_mod w n
    have h2 := Nat.div_add_mod u n
    refine ⟨w / n - u / n, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [Finset.mul_sum]
  have hrew : ∀ t : ℕ, (X ^ n - 1 : ℤ[X]) * (X : ℤ[X]) ^ (u + t * n) =
      (X : ℤ[X]) ^ (u + (t + 1) * n) - (X : ℤ[X]) ^ (u + t * n) := by
    intro t; rw [sub_mul, one_mul, ← pow_add]; congr 2; ring
  simp_rw [hrew]
  rw [Finset.sum_range_sub (fun t => (X : ℤ[X]) ^ (u + t * n)) ((w - u) / n),
    zero_mul, add_zero]
  have hadd : u + (w - u) / n * n = w := by
    rw [mul_comm, Nat.mul_div_cancel' hdvd]
    omega
  rw [hadd]

private lemma sum_lifted_complement_eq_sum_reps {n : ℕ} (hn : 1 ≤ n) {U V : Finset ℕ}
    (hUV : IsLiftedComplement n U V) (rep : Finset ℕ → Finset ℕ → ℕ → ℕ)
    (hrep : ∀ r < n, ∃ u ∈ U, ∃ v ∈ V, (u + v) % n = r ∧ rep U V r = u + v) :
    (U.sum fun u => (X : ℤ[X]) ^ u) * (V.sum fun v => (X : ℤ[X]) ^ v) =
      ∑ r ∈ Finset.range n, (X : ℤ[X]) ^ (rep U V r) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun q _ => (q.1 + q.2) % n) ?_ ?_ ?_ ?_
  · intro q _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_product] at hq₁ hq₂
    obtain ⟨h1, h2⟩ := hUV.2 q₁.2 hq₁.2 q₁.1 hq₁.1 q₂.2 hq₂.2 q₂.1 hq₂.1
      (by rw [add_comm q₁.2, add_comm q₂.2]; exact heq)
    exact Prod.ext h2 h1
  · intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨u, hu, v, hv, huv, _⟩ := hrep r hr
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
  · intro q hq
    rw [Finset.mem_product] at hq
    have hr : (q.1 + q.2) % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨u, hu, v, hv, huv, hval⟩ := hrep ((q.1 + q.2) % n) hr
    obtain ⟨h1, h2⟩ := hUV.2 q.2 hq.2 q.1 hq.1 v hv u hu
      (by rw [add_comm q.2, add_comm v]; exact huv.symm)
    rw [hval, h2, h1]

/-- Progression rule for `(W - U) / (z^n - 1)` when `U = A + B` and `W = C + D` are both
lifted complement sumsets modulo `n`. -/
theorem progression_rule_spec {n : ℕ} (hn : 1 ≤ n)
    {A B C D : Finset ℕ} (hAB : IsLiftedComplement n A B) (hCD : IsLiftedComplement n C D)
    {E : ℤ[X]}
    (heq : (X ^ n - 1 : ℤ[X]) * E =
      (C.sum fun c => (X : ℤ[X]) ^ c) * (D.sum fun d => (X : ℤ[X]) ^ d) -
      (A.sum fun a => (X : ℤ[X]) ^ a) * (B.sum fun b => (X : ℤ[X]) ^ b)) :
    ((∀ k : ℕ, 0 ≤ E.coeff k) ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, (c + d) % n = (a + b) % n → a + b ≤ c + d) ∧
    ((∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, (c + d) % n = (a + b) % n → a + b ≤ c + d) →
      (∀ k : ℕ, E.coeff k = 0 ∨ E.coeff k = 1) ∧
      (∀ k : ℕ, E.coeff k = 1 ↔
        ∃ c ∈ C, ∃ d ∈ D, ∃ a ∈ A, ∃ b ∈ B,
          (c + d) % n = k % n ∧ (a + b) % n = k % n ∧ a + b ≤ k ∧ k < c + d)) := by
  classical
  have hAB' := hAB.comm
  have hCD' := hCD.comm
  choose! rAB hrAB using fun r (hr : r < n) => hAB'.existsUnique_add_mod hn r hr
  choose! rCD hrCD using fun r (hr : r < n) => hCD'.existsUnique_add_mod hn r hr
  let uVal : ℕ → ℕ := fun r => (rAB r).1 + (rAB r).2
  let wVal : ℕ → ℕ := fun r => (rCD r).1 + (rCD r).2
  have hu_spec : ∀ r < n, (rAB r).1 ∈ A ∧ (rAB r).2 ∈ B ∧ uVal r % n = r := fun r hr => by
    have h := (hrAB r hr).1
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hw_spec : ∀ r < n, (rCD r).1 ∈ C ∧ (rCD r).2 ∈ D ∧ wVal r % n = r := fun r hr => by
    have h := (hrCD r hr).1
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hAB_sum : (A.sum fun a => (X : ℤ[X]) ^ a) * (B.sum fun b => (X : ℤ[X]) ^ b) =
      ∑ r ∈ Finset.range n, (X : ℤ[X]) ^ (uVal r) :=
    sum_lifted_complement_eq_sum_reps hn hAB (fun _ _ r => uVal r) fun r hr =>
      ⟨(rAB r).1, (hu_spec r hr).1, (rAB r).2, (hu_spec r hr).2.1, (hu_spec r hr).2.2, rfl⟩
  have hCD_sum : (C.sum fun c => (X : ℤ[X]) ^ c) * (D.sum fun d => (X : ℤ[X]) ^ d) =
      ∑ r ∈ Finset.range n, (X : ℤ[X]) ^ (wVal r) :=
    sum_lifted_complement_eq_sum_reps hn hCD (fun _ _ r => wVal r) fun r hr =>
      ⟨(rCD r).1, (hw_spec r hr).1, (rCD r).2, (hw_spec r hr).2.1, (hw_spec r hr).2.2, rfl⟩
  let Qr : ℕ → ℤ[X] := fun r =>
    if uVal r ≤ wVal r then
      ∑ t ∈ Finset.range ((wVal r - uVal r) / n), (X : ℤ[X]) ^ (uVal r + t * n)
    else
      - ∑ t ∈ Finset.range ((uVal r - wVal r) / n), (X : ℤ[X]) ^ (wVal r + t * n)
  have hQr_mul : ∀ r ∈ Finset.range n,
      (X ^ n - 1 : ℤ[X]) * Qr r = (X : ℤ[X]) ^ (wVal r) - (X : ℤ[X]) ^ (uVal r) := by
    intro r hr
    rw [Finset.mem_range] at hr
    dsimp [Qr]
    split_ifs with hle
    · exact prog_sum_eq_sub n (uVal r) (wVal r) hle
        ((hu_spec r hr).2.2.trans (hw_spec r hr).2.2.symm)
    · have hlt : wVal r ≤ uVal r := by omega
      rw [mul_neg, prog_sum_eq_sub n (wVal r) (uVal r) hlt
        ((hw_spec r hr).2.2.trans (hu_spec r hr).2.2.symm)]
      ring
  have hE_eq : E = ∑ r ∈ Finset.range n, Qr r := by
    have hXn_ne : (X ^ n - 1 : ℤ[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : ℤ[X] => f.coeff n) h0
      simp only [coeff_sub, coeff_X_pow, coeff_one, coeff_zero] at hc
      have hne : n ≠ 0 := by omega
      simp [hne] at hc
    apply mul_left_cancel₀ hXn_ne
    rw [heq, hAB_sum, hCD_sum, Finset.mul_sum, Finset.sum_congr rfl hQr_mul,
      Finset.sum_sub_distrib]
  have hQr_coeff : ∀ r ∈ Finset.range n, ∀ k : ℕ,
      (Qr r).coeff k =
        if k % n = r then
          if uVal r ≤ wVal r then
            if uVal r ≤ k ∧ k < wVal r then (1 : ℤ) else 0
          else
            if wVal r ≤ k ∧ k < uVal r then (-1 : ℤ) else 0
        else 0 := by
    intro r hr k
    rw [Finset.mem_range] at hr
    by_cases hle : uVal r ≤ wVal r <;> by_cases hmod : k % n = r
    · simp only [Qr, ite_eq_left hle, ite_eq_left hmod, finsetSum_coeff]
      simp_rw [coeff_X_pow]
      by_cases hrange : uVal r ≤ k ∧ k < wVal r
      · rw [ite_eq_left hrange]
        have hu_mod := (hu_spec r hr).2.2
        have hk1 := Nat.div_add_mod k n
        have hu1 := Nat.div_add_mod (uVal r) n
        have hdvd1 : n ∣ k - uVal r := ⟨k / n - uVal r / n, by rw [Nat.mul_sub_left_distrib]; omega⟩
        have hw_mod := (hw_spec r hr).2.2
        have hw1 := Nat.div_add_mod (wVal r) n
        have hdvd2 : n ∣ wVal r - uVal r := ⟨wVal r / n - uVal r / n, by rw [Nat.mul_sub_left_distrib]; omega⟩
        have hd1 : k - uVal r = (k - uVal r) / n * n := by
          rw [mul_comm, Nat.mul_div_cancel' hdvd1]
        have ht_lt : (k - uVal r) / n < (wVal r - uVal r) / n := by
          have h1 := Nat.mul_div_cancel' hdvd1
          have h2 := Nat.mul_div_cancel' hdvd2
          have hsub_lt : k - uVal r < wVal r - uVal r := by omega
          have hmul_lt : n * ((k - uVal r) / n) < n * ((wVal r - uVal r) / n) := by
            rw [h1, h2]; exact hsub_lt
          exact Nat.lt_of_mul_lt_mul_left hmul_lt
        rw [Finset.sum_eq_single ((k - uVal r) / n)]
        · rw [ite_eq_left (by omega)]
        · intro t _ hne
          rw [ite_eq_right]
          intro heqk
          have hdiv := congrArg (· / n) (show t * n = k - uVal r by omega)
          rw [Nat.mul_div_cancel t (by omega)] at hdiv
          exact hne hdiv
        · intro hnot; exact absurd (Finset.mem_range.mpr ht_lt) hnot
      · rw [ite_eq_right hrange]
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [Finset.mem_range] at ht
        rw [ite_eq_right]
        intro heqk
        have h1 := (hw_spec r hr).2.2
        have h2 := (hu_spec r hr).2.2
        have hw1 := Nat.div_add_mod (wVal r) n
        have hu1 := Nat.div_add_mod (uVal r) n
        have hdvd : n ∣ wVal r - uVal r := ⟨wVal r / n - uVal r / n, by rw [Nat.mul_sub_left_distrib]; omega⟩
        have hmul_div : (wVal r - uVal r) / n * n = wVal r - uVal r := by
          rw [mul_comm, Nat.mul_div_cancel' hdvd]
        have hlt_t : (t + 1) * n ≤ (wVal r - uVal r) / n * n := Nat.mul_le_mul_right n ht
        have hadd : (t + 1) * n = t * n + n := by ring
        have hsub_le : t * n + n ≤ wVal r - uVal r := by rw [← hmul_div, ← hadd]; exact hlt_t
        omega
    · simp only [Qr, ite_eq_left hle, ite_eq_right hmod, finsetSum_coeff]
      simp_rw [coeff_X_pow]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      intro heqk
      have hmod_eq := congrArg (· % n) heqk
      rw [Nat.add_mul_mod_self_right, (hu_spec r hr).2.2] at hmod_eq
      exact hmod hmod_eq
    · simp only [Qr, ite_eq_right hle, ite_eq_left hmod, coeff_neg, finsetSum_coeff]
      simp_rw [coeff_X_pow]
      by_cases hrange : wVal r ≤ k ∧ k < uVal r
      · rw [ite_eq_left hrange]
        have hw_mod := (hw_spec r hr).2.2
        have hu_mod := (hu_spec r hr).2.2
        have hk1 := Nat.div_add_mod k n
        have hw1 := Nat.div_add_mod (wVal r) n
        have hu1 := Nat.div_add_mod (uVal r) n
        have hdvd1 : n ∣ k - wVal r := ⟨k / n - wVal r / n, by rw [Nat.mul_sub_left_distrib]; omega⟩
        have hdvd2 : n ∣ uVal r - wVal r := ⟨uVal r / n - wVal r / n, by rw [Nat.mul_sub_left_distrib]; omega⟩
        have hd1 : k - wVal r = (k - wVal r) / n * n := by
          rw [mul_comm, Nat.mul_div_cancel' hdvd1]
        have ht_lt : (k - wVal r) / n < (uVal r - wVal r) / n := by
          have h1 := Nat.mul_div_cancel' hdvd1
          have h2 := Nat.mul_div_cancel' hdvd2
          have hsub_lt : k - wVal r < uVal r - wVal r := by omega
          have hmul_lt : n * ((k - wVal r) / n) < n * ((uVal r - wVal r) / n) := by
            rw [h1, h2]; exact hsub_lt
          exact Nat.lt_of_mul_lt_mul_left hmul_lt
        have hsum1 : (∑ t ∈ Finset.range ((uVal r - wVal r) / n),
            if k = wVal r + t * n then (1 : ℤ) else 0) = 1 := by
          rw [Finset.sum_eq_single ((k - wVal r) / n)]
          · rw [ite_eq_left (by omega)]
          · intro t _ hne
            rw [ite_eq_right]
            intro heqk
            have hdiv := congrArg (· / n) (show t * n = k - wVal r by omega)
            rw [Nat.mul_div_cancel t (by omega)] at hdiv
            exact hne hdiv
          · intro hnot; exact absurd (Finset.mem_range.mpr ht_lt) hnot
        rw [hsum1]
      · rw [ite_eq_right hrange]
        have hsum0 : (∑ t ∈ Finset.range ((uVal r - wVal r) / n),
            if k = wVal r + t * n then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          rw [Finset.mem_range] at ht
          rw [ite_eq_right]
          intro heqk
          have h1 := (hw_spec r hr).2.2
          have h2 := (hu_spec r hr).2.2
          have hw1 := Nat.div_add_mod (wVal r) n
          have hu1 := Nat.div_add_mod (uVal r) n
          have hdvd : n ∣ uVal r - wVal r := ⟨uVal r / n - wVal r / n, by rw [Nat.mul_sub_left_distrib]; omega⟩
          have hmul_div : (uVal r - wVal r) / n * n = uVal r - wVal r := by
            rw [mul_comm, Nat.mul_div_cancel' hdvd]
          have hlt_t : (t + 1) * n ≤ (uVal r - wVal r) / n * n := Nat.mul_le_mul_right n ht
          have hadd : (t + 1) * n = t * n + n := by ring
          have hsub_le : t * n + n ≤ uVal r - wVal r := by rw [← hmul_div, ← hadd]; exact hlt_t
          omega
        rw [hsum0, neg_zero]
    · simp only [Qr, ite_eq_right hle, ite_eq_right hmod, coeff_neg, finsetSum_coeff]
      simp_rw [coeff_X_pow]
      have hsum0 : (∑ t ∈ Finset.range ((uVal r - wVal r) / n),
          if k = wVal r + t * n then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [ite_eq_right]
        intro heqk
        have hmod_eq := congrArg (· % n) heqk
        rw [Nat.add_mul_mod_self_right, (hw_spec r hr).2.2] at hmod_eq
        exact hmod hmod_eq
      rw [hsum0, neg_zero]
  have hE_coeff : ∀ k : ℕ, E.coeff k =
      if uVal (k % n) ≤ wVal (k % n) then
        if uVal (k % n) ≤ k ∧ k < wVal (k % n) then 1 else 0
      else
        if wVal (k % n) ≤ k ∧ k < uVal (k % n) then -1 else 0 := by
    intro k
    rw [hE_eq, finsetSum_coeff]
    have hkn : k % n ∈ Finset.range n := Finset.mem_range.mpr (Nat.mod_lt k (by omega))
    rw [Finset.sum_eq_single (k % n)]
    · rw [hQr_coeff (k % n) hkn k, ite_eq_left rfl]
    · intro r hr hne
      rw [hQr_coeff r hr k, ite_eq_right (Ne.symm hne)]
    · intro hnot; exact absurd hkn hnot
  have hcond_iff : (∀ r < n, uVal r ≤ wVal r) ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, (c + d) % n = (a + b) % n → a + b ≤ c + d := by
    constructor
    · intro hle a ha b hb c hc d hd hmod
      set r := (a + b) % n
      have hr : r < n := Nat.mod_lt _ (by omega)
      have hAB_eq : (a, b) = rAB r :=
        (hrAB r hr).2 (a, b) ⟨ha, hb, rfl⟩
      have hCD_eq : (c, d) = rCD r :=
        (hrCD r hr).2 (c, d) ⟨hc, hd, hmod⟩
      have hu : a + b = uVal r := by
        have h1 := congrArg Prod.fst hAB_eq
        have h2 := congrArg Prod.snd hAB_eq
        dsimp [uVal]; rw [← h1, ← h2]
      have hw : c + d = wVal r := by
        have h1 := congrArg Prod.fst hCD_eq
        have h2 := congrArg Prod.snd hCD_eq
        dsimp [wVal]; rw [← h1, ← h2]
      rw [hu, hw]
      exact hle r hr
    · intro h a_r hr
      exact h (rAB a_r).1 (hu_spec a_r hr).1 (rAB a_r).2 (hu_spec a_r hr).2.1
        (rCD a_r).1 (hw_spec a_r hr).1 (rCD a_r).2 (hw_spec a_r hr).2.1
        ((hw_spec a_r hr).2.2.trans (hu_spec a_r hr).2.2.symm)
  constructor
  · constructor
    · intro hnn
      rw [← hcond_iff]
      intro r hr
      by_contra hlt
      have hE_neg := hE_coeff (wVal r)
      have hmod : wVal r % n = r := (hw_spec r hr).2.2
      rw [hmod, ite_eq_right hlt, ite_eq_left (by omega)] at hE_neg
      have := hnn (wVal r)
      omega
    · intro hle k
      have hle' := hcond_iff.mpr hle (k % n) (Nat.mod_lt k (by omega))
      rw [hE_coeff k, ite_eq_left hle']
      split_ifs <;> norm_num
  · intro hle
    have hle' := hcond_iff.mpr hle
    constructor
    · intro k
      rw [hE_coeff k, ite_eq_left (hle' (k % n) (Nat.mod_lt k (by omega)))]
      split_ifs <;> simp
    · intro k
      have hk_lt : k % n < n := Nat.mod_lt k (by omega)
      rw [hE_coeff k, ite_eq_left (hle' (k % n) hk_lt)]
      constructor
      · intro h1
        have hrange : uVal (k % n) ≤ k ∧ k < wVal (k % n) := by
          by_contra hn
          rw [ite_eq_right hn] at h1
          omega
        exact ⟨(rCD (k % n)).1, (hw_spec (k % n) hk_lt).1,
          (rCD (k % n)).2, (hw_spec (k % n) hk_lt).2.1,
          (rAB (k % n)).1, (hu_spec (k % n) hk_lt).1,
          (rAB (k % n)).2, (hu_spec (k % n) hk_lt).2.1,
          (hw_spec (k % n) hk_lt).2.2, (hu_spec (k % n) hk_lt).2.2, hrange.1, hrange.2⟩
      · rintro ⟨c, hc, d, hd, a, ha, b, hb, hcd_m, hab_m, hk1, hk2⟩
        have hCD_eq : (c, d) = rCD (k % n) := (hrCD (k % n) hk_lt).2 (c, d) ⟨hc, hd, hcd_m⟩
        have hAB_eq : (a, b) = rAB (k % n) := (hrAB (k % n) hk_lt).2 (a, b) ⟨ha, hb, hab_m⟩
        have hw : wVal (k % n) = c + d := by
          have h1 := congrArg Prod.fst hCD_eq
          have h2 := congrArg Prod.snd hCD_eq
          dsimp [wVal]; rw [← h1, ← h2]
        have hu : uVal (k % n) = a + b := by
          have h1 := congrArg Prod.fst hAB_eq
          have h2 := congrArg Prod.snd hAB_eq
          dsimp [uVal]; rw [← h1, ← h2]
        rw [ite_eq_left ⟨hu ▸ hk1, hw ▸ hk2⟩]

theorem progression_rule_from_range {n : ℕ} (hn : 1 ≤ n)
    {C D : Finset ℕ} (hCD : IsLiftedComplement n C D)
    {E : ℤ[X]}
    (heq : (X ^ n - 1 : ℤ[X]) * E =
      (C.sum fun c => (X : ℤ[X]) ^ c) * (D.sum fun d => (X : ℤ[X]) ^ d) -
      ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t)) :
    (∀ k : ℕ, E.coeff k = 0 ∨ E.coeff k = 1) ∧
    (∀ k : ℕ, E.coeff k = 1 ↔ ∃ c ∈ C, ∃ d ∈ D, (c + d) % n = k % n ∧ k < c + d) := by
  have heq' : (X ^ n - 1 : ℤ[X]) * E =
      (C.sum fun c => (X : ℤ[X]) ^ c) * (D.sum fun d => (X : ℤ[X]) ^ d) -
      (({0} : Finset ℕ).sum fun a => (X : ℤ[X]) ^ a) *
        ((Finset.range n).sum fun b => (X : ℤ[X]) ^ b) := by
    simpa using heq
  have hspec := (progression_rule_spec hn (IsLiftedComplement.trivial_range n) hCD heq').2
  have hle : ∀ a ∈ ({0} : Finset ℕ), ∀ b ∈ Finset.range n, ∀ c ∈ C, ∀ d ∈ D,
      (c + d) % n = (a + b) % n → a + b ≤ c + d := by
    intro a ha b hb c _ d _ hmod
    rw [Finset.mem_singleton] at ha
    rw [Finset.mem_range] at hb
    subst ha
    rw [zero_add, Nat.mod_eq_of_lt hb] at hmod
    rw [zero_add, ← hmod]
    exact Nat.mod_le (c + d) n
  obtain ⟨h01, h1iff⟩ := hspec hle
  refine ⟨h01, fun k => ?_⟩
  rw [h1iff k]
  constructor
  · rintro ⟨c, hc, d, hd, _, _, _, _, hcd, _, _, hk2⟩
    exact ⟨c, hc, d, hd, hcd, hk2⟩
  · rintro ⟨c, hc, d, hd, hcd, hk2⟩
    refine ⟨c, hc, d, hd, 0, Finset.mem_singleton_self 0, k % n,
      Finset.mem_range.mpr (Nat.mod_lt k (by omega)), hcd, ?_, by simpa using Nat.mod_le k n, hk2⟩
    rw [zero_add, Nat.mod_mod]

end LiftedComplementAndProgression

section RightAnchoredOrientation

variable {A : Type*} [Fintype A] [DecidableEq A] {a : A} {C : Set (List A)}

/-- Every mixed word `a^m γ a^j ∈ cf.Q` has its right tail `j ∈ cf.Q₀`. -/
def CubicFactorization.isRightAnchored (cf : CubicFactorization A a C) : Prop :=
  ∀ (γ : A) (m j : ℕ), γ ≠ a → List.replicate m a ++ [γ] ++ List.replicate j a ∈ cf.Q → j ∈ cf.Q₀

/-- Every mixed word `a^i β a^k ∈ cf.P` has its left lead `i ∈ cf.P₀`. -/
def CubicFactorization.isLeftAnchored (cf : CubicFactorization A a C) : Prop :=
  ∀ (β : A) (i k : ℕ), β ≠ a → List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P → i ∈ cf.P₀

theorem CubicFactorization.isLeftAnchored_or_isRightAnchored (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1) :
    cf.isLeftAnchored ∨ cf.isRightAnchored := by
  classical
  by_contra hboth
  rw [not_or] at hboth
  rcases hboth with ⟨hnL, hnR⟩
  unfold CubicFactorization.isLeftAnchored at hnL
  unfold CubicFactorization.isRightAnchored at hnR
  push Not at hnL hnR
  rcases hnL with ⟨β, i, k, hβ, hiP, hi0⟩
  rcases hnR with ⟨γ, m, j, hγ, hjQ, hj0⟩
  have hgap := cf.eq_gap_balanced hd he hβ hγ i j
  rw [ite_eq_right hi0, ite_eq_right hj0, zero_add, zero_add] at hgap
  have hev : Polynomial.eval (1 : ℤ) (cf.gapRowPoly β γ i j) = 0 := by
    rw [hgap]
    simp
  have hsum : (∑ r ∈ Finset.range (FPS.deg (FPS.char C : FPS A ℤ) + 1),
      if List.replicate i a ++ [β] ++ List.replicate r a ++ [γ] ++ List.replicate j a ∈ C
      then (1 : ℤ) else 0) = 0 := by
    simpa [CubicFactorization.gapRowPoly, Polynomial.eval_finsetSum,
      apply_ite (Polynomial.eval (1 : ℤ))] using hev
  have hzero_terms : ∀ r ∈ Finset.range (FPS.deg (FPS.char C : FPS A ℤ) + 1),
      (if List.replicate i a ++ [β] ++ List.replicate r a ++ [γ] ++ List.replicate j a ∈ C
        then (1 : ℤ) else 0) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ => by split_ifs <;> norm_num)] at hsum
    exact hsum
  have hgap_zero : cf.gapRowPoly β γ i j = 0 := by
    dsimp only [CubicFactorization.gapRowPoly]
    rw [Finset.sum_eq_zero]
    intro r hr
    have htr := hzero_terms r hr
    split_ifs at htr ⊢ <;> simp at htr ⊢
  rw [hgap_zero] at hgap
  have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  have hLM_zero : cf.leftRowPoly β i * cf.rightColPoly γ j = 0 := by
    have hgap' : (Polynomial.X - 1) * (cf.leftRowPoly β i * cf.rightColPoly γ j) = 0 := by
      linear_combination -hgap
    exact (mul_eq_zero.mp hgap').resolve_left hX1_ne
  have hL_nn : ∀ r : ℕ, 0 ≤ (cf.leftRowPoly β i).coeff r := fun r => by
    rw [cf.leftRowPoly_coeff]; split_ifs <;> norm_num
  have hM_nn : ∀ r : ℕ, 0 ≤ (cf.rightColPoly γ j).coeff r := fun r => by
    rw [cf.rightColPoly_coeff]; split_ifs <;> norm_num
  have hcoeff_pos : 1 ≤ (cf.leftRowPoly β i * cf.rightColPoly γ j).coeff (k + m) := by
    rw [poly_coeff_mul_range_bc]
    have hk_mem : k ∈ Finset.range (k + m + 1) := Finset.mem_range.mpr (by omega)
    have hs := Finset.single_le_sum
      (f := fun r => (cf.leftRowPoly β i).coeff r * (cf.rightColPoly γ j).coeff (k + m - r))
      (fun r _ => mul_nonneg (hL_nn r) (hM_nn _)) hk_mem
    have hL1 : (cf.leftRowPoly β i).coeff k = 1 := by rw [cf.leftRowPoly_coeff, ite_eq_left hiP]
    have hM1 : (cf.rightColPoly γ j).coeff m = 1 := by
      rw [cf.rightColPoly_coeff, ite_eq_left hjQ]
    have hsub : k + m - k = m := by omega
    rw [hL1, hsub, hM1, mul_one] at hs
    exact hs
  rw [hLM_zero, Polynomial.coeff_zero] at hcoeff_pos
  omega

theorem CubicFactorization.reverse_isRightAnchored_of_isLeftAnchored
    (cf : CubicFactorization A a C) (hL : cf.isLeftAnchored) :
    cf.reverse.isRightAnchored := by
  intro γ m j hγ hj
  change List.replicate m a ++ [γ] ++ List.replicate j a ∈ cf.P.image List.reverse at hj
  rw [Finset.mem_image] at hj
  obtain ⟨w, hwP, hrev⟩ := hj
  have hw_eq : w = List.replicate j a ++ [γ] ++ List.replicate m a := by
    have := congrArg List.reverse hrev
    simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using this
  rw [hw_eq] at hwP
  exact hL γ j m hγ hwP

theorem CubicFactorization.exists_rightAnchored (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1) :
    cf.isRightAnchored ∨ cf.reverse.isRightAnchored := by
  rcases cf.isLeftAnchored_or_isRightAnchored hd he with hL | hR
  · exact Or.inr (cf.reverse_isRightAnchored_of_isLeftAnchored hL)
  · exact Or.inl hR

end RightAnchoredOrientation

section BalancedChartDefinition

/-- Canonical lifted-complement quotient support `{k | ∃ y ∈ Y, ∃ p ∈ P₀, (y + p) % n = k % n ∧ k < y + p}`. -/
def quotientSupport (n : ℕ) (P₀ Y : Finset ℕ) : Finset ℕ :=
  (Y ×ˢ P₀).biUnion fun q =>
    (Finset.range ((q.1 + q.2) / n)).image fun t => (q.1 + q.2) % n + t * n

theorem mem_quotientSupport_iff {n : ℕ} (hn : 1 ≤ n) {P₀ Y : Finset ℕ}
    (_hY : IsLiftedComplement n P₀ Y) (k : ℕ) :
    k ∈ quotientSupport n P₀ Y ↔
      ∃ y ∈ Y, ∃ p ∈ P₀, (y + p) % n = k % n ∧ k < y + p := by
  rw [quotientSupport, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨y, p⟩, hmem, hk⟩
    rw [Finset.mem_product] at hmem
    rw [Finset.mem_image] at hk
    obtain ⟨t, ht, rfl⟩ := hk
    rw [Finset.mem_range] at ht
    have hmod : ((y + p) % n + t * n) % n = (y + p) % n := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    refine ⟨y, hmem.1, p, hmem.2, hmod.symm, ?_⟩
    have hdiv := Nat.div_add_mod (y + p) n
    nlinarith
  · rintro ⟨y, hy, p, hp, hmod, hlt⟩
    refine ⟨(y, p), Finset.mem_product.mpr ⟨hy, hp⟩, Finset.mem_image.mpr ⟨k / n, ?_, ?_⟩⟩
    · rw [Finset.mem_range]
      have h1 := Nat.div_add_mod k n
      have h2 := Nat.div_add_mod (y + p) n
      have hrem : k % n = (y + p) % n := hmod.symm
      nlinarith
    · rw [hmod, add_comm (k % n) ((k / n) * n), mul_comm (k / n) n]
      exact Nat.div_add_mod k n

theorem quotientSupport_poly_eq {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀) (hY : IsLiftedComplement n P₀ Y) :
    (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Y.sum fun y => (X : ℤ[X]) ^ y) -
        ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) =
      (X ^ n - 1) * ((quotientSupport n P₀ Y).sum fun k => (X : ℤ[X]) ^ k) := by
  obtain ⟨P₁, hpoly⟩ := (liftedComplement_iff_rowPoly hn hPQ).mp hY
  have hmem := liftedComplement_rowPoly_unique hn hPQ hpoly
  have hP1_eq_qs : P₁ = quotientSupport n P₀ Y := by
    ext k
    rw [hmem k, mem_quotientSupport_iff hn hY k]
  rw [← hP1_eq_qs]
  have hmul : (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Y.sum fun y => (X : ℤ[X]) ^ y) =
      ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) +
        (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) := by
    have h1 := congrArg ((P₀.sum fun p => (X : ℤ[X]) ^ p) * ·) hpoly
    have hP0Q0 : (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Q₀.sum fun q => (X : ℤ[X]) ^ q) =
        (Finset.range n).sum fun t => (X : ℤ[X]) ^ t := hPQ
    have hNp : ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) * (X - 1) = X ^ n - 1 :=
      geom_sum_mul (X : ℤ[X]) n
    calc (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Y.sum fun y => (X : ℤ[X]) ^ y)
        = (P₀.sum fun p => (X : ℤ[X]) ^ p) *
            ((1 + (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
              (Q₀.sum fun q => (X : ℤ[X]) ^ q)) := h1.symm
      _ = (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Q₀.sum fun q => (X : ℤ[X]) ^ q) +
            (P₁.sum fun k => (X : ℤ[X]) ^ k) *
              (((P₀.sum fun p => (X : ℤ[X]) ^ p) * (Q₀.sum fun q => (X : ℤ[X]) ^ q)) * (X - 1)) := by
            ring
      _ = ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) +
            (P₁.sum fun k => (X : ℤ[X]) ^ k) * (X ^ n - 1) := by
            rw [hP0Q0, hNp]
  linear_combination hmul

theorem quotientSupport_rowPoly {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀) (hY : IsLiftedComplement n P₀ Y) :
    (1 + ((quotientSupport n P₀ Y).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
        (Q₀.sum fun q => (X : ℤ[X]) ^ q) =
      (Y.sum fun y => (X : ℤ[X]) ^ y) := by
  have hP0_ne : (P₀.sum fun p => (X : ℤ[X]) ^ p) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℤ[X] => f.coeff 0) h0
    rw [coeff_finset_sum_X_pow_bc, ite_eq_left (hPQ.zero_mem_left hn)] at hc
    simp at hc
  apply mul_left_cancel₀ hP0_ne
  have hP0Q0 : (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Q₀.sum fun q => (X : ℤ[X]) ^ q) =
      (Finset.range n).sum fun t => (X : ℤ[X]) ^ t := hPQ
  have hNp : ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) * (X - 1) = X ^ n - 1 :=
    geom_sum_mul (X : ℤ[X]) n
  have hq := quotientSupport_poly_eq hn hPQ hY
  calc (P₀.sum fun p => (X : ℤ[X]) ^ p) *
          ((1 + ((quotientSupport n P₀ Y).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
            (Q₀.sum fun q => (X : ℤ[X]) ^ q))
      = (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Q₀.sum fun q => (X : ℤ[X]) ^ q) +
          (((P₀.sum fun p => (X : ℤ[X]) ^ p) * (Q₀.sum fun q => (X : ℤ[X]) ^ q)) * (X - 1)) *
            ((quotientSupport n P₀ Y).sum fun k => (X : ℤ[X]) ^ k) := by ring
    _ = ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) +
          (X ^ n - 1) * ((quotientSupport n P₀ Y).sum fun k => (X : ℤ[X]) ^ k) := by
          rw [hP0Q0, hNp]
    _ = (P₀.sum fun p => (X : ℤ[X]) ^ p) * (Y.sum fun y => (X : ℤ[X]) ^ y) := by
          linear_combination -hq

theorem quotientSupport_lt_order_iff {n : ℕ} (hn : 1 ≤ n) {P₀ Q₀ Y : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀) (hY : IsLiftedComplement n P₀ Y) {k : ℕ} (hk : k < n) :
    k ∈ quotientSupport n P₀ Y ↔ ¬ ∃ p ∈ P₀, ∃ y ∈ Y, p + y = k := by
  have hq := quotientSupport_poly_eq hn hPQ hY
  have hc := congrArg (fun f : ℤ[X] => f.coeff k) hq
  have hrange_k : ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t).coeff k = 1 := by
    rw [coeff_finset_sum_X_pow_bc, ite_eq_left (Finset.mem_range.mpr hk)]
  rw [coeff_sub, coeff_mul_X_pow_sum_bc, hrange_k] at hc
  have hrhs : ((X ^ n - 1 : ℤ[X]) *
      ((quotientSupport n P₀ Y).sum fun m => (X : ℤ[X]) ^ m)).coeff k =
      if k ∈ quotientSupport n P₀ Y then -1 else 0 := by
    rw [sub_mul, one_mul, coeff_sub, coeff_finset_sum_X_pow_bc]
    have hXn : ((X : ℤ[X]) ^ n *
        ((quotientSupport n P₀ Y).sum fun m => (X : ℤ[X]) ^ m)).coeff k = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬ n ≤ k by omega]
    rw [hXn, zero_sub]
    split_ifs <;> rfl
  rw [hrhs] at hc
  constructor
  · intro hk_mem ⟨p, hp, y, hy, hpy⟩
    rw [ite_eq_left hk_mem] at hc
    have hpos : 0 < ((P₀ ×ˢ Y).filter fun q : ℕ × ℕ => q.1 + q.2 = k).card :=
      Finset.card_pos.mpr ⟨(p, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hy⟩, hpy⟩⟩
    omega
  · intro hnot
    by_contra hk_nmem
    rw [ite_eq_right hk_nmem] at hc
    have hcard1 : ((P₀ ×ˢ Y).filter fun q : ℕ × ℕ => q.1 + q.2 = k).card = 1 := by omega
    rw [Finset.card_eq_one] at hcard1
    obtain ⟨⟨p, y⟩, hpy⟩ := hcard1
    have hmem : (p, y) ∈ (P₀ ×ˢ Y).filter fun q : ℕ × ℕ => q.1 + q.2 = k := by
      rw [hpy]; exact Finset.mem_singleton_self _
    rw [Finset.mem_filter, Finset.mem_product] at hmem
    exact hnot ⟨p, hmem.1.1, y, hmem.1.2, hmem.2⟩

/-- Right-anchored balanced chart (`sec:balanced`, `lem:chart`, `eq:chart`, `eq:oneout`, `eq:order`).
Stores the interval factorization `(P₀, Q₀)` of `[order]`, the right lifted complements `T_{β, j}`
of `Q₀` (for `β ≠ a`, `j ∈ Q₀`), the left lifted complements `V_{β, i}` of `P₀` (for `β ≠ a`,
canonical `V_{β, i} = Q₀` for `i ≥ V_cutoff`), the fixed-entry constraint (`eq:oneout`), and the
representative order constraint (`eq:order`). -/
structure BalancedChart (A : Type*) [DecidableEq A] (a : A) where
  order : ℕ
  horder_pos : 1 ≤ order
  P₀ : Finset ℕ
  Q₀ : Finset ℕ
  interval_fact : IsIntervalFact order P₀ Q₀
  T : A → ℕ → Finset ℕ
  V : A → ℕ → Finset ℕ
  T_comp : ∀ {β : A}, β ≠ a → ∀ {j : ℕ}, j ∈ Q₀ → IsLiftedComplement order Q₀ (T β j)
  V_comp : ∀ {β : A}, β ≠ a → ∀ i : ℕ, IsLiftedComplement order P₀ (V β i)
  V_cutoff : ℕ
  V_canonical : ∀ {β : A}, β ≠ a → ∀ i : ℕ, V_cutoff ≤ i → V β i = Q₀
  oneout_fixed : ∀ {β : A}, β ≠ a → ∀ (i : ℕ) {j : ℕ}, j ∈ Q₀ → i ∉ T β j → j ∈ V β i
  order_cond : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i : ℕ}, i ∉ P₀ → ∀ {j : ℕ}, j ∈ Q₀ →
    ∀ t ∈ T γ j, ∀ v ∈ V β i, ∀ t' ∈ T γ j, ∀ b₀ ∈ Q₀,
      (t + v) % order = (t' + b₀) % order → t' + b₀ ≤ t + v

namespace BalancedChart

variable {A : Type*} [DecidableEq A] {a : A} (bc : BalancedChart A a)

/-- Left factor row `P₁_row i β = {k | a^i β a^k ∈ P}` (`L_{β, i}` in `.tex`). -/
def P₁_row (i : ℕ) (β : A) : Finset ℕ :=
  quotientSupport bc.order bc.P₀ (bc.V β i)

/-- Right factor column `Q₁_col γ j = {m | a^m γ a^j ∈ Q}` (`M_{γ, j}` in `.tex`), vanishing
outside `Q₀`. -/
def Q₁_col (γ : A) (j : ℕ) : Finset ℕ :=
  if j ∈ bc.Q₀ then quotientSupport bc.order bc.Q₀ (bc.T γ j) else ∅

/-- Active right tails `J_{β, i} = {j ∈ Q₀ | i ∈ T_{β, j}}`. -/
def J_active (β : A) (i : ℕ) : Finset ℕ :=
  bc.Q₀.filter fun j => i ∈ bc.T β j

/-- One-marker row `F_{β, i} = V_{β, i} \ (Q₀ \ J_{β, i})` (`eq:oneout`). -/
def C₁_row (i : ℕ) (β : A) : Finset ℕ :=
  bc.V β i \ (bc.Q₀ \ bc.J_active β i)

/-- One-marker cell predicate `a^i β a^j ∈ C`. -/
@[reducible] def C₁_cell (i : ℕ) (β : A) (j : ℕ) : Prop :=
  j ∈ bc.C₁_row i β

/-- Two-marker cell predicate `a^i β a^k γ a^j ∈ C` (`eq:gap` + `lem:chart`). -/
def C₂_cell (i : ℕ) (β : A) (k : ℕ) (γ : A) (j : ℕ) : Prop :=
  j ∈ bc.Q₀ ∧
    ∃ t ∈ bc.T γ j, ∃ v ∈ bc.V β i,
      (t + v) % bc.order = k % bc.order ∧ k < t + v ∧
      (i ∉ bc.P₀ →
        ∃ t' ∈ bc.T γ j, ∃ b₀ ∈ bc.Q₀,
          (t' + b₀) % bc.order = k % bc.order ∧ t' + b₀ ≤ k)

/-- Three-marker cell predicate `a^i β a^k γ a^m δ a^j ∈ C`. -/
def C₃_cell (i : ℕ) (β : A) (k : ℕ) (_γ : A) (m : ℕ) (δ : A) (j : ℕ) : Prop :=
  k ∈ bc.P₁_row i β ∧ m ∈ bc.Q₁_col δ j

/-- Word membership predicate defined by a `BalancedChart`. -/
def memWord (w : List A) : Prop :=
  match nonACount a w with
  | 0 => w = List.replicate bc.order a
  | 1 => ∃ (i : ℕ) (β : A) (j : ℕ),
      β ≠ a ∧ w = List.replicate i a ++ [β] ++ List.replicate j a ∧ bc.C₁_cell i β j
  | 2 => ∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (j : ℕ),
      β ≠ a ∧ γ ≠ a ∧
      w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a ∧
      bc.C₂_cell i β k γ j
  | 3 => ∃ (i : ℕ) (β : A) (k : ℕ) (γ : A) (m : ℕ) (δ : A) (j : ℕ),
      β ≠ a ∧ γ ≠ a ∧ δ ≠ a ∧
      w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a ∧
      bc.C₃_cell i β k γ m δ j
  | _ + 4 => False

theorem C₁_cell_iff {i : ℕ} {β : A} {j : ℕ} :
    bc.C₁_cell i β j ↔ j ∈ bc.V β i ∧ (j ∈ bc.Q₀ → i ∈ bc.T β j) := by
  simp only [C₁_cell, C₁_row, J_active, Finset.mem_sdiff, Finset.mem_filter, not_and]
  tauto

theorem mem_P₁_row_iff {i : ℕ} {β : A} (hβ : β ≠ a) (k : ℕ) :
    k ∈ bc.P₁_row i β ↔
      ∃ v ∈ bc.V β i, ∃ i' ∈ bc.P₀, (v + i') % bc.order = k % bc.order ∧ k < v + i' :=
  mem_quotientSupport_iff bc.horder_pos (bc.V_comp hβ i) k

theorem mem_Q₁_col_iff {γ : A} (hγ : γ ≠ a) {j : ℕ} (m : ℕ) :
    m ∈ bc.Q₁_col γ j ↔
      j ∈ bc.Q₀ ∧ ∃ t ∈ bc.T γ j, ∃ j' ∈ bc.Q₀, (t + j') % bc.order = m % bc.order ∧ m < t + j' := by
  by_cases hj : j ∈ bc.Q₀
  · simp only [Q₁_col, hj, true_and]
    exact mem_quotientSupport_iff bc.horder_pos (bc.T_comp hγ hj) m
  · simp [Q₁_col, hj]

theorem Q₁_col_eq_empty_of_not_mem {γ : A} {j : ℕ} (hj : j ∉ bc.Q₀) :
    bc.Q₁_col γ j = ∅ := by
  simp [Q₁_col, hj]

theorem P₁_row_eq_empty_of_cutoff {β : A} (hβ : β ≠ a) {i : ℕ} (hi : bc.V_cutoff ≤ i) :
    bc.P₁_row i β = ∅ := by
  ext k
  simp only [Finset.notMem_empty, iff_false]
  rw [bc.mem_P₁_row_iff hβ k, bc.V_canonical hβ i hi]
  rintro ⟨v, hv, i', hi', hmod, hlt⟩
  have hsum_lt : v + i' < bc.order := by
    rw [add_comm]
    exact bc.interval_fact.sum_lt hi' hv
  have hk_lt : k < bc.order := lt_trans hlt hsum_lt
  rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hk_lt] at hmod
  omega

/-- Equation `(eq:chart)` for left rows: `I(z) V_{β, i}(z) - [n]_z = (z^n - 1) L_{β, i}(z)`. -/
theorem eq_chart_left {i : ℕ} {β : A} (hβ : β ≠ a) :
    (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) -
        ((Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t) =
      (X ^ bc.order - 1) * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) :=
  quotientSupport_poly_eq bc.horder_pos bc.interval_fact (bc.V_comp hβ i)

/-- Equation `(eq:chart)` for right columns: `J(z) T_{γ, j}(z) - [n]_z = (z^n - 1) M_{γ, j}(z)`. -/
theorem eq_chart_right {γ : A} (hγ : γ ≠ a) {j : ℕ} (hj : j ∈ bc.Q₀) :
    (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) * (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) -
        ((Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t) =
      (X ^ bc.order - 1) * ((bc.Q₁_col γ j).sum fun m => (X : ℤ[X]) ^ m) := by
  simpa [Q₁_col, hj] using
    quotientSupport_poly_eq bc.horder_pos bc.interval_fact.comm (bc.T_comp hγ hj)

theorem P₁_row_lt_order_iff {i : ℕ} {β : A} (hβ : β ≠ a) {k : ℕ} (hk : k < bc.order) :
    k ∈ bc.P₁_row i β ↔ ¬ ∃ i' ∈ bc.P₀, ∃ v ∈ bc.V β i, i' + v = k :=
  quotientSupport_lt_order_iff bc.horder_pos bc.interval_fact (bc.V_comp hβ i) hk

theorem Q₁_col_lt_order_iff {γ : A} (hγ : γ ≠ a) {j : ℕ} (hj : j ∈ bc.Q₀)
    {m : ℕ} (hm : m < bc.order) :
    m ∈ bc.Q₁_col γ j ↔ ¬ ∃ j' ∈ bc.Q₀, ∃ t ∈ bc.T γ j, j' + t = m := by
  simpa [Q₁_col, hj] using
    quotientSupport_lt_order_iff bc.horder_pos bc.interval_fact.comm (bc.T_comp hγ hj) hm

/-- Equation `(eq:oneout)` in polynomial form:
`F_{β, i}(z) = V_{β, i}(z) - (J \ J_{β, i})(z)`. -/
theorem eq_oneout {i : ℕ} {β : A} (hβ : β ≠ a) :
    ((bc.C₁_row i β).sum fun j => (X : ℤ[X]) ^ j) =
      (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) -
      ((bc.Q₀ \ bc.J_active β i).sum fun j => (X : ℤ[X]) ^ j) := by
  have hsub : bc.Q₀ \ bc.J_active β i ⊆ bc.V β i := by
    intro j hj
    rw [Finset.mem_sdiff, J_active, Finset.mem_filter, not_and] at hj
    exact bc.oneout_fixed hβ i hj.1 (hj.2 hj.1)
  have hsum := Finset.sum_sdiff hsub (f := fun j => (X : ℤ[X]) ^ j)
  change ((bc.V β i \ (bc.Q₀ \ bc.J_active β i)).sum fun j => (X : ℤ[X]) ^ j) +
      ((bc.Q₀ \ bc.J_active β i).sum fun j => (X : ℤ[X]) ^ j) =
    (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) at hsum
  exact eq_sub_iff_add_eq.mpr hsum

/-- One-marker expansion in terms of `T_{γ, j}`, `Q₀`, and `P₁_row`:
`(1 + L_{β, i}(z) (z - 1)) J(z) = V_{β, i}(z)` and
`C₁_row(z) = (J_{β, i})(z) + (z - 1) J(z) L_{β, i}(z) = V_{β, i}(z) - (J \ J_{β, i})(z)`. -/
theorem oneout_rowPoly_decomp {i : ℕ} {β : A} (hβ : β ≠ a) :
    (bc.C₁_row i β |>.sum fun j => (X : ℤ[X]) ^ j) =
      (bc.J_active β i |>.sum fun j => (X : ℤ[X]) ^ j) +
        (X - 1) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) *
          ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) := by
  have hV : (1 + ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) * (X - 1)) *
        (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
      (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) :=
    quotientSupport_rowPoly bc.horder_pos bc.interval_fact (bc.V_comp hβ i)
  have hJ_sub : bc.J_active β i ⊆ bc.Q₀ := Finset.filter_subset _ _
  have hJ_split : (bc.J_active β i |>.sum fun j => (X : ℤ[X]) ^ j) +
      ((bc.Q₀ \ bc.J_active β i).sum fun j => (X : ℤ[X]) ^ j) =
      (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) := by
    rw [add_comm]
    exact Finset.sum_sdiff hJ_sub
  have h1 := bc.eq_oneout (i := i) hβ
  linear_combination h1 - hV - hJ_split

theorem eq_oneout_coeff {i : ℕ} {β : A} (hβ : β ≠ a) (j : ℕ) :
    (if bc.C₁_cell i β j then (1 : ℤ) else 0) =
      (if j ∈ bc.Q₀ then (if i ∈ bc.T β j then 1 else 0) else 0) +
      ((X - 1 : ℤ[X]) * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
        (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j := by
  have hc := congrArg (fun f : ℤ[X] => f.coeff j) (bc.oneout_rowPoly_decomp (i := i) hβ)
  have hL : ((bc.C₁_row i β).sum fun r => (X : ℤ[X]) ^ r).coeff j =
      if bc.C₁_cell i β j then (1 : ℤ) else 0 := by
    rw [coeff_finset_sum_X_pow_bc]
  have hJ : ((bc.J_active β i).sum fun r => (X : ℤ[X]) ^ r).coeff j =
      if j ∈ bc.Q₀ then (if i ∈ bc.T β j then (1 : ℤ) else 0) else 0 := by
    simp only [coeff_finset_sum_X_pow_bc, J_active, Finset.mem_filter]
    by_cases hj : j ∈ bc.Q₀ <;> by_cases hi : i ∈ bc.T β j <;> simp [hj, hi]
  have hmul : (X - 1 : ℤ[X]) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) *
        ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) =
      (X - 1 : ℤ[X]) * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
        (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) := by ring
  rw [hL, coeff_add, hJ, hmul] at hc
  exact hc

/-- Two-marker row equation `(eq:gap)` + `lem:chart` + `(eq:order)`:
the polynomial `E = I[i] M_{γ, j} + J[j] L_{β, i} + (z - 1) L_{β, i} M_{γ, j}` vanishes
for `j ∉ Q₀`, satisfies `(z^n - 1) E = T_{γ, j} V_{β, i} - [n]` (`i ∈ P₀`) and
`(z^n - 1) E = T_{γ, j} V_{β, i} - T_{γ, j} Q₀` (`i ∉ P₀`), and has `{0, 1}` coefficients
matching `bc.C₂_cell i β k γ j`. -/
theorem eq_gap_poly {i j : ℕ} {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a) :
    let L : ℤ[X] := (bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k
    let M : ℤ[X] := (bc.Q₁_col γ j).sum fun m => (X : ℤ[X]) ^ m
    let E : ℤ[X] := (if i ∈ bc.P₀ then M else 0) + (if j ∈ bc.Q₀ then L else 0) +
      (X - 1) * L * M
    (j ∉ bc.Q₀ → E = 0) ∧
    (j ∈ bc.Q₀ → i ∈ bc.P₀ → (X ^ bc.order - 1) * E =
      (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) * (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) -
        ((Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t)) ∧
    (j ∈ bc.Q₀ → i ∉ bc.P₀ → (X ^ bc.order - 1) * E =
      (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) * (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) -
        (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)) ∧
    (∀ k : ℕ, E.coeff k = 0 ∨ E.coeff k = 1) ∧
    (∀ k : ℕ, E.coeff k = 1 ↔ bc.C₂_cell i β k γ j) := by
  intro L M E
  have hnotJ : j ∉ bc.Q₀ → E = 0 := by
    intro hj
    have hM0 : M = 0 := by simp [M, bc.Q₁_col_eq_empty_of_not_mem hj]
    simp [E, hj, hM0]
  have hI_in : j ∈ bc.Q₀ → i ∈ bc.P₀ → (X ^ bc.order - 1) * E =
      (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) * (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) -
        ((Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t) := by
    intro hj hi
    have hE_eq : E = M + L + (X - 1) * L * M := by simp [E, hj, hi]
    have hT_eq : (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) =
        (1 + M * (X - 1)) * (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) := by
      simpa [M, Q₁_col, hj] using
        (quotientSupport_rowPoly bc.horder_pos bc.interval_fact.comm (bc.T_comp hγ hj)).symm
    have hV_eq : (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) =
        (1 + L * (X - 1)) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) := by
      simpa [L, P₁_row] using
        (quotientSupport_rowPoly bc.horder_pos bc.interval_fact (bc.V_comp hβ i)).symm
    have hIJ : (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
        (Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t := bc.interval_fact
    have hNp : ((Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t) * (X - 1) =
        X ^ bc.order - 1 := geom_sum_mul (X : ℤ[X]) bc.order
    rw [hE_eq, hT_eq, hV_eq]
    calc (X ^ bc.order - 1) * (M + L + (X - 1) * L * M)
        = (((Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t) * (X - 1)) *
            (M + L + (X - 1) * L * M) := by rw [hNp]
      _ = ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)) *
            ((1 + M * (X - 1)) * (1 + L * (X - 1)) - 1) := by rw [← hIJ]; ring
      _ = (1 + M * (X - 1)) * (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) *
            ((1 + L * (X - 1)) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)) -
            ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)) := by
            ring
      _ = _ := by rw [hIJ]
  have hI_out : j ∈ bc.Q₀ → i ∉ bc.P₀ → (X ^ bc.order - 1) * E =
      (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) * (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) -
        (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) := by
    intro hj hi
    have hE_eq : E = L + (X - 1) * L * M := by simp [E, hj, hi]
    have hT_eq : (bc.T γ j |>.sum fun t => (X : ℤ[X]) ^ t) =
        (1 + M * (X - 1)) * (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) := by
      simpa [M, Q₁_col, hj] using
        (quotientSupport_rowPoly bc.horder_pos bc.interval_fact.comm (bc.T_comp hγ hj)).symm
    have hV_eq : (bc.V β i |>.sum fun v => (X : ℤ[X]) ^ v) =
        (1 + L * (X - 1)) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) := by
      simpa [L, P₁_row] using
        (quotientSupport_rowPoly bc.horder_pos bc.interval_fact (bc.V_comp hβ i)).symm
    have hIJ : (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
        (Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t := bc.interval_fact
    have hNp : ((Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t) * (X - 1) =
        X ^ bc.order - 1 := geom_sum_mul (X : ℤ[X]) bc.order
    rw [hE_eq, hT_eq, hV_eq]
    calc (X ^ bc.order - 1) * (L + (X - 1) * L * M)
        = (((Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t) * (X - 1)) *
            (L + (X - 1) * L * M) := by rw [hNp]
      _ = ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)) *
            ((1 + M * (X - 1)) * (L * (X - 1))) := by rw [← hIJ]; ring
      _ = (1 + M * (X - 1)) * (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) *
            ((1 + L * (X - 1)) * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)) -
          (1 + M * (X - 1)) * (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) *
            (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) := by ring
  refine ⟨hnotJ, hI_in, hI_out, ?_, ?_⟩
  · intro k
    by_cases hj : j ∈ bc.Q₀
    · have hTV : IsLiftedComplement bc.order (bc.T γ j) (bc.V β i) :=
        IsLiftedComplement.pair_comp bc.horder_pos bc.interval_fact
          (bc.T_comp hγ hj) (bc.V_comp hβ i)
      by_cases hi : i ∈ bc.P₀
      · exact (progression_rule_from_range bc.horder_pos hTV (hI_in hj hi)).1 k
      · have hTJ : IsLiftedComplement bc.order (bc.T γ j) bc.Q₀ := (bc.T_comp hγ hj).comm
        have hspec := (progression_rule_spec bc.horder_pos hTJ hTV (hI_out hj hi)).2
        refine (hspec ?_).1 k
        intro t' ht' b₀ hb₀ t ht v hv heq_mod
        exact bc.order_cond hβ hγ hi hj t ht v hv t' ht' b₀ hb₀ heq_mod
    · rw [hnotJ hj, Polynomial.coeff_zero]
      exact Or.inl rfl
  · intro k
    by_cases hj : j ∈ bc.Q₀
    · have hTV : IsLiftedComplement bc.order (bc.T γ j) (bc.V β i) :=
        IsLiftedComplement.pair_comp bc.horder_pos bc.interval_fact
          (bc.T_comp hγ hj) (bc.V_comp hβ i)
      by_cases hi : i ∈ bc.P₀
      · rw [(progression_rule_from_range bc.horder_pos hTV (hI_in hj hi)).2 k]
        simp [C₂_cell, hj, hi]
      · have hTJ : IsLiftedComplement bc.order (bc.T γ j) bc.Q₀ := (bc.T_comp hγ hj).comm
        have hspec := (progression_rule_spec bc.horder_pos hTJ hTV (hI_out hj hi)).2
        have hle : ∀ t' ∈ bc.T γ j, ∀ b₀ ∈ bc.Q₀, ∀ t ∈ bc.T γ j, ∀ v ∈ bc.V β i,
            (t + v) % bc.order = (t' + b₀) % bc.order → t' + b₀ ≤ t + v :=
          fun t' ht' b₀ hb₀ t ht v hv heq_mod =>
            bc.order_cond hβ hγ hi hj t ht v hv t' ht' b₀ hb₀ heq_mod
        rw [(hspec hle).2 k]
        simp only [C₂_cell, hj, hi, not_false_eq_true, forall_true_left, true_and]
        constructor
        · rintro ⟨t, ht, v, hv, t', ht', b₀, hb₀, h1, h2, h3, h4⟩
          exact ⟨t, ht, v, hv, h1, h4, t', ht', b₀, hb₀, h2, h3⟩
        · rintro ⟨t, ht, v, hv, h1, h4, t', ht', b₀, hb₀, h2, h3⟩
          exact ⟨t, ht, v, hv, t', ht', b₀, hb₀, h1, h2, h3, h4⟩
    · rw [hnotJ hj, Polynomial.coeff_zero]
      simp [C₂_cell, hj]

end BalancedChart

end BalancedChartDefinition

section BalancedChartConverse

variable {A : Type*} [Fintype A] [DecidableEq A] {a : A} (bc : BalancedChart A a)

/-- Explicit left factor finset `P` built from `bc`. -/
noncomputable def BalancedChart.toPFinset : Finset (List A) :=
  (bc.P₀.image fun i => List.replicate i a) ∪
    ((Finset.univ.erase a ×ˢ Finset.range bc.V_cutoff).biUnion fun p =>
      (bc.P₁_row p.2 p.1).image fun k => List.replicate p.2 a ++ [p.1] ++ List.replicate k a)

/-- Explicit right factor finset `Q` built from `bc`. -/
noncomputable def BalancedChart.toQFinset : Finset (List A) :=
  (bc.Q₀.image fun j => List.replicate j a) ∪
    ((Finset.univ.erase a ×ˢ bc.Q₀).biUnion fun p =>
      (bc.Q₁_col p.1 p.2).image fun m => List.replicate m a ++ [p.1] ++ List.replicate p.2 a)

private theorem BalancedChart.mem_toPFinset_iff (u : List A) :
    u ∈ bc.toPFinset ↔
      (∃ i ∈ bc.P₀, u = List.replicate i a) ∨
      (∃ (i : ℕ) (β : A) (k : ℕ), β ≠ a ∧ k ∈ bc.P₁_row i β ∧
        u = List.replicate i a ++ [β] ++ List.replicate k a) := by
  classical
  simp only [BalancedChart.toPFinset, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_range, Prod.exists]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨β, i, ⟨hβ, _⟩, k, hk, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, β, k, hβ, hk, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, β, k, hβ, hk, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · have hi_lt : i < bc.V_cutoff := by
        by_contra hge
        have hle : bc.V_cutoff ≤ i := by omega
        rw [bc.P₁_row_eq_empty_of_cutoff hβ hle] at hk
        simp at hk
      exact Or.inr ⟨β, i, ⟨hβ, hi_lt⟩, k, hk, rfl⟩

private theorem BalancedChart.mem_toQFinset_iff (v : List A) :
    v ∈ bc.toQFinset ↔
      (∃ j ∈ bc.Q₀, v = List.replicate j a) ∨
      (∃ (m : ℕ) (γ : A) (j : ℕ), γ ≠ a ∧ m ∈ bc.Q₁_col γ j ∧
        v = List.replicate m a ++ [γ] ++ List.replicate j a) := by
  classical
  simp only [BalancedChart.toQFinset, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨γ, j, ⟨hγ, _⟩, m, hm, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨m, γ, j, hγ, hm, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨m, γ, j, hγ, hm, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · have hj : j ∈ bc.Q₀ := by
        by_contra hnot
        rw [bc.Q₁_col_eq_empty_of_not_mem hnot] at hm
        simp at hm
      exact Or.inr ⟨γ, j, ⟨hγ, hj⟩, m, hm, rfl⟩

private theorem BalancedChart.toPFinset_replicate_iff (i : ℕ) :
    List.replicate i a ∈ bc.toPFinset ↔ i ∈ bc.P₀ := by
  rw [bc.mem_toPFinset_iff]
  constructor
  · rintro (⟨i', hi', heq⟩ | ⟨i', β, k, hβ, _, heq⟩)
    · have hlen := congrArg List.length heq
      simp at hlen
      rwa [hlen]
    · exfalso
      have hmem : β ∈ List.replicate i a := by
        rw [heq]; simp
      exact hβ (List.mem_replicate.mp hmem).2
  · intro hi
    exact Or.inl ⟨i, hi, rfl⟩

private theorem BalancedChart.toQFinset_replicate_iff (j : ℕ) :
    List.replicate j a ∈ bc.toQFinset ↔ j ∈ bc.Q₀ := by
  rw [bc.mem_toQFinset_iff]
  constructor
  · rintro (⟨j', hj', heq⟩ | ⟨m, γ, j', hγ, _, heq⟩)
    · have hlen := congrArg List.length heq
      simp at hlen
      rwa [hlen]
    · exfalso
      have hmem : γ ∈ List.replicate j a := by
        rw [heq]; simp
      exact hγ (List.mem_replicate.mp hmem).2
  · intro hj
    exact Or.inl ⟨j, hj, rfl⟩

private theorem BalancedChart.toPFinset_mixed_iff {i : ℕ} {β : A} (hβ : β ≠ a) (k : ℕ) :
    List.replicate i a ++ [β] ++ List.replicate k a ∈ bc.toPFinset ↔ k ∈ bc.P₁_row i β := by
  rw [bc.mem_toPFinset_iff]
  constructor
  · rintro (⟨i', _, heq⟩ | ⟨i', β', k', hβ', hk', heq⟩)
    · exfalso
      have hmem : β ∈ List.replicate i' a := by
        rw [← heq]; simp
      exact hβ (List.mem_replicate.mp hmem).2
    · obtain ⟨hi, hβ_eq, htail⟩ := replicate_append_marker_inj hβ hβ' heq
      have hk_len := congrArg List.length htail
      simp only [List.length_replicate] at hk_len
      subst hi hβ_eq hk_len
      exact hk'
  · intro hk
    exact Or.inr ⟨i, β, k, hβ, hk, rfl⟩

private theorem BalancedChart.toQFinset_mixed_iff {γ : A} (hγ : γ ≠ a) (m j : ℕ) :
    List.replicate m a ++ [γ] ++ List.replicate j a ∈ bc.toQFinset ↔ m ∈ bc.Q₁_col γ j := by
  rw [bc.mem_toQFinset_iff]
  constructor
  · rintro (⟨j', _, heq⟩ | ⟨m', γ', j', hγ', hm', heq⟩)
    · exfalso
      have hmem : γ ∈ List.replicate j' a := by
        rw [← heq]; simp
      exact hγ (List.mem_replicate.mp hmem).2
    · obtain ⟨hm_len, hγ_eq, htail⟩ := replicate_append_marker_inj hγ hγ' heq
      have hj_len := congrArg List.length htail
      simp only [List.length_replicate] at hj_len
      subst hm_len hγ_eq hj_len
      exact hm'
  · intro hm
    exact Or.inr ⟨m, γ, j, hγ, hm, rfl⟩

/-- Converse of `lem:chart`: every `BalancedChart` yields a finite maximal code `C` of cap at most 3
and pure order `bc.order`, with `C = {w | bc.memWord w}` and an explicit `CubicFactorization`. -/
theorem BalancedChart.toCubicCompletion :
    let C : Set (List A) := {w | bc.memWord w}
    C.Finite ∧ IsMaximalCode C ∧ (∀ w ∈ C, nonACount a w ≤ 3) ∧
      List.replicate bc.order a ∈ C ∧
      ∃ cf : CubicFactorization A a C,
        cf.order = bc.order ∧ cf.P₀ = bc.P₀ ∧ cf.Q₀ = bc.Q₀ ∧
        cf.P = bc.toPFinset ∧ cf.Q = bc.toQFinset := by
  classical
  let P := bc.toPFinset
  let Q := bc.toQFinset
  let P_fps : FPS A ℤ := FPS.char (P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (Q : Set (List A))
  let F : FPS A ℤ := 1 + P_fps * (FPS.alpha A - 1) * Q_fps
  have hP0 : [] ∈ P := (bc.toPFinset_replicate_iff 0).mpr (bc.interval_fact.zero_mem_left bc.horder_pos)
  have hQ0 : [] ∈ Q := (bc.toQFinset_replicate_iff 0).mpr (bc.interval_fact.zero_mem_right bc.horder_pos)
  have hPp : P_fps.IsPoly := FPS.isPoly_char_of_finite P.finite_toSet
  have hQp : Q_fps.IsPoly := FPS.isPoly_char_of_finite Q.finite_toSet
  have hPdeg : nonADeg a P_fps ≤ 1 := by
    refine nonADeg_le_of_forall_nonACount_gt a fun u hu => ?_
    rw [FPS.char_coeff]
    rw [ite_eq_right]
    intro huP
    rcases (bc.mem_toPFinset_iff u).mp huP with ⟨i, _, rfl⟩ | ⟨i, β, k, hβ, _, rfl⟩
    · simp at hu
    · simp [hβ] at hu
  have hQdeg : nonADeg a Q_fps ≤ 1 := by
    refine nonADeg_le_of_forall_nonACount_gt a fun v hv => ?_
    rw [FPS.char_coeff]
    rw [ite_eq_right]
    intro hvQ
    rcases (bc.mem_toQFinset_iff v).mp hvQ with ⟨j, _, rfl⟩ | ⟨m, γ, j, hγ, _, rfl⟩
    · simp at hv
    · simp [hγ] at hv
  have hC_char_step : ∀ (C' : Set (List A)) (h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1),
      (FPS.char {w | F.coeff w = 1} : FPS A ℤ) - 1 = P_fps * (FPS.alpha A - 1) * Q_fps := by
    intro _ h01
    have h := (char_maximalCode_of_factorization P Q hP0 hQ0 h01).2.2
    rw [h]
    exact add_sub_cancel_left _ _
  have hF_eval : ∀ w : List A, F.coeff w = if bc.memWord w then 1 else 0 := by
    intro w
    have hF_deg : nonADeg a (P_fps * (FPS.alpha A - 1) * Q_fps) ≤ 3 := by
      have h1 := nonADeg_mul_le a (hPp.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) hQp
      have h2 := nonADeg_mul_le a hPp (FPS.isPoly_alpha.sub FPS.isPoly_one)
      have h3 := nonADeg_alpha_sub_one_le a
      omega
    rcases lt_or_ge 3 (nonACount a w) with hgt | hle
    · have hwne : w ≠ [] := by
        intro hnil; subst hnil; simp at hgt
      have hm0 : ¬ bc.memWord w := by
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
      have hlt4 : nonACount a w < 4 := Nat.lt_succ_of_le hle
      interval_cases hcw : nonACount a w
      · -- `nonACount a w = 0`: `w = a^r`
        obtain ⟨r, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hcw
        have hm0 : bc.memWord (List.replicate r a) ↔ r = bc.order := by
          simp only [memWord, nonACount_replicate_self]
          constructor
          · intro h
            have hl := congrArg List.length h
            simp at hl
            exact hl
          · rintro rfl; rfl
        rw [if_congr hm0 rfl rfl]
        rcases eq_or_ne r 0 with rfl | hr_pos
        · simp only [List.replicate_zero, hF0]
          have hne0 : (0 : ℕ) ≠ bc.order := by have := bc.horder_pos; omega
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
              if k ∈ bc.P₀ then 1 else 0 := fun k => by
            rw [nonALayer_coeff, ite_eq_left (nonACount_replicate_self a k)]
            simp only [P_fps, P, FPS.char_coeff, Finset.mem_coe, bc.toPFinset_replicate_iff]
          have hQ0_rep : ∀ k : ℕ, (nonALayer a Q_fps 0).coeff (List.replicate k a) =
              if k ∈ bc.Q₀ then 1 else 0 := fun k => by
            rw [nonALayer_coeff, ite_eq_left (nonACount_replicate_self a k)]
            simp only [Q_fps, Q, FPS.char_coeff, Finset.mem_coe, bc.toQFinset_replicate_iff]
          have hPQ_rep : (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff
              (List.replicate r a) =
              ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
                (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff r := by
            have hPA_rep : ∀ k : ℕ, (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1)).coeff
                (List.replicate k a) =
                ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1)).coeff k := by
              intro k
              rw [mul_sub, mul_one, sub_coeff, mul_sub, mul_one, Polynomial.coeff_sub,
                coeff_finset_sum_X_pow_bc]
              cases k with
              | zero =>
                have h0 := hP0_rep 0
                rw [List.replicate_zero] at h0
                rw [List.replicate_zero, FPS.mul_single_coeff, ite_eq_right (by simp),
                  Polynomial.coeff_mul_X_zero, h0]
              | succ k' =>
                rw [List.replicate_succ', FPS.mul_single_append_coeff, Polynomial.coeff_mul_X,
                  coeff_finset_sum_X_pow_bc, ← List.replicate_succ', hP0_rep k', hP0_rep (k' + 1),
                  mul_one]
            rw [mul_coeff]
            refine Eq.trans (Fin.sum_univ_eq_sum_range (fun s =>
                (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1)).coeff ((List.replicate r a).take s) *
                  (nonALayer a Q_fps 0).coeff ((List.replicate r a).drop s))
                ((List.replicate r a).length + 1)) ?_
            rw [List.length_replicate, poly_coeff_mul_range_bc]
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [Finset.mem_range] at hs
            have hs_le : s ≤ r := by omega
            have htake : (List.replicate r a).take s = List.replicate s a := by
              rw [List.take_replicate, Nat.min_eq_left hs_le]
            have hdrop : (List.replicate r a).drop s = List.replicate (r - s) a := by
              rw [List.drop_replicate]
            rw [htake, hdrop, hPA_rep, hQ0_rep, coeff_finset_sum_X_pow_bc]
          rw [hPQ_rep]
          have hIF : (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
              (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) = X ^ bc.order - 1 := by
            have h1 : (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) *
                (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
                (Finset.range bc.order).sum fun t => (X : ℤ[X]) ^ t := bc.interval_fact
            have h2 := geom_sum_mul (X : ℤ[X]) bc.order
            linear_combination (X - 1) * h1 + h2
          rw [hIF, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
            ite_eq_right hr_pos, sub_zero]
      · -- `nonACount a w = 1`: `w = a^i β a^j`
        obtain ⟨i, β, j, hβ, rfl⟩ := (nonACount_eq_one_iff a w).mp hcw
        let w := List.replicate i a ++ [β] ++ List.replicate j a
        have hm1 : bc.memWord w ↔ bc.C₁_cell i β j := by
          simp only [memWord, w, nonACount_append, nonACount_replicate_self,
            nonACount_singleton_of_ne hβ, zero_add, add_zero]
          constructor
          · rintro ⟨i', β', j', hβ', heq, hcell⟩
            obtain ⟨hi, hβ_eq, htail⟩ := replicate_append_marker_inj hβ hβ' heq
            have hj := congrArg List.length htail
            simp at hj
            subst hi hβ_eq hj
            exact hcell
          · intro hcell
            exact ⟨i, β, j, hβ, rfl, hcell⟩
        rw [if_congr hm1 rfl rfl]
        have hwne : w ≠ [] := by simp [w]
        have hbw : nonACount a w = 1 := by simp [w, hβ]
        have hFc : F.coeff w = (nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 1).coeff w := by
          change (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = _
          rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add, nonALayer_coeff, ite_eq_left hbw]
        have hPA0 : nonALayer a (P_fps * (FPS.alpha A - 1)) 0 =
            nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) := by
          rw [nonALayer_mul, Finset.sum_range_one, Nat.sub_zero, nonALayer_alpha_sub_one_zero]
        have hPA1 : nonALayer a (P_fps * (FPS.alpha A - 1)) 1 =
            nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) +
            nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.sub_zero, Nat.sub_self, nonALayer_alpha_sub_one_zero,
            nonALayer_alpha_sub_one_one]
        have hlay1 : nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 1 =
            nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
            nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 +
            nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.sub_zero, Nat.sub_self, hPA0, hPA1, add_mul]
          abel
        rw [hFc, hlay1, add_coeff, add_coeff]
        have ht1 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
            (if i ∈ bc.P₀ then 1 else 0) * (if j ∈ bc.Q₀ then 1 else 0) := by
          rw [mul_coeff]
          have hsum : (∑ p : Fin (w.length + 1),
              (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take p) *
                (nonALayer a Q_fps 0).coeff (w.drop p)) =
              (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take (i + 1)) *
                (nonALayer a Q_fps 0).coeff (w.drop (i + 1)) := by
            refine Finset.sum_eq_single (⟨i + 1, by simp [w]⟩ : Fin (w.length + 1))
              ?_ (fun h => absurd (Finset.mem_univ _) h)
            rintro ⟨pv, hpv⟩ _ hp
            have hle_p : pv ≤ w.length := Nat.lt_succ_iff.mp hpv
            by_cases hQ : (nonALayer a Q_fps 0).coeff (w.drop pv) = 0
            · rw [hQ, mul_zero]
            · have hQ_b : nonACount a (w.drop pv) = 0 := by
                by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
              have hp_ge : i + 1 ≤ pv := by
                by_contra hlt
                have hmem : β ∈ w.drop pv := by
                  have hw' : w = List.replicate i a ++ (β :: List.replicate j a) := by simp [w]
                  rw [hw', List.drop_append_of_le_length (by simp; omega)]
                  simp
                exact hβ ((nonACount_eq_zero_iff_forall a (w.drop pv)).mp hQ_b β hmem)
              have hp_gt : i + 1 < pv := by
                rcases eq_or_lt_of_le hp_ge with h | h
                · exfalso; apply hp; ext; exact h.symm
                · exact h
              refine mul_eq_zero_of_left ?_ _
              rw [mul_coeff]
              refine Finset.sum_eq_zero fun ⟨qv, hqv⟩ _ => ?_
              by_cases hP : (nonALayer a P_fps 0).coeff ((w.take pv).take qv) = 0
              · rw [hP, zero_mul]
              · have hP_b : nonACount a ((w.take pv).take qv) = 0 := by
                  by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
                have hq_le : qv ≤ i := by
                  by_contra hgt
                  have hmem : β ∈ (w.take pv).take qv := by
                    have htake_p : w.take pv = List.replicate i a ++ [β] ++ List.replicate (pv - (i + 1)) a := by
                      have hle_pj : pv - (i + 1) ≤ j := by simp [w] at hle_p; omega
                      have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
                      dsimp [w]
                      rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
                        List.take_replicate, Nat.min_eq_left hle_pj]
                    rw [htake_p, List.append_assoc, List.take_append,
                      List.take_of_length_le (by simp; omega)]
                    have hq_sub : qv - (List.replicate i a).length = (qv - (i + 1)) + 1 := by
                      simp; omega
                    rw [hq_sub, List.singleton_append, List.take_succ_cons]
                    simp
                  exact hβ ((nonACount_eq_zero_iff_forall a _).mp hP_b β hmem)
                have hlen_ge : 2 ≤ ((w.take pv).drop qv).length := by
                  rw [List.length_drop, List.length_take_of_le hle_p]
                  omega
                have hmid0 : (FPS.alpha A - FPS.single [a] (1 : ℤ)).coeff ((w.take pv).drop qv) = 0 := by
                  rw [sub_coeff, FPS.alpha_coeff, ite_eq_right (by omega),
                    FPS.single_coeff_of_ne (fun h => by rw [h] at hlen_ge; simp at hlen_ge),
                    sub_zero]
                rw [hmid0, mul_zero]
          rw [hsum]
          have htake : w.take (i + 1) = List.replicate i a ++ [β] := by
            dsimp [w]
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          have hdrop : w.drop (i + 1) = List.replicate j a := by
            dsimp [w]
            rw [List.drop_append_of_le_length (by simp)]
            simp
          change (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take (i + 1)) *
              (nonALayer a Q_fps 0).coeff (w.drop (i + 1)) = _
          rw [htake, hdrop]
          have hPA_c : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1)).coeff
              (List.replicate i a ++ [β]) = if i ∈ bc.P₀ then 1 else 0 := by
            rw [mul_sub, sub_coeff]
            have ha_0 : (nonALayer a P_fps 0 * FPS.alpha A).coeff (List.replicate i a ++ [β]) =
                (nonALayer a P_fps 0).coeff (List.replicate i a) := by
              rw [FPS.mul_alpha_coeff, ite_eq_right (by simp)]
              simp
            have hnot_suf : ¬ [a] <:+ (List.replicate i a ++ [β]) := by
              rintro ⟨p, hp⟩
              have hlast := congrArg List.getLast? hp
              simp at hlast
              exact hβ hlast.symm
            have hmul_a : (nonALayer a P_fps 0 * FPS.single [a] 1).coeff (List.replicate i a ++ [β]) = 0 := by
              rw [FPS.mul_single_coeff, ite_eq_right hnot_suf]
            simp only [ha_0, hmul_a, sub_zero, nonALayer_coeff, ite_eq_left (nonACount_replicate_self a i),
              P_fps, P, FPS.char_coeff, Finset.mem_coe, bc.toPFinset_replicate_iff]
          have hQ_c : (nonALayer a Q_fps 0).coeff (List.replicate j a) =
              if j ∈ bc.Q₀ then 1 else 0 := by
            simp only [nonALayer_coeff, ite_eq_left (nonACount_replicate_self a j),
              Q_fps, Q, FPS.char_coeff, Finset.mem_coe, bc.toQFinset_replicate_iff]
          rw [hPA_c, hQ_c]
        have hP1Q0 : ∀ y : ℕ,
            (nonALayer a P_fps 1 * nonALayer a Q_fps 0).coeff
              (List.replicate i a ++ [β] ++ List.replicate y a) =
            (((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
              (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff y := by
          intro y
          let wy := List.replicate i a ++ [β] ++ List.replicate y a
          have hlen : wy.length = i + 1 + y := by dsimp [wy]; simp; omega
          rw [mul_coeff]
          refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
              (nonALayer a P_fps 1).coeff (wy.take p) * (nonALayer a Q_fps 0).coeff (wy.drop p))
              (wy.length + 1)) ?_
          rw [hlen, poly_coeff_mul_range_bc]
          let S : Finset ℕ := (Finset.range (y + 1)).image (fun k => i + 1 + k)
          have hsub : S ⊆ Finset.range (i + 1 + y + 1) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
            rw [Finset.mem_range] at hk ⊢; omega
          rw [← Finset.sum_subset hsub (fun p hp hnot => by
            rw [Finset.mem_range] at hp
            have hle : p ≤ i := by
              by_contra hgt; apply hnot
              exact Finset.mem_image.mpr ⟨p - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
            have htake : wy.take p = List.replicate p a := by
              dsimp [wy]
              rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
                List.take_replicate, Nat.min_eq_left hle]
            rw [nonALayer_coeff, htake, nonACount_replicate_self, ite_eq_right (by decide), zero_mul])]
          rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hky : k ≤ y := by omega
          have htake : wy.take (i + 1 + k) = List.replicate i a ++ [β] ++ List.replicate k a := by
            dsimp [wy]
            have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
            rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
              Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hky]
          have hdrop : wy.drop (i + 1 + k) = List.replicate (y - k) a := by
            dsimp [wy]
            have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
            rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
              h1, Nat.add_sub_cancel_left, List.drop_replicate]
          rw [htake, hdrop, nonALayer_coeff, ite_eq_left (by simp [hβ]),
            nonALayer_coeff, ite_eq_left (nonACount_replicate_self a (y - k)),
            coeff_finset_sum_X_pow_bc, coeff_finset_sum_X_pow_bc]
          dsimp [P_fps, Q_fps]
          rw [FPS.char_coeff, FPS.char_coeff, Finset.mem_coe, Finset.mem_coe,
            bc.toPFinset_mixed_iff hβ, bc.toQFinset_replicate_iff]
          split_ifs <;> simp
        have hP1aQ0 : (nonALayer a P_fps 1 * FPS.single [a] 1 * nonALayer a Q_fps 0).coeff w =
            (X * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
              (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j := by
          have hsum_step : (nonALayer a P_fps 1 * (FPS.single [a] 1 * nonALayer a Q_fps 0)).coeff w =
              ∑ k ∈ Finset.range j,
                P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k a) *
                  Q_fps.coeff (List.replicate (j - 1 - k) a) := by
            have hlen : w.length = i + 1 + j := by dsimp [w]; simp; omega
            rw [mul_coeff]
            refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
                (nonALayer a P_fps 1).coeff (w.take p) *
                  (FPS.single [a] 1 * nonALayer a Q_fps 0).coeff (w.drop p))
                (w.length + 1)) ?_
            rw [hlen]
            let S : Finset ℕ := (Finset.range (j + 1)).image (fun k => i + 1 + k)
            have hsub : S ⊆ Finset.range (i + 1 + j + 1) := by
              intro p hp
              rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
              rw [Finset.mem_range] at hk ⊢; omega
            rw [← Finset.sum_subset hsub (fun p hp hnot => by
              rw [Finset.mem_range] at hp
              have hle : p ≤ i := by
                by_contra hgt; apply hnot
                exact Finset.mem_image.mpr ⟨p - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
              have htake : w.take p = List.replicate p a := by
                dsimp [w]
                rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
                  List.take_replicate, Nat.min_eq_left hle]
              rw [nonALayer_coeff, htake, nonACount_replicate_self, ite_eq_right (by decide), zero_mul])]
            rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega), Finset.sum_range_succ]
            have hlast : (nonALayer a P_fps 1).coeff (w.take (i + 1 + j)) *
                (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 0).coeff (w.drop (i + 1 + j)) = 0 := by
              have hdrop : w.drop (i + 1 + j) = [] := by
                dsimp [w]; rw [List.drop_of_length_le (by simp; omega)]
              rw [hdrop, FPS.single_singleton_mul_nil, mul_zero]
            rw [hlast, add_zero]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            have hkj : k ≤ j := by omega
            have htake : w.take (i + 1 + k) = List.replicate i a ++ [β] ++ List.replicate k a := by
              dsimp [w]
              have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
              rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
                Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hkj]
            have hdrop : w.drop (i + 1 + k) = List.replicate (j - k) a := by
              dsimp [w]
              have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
              rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
                h1, Nat.add_sub_cancel_left, List.drop_replicate]
            have hsub1 : j - k = (j - 1 - k) + 1 := by omega
            rw [htake, hdrop, hsub1, List.replicate_succ, FPS.single_singleton_mul_cons, ite_eq_left rfl,
              nonALayer_coeff, ite_eq_left (by simp [hβ]), nonALayer_coeff,
              ite_eq_left (nonACount_replicate_self a (j - 1 - k)), one_mul]
          rw [mul_assoc, hsum_step]
          cases j with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            rw [mul_assoc, Polynomial.coeff_X_mul_zero]
          | succ j' =>
            rw [mul_assoc, Polynomial.coeff_X_mul, poly_coeff_mul_range_bc]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            simp only [coeff_finset_sum_X_pow_bc, P_fps, Q_fps, P, Q, FPS.char_coeff, Finset.mem_coe,
              bc.toPFinset_mixed_iff hβ, bc.toQFinset_replicate_iff,
              show j' + 1 - 1 - k = j' - k by omega]
        have ht2 : (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff w =
            ((X - 1 : ℤ[X]) * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
              (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j := by
          have hsplit : nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 =
              nonALayer a P_fps 1 * FPS.single [a] 1 * nonALayer a Q_fps 0 -
              nonALayer a P_fps 1 * nonALayer a Q_fps 0 := by
            rw [mul_sub, mul_one, sub_mul]
          have hsplit_p : (X - 1 : ℤ[X]) * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
                (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
              X * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
                (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) -
              ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
                (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) := by ring
          rw [hsplit, sub_coeff, hP1aQ0, hP1Q0 j, hsplit_p, Polynomial.coeff_sub]
        have hP0Q1 : (nonALayer a P_fps 0 * nonALayer a Q_fps 1).coeff w =
            ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) *
              ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m)).coeff i := by
          have hlen : w.length = i + 1 + j := by dsimp [w]; simp; omega
          rw [mul_coeff]
          refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
              (nonALayer a P_fps 0).coeff (w.take p) * (nonALayer a Q_fps 1).coeff (w.drop p))
            (w.length + 1)) ?_
          rw [hlen, poly_coeff_mul_range_bc]
          have hsub : Finset.range (i + 1) ⊆ Finset.range (i + 1 + j + 1) :=
            Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub (fun p hp hnot => by
            rw [Finset.mem_range] at hp hnot
            have hge : i + 1 ≤ p := by omega
            have hdrop : w.drop p = List.replicate (i + 1 + j - p) a := by
              dsimp [w]
              have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
              rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
                h1, List.drop_replicate]
              congr 1; omega
            rw [nonALayer_coeff a Q_fps 1 (w.drop p), hdrop, nonACount_replicate_self,
              ite_eq_right (by decide), mul_zero])]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_range] at hp
          have hpi : p ≤ i := by omega
          have htake : w.take p = List.replicate p a := by
            dsimp [w]
            rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
              List.take_replicate, Nat.min_eq_left hpi]
          have hdrop : w.drop p = List.replicate (i - p) a ++ [β] ++ List.replicate j a := by
            dsimp [w]
            rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
              List.drop_replicate, List.append_assoc]
          have hcnt : nonACount a (List.replicate (i - p) a ++ [β] ++ List.replicate j a) = 1 := by simp [hβ]
          simp only [htake, hdrop, nonALayer_coeff, ite_eq_left (nonACount_replicate_self a p),
            ite_eq_left hcnt, coeff_finset_sum_X_pow_bc, P_fps, Q_fps, P, Q, FPS.char_coeff,
            Finset.mem_coe, bc.toPFinset_replicate_iff, bc.toQFinset_mixed_iff hβ]
        have hP0aQ1 : (nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps 1).coeff w =
            (X * (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) *
              ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m)).coeff i := by
          have hsum_step : (nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps 1).coeff w =
              ∑ p ∈ Finset.range i,
                P_fps.coeff (List.replicate p a) *
                  Q_fps.coeff (List.replicate (i - 1 - p) a ++ [β] ++ List.replicate j a) := by
            have hlen : w.length = i + 1 + j := by dsimp [w]; simp; omega
            rw [mul_coeff]
            refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
                (nonALayer a P_fps 0 * FPS.single [a] 1).coeff (w.take p) *
                  (nonALayer a Q_fps 1).coeff (w.drop p))
                (w.length + 1)) ?_
            rw [hlen]
            have hsub : Finset.range (i + 1) ⊆ Finset.range (i + 1 + j + 1) :=
              Finset.range_mono (by omega)
            rw [← Finset.sum_subset hsub (fun p hp hnot => by
              rw [Finset.mem_range] at hp hnot
              have hge : i + 1 ≤ p := by omega
              have hdrop : w.drop p = List.replicate (i + 1 + j - p) a := by
                dsimp [w]
                have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
                rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
                  h1, List.drop_replicate]
                congr 1; omega
              rw [nonALayer_coeff a Q_fps 1 (w.drop p), hdrop, nonACount_replicate_self,
                ite_eq_right (by decide), mul_zero])]
            cases i with
            | zero =>
              rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_range_zero]
              have htake0 : w.take 0 = [] := rfl
              rw [htake0, FPS.mul_single_coeff, ite_eq_right (by simp), zero_mul]
            | succ i' =>
              rw [Finset.sum_range_succ']
              have h0 : (nonALayer a P_fps 0 * FPS.single [a] (1 : ℤ)).coeff (w.take 0) *
                  (nonALayer a Q_fps 1).coeff (w.drop 0) = 0 := by
                have htake0 : w.take 0 = [] := rfl
                rw [htake0, FPS.mul_single_coeff, ite_eq_right (by simp), zero_mul]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.mem_range] at hp
              have hpi : p + 1 ≤ i' + 1 := by omega
              have htake : w.take (p + 1) = List.replicate p a ++ [a] := by
                dsimp [w]
                rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
                  List.take_replicate, Nat.min_eq_left hpi, List.replicate_succ']
              have hdrop : w.drop (p + 1) =
                  List.replicate (i' - p) a ++ [β] ++ List.replicate j a := by
                dsimp [w]
                rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
                  List.drop_replicate, List.append_assoc]
                simp [show i' + 1 - (p + 1) = i' - p by omega]
              rw [htake, hdrop, FPS.mul_single_append_coeff, nonALayer_coeff,
                ite_eq_left (nonACount_replicate_self a p), nonALayer_coeff, ite_eq_left (by simp [hβ])]
              simp
          rw [hsum_step]
          cases i with
          | zero =>
            rw [Finset.sum_range_zero, mul_assoc, Polynomial.coeff_X_mul_zero]
          | succ i' =>
            rw [mul_assoc, Polynomial.coeff_X_mul, poly_coeff_mul_range_bc]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_range] at hp
            simp only [coeff_finset_sum_X_pow_bc, P_fps, Q_fps, P, Q, FPS.char_coeff, Finset.mem_coe,
              bc.toPFinset_replicate_iff, bc.toQFinset_mixed_iff hβ,
              show i' + 1 - 1 - p = i' - p by omega]
        have ht3 : (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1).coeff w =
            ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
              ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m)).coeff i := by
          have hsplit : nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 =
              nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps 1 -
              nonALayer a P_fps 0 * nonALayer a Q_fps 1 := by
            rw [mul_sub, mul_one, sub_mul]
          have hsplit_p : (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
                ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m) =
              X * (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) *
                ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m) -
              (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) *
                ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m) := by ring
          rw [hsplit, sub_coeff, hP0aQ1, hP0Q1, hsplit_p, Polynomial.coeff_sub]
        rw [ht1, ht2, ht3]
        -- Combine `ht1` and `ht3`: `I[i] * J[j] + (I * (X - 1) * M_{β, j})[i] = if j ∈ J then T[i] else 0`
        have ht13 : (if i ∈ bc.P₀ then (1 : ℤ) else 0) * (if j ∈ bc.Q₀ then 1 else 0) +
            ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
              ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m)).coeff i =
            if j ∈ bc.Q₀ then (if i ∈ bc.T β j then 1 else 0) else 0 := by
          by_cases hj : j ∈ bc.Q₀
          · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
            have hT_eq : ((bc.T β j).sum fun t => (X : ℤ[X]) ^ t) =
                (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) +
                (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
                  ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m) := by
              have hq := quotientSupport_rowPoly bc.horder_pos bc.interval_fact.comm (bc.T_comp hβ hj)
              have hq' : (1 + ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m) * (X - 1)) *
                  (bc.P₀.sum fun p => (X : ℤ[X]) ^ p) = (bc.T β j).sum fun t => (X : ℤ[X]) ^ t := by
                simpa [Q₁_col, hj] using hq
              linear_combination -hq'
            have hc := congrArg (fun f : ℤ[X] => f.coeff i) hT_eq
            rw [coeff_finset_sum_X_pow_bc, coeff_add, coeff_finset_sum_X_pow_bc] at hc
            simpa using hc.symm
          · rw [ite_eq_right hj, ite_eq_right hj, mul_zero, zero_add, bc.Q₁_col_eq_empty_of_not_mem hj]
            simp
        have hsum_eq : (if i ∈ bc.P₀ then (1 : ℤ) else 0) * (if j ∈ bc.Q₀ then 1 else 0) +
            ((X - 1 : ℤ[X]) * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
              (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j +
            ((bc.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) *
              ((bc.Q₁_col β j).sum fun m => (X : ℤ[X]) ^ m)).coeff i =
            ((if j ∈ bc.Q₀ then (if i ∈ bc.T β j then 1 else 0) else 0) +
            ((X - 1 : ℤ[X]) * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
              (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q)).coeff j) := by
          rw [← ht13]; ring
        rw [hsum_eq, ← bc.eq_oneout_coeff hβ j]
      · -- `nonACount a w = 2`: `w = a^i β a^k γ a^j`
        obtain ⟨i, β, k, γ, j, hβ, hγ, rfl⟩ := (nonACount_eq_two_iff a w).mp hcw
        let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
        have hm2 : bc.memWord w ↔ bc.C₂_cell i β k γ j := by
          simp only [memWord, w, nonACount_append, nonACount_replicate_self,
            nonACount_singleton_of_ne hβ, nonACount_singleton_of_ne hγ, zero_add, add_zero]
          constructor
          · rintro ⟨i', β', k', γ', j', hβ', hγ', heq, hcell⟩
            have heq' : List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++ List.replicate j a) =
                List.replicate i' a ++ [β'] ++ (List.replicate k' a ++ [γ'] ++ List.replicate j' a) := by
              simpa [List.append_assoc] using heq
            obtain ⟨hi, hβ_eq, htail⟩ := replicate_append_marker_inj hβ hβ' heq'
            obtain ⟨hk_len, hγ_eq, hj_tail⟩ := replicate_append_marker_inj hγ hγ' htail
            have hj_len := congrArg List.length hj_tail
            simp only [List.length_replicate] at hj_len
            subst hi hβ_eq hk_len hγ_eq hj_len
            exact hcell
          · intro hcell
            exact ⟨i, β, k, γ, j, hβ, hγ, rfl, hcell⟩
        rw [if_congr hm2 rfl rfl]
        have hwne : w ≠ [] := by simp [w]
        have hbw : nonACount a w = 2 := by simp [w, hβ, hγ]
        -- Use a temporary `CubicFactorization`? No, we don't have `h01` yet, so compute `nonALayer 2` directly!
        have hPA0 : nonALayer a (P_fps * (FPS.alpha A - 1)) 0 =
            nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) := by
          rw [nonALayer_mul, Finset.sum_range_one, Nat.sub_zero, nonALayer_alpha_sub_one_zero]
        have hPA1 : nonALayer a (P_fps * (FPS.alpha A - 1)) 1 =
            nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) +
            nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.sub_zero, Nat.sub_self, nonALayer_alpha_sub_one_zero,
            nonALayer_alpha_sub_one_one]
        have hP2 : nonALayer a P_fps 2 = 0 := nonALayer_eq_zero_of_gt a hPp (by omega)
        have hQ2 : nonALayer a Q_fps 2 = 0 := nonALayer_eq_zero_of_gt a hQp (by omega)
        have hPA2 : nonALayer a (P_fps * (FPS.alpha A - 1)) 2 =
            nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
            hP2, zero_mul, add_zero, nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 2),
            mul_zero, zero_add, nonALayer_alpha_sub_one_one]
        have hlay2 : nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 2 =
            nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
            nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
            nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
            hQ2, mul_zero, zero_add, hPA1, hPA2, add_mul]
          abel
        have hFc : F.coeff w = (nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 2).coeff w := by
          change (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = _
          rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add, nonALayer_coeff, ite_eq_left hbw]
        -- Notice `C` doesn't matter for `eq_gap_balanced`, wait: we can factor the 3 terms cleanly!
        let L : ℤ[X] := (bc.P₁_row i β).sum fun r => (X : ℤ[X]) ^ r
        let M : ℤ[X] := (bc.Q₁_col γ j).sum fun r => (X : ℤ[X]) ^ r
        let E : ℤ[X] := (if i ∈ bc.P₀ then M else 0) + (if j ∈ bc.Q₀ then L else 0) +
          (X - 1) * L * M
        have h_top_split : ∀ (d e : ℕ) {c : A} (hc : c ≠ a) {u v : List A},
            nonACount a u = d → nonACount a v = e →
            (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps e).coeff
              (u ++ [c] ++ v) = P_fps.coeff u * Q_fps.coeff v := by
          intro d e c hc u v hu hv
          let z := u ++ [c] ++ v
          have hbz : nonACount a z = d + e + 1 := by simp [z, hu, hv, hc]; omega
          have hsplit : (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps e).coeff z =
              (nonALayer a P_fps d * FPS.single [c] 1 * nonALayer a Q_fps e).coeff z +
              (nonALayer a P_fps d * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [c] 1) *
                nonALayer a Q_fps e).coeff z := by
            rw [← add_coeff, ← add_mul, ← mul_add, add_sub_cancel]
          have htop : (nonALayer a P_fps d * FPS.single [c] 1 * nonALayer a Q_fps e).coeff z =
              P_fps.coeff u * Q_fps.coeff v := by
            rw [mul_coeff]
            refine (Finset.sum_eq_single (⟨u.length + 1, by simp [z]⟩ : Fin (z.length + 1)) ?_
              (fun h => absurd (Finset.mem_univ _) h)).trans ?_
            · rintro ⟨pv, hpv⟩ _ hp
              rw [FPS.mul_single_coeff]
              split_ifs with hsuf
              · rcases hsuf with ⟨u', hu'⟩
                by_cases hP : (nonALayer a P_fps d).coeff u' = 0
                · rw [← hu']
                  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
                    List.take_left']
                  rw [hP, zero_mul, zero_mul]
                · by_cases hQ : (nonALayer a Q_fps e).coeff (z.drop pv) = 0
                  · rw [hQ, mul_zero]
                  · exfalso
                    have hbu' : nonACount a u' = d := by
                      by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
                    have hbv' : nonACount a (z.drop pv) = e := by
                      by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
                    have hz_eq : u' ++ [c] ++ z.drop pv = u ++ [c] ++ v := by
                      calc u' ++ [c] ++ z.drop pv = z.take pv ++ z.drop pv := by rw [hu']
                        _ = z := List.take_append_drop pv z
                    have hp1 : pv = u'.length + 1 := by
                      have h1 : (z.take pv).length = u'.length + 1 := by rw [← hu']; simp
                      have hle : pv ≤ z.length := Nat.lt_succ_iff.mp hpv
                      rw [List.length_take_of_le hle] at h1
                      exact h1
                    have hlen_u' : u'.length = u.length := by
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have hdrop_split : z.drop pv = u.drop pv ++ [c] ++ v := by
                          dsimp [z]; rw [List.append_assoc, List.drop_append_of_le_length (by omega),
                            List.append_assoc]
                        have hb_drop : nonACount a (z.drop pv) ≥ e + 1 := by
                          rw [hdrop_split]; simp [hv, hc]
                        omega
                      · have htake_u' : u' = u ++ [c] ++ (v.take (u'.length - (u.length + 1))) := by
                          have h1 := congrArg (List.take u'.length) hz_eq
                          have h2 : (u' ++ [c] ++ z.drop pv).take u'.length = u' := by
                            rw [List.append_assoc, List.take_append_of_le_length le_rfl]
                            exact List.take_of_length_le le_rfl
                          rw [h2, List.append_assoc, List.take_append,
                            List.take_of_length_le (by omega), List.singleton_append] at h1
                          have hsub : u'.length - u.length = (u'.length - (u.length + 1)) + 1 := by
                            omega
                          rw [hsub, List.take_succ_cons] at h1
                          simpa [List.append_assoc] using h1
                        have hbu'_ge : nonACount a u' ≥ d + 1 := by
                          rw [htake_u']; simp [hu, hc]
                        omega
                    apply hp
                    exact Fin.ext (by dsimp; omega)
              · rw [zero_mul]
            · have htake : z.take (u.length + 1) = u ++ [c] := by
                dsimp [z]; rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
              have hdrop : z.drop (u.length + 1) = v := by
                dsimp [z]; rw [List.drop_append_of_le_length (by simp)]; simp
              change (nonALayer a P_fps d * FPS.single [c] 1).coeff (z.take (u.length + 1)) *
                  (nonALayer a Q_fps e).coeff (z.drop (u.length + 1)) = _
              rw [htake, hdrop, FPS.mul_single_append_coeff, nonALayer_coeff, ite_eq_left hu,
                nonALayer_coeff, ite_eq_left hv, mul_one]
          have hrest0 : (nonALayer a P_fps d * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [c] 1) *
              nonALayer a Q_fps e).coeff z = 0 := by
            rw [mul_coeff]
            refine Finset.sum_eq_zero fun ⟨pv, hpv⟩ _ => ?_
            by_cases hQ : (nonALayer a Q_fps e).coeff (z.drop pv) = 0
            · rw [hQ, mul_zero]
            · have hQ_b : nonACount a (z.drop pv) = e := by
                by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
              refine mul_eq_zero_of_left ?_ _
              rw [mul_coeff]
              refine Finset.sum_eq_zero fun ⟨qv, hqv⟩ _ => ?_
              by_cases hP : (nonALayer a P_fps d).coeff ((z.take pv).take qv) = 0
              · rw [hP, zero_mul]
              · have hP_b : nonACount a ((z.take pv).take qv) = d := by
                  by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
                have hdrop_b : nonACount a ((z.take pv).drop qv) = 1 := by
                  have h1 : nonACount a (z.take pv) + nonACount a (z.drop pv) = nonACount a z := by
                    rw [← nonACount_append, List.take_append_drop]
                  have h2 : nonACount a ((z.take pv).take qv) + nonACount a ((z.take pv).drop qv) =
                      nonACount a (z.take pv) := by
                    rw [← nonACount_append, List.take_append_drop]
                  omega
                refine mul_eq_zero_of_right _ ?_
                rcases em (((z.take pv).drop qv).length = 1) with hlen1 | hlen_ne1
                · obtain ⟨c', hc'⟩ := List.length_eq_one_iff.mp hlen1
                  by_cases hcc : c' = c
                  · subst hcc; rw [hc']; simp [hc]
                  · by_cases hca : c' = a
                    · subst hca; rw [hc'] at hdrop_b; simp at hdrop_b
                    · exfalso
                      have hz_eq : (z.take pv).take qv ++ [c'] ++ z.drop pv = u ++ [c] ++ v := by
                        calc (z.take pv).take qv ++ [c'] ++ z.drop pv
                            = z.take pv ++ z.drop pv := by rw [← hc', List.take_append_drop]
                          _ = z := List.take_append_drop pv z
                      have hle_pq : qv ≤ pv := by
                        have hq' : qv ≤ (z.take pv).length := Nat.lt_succ_iff.mp hqv
                        have hp' : pv ≤ z.length := Nat.lt_succ_iff.mp hpv
                        rw [List.length_take_of_le hp'] at hq'
                        exact hq'
                      have hql : ((z.take pv).take qv).length = qv := by
                        have hp' : pv ≤ z.length := Nat.lt_succ_iff.mp hpv
                        rw [List.length_take_of_le (by rw [List.length_take_of_le hp']; exact hle_pq)]
                      have hlen_q : qv = u.length := by
                        by_contra hne
                        rcases lt_or_gt_of_ne hne with hlt | hgt
                        · have h1 : z.take qv = (z.take pv).take qv := by
                            rw [List.take_take, Nat.min_eq_left hle_pq]
                          have htake_u : (z.take pv).take qv = u.take qv := by
                            rw [← h1]; dsimp [z]; rw [List.append_assoc, List.take_append_of_le_length (by omega)]
                          have hdrop_q : u = (z.take pv).take qv ++ u.drop qv := by
                            rw [htake_u, List.take_append_drop]
                          have hc'_drop : c' ∈ u.drop qv := by
                            have hget := congrArg (fun l : List A => l[qv]?) hz_eq
                            rw [List.append_assoc, List.getElem?_append_right hql.le, hql, Nat.sub_self,
                              List.singleton_append, List.getElem?_cons_zero,
                              List.append_assoc, List.getElem?_append_left hlt] at hget
                            have huq : u[qv]? = some c' := hget.symm
                            have hhead : (u.drop qv)[0]? = some c' := by
                              rw [List.getElem?_drop, Nat.add_zero]; exact huq
                            exact List.mem_of_getElem? hhead
                          have hb_drop_u : 1 ≤ nonACount a (u.drop qv) := by
                            rcases List.mem_iff_append.mp hc'_drop with ⟨x1, x2, hxx⟩
                            rw [hxx]; simp only [nonACount_append, nonACount_cons_of_ne hca]; omega
                          have hsum_u : nonACount a ((z.take pv).take qv) + nonACount a (u.drop qv) = nonACount a u := by
                            rw [← nonACount_append, ← hdrop_q]
                          omega
                        · have h1 : z.take qv = (z.take pv).take qv := by
                            rw [List.take_take, Nat.min_eq_left hle_pq]
                          have htake_ge : (z.take pv).take qv = u ++ [c] ++ v.take (qv - (u.length + 1)) := by
                            rw [← h1]; dsimp [z]
                            rw [List.take_append, List.take_of_length_le (by simp; omega)]
                            simp
                          have hb_ge : d + 1 ≤ nonACount a ((z.take pv).take qv) := by
                            rw [htake_ge]; simp [hu, hc]
                          omega
                      have hlen_u : ((z.take pv).take qv).length = u.length := hql.trans hlen_q
                      have hget := congrArg (fun l : List A => l[u.length]?) hz_eq
                      rw [List.append_assoc ((z.take pv).take qv),
                        List.getElem?_append_right hlen_u.le, hlen_u, Nat.sub_self,
                        List.singleton_append, List.getElem?_cons_zero] at hget
                      rw [List.append_assoc u, List.getElem?_append_right le_rfl, Nat.sub_self,
                        List.singleton_append, List.getElem?_cons_zero] at hget
                      exact hcc (Option.some.inj hget)
                · rw [sub_coeff, sub_coeff, FPS.alpha_coeff, ite_eq_right hlen_ne1]
                  have hne_a : (z.take pv).drop qv ≠ [a] := fun h => hlen_ne1 (by rw [h]; simp)
                  have hne_c : (z.take pv).drop qv ≠ [c] := fun h => hlen_ne1 (by rw [h]; simp)
                  rw [FPS.single_coeff_of_ne hne_a, FPS.single_coeff_of_ne hne_c]
                  norm_num
          rw [hsplit, htop, hrest0, add_zero]
        have ht1 : (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
            if j ∈ bc.Q₀ then L.coeff k else 0 := by
          have hw' : w = (List.replicate i a ++ [β] ++ List.replicate k a) ++ [γ] ++ List.replicate j a := rfl
          rw [hw', h_top_split 1 0 hγ (by simp [hβ]) (nonACount_replicate_self a j)]
          dsimp [P_fps, Q_fps, L]
          rw [FPS.char_coeff, FPS.char_coeff, Finset.mem_coe, Finset.mem_coe,
            bc.toPFinset_mixed_iff hβ, bc.toQFinset_replicate_iff, coeff_finset_sum_X_pow_bc]
          by_cases hj : j ∈ bc.Q₀ <;> by_cases hk : k ∈ bc.P₁_row i β <;> simp [hj, hk]
        have ht2 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1).coeff w =
            if i ∈ bc.P₀ then M.coeff k else 0 := by
          have hw' : w = List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++ List.replicate j a) := by
            dsimp [w]; simp [List.append_assoc]
          rw [hw', h_top_split 0 1 hβ (nonACount_replicate_self a i) (by simp [hγ])]
          dsimp [P_fps, Q_fps, M]
          rw [FPS.char_coeff, FPS.char_coeff, Finset.mem_coe, Finset.mem_coe,
            bc.toPFinset_replicate_iff, bc.toQFinset_mixed_iff hγ, coeff_finset_sum_X_pow_bc]
          by_cases hi : i ∈ bc.P₀ <;> by_cases hk : k ∈ bc.Q₁_col γ j <;> simp [hi, hk]
        have hP1Q1 : ∀ k_idx : ℕ,
            (nonALayer a P_fps 1 * nonALayer a Q_fps 1).coeff
              (List.replicate i a ++ [β] ++ List.replicate k_idx a ++ [γ] ++ List.replicate j a) =
            (L * M).coeff k_idx := by
          intro k_idx
          let wk := List.replicate i a ++ [β] ++ List.replicate k_idx a ++ [γ] ++ List.replicate j a
          have hlen : wk.length = i + 1 + k_idx + 1 + j := by dsimp [wk]; simp; omega
          rw [mul_coeff]
          refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
              (nonALayer a P_fps 1).coeff (wk.take p) * (nonALayer a Q_fps 1).coeff (wk.drop p))
              (wk.length + 1)) ?_
          rw [hlen, poly_coeff_mul_range_bc]
          let S : Finset ℕ := (Finset.range (k_idx + 1)).image (fun k' => i + 1 + k')
          have hsub : S ⊆ Finset.range (i + 1 + k_idx + 1 + j + 1) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨k', hk', rfl⟩
            rw [Finset.mem_range] at hk' ⊢; omega
          rw [← Finset.sum_subset hsub (fun p hp hnot => by
            rw [Finset.mem_range] at hp
            by_cases hle : p ≤ i
            · have htake : wk.take p = List.replicate p a := by
                dsimp [wk]
                rw [List.append_assoc, List.append_assoc, List.append_assoc,
                  List.take_append_of_le_length (by simp; omega),
                  List.take_replicate, Nat.min_eq_left hle]
              rw [nonALayer_coeff, htake, nonACount_replicate_self, ite_eq_right (by decide), zero_mul]
            · have hgt : i + 1 + k_idx < p := by
                by_contra hle2; apply hnot
                exact Finset.mem_image.mpr ⟨p - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
              have hdrop : wk.drop p = List.replicate (i + 1 + k_idx + 1 + j - p) a := by
                dsimp [wk]
                have h1 : (List.replicate i a ++ [β] ++ List.replicate k_idx a ++ [γ]).length =
                    i + 1 + k_idx + 1 := by simp; omega
                rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
                  h1, List.drop_replicate]
                congr 1; omega
              rw [nonALayer_coeff a Q_fps 1 (wk.drop p), hdrop, nonACount_replicate_self,
                ite_eq_right (by decide), mul_zero])]
          rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
          refine Finset.sum_congr rfl fun k' hk' => ?_
          rw [Finset.mem_range] at hk'
          have hkk : k' ≤ k_idx := by omega
          have htake : wk.take (i + 1 + k') = List.replicate i a ++ [β] ++ List.replicate k' a := by
            dsimp [wk]
            have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
            have h2 : (List.replicate i a ++ [β] ++ List.replicate k_idx a).length = i + 1 + k_idx := by
              simp; omega
            rw [List.append_assoc (List.replicate i a ++ [β] ++ List.replicate k_idx a) [γ] _,
              List.take_append_of_le_length (by rw [h2]; omega),
              List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
              Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hkk]
          have hdrop : wk.drop (i + 1 + k') =
              List.replicate (k_idx - k') a ++ [γ] ++ List.replicate j a := by
            dsimp [wk]
            have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
            rw [List.append_assoc (List.replicate i a ++ [β] ++ List.replicate k_idx a) [γ] _,
              List.append_assoc (List.replicate i a ++ [β]) (List.replicate k_idx a) _,
              List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
              h1, Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp; omega),
              List.drop_replicate, List.append_assoc]
          rw [htake, hdrop, nonALayer_coeff, ite_eq_left (by simp [hβ]),
            nonALayer_coeff, ite_eq_left (by simp [hγ])]
          dsimp [P_fps, Q_fps, L, M]
          rw [FPS.char_coeff, FPS.char_coeff, Finset.mem_coe, Finset.mem_coe,
            bc.toPFinset_mixed_iff hβ, bc.toQFinset_mixed_iff hγ,
            coeff_finset_sum_X_pow_bc, coeff_finset_sum_X_pow_bc]
          split_ifs <;> simp
        have hP1aQ1 : (nonALayer a P_fps 1 * FPS.single [a] 1 * nonALayer a Q_fps 1).coeff w =
            (X * L * M).coeff k := by
          have hsum_step : (nonALayer a P_fps 1 * (FPS.single [a] 1 * nonALayer a Q_fps 1)).coeff w =
              ∑ k' ∈ Finset.range k,
                P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k' a) *
                  Q_fps.coeff (List.replicate (k - 1 - k') a ++ [γ] ++ List.replicate j a) := by
            have hlen : w.length = i + 1 + k + 1 + j := by dsimp [w]; simp; omega
            rw [mul_coeff]
            refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
                (nonALayer a P_fps 1).coeff (w.take p) *
                  (FPS.single [a] 1 * nonALayer a Q_fps 1).coeff (w.drop p))
                (w.length + 1)) ?_
            rw [hlen]
            let S : Finset ℕ := (Finset.range (k + 1)).image (fun k' => i + 1 + k')
            have hsub : S ⊆ Finset.range (i + 1 + k + 1 + j + 1) := by
              intro p hp
              rcases Finset.mem_image.mp hp with ⟨k', hk', rfl⟩
              rw [Finset.mem_range] at hk' ⊢; omega
            rw [← Finset.sum_subset hsub (fun p hp hnot => by
              rw [Finset.mem_range] at hp
              by_cases hle : p ≤ i
              · have htake : w.take p = List.replicate p a := by
                  dsimp [w]
                  rw [List.append_assoc, List.append_assoc, List.append_assoc,
                    List.take_append_of_le_length (by simp; omega),
                    List.take_replicate, Nat.min_eq_left hle]
                rw [nonALayer_coeff, htake, nonACount_replicate_self, ite_eq_right (by decide), zero_mul]
              · have hgt : i + 1 + k < p := by
                  by_contra hle2; apply hnot
                  exact Finset.mem_image.mpr ⟨p - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
                have hdrop : w.drop p = List.replicate (i + 1 + k + 1 + j - p) a := by
                  dsimp [w]
                  have h1 : (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]).length =
                      i + 1 + k + 1 := by simp; omega
                  rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
                    h1, List.drop_replicate]
                  congr 1; omega
                have hdrop_0 : (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 1).coeff (w.drop p) = 0 := by
                  rw [hdrop]
                  cases hm : i + 1 + k + 1 + j - p with
                  | zero => rw [List.replicate_zero, FPS.single_singleton_mul_nil]
                  | succ r =>
                    rw [List.replicate_succ, FPS.single_singleton_mul_cons, ite_eq_left rfl,
                      nonALayer_coeff, nonACount_replicate_self, ite_eq_right (by decide), mul_zero]
                rw [hdrop_0, mul_zero])]
            rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega), Finset.sum_range_succ]
            have hlast : (nonALayer a P_fps 1).coeff (w.take (i + 1 + k)) *
                (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 1).coeff (w.drop (i + 1 + k)) = 0 := by
              have hdrop : w.drop (i + 1 + k) = γ :: List.replicate j a := by
                have h1 : (List.replicate i a ++ [β] ++ List.replicate k a).length = i + 1 + k := by
                  simp; omega
                dsimp [w]
                rw [List.append_assoc (List.replicate i a ++ [β] ++ List.replicate k a) [γ] _,
                  List.drop_append, List.drop_of_length_le h1.le, h1, Nat.sub_self,
                  List.nil_append, List.drop_zero, List.singleton_append]
              rw [hdrop, FPS.single_singleton_mul_cons, ite_eq_right hγ.symm, mul_zero]
            rw [hlast, add_zero]
            refine Finset.sum_congr rfl fun k' hk' => ?_
            rw [Finset.mem_range] at hk'
            have hkk : k' ≤ k := by omega
            have htake : w.take (i + 1 + k') = List.replicate i a ++ [β] ++ List.replicate k' a := by
              dsimp [w]
              have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
              have h2 : (List.replicate i a ++ [β] ++ List.replicate k a).length = i + 1 + k := by
                simp; omega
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
            have hsub1 : k - k' = (k - 1 - k') + 1 := by omega
            rw [htake, hdrop, hsub1, List.replicate_succ, List.cons_append, List.cons_append,
              FPS.single_singleton_mul_cons, ite_eq_left rfl, nonALayer_coeff, ite_eq_left (by simp [hβ]),
              nonALayer_coeff, ite_eq_left (by simp [hγ]), one_mul]
          rw [mul_assoc, hsum_step]
          cases k with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            rw [mul_assoc, Polynomial.coeff_X_mul_zero]
          | succ k' =>
            rw [mul_assoc, Polynomial.coeff_X_mul, poly_coeff_mul_range_bc]
            refine Finset.sum_congr rfl fun k'' hk'' => ?_
            rw [Finset.mem_range] at hk''
            simp only [coeff_finset_sum_X_pow_bc, P_fps, Q_fps, P, Q, L, M, FPS.char_coeff,
              Finset.mem_coe, bc.toPFinset_mixed_iff hβ, bc.toQFinset_mixed_iff hγ,
              show k' + 1 - 1 - k'' = k' - k'' by omega]
        have ht3 : (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1).coeff w =
            ((X - 1 : ℤ[X]) * L * M).coeff k := by
          have hsplit : nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 =
              nonALayer a P_fps 1 * FPS.single [a] 1 * nonALayer a Q_fps 1 -
              nonALayer a P_fps 1 * nonALayer a Q_fps 1 := by
            rw [mul_sub, mul_one, sub_mul]
          have hsplit_p : (X - 1 : ℤ[X]) * L * M = X * L * M - L * M := by ring
          rw [hsplit, sub_coeff, hP1aQ1, hP1Q1 k, hsplit_p, Polynomial.coeff_sub]
        have hE_eq : F.coeff w = E.coeff k := by
          rw [hFc, hlay2, add_coeff, add_coeff, ht1, ht2, ht3]
          change _ = (((if i ∈ bc.P₀ then M else 0) + if j ∈ bc.Q₀ then L else 0) + (X - 1) * L * M).coeff k
          rw [Polynomial.coeff_add, Polynomial.coeff_add]
          have h1' : (if i ∈ bc.P₀ then M else 0).coeff k =
              if i ∈ bc.P₀ then M.coeff k else 0 := by split_ifs <;> simp
          have h2' : (if j ∈ bc.Q₀ then L else 0).coeff k =
              if j ∈ bc.Q₀ then L.coeff k else 0 := by split_ifs <;> simp
          rw [h1', h2']
          ring
        rw [hE_eq]
        obtain ⟨_, _, _, h01E, h1E⟩ := bc.eq_gap_poly hβ hγ (i := i) (j := j)
        by_cases hc2 : bc.C₂_cell i β k γ j
        · rw [ite_eq_left hc2, (h1E k).mpr hc2]
        · rw [ite_eq_right hc2]
          exact (h01E k).resolve_right (fun h1 => hc2 ((h1E k).mp h1))
      · -- `nonACount a w = 3`: `w = a^i β a^k γ a^m δ a^j`
        obtain ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl⟩ := (nonACount_eq_three_iff a w).mp hcw
        let u := List.replicate i a ++ [β] ++ List.replicate k a
        let v := List.replicate m a ++ [δ] ++ List.replicate j a
        let w := u ++ [γ] ++ v
        have hw_eq : List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate j a = w := by
          dsimp [w, u, v]; simp [List.append_assoc]
        rw [hw_eq]
        have hm3 : bc.memWord w ↔ bc.C₃_cell i β k γ m δ j := by
          have hbw : nonACount a w = 3 := by simp [w, u, v, hβ, hγ, hδ]
          simp only [memWord, hbw]
          constructor
          · rintro ⟨i', β', k', γ', m', δ', j', hβ', hγ', hδ', heq, hcell⟩
            have heq' : List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++
                  (List.replicate m a ++ [δ] ++ List.replicate j a)) =
                List.replicate i' a ++ [β'] ++ (List.replicate k' a ++ [γ'] ++
                  (List.replicate m' a ++ [δ'] ++ List.replicate j' a)) := by
              simpa [w, u, v, List.append_assoc] using heq
            obtain ⟨hi, hβ_eq, htail1⟩ := replicate_append_marker_inj hβ hβ' heq'
            obtain ⟨hk_len, hγ_eq, htail2⟩ := replicate_append_marker_inj hγ hγ' htail1
            obtain ⟨hm_len, hδ_eq, htail3⟩ := replicate_append_marker_inj hδ hδ' htail2
            have hj_len := congrArg List.length htail3
            simp only [List.length_replicate] at hj_len
            subst hi hβ_eq hk_len hγ_eq hm_len hδ_eq hj_len
            exact hcell
          · intro hcell
            refine ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, ?_, hcell⟩
            dsimp [w, u, v]; simp [List.append_assoc]
        rw [if_congr hm3 rfl rfl]
        have hwne : w ≠ [] := by simp [w, u, v]
        have hbw : nonACount a w = 3 := by simp [w, u, v, hβ, hγ, hδ]
        have hP2 : nonALayer a P_fps 2 = 0 := nonALayer_eq_zero_of_gt a hPp (by omega)
        have hP3 : nonALayer a P_fps 3 = 0 := nonALayer_eq_zero_of_gt a hPp (by omega)
        have hQ2 : nonALayer a Q_fps 2 = 0 := nonALayer_eq_zero_of_gt a hQp (by omega)
        have hQ3 : nonALayer a Q_fps 3 = 0 := nonALayer_eq_zero_of_gt a hQp (by omega)
        have hPA2 : nonALayer a (P_fps * (FPS.alpha A - 1)) 2 =
            nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
            hP2, zero_mul, add_zero, nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 2),
            mul_zero, zero_add, nonALayer_alpha_sub_one_one]
        have hPA3 : nonALayer a (P_fps * (FPS.alpha A - 1)) 3 = 0 := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_one]
          simp only [show (3 : ℕ) - 0 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
            show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self, hP2, hP3, zero_mul, add_zero,
            nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 2),
            nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 3), mul_zero]
        have hlay3 : nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 3 =
            nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 := by
          rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_one]
          simp only [show (3 : ℕ) - 0 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
            show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self, hQ2, hQ3, hPA3, mul_zero, zero_mul,
            add_zero, zero_add, hPA2]
        have hFc : F.coeff w = (nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) 3).coeff w := by
          change (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = _
          rw [add_coeff, one_coeff, ite_eq_right hwne, zero_add, nonALayer_coeff, ite_eq_left hbw]
        -- Same top split at `u ++ [γ] ++ v`:
        have htop_c3 : (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) *
            nonALayer a Q_fps 1).coeff w = P_fps.coeff u * Q_fps.coeff v := by
          have hsplit : (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) *
                nonALayer a Q_fps 1).coeff w =
              (nonALayer a P_fps 1 * FPS.single [γ] 1 * nonALayer a Q_fps 1).coeff w +
              (nonALayer a P_fps 1 * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [γ] 1) *
                nonALayer a Q_fps 1).coeff w := by
            rw [← add_coeff, ← add_mul, ← mul_add, add_sub_cancel]
          have htop : (nonALayer a P_fps 1 * FPS.single [γ] 1 * nonALayer a Q_fps 1).coeff w =
              P_fps.coeff u * Q_fps.coeff v := by
            rw [mul_coeff]
            refine (Finset.sum_eq_single (⟨u.length + 1, by simp [w]⟩ : Fin (w.length + 1)) ?_
              (fun h => absurd (Finset.mem_univ _) h)).trans ?_
            · rintro ⟨pv, hpv⟩ _ hp
              rw [FPS.mul_single_coeff]
              split_ifs with hsuf
              · rcases hsuf with ⟨u', hu'⟩
                by_cases hP : (nonALayer a P_fps 1).coeff u' = 0
                · rw [← hu']
                  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
                    List.take_left']
                  rw [hP, zero_mul, zero_mul]
                · by_cases hQ : (nonALayer a Q_fps 1).coeff (w.drop pv) = 0
                  · rw [hQ, mul_zero]
                  · exfalso
                    have hbu' : nonACount a u' = 1 := by
                      by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
                    have hbv' : nonACount a (w.drop pv) = 1 := by
                      by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
                    have hle_p : pv ≤ w.length := Nat.lt_succ_iff.mp hpv
                    have hlen_u' : u'.length = pv - 1 := by
                      have h1' : (w.take pv).length = u'.length + 1 := by rw [← hu']; simp
                      rw [List.length_take_of_le hle_p] at h1'
                      omega
                    have hpos : 1 ≤ pv := by
                      have h1' : (w.take pv).length = u'.length + 1 := by rw [← hu']; simp
                      rw [List.length_take_of_le hle_p] at h1'
                      omega
                    have hp_eq : pv = u.length + 1 := by
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have htake_le : pv ≤ u.length := by omega
                        have hsub_u : w.take pv = u.take pv := by
                          dsimp [w]; rw [List.append_assoc, List.take_append_of_le_length htake_le]
                        have hb_u : nonACount a (u.take pv) ≤ nonACount a u := by
                          have := nonACount_append a (u.take pv) (u.drop pv)
                          rw [List.take_append_drop] at this
                          omega
                        have h1 : nonACount a (w.take pv) = 2 := by
                          rw [← hu']; simp [hbu', hγ]
                        have hbu : nonACount a u = 1 := by simp [u, hβ]
                        rw [← hsub_u] at hb_u
                        omega
                      · have htake_ge : u.length + 1 ≤ u'.length := by omega
                        have hw_eq : u' ++ [γ] ++ w.drop pv = u ++ [γ] ++ v := by
                          calc u' ++ [γ] ++ w.drop pv = w.take pv ++ w.drop pv := by rw [hu']
                            _ = w := List.take_append_drop pv w
                        have htake_u'2 : u' = u ++ [γ] ++ v.take (u'.length - (u.length + 1)) := by
                          have h1 := congrArg (List.take u'.length) hw_eq
                          have h2 : (u' ++ [γ] ++ w.drop pv).take u'.length = u' := by
                            rw [List.append_assoc, List.take_append_of_le_length le_rfl]
                            exact List.take_of_length_le le_rfl
                          rw [h2, List.append_assoc, List.take_append,
                            List.take_of_length_le (by omega), List.singleton_append] at h1
                          have hsub : u'.length - u.length = (u'.length - (u.length + 1)) + 1 := by
                            omega
                          rw [hsub, List.take_succ_cons] at h1
                          simpa [List.append_assoc] using h1
                        have hb_u'_ge : 2 ≤ nonACount a u' := by
                          rw [htake_u'2]; simp [u, hβ, hγ]
                        omega
                    apply hp
                    ext; exact hp_eq
              · rw [zero_mul]
            · have htake : w.take (u.length + 1) = u ++ [γ] := by
                dsimp [w]; rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
              have hdrop : w.drop (u.length + 1) = v := by
                dsimp [w]; rw [List.drop_append_of_le_length (by simp)]; simp
              change (nonALayer a P_fps 1 * FPS.single [γ] 1).coeff (w.take (u.length + 1)) *
                  (nonALayer a Q_fps 1).coeff (w.drop (u.length + 1)) = _
              rw [htake, hdrop, FPS.mul_single_append_coeff, nonALayer_coeff, ite_eq_left (by simp [u, hβ]),
                nonALayer_coeff, ite_eq_left (by simp [v, hδ]), mul_one]
          have hrest0 : (nonALayer a P_fps 1 * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [γ] 1) *
              nonALayer a Q_fps 1).coeff w = 0 := by
            rw [mul_coeff]
            refine Finset.sum_eq_zero fun ⟨pv, hpv⟩ _ => ?_
            by_cases hQ : (nonALayer a Q_fps 1).coeff (w.drop pv) = 0
            · rw [hQ, mul_zero]
            · have hQ_b : nonACount a (w.drop pv) = 1 := by
                by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
              refine mul_eq_zero_of_left ?_ _
              rw [mul_coeff]
              refine Finset.sum_eq_zero fun ⟨qv, hqv⟩ _ => ?_
              by_cases hP : (nonALayer a P_fps 1).coeff ((w.take pv).take qv) = 0
              · rw [hP, zero_mul]
              · have hP_b : nonACount a ((w.take pv).take qv) = 1 := by
                  by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
                have hdrop_b : nonACount a ((w.take pv).drop qv) = 1 := by
                  have h1 : nonACount a (w.take pv) + nonACount a (w.drop pv) = nonACount a w := by
                    rw [← nonACount_append, List.take_append_drop]
                  have h2 : nonACount a ((w.take pv).take qv) + nonACount a ((w.take pv).drop qv) =
                      nonACount a (w.take pv) := by
                    rw [← nonACount_append, List.take_append_drop]
                  omega
                refine mul_eq_zero_of_right _ ?_
                rcases em (((w.take pv).drop qv).length = 1) with hlen1 | hlen_ne1
                · obtain ⟨c', hc'⟩ := List.length_eq_one_iff.mp hlen1
                  by_cases hcc : c' = γ
                  · subst hcc; rw [hc']; simp [hγ]
                  · by_cases hca : c' = a
                    · subst hca; rw [hc'] at hdrop_b; simp at hdrop_b
                    · exfalso
                      have hw_eq' : (w.take pv).take qv ++ [c'] ++ w.drop pv = u ++ [γ] ++ v := by
                        calc (w.take pv).take qv ++ [c'] ++ w.drop pv
                            = w.take pv ++ w.drop pv := by rw [← hc', List.take_append_drop]
                          _ = w := List.take_append_drop pv w
                      have hle_pq : qv ≤ pv := by
                        have hq' : qv ≤ (w.take pv).length := Nat.lt_succ_iff.mp hqv
                        have hp' : pv ≤ w.length := Nat.lt_succ_iff.mp hpv
                        rw [List.length_take_of_le hp'] at hq'
                        exact hq'
                      have hql : ((w.take pv).take qv).length = qv := by
                        have hp' : pv ≤ w.length := Nat.lt_succ_iff.mp hpv
                        rw [List.length_take_of_le (by rw [List.length_take_of_le hp']; exact hle_pq)]
                      have hq_eq : qv = u.length := by
                        by_contra hne
                        rcases lt_or_gt_of_ne hne with hlt | hgt
                        · have h1 : w.take qv = (w.take pv).take qv := by
                            rw [List.take_take, Nat.min_eq_left hle_pq]
                          have htake_u : (w.take pv).take qv = u.take qv := by
                            rw [← h1]; dsimp [w]; rw [List.append_assoc, List.take_append_of_le_length (by omega)]
                          have hget := congrArg (fun l : List A => l[qv]?) hw_eq'
                          rw [List.append_assoc, List.getElem?_append_right hql.le, hql, Nat.sub_self,
                            List.singleton_append, List.getElem?_cons_zero,
                            List.append_assoc, List.getElem?_append_left hlt] at hget
                          have hhead : (u.drop qv)[0]? = some c' := by
                            rw [List.getElem?_drop, Nat.add_zero]; exact hget.symm
                          have hc'_drop : c' ∈ u.drop qv := List.mem_of_getElem? hhead
                          have hb_drop_u : 1 ≤ nonACount a (u.drop qv) := by
                            rcases List.mem_iff_append.mp hc'_drop with ⟨x1, x2, hxx⟩
                            rw [hxx]; simp only [nonACount_append, nonACount_cons_of_ne hca]; omega
                          have hsum_u : nonACount a ((w.take pv).take qv) + nonACount a (u.drop qv) =
                              nonACount a u := by
                            rw [htake_u, ← nonACount_append, List.take_append_drop]
                          have hbu : nonACount a u = 1 := by simp [u, hβ]
                          omega
                        · have h1 : w.take qv = (w.take pv).take qv := by
                            rw [List.take_take, Nat.min_eq_left hle_pq]
                          have htake_ge : (w.take pv).take qv = u ++ [γ] ++ v.take (qv - (u.length + 1)) := by
                            rw [← h1]; dsimp [w]; rw [List.take_append, List.take_of_length_le (by simp; omega)]
                            simp
                          have hb_ge : 2 ≤ nonACount a ((w.take pv).take qv) := by
                            rw [htake_ge]; simp [u, hβ, hγ]
                          omega
                      have hlen_u : ((w.take pv).take qv).length = u.length := hql.trans hq_eq
                      have hget := congrArg (fun l : List A => l[u.length]?) hw_eq'
                      rw [List.append_assoc ((w.take pv).take qv),
                        List.getElem?_append_right hlen_u.le, hlen_u, Nat.sub_self,
                        List.singleton_append, List.getElem?_cons_zero] at hget
                      rw [List.append_assoc u, List.getElem?_append_right le_rfl, Nat.sub_self,
                        List.singleton_append, List.getElem?_cons_zero] at hget
                      exact hcc (Option.some.inj hget)
                · rw [sub_coeff, sub_coeff, FPS.alpha_coeff, ite_eq_right hlen_ne1]
                  have hne_a : (w.take pv).drop qv ≠ [a] := fun h => hlen_ne1 (by rw [h]; simp)
                  have hne_c : (w.take pv).drop qv ≠ [γ] := fun h => hlen_ne1 (by rw [h]; simp)
                  rw [FPS.single_coeff_of_ne hne_a, FPS.single_coeff_of_ne hne_c]
                  norm_num
          rw [hsplit, htop, hrest0, add_zero]
        rw [hFc, hlay3, htop_c3]
        dsimp [P_fps, Q_fps, u, v]
        rw [FPS.char_coeff, FPS.char_coeff, Finset.mem_coe, Finset.mem_coe,
          bc.toPFinset_mixed_iff hβ, bc.toQFinset_mixed_iff hδ]
        by_cases hk : k ∈ bc.P₁_row i β <;> by_cases hm : m ∈ bc.Q₁_col δ j <;>
          simp [C₃_cell, hk, hm]
  have h01 : ∀ w : List A, F.coeff w = 0 ∨ F.coeff w = 1 := by
    intro w
    rw [hF_eval w]
    split_ifs <;> simp
  obtain ⟨hCfin, hCmax, hCchar⟩ := char_maximalCode_of_factorization P Q hP0 hQ0 h01
  have hCeq : ({w | bc.memWord w} : Set (List A)) = {w | F.coeff w = 1} := by
    ext w
    simp only [Set.mem_ofPred_eq, hF_eval w]
    split_ifs with hw <;> simp [hw]
  rw [← hCeq] at hCfin hCmax hCchar
  have hcap : ∀ w ∈ ({w | bc.memWord w} : Set (List A)), nonACount a w ≤ 3 := by
    intro w hw
    change bc.memWord w at hw
    unfold memWord at hw
    by_contra hlt
    rcases hcw : nonACount a w with _ | _ | _ | _ | k
    all_goals (try omega)
    simp [hcw] at hw
  have hpure : List.replicate bc.order a ∈ ({w | bc.memWord w} : Set (List A)) := by
    change bc.memWord (List.replicate bc.order a)
    simp [memWord]
  have hfac : (FPS.char ({w | bc.memWord w} : Set (List A)) : FPS A ℤ) - 1 =
      P_fps * (FPS.alpha A - 1) * Q_fps := by
    rw [hCchar]
    exact add_sub_cancel_left _ _
  refine ⟨hCfin, hCmax, hcap, hpure, ?_⟩
  exact ⟨{
    order := bc.order
    horder_pos := bc.horder_pos
    pure_mem := hpure
    P := P
    Q := Q
    hP0 := hP0
    hQ0 := hQ0
    factor_eq := hfac
    deg_sum_le := by change nonADeg a P_fps + nonADeg a Q_fps ≤ 2; omega
    P₀ := bc.P₀
    Q₀ := bc.Q₀
    hP₀_iff := fun i => (bc.toPFinset_replicate_iff i).symm
    hQ₀_iff := fun j => (bc.toQFinset_replicate_iff j).symm
    interval_fact := bc.interval_fact
  }, rfl, rfl, rfl, rfl, rfl⟩

end BalancedChartConverse

section BalancedChartForward

variable {A : Type*} [Fintype A] [DecidableEq A] {a : A} {C : Set (List A)}

/-- Forward chart construction (`lem:chart`) from a right-anchored balanced `CubicFactorization`. -/
theorem lem_chart_of_rightAnchored (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1)
    (hright : cf.isRightAnchored) :
    ∃ bc : BalancedChart A a,
      bc.order = cf.order ∧
      bc.P₀ = cf.P₀ ∧
      bc.Q₀ = cf.Q₀ ∧
      (∀ {β : A}, β ≠ a → ∀ i k : ℕ,
        k ∈ bc.P₁_row i β ↔ List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P) ∧
      (∀ {γ : A}, γ ≠ a → ∀ m j : ℕ,
        m ∈ bc.Q₁_col γ j ↔ List.replicate m a ++ [γ] ++ List.replicate j a ∈ cf.Q) ∧
      (∀ w : List A, w ∈ C ↔ bc.memWord w) := by
  classical
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  let n := cf.order
  have hn : 1 ≤ n := cf.horder_pos
  let Ip : ℤ[X] := cf.P₀.sum fun i => (X : ℤ[X]) ^ i
  let Jp : ℤ[X] := cf.Q₀.sum fun j => (X : ℤ[X]) ^ j
  have hIJ : Ip * Jp = (Finset.range n).sum fun t => (X : ℤ[X]) ^ t := cf.interval_fact
  -- Right-anchoredness implies `cf.rightColPoly γ j = 0` for `j ∉ cf.Q₀`.
  have hM_zero_outside : ∀ {γ : A}, γ ≠ a → ∀ {j : ℕ}, j ∉ cf.Q₀ →
      cf.rightColPoly γ j = 0 := by
    intro γ hγ j hj
    ext m
    rw [cf.rightColPoly_coeff, Polynomial.coeff_zero]
    rw [ite_eq_right (fun hm => hj (hright γ m j hγ hm))]
  -- Define `T_poly β j = I(z) * (1 + (z - 1) * M_{β, j}(z))` and `V_poly β i = J(z) * (1 + (z - 1) * L_{β, i}(z))`.
  let T_poly : A → ℕ → ℤ[X] := fun β j => Ip * (1 + (X - 1) * cf.rightColPoly β j)
  let V_poly : A → ℕ → ℤ[X] := fun β i => Jp * (1 + (X - 1) * cf.leftRowPoly β i)
  let F_poly : A → ℕ → ℤ[X] := fun β i =>
    ∑ j ∈ Finset.range (FPS.deg (FPS.char C : FPS A ℤ) + 1),
      if List.replicate i a ++ [β] ++ List.replicate j a ∈ C then (X : ℤ[X]) ^ j else 0
  have hF_coeff : ∀ (β_a : A) (i j : ℕ),
      (F_poly β_a i).coeff j =
        if List.replicate i a ++ [β_a] ++ List.replicate j a ∈ C then (1 : ℤ) else 0 := by
    intro β_a i j
    dsimp only [F_poly]
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < FPS.deg (FPS.char C : FPS A ℤ) + 1
    · rw [Finset.sum_eq_single j]
      · split_ifs <;> simp
      · intro r _ hr
        split_ifs <;> simp [Ne.symm hr]
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    · have hnot_mem : List.replicate i a ++ [β_a] ++ List.replicate j a ∉ C := by
        intro hmem
        have hne : (FPS.char C : FPS A ℤ).coeff
            (List.replicate i a ++ [β_a] ++ List.replicate j a) ≠ 0 := by
          rw [FPS.char_coeff_mem hmem]; exact one_ne_zero
        have hdeg : FPS.deg (FPS.char C : FPS A ℤ) <
            (List.replicate i a ++ [β_a] ++ List.replicate j a).length := by simp; omega
        exact hne (FPS.coeff_eq_zero_of_deg_lt (FPS.isPoly_char_of_finite cf.finite) hdeg)
      rw [ite_eq_right hnot_mem, Finset.sum_eq_zero]
      intro r hr
      rw [Finset.mem_range] at hr
      split_ifs <;> simp [show j ≠ r by omega]
  -- Compute 1-marker coefficient `C[a^i β a^j]` from `cf.nonALayer_char_1`.
  have hC1_eq : ∀ {β : A}, β ≠ a → ∀ i j : ℕ,
      (if List.replicate i a ++ [β] ++ List.replicate j a ∈ C then (1 : ℤ) else 0) =
        (if j ∈ cf.Q₀ then (T_poly β j).coeff i else 0) +
        ((X - 1 : ℤ[X]) * Jp * cf.leftRowPoly β i).coeff j := by
    intro β hβ i j
    let w := List.replicate i a ++ [β] ++ List.replicate j a
    have hbw : nonACount a w = 1 := by simp [w, hβ]
    have hlay1 := cf.nonALayer_char_1
    have hCw : (if w ∈ C then (1 : ℤ) else 0) = (nonALayer a (FPS.char C : FPS A ℤ) 1).coeff w := by
      rw [nonALayer_coeff, ite_eq_left hbw, FPS.char_coeff]
    rw [hCw, hlay1, add_coeff, add_coeff]
    -- Term 1: `P₀ (α - a) Q₀`
    have ht1 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
        (if i ∈ cf.P₀ then (1 : ℤ) else 0) * (if j ∈ cf.Q₀ then 1 else 0) := by
      rw [mul_coeff]
      have hsum : (∑ p : Fin (w.length + 1),
          (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take p) *
            (nonALayer a Q_fps 0).coeff (w.drop p)) =
          (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take (i + 1)) *
            (nonALayer a Q_fps 0).coeff (w.drop (i + 1)) := by
        refine Finset.sum_eq_single (⟨i + 1, by simp [w]⟩ : Fin (w.length + 1))
          ?_ (fun h => absurd (Finset.mem_univ _) h)
        rintro ⟨pv, hpv⟩ _ hp
        have hle_p : pv ≤ w.length := Nat.lt_succ_iff.mp hpv
        by_cases hQ : (nonALayer a Q_fps 0).coeff (w.drop pv) = 0
        · rw [hQ, mul_zero]
        · have hQ_b : nonACount a (w.drop pv) = 0 := by
            by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
          have hp_ge : i + 1 ≤ pv := by
            by_contra hlt
            have hmem : β ∈ w.drop pv := by
              have hw' : w = List.replicate i a ++ (β :: List.replicate j a) := by simp [w]
              rw [hw', List.drop_append_of_le_length (by simp; omega)]
              simp
            exact hβ ((nonACount_eq_zero_iff_forall a (w.drop pv)).mp hQ_b β hmem)
          have hp_gt : i + 1 < pv := by
            rcases eq_or_lt_of_le hp_ge with h | h
            · exfalso; apply hp; ext; exact h.symm
            · exact h
          refine mul_eq_zero_of_left ?_ _
          rw [mul_coeff]
          refine Finset.sum_eq_zero fun ⟨qv, hqv⟩ _ => ?_
          by_cases hP : (nonALayer a P_fps 0).coeff ((w.take pv).take qv) = 0
          · rw [hP, zero_mul]
          · have hP_b : nonACount a ((w.take pv).take qv) = 0 := by
              by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
            have hq_le : qv ≤ i := by
              by_contra hgt
              have hmem : β ∈ (w.take pv).take qv := by
                have htake_p : w.take pv = List.replicate i a ++ [β] ++ List.replicate (pv - (i + 1)) a := by
                  have hle_pj : pv - (i + 1) ≤ j := by simp [w] at hle_p; omega
                  have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
                  dsimp [w]
                  rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
                    List.take_replicate, Nat.min_eq_left hle_pj]
                rw [htake_p, List.append_assoc, List.take_append,
                  List.take_of_length_le (by simp; omega)]
                have hq_sub : qv - (List.replicate i a).length = (qv - (i + 1)) + 1 := by
                  simp; omega
                rw [hq_sub, List.singleton_append, List.take_succ_cons]
                simp
              exact hβ ((nonACount_eq_zero_iff_forall a _).mp hP_b β hmem)
            have hlen_ge : 2 ≤ ((w.take pv).drop qv).length := by
              rw [List.length_drop, List.length_take_of_le hle_p]
              omega
            have hmid0 : (FPS.alpha A - FPS.single [a] (1 : ℤ)).coeff ((w.take pv).drop qv) = 0 := by
              rw [sub_coeff, FPS.alpha_coeff, ite_eq_right (by omega),
                FPS.single_coeff_of_ne (fun h => by rw [h] at hlen_ge; simp at hlen_ge),
                sub_zero]
            rw [hmid0, mul_zero]
      rw [hsum]
      have htake : w.take (i + 1) = List.replicate i a ++ [β] := by
        dsimp [w]; rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hdrop : w.drop (i + 1) = List.replicate j a := by
        dsimp [w]; rw [List.drop_append_of_le_length (by simp)]; simp
      change (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1)).coeff (w.take (i + 1)) *
          (nonALayer a Q_fps 0).coeff (w.drop (i + 1)) = _
      rw [htake, hdrop]
      have hPA_c : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1)).coeff
          (List.replicate i a ++ [β]) = if i ∈ cf.P₀ then 1 else 0 := by
        rw [mul_sub, sub_coeff]
        have ha_0 : (nonALayer a P_fps 0 * FPS.alpha A).coeff (List.replicate i a ++ [β]) =
            (nonALayer a P_fps 0).coeff (List.replicate i a) := by
          rw [FPS.mul_alpha_coeff, ite_eq_right (by simp)]; simp
        have hnot_suf : ¬ [a] <:+ (List.replicate i a ++ [β]) := by
          rintro ⟨p, hp⟩
          have hlast := congrArg List.getLast? hp
          simp at hlast
          exact hβ hlast.symm
        have hmul_a : (nonALayer a P_fps 0 * FPS.single [a] 1).coeff (List.replicate i a ++ [β]) = 0 := by
          rw [FPS.mul_single_coeff, ite_eq_right hnot_suf]
        simp only [ha_0, hmul_a, sub_zero, nonALayer_coeff, ite_eq_left (nonACount_replicate_self a i),
          P_fps, FPS.char_coeff, Finset.mem_coe, cf.hP₀_iff]
      have hQ_c : (nonALayer a Q_fps 0).coeff (List.replicate j a) =
          if j ∈ cf.Q₀ then 1 else 0 := by
        simp only [nonALayer_coeff, ite_eq_left (nonACount_replicate_self a j),
          Q_fps, FPS.char_coeff, Finset.mem_coe, cf.hQ₀_iff]
      rw [hPA_c, hQ_c]
    -- Term 2: `P₁ (a - 1) Q₀`
    have hP1Q0 : (nonALayer a P_fps 1 * nonALayer a Q_fps 0).coeff w =
        (cf.leftRowPoly β i * Jp).coeff j := by
      have hlen : w.length = i + 1 + j := by dsimp [w]; simp; omega
      rw [mul_coeff]
      refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
          (nonALayer a P_fps 1).coeff (w.take p) * (nonALayer a Q_fps 0).coeff (w.drop p))
        (w.length + 1)) ?_
      rw [hlen, poly_coeff_mul_range_bc]
      let S : Finset ℕ := (Finset.range (j + 1)).image (fun k => i + 1 + k)
      have hsub : S ⊆ Finset.range (i + 1 + j + 1) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk ⊢; omega
      rw [← Finset.sum_subset hsub (fun p hp hnot => by
        rw [Finset.mem_range] at hp
        have hle : p ≤ i := by
          by_contra hgt; apply hnot
          exact Finset.mem_image.mpr ⟨p - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
        have htake : w.take p = List.replicate p a := by
          dsimp [w]
          rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
            List.take_replicate, Nat.min_eq_left hle]
        rw [nonALayer_coeff, htake, nonACount_replicate_self, ite_eq_right (by decide), zero_mul])]
      rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hky : k ≤ j := by omega
      have htake : w.take (i + 1 + k) = List.replicate i a ++ [β] ++ List.replicate k a := by
        dsimp [w]
        have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
        rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
          Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hky]
      have hdrop : w.drop (i + 1 + k) = List.replicate (j - k) a := by
        dsimp [w]
        have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
        rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
          h1, Nat.add_sub_cancel_left, List.drop_replicate]
      have hcnt : nonACount a (List.replicate i a ++ [β] ++ List.replicate k a) = 1 := by simp [hβ]
      simp only [htake, hdrop, nonALayer_coeff, ite_eq_left hcnt,
        ite_eq_left (nonACount_replicate_self a (j - k)), cf.leftRowPoly_coeff,
        P_fps, Q_fps, Jp, FPS.char_coeff, Finset.mem_coe, coeff_finset_sum_X_pow_bc, cf.hQ₀_iff]
    have hP1aQ0 : (nonALayer a P_fps 1 * FPS.single [a] 1 * nonALayer a Q_fps 0).coeff w =
        (X * cf.leftRowPoly β i * Jp).coeff j := by
      have hsum_step : (nonALayer a P_fps 1 * (FPS.single [a] 1 * nonALayer a Q_fps 0)).coeff w =
          ∑ k ∈ Finset.range j,
            P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k a) *
              Q_fps.coeff (List.replicate (j - 1 - k) a) := by
        have hlen : w.length = i + 1 + j := by dsimp [w]; simp; omega
        rw [mul_coeff]
        refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
            (nonALayer a P_fps 1).coeff (w.take p) *
              (FPS.single [a] 1 * nonALayer a Q_fps 0).coeff (w.drop p))
          (w.length + 1)) ?_
        rw [hlen]
        let S : Finset ℕ := (Finset.range (j + 1)).image (fun k => i + 1 + k)
        have hsub : S ⊆ Finset.range (i + 1 + j + 1) := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk ⊢; omega
        rw [← Finset.sum_subset hsub (fun p hp hnot => by
          rw [Finset.mem_range] at hp
          have hle : p ≤ i := by
            by_contra hgt; apply hnot
            exact Finset.mem_image.mpr ⟨p - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
          have htake : w.take p = List.replicate p a := by
            dsimp [w]
            rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
              List.take_replicate, Nat.min_eq_left hle]
          rw [nonALayer_coeff, htake, nonACount_replicate_self, ite_eq_right (by decide), zero_mul])]
        rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega), Finset.sum_range_succ]
        have hlast : (nonALayer a P_fps 1).coeff (w.take (i + 1 + j)) *
            (FPS.single [a] (1 : ℤ) * nonALayer a Q_fps 0).coeff (w.drop (i + 1 + j)) = 0 := by
          have hdrop : w.drop (i + 1 + j) = [] := by
            dsimp [w]; rw [List.drop_of_length_le (by simp; omega)]
          rw [hdrop, FPS.single_singleton_mul_nil, mul_zero]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hkj : k ≤ j := by omega
        have htake : w.take (i + 1 + k) = List.replicate i a ++ [β] ++ List.replicate k a := by
          dsimp [w]
          have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
          rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
            Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hkj]
        have hdrop : w.drop (i + 1 + k) = List.replicate (j - k) a := by
          dsimp [w]
          have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
          rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
            h1, Nat.add_sub_cancel_left, List.drop_replicate]
        have hsub1 : j - k = (j - 1 - k) + 1 := by omega
        rw [htake, hdrop, hsub1, List.replicate_succ, FPS.single_singleton_mul_cons, ite_eq_left rfl,
          nonALayer_coeff, ite_eq_left (by simp [hβ]), nonALayer_coeff,
          ite_eq_left (nonACount_replicate_self a (j - 1 - k)), one_mul]
      rw [mul_assoc, hsum_step]
      cases j with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        rw [mul_assoc, Polynomial.coeff_X_mul_zero]
      | succ j' =>
        rw [mul_assoc, Polynomial.coeff_X_mul, poly_coeff_mul_range_bc]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp only [cf.leftRowPoly_coeff, coeff_finset_sum_X_pow_bc, P_fps, Q_fps, Jp,
          FPS.char_coeff, Finset.mem_coe, cf.hQ₀_iff, show j' + 1 - 1 - k = j' - k by omega]
    have ht2 : (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff w =
        ((X - 1 : ℤ[X]) * Jp * cf.leftRowPoly β i).coeff j := by
      have hsplit : nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 =
          nonALayer a P_fps 1 * FPS.single [a] 1 * nonALayer a Q_fps 0 -
          nonALayer a P_fps 1 * nonALayer a Q_fps 0 := by
        rw [mul_sub, mul_one, sub_mul]
      have hsplit_p : (X - 1 : ℤ[X]) * Jp * cf.leftRowPoly β i =
          X * cf.leftRowPoly β i * Jp - cf.leftRowPoly β i * Jp := by ring
      rw [hsplit, sub_coeff, hP1aQ0, hP1Q0, hsplit_p, Polynomial.coeff_sub]
    -- Term 3: `P₀ (a - 1) Q₁`
    have hP0Q1 : (nonALayer a P_fps 0 * nonALayer a Q_fps 1).coeff w =
        (Ip * cf.rightColPoly β j).coeff i := by
      have hlen : w.length = i + 1 + j := by dsimp [w]; simp; omega
      rw [mul_coeff]
      refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
          (nonALayer a P_fps 0).coeff (w.take p) * (nonALayer a Q_fps 1).coeff (w.drop p))
        (w.length + 1)) ?_
      rw [hlen, poly_coeff_mul_range_bc]
      have hsub : Finset.range (i + 1) ⊆ Finset.range (i + 1 + j + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub (fun p hp hnot => by
        rw [Finset.mem_range] at hp hnot
        have hge : i + 1 ≤ p := by omega
        have hdrop : w.drop p = List.replicate (i + 1 + j - p) a := by
          dsimp [w]
          have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
          rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
            h1, List.drop_replicate]
          congr 1; omega
        rw [nonALayer_coeff a Q_fps 1 (w.drop p), hdrop, nonACount_replicate_self,
          ite_eq_right (by decide), mul_zero])]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_range] at hp
      have hpi : p ≤ i := by omega
      have htake : w.take p = List.replicate p a := by
        dsimp [w]
        rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
          List.take_replicate, Nat.min_eq_left hpi]
      have hdrop : w.drop p = List.replicate (i - p) a ++ [β] ++ List.replicate j a := by
        dsimp [w]
        rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
          List.drop_replicate, List.append_assoc]
      have hcnt : nonACount a (List.replicate (i - p) a ++ [β] ++ List.replicate j a) = 1 := by simp [hβ]
      simp only [htake, hdrop, nonALayer_coeff, ite_eq_left (nonACount_replicate_self a p),
        ite_eq_left hcnt, coeff_finset_sum_X_pow_bc, cf.rightColPoly_coeff,
        P_fps, Q_fps, Ip, FPS.char_coeff, Finset.mem_coe, cf.hP₀_iff]
    have hP0aQ1 : (nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps 1).coeff w =
        (X * Ip * cf.rightColPoly β j).coeff i := by
      have hsum_step : (nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps 1).coeff w =
          ∑ p ∈ Finset.range i,
            P_fps.coeff (List.replicate p a) *
              Q_fps.coeff (List.replicate (i - 1 - p) a ++ [β] ++ List.replicate j a) := by
        have hlen : w.length = i + 1 + j := by dsimp [w]; simp; omega
        rw [mul_coeff]
        refine Eq.trans (Fin.sum_univ_eq_sum_range (fun p =>
            (nonALayer a P_fps 0 * FPS.single [a] 1).coeff (w.take p) *
              (nonALayer a Q_fps 1).coeff (w.drop p))
          (w.length + 1)) ?_
        rw [hlen]
        have hsub : Finset.range (i + 1) ⊆ Finset.range (i + 1 + j + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub (fun p hp hnot => by
          rw [Finset.mem_range] at hp hnot
          have hge : i + 1 ≤ p := by omega
          have hdrop : w.drop p = List.replicate (i + 1 + j - p) a := by
            dsimp [w]
            have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
            rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
              h1, List.drop_replicate]
            congr 1; omega
          rw [nonALayer_coeff a Q_fps 1 (w.drop p), hdrop, nonACount_replicate_self,
            ite_eq_right (by decide), mul_zero])]
        cases i with
        | zero =>
          rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_range_zero]
          have htake0 : w.take 0 = [] := rfl
          rw [htake0, FPS.mul_single_coeff, ite_eq_right (by simp), zero_mul]
        | succ i' =>
          rw [Finset.sum_range_succ']
          have h0 : (nonALayer a P_fps 0 * FPS.single [a] (1 : ℤ)).coeff (w.take 0) *
              (nonALayer a Q_fps 1).coeff (w.drop 0) = 0 := by
            have htake0 : w.take 0 = [] := rfl
            rw [htake0, FPS.mul_single_coeff, ite_eq_right (by simp), zero_mul]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_range] at hp
          have hpi : p + 1 ≤ i' + 1 := by omega
          have htake : w.take (p + 1) = List.replicate p a ++ [a] := by
            dsimp [w]
            rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
              List.take_replicate, Nat.min_eq_left hpi, List.replicate_succ']
          have hdrop : w.drop (p + 1) =
              List.replicate (i' - p) a ++ [β] ++ List.replicate j a := by
            dsimp [w]
            rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega),
              List.drop_replicate, List.append_assoc]
            simp [show i' + 1 - (p + 1) = i' - p by omega]
          rw [htake, hdrop, FPS.mul_single_append_coeff, nonALayer_coeff,
            ite_eq_left (nonACount_replicate_self a p), nonALayer_coeff, ite_eq_left (by simp [hβ])]
          simp
      rw [hsum_step]
      cases i with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        rw [mul_assoc, Polynomial.coeff_X_mul_zero]
      | succ i' =>
        rw [mul_assoc, Polynomial.coeff_X_mul, poly_coeff_mul_range_bc]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_range] at hp
        simp only [coeff_finset_sum_X_pow_bc, cf.rightColPoly_coeff, P_fps, Q_fps, Ip,
          FPS.char_coeff, Finset.mem_coe, cf.hP₀_iff, show i' + 1 - 1 - p = i' - p by omega]
    have ht3 : (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1).coeff w =
        (Ip * (X - 1) * cf.rightColPoly β j).coeff i := by
      have hsplit : nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 =
          nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps 1 -
          nonALayer a P_fps 0 * nonALayer a Q_fps 1 := by
        rw [mul_sub, mul_one, sub_mul]
      have hsplit_p : Ip * (X - 1) * cf.rightColPoly β j =
          X * Ip * cf.rightColPoly β j - Ip * cf.rightColPoly β j := by ring
      rw [hsplit, sub_coeff, hP0aQ1, hP0Q1, hsplit_p, Polynomial.coeff_sub]
    rw [ht1, ht2, ht3]
    have ht13 : (if i ∈ cf.P₀ then (1 : ℤ) else 0) * (if j ∈ cf.Q₀ then 1 else 0) +
        (Ip * (X - 1) * cf.rightColPoly β j).coeff i =
        if j ∈ cf.Q₀ then (T_poly β j).coeff i else 0 := by
      by_cases hj : j ∈ cf.Q₀
      · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
        have hT_eq : T_poly β j = Ip + Ip * (X - 1) * cf.rightColPoly β j := by
          dsimp [T_poly]; ring
        rw [hT_eq, coeff_add]
        congr 1
        dsimp [Ip]; rw [coeff_finset_sum_X_pow_bc]
      · rw [ite_eq_right hj, ite_eq_right hj, mul_zero, zero_add, hM_zero_outside hβ hj, mul_zero,
          Polynomial.coeff_zero]
    rw [← ht13]; ring
  -- Deduce `F_poly β i = ∑_{j ∈ Q₀} C (T_poly β j |>.coeff i) * X^j + (X - 1) * Jp * L_{β, i}`.
  have hF_poly_eq : ∀ {β : A}, β ≠ a → ∀ i : ℕ,
      F_poly β i =
        (cf.Q₀.sum fun j => Polynomial.C ((T_poly β j).coeff i) * (X : ℤ[X]) ^ j) +
        (X - 1) * Jp * cf.leftRowPoly β i := by
    intro β hβ i
    ext j
    rw [hF_coeff β i j, hC1_eq hβ i j, coeff_add, Polynomial.finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, eq_comm (a := j)]
    rw [Finset.sum_ite_eq']
  -- Multiply by `Ip` to get `(T_poly β j).coeff i ≥ 0` for all `j ∈ Q₀, i : ℕ`.
  have hT_nn : ∀ {β : A}, β ≠ a → ∀ {j : ℕ}, j ∈ cf.Q₀ → ∀ i : ℕ, 0 ≤ (T_poly β j).coeff i := by
    intro β hβ j hj i
    have hmul := congrArg (Ip * ·) (hF_poly_eq hβ i)
    have hNp : Ip * ((X - 1) * Jp * cf.leftRowPoly β i) =
        (X ^ n - 1) * cf.leftRowPoly β i := by
      have h1 : Ip * Jp = (Finset.range n).sum fun t => (X : ℤ[X]) ^ t := hIJ
      have h2 := geom_sum_mul (X : ℤ[X]) n
      linear_combination (X - 1) * cf.leftRowPoly β i * h1 + cf.leftRowPoly β i * h2
    rw [mul_add, hNp] at hmul
    have hc := congrArg (fun f : ℤ[X] => f.coeff j) hmul
    have hleft_coeff : (Ip * cf.Q₀.sum fun j' => Polynomial.C ((T_poly β j').coeff i) * X ^ j').coeff j =
        (T_poly β j).coeff i := by
      dsimp [Ip]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (X ^ _ : ℤ[X]) (Polynomial.C _), mul_assoc, ← pow_add,
        finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      have h0P : 0 ∈ cf.P₀ := cf.interval_fact.zero_mem_left hn
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd hj hnot
      · intro p hp hp0
        rw [Finset.sum_eq_zero]
        intro j' hj'
        rw [ite_eq_right]
        intro heq
        have hu := cf.interval_fact.unique_sum hp hj' h0P hj (by omega : p + j' = 0 + j)
        exact hp0 hu.1
      · intro hnot; exact absurd h0P hnot
    have hj_lt : j < n := cf.interval_fact.lt_of_mem_right hn hj
    have hXn_coeff : ((X ^ n - 1 : ℤ[X]) * cf.leftRowPoly β i).coeff j =
        -(cf.leftRowPoly β i).coeff j := by
      rw [sub_mul, one_mul, coeff_sub]
      have h0 : ((X : ℤ[X]) ^ n * cf.leftRowPoly β i).coeff j = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [show ¬ n ≤ j by omega]
      rw [h0, zero_sub]
    rw [coeff_add, hleft_coeff, hXn_coeff] at hc
    have hIF_nn : 0 ≤ (Ip * F_poly β i).coeff j := by
      rw [poly_coeff_mul_range_bc]
      refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ ?_
      · dsimp [Ip]; rw [coeff_finset_sum_X_pow_bc]; split_ifs <;> norm_num
      · rw [hF_coeff]; split_ifs <;> norm_num
    have hL_nn : 0 ≤ (cf.leftRowPoly β i).coeff j := by
      rw [cf.leftRowPoly_coeff]; split_ifs <;> norm_num
    linarith
  -- Extract `T : A → ℕ → Finset ℕ` via `IsLiftedComplement.of_nonneg_poly_eq`.
  have hT_ex : ∀ (β : A) (j : ℕ), ∃ T_bj : Finset ℕ,
      (β ≠ a → j ∈ cf.Q₀ →
        T_poly β j = (T_bj.sum fun t => (X : ℤ[X]) ^ t) ∧ IsLiftedComplement n cf.Q₀ T_bj) := by
    intro β j
    by_cases hcond : β ≠ a ∧ j ∈ cf.Q₀
    · have h0Q : 0 ∈ cf.Q₀ := cf.interval_fact.zero_mem_right hn
      have heq_JT : Jp * T_poly β j =
          ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) + (X ^ n - 1) * cf.rightColPoly β j := by
        have h1 : Ip * Jp = (Finset.range n).sum fun t => (X : ℤ[X]) ^ t := hIJ
        have h2 := geom_sum_mul (X : ℤ[X]) n
        dsimp [T_poly]
        linear_combination (1 + (X - 1) * cf.rightColPoly β j) * h1 + cf.rightColPoly β j * h2
      obtain ⟨_, T_bj, hT_eq, hT_lc⟩ :=
        IsLiftedComplement.of_nonneg_poly_eq hn h0Q (hT_nn hcond.1 hcond.2) heq_JT
      exact ⟨T_bj, fun _ _ => ⟨hT_eq, hT_lc⟩⟩
    · refine ⟨∅, fun hβ hj => absurd ⟨hβ, hj⟩ hcond⟩
  choose T hT_spec using hT_ex
  -- Express `V_poly β i = F_poly β i + ∑_{j ∈ Q₀, i ∉ T β j} X^j`.
  have hV_eq_sum : ∀ {β : A}, β ≠ a → ∀ i : ℕ,
      V_poly β i = F_poly β i +
        ((cf.Q₀.filter fun j => i ∉ T β j).sum fun j => (X : ℤ[X]) ^ j) := by
    intro β hβ i
    have hT_coeff : ∀ {j : ℕ}, j ∈ cf.Q₀ →
        (T_poly β j).coeff i = if i ∈ T β j then (1 : ℤ) else 0 := fun {j} hj => by
      rw [(hT_spec β j hβ hj).1, coeff_finset_sum_X_pow_bc]
    have hsum_split : (cf.Q₀.sum fun j => Polynomial.C ((T_poly β j).coeff i) * (X : ℤ[X]) ^ j) +
          ((cf.Q₀.filter fun j => i ∉ T β j).sum fun j => (X : ℤ[X]) ^ j) = Jp := by
      have h1 : (cf.Q₀.sum fun j => Polynomial.C ((T_poly β j).coeff i) * (X : ℤ[X]) ^ j) =
          (cf.Q₀.filter fun j => i ∈ T β j).sum fun j => (X : ℤ[X]) ^ j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hT_coeff hj]
        split_ifs <;> simp
      rw [h1]
      dsimp [Jp]
      exact Finset.sum_filter_add_sum_filter_not cf.Q₀ (fun j => i ∈ T β j) (fun j => (X : ℤ[X]) ^ j)
    have hV : V_poly β i = Jp + (X - 1) * Jp * cf.leftRowPoly β i := by
      dsimp [V_poly]; ring
    linear_combination hV - hF_poly_eq hβ i - hsum_split
  have hV_nn : ∀ {β : A}, β ≠ a → ∀ i k : ℕ, 0 ≤ (V_poly β i).coeff k := by
    intro β hβ i k
    rw [hV_eq_sum hβ i, coeff_add, hF_coeff, coeff_finset_sum_X_pow_bc]
    split_ifs <;> norm_num
  have hV_ex : ∀ (β : A) (i : ℕ), ∃ V_bi : Finset ℕ,
      (β ≠ a →
        V_poly β i = (V_bi.sum fun v => (X : ℤ[X]) ^ v) ∧ IsLiftedComplement n cf.P₀ V_bi) := by
    intro β i
    by_cases hβ : β ≠ a
    · have h0P : 0 ∈ cf.P₀ := cf.interval_fact.zero_mem_left hn
      have heq_IV : Ip * V_poly β i =
          ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) + (X ^ n - 1) * cf.leftRowPoly β i := by
        have h1 : Ip * Jp = (Finset.range n).sum fun t => (X : ℤ[X]) ^ t := hIJ
        have h2 := geom_sum_mul (X : ℤ[X]) n
        dsimp [V_poly]
        linear_combination (1 + (X - 1) * cf.leftRowPoly β i) * h1 + cf.leftRowPoly β i * h2
      obtain ⟨_, V_bi, hV_eq, hV_lc⟩ :=
        IsLiftedComplement.of_nonneg_poly_eq hn h0P (hV_nn hβ i) heq_IV
      exact ⟨V_bi, fun _ => ⟨hV_eq, hV_lc⟩⟩
    · exact ⟨∅, fun h => absurd h hβ⟩
  choose V hV_spec using hV_ex
  let cutoff : ℕ := FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) + 1
  have hV_canon : ∀ {β : A}, β ≠ a → ∀ i : ℕ, cutoff ≤ i → V β i = cf.Q₀ := by
    intro β hβ i hi
    have hL0 : cf.leftRowPoly β i = 0 := by
      ext k
      rw [cf.leftRowPoly_coeff, Polynomial.coeff_zero]
      rw [ite_eq_right]
      intro hmem
      have hne : (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a) ≠ 0 := by
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]; exact one_ne_zero
      have hdeg : FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) <
          (List.replicate i a ++ [β] ++ List.replicate k a).length := by
        simp; dsimp [cutoff] at hi; omega
      exact hne (FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hdeg)
    have hV_eq : (V β i |>.sum fun v => (X : ℤ[X]) ^ v) = Jp := by
      rw [← (hV_spec β i hβ).1]
      simp [V_poly, hL0]
    ext k
    have hc := congrArg (fun f : ℤ[X] => f.coeff k) hV_eq
    rw [coeff_finset_sum_X_pow_bc, coeff_finset_sum_X_pow_bc] at hc
    by_cases h1 : k ∈ V β i <;> by_cases h2 : k ∈ cf.Q₀ <;> simp_all
  have honeout : ∀ {β : A}, β ≠ a → ∀ (i : ℕ) {j : ℕ}, j ∈ cf.Q₀ → i ∉ T β j → j ∈ V β i := by
    intro β hβ i j hj hiT
    have hVc : ((V β i).sum fun v => (X : ℤ[X]) ^ v).coeff j = (V_poly β i).coeff j := by
      rw [(hV_spec β i hβ).1]
    have hfl : ((cf.Q₀.filter fun j => i ∉ T β j).sum fun j => (X : ℤ[X]) ^ j).coeff j = 1 := by
      rw [coeff_finset_sum_X_pow_bc, ite_eq_left (Finset.mem_filter.mpr ⟨hj, hiT⟩)]
    rw [coeff_finset_sum_X_pow_bc, hV_eq_sum hβ i, coeff_add, hfl, hF_coeff] at hVc
    by_contra hnot
    rw [ite_eq_right hnot] at hVc
    split_ifs at hVc <;> omega
  have horder_cond : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ {i : ℕ}, i ∉ cf.P₀ → ∀ {j : ℕ}, j ∈ cf.Q₀ →
      ∀ t ∈ T γ j, ∀ v ∈ V β i, ∀ t' ∈ T γ j, ∀ b₀ ∈ cf.Q₀,
        (t + v) % n = (t' + b₀) % n → t' + b₀ ≤ t + v := by
    intro β γ hβ hγ i hi j hj
    have hgap := cf.eq_gap_balanced hd he hβ hγ i j
    rw [ite_eq_right hi, ite_eq_left hj, zero_add] at hgap
    have hT_eq : (T γ j |>.sum fun t => (X : ℤ[X]) ^ t) =
        Ip * (1 + (X - 1) * cf.rightColPoly γ j) := (hT_spec γ j hγ hj).1.symm
    have hV_eq : (V β i |>.sum fun v => (X : ℤ[X]) ^ v) =
        Jp * (1 + (X - 1) * cf.leftRowPoly β i) := (hV_spec β i hβ).1.symm
    have hNp : ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) * (X - 1) = X ^ n - 1 :=
      geom_sum_mul (X : ℤ[X]) n
    have hmul_gap : (X ^ n - 1 : ℤ[X]) * cf.gapRowPoly β γ i j =
        (T γ j |>.sum fun t => (X : ℤ[X]) ^ t) * (V β i |>.sum fun v => (X : ℤ[X]) ^ v) -
        (T γ j |>.sum fun t => (X : ℤ[X]) ^ t) * Jp := by
      rw [hgap, hT_eq, hV_eq]
      calc (X ^ n - 1) * (cf.leftRowPoly β i + (X - 1) * cf.leftRowPoly β i * cf.rightColPoly γ j)
          = (((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) * (X - 1)) *
              (cf.leftRowPoly β i + (X - 1) * cf.leftRowPoly β i * cf.rightColPoly γ j) := by
            rw [hNp]
        _ = (Ip * Jp) * ((1 + (X - 1) * cf.rightColPoly γ j) * (cf.leftRowPoly β i * (X - 1))) := by
            rw [hIJ]; ring
        _ = _ := by ring
    have hTV : IsLiftedComplement n (T γ j) (V β i) :=
      IsLiftedComplement.pair_comp hn cf.interval_fact (hT_spec γ j hγ hj).2 (hV_spec β i hβ).2
    have hTJ : IsLiftedComplement n (T γ j) cf.Q₀ := (hT_spec γ j hγ hj).2.comm
    have hnn : ∀ k : ℕ, 0 ≤ (cf.gapRowPoly β γ i j).coeff k := fun k => by
      rw [cf.gapRowPoly_coeff]; split_ifs <;> norm_num
    have hprog := (progression_rule_spec hn hTJ hTV hmul_gap).1.mp hnn
    intro t ht v hv t' ht' b₀ hb₀ heq_mod
    exact hprog t' ht' b₀ hb₀ t ht v hv heq_mod
  let bc : BalancedChart A a := {
    order := n
    horder_pos := hn
    P₀ := cf.P₀
    Q₀ := cf.Q₀
    interval_fact := cf.interval_fact
    T := T
    V := V
    T_comp := fun {β} hβ {j} hj => (hT_spec β j hβ hj).2
    V_comp := fun {β} hβ i => (hV_spec β i hβ).2
    V_cutoff := cutoff
    V_canonical := fun {β} hβ i hi => hV_canon hβ i hi
    oneout_fixed := fun {β} hβ i {j} hj hiT => honeout hβ i hj hiT
    order_cond := fun {β γ} hβ hγ {i} hi {j} hj t ht v hv t' ht' b₀ hb₀ heq =>
      horder_cond hβ hγ hi hj t ht v hv t' ht' b₀ hb₀ heq
  }
  have hP1_iff : ∀ {β : A}, β ≠ a → ∀ i k : ℕ,
      k ∈ bc.P₁_row i β ↔ List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := by
    intro β hβ i k
    have hV_eq : (V β i |>.sum fun v => (X : ℤ[X]) ^ v) =
        (1 + (cf.leftRowPoly β i) * (X - 1)) * Jp := by
      rw [← (hV_spec β i hβ).1]; dsimp [V_poly]; ring
    have hL_supp : cf.leftRowPoly β i =
        ((Finset.range (FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) + 1)).filter
          fun k => List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P).sum
          fun k => (X : ℤ[X]) ^ k := by
      ext r
      rw [cf.leftRowPoly_coeff, coeff_finset_sum_X_pow_bc]
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases hmem : List.replicate i a ++ [β] ++ List.replicate r a ∈ cf.P
      · have hne : (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff
            (List.replicate i a ++ [β] ++ List.replicate r a) ≠ 0 := by
          rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]; exact one_ne_zero
        have hlt : r < FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) + 1 := by
          by_contra hge
          have hdeg : FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) <
              (List.replicate i a ++ [β] ++ List.replicate r a).length := by simp; omega
          exact hne (FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hdeg)
        simp only [List.append_assoc, List.singleton_append] at hmem
        simp [hmem, hlt]
      · simp only [List.append_assoc, List.singleton_append] at hmem
        simp [hmem]
    rw [hL_supp] at hV_eq
    have huniq := liftedComplement_rowPoly_unique hn cf.interval_fact hV_eq.symm k
    rw [Finset.mem_filter, Finset.mem_range] at huniq
    change k ∈ quotientSupport n cf.P₀ (V β i) ↔ _
    rw [mem_quotientSupport_iff hn (hV_spec β i hβ).2 k, ← huniq]
    constructor
    · rintro ⟨_, hmem⟩; exact hmem
    · intro hmem
      have hne : (FPS.char (cf.P : Set (List A)) : FPS A ℤ).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a) ≠ 0 := by
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]; exact one_ne_zero
      have hlt : k < FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) + 1 := by
        by_contra hge
        have hdeg : FPS.deg (FPS.char (cf.P : Set (List A)) : FPS A ℤ) <
            (List.replicate i a ++ [β] ++ List.replicate k a).length := by simp; omega
        exact hne (FPS.coeff_eq_zero_of_deg_lt cf.isPoly_P hdeg)
      exact ⟨hlt, hmem⟩
  have hQ1_iff : ∀ {γ : A}, γ ≠ a → ∀ m j : ℕ,
      m ∈ bc.Q₁_col γ j ↔ List.replicate m a ++ [γ] ++ List.replicate j a ∈ cf.Q := by
    intro γ hγ m j
    by_cases hj : j ∈ cf.Q₀
    · have hT_eq : (T γ j |>.sum fun t => (X : ℤ[X]) ^ t) =
          (1 + (cf.rightColPoly γ j) * (X - 1)) * Ip := by
        rw [← (hT_spec γ j hγ hj).1]; dsimp [T_poly]; ring
      have hM_supp : cf.rightColPoly γ j =
          ((Finset.range (FPS.deg (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) + 1)).filter
            fun m => List.replicate m a ++ [γ] ++ List.replicate j a ∈ cf.Q).sum
            fun m => (X : ℤ[X]) ^ m := by
        ext r
        rw [cf.rightColPoly_coeff, coeff_finset_sum_X_pow_bc]
        simp only [Finset.mem_filter, Finset.mem_range]
        by_cases hmem : List.replicate r a ++ [γ] ++ List.replicate j a ∈ cf.Q
        · have hne : (FPS.char (cf.Q : Set (List A)) : FPS A ℤ).coeff
              (List.replicate r a ++ [γ] ++ List.replicate j a) ≠ 0 := by
            rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]; exact one_ne_zero
          have hlt : r < FPS.deg (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) + 1 := by
            by_contra hge
            have hdeg : FPS.deg (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) <
                (List.replicate r a ++ [γ] ++ List.replicate j a).length := by simp; omega
            exact hne (FPS.coeff_eq_zero_of_deg_lt cf.isPoly_Q hdeg)
          simp only [List.append_assoc, List.singleton_append] at hmem
          simp [hmem, hlt]
        · simp only [List.append_assoc, List.singleton_append] at hmem
          simp [hmem]
      rw [hM_supp] at hT_eq
      have huniq := liftedComplement_rowPoly_unique hn cf.interval_fact.comm hT_eq.symm m
      rw [Finset.mem_filter, Finset.mem_range] at huniq
      change m ∈ (if j ∈ cf.Q₀ then quotientSupport n cf.Q₀ (T γ j) else ∅) ↔ _
      rw [ite_eq_left hj, mem_quotientSupport_iff hn (hT_spec γ j hγ hj).2 m, ← huniq]
      constructor
      · rintro ⟨_, hmem⟩; exact hmem
      · intro hmem
        have hne : (FPS.char (cf.Q : Set (List A)) : FPS A ℤ).coeff
            (List.replicate m a ++ [γ] ++ List.replicate j a) ≠ 0 := by
          rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]; exact one_ne_zero
        have hlt : m < FPS.deg (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) + 1 := by
          by_contra hge
          have hdeg : FPS.deg (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) <
              (List.replicate m a ++ [γ] ++ List.replicate j a).length := by simp; omega
          exact hne (FPS.coeff_eq_zero_of_deg_lt cf.isPoly_Q hdeg)
        exact ⟨hlt, hmem⟩
    · have hnot : List.replicate m a ++ [γ] ++ List.replicate j a ∉ cf.Q :=
        fun hm => hj (hright γ m j hγ hm)
      simp only [List.append_assoc, List.singleton_append] at hnot
      rw [bc.Q₁_col_eq_empty_of_not_mem hj]
      simp [hnot]
  have hmem_word : ∀ w : List A, w ∈ C ↔ bc.memWord w := by
    intro w
    rcases lt_or_ge 3 (nonACount a w) with hgt | hle
    · have hnotC : w ∉ C := fun hwC => absurd (cf.nonACount_le_three hwC) (by omega)
      have hnotB : ¬ bc.memWord w := by
        unfold BalancedChart.memWord
        rcases hcw : nonACount a w with _ | _ | _ | _ | k
        all_goals (try omega)
        simp
      exact iff_of_false hnotC hnotB
    · have hlt4 : nonACount a w < 4 := Nat.lt_succ_of_le hle
      interval_cases hcw : nonACount a w
      · obtain ⟨r, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hcw
        rw [cf.pure_mem_iff r]
        simp only [BalancedChart.memWord, nonACount_replicate_self]
        constructor
        · rintro rfl; rfl
        · intro h
          have hl := congrArg List.length h
          simpa using hl
      · obtain ⟨i, β, j, hβ, rfl⟩ := (nonACount_eq_one_iff a w).mp hcw
        let w := List.replicate i a ++ [β] ++ List.replicate j a
        have hm1 : bc.memWord w ↔ bc.C₁_cell i β j := by
          simp only [BalancedChart.memWord, w, nonACount_append, nonACount_replicate_self,
            nonACount_singleton_of_ne hβ, zero_add, add_zero]
          constructor
          · rintro ⟨i', β', j', hβ', heq, hcell⟩
            obtain ⟨hi, hβ_eq, htail⟩ := replicate_append_marker_inj hβ hβ' heq
            have hj := congrArg List.length htail
            simp at hj
            subst hi hβ_eq hj
            exact hcell
          · intro hcell
            exact ⟨i, β, j, hβ, rfl, hcell⟩
        rw [hm1]
        have hc1 := hC1_eq hβ i j
        have he1 := bc.eq_oneout_coeff (i := i) hβ j
        have hL_eq : (bc.P₁_row i β).sum (fun k => (X : ℤ[X]) ^ k) = cf.leftRowPoly β i := by
          ext k
          simp only [coeff_finset_sum_X_pow_bc, cf.leftRowPoly_coeff, hP1_iff hβ i k]
        have hT_eq : (if j ∈ bc.Q₀ then (if i ∈ bc.T β j then (1 : ℤ) else 0) else 0) =
            if j ∈ cf.Q₀ then (T_poly β j).coeff i else 0 := by
          by_cases hj : j ∈ cf.Q₀
          · rw [ite_eq_left hj, ite_eq_left hj, (hT_spec β j hβ hj).1, coeff_finset_sum_X_pow_bc]
          · rw [ite_eq_right hj, ite_eq_right hj]
        change w ∈ C ↔ bc.C₁_cell i β j
        have hmul_comm : (X - 1 : ℤ[X]) * cf.leftRowPoly β i * (bc.Q₀.sum fun q => (X : ℤ[X]) ^ q) =
            (X - 1) * Jp * cf.leftRowPoly β i := by
          dsimp [Jp, bc]
          ring
        rw [hL_eq, hT_eq, hmul_comm] at he1
        have heq_if : (if w ∈ C then (1 : ℤ) else 0) = if bc.C₁_cell i β j then 1 else 0 := by
          dsimp [w]
          exact hc1.trans he1.symm
        by_cases hwC : w ∈ C <;> by_cases hbc : bc.C₁_cell i β j
        · exact iff_of_true hwC hbc
        · exfalso; simp [hwC, hbc] at heq_if
        · exfalso; simp [hwC, hbc] at heq_if
        · exact iff_of_false hwC hbc
      · obtain ⟨i, β, k, γ, j, hβ, hγ, rfl⟩ := (nonACount_eq_two_iff a w).mp hcw
        let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
        have hm2 : bc.memWord w ↔ bc.C₂_cell i β k γ j := by
          simp only [BalancedChart.memWord, w, nonACount_append, nonACount_replicate_self,
            nonACount_singleton_of_ne hβ, nonACount_singleton_of_ne hγ, zero_add, add_zero]
          constructor
          · rintro ⟨i', β', k', γ', j', hβ', hγ', heq, hcell⟩
            have heq' : List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++ List.replicate j a) =
                List.replicate i' a ++ [β'] ++ (List.replicate k' a ++ [γ'] ++ List.replicate j' a) := by
              simpa [List.append_assoc] using heq
            obtain ⟨hi, hβ_eq, htail⟩ := replicate_append_marker_inj hβ hβ' heq'
            obtain ⟨hk_len, hγ_eq, hj_tail⟩ := replicate_append_marker_inj hγ hγ' htail
            have hj_len := congrArg List.length hj_tail
            simp only [List.length_replicate] at hj_len
            subst hi hβ_eq hk_len hγ_eq hj_len
            exact hcell
          · intro hcell
            exact ⟨i, β, k, γ, j, hβ, hγ, rfl, hcell⟩
        rw [hm2]
        have hgap := cf.eq_gap_balanced hd he hβ hγ i j
        have hL_eq : ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) = cf.leftRowPoly β i := by
          ext r; simp only [coeff_finset_sum_X_pow_bc, cf.leftRowPoly_coeff, hP1_iff hβ i r]
        have hM_eq : ((bc.Q₁_col γ j).sum fun m => (X : ℤ[X]) ^ m) = cf.rightColPoly γ j := by
          ext r; simp only [coeff_finset_sum_X_pow_bc, cf.rightColPoly_coeff, hQ1_iff hγ r j]
        obtain ⟨_, _, _, _, h1E⟩ := bc.eq_gap_poly hβ hγ (i := i) (j := j)
        have hE_eq : cf.gapRowPoly β γ i j =
            (if i ∈ bc.P₀ then (bc.Q₁_col γ j).sum fun m => (X : ℤ[X]) ^ m else 0) +
            (if j ∈ bc.Q₀ then (bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k else 0) +
            (X - 1) * ((bc.P₁_row i β).sum fun k => (X : ℤ[X]) ^ k) *
              ((bc.Q₁_col γ j).sum fun m => (X : ℤ[X]) ^ m) := by
          rw [hL_eq, hM_eq]; exact hgap
        have hc_iff : w ∈ C ↔ (cf.gapRowPoly β γ i j).coeff k = 1 := by
          rw [cf.gapRowPoly_coeff]
          dsimp [w]
          simp only [List.append_assoc, List.nil_append, List.cons_append]
          split_ifs with hwC <;> simp [hwC]
        rw [hc_iff, hE_eq, h1E k]
      · obtain ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl⟩ := (nonACount_eq_three_iff a w).mp hcw
        let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a
        have hm3 : bc.memWord w ↔ bc.C₃_cell i β k γ m δ j := by
          have hbw : nonACount a w = 3 := by simp [w, hβ, hγ, hδ]
          simp only [BalancedChart.memWord, hbw]
          constructor
          · rintro ⟨i', β', k', γ', m', δ', j', hβ', hγ', hδ', heq, hcell⟩
            have heq' : List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++
                  (List.replicate m a ++ [δ] ++ List.replicate j a)) =
                List.replicate i' a ++ [β'] ++ (List.replicate k' a ++ [γ'] ++
                  (List.replicate m' a ++ [δ'] ++ List.replicate j' a)) := by
              simpa [w, List.append_assoc] using heq
            obtain ⟨hi, hβ_eq, htail1⟩ := replicate_append_marker_inj hβ hβ' heq'
            obtain ⟨hk_len, hγ_eq, htail2⟩ := replicate_append_marker_inj hγ hγ' htail1
            obtain ⟨hm_len, hδ_eq, htail3⟩ := replicate_append_marker_inj hδ hδ' htail2
            have hj_len := congrArg List.length htail3
            simp only [List.length_replicate] at hj_len
            subst hi hβ_eq hk_len hγ_eq hm_len hδ_eq hj_len
            exact hcell
          · intro hcell
            exact ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl, hcell⟩
        rw [hm3]
        change w ∈ C ↔ k ∈ bc.P₁_row i β ∧ m ∈ bc.Q₁_col δ j
        rw [hP1_iff hβ i k, hQ1_iff hδ m j]
        exact cf.eq_C3_balanced_iff hd he hβ hγ hδ i k m j
  exact ⟨bc, rfl, rfl, rfl, hP1_iff, hQ1_iff, hmem_word⟩

/-- Main chart theorem (`lem:chart`): any balanced `CubicFactorization` (`nonADeg P ≤ 1`,
`nonADeg Q ≤ 1`) admits a `BalancedChart` representing either `C` (when right-anchored) or
`List.reverse '' C` (after word reversal). -/
theorem lem_chart (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1) :
    (∃ bc : BalancedChart A a, bc.order = cf.order ∧ bc.P₀ = cf.P₀ ∧ bc.Q₀ = cf.Q₀ ∧
      ∀ w : List A, w ∈ C ↔ bc.memWord w) ∨
    (∃ bc : BalancedChart A a, bc.order = cf.order ∧ bc.P₀ = cf.Q₀ ∧ bc.Q₀ = cf.P₀ ∧
      ∀ w : List A, w ∈ List.reverse '' C ↔ bc.memWord w) := by
  rcases cf.exists_rightAnchored hd he with hR | hL
  · obtain ⟨bc, hord, hP0, hQ0, _, _, hmem⟩ := lem_chart_of_rightAnchored cf hd he hR
    exact Or.inl ⟨bc, hord, hP0, hQ0, hmem⟩
  · have hd_rev : nonADeg a (FPS.char (cf.reverse.P : Set (List A))) ≤ 1 := by
      rw [cf.nonADeg_reverse_P]; exact he
    have he_rev : nonADeg a (FPS.char (cf.reverse.Q : Set (List A))) ≤ 1 := by
      rw [cf.nonADeg_reverse_Q]; exact hd
    obtain ⟨bc, hord, hP0, hQ0, _, _, hmem⟩ :=
      lem_chart_of_rightAnchored cf.reverse hd_rev he_rev hL
    exact Or.inr ⟨bc, hord, hP0, hQ0, hmem⟩

end BalancedChartForward

section WorkedChart

/-- The worked benchmark `{aabb, aabbb, bb}` from Section 4 of `sharp_cubic_code_completion`. -/
def workedChartSet : Set (List AB) :=
  {[AB.a, AB.a, AB.b, AB.b], [AB.a, AB.a, AB.b, AB.b, AB.b], [AB.b, AB.b]}

/-- Worked chart `{aabb, aabbb, bb}`: admits a cap-3 completion of order `3` (from
`P = {1, a, aa, aab}`, `Q = {1, b}`), has NO cap-3 completion of order `≤ 2`, and has NO
cap-2 completion. -/
theorem worked_chart_aabb_aabbb_bb :
    HasCapCompletionOrder AB.a 3 3 workedChartSet ∧
    (∀ n ≤ 2, ¬ HasCapCompletionOrder AB.a 3 n workedChartSet) ∧
    ¬ HasCapCompletion AB.a 2 workedChartSet := by
  have hpos : HasCapCompletionOrder AB.a 3 3 workedChartSet := by
    have hX : workedChartSet =
        {w | w ∈ [[AB.a, AB.a, AB.b, AB.b], [AB.a, AB.a, AB.b, AB.b, AB.b], [AB.b, AB.b]]} := by
      ext w
      simp [workedChartSet]
    rw [hX]
    refine verifyCapWitnessAB_sound AB.a 3 3
      [[AB.a, AB.a, AB.b, AB.b], [AB.a, AB.a, AB.b, AB.b, AB.b], [AB.b, AB.b]]
      [[], [AB.a], [AB.a, AB.a], [AB.a, AB.a, AB.b]]
      [[], [AB.b]]
      (by decide +kernel)
  have hneg : ∀ n ≤ 2, ¬ HasCapCompletionOrder AB.a 3 n workedChartSet := by
    intro n hn ⟨C, _, hCmax, hsub, _, hrep⟩
    have hbb : [AB.b, AB.b] ∈ C := hsub (by simp [workedChartSet])
    have haabb : [AB.a, AB.a, AB.b, AB.b] ∈ C := hsub (by simp [workedChartSet])
    interval_cases n
    · exact hCmax.isCode.ne_nil hrep rfl
    · have ha : [AB.a] ∈ C := by simpa using hrep
      have huniq := hCmax.isCode.unique
        (ws₁ := [[AB.a], [AB.a], [AB.b, AB.b]]) (ws₂ := [[AB.a, AB.a, AB.b, AB.b]])
        (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                        rcases hw with rfl | rfl | rfl <;> assumption)
        (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact haabb)
        (by decide)
      simp at huniq
    · have haa : [AB.a, AB.a] ∈ C := by simpa using hrep
      have huniq := hCmax.isCode.unique
        (ws₁ := [[AB.a, AB.a], [AB.b, AB.b]]) (ws₂ := [[AB.a, AB.a, AB.b, AB.b]])
        (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                        rcases hw with rfl | rfl <;> assumption)
        (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact haabb)
        (by decide)
      simp at huniq
  have hnot2 : ¬ HasCapCompletion AB.a 2 workedChartSet := by
    rintro ⟨C, _, _, hsub, hcap⟩
    have haabbb : [AB.a, AB.a, AB.b, AB.b, AB.b] ∈ C := hsub (by simp [workedChartSet])
    have hle := hcap _ haabbb
    simp at hle
  exact ⟨hpos, hneg, hnot2⟩

/-- Any `CubicFactorization` containing `{aabb, aabbb, bb}` must be balanced `(1, 1)`
(no unary-factor completion exists at cap 3, regardless of order). -/
theorem worked_chart_no_unary_cap3 {C : Set (List AB)}
    (cf : CubicFactorization AB AB.a C) (hsub : workedChartSet ⊆ C) :
    nonADeg AB.a (FPS.char (cf.P : Set (List AB))) = 1 ∧
    nonADeg AB.a (FPS.char (cf.Q : Set (List AB))) = 1 := by
  have hQ_ne0 : nonADeg AB.a (FPS.char (cf.Q : Set (List AB))) ≠ 0 := by
    intro hQ0
    let P_fps : FPS AB ℤ := FPS.char (cf.P : Set (List AB))
    let Q_fps : FPS AB ℤ := FPS.char (cf.Q : Set (List AB))
    have hQ_zero : ∀ v, nonACount AB.a v ≠ 0 → Q_fps.coeff v = 0 := fun v hv =>
      coeff_eq_zero_of_nonADeg_lt AB.a cf.isPoly_Q (by omega)
    have hQ1 : nonALayer AB.a Q_fps 1 = 0 := nonALayer_eq_zero_of_gt AB.a cf.isPoly_Q (by omega)
    have hQ2 : nonALayer AB.a Q_fps 2 = 0 := nonALayer_eq_zero_of_gt AB.a cf.isPoly_Q (by omega)
    -- `aabbb ∈ C` is in layer 3: `nonALayer 3 C = nonALayer P 2 * (α - [a]) * nonALayer Q 0`.
    have haabbb : [AB.a, AB.a, AB.b, AB.b, AB.b] ∈ C := hsub (by simp [workedChartSet])
    have hlay3 := cf.nonALayer_char_3
    change nonALayer AB.a (FPS.char C : FPS AB ℤ) 3 =
      nonALayer AB.a P_fps 1 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 1 +
      nonALayer AB.a P_fps 2 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 0 +
      nonALayer AB.a P_fps 0 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 2 at hlay3
    rw [hQ1, hQ2, mul_zero, mul_zero, zero_add, add_zero] at hlay3
    have hc3 := congrArg (fun F : FPS AB ℤ => F.coeff [AB.a, AB.a, AB.b, AB.b, AB.b]) hlay3
    rw [nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem haabbb] at hc3
    have haabb_P : [AB.a, AB.a, AB.b, AB.b] ∈ cf.P := by
      have hsum : (nonALayer AB.a P_fps 2 * (FPS.alpha AB - FPS.single [AB.a] 1) *
            nonALayer AB.a Q_fps 0).coeff [AB.a, AB.a, AB.b, AB.b, AB.b] =
          P_fps.coeff [AB.a, AB.a, AB.b, AB.b] := by
        -- Every split of `[a,a,b,b,b]` with `Q` at layer 0 forces `Q`-part `= []` (last char is `b`),
        -- leaving `[a,a,b,b] ++ [b]`!
        rw [mul_coeff, Fintype.sum_eq_single ⟨5, by decide⟩]
        · rw [show ([AB.a, AB.a, AB.b, AB.b, AB.b] : List AB).take 5 =
              [AB.a, AB.a, AB.b, AB.b, AB.b] by decide,
            show ([AB.a, AB.a, AB.b, AB.b, AB.b] : List AB).drop 5 = [] by decide,
            nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hQ0), mul_one,
            mul_sub, sub_coeff, FPS.mul_alpha_coeff, ite_eq_right (by decide),
            FPS.mul_single_coeff, ite_eq_right (by decide), sub_zero, nonALayer_coeff, ite_eq_left (by decide)]
          rw [show ([AB.a, AB.a, AB.b, AB.b, AB.b] : List AB).dropLast = [AB.a, AB.a, AB.b, AB.b] by decide]
        · intro p hp
          by_cases hQ : (nonALayer AB.a Q_fps 0).coeff ([AB.a, AB.a, AB.b, AB.b, AB.b].drop p) = 0
          · rw [hQ, mul_zero]
          · exfalso
            have hQ_b : nonACount AB.a ([AB.a, AB.a, AB.b, AB.b, AB.b].drop p) = 0 := by
              by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
            have hmem_b : AB.b ∉ [AB.a, AB.a, AB.b, AB.b, AB.b].drop p := fun hm =>
              absurd ((nonACount_eq_zero_iff_forall AB.a _).mp hQ_b AB.b hm) (by decide)
            have hp5 : p.val = 5 := by
              fin_cases p <;> simp at hmem_b ⊢
            apply hp; ext; exact hp5
      rw [hsum] at hc3
      by_contra hnot
      dsimp [P_fps] at hc3
      rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at hc3
      omega
    -- Now look at `aabb ∈ C` in layer 2: `C[aabb] = P[aab] - P[aabb] = P[aab] - 1`, impossible!
    have haabb_C : [AB.a, AB.a, AB.b, AB.b] ∈ C := hsub (by simp [workedChartSet])
    have hP3 : nonALayer AB.a P_fps 3 = 0 := by
      have hdeg := cf.deg_sum_le
      exact nonALayer_eq_zero_of_gt AB.a cf.isPoly_P (by omega)
    have hlay2 := cf.nonALayer_char_2
    change nonALayer AB.a (FPS.char C : FPS AB ℤ) 2 =
      nonALayer AB.a P_fps 1 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 0 +
      nonALayer AB.a P_fps 0 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 1 +
      nonALayer AB.a P_fps 1 * (FPS.single [AB.a] 1 - 1) * nonALayer AB.a Q_fps 1 +
      nonALayer AB.a P_fps 2 * (FPS.single [AB.a] 1 - 1) * nonALayer AB.a Q_fps 0 +
      nonALayer AB.a P_fps 0 * (FPS.single [AB.a] 1 - 1) * nonALayer AB.a Q_fps 2 at hlay2
    rw [hQ1, hQ2, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hlay2
    have hc2 := congrArg (fun F : FPS AB ℤ => F.coeff [AB.a, AB.a, AB.b, AB.b]) hlay2
    rw [nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem haabb_C, add_coeff] at hc2
    have ht1 : (nonALayer AB.a P_fps 1 * (FPS.alpha AB - FPS.single [AB.a] 1) *
        nonALayer AB.a Q_fps 0).coeff [AB.a, AB.a, AB.b, AB.b] =
        P_fps.coeff [AB.a, AB.a, AB.b] := by
      rw [mul_coeff, Fintype.sum_eq_single ⟨4, by decide⟩]
      · rw [show ([AB.a, AB.a, AB.b, AB.b] : List AB).take 4 =
            [AB.a, AB.a, AB.b, AB.b] by decide,
          show ([AB.a, AB.a, AB.b, AB.b] : List AB).drop 4 = [] by decide,
          nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hQ0), mul_one,
          mul_sub, sub_coeff, FPS.mul_alpha_coeff, ite_eq_right (by decide),
          FPS.mul_single_coeff, ite_eq_right (by decide), sub_zero, nonALayer_coeff, ite_eq_left (by decide)]
        rw [show ([AB.a, AB.a, AB.b, AB.b] : List AB).dropLast = [AB.a, AB.a, AB.b] by decide]
      · intro p hp
        by_cases hQ : (nonALayer AB.a Q_fps 0).coeff ([AB.a, AB.a, AB.b, AB.b].drop p) = 0
        · rw [hQ, mul_zero]
        · exfalso
          have hQ_b : nonACount AB.a ([AB.a, AB.a, AB.b, AB.b].drop p) = 0 := by
            by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
          have hmem_b : AB.b ∉ [AB.a, AB.a, AB.b, AB.b].drop p := fun hm =>
            absurd ((nonACount_eq_zero_iff_forall AB.a _).mp hQ_b AB.b hm) (by decide)
          have hp4 : p.val = 4 := by
            fin_cases p <;> simp at hmem_b ⊢
          apply hp; ext; exact hp4
    have ht2 : (nonALayer AB.a P_fps 2 * (FPS.single [AB.a] 1 - 1) *
        nonALayer AB.a Q_fps 0).coeff [AB.a, AB.a, AB.b, AB.b] = -1 := by
      rw [mul_coeff, Fintype.sum_eq_single ⟨4, by decide⟩]
      · rw [show ([AB.a, AB.a, AB.b, AB.b] : List AB).take 4 =
            [AB.a, AB.a, AB.b, AB.b] by decide,
          show ([AB.a, AB.a, AB.b, AB.b] : List AB).drop 4 = [] by decide,
          nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hQ0), mul_one,
          mul_sub, mul_one, sub_coeff, FPS.mul_single_coeff, ite_eq_right (by decide), zero_sub,
          nonALayer_coeff, ite_eq_left (by decide)]
        dsimp [P_fps]
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr haabb_P)]
      · intro p hp
        by_cases hQ : (nonALayer AB.a Q_fps 0).coeff ([AB.a, AB.a, AB.b, AB.b].drop p) = 0
        · rw [hQ, mul_zero]
        · exfalso
          have hQ_b : nonACount AB.a ([AB.a, AB.a, AB.b, AB.b].drop p) = 0 := by
            by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
          have hmem_b : AB.b ∉ [AB.a, AB.a, AB.b, AB.b].drop p := fun hm =>
            absurd ((nonACount_eq_zero_iff_forall AB.a _).mp hQ_b AB.b hm) (by decide)
          have hp4 : p.val = 4 := by
            fin_cases p <;> simp at hmem_b ⊢
          apply hp; ext; exact hp4
    rw [ht1, ht2] at hc2
    dsimp [P_fps] at hc2
    rw [FPS.char_coeff] at hc2
    split_ifs at hc2 <;> omega
  have hP_ne0 : nonADeg AB.a (FPS.char (cf.P : Set (List AB))) ≠ 0 := by
    intro hP0
    let cf_rev := cf.reverse
    have hQ'_zero : nonADeg AB.a (FPS.char (cf_rev.Q : Set (List AB))) = 0 := by
      rw [cf.nonADeg_reverse_Q]; exact hP0
    let P_fps : FPS AB ℤ := FPS.char (cf_rev.P : Set (List AB))
    let Q_fps : FPS AB ℤ := FPS.char (cf_rev.Q : Set (List AB))
    have hQ1 : nonALayer AB.a Q_fps 1 = 0 := nonALayer_eq_zero_of_gt AB.a cf_rev.isPoly_Q (by omega)
    have hQ2 : nonALayer AB.a Q_fps 2 = 0 := nonALayer_eq_zero_of_gt AB.a cf_rev.isPoly_Q (by omega)
    have hbbbaa : [AB.b, AB.b, AB.b, AB.a, AB.a] ∈ List.reverse '' C :=
      ⟨[AB.a, AB.a, AB.b, AB.b, AB.b], hsub (by simp [workedChartSet]), by decide⟩
    have hbb_C : [AB.b, AB.b] ∈ List.reverse '' C :=
      ⟨[AB.b, AB.b], hsub (by simp [workedChartSet]), by decide⟩
    have hlay3 := cf_rev.nonALayer_char_3
    change nonALayer AB.a (FPS.char (List.reverse '' C) : FPS AB ℤ) 3 =
      nonALayer AB.a P_fps 1 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 1 +
      nonALayer AB.a P_fps 2 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 0 +
      nonALayer AB.a P_fps 0 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 2 at hlay3
    rw [hQ1, hQ2, mul_zero, mul_zero, zero_add, add_zero] at hlay3
    have hc3 := congrArg (fun F : FPS AB ℤ => F.coeff [AB.b, AB.b, AB.b, AB.a, AB.a]) hlay3
    rw [nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem hbbbaa] at hc3
    have hbb_P : [AB.b, AB.b] ∈ cf_rev.P := by
      have hsum : (nonALayer AB.a P_fps 2 * (FPS.alpha AB - FPS.single [AB.a] 1) *
            nonALayer AB.a Q_fps 0).coeff [AB.b, AB.b, AB.b, AB.a, AB.a] =
          P_fps.coeff [AB.b, AB.b] * Q_fps.coeff [AB.a, AB.a] := by
        rw [mul_coeff, Fintype.sum_eq_single ⟨3, by decide⟩]
        · rw [show ([AB.b, AB.b, AB.b, AB.a, AB.a] : List AB).take 3 = [AB.b, AB.b, AB.b] by decide,
            show ([AB.b, AB.b, AB.b, AB.a, AB.a] : List AB).drop 3 = [AB.a, AB.a] by decide,
            nonALayer_coeff, ite_eq_left (by decide), mul_sub, sub_coeff,
            FPS.mul_alpha_coeff, ite_eq_right (by decide), FPS.mul_single_coeff, ite_eq_right (by decide),
            sub_zero, nonALayer_coeff, ite_eq_left (by decide)]
          rw [show ([AB.b, AB.b, AB.b] : List AB).dropLast = [AB.b, AB.b] by decide]
        · rintro ⟨pv, hpv⟩ hp
          have hpv_le : pv ≤ 5 := by simp at hpv; omega
          by_cases hQ : (nonALayer AB.a Q_fps 0).coeff ([AB.b, AB.b, AB.b, AB.a, AB.a].drop pv) = 0
          · rw [hQ, mul_zero]
          · have hQ_b : nonACount AB.a ([AB.b, AB.b, AB.b, AB.a, AB.a].drop pv) = 0 := by
              by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
            have hp_ge3 : 3 ≤ pv := by
              by_contra hlt
              interval_cases pv <;> exact absurd hQ_b (by decide)
            have hp_gt3 : 3 < pv := by
              rcases eq_or_lt_of_le hp_ge3 with rfl | h
              · exact absurd rfl hp
              · exact h
            refine mul_eq_zero_of_left ?_ _
            rw [mul_coeff]
            refine Finset.sum_eq_zero fun ⟨qv, hqv⟩ _ => ?_
            by_cases hP : (nonALayer AB.a P_fps 2).coeff (([AB.b, AB.b, AB.b, AB.a, AB.a].take pv).take qv) = 0
            · rw [hP, zero_mul]
            · have hP_b : nonACount AB.a (([AB.b, AB.b, AB.b, AB.a, AB.a].take pv).take qv) = 2 := by
                by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
              have hdrop_b : nonACount AB.a (([AB.b, AB.b, AB.b, AB.a, AB.a].take pv).drop qv) = 1 := by
                have h1 : nonACount AB.a (([AB.b, AB.b, AB.b, AB.a, AB.a].take pv).take qv) +
                    nonACount AB.a (([AB.b, AB.b, AB.b, AB.a, AB.a].take pv).drop qv) =
                    nonACount AB.a ([AB.b, AB.b, AB.b, AB.a, AB.a].take pv) := by
                  rw [← nonACount_append, List.take_append_drop]
                have h2 : nonACount AB.a ([AB.b, AB.b, AB.b, AB.a, AB.a].take pv) = 3 := by
                  rcases (by omega : pv = 4 ∨ pv = 5) with rfl | rfl <;> decide
                omega
              have hlen_ge2 : (([AB.b, AB.b, AB.b, AB.a, AB.a].take pv).drop qv).length ≠ 1 := by
                have hqv_le : qv ≤ pv := by
                  have hle_pv : pv ≤ ([AB.b, AB.b, AB.b, AB.a, AB.a] : List AB).length := by
                    simp; exact hpv_le
                  rw [List.length_take_of_le hle_pv] at hqv
                  omega
                rcases (by omega : pv = 4 ∨ pv = 5) with rfl | rfl <;>
                  interval_cases qv <;> first | exact absurd hdrop_b (by decide) | decide
              refine mul_eq_zero_of_right _ ?_
              rw [sub_coeff, FPS.alpha_coeff, ite_eq_right hlen_ge2,
                FPS.single_coeff_of_ne (fun h => hlen_ge2 (by rw [h]; simp)), sub_zero]
      rw [hsum] at hc3
      dsimp [P_fps, Q_fps] at hc3
      rw [FPS.char_coeff, FPS.char_coeff] at hc3
      split_ifs at hc3 with h1 h2
      · exact h1
      all_goals (simp at hc3)
    have hlay2 := cf_rev.nonALayer_char_2
    change nonALayer AB.a (FPS.char (List.reverse '' C) : FPS AB ℤ) 2 =
      nonALayer AB.a P_fps 1 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 0 +
      nonALayer AB.a P_fps 0 * (FPS.alpha AB - FPS.single [AB.a] 1) * nonALayer AB.a Q_fps 1 +
      nonALayer AB.a P_fps 1 * (FPS.single [AB.a] 1 - 1) * nonALayer AB.a Q_fps 1 +
      nonALayer AB.a P_fps 2 * (FPS.single [AB.a] 1 - 1) * nonALayer AB.a Q_fps 0 +
      nonALayer AB.a P_fps 0 * (FPS.single [AB.a] 1 - 1) * nonALayer AB.a Q_fps 2 at hlay2
    rw [hQ1, hQ2, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hlay2
    have hc2 := congrArg (fun F : FPS AB ℤ => F.coeff [AB.b, AB.b]) hlay2
    rw [nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem hbb_C, add_coeff] at hc2
    have ht1 : (nonALayer AB.a P_fps 1 * (FPS.alpha AB - FPS.single [AB.a] 1) *
        nonALayer AB.a Q_fps 0).coeff [AB.b, AB.b] = P_fps.coeff [AB.b] := by
      rw [mul_coeff, Fintype.sum_eq_single ⟨2, by decide⟩]
      · rw [show ([AB.b, AB.b] : List AB).take 2 = [AB.b, AB.b] by decide,
          show ([AB.b, AB.b] : List AB).drop 2 = [] by decide,
          nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem (Finset.mem_coe.mpr cf_rev.hQ0), mul_one,
          mul_sub, sub_coeff, FPS.mul_alpha_coeff, ite_eq_right (by decide),
          FPS.mul_single_coeff, ite_eq_right (by decide), sub_zero, nonALayer_coeff, ite_eq_left (by decide)]
        rw [show ([AB.b, AB.b] : List AB).dropLast = [AB.b] by decide]
      · intro p hp
        by_cases hQ : (nonALayer AB.a Q_fps 0).coeff ([AB.b, AB.b].drop p) = 0
        · rw [hQ, mul_zero]
        · exfalso
          have hQ_b : nonACount AB.a ([AB.b, AB.b].drop p) = 0 := by
            by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
          fin_cases p <;> first | exact absurd hQ_b (by decide) | exact absurd rfl hp
    have ht2 : (nonALayer AB.a P_fps 2 * (FPS.single [AB.a] 1 - 1) *
        nonALayer AB.a Q_fps 0).coeff [AB.b, AB.b] = -1 := by
      rw [mul_coeff, Fintype.sum_eq_single ⟨2, by decide⟩]
      · rw [show ([AB.b, AB.b] : List AB).take 2 = [AB.b, AB.b] by decide,
          show ([AB.b, AB.b] : List AB).drop 2 = [] by decide,
          nonALayer_coeff, ite_eq_left (by decide), FPS.char_coeff_mem (Finset.mem_coe.mpr cf_rev.hQ0), mul_one,
          mul_sub, mul_one, sub_coeff, FPS.mul_single_coeff, ite_eq_right (by decide), zero_sub,
          nonALayer_coeff, ite_eq_left (by decide)]
        dsimp [P_fps]
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hbb_P)]
      · intro p hp
        by_cases hQ : (nonALayer AB.a Q_fps 0).coeff ([AB.b, AB.b].drop p) = 0
        · rw [hQ, mul_zero]
        · exfalso
          have hQ_b : nonACount AB.a ([AB.b, AB.b].drop p) = 0 := by
            by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
          fin_cases p <;> first | exact absurd hQ_b (by decide) | exact absurd rfl hp
    rw [ht1, ht2] at hc2
    dsimp [P_fps] at hc2
    rw [FPS.char_coeff] at hc2
    split_ifs at hc2 <;> omega
  have hdeg := cf.deg_sum_le
  omega

end WorkedChart

end SharpCubicCodeCompletion

