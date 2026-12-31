module

public import FiniteGroupRankConjecture.LowerBound
public import FiniteGroupRankConjecture.BinaryTemplate
public import FiniteGroupRankConjecture.FieldFamily
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Section 8: The best coefficients

For every fixed `k ≥ 3`, the infinite family of binary bifix codes over two copies of a
finite field produces arbitrarily large degrees `d = 2q` with `n - d = 2` (and hence
`(n - 1) / d = 1 + 1 / d → 1`). Combined with the uniform lower bound (§2) and the
rank-2 sharpness family (`n - d = 1`, §3), this determines the exact best additive and
multiplicative coefficients:

- For every `k ≥ 3`: `b(k) ≤ 2` is necessary and `b(k) = 2` holds universally;
  `f(k) ≤ 1` is necessary and `f(k) = 1` holds universally.
- For `k = 2`: `b(2) ≤ 1` is necessary and `b(2) = 1` holds universally;
  `f(2) ≤ 1` is necessary and `f(2) = 1` holds universally.
-/

namespace FiniteGroupRankConjecture

/-- Infinite family of binary bifix codes of exact rank `k ≥ 3` with arbitrarily large
degree `d` and `n = d + 2`. -/
theorem infinite_family_all_ranks_thm (k : ℕ) (hk : 3 ≤ k) :
    ∀ M : ℕ, ∃ (X : Finset (List (Fin 2))) (d : ℕ),
      M ≤ d ∧ X.card = d + 2 ∧
      IsBifixCode (X : Set (List (Fin 2))) ∧
      HasSyntacticGroupRank (X : Set (List (Fin 2))) d k := by
  intro M
  let h := 2 * k - 2
  let m := max (4 * h) M
  have hm_ge1 : 1 ≤ m := by omega
  have hpow_ge : ∀ n : ℕ, n ≤ 2 ^ n := fun n => le_of_lt n.lt_two_pow_self
  have ht_ge : 4 * h ≤ 2 ^ m := le_trans (le_max_left _ _) (hpow_ge m)
  obtain ⟨X, F, _, _, K, _, hcard, hbifix, _, _, _,
    Q, hfinQ, A, e, H, htrim, he, hdeg, hHeq, htrans, _, _, hrank⟩ :=
    projective_line_field_family_thm k m hk hm_ge1 ht_ge
  let d := 2 * (2 ^ m) ^ h
  have hd_ge_M : M ≤ d := by
    have h1 : 2 ^ m ≤ (2 ^ m) ^ h := Nat.le_self_pow (by omega) (2 ^ m)
    have h2 : M ≤ 2 ^ m := le_trans (le_max_right _ _) (hpow_ge m)
    omega
  refine ⟨X, d, hd_ge_M, hcard, hbifix, ?_⟩
  exact ⟨Q, hfinQ, A, e, H, htrim, he, hdeg, by
    have : 0 < (2 ^ m) ^ h := pow_pos (pow_pos (by omega) m) h
    omega, hHeq, htrans, hrank⟩

/-- Best coefficients corollary (§8): exact optimal additive and multiplicative constants
for `k = 2` and every `k ≥ 3`, plus `(n - 1) / d → 1` along arbitrarily large degrees. -/
theorem best_coefficients_corollary_thm :
    (∀ k : ℕ, 3 ≤ k →
      AdditiveBoundHolds k 2 ∧
      (∀ b : ℤ, AdditiveBoundHolds k b → b ≤ 2) ∧
      MultiplicativeBoundHolds k 1 ∧
      (∀ f : ℝ, MultiplicativeBoundHolds k f → f ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
        ∃ (X : Finset (List (Fin 2))) (d : ℕ),
          M ≤ d ∧ X.card = d + 2 ∧
          IsBifixCode (X : Set (List (Fin 2))) ∧
          HasSyntacticGroupRank (X : Set (List (Fin 2))) d k ∧
          ((X.card : ℝ) - 1) / (d : ℝ) = 1 + 1 / (d : ℝ) ∧
          ((X.card : ℝ) - 1) / (d : ℝ) < 1 + ε)) ∧
    (AdditiveBoundHolds 2 1 ∧
      (∀ b : ℤ, AdditiveBoundHolds 2 b → b ≤ 1) ∧
      MultiplicativeBoundHolds 2 1 ∧
      (∀ f : ℝ, MultiplicativeBoundHolds 2 f → f ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
        ∃ (X : Finset (List (Fin 2))) (d : ℕ),
          M ≤ d ∧ X.card = d + 1 ∧
          IsBifixCode (X : Set (List (Fin 2))) ∧
          HasSyntacticGroupRank (X : Set (List (Fin 2))) d 2 ∧
          ((X.card : ℝ) - 1) / (d : ℝ) = 1)) := by
  constructor
  · intro k hk
    have hadd2 : AdditiveBoundHolds k 2 := fun α X d hne hbif hrank => by
      have h := (uniform_lower_bound_of_rank X hne hbif.1 d k hrank).2.2.2 hk
      omega
    have hadd_opt : ∀ b : ℤ, AdditiveBoundHolds k b → b ≤ 2 := fun b hb => by
      obtain ⟨X, d, _, hcard, hbif, hrank⟩ := infinite_family_all_ranks_thm k hk 1
      have hne : X.Nonempty := Finset.card_pos.mp (by omega)
      have h := hb (Fin 2) X d hne hbif hrank
      omega
    have hmul1 : MultiplicativeBoundHolds k 1 := fun α X d hne hbif hrank => by
      have h := (uniform_lower_bound_of_rank X hne hbif.1 d k hrank).2.2.2 hk
      have : (d : ℝ) + 2 ≤ (X.card : ℝ) := by exact_mod_cast h
      linarith
    have hmul_opt : ∀ f : ℝ, MultiplicativeBoundHolds k f → f ≤ 1 := fun f hf => by
      by_contra hgt
      push Not at hgt
      have hpos_eps : 0 < f - 1 := by linarith
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (f - 1))
      obtain ⟨X, d, hdM, hcard, hbif, hrank⟩ := infinite_family_all_ranks_thm k hk (max M 1)
      have hne : X.Nonempty := Finset.card_pos.mp (by omega)
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hbd := hf (Fin 2) X d hne hbif hrank
      have hcard_r : (X.card : ℝ) = (d : ℝ) + 2 := by exact_mod_cast hcard
      have hd_gt : 1 / (f - 1) < (d : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast (le_trans (le_max_left _ _) hdM))
      have h1 : 1 < (d : ℝ) * (f - 1) := by
        have := (div_lt_iff₀ hpos_eps).mp hd_gt
        linarith
      linarith
    have hlim : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
        ∃ (X : Finset (List (Fin 2))) (d : ℕ),
          M ≤ d ∧ X.card = d + 2 ∧
          IsBifixCode (X : Set (List (Fin 2))) ∧
          HasSyntacticGroupRank (X : Set (List (Fin 2))) d k ∧
          ((X.card : ℝ) - 1) / (d : ℝ) = 1 + 1 / (d : ℝ) ∧
          ((X.card : ℝ) - 1) / (d : ℝ) < 1 + ε := fun ε hε M => by
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      obtain ⟨X, d, hd, hcard, hbif, hrank⟩ := infinite_family_all_ranks_thm k hk (max M (max K 1))
      have hdM : M ≤ d := le_trans (le_max_left _ _) hd
      have hdK : K ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
      have hd1 : 1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hratio : ((X.card : ℝ) - 1) / (d : ℝ) = 1 + 1 / (d : ℝ) := by
        have hcard_r : (X.card : ℝ) = (d : ℝ) + 2 := by exact_mod_cast hcard
        rw [hcard_r]; field_simp; ring
      have hlt : 1 / (d : ℝ) < ε := by
        have hd_gt : 1 / ε < (d : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hdK)
        rw [div_lt_iff₀ hd_pos]
        have := (div_lt_iff₀ hε).mp hd_gt
        linarith
      exact ⟨X, d, hdM, hcard, hbif, hrank, hratio, by rw [hratio]; linarith⟩
    exact ⟨hadd2, hadd_opt, hmul1, hmul_opt, hlim⟩
  · have hadd1 : AdditiveBoundHolds 2 1 := fun α X d hne hbif hrank => by
      have h := (uniform_lower_bound_of_rank X hne hbif.1 d 2 hrank).2.2.1 rfl
      omega
    have hadd_opt : ∀ b : ℤ, AdditiveBoundHolds 2 b → b ≤ 1 := fun b hb => by
      obtain ⟨hcard, hbif, hrank, _⟩ := rank2_sharpness 3 (by omega)
      have hne : (rank2Code 3).Nonempty := Finset.card_pos.mp (by omega)
      have h := hb (Fin 2) (rank2Code 3) 3 hne hbif hrank
      omega
    have hmul1 : MultiplicativeBoundHolds 2 1 := fun α X d hne hbif hrank => by
      have h := (uniform_lower_bound_of_rank X hne hbif.1 d 2 hrank).2.2.1 rfl
      have : (d : ℝ) + 1 ≤ (X.card : ℝ) := by exact_mod_cast h
      linarith
    have hmul_opt : ∀ f : ℝ, MultiplicativeBoundHolds 2 f → f ≤ 1 := fun f hf => by
      obtain ⟨hcard, hbif, hrank, _⟩ := rank2_sharpness 3 (by omega)
      have hne : (rank2Code 3).Nonempty := Finset.card_pos.mp (by omega)
      have h := hf (Fin 2) (rank2Code 3) 3 hne hbif hrank
      have hcard_r : ((rank2Code 3).card : ℝ) = 4 := by exact_mod_cast hcard
      push_cast at h; linarith
    have hlim : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
        ∃ (X : Finset (List (Fin 2))) (d : ℕ),
          M ≤ d ∧ X.card = d + 1 ∧
          IsBifixCode (X : Set (List (Fin 2))) ∧
          HasSyntacticGroupRank (X : Set (List (Fin 2))) d 2 ∧
          ((X.card : ℝ) - 1) / (d : ℝ) = 1 := fun _ _ M => by
      let d := max M 3
      have : NeZero d := ⟨by omega⟩
      obtain ⟨hcard, hbif, hrank, _⟩ := rank2_sharpness d (le_max_right _ _)
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      refine ⟨rank2Code d, d, le_max_left _ _, hcard, hbif, hrank, ?_⟩
      have hcard_r : ((rank2Code d).card : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hcard
      rw [hcard_r]; field_simp; ring
    exact ⟨hadd1, hadd_opt, hmul1, hmul_opt, hlim⟩

end FiniteGroupRankConjecture
