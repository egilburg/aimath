module

public import ReutenauerFactorization.FPS

@[expose] public section

/-!
# Polynomial Division and Principal Left Annihilator for `FPS`

This module proves:
1. `FPS.left_annihilator_mod_poly_principal`: for any `E : FPS A K` over a field `K`
   with at least one nonzero polynomial `f` such that `f * E` is a polynomial, the
   left ideal `{ f : FPS A K | f.IsPoly ∧ (f * E).IsPoly }` is principal, generated
   on the right by a polynomial `g₀` with `g₀.coeff [] = 1`.
2. `FPS.deg_one_left_factor_split`: if `(1 - FPS.alpha A) * S = R * g₀` for polynomials
   `S, R, g₀` with `g₀ ≠ 0`, then either `(1 - FPS.alpha A)` left-divides `g₀` or `g₀`
   right-divides `S`.
3. `FPS.factor_one_sub_char_over_field`: factorization of `1 - FPS.char C` over `ℚ`
   from a rational identity `S * (FPS.char C).star * P + T = (d : ℚ) • FPS.char Set.univ`.
-/

set_option autoImplicit false

namespace ReutenauerFactorization

namespace FPS

theorem left_annihilator_mod_poly_principal
    {A K : Type*} [Fintype A] [Field K] (E : FPS A K)
    (hne : ∃ f : FPS A K, f.IsPoly ∧ (f * E).IsPoly ∧ f ≠ 0) :
    ∃ g₀ : FPS A K, g₀.IsPoly ∧ (g₀ * E).IsPoly ∧ g₀.coeff [] = 1 ∧
      ∀ f : FPS A K, f.IsPoly → (f * E).IsPoly →
        ∃ q : FPS A K, q.IsPoly ∧ f = q * g₀ := by
  classical
  have hex : ∃ n : ℕ, ∃ f : FPS A K, f.IsPoly ∧ (f * E).IsPoly ∧ f ≠ 0 ∧ deg f = n := by
    rcases hne with ⟨f, hfp, hfEp, hfne⟩
    exact ⟨deg f, f, hfp, hfEp, hfne, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨g, hgp, hgEp, hgne, hgdeg⟩ := Nat.find_spec hex
  have hg_min : ∀ f : FPS A K, f.IsPoly → (f * E).IsPoly → f ≠ 0 → deg g ≤ deg f := by
    intro f hfp hfEp hfne
    rw [hgdeg]
    exact Nat.find_min' hex ⟨f, hfp, hfEp, hfne, rfl⟩
  have hg_nil_ne : g.coeff [] ≠ 0 := by
    intro h0
    obtain ⟨a, ha_ne⟩ := exists_leftShift_ne_zero h0 hgne
    have hap : (leftShift a g).IsPoly := hgp.leftShift a
    have haEp : (leftShift a g * E).IsPoly := by
      rw [← leftShift_mul_of_nil_zero a h0 E]
      exact hgEp.leftShift a
    have hlt : deg (leftShift a g) < deg g := deg_leftShift_lt hgp h0 hgne a
    have hle : deg g ≤ deg (leftShift a g) := hg_min (leftShift a g) hap haEp ha_ne
    omega
  let g₀ : FPS A K := (g.coeff [])⁻¹ • g
  have hg0p : g₀.IsPoly := hgp.smul _
  have hg0Ep : (g₀ * E).IsPoly := by
    change (((g.coeff [])⁻¹ • g) * E).IsPoly
    rw [smul_mul_assoc]
    exact hgEp.smul _
  have hg0_nil : g₀.coeff [] = 1 := by
    simp [g₀, inv_mul_cancel₀ hg_nil_ne]
  have hg0_ne : g₀ ≠ 0 := by
    intro h0
    have := congrArg (fun F : FPS A K => F.coeff []) h0
    simp [hg0_nil] at this
  have hg0_deg : deg g₀ = deg g := by
    apply le_antisymm
    · exact deg_smul_le _ hgp
    · exact hg_min g₀ hg0p hg0Ep hg0_ne
  have hg0_min : ∀ f : FPS A K, f.IsPoly → (f * E).IsPoly → f ≠ 0 → deg g₀ ≤ deg f := by
    rw [hg0_deg]
    exact hg_min
  have hdiv : ∀ n : ℕ, ∀ f : FPS A K, f.IsPoly → (f * E).IsPoly → deg f ≤ n →
      ∃ q : FPS A K, q.IsPoly ∧ f = q * g₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f hfp hfEp hfdeg
      by_cases hf0 : f = 0
      · subst hf0
        exact ⟨0, isPoly_zero, by simp⟩
      · have hle : deg g₀ ≤ deg f := hg0_min f hfp hfEp hf0
        let h : FPS A K := f - f.coeff [] • g₀
        have hhp : h.IsPoly := hfp.sub (hg0p.smul _)
        have hhEp : (h * E).IsPoly := by
          change ((f - f.coeff [] • g₀) * E).IsPoly
          rw [sub_mul, smul_mul_assoc]
          exact hfEp.sub (hg0Ep.smul _)
        have hh0 : h.coeff [] = 0 := by
          simp [h, hg0_nil]
        have hhdeg : deg h ≤ n := by
          calc
            deg h ≤ max (deg f) (deg (f.coeff [] • g₀)) := deg_sub_le hfp (hg0p.smul _)
            _ ≤ max (deg f) (deg g₀) := max_le_max_left _ (deg_smul_le _ hg0p)
            _ ≤ n := max_le hfdeg (hle.trans hfdeg)
        by_cases hh_zero : h = 0
        · have hf_eq : f = f.coeff [] • g₀ := sub_eq_zero.mp hh_zero
          refine ⟨const (f.coeff []), isPoly_const _, ?_⟩
          rw [const_mul]
          exact hf_eq
        · have h_shift : ∀ a : A, ∃ qa : FPS A K, qa.IsPoly ∧ leftShift a h = qa * g₀ := by
            intro a
            have hlt : deg (leftShift a h) < deg h := deg_leftShift_lt hhp hh0 hh_zero a
            have hlt_n : deg (leftShift a h) < n := lt_of_lt_of_le hlt hhdeg
            have haEp : (leftShift a h * E).IsPoly := by
              rw [← leftShift_mul_of_nil_zero a hh0 E]
              exact hhEp.leftShift a
            exact ih (deg (leftShift a h)) hlt_n (leftShift a h) (hhp.leftShift a) haEp le_rfl
          choose q hqp hqeq using h_shift
          let q_sum : FPS A K := ∑ a : A, single [a] 1 * q a
          have hqsum_p : q_sum.IsPoly :=
            isPoly_sum Finset.univ fun a _ => (isPoly_single [a] 1).mul (hqp a)
          have hh_eq : h = q_sum * g₀ := by
            calc
              h = ∑ a : A, single [a] 1 * leftShift a h := eq_sum_single_mul_leftShift hh0
              _ = ∑ a : A, single [a] 1 * (q a * g₀) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hqeq a]
              _ = ∑ a : A, (single [a] 1 * q a) * g₀ := by
                refine Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
              _ = q_sum * g₀ := (Finset.sum_mul Finset.univ (fun a => single [a] 1 * q a) g₀).symm
          refine ⟨const (f.coeff []) + q_sum, (isPoly_const _).add hqsum_p, ?_⟩
          have hf_split : f = f.coeff [] • g₀ + h := by
            simp [h]
          rw [add_mul, const_mul, ← hh_eq, ← hf_split]
  refine ⟨g₀, hg0p, hg0Ep, hg0_nil, fun f hfp hfEp => hdiv (deg f) f hfp hfEp le_rfl⟩

theorem deg_one_left_factor_split
    {A K : Type*} [Fintype A] [Nonempty A] [Field K]
    {S R g₀ : FPS A K} (hSp : S.IsPoly) (hRp : R.IsPoly) (hg0p : g₀.IsPoly) (hg0_ne : g₀ ≠ 0)
    (heq : (1 - alpha A) * S = R * g₀) :
    ∃ q : FPS A K, q.IsPoly ∧ (g₀ = (1 - alpha A) * q ∨ S = q * g₀) := by
  have hmain : ∀ m : ℕ, ∀ S R : FPS A K, S.IsPoly → R.IsPoly → deg R ≤ m →
      (1 - alpha A) * S = R * g₀ →
      ∃ q : FPS A K, q.IsPoly ∧ (g₀ = (1 - alpha A) * q ∨ S = q * g₀) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S R hSp hRp hRm heq
      have h1a_p : (1 - alpha A : FPS A K).IsPoly := isPoly_one.sub isPoly_alpha
      have h1a_ne : (1 - alpha A : FPS A K) ≠ 0 := by
        intro h0
        have := congrArg (fun F : FPS A K => F.coeff []) h0
        simp at this
      by_cases hR0 : R = 0
      · rw [hR0, zero_mul] at heq
        have hS0 : S = 0 := by
          by_contra hSne
          exact mul_ne_zero h1a_p hSp h1a_ne hSne heq
        exact ⟨0, isPoly_zero, Or.inr (by simp [hS0])⟩
      · by_cases hk0 : deg R = 0
        · have hRc : R = const (R.coeff []) := eq_const_of_deg_zero hRp hk0
          have hc_ne : R.coeff [] ≠ 0 := by
            intro hc
            apply hR0
            rw [hRc, hc, const_zero]
          have hmul_eq : (1 - alpha A) * S = R.coeff [] • g₀ := by
            calc
              (1 - alpha A) * S = R * g₀ := heq
              _ = const (R.coeff []) * g₀ := congrArg (· * g₀) hRc
              _ = R.coeff [] • g₀ := const_mul _ _
          refine ⟨(R.coeff [])⁻¹ • S, hSp.smul _, Or.inl ?_⟩
          calc
            g₀ = (R.coeff [])⁻¹ • (R.coeff [] • g₀) := by
              rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
            _ = (R.coeff [])⁻¹ • ((1 - alpha A) * S) := by rw [hmul_eq]
            _ = (1 - alpha A) * ((R.coeff [])⁻¹ • S) := (mul_smul_comm _ _ _).symm
        · set k : ℕ := deg R
          have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hkm : k ≤ m := hRm
          have hRg0_ne : R * g₀ ≠ 0 := mul_ne_zero hRp hg0p hR0 hg0_ne
          have hS_ne : S ≠ 0 := by
            intro hS0
            rw [hS0, mul_zero] at heq
            exact hRg0_ne heq.symm
          have hdeg_mul : deg ((1 - alpha A) * S) = deg (R * g₀) := congrArg deg heq
          rw [deg_mul h1a_p hSp h1a_ne hS_ne, deg_mul hRp hg0p hR0 hg0_ne,
            deg_one_sub_alpha] at hdeg_mul
          have hdegS : deg S = (k - 1) + deg g₀ := by omega
          let R_a : A → FPS A K := fun a => leftShift a (lead R)
          have hRap : ∀ a : A, (R_a a).IsPoly := fun a => hRp.lead.leftShift a
          have hRa_len : ∀ a : A, ∀ u : List A, (R_a a).coeff u ≠ 0 → u.length = k - 1 := by
            intro a u hu
            dsimp only [R_a] at hu
            rw [leftShift_coeff, lead_coeff] at hu
            split_ifs at hu with hlen
            · simp only [List.length_cons] at hlen
              omega
            · exact absurd rfl hu
          have hleadg0_len : ∀ u : List A, (lead g₀).coeff u ≠ 0 → u.length = deg g₀ := by
            intro u hu
            rw [lead_coeff] at hu
            split_ifs at hu with hlen
            · exact hlen
            · exact absurd rfl hu
          have hcoeff_1aS : ∀ a : A, ∀ v : List A, v.length = (k - 1) + deg g₀ →
              ((1 - alpha A) * S).coeff (a :: v) = -S.coeff v := by
            intro a v hv
            rw [sub_mul, one_mul, sub_coeff, alpha_mul_coeff_cons]
            have hv_gt : deg S < (a :: v).length := by
              simp only [List.length_cons]
              omega
            rw [coeff_eq_zero_of_deg_lt hSp hv_gt, zero_sub]
          have hcoeff_Rg0 : ∀ a : A, ∀ v : List A, v.length = (k - 1) + deg g₀ →
              (R * g₀).coeff (a :: v) = (R_a a * lead g₀).coeff v := by
            intro a v hv
            have hlen_av : (a :: v).length = k + deg g₀ := by
              simp only [List.length_cons]
              omega
            let idx1 : Fin ((a :: v).length + 1) := ⟨k, by omega⟩
            have hsum1 : (R * g₀).coeff (a :: v) =
                R.coeff ((a :: v).take idx1) * g₀.coeff ((a :: v).drop idx1) := by
              rw [mul_coeff]
              refine Finset.sum_eq_single idx1 (fun i _ hi => ?_)
                (fun h => absurd (Finset.mem_univ _) h)
              have hne : i.val ≠ k := fun h => hi (Fin.ext h)
              have hi_le : i.val ≤ (a :: v).length := Nat.lt_succ_iff.mp i.isLt
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hdrop_lt : deg g₀ < ((a :: v).drop i).length := by
                  rw [List.length_drop]
                  omega
                rw [coeff_eq_zero_of_deg_lt hg0p hdrop_lt, mul_zero]
              · have htake_lt : k < ((a :: v).take i).length := by
                  rw [List.length_take_of_le hi_le]
                  exact hgt
                rw [coeff_eq_zero_of_deg_lt hRp htake_lt, zero_mul]
            let idx2 : Fin (v.length + 1) := ⟨k - 1, by omega⟩
            have hsum2 : (R_a a * lead g₀).coeff v =
                (R_a a).coeff (v.take idx2) * (lead g₀).coeff (v.drop idx2) := by
              rw [mul_coeff]
              refine Finset.sum_eq_single idx2 (fun j _ hj => ?_)
                (fun h => absurd (Finset.mem_univ _) h)
              have hne : j.val ≠ k - 1 := fun h => hj (Fin.ext h)
              have hj_le : j.val ≤ v.length := Nat.lt_succ_iff.mp j.isLt
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hdrop_ne : (v.drop j).length ≠ deg g₀ := by
                  rw [List.length_drop]
                  omega
                have hlg0 : (lead g₀).coeff (v.drop j) = 0 := by
                  by_contra h0
                  exact hdrop_ne (hleadg0_len _ h0)
                rw [hlg0, mul_zero]
              · have htake_ne : (v.take j).length ≠ k - 1 := by
                  rw [List.length_take_of_le hj_le]
                  omega
                have hRa0 : (R_a a).coeff (v.take j) = 0 := by
                  by_contra h0
                  exact htake_ne (hRa_len a _ h0)
                rw [hRa0, zero_mul]
            rw [hsum1, hsum2]
            have htake_eq : (a :: v).take idx1 = a :: v.take idx2 := by
              have hk_succ : k = (k - 1) + 1 := by omega
              change (a :: v).take k = a :: v.take (k - 1)
              conv_lhs => rw [hk_succ]
              rfl
            have hdrop_eq : (a :: v).drop idx1 = v.drop idx2 := by
              have hk_succ : k = (k - 1) + 1 := by omega
              change (a :: v).drop k = v.drop (k - 1)
              conv_lhs => rw [hk_succ]
              rfl
            have hlen_take : (a :: v.take idx2).length = k := by
              simp only [List.length_cons, List.length_take]
              change min (k - 1) v.length + 1 = k
              omega
            have hlen_drop : (v.drop idx2).length = deg g₀ := by
              rw [List.length_drop]
              change v.length - (k - 1) = deg g₀
              omega
            have hR_eq : (R_a a).coeff (v.take idx2) = R.coeff ((a :: v).take idx1) := by
              rw [htake_eq]
              dsimp only [R_a]
              rw [leftShift_coeff, lead_coeff, ite_eq_left hlen_take]
            have hg0_eq : (lead g₀).coeff (v.drop idx2) = g₀.coeff ((a :: v).drop idx1) := by
              rw [hdrop_eq, lead_coeff, ite_eq_left hlen_drop]
            rw [hR_eq, hg0_eq]
          obtain ⟨a₀⟩ := ‹Nonempty A›
          have ha_eq : ∀ a : A, R_a a = R_a a₀ := by
            intro a
            have hmul0 : (R_a a - R_a a₀) * lead g₀ = 0 := by
              ext v
              rw [zero_coeff]
              by_cases hv : v.length = (k - 1) + deg g₀
              · rw [sub_mul, sub_coeff, ← hcoeff_Rg0 a v hv, ← hcoeff_Rg0 a₀ v hv,
                  ← heq, hcoeff_1aS a v hv, hcoeff_1aS a₀ v hv, sub_self]
              · rw [mul_coeff]
                refine Finset.sum_eq_zero fun j _ => ?_
                have hj_le : j.val ≤ v.length := Nat.lt_succ_iff.mp j.isLt
                by_cases htake_len : (v.take j).length = k - 1
                · have hdrop_ne : (v.drop j).length ≠ deg g₀ := by
                    rw [List.length_take_of_le hj_le] at htake_len
                    rw [List.length_drop]
                    omega
                  have hlg0 : (lead g₀).coeff (v.drop j) = 0 := by
                    by_contra h0
                    exact hdrop_ne (hleadg0_len _ h0)
                  rw [hlg0, mul_zero]
                · have hRa_0 : (R_a a).coeff (v.take j) = 0 := by
                    by_contra h0
                    exact htake_len (hRa_len a _ h0)
                  have hRa0_0 : (R_a a₀).coeff (v.take j) = 0 := by
                    by_contra h0
                    exact htake_len (hRa_len a₀ _ h0)
                  rw [sub_coeff, hRa_0, hRa0_0, sub_zero, zero_mul]
            have hdiff0 : R_a a - R_a a₀ = 0 := by
              by_contra hne
              exact mul_ne_zero ((hRap a).sub (hRap a₀)) hg0p.lead hne (lead_ne_zero hg0p hg0_ne) hmul0
            exact sub_eq_zero.mp hdiff0
          let q₀ : FPS A K := -R_a a₀
          have hq0p : q₀.IsPoly := (hRap a₀).neg
          have hq0_deg : deg q₀ ≤ k - 1 := by
            refine deg_le_of_forall_coeff_eq_zero fun u hu => ?_
            dsimp only [q₀]
            rw [neg_coeff]
            have h0 : (R_a a₀).coeff u = 0 := by
              by_contra hne
              have := hRa_len a₀ u hne
              omega
            simp [h0]
          have hleadR : lead R = -(alpha A * q₀) := by
            ext w
            cases w with
            | nil =>
              have hk_ne : (0 : ℕ) ≠ k := by omega
              simp [lead_coeff, k, hk_ne]
            | cons a v =>
              have h1 : (lead R).coeff (a :: v) = (R_a a).coeff v := rfl
              rw [h1, ha_eq a, neg_coeff, alpha_mul_coeff_cons]
              simp [q₀]
          let R' : FPS A K := R - (1 - alpha A) * q₀
          have hR'p : R'.IsPoly := hRp.sub (h1a_p.mul hq0p)
          have hR'_eq : R' = (R - lead R) - q₀ := by
            dsimp [R']
            rw [sub_mul, one_mul, hleadR]
            abel
          have hR'_deg : deg R' < k := by
            rw [hR'_eq]
            have h1 : deg (R - lead R) < k := deg_sub_lead_lt hRp hk
            have h2 : deg q₀ < k := lt_of_le_of_lt hq0_deg (by omega)
            exact lt_of_le_of_lt (deg_sub_le (hRp.sub hRp.lead) hq0p) (max_lt h1 h2)
          have hS'p : (S - q₀ * g₀).IsPoly := hSp.sub (hq0p.mul hg0p)
          have heq' : (1 - alpha A) * (S - q₀ * g₀) = R' * g₀ := by
            rw [mul_sub, heq, ← mul_assoc, ← sub_mul]
          obtain ⟨q, hqp, h_or⟩ :=
            ih (deg R') (lt_of_lt_of_le hR'_deg hkm) (S - q₀ * g₀) R' hS'p hR'p le_rfl heq'
          rcases h_or with hg0_eq | hS'_eq
          · exact ⟨q, hqp, Or.inl hg0_eq⟩
          · refine ⟨q + q₀, hqp.add hq0p, Or.inr ?_⟩
            rw [add_mul, ← hS'_eq]
            abel
  exact hmain (deg R) S R hSp hRp le_rfl heq

theorem factor_one_sub_char_over_field
    {A : Type*} [Fintype A] [Nonempty A] {C : Set (List A)} (hCfin : C.Finite) (hC0 : [] ∉ C)
    {S P T : FPS A ℚ} (hSp : S.IsPoly) (hPp : P.IsPoly) (hTp : T.IsPoly)
    {d : ℕ} (hd : 1 ≤ d)
    (hid : S * FPS.star (FPS.char C) * P + T = (d : ℚ) • FPS.char (Set.univ : Set (List A))) :
    ∃ P₁ Q₁ : FPS A ℚ, P₁.IsPoly ∧ Q₁.IsPoly ∧ P₁.coeff [] = 1 ∧ Q₁.coeff [] = 1 ∧
      1 - FPS.char C = P₁ * (1 - FPS.alpha A) * Q₁ := by
  let E : FPS A ℚ := star (char C) * P
  have hC_nil : (char C : FPS A ℚ).coeff [] = 0 := char_coeff_not_mem hC0
  have h1CE : (1 - char C) * E = P := by
    dsimp [E]
    rw [← mul_assoc, one_sub_mul_star hC_nil, one_mul]
  have h1CEp : ((1 - char C) * E).IsPoly := by
    rw [h1CE]
    exact hPp
  have h1C_ne : (1 - char C : FPS A ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun F : FPS A ℚ => F.coeff []) h0
    simp [hC_nil] at this
  have h1C_poly : (1 - char C : FPS A ℚ).IsPoly :=
    isPoly_one.sub (isPoly_char_of_finite hCfin)
  have hSE : S * E = (d : ℚ) • char (Set.univ : Set (List A)) - T := by
    dsimp [E]
    rw [← mul_assoc]
    exact eq_sub_of_add_eq hid
  have h1aSE : ((1 - alpha A) * S) * E = (d : ℚ) • (1 : FPS A ℚ) - (1 - alpha A) * T := by
    rw [mul_assoc, hSE, mul_sub, mul_smul_comm, one_sub_alpha_mul_char_univ]
  have h1aSEp : (((1 - alpha A) * S) * E).IsPoly := by
    rw [h1aSE]
    exact (isPoly_one.smul _).sub ((isPoly_one.sub isPoly_alpha).mul hTp)
  have h1aSp : ((1 - alpha A) * S).IsPoly := (isPoly_one.sub isPoly_alpha).mul hSp
  obtain ⟨g₀, hg0p, hg0Ep, hg0_nil, hprin⟩ :=
    left_annihilator_mod_poly_principal E ⟨1 - char C, h1C_poly, h1CEp, h1C_ne⟩
  have hg0_ne : g₀ ≠ 0 := by
    intro h0
    have := congrArg (fun F : FPS A ℚ => F.coeff []) h0
    simp [hg0_nil] at this
  obtain ⟨P₁, hP1p, h1C_eq⟩ := hprin (1 - char C) h1C_poly h1CEp
  obtain ⟨R, hRp, h1aS_eq⟩ := hprin ((1 - alpha A) * S) h1aSp h1aSEp
  obtain ⟨Q₁, hQ1p, hsplit⟩ := deg_one_left_factor_split hSp hRp hg0p hg0_ne h1aS_eq
  have hg0_eq : g₀ = (1 - alpha A) * Q₁ := by
    rcases hsplit with h_left | hS_eq
    · exact h_left
    · exfalso
      have hSEp : (S * E).IsPoly := by
        rw [hS_eq, mul_assoc]
        exact hQ1p.mul hg0Ep
      have hSEp' : (S * (char C).star * P).IsPoly := by
        simpa [E, mul_assoc] using hSEp
      have hchar_univ_poly : ((d : ℚ) • (char (Set.univ : Set (List A)) : FPS A ℚ)).IsPoly := by
        rw [← hid]
        exact hSEp'.add hTp
      let N : ℕ := deg ((d : ℚ) • (char (Set.univ : Set (List A)) : FPS A ℚ)) + 1
      obtain ⟨a₀⟩ := ‹Nonempty A›
      let w : List A := List.replicate N a₀
      have hw_gt : deg ((d : ℚ) • (char (Set.univ : Set (List A)) : FPS A ℚ)) < w.length := by
        simp [w, N]
      have hzero := coeff_eq_zero_of_deg_lt hchar_univ_poly hw_gt
      have hd_val : ((d : ℚ) • (char (Set.univ : Set (List A)) : FPS A ℚ)).coeff w = (d : ℚ) := by
        rw [smul_coeff, char_coeff_mem (Set.mem_univ w), mul_one]
      rw [hd_val] at hzero
      have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
      linarith
  have h1C_prod : 1 - char C = P₁ * (1 - alpha A) * Q₁ := by
    rw [h1C_eq, hg0_eq, mul_assoc]
  have hnil_prod : P₁.coeff [] * Q₁.coeff [] = 1 := by
    have hcoeff := congrArg (fun F : FPS A ℚ => F.coeff []) h1C_prod
    have h1 : (1 - char C : FPS A ℚ).coeff [] = 1 := by simp [hC_nil]
    have h2 : (P₁ * (1 - alpha A) * Q₁).coeff [] = P₁.coeff [] * Q₁.coeff [] := by
      rw [mul_coeff_nil, mul_coeff_nil, sub_coeff, one_coeff_nil, alpha_coeff_nil, sub_zero, mul_one]
    rw [h1, h2] at hcoeff
    exact hcoeff.symm
  have hP1_ne : P₁.coeff [] ≠ 0 := by
    intro h0
    simp [h0] at hnil_prod
  have hQ1_ne : Q₁.coeff [] ≠ 0 := by
    intro h0
    simp [h0] at hnil_prod
  refine ⟨(P₁.coeff [])⁻¹ • P₁, (Q₁.coeff [])⁻¹ • Q₁, hP1p.smul _, hQ1p.smul _, ?_, ?_, ?_⟩
  · simp [inv_mul_cancel₀ hP1_ne]
  · simp [inv_mul_cancel₀ hQ1_ne]
  · have hscale : ((P₁.coeff [])⁻¹ • P₁) * (1 - alpha A) * ((Q₁.coeff [])⁻¹ • Q₁) =
        ((P₁.coeff [])⁻¹ * (Q₁.coeff [])⁻¹) • (P₁ * (1 - alpha A) * Q₁) := by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hinv : (P₁.coeff [])⁻¹ * (Q₁.coeff [])⁻¹ = 1 := by
      rw [← mul_inv, hnil_prod, inv_one]
    rw [hscale, hinv, one_smul, h1C_prod]

end FPS

end ReutenauerFactorization
