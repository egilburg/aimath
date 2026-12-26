module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.CubicStructure
public import SharpCubicCodeCompletion.UnarySolver

/-!
# Polynomial Witness Run-Length Cutoff (`prop:runs`, `prop_runs_unary`)

This module formalizes Section 6 (`sec:delay`) of `sharp_cubic_code_completion`:
1. `prop_runs_unary`: every cap-2 finite maximal completion of pure-`a` order `n` compresses
   to a cap-2 finite maximal completion of the same order `n` preserving `X` with
   `maxARun a w ≤ heightBound a X + n` for all `w ∈ C`.
2. `prop_runs`: every cap-3 finite maximal completion of pure-`a` order `n` compresses
   to a cap-3 finite maximal completion of the same order `n` preserving `X` with
   `maxARun a w ≤ 2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1` for all `w ∈ C`.
3. `prop_runs_card_bound`: finite-set & word-length corollary `w.length ≤ 4 * R + 3`
   for `Cap3Hardness`.
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization
open ShorAndStrongTriangle

section RunAndLengthHelpers

private lemma maxARun_append_le {A : Type*} [DecidableEq A] (a : A) (u v : List A) :
    maxARun a (u ++ v) ≤ maxARun a u + maxARun a v := by
  rw [maxARun_le_iff]
  rintro k ⟨p, s, hps⟩
  rcases le_or_gt (p.length + k) u.length with h1 | h1
  · have hinf : List.replicate k a <:+: u := by
      refine ⟨p, u.drop (p.length + k), ?_⟩
      have ht := congrArg (List.take (p.length + k)) hps
      have hl : (p ++ List.replicate k a ++ s).take (p.length + k) = p ++ List.replicate k a := by
        rw [List.append_assoc]
        have hlen : (p ++ List.replicate k a).length = p.length + k := by simp
        rw [← hlen, ← List.append_assoc]
        exact List.take_left
      have hr : (u ++ v).take (p.length + k) = u.take (p.length + k) :=
        List.take_append_of_le_length h1
      rw [hl, hr] at ht
      rw [ht, List.take_append_drop]
    have hk := le_maxARun_of_replicate_isInfix hinf
    omega
  · rcases le_or_gt u.length p.length with h2 | h2
    · have hinf : List.replicate k a <:+: v := by
        refine ⟨p.drop u.length, s, ?_⟩
        have hd := congrArg (List.drop u.length) hps
        have hl : (p ++ List.replicate k a ++ s).drop u.length =
            p.drop u.length ++ List.replicate k a ++ s := by
          rw [List.append_assoc, List.drop_append_of_le_length h2, List.append_assoc]
        have hr : (u ++ v).drop u.length = v := by simp
        rw [hl, hr] at hd
        exact hd
      have hk := le_maxARun_of_replicate_isInfix hinf
      omega
    · set t := u.length - p.length
      have ht_le : t ≤ k := by omega
      have hpu : p.length ≤ u.length := by omega
      have hu_inf : List.replicate t a <:+: u := by
        refine ⟨p, [], ?_⟩
        have htake := congrArg (List.take u.length) hps
        have hr : (u ++ v).take u.length = u := by simp
        have hl : (p ++ List.replicate k a ++ s).take u.length = p ++ List.replicate t a := by
          rw [List.take_append_of_le_length (by simp; omega), List.take_append,
            List.take_of_length_le hpu, List.take_replicate, Nat.min_eq_left ht_le]
        rw [hl, hr] at htake
        simpa using htake
      have hv_inf : List.replicate (k - t) a <:+: v := by
        refine ⟨[], s, ?_⟩
        have hdrop := congrArg (List.drop u.length) hps
        have hr : (u ++ v).drop u.length = v := by simp
        have hl : (p ++ List.replicate k a ++ s).drop u.length = List.replicate (k - t) a ++ s := by
          rw [List.append_assoc, List.drop_append, List.drop_of_length_le hpu,
            List.nil_append, List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
        rw [hl, hr] at hdrop
        simpa using hdrop
      have hk1 := le_maxARun_of_replicate_isInfix hu_inf
      have hk2 := le_maxARun_of_replicate_isInfix hv_inf
      omega

private lemma maxARun_append_singleton_append_le {A : Type*} [DecidableEq A]
    (a c : A) (u v : List A) :
    maxARun a (u ++ [c] ++ v) ≤ maxARun a u + 1 + maxARun a v := by
  have h1 := maxARun_append_le a (u ++ [c]) v
  have h2 := maxARun_append_le a u [c]
  have h3 : maxARun a [c] ≤ 1 := by simpa using maxARun_le_length a [c]
  omega

private lemma length_buildWordFromRuns {A : Type*} (a : A) (rs : List ℕ) (bs : List A)
    (hlen : rs.length = bs.length + 1) :
    (buildWordFromRuns a rs bs).length = rs.sum + bs.length := by
  induction bs generalizing rs with
  | nil =>
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      cases rs' with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [buildWordFromRuns_cons, List.length_append, List.length_replicate,
        List.length_cons, ih rs' hlen, List.sum_cons, List.length_cons]
      omega

private lemma list_sum_le_length_mul {L : List ℕ} {M : ℕ} (h : ∀ r ∈ L, r ≤ M) :
    L.sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    omega

theorem length_le_of_nonACount_le {A : Type*} [DecidableEq A] (a : A) {w : List A} {k : ℕ}
    (hk : nonACount a w ≤ k) :
    w.length ≤ (k + 1) * maxARun a w + k := by
  have hbuild := buildWordFromRuns_wordRuns a w
  have hlen1 := wordRuns_length a w
  have hlen2 := wordRuns_snd_length a w
  have hlen_w := congrArg List.length hbuild
  rw [length_buildWordFromRuns a _ _ hlen1] at hlen_w
  have hsum : (wordRuns a w).1.sum ≤ (wordRuns a w).1.length * maxARun a w :=
    list_sum_le_length_mul fun r hr => mem_wordRuns_le_maxARun hr
  have h1 : (wordRuns a w).2.length ≤ k := by omega
  have h2 : (wordRuns a w).1.length ≤ k + 1 := by omega
  nlinarith

end RunAndLengthHelpers

section PolynomialAndFPSHelpers

private noncomputable def evalPowFPS {A : Type*} [DecidableEq A] (a : A) :
    Polynomial ℤ →+* FPS A ℤ :=
  (Polynomial.aeval (FPS.single [a] (1 : ℤ))).toRingHom

private lemma evalPowFPS_X_pow {A : Type*} [DecidableEq A] (a : A) (k : ℕ) :
    evalPowFPS a ((Polynomial.X : Polynomial ℤ) ^ k) = FPS.single (List.replicate k a) (1 : ℤ) := by
  simp only [evalPowFPS, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, FPS.single_mul_single, one_mul, List.replicate_succ]
    rfl

private lemma evalPowFPS_finsetSum {A : Type*} [DecidableEq A] (a : A) (S : Finset ℕ) :
    evalPowFPS a (S.sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) =
      ∑ k ∈ S, FPS.single (List.replicate k a) (1 : ℤ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => evalPowFPS_X_pow a k

private lemma evalPowFPS_X_sub_one {A : Type*} [DecidableEq A] (a : A) :
    evalPowFPS a ((Polynomial.X : Polynomial ℤ) - 1) = FPS.single [a] (1 : ℤ) - 1 := by
  simp [evalPowFPS]

private lemma evalPowFPS_coeff_replicate {A : Type*} [DecidableEq A] (a : A)
    (f : Polynomial ℤ) (k : ℕ) :
    (evalPowFPS a f).coeff (List.replicate k a) = f.coeff k := by
  have hf_sum : f = ∑ d ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (f.coeff d) * (Polynomial.X : Polynomial ℤ) ^ d :=
    Polynomial.as_sum_range_C_mul_X_pow f
  conv_lhs => rw [hf_sum, map_sum]
  rw [sum_coeff]
  have hterm : ∀ d, (evalPowFPS a (Polynomial.C (f.coeff d) * (Polynomial.X : Polynomial ℤ) ^ d)).coeff
      (List.replicate k a) = if d = k then f.coeff d else 0 := by
    intro d
    rw [map_mul, evalPowFPS_X_pow]
    have hC : evalPowFPS a (Polynomial.C (f.coeff d)) = algebraMap ℤ (FPS A ℤ) (f.coeff d) := by
      simp [evalPowFPS]
    rw [hC, ← Algebra.smul_def, smul_coeff, FPS.single_coeff]
    by_cases hdk : d = k
    · subst hdk; simp
    · have hne : List.replicate k a ≠ List.replicate d a := fun h => by
        have := congrArg List.length h
        simp only [List.length_replicate] at this
        exact hdk this.symm
      simp [hdk, hne]
  simp_rw [hterm]
  by_cases hk : k < f.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro d _ hdk; simp [hdk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
    intro d hd
    rw [Finset.mem_range] at hd
    rw [ite_eq_right (by omega)]

private lemma evalPowFPS_coeff_non_pure {A : Type*} [DecidableEq A] (a : A) (f : Polynomial ℤ)
    {w : List A} (hw : nonACount a w ≠ 0) :
    (evalPowFPS a f).coeff w = 0 := by
  have hf_sum : f = ∑ d ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (f.coeff d) * (Polynomial.X : Polynomial ℤ) ^ d :=
    Polynomial.as_sum_range_C_mul_X_pow f
  rw [hf_sum, map_sum, sum_coeff]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [map_mul, evalPowFPS_X_pow]
  have hC : evalPowFPS a (Polynomial.C (f.coeff d)) = algebraMap ℤ (FPS A ℤ) (f.coeff d) := by
    simp [evalPowFPS]
  rw [hC, ← Algebra.smul_def, smul_coeff, FPS.single_coeff, ite_eq_right]
  · simp
  · intro heq; rw [heq, nonACount_replicate_self] at hw; exact hw rfl

private lemma coeff_finset_sum_X_pow_run (S : Finset ℕ) (t : ℕ) :
    (S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i).coeff t = if t ∈ S then 1 else 0 := by
  classical
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm (a := t)]
  rw [Finset.sum_ite_eq']

private lemma coeff_mul_X_pow_sum_run (I J : Finset ℕ) (t : ℕ) :
    ((I.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
      (J.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff t =
      (((I ×ˢ J).filter fun p : ℕ × ℕ => p.1 + p.2 = t).card : ℤ) := by
  classical
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [← Finset.sum_product', Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 + p.2 = t
  · simp [h]
  · simp [h, Ne.symm h]

private lemma fps_char_finset_eq_sum_run {A : Type*} (S : Finset (List A)) :
    (FPS.char (S : Set (List A)) : FPS A ℤ) = ∑ w ∈ S, FPS.single w (1 : ℤ) := by
  ext u
  rw [sum_coeff]
  classical
  simp only [FPS.char_coeff, Finset.mem_coe, FPS.single_coeff, eq_comm (a := u)]
  rw [Finset.sum_ite_eq']

private lemma word1_inj_run {A : Type*} [DecidableEq A] {a : A}
    {i₁ i₂ y₁ y₂ : ℕ} {β₁ β₂ : A} (hβ₁ : β₁ ≠ a) (hβ₂ : β₂ ≠ a)
    (heq : List.replicate i₁ a ++ [β₁] ++ List.replicate y₁ a =
           List.replicate i₂ a ++ [β₂] ++ List.replicate y₂ a) :
    i₁ = i₂ ∧ β₁ = β₂ ∧ y₁ = y₂ := by
  have hwr := congrArg (wordRuns a) heq
  have hb1 : List.replicate i₁ a ++ [β₁] ++ List.replicate y₁ a = buildWordFromRuns a [i₁, y₁] [β₁] := by
    simp [List.append_assoc]
  have hb2 : List.replicate i₂ a ++ [β₂] ++ List.replicate y₂ a = buildWordFromRuns a [i₂, y₂] [β₂] := by
    simp [List.append_assoc]
  rw [hb1, hb2,
    wordRuns_buildWordFromRuns a [i₁, y₁] [β₁] rfl (by simp [hβ₁]),
    wordRuns_buildWordFromRuns a [i₂, y₂] [β₂] rfl (by simp [hβ₂])] at hwr
  cases hwr
  exact ⟨rfl, rfl, rfl⟩

private lemma word2_inj_run {A : Type*} [DecidableEq A] {a : A}
    {i₁ i₂ k₁ k₂ q₁ q₂ : ℕ} {β₁ β₂ γ₁ γ₂ : A}
    (hβ₁ : β₁ ≠ a) (hβ₂ : β₂ ≠ a) (hγ₁ : γ₁ ≠ a) (hγ₂ : γ₂ ≠ a)
    (heq : List.replicate i₁ a ++ [β₁] ++ List.replicate k₁ a ++ [γ₁] ++ List.replicate q₁ a =
           List.replicate i₂ a ++ [β₂] ++ List.replicate k₂ a ++ [γ₂] ++ List.replicate q₂ a) :
    i₁ = i₂ ∧ β₁ = β₂ ∧ k₁ = k₂ ∧ γ₁ = γ₂ ∧ q₁ = q₂ := by
  have hwr := congrArg (wordRuns a) heq
  have hb1 : List.replicate i₁ a ++ [β₁] ++ List.replicate k₁ a ++ [γ₁] ++ List.replicate q₁ a =
      buildWordFromRuns a [i₁, k₁, q₁] [β₁, γ₁] := by simp [List.append_assoc]
  have hb2 : List.replicate i₂ a ++ [β₂] ++ List.replicate k₂ a ++ [γ₂] ++ List.replicate q₂ a =
      buildWordFromRuns a [i₂, k₂, q₂] [β₂, γ₂] := by simp [List.append_assoc]
  rw [hb1, hb2,
    wordRuns_buildWordFromRuns a [i₁, k₁, q₁] [β₁, γ₁] rfl (by simp [hβ₁, hγ₁]),
    wordRuns_buildWordFromRuns a [i₂, k₂, q₂] [β₂, γ₂] rfl (by simp [hβ₂, hγ₂])] at hwr
  cases hwr
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma word3_inj_run {A : Type*} [DecidableEq A] {a : A}
    {i₁ i₂ k₁ k₂ m₁ m₂ q₁ q₂ : ℕ} {β₁ β₂ γ₁ γ₂ δ₁ δ₂ : A}
    (hβ₁ : β₁ ≠ a) (hβ₂ : β₂ ≠ a) (hγ₁ : γ₁ ≠ a) (hγ₂ : γ₂ ≠ a)
    (hδ₁ : δ₁ ≠ a) (hδ₂ : δ₂ ≠ a)
    (heq : List.replicate i₁ a ++ [β₁] ++ List.replicate k₁ a ++ [γ₁] ++
             List.replicate m₁ a ++ [δ₁] ++ List.replicate q₁ a =
           List.replicate i₂ a ++ [β₂] ++ List.replicate k₂ a ++ [γ₂] ++
             List.replicate m₂ a ++ [δ₂] ++ List.replicate q₂ a) :
    i₁ = i₂ ∧ β₁ = β₂ ∧ k₁ = k₂ ∧ γ₁ = γ₂ ∧ m₁ = m₂ ∧ δ₁ = δ₂ ∧ q₁ = q₂ := by
  have hwr := congrArg (wordRuns a) heq
  have hb1 : List.replicate i₁ a ++ [β₁] ++ List.replicate k₁ a ++ [γ₁] ++
        List.replicate m₁ a ++ [δ₁] ++ List.replicate q₁ a =
      buildWordFromRuns a [i₁, k₁, m₁, q₁] [β₁, γ₁, δ₁] := by simp [List.append_assoc]
  have hb2 : List.replicate i₂ a ++ [β₂] ++ List.replicate k₂ a ++ [γ₂] ++
        List.replicate m₂ a ++ [δ₂] ++ List.replicate q₂ a =
      buildWordFromRuns a [i₂, k₂, m₂, q₂] [β₂, γ₂, δ₂] := by simp [List.append_assoc]
  rw [hb1, hb2,
    wordRuns_buildWordFromRuns a [i₁, k₁, m₁, q₁] [β₁, γ₁, δ₁] rfl (by simp [hβ₁, hγ₁, hδ₁]),
    wordRuns_buildWordFromRuns a [i₂, k₂, m₂, q₂] [β₂, γ₂, δ₂] rfl (by simp [hβ₂, hγ₂, hδ₂])] at hwr
  cases hwr
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma fps_alpha_sub_one_decomp_run {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    (FPS.alpha A : FPS A ℤ) - 1 =
      (FPS.single [a] (1 : ℤ) - 1) +
        ∑ γ ∈ Finset.univ.erase a, FPS.single [γ] (1 : ℤ) := by
  ext w
  simp only [sub_coeff, FPS.alpha_coeff, one_coeff, add_coeff, sum_coeff, FPS.single_coeff]
  cases w with
  | nil => simp
  | cons c cs =>
    cases cs with
    | nil =>
      by_cases hca : c = a
      · subst hca
        rw [Finset.sum_eq_zero (fun γ hγ => by simp [Ne.symm (Finset.mem_erase.mp hγ).1])]
        simp
      · rw [Finset.sum_eq_single c (fun γ _ hne => by simp [Ne.symm hne])
          (fun hnot => absurd (Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩) hnot)]
        simp [hca]
    | cons d ds =>
      rw [Finset.sum_eq_zero (fun γ _ => by simp)]
      simp

private lemma exists_unique_split_nonACount_run {A : Type*} [DecidableEq A] (a : A)
    {u v : List A} {β : A} (hβ : β ≠ a) :
    ∀ x y z : List A, x ++ y ++ z = u ++ [β] ++ v →
      nonACount a x = nonACount a u → y.length = 1 → nonACount a y = 1 →
      x = u ∧ y = [β] ∧ z = v := by
  intro x y z hxyz hnx hy_len hny
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hy_len
  have hca : c ≠ a := by
    intro h; subst h; simp at hny
  have hx_le : x.length ≤ u.length := by
    by_contra hgt
    have hu1 : u.length + 1 ≤ x.length := by omega
    have htake := congrArg (List.take (u.length + 1)) hxyz
    have hl : (x ++ [c] ++ z).take (u.length + 1) = x.take (u.length + 1) := by
      rw [List.append_assoc, List.take_append_of_le_length hu1]
    have hr : (u ++ [β] ++ v).take (u.length + 1) = u ++ [β] := by
      have hlen : (u ++ [β]).length = u.length + 1 := by simp
      rw [← hlen, List.take_left]
    rw [hl, hr] at htake
    have hc1 := congrArg (nonACount a) htake
    have hc2 : nonACount a (x.take (u.length + 1)) ≤ nonACount a x := by
      have hsp := nonACount_append a (x.take (u.length + 1)) (x.drop (u.length + 1))
      rw [List.take_append_drop] at hsp
      omega
    simp only [nonACount_append, nonACount_singleton_of_ne hβ] at hc1
    omega
  have hu_le : u.length ≤ x.length := by
    by_contra hgt
    have hx1 : x.length + 1 ≤ u.length := by omega
    have htake := congrArg (List.take (x.length + 1)) hxyz
    have hl : (x ++ [c] ++ z).take (x.length + 1) = x ++ [c] := by
      have hlen : (x ++ [c]).length = x.length + 1 := by simp
      rw [← hlen, List.take_left]
    have hr : (u ++ [β] ++ v).take (x.length + 1) = u.take (x.length + 1) := by
      rw [List.append_assoc, List.take_append_of_le_length hx1]
    rw [hl, hr] at htake
    have hc1 := congrArg (nonACount a) htake
    have hc2 : nonACount a (u.take (x.length + 1)) ≤ nonACount a u := by
      have hsp := nonACount_append a (u.take (x.length + 1)) (u.drop (x.length + 1))
      rw [List.take_append_drop] at hsp
      omega
    simp only [nonACount_append, nonACount_singleton_of_ne hca] at hc1
    omega
  have hlen_eq : x.length = u.length := by omega
  have hx_eq : x = u := by
    have htake := congrArg (List.take u.length) hxyz
    have hl : (x ++ [c] ++ z).take u.length = x := by
      rw [List.append_assoc, ← hlen_eq, List.take_left]
    have hr : (u ++ [β] ++ v).take u.length = u := by
      rw [List.append_assoc, List.take_left]
    rw [hl, hr] at htake
    exact htake
  subst hx_eq
  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append, List.cons.injEq] at hxyz
  exact ⟨rfl, congrArg (fun t => [t]) hxyz.1, hxyz.2⟩

private lemma nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (P Q : FPS A ℤ) {u v : List A} {β : A} (hβ : β ≠ a)
    (d e : ℕ) (hu : nonACount a u = d) (hv : nonACount a v = e) :
    (nonALayer a P d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q e).coeff (u ++ [β] ++ v) =
      P.coeff u * Q.coeff v := by
  let w := u ++ [β] ++ v
  change (nonALayer a P d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q e).coeff w =
    P.coeff u * Q.coeff v
  rw [mul_coeff]
  have hu1_lt : u.length + 1 < w.length + 1 := by dsimp [w]; simp
  rw [Finset.sum_eq_single ⟨u.length + 1, hu1_lt⟩]
  · have htake : w.take (u.length + 1) = u ++ [β] := by
      dsimp [w]
      have hlen : (u ++ [β]).length = u.length + 1 := by simp
      rw [← hlen, List.take_left]
    have hdrop : w.drop (u.length + 1) = v := by
      dsimp [w]
      have hlen : (u ++ [β]).length = u.length + 1 := by simp
      rw [← hlen, List.drop_left]
    dsimp only
    rw [htake, hdrop, nonALayer_coeff, ite_eq_left hv]
    congr 1
    rw [mul_coeff]
    have hu_lt : u.length < (u ++ [β]).length + 1 := by simp
    rw [Finset.sum_eq_single ⟨u.length, hu_lt⟩]
    · have htake2 : (u ++ [β]).take u.length = u := by simp
      have hdrop2 : (u ++ [β]).drop u.length = [β] := by simp
      dsimp only
      rw [htake2, hdrop2, nonALayer_coeff, ite_eq_left hu, sub_coeff, FPS.alpha_coeff,
        FPS.single_coeff]
      simp [hβ]
    · intro j _ hjne
      have hjne' : (j : ℕ) ≠ u.length := fun h => hjne (Fin.ext h)
      have hj_lt : (j : ℕ) < (u ++ [β]).length + 1 := j.isLt
      have hj_le : (j : ℕ) ≤ u.length + 1 := by
        simp only [List.length_append, List.length_singleton] at hj_lt
        omega
      have hdrop_len : ((u ++ [β]).drop (j : ℕ)).length = u.length + 1 - (j : ℕ) := by simp
      by_cases hlen1 : ((u ++ [β]).drop (j : ℕ)).length = 1
      · have : (j : ℕ) = u.length := by omega
        exact absurd this hjne'
      · have hne_a : (u ++ [β]).drop (j : ℕ) ≠ [a] := fun h => hlen1 (by rw [h]; simp)
        rw [sub_coeff, FPS.alpha_coeff, ite_eq_right hlen1, FPS.single_coeff_of_ne hne_a, sub_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro i _ hine
    have hine' : (i : ℕ) ≠ u.length + 1 := fun h => hine (Fin.ext h)
    have hi_le : (i : ℕ) ≤ w.length := Nat.lt_succ_iff.mp i.isLt
    by_cases hQd : (nonALayer a Q e).coeff (w.drop (i : ℕ)) = 0
    · rw [hQd, mul_zero]
    · have hde : nonACount a (w.drop (i : ℕ)) = e := by
        by_contra hne; apply hQd; rw [nonALayer_coeff, ite_eq_right hne]
      refine mul_eq_zero_of_left ?_ _
      rw [mul_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hPd : (nonALayer a P d).coeff ((w.take (i : ℕ)).take (j : ℕ)) = 0
      · rw [hPd, zero_mul]
      · have hdd : nonACount a ((w.take (i : ℕ)).take (j : ℕ)) = d := by
          by_contra hne; apply hPd; rw [nonALayer_coeff, ite_eq_right hne]
        refine mul_eq_zero_of_right _ ?_
        by_cases hlen1 : ((w.take (i : ℕ)).drop (j : ℕ)).length = 1
        · have hny : nonACount a ((w.take (i : ℕ)).drop (j : ℕ)) = 1 := by
            have h1 : nonACount a (w.take (i : ℕ)) + nonACount a (w.drop (i : ℕ)) = nonACount a w := by
              rw [← nonACount_append, List.take_append_drop]
            have h2 : nonACount a ((w.take (i : ℕ)).take (j : ℕ)) +
                nonACount a ((w.take (i : ℕ)).drop (j : ℕ)) =
                nonACount a (w.take (i : ℕ)) := by
              rw [← nonACount_append, List.take_append_drop]
            have hnw : nonACount a w = d + e + 1 := by
              dsimp [w]; simp [hu, hv, hβ]; omega
            omega
          have hsplit : (w.take (i : ℕ)).take (j : ℕ) ++ (w.take (i : ℕ)).drop (j : ℕ) ++ w.drop (i : ℕ) =
              u ++ [β] ++ v := by
            rw [List.take_append_drop, List.take_append_drop]
          obtain ⟨hx, _, _⟩ := exists_unique_split_nonACount_run a hβ _ _ _ hsplit (hdd.trans hu.symm)
            hlen1 hny
          exfalso
          apply hine'
          have hlen_x : ((w.take (i : ℕ)).take (j : ℕ)).length = u.length := congrArg List.length hx
          have htake_len : (w.take (i : ℕ)).length = (i : ℕ) := by
            rw [List.length_take]
            exact Nat.min_eq_left hi_le
          have hsum_len := congrArg List.length (List.take_append_drop (j : ℕ) (w.take (i : ℕ)))
          rw [List.length_append] at hsum_len
          omega
        · have hne_a : (w.take (i : ℕ)).drop (j : ℕ) ≠ [a] := fun h => hlen1 (by rw [h]; simp)
          rw [sub_coeff, FPS.alpha_coeff, ite_eq_right hlen1, FPS.single_coeff_of_ne hne_a, sub_zero]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

end PolynomialAndFPSHelpers

section UnaryCompression

/-- Tight upper bound for `solveUnaryRow` using `extendComplement_sound`'s strict `< shiftM + n`. -/
private lemma solveUnaryRow_tight_bound (spec : UnaryRowSpec) (hn : 1 ≤ spec.order)
    (hPQ : IsIntervalFact spec.order spec.P₀.toFinset spec.Q₀.toFinset)
    {Y P₁ : List ℕ} (hres : solveUnaryRow spec = some (Y, P₁))
    (hpi : spec.pi_i = true)
    {H : ℕ} (_hH1 : 1 ≤ H)
    (hY_le : ∀ y ∈ spec.forcedY, y ≤ H)
    (hK_le : ∀ k ∈ spec.forcedK, k ≤ H) :
    (∀ y ∈ Y, y ≤ H + spec.order) ∧
    (∀ k ∈ P₁, k ≤ H + spec.order - 1) := by
  have hn0 : (spec.order == 0) = false := by simp; omega
  have hres_copy := hres
  dsimp only [solveUnaryRow] at hres
  rw [ite_eq_right (by simp [hn0]), hpi] at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  by_cases hnb : noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY = true
  · have hnb_neg : (!noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY) = false := by
      simp only [hnb, Bool.not_true]
    rw [ite_eq_right (by simp only [hnb_neg, Bool.false_eq_true, not_false_eq_true])] at hres
    set shiftM := if spec.forcedK.isEmpty then 0 else spec.forcedK.foldl max 0 + 1
    have hshift_le : shiftM ≤ H + 1 := by
      dsimp [shiftM]
      split_ifs with hem
      · omega
      · have hfold : ∀ (L : List ℕ) (acc : ℕ), acc ≤ H → (∀ x ∈ L, x ≤ H) → L.foldl max acc ≤ H := by
          intro L
          induction L with
          | nil => intro acc ha _; exact ha
          | cons z zs ih =>
            intro acc ha hz
            rw [List.foldl_cons]
            exact ih (max acc z) (max_le ha (hz z (by simp))) (fun x hx => hz x (by simp [hx]))
        have := hfold spec.forcedK 0 (by omega) hK_le
        omega
    cases hext : extendComplement spec.order spec.P₀ spec.Q₀ spec.forcedY shiftM with
    | none => rw [hext] at hres; simp at hres
    | some Y' =>
      rw [hext] at hres
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      obtain ⟨_, hY_lc, _, hY_new, _⟩ := extendComplement_sound hn hPQ hext
      have hY_bound : ∀ y ∈ Y', y ≤ H + spec.order := by
        intro y hy
        by_cases hy0 : y ∈ spec.forcedY
        · have := hY_le y hy0; omega
        · have := (hY_new y hy hy0).2
          omega
      refine ⟨hY_bound, ?_⟩
      intro k hk
      obtain ⟨_, _, ⟨hEq, _, _⟩, _⟩ := solveUnaryRow_sound spec hn hPQ hres_copy
      dsimp only [UnaryRowEq] at hEq
      rw [ite_eq_left hpi] at hEq
      have huniq := (liftedComplement_rowPoly_unique hn hPQ hEq k).mp (List.mem_toFinset.mpr hk)
      obtain ⟨y, hy, p, hp, hmod, hlt⟩ := huniq
      have hy_le : y ≤ H + spec.order := hY_bound y (List.mem_toFinset.mp hy)
      have hp_lt : p < spec.order := hPQ.lt_of_mem_left hn hp
      have hkn : k + spec.order ≤ y + p := by
        have h1 := Nat.div_add_mod k spec.order
        have h2 := Nat.div_add_mod (y + p) spec.order
        have hdiv_lt : k / spec.order < (y + p) / spec.order := by nlinarith
        nlinarith
      omega
  · have hnb_f : (!noBlockedPairs spec.order spec.P₀ spec.forcedK spec.forcedY) = true := by
      simp [Bool.eq_false_iff.mpr hnb]
    rw [ite_eq_left hnb_f] at hres
    simp at hres

private lemma sum_single_coeff_eq_ite_run {A : Type*} {ι : Type*} (S : Finset ι)
    (f : ι → List A) (hinj : Set.InjOn f S) (w : List A) :
    (∑ x ∈ S, FPS.single (f x) (1 : ℤ)).coeff w =
      by classical exact if ∃ x ∈ S, f x = w then 1 else 0 := by
  classical
  rw [sum_coeff]
  by_cases hw : ∃ x ∈ S, f x = w
  · obtain ⟨x₀, hx₀, rfl⟩ := hw
    rw [ite_eq_left ⟨x₀, hx₀, rfl⟩, Finset.sum_eq_single x₀]
    · simp
    · intro x hx hne
      rw [FPS.single_coeff, ite_eq_right]
      intro hfx
      exact hne (hinj hx hx₀ hfx.symm)
    · intro hnot; exact absurd hx₀ hnot
  · rw [ite_eq_right hw]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [FPS.single_coeff, ite_eq_right]
    intro hfx
    exact hw ⟨x, hx, hfx.symm⟩

private lemma fps_cap2_raw_expansion_run {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {n : ℕ} {I₀ P₀ Q₀ : Finset ℕ} (hPsub : P₀ ⊆ I₀)
    (hPQ : IsIntervalFact n P₀ Q₀)
    (P₁_row : ℕ → A → Finset ℕ) :
    let Bfin : Finset A := Finset.univ.erase a
    let P_fps : FPS A ℤ :=
      (∑ i ∈ P₀, FPS.single (List.replicate i a) 1) +
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)
    let Q_fps : FPS A ℤ := ∑ q ∈ Q₀, FPS.single (List.replicate q a) 1
    1 + P_fps * (FPS.alpha A - 1) * Q_fps =
      FPS.single (List.replicate n a) 1 +
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          evalPowFPS a (((if i ∈ P₀ then (1 : Polynomial ℤ) else 0) +
            ((P₁_row i β).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) * (Polynomial.X - 1)) *
            (Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q))) +
      (∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β,
        ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate q a) 1) := by
  intro Bfin P_fps Q_fps
  let P0p : Polynomial ℤ := P₀.sum fun i => Polynomial.X ^ i
  let Q0p : Polynomial ℤ := Q₀.sum fun q => Polynomial.X ^ q
  let Np : Polynomial ℤ := (Finset.range n).sum fun t => Polynomial.X ^ t
  have hQ : Q_fps = evalPowFPS a Q0p := (evalPowFPS_finsetSum a Q₀).symm
  have hP0 : (∑ i ∈ P₀, FPS.single (List.replicate i a) (1 : ℤ)) = evalPowFPS a P0p :=
    (evalPowFPS_finsetSum a P₀).symm
  have hpure : evalPowFPS a P0p * (FPS.single [a] 1 - 1) * evalPowFPS a Q0p =
      FPS.single (List.replicate n a) 1 - 1 := by
    rw [← evalPowFPS_X_sub_one a, ← map_mul, ← map_mul]
    have hpoly : P0p * (Polynomial.X - 1) * Q0p = Polynomial.X ^ n - 1 := by
      calc
        P0p * (Polynomial.X - 1) * Q0p = (P0p * Q0p) * (Polynomial.X - 1) := by ring
        _ = Np * (Polynomial.X - 1) := by rw [hPQ]
        _ = Polynomial.X ^ n - 1 := geom_sum_mul (Polynomial.X : Polynomial ℤ) n
    rw [hpoly, map_sub, map_one, evalPowFPS_X_pow]
  have hP0_mul_B : evalPowFPS a P0p * (∑ β ∈ Bfin, FPS.single [β] (1 : ℤ)) * evalPowFPS a Q0p =
      ∑ i ∈ P₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p := by
    rw [← hP0, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [FPS.single_mul_single, one_mul]
  have hP0_split : (∑ i ∈ P₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p) =
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        (if i ∈ P₀ then FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p else 0) := by
    symm
    have hinner : ∀ i : ℕ,
        (∑ β ∈ Bfin, if i ∈ P₀ then FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p else 0) =
        if i ∈ P₀ then ∑ β ∈ Bfin, FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p else 0 := by
      intro i; by_cases hi : i ∈ P₀ <;> simp [hi]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    have hfilt : I₀.filter (· ∈ P₀) = P₀ := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hPsub h, h⟩⟩
    rw [hfilt]
  have hP1_mul_A :
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
        (FPS.single [a] 1 - 1) * evalPowFPS a Q0p =
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (evalPowFPS a ((P₁_row i β).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) *
            (FPS.single [a] 1 - 1) * evalPowFPS a Q0p) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← evalPowFPS_finsetSum a (P₁_row i β)]
    simp only [mul_assoc]
  have hP1_mul_B :
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
        (∑ γ ∈ Bfin, FPS.single [γ] 1) * evalPowFPS a Q0p =
      ∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate q a) 1 := by
    rw [← hQ, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [FPS.single_mul_single, one_mul, List.append_assoc]
  have hrow_combine :
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        (if i ∈ P₀ then FPS.single (List.replicate i a ++ [β]) (1 : ℤ) * evalPowFPS a Q0p else 0)) +
      (∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (evalPowFPS a ((P₁_row i β).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) *
            (FPS.single [a] 1 - 1) * evalPowFPS a Q0p)) =
      ∑ i ∈ I₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          evalPowFPS a (((if i ∈ P₀ then (1 : Polynomial ℤ) else 0) +
            ((P₁_row i β).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) * (Polynomial.X - 1)) * Q0p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, map_add, map_mul, evalPowFPS_X_sub_one, add_mul, mul_add]
    by_cases hip : i ∈ P₀
    · simp only [hip, ↓reduceIte, map_one, one_mul]
    · simp only [hip, ↓reduceIte, map_zero, mul_zero, zero_mul, zero_add]
  have hdecomp := fps_alpha_sub_one_decomp_run a
  calc
    1 + P_fps * (FPS.alpha A - 1) * Q_fps
      = 1 + (evalPowFPS a P0p + ∑ i ∈ I₀, ∑ β ∈ Bfin,
          FPS.single (List.replicate i a ++ [β]) 1 *
            (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
          ((FPS.single [a] 1 - 1) + ∑ γ ∈ Bfin, FPS.single [γ] 1) * evalPowFPS a Q0p := by
        rw [hQ]; dsimp only [P_fps]; rw [hP0, hdecomp]
    _ = (1 + evalPowFPS a P0p * (FPS.single [a] 1 - 1) * evalPowFPS a Q0p) +
        (evalPowFPS a P0p * (∑ γ ∈ Bfin, FPS.single [γ] 1) * evalPowFPS a Q0p +
          (∑ i ∈ I₀, ∑ β ∈ Bfin,
            FPS.single (List.replicate i a ++ [β]) 1 *
              (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
            (FPS.single [a] 1 - 1) * evalPowFPS a Q0p) +
        (∑ i ∈ I₀, ∑ β ∈ Bfin,
          FPS.single (List.replicate i a ++ [β]) 1 *
            (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) *
          (∑ γ ∈ Bfin, FPS.single [γ] 1) * evalPowFPS a Q0p := by
        simp only [add_mul, mul_add]; abel
    _ = FPS.single (List.replicate n a) 1 +
        (∑ i ∈ I₀, ∑ β ∈ Bfin,
          FPS.single (List.replicate i a ++ [β]) 1 *
            evalPowFPS a (((if i ∈ P₀ then (1 : Polynomial ℤ) else 0) +
              ((P₁_row i β).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) * (Polynomial.X - 1)) * Q0p)) +
        (∑ i ∈ I₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ q ∈ Q₀,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate q a) 1) := by
        rw [hpure, add_sub_cancel, hP0_mul_B, hP0_split, hP1_mul_A, hrow_combine, hP1_mul_B]

/-- Cap-3 unary-right (`nonADeg a Q = 0`, `nonADeg a P ≤ 2`) expansion of `1 + P * (α - 1) * Q`. -/
private lemma fps_cap3_unary_factor_coeff {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {n : ℕ} {P₀ Q₀ : Finset ℕ} (hPQ : IsIntervalFact n P₀ Q₀)
    (P₁_row Y_row : ℕ → A → Finset ℕ)
    (P₂_row Z_row : ℕ → A → ℕ → A → Finset ℕ)
    (hrow1 : ∀ i ∈ P₀, ∀ β ∈ Finset.univ.erase a,
      UnaryRowEq P₀ Q₀ (Y_row i β) (P₁_row i β) true)
    (hrow2 : ∀ i ∈ P₀, ∀ β ∈ Finset.univ.erase a, ∀ k ∈ P₁_row i β, ∀ γ ∈ Finset.univ.erase a,
      UnaryRowEq P₀ Q₀ (Z_row i β k γ) (P₂_row i β k γ) true)
    (w : List A) :
    let Bfin : Finset A := Finset.univ.erase a
    let P_fps : FPS A ℤ :=
      (∑ i ∈ P₀, FPS.single (List.replicate i a) 1) +
      (∑ i ∈ P₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1)) +
      (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 *
          (∑ m ∈ P₂_row i β k γ, FPS.single (List.replicate m a) 1))
    let Q_fps : FPS A ℤ := ∑ q ∈ Q₀, FPS.single (List.replicate q a) 1
    ((1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = 0 ∨
      (1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = 1) ∧
    ((1 + P_fps * (FPS.alpha A - 1) * Q_fps).coeff w = 1 ↔
      (w = List.replicate n a) ∨
      (∃ i ∈ P₀, ∃ β ∈ Bfin, ∃ y ∈ Y_row i β,
         w = List.replicate i a ++ [β] ++ List.replicate y a) ∨
      (∃ i ∈ P₀, ∃ β ∈ Bfin, ∃ k ∈ P₁_row i β, ∃ γ ∈ Bfin, ∃ z ∈ Z_row i β k γ,
         w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a) ∨
      (∃ i ∈ P₀, ∃ β ∈ Bfin, ∃ k ∈ P₁_row i β, ∃ γ ∈ Bfin, ∃ m ∈ P₂_row i β k γ,
         ∃ δ ∈ Bfin, ∃ q ∈ Q₀,
         w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
           List.replicate m a ++ [δ] ++ List.replicate q a)) := by
  classical
  intro Bfin P_fps Q_fps
  let P₀₁ : FPS A ℤ :=
    (∑ i ∈ P₀, FPS.single (List.replicate i a) 1) +
    (∑ i ∈ P₀, ∑ β ∈ Bfin,
      FPS.single (List.replicate i a ++ [β]) 1 *
        (∑ k ∈ P₁_row i β, FPS.single (List.replicate k a) 1))
  let P₂ : FPS A ℤ :=
    ∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
      FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 *
        (∑ m ∈ P₂_row i β k γ, FPS.single (List.replicate m a) 1)
  have hP_split : P_fps = P₀₁ + P₂ := rfl
  let Q0p : Polynomial ℤ := Q₀.sum fun q => Polynomial.X ^ q
  have hQ : Q_fps = evalPowFPS a Q0p := (evalPowFPS_finsetSum a Q₀).symm
  have hraw1 := fps_cap2_raw_expansion_run a (Finset.Subset.refl P₀) hPQ P₁_row
  dsimp only at hraw1
  have h1_part : 1 + P₀₁ * (FPS.alpha A - 1) * Q_fps =
      FPS.single (List.replicate n a) 1 +
      (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ y ∈ Y_row i β,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate y a) 1) +
      (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 * evalPowFPS a Q0p) := by
    rw [hraw1]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hrb := hrow1 i hi β hβ
      simp only [UnaryRowEq, ↓reduceIte] at hrb
      rw [ite_eq_left hi, hrb, evalPowFPS_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [FPS.single_mul_single, one_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun β _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun γ _ => ?_
      dsimp only [Q0p]
      rw [evalPowFPS_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [FPS.single_mul_single, one_mul, List.append_assoc]
  have h2_part : P₂ * (FPS.alpha A - 1) * Q_fps =
      (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 *
          evalPowFPS a (((P₂_row i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) *
            (Polynomial.X - 1) * Q0p)) +
      (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ m ∈ P₂_row i β k γ,
        ∑ δ ∈ Bfin, ∑ q ∈ Q₀,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate q a) 1) := by
    have hdecomp := fps_alpha_sub_one_decomp_run a
    dsimp only [P₂]
    rw [hdecomp, hQ, mul_add, add_mul]
    congr 1
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← evalPowFPS_finsetSum a (P₂_row i β k γ), ← evalPowFPS_X_sub_one a,
        mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc]
    · rw [← hQ, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [FPS.single_mul_single, one_mul, List.append_assoc]
  have hfull : 1 + P_fps * (FPS.alpha A - 1) * Q_fps =
      FPS.single (List.replicate n a) 1 +
      (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ y ∈ Y_row i β,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate y a) 1) +
      (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ z ∈ Z_row i β k γ,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a) 1) +
      (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ m ∈ P₂_row i β k γ,
        ∑ δ ∈ Bfin, ∑ q ∈ Q₀,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate q a) 1) := by
    have heq0 : 1 + P_fps * (FPS.alpha A - 1) * Q_fps =
        (1 + P₀₁ * (FPS.alpha A - 1) * Q_fps) + P₂ * (FPS.alpha A - 1) * Q_fps := by
      rw [hP_split, add_mul, add_mul, add_assoc]
    rw [heq0, h1_part, h2_part]
    have hZ_comb :
        (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 * evalPowFPS a Q0p) +
        (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 *
            evalPowFPS a (((P₂_row i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) *
              (Polynomial.X - 1) * Q0p)) =
        ∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ z ∈ Z_row i β k γ,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a) 1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [← mul_add, ← map_add]
      have hrb := hrow2 i hi β hβ k hk γ hγ
      simp only [UnaryRowEq, ↓reduceIte] at hrb
      have hpoly : Q0p + ((P₂_row i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) *
          (Polynomial.X - 1) * Q0p = ((Z_row i β k γ).sum fun z => (Polynomial.X : Polynomial ℤ) ^ z) := by
        rw [← hrb]; ring
      rw [hpoly, evalPowFPS_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [FPS.single_mul_single, one_mul]
    calc
      (FPS.single (List.replicate n a) 1 +
          (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ y ∈ Y_row i β,
            FPS.single (List.replicate i a ++ [β] ++ List.replicate y a) 1) +
          ∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
            FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 * evalPowFPS a Q0p) +
          ((∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
            FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 *
              evalPowFPS a (((P₂_row i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) *
                (Polynomial.X - 1) * Q0p)) +
          ∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ m ∈ P₂_row i β k γ,
            ∑ δ ∈ Bfin, ∑ q ∈ Q₀,
              FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
                List.replicate m a ++ [δ] ++ List.replicate q a) 1)
        = FPS.single (List.replicate n a) 1 +
          (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ y ∈ Y_row i β,
            FPS.single (List.replicate i a ++ [β] ++ List.replicate y a) 1) +
          ((∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
            FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 * evalPowFPS a Q0p) +
            (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin,
              FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 *
                evalPowFPS a (((P₂_row i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) *
                  (Polynomial.X - 1) * Q0p))) +
          ∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ m ∈ P₂_row i β k γ,
            ∑ δ ∈ Bfin, ∑ q ∈ Q₀,
              FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
                List.replicate m a ++ [δ] ++ List.replicate q a) 1 := by abel
      _ = _ := by rw [hZ_comb]
  rw [hfull, add_coeff, add_coeff, add_coeff]
  let S1 : Finset (ℕ × A × ℕ) :=
    P₀.biUnion fun i => Bfin.biUnion fun β => (Y_row i β).image fun y => (i, β, y)
  let f1 : ℕ × A × ℕ → List A := fun t => List.replicate t.1 a ++ [t.2.1] ++ List.replicate t.2.2 a
  have hS1_sum : (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ y ∈ Y_row i β,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate y a) (1 : ℤ)) =
      ∑ t ∈ S1, FPS.single (f1 t) (1 : ℤ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_image]
        intro y₁ _ y₂ _ h; cases h; rfl
      · intro β₁ _ β₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht₁ ht₂; simp only [Finset.mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨y₁, _, rfl⟩; rcases ht₂ with ⟨y₂, _, h⟩; cases h; exact hne rfl
    · intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨β₁, _, y₁, _, rfl⟩; rcases ht₂ with ⟨β₂, _, y₂, _, h⟩; cases h; exact hne rfl
  have hf1_inj : Set.InjOn f1 S1 := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [S1, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, _, β₁, hβ₁, y₁, _, rfl⟩
    rcases ht₂ with ⟨i₂, _, β₂, hβ₂, y₂, _, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := word1_inj_run (Finset.mem_erase.mp hβ₁).1 (Finset.mem_erase.mp hβ₂).1 heq
    rfl
  let S2 : Finset (ℕ × A × ℕ × A × ℕ) :=
    P₀.biUnion fun i => Bfin.biUnion fun β => (P₁_row i β).biUnion fun k =>
      Bfin.biUnion fun γ => (Z_row i β k γ).image fun z => (i, β, k, γ, z)
  let f2 : ℕ × A × ℕ × A × ℕ → List A := fun t =>
    List.replicate t.1 a ++ [t.2.1] ++ List.replicate t.2.2.1 a ++ [t.2.2.2.1] ++
      List.replicate t.2.2.2.2 a
  have hS2_sum : (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ z ∈ Z_row i β k γ,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate z a) (1 : ℤ)) =
      ∑ t ∈ S2, FPS.single (f2 t) (1 : ℤ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_image]; intro z₁ _ z₂ _ h; cases h; rfl
          · intro γ₁ _ γ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro t ht₁ ht₂; simp only [Finset.mem_image] at ht₁ ht₂
            rcases ht₁ with ⟨z₁, _, rfl⟩; rcases ht₂ with ⟨z₂, _, h⟩; cases h; exact hne rfl
        · intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
          rcases ht₁ with ⟨γ₁, _, z₁, _, rfl⟩; rcases ht₂ with ⟨γ₂, _, z₂, _, h⟩; cases h; exact hne rfl
      · intro β₁ _ β₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨k₁, _, γ₁, _, z₁, _, rfl⟩; rcases ht₂ with ⟨k₂, _, γ₂, _, z₂, _, h⟩
        cases h; exact hne rfl
    · intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨β₁, _, k₁, _, γ₁, _, z₁, _, rfl⟩
      rcases ht₂ with ⟨β₂, _, k₂, _, γ₂, _, z₂, _, h⟩; cases h; exact hne rfl
  have hf2_inj : Set.InjOn f2 S2 := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [S2, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, _, β₁, hβ₁, k₁, _, γ₁, hγ₁, z₁, _, rfl⟩
    rcases ht₂ with ⟨i₂, _, β₂, hβ₂, k₂, _, γ₂, hγ₂, z₂, _, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := word2_inj_run
      (Finset.mem_erase.mp hβ₁).1 (Finset.mem_erase.mp hβ₂).1
      (Finset.mem_erase.mp hγ₁).1 (Finset.mem_erase.mp hγ₂).1 heq
    rfl
  let S3 : Finset (ℕ × A × ℕ × A × ℕ × A × ℕ) :=
    P₀.biUnion fun i => Bfin.biUnion fun β => (P₁_row i β).biUnion fun k =>
      Bfin.biUnion fun γ => (P₂_row i β k γ).biUnion fun m =>
        Bfin.biUnion fun δ => Q₀.image fun q => (i, β, k, γ, m, δ, q)
  let f3 : ℕ × A × ℕ × A × ℕ × A × ℕ → List A := fun t =>
    List.replicate t.1 a ++ [t.2.1] ++ List.replicate t.2.2.1 a ++ [t.2.2.2.1] ++
      List.replicate t.2.2.2.2.1 a ++ [t.2.2.2.2.2.1] ++ List.replicate t.2.2.2.2.2.2 a
  have hS3_sum : (∑ i ∈ P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_row i β, ∑ γ ∈ Bfin, ∑ m ∈ P₂_row i β k γ,
        ∑ δ ∈ Bfin, ∑ q ∈ Q₀,
          FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate q a) (1 : ℤ)) =
      ∑ t ∈ S3, FPS.single (f3 t) (1 : ℤ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun δ _ => ?_
                rw [Finset.sum_image]; intro q₁ _ q₂ _ h; cases h; rfl
              · intro δ₁ _ δ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro t ht₁ ht₂; simp only [Finset.mem_image] at ht₁ ht₂
                rcases ht₁ with ⟨q₁, _, rfl⟩; rcases ht₂ with ⟨q₂, _, h⟩; cases h; exact hne rfl
            · intro m₁ _ m₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
              rcases ht₁ with ⟨δ₁, _, q₁, _, rfl⟩; rcases ht₂ with ⟨δ₂, _, q₂, _, h⟩; cases h; exact hne rfl
          · intro γ₁ _ γ₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
            rcases ht₁ with ⟨m₁, _, δ₁, _, q₁, _, rfl⟩
            rcases ht₂ with ⟨m₂, _, δ₂, _, q₂, _, h⟩; cases h; exact hne rfl
        · intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
          rcases ht₁ with ⟨γ₁, _, m₁, _, δ₁, _, q₁, _, rfl⟩
          rcases ht₂ with ⟨γ₂, _, m₂, _, δ₂, _, q₂, _, h⟩; cases h; exact hne rfl
      · intro β₁ _ β₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨k₁, _, γ₁, _, m₁, _, δ₁, _, q₁, _, rfl⟩
        rcases ht₂ with ⟨k₂, _, γ₂, _, m₂, _, δ₂, _, q₂, _, h⟩; cases h; exact hne rfl
    · intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro t ht₁ ht₂; simp only [Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨β₁, _, k₁, _, γ₁, _, m₁, _, δ₁, _, q₁, _, rfl⟩
      rcases ht₂ with ⟨β₂, _, k₂, _, γ₂, _, m₂, _, δ₂, _, q₂, _, h⟩; cases h; exact hne rfl
  have hf3_inj : Set.InjOn f3 S3 := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [S3, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, _, β₁, hβ₁, k₁, _, γ₁, hγ₁, m₁, _, δ₁, hδ₁, q₁, _, rfl⟩
    rcases ht₂ with ⟨i₂, _, β₂, hβ₂, k₂, _, γ₂, hγ₂, m₂, _, δ₂, hδ₂, q₂, _, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := word3_inj_run
      (Finset.mem_erase.mp hβ₁).1 (Finset.mem_erase.mp hβ₂).1
      (Finset.mem_erase.mp hγ₁).1 (Finset.mem_erase.mp hγ₂).1
      (Finset.mem_erase.mp hδ₁).1 (Finset.mem_erase.mp hδ₂).1 heq
    rfl
  rw [hS1_sum, hS2_sum, hS3_sum, sum_single_coeff_eq_ite_run S1 f1 hf1_inj w,
    sum_single_coeff_eq_ite_run S2 f2 hf2_inj w, sum_single_coeff_eq_ite_run S3 f3 hf3_inj w,
    FPS.single_coeff]
  have h1_iff : (∃ t ∈ S1, f1 t = w) ↔
      ∃ i ∈ P₀, ∃ β ∈ Bfin, ∃ y ∈ Y_row i β,
        w = List.replicate i a ++ [β] ++ List.replicate y a := by
    simp only [S1, f1, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, hi, β, hβ, y, hy, rfl⟩, rfl⟩; exact ⟨i, hi, β, hβ, y, hy, rfl⟩
    · rintro ⟨i, hi, β, hβ, y, hy, rfl⟩; exact ⟨(i, β, y), ⟨i, hi, β, hβ, y, hy, rfl⟩, rfl⟩
  have h2_iff : (∃ t ∈ S2, f2 t = w) ↔
      ∃ i ∈ P₀, ∃ β ∈ Bfin, ∃ k ∈ P₁_row i β, ∃ γ ∈ Bfin, ∃ z ∈ Z_row i β k γ,
        w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a := by
    simp only [S2, f2, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, hi, β, hβ, k, hk, γ, hγ, z, hz, rfl⟩, rfl⟩
      exact ⟨i, hi, β, hβ, k, hk, γ, hγ, z, hz, rfl⟩
    · rintro ⟨i, hi, β, hβ, k, hk, γ, hγ, z, hz, rfl⟩
      exact ⟨(i, β, k, γ, z), ⟨i, hi, β, hβ, k, hk, γ, hγ, z, hz, rfl⟩, rfl⟩
  have h3_iff : (∃ t ∈ S3, f3 t = w) ↔
      ∃ i ∈ P₀, ∃ β ∈ Bfin, ∃ k ∈ P₁_row i β, ∃ γ ∈ Bfin, ∃ m ∈ P₂_row i β k γ,
        ∃ δ ∈ Bfin, ∃ q ∈ Q₀,
        w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate q a := by
    simp only [S3, f3, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, hi, β, hβ, k, hk, γ, hγ, m, hm, δ, hδ, q, hq, rfl⟩, rfl⟩
      exact ⟨i, hi, β, hβ, k, hk, γ, hγ, m, hm, δ, hδ, q, hq, rfl⟩
    · rintro ⟨i, hi, β, hβ, k, hk, γ, hγ, m, hm, δ, hδ, q, hq, rfl⟩
      exact ⟨(i, β, k, γ, m, δ, q), ⟨i, hi, β, hβ, k, hk, γ, hγ, m, hm, δ, hδ, q, hq, rfl⟩, rfl⟩
  have h0_deg : w = List.replicate n a → nonACount a w = 0 := by rintro rfl; simp
  have h1_deg : (∃ t ∈ S1, f1 t = w) → nonACount a w = 1 := by
    rintro ⟨t, ht, rfl⟩
    simp only [S1, Finset.mem_biUnion, Finset.mem_image] at ht
    rcases ht with ⟨_, _, _, hβ, _, _, rfl⟩
    simp [f1, (Finset.mem_erase.mp hβ).1]
  have h2_deg : (∃ t ∈ S2, f2 t = w) → nonACount a w = 2 := by
    rintro ⟨t, ht, rfl⟩
    simp only [S2, Finset.mem_biUnion, Finset.mem_image] at ht
    rcases ht with ⟨_, _, _, hβ, _, _, _, hγ, _, _, rfl⟩
    simp [f2, (Finset.mem_erase.mp hβ).1, (Finset.mem_erase.mp hγ).1]
  have h3_deg : (∃ t ∈ S3, f3 t = w) → nonACount a w = 3 := by
    rintro ⟨t, ht, rfl⟩
    simp only [S3, Finset.mem_biUnion, Finset.mem_image] at ht
    rcases ht with ⟨_, _, _, hβ, _, _, _, hγ, _, _, _, hδ, _, _, rfl⟩
    simp [f3, (Finset.mem_erase.mp hβ).1, (Finset.mem_erase.mp hγ).1, (Finset.mem_erase.mp hδ).1]
  by_cases hc0 : w = List.replicate n a
  · have hc1 : ¬ (∃ t ∈ S1, f1 t = w) := fun h => by have := h0_deg hc0; have := h1_deg h; omega
    have hc2 : ¬ (∃ t ∈ S2, f2 t = w) := fun h => by have := h0_deg hc0; have := h2_deg h; omega
    have hc3 : ¬ (∃ t ∈ S3, f3 t = w) := fun h => by have := h0_deg hc0; have := h3_deg h; omega
    rw [ite_eq_left hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, add_zero, add_zero, add_zero]
    exact ⟨Or.inr rfl, iff_of_true rfl (Or.inl hc0)⟩
  · by_cases hc1 : ∃ t ∈ S1, f1 t = w
    · have hc2 : ¬ (∃ t ∈ S2, f2 t = w) := fun h => by have := h1_deg hc1; have := h2_deg h; omega
      have hc3 : ¬ (∃ t ∈ S3, f3 t = w) := fun h => by have := h1_deg hc1; have := h3_deg h; omega
      rw [ite_eq_right hc0, ite_eq_left hc1, ite_eq_right hc2, ite_eq_right hc3, zero_add, add_zero, add_zero]
      exact ⟨Or.inr rfl, iff_of_true rfl (Or.inr (Or.inl (h1_iff.mp hc1)))⟩
    · by_cases hc2 : ∃ t ∈ S2, f2 t = w
      · have hc3 : ¬ (∃ t ∈ S3, f3 t = w) := fun h => by have := h2_deg hc2; have := h3_deg h; omega
        rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_left hc2, ite_eq_right hc3, zero_add, zero_add, add_zero]
        exact ⟨Or.inr rfl, iff_of_true rfl (Or.inr (Or.inr (Or.inl (h2_iff.mp hc2))))⟩
      · by_cases hc3 : ∃ t ∈ S3, f3 t = w
        · rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3, zero_add, zero_add, zero_add]
          exact ⟨Or.inr rfl, iff_of_true rfl (Or.inr (Or.inr (Or.inr (h3_iff.mp hc3))))⟩
        · rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, add_zero, add_zero, add_zero]
          refine ⟨Or.inl rfl, iff_of_false (by decide) ?_⟩
          rintro (h | h | h | h)
          · exact hc0 h
          · exact hc1 (h1_iff.mpr h)
          · exact hc2 (h2_iff.mpr h)
          · exact hc3 (h3_iff.mpr h)

/-- Helper: convolution of a layer-`d` polynomial with `evalPowFPS a g` at `u ++ List.replicate y a`. -/
private lemma nonALayer_mul_evalPowFPS_coeff {A : Type*} [DecidableEq A] (a : A)
    (F : FPS A ℤ) (d : ℕ) (S : Finset ℕ) (u : List A) (hu : nonACount a u = d)
    (hsupp : ∀ z : ℕ, F.coeff (u ++ List.replicate z a) = if z ∈ S then 1 else 0)
    (hu_last : u = [] ∨ ∃ p : List A, ∃ c : A, c ≠ a ∧ u = p ++ [c])
    (g : Polynomial ℤ) (y : ℕ) :
    (nonALayer a F d * evalPowFPS a g).coeff (u ++ List.replicate y a) =
      ((S.sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) * g).coeff y := by
  let w := u ++ List.replicate y a
  have hg_sum : evalPowFPS a g =
      ∑ m ∈ Finset.range (g.natDegree + 1),
        g.coeff m • FPS.single (List.replicate m a) (1 : ℤ) := by
    have hs := Polynomial.as_sum_range_C_mul_X_pow g
    conv_lhs => rw [hs, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, evalPowFPS_X_pow]
    have hC : evalPowFPS a (Polynomial.C (g.coeff m)) = algebraMap ℤ (FPS A ℤ) (g.coeff m) := by
      simp [evalPowFPS]
    rw [hC, Algebra.smul_def]
  rw [hg_sum, Finset.mul_sum, sum_coeff]
  have hmul_term : ∀ m,
      (nonALayer a F d * (g.coeff m • FPS.single (List.replicate m a) (1 : ℤ))).coeff w =
        if m ≤ y then g.coeff m * (if y - m ∈ S then 1 else 0) else 0 := by
    intro m
    rw [mul_smul_comm, smul_coeff]
    by_cases hmy : m ≤ y
    · rw [ite_eq_left hmy, mul_coeff, Fin.sum_univ_eq_sum_range
        (fun p => (nonALayer a F d).coeff (List.take p w) *
          (FPS.single (List.replicate m a) (1 : ℤ)).coeff (List.drop p w)) (w.length + 1)]
      have hlen_w : w.length = u.length + y := by dsimp [w]; simp
      rw [Finset.sum_eq_single (w.length - m)]
      · have hdrop_m : w.drop (w.length - m) = List.replicate m a := by
          dsimp [w]
          rw [hlen_w, show u.length + y - m = u.length + (y - m) by omega,
            List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
          have hsub : u.length + (y - m) - u.length = y - m := by omega
          rw [hsub, List.drop_replicate]
          congr 1; omega
        have htake_m : w.take (w.length - m) = u ++ List.replicate (y - m) a := by
          dsimp [w]
          rw [hlen_w, show u.length + y - m = u.length + (y - m) by omega,
            List.take_append, List.take_of_length_le (by omega), List.take_replicate]
          have hsub : u.length + (y - m) - u.length = y - m := by omega
          rw [hsub, Nat.min_eq_left (by omega)]
        rw [htake_m, hdrop_m, nonALayer_coeff, ite_eq_left (by simp [hu]), hsupp (y - m),
          FPS.single_coeff_self, mul_one, mul_comm]
      · intro p hp_mem hpne
        have hp_le : p ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
        have hdrop_ne : w.drop p ≠ List.replicate m a := by
          intro h
          have h1 := congrArg List.length h
          simp only [List.length_drop, List.length_replicate] at h1
          omega
        rw [FPS.single_coeff_of_ne hdrop_ne, mul_zero]
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    · rw [ite_eq_right hmy]
      have hzero : (nonALayer a F d * FPS.single (List.replicate m a) (1 : ℤ)).coeff w = 0 := by
        rw [mul_coeff]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hdrop_eq : w.drop p = List.replicate m a
        · exfalso
          have h1 := congrArg List.length hdrop_eq
          simp only [List.length_drop, List.length_replicate] at h1
          have hp_le : p.val ≤ w.length := Nat.lt_succ_iff.mp p.isLt
          have hpu : p.val < u.length := by
            have hlen_w : w.length = u.length + y := by dsimp [w]; simp
            omega
          rcases hu_last with rfl | ⟨p₀, c, hc, rfl⟩
          · simp at hpu
          · have hmem_c : c ∈ w.drop p.val := by
              have hdrop_u : w.drop p.val = (p₀ ++ [c]).drop p.val ++ List.replicate y a := by
                dsimp [w]
                exact List.drop_append_of_le_length (by omega)
              rw [hdrop_u]
              apply List.mem_append_left
              have hget : (p₀ ++ [c]).drop p.val ≠ [] := by
                rw [ne_eq, List.drop_eq_nil_iff]; omega
              have hlast : ((p₀ ++ [c]).drop p.val).getLast hget = c := by
                rw [List.getLast_drop hget]; simp
              have hm := List.getLast_mem hget
              rwa [hlast] at hm
            rw [hdrop_eq] at hmem_c
            exact hc (List.mem_replicate.mp hmem_c).2
        · rw [FPS.single_coeff_of_ne hdrop_eq, mul_zero]
      change g.coeff m * (nonALayer a F d * FPS.single (List.replicate m a) (1 : ℤ)).coeff w = 0
      rw [hzero, mul_zero]
  have hsum_rw : ∑ m ∈ Finset.range (g.natDegree + 1),
      (nonALayer a F d * (g.coeff m • FPS.single (List.replicate m a) (1 : ℤ))).coeff w =
      ∑ m ∈ Finset.range (g.natDegree + 1),
        (if m ≤ y then g.coeff m * (if y - m ∈ S then 1 else 0) else 0) :=
    Finset.sum_congr rfl fun m _ => hmul_term m
  rw [hsum_rw]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hleft : ∑ k ∈ Finset.range (y + 1),
      (S.sum fun m => (Polynomial.X : Polynomial ℤ) ^ m).coeff k * g.coeff (y - k) =
      ∑ m ∈ Finset.range (y + 1), g.coeff m * (if y - m ∈ S then 1 else 0) := by
    refine Finset.sum_bij (fun k _ => y - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨y - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [coeff_finset_sum_X_pow_run]
      have hsub : y - (y - k) = k := by omega
      rw [hsub, mul_comm]
  rw [hleft]
  have hsub1 : ∑ m ∈ Finset.range (y + 1), g.coeff m * (if y - m ∈ S then 1 else 0) =
      ∑ m ∈ Finset.range (max (y + 1) (g.natDegree + 1)),
        if m ≤ y then g.coeff m * (if y - m ∈ S then 1 else 0) else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (max (y + 1) (g.natDegree + 1))).filter (· ≤ y) =
        Finset.range (y + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  have hsub2 : ∑ m ∈ Finset.range (g.natDegree + 1),
      (if m ≤ y then g.coeff m * (if y - m ∈ S then 1 else 0) else 0) =
      ∑ m ∈ Finset.range (max (y + 1) (g.natDegree + 1)),
        if m ≤ y then g.coeff m * (if y - m ∈ S then 1 else 0) else 0 := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hnot => ?_
    rw [Finset.mem_range] at hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    split_ifs <;> simp
  rw [hsub1, ← hsub2]

private lemma solve_unary_row_opaque {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H)
    {P₀ Q₀ : Finset ℕ} (P₀_l Q₀_l fK fY : List ℕ)
    (hP₀ : P₀_l.toFinset = P₀) (hQ₀ : Q₀_l.toFinset = Q₀)
    (hPQ : IsIntervalFact n P₀ Q₀)
    (hK_le : ∀ k ∈ fK, k ≤ H) (hY_le : ∀ y ∈ fY, y ≤ H)
    (Y_wit P₁_wit : Finset ℕ)
    (hEq_wit : UnaryRowEq P₀ Q₀ Y_wit P₁_wit true)
    (hK_sub : ∀ k ∈ fK, k ∈ P₁_wit) (hY_sub : ∀ y ∈ fY, y ∈ Y_wit) :
    ∃ Y P₁ : List ℕ,
      solveUnaryRow ⟨n, P₀_l, Q₀_l, true, fK, fY⟩ = some (Y, P₁) ∧
      UnaryRowEq P₀ Q₀ Y.toFinset P₁.toFinset true ∧
      (∀ y ∈ fY, y ∈ Y.toFinset) ∧
      (∀ k ∈ fK, k ∈ P₁.toFinset) ∧
      (∀ y ∈ Y.toFinset, y ≤ H + n) ∧
      (∀ k ∈ P₁.toFinset, k ≤ H + n - 1) := by
  have hPQ' : IsIntervalFact n P₀_l.toFinset Q₀_l.toFinset := by rwa [hP₀, hQ₀]
  have hsome : (solveUnaryRow ⟨n, P₀_l, Q₀_l, true, fK, fY⟩).isSome := by
    rw [lem_unary_row ⟨n, P₀_l, Q₀_l, true, fK, fY⟩ hn hPQ']
    refine ⟨Y_wit, P₁_wit, ?_, hK_sub, hY_sub⟩
    dsimp only
    rw [hP₀, hQ₀]
    exact hEq_wit
  obtain ⟨⟨Y, P₁⟩, hsol⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨_, _, ⟨hEq, hK, hY⟩, _⟩ :=
    solveUnaryRow_sound ⟨n, P₀_l, Q₀_l, true, fK, fY⟩ hn hPQ' hsol
  obtain ⟨hbY, hbK⟩ :=
    solveUnaryRow_tight_bound ⟨n, P₀_l, Q₀_l, true, fK, fY⟩ hn hPQ' hsol rfl hH hY_le hK_le
  rw [hP₀, hQ₀] at hEq
  exact ⟨Y, P₁, hsol, hEq, hY, hK,
    fun y hy => hbY y (List.mem_toFinset.mp hy),
    fun k hk => hbK k (List.mem_toFinset.mp hk)⟩

/-- Helper: extract and compress a `CubicFactorization` with `nonADeg a Q = 0` (`Q ⊆ a*`).
Works for BOTH `nonADeg a P ≤ 1` (cap 2) and `nonADeg a P ≤ 2` (cap 3), yielding
`maxARun a w ≤ heightBound a X + cf.order` for all `w ∈ C`! -/
private theorem compress_unary_right {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {X C₀ : Set (List A)} (hXfin : X.Finite) (hXC : X ⊆ C₀)
    (cf : CubicFactorization A a C₀)
    (hQ0_deg : nonADeg a (FPS.char (cf.Q : Set (List A))) = 0) :
    ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ X ⊆ C ∧
      (∀ w ∈ C, nonACount a w ≤ max 2 (nonADeg a (FPS.char (cf.P : Set (List A))) + 1)) ∧
      List.replicate cf.order a ∈ C ∧
      ∀ w ∈ C, maxARun a w ≤ heightBound a X + cf.order := by
  classical
  let n := cf.order
  have hn1 : 1 ≤ n := cf.horder_pos
  let H := heightBound a X
  have hH1 : 1 ≤ H := one_le_heightBound a X
  let Bfin : Finset A := Finset.univ.erase a
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  let d := nonADeg a P_fps
  have hd_le : d ≤ 2 := by dsimp [d, P_fps]; have := cf.deg_sum_le; omega
  have hQ_pure : ∀ v ∈ cf.Q, nonACount a v = 0 := by
    intro v hv
    by_contra hpos
    have h0 := coeff_eq_zero_of_nonADeg_lt a cf.isPoly_Q (w := v) (by omega)
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hv)] at h0
    omega
  have hQ_decomp : cf.Q = cf.Q₀.image (fun q => List.replicate q a) := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · intro hv
      have hv_rep := (nonACount_eq_zero_iff a v).mp (hQ_pure v hv)
      exact ⟨v.length, (cf.hQ₀_iff v.length).mpr (hv_rep ▸ hv), hv_rep.symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact (cf.hQ₀_iff q).mp hq
  have hQ0_lay : nonALayer a Q_fps 0 = evalPowFPS a (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) := by
    ext v; rw [nonALayer_coeff]
    by_cases hv0 : nonACount a v = 0
    · rw [ite_eq_left hv0]
      obtain ⟨q, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a v).mp hv0
      rw [evalPowFPS_coeff_replicate, coeff_finset_sum_X_pow_run]
      dsimp [Q_fps]; rw [FPS.char_coeff]; simp only [Finset.mem_coe, ← cf.hQ₀_iff]
    · rw [ite_eq_right hv0, evalPowFPS_coeff_non_pure a _ hv0]
  have hQ1_zero : nonALayer a Q_fps 1 = 0 :=
    nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
  have hQ2_zero : nonALayer a Q_fps 2 = 0 :=
    nonALayer_eq_zero_of_gt a cf.isPoly_Q (by omega)
  let M_len : ℕ := cf.P.sup List.length + cf.Q.sup List.length + H + n + 10
  have hC₀_len : ∀ w ∈ C₀, w.length ≤ M_len := by
    intro w hw
    have hcoeff : (FPS.char C₀ : FPS A ℤ).coeff w = 1 := FPS.char_coeff_mem hw
    have hw_ne : w ≠ [] := cf.isMaximalCode.isCode.ne_nil hw
    have hF : (FPS.char C₀ : FPS A ℤ) = 1 + P_fps * (FPS.alpha A - 1) * Q_fps := by
      rw [← cf.factor_eq]; abel
    rw [hF, add_coeff, one_coeff, ite_eq_right hw_ne, zero_add] at hcoeff
    have hmul_ne : (P_fps * (FPS.alpha A - 1) * Q_fps).coeff w ≠ 0 := by omega
    rw [mul_coeff] at hmul_ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul_ne
    have h1 := left_ne_zero_of_mul hi
    have h2 := right_ne_zero_of_mul hi
    rw [mul_coeff] at h1
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hj1 := left_ne_zero_of_mul hj
    have hj2 := right_ne_zero_of_mul hj
    have huP : (w.take i).take j ∈ cf.P := by
      by_contra hnot
      rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at hj1
      exact hj1 rfl
    have hvQ : w.drop i ∈ cf.Q := by
      by_contra hnot
      rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at h2
      exact h2 rfl
    have ht_len : ((w.take i).drop j).length ≤ 1 := by
      by_contra hgt
      have hnil : (w.take i).drop j ≠ [] := List.length_pos_iff.mp (by omega)
      have hne1 : ((w.take i).drop j).length ≠ 1 := by omega
      simp only [sub_coeff, FPS.alpha_coeff, one_coeff, hne1, hnil, ↓reduceIte, sub_self] at hj2
      exact hj2 rfl
    have hlen_u : ((w.take i).take j).length ≤ cf.P.sup List.length := Finset.le_sup huP
    have hlen_v : (w.drop i).length ≤ cf.Q.sup List.length := Finset.le_sup hvQ
    have h1_len := congrArg List.length (List.take_append_drop j (w.take i))
    have h2_len := congrArg List.length (List.take_append_drop i w)
    simp only [List.length_append] at h1_len h2_len
    omega
  -- Original level-1 & level-2 rows
  let P₁_old : ℕ → A → Finset ℕ := fun i β =>
    (Finset.range (M_len + 1)).filter fun k =>
      List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P
  let Y_old : ℕ → A → Finset ℕ := fun i β =>
    (Finset.range (M_len + 1)).filter fun y =>
      List.replicate i a ++ [β] ++ List.replicate y a ∈ C₀
  let P₂_old : ℕ → A → ℕ → A → Finset ℕ := fun i β k γ =>
    (Finset.range (M_len + 1)).filter fun m =>
      List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∈ cf.P
  let Z_old : ℕ → A → ℕ → A → Finset ℕ := fun i β k γ =>
    (Finset.range (M_len + 1)).filter fun z =>
      List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a ∈ C₀
  have hP₁_old_iff : ∀ i β k,
      k ∈ P₁_old i β ↔ List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := by
    intro i β k; simp only [P₁_old, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hlen := Finset.le_sup (f := List.length) h
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen; omega
  have hY_old_iff : ∀ i β y,
      y ∈ Y_old i β ↔ List.replicate i a ++ [β] ++ List.replicate y a ∈ C₀ := by
    intro i β y; simp only [Y_old, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hlen := hC₀_len _ h
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen; omega
  have hP₂_old_iff : ∀ i β k γ m,
      m ∈ P₂_old i β k γ ↔
        List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a ∈ cf.P := by
    intro i β k γ m; simp only [P₂_old, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hlen := Finset.le_sup (f := List.length) h
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen; omega
  have hZ_old_iff : ∀ i β k γ z,
      z ∈ Z_old i β k γ ↔
        List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a ∈ C₀ := by
    intro i β k γ z; simp only [Z_old, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hlen := hC₀_len _ h
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen; omega
  -- Prove UnaryRowEq for level-1 rows
  have hrow1_old : ∀ i : ℕ, ∀ β ∈ Bfin,
      UnaryRowEq cf.P₀ cf.Q₀ (Y_old i β) (P₁_old i β) (decide (i ∈ cf.P₀)) := by
    intro i β hβ
    have hβ_ne : β ≠ a := (Finset.mem_erase.mp hβ).1
    dsimp only [UnaryRowEq]
    ext y
    rw [coeff_finset_sum_X_pow_run]
    let w := List.replicate i a ++ [β] ++ List.replicate y a
    have hbw : nonACount a w = 1 := by simp [w, hβ_ne]
    have hlay1 := cf.nonALayer_char_1
    change nonALayer a (FPS.char C₀ : FPS A ℤ) 1 =
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 at hlay1
    rw [hQ1_zero, mul_zero, add_zero] at hlay1
    have hcw := congrArg (fun F : FPS A ℤ => F.coeff w) hlay1
    rw [nonALayer_coeff, ite_eq_left hbw, FPS.char_coeff, add_coeff] at hcw
    have hterm1 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
        (if i ∈ cf.P₀ then (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q).coeff y else 0) := by
      have hmul := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hβ_ne 0 0
        (nonACount_replicate_self a i) (nonACount_replicate_self a y)
      change (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
        P_fps.coeff (List.replicate i a) * Q_fps.coeff (List.replicate y a) at hmul
      rw [hmul]
      dsimp [P_fps, Q_fps]
      rw [FPS.char_coeff, FPS.char_coeff, coeff_finset_sum_X_pow_run]
      simp only [Finset.mem_coe, ← cf.hP₀_iff, ← cf.hQ₀_iff]
      by_cases hi : i ∈ cf.P₀ <;> by_cases hy : y ∈ cf.Q₀ <;> simp [hi, hy]
    have hterm2 : (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff w =
        (((P₁_old i β).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) * (Polynomial.X - 1) *
          (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q)).coeff y := by
      rw [mul_assoc, hQ0_lay, ← evalPowFPS_X_sub_one a, ← map_mul]
      have hconv := nonALayer_mul_evalPowFPS_coeff a P_fps 1 (P₁_old i β)
        (List.replicate i a ++ [β]) (by simp [hβ_ne])
        (fun z => by simp only [hP₁_old_iff]; dsimp [P_fps]; rw [FPS.char_coeff]; simp)
        (Or.inr ⟨List.replicate i a, β, hβ_ne, rfl⟩)
        ((Polynomial.X - 1) * (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q)) y
      simpa [w, List.append_assoc, mul_assoc] using hconv
    rw [hterm1, hterm2] at hcw
    dsimp [w] at hcw
    rw [← hY_old_iff i β y] at hcw
    simp only [decide_eq_true_eq]
    have hlhs : ((if i ∈ cf.P₀ then (1 : Polynomial ℤ) else 0) +
        ((P₁_old i β).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) * (Polynomial.X - 1)) *
        (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) =
        (if i ∈ cf.P₀ then (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) else 0) +
        ((P₁_old i β).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) * (Polynomial.X - 1) *
          (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) := by
      by_cases hi : i ∈ cf.P₀ <;> simp [hi, add_mul]
    rw [hlhs, Polynomial.coeff_add]
    by_cases hi : i ∈ cf.P₀
    · simp only [hi, ↓reduceIte] at hcw ⊢
      convert hcw.symm
    · simp only [hi, ↓reduceIte, Polynomial.coeff_zero, zero_add] at hcw ⊢
      convert hcw.symm
  -- Prove UnaryRowEq for level-2 rows
  have hrow2_old : ∀ i k : ℕ, ∀ β ∈ Bfin, ∀ γ ∈ Bfin,
      UnaryRowEq cf.P₀ cf.Q₀ (Z_old i β k γ) (P₂_old i β k γ)
        (decide (List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P)) := by
    intro i k β hβ γ hγ
    have hβ_ne : β ≠ a := (Finset.mem_erase.mp hβ).1
    have hγ_ne : γ ≠ a := (Finset.mem_erase.mp hγ).1
    dsimp only [UnaryRowEq]
    ext z
    rw [coeff_finset_sum_X_pow_run]
    let u := List.replicate i a ++ [β] ++ List.replicate k a
    let w := u ++ [γ] ++ List.replicate z a
    have hbw : nonACount a w = 2 := by simp [w, u, hβ_ne, hγ_ne]
    have hlay2 := cf.nonALayer_char_2
    change nonALayer a (FPS.char C₀ : FPS A ℤ) 2 =
      nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
      nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 +
      nonALayer a P_fps 2 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 2 at hlay2
    simp only [hQ1_zero, hQ2_zero, mul_zero, add_zero] at hlay2
    have hcw := congrArg (fun F : FPS A ℤ => F.coeff w) hlay2
    rw [nonALayer_coeff, ite_eq_left hbw, FPS.char_coeff, add_coeff] at hcw
    have hterm1 : (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
        (if u ∈ cf.P then (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q).coeff z else 0) := by
      have hmul := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps
        (u := u) (v := List.replicate z a) hγ_ne 1 0
        (by simp [u, hβ_ne]) (nonACount_replicate_self a z)
      change (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
        P_fps.coeff u * Q_fps.coeff (List.replicate z a) at hmul
      rw [hmul]
      dsimp [P_fps, Q_fps]
      rw [FPS.char_coeff, FPS.char_coeff, coeff_finset_sum_X_pow_run]
      simp only [Finset.mem_coe, ← cf.hQ₀_iff]
      by_cases huP : u ∈ cf.P <;> by_cases hz : z ∈ cf.Q₀ <;> simp [huP, hz]
    have hterm2 : (nonALayer a P_fps 2 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff w =
        (((P₂_old i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) * (Polynomial.X - 1) *
          (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q)).coeff z := by
      rw [mul_assoc, hQ0_lay, ← evalPowFPS_X_sub_one a, ← map_mul]
      have hconv := nonALayer_mul_evalPowFPS_coeff a P_fps 2 (P₂_old i β k γ)
        (u ++ [γ]) (by simp [u, hβ_ne, hγ_ne])
        (fun m => by
          have := hP₂_old_iff i β k γ m
          simp only [u, List.append_assoc] at this ⊢
          simp only [this]; dsimp [P_fps]; rw [FPS.char_coeff]; simp)
        (Or.inr ⟨u, γ, hγ_ne, rfl⟩)
        ((Polynomial.X - 1) * (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q)) z
      simpa [w, u, List.append_assoc, mul_assoc] using hconv
    rw [hterm1, hterm2] at hcw
    have hw_eq : w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a := by
      dsimp [w, u]
    rw [hw_eq, ← hZ_old_iff i β k γ z] at hcw
    simp only [decide_eq_true_eq]
    have hlhs : ((if u ∈ cf.P then (1 : Polynomial ℤ) else 0) +
        ((P₂_old i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) * (Polynomial.X - 1)) *
        (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) =
        (if u ∈ cf.P then (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) else 0) +
        ((P₂_old i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) * (Polynomial.X - 1) *
          (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) := by
      by_cases hu : u ∈ cf.P <;> simp [hu, add_mul]
    rw [hlhs, Polynomial.coeff_add]
    change (((if u ∈ cf.P then cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q else 0).coeff z) +
        (((P₂_old i β k γ).sum fun m => (Polynomial.X : Polynomial ℤ) ^ m) * (Polynomial.X - 1) *
          cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q).coeff z) =
      if z ∈ Z_old i β k γ then 1 else 0
    by_cases hu : u ∈ cf.P
    · simp only [hu, ↓reduceIte] at hcw ⊢
      convert hcw.symm
    · simp only [hu, ↓reduceIte, Polynomial.coeff_zero, zero_add] at hcw ⊢
      convert hcw.symm
  -- Prove empty rows outside active prefixes
  have hunary_false_empty : ∀ (Y P₁ : Finset ℕ), UnaryRowEq cf.P₀ cf.Q₀ Y P₁ false →
      Y = ∅ ∧ P₁ = ∅ := by
    intro Y P₁ hre
    dsimp only [UnaryRowEq] at hre
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hre
    have hev := congrArg (Polynomial.eval (1 : ℤ)) hre
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      sub_self, mul_zero, zero_mul, Polynomial.eval_finsetSum, Polynomial.eval_X_pow, one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_one] at hev
    have hYc : Y.card = 0 := by exact_mod_cast hev.symm
    have hY0 : Y = ∅ := Finset.card_eq_zero.mp hYc
    rw [hY0, Finset.sum_empty] at hre
    have hQ0_ne : (cf.Q₀.sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) ≠ 0 := by
      intro h0
      have hq := congrArg (Polynomial.eval (1 : ℤ)) h0
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_X_pow, one_pow, Finset.sum_const,
        nsmul_eq_mul, mul_one, Polynomial.eval_zero] at hq
      have hQc : cf.Q₀.card = 0 := by exact_mod_cast hq
      have h0Q := cf.interval_fact.zero_mem_right hn1
      rw [Finset.card_eq_zero.mp hQc] at h0Q
      exact Finset.notMem_empty 0 h0Q
    have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_one,
        Polynomial.coeff_zero] at hc
      norm_num at hc
    have hP1p : (P₁.sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) = 0 := by
      rcases mul_eq_zero.mp hre with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_right hX1_ne
      · exact absurd h2 hQ0_ne
    have hP10 : P₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff k) hP1p
      rw [coeff_finset_sum_X_pow_run, ite_eq_left hk, Polynomial.coeff_zero] at hc
      omega
    exact ⟨hY0, hP10⟩
  have hrow1_empty : ∀ i ∉ cf.P₀, ∀ β ∈ Bfin, Y_old i β = ∅ ∧ P₁_old i β = ∅ := by
    intro i hi β hβ
    have hre := hrow1_old i β hβ
    rw [decide_eq_false hi] at hre
    exact hunary_false_empty _ _ hre
  have hrow2_empty : ∀ i k, ∀ β ∈ Bfin, ∀ γ ∈ Bfin,
      List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P →
      Z_old i β k γ = ∅ ∧ P₂_old i β k γ = ∅ := by
    intro i k β hβ γ hγ hnot
    have hre := hrow2_old i k β hβ γ hγ
    rw [decide_eq_false hnot] at hre
    exact hunary_false_empty _ _ hre
  -- Prove Layer 3 equivalence
  have hrow3_old : ∀ i k m q, ∀ β ∈ Bfin, ∀ γ ∈ Bfin, ∀ δ ∈ Bfin,
      List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
        List.replicate m a ++ [δ] ++ List.replicate q a ∈ C₀ ↔
      (m ∈ P₂_old i β k γ ∧ q ∈ cf.Q₀) := by
    intro i k m q β hβ γ hγ δ hδ
    have hβ_ne : β ≠ a := (Finset.mem_erase.mp hβ).1
    have hγ_ne : γ ≠ a := (Finset.mem_erase.mp hγ).1
    have hδ_ne : δ ≠ a := (Finset.mem_erase.mp hδ).1
    let u := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a
    let w := u ++ [δ] ++ List.replicate q a
    have hbw : nonACount a w = 3 := by simp [w, u, hβ_ne, hγ_ne, hδ_ne]
    have hlay3 := cf.nonALayer_char_3
    change nonALayer a (FPS.char C₀ : FPS A ℤ) 3 =
      nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
      nonALayer a P_fps 2 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 2 at hlay3
    rw [hQ1_zero, hQ2_zero, mul_zero, mul_zero, zero_add, add_zero] at hlay3
    have hcw := congrArg (fun F : FPS A ℤ => F.coeff w) hlay3
    rw [nonALayer_coeff, ite_eq_left hbw, FPS.char_coeff] at hcw
    have hmul := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps (u := u) (v := List.replicate q a) hδ_ne 2 0
      (by simp [u, hβ_ne, hγ_ne]) (nonACount_replicate_self a q)
    change (nonALayer a P_fps 2 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w =
      P_fps.coeff u * Q_fps.coeff (List.replicate q a) at hmul
    rw [hmul] at hcw
    have hw_eq : List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
        List.replicate m a ++ [δ] ++ List.replicate q a = w := by
      dsimp [w, u]
    rw [hw_eq]
    dsimp [P_fps, Q_fps, u] at hcw
    rw [FPS.char_coeff, FPS.char_coeff] at hcw
    simp only [Finset.mem_coe, ← hP₂_old_iff i β k γ m, ← cf.hQ₀_iff] at hcw
    change (if w ∈ C₀ then (1 : ℤ) else 0) =
      (if m ∈ P₂_old i β k γ then 1 else 0) * (if q ∈ cf.Q₀ then 1 else 0) at hcw
    constructor
    · intro hwC
      rw [ite_eq_left hwC] at hcw
      by_cases hm : m ∈ P₂_old i β k γ <;> by_cases hq : q ∈ cf.Q₀
      · exact ⟨hm, hq⟩
      · simp [hm, hq] at hcw
      · simp [hm, hq] at hcw
      · simp [hm, hq] at hcw
    · rintro ⟨hm, hq⟩
      by_contra hwC
      simp [hwC, hm, hq] at hcw
  -- Extract forced sets from `X`
  obtain ⟨P₀_l, hP₀_l⟩ : ∃ l : List ℕ, l.toFinset = cf.P₀ := ⟨cf.P₀.toList, by simp⟩
  obtain ⟨Q₀_l, hQ₀_l⟩ : ∃ l : List ℕ, l.toFinset = cf.Q₀ := ⟨cf.Q₀.toList, by simp⟩
  let X_fin : Finset (List A) := hXfin.toFinset
  have hX_fin_iff : ∀ w, w ∈ X_fin ↔ w ∈ X := fun w => hXfin.mem_toFinset
  let forcedY1 : ℕ → A → List ℕ := fun i β =>
    ((Finset.range (H + 1)).filter fun y =>
      List.replicate i a ++ [β] ++ List.replicate y a ∈ X_fin).toList
  let forcedK1 : ℕ → A → List ℕ := fun i β =>
    ((Finset.range (H + 1)).filter fun k =>
      ∃ w ∈ X_fin, ∃ γ ∈ Bfin, ∃ v : List A,
        w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ v).toList
  let forcedZ2 : ℕ → A → ℕ → A → List ℕ := fun i β k γ =>
    ((Finset.range (H + 1)).filter fun z =>
      List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a ∈ X_fin).toList
  let forcedM2 : ℕ → A → ℕ → A → List ℕ := fun i β k γ =>
    ((Finset.range (H + 1)).filter fun m =>
      ∃ δ ∈ Bfin, ∃ q ∈ Finset.range (H + 1),
        List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate q a ∈ X_fin).toList
  have hforcedY1_le : ∀ i β y, y ∈ forcedY1 i β → y ≤ H := fun i β y hy => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).1; rw [Finset.mem_range] at h1; omega
  have hforcedK1_le : ∀ i β k, k ∈ forcedK1 i β → k ≤ H := fun i β k hk => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hk)).1; rw [Finset.mem_range] at h1; omega
  have hforcedZ2_le : ∀ i β k γ z, z ∈ forcedZ2 i β k γ → z ≤ H := fun i β k γ z hz => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).1; rw [Finset.mem_range] at h1; omega
  have hforcedM2_le : ∀ i β k γ m, m ∈ forcedM2 i β k γ → m ≤ H := fun i β k γ m hm => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).1; rw [Finset.mem_range] at h1; omega
  have hforcedY1_sub : ∀ i β y, y ∈ forcedY1 i β → y ∈ Y_old i β := fun i β y hy => by
    have hw := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
    rw [hX_fin_iff] at hw
    exact (hY_old_iff i β y).mpr (hXC hw)
  have hforcedZ2_sub : ∀ i β k γ z, z ∈ forcedZ2 i β k γ → z ∈ Z_old i β k γ := fun i β k γ z hz => by
    have hw := (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2
    rw [hX_fin_iff] at hw
    exact (hZ_old_iff i β k γ z).mpr (hXC hw)
  have hforcedM2_sub : ∀ i β k γ m, β ∈ Bfin → γ ∈ Bfin →
      m ∈ forcedM2 i β k γ → m ∈ P₂_old i β k γ := by
    intro i β k γ m hβ hγ hm
    obtain ⟨δ, hδ, q, _, hwX⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).2
    rw [hX_fin_iff] at hwX
    exact ((hrow3_old i k m q β hβ γ hγ δ hδ).mp (hXC hwX)).1
  have hforcedK1_sub : ∀ i β k, β ∈ Bfin → k ∈ forcedK1 i β → k ∈ P₁_old i β := by
    intro i β k hβ hk
    obtain ⟨w, hwX, γ, hγ, v, hw_eq⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hk)).2
    rw [hX_fin_iff] at hwX
    have hwC := hXC hwX
    have hcw := cf.nonACount_le_three hwC
    have hβ_ne : β ≠ a := (Finset.mem_erase.mp hβ).1
    have hγ_ne : γ ≠ a := (Finset.mem_erase.mp hγ).1
    have hv_deg : nonACount a v ≤ 1 := by
      have := congrArg (nonACount a) hw_eq
      simp only [nonACount_append, nonACount_replicate_self, nonACount_singleton_of_ne hβ_ne,
        nonACount_singleton_of_ne hγ_ne] at this
      omega
    rcases (by omega : nonACount a v = 0 ∨ nonACount a v = 1) with hv0 | hv1
    · obtain ⟨z, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a v).mp hv0
      have hz : z ∈ Z_old i β k γ := (hZ_old_iff i β k γ z).mpr (hw_eq ▸ hwC)
      by_contra hnot
      have hnotP : List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P := fun hm =>
        hnot ((hP₁_old_iff i β k).mpr hm)
      have hem := (hrow2_empty i k β hβ γ hγ hnotP).1
      rw [hem] at hz
      exact Finset.notMem_empty z hz
    · have hlen_wr := wordRuns_length a v
      have hsnd_wr := wordRuns_snd_length a v
      have hbuild := buildWordFromRuns_wordRuns a v
      have hbs_ne := wordRuns_mem_snd_ne a v
      rcases hwr : wordRuns a v with ⟨rs, bs⟩
      rw [hwr] at hlen_wr hsnd_wr hbuild hbs_ne
      rcases bs with _ | ⟨δ, _ | ⟨ε, bs2⟩⟩
      · simp at hsnd_wr; omega
      · rcases rs with _ | ⟨m, _ | ⟨q, _ | ⟨z, rs3⟩⟩⟩
        · simp at hlen_wr
        · simp at hlen_wr
        · have hv_eq : v = List.replicate m a ++ [δ] ++ List.replicate q a := by
            rw [← hbuild]; simp [buildWordFromRuns, List.append_assoc]
          have hδ_fin : δ ∈ Bfin := Finset.mem_erase.mpr ⟨hbs_ne δ (by simp), Finset.mem_univ _⟩
          have hw_eq2 : w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
              List.replicate m a ++ [δ] ++ List.replicate q a := by
            rw [hw_eq, hv_eq]; simp [List.append_assoc]
          have hm : m ∈ P₂_old i β k γ :=
            ((hrow3_old i k m q β hβ γ hγ δ hδ_fin).mp (hw_eq2 ▸ hwC)).1
          by_contra hnot
          have hnotP : List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P := fun hm' =>
            hnot ((hP₁_old_iff i β k).mpr hm')
          have hem := (hrow2_empty i k β hβ γ hγ hnotP).2
          rw [hem] at hm
          exact Finset.notMem_empty m hm
        · simp at hlen_wr
      · simp at hsnd_wr; omega
  -- Level-1 compressed rows
  have hsol1_exists : ∀ i ∈ cf.P₀, ∀ β ∈ Bfin,
      ∃ Y P₁ : List ℕ,
        solveUnaryRow ⟨n, P₀_l, Q₀_l, true, forcedK1 i β, forcedY1 i β⟩ = some (Y, P₁) ∧
        UnaryRowEq cf.P₀ cf.Q₀ Y.toFinset P₁.toFinset true ∧
        (∀ y ∈ forcedY1 i β, y ∈ Y.toFinset) ∧
        (∀ k ∈ forcedK1 i β, k ∈ P₁.toFinset) ∧
        (∀ y ∈ Y.toFinset, y ≤ H + n) ∧
        (∀ k ∈ P₁.toFinset, k ≤ H + n - 1) := by
    intro i hi β hβ
    have hre := hrow1_old i β hβ
    rw [decide_eq_true hi] at hre
    exact solve_unary_row_opaque hn1 hH1 P₀_l Q₀_l (forcedK1 i β) (forcedY1 i β)
      hP₀_l hQ₀_l cf.interval_fact (hforcedK1_le i β) (hforcedY1_le i β)
      (Y_old i β) (P₁_old i β) hre (fun k hk => hforcedK1_sub i β k hβ hk) (hforcedY1_sub i β)
  let Y_new : ℕ → A → Finset ℕ := fun i β =>
    if ((forcedK1 i β).isEmpty && (forcedY1 i β).all (fun y => decide (y ∈ cf.Q₀))) then cf.Q₀
    else ((solveUnaryRow ⟨n, P₀_l, Q₀_l, true, forcedK1 i β, forcedY1 i β⟩).getD ([], [])).1.toFinset
  let P₁_new : ℕ → A → Finset ℕ := fun i β =>
    if ((forcedK1 i β).isEmpty && (forcedY1 i β).all (fun y => decide (y ∈ cf.Q₀))) then ∅
    else ((solveUnaryRow ⟨n, P₀_l, Q₀_l, true, forcedK1 i β, forcedY1 i β⟩).getD ([], [])).2.toFinset
  have hrow1_new : ∀ i ∈ cf.P₀, ∀ β ∈ Bfin,
      UnaryRowEq cf.P₀ cf.Q₀ (Y_new i β) (P₁_new i β) true ∧
      (∀ y ∈ forcedY1 i β, y ∈ Y_new i β) ∧
      (∀ k ∈ forcedK1 i β, k ∈ P₁_new i β) ∧
      (∀ y ∈ Y_new i β, y ≤ H + n) ∧
      (∀ k ∈ P₁_new i β, k ≤ H + n - 1) := by
    intro i hi β hβ
    by_cases htriv : ((forcedK1 i β).isEmpty && (forcedY1 i β).all (fun y => decide (y ∈ cf.Q₀))) = true
    · simp only [Y_new, P₁_new, htriv, ↓reduceIte]
      simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at htriv
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [UnaryRowEq]
      · exact htriv.2
      · intro k hk; rw [htriv.1] at hk; simp at hk
      · intro y hy; have := cf.interval_fact.lt_of_mem_right hn1 hy; omega
      · intro k hk; simp at hk
    · have htriv_f : ((forcedK1 i β).isEmpty && (forcedY1 i β).all (fun y => decide (y ∈ cf.Q₀))) = false :=
        Bool.eq_false_iff.mpr htriv
      simp only [Y_new, P₁_new, htriv_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Y, P₁, hsol, hEq, hY, hK, hbY, hbK⟩ := hsol1_exists i hi β hβ
      rw [hsol, Option.getD_some]
      exact ⟨hEq, hY, hK, hbY, hbK⟩
  -- Level-2 compressed rows
  have hsol2_exists : ∀ i ∈ cf.P₀, ∀ β ∈ Bfin, ∀ k ∈ P₁_old i β, ∀ γ ∈ Bfin,
      ∃ Z P₂ : List ℕ,
        solveUnaryRow ⟨n, P₀_l, Q₀_l, true, forcedM2 i β k γ, forcedZ2 i β k γ⟩ = some (Z, P₂) ∧
        UnaryRowEq cf.P₀ cf.Q₀ Z.toFinset P₂.toFinset true ∧
        (∀ z ∈ forcedZ2 i β k γ, z ∈ Z.toFinset) ∧
        (∀ m ∈ forcedM2 i β k γ, m ∈ P₂.toFinset) ∧
        (∀ z ∈ Z.toFinset, z ≤ H + n) ∧
        (∀ m ∈ P₂.toFinset, m ≤ H + n - 1) := by
    intro i _ β hβ k hk γ hγ
    have hre := hrow2_old i k β hβ γ hγ
    have hkP : List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := (hP₁_old_iff i β k).mp hk
    rw [decide_eq_true hkP] at hre
    exact solve_unary_row_opaque hn1 hH1 P₀_l Q₀_l (forcedM2 i β k γ) (forcedZ2 i β k γ)
      hP₀_l hQ₀_l cf.interval_fact (hforcedM2_le i β k γ) (hforcedZ2_le i β k γ)
      (Z_old i β k γ) (P₂_old i β k γ) hre
      (fun m hm => hforcedM2_sub i β k γ m hβ hγ hm) (hforcedZ2_sub i β k γ)
  let useTriv2 : ℕ → A → ℕ → A → Bool := fun i β k γ =>
    !decide (k ∈ P₁_old i β) ||
    ((forcedM2 i β k γ).isEmpty && (forcedZ2 i β k γ).all (fun z => decide (z ∈ cf.Q₀)))
  let Z_new : ℕ → A → ℕ → A → Finset ℕ := fun i β k γ =>
    if useTriv2 i β k γ then cf.Q₀
    else ((solveUnaryRow ⟨n, P₀_l, Q₀_l, true, forcedM2 i β k γ, forcedZ2 i β k γ⟩).getD ([], [])).1.toFinset
  let P₂_new : ℕ → A → ℕ → A → Finset ℕ := fun i β k γ =>
    if useTriv2 i β k γ then ∅
    else ((solveUnaryRow ⟨n, P₀_l, Q₀_l, true, forcedM2 i β k γ, forcedZ2 i β k γ⟩).getD ([], [])).2.toFinset
  have hrow2_new : ∀ i ∈ cf.P₀, ∀ β ∈ Bfin, ∀ k : ℕ, ∀ γ ∈ Bfin,
      UnaryRowEq cf.P₀ cf.Q₀ (Z_new i β k γ) (P₂_new i β k γ) true ∧
      (∀ z ∈ forcedZ2 i β k γ, z ∈ Z_new i β k γ) ∧
      (∀ m ∈ forcedM2 i β k γ, m ∈ P₂_new i β k γ) ∧
      (∀ z ∈ Z_new i β k γ, z ≤ H + n) ∧
      (∀ m ∈ P₂_new i β k γ, m ≤ H + n - 1) ∧
      (d ≤ 1 → P₂_new i β k γ = ∅) := by
    intro i _ β hβ k γ hγ
    have hP₂_empty_of_d1 : d ≤ 1 → P₂_old i β k γ = ∅ := by
      intro hd1
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hmP := (hP₂_old_iff i β k γ m).mp hm
      have hβ_ne : β ≠ a := (Finset.mem_erase.mp hβ).1
      have hγ_ne : γ ≠ a := (Finset.mem_erase.mp hγ).1
      have h0 := coeff_eq_zero_of_nonADeg_lt a cf.isPoly_P
        (w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a)
        (by
          have hnc : nonACount a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
              List.replicate m a) = 2 := by simp [hβ_ne, hγ_ne]
          dsimp [d, P_fps] at hd1
          omega)
      rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmP)] at h0
      omega
    have hk_triv_of_d1 : d ≤ 1 → k ∈ P₁_old i β →
        ((forcedM2 i β k γ).isEmpty && (forcedZ2 i β k γ).all (fun z => decide (z ∈ cf.Q₀))) = true := by
      intro hd1 hkP
      have hP₂0 := hP₂_empty_of_d1 hd1
      have hre := hrow2_old i k β hβ γ hγ
      have hkP' : List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P := (hP₁_old_iff i β k).mp hkP
      rw [decide_eq_true hkP'] at hre
      dsimp only [UnaryRowEq] at hre
      rw [ite_eq_left rfl, hP₂0, Finset.sum_empty, zero_mul, add_zero] at hre
      have hZ_eq : Z_old i β k γ = cf.Q₀ := by
        ext z
        have hc := congrArg (fun f : Polynomial ℤ => f.coeff z) hre
        rw [one_mul, coeff_finset_sum_X_pow_run, coeff_finset_sum_X_pow_run] at hc
        by_cases h1 : z ∈ cf.Q₀ <;> by_cases h2 : z ∈ Z_old i β k γ <;> simp [h1, h2] at hc ⊢
      rw [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true]
      refine ⟨?_, ?_⟩
      · cases hm_eq : forcedM2 i β k γ with
        | nil => rfl
        | cons m ms =>
          have hm_mem := hforcedM2_sub i β k γ m hβ hγ (by rw [hm_eq]; simp)
          rw [hP₂0] at hm_mem
          exact absurd hm_mem (Finset.notMem_empty m)
      · intro z hz
        rw [decide_eq_true_eq, ← hZ_eq]
        exact hforcedZ2_sub i β k γ z hz
    by_cases htriv : useTriv2 i β k γ = true
    · simp only [Z_new, P₂_new, htriv, ↓reduceIte]
      dsimp only [useTriv2] at htriv
      rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
        List.isEmpty_iff, List.all_eq_true] at htriv
      refine ⟨by simp [UnaryRowEq], ?_, ?_, ?_, fun m hm => by simp at hm, fun _ => trivial⟩
      · intro z hz
        rcases htriv with hk_not | ⟨_, hzQ⟩
        · exfalso
          have hz_old := hforcedZ2_sub i β k γ z hz
          have hk_notP : List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P := fun hm =>
            hk_not ((hP₁_old_iff i β k).mpr hm)
          rw [(hrow2_empty i k β hβ γ hγ hk_notP).1] at hz_old
          exact Finset.notMem_empty z hz_old
        · exact decide_eq_true_eq.mp (hzQ z hz)
      · intro m hm
        rcases htriv with hk_not | ⟨hm_nil, _⟩
        · exfalso
          have hm_old := hforcedM2_sub i β k γ m hβ hγ hm
          have hk_notP : List.replicate i a ++ [β] ++ List.replicate k a ∉ cf.P := fun hm' =>
            hk_not ((hP₁_old_iff i β k).mpr hm')
          rw [(hrow2_empty i k β hβ γ hγ hk_notP).2] at hm_old
          exact Finset.notMem_empty m hm_old
        · rw [hm_nil] at hm; simp at hm
      · intro z hz; have := cf.interval_fact.lt_of_mem_right hn1 hz; omega
    · have htriv_f : useTriv2 i β k γ = false := Bool.eq_false_iff.mpr htriv
      simp only [Z_new, P₂_new, htriv_f, Bool.false_eq_true, ↓reduceIte]
      have hkP : k ∈ P₁_old i β := by
        by_contra hnot
        have : useTriv2 i β k γ = true := by simp [useTriv2, hnot]
        rw [this] at htriv_f; simp at htriv_f
      have hiP : i ∈ cf.P₀ := by
        by_contra hnot
        have hem := (hrow1_empty i hnot β hβ).2
        rw [hem] at hkP
        exact Finset.notMem_empty k hkP
      obtain ⟨Z, P₂, hsol, hEq, hZ, hM, hbZ, hbM⟩ := hsol2_exists i hiP β hβ k hkP γ hγ
      rw [hsol, Option.getD_some]
      refine ⟨hEq, hZ, hM, hbZ, hbM, ?_⟩
      intro hd1
      exfalso
      have hkt := hk_triv_of_d1 hd1 hkP
      have : useTriv2 i β k γ = true := by simp [useTriv2, hkt]
      rw [this] at htriv_f; simp at htriv_f
  -- Assemble finite `P_fin` and `Q_fin`
  let P_fin : Finset (List A) :=
    (cf.P₀.image fun i => List.replicate i a) ∪
    (cf.P₀.biUnion fun i => Bfin.biUnion fun β =>
      (P₁_new i β).image fun k => List.replicate i a ++ [β] ++ List.replicate k a) ∪
    (cf.P₀.biUnion fun i => Bfin.biUnion fun β => (P₁_new i β).biUnion fun k =>
      Bfin.biUnion fun γ => (P₂_new i β k γ).image fun m =>
        List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a)
  let Q_fin : Finset (List A) := cf.Q₀.image fun q => List.replicate q a
  have hP0_mem : [] ∈ P_fin := by
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨0, cf.interval_fact.zero_mem_left hn1, rfl⟩
  have hQ0_mem : [] ∈ Q_fin := Finset.mem_image.mpr ⟨0, cf.interval_fact.zero_mem_right hn1, rfl⟩
  have hP_char : (FPS.char (P_fin : Set (List A)) : FPS A ℤ) =
      (∑ i ∈ cf.P₀, FPS.single (List.replicate i a) 1) +
      (∑ i ∈ cf.P₀, ∑ β ∈ Bfin,
        FPS.single (List.replicate i a ++ [β]) 1 *
          (∑ k ∈ P₁_new i β, FPS.single (List.replicate k a) 1)) +
      (∑ i ∈ cf.P₀, ∑ β ∈ Bfin, ∑ k ∈ P₁_new i β, ∑ γ ∈ Bfin,
        FPS.single (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]) 1 *
          (∑ m ∈ P₂_new i β k γ, FPS.single (List.replicate m a) 1)) := by
    rw [fps_char_finset_eq_sum_run]
    have hdisj12 : Disjoint
        ((cf.P₀.image fun i => List.replicate i a) ∪
          (cf.P₀.biUnion fun i => Bfin.biUnion fun β =>
            (P₁_new i β).image fun k => List.replicate i a ++ [β] ++ List.replicate k a))
        (cf.P₀.biUnion fun i => Bfin.biUnion fun β => (P₁_new i β).biUnion fun k =>
          Bfin.biUnion fun γ => (P₂_new i β k γ).image fun m =>
            List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate m a) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hw1 hw2
      rcases hw2 with ⟨i₂, _, β₂, hβ₂, k₂, _, γ₂, hγ₂, m₂, _, rfl⟩
      rcases hw1 with ⟨i₁, _, heq⟩ | ⟨i₁, _, β₁, hβ₁, k₁, _, heq⟩
      · have hc := congrArg (nonACount a) heq
        simp [(Finset.mem_erase.mp hβ₂).1, (Finset.mem_erase.mp hγ₂).1] at hc
      · have hc := congrArg (nonACount a) heq
        simp [(Finset.mem_erase.mp hβ₁).1, (Finset.mem_erase.mp hβ₂).1,
          (Finset.mem_erase.mp hγ₂).1] at hc
    have hdisj01 : Disjoint (cf.P₀.image fun i => List.replicate i a)
        (cf.P₀.biUnion fun i => Bfin.biUnion fun β =>
          (P₁_new i β).image fun k => List.replicate i a ++ [β] ++ List.replicate k a) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_image, Finset.mem_biUnion] at hw1 hw2
      rcases hw1 with ⟨i₁, _, rfl⟩
      rcases hw2 with ⟨i₂, _, β₂, hβ₂, k₂, _, heq⟩
      have hc := congrArg (nonACount a) heq
      simp [(Finset.mem_erase.mp hβ₂).1] at hc
    rw [Finset.sum_union hdisj12, Finset.sum_union hdisj01]
    congr 1
    · congr 1
      · rw [Finset.sum_image]
        intro i₁ _ i₂ _ h; simpa using h
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_image]
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [FPS.single_mul_single, one_mul]
            · intro k₁ _ k₂ _ heq
              have := congrArg List.length heq
              simp only [List.length_append, List.length_replicate, List.length_singleton] at this
              omega
          · intro β₁ hβ₁ β₂ hβ₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro w hw1 hw2; simp only [Finset.mem_image] at hw1 hw2
            rcases hw1 with ⟨k₁, _, rfl⟩; rcases hw2 with ⟨k₂, _, heq⟩
            exact hne (word1_inj_run (Finset.mem_erase.mp hβ₂).1 (Finset.mem_erase.mp hβ₁).1 heq).2.1.symm
        · intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro w hw1 hw2; simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
          rcases hw1 with ⟨β₁, hβ₁, k₁, _, rfl⟩; rcases hw2 with ⟨β₂, hβ₂, k₂, _, heq⟩
          exact hne (word1_inj_run (Finset.mem_erase.mp hβ₂).1 (Finset.mem_erase.mp hβ₁).1 heq).1.symm
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun β hβ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun γ _ => ?_
              rw [Finset.sum_image]
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
                rw [FPS.single_mul_single, one_mul, List.append_assoc]
              · intro m₁ _ m₂ _ heq
                have := congrArg List.length heq
                simp only [List.length_append, List.length_replicate, List.length_singleton] at this
                omega
            · intro γ₁ hγ₁ γ₂ hγ₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro w hw1 hw2; simp only [Finset.mem_image] at hw1 hw2
              rcases hw1 with ⟨m₁, _, rfl⟩; rcases hw2 with ⟨m₂, _, heq⟩
              exact hne (word2_inj_run (Finset.mem_erase.mp hβ).1 (Finset.mem_erase.mp hβ).1
                (Finset.mem_erase.mp hγ₂).1 (Finset.mem_erase.mp hγ₁).1 heq).2.2.2.1.symm
          · intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro w hw1 hw2; simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
            rcases hw1 with ⟨γ₁, hγ₁, m₁, _, rfl⟩; rcases hw2 with ⟨γ₂, hγ₂, m₂, _, heq⟩
            exact hne (word2_inj_run (Finset.mem_erase.mp hβ).1 (Finset.mem_erase.mp hβ).1
              (Finset.mem_erase.mp hγ₂).1 (Finset.mem_erase.mp hγ₁).1 heq).2.2.1.symm
        · intro β₁ hβ₁ β₂ hβ₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro w hw1 hw2; simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
          rcases hw1 with ⟨k₁, _, γ₁, hγ₁, m₁, _, rfl⟩; rcases hw2 with ⟨k₂, _, γ₂, hγ₂, m₂, _, heq⟩
          exact hne (word2_inj_run (Finset.mem_erase.mp hβ₂).1 (Finset.mem_erase.mp hβ₁).1
            (Finset.mem_erase.mp hγ₂).1 (Finset.mem_erase.mp hγ₁).1 heq).2.1.symm
      · intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro w hw1 hw2; simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
        rcases hw1 with ⟨β₁, hβ₁, k₁, _, γ₁, hγ₁, m₁, _, rfl⟩
        rcases hw2 with ⟨β₂, hβ₂, k₂, _, γ₂, hγ₂, m₂, _, heq⟩
        exact hne (word2_inj_run (Finset.mem_erase.mp hβ₂).1 (Finset.mem_erase.mp hβ₁).1
          (Finset.mem_erase.mp hγ₂).1 (Finset.mem_erase.mp hγ₁).1 heq).1.symm
  have hQ_char : (FPS.char (Q_fin : Set (List A)) : FPS A ℤ) =
      ∑ q ∈ cf.Q₀, FPS.single (List.replicate q a) 1 := by
    rw [fps_char_finset_eq_sum_run, Finset.sum_image]
    intro q₁ _ q₂ _ h; simpa using h
  let F : FPS A ℤ := 1 + (FPS.char (P_fin : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
    FPS.char (Q_fin : Set (List A))
  have hF_coeff : ∀ w : List A,
      (F.coeff w = 0 ∨ F.coeff w = 1) ∧
      (F.coeff w = 1 ↔
        (w = List.replicate n a) ∨
        (∃ i ∈ cf.P₀, ∃ β ∈ Bfin, ∃ y ∈ Y_new i β,
           w = List.replicate i a ++ [β] ++ List.replicate y a) ∨
        (∃ i ∈ cf.P₀, ∃ β ∈ Bfin, ∃ k ∈ P₁_new i β, ∃ γ ∈ Bfin, ∃ z ∈ Z_new i β k γ,
           w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a) ∨
        (∃ i ∈ cf.P₀, ∃ β ∈ Bfin, ∃ k ∈ P₁_new i β, ∃ γ ∈ Bfin, ∃ m ∈ P₂_new i β k γ,
           ∃ δ ∈ Bfin, ∃ q ∈ cf.Q₀,
           w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
             List.replicate m a ++ [δ] ++ List.replicate q a)) := by
    intro w
    dsimp only [F]
    rw [hP_char, hQ_char]
    exact fps_cap3_unary_factor_coeff a cf.interval_fact P₁_new Y_new P₂_new Z_new
      (fun i hi β hβ => (hrow1_new i hi β hβ).1)
      (fun i hi β hβ k _ γ hγ => (hrow2_new i hi β hβ k γ hγ).1) w
  have h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1 := fun w => (hF_coeff w).1
  obtain ⟨hCfin, hCmax, _⟩ := char_maximalCode_of_factorization P_fin Q_fin hP0_mem hQ0_mem h01
  let C : Set (List A) := {w | F.coeff w = 1}
  refine ⟨C, hCfin, hCmax, ?_, ?_, ?_, ?_⟩
  · -- `X ⊆ C`
    intro w hwX
    have hwC₀ := hXC hwX
    have hcw := cf.nonACount_le_three hwC₀
    have hw_len_run := maxARun_le_heightBound (a := a) hXfin hwX
    have hlen_wr := wordRuns_length a w
    have hsnd_wr := wordRuns_snd_length a w
    have hbuild := buildWordFromRuns_wordRuns a w
    have hbs_ne := wordRuns_mem_snd_ne a w
    rcases hwr : wordRuns a w with ⟨rs, bs⟩
    rw [hwr] at hlen_wr hsnd_wr hbuild hbs_ne
    have hrs_le : ∀ r ∈ rs, r ≤ H := by
      intro r hr
      have hr' := mem_wordRuns_le_maxARun (a := a) (w := w) (by rw [hwr]; exact hr)
      omega
    change F.coeff w = 1
    rw [(hF_coeff w).2]
    rcases bs with _ | ⟨β, _ | ⟨γ, _ | ⟨δ, bs3⟩⟩⟩
    · have h0 : nonACount a w = 0 := by simp at hsnd_wr; omega
      obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp h0
      have hk := (cf.pure_mem_iff k).mp hwC₀
      left; rw [hk]
    · rcases rs with _ | ⟨i, _ | ⟨y, _ | ⟨z, rs3⟩⟩⟩ <;> simp at hlen_wr
      have hw_eq : w = List.replicate i a ++ [β] ++ List.replicate y a := by
        rw [← hbuild]; simp [buildWordFromRuns, List.append_assoc]
      have hβ_fin : β ∈ Bfin := Finset.mem_erase.mpr ⟨hbs_ne β (by simp), Finset.mem_univ _⟩
      have hiP : i ∈ cf.P₀ := by
        by_contra hnot
        have hy_old := (hY_old_iff i β y).mpr (hw_eq ▸ hwC₀)
        rw [(hrow1_empty i hnot β hβ_fin).1] at hy_old
        exact Finset.notMem_empty y hy_old
      have hy_le : y ≤ H := hrs_le y (by simp)
      have hy_f : y ∈ forcedY1 i β := by
        rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, (hX_fin_iff _).mpr (hw_eq ▸ hwX)⟩
      right; left
      exact ⟨i, hiP, β, hβ_fin, y, (hrow1_new i hiP β hβ_fin).2.1 y hy_f, hw_eq⟩
    · rcases rs with _ | ⟨i, _ | ⟨k, _ | ⟨z, _ | ⟨r4, rs4⟩⟩⟩⟩ <;> simp at hlen_wr
      have hw_eq : w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a := by
        rw [← hbuild]; simp [buildWordFromRuns, List.append_assoc]
      have hβ_fin : β ∈ Bfin := Finset.mem_erase.mpr ⟨hbs_ne β (by simp), Finset.mem_univ _⟩
      have hγ_fin : γ ∈ Bfin := Finset.mem_erase.mpr ⟨hbs_ne γ (by simp), Finset.mem_univ _⟩
      have hk_le : k ≤ H := hrs_le k (by simp)
      have hz_le : z ≤ H := hrs_le z (by simp)
      have hk_f : k ∈ forcedK1 i β := by
        rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, w, (hX_fin_iff w).mpr hwX, γ, hγ_fin, List.replicate z a, by
          rw [hw_eq]⟩
      have hk_old : k ∈ P₁_old i β := hforcedK1_sub i β k hβ_fin hk_f
      have hiP : i ∈ cf.P₀ := by
        by_contra hnot
        rw [(hrow1_empty i hnot β hβ_fin).2] at hk_old
        exact Finset.notMem_empty k hk_old
      have hz_f : z ∈ forcedZ2 i β k γ := by
        rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, (hX_fin_iff _).mpr (hw_eq ▸ hwX)⟩
      right; right; left
      exact ⟨i, hiP, β, hβ_fin, k, (hrow1_new i hiP β hβ_fin).2.2.1 k hk_f, γ, hγ_fin,
        z, (hrow2_new i hiP β hβ_fin k γ hγ_fin).2.1 z hz_f, hw_eq⟩
    · change (β :: γ :: δ :: bs3).length = nonACount a w at hsnd_wr
      simp only [List.length_cons] at hsnd_wr
      have hbs3_nil : bs3 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hbs3_nil
      rcases rs with _ | ⟨i, _ | ⟨k, _ | ⟨m, _ | ⟨q, _ | ⟨r5, rs5⟩⟩⟩⟩⟩ <;> simp at hlen_wr
      have hw_eq : w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate q a := by
        rw [← hbuild]; simp [buildWordFromRuns, List.append_assoc]
      have hβ_fin : β ∈ Bfin := Finset.mem_erase.mpr ⟨hbs_ne β (by simp), Finset.mem_univ _⟩
      have hγ_fin : γ ∈ Bfin := Finset.mem_erase.mpr ⟨hbs_ne γ (by simp), Finset.mem_univ _⟩
      have hδ_fin : δ ∈ Bfin := Finset.mem_erase.mpr ⟨hbs_ne δ (by simp), Finset.mem_univ _⟩
      have hk_le : k ≤ H := hrs_le k (by simp)
      have hm_le : m ≤ H := hrs_le m (by simp)
      have hq_le : q ≤ H := hrs_le q (by simp)
      have hk_f : k ∈ forcedK1 i β := by
        rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, w, (hX_fin_iff w).mpr hwX, γ, hγ_fin,
          List.replicate m a ++ [δ] ++ List.replicate q a, by rw [hw_eq]; simp [List.append_assoc]⟩
      have hk_old : k ∈ P₁_old i β := hforcedK1_sub i β k hβ_fin hk_f
      have hiP : i ∈ cf.P₀ := by
        by_contra hnot
        rw [(hrow1_empty i hnot β hβ_fin).2] at hk_old
        exact Finset.notMem_empty k hk_old
      have hmq := (hrow3_old i k m q β hβ_fin γ hγ_fin δ hδ_fin).mp (hw_eq ▸ hwC₀)
      have hm_f : m ∈ forcedM2 i β k γ := by
        rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, δ, hδ_fin, q, Finset.mem_range.mpr (by omega),
          (hX_fin_iff _).mpr (hw_eq ▸ hwX)⟩
      right; right; right
      exact ⟨i, hiP, β, hβ_fin, k, (hrow1_new i hiP β hβ_fin).2.2.1 k hk_f, γ, hγ_fin,
        m, (hrow2_new i hiP β hβ_fin k γ hγ_fin).2.2.1 m hm_f, δ, hδ_fin, q, hmq.2, hw_eq⟩
  · -- `∀ w ∈ C, nonACount a w ≤ max 2 (d + 1)`
    intro w hwC
    have hcoeff := (hF_coeff w).2.mp hwC
    rcases hcoeff with rfl | ⟨i, _, β, hβ, y, _, rfl⟩ |
        ⟨i, _, β, hβ, k, _, γ, hγ, z, _, rfl⟩ |
        ⟨i, hi, β, hβ, k, _, γ, hγ, m, hm, δ, hδ, q, _, rfl⟩
    · simp
    · simp [(Finset.mem_erase.mp hβ).1]
    · simp [(Finset.mem_erase.mp hβ).1, (Finset.mem_erase.mp hγ).1]
    · by_cases hd1 : d ≤ 1
      · exfalso
        have hP₂0 := (hrow2_new i hi β hβ k γ hγ).2.2.2.2.2 hd1
        rw [hP₂0] at hm
        exact Finset.notMem_empty m hm
      · dsimp [d, P_fps] at hd1
        have h3 : 3 ≤ max 2 (nonADeg a (FPS.char (cf.P : Set (List A))) + 1) := by omega
        have hnc : nonACount a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate q a) = 3 := by
          simp [(Finset.mem_erase.mp hβ).1, (Finset.mem_erase.mp hγ).1,
            (Finset.mem_erase.mp hδ).1]
        omega
  · -- `List.replicate n a ∈ C`
    change F.coeff (List.replicate n a) = 1
    exact (hF_coeff _).2.mpr (Or.inl rfl)
  · -- `∀ w ∈ C, maxARun a w ≤ H + n`
    intro w hwC
    have hcoeff := (hF_coeff w).2.mp hwC
    rcases hcoeff with rfl | ⟨i, hi, β, hβ, y, hy, rfl⟩ |
        ⟨i, hi, β, hβ, k, hk, γ, hγ, z, hz, rfl⟩ |
        ⟨i, hi, β, hβ, k, hk, γ, hγ, m, hm, δ, hδ, q, hq, rfl⟩
    · simp; omega
    · have hi_lt := cf.interval_fact.lt_of_mem_left hn1 hi
      have hy_le := (hrow1_new i hi β hβ).2.2.2.1 y hy
      rw [List.append_assoc, List.singleton_append, maxARun_append_nonA (Finset.mem_erase.mp hβ).1]
      simp only [maxARun_replicate_self]
      omega
    · have hi_lt := cf.interval_fact.lt_of_mem_left hn1 hi
      have hk_le := (hrow1_new i hi β hβ).2.2.2.2 k hk
      have hz_le := (hrow2_new i hi β hβ k γ hγ).2.2.2.1 z hz
      have hβ_ne := (Finset.mem_erase.mp hβ).1
      have hγ_ne := (Finset.mem_erase.mp hγ).1
      rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate z a =
          List.replicate i a ++ β :: (List.replicate k a ++ γ :: List.replicate z a) by
          simp [List.append_assoc]]
      rw [maxARun_append_nonA hβ_ne, maxARun_append_nonA hγ_ne]
      simp only [maxARun_replicate_self]
      omega
    · have hi_lt := cf.interval_fact.lt_of_mem_left hn1 hi
      have hk_le := (hrow1_new i hi β hβ).2.2.2.2 k hk
      have hm_le := (hrow2_new i hi β hβ k γ hγ).2.2.2.2.1 m hm
      have hq_lt := cf.interval_fact.lt_of_mem_right hn1 hq
      have hβ_ne := (Finset.mem_erase.mp hβ).1
      have hγ_ne := (Finset.mem_erase.mp hγ).1
      have hδ_ne := (Finset.mem_erase.mp hδ).1
      rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate q a =
          List.replicate i a ++ β :: (List.replicate k a ++ γ ::
            (List.replicate m a ++ δ :: List.replicate q a)) by simp [List.append_assoc]]
      rw [maxARun_append_nonA hβ_ne, maxARun_append_nonA hγ_ne, maxARun_append_nonA hδ_ne]
      simp only [maxARun_replicate_self]
      omega

/-- Helper: `nonADeg a P + nonADeg a Q ≤ 1` whenever all words in `C` have `nonACount a w ≤ 2`. -/
private lemma deg_sum_le_one_of_cap2 {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {C : Set (List A)} (cf : CubicFactorization A a C)
    (hcap2 : ∀ w ∈ C, nonACount a w ≤ 2) (β : A) (hβ : β ≠ a) :
    nonADeg a (FPS.char (cf.P : Set (List A))) + nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1 := by
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  let d := nonADeg a P_fps
  let e := nonADeg a Q_fps
  have hde : d + e ≤ 2 := cf.deg_sum_le
  by_contra hgt
  have hde2 : d + e = 2 := by
    have hgt' : ¬ (nonADeg a P_fps + nonADeg a Q_fps ≤ 1) := hgt
    omega
  have hP_ne : P_fps ≠ 0 := by
    intro h0
    have hc := congrArg (fun F : FPS A ℤ => F.coeff []) h0
    change P_fps.coeff [] = (0 : FPS A ℤ).coeff [] at hc
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hP0), zero_coeff] at hc
    omega
  have hQ_ne : Q_fps ≠ 0 := by
    intro h0
    have hc := congrArg (fun F : FPS A ℤ => F.coeff []) h0
    change Q_fps.coeff [] = (0 : FPS A ℤ).coeff [] at hc
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hQ0), zero_coeff] at hc
    omega
  have hPd_ne := nonALayer_nonADeg_ne_zero a cf.isPoly_P hP_ne
  have hQe_ne := nonALayer_nonADeg_ne_zero a cf.isPoly_Q hQ_ne
  have hu_ex : ∃ u : List A, (nonALayer a P_fps d).coeff u ≠ 0 := by
    by_contra hall; push Not at hall; apply hPd_ne; ext u; exact hall u
  have hv_ex : ∃ v : List A, (nonALayer a Q_fps e).coeff v ≠ 0 := by
    by_contra hall; push Not at hall; apply hQe_ne; ext v; exact hall v
  obtain ⟨u, hu⟩ := hu_ex
  obtain ⟨v, hv⟩ := hv_ex
  have hu_deg : nonACount a u = d ∧ u ∈ cf.P := by
    rw [nonALayer_coeff] at hu
    split_ifs at hu with h1
    · refine ⟨h1, ?_⟩
      by_contra hnot
      exact hu (FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot))
    · exact absurd rfl hu
  have hv_deg : nonACount a v = e ∧ v ∈ cf.Q := by
    rw [nonALayer_coeff] at hv
    split_ifs at hv with h1
    · refine ⟨h1, ?_⟩
      by_contra hnot
      exact hv (FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot))
    · exact absurd rfl hv
  let w := u ++ [β] ++ v
  have hbw : nonACount a w = 3 := by simp [w, hu_deg.1, hv_deg.1, hβ]; omega
  have hlay3 := cf.nonALayer_char_3
  change nonALayer a (FPS.char C : FPS A ℤ) 3 =
    nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
    nonALayer a P_fps 2 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
    nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 2 at hlay3
  have hcw := congrArg (fun F : FPS A ℤ => F.coeff w) hlay3
  rw [nonALayer_coeff, ite_eq_left hbw, FPS.char_coeff, add_coeff, add_coeff] at hcw
  have hcoeff1 : (nonALayer a P_fps d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps e).coeff w = 1 := by
    rw [nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hβ d e hu_deg.1 hv_deg.1]
    dsimp [P_fps, Q_fps]
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hu_deg.2),
      FPS.char_coeff_mem (Finset.mem_coe.mpr hv_deg.2), mul_one]
  have hwC : w ∈ C := by
    rcases (by omega : d = 1 ∧ e = 1 ∨ d = 2 ∧ e = 0 ∨ d = 0 ∧ e = 2) with
        ⟨hd1, he1⟩ | ⟨hd2, he0⟩ | ⟨hd0, he2⟩
    · have hP2 : nonALayer a P_fps 2 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_P (show nonADeg a P_fps < 2 by change d < 2; omega)
      have hQ2 : nonALayer a Q_fps 2 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_Q (show nonADeg a Q_fps < 2 by change e < 2; omega)
      rw [hP2, hQ2, zero_mul, zero_mul, mul_zero, zero_coeff, add_zero, add_zero] at hcw
      rw [hd1, he1] at hcoeff1
      rw [hcoeff1] at hcw
      by_contra hnot; simp [hnot] at hcw
    · have hQ1 : nonALayer a Q_fps 1 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_Q (show nonADeg a Q_fps < 1 by change e < 1; omega)
      have hQ2 : nonALayer a Q_fps 2 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_Q (show nonADeg a Q_fps < 2 by change e < 2; omega)
      rw [hQ1, hQ2, mul_zero, mul_zero, zero_coeff, zero_add, add_zero] at hcw
      rw [hd2, he0] at hcoeff1
      rw [hcoeff1] at hcw
      by_contra hnot; simp [hnot] at hcw
    · have hP1 : nonALayer a P_fps 1 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_P (show nonADeg a P_fps < 1 by change d < 1; omega)
      have hP2 : nonALayer a P_fps 2 = 0 :=
        nonALayer_eq_zero_of_gt a cf.isPoly_P (show nonADeg a P_fps < 2 by change d < 2; omega)
      simp only [hP1, hP2, zero_mul, zero_coeff, zero_add] at hcw
      rw [hd0, he2] at hcoeff1
      rw [hcoeff1] at hcw
      by_contra hnot; simp [hnot] at hcw
  have hcapw := hcap2 w hwC
  omega

/-- Proposition `prop:runs` (unary / cap-2 version):
Every cap-2 completion of order `n` compresses to one of order `n` with `maxARun a w ≤ H + n`. -/
theorem prop_runs_unary {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) {n : ℕ} (hex : HasCapCompletionOrder a 2 n X) :
    ∃ C : Set (List A), C.Finite ∧ BoundedCodeFactors.IsMaximalCode C ∧ X ⊆ C ∧
      (∀ w ∈ C, nonACount a w ≤ 2) ∧ List.replicate n a ∈ C ∧
      ∀ w ∈ C, maxARun a w ≤ heightBound a X + n := by
  by_cases hsub : Subsingleton A
  · obtain ⟨hn1, hX_eq⟩ := (subsingleton_alpha_cap_order_iff a 2 n X).mp hex
    obtain ⟨C, hCfin, hCmax, hXC, hCcap, hnC⟩ :=
      (subsingleton_alpha_cap_order_iff a 2 n {List.replicate n a}).mpr ⟨hn1, Or.inr rfl⟩
    refine ⟨C, hCfin, hCmax, ?_, hCcap, hnC, ?_⟩
    · rcases hX_eq with rfl | rfl
      · exact Set.empty_subset _
      · exact hXC
    · intro w hw
      have hlen : 1 ≤ w.length := List.length_pos_iff.mpr (hCmax.isCode.ne_nil hw)
      have hw_rep : w = List.replicate w.length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun c _ => Subsingleton.elim c a⟩
      obtain ⟨m, ⟨hm1, hmC⟩, hm_uniq⟩ := exists_unique_pure_power hCmax hCfin a
      have hwn : w.length = n :=
        (hm_uniq w.length ⟨hlen, hw_rep ▸ hw⟩).trans (hm_uniq n ⟨hn1, hnC⟩).symm
      rw [hw_rep, hwn, maxARun_replicate_self]
      omega
  · have hB : ∃ β : A, β ≠ a := by
      by_contra hall; push Not at hall; exact hsub ⟨fun x y => (hall x).trans (hall y).symm⟩
    obtain ⟨β₀, hβ₀⟩ := hB
    rcases hex with ⟨C₀, hC₀_fin, hC₀_max, hXC, hC₀_cap, hnC₀⟩
    obtain ⟨cf⟩ := lem_structure a hC₀_max hC₀_fin (fun w hw => Nat.le_trans (hC₀_cap w hw) (by decide))
    have hord : cf.order = n := ((cf.pure_mem_iff n).mp hnC₀).symm
    have hdeg1 := deg_sum_le_one_of_cap2 a cf hC₀_cap β₀ hβ₀
    by_cases hQ0 : nonADeg a (FPS.char (cf.Q : Set (List A))) = 0
    · obtain ⟨C, hCfin, hCmax, hXC', hCcap, hnC, hCrun⟩ :=
        compress_unary_right a hXfin hXC cf hQ0
      have hP1 : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1 := by omega
      rw [hord] at hnC hCrun
      exact ⟨C, hCfin, hCmax, hXC', fun w hw => by have := hCcap w hw; omega, hnC, hCrun⟩
    · have hP0 : nonADeg a (FPS.char (cf.P : Set (List A))) = 0 := by omega
      have hQ0_rev : nonADeg a (FPS.char (cf.reverse.Q : Set (List A))) = 0 := by
        rw [cf.nonADeg_reverse_Q]; exact hP0
      obtain ⟨Crev, hCfin, hCmax, hXC', hCcap, hnC, hCrun⟩ :=
        compress_unary_right a (hXfin.image List.reverse) (Set.image_mono hXC) cf.reverse hQ0_rev
      have hord_rev : cf.reverse.order = n := hord
      rw [hord_rev] at hnC hCrun
      rw [heightBound_reverse] at hCrun
      refine ⟨List.reverse '' Crev, hCfin.image List.reverse,
        isMaximalCode_reverse_general.mpr hCmax, ?_, ?_, ?_, ?_⟩
      · intro w hw
        exact ⟨w.reverse, hXC' (Set.mem_image_of_mem _ hw), List.reverse_reverse w⟩
      · rintro _ ⟨w, hw, rfl⟩
        rw [nonACount_reverse]
        have hP1_rev : nonADeg a (FPS.char (cf.reverse.P : Set (List A))) ≤ 1 := by
          rw [cf.nonADeg_reverse_P]; omega
        have := hCcap w hw
        omega
      · exact ⟨List.replicate n a, hnC, by simp⟩
      · rintro _ ⟨w, hw, rfl⟩
        rw [maxARun_reverse]
        exact hCrun w hw

end UnaryCompression

section BalancedComplementsAndTelescoping

private lemma IsLiftedComplement.comm {n : ℕ} {P Y : Finset ℕ}
    (h : IsLiftedComplement n P Y) : IsLiftedComplement n Y P := by
  refine ⟨by rw [mul_comm, h.1], fun p₁ hp₁ y₁ hy₁ p₂ hp₂ y₂ hy₂ heq => ?_⟩
  obtain ⟨hy, hp⟩ := h.2 y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂
    (by rw [add_comm y₁ p₁, add_comm y₂ p₂]; exact heq)
  exact ⟨hp, hy⟩

private lemma liftAbove_spec_run {n shiftM r : ℕ} (hn : 1 ≤ n) (hr : r < n) :
    liftAbove n shiftM r % n = r ∧
    shiftM ≤ liftAbove n shiftM r ∧
    liftAbove n shiftM r < shiftM + n := by
  unfold liftAbove
  split_ifs with h
  · exact ⟨Nat.mod_eq_of_lt hr, h, by omega⟩
  · have hlt : r < shiftM := by omega
    set k := shiftM - r
    have hk : 1 ≤ k := by omega
    have hk_eq : r + k = shiftM := by omega
    set q := (k + n - 1) / n
    have hdiv : k + n - 1 = n * q + (k + n - 1) % n := (Nat.div_add_mod (k + n - 1) n).symm
    have hrem : (k + n - 1) % n < n := Nat.mod_lt _ (by omega)
    have hsub : k + n - 1 + 1 = k + n := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · omega
    · omega

private lemma IsLiftedComplement.tile_of_isIntervalFact {n : ℕ} (hn : 1 ≤ n)
    {P₀ Q₀ T V : Finset ℕ} (hPQ : IsIntervalFact n P₀ Q₀)
    (hT : IsLiftedComplement n Q₀ T) (hV : IsLiftedComplement n P₀ V) :
    IsLiftedComplement n T V := by
  induction n using Nat.strong_induction_on generalizing P₀ Q₀ T V with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hm := hPQ.card_mul
      have hP1 : P₀.card = 1 := Nat.eq_one_of_mul_eq_one_right hm
      have hQ1 : Q₀.card = 1 := Nat.eq_one_of_mul_eq_one_left hm
      have hT1 : T.card = 1 := by have := hT.1; rw [hQ1, one_mul] at this; exact this
      have hV1 : V.card = 1 := by have := hV.1; rw [hP1, one_mul] at this; exact this
      refine ⟨by rw [hT1, hV1, one_mul], fun v₁ hv₁ t₁ ht₁ v₂ hv₂ t₂ ht₂ _ => ?_⟩
      obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hV1
      obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp hT1
      rw [Finset.mem_singleton] at hv₁ hv₂ ht₁ ht₂
      exact ⟨hv₁.trans hv₂.symm, ht₁.trans ht₂.symm⟩
    · have aux : ∀ {P₀ Q₀ T V : Finset ℕ}, IsIntervalFact n P₀ Q₀ → 1 ∈ P₀ →
          IsLiftedComplement n Q₀ T → IsLiftedComplement n P₀ V →
          IsLiftedComplement n T V := by
        intro P₀ Q₀ T V hPQ h1P hT hV
        by_cases hQ0 : Q₀ = {0}
        · have hP_eq := hPQ.eq_trivial_of_right_singleton hn hQ0
          have hT_card : T.card = n := by
            have := hT.1; rw [hQ0, Finset.card_singleton, one_mul] at this; exact this
          have hV_card : V.card = 1 := by
            have := hV.1; rw [hP_eq, Finset.card_range] at this
            exact Nat.mul_left_cancel (by omega) (this.trans (mul_one n).symm)
          refine ⟨by rw [hT_card, hV_card, mul_one], fun v₁ hv₁ t₁ ht₁ v₂ hv₂ t₂ ht₂ heq => ?_⟩
          obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hV_card
          rw [Finset.mem_singleton] at hv₁ hv₂
          rw [hv₁, hv₂] at heq
          have hmod_Z : ((v₀ : ℤ) + t₁) % n = ((v₀ : ℤ) + t₂) % n := by
            exact_mod_cast heq
          have hmod_t : (t₁ : ℤ) ≡ (t₂ : ℤ) [ZMOD n] :=
            Int.ModEq.add_left_cancel' (v₀ : ℤ) hmod_Z
          change (t₁ : ℤ) % n = (t₂ : ℤ) % n at hmod_t
          have hmod_nat : t₁ % n = t₂ % n := by exact_mod_cast hmod_t
          have h0Q : 0 ∈ Q₀ := hQ0 ▸ Finset.mem_singleton_self 0
          exact ⟨hv₁.trans hv₂.symm, (hT.2 t₁ ht₁ 0 h0Q t₂ ht₂ 0 h0Q (by simpa using hmod_nat)).1⟩
        · obtain ⟨r, hr, hdvd, P₀', Q₀', hPQ', hP₀_eq, hQ₀_eq, _, _⟩ :=
            interval_factorization_step_left hn2 hPQ h1P hQ0
          set m := n / r
          have hm_pos : 1 ≤ m := by
            obtain ⟨k, rfl⟩ := hdvd
            rcases k with _ | k
            · simp at hn2
            · rw [show m = r * (k + 1) / r from rfl, Nat.mul_div_cancel_left _ (by omega)]
              omega
          have hm_lt : m < n := by
            have hn_eq : n = r * m := (Nat.mul_div_cancel' hdvd).symm
            nlinarith
          have hn_eq : n = r * m := (Nat.mul_div_cancel' hdvd).symm
          rw [hP₀_eq] at hV
          rw [hQ₀_eq] at hT
          obtain ⟨s₀, hs₀, hV_mod, hV'⟩ :=
            (liftedComplement_block_left_iff hn hr hdvd hPQ' V).mp hV
          have hT' := (liftedComplement_block_right_iff hn hr hdvd Q₀' T).mp hT
          have ih_slice : ∀ s < r,
              IsLiftedComplement m ((T.filter (· % r = s)).image (· / r)) (V.image (· / r)) :=
            fun s hs => ih m hm_lt hm_pos hPQ' (hT' s hs) hV'
          have hinj_V : Set.InjOn (· / r) V := by
            intro v₁ hv₁ v₂ hv₂ heq
            have d1 := Nat.mod_add_div v₁ r
            have d2 := Nat.mod_add_div v₂ r
            dsimp at heq
            rw [hV_mod v₁ hv₁] at d1
            rw [hV_mod v₂ hv₂] at d2
            rw [heq] at d1
            omega
          have hinj_slice : ∀ s, Set.InjOn (· / r) (T.filter (· % r = s)) := by
            intro s t₁ ht₁ t₂ ht₂ heq
            rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
            have d1 := Nat.mod_add_div t₁ r
            have d2 := Nat.mod_add_div t₂ r
            dsimp at heq
            rw [ht₁.2] at d1
            rw [ht₂.2] at d2
            rw [heq] at d1
            omega
          have hT_card : T.card = ∑ s ∈ Finset.range r, ((T.filter (· % r = s)).image (· / r)).card := by
            have h1 : ∀ s ∈ Finset.range r,
                ((T.filter (· % r = s)).image (· / r)).card = (T.filter (· % r = s)).card :=
              fun s _ => Finset.card_image_of_injOn (hinj_slice s)
            rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
            · congr 1
              ext t
              simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              exact ⟨fun ht => ⟨t % r, Nat.mod_lt t (by omega), ht, rfl⟩,
                fun ⟨_, _, ht, _⟩ => ht⟩
            · intro s₁ _ s₂ _ hne
              dsimp [Function.onFun]
              rw [Finset.disjoint_left]
              intro t h1 h2
              rw [Finset.mem_filter] at h1 h2
              exact hne (h1.2.symm.trans h2.2)
          refine ⟨?_, ?_⟩
          · rw [hT_card, ← Finset.card_image_of_injOn hinj_V, Finset.sum_mul]
            have hsum : ∑ s ∈ Finset.range r,
                ((T.filter (· % r = s)).image (· / r)).card * (V.image (· / r)).card =
                ∑ _s ∈ Finset.range r, m := by
              refine Finset.sum_congr rfl fun s hs => ?_
              exact (ih_slice s (Finset.mem_range.mp hs)).1
            rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, ← hn_eq]
          · intro v₁ hv₁ t₁ ht₁ v₂ hv₂ t₂ ht₂ heq
            have hr_pos : 0 < r := by omega
            have hmod_r : (s₀ + t₁ % r) % r = (s₀ + t₂ % r) % r := by
              have h1 := congrArg (· % r) heq
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
              rw [Nat.add_mod v₁ t₁ r, Nat.add_mod v₂ t₂ r,
                hV_mod v₁ hv₁, hV_mod v₂ hv₂] at h1
              exact h1
            have hs_eq : t₁ % r = t₂ % r := by
              have hlt1 : t₁ % r < r := Nat.mod_lt t₁ hr_pos
              have hlt2 : t₂ % r < r := Nat.mod_lt t₂ hr_pos
              have hmod_Z : ((s₀ : ℤ) + (t₁ % r : ℕ)) % r = ((s₀ : ℤ) + (t₂ % r : ℕ)) % r := by
                exact_mod_cast hmod_r
              have hmod_t : (t₁ % r : ℤ) ≡ (t₂ % r : ℤ) [ZMOD r] :=
                Int.ModEq.add_left_cancel' (s₀ : ℤ) hmod_Z
              change ((t₁ % r : ℕ) : ℤ) % r = ((t₂ % r : ℕ) : ℤ) % r at hmod_t
              have : (t₁ % r) % r = (t₂ % r) % r := by exact_mod_cast hmod_t
              rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
            set s := t₁ % r
            have hs_lt : s < r := Nat.mod_lt t₁ hr_pos
            have hv1_eq : v₁ = s₀ + r * (v₁ / r) := by rw [← hV_mod v₁ hv₁, Nat.mod_add_div]
            have hv2_eq : v₂ = s₀ + r * (v₂ / r) := by rw [← hV_mod v₂ hv₂, Nat.mod_add_div]
            have ht1_eq : t₁ = s + r * (t₁ / r) := by rw [Nat.mod_add_div]
            have ht2_eq : t₂ = s + r * (t₂ / r) := by rw [hs_eq, Nat.mod_add_div]
            have hdiv_m : (v₁ / r + t₁ / r) % m = (v₂ / r + t₂ / r) % m := by
              set d₁ := v₁ / r + t₁ / r
              set d₂ := v₂ / r + t₂ / r
              have hm_eq : ((v₁ + t₁ : ℕ) : ℤ) % ((r : ℤ) * m) = ((v₂ + t₂ : ℕ) : ℤ) % ((r : ℤ) * m) := by
                have h1 : (r : ℤ) * m = (n : ℕ) := by exact_mod_cast hn_eq.symm
                rw [h1]
                exact_mod_cast heq
              have hsub_nat : v₁ + t₁ + r * d₂ = v₂ + t₂ + r * d₁ := by
                have hA : v₁ + t₁ = s₀ + s + r * d₁ := by dsimp [d₁]; linarith
                have hB : v₂ + t₂ = s₀ + s + r * d₂ := by dsimp [d₂]; linarith
                linarith
              have hsub_Z : ((v₁ + t₁ : ℕ) : ℤ) - ((v₂ + t₂ : ℕ) : ℤ) =
                  (r : ℤ) * ((d₁ : ℤ) - (d₂ : ℤ)) := by
                have h0 := congrArg (Nat.cast : ℕ → ℤ) hsub_nat
                simp only [Nat.cast_add, Nat.cast_mul] at h0 ⊢
                linarith
              have hd : ((r : ℤ) * m) ∣ (((v₁ + t₁ : ℕ) : ℤ) - ((v₂ + t₂ : ℕ) : ℤ)) :=
                Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm_eq)
              rw [hsub_Z] at hd
              have hm_dvd : (m : ℤ) ∣ ((d₁ : ℤ) - (d₂ : ℤ)) :=
                Int.dvd_of_mul_dvd_mul_left (by omega : (r : ℤ) ≠ 0) hd
              exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hm_dvd)
            have ht1_mem : t₁ / r ∈ (T.filter (· % r = s)).image (· / r) :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht₁, rfl⟩)
            have ht2_mem : t₂ / r ∈ (T.filter (· % r = s)).image (· / r) :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht₂, hs_eq.symm⟩)
            obtain ⟨hv_div, ht_div⟩ := (ih_slice s hs_lt).2 (v₁ / r) (Finset.mem_image_of_mem _ hv₁)
              (t₁ / r) ht1_mem (v₂ / r) (Finset.mem_image_of_mem _ hv₂) (t₂ / r) ht2_mem hdiv_m
            exact ⟨hinj_V hv₁ hv₂ hv_div,
              hinj_slice s (Finset.mem_filter.mpr ⟨ht₁, rfl⟩) (Finset.mem_filter.mpr ⟨ht₂, hs_eq.symm⟩) ht_div⟩
      rcases hPQ.one_mem_or hn2 with h1P | h1Q
      · exact aux hPQ h1P hT hV
      · exact (aux hPQ.comm h1Q hV hT).comm

private lemma telescoping_diff_coeff {n : ℕ} (hn : 1 ≤ n) (E : Polynomial ℤ)
    {k A_val B_val : ℕ} (hA : A_val % n = k % n) (hB : B_val % n = k % n)
    (heq : ∀ m : ℕ, ((Polynomial.X ^ n - 1) * E).coeff (k % n + m * n) =
      (if k % n + m * n = A_val then (1 : ℤ) else 0) -
        (if k % n + m * n = B_val then (1 : ℤ) else 0)) :
    E.coeff k = (if B_val ≤ k then 1 else 0) - (if A_val ≤ k then 1 else 0) := by
  set r := k % n
  have hr_lt : r < n := Nat.mod_lt k (by omega)
  have hind : ∀ m : ℕ, E.coeff (r + m * n) =
      (if B_val ≤ r + m * n then (1 : ℤ) else 0) - (if A_val ≤ r + m * n then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      have hm0 := heq 0
      simp only [zero_mul, add_zero] at hm0 ⊢
      have hLHS : ((Polynomial.X ^ n - 1) * E).coeff r = - E.coeff r := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega),
          zero_sub]
      rw [hLHS] at hm0
      have hAr : (r = A_val) ↔ A_val ≤ r := by
        have := Nat.mod_add_div A_val n
        rw [hA] at this
        omega
      have hBr : (r = B_val) ↔ B_val ≤ r := by
        have := Nat.mod_add_div B_val n
        rw [hB] at this
        omega
      simp only [hAr, hBr] at hm0
      omega
    | succ m ihm =>
      have hm1 := heq (m + 1)
      have hLHS : ((Polynomial.X ^ n - 1) * E).coeff (r + (m + 1) * n) =
          E.coeff (r + m * n) - E.coeff (r + (m + 1) * n) := by
        rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
        have hge : n ≤ r + (m + 1) * n := by nlinarith
        rw [ite_eq_left hge]
        have hsub : r + (m + 1) * n - n = r + m * n := by rw [add_mul, one_mul]; omega
        rw [hsub]
      rw [hLHS, ihm] at hm1
      have hstep : ∀ X_val : ℕ, X_val % n = r →
          (if X_val ≤ r + (m + 1) * n then (1 : ℤ) else 0) =
            (if X_val ≤ r + m * n then 1 else 0) + (if r + (m + 1) * n = X_val then 1 else 0) := by
        intro X_val hX
        set q := X_val / n
        have hXq : X_val = r + q * n := by
          have := Nat.mod_add_div X_val n
          rw [hX, mul_comm n q] at this
          exact this.symm
        have hle_iff : ∀ p : ℕ, (r + q * n ≤ r + p * n) ↔ q ≤ p := fun p => by
          constructor
          · intro h
            by_contra hlt
            have hlt' : p * n < q * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            omega
          · intro h; exact Nat.add_le_add_left (Nat.mul_le_mul_right n h) r
        have heq_iff : (r + (m + 1) * n = r + q * n) ↔ m + 1 = q := by
          constructor
          · intro h; exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)
          · intro h; rw [h]
        rw [hXq]
        simp only [hle_iff, heq_iff]
        by_cases hqm : q ≤ m <;> by_cases hqm1 : m + 1 = q
        · exfalso; omega
        · have hqm' : q ≤ m + 1 := by omega
          simp [hqm, hqm1, hqm']
        · have hqm' : q ≤ m + 1 := by omega
          simp [hqm, hqm1]
        · have hqm' : ¬ q ≤ m + 1 := by omega
          simp [hqm, hqm1, hqm']
      rw [hstep A_val hA, hstep B_val hB]
      omega
  have hk_eq := hind (k / n)
  rwa [show r + k / n * n = k from by rw [mul_comm]; exact Nat.mod_add_div k n] at hk_eq

private lemma prod_sum_X_pow_coeff_of_isLiftedComplement {n : ℕ} (_hn : 1 ≤ n)
    {S T : Finset ℕ} (hST : IsLiftedComplement n S T) {k s t : ℕ}
    (hs : s ∈ S) (ht : t ∈ T) (hmod : (s + t) % n = k % n) :
    ((S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
      (T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff k =
      if k = s + t then 1 else 0 := by
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ S,
      (Polynomial.X ^ i * T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j).coeff k =
        if i = s then (if k = s + t then 1 else 0) else 0 := by
    intro i hi
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    by_cases his : i = s
    · subst his
      rw [ite_eq_left rfl, Finset.sum_eq_single t]
      · rw [← pow_add, Polynomial.coeff_X_pow]
      · intro j hj hne
        rw [← pow_add, Polynomial.coeff_X_pow]
        split_ifs with heq
        · exfalso
          have := hST.2 j hj i hi t ht i hi (by rw [add_comm j i, add_comm t i, ← heq, ← hmod])
          exact hne this.1
        · rfl
      · intro hnot; exact absurd ht hnot
    · rw [ite_eq_right his]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [← pow_add, Polynomial.coeff_X_pow]
      split_ifs with heq
      · exfalso
        have := hST.2 j hj i hi t ht s hs (by rw [add_comm j i, add_comm t s, ← heq, ← hmod])
        exact his this.2
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hs]

private lemma telescoping_liftedComplement_diff {n : ℕ} (hn : 1 ≤ n)
    {S T U V : Finset ℕ} (hST : IsLiftedComplement n S T) (hUV : IsLiftedComplement n U V)
    (E : Polynomial ℤ)
    (heq : (Polynomial.X ^ n - 1) * E =
      (S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
        (T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j) -
      (U.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
        (V.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)) :
    (∀ k s t u v : ℕ, s ∈ S → t ∈ T → u ∈ U → v ∈ V →
      (s + t) % n = k % n → (u + v) % n = k % n →
      E.coeff k = (if u + v ≤ k then 1 else 0) - (if s + t ≤ k then 1 else 0)) := by
  intro k s t u v hs ht hu hv hmod_st hmod_uv
  refine telescoping_diff_coeff hn E hmod_st hmod_uv fun m => ?_
  have hmod_m : (k % n + m * n) % n = k % n := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  have h1 := prod_sum_X_pow_coeff_of_isLiftedComplement hn hST hs ht (hmod_st.trans hmod_m.symm)
  have h2 := prod_sum_X_pow_coeff_of_isLiftedComplement hn hUV hu hv (hmod_uv.trans hmod_m.symm)
  have hc := congrArg (fun f : Polynomial ℤ => f.coeff (k % n + m * n)) heq
  rw [Polynomial.coeff_sub, h1, h2] at hc
  exact hc

end BalancedComplementsAndTelescoping

section BalancedChartAndExtraction

private lemma evalPowFPS_mul_nonALayer_coeff {A : Type*} [DecidableEq A] (a : A)
    (G : FPS A ℤ) (d : ℕ) (S : Finset ℕ) (v : List A) (hv : nonACount a v = d)
    (hsupp : ∀ z : ℕ, G.coeff (List.replicate z a ++ v) = if z ∈ S then 1 else 0)
    (hv_head : v = [] ∨ ∃ c : A, ∃ p : List A, c ≠ a ∧ v = c :: p)
    (g : Polynomial ℤ) (i : ℕ) :
    (evalPowFPS a g * nonALayer a G d).coeff (List.replicate i a ++ v) =
      (g * (S.sum fun m => (Polynomial.X : Polynomial ℤ) ^ m)).coeff i := by
  let w := List.replicate i a ++ v
  have hg_sum : evalPowFPS a g =
      ∑ m ∈ Finset.range (g.natDegree + 1),
        g.coeff m • FPS.single (List.replicate m a) (1 : ℤ) := by
    have hs := Polynomial.as_sum_range_C_mul_X_pow g
    conv_lhs => rw [hs, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, evalPowFPS_X_pow]
    have hC : evalPowFPS a (Polynomial.C (g.coeff m)) = algebraMap ℤ (FPS A ℤ) (g.coeff m) := by
      simp [evalPowFPS]
    rw [hC, Algebra.smul_def]
  rw [hg_sum, Finset.sum_mul, sum_coeff]
  have hmul_term : ∀ m,
      ((g.coeff m • FPS.single (List.replicate m a) (1 : ℤ)) * nonALayer a G d).coeff w =
        if m ≤ i then g.coeff m * (if i - m ∈ S then 1 else 0) else 0 := by
    intro m
    rw [smul_mul_assoc, smul_coeff]
    by_cases hmi : m ≤ i
    · rw [ite_eq_left hmi, mul_coeff, Fin.sum_univ_eq_sum_range
        (fun p => (FPS.single (List.replicate m a) (1 : ℤ)).coeff (List.take p w) *
          (nonALayer a G d).coeff (List.drop p w)) (w.length + 1)]
      have hlen_w : w.length = i + v.length := by dsimp [w]; simp
      rw [Finset.sum_eq_single m]
      · have htake_m : w.take m = List.replicate m a := by
          dsimp [w]
          rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
            Nat.min_eq_left hmi]
        have hdrop_m : w.drop m = List.replicate (i - m) a ++ v := by
          dsimp [w]
          rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
        rw [htake_m, hdrop_m, nonALayer_coeff, ite_eq_left (by simp [hv]), hsupp (i - m),
          FPS.single_coeff_self, one_mul]
      · intro p hp_mem hpne
        have hp_le : p ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
        have htake_ne : w.take p ≠ List.replicate m a := by
          intro h
          have h1 := congrArg List.length h
          simp only [List.length_take, List.length_replicate] at h1
          omega
        rw [FPS.single_coeff_of_ne htake_ne, zero_mul]
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    · rw [ite_eq_right hmi]
      have hlen_w : w.length = i + v.length := by dsimp [w]; simp
      have hzero : (FPS.single (List.replicate m a) (1 : ℤ) * nonALayer a G d).coeff w = 0 := by
        rw [mul_coeff]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases htake_eq : w.take p = List.replicate m a
        · exfalso
          have h1 := congrArg List.length htake_eq
          simp only [List.length_take, List.length_replicate] at h1
          have hp_le : p.val ≤ w.length := Nat.lt_succ_iff.mp p.isLt
          have hpi : i < p.val := by omega
          rcases hv_head with rfl | ⟨c, p₀, hc, rfl⟩
          · simp at hlen_w; omega
          · have hmem_c : c ∈ w.take p.val := by
              dsimp [w]
              rw [List.take_append, List.take_of_length_le (by simp; omega)]
              apply List.mem_append_right
              have hp0 : 0 < p.val - (List.replicate i a).length := by simp; omega
              rw [List.take_cons hp0]
              exact List.mem_cons_self
            rw [htake_eq] at hmem_c
            exact hc (List.mem_replicate.mp hmem_c).2
        · rw [FPS.single_coeff_of_ne htake_eq, zero_mul]
      change g.coeff m * (FPS.single (List.replicate m a) (1 : ℤ) * nonALayer a G d).coeff w = 0
      rw [hzero, mul_zero]
  have hsum_rw : ∑ m ∈ Finset.range (g.natDegree + 1),
      ((g.coeff m • FPS.single (List.replicate m a) (1 : ℤ)) * nonALayer a G d).coeff w =
      ∑ m ∈ Finset.range (g.natDegree + 1),
        (if m ≤ i then g.coeff m * (if i - m ∈ S then 1 else 0) else 0) :=
    Finset.sum_congr rfl fun m _ => hmul_term m
  rw [hsum_rw]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hright : ∑ k ∈ Finset.range (i + 1),
      g.coeff k * (S.sum fun m => (Polynomial.X : Polynomial ℤ) ^ m).coeff (i - k) =
      ∑ m ∈ Finset.range (i + 1), g.coeff m * (if i - m ∈ S then 1 else 0) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_finset_sum_X_pow_run]
  rw [hright]
  have hsub1 : ∑ m ∈ Finset.range (i + 1), g.coeff m * (if i - m ∈ S then 1 else 0) =
      ∑ m ∈ Finset.range (max (i + 1) (g.natDegree + 1)),
        if m ≤ i then g.coeff m * (if i - m ∈ S then 1 else 0) else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (max (i + 1) (g.natDegree + 1))).filter (· ≤ i) =
        Finset.range (i + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  have hsub2 : ∑ m ∈ Finset.range (g.natDegree + 1),
      (if m ≤ i then g.coeff m * (if i - m ∈ S then 1 else 0) else 0) =
      ∑ m ∈ Finset.range (max (i + 1) (g.natDegree + 1)),
        if m ≤ i then g.coeff m * (if i - m ∈ S then 1 else 0) else 0 := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hnot => ?_
    rw [Finset.mem_range] at hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    split_ifs <;> simp
  rw [hsub1, ← hsub2]

private lemma single_a_mul_coeff {A : Type*} [DecidableEq A] (a : A) (G : FPS A ℤ) (v : List A) :
    (FPS.single [a] 1 * G).coeff v =
      match v with
      | [] => 0
      | x :: xs => if x = a then G.coeff xs else 0 := by
  rw [mul_coeff]
  cases v with
  | nil =>
    simp only [List.length_nil]
    rw [Finset.sum_eq_zero]
    intro p _
    have htake : List.take (p : ℕ) ([] : List A) = [] := by simp
    rw [htake, FPS.single_coeff_of_ne (by simp), zero_mul]
  | cons x xs =>
    have h1lt : 1 < (x :: xs).length + 1 := by simp
    rw [Finset.sum_eq_single ⟨1, h1lt⟩]
    · have htake : List.take 1 (x :: xs) = [x] := by simp
      have hdrop : List.drop 1 (x :: xs) = xs := by simp
      dsimp only
      rw [htake, hdrop, FPS.single_coeff]
      by_cases hxa : x = a
      · simp [hxa]
      · have hne : [x] ≠ [a] := by simp [hxa]
        simp [hxa, hne]
    · intro p _ hpne
      have hpne' : (p : ℕ) ≠ 1 := fun h => hpne (Fin.ext h)
      have htake_ne : List.take (p : ℕ) (x :: xs) ≠ [a] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_cons, List.length_nil] at hlen
        have hp_le : (p : ℕ) ≤ xs.length + 1 := Nat.lt_succ_iff.mp (by simpa using p.isLt)
        omega
      rw [FPS.single_coeff_of_ne htake_ne, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma nonALayer1_mul_a_sub_1_mul_nonALayer1_coeff {A : Type*} [DecidableEq A]
    (a : A) (P Q : FPS A ℤ) {β γ : A} (hβ : β ≠ a) (hγ : γ ≠ a) (i k j : ℕ)
    (LP MQ : Polynomial ℤ)
    (hLP : ∀ m ≤ k, LP.coeff m = P.coeff (List.replicate i a ++ [β] ++ List.replicate m a))
    (hMQ : ∀ m ≤ k, MQ.coeff m = Q.coeff (List.replicate m a ++ [γ] ++ List.replicate j a)) :
    (nonALayer a P 1 * (FPS.single [a] 1 - 1) * nonALayer a Q 1).coeff
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
      ((Polynomial.X - 1) * LP * MQ).coeff k := by
  let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
  have hlen_w : w.length = i + 1 + k + 1 + j := by dsimp [w]; simp; omega
  have htake_rep : ∀ m ≤ k, w.take (i + 1 + m) =
      List.replicate i a ++ [β] ++ List.replicate m a := by
    intro m hm
    have h1 : (List.replicate i a ++ [β] ++ List.replicate k a).length = i + 1 + k := by simp; omega
    have h2 : (List.replicate i a ++ [β]).length = i + 1 := by simp
    dsimp [w]
    rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a =
        (List.replicate i a ++ [β] ++ List.replicate k a) ++ ([γ] ++ List.replicate j a) by
        simp [List.append_assoc],
      List.take_append_of_le_length (by omega), List.take_append, List.take_of_length_le (by omega),
      h2, show i + 1 + m - (i + 1) = m by omega, List.take_replicate, Nat.min_eq_left hm]
  have hdrop_rep : ∀ m ≤ k, w.drop (i + 1 + m) =
      List.replicate (k - m) a ++ [γ] ++ List.replicate j a := by
    intro m hm
    have h1 : (List.replicate i a ++ [β]).length = i + 1 := by simp
    dsimp [w]
    rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a =
        (List.replicate i a ++ [β]) ++ (List.replicate k a ++ [γ] ++ List.replicate j a) by
        simp [List.append_assoc],
      List.drop_append, List.drop_of_length_le (by omega),
      h1, show i + 1 + m - (i + 1) = m by omega, List.nil_append, List.append_assoc,
      List.drop_append_of_le_length (by simp; omega), List.drop_replicate, ← List.append_assoc]
  have hsplit_bounds : ∀ p ≤ w.length,
      nonACount a (w.take p) = 1 → nonACount a (w.drop p) = 1 →
        i + 1 ≤ p ∧ p ≤ i + 1 + k := by
    intro p hp hP1 hQ1
    constructor
    · by_contra hlt
      have hwt : w.take p = List.replicate p a := by
        dsimp [w]
        rw [List.append_assoc, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by simp; omega), List.take_replicate,
          Nat.min_eq_left (by omega)]
      rw [hwt, nonACount_replicate_self] at hP1
      omega
    · by_contra hgt
      have hpref_len : (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ]).length =
          i + 1 + k + 1 := by simp; omega
      have hwd : w.drop p = List.replicate (w.length - p) a := by
        dsimp [w]
        rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_replicate]
        congr 1; rw [hpref_len, hlen_w]; omega
      rw [hwd, nonACount_replicate_self] at hQ1
      omega
  have hterm_single_a : (nonALayer a P 1 * (FPS.single [a] 1 * nonALayer a Q 1)).coeff w =
      ∑ m ∈ Finset.range k,
        P.coeff (List.replicate i a ++ [β] ++ List.replicate m a) *
          Q.coeff (List.replicate (k - 1 - m) a ++ [γ] ++ List.replicate j a) := by
    rw [mul_coeff]
    have hconv : (∑ p : Fin (w.length + 1), (nonALayer a P 1).coeff (List.take (p : ℕ) w) *
        (FPS.single [a] 1 * nonALayer a Q 1).coeff (List.drop (p : ℕ) w)) =
        ∑ p ∈ Finset.range (w.length + 1), (nonALayer a P 1).coeff (List.take p w) *
          (FPS.single [a] 1 * nonALayer a Q 1).coeff (List.drop p w) :=
      Fin.sum_univ_eq_sum_range
        (fun p => (nonALayer a P 1).coeff (List.take p w) *
          (FPS.single [a] 1 * nonALayer a Q 1).coeff (List.drop p w)) (w.length + 1)
    rw [hconv]
    have hzero_out : ∀ p ∈ Finset.range (w.length + 1), p ∉ Finset.image (fun m => i + 1 + m) (Finset.range k) →
        (nonALayer a P 1).coeff (List.take p w) *
          (FPS.single [a] 1 * nonALayer a Q 1).coeff (List.drop p w) = 0 := by
      intro p hp hnot
      rw [Finset.mem_range] at hp
      by_cases hP : (nonALayer a P 1).coeff (List.take p w) = 0
      · rw [hP, zero_mul]
      · have hP1 : nonACount a (List.take p w) = 1 := by
          by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
        rw [single_a_mul_coeff]
        cases hdp : List.drop p w with
        | nil => simp
        | cons x xs =>
          dsimp only
          split_ifs with hxa
          · by_cases hQ : (nonALayer a Q 1).coeff xs = 0
            · rw [hQ, mul_zero]
            · have hQ1 : nonACount a (List.drop p w) = 1 := by
                rw [hdp]; simp only [nonACount_cons, hxa, ↓reduceIte]
                by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
              obtain ⟨hp1, hp2⟩ := hsplit_bounds p (by omega) hP1 hQ1
              by_cases hpk : p = i + 1 + k
              · have hdrop_k := hdrop_rep k le_rfl
                rw [Nat.sub_self, List.replicate_zero, List.nil_append, List.singleton_append, ← hpk] at hdrop_k
                rw [hdrop_k] at hdp
                have hgx : γ = x := by injection hdp
                exact absurd (hgx.trans hxa) hγ
              · exfalso; apply hnot
                exact Finset.mem_image.mpr ⟨p - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
          · rw [mul_zero]
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun m hm =>
        Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega)) hzero_out]
    rw [Finset.sum_image (fun m₁ _ m₂ _ h => by omega)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [htake_rep m (by omega), hdrop_rep m (by omega)]
    have hkm : k - m = (k - 1 - m) + 1 := by omega
    rw [hkm, List.replicate_succ, List.cons_append, List.cons_append, single_a_mul_coeff]
    dsimp only
    rw [ite_eq_left rfl, nonALayer_coeff, ite_eq_left (by simp [hβ]), nonALayer_coeff,
      ite_eq_left (by simp [hγ])]
  have hterm_one : (nonALayer a P 1 * nonALayer a Q 1).coeff w =
      ∑ m ∈ Finset.range (k + 1),
        P.coeff (List.replicate i a ++ [β] ++ List.replicate m a) *
          Q.coeff (List.replicate (k - m) a ++ [γ] ++ List.replicate j a) := by
    rw [mul_coeff]
    have hconv : (∑ p : Fin (w.length + 1), (nonALayer a P 1).coeff (List.take (p : ℕ) w) *
        (nonALayer a Q 1).coeff (List.drop (p : ℕ) w)) =
        ∑ p ∈ Finset.range (w.length + 1), (nonALayer a P 1).coeff (List.take p w) *
          (nonALayer a Q 1).coeff (List.drop p w) :=
      Fin.sum_univ_eq_sum_range
        (fun p => (nonALayer a P 1).coeff (List.take p w) * (nonALayer a Q 1).coeff (List.drop p w))
        (w.length + 1)
    rw [hconv]
    have hzero_out : ∀ p ∈ Finset.range (w.length + 1), p ∉ Finset.image (fun m => i + 1 + m) (Finset.range (k + 1)) →
        (nonALayer a P 1).coeff (List.take p w) * (nonALayer a Q 1).coeff (List.drop p w) = 0 := by
      intro p hp hnot
      rw [Finset.mem_range] at hp
      by_cases hP : (nonALayer a P 1).coeff (List.take p w) = 0
      · rw [hP, zero_mul]
      · by_cases hQ : (nonALayer a Q 1).coeff (List.drop p w) = 0
        · rw [hQ, mul_zero]
        · have hP1 : nonACount a (List.take p w) = 1 := by
            by_contra hne; apply hP; rw [nonALayer_coeff, ite_eq_right hne]
          have hQ1 : nonACount a (List.drop p w) = 1 := by
            by_contra hne; apply hQ; rw [nonALayer_coeff, ite_eq_right hne]
          obtain ⟨hp1, hp2⟩ := hsplit_bounds p (by omega) hP1 hQ1
          exfalso; apply hnot
          exact Finset.mem_image.mpr ⟨p - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr fun m hm =>
        Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega)) hzero_out]
    rw [Finset.sum_image (fun m₁ _ m₂ _ h => by omega)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [htake_rep m (by omega), hdrop_rep m (by omega), nonALayer_coeff,
      ite_eq_left (by simp [hβ]), nonALayer_coeff, ite_eq_left (by simp [hγ])]
  have hsplit : nonALayer a P 1 * (FPS.single [a] 1 - 1) * nonALayer a Q 1 =
      nonALayer a P 1 * (FPS.single [a] 1 * nonALayer a Q 1) - nonALayer a P 1 * nonALayer a Q 1 := by
    rw [mul_sub, mul_one, sub_mul, mul_assoc]
  rw [hsplit, sub_coeff, hterm_single_a, hterm_one]
  have hmul_comm : (Polynomial.X - 1) * LP * MQ = LP * ((Polynomial.X - 1) * MQ) := by ring
  rw [hmul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hpoly_sum : ∑ m ∈ Finset.range (k + 1),
      LP.coeff m * ((Polynomial.X - 1) * MQ).coeff (k - m) =
      (∑ m ∈ Finset.range k,
        P.coeff (List.replicate i a ++ [β] ++ List.replicate m a) *
          Q.coeff (List.replicate (k - 1 - m) a ++ [γ] ++ List.replicate j a)) -
      ∑ m ∈ Finset.range (k + 1),
        P.coeff (List.replicate i a ++ [β] ++ List.replicate m a) *
          Q.coeff (List.replicate (k - m) a ++ [γ] ++ List.replicate j a) := by
    have hterm : ∀ m ∈ Finset.range (k + 1),
        LP.coeff m * ((Polynomial.X - 1) * MQ).coeff (k - m) =
        (if m < k then
          P.coeff (List.replicate i a ++ [β] ++ List.replicate m a) *
            Q.coeff (List.replicate (k - 1 - m) a ++ [γ] ++ List.replicate j a)
        else 0) -
        P.coeff (List.replicate i a ++ [β] ++ List.replicate m a) *
          Q.coeff (List.replicate (k - m) a ++ [γ] ++ List.replicate j a) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [hLP m (by omega), sub_mul, one_mul, Polynomial.coeff_sub]
      by_cases hmk : m < k
      · rw [ite_eq_left hmk]
        have hsub : k - m = (k - 1 - m) + 1 := by omega
        rw [hsub, Polynomial.coeff_X_mul, hMQ (k - 1 - m) (by omega), hMQ ((k - 1 - m) + 1) (by omega), ← hsub]
        ring
      · have hkm : k - m = 0 := by omega
        rw [ite_eq_right hmk, hkm, Polynomial.coeff_X_mul_zero, hMQ 0 (by omega)]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl k), add_zero]
    exact Finset.sum_congr rfl fun m hm => ite_eq_left (Finset.mem_range.mp hm)
  exact hpoly_sum.symm

private lemma fps_balanced_layers_of_deg_le_one {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) {P Q : FPS A ℤ} (hPpoly : P.IsPoly) (hQpoly : Q.IsPoly)
    (hd : nonADeg a P ≤ 1) (he : nonADeg a Q ≤ 1) :
    let F := 1 + P * (FPS.alpha A - 1) * Q
    (nonALayer a F 0 = 1 + nonALayer a P 0 * (FPS.single [a] 1 - 1) * nonALayer a Q 0) ∧
    (nonALayer a F 1 =
      nonALayer a P 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q 0 +
      nonALayer a P 1 * (FPS.single [a] 1 - 1) * nonALayer a Q 0 +
      nonALayer a P 0 * (FPS.single [a] 1 - 1) * nonALayer a Q 1) ∧
    (nonALayer a F 2 =
      nonALayer a P 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q 0 +
      nonALayer a P 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q 1 +
      nonALayer a P 1 * (FPS.single [a] 1 - 1) * nonALayer a Q 1) ∧
    (nonALayer a F 3 = nonALayer a P 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q 1) ∧
    (∀ r > 3, nonALayer a F r = 0) := by
  intro F
  have hPgt : ∀ r > 1, nonALayer a P r = 0 := fun r hr => nonALayer_eq_zero_of_gt a hPpoly (by omega)
  have hQgt : ∀ r > 1, nonALayer a Q r = 0 := fun r hr => nonALayer_eq_zero_of_gt a hQpoly (by omega)
  have hPA0 : nonALayer a (P * (FPS.alpha A - 1)) 0 =
      nonALayer a P 0 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_one, Nat.sub_zero, nonALayer_alpha_sub_one_zero]
  have hPA1 : nonALayer a (P * (FPS.alpha A - 1)) 1 =
      nonALayer a P 0 * (FPS.alpha A - FPS.single [a] 1) +
      nonALayer a P 1 * (FPS.single [a] 1 - 1) := by
    rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one]
  have hPA2 : nonALayer a (P * (FPS.alpha A - 1)) 2 =
      nonALayer a P 1 * (FPS.alpha A - FPS.single [a] 1) := by
    rw [nonALayer_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
      hPgt 2 (by decide), zero_mul, add_zero, zero_add,
      nonALayer_alpha_sub_one_zero, nonALayer_alpha_sub_one_one,
      nonALayer_alpha_sub_one_gt_one a (by decide : 1 < 2), mul_zero]
  have hPAgt : ∀ r > 2, nonALayer a (P * (FPS.alpha A - 1)) r = 0 := by
    intro r hr
    rw [nonALayer_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hj1 : j ≤ 1
    · have hrj : 1 < r - j := by omega
      rw [nonALayer_alpha_sub_one_gt_one a hrj, mul_zero]
    · rw [hPgt j (by omega), zero_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [F]; rw [nonALayer_add, nonALayer_one_zero, nonALayer_mul, Finset.sum_range_one,
      Nat.sub_zero, hPA0]
  · dsimp [F]; rw [nonALayer_add, nonALayer_one_pos a (by decide), zero_add, nonALayer_mul,
      Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, hPA0, hPA1, add_mul]
    abel
  · dsimp [F]; rw [nonALayer_add, nonALayer_one_pos a (by decide), zero_add, nonALayer_mul,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (2 : ℕ) - 0 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
      hQgt 2 (by decide), mul_zero, zero_add, hPA1, hPA2, add_mul]
    abel
  · dsimp [F]; rw [nonALayer_add, nonALayer_one_pos a (by decide), zero_add, nonALayer_mul,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (3 : ℕ) - 0 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
      show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self,
      hQgt 3 (by decide), hQgt 2 (by decide), hPAgt 3 (by decide), hPA2]
    simp only [mul_zero, zero_mul, zero_add, add_zero]
  · intro r hr
    dsimp [F]; rw [nonALayer_add, nonALayer_one_pos a (by omega), zero_add, nonALayer_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hj2 : j ≤ 2
    · rw [hQgt (r - j) (by omega), mul_zero]
    · rw [hPAgt j (by omega), zero_mul]

/-- The set of gap positions `(∑ S) * (∑ T) - [n]` divided by `X^n - 1`:
all `k < s + t` in the same residue class modulo `n` as the unique pair `(s, t) ∈ S × T`. -/
private def diffAbove (n : ℕ) (S T : Finset ℕ) : Finset ℕ :=
  (Finset.range (S.sup id + T.sup id + 1)).filter fun k =>
    ∃ s ∈ S, ∃ t ∈ T, (s + t) % n = k % n ∧ k < s + t

private lemma mem_diffAbove_iff {n : ℕ} {S T : Finset ℕ} {k : ℕ} :
    k ∈ diffAbove n S T ↔ ∃ s ∈ S, ∃ t ∈ T, (s + t) % n = k % n ∧ k < s + t := by
  unfold diffAbove
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun ⟨_, h⟩ => h
  · rintro ⟨s, hs, t, ht, hmod, hlt⟩
    have hs_le : s ≤ S.sup id := Finset.le_sup (f := id) hs
    have ht_le : t ≤ T.sup id := Finset.le_sup (f := id) ht
    exact ⟨by omega, s, hs, t, ht, hmod, hlt⟩

private lemma diffAbove_lt {n : ℕ} {S T : Finset ℕ} {k : ℕ} (hk : k ∈ diffAbove n S T) :
    k < S.sup id + T.sup id := by
  obtain ⟨s, hs, t, ht, _, hlt⟩ := mem_diffAbove_iff.mp hk
  have hs_le : s ≤ S.sup id := Finset.le_sup (f := id) hs
  have ht_le : t ≤ T.sup id := Finset.le_sup (f := id) ht
  omega

private lemma diffAbove_poly_eq {n : ℕ} (hn : 1 ≤ n) {S T : Finset ℕ}
    (hST : IsLiftedComplement n S T) :
    (Polynomial.X ^ n - 1) * ((diffAbove n S T).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) =
      (S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
        (T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j) -
      (Finset.range n).sum fun t => (Polynomial.X : Polynomial ℤ) ^ t := by
  ext k
  obtain ⟨⟨t, s⟩, ⟨ht, hs, hmod⟩, _⟩ := hST.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
  dsimp only at ht hs hmod
  have hRHS_ST := prod_sum_X_pow_coeff_of_isLiftedComplement (k := k) hn hST hs ht (by rw [add_comm, hmod])
  have hRHS_N : ((Finset.range n).sum fun t => (Polynomial.X : Polynomial ℤ) ^ t).coeff k =
      if k < n then 1 else 0 := by
    rw [coeff_finset_sum_X_pow_run]
    simp [Finset.mem_range]
  rw [Polynomial.coeff_sub, hRHS_ST, hRHS_N]
  have hcoeff_D : ∀ m : ℕ, (k % n = m % n) →
      ((diffAbove n S T).sum fun r => (Polynomial.X : Polynomial ℤ) ^ r).coeff m =
        if m < s + t then 1 else 0 := by
    intro m hm_mod
    rw [coeff_finset_sum_X_pow_run]
    simp only [mem_diffAbove_iff]
    by_cases hlt : m < s + t
    · rw [ite_eq_left hlt, ite_eq_left ⟨s, hs, t, ht, by rw [add_comm, hmod, hm_mod], hlt⟩]
    · rw [ite_eq_right hlt, ite_eq_right]
      rintro ⟨s', hs', t', ht', hmod', hlt'⟩
      obtain ⟨ht_eq, hs_eq⟩ := hST.2 t' ht' s' hs' t ht s hs
        (by rw [add_comm t' s', hmod', ← hm_mod, ← hmod])
      subst ht_eq hs_eq
      exact hlt hlt'
  rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  by_cases hkn : n ≤ k
  · rw [ite_eq_left hkn, ite_eq_right (by omega : ¬ k < n), sub_zero]
    have hmod_sub : k % n = (k - n) % n := by
      have h1 : (k - n) + n = k := Nat.sub_add_cancel hkn
      conv_lhs => rw [← h1]
      rw [Nat.add_mod_right]
    rw [hcoeff_D (k - n) hmod_sub, hcoeff_D k rfl]
    by_cases h1 : k = s + t
    · subst h1
      rw [ite_eq_left (by omega), ite_eq_right (lt_irrefl _), sub_zero, ite_eq_left rfl]
    · have hk_iff : (k - n < s + t) ↔ (k < s + t) := by
        have hm := Nat.mod_add_div k n
        have hst_m := Nat.mod_add_div (s + t) n
        have hq : k / n ≥ 1 := Nat.div_pos hkn (by omega)
        have h1' : (k - n) / n = k / n - 1 := by
          have hsub : k = (k - n) + n := (Nat.sub_add_cancel hkn).symm
          have hdiv := Nat.add_div_right (k - n) (by omega : 0 < n)
          rw [← hsub] at hdiv
          omega
        set qk := k / n
        set qs := (s + t) / n
        have hst_eq : s + t = k % n + qs * n := by
          rw [← hmod, add_comm t s, mul_comm qs n]; exact hst_m.symm
        have hk_eq : k = k % n + qk * n := by rw [mul_comm qk n]; exact hm.symm
        have hkn_eq : k - n = k % n + (qk - 1) * n := by
          have : qk * n = (qk - 1) * n + n := by
            conv_lhs => rw [show qk = (qk - 1) + 1 by omega]
            rw [add_mul, one_mul]
          omega
        have hlt_iff : ∀ a b : ℕ, (k % n + a * n < k % n + b * n) ↔ a < b := fun a b => by
          constructor
          · intro h
            by_contra hge
            have : b * n ≤ a * n := Nat.mul_le_mul_right n (by omega)
            omega
          · intro h; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by omega)) _
        conv_lhs => rw [hkn_eq, hst_eq]
        conv_rhs => rw [hk_eq, hst_eq]
        rw [hlt_iff, hlt_iff]
        have hne_q : qk ≠ qs := fun heq => h1 (by rw [hk_eq, hst_eq, heq])
        omega
      by_cases hk2 : k < s + t
      · rw [ite_eq_left (hk_iff.mpr hk2), ite_eq_left hk2, sub_self, ite_eq_right h1]
      · rw [ite_eq_right (fun h => hk2 (hk_iff.mp h)), ite_eq_right hk2, sub_self, ite_eq_right h1]
  · rw [ite_eq_right hkn, zero_sub, ite_eq_left (by omega : k < n), hcoeff_D k rfl]
    have hlt_eq : (k < s + t) ↔ ¬ (k = s + t) := by
      have : k % n = k := Nat.mod_eq_of_lt (by omega)
      have hst_m := Nat.mod_add_div (s + t) n
      rw [add_comm s t, hmod, this] at hst_m
      have h0 : 0 ≤ n * ((s + t) / n) := Nat.zero_le _
      omega
    by_cases h1 : k = s + t
    · rw [ite_eq_left h1, ite_eq_right (by omega), neg_zero, sub_self]
    · rw [ite_eq_right h1, ite_eq_left (hlt_eq.mpr h1), zero_sub]

private lemma diffAbove_coeff_agree {n H : ℕ} (hn : 1 ≤ n) {S T T' : Finset ℕ}
    (hT : IsLiftedComplement n S T) (hT' : IsLiftedComplement n S T')
    (hagree : ∀ x ≤ H, x ∈ T ↔ x ∈ T') {k : ℕ} (hk : k ≤ H) :
    (k ∈ diffAbove n S T) ↔ (k ∈ diffAbove n S T') := by
  obtain ⟨⟨t, s⟩, ⟨ht, hs, hmod⟩, _⟩ := hT.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
  obtain ⟨⟨t', s'⟩, ⟨ht', hs', hmod'⟩, _⟩ := hT'.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
  dsimp only at ht hs hmod ht' hs' hmod'
  have hiff1 : (k ∈ diffAbove n S T) ↔ k < s + t := by
    rw [mem_diffAbove_iff]
    constructor
    · rintro ⟨s₁, hs₁, t₁, ht₁, hmod₁, hlt₁⟩
      obtain ⟨rfl, rfl⟩ := hT.2 t₁ ht₁ s₁ hs₁ t ht s hs
        (by rw [add_comm t₁ s₁, hmod₁, ← hmod])
      exact hlt₁
    · intro hlt; exact ⟨s, hs, t, ht, by rw [add_comm s t, hmod], hlt⟩
  have hiff2 : (k ∈ diffAbove n S T') ↔ k < s' + t' := by
    rw [mem_diffAbove_iff]
    constructor
    · rintro ⟨s₁, hs₁, t₁, ht₁, hmod₁, hlt₁⟩
      obtain ⟨rfl, rfl⟩ := hT'.2 t₁ ht₁ s₁ hs₁ t' ht' s' hs'
        (by rw [add_comm t₁ s₁, hmod₁, ← hmod'])
      exact hlt₁
    · intro hlt; exact ⟨s', hs', t', ht', by rw [add_comm s' t', hmod'], hlt⟩
  rw [hiff1, hiff2]
  by_cases h1 : k < s + t <;> by_cases h2 : k < s' + t'
  · simp [h1, h2]
  · exfalso; apply h2
    have ht'_H : t' ≤ H := by omega
    have ht'_T : t' ∈ T := (hagree t' ht'_H).mpr ht'
    obtain ⟨ht_eq, hs_eq⟩ := hT.2 t' ht'_T s' hs' t ht s hs
      (by rw [hmod', ← hmod])
    omega
  · exfalso; apply h1
    have ht_H : t ≤ H := by omega
    have ht_T' : t ∈ T' := (hagree t ht_H).mp ht
    obtain ⟨ht_eq, hs_eq⟩ := hT'.2 t ht_T' s hs t' ht' s' hs'
      (by rw [hmod, ← hmod'])
    omega
  · simp [h1, h2]

private lemma diffAbove_eq_empty_of_isIntervalFact {n : ℕ} (_hn : 1 ≤ n) {P₀ Q₀ : Finset ℕ}
    (hPQ : IsIntervalFact n P₀ Q₀) : diffAbove n P₀ Q₀ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  obtain ⟨p, hp, q, hq, hmod, hlt⟩ := mem_diffAbove_iff.mp hk
  have hpq : p + q < n := hPQ.sum_lt hp hq
  rw [Nat.mod_eq_of_lt hpq] at hmod
  have hk_le : k % n ≤ k := Nat.mod_le k n
  omega

private lemma isLiftedComplement_of_poly_eq {n : ℕ} (hn : 1 ≤ n) {S₀ : Finset ℕ} (h0S : 0 ∈ S₀)
    (T_poly E : Polynomial ℤ)
    (hT_nonneg : ∀ k, 0 ≤ T_poly.coeff k)
    (hE_01 : ∀ k, E.coeff k = 0 ∨ E.coeff k = 1)
    (heq : (S₀.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) * T_poly =
      (Finset.range n).sum (fun t => (Polynomial.X : Polynomial ℤ) ^ t) + (Polynomial.X ^ n - 1) * E) :
    let T := (Finset.range (T_poly.natDegree + 1)).filter fun k => T_poly.coeff k = 1
    (∀ k, T_poly.coeff k = if k ∈ T then 1 else 0) ∧
    IsLiftedComplement n S₀ T ∧
    E = (diffAbove n S₀ T).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k := by
  set S₀_poly : Polynomial ℤ := S₀.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i
  set N_poly : Polynomial ℤ := (Finset.range n).sum fun t => (Polynomial.X : Polynomial ℤ) ^ t
  have hS₀_0 : S₀_poly.coeff 0 = 1 := by
    dsimp [S₀_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_left h0S]
  have hST_nonneg : ∀ k, 0 ≤ (S₀_poly * T_poly).coeff k := by
    intro k
    rw [Polynomial.coeff_mul]
    refine Finset.sum_nonneg fun pq _ => mul_nonneg ?_ (hT_nonneg pq.2)
    dsimp [S₀_poly]; rw [coeff_finset_sum_X_pow_run]
    split_ifs <;> norm_num
  have hT_le_ST : ∀ k, T_poly.coeff k ≤ (S₀_poly * T_poly).coeff k := by
    intro k
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit := Finset.add_sum_erase (Finset.range (k + 1))
      (fun m => S₀_poly.coeff m * T_poly.coeff (k - m)) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    rw [← hsplit, Nat.sub_zero, hS₀_0, one_mul]
    have hrest : 0 ≤ ∑ m ∈ (Finset.range (k + 1)).erase 0, S₀_poly.coeff m * T_poly.coeff (k - m) := by
      refine Finset.sum_nonneg fun m _ => mul_nonneg ?_ (hT_nonneg _)
      dsimp [S₀_poly]; rw [coeff_finset_sum_X_pow_run]; split_ifs <;> norm_num
    omega
  have hsum_mod : ∀ r < n, ∀ K : ℕ,
      ∑ m ∈ Finset.range (K + 1), (S₀_poly * T_poly).coeff (r + m * n) = 1 - E.coeff (r + K * n) := by
    intro r hr K
    induction K with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, zero_mul, add_zero]
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff r) heq
      rw [Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), zero_sub] at hc
      have hNr : N_poly.coeff r = 1 := by
        dsimp [N_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_left (Finset.mem_range.mpr hr)]
      rw [hc, hNr]; ring
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff (r + (K + 1) * n)) heq
      rw [Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow_mul', ite_eq_left (by nlinarith)] at hc
      have hNr : N_poly.coeff (r + (K + 1) * n) = 0 := by
        dsimp [N_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_right]
        rw [Finset.mem_range]; nlinarith
      have hsub : r + (K + 1) * n - n = r + K * n := by rw [add_mul, one_mul]; omega
      rw [hNr, hsub, zero_add] at hc
      rw [hc]; ring
  have hST_01 : ∀ k, (S₀_poly * T_poly).coeff k = 0 ∨ (S₀_poly * T_poly).coeff k = 1 := by
    intro k
    have hsum := hsum_mod (k % n) (Nat.mod_lt k (by omega)) (k / n)
    have hE := hE_01 (k % n + (k / n) * n)
    have hle : (S₀_poly * T_poly).coeff k ≤
        ∑ m ∈ Finset.range (k / n + 1), (S₀_poly * T_poly).coeff (k % n + m * n) := by
      have hk_eq : k % n + (k / n) * n = k := by rw [mul_comm]; exact Nat.mod_add_div k n
      conv_lhs => rw [← hk_eq]
      exact Finset.single_le_sum (fun m _ => hST_nonneg (k % n + m * n))
        (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have h0 : 0 ≤ (S₀_poly * T_poly).coeff k := hST_nonneg k
    omega
  have hT_01 : ∀ k, T_poly.coeff k = 0 ∨ T_poly.coeff k = 1 := by
    intro k
    have h1 := hT_nonneg k
    have h2 := hT_le_ST k
    have h3 := hST_01 k
    omega
  let T : Finset ℕ := (Finset.range (T_poly.natDegree + 1)).filter fun k => T_poly.coeff k = 1
  have hT_coeff : ∀ k, T_poly.coeff k = if k ∈ T then 1 else 0 := by
    intro k
    dsimp [T]
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hT_01 k with h0 | h1
    · rw [h0, ite_eq_right (by omega)]
    · have hk_le : k < T_poly.natDegree + 1 := by
        by_contra hgt
        have := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : T_poly.natDegree < k)
        omega
      rw [h1, ite_eq_left ⟨hk_le, rfl⟩]
  have hT_poly_eq : T_poly = T.sum fun k => (Polynomial.X : Polynomial ℤ) ^ k := by
    ext k; rw [hT_coeff k, coeff_finset_sum_X_pow_run]
  have hST_eq_count : ∀ k, (S₀_poly * T_poly).coeff k =
      ((S₀ ×ˢ T).filter fun p => p.1 + p.2 = k).card := by
    intro k
    rw [hT_poly_eq]
    dsimp [S₀_poly]
    rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
    have h1 : ∀ i ∈ S₀,
        ((Polynomial.X : Polynomial ℤ) ^ i * T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j).coeff k =
          if k ≥ i ∧ k - i ∈ T then 1 else 0 := by
      intro i _
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      have h2 : ∀ j ∈ T, ((Polynomial.X : Polynomial ℤ) ^ i * (Polynomial.X : Polynomial ℤ) ^ j).coeff k =
          if i + j = k then 1 else 0 := fun j _ => by
        rw [← pow_add, Polynomial.coeff_X_pow]; simp [eq_comm]
      rw [Finset.sum_congr rfl h2]
      by_cases hki : i ≤ k ∧ k - i ∈ T
      · rw [ite_eq_left hki, Finset.sum_eq_single (k - i)]
        · rw [ite_eq_left (by omega)]
        · intro j _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd hki.2 hnot
      · rw [ite_eq_right hki, Finset.sum_eq_zero]
        intro j hj; rw [ite_eq_right]; intro heq; apply hki; exact ⟨by omega, by convert hj; omega⟩
    rw [Finset.sum_congr rfl h1]
    have hcard : ((S₀ ×ˢ T).filter fun p => p.1 + p.2 = k).card =
        ∑ i ∈ S₀, if i ≤ k ∧ k - i ∈ T then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hki : i ≤ k ∧ k - i ∈ T
      · rw [ite_eq_left hki, Finset.sum_eq_single (k - i)]
        · rw [ite_eq_left (by omega)]
        · intro j _ hne; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd hki.2 hnot
      · rw [ite_eq_right hki, Finset.sum_eq_zero]
        intro j hj; rw [ite_eq_right]; intro heq; apply hki; exact ⟨by omega, by convert hj; omega⟩
    rw [hcard]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  set K_max : ℕ := E.natDegree + T_poly.natDegree + S₀.sup id + 2
  have hK_le : K_max ≤ K_max * n := Nat.le_mul_of_pos_right K_max (by omega)
  have hsum_Kmax : ∀ r < n, ∑ m ∈ Finset.range (K_max + 1), (S₀_poly * T_poly).coeff (r + m * n) = 1 := by
    intro r hr
    rw [hsum_mod r hr K_max, Polynomial.coeff_eq_zero_of_natDegree_lt]
    · ring
    · omega
  have hdeg_sum : ∀ s ∈ S₀, ∀ t ∈ T, s + t < K_max * n := by
    intro s hs t ht
    have hs_le : s ≤ S₀.sup id := Finset.le_sup (f := id) hs
    have ht_le : t ≤ T_poly.natDegree := by
      dsimp [T] at ht; rw [Finset.mem_filter, Finset.mem_range] at ht; omega
    omega
  have hInj : ∀ t₁ ∈ T, ∀ s₁ ∈ S₀, ∀ t₂ ∈ T, ∀ s₂ ∈ S₀,
      (t₁ + s₁) % n = (t₂ + s₂) % n → t₁ = t₂ ∧ s₁ = s₂ := by
    intro t₁ ht₁ s₁ hs₁ t₂ ht₂ s₂ hs₂ hmod
    set r := (t₁ + s₁) % n
    have hr_lt : r < n := Nat.mod_lt _ (by omega)
    have hsum1 := hsum_Kmax r hr_lt
    set m₁ := (s₁ + t₁) / n
    set m₂ := (s₂ + t₂) / n
    have hm1_lt : m₁ < K_max + 1 := by
      have h1 := hdeg_sum s₁ hs₁ t₁ ht₁
      have h2 := Nat.mod_add_div (s₁ + t₁) n
      rw [mul_comm n m₁] at h2
      by_contra hge
      have hle : K_max * n ≤ m₁ * n := Nat.mul_le_mul_right n (by omega)
      omega
    have hm2_lt : m₂ < K_max + 1 := by
      have h1 := hdeg_sum s₂ hs₂ t₂ ht₂
      have h2 := Nat.mod_add_div (s₂ + t₂) n
      rw [mul_comm n m₂] at h2
      by_contra hge
      have hle : K_max * n ≤ m₂ * n := Nat.mul_le_mul_right n (by omega)
      omega
    have heq1 : r + m₁ * n = s₁ + t₁ := by
      have h2 := Nat.mod_add_div (s₁ + t₁) n
      have hr' : (s₁ + t₁) % n = r := by rw [add_comm s₁ t₁]
      rw [hr', mul_comm n m₁] at h2; exact h2
    have heq2 : r + m₂ * n = s₂ + t₂ := by
      have h2 := Nat.mod_add_div (s₂ + t₂) n
      have hr' : (s₂ + t₂) % n = r := by rw [add_comm s₂ t₂]; exact hmod.symm
      rw [hr', mul_comm n m₂] at h2; exact h2
    by_cases hm_eq : m₁ = m₂
    · have hsum_eq : s₁ + t₁ = s₂ + t₂ := by rw [← heq1, ← heq2, hm_eq]
      have hle_sum := Finset.single_le_sum (f := fun m => (S₀_poly * T_poly).coeff (r + m * n))
        (fun m _ => hST_nonneg (r + m * n)) (Finset.mem_range.mpr hm1_lt)
      rw [hsum1, heq1, hST_eq_count] at hle_sum
      have hcard_le : ((S₀ ×ˢ T).filter fun p => p.1 + p.2 = s₁ + t₁).card ≤ 1 := by exact_mod_cast hle_sum
      have hp1 : (s₁, t₁) ∈ (S₀ ×ˢ T).filter fun p => p.1 + p.2 = s₁ + t₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁, ht₁⟩, rfl⟩
      have hp2 : (s₂, t₂) ∈ (S₀ ×ˢ T).filter fun p => p.1 + p.2 = s₁ + t₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₂, ht₂⟩, hsum_eq.symm⟩
      have hpair : (s₁, t₁) = (s₂, t₂) := Finset.card_le_one.mp hcard_le _ hp1 _ hp2
      exact ⟨(Prod.ext_iff.mp hpair).2, (Prod.ext_iff.mp hpair).1⟩
    · exfalso
      have hpair_le := Finset.add_le_sum (s := Finset.range (K_max + 1))
        (f := fun m => (S₀_poly * T_poly).coeff (r + m * n))
        (fun m _ => hST_nonneg (r + m * n))
        (Finset.mem_range.mpr hm1_lt) (Finset.mem_range.mpr hm2_lt) hm_eq
      have hc1 : 1 ≤ (S₀_poly * T_poly).coeff (s₁ + t₁) := by
        rw [hST_eq_count]
        have hpos : 0 < ((S₀ ×ˢ T).filter fun p => p.1 + p.2 = s₁ + t₁).card :=
          Finset.card_pos.mpr ⟨(s₁, t₁), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hs₁, ht₁⟩, rfl⟩⟩
        exact_mod_cast hpos
      have hc2 : 1 ≤ (S₀_poly * T_poly).coeff (s₂ + t₂) := by
        rw [hST_eq_count]
        have hpos : 0 < ((S₀ ×ˢ T).filter fun p => p.1 + p.2 = s₂ + t₂).card :=
          Finset.card_pos.mpr ⟨(s₂, t₂), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hs₂, ht₂⟩, rfl⟩⟩
        exact_mod_cast hpos
      rw [hsum1, heq1, heq2] at hpair_le
      omega
  have hbij : S₀.card * T.card = n := by
    have hinjOn : Set.InjOn (fun p : ℕ × ℕ => (p.2 + p.1) % n) (S₀ ×ˢ T : Finset (ℕ × ℕ)) := by
      rintro ⟨s₁, t₁⟩ h1 ⟨s₂, t₂⟩ h2 heq'
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      obtain ⟨ht, hs⟩ := hInj t₁ h1.2 s₁ h1.1 t₂ h2.2 s₂ h2.1 heq'
      exact Prod.ext hs ht
    have himg_eq : (S₀ ×ˢ T).image (fun p : ℕ × ℕ => (p.2 + p.1) % n) = Finset.range n := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr; rw [Finset.mem_image] at hr; obtain ⟨_, _, rfl⟩ := hr
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · rw [Finset.card_range]
        have hsub : Finset.range n ⊆ (S₀ ×ˢ T).image (fun p : ℕ × ℕ => (p.2 + p.1) % n) := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hsum1 := hsum_Kmax r hr
          have hne0 : ∃ m ∈ Finset.range (K_max + 1), (S₀_poly * T_poly).coeff (r + m * n) ≠ 0 := by
            by_contra hall
            push Not at hall
            rw [Finset.sum_eq_zero hall] at hsum1
            omega
          obtain ⟨m, _, hm⟩ := hne0
          rw [hST_eq_count] at hm
          have hpos : 0 < ((S₀ ×ˢ T).filter fun p => p.1 + p.2 = r + m * n).card := by omega
          obtain ⟨⟨s, t⟩, hst⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_filter, Finset.mem_product] at hst
          refine Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr hst.1, ?_⟩
          rw [add_comm t s, hst.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        have hcle := Finset.card_le_card hsub
        rwa [Finset.card_range] at hcle
    have hcard_eq := Finset.card_image_of_injOn hinjOn
    rw [himg_eq, Finset.card_range, Finset.card_product] at hcard_eq
    exact hcard_eq.symm
  have hLC : IsLiftedComplement n S₀ T := ⟨hbij, hInj⟩
  refine ⟨hT_coeff, hLC, ?_⟩
  have hdiff := diffAbove_poly_eq hn hLC
  rw [← hT_poly_eq] at hdiff
  have hmul_eq : (Polynomial.X ^ n - 1) * E =
      (Polynomial.X ^ n - 1) * ((diffAbove n S₀ T).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by
    rw [hdiff, heq]
    ring
  have hX_ne : (Polynomial.X ^ n - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff n) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      show n ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
    omega
  exact mul_left_cancel₀ hX_ne hmul_eq

private lemma cubic_orientation {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    {C : Set (List A)} (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1) :
    (∀ (β : A), β ≠ a → ∀ i k : ℕ, List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P → i ∈ cf.P₀) ∨
    (∀ (γ : A), γ ≠ a → ∀ k j : ℕ, List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.Q → j ∈ cf.Q₀) := by
  by_contra h
  push Not at h
  obtain ⟨⟨β, hβ, i, k, hPik, hi_not⟩, ⟨γ, hγ, m, j, hQmj, hj_not⟩⟩ := h
  have hL_ne : cf.leftRowPoly β i ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff k) h0
    rw [cf.leftRowPoly_coeff, ite_eq_left hPik, Polynomial.coeff_zero] at hc
    omega
  have hM_ne : cf.rightColPoly γ j ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff m) h0
    rw [cf.rightColPoly_coeff, ite_eq_left hQmj, Polynomial.coeff_zero] at hc
    omega
  have hgap := cf.eq_gap_balanced hd he hβ hγ i j
  rw [ite_eq_right hi_not, ite_eq_right hj_not, zero_add, zero_add] at hgap
  have hgap_ne : cf.gapRowPoly β γ i j ≠ 0 := by
    rw [hgap]
    have hX1 : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff 1) h0
      simp [Polynomial.coeff_one] at hc
    exact mul_ne_zero (mul_ne_zero hX1 hL_ne) hM_ne
  have heval0 : (cf.gapRowPoly β γ i j).eval 1 = 0 := by
    rw [hgap]; simp
  have hpos : 1 ≤ (cf.gapRowPoly β γ i j).eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    have hmem : (cf.gapRowPoly β γ i j).natDegree ∈
        Finset.range ((cf.gapRowPoly β γ i j).natDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hle := Finset.single_le_sum (f := fun r => (cf.gapRowPoly β γ i j).coeff r * 1 ^ r)
      (fun r _ => by
        rw [one_pow, mul_one, cf.gapRowPoly_coeff]
        split_ifs <;> norm_num) hmem
    have hlead : (cf.gapRowPoly β γ i j).coeff (cf.gapRowPoly β γ i j).natDegree = 1 := by
      have hne : (cf.gapRowPoly β γ i j).coeff (cf.gapRowPoly β γ i j).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hgap_ne
      rw [cf.gapRowPoly_coeff] at hne ⊢
      split_ifs at hne ⊢ <;> simp_all
    rw [one_pow, mul_one, hlead] at hle
    exact hle
  omega

private lemma diffAbove_coeff_agree₂ {n H : ℕ} (hn : 1 ≤ n) {S S' T T' : Finset ℕ}
    (hST : IsLiftedComplement n S T) (hST' : IsLiftedComplement n S' T')
    (hS : ∀ x ≤ H, x ∈ S ↔ x ∈ S') (hT : ∀ x ≤ H, x ∈ T ↔ x ∈ T')
    {k : ℕ} (hk : k ≤ H) :
    (k ∈ diffAbove n S T) ↔ (k ∈ diffAbove n S' T') := by
  obtain ⟨⟨t, s⟩, ⟨ht, hs, hmod⟩, _⟩ := hST.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
  obtain ⟨⟨t', s'⟩, ⟨ht', hs', hmod'⟩, _⟩ := hST'.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
  dsimp only at ht hs hmod ht' hs' hmod'
  have hiff1 : (k ∈ diffAbove n S T) ↔ k < s + t := by
    rw [mem_diffAbove_iff]
    constructor
    · rintro ⟨s₁, hs₁, t₁, ht₁, hmod₁, hlt₁⟩
      obtain ⟨rfl, rfl⟩ := hST.2 t₁ ht₁ s₁ hs₁ t ht s hs
        (by rw [add_comm t₁ s₁, hmod₁, ← hmod])
      exact hlt₁
    · intro hlt; exact ⟨s, hs, t, ht, by rw [add_comm s t, hmod], hlt⟩
  have hiff2 : (k ∈ diffAbove n S' T') ↔ k < s' + t' := by
    rw [mem_diffAbove_iff]
    constructor
    · rintro ⟨s₁, hs₁, t₁, ht₁, hmod₁, hlt₁⟩
      obtain ⟨rfl, rfl⟩ := hST'.2 t₁ ht₁ s₁ hs₁ t' ht' s' hs'
        (by rw [add_comm t₁ s₁, hmod₁, ← hmod'])
      exact hlt₁
    · intro hlt; exact ⟨s', hs', t', ht', by rw [add_comm s' t', hmod'], hlt⟩
  rw [hiff1, hiff2]
  by_cases h1 : k < s + t <;> by_cases h2 : k < s' + t'
  · simp [h1, h2]
  · exfalso; apply h2
    have hs'_H : s' ≤ H := by omega
    have ht'_H : t' ≤ H := by omega
    obtain ⟨ht_eq, hs_eq⟩ := hST.2 t' ((hT t' ht'_H).mpr ht') s' ((hS s' hs'_H).mpr hs')
      t ht s hs (by rw [hmod', ← hmod])
    omega
  · exfalso; apply h1
    have hs_H : s ≤ H := by omega
    have ht_H : t ≤ H := by omega
    obtain ⟨ht_eq, hs_eq⟩ := hST'.2 t ((hT t ht_H).mp ht) s ((hS s hs_H).mp hs)
      t' ht' s' hs' (by rw [hmod, ← hmod'])
    omega
  · simp [h1, h2]

private lemma sum_range_X_pow_sub_one_mul {n : ℕ} (_hn : 1 ≤ n) (E : Polynomial ℤ)
    {r : ℕ} (hr : r < n) (K : ℕ) :
    ∑ m ∈ Finset.range (K + 1), ((Polynomial.X ^ n - 1) * E).coeff (r + m * n) =
      -E.coeff (r + K * n) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, zero_mul, add_zero]
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_right (by omega), zero_sub]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul']
    have hge : n ≤ r + (K + 1) * n := by nlinarith
    rw [ite_eq_left hge]
    have hsub : r + (K + 1) * n - n = r + K * n := by rw [add_mul, one_mul]; omega
    rw [hsub]
    ring

private lemma prod_sum_X_pow_coeff_card {S T : Finset ℕ} (k : ℕ) :
    ((S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
      (T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff k =
      ((S ×ˢ T).filter fun p => p.1 + p.2 = k).card := by
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  have h1 : ∀ i ∈ S,
      ((Polynomial.X : Polynomial ℤ) ^ i * T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j).coeff k =
        if i ≤ k ∧ k - i ∈ T then 1 else 0 := by
    intro i _
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have h2 : ∀ j ∈ T, ((Polynomial.X : Polynomial ℤ) ^ i * (Polynomial.X : Polynomial ℤ) ^ j).coeff k =
        if i + j = k then 1 else 0 := fun j _ => by
      rw [← pow_add, Polynomial.coeff_X_pow]; simp [eq_comm]
    rw [Finset.sum_congr rfl h2]
    by_cases hki : i ≤ k ∧ k - i ∈ T
    · rw [ite_eq_left hki, Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd hki.2 hnot
    · rw [ite_eq_right hki]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ite_eq_right]; intro heq; apply hki; exact ⟨by omega, by rwa [show k - i = j by omega]⟩
  rw [Finset.sum_congr rfl h1]
  have hcard : (((S ×ˢ T).filter fun p => p.1 + p.2 = k).card : ℤ) =
      ∑ i ∈ S, if i ≤ k ∧ k - i ∈ T then (1 : ℤ) else 0 := by
    have hinj : ∀ p ∈ (S ×ˢ T).filter (fun p => p.1 + p.2 = k),
        ∀ q ∈ (S ×ˢ T).filter (fun p => p.1 + p.2 = k), p.1 = q.1 → p = q := by
      intro p hp q hq heq
      rw [Finset.mem_filter] at hp hq
      exact Prod.ext heq (by omega)
    have himg : ((S ×ˢ T).filter (fun p => p.1 + p.2 = k)).image Prod.fst =
        S.filter (fun i => i ≤ k ∧ k - i ∈ T) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
        exact ⟨ha, by omega, by rwa [show k - a = b by omega]⟩
      · rintro ⟨hi, hle, hsub⟩
        exact ⟨(i, k - i), ⟨⟨hi, hsub⟩, by omega⟩, rfl⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  exact hcard.symm

private lemma isLiftedComplement_pair_of_diff_eq {n : ℕ} (hn : 1 ≤ n)
    {S T U V : Finset ℕ} (hUV : IsLiftedComplement n U V) (E : Polynomial ℤ)
    (heq : (S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
        (T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j) -
      (U.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
        (V.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j) =
      (Polynomial.X ^ n - 1) * E) :
    IsLiftedComplement n S T := by
  let K_max : ℕ := max (S.sup id + T.sup id) (max (U.sup id + V.sup id) E.natDegree) + 1
  have hfib : ∀ r < n, ((S ×ˢ T).filter fun p => (p.1 + p.2) % n = r).card = 1 := by
    intro r hr
    have hUV_sum : (∑ m ∈ Finset.range (K_max + 1),
        ((U.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
          (V.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff (r + m * n)) = 1 := by
      obtain ⟨⟨v, u⟩, ⟨hv, hu, hmod⟩, _⟩ := hUV.existsUnique_add_mod hn r hr
      dsimp only at hv hu hmod
      have hterm : ∀ m ∈ Finset.range (K_max + 1),
          ((U.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
            (V.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff (r + m * n) =
            if r + m * n = u + v then 1 else 0 := fun m _ => by
        refine prod_sum_X_pow_coeff_of_isLiftedComplement hn hUV hu hv ?_
        rw [add_comm u v, hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      rw [Finset.sum_congr rfl hterm]
      have hu_le : u ≤ U.sup id := Finset.le_sup (f := id) hu
      have hv_le : v ≤ V.sup id := Finset.le_sup (f := id) hv
      have hdiv_lt : (u + v) / n ∈ Finset.range (K_max + 1) := by
        rw [Finset.mem_range]
        have h1 : (u + v) / n ≤ u + v := Nat.div_le_self _ _
        omega
      have huv_eq : r + ((u + v) / n) * n = u + v := by
        have hm := Nat.mod_add_div (u + v) n
        rw [add_comm v u] at hmod
        rw [hmod, mul_comm n ((u + v) / n)] at hm
        exact hm
      rw [Finset.sum_eq_single ((u + v) / n)]
      · rw [ite_eq_left huv_eq]
      · intro m _ hne; rw [ite_eq_right]; intro h1; apply hne
        exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel (h1.trans huv_eq.symm))
      · intro hnot; exact absurd hdiv_lt hnot
    have hE0 : E.coeff (r + K_max * n) = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hle : K_max ≤ K_max * n := Nat.le_mul_of_pos_right K_max (by omega)
      omega
    have hdiff_sum : (∑ m ∈ Finset.range (K_max + 1),
        (((S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
          (T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff (r + m * n) -
         ((U.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
          (V.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff (r + m * n))) = 0 := by
      have hcongr : ∀ m ∈ Finset.range (K_max + 1),
          (((S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
            (T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff (r + m * n) -
           ((U.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
            (V.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff (r + m * n)) =
            ((Polynomial.X ^ n - 1) * E).coeff (r + m * n) := fun m _ => by
        have hc := congrArg (fun f : Polynomial ℤ => f.coeff (r + m * n)) heq
        rwa [Polynomial.coeff_sub] at hc
      rw [Finset.sum_congr rfl hcongr, sum_range_X_pow_sub_one_mul hn E hr K_max, hE0, neg_zero]
    rw [Finset.sum_sub_distrib, hUV_sum] at hdiff_sum
    have hST_sum : (∑ m ∈ Finset.range (K_max + 1),
        ((S.sum fun i => (Polynomial.X : Polynomial ℤ) ^ i) *
          (T.sum fun j => (Polynomial.X : Polynomial ℤ) ^ j)).coeff (r + m * n)) = 1 := by
      omega
    have hST_card : (∑ m ∈ Finset.range (K_max + 1),
        (((S ×ˢ T).filter fun p => p.1 + p.2 = r + m * n).card : ℤ)) = 1 := by
      rw [← hST_sum]
      exact Finset.sum_congr rfl fun m _ => (prod_sum_X_pow_coeff_card (r + m * n)).symm
    have hpart : ((S ×ˢ T).filter fun p => (p.1 + p.2) % n = r) =
        (Finset.range (K_max + 1)).biUnion fun m =>
          (S ×ˢ T).filter fun p => p.1 + p.2 = r + m * n := by
      ext ⟨s, t⟩
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product]
      constructor
      · rintro ⟨⟨hs, ht⟩, hmod⟩
        refine ⟨(s + t) / n, ?_, ⟨hs, ht⟩, ?_⟩
        · have hs_le : s ≤ S.sup id := Finset.le_sup (f := id) hs
          have ht_le : t ≤ T.sup id := Finset.le_sup (f := id) ht
          have h1 : (s + t) / n ≤ s + t := Nat.div_le_self _ _
          omega
        · have hm := Nat.mod_add_div (s + t) n
          rw [hmod, mul_comm n ((s + t) / n)] at hm
          exact hm.symm
      · rintro ⟨m, _, ⟨hs, ht⟩, heq_st⟩
        exact ⟨⟨hs, ht⟩, by rw [heq_st, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
    have hdisj : Set.PairwiseDisjoint ↑(Finset.range (K_max + 1))
        (fun m => (S ×ˢ T).filter fun p => p.1 + p.2 = r + m * n) := by
      intro m₁ _ m₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      apply hne
      exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel (hp₁.2.symm.trans hp₂.2))
    rw [hpart, Finset.card_biUnion hdisj]
    have hnat : ∑ m ∈ Finset.range (K_max + 1),
        ((S ×ˢ T).filter fun p => p.1 + p.2 = r + m * n).card = 1 := by
      exact_mod_cast hST_card
    exact hnat
  have hpart_all : (S ×ˢ T) = (Finset.range n).biUnion fun r =>
      (S ×ˢ T).filter fun p => (p.1 + p.2) % n = r := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hp => ⟨(p.1 + p.2) % n, Nat.mod_lt _ (by omega), hp, rfl⟩,
      fun ⟨_, _, hp, _⟩ => hp⟩
  have hdisj_all : Set.PairwiseDisjoint ↑(Finset.range n)
      (fun r => (S ×ˢ T).filter fun p => (p.1 + p.2) % n = r) := by
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hcard_mul : S.card * T.card = n := by
    rw [← Finset.card_product, hpart_all, Finset.card_biUnion hdisj_all]
    rw [Finset.sum_congr rfl fun r hr => hfib r (Finset.mem_range.mp hr)]
    simp [Finset.card_range]
  refine ⟨hcard_mul, fun t₁ ht₁ s₁ hs₁ t₂ ht₂ s₂ hs₂ heq => ?_⟩
  let r := (t₁ + s₁) % n
  have hr : r < n := Nat.mod_lt _ (by omega)
  have hle : ((S ×ˢ T).filter fun p => (p.1 + p.2) % n = r).card ≤ 1 := by
    rw [hfib r hr]
  have hp1 : (s₁, t₁) ∈ (S ×ˢ T).filter fun p => (p.1 + p.2) % n = r := by
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hs₁, ht₁⟩, by rw [add_comm s₁ t₁]⟩
  have hp2 : (s₂, t₂) ∈ (S ×ˢ T).filter fun p => (p.1 + p.2) % n = r := by
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hs₂, ht₂⟩, by rw [add_comm s₂ t₂, ← heq]⟩
  have heq_p := Finset.card_le_one.mp hle _ hp1 _ hp2
  exact ⟨(Prod.ext_iff.mp heq_p).2, (Prod.ext_iff.mp heq_p).1⟩

private structure BalancedChart (A : Type*) (a : A) (n H : ℕ) where
  P₀ : Finset ℕ
  Q₀ : Finset ℕ
  hPQ : IsIntervalFact n P₀ Q₀
  U : A → ℕ → Finset ℕ
  V : A → ℕ → Finset ℕ
  hU : ∀ γ ≠ a, ∀ j ∈ Q₀, IsLiftedComplement n Q₀ (U γ j)
  hV : ∀ β ≠ a, ∀ i ≤ H, IsLiftedComplement n P₀ (V β i)
  hUV : ∀ β ≠ a, ∀ i ≤ H, ∀ γ ≠ a, ∀ j ∈ Q₀, IsLiftedComplement n (V β i) (U γ j)
  hnonneg : ∀ β ≠ a, ∀ i ≤ H, i ∉ P₀ → ∀ γ ≠ a, ∀ j ∈ Q₀, ∀ r < n,
    ∀ q ∈ Q₀, ∀ uq ∈ U γ j, (q + uq) % n = r →
    ∀ v ∈ V β i, ∀ u ∈ U γ j, (v + u) % n = r →
    q + uq ≤ v + u

private lemma evalPowFPS_finsetSum_single_a {A : Type*} [DecidableEq A] (a : A) (S : Finset ℕ) :
    evalPowFPS a (S.sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) =
      ∑ k ∈ S, FPS.single (List.replicate k a) (1 : ℤ) :=
  evalPowFPS_finsetSum a S

private lemma nonACount_eq_succ_iff {A : Type*} [DecidableEq A] (a : A) (w : List A) (k : ℕ) :
    nonACount a w = k + 1 ↔
      ∃ i : ℕ, ∃ β : A, ∃ u : List A, β ≠ a ∧ nonACount a u = k ∧
        w = List.replicate i a ++ [β] ++ u := by
  constructor
  · intro hw
    induction w with
    | nil => rw [nonACount_nil] at hw; omega
    | cons c cs ih =>
      by_cases hc : c = a
      · subst hc
        rw [nonACount_cons, ite_eq_left rfl] at hw
        obtain ⟨i, β, u, hβ, hu, hcs⟩ := ih hw
        exact ⟨i + 1, β, u, hβ, hu, by rw [hcs, List.replicate_succ]; simp [List.append_assoc]⟩
      · rw [nonACount_cons, ite_eq_right hc] at hw
        exact ⟨0, c, cs, hc, by omega, by simp⟩
  · rintro ⟨i, β, u, hβ, hu, hw⟩
    subst hw
    rw [List.append_assoc, List.singleton_append, nonACount_append, nonACount_replicate_self,
      zero_add, nonACount_cons, ite_eq_right hβ, hu]

private lemma nonACount_eq_one_iff {A : Type*} [DecidableEq A] {a : A} {w : List A} :
    nonACount a w = 1 ↔
      ∃ i : ℕ, ∃ β : A, ∃ j : ℕ, β ≠ a ∧
        w = List.replicate i a ++ [β] ++ List.replicate j a := by
  rw [nonACount_eq_succ_iff]
  constructor
  · rintro ⟨i, β, u, hβ, hu, hw⟩
    subst hw
    obtain ⟨j, hj⟩ := (nonACount_eq_zero_iff_exists_replicate a u).mp hu
    subst hj
    exact ⟨i, β, j, hβ, rfl⟩
  · rintro ⟨i, β, j, hβ, hw⟩
    subst hw
    exact ⟨i, β, List.replicate j a, hβ, nonACount_replicate_self a j, rfl⟩

private lemma nonACount_eq_two_iff {A : Type*} [DecidableEq A] {a : A} {w : List A} :
    nonACount a w = 2 ↔
      ∃ i : ℕ, ∃ β : A, ∃ k : ℕ, ∃ γ : A, ∃ j : ℕ, β ≠ a ∧ γ ≠ a ∧
        w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a := by
  rw [nonACount_eq_succ_iff]
  constructor
  · rintro ⟨i, β, u, hβ, hu, hw⟩
    subst hw
    obtain ⟨k, γ, j, hγ, hu'⟩ := nonACount_eq_one_iff.mp hu
    subst hu'
    exact ⟨i, β, k, γ, j, hβ, hγ, by simp [List.append_assoc]⟩
  · rintro ⟨i, β, k, γ, j, hβ, hγ, hw⟩
    subst hw
    refine ⟨i, β, List.replicate k a ++ [γ] ++ List.replicate j a, hβ, ?_, by simp [List.append_assoc]⟩
    exact nonACount_eq_one_iff.mpr ⟨k, γ, j, hγ, rfl⟩

private lemma nonACount_eq_three_iff {A : Type*} [DecidableEq A] {a : A} {w : List A} :
    nonACount a w = 3 ↔
      ∃ i : ℕ, ∃ β : A, ∃ k : ℕ, ∃ γ : A, ∃ m : ℕ, ∃ δ : A, ∃ j : ℕ,
        β ≠ a ∧ γ ≠ a ∧ δ ≠ a ∧
        w = List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a := by
  rw [nonACount_eq_succ_iff]
  constructor
  · rintro ⟨i, β, u, hβ, hu, hw⟩
    subst hw
    obtain ⟨k, γ, m, δ, j, hγ, hδ, hu'⟩ := nonACount_eq_two_iff.mp hu
    subst hu'
    exact ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, by simp [List.append_assoc]⟩
  · rintro ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, hw⟩
    subst hw
    refine ⟨i, β, List.replicate k a ++ [γ] ++ List.replicate m a ++ [δ] ++ List.replicate j a,
      hβ, ?_, by simp [List.append_assoc]⟩
    exact nonACount_eq_two_iff.mpr ⟨k, γ, m, δ, j, hγ, hδ, rfl⟩

private lemma eq_of_replicate_cons_replicate_eq {A : Type*} {a b₁ b₂ : A}
    (hb₁ : b₁ ≠ a) (hb₂ : b₂ ≠ a) {i₁ k₁ i₂ k₂ : ℕ}
    (h : List.replicate i₁ a ++ [b₁] ++ List.replicate k₁ a =
      List.replicate i₂ a ++ [b₂] ++ List.replicate k₂ a) :
    b₁ = b₂ ∧ i₁ = i₂ ∧ k₁ = k₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hc := congrArg (fun l : List A => l[i₁]?) h
      have h1 : (List.replicate i₁ a ++ [b₁] ++ List.replicate k₁ a)[i₁]? = some b₁ := by
        rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
        simp
      have h2 : (List.replicate i₂ a ++ [b₂] ++ List.replicate k₂ a)[i₁]? = some a := by
        rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hlt]
      rw [h1, h2] at hc
      exact hb₁ (Option.some.inj hc)
    · have hc := congrArg (fun l : List A => l[i₂]?) h
      have h1 : (List.replicate i₁ a ++ [b₁] ++ List.replicate k₁ a)[i₂]? = some a := by
        rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hgt]
      have h2 : (List.replicate i₂ a ++ [b₂] ++ List.replicate k₂ a)[i₂]? = some b₂ := by
        rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
        simp
      rw [h1, h2] at hc
      exact hb₂ (Option.some.inj hc).symm
  subst hi
  have hrest := List.append_cancel_left (by simpa [List.append_assoc] using h :
    List.replicate i₁ a ++ ([b₁] ++ List.replicate k₁ a) =
      List.replicate i₁ a ++ ([b₂] ++ List.replicate k₂ a))
  simp only [List.singleton_append, List.cons.injEq] at hrest
  have hk : k₁ = k₂ := by
    have hlen := congrArg List.length hrest.2
    simp only [List.length_replicate] at hlen
    exact hlen
  exact ⟨hrest.1, rfl, hk⟩

private lemma extract_balancedChart {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    {C : Set (List A)} (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1)
    (hQ_anch : ∀ γ ≠ a, ∀ k j : ℕ,
      List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.Q → j ∈ cf.Q₀)
    (H₁ : ℕ) :
    ∃ ch : BalancedChart A a cf.order H₁,
      ch.P₀ = cf.P₀ ∧ ch.Q₀ = cf.Q₀ ∧
      (∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ k : ℕ,
        k ∈ diffAbove cf.order cf.Q₀ (ch.U γ j) ↔
          List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.Q) ∧
      (∀ β ≠ a, ∀ i ≤ H₁, ∀ k : ℕ,
        k ∈ diffAbove cf.order cf.P₀ (ch.V β i) ↔
          List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P) ∧
      (∀ β ≠ a, ∀ i ≤ H₁, ∀ j ∈ cf.Q₀,
        (FPS.char C).coeff (List.replicate i a ++ [β] ++ List.replicate j a) =
          (if i ∈ ch.U β j then (1 : ℤ) else 0) + (if j ∈ ch.V β i then 1 else 0) - 1) ∧
      (∀ β ≠ a, ∀ i ≤ H₁, ∀ j : ℕ, j ∉ cf.Q₀ →
        ((FPS.char C).coeff (List.replicate i a ++ [β] ++ List.replicate j a) =
          if j ∈ ch.V β i then (1 : ℤ) else 0)) ∧
      (∀ β ≠ a, ∀ i ≤ H₁, i ∈ cf.P₀ → ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ k : ℕ,
        (FPS.char C).coeff
            (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
          if k ∈ diffAbove cf.order (ch.V β i) (ch.U γ j) then (1 : ℤ) else 0) ∧
      (∀ β ≠ a, ∀ i ≤ H₁, i ∉ cf.P₀ → ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ k : ℕ,
        ∀ q ∈ cf.Q₀, ∀ uq ∈ ch.U γ j, (q + uq) % cf.order = k % cf.order →
        ∀ v ∈ ch.V β i, ∀ u ∈ ch.U γ j, (v + u) % cf.order = k % cf.order →
        (FPS.char C).coeff
            (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
          (if q + uq ≤ k then (1 : ℤ) else 0) - (if v + u ≤ k then 1 else 0)) := by
  classical
  let n := cf.order
  have hn : 1 ≤ n := cf.horder_pos
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  let P₀_poly : Polynomial ℤ := cf.P₀.sum fun i => Polynomial.X ^ i
  let Q₀_poly : Polynomial ℤ := cf.Q₀.sum fun q => Polynomial.X ^ q
  let N_poly : Polynomial ℤ := (Finset.range n).sum fun t => Polynomial.X ^ t
  have hP0Q0 : P₀_poly * Q₀_poly = N_poly := cf.interval_fact
  have hP0_layer : nonALayer a P_fps 0 = evalPowFPS a P₀_poly := by
    ext w
    rw [nonALayer_coeff]
    by_cases hw : nonACount a w = 0
    · rw [ite_eq_left hw]
      obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hw
      dsimp [P_fps, P₀_poly]
      rw [evalPowFPS_finsetSum, sum_single_coeff_eq_ite_run _ _ (fun x _ y _ h => by
        have := congrArg List.length h; simp at this; exact this)]
      have hex : (∃ x ∈ cf.P₀, List.replicate x a = List.replicate k a) ↔ k ∈ cf.P₀ :=
        ⟨fun ⟨x, hx, hxk⟩ => by have hlen := congrArg List.length hxk; simp at hlen; subst hlen; exact hx,
         fun hk => ⟨k, hk, rfl⟩⟩
      by_cases hk : k ∈ cf.P₀
      · rw [FPS.char_coeff, ite_eq_left (Finset.mem_coe.mpr ((cf.hP₀_iff k).mp hk)),
          ite_eq_left (hex.mpr hk)]
      · rw [FPS.char_coeff, ite_eq_right (fun h => hk ((cf.hP₀_iff k).mpr (Finset.mem_coe.mp h))),
          ite_eq_right (fun h => hk (hex.mp h))]
    · rw [ite_eq_right hw]
      dsimp [P₀_poly]
      rw [evalPowFPS_finsetSum, sum_coeff]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [FPS.single_coeff_of_ne]
      intro h; rw [h, nonACount_replicate_self] at hw; exact hw rfl
  have hQ0_layer : nonALayer a Q_fps 0 = evalPowFPS a Q₀_poly := by
    ext w
    rw [nonALayer_coeff]
    by_cases hw : nonACount a w = 0
    · rw [ite_eq_left hw]
      obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hw
      dsimp [Q_fps, Q₀_poly]
      rw [evalPowFPS_finsetSum, sum_single_coeff_eq_ite_run _ _ (fun x _ y _ h => by
        have := congrArg List.length h; simp at this; exact this)]
      have hex : (∃ x ∈ cf.Q₀, List.replicate x a = List.replicate k a) ↔ k ∈ cf.Q₀ :=
        ⟨fun ⟨x, hx, hxk⟩ => by have hlen := congrArg List.length hxk; simp at hlen; subst hlen; exact hx,
         fun hk => ⟨k, hk, rfl⟩⟩
      by_cases hk : k ∈ cf.Q₀
      · rw [FPS.char_coeff, ite_eq_left (Finset.mem_coe.mpr ((cf.hQ₀_iff k).mp hk)),
          ite_eq_left (hex.mpr hk)]
      · rw [FPS.char_coeff, ite_eq_right (fun h => hk ((cf.hQ₀_iff k).mpr (Finset.mem_coe.mp h))),
          ite_eq_right (fun h => hk (hex.mp h))]
    · rw [ite_eq_right hw]
      dsimp [Q₀_poly]
      rw [evalPowFPS_finsetSum, sum_coeff]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [FPS.single_coeff_of_ne]
      intro h; rw [h, nonACount_replicate_self] at hw; exact hw rfl
  have hC1_decomp : ∀ {γ : A}, γ ≠ a → ∀ k r : ℕ,
      (FPS.char C).coeff (List.replicate k a ++ [γ] ++ List.replicate r a) =
        (if r ∈ cf.Q₀ then
          (P₀_poly * (1 + (Polynomial.X - 1) * cf.rightColPoly γ r)).coeff k else 0) +
        (cf.leftRowPoly γ k * (Polynomial.X - 1) * Q₀_poly).coeff r := by
    intro γ hγ k r
    let w := List.replicate k a ++ [γ] ++ List.replicate r a
    have hbw : nonACount a w = 1 := by simp [w, hγ]
    have hlay := congrArg (fun G : FPS A ℤ => G.coeff w) cf.nonALayer_char_1
    rw [nonALayer_coeff, ite_eq_left hbw] at hlay
    change (FPS.char C).coeff w =
      ((nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w +
       (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff w) +
      (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1).coeff w at hlay
    have hterm0 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) *
        nonALayer a Q_fps 0).coeff w =
        if k ∈ cf.P₀ ∧ r ∈ cf.Q₀ then 1 else 0 := by
      have hm := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hγ 0 0
        (nonACount_replicate_self a k) (nonACount_replicate_self a r)
      change (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) *
          nonALayer a Q_fps 0).coeff (List.replicate k a ++ [γ] ++ List.replicate r a) = _
      rw [hm]
      have h1 : P_fps.coeff (List.replicate k a) =
          if k ∈ cf.P₀ then 1 else 0 := by
        dsimp [P_fps]; rw [FPS.char_coeff]
        by_cases hkP : k ∈ cf.P₀
        · rw [ite_eq_left (Finset.mem_coe.mpr ((cf.hP₀_iff k).mp hkP)), ite_eq_left hkP]
        · rw [ite_eq_right (fun h => hkP ((cf.hP₀_iff k).mpr (Finset.mem_coe.mp h))), ite_eq_right hkP]
      have h2 : Q_fps.coeff (List.replicate r a) =
          if r ∈ cf.Q₀ then 1 else 0 := by
        dsimp [Q_fps]; rw [FPS.char_coeff]
        by_cases hrQ : r ∈ cf.Q₀
        · rw [ite_eq_left (Finset.mem_coe.mpr ((cf.hQ₀_iff r).mp hrQ)), ite_eq_left hrQ]
        · rw [ite_eq_right (fun h => hrQ ((cf.hQ₀_iff r).mpr (Finset.mem_coe.mp h))), ite_eq_right hrQ]
      rw [h1, h2]
      by_cases hkP : k ∈ cf.P₀ <;> by_cases hrQ : r ∈ cf.Q₀ <;> simp [hkP, hrQ]
    have hterm_Q1 : (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) *
        nonALayer a Q_fps 1).coeff w =
        if r ∈ cf.Q₀ then ((Polynomial.X - 1) * P₀_poly * cf.rightColPoly γ r).coeff k else 0 := by
      have heq_fps : nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1 =
          evalPowFPS a (P₀_poly * (Polynomial.X - 1)) * nonALayer a Q_fps 1 := by
        rw [hP0_layer, map_mul, evalPowFPS_X_sub_one]
      rw [heq_fps, show w = List.replicate k a ++ ([γ] ++ List.replicate r a) by
        simp [w, List.append_assoc]]
      let S_M : Finset ℕ :=
        (Finset.range ((cf.rightColPoly γ r).natDegree + 1)).filter
          fun m => List.replicate m a ++ [γ] ++ List.replicate r a ∈ cf.Q
      have hsupp_Q : ∀ z, Q_fps.coeff (List.replicate z a ++ ([γ] ++ List.replicate r a)) =
          if z ∈ S_M then 1 else 0 := by
        intro z
        rw [← List.append_assoc]
        dsimp [Q_fps]
        rw [FPS.char_coeff]
        by_cases hmem : List.replicate z a ++ [γ] ++ List.replicate r a ∈ cf.Q
        · have hz_le : z < (cf.rightColPoly γ r).natDegree + 1 := by
            by_contra hgt
            have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt
              (by omega : (cf.rightColPoly γ r).natDegree < z)
            rw [cf.rightColPoly_coeff, ite_eq_left hmem] at h0
            omega
          have hz : z ∈ S_M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_le, hmem⟩
          rw [ite_eq_left (Finset.mem_coe.mpr hmem), ite_eq_left hz]
        · have hz : z ∉ S_M := fun h => hmem (Finset.mem_filter.mp h).2
          rw [ite_eq_right (fun h => hmem (Finset.mem_coe.mp h)), ite_eq_right hz]
      have hmul := evalPowFPS_mul_nonALayer_coeff a Q_fps 1 S_M ([γ] ++ List.replicate r a)
        (by simp [hγ]) hsupp_Q (Or.inr ⟨γ, List.replicate r a, hγ, rfl⟩)
        (P₀_poly * (Polynomial.X - 1)) k
      rw [hmul]
      by_cases hrQ : r ∈ cf.Q₀
      · rw [ite_eq_left hrQ]
        have hM_eq : cf.rightColPoly γ r = S_M.sum fun m => (Polynomial.X : Polynomial ℤ) ^ m := by
          ext m
          rw [cf.rightColPoly_coeff, coeff_finset_sum_X_pow_run]
          by_cases hm : List.replicate m a ++ [γ] ++ List.replicate r a ∈ cf.Q
          · have hm_lt : m < (cf.rightColPoly γ r).natDegree + 1 := by
              by_contra hgt
              have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt
                (by omega : (cf.rightColPoly γ r).natDegree < m)
              rw [cf.rightColPoly_coeff, ite_eq_left hm] at h0
              omega
            have hm_S : m ∈ S_M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm⟩
            rw [ite_eq_left hm, ite_eq_left hm_S]
          · have hm_S : m ∉ S_M := fun h => hm (Finset.mem_filter.mp h).2
            rw [ite_eq_right hm, ite_eq_right hm_S]
        rw [← hM_eq, show P₀_poly * (Polynomial.X - 1) * cf.rightColPoly γ r =
          (Polynomial.X - 1) * P₀_poly * cf.rightColPoly γ r by ring]
      · rw [ite_eq_right hrQ]
        have hS_empty : S_M = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m hm
          dsimp [S_M] at hm
          rw [Finset.mem_filter] at hm
          exact hrQ (hQ_anch γ hγ m r hm.2)
        rw [hS_empty, Finset.sum_empty, mul_zero, Polynomial.coeff_zero]
    have hterm_P1 : (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) *
        nonALayer a Q_fps 0).coeff w =
        (cf.leftRowPoly γ k * (Polynomial.X - 1) * Q₀_poly).coeff r := by
      have heq_fps : nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0 =
          nonALayer a P_fps 1 * evalPowFPS a ((Polynomial.X - 1) * Q₀_poly) := by
        rw [hQ0_layer, map_mul, evalPowFPS_X_sub_one, mul_assoc]
      rw [heq_fps]
      let S_L : Finset ℕ :=
        (Finset.range ((cf.leftRowPoly γ k).natDegree + 1)).filter
          fun m => List.replicate k a ++ [γ] ++ List.replicate m a ∈ cf.P
      have hsupp_P : ∀ z, P_fps.coeff ((List.replicate k a ++ [γ]) ++ List.replicate z a) =
          if z ∈ S_L then 1 else 0 := by
        intro z
        dsimp [P_fps]
        rw [FPS.char_coeff]
        by_cases hmem : List.replicate k a ++ [γ] ++ List.replicate z a ∈ cf.P
        · have hz_le : z < (cf.leftRowPoly γ k).natDegree + 1 := by
            by_contra hgt
            have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt
              (by omega : (cf.leftRowPoly γ k).natDegree < z)
            rw [cf.leftRowPoly_coeff, ite_eq_left hmem] at h0
            omega
          have hz : z ∈ S_L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_le, hmem⟩
          rw [ite_eq_left (Finset.mem_coe.mpr hmem), ite_eq_left hz]
        · have hz : z ∉ S_L := fun h => hmem (Finset.mem_filter.mp h).2
          rw [ite_eq_right (fun h => hmem (Finset.mem_coe.mp h)), ite_eq_right hz]
      have hL_eq : cf.leftRowPoly γ k = S_L.sum fun m => (Polynomial.X : Polynomial ℤ) ^ m := by
        ext m
        rw [cf.leftRowPoly_coeff, coeff_finset_sum_X_pow_run]
        by_cases hm : List.replicate k a ++ [γ] ++ List.replicate m a ∈ cf.P
        · have hm_lt : m < (cf.leftRowPoly γ k).natDegree + 1 := by
            by_contra hgt
            have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt
              (by omega : (cf.leftRowPoly γ k).natDegree < m)
            rw [cf.leftRowPoly_coeff, ite_eq_left hm] at h0
            omega
          have hm_S : m ∈ S_L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm⟩
          rw [ite_eq_left hm, ite_eq_left hm_S]
        · have hm_S : m ∉ S_L := fun h => hm (Finset.mem_filter.mp h).2
          rw [ite_eq_right hm, ite_eq_right hm_S]
      rw [show w = (List.replicate k a ++ [γ]) ++ List.replicate r a by rfl]
      have hmul := nonALayer_mul_evalPowFPS_coeff a P_fps 1 S_L (List.replicate k a ++ [γ])
        (by simp [hγ]) hsupp_P (Or.inr ⟨List.replicate k a, γ, hγ, rfl⟩)
        ((Polynomial.X - 1) * Q₀_poly) r
      rw [hmul, ← hL_eq, mul_assoc]
    rw [hlay, hterm0, hterm_Q1, hterm_P1]
    by_cases hrQ : r ∈ cf.Q₀
    · rw [ite_eq_left hrQ, ite_eq_left hrQ]
      have hP0_k : (if k ∈ cf.P₀ ∧ r ∈ cf.Q₀ then (1 : ℤ) else 0) = P₀_poly.coeff k := by
        dsimp [P₀_poly]; rw [coeff_finset_sum_X_pow_run]
        by_cases hk : k ∈ cf.P₀
        · rw [ite_eq_left ⟨hk, hrQ⟩, ite_eq_left hk]
        · rw [ite_eq_right (fun h => hk h.1), ite_eq_right hk]
      rw [hP0_k]
      have hU_split : (P₀_poly * (1 + (Polynomial.X - 1) * cf.rightColPoly γ r)).coeff k =
          P₀_poly.coeff k + ((Polynomial.X - 1) * P₀_poly * cf.rightColPoly γ r).coeff k := by
        rw [mul_add, mul_one, Polynomial.coeff_add]
        congr 1; ring_nf
      rw [hU_split]; ring
    · rw [ite_eq_right hrQ, ite_eq_right hrQ, ite_eq_right (fun h => hrQ h.2)]; ring
  -- Step 1: Extract U_{γ, j} for γ ≠ a, j ∈ Q₀
  let U_poly : A → ℕ → Polynomial ℤ := fun γ j =>
    P₀_poly * (1 + (Polynomial.X - 1) * cf.rightColPoly γ j)
  have hU_nonneg : ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ k : ℕ, 0 ≤ (U_poly γ j).coeff k := by
    intro γ hγ j hj k
    let L := cf.leftRowPoly γ k
    let F := L * (Polynomial.X - 1) * Q₀_poly
    have hPF : P₀_poly * F = (Polynomial.X ^ n - 1) * L := by
      calc P₀_poly * F
          = L * (P₀_poly * Q₀_poly) * (Polynomial.X - 1) := by dsimp [F]; ring
        _ = L * N_poly * (Polynomial.X - 1) := by rw [hP0Q0]
        _ = L * (N_poly * (Polynomial.X - 1)) := by ring
        _ = L * (Polynomial.X ^ n - 1) := by
          congr 1; exact geom_sum_mul (Polynomial.X : Polynomial ℤ) n
        _ = (Polynomial.X ^ n - 1) * L := by ring
    have hF_nonneg_out : ∀ r : ℕ, r ∉ cf.Q₀ → 0 ≤ F.coeff r := by
      intro r hr
      have hc := hC1_decomp hγ k r
      rw [ite_eq_right hr, zero_add] at hc
      rw [← hc, FPS.char_coeff]
      split_ifs <;> norm_num
    have hPF_le : (P₀_poly * F).coeff j ≤ 0 := by
      rw [hPF, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      have hj_lt : j < n := IsIntervalFact.lt_of_mem_right hn cf.interval_fact hj
      rw [ite_eq_right (by omega), zero_sub]
      have hL_nonneg : 0 ≤ L.coeff j := by
        dsimp [L]; rw [cf.leftRowPoly_coeff]; split_ifs <;> norm_num
      omega
    have hPF_expand : (P₀_poly * F).coeff j =
        F.coeff j + ∑ p ∈ cf.P₀.erase 0, (if p ≤ j then F.coeff (j - p) else 0) := by
      dsimp [P₀_poly]
      rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
      have h0P : 0 ∈ cf.P₀ := IsIntervalFact.zero_mem_left hn cf.interval_fact
      rw [← Finset.add_sum_erase cf.P₀ _ h0P]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Polynomial.coeff_X_pow_mul']
    have hsum_nonneg : 0 ≤ ∑ p ∈ cf.P₀.erase 0, (if p ≤ j then F.coeff (j - p) else 0) := by
      refine Finset.sum_nonneg fun p hp => ?_
      rw [Finset.mem_erase] at hp
      by_cases hpj : p ≤ j
      · rw [ite_eq_left hpj]
        refine hF_nonneg_out (j - p) fun hmem => hp.1 ?_
        have hu := IsIntervalFact.unique_sum cf.interval_fact hp.2 hmem
          (IsIntervalFact.zero_mem_left hn cf.interval_fact) hj (by omega)
        exact hu.1
      · rw [ite_eq_right hpj]
    have hFj_le : F.coeff j ≤ 0 := by linarith
    have hCj := hC1_decomp hγ k j
    rw [ite_eq_left hj] at hCj
    have hCj_nonneg : (0 : ℤ) ≤ (FPS.char C).coeff (List.replicate k a ++ [γ] ++ List.replicate j a) := by
      rw [FPS.char_coeff]; split_ifs <;> norm_num
    change (FPS.char C).coeff (List.replicate k a ++ [γ] ++ List.replicate j a) =
      (U_poly γ j).coeff k + F.coeff j at hCj
    have hUeq : (U_poly γ j).coeff k =
        (FPS.char C).coeff (List.replicate k a ++ [γ] ++ List.replicate j a) - F.coeff j :=
      eq_sub_of_add_eq hCj.symm
    rw [hUeq]
    exact sub_nonneg.mpr (le_trans hFj_le hCj_nonneg)
  let U_set : A → ℕ → Finset ℕ := fun γ j =>
    (Finset.range ((U_poly γ j).natDegree + 1)).filter fun k => (U_poly γ j).coeff k = 1
  have hU_res : ∀ γ ≠ a, ∀ j ∈ cf.Q₀,
      (∀ k, (U_poly γ j).coeff k = if k ∈ U_set γ j then 1 else 0) ∧
      IsLiftedComplement n cf.Q₀ (U_set γ j) ∧
      cf.rightColPoly γ j = (diffAbove n cf.Q₀ (U_set γ j)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k := by
    intro γ hγ j hj
    have heq : Q₀_poly * U_poly γ j = N_poly + (Polynomial.X ^ n - 1) * cf.rightColPoly γ j := by
      calc Q₀_poly * U_poly γ j
          = (P₀_poly * Q₀_poly) * (1 + (Polynomial.X - 1) * cf.rightColPoly γ j) := by
            dsimp [U_poly]; ring
        _ = N_poly * (1 + (Polynomial.X - 1) * cf.rightColPoly γ j) := by rw [hP0Q0]
        _ = N_poly + (N_poly * (Polynomial.X - 1)) * cf.rightColPoly γ j := by ring
        _ = N_poly + (Polynomial.X ^ n - 1) * cf.rightColPoly γ j := by
          rw [geom_sum_mul]
    have hM01 : ∀ k, (cf.rightColPoly γ j).coeff k = 0 ∨ (cf.rightColPoly γ j).coeff k = 1 := by
      intro k; rw [cf.rightColPoly_coeff]; split_ifs <;> simp
    exact isLiftedComplement_of_poly_eq hn (IsIntervalFact.zero_mem_right hn cf.interval_fact)
      (U_poly γ j) (cf.rightColPoly γ j) (hU_nonneg γ hγ j hj) hM01 heq
  -- Step 2: Extract V_{β, i} for β ≠ a, i : ℕ
  let V_poly : A → ℕ → Polynomial ℤ := fun β i =>
    Q₀_poly * (1 + (Polynomial.X - 1) * cf.leftRowPoly β i)
  have hV_nonneg : ∀ β ≠ a, ∀ i r : ℕ, 0 ≤ (V_poly β i).coeff r := by
    intro β hβ i r
    have hV_split : V_poly β i =
        Q₀_poly + cf.leftRowPoly β i * (Polynomial.X - 1) * Q₀_poly := by
      dsimp [V_poly]; ring
    rw [hV_split, Polynomial.coeff_add]
    have hc := hC1_decomp hβ i r
    by_cases hrQ : r ∈ cf.Q₀
    · rw [ite_eq_left hrQ] at hc
      have hQ0r : Q₀_poly.coeff r = 1 := by
        dsimp [Q₀_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_left hrQ]
      have hU_le1 : (U_poly β r).coeff i ≤ 1 := by
        rw [(hU_res β hβ r hrQ).1 i]; split_ifs <;> norm_num
      have hC_nonneg : (0 : ℤ) ≤
          (FPS.char C).coeff (List.replicate i a ++ [β] ++ List.replicate r a) := by
        rw [FPS.char_coeff]; split_ifs <;> norm_num
      change (FPS.char C).coeff (List.replicate i a ++ [β] ++ List.replicate r a) =
        (U_poly β r).coeff i + (cf.leftRowPoly β i * (Polynomial.X - 1) * Q₀_poly).coeff r at hc
      have hdiff : (cf.leftRowPoly β i * (Polynomial.X - 1) * Q₀_poly).coeff r =
          (FPS.char C).coeff (List.replicate i a ++ [β] ++ List.replicate r a) - (U_poly β r).coeff i :=
        eq_sub_of_add_eq' hc.symm
      rw [hQ0r, hdiff]
      exact (add_nonneg (sub_nonneg.mpr hU_le1) hC_nonneg).trans_eq (by ring)
    · rw [ite_eq_right hrQ, zero_add] at hc
      have hQ0r : Q₀_poly.coeff r = 0 := by
        dsimp [Q₀_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_right hrQ]
      rw [hQ0r, zero_add, ← hc, FPS.char_coeff]
      split_ifs <;> norm_num
  let V_set : A → ℕ → Finset ℕ := fun β i =>
    (Finset.range ((V_poly β i).natDegree + 1)).filter fun k => (V_poly β i).coeff k = 1
  have hV_res : ∀ β ≠ a, ∀ i : ℕ,
      (∀ k, (V_poly β i).coeff k = if k ∈ V_set β i then 1 else 0) ∧
      IsLiftedComplement n cf.P₀ (V_set β i) ∧
      cf.leftRowPoly β i = (diffAbove n cf.P₀ (V_set β i)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k := by
    intro β hβ i
    have heq : P₀_poly * V_poly β i = N_poly + (Polynomial.X ^ n - 1) * cf.leftRowPoly β i := by
      calc P₀_poly * V_poly β i
          = (P₀_poly * Q₀_poly) * (1 + (Polynomial.X - 1) * cf.leftRowPoly β i) := by
            dsimp [V_poly]; ring
        _ = N_poly * (1 + (Polynomial.X - 1) * cf.leftRowPoly β i) := by rw [hP0Q0]
        _ = N_poly + (N_poly * (Polynomial.X - 1)) * cf.leftRowPoly β i := by ring
        _ = N_poly + (Polynomial.X ^ n - 1) * cf.leftRowPoly β i := by
          rw [geom_sum_mul]
    have hL01 : ∀ k, (cf.leftRowPoly β i).coeff k = 0 ∨ (cf.leftRowPoly β i).coeff k = 1 := by
      intro k; rw [cf.leftRowPoly_coeff]; split_ifs <;> simp
    exact isLiftedComplement_of_poly_eq hn (IsIntervalFact.zero_mem_left hn cf.interval_fact)
      (V_poly β i) (cf.leftRowPoly β i) (hV_nonneg β hβ i) hL01 heq
  -- Step 3: Compatibility of (V_set β i, U_set γ j) and nonnegativity for i ∉ P₀
  have hVU_poly : ∀ β ≠ a, ∀ i : ℕ, ∀ γ ≠ a, ∀ j ∈ cf.Q₀,
      (V_set β i).sum (fun v => (Polynomial.X : Polynomial ℤ) ^ v) *
        (U_set γ j).sum (fun u => (Polynomial.X : Polynomial ℤ) ^ u) -
      (if i ∈ cf.P₀ then N_poly else Q₀_poly * (U_set γ j).sum (fun u => (Polynomial.X : Polynomial ℤ) ^ u)) =
        (Polynomial.X ^ n - 1) * cf.gapRowPoly β γ i j := by
    intro β hβ i γ hγ j hj
    have hV_eq : (V_set β i).sum (fun v => (Polynomial.X : Polynomial ℤ) ^ v) = V_poly β i := by
      ext k; rw [coeff_finset_sum_X_pow_run, (hV_res β hβ i).1 k]
    have hU_eq : (U_set γ j).sum (fun u => (Polynomial.X : Polynomial ℤ) ^ u) = U_poly γ j := by
      ext k; rw [coeff_finset_sum_X_pow_run, (hU_res γ hγ j hj).1 k]
    rw [hV_eq, hU_eq]
    have hgap := cf.eq_gap_balanced hd he hβ hγ i j
    rw [ite_eq_left hj] at hgap
    by_cases hi : i ∈ cf.P₀
    · rw [ite_eq_left hi] at hgap ⊢
      have hG : 1 + (Polynomial.X - 1) * cf.gapRowPoly β γ i j =
          (1 + (Polynomial.X - 1) * cf.leftRowPoly β i) *
            (1 + (Polynomial.X - 1) * cf.rightColPoly γ j) := by
        rw [hgap]; ring
      calc V_poly β i * U_poly γ j - N_poly
          = (P₀_poly * Q₀_poly) *
              ((1 + (Polynomial.X - 1) * cf.leftRowPoly β i) *
                (1 + (Polynomial.X - 1) * cf.rightColPoly γ j)) - N_poly := by
            dsimp [V_poly, U_poly]; ring
        _ = N_poly * (1 + (Polynomial.X - 1) * cf.gapRowPoly β γ i j) - N_poly := by
            rw [hP0Q0, ← hG]
        _ = (N_poly * (Polynomial.X - 1)) * cf.gapRowPoly β γ i j := by ring
        _ = (Polynomial.X ^ n - 1) * cf.gapRowPoly β γ i j := by rw [geom_sum_mul]
    · rw [ite_eq_right hi, zero_add] at hgap
      rw [ite_eq_right hi]
      have hG : cf.gapRowPoly β γ i j =
          cf.leftRowPoly β i * (1 + (Polynomial.X - 1) * cf.rightColPoly γ j) := by
        rw [hgap]; ring
      calc V_poly β i * U_poly γ j - Q₀_poly * U_poly γ j
          = ((Q₀_poly * (1 + (Polynomial.X - 1) * cf.leftRowPoly β i)) - Q₀_poly) *
              (P₀_poly * (1 + (Polynomial.X - 1) * cf.rightColPoly γ j)) := by
            dsimp [V_poly, U_poly]; ring
        _ = ((P₀_poly * Q₀_poly) * (Polynomial.X - 1)) *
              (cf.leftRowPoly β i * (1 + (Polynomial.X - 1) * cf.rightColPoly γ j)) := by ring
        _ = (N_poly * (Polynomial.X - 1)) * cf.gapRowPoly β γ i j := by rw [hP0Q0, ← hG]
        _ = (Polynomial.X ^ n - 1) * cf.gapRowPoly β γ i j := by rw [geom_sum_mul]
  have hUV_comp : ∀ β ≠ a, ∀ i : ℕ, ∀ γ ≠ a, ∀ j ∈ cf.Q₀,
      IsLiftedComplement n (V_set β i) (U_set γ j) := by
    intro β hβ i γ hγ j hj
    have hpoly := hVU_poly β hβ i γ hγ j hj
    by_cases hi : i ∈ cf.P₀
    · rw [ite_eq_left hi] at hpoly
      have hN_fact : N_poly =
          ((Finset.range n).sum fun t => (Polynomial.X : Polynomial ℤ) ^ t) *
            (({0} : Finset ℕ).sum fun q => (Polynomial.X : Polynomial ℤ) ^ q) := by
        simp [N_poly]
      have hN_lc : IsLiftedComplement n (Finset.range n) {0} :=
        IsLiftedComplement.of_isIntervalFact hn (by unfold IsIntervalFact; simp)
      rw [hN_fact] at hpoly
      exact isLiftedComplement_pair_of_diff_eq hn hN_lc (cf.gapRowPoly β γ i j) hpoly
    · rw [ite_eq_right hi] at hpoly
      exact isLiftedComplement_pair_of_diff_eq hn (hU_res γ hγ j hj).2.1
        (cf.gapRowPoly β γ i j) hpoly
  have hnonneg_all : ∀ β ≠ a, ∀ i : ℕ, i ∉ cf.P₀ → ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ r < n,
      ∀ q ∈ cf.Q₀, ∀ uq ∈ U_set γ j, (q + uq) % n = r →
      ∀ v ∈ V_set β i, ∀ u ∈ U_set γ j, (v + u) % n = r →
      q + uq ≤ v + u := by
    intro β hβ i hi γ hγ j hj r _hr q hq uq huq hmod_qu v hv u hu hmod_vu
    have hpoly := hVU_poly β hβ i γ hγ j hj
    rw [ite_eq_right hi] at hpoly
    have htele := telescoping_liftedComplement_diff hn (hUV_comp β hβ i γ hγ j hj)
      (hU_res γ hγ j hj).2.1 (cf.gapRowPoly β γ i j) (by rw [← hpoly])
    have hc := htele (v + u) v u q uq hv hu hq huq
      rfl (by rw [hmod_qu, hmod_vu])
    have hG_coeff : (cf.gapRowPoly β γ i j).coeff (v + u) =
        (FPS.char C).coeff
          (List.replicate i a ++ [β] ++ List.replicate (v + u) a ++ [γ] ++ List.replicate j a) := by
      rw [cf.gapRowPoly_coeff, FPS.char_coeff]
    have h01 : 0 ≤ (cf.gapRowPoly β γ i j).coeff (v + u) := by
      rw [hG_coeff, FPS.char_coeff]; split_ifs <;> norm_num
    rw [ite_eq_left le_rfl] at hc
    by_contra hlt
    rw [ite_eq_right (by omega)] at hc
    omega
  refine ⟨⟨cf.P₀, cf.Q₀, cf.interval_fact, U_set, V_set,
    fun γ hγ j hj => (hU_res γ hγ j hj).2.1,
    fun β hβ i _ => (hV_res β hβ i).2.1,
    fun β hβ i _ γ hγ j hj => hUV_comp β hβ i γ hγ j hj,
    fun β hβ i _ hi γ hγ j hj r hr q hq uq huq hmod_qu v hv u hu hmod_vu =>
      hnonneg_all β hβ i hi γ hγ j hj r hr q hq uq huq hmod_qu v hv u hu hmod_vu⟩,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγ j hj k
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff k) (hU_res γ hγ j hj).2.2
    rw [cf.rightColPoly_coeff, coeff_finset_sum_X_pow_run] at hc
    by_cases hk : k ∈ diffAbove n cf.Q₀ (U_set γ j)
    · rw [ite_eq_left hk] at hc
      constructor
      · intro _; by_contra hnot; rw [ite_eq_right hnot] at hc; omega
      · intro _; exact hk
    · rw [ite_eq_right hk] at hc
      constructor
      · intro h; exact absurd h hk
      · intro hmem; rw [ite_eq_left hmem] at hc; omega
  · intro β hβ i _ k
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff k) (hV_res β hβ i).2.2
    rw [cf.leftRowPoly_coeff, coeff_finset_sum_X_pow_run] at hc
    by_cases hk : k ∈ diffAbove n cf.P₀ (V_set β i)
    · rw [ite_eq_left hk] at hc
      constructor
      · intro _; by_contra hnot; rw [ite_eq_right hnot] at hc; omega
      · intro _; exact hk
    · rw [ite_eq_right hk] at hc
      constructor
      · intro h; exact absurd h hk
      · intro hmem; rw [ite_eq_left hmem] at hc; omega
  · intro β hβ i _ j hj
    have hc := hC1_decomp hβ i j
    rw [ite_eq_left hj] at hc
    have hV_split : V_poly β i = Q₀_poly + cf.leftRowPoly β i * (Polynomial.X - 1) * Q₀_poly := by
      dsimp [V_poly]; ring
    have hQ0j : Q₀_poly.coeff j = 1 := by
      dsimp [Q₀_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_left hj]
    have hVc := congrArg (fun f : Polynomial ℤ => f.coeff j) hV_split
    rw [Polynomial.coeff_add, hQ0j, (hV_res β hβ i).1 j] at hVc
    have hUc := (hU_res β hβ j hj).1 i
    change (FPS.char C).coeff _ = (U_poly β j).coeff i + _ at hc
    rw [hUc] at hc
    rw [hc]
    split_ifs at hVc ⊢ <;> linarith
  · intro β hβ i _ j hj
    have hc := hC1_decomp hβ i j
    rw [ite_eq_right hj, zero_add] at hc
    have hV_split : V_poly β i = Q₀_poly + cf.leftRowPoly β i * (Polynomial.X - 1) * Q₀_poly := by
      dsimp [V_poly]; ring
    have hQ0j : Q₀_poly.coeff j = 0 := by
      dsimp [Q₀_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_right hj]
    have hVc := congrArg (fun f : Polynomial ℤ => f.coeff j) hV_split
    rw [Polynomial.coeff_add, hQ0j, zero_add, (hV_res β hβ i).1 j] at hVc
    rw [hc, ← hVc]
  · intro β hβ i _ hi γ hγ j hj k
    have hpoly := hVU_poly β hβ i γ hγ j hj
    rw [ite_eq_left hi] at hpoly
    have hdiff := diffAbove_poly_eq hn (hUV_comp β hβ i γ hγ j hj)
    have hmul : (Polynomial.X ^ n - 1) * cf.gapRowPoly β γ i j =
        (Polynomial.X ^ n - 1) * ((diffAbove n (V_set β i) (U_set γ j)).sum fun r =>
          (Polynomial.X : Polynomial ℤ) ^ r) := by
      rw [hdiff, hpoly]
    have hX_ne : (Polynomial.X ^ n - 1 : Polynomial ℤ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff n) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        show n ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
      omega
    have hG_eq := mul_left_cancel₀ hX_ne hmul
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff k) hG_eq
    rw [cf.gapRowPoly_coeff, coeff_finset_sum_X_pow_run] at hc
    rw [FPS.char_coeff]
    split_ifs at hc ⊢ with hmem1 hmem2 hmem2
    · rfl
    · omega
    · omega
    · rfl
  · intro β hβ i _ hi γ hγ j hj k q hq uq huq hmod_qu v hv u hu hmod_vu
    have hpoly := hVU_poly β hβ i γ hγ j hj
    rw [ite_eq_right hi] at hpoly
    have htele := telescoping_liftedComplement_diff hn (hUV_comp β hβ i γ hγ j hj)
      (hU_res γ hγ j hj).2.1 (cf.gapRowPoly β γ i j) (by rw [← hpoly])
    have hc := htele k v u q uq hv hu hq huq hmod_vu hmod_qu
    rw [cf.gapRowPoly_coeff] at hc
    rw [FPS.char_coeff]
    exact hc

set_option maxHeartbeats 1000000 in
private lemma balanced_chart_sound {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    {C : Set (List A)} (cf : CubicFactorization A a C)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1)
    {X : Set (List A)} (hXC : X ⊆ C)
    (hX_nonA : ∀ w ∈ X, nonACount a w ≤ 3)
    (hX_run : ∀ w ∈ X, maxARun a w ≤ heightBound a X)
    {H₁ : ℕ} (hH_le : heightBound a X ≤ H₁) (hn_le : cf.order ≤ H₁)
    (ch ch' : BalancedChart A a cf.order H₁)
    (hch_P0 : ch.P₀ = cf.P₀) (hch_Q0 : ch.Q₀ = cf.Q₀)
    (hch'_P0 : ch'.P₀ = cf.P₀) (hch'_Q0 : ch'.Q₀ = cf.Q₀)
    (hQ_ext : ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ k : ℕ,
      k ∈ diffAbove cf.order cf.Q₀ (ch.U γ j) ↔
        List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.Q)
    (hP_ext : ∀ β ≠ a, ∀ i ≤ H₁, ∀ k : ℕ,
      k ∈ diffAbove cf.order cf.P₀ (ch.V β i) ↔
        List.replicate i a ++ [β] ++ List.replicate k a ∈ cf.P)
    (hC1_in : ∀ β ≠ a, ∀ i ≤ H₁, ∀ j ∈ cf.Q₀,
      (FPS.char C).coeff (List.replicate i a ++ [β] ++ List.replicate j a) =
        (if i ∈ ch.U β j then (1 : ℤ) else 0) + (if j ∈ ch.V β i then 1 else 0) - 1)
    (hC1_out : ∀ β ≠ a, ∀ i ≤ H₁, ∀ j : ℕ, j ∉ cf.Q₀ →
      (FPS.char C).coeff (List.replicate i a ++ [β] ++ List.replicate j a) =
        if j ∈ ch.V β i then (1 : ℤ) else 0)
    (hC2_in : ∀ β ≠ a, ∀ i ≤ H₁, i ∈ cf.P₀ → ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ k : ℕ,
      (FPS.char C).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
        if k ∈ diffAbove cf.order (ch.V β i) (ch.U γ j) then (1 : ℤ) else 0)
    (hC2_out : ∀ β ≠ a, ∀ i ≤ H₁, i ∉ cf.P₀ → ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ k : ℕ,
      ∀ q ∈ cf.Q₀, ∀ uq ∈ ch.U γ j, (q + uq) % cf.order = k % cf.order →
      ∀ v ∈ ch.V β i, ∀ u ∈ ch.U γ j, (v + u) % cf.order = k % cf.order →
      (FPS.char C).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
        (if q + uq ≤ k then (1 : ℤ) else 0) - (if v + u ≤ k then 1 else 0))
    (hU_agree : ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ x ≤ H₁, x ∈ ch'.U γ j ↔ x ∈ ch.U γ j)
    (hV_agree : ∀ β ≠ a, ∀ i ≤ H₁, ∀ x ≤ H₁, x ∈ ch'.V β i ↔ x ∈ ch.V β i)
    (hQ_anch : ∀ γ ≠ a, ∀ k j : ℕ,
      List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.Q → j ∈ cf.Q₀)
    {M_bound : ℕ}
    (hU_bound : ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ u ∈ ch'.U γ j, u + cf.order ≤ M_bound)
    (hV_bound : ∀ β ≠ a, ∀ i ≤ H₁, ∀ v ∈ ch'.V β i, v + cf.order ≤ M_bound)
    (hUV_diff_bound : ∀ β ≠ a, ∀ i ≤ H₁, ∀ γ ≠ a, ∀ j ∈ cf.Q₀,
      ∀ v ∈ ch'.V β i, ∀ u ∈ ch'.U γ j, v + u ≤ M_bound)
    (hPQ_bound : H₁ ≤ M_bound) :
    ∃ C' : Set (List A), C'.Finite ∧ BoundedCodeFactors.IsMaximalCode C' ∧ X ⊆ C' ∧
      (∀ w ∈ C', nonACount a w ≤ 3) ∧ List.replicate cf.order a ∈ C' ∧
      ∀ w ∈ C', maxARun a w ≤ M_bound := by
  classical
  let n := cf.order
  have hn : 1 ≤ n := cf.horder_pos
  let Bfin : Finset A := Finset.univ.erase a
  let P_new : Finset (List A) :=
    (cf.P₀.image fun p => List.replicate p a) ∪
    (Bfin ×ˢ Finset.range (H₁ + 1)).biUnion fun p =>
      (diffAbove n cf.P₀ (ch'.V p.1 p.2)).image fun k =>
        List.replicate p.2 a ++ [p.1] ++ List.replicate k a
  let Q_new : Finset (List A) :=
    (cf.Q₀.image fun q => List.replicate q a) ∪
    (Bfin ×ˢ cf.Q₀).biUnion fun p =>
      (diffAbove n cf.Q₀ (ch'.U p.1 p.2)).image fun k =>
        List.replicate k a ++ [p.1] ++ List.replicate p.2 a
  have hP0_mem : [] ∈ P_new := by
    rw [Finset.mem_union]; left; rw [Finset.mem_image]
    exact ⟨0, IsIntervalFact.zero_mem_left hn cf.interval_fact, rfl⟩
  have hQ0_mem : [] ∈ Q_new := by
    rw [Finset.mem_union]; left; rw [Finset.mem_image]
    exact ⟨0, IsIntervalFact.zero_mem_right hn cf.interval_fact, rfl⟩
  have hP_nonA : ∀ w ∈ P_new, nonACount a w ≤ 1 := by
    intro w hw
    rw [Finset.mem_union] at hw
    rcases hw with hw0 | hw1
    · rw [Finset.mem_image] at hw0; rcases hw0 with ⟨p, _, rfl⟩; simp
    · rw [Finset.mem_biUnion] at hw1
      rcases hw1 with ⟨⟨β, i⟩, hbi, hwk⟩
      rw [Finset.mem_product, Finset.mem_erase] at hbi
      rw [Finset.mem_image] at hwk
      rcases hwk with ⟨k, _, rfl⟩
      simp [hbi.1.1]
  have hQ_nonA : ∀ w ∈ Q_new, nonACount a w ≤ 1 := by
    intro w hw
    rw [Finset.mem_union] at hw
    rcases hw with hw0 | hw1
    · rw [Finset.mem_image] at hw0; rcases hw0 with ⟨q, _, rfl⟩; simp
    · rw [Finset.mem_biUnion] at hw1
      rcases hw1 with ⟨⟨γ, j⟩, hgj, hwk⟩
      rw [Finset.mem_product, Finset.mem_erase] at hgj
      rw [Finset.mem_image] at hwk
      rcases hwk with ⟨k, _, rfl⟩
      simp [hgj.1.1]
  have hP_deg : nonADeg a (FPS.char (P_new : Set (List A))) ≤ 1 := by
    rw [nonADeg_le_iff a (FPS.isPoly_char_of_finite (Finset.finite_toSet P_new)) 1]
    intro w hw
    rw [FPS.char_coeff, ite_eq_right (fun hm => absurd (hP_nonA w (Finset.mem_coe.mp hm)) (by omega))]
  have hQ_deg : nonADeg a (FPS.char (Q_new : Set (List A))) ≤ 1 := by
    rw [nonADeg_le_iff a (FPS.isPoly_char_of_finite (Finset.finite_toSet Q_new)) 1]
    intro w hw
    rw [FPS.char_coeff, ite_eq_right (fun hm => absurd (hQ_nonA w (Finset.mem_coe.mp hm)) (by omega))]
  have hP0_iff : ∀ k, List.replicate k a ∈ P_new ↔ k ∈ cf.P₀ := by
    intro k
    rw [Finset.mem_union]
    constructor
    · rintro (h0 | h1)
      · rw [Finset.mem_image] at h0; rcases h0 with ⟨p, hp, hpk⟩
        have hlen := congrArg List.length hpk; simp at hlen; subst hlen; exact hp
      · exfalso
        rw [Finset.mem_biUnion] at h1
        rcases h1 with ⟨⟨β, i⟩, hbi, hwk⟩
        rw [Finset.mem_product, Finset.mem_erase] at hbi
        rw [Finset.mem_image] at hwk
        rcases hwk with ⟨m, _, hm⟩
        have hc : nonACount a (List.replicate k a) = 1 := by
          rw [← hm]; simp [hbi.1.1]
        simp at hc
    · intro hk; left; exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hQ0_iff : ∀ k, List.replicate k a ∈ Q_new ↔ k ∈ cf.Q₀ := by
    intro k
    rw [Finset.mem_union]
    constructor
    · rintro (h0 | h1)
      · rw [Finset.mem_image] at h0; rcases h0 with ⟨q, hq, hqk⟩
        have hlen := congrArg List.length hqk; simp at hlen; subst hlen; exact hq
      · exfalso
        rw [Finset.mem_biUnion] at h1
        rcases h1 with ⟨⟨γ, j⟩, hgj, hwk⟩
        rw [Finset.mem_product, Finset.mem_erase] at hgj
        rw [Finset.mem_image] at hwk
        rcases hwk with ⟨m, _, hm⟩
        have hc : nonACount a (List.replicate k a) = 1 := by
          rw [← hm]; simp [hgj.1.1]
        simp at hc
    · intro hk; left; exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hP1_iff : ∀ {β : A}, β ≠ a → ∀ i k : ℕ,
      (List.replicate i a ++ [β] ++ List.replicate k a ∈ P_new) ↔
        (i ≤ H₁ ∧ k ∈ diffAbove n cf.P₀ (ch'.V β i)) := by
    intro β hβ i k
    rw [Finset.mem_union]
    constructor
    · rintro (h0 | h1)
      · exfalso; rw [Finset.mem_image] at h0; rcases h0 with ⟨p, _, hp⟩
        have hc := congrArg (nonACount a) hp; simp [hβ] at hc
      · rw [Finset.mem_biUnion] at h1
        rcases h1 with ⟨⟨β', i'⟩, hbi, hwk⟩
        rw [Finset.mem_product, Finset.mem_erase, Finset.mem_range] at hbi
        rw [Finset.mem_image] at hwk
        rcases hwk with ⟨k', hk', hwk⟩
        have hinj := eq_of_replicate_cons_replicate_eq hbi.1.1 hβ hwk
        obtain ⟨rfl, rfl, rfl⟩ := hinj
        exact ⟨Nat.lt_succ_iff.mp hbi.2, hk'⟩
    · rintro ⟨hi, hk⟩
      right
      rw [Finset.mem_biUnion]
      refine ⟨(β, i), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ _⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hQ1_iff : ∀ {γ : A}, γ ≠ a → ∀ k j : ℕ,
      (List.replicate k a ++ [γ] ++ List.replicate j a ∈ Q_new) ↔
        (j ∈ cf.Q₀ ∧ k ∈ diffAbove n cf.Q₀ (ch'.U γ j)) := by
    intro γ hγ k j
    rw [Finset.mem_union]
    constructor
    · rintro (h0 | h1)
      · exfalso; rw [Finset.mem_image] at h0; rcases h0 with ⟨q, _, hq⟩
        have hc := congrArg (nonACount a) hq; simp [hγ] at hc
      · rw [Finset.mem_biUnion] at h1
        rcases h1 with ⟨⟨γ', j'⟩, hgj, hwk⟩
        rw [Finset.mem_product, Finset.mem_erase] at hgj
        rw [Finset.mem_image] at hwk
        rcases hwk with ⟨k', hk', hwk⟩
        have hinj := eq_of_replicate_cons_replicate_eq hgj.1.1 hγ hwk
        obtain ⟨rfl, rfl, rfl⟩ := hinj
        exact ⟨hgj.2, hk'⟩
    · rintro ⟨hj, hk⟩
      right
      rw [Finset.mem_biUnion]
      refine ⟨(γ, j), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hγ, Finset.mem_univ _⟩, hj⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  let P_fps : FPS A ℤ := FPS.char (P_new : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (Q_new : Set (List A))
  let F_new : FPS A ℤ := 1 + P_fps * (FPS.alpha A - 1) * Q_fps
  obtain ⟨hF0, hF1, hF2, hF3, hFgt⟩ :=
    fps_balanced_layers_of_deg_le_one a
      (FPS.isPoly_char_of_finite (Finset.finite_toSet P_new))
      (FPS.isPoly_char_of_finite (Finset.finite_toSet Q_new)) hP_deg hQ_deg
  let P₀_poly : Polynomial ℤ := cf.P₀.sum fun i => Polynomial.X ^ i
  let Q₀_poly : Polynomial ℤ := cf.Q₀.sum fun q => Polynomial.X ^ q
  let N_poly : Polynomial ℤ := (Finset.range n).sum fun t => Polynomial.X ^ t
  have hPQ_fact : IsIntervalFact n cf.P₀ cf.Q₀ := by rw [← hch_P0, ← hch_Q0]; exact ch.hPQ
  have hP0Q0 : P₀_poly * Q₀_poly = N_poly := hPQ_fact
  have hP0_ne : P₀_poly ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff 0) h0
    dsimp [P₀_poly] at hc
    rw [coeff_finset_sum_X_pow_run, ite_eq_left (IsIntervalFact.zero_mem_left hn hPQ_fact)] at hc
    simp at hc
  have hQ0_ne : Q₀_poly ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff 0) h0
    dsimp [Q₀_poly] at hc
    rw [coeff_finset_sum_X_pow_run, ite_eq_left (IsIntervalFact.zero_mem_right hn hPQ_fact)] at hc
    simp at hc
  have hN_ne : N_poly ≠ 0 := by rw [← hP0Q0]; exact mul_ne_zero hP0_ne hQ0_ne
  have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hP0_layer : nonALayer a P_fps 0 = evalPowFPS a P₀_poly := by
    ext w; rw [nonALayer_coeff]
    by_cases hw : nonACount a w = 0
    · rw [ite_eq_left hw]
      obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hw
      dsimp [P_fps, P₀_poly]
      rw [evalPowFPS_finsetSum, sum_single_coeff_eq_ite_run _ _ (fun x _ y _ h => by
        have := congrArg List.length h; simp at this; exact this)]
      have hex : (∃ x ∈ cf.P₀, List.replicate x a = List.replicate k a) ↔ k ∈ cf.P₀ :=
        ⟨fun ⟨x, hx, hxk⟩ => by have hlen := congrArg List.length hxk; simp at hlen; subst hlen; exact hx,
         fun hk => ⟨k, hk, rfl⟩⟩
      by_cases hk : k ∈ cf.P₀
      · rw [FPS.char_coeff, ite_eq_left (Finset.mem_coe.mpr ((hP0_iff k).mpr hk)),
          ite_eq_left (hex.mpr hk)]
      · rw [FPS.char_coeff, ite_eq_right (fun h => hk ((hP0_iff k).mp (Finset.mem_coe.mp h))),
          ite_eq_right (fun h => hk (hex.mp h))]
    · rw [ite_eq_right hw]; dsimp [P₀_poly]; rw [evalPowFPS_finsetSum, sum_coeff]; symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [FPS.single_coeff_of_ne]; intro h; rw [h, nonACount_replicate_self] at hw; exact hw rfl
  have hQ0_layer : nonALayer a Q_fps 0 = evalPowFPS a Q₀_poly := by
    ext w; rw [nonALayer_coeff]
    by_cases hw : nonACount a w = 0
    · rw [ite_eq_left hw]
      obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hw
      dsimp [Q_fps, Q₀_poly]
      rw [evalPowFPS_finsetSum, sum_single_coeff_eq_ite_run _ _ (fun x _ y _ h => by
        have := congrArg List.length h; simp at this; exact this)]
      have hex : (∃ x ∈ cf.Q₀, List.replicate x a = List.replicate k a) ↔ k ∈ cf.Q₀ :=
        ⟨fun ⟨x, hx, hxk⟩ => by have hlen := congrArg List.length hxk; simp at hlen; subst hlen; exact hx,
         fun hk => ⟨k, hk, rfl⟩⟩
      by_cases hk : k ∈ cf.Q₀
      · rw [FPS.char_coeff, ite_eq_left (Finset.mem_coe.mpr ((hQ0_iff k).mpr hk)),
          ite_eq_left (hex.mpr hk)]
      · rw [FPS.char_coeff, ite_eq_right (fun h => hk ((hQ0_iff k).mp (Finset.mem_coe.mp h))),
          ite_eq_right (fun h => hk (hex.mp h))]
    · rw [ite_eq_right hw]; dsimp [Q₀_poly]; rw [evalPowFPS_finsetSum, sum_coeff]; symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [FPS.single_coeff_of_ne]; intro h; rw [h, nonACount_replicate_self] at hw; exact hw rfl
  let L'_poly : A → ℕ → Polynomial ℤ := fun β i =>
    if i ≤ H₁ then (diffAbove n cf.P₀ (ch'.V β i)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k else 0
  let M'_poly : A → ℕ → Polynomial ℤ := fun γ j =>
    if j ∈ cf.Q₀ then (diffAbove n cf.Q₀ (ch'.U γ j)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k else 0
  let U'_poly : A → ℕ → Polynomial ℤ := fun γ j =>
    (ch'.U γ j).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k
  let V'_poly : A → ℕ → Polynomial ℤ := fun β i =>
    (ch'.V β i).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k
  have hU'_rel : ∀ γ ≠ a, ∀ j ∈ cf.Q₀,
      P₀_poly * (1 + (Polynomial.X - 1) * M'_poly γ j) = U'_poly γ j := by
    intro γ hγ j hj
    dsimp [M'_poly, U'_poly]
    rw [ite_eq_left hj]
    have hUc : IsLiftedComplement n cf.Q₀ (ch'.U γ j) := by
      rw [← hch'_Q0]; exact ch'.hU γ hγ j (by rwa [hch'_Q0])
    have hdiff := diffAbove_poly_eq hn hUc
    have hX : Q₀_poly * (P₀_poly * (1 + (Polynomial.X - 1) *
        (diffAbove n cf.Q₀ (ch'.U γ j)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k)) =
        Q₀_poly * ((ch'.U γ j).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by
      calc Q₀_poly * (P₀_poly * (1 + (Polynomial.X - 1) *
              (diffAbove n cf.Q₀ (ch'.U γ j)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k))
          = (P₀_poly * Q₀_poly) + (P₀_poly * Q₀_poly * (Polynomial.X - 1)) *
              ((diffAbove n cf.Q₀ (ch'.U γ j)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by ring
        _ = N_poly + (Polynomial.X ^ n - 1) *
              ((diffAbove n cf.Q₀ (ch'.U γ j)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by
            rw [hP0Q0, geom_sum_mul]
        _ = Q₀_poly * ((ch'.U γ j).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by
            dsimp [Q₀_poly, N_poly]; rw [hdiff]; ring
    exact mul_left_cancel₀ hQ0_ne hX
  have hV'_rel : ∀ β ≠ a, ∀ i ≤ H₁,
      Q₀_poly * (1 + (Polynomial.X - 1) * L'_poly β i) = V'_poly β i := by
    intro β hβ i hi
    dsimp [L'_poly, V'_poly]
    rw [ite_eq_left hi]
    have hVc : IsLiftedComplement n cf.P₀ (ch'.V β i) := by
      rw [← hch'_P0]; exact ch'.hV β hβ i hi
    have hdiff := diffAbove_poly_eq hn hVc
    have hX : P₀_poly * (Q₀_poly * (1 + (Polynomial.X - 1) *
        (diffAbove n cf.P₀ (ch'.V β i)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k)) =
        P₀_poly * ((ch'.V β i).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by
      calc P₀_poly * (Q₀_poly * (1 + (Polynomial.X - 1) *
              (diffAbove n cf.P₀ (ch'.V β i)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k))
          = (P₀_poly * Q₀_poly) + (P₀_poly * Q₀_poly * (Polynomial.X - 1)) *
              ((diffAbove n cf.P₀ (ch'.V β i)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by ring
        _ = N_poly + (Polynomial.X ^ n - 1) *
              ((diffAbove n cf.P₀ (ch'.V β i)).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by
            rw [hP0Q0, geom_sum_mul]
        _ = P₀_poly * ((ch'.V β i).sum fun k => (Polynomial.X : Polynomial ℤ) ^ k) := by
            dsimp [P₀_poly, N_poly]; rw [hdiff]; ring
    exact mul_left_cancel₀ hP0_ne hX
  have hG'_in_eq : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ i ≤ H₁, ∀ j ∈ cf.Q₀,
      M'_poly γ j + L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j =
        (diffAbove n (ch'.V β i) (ch'.U γ j)).sum fun r => (Polynomial.X : Polynomial ℤ) ^ r := by
    intro β γ hβ hγ i hi j hj
    have hUV' : IsLiftedComplement n (ch'.V β i) (ch'.U γ j) := by
      rw [← hch'_Q0] at hj; exact ch'.hUV β hβ i hi γ hγ j hj
    have hdiff := diffAbove_poly_eq hn hUV'
    have h1 : N_poly * (1 + (Polynomial.X - 1) *
        (M'_poly γ j + L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j)) =
        N_poly * (1 + (Polynomial.X - 1) *
          ((diffAbove n (ch'.V β i) (ch'.U γ j)).sum fun r => (Polynomial.X : Polynomial ℤ) ^ r)) := by
      calc N_poly * (1 + (Polynomial.X - 1) *
              (M'_poly γ j + L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j))
          = (Q₀_poly * (1 + (Polynomial.X - 1) * L'_poly β i)) *
              (P₀_poly * (1 + (Polynomial.X - 1) * M'_poly γ j)) := by
            rw [← hP0Q0]; ring
        _ = V'_poly β i * U'_poly γ j := by rw [hV'_rel β hβ i hi, hU'_rel γ hγ j hj]
        _ = N_poly + (Polynomial.X ^ n - 1) *
              ((diffAbove n (ch'.V β i) (ch'.U γ j)).sum fun r => (Polynomial.X : Polynomial ℤ) ^ r) := by
            dsimp [V'_poly, U'_poly, N_poly]; rw [hdiff]; ring
        _ = N_poly * (1 + (Polynomial.X - 1) *
              ((diffAbove n (ch'.V β i) (ch'.U γ j)).sum fun r => (Polynomial.X : Polynomial ℤ) ^ r)) := by
            rw [← geom_sum_mul]; ring
    have h2 := mul_left_cancel₀ hN_ne h1
    have h3 : (Polynomial.X - 1) *
        (M'_poly γ j + L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j) =
        (Polynomial.X - 1) *
          ((diffAbove n (ch'.V β i) (ch'.U γ j)).sum fun r => (Polynomial.X : Polynomial ℤ) ^ r) := by
      have := congrArg (fun f : Polynomial ℤ => f - 1) h2; simpa using this
    exact mul_left_cancel₀ hX1_ne h3
  have hG'_out_mul : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ i ≤ H₁, ∀ j ∈ cf.Q₀,
      (Polynomial.X ^ n - 1) * (L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j) =
        V'_poly β i * U'_poly γ j - Q₀_poly * U'_poly γ j := by
    intro β γ hβ hγ i hi j hj
    calc (Polynomial.X ^ n - 1) * (L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j)
        = (N_poly * (Polynomial.X - 1)) * L'_poly β i *
            (1 + (Polynomial.X - 1) * M'_poly γ j) := by rw [geom_sum_mul]; ring
      _ = ((P₀_poly * Q₀_poly) * (Polynomial.X - 1) * L'_poly β i) *
            (1 + (Polynomial.X - 1) * M'_poly γ j) := by rw [hP0Q0]
      _ = (Q₀_poly * (1 + (Polynomial.X - 1) * L'_poly β i) - Q₀_poly) *
            (P₀_poly * (1 + (Polynomial.X - 1) * M'_poly γ j)) := by ring
      _ = V'_poly β i * U'_poly γ j - Q₀_poly * U'_poly γ j := by
            rw [hV'_rel β hβ i hi, hU'_rel γ hγ j hj, sub_mul]
  have hF1_coeff : ∀ {β : A}, β ≠ a → ∀ i j : ℕ,
      F_new.coeff (List.replicate i a ++ [β] ++ List.replicate j a) =
        if j ∈ cf.Q₀ then
          (U'_poly β j).coeff i + (if i ≤ H₁ then (V'_poly β i).coeff j - 1 else 0)
        else
          if i ≤ H₁ then (V'_poly β i).coeff j else 0 := by
    intro β hβ i j
    let w := List.replicate i a ++ [β] ++ List.replicate j a
    have hbw : nonACount a w = 1 := by simp [w, hβ]
    have hlay := congrArg (fun G : FPS A ℤ => G.coeff w) hF1
    rw [nonALayer_coeff, ite_eq_left hbw] at hlay
    change F_new.coeff w =
      ((nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w +
       (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 0).coeff w) +
      (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1).coeff w at hlay
    have h0 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) *
        nonALayer a Q_fps 0).coeff w = if i ∈ cf.P₀ ∧ j ∈ cf.Q₀ then 1 else 0 := by
      rw [nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hβ 0 0
        (nonACount_replicate_self a i) (nonACount_replicate_self a j)]
      dsimp [P_fps, Q_fps]
      rw [FPS.char_coeff, FPS.char_coeff, Finset.mem_coe, Finset.mem_coe, hP0_iff, hQ0_iff]
      by_cases hiP : i ∈ cf.P₀ <;> by_cases hjQ : j ∈ cf.Q₀ <;> simp [hiP, hjQ]
    have hQ1 : (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) *
        nonALayer a Q_fps 1).coeff w =
        if j ∈ cf.Q₀ then ((Polynomial.X - 1) * P₀_poly * M'_poly β j).coeff i else 0 := by
      rw [show w = List.replicate i a ++ ([β] ++ List.replicate j a) by simp [w, List.append_assoc],
        hP0_layer, ← evalPowFPS_X_sub_one a, ← map_mul]
      by_cases hj : j ∈ cf.Q₀
      · rw [ite_eq_left hj]
        let S_M := diffAbove n cf.Q₀ (ch'.U β j)
        have hsupp_Q : ∀ z, Q_fps.coeff (List.replicate z a ++ ([β] ++ List.replicate j a)) =
            if z ∈ S_M then 1 else 0 := fun z => by
          rw [← List.append_assoc]; dsimp [Q_fps]; rw [FPS.char_coeff, Finset.mem_coe, hQ1_iff hβ]
          simp [S_M, hj]
        have hmul := evalPowFPS_mul_nonALayer_coeff a Q_fps 1 S_M ([β] ++ List.replicate j a)
          (by simp [hβ]) hsupp_Q (Or.inr ⟨β, List.replicate j a, hβ, rfl⟩)
          (P₀_poly * (Polynomial.X - 1)) i
        rw [hmul]
        dsimp [S_M, M'_poly]; rw [ite_eq_left hj]; congr 1; ring
      · rw [ite_eq_right hj]
        have hsupp_Q : ∀ z, Q_fps.coeff (List.replicate z a ++ ([β] ++ List.replicate j a)) =
            if z ∈ (∅ : Finset ℕ) then 1 else 0 := fun z => by
          rw [← List.append_assoc]; dsimp [Q_fps]; rw [FPS.char_coeff, Finset.mem_coe, hQ1_iff hβ]
          simp [hj]
        have hmul := evalPowFPS_mul_nonALayer_coeff a Q_fps 1 (∅ : Finset ℕ) ([β] ++ List.replicate j a)
          (by simp [hβ]) hsupp_Q (Or.inr ⟨β, List.replicate j a, hβ, rfl⟩)
          (P₀_poly * (Polynomial.X - 1)) i
        rw [hmul]
        simp
    have hP1 : (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) *
        nonALayer a Q_fps 0).coeff w =
        (L'_poly β i * (Polynomial.X - 1) * Q₀_poly).coeff j := by
      rw [show w = (List.replicate i a ++ [β]) ++ List.replicate j a by rfl,
        hQ0_layer, mul_assoc, ← evalPowFPS_X_sub_one a, ← map_mul]
      by_cases hi : i ≤ H₁
      · let S_L := diffAbove n cf.P₀ (ch'.V β i)
        have hsupp_P : ∀ z, P_fps.coeff ((List.replicate i a ++ [β]) ++ List.replicate z a) =
            if z ∈ S_L then 1 else 0 := fun z => by
          dsimp [P_fps]; rw [FPS.char_coeff, Finset.mem_coe, hP1_iff hβ]
          simp [S_L, hi]
        have hmul := nonALayer_mul_evalPowFPS_coeff a P_fps 1 S_L (List.replicate i a ++ [β])
          (by simp [hβ]) hsupp_P (Or.inr ⟨List.replicate i a, β, hβ, rfl⟩)
          ((Polynomial.X - 1) * Q₀_poly) j
        rw [hmul]
        dsimp [S_L, L'_poly]; rw [ite_eq_left hi]; congr 1; ring
      · have hsupp_P : ∀ z, P_fps.coeff ((List.replicate i a ++ [β]) ++ List.replicate z a) =
            if z ∈ (∅ : Finset ℕ) then 1 else 0 := fun z => by
          dsimp [P_fps]; rw [FPS.char_coeff, Finset.mem_coe, hP1_iff hβ]
          simp [hi]
        have hmul := nonALayer_mul_evalPowFPS_coeff a P_fps 1 (∅ : Finset ℕ) (List.replicate i a ++ [β])
          (by simp [hβ]) hsupp_P (Or.inr ⟨List.replicate i a, β, hβ, rfl⟩)
          ((Polynomial.X - 1) * Q₀_poly) j
        rw [hmul]
        dsimp [L'_poly]; rw [ite_eq_right hi]; simp
    rw [hlay, h0, hQ1, hP1]
    by_cases hj : j ∈ cf.Q₀
    · rw [ite_eq_left hj, ite_eq_left hj]
      have hU_eq := congrArg (fun f : Polynomial ℤ => f.coeff i) (hU'_rel β hβ j hj)
      have hP0i : (if i ∈ cf.P₀ ∧ j ∈ cf.Q₀ then (1 : ℤ) else 0) = P₀_poly.coeff i := by
        dsimp [P₀_poly]; rw [coeff_finset_sum_X_pow_run]
        by_cases hip : i ∈ cf.P₀
        · rw [ite_eq_left ⟨hip, hj⟩, ite_eq_left hip]
        · rw [ite_eq_right (fun h => hip h.1), ite_eq_right hip]
      have hU_split : (P₀_poly * (1 + (Polynomial.X - 1) * M'_poly β j)).coeff i =
          P₀_poly.coeff i + ((Polynomial.X - 1) * P₀_poly * M'_poly β j).coeff i := by
        rw [mul_add, mul_one, Polynomial.coeff_add]; congr 1; ring_nf
      rw [hU_split] at hU_eq
      have hU_val : P₀_poly.coeff i + ((Polynomial.X - 1) * P₀_poly * M'_poly β j).coeff i =
          (U'_poly β j).coeff i := hU_eq
      rw [hP0i]
      have hlhs : P₀_poly.coeff i + (L'_poly β i * (Polynomial.X - 1) * Q₀_poly).coeff j +
          ((Polynomial.X - 1) * P₀_poly * M'_poly β j).coeff i =
          (U'_poly β j).coeff i + (L'_poly β i * (Polynomial.X - 1) * Q₀_poly).coeff j := by
        linarith [hU_val]
      rw [hlhs]
      by_cases hi : i ≤ H₁
      · rw [ite_eq_left hi]
        have hV_eq := congrArg (fun f : Polynomial ℤ => f.coeff j) (hV'_rel β hβ i hi)
        have hQ0j : Q₀_poly.coeff j = 1 := by
          dsimp [Q₀_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_left hj]
        have hV_split : (Q₀_poly * (1 + (Polynomial.X - 1) * L'_poly β i)).coeff j =
            Q₀_poly.coeff j + (L'_poly β i * (Polynomial.X - 1) * Q₀_poly).coeff j := by
          rw [mul_add, mul_one, Polynomial.coeff_add]; congr 1; ring_nf
        rw [hV_split, hQ0j] at hV_eq
        have hV_val : (L'_poly β i * (Polynomial.X - 1) * Q₀_poly).coeff j = (V'_poly β i).coeff j - 1 := by
          linarith [hV_eq]
        rw [hV_val]
      · rw [ite_eq_right hi]
        dsimp [L'_poly]; rw [ite_eq_right hi, zero_mul, zero_mul, Polynomial.coeff_zero, add_zero]
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right (fun h => hj h.2), zero_add, add_zero]
      by_cases hi : i ≤ H₁
      · rw [ite_eq_left hi]
        have hV_eq := congrArg (fun f : Polynomial ℤ => f.coeff j) (hV'_rel β hβ i hi)
        have hQ0j : Q₀_poly.coeff j = 0 := by
          dsimp [Q₀_poly]; rw [coeff_finset_sum_X_pow_run, ite_eq_right hj]
        have hV_split : (Q₀_poly * (1 + (Polynomial.X - 1) * L'_poly β i)).coeff j =
            Q₀_poly.coeff j + (L'_poly β i * (Polynomial.X - 1) * Q₀_poly).coeff j := by
          rw [mul_add, mul_one, Polynomial.coeff_add]; congr 1; ring_nf
        rw [hV_split, hQ0j, zero_add] at hV_eq
        exact hV_eq
      · rw [ite_eq_right hi]; dsimp [L'_poly]; rw [ite_eq_right hi, zero_mul, zero_mul, Polynomial.coeff_zero]
  have hF2_coeff : ∀ {β γ : A}, β ≠ a → γ ≠ a → ∀ i k j : ℕ,
      F_new.coeff (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
        ((if i ∈ cf.P₀ then M'_poly γ j else 0) +
         (if j ∈ cf.Q₀ then L'_poly β i else 0) +
         (Polynomial.X - 1) * L'_poly β i * M'_poly γ j).coeff k := by
    intro β γ hβ hγ i k j
    let w := List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a
    have hbw : nonACount a w = 2 := by simp [w, hβ, hγ]
    have hlay := congrArg (fun G : FPS A ℤ => G.coeff w) hF2
    rw [nonALayer_coeff, ite_eq_left hbw] at hlay
    change F_new.coeff w =
      ((nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0).coeff w +
       (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1).coeff w) +
      (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps 1).coeff w at hlay
    have h10 : (nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) *
        nonALayer a Q_fps 0).coeff w = if j ∈ cf.Q₀ then (L'_poly β i).coeff k else 0 := by
      have hm := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hγ 1 0
        (by simp [hβ]) (nonACount_replicate_self a j)
        (u := List.replicate i a ++ [β] ++ List.replicate k a) (v := List.replicate j a)
      rw [show w = (List.replicate i a ++ [β] ++ List.replicate k a) ++ [γ] ++ List.replicate j a by rfl,
        hm]
      have h1 : P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate k a) =
          if i ≤ H₁ ∧ k ∈ diffAbove n cf.P₀ (ch'.V β i) then 1 else 0 := by
        dsimp [P_fps]; rw [FPS.char_coeff]
        by_cases hm' : i ≤ H₁ ∧ k ∈ diffAbove n cf.P₀ (ch'.V β i)
        · rw [ite_eq_left (Finset.mem_coe.mpr ((hP1_iff hβ i k).mpr hm')), ite_eq_left hm']
        · rw [ite_eq_right (fun h => hm' ((hP1_iff hβ i k).mp (Finset.mem_coe.mp h))), ite_eq_right hm']
      have h2 : Q_fps.coeff (List.replicate j a) =
          if j ∈ cf.Q₀ then 1 else 0 := by
        dsimp [Q_fps]; rw [FPS.char_coeff]
        by_cases hj : j ∈ cf.Q₀
        · rw [ite_eq_left (Finset.mem_coe.mpr ((hQ0_iff j).mpr hj)), ite_eq_left hj]
        · rw [ite_eq_right (fun h => hj ((hQ0_iff j).mp (Finset.mem_coe.mp h))), ite_eq_right hj]
      rw [h1, h2]
      by_cases hj : j ∈ cf.Q₀
      · rw [ite_eq_left hj, ite_eq_left hj, mul_one]; dsimp [L'_poly]
        by_cases hi : i ≤ H₁
        · rw [ite_eq_left hi, coeff_finset_sum_X_pow_run]
          by_cases hk : k ∈ diffAbove n cf.P₀ (ch'.V β i)
          · rw [ite_eq_left ⟨hi, hk⟩, ite_eq_left hk]
          · rw [ite_eq_right (fun h => hk h.2), ite_eq_right hk]
        · rw [ite_eq_right hi, Polynomial.coeff_zero, ite_eq_right (fun h => hi h.1)]
      · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
    have h01 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) *
        nonALayer a Q_fps 1).coeff w = if i ∈ cf.P₀ then (M'_poly γ j).coeff k else 0 := by
      have hm := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hβ 0 1
        (nonACount_replicate_self a i) (by simp [hγ])
        (u := List.replicate i a) (v := List.replicate k a ++ [γ] ++ List.replicate j a)
      rw [show w = List.replicate i a ++ [β] ++ (List.replicate k a ++ [γ] ++ List.replicate j a) by
        simp [w, List.append_assoc], hm]
      have h1 : P_fps.coeff (List.replicate i a) =
          if i ∈ cf.P₀ then 1 else 0 := by
        dsimp [P_fps]; rw [FPS.char_coeff]
        by_cases hi : i ∈ cf.P₀
        · rw [ite_eq_left (Finset.mem_coe.mpr ((hP0_iff i).mpr hi)), ite_eq_left hi]
        · rw [ite_eq_right (fun h => hi ((hP0_iff i).mp (Finset.mem_coe.mp h))), ite_eq_right hi]
      have h2 : Q_fps.coeff (List.replicate k a ++ [γ] ++ List.replicate j a) =
          if j ∈ cf.Q₀ ∧ k ∈ diffAbove n cf.Q₀ (ch'.U γ j) then 1 else 0 := by
        dsimp [Q_fps]; rw [FPS.char_coeff]
        by_cases hm' : j ∈ cf.Q₀ ∧ k ∈ diffAbove n cf.Q₀ (ch'.U γ j)
        · rw [ite_eq_left (Finset.mem_coe.mpr ((hQ1_iff hγ k j).mpr hm')), ite_eq_left hm']
        · rw [ite_eq_right (fun h => hm' ((hQ1_iff hγ k j).mp (Finset.mem_coe.mp h))), ite_eq_right hm']
      rw [h1, h2]
      by_cases hi : i ∈ cf.P₀
      · rw [ite_eq_left hi, ite_eq_left hi, one_mul]; dsimp [M'_poly]
        by_cases hj : j ∈ cf.Q₀
        · rw [ite_eq_left hj, coeff_finset_sum_X_pow_run]
          by_cases hk : k ∈ diffAbove n cf.Q₀ (ch'.U γ j)
          · rw [ite_eq_left ⟨hj, hk⟩, ite_eq_left hk]
          · rw [ite_eq_right (fun h => hk h.2), ite_eq_right hk]
        · rw [ite_eq_right hj, Polynomial.coeff_zero, ite_eq_right (fun h => hj h.1)]
      · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
    have h11 : (nonALayer a P_fps 1 * (FPS.single [a] 1 - 1) *
        nonALayer a Q_fps 1).coeff w =
        ((Polynomial.X - 1) * L'_poly β i * M'_poly γ j).coeff k := by
      refine nonALayer1_mul_a_sub_1_mul_nonALayer1_coeff a P_fps Q_fps hβ hγ i k j
        (L'_poly β i) (M'_poly γ j) ?_ ?_
      · intro m _
        dsimp [P_fps, L'_poly]; rw [FPS.char_coeff, Finset.mem_coe, hP1_iff hβ]
        by_cases hi : i ≤ H₁
        · rw [ite_eq_left hi, coeff_finset_sum_X_pow_run]
          by_cases hm : m ∈ diffAbove n cf.P₀ (ch'.V β i) <;> simp [hi, hm]
        · rw [ite_eq_right hi, Polynomial.coeff_zero, ite_eq_right (fun h => hi h.1)]
      · intro m _
        dsimp [Q_fps, M'_poly]; rw [FPS.char_coeff, Finset.mem_coe, hQ1_iff hγ]
        by_cases hj : j ∈ cf.Q₀
        · rw [ite_eq_left hj, coeff_finset_sum_X_pow_run]
          by_cases hm : m ∈ diffAbove n cf.Q₀ (ch'.U γ j) <;> simp [hj, hm]
        · rw [ite_eq_right hj, Polynomial.coeff_zero, ite_eq_right (fun h => hj h.1)]
    rw [hlay, h10, h01, h11]
    have h1' : (if i ∈ cf.P₀ then M'_poly γ j else 0).coeff k =
        if i ∈ cf.P₀ then (M'_poly γ j).coeff k else 0 := by split_ifs <;> simp
    have h2' : (if j ∈ cf.Q₀ then L'_poly β i else 0).coeff k =
        if j ∈ cf.Q₀ then (L'_poly β i).coeff k else 0 := by split_ifs <;> simp
    rw [Polynomial.coeff_add, Polynomial.coeff_add, h1', h2']
    ring
  have hF01 : ∀ w : List A, F_new.coeff w = 0 ∨ F_new.coeff w = 1 := by
    intro w
    rcases Nat.lt_trichotomy (nonACount a w) 3 with hlt | h3 | hgt
    · have hlt3 : nonACount a w = 0 ∨ nonACount a w = 1 ∨ nonACount a w = 2 := by omega
      rcases hlt3 with hd0 | hd1 | hd2
      · obtain ⟨m, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hd0
        have hlay := congrArg (fun G : FPS A ℤ => G.coeff (List.replicate m a)) hF0
        rw [nonALayer_coeff, ite_eq_left hd0] at hlay
        rw [hlay, add_coeff, one_coeff, hP0_layer, hQ0_layer, ← evalPowFPS_X_sub_one,
          ← map_mul, ← map_mul, show P₀_poly * (Polynomial.X - 1) * Q₀_poly = Polynomial.X ^ n - 1 by
          calc P₀_poly * (Polynomial.X - 1) * Q₀_poly = (P₀_poly * Q₀_poly) * (Polynomial.X - 1) := by ring
          _ = N_poly * (Polynomial.X - 1) := by rw [hP0Q0]
          _ = Polynomial.X ^ n - 1 := geom_sum_mul _ _,
          map_sub, map_one, evalPowFPS_X_pow, sub_coeff, one_coeff,
          FPS.single_coeff]
        by_cases hm0 : List.replicate m a = [] <;> by_cases hmn : List.replicate m a = List.replicate n a
        · exfalso; have h1 := congrArg List.length hm0; have h2 := congrArg List.length hmn
          simp at h1 h2; omega
        · rw [ite_eq_left hm0, ite_eq_right hmn]; left; ring
        · rw [ite_eq_right hm0, ite_eq_left hmn]; right; ring
        · rw [ite_eq_right hm0, ite_eq_right hmn]; left; ring
      · obtain ⟨i, β, j, hβ, rfl⟩ := nonACount_eq_one_iff.mp hd1
        rw [hF1_coeff hβ i j]
        by_cases hj : j ∈ cf.Q₀
        · rw [ite_eq_left hj]
          by_cases hi : i ≤ H₁
          · rw [ite_eq_left hi]
            have hU_eq : (U'_poly β j).coeff i = if i ∈ ch'.U β j then 1 else 0 := by
              dsimp [U'_poly]; rw [coeff_finset_sum_X_pow_run]
            have hV_eq : (V'_poly β i).coeff j = if j ∈ ch'.V β i then 1 else 0 := by
              dsimp [V'_poly]; rw [coeff_finset_sum_X_pow_run]
            have hj_le : j ≤ H₁ := le_trans (Nat.le_of_lt (IsIntervalFact.lt_of_mem_right hn hPQ_fact hj)) hn_le
            rw [hU_eq, hV_eq]
            simp only [hU_agree β hβ j hj i hi, hV_agree β hβ i hi j hj_le]
            have hC1 := hC1_in β hβ i hi j hj
            rw [FPS.char_coeff] at hC1
            by_cases hmemC : List.replicate i a ++ [β] ++ List.replicate j a ∈ C <;>
              by_cases hiU : i ∈ ch.U β j <;> by_cases hjV : j ∈ ch.V β i <;>
              simp [hiU, hjV] at hC1 ⊢ <;> omega
          · rw [ite_eq_right hi, add_zero]
            dsimp [U'_poly]; rw [coeff_finset_sum_X_pow_run]; split_ifs <;> simp
        · rw [ite_eq_right hj]
          by_cases hi : i ≤ H₁
          · rw [ite_eq_left hi]; dsimp [V'_poly]; rw [coeff_finset_sum_X_pow_run]; split_ifs <;> simp
          · rw [ite_eq_right hi]; simp
      · obtain ⟨i, β, k, γ, j, hβ, hγ, rfl⟩ := nonACount_eq_two_iff.mp hd2
        rw [hF2_coeff hβ hγ i k j]
        by_cases hj : j ∈ cf.Q₀
        · by_cases hi : i ≤ H₁
          · by_cases hip : i ∈ cf.P₀
            · rw [ite_eq_left hip, ite_eq_left hj]
              rw [hG'_in_eq hβ hγ i hi j hj, coeff_finset_sum_X_pow_run]; split_ifs <;> simp
            · rw [ite_eq_right hip, ite_eq_left hj, zero_add]
              have hj' : j ∈ ch'.Q₀ := by rw [hch'_Q0]; exact hj
              have hUV' : IsLiftedComplement n (ch'.V β i) (ch'.U γ j) :=
                ch'.hUV β hβ i hi γ hγ j hj'
              have hU' : IsLiftedComplement n cf.Q₀ (ch'.U γ j) := by
                have hu := ch'.hU γ hγ j hj'
                rw [hch'_Q0] at hu
                exact hu
              have htele := telescoping_liftedComplement_diff hn hUV' hU'
                (L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j)
                (hG'_out_mul hβ hγ i hi j hj)
              obtain ⟨⟨uq, q⟩, ⟨huq, hq, hmod_qu⟩, _⟩ :=
                hU'.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
              obtain ⟨⟨u, v⟩, ⟨hu, hv, hmod_vu⟩, _⟩ :=
                hUV'.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
              dsimp only at huq hq hmod_qu hu hv hmod_vu
              have hc := htele k v u q uq hv hu hq huq
                (by rw [add_comm v u, hmod_vu]) (by rw [add_comm q uq, hmod_qu])
              have hip' : i ∉ ch'.P₀ := by rwa [hch'_P0]
              have hj' : j ∈ ch'.Q₀ := by rwa [hch'_Q0]
              have hq' : q ∈ ch'.Q₀ := by rwa [hch'_Q0]
              have hle_qu := ch'.hnonneg β hβ i hi hip' γ hγ j hj'
                (k % n) (Nat.mod_lt k (by omega)) q hq' uq huq
                (by rw [add_comm q uq, hmod_qu]) v hv u hu (by rw [add_comm v u, hmod_vu])
              rw [hc]
              by_cases h1 : q + uq ≤ k <;> by_cases h2 : v + u ≤ k
              · simp [h1, h2]
              · simp [h1, h2]
              · exfalso; omega
              · simp [h1, h2]
          · have hip : i ∉ cf.P₀ := fun hm =>
              hi (le_trans (Nat.le_of_lt (IsIntervalFact.lt_of_mem_left hn hPQ_fact hm)) hn_le)
            rw [ite_eq_right hip, ite_eq_left hj]
            dsimp [L'_poly]; rw [ite_eq_right hi]; simp
        · dsimp [M'_poly]; rw [ite_eq_right hj, ite_eq_right hj]
          by_cases hi' : i ∈ cf.P₀ <;> simp [hi']
    · obtain ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl⟩ := nonACount_eq_three_iff.mp h3
      have hlay := congrArg (fun G : FPS A ℤ => G.coeff
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a)) hF3
      rw [nonALayer_coeff, ite_eq_left (by simp [hβ, hγ, hδ])] at hlay
      have hm := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hγ 1 1
        (by simp [hβ]) (by simp [hδ])
        (u := List.replicate i a ++ [β] ++ List.replicate k a)
        (v := List.replicate m a ++ [δ] ++ List.replicate j a)
      change ((1 : FPS A ℤ) + FPS.char (P_new : Set (List A)) * (FPS.alpha A - 1) *
        FPS.char (Q_new : Set (List A))).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate j a) = 0 ∨
        ((1 : FPS A ℤ) + FPS.char (P_new : Set (List A)) * (FPS.alpha A - 1) *
        FPS.char (Q_new : Set (List A))).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate j a) = 1
      rw [hlay]
      rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a =
          (List.replicate i a ++ [β] ++ List.replicate k a) ++ [γ] ++
            (List.replicate m a ++ [δ] ++ List.replicate j a) by simp [List.append_assoc], hm]
      dsimp [P_fps, Q_fps]; rw [FPS.char_coeff, FPS.char_coeff]
      by_cases hPmem : List.replicate i a ++ [β] ++ List.replicate k a ∈ (P_new : Set (List A))
      · rw [ite_eq_left hPmem]
        by_cases hQmem : List.replicate m a ++ [δ] ++ List.replicate j a ∈ (Q_new : Set (List A))
        · rw [ite_eq_left hQmem]; right; ring
        · rw [ite_eq_right hQmem]; left; ring
      · rw [ite_eq_right hPmem]; left; ring
    · have hlay := congrArg (fun G : FPS A ℤ => G.coeff w) (hFgt (nonACount a w) hgt)
      rw [nonALayer_coeff, ite_eq_left rfl] at hlay
      left; exact hlay
  obtain ⟨hC'fin, hC'max, _⟩ := char_maximalCode_of_factorization P_new Q_new hP0_mem hQ0_mem hF01
  let C' : Set (List A) := {w | F_new.coeff w = 1}
  have hC'_mem : ∀ w, w ∈ C' ↔ F_new.coeff w = 1 := fun _ => Iff.rfl
  refine ⟨C', hC'fin, hC'max, ?_, ?_, ?_, ?_⟩
  · -- X ⊆ C'
    intro w hwX
    have hwC := hXC hwX
    have hw_nonA := hX_nonA w hwX
    have hw_run := hX_run w hwX
    rw [hC'_mem]
    rcases Nat.lt_trichotomy (nonACount a w) 3 with hlt | h3 | hgt
    · have hlt3 : nonACount a w = 0 ∨ nonACount a w = 1 ∨ nonACount a w = 2 := by omega
      rcases hlt3 with hd0 | hd1 | hd2
      · obtain ⟨m, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hd0
        have hm_eq : m = n := (cf.pure_mem_iff m).mp hwC
        subst hm_eq
        have hlay := congrArg (fun G : FPS A ℤ => G.coeff (List.replicate n a)) hF0
        rw [nonALayer_coeff, ite_eq_left hd0] at hlay
        rw [hlay, add_coeff, one_coeff, hP0_layer, hQ0_layer, ← evalPowFPS_X_sub_one,
          ← map_mul, ← map_mul, show P₀_poly * (Polynomial.X - 1) * Q₀_poly = Polynomial.X ^ n - 1 by
          calc P₀_poly * (Polynomial.X - 1) * Q₀_poly = (P₀_poly * Q₀_poly) * (Polynomial.X - 1) := by ring
          _ = N_poly * (Polynomial.X - 1) := by rw [hP0Q0]
          _ = Polynomial.X ^ n - 1 := geom_sum_mul _ _,
          map_sub, map_one, evalPowFPS_X_pow, sub_coeff, one_coeff,
          FPS.single_coeff]
        have hne_nil : List.replicate n a ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        rw [ite_eq_right hne_nil, ite_eq_left rfl]; ring
      · obtain ⟨i, β, j, hβ, rfl⟩ := nonACount_eq_one_iff.mp hd1
        have hrun1 : max i j ≤ heightBound a X := by
          rw [List.append_assoc, List.singleton_append, maxARun_append_nonA hβ,
            maxARun_replicate_self, maxARun_replicate_self] at hw_run
          exact hw_run
        have hi_run : i ≤ H₁ := le_trans (le_max_left i j |>.trans hrun1) hH_le
        have hj_run : j ≤ H₁ := le_trans (le_max_right i j |>.trans hrun1) hH_le
        rw [hF1_coeff hβ i j, ite_eq_left hi_run]
        by_cases hj : j ∈ cf.Q₀
        · rw [ite_eq_left hj]
          have hU_eq : (U'_poly β j).coeff i = if i ∈ ch'.U β j then 1 else 0 := by
            dsimp [U'_poly]; rw [coeff_finset_sum_X_pow_run]
          have hV_eq : (V'_poly β i).coeff j = if j ∈ ch'.V β i then 1 else 0 := by
            dsimp [V'_poly]; rw [coeff_finset_sum_X_pow_run]
          have hc1 := hC1_in β hβ i hi_run j hj
          rw [FPS.char_coeff, ite_eq_left hwC] at hc1
          rw [hU_eq, hV_eq]
          simp only [hU_agree β hβ j hj i hi_run, hV_agree β hβ i hi_run j hj_run]
          by_cases hiU : i ∈ ch.U β j <;> by_cases hjV : j ∈ ch.V β i
          · simp [hiU, hjV]
          · simp [hiU, hjV] at hc1 ⊢
          · simp [hiU, hjV] at hc1 ⊢
          · simp [hiU, hjV] at hc1
        · rw [ite_eq_right hj]
          have hV_eq : (V'_poly β i).coeff j = if j ∈ ch'.V β i then 1 else 0 := by
            dsimp [V'_poly]; rw [coeff_finset_sum_X_pow_run]
          have hc1 := hC1_out β hβ i hi_run j hj
          rw [FPS.char_coeff, ite_eq_left hwC] at hc1
          rw [hV_eq]
          simp only [hV_agree β hβ i hi_run j hj_run]
          by_cases hjV : j ∈ ch.V β i
          · simp [hjV] at hc1 ⊢; exact hi_run
          · simp [hjV] at hc1 ⊢
      · obtain ⟨i, β, k, γ, j, hβ, hγ, rfl⟩ := nonACount_eq_two_iff.mp hd2
        have hrun2 : max (max i k) j ≤ heightBound a X := by
          rw [List.append_assoc (List.replicate i a ++ [β] ++ List.replicate k a) [γ] (List.replicate j a),
            List.singleton_append, maxARun_append_nonA hγ,
            List.append_assoc (List.replicate i a) [β] (List.replicate k a),
            List.singleton_append, maxARun_append_nonA hβ,
            maxARun_replicate_self, maxARun_replicate_self, maxARun_replicate_self] at hw_run
          exact hw_run
        have hi_run : i ≤ H₁ := le_trans ((le_max_left i k).trans (le_max_left _ j) |>.trans hrun2) hH_le
        have hk_run : k ≤ H₁ := le_trans ((le_max_right i k).trans (le_max_left _ j) |>.trans hrun2) hH_le
        have hj_run : j ≤ H₁ := le_trans ((le_max_right _ j).trans hrun2) hH_le
        have hj : j ∈ cf.Q₀ := by
          by_contra hj_not
          have hgap0 := cf.eq_gap_balanced hd he hβ hγ i j
          rw [ite_eq_right hj_not] at hgap0
          have hM0 : cf.rightColPoly γ j = 0 := by
            ext m; rw [cf.rightColPoly_coeff, Polynomial.coeff_zero]
            rw [ite_eq_right (fun hm => hj_not (hQ_anch γ hγ m j hm))]
          rw [hM0, mul_zero, add_zero] at hgap0
          have hgap_zero : cf.gapRowPoly β γ i j = 0 := by
            by_cases hip : i ∈ cf.P₀
            · rw [ite_eq_left hip, add_zero] at hgap0; exact hgap0
            · rw [ite_eq_right hip, add_zero] at hgap0; exact hgap0
          have hc := congrArg (fun f : Polynomial ℤ => f.coeff k) hgap_zero
          rw [cf.gapRowPoly_coeff, ite_eq_left hwC, Polynomial.coeff_zero] at hc; omega
        rw [hF2_coeff hβ hγ i k j]
        by_cases hip : i ∈ cf.P₀
        · rw [ite_eq_left hip, ite_eq_left hj]
          have hUV' : IsLiftedComplement n (ch'.V β i) (ch'.U γ j) := by
            rw [← hch'_Q0] at hj; exact ch'.hUV β hβ i hi_run γ hγ j hj
          have hUV : IsLiftedComplement n (ch.V β i) (ch.U γ j) := by
            rw [← hch_Q0] at hj; exact ch.hUV β hβ i hi_run γ hγ j hj
          rw [hG'_in_eq hβ hγ i hi_run j hj, coeff_finset_sum_X_pow_run]
          have hagr := diffAbove_coeff_agree₂ hn hUV hUV'
            (fun x hx => (hV_agree β hβ i hi_run x hx).symm)
            (fun x hx => (hU_agree γ hγ j hj x hx).symm) hk_run
          have hc2 := hC2_in β hβ i hi_run hip γ hγ j hj k
          rw [FPS.char_coeff, ite_eq_left hwC] at hc2
          by_cases hk_in : k ∈ diffAbove n (ch'.V β i) (ch'.U γ j)
          · rw [ite_eq_left hk_in]
          · have hk_out' : k ∉ diffAbove cf.order (ch.V β i) (ch.U γ j) := fun hm => hk_in (hagr.mp hm)
            rw [ite_eq_right hk_in]
            rw [ite_eq_right hk_out'] at hc2
            exact hc2.symm
        · rw [ite_eq_right hip, ite_eq_left hj, zero_add]
          have hj' : j ∈ ch'.Q₀ := by rw [hch'_Q0]; exact hj
          have hj_ch : j ∈ ch.Q₀ := by rw [hch_Q0]; exact hj
          have hUV' : IsLiftedComplement n (ch'.V β i) (ch'.U γ j) :=
            ch'.hUV β hβ i hi_run γ hγ j hj'
          have hU' : IsLiftedComplement n cf.Q₀ (ch'.U γ j) := by
            have hu := ch'.hU γ hγ j hj'; rw [hch'_Q0] at hu; exact hu
          have hUV : IsLiftedComplement n (ch.V β i) (ch.U γ j) :=
            ch.hUV β hβ i hi_run γ hγ j hj_ch
          have hU : IsLiftedComplement n cf.Q₀ (ch.U γ j) := by
            have hu := ch.hU γ hγ j hj_ch; rw [hch_Q0] at hu; exact hu
          have htele := telescoping_liftedComplement_diff hn hUV' hU'
            (L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j)
            (hG'_out_mul hβ hγ i hi_run j hj)
          obtain ⟨⟨uq', q'⟩, ⟨huq', hq', hmod_qu'⟩, _⟩ :=
            hU'.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
          obtain ⟨⟨u', v'⟩, ⟨hu', hv', hmod_vu'⟩, _⟩ :=
            hUV'.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
          obtain ⟨⟨uq, q⟩, ⟨huq, hq, hmod_qu⟩, _⟩ :=
            hU.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
          obtain ⟨⟨u, v⟩, ⟨hu, hv, hmod_vu⟩, _⟩ :=
            hUV.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
          dsimp only at huq' hq' hmod_qu' hu' hv' hmod_vu' huq hq hmod_qu hu hv hmod_vu
          have hc' := htele k v' u' q' uq' hv' hu' hq' huq'
            (by rw [add_comm v' u', hmod_vu']) (by rw [add_comm q' uq', hmod_qu'])
          have hc := hC2_out β hβ i hi_run hip γ hγ j hj k q hq uq huq
            (by rw [add_comm q uq, hmod_qu]) v hv u hu (by rw [add_comm v u, hmod_vu])
          rw [FPS.char_coeff, ite_eq_left hwC] at hc
          have hle1 : q' + uq' ≤ k ↔ q + uq ≤ k := by
            constructor
            · intro hle
              have hq_uq : uq' ≤ H₁ := by omega
              obtain ⟨rfl, rfl⟩ := hU.2 uq' ((hU_agree γ hγ j hj uq' hq_uq).mp huq') q' hq'
                uq huq q hq (by rw [hmod_qu', ← hmod_qu])
              exact hle
            · intro hle
              have hq_uq : uq ≤ H₁ := by omega
              obtain ⟨rfl, rfl⟩ := hU'.2 uq ((hU_agree γ hγ j hj uq hq_uq).mpr huq) q hq
                uq' huq' q' hq' (by rw [hmod_qu, ← hmod_qu'])
              exact hle
          have hle2 : v' + u' ≤ k ↔ v + u ≤ k := by
            constructor
            · intro hle
              have hv_H : v' ≤ H₁ := by omega
              have hu_H : u' ≤ H₁ := by omega
              obtain ⟨rfl, rfl⟩ := hUV.2 u' ((hU_agree γ hγ j hj u' hu_H).mp hu')
                v' ((hV_agree β hβ i hi_run v' hv_H).mp hv')
                u hu v hv (by rw [hmod_vu', ← hmod_vu])
              exact hle
            · intro hle
              have hv_H : v ≤ H₁ := by omega
              have hu_H : u ≤ H₁ := by omega
              obtain ⟨rfl, rfl⟩ := hUV'.2 u ((hU_agree γ hγ j hj u hu_H).mpr hu)
                v ((hV_agree β hβ i hi_run v hv_H).mpr hv)
                u' hu' v' hv' (by rw [hmod_vu, ← hmod_vu'])
              exact hle
          rw [hc']
          simp only [hle1, hle2, ← hc]
    · obtain ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl⟩ := nonACount_eq_three_iff.mp h3
      have hC3 := cf.eq_C3_balanced_iff hd he hβ hγ hδ i k m j
      obtain ⟨hP_mem, hQ_mem⟩ := hC3.mp hwC
      have hrun3 : max (max i k) (max m j) ≤ heightBound a X := by
        rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
              List.replicate m a ++ [δ] ++ List.replicate j a =
              (List.replicate i a ++ [β] ++ List.replicate k a) ++ γ ::
                (List.replicate m a ++ [δ] ++ List.replicate j a) by simp [List.append_assoc],
          maxARun_append_nonA hγ,
          List.append_assoc (List.replicate i a) [β] (List.replicate k a), List.singleton_append,
          maxARun_append_nonA hβ,
          List.append_assoc (List.replicate m a) [δ] (List.replicate j a), List.singleton_append,
          maxARun_append_nonA hδ,
          maxARun_replicate_self, maxARun_replicate_self,
          maxARun_replicate_self, maxARun_replicate_self] at hw_run
        exact hw_run
      have hi_run : i ≤ H₁ := le_trans ((le_max_left i k).trans (le_max_left _ _) |>.trans hrun3) hH_le
      have hk_run : k ≤ H₁ := le_trans ((le_max_right i k).trans (le_max_left _ _) |>.trans hrun3) hH_le
      have hm_run : m ≤ H₁ := le_trans ((le_max_left m j).trans (le_max_right _ _) |>.trans hrun3) hH_le
      have hj : j ∈ cf.Q₀ := hQ_anch δ hδ m j hQ_mem
      have hP_new_mem : List.replicate i a ++ [β] ++ List.replicate k a ∈ P_new := by
        rw [hP1_iff hβ]
        refine ⟨hi_run, ?_⟩
        have hV' : IsLiftedComplement n cf.P₀ (ch'.V β i) := by
          rw [← hch'_P0]; exact ch'.hV β hβ i hi_run
        have hV : IsLiftedComplement n cf.P₀ (ch.V β i) := by
          rw [← hch_P0]; exact ch.hV β hβ i hi_run
        rw [← diffAbove_coeff_agree hn hV hV' (fun x hx => (hV_agree β hβ i hi_run x hx).symm) hk_run]
        exact (hP_ext β hβ i hi_run k).mpr hP_mem
      have hQ_new_mem : List.replicate m a ++ [δ] ++ List.replicate j a ∈ Q_new := by
        rw [hQ1_iff hδ]
        refine ⟨hj, ?_⟩
        have hU' : IsLiftedComplement n cf.Q₀ (ch'.U δ j) := by
          rw [← hch'_Q0]; exact ch'.hU δ hδ j (by rwa [hch'_Q0])
        have hU : IsLiftedComplement n cf.Q₀ (ch.U δ j) := by
          rw [← hch_Q0]; exact ch.hU δ hδ j (by rwa [hch_Q0])
        rw [← diffAbove_coeff_agree hn hU hU' (fun x hx => (hU_agree δ hδ j hj x hx).symm) hm_run]
        exact (hQ_ext δ hδ j hj m).mpr hQ_mem
      have hlay := congrArg (fun G : FPS A ℤ => G.coeff
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a)) hF3
      rw [nonALayer_coeff, ite_eq_left (by simp [hβ, hγ, hδ])] at hlay
      have hm := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hγ 1 1
        (by simp [hβ]) (by simp [hδ])
        (u := List.replicate i a ++ [β] ++ List.replicate k a)
        (v := List.replicate m a ++ [δ] ++ List.replicate j a)
      rw [hlay]
      rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a =
          (List.replicate i a ++ [β] ++ List.replicate k a) ++ [γ] ++
            (List.replicate m a ++ [δ] ++ List.replicate j a) by simp [List.append_assoc], hm]
      dsimp [P_fps, Q_fps]
      rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hP_new_mem),
        FPS.char_coeff_mem (Finset.mem_coe.mpr hQ_new_mem), mul_one]
    · omega
  · -- ∀ w ∈ C', nonACount a w ≤ 3
    intro w hwC'
    rw [hC'_mem] at hwC'
    by_contra hgt
    have hgt3 : 3 < nonACount a w := by omega
    have hlay := congrArg (fun G : FPS A ℤ => G.coeff w) (hFgt (nonACount a w) hgt3)
    rw [nonALayer_coeff, ite_eq_left rfl] at hlay
    change ((1 : FPS A ℤ) + FPS.char (P_new : Set (List A)) * (FPS.alpha A - 1) *
      FPS.char (Q_new : Set (List A))).coeff w = 1 at hwC'
    rw [hlay, zero_coeff] at hwC'
    omega
  · -- a^n ∈ C'
    rw [hC'_mem]
    have hlay := congrArg (fun G : FPS A ℤ => G.coeff (List.replicate n a)) hF0
    rw [nonALayer_coeff, ite_eq_left (nonACount_replicate_self a n)] at hlay
    rw [hlay, add_coeff, one_coeff, hP0_layer, hQ0_layer, ← evalPowFPS_X_sub_one,
      ← map_mul, ← map_mul, show P₀_poly * (Polynomial.X - 1) * Q₀_poly = Polynomial.X ^ n - 1 by
      calc P₀_poly * (Polynomial.X - 1) * Q₀_poly = (P₀_poly * Q₀_poly) * (Polynomial.X - 1) := by ring
      _ = N_poly * (Polynomial.X - 1) := by rw [hP0Q0]
      _ = Polynomial.X ^ n - 1 := geom_sum_mul _ _,
      map_sub, map_one, evalPowFPS_X_pow, sub_coeff, one_coeff,
      FPS.single_coeff]
    have hne_nil : List.replicate n a ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    rw [ite_eq_right hne_nil, ite_eq_left rfl]; ring
  · -- ∀ w ∈ C', maxARun a w ≤ M_bound
    intro w hwC'
    rw [hC'_mem] at hwC'
    have hw3 : nonACount a w ≤ 3 := by
      by_contra hgt
      have hlay := congrArg (fun G : FPS A ℤ => G.coeff w) (hFgt (nonACount a w) (by omega))
      rw [nonALayer_coeff, ite_eq_left rfl] at hlay
      change ((1 : FPS A ℤ) + FPS.char (P_new : Set (List A)) * (FPS.alpha A - 1) *
        FPS.char (Q_new : Set (List A))).coeff w = 1 at hwC'
      rw [hlay, zero_coeff] at hwC'
      omega
    rcases Nat.lt_trichotomy (nonACount a w) 3 with hlt | h3 | hgt
    · have hlt3 : nonACount a w = 0 ∨ nonACount a w = 1 ∨ nonACount a w = 2 := by omega
      rcases hlt3 with hd0 | hd1 | hd2
      · obtain ⟨m, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hd0
        have hlay := congrArg (fun G : FPS A ℤ => G.coeff (List.replicate m a)) hF0
        rw [nonALayer_coeff, ite_eq_left hd0] at hlay
        rw [hlay, add_coeff, one_coeff, hP0_layer, hQ0_layer, ← evalPowFPS_X_sub_one,
          ← map_mul, ← map_mul, show P₀_poly * (Polynomial.X - 1) * Q₀_poly = Polynomial.X ^ n - 1 by
          calc P₀_poly * (Polynomial.X - 1) * Q₀_poly = (P₀_poly * Q₀_poly) * (Polynomial.X - 1) := by ring
          _ = N_poly * (Polynomial.X - 1) := by rw [hP0Q0]
          _ = Polynomial.X ^ n - 1 := geom_sum_mul _ _,
          map_sub, map_one, evalPowFPS_X_pow, sub_coeff, one_coeff,
          FPS.single_coeff] at hwC'
        have hm_eq : m = n := by
          by_contra hne
          have hne_rep : List.replicate m a ≠ List.replicate n a := fun h => by
            have := congrArg List.length h; simp at this; exact hne this
          rw [ite_eq_right hne_rep] at hwC'
          split_ifs at hwC' <;> omega
        subst hm_eq
        rw [maxARun_replicate_self]
        exact le_trans hn_le hPQ_bound
      · obtain ⟨i, β, j, hβ, rfl⟩ := nonACount_eq_one_iff.mp hd1
        rw [hF1_coeff hβ i j] at hwC'
        have hi_le : i ≤ M_bound := by
          by_cases hi : i ≤ H₁
          · exact le_trans hi hPQ_bound
          · by_cases hj : j ∈ cf.Q₀
            · rw [ite_eq_left hj, ite_eq_right hi, add_zero] at hwC'
              dsimp [U'_poly] at hwC'; rw [coeff_finset_sum_X_pow_run] at hwC'
              split_ifs at hwC' with hmem
              · have := hU_bound β hβ j hj i hmem; omega
              · omega
            · rw [ite_eq_right hj, ite_eq_right hi] at hwC'; omega
        have hj_le : j ≤ M_bound := by
          by_cases hj : j ∈ cf.Q₀
          · exact le_trans (Nat.le_of_lt (IsIntervalFact.lt_of_mem_right hn hPQ_fact hj))
              (le_trans hn_le hPQ_bound)
          · rw [ite_eq_right hj] at hwC'
            by_cases hi : i ≤ H₁
            · rw [ite_eq_left hi] at hwC'
              dsimp [V'_poly] at hwC'; rw [coeff_finset_sum_X_pow_run] at hwC'
              split_ifs at hwC' with hmem
              · have := hV_bound β hβ i hi j hmem; omega
              · omega
            · rw [ite_eq_right hi] at hwC'; omega
        rw [List.append_assoc, List.singleton_append, maxARun_append_nonA hβ,
          maxARun_replicate_self, maxARun_replicate_self]
        exact max_le hi_le hj_le
      · obtain ⟨i, β, k, γ, j, hβ, hγ, rfl⟩ := nonACount_eq_two_iff.mp hd2
        rw [hF2_coeff hβ hγ i k j] at hwC'
        have hj : j ∈ cf.Q₀ := by
          by_contra hj_not
          dsimp [M'_poly] at hwC'; rw [ite_eq_right hj_not, ite_eq_right hj_not] at hwC'
          by_cases hi' : i ∈ cf.P₀ <;> simp [hi'] at hwC'
        have hi : i ≤ H₁ := by
          by_contra hi_not
          have hip : i ∉ cf.P₀ := fun hm =>
            hi_not (le_trans (Nat.le_of_lt (IsIntervalFact.lt_of_mem_left hn hPQ_fact hm)) hn_le)
          rw [ite_eq_right hip, ite_eq_left hj] at hwC'
          dsimp [L'_poly] at hwC'; rw [ite_eq_right hi_not] at hwC'; simp at hwC'
        have hj_le : j ≤ M_bound :=
          le_trans (Nat.le_of_lt (IsIntervalFact.lt_of_mem_right hn hPQ_fact hj))
            (le_trans hn_le hPQ_bound)
        have hi_le : i ≤ M_bound := le_trans hi hPQ_bound
        have hk_le : k ≤ M_bound := by
          have hUV' : IsLiftedComplement n (ch'.V β i) (ch'.U γ j) := by
            rw [← hch'_Q0] at hj; exact ch'.hUV β hβ i hi γ hγ j hj
          have hU' : IsLiftedComplement n cf.Q₀ (ch'.U γ j) := by
            rw [← hch'_Q0]; exact ch'.hU γ hγ j (by rwa [hch'_Q0])
          obtain ⟨⟨u', v'⟩, ⟨hu', hv', hmod_vu'⟩, _⟩ :=
            hUV'.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
          dsimp only at hu' hv' hmod_vu'
          have hvu_bound : v' + u' ≤ M_bound := hUV_diff_bound β hβ i hi γ hγ j hj v' hv' u' hu'
          by_cases hip : i ∈ cf.P₀
          · rw [ite_eq_left hip, ite_eq_left hj] at hwC'
            rw [hG'_in_eq hβ hγ i hi j hj, coeff_finset_sum_X_pow_run] at hwC'
            split_ifs at hwC' with hmem
            · obtain ⟨v₁, hv₁, u₁, hu₁, hmod₁, hlt₁⟩ := mem_diffAbove_iff.mp hmem
              obtain ⟨rfl, rfl⟩ := hUV'.2 u₁ hu₁ v₁ hv₁ u' hu' v' hv' (by rw [add_comm u₁ v₁, hmod₁, ← hmod_vu'])
              omega
            · omega
          · rw [ite_eq_right hip, ite_eq_left hj, zero_add] at hwC'
            have htele := telescoping_liftedComplement_diff hn hUV' hU'
              (L'_poly β i + (Polynomial.X - 1) * L'_poly β i * M'_poly γ j)
              (hG'_out_mul hβ hγ i hi j hj)
            obtain ⟨⟨uq', q'⟩, ⟨huq', hq', hmod_qu'⟩, _⟩ :=
              hU'.existsUnique_add_mod hn (k % n) (Nat.mod_lt k (by omega))
            dsimp only at huq' hq' hmod_qu'
            have hc := htele k v' u' q' uq' hv' hu' hq' huq'
              (by rw [add_comm v' u', hmod_vu']) (by rw [add_comm q' uq', hmod_qu'])
            rw [hc] at hwC'
            by_cases h2 : v' + u' ≤ k
            · rw [ite_eq_left h2] at hwC'
              split_ifs at hwC' <;> omega
            · omega
        have h1 : maxARun a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) =
            max (max i k) j := by
          rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a =
              (List.replicate i a ++ [β] ++ List.replicate k a) ++ γ :: List.replicate j a by
              simp [List.append_assoc]]
          rw [maxARun_append_nonA hγ,
            List.append_assoc, List.singleton_append, maxARun_append_nonA hβ,
            maxARun_replicate_self, maxARun_replicate_self, maxARun_replicate_self]
        rw [h1]
        exact max_le (max_le hi_le hk_le) hj_le
    · obtain ⟨i, β, k, γ, m, δ, j, hβ, hγ, hδ, rfl⟩ := nonACount_eq_three_iff.mp h3
      have hlay := congrArg (fun G : FPS A ℤ => G.coeff
        (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a)) hF3
      rw [nonALayer_coeff, ite_eq_left (by simp [hβ, hγ, hδ])] at hlay
      have hm := nonALayer_mul_alpha_sub_a_mul_nonALayer_coeff a P_fps Q_fps hγ 1 1
        (by simp [hβ]) (by simp [hδ])
        (u := List.replicate i a ++ [β] ++ List.replicate k a)
        (v := List.replicate m a ++ [δ] ++ List.replicate j a)
      change ((1 : FPS A ℤ) + FPS.char (P_new : Set (List A)) * (FPS.alpha A - 1) *
        FPS.char (Q_new : Set (List A))).coeff
          (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate j a) = 1 at hwC'
      rw [hlay] at hwC'
      rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a =
          (List.replicate i a ++ [β] ++ List.replicate k a) ++ [γ] ++
            (List.replicate m a ++ [δ] ++ List.replicate j a) by simp [List.append_assoc], hm] at hwC'
      dsimp [P_fps, Q_fps] at hwC'
      rw [FPS.char_coeff, FPS.char_coeff] at hwC'
      have hP_mem : List.replicate i a ++ [β] ++ List.replicate k a ∈ P_new := by
        by_contra hnot
        rw [ite_eq_right (Finset.mem_coe.not.mpr hnot), zero_mul] at hwC'; omega
      have hQ_mem : List.replicate m a ++ [δ] ++ List.replicate j a ∈ Q_new := by
        by_contra hnot
        rw [ite_eq_right (Finset.mem_coe.not.mpr hnot), mul_zero] at hwC'; omega
      obtain ⟨hi_run, hk_diff⟩ := (hP1_iff hβ i k).mp hP_mem
      obtain ⟨hj_mem, hm_diff⟩ := (hQ1_iff hδ m j).mp hQ_mem
      have hi_le : i ≤ M_bound := le_trans hi_run hPQ_bound
      have hk_le : k ≤ M_bound := by
        obtain ⟨p, hp, v, hv, _, hlt⟩ := mem_diffAbove_iff.mp hk_diff
        have hv_le := hV_bound β hβ i hi_run v hv
        have hp_lt := IsIntervalFact.lt_of_mem_left hn hPQ_fact hp
        omega
      have hm_le : m ≤ M_bound := by
        obtain ⟨q, hq, u, hu, _, hlt⟩ := mem_diffAbove_iff.mp hm_diff
        have hu_le := hU_bound δ hδ j hj_mem u hu
        have hq_lt := IsIntervalFact.lt_of_mem_right hn hPQ_fact hq
        omega
      have hj_le : j ≤ M_bound :=
        le_trans (Nat.le_of_lt (IsIntervalFact.lt_of_mem_right hn hPQ_fact hj_mem))
          (le_trans hn_le hPQ_bound)
      have h1 : maxARun a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
          List.replicate m a ++ [δ] ++ List.replicate j a) =
          max (max i k) (max m j) := by
        rw [show List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++
            List.replicate m a ++ [δ] ++ List.replicate j a =
            (List.replicate i a ++ [β] ++ List.replicate k a) ++ γ ::
              (List.replicate m a ++ [δ] ++ List.replicate j a) by
            simp [List.append_assoc]]
        rw [maxARun_append_nonA hγ,
          List.append_assoc, List.singleton_append, maxARun_append_nonA hβ,
          List.append_assoc, List.singleton_append, maxARun_append_nonA hδ,
          maxARun_replicate_self, maxARun_replicate_self,
          maxARun_replicate_self, maxARun_replicate_self]
      rw [h1]
      exact max_le (max_le hi_le hk_le) (max_le hm_le hj_le)
    · omega

end BalancedChartAndExtraction

section BalancedBellmanFordAndCompression

private lemma foldl_min_le {β : Type*} (f : β → ℤ) (l : List β) (init : ℤ) :
    l.foldl (fun acc x => min acc (f x)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact le_trans (ih _) (min_le_left _ _)

private lemma foldl_min_mem_le {β : Type*} (f : β → ℤ) (l : List β) (init : ℤ) {x : β}
    (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (f y)) init ≤ f x := by
  induction l generalizing init with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact le_trans (foldl_min_le f ys _) (min_le_right _ _)
    · exact ih _ hys

private lemma foldl_min_cases {β : Type*} (f : β → ℤ) (l : List β) (init : ℤ) :
    l.foldl (fun acc x => min acc (f x)) init = init ∨
      ∃ x ∈ l, l.foldl (fun acc y => min acc (f y)) init = f x := by
  induction l generalizing init with
  | nil => left; rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases ih (min init (f y)) with h | ⟨x, hx, heq⟩
    · rw [h]
      rcases le_total init (f y) with hle | hle
      · left; exact min_eq_left hle
      · right; exact ⟨y, List.mem_cons_self, min_eq_right hle⟩
    · right; exact ⟨x, List.mem_cons_of_mem y hx, heq⟩

private def bfStep (edges : List (ℕ × ℕ × ℤ)) (pot : ℕ → ℤ) (v : ℕ) : ℤ :=
  (edges.filter (fun e => decide (e.2.1 = v))).foldl (fun acc e => min acc (pot e.1 + e.2.2)) (pot v)

private lemma bfStep_le (edges : List (ℕ × ℕ × ℤ)) (pot : ℕ → ℤ) (v : ℕ) :
    bfStep edges pot v ≤ pot v :=
  foldl_min_le _ _ _

private lemma bfStep_edge (edges : List (ℕ × ℕ × ℤ)) (pot : ℕ → ℤ) {e : ℕ × ℕ × ℤ}
    (he : e ∈ edges) : bfStep edges pot e.2.1 ≤ pot e.1 + e.2.2 := by
  refine foldl_min_mem_le (fun e' : ℕ × ℕ × ℤ => pot e'.1 + e'.2.2) _ (pot e.2.1) ?_
  rw [List.mem_filter]
  exact ⟨he, decide_eq_true rfl⟩

private lemma bfStep_cases (edges : List (ℕ × ℕ × ℤ)) (pot : ℕ → ℤ) (v : ℕ) :
    bfStep edges pot v = pot v ∨
      ∃ e ∈ edges, e.2.1 = v ∧ bfStep edges pot v = pot e.1 + e.2.2 := by
  rcases foldl_min_cases (fun e' : ℕ × ℕ × ℤ => pot e'.1 + e'.2.2)
      (edges.filter (fun e => decide (e.2.1 = v))) (pot v) with h | ⟨e, he, heq⟩
  · left; exact h
  · rw [List.mem_filter] at he
    right; exact ⟨e, he.1, decide_eq_true_eq.mp he.2, heq⟩

private def bfPot (edges : List (ℕ × ℕ × ℤ)) (t : ℕ) : ℕ → ℤ :=
  Nat.iterate (bfStep edges) t (fun _ => 0)

private lemma bfPot_zero (edges : List (ℕ × ℕ × ℤ)) (v : ℕ) :
    bfPot edges 0 v = 0 := rfl

private lemma bfPot_succ (edges : List (ℕ × ℕ × ℤ)) (t v : ℕ) :
    bfPot edges (t + 1) v = bfStep edges (bfPot edges t) v := by
  change (Nat.iterate (bfStep edges) (t + 1) (fun _ => 0)) v =
    bfStep edges (Nat.iterate (bfStep edges) t (fun _ => 0)) v
  rw [Function.iterate_succ_apply']

private lemma bfPot_nonpos (edges : List (ℕ × ℕ × ℤ)) (t v : ℕ) :
    bfPot edges t v ≤ 0 := by
  induction t generalizing v with
  | zero => rw [bfPot_zero]
  | succ t ih =>
    rw [bfPot_succ]
    exact le_trans (bfStep_le _ _ _) (ih v)

private lemma bfPot_lower (edges : List (ℕ × ℕ × ℤ))
    (hw : ∀ e ∈ edges, -1 ≤ e.2.2) (t v : ℕ) :
    -(t : ℤ) ≤ bfPot edges t v := by
  induction t generalizing v with
  | zero => rw [bfPot_zero]; norm_num
  | succ t ih =>
    rw [bfPot_succ]
    rcases bfStep_cases edges (bfPot edges t) v with h | ⟨e, he, _, heq⟩
    · rw [h]; have := ih v; omega
    · rw [heq]; have := ih e.1; have hwe := hw e he; omega

private lemma bfPot_antitone (edges : List (ℕ × ℕ × ℤ)) {s t : ℕ} (hst : s ≤ t) (v : ℕ) :
    bfPot edges t v ≤ bfPot edges s v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, bfPot_succ]
    exact le_trans (bfStep_le _ _ _) ih

private lemma bfPot_pred (edges : List (ℕ × ℕ × ℤ)) {t v : ℕ} (ht : 1 ≤ t)
    (hlt : bfPot edges (t + 1) v < bfPot edges t v) :
    ∃ u w, (u, v, w) ∈ edges ∧
      bfPot edges (t + 1) v = bfPot edges t u + w ∧
      bfPot edges t u < bfPot edges (t - 1) u := by
  rw [bfPot_succ] at hlt ⊢
  rcases bfStep_cases edges (bfPot edges t) v with h | ⟨⟨u, v', w⟩, he, hv', heq⟩
  · exfalso; omega
  · dsimp only at hv' heq
    rw [hv'] at he
    refine ⟨u, w, he, heq, ?_⟩
    have hle : bfPot edges t u ≤ bfPot edges (t - 1) u := bfPot_antitone edges (by omega) u
    by_contra hnot
    have heq_u : bfPot edges t u = bfPot edges (t - 1) u := by omega
    have hstep : bfPot edges t v ≤ bfPot edges (t - 1) u + w := by
      have : t = (t - 1) + 1 := by omega
      rw [this, bfPot_succ]
      exact bfStep_edge edges (bfPot edges (t - 1)) he
    omega

private lemma sum_Ico_sub_telescope {i j : ℕ} (hij : i ≤ j) (f : ℕ → ℤ) :
    ∑ t ∈ Finset.Ico i j, (f t - f (t + 1)) = f i - f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    ring

private lemma bfPot_stabilize {n : ℕ} (hn : 1 ≤ n) (edges : List (ℕ × ℕ × ℤ))
    (hend : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n)
    (hfeas : ∃ y₀ : ℕ → ℤ, ∀ e ∈ edges, y₀ e.2.1 ≤ y₀ e.1 + e.2.2) :
    ∀ v < n, bfPot edges n v = bfPot edges (n - 1) v := by
  intro v₀ hv₀
  have hle0 : bfPot edges n v₀ ≤ bfPot edges (n - 1) v₀ := bfPot_antitone edges (by omega) v₀
  by_contra hne
  have hlt0 : bfPot edges n v₀ < bfPot edges (n - 1) v₀ := lt_of_le_of_ne hle0 hne
  have hchain : ∀ k : ℕ, k ≤ n - 1 →
      ∃ u : ℕ → ℕ, ∃ w : ℕ → ℤ,
        u 0 = v₀ ∧
        (∀ t ≤ k, u t < n) ∧
        (∀ t < k, (u (t + 1), u t, w t) ∈ edges ∧
          bfPot edges (n - t) (u t) = bfPot edges (n - (t + 1)) (u (t + 1)) + w t) ∧
        (∀ t ≤ k, bfPot edges (n - t) (u t) < bfPot edges (n - (t + 1)) (u t)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => v₀, fun _ => 0, rfl, fun _ _ => hv₀,
        fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
      intro t ht
      have htz : t = 0 := by omega
      subst htz; exact hlt0
    | succ k ih =>
      intro hk
      obtain ⟨u, w, hu0, hu_lt, hstep, hlt_k⟩ := ih (by omega)
      have hnk : 1 ≤ n - (k + 1) := by omega
      have heq1 : n - k = (n - (k + 1)) + 1 := by omega
      have hlt_kk := hlt_k k (le_refl k)
      rw [heq1] at hlt_kk
      obtain ⟨u', w', he, hval, hlt'⟩ := bfPot_pred edges hnk hlt_kk
      have hu'_lt : u' < n := (hend (u', u k, w') he).1
      refine ⟨fun t => if t ≤ k then u t else u', fun t => if t < k then w t else w',
        ?_, ?_, ?_, ?_⟩
      · simp [hu0]
      · intro t ht
        by_cases htk : t ≤ k
        · simp [htk, hu_lt t htk]
        · simp [htk, hu'_lt]
      · intro t ht
        by_cases htk : t < k
        · have htk1 : t ≤ k := by omega
          have ht1k : t + 1 ≤ k := by omega
          simp [htk, htk1, ht1k, hstep t htk]
        · have hteq : t = k := by omega
          subst t
          have hk_not : ¬ (k + 1 ≤ k) := by omega
          simp only [le_refl, ↓reduceIte, lt_self_iff_false, hk_not]
          refine ⟨he, ?_⟩
          rw [heq1]; exact hval
      · intro t ht
        by_cases htk : t ≤ k
        · simp only [htk, ↓reduceIte]
          exact hlt_k t htk
        · have hteq : t = k + 1 := by omega
          subst t
          have hk_not : ¬ (k + 1 ≤ k) := by omega
          simp only [hk_not, ↓reduceIte]
          have heq2 : n - (k + 1 + 1) = (n - (k + 1)) - 1 := by omega
          rw [heq2]
          exact hlt'
  obtain ⟨u, w, _, hu_lt, hstep, hlt_last⟩ := hchain (n - 1) le_rfl
  have h1 : n - (n - 1) = 1 := by omega
  have h0 : n - ((n - 1) + 1) = 0 := by omega
  have hlt_n1 : bfStep edges (bfPot edges 0) (u (n - 1)) < bfPot edges 0 (u (n - 1)) := by
    have htmp := hlt_last (n - 1) le_rfl
    rwa [h1, h0, bfPot_succ] at htmp
  have hlast_cases := bfStep_cases edges (bfPot edges 0) (u (n - 1))
  obtain ⟨e_last, he_last, hv_last, hval_last⟩ := hlast_cases.resolve_left (by omega)
  let u_last := e_last.1
  let w_last := e_last.2.2
  have he_last_mem : (u_last, u (n - 1), w_last) ∈ edges := by
    have : (e_last.1, e_last.2.1, e_last.2.2) = e_last := rfl
    rw [hv_last] at this
    rwa [this]
  have hu_last_lt : u_last < n := (hend e_last he_last).1
  let U : ℕ → ℕ := fun t => if t < n then u t else u_last
  let W : ℕ → ℤ := fun t => if t < n - 1 then w t else w_last
  have hU_lt : ∀ t ∈ Finset.range (n + 1), U t ∈ Finset.range n := by
    intro t ht
    rw [Finset.mem_range] at ht ⊢
    dsimp [U]
    split_ifs with htn
    · exact hu_lt t (by omega)
    · exact hu_last_lt
  have hcard : (Finset.range n).card < (Finset.range (n + 1)).card := by
    simp
  obtain ⟨a, ha, b, hb, hab, hu_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hU_lt
  rw [Finset.mem_range] at ha hb
  have hex_lt : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ U i = U j := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, by omega, hu_eq⟩
    · exact ⟨b, a, h, by omega, hu_eq.symm⟩
  obtain ⟨i, j, hij, hj_le, hUij⟩ := hex_lt
  have hU_edge : ∀ t < n, (U (t + 1), U t, W t) ∈ edges := by
    intro t ht
    dsimp [U, W]
    by_cases htn1 : t < n - 1
    · have ht1n : t + 1 < n := by omega
      simp [ht, htn1, ht1n, (hstep t htn1).1]
    · have hteq : t = n - 1 := by omega
      subst hteq
      have hnot1 : ¬ (n - 1 + 1 < n) := by omega
      have hnot2 : ¬ (n - 1 < n - 1) := by omega
      have hyes : n - 1 < n := by omega
      simpa [hyes, hnot1, hnot2] using he_last_mem
  have hU_eq : ∀ t < n, bfPot edges (n - t) (U t) - bfPot edges (n - (t + 1)) (U (t + 1)) = W t := by
    intro t ht
    dsimp [U, W]
    by_cases htn1 : t < n - 1
    · have ht1n : t + 1 < n := by omega
      simp only [ht, ↓reduceIte, htn1, ht1n]
      linarith [(hstep t htn1).2]
    · have hteq : t = n - 1 := by omega
      subst hteq
      have hnot1 : ¬ (n - 1 + 1 < n) := by omega
      have hnot2 : ¬ (n - 1 < n - 1) := by omega
      have hyes : n - 1 < n := by omega
      simp only [hyes, ↓reduceIte, hnot1, hnot2]
      rw [h1, h0, bfPot_succ]
      linarith [hval_last]
  have hsum_neg : ∑ t ∈ Finset.Ico i j, W t < 0 := by
    have hsum_eq : ∑ t ∈ Finset.Ico i j, W t =
        ∑ t ∈ Finset.Ico i j, (bfPot edges (n - t) (U t) - bfPot edges (n - (t + 1)) (U (t + 1))) :=
      Finset.sum_congr rfl fun t ht => by
        rw [Finset.mem_Ico] at ht
        exact (hU_eq t (by omega)).symm
    rw [hsum_eq, sum_Ico_sub_telescope (by omega) (fun t => bfPot edges (n - t) (U t)), hUij]
    have hlt_i : bfPot edges (n - i) (U i) < bfPot edges (n - (i + 1)) (U i) := by
      dsimp [U]
      by_cases hin1 : i < n - 1
      · have hi_lt_n : i < n := by omega
        have hi_le : i ≤ n - 1 := by omega
        simp only [hi_lt_n, ↓reduceIte]
        exact hlt_last i hi_le
      · have hieq : i = n - 1 := by omega
        subst hieq
        have hyn : n - 1 < n := by omega
        simp only [hyn, ↓reduceIte]
        exact hlt_last (n - 1) le_rfl
    have hle_ij : bfPot edges (n - (i + 1)) (U j) ≤ bfPot edges (n - j) (U j) := by
      rw [← hUij]; exact bfPot_antitone edges (by omega) (U i)
    rw [hUij] at hlt_i
    linarith
  obtain ⟨y₀, hy₀⟩ := hfeas
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.Ico i j, W t := by
    have hle_sum : ∑ t ∈ Finset.Ico i j, (y₀ (U t) - y₀ (U (t + 1))) ≤
        ∑ t ∈ Finset.Ico i j, W t := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      have := hy₀ _ (hU_edge t (by omega))
      dsimp only at this
      linarith
    rw [sum_Ico_sub_telescope (by omega) (fun t => y₀ (U t)), hUij, sub_self] at hle_sum
    exact hle_sum
  omega

end BalancedBellmanFordAndCompression

section BalancedCompressionAndMain

private lemma isLiftedComplement_image_right {n : ℕ} (hn : 1 ≤ n) {P Y : Finset ℕ}
    (hPY : IsLiftedComplement n P Y) (f : ℕ → ℕ)
    (hf_mod : ∀ y ∈ Y, f y % n = y % n) :
    IsLiftedComplement n P (Y.image f) := by
  have hP_pos : 0 < P.card := by
    by_contra h0
    have hP0 : P.card = 0 := by omega
    have hmul := hPY.1
    rw [hP0, zero_mul] at hmul
    omega
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hP_pos
  have hinj : Set.InjOn f (Y : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hfeq
    have hmod : y₁ % n = y₂ % n := by rw [← hf_mod y₁ hy₁, ← hf_mod y₂ hy₂, hfeq]
    have hadd : (y₁ + p₀) % n = (y₂ + p₀) % n := by rw [Nat.add_mod, hmod, ← Nat.add_mod]
    exact (hPY.2 y₁ hy₁ p₀ hp₀ y₂ hy₂ p₀ hp₀ hadd).1
  refine ⟨by rw [Finset.card_image_of_injOn hinj, hPY.1], ?_⟩
  intro y₁' hy₁' p₁ hp₁ y₂' hy₂' p₂ hp₂ hmod
  rcases Finset.mem_image.mp hy₁' with ⟨y₁, hy₁, rfl⟩
  rcases Finset.mem_image.mp hy₂' with ⟨y₂, hy₂, rfl⟩
  have hmod' : (y₁ + p₁) % n = (y₂ + p₂) % n := by
    rw [Nat.add_mod y₁ p₁, ← hf_mod y₁ hy₁, ← Nat.add_mod]
    rw [Nat.add_mod y₂ p₂, ← hf_mod y₂ hy₂, ← Nat.add_mod]
    exact hmod
  obtain ⟨rfl, rfl⟩ := hPY.2 y₁ hy₁ p₁ hp₁ y₂ hy₂ p₂ hp₂ hmod'
  exact ⟨rfl, rfl⟩

private lemma isLiftedComplement_image_both {n : ℕ} (hn : 1 ≤ n) {V U : Finset ℕ}
    (hVU : IsLiftedComplement n V U) (fV fU : ℕ → ℕ)
    (hfV_mod : ∀ v ∈ V, fV v % n = v % n)
    (hfU_mod : ∀ u ∈ U, fU u % n = u % n) :
    IsLiftedComplement n (V.image fV) (U.image fU) :=
  ((isLiftedComplement_image_right hn (isLiftedComplement_image_right hn hVU fU hfU_mod).comm
    fV hfV_mod).comm)

set_option maxHeartbeats 1200000 in
private lemma compress_balanced {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    {C₀ : Set (List A)} (cf : CubicFactorization A a C₀)
    (hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1)
    (he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1)
    (hQ_anch : ∀ γ ≠ a, ∀ k j : ℕ,
      List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.Q → j ∈ cf.Q₀)
    {X : Set (List A)} (hXC : X ⊆ C₀)
    (hX_nonA : ∀ w ∈ X, nonACount a w ≤ 3)
    (hX_run : ∀ w ∈ X, maxARun a w ≤ heightBound a X) :
    ∃ C : Set (List A), C.Finite ∧ BoundedCodeFactors.IsMaximalCode C ∧ X ⊆ C ∧
      (∀ w ∈ C, nonACount a w ≤ 3) ∧ List.replicate cf.order a ∈ C ∧
      ∀ w ∈ C, maxARun a w ≤ 2 * heightBound a X + 2 * cf.order ^ 2 + 8 * cf.order + 1 := by
  classical
  let n := cf.order
  have hn : 1 ≤ n := cf.horder_pos
  let H := heightBound a X
  let H₁ := max H n
  have hH_le : H ≤ H₁ := le_max_left _ _
  have hn_le : n ≤ H₁ := le_max_right _ _
  have hH1_le_sum : H₁ ≤ H + n := max_le (Nat.le_add_right H n) (Nat.le_add_left n H)
  obtain ⟨ch, hch_P0, hch_Q0, hQ_ext, hP_ext, hC1_in, hC1_out, hC2_in, hC2_out⟩ :=
    extract_balancedChart cf hd he hQ_anch H₁
  have h0_Q : 0 ∈ cf.Q₀ := (cf.hQ₀_iff 0).mpr cf.hQ0
  let Bfin : Finset A := Finset.univ.erase a
  let edgeFinset (γ : A) (j : ℕ) : Finset (ℕ × ℕ × ℤ) :=
    (((Bfin ×ˢ Finset.range (H₁ + 1)).filter fun p => p.2 ∉ cf.P₀) ×ˢ
      (cf.Q₀ ×ˢ (ch.U γ j ×ˢ ch.U γ j))).biUnion fun x =>
        ((ch.V x.1.1 x.1.2).filter fun v => (x.2.1 + x.2.2.1) % n = (v + x.2.2.2) % n).image
          fun v : ℕ =>
            (x.2.2.2 % n, x.2.2.1 % n,
              ((v : ℤ) + (x.2.2.2 % n : ℤ) - (x.2.1 : ℤ) - (x.2.2.1 % n : ℤ)) / (n : ℤ))
  let edges (γ : A) (j : ℕ) : List (ℕ × ℕ × ℤ) := (edgeFinset γ j).toList
  have hedges_mem_iff : ∀ γ j e, e ∈ edges γ j ↔
      ∃ β ∈ Bfin, ∃ i ∈ Finset.range (H₁ + 1), i ∉ cf.P₀ ∧
      ∃ q ∈ cf.Q₀, ∃ uq ∈ ch.U γ j, ∃ u ∈ ch.U γ j, ∃ v ∈ ch.V β i,
        (q + uq) % n = (v + u) % n ∧
        e = (u % n, uq % n, ((v : ℤ) + (u % n : ℤ) - (q : ℤ) - (uq % n : ℤ)) / (n : ℤ)) := by
    intro γ j e
    simp only [edges, edgeFinset, Finset.mem_toList, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_filter, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨β, i, q, uq, u, ⟨⟨⟨hβ, hi⟩, hi_not⟩, hq, huq, hu⟩, v, ⟨hv, hmod⟩, rfl⟩
      exact ⟨β, hβ, i, hi, hi_not, q, hq, uq, huq, u, hu, v, hv, hmod, rfl⟩
    · rintro ⟨β, hβ, i, hi, hi_not, q, hq, uq, huq, u, hu, v, hv, hmod, rfl⟩
      exact ⟨β, i, q, uq, u, ⟨⟨⟨hβ, hi⟩, hi_not⟩, hq, huq, hu⟩, v, ⟨hv, hmod⟩, rfl⟩
  have hedge_div : ∀ {q uq v u : ℕ}, (q + uq) % n = (v + u) % n →
      (n : ℤ) * (((v : ℤ) + (u % n : ℤ) - (q : ℤ) - (uq % n : ℤ)) / (n : ℤ)) =
        (v : ℤ) + (u % n : ℤ) - (q : ℤ) - (uq % n : ℤ) := by
    intro q uq v u hmod
    have hmod_nat : (q + uq % n) % n = (v + u % n) % n := by
      rw [Nat.add_mod q (uq % n), Nat.mod_mod, ← Nat.add_mod, hmod,
        Nat.add_mod v (u % n), Nat.mod_mod, ← Nat.add_mod]
    have h1 := Nat.mod_add_div (v + u % n) n
    have h2 := Nat.mod_add_div (q + uq % n) n
    have heq_int : (v : ℤ) + (u % n : ℤ) - (q : ℤ) - (uq % n : ℤ) =
        (n : ℤ) * (((v + u % n) / n : ℤ) - ((q + uq % n) / n : ℤ)) := by
      have h1z : ((v + u % n : ℕ) : ℤ) = ((v + u % n) % n : ℤ) + (n : ℤ) * ((v + u % n) / n : ℤ) := by
        exact_mod_cast h1.symm
      have h2z : ((q + uq % n : ℕ) : ℤ) = ((q + uq % n) % n : ℤ) + (n : ℤ) * ((q + uq % n) / n : ℤ) := by
        exact_mod_cast h2.symm
      have hmz : (((q + uq % n) % n : ℕ) : ℤ) = (((v + u % n) % n : ℕ) : ℤ) := by
        exact_mod_cast hmod_nat
      push_cast at h1z h2z
      linarith
    rw [heq_int, Int.mul_ediv_cancel_left _ (by positivity)]
  have hedges_hend : ∀ γ j, ∀ e ∈ edges γ j, e.1 < n ∧ e.2.1 < n := by
    intro γ j e he
    obtain ⟨_, _, _, _, _, _, _, _, _, u, _, _, _, _, rfl⟩ := (hedges_mem_iff γ j e).mp he
    exact ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩
  have hedges_hw : ∀ γ j, ∀ e ∈ edges γ j, -1 ≤ e.2.2 := by
    intro γ j e he
    obtain ⟨_, _, _, _, _, q, hq, uq, _, u, _, v, _, hmod, rfl⟩ := (hedges_mem_iff γ j e).mp he
    have hq_lt : q < n := cf.interval_fact.lt_of_mem_right hn hq
    have huq_lt : uq % n < n := Nat.mod_lt _ hn
    have hmul := hedge_div hmod
    have hgt : -2 * (n : ℤ) < (n : ℤ) * (((v : ℤ) + (u % n : ℤ) - (q : ℤ) - (uq % n : ℤ)) / (n : ℤ)) := by
      rw [hmul]
      omega
    dsimp only
    nlinarith
  have hedges_hfeas : ∀ γ ≠ a, ∀ j ∈ cf.Q₀,
      ∃ y₀ : ℕ → ℤ, ∀ e ∈ edges γ j, y₀ e.2.1 ≤ y₀ e.1 + e.2.2 := by
    intro γ hγ j hj
    let y₀ : ℕ → ℤ := fun r =>
      ((ch.U γ j).filter fun u => u % n = r).sum fun u => ((u / n : ℕ) : ℤ)
    have hy₀_eval : ∀ u ∈ ch.U γ j, y₀ (u % n) = ((u / n : ℕ) : ℤ) := by
      intro u hu
      dsimp only [y₀]
      refine Finset.sum_eq_single u ?_ ?_
      · intro u' hu' hne
        rw [Finset.mem_filter] at hu'
        have hcomp := ch.hU γ hγ j (hch_Q0 ▸ hj)
        have heq_add : (u' + 0) % n = (u + 0) % n := by simp [hu'.2]
        exact absurd (hcomp.2 u' hu'.1 0 (hch_Q0 ▸ h0_Q) u hu 0 (hch_Q0 ▸ h0_Q) heq_add).1 hne
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_filter]
        exact ⟨hu, rfl⟩
    refine ⟨y₀, fun e he_mem => ?_⟩
    obtain ⟨β, hβ, i, hi, hi_not, q, hq, uq, huq, u, hu, v, hv, hmod, rfl⟩ :=
      (hedges_mem_iff γ j e).mp he_mem
    have hβ_ne : β ≠ a := (Finset.mem_erase.mp hβ).1
    have hi_le : i ≤ H₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnon := ch.hnonneg β hβ_ne i hi_le (hch_P0 ▸ hi_not) γ hγ j (hch_Q0 ▸ hj)
      ((v + u) % n) (Nat.mod_lt _ hn) q (hch_Q0 ▸ hq) uq huq hmod v hv u hu rfl
    dsimp only
    rw [hy₀_eval uq huq, hy₀_eval u hu]
    have hdiv_uz : (u % n : ℤ) + (n : ℤ) * ((u / n : ℕ) : ℤ) = (u : ℤ) := by
      exact_mod_cast Nat.mod_add_div u n
    have hdiv_uqz : (uq % n : ℤ) + (n : ℤ) * ((uq / n : ℕ) : ℤ) = (uq : ℤ) := by
      exact_mod_cast Nat.mod_add_div uq n
    have hnonz : (q : ℤ) + (uq : ℤ) ≤ (v : ℤ) + (u : ℤ) := by exact_mod_cast hnon
    have hmul := hedge_div hmod
    have hnz : (0 : ℤ) < (n : ℤ) := by omega
    have hineq : (n : ℤ) * ((uq / n : ℕ) : ℤ) ≤
        (n : ℤ) * ((u / n : ℕ) : ℤ) +
          (n : ℤ) * (((v : ℤ) + (u % n : ℤ) - (q : ℤ) - (uq % n : ℤ)) / (n : ℤ)) := by
      rw [hmul]
      linarith
    nlinarith
  let K : ℤ := ((H₁ / n : ℕ) : ℤ) + (n : ℤ)
  let pot (γ : A) (j r : ℕ) : ℤ := bfPot (edges γ j) (n - 1) r
  let fU (γ : A) (j u : ℕ) : ℕ :=
    u % n + n * (min ((u / n : ℕ) : ℤ) (K + pot γ j (u % n))).toNat
  have hK_pot_lb : ∀ γ j r, ((H₁ / n : ℕ) : ℤ) + 1 ≤ K + pot γ j r := by
    intro γ j r
    have hlow := bfPot_lower (edges γ j) (hedges_hw γ j) (n - 1) r
    have hn_sub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    dsimp only [K, pot]
    linarith
  have hfU_nonneg : ∀ γ j u, 0 ≤ min ((u / n : ℕ) : ℤ) (K + pot γ j (u % n)) := by
    intro γ j u
    have := hK_pot_lb γ j (u % n)
    have h0_H1 : (0 : ℤ) ≤ ((H₁ / n : ℕ) : ℤ) := Int.natCast_nonneg _
    exact le_min (Int.natCast_nonneg _) (by linarith)
  have hfU_mod : ∀ γ j u, fU γ j u % n = u % n := by
    intro γ j u
    dsimp only [fU]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt u hn)]
  have hfU_le_self : ∀ γ j u, fU γ j u ≤ u := by
    intro γ j u
    dsimp only [fU]
    have hmin_le : (min ((u / n : ℕ) : ℤ) (K + pot γ j (u % n))).toNat ≤ u / n :=
      Int.toNat_le.mpr (min_le_left _ _)
    have hdiv_u := Nat.mod_add_div u n
    have hmul := Nat.mul_le_mul_left n hmin_le
    omega
  have hfU_eq_of_le : ∀ γ j u, u ≤ H₁ → fU γ j u = u := by
    intro γ j u hu_le
    dsimp only [fU]
    have hdiv_le : ((u / n : ℕ) : ℤ) ≤ ((H₁ / n : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_le_div_right hu_le
    have hlt_K : ((u / n : ℕ) : ℤ) ≤ K + pot γ j (u % n) :=
      le_trans hdiv_le (le_trans (by linarith) (hK_pot_lb γ j (u % n)))
    rw [min_eq_left hlt_K, Int.toNat_natCast, Nat.mod_add_div]
  have hfU_gt_of_gt : ∀ γ j u, H₁ < u → H₁ < fU γ j u := by
    intro γ j u hu_gt
    dsimp only [fU]
    by_cases hcase : ((u / n : ℕ) : ℤ) ≤ K + pot γ j (u % n)
    · rw [min_eq_left hcase, Int.toNat_natCast, Nat.mod_add_div]; exact hu_gt
    · have hmin_eq : min ((u / n : ℕ) : ℤ) (K + pot γ j (u % n)) = K + pot γ j (u % n) :=
        min_eq_right (le_of_not_ge hcase)
      rw [hmin_eq]
      have hlb : ((H₁ / n + 1 : ℕ) : ℤ) ≤ K + pot γ j (u % n) := by
        have := hK_pot_lb γ j (u % n)
        push_cast; exact this
      have hlb_nn : 0 ≤ K + pot γ j (u % n) := le_trans (Int.natCast_nonneg _) hlb
      have htoNat : H₁ / n + 1 ≤ (K + pot γ j (u % n)).toNat := (Int.le_toNat hlb_nn).mpr hlb
      have hdiv_H1 : H₁ < n * (H₁ / n + 1) := by
        have := Nat.mod_add_div H₁ n
        have := Nat.mod_lt H₁ hn
        nlinarith
      have hmul := Nat.mul_le_mul_left n htoNat
      omega
  have hfU_bound : ∀ γ j u, fU γ j u ≤ H₁ + n ^ 2 + n - 1 := by
    intro γ j u
    dsimp only [fU]
    have hnp : pot γ j (u % n) ≤ 0 := bfPot_nonpos (edges γ j) (n - 1) (u % n)
    have hmin_le : min ((u / n : ℕ) : ℤ) (K + pot γ j (u % n)) ≤ ((H₁ / n + n : ℕ) : ℤ) := by
      refine le_trans (min_le_right _ _) ?_
      dsimp only [K]
      push_cast; linarith
    have htoNat : (min ((u / n : ℕ) : ℤ) (K + pot γ j (u % n))).toNat ≤ H₁ / n + n :=
      Int.toNat_le.mpr hmin_le
    have hmod_lt : u % n ≤ n - 1 := Nat.le_pred_of_lt (Nat.mod_lt u hn)
    have hmul_le : n * (H₁ / n) ≤ H₁ := Nat.mul_div_le H₁ n
    have hmul := Nat.mul_le_mul_left n htoNat
    have hn2 : n * (H₁ / n + n) = n * (H₁ / n) + n ^ 2 := by ring
    omega
  let shiftV : ℕ := H₁ + n ^ 2 + 2 * n
  let fV (v : ℕ) : ℕ := if v ≤ H₁ then v else liftAbove n shiftV (v % n)
  have hfV_mod : ∀ v, fV v % n = v % n := by
    intro v
    dsimp only [fV]
    split_ifs
    · rfl
    · exact (liftAbove_spec_run (shiftM := shiftV) hn (Nat.mod_lt v hn)).1
  have hfV_eq_of_le : ∀ v, v ≤ H₁ → fV v = v := fun v hv => by simp [fV, hv]
  have hfV_gt_of_gt : ∀ v, H₁ < v → H₁ < fV v := by
    intro v hv
    dsimp only [fV]
    rw [ite_eq_right (by omega)]
    have hspec := (liftAbove_spec_run (shiftM := shiftV) hn (Nat.mod_lt v hn)).2.1
    dsimp only [shiftV] at hspec ⊢
    omega
  have hfV_bound : ∀ v, fV v ≤ H₁ + n ^ 2 + 3 * n - 1 := by
    intro v
    dsimp only [fV]
    split_ifs with hv
    · omega
    · have hspec := (liftAbove_spec_run (shiftM := shiftV) hn (Nat.mod_lt v hn)).2.2
      dsimp only [shiftV] at hspec ⊢
      omega
  let ch' : BalancedChart A a n H₁ :=
    { P₀ := cf.P₀
      Q₀ := cf.Q₀
      hPQ := cf.interval_fact
      U := fun γ j => (ch.U γ j).image (fU γ j)
      V := fun β i => (ch.V β i).image fV
      hU := fun γ hγ j hj =>
        isLiftedComplement_image_right hn (hch_Q0 ▸ ch.hU γ hγ j (hch_Q0 ▸ hj)) (fU γ j)
          (fun u _ => hfU_mod γ j u)
      hV := fun β hβ i hi =>
        isLiftedComplement_image_right hn (hch_P0 ▸ ch.hV β hβ i hi) fV (fun v _ => hfV_mod v)
      hUV := fun β hβ i hi γ hγ j hj =>
        isLiftedComplement_image_both hn (ch.hUV β hβ i hi γ hγ j (hch_Q0 ▸ hj)) fV (fU γ j)
          (fun v _ => hfV_mod v) (fun u _ => hfU_mod γ j u)
      hnonneg := by
        intro β hβ i hi hi_not γ hγ j hj r hr q hq uq' huq' hmod_q v' hv' u' hu' hmod_v
        rcases Finset.mem_image.mp huq' with ⟨uq, huq, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        have hmod_nat : (q + uq) % n = (v + u) % n := by
          have hmq : (q + uq) % n = (q + fU γ j uq) % n := by
            rw [Nat.add_mod q uq, ← hfU_mod γ j uq, ← Nat.add_mod]
          have hmv : (v + u) % n = (fV v + fU γ j u) % n := by
            rw [Nat.add_mod v u, ← hfV_mod v, ← hfU_mod γ j u, ← Nat.add_mod]
          rw [hmq, hmv, hmod_q, hmod_v]
        by_cases hv_le : v ≤ H₁
        · rw [hfV_eq_of_le v hv_le]
          by_cases hcase : ((u / n : ℕ) : ℤ) ≤ K + pot γ j (u % n)
          · have hfu_eq : fU γ j u = u := by
              dsimp only [fU]
              rw [min_eq_left hcase, Int.toNat_natCast, Nat.mod_add_div]
            rw [hfu_eq]
            have hnon := ch.hnonneg β hβ i hi (hch_P0 ▸ hi_not) γ hγ j (hch_Q0 ▸ hj)
              ((v + u) % n) (Nat.mod_lt _ hn) q (hch_Q0 ▸ hq) uq huq hmod_nat v hv u hu rfl
            have hle := hfU_le_self γ j uq
            omega
          · have hβ_fin : β ∈ Bfin := Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ _⟩
            have hi_ran : i ∈ Finset.range (H₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
            let w_e : ℤ := ((v : ℤ) + (u % n : ℤ) - (q : ℤ) - (uq % n : ℤ)) / (n : ℤ)
            have he_mem : (u % n, uq % n, w_e) ∈ edges γ j :=
              (hedges_mem_iff γ j (u % n, uq % n, w_e)).mpr
                ⟨β, hβ_fin, i, hi_ran, hi_not, q, hq, uq, huq, u, hu, v, hv, hmod_nat, rfl⟩
            have hstab := bfPot_stabilize hn (edges γ j) (hedges_hend γ j)
              (hedges_hfeas γ hγ j hj) (uq % n) (Nat.mod_lt uq hn)
            have hstep := bfStep_edge (edges γ j) (pot γ j) he_mem
            dsimp only at hstep
            have hpot_ineq : pot γ j (uq % n) ≤ pot γ j (u % n) + w_e := by
              have hsucc := bfPot_succ (edges γ j) (n - 1) (uq % n)
              rw [show n - 1 + 1 = n by omega] at hsucc
              dsimp only [pot]
              linarith [hstab, hsucc, hstep]
            have hfu_val : ((fU γ j u / n : ℕ) : ℤ) = K + pot γ j (u % n) := by
              have hmin_eq : min ((u / n : ℕ) : ℤ) (K + pot γ j (u % n)) = K + pot γ j (u % n) :=
                min_eq_right (le_of_not_ge hcase)
              have hnn := hfU_nonneg γ j u
              rw [hmin_eq] at hnn
              have hdiv_val : fU γ j u / n = (K + pot γ j (u % n)).toNat := by
                dsimp only [fU]
                rw [hmin_eq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (Nat.mod_lt u hn), zero_add]
              rw [hdiv_val, Int.toNat_of_nonneg hnn]
            have hfuq_val : ((fU γ j uq / n : ℕ) : ℤ) ≤ K + pot γ j (uq % n) := by
              have hnn := hfU_nonneg γ j uq
              have hdiv_val : fU γ j uq / n =
                  (min ((uq / n : ℕ) : ℤ) (K + pot γ j (uq % n))).toNat := by
                dsimp only [fU]
                rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (Nat.mod_lt uq hn), zero_add]
              rw [hdiv_val, Int.toNat_of_nonneg hnn]
              exact min_le_right _ _
            have hmul_div := hedge_div hmod_nat
            have hnz : (0 : ℤ) < (n : ℤ) := by omega
            have hmul_ineq : (n : ℤ) * ((fU γ j uq / n : ℕ) : ℤ) ≤
                (n : ℤ) * ((fU γ j u / n : ℕ) : ℤ) + (n : ℤ) * w_e := by
              nlinarith
            have hdiv_fu : (fU γ j u % n : ℤ) + (n : ℤ) * ((fU γ j u / n : ℕ) : ℤ) = (fU γ j u : ℤ) := by
              exact_mod_cast Nat.mod_add_div (fU γ j u) n
            have hdiv_fuq : (fU γ j uq % n : ℤ) + (n : ℤ) * ((fU γ j uq / n : ℕ) : ℤ) = (fU γ j uq : ℤ) := by
              exact_mod_cast Nat.mod_add_div (fU γ j uq) n
            have hmod_fu : (fU γ j u % n : ℤ) = (u % n : ℤ) := by exact_mod_cast hfU_mod γ j u
            have hmod_fuq : (fU γ j uq % n : ℤ) = (uq % n : ℤ) := by exact_mod_cast hfU_mod γ j uq
            have hres : (q : ℤ) + (fU γ j uq : ℤ) ≤ (v : ℤ) + (fU γ j u : ℤ) := by
              change (n : ℤ) * w_e = (v : ℤ) + (u % n : ℤ) - (q : ℤ) - (uq % n : ℤ) at hmul_div
              linarith
            exact_mod_cast hres
        · have hv_lb : shiftV ≤ fV v := by
            dsimp only [fV]
            rw [ite_eq_right hv_le]
            exact (liftAbove_spec_run (shiftM := shiftV) hn (Nat.mod_lt v hn)).2.1
          have hq_lt : q < n := cf.interval_fact.lt_of_mem_right hn hq
          have huq_ub := hfU_bound γ j uq
          dsimp only [shiftV] at hv_lb
          omega }
  have hU_agree : ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ x ≤ H₁, x ∈ ch'.U γ j ↔ x ∈ ch.U γ j := by
    intro γ _ j _ x hx
    dsimp only [ch']
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_cases hu_le : u ≤ H₁
      · rwa [hfU_eq_of_le γ j u hu_le]
      · exact absurd (hfU_gt_of_gt γ j u (lt_of_not_ge hu_le)) (by omega)
    · intro hxU
      exact ⟨x, hxU, hfU_eq_of_le γ j x hx⟩
  have hV_agree : ∀ β ≠ a, ∀ i ≤ H₁, ∀ x ≤ H₁, x ∈ ch'.V β i ↔ x ∈ ch.V β i := by
    intro β _ i _ x hx
    dsimp only [ch']
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hv_le : v ≤ H₁
      · rwa [hfV_eq_of_le v hv_le]
      · exact absurd (hfV_gt_of_gt v (lt_of_not_ge hv_le)) (by omega)
    · intro hxV
      exact ⟨x, hxV, hfV_eq_of_le x hx⟩
  let M_bound : ℕ := 2 * H + 2 * n ^ 2 + 8 * n + 1
  have hU_bound : ∀ γ ≠ a, ∀ j ∈ cf.Q₀, ∀ u ∈ ch'.U γ j, u + n ≤ M_bound := by
    intro γ _ j _ u hu
    rcases Finset.mem_image.mp hu with ⟨u₀, _, rfl⟩
    have := hfU_bound γ j u₀
    dsimp only [M_bound]
    omega
  have hV_bound : ∀ β ≠ a, ∀ i ≤ H₁, ∀ v ∈ ch'.V β i, v + n ≤ M_bound := by
    intro β _ i _ v hv
    rcases Finset.mem_image.mp hv with ⟨v₀, _, rfl⟩
    have := hfV_bound v₀
    dsimp only [M_bound]
    omega
  have hUV_diff_bound : ∀ β ≠ a, ∀ i ≤ H₁, ∀ γ ≠ a, ∀ j ∈ cf.Q₀,
      ∀ v ∈ ch'.V β i, ∀ u ∈ ch'.U γ j, v + u ≤ M_bound := by
    intro β _ i _ γ _ j _ v hv u hu
    rcases Finset.mem_image.mp hv with ⟨v₀, _, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨u₀, _, rfl⟩
    have hv_ub := hfV_bound v₀
    have hu_ub := hfU_bound γ j u₀
    dsimp only [M_bound]
    omega
  have hPQ_bound : H₁ ≤ M_bound := by
    dsimp only [M_bound]
    omega
  exact balanced_chart_sound cf hd he hXC hX_nonA hX_run hH_le hn_le ch ch'
    hch_P0 hch_Q0 rfl rfl hQ_ext hP_ext hC1_in hC1_out hC2_in hC2_out
    hU_agree hV_agree hQ_anch hU_bound hV_bound hUV_diff_bound hPQ_bound

end BalancedCompressionAndMain

/-- Proposition `prop:runs` (full cap-3 run compression):
Every cap-3 completion of order `n` compresses to a cap-3 completion of order `n`
whose `a`-runs are bounded by `2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1`. -/
theorem prop_runs {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) {n : ℕ} (hex : HasCapCompletionOrder a 3 n X) :
    ∃ C : Set (List A), C.Finite ∧ BoundedCodeFactors.IsMaximalCode C ∧ X ⊆ C ∧
      (∀ w ∈ C, nonACount a w ≤ 3) ∧ List.replicate n a ∈ C ∧
      ∀ w ∈ C, maxARun a w ≤ 2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1 := by
  by_cases hsub : Subsingleton A
  · obtain ⟨hn1, hX_eq⟩ := (subsingleton_alpha_cap_order_iff a 3 n X).mp hex
    obtain ⟨C, hCfin, hCmax, hXC, hCcap, hnC⟩ :=
      (subsingleton_alpha_cap_order_iff a 3 n {List.replicate n a}).mpr ⟨hn1, Or.inr rfl⟩
    refine ⟨C, hCfin, hCmax, ?_, hCcap, hnC, ?_⟩
    · rcases hX_eq with rfl | rfl
      · exact Set.empty_subset _
      · exact hXC
    · intro w hw
      have hlen : 1 ≤ w.length := List.length_pos_iff.mpr (hCmax.isCode.ne_nil hw)
      have hw_rep : w = List.replicate w.length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun c _ => Subsingleton.elim c a⟩
      obtain ⟨m, ⟨hm1, hmC⟩, hm_uniq⟩ := exists_unique_pure_power hCmax hCfin a
      have hwn : w.length = n :=
        (hm_uniq w.length ⟨hlen, hw_rep ▸ hw⟩).trans (hm_uniq n ⟨hn1, hnC⟩).symm
      rw [hw_rep, hwn, maxARun_replicate_self]
      omega
  · rcases hex with ⟨C₀, hC₀_fin, hC₀_max, hXC, hC₀_cap, hnC₀⟩
    obtain ⟨cf⟩ := lem_structure a hC₀_max hC₀_fin hC₀_cap
    have hord : cf.order = n := ((cf.pure_mem_iff n).mp hnC₀).symm
    have hdeg_le : nonADeg a (FPS.char (cf.P : Set (List A))) +
        nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 2 := cf.deg_sum_le
    by_cases hQ0 : nonADeg a (FPS.char (cf.Q : Set (List A))) = 0
    · obtain ⟨C, hCfin, hCmax, hXC', hCcap, hnC, hCrun⟩ :=
        compress_unary_right a hXfin hXC cf hQ0
      have hP2 : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 2 := by omega
      rw [hord] at hnC hCrun
      refine ⟨C, hCfin, hCmax, hXC', fun w hw => by have := hCcap w hw; omega, hnC, ?_⟩
      intro w hw
      have h1 := hCrun w hw
      omega
    · by_cases hP0 : nonADeg a (FPS.char (cf.P : Set (List A))) = 0
      · have hQ0_rev : nonADeg a (FPS.char (cf.reverse.Q : Set (List A))) = 0 := by
          rw [cf.nonADeg_reverse_Q]; exact hP0
        obtain ⟨Crev, hCfin, hCmax, hXC', hCcap, hnC, hCrun⟩ :=
          compress_unary_right a (hXfin.image List.reverse) (Set.image_mono hXC) cf.reverse hQ0_rev
        have hord_rev : cf.reverse.order = n := hord
        rw [hord_rev, heightBound_reverse] at hCrun
        rw [hord_rev] at hnC
        refine ⟨List.reverse '' Crev, hCfin.image List.reverse,
          isMaximalCode_reverse_general.mpr hCmax, ?_, ?_, ?_, ?_⟩
        · intro w hw
          exact ⟨w.reverse, hXC' (Set.mem_image_of_mem _ hw), List.reverse_reverse w⟩
        · rintro _ ⟨w, hw, rfl⟩
          rw [nonACount_reverse]
          have hP2_rev : nonADeg a (FPS.char (cf.reverse.P : Set (List A))) ≤ 2 := by
            rw [cf.nonADeg_reverse_P]; omega
          have := hCcap w hw
          omega
        · exact ⟨List.replicate n a, hnC, by simp⟩
        · rintro _ ⟨w, hw, rfl⟩
          rw [maxARun_reverse]
          have := hCrun w hw
          omega
      · have hd : nonADeg a (FPS.char (cf.P : Set (List A))) ≤ 1 := by omega
        have he : nonADeg a (FPS.char (cf.Q : Set (List A))) ≤ 1 := by omega
        rcases cubic_orientation cf hd he with hP_anch | hQ_anch
        · have hd_rev : nonADeg a (FPS.char (cf.reverse.P : Set (List A))) ≤ 1 := by
            rw [cf.nonADeg_reverse_P]; exact he
          have he_rev : nonADeg a (FPS.char (cf.reverse.Q : Set (List A))) ≤ 1 := by
            rw [cf.nonADeg_reverse_Q]; exact hd
          have hQ_anch_rev : ∀ γ ≠ a, ∀ k j : ℕ,
              List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.reverse.Q → j ∈ cf.reverse.Q₀ := by
            intro γ hγ k j hmem
            change List.replicate k a ++ [γ] ++ List.replicate j a ∈ cf.P.image List.reverse at hmem
            rcases Finset.mem_image.mp hmem with ⟨u, hu, hrev⟩
            have hu_eq : u = List.replicate j a ++ [γ] ++ List.replicate k a := by
              have hrev2 := congrArg List.reverse hrev
              simpa [List.reverse_replicate, List.append_assoc] using hrev2
            rw [hu_eq] at hu
            exact hP_anch γ hγ j k hu
          have hX_nonA_rev : ∀ w ∈ List.reverse '' X, nonACount a w ≤ 3 := by
            rintro _ ⟨w, hw, rfl⟩
            rw [nonACount_reverse]
            exact hC₀_cap w (hXC hw)
          obtain ⟨Crev, hCfin, hCmax, hXC', hCcap, hnC, hCrun⟩ :=
            compress_balanced cf.reverse hd_rev he_rev hQ_anch_rev (Set.image_mono hXC)
              hX_nonA_rev (fun w hw => maxARun_le_heightBound (a := a) (hXfin.image List.reverse) hw)
          have hord_rev : cf.reverse.order = n := hord
          rw [hord_rev, heightBound_reverse] at hCrun
          rw [hord_rev] at hnC
          refine ⟨List.reverse '' Crev, hCfin.image List.reverse,
            isMaximalCode_reverse_general.mpr hCmax, ?_, ?_, ?_, ?_⟩
          · intro w hw
            exact ⟨w.reverse, hXC' (Set.mem_image_of_mem _ hw), List.reverse_reverse w⟩
          · rintro _ ⟨w, hw, rfl⟩
            rw [nonACount_reverse]
            exact hCcap w hw
          · exact ⟨List.replicate n a, hnC, by simp⟩
          · rintro _ ⟨w, hw, rfl⟩
            rw [maxARun_reverse]
            exact hCrun w hw
        · obtain ⟨C, hCfin, hCmax, hXC', hCcap, hnC, hCrun⟩ :=
            compress_balanced cf hd he hQ_anch hXC (fun w hw => hC₀_cap w (hXC hw))
              (fun w hw => maxARun_le_heightBound (a := a) hXfin hw)
          rw [hord] at hnC hCrun
          exact ⟨C, hCfin, hCmax, hXC', hCcap, hnC, hCrun⟩

/-- Cardinality / word-length corollary of `prop_runs` for polynomial-size NP witnesses. -/
theorem prop_runs_card_bound {A : Type*} [Fintype A] [DecidableEq A] (a : A) {X : Set (List A)}
    (hXfin : X.Finite) {n : ℕ} (hex : HasCapCompletionOrder a 3 n X) :
    ∃ C : Finset (List A), BoundedCodeFactors.IsMaximalCode (C : Set (List A)) ∧
      (∀ w ∈ X, w ∈ C) ∧ (∀ w ∈ C, nonACount a w ≤ 3) ∧ List.replicate n a ∈ C ∧
      (∀ w ∈ C, maxARun a w ≤ 2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1) ∧
      (∀ w ∈ C, w.length ≤ 4 * (2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1) + 3) := by
  obtain ⟨C₀, hC₀_fin, hC₀_max, hXC₀, hC₀_cap, hnC₀, hC₀_run⟩ := prop_runs a hXfin hex
  refine ⟨hC₀_fin.toFinset, by simpa [Set.Finite.coe_toFinset] using hC₀_max,
    fun w hw => hC₀_fin.mem_toFinset.mpr (hXC₀ hw),
    fun w hw => hC₀_cap w (hC₀_fin.mem_toFinset.mp hw),
    hC₀_fin.mem_toFinset.mpr hnC₀,
    fun w hw => hC₀_run w (hC₀_fin.mem_toFinset.mp hw), ?_⟩
  intro w hw
  have hmem := hC₀_fin.mem_toFinset.mp hw
  have h1 := length_le_of_nonACount_le a (hC₀_cap w hmem)
  have h2 := hC₀_run w hmem
  omega

end SharpCubicCodeCompletion

