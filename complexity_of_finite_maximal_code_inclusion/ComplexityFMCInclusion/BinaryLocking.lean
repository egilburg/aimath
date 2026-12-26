module

public import ComplexityFMCInclusion.BinaryConstruction
public import ComplexityFMCInclusion.FiberLemma

/-!
# Locking Low-Degree Coefficients of Signed Factors (Section 4.3, Lemma 2)

This module formalizes Section 4.3 (*Fixing the low-degree coefficients of signed factors*,
including **Lemma 2 (`lem:lock`)**) of *Complexity of finite maximal code inclusion*:

Given `P : BinaryParams`, `n m : ℕ`, `assign : TokenAssignment P n m`, `src dst : Fin m → Fin n`,
and a finite maximal code `C : Set (List AB)` satisfying:
- `(D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C`,
- `∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1`,
- normalized Reutenauer factors `PF QF : FPS AB ℤ` with `PF.IsPoly`, `QF.IsPoly`,
  `PF.coeff [] = 1`, `QF.coeff [] = 1`, and `FPS.char C - 1 = PF * (FPS.alpha AB - 1) * QF`,

we prove:
1. Baseline factorization `G_set_factorization`:
   `FPS.char (G_set P) - 1 = P0_fps P * (FPS.alpha AB - 1) * Q0_fps P`.
2. Degree sum `PF.deg + QF.deg = 2 * P.p + 3 * (2 * P.r) - 2` and pure `a`-layer locking
   (`PF_a = 1`, `QF_a = geomPoly P.p`).
3. Exact degrees `PF_deg_eq : PF.deg = P.p + 2 * (2 * P.r) - 1` and
   `QF_deg_eq : QF.deg = P.p + (2 * P.r) - 1`.
4. **Lemma 2 (`binary_locking`)**: for every `w : List AB` with `w.count AB.b < P.r`,
   `PF.coeff w = (P0_fps P).coeff w`, `QF.coeff w = (Q0_fps P).coeff w`, and `w ∈ C ↔ w ∈ G_set P`.
-/

set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open BinaryNonfreeFactorization BinaryNonfreeFactorization.AB
open ReutenauerFactorization BoundedCodeFactors
open scoped Polynomial

/-! ## Section 1: `bCount`, `b`-Cores, and Baseline Factors `P0_fps`, `Q0_fps` -/

/-- Number of occurrences of `AB.b` in a binary word. -/
def bCount (w : List AB) : ℕ :=
  w.count AB.b

@[simp]
theorem bCount_nil : bCount [] = 0 := rfl

@[simp]
theorem bCount_singleton_a : bCount [AB.a] = 0 := by
  simp [bCount]

@[simp]
theorem bCount_singleton_b : bCount [AB.b] = 1 := by
  simp [bCount]

@[simp]
theorem bCount_append (u v : List AB) : bCount (u ++ v) = bCount u + bCount v :=
  List.count_append

@[simp]
theorem bCount_replicate_a (n : ℕ) : bCount (List.replicate n AB.a) = 0 := by
  simp [bCount, List.count_replicate]

theorem bCount_cons_a (w : List AB) : bCount (AB.a :: w) = bCount w := by
  simp [bCount]

theorem bCount_cons_b (w : List AB) : bCount (AB.b :: w) = bCount w + 1 := by
  simp [bCount]

theorem bCount_eq_zero_iff {w : List AB} :
    bCount w = 0 ↔ w = List.replicate w.length AB.a := by
  constructor
  · intro h
    refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
    cases x with
    | a => rfl
    | b =>
      have hpos : 0 < w.count AB.b := List.count_pos_iff.mpr hx
      change w.count AB.b = 0 at h
      omega
  · intro h
    rw [h, bCount_replicate_a]

theorem bCount_zWord {k : ℕ} (hk : 1 ≤ k) : bCount (zWord k) = 1 := by
  let _ := hk
  simp [zWord, bCount, List.count_replicate]

theorem bCount_hWord (P : BinaryParams) : bCount (hWord P) = 1 := by
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  simp [hWord, bCount_zWord hr]

theorem bCount_tokenPool {r : ℕ} {t : List AB} (ht : t ∈ tokenPool r) :
    bCount t = r ∨ r < 2 := by
  simp only [tokenPool, List.mem_map, mem_exactBWords] at ht
  rcases ht with ⟨w, ⟨_, hw_b⟩, rfl⟩
  by_cases hr2 : r < 2
  · exact Or.inr hr2
  · left
    simp only [bCount, List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte]
    rw [hw_b]
    change (r - 2) + 1 + 1 = r
    omega

theorem bCount_tokenPool_eq {r : ℕ} (hr : 2 ≤ r) {t : List AB} (ht : t ∈ tokenPool r) :
    bCount t = r := by
  rcases bCount_tokenPool ht with h | h
  · exact h
  · omega

/-- A `b`-core is a nonempty binary word starting and ending with `AB.b`. -/
def IsBCore (u : List AB) : Prop :=
  u.head? = some AB.b ∧ u.getLast? = some AB.b

theorem IsBCore.ne_nil {u : List AB} (hu : IsBCore u) : u ≠ [] := by
  intro h
  have h0 := hu.1
  simp [h] at h0

theorem IsBCore.bCount_pos {u : List AB} (hu : IsBCore u) : 1 ≤ bCount u := by
  cases u with
  | nil => exact absurd rfl hu.ne_nil
  | cons c v =>
    have hc : c = AB.b := Option.some.inj hu.1
    subst hc
    simp [bCount]

theorem IsBCore.singleton_b : IsBCore [AB.b] :=
  ⟨rfl, rfl⟩

theorem IsBCore.append_a_b {u : List AB} (hu : IsBCore u) (n : ℕ) :
    IsBCore (u ++ List.replicate n AB.a ++ [AB.b]) := by
  constructor
  · cases u with
    | nil => exact absurd rfl hu.ne_nil
    | cons c v =>
      simpa using hu.1
  · simp

private theorem exists_bCore_decomp_aux :
    ∀ (n : ℕ) (w : List AB), w.length = n → 1 ≤ bCount w →
      ∃ i t : ℕ, ∃ u : List AB,
        IsBCore u ∧ w = List.replicate i AB.a ++ u ++ List.replicate t AB.a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen hb
    cases w with
    | nil => simp at hb
    | cons c v =>
      cases c with
      | a =>
        have hb' : 1 ≤ bCount v := by simpa [bCount_cons_a] using hb
        have hv_lt : v.length < n := by rw [← hlen]; simp
        obtain ⟨i, t, u, hu, hv⟩ := ih v.length hv_lt v rfl hb'
        refine ⟨i + 1, t, u, hu, ?_⟩
        rw [List.replicate_succ, hv]
        simp [List.append_assoc]
      | b =>
        by_cases hv_b : bCount v = 0
        · rw [bCount_eq_zero_iff] at hv_b
          refine ⟨0, v.length, [AB.b], IsBCore.singleton_b, ?_⟩
          simp [← hv_b]
        · have hv_ne : v ≠ [] := by
            intro h
            subst h
            simp at hv_b
          have hlast_or : v.getLast? = some AB.b ∨ v.getLast? = some AB.a := by
            cases hgl : v.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hv_ne
            | some x => cases x <;> simp
          rcases hlast_or with hlast | hlast
          · refine ⟨0, 0, AB.b :: v, ⟨rfl, ?_⟩, by simp⟩
            simpa [List.getLast?_cons_of_ne_nil hv_ne] using hlast
          · have hdrop : v = v.dropLast ++ [AB.a] := by
              have hne := hv_ne
              have heq := List.dropLast_append_getLast hne
              have hget : v.getLast hne = AB.a := by
                have := List.getLast?_eq_some_getLast hne
                rw [hlast] at this
                exact Option.some.inj this.symm
              rw [hget] at heq
              exact heq.symm
            have hlen_lt : (AB.b :: v.dropLast).length < n := by
              have h1 : v.dropLast.length < v.length := by
                simp only [List.length_dropLast]
                have := List.length_pos_iff.mpr hv_ne
                omega
              rw [← hlen, List.length_cons, List.length_cons]
              omega
            have hb_dl : 1 ≤ bCount (AB.b :: v.dropLast) := by
              simp [bCount]
            obtain ⟨i, t, u, hu, hdl⟩ := ih (AB.b :: v.dropLast).length hlen_lt
              (AB.b :: v.dropLast) rfl hb_dl
            have hi0 : i = 0 := by
              by_contra hi
              have hi_pos : 0 < i := Nat.pos_of_ne_zero hi
              rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨i', rfl⟩
              rw [List.replicate_succ] at hdl
              simp at hdl
            subst hi0
            simp only [List.replicate_zero, List.nil_append] at hdl
            refine ⟨0, t + 1, u, hu, ?_⟩
            calc
              AB.b :: v = AB.b :: (v.dropLast ++ [AB.a]) := by rw [← hdrop]
              _ = (AB.b :: v.dropLast) ++ [AB.a] := rfl
              _ = (u ++ List.replicate t AB.a) ++ [AB.a] := by rw [hdl]
              _ = List.replicate 0 AB.a ++ u ++ List.replicate (t + 1) AB.a := by
                simp [List.replicate_succ', List.append_assoc]

theorem exists_bCore_decomp {w : List AB} (hw : 1 ≤ bCount w) :
    ∃ i t : ℕ, ∃ u : List AB,
      IsBCore u ∧ w = List.replicate i AB.a ++ u ++ List.replicate t AB.a :=
  exists_bCore_decomp_aux w.length w rfl hw

theorem bCore_decomp_unique {i₁ i₂ t₁ t₂ : ℕ} {u₁ u₂ : List AB}
    (hu₁ : IsBCore u₁) (hu₂ : IsBCore u₂)
    (heq : List.replicate i₁ AB.a ++ u₁ ++ List.replicate t₁ AB.a =
           List.replicate i₂ AB.a ++ u₂ ++ List.replicate t₂ AB.a) :
    i₁ = i₂ ∧ u₁ = u₂ ∧ t₁ = t₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l : List AB => l[i₁]?) heq
      rcases List.exists_cons_of_ne_nil hu₁.ne_nil with ⟨c₁, r₁, hc₁⟩
      have hc₁b : c₁ = AB.b := by
        have := hu₁.1
        rw [hc₁] at this
        exact Option.some.inj this
      subst hc₁b
      have hL : (List.replicate i₁ AB.a ++ u₁ ++ List.replicate t₁ AB.a)[i₁]? = some AB.b := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp [hc₁]
      have hR : (List.replicate i₂ AB.a ++ u₂ ++ List.replicate t₂ AB.a)[i₁]? = some AB.a := by
        rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate, ite_eq_left hlt]
      rw [hL, hR] at hget
      cases hget
    · have hget := congrArg (fun l : List AB => l[i₂]?) heq
      rcases List.exists_cons_of_ne_nil hu₂.ne_nil with ⟨c₂, r₂, hc₂⟩
      have hc₂b : c₂ = AB.b := by
        have := hu₂.1
        rw [hc₂] at this
        exact Option.some.inj this
      subst hc₂b
      have hL : (List.replicate i₁ AB.a ++ u₁ ++ List.replicate t₁ AB.a)[i₂]? = some AB.a := by
        rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate, ite_eq_left hgt]
      have hR : (List.replicate i₂ AB.a ++ u₂ ++ List.replicate t₂ AB.a)[i₂]? = some AB.b := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp [hc₂]
      rw [hL, hR] at hget
      cases hget
  subst hi
  simp only [List.append_assoc] at heq
  have heq1 := List.append_cancel_left heq
  have hrev := congrArg List.reverse heq1
  simp only [List.reverse_append, List.reverse_replicate] at hrev
  have ht : t₁ = t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l : List AB => l[t₁]?) hrev
      have hlast₁ : u₁.reverse.head? = some AB.b := by
        rw [List.head?_reverse]
        exact hu₁.2
      rcases List.exists_cons_of_ne_nil (by simp [hu₁.ne_nil] : u₁.reverse ≠ []) with ⟨c₁, r₁, hc₁⟩
      have hc₁b : c₁ = AB.b := by
        rw [hc₁] at hlast₁
        exact Option.some.inj hlast₁
      subst hc₁b
      have hL : (List.replicate t₁ AB.a ++ u₁.reverse)[t₁]? = some AB.b := by
        rw [List.getElem?_append_right (by simp)]
        simp [hc₁]
      have hR : (List.replicate t₂ AB.a ++ u₂.reverse)[t₁]? = some AB.a := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hlt]
      rw [hL, hR] at hget
      cases hget
    · have hget := congrArg (fun l : List AB => l[t₂]?) hrev
      have hlast₂ : u₂.reverse.head? = some AB.b := by
        rw [List.head?_reverse]
        exact hu₂.2
      rcases List.exists_cons_of_ne_nil (by simp [hu₂.ne_nil] : u₂.reverse ≠ []) with ⟨c₂, r₂, hc₂⟩
      have hc₂b : c₂ = AB.b := by
        rw [hc₂] at hlast₂
        exact Option.some.inj hlast₂
      subst hc₂b
      have hL : (List.replicate t₁ AB.a ++ u₁.reverse)[t₂]? = some AB.a := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hgt]
      have hR : (List.replicate t₂ AB.a ++ u₂.reverse)[t₂]? = some AB.b := by
        rw [List.getElem?_append_right (by simp)]
        simp [hc₂]
      rw [hL, hR] at hget
      cases hget
  subst ht
  exact ⟨rfl, List.append_cancel_right heq1, rfl⟩

@[simp]
theorem bCount_bCore_decomp (i t : ℕ) (u : List AB) :
    bCount (List.replicate i AB.a ++ u ++ List.replicate t AB.a) = bCount u := by
  simp [bCount, List.count_replicate]

/-- Baseline left Reutenauer factor `P° = (1 + h) E_X` for `G_set P`. -/
noncomputable def P0_fps (P : BinaryParams) : FPS AB ℤ :=
  (1 + FPS.single (hWord P) 1) * FPS.char (EX_set (2 * P.r) : Set (List AB))

/-- Baseline right Reutenauer factor `Q° = [p]_a (1 + z)` for `G_set P`. -/
noncomputable def Q0_fps (P : BinaryParams) : FPS AB ℤ :=
  (∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) *
    (1 + FPS.single (zWord (2 * P.r)) 1)

theorem P0_fps_isPoly (P : BinaryParams) : (P0_fps P).IsPoly :=
  (FPS.isPoly_one.add (FPS.isPoly_single _ _)).mul
    (FPS.isPoly_char_of_finite (EX_set (2 * P.r)).finite_toSet)

theorem Q0_fps_isPoly (P : BinaryParams) : (Q0_fps P).IsPoly :=
  (FPS.isPoly_sum _ fun _ _ => FPS.isPoly_single _ _).mul
    (FPS.isPoly_one.add (FPS.isPoly_single _ _))

@[simp]
theorem P0_fps_coeff_nil (P : BinaryParams) : (P0_fps P).coeff [] = 1 := by
  have hp : 0 < P.p := by have := P.p_ge_29; omega
  have hh_ne : hWord P ≠ [] := by
    intro h
    have := congrArg List.length h
    have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
    rw [hWord_length, List.length_nil] at this
    omega
  have hEX0 : ([] : List AB) ∈ (EX_set (2 * P.r) : Set (List AB)) :=
    mem_EX_set.mpr (Or.inl rfl)
  rw [P0_fps, mul_coeff_nil]
  simp [hh_ne.symm, hEX0]

@[simp]
theorem Q0_fps_coeff_nil (P : BinaryParams) : (Q0_fps P).coeff [] = 1 := by
  have hp : 0 < P.p := by have := P.p_ge_29; omega
  have hz_ne : zWord (2 * P.r) ≠ [] := by simp [zWord]
  rw [Q0_fps, mul_coeff_nil]
  simp only [ReutenauerFactorization.sum_coeff, FPS.single_coeff, ReutenauerFactorization.add_coeff,
    ReutenauerFactorization.one_coeff_nil]
  have hsum : (∑ x ∈ Finset.range P.p, if ([] : List AB) = List.replicate x AB.a then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [ite_eq_right]
      intro h
      have := congrArg List.length h
      simp at this
      exact hj this.symm
    · intro h0
      exact absurd (Finset.mem_range.mpr hp) h0
  rw [hsum]
  simp [hz_ne.symm]

/-- Baseline factorization `G_set P - 1 = P0_fps P * (alpha - 1) * Q0_fps P`. -/
theorem G_set_factorization (P : BinaryParams) :
    (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ) - 1 =
      P0_fps P * (FPS.alpha AB - 1) * Q0_fps P := by
  rw [G_set_fps_eq P, P0_fps, Q0_fps]
  simp only [mul_assoc]

theorem P0_fps_expand (P : BinaryParams) :
    P0_fps P = FPS.char (EX_set (2 * P.r) : Set (List AB)) +
      FPS.single (hWord P) 1 * FPS.char (EX_set (2 * P.r) : Set (List AB)) := by
  rw [P0_fps, add_mul, one_mul]

theorem Q0_fps_expand (P : BinaryParams) :
    Q0_fps P = (∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) +
      (∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a ++ zWord (2 * P.r)) 1) := by
  rw [Q0_fps, mul_add, mul_one, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FPS.single_mul_single, mul_one]

theorem P0_fps_coeff_replicate_a (P : BinaryParams) (i : ℕ) :
    (P0_fps P).coeff (List.replicate i AB.a) = if i = 0 then 1 else 0 := by
  have hp : 0 < P.p := by have := P.p_ge_29; omega
  rw [P0_fps_expand, ReutenauerFactorization.add_coeff, FPS.single_mul_coeff]
  have hpre : ¬ (hWord P <+: List.replicate i AB.a) := by
    rintro ⟨s, hs⟩
    have hb := congrArg bCount hs
    rw [bCount_append, bCount_hWord, bCount_replicate_a] at hb
    omega
  rw [ite_eq_right hpre, add_zero]
  classical
  rw [FPS.char_coeff]
  cases i with
  | zero =>
    have h0 : ([] : List AB) ∈ (EX_set (2 * P.r) : Set (List AB)) :=
      mem_EX_set.mpr (Or.inl rfl)
    simp [h0]
  | succ i' =>
    have hnot : List.replicate (i' + 1) AB.a ∉ (EX_set (2 * P.r) : Set (List AB)) := by
      rw [Finset.mem_coe, mem_EX_set]
      rintro (h | ⟨u, _, h⟩)
      · simp at h
      · rw [List.replicate_succ] at h
        cases h
    simp [hnot]

theorem Q0_fps_coeff_replicate_a (P : BinaryParams) (i : ℕ) :
    (Q0_fps P).coeff (List.replicate i AB.a) = if i < P.p then 1 else 0 := by
  rw [Q0_fps_expand, ReutenauerFactorization.add_coeff,
    ReutenauerFactorization.sum_coeff, ReutenauerFactorization.sum_coeff]
  have h2 : (∑ j ∈ Finset.range P.p,
      (FPS.single (List.replicate j AB.a ++ zWord (2 * P.r)) (1 : ℤ)).coeff
        (List.replicate i AB.a)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [FPS.single_coeff_of_ne]
    intro heq
    have hb := congrArg bCount heq
    have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
    simp [bCount_zWord hr] at hb
  rw [h2, add_zero]
  by_cases hi : i < P.p
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [FPS.single_coeff_of_ne]
      intro heq
      have hlen := congrArg List.length heq
      simp at hlen
      exact hj hlen.symm
    · intro hmem
      exact absurd (Finset.mem_range.mpr hi) hmem
  · rw [ite_eq_right hi, Finset.sum_eq_zero]
    intro j hj
    rw [FPS.single_coeff_of_ne]
    intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_replicate] at hlen
    rw [Finset.mem_range] at hj
    omega

theorem P0_fps_coeff_bCount_one (P : BinaryParams) (i t : ℕ) :
    (P0_fps P).coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a) =
      if (i = 0 ∧ t < 2 * P.r - 1) ∨ (i = P.p ∧ t = 2 * P.r - 1) then 1 else 0 := by
  classical
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  have hp : 0 < P.p := by have := P.p_ge_29; omega
  rw [P0_fps_expand, ReutenauerFactorization.add_coeff, FPS.single_mul_coeff]
  let w := List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a
  have h1 : (FPS.char (EX_set (2 * P.r) : Set (List AB)) : FPS AB ℤ).coeff w =
      if i = 0 ∧ t < 2 * P.r - 1 then 1 else 0 := by
    rw [FPS.char_coeff]
    by_cases hcond : i = 0 ∧ t < 2 * P.r - 1
    · rcases hcond with ⟨rfl, ht⟩
      have hmem : w ∈ (EX_set (2 * P.r) : Set (List AB)) := by
        rw [Finset.mem_coe, mem_EX_set]
        right
        refine ⟨List.replicate t AB.a, by simp [ht], ?_⟩
        simp [w]
      simp [hmem, ht]
    · rw [ite_eq_right, ite_eq_right hcond]
      intro hmem
      rw [Finset.mem_coe, mem_EX_set] at hmem
      rcases hmem with hnil | ⟨u, hu, heq⟩
      · have hlen := congrArg List.length hnil
        simp [w] at hlen
      · have hi0 : i = 0 := by
          by_contra hi
          rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨i', rfl⟩
          simp [w, List.replicate_succ] at heq
        subst hi0
        simp only [w, List.replicate_zero, List.nil_append, List.singleton_append,
          List.cons.injEq, true_and] at heq
        subst heq
        simp only [List.length_replicate] at hu
        exact hcond ⟨rfl, hu⟩
  have h2 : (if hWord P <+: w then (1 : ℤ) * (FPS.char (EX_set (2 * P.r) : Set (List AB)) : FPS AB ℤ).coeff
        (w.drop (hWord P).length) else 0) =
      if i = P.p ∧ t = 2 * P.r - 1 then 1 else 0 := by
    by_cases hcond : i = P.p ∧ t = 2 * P.r - 1
    · rcases hcond with ⟨rfl, rfl⟩
      have hw_eq : w = hWord P := by
        simp [w, hWord, zWord, List.append_assoc]
      have hpre : hWord P <+: w := ⟨[], by simp [hw_eq]⟩
      rw [ite_eq_left hpre, hw_eq, List.drop_length]
      have hEX0 : ([] : List AB) ∈ (EX_set (2 * P.r) : Set (List AB)) :=
        mem_EX_set.mpr (Or.inl rfl)
      simp [hEX0]
    · rw [ite_eq_right hcond]
      split_ifs with hpre
      · rcases hpre with ⟨s, hs⟩
        have hb := congrArg bCount hs
        rw [bCount_append, bCount_hWord] at hb
        have hbw : bCount w = 1 := by simp [w, bCount, List.count_replicate]
        rw [hbw] at hb
        have hs_b : bCount s = 0 := by omega
        rw [bCount_eq_zero_iff] at hs_b
        have hdrop : w.drop (hWord P).length = s := by
          rw [← hs, List.drop_left]
        rw [hdrop]
        by_cases hs_nil : s = []
        · exfalso
          apply hcond
          rw [hs_nil, List.append_nil] at hs
          have hcore := bCore_decomp_unique IsBCore.singleton_b IsBCore.singleton_b
            (by
              calc
                List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a = w := rfl
                _ = hWord P := hs.symm
                _ = List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1) AB.a := by
                  simp [hWord, zWord, List.append_assoc])
          exact ⟨hcore.1, hcore.2.2⟩
        · have hs_not : s ∉ (EX_set (2 * P.r) : Set (List AB)) := by
            rw [Finset.mem_coe, mem_EX_set]
            rintro (rfl | ⟨u, _, hu⟩)
            · exact hs_nil rfl
            · rcases Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hs_nil).ne' with ⟨m, hm⟩
              have hlen : s.length = m + 1 := hm
              rw [hs_b, hlen, List.replicate_succ] at hu
              cases hu
          simp [hs_not]
      · rfl
  have hsum_rhs : (if i = 0 ∧ t < 2 * P.r - 1 then (1 : ℤ) else 0) +
      (if i = P.p ∧ t = 2 * P.r - 1 then (1 : ℤ) else 0) =
      if (i = 0 ∧ t < 2 * P.r - 1) ∨ (i = P.p ∧ t = 2 * P.r - 1) then 1 else 0 := by
    split_ifs <;> omega
  rw [← hsum_rhs]
  convert congrArg₂ (· + ·) h1 h2

theorem Q0_fps_coeff_bCount_one (P : BinaryParams) (i t : ℕ) :
    (Q0_fps P).coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a) =
      if i < P.p ∧ t = 2 * P.r - 1 then 1 else 0 := by
  let w := List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a
  change (Q0_fps P).coeff w = _
  rw [Q0_fps_expand, ReutenauerFactorization.add_coeff,
    ReutenauerFactorization.sum_coeff, ReutenauerFactorization.sum_coeff]
  have h1 : (∑ j ∈ Finset.range P.p,
      (FPS.single (List.replicate j AB.a) (1 : ℤ)).coeff w) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [FPS.single_coeff_of_ne]
    intro heq
    have hb := congrArg bCount heq
    simp [w, bCount, List.count_replicate] at hb
  rw [h1, zero_add]
  have heq_w : ∀ j : ℕ,
      (List.replicate j AB.a ++ zWord (2 * P.r) = w) ↔ (j = i ∧ t = 2 * P.r - 1) := by
    intro j
    constructor
    · intro h
      have h' : List.replicate j AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1) AB.a =
          List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a := by
        simpa [w, zWord, List.append_assoc] using h
      have hc := bCore_decomp_unique IsBCore.singleton_b IsBCore.singleton_b h'
      exact ⟨hc.1, hc.2.2.symm⟩
    · rintro ⟨rfl, rfl⟩
      simp [w, zWord, List.append_assoc]
  by_cases hcond : i < P.p ∧ t = 2 * P.r - 1
  · rcases hcond with ⟨hi, ht⟩
    rw [ite_eq_left ⟨hi, ht⟩, Finset.sum_eq_single i]
    · have hw_eq : List.replicate i AB.a ++ zWord (2 * P.r) = w := (heq_w i).mpr ⟨rfl, ht⟩
      rw [hw_eq, FPS.single_coeff_self]
    · intro j _ hj
      rw [FPS.single_coeff_of_ne]
      intro h
      exact hj ((heq_w j).mp h.symm).1
    · intro hmem
      exact absurd (Finset.mem_range.mpr hi) hmem
  · rw [ite_eq_right hcond, Finset.sum_eq_zero]
    intro j hj
    rw [FPS.single_coeff_of_ne]
    intro h
    obtain ⟨rfl, ht⟩ := (heq_w j).mp h.symm
    exact hcond ⟨Finset.mem_range.mp hj, ht⟩

theorem Q0_fps_coeff_bCount_ge_two (P : BinaryParams) {w : List AB} (hw : 2 ≤ bCount w) :
    (Q0_fps P).coeff w = 0 := by
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  rw [Q0_fps_expand, ReutenauerFactorization.add_coeff,
    ReutenauerFactorization.sum_coeff, ReutenauerFactorization.sum_coeff]
  have h1 : (∑ j ∈ Finset.range P.p,
      (FPS.single (List.replicate j AB.a) (1 : ℤ)).coeff w) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [FPS.single_coeff_of_ne]
    intro heq
    have hb := congrArg bCount heq
    simp only [bCount_replicate_a] at hb
    omega
  have h2 : (∑ j ∈ Finset.range P.p,
      (FPS.single (List.replicate j AB.a ++ zWord (2 * P.r)) (1 : ℤ)).coeff w) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [FPS.single_coeff_of_ne]
    intro heq
    have hb := congrArg bCount heq
    rw [bCount_append, bCount_replicate_a, bCount_zWord hr] at hb
    omega
  rw [h1, h2, add_zero]

theorem P0_fps_length_le (P : BinaryParams) {w : List AB} (hw : (P0_fps P).coeff w ≠ 0) :
    w.length ≤ P.p + 2 * (2 * P.r) - 1 := by
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  have hEX_len : ∀ u ∈ EX_set (2 * P.r), u.length ≤ 2 * P.r - 1 := by
    intro u hu
    rcases mem_EX_set.mp hu with rfl | ⟨v, hv, rfl⟩
    · simp
    · simp only [List.length_cons]
      omega
  rw [P0_fps_expand, ReutenauerFactorization.add_coeff, FPS.single_mul_coeff] at hw
  by_cases h1 : w ∈ (EX_set (2 * P.r) : Set (List AB))
  · have := hEX_len w h1
    omega
  · have h1c : (FPS.char (EX_set (2 * P.r) : Set (List AB)) : FPS AB ℤ).coeff w = 0 :=
      FPS.char_coeff_not_mem h1
    rw [h1c, zero_add] at hw
    split_ifs at hw with hpre
    · rcases hpre with ⟨s, hs⟩
      have hdrop : w.drop (hWord P).length = s := by
        rw [← hs, List.drop_left]
      rw [hdrop] at hw
      have hs_mem : s ∈ (EX_set (2 * P.r) : Set (List AB)) := by
        by_contra hnot
        simp [hnot] at hw
      have hs_len := hEX_len s hs_mem
      have hw_len : w.length = (hWord P).length + s.length := by
        rw [← hs, List.length_append]
      rw [hw_len, hWord_length]
      omega
    · exact absurd rfl hw

theorem P0_fps_bCount_one_bound (P : BinaryParams) {w : List AB}
    (hb : bCount w = 1) (hw : (P0_fps P).coeff w ≠ 0) :
    ∃ i t : ℕ, w = List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a ∧
      t ≤ 2 * P.r - 1 := by
  obtain ⟨i, t, u, hu, rfl⟩ := exists_bCore_decomp (by omega : 1 ≤ bCount w)
  have hb_u : bCount u = 1 := by simpa using hb
  have hu_eq : u = [AB.b] := by
    rcases List.exists_cons_of_ne_nil hu.ne_nil with ⟨c, v, hcv⟩
    have hc : c = AB.b := Option.some.inj (by simpa [hcv] using hu.1)
    subst hc
    have hv0 : bCount v = 0 := by
      have : bCount (AB.b :: v) = bCount v + 1 := bCount_cons_b v
      rw [hcv] at hb_u
      omega
    cases v with
    | nil => exact hcv
    | cons d v' =>
      exfalso
      have hlast : (AB.b :: d :: v').getLast? = some AB.b := by
        simpa [hcv] using hu.2
      rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil d v')] at hlast
      have hmem : AB.b ∈ d :: v' := List.mem_of_getLast? hlast
      have hpos : 0 < (d :: v').count AB.b := List.count_pos_iff.mpr hmem
      change (d :: v').count AB.b = 0 at hv0
      omega
  subst hu_eq
  rw [P0_fps_coeff_bCount_one] at hw
  split_ifs at hw with hcond
  · refine ⟨i, t, rfl, ?_⟩
    rcases hcond with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
  · exact absurd rfl hw

/-! ## Section 2: `evalB` (`b`-Slice Generating Polynomial) and Slice Comparison -/

/-- Generating polynomial in `ℤ[Y]` summing `F.coeff w * Y^(bCount w)` over `supp F`. -/
noncomputable def evalB {F : FPS AB ℤ} (hF : F.IsPoly) : Polynomial ℤ :=
  ∑ w ∈ FPS.suppFinset hF, Polynomial.C (F.coeff w) * Polynomial.X ^ bCount w

theorem evalB_coeff_eq_sum_subset {F : FPS AB ℤ} (hF : F.IsPoly) {S : Finset (List AB)}
    (hS : FPS.suppFinset hF ⊆ S) (j : ℕ) :
    (evalB hF).coeff j = ∑ w ∈ S, if bCount w = j then F.coeff w else 0 := by
  rw [evalB, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  have h1 : ∀ w ∈ FPS.suppFinset hF,
      (if j = bCount w then F.coeff w else 0) = (if bCount w = j then F.coeff w else 0) := by
    intro w _
    simp only [eq_comm]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset hS fun w _ hw_nmem => ?_
  have hw0 : F.coeff w = 0 := by
    by_contra hne
    exact hw_nmem ((FPS.mem_suppFinset hF).mpr hne)
  simp [hw0]

theorem evalB_coeff_eq_sum {F : FPS AB ℤ} (hF : F.IsPoly) (j : ℕ) :
    (evalB hF).coeff j = ∑ w ∈ FPS.suppFinset hF, if bCount w = j then F.coeff w else 0 :=
  evalB_coeff_eq_sum_subset hF Finset.Subset.rfl j

theorem evalB_congr {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) (h : F = G) :
    evalB hF = evalB hG := by
  subst h
  rfl

theorem evalB_one : evalB (FPS.isPoly_one (A := AB) (R := ℤ)) = 1 := by
  ext j
  rw [evalB_coeff_eq_sum_subset (FPS.isPoly_one (A := AB) (R := ℤ))
    (S := {[]}) (fun w hw => by
      rw [FPS.mem_suppFinset] at hw
      cases w with
      | nil => simp
      | cons c u => simp at hw) j]
  rw [Finset.sum_singleton, bCount_nil]
  cases j with
  | zero => simp
  | succ j' => simp [Polynomial.coeff_one]

theorem evalB_alpha :
    evalB (FPS.isPoly_alpha (A := AB) (R := ℤ)) = 1 + Polynomial.X := by
  ext j
  rw [evalB_coeff_eq_sum_subset (FPS.isPoly_alpha (A := AB) (R := ℤ))
    (S := {[AB.a], [AB.b]}) (fun w hw => by
      rw [FPS.mem_suppFinset] at hw
      rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
      · simp at hw
      · cases c <;> simp
      · simp at hw) j]
  rw [Finset.sum_pair (by decide : ([AB.a] : List AB) ≠ [AB.b])]
  rw [bCount_singleton_a, bCount_singleton_b, FPS.alpha_coeff_singleton, FPS.alpha_coeff_singleton]
  rcases j with _ | _ | j'
  · simp
  · simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_one, Polynomial.coeff_X]

theorem evalB_sub {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    evalB (hF.sub hG) = evalB hF - evalB hG := by
  ext j
  have hS_F : FPS.suppFinset hF ⊆ FPS.suppFinset hF ∪ FPS.suppFinset hG ∪ FPS.suppFinset (hF.sub hG) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hS_G : FPS.suppFinset hG ⊆ FPS.suppFinset hF ∪ FPS.suppFinset hG ∪ FPS.suppFinset (hF.sub hG) :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hS_FG : FPS.suppFinset (hF.sub hG) ⊆
      FPS.suppFinset hF ∪ FPS.suppFinset hG ∪ FPS.suppFinset (hF.sub hG) :=
    Finset.subset_union_right
  rw [Polynomial.coeff_sub, evalB_coeff_eq_sum_subset (hF.sub hG) hS_FG j,
    evalB_coeff_eq_sum_subset hF hS_F j, evalB_coeff_eq_sum_subset hG hS_G j,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hb : bCount w = j <;> simp [hb]

theorem evalB_mul {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    evalB (hF.mul hG) = evalB hF * evalB hG := by
  have hFG_sub : FPS.suppFinset (hF.mul hG) ⊆
      (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).image (fun p => p.1 ++ p.2) := by
    intro w hw
    rw [FPS.mem_suppFinset, mul_coeff] at hw
    have hex : ∃ i : Fin (w.length + 1), F.coeff (w.take i) * G.coeff (w.drop i) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (Finset.sum_eq_zero fun i _ => hall i)
    rcases hex with ⟨i, hi⟩
    have hFi : w.take i ∈ FPS.suppFinset hF := (FPS.mem_suppFinset hF).mpr (left_ne_zero_of_mul hi)
    have hGi : w.drop i ∈ FPS.suppFinset hG := (FPS.mem_suppFinset hG).mpr (right_ne_zero_of_mul hi)
    exact Finset.mem_image.mpr ⟨(w.take i, w.drop i), Finset.mem_product.mpr ⟨hFi, hGi⟩,
      List.take_append_drop i w⟩
  rw [evalB, evalB, evalB, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrhs : (∑ u ∈ FPS.suppFinset hF, ∑ v ∈ FPS.suppFinset hG,
      Polynomial.C (F.coeff u) * Polynomial.X ^ bCount u *
        (Polynomial.C (G.coeff v) * Polynomial.X ^ bCount v)) =
      ∑ p ∈ FPS.suppFinset hF ×ˢ FPS.suppFinset hG,
        Polynomial.C (F.coeff p.1 * G.coeff p.2) * Polynomial.X ^ bCount (p.1 ++ p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [bCount_append, pow_add, map_mul]
    ring
  rw [hrhs]
  let S := (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).image (fun p : List AB × List AB => p.1 ++ p.2)
  have hL : (∑ w ∈ FPS.suppFinset (hF.mul hG),
      Polynomial.C ((F * G).coeff w) * Polynomial.X ^ bCount w) =
      ∑ w ∈ S, Polynomial.C ((F * G).coeff w) * Polynomial.X ^ bCount w := by
    refine Finset.sum_subset hFG_sub fun w _ hw => ?_
    have hw0 : (F * G).coeff w = 0 := by
      by_contra hne
      exact hw ((FPS.mem_suppFinset (hF.mul hG)).mpr hne)
    simp [hw0]
  rw [hL, ← Finset.sum_fiberwise_of_maps_to (s := FPS.suppFinset hF ×ˢ FPS.suppFinset hG)
    (t := S) (g := fun p : List AB × List AB => p.1 ++ p.2)
    (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hsum_coeff : (F * G).coeff w =
      ∑ p ∈ (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).filter (fun p => p.1 ++ p.2 = w),
        F.coeff p.1 * G.coeff p.2 := by
    rw [mul_coeff]
    have hsplit : (Finset.univ : Finset (Fin (w.length + 1))).sum
        (fun i => F.coeff (w.take i) * G.coeff (w.drop i)) =
        ∑ p ∈ (Finset.univ : Finset (Fin (w.length + 1))).image
            (fun i : Fin (w.length + 1) => (w.take i.val, w.drop i.val)),
          F.coeff p.1 * G.coeff p.2 := by
      rw [Finset.sum_image]
      intro i₁ _ i₂ _ heq
      have hlen := congrArg (fun p : List AB × List AB => p.1.length) heq
      simp only [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp i₁.isLt),
        Nat.min_eq_left (Nat.lt_succ_iff.mp i₂.isLt)] at hlen
      exact Fin.ext hlen
    rw [hsplit]
    have himg_eq : ∀ p : List AB × List AB,
        p ∈ (Finset.univ : Finset (Fin (w.length + 1))).image
            (fun i : Fin (w.length + 1) => (w.take i.val, w.drop i.val)) ↔
          p.1 ++ p.2 = w := by
      intro p
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact List.take_append_drop i w
      · intro hp
        have hlen : p.1.length ≤ w.length := by
          rw [← hp, List.length_append]
          omega
        refine Finset.mem_image.mpr
          ⟨(⟨p.1.length, Nat.lt_succ_of_le hlen⟩ : Fin (w.length + 1)), Finset.mem_univ _, ?_⟩
        ext1
        · dsimp only
          have : w = p.1 ++ p.2 := hp.symm
          conv_lhs => rw [this]
          simp
        · dsimp only
          have : w = p.1 ++ p.2 := hp.symm
          conv_lhs => rw [this]
          simp
    let U := (Finset.univ : Finset (Fin (w.length + 1))).image
      (fun i : Fin (w.length + 1) => (w.take i.val, w.drop i.val))
    let V := (FPS.suppFinset hF ×ˢ FPS.suppFinset hG).filter (fun p => p.1 ++ p.2 = w)
    have hUV : U ∩ V = V := by
      rw [Finset.inter_eq_right]
      intro p hp
      exact (himg_eq p).mpr (Finset.mem_filter.mp hp).2
    calc
      ∑ p ∈ U, F.coeff p.1 * G.coeff p.2
          = ∑ p ∈ U ∩ V, F.coeff p.1 * G.coeff p.2 := by
        symm
        refine Finset.sum_subset (Finset.inter_subset_left) fun p hpU hpUV => ?_
        have hpV : p ∉ V := fun hp => hpUV (Finset.mem_inter.mpr ⟨hpU, hp⟩)
        have hcat : p.1 ++ p.2 = w := (himg_eq p).mp hpU
        simp only [V, Finset.mem_filter, Finset.mem_product, FPS.mem_suppFinset, hcat, and_true,
          not_and_or, not_not] at hpV
        rcases hpV with hF0 | hG0
        · rw [hF0, zero_mul]
        · rw [hG0, mul_zero]
      _ = ∑ p ∈ V, F.coeff p.1 * G.coeff p.2 := by rw [hUV]
  rw [hsum_coeff, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.mp hp).2]

theorem evalB_char_coeff (S : Finset (List AB)) (j : ℕ) :
    (evalB (FPS.isPoly_char_of_finite S.finite_toSet (A := AB) (R := ℤ))).coeff j =
      ((S.filter (fun w => bCount w = j)).card : ℤ) := by
  have hsub : FPS.suppFinset (FPS.isPoly_char_of_finite S.finite_toSet (A := AB) (R := ℤ)) ⊆ S := by
    intro w hw
    rw [FPS.mem_suppFinset] at hw
    by_contra hnot
    exact hw (FPS.char_coeff_not_mem hnot)
  rw [evalB_coeff_eq_sum_subset _ hsub j, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases hb : bCount w = j <;> simp [hb, hw]

theorem delWords_bCount_ge {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    {w : List AB} (hw : w ∈ delWords P d e) : P.r ≤ bCount w := by
  have hr2 : 2 ≤ P.r := by have := P.hr; omega
  simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with ⟨v, rfl | rfl⟩ | ⟨i, j, _, rfl | rfl⟩
  · rw [bCount_tokenPool_eq hr2 (hd_pool v)]
  · rw [bCount_append, bCount_tokenPool_eq hr2 (hd_pool v)]
    omega
  · rw [bCount_append, bCount_tokenPool_eq hr2 (he_pool i), bCount_replicate_a]
    omega
  · rw [bCount_append, bCount_append, bCount_tokenPool_eq hr2 (he_pool i), bCount_replicate_a]
    omega

theorem G_set_mem_C_of_bCount_lt {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)} (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    {w : List AB} (hb : bCount w < P.r) (hwG : w ∈ G_set P) : w ∈ C := by
  apply hD_sub
  rw [Finset.mem_coe, D_bin, Finset.mem_union]
  left
  refine Finset.mem_sdiff.mpr ⟨hwG, fun hdel => ?_⟩
  have hge := delWords_bCount_ge assign.hd_pool assign.he_pool hdel
  omega

theorem bSlice_C_eq_G_of_lower_eq {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)} (hCfin : C.Finite)
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j < P.r)
    (hlower : ∀ w : List AB, bCount w < j →
      PF.coeff w = (P0_fps P).coeff w ∧ QF.coeff w = (Q0_fps P).coeff w) :
    ∀ w : List AB, bCount w = j → (w ∈ C ↔ w ∈ G_set P) := by
  have hC_poly : (FPS.char C : FPS AB ℤ).IsPoly := FPS.isPoly_char_of_finite hCfin
  have hG_poly : (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ).IsPoly :=
    FPS.isPoly_char_of_finite (G_set P).finite_toSet
  have hA1 : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
  have hC_eval : evalB hC_poly - 1 = evalB hPF * Polynomial.X * evalB hQF := by
    have h1 := evalB_congr (hC_poly.sub FPS.isPoly_one) ((hPF.mul hA1).mul hQF) hfac
    rw [evalB_sub hC_poly FPS.isPoly_one, evalB_one, evalB_mul (hPF.mul hA1) hQF,
      evalB_mul hPF hA1, evalB_sub FPS.isPoly_alpha FPS.isPoly_one, evalB_alpha, evalB_one] at h1
    simpa [add_sub_cancel_left] using h1
  have hG_eval : evalB hG_poly - 1 =
      evalB (P0_fps_isPoly P) * Polynomial.X * evalB (Q0_fps_isPoly P) := by
    have h1 := evalB_congr (hG_poly.sub FPS.isPoly_one)
      (((P0_fps_isPoly P).mul hA1).mul (Q0_fps_isPoly P)) (G_set_factorization P)
    rw [evalB_sub hG_poly FPS.isPoly_one, evalB_one,
      evalB_mul ((P0_fps_isPoly P).mul hA1) (Q0_fps_isPoly P),
      evalB_mul (P0_fps_isPoly P) hA1, evalB_sub FPS.isPoly_alpha FPS.isPoly_one,
      evalB_alpha, evalB_one] at h1
    simpa [add_sub_cancel_left] using h1
  have heval_P_eq : ∀ s < j, (evalB hPF).coeff s = (evalB (P0_fps_isPoly P)).coeff s := by
    intro s hs
    rw [evalB_coeff_eq_sum_subset hPF Finset.subset_union_left s,
      evalB_coeff_eq_sum_subset (P0_fps_isPoly P) Finset.subset_union_right s]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hbw : bCount w = s
    · rw [ite_eq_left hbw, ite_eq_left hbw, (hlower w (by omega)).1]
    · simp [hbw]
  have heval_Q_eq : ∀ s < j, (evalB hQF).coeff s = (evalB (Q0_fps_isPoly P)).coeff s := by
    intro s hs
    rw [evalB_coeff_eq_sum_subset hQF Finset.subset_union_left s,
      evalB_coeff_eq_sum_subset (Q0_fps_isPoly P) Finset.subset_union_right s]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hbw : bCount w = s
    · rw [ite_eq_left hbw, ite_eq_left hbw, (hlower w (by omega)).2]
    · simp [hbw]
  have hj_coeff : (evalB hC_poly).coeff j = (evalB hG_poly).coeff j := by
    have h1j : (1 : Polynomial ℤ).coeff j = 0 := by
      cases j with
      | zero => omega
      | succ _ => simp [Polynomial.coeff_one]
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff j) hC_eval
    have hg := congrArg (fun f : Polynomial ℤ => f.coeff j) hG_eval
    rw [Polynomial.coeff_sub, h1j, sub_zero] at hc hg
    have hmul_j : ∀ F Q : Polynomial ℤ,
        (F * Polynomial.X * Q).coeff j =
          ∑ p ∈ Finset.antidiagonal (j - 1), F.coeff p.1 * Q.coeff p.2 := by
      intro F Q
      rw [mul_assoc, Polynomial.coeff_mul]
      have hL := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => F.coeff a * (Polynomial.X * Q).coeff b) j
      have hR := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => F.coeff a * Q.coeff b) (j - 1)
      rw [hL, hR]
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj_eq, Finset.sum_range_succ]
      have hlast : F.coeff (j - 1 + 1) * (Polynomial.X * Q).coeff 0 = 0 := by simp
      rw [Nat.sub_self, hlast, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ j - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : j - 1 + 1 - a = (j - 1 - a) + 1 := by omega
      rw [hsub, Polynomial.coeff_X_mul]
    rw [hmul_j] at hc hg
    rw [hc, hg]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp12 : p.1 + p.2 = j - 1 := Finset.mem_antidiagonal.mp hp
    rw [heval_P_eq p.1 (by omega), heval_Q_eq p.2 (by omega)]
  let C_fin := hCfin.toFinset
  have hC_char_eq : (FPS.char C : FPS AB ℤ) = FPS.char (C_fin : Set (List AB)) := by
    ext w
    classical
    simp [C_fin, FPS.char_coeff]
  have hj_card : (C_fin.filter (fun w => bCount w = j)).card =
      ((G_set P).filter (fun w => bCount w = j)).card := by
    have h1 := evalB_congr hC_poly (FPS.isPoly_char_of_finite C_fin.finite_toSet) hC_char_eq
    have h2 := congrArg (fun f : Polynomial ℤ => f.coeff j) h1
    rw [hj_coeff, evalB_char_coeff, evalB_char_coeff] at h2
    omega
  have hsub : (G_set P).filter (fun w => bCount w = j) ⊆ C_fin.filter (fun w => bCount w = j) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨hCfin.mem_toFinset.mpr (G_set_mem_C_of_bCount_lt hD_sub (by rw [hw.2]; exact hjr) hw.1),
      hw.2⟩
  have hset_eq : (G_set P).filter (fun w => bCount w = j) = C_fin.filter (fun w => bCount w = j) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hj_card)
  intro w hbw
  have hmem := congrArg (fun s : Finset (List AB) => w ∈ s) hset_eq
  simp only [Finset.mem_filter, hbw, and_true] at hmem
  rw [← hCfin.mem_toFinset]
  exact hmem.symm.to_iff

/-! ## Section 3: `sliceBPoly` (`ℤ[x, y]`), `totalDeg`, and the Gauge Lemma -/

/-- Bivariate slice polynomial in `ℤ[x, y] ≃ Polynomial (Polynomial ℤ)` for a fixed `b`-core `u`:
coefficient of `X^i` inside `.coeff t` is `F.coeff (a^i ++ u ++ a^t)`. -/
noncomputable def sliceBPoly {F : FPS AB ℤ} (_hF : F.IsPoly) (u : List AB) :
    Polynomial (Polynomial ℤ) :=
  ∑ t ∈ Finset.range (F.deg + 1),
    Polynomial.C (∑ i ∈ Finset.range (F.deg + 1),
      Polynomial.C (F.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a)) *
        Polynomial.X ^ i) * Polynomial.X ^ t

theorem sliceBPoly_coeff {F : FPS AB ℤ} (hF : F.IsPoly) (u : List AB) (t : ℕ) :
    (sliceBPoly hF u).coeff t =
      if t ≤ F.deg then
        ∑ i ∈ Finset.range (F.deg + 1),
          Polynomial.C (F.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a)) *
            Polynomial.X ^ i
      else 0 := by
  rw [sliceBPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases ht : t ≤ F.deg
  · rw [ite_eq_left ht, Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      rw [ite_eq_right (Ne.symm hs)]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hmem
  · rw [ite_eq_right ht, Finset.sum_eq_zero]
    intro s hs
    rw [Finset.mem_range] at hs
    rw [ite_eq_right (by omega)]

theorem sliceBPoly_coeff_coeff {F : FPS AB ℤ} (hF : F.IsPoly) (u : List AB) (i t : ℕ) :
    ((sliceBPoly hF u).coeff t).coeff i =
      F.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) := by
  rw [sliceBPoly_coeff]
  split_ifs with ht
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i ≤ F.deg
    · rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs
        rw [ite_eq_right (Ne.symm hs)]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
    · have hdeg : F.deg < (List.replicate i AB.a ++ u ++ List.replicate t AB.a).length := by
        simp only [List.length_append, List.length_replicate]
        omega
      rw [FPS.coeff_eq_zero_of_deg_lt hF hdeg, Finset.sum_eq_zero]
      intro s hs
      rw [Finset.mem_range] at hs
      rw [ite_eq_right (by omega)]
  · have hdeg : F.deg < (List.replicate i AB.a ++ u ++ List.replicate t AB.a).length := by
      simp only [List.length_append, List.length_replicate]
      omega
    rw [FPS.coeff_eq_zero_of_deg_lt hF hdeg]
    simp

theorem sliceBPoly_ext_iff {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) (u : List AB) :
    sliceBPoly hF u = sliceBPoly hG u ↔
      ∀ i t : ℕ, F.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) =
        G.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) := by
  constructor
  · intro h i t
    have hc := congrArg (fun p : Polynomial (Polynomial ℤ) => (p.coeff t).coeff i) h
    rwa [sliceBPoly_coeff_coeff, sliceBPoly_coeff_coeff] at hc
  · intro h
    ext t i
    rw [sliceBPoly_coeff_coeff, sliceBPoly_coeff_coeff]
    exact h i t

theorem sliceBPoly_eq_zero_iff {F : FPS AB ℤ} (hF : F.IsPoly) (u : List AB) :
    sliceBPoly hF u = 0 ↔
      ∀ i t : ℕ, F.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) = 0 := by
  constructor
  · intro h i t
    have hc := congrArg (fun p : Polynomial (Polynomial ℤ) => (p.coeff t).coeff i) h
    rw [sliceBPoly_coeff_coeff] at hc
    simpa using hc
  · intro h
    ext t i
    rw [sliceBPoly_coeff_coeff]
    simpa using h i t

theorem sliceBPoly_add {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) (u : List AB) :
    sliceBPoly (hF.add hG) u = sliceBPoly hF u + sliceBPoly hG u := by
  ext t i
  simp [sliceBPoly_coeff_coeff]

theorem sliceBPoly_sub {F G : FPS AB ℤ} (hF : F.IsPoly) (hG : G.IsPoly) (u : List AB) :
    sliceBPoly (hF.sub hG) u = sliceBPoly hF u - sliceBPoly hG u := by
  ext t i
  simp [sliceBPoly_coeff_coeff]

theorem sliceBPoly_C_X_sub_one_mul_coeff (A : Polynomial (Polynomial ℤ)) (i t : ℕ) :
    ((Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * A).coeff t).coeff i =
      (if 0 < i then (A.coeff t).coeff (i - 1) else 0) - (A.coeff t).coeff i := by
  rw [Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub]
  cases i with
  | zero => simp
  | succ i' => simp [Polynomial.coeff_X_mul]

theorem sliceBPoly_C_one_sub_X_mul_coeff (A : Polynomial (Polynomial ℤ)) (i t : ℕ) :
    ((Polynomial.C (1 - Polynomial.X : Polynomial ℤ) * A).coeff t).coeff i =
      (A.coeff t).coeff i - (if 0 < i then (A.coeff t).coeff (i - 1) else 0) := by
  rw [Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub]
  cases i with
  | zero => simp
  | succ i' => simp [Polynomial.coeff_X_mul]

theorem sliceBPoly_mul_X_pow_sub_one_coeff (A : Polynomial (Polynomial ℤ)) (p i t : ℕ) :
    ((A * (Polynomial.X ^ p - 1)).coeff t).coeff i =
      (if p ≤ t then (A.coeff (t - p)).coeff i else 0) - (A.coeff t).coeff i := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_sub]
  have h1 : (A * Polynomial.X ^ p).coeff t = if p ≤ t then A.coeff (t - p) else 0 := by
    by_cases hp : p ≤ t
    · rw [ite_eq_left hp]
      have ht : t = (t - p) + p := (Nat.sub_add_cancel hp).symm
      conv_lhs => rw [ht]
      rw [Polynomial.coeff_mul_X_pow]
    · rw [ite_eq_right hp]
      rw [Polynomial.coeff_mul_X_pow']
      rw [ite_eq_right hp]
  rw [h1]
  split_ifs with hp
  · rfl
  · simp

theorem sliceBPoly_mul_geomPoly_Y_coeff (A : Polynomial (Polynomial ℤ)) (p i t : ℕ) :
    ((A * (geomPoly p).map Polynomial.C).coeff t).coeff i =
      ∑ r ∈ Finset.range p, if r ≤ t then (A.coeff (t - r)).coeff i else 0 := by
  rw [geomPoly, Polynomial.map_sum, Finset.mul_sum, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.map_pow, Polynomial.map_X]
  by_cases hr : r ≤ t
  · rw [ite_eq_left hr]
    have ht : t = (t - r) + r := (Nat.sub_add_cancel hr).symm
    conv_lhs => rw [ht]
    rw [Polynomial.coeff_mul_X_pow]
  · rw [ite_eq_right hr, Polynomial.coeff_mul_X_pow', ite_eq_right hr, Polynomial.coeff_zero]

theorem sliceBPoly_C_geomPoly_mul_coeff (A : Polynomial (Polynomial ℤ)) (p i t : ℕ) :
    ((Polynomial.C (geomPoly p) * A).coeff t).coeff i =
      ∑ r ∈ Finset.range p, if r ≤ i then (A.coeff t).coeff (i - r) else 0 := by
  rw [Polynomial.coeff_C_mul, geomPoly, Finset.sum_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm (Polynomial.X ^ r)]
  by_cases hr : r ≤ i
  · rw [ite_eq_left hr]
    have hi : i = (i - r) + r := (Nat.sub_add_cancel hr).symm
    conv_lhs => rw [hi]
    rw [Polynomial.coeff_mul_X_pow]
  · rw [ite_eq_right hr, Polynomial.coeff_mul_X_pow', ite_eq_right hr]

/-- Total `(x, y)`-degree `max { i + t | (H.coeff t).coeff i ≠ 0 }` of `H ∈ ℤ[x, y]`. -/
noncomputable def totalDeg (H : Polynomial (Polynomial ℤ)) : ℕ :=
  (H.support).sup fun t =>
    ((H.coeff t).support).sup fun i => i + t

theorem totalDeg_zero : totalDeg 0 = 0 := by
  simp [totalDeg]

theorem le_totalDeg_of_coeff_ne_zero {H : Polynomial (Polynomial ℤ)} {i t : ℕ}
    (h : (H.coeff t).coeff i ≠ 0) : i + t ≤ totalDeg H := by
  have ht : t ∈ H.support := Polynomial.mem_support_iff.mpr fun h0 => by simp [h0] at h
  have hi : i ∈ (H.coeff t).support := Polynomial.mem_support_iff.mpr h
  calc
    i + t ≤ (H.coeff t).support.sup (fun i => i + t) := Finset.le_sup (f := fun i => i + t) hi
    _ ≤ totalDeg H := Finset.le_sup (f := fun t => (H.coeff t).support.sup (fun i => i + t)) ht

theorem coeff_eq_zero_of_totalDeg_lt {H : Polynomial (Polynomial ℤ)} {i t : ℕ}
    (hlt : totalDeg H < i + t) : (H.coeff t).coeff i = 0 := by
  by_contra hne
  have hle := le_totalDeg_of_coeff_ne_zero hne
  omega

theorem exists_monomial_totalDeg {H : Polynomial (Polynomial ℤ)} (hH : H ≠ 0) :
    ∃ i t : ℕ, i + t = totalDeg H ∧ (H.coeff t).coeff i ≠ 0 := by
  have hsupp : H.support.Nonempty := Polynomial.support_nonempty.mpr hH
  obtain ⟨t, ht_mem, ht_sup⟩ := H.support.exists_mem_eq_sup hsupp
    (fun t => (H.coeff t).support.sup (fun i => i + t))
  have hct_ne : H.coeff t ≠ 0 := Polynomial.mem_support_iff.mp ht_mem
  have hct_supp : (H.coeff t).support.Nonempty := Polynomial.support_nonempty.mpr hct_ne
  obtain ⟨i, hi_mem, hi_sup⟩ := (H.coeff t).support.exists_mem_eq_sup hct_supp (fun i => i + t)
  refine ⟨i, t, ?_, Polynomial.mem_support_iff.mp hi_mem⟩
  rw [totalDeg, ht_sup, hi_sup]

theorem totalDeg_C_one_sub_X_mul_le (H : Polynomial (Polynomial ℤ)) :
    totalDeg (Polynomial.C (1 - Polynomial.X : Polynomial ℤ) * H) ≤ totalDeg H + 1 := by
  rw [totalDeg]
  refine Finset.sup_le fun t _ => Finset.sup_le fun i hi => ?_
  rw [Polynomial.mem_support_iff, sliceBPoly_C_one_sub_X_mul_coeff] at hi
  by_cases h1 : (H.coeff t).coeff i ≠ 0
  · have := le_totalDeg_of_coeff_ne_zero h1
    omega
  · have h2 : (if 0 < i then (H.coeff t).coeff (i - 1) else 0) ≠ 0 := by
      intro h0
      rw [not_not.mp h1, h0, sub_zero] at hi
      exact hi rfl
    split_ifs at h2 with hi_pos
    · have := le_totalDeg_of_coeff_ne_zero h2
      omega
    · exact absurd rfl h2

/-- Gauge splitting lemma in `Polynomial (Polynomial ℤ)`:
`A * (Y^p - 1) + C(X - 1) * B = 0` (`p ≥ 1`) implies `A = C(1 - X) * K` and `B = (Y^p - 1) * K`. -/
theorem gauge_split_of_mul_eq_zero {p : ℕ} (hp : 1 ≤ p)
    {A B : Polynomial (Polynomial ℤ)}
    (heq : A * (Polynomial.X ^ p - 1) + Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * B = 0) :
    ∃ K : Polynomial (Polynomial ℤ),
      A = Polynomial.C (1 - Polynomial.X : Polynomial ℤ) * K ∧
      B = (Polynomial.X ^ p - 1) * K := by
  have heval1 : A.map (Polynomial.evalRingHom (1 : ℤ)) * (Polynomial.X ^ p - 1) = 0 := by
    have hm := congrArg (Polynomial.map (Polynomial.evalRingHom (1 : ℤ))) heq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, Polynomial.map_zero] at hm
    have hev : (Polynomial.evalRingHom (1 : ℤ)) (Polynomial.X - 1) = 0 := by simp
    rw [hev, Polynomial.C_0, zero_mul, add_zero] at hm
    exact hm
  have hXp_ne : (Polynomial.X ^ p - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff p) h0
    have hp0 : p ≠ 0 := by omega
    simp [Polynomial.coeff_one, hp0] at hc
  have hA_map0 : A.map (Polynomial.evalRingHom (1 : ℤ)) = 0 :=
    (mul_eq_zero.mp heval1).resolve_right hXp_ne
  have hdvd : ∀ t : ℕ, (1 - Polynomial.X : Polynomial ℤ) ∣ A.coeff t := by
    intro t
    have hrt : (A.coeff t).IsRoot (1 : ℤ) := by
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff t) hA_map0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      simpa using hc
    rcases Polynomial.dvd_iff_isRoot.mpr hrt with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    rw [Polynomial.C_1] at hq
    calc
      A.coeff t = (Polynomial.X - 1) * q := hq
      _ = (1 - Polynomial.X) * (-q) := by ring
  choose k hk using hdvd
  let K : Polynomial (Polynomial ℤ) :=
    ∑ t ∈ Finset.range (A.natDegree + 1), Polynomial.C (k t) * Polynomial.X ^ t
  have hA_eq : A = Polynomial.C (1 - Polynomial.X : Polynomial ℤ) * K := by
    rw [A.as_sum_range' (A.natDegree + 1) (Nat.lt_succ_self _)]
    dsimp [K]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, hk t, map_mul, mul_assoc]
  have hX1_ne : (Polynomial.C (Polynomial.X - 1 : Polynomial ℤ)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial (Polynomial ℤ) => (f.coeff 0).coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  have hB_eq : B = (Polynomial.X ^ p - 1) * K := by
    rw [hA_eq] at heq
    have hneg : Polynomial.C (1 - Polynomial.X : Polynomial ℤ) =
        -Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) := by
      rw [← map_neg]
      congr 1
      ring
    rw [hneg] at heq
    have hfac : Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) *
        (B - (Polynomial.X ^ p - 1) * K) = 0 := by
      calc
        Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * (B - (Polynomial.X ^ p - 1) * K)
            = (-Polynomial.C (Polynomial.X - 1 : Polynomial ℤ)) * K * (Polynomial.X ^ p - 1) +
                Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * B := by ring
        _ = 0 := heq
    have hdiff0 := (mul_eq_zero.mp hfac).resolve_left hX1_ne
    exact sub_eq_zero.mp hdiff0
  exact ⟨K, hA_eq, hB_eq⟩

/-! ## Section 4: Degree Sum, Pure `a`-Layer, and Exact Factor Degrees -/

theorem isBCore_eq_singleton_b_of_bCount_one {u : List AB}
    (hu : IsBCore u) (hb : bCount u = 1) : u = [AB.b] := by
  rcases List.exists_cons_of_ne_nil hu.ne_nil with ⟨c, v, hcv⟩
  have hc : c = AB.b := Option.some.inj (by simpa [hcv] using hu.1)
  subst hc
  have hv0 : bCount v = 0 := by
    have : bCount (AB.b :: v) = bCount v + 1 := bCount_cons_b v
    rw [hcv] at hb
    omega
  cases v with
  | nil => exact hcv
  | cons d v' =>
    exfalso
    have hlast : (AB.b :: d :: v').getLast? = some AB.b := by
      simpa [hcv] using hu.2
    rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil d v')] at hlast
    have hmem : AB.b ∈ d :: v' := List.mem_of_getLast? hlast
    have hpos : 0 < (d :: v').count AB.b := List.count_pos_iff.mpr hmem
    change (d :: v').count AB.b = 0 at hv0
    omega

theorem isMaximalCode_and_finite_of_fac {C : Set (List AB)} {PF QF : FPS AB ℤ}
    (hPF : PF.IsPoly) (hQF : QF.IsPoly) (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    C.Finite ∧ IsMaximalCode C := by
  have hC0 : ([] : List AB) ∉ C := by
    intro hmem
    have hc := congrArg (fun F : FPS AB ℤ => F.coeff []) hfac
    rw [ReutenauerFactorization.sub_coeff, FPS.char_coeff_mem hmem,
      ReutenauerFactorization.one_coeff_nil, mul_coeff_nil, mul_coeff_nil, hPF0, hQF0,
      ReutenauerFactorization.sub_coeff, FPS.alpha_coeff_nil,
      ReutenauerFactorization.one_coeff_nil] at hc
    omega
  have heq_ws : wsSub (wsChar C) wsOne =
      wsMul PF.coeff (wsMul (wsSub (wsAlpha AB) wsOne) QF.coeff) := by
    have hcoeff := congrArg FPS.coeff hfac
    change wsSub (wsChar C) wsOne =
      wsMul (wsMul PF.coeff (wsSub (wsAlpha AB) wsOne)) QF.coeff at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  have hconv := reutenauer_converse_char hC0 hPF hQF heq_ws
  exact ⟨hconv.1, hconv.2.1⟩

/-- The required longest word `h z a^{p-1} z ∈ D_bin` of length `L = 2p + 3k - 1`. -/
def longestWord (P : BinaryParams) : List AB :=
  hWord P ++ zWord (2 * P.r) ++ List.replicate (P.p - 1) AB.a ++ zWord (2 * P.r)

theorem longestWord_length (P : BinaryParams) :
    (longestWord P).length = 2 * P.p + 3 * (2 * P.r) - 1 := by
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  have hp : 29 ≤ P.p := P.p_ge_29
  simp only [longestWord, List.length_append, hWord_length, zWord_length hr, List.length_replicate]
  omega

theorem longestWord_mem_D_bin (P : BinaryParams) {n m : ℕ}
    (assign : TokenAssignment P n m) (src dst : Fin m → Fin n) :
    longestWord P ∈ D_bin P assign.d assign.e src dst := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hrk : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hz_len : (zWord (2 * P.r)).length = 2 * P.r := zWord_length (by omega)
  have hh_len : (hWord P).length = P.p + 2 * P.r := hWord_length P
  let u := zWord (2 * P.r) ++ List.replicate (P.p - 1) AB.a ++ zWord (2 * P.r)
  have hu_x : u ∈ B0_xWords P :=
    mem_B0_xWords.mpr ⟨zWord (2 * P.r),
      Finset.mem_erase.mpr ⟨zWord_ne_a _, zWord_mem_X_set _⟩,
      P.p - 1, by omega, Or.inr rfl⟩
  have hu_nez : u ≠ zWord (2 * P.r) := by
    intro heq
    have hlen := congrArg List.length heq
    simp [u, hz_len] at hlen
    omega
  have huB : u ∈ B0_set P := mem_B0_set.mpr (Or.inr (Or.inr ⟨hu_x, hu_nez⟩))
  have hw_eq : longestWord P = hWord P ++ u := by
    simp [longestWord, u, List.append_assoc]
  have hwG : longestWord P ∈ G_set P :=
    hw_eq ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, huB, rfl⟩)
  have hw_len := longestWord_length P
  have hw_not_del : longestWord P ∉ delWords P assign.d assign.e := by
    intro hdel
    have hdel_len : (longestWord P).length ≤ P.p + 2 * (2 * P.r) + 2 := by
      simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hdel
      rcases hdel with ⟨v, hv | hv⟩ | ⟨i, j, hj, hi | hi⟩
      · rw [hv]; have := tokenPool_length_eq hr1 (assign.hd_pool v); omega
      · rw [hv]; have := tokenPool_length_eq hr1 (assign.hd_pool v); simp [hh_len, this]; omega
      · rw [hi]; have := tokenPool_length_eq hr1 (assign.he_pool i); simp [this]; omega
      · rw [hi]; have := tokenPool_length_eq hr1 (assign.he_pool i); simp [hh_len, this]; omega
    omega
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwG, hw_not_del⟩)

theorem deg_alpha_sub_one : FPS.deg (FPS.alpha AB - 1 : FPS AB ℤ) = 1 := by
  have hneg : (FPS.alpha AB - 1 : FPS AB ℤ) = -(1 - FPS.alpha AB) := by abel
  rw [hneg, FPS.deg_neg, FPS.deg_one_sub_alpha]

theorem alpha_sub_one_ne_zero : (FPS.alpha AB - 1 : FPS AB ℤ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun F : FPS AB ℤ => F.coeff []) h0
  simp at hc

theorem degree_sum_eq {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    PF.deg + QF.deg = 2 * P.p + 3 * (2 * P.r) - 2 := by
  have hPF_ne : PF ≠ 0 := fun h0 => by
    have := congrArg (fun F : FPS AB ℤ => F.coeff []) h0
    rw [hPF0, ReutenauerFactorization.zero_coeff] at this
    omega
  have hQF_ne : QF ≠ 0 := fun h0 => by
    have := congrArg (fun F : FPS AB ℤ => F.coeff []) h0
    rw [hQF0, ReutenauerFactorization.zero_coeff] at this
    omega
  have hA1_poly : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
  have hA1_ne : (FPS.alpha AB - 1 : FPS AB ℤ) ≠ 0 := alpha_sub_one_ne_zero
  have hPA1_ne : PF * (FPS.alpha AB - 1) ≠ 0 := FPS.mul_ne_zero hPF hA1_poly hPF_ne hA1_ne
  have hdeg_rhs : (PF * (FPS.alpha AB - 1) * QF).deg = PF.deg + 1 + QF.deg := by
    rw [FPS.deg_mul (hPF.mul hA1_poly) hQF hPA1_ne hQF_ne,
      FPS.deg_mul hPF hA1_poly hPF_ne hA1_ne, deg_alpha_sub_one]
  have ⟨hCfin, _⟩ := isMaximalCode_and_finite_of_fac hPF hQF hPF0 hQF0 hfac
  have hC_poly : (FPS.char C : FPS AB ℤ).IsPoly := FPS.isPoly_char_of_finite hCfin
  have hL_poly : (FPS.char C - 1 : FPS AB ℤ).IsPoly := hC_poly.sub FPS.isPoly_one
  have hdeg_lhs : (FPS.char C - 1 : FPS AB ℤ).deg = 2 * P.p + 3 * (2 * P.r) - 1 := by
    apply le_antisymm
    · refine FPS.deg_le_of_forall_coeff_eq_zero fun w hw => ?_
      have hw_ne : w ≠ [] := by
        intro hnil
        subst hnil
        simp at hw
      have hwC : w ∉ C := fun hmem => by
        have := hC_len w hmem
        omega
      simp [FPS.char_coeff_not_mem hwC, hw_ne]
    · have hw_mem : longestWord P ∈ C := hD_sub (longestWord_mem_D_bin P assign src dst)
      have hw_len : (longestWord P).length = 2 * P.p + 3 * (2 * P.r) - 1 := longestWord_length P
      have hp : 29 ≤ P.p := P.p_ge_29
      have hk : 8 ≤ 2 * P.r := P.k_ge_8
      have hw_ne : longestWord P ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hw_len
        omega
      have hcoeff_ne : (FPS.char C - 1 : FPS AB ℤ).coeff (longestWord P) ≠ 0 := by
        rw [ReutenauerFactorization.sub_coeff, FPS.char_coeff_mem hw_mem,
          ReutenauerFactorization.one_coeff, ite_eq_right hw_ne]
        omega
      have hmem_supp : longestWord P ∈ FPS.suppFinset hL_poly :=
        (FPS.mem_suppFinset hL_poly).mpr hcoeff_ne
      have hle := Finset.le_sup (f := List.length) hmem_supp
      rw [← hw_len]
      simpa [FPS.deg, dite_eq_left hL_poly] using hle
  have heq_deg := congrArg FPS.deg hfac
  rw [hdeg_lhs, hdeg_rhs] at heq_deg
  have hp : 29 ≤ P.p := P.p_ge_29
  have hk : 8 ≤ 2 * P.r := P.k_ge_8
  omega

theorem longestWord_top_split {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    PF.coeff ((longestWord P).take PF.deg) ≠ 0 ∧
      QF.coeff ((longestWord P).drop (PF.deg + 1)) ≠ 0 := by
  have hp : 29 ≤ P.p := P.p_ge_29
  have hk : 8 ≤ 2 * P.r := P.k_ge_8
  have hdeg_sum := degree_sum_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have hlen := longestWord_length P
  have hPF_le : PF.deg ≤ (longestWord P).length := by omega
  let u := (longestWord P).take PF.deg
  let c := ((longestWord P).drop PF.deg).take 1
  let v := (longestWord P).drop (PF.deg + 1)
  have hu_len : u.length = PF.deg := by simp [u, hPF_le]
  have hc_len : c.length = 1 := by
    simp only [c, List.length_take, List.length_drop]
    omega
  have hv_len : v.length = QF.deg := by
    simp only [v, List.length_drop]
    omega
  have hucv : u ++ c ++ v = longestWord P := by
    calc
      u ++ c ++ v = u ++ (c ++ v) := by rw [List.append_assoc]
      _ = (longestWord P).take PF.deg ++ (longestWord P).drop PF.deg := by
        congr 1
        have hd : (longestWord P).drop (PF.deg + 1) = ((longestWord P).drop PF.deg).drop 1 := by
          rw [List.drop_drop, Nat.add_comm]
        rw [show v = ((longestWord P).drop PF.deg).drop 1 from hd]
        exact List.take_append_drop 1 ((longestWord P).drop PF.deg)
      _ = longestWord P := List.take_append_drop PF.deg (longestWord P)
  have hPF_ne : PF ≠ 0 := fun h0 => by
    have := congrArg (fun F : FPS AB ℤ => F.coeff []) h0
    rw [hPF0, ReutenauerFactorization.zero_coeff] at this; omega
  have hA1_poly : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
  have hPA1_deg : (PF * (FPS.alpha AB - 1)).deg = PF.deg + 1 := by
    rw [FPS.deg_mul hPF hA1_poly hPF_ne alpha_sub_one_ne_zero, deg_alpha_sub_one]
  have huc_len : (u ++ c).length = (PF * (FPS.alpha AB - 1)).deg := by
    rw [List.length_append, hu_len, hc_len, hPA1_deg]
  have hcoeff : (FPS.char C - 1 : FPS AB ℤ).coeff (longestWord P) =
      PF.coeff u * (FPS.alpha AB - 1 : FPS AB ℤ).coeff c * QF.coeff v := by
    rw [hfac, ← hucv, FPS.mul_coeff_append_of_deg (hPF.mul hA1_poly) hQF huc_len hv_len,
      FPS.mul_coeff_append_of_deg hPF hA1_poly hu_len (hc_len.trans deg_alpha_sub_one.symm)]
  have hw_mem : longestWord P ∈ C := hD_sub (longestWord_mem_D_bin P assign src dst)
  have hw_ne : longestWord P ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen; omega
  have hlhs : (FPS.char C - 1 : FPS AB ℤ).coeff (longestWord P) = 1 := by
    rw [ReutenauerFactorization.sub_coeff, FPS.char_coeff_mem hw_mem,
      ReutenauerFactorization.one_coeff, ite_eq_right hw_ne]
    omega
  rw [hlhs] at hcoeff
  have hmul_ne : PF.coeff u * (FPS.alpha AB - 1 : FPS AB ℤ).coeff c * QF.coeff v ≠ 0 := by
    rw [← hcoeff]; omega
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hmul_ne), right_ne_zero_of_mul hmul_ne⟩

theorem replicate_p_mem_D_bin (P : BinaryParams) {n m : ℕ}
    (assign : TokenAssignment P n m) (src dst : Fin m → Fin n) :
    List.replicate P.p AB.a ∈ D_bin P assign.d assign.e src dst := by
  have hr : 4 ≤ P.r := P.hr
  have hB0 : List.replicate P.p AB.a ∈ B0_set P := mem_B0_set.mpr (Or.inl rfl)
  have hG : List.replicate P.p AB.a ∈ G_set P :=
    Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨replicate_p_ne_hWord P, hB0⟩)
  refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hG, fun hdel => ?_⟩)
  have hge := delWords_bCount_ge assign.hd_pool assign.he_pool hdel
  rw [bCount_replicate_a] at hge
  omega

theorem evalB_coeff_zero_eq_wsEvalUnivariate_eval_one {F : FPS AB ℤ} (hF : F.IsPoly) :
    (evalB hF).coeff 0 = (wsEvalUnivariate AB.a hF).eval 1 := by
  let S := FPS.suppFinset hF ∪
    (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a)
  rw [evalB_coeff_eq_sum_subset hF Finset.subset_union_left 0]
  have hsub_img : (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a) ⊆ S :=
    Finset.subset_union_right
  have hinj : Set.InjOn (fun i : ℕ => List.replicate i AB.a)
      ((Finset.range (F.deg + 1) : Finset ℕ) : Set ℕ) := by
    intro i₁ _ i₂ _ h
    have hlen := congrArg List.length h
    simpa using hlen
  have hS_eq : (∑ w ∈ S, if bCount w = 0 then F.coeff w else 0) =
      ∑ w ∈ (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a), F.coeff w := by
    calc
      (∑ w ∈ S, if bCount w = 0 then F.coeff w else 0)
          = ∑ w ∈ (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a),
              if bCount w = 0 then F.coeff w else 0 := by
            symm
            refine Finset.sum_subset hsub_img fun w hwS hw_not_img => ?_
            by_cases hb : bCount w = 0
            · rw [ite_eq_left hb]
              rw [bCount_eq_zero_iff] at hb
              by_cases hdeg : w.length ≤ F.deg
              · exfalso
                apply hw_not_img
                exact Finset.mem_image.mpr ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg), hb.symm⟩
              · exact FPS.coeff_eq_zero_of_deg_lt hF (by omega)
            · rw [ite_eq_right hb]
      _ = ∑ w ∈ (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a), F.coeff w := by
            refine Finset.sum_congr rfl fun w hw_img => ?_
            rcases Finset.mem_image.mp hw_img with ⟨i, _, rfl⟩
            rw [ite_eq_left (bCount_replicate_a i)]
  have hS_congr : (∑ w ∈ (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a),
      if bCount w = 0 then F.coeff w else 0) =
      ∑ w ∈ (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a), F.coeff w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    rw [ite_eq_left (bCount_replicate_a i)]
  have hsum_range : (∑ w ∈ (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a),
      F.coeff w) = ∑ i ∈ Finset.range (F.deg + 1), F.coeff (List.replicate i AB.a) := by
    rw [Finset.sum_image]
    intro i₁ hi₁ i₂ hi₂ h
    exact hinj hi₁ hi₂ h
  have hzero_ext : ∀ w ∈ S, w ∉ (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a) →
      (if bCount w = 0 then F.coeff w else 0) = 0 := by
    intro w _ hw_not
    split_ifs with hb
    · rw [bCount_eq_zero_iff] at hb
      by_cases hdeg : w.length ≤ F.deg
      · exact absurd (Finset.mem_image.mpr ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg),
          hb.symm⟩) hw_not
      · exact FPS.coeff_eq_zero_of_deg_lt hF (by omega)
    · rfl
  have hsplit : (∑ w ∈ S, if bCount w = 0 then F.coeff w else 0) =
      ∑ w ∈ (Finset.range (F.deg + 1)).image (fun i => List.replicate i AB.a),
        if bCount w = 0 then F.coeff w else 0 :=
    (Finset.sum_subset hsub_img hzero_ext).symm
  rw [hsplit, hS_congr, hsum_range, wsEvalUnivariate, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem G_set_bCount_one_iff (P : BinaryParams) (i t : ℕ) :
    List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a ∈ G_set P ↔
      (i = 0 ∧ 2 * P.r ≤ t ∧ t < P.p + 2 * P.r - 1) ∨
        (i = P.p ∧ t = P.p + 2 * P.r - 1) := by
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  have hp : 29 ≤ P.p := P.p_ge_29
  let w := List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a
  change w ∈ G_set P ↔ _
  rw [G_set, Finset.mem_union]
  constructor
  · rintro (hw1 | hw2)
    · have hwB := (Finset.mem_erase.mp hw1).2
      have hw_neh := (Finset.mem_erase.mp hw1).1
      rcases mem_B0_set.mp hwB with hpa | hh | ⟨hx, hw_nez⟩
      · have hb := congrArg bCount hpa
        simp [w, bCount, List.count_replicate] at hb
      · exact absurd hh hw_neh
      · rcases mem_B0_xWords.mp hx with ⟨x, hxX, j, hj, hx_eq | hx_eq⟩
        · have hx_b : bCount x = 1 := by
            have hb := congrArg bCount hx_eq
            simp [w, bCount, List.count_replicate] at hb
            exact hb.symm
          have hx_mem := (Finset.mem_erase.mp hxX).2
          rcases mem_X_set.mp hx_mem with rfl | ⟨v, hv, rfl⟩
          · simp at hx_b
          · have hv0 : bCount v = 0 := by
              have : bCount (AB.b :: v) = bCount v + 1 := bCount_cons_b v
              omega
            rw [bCount_eq_zero_iff] at hv0
            have hv_eq : v = List.replicate (2 * P.r - 1) AB.a := by
              rw [hv0, hv]
            have hx_z : AB.b :: v = zWord (2 * P.r) := by
              rw [hv_eq]; rfl
            have hj0 : j ≠ 0 := by
              intro h0
              subst h0
              apply hw_nez
              simpa [hx_z] using hx_eq
            have hw' : List.replicate 0 AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1 + j) AB.a =
                List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a := by
              calc
                List.replicate 0 AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1 + j) AB.a
                    = AB.b :: v ++ List.replicate j AB.a := by
                  rw [hv_eq, List.replicate_add]
                  simp
                _ = w := hx_eq.symm
                _ = List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a := rfl
            have hc := bCore_decomp_unique IsBCore.singleton_b IsBCore.singleton_b hw'
            left
            refine ⟨hc.1.symm, by omega, by omega⟩
        · exfalso
          have hb := congrArg bCount hx_eq
          have hx_mem := (Finset.mem_erase.mp hxX).2
          have hx_ne := (Finset.mem_erase.mp hxX).1
          rcases mem_X_set.mp hx_mem with rfl | ⟨v, _, rfl⟩
          · exact hx_ne rfl
          · have h1 : bCount w = 1 := by simp [w, bCount, List.count_replicate]
            have h2 : 2 ≤ bCount (AB.b :: v ++ List.replicate j AB.a ++ zWord (2 * P.r)) := by
              rw [bCount_append, bCount_append, bCount_cons_b, bCount_zWord hr]
              omega
            rw [hx_eq] at h1
            omega
    · simp only [Finset.mem_image] at hw2
      rcases hw2 with ⟨u, huB, huw⟩
      have hb := congrArg bCount huw
      rw [bCount_append, bCount_hWord] at hb
      have hbw : bCount w = 1 := by simp [w, bCount, List.count_replicate]
      rw [hbw] at hb
      have hu0 : bCount u = 0 := by omega
      have hu_eq : u = List.replicate P.p AB.a := by
        rcases mem_B0_set.mp huB with rfl | rfl | ⟨hx, _⟩
        · rfl
        · rw [bCount_hWord] at hu0; omega
        · obtain ⟨v, rfl⟩ := B0_xWords_head_b hx
          simp [bCount_cons_b] at hu0
      subst hu_eq
      have huw' : List.replicate P.p AB.a ++ [AB.b] ++
          List.replicate (2 * P.r - 1 + P.p) AB.a =
          List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a := by
        calc
          List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1 + P.p) AB.a
              = hWord P ++ List.replicate P.p AB.a := by
            simp only [hWord, zWord, List.append_assoc, List.cons_append,
              List.append_cancel_left_eq, List.cons.injEq, true_and]
            rw [List.replicate_add]
            simp
          _ = w := huw
          _ = List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a := rfl
      have hc := bCore_decomp_unique IsBCore.singleton_b IsBCore.singleton_b huw'
      right
      exact ⟨hc.1.symm, by rw [← hc.2.2]; omega⟩
  · rintro (⟨rfl, ht1, ht2⟩ | ⟨rfl, rfl⟩)
    · left
      have hj_lt : t - (2 * P.r - 1) < P.p := by omega
      have hj_pos : 1 ≤ t - (2 * P.r - 1) := by omega
      have hw_eq : w = zWord (2 * P.r) ++ List.replicate (t - (2 * P.r - 1)) AB.a := by
        simp only [w, zWord, List.replicate_zero, List.nil_append,
          List.append_assoc, List.cons_append, List.cons.injEq, true_and]
        rw [← List.replicate_add]
        congr 1
        omega
      have hw_x : w ∈ B0_xWords P := by
        rw [hw_eq]
        exact mem_B0_xWords.mpr ⟨zWord (2 * P.r),
          Finset.mem_erase.mpr ⟨zWord_ne_a _, zWord_mem_X_set _⟩,
          t - (2 * P.r - 1), hj_lt, Or.inl rfl⟩
      have hw_nez : w ≠ zWord (2 * P.r) := by
        intro h
        have hlen := congrArg List.length h
        simp [w, zWord_length hr] at hlen
        omega
      have hwB : w ∈ B0_set P := mem_B0_set.mpr (Or.inr (Or.inr ⟨hw_x, hw_nez⟩))
      have hw_neh : w ≠ hWord P := by
        intro h
        have hget := congrArg List.head? h
        have hw0 : w.head? = some AB.b := by simp [w]
        have hh0 : (hWord P).head? = some AB.a := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
          simp [hWord, hm, List.replicate_succ]
        rw [hw0, hh0] at hget
        cases hget
      exact Finset.mem_erase.mpr ⟨hw_neh, hwB⟩
    · right
      refine Finset.mem_image.mpr ⟨List.replicate P.p AB.a, mem_B0_set.mpr (Or.inl rfl), ?_⟩
      simp only [w, hWord, zWord, List.append_assoc, List.append_cancel_left_eq,
        List.cons_append, List.cons.injEq, true_and]
      rw [← List.replicate_add]
      congr 1
      omega

theorem alpha_sub_one_eq :
    (FPS.alpha AB - 1 : FPS AB ℤ) =
      (FPS.single [AB.a] 1 - 1) + FPS.single [AB.b] 1 := by
  ext w
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · cases c <;> simp
  · simp

theorem sliceBPoly_fac_bCount_one {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly) :
    let hA1 : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
    let Pa := wsEvalUnivariate AB.a hPF
    let Qa := wsEvalUnivariate AB.a hQF
    sliceBPoly ((hPF.mul hA1).mul hQF) [AB.b] =
      Polynomial.C Pa * Qa.map Polynomial.C +
      Polynomial.C (Pa * (Polynomial.X - 1)) * sliceBPoly hQF [AB.b] +
      sliceBPoly hPF [AB.b] * ((Polynomial.X - 1) * Qa).map Polynomial.C := by
  intro hA1 Pa Qa
  ext t i
  let w := List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a
  have hw_len : w.length = i + 1 + t := by simp [w]; omega
  rw [sliceBPoly_coeff_coeff]
  change (PF * (FPS.alpha AB - 1) * QF).coeff w = _
  rw [alpha_sub_one_eq, mul_add, add_mul, ReutenauerFactorization.add_coeff]
  -- Part 1: (PF * single [b] 1 * QF).coeff w = Pa.coeff i * Qa.coeff t
  have hpart1 : (PF * FPS.single [AB.b] 1 * QF).coeff w =
      ((Polynomial.C Pa * Qa.map Polynomial.C).coeff t).coeff i := by
    rw [mul_assoc, mul_coeff]
    have hk_eq : ∀ k : Fin (w.length + 1),
        (FPS.single [AB.b] (1 : ℤ) * QF).coeff (w.drop k) =
          if k.val = i then QF.coeff (List.replicate t AB.a) else 0 := by
      intro k
      rw [FPS.single_mul_coeff]
      by_cases hki : k.val = i
      · rw [ite_eq_left hki]
        have hdrop : w.drop k = [AB.b] ++ List.replicate t AB.a := by
          rw [hki]
          simp [w, List.append_assoc]
        rw [hdrop, ite_eq_left (List.prefix_append [AB.b] _)]
        simp
      · rw [ite_eq_right hki, ite_eq_right]
        intro hpre
        rcases hpre with ⟨s, hs⟩
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hget := congrArg List.head? hs
          have hL : (w.drop k).head? = some AB.a := by
            have hk_lt : k.val < i := hlt
            have hdrop_eq : w.drop k.val =
                List.replicate (i - k.val) AB.a ++ ([AB.b] ++ List.replicate t AB.a) := by
              have hw_assoc : w = List.replicate i AB.a ++ ([AB.b] ++ List.replicate t AB.a) := by
                simp [w, List.append_assoc]
              have hi_eq : i = k.val + (i - k.val) := (Nat.add_sub_of_le hk_lt.le).symm
              have hdrop_aux : (List.replicate i AB.a ++ ([AB.b] ++ List.replicate t AB.a)).drop k.val =
                  List.replicate (i - k.val) AB.a ++ ([AB.b] ++ List.replicate t AB.a) := by
                conv_lhs => rw [hi_eq, List.replicate_add, List.append_assoc, List.drop_left' (by simp)]
              exact (congrArg (fun l : List AB => l.drop k.val) hw_assoc).trans hdrop_aux
            rw [hdrop_eq]
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - k.val ≠ 0) with ⟨m, hm⟩
            simp [hm, List.replicate_succ]
          have hR : ([AB.b] ++ s).head? = some AB.b := rfl
          rw [hL, hR] at hget
          cases hget
        · have hgt' : i + 1 ≤ k.val := hgt
          have hdrop_eq : w.drop k.val = List.replicate (i + 1 + t - k.val) AB.a := by
            have hdrop_aux : ((List.replicate i AB.a ++ [AB.b]) ++ List.replicate t AB.a).drop k.val =
                List.replicate (i + 1 + t - k.val) AB.a := by
              rw [List.drop_append]
              have hlen1 : (List.replicate i AB.a ++ [AB.b]).length ≤ k.val := by simp; omega
              rw [List.drop_of_length_le hlen1, List.nil_append, List.drop_replicate]
              congr 1
              simp
              omega
            exact hdrop_aux
          rw [hdrop_eq] at hs
          have hne0 : i + 1 + t - k.val ≠ 0 := by
            intro h0
            rw [h0] at hs
            simp at hs
          rcases Nat.exists_eq_succ_of_ne_zero hne0 with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hs
          cases hs
    simp_rw [hk_eq]
    have hi_lt : i < w.length + 1 := by omega
    rw [Finset.sum_eq_single (⟨i, hi_lt⟩ : Fin (w.length + 1))]
    · have htake : w.take i = List.replicate i AB.a := by
        simp [w, List.append_assoc]
      rw [ite_eq_left rfl, htake]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_mul_C]
      rw [← wsEvalUnivariate_coeff AB.a hPF i, ← wsEvalUnivariate_coeff AB.a hQF t]
    · intro k _ hk_ne
      have hne : k.val ≠ i := fun h => hk_ne (Fin.ext h)
      rw [ite_eq_right hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  -- Part 2: (PF * (single [a] 1 - 1) * QF).coeff w
  have hpart2 : (PF * (FPS.single [AB.a] 1 - 1) * QF).coeff w =
      ((Polynomial.C (Pa * (Polynomial.X - 1)) * sliceBPoly hQF [AB.b]).coeff t).coeff i +
      ((sliceBPoly hPF [AB.b] * ((Polynomial.X - 1) * Qa).map Polynomial.C).coeff t).coeff i := by
    let Sa : FPS AB ℤ := FPS.single [AB.a] 1 - 1
    have hSa_a : ∀ k : ℕ, (PF * Sa).coeff (List.replicate k AB.a) =
        (Pa * (Polynomial.X - 1)).coeff k := by
      intro k
      dsimp only [Sa]
      rw [mul_sub, mul_one, ReutenauerFactorization.sub_coeff, FPS.mul_single_coeff]
      have hc1 : (Pa * (Polynomial.X - 1)).coeff k =
          (if 0 < k then Pa.coeff (k - 1) else 0) - Pa.coeff k := by
        rw [mul_sub, mul_one, Polynomial.coeff_sub]
        cases k with
        | zero => simp
        | succ k' => simp [Polynomial.coeff_mul_X]
      rw [hc1, wsEvalUnivariate_coeff AB.a hPF k]
      cases k with
      | zero => simp
      | succ k' =>
        have hsuf : [AB.a] <:+ List.replicate (k' + 1) AB.a := by
          rw [List.replicate_succ']
          exact List.suffix_append _ _
        rw [ite_eq_left hsuf, List.length_replicate, List.length_singleton, Nat.add_sub_cancel,
          List.take_replicate, Nat.min_eq_left (Nat.le_succ k'), mul_one,
          wsEvalUnivariate_coeff AB.a hPF k']
        simp
    have hSa_b : ∀ r : ℕ, (PF * Sa).coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate r AB.a) =
        (if 0 < r then PF.coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate (r - 1) AB.a) else 0) -
          PF.coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate r AB.a) := by
      intro r
      dsimp only [Sa]
      rw [mul_sub, mul_one, ReutenauerFactorization.sub_coeff, FPS.mul_single_coeff]
      cases r with
      | zero =>
        simp only [List.replicate_zero, List.append_nil, lt_self_iff_false, ↓reduceIte, zero_sub]
        have hnsuf : ¬ ([AB.a] <:+ List.replicate i AB.a ++ [AB.b]) := by
          rintro ⟨p, hp⟩
          have hgl := congrArg List.getLast? hp
          simp at hgl
        rw [ite_eq_right hnsuf]
        ring
      | succ r' =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
        have hsuf : [AB.a] <:+ List.replicate i AB.a ++ [AB.b] ++ List.replicate (r' + 1) AB.a := by
          rw [List.replicate_succ', ← List.append_assoc]
          exact List.suffix_append _ _
        rw [ite_eq_left hsuf, mul_one]
        congr 2
        have h1 : List.replicate i AB.a ++ [AB.b] ++ List.replicate (r' + 1) AB.a =
            (List.replicate i AB.a ++ [AB.b] ++ List.replicate r' AB.a) ++ [AB.a] := by
          rw [List.replicate_succ', ← List.append_assoc]
        rw [h1, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
    rw [mul_coeff]
    have hsum_range : (∑ k : Fin (w.length + 1),
        (PF * (FPS.single [AB.a] 1 - 1)).coeff (w.take k) * QF.coeff (w.drop k)) =
        ∑ k ∈ Finset.range (w.length + 1),
          (PF * Sa).coeff (w.take k) * QF.coeff (w.drop k) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (PF * Sa).coeff (w.take k) * QF.coeff (w.drop k)) (w.length + 1)
    rw [hsum_range, hw_len]
    rw [show i + 1 + t + 1 = (i + 1) + (t + 1) by omega, Finset.sum_range_add]
    have hsplit1 : (∑ k ∈ Finset.range (i + 1),
        (PF * Sa).coeff (w.take k) * QF.coeff (w.drop k)) =
        ((Polynomial.C (Pa * (Polynomial.X - 1)) * sliceBPoly hQF [AB.b]).coeff t).coeff i := by
      have hanti := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => (Pa * (Polynomial.X - 1)).coeff x * ((sliceBPoly hQF [AB.b]).coeff t).coeff y) i
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul, hanti]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have htake : w.take k = List.replicate k AB.a := by
        have h1 : w = List.replicate i AB.a ++ ([AB.b] ++ List.replicate t AB.a) := by
          simp [w, List.append_assoc]
        rw [h1, List.take_append_of_le_length (by simp; omega), List.take_replicate,
          Nat.min_eq_left hk_le]
      have hdrop : w.drop k = List.replicate (i - k) AB.a ++ [AB.b] ++ List.replicate t AB.a := by
        have h1 : w = List.replicate i AB.a ++ ([AB.b] ++ List.replicate t AB.a) := by
          simp [w, List.append_assoc]
        have hi_eq : i = k + (i - k) := (Nat.add_sub_of_le hk_le).symm
        rw [h1, hi_eq, List.replicate_add, List.append_assoc, List.drop_left' (by simp)]
        simp [List.append_assoc]
      rw [htake, hdrop, hSa_a k, sliceBPoly_coeff_coeff]
    have hsplit2 : (∑ r ∈ Finset.range (t + 1),
        (PF * Sa).coeff (w.take (i + 1 + r)) * QF.coeff (w.drop (i + 1 + r))) =
        ((sliceBPoly hPF [AB.b] * ((Polynomial.X - 1) * Qa).map Polynomial.C).coeff t).coeff i := by
      have hL : (∑ r ∈ Finset.range (t + 1),
          (PF * Sa).coeff (w.take (i + 1 + r)) * QF.coeff (w.drop (i + 1 + r))) =
          ∑ r ∈ Finset.range (t + 1),
            ((if 0 < r then PF.coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate (r - 1) AB.a) else 0) -
              PF.coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate r AB.a)) *
              QF.coeff (List.replicate (t - r) AB.a) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have htake : w.take (i + 1 + r) = List.replicate i AB.a ++ [AB.b] ++ List.replicate r AB.a := by
          have h1 : w = (List.replicate i AB.a ++ [AB.b]) ++ List.replicate t AB.a := rfl
          have hlen1 : (List.replicate i AB.a ++ [AB.b]).length = i + 1 := by simp
          rw [h1, List.take_append, List.take_of_length_le (by omega), hlen1,
            Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hr_le]
        have hdrop : w.drop (i + 1 + r) = List.replicate (t - r) AB.a := by
          have h1 : w = (List.replicate i AB.a ++ [AB.b]) ++ List.replicate t AB.a := rfl
          have hlen1 : (List.replicate i AB.a ++ [AB.b]).length = i + 1 := by simp
          rw [h1, List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hlen1,
            Nat.add_sub_cancel_left, List.drop_replicate]
        rw [htake, hdrop, hSa_b r]
      have hR : ((sliceBPoly hPF [AB.b] * ((Polynomial.X - 1) * Qa).map Polynomial.C).coeff t).coeff i =
          ∑ s ∈ Finset.range (t + 1),
            PF.coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate s AB.a) *
              ((if 0 < t - s then QF.coeff (List.replicate (t - s - 1) AB.a) else 0) -
                QF.coeff (List.replicate (t - s) AB.a)) := by
        have hanti := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => ((sliceBPoly hPF [AB.b]).coeff x *
            (((Polynomial.X - 1) * Qa).map Polynomial.C).coeff y).coeff i) t
        rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff, hanti]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_mul_C, sliceBPoly_coeff_coeff]
        congr 1
        rw [sub_mul, one_mul, Polynomial.coeff_sub]
        cases hts : t - s with
        | zero => simp; rw [wsEvalUnivariate_coeff AB.a hQF 0]; rfl
        | succ d =>
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_X_mul]
          rw [wsEvalUnivariate_coeff AB.a hQF d, wsEvalUnivariate_coeff AB.a hQF (d + 1)]
      rw [hL, hR]
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · cases t with
        | zero => simp
        | succ t' =>
          conv_lhs => rw [Finset.sum_range_succ']
          conv_rhs => rw [Finset.sum_range_succ]
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, lt_self_iff_false,
            Nat.sub_self, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs_lt : s < t' + 1 := Finset.mem_range.mp hs
          have hsub1 : t' + 1 - (s + 1) = t' + 1 - s - 1 := by omega
          simp [hsub1, show 0 < t' + 1 - s by omega]
    rw [hsplit1, hsplit2]
  rw [hpart1, hpart2, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add]
  ring

theorem pure_a_layer_split {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    wsEvalUnivariate AB.a hPF = 1 ∧ wsEvalUnivariate AB.a hQF = geomPoly P.p := by
  have ⟨hCfin, hCmax⟩ := isMaximalCode_and_finite_of_fac hPF hQF hPF0 hQF0 hfac
  have hp_pos : 1 ≤ P.p := by have := P.p_ge_29; omega
  have hp_mem : List.replicate P.p AB.a ∈ C := hD_sub (replicate_p_mem_D_bin P assign src dst)
  have heq_ws : wsSub (wsChar C) wsOne =
      wsMul PF.coeff (wsMul (wsSub (wsAlpha AB) wsOne) QF.coeff) := by
    have hcoeff := congrArg FPS.coeff hfac
    change wsSub (wsChar C) wsOne =
      wsMul (wsMul PF.coeff (wsSub (wsAlpha AB) wsOne)) QF.coeff at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  have hgeom := reutenauer_univariate_eq_geomPoly hCmax hCfin hPF hQF heq_ws hp_pos hp_mem
  have hPa0 : (wsEvalUnivariate AB.a hPF).coeff 0 = 1 := by
    rw [wsEvalUnivariate_coeff]; simpa using hPF0
  have hQa0 : (wsEvalUnivariate AB.a hQF).coeff 0 = 1 := by
    rw [wsEvalUnivariate_coeff]; simpa using hQF0
  obtain ⟨S, hS_sub, hP_eq, hQ_eq⟩ := univariate_cyclotomic_split hp_pos hgeom hPa0 hQa0
  have hdiv : P.p.divisors.erase 1 = {P.p} := by
    rw [P.hp_prime.divisors]
    have hp1 : P.p ≠ 1 := P.hp_prime.ne_one
    ext d
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd1, rfl | rfl⟩
      · exact absurd rfl hd1
      · rfl
    · rintro rfl
      exact ⟨hp1, Or.inr rfl⟩
  rw [hdiv] at hS_sub hQ_eq
  rcases Finset.subset_singleton_iff.mp hS_sub with rfl | rfl
  · refine ⟨by simpa using hP_eq, ?_⟩
    have hdiff : ({P.p} : Finset ℕ) \ ∅ = {P.p} := by simp
    rw [hdiff, Finset.prod_singleton] at hQ_eq
    rw [geomPoly_eq_prod_cyclotomic P.p hp_pos, hdiv, Finset.prod_singleton]
    exact hQ_eq
  · exfalso
    have hdiff : ({P.p} : Finset ℕ) \ {P.p} = ∅ := by simp
    rw [hdiff, Finset.prod_empty] at hQ_eq
    rw [Finset.prod_singleton, ← Finset.prod_singleton (fun d => Polynomial.cyclotomic d ℤ) P.p,
      ← hdiv, ← geomPoly_eq_prod_cyclotomic P.p hp_pos] at hP_eq
    -- Prove C_1 = G_1
    have hC_poly : (FPS.char C : FPS AB ℤ).IsPoly := FPS.isPoly_char_of_finite hCfin
    have hG_poly : (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ).IsPoly :=
      FPS.isPoly_char_of_finite (G_set P).finite_toSet
    have hA1 : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
    have hC_eval1 : (evalB hC_poly).coeff 1 = (P.p : ℤ) := by
      have h1 := evalB_congr (hC_poly.sub FPS.isPoly_one) ((hPF.mul hA1).mul hQF) hfac
      rw [evalB_sub hC_poly FPS.isPoly_one, evalB_one, evalB_mul (hPF.mul hA1) hQF,
        evalB_mul hPF hA1, evalB_sub FPS.isPoly_alpha FPS.isPoly_one, evalB_alpha, evalB_one,
        add_sub_cancel_left] at h1
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff 1) h1
      rw [Polynomial.coeff_sub, show (1 : Polynomial ℤ).coeff 1 = 0 by simp [Polynomial.coeff_one],
        sub_zero, mul_assoc, Polynomial.coeff_mul] at hc
      have hsum1 : (∑ p ∈ Finset.antidiagonal 1,
          (evalB hPF).coeff p.1 * (Polynomial.X * evalB hQF).coeff p.2) =
          (evalB hPF).coeff 0 * (evalB hQF).coeff 0 := by
        rw [show (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} by decide]
        simp
      rw [hsum1, evalB_coeff_zero_eq_wsEvalUnivariate_eval_one hPF,
        evalB_coeff_zero_eq_wsEvalUnivariate_eval_one hQF, hP_eq, hQ_eq,
        geomPoly_eval_one, Polynomial.eval_one, mul_one] at hc
      exact hc
    have hG_eval1 : (evalB hG_poly).coeff 1 = (P.p : ℤ) := by
      have h1 := evalB_congr (hG_poly.sub FPS.isPoly_one)
        (((P0_fps_isPoly P).mul hA1).mul (Q0_fps_isPoly P)) (G_set_factorization P)
      rw [evalB_sub hG_poly FPS.isPoly_one, evalB_one,
        evalB_mul ((P0_fps_isPoly P).mul hA1) (Q0_fps_isPoly P),
        evalB_mul (P0_fps_isPoly P) hA1, evalB_sub FPS.isPoly_alpha FPS.isPoly_one,
        evalB_alpha, evalB_one, add_sub_cancel_left] at h1
      have hc := congrArg (fun f : Polynomial ℤ => f.coeff 1) h1
      rw [Polynomial.coeff_sub, show (1 : Polynomial ℤ).coeff 1 = 0 by simp [Polynomial.coeff_one],
        sub_zero, mul_assoc, Polynomial.coeff_mul] at hc
      have hsum1 : (∑ p ∈ Finset.antidiagonal 1,
          (evalB (P0_fps_isPoly P)).coeff p.1 * (Polynomial.X * evalB (Q0_fps_isPoly P)).coeff p.2) =
          (evalB (P0_fps_isPoly P)).coeff 0 * (evalB (Q0_fps_isPoly P)).coeff 0 := by
        rw [show (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} by decide]
        simp
      rw [hsum1, evalB_coeff_zero_eq_wsEvalUnivariate_eval_one (P0_fps_isPoly P),
        evalB_coeff_zero_eq_wsEvalUnivariate_eval_one (Q0_fps_isPoly P)] at hc
      have hP0_a : wsEvalUnivariate AB.a (P0_fps_isPoly P) = 1 := by
        ext k; rw [wsEvalUnivariate_coeff, P0_fps_coeff_replicate_a]
        cases k <;> simp [Polynomial.coeff_one]
      have hQ0_a : wsEvalUnivariate AB.a (Q0_fps_isPoly P) = geomPoly P.p := by
        ext k; rw [wsEvalUnivariate_coeff, Q0_fps_coeff_replicate_a, geomPoly,
          Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_X_pow]
        by_cases hk : k < P.p
        · rw [ite_eq_left hk, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; rw [ite_eq_right (by omega)]
          · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
        · rw [ite_eq_right hk, Finset.sum_eq_zero]
          intro j hj; rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega)]
      rw [hP0_a, hQ0_a, Polynomial.eval_one, geomPoly_eval_one, one_mul] at hc
      exact hc
    let C_fin := hCfin.toFinset
    have hC_char_eq : (FPS.char C : FPS AB ℤ) = FPS.char (C_fin : Set (List AB)) := by
      ext w
      classical
      simp [C_fin, FPS.char_coeff]
    have h1_card : (C_fin.filter (fun w => bCount w = 1)).card =
        ((G_set P).filter (fun w => bCount w = 1)).card := by
      have h1 := evalB_congr hC_poly (FPS.isPoly_char_of_finite C_fin.finite_toSet) hC_char_eq
      have h2 := congrArg (fun f : Polynomial ℤ => f.coeff 1) h1
      rw [hC_eval1, ← hG_eval1, evalB_char_coeff, evalB_char_coeff] at h2
      omega
    have hr4 : 4 ≤ P.r := P.hr
    have hsub : (G_set P).filter (fun w => bCount w = 1) ⊆ C_fin.filter (fun w => bCount w = 1) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨hCfin.mem_toFinset.mpr (G_set_mem_C_of_bCount_lt hD_sub (by omega) hw.1), hw.2⟩
    have hset_eq : (G_set P).filter (fun w => bCount w = 1) = C_fin.filter (fun w => bCount w = 1) :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq h1_card)
    have hC_eq_G_1 : ∀ w : List AB, bCount w = 1 → (w ∈ C ↔ w ∈ G_set P) := by
      intro w hbw
      have hmem := congrArg (fun s : Finset (List AB) => w ∈ s) hset_eq
      simp only [Finset.mem_filter, hbw, and_true] at hmem
      rw [← hCfin.mem_toFinset]
      exact hmem.symm.to_iff
    have hslice_eq : sliceBPoly hC_poly [AB.b] = sliceBPoly hG_poly [AB.b] := by
      rw [sliceBPoly_ext_iff]
      intro i t
      have hbw : bCount (List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a) = 1 := by
        simp [bCount, List.count_replicate]
      classical
      simp only [FPS.char_coeff, Finset.mem_coe, hC_eq_G_1 _ hbw]
    have hG_eval_y1 : (sliceBPoly hG_poly [AB.b]).eval 1 =
        ((P.p : ℤ) - 1 : Polynomial ℤ) + Polynomial.X ^ P.p := by
      ext i
      rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
      simp_rw [one_pow, mul_one, sliceBPoly_coeff_coeff]
      have hp29 : 29 ≤ P.p := P.p_ge_29
      have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
      have hG_deg : P.p + 2 * P.r - 1 ≤ (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ).deg := by
        have hmem : List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (P.p + 2 * P.r - 1) AB.a ∈
            G_set P := (G_set_bCount_one_iff P P.p (P.p + 2 * P.r - 1)).mpr (Or.inr ⟨rfl, rfl⟩)
        have hsupp : List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (P.p + 2 * P.r - 1) AB.a ∈
            FPS.suppFinset hG_poly :=
          (FPS.mem_suppFinset hG_poly).mpr (by rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]; decide)
        have hle := Finset.le_sup (f := List.length) hsupp
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hle
        rw [FPS.deg, dite_eq_left hG_poly]
        omega
      have hchar_G : ∀ t : ℕ, (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ).coeff
          (List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a) =
          if (i = 0 ∧ 2 * P.r ≤ t ∧ t < P.p + 2 * P.r - 1) ∨
              (i = P.p ∧ t = P.p + 2 * P.r - 1) then 1 else 0 := by
        intro t
        classical
        rw [FPS.char_coeff, Finset.mem_coe, G_set_bCount_one_iff]
        split_ifs <;> rfl
      have hslice_deg : P.p + 2 * P.r - 1 ≤ (sliceBPoly hG_poly [AB.b]).natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero
        intro h0
        have h1 := congrArg (fun q : ℤ[X] => q.coeff P.p) h0
        rw [sliceBPoly_coeff_coeff] at h1
        have hmem_p : List.replicate P.p AB.a ++ [AB.b] ++
            List.replicate (P.p + 2 * P.r - 1) AB.a ∈ G_set P :=
          (G_set_bCount_one_iff P P.p (P.p + 2 * P.r - 1)).mpr (Or.inr ⟨rfl, rfl⟩)
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem_p), Polynomial.coeff_zero] at h1
        exact one_ne_zero h1
      simp_rw [hchar_G]
      by_cases hi0 : i = 0
      · subst hi0
        have hp_ne0 : P.p ≠ 0 := by omega
        have hsum0 : (∑ x ∈ Finset.range ((sliceBPoly hG_poly [AB.b]).natDegree + 1),
            if (0 = 0 ∧ 2 * P.r ≤ x ∧ x < P.p + 2 * P.r - 1) ∨
                (0 = P.p ∧ x = P.p + 2 * P.r - 1) then (1 : ℤ) else 0) =
            ∑ x ∈ Finset.Ico (2 * P.r) (P.p + 2 * P.r - 1), (1 : ℤ) := by
          have hsub_ico : Finset.Ico (2 * P.r) (P.p + 2 * P.r - 1) ⊆
              Finset.range ((sliceBPoly hG_poly [AB.b]).natDegree + 1) := by
            intro x hx
            rw [Finset.mem_Ico] at hx
            rw [Finset.mem_range]
            omega
          have hico_eq : ∑ x ∈ Finset.Ico (2 * P.r) (P.p + 2 * P.r - 1), (1 : ℤ) =
              ∑ x ∈ Finset.Ico (2 * P.r) (P.p + 2 * P.r - 1),
                if (0 = 0 ∧ 2 * P.r ≤ x ∧ x < P.p + 2 * P.r - 1) ∨
                    (0 = P.p ∧ x = P.p + 2 * P.r - 1) then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_Ico] at hx
            rw [ite_eq_left (Or.inl ⟨rfl, hx.1, hx.2⟩)]
          rw [hico_eq]
          symm
          refine Finset.sum_subset hsub_ico fun x _ hx_not => ?_
          rw [Finset.mem_Ico] at hx_not
          rw [ite_eq_right]
          rintro (⟨_, h1, h2⟩ | ⟨h0, _⟩)
          · exact hx_not ⟨h1, h2⟩
          · exact hp_ne0 h0.symm
        rw [hsum0, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [← Polynomial.C_eq_intCast, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_C, ite_eq_left rfl, AddMonoidAlgebra.coeff_one_zero,
          Polynomial.coeff_X_pow, ite_eq_right hp_ne0.symm, add_zero]
        have hnat : P.p + 2 * P.r - 1 - 2 * P.r = P.p - 1 := by omega
        rw [hnat, Nat.cast_sub (by omega)]
        norm_num
      · by_cases hip : i = P.p
        · subst hip
          rw [← Polynomial.C_eq_intCast, Polynomial.coeff_add, Polynomial.coeff_sub,
            Polynomial.coeff_C, ite_eq_right hi0, Polynomial.coeff_one, ite_eq_right hi0, sub_zero,
            Polynomial.coeff_X_pow, ite_eq_left rfl, zero_add]
          rw [Finset.sum_eq_single (P.p + 2 * P.r - 1)]
          · simp
          · intro t _ ht
            rw [ite_eq_right]
            rintro (⟨h0, _⟩ | ⟨_, ht'⟩)
            · exact hi0 h0
            · exact ht ht'
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [← Polynomial.C_eq_intCast, Polynomial.coeff_add, Polynomial.coeff_sub,
            Polynomial.coeff_C, ite_eq_right hi0, Polynomial.coeff_one, ite_eq_right hi0, sub_zero,
            Polynomial.coeff_X_pow, ite_eq_right hip, add_zero]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [ite_eq_right]
          rintro (⟨h0, _⟩ | ⟨hp', _⟩)
          · exact hi0 h0
          · exact hip hp'
    have hC_eq_fac : sliceBPoly hC_poly [AB.b] =
        sliceBPoly ((hPF.mul hA1).mul hQF) [AB.b] := by
      rw [sliceBPoly_ext_iff]
      intro i t
      have hw_ne : List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a ≠ [] := by simp
      have hc := congrArg (fun F : FPS AB ℤ => F.coeff (List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a)) hfac
      rw [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.one_coeff, ite_eq_right hw_ne,
        sub_zero] at hc
      exact hc
    have hdvd : geomPoly P.p ∣ ((P.p : ℤ) - 1 : Polynomial ℤ) + Polynomial.X ^ P.p := by
      have hfac_y1 : (sliceBPoly ((hPF.mul hA1).mul hQF) [AB.b]).eval 1 =
          geomPoly P.p * (1 + (Polynomial.X - 1) * (sliceBPoly hQF [AB.b]).eval 1) := by
        rw [sliceBPoly_fac_bCount_one hPF hQF, Polynomial.eval_add, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, hP_eq]
        have hQa_eval : ((wsEvalUnivariate AB.a hQF).map Polynomial.C).eval 1 = 1 := by
          rw [hQ_eq, Polynomial.map_one, Polynomial.eval_one]
        have hQa_mul_eval : (sliceBPoly hPF [AB.b] *
            ((Polynomial.X - 1) * wsEvalUnivariate AB.a hQF).map Polynomial.C).eval 1 = 0 := by
          rw [Polynomial.eval_mul, hQ_eq, mul_one]
          have hsub1 : ((Polynomial.X - 1 : Polynomial ℤ).map Polynomial.C).eval (1 : Polynomial ℤ) = 0 := by
            simp
          rw [hsub1, mul_zero]
        rw [hQa_eval, hQa_mul_eval, add_zero, mul_one]
        ring
      have hcomb : ((P.p : ℤ) - 1 : Polynomial ℤ) + Polynomial.X ^ P.p =
          geomPoly P.p * (1 + (Polynomial.X - 1) * (sliceBPoly hQF [AB.b]).eval 1) := by
        rw [← hG_eval_y1, ← hslice_eq, hC_eq_fac, hfac_y1]
      exact ⟨1 + (Polynomial.X - 1) * (sliceBPoly hQF [AB.b]).eval 1, hcomb⟩
    have hdvd2 : geomPoly P.p ∣ Polynomial.X ^ P.p - 1 :=
      ⟨Polynomial.X - 1, by rw [mul_comm]; exact (X_sub_one_mul_geomPoly P.p).symm⟩
    have hdvd_p : geomPoly P.p ∣ Polynomial.C (P.p : ℤ) := by
      have hsub := dvd_sub hdvd hdvd2
      have heq : (((P.p : ℤ) - 1 : Polynomial ℤ) + Polynomial.X ^ P.p) - (Polynomial.X ^ P.p - 1) =
          Polynomial.C (P.p : ℤ) := by
        simp only [eq_intCast]
        ring
      rwa [heq] at hsub
    have hp29 : 29 ≤ P.p := P.p_ge_29
    have hC_ne : Polynomial.C (P.p : ℤ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (by omega)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_p hC_ne
    rw [Polynomial.natDegree_C] at hdeg_le
    have hgeom_deg : (geomPoly P.p).natDegree = P.p - 1 := by
      rw [geomPoly]
      have h1 : (Finset.range P.p) = Finset.range (P.p - 1 + 1) := by congr 1; omega
      rw [h1, Finset.sum_range_succ]
      have hlt : (∑ k ∈ Finset.range (P.p - 1), (Polynomial.X : Polynomial ℤ) ^ k).natDegree <
          ((Polynomial.X : Polynomial ℤ) ^ (P.p - 1)).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have hp' : 1 ≤ P.p - 1 := by omega
        exact geomPoly_natDegree_lt hp'
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    omega

theorem bCount_zero_locked {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    ∀ w : List AB, bCount w = 0 →
      PF.coeff w = (P0_fps P).coeff w ∧ QF.coeff w = (Q0_fps P).coeff w ∧ (w ∈ C ↔ w ∈ G_set P) := by
  have ⟨hPF_a, hQF_a⟩ := pure_a_layer_split hD_sub hPF hQF hPF0 hQF0 hfac
  have ⟨hCfin, hCmax⟩ := isMaximalCode_and_finite_of_fac hPF hQF hPF0 hQF0 hfac
  have hp_pos : 1 ≤ P.p := by have := P.p_ge_29; omega
  have hp_mem_C : List.replicate P.p AB.a ∈ C := hD_sub (replicate_p_mem_D_bin P assign src dst)
  have hp_mem_G : List.replicate P.p AB.a ∈ G_set P :=
    Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨replicate_p_ne_hWord P, mem_B0_set.mpr (Or.inl rfl)⟩)
  obtain ⟨_, _, hC_uniq⟩ := exists_unique_pure_power hCmax hCfin AB.a
  obtain ⟨_, _, hG_uniq⟩ := exists_unique_pure_power (G_set_isMaximalCode P) (G_set P).finite_toSet AB.a
  have hC_p := hC_uniq P.p ⟨hp_pos, hp_mem_C⟩
  have hG_p := hG_uniq P.p ⟨hp_pos, hp_mem_G⟩
  intro w hbw
  rw [bCount_eq_zero_iff] at hbw
  rw [hbw]
  refine ⟨?_, ?_, ?_⟩
  · have hc := congrArg (fun f : Polynomial ℤ => f.coeff w.length) hPF_a
    rw [wsEvalUnivariate_coeff] at hc
    rw [hc, P0_fps_coeff_replicate_a]
    cases w.length <;> simp [Polynomial.coeff_one]
  · have hc := congrArg (fun f : Polynomial ℤ => f.coeff w.length) hQF_a
    rw [wsEvalUnivariate_coeff] at hc
    rw [hc, Q0_fps_coeff_replicate_a, geomPoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    by_cases hw : w.length < P.p
    · rw [ite_eq_left hw, Finset.sum_eq_single w.length]
      · simp
      · intro j _ hj; rw [ite_eq_right (by omega)]
      · intro hmem; exact absurd (Finset.mem_range.mpr hw) hmem
    · rw [ite_eq_right hw, Finset.sum_eq_zero]
      intro j hj; rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega)]
  · constructor
    · intro hwC
      cases hlen : w.length with
      | zero =>
        exfalso
        have hnil : List.replicate 0 AB.a ∈ C := by simpa [hlen] using hwC
        exact hCmax.isCode.ne_nil hnil rfl
      | succ k' =>
        have hlen_eq := hC_uniq (k' + 1) ⟨by omega, by simpa [hlen] using hwC⟩
        rw [← hC_p] at hlen_eq
        simpa [hlen_eq] using hp_mem_G
    · intro hwG
      cases hlen : w.length with
      | zero =>
        exfalso
        have hnil : List.replicate 0 AB.a ∈ G_set P := by simpa [hlen] using hwG
        exact G_set_ne_nil hnil rfl
      | succ k' =>
        have hlen_eq := hG_uniq (k' + 1) ⟨by omega, by simpa [hlen] using hwG⟩
        rw [← hG_p] at hlen_eq
        simpa [hlen_eq] using hp_mem_C

theorem exact_degrees_eq {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    PF.deg = P.p + 2 * (2 * P.r) - 1 ∧ QF.deg = P.p + (2 * P.r) - 1 := by
  have hr4 : 4 ≤ P.r := P.hr
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp3k : 3 * (2 * P.r) ≤ P.p := P.three_k_le_p
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hdeg_sum := degree_sum_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  have ⟨hCfin, _⟩ := isMaximalCode_and_finite_of_fac hPF hQF hPF0 hQF0 hfac
  have h0_lock := bCount_zero_locked hD_sub hPF hQF hPF0 hQF0 hfac
  have h1_C_eq_G := bSlice_C_eq_G_of_lower_eq hCfin hD_sub hPF hQF hfac
    (j := 1) (by omega) (by omega) (fun w hw => by
      have hw0 : bCount w = 0 := by omega
      exact ⟨(h0_lock w hw0).1, (h0_lock w hw0).2.1⟩)
  have hPa : wsEvalUnivariate AB.a hPF = 1 := (pure_a_layer_split hD_sub hPF hQF hPF0 hQF0 hfac).1
  have hQa : wsEvalUnivariate AB.a hQF = geomPoly P.p :=
    (pure_a_layer_split hD_sub hPF hQF hPF0 hQF0 hfac).2
  let ΔP := PF - P0_fps P
  let ΔQ := QF - Q0_fps P
  have hΔP_poly : ΔP.IsPoly := hPF.sub (P0_fps_isPoly P)
  have hΔQ_poly : ΔQ.IsPoly := hQF.sub (Q0_fps_isPoly P)
  have hA1 : (FPS.alpha AB - 1 : FPS AB ℤ).IsPoly := FPS.isPoly_alpha.sub FPS.isPoly_one
  have hdiff_eq : sliceBPoly hΔP_poly [AB.b] * (Polynomial.X ^ P.p - 1) +
      Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * sliceBPoly hΔQ_poly [AB.b] = 0 := by
    have hsub_C : sliceBPoly ((hPF.mul hA1).mul hQF) [AB.b] -
        sliceBPoly (((P0_fps_isPoly P).mul hA1).mul (Q0_fps_isPoly P)) [AB.b] = 0 := by
      rw [sub_eq_zero, sliceBPoly_ext_iff]
      intro i t
      let w := List.replicate i AB.a ++ [AB.b] ++ List.replicate t AB.a
      have hw_ne : w ≠ [] := by simp [w]
      have hbw : bCount w = 1 := by simp [w, bCount, List.count_replicate]
      have hc1 := congrArg (fun F : FPS AB ℤ => F.coeff w) hfac
      have hg1 := congrArg (fun F : FPS AB ℤ => F.coeff w) (G_set_factorization P)
      rw [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.one_coeff, ite_eq_right hw_ne,
        sub_zero] at hc1 hg1
      rw [← hc1, ← hg1]
      classical
      simp only [FPS.char_coeff, Finset.mem_coe, h1_C_eq_G w hbw]
    have hP0_a : wsEvalUnivariate AB.a (P0_fps_isPoly P) = 1 := by
      ext k; rw [wsEvalUnivariate_coeff, P0_fps_coeff_replicate_a]
      cases k <;> simp [Polynomial.coeff_one]
    have hQ0_a : wsEvalUnivariate AB.a (Q0_fps_isPoly P) = geomPoly P.p := by
      ext k; rw [wsEvalUnivariate_coeff, Q0_fps_coeff_replicate_a, geomPoly,
        Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_X_pow]
      by_cases hk : k < P.p
      · rw [ite_eq_left hk, Finset.sum_eq_single k]
        · simp
        · intro j _ hj; rw [ite_eq_right (by omega)]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · rw [ite_eq_right hk, Finset.sum_eq_zero]
        intro j hj; rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega)]
    rw [sliceBPoly_fac_bCount_one hPF hQF, sliceBPoly_fac_bCount_one (P0_fps_isPoly P) (Q0_fps_isPoly P),
      hPa, hQa, hP0_a, hQ0_a] at hsub_C
    have hmul_Yp : (((Polynomial.X - 1 : Polynomial ℤ) * geomPoly P.p).map Polynomial.C :
        Polynomial (Polynomial ℤ)) = Polynomial.X ^ P.p - 1 := by
      rw [X_sub_one_mul_geomPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one]
    rw [hmul_Yp] at hsub_C
    have hΔP_slice : sliceBPoly hΔP_poly [AB.b] =
        sliceBPoly hPF [AB.b] - sliceBPoly (P0_fps_isPoly P) [AB.b] :=
      sliceBPoly_sub hPF (P0_fps_isPoly P) [AB.b]
    have hΔQ_slice : sliceBPoly hΔQ_poly [AB.b] =
        sliceBPoly hQF [AB.b] - sliceBPoly (Q0_fps_isPoly P) [AB.b] :=
      sliceBPoly_sub hQF (Q0_fps_isPoly P) [AB.b]
    rw [hΔP_slice, hΔQ_slice]
    calc
      (sliceBPoly hPF [AB.b] - sliceBPoly (P0_fps_isPoly P) [AB.b]) * (Polynomial.X ^ P.p - 1) +
          Polynomial.C (Polynomial.X - 1) *
            (sliceBPoly hQF [AB.b] - sliceBPoly (Q0_fps_isPoly P) [AB.b])
          = (Polynomial.C 1 * (geomPoly P.p).map Polynomial.C +
              Polynomial.C (1 * (Polynomial.X - 1)) * sliceBPoly hQF [AB.b] +
              sliceBPoly hPF [AB.b] * (Polynomial.X ^ P.p - 1)) -
            (Polynomial.C 1 * (geomPoly P.p).map Polynomial.C +
              Polynomial.C (1 * (Polynomial.X - 1)) * sliceBPoly (Q0_fps_isPoly P) [AB.b] +
              sliceBPoly (P0_fps_isPoly P) [AB.b] * (Polynomial.X ^ P.p - 1)) := by
          simp only [one_mul]; ring
      _ = 0 := hsub_C
  obtain ⟨H, hH_P, hH_Q⟩ := gauge_split_of_mul_eq_zero (by omega : 1 ≤ P.p) hdiff_eq
  have hPF_b : sliceBPoly hPF [AB.b] =
      sliceBPoly (P0_fps_isPoly P) [AB.b] + Polynomial.C (1 - Polynomial.X) * H := by
    rw [← hH_P, sliceBPoly_sub hPF (P0_fps_isPoly P) [AB.b]]
    ring
  have hQF_b : sliceBPoly hQF [AB.b] =
      sliceBPoly (Q0_fps_isPoly P) [AB.b] + (Polynomial.X ^ P.p - 1) * H := by
    rw [← hH_Q, sliceBPoly_sub hQF (Q0_fps_isPoly P) [AB.b]]
    ring
  -- Step 1: PF.deg ≠ 0, hence PF.deg ≥ P.p
  have hPF_deg_ne_zero : PF.deg ≠ 0 := by
    intro h0
    have hPF_const := FPS.eq_const_of_deg_zero hPF h0
    have hev1 : (sliceBPoly hPF [AB.b]).map (Polynomial.evalRingHom (1 : ℤ)) =
        (sliceBPoly (P0_fps_isPoly P) [AB.b]).map (Polynomial.evalRingHom (1 : ℤ)) := by
      rw [hPF_b, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      have h0' : (Polynomial.evalRingHom (1 : ℤ)) (1 - Polynomial.X) = 0 := by simp
      rw [h0', Polynomial.C_0, zero_mul, add_zero]
    have hc0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) hev1
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hc0
    have hrhs_c0 : ((sliceBPoly (P0_fps_isPoly P) [AB.b]).coeff 0).eval 1 = 1 := by
      rw [Polynomial.eval_eq_sum_range]
      have hdeg0 : ((sliceBPoly (P0_fps_isPoly P) [AB.b]).coeff 0).natDegree = 0 := by
        rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero, Polynomial.degree_le_zero_iff]
        ext i
        rw [Polynomial.coeff_C]
        cases i with
        | zero => simp
        | succ i' =>
          rw [ite_eq_right (Nat.succ_ne_zero i'), sliceBPoly_coeff_coeff, P0_fps_coeff_bCount_one, ite_eq_right]
          omega
      rw [hdeg0, Finset.sum_range_one, sliceBPoly_coeff_coeff]
      simp only [List.replicate_zero, List.nil_append, List.append_nil]
      rw [show ([AB.b] : List AB) = List.replicate 0 AB.a ++ [AB.b] ++ List.replicate 0 AB.a by rfl,
        P0_fps_coeff_bCount_one]
      simp [show 0 < 2 * P.r - 1 by omega]
    have hlhs_c0 : ((sliceBPoly hPF [AB.b]).coeff 0).eval 1 = 0 := by
      have hzero : (sliceBPoly hPF [AB.b]).coeff 0 = 0 := by
        ext i
        rw [sliceBPoly_coeff_coeff, hPF_const, FPS.const_coeff]
        have hne : List.replicate i AB.a ++ [AB.b] ++ List.replicate 0 AB.a ≠ [] := by simp
        simp
      rw [hzero, Polynomial.eval_zero]
    simp only [Polynomial.coe_evalRingHom, hlhs_c0, hrhs_c0] at hc0
    omega
  have hPF_deg_ge_p : P.p ≤ PF.deg := by
    by_contra hlt
    have hlt' : PF.deg < P.p := Nat.lt_of_not_ge hlt
    have htop := (longestWord_top_split hD_sub hC_len hPF hQF hPF0 hQF0 hfac).1
    have htake : (longestWord P).take PF.deg = List.replicate PF.deg AB.a := by
      have h1 : longestWord P = List.replicate P.p AB.a ++
          (zWord (2 * P.r) ++ zWord (2 * P.r) ++ List.replicate (P.p - 1) AB.a ++ zWord (2 * P.r)) := by
        simp [longestWord, hWord, List.append_assoc]
      rw [h1, List.take_append_of_le_length (by simp; omega), List.take_replicate,
        Nat.min_eq_left hlt'.le]
    rw [htake] at htop
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff PF.deg) hPa
    rw [wsEvalUnivariate_coeff, Polynomial.coeff_one, ite_eq_right hPF_deg_ne_zero] at hc
    exact htop hc
  have hQF_deg_le_1 : QF.deg ≤ P.p + 3 * (2 * P.r) - 2 := by omega
  -- Step 2: Total degree bound on H from QF.deg
  have hH_totalDeg_bound : ∀ B : ℕ, QF.deg ≤ P.p + B → H ≠ 0 → totalDeg H + P.p + 1 ≤ P.p + B := by
    intro B hQB hH_ne
    obtain ⟨i₁, t₁, hit, hcoeff_ne⟩ := exists_monomial_totalDeg hH_ne
    have hQ0_0 : ((sliceBPoly (Q0_fps_isPoly P) [AB.b]).coeff (P.p + t₁)).coeff i₁ = 0 := by
      rw [sliceBPoly_coeff_coeff, Q0_fps_coeff_bCount_one]
      rw [ite_eq_right]
      rintro ⟨_, ht⟩
      omega
    have hH_0 : (H.coeff (P.p + t₁)).coeff i₁ = 0 := by
      apply coeff_eq_zero_of_totalDeg_lt
      rw [← hit]
      omega
    have hQF_ne : QF.coeff (List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate (P.p + t₁) AB.a) ≠ 0 := by
      rw [← sliceBPoly_coeff_coeff hQF [AB.b] i₁ (P.p + t₁), hQF_b,
        Polynomial.coeff_add, Polynomial.coeff_add, mul_comm (Polynomial.X ^ P.p - 1) H,
        sliceBPoly_mul_X_pow_sub_one_coeff, hQ0_0, hH_0, ite_eq_left (by omega),
        Nat.add_sub_cancel_left, zero_add, sub_zero]
      exact hcoeff_ne
    have hsupp : List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate (P.p + t₁) AB.a ∈
        FPS.suppFinset hQF := (FPS.mem_suppFinset hQF).mpr hQF_ne
    have hle := Finset.le_sup (f := List.length) hsupp
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hle
    have hQF_deg : (FPS.suppFinset hQF).sup List.length = QF.deg := by
      rw [FPS.deg, dite_eq_left hQF]
    rw [hQF_deg] at hle
    omega
  have hH_le_3k : H ≠ 0 → totalDeg H ≤ 3 * (2 * P.r) - 3 := by
    intro hH_ne
    have h := hH_totalDeg_bound (3 * (2 * P.r) - 2) (by omega) hH_ne
    omega
  -- Step 3: x^p y^{k-1} survives in P_1, so PF.deg ≥ P.p + k
  have hPF_deg_ge_pk : P.p + 2 * P.r ≤ PF.deg := by
    have hC_zero : ((Polynomial.C (1 - Polynomial.X : Polynomial ℤ) * H).coeff (2 * P.r - 1)).coeff P.p = 0 := by
      by_cases hH : H = 0
      · simp [hH]
      · apply coeff_eq_zero_of_totalDeg_lt
        have := totalDeg_C_one_sub_X_mul_le H
        have := hH_le_3k hH
        omega
    have hP0_1 : ((sliceBPoly (P0_fps_isPoly P) [AB.b]).coeff (2 * P.r - 1)).coeff P.p = 1 := by
      rw [sliceBPoly_coeff_coeff, P0_fps_coeff_bCount_one]
      simp
    have hPF_ne : PF.coeff (List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1) AB.a) ≠ 0 := by
      rw [← sliceBPoly_coeff_coeff hPF [AB.b] P.p (2 * P.r - 1), hPF_b,
        Polynomial.coeff_add, Polynomial.coeff_add, hP0_1, hC_zero, add_zero]
      decide
    have hsupp := (FPS.mem_suppFinset hPF).mpr hPF_ne
    have hle := Finset.le_sup (f := List.length) hsupp
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hle
    have hPF_deg : (FPS.suppFinset hPF).sup List.length = PF.deg := by
      rw [FPS.deg, dite_eq_left hPF]
    rw [hPF_deg] at hle
    omega
  have hQF_deg_le_2 : QF.deg ≤ P.p + 2 * (2 * P.r) - 2 := by omega
  have hH_le_2k : H ≠ 0 → totalDeg H ≤ 2 * (2 * P.r) - 3 := by
    intro hH_ne
    have h := hH_totalDeg_bound (2 * (2 * P.r) - 2) (by omega) hH_ne
    omega
  -- Step 4: x^{p-1} y^{k-1} survives in Q_1, so QF.deg ≥ P.p + k - 1
  have hQF_deg_ge : P.p + 2 * P.r - 1 ≤ QF.deg := by
    have hH_0 : (((Polynomial.X ^ P.p - 1) * H).coeff (2 * P.r - 1)).coeff (P.p - 1) = 0 := by
      by_cases hH : H = 0
      · simp [hH]
      · rw [mul_comm (Polynomial.X ^ P.p - 1) H, sliceBPoly_mul_X_pow_sub_one_coeff,
          ite_eq_right (by omega), zero_sub, neg_eq_zero]
        apply coeff_eq_zero_of_totalDeg_lt
        have := hH_le_2k hH
        omega
    have hQ0_1 : ((sliceBPoly (Q0_fps_isPoly P) [AB.b]).coeff (2 * P.r - 1)).coeff (P.p - 1) = 1 := by
      rw [sliceBPoly_coeff_coeff, Q0_fps_coeff_bCount_one]
      simp [show P.p - 1 < P.p by omega]
    have hQF_ne : QF.coeff (List.replicate (P.p - 1) AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1) AB.a) ≠ 0 := by
      rw [← sliceBPoly_coeff_coeff hQF [AB.b] (P.p - 1) (2 * P.r - 1), hQF_b,
        Polynomial.coeff_add, Polynomial.coeff_add, hQ0_1, hH_0, add_zero]
      decide
    have hsupp := (FPS.mem_suppFinset hQF).mpr hQF_ne
    have hle := Finset.le_sup (f := List.length) hsupp
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hle
    have hQF_deg : (FPS.suppFinset hQF).sup List.length = QF.deg := by
      rw [FPS.deg, dite_eq_left hQF]
    rw [hQF_deg] at hle
    omega
  -- Step 5: Rule out QF.deg > P.p + 2 * P.r - 1 using longestWord_top_split
  have hQF_deg : QF.deg = P.p + 2 * P.r - 1 := by
    by_contra hne
    have hgt : P.p + 2 * P.r - 1 < QF.deg := lt_of_le_of_ne hQF_deg_ge (Ne.symm hne)
    set t := QF.deg - (P.p + 2 * P.r - 1) with ht_def
    have ht1 : 1 ≤ t := by omega
    have htk : t ≤ 2 * P.r - 1 := by omega
    have hdrop_eq : (longestWord P).drop (PF.deg + 1) =
        List.replicate (P.p - 1 + t) AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1) AB.a := by
      have hlen_lw : (longestWord P).length = 2 * P.p + 3 * (2 * P.r) - 1 := longestWord_length P
      have hPF_eq : PF.deg + 1 = (P.p + 2 * P.r + 1) + (2 * P.r - 1 - t) := by omega
      have hrep1 : List.replicate (2 * P.r - 1) AB.a =
          List.replicate (2 * P.r - 1 - t) AB.a ++ List.replicate t AB.a := by
        rw [← List.replicate_add]; congr 1; omega
      have hrep2 : List.replicate t AB.a ++ List.replicate (P.p - 1) AB.a =
          List.replicate (P.p - 1 + t) AB.a := by
        rw [← List.replicate_add]; congr 1; omega
      have hw_split : longestWord P =
          (hWord P ++ [AB.b] ++ List.replicate (2 * P.r - 1 - t) AB.a) ++
            (List.replicate (P.p - 1 + t) AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1) AB.a) := by
        conv_rhs => rw [← hrep2]
        simp only [longestWord, zWord, hrep1, List.append_assoc, List.cons_append, List.nil_append]
      have hpre_len : (hWord P ++ [AB.b] ++ List.replicate (2 * P.r - 1 - t) AB.a).length =
          PF.deg + 1 := by
        simp only [List.length_append, hWord_length, List.length_singleton, List.length_replicate]
        omega
      rw [hw_split, ← hpre_len, List.drop_left]
    have htop := (longestWord_top_split hD_sub hC_len hPF hQF hPF0 hQF0 hfac).2
    rw [hdrop_eq, ← sliceBPoly_coeff_coeff hQF [AB.b] (P.p - 1 + t) (2 * P.r - 1), hQF_b,
      Polynomial.coeff_add, Polynomial.coeff_add] at htop
    have hQ0_0 : ((sliceBPoly (Q0_fps_isPoly P) [AB.b]).coeff (2 * P.r - 1)).coeff (P.p - 1 + t) = 0 := by
      rw [sliceBPoly_coeff_coeff, Q0_fps_coeff_bCount_one, ite_eq_right]
      rintro ⟨hlt, _⟩
      omega
    have hH_0 : (((Polynomial.X ^ P.p - 1) * H).coeff (2 * P.r - 1)).coeff (P.p - 1 + t) = 0 := by
      by_cases hH : H = 0
      · simp [hH]
      · rw [mul_comm (Polynomial.X ^ P.p - 1) H, sliceBPoly_mul_X_pow_sub_one_coeff,
          ite_eq_right (by omega), zero_sub, neg_eq_zero]
        apply coeff_eq_zero_of_totalDeg_lt
        have := hH_le_2k hH
        omega
    rw [hQ0_0, hH_0, add_zero] at htop
    exact htop rfl
  exact ⟨by omega, hQF_deg⟩

theorem PF_deg_eq {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    PF.deg = P.p + 2 * (2 * P.r) - 1 :=
  (exact_degrees_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac).1

theorem QF_deg_eq {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    QF.deg = P.p + (2 * P.r) - 1 :=
  (exact_degrees_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac).2

/-! ## Section 5: Inductive Locking for `j < r` (Lemma 2, `lem:lock`) -/

private theorem decomp_take_drop_bCount_sum {w u v : List AB} (h : u ++ v = w) :
    bCount u + bCount v = bCount w := by
  rw [← h, bCount_append]

private theorem replicate_a_append_bCore_eq_iff_prefix {i : ℕ} {u : List AB} (hu : IsBCore u)
    {w₁ w₂ : List AB} (hb1 : bCount w₁ = 0) (hcat : w₁ ++ w₂ = List.replicate i AB.a ++ u) :
    ∃ k ≤ i, w₁ = List.replicate k AB.a ∧ w₂ = List.replicate (i - k) AB.a ++ u := by
  rw [bCount_eq_zero_iff] at hb1
  have hle : w₁.length ≤ i := by
    by_contra hlt
    have hgt : i < w₁.length := Nat.lt_of_not_ge hlt
    have hget := congrArg (fun l : List AB => l[i]?) hcat
    have hL : (w₁ ++ w₂)[i]? = some AB.a := by
      rw [List.getElem?_append_left hgt, hb1, List.getElem?_replicate, ite_eq_left hgt]
    rcases List.exists_cons_of_ne_nil hu.ne_nil with ⟨c, r, hc⟩
    have hcb : c = AB.b := Option.some.inj (by simpa [hc] using hu.1)
    subst hcb
    have hR : (List.replicate i AB.a ++ u)[i]? = some AB.b := by
      rw [List.getElem?_append_right (by simp)]
      simp [hc]
    rw [hL, hR] at hget
    cases hget
  refine ⟨w₁.length, hle, hb1, ?_⟩
  have h1 : w₁ = List.replicate w₁.length AB.a := hb1
  have hi_eq : i = w₁.length + (i - w₁.length) := (Nat.add_sub_of_le hle).symm
  rw [h1, hi_eq, List.replicate_add, List.append_assoc] at hcat
  exact List.append_cancel_left hcat

private theorem bCore_append_replicate_a_eq_iff_suffix {t : ℕ} {u : List AB} (hu : IsBCore u)
    {w₁ w₂ : List AB} (hb2 : bCount w₂ = 0) (hcat : w₁ ++ w₂ = u ++ List.replicate t AB.a) :
    ∃ k ≤ t, w₁ = u ++ List.replicate (t - k) AB.a ∧ w₂ = List.replicate k AB.a := by
  have hrev : w₂.reverse ++ w₁.reverse = List.replicate t AB.a ++ u.reverse := by
    have h := congrArg List.reverse hcat
    simpa [List.reverse_append, List.reverse_replicate] using h
  have hb2' : bCount w₂.reverse = 0 := by simpa [bCount] using hb2
  have hu' : IsBCore u.reverse := ⟨by rw [List.head?_reverse]; exact hu.2,
    by rw [List.getLast?_reverse]; exact hu.1⟩
  obtain ⟨k, hk, h1, h2⟩ := replicate_a_append_bCore_eq_iff_prefix hu' hb2' hrev
  refine ⟨k, hk, ?_, ?_⟩
  · have h2r := congrArg List.reverse h2
    simpa [List.reverse_append, List.reverse_replicate] using h2r
  · have h1r := congrArg List.reverse h1
    simpa [List.reverse_replicate] using h1r

private theorem bCore_decomp_split_zero_left {i t : ℕ} {u : List AB} (hu : IsBCore u)
    {w₁ w₂ : List AB} (hb1 : bCount w₁ = 0)
    (hcat : w₁ ++ w₂ = List.replicate i AB.a ++ u ++ List.replicate t AB.a) :
    ∃ k ≤ i, w₁ = List.replicate k AB.a ∧
      w₂ = List.replicate (i - k) AB.a ++ u ++ List.replicate t AB.a := by
  rw [bCount_eq_zero_iff] at hb1
  have hle : w₁.length ≤ i := by
    by_contra hlt
    have hgt : i < w₁.length := Nat.lt_of_not_ge hlt
    have hget := congrArg (fun l : List AB => l[i]?) hcat
    have hL : (w₁ ++ w₂)[i]? = some AB.a := by
      rw [List.getElem?_append_left hgt, hb1, List.getElem?_replicate, ite_eq_left hgt]
    rcases List.exists_cons_of_ne_nil hu.ne_nil with ⟨c, r, hc⟩
    have hcb : c = AB.b := Option.some.inj (by simpa [hc] using hu.1)
    subst hcb
    have hR : (List.replicate i AB.a ++ u ++ List.replicate t AB.a)[i]? = some AB.b := by
      rw [List.append_assoc, List.getElem?_append_right (by simp)]
      simp [hc]
    rw [hL, hR] at hget
    cases hget
  refine ⟨w₁.length, hle, hb1, ?_⟩
  have hi_eq : i = w₁.length + (i - w₁.length) := (Nat.add_sub_of_le hle).symm
  rw [hb1] at hcat
  rw [hi_eq, List.replicate_add] at hcat
  simp only [List.append_assoc] at hcat
  simpa [List.append_assoc] using List.append_cancel_left hcat

private theorem bCore_decomp_split_zero_right {i t : ℕ} {u : List AB} (hu : IsBCore u)
    {w₁ w₂ : List AB} (hb2 : bCount w₂ = 0)
    (hcat : w₁ ++ w₂ = List.replicate i AB.a ++ u ++ List.replicate t AB.a) :
    ∃ k ≤ t, w₁ = List.replicate i AB.a ++ u ++ List.replicate (t - k) AB.a ∧
      w₂ = List.replicate k AB.a := by
  have hrev : w₂.reverse ++ w₁.reverse =
      List.replicate t AB.a ++ u.reverse ++ List.replicate i AB.a := by
    have h := congrArg List.reverse hcat
    simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
  have hb2' : bCount w₂.reverse = 0 := by simpa [bCount] using hb2
  have hu' : IsBCore u.reverse := ⟨by rw [List.head?_reverse]; exact hu.2,
    by rw [List.getLast?_reverse]; exact hu.1⟩
  obtain ⟨k, hk, h1, h2⟩ := bCore_decomp_split_zero_left hu' hb2' hrev
  refine ⟨k, hk, ?_, ?_⟩
  · have h2r := congrArg List.reverse h2
    simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h2r
  · have h1r := congrArg List.reverse h1
    simpa [List.reverse_replicate] using h1r

private theorem mul_a_sub_one_mul_Q0_0 (P : BinaryParams) {F : FPS AB ℤ}
    {j : ℕ} (hF_lower : ∀ w : List AB, bCount w < j → F.coeff w = 0)
    {u : List AB} (hu : IsBCore u) (hbu : bCount u = j) (i t : ℕ) :
    (F * ((FPS.alpha AB - 1) * Q0_fps P)).coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) =
      (if P.p ≤ t then F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - P.p) AB.a) else 0) -
        F.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) := by
  let w := List.replicate i AB.a ++ u ++ List.replicate t AB.a
  have hbw : bCount w = j := by simp [w, hbu]
  rw [mul_coeff]
  have hsplit : (∑ k : Fin (w.length + 1),
      F.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) =
      ∑ k ∈ Finset.range (t + 1),
        F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - k) AB.a) *
          ((FPS.alpha AB - 1) * Q0_fps P).coeff (List.replicate k AB.a) := by
    have hsum_range : (∑ k : Fin (w.length + 1),
        F.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) =
        ∑ k ∈ Finset.range (w.length + 1),
          F.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        F.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) (w.length + 1)
    rw [hsum_range]
    have hlen : w.length = (List.replicate i AB.a ++ u).length + t := by simp [w]; omega
    have ht_sub : ∀ k ∈ Finset.range (w.length + 1),
        bCount (w.drop k) ≠ 0 → F.coeff (w.take k) = 0 := by
      intro k _ hne
      apply hF_lower
      have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
      rw [hbw] at hsum
      omega
    have hsplit_idx : (Finset.range (w.length + 1)).filter (fun k => bCount (w.drop k) = 0) =
        (Finset.range (t + 1)).image (fun r => w.length - r) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hk_lt, hdrop0⟩
        obtain ⟨r, hr_le, _, hdrop_eq⟩ := bCore_decomp_split_zero_right hu hdrop0
          (List.take_append_drop k w)
        refine ⟨r, by omega, ?_⟩
        have hlen_drop : (w.drop k).length = r := by rw [hdrop_eq, List.length_replicate]
        rw [List.length_drop] at hlen_drop
        omega
      · rintro ⟨r, hr, rfl⟩
        have hr_le : r ≤ t := Nat.lt_succ_iff.mp hr
        refine ⟨by omega, ?_⟩
        have hdrop_eq : w.drop (w.length - r) = List.replicate r AB.a := by
          have h1 : w = (List.replicate i AB.a ++ u) ++ List.replicate t AB.a := rfl
          have hlen1 : (List.replicate i AB.a ++ u).length = w.length - t := by omega
          rw [h1, List.drop_append]
          have hle1 : (List.replicate i AB.a ++ u).length ≤ w.length - r := by
            simp only [w, List.length_append, List.length_replicate] at *; omega
          rw [List.drop_of_length_le hle1, List.nil_append, List.drop_replicate, hlen1]
          congr 1
          simp only [w, List.length_append, List.length_replicate] at *
          omega
        rw [hdrop_eq, bCount_replicate_a]
    calc
      ∑ k ∈ Finset.range (w.length + 1),
          F.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)
          = ∑ k ∈ (Finset.range (w.length + 1)).filter (fun k => bCount (w.drop k) = 0),
              F.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnf => ?_
            have hne : bCount (w.drop k) ≠ 0 := fun h0 =>
              hnf (Finset.mem_filter.mpr ⟨hk, h0⟩)
            rw [ht_sub k hk hne, zero_mul]
      _ = ∑ k ∈ (Finset.range (t + 1)).image (fun r => w.length - r),
            F.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k) := by
          rw [hsplit_idx]
      _ = ∑ r ∈ Finset.range (t + 1),
            F.coeff (w.take (w.length - r)) *
              ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop (w.length - r)) := by
          rw [Finset.sum_image]
          intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
          simp only [w, List.length_append, List.length_replicate] at heq
          omega
      _ = ∑ r ∈ Finset.range (t + 1),
            F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - r) AB.a) *
              ((FPS.alpha AB - 1) * Q0_fps P).coeff (List.replicate r AB.a) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_le : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have htake_eq : w.take (w.length - r) =
              List.replicate i AB.a ++ u ++ List.replicate (t - r) AB.a := by
            have h1 : w = (List.replicate i AB.a ++ u) ++ List.replicate t AB.a := rfl
            have hlen1 : (List.replicate i AB.a ++ u).length ≤ w.length - r := by
              simp only [w, List.length_append, List.length_replicate] at *; omega
            rw [h1, List.take_append, List.take_of_length_le hlen1, List.take_replicate]
            congr 2
            simp only [List.length_append, List.length_replicate]
            omega
          have hdrop_eq : w.drop (w.length - r) = List.replicate r AB.a := by
            have h1 : w = (List.replicate i AB.a ++ u) ++ List.replicate t AB.a := rfl
            have hlen1 : (List.replicate i AB.a ++ u).length ≤ w.length - r := by
              simp only [w, List.length_append, List.length_replicate] at *; omega
            rw [h1, List.drop_append, List.drop_of_length_le hlen1, List.nil_append, List.drop_replicate]
            congr 1
            simp only [List.length_append, List.length_replicate]
            omega
          rw [htake_eq, hdrop_eq]
  have hAQ0 : ∀ r : ℕ, ((FPS.alpha AB - 1) * Q0_fps P).coeff (List.replicate r AB.a) =
      if r = P.p then 1 else if r = 0 then -1 else 0 := by
    intro r
    rw [alpha_sub_one_eq, add_mul, ReutenauerFactorization.add_coeff]
    have hb0 : (FPS.single [AB.b] (1 : ℤ) * Q0_fps P).coeff (List.replicate r AB.a) = 0 := by
      rw [FPS.single_mul_coeff, ite_eq_right]
      rintro ⟨s, hs⟩
      have hb := congrArg bCount hs
      rw [bCount_append, bCount_singleton_b, bCount_replicate_a] at hb
      omega
    rw [hb0, add_zero, sub_mul, one_mul, ReutenauerFactorization.sub_coeff, FPS.single_mul_coeff]
    cases r with
    | zero =>
      have hnp : (0 : ℕ) ≠ P.p := by have := P.p_ge_29; omega
      have hp0 : 0 < P.p := by have := P.p_ge_29; omega
      have hpre_nil : ¬ ([AB.a] <+: List.replicate 0 AB.a) := by
        rintro ⟨_, h⟩; simp at h
      rw [ite_eq_right hpre_nil, Q0_fps_coeff_replicate_a, ite_eq_left hp0, ite_eq_right hnp, ite_eq_left rfl]
      ring
    | succ r' =>
      have hpre : [AB.a] <+: List.replicate (r' + 1) AB.a := by
        rw [List.replicate_succ]; exact List.prefix_append [AB.a] _
      rw [ite_eq_left hpre]
      have hdrop : (List.replicate (r' + 1) AB.a).drop ([AB.a] : List AB).length =
          List.replicate r' AB.a := by
        rw [List.replicate_succ]; simp
      rw [hdrop, one_mul, Q0_fps_coeff_replicate_a, Q0_fps_coeff_replicate_a]
      by_cases hrp : r' + 1 = P.p
      · have hr'_lt : r' < P.p := by omega
        have hr1_nlt : ¬ (r' + 1 < P.p) := by omega
        rw [ite_eq_left hr'_lt, ite_eq_right hr1_nlt, ite_eq_left hrp]
        ring
      · rw [ite_eq_right hrp, ite_eq_right (Nat.succ_ne_zero r')]
        by_cases hlt : r' + 1 < P.p
        · have hlt' : r' < P.p := by omega
          rw [ite_eq_left hlt', ite_eq_left hlt]
          ring
        · have hlt' : ¬ (r' < P.p) := by omega
          rw [ite_eq_right hlt', ite_eq_right hlt]
          ring
  rw [hsplit]
  simp_rw [hAQ0]
  have hsum_split : (∑ k ∈ Finset.range (t + 1),
      F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - k) AB.a) *
        (if k = P.p then (1 : ℤ) else if k = 0 then -1 else 0)) =
      (∑ k ∈ Finset.range (t + 1),
        if k = P.p then F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - k) AB.a) else 0) +
      ∑ k ∈ Finset.range (t + 1),
        if k = 0 then -F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - k) AB.a) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp0 : P.p ≠ 0 := by have := P.p_ge_29; omega
    by_cases hkp : k = P.p
    · subst hkp; simp [hp0]
    · by_cases hk0 : k = 0
      · subst hk0; simp [hp0.symm]
      · simp [hkp, hk0]
  rw [hsum_split]
  have hp_sum : (∑ k ∈ Finset.range (t + 1),
      if k = P.p then F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - k) AB.a) else 0) =
      if P.p ≤ t then F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - P.p) AB.a) else 0 := by
    by_cases hp_le : P.p ≤ t
    · rw [ite_eq_left hp_le, Finset.sum_eq_single P.p]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le)) hmem
    · rw [ite_eq_right hp_le, Finset.sum_eq_zero]
      intro k hk
      rw [Finset.mem_range] at hk
      simp [show k ≠ P.p by omega]
  have h0_sum : (∑ k ∈ Finset.range (t + 1),
      if k = 0 then -F.coeff (List.replicate i AB.a ++ u ++ List.replicate (t - k) AB.a) else 0) =
      -F.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos t)) hmem
  rw [hp_sum, h0_sum]
  ring

private theorem P0_0_mul_a_sub_one_mul (P : BinaryParams) {G : FPS AB ℤ}
    {j : ℕ} (hG_lower : ∀ w : List AB, bCount w < j → G.coeff w = 0)
    {u : List AB} (hu : IsBCore u) (hbu : bCount u = j) (i t : ℕ) :
    (P0_fps P * ((FPS.alpha AB - 1) * G)).coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) =
      (if 0 < i then G.coeff (List.replicate (i - 1) AB.a ++ u ++ List.replicate t AB.a) else 0) -
        G.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) := by
  let w := List.replicate i AB.a ++ u ++ List.replicate t AB.a
  have hbw : bCount w = j := by simp [w, hbu]
  rw [mul_coeff]
  have hsplit : (∑ k : Fin (w.length + 1),
      (P0_fps P).coeff (w.take k) * ((FPS.alpha AB - 1) * G).coeff (w.drop k)) =
      ((FPS.alpha AB - 1) * G).coeff w := by
    have hsum_range : (∑ k : Fin (w.length + 1),
        (P0_fps P).coeff (w.take k) * ((FPS.alpha AB - 1) * G).coeff (w.drop k)) =
        ∑ k ∈ Finset.range (w.length + 1),
          (P0_fps P).coeff (w.take k) * ((FPS.alpha AB - 1) * G).coeff (w.drop k) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (P0_fps P).coeff (w.take k) * ((FPS.alpha AB - 1) * G).coeff (w.drop k)) (w.length + 1)
    rw [hsum_range, Finset.sum_eq_single 0]
    · simp [P0_fps_coeff_nil]
    · intro k hk hk0
      by_cases hbk : bCount (w.take k) = 0
      · rw [bCount_eq_zero_iff] at hbk
        have htake_len : (w.take k).length ≠ 0 := by
          rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
          exact hk0
        rw [hbk, P0_fps_coeff_replicate_a, ite_eq_right htake_len, zero_mul]
      · have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
        rw [hbw] at hsum
        have hdrop_lt : bCount (w.drop k) < j := by omega
        have hA1G : ((FPS.alpha AB - 1) * G).coeff (w.drop k) = 0 := by
          rw [mul_coeff, Finset.sum_eq_zero]
          intro r _
          have hsum2 := decomp_take_drop_bCount_sum (List.take_append_drop r (w.drop k))
          have hG0 : G.coeff ((w.drop k).drop r) = 0 := hG_lower _ (by omega)
          rw [hG0, mul_zero]
        rw [hA1G, mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos w.length)) hmem
  rw [hsplit, alpha_sub_one_eq, add_mul, ReutenauerFactorization.add_coeff]
  have hb0 : (FPS.single [AB.b] (1 : ℤ) * G).coeff w = 0 := by
    rw [FPS.single_mul_coeff]
    split_ifs with hpre
    · rcases hpre with ⟨s, hs⟩
      have hdrop_lt : bCount (w.drop ([AB.b] : List AB).length) < j := by
        have hb := congrArg bCount hs
        rw [bCount_append, bCount_singleton_b, hbw] at hb
        have : w.drop ([AB.b] : List AB).length = s := by rw [← hs, List.drop_left]
        rw [this]
        omega
      rw [hG_lower _ hdrop_lt, mul_zero]
    · rfl
  rw [hb0, add_zero, sub_mul, one_mul, ReutenauerFactorization.sub_coeff, FPS.single_mul_coeff]
  cases i with
  | zero =>
    simp only [w, List.replicate_zero, List.nil_append, lt_self_iff_false, ↓reduceIte, zero_sub]
    have hnpre : ¬ ([AB.a] <+: u ++ List.replicate t AB.a) := by
      rintro ⟨s, hs⟩
      have hhd := congrArg List.head? hs
      rcases List.exists_cons_of_ne_nil hu.ne_nil with ⟨c, r, hcr⟩
      have hcb : c = AB.b := Option.some.inj (by simpa [hcr] using hu.1)
      subst hcb
      rw [hcr] at hhd
      simp at hhd
    rw [ite_eq_right hnpre]
    ring
  | succ i' =>
    have hpre : [AB.a] <+: w := by
      simp only [w, List.replicate_succ, List.cons_append]
      exact ⟨_, rfl⟩
    rw [ite_eq_left hpre, one_mul]
    have hdrop : w.drop ([AB.a] : List AB).length =
        List.replicate i' AB.a ++ u ++ List.replicate t AB.a := by
      simp [w, List.replicate_succ]
    rw [hdrop]
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    rfl

private theorem ΔP_mul_ΔQ_bCount_eq_zero
    {ΔP ΔQ : FPS AB ℤ} {j : ℕ} (hj1 : 1 ≤ j)
    (hΔP_lower : ∀ w : List AB, bCount w < j → ΔP.coeff w = 0)
    (hΔQ_lower : ∀ w : List AB, bCount w < j → ΔQ.coeff w = 0)
    {w : List AB} (hbw : bCount w = j) :
    (ΔP * (FPS.alpha AB - 1) * ΔQ).coeff w = 0 := by
  rw [mul_coeff, Finset.sum_eq_zero]
  intro k _
  by_cases h1 : bCount (w.take k) < j
  · rw [mul_coeff, Finset.sum_eq_zero, zero_mul]
    intro r _
    have hsum2 := decomp_take_drop_bCount_sum (List.take_append_drop r (w.take k))
    rw [hΔP_lower _ (by omega), zero_mul]
  · have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
    rw [hbw] at hsum
    have h2 : bCount (w.drop k) < j := by omega
    rw [hΔQ_lower _ h2, mul_zero]

private theorem ΔP_slice_eq_ΔQ_slice {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)} (hCfin : C.Finite)
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j < P.r)
    (hlower : ∀ w : List AB, bCount w < j →
      PF.coeff w = (P0_fps P).coeff w ∧ QF.coeff w = (Q0_fps P).coeff w)
    {u : List AB} (hu : IsBCore u) (hbu : bCount u = j) :
    ∃ K : Polynomial (Polynomial ℤ),
      sliceBPoly (hPF.sub (P0_fps_isPoly P)) u = Polynomial.C (1 - Polynomial.X) * K ∧
      sliceBPoly (hQF.sub (Q0_fps_isPoly P)) u = (Polynomial.X ^ P.p - 1) * K := by
  have hp_pos : 1 ≤ P.p := by have := P.p_ge_29; omega
  have hC_eq_G := bSlice_C_eq_G_of_lower_eq hCfin hD_sub hPF hQF hfac hj1 hjr hlower
  let ΔP := PF - P0_fps P
  let ΔQ := QF - Q0_fps P
  have hΔP_lower : ∀ w : List AB, bCount w < j → ΔP.coeff w = 0 := fun w hw => by
    simp [ΔP, (hlower w hw).1]
  have hΔQ_lower : ∀ w : List AB, bCount w < j → ΔQ.coeff w = 0 := fun w hw => by
    simp [ΔQ, (hlower w hw).2]
  have heq : sliceBPoly (hPF.sub (P0_fps_isPoly P)) u * (Polynomial.X ^ P.p - 1) +
      Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * sliceBPoly (hQF.sub (Q0_fps_isPoly P)) u = 0 := by
    ext t i
    let w := List.replicate i AB.a ++ u ++ List.replicate t AB.a
    have hbw : bCount w = j := by simp [w, hbu]
    have hdiff_fps : (FPS.char C : FPS AB ℤ) - FPS.char (G_set P : Set (List AB)) =
        ΔP * ((FPS.alpha AB - 1) * Q0_fps P) +
        P0_fps P * ((FPS.alpha AB - 1) * ΔQ) +
        ΔP * (FPS.alpha AB - 1) * ΔQ := by
      have h1 : (FPS.char C : FPS AB ℤ) - FPS.char (G_set P : Set (List AB)) =
          (FPS.char C - 1) - (FPS.char (G_set P : Set (List AB)) - 1) := by abel
      rw [h1, hfac, G_set_factorization]
      dsimp [ΔP, ΔQ]
      noncomm_ring
    have hlhs0 : ((FPS.char C : FPS AB ℤ) - FPS.char (G_set P : Set (List AB))).coeff w = 0 := by
      classical
      rw [ReutenauerFactorization.sub_coeff, FPS.char_coeff, FPS.char_coeff, Finset.mem_coe,
        hC_eq_G w hbw, sub_self]
    have hrhs := congrArg (fun F : FPS AB ℤ => F.coeff w) hdiff_fps
    rw [hlhs0, ReutenauerFactorization.add_coeff, ReutenauerFactorization.add_coeff,
      mul_a_sub_one_mul_Q0_0 P hΔP_lower hu hbu i t,
      P0_0_mul_a_sub_one_mul P hΔQ_lower hu hbu i t,
      ΔP_mul_ΔQ_bCount_eq_zero hj1 hΔP_lower hΔQ_lower hbw, add_zero] at hrhs
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_add,
      sliceBPoly_mul_X_pow_sub_one_coeff, sliceBPoly_C_X_sub_one_mul_coeff,
      sliceBPoly_coeff_coeff, sliceBPoly_coeff_coeff, sliceBPoly_coeff_coeff,
      sliceBPoly_coeff_coeff]
    exact hrhs.symm
  exact gauge_split_of_mul_eq_zero hp_pos heq

private theorem sliceBPoly_ΔP_ΔQ_bounds {P : BinaryParams}
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (_hPF_deg : PF.deg = P.p + 2 * (2 * P.r) - 1)
    (hQF_deg : QF.deg = P.p + (2 * P.r) - 1)
    {j : ℕ} (hj1 : 1 ≤ j)
    {u : List AB} (hu : IsBCore u) (hbu : bCount u = j)
    {K : Polynomial (Polynomial ℤ)}
    (hKP : sliceBPoly (hPF.sub (P0_fps_isPoly P)) u = Polynomial.C (1 - Polynomial.X) * K)
    (hKQ : sliceBPoly (hQF.sub (Q0_fps_isPoly P)) u = (Polynomial.X ^ P.p - 1) * K) :
    (K ≠ 0 → u.length + totalDeg K ≤ 2 * P.r - 1) ∧
    (∀ i t : ℕ, (PF - P0_fps P).coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ≠ 0 →
      u.length ≤ 2 * P.r - 1 ∧ i ≤ 2 * P.r - 1 ∧ t ≤ 2 * P.r - 2 ∧
        i + u.length + t ≤ 2 * P.r) ∧
    (∀ i t : ℕ, (QF - Q0_fps P).coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ≠ 0 →
      u.length ≤ 2 * P.r - 1 ∧ i ≤ 2 * P.r - 2 ∧ i + u.length ≤ 2 * P.r - 1) := by
  have hr : 4 ≤ P.r := P.hr
  have hk : 8 ≤ 2 * P.r := P.k_ge_8
  have hp : 29 ≤ P.p := P.p_ge_29
  have hp3k : 3 * (2 * P.r) ≤ P.p := P.three_k_le_p
  have hu_len1 : 1 ≤ u.length := List.length_pos_iff.mpr hu.ne_nil
  have hK_bound : K ≠ 0 → u.length + totalDeg K ≤ 2 * P.r - 1 := by
    intro hK_ne
    obtain ⟨i₁, t₁, hit, hcoeff_ne⟩ := exists_monomial_totalDeg hK_ne
    have hK_0 : (K.coeff (P.p + t₁)).coeff i₁ = 0 := by
      apply coeff_eq_zero_of_totalDeg_lt
      rw [← hit]
      omega
    have hΔQ_ne : (QF - Q0_fps P).coeff
        (List.replicate i₁ AB.a ++ u ++ List.replicate (P.p + t₁) AB.a) ≠ 0 := by
      rw [← sliceBPoly_coeff_coeff (hQF.sub (Q0_fps_isPoly P)) u i₁ (P.p + t₁), hKQ,
        mul_comm (Polynomial.X ^ P.p - 1) K, sliceBPoly_mul_X_pow_sub_one_coeff,
        hK_0, ite_eq_left (by omega), Nat.add_sub_cancel_left, sub_zero]
      exact hcoeff_ne
    have hQ0_0 : (Q0_fps P).coeff (List.replicate i₁ AB.a ++ u ++ List.replicate (P.p + t₁) AB.a) = 0 := by
      by_cases hj2 : 2 ≤ j
      · apply Q0_fps_coeff_bCount_ge_two
        simp [hbu, hj2]
      · have hj_eq1 : j = 1 := by omega
        have hu_eq : u = [AB.b] := isBCore_eq_singleton_b_of_bCount_one hu (by omega)
        subst hu_eq
        rw [Q0_fps_coeff_bCount_one, ite_eq_right]
        rintro ⟨_, ht⟩
        omega
    have hQF_ne : QF.coeff (List.replicate i₁ AB.a ++ u ++ List.replicate (P.p + t₁) AB.a) ≠ 0 := by
      intro h0
      apply hΔQ_ne
      rw [ReutenauerFactorization.sub_coeff, h0, hQ0_0, sub_zero]
    have hsupp := (FPS.mem_suppFinset hQF).mpr hQF_ne
    have hle := Finset.le_sup (f := List.length) hsupp
    have hdeg_eq : (FPS.suppFinset hQF).sup List.length = QF.deg := by rw [FPS.deg, dite_eq_left hQF]
    rw [hdeg_eq, hQF_deg] at hle
    simp only [List.length_append, List.length_replicate] at hle
    omega
  refine ⟨hK_bound, ?_, ?_⟩
  · intro i t hne
    have hK_ne : K ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hKP
      apply hne
      rw [← sliceBPoly_coeff_coeff (hPF.sub (P0_fps_isPoly P)) u i t, hKP]
      simp
    have hKD := hK_bound hK_ne
    rw [← sliceBPoly_coeff_coeff (hPF.sub (P0_fps_isPoly P)) u i t, hKP,
      sliceBPoly_C_one_sub_X_mul_coeff] at hne
    by_cases h1 : (K.coeff t).coeff i ≠ 0
    · have := le_totalDeg_of_coeff_ne_zero h1
      omega
    · have h2 : (if 0 < i then (K.coeff t).coeff (i - 1) else 0) ≠ 0 := by
        intro h0
        apply hne
        rw [not_not.mp h1, h0, sub_zero]
      split_ifs at h2 with hi_pos
      · have := le_totalDeg_of_coeff_ne_zero h2
        omega
      · exact absurd rfl h2
  · intro i t hne
    have hK_ne : K ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hKQ
      apply hne
      rw [← sliceBPoly_coeff_coeff (hQF.sub (Q0_fps_isPoly P)) u i t, hKQ]
      simp
    have hKD := hK_bound hK_ne
    rw [← sliceBPoly_coeff_coeff (hQF.sub (Q0_fps_isPoly P)) u i t, hKQ,
      mul_comm (Polynomial.X ^ P.p - 1) K, sliceBPoly_mul_X_pow_sub_one_coeff] at hne
    by_cases h1 : (K.coeff t).coeff i ≠ 0
    · have := le_totalDeg_of_coeff_ne_zero h1
      omega
    · have h2 : (if P.p ≤ t then (K.coeff (t - P.p)).coeff i else 0) ≠ 0 := by
        intro h0
        apply hne
        rw [h0, not_not.mp h1, sub_zero]
      split_ifs at h2 with ht_ge
      · have := le_totalDeg_of_coeff_ne_zero h2
        omega
      · exact absurd rfl h2

-- Helper: count of `b`'s in a substring of a word, or length of suffix of `a`'s before last `b`.
private theorem trailing_a_run_G_set_le {P : BinaryParams} {w : List AB}
    (hw : w ∈ G_set P) (hb2 : 2 ≤ bCount w) {i t : ℕ} {u : List AB} (hu : IsBCore u)
    (heq : w = List.replicate i AB.a ++ u ++ List.replicate t AB.a) :
    t ≤ P.p + 2 * P.r - 2 := by
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  have hp : 29 ≤ P.p := P.p_ge_29
  have hB0_trail : ∀ w₀ ∈ B0_set P, 1 ≤ bCount w₀ → ∀ i₀ t₀ : ℕ, ∀ u₀ : List AB,
      IsBCore u₀ → w₀ = List.replicate i₀ AB.a ++ u₀ ++ List.replicate t₀ AB.a →
      t₀ ≤ P.p + 2 * P.r - 2 := by
    intro w₀ hw₀ hb0 i₀ t₀ u₀ hu₀ heq₀
    rcases mem_B0_set.mp hw₀ with rfl | rfl | ⟨hx, _⟩
    · rw [bCount_replicate_a] at hb0; omega
    · have h1 : List.replicate P.p AB.a ++ [AB.b] ++ List.replicate (2 * P.r - 1) AB.a =
          List.replicate i₀ AB.a ++ u₀ ++ List.replicate t₀ AB.a := by
        simpa [hWord, zWord, List.append_assoc] using heq₀
      have hc := bCore_decomp_unique IsBCore.singleton_b hu₀ h1
      rw [← hc.2.2]
      omega
    · rcases mem_B0_xWords.mp hx with ⟨x, hxX, m, hm, rfl | rfl⟩
      · have hx_mem := (Finset.mem_erase.mp hxX).2
        have hx_ne := (Finset.mem_erase.mp hxX).1
        rcases mem_X_set.mp hx_mem with rfl | ⟨v, hv, rfl⟩
        · exact absurd rfl hx_ne
        · have hv_len : v.length = 2 * P.r - 1 := hv
          have ht₀_le : t₀ ≤ v.length + m := by
            have hrev := congrArg List.reverse heq₀
            simp only [List.reverse_append, List.reverse_replicate, List.append_assoc] at hrev
            by_contra hgt
            have hgt' : v.length + m < t₀ := Nat.lt_of_not_ge hgt
            have hidx : (List.replicate t₀ AB.a ++ (u₀.reverse ++ List.replicate i₀ AB.a))[v.length + m]? =
                some AB.a := by
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hgt']
            have hidx2 : (List.replicate m AB.a ++ (AB.b :: v).reverse)[v.length + m]? = some AB.b := by
              rw [List.reverse_cons, ← List.append_assoc]
              have hlen1 : (List.replicate m AB.a ++ v.reverse).length = m + v.length := by simp
              rw [List.getElem?_append_right (by omega)]
              simp [Nat.add_comm]
            rw [← hrev, hidx2] at hidx
            cases hidx
          omega
      · have hrev := congrArg List.reverse heq₀
        simp only [List.reverse_append, List.reverse_replicate, List.append_assoc] at hrev
        have ht₀_le : t₀ ≤ 2 * P.r - 1 := by
          by_contra hgt
          have hgt' : 2 * P.r - 1 < t₀ := Nat.lt_of_not_ge hgt
          have hidx : (List.replicate t₀ AB.a ++ (u₀.reverse ++ List.replicate i₀ AB.a))[2 * P.r - 1]? =
              some AB.a := by
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hgt']
          have hidx2 : ((zWord (2 * P.r)).reverse ++ (List.replicate m AB.a ++ x.reverse))[2 * P.r - 1]? =
              some AB.b := by
            rw [zWord, List.reverse_cons, List.reverse_replicate, List.append_assoc]
            rw [List.getElem?_append_right (by simp)]
            simp
          rw [← hrev, hidx2] at hidx
          cases hidx
        omega
  rw [G_set, Finset.mem_union] at hw
  rcases hw with hw1 | hw2
  · exact hB0_trail w (Finset.mem_erase.mp hw1).2 (by omega) i t u hu heq
  · simp only [Finset.mem_image] at hw2
    rcases hw2 with ⟨w₀, hw₀, rfl⟩
    have hb0 : 1 ≤ bCount w₀ := by
      have := congrArg bCount heq
      rw [bCount_append, bCount_hWord, bCount_bCore_decomp] at this
      rw [bCount_append, bCount_hWord] at hb2
      omega
    obtain ⟨i₀, t₀, u₀, hu₀, hw₀_eq⟩ := exists_bCore_decomp hb0
    have hsame : List.replicate i AB.a ++ u ++ List.replicate t AB.a =
        (hWord P ++ List.replicate i₀ AB.a) ++ u₀ ++ List.replicate t₀ AB.a := by
      rw [← heq, hw₀_eq]
      simp [List.append_assoc]
    have hrev := congrArg List.reverse hsame
    simp only [List.reverse_append, List.reverse_replicate, List.append_assoc] at hrev
    have ht_eq : t = t₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hidx := congrArg (fun l : List AB => l[t]?) hrev
        have hL : (List.replicate t AB.a ++ (u.reverse ++ List.replicate i AB.a))[t]? = some AB.b := by
          rw [List.getElem?_append_right (by simp)]
          have hlast : u.reverse.head? = some AB.b := by rw [List.head?_reverse]; exact hu.2
          rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hu.ne_nil) with ⟨c, r, hcr⟩
          have hcb : c = AB.b := by
            rw [hcr, List.head?_cons] at hlast
            exact Option.some.inj hlast
          subst hcb
          simp [hcr]
        have hR : (List.replicate t₀ AB.a ++ (u₀.reverse ++ (List.replicate i₀ AB.a ++ (hWord P).reverse)))[t]? =
            some AB.a := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hlt]
        rw [hL, hR] at hidx
        cases hidx
      · have hidx := congrArg (fun l : List AB => l[t₀]?) hrev
        have hL : (List.replicate t AB.a ++ (u.reverse ++ List.replicate i AB.a))[t₀]? = some AB.a := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hgt]
        have hR : (List.replicate t₀ AB.a ++ (u₀.reverse ++ (List.replicate i₀ AB.a ++ (hWord P).reverse)))[t₀]? =
            some AB.b := by
          rw [List.getElem?_append_right (by simp)]
          have hlast : u₀.reverse.head? = some AB.b := by rw [List.head?_reverse]; exact hu₀.2
          rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hu₀.ne_nil) with ⟨c, r, hcr⟩
          have hcb : c = AB.b := by
            rw [hcr, List.head?_cons] at hlast
            exact Option.some.inj hlast
          subst hcb
          simp [hcr]
        rw [hL, hR] at hidx
        cases hidx
    rw [ht_eq]
    exact hB0_trail w₀ hw₀ hb0 i₀ t₀ u₀ hu₀ hw₀_eq

private theorem G_set_mem_of_a_pos_initial_a_lt_p {P : BinaryParams}
    {i : ℕ} (hi1 : 1 ≤ i) (hip : i < P.p) {u : List AB} (hu : IsBCore u) (t : ℕ) :
    List.replicate i AB.a ++ u ++ List.replicate t AB.a ∉ G_set P := by
  intro hw
  let w := List.replicate i AB.a ++ u ++ List.replicate t AB.a
  change w ∈ G_set P at hw
  have hhd : w.head? = some AB.a := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨i', hi'⟩
    simp [w, hi', List.replicate_succ]
  have hw_b : 1 ≤ bCount w := by
    simp [w, hu.bCount_pos]
  rw [G_set, Finset.mem_union] at hw
  rcases hw with hw1 | hw2
  · have hwB := (Finset.mem_erase.mp hw1).2
    have hw_neh := (Finset.mem_erase.mp hw1).1
    rcases mem_B0_set.mp hwB with hpa | hh | ⟨hx, _⟩
    · rw [hpa, bCount_replicate_a] at hw_b; omega
    · exact absurd hh hw_neh
    · obtain ⟨v, hv⟩ := B0_xWords_head_b hx
      rw [hv] at hhd
      simp at hhd
  · simp only [Finset.mem_image] at hw2
    rcases hw2 with ⟨w₀, _, hw₀⟩
    have hget := congrArg (fun l : List AB => l[i]?) hw₀
    have hL : (hWord P ++ w₀)[i]? = some AB.a := by
      rw [hWord, List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate, ite_eq_left hip]
    rcases List.exists_cons_of_ne_nil hu.ne_nil with ⟨c, r, hcr⟩
    have hcb : c = AB.b := Option.some.inj (by simpa [hcr] using hu.1)
    subst hcb
    have hR : w[i]? = some AB.b := by
      rw [show w = List.replicate i AB.a ++ (AB.b :: (r ++ List.replicate t AB.a)) by
        simp [w, hcr, List.append_assoc], List.getElem?_append_right (by simp)]
      simp
    rw [hL, hR] at hget
    cases hget

private theorem replicate_a_cons_b_eq_iff {s₁ s₂ : ℕ} {r₁ r₂ : List AB}
    (h : List.replicate s₁ AB.a ++ AB.b :: r₁ = List.replicate s₂ AB.a ++ AB.b :: r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hs : s₁ = s₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l : List AB => l[s₁]?) h
      have hL : (List.replicate s₁ AB.a ++ AB.b :: r₁)[s₁]? = some AB.b := by
        rw [List.getElem?_append_right (by simp)]
        simp
      have hR : (List.replicate s₂ AB.a ++ AB.b :: r₂)[s₁]? = some AB.a := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hlt]
      rw [hL, hR] at hget
      cases hget
    · have hget := congrArg (fun l : List AB => l[s₂]?) h
      have hL : (List.replicate s₁ AB.a ++ AB.b :: r₁)[s₂]? = some AB.a := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left hgt]
      have hR : (List.replicate s₂ AB.a ++ AB.b :: r₂)[s₂]? = some AB.b := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hL, hR] at hget
      cases hget
  subst hs
  have h1 := List.append_cancel_left h
  exact ⟨rfl, (List.cons.inj h1).2⟩

private theorem last_two_b_gap_unique {pre₁ pre₂ : List AB} {g₁ g₂ s₁ s₂ : ℕ}
    (h : pre₁ ++ [AB.b] ++ List.replicate g₁ AB.a ++ [AB.b] ++ List.replicate s₁ AB.a =
         pre₂ ++ [AB.b] ++ List.replicate g₂ AB.a ++ [AB.b] ++ List.replicate s₂ AB.a) :
    g₁ = g₂ ∧ s₁ = s₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.nil_append,
    List.reverse_replicate, List.append_assoc, List.cons_append] at hrev
  have h1 : List.replicate s₁ AB.a ++ AB.b :: (List.replicate g₁ AB.a ++ AB.b :: pre₁.reverse) =
      List.replicate s₂ AB.a ++ AB.b :: (List.replicate g₂ AB.a ++ AB.b :: pre₂.reverse) := by
    simpa [List.append_assoc] using hrev
  obtain ⟨hs, hrest⟩ := replicate_a_cons_b_eq_iff h1
  obtain ⟨hg, _⟩ := replicate_a_cons_b_eq_iff hrest
  exact ⟨hg, hs⟩

private theorem exists_last_two_b_decomp {u : List AB} (hu : IsBCore u) (hb2 : 2 ≤ bCount u) :
    ∃ pre : List AB, ∃ g : ℕ,
      u = pre ++ [AB.b] ++ List.replicate g AB.a ++ [AB.b] := by
  have hdrop_u : u = u.dropLast ++ [AB.b] := by
    have heq := List.dropLast_append_getLast hu.ne_nil
    have hget : u.getLast hu.ne_nil = AB.b := by
      have := List.getLast?_eq_some_getLast hu.ne_nil
      rw [hu.2] at this
      exact Option.some.inj this.symm
    rw [hget] at heq
    exact heq.symm
  have hdl_b : 1 ≤ bCount u.dropLast := by
    have hb_eq := congrArg bCount hdrop_u
    rw [bCount_append, bCount_singleton_b] at hb_eq
    omega
  obtain ⟨i₀, g, u₀, hu₀, hdl_eq⟩ := exists_bCore_decomp hdl_b
  have hdrop_u0 : u₀ = u₀.dropLast ++ [AB.b] := by
    have heq := List.dropLast_append_getLast hu₀.ne_nil
    have hget : u₀.getLast hu₀.ne_nil = AB.b := by
      have := List.getLast?_eq_some_getLast hu₀.ne_nil
      rw [hu₀.2] at this
      exact Option.some.inj this.symm
    rw [hget] at heq
    exact heq.symm
  refine ⟨List.replicate i₀ AB.a ++ u₀.dropLast, g, ?_⟩
  conv_lhs => rw [hdrop_u, hdl_eq, hdrop_u0]
  simp [List.append_assoc]

private theorem split_at_last_b {j : ℕ} {u : List AB} (hu : IsBCore u) (hb_u : bCount u = j)
    {M i s : ℕ} {w₁ w₂ : List AB} (hb1 : bCount w₁ = j) (_hb2 : bCount w₂ = 1)
    (hcat : w₁ ++ w₂ = List.replicate i AB.a ++ u ++ List.replicate M AB.a ++ [AB.b] ++ List.replicate s AB.a) :
    ∃ r₁ r₂ : ℕ, r₁ + r₂ = M ∧
      w₁ = List.replicate i AB.a ++ u ++ List.replicate r₁ AB.a ∧
      w₂ = List.replicate r₂ AB.a ++ [AB.b] ++ List.replicate s AB.a := by
  let P₁ := List.replicate i AB.a ++ u
  let P₂ := [AB.b] ++ List.replicate s AB.a
  have hP₁_b : bCount P₁ = j := by simp [P₁, hb_u]
  have hP₁_last : P₁ = P₁.dropLast ++ [AB.b] := by
    have hne : P₁ ≠ [] := by simp [P₁, hu.ne_nil]
    have heq := List.dropLast_append_getLast hne
    have hget : P₁.getLast hne = AB.b := by
      have hgl : P₁.getLast? = some AB.b := by
        dsimp [P₁]
        rw [List.getLast?_append_of_ne_nil _ hu.ne_nil]
        exact hu.2
      have := List.getLast?_eq_some_getLast hne
      rw [hgl] at this
      exact Option.some.inj this.symm
    rw [hget] at heq
    exact heq.symm
  have hlen_ge : P₁.length ≤ w₁.length := by
    by_contra hlt
    have hlt' : w₁.length < P₁.length := Nat.lt_of_not_ge hlt
    have hpre : w₁ <+: P₁.dropLast := by
      have hcat' : P₁ ++ List.replicate M AB.a ++ P₂ = w₁ ++ w₂ := by
        simpa [P₁, P₂, List.append_assoc] using hcat.symm
      have htake_P₁ : w₁ = (P₁ ++ List.replicate M AB.a ++ P₂).take w₁.length := by
        rw [hcat']
        simp
      have h1 : w₁ = P₁.take w₁.length := by
        calc
          w₁ = (P₁ ++ List.replicate M AB.a ++ P₂).take w₁.length := htake_P₁
          _ = P₁.take w₁.length := by
            rw [List.append_assoc, List.take_append_of_le_length hlt'.le]
      have hdl_le : w₁.length ≤ P₁.dropLast.length := by
        have : P₁.dropLast.length + 1 = P₁.length := by
          have := congrArg List.length hP₁_last
          simp only [List.length_append, List.length_singleton] at this
          omega
        omega
      rw [h1]
      conv_lhs => rw [hP₁_last]
      rw [List.take_append_of_le_length hdl_le]
      exact List.take_prefix _ _
    rcases hpre with ⟨t, ht⟩
    have hb_dl : bCount P₁.dropLast + 1 = j := by
      have := congrArg bCount hP₁_last
      rw [hP₁_b] at this
      rw [bCount_append, bCount_singleton_b] at this
      exact this.symm
    have hb_w1 : bCount w₁ ≤ bCount P₁.dropLast := by
      have := congrArg bCount ht
      rw [bCount_append] at this
      omega
    omega
  have hlen_le : w₁.length ≤ (P₁ ++ List.replicate M AB.a).length := by
    by_contra hlt
    have hlt' : (P₁ ++ List.replicate M AB.a).length + 1 ≤ w₁.length := Nat.lt_of_not_ge hlt
    have hpre : (P₁ ++ List.replicate M AB.a ++ [AB.b]) <+: w₁ := by
      have hcat' : w₁ ++ w₂ = (P₁ ++ List.replicate M AB.a ++ [AB.b]) ++ List.replicate s AB.a := by
        simpa [P₁, List.append_assoc] using hcat
      have hlen_b : (P₁ ++ List.replicate M AB.a ++ [AB.b]).length ≤ w₁.length := by
        simp only [List.length_append, List.length_singleton] at hlt' ⊢
        exact hlt'
      have htake : (P₁ ++ List.replicate M AB.a ++ [AB.b]) =
          (w₁ ++ w₂).take (P₁ ++ List.replicate M AB.a ++ [AB.b]).length := by
        rw [hcat', List.take_left]
      rw [List.take_append_of_le_length hlen_b] at htake
      rw [htake]
      exact List.take_prefix _ _
    rcases hpre with ⟨t, ht⟩
    have hb_ge := congrArg bCount ht
    rw [bCount_append, bCount_append, bCount_append, hP₁_b, bCount_replicate_a,
      bCount_singleton_b] at hb_ge
    omega
  set r₁ := w₁.length - P₁.length
  set r₂ := M - r₁
  have hr12 : r₁ + r₂ = M := by
    simp only [List.length_append, List.length_replicate] at hlen_le
    omega
  have hw₁_eq : w₁ = P₁ ++ List.replicate r₁ AB.a := by
    have hcat' : w₁ ++ w₂ = (P₁ ++ List.replicate M AB.a) ++ P₂ := by
      simpa [P₁, P₂, List.append_assoc] using hcat
    have htake := congrArg (List.take w₁.length) hcat'
    rw [List.take_left, List.take_append_of_le_length hlen_le,
      List.take_append, List.take_of_length_le hlen_ge, List.take_replicate,
      Nat.min_eq_left (by simp only [List.length_append, List.length_replicate] at hlen_le; omega)] at htake
    exact htake
  have hw₂_eq : w₂ = List.replicate r₂ AB.a ++ P₂ := by
    have hcat' : P₁ ++ List.replicate r₁ AB.a ++ w₂ =
        P₁ ++ List.replicate r₁ AB.a ++ (List.replicate r₂ AB.a ++ P₂) := by
      calc
        P₁ ++ List.replicate r₁ AB.a ++ w₂ = w₁ ++ w₂ := by rw [← hw₁_eq]
        _ = P₁ ++ List.replicate M AB.a ++ P₂ := by simpa [P₁, P₂, List.append_assoc] using hcat
        _ = P₁ ++ (List.replicate r₁ AB.a ++ List.replicate r₂ AB.a) ++ P₂ := by
          rw [← List.replicate_add, hr12]
        _ = P₁ ++ List.replicate r₁ AB.a ++ (List.replicate r₂ AB.a ++ P₂) := by
          simp only [List.append_assoc]
    exact List.append_cancel_left hcat'
  exact ⟨r₁, r₂, hr12, hw₁_eq, by simpa [P₂, List.append_assoc] using hw₂_eq⟩

private theorem ΔP_mul_A1_Q0_next_slice {P : BinaryParams}
    {ΔP : FPS AB ℤ} {j : ℕ}
    (hΔP_lower : ∀ w : List AB, bCount w < j → ΔP.coeff w = 0)
    (hΔP_trail : ∀ (i t : ℕ) (u : List AB), IsBCore u → bCount u = j →
      ΔP.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ≠ 0 → t ≤ 2 * P.r - 2)
    {u : List AB} (hu : IsBCore u) (hbu : bCount u = j) {t : ℕ}
    (i s : ℕ) :
    let u' := u ++ List.replicate (P.p + t) AB.a ++ [AB.b]
    (ΔP * ((FPS.alpha AB - 1) * Q0_fps P)).coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) =
      (if s = 2 * P.r - 1 then ΔP.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) else 0) +
      ((if P.p ≤ s then ΔP.coeff (List.replicate i AB.a ++ u' ++ List.replicate (s - P.p) AB.a) else 0) -
        ΔP.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a)) := by
  intro u'
  have hr : 4 ≤ P.r := P.hr
  have hk : 8 ≤ 2 * P.r := P.k_ge_8
  have hp : 29 ≤ P.p := P.p_ge_29
  have hu' : IsBCore u' := hu.append_a_b (P.p + t)
  have hbu' : bCount u' = j + 1 := by simp [u', hbu]
  let w := List.replicate i AB.a ++ u' ++ List.replicate s AB.a
  have hbw : bCount w = j + 1 := by simp [w, hbu']
  have hw_eq : w = List.replicate i AB.a ++ u ++ List.replicate (P.p + t) AB.a ++ [AB.b] ++
      List.replicate s AB.a := by
    simp [w, u', List.append_assoc]
  rw [mul_coeff]
  -- Split indices by bCount (w.drop k) = 0 vs = 1 vs ≥ 2
  let S0 : Finset (Fin (w.length + 1)) := Finset.univ.filter (fun k : Fin (w.length + 1) => bCount (w.drop k) = 0)
  let S1 : Finset (Fin (w.length + 1)) := Finset.univ.filter (fun k : Fin (w.length + 1) => bCount (w.drop k) = 1)
  have hsum_split : (∑ k : Fin (w.length + 1),
      ΔP.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) =
      (∑ k ∈ S0, ΔP.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) +
      (∑ k ∈ S1, ΔP.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro k hk0 hk1
      simp only [S0, S1, Finset.mem_filter] at hk0 hk1
      omega
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hkn => ?_
    have hge2 : 2 ≤ bCount (w.drop k) := by
      by_contra hlt
      have h01 : bCount (w.drop k) = 0 ∨ bCount (w.drop k) = 1 := by omega
      apply hkn
      rcases h01 with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have htake_lt : bCount (w.take k) < j := by
      have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
      rw [hbw] at hsum
      omega
    rw [hΔP_lower _ htake_lt, zero_mul]
  -- Part 0: bCount (w.drop k) = 0 matches mul_a_sub_one_mul_Q0_0
  have hpart0 : (∑ k ∈ S0,
      ΔP.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) =
      (if P.p ≤ s then ΔP.coeff (List.replicate i AB.a ++ u' ++ List.replicate (s - P.p) AB.a) else 0) -
        ΔP.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) := by
    let ΔP_top : FPS AB ℤ := ⟨fun x => if j + 1 ≤ bCount x then ΔP.coeff x else 0⟩
    have hΔP_top_lower : ∀ x : List AB, bCount x < j + 1 → ΔP_top.coeff x = 0 := fun x hx => by
      simp [ΔP_top, show ¬ (j + 1 ≤ bCount x) by omega]
    have h_eq := mul_a_sub_one_mul_Q0_0 P hΔP_top_lower hu' hbu' i s
    have htop_self : ΔP_top.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) =
        ΔP.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) := by
      simp [ΔP_top, hbu']
    have htop_sub : ΔP_top.coeff (List.replicate i AB.a ++ u' ++ List.replicate (s - P.p) AB.a) =
        ΔP.coeff (List.replicate i AB.a ++ u' ++ List.replicate (s - P.p) AB.a) := by
      simp [ΔP_top, hbu']
    rw [htop_self, htop_sub] at h_eq
    rw [← h_eq, mul_coeff]
    have hsub_0 : (∑ k : Fin (w.length + 1),
        ΔP_top.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) =
        ∑ k ∈ S0,
          ΔP.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k) := by
      have hfilt : (∑ k : Fin (w.length + 1),
          ΔP_top.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) =
          ∑ k ∈ S0,
            ΔP_top.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k) := by
        dsimp only [S0]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnk => ?_
        have hk_ne : bCount (w.drop k) ≠ 0 := fun h0 =>
          hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
        rw [hbw] at hsum
        have hlt : bCount (w.take k) < j + 1 := by omega
        rw [hΔP_top_lower _ hlt, zero_mul]
      rw [hfilt]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : bCount (w.drop k) = 0 := (Finset.mem_filter.mp hk).2
      have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
      rw [hbw, hk0] at hsum
      simp [ΔP_top, show j + 1 ≤ bCount (w.take k) by omega]
    exact hsub_0.symm
  -- Part 1: bCount (w.drop k) = 1
  have hpart1 : (∑ k ∈ S1,
      ΔP.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k)) =
      if s = 2 * P.r - 1 then ΔP.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) else 0 := by
    have hAQ_b1 : ∀ r₂ : ℕ, ((FPS.alpha AB - 1) * Q0_fps P).coeff
        (List.replicate r₂ AB.a ++ [AB.b] ++ List.replicate s AB.a) =
        if r₂ = P.p ∧ s = 2 * P.r - 1 then 1
        else if r₂ = 0 ∧ (s < P.p ∨ s = 2 * P.r - 1) then
          (if s < P.p then 1 else 0) - (if s = 2 * P.r - 1 then 1 else 0)
        else 0 := by
      intro r₂
      let w₂ := List.replicate r₂ AB.a ++ [AB.b] ++ List.replicate s AB.a
      have hbw2 : bCount w₂ = 1 := by simp [w₂, bCount, List.count_replicate]
      rw [alpha_sub_one_eq, add_mul, sub_mul, one_mul, ReutenauerFactorization.add_coeff,
        ReutenauerFactorization.sub_coeff, FPS.single_mul_coeff, FPS.single_mul_coeff]
      simp only [List.length_singleton]
      have h1 : (if [AB.a] <+: w₂ then (1 : ℤ) * (Q0_fps P).coeff (w₂.drop 1) else 0) =
          if 0 < r₂ then (Q0_fps P).coeff (List.replicate (r₂ - 1) AB.a ++ [AB.b] ++ List.replicate s AB.a) else 0 := by
        cases r₂ with
        | zero =>
          have hnpre : ¬ ([AB.a] <+: [AB.b] ++ List.replicate s AB.a) := by
            rintro ⟨p, hp⟩; cases hp
          simp [w₂]
        | succ r₂' =>
          have hpre : [AB.a] <+: w₂ := by
            simp only [w₂, List.replicate_succ, List.cons_append]
            exact ⟨_, rfl⟩
          rw [ite_eq_left hpre, one_mul]
          have hdrop : w₂.drop 1 = List.replicate r₂' AB.a ++ [AB.b] ++ List.replicate s AB.a := by
            simp [w₂, List.replicate_succ]
          rw [hdrop]
          simp
      have h2 : (if [AB.b] <+: w₂ then (1 : ℤ) * (Q0_fps P).coeff (w₂.drop 1) else 0) =
          if r₂ = 0 ∧ s < P.p then 1 else 0 := by
        cases r₂ with
        | zero =>
          have hpre : [AB.b] <+: w₂ := by simp [w₂]
          rw [ite_eq_left hpre, one_mul]
          have hdrop : w₂.drop 1 = List.replicate s AB.a := by simp [w₂]
          rw [hdrop, Q0_fps_coeff_replicate_a]
          simp
        | succ r₂' =>
          have hnpre : ¬ ([AB.b] <+: w₂) := by
            rintro ⟨p, hp⟩; simp [w₂, List.replicate_succ] at hp
          rw [ite_eq_right hnpre]
          simp
      change (if [AB.a] <+: w₂ then (1 : ℤ) * (Q0_fps P).coeff (w₂.drop 1) else 0) -
          (Q0_fps P).coeff w₂ +
          (if [AB.b] <+: w₂ then (1 : ℤ) * (Q0_fps P).coeff (w₂.drop 1) else 0) = _
      rw [h1, h2]
      dsimp only [w₂]
      rw [Q0_fps_coeff_bCount_one, Q0_fps_coeff_bCount_one]
      by_cases hr2_0 : r₂ = 0
      · subst hr2_0
        have hnp : (0 : ℕ) ≠ P.p := by omega
        have h0lt : (0 : ℕ) < P.p := by omega
        simp only [hnp, false_and, ↓reduceIte, h0lt, true_and]
        by_cases hs1 : s < P.p <;> by_cases hs2 : s = 2 * P.r - 1 <;> simp [hs1, hs2] <;> ring
      · have hr2_pos : 0 < r₂ := Nat.pos_of_ne_zero hr2_0
        by_cases hr2_p : r₂ = P.p
        · subst hr2_p
          have hp_lt : P.p - 1 < P.p := by omega
          simp [hr2_pos, hr2_0, hp_lt]
        · have hlt_iff : r₂ - 1 < P.p ↔ r₂ < P.p := by omega
          by_cases hlt : r₂ < P.p
          · simp [hr2_pos, hr2_0, hr2_p, hlt, hlt_iff.mpr hlt]
          · simp [hr2_pos, hr2_0, hr2_p, hlt, mt hlt_iff.mp hlt]
    have hterm_zero : ∀ k ∈ S1,
        k.val ≠ (List.replicate i AB.a ++ u).length + t →
        ΔP.coeff (w.take k) * ((FPS.alpha AB - 1) * Q0_fps P).coeff (w.drop k) = 0 := by
      intro k hk hne
      have hk1 : bCount (w.drop k) = 1 := (Finset.mem_filter.mp hk).2
      have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
      rw [hbw, hk1] at hsum
      have htake_j : bCount (w.take k) = j := by omega
      obtain ⟨r₁, r₂, hr12, htake_eq, hdrop_eq⟩ := split_at_last_b hu hbu htake_j hk1
        (by rw [List.take_append_drop, hw_eq])
      rw [hdrop_eq, hAQ_b1 r₂]
      by_cases c1 : r₂ = P.p ∧ s = 2 * P.r - 1
      · exfalso; apply hne
        have hlen_t := congrArg List.length htake_eq
        have hwt_len : (w.take k.val).length = k.val :=
          List.length_take_of_le (Nat.lt_succ_iff.mp k.isLt)
        change (w.take k.val).length = _ at hlen_t
        rw [hwt_len] at hlen_t
        simp only [List.length_append, List.length_replicate] at hlen_t ⊢
        omega
      · rw [ite_eq_right c1]
        by_cases c2 : r₂ = 0 ∧ (s < P.p ∨ s = 2 * P.r - 1)
        · have hr1_eq : r₁ = P.p + t := by omega
          have h0 : ΔP.coeff (w.take k) = 0 := by
            by_contra hne_Δ
            have htr := hΔP_trail i r₁ u hu hbu (by rw [← htake_eq]; exact hne_Δ)
            have hp_lo := P.hp_lo
            omega
          rw [h0, zero_mul]
        · rw [ite_eq_right c2, mul_zero]
    let k₀_val := (List.replicate i AB.a ++ u).length + t
    have hk₀_le : k₀_val ≤ w.length := by
      simp only [k₀_val, w, u', List.length_append, List.length_replicate, List.length_singleton]
      omega
    let k₀ : Fin (w.length + 1) := ⟨k₀_val, Nat.lt_succ_of_le hk₀_le⟩
    have hk₀_mem : k₀ ∈ S1 := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hdrop_k0 : w.drop k₀ = List.replicate P.p AB.a ++ [AB.b] ++ List.replicate s AB.a := by
        have hrep : List.replicate (P.p + t) AB.a = List.replicate t AB.a ++ List.replicate P.p AB.a := by
          rw [Nat.add_comm, List.replicate_add]
        have h1 : w = (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ++
            (List.replicate P.p AB.a ++ [AB.b] ++ List.replicate s AB.a) := by
          simp only [hw_eq, hrep, List.append_assoc]
        have hlen1 : (List.replicate i AB.a ++ u ++ List.replicate t AB.a).length = k₀_val := by
          simp [k₀_val, List.length_append]; omega
        change w.drop k₀_val = _
        rw [h1, ← hlen1, List.drop_left]
      rw [hdrop_k0]
      simp [bCount, List.count_replicate]
    rw [Finset.sum_eq_single k₀]
    · have htake_k0 : w.take k₀ = List.replicate i AB.a ++ u ++ List.replicate t AB.a := by
        have hrep : List.replicate (P.p + t) AB.a = List.replicate t AB.a ++ List.replicate P.p AB.a := by
          rw [Nat.add_comm, List.replicate_add]
        have h1 : w = (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ++
            (List.replicate P.p AB.a ++ [AB.b] ++ List.replicate s AB.a) := by
          simp only [hw_eq, hrep, List.append_assoc]
        have hlen1 : (List.replicate i AB.a ++ u ++ List.replicate t AB.a).length = k₀_val := by
          simp [k₀_val, List.length_append]; omega
        change w.take k₀_val = _
        rw [h1, ← hlen1, List.take_left]
      have hdrop_k0 : w.drop k₀ = List.replicate P.p AB.a ++ [AB.b] ++ List.replicate s AB.a := by
        have hrep : List.replicate (P.p + t) AB.a = List.replicate t AB.a ++ List.replicate P.p AB.a := by
          rw [Nat.add_comm, List.replicate_add]
        have h1 : w = (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ++
            (List.replicate P.p AB.a ++ [AB.b] ++ List.replicate s AB.a) := by
          simp only [hw_eq, hrep, List.append_assoc]
        have hlen1 : (List.replicate i AB.a ++ u ++ List.replicate t AB.a).length = k₀_val := by
          simp [k₀_val, List.length_append]; omega
        change w.drop k₀_val = _
        rw [h1, ← hlen1, List.drop_left]
      rw [htake_k0, hdrop_k0, hAQ_b1 P.p]
      by_cases hs : s = 2 * P.r - 1
      · simp [hs]
      · simp [hs, show P.p ≠ 0 by omega]
    · intro k hk hne
      exact hterm_zero k hk (fun h => hne (Fin.ext h))
    · intro hmem
      exact absurd hk₀_mem hmem
  rw [hsum_split, hpart0, hpart1]
  ring

private theorem P0_mul_A1_ΔQ_next_slice {P : BinaryParams}
    {ΔQ : FPS AB ℤ} {j : ℕ} (hj1 : 1 ≤ j)
    (hΔQ_lower : ∀ w : List AB, bCount w < j → ΔQ.coeff w = 0)
    (hΔQ_bound : ∀ (i₂ t₂ : ℕ) (u₂ : List AB), IsBCore u₂ → bCount u₂ = j →
      ΔQ.coeff (List.replicate i₂ AB.a ++ u₂ ++ List.replicate t₂ AB.a) ≠ 0 →
      u₂.length ≤ 2 * P.r - 1 ∧ i₂ ≤ 2 * P.r - 2 ∧ i₂ + u₂.length ≤ 2 * P.r - 1)
    {u : List AB} (hu : IsBCore u) (hbu : bCount u = j) {t : ℕ} (i s : ℕ) :
    let u' := u ++ List.replicate (P.p + t) AB.a ++ [AB.b]
    (P0_fps P * ((FPS.alpha AB - 1) * ΔQ)).coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) =
      (if 0 < i then ΔQ.coeff (List.replicate (i - 1) AB.a ++ u' ++ List.replicate s AB.a) else 0) -
        ΔQ.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) := by
  classical
  intro u'
  have hr : 4 ≤ P.r := P.hr
  have hk : 8 ≤ 2 * P.r := P.k_ge_8
  have hp : 29 ≤ P.p := P.p_ge_29
  have hp3k : 3 * (2 * P.r) ≤ P.p := P.three_k_le_p
  have hu' : IsBCore u' := hu.append_a_b (P.p + t)
  have hbu' : bCount u' = j + 1 := by simp [u', hbu]
  let w := List.replicate i AB.a ++ u' ++ List.replicate s AB.a
  have hbw : bCount w = j + 1 := by simp [w, hbu']
  have hdrop_u : u = u.dropLast ++ [AB.b] := by
    have heq := List.dropLast_append_getLast hu.ne_nil
    have hget : u.getLast hu.ne_nil = AB.b := by
      have := List.getLast?_eq_some_getLast hu.ne_nil
      rw [hu.2] at this
      exact Option.some.inj this.symm
    rw [hget] at heq
    exact heq.symm
  have hw_gap : w = (List.replicate i AB.a ++ u.dropLast) ++ [AB.b] ++
      List.replicate (P.p + t) AB.a ++ [AB.b] ++ List.replicate s AB.a := by
    dsimp [w, u']
    conv_lhs => rw [hdrop_u]
    simp [List.append_assoc]
  -- Any w = w₁' ++ w₂ with bCount w₁' ≥ 1, bCount w₂ = j, (P0 * (A-1)).coeff w₁' ≠ 0, ΔQ.coeff w₂ ≠ 0 is impossible!
  have hno_cross : ∀ w₁' w₂ : List AB, w₁' ++ w₂ = w → 1 ≤ bCount w₁' → bCount w₂ = j →
      (P0_fps P * (FPS.alpha AB - 1)).coeff w₁' ≠ 0 → ΔQ.coeff w₂ ≠ 0 → False := by
    intro w₁' w₂ hcat hb1 hb2 hP0A1 hΔQ
    have hbw1 : bCount w₁' = 1 := by
      have := congrArg bCount hcat
      rw [bCount_append, hbw, hb2] at this
      omega
    -- Bound on trailing a-run of w₁' when (P0 * (A-1)).coeff w₁' ≠ 0 and bCount w₁' = 1
    have hw1'_trail : ∃ i₁ t₁ : ℕ, w₁' = List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a ∧
        t₁ ≤ 2 * P.r := by
      obtain ⟨i₁, t₁, v₁, hv₁, hw1'_eq⟩ := exists_bCore_decomp (by omega : 1 ≤ bCount w₁')
      have hv1_eq : v₁ = [AB.b] := isBCore_eq_singleton_b_of_bCount_one hv₁ (by
        have := congrArg bCount hw1'_eq
        rw [bCount_bCore_decomp, hbw1] at this
        exact this.symm)
      subst hv1_eq
      refine ⟨i₁, t₁, hw1'_eq, ?_⟩
      by_contra hgt
      have hgt' : 2 * P.r < t₁ := Nat.lt_of_not_ge hgt
      apply hP0A1
      rw [hw1'_eq, alpha_sub_one_eq, mul_add, mul_sub, mul_one,
        ReutenauerFactorization.add_coeff, ReutenauerFactorization.sub_coeff,
        FPS.mul_single_coeff, FPS.mul_single_coeff]
      have hb_nsuf : ¬ ([AB.b] <:+ List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a) := by
        rintro ⟨p, hp'⟩
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : t₁ ≠ 0) with ⟨m, hm⟩
        rw [hm, List.replicate_succ'] at hp'
        have h1 : p ++ [AB.b] = (List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate m AB.a) ++ [AB.a] := by
          simpa [List.append_assoc] using hp'
        have hgl := congrArg List.getLast? h1
        rw [List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_append_of_ne_nil _ (by simp)] at hgl
        cases hgl
      rw [ite_eq_right hb_nsuf, add_zero]
      have hP0_0 : (P0_fps P).coeff (List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a) = 0 := by
        by_contra hne
        obtain ⟨_, _, heq, hle⟩ := P0_fps_bCount_one_bound P (by simp [bCount, List.count_replicate]) hne
        have hc := bCore_decomp_unique IsBCore.singleton_b IsBCore.singleton_b heq
        omega
      have h1 : (if [AB.a] <:+ List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a then
          (P0_fps P).coeff ((List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a).take
            ((List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a).length -
              ([AB.a] : List AB).length)) * 1 else 0) = 0 := by
        split_ifs with hsuf
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : t₁ ≠ 0) with ⟨m, hm⟩
          have htake_eq : (List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a).take
              ((List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a).length - 1) =
              List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate m AB.a := by
            have h1 : List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a =
                (List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate m AB.a) ++ [AB.a] := by
              rw [hm, List.replicate_succ', ← List.append_assoc]
            rw [h1, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
          simp only [List.length_singleton]
          rw [htake_eq]
          have h0 : (P0_fps P).coeff (List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate m AB.a) = 0 := by
            by_contra hne
            obtain ⟨_, _, heq, hle⟩ := P0_fps_bCount_one_bound P
              (by simp [bCount, List.count_replicate]) hne
            have hc := bCore_decomp_unique IsBCore.singleton_b IsBCore.singleton_b heq
            omega
          rw [h0, zero_mul]
        · rfl
      simp only [hP0_0, sub_zero]
      convert h1
    rcases hw1'_trail with ⟨i₁, t₁, hw1'_eq, ht1_le⟩
    obtain ⟨i₂, s₂, u₂, hu₂, hw2_eq⟩ := exists_bCore_decomp (by rw [hb2]; exact hj1)
    have hbu2 : bCount u₂ = j := by
      have := congrArg bCount hw2_eq
      rw [bCount_bCore_decomp, hb2] at this
      exact this.symm
    obtain ⟨hu2_len, hi2_le, _⟩ := hΔQ_bound i₂ s₂ u₂ hu₂ hbu2 (by rw [← hw2_eq]; exact hΔQ)
    by_cases hj2 : 2 ≤ j
    · obtain ⟨pre₂, g₂, hu2_eq⟩ := exists_last_two_b_decomp hu₂ (by omega)
      have hg2_le : g₂ < 2 * P.r - 1 := by
        have hlen := congrArg List.length hu2_eq
        simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
        omega
      have hsame : (w₁' ++ List.replicate i₂ AB.a ++ pre₂) ++ [AB.b] ++ List.replicate g₂ AB.a ++
          [AB.b] ++ List.replicate s₂ AB.a =
          (List.replicate i AB.a ++ u.dropLast) ++ [AB.b] ++ List.replicate (P.p + t) AB.a ++
            [AB.b] ++ List.replicate s AB.a := by
        calc
          (w₁' ++ List.replicate i₂ AB.a ++ pre₂) ++ [AB.b] ++ List.replicate g₂ AB.a ++
              [AB.b] ++ List.replicate s₂ AB.a
              = w₁' ++ (List.replicate i₂ AB.a ++ (pre₂ ++ [AB.b] ++ List.replicate g₂ AB.a ++ [AB.b]) ++
                  List.replicate s₂ AB.a) := by simp [List.append_assoc]
          _ = w₁' ++ w₂ := by rw [← hu2_eq, ← hw2_eq]
          _ = w := hcat
          _ = (List.replicate i AB.a ++ u.dropLast) ++ [AB.b] ++ List.replicate (P.p + t) AB.a ++
                [AB.b] ++ List.replicate s AB.a := hw_gap
      obtain ⟨hgap, _⟩ := last_two_b_gap_unique hsame
      omega
    · have hj_eq1 : j = 1 := by omega
      have hu2_eq : u₂ = [AB.b] := isBCore_eq_singleton_b_of_bCount_one hu₂ (by omega)
      subst hu2_eq
      have hsame : List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate (t₁ + i₂) AB.a ++
          [AB.b] ++ List.replicate s₂ AB.a =
          (List.replicate i AB.a ++ u.dropLast) ++ [AB.b] ++ List.replicate (P.p + t) AB.a ++
            [AB.b] ++ List.replicate s AB.a := by
        calc
          List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate (t₁ + i₂) AB.a ++
              [AB.b] ++ List.replicate s₂ AB.a
              = (List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a) ++
                  (List.replicate i₂ AB.a ++ [AB.b] ++ List.replicate s₂ AB.a) := by
            simp only [List.replicate_add, List.append_assoc]
          _ = w₁' ++ w₂ := by rw [← hw1'_eq, ← hw2_eq]
          _ = w := hcat
          _ = (List.replicate i AB.a ++ u.dropLast) ++ [AB.b] ++ List.replicate (P.p + t) AB.a ++
                [AB.b] ++ List.replicate s AB.a := hw_gap
      obtain ⟨hgap, _⟩ := last_two_b_gap_unique hsame
      omega
  -- Now reassociate P0 * ((A - 1) * ΔQ) = (P0 * (A - 1)) * ΔQ for cross terms, or prove directly:
  rw [← mul_assoc]
  let ΔQ_top : FPS AB ℤ := ⟨fun x => if j + 1 ≤ bCount x then ΔQ.coeff x else 0⟩
  have hΔQ_top_lower : ∀ x : List AB, bCount x < j + 1 → ΔQ_top.coeff x = 0 := fun x hx => by
    simp [ΔQ_top, show ¬ (j + 1 ≤ bCount x) by omega]
  have h_eq := P0_0_mul_a_sub_one_mul P hΔQ_top_lower hu' hbu' i s
  have htop_self : ΔQ_top.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) =
      ΔQ.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) := by
    simp [ΔQ_top, hbu']
  have htop_sub : ΔQ_top.coeff (List.replicate (i - 1) AB.a ++ u' ++ List.replicate s AB.a) =
      ΔQ.coeff (List.replicate (i - 1) AB.a ++ u' ++ List.replicate s AB.a) := by
    simp [ΔQ_top, hbu']
  rw [htop_self, htop_sub] at h_eq
  rw [← h_eq, mul_coeff]
  let T0 : Finset (Fin (w.length + 1)) :=
    Finset.univ.filter (fun k : Fin (w.length + 1) => bCount (w.take k) = 0)
  have hL_eq : (∑ k : Fin (w.length + 1),
      (P0_fps P * (FPS.alpha AB - 1)).coeff (w.take k) * ΔQ.coeff (w.drop k)) =
      ∑ k ∈ T0, (P0_fps P * (FPS.alpha AB - 1)).coeff (w.take k) * ΔQ.coeff (w.drop k) := by
    symm
    dsimp only [T0]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnf => ?_
    have hpos : 1 ≤ bCount (w.take k) := by
      by_contra h0
      exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
    rw [hbw] at hsum
    by_cases hb2 : bCount (w.drop k) < j
    · rw [hΔQ_lower _ hb2, mul_zero]
    · have hb2_eq : bCount (w.drop k) = j := by omega
      by_contra hnz
      exact hno_cross (w.take k) (w.drop k) (List.take_append_drop k w) hpos hb2_eq
        (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz)
  have hR_eq : (P0_fps P * ((FPS.alpha AB - 1) * ΔQ_top)).coeff w =
      ∑ k ∈ T0, (P0_fps P * (FPS.alpha AB - 1)).coeff (w.take k) * ΔQ.coeff (w.drop k) := by
    rw [← mul_assoc, mul_coeff]
    have hfilt : (∑ k : Fin (w.length + 1),
        (P0_fps P * (FPS.alpha AB - 1)).coeff (w.take k) * ΔQ_top.coeff (w.drop k)) =
        ∑ k ∈ T0,
          (P0_fps P * (FPS.alpha AB - 1)).coeff (w.take k) * ΔQ_top.coeff (w.drop k) := by
      symm
      dsimp only [T0]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnf => ?_
      have hpos : 1 ≤ bCount (w.take k) := by
        by_contra h0
        exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
      rw [hbw] at hsum
      have hlt : bCount (w.drop k) < j + 1 := by omega
      rw [hΔQ_top_lower _ hlt, mul_zero]
    rw [hfilt]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : bCount (w.take k) = 0 := (Finset.mem_filter.mp hk).2
    have hsum := decomp_take_drop_bCount_sum (List.take_append_drop k w)
    rw [hbw, hk0] at hsum
    simp [ΔQ_top, show j + 1 ≤ bCount (w.drop k) by omega]
  rw [hL_eq, hR_eq]

private theorem ΔP_mul_A1_ΔQ_next_slice_zero {P : BinaryParams}
    {ΔP ΔQ : FPS AB ℤ} {j : ℕ} (hj1 : 1 ≤ j)
    (hΔP_lower : ∀ w : List AB, bCount w < j → ΔP.coeff w = 0)
    (hΔQ_lower : ∀ w : List AB, bCount w < j → ΔQ.coeff w = 0)
    (hΔP_trail : ∀ (i t : ℕ) (u : List AB), IsBCore u → bCount u = j →
      ΔP.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ≠ 0 → t ≤ 2 * P.r - 2)
    (hΔQ_bound : ∀ (i₂ t₂ : ℕ) (u₂ : List AB), IsBCore u₂ → bCount u₂ = j →
      ΔQ.coeff (List.replicate i₂ AB.a ++ u₂ ++ List.replicate t₂ AB.a) ≠ 0 →
      u₂.length ≤ 2 * P.r - 1 ∧ i₂ ≤ 2 * P.r - 2 ∧ i₂ + u₂.length ≤ 2 * P.r - 1)
    {u : List AB} (hu : IsBCore u) (hbu : bCount u = j) {t : ℕ} (i s : ℕ) :
    let u' := u ++ List.replicate (P.p + t) AB.a ++ [AB.b]
    (ΔP * (FPS.alpha AB - 1) * ΔQ).coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) = 0 := by
  intro u'
  have hr : 4 ≤ P.r := P.hr
  have hk : 8 ≤ 2 * P.r := P.k_ge_8
  have hp : 29 ≤ P.p := P.p_ge_29
  have hp3k : 3 * (2 * P.r) ≤ P.p := P.three_k_le_p
  let w := List.replicate i AB.a ++ u' ++ List.replicate s AB.a
  have hbw : bCount w = j + 1 := by
    dsimp only [w, u']
    rw [bCount_append, bCount_append, bCount_append, bCount_append,
      bCount_replicate_a, hbu, bCount_replicate_a, bCount_singleton_b, bCount_replicate_a]
    omega
  have hdrop_u : u = u.dropLast ++ [AB.b] := by
    have heq := List.dropLast_append_getLast hu.ne_nil
    have hget : u.getLast hu.ne_nil = AB.b := by
      have := List.getLast?_eq_some_getLast hu.ne_nil
      rw [hu.2] at this
      exact Option.some.inj this.symm
    rw [hget] at heq
    exact heq.symm
  have hw_gap : w = (List.replicate i AB.a ++ u.dropLast) ++ [AB.b] ++
      List.replicate (P.p + t) AB.a ++ [AB.b] ++ List.replicate s AB.a := by
    dsimp [w, u']
    conv_lhs => rw [hdrop_u]
    simp [List.append_assoc]
  rw [mul_coeff, Finset.sum_eq_zero]
  intro k _
  rw [mul_coeff, Finset.sum_mul, Finset.sum_eq_zero]
  intro r _
  by_contra hnz
  have hΔP_ne : ΔP.coeff ((w.take k).take r) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have hA1_ne : (FPS.alpha AB - 1 : FPS AB ℤ).coeff ((w.take k).drop r) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have hΔQ_ne : ΔQ.coeff (w.drop k) ≠ 0 := right_ne_zero_of_mul hnz
  have hb1 : j ≤ bCount ((w.take k).take r) := by
    by_contra hlt
    exact hΔP_ne (hΔP_lower _ (by omega))
  have hb2 : j ≤ bCount (w.drop k) := by
    by_contra hlt
    exact hΔQ_ne (hΔQ_lower _ (by omega))
  have hsum_all : bCount ((w.take k).take r) + bCount ((w.take k).drop r) + bCount (w.drop k) =
      j + 1 := by
    have h1 := decomp_take_drop_bCount_sum (List.take_append_drop r (w.take k))
    have h2 := decomp_take_drop_bCount_sum (List.take_append_drop k w)
    omega
  have hj_eq1 : j = 1 := by omega
  have hb1_eq1 : bCount ((w.take k).take r) = 1 := by omega
  have hb2_eq1 : bCount (w.drop k) = 1 := by omega
  have hcb_0 : bCount ((w.take k).drop r) = 0 := by omega
  have hc_len : ((w.take k).drop r).length ≤ 1 := by
    by_contra hgt
    have : ((w.take k).drop r).length ≠ 0 ∧ ((w.take k).drop r).length ≠ 1 := by omega
    apply hA1_ne
    cases h : (w.take k).drop r with
    | nil => simp [h] at this
    | cons c cs =>
      cases cs with
      | nil => simp [h] at this
      | cons d ds => simp
  have hc_rep : (w.take k).drop r = List.replicate ((w.take k).drop r).length AB.a :=
    bCount_eq_zero_iff.mp hcb_0
  obtain ⟨i₁, t₁, v₁, hv₁, hw1_eq⟩ := exists_bCore_decomp (by omega : 1 ≤ bCount ((w.take k).take r))
  have hv1_eq : v₁ = [AB.b] := isBCore_eq_singleton_b_of_bCount_one hv₁ (by
    have := congrArg bCount hw1_eq
    rw [bCount_bCore_decomp, hb1_eq1] at this
    exact this.symm)
  subst hv1_eq
  have ht1_le : t₁ ≤ 2 * P.r - 2 := hΔP_trail i₁ t₁ [AB.b] IsBCore.singleton_b
    (by simp [hj_eq1]) (by rw [← hw1_eq]; exact hΔP_ne)
  obtain ⟨i₂, s₂, v₂, hv₂, hw2_eq⟩ := exists_bCore_decomp (by omega : 1 ≤ bCount (w.drop k))
  have hv2_eq : v₂ = [AB.b] := isBCore_eq_singleton_b_of_bCount_one hv₂ (by
    have := congrArg bCount hw2_eq
    rw [bCount_bCore_decomp, hb2_eq1] at this
    exact this.symm)
  subst hv2_eq
  have hi2_le : i₂ ≤ 2 * P.r - 2 := (hΔQ_bound i₂ s₂ [AB.b] IsBCore.singleton_b
    (by simp [hj_eq1]) (by rw [← hw2_eq]; exact hΔQ_ne)).2.1
  have hsame : List.replicate i₁ AB.a ++ [AB.b] ++
      List.replicate (t₁ + ((w.take k).drop r).length + i₂) AB.a ++ [AB.b] ++
      List.replicate s₂ AB.a =
      (List.replicate i AB.a ++ u.dropLast) ++ [AB.b] ++ List.replicate (P.p + t) AB.a ++
        [AB.b] ++ List.replicate s AB.a := by
    calc
      List.replicate i₁ AB.a ++ [AB.b] ++
          List.replicate (t₁ + ((w.take k).drop r).length + i₂) AB.a ++ [AB.b] ++
          List.replicate s₂ AB.a
          = (List.replicate i₁ AB.a ++ [AB.b] ++ List.replicate t₁ AB.a) ++
              List.replicate ((w.take k).drop r).length AB.a ++
              (List.replicate i₂ AB.a ++ [AB.b] ++ List.replicate s₂ AB.a) := by
            simp only [List.replicate_add, List.append_assoc]
      _ = (w.take k).take r ++ (w.take k).drop r ++ w.drop k := by
            rw [← hw1_eq, ← hc_rep, ← hw2_eq]
      _ = w := by rw [List.take_append_drop, List.take_append_drop]
      _ = _ := hw_gap
  obtain ⟨hgap, _⟩ := last_two_b_gap_unique hsame
  omega

private theorem binary_locking_step {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)} (hCfin : C.Finite)
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF_deg : PF.deg = P.p + 2 * (2 * P.r) - 1)
    (hQF_deg : QF.deg = P.p + (2 * P.r) - 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j < P.r)
    (hlower : ∀ w : List AB, bCount w < j →
      PF.coeff w = (P0_fps P).coeff w ∧ QF.coeff w = (Q0_fps P).coeff w) :
    ∀ w : List AB, bCount w = j →
      PF.coeff w = (P0_fps P).coeff w ∧ QF.coeff w = (Q0_fps P).coeff w ∧ (w ∈ C ↔ w ∈ G_set P) := by
  have hr : 4 ≤ P.r := P.hr
  have hk : 8 ≤ 2 * P.r := P.k_ge_8
  have hp : 29 ≤ P.p := P.p_ge_29
  have hp3k : 3 * (2 * P.r) ≤ P.p := P.three_k_le_p
  have hC_eq_G := bSlice_C_eq_G_of_lower_eq hCfin hD_sub hPF hQF hfac hj1 hjr hlower
  let ΔP := PF - P0_fps P
  let ΔQ := QF - Q0_fps P
  let ΔC := (FPS.char C : FPS AB ℤ) - FPS.char (G_set P : Set (List AB))
  have hΔP_poly : ΔP.IsPoly := hPF.sub (P0_fps_isPoly P)
  have hΔQ_poly : ΔQ.IsPoly := hQF.sub (Q0_fps_isPoly P)
  have hΔC_poly : ΔC.IsPoly :=
    (FPS.isPoly_char_of_finite hCfin).sub (FPS.isPoly_char_of_finite (G_set P).finite_toSet)
  have hΔP_lower : ∀ w : List AB, bCount w < j → ΔP.coeff w = 0 := fun w hw => by
    simp [ΔP, (hlower w hw).1]
  have hΔQ_lower : ∀ w : List AB, bCount w < j → ΔQ.coeff w = 0 := fun w hw => by
    simp [ΔQ, (hlower w hw).2]
  have h_all_bounds : ∀ {u : List AB} (hu : IsBCore u) (hbu : bCount u = j),
      (∀ i t : ℕ, ΔP.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ≠ 0 →
        u.length ≤ 2 * P.r - 1 ∧ i ≤ 2 * P.r - 1 ∧ t ≤ 2 * P.r - 2 ∧
          i + u.length + t ≤ 2 * P.r) ∧
      (∀ i t : ℕ, ΔQ.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ≠ 0 →
        u.length ≤ 2 * P.r - 1 ∧ i ≤ 2 * P.r - 2 ∧ i + u.length ≤ 2 * P.r - 1) := by
    intro u hu hbu
    obtain ⟨K, hKP, hKQ⟩ := ΔP_slice_eq_ΔQ_slice hCfin hD_sub hPF hQF hfac hj1 hjr hlower hu hbu
    have hb := sliceBPoly_ΔP_ΔQ_bounds hPF hQF hPF_deg hQF_deg hj1 hu hbu hKP hKQ
    exact ⟨hb.2.1, hb.2.2⟩
  have hΔP_trail : ∀ (i t : ℕ) (u : List AB), IsBCore u → bCount u = j →
      ΔP.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) ≠ 0 → t ≤ 2 * P.r - 2 :=
    fun i t u hu hbu hne => ((h_all_bounds hu hbu).1 i t hne).2.2.1
  have hΔQ_bound : ∀ (i₂ t₂ : ℕ) (u₂ : List AB), IsBCore u₂ → bCount u₂ = j →
      ΔQ.coeff (List.replicate i₂ AB.a ++ u₂ ++ List.replicate t₂ AB.a) ≠ 0 →
      u₂.length ≤ 2 * P.r - 1 ∧ i₂ ≤ 2 * P.r - 2 ∧ i₂ + u₂.length ≤ 2 * P.r - 1 :=
    fun i₂ t₂ u₂ hu₂ hbu₂ hne => (h_all_bounds hu₂ hbu₂).2 i₂ t₂ hne
  have hK_zero : ∀ {u : List AB} (hu : IsBCore u) (hbu : bCount u = j),
      ∀ i t : ℕ, ΔP.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) = 0 ∧
        ΔQ.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) = 0 := by
    intro u hu hbu
    obtain ⟨K, hKP, hKQ⟩ := ΔP_slice_eq_ΔQ_slice hCfin hD_sub hPF hQF hfac hj1 hjr hlower hu hbu
    have hK_bound := (sliceBPoly_ΔP_ΔQ_bounds hPF hQF hPF_deg hQF_deg hj1 hu hbu hKP hKQ).1
    have hK0 : K = 0 := by
      by_contra hK_ne
      have hKD := hK_bound hK_ne
      have hCK_ne : Polynomial.C (1 - Polynomial.X : Polynomial ℤ) * K ≠ 0 := by
        apply mul_ne_zero _ hK_ne
        intro h0
        have hc := congrArg (fun f : Polynomial (Polynomial ℤ) => (f.coeff 0).coeff 1) h0
        simp [Polynomial.coeff_one] at hc
      obtain ⟨t, ht_supp⟩ := Polynomial.support_nonempty.mpr hCK_ne
      let f : Polynomial ℤ := (Polynomial.C (1 - Polynomial.X : Polynomial ℤ) * K).coeff t
      have hf_ne : f ≠ 0 := Polynomial.mem_support_iff.mp ht_supp
      have hf_eq : f = (1 - Polynomial.X) * K.coeff t := by
        dsimp [f]
        rw [Polynomial.coeff_C_mul]
      have hf_eval1 : f.eval 1 = 0 := by
        rw [hf_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          sub_self, zero_mul]
      have hKt_ne : K.coeff t ≠ 0 := by
        intro h0
        apply hf_ne
        rw [hf_eq, h0, mul_zero]
      have ht_le : u.length + t ≤ 2 * P.r - 1 := by
        obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hKt_ne
        have := le_totalDeg_of_coeff_ne_zero (Polynomial.mem_support_iff.mp hi₀)
        omega
      have hf_deg : f.natDegree ≤ 2 * P.r - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro i hi
        have hc : f.coeff i = ((Polynomial.C (1 - Polynomial.X) * K).coeff t).coeff i := rfl
        rw [hc]
        apply coeff_eq_zero_of_totalDeg_lt
        have := totalDeg_C_one_sub_X_mul_le K
        have hu1 : 1 ≤ u.length := List.length_pos_iff.mpr hu.ne_nil
        omega
      let u' := u ++ List.replicate (P.p + t) AB.a ++ [AB.b]
      have hu' : IsBCore u' := hu.append_a_b (P.p + t)
      have hbu' : bCount u' = j + 1 := by simp [u', hbu]
      have hu'_len : P.p + 2 ≤ u'.length := by
        have hu1 : 1 ≤ u.length := List.length_pos_iff.mpr hu.ne_nil
        simp only [u', List.length_append, List.length_replicate, List.length_singleton]
        omega
      have hf_slice : ∀ i : ℕ, f.coeff i =
          ΔP.coeff (List.replicate i AB.a ++ u ++ List.replicate t AB.a) := by
        intro i
        change ((Polynomial.C (1 - Polynomial.X) * K).coeff t).coeff i = _
        rw [← hKP, sliceBPoly_coeff_coeff]
      have hΔC_slice : sliceBPoly hΔC_poly u' =
          Polynomial.C f * Polynomial.X ^ (2 * P.r - 1) +
          sliceBPoly hΔP_poly u' * (Polynomial.X ^ P.p - 1) +
          Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * sliceBPoly hΔQ_poly u' := by
        ext s i
        let w := List.replicate i AB.a ++ u' ++ List.replicate s AB.a
        have hdiff_fps : ΔC =
            ΔP * ((FPS.alpha AB - 1) * Q0_fps P) +
            P0_fps P * ((FPS.alpha AB - 1) * ΔQ) +
            ΔP * (FPS.alpha AB - 1) * ΔQ := by
          have h1 : ΔC = (FPS.char C - 1) - (FPS.char (G_set P : Set (List AB)) - 1) := by
            dsimp [ΔC]; abel
          rw [h1, hfac, G_set_factorization]
          dsimp [ΔP, ΔQ]
          noncomm_ring
        have hc := congrArg (fun F : FPS AB ℤ => F.coeff w) hdiff_fps
        rw [ReutenauerFactorization.add_coeff, ReutenauerFactorization.add_coeff,
          ΔP_mul_A1_Q0_next_slice hΔP_lower hΔP_trail hu hbu i s,
          P0_mul_A1_ΔQ_next_slice hj1 hΔQ_lower hΔQ_bound hu hbu i s,
          ΔP_mul_A1_ΔQ_next_slice_zero hj1 hΔP_lower hΔQ_lower hΔP_trail hΔQ_bound hu hbu i s,
          add_zero] at hc
        rw [sliceBPoly_coeff_coeff, hc, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_add, Polynomial.coeff_add,
          sliceBPoly_mul_X_pow_sub_one_coeff, sliceBPoly_C_X_sub_one_mul_coeff,
          sliceBPoly_coeff_coeff, sliceBPoly_coeff_coeff,
          sliceBPoly_coeff_coeff, sliceBPoly_coeff_coeff]
        have hf_term : ((Polynomial.C f * Polynomial.X ^ (2 * P.r - 1)).coeff s).coeff i =
            if s = 2 * P.r - 1 then f.coeff i else 0 := by
          rw [Polynomial.coeff_C_mul_X_pow]
          by_cases hs : s = 2 * P.r - 1
          · simp [hs]
          · simp [hs]
        rw [hf_term, hf_slice i]
      -- Degrees in y of sliceBPoly ΔP u' and sliceBPoly ΔQ u'
      have hΔP_u'_deg : ∀ s : ℕ, P.p ≤ s → (sliceBPoly hΔP_poly u').coeff s = 0 := by
        intro s hs
        ext i
        rw [Polynomial.coeff_zero, sliceBPoly_coeff_coeff]
        have hlen_gt : P.p + 2 * (2 * P.r) - 1 <
            (List.replicate i AB.a ++ u' ++ List.replicate s AB.a).length := by
          simp only [List.length_append, List.length_replicate]
          omega
        have hPF0' : PF.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) = 0 :=
          FPS.coeff_eq_zero_of_deg_lt hPF (by rw [hPF_deg]; exact hlen_gt)
        have hP00' : (P0_fps P).coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) = 0 := by
          by_contra hne
          have := P0_fps_length_le P hne
          omega
        dsimp only [ΔP]
        rw [ReutenauerFactorization.sub_coeff, hPF0', hP00', sub_self]
      have hΔQ_u'_deg : ∀ s : ℕ, 2 * P.r - 1 ≤ s → (sliceBPoly hΔQ_poly u').coeff s = 0 := by
        intro s hs
        ext i
        rw [Polynomial.coeff_zero, sliceBPoly_coeff_coeff]
        have hlen_gt : P.p + 2 * P.r - 1 <
            (List.replicate i AB.a ++ u' ++ List.replicate s AB.a).length := by
          simp only [List.length_append, List.length_replicate]
          omega
        have hQF0' : QF.coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) = 0 :=
          FPS.coeff_eq_zero_of_deg_lt hQF (by rw [hQF_deg]; exact hlen_gt)
        have hQ00' : (Q0_fps P).coeff (List.replicate i AB.a ++ u' ++ List.replicate s AB.a) = 0 := by
          apply Q0_fps_coeff_bCount_ge_two
          simp [hbu', hj1]
        dsimp only [ΔQ]
        rw [ReutenauerFactorization.sub_coeff, hQF0', hQ00', sub_self]
      let g : Polynomial ℤ := (sliceBPoly hΔP_poly u').coeff (2 * P.r - 1)
      have hΔC_k : (sliceBPoly hΔC_poly u').coeff (2 * P.r - 1) = f - g := by
        rw [hΔC_slice, Polynomial.coeff_add, Polynomial.coeff_add]
        have h1 : (Polynomial.C f * Polynomial.X ^ (2 * P.r - 1)).coeff (2 * P.r - 1) = f := by
          simp
        have h2 : (sliceBPoly hΔP_poly u' * (Polynomial.X ^ P.p - 1)).coeff (2 * P.r - 1) = -g := by
          rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
            ite_eq_right (by omega)]
          simp [g]
        have h3 : (Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * sliceBPoly hΔQ_poly u').coeff
            (2 * P.r - 1) = 0 := by
          rw [Polynomial.coeff_C_mul, hΔQ_u'_deg (2 * P.r - 1) le_rfl, mul_zero]
        rw [h1, h2, h3, add_zero]
        abel
      have hΔC_pk : (sliceBPoly hΔC_poly u').coeff (P.p + (2 * P.r - 1)) = g := by
        rw [hΔC_slice, Polynomial.coeff_add, Polynomial.coeff_add]
        have h1 : (Polynomial.C f * Polynomial.X ^ (2 * P.r - 1)).coeff (P.p + (2 * P.r - 1)) = 0 := by
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        have h2 : (sliceBPoly hΔP_poly u' * (Polynomial.X ^ P.p - 1)).coeff (P.p + (2 * P.r - 1)) = g := by
          rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
            ite_eq_left (by omega), Nat.add_sub_cancel_left,
            hΔP_u'_deg (P.p + (2 * P.r - 1)) (by omega), sub_zero]
        have h3 : (Polynomial.C (Polynomial.X - 1 : Polynomial ℤ) * sliceBPoly hΔQ_poly u').coeff
            (P.p + (2 * P.r - 1)) = 0 := by
          rw [Polynomial.coeff_C_mul, hΔQ_u'_deg (P.p + (2 * P.r - 1)) (by omega), mul_zero]
        rw [h1, h2, h3, zero_add, add_zero]
      -- Condition 1: w₀ = u' ++ a^{k-1} ∈ D_bin ∩ G_set P, so f.coeff 0 = g.coeff 0
      have hw0_in_D_and_G : u' ++ List.replicate (2 * P.r - 1) AB.a ∈
          (D_bin P assign.d assign.e src dst : Set (List AB)) ∧
          u' ++ List.replicate (2 * P.r - 1) AB.a ∈ G_set P := by
        let x := u ++ List.replicate (2 * P.r - u.length) AB.a
        let m_run := P.p + t - (2 * P.r - u.length)
        have hu_head_b : ∃ v : List AB, u = AB.b :: v := by
          rcases List.exists_cons_of_ne_nil hu.ne_nil with ⟨c, v, hcv⟩
          have hc : c = AB.b := Option.some.inj (by simpa [hcv] using hu.1)
          subst hc; exact ⟨v, hcv⟩
        rcases hu_head_b with ⟨v, hv⟩
        have hx_mem : x ∈ (X_set (2 * P.r)).erase [AB.a] := by
          refine Finset.mem_erase.mpr ⟨?_, mem_X_set.mpr (Or.inr ⟨v ++ List.replicate (2 * P.r - u.length) AB.a, ?_, ?_⟩)⟩
          · intro h; simp [x, hv] at h
          · simp only [List.length_append, List.length_replicate]
            have hu_len_eq : u.length = v.length + 1 := by simp [hv]
            omega
          · simp [x, hv]
        have hm_lt : m_run < P.p := by omega
        have hw0_eq : u' ++ List.replicate (2 * P.r - 1) AB.a =
            x ++ List.replicate m_run AB.a ++ zWord (2 * P.r) := by
          have hrep : List.replicate (P.p + t) AB.a =
              List.replicate (2 * P.r - u.length) AB.a ++ List.replicate m_run AB.a := by
            rw [← List.replicate_add]
            congr 1
            omega
          simp only [u', x, zWord]
          rw [hrep]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hw0_x : u' ++ List.replicate (2 * P.r - 1) AB.a ∈ B0_xWords P := by
          rw [hw0_eq]
          exact mem_B0_xWords.mpr ⟨x, hx_mem, m_run, hm_lt, Or.inr rfl⟩
        have hw0_nez : u' ++ List.replicate (2 * P.r - 1) AB.a ≠ zWord (2 * P.r) := by
          intro h
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_replicate, zWord_length (by omega : 1 ≤ 2 * P.r)] at hlen
          omega
        have hw0_B0 : u' ++ List.replicate (2 * P.r - 1) AB.a ∈ B0_set P :=
          mem_B0_set.mpr (Or.inr (Or.inr ⟨hw0_x, hw0_nez⟩))
        have hw0_neh : u' ++ List.replicate (2 * P.r - 1) AB.a ≠ hWord P := by
          intro h
          have hhd := congrArg List.head? h
          have h1 : (u' ++ List.replicate (2 * P.r - 1) AB.a).head? = some AB.b := by
            simp [u', hv]
          have h2 : (hWord P).head? = some AB.a := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨p', hp'⟩
            simp [hWord, hp', List.replicate_succ]
          rw [h1, h2] at hhd
          cases hhd
        have hw0_G : u' ++ List.replicate (2 * P.r - 1) AB.a ∈ G_set P :=
          Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw0_neh, hw0_B0⟩)
        have hw0_not_del : u' ++ List.replicate (2 * P.r - 1) AB.a ∉ delWords P assign.d assign.e := by
          intro hdel
          have hhd1 : (u' ++ List.replicate (2 * P.r - 1) AB.a).head? = some AB.b := by
            simp [u', hv]
          have hlen1 : 2 * (2 * P.r) + 1 ≤ (u' ++ List.replicate (2 * P.r - 1) AB.a).length := by
            simp only [List.length_append, List.length_replicate]
            omega
          simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hdel
          rcases hdel with ⟨v₀, h | h⟩ | ⟨i₀, j₀, hj₀, h | h⟩
          · have := tokenPool_length_eq (by omega) (assign.hd_pool v₀)
            rw [← h] at this; omega
          · rw [h] at hhd1
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨p', hp'⟩
            simp [hWord, hp', List.replicate_succ] at hhd1
          · have := tokenPool_length_eq (by omega) (assign.he_pool i₀)
            have hlen2 : (assign.e i₀ ++ List.replicate j₀ AB.a).length ≤ 2 * P.r + 2 := by
              simp [this]; omega
            rw [← h] at hlen2; omega
          · rw [h] at hhd1
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨p', hp'⟩
            simp [hWord, hp', List.replicate_succ] at hhd1
        exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw0_G, hw0_not_del⟩), hw0_G⟩
      have hfg0 : f.coeff 0 = g.coeff 0 := by
        have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) hΔC_k
        rw [Polynomial.coeff_sub, sliceBPoly_coeff_coeff] at hc
        simp only [List.replicate_zero, List.nil_append] at hc
        have hw0_C : u' ++ List.replicate (2 * P.r - 1) AB.a ∈ C := hD_sub hw0_in_D_and_G.1
        have hw0_G : u' ++ List.replicate (2 * P.r - 1) AB.a ∈ G_set P := hw0_in_D_and_G.2
        have hΔC0 : ΔC.coeff (u' ++ List.replicate (2 * P.r - 1) AB.a) = 0 := by
          rw [show ΔC = (FPS.char C : FPS AB ℤ) - FPS.char (G_set P : Set (List AB)) from rfl,
            ReutenauerFactorization.sub_coeff, FPS.char_coeff_mem hw0_C,
            FPS.char_coeff_mem (Finset.mem_coe.mpr hw0_G), sub_self]
        omega
      -- Condition 2: for 1 ≤ i ≤ 2*P.r - 1, g.coeff i ≤ f.coeff i
      have hg_le_f : ∀ i : ℕ, 1 ≤ i → i ≤ 2 * P.r - 1 → g.coeff i ≤ f.coeff i := by
        intro i hi1 hi2
        have hc := congrArg (fun p : Polynomial ℤ => p.coeff i) hΔC_k
        rw [Polynomial.coeff_sub, sliceBPoly_coeff_coeff] at hc
        have hnotG : List.replicate i AB.a ++ u' ++ List.replicate (2 * P.r - 1) AB.a ∉ G_set P :=
          G_set_mem_of_a_pos_initial_a_lt_p hi1 (by omega) hu' (2 * P.r - 1)
        have hG0 : (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ).coeff
            (List.replicate i AB.a ++ u' ++ List.replicate (2 * P.r - 1) AB.a) = 0 :=
          FPS.char_coeff_not_mem (by simpa using hnotG)
        have hC_nn : 0 ≤ (FPS.char C : FPS AB ℤ).coeff
            (List.replicate i AB.a ++ u' ++ List.replicate (2 * P.r - 1) AB.a) := by
          classical
          rw [FPS.char_coeff]
          split_ifs <;> omega
        have hΔC_nn : 0 ≤ ΔC.coeff (List.replicate i AB.a ++ u' ++ List.replicate (2 * P.r - 1) AB.a) := by
          rw [show ΔC = (FPS.char C : FPS AB ℤ) - FPS.char (G_set P : Set (List AB)) from rfl,
            ReutenauerFactorization.sub_coeff, hG0, sub_zero]
          exact hC_nn
        omega
      -- Condition 3: for all i : ℕ, 0 ≤ g.coeff i
      have hg_nn : ∀ i : ℕ, 0 ≤ g.coeff i := by
        intro i
        have hc := congrArg (fun p : Polynomial ℤ => p.coeff i) hΔC_pk
        rw [sliceBPoly_coeff_coeff] at hc
        have hnotG : List.replicate i AB.a ++ u' ++ List.replicate (P.p + (2 * P.r - 1)) AB.a ∉ G_set P := by
          intro hmem
          have hle := trailing_a_run_G_set_le hmem (by simp [hbu', hj1]) hu' rfl
          omega
        have hG0 : (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ).coeff
            (List.replicate i AB.a ++ u' ++ List.replicate (P.p + (2 * P.r - 1)) AB.a) = 0 :=
          FPS.char_coeff_not_mem (by simpa using hnotG)
        have hC_nn : 0 ≤ (FPS.char C : FPS AB ℤ).coeff
            (List.replicate i AB.a ++ u' ++ List.replicate (P.p + (2 * P.r - 1)) AB.a) := by
          classical
          rw [FPS.char_coeff]
          split_ifs <;> omega
        have hΔC_nn : 0 ≤ ΔC.coeff (List.replicate i AB.a ++ u' ++ List.replicate (P.p + (2 * P.r - 1)) AB.a) := by
          rw [show ΔC = (FPS.char C : FPS AB ℤ) - FPS.char (G_set P : Set (List AB)) from rfl,
            ReutenauerFactorization.sub_coeff, hG0, sub_zero]
          exact hC_nn
        omega
      have hf_nn : ∀ i : ℕ, 0 ≤ f.coeff i := by
        intro i
        cases i with
        | zero => rw [hfg0]; exact hg_nn 0
        | succ i' =>
          by_cases hle : i' + 1 ≤ 2 * P.r - 1
          · exact le_trans (hg_nn (i' + 1)) (hg_le_f (i' + 1) (by omega) hle)
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have hsum_0 : (∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i) = 0 := by
        have hev : f.eval (1 : ℤ) =
            ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (1 : ℤ) ^ i :=
          Polynomial.eval_eq_sum_range 1
        simp only [one_pow, mul_one, hf_eval1] at hev
        exact hev.symm
      have hf_all0 : ∀ i ∈ Finset.range (f.natDegree + 1), f.coeff i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hf_nn i)).mp hsum_0
      apply hf_ne
      ext i
      by_cases hi : i ∈ Finset.range (f.natDegree + 1)
      · exact hf_all0 i hi
      · rw [Finset.mem_range, not_lt] at hi
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hi
    rw [hK0, mul_zero, sliceBPoly_eq_zero_iff] at hKP hKQ
    intro i t
    exact ⟨hKP i t, hKQ i t⟩
  intro w hbw
  obtain ⟨i, t, u, hu, rfl⟩ := exists_bCore_decomp (by omega : 1 ≤ bCount w)
  have hbu : bCount u = j := by simpa using hbw
  have h0 := hK_zero hu hbu i t
  refine ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2, hC_eq_G _ hbw⟩

private theorem binary_locking_aux {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    ∀ j : ℕ, j < P.r → ∀ w : List AB, bCount w = j →
      PF.coeff w = (P0_fps P).coeff w ∧ QF.coeff w = (Q0_fps P).coeff w ∧ (w ∈ C ↔ w ∈ G_set P) := by
  have ⟨hCfin, _⟩ := isMaximalCode_and_finite_of_fac hPF hQF hPF0 hQF0 hfac
  have ⟨hPF_deg, hQF_deg⟩ := exact_degrees_eq hD_sub hC_len hPF hQF hPF0 hQF0 hfac
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjr w hbw
    cases j with
    | zero =>
      exact bCount_zero_locked hD_sub hPF hQF hPF0 hQF0 hfac w hbw
    | succ j' =>
      have hlower : ∀ u : List AB, bCount u < j' + 1 →
          PF.coeff u = (P0_fps P).coeff u ∧ QF.coeff u = (Q0_fps P).coeff u := by
        intro u hu
        have h := ih (bCount u) hu (by omega) u rfl
        exact ⟨h.1, h.2.1⟩
      exact binary_locking_step hCfin hD_sub hPF hQF hPF_deg hQF_deg hfac
        (by omega) hjr hlower w hbw

/-- **Lemma 2 (`lem:lock`)**: For every finite maximal binary code `C` containing `D_bin`
with maximum word length at most `L = 2p + 3k - 1` and normalized Reutenauer factors `PF, QF`,
all coefficients of `PF`, `QF`, and `C` on words with `w.count AB.b < P.r` agree with the
baseline code `G_set P` and its factors `P0_fps P`, `Q0_fps P`. -/
theorem binary_locking {P : BinaryParams} {n m : ℕ}
    {assign : TokenAssignment P n m} {src dst : Fin m → Fin n}
    {C : Set (List AB)}
    (hD_sub : (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C)
    (hC_len : ∀ w ∈ C, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1)
    {PF QF : FPS AB ℤ} (hPF : PF.IsPoly) (hQF : QF.IsPoly)
    (hPF0 : PF.coeff [] = 1) (hQF0 : QF.coeff [] = 1)
    (hfac : (FPS.char C : FPS AB ℤ) - 1 = PF * (FPS.alpha AB - 1) * QF) :
    ∀ w : List AB, w.count AB.b < P.r →
      PF.coeff w = (P0_fps P).coeff w ∧ QF.coeff w = (Q0_fps P).coeff w ∧ (w ∈ C ↔ w ∈ G_set P) :=
  fun w hw => binary_locking_aux hD_sub hC_len hPF hQF hPF0 hQF0 hfac (bCount w) hw w rfl

end ComplexityFMCInclusion
