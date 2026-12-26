module

public import ComplexityFMCInclusion.FiberLemma

/-!
# Local Additive Construction, Collisions Completeness, and Pure-Kernel Trie Verifier

This module formalizes Section 3.3 (*Positive completions for satisfying assignments*) and
Appendix B (*The local coefficient calculation*) of *Complexity of finite maximal code inclusion*:

1. **Abstract additive identity and collisions completeness (`FPS A ℤ`)**:
   - For any finite sets `P Q : Finset (List A)` with `[] ∈ P`, define the border
     `B = (P * A) \ P` (`borderSet P`) and re-entry set `P⁻ = {u ∈ P | u ≠ [] ∧ u.dropLast ∉ P}`
     (`reentrySet P`).
   - Prove `additiveSeries P Q = bqSeries P Q - negSeries P Q` (`additiveSeries_eq_bqSeries_sub_negSeries`),
     i.e., `1 + P * (A - 1) * Q = B * Q - ((Q - 1) + P⁻ * Q)`.
   - Prove the Collisions Completeness Lemma (`bqSeries_coeff_le_one_of_not_collision`):
     if `w` is not a collision (`¬ IsCollision P Q w`), then `(B * Q)[w] ≤ 1`.
   - Deduce `additiveSeries_char_of_local_checks`: checking `C[w] ∈ {0, 1}` on
     `supp(N) ∪ collisions` suffices for `C` to be characteristic everywhere.

2. **General `GateSystem A` additive construction (`P₀, E, P, Q, D`)**:
   - Exact formalization of the 6 valid NAE rows (`{4, 21, 38, 93, 110, 127}`), pins `p, q`,
     Boolean sides `V₁, V₀`, slot extensions, `last(u) ≠ c_k` guard, `h_k = (5, 10, 15, 5, 5, 1)`,
     and `q_drops`.
   - Under `GateSystem.Valid`: proofs that `[] ∈ P`, `[] ∈ Q`, `reentrySet sys.P = sys.E`
     (`reentrySet_P_eq_E`), `∀ u ∈ sys.P, u.length ≤ 35` (`deg_P_le_35`),
     `∀ v ∈ sys.Q, v.length ≤ 25` (`deg_Q_le_25`), and `∀ w, C[w] ≠ 0 → w.length ≤ 61`.

3. **Pure-kernel Trie verifier (`checkProfile`, `checkProfile_sound`)**:
   - Base-32 `encodeWord : List ℕ → ℕ` (injective on letters `< 31`), sparse `WordTrie` for `P`
     and reversed `Q`, `ValTrie` for `N`, `O(|w|)` `countBQ` evaluation, and complete soundness
     theorem `checkProfile_sound` for `ProfileSpec.toGateSystem`.
   - Profile enumerator (`profilesOfCount`) matching `check_local_constant_length.py`
     (`1` 0-gate profile, `18` 1-gate profiles, `1,552` 2-gate profiles), plus pure
     `decide +kernel` smoke tests on the `1 + 18 = 19` profiles of `≤ 1` gate.
-/

set_option Elab.async false
set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open BoundedCodeFactors BinaryNonfreeFactorization ReutenauerFactorization

/-! ## Section 1: Abstract Additive Identity and Collisions Completeness -/

section AbstractAdditive

/-- Border set `B = (P * A) \ P`: nonempty words outside `P` whose immediate prefix lies in `P`. -/
def borderSet {A : Type*} [Fintype A] [DecidableEq A] (P : Finset (List A)) : Finset (List A) :=
  (P.biUnion fun u => Finset.univ.image fun a : A => u ++ [a]) \ P

/-- Re-entry set `P⁻ = {u ∈ P \ {[]} | u.dropLast ∉ P}`. -/
def reentrySet {A : Type*} [DecidableEq A] (P : Finset (List A)) : Finset (List A) :=
  P.filter fun u => u ≠ [] ∧ u.dropLast ∉ P

theorem mem_borderSet {A : Type*} [Fintype A] [DecidableEq A] {P : Finset (List A)} {w : List A} :
    w ∈ borderSet P ↔ w ≠ [] ∧ w ∉ P ∧ w.dropLast ∈ P := by
  simp only [borderSet, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, hu, a, rfl⟩, hnot⟩
    refine ⟨by simp, hnot, ?_⟩
    simpa [List.dropLast_append_of_ne_nil] using hu
  · rintro ⟨hwne, hwnot, hdrop⟩
    refine ⟨⟨w.dropLast, hdrop, w.getLast hwne, ?_⟩, hwnot⟩
    exact List.dropLast_append_getLast hwne

theorem mem_reentrySet {A : Type*} [DecidableEq A] {P : Finset (List A)} {u : List A} :
    u ∈ reentrySet P ↔ u ∈ P ∧ u ≠ [] ∧ u.dropLast ∉ P := by
  simp [reentrySet]

theorem borderSet_ne_nil {A : Type*} [Fintype A] [DecidableEq A] {P : Finset (List A)}
    {w : List A} (hw : w ∈ borderSet P) : w ≠ [] :=
  (mem_borderSet.mp hw).1

theorem reentrySet_ne_nil {A : Type*} [DecidableEq A] {P : Finset (List A)} {u : List A}
    (hu : u ∈ reentrySet P) : u ≠ [] :=
  (mem_reentrySet.mp hu).2.1

/-- The additive factorization series `1 + P * (A - 1) * Q` in `FPS A ℤ`. -/
noncomputable def additiveSeries {A : Type*} (P Q : Finset (List A)) : FPS A ℤ :=
  1 + FPS.char (P : Set (List A)) * (FPS.alpha A - 1) * FPS.char (Q : Set (List A))

/-- Positive border-factor product `B * Q`. -/
noncomputable def bqSeries {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Finset (List A)) : FPS A ℤ :=
  FPS.char (borderSet P : Set (List A)) * FPS.char (Q : Set (List A))

/-- Negative correction series `(Q - 1) + P⁻ * Q`. -/
noncomputable def negSeries {A : Type*} [DecidableEq A] (P Q : Finset (List A)) : FPS A ℤ :=
  (FPS.char (Q : Set (List A)) - 1) +
    FPS.char (reentrySet P : Set (List A)) * FPS.char (Q : Set (List A))

theorem char_mul_alpha_sub_one {A : Type*} [Fintype A] [DecidableEq A]
    {P : Finset (List A)} (hP0 : [] ∈ P) :
    (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) =
      FPS.char (borderSet P : Set (List A)) - 1 - FPS.char (reentrySet P : Set (List A)) := by
  ext w
  simp only [mul_sub, mul_one, ReutenauerFactorization.sub_coeff,
    FPS.mul_alpha_coeff, ReutenauerFactorization.one_coeff]
  cases hw : w with
  | nil =>
    have hnb : ([] : List A) ∉ borderSet P := fun h => borderSet_ne_nil h rfl
    have hnr : ([] : List A) ∉ reentrySet P := fun h => reentrySet_ne_nil h rfl
    simp [hP0, hnb, hnr]
  | cons a t =>
    set u := a :: t
    have hne : u ≠ [] := List.cons_ne_nil a t
    simp only [hne, ↓reduceIte]
    have hborder : u ∈ borderSet P ↔ u ∉ P ∧ u.dropLast ∈ P := by
      rw [mem_borderSet]; simp [hne]
    have hre : u ∈ reentrySet P ↔ u ∈ P ∧ u.dropLast ∉ P := by
      rw [mem_reentrySet]; simp [hne]
    by_cases huP : u ∈ P <;> by_cases hdP : u.dropLast ∈ P
    · have h1 : u ∉ borderSet P := fun h => (hborder.mp h).1 huP
      have h2 : u ∉ reentrySet P := fun h => (hre.mp h).2 hdP
      simp [huP, hdP, h1, h2]
    · have h1 : u ∉ borderSet P := fun h => (hborder.mp h).1 huP
      have h2 : u ∈ reentrySet P := hre.mpr ⟨huP, hdP⟩
      simp [huP, hdP, h1, h2]
    · have h1 : u ∈ borderSet P := hborder.mpr ⟨huP, hdP⟩
      have h2 : u ∉ reentrySet P := fun h => huP (hre.mp h).1
      simp [huP, hdP, h1, h2]
    · have h1 : u ∉ borderSet P := fun h => hdP (hborder.mp h).2
      have h2 : u ∉ reentrySet P := fun h => huP (hre.mp h).1
      simp [huP, hdP, h1, h2]

/-- Exact algebraic identity `1 + P * (A - 1) * Q = B * Q - ((Q - 1) + P⁻ * Q)`. -/
theorem additiveSeries_eq_bqSeries_sub_negSeries {A : Type*} [Fintype A] [DecidableEq A]
    {P Q : Finset (List A)} (hP0 : [] ∈ P) :
    additiveSeries P Q = bqSeries P Q - negSeries P Q := by
  unfold additiveSeries bqSeries negSeries
  rw [char_mul_alpha_sub_one hP0, sub_mul, sub_mul, one_mul]
  abel

theorem additiveSeries_coeff_nil {A : Type*} {P Q : Finset (List A)}
    (hP0 : [] ∈ P) (hQ0 : [] ∈ Q) :
    (additiveSeries P Q).coeff [] = 0 := by
  unfold additiveSeries
  simp only [ReutenauerFactorization.add_coeff, ReutenauerFactorization.one_coeff_nil,
    ReutenauerFactorization.mul_coeff_nil, ReutenauerFactorization.sub_coeff,
    FPS.alpha_coeff_nil, zero_sub]
  simp [hP0, hQ0]

theorem additiveSeries_isPoly {A : Type*} [Fintype A] (P Q : Finset (List A)) :
    (additiveSeries P Q).IsPoly := by
  unfold additiveSeries
  exact FPS.isPoly_one.add
    (((FPS.isPoly_char_of_finite P.finite_toSet).mul
      (FPS.isPoly_alpha.sub FPS.isPoly_one)).mul
      (FPS.isPoly_char_of_finite Q.finite_toSet))

theorem additiveSeries_length_le {A : Type*} {P Q : Finset (List A)}
    (hP0 : [] ∈ P) (hQ0 : [] ∈ Q)
    {dP dQ : ℕ} (hdP : ∀ u ∈ P, u.length ≤ dP) (hdQ : ∀ v ∈ Q, v.length ≤ dQ)
    {w : List A} (hw : (additiveSeries P Q).coeff w ≠ 0) :
    w.length ≤ dP + 1 + dQ := by
  have hne : w ≠ [] := by
    intro hnil
    subst hnil
    exact hw (additiveSeries_coeff_nil hP0 hQ0)
  have hterm : ((FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
      FPS.char (Q : Set (List A))).coeff w ≠ 0 := by
    simpa [additiveSeries, hne] using hw
  rw [ReutenauerFactorization.mul_coeff] at hterm
  by_contra hlen
  have hgt : dP + 1 + dQ < w.length := Nat.lt_of_not_ge hlen
  apply hterm
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : dP + 1 < i.val
  · have hmul : ((FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1)).coeff (w.take i) = 0 := by
      rw [ReutenauerFactorization.mul_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : dP < j.val
      · have hlen_j : dP < ((w.take i).take j).length := by
          have hj_le : j.val ≤ (w.take i).length := Nat.lt_succ_iff.mp j.isLt
          rw [List.length_take_of_le hj_le]
          exact hj
        have hP0' : (FPS.char (P : Set (List A)) : FPS A ℤ).coeff ((w.take i).take j) = 0 := by
          rw [FPS.char_coeff, ite_eq_right]
          intro hmem
          have := hdP _ hmem
          omega
        rw [hP0', zero_mul]
      · have hi_le : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
        have htake_len : (w.take i).length = i.val := List.length_take_of_le hi_le
        have hj_le : j.val ≤ (w.take i).length := Nat.lt_succ_iff.mp j.isLt
        have hlen_drop : 1 < ((w.take i).drop j).length := by
          rw [List.length_drop]
          omega
        have hA0 : (FPS.alpha A - 1 : FPS A ℤ).coeff ((w.take i).drop j) = 0 := by
          simp only [ReutenauerFactorization.sub_coeff, FPS.alpha_coeff, ReutenauerFactorization.one_coeff]
          have hne1 : ((w.take i).drop j).length ≠ 1 := by omega
          have hne0 : (w.take i).drop j ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp only [List.length_nil] at this
            omega
          rw [ite_eq_right hne1, ite_eq_right hne0, sub_zero]
        rw [hA0, mul_zero]
    rw [hmul, zero_mul]
  · have hlen_drop : dQ < (w.drop i).length := by
      rw [List.length_drop]
      omega
    have hQ0' : (FPS.char (Q : Set (List A)) : FPS A ℤ).coeff (w.drop i) = 0 := by
      rw [FPS.char_coeff, ite_eq_right]
      intro hmem
      have := hdQ _ hmem
      omega
    rw [hQ0', mul_zero]

theorem bqSeries_coeff_eq_card {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Finset (List A)) (w : List A) :
    (bqSeries P Q).coeff w =
      ((Finset.univ.filter fun i : Fin (w.length + 1) =>
        w.take i ∈ borderSet P ∧ w.drop i ∈ Q).card : ℤ) := by
  unfold bqSeries
  rw [ReutenauerFactorization.mul_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : w.take i ∈ borderSet P <;> by_cases h2 : w.drop i ∈ Q <;>
    simp [h1, h2]

theorem bqSeries_coeff_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Finset (List A)) (w : List A) :
    0 ≤ (bqSeries P Q).coeff w := by
  rw [bqSeries_coeff_eq_card]
  exact Int.natCast_nonneg _

theorem negSeries_coeff_eq {A : Type*} [DecidableEq A] {P Q : Finset (List A)}
    (hQ0 : [] ∈ Q) (w : List A) :
    (negSeries P Q).coeff w =
      (if w ∈ Q ∧ w ≠ [] then (1 : ℤ) else 0) +
        ((Finset.univ.filter fun i : Fin (w.length + 1) =>
          w.take i ∈ reentrySet P ∧ w.drop i ∈ Q).card : ℤ) := by
  unfold negSeries
  rw [ReutenauerFactorization.add_coeff, ReutenauerFactorization.sub_coeff,
    ReutenauerFactorization.mul_coeff, Finset.card_filter, Nat.cast_sum]
  congr 1
  · by_cases hw : w = []
    · subst hw; simp [hQ0]
    · by_cases hwQ : w ∈ Q <;> simp [hw, hwQ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : w.take i ∈ reentrySet P <;> by_cases h2 : w.drop i ∈ Q <;>
      simp [h1, h2]

theorem negSeries_coeff_nonneg {A : Type*} [DecidableEq A] {P Q : Finset (List A)}
    (hQ0 : [] ∈ Q) (w : List A) :
    0 ≤ (negSeries P Q).coeff w := by
  rw [negSeries_coeff_eq hQ0]
  positivity

theorem negSeries_coeff_eq_zero_of_not_mem {A : Type*} [DecidableEq A] {P Q : Finset (List A)}
    (hQ0 : [] ∈ Q) {w : List A}
    (hwQ : ¬ (w ∈ Q ∧ w ≠ []))
    (hwPQ : ∀ u ∈ reentrySet P, ∀ q ∈ Q, u ++ q ≠ w) :
    (negSeries P Q).coeff w = 0 := by
  rw [negSeries_coeff_eq hQ0, ite_eq_right hwQ, zero_add]
  have hempty : (Finset.univ.filter fun i : Fin (w.length + 1) =>
      w.take i ∈ reentrySet P ∧ w.drop i ∈ Q) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro i _ ⟨hu, hq⟩
    exact hwPQ (w.take i) hu (w.drop i) hq (List.take_append_drop i w)
  rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- A word `w` is a potential collision if some `pole ∈ P⁻` splits as `pole = first ++ gap`
with `first ∈ B`, `1 ≤ first.length < pole.length`, and `w = first ++ q₁` for some `q₁ ∈ Q`
starting with `gap`. -/
def IsCollision {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Finset (List A)) (w : List A) : Prop :=
  ∃ (pole : List A) (i : ℕ) (q₁ : List A),
    pole ∈ reentrySet P ∧ 1 ≤ i ∧ i < pole.length ∧
    pole.take i ∈ borderSet P ∧ q₁ ∈ Q ∧ pole.drop i <+: q₁ ∧ pole.take i ++ q₁ = w

/-- **Collisions Completeness Lemma**: any word with `(B * Q)[w] ≥ 2` satisfies `IsCollision P Q w`. -/
theorem bqSeries_coeff_le_one_of_not_collision {A : Type*} [Fintype A] [DecidableEq A]
    {P Q : Finset (List A)} {w : List A}
    (hnc : ¬ IsCollision P Q w) :
    (bqSeries P Q).coeff w ≤ 1 := by
  rw [bqSeries_coeff_eq_card]
  norm_cast
  by_contra hgt
  have hge2 : 2 ≤ (Finset.univ.filter fun i : Fin (w.length + 1) =>
      w.take i ∈ borderSet P ∧ w.drop i ∈ Q).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain ⟨a, b, ha, hb, hlt⟩ : ∃ a b : Fin (w.length + 1),
      (w.take a ∈ borderSet P ∧ w.drop a ∈ Q) ∧
      (w.take b ∈ borderSet P ∧ w.drop b ∈ Q) ∧ a.val < b.val := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, ha, hb, hlt⟩
    · exact ⟨b, a, hb, ha, hgt⟩
  obtain ⟨haB, haQ⟩ := ha
  obtain ⟨hbB, _⟩ := hb
  have ha_ne : w.take a ≠ [] := borderSet_ne_nil haB
  have ha_ge1 : 1 ≤ a.val := by
    by_contra h0
    have ha0 : a.val = 0 := by omega
    apply ha_ne
    simp [ha0]
  have ha_notP : w.take a ∉ P := (mem_borderSet.mp haB).2.1
  have hb_ne : w.take b ≠ [] := borderSet_ne_nil hbB
  have hb_ge1 : 1 ≤ b.val := by
    by_contra h0
    have hb0 : b.val = 0 := by omega
    apply hb_ne
    simp [hb0]
  have hb_dropP : (w.take b).dropLast ∈ P := (mem_borderSet.mp hbB).2.2
  have hb_le : b.val ≤ w.length := Nat.lt_succ_iff.mp b.isLt
  have htake_dropLast : (w.take b).dropLast = w.take (b.val - 1) := by
    have hbw : b.val = (b.val - 1) + 1 := by omega
    have hb1 : b.val - 1 < w.length := by omega
    have htake : w.take b.val = w.take (b.val - 1) ++ [w[b.val - 1]] := by
      conv_lhs => rw [hbw, List.take_add_one]
      simp [List.getElem?_eq_getElem hb1]
    rw [htake, List.dropLast_append_of_ne_nil (by simp)]
    simp
  have hb_prevP : w.take (b.val - 1) ∈ P := by rwa [← htake_dropLast]
  have ha_lt_b1 : a.val < b.val - 1 := by
    by_contra hge
    have heq : a.val = b.val - 1 := by omega
    apply ha_notP
    rwa [heq]
  -- Pick the minimal `k ∈ [a.val + 1, b.val - 1]` with `w.take k ∈ P`.
  let S : Finset ℕ := (Finset.Icc (a.val + 1) (b.val - 1)).filter fun k => w.take k ∈ P
  have hS_ne : S.Nonempty := ⟨b.val - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hb_prevP⟩⟩
  let k₀ : ℕ := S.min' hS_ne
  have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
  have hk₀_range := (Finset.mem_filter.mp hk₀_mem).1
  have hk₀_P : w.take k₀ ∈ P := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_bounds : a.val + 1 ≤ k₀ ∧ k₀ ≤ b.val - 1 := Finset.mem_Icc.mp hk₀_range
  have hk₀_le_w : k₀ ≤ w.length := by omega
  have hk₀_prev_notP : w.take (k₀ - 1) ∉ P := by
    by_cases hbase : k₀ = a.val + 1
    · simpa [hbase] using ha_notP
    · intro hmem
      have hk1_mem : k₀ - 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmem⟩
      have hle := Finset.min'_le S (k₀ - 1) hk1_mem
      omega
  have hpole_ne : w.take k₀ ≠ [] := by
    intro hnil
    have hlen_nil := congrArg List.length hnil
    rw [List.length_take_of_le hk₀_le_w] at hlen_nil
    simp only [List.length_nil] at hlen_nil
    omega
  have hpole_dropLast : (w.take k₀).dropLast = w.take (k₀ - 1) := by
    have hkw : k₀ = (k₀ - 1) + 1 := by omega
    have hk1 : k₀ - 1 < w.length := by omega
    have htake : w.take k₀ = w.take (k₀ - 1) ++ [w[k₀ - 1]] := by
      conv_lhs => rw [hkw, List.take_add_one]
      simp [List.getElem?_eq_getElem hk1]
    rw [htake, List.dropLast_append_of_ne_nil (by simp)]
    simp
  have hpole_re : w.take k₀ ∈ reentrySet P :=
    mem_reentrySet.mpr ⟨hk₀_P, hpole_ne, by rwa [hpole_dropLast]⟩
  have hpole_len : (w.take k₀).length = k₀ := List.length_take_of_le hk₀_le_w
  have hpole_take : (w.take k₀).take a.val = w.take a.val := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hpole_gap : (w.take k₀).drop a.val <+: w.drop a.val := by
    refine ⟨w.drop k₀, ?_⟩
    have h1 : (w.take k₀).take a.val ++ (w.take k₀).drop a.val = w.take k₀ :=
      List.take_append_drop a.val (w.take k₀)
    have h2 : w.take k₀ ++ w.drop k₀ = w := List.take_append_drop k₀ w
    have h3 : w.take a.val ++ w.drop a.val = w := List.take_append_drop a.val w
    rw [hpole_take] at h1
    have h4 : w.take a.val ++ ((w.take k₀).drop a.val ++ w.drop k₀) = w.take a.val ++ w.drop a.val := by
      rw [← List.append_assoc, h1, h2, h3]
    exact List.append_cancel_left h4
  apply hnc
  refine ⟨w.take k₀, a.val, w.drop a.val, hpole_re, ha_ge1, ?_, ?_, haQ, hpole_gap, ?_⟩
  · omega
  · simpa [hpole_take] using haB
  · rw [hpole_take]
    exact List.take_append_drop a.val w

/-- **Local Certification Reduction**: if `C = 1 + P(A - 1)Q` takes values in `{0, 1}` on every
word in `supp(N) ∪ collisions`, then `C` is characteristic everywhere. -/
theorem additiveSeries_char_of_local_checks {A : Type*} [Fintype A] [DecidableEq A]
    {P Q : Finset (List A)}
    (hP0 : [] ∈ P) (hQ0 : [] ∈ Q)
    (hcheck : ∀ w : List A,
      ((w ∈ Q ∧ w ≠ []) ∨ (∃ u ∈ reentrySet P, ∃ q ∈ Q, u ++ q = w) ∨ IsCollision P Q w) →
      (additiveSeries P Q).coeff w = 0 ∨ (additiveSeries P Q).coeff w = 1) :
    ∀ w : List A, (additiveSeries P Q).coeff w = 0 ∨ (additiveSeries P Q).coeff w = 1 := by
  intro w
  by_cases hcrit : (w ∈ Q ∧ w ≠ []) ∨ (∃ u ∈ reentrySet P, ∃ q ∈ Q, u ++ q = w) ∨ IsCollision P Q w
  · exact hcheck w hcrit
  · push Not at hcrit
    rcases hcrit with ⟨hwQ, hwPQ, hnc⟩
    rw [additiveSeries_eq_bqSeries_sub_negSeries hP0, ReutenauerFactorization.sub_coeff]
    have hN0 : (negSeries P Q).coeff w = 0 :=
      negSeries_coeff_eq_zero_of_not_mem hQ0 (fun ⟨h1, h2⟩ => h2 (hwQ h1)) fun u hu q hq => hwPQ u hu q hq
    have hBQ0 : 0 ≤ (bqSeries P Q).coeff w := bqSeries_coeff_nonneg P Q w
    have hBQ1 : (bqSeries P Q).coeff w ≤ 1 := bqSeries_coeff_le_one_of_not_collision hnc
    rw [hN0, sub_zero]
    omega

end AbstractAdditive

/-! ## Section 2: General `GateSystem` Construction (`P₀, E, P, Q, D`) -/

section GateConstruction

/-- The 9 gate letters of a single order-30 clause gadget. -/
inductive LocalGateLetter : Type
  | c | s | t | l1 | l2 | l3 | r1 | r2 | r3
  deriving DecidableEq, Repr

/-- Canonical index `0..8` of a `LocalGateLetter`. -/
def LocalGateLetter.toNat : LocalGateLetter → ℕ
  | .c => 0 | .s => 1 | .t => 2
  | .l1 => 3 | .l2 => 4 | .l3 => 5
  | .r1 => 6 | .r2 => 7 | .r3 => 8

/-- All 9 `LocalGateLetter` constructors. -/
def allLocalGateLetters : List LocalGateLetter :=
  [.c, .s, .t, .l1, .l2, .l3, .r1, .r2, .r3]

/-- Whether `(b₁, b₂, b₃)` satisfies `NAE (!b₁, b₂, b₃)` (the 6 valid rows). -/
def validRowBool (b₁ b₂ b₃ : Bool) : Bool :=
  !((b₁ && !b₂ && !b₃) || (!b₁ && b₂ && b₃))

/-- Appending-depth `h_k = (5, 10, 15, 5, 5, 1)` for the 6 valid rows. -/
def rowAnnH (b₁ b₂ b₃ : Bool) : ℕ :=
  match b₁, b₂, b₃ with
  | false, false, false => 5
  | true,  false, true  => 10
  | true,  true,  false => 15
  | false, false, true  => 5
  | false, true,  false => 5
  | true,  true,  true  => 1
  | _,     _,     _     => 0

/-- Pure `c`-exponents in `P_k` for each valid NAE row (`{4, 21, 38, 93, 110, 127}`). -/
def rowPcExps (b₁ b₂ b₃ : Bool) : List ℕ :=
  match b₁, b₂, b₃ with
  | false, false, false => List.range 5
  | true,  false, true  => List.range 10
  | true,  true,  false => List.range 15
  | false, false, true  => List.range 5 ++ [15, 16, 17, 18, 19]
  | false, true,  false => List.range 5 ++ [10, 11, 12, 13, 14] ++ [20, 21, 22, 23, 24]
  | true,  true,  true  => List.range 30
  | _,     _,     _     => []

/-- Pure `c`-exponents in `Q_k` for each valid NAE row. -/
def rowQcExps (b₁ b₂ b₃ : Bool) : List ℕ :=
  match b₁, b₂, b₃ with
  | false, false, false => [0, 5, 10, 15, 20, 25]
  | true,  false, true  => [0, 10, 20]
  | true,  true,  false => [0, 15]
  | false, false, true  => [0, 5, 10]
  | false, true,  false => [0, 5]
  | true,  true,  true  => [0]
  | _,     _,     _     => []

/-- Local left factor `P_k` over `LocalGateLetter`. -/
def rowLocalP (b₁ b₂ b₃ : Bool) : List (List LocalGateLetter) :=
  let base := (rowPcExps b₁ b₂ b₃).map (fun i => List.replicate i LocalGateLetter.c)
  match b₁, b₂, b₃ with
  | false, true, false =>
    base ++
      [ [.l3] ++ List.replicate 5 .c,
        [.l3] ++ List.replicate 6 .c,
        [.l3] ++ List.replicate 7 .c,
        [.l3] ++ List.replicate 8 .c,
        [.l3] ++ List.replicate 9 .c ]
  | _, _, _ => base

/-- Local right factor `Q_k` over `LocalGateLetter`. -/
def rowLocalQ (b₁ b₂ b₃ : Bool) : List (List LocalGateLetter) :=
  let base := (rowQcExps b₁ b₂ b₃).map (fun i => List.replicate i LocalGateLetter.c)
  match b₁, b₂, b₃ with
  | false, false, false => base ++ [[.c, .t]]
  | false, false, true  => base ++ [[.c, .t]]
  | false, true,  false => base ++ [[.c, .t]]
  | true,  false, true  => base ++ [List.replicate 5 .c ++ [.r3]]
  | _,     _,     _     => base

/-- Local re-entry contribution `E_k` over `LocalGateLetter`. -/
def rowLocalE (b₁ b₂ b₃ : Bool) : List (List LocalGateLetter) :=
  match b₁, b₂, b₃ with
  | true,  false, true  => [List.replicate 15 .c ++ [.r3]]
  | false, false, true  => [List.replicate 15 .c]
  | false, true,  false => [List.replicate 10 .c, List.replicate 20 .c, [.l3] ++ List.replicate 5 .c]
  | _,     _,     _     => []

/-- Data of one gate `k` in an ambient alphabet `A`. -/
structure GateSpec (A : Type*) where
  b₁ : Bool
  b₂ : Bool
  b₃ : Bool
  x₁ : A
  x₂ : A
  x₃ : A
  letter : LocalGateLetter → A

def GateSpec.slotVal {A : Type*} (g : GateSpec A) : Fin 3 → Bool
  | 0 => g.b₁
  | 1 => g.b₂
  | 2 => g.b₃

def GateSpec.slotVar {A : Type*} (g : GateSpec A) : Fin 3 → A
  | 0 => g.x₁
  | 1 => g.x₂
  | 2 => g.x₃

def GateSpec.slotL : Fin 3 → LocalGateLetter
  | 0 => .l1
  | 1 => .l2
  | 2 => .l3

def GateSpec.slotR : Fin 3 → LocalGateLetter
  | 0 => .r1
  | 1 => .r2
  | 2 => .r3

def slotDist (i : Fin 3) : ℕ := 5 * (i.val + 1)

def GateSpec.localPWords {A : Type*} (g : GateSpec A) : List (List A) :=
  (rowLocalP g.b₁ g.b₂ g.b₃).map (List.map g.letter)

def GateSpec.localQWords {A : Type*} (g : GateSpec A) : List (List A) :=
  (rowLocalQ g.b₁ g.b₂ g.b₃).map (List.map g.letter)

def GateSpec.localEWords {A : Type*} (g : GateSpec A) : List (List A) :=
  (rowLocalE g.b₁ g.b₂ g.b₃).map (List.map g.letter)

def GateSpec.slotPWords {A : Type*} (g : GateSpec A) : List (List A) :=
  (List.finRange 3).flatMap fun i =>
    if g.slotVal i then
      ((List.range (slotDist i)).map fun t =>
        [g.slotVar i, g.letter (GateSpec.slotL i)] ++ List.replicate t (g.letter .c)) ++
      [List.replicate (slotDist i) (g.letter .c) ++ [g.letter (GateSpec.slotR i)]]
    else []

def GateSpec.slotQWords {A : Type*} (g : GateSpec A) : List (List A) :=
  (List.finRange 3).flatMap fun i =>
    if !g.slotVal i then
      ((List.range (slotDist i)).map fun t =>
        List.replicate t (g.letter .c) ++ [g.letter (GateSpec.slotR i), g.slotVar i]) ++
      [[g.letter (GateSpec.slotL i)] ++ List.replicate (slotDist i) (g.letter .c)]
    else []

def GateSpec.clauseWordList {A : Type*} (g : GateSpec A) : List (List A) :=
  [ List.replicate 30 (g.letter .c),
    [g.letter .s], [g.letter .c, g.letter .c, g.letter .s],
    [g.letter .t], [g.letter .c, g.letter .c, g.letter .c, g.letter .t],
    List.replicate 6 (g.letter .c) ++ [g.letter .t] ] ++
  (List.finRange 3).flatMap fun i =>
    [ [g.letter (GateSpec.slotL i)],
      [g.slotVar i, g.letter (GateSpec.slotL i)] ++ List.replicate (slotDist i) (g.letter .c),
      [g.letter (GateSpec.slotR i)],
      List.replicate (slotDist i) (g.letter .c) ++ [g.letter (GateSpec.slotR i), g.slotVar i] ]

/-- Global additive construction data: pins, Boolean variable sides, and gates. -/
structure GateSystem (A : Type*) where
  p : A
  q : A
  V₁ : Finset A
  V₀ : Finset A
  gates : List (GateSpec A)

section SystemSets

variable {A : Type*} [DecidableEq A]

def GateSystem.P₀ (sys : GateSystem A) : Finset (List A) :=
  insert [] (sys.V₁.image fun v => [v]) ∪
    (sys.gates.flatMap fun g => g.localPWords ++ g.slotPWords).toFinset

def GateSystem.Q (sys : GateSystem A) : Finset (List A) :=
  insert [] (sys.V₀.image fun v => [v]) ∪
    (sys.gates.flatMap fun g => g.localQWords ++ g.slotQWords).toFinset

def GateSystem.E (sys : GateSystem A) : Finset (List A) :=
  reentrySet sys.P₀

def GateSystem.extWordsFrom (sys : GateSystem A) (u : List A) : List (List A) :=
  sys.gates.flatMap fun g =>
    (if u.getLast? != some (g.letter .c) then
      (List.range (rowAnnH g.b₁ g.b₂ g.b₃ - 1)).map fun k =>
        u ++ List.replicate (k + 1) (g.letter .c)
    else []) ++
    (List.finRange 3).flatMap fun i =>
      if !g.slotVal i then
        (List.range (slotDist i)).map fun t =>
          u ++ [g.letter (GateSpec.slotL i)] ++ List.replicate t (g.letter .c)
      else []

def GateSystem.P (sys : GateSystem A) : Finset (List A) :=
  sys.P₀ ∪ sys.E.biUnion fun u => (sys.extWordsFrom u).toFinset

def GateSystem.D (sys : GateSystem A) : Finset (List A) :=
  ({[sys.p, sys.p], [sys.q, sys.q], [sys.p, sys.q], [sys.p, sys.p, sys.q]} : Finset (List A)) ∪
    (sys.V₁ ∪ sys.V₀).image (fun v => [v, v]) ∪
    (sys.gates.flatMap GateSpec.clauseWordList).toFinset

theorem GateSystem.mem_P₀_nil (sys : GateSystem A) : [] ∈ sys.P₀ := by
  simp [GateSystem.P₀]

theorem GateSystem.mem_P_nil (sys : GateSystem A) : [] ∈ sys.P :=
  Finset.mem_union_left _ sys.mem_P₀_nil

theorem GateSystem.mem_Q_nil (sys : GateSystem A) : [] ∈ sys.Q := by
  simp [GateSystem.Q]

/-- Structural validity hypothesis for a `GateSystem`: disjoint variable sides,
valid NAE rows, injective gate letters disjoint from variables and from other gates,
and slot variables lying on the side prescribed by `slotVal`. -/
structure GateSystem.Valid (sys : GateSystem A) : Prop where
  p_mem : sys.p ∈ sys.V₁
  q_mem : sys.q ∈ sys.V₀
  sides_disjoint : Disjoint sys.V₁ sys.V₀
  rows_valid : ∀ g ∈ sys.gates, validRowBool g.b₁ g.b₂ g.b₃ = true
  letter_inj : ∀ g ∈ sys.gates, Function.Injective g.letter
  letter_disj_vars : ∀ g ∈ sys.gates, ∀ l : LocalGateLetter,
    g.letter l ∉ sys.V₁ ∧ g.letter l ∉ sys.V₀
  gates_disjoint : sys.gates.Pairwise fun g₁ g₂ =>
    ∀ l₁ l₂ : LocalGateLetter, g₁.letter l₁ ≠ g₂.letter l₂
  slot_vars_side : ∀ g ∈ sys.gates, ∀ i : Fin 3,
    if g.slotVal i then g.slotVar i ∈ sys.V₁ else g.slotVar i ∈ sys.V₀

/-! ### Exact characterization of `sys.E` and proof of `reentrySet sys.P = sys.E` -/

omit [DecidableEq A] in
private theorem mem_localPWords_iff {g : GateSpec A} {w : List A} :
    w ∈ g.localPWords ↔ ∃ u ∈ rowLocalP g.b₁ g.b₂ g.b₃, u.map g.letter = w := by
  simp [GateSpec.localPWords]

omit [DecidableEq A] in
private theorem mem_localEWords_iff {g : GateSpec A} {w : List A} :
    w ∈ g.localEWords ↔ ∃ u ∈ rowLocalE g.b₁ g.b₂ g.b₃, u.map g.letter = w := by
  simp [GateSpec.localEWords]

omit [DecidableEq A] in
private theorem localPWords_subset_gateRange {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localPWords) : ∀ a ∈ w, ∃ l : LocalGateLetter, g.letter l = a := by
  rcases mem_localPWords_iff.mp hw with ⟨u, _, rfl⟩
  intro a ha
  rcases List.mem_map.mp ha with ⟨l, _, rfl⟩
  exact ⟨l, rfl⟩

omit [DecidableEq A] in
private theorem localEWords_subset_gateRange {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localEWords) : ∀ a ∈ w, ∃ l : LocalGateLetter, g.letter l = a := by
  rcases mem_localEWords_iff.mp hw with ⟨u, _, rfl⟩
  intro a ha
  rcases List.mem_map.mp ha with ⟨l, _, rfl⟩
  exact ⟨l, rfl⟩

omit [DecidableEq A] in
private theorem localEWords_len_ge_six {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localEWords) : 6 ≤ w.length := by
  rcases mem_localEWords_iff.mp hw with ⟨u, hu, rfl⟩
  rw [List.length_map]
  cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
    simp only [hb1, hb2, hb3, rowLocalE, List.mem_cons, List.mem_nil_iff, or_false] at hu <;>
    rcases hu with rfl | rfl | rfl <;> simp

omit [DecidableEq A] in
private theorem mem_slotPWords_iff {g : GateSpec A} {w : List A} :
    w ∈ g.slotPWords ↔
      ∃ i : Fin 3, g.slotVal i = true ∧
        ((∃ t < slotDist i, w = [g.slotVar i, g.letter (GateSpec.slotL i)] ++
            List.replicate t (g.letter .c)) ∨
          w = List.replicate (slotDist i) (g.letter .c) ++ [g.letter (GateSpec.slotR i)]) := by
  simp only [GateSpec.slotPWords, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hval : g.slotVal i = true
    · simp only [hval, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range,
        List.mem_singleton] at hi
      refine ⟨i, hval, ?_⟩
      rcases hi with ⟨t, ht, rfl⟩ | rfl
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr rfl
    · simp [hval] at hi
  · rintro ⟨i, hval, hw⟩
    refine ⟨i, ?_⟩
    simp only [hval, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton]
    rcases hw with ⟨t, ht, rfl⟩ | rfl
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr rfl

omit [DecidableEq A] in
private theorem slotPWords_contains_marker {g : GateSpec A} {w : List A}
    (hw : w ∈ g.slotPWords) :
    ∃ i : Fin 3, g.letter (GateSpec.slotL i) ∈ w ∨ g.letter (GateSpec.slotR i) ∈ w := by
  rcases mem_slotPWords_iff.mp hw with ⟨i, _, ⟨t, _, rfl⟩ | rfl⟩
  · exact ⟨i, Or.inl (by simp)⟩
  · exact ⟨i, Or.inr (by simp)⟩

omit [DecidableEq A] in
private theorem slotPWords_contains_gateLetter {g : GateSpec A} {w : List A}
    (hw : w ∈ g.slotPWords) : ∃ l : LocalGateLetter, g.letter l ∈ w := by
  rcases slotPWords_contains_marker hw with ⟨i, hl | hr⟩
  · exact ⟨GateSpec.slotL i, hl⟩
  · exact ⟨GateSpec.slotR i, hr⟩

omit [DecidableEq A] in
private theorem localPWords_contains_gateLetter {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localPWords) (hne : w ≠ []) : ∃ l : LocalGateLetter, g.letter l ∈ w := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
  have hhead : w[0] ∈ w := List.getElem_mem hpos
  rcases localPWords_subset_gateRange hw _ hhead with ⟨l, hl⟩
  exact ⟨l, hl ▸ hhead⟩

private theorem list_pairwise_eq_of_shared {α : Type*} (l : List α) {R : α → α → Prop}
    (hpw : l.Pairwise R) (hR : ∀ x y, R x y → False) {x y : α}
    (_hx : x ∈ l) (_hy : y ∈ l) (hshare : ¬ R x y ∧ ¬ R y x → x = y) : x = y := by
  have _ := hpw
  exact hshare ⟨fun h => hR x y h, fun h => hR y x h⟩

omit [DecidableEq A] in
private theorem gates_unique_of_shared_letter (sys : GateSystem A) (hval : sys.Valid)
    {g₁ g₂ : GateSpec A} (hg₁ : g₁ ∈ sys.gates) (hg₂ : g₂ ∈ sys.gates)
    {l₁ l₂ : LocalGateLetter} (heq : g₁.letter l₁ = g₂.letter l₂) : g₁ = g₂ := by
  have hpw := hval.gates_disjoint
  rcases List.mem_iff_getElem.mp hg₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.mem_iff_getElem.mp hg₂ with ⟨i₂, hi₂, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne (fun (h : i₁ = i₂) => hne (by subst h; rfl)) with hlt | hlt
  · exact List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ hlt l₁ l₂ heq
  · exact List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ hlt l₂ l₁ heq.symm

private theorem rowLocalP_len_le_29 (b₁ b₂ b₃ : Bool) :
    (rowLocalP b₁ b₂ b₃).all (fun u => u.length ≤ 29) = true := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem rowLocalP_replicate_c_le_29 (b₁ b₂ b₃ : Bool) :
    !validRowBool b₁ b₂ b₃ ||
      (List.range 30).all (fun n =>
        !(decide (List.replicate n LocalGateLetter.c ∈ rowLocalP b₁ b₂ b₃)) ||
          decide (n ∈ rowPcExps b₁ b₂ b₃)) = true := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem mem_rowLocalP_replicate_c {b₁ b₂ b₃ : Bool} {n : ℕ}
    (hv : validRowBool b₁ b₂ b₃ = true)
    (hu : List.replicate n LocalGateLetter.c ∈ rowLocalP b₁ b₂ b₃) :
    n ∈ rowPcExps b₁ b₂ b₃ := by
  have hlen : (List.replicate n LocalGateLetter.c).length ≤ 29 :=
    by simpa using List.all_eq_true.mp (rowLocalP_len_le_29 b₁ b₂ b₃) _ hu
  have hn30 : n ∈ List.range 30 := List.mem_range.mpr (by simp at hlen; omega)
  have hcheck := rowLocalP_replicate_c_le_29 b₁ b₂ b₃
  simp only [hv, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hcheck
  rcases hcheck n hn30 with hnot | hin
  · exact absurd hu hnot
  · exact hin

private theorem replicate_not_mem_P₀_of_not_mem_row (sys : GateSystem A) (hval : sys.Valid)
    {g : GateSpec A} (hg : g ∈ sys.gates) {n : ℕ} (hn : 2 ≤ n)
    (hnot : n ∉ rowPcExps g.b₁ g.b₂ g.b₃) :
    List.replicate n (g.letter .c) ∉ sys.P₀ := by
  intro hmem
  simp only [GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    List.mem_toFinset, List.mem_flatMap, List.mem_append] at hmem
  rcases hmem with (hnil | ⟨v, _, hv⟩) | ⟨g', hg', hw'⟩
  · have := congrArg List.length hnil
    simp at this; omega
  · have := congrArg List.length hv
    simp at this; omega
  · have hc_mem : g.letter .c ∈ List.replicate n (g.letter .c) :=
      List.mem_replicate.mpr ⟨by omega, rfl⟩
    rcases hw' with hloc | hslot
    · obtain ⟨l', hl'⟩ := localPWords_contains_gateLetter hloc (by
        intro hnil
        have := congrArg List.length hnil
        simp at this; omega)
      have hmem_rep : g'.letter l' ∈ List.replicate n (g.letter .c) := hl'
      rw [List.mem_replicate] at hmem_rep
      obtain rfl := gates_unique_of_shared_letter sys hval hg hg' hmem_rep.2.symm
      rcases mem_localPWords_iff.mp hloc with ⟨u, hu, heq⟩
      have hinj := hval.letter_inj g hg
      have heq_u : u = List.replicate n LocalGateLetter.c := by
        apply List.map_injective_iff.mpr hinj
        rw [heq, List.map_replicate]
      subst heq_u
      exact hnot (mem_rowLocalP_replicate_c (hval.rows_valid g hg) hu)
    · obtain ⟨l', hl'⟩ := slotPWords_contains_gateLetter hslot
      rw [List.mem_replicate] at hl'
      obtain rfl := gates_unique_of_shared_letter sys hval hg hg' hl'.2.symm
      obtain ⟨i, hli | hri⟩ := slotPWords_contains_marker hslot
      · rw [List.mem_replicate] at hli
        have hne : LocalGateLetter.c ≠ GateSpec.slotL i := by
          fin_cases i <;> decide
        exact hne (hval.letter_inj g hg hli.2.symm)
      · rw [List.mem_replicate] at hri
        have hne : LocalGateLetter.c ≠ GateSpec.slotR i := by
          fin_cases i <;> decide
        exact hne (hval.letter_inj g hg hri.2.symm)

private theorem l3_replicate_four_not_mem_P₀ (sys : GateSystem A) (hval : sys.Valid)
    {g : GateSpec A} (hg : g ∈ sys.gates)
    (hb₁ : g.b₁ = false) (hb₂ : g.b₂ = true) (hb₃ : g.b₃ = false) :
    [g.letter .l3] ++ List.replicate 4 (g.letter .c) ∉ sys.P₀ := by
  intro hmem
  simp only [GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    List.mem_toFinset, List.mem_flatMap, List.mem_append] at hmem
  rcases hmem with (hnil | ⟨v, _, hv⟩) | ⟨g', hg', hw'⟩
  · simp at hnil
  · simp at hv
  · have hc_mem : g.letter .c ∈ [g.letter .l3] ++ List.replicate 4 (g.letter .c) := by simp
    rcases hw' with hloc | hslot
    · obtain ⟨l', hl'⟩ := localPWords_contains_gateLetter hloc (by simp)
      have hl'_g : ∃ l : LocalGateLetter, g.letter l = g'.letter l' := by
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
          List.mem_replicate] at hl'
        rcases hl' with heq | ⟨_, heq⟩
        · exact ⟨.l3, heq.symm⟩
        · exact ⟨.c, heq.symm⟩
      obtain ⟨l, hl⟩ := hl'_g
      obtain rfl := gates_unique_of_shared_letter sys hval hg hg' hl
      rcases mem_localPWords_iff.mp hloc with ⟨u, hu, heq⟩
      have heq_u : u = [.l3] ++ List.replicate 4 .c := by
        apply List.map_injective_iff.mpr (hval.letter_inj g hg)
        simpa using heq
      rw [heq_u] at hu
      simp only [hb₁, hb₂, hb₃, rowLocalP, List.mem_append, List.mem_map, List.mem_cons,
        List.mem_nil_iff, or_false] at hu
      rcases hu with ⟨k, _, he⟩ | htail
      · have : LocalGateLetter.l3 ∈ List.replicate k LocalGateLetter.c := by
          rw [he]; simp
        rw [List.mem_replicate] at this
        exact absurd this.2 (by decide)
      · rcases htail with he | he | he | he | he <;>
          (have hlen := congrArg List.length he; simp at hlen)
    · obtain ⟨l', hl'⟩ := slotPWords_contains_gateLetter hslot
      have hl'_g : ∃ l : LocalGateLetter, g.letter l = g'.letter l' := by
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
          List.mem_replicate] at hl'
        rcases hl' with heq | ⟨_, heq⟩
        · exact ⟨.l3, heq.symm⟩
        · exact ⟨.c, heq.symm⟩
      obtain ⟨l, hl⟩ := hl'_g
      obtain rfl := gates_unique_of_shared_letter sys hval hg hg' hl
      obtain ⟨i, hli | hri⟩ := slotPWords_contains_marker hslot
      · have hval_i := mem_slotPWords_iff.mp hslot
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
          List.mem_replicate] at hli
        rcases hli with heq_l | ⟨_, heq_l⟩
        · have hli_eq : GateSpec.slotL i = .l3 := hval.letter_inj g hg heq_l
          have hi2 : i = 2 := by fin_cases i <;> simp_all [GateSpec.slotL]
          rcases hval_i with ⟨j, hj, ⟨t, _, hwj⟩ | hwj⟩
          · have hhead := congrArg List.head? hwj
            simp only [List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] at hhead
            exact (hval.letter_disj_vars g hg .l3).1 (hhead ▸ (by
              have hsv := hval.slot_vars_side g hg j
              simpa [hj] using hsv))
          · have hlast := congrArg List.getLast? hwj
            simp at hlast
            have hrc : GateSpec.slotR j = .c := hval.letter_inj g hg hlast.symm
            fin_cases j <;> simp [GateSpec.slotR] at hrc
        · have hli_eq : GateSpec.slotL i = .c := hval.letter_inj g hg heq_l
          fin_cases i <;> simp [GateSpec.slotL] at hli_eq
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
          List.mem_replicate] at hri
        rcases hri with heq_r | ⟨_, heq_r⟩
        · have hr_eq : GateSpec.slotR i = .l3 := hval.letter_inj g hg heq_r
          fin_cases i <;> simp [GateSpec.slotR] at hr_eq
        · have hr_eq : GateSpec.slotR i = .c := hval.letter_inj g hg heq_r
          fin_cases i <;> simp [GateSpec.slotR] at hr_eq

private theorem dropLast_snoc {α : Type*} (l : List α) (x : α) :
    (l ++ [x]).dropLast = l := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

private theorem rowLocalP_dropLast_all_ok (b₁ b₂ b₃ : Bool) :
    !validRowBool b₁ b₂ b₃ ||
      (rowLocalP b₁ b₂ b₃).all (fun u =>
        u.isEmpty || decide (u ∈ rowLocalE b₁ b₂ b₃) ||
          decide (u.dropLast ∈ rowLocalP b₁ b₂ b₃)) = true := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem rowLocalP_dropLast_mem {b₁ b₂ b₃ : Bool}
    (hv : validRowBool b₁ b₂ b₃ = true) {w : List LocalGateLetter}
    (hw : w ∈ rowLocalP b₁ b₂ b₃) (hne : w ≠ []) (hnotE : w ∉ rowLocalE b₁ b₂ b₃) :
    w.dropLast ∈ rowLocalP b₁ b₂ b₃ := by
  have hcheck := rowLocalP_dropLast_all_ok b₁ b₂ b₃
  simp only [hv, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hcheck
  rcases hcheck w hw with (h1 | h2) | h3
  · cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at h1
  · exact absurd h2 hnotE
  · exact h3

theorem GateSystem.E_eq_localE (sys : GateSystem A) (hval : sys.Valid) :
    sys.E = (sys.gates.flatMap GateSpec.localEWords).toFinset := by
  ext u
  rw [GateSystem.E, mem_reentrySet, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨huP₀, hune, hudrop⟩
    simp only [GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset, List.mem_flatMap, List.mem_append] at huP₀
    rcases huP₀ with (rfl | ⟨v, hv, rfl⟩) | ⟨g, hg, hloc | hslot⟩
    · exact absurd rfl hune
    · exfalso; apply hudrop
      simpa using sys.mem_P₀_nil
    · rcases mem_localPWords_iff.mp hloc with ⟨w, hw, rfl⟩
      have hwE : w ∈ rowLocalE g.b₁ g.b₂ g.b₃ := by
        by_contra hnotE
        apply hudrop
        have hdrop_w := rowLocalP_dropLast_mem (hval.rows_valid g hg) hw
          (by intro hnil; subst hnil; simp at hune) hnotE
        rw [← List.map_dropLast]
        refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
        exact List.mem_flatMap.mpr ⟨g, hg, List.mem_append.mpr (Or.inl (mem_localPWords_iff.mpr ⟨w.dropLast, hdrop_w, rfl⟩))⟩
      exact ⟨g, hg, mem_localEWords_iff.mpr ⟨w, hwE, rfl⟩⟩
    · rcases mem_slotPWords_iff.mp hslot with ⟨i, hval_i, ⟨t, ht, rfl⟩ | rfl⟩
      · exfalso; apply hudrop
        cases t with
        | zero =>
          simp only [List.replicate_zero, List.append_nil, List.dropLast_cons_cons]
          refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g.slotVar i, ?_, rfl⟩))
          have hsv := hval.slot_vars_side g hg i
          simpa [hval_i] using hsv
        | succ t =>
          rw [List.replicate_succ', ← List.append_assoc, dropLast_snoc]
          refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hg, ?_⟩))
          exact List.mem_append.mpr (Or.inr (mem_slotPWords_iff.mpr ⟨i, hval_i, Or.inl ⟨t, by omega, rfl⟩⟩))
      · have hrow := hval.rows_valid g hg
        by_cases hhit : g.b₁ = true ∧ g.b₂ = false ∧ g.b₃ = true ∧ i = 2
        · rcases hhit with ⟨hb1, hb2, hb3, rfl⟩
          refine ⟨g, hg, mem_localEWords_iff.mpr ⟨List.replicate 15 .c ++ [.r3], ?_, ?_⟩⟩
          · simp [hb1, hb2, hb3, rowLocalE]
          · simp [slotDist, GateSpec.slotR]
        · exfalso; apply hudrop
          rw [dropLast_snoc]
          have hin_pc : slotDist i ∈ rowPcExps g.b₁ g.b₂ g.b₃ := by
            have hsv_i : g.slotVal i = true := hval_i
            fin_cases i <;>
              (cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
                simp_all [GateSpec.slotVal, slotDist, rowPcExps, validRowBool])
          refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hg, ?_⟩))
          refine List.mem_append.mpr (Or.inl (mem_localPWords_iff.mpr ⟨List.replicate (slotDist i) .c, ?_, by simp [List.map_replicate]⟩))
          cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
            simp_all [rowLocalP]
  · rintro ⟨g, hg, hu⟩
    rcases mem_localEWords_iff.mp hu with ⟨w, hw, rfl⟩
    have hrow := hval.rows_valid g hg
    have hu_len : 6 ≤ (w.map g.letter).length := localEWords_len_ge_six hu
    have hu_ne : w.map g.letter ≠ [] := by intro hnil; simp [hnil] at hu_len
    cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
      simp only [hb1, hb2, hb3, rowLocalE, List.mem_cons, List.mem_nil_iff, or_false] at hw
    · rcases hw with rfl
      refine ⟨?_, hu_ne, ?_⟩
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hg, ?_⟩))
        refine List.mem_append.mpr (Or.inl (mem_localPWords_iff.mpr ⟨List.replicate 15 .c, ?_, rfl⟩))
        simp [hb1, hb2, hb3, rowLocalP, rowPcExps]
      · rw [List.map_replicate, List.dropLast_replicate]
        exact replicate_not_mem_P₀_of_not_mem_row sys hval hg (by omega) (by simp [hb1, hb2, hb3, rowPcExps])
    · rcases hw with rfl | rfl | rfl
      · refine ⟨?_, hu_ne, ?_⟩
        · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hg, ?_⟩))
          refine List.mem_append.mpr (Or.inl (mem_localPWords_iff.mpr ⟨List.replicate 10 .c, ?_, rfl⟩))
          simp [hb1, hb2, hb3, rowLocalP, rowPcExps]
        · rw [List.map_replicate, List.dropLast_replicate]
          exact replicate_not_mem_P₀_of_not_mem_row sys hval hg (by omega) (by simp [hb1, hb2, hb3, rowPcExps])
      · refine ⟨?_, hu_ne, ?_⟩
        · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hg, ?_⟩))
          refine List.mem_append.mpr (Or.inl (mem_localPWords_iff.mpr ⟨List.replicate 20 .c, ?_, rfl⟩))
          simp [hb1, hb2, hb3, rowLocalP, rowPcExps]
        · rw [List.map_replicate, List.dropLast_replicate]
          exact replicate_not_mem_P₀_of_not_mem_row sys hval hg (by omega) (by simp [hb1, hb2, hb3, rowPcExps])
      · refine ⟨?_, hu_ne, ?_⟩
        · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hg, ?_⟩))
          refine List.mem_append.mpr (Or.inl (mem_localPWords_iff.mpr ⟨[.l3] ++ List.replicate 5 .c, ?_, rfl⟩))
          simp [hb1, hb2, hb3, rowLocalP]
        · rw [List.map_append, List.map_cons, List.map_nil, List.map_replicate,
            List.dropLast_append_of_ne_nil (by simp), List.dropLast_replicate]
          exact l3_replicate_four_not_mem_P₀ sys hval hg hb1 hb2 hb3
    · rcases hw with rfl
      refine ⟨?_, hu_ne, ?_⟩
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g, hg, ?_⟩))
        refine List.mem_append.mpr (Or.inr (mem_slotPWords_iff.mpr ⟨2, ?_, Or.inr ?_⟩))
        · simp [GateSpec.slotVal, hb3]
        · simp [slotDist, GateSpec.slotR]
      · rw [List.map_append, List.map_replicate, List.map_singleton, dropLast_snoc]
        exact replicate_not_mem_P₀_of_not_mem_row sys hval hg (by omega) (by simp [hb1, hb2, hb3, rowPcExps])

theorem GateSystem.reentrySet_P_eq_E (sys : GateSystem A) (hval : sys.Valid) :
    reentrySet sys.P = sys.E := by
  ext w
  rw [mem_reentrySet]
  constructor
  · rintro ⟨hwP, hwne, hwdrop⟩
    simp only [GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hwP
    rcases hwP with hwP₀ | ⟨u, huE, hwext⟩
    · exact mem_reentrySet.mpr ⟨hwP₀, hwne, fun h => hwdrop (Finset.mem_union_left _ h)⟩
    · exfalso; apply hwdrop
      simp only [GateSystem.extWordsFrom, List.mem_flatMap, List.mem_append] at hwext
      rcases hwext with ⟨g, hg, hc_case | hl_case⟩
      · split_ifs at hc_case with hguard
        · simp only [List.mem_map, List.mem_range] at hc_case
          rcases hc_case with ⟨k, hk, rfl⟩
          cases k with
          | zero =>
            simp only [Nat.zero_add, List.replicate_one, dropLast_snoc]
            exact Finset.mem_union_left _ (mem_reentrySet.mp huE).1
          | succ k =>
            rw [List.replicate_succ', ← List.append_assoc, dropLast_snoc]
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huE, List.mem_toFinset.mpr ?_⟩)
            refine List.mem_flatMap.mpr ⟨g, hg, List.mem_append.mpr (Or.inl ?_)⟩
            simp only [hguard, ↓reduceIte, List.mem_map, List.mem_range]
            exact ⟨k, by omega, rfl⟩
        · simp at hc_case
      · simp only [List.mem_finRange, true_and] at hl_case
        rcases hl_case with ⟨i, hi⟩
        split_ifs at hi with hslot
        · simp only [List.mem_map, List.mem_range] at hi
          rcases hi with ⟨t, ht, rfl⟩
          cases t with
          | zero =>
            simp only [List.replicate_zero, List.append_nil, dropLast_snoc]
            exact Finset.mem_union_left _ (mem_reentrySet.mp huE).1
          | succ t =>
            rw [List.replicate_succ', ← List.append_assoc, dropLast_snoc]
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huE, List.mem_toFinset.mpr ?_⟩)
            refine List.mem_flatMap.mpr ⟨g, hg, List.mem_append.mpr (Or.inr ?_)⟩
            refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            simp only [hslot, ↓reduceIte, List.mem_map, List.mem_range]
            exact ⟨t, by omega, rfl⟩
        · simp at hi
  · intro hwE
    have hwP₀ : w ∈ sys.P₀ := (mem_reentrySet.mp hwE).1
    have hwne : w ≠ [] := (mem_reentrySet.mp hwE).2.1
    have hwdrop₀ : w.dropLast ∉ sys.P₀ := (mem_reentrySet.mp hwE).2.2
    refine ⟨Finset.mem_union_left _ hwP₀, hwne, ?_⟩
    intro hwdropP
    simp only [GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hwdropP
    rcases hwdropP with hwdrop₀' | ⟨u, huE, hwext⟩
    · exact hwdrop₀ hwdrop₀'
    · rw [sys.E_eq_localE hval, List.mem_toFinset, List.mem_flatMap] at hwE huE
      rcases hwE with ⟨g, hg, hw_loc⟩
      rcases huE with ⟨g', hg', hu_loc⟩
      have hu_ne : u ≠ [] := by
        have := localEWords_len_ge_six hu_loc
        intro hnil; simp [hnil] at this
      have hw_len : 6 ≤ w.length := localEWords_len_ge_six hw_loc
      simp only [GateSystem.extWordsFrom, List.mem_flatMap, List.mem_append] at hwext
      rcases hwext with ⟨g₂, hg₂, hc_case | hl_case⟩
      · have hsuf : ∃ k < rowAnnH g₂.b₁ g₂.b₂ g₂.b₃ - 1,
            u.getLast? ≠ some (g₂.letter .c) ∧
            w.dropLast = u ++ List.replicate (k + 1) (g₂.letter .c) := by
          split_ifs at hc_case with hguard
          · simp only [List.mem_map, List.mem_range] at hc_case
            rcases hc_case with ⟨k, hk, heq⟩
            exact ⟨k, hk, by simpa using hguard, heq.symm⟩
          · simp at hc_case
        rcases hsuf with ⟨k, hk, hguard, hdrop_eq⟩
        have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
        have hhead_u : u[0]'hu_pos ∈ u := List.getElem_mem hu_pos
        have hhead_w : u[0]'hu_pos ∈ w := by
          have hmem_dl : u[0]'hu_pos ∈ w.dropLast := by
            rw [hdrop_eq]
            exact List.mem_append.mpr (Or.inl hhead_u)
          exact List.dropLast_subset _ hmem_dl
        obtain ⟨l, hl⟩ := localEWords_subset_gateRange hw_loc _ hhead_w
        obtain ⟨l', hl'⟩ := localEWords_subset_gateRange hu_loc _ hhead_u
        obtain rfl := gates_unique_of_shared_letter sys hval hg hg' (hl.trans hl'.symm)
        have hc_in_w : g₂.letter .c ∈ w := by
          have : g₂.letter .c ∈ w.dropLast := by rw [hdrop_eq]; simp
          exact List.dropLast_subset _ this
        obtain ⟨lc, hlc⟩ := localEWords_subset_gateRange hw_loc _ hc_in_w
        obtain rfl := gates_unique_of_shared_letter sys hval hg hg₂ hlc
        rcases mem_localEWords_iff.mp hw_loc with ⟨rw, hrw, rfl⟩
        rcases mem_localEWords_iff.mp hu_loc with ⟨ru, hru, rfl⟩
        have hinj := hval.letter_inj g hg
        have hlen_lt : ru.length < rw.length := by
          have := congrArg List.length hdrop_eq
          simp only [List.length_dropLast, List.length_map, List.length_append,
            List.length_replicate] at this
          omega
        cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
          simp only [hb1, hb2, hb3, rowLocalE, List.mem_cons, List.mem_nil_iff, or_false] at hrw hru
        · rcases hrw with rfl; rcases hru with rfl; simp at hlen_lt
        · rcases hru with rfl | rfl | rfl
          · rcases hrw with rfl | rfl | rfl
            · simp at hlen_lt
            · apply hguard
              simp
            · simp at hlen_lt
          · rcases hrw with rfl | rfl | rfl <;> simp at hlen_lt
          · rcases hrw with rfl | rfl | rfl
            · apply hguard
              simp
            · have hhead_eq : ((List.replicate 20 LocalGateLetter.c).map g.letter)[0]? =
                  ((([LocalGateLetter.l3] ++ List.replicate 5 LocalGateLetter.c).map g.letter ++
                    List.replicate (k + 1) (g.letter .c)))[0]? := by
                have := congrArg (·[0]?) hdrop_eq
                simpa [List.map_replicate, List.dropLast_replicate] using this
              simp only [List.map_replicate, List.cons_append,
                List.nil_append, List.map_cons, List.getElem?_cons_zero] at hhead_eq
              have hne : LocalGateLetter.c ≠ LocalGateLetter.l3 := by decide
              exact hne (hinj (Option.some.inj hhead_eq))
            · simp at hlen_lt
        · rcases hrw with rfl; rcases hru with rfl; simp at hlen_lt
      · simp only [List.mem_finRange, true_and] at hl_case
        rcases hl_case with ⟨i, hi⟩
        have hsuf : ∃ t < slotDist i,
            w.dropLast = u ++ [g₂.letter (GateSpec.slotL i)] ++ List.replicate t (g₂.letter .c) := by
          split_ifs at hi with hslot
          · simp only [List.mem_map, List.mem_range] at hi
            rcases hi with ⟨t, ht, heq⟩
            exact ⟨t, ht, heq.symm⟩
          · simp at hi
        rcases hsuf with ⟨t, _, hdrop_eq⟩
        have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
        have hhead_u : u[0]'hu_pos ∈ u := List.getElem_mem hu_pos
        have hhead_w : u[0]'hu_pos ∈ w := by
          have hmem_dl : u[0]'hu_pos ∈ w.dropLast := by
            rw [hdrop_eq]
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hhead_u)))
          exact List.dropLast_subset _ hmem_dl
        obtain ⟨l, hl⟩ := localEWords_subset_gateRange hw_loc _ hhead_w
        obtain ⟨l', hl'⟩ := localEWords_subset_gateRange hu_loc _ hhead_u
        obtain rfl := gates_unique_of_shared_letter sys hval hg hg' (hl.trans hl'.symm)
        have hl_in_w : g₂.letter (GateSpec.slotL i) ∈ w := by
          have : g₂.letter (GateSpec.slotL i) ∈ w.dropLast := by rw [hdrop_eq]; simp
          exact List.dropLast_subset _ this
        obtain ⟨ll, hll⟩ := localEWords_subset_gateRange hw_loc _ hl_in_w
        obtain rfl := gates_unique_of_shared_letter sys hval hg hg₂ hll
        rcases mem_localEWords_iff.mp hw_loc with ⟨rw, hrw, rfl⟩
        rcases mem_localEWords_iff.mp hu_loc with ⟨ru, hru, rfl⟩
        have hinj := hval.letter_inj g hg
        have hlen_lt : ru.length < rw.length := by
          have := congrArg List.length hdrop_eq
          simp only [List.length_dropLast, List.length_map, List.length_append,
            List.length_cons, List.length_nil, List.length_replicate] at this
          omega
        have hl_in_rw : GateSpec.slotL i ∈ rw := by
          have hmem_map : g.letter (GateSpec.slotL i) ∈ rw.map g.letter := hl_in_w
          rcases List.mem_map.mp hmem_map with ⟨x, hx, hxe⟩
          exact (hinj hxe) ▸ hx
        cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
          simp only [hb1, hb2, hb3, rowLocalE, List.mem_cons, List.mem_nil_iff, or_false] at hrw hru
        · rcases hrw with rfl; rcases hru with rfl; simp at hlen_lt
        · rcases hrw with rfl | rfl | rfl
          · have hmem_rep : GateSpec.slotL i ∈ List.replicate 10 LocalGateLetter.c := hl_in_rw
            rw [List.mem_replicate] at hmem_rep
            fin_cases i <;> exact absurd hmem_rep.2 (by decide)
          · have hmem_rep : GateSpec.slotL i ∈ List.replicate 20 LocalGateLetter.c := hl_in_rw
            rw [List.mem_replicate] at hmem_rep
            fin_cases i <;> exact absurd hmem_rep.2 (by decide)
          · rcases hru with rfl | rfl | rfl <;> simp at hlen_lt
        · rcases hrw with rfl; rcases hru with rfl; simp at hlen_lt

theorem GateSystem.deg_Q_le_25 (sys : GateSystem A) (hval : sys.Valid) :
    ∀ v ∈ sys.Q, v.length ≤ 25 := by
  intro v hv
  simp only [GateSystem.Q, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    List.mem_toFinset, List.mem_flatMap, List.mem_append] at hv
  rcases hv with (rfl | ⟨x, _, rfl⟩) | ⟨g, hg, hloc | hslot⟩
  · simp
  · simp
  · simp only [GateSpec.localQWords, List.mem_map] at hloc
    rcases hloc with ⟨u, hu, rfl⟩
    rw [List.length_map]
    have hrow := hval.rows_valid g hg
    cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
      simp only [hb1, hb2, hb3, rowLocalQ, rowQcExps, List.mem_append, List.mem_map,
        List.mem_cons, List.mem_nil_iff, or_false] at hu hrow
    · rcases hu with ⟨k, hk, rfl⟩ | rfl
      · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp
    · rcases hu with ⟨k, hk, rfl⟩ | rfl
      · rcases hk with rfl | rfl | rfl <;> simp
      · simp
    · rcases hu with ⟨k, hk, rfl⟩ | rfl
      · rcases hk with rfl | rfl <;> simp
      · simp
    · simp [validRowBool] at hrow
    · simp [validRowBool] at hrow
    · rcases hu with ⟨k, hk, rfl⟩ | rfl
      · rcases hk with rfl | rfl | rfl <;> simp
      · simp
    · rcases hu with ⟨k, hk, rfl⟩
      rcases hk with rfl | rfl <;> simp
    · rcases hu with ⟨k, hk, rfl⟩
      rcases hk with rfl
      simp
  · simp only [GateSpec.slotQWords, List.mem_flatMap, List.mem_finRange, true_and] at hslot
    rcases hslot with ⟨i, hi⟩
    split_ifs at hi
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hi
      have hd : slotDist i ≤ 15 := by fin_cases i <;> simp [slotDist]
      rcases hi with ⟨t, ht, rfl⟩ | rfl <;> (simp; omega)
    · simp at hi

theorem GateSystem.deg_P₀_le_29 (sys : GateSystem A) (hval : sys.Valid) :
    ∀ u ∈ sys.P₀, u.length ≤ 29 := by
  intro u hu
  simp only [GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    List.mem_toFinset, List.mem_flatMap, List.mem_append] at hu
  rcases hu with (rfl | ⟨x, _, rfl⟩) | ⟨g, hg, hloc | hslot⟩
  · simp
  · simp
  · rcases mem_localPWords_iff.mp hloc with ⟨w, hw, rfl⟩
    rw [List.length_map]
    have hrow := hval.rows_valid g hg
    cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
      simp only [hb1, hb2, hb3, rowLocalP, rowPcExps, List.mem_append, List.mem_map,
        List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hw hrow
    · rcases hw with ⟨k, hk, rfl⟩; simp; omega
    · rcases hw with ⟨k, hk, rfl⟩
      rcases hk with hk5 | rfl | rfl | rfl | rfl | rfl <;> simp; omega
    · rcases hw with ⟨k, hk, rfl⟩ | htail
      · rcases hk with hk5 | hk10 | hk20
        · simp; omega
        · rcases hk10 with rfl | rfl | rfl | rfl | rfl; simp
        · rcases hk20 with rfl | rfl | rfl | rfl | rfl <;> simp
      · rcases htail with rfl | rfl | rfl | rfl | rfl <;> simp
    · simp [validRowBool] at hrow
    · simp [validRowBool] at hrow
    · rcases hw with ⟨k, hk, rfl⟩; simp; omega
    · rcases hw with ⟨k, hk, rfl⟩; simp; omega
    · rcases hw with ⟨k, hk, rfl⟩; simp; omega
  · rcases mem_slotPWords_iff.mp hslot with ⟨i, _, ⟨t, ht, rfl⟩ | rfl⟩
    · have hd : slotDist i ≤ 15 := by fin_cases i <;> simp [slotDist]
      simp; omega
    · have hd : slotDist i ≤ 15 := by fin_cases i <;> simp [slotDist]
      simp; omega

theorem GateSystem.deg_E_le_20 (sys : GateSystem A) (hval : sys.Valid) :
    ∀ u ∈ sys.E, u.length ≤ 20 := by
  intro u hu
  rw [sys.E_eq_localE hval, List.mem_toFinset, List.mem_flatMap] at hu
  rcases hu with ⟨g, _, hu⟩
  rcases mem_localEWords_iff.mp hu with ⟨w, hw, rfl⟩
  rw [List.length_map]
  cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
    simp only [hb1, hb2, hb3, rowLocalE, List.mem_cons, List.mem_nil_iff, or_false] at hw <;>
    rcases hw with rfl | rfl | rfl <;> simp

theorem GateSystem.deg_P_le_35 (sys : GateSystem A) (hval : sys.Valid) :
    ∀ u ∈ sys.P, u.length ≤ 35 := by
  intro u hu
  simp only [GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hu
  rcases hu with huP₀ | ⟨e, heE, huext⟩
  · exact (sys.deg_P₀_le_29 hval u huP₀).trans (by omega)
  · have he_len : e.length ≤ 20 := sys.deg_E_le_20 hval e heE
    simp only [GateSystem.extWordsFrom, List.mem_flatMap, List.mem_append] at huext
    rcases huext with ⟨g, hg, hc | hl⟩
    · split_ifs at hc with hguard
      · simp only [List.mem_map, List.mem_range] at hc
        rcases hc with ⟨k, hk, rfl⟩
        have hann : rowAnnH g.b₁ g.b₂ g.b₃ ≤ 15 := by
          cases g.b₁ <;> cases g.b₂ <;> cases g.b₃ <;> simp [rowAnnH]
        simp; omega
      · simp at hc
    · simp only [List.mem_finRange, true_and] at hl
      rcases hl with ⟨i, hi⟩
      split_ifs at hi
      · simp only [List.mem_map, List.mem_range] at hi
        rcases hi with ⟨t, ht, rfl⟩
        have hd : slotDist i ≤ 15 := by fin_cases i <;> simp [slotDist]
        simp; omega
      · simp at hi

theorem GateSystem.additiveSeries_length_le_61 {A : Type*} [Fintype A] [DecidableEq A]
    (sys : GateSystem A) (hval : sys.Valid) {w : List A}
    (hw : (additiveSeries sys.P sys.Q).coeff w ≠ 0) : w.length ≤ 61 :=
  additiveSeries_length_le sys.mem_P_nil sys.mem_Q_nil
    (sys.deg_P_le_35 hval) (sys.deg_Q_le_25 hval) hw

end SystemSets

end GateConstruction

/-! ## Section 3: Pure-Kernel Trie Verifier (`checkProfile`, `checkProfile_sound`) -/

section KernelTrieVerifier

/-- 0-terminated base-32 encoding of words over `ℕ`, injective on letters `< 31`. -/
def encodeWord (w : List ℕ) : ℕ :=
  w.foldr (fun a acc => acc * 32 + (a + 1)) 0

@[simp]
theorem encodeWord_nil : encodeWord [] = 0 := rfl

@[simp]
theorem encodeWord_cons (a : ℕ) (w : List ℕ) :
    encodeWord (a :: w) = encodeWord w * 32 + (a + 1) := rfl

theorem encodeWord_inj : ∀ {w₁ w₂ : List ℕ},
    (∀ a ∈ w₁, a < 31) → (∀ a ∈ w₂, a < 31) →
    encodeWord w₁ = encodeWord w₂ → w₁ = w₂
  | [], [], _, _, _ => rfl
  | [], b :: v, _, _, heq => by simp at heq
  | a :: u, [], _, _, heq => by simp at heq
  | a :: u, b :: v, h₁, h₂, heq => by
    have ha : a < 31 := h₁ a (by simp)
    have hb : b < 31 := h₂ b (by simp)
    simp only [encodeWord_cons] at heq
    have hab : a = b := by omega
    have huv : encodeWord u = encodeWord v := by omega
    subst hab
    congr 1
    exact encodeWord_inj (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) huv

/-- Sparse trie representing a finite set of words over `ℕ`. -/
inductive WordTrie : Type
  | node (mem : Bool) (children : List (ℕ × WordTrie)) : WordTrie

def WordTrie.empty : WordTrie := .node false []

def WordTrie.getChild (a : ℕ) : List (ℕ × WordTrie) → Option WordTrie
  | [] => none
  | (k, t) :: rest => if k == a then some t else WordTrie.getChild a rest

def WordTrie.insertChild (a : ℕ) (f : Option WordTrie → WordTrie) :
    List (ℕ × WordTrie) → List (ℕ × WordTrie)
  | [] => [(a, f none)]
  | (k, t) :: rest =>
    if k == a then (k, f (some t)) :: rest
    else (k, t) :: WordTrie.insertChild a f rest

def WordTrie.insert : WordTrie → List ℕ → WordTrie
  | .node _ ch, [] => .node true ch
  | .node m ch, a :: w =>
    .node m (WordTrie.insertChild a (fun opt => WordTrie.insert (opt.getD WordTrie.empty) w) ch)

def WordTrie.mem : WordTrie → List ℕ → Bool
  | .node m _, [] => m
  | .node _ ch, a :: w =>
    match WordTrie.getChild a ch with
    | some t => WordTrie.mem t w
    | none => false

def WordTrie.ofList (L : List (List ℕ)) : WordTrie :=
  L.foldl WordTrie.insert WordTrie.empty

def WordTrie.stepOpt (opt : Option WordTrie) (a : ℕ) : Option WordTrie :=
  opt.bind fun | .node _ ch => WordTrie.getChild a ch

def WordTrie.stepWord (opt : Option WordTrie) : List ℕ → Option WordTrie
  | [] => opt
  | a :: w => WordTrie.stepWord (WordTrie.stepOpt opt a) w

def WordTrie.optMem : Option WordTrie → Bool
  | some (.node m _) => m
  | none => false

private theorem WordTrie.mem_empty (w : List ℕ) : WordTrie.empty.mem w = false := by
  cases w <;> simp [WordTrie.empty, WordTrie.mem, WordTrie.getChild]

private theorem WordTrie.getChild_insertChild_eq (a : ℕ) (f : Option WordTrie → WordTrie) :
    ∀ ch : List (ℕ × WordTrie),
      WordTrie.getChild a (WordTrie.insertChild a f ch) = some (f (WordTrie.getChild a ch))
  | [] => by simp [WordTrie.insertChild, WordTrie.getChild]
  | (k, t) :: rest => by
    by_cases hka : k == a
    · have hka' : k = a := beq_iff_eq.mp hka
      subst k
      simp [WordTrie.insertChild, WordTrie.getChild]
    · simp [WordTrie.insertChild, WordTrie.getChild, hka, WordTrie.getChild_insertChild_eq a f rest]

private theorem WordTrie.getChild_insertChild_ne {a b : ℕ} (hab : b ≠ a)
    (f : Option WordTrie → WordTrie) :
    ∀ ch : List (ℕ × WordTrie),
      WordTrie.getChild a (WordTrie.insertChild b f ch) = WordTrie.getChild a ch
  | [] => by
    have hba : (b == a) = false := beq_false_of_ne hab
    simp [WordTrie.insertChild, WordTrie.getChild, hba]
  | (k, t) :: rest => by
    by_cases hkb : k == b
    · have hkb' : k = b := beq_iff_eq.mp hkb
      subst k
      have hba : (b == a) = false := beq_false_of_ne hab
      simp [WordTrie.insertChild, WordTrie.getChild, hba]
    · by_cases hka : k == a
      · have hka' : k = a := beq_iff_eq.mp hka
        subst k
        simp [WordTrie.insertChild, WordTrie.getChild, hkb]
      · simp [WordTrie.insertChild, WordTrie.getChild, hkb, hka,
          WordTrie.getChild_insertChild_ne hab f rest]

theorem WordTrie.mem_insert : ∀ (t : WordTrie) (u w : List ℕ),
    (t.insert u).mem w = (u == w || t.mem w)
  | .node m ch, [], [] => by simp [WordTrie.insert, WordTrie.mem]
  | .node m ch, [], b :: w => by simp [WordTrie.insert, WordTrie.mem]
  | .node m ch, a :: u, [] => by simp [WordTrie.insert, WordTrie.mem]
  | .node m ch, a :: u, b :: w => by
    simp only [WordTrie.insert, WordTrie.mem]
    by_cases hab : a = b
    · subst hab
      rw [WordTrie.getChild_insertChild_eq]
      cases hget : WordTrie.getChild a ch with
      | none =>
        simp only [Option.getD_none, WordTrie.mem_insert, WordTrie.mem_empty, Bool.or_false]
        simp
      | some t' =>
        simp only [Option.getD_some, WordTrie.mem_insert]
        simp
    · have hget := WordTrie.getChild_insertChild_ne (b := a) (a := b) hab
        (fun opt => WordTrie.insert (opt.getD WordTrie.empty) u) ch
      rw [hget]
      have hne : ((a :: u) == (b :: w)) = false := by
        simp [beq_iff_eq, hab]
      rw [hne, Bool.false_or]

theorem WordTrie.mem_ofList (L : List (List ℕ)) (w : List ℕ) :
    (WordTrie.ofList L).mem w = true ↔ w ∈ L := by
  suffices h : ∀ (t : WordTrie) (L : List (List ℕ)),
      (L.foldl WordTrie.insert t).mem w = true ↔ t.mem w = true ∨ w ∈ L by
    have h0 := h WordTrie.empty L
    simpa [WordTrie.ofList, WordTrie.mem_empty] using h0
  intro t L
  induction L generalizing t with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (t.insert u), WordTrie.mem_insert]
    simp only [Bool.or_eq_true, beq_iff_eq]
    rw [@eq_comm _ u w]
    tauto

private theorem WordTrie.stepWord_none : ∀ w : List ℕ, WordTrie.stepWord none w = none
  | [] => rfl
  | _ :: w => WordTrie.stepWord_none w

private theorem WordTrie.stepWord_append :
    ∀ (u v : List ℕ) (opt : Option WordTrie),
      WordTrie.stepWord opt (u ++ v) = WordTrie.stepWord (WordTrie.stepWord opt u) v
  | [], _, _ => rfl
  | a :: u, v, opt => WordTrie.stepWord_append u v (WordTrie.stepOpt opt a)

private theorem WordTrie.mem_eq_optMem_stepWord :
    ∀ (t : WordTrie) (w : List ℕ), t.mem w = WordTrie.optMem (WordTrie.stepWord (some t) w)
  | .node m ch, [] => rfl
  | .node m ch, a :: w => by
    simp only [WordTrie.mem, WordTrie.stepWord, WordTrie.stepOpt, Option.bind_some]
    cases hget : WordTrie.getChild a ch with
    | none =>
      rw [WordTrie.stepWord_none]
      rfl
    | some t' =>
      exact WordTrie.mem_eq_optMem_stepWord t' w

private theorem WordTrie.stepWord_some_snoc (t : WordTrie) (u : List ℕ) (a : ℕ) :
    WordTrie.stepWord (some t) (u ++ [a]) = WordTrie.stepOpt (WordTrie.stepWord (some t) u) a := by
  rw [WordTrie.stepWord_append]
  rfl

/-- Forward walk on `tP` producing `[w[:1] ∈ B, w[:2] ∈ B, ..., w[:L] ∈ B]`. -/
def bFlagsAux (prevInP : Bool) (optT : Option WordTrie) : List ℕ → List Bool
  | [] => []
  | a :: rest =>
    let nextOpt := WordTrie.stepOpt optT a
    let curInP := WordTrie.optMem nextOpt
    (!curInP && prevInP) :: bFlagsAux curInP nextOpt rest

def bFlags (tP : WordTrie) (w : List ℕ) : List Bool :=
  false :: bFlagsAux (WordTrie.optMem (some tP)) (some tP) w

private theorem bFlagsAux_length (prevInP : Bool) (optT : Option WordTrie) :
    ∀ w : List ℕ, (bFlagsAux prevInP optT w).length = w.length
  | [] => rfl
  | _ :: rest => by simp [bFlagsAux, bFlagsAux_length _ _ rest]

private theorem bFlagsAux_getElem (tP : WordTrie) :
    ∀ (w pref : List ℕ) (k : ℕ) (hk : k < w.length),
      (bFlagsAux (tP.mem pref) (WordTrie.stepWord (some tP) pref) w)[k]'(by
        rw [bFlagsAux_length]; exact hk) =
        (!tP.mem (pref ++ w.take (k + 1)) && tP.mem (pref ++ w.take k))
  | [], _, k, hk => by simp at hk
  | a :: rest, pref, 0, hk => by
    simp only [bFlagsAux, List.getElem_cons_zero, List.take_succ_cons, List.take_zero,
      List.append_nil]
    rw [WordTrie.mem_eq_optMem_stepWord tP (pref ++ [a]), WordTrie.stepWord_some_snoc]
  | a :: rest, pref, k + 1, hk => by
    simp only [bFlagsAux, List.getElem_cons_succ]
    have hcur : WordTrie.optMem (WordTrie.stepOpt (WordTrie.stepWord (some tP) pref) a) =
        tP.mem (pref ++ [a]) := by
      rw [← WordTrie.stepWord_some_snoc, ← WordTrie.mem_eq_optMem_stepWord]
    have hstep : WordTrie.stepOpt (WordTrie.stepWord (some tP) pref) a =
        WordTrie.stepWord (some tP) (pref ++ [a]) :=
      (WordTrie.stepWord_some_snoc tP pref a).symm
    have ih := bFlagsAux_getElem tP rest (pref ++ [a]) k (by simpa using hk)
    simp only [hcur]
    simp only [hstep]
    rw [ih]
    simp [List.take_succ_cons, List.append_assoc]

theorem bFlags_length (tP : WordTrie) (w : List ℕ) : (bFlags tP w).length = w.length + 1 := by
  simp [bFlags, bFlagsAux_length]

theorem bFlags_getElem (tP : WordTrie) (w : List ℕ) (i : ℕ) (hi : i ≤ w.length) :
    (bFlags tP w)[i]'(by rw [bFlags_length]; omega) =
      if i = 0 then false else (!tP.mem (w.take i) && tP.mem (w.take (i - 1))) := by
  cases i with
  | zero => simp [bFlags]
  | succ k =>
    simp only [bFlags, List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel]
    have hopt : WordTrie.optMem (some tP) = tP.mem [] := by
      rw [WordTrie.mem_eq_optMem_stepWord]; rfl
    have h0 : some tP = WordTrie.stepWord (some tP) [] := rfl
    have haux := bFlagsAux_getElem tP w [] k (by omega)
    rw [← hopt, ← h0] at haux
    exact haux

/-- Backward walk on reversed `Q`-trie producing `[w[0:] ∈ Q, w[1:] ∈ Q, ..., w[L:] ∈ Q]`. -/
def qFlagsRevAux (optT : Option WordTrie) (acc : List Bool) : List ℕ → List Bool
  | [] => acc
  | a :: rest =>
    let nextOpt := WordTrie.stepOpt optT a
    let curInQ := WordTrie.optMem nextOpt
    qFlagsRevAux nextOpt (curInQ :: acc) rest

def qFlags (tQrev : WordTrie) (w : List ℕ) : List Bool :=
  qFlagsRevAux (some tQrev) [WordTrie.optMem (some tQrev)] w.reverse

private theorem qFlagsRevAux_spec (tQrev : WordTrie) :
    ∀ (u pref : List ℕ) (acc : List Bool),
      acc.length = pref.length + 1 →
      (∀ j ≤ pref.length, acc[j]! = tQrev.mem (pref.take (pref.length - j))) →
      (qFlagsRevAux (WordTrie.stepWord (some tQrev) pref) acc u).length =
        pref.length + u.length + 1 ∧
      ∀ j ≤ pref.length + u.length,
        (qFlagsRevAux (WordTrie.stepWord (some tQrev) pref) acc u)[j]! =
          tQrev.mem ((pref ++ u).take (pref.length + u.length - j))
  | [], pref, acc, hlen, hacc => by
    refine ⟨by simpa [qFlagsRevAux] using hlen, fun j hj => by
      simpa [qFlagsRevAux] using hacc j (by simpa using hj)⟩
  | a :: rest, pref, acc, hlen, hacc => by
    simp only [qFlagsRevAux]
    have hcur : WordTrie.optMem (WordTrie.stepOpt (WordTrie.stepWord (some tQrev) pref) a) =
        tQrev.mem (pref ++ [a]) := by
      rw [← WordTrie.stepWord_some_snoc, ← WordTrie.mem_eq_optMem_stepWord]
    have hstep : WordTrie.stepOpt (WordTrie.stepWord (some tQrev) pref) a =
        WordTrie.stepWord (some tQrev) (pref ++ [a]) :=
      (WordTrie.stepWord_some_snoc tQrev pref a).symm
    rw [hcur, hstep]
    have hlen' : (tQrev.mem (pref ++ [a]) :: acc).length = (pref ++ [a]).length + 1 := by
      simp [hlen]
    have hacc' : ∀ j ≤ (pref ++ [a]).length,
        (tQrev.mem (pref ++ [a]) :: acc)[j]! =
          tQrev.mem ((pref ++ [a]).take ((pref ++ [a]).length - j)) := by
      intro j hj
      cases j with
      | zero =>
        simp [List.take_of_length_le]
      | succ j =>
        have hj' : j ≤ pref.length := by simp at hj; omega
        have hget : (tQrev.mem (pref ++ [a]) :: acc)[j + 1]! = acc[j]! := by
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
        rw [hget, hacc j hj']
        have hlen_sub : (pref ++ [a]).length - (j + 1) = pref.length - j := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [hlen_sub, List.take_append_of_le_length (Nat.sub_le _ _)]
    have ih := qFlagsRevAux_spec tQrev rest (pref ++ [a]) (tQrev.mem (pref ++ [a]) :: acc) hlen' hacc'
    refine ⟨by rw [ih.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      fun j hj => ?_⟩
    have h2 := ih.2 j (by
      simp only [List.length_append, List.length_cons, List.length_nil] at hj ⊢; omega)
    rw [h2, List.append_assoc, List.cons_append, List.nil_append]
    simp only [List.length_append, List.length_singleton]
    have hsub : pref.length + 1 + rest.length - j = pref.length + (a :: rest).length - j := by
      simp only [List.length_cons]; omega
    rw [hsub]

theorem qFlags_length (tQrev : WordTrie) (w : List ℕ) : (qFlags tQrev w).length = w.length + 1 := by
  have h := qFlagsRevAux_spec tQrev w.reverse [] [WordTrie.optMem (some tQrev)] (by simp) (by
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    rw [WordTrie.mem_eq_optMem_stepWord]
    rfl)
  simpa [qFlags, WordTrie.stepWord] using h.1

theorem qFlags_getElem (tQrev : WordTrie) (w : List ℕ) (i : ℕ) (hi : i ≤ w.length) :
    (qFlags tQrev w)[i]'(by rw [qFlags_length]; omega) = tQrev.mem (w.drop i).reverse := by
  have h := qFlagsRevAux_spec tQrev w.reverse [] [WordTrie.optMem (some tQrev)] (by simp) (by
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    rw [WordTrie.mem_eq_optMem_stepWord]
    rfl)
  have hi' : i ≤ ([] : List ℕ).length + w.reverse.length := by simp [hi]
  have hget := h.2 i hi'
  have hlen : (qFlags tQrev w).length = w.length + 1 := qFlags_length tQrev w
  have heq_get : (qFlags tQrev w)[i]'(by rw [hlen]; omega) = (qFlags tQrev w)[i]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega)]
    rfl
  rw [heq_get]
  change (qFlagsRevAux (WordTrie.stepWord (some tQrev) []) [WordTrie.optMem (some tQrev)] w.reverse)[i]! = _
  rw [hget]
  simp [List.reverse_drop]

/-- Count matching `(true, true)` pairs in two aligned boolean lists. -/
def countTruePairs : List Bool → List Bool → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: as, b :: bs, acc => countTruePairs as bs (if a && b then acc + 1 else acc)

/-- Compute `(B * Q)[w]` in `O(|w|)` time via forward `P`-trie and reverse `Q`-trie walks. -/
def countBQ (tP tQrev : WordTrie) (w : List ℕ) : ℕ :=
  countTruePairs (bFlags tP w) (qFlags tQrev w) 0

private theorem countTruePairs_eq_card :
    ∀ (l₁ l₂ : List Bool) (n acc : ℕ) (_h1 : l₁.length = n) (_h2 : l₂.length = n),
      countTruePairs l₁ l₂ acc =
        acc + (Finset.univ.filter fun i : Fin n =>
          l₁[i.val]'(by omega) = true ∧ l₂[i.val]'(by omega) = true).card
  | [], [], 0, acc, _, _ => by simp [countTruePairs]
  | [], _ :: _, 0, acc, _, h2 => by simp at h2
  | _ :: _, [], 0, acc, h1, _ => by simp at h1
  | [], _, n + 1, acc, h1, _ => by simp at h1
  | _, [], n + 1, acc, _, h2 => by simp at h2
  | a :: as, b :: bs, n + 1, acc, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    dsimp [countTruePairs]
    rw [countTruePairs_eq_card as bs n _ h1 h2]
    have hsplit : (Finset.univ.filter fun i : Fin (n + 1) =>
        (a :: as)[i.val]'(by omega) = true ∧
        (b :: bs)[i.val]'(by omega) = true).card =
        (if a && b then 1 else 0) +
        (Finset.univ.filter fun i : Fin n =>
          as[i.val]'(by omega) = true ∧ bs[i.val]'(by omega) = true).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      congr 1
      cases a <;> cases b <;> simp
    rw [hsplit]
    split_ifs <;> omega

theorem countBQ_eq_bqSeries {n : ℕ} {P Q : Finset (List (Fin n))}
    {P_words Q_words : List (List ℕ)}
    (hP_mem : ∀ u : List (Fin n), u.map Fin.val ∈ P_words ↔ u ∈ P)
    (hQ_mem : ∀ v : List (Fin n), v.map Fin.val ∈ Q_words ↔ v ∈ Q)
    (w : List (Fin n)) :
    (countBQ (WordTrie.ofList P_words) (WordTrie.ofList (Q_words.map List.reverse))
        (w.map Fin.val) : ℤ) =
      (bqSeries P Q).coeff w := by
  rw [bqSeries_coeff_eq_card]
  congr 1
  unfold countBQ
  have h1 : (bFlags (WordTrie.ofList P_words) (w.map Fin.val)).length = w.length + 1 := by
    rw [bFlags_length, List.length_map]
  have h2 : (qFlags (WordTrie.ofList (Q_words.map List.reverse)) (w.map Fin.val)).length =
      w.length + 1 := by
    rw [qFlags_length, List.length_map]
  rw [countTruePairs_eq_card _ _ (w.length + 1) 0 h1 h2, Nat.zero_add]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi_le : i.val ≤ (w.map Fin.val).length := by rw [List.length_map]; exact Nat.lt_succ_iff.mp i.isLt
  rw [bFlags_getElem _ _ i.val hi_le, qFlags_getElem _ _ i.val hi_le]
  rw [WordTrie.mem_ofList, List.mem_map]
  have hq_iff : (∃ a ∈ Q_words, a.reverse = ((w.map Fin.val).drop i.val).reverse) ↔ w.drop i ∈ Q := by
    rw [← List.map_drop]
    constructor
    · rintro ⟨a, ha, hrev⟩
      have ha_eq : a = (w.drop i).map Fin.val := List.reverse_injective hrev
      rw [ha_eq, hQ_mem] at ha
      exact ha
    · intro hmem
      refine ⟨(w.drop i).map Fin.val, (hQ_mem _).mpr hmem, rfl⟩
  rw [hq_iff]
  have hb_iff : (if i.val = 0 then false else
      !(WordTrie.ofList P_words).mem ((w.map Fin.val).take i.val) &&
       (WordTrie.ofList P_words).mem ((w.map Fin.val).take (i.val - 1))) = true ↔
      w.take i ∈ borderSet P := by
    rw [mem_borderSet]
    cases hi0 : i.val with
    | zero =>
      simp
    | succ k =>
      have hk_lt : k < w.length := by have := i.isLt; omega
      have hne : w.take (k + 1) ≠ [] := by
        intro hnil
        have hln := congrArg List.length hnil
        rw [List.length_take_of_le (by omega)] at hln
        simp only [List.length_nil] at hln
        omega
      have hdl : (w.take (k + 1)).dropLast = w.take k := by
        have ht : w.take (k + 1) = w.take k ++ [w[k]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]
          rfl
        rw [ht, List.dropLast_append_of_ne_nil (by simp)]
        simp
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, WordTrie.mem_ofList,
        ← List.map_take, hP_mem, hne, hdl, ne_eq, not_false_eq_true, true_and]
  rw [hb_iff]

/-- Sparse value trie mapping words over `ℕ` to `ℕ` counts. -/
inductive ValTrie : Type
  | node (val : ℕ) (children : List (ℕ × ValTrie)) : ValTrie

def ValTrie.empty : ValTrie := .node 0 []

def ValTrie.getChild (a : ℕ) : List (ℕ × ValTrie) → Option ValTrie
  | [] => none
  | (k, t) :: rest => if k == a then some t else ValTrie.getChild a rest

def ValTrie.insertChild (a : ℕ) (f : Option ValTrie → ValTrie) :
    List (ℕ × ValTrie) → List (ℕ × ValTrie)
  | [] => [(a, f none)]
  | (k, t) :: rest =>
    if k == a then (k, f (some t)) :: rest
    else (k, t) :: ValTrie.insertChild a f rest

def ValTrie.addWord : ValTrie → List ℕ → ℕ → ValTrie
  | .node v ch, [], d => .node (v + d) ch
  | .node v ch, a :: w, d =>
    .node v (ValTrie.insertChild a (fun opt => ValTrie.addWord (opt.getD ValTrie.empty) w d) ch)

def ValTrie.lookup : ValTrie → List ℕ → ℕ
  | .node v _, [] => v
  | .node _ ch, a :: w =>
    match ValTrie.getChild a ch with
    | some t => ValTrie.lookup t w
    | none => 0

private theorem ValTrie.lookup_empty (w : List ℕ) : ValTrie.empty.lookup w = 0 := by
  cases w <;> simp [ValTrie.empty, ValTrie.lookup, ValTrie.getChild]

private theorem ValTrie.getChild_insertChild_eq (a : ℕ) (f : Option ValTrie → ValTrie) :
    ∀ ch : List (ℕ × ValTrie),
      ValTrie.getChild a (ValTrie.insertChild a f ch) = some (f (ValTrie.getChild a ch))
  | [] => by simp [ValTrie.insertChild, ValTrie.getChild]
  | (k, t) :: rest => by
    by_cases hka : k == a
    · have hka' : k = a := beq_iff_eq.mp hka
      subst hka'
      simp [ValTrie.insertChild, ValTrie.getChild]
    · simp [ValTrie.insertChild, ValTrie.getChild, hka, ValTrie.getChild_insertChild_eq a f rest]

private theorem ValTrie.getChild_insertChild_ne {a b : ℕ} (hab : b ≠ a)
    (f : Option ValTrie → ValTrie) :
    ∀ ch : List (ℕ × ValTrie),
      ValTrie.getChild a (ValTrie.insertChild b f ch) = ValTrie.getChild a ch
  | [] => by
    have hba : (b == a) = false := beq_false_of_ne hab
    simp [ValTrie.insertChild, ValTrie.getChild, hba]
  | (k, t) :: rest => by
    by_cases hkb : k == b
    · have hkb' : k = b := beq_iff_eq.mp hkb
      have hka : (k == a) = false := beq_false_of_ne (hkb' ▸ hab)
      simp [ValTrie.insertChild, ValTrie.getChild, hkb, hka]
    · by_cases hka : k == a
      · have hka' : k = a := beq_iff_eq.mp hka
        subst hka'
        simp [ValTrie.insertChild, ValTrie.getChild, hkb]
      · simp [ValTrie.insertChild, ValTrie.getChild, hkb, hka,
          ValTrie.getChild_insertChild_ne hab f rest]

theorem ValTrie.lookup_addWord : ∀ (t : ValTrie) (u w : List ℕ) (d : ℕ),
    (t.addWord u d).lookup w = t.lookup w + if u = w then d else 0
  | .node v ch, [], [], d => by simp [ValTrie.addWord, ValTrie.lookup]
  | .node v ch, [], b :: w, d => by simp [ValTrie.addWord, ValTrie.lookup]
  | .node v ch, a :: u, [], d => by simp [ValTrie.addWord, ValTrie.lookup]
  | .node v ch, a :: u, b :: w, d => by
    simp only [ValTrie.addWord, ValTrie.lookup]
    by_cases hab : a = b
    · subst hab
      rw [ValTrie.getChild_insertChild_eq]
      cases hget : ValTrie.getChild a ch with
      | none =>
        simp [Option.getD_none, ValTrie.lookup_addWord, ValTrie.lookup_empty]
      | some t' =>
        simp [Option.getD_some, ValTrie.lookup_addWord]
    · rw [ValTrie.getChild_insertChild_ne hab]
      simp [hab]

/-- Build the `ValTrie` recording `N[w] = [w ∈ Q \ {[]}] + (P⁻ * Q)[w]`. -/
def buildNegTrie (Pminus_words Q_words : List (List ℕ)) : ValTrie :=
  let t₁ := Q_words.foldl (fun t q => if q.isEmpty then t else t.addWord q 1) ValTrie.empty
  Pminus_words.foldl (fun t u => Q_words.foldl (fun t' q => t'.addWord (u ++ q) 1) t) t₁

private theorem lookup_foldl_Q (Q_words : List (List ℕ)) (w : List ℕ) :
    ∀ t₀ : ValTrie,
      (Q_words.foldl (fun t q => if q.isEmpty then t else t.addWord q 1) t₀).lookup w =
        t₀.lookup w + (Q_words.map fun q => if !q.isEmpty ∧ q = w then 1 else 0).sum := by
  induction Q_words with
  | nil => intro t₀; simp
  | cons q rest ih =>
    intro t₀
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    cases hq : q.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and,
        ValTrie.lookup_addWord]
      omega
    · simp

private theorem lookup_foldl_add_row (u : List ℕ) (Q_words : List (List ℕ)) (w : List ℕ) :
    ∀ t₀ : ValTrie,
      (Q_words.foldl (fun t' q => t'.addWord (u ++ q) 1) t₀).lookup w =
        t₀.lookup w + (Q_words.map fun q => if u ++ q = w then 1 else 0).sum := by
  induction Q_words with
  | nil => intro t₀; simp
  | cons q rest ih =>
    intro t₀
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, ValTrie.lookup_addWord]
    omega

private theorem lookup_foldl_PQ (Pminus_words Q_words : List (List ℕ)) (w : List ℕ) :
    ∀ t₀ : ValTrie,
      (Pminus_words.foldl (fun t u => Q_words.foldl (fun t' q => t'.addWord (u ++ q) 1) t) t₀).lookup w =
        t₀.lookup w + (Pminus_words.map fun u =>
          (Q_words.map fun q => if u ++ q = w then 1 else 0).sum).sum := by
  induction Pminus_words with
  | nil => intro t₀; simp
  | cons u rest ih =>
    intro t₀
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, lookup_foldl_add_row]
    omega

theorem buildNegTrie_lookup_eq_negSeries {n : ℕ} {P Q : Finset (List (Fin n))}
    (hQ0 : [] ∈ Q)
    {Pminus_words Q_words : List (List ℕ)}
    (hPm_nd : Pminus_words.Nodup) (hQ_nd : Q_words.Nodup)
    (hPm_mem : ∀ u : List (Fin n), u.map Fin.val ∈ Pminus_words ↔ u ∈ reentrySet P)
    (hQ_mem : ∀ v : List (Fin n), v.map Fin.val ∈ Q_words ↔ v ∈ Q)
    (_hPm_sub : ∀ u ∈ Pminus_words, ∃ u' : List (Fin n), u'.map Fin.val = u)
    (hQ_sub : ∀ v ∈ Q_words, ∃ v' : List (Fin n), v'.map Fin.val = v)
    (w : List (Fin n)) :
    ((buildNegTrie Pminus_words Q_words).lookup (w.map Fin.val) : ℤ) =
      (negSeries P Q).coeff w := by
  unfold buildNegTrie
  rw [lookup_foldl_PQ, lookup_foldl_Q, ValTrie.lookup_empty, Nat.zero_add,
    negSeries_coeff_eq hQ0, Nat.cast_add]
  congr 1
  · have hsum_q : (Q_words.map fun q =>
        if !q.isEmpty ∧ q = w.map Fin.val then (1 : ℕ) else 0).sum =
        if w ∈ Q ∧ w ≠ [] then 1 else 0 := by
      by_cases hw : w = []
      · subst hw
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte,
          List.sum_eq_zero_iff, List.mem_map]
        rintro x ⟨q, _, rfl⟩
        split_ifs with h
        · simp [h.2] at h
        · rfl
      · have hmap_ne : (w.map Fin.val).isEmpty = false := by
          cases w with
          | nil => contradiction
          | cons _ _ => rfl
        by_cases hwQ : w ∈ Q
        · have hcond : w ∈ Q ∧ w ≠ [] := ⟨hwQ, hw⟩
          rw [ite_eq_left hcond]
          have hmem_Q : w.map Fin.val ∈ Q_words := (hQ_mem w).mpr hwQ
          have heq_sum : (Q_words.map fun q =>
              if !q.isEmpty ∧ q = w.map Fin.val then (1 : ℕ) else 0).sum =
              ∑ q ∈ Q_words.toFinset, if !q.isEmpty ∧ q = w.map Fin.val then 1 else 0 := by
            rw [← List.sum_toFinset _ hQ_nd]
          rw [heq_sum, Finset.sum_eq_single (w.map Fin.val)]
          · simp [hmap_ne]
          · intro q _ hqne
            simp [hqne]
          · intro hnot
            exact absurd (List.mem_toFinset.mpr hmem_Q) hnot
        · have hcond : ¬ (w ∈ Q ∧ w ≠ []) := fun h => hwQ h.1
          rw [ite_eq_right hcond]
          rw [List.sum_eq_zero_iff]
          intro x hx
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          split_ifs with hc
          · exfalso
            rcases hQ_sub q hq with ⟨v, rfl⟩
            have hv_eq : v = w := List.map_injective_iff.mpr Fin.val_injective hc.2
            subst hv_eq
            exact hwQ ((hQ_mem v).mp hq)
          · rfl
    rw [hsum_q]
    split_ifs <;> rfl
  · have hsum_pq :
        (Pminus_words.map fun u => (Q_words.map fun q =>
          if u ++ q = w.map Fin.val then (1 : ℕ) else 0).sum).sum =
        (Finset.univ.filter fun i : Fin (w.length + 1) =>
          w.take i ∈ reentrySet P ∧ w.drop i ∈ Q).card := by
      have heq1 : (Pminus_words.map fun u => (Q_words.map fun q =>
          if u ++ q = w.map Fin.val then (1 : ℕ) else 0).sum).sum =
          ∑ u ∈ Pminus_words.toFinset, ∑ q ∈ Q_words.toFinset,
            if u ++ q = w.map Fin.val then 1 else 0 := by
        rw [← List.sum_toFinset _ hPm_nd]
        congr 1
        ext u
        rw [← List.sum_toFinset _ hQ_nd]
      rw [heq1, ← Finset.sum_product']
      rw [← Finset.sum_filter (p := fun p : List ℕ × List ℕ => p.1 ++ p.2 = w.map Fin.val)
        (f := fun _ => (1 : ℕ))]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_bij
        (fun p hp =>
          have hmem := (Finset.mem_filter.mp hp).2
          have hlen : p.1.length ≤ w.length := by
            have := congrArg List.length hmem
            simp only [List.length_append, List.length_map] at this
            omega
          ⟨p.1.length, Nat.lt_succ_of_le hlen⟩)
        ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_univ,
          true_and] at hp ⊢
        rcases hp with ⟨⟨hp1, hp2⟩, happ⟩
        have hlen : p.1.length ≤ w.length := by
          have := congrArg List.length happ
          simp only [List.length_append, List.length_map] at this
          omega
        have hp1_eq : (w.take p.1.length).map Fin.val = p.1 := by
          rw [List.map_take, ← happ, List.take_left]
        have hp2_eq : (w.drop p.1.length).map Fin.val = p.2 := by
          rw [List.map_drop, ← happ, List.drop_left]
        exact ⟨(hPm_mem (w.take p.1.length)).mp (by rw [hp1_eq]; exact hp1),
          (hQ_mem (w.drop p.1.length)).mp (by rw [hp2_eq]; exact hp2)⟩
      · intro p₁ hp₁ p₂ hp₂ hlen_eq
        simp only [Finset.mem_filter] at hp₁ hp₂
        have hlen : p₁.1.length = p₂.1.length := congrArg Fin.val hlen_eq
        have h1 : p₁.1 = (w.map Fin.val).take p₁.1.length := by
          rw [← hp₁.2, List.take_left]
        have h2 : p₂.1 = (w.map Fin.val).take p₂.1.length := by
          rw [← hp₂.2, List.take_left]
        have hp1_eq : p₁.1 = p₂.1 := by rw [h1, hlen, ← h2]
        have hq1_eq : p₁.2 = p₂.2 := by
          have := hp₁.2.trans hp₂.2.symm
          rw [hp1_eq] at this
          exact List.append_cancel_left this
        exact Prod.ext hp1_eq hq1_eq
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨((w.take i).map Fin.val, (w.drop i).map Fin.val), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
          exact ⟨⟨(hPm_mem _).mpr hi.1, (hQ_mem _).mpr hi.2⟩, by
            rw [← List.map_append, List.take_append_drop]⟩
        · ext
          simp [Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)]
    exact congrArg Nat.cast hsum_pq

/-! ### Fast `Nat`-code merge-sort and deduplication -/

def mergeDedupPairsAux
    (xs : List (ℕ × List ℕ))
    (ih : List (ℕ × List ℕ) → List (ℕ × List ℕ))
    (p₁ : ℕ × List ℕ) :
    List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [] => p₁ :: xs
  | p₂ :: ys' =>
    if p₁.1 == p₂.1 then p₁ :: ih ys'
    else if p₁.1 < p₂.1 then p₁ :: ih (p₂ :: ys')
    else p₂ :: mergeDedupPairsAux xs ih p₁ ys'

def mergeDedupPairs :
    List (ℕ × List ℕ) → List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [], ys => ys
  | p₁ :: xs, ys => mergeDedupPairsAux xs (mergeDedupPairs xs) p₁ ys

def mergeDedupLayer : List (List (ℕ × List ℕ)) → List (List (ℕ × List ℕ))
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergeDedupPairs xs ys :: mergeDedupLayer rest

private theorem mergeDedupLayer_length_lt (a b : List (ℕ × List ℕ))
    (rest : List (List (ℕ × List ℕ))) :
    (mergeDedupLayer (a :: b :: rest)).length < (a :: b :: rest).length := by
  match rest with
  | [] => simp [mergeDedupLayer]
  | [_] => simp [mergeDedupLayer]
  | c :: d :: rest' =>
    have ih := mergeDedupLayer_length_lt c d rest'
    simp only [mergeDedupLayer, List.length_cons] at ih ⊢
    omega

def mergeDedupAllFuel : ℕ → List (List (ℕ × List ℕ)) → List (ℕ × List ℕ)
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => xss.flatten
  | fuel + 1, a :: b :: rest => mergeDedupAllFuel fuel (mergeDedupLayer (a :: b :: rest))

def mergeDedupAll (xss : List (List (ℕ × List ℕ))) : List (ℕ × List ℕ) :=
  mergeDedupAllFuel xss.length xss

/-- Sort and deduplicate a list of `ℕ`-words using `encodeWord` as the `Nat` key. -/
def sortDedupByCode (L : List (List ℕ)) : List (List ℕ) :=
  (mergeDedupAll (L.map fun w => [(encodeWord w, w)])).map Prod.snd

/-- Check that `L` has strictly increasing `encodeWord` codes. -/
def isStrictlySortedByCode : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | w₁ :: w₂ :: rest => (encodeWord w₁ < encodeWord w₂) && isStrictlySortedByCode (w₂ :: rest)

private theorem nodup_of_isStrictlySortedByCode :
    ∀ L : List (List ℕ), isStrictlySortedByCode L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | w₁ :: w₂ :: rest, h => by
    simp only [isStrictlySortedByCode, Bool.and_eq_true, decide_eq_true_eq] at h
    have hnd := nodup_of_isStrictlySortedByCode (w₂ :: rest) h.2
    have hchain : ∀ (x : List ℕ) (xs : List (List ℕ)),
        isStrictlySortedByCode (x :: xs) = true → ∀ y ∈ xs, encodeWord x < encodeWord y := by
      intro x xs
      induction xs generalizing x with
      | nil => intro _ y hy; simp at hy
      | cons z zs ih =>
        intro hs y hy
        simp only [isStrictlySortedByCode, Bool.and_eq_true, decide_eq_true_eq] at hs
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyz
        · exact hs.1
        · exact lt_trans hs.1 (ih z hs.2 y hyz)
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, hnd⟩
    have hlt : encodeWord w₁ < encodeWord w₁ := by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact h.1
      · exact lt_trans h.1 (hchain w₂ rest h.2 w₁ hrest)
    omega

private theorem mem_mergeDedupPairsAux_sub
    (xs : List (ℕ × List ℕ))
    (ih : List (ℕ × List ℕ) → List (ℕ × List ℕ))
    (hih : ∀ ys p, p ∈ ih ys → p ∈ xs ∨ p ∈ ys)
    (p₁ : ℕ × List ℕ) :
    ∀ ys p, p ∈ mergeDedupPairsAux xs ih p₁ ys → p = p₁ ∨ p ∈ xs ∨ p ∈ ys
  | [], p, hp => by
    simp only [mergeDedupPairsAux, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hp)
  | p₂ :: ys', p, hp => by
    dsimp [mergeDedupPairsAux] at hp
    split_ifs at hp with h1 h2
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inl rfl
      · rcases hih ys' p hp with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h))
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inl rfl
      · rcases hih (p₂ :: ys') p hp with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inr (Or.inr List.mem_cons_self)
      · rcases mem_mergeDedupPairsAux_sub xs ih hih p₁ ys' p hp with rfl | hxs | hys
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hxs)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hys))

private theorem mem_mergeDedupPairs_sub :
    ∀ xs ys p, p ∈ mergeDedupPairs xs ys → p ∈ xs ∨ p ∈ ys
  | [], ys, p, hp => Or.inr hp
  | p₁ :: xs, ys, p, hp => by
    have h := mem_mergeDedupPairsAux_sub xs (mergeDedupPairs xs)
      (fun ys' p' hp' => mem_mergeDedupPairs_sub xs ys' p' hp') p₁ ys p hp
    rcases h with rfl | hxs | hys
    · exact Or.inl List.mem_cons_self
    · exact Or.inl (List.mem_cons_of_mem _ hxs)
    · exact Or.inr hys

private theorem mem_mergeDedupLayer_sub :
    ∀ xss xs p, xs ∈ mergeDedupLayer xss → p ∈ xs → ∃ ys ∈ xss, p ∈ ys
  | [], _, _, h, _ => by simp [mergeDedupLayer] at h
  | [a], xs, p, h, hp => by
    simp only [mergeDedupLayer, List.mem_singleton] at h
    subst h
    exact ⟨xs, by simp, hp⟩
  | a :: b :: rest, xs, p, h, hp => by
    simp only [mergeDedupLayer, List.mem_cons] at h
    rcases h with rfl | hrest
    · rcases mem_mergeDedupPairs_sub a b p hp with ha | hb
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩
    · rcases mem_mergeDedupLayer_sub rest xs p hrest hp with ⟨ys, hys, hpy⟩
      exact ⟨ys, by simp [hys], hpy⟩

private theorem mem_mergeDedupAllFuel_sub :
    ∀ fuel xss p, xss.length ≤ fuel → p ∈ mergeDedupAllFuel fuel xss → ∃ xs ∈ xss, p ∈ xs
  | _, [], p, _, hp => by simp [mergeDedupAllFuel] at hp
  | _, [a], p, _, hp => by
    simp only [mergeDedupAllFuel] at hp
    exact ⟨a, by simp, hp⟩
  | 0, a :: b :: rest, p, hle, _ => by simp at hle
  | fuel + 1, a :: b :: rest, p, hle, hp => by
    have hlt := mergeDedupLayer_length_lt a b rest
    have hle' : (mergeDedupLayer (a :: b :: rest)).length ≤ fuel := by
      simp only [List.length_cons] at hlt hle
      omega
    dsimp [mergeDedupAllFuel] at hp
    rcases mem_mergeDedupAllFuel_sub fuel (mergeDedupLayer (a :: b :: rest)) p hle' hp with
      ⟨xs, hxs, hpx⟩
    exact mem_mergeDedupLayer_sub (a :: b :: rest) xs p hxs hpx

private theorem mem_mergeDedupPairsAux_code
    (xs : List (ℕ × List ℕ))
    (ih : List (ℕ × List ℕ) → List (ℕ × List ℕ))
    (hih : ∀ ys p, (p ∈ xs ∨ p ∈ ys) → ∃ q ∈ ih ys, q.1 = p.1)
    (p₁ : ℕ × List ℕ) :
    ∀ ys p, (p = p₁ ∨ p ∈ xs ∨ p ∈ ys) → ∃ q ∈ mergeDedupPairsAux xs ih p₁ ys, q.1 = p.1
  | [], p, hp => by
    simp only [mergeDedupPairsAux, List.mem_cons]
    rcases hp with hpeq | hxs | hys
    · subst p; exact ⟨p₁, Or.inl rfl, rfl⟩
    · exact ⟨p, Or.inr hxs, rfl⟩
    · simp at hys
  | p₂ :: ys', p, hp => by
    dsimp [mergeDedupPairsAux]
    split_ifs with h1 h2
    · have h1' : p₁.1 = p₂.1 := beq_iff_eq.mp h1
      simp only [List.mem_cons]
      rcases hp with hpeq | hxs | hys
      · subst p; exact ⟨p₁, Or.inl rfl, rfl⟩
      · obtain ⟨q, hq, hq1⟩ := hih ys' p (Or.inl hxs)
        exact ⟨q, Or.inr hq, hq1⟩
      · simp only [List.mem_cons] at hys
        rcases hys with hpeq | hys'
        · subst p; exact ⟨p₁, Or.inl rfl, h1'⟩
        · obtain ⟨q, hq, hq1⟩ := hih ys' p (Or.inr hys')
          exact ⟨q, Or.inr hq, hq1⟩
    · simp only [List.mem_cons]
      rcases hp with hpeq | hxs | hys
      · subst p; exact ⟨p₁, Or.inl rfl, rfl⟩
      · obtain ⟨q, hq, hq1⟩ := hih (p₂ :: ys') p (Or.inl hxs)
        exact ⟨q, Or.inr hq, hq1⟩
      · obtain ⟨q, hq, hq1⟩ := hih (p₂ :: ys') p (Or.inr hys)
        exact ⟨q, Or.inr hq, hq1⟩
    · simp only [List.mem_cons]
      rcases hp with hpeq | hxs | hys
      · subst p
        obtain ⟨q, hq, hq1⟩ := mem_mergeDedupPairsAux_code xs ih hih p₁ ys' p₁ (Or.inl rfl)
        exact ⟨q, Or.inr hq, hq1⟩
      · obtain ⟨q, hq, hq1⟩ := mem_mergeDedupPairsAux_code xs ih hih p₁ ys' p (Or.inr (Or.inl hxs))
        exact ⟨q, Or.inr hq, hq1⟩
      · simp only [List.mem_cons] at hys
        rcases hys with hpeq | hys'
        · subst p; exact ⟨p₂, Or.inl rfl, rfl⟩
        · obtain ⟨q, hq, hq1⟩ := mem_mergeDedupPairsAux_code xs ih hih p₁ ys' p (Or.inr (Or.inr hys'))
          exact ⟨q, Or.inr hq, hq1⟩

private theorem mem_mergeDedupPairs_code :
    ∀ xs ys p, (p ∈ xs ∨ p ∈ ys) → ∃ q ∈ mergeDedupPairs xs ys, q.1 = p.1
  | [], ys, p, hp => by
    rcases hp with hx | hy
    · simp at hx
    · exact ⟨p, hy, rfl⟩
  | p₁ :: xs, ys, p, hp => by
    dsimp [mergeDedupPairs]
    refine mem_mergeDedupPairsAux_code xs (mergeDedupPairs xs)
      (fun ys' p' hp' => mem_mergeDedupPairs_code xs ys' p' hp') p₁ ys p ?_
    rcases hp with hx | hy
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxs)
    · exact Or.inr (Or.inr hy)

private theorem mem_mergeDedupLayer_code :
    ∀ xss xs p, xs ∈ xss → p ∈ xs → ∃ ys ∈ mergeDedupLayer xss, ∃ q ∈ ys, q.1 = p.1
  | [], _, _, h, _ => by simp at h
  | [a], xs, p, h, hp => by
    simp only [List.mem_singleton] at h
    subst h
    exact ⟨xs, by simp [mergeDedupLayer], p, hp, rfl⟩
  | a :: b :: rest, xs, p, h, hp => by
    simp only [List.mem_cons] at h
    simp only [mergeDedupLayer, List.mem_cons]
    rcases h with ha | hb | hrest
    · subst ha
      obtain ⟨q, hq, hq1⟩ := mem_mergeDedupPairs_code xs b p (Or.inl hp)
      exact ⟨mergeDedupPairs xs b, Or.inl rfl, q, hq, hq1⟩
    · subst hb
      obtain ⟨q, hq, hq1⟩ := mem_mergeDedupPairs_code a xs p (Or.inr hp)
      exact ⟨mergeDedupPairs a xs, Or.inl rfl, q, hq, hq1⟩
    · obtain ⟨ys, hys, q, hq, hq1⟩ := mem_mergeDedupLayer_code rest xs p hrest hp
      exact ⟨ys, Or.inr hys, q, hq, hq1⟩

private theorem mem_mergeDedupAllFuel_code :
    ∀ fuel xss xs p, xss.length ≤ fuel → xs ∈ xss → p ∈ xs →
      ∃ q ∈ mergeDedupAllFuel fuel xss, q.1 = p.1
  | _, [], _, _, _, h, _ => by simp at h
  | _, [a], xs, p, _, h, hp => by
    simp only [List.mem_singleton] at h
    subst h
    exact ⟨p, by simpa [mergeDedupAllFuel], rfl⟩
  | 0, a :: b :: rest, _, _, hle, _, _ => by simp at hle
  | fuel + 1, a :: b :: rest, xs, p, hle, hxs, hp => by
    have hlt := mergeDedupLayer_length_lt a b rest
    have hle' : (mergeDedupLayer (a :: b :: rest)).length ≤ fuel := by
      simp only [List.length_cons] at hlt hle
      omega
    dsimp [mergeDedupAllFuel]
    obtain ⟨ys, hys, q, hq, hq1⟩ := mem_mergeDedupLayer_code (a :: b :: rest) xs p hxs hp
    obtain ⟨r, hr, hr1⟩ := mem_mergeDedupAllFuel_code fuel (mergeDedupLayer (a :: b :: rest)) ys q hle' hys hq
    exact ⟨r, hr, hr1.trans hq1⟩

theorem mem_sortDedupByCode_iff (L : List (List ℕ))
    (hL : ∀ w ∈ L, ∀ a ∈ w, a < 31) (w : List ℕ) :
    w ∈ sortDedupByCode L ↔ w ∈ L := by
  unfold sortDedupByCode mergeDedupAll
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨xs, hxs, hpx⟩ :=
      mem_mergeDedupAllFuel_sub (L.map fun w => [(encodeWord w, w)]).length
        (L.map fun w => [(encodeWord w, w)]) p le_rfl hp
    rcases List.mem_map.mp hxs with ⟨u, hu, rfl⟩
    simp only [List.mem_singleton] at hpx
    subst hpx
    exact hu
  · intro hw
    have hxs : [(encodeWord w, w)] ∈ L.map fun u => [(encodeWord u, u)] :=
      List.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨q, hq, hq1⟩ :=
      mem_mergeDedupAllFuel_code (L.map fun u => [(encodeWord u, u)]).length
        (L.map fun u => [(encodeWord u, u)]) [(encodeWord w, w)] (encodeWord w, w)
        le_rfl hxs (by simp)
    obtain ⟨xs, hxs_q, hqx⟩ :=
      mem_mergeDedupAllFuel_sub (L.map fun u => [(encodeWord u, u)]).length
        (L.map fun u => [(encodeWord u, u)]) q le_rfl hq
    rcases List.mem_map.mp hxs_q with ⟨u, hu, rfl⟩
    simp only [List.mem_singleton] at hqx
    subst hqx
    have hu_eq : u = w := encodeWord_inj (hL u hu) (hL w hw) hq1
    subst hu_eq
    exact ⟨(encodeWord u, u), hq, rfl⟩

/-! ### `ProfileSpec`, `ProfileSpec.toGateSystem`, `checkProfile`, `checkProfile_sound` -/

/-- Specification of one gate in a local equality profile. -/
structure GateProfile where
  b₁ : Bool
  b₂ : Bool
  b₃ : Bool
  v₁ : ℕ
  v₂ : ℕ
  v₃ : ℕ
  deriving DecidableEq, Repr

/-- Local equality profile over `0`, `1`, or `2` gates. -/
structure ProfileSpec where
  gates : List GateProfile
  deriving DecidableEq, Repr

def GateProfile.pVars (g : GateProfile) : List ℕ :=
  (if g.b₁ then [g.v₁] else []) ++
  (if g.b₂ then [g.v₂] else []) ++
  (if g.b₃ then [g.v₃] else [])

def GateProfile.qVars (g : GateProfile) : List ℕ :=
  (if !g.b₁ then [g.v₁] else []) ++
  (if !g.b₂ then [g.v₂] else []) ++
  (if !g.b₃ then [g.v₃] else [])

def ProfileSpec.pClassCount (prof : ProfileSpec) : ℕ :=
  (prof.gates.flatMap GateProfile.pVars).foldl (fun acc v => max acc (v + 1)) 0

def ProfileSpec.qClassCount (prof : ProfileSpec) : ℕ :=
  (prof.gates.flatMap GateProfile.qVars).foldl (fun acc v => max acc (v + 1)) 0

def ProfileSpec.alphabetSize (prof : ProfileSpec) : ℕ :=
  2 + prof.pClassCount + prof.qClassCount + 9 * prof.gates.length

theorem ProfileSpec.alphabetSize_pos (prof : ProfileSpec) : 0 < prof.alphabetSize := by
  simp [ProfileSpec.alphabetSize]

private theorem foldl_max_succ_ge :
    ∀ (L : List ℕ) (x : ℕ), x ≤ L.foldl (fun acc v => max acc (v + 1)) x
  | [], _ => le_rfl
  | a :: rest, x => by
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (foldl_max_succ_ge rest (max x (a + 1)))

private theorem foldl_max_succ_lt :
    ∀ (L : List ℕ) (init v : ℕ), v ∈ L →
      v < L.foldl (fun acc x => max acc (x + 1)) init
  | [], _, _, h => by simp at h
  | a :: rest, init, v, h => by
    simp only [List.foldl_cons, List.mem_cons] at h ⊢
    rcases h with rfl | hrest
    · exact lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_trans (le_max_right _ _) (foldl_max_succ_ge rest (max init (v + 1))))
    · exact foldl_max_succ_lt rest _ v hrest

def listEnumFrom {α : Type*} (idx : ℕ) : List α → List (ℕ × α)
  | [] => []
  | a :: rest => (idx, a) :: listEnumFrom (idx + 1) rest

private theorem listEnumFrom_spec {α : Type*} :
    ∀ (L : List α) (idx j : ℕ) (g : α),
      (j, g) ∈ listEnumFrom idx L ↔ ∃ k < L.length, j = idx + k ∧ L[k]? = some g
  | [], idx, j, g => by simp [listEnumFrom]
  | a :: rest, idx, j, g => by
    simp only [listEnumFrom, List.mem_cons, Prod.mk.injEq, List.length_cons]
    constructor
    · rintro (⟨rfl, rfl⟩ | hrest)
      · exact ⟨0, Nat.zero_lt_succ _, rfl, rfl⟩
      · rcases (listEnumFrom_spec rest (idx + 1) j g).mp hrest with ⟨k, hk, rfl, hget⟩
        exact ⟨k + 1, by omega, by omega, hget⟩
    · rintro ⟨k, hk, rfl, hget⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        exact Or.inl ⟨rfl, hget.symm⟩
      | succ k =>
        right
        refine (listEnumFrom_spec rest (idx + 1) (idx + (k + 1)) g).mpr ⟨k, by omega, by omega, ?_⟩
        simpa using hget

private theorem listEnumFrom_pairwise {α : Type*} :
    ∀ (L : List α) (idx : ℕ),
      (listEnumFrom idx L).Pairwise fun p₁ p₂ => p₁.1 ≠ p₂.1
  | [], _ => List.Pairwise.nil
  | a :: rest, idx => by
    rw [listEnumFrom, List.pairwise_cons]
    refine ⟨fun p hp => ?_, listEnumFrom_pairwise rest (idx + 1)⟩
    rcases (listEnumFrom_spec rest (idx + 1) p.1 p.2).mp hp with ⟨k, _, hk, _⟩
    omega

def ProfileSpec.toFin (prof : ProfileSpec) (k : ℕ) : Fin prof.alphabetSize :=
  if hk : k < prof.alphabetSize then ⟨k, hk⟩ else ⟨0, prof.alphabetSize_pos⟩

private theorem ProfileSpec.toFin_val (prof : ProfileSpec) {k : ℕ} (hk : k < prof.alphabetSize) :
    (prof.toFin k).val = k := by
  simp [ProfileSpec.toFin, hk]

def ProfileSpec.gateSpecNat (prof : ProfileSpec) (j : ℕ) (g : GateProfile) : GateSpec ℕ where
  b₁ := g.b₁
  b₂ := g.b₂
  b₃ := g.b₃
  x₁ := if g.b₁ then 2 + g.v₁ else 2 + prof.pClassCount + g.v₁
  x₂ := if g.b₂ then 2 + g.v₂ else 2 + prof.pClassCount + g.v₂
  x₃ := if g.b₃ then 2 + g.v₃ else 2 + prof.pClassCount + g.v₃
  letter l := 2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat

def ProfileSpec.toGateSystemNat (prof : ProfileSpec) : GateSystem ℕ where
  p := 0
  q := 1
  V₁ := (0 :: (List.range prof.pClassCount).map (2 + ·)).toFinset
  V₀ := (1 :: (List.range prof.qClassCount).map (2 + prof.pClassCount + ·)).toFinset
  gates := (listEnumFrom 0 prof.gates).map fun p => prof.gateSpecNat p.1 p.2

def ProfileSpec.gateSpecFin (prof : ProfileSpec) (j : ℕ) (g : GateProfile) :
    GateSpec (Fin prof.alphabetSize) where
  b₁ := g.b₁
  b₂ := g.b₂
  b₃ := g.b₃
  x₁ := prof.toFin (if g.b₁ then 2 + g.v₁ else 2 + prof.pClassCount + g.v₁)
  x₂ := prof.toFin (if g.b₂ then 2 + g.v₂ else 2 + prof.pClassCount + g.v₂)
  x₃ := prof.toFin (if g.b₃ then 2 + g.v₃ else 2 + prof.pClassCount + g.v₃)
  letter l := prof.toFin (2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat)

def ProfileSpec.toGateSystem (prof : ProfileSpec) : GateSystem (Fin prof.alphabetSize) where
  p := prof.toFin 0
  q := prof.toFin 1
  V₁ := ((0 :: (List.range prof.pClassCount).map (2 + ·)).map prof.toFin).toFinset
  V₀ := ((1 :: (List.range prof.qClassCount).map (2 + prof.pClassCount + ·)).map prof.toFin).toFinset
  gates := (listEnumFrom 0 prof.gates).map fun p => prof.gateSpecFin p.1 p.2

private theorem gateProfile_v_lt (prof : ProfileSpec) {g : GateProfile} (hg : g ∈ prof.gates) :
    (if g.b₁ then g.v₁ < prof.pClassCount else g.v₁ < prof.qClassCount) ∧
    (if g.b₂ then g.v₂ < prof.pClassCount else g.v₂ < prof.qClassCount) ∧
    (if g.b₃ then g.v₃ < prof.pClassCount else g.v₃ < prof.qClassCount) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hb : g.b₁
    · exact foldl_max_succ_lt _ 0 g.v₁ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.qVars, hb]⟩)
    · exact foldl_max_succ_lt _ 0 g.v₁ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.pVars, hb]⟩)
  · cases hb : g.b₂
    · exact foldl_max_succ_lt _ 0 g.v₂ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.qVars, hb]⟩)
    · exact foldl_max_succ_lt _ 0 g.v₂ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.pVars, hb]⟩)
  · cases hb : g.b₃
    · exact foldl_max_succ_lt _ 0 g.v₃ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.qVars, hb]⟩)
    · exact foldl_max_succ_lt _ 0 g.v₃ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.pVars, hb]⟩)

private theorem localGateLetter_toNat_inj : Function.Injective LocalGateLetter.toNat := by
  intro a b h
  cases a <;> cases b <;> simp [LocalGateLetter.toNat] at h ⊢

private theorem localGateLetter_toNat_lt (l : LocalGateLetter) : l.toNat < 9 := by
  cases l <;> simp [LocalGateLetter.toNat]

theorem ProfileSpec.toGateSystem_valid (prof : ProfileSpec)
    (hrows : prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = true) :
    prof.toGateSystem.Valid := by
  have hp0 : 0 < prof.alphabetSize := prof.alphabetSize_pos
  have hq1 : 1 < prof.alphabetSize := by simp [ProfileSpec.alphabetSize]; omega
  have hpv_lt : ∀ k < prof.pClassCount, 2 + k < prof.alphabetSize := by
    intro k hk; simp [ProfileSpec.alphabetSize]; omega
  have hqv_lt : ∀ k < prof.qClassCount, 2 + prof.pClassCount + k < prof.alphabetSize := by
    intro k hk; simp [ProfileSpec.alphabetSize]; omega
  have hgl_lt : ∀ j < prof.gates.length, ∀ l : LocalGateLetter,
      2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat < prof.alphabetSize := by
    intro j hj l
    have hl := localGateLetter_toNat_lt l
    simp only [ProfileSpec.alphabetSize]
    omega
  refine
    { p_mem := by simp [ProfileSpec.toGateSystem]
      q_mem := by simp [ProfileSpec.toGateSystem]
      sides_disjoint := by
        rw [Finset.disjoint_left]
        intro x hx1 hx0
        simp only [ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map, List.mem_cons,
          List.mem_range] at hx1 hx0
        rcases hx1 with ⟨a, rfl | ⟨k, hk, rfl⟩, rfl⟩ <;>
          rcases hx0 with ⟨b, rfl | ⟨m, hm, rfl⟩, hEq⟩
        · have := congrArg Fin.val hEq
          rw [prof.toFin_val hp0, prof.toFin_val hq1] at this; omega
        · have := congrArg Fin.val hEq
          rw [prof.toFin_val hp0, prof.toFin_val (hqv_lt m hm)] at this; omega
        · have := congrArg Fin.val hEq
          rw [prof.toFin_val (hpv_lt k hk), prof.toFin_val hq1] at this; omega
        · have := congrArg Fin.val hEq
          rw [prof.toFin_val (hpv_lt k hk), prof.toFin_val (hqv_lt m hm)] at this; omega
      rows_valid := by
        intro g hg
        simp only [ProfileSpec.toGateSystem, List.mem_map] at hg
        rcases hg with ⟨⟨j, gp⟩, hmem, rfl⟩
        rcases (listEnumFrom_spec prof.gates 0 j gp).mp hmem with ⟨k, hk, _, hget⟩
        have hgp : gp ∈ prof.gates := List.mem_of_getElem? hget
        exact List.all_eq_true.mp hrows gp hgp
      letter_inj := by
        intro g hg a b heq
        simp only [ProfileSpec.toGateSystem, List.mem_map] at hg
        rcases hg with ⟨⟨j, gp⟩, hmem, rfl⟩
        rcases (listEnumFrom_spec prof.gates 0 j gp).mp hmem with ⟨k, hk, hjk, _⟩
        have hj : j < prof.gates.length := by omega
        have hv := congrArg Fin.val heq
        simp only [ProfileSpec.gateSpecFin] at hv
        rw [prof.toFin_val (hgl_lt j hj a), prof.toFin_val (hgl_lt j hj b)] at hv
        exact localGateLetter_toNat_inj (by omega)
      letter_disj_vars := by
        intro g hg l
        simp only [ProfileSpec.toGateSystem, List.mem_map] at hg
        rcases hg with ⟨⟨j, gp⟩, hmem, rfl⟩
        rcases (listEnumFrom_spec prof.gates 0 j gp).mp hmem with ⟨k, hk, hjk, _⟩
        have hj : j < prof.gates.length := by omega
        have hl := hgl_lt j hj l
        constructor
        · intro hmem1
          simp only [ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map, List.mem_cons,
            List.mem_range] at hmem1
          rcases hmem1 with ⟨a, rfl | ⟨m, hm, rfl⟩, hEq⟩
          · have hv := congrArg Fin.val hEq
            simp only [ProfileSpec.gateSpecFin] at hv
            rw [prof.toFin_val hp0, prof.toFin_val hl] at hv; omega
          · have hv := congrArg Fin.val hEq
            simp only [ProfileSpec.gateSpecFin] at hv
            rw [prof.toFin_val (hpv_lt m hm), prof.toFin_val hl] at hv; omega
        · intro hmem0
          simp only [ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map, List.mem_cons,
            List.mem_range] at hmem0
          rcases hmem0 with ⟨a, rfl | ⟨m, hm, rfl⟩, hEq⟩
          · have hv := congrArg Fin.val hEq
            simp only [ProfileSpec.gateSpecFin] at hv
            rw [prof.toFin_val hq1, prof.toFin_val hl] at hv; omega
          · have hv := congrArg Fin.val hEq
            simp only [ProfileSpec.gateSpecFin] at hv
            rw [prof.toFin_val (hqv_lt m hm), prof.toFin_val hl] at hv; omega
      gates_disjoint := by
        have hpw := listEnumFrom_pairwise prof.gates 0
        rw [ProfileSpec.toGateSystem, List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {p₁ p₂} hp₁ hp₂ hne l₁ l₂ heq => ?_) hpw
        rcases (listEnumFrom_spec prof.gates 0 p₁.1 p₁.2).mp hp₁ with ⟨k₁, hk₁, hjk₁, _⟩
        rcases (listEnumFrom_spec prof.gates 0 p₂.1 p₂.2).mp hp₂ with ⟨k₂, hk₂, hjk₂, _⟩
        have h1 := hgl_lt p₁.1 (by omega) l₁
        have h2 := hgl_lt p₂.1 (by omega) l₂
        have hv := congrArg Fin.val heq
        simp only [ProfileSpec.gateSpecFin] at hv
        rw [prof.toFin_val h1, prof.toFin_val h2] at hv
        have hl1 := localGateLetter_toNat_lt l₁
        have hl2 := localGateLetter_toNat_lt l₂
        exact hne (by omega)
      slot_vars_side := by
        intro g hg i
        simp only [ProfileSpec.toGateSystem, List.mem_map] at hg
        rcases hg with ⟨⟨j, gp⟩, hmem, rfl⟩
        rcases (listEnumFrom_spec prof.gates 0 j gp).mp hmem with ⟨k, hk, _, hget⟩
        have hgp : gp ∈ prof.gates := List.mem_of_getElem? hget
        have hvlt := gateProfile_v_lt prof hgp
        fin_cases i
        · simp only [GateSpec.slotVal, GateSpec.slotVar, ProfileSpec.gateSpecFin]
          cases hb : gp.b₁
          · have hv1 : gp.v₁ < prof.qClassCount := by simpa [hb] using hvlt.1
            simp only [Bool.false_eq_true, ↓reduceIte, ProfileSpec.toGateSystem]
            simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_range]
            exact ⟨2 + prof.pClassCount + gp.v₁, Or.inr ⟨gp.v₁, hv1, rfl⟩, rfl⟩
          · have hv1 : gp.v₁ < prof.pClassCount := by simpa [hb] using hvlt.1
            simp only [↓reduceIte, ProfileSpec.toGateSystem]
            simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_range]
            exact ⟨2 + gp.v₁, Or.inr ⟨gp.v₁, hv1, rfl⟩, rfl⟩
        · simp only [GateSpec.slotVal, GateSpec.slotVar, ProfileSpec.gateSpecFin]
          cases hb : gp.b₂
          · have hv2 : gp.v₂ < prof.qClassCount := by simpa [hb] using hvlt.2.1
            simp only [Bool.false_eq_true, ↓reduceIte, ProfileSpec.toGateSystem]
            simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_range]
            exact ⟨2 + prof.pClassCount + gp.v₂, Or.inr ⟨gp.v₂, hv2, rfl⟩, rfl⟩
          · have hv2 : gp.v₂ < prof.pClassCount := by simpa [hb] using hvlt.2.1
            simp only [↓reduceIte, ProfileSpec.toGateSystem]
            simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_range]
            exact ⟨2 + gp.v₂, Or.inr ⟨gp.v₂, hv2, rfl⟩, rfl⟩
        · simp only [GateSpec.slotVal, GateSpec.slotVar, ProfileSpec.gateSpecFin]
          cases hb : gp.b₃
          · have hv3 : gp.v₃ < prof.qClassCount := by simpa [hb] using hvlt.2.2
            simp only [Bool.false_eq_true, ↓reduceIte, ProfileSpec.toGateSystem]
            simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_range]
            exact ⟨2 + prof.pClassCount + gp.v₃, Or.inr ⟨gp.v₃, hv3, rfl⟩, rfl⟩
          · have hv3 : gp.v₃ < prof.pClassCount := by simpa [hb] using hvlt.2.2
            simp only [↓reduceIte, ProfileSpec.toGateSystem]
            simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_range]
            exact ⟨2 + gp.v₃, Or.inr ⟨gp.v₃, hv3, rfl⟩, rfl⟩ }

def checkProfileChecks
    (P₀_words Q_words E_words P_words Pminus_words D_raw W_words : List (List ℕ))
    (trieP trieQrev : WordTrie) (trieN : ValTrie) : Bool :=
  isStrictlySortedByCode P₀_words &&
  isStrictlySortedByCode P_words &&
  isStrictlySortedByCode Q_words &&
  trieP.mem [] &&
  trieQrev.mem [] &&
  P_words.all (fun w => w.length ≤ 35) &&
  Q_words.all (fun w => w.length ≤ 25) &&
  (Pminus_words == E_words) &&
  (W_words.all fun w =>
    let bq := countBQ trieP trieQrev w
    let neg := trieN.lookup w
    bq == neg || bq == neg + 1) &&
  (D_raw.all fun w =>
    countBQ trieP trieQrev w == trieN.lookup w + 1)

/-- Inner body of the pure-kernel local profile verifier. -/
def checkProfileBody (prof : ProfileSpec) : Bool :=
  let sysNat := prof.toGateSystemNat
  let v1Words := [0] :: (List.range prof.pClassCount).map (fun k => [2 + k])
  let v0Words := [1] :: (List.range prof.qClassCount).map (fun k => [2 + prof.pClassCount + k])
  let P₀_raw := [] :: v1Words ++ sysNat.gates.flatMap (fun g => g.localPWords ++ g.slotPWords)
  let Q_raw := [] :: v0Words ++ sysNat.gates.flatMap (fun g => g.localQWords ++ g.slotQWords)
  let P₀_words := sortDedupByCode P₀_raw
  let Q_words := sortDedupByCode Q_raw
  let trieP₀ := WordTrie.ofList P₀_words
  let E_words := P₀_words.filter fun u => !u.isEmpty && !trieP₀.mem u.dropLast
  let P_raw := P₀_words ++ E_words.flatMap sysNat.extWordsFrom
  let P_words := sortDedupByCode P_raw
  let trieP := WordTrie.ofList P_words
  let trieQrev := WordTrie.ofList (Q_words.map List.reverse)
  let Pminus_words := P_words.filter fun u => !u.isEmpty && !trieP.mem u.dropLast
  let D_raw :=
    [[0, 0], [1, 1], [0, 1], [0, 0, 1]] ++
    (v1Words ++ v0Words).map (fun w => w ++ w) ++
    sysNat.gates.flatMap GateSpec.clauseWordList
  let trieN := buildNegTrie Pminus_words Q_words
  let collision_words := Pminus_words.flatMap fun pole =>
    ((List.range (pole.length - 1)).map (· + 1)).flatMap fun i =>
      let first := pole.take i
      let gap := pole.drop i
      if !trieP.mem first && trieP.mem first.dropLast then
        Q_words.filterMap fun q₁ =>
          if q₁.take gap.length == gap then some (first ++ q₁) else none
      else []
  let W_raw :=
    Q_words.filter (fun q => !q.isEmpty) ++
    (Pminus_words.flatMap fun u => Q_words.map (u ++ ·)) ++
    collision_words ++
    D_raw
  let W_words := sortDedupByCode W_raw
  checkProfileChecks P₀_words Q_words E_words P_words Pminus_words D_raw W_words trieP trieQrev trieN

/-- Pure-kernel local profile verifier using base-32 `WordTrie` and `ValTrie`. -/
def checkProfile (prof : ProfileSpec) : Bool :=
  if prof.alphabetSize > 31 then false
  else if !prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) then false
  else checkProfileBody prof

private theorem and_mp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem list_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem list_all_lt_of_map_finVal {n : ℕ} (hn : n ≤ 31) (w : List (Fin n)) :
    ∀ a ∈ w.map Fin.val, a < 31 := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
  omega

private theorem bool_eq_false_or_true (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

private theorem bool_not_eq_true_iff_not (b : Bool) : (!b) = true ↔ ¬ (b = true) := by
  cases b <;> simp

private theorem map_finVal_gate_word (prof : ProfileSpec)
    {j : ℕ} {gp : GateProfile} (hmem : (j, gp) ∈ listEnumFrom 0 prof.gates) :
    (prof.gateSpecFin j gp).localPWords.map (List.map Fin.val) =
      (prof.gateSpecNat j gp).localPWords ∧
    (prof.gateSpecFin j gp).slotPWords.map (List.map Fin.val) =
      (prof.gateSpecNat j gp).slotPWords ∧
    (prof.gateSpecFin j gp).localQWords.map (List.map Fin.val) =
      (prof.gateSpecNat j gp).localQWords ∧
    (prof.gateSpecFin j gp).slotQWords.map (List.map Fin.val) =
      (prof.gateSpecNat j gp).slotQWords ∧
    (prof.gateSpecFin j gp).clauseWordList.map (List.map Fin.val) =
      (prof.gateSpecNat j gp).clauseWordList := by
  rcases (listEnumFrom_spec prof.gates 0 j gp).mp hmem with ⟨k, hk, hjk, hget⟩
  have hj : j < prof.gates.length := by omega
  have hgp : gp ∈ prof.gates := List.mem_of_getElem? hget
  have hvlt := gateProfile_v_lt prof hgp
  have hgl : ∀ l : LocalGateLetter,
      2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat < prof.alphabetSize := by
    intro l
    have hl := localGateLetter_toNat_lt l
    simp only [ProfileSpec.alphabetSize]
    omega
  have hx1 : (if gp.b₁ then 2 + gp.v₁ else 2 + prof.pClassCount + gp.v₁) < prof.alphabetSize := by
    have h1 := hvlt.1
    cases hb : gp.b₁ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
      simp [ProfileSpec.alphabetSize] <;> omega
  have hx2 : (if gp.b₂ then 2 + gp.v₂ else 2 + prof.pClassCount + gp.v₂) < prof.alphabetSize := by
    have h2 := hvlt.2.1
    cases hb : gp.b₂ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;>
      simp [ProfileSpec.alphabetSize] <;> omega
  have hx3 : (if gp.b₃ then 2 + gp.v₃ else 2 + prof.pClassCount + gp.v₃) < prof.alphabetSize := by
    have h3 := hvlt.2.2
    cases hb : gp.b₃ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;>
      simp [ProfileSpec.alphabetSize] <;> omega
  have hletter : ∀ l : LocalGateLetter,
      ((prof.gateSpecFin j gp).letter l).val = (prof.gateSpecNat j gp).letter l := by
    intro l
    exact prof.toFin_val (hgl l)
  have hletter_comp : Fin.val ∘ (prof.gateSpecFin j gp).letter = (prof.gateSpecNat j gp).letter :=
    funext hletter
  have hslotVar : ∀ i : Fin 3,
      ((prof.gateSpecFin j gp).slotVar i).val = (prof.gateSpecNat j gp).slotVar i := by
    intro i
    fin_cases i
    · exact prof.toFin_val hx1
    · exact prof.toFin_val hx2
    · exact prof.toFin_val hx3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold GateSpec.localPWords
    rw [List.map_map]
    refine List.map_congr_left fun u _ => ?_
    change (u.map (prof.gateSpecFin j gp).letter).map Fin.val = u.map (prof.gateSpecNat j gp).letter
    rw [List.map_map, hletter_comp]
  · unfold GateSpec.slotPWords
    rw [List.map_flatMap]
    refine list_flatMap_congr fun i _ => ?_
    fin_cases i <;>
      dsimp only [Function.comp, GateSpec.slotVal, ProfileSpec.gateSpecFin, ProfileSpec.gateSpecNat]
    · rcases bool_eq_false_or_true gp.b₁ with hb | hb
      · simp [hb]
      · have hx1' : 2 + gp.v₁ < prof.alphabetSize := by simpa [hb] using hx1
        simp only [hb, ↓reduceIte, List.map_append, List.map_map,
          List.map_replicate, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp, GateSpec.slotVar, List.map_append, List.map_cons, List.map_nil,
            List.map_replicate, prof.toFin_val hx1', prof.toFin_val (hgl _)]
        · simp only [prof.toFin_val (hgl _)]
    · rcases bool_eq_false_or_true gp.b₂ with hb | hb
      · simp [hb]
      · have hx2' : 2 + gp.v₂ < prof.alphabetSize := by simpa [hb] using hx2
        simp only [hb, ↓reduceIte, List.map_append, List.map_map,
          List.map_replicate, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp, GateSpec.slotVar, List.map_append, List.map_cons, List.map_nil,
            List.map_replicate, prof.toFin_val hx2', prof.toFin_val (hgl _)]
        · simp only [prof.toFin_val (hgl _)]
    · rcases bool_eq_false_or_true gp.b₃ with hb | hb
      · simp [hb]
      · have hx3' : 2 + gp.v₃ < prof.alphabetSize := by simpa [hb] using hx3
        simp only [hb, ↓reduceIte, List.map_append, List.map_map,
          List.map_replicate, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp, GateSpec.slotVar, List.map_append, List.map_cons, List.map_nil,
            List.map_replicate, prof.toFin_val hx3', prof.toFin_val (hgl _)]
        · simp only [prof.toFin_val (hgl _)]
  · unfold GateSpec.localQWords
    rw [List.map_map]
    refine List.map_congr_left fun u _ => ?_
    change (u.map (prof.gateSpecFin j gp).letter).map Fin.val = u.map (prof.gateSpecNat j gp).letter
    rw [List.map_map, hletter_comp]
  · unfold GateSpec.slotQWords
    rw [List.map_flatMap]
    refine list_flatMap_congr fun i _ => ?_
    fin_cases i <;>
      dsimp only [Function.comp, GateSpec.slotVal, ProfileSpec.gateSpecFin, ProfileSpec.gateSpecNat]
    · rcases bool_eq_false_or_true gp.b₁ with hb | hb
      · have hx1' : 2 + prof.pClassCount + gp.v₁ < prof.alphabetSize := by simpa [hb] using hx1
        simp only [hb, Bool.not_false, ↓reduceIte, List.map_append, List.map_map,
          List.map_replicate, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp, GateSpec.slotVar, Bool.false_eq_true, ↓reduceIte,
            List.map_append, List.map_cons, List.map_nil, List.map_replicate,
            prof.toFin_val hx1', prof.toFin_val (hgl _)]
        · simp only [prof.toFin_val (hgl _)]
      · simp [hb]
    · rcases bool_eq_false_or_true gp.b₂ with hb | hb
      · have hx2' : 2 + prof.pClassCount + gp.v₂ < prof.alphabetSize := by simpa [hb] using hx2
        simp only [hb, Bool.not_false, ↓reduceIte, List.map_append, List.map_map,
          List.map_replicate, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp, GateSpec.slotVar, Bool.false_eq_true, ↓reduceIte,
            List.map_append, List.map_cons, List.map_nil, List.map_replicate,
            prof.toFin_val hx2', prof.toFin_val (hgl _)]
        · simp only [prof.toFin_val (hgl _)]
      · simp [hb]
    · rcases bool_eq_false_or_true gp.b₃ with hb | hb
      · have hx3' : 2 + prof.pClassCount + gp.v₃ < prof.alphabetSize := by simpa [hb] using hx3
        simp only [hb, Bool.not_false, ↓reduceIte, List.map_append, List.map_map,
          List.map_replicate, List.map_cons, List.map_nil]
        congr 1
        · refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp, GateSpec.slotVar, Bool.false_eq_true, ↓reduceIte,
            List.map_append, List.map_cons, List.map_nil, List.map_replicate,
            prof.toFin_val hx3', prof.toFin_val (hgl _)]
        · simp only [prof.toFin_val (hgl _)]
      · simp [hb]
  · unfold GateSpec.clauseWordList
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, hletter,
      List.map_flatMap]
    congr 2
    funext i
    simp [hslotVar i]

private theorem map_finVal_extWordsFrom (prof : ProfileSpec)
    (u : List (Fin prof.alphabetSize)) :
    (prof.toGateSystem.extWordsFrom u).map (List.map Fin.val) =
      prof.toGateSystemNat.extWordsFrom (u.map Fin.val) := by
  unfold GateSystem.extWordsFrom ProfileSpec.toGateSystem ProfileSpec.toGateSystemNat
  simp only [List.map_flatMap, List.flatMap_map]
  refine list_flatMap_congr fun p hp => ?_
  rcases (listEnumFrom_spec prof.gates 0 p.1 p.2).mp hp with ⟨k, hk, hpk, _⟩
  have hj : p.1 < prof.gates.length := by omega
  have hgl : ∀ l : LocalGateLetter,
      2 + prof.pClassCount + prof.qClassCount + 9 * p.1 + l.toNat < prof.alphabetSize := by
    intro l
    have hl := localGateLetter_toNat_lt l
    simp only [ProfileSpec.alphabetSize]
    omega
  have hguard_eq : (u.getLast? != some ((prof.gateSpecFin p.1 p.2).letter .c)) =
      ((u.map Fin.val).getLast? != some ((prof.gateSpecNat p.1 p.2).letter .c)) := by
    rw [List.getLast?_map]
    cases u.getLast? with
    | none => rfl
    | some a =>
      have hval_c : ((prof.gateSpecFin p.1 p.2).letter .c).val =
          (prof.gateSpecNat p.1 p.2).letter .c :=
        prof.toFin_val (hgl .c)
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne, Fin.ext_iff, hval_c]
  rw [hguard_eq, List.map_append]
  congr 1
  · cases hgr : ((u.map Fin.val).getLast? != some ((prof.gateSpecNat p.1 p.2).letter .c))
    · simp
    · simp only [↓reduceIte, List.map_map]
      refine List.map_congr_left fun m _ => ?_
      simp [Function.comp, List.map_replicate, ProfileSpec.gateSpecFin,
        ProfileSpec.gateSpecNat, prof.toFin_val (hgl .c)]
  · simp only [List.map_flatMap]
    refine list_flatMap_congr fun i _ => ?_
    fin_cases i <;>
      dsimp only [Function.comp, GateSpec.slotVal, ProfileSpec.gateSpecFin, ProfileSpec.gateSpecNat]
    · rcases bool_eq_false_or_true p.2.b₁ with hb | hb
      · simp only [hb, Bool.not_false, ↓reduceIte, List.map_map]
        refine List.map_congr_left fun t _ => ?_
        simp [Function.comp, List.map_replicate,
          prof.toFin_val (hgl (GateSpec.slotL 0)), prof.toFin_val (hgl .c)]
      · simp [hb]
    · rcases bool_eq_false_or_true p.2.b₂ with hb | hb
      · simp only [hb, Bool.not_false, ↓reduceIte, List.map_map]
        refine List.map_congr_left fun t _ => ?_
        simp [Function.comp, List.map_replicate,
          prof.toFin_val (hgl (GateSpec.slotL 1)), prof.toFin_val (hgl .c)]
      · simp [hb]
    · rcases bool_eq_false_or_true p.2.b₃ with hb | hb
      · simp only [hb, Bool.not_false, ↓reduceIte, List.map_map]
        refine List.map_congr_left fun t _ => ?_
        simp [Function.comp, List.map_replicate,
          prof.toFin_val (hgl (GateSpec.slotL 2)), prof.toFin_val (hgl .c)]
      · simp [hb]

private theorem list_all_lt_of_toFin_image (prof : ProfileSpec)
    (w : List ℕ)
    (hw : ∀ a ∈ w, a < prof.alphabetSize) :
    (w.map prof.toFin).map Fin.val = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨prof.toFin_val (hw a (by simp)), ih (fun x hx => hw x (by simp [hx]))⟩

private theorem checkProfile_crit_mem {n : ℕ} (P Q : Finset (List (Fin n)))
    (Q_words P_words Pminus_words W_words D_raw : List (List ℕ))
    (trieP : WordTrie)
    (hW_words_iff_raw : ∀ w, w ∈ W_words ↔
      w ∈ Q_words.filter (fun q => !q.isEmpty) ++
        (Pminus_words.flatMap fun u => Q_words.map (u ++ ·)) ++
        (Pminus_words.flatMap fun pole =>
          ((List.range (pole.length - 1)).map (· + 1)).flatMap fun i =>
            let first := pole.take i
            let gap := pole.drop i
            if !trieP.mem first && trieP.mem first.dropLast then
              Q_words.filterMap fun q₁ =>
                if q₁.take gap.length == gap then some (first ++ q₁) else none
            else []) ++
        D_raw)
    (hQ_mem : ∀ v : List (Fin n), v.map Fin.val ∈ Q_words ↔ v ∈ Q)
    (hP_mem : ∀ u : List (Fin n), u.map Fin.val ∈ P_words ↔ u ∈ P)
    (htrieP_mem : ∀ x, trieP.mem x = true ↔ x ∈ P_words)
    (hPm_mem : ∀ u : List (Fin n),
      u.map Fin.val ∈ Pminus_words ↔ u ∈ reentrySet P) :
    ∀ w : List (Fin n),
      ((w ∈ Q ∧ w ≠ []) ∨
        (∃ u ∈ reentrySet P, ∃ q ∈ Q, u ++ q = w) ∨
        IsCollision P Q w) →
      w.map Fin.val ∈ W_words := by
  intro w hw
  rw [hW_words_iff_raw]
  simp only [List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map]
  rcases hw with ⟨hwQ, hwne⟩ | ⟨u, hu, q, hq, rfl⟩ | ⟨pole, i, q₁, hpole, hi1, hilt, hfirst, hq₁, hgap, hweq⟩
  · left; left; left
    refine ⟨(hQ_mem w).mpr hwQ, ?_⟩
    cases w with
    | nil => exact absurd rfl hwne
    | cons a rest => simp
  · left; left; right
    exact ⟨u.map Fin.val, (hPm_mem u).mpr hu, q.map Fin.val, (hQ_mem q).mpr hq, by simp⟩
  · left; right
    refine ⟨pole.map Fin.val, (hPm_mem pole).mpr hpole, i, ?_, ?_⟩
    · simp only [List.mem_range, List.length_map]
      exact ⟨i - 1, by omega, by omega⟩
    · have hfirst_eq : (pole.map Fin.val).take i = (pole.take i).map Fin.val :=
        (List.map_take).symm
      have hgap_eq : (pole.map Fin.val).drop i = (pole.drop i).map Fin.val :=
        (List.map_drop).symm
      have hfirst_notP : (!trieP.mem ((pole.map Fin.val).take i)) = true := by
        rw [hfirst_eq, bool_not_eq_true_iff_not]
        intro hmem
        exact (mem_borderSet.mp hfirst).2.1
          ((hP_mem (pole.take i)).mp ((htrieP_mem ((pole.take i).map Fin.val)).mp hmem))
      have hfirst_dropP : trieP.mem ((pole.map Fin.val).take i).dropLast = true := by
        rw [hfirst_eq, ← List.map_dropLast, htrieP_mem, hP_mem]
        exact (mem_borderSet.mp hfirst).2.2
      rw [ite_eq_left (by simp [hfirst_notP, hfirst_dropP])]
      rw [List.mem_filterMap]
      refine ⟨q₁.map Fin.val, (hQ_mem q₁).mpr hq₁, ?_⟩
      have hpref : (q₁.map Fin.val).take ((pole.map Fin.val).drop i).length =
          (pole.map Fin.val).drop i := by
        rcases hgap with ⟨rest, hrest⟩
        rw [hgap_eq, List.length_map, ← List.map_take, ← hrest,
          List.take_append_of_le_length (le_refl _), List.take_length]
      simp only [hpref, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      rw [hfirst_eq, ← List.map_append, hweq]

private theorem checkProfileBody_sound_aux (prof : ProfileSpec)
    (hsize_le : prof.alphabetSize ≤ 31)
    (hrows_ok : prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = true)
    (P₀_words Q_words E_words P_words Pminus_words D_raw W_words : List (List ℕ))
    (trieP₀ trieP trieQrev : WordTrie)
    (trieN : ValTrie)
    (hP₀_def : P₀_words = sortDedupByCode
      ([] :: ([0] :: (List.range prof.pClassCount).map (fun k => [2 + k])) ++
        prof.toGateSystemNat.gates.flatMap (fun g => g.localPWords ++ g.slotPWords)))
    (hQ_def : Q_words = sortDedupByCode
      ([] :: ([1] :: (List.range prof.qClassCount).map (fun k => [2 + prof.pClassCount + k])) ++
        prof.toGateSystemNat.gates.flatMap (fun g => g.localQWords ++ g.slotQWords)))
    (htrieP₀_def : trieP₀ = WordTrie.ofList P₀_words)
    (hE_def : E_words = P₀_words.filter fun u => !u.isEmpty && !trieP₀.mem u.dropLast)
    (hP_def : P_words = sortDedupByCode (P₀_words ++ E_words.flatMap prof.toGateSystemNat.extWordsFrom))
    (htrieP_def : trieP = WordTrie.ofList P_words)
    (htrieQrev_def : trieQrev = WordTrie.ofList (Q_words.map List.reverse))
    (hPm_def : Pminus_words = P_words.filter fun u => !u.isEmpty && !trieP.mem u.dropLast)
    (hD_def : D_raw =
      [[0, 0], [1, 1], [0, 1], [0, 0, 1]] ++
      (([0] :: (List.range prof.pClassCount).map (fun k => [2 + k])) ++
       ([1] :: (List.range prof.qClassCount).map (fun k => [2 + prof.pClassCount + k]))).map (fun w => w ++ w) ++
      prof.toGateSystemNat.gates.flatMap GateSpec.clauseWordList)
    (htrieN_def : trieN = buildNegTrie Pminus_words Q_words)
    (hW_def : W_words = sortDedupByCode
      (Q_words.filter (fun q => !q.isEmpty) ++
        (Pminus_words.flatMap fun u => Q_words.map (u ++ ·)) ++
        (Pminus_words.flatMap fun pole =>
          ((List.range (pole.length - 1)).map (· + 1)).flatMap fun i =>
            let first := pole.take i
            let gap := pole.drop i
            if !trieP.mem first && trieP.mem first.dropLast then
              Q_words.filterMap fun q₁ =>
                if q₁.take gap.length == gap then some (first ++ q₁) else none
            else []) ++
        D_raw))
    (hbody : checkProfileChecks P₀_words Q_words E_words P_words Pminus_words D_raw W_words trieP trieQrev trieN = true) :
    let sys := prof.toGateSystem
    sys.Valid ∧
    reentrySet sys.P = sys.E ∧
    (∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
    (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
    (additiveSeries sys.P sys.Q).IsPoly := by
  unfold checkProfileChecks at hbody
  set sys := prof.toGateSystem
  set sysNat := prof.toGateSystemNat
  set v1Words := [0] :: (List.range prof.pClassCount).map (fun k => [2 + k])
  set v0Words := [1] :: (List.range prof.qClassCount).map (fun k => [2 + prof.pClassCount + k])
  set P₀_raw := [] :: v1Words ++ sysNat.gates.flatMap (fun g => g.localPWords ++ g.slotPWords)
  set Q_raw := [] :: v0Words ++ sysNat.gates.flatMap (fun g => g.localQWords ++ g.slotQWords)
  set P_raw := P₀_words ++ E_words.flatMap sysNat.extWordsFrom
  set collision_words := Pminus_words.flatMap fun pole =>
    ((List.range (pole.length - 1)).map (· + 1)).flatMap fun i =>
      let first := pole.take i
      let gap := pole.drop i
      if !trieP.mem first && trieP.mem first.dropLast then
        Q_words.filterMap fun q₁ =>
          if q₁.take gap.length == gap then some (first ++ q₁) else none
      else []
  set W_raw :=
    Q_words.filter (fun q => !q.isEmpty) ++
    (Pminus_words.flatMap fun u => Q_words.map (u ++ ·)) ++
    collision_words ++
    D_raw
  obtain ⟨hb8, hD_ok_raw⟩ := and_mp hbody
  obtain ⟨hb7, hW_ok_raw⟩ := and_mp hb8
  obtain ⟨hb6, _hPm_eq_E⟩ := and_mp hb7
  obtain ⟨hb5, _hQ_len⟩ := and_mp hb6
  obtain ⟨hb4, _hP_len⟩ := and_mp hb5
  obtain ⟨hb3, _hQ_nil⟩ := and_mp hb4
  obtain ⟨hb2, _hP_nil⟩ := and_mp hb3
  obtain ⟨hb1, hQ_sort⟩ := and_mp hb2
  obtain ⟨_hP₀_sort, hP_sort⟩ := and_mp hb1
  have hW_ok : ∀ w ∈ W_words,
      countBQ trieP trieQrev w = trieN.lookup w ∨
      countBQ trieP trieQrev w = trieN.lookup w + 1 := by
    intro w hw
    have hw' := List.all_eq_true.mp hW_ok_raw w hw
    simpa [Bool.or_eq_true, beq_iff_eq] using hw'
  have hD_ok : ∀ w ∈ D_raw, countBQ trieP trieQrev w = trieN.lookup w + 1 := by
    intro w hw
    have hw' := List.all_eq_true.mp hD_ok_raw w hw
    simpa [beq_iff_eq] using hw'
  have hsys_valid : sys.Valid := prof.toGateSystem_valid hrows_ok
  have hp0 : 0 < prof.alphabetSize := prof.alphabetSize_pos
  have hq1 : 1 < prof.alphabetSize := by simp [ProfileSpec.alphabetSize]; omega
  have hpv_lt : ∀ k < prof.pClassCount, 2 + k < prof.alphabetSize := by
    intro k hk; simp [ProfileSpec.alphabetSize]; omega
  have hqv_lt : ∀ k < prof.qClassCount, 2 + prof.pClassCount + k < prof.alphabetSize := by
    intro k hk; simp [ProfileSpec.alphabetSize]; omega
  -- All letters in `P₀_raw`, `Q_raw`, `D_raw` are `< prof.alphabetSize`.
  have hgate_lt : ∀ p ∈ listEnumFrom 0 prof.gates,
      (∀ w ∈ (prof.gateSpecNat p.1 p.2).localPWords, ∀ a ∈ w, a < prof.alphabetSize) ∧
      (∀ w ∈ (prof.gateSpecNat p.1 p.2).slotPWords, ∀ a ∈ w, a < prof.alphabetSize) ∧
      (∀ w ∈ (prof.gateSpecNat p.1 p.2).localQWords, ∀ a ∈ w, a < prof.alphabetSize) ∧
      (∀ w ∈ (prof.gateSpecNat p.1 p.2).slotQWords, ∀ a ∈ w, a < prof.alphabetSize) ∧
      (∀ w ∈ (prof.gateSpecNat p.1 p.2).clauseWordList, ∀ a ∈ w, a < prof.alphabetSize) ∧
      (∀ u, (∀ a ∈ u, a < prof.alphabetSize) →
        ∀ w ∈ sysNat.extWordsFrom u, ∀ a ∈ w, a < prof.alphabetSize) := by
    intro p hp
    have hm := map_finVal_gate_word prof hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw a ha
      rw [← hm.1, List.mem_map] at hw
      rcases hw with ⟨u, _, rfl⟩
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.isLt
    · intro w hw a ha
      rw [← hm.2.1, List.mem_map] at hw
      rcases hw with ⟨u, _, rfl⟩
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.isLt
    · intro w hw a ha
      rw [← hm.2.2.1, List.mem_map] at hw
      rcases hw with ⟨u, _, rfl⟩
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.isLt
    · intro w hw a ha
      rw [← hm.2.2.2.1, List.mem_map] at hw
      rcases hw with ⟨u, _, rfl⟩
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.isLt
    · intro w hw a ha
      rw [← hm.2.2.2.2, List.mem_map] at hw
      rcases hw with ⟨u, _, rfl⟩
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.isLt
    · intro u hu w hw a ha
      have hu_eq := list_all_lt_of_toFin_image prof u hu
      have hext := map_finVal_extWordsFrom prof (u.map prof.toFin)
      rw [hu_eq] at hext
      rw [← hext, List.mem_map] at hw
      rcases hw with ⟨v, _, rfl⟩
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.isLt
  have hP₀_raw_lt_alpha : ∀ w ∈ P₀_raw, ∀ a ∈ w, a < prof.alphabetSize := by
    intro w hw a ha
    simp only [P₀_raw, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range, List.mem_flatMap, sysNat, ProfileSpec.toGateSystemNat, v1Words] at hw
    rcases hw with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨g, hg, hw_g⟩
    · simp at ha
    · simp at ha; subst ha; exact hp0
    · simp at ha; subst ha; exact hpv_lt k hk
    · rcases hg with ⟨p, hp, rfl⟩
      rcases hw_g with hw_loc | hw_slot
      · exact (hgate_lt p hp).1 w hw_loc a ha
      · exact (hgate_lt p hp).2.1 w hw_slot a ha
  have hQ_raw_lt_alpha : ∀ w ∈ Q_raw, ∀ a ∈ w, a < prof.alphabetSize := by
    intro w hw a ha
    simp only [Q_raw, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range, List.mem_flatMap, sysNat, ProfileSpec.toGateSystemNat, v0Words] at hw
    rcases hw with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨g, hg, hw_g⟩
    · simp at ha
    · simp at ha; subst ha; exact hq1
    · simp at ha; subst ha; exact hqv_lt k hk
    · rcases hg with ⟨p, hp, rfl⟩
      rcases hw_g with hw_loc | hw_slot
      · exact (hgate_lt p hp).2.2.1 w hw_loc a ha
      · exact (hgate_lt p hp).2.2.2.1 w hw_slot a ha
  have hP₀_raw_lt31 : ∀ w ∈ P₀_raw, ∀ a ∈ w, a < 31 := fun w hw a ha =>
    lt_of_lt_of_le (hP₀_raw_lt_alpha w hw a ha) hsize_le
  have hQ_raw_lt31 : ∀ w ∈ Q_raw, ∀ a ∈ w, a < 31 := fun w hw a ha =>
    lt_of_lt_of_le (hQ_raw_lt_alpha w hw a ha) hsize_le
  have hP₀_words_iff_raw : ∀ w, w ∈ P₀_words ↔ w ∈ P₀_raw := fun w => by
    rw [hP₀_def]
    exact mem_sortDedupByCode_iff P₀_raw hP₀_raw_lt31 w
  have hQ_words_iff_raw : ∀ w, w ∈ Q_words ↔ w ∈ Q_raw := fun w => by
    rw [hQ_def]
    exact mem_sortDedupByCode_iff Q_raw hQ_raw_lt31 w
  have hP₀_words_lt_alpha : ∀ w ∈ P₀_words, ∀ a ∈ w, a < prof.alphabetSize :=
    fun w hw => hP₀_raw_lt_alpha w ((hP₀_words_iff_raw w).mp hw)
  have hQ_words_lt_alpha : ∀ w ∈ Q_words, ∀ a ∈ w, a < prof.alphabetSize :=
    fun w hw => hQ_raw_lt_alpha w ((hQ_words_iff_raw w).mp hw)
  have hE_words_lt_alpha : ∀ w ∈ E_words, ∀ a ∈ w, a < prof.alphabetSize := by
    intro w hw
    rw [hE_def] at hw
    exact hP₀_words_lt_alpha w (List.mem_filter.mp hw).1
  have hP_raw_lt_alpha : ∀ w ∈ P_raw, ∀ a ∈ w, a < prof.alphabetSize := by
    intro w hw a ha
    simp only [P_raw, List.mem_append, List.mem_flatMap] at hw
    rcases hw with hwP₀ | ⟨u, huE, hwext⟩
    · exact hP₀_words_lt_alpha w hwP₀ a ha
    · have hext := map_finVal_extWordsFrom prof (u.map prof.toFin)
      rw [list_all_lt_of_toFin_image prof u (hE_words_lt_alpha u huE)] at hext
      rw [← hext, List.mem_map] at hwext
      rcases hwext with ⟨v, _, rfl⟩
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.isLt
  have hP_raw_lt31 : ∀ w ∈ P_raw, ∀ a ∈ w, a < 31 := fun w hw a ha =>
    lt_of_lt_of_le (hP_raw_lt_alpha w hw a ha) hsize_le
  have hP_words_iff_raw : ∀ w, w ∈ P_words ↔ w ∈ P_raw := fun w => by
    rw [hP_def]
    exact mem_sortDedupByCode_iff P_raw hP_raw_lt31 w
  have hP_words_lt_alpha : ∀ w ∈ P_words, ∀ a ∈ w, a < prof.alphabetSize :=
    fun w hw => hP_raw_lt_alpha w ((hP_words_iff_raw w).mp hw)
  have hPm_words_lt_alpha : ∀ w ∈ Pminus_words, ∀ a ∈ w, a < prof.alphabetSize := by
    intro w hw
    rw [hPm_def] at hw
    exact hP_words_lt_alpha w (List.mem_filter.mp hw).1
  have hD_raw_lt_alpha : ∀ w ∈ D_raw, ∀ a ∈ w, a < prof.alphabetSize := by
    intro w hw a ha
    rw [hD_def] at hw
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.mem_map, List.mem_flatMap] at hw
    rcases hw with (hquad | ⟨u, hu, rfl⟩) | ⟨g, hg, hwg⟩
    · rcases hquad with rfl | rfl | rfl | rfl
      · simp at ha; subst ha; exact hp0
      · simp at ha; subst ha; exact hq1
      · simp at ha; rcases ha with rfl | rfl <;> assumption
      · simp at ha; rcases ha with rfl | rfl <;> assumption
    · rcases hu with hu1 | hu0
      · simp only [v1Words, List.mem_cons, List.mem_map, List.mem_range] at hu1
        rcases hu1 with rfl | ⟨k, hk, rfl⟩
        · simp at ha; subst ha; exact hp0
        · simp at ha; subst ha; exact hpv_lt k hk
      · simp only [v0Words, List.mem_cons, List.mem_map, List.mem_range] at hu0
        rcases hu0 with rfl | ⟨k, hk, rfl⟩
        · simp at ha; subst ha; exact hq1
        · simp at ha; subst ha; exact hqv_lt k hk
    · simp only [sysNat, ProfileSpec.toGateSystemNat, List.mem_map] at hg
      rcases hg with ⟨p, hp, rfl⟩
      exact (hgate_lt p hp).2.2.2.2.1 w hwg a ha
  have hW_raw_lt31 : ∀ w ∈ W_raw, ∀ a ∈ w, a < 31 := by
    intro w hw a ha
    simp only [W_raw, collision_words, List.mem_append, List.mem_filter, List.mem_flatMap,
      List.mem_map] at hw
    rcases hw with ((⟨hq, _⟩ | ⟨u, hu, q, hq, rfl⟩) | ⟨pole, hpole, i, _, hc⟩) | hwD
    · exact lt_of_lt_of_le (hQ_words_lt_alpha w hq a ha) hsize_le
    · rcases List.mem_append.mp ha with ha1 | ha2
      · exact lt_of_lt_of_le (hPm_words_lt_alpha u hu a ha1) hsize_le
      · exact lt_of_lt_of_le (hQ_words_lt_alpha q hq a ha2) hsize_le
    · split_ifs at hc
      · simp only [List.mem_filterMap] at hc
        rcases hc with ⟨q₁, hq₁, hsome⟩
        split_ifs at hsome
        · injection hsome with hw_eq
          rw [← hw_eq] at ha
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact lt_of_lt_of_le (hPm_words_lt_alpha pole hpole a (List.take_subset _ _ ha1)) hsize_le
          · exact lt_of_lt_of_le (hQ_words_lt_alpha q₁ hq₁ a ha2) hsize_le
      · simp at hc
    · exact lt_of_lt_of_le (hD_raw_lt_alpha w hwD a ha) hsize_le
  have hW_words_iff_raw : ∀ w, w ∈ W_words ↔ w ∈ W_raw := fun w => by
    rw [hW_def]
    exact mem_sortDedupByCode_iff W_raw hW_raw_lt31 w
  -- Exact correspondences with `sys.P₀`, `sys.Q`, `sys.E`, `sys.P`, `reentrySet sys.P`, `sys.D`
  have hP₀_mem : ∀ u : List (Fin prof.alphabetSize), u.map Fin.val ∈ P₀_words ↔ u ∈ sys.P₀ := by
    intro u
    rw [hP₀_words_iff_raw]
    simp only [P₀_raw, GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset, List.mem_flatMap, List.mem_append, List.mem_cons]
    constructor
    · rintro ((h0 | h1) | hgates)
      · rw [List.map_eq_nil_iff] at h0
        exact Or.inl (Or.inl h0)
      · simp only [v1Words, List.mem_cons, List.mem_map, List.mem_range] at h1
        rcases h1 with h0' | ⟨k, hk, hk_eq⟩
        · obtain rfl : u = [prof.toFin 0] := by
            apply List.map_injective_iff.mpr Fin.val_injective
            simpa [prof.toFin_val hp0] using h0'
          exact Or.inl (Or.inr ⟨prof.toFin 0, by simp [sys, ProfileSpec.toGateSystem], rfl⟩)
        · obtain rfl : u = [prof.toFin (2 + k)] := by
            apply List.map_injective_iff.mpr Fin.val_injective
            simpa [prof.toFin_val (hpv_lt k hk)] using hk_eq.symm
          exact Or.inl (Or.inr ⟨prof.toFin (2 + k), by
            simp only [sys, ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map,
              List.mem_cons, List.mem_range]
            exact ⟨2 + k, Or.inr ⟨k, hk, rfl⟩, rfl⟩, rfl⟩)
      · rcases hgates with ⟨g, hg, hwg⟩
        simp only [sysNat, ProfileSpec.toGateSystemNat, List.mem_map] at hg
        rcases hg with ⟨p, hp, rfl⟩
        have hm := map_finVal_gate_word prof hp
        right
        refine ⟨prof.gateSpecFin p.1 p.2, ?_, ?_⟩
        · simp only [sys, ProfileSpec.toGateSystem, List.mem_map]
          exact ⟨p, hp, rfl⟩
        · rcases hwg with hloc | hslot
          · rw [← hm.1, List.mem_map] at hloc
            rcases hloc with ⟨u', hu', hu_eq⟩
            have : u = u' := List.map_injective_iff.mpr Fin.val_injective hu_eq.symm
            exact Or.inl (this ▸ hu')
          · rw [← hm.2.1, List.mem_map] at hslot
            rcases hslot with ⟨u', hu', hu_eq⟩
            have : u = u' := List.map_injective_iff.mpr Fin.val_injective hu_eq.symm
            exact Or.inr (this ▸ hu')
    · rintro ((rfl | ⟨x, hx, rfl⟩) | ⟨g, hg, hwg⟩)
      · exact Or.inl (Or.inl rfl)
      · left; right
        simp only [sys, ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map,
          List.mem_cons, List.mem_range] at hx
        rcases hx with ⟨a, ha, rfl⟩
        rcases ha with rfl | ⟨k, hk, rfl⟩
        · simp [v1Words, prof.toFin_val hp0]
        · simp only [v1Words, List.mem_cons, List.mem_map, List.mem_range]
          right; exact ⟨k, hk, by simp [prof.toFin_val (hpv_lt k hk)]⟩
      · right
        simp only [sys, ProfileSpec.toGateSystem, List.mem_map] at hg
        rcases hg with ⟨p, hp, rfl⟩
        have hm := map_finVal_gate_word prof hp
        refine ⟨prof.gateSpecNat p.1 p.2, ?_, ?_⟩
        · simp only [sysNat, ProfileSpec.toGateSystemNat, List.mem_map]
          exact ⟨p, hp, rfl⟩
        · rcases hwg with hloc | hslot
          · left; rw [← hm.1]; exact List.mem_map.mpr ⟨u, hloc, rfl⟩
          · right; rw [← hm.2.1]; exact List.mem_map.mpr ⟨u, hslot, rfl⟩
  have hQ_mem : ∀ v : List (Fin prof.alphabetSize), v.map Fin.val ∈ Q_words ↔ v ∈ sys.Q := by
    intro v
    rw [hQ_words_iff_raw]
    simp only [Q_raw, GateSystem.Q, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset, List.mem_flatMap, List.mem_append, List.mem_cons]
    constructor
    · rintro ((h0 | h1) | hgates)
      · rw [List.map_eq_nil_iff] at h0
        exact Or.inl (Or.inl h0)
      · simp only [v0Words, List.mem_cons, List.mem_map, List.mem_range] at h1
        rcases h1 with h0' | ⟨k, hk, hk_eq⟩
        · obtain rfl : v = [prof.toFin 1] := by
            apply List.map_injective_iff.mpr Fin.val_injective
            simpa [prof.toFin_val hq1] using h0'
          exact Or.inl (Or.inr ⟨prof.toFin 1, by simp [sys, ProfileSpec.toGateSystem], rfl⟩)
        · obtain rfl : v = [prof.toFin (2 + prof.pClassCount + k)] := by
            apply List.map_injective_iff.mpr Fin.val_injective
            simpa [prof.toFin_val (hqv_lt k hk)] using hk_eq.symm
          exact Or.inl (Or.inr ⟨prof.toFin (2 + prof.pClassCount + k), by
            simp only [sys, ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map,
              List.mem_cons, List.mem_range]
            exact ⟨2 + prof.pClassCount + k, Or.inr ⟨k, hk, rfl⟩, rfl⟩, rfl⟩)
      · rcases hgates with ⟨g, hg, hwg⟩
        simp only [sysNat, ProfileSpec.toGateSystemNat, List.mem_map] at hg
        rcases hg with ⟨p, hp, rfl⟩
        have hm := map_finVal_gate_word prof hp
        right
        refine ⟨prof.gateSpecFin p.1 p.2, ?_, ?_⟩
        · simp only [sys, ProfileSpec.toGateSystem, List.mem_map]
          exact ⟨p, hp, rfl⟩
        · rcases hwg with hloc | hslot
          · rw [← hm.2.2.1, List.mem_map] at hloc
            rcases hloc with ⟨v', hv', hv_eq⟩
            have : v = v' := List.map_injective_iff.mpr Fin.val_injective hv_eq.symm
            exact Or.inl (this ▸ hv')
          · rw [← hm.2.2.2.1, List.mem_map] at hslot
            rcases hslot with ⟨v', hv', hv_eq⟩
            have : v = v' := List.map_injective_iff.mpr Fin.val_injective hv_eq.symm
            exact Or.inr (this ▸ hv')
    · rintro ((rfl | ⟨x, hx, rfl⟩) | ⟨g, hg, hwg⟩)
      · exact Or.inl (Or.inl rfl)
      · left; right
        simp only [sys, ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map,
          List.mem_cons, List.mem_range] at hx
        rcases hx with ⟨a, ha, rfl⟩
        rcases ha with rfl | ⟨k, hk, rfl⟩
        · simp [v0Words, prof.toFin_val hq1]
        · simp only [v0Words, List.mem_cons, List.mem_map, List.mem_range]
          right; exact ⟨k, hk, by simp [prof.toFin_val (hqv_lt k hk)]⟩
      · right
        simp only [sys, ProfileSpec.toGateSystem, List.mem_map] at hg
        rcases hg with ⟨p, hp, rfl⟩
        have hm := map_finVal_gate_word prof hp
        refine ⟨prof.gateSpecNat p.1 p.2, ?_, ?_⟩
        · simp only [sysNat, ProfileSpec.toGateSystemNat, List.mem_map]
          exact ⟨p, hp, rfl⟩
        · rcases hwg with hloc | hslot
          · left; rw [← hm.2.2.1]; exact List.mem_map.mpr ⟨v, hloc, rfl⟩
          · right; rw [← hm.2.2.2.1]; exact List.mem_map.mpr ⟨v, hslot, rfl⟩
  have htrieP₀_mem : ∀ x, trieP₀.mem x = true ↔ x ∈ P₀_words := fun x => by
    rw [htrieP₀_def]
    exact WordTrie.mem_ofList P₀_words x
  have hE_mem : ∀ u : List (Fin prof.alphabetSize), u.map Fin.val ∈ E_words ↔ u ∈ sys.E := by
    intro u
    have hne_iff : (u.map Fin.val).isEmpty = false ↔ u ≠ [] := by
      cases u <;> simp
    rw [hE_def, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', hne_iff,
      bool_not_eq_true_iff_not, htrieP₀_mem, ← List.map_dropLast, hP₀_mem, hP₀_mem,
      GateSystem.E, mem_reentrySet]
  have hP_mem : ∀ u : List (Fin prof.alphabetSize), u.map Fin.val ∈ P_words ↔ u ∈ sys.P := by
    intro u
    rw [hP_words_iff_raw]
    simp only [P_raw, GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
      List.mem_append, List.mem_flatMap, hP₀_mem]
    constructor
    · rintro (huP₀ | ⟨e, heE, huext⟩)
      · exact Or.inl huP₀
      · right
        have he_fin : (e.map prof.toFin).map Fin.val = e :=
          list_all_lt_of_toFin_image prof e (hE_words_lt_alpha e heE)
        have heE' : e.map prof.toFin ∈ sys.E := (hE_mem _).mp (by rw [he_fin]; exact heE)
        have hext := map_finVal_extWordsFrom prof (e.map prof.toFin)
        rw [he_fin] at hext
        rw [← hext, List.mem_map] at huext
        rcases huext with ⟨v, hv, hvu⟩
        have : u = v := List.map_injective_iff.mpr Fin.val_injective hvu.symm
        exact ⟨e.map prof.toFin, heE', this ▸ hv⟩
    · rintro (huP₀ | ⟨e, heE, huext⟩)
      · exact Or.inl huP₀
      · right
        refine ⟨e.map Fin.val, (hE_mem e).mpr heE, ?_⟩
        rw [← map_finVal_extWordsFrom prof e]
        exact List.mem_map.mpr ⟨u, huext, rfl⟩
  have htrieP_mem : ∀ x, trieP.mem x = true ↔ x ∈ P_words := fun x => by
    rw [htrieP_def]
    exact WordTrie.mem_ofList P_words x
  have hPm_mem : ∀ u : List (Fin prof.alphabetSize),
      u.map Fin.val ∈ Pminus_words ↔ u ∈ reentrySet sys.P := by
    intro u
    have hne_iff : (u.map Fin.val).isEmpty = false ↔ u ≠ [] := by
      cases u <;> simp
    rw [hPm_def, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', hne_iff,
      bool_not_eq_true_iff_not, htrieP_mem, ← List.map_dropLast, hP_mem, hP_mem,
      mem_reentrySet]
  have hPm_sub : ∀ u ∈ Pminus_words,
      ∃ u' : List (Fin prof.alphabetSize), u'.map Fin.val = u := fun u hu =>
    ⟨u.map prof.toFin, list_all_lt_of_toFin_image prof u (hPm_words_lt_alpha u hu)⟩
  have hQ_sub : ∀ v ∈ Q_words,
      ∃ v' : List (Fin prof.alphabetSize), v'.map Fin.val = v := fun v hv =>
    ⟨v.map prof.toFin, list_all_lt_of_toFin_image prof v (hQ_words_lt_alpha v hv)⟩
  have hP_nd : P_words.Nodup := nodup_of_isStrictlySortedByCode P_words hP_sort
  have hQ_nd : Q_words.Nodup := nodup_of_isStrictlySortedByCode Q_words hQ_sort
  have hPm_nd : Pminus_words.Nodup := by
    rw [hPm_def]
    exact hP_nd.filter _
  have hD_sub : ∀ w ∈ sys.D, w.map Fin.val ∈ D_raw := by
    intro w hw
    rw [hD_def]
    simp only [GateSystem.D, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, List.mem_toFinset, List.mem_flatMap] at hw
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.mem_map]
    rcases hw with (hquad | ⟨x, hx, rfl⟩) | ⟨g, hg, hwg⟩
    · rcases hquad with rfl | rfl | rfl | rfl
      · left; left; left; simp [sys, ProfileSpec.toGateSystem, prof.toFin_val hp0]
      · left; left; right; left; simp [sys, ProfileSpec.toGateSystem, prof.toFin_val hq1]
      · left; left; right; right; left
        simp [sys, ProfileSpec.toGateSystem, prof.toFin_val hp0, prof.toFin_val hq1]
      · left; left; right; right; right
        simp [sys, ProfileSpec.toGateSystem, prof.toFin_val hp0, prof.toFin_val hq1]
    · left; right
      simp only [sys, ProfileSpec.toGateSystem, List.mem_toFinset,
        List.mem_map, List.mem_cons, List.mem_range] at hx
      rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rcases ha with rfl | ⟨k, hk, rfl⟩
        · exact ⟨[0], Or.inl (by simp [v1Words]), by simp [prof.toFin_val hp0]⟩
        · exact ⟨[2 + k], Or.inl (by simp [v1Words, hk]), by simp [prof.toFin_val (hpv_lt k hk)]⟩
      · rcases ha with rfl | ⟨k, hk, rfl⟩
        · exact ⟨[1], Or.inr (by simp [v0Words]), by simp [prof.toFin_val hq1]⟩
        · exact ⟨[2 + prof.pClassCount + k], Or.inr (by simp [v0Words, hk]),
            by simp [prof.toFin_val (hqv_lt k hk)]⟩
    · right
      simp only [sys, ProfileSpec.toGateSystem, List.mem_map] at hg
      rcases hg with ⟨p, hp, rfl⟩
      have hm := map_finVal_gate_word prof hp
      rw [List.mem_flatMap]
      refine ⟨prof.gateSpecNat p.1 p.2,
        by simp only [sysNat, ProfileSpec.toGateSystemNat, List.mem_map]; exact ⟨p, hp, rfl⟩, ?_⟩
      rw [← hm.2.2.2.2]
      exact List.mem_map.mpr ⟨w, hwg, rfl⟩
  have hcrit_mem : ∀ w : List (Fin prof.alphabetSize),
      ((w ∈ sys.Q ∧ w ≠ []) ∨ (∃ u ∈ reentrySet sys.P, ∃ q ∈ sys.Q, u ++ q = w) ∨
        IsCollision sys.P sys.Q w) →
      w.map Fin.val ∈ W_words :=
    checkProfile_crit_mem sys.P sys.Q Q_words P_words Pminus_words W_words D_raw trieP
      hW_words_iff_raw hQ_mem hP_mem htrieP_mem hPm_mem
  have hcoeff_eval : ∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w =
        (countBQ trieP trieQrev (w.map Fin.val) : ℤ) - (trieN.lookup (w.map Fin.val) : ℤ) := by
    intro w
    rw [additiveSeries_eq_bqSeries_sub_negSeries sys.mem_P_nil,
      ReutenauerFactorization.sub_coeff,
      htrieP_def, htrieQrev_def, htrieN_def,
      ← countBQ_eq_bqSeries hP_mem hQ_mem w,
      ← buildNegTrie_lookup_eq_negSeries sys.mem_Q_nil hPm_nd hQ_nd hPm_mem hQ_mem hPm_sub hQ_sub w]
  have hreentry_eq : reentrySet sys.P = sys.E := sys.reentrySet_P_eq_E hsys_valid
  have hchar : ∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1 := by
    refine additiveSeries_char_of_local_checks sys.mem_P_nil sys.mem_Q_nil fun w hw => ?_
    have hwW := hcrit_mem w hw
    have hok_w := hW_ok (w.map Fin.val) hwW
    rw [hcoeff_eval w]
    rcases hok_w with h0 | h1 <;> [left; right] <;> omega
  have hnil : (additiveSeries sys.P sys.Q).coeff [] = 0 :=
    additiveSeries_coeff_nil sys.mem_P_nil sys.mem_Q_nil
  have hD_eq : ∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1 := by
    intro w hw
    have hok_w := hD_ok (w.map Fin.val) (hD_sub w hw)
    rw [hcoeff_eval w]
    omega
  have hlen : ∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61 :=
    fun w hw => sys.additiveSeries_length_le_61 hsys_valid hw
  exact ⟨hsys_valid, hreentry_eq, hchar, hnil, hD_eq, hlen, additiveSeries_isPoly sys.P sys.Q⟩

/-- **Soundness of `checkProfile`**: if `checkProfile prof = true`, then for
`sys := prof.toGateSystem`:
1. `sys.Valid` holds,
2. `reentrySet sys.P = sys.E` (`P⁻ = E`),
3. every coefficient of `C = 1 + P(A - 1)Q` lies in `{0, 1}` and `C [] = 0`,
4. `C` equals `1` on every required dictionary word in `sys.D`,
5. every word in `supp(C)` has length `≤ 61`, and `C` is a polynomial. -/
theorem checkProfile_sound (prof : ProfileSpec) (hok : checkProfile prof = true) :
    let sys := prof.toGateSystem
    sys.Valid ∧
    reentrySet sys.P = sys.E ∧
    (∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
    (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
    (additiveSeries sys.P sys.Q).IsPoly := by
  have hpre : prof.alphabetSize ≤ 31 ∧ prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = true := by
    unfold checkProfile at hok
    by_cases h1 : prof.alphabetSize > 31
    · rw [ite_eq_left h1] at hok; simp at hok
    · rw [ite_eq_right h1] at hok
      by_cases h2 : (!prof.gates.all fun g => validRowBool g.b₁ g.b₂ g.b₃) = true
      · rw [ite_eq_left h2] at hok; simp at hok
      · exact ⟨Nat.le_of_not_lt h1, by simpa using h2⟩
  have hbody : checkProfileBody prof = true := by
    unfold checkProfile at hok
    rw [ite_eq_right (Nat.not_lt.mpr hpre.1), ite_eq_right (by simp [hpre.2])] at hok
    exact hok
  exact checkProfileBody_sound_aux prof hpre.1 hpre.2
    _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hbody

/-! ### Profile enumeration (`1` 0-gate, `18` 1-gate, `1552` 2-gate) and smoke tests -/

/-- Restricted growth strings enumerating partitions of `n` labeled positions. -/
def rgsPartitions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    (rgsPartitions n).flatMap fun pref =>
      let mx := pref.foldl max 0
      let bound := if pref.isEmpty then 1 else mx + 2
      (List.range bound).map fun lbl => pref ++ [lbl]

/-- The 6 valid NAE rows in the exact order `{4, 21, 38, 93, 110, 127}` of
`check_local_constant_length.py`. -/
def validNAERows : List (Bool × Bool × Bool) :=
  [ (false, false, false),
    (true,  false, true),
    (true,  true,  false),
    (false, false, true),
    (false, true,  false),
    (true,  true,  true) ]

def assignRowSlots (r : Bool × Bool × Bool) (ls rs : List ℕ) :
    GateProfile × List ℕ × List ℕ :=
  let (v₁, ls, rs) := match r.1, ls, rs with
    | true, l :: ls', _ => (l, ls', rs)
    | false, _, r' :: rs' => (r', ls, rs')
    | _, _, _ => (0, ls, rs)
  let (v₂, ls, rs) := match r.2.1, ls, rs with
    | true, l :: ls', _ => (l, ls', rs)
    | false, _, r' :: rs' => (r', ls, rs')
    | _, _, _ => (0, ls, rs)
  let (v₃, ls, rs) := match r.2.2, ls, rs with
    | true, l :: ls', _ => (l, ls', rs)
    | false, _, r' :: rs' => (r', ls, rs')
    | _, _, _ => (0, ls, rs)
  ({ b₁ := r.1, b₂ := r.2.1, b₃ := r.2.2, v₁, v₂, v₃ }, ls, rs)

def assignAllSlots : List (Bool × Bool × Bool) → List ℕ → List ℕ → List GateProfile
  | [], _, _ => []
  | r :: rest, ls, rs =>
    let (gp, ls', rs') := assignRowSlots r ls rs
    gp :: assignAllSlots rest ls' rs'

def profilesForRowList (rows : List (Bool × Bool × Bool)) : List ProfileSpec :=
  let pCnt := rows.foldl (fun acc r =>
    acc + (if r.1 then 1 else 0) + (if r.2.1 then 1 else 0) + (if r.2.2 then 1 else 0)) 0
  let qCnt := 3 * rows.length - pCnt
  (rgsPartitions pCnt).flatMap fun ls =>
    (rgsPartitions qCnt).map fun rs =>
      ⟨assignAllSlots rows ls rs⟩

def rowListsOfCount : ℕ → List (List (Bool × Bool × Bool))
  | 0 => [[]]
  | n + 1 => validNAERows.flatMap fun r => (rowListsOfCount n).map (r :: ·)

/-- Enumerate all equality profiles for `n` gates (`1` for `0`, `18` for `1`, `1,552` for `2`). -/
def profilesOfCount (n : ℕ) : List ProfileSpec :=
  (rowListsOfCount n).flatMap profilesForRowList

theorem profilesOfCount_0_length : (profilesOfCount 0).length = 1 := by decide +kernel
theorem profilesOfCount_1_length : (profilesOfCount 1).length = 18 := by decide +kernel
theorem profilesOfCount_2_length : (profilesOfCount 2).length = 1552 := by decide +kernel

/-- Pure `decide +kernel` smoke test on all `1 + 18 = 19` profiles of `0` and `1` gates. -/
theorem smokeTest_0_1_ok :
    (profilesOfCount 0 ++ profilesOfCount 1).all checkProfile = true := by
  decide +kernel

end KernelTrieVerifier

end ComplexityFMCInclusion
