module

public import DecidingAbstractFreeness.FreeAlgBasics
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreeness

/-! ### 1. Marker-Degree & Tape-Length Gradings -/

section Grading
open scoped Classical Matrix

def inrCount {α β : Type*} : List (α ⊕ β) → ℕ
  | [] => 0
  | Sum.inl _ :: w => inrCount w
  | Sum.inr _ :: w => inrCount w + 1

def inlCount {α β : Type*} : List (α ⊕ β) → ℕ
  | [] => 0
  | Sum.inl _ :: w => inlCount w + 1
  | Sum.inr _ :: w => inlCount w

@[simp]
lemma inrCount_nil {α β : Type*} : inrCount ([] : List (α ⊕ β)) = 0 := rfl

@[simp]
lemma inrCount_inl {α β : Type*} (a : α) (w : List (α ⊕ β)) :
    inrCount (Sum.inl a :: w) = inrCount w := rfl

@[simp]
lemma inrCount_inr {α β : Type*} (b : β) (w : List (α ⊕ β)) :
    inrCount (Sum.inr b :: w) = inrCount w + 1 := rfl

@[simp]
lemma inlCount_nil {α β : Type*} : inlCount ([] : List (α ⊕ β)) = 0 := rfl

@[simp]
lemma inlCount_inl {α β : Type*} (a : α) (w : List (α ⊕ β)) :
    inlCount (Sum.inl a :: w) = inlCount w + 1 := rfl

@[simp]
lemma inlCount_inr {α β : Type*} (b : β) (w : List (α ⊕ β)) :
    inlCount (Sum.inr b :: w) = inlCount w := rfl

lemma inrCount_append {α β : Type*} (u v : List (α ⊕ β)) :
    inrCount (u ++ v) = inrCount u + inrCount v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [ih]
    omega

lemma inlCount_append {α β : Type*} (u v : List (α ⊕ β)) :
    inlCount (u ++ v) = inlCount u + inlCount v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [ih]
    omega

lemma inrCount_add_inlCount {α β : Type*} (w : List (α ⊕ β)) :
    inrCount w + inlCount w = w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp <;> omega

lemma inrCount_le_length {α β : Type*} (w : List (α ⊕ β)) :
    inrCount w ≤ w.length := by
  have := inrCount_add_inlCount w
  omega

lemma inlCount_le_length {α β : Type*} (w : List (α ⊕ β)) :
    inlCount w ≤ w.length := by
  have := inrCount_add_inlCount w
  omega

@[simp]
lemma inrCount_map_inl {α β : Type*} (u : List α) :
    inrCount (u.map Sum.inl : List (α ⊕ β)) = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

@[simp]
lemma inlCount_map_inl {α β : Type*} (u : List α) :
    inlCount (u.map Sum.inl : List (α ⊕ β)) = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

def markerDegA {Alph RuleIdx : Type*} {r : ℕ}
    (w : List (Alph ⊕ (RuleIdx × Fin r))) : ℕ :=
  inrCount w

def markerDegB {Alph Z : Type*} {r : ℕ}
    (w : List (Alph ⊕ (Z × Fin r))) : ℕ :=
  inrCount w

def tapeLenA {Alph RuleIdx : Type*} {r : ℕ}
    (w : List (Alph ⊕ (RuleIdx × Fin r))) : ℕ :=
  inlCount w

def tapeLenB {Alph Z : Type*} {r : ℕ}
    (w : List (Alph ⊕ (Z × Fin r))) : ℕ :=
  inlCount w

noncomputable def gradeProj {K X : Type*} [CommSemiring K] (deg : List X → ℕ) (k : ℕ) :
    FreeAlgebra K X →ₗ[K] FreeAlgebra K X :=
  (FreeAlgebra.basisFreeMonoid K X).constr K (fun w : FreeMonoid X =>
    if deg (FreeMonoid.toList w) = k then evalWord (FreeMonoid.toList w) else 0)

lemma gradeProj_evalWord {K X : Type*} [CommSemiring K] (deg : List X → ℕ) (k : ℕ)
    (w : List X) :
    gradeProj (K := K) deg k (evalWord w) = if deg w = k then evalWord w else 0 := by
  have hb : evalWord (K := K) w = FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList w) := by
    apply toMA.injective
    rw [toMA_evalWord]
    simp [FreeAlgebra.basisFreeMonoid]
  rw [hb, gradeProj, Module.Basis.constr_basis]
  simp [hb]

lemma coeff_gradeProj {K X : Type*} [CommSemiring K] (deg : List X → ℕ) (k : ℕ)
    (u : List X) (f : FreeAlgebra K X) :
    coeff u (gradeProj deg k f) = if deg u = k then coeff u f else 0 := by
  conv_lhs => rw [← sum_coeff_evalWord f]
  rw [map_sum]
  simp_rw [map_smul, gradeProj_evalWord, coeff_sum, coeff_smul]
  conv_rhs => rw [← sum_coeff_evalWord f, coeff_sum]
  by_cases hu : deg u = k
  · rw [ite_eq_left hu]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hwu : FreeMonoid.toList w = u
    · rw [hwu, ite_eq_left hu, coeff_smul, coeff_evalWord, ite_eq_left rfl]
    · split_ifs with hw
      · rw [coeff_smul, coeff_evalWord, ite_eq_right hwu]
      · simp [coeff_smul, coeff_evalWord, hwu, coeff_zero]
  · rw [ite_eq_right hu]
    apply Finset.sum_eq_zero
    intro w _
    split_ifs with hw
    · rw [coeff_evalWord, ite_eq_right (fun (heq : FreeMonoid.toList w = u) => hu (heq ▸ hw)), mul_zero]
    · simp [coeff_zero]

lemma homogPart_eq_gradeProj {K X : Type*} [CommSemiring K] (d : ℕ) (f : FreeAlgebra K X) :
    homogPart d f = gradeProj List.length d f := by
  apply ext_coeff
  intro u
  rw [coeff_homogPart, coeff_gradeProj]

lemma gradeProj_eq_self_of_forall {K X : Type*} [CommSemiring K] {deg : List X → ℕ} {k : ℕ}
    {f : FreeAlgebra K X} (h : ∀ w : List X, coeff w f ≠ 0 → deg w = k) :
    gradeProj deg k f = f := by
  apply ext_coeff
  intro u
  rw [coeff_gradeProj]
  split_ifs with hu
  · rfl
  · by_contra hne
    exact hu (h u (Ne.symm hne))

lemma forall_of_gradeProj_eq_self {K X : Type*} [CommSemiring K] {deg : List X → ℕ} {k : ℕ}
    {f : FreeAlgebra K X} (h : gradeProj deg k f = f) :
    ∀ w : List X, coeff w f ≠ 0 → deg w = k := by
  intro w hw
  by_contra hne
  have := congrArg (coeff w) h
  rw [coeff_gradeProj, ite_eq_right hne] at this
  exact hw this.symm

lemma gradeProj_idem {K X : Type*} [CommSemiring K] (deg : List X → ℕ) (k : ℕ)
    (f : FreeAlgebra K X) :
    gradeProj deg k (gradeProj deg k f) = gradeProj deg k f := by
  apply ext_coeff
  intro u
  simp only [coeff_gradeProj]
  split_ifs <;> simp

lemma gradeProj_gradeProj_ne {K X : Type*} [CommSemiring K] (deg : List X → ℕ)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) (f : FreeAlgebra K X) :
    gradeProj deg k₁ (gradeProj deg k₂ f) = 0 := by
  apply ext_coeff
  intro u
  rw [coeff_gradeProj, coeff_gradeProj, coeff_zero]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · rfl
  · rfl

lemma sum_gradeProj {K X : Type*} [CommSemiring K] {deg : List X → ℕ}
    (hdeg : ∀ w : List X, deg w ≤ w.length) (f : FreeAlgebra K X) :
    ∑ k ∈ Finset.range (polyDeg f + 1), gradeProj deg k f = f := by
  apply ext_coeff
  intro u
  rw [coeff_sum]
  by_cases hu : u.length ≤ polyDeg f
  · have hmem : deg u ∈ Finset.range (polyDeg f + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((hdeg u).trans hu))
    rw [Finset.sum_eq_single (deg u)]
    · simp [coeff_gradeProj]
    · intro k _ hne
      simp [coeff_gradeProj, Ne.symm hne]
    · intro hnot
      exact absurd hmem hnot
  · have hgt : polyDeg f < u.length := Nat.lt_of_not_ge hu
    rw [coeff_eq_zero_of_polyDeg_lt hgt]
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_gradeProj]
    split_ifs
    · exact coeff_eq_zero_of_polyDeg_lt hgt
    · rfl

lemma gradeProj_mul_of_add {K X : Type*} [CommSemiring K] {deg : List X → ℕ}
    (hadd : ∀ u v : List X, deg (u ++ v) = deg u + deg v)
    {a b : ℕ} {f g : FreeAlgebra K X}
    (hf : gradeProj deg a f = f) (hg : gradeProj deg b g = g) :
    gradeProj deg (a + b) (f * g) = f * g := by
  apply gradeProj_eq_self_of_forall
  intro w hw
  rw [coeff_mul] at hw
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h1 := forall_of_gradeProj_eq_self hf (w.take i) (left_ne_zero_of_mul hi)
  have h2 := forall_of_gradeProj_eq_self hg (w.drop i) (right_ne_zero_of_mul hi)
  have hlen := congrArg deg (List.take_append_drop i w)
  rw [hadd, h1, h2] at hlen
  exact hlen.symm

lemma gradeProj_algHom {K X Y : Type*} [CommSemiring K]
    {degX : List X → ℕ} {degY : List Y → ℕ}
    (hX0 : degX [] = 0) (hXadd : ∀ u v : List X, degX (u ++ v) = degX u + degX v)
    (hY0 : degY [] = 0) (hYadd : ∀ u v : List Y, degY (u ++ v) = degY u + degY v)
    (φ : FreeAlgebra K X →ₐ[K] FreeAlgebra K Y)
    (hφ : ∀ x : X, gradeProj degY (degX [x]) (φ (FreeAlgebra.ι K x)) = φ (FreeAlgebra.ι K x))
    (k : ℕ) (f : FreeAlgebra K X) :
    gradeProj degY k (φ f) = φ (gradeProj degX k f) := by
  have hword : ∀ w : List X,
      gradeProj degY (degX w) (φ (evalWord w)) = φ (evalWord w) := by
    intro w
    induction w with
    | nil =>
      rw [evalWord_nil, map_one, hX0]
      apply gradeProj_eq_self_of_forall
      intro u hu
      rw [← evalWord_nil (K := K) (A := Y), coeff_evalWord] at hu
      split_ifs at hu with heq
      · subst heq; exact hY0
      · exact absurd rfl hu
    | cons x w ih =>
      rw [evalWord_cons, map_mul]
      have hx_eq : degX (x :: w) = degX [x] + degX w := by
        simpa using hXadd [x] w
      rw [hx_eq]
      exact gradeProj_mul_of_add hYadd (hφ x) ih
  conv_lhs => rw [← sum_coeff_evalWord f]
  conv_rhs => rw [← sum_coeff_evalWord f]
  simp_rw [map_sum, map_smul, gradeProj_evalWord]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  by_cases hw : degX (FreeMonoid.toList w) = k
  · rw [ite_eq_left hw, ← hw]
    exact hword (FreeMonoid.toList w)
  · rw [ite_eq_right hw, map_zero]
    rw [← hword (FreeMonoid.toList w)]
    exact gradeProj_gradeProj_ne degY (Ne.symm hw) _

noncomputable def markerPartA {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ} (k : ℕ) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) →ₗ[K] FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) :=
  gradeProj markerDegA k

noncomputable def markerPartB {K Alph Z : Type*} [CommSemiring K] {r : ℕ} (k : ℕ) :
    FreeAlgebra K (Alph ⊕ (Z × Fin r)) →ₗ[K] FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
  gradeProj markerDegB k

noncomputable def tapePartA {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ} (k : ℕ) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) →ₗ[K] FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) :=
  gradeProj tapeLenA k

noncomputable def tapePartB {K Alph Z : Type*} [CommSemiring K] {r : ℕ} (k : ℕ) :
    FreeAlgebra K (Alph ⊕ (Z × Fin r)) →ₗ[K] FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
  gradeProj tapeLenB k

lemma markerPartA_mul_of_add {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) {f g : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))}
    (hf : markerPartA k₁ f = f) (hg : markerPartA k₂ g = g) :
    markerPartA k (f * g) = f * g := by
  subst hk
  exact gradeProj_mul_of_add inrCount_append hf hg

lemma markerPartB_mul_of_add {K Alph Z : Type*} [CommSemiring K] {r : ℕ}
    {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) {f g : FreeAlgebra K (Alph ⊕ (Z × Fin r))}
    (hf : markerPartB k₁ f = f) (hg : markerPartB k₂ g = g) :
    markerPartB k (f * g) = f * g := by
  subst hk
  exact gradeProj_mul_of_add inrCount_append hf hg

lemma markerPartB_diffPoly {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (ρ : RuleIdx) (j : Fin r) :
    markerPartB 1 (W.diffPoly ρ j) = W.diffPoly ρ j := by
  apply gradeProj_eq_self_of_forall
  intro w hw
  let patWord (pat : OneMarkerPattern Alph Z) (i : Fin r) : FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
    if pat.markerRight then
      FreeAlgebra.ι K (Sum.inl pat.tape) * FreeAlgebra.ι K (Sum.inr (pat.marker, i))
    else
      FreeAlgebra.ι K (Sum.inr (pat.marker, i)) * FreeAlgebra.ι K (Sum.inl pat.tape)
  have hpat : ∀ (pat : OneMarkerPattern Alph Z) (i : Fin r) (u : List (Alph ⊕ (Z × Fin r))),
      coeff u (patWord pat i) ≠ 0 → markerDegB u = 1 := by
    intro pat i u hu
    dsimp only [patWord] at hu
    split_ifs at hu
    · rw [← evalWord_singleton, ← evalWord_singleton, ← evalWord_append, coeff_evalWord] at hu
      split_ifs at hu with heq
      · subst heq; rfl
      · exact absurd rfl hu
    · rw [← evalWord_singleton, ← evalWord_singleton, ← evalWord_append, coeff_evalWord] at hu
      split_ifs at hu with heq
      · subst heq; rfl
      · exact absurd rfl hu
  change coeff w (patWord (W.lhs ρ) j - ∑ i : Fin r, (W.weight ρ i j) • patWord (W.rhs ρ) i) ≠ 0 at hw
  rw [coeff_sub] at hw
  by_cases h1 : coeff w (patWord (W.lhs ρ) j) = 0
  · rw [h1, zero_sub, neg_ne_zero, coeff_sum] at hw
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [coeff_smul] at hi
    exact hpat (W.rhs ρ) i w (right_ne_zero_of_mul hi)
  · exact hpat (W.lhs ρ) j w h1

lemma tapePartB_diffPoly {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (ρ : RuleIdx) (j : Fin r) :
    tapePartB 1 (W.diffPoly ρ j) = W.diffPoly ρ j := by
  apply gradeProj_eq_self_of_forall
  intro w hw
  let patWord (pat : OneMarkerPattern Alph Z) (i : Fin r) : FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
    if pat.markerRight then
      FreeAlgebra.ι K (Sum.inl pat.tape) * FreeAlgebra.ι K (Sum.inr (pat.marker, i))
    else
      FreeAlgebra.ι K (Sum.inr (pat.marker, i)) * FreeAlgebra.ι K (Sum.inl pat.tape)
  have hpat : ∀ (pat : OneMarkerPattern Alph Z) (i : Fin r) (u : List (Alph ⊕ (Z × Fin r))),
      coeff u (patWord pat i) ≠ 0 → tapeLenB u = 1 := by
    intro pat i u hu
    dsimp only [patWord] at hu
    split_ifs at hu
    · rw [← evalWord_singleton, ← evalWord_singleton, ← evalWord_append, coeff_evalWord] at hu
      split_ifs at hu with heq
      · subst heq; rfl
      · exact absurd rfl hu
    · rw [← evalWord_singleton, ← evalWord_singleton, ← evalWord_append, coeff_evalWord] at hu
      split_ifs at hu with heq
      · subst heq; rfl
      · exact absurd rfl hu
  change coeff w (patWord (W.lhs ρ) j - ∑ i : Fin r, (W.weight ρ i j) • patWord (W.rhs ρ) i) ≠ 0 at hw
  rw [coeff_sub] at hw
  by_cases h1 : coeff w (patWord (W.lhs ρ) j) = 0
  · rw [h1, zero_sub, neg_ne_zero, coeff_sum] at hw
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [coeff_smul] at hi
    exact hpat (W.rhs ρ) i w (right_ne_zero_of_mul hi)
  · exact hpat (W.lhs ρ) j w h1

lemma markerPartB_evalHom {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k : ℕ)
    (x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :
    markerPartB k (W.evalHom x) = W.evalHom (markerPartA k x) := by
  refine gradeProj_algHom (degX := markerDegA) (degY := markerDegB)
    rfl inrCount_append rfl inrCount_append W.evalHom (fun g => ?_) k x
  cases g with
  | inl a =>
    simp only [markerDegA, inrCount_inl, inrCount_nil, WeightedRewriteSystem.evalHom,
      FreeAlgebra.lift_ι_apply]
    change markerPartB 0 (FreeAlgebra.ι K (Sum.inl a)) = FreeAlgebra.ι K (Sum.inl a)
    apply gradeProj_eq_self_of_forall
    intro w hw
    rw [coeff_ι] at hw
    split_ifs at hw with heq
    · subst heq; rfl
    · exact absurd rfl hw
  | inr p =>
    simp only [markerDegA, inrCount_inr, inrCount_nil, Nat.zero_add,
      WeightedRewriteSystem.evalHom, FreeAlgebra.lift_ι_apply]
    exact markerPartB_diffPoly W p.1 p.2

lemma tapePartB_evalHom {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (k : ℕ)
    (x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :
    tapePartB k (W.evalHom x) = W.evalHom (homogPart k x) := by
  rw [homogPart_eq_gradeProj]
  refine gradeProj_algHom (degX := List.length) (degY := tapeLenB)
    rfl (fun u v => List.length_append) rfl inlCount_append W.evalHom (fun g => ?_) k x
  cases g with
  | inl a =>
    simp only [List.length_singleton, WeightedRewriteSystem.evalHom, FreeAlgebra.lift_ι_apply]
    change tapePartB 1 (FreeAlgebra.ι K (Sum.inl a)) = FreeAlgebra.ι K (Sum.inl a)
    apply gradeProj_eq_self_of_forall
    intro w hw
    rw [coeff_ι] at hw
    split_ifs at hw with heq
    · subst heq; rfl
    · exact absurd rfl hw
  | inr p =>
    simp only [List.length_singleton, WeightedRewriteSystem.evalHom, FreeAlgebra.lift_ι_apply]
    exact tapePartB_diffPoly W p.1 p.2

lemma evalHom_eq_zero_iff_forall_markerPartA {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :
    W.evalHom x = 0 ↔ ∀ k : ℕ, W.evalHom (markerPartA k x) = 0 := by
  constructor
  · intro hx k
    rw [← markerPartB_evalHom, hx, map_zero]
  · intro h
    rw [← sum_gradeProj (deg := markerDegA) inrCount_le_length x, map_sum]
    exact Finset.sum_eq_zero fun k _ => h k

noncomputable def oneMarkerSubA (K Alph RuleIdx : Type*) [CommSemiring K] (r : ℕ) :
    Submodule K (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :=
  LinearMap.range (markerPartA 1)

lemma mem_oneMarkerSubA_iff {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :
    x ∈ oneMarkerSubA K Alph RuleIdx r ↔ markerPartA 1 x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact gradeProj_idem markerDegA 1 y
  · intro hx
    exact ⟨x, hx⟩

noncomputable def oneMarkerKer {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    Submodule K (FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :=
  LinearMap.ker W.evalHom.toLinearMap ⊓ oneMarkerSubA K Alph RuleIdx r

lemma mem_oneMarkerKer_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))) :
    x ∈ oneMarkerKer W ↔ markerPartA 1 x = x ∧ W.evalHom x = 0 := by
  simp only [oneMarkerKer, Submodule.mem_inf, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
    mem_oneMarkerSubA_iff, and_comm]

end Grading

/-! ### 2. Tape Embeddings & Full Kernel Generation by `markerDeg = 1` -/

section KernelGeneration
open scoped Classical

noncomputable def embedTapeA {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ} :
    FreeAlgebra K Alph →ₐ[K] FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) :=
  FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (Sum.inl a))

noncomputable def embedTapeB {K Alph Z : Type*} [CommSemiring K] {r : ℕ} :
    FreeAlgebra K Alph →ₐ[K] FreeAlgebra K (Alph ⊕ (Z × Fin r)) :=
  FreeAlgebra.lift K (fun a => FreeAlgebra.ι K (Sum.inl a))

lemma embedTapeA_evalWord {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ} (w : List Alph) :
    embedTapeA (K := K) (RuleIdx := RuleIdx) (r := r) (evalWord w) =
      evalWord (w.map Sum.inl) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons a w ih =>
    simp only [evalWord_cons, List.map_cons, map_mul]
    rw [ih]
    simp [embedTapeA]

lemma embedTapeB_evalWord {K Alph Z : Type*} [CommSemiring K] {r : ℕ} (w : List Alph) :
    embedTapeB (K := K) (Z := Z) (r := r) (evalWord w) =
      evalWord (w.map Sum.inl) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons a w ih =>
    simp only [evalWord_cons, List.map_cons, map_mul]
    rw [ih]
    simp [embedTapeB]

lemma evalHom_embedTapeA {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (s : FreeAlgebra K Alph) :
    W.evalHom (embedTapeA s) = embedTapeB s := by
  induction s using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 a => simp [embedTapeA, embedTapeB, WeightedRewriteSystem.evalHom]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

lemma embedTapeB_injective {K Alph Z : Type*} [CommSemiring K] {r : ℕ} :
    Function.Injective (embedTapeB (K := K) (Alph := Alph) (Z := Z) (r := r)) := by
  let proj : FreeAlgebra K (Alph ⊕ (Z × Fin r)) →ₐ[K] FreeAlgebra K Alph :=
    FreeAlgebra.lift K (fun x => match x with | Sum.inl a => FreeAlgebra.ι K a | Sum.inr _ => 0)
  have hleft : Function.LeftInverse proj embedTapeB := by
    intro s
    induction s using FreeAlgebra.induction with
    | grade0 c => simp
    | grade1 a => simp [proj, embedTapeB]
    | mul x y ihx ihy => simp [map_mul, ihx, ihy]
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  exact hleft.injective

lemma markerPartA_embedTapeA {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (s : FreeAlgebra K Alph) :
    markerPartA (RuleIdx := RuleIdx) (r := r) 0 (embedTapeA s) = embedTapeA s := by
  apply gradeProj_eq_self_of_forall
  intro w hw
  rw [← sum_coeff_evalWord s, map_sum, coeff_sum] at hw
  obtain ⟨u, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [map_smul, embedTapeA_evalWord, coeff_smul, coeff_evalWord] at hne
  split_ifs at hne with heq
  · subst heq; simp [markerDegA]
  · simp at hne

lemma markerPartB_embedTapeB {K Alph Z : Type*} [CommSemiring K] {r : ℕ}
    (s : FreeAlgebra K Alph) :
    markerPartB (Z := Z) (r := r) 0 (embedTapeB s) = embedTapeB s := by
  apply gradeProj_eq_self_of_forall
  intro w hw
  rw [← sum_coeff_evalWord s, map_sum, coeff_sum] at hw
  obtain ⟨u, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [map_smul, embedTapeB_evalWord, coeff_smul, coeff_evalWord] at hne
  split_ifs at hne with heq
  · subst heq; simp [markerDegB]
  · simp at hne

lemma exists_embedTapeA_of_markerPartA_zero {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    {x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))}
    (hx : markerPartA 0 x = x) :
    ∃ s : FreeAlgebra K Alph, embedTapeA s = x := by
  have hword : ∀ w : List (Alph ⊕ (RuleIdx × Fin r)),
      inrCount w = 0 → ∃ u : List Alph, w = u.map Sum.inl := by
    intro w hw
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons a w ih =>
      cases a with
      | inl a =>
        obtain ⟨u, hu⟩ := ih hw
        exact ⟨a :: u, by simp [hu]⟩
      | inr b =>
        simp at hw
  let s : FreeAlgebra K Alph :=
    ∑ w ∈ (toMA x).coeff.support,
      (toMA x).coeff w •
        evalWord ((FreeMonoid.toList w).filterMap (fun a => match a with | Sum.inl c => some c | Sum.inr _ => none))
  refine ⟨s, ?_⟩
  conv_rhs => rw [← sum_coeff_evalWord x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_smul, embedTapeA_evalWord]
  congr 1
  have hdeg0 : inrCount (FreeMonoid.toList w) = 0 :=
    forall_of_gradeProj_eq_self hx (FreeMonoid.toList w)
      (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
  obtain ⟨u, hu⟩ := hword (FreeMonoid.toList w) hdeg0
  rw [hu]
  congr 1
  induction u with
  | nil => rfl
  | cons a u ih => simp

lemma coeff_append_singleton_mul_ι {K X : Type*} [CommSemiring K] (w : List X) (x y : X)
    (f : FreeAlgebra K X) :
    coeff (w ++ [x]) (f * FreeAlgebra.ι K y) = if y = x then coeff w f else 0 := by
  rw [coeff_mul]
  have hlen : (w ++ [x]).length = w.length + 1 := by simp
  rw [Finset.sum_eq_single w.length]
  · have ht : (w ++ [x]).take w.length = w := List.take_left
    have hd : (w ++ [x]).drop w.length = [x] := List.drop_left
    rw [ht, hd, coeff_ι]
    by_cases hxy : y = x
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  · intro i hi hne
    have hi_le : i ≤ (w ++ [x]).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdrop_len : ((w ++ [x]).drop i).length = w.length + 1 - i := by
      rw [List.length_drop, hlen]
    rw [coeff_ι]
    split_ifs with hdrop
    · exfalso
      have := congrArg List.length hdrop
      rw [hdrop_len, List.length_singleton] at this
      omega
    · rw [mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range, hlen]
    omega

noncomputable def stripLast {K A : Type*} [CommSemiring K] (a : A) :
    FreeAlgebra K A →ₗ[K] FreeAlgebra K A :=
  (FreeAlgebra.basisFreeMonoid K A).constr K (fun w : FreeMonoid A =>
    let l := FreeMonoid.toList w
    if l.getLast? = some a then evalWord l.dropLast else 0)

lemma stripLast_evalWord {K A : Type*} [CommSemiring K] (a : A) (w : List A) :
    stripLast (K := K) a (evalWord w) =
      if w.getLast? = some a then evalWord w.dropLast else 0 := by
  have hb : evalWord (K := K) w = FreeAlgebra.basisFreeMonoid K A (FreeMonoid.ofList w) := by
    apply toMA.injective
    rw [toMA_evalWord]
    simp [FreeAlgebra.basisFreeMonoid]
  rw [hb, stripLast, Module.Basis.constr_basis]

lemma coeff_stripLast {K A : Type*} [CommSemiring K] (a : A) (u : List A) (f : FreeAlgebra K A) :
    coeff u (stripLast a f) = coeff (u ++ [a]) f := by
  conv_lhs => rw [← sum_coeff_evalWord f]
  rw [map_sum]
  simp_rw [map_smul, stripLast_evalWord, coeff_sum, coeff_smul]
  conv_rhs => rw [← sum_coeff_evalWord f, coeff_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [coeff_smul, coeff_evalWord]
  by_cases hlast : (FreeMonoid.toList w).getLast? = some a
  · rw [ite_eq_left hlast, coeff_evalWord]
    have hne : FreeMonoid.toList w ≠ [] := by
      intro h0
      simp [h0] at hlast
    have hrec : (FreeMonoid.toList w).dropLast ++ [a] = FreeMonoid.toList w := by
      have hlast' : (FreeMonoid.toList w).getLast hne = a := by
        rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne]
        exact hlast
      rw [← hlast']
      exact List.dropLast_append_getLast hne
    have hiff : (FreeMonoid.toList w).dropLast = u ↔ FreeMonoid.toList w = u ++ [a] := by
      constructor
      · intro h; rw [← hrec, h]
      · intro h
        have := congrArg List.dropLast h
        simpa using this
    by_cases hu : (FreeMonoid.toList w).dropLast = u
    · rw [ite_eq_left hu, ite_eq_left (hiff.mp hu)]
    · rw [ite_eq_right hu, ite_eq_right (mt hiff.mpr hu)]
  · rw [ite_eq_right hlast, coeff_zero, mul_zero, ite_eq_right, mul_zero]
    intro h
    apply hlast
    rw [h]
    simp

lemma polyDeg_stripLast_le {K A : Type*} [CommSemiring K] (a : A) {f : FreeAlgebra K A} {N : ℕ}
    (hf : polyDeg f ≤ N + 1) : polyDeg (stripLast a f) ≤ N := by
  rw [polyDeg_le_iff]
  intro u hu
  rw [coeff_stripLast]
  apply coeff_eq_zero_of_polyDeg_lt
  simp only [List.length_append, List.length_singleton]
  omega

lemma eq_coeff_nil_add_sum_stripLast {K A : Type*} [CommSemiring K] [Fintype A]
    (f : FreeAlgebra K A) :
    f = algebraMap K (FreeAlgebra K A) (coeff [] f) +
      ∑ a : A, stripLast a f * FreeAlgebra.ι K a := by
  apply ext_coeff
  intro w
  rw [coeff_add, coeff_algebraMap, coeff_sum]
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : ∑ a : A, coeff [] (stripLast a f * FreeAlgebra.ι K a) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [coeff_mul]
      simp [coeff_ι]
    rw [h0, ite_eq_left rfl, add_zero]
  | append_singleton u b =>
    simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single b]
    · rw [coeff_append_singleton_mul_ι, ite_eq_left rfl, coeff_stripLast]
    · intro a _ hne
      rw [coeff_append_singleton_mul_ι, ite_eq_right hne]
    · intro hnot
      exact absurd (Finset.mem_univ b) hnot

def splitFirstInr {α β : Type*} : List (α ⊕ β) → Option (List α × β × List (α ⊕ β))
  | [] => none
  | Sum.inl a :: w => (splitFirstInr w).map fun (u, b, r) => (a :: u, b, r)
  | Sum.inr b :: w => some ([], b, w)

lemma splitFirstInr_eq_some_iff {α β : Type*} (w : List (α ⊕ β))
    (u : List α) (b : β) (r : List (α ⊕ β)) :
    splitFirstInr w = some (u, b, r) ↔ w = u.map Sum.inl ++ [Sum.inr b] ++ r := by
  induction w generalizing u with
  | nil =>
    simp [splitFirstInr]
  | cons x w ih =>
    cases x with
    | inl a =>
      simp only [splitFirstInr, Option.map_eq_some_iff]
      constructor
      · rintro ⟨⟨u', b', r'⟩, h1, h2⟩
        cases h2
        rw [(ih u').mp h1]
        simp
      · intro hw
        cases u with
        | nil => simp at hw
        | cons a' u' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hw
          rcases hw with ⟨⟨rfl⟩, hw'⟩
          exact ⟨⟨u', b, r⟩, (ih u').mpr hw', rfl⟩
    | inr b' =>
      simp only [splitFirstInr, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        simp
      · intro hw
        cases u with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at hw
          exact ⟨rfl, Sum.inr.inj hw.1, hw.2⟩
        | cons a u' =>
          simp at hw

lemma splitFirstInr_ne_none_of_inrCount_pos {α β : Type*} {w : List (α ⊕ β)}
    (hw : 0 < inrCount w) : splitFirstInr w ≠ none := by
  induction w with
  | nil => simp at hw
  | cons x w ih =>
    cases x with
    | inl a =>
      simp only [inrCount_inl] at hw
      simp [splitFirstInr, ih hw]
    | inr b =>
      simp [splitFirstInr]

lemma inrCount_eq_of_splitFirstInr {α β : Type*} {w : List (α ⊕ β)} {u : List α} {b : β}
    {r : List (α ⊕ β)} (h : splitFirstInr w = some (u, b, r)) :
    inrCount w = inrCount r + 1 := by
  rw [(splitFirstInr_eq_some_iff w u b r).mp h, inrCount_append, inrCount_append,
    inrCount_map_inl, inrCount_inr, inrCount_nil]
  omega

private lemma coeff_mul_inr_evalWord {K α β : Type*} [CommSemiring K]
    {f : FreeAlgebra K (α ⊕ β)} (hf : gradeProj inrCount 1 f = f)
    {u : List (α ⊕ β)} (hu : inrCount u = 1) (b₀ b : β) (r₀ r : List (α ⊕ β)) :
    coeff (u ++ [Sum.inr b₀] ++ r₀) (f * (FreeAlgebra.ι K (Sum.inr b) * evalWord r)) =
      if b = b₀ ∧ r = r₀ then coeff u f else 0 := by
  rw [← evalWord_singleton, ← evalWord_append, coeff_mul]
  have hlen : (u ++ [Sum.inr b₀] ++ r₀).length = u.length + 1 + r₀.length := by
    simp; omega
  rw [Finset.sum_eq_single u.length]
  · have ht : (u ++ [Sum.inr b₀] ++ r₀).take u.length = u := by
      rw [List.append_assoc]
      exact List.take_left
    have hd : (u ++ [Sum.inr b₀] ++ r₀).drop u.length = [Sum.inr b₀] ++ r₀ := by
      rw [List.append_assoc]
      exact List.drop_left
    rw [ht, hd, coeff_evalWord]
    by_cases hbr : b = b₀ ∧ r = r₀
    · rcases hbr with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right hbr, ite_eq_right, mul_zero]
      intro heq
      apply hbr
      have h' : Sum.inr b :: r = Sum.inr b₀ :: r₀ := by simpa using heq
      exact ⟨Sum.inr.inj (List.cons.inj h').1, (List.cons.inj h').2⟩
  · intro i hi hne
    have hi_le : i ≤ (u ++ [Sum.inr b₀] ++ r₀).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : (u ++ [Sum.inr b₀] ++ r₀).take i = u.take i := by
        rw [List.append_assoc, List.take_append_of_le_length (le_of_lt hlt)]
      have hdrop : (u ++ [Sum.inr b₀] ++ r₀).drop i = u.drop i ++ ([Sum.inr b₀] ++ r₀) := by
        rw [List.append_assoc, List.drop_append_of_le_length (le_of_lt hlt)]
      cases hdi : u.drop i with
      | nil =>
        exfalso
        have := congrArg List.length hdi
        rw [List.length_drop, List.length_nil] at this
        omega
      | cons x xs =>
        cases x with
        | inl a =>
          rw [hdrop, hdi, coeff_evalWord, ite_eq_right, mul_zero]
          simp
        | inr b' =>
          have hzero : coeff ((u ++ [Sum.inr b₀] ++ r₀).take i) f = 0 := by
            by_contra hnz
            have hc := forall_of_gradeProj_eq_self hf _ hnz
            rw [htake] at hc
            have hsum := congrArg inrCount (List.take_append_drop i u)
            rw [inrCount_append, hdi, inrCount_inr, hc, hu] at hsum
            omega
          rw [hzero, zero_mul]
    · have hzero : coeff ((u ++ [Sum.inr b₀] ++ r₀).take i) f = 0 := by
        by_contra hnz
        have hc := forall_of_gradeProj_eq_self hf _ hnz
        have hi_ge : (u ++ [Sum.inr b₀]).length ≤ i := by simp; omega
        have hdrop_eq : (u ++ [Sum.inr b₀] ++ r₀).drop i =
            r₀.drop (i - (u.length + 1)) := by
          rw [List.drop_append, List.drop_eq_nil_of_le hi_ge, List.nil_append]
          simp
        have hsum := congrArg inrCount (List.take_append_drop (i - (u.length + 1)) r₀)
        have hc' : inrCount (u ++ [Sum.inr b₀] ++ r₀) =
            inrCount ((u ++ [Sum.inr b₀] ++ r₀).take i) +
            inrCount ((u ++ [Sum.inr b₀] ++ r₀).drop i) := by
          rw [← inrCount_append, List.take_append_drop]
        rw [inrCount_append, inrCount_append, inrCount_inr, inrCount_nil, hu, hc, hdrop_eq] at hc'
        have hle : inrCount (r₀.drop (i - (u.length + 1))) ≤ inrCount r₀ := by
          rw [inrCount_append] at hsum
          omega
        omega
      rw [hzero, zero_mul]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_range, hlen]
    omega

private lemma twoSidedIdeal_sum_mem {R ι : Type*} [Ring R] (I : TwoSidedIdeal R)
    (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ I) : (∑ i ∈ s, f i) ∈ I := by
  induction s using Finset.induction_on with
  | empty => simp [I.zero_mem]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact I.add_mem (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

attribute [irreducible] gradeProj

private lemma exists_rightSBasis_oneMarkerImage
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    ∃ (I_idx : Type (max u_1 u_2 u_3)) (v : I_idx → FreeAlgebra K (Alph ⊕ (Z × Fin r)))
      (v_hat : I_idx → FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
      (∀ i, markerPartA 1 (v_hat i) = v_hat i) ∧
      (∀ i, W.evalHom (v_hat i) = v i) ∧
      (∀ i, markerPartB 1 (v i) = v i) ∧
      (∀ x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)), markerPartA 1 x = x →
        ∃ (S_fin : Finset I_idx) (s : I_idx → FreeAlgebra K Alph),
          W.evalHom x = ∑ i ∈ S_fin, v i * embedTapeB (s i)) ∧
      (∀ (S_fin : Finset I_idx) (s : I_idx → FreeAlgebra K Alph),
        ∑ i ∈ S_fin, v i * embedTapeB (s i) = 0 → ∀ i ∈ S_fin, s i = 0) := by
  let A_alg := FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))
  let B_alg := FreeAlgebra K (Alph ⊕ (Z × Fin r))
  let S_alg := FreeAlgebra K Alph
  let A₁ : Submodule K A_alg := oneMarkerSubA K Alph RuleIdx r
  let U : Submodule K B_alg := A₁.map W.evalHom.toLinearMap
  have hU_marker : ∀ u ∈ U, markerPartB 1 u = u := by
    rintro u ⟨x, hx, rfl⟩
    dsimp only [AlgHom.toLinearMap_apply]
    rw [markerPartB_evalHom, (mem_oneMarkerSubA_iff x).mp hx]
  have hU_tapePart : ∀ (n : ℕ) (u : B_alg), u ∈ U → tapePartB n u ∈ U := by
    rintro n u ⟨x, hx, rfl⟩
    dsimp only [AlgHom.toLinearMap_apply]
    rw [tapePartB_evalHom]
    refine ⟨homogPart n x, ?_, rfl⟩
    change homogPart n x ∈ oneMarkerSubA K Alph RuleIdx r
    rw [mem_oneMarkerSubA_iff]
    apply gradeProj_eq_self_of_forall
    intro w hw
    rw [coeff_homogPart] at hw
    split_ifs at hw with htw
    · exact forall_of_gradeProj_eq_self ((mem_oneMarkerSubA_iff x).mp hx) w hw
    · exact absurd rfl hw
  have hU_mul_embed : ∀ u ∈ U, ∀ s : S_alg, u * embedTapeB s ∈ U := by
    rintro u ⟨x, hx, rfl⟩ s
    refine ⟨x * embedTapeA s, ?_, by
      dsimp only [AlgHom.toLinearMap_apply]
      rw [map_mul, evalHom_embedTapeA]⟩
    change x * embedTapeA s ∈ oneMarkerSubA K Alph RuleIdx r
    rw [mem_oneMarkerSubA_iff]
    have hx1 : markerPartA 1 x = x := (mem_oneMarkerSubA_iff x).mp hx
    exact markerPartA_mul_of_add rfl hx1 (markerPartA_embedTapeA s)
  let U_n (n : ℕ) : Submodule K B_alg := U ⊓ LinearMap.range (tapePartB n)
  have hU0_bot : U_n 0 = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨⟨x, hx, rfl⟩, ⟨y, hy⟩⟩
    dsimp only [AlgHom.toLinearMap_apply] at hy ⊢
    have hx1 : markerPartA 1 x = x := (mem_oneMarkerSubA_iff x).mp hx
    have htape_ge : ∀ w : List (Alph ⊕ (Z × Fin r)),
        coeff w (W.evalHom x) ≠ 0 → 1 ≤ tapeLenB w := by
      intro w hw
      rw [← sum_coeff_evalWord x, map_sum, coeff_sum] at hw
      obtain ⟨w₀, hw₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      rw [map_smul, coeff_smul] at hne
      have hnz := right_ne_zero_of_mul hne
      have hm1 := forall_of_gradeProj_eq_self hx1 (FreeMonoid.toList w₀)
        (by simpa [coeff] using Finsupp.mem_support_iff.mp hw₀)
      have hdeg_pos : 0 < inrCount (FreeMonoid.toList w₀) := by
        change 0 < markerDegA (FreeMonoid.toList w₀); omega
      rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hdeg_pos) with
        ⟨⟨u₀, b₀, r₀⟩, hsp⟩
      have hlist := (splitFirstInr_eq_some_iff _ _ _ _).mp hsp.symm
      have hmul : W.evalHom (evalWord (FreeMonoid.toList w₀)) =
          embedTapeB (evalWord u₀) * W.diffPoly b₀.1 b₀.2 * W.evalHom (evalWord r₀) := by
        rw [hlist, evalWord_append, evalWord_append, map_mul, map_mul, evalWord_singleton]
        congr 1
        congr 1
        · rw [← embedTapeA_evalWord, evalHom_embedTapeA]
        · simp [WeightedRewriteSystem.evalHom]
      rw [hmul, coeff_mul] at hnz
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have h1 := left_ne_zero_of_mul hi
      rw [coeff_mul] at h1
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hdiff := right_ne_zero_of_mul hj
      have ht1 : tapeLenB ((w.take i).drop j) = 1 :=
        forall_of_gradeProj_eq_self (tapePartB_diffPoly W b₀.1 b₀.2) _ hdiff
      have hlen1 := congrArg tapeLenB (List.take_append_drop i w)
      have hlen2 := congrArg tapeLenB (List.take_append_drop j (w.take i))
      change inlCount (w.take i ++ w.drop i) = inlCount w at hlen1
      change inlCount ((w.take i).take j ++ (w.take i).drop j) = inlCount (w.take i) at hlen2
      rw [inlCount_append] at hlen1 hlen2
      change inlCount ((w.take i).drop j) = 1 at ht1
      change 1 ≤ inlCount w
      omega
    rw [Submodule.mem_bot]
    apply ext_coeff
    intro w
    rw [coeff_zero]
    by_contra hnz
    have h1 := htape_ge w hnz
    have h0 : tapePartB 0 (W.evalHom x) = W.evalHom x := by
      rw [← hy, tapePartB, gradeProj_idem]
    have h2 := forall_of_gradeProj_eq_self h0 w hnz
    omega
  let U_shift : Submodule K B_alg :=
    Submodule.span K { z | ∃ u ∈ U, ∃ a : Alph, z = u * FreeAlgebra.ι K (Sum.inl a) }
  have hU_shift_sub : U_shift ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, a, rfl⟩
    simpa [embedTapeB] using hU_mul_embed u hu (FreeAlgebra.ι K a)
  have hcomp_ex : ∀ n : ℕ, ∃ V_n : Submodule K B_alg,
      V_n ≤ U_n n ∧ IsCompl ((U_shift ⊓ U_n n).comap (U_n n).subtype)
        (V_n.comap (U_n n).subtype) := by
    intro n
    obtain ⟨V', hV'⟩ := Submodule.exists_isCompl ((U_shift ⊓ U_n n).comap (U_n n).subtype)
    refine ⟨V'.map (U_n n).subtype, Submodule.map_subtype_le _ _, ?_⟩
    rwa [Submodule.comap_map_eq_of_injective Subtype.val_injective]
  choose V_n hVn_sub hVn_compl using hcomp_ex
  let V : Submodule K B_alg := ⨆ n : ℕ, V_n n
  have hV_sub_U : V ≤ U := by
    refine iSup_le fun n => (hVn_sub n).trans inf_le_left
  have hV_disj : V ⊓ U_shift = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzV, hzS⟩
    have htape_V : ∀ n : ℕ, tapePartB n z ∈ V_n n := by
      intro n
      have hV_le : V ≤ Submodule.comap (tapePartB n) (V_n n) := by
        refine iSup_le fun m => ?_
        intro v hv
        change tapePartB n v ∈ V_n n
        have hvm : tapePartB m v = v := by
          have := (hVn_sub m hv).2
          rcases this with ⟨y, rfl⟩
          exact gradeProj_idem tapeLenB m y
        by_cases hmn : m = n
        · subst hmn; rwa [hvm]
        · rw [← hvm]
          change gradeProj tapeLenB n (gradeProj tapeLenB m v) ∈ V_n n
          rw [gradeProj_gradeProj_ne tapeLenB (Ne.symm hmn)]
          exact Submodule.zero_mem _
      exact hV_le hzV
    have htape_S : ∀ n : ℕ, tapePartB n z ∈ U_shift ⊓ U_n n := by
      intro n
      refine ⟨?_, ⟨hU_tapePart n z (hU_shift_sub hzS), ⟨z, rfl⟩⟩⟩
      have hgen : U_shift ≤ Submodule.comap (tapePartB n) U_shift := by
        rw [Submodule.span_le]
        rintro _ ⟨u, hu, a, rfl⟩
        change tapePartB n (u * FreeAlgebra.ι K (Sum.inl a)) ∈ U_shift
        cases n with
        | zero =>
          have h0 : tapePartB 0 (u * FreeAlgebra.ι K (Sum.inl a)) = 0 := by
            apply ext_coeff
            intro w
            simp only [tapePartB, coeff_gradeProj, coeff_zero]
            split_ifs with hw
            · rw [coeff_mul]
              apply Finset.sum_eq_zero
              intro i _
              rw [coeff_ι]
              split_ifs with hdrop
              · exfalso
                have := congrArg tapeLenB (List.take_append_drop i w)
                change inlCount (w.take i ++ w.drop i) = inlCount w at this
                rw [inlCount_append, hdrop] at this
                simp [inlCount] at this
                change inlCount w = 0 at hw
                omega
              · rw [mul_zero]
            · rfl
          rw [h0]
          exact Submodule.zero_mem _
        | succ m =>
          have hm : tapePartB (m + 1) (u * FreeAlgebra.ι K (Sum.inl a)) =
              tapePartB m u * FreeAlgebra.ι K (Sum.inl a) := by
            apply ext_coeff
            intro w
            simp only [tapePartB, coeff_gradeProj]
            rw [coeff_mul, coeff_mul]
            split_ifs with hw
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [coeff_gradeProj]
              split_ifs with htake
              · rfl
              · rw [coeff_ι]
                split_ifs with hdrop
                · exfalso
                  have := congrArg tapeLenB (List.take_append_drop i w)
                  change inlCount (w.take i ++ w.drop i) = inlCount w at this
                  rw [inlCount_append, hdrop] at this
                  simp [inlCount] at this
                  change inlCount w = m + 1 at hw
                  change inlCount (w.take i) ≠ m at htake
                  omega
                · simp
            · symm
              apply Finset.sum_eq_zero
              intro i _
              rw [coeff_gradeProj, coeff_ι]
              split_ifs with htake hdrop
              · exfalso
                have := congrArg tapeLenB (List.take_append_drop i w)
                change inlCount (w.take i ++ w.drop i) = inlCount w at this
                rw [inlCount_append, hdrop] at this
                simp [inlCount] at this
                change inlCount (w.take i) = m at htake
                change inlCount w ≠ m + 1 at hw
                omega
              · simp
              · simp
              · simp
          rw [hm]
          exact Submodule.subset_span ⟨tapePartB m u, hU_tapePart m u hu, a, rfl⟩
      exact hgen hzS
    have hzero : ∀ n : ℕ, tapePartB n z = 0 := by
      intro n
      have hn1 : (⟨tapePartB n z, (htape_S n).2⟩ : U_n n) ∈
          (U_shift ⊓ U_n n).comap (U_n n).subtype := ⟨(htape_S n).1, (htape_S n).2⟩
      have hn2 : (⟨tapePartB n z, (htape_S n).2⟩ : U_n n) ∈
          (V_n n).comap (U_n n).subtype := htape_V n
      have hbot := (hVn_compl n).inf_eq_bot
      have hmem : (⟨tapePartB n z, (htape_S n).2⟩ : U_n n) ∈ (⊥ : Submodule K (U_n n)) := by
        rw [← hbot]
        exact ⟨hn1, hn2⟩
      rw [Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    rw [Submodule.mem_bot, ← sum_gradeProj (deg := tapeLenB) inlCount_le_length z]
    exact Finset.sum_eq_zero fun n _ => hzero n
  let bV := Module.Basis.ofVectorSpace K V
  let I_idx := Module.Basis.ofVectorSpaceIndex K V
  let v : I_idx → B_alg := fun i => (bV i).1
  have hv_mem_V : ∀ i : I_idx, v i ∈ V := fun i => (bV i).2
  have hv_mem_U : ∀ i : I_idx, v i ∈ U := fun i => hV_sub_U (hv_mem_V i)
  have hv_indep : LinearIndependent K v :=
    bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hV_span : ∀ z ∈ V, ∃ (S_fin : Finset I_idx) (c : I_idx → K),
      z = ∑ i ∈ S_fin, c i • v i := by
    intro z hz
    let z' : V := ⟨z, hz⟩
    refine ⟨(bV.repr z').support, fun i => bV.repr z' i, ?_⟩
    have h1 : Finsupp.linearCombination K bV (bV.repr z') = z' := bV.linearCombination_repr z'
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
    simpa [v] using (congrArg Subtype.val h1).symm
  have hU_shift_mul : ∀ (n : ℕ) (z : B_alg), z ∈ U_shift ⊓ U_n (n + 1) →
      ∃ u_a : Alph → B_alg, (∀ a, u_a a ∈ U_n n) ∧
        z = ∑ a : Alph, u_a a * FreeAlgebra.ι K (Sum.inl a) := by
    intro n z ⟨hzS, hzU⟩
    have hzt : tapePartB (n + 1) z = z := by
      rcases hzU.2 with ⟨y, rfl⟩
      exact gradeProj_idem tapeLenB (n + 1) y
    have hmem_span : ∀ w ∈ U_shift, ∃ u_a : Alph → B_alg,
        (∀ a, u_a a ∈ U) ∧ w = ∑ a : Alph, u_a a * FreeAlgebra.ι K (Sum.inl a) := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, a, rfl⟩
        refine ⟨fun a' => if a' = a then u else 0, fun a' => ?_, ?_⟩
        · dsimp only; split_ifs; exact hu; exact Submodule.zero_mem _
        · simp
      · exact ⟨fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
      · rintro _ _ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
        exact ⟨fun a => u₁ a + u₂ a, fun a => U.add_mem (hu₁ a) (hu₂ a),
          by simp [add_mul, Finset.sum_add_distrib]⟩
      · rintro c _ _ ⟨u₁, hu₁, rfl⟩
        exact ⟨fun a => c • u₁ a, fun a => U.smul_mem c (hu₁ a),
          by simp [Finset.smul_sum]⟩
    obtain ⟨u_a, hu_a, hzw⟩ := hmem_span z hzS
    refine ⟨fun a => tapePartB n (u_a a), fun a =>
      ⟨hU_tapePart n (u_a a) (hu_a a), ⟨u_a a, rfl⟩⟩, ?_⟩
    conv_lhs => rw [← hzt, hzw, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    apply ext_coeff
    intro w
    simp only [tapePartB, coeff_gradeProj]
    rw [coeff_mul, coeff_mul]
    split_ifs with hw
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_gradeProj]
      split_ifs with htake
      · rfl
      · rw [coeff_ι]
        split_ifs with hdrop
        · exfalso
          have := congrArg tapeLenB (List.take_append_drop i w)
          change inlCount (w.take i ++ w.drop i) = inlCount w at this
          rw [inlCount_append, hdrop] at this
          simp [inlCount] at this
          change inlCount w = n + 1 at hw
          change inlCount (w.take i) ≠ n at htake
          omega
        · simp
    · symm
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_gradeProj, coeff_ι]
      split_ifs with htake hdrop
      · exfalso
        have := congrArg tapeLenB (List.take_append_drop i w)
        change inlCount (w.take i ++ w.drop i) = inlCount w at this
        rw [inlCount_append, hdrop] at this
        simp [inlCount] at this
        change inlCount (w.take i) = n at htake
        change inlCount w ≠ n + 1 at hw
        omega
      · simp
      · simp
      · simp
  have hUn_span : ∀ (n : ℕ) (u : B_alg), u ∈ U_n n →
      ∃ (S_fin : Finset I_idx) (s : I_idx → S_alg),
        u = ∑ i ∈ S_fin, v i * embedTapeB (s i) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      rw [hU0_bot, Submodule.mem_bot] at hu
      subst hu
      exact ⟨∅, fun _ => 0, by simp⟩
    | succ n ih =>
      intro u hu
      have hsup : ((U_shift ⊓ U_n (n + 1)).comap (U_n (n + 1)).subtype) ⊔
          ((V_n (n + 1)).comap (U_n (n + 1)).subtype) = ⊤ := (hVn_compl (n + 1)).sup_eq_top
      have hmem_sup : (⟨u, hu⟩ : U_n (n + 1)) ∈
          ((U_shift ⊓ U_n (n + 1)).comap (U_n (n + 1)).subtype) ⊔
          ((V_n (n + 1)).comap (U_n (n + 1)).subtype) := by
        rw [hsup]; trivial
      obtain ⟨x_sh, hx_sh, y_v, hy_v, hsum⟩ := Submodule.mem_sup.mp hmem_sup
      have hu_eq : u = x_sh.1 + y_v.1 := (congrArg Subtype.val hsum).symm
      obtain ⟨S_v, c_v, hy_eq⟩ := hV_span y_v.1 (le_iSup V_n (n + 1) hy_v)
      obtain ⟨u_a, hu_a, hx_eq⟩ := hU_shift_mul n x_sh.1 hx_sh
      have ih_a : ∀ a : Alph, ∃ (S_a : Finset I_idx) (s_a : I_idx → S_alg),
          u_a a = ∑ i ∈ S_a, v i * embedTapeB (s_a i) := fun a => ih (u_a a) (hu_a a)
      choose S_a s_a hsa using ih_a
      let S_fin : Finset I_idx := S_v ∪ Finset.univ.biUnion S_a
      let s : I_idx → S_alg := fun i =>
        (if i ∈ S_v then algebraMap K S_alg (c_v i) else 0) +
        ∑ a : Alph, if i ∈ S_a a then s_a a i * FreeAlgebra.ι K a else 0
      refine ⟨S_fin, s, ?_⟩
      rw [hu_eq, hx_eq, hy_eq]
      have hV_sum : ∑ i ∈ S_v, c_v i • v i =
          ∑ i ∈ S_fin, v i * embedTapeB (if i ∈ S_v then algebraMap K S_alg (c_v i) else 0) := by
        rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.biUnion S_a))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [ite_eq_left hi, AlgHom.commutes, Algebra.smul_def, Algebra.commutes]
        · intro i _ hi
          rw [ite_eq_right hi, map_zero, mul_zero]
      have hS_sum : ∑ a : Alph, u_a a * FreeAlgebra.ι K (Sum.inl a) =
          ∑ i ∈ S_fin, v i * embedTapeB (∑ a : Alph, if i ∈ S_a a then s_a a i * FreeAlgebra.ι K a else 0) := by
        calc
          ∑ a : Alph, u_a a * FreeAlgebra.ι K (Sum.inl a)
            = ∑ a : Alph, (∑ i ∈ S_a a, v i * embedTapeB (s_a a i)) * FreeAlgebra.ι K (Sum.inl a) := by
                refine Finset.sum_congr rfl fun a _ => ?_; rw [hsa a]
          _ = ∑ a : Alph, ∑ i ∈ S_a a, v i * embedTapeB (s_a a i * FreeAlgebra.ι K a) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [mul_assoc, map_mul]
                simp [embedTapeB]
          _ = ∑ a : Alph, ∑ i ∈ S_fin,
                v i * embedTapeB (if i ∈ S_a a then s_a a i * FreeAlgebra.ι K a else 0) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.sum_subset (Finset.subset_union_right.trans' _)]
                · refine Finset.sum_congr rfl fun i hi => ?_; rw [ite_eq_left hi]
                · intro i _ hi; rw [ite_eq_right hi, map_zero, mul_zero]
                · exact Finset.subset_biUnion_of_mem S_a (Finset.mem_univ a)
          _ = ∑ i ∈ S_fin, ∑ a : Alph,
                v i * embedTapeB (if i ∈ S_a a then s_a a i * FreeAlgebra.ι K a else 0) :=
                Finset.sum_comm
          _ = ∑ i ∈ S_fin, v i *
                embedTapeB (∑ a : Alph, if i ∈ S_a a then s_a a i * FreeAlgebra.ι K a else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_sum, Finset.mul_sum]
      rw [hV_sum, hS_sum, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, mul_add]
  have hU_span : ∀ u ∈ U, ∃ (S_fin : Finset I_idx) (s : I_idx → S_alg),
      u = ∑ i ∈ S_fin, v i * embedTapeB (s i) := by
    intro u hu
    have hpart : ∀ n : ℕ, ∃ (S_n : Finset I_idx) (s_n : I_idx → S_alg),
        tapePartB n u = ∑ i ∈ S_n, v i * embedTapeB (s_n i) :=
      fun n => hUn_span n (tapePartB n u) ⟨hU_tapePart n u hu, ⟨u, rfl⟩⟩
    choose S_n s_n hsn using hpart
    let S_fin : Finset I_idx := (Finset.range (polyDeg u + 1)).biUnion S_n
    let s : I_idx → S_alg := fun i =>
      ∑ n ∈ Finset.range (polyDeg u + 1), if i ∈ S_n n then s_n n i else 0
    refine ⟨S_fin, s, ?_⟩
    conv_lhs => rw [← sum_gradeProj (deg := tapeLenB) inlCount_le_length u]
    calc
      ∑ n ∈ Finset.range (polyDeg u + 1), tapePartB n u
        = ∑ n ∈ Finset.range (polyDeg u + 1), ∑ i ∈ S_n n, v i * embedTapeB (s_n n i) := by
            refine Finset.sum_congr rfl fun n _ => hsn n
      _ = ∑ n ∈ Finset.range (polyDeg u + 1), ∑ i ∈ S_fin,
            v i * embedTapeB (if i ∈ S_n n then s_n n i else 0) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem S_n hn)]
            · refine Finset.sum_congr rfl fun i hi => ?_; rw [ite_eq_left hi]
            · intro i _ hi; rw [ite_eq_right hi, map_zero, mul_zero]
      _ = ∑ i ∈ S_fin, ∑ n ∈ Finset.range (polyDeg u + 1),
            v i * embedTapeB (if i ∈ S_n n then s_n n i else 0) := Finset.sum_comm
      _ = ∑ i ∈ S_fin, v i * embedTapeB (s i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [s, map_sum]
            rw [Finset.mul_sum]
  have hV_right_indep : ∀ (N : ℕ) (S_fin : Finset I_idx) (s : I_idx → S_alg),
      (∀ i ∈ S_fin, polyDeg (s i) ≤ N) →
      ∑ i ∈ S_fin, v i * embedTapeB (s i) = 0 →
      ∀ i ∈ S_fin, s i = 0 := by
    intro N
    induction N with
    | zero =>
      intro S_fin s hdeg hsum i hi
      have hdecomp : ∀ i ∈ S_fin, s i = algebraMap K S_alg (coeff [] (s i)) := by
        intro j hj
        have h0 : polyDeg (s j) = 0 := Nat.eq_zero_of_le_zero (hdeg j hj)
        obtain ⟨c, hc⟩ := (polyDeg_eq_zero_iff_mem_range_algebraMap (s j)).mp h0
        rw [← hc, coeff_algebraMap, ite_eq_left rfl]
      have hv0 : ∑ i ∈ S_fin, coeff [] (s i) • v i = 0 := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun j hj => ?_
        conv_rhs => rw [hdecomp j hj, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
      have hc0 := linearIndependent_iff'.mp hv_indep S_fin (fun j => coeff [] (s j)) hv0 i hi
      rw [hdecomp i hi, hc0, map_zero]
    | succ N ih =>
      intro S_fin s hdeg hsum
      let c : I_idx → K := fun i => coeff [] (s i)
      let s_a : Alph → I_idx → S_alg := fun a i => stripLast a (s i)
      have hsplit : ∑ i ∈ S_fin, v i * embedTapeB (s i) =
          (∑ i ∈ S_fin, c i • v i) +
          ∑ a : Alph, (∑ i ∈ S_fin, v i * embedTapeB (s_a a i)) * FreeAlgebra.ι K (Sum.inl a) := by
        calc
          ∑ i ∈ S_fin, v i * embedTapeB (s i)
            = ∑ i ∈ S_fin, v i * embedTapeB
                (algebraMap K S_alg (c i) + ∑ a : Alph, s_a a i * FreeAlgebra.ι K a) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← eq_coeff_nil_add_sum_stripLast (s i)]
          _ = ∑ i ∈ S_fin, (c i • v i +
                ∑ a : Alph, (v i * embedTapeB (s_a a i)) * FreeAlgebra.ι K (Sum.inl a)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_add, mul_add, AlgHom.commutes, Algebra.smul_def, Algebra.commutes,
                  map_sum, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [map_mul, mul_assoc]
                simp [embedTapeB]
          _ = (∑ i ∈ S_fin, c i • v i) +
                ∑ i ∈ S_fin, ∑ a : Alph, (v i * embedTapeB (s_a a i)) * FreeAlgebra.ι K (Sum.inl a) :=
                Finset.sum_add_distrib
          _ = (∑ i ∈ S_fin, c i • v i) +
                ∑ a : Alph, (∑ i ∈ S_fin, v i * embedTapeB (s_a a i)) * FreeAlgebra.ι K (Sum.inl a) := by
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_mul]
      rw [hsum] at hsplit
      let v_part : B_alg := ∑ i ∈ S_fin, c i • v i
      let sh_part : B_alg :=
        ∑ a : Alph, (∑ i ∈ S_fin, v i * embedTapeB (s_a a i)) * FreeAlgebra.ι K (Sum.inl a)
      have hv_mem : v_part ∈ V :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv_mem_V i)
      have hsh_mem : sh_part ∈ U_shift := by
        refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ?_
        refine ⟨∑ i ∈ S_fin, v i * embedTapeB (s_a a i), ?_, a, rfl⟩
        exact Submodule.sum_mem _ fun i _ => hU_mul_embed (v i) (hv_mem_U i) (s_a a i)
      have hneg : v_part = -sh_part := eq_neg_of_add_eq_zero_left hsplit.symm
      have hv_in_bot : v_part ∈ (⊥ : Submodule K B_alg) := by
        rw [← hV_disj]
        exact ⟨hv_mem, hneg ▸ Submodule.neg_mem _ hsh_mem⟩
      rw [Submodule.mem_bot] at hv_in_bot
      have hsh0 : sh_part = 0 := by
        have hv0 : v_part + sh_part = 0 := hsplit.symm
        rwa [hv_in_bot, zero_add] at hv0
      have hc0 : ∀ i ∈ S_fin, c i = 0 :=
        linearIndependent_iff'.mp hv_indep S_fin c hv_in_bot
      have hsa_sum0 : ∀ a : Alph, ∑ i ∈ S_fin, v i * embedTapeB (s_a a i) = 0 := by
        intro a
        apply ext_coeff
        intro w
        rw [coeff_zero]
        have hcoeff := congrArg (coeff (w ++ [Sum.inl a])) hsh0
        rw [coeff_zero, coeff_sum] at hcoeff
        rw [Finset.sum_eq_single a] at hcoeff
        · rwa [coeff_append_singleton_mul_ι, ite_eq_left rfl] at hcoeff
        · intro a' _ hne
          rw [coeff_append_singleton_mul_ι, ite_eq_right]
          intro heq
          exact hne (Sum.inl.inj heq)
        · intro hnot
          exact absurd (Finset.mem_univ a) hnot
      have hsa0 : ∀ a : Alph, ∀ i ∈ S_fin, s_a a i = 0 := fun a =>
        ih S_fin (s_a a) (fun i hi => polyDeg_stripLast_le a (hdeg i hi)) (hsa_sum0 a)
      intro i hi
      have hc_eq : coeff [] (s i) = 0 := hc0 i hi
      rw [eq_coeff_nil_add_sum_stripLast (s i), hc_eq, map_zero, zero_add]
      exact Finset.sum_eq_zero fun a _ => by
        have hsa0' : stripLast a (s i) = 0 := hsa0 a i hi
        rw [hsa0', zero_mul]
  have hV_indep_S : ∀ (S_fin : Finset I_idx) (s : I_idx → S_alg),
      ∑ i ∈ S_fin, v i * embedTapeB (s i) = 0 → ∀ i ∈ S_fin, s i = 0 :=
    fun S_fin s => hV_right_indep (S_fin.sup fun i => polyDeg (s i)) S_fin s
      (fun i hi => Finset.le_sup (f := fun i => polyDeg (s i)) hi)
  have hv_hat_ex : ∀ i : I_idx, ∃ x : A_alg, markerPartA 1 x = x ∧ W.evalHom x = v i := by
    intro i
    rcases hv_mem_U i with ⟨x, hx, hfx⟩
    exact ⟨x, (mem_oneMarkerSubA_iff x).mp hx, hfx⟩
  choose v_hat hv_hat_deg hv_hat_eval using hv_hat_ex
  refine ⟨I_idx, v, v_hat, hv_hat_deg, hv_hat_eval, fun i => hU_marker (v i) (hv_mem_U i), ?_, hV_indep_S⟩
  intro x hx
  exact hU_span (W.evalHom x) ⟨x, (mem_oneMarkerSubA_iff x).mpr hx, rfl⟩

private lemma ker_eval_markerDeg_split_step
    {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {I_idx : Type*} (v : I_idx → FreeAlgebra K (Alph ⊕ (Z × Fin r)))
    (v_hat : I_idx → FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)))
    (hv_hat_deg : ∀ i, markerPartA 1 (v_hat i) = v_hat i)
    (hv_hat_eval : ∀ i, W.evalHom (v_hat i) = v i)
    (hspan : ∀ x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)), markerPartA 1 x = x →
      ∃ (S_fin : Finset I_idx) (s : I_idx → FreeAlgebra K Alph),
        W.evalHom x = ∑ i ∈ S_fin, v i * embedTapeB (s i))
    (m : ℕ) (x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)))
    (hx1 : markerPartA (m + 2) x = x) (hx0 : W.evalHom x = 0) :
    ∃ (S_fin : Finset I_idx) (y : I_idx → FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
      (∀ i, markerPartA (m + 1) (y i) = y i) ∧
      x - ∑ i ∈ S_fin, v_hat i * y i ∈
        TwoSidedIdeal.span { z | markerPartA 1 z = z ∧ W.evalHom z = 0 } ∧
      ∑ i ∈ S_fin, v i * W.evalHom (y i) = 0 := by
  let supp := (toMA x).coeff.support
  have hword_decomp : ∀ w : supp,
      ∃ (u : List Alph) (b : RuleIdx × Fin r) (rest : List (Alph ⊕ (RuleIdx × Fin r))),
        splitFirstInr (FreeMonoid.toList w.1) = some (u, b, rest) := by
    intro ⟨w, hw⟩
    have hm : markerDegA (FreeMonoid.toList w) = m + 2 :=
      forall_of_gradeProj_eq_self hx1 _ (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
    have hpos : 0 < inrCount (FreeMonoid.toList w) := by
      change 0 < markerDegA (FreeMonoid.toList w); omega
    rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos) with
      ⟨⟨u, b, rest⟩, hsp⟩
    exact ⟨u, b, rest, hsp.symm⟩
  obtain ⟨u_w, b_w, r_w, hw_sp⟩ : ∃ (u_w : supp → List Alph) (b_w : supp → RuleIdx × Fin r)
      (r_w : supp → List (Alph ⊕ (RuleIdx × Fin r))),
      ∀ w : supp, splitFirstInr (FreeMonoid.toList w.1) = some (u_w w, b_w w, r_w w) := by
    choose u b rest h using hword_decomp
    exact ⟨u, b, rest, h⟩
  have hw_deg1 : ∀ w : supp,
      markerPartA (K := K) 1 (evalWord ((u_w w).map Sum.inl) * FreeAlgebra.ι K (Sum.inr (b_w w))) =
        evalWord ((u_w w).map Sum.inl) * FreeAlgebra.ι K (Sum.inr (b_w w)) := by
    intro w
    apply gradeProj_eq_self_of_forall
    intro v' hv'
    rw [← evalWord_singleton, ← evalWord_append, coeff_evalWord] at hv'
    split_ifs at hv' with heq
    · subst heq; simp [markerDegA, inrCount_append]
    · exact absurd rfl hv'
  obtain ⟨S_fin, s_ext, hTw_ext⟩ : ∃ (S_fin : Finset I_idx) (s_ext : supp → I_idx → FreeAlgebra K Alph),
      ∀ w : supp,
        W.evalHom (evalWord ((u_w w).map Sum.inl) * FreeAlgebra.ι K (Sum.inr (b_w w))) =
          ∑ i ∈ S_fin, v i * embedTapeB (s_ext w i) := by
    have hw_span : ∀ w : supp, ∃ (T_w : Finset I_idx) (s_w : I_idx → FreeAlgebra K Alph),
        W.evalHom (evalWord ((u_w w).map Sum.inl) * FreeAlgebra.ι K (Sum.inr (b_w w))) =
          ∑ i ∈ T_w, v i * embedTapeB (s_w i) := fun w => hspan _ (hw_deg1 w)
    choose T_w s_w hTw using hw_span
    let S₀ : Finset I_idx := supp.attach.biUnion T_w
    let s₀ : supp → I_idx → FreeAlgebra K Alph := fun w i => if i ∈ T_w w then s_w w i else 0
    refine ⟨S₀, s₀, fun w => ?_⟩
    rw [hTw w, ← Finset.sum_subset (Finset.subset_biUnion_of_mem T_w (Finset.mem_attach supp w))]
    · refine Finset.sum_congr rfl fun i hi => ?_; simp [s₀, hi]
    · intro i _ hi; simp [s₀, hi]
  obtain ⟨y, hy_eq⟩ : ∃ y : I_idx → FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)),
      ∀ i, y i = ∑ w ∈ supp.attach, (toMA x).coeff w.1 • (embedTapeA (s_ext w i) * evalWord (r_w w)) :=
    ⟨_, fun _ => rfl⟩
  have hdiff_mem : x - ∑ i ∈ S_fin, v_hat i * y i ∈
      TwoSidedIdeal.span { z | markerPartA 1 z = z ∧ W.evalHom z = 0 } := by
    have hdecomp : x - ∑ i ∈ S_fin, v_hat i * y i =
        ∑ w ∈ supp.attach, (toMA x).coeff w.1 •
          ((evalWord ((u_w w).map Sum.inl) * FreeAlgebra.ι K (Sum.inr (b_w w)) -
            ∑ i ∈ S_fin, v_hat i * embedTapeA (s_ext w i)) * evalWord (r_w w)) := by
      have hx_sum : x = ∑ w ∈ supp.attach, (toMA x).coeff w.1 • evalWord (FreeMonoid.toList w.1) := by
        conv_lhs => rw [← sum_coeff_evalWord x]
        exact (Finset.sum_attach supp (fun w => (toMA x).coeff w • evalWord (FreeMonoid.toList w))).symm
      conv_lhs => rw [hx_sum]
      have hswap : ∑ i ∈ S_fin, v_hat i * y i =
          ∑ w ∈ supp.attach, (toMA x).coeff w.1 •
            ((∑ i ∈ S_fin, v_hat i * embedTapeA (s_ext w i)) * evalWord (r_w w)) := by
        calc
          ∑ i ∈ S_fin, v_hat i * y i
            = ∑ i ∈ S_fin, ∑ w ∈ supp.attach,
                (toMA x).coeff w.1 • (v_hat i * (embedTapeA (s_ext w i) * evalWord (r_w w))) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [hy_eq i, Finset.mul_sum, mul_smul_comm]
          _ = ∑ w ∈ supp.attach, ∑ i ∈ S_fin,
                (toMA x).coeff w.1 • ((v_hat i * embedTapeA (s_ext w i)) * evalWord (r_w w)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
                rw [mul_assoc]
          _ = ∑ w ∈ supp.attach, (toMA x).coeff w.1 •
                ((∑ i ∈ S_fin, v_hat i * embedTapeA (s_ext w i)) * evalWord (r_w w)) := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [← Finset.smul_sum, Finset.sum_mul]
      rw [hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← smul_sub]
      congr 1
      have hweq : evalWord (K := K) (FreeMonoid.toList w.1) =
          (evalWord ((u_w w).map Sum.inl) * FreeAlgebra.ι K (Sum.inr (b_w w))) * evalWord (r_w w) := by
        have hlist := (splitFirstInr_eq_some_iff _ _ _ _).mp (hw_sp w)
        rw [hlist, evalWord_append, evalWord_append, evalWord_singleton]
      rw [hweq, sub_mul]
    rw [hdecomp]
    refine twoSidedIdeal_sum_mem _ _ _ fun w _ => ?_
    rw [Algebra.smul_def]
    refine TwoSidedIdeal.mul_mem_left _ _ _ ?_
    refine TwoSidedIdeal.mul_mem_right _ _ _ ?_
    refine TwoSidedIdeal.subset_span ⟨?_, ?_⟩
    · rw [map_sub, map_sum, hw_deg1 w]
      congr 1
      refine Finset.sum_congr rfl fun i _ =>
        markerPartA_mul_of_add rfl (hv_hat_deg i) (markerPartA_embedTapeA (s_ext w i))
    · rw [map_sub, map_sum, hTw_ext w, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hv_hat_eval i, evalHom_embedTapeA]
  have hy_deg : ∀ i : I_idx, markerPartA (m + 1) (y i) = y i := by
    intro i
    apply gradeProj_eq_self_of_forall
    intro v' hv'
    simp only [hy_eq i, coeff_sum] at hv'
    obtain ⟨w, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
    rw [coeff_smul] at hne
    have hnz := right_ne_zero_of_mul hne
    have hm_w : markerDegA (FreeMonoid.toList w.1) = m + 2 :=
      forall_of_gradeProj_eq_self hx1 _ (by simpa [coeff] using Finsupp.mem_support_iff.mp w.2)
    have hr_deg : inrCount (r_w w) = m + 1 := by
      have h := inrCount_eq_of_splitFirstInr (hw_sp w)
      change markerDegA (FreeMonoid.toList w.1) = inrCount (r_w w) + 1 at h
      omega
    have hr_proj : markerPartA (K := K) (m + 1) (evalWord (r_w w)) = evalWord (r_w w) := by
      apply gradeProj_eq_self_of_forall
      intro v'' hv''
      rw [coeff_evalWord] at hv''
      split_ifs at hv'' with heq
      · subst heq; exact hr_deg
      · exact absurd rfl hv''
    have hmul := markerPartA_mul_of_add (Nat.zero_add (m + 1)) (markerPartA_embedTapeA (s_ext w i)) hr_proj
    exact forall_of_gradeProj_eq_self hmul v' hnz
  have hdiff_eval : W.evalHom (x - ∑ i ∈ S_fin, v_hat i * y i) = 0 := by
    have hle : TwoSidedIdeal.span { z : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) |
        markerPartA 1 z = z ∧ W.evalHom z = 0 } ≤ TwoSidedIdeal.ker W.evalHom.toRingHom := by
      rw [TwoSidedIdeal.span_le]
      intro z hz
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hz.2
    have hker := hle hdiff_mem
    rwa [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hker
  have hsum_eval0 : ∑ i ∈ S_fin, v i * W.evalHom (y i) = 0 := by
    rw [map_sub, hx0, zero_sub, neg_eq_zero, map_sum] at hdiff_eval
    simpa [map_mul, hv_hat_eval] using hdiff_eval
  exact ⟨S_fin, y, hy_deg, hdiff_mem, hsum_eval0⟩

private lemma rightSIndep_eval_tail_zero
    {K Alph Z : Type*} [Field K] {r : ℕ}
    {I_idx : Type*} (v : I_idx → FreeAlgebra K (Alph ⊕ (Z × Fin r)))
    (hv_deg : ∀ i, markerPartB 1 (v i) = v i)
    (hindep : ∀ (S_fin : Finset I_idx) (s : I_idx → FreeAlgebra K Alph),
      ∑ i ∈ S_fin, v i * embedTapeB (s i) = 0 → ∀ i ∈ S_fin, s i = 0)
    (m : ℕ) (S_fin : Finset I_idx)
    (z : I_idx → FreeAlgebra K (Alph ⊕ (Z × Fin r)))
    (hz_deg : ∀ i, markerPartB (m + 1) (z i) = z i)
    (hsum0 : ∑ i ∈ S_fin, v i * z i = 0) :
    ∀ i ∈ S_fin, z i = 0 := by
  classical
  obtain ⟨BR, q, hz_eq⟩ : ∃ (BR : Finset ((Z × Fin r) × List (Alph ⊕ (Z × Fin r))))
      (q : I_idx → ((Z × Fin r) × List (Alph ⊕ (Z × Fin r))) → FreeAlgebra K Alph),
      ∀ i ∈ S_fin,
        z i = ∑ p ∈ BR, embedTapeB (q i p) *
          (FreeAlgebra.ι K (Sum.inr p.1) * evalWord p.2) := by
    have z_decomp : ∀ (i : I_idx) (w : (toMA (z i)).coeff.support),
        ∃ (u : List Alph) (b : Z × Fin r) (rest : List (Alph ⊕ (Z × Fin r))),
          splitFirstInr (FreeMonoid.toList w.1) = some (u, b, rest) := by
      intro i ⟨w, hw⟩
      have hm_w : markerDegB (FreeMonoid.toList w) = m + 1 :=
        forall_of_gradeProj_eq_self (hz_deg i) _
          (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
      have hpos : 0 < inrCount (FreeMonoid.toList w) := by
        change 0 < markerDegB (FreeMonoid.toList w); omega
      rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos) with
        ⟨⟨u, b, rest⟩, hsp⟩
      exact ⟨u, b, rest, hsp.symm⟩
    choose prefOf bOf restOf hz_sp using z_decomp
    let pairOf : ∀ i : I_idx, (toMA (z i)).coeff.support →
        (Z × Fin r) × List (Alph ⊕ (Z × Fin r)) := fun i w => (bOf i w, restOf i w)
    let BR₀ : Finset ((Z × Fin r) × List (Alph ⊕ (Z × Fin r))) :=
      S_fin.biUnion fun i => (toMA (z i)).coeff.support.attach.image (pairOf i)
    let q₀ : I_idx → ((Z × Fin r) × List (Alph ⊕ (Z × Fin r))) → FreeAlgebra K Alph := fun i p =>
      ∑ w ∈ (toMA (z i)).coeff.support.attach with pairOf i w = p,
        (toMA (z i)).coeff w.1 • evalWord (prefOf i w)
    refine ⟨BR₀, q₀, fun i hi => ?_⟩
    calc
      z i = ∑ w ∈ (toMA (z i)).coeff.support,
            (toMA (z i)).coeff w • evalWord (FreeMonoid.toList w) :=
          (sum_coeff_evalWord (z i)).symm
      _ = ∑ w ∈ (toMA (z i)).coeff.support.attach,
            (toMA (z i)).coeff w.1 •
              (embedTapeB (evalWord (prefOf i w)) *
                (FreeAlgebra.ι K (Sum.inr (pairOf i w).1) * evalWord (pairOf i w).2)) := by
          rw [← Finset.sum_attach (toMA (z i)).coeff.support]
          refine Finset.sum_congr rfl fun w _ => ?_
          congr 1
          have hlist := (splitFirstInr_eq_some_iff _ _ _ _).mp (hz_sp i w)
          rw [hlist, evalWord_append, evalWord_append, embedTapeB_evalWord,
            evalWord_singleton, mul_assoc]
      _ = ∑ p ∈ BR₀,
            ∑ w ∈ (toMA (z i)).coeff.support.attach with pairOf i w = p,
              (toMA (z i)).coeff w.1 •
                (embedTapeB (evalWord (prefOf i w)) *
                  (FreeAlgebra.ι K (Sum.inr (pairOf i w).1) * evalWord (pairOf i w).2)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := (toMA (z i)).coeff.support.attach)
            (t := BR₀) (g := pairOf i) (fun w hw =>
              Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hw⟩)]
      _ = ∑ p ∈ BR₀, embedTapeB (q₀ i p) *
            (FreeAlgebra.ι K (Sum.inr p.1) * evalWord p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [q₀, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [(Finset.mem_filter.mp hw).2]
  have hbig : ∑ p ∈ BR, (∑ i ∈ S_fin, v i * embedTapeB (q i p)) *
      (FreeAlgebra.ι K (Sum.inr p.1) * evalWord p.2) = 0 := by
    calc
      ∑ p ∈ BR, (∑ i ∈ S_fin, v i * embedTapeB (q i p)) *
          (FreeAlgebra.ι K (Sum.inr p.1) * evalWord p.2)
        = ∑ p ∈ BR, ∑ i ∈ S_fin,
            v i * (embedTapeB (q i p) * (FreeAlgebra.ι K (Sum.inr p.1) * evalWord p.2)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
      _ = ∑ i ∈ S_fin, ∑ p ∈ BR,
            v i * (embedTapeB (q i p) * (FreeAlgebra.ι K (Sum.inr p.1) * evalWord p.2)) :=
            Finset.sum_comm
      _ = ∑ i ∈ S_fin, v i * z i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.mul_sum, ← hz_eq i hi]
      _ = 0 := hsum0
  have hq_sum0 : ∀ p ∈ BR, ∑ i ∈ S_fin, v i * embedTapeB (q i p) = 0 := by
    intro p₀ hp₀
    apply ext_coeff
    intro u
    rw [coeff_zero]
    by_cases hu : inrCount u = 1
    · have hcoeff := congrArg (coeff (u ++ [Sum.inr p₀.1] ++ p₀.2)) hbig
      rw [coeff_zero, coeff_sum] at hcoeff
      have hterm : ∀ p ∈ BR,
          coeff (u ++ [Sum.inr p₀.1] ++ p₀.2)
            ((∑ i ∈ S_fin, v i * embedTapeB (q i p)) *
              (FreeAlgebra.ι K (Sum.inr p.1) * evalWord p.2)) =
          if p = p₀ then coeff u (∑ i ∈ S_fin, v i * embedTapeB (q i p₀)) else 0 := by
        intro p _
        have hm1 : gradeProj inrCount 1 (∑ i ∈ S_fin, v i * embedTapeB (q i p)) =
            ∑ i ∈ S_fin, v i * embedTapeB (q i p) := by
          change markerPartB 1 (∑ i ∈ S_fin, v i * embedTapeB (q i p)) =
            ∑ i ∈ S_fin, v i * embedTapeB (q i p)
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ =>
            markerPartB_mul_of_add rfl (hv_deg i) (markerPartB_embedTapeB (q i p))
        rw [coeff_mul_inr_evalWord hm1 hu p₀.1 p.1 p₀.2 p.2]
        by_cases hp : p = p₀
        · subst hp; simp
        · rw [ite_eq_right (fun h => hp (Prod.ext h.1 h.2)), ite_eq_right hp]
      rw [Finset.sum_congr rfl hterm] at hcoeff
      simpa [hp₀] using hcoeff
    · have hm1 : gradeProj inrCount 1 (∑ i ∈ S_fin, v i * embedTapeB (q i p₀)) =
          ∑ i ∈ S_fin, v i * embedTapeB (q i p₀) := by
        change markerPartB 1 (∑ i ∈ S_fin, v i * embedTapeB (q i p₀)) =
          ∑ i ∈ S_fin, v i * embedTapeB (q i p₀)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ =>
          markerPartB_mul_of_add rfl (hv_deg i) (markerPartB_embedTapeB (q i p₀))
      by_contra hnz
      exact hu (forall_of_gradeProj_eq_self hm1 u hnz)
  have hq0 : ∀ p ∈ BR, ∀ i ∈ S_fin, q i p = 0 := fun p hp =>
    hindep S_fin (fun i => q i p) (hq_sum0 p hp)
  intro i hi
  rw [hz_eq i hi]
  exact Finset.sum_eq_zero fun p hp => by rw [hq0 p hp i hi, map_zero, zero_mul]

private lemma ker_eval_markerDeg_mem_span
    {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {I_idx : Type*} (v : I_idx → FreeAlgebra K (Alph ⊕ (Z × Fin r)))
    (v_hat : I_idx → FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)))
    (hv_hat_deg : ∀ i, markerPartA 1 (v_hat i) = v_hat i)
    (hv_hat_eval : ∀ i, W.evalHom (v_hat i) = v i)
    (hv_deg : ∀ i, markerPartB 1 (v i) = v i)
    (hspan : ∀ x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)), markerPartA 1 x = x →
      ∃ (S_fin : Finset I_idx) (s : I_idx → FreeAlgebra K Alph),
        W.evalHom x = ∑ i ∈ S_fin, v i * embedTapeB (s i))
    (hindep : ∀ (S_fin : Finset I_idx) (s : I_idx → FreeAlgebra K Alph),
      ∑ i ∈ S_fin, v i * embedTapeB (s i) = 0 → ∀ i ∈ S_fin, s i = 0) :
    ∀ (k : ℕ) (x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))),
      markerPartA k x = x → W.evalHom x = 0 →
      x ∈ TwoSidedIdeal.span { x | markerPartA 1 x = x ∧ W.evalHom x = 0 } := by
  intro k
  induction k with
  | zero =>
    intro x hx1 hx0
    obtain ⟨s, rfl⟩ := exists_embedTapeA_of_markerPartA_zero hx1
    rw [evalHom_embedTapeA] at hx0
    have hs0 : s = 0 := embedTapeB_injective (hx0.trans (map_zero _).symm)
    rw [hs0, map_zero]
    exact TwoSidedIdeal.zero_mem _
  | succ k ih =>
    cases k with
    | zero =>
      intro x hx1 hx0
      exact TwoSidedIdeal.subset_span ⟨hx1, hx0⟩
    | succ m =>
      intro x hx1 hx0
      obtain ⟨S_fin, y, hy_deg, hdiff_mem, hsum_eval0⟩ :=
        ker_eval_markerDeg_split_step W v v_hat hv_hat_deg hv_hat_eval hspan m x hx1 hx0
      have hz_deg : ∀ i, markerPartB (m + 1) (W.evalHom (y i)) = W.evalHom (y i) := fun i => by
        rw [markerPartB_evalHom, hy_deg i]
      have hy_eval0 : ∀ i ∈ S_fin, W.evalHom (y i) = 0 :=
        rightSIndep_eval_tail_zero v hv_deg hindep m S_fin (fun i => W.evalHom (y i)) hz_deg hsum_eval0
      have hy_mem : ∀ i ∈ S_fin, y i ∈
          TwoSidedIdeal.span { z | markerPartA 1 z = z ∧ W.evalHom z = 0 } := fun i hi =>
        ih (y i) (hy_deg i) (hy_eval0 i hi)
      have hsum_mem : ∑ i ∈ S_fin, v_hat i * y i ∈
          TwoSidedIdeal.span { z | markerPartA 1 z = z ∧ W.evalHom z = 0 } :=
        twoSidedIdeal_sum_mem _ _ _ fun i hi => TwoSidedIdeal.mul_mem_left _ _ _ (hy_mem i hi)
      simpa using (TwoSidedIdeal.span { z | markerPartA 1 z = z ∧ W.evalHom z = 0 }).add_mem
        hdiff_mem hsum_mem

theorem ker_eval_eq_span_oneMarker
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    TwoSidedIdeal.ker W.evalHom.toRingHom =
      TwoSidedIdeal.span { x | markerPartA 1 x = x ∧ W.evalHom x = 0 } := by
  apply le_antisymm
  swap
  · rw [TwoSidedIdeal.span_le]
    intro x hx
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact hx.2
  · obtain ⟨I_idx, v, v_hat, hv_hat_deg, hv_hat_eval, hv_deg, hspan, hindep⟩ :=
      exists_rightSBasis_oneMarkerImage W
    intro x hx
    rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hx
    rw [← sum_gradeProj (deg := markerDegA) inrCount_le_length x]
    refine twoSidedIdeal_sum_mem _ _ _ fun k _ =>
      ker_eval_markerDeg_mem_span W v v_hat hv_hat_deg hv_hat_eval hv_deg hspan hindep
        k (markerPartA k x) (gradeProj_idem _ _ _)
        (((evalHom_eq_zero_iff_forall_markerPartA W x).mp hx) k)

end KernelGeneration

/-! ### 3. Edge Representation, Incidence-Column Balance, and Simple-Cycle Decomposition -/

section CycleDecomposition
open scoped Classical Matrix

def edgeToWord {Alph RuleIdx : Type*} {r : ℕ}
    (e : List Alph × RuleIdx × List Alph) (j : Fin r) :
    List (Alph ⊕ (RuleIdx × Fin r)) :=
  e.1.map Sum.inl ++ [Sum.inr (e.2.1, j)] ++ e.2.2.map Sum.inl

def cfgWord {Alph Z : Type*} {r : ℕ}
    (cfg : OneMarkerCfg Alph Z) (i : Fin r) :
    List (Alph ⊕ (Z × Fin r)) :=
  cfg.left.map Sum.inl ++ [Sum.inr (cfg.marker, i)] ++ cfg.right.map Sum.inl

lemma edgeToWord_inj {Alph RuleIdx : Type*} {r : ℕ}
    {e₁ e₂ : List Alph × RuleIdx × List Alph} {j₁ j₂ : Fin r}
    (h : edgeToWord e₁ j₁ = edgeToWord e₂ j₂) : e₁ = e₂ ∧ j₁ = j₂ := by
  rcases e₁ with ⟨u₁, ρ₁, v₁⟩
  rcases e₂ with ⟨u₂, ρ₂, v₂⟩
  have h1 := (splitFirstInr_eq_some_iff (edgeToWord (u₁, ρ₁, v₁) j₁) u₁ (ρ₁, j₁) (v₁.map Sum.inl)).mpr rfl
  have h2 := (splitFirstInr_eq_some_iff (edgeToWord (u₂, ρ₂, v₂) j₂) u₂ (ρ₂, j₂) (v₂.map Sum.inl)).mpr rfl
  rw [← h, h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, hv⟩
  have hv' := List.map_injective_iff.mpr Sum.inl_injective hv
  subst hv'
  exact ⟨rfl, rfl⟩

lemma cfgWord_inj {Alph Z : Type*} {r : ℕ}
    {c₁ c₂ : OneMarkerCfg Alph Z} {i₁ i₂ : Fin r}
    (h : cfgWord c₁ i₁ = cfgWord c₂ i₂) : c₁ = c₂ ∧ i₁ = i₂ := by
  rcases c₁ with ⟨l₁, z₁, r₁⟩
  rcases c₂ with ⟨l₂, z₂, r₂⟩
  have h1 := (splitFirstInr_eq_some_iff (cfgWord ⟨l₁, z₁, r₁⟩ i₁) l₁ (z₁, i₁) (r₁.map Sum.inl)).mpr rfl
  have h2 := (splitFirstInr_eq_some_iff (cfgWord ⟨l₂, z₂, r₂⟩ i₂) l₂ (z₂, i₂) (r₂.map Sum.inl)).mpr rfl
  rw [← h, h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, ⟨rfl, rfl⟩, hr⟩
  have hr' := List.map_injective_iff.mpr Sum.inl_injective hr
  subst hr'
  exact ⟨rfl, rfl⟩

noncomputable def edgeToA₁ {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (e : List Alph × RuleIdx × List Alph) (v : Fin r → K) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) :=
  ∑ j : Fin r, v j • evalWord (edgeToWord e j)

noncomputable def edgeSum {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (x : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) :=
  x.sum edgeToA₁

lemma markerPartA_edgeToA₁ {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (e : List Alph × RuleIdx × List Alph) (v : Fin r → K) :
    markerPartA (K := K) 1 (edgeToA₁ e v) = edgeToA₁ e v := by
  apply gradeProj_eq_self_of_forall
  intro w hw
  simp only [edgeToA₁, coeff_sum, coeff_smul, coeff_evalWord] at hw
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  split_ifs at hj with heq
  · subst heq
    simp [markerDegA, edgeToWord, inrCount_append]
  · simp at hj

lemma markerPartA_edgeSum {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (x : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)) :
    markerPartA 1 (edgeSum x) = edgeSum x := by
  unfold edgeSum Finsupp.sum
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => markerPartA_edgeToA₁ e (x e)

lemma coeff_edgeToWord_edgeToA₁ {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (e₁ e₂ : List Alph × RuleIdx × List Alph) (j : Fin r) (v : Fin r → K) :
    coeff (edgeToWord e₁ j) (edgeToA₁ e₂ v) = if e₂ = e₁ then v j else 0 := by
  simp only [edgeToA₁, coeff_sum, coeff_smul, coeff_evalWord]
  by_cases he : e₂ = e₁
  · subst he
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      rw [ite_eq_right]
      · simp
      · intro h
        exact hne (edgeToWord_inj h).2
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro j' _
    rw [ite_eq_right]
    · simp
    · intro h
      exact he (edgeToWord_inj h).1

lemma coeff_edgeToWord_edgeSum {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (e : List Alph × RuleIdx × List Alph) (j : Fin r)
    (x : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)) :
    coeff (edgeToWord e j) (edgeSum x) = x e j := by
  unfold edgeSum Finsupp.sum
  rw [coeff_sum]
  by_cases he : e ∈ x.support
  · rw [Finset.sum_eq_single e]
    · rw [coeff_edgeToWord_edgeToA₁, ite_eq_left rfl]
    · intro e' _ hne
      rw [coeff_edgeToWord_edgeToA₁, ite_eq_right hne]
    · intro hnot
      exact absurd he hnot
  · rw [Finsupp.notMem_support_iff.mp he]
    apply Finset.sum_eq_zero
    intro e' he'
    rw [coeff_edgeToWord_edgeToA₁, ite_eq_right]
    intro heq
    subst heq
    exact he he'

lemma edgeSum_injective {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ} :
    Function.Injective (edgeSum (K := K) (Alph := Alph) (RuleIdx := RuleIdx) (r := r)) := by
  intro x y h
  ext e j
  have := congrArg (coeff (edgeToWord e j)) h
  rwa [coeff_edgeToWord_edgeSum, coeff_edgeToWord_edgeSum] at this

lemma edgeSum_add {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (x y : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)) :
    edgeSum (x + y) = edgeSum x + edgeSum y := by
  apply ext_coeff
  intro w
  by_cases hw : ∃ e j, w = edgeToWord e j
  · rcases hw with ⟨e, j, rfl⟩
    simp [coeff_add, coeff_edgeToWord_edgeSum]
  · have hzero : ∀ z : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K),
        coeff w (edgeSum z) = 0 := by
      intro z
      unfold edgeSum Finsupp.sum
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro e _
      simp only [edgeToA₁, coeff_sum, coeff_smul, coeff_evalWord]
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right]
      · simp
      · intro heq; exact hw ⟨e, j, heq.symm⟩
    rw [coeff_add, hzero (x + y), hzero x, hzero y, add_zero]

lemma edgeSum_zero {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ} :
    edgeSum (0 : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)) = 0 := by
  simp [edgeSum]

lemma edgeSum_single {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    (e : List Alph × RuleIdx × List Alph) (v : Fin r → K) :
    edgeSum (Finsupp.single e v) = edgeToA₁ e v := by
  apply ext_coeff
  intro w
  by_cases hw : ∃ e' j', w = edgeToWord e' j'
  · rcases hw with ⟨e', j', rfl⟩
    rw [coeff_edgeToWord_edgeSum, coeff_edgeToWord_edgeToA₁, Finsupp.single_apply]
    split_ifs with h1 h2 <;> simp_all
  · have h1 : coeff w (edgeSum (Finsupp.single e v)) = 0 := by
      unfold edgeSum Finsupp.sum
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro e' _
      simp only [edgeToA₁, coeff_sum, coeff_smul, coeff_evalWord]
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right]
      · simp
      · intro heq; exact hw ⟨e', j, heq.symm⟩
    have h2 : coeff w (edgeToA₁ e v) = 0 := by
      simp only [edgeToA₁, coeff_sum, coeff_smul, coeff_evalWord]
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right]
      · simp
      · intro heq; exact hw ⟨e, j, heq.symm⟩
    rw [h1, h2]

lemma edgeSum_sum {K Alph RuleIdx ι : Type*} [CommSemiring K] {r : ℕ}
    (s : Finset ι) (f : ι → (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)) :
    edgeSum (∑ i ∈ s, f i) = ∑ i ∈ s, edgeSum (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [edgeSum_zero]
  | @insert i s hi ih => simp [Finset.sum_insert hi, edgeSum_add, ih]

lemma edgeSum_sub {K Alph RuleIdx : Type*} [CommRing K] {r : ℕ}
    (x y : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)) :
    edgeSum (x - y) = edgeSum x - edgeSum y := by
  apply eq_sub_of_add_eq
  rw [← edgeSum_add, sub_add_cancel]

lemma exists_edgeSum_eq_of_markerPartA_one {K Alph RuleIdx : Type*} [CommSemiring K] {r : ℕ}
    {f : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))} (hf : markerPartA 1 f = f) :
    ∃ x : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K), edgeSum x = f := by
  let suppWords := (toMA f).coeff.support
  have hw_decomp : ∀ w : suppWords,
      ∃ (u : List Alph) (ρ : RuleIdx) (j : Fin r) (v : List Alph),
        FreeMonoid.toList w.1 = edgeToWord (u, ρ, v) j := by
    intro ⟨w, hw⟩
    have hm : markerDegA (FreeMonoid.toList w) = 1 :=
      forall_of_gradeProj_eq_self hf _ (by simpa [coeff] using Finsupp.mem_support_iff.mp hw)
    have hpos : 0 < inrCount (FreeMonoid.toList w) := by
      change 0 < markerDegA (FreeMonoid.toList w); omega
    rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos) with
      ⟨⟨u, b, rest⟩, hsp⟩
    have hr0 : inrCount rest = 0 := by
      have hcnt := inrCount_eq_of_splitFirstInr hsp.symm
      change markerDegA (FreeMonoid.toList w) = inrCount rest + 1 at hcnt
      omega
    have hrest : ∃ v : List Alph, rest = v.map Sum.inl := by
      clear hw hm hpos hsp
      induction rest with
      | nil => exact ⟨[], rfl⟩
      | cons a rest ih =>
        cases a with
        | inl a => obtain ⟨v, hv⟩ := ih hr0; exact ⟨a :: v, by simp [hv]⟩
        | inr _ => simp at hr0
    obtain ⟨v, hv⟩ := hrest
    refine ⟨u, b.1, b.2, v, ?_⟩
    rw [(splitFirstInr_eq_some_iff _ _ _ _).mp hsp.symm, hv]
    rfl
  let edgeOf : suppWords → List Alph × RuleIdx × List Alph := fun w =>
    ((hw_decomp w).choose, (hw_decomp w).choose_spec.choose,
      (hw_decomp w).choose_spec.choose_spec.choose_spec.choose)
  let S : Finset (List Alph × RuleIdx × List Alph) := suppWords.attach.image edgeOf
  let xFun : (List Alph × RuleIdx × List Alph) → Fin r → K := fun e j => coeff (edgeToWord e j) f
  have hx_supp : ∀ e, xFun e ≠ 0 → e ∈ S := by
    intro e he
    have hj : ∃ j, xFun e j ≠ 0 := by
      by_contra h0
      apply he
      ext j
      push Not at h0
      exact h0 j
    obtain ⟨j, hje⟩ := hj
    have hmem : FreeMonoid.ofList (edgeToWord e j) ∈ suppWords :=
      Finsupp.mem_support_iff.mpr hje
    refine Finset.mem_image.mpr ⟨⟨FreeMonoid.ofList (edgeToWord e j), hmem⟩,
      Finset.mem_attach suppWords _, ?_⟩
    have hsp := (hw_decomp ⟨FreeMonoid.ofList (edgeToWord e j), hmem⟩).choose_spec.choose_spec.choose_spec.choose_spec
    exact (edgeToWord_inj hsp.symm).1
  let x : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K) :=
    Finsupp.onFinset S xFun hx_supp
  refine ⟨x, ?_⟩
  apply ext_coeff
  intro w
  by_cases hw : markerDegA w = 1
  · have hpos : 0 < inrCount w := by rw [markerDegA] at hw; omega
    rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos) with
      ⟨⟨u, b, rest⟩, hsp⟩
    have hr0 : inrCount rest = 0 := by
      have hcnt := inrCount_eq_of_splitFirstInr hsp.symm
      change markerDegA w = inrCount rest + 1 at hcnt
      omega
    have hrest : ∃ v : List Alph, rest = v.map Sum.inl := by
      clear hsp hw hpos
      induction rest with
      | nil => exact ⟨[], rfl⟩
      | cons a rest ih =>
        cases a with
        | inl a => obtain ⟨v, hv⟩ := ih hr0; exact ⟨a :: v, by simp [hv]⟩
        | inr _ => simp at hr0
    obtain ⟨v, hv⟩ := hrest
    have hweq : w = edgeToWord (u, b.1, v) b.2 := by
      rw [(splitFirstInr_eq_some_iff _ _ _ _).mp hsp.symm, hv]; rfl
    rw [hweq, coeff_edgeToWord_edgeSum]
    rfl
  · have hzf : coeff w f = 0 := by
      by_contra hnz
      exact hw (forall_of_gradeProj_eq_self hf w hnz)
    have hzx : coeff w (edgeSum x) = 0 := by
      by_contra hnz
      exact hw (forall_of_gradeProj_eq_self (markerPartA_edgeSum x) w hnz)
    rw [hzf, hzx]

lemma evalHom_edgeToWord {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) (j : Fin r) :
    W.evalHom (evalWord (edgeToWord e j)) =
      evalWord (cfgWord (W.source e) j) -
        ∑ i : Fin r, (W.weight e.2.1 i j) • evalWord (cfgWord (W.target e) i) := by
  have hpat : ∀ (pat : OneMarkerPattern Alph Z) (i : Fin r) (u v : List Alph),
      evalWord (u.map Sum.inl) *
        (if pat.markerRight then
          FreeAlgebra.ι K (Sum.inl pat.tape) * FreeAlgebra.ι K (Sum.inr (pat.marker, i))
        else
          FreeAlgebra.ι K (Sum.inr (pat.marker, i)) * FreeAlgebra.ι K (Sum.inl pat.tape)) *
        evalWord (v.map Sum.inl) =
      evalWord (cfgWord (if pat.markerRight then ⟨u ++ [pat.tape], pat.marker, v⟩
        else ⟨u, pat.marker, pat.tape :: v⟩) i) := by
    intro pat i u v
    cases hmr : pat.markerRight <;>
      simp [cfgWord, evalWord_append, evalWord_cons, mul_assoc]
  rw [edgeToWord, evalWord_append, evalWord_append, map_mul, map_mul, evalWord_singleton,
    ← embedTapeA_evalWord, ← embedTapeA_evalWord, evalHom_embedTapeA, evalHom_embedTapeA,
    embedTapeB_evalWord, embedTapeB_evalWord]
  simp only [WeightedRewriteSystem.evalHom, FreeAlgebra.lift_ι_apply,
    WeightedRewriteSystem.diffPoly, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
  congr 1
  · exact hpat (W.lhs e.2.1) j e.1 e.2.2
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact hpat (W.rhs e.2.1) i e.1 e.2.2

lemma evalHom_edgeToA₁ {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (e : List Alph × RuleIdx × List Alph) (v : Fin r → K) :
    W.evalHom (edgeToA₁ e v) =
      (∑ i : Fin r, v i • evalWord (cfgWord (W.source e) i)) -
        ∑ i : Fin r, ((W.weight e.2.1 *ᵥ v) i) • evalWord (cfgWord (W.target e) i) := by
  simp only [edgeToA₁, map_sum, map_smul, evalHom_edgeToWord, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul, Finset.sum_smul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (v j) _]

lemma coeff_cfgWord_evalHom_edgeSum {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (x : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K))
    (cfg : OneMarkerCfg Alph Z) (i : Fin r) :
    coeff (cfgWord cfg i) (W.evalHom (edgeSum x)) =
      (∑ e ∈ x.support with W.source e = cfg, x e i) -
        ∑ e ∈ x.support with W.target e = cfg, (W.weight e.2.1 *ᵥ x e) i := by
  unfold edgeSum Finsupp.sum
  rw [map_sum, coeff_sum]
  simp_rw [evalHom_edgeToA₁, coeff_sub, coeff_sum, coeff_smul, coeff_evalWord]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hsrc : W.source e = cfg
    · rw [ite_eq_left hsrc, Finset.sum_eq_single i]
      · simp [hsrc]
      · intro j _ hne
        rw [ite_eq_right]
        · simp
        · intro h
          exact hne (cfgWord_inj h).2
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · rw [ite_eq_right hsrc]
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right]
      · simp
      · intro h
        exact hsrc (cfgWord_inj h).1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases htgt : W.target e = cfg
    · rw [ite_eq_left htgt, Finset.sum_eq_single i]
      · simp [htgt]
      · intro j _ hne
        rw [ite_eq_right]
        · simp
        · intro h
          exact hne (cfgWord_inj h).2
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    · rw [ite_eq_right htgt]
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right]
      · simp
      · intro h
        exact htgt (cfgWord_inj h).1

lemma evalHom_edgeSum_eq_zero_iff {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (x : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)) :
    W.evalHom (edgeSum x) = 0 ↔
      ∀ cfg : OneMarkerCfg Alph Z, ∀ i : Fin r,
        (∑ e ∈ x.support with W.source e = cfg, x e i) =
          ∑ e ∈ x.support with W.target e = cfg, (W.weight e.2.1 *ᵥ x e) i := by
  constructor
  · intro h cfg i
    have := congrArg (coeff (cfgWord cfg i)) h
    rw [coeff_cfgWord_evalHom_edgeSum, coeff_zero, sub_eq_zero] at this
    exact this
  · intro h
    unfold edgeSum Finsupp.sum
    rw [map_sum]
    simp_rw [evalHom_edgeToA₁]
    apply ext_coeff
    intro w
    rw [coeff_zero]
    by_cases hw : ∃ cfg i, w = cfgWord cfg i
    · rcases hw with ⟨cfg, i, rfl⟩
      have h0 := h cfg i
      have h1 := coeff_cfgWord_evalHom_edgeSum W x cfg i
      unfold edgeSum Finsupp.sum at h1
      rw [map_sum] at h1
      simp_rw [evalHom_edgeToA₁] at h1
      rw [h1, h0, sub_self]
    · rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro e _
      rw [coeff_sub, coeff_sum, coeff_sum]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
      · intro i _; rw [coeff_smul, coeff_evalWord, ite_eq_right]; simp; exact fun heq => hw ⟨_, i, heq.symm⟩
      · intro i _; rw [coeff_smul, coeff_evalWord, ite_eq_right]; simp; exact fun heq => hw ⟨_, i, heq.symm⟩

lemma cycleProduct_cons {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (ρ : RuleIdx) (rs : List RuleIdx) :
    W.cycleProduct (ρ :: rs) =
      rs.foldl (fun acc ρ' => W.weight ρ' * acc) (W.weight ρ) := by
  simp [WeightedRewriteSystem.cycleProduct]

lemma cycleProduct_concat {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (rs : List RuleIdx) (ρ : RuleIdx) :
    W.cycleProduct (rs ++ [ρ]) = W.weight ρ * W.cycleProduct rs := by
  simp [WeightedRewriteSystem.cycleProduct, List.foldl_append]

def walkVec {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) : ℕ → (Fin r → K)
  | 0 => v
  | t + 1 =>
    match c[t]? with
    | some e => W.weight e.2.1 *ᵥ walkVec W c v t
    | none => walkVec W c v t

private lemma walkVec_len {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) (t : ℕ) (ht : t ≤ c.length) :
    walkVec W c v t = W.cycleProduct ((c.take t).map fun e => e.2.1) *ᵥ v := by
  induction t with
  | zero =>
    simp [walkVec, WeightedRewriteSystem.cycleProduct]
  | succ t ih =>
    have hlt : t < c.length := Nat.lt_of_succ_le ht
    have hget : c[t]? = some c[t] := List.getElem?_eq_getElem hlt
    rw [walkVec, hget]
    dsimp only
    rw [ih (Nat.le_of_lt hlt)]
    have htake : c.take (t + 1) = c.take t ++ [c[t]] := by
      rw [List.take_add_one, hget, Option.toList_some]
    rw [htake, List.map_append, List.map_singleton, cycleProduct_concat, Matrix.mulVec_mulVec]

noncomputable def cycleFinsupp {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) :
    (List Alph × RuleIdx × List Alph) →₀ (Fin r → K) :=
  ∑ t : Fin c.length, Finsupp.single c[t] (walkVec W c v t)

private lemma cycleFinsupp_apply_of_nodup {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : c.Nodup) (v : Fin r → K) :
    (∀ t (ht : t < c.length), cycleFinsupp W c v c[t] = walkVec W c v t) ∧
    (∀ e, e ∉ c → cycleFinsupp W c v e = 0) := by
  constructor
  · intro t ht
    unfold cycleFinsupp
    rw [sum_apply, Finset.sum_eq_single (⟨t, ht⟩ : Fin c.length)]
    · simp
    · intro t' _ hne
      rw [Finsupp.single_eq_of_ne]
      intro hEq
      change c[t] = c[t'.1] at hEq
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hc).mp hEq).symm)
    · intro hnot
      exact absurd (Finset.mem_univ (⟨t, ht⟩ : Fin c.length)) hnot
  · intro e he
    unfold cycleFinsupp
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    rw [Finsupp.single_eq_of_ne]
    intro hEq
    exact he (hEq ▸ List.getElem_mem t.2)

noncomputable def cycleElement {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) :
    FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) :=
  edgeSum (cycleFinsupp W c v)

lemma markerPartA_cycleElement {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K) :
    markerPartA 1 (cycleElement W c v) = cycleElement W c v :=
  markerPartA_edgeSum _

private lemma isCycle_getElem {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) :
    (∀ t (ht : t + 1 < c.length), W.target c[t] = W.source c[t + 1]) ∧
    (∀ (hne : c ≠ []),
      W.target (c[c.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) =
        W.source (c[0]'(List.length_pos_of_ne_nil hne))) := by
  rcases hc with ⟨hne, hfor⟩
  have hmem : ∀ p ∈ c.zip (c.tail ++ [c.head hne]), W.target p.1 = W.source p.2 :=
    List.forall_iff_forall_mem.mp hfor
  rcases c with _ | ⟨a, l⟩
  · exact absurd rfl hne
  · simp only [List.tail_cons, List.head_cons] at hmem
    constructor
    · intro t ht
      simp only [List.length_cons] at ht
      have htl : t < l.length := by omega
      have ht_zip : t < ((a :: l).zip (l ++ [a])).length := by simp; omega
      have hp := hmem _ (List.getElem_mem ht_zip)
      rw [List.getElem_zip] at hp
      simpa [List.getElem_append_left htl] using hp
    · intro _
      have ht_zip : l.length < ((a :: l).zip (l ++ [a])).length := by simp
      have hp := hmem _ (List.getElem_mem ht_zip)
      rw [List.getElem_zip] at hp
      simpa using hp

private lemma isCycle_of_getElem {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    {W : WeightedRewriteSystem K Alph Z RuleIdx r}
    {c : List (List Alph × RuleIdx × List Alph)} (hne : c ≠ [])
    (hlink : ∀ t (ht : t + 1 < c.length), W.target c[t] = W.source c[t + 1])
    (hwrap : W.target (c[c.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)) =
      W.source (c[0]'(List.length_pos_of_ne_nil hne))) :
    W.IsCycle c := by
  rcases c with _ | ⟨a, l⟩
  · exact absurd rfl hne
  · refine ⟨hne, List.forall_iff_forall_mem.mpr ?_⟩
    simp only [List.tail_cons, List.head_cons]
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
    have ht' : t < l.length + 1 := by simpa using ht
    rw [List.getElem_zip]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht') with hlt | heq
    · have hl := hlink t (by simp; omega)
      simpa [List.getElem_append_left hlt] using hl
    · subst heq
      simpa using hwrap

lemma evalHom_cycleElement_eq_zero {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    {v : Fin r → K} (hv : (1 - W.cycleProduct (c.map fun e => e.2.1)) *ᵥ v = 0) :
    W.evalHom (cycleElement W c v) = 0 := by
  have hnodup : c.Nodup := List.Nodup.of_map W.source hc.2
  have happ := cycleFinsupp_apply_of_nodup W hnodup v
  have hmem_supp : ∀ e, e ∈ (cycleFinsupp W c v).support → e ∈ c := by
    intro e he
    by_contra hnot
    exact (Finsupp.mem_support_iff.mp he) (happ.2 e hnot)
  have hne : c ≠ [] := hc.1.1
  have hpos_len : 0 < c.length := List.length_pos_of_ne_nil hne
  have hlink := (isCycle_getElem hc.1).1
  have hwrap := (isCycle_getElem hc.1).2 hne
  have hv_wrap : walkVec W c v c.length = v := by
    rw [walkVec_len W c v c.length le_rfl, List.take_length]
    have hsub : (1 - W.cycleProduct (c.map fun e => e.2.1)) *ᵥ v =
        v - W.cycleProduct (c.map fun e => e.2.1) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hsub, sub_eq_zero] at hv
    exact hv.symm
  let F : ℕ → FreeAlgebra K (Alph ⊕ (Z × Fin r)) := fun t =>
    if ht : t < c.length then
      ∑ i : Fin r, walkVec W c v t i • evalWord (cfgWord (W.source c[t]) i)
    else
      ∑ i : Fin r, walkVec W c v c.length i • evalWord (cfgWord (W.source (c[0]'hpos_len)) i)
  have hF0 : F 0 = ∑ i : Fin r, v i • evalWord (cfgWord (W.source (c[0]'hpos_len)) i) := by
    simp [F, hpos_len, walkVec]
  have hFlast : F c.length = F 0 := by
    simp [F, hpos_len, hv_wrap, walkVec]
  let g : ℕ → FreeAlgebra K (Alph ⊕ (Z × Fin r)) := fun t =>
    if ht : t < c.length then W.evalHom (edgeToA₁ c[t] (cycleFinsupp W c v c[t])) else 0
  have hsum_eq : W.evalHom (cycleElement W c v) =
      ∑ t ∈ Finset.range c.length, (F t - F (t + 1)) := by
    unfold cycleElement edgeSum Finsupp.sum
    rw [map_sum]
    have hsupp_eq : (cycleFinsupp W c v).support ⊆ c.toFinset := by
      intro e he
      exact List.mem_toFinset.mpr (hmem_supp e he)
    rw [Finset.sum_subset hsupp_eq]
    · have hlist_sum : ∑ e ∈ c.toFinset, W.evalHom (edgeToA₁ e (cycleFinsupp W c v e)) =
          ∑ t ∈ Finset.range c.length, g t := by
        symm
        calc
          ∑ t ∈ Finset.range c.length, g t
            = ∑ t : Fin c.length, g t.1 := (Fin.sum_univ_eq_sum_range g c.length).symm
          _ = ∑ t : Fin c.length, W.evalHom (edgeToA₁ c[t] (cycleFinsupp W c v c[t])) := by
                refine Finset.sum_congr rfl fun t _ => dite_eq_left t.2
          _ = ∑ e ∈ (Finset.univ.image (fun t : Fin c.length => c[t])),
                W.evalHom (edgeToA₁ e (cycleFinsupp W c v e)) := by
                rw [Finset.sum_image]
                intro t₁ _ t₂ _ hEq
                change c[t₁.1] = c[t₂.1] at hEq
                exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
          _ = ∑ e ∈ c.toFinset, W.evalHom (edgeToA₁ e (cycleFinsupp W c v e)) := by
                congr 1
                ext e
                simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
                  List.mem_iff_getElem]
                constructor
                · rintro ⟨t, rfl⟩; exact ⟨t.1, t.2, rfl⟩
                · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
      rw [hlist_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < c.length := Finset.mem_range.mp ht
      simp only [g, dite_eq_left hlt]
      rw [happ.1 t hlt, evalHom_edgeToA₁]
      have hFt : F t = ∑ i : Fin r, walkVec W c v t i • evalWord (cfgWord (W.source c[t]) i) :=
        dite_eq_left hlt
      have hFsucc : F (t + 1) =
          ∑ i : Fin r, (W.weight c[t].2.1 *ᵥ walkVec W c v t) i •
            evalWord (cfgWord (W.target c[t]) i) := by
        by_cases hlt1 : t + 1 < c.length
        · have hget : c[t]? = some c[t] := List.getElem?_eq_getElem hlt
          simp only [F, dite_eq_left hlt1, walkVec, hget, hlink t hlt1]
        · have heq : t + 1 = c.length := by omega
          have hget : c[t]? = some c[t] := List.getElem?_eq_getElem hlt
          have htl : t = c.length - 1 := by omega
          have hwrap' : W.target c[t] = W.source (c[0]'hpos_len) := by
            simp only [htl]; exact hwrap
          simp only [F, heq, lt_irrefl, ↓reduceDIte]
          rw [← heq, walkVec, hget]
          dsimp only
          rw [hwrap']
      rw [hFt, hFsucc]
    · intro e _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot]
      simp [edgeToA₁]
  rw [hsum_eq, Finset.sum_range_sub' F c.length, hFlast, sub_self]

lemma cycleElement_ne_zero {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    {v : Fin r → K} (hv : v ≠ 0) :
    cycleElement W c v ≠ 0 := by
  have hnodup : c.Nodup := List.Nodup.of_map W.source hc.2
  have hlen : 0 < c.length := List.length_pos_of_ne_nil hc.1.1
  have happ := (cycleFinsupp_apply_of_nodup W hnodup v).1 0 hlen
  intro h0
  have hfin0 : cycleFinsupp W c v = 0 := edgeSum_injective (h0.trans edgeSum_zero.symm)
  rw [hfin0] at happ
  exact hv (by simpa [walkVec] using happ.symm)

lemma cycleElement_mem_oneMarkerKer {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsSimpleCycle c)
    {v : Fin r → K} (hv : (1 - W.cycleProduct (c.map fun e => e.2.1)) *ᵥ v = 0) :
    cycleElement W c v ∈ oneMarkerKer W :=
  (mem_oneMarkerKer_iff W _).mpr ⟨markerPartA_cycleElement W c v, evalHom_cycleElement_eq_zero W hc hv⟩

private lemma extract_simpleCycle_from_edgeSum_ker {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {x : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)}
    (hx0 : W.evalHom (edgeSum x) = 0) (hxne : x ≠ 0) :
    ∃ (c : List (List Alph × RuleIdx × List Alph)) (v : Fin r → K),
      W.IsSimpleCycle c ∧ v ≠ 0 ∧
      (1 - W.cycleProduct (c.map fun e => e.2.1)) *ᵥ v = 0 ∧
      (∀ e ∈ c, e ∈ x.support ∧ cycleFinsupp W c v e = x e) := by
  let E₀ := x.support
  have hE₀_ne : E₀.Nonempty := Finsupp.support_nonempty_iff.mpr hxne
  have hbal := (evalHom_edgeSum_eq_zero_iff W x).mp hx0
  have hsrc_sub_tgt : E₀.image W.source ⊆ E₀.image W.target := by
    intro cfg hcfg
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hcfg
    have hbal_e := hbal (W.source e)
    have hLHS : ∀ i, (∑ e' ∈ E₀ with W.source e' = W.source e, x e' i) = x e i := by
      intro i
      rw [Finset.sum_eq_single e]
      · intro e' he' hne
        have hsrc' := (Finset.mem_filter.mp he').2
        exact absurd (hout hsrc') hne
      · intro hnot
        simp [he] at hnot
    have hx_ne : x e ≠ 0 := Finsupp.mem_support_iff.mp he
    obtain ⟨i, hi⟩ : ∃ i, x e i ≠ 0 := by
      by_contra h0; apply hx_ne; ext j; push Not at h0; exact h0 j
    have hRHS_ne : (∑ e' ∈ E₀ with W.target e' = W.source e, (W.weight e'.2.1 *ᵥ x e') i) ≠ 0 := by
      rw [← hbal_e i, hLHS i]; exact hi
    obtain ⟨e', he', _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hRHS_ne
    exact Finset.mem_image.mpr ⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
  have hcard_le : (E₀.image W.target).card ≤ (E₀.image W.source).card := by
    rw [Finset.card_image_of_injective E₀ hout]
    exact Finset.card_image_le
  have himg_eq : E₀.image W.source = E₀.image W.target :=
    Finset.eq_of_subset_of_card_le hsrc_sub_tgt hcard_le
  have htgt_inj : Set.InjOn W.target E₀ := by
    rw [← Finset.card_image_iff, ← himg_eq, Finset.card_image_of_injective E₀ hout]
  have hsucc_ex : ∀ e : E₀, ∃ e' : E₀, W.source e'.1 = W.target e.1 := by
    intro e
    have hmem : W.target e.1 ∈ E₀.image W.source := by
      rw [himg_eq]; exact Finset.mem_image_of_mem _ e.2
    obtain ⟨e', he', hEq⟩ := Finset.mem_image.mp hmem
    exact ⟨⟨e', he'⟩, hEq⟩
  let succ : E₀ → E₀ := fun e => (hsucc_ex e).choose
  have hsucc_spec : ∀ e : E₀, W.source (succ e).1 = W.target e.1 :=
    fun e => (hsucc_ex e).choose_spec
  have hsucc_inj : Function.Injective succ := by
    intro e₁ e₂ hEq
    have ht : W.target e₁.1 = W.target e₂.1 := by
      rw [← hsucc_spec e₁, ← hsucc_spec e₂, hEq]
    exact Subtype.ext (htgt_inj e₁.2 e₂.2 ht)
  have hsucc_vec : ∀ e : E₀, x (succ e).1 = W.weight e.1.2.1 *ᵥ x e.1 := by
    intro e
    ext i
    have hbal_e := hbal (W.source (succ e).1) i
    have hLHS : (∑ e' ∈ E₀ with W.source e' = W.source (succ e).1, x e' i) = x (succ e).1 i := by
      rw [Finset.sum_eq_single (succ e).1]
      · intro e' he' hne
        exact absurd (hout (Finset.mem_filter.mp he').2) hne
      · intro hnot
        simp [(succ e).2] at hnot
    have hRHS : (∑ e' ∈ E₀ with W.target e' = W.source (succ e).1, (W.weight e'.2.1 *ᵥ x e') i) =
        (W.weight e.1.2.1 *ᵥ x e.1) i := by
      rw [Finset.sum_eq_single e.1]
      · intro e' he' hne
        have ht1 := (Finset.mem_filter.mp he').2
        have ht2 : W.target e.1 = W.source (succ e).1 := (hsucc_spec e).symm
        exact absurd (htgt_inj (Finset.mem_filter.mp he').1 e.2 (ht1.trans ht2.symm)) hne
      · intro hnot
        simp [e.2, (hsucc_spec e).symm] at hnot
    rw [← hLHS, hbal_e, hRHS]
  let e₀ : E₀ := ⟨hE₀_ne.choose, hE₀_ne.choose_spec⟩
  have hret_ex : ∃ k : ℕ, 0 < k ∧ succ^[k] e₀ = e₀ := by
    have hinj_nat : ¬ Function.Injective (fun k : ℕ => succ^[k] e₀) := by
      intro hinj
      exact not_injective_infinite_finite (fun k : ℕ => succ^[k] e₀) hinj
    rw [Function.Injective] at hinj_nat
    push Not at hinj_nat
    obtain ⟨i, j, hij, hne⟩ := hinj_nat
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hadd : succ^[i] (succ^[j - i] e₀) = succ^[i] e₀ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hij.symm]
      exact hsucc_inj.iterate i hadd
    · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
      have hadd : succ^[j] (succ^[i - j] e₀) = succ^[j] e₀ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt), hij]
      exact hsucc_inj.iterate j hadd
  let ℓ := Nat.find hret_ex
  have hℓ_pos : 0 < ℓ := (Nat.find_spec hret_ex).1
  have hℓ_ret : succ^[ℓ] e₀ = e₀ := (Nat.find_spec hret_ex).2
  have hℓ_min : ∀ k, 0 < k → k < ℓ → succ^[k] e₀ ≠ e₀ := fun k hk hlt hEq =>
    Nat.find_min hret_ex hlt ⟨hk, hEq⟩
  let c : List (List Alph × RuleIdx × List Alph) :=
    (List.range ℓ).map (fun t => (succ^[t] e₀).1)
  have hc_len : c.length = ℓ := by simp [c]
  have hc_ne : c ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [hc_len, List.length_nil] at this
    omega
  have hc_cyc : W.IsCycle c := by
    refine isCycle_of_getElem hc_ne ?_ ?_
    · intro t ht
      have htl : t + 1 < ℓ := by omega
      simp only [c, List.getElem_map, List.getElem_range]
      rw [← hsucc_spec, Function.iterate_succ_apply']
    · have htl : c.length - 1 = ℓ - 1 := by rw [hc_len]
      simp only [c, htl, List.getElem_map, List.getElem_range]
      rw [← hsucc_spec, ← Function.iterate_succ_apply' succ (ℓ - 1) e₀,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hℓ_pos, hℓ_ret]
      rfl
  have hc_nodup : (c.map W.source).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    simp only [List.length_map, hc_len] at hi hj
    simp only [List.getElem_map, c, List.getElem_range] at hEq
    have hsub : succ^[i] e₀ = succ^[j] e₀ := Subtype.ext (hout hEq)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hadd : succ^[i] (succ^[j - i] e₀) = succ^[i] e₀ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hsub.symm]
      exact hℓ_min (j - i) (Nat.sub_pos_of_lt hlt) (by omega) (hsucc_inj.iterate i hadd)
    · rfl
    · exfalso
      have hadd : succ^[j] (succ^[i - j] e₀) = succ^[j] e₀ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt), hsub]
      exact hℓ_min (i - j) (Nat.sub_pos_of_lt hgt) (by omega) (hsucc_inj.iterate j hadd)
  have hc_simple : W.IsSimpleCycle c := ⟨hc_cyc, hc_nodup⟩
  have hwalk : ∀ t ≤ ℓ, walkVec W c (x e₀.1) t = x (succ^[t] e₀).1 := by
    intro t ht
    induction t with
    | zero => simp [walkVec]
    | succ t ih =>
      have ht' : t < ℓ := Nat.lt_of_succ_le ht
      have hget : c[t]? = some (succ^[t] e₀).1 := by
        rw [List.getElem?_eq_getElem (by omega)]
        simp [c]
      rw [walkVec, hget]
      dsimp only
      rw [ih (Nat.le_of_lt ht'), Function.iterate_succ_apply', hsucc_vec]
  have hker_vec : (1 - W.cycleProduct (c.map fun e => e.2.1)) *ᵥ x e₀.1 = 0 := by
    have hlen_walk := hwalk ℓ le_rfl
    have hc_take : c.take ℓ = c := by rw [← hc_len, List.take_length]
    rw [walkVec_len W c (x e₀.1) ℓ (by omega), hc_take, hℓ_ret] at hlen_walk
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hlen_walk, sub_self]
  refine ⟨c, x e₀.1, hc_simple, Finsupp.mem_support_iff.mp e₀.2, hker_vec, fun e he => ?_⟩
  simp only [c, List.mem_map, List.mem_range] at he
  rcases he with ⟨t, ht, rfl⟩
  refine ⟨(succ^[t] e₀).2, ?_⟩
  have hnodup : c.Nodup := List.Nodup.of_map W.source hc_nodup
  have happ := (cycleFinsupp_apply_of_nodup W hnodup (x e₀.1)).1 t (by omega)
  have hget : c[t]'(by omega) = (succ^[t] e₀).1 := by simp [c]
  rw [hget] at happ
  rw [happ, hwalk t (Nat.le_of_lt ht)]

private lemma oneMarker_decomp_cycles_aux {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne) :
    ∀ (n : ℕ) (f : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K)),
      f.support.card = n →
      W.evalHom (edgeSum f) = 0 →
      ∃ (L : List (Σ _ : List (List Alph × RuleIdx × List Alph), (Fin r → K))),
        (∀ p ∈ L, W.IsSimpleCycle p.1 ∧ p.2 ≠ 0 ∧
          (1 - W.cycleProduct (p.1.map fun e => e.2.1)) *ᵥ p.2 = 0 ∧
          (∀ e ∈ p.1, e ∈ f.support)) ∧
        (L.map (fun p => p.1)).Pairwise (fun c₁ c₂ =>
          Disjoint (c₁.map W.source).toFinset (c₂.map W.source).toFinset) ∧
        f = (L.map (fun p => cycleFinsupp W p.1 p.2)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hn hf0
    by_cases hf : f = 0
    · subst hf
      exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
    · obtain ⟨c, v, hc_simp, hv_ne, hv_ker, hc_mem⟩ :=
        extract_simpleCycle_from_edgeSum_ker W hout hf0 hf
      have hnodup : c.Nodup := List.Nodup.of_map W.source hc_simp.2
      have happ := cycleFinsupp_apply_of_nodup W hnodup v
      let f' := f - cycleFinsupp W c v
      have hsupp_sub : f'.support ⊆ f.support \ c.toFinset := by
        intro e he
        rw [Finset.mem_sdiff, List.mem_toFinset]
        have he_f' : f e - cycleFinsupp W c v e ≠ 0 := by
          simpa [f'] using Finsupp.mem_support_iff.mp he
        by_cases hec : e ∈ c
        · exfalso
          apply he_f'
          rw [(hc_mem e hec).2, sub_self]
        · refine ⟨Finsupp.mem_support_iff.mpr ?_, hec⟩
          rwa [happ.2 e hec, sub_zero] at he_f'
      have hc0_mem : c.head hc_simp.1.1 ∈ f.support :=
        (hc_mem _ (List.head_mem hc_simp.1.1)).1
      have hc0_not : c.head hc_simp.1.1 ∉ f'.support := by
        intro hmem
        have := (Finset.mem_sdiff.mp (hsupp_sub hmem)).2
        exact this (List.mem_toFinset.mpr (List.head_mem hc_simp.1.1))
      have hcard_lt : f'.support.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c.head hc_simp.1.1, hc0_mem, hc0_not⟩
        · exact hsupp_sub.trans Finset.sdiff_subset
      have hf'0 : W.evalHom (edgeSum f') = 0 := by
        rw [edgeSum_sub, map_sub, hf0, zero_sub, neg_eq_zero]
        exact evalHom_cycleElement_eq_zero W hc_simp hv_ker
      obtain ⟨L', hL'_prop, hL'_disj, hf'_sum⟩ :=
        ih f'.support.card hcard_lt f' rfl hf'0
      refine ⟨⟨c, v⟩ :: L', fun p hp => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hc_simp, hv_ne, hv_ker, fun e he => (hc_mem e he).1⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hL'_prop p hp'
          exact ⟨h1, h2, h3, fun e he => (Finset.mem_sdiff.mp (hsupp_sub (h4 e he))).1⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun c' hc' => ?_, hL'_disj⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc'
        rw [Finset.disjoint_left]
        intro cfg hcfg1 hcfg2
        rw [List.mem_toFinset, List.mem_map] at hcfg1 hcfg2
        rcases hcfg1 with ⟨e₁, he₁, rfl⟩
        rcases hcfg2 with ⟨e₂, he₂, heq⟩
        have he_eq : e₁ = e₂ := hout heq.symm
        subst he_eq
        have he_in := (hL'_prop p hp).2.2.2 e₁ he₂
        exact (Finset.mem_sdiff.mp (hsupp_sub he_in)).2 (List.mem_toFinset.mpr he₁)
      · rw [List.map_cons, List.sum_cons, ← hf'_sum]
        simp [f']

theorem oneMarker_decomp_cycles
    {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) (hout : W.outdegLeOne)
    {x : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r))}
    (hx1 : markerPartA 1 x = x) (hx0 : W.evalHom x = 0) :
    ∃ (L : List (Σ _ : List (List Alph × RuleIdx × List Alph), (Fin r → K))),
      (∀ p ∈ L, W.IsSimpleCycle p.1 ∧ p.2 ≠ 0 ∧
        (1 - W.cycleProduct (p.1.map fun e => e.2.1)) *ᵥ p.2 = 0) ∧
      (L.map (fun p => p.1)).Pairwise (fun c₁ c₂ =>
        Disjoint (c₁.map W.source).toFinset (c₂.map W.source).toFinset) ∧
      x = (L.map (fun p => cycleElement W p.1 p.2)).sum := by
  obtain ⟨f, rfl⟩ := exists_edgeSum_eq_of_markerPartA_one hx1
  obtain ⟨L, hL_prop, hL_disj, hf_sum⟩ :=
    oneMarker_decomp_cycles_aux W hout f.support.card f rfl hx0
  have hedgeSum_list : ∀ L₀ : List (Σ _ : List (List Alph × RuleIdx × List Alph), (Fin r → K)),
      edgeSum (L₀.map (fun p => cycleFinsupp W p.1 p.2)).sum =
        (L₀.map (fun p => cycleElement W p.1 p.2)).sum := by
    intro L₀
    induction L₀ with
    | nil => simp [edgeSum_zero]
    | cons p L₀ ih =>
      simp only [List.map_cons, List.sum_cons, edgeSum_add, ih]
      rfl
  refine ⟨L, fun p hp => ⟨(hL_prop p hp).1, (hL_prop p hp).2.1, (hL_prop p hp).2.2.1⟩,
    hL_disj, ?_⟩
  rw [hf_sum, hedgeSum_list]

end CycleDecomposition

/-! ### 4. Weighted & Quadratic Rewrite Criteria and 1-Cell Counterexample -/

section MainCriteria
open scoped Classical Matrix

lemma evalHom_range_eq_subalgebra
    {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r) :
    W.evalHom.range = W.subalgebra := by
  rw [WeightedRewriteSystem.evalHom, ← Algebra.adjoin_range_eq_range_freeAlgebra_lift,
    WeightedRewriteSystem.subalgebra]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr p => exact Or.inr ⟨p, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr p, rfl⟩

theorem evalHom_injective_iff_simpleCycle_det_ne_zero
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (hout : W.outdegLeOne) :
    Function.Injective W.evalHom ↔
      ∀ edges : List (List Alph × RuleIdx × List Alph), W.IsSimpleCycle edges →
        (1 - W.cycleProduct (edges.map fun e => e.2.1)).det ≠ 0 := by
  constructor
  · intro hinj edges hedges hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h0 := evalHom_cycleElement_eq_zero W hedges hv_ker
    have hne := cycleElement_ne_zero W hedges hv_ne
    exact hne (hinj (h0.trans (map_zero _).symm))
  · intro hdet
    change Function.Injective W.evalHom.toRingHom
    rw [← TwoSidedIdeal.ker_eq_bot, ker_eval_eq_span_oneMarker W]
    rw [eq_bot_iff, TwoSidedIdeal.span_le]
    rintro x ⟨hx1, hx0⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_bot]
    by_contra hxne
    obtain ⟨f, rfl⟩ := exists_edgeSum_eq_of_markerPartA_one hx1
    have hfne : f ≠ 0 := by
      intro h0
      apply hxne
      rw [h0]
      simp [edgeSum]
    obtain ⟨c, v, hc_simp, hv_ne, hv_ker, _⟩ :=
      extract_simpleCycle_from_edgeSum_ker W hout hx0 hfne
    exact hdet c hc_simp (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_ker⟩)

private lemma coeff_inr_singleton_eq_zero_of_mem_subalgebra
    {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {u : FreeAlgebra K (Alph ⊕ (Z × Fin r))} (hu : u ∈ W.subalgebra)
    (b : Z × Fin r) : coeff [Sum.inr b] u = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
  · rintro y (⟨a, rfl⟩ | ⟨⟨ρ, j⟩, rfl⟩)
    · simp [coeff_ι]
    · unfold WeightedRewriteSystem.diffPoly
      rw [coeff_sub, coeff_sum]
      have hpat : ∀ (pat : OneMarkerPattern Alph Z) (i : Fin r),
          coeff [Sum.inr b] (if pat.markerRight then
              FreeAlgebra.ι K (Sum.inl pat.tape) * FreeAlgebra.ι K (Sum.inr (pat.marker, i))
            else
              FreeAlgebra.ι K (Sum.inr (pat.marker, i)) * FreeAlgebra.ι K (Sum.inl pat.tape)) = 0 := by
        intro pat i
        split_ifs
        · rw [← evalWord_singleton, ← evalWord_singleton, ← evalWord_append, coeff_evalWord, ite_eq_right]
          simp
        · rw [← evalWord_singleton, ← evalWord_singleton, ← evalWord_append, coeff_evalWord, ite_eq_right]
          simp
      rw [hpat (W.lhs ρ) j, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [coeff_smul, hpat (W.rhs ρ) i, mul_zero]
  · intro c; simp [coeff_algebraMap]
  · intro u₁ u₂ _ _ ih₁ ih₂; rw [coeff_add, ih₁, ih₂, add_zero]
  · intro u₁ u₂ _ _ ih₁ ih₂
    rw [coeff_mul]
    simp [Finset.sum_range_succ, ih₁, ih₂]

private lemma markerPartB_one_homogPart_two_augSq_eq_zero
    {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {z : W.subalgebra} (hz : z ∈ augSqSubmodule W.subalgebra) :
    markerPartB 1 (homogPart 2 z.1) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx0 : coeff [] x.1 = 0 := (mem_augSubmodule_iff W.subalgebra x).mp hx
    have hy0 : coeff [] y.1 = 0 := (mem_augSubmodule_iff W.subalgebra y).mp hy
    apply ext_coeff
    intro w
    simp only [markerPartB, coeff_gradeProj, coeff_homogPart, coeff_zero]
    split_ifs with hm hw
    · rcases w with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, rest⟩⟩⟩
      · simp at hw
      · simp at hw
      · have hprod : coeff [w₀, w₁] ((x * y : W.subalgebra) : FreeAlgebra K (Alph ⊕ (Z × Fin r))) =
            coeff [w₀] x.1 * coeff [w₁] y.1 := by
          rw [MulMemClass.coe_mul, coeff_mul]
          simp [List.length_cons, List.length_nil, Finset.sum_range_succ, hx0, hy0]
        rw [hprod]
        cases w₀ with
        | inl a₀ =>
          cases w₁ with
          | inl a₁ => simp [markerDegB] at hm
          | inr b₁ =>
            rw [coeff_inr_singleton_eq_zero_of_mem_subalgebra W y.2 b₁, mul_zero]
        | inr b₀ =>
          rw [coeff_inr_singleton_eq_zero_of_mem_subalgebra W x.2 b₀, zero_mul]
      · simp at hw
    · rfl
    · rfl
  · simp [homogPart_zero]
  · intro x y _ _ ihx ihy
    simp only [Subalgebra.coe_add, homogPart_add, map_add, ihx, ihy, add_zero]
  · intro c x _ ih
    simp only [Subalgebra.coe_smul, homogPart_smul, map_smul, ih, smul_zero]

private lemma homogPart_one_augSq_eq_zero
    {K A : Type*} [Field K] (R : Subalgebra K (FreeAlgebra K A))
    {z : R} (hz : z ∈ augSqSubmodule R) :
    homogPart 1 z.1 = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx0 : coeff [] x.1 = 0 := (mem_augSubmodule_iff R x).mp hx
    have hy0 : coeff [] y.1 = 0 := (mem_augSubmodule_iff R y).mp hy
    apply ext_coeff
    intro w
    rw [coeff_homogPart, coeff_zero]
    split_ifs with hw
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw
      rw [MulMemClass.coe_mul, coeff_mul]
      simp [List.length_cons, List.length_nil, Finset.sum_range_succ, hx0, hy0]
    · rfl
  · simp [homogPart_zero]
  · intro x y _ _ ihx ihy
    simp only [Subalgebra.coe_add, homogPart_add, ihx, ihy, add_zero]
  · intro c x _ ih
    simp only [Subalgebra.coe_smul, homogPart_smul, ih, smul_zero]

theorem weighted_rewrite_criterion
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ} (hr : 0 < r)
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (hout : W.outdegLeOne) (h1cell : W.OneCellAcyclic) :
    IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra ↔
      ∀ edges : List (List Alph × RuleIdx × List Alph), W.IsSimpleCycle edges →
        (1 - W.cycleProduct (edges.map fun e => e.2.1)).det ≠ 0 := by
  let _ := hr
  rw [← evalHom_injective_iff_simpleCycle_det_ne_zero W hout]
  constructor
  · intro hfree
    let f : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) →ₐ[K] W.subalgebra :=
      W.evalHom.codRestrict W.subalgebra (fun x => by
        rw [← evalHom_range_eq_subalgebra W]
        exact AlgHom.mem_range_self W.evalHom x)
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      rw [← evalHom_range_eq_subalgebra W] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩
    have hf_aug : ∀ g : Alph ⊕ (RuleIdx × Fin r), f (FreeAlgebra.ι K g) ∈ augSubmodule W.subalgebra := by
      intro g
      rw [mem_augSubmodule_iff]
      cases g with
      | inl a => simp [f, WeightedRewriteSystem.evalHom, coeff_ι]
      | inr p =>
        have hval : (f (FreeAlgebra.ι K (Sum.inr p))).1 = W.diffPoly p.1 p.2 := by
          simp [f, WeightedRewriteSystem.evalHom]
        rw [hval]
        have h1 : markerPartB 1 (W.diffPoly p.1 p.2) = W.diffPoly p.1 p.2 :=
          markerPartB_diffPoly W p.1 p.2
        by_contra hnz
        have := forall_of_gradeProj_eq_self h1 [] hnz
        simp [markerDegB] at this
    have hf_indep : LinearIndependent K
        (fun g : Alph ⊕ (RuleIdx × Fin r) =>
          (augSqSubmodule W.subalgebra).mkQ (f (FreeAlgebra.ι K g))) := by
      rw [linearIndependent_iff']
      intro S c hsum
      let z : W.subalgebra := ∑ g ∈ S, c g • f (FreeAlgebra.ι K g)
      have hz_mem : z ∈ augSqSubmodule W.subalgebra := by
        have hmk : (augSqSubmodule W.subalgebra).mkQ z = 0 := by
          simpa only [z, map_sum, map_smul] using hsum
        exact (Submodule.Quotient.mk_eq_zero (augSqSubmodule W.subalgebra)).mp hmk
      have hz1 : homogPart 1 z.1 = 0 := homogPart_one_augSq_eq_zero W.subalgebra hz_mem
      have ha_zero : ∀ a : Alph, Sum.inl a ∈ S → c (Sum.inl a) = 0 := by
        intro a ha
        have hcoeff := congrArg (coeff [Sum.inl a]) hz1
        rw [coeff_zero, coeff_homogPart, ite_eq_left (by simp)] at hcoeff
        have hz_coe : z.1 = ∑ g ∈ S, c g • W.evalHom (FreeAlgebra.ι K g) := by
          simp [z, f]
        rw [hz_coe, coeff_sum] at hcoeff
        have hterm : ∀ g ∈ S, coeff [Sum.inl a] (c g • W.evalHom (FreeAlgebra.ι K g)) =
            if g = Sum.inl a then c (Sum.inl a) else 0 := by
          intro g _
          rw [coeff_smul]
          cases g with
          | inl a' =>
            simp only [WeightedRewriteSystem.evalHom, FreeAlgebra.lift_ι_apply, coeff_ι]
            by_cases ha' : a' = a
            · subst ha'; simp
            · rw [ite_eq_right (fun h => ha' (Sum.inl.inj (List.cons.inj h).1).symm),
                ite_eq_right (fun h => ha' (Sum.inl.inj h)), mul_zero]
          | inr p =>
            rw [ite_eq_right (by simp)]
            have hnz : coeff [Sum.inl a] (W.evalHom (FreeAlgebra.ι K (Sum.inr p))) = 0 := by
              by_contra hne
              have hm := forall_of_gradeProj_eq_self (markerPartB_diffPoly W p.1 p.2) [Sum.inl a]
                (by simpa [WeightedRewriteSystem.evalHom] using hne)
              simp [markerDegB] at hm
            rw [hnz, mul_zero]
        rw [Finset.sum_congr rfl hterm] at hcoeff
        simpa [ha] using hcoeff
      have hz2 : markerPartB 1 (homogPart 2 z.1) = 0 :=
        markerPartB_one_homogPart_two_augSq_eq_zero W hz_mem
      have hz_eq_rules : z.1 = ∑ p : RuleIdx × Fin r,
          (if Sum.inr p ∈ S then c (Sum.inr p) else 0) • W.diffPoly p.1 p.2 := by
        have hz_coe : z.1 = ∑ g ∈ S, c g • W.evalHom (FreeAlgebra.ι K g) := by
          simp [z, f]
        rw [hz_coe]
        have hsum_univ : ∑ g ∈ S, c g • W.evalHom (FreeAlgebra.ι K g) =
            ∑ g ∈ (Finset.univ : Finset (Alph ⊕ (RuleIdx × Fin r))),
              (if g ∈ S then c g else 0) • W.evalHom (FreeAlgebra.ι K g) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun g hg => ?_; rw [ite_eq_left hg]
          · intro g _ hg; rw [ite_eq_right hg, zero_smul]
        rw [hsum_univ, Fintype.sum_sum_type]
        simp only [WeightedRewriteSystem.evalHom, FreeAlgebra.lift_ι_apply]
        have h0 : ∀ a : Alph, (if Sum.inl a ∈ S then c (Sum.inl a) else 0) = 0 := by
          intro a
          split_ifs with ha
          · exact ha_zero a ha
          · rfl
        simp [h0]
      have hz_homog2 : homogPart 2 z.1 = z.1 := by
        rw [hz_eq_rules]
        apply homogPart_eq_self_of_forall_len
        intro w hw
        rw [coeff_sum] at hw
        obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        rw [coeff_smul] at hp
        have hnz := right_ne_zero_of_mul hp
        have h1 : inrCount w = 1 := forall_of_gradeProj_eq_self (markerPartB_diffPoly W p.1 p.2) w hnz
        have h2 : inlCount w = 1 := forall_of_gradeProj_eq_self (tapePartB_diffPoly W p.1 p.2) w hnz
        have hsum_len := inrCount_add_inlCount w
        omega
      have hz_m1 : markerPartB 1 z.1 = z.1 := by
        rw [hz_eq_rules, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, markerPartB_diffPoly]
      have hz0 : z.1 = 0 := by
        rw [← hz_m1, ← hz_homog2]
        exact hz2
      let x1 : (List Alph × RuleIdx × List Alph) →₀ (Fin r → K) :=
        ∑ ρ : RuleIdx, Finsupp.single ([], ρ, [])
          (fun j => if Sum.inr (ρ, j) ∈ S then c (Sum.inr (ρ, j)) else 0)
      have hx1_eval : W.evalHom (edgeSum x1) = z.1 := by
        rw [hz_eq_rules, Fintype.sum_prod_type]
        simp only [x1, edgeSum_sum, edgeSum_single, map_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp only [edgeToA₁, map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp [edgeToWord, WeightedRewriteSystem.evalHom, evalWord_singleton]
      have hx1_eq0 : x1 = 0 := by
        by_contra hxne
        obtain ⟨edges, v, hedges_simp, _, _, hedges_mem⟩ :=
          extract_simpleCycle_from_edgeSum_ker W hout (hx1_eval.trans hz0) hxne
        apply h1cell
        have hmem_1cell : ∀ e ∈ edges, e.1 = [] ∧ e.2.2 = [] := by
          intro e he
          have hsupp := (hedges_mem e he).1
          simp only [x1] at hsupp
          have hfin := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hsupp)
          rcases hfin with ⟨ρ, _, hρ⟩
          have heq := Finsupp.support_single_subset hρ
          rw [Finset.mem_singleton] at heq
          rw [heq]
          exact ⟨rfl, rfl⟩
        have hedges_ne : edges ≠ [] := hedges_simp.1.1
        have hlink := (isCycle_getElem hedges_simp.1).1
        have hwrap := (isCycle_getElem hedges_simp.1).2 hedges_ne
        rcases edges with _ | ⟨a, l⟩
        · exact absurd rfl hedges_ne
        · let rs : List RuleIdx := (a :: l).map fun e => e.2.1
          have hrs_ne : rs ≠ [] := by simp [rs]
          refine ⟨rs, hrs_ne, List.forall_iff_forall_mem.mpr ?_⟩
          intro p hp
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
          have htail : rs.tail ++ [rs.head hrs_ne] = (l.map fun e => e.2.1) ++ [a.2.1] := by
            simp [rs]
          have ht' : t < l.length + 1 := by simpa [rs, htail] using ht
          rw [List.getElem_zip]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht') with hlt | heq
          · have hl := hlink t (by simp; omega)
            have h1 := hmem_1cell ((a :: l)[t]'(by simp; omega)) (List.getElem_mem _)
            have h2 := hmem_1cell ((a :: l)[t + 1]'(by simp; omega)) (List.getElem_mem _)
            have he1 : (a :: l)[t]'(by simp; omega) = ([], ((a :: l)[t]'(by simp; omega)).2.1, []) :=
              Prod.ext h1.1 (Prod.ext rfl h1.2)
            have he2 : (a :: l)[t + 1]'(by simp; omega) = ([], ((a :: l)[t + 1]'(by simp; omega)).2.1, []) :=
              Prod.ext h2.1 (Prod.ext rfl h2.2)
            rw [he1, he2] at hl
            have hlhs : rs[t]'(by simpa [rs] using ht') = ((a :: l)[t]'(by simp; omega)).2.1 := by
              dsimp only [rs]
              rw [List.getElem_map]
            have hrhs : (rs.tail ++ [rs.head hrs_ne])[t]'(by simp [htail]; omega) =
                ((a :: l)[t + 1]'(by simp; omega)).2.1 := by
              rw [List.getElem_of_eq htail, List.getElem_append_left (by simp; exact hlt)]
              simp
            rw [hlhs, hrhs]
            exact hl
          · subst heq
            have h1 := hmem_1cell ((a :: l)[l.length]'(by simp)) (List.getElem_mem _)
            have h2 := hmem_1cell a List.mem_cons_self
            have he1 : (a :: l)[l.length]'(by simp) = ([], ((a :: l)[l.length]'(by simp)).2.1, []) :=
              Prod.ext h1.1 (Prod.ext rfl h1.2)
            have he2 : a = ([], a.2.1, []) := Prod.ext h2.1 (Prod.ext rfl h2.2)
            have hwrap' : W.target ((a :: l)[l.length]'(by simp)) = W.source a := hwrap
            rw [he1] at hwrap'
            conv at hwrap' => rhs; rw [he2]
            have hlhs : rs[l.length]'(by simp [rs]) = ((a :: l)[l.length]'(by simp)).2.1 := by
              dsimp only [rs]
              rw [List.getElem_map]
            have hrhs : (rs.tail ++ [rs.head hrs_ne])[l.length]'(by simp [htail]) = a.2.1 := by
              simp [htail]
            rw [hlhs, hrhs]
            exact hwrap'
      intro g hg
      cases g with
      | inl a => exact ha_zero a hg
      | inr p =>
        rcases p with ⟨ρ, j⟩
        have hx1_at : x1 ([], ρ, []) j = 0 := by rw [hx1_eq0]; rfl
        have hsum_at : x1 ([], ρ, []) j =
            if Sum.inr (ρ, j) ∈ S then c (Sum.inr (ρ, j)) else 0 := by
          simp only [x1, sum_apply, Finset.sum_apply]
          rw [Finset.sum_eq_single ρ]
          · simp
          · intro ρ' _ hne
            rw [Finsupp.single_eq_of_ne]
            · simp
            · intro heq; exact hne (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1.symm
          · intro hnot; exact absurd (Finset.mem_univ ρ) hnot
        rw [hsum_at, ite_eq_left hg] at hx1_at
        exact hx1_at
    have hfinj : Function.Injective f :=
      injective_of_surjective_aug_indep_mod_sq W.subalgebra hfree f hf_surj hf_aug hf_indep
    exact (Subtype.val_injective).comp hfinj
  · intro hinj
    let e_range : FreeAlgebra K (Alph ⊕ (RuleIdx × Fin r)) ≃ₐ[K] W.subalgebra :=
      (AlgEquiv.ofInjective W.evalHom hinj).trans
        (Subalgebra.equivOfEq _ _ (evalHom_range_eq_subalgebra W))
    let N := Fintype.card (Alph ⊕ (RuleIdx × Fin r))
    exact ⟨Fin N, ⟨e_range.symm.trans (freeAlgebraCongr (Fintype.equivFin _))⟩⟩

lemma exists_isSimpleCycle_of_isCycle
    {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {edges : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle edges) :
    ∃ edges' : List (List Alph × RuleIdx × List Alph), W.IsSimpleCycle edges' := by
  have hex : ∃ n : ℕ, ∃ edges' : List (List Alph × RuleIdx × List Alph),
      edges'.length = n ∧ W.IsCycle edges' := ⟨edges.length, edges, rfl, hc⟩
  let n₀ := Nat.find hex
  obtain ⟨edges', hlen, hc'⟩ := Nat.find_spec hex
  by_cases hnodup : (edges'.map W.source).Nodup
  · exact ⟨edges', hc', hnodup⟩
  · exfalso
    have hne : edges' ≠ [] := hc'.1
    have hnot_inj : ¬ Function.Injective (fun i : Fin (edges'.map W.source).length =>
        (edges'.map W.source)[i]) := by
      intro hinj
      exact hnodup (List.nodup_iff_injective_getElem.mpr hinj)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩, hEq₀, hne_ij⟩ := hnot_inj
    simp only [List.length_map] at hi₀ hj₀
    change (edges'.map W.source)[i₀] = (edges'.map W.source)[j₀] at hEq₀
    simp only [List.getElem_map] at hEq₀
    have hneq : i₀ ≠ j₀ := fun h => hne_ij (Fin.ext h)
    obtain ⟨i, j, hi, hj, hlt, hEq⟩ : ∃ (i j : ℕ) (hi : i < edges'.length) (hj : j < edges'.length),
        i < j ∧ W.source (edges'[i]'hi) = W.source (edges'[j]'hj) := by
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · exact ⟨i₀, j₀, hi₀, hj₀, hlt, hEq₀⟩
      · exact ⟨j₀, i₀, hj₀, hi₀, hgt, hEq₀.symm⟩
    let sub := (edges'.drop i).take (j - i)
    have hsub_len : sub.length = j - i := by
      simp only [sub, List.length_take, List.length_drop]
      omega
    have hsub_ne : sub ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [hsub_len, List.length_nil] at this
      omega
    have hsub_lt : sub.length < n₀ := by
      dsimp only [n₀]
      rw [hsub_len, ← hlen]
      omega
    have hsub_get : ∀ t (ht : t < sub.length), sub[t] = edges'[i + t]'(by omega) := by
      intro t ht
      simp [sub, List.getElem_take, List.getElem_drop]
    have hlink := (isCycle_getElem hc').1
    have hsub_cyc : W.IsCycle sub := by
      refine isCycle_of_getElem hsub_ne ?_ ?_
      · intro t ht
        rw [hsub_get t (by omega), hsub_get (t + 1) ht]
        simpa [Nat.add_assoc] using hlink (i + t) (by omega)
      · have hsub0 : sub[0]'(by omega) = edges'[i]'hi := by
          simpa using hsub_get 0 (by omega)
        rw [hsub_get (sub.length - 1) (by omega), hsub0]
        have hij_eq : i + (sub.length - 1) + 1 = j := by omega
        have hstep := hlink (i + (sub.length - 1)) (by omega)
        have hstep' : W.target (edges'[i + (sub.length - 1)]'(by omega)) = W.source (edges'[j]'hj) := by
          simpa [hij_eq] using hstep
        exact hstep'.trans hEq.symm
    exact Nat.find_min hex hsub_lt ⟨sub, rfl, hsub_cyc⟩

lemma cycleProduct_eq_one_of_weight_eq_one
    {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (hw : ∀ ρ, W.weight ρ = 1) (rs : List RuleIdx) :
    W.cycleProduct rs = 1 := by
  induction rs using List.reverseRecOn with
  | nil => simp [WeightedRewriteSystem.cycleProduct]
  | append_singleton rs ρ ih =>
    rw [cycleProduct_concat, hw ρ, ih, one_mul]

theorem quadratic_rewrite_criterion
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem K Alph Z RuleIdx 1)
    (hw : ∀ ρ, W.weight ρ = 1)
    (hout : W.outdegLeOne) (h1cell : W.OneCellAcyclic) :
    IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra ↔ ¬ W.HasCycle := by
  rw [weighted_rewrite_criterion (hr := one_pos) W hout h1cell]
  constructor
  · rintro hno ⟨edges, hc⟩
    obtain ⟨edges', hc'⟩ := exists_isSimpleCycle_of_isCycle W hc
    have hdet := hno edges' hc'
    rw [cycleProduct_eq_one_of_weight_eq_one W hw, sub_self, Matrix.det_zero] at hdet
    exact hdet rfl
  · intro hno edges hc
    exfalso
    exact hno ⟨edges, hc.1⟩

private def oneCellCycleSystem (K : Type*) [Field K] :
    WeightedRewriteSystem K PUnit.{1} (Fin 2) (Fin 2) 1 where
  lhs := fun ρ => ⟨false, PUnit.unit, ρ⟩
  rhs := fun ρ => ⟨false, PUnit.unit, 1 - ρ⟩
  weight := fun _ => 1
  weight_invertible := fun _ => by simp

theorem oneCell_acyclic_necessary (K : Type*) [Field K] :
    ∃ (Alph Z RuleIdx : Type) (_ : Fintype Alph) (_ : Fintype Z) (_ : Fintype RuleIdx)
      (_ : DecidableEq Alph) (_ : DecidableEq Z) (_ : DecidableEq RuleIdx)
      (W : WeightedRewriteSystem K Alph Z RuleIdx 1),
      (∀ ρ, W.weight ρ = 1) ∧ W.outdegLeOne ∧ W.HasCycle ∧ ¬ W.OneCellAcyclic ∧
      IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra := by
  let W := oneCellCycleSystem K
  refine ⟨PUnit.{1}, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, W, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro ⟨u₁, ρ₁, v₁⟩ ⟨u₂, ρ₂, v₂⟩ h
    simp only [W, oneCellCycleSystem, WeightedRewriteSystem.source, Bool.false_eq_true,
      ↓reduceIte, OneMarkerCfg.mk.injEq, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, _, rfl⟩
    rfl
  · refine ⟨[([], 0, []), ([], 1, [])], List.cons_ne_nil _ _, ?_⟩
    simp [W, oneCellCycleSystem, WeightedRewriteSystem.source, WeightedRewriteSystem.target]
  · intro h1
    apply h1
    refine ⟨[0, 1], List.cons_ne_nil _ _, ?_⟩
    simp [W, oneCellCycleSystem, WeightedRewriteSystem.source, WeightedRewriteSystem.target]
  · let B_alg := FreeAlgebra K (PUnit.{1} ⊕ (Fin 2 × Fin 1))
    let σHom : B_alg →ₐ[K] B_alg :=
      FreeAlgebra.lift K (fun x => match x with
        | Sum.inl a => FreeAlgebra.ι K (Sum.inl a)
        | Sum.inr (z, _) =>
          if z = 0 then FreeAlgebra.ι K (Sum.inr (0, 0)) + FreeAlgebra.ι K (Sum.inr (1, 0))
          else FreeAlgebra.ι K (Sum.inr (1, 0)))
    let gen : Fin 2 → B_alg := ![FreeAlgebra.ι K (Sum.inl PUnit.unit), W.diffPoly 0 0]
    let φ : FreeAlgebra K (Fin 2) →ₐ[K] B_alg := FreeAlgebra.lift K gen
    have hdiff0 : W.diffPoly 0 0 =
        (FreeAlgebra.ι K (Sum.inr (0, 0)) - FreeAlgebra.ι K (Sum.inr (1, 0))) *
          FreeAlgebra.ι K (Sum.inl PUnit.unit) := by
      simp only [W, oneCellCycleSystem, WeightedRewriteSystem.diffPoly, one_smul,
        Matrix.one_apply_eq, Bool.false_eq_true, ↓reduceIte, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      have h10 : (1 - 0 : Fin 2) = 1 := rfl
      rw [h10, ← sub_mul]
    have hdiff1 : W.diffPoly 1 0 = -W.diffPoly 0 0 := by
      simp [W, oneCellCycleSystem, WeightedRewriteSystem.diffPoly]
    let code : Fin 2 → List (PUnit.{1} ⊕ (Fin 2 × Fin 1)) :=
      ![[Sum.inl PUnit.unit], [Sum.inr (0, 0), Sum.inl PUnit.unit]]
    have hcode : IsPrefixCode code := by
      refine ⟨fun i => by fin_cases i <;> simp [code], fun i j hne hpre => ?_⟩
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · simp [code] at hpre
      · simp [code] at hpre
      · exact hne rfl
    have hcomp : σHom.comp φ = FreeAlgebra.lift K (fun i => evalWord (K := K) (code i)) := by
      ext i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply]
        dsimp only [φ]
        rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        change σHom (gen 0) = evalWord (code 0)
        simp only [gen, code, Matrix.cons_val_zero, evalWord_singleton]
        dsimp only [σHom]
        rw [FreeAlgebra.lift_ι_apply]
      · simp only [AlgHom.coe_comp, Function.comp_apply]
        dsimp only [φ]
        rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        change σHom (gen 1) = evalWord (code 1)
        simp only [gen, code, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hdiff0, map_mul, map_sub, evalWord_cons, evalWord_singleton]
        dsimp only [σHom]
        rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, add_sub_cancel_right]
    have hinj : Function.Injective φ := by
      have hcinj : Function.Injective (σHom ∘ φ) := by
        simpa [← hcomp] using prefixCode_algHom_injective (K := K) hcode
      exact hcinj.of_comp
    have hrange : φ.range = W.subalgebra := by
      rw [← Algebra.adjoin_range_eq_range_freeAlgebra_lift, WeightedRewriteSystem.subalgebra]
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Algebra.subset_adjoin (Or.inl ⟨PUnit.unit, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inr ⟨(0, 0), rfl⟩)
      · rw [Algebra.adjoin_le_iff]
        rintro _ (⟨a, rfl⟩ | ⟨⟨ρ, j⟩, rfl⟩)
        · exact Algebra.subset_adjoin ⟨0, by simp [gen]⟩
        · fin_cases j
          fin_cases ρ
          · exact Algebra.subset_adjoin ⟨1, by simp [gen]⟩
          · change W.diffPoly 1 0 ∈ ↑(Algebra.adjoin K (Set.range gen))
            rw [hdiff1]
            exact Subalgebra.neg_mem _ (Algebra.subset_adjoin ⟨1, by simp [gen]⟩)
    let e : FreeAlgebra K (Fin 2) ≃ₐ[K] W.subalgebra :=
      (AlgEquiv.ofInjective φ hinj).trans (Subalgebra.equivOfEq _ _ hrange)
    exact ⟨Fin 2, ⟨e.symm⟩⟩

theorem evalHom_injective_iff_not_hasCycle
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem K Alph Z RuleIdx 1)
    (hw : ∀ ρ, W.weight ρ = 1) (hout : W.outdegLeOne) :
    Function.Injective W.evalHom ↔ ¬ W.HasCycle := by
  rw [evalHom_injective_iff_simpleCycle_det_ne_zero W hout]
  constructor
  · rintro hno ⟨edges, hc⟩
    obtain ⟨edges', hc'⟩ := exists_isSimpleCycle_of_isCycle W hc
    have hdet := hno edges' hc'
    rw [cycleProduct_eq_one_of_weight_eq_one W hw, sub_self, Matrix.det_zero] at hdet
    exact hdet rfl
  · intro hno edges hc
    exfalso
    exact hno ⟨edges, hc.1⟩

theorem weighted_rewrite_displayed_freeBasis
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx] {r : ℕ} (hr : 0 < r)
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (hout : W.outdegLeOne) (h1cell : W.OneCellAcyclic) :
    (IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra ↔ Function.Injective W.evalHom) ∧
    (Function.Injective W.evalHom ↔
      ∀ edges : List (List Alph × RuleIdx × List Alph), W.IsSimpleCycle edges →
        (1 - W.cycleProduct (edges.map fun e => e.2.1)).det ≠ 0) :=
  ⟨⟨fun hfree => (weighted_rewrite_criterion hr W hout h1cell).mp hfree |>
      (evalHom_injective_iff_simpleCycle_det_ne_zero W hout).mpr,
    fun hinj => (weighted_rewrite_criterion hr W hout h1cell).mpr
      ((evalHom_injective_iff_simpleCycle_det_ne_zero W hout).mp hinj)⟩,
   evalHom_injective_iff_simpleCycle_det_ne_zero W hout⟩

theorem quadratic_rewrite_displayed_freeBasis
    {K Alph Z RuleIdx : Type*} [Field K] [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    [DecidableEq Alph] [DecidableEq Z] [DecidableEq RuleIdx]
    (W : WeightedRewriteSystem K Alph Z RuleIdx 1)
    (hw : ∀ ρ, W.weight ρ = 1)
    (hout : W.outdegLeOne) (h1cell : W.OneCellAcyclic) :
    (IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra ↔ Function.Injective W.evalHom) ∧
    (Function.Injective W.evalHom ↔ ¬ W.HasCycle) :=
  ⟨⟨fun hfree => (evalHom_injective_iff_not_hasCycle W hw hout).mpr
      ((quadratic_rewrite_criterion W hw hout h1cell).mp hfree),
    fun hinj => (quadratic_rewrite_criterion W hw hout h1cell).mpr
      ((evalHom_injective_iff_not_hasCycle W hw hout).mp hinj)⟩,
   evalHom_injective_iff_not_hasCycle W hw hout⟩

end MainCriteria

end DecidingAbstractFreeness

