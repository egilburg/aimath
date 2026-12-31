module

public import FiniteGroupRankConjecture.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Section 7: Exact minimum generator count of the affine-monomial group `(K* ≀ C_2) ⋉ F^2`

Proves:
1. `targetGroup K` (on `Fin 2 × F`) and `monomialAffineGroup K` (on `F × F`) are subgroups
   isomorphic via `targetToMonomialEquiv`.
2. For any finite field `F` of characteristic `2`, subfield `K : Subfield F` with
   `4 ≤ Fintype.card K`, and `k ≥ 3` with `Module.finrank K F = 2 * k - 2`,
   `monomialAffineGroup K` has exact minimum generator count `k`:
   - Lower bound (`s ≥ k`): stacked matrices `M_i - I` have two `K`-independent rows,
     conjugating by a single translation zeroes two entries, and the remaining `2s - 2`
     entries must span `F` over `K`, forcing `2s - 2 ≥ h = 2k - 2`.
   - Upper bound (`s ≤ k`): explicit `k`-element generating set
     `(x, y) ↦ (y + b₁, x)`, `(x, y) ↦ (λ x, y + b₂)`, and translations by
     `(b₃, b₄), …, (b_{h-1}, b_h)` for any `K`-basis `b₁, …, b_h` of `F`.
-/

namespace FiniteGroupRankConjecture

/-! ### Explicit constructors and subgroup structure for `targetGroup` and `monomialAffineGroup` -/

/-- Element of `monomialAffineGroup K`: `(x, y) ↦ (a₀ x + b₀, a₁ y + b₁)` (or swapped). -/
def mkMonomialPerm {F : Type*} [Field F] (K : Subfield F)
    (swap : Bool) (a₀ a₁ : K) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (b₀ b₁ : F) :
    Equiv.Perm (F × F) where
  toFun p :=
    if swap
    then ((a₀ : F) * p.2 + b₀, (a₁ : F) * p.1 + b₁)
    else ((a₀ : F) * p.1 + b₀, (a₁ : F) * p.2 + b₁)
  invFun p :=
    if swap
    then ((a₁ : F)⁻¹ * (p.2 - b₁), (a₀ : F)⁻¹ * (p.1 - b₀))
    else ((a₀ : F)⁻¹ * (p.1 - b₀), (a₁ : F)⁻¹ * (p.2 - b₁))
  left_inv p := by
    have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
    have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
    cases swap <;> ext <;> simp [h0, h1]
  right_inv p := by
    have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
    have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
    cases swap <;> ext <;> simp [h0, h1]

lemma mkMonomialPerm_isMem {F : Type*} [Field F] (K : Subfield F)
    (swap : Bool) (a₀ a₁ : K) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (b₀ b₁ : F) :
    IsMonomialAffinePerm K (mkMonomialPerm K swap a₀ a₁ ha₀ ha₁ b₀ b₁) :=
  ⟨swap, a₀, a₁, b₀, b₁, ha₀, ha₁, fun _ => rfl⟩

/-- The affine-monomial subgroup `(K* ≀ C_2) ⋉ F^2 ≤ Equiv.Perm (F × F)`. -/
def monomialAffineGroup {F : Type*} [Field F] (K : Subfield F) :
    Subgroup (Equiv.Perm (F × F)) where
  carrier := {g | IsMonomialAffinePerm K g}
  one_mem' := ⟨false, 1, 1, 0, 0, one_ne_zero, one_ne_zero, fun p => by simp⟩
  mul_mem' := by
    rintro g h ⟨sw₁, a₀, a₁, b₀, b₁, ha₀, ha₁, h₁⟩ ⟨sw₂, c₀, c₁, d₀, d₁, hc₀, hc₁, h₂⟩
    cases sw₁ <;> cases sw₂
    · refine ⟨false, a₀ * c₀, a₁ * c₁, (a₀ : F) * d₀ + b₀, (a₁ : F) * d₁ + b₁,
        mul_ne_zero ha₀ hc₀, mul_ne_zero ha₁ hc₁, fun p => ?_⟩
      simp only [Equiv.Perm.mul_apply, h₁, h₂, Bool.false_eq_true, ↓reduceIte,
        Subfield.coe_mul]; ext <;> ring
    · refine ⟨true, a₀ * c₀, a₁ * c₁, (a₀ : F) * d₀ + b₀, (a₁ : F) * d₁ + b₁,
        mul_ne_zero ha₀ hc₀, mul_ne_zero ha₁ hc₁, fun p => ?_⟩
      simp only [Equiv.Perm.mul_apply, h₁, h₂, Bool.false_eq_true, ↓reduceIte,
        Subfield.coe_mul]; ext <;> ring
    · refine ⟨true, a₀ * c₁, a₁ * c₀, (a₀ : F) * d₁ + b₀, (a₁ : F) * d₀ + b₁,
        mul_ne_zero ha₀ hc₁, mul_ne_zero ha₁ hc₀, fun p => ?_⟩
      simp only [Equiv.Perm.mul_apply, h₁, h₂, Bool.false_eq_true, ↓reduceIte,
        Subfield.coe_mul]; ext <;> ring
    · refine ⟨false, a₀ * c₁, a₁ * c₀, (a₀ : F) * d₁ + b₀, (a₁ : F) * d₀ + b₁,
        mul_ne_zero ha₀ hc₁, mul_ne_zero ha₁ hc₀, fun p => ?_⟩
      simp only [Equiv.Perm.mul_apply, h₁, h₂, Bool.false_eq_true, ↓reduceIte,
        Subfield.coe_mul]; ext <;> ring
  inv_mem' := by
    rintro g ⟨sw, a₀, a₁, b₀, b₁, ha₀, ha₁, hg⟩
    have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
    have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
    cases sw
    · refine ⟨false, a₀⁻¹, a₁⁻¹, -(a₀ : F)⁻¹ * b₀, -(a₁ : F)⁻¹ * b₁,
        inv_ne_zero ha₀, inv_ne_zero ha₁, fun p => ?_⟩
      apply g.injective
      have hL : g (g⁻¹ p) = p := Equiv.apply_symm_apply g p
      rw [hL, hg]; simp only [Bool.false_eq_true, ↓reduceIte, Subfield.coe_inv]
      ext <;> field_simp [h0, h1] <;> ring
    · refine ⟨true, a₁⁻¹, a₀⁻¹, -(a₁ : F)⁻¹ * b₁, -(a₀ : F)⁻¹ * b₀,
        inv_ne_zero ha₁, inv_ne_zero ha₀, fun p => ?_⟩
      apply g.injective
      have hL : g (g⁻¹ p) = p := Equiv.apply_symm_apply g p
      rw [hL, hg]; simp only [↓reduceIte, Subfield.coe_inv]
      ext <;> field_simp [h0, h1] <;> ring

/-- Element of `targetGroup K` acting on `Fin 2 × F`. -/
def mkTargetPerm {F : Type*} [Field F] (K : Subfield F)
    (swap : Bool) (a₀ a₁ : K) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (b₀ b₁ : F) :
    Equiv.Perm (Fin 2 × F) where
  toFun p :=
    match p.1 with
    | ⟨0, _⟩ => (if swap then 1 else 0, (a₀ : F) * p.2 + b₀)
    | ⟨1, _⟩ => (if swap then 0 else 1, (a₁ : F) * p.2 + b₁)
  invFun p :=
    match p.1 with
    | ⟨0, _⟩ =>
      if swap then (1, (a₁ : F)⁻¹ * (p.2 - b₁))
      else (0, (a₀ : F)⁻¹ * (p.2 - b₀))
    | ⟨1, _⟩ =>
      if swap then (0, (a₀ : F)⁻¹ * (p.2 - b₀))
      else (1, (a₁ : F)⁻¹ * (p.2 - b₁))
  left_inv p := by
    have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
    have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
    rcases p with ⟨i, x⟩; fin_cases i <;> cases swap <;> simp [h0, h1]
  right_inv p := by
    have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
    have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
    rcases p with ⟨i, x⟩; fin_cases i <;> cases swap <;> simp [h0, h1]

/-- The target group `(K* ≀ C_2) ⋉ F^2 ≤ Equiv.Perm (Fin 2 × F)`. -/
def targetGroup {F : Type*} [Field F] (K : Subfield F) :
    Subgroup (Equiv.Perm (Fin 2 × F)) where
  carrier := {g | IsTargetGroupPerm K g}
  one_mem' := ⟨false, 1, 1, 0, 0, one_ne_zero, one_ne_zero, fun ⟨i, x⟩ => by fin_cases i <;> simp⟩
  mul_mem' := by
    rintro g h ⟨sw₁, a₀, a₁, b₀, b₁, ha₀, ha₁, h₁⟩ ⟨sw₂, c₀, c₁, d₀, d₁, hc₀, hc₁, h₂⟩
    cases sw₁ <;> cases sw₂
    · refine ⟨false, a₀ * c₀, a₁ * c₁, (a₀ : F) * d₀ + b₀, (a₁ : F) * d₁ + b₁,
        mul_ne_zero ha₀ hc₀, mul_ne_zero ha₁ hc₁, fun ⟨i, x⟩ => ?_⟩
      fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂, Subfield.coe_mul] <;> ring
    · refine ⟨true, a₁ * c₀, a₀ * c₁, (a₁ : F) * d₀ + b₁, (a₀ : F) * d₁ + b₀,
        mul_ne_zero ha₁ hc₀, mul_ne_zero ha₀ hc₁, fun ⟨i, x⟩ => ?_⟩
      fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂, Subfield.coe_mul] <;> ring
    · refine ⟨true, a₀ * c₀, a₁ * c₁, (a₀ : F) * d₀ + b₀, (a₁ : F) * d₁ + b₁,
        mul_ne_zero ha₀ hc₀, mul_ne_zero ha₁ hc₁, fun ⟨i, x⟩ => ?_⟩
      fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂, Subfield.coe_mul] <;> ring
    · refine ⟨false, a₁ * c₀, a₀ * c₁, (a₁ : F) * d₀ + b₁, (a₀ : F) * d₁ + b₀,
        mul_ne_zero ha₁ hc₀, mul_ne_zero ha₀ hc₁, fun ⟨i, x⟩ => ?_⟩
      fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂, Subfield.coe_mul] <;> ring
  inv_mem' := by
    rintro g ⟨sw, a₀, a₁, b₀, b₁, ha₀, ha₁, hg⟩
    have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
    have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
    cases sw
    · refine ⟨false, a₀⁻¹, a₁⁻¹, -(a₀ : F)⁻¹ * b₀, -(a₁ : F)⁻¹ * b₁,
        inv_ne_zero ha₀, inv_ne_zero ha₁, fun ⟨i, x⟩ => ?_⟩
      apply g.injective
      have hL : g (g⁻¹ (i, x)) = (i, x) := Equiv.apply_symm_apply g (i, x)
      rw [hL, hg]; fin_cases i <;> simp <;> field_simp [h0, h1] <;> ring
    · refine ⟨true, a₁⁻¹, a₀⁻¹, -(a₁ : F)⁻¹ * b₁, -(a₀ : F)⁻¹ * b₀,
        inv_ne_zero ha₁, inv_ne_zero ha₀, fun ⟨i, x⟩ => ?_⟩
      apply g.injective
      have hL : g (g⁻¹ (i, x)) = (i, x) := Equiv.apply_symm_apply g (i, x)
      rw [hL, hg]; fin_cases i <;> simp <;> field_simp [h0, h1] <;> ring

/-- Exact uniqueness of the representation `(swap, a₀, a₁, b₀, b₁)` of an element of
`targetGroup K`. -/
lemma target_param_unique {F : Type*} [Field F] {K : Subfield F}
    {s₁ s₂ : Bool} {a₀ a₁ c₀ c₁ : K} {b₀ b₁ d₀ d₁ : F}
    (h : ∀ p : Fin 2 × F,
      (match p.1 with
       | ⟨0, _⟩ => (if s₁ then (1 : Fin 2) else 0, (a₀ : F) * p.2 + b₀)
       | ⟨1, _⟩ => (if s₁ then (0 : Fin 2) else 1, (a₁ : F) * p.2 + b₁)) =
      (match p.1 with
       | ⟨0, _⟩ => (if s₂ then (1 : Fin 2) else 0, (c₀ : F) * p.2 + d₀)
       | ⟨1, _⟩ => (if s₂ then (0 : Fin 2) else 1, (c₁ : F) * p.2 + d₁))) :
    s₁ = s₂ ∧ a₀ = c₀ ∧ a₁ = c₁ ∧ b₀ = d₀ ∧ b₁ = d₁ := by
  have h00 := h (0, 0)
  have h01 := h (0, 1)
  have h10 := h (1, 0)
  have h11 := h (1, 1)
  simp only [Prod.mk.injEq, mul_zero, mul_one, zero_add] at h00 h01 h10 h11
  have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp_all
  refine ⟨hs, ?_, ?_, h00.2, h10.2⟩
  · exact Subtype.ext (by linear_combination h01.2 - h00.2)
  · exact Subtype.ext (by linear_combination h11.2 - h10.2)

/-- Exact uniqueness of the representation `(swap, a₀, a₁, b₀, b₁)` of an element of
`monomialAffineGroup K`. -/
lemma monomial_param_unique {F : Type*} [Field F] {K : Subfield F}
    {s₁ s₂ : Bool} {a₀ a₁ c₀ c₁ : K} {b₀ b₁ d₀ d₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (heq : ∀ p : F × F,
      (if s₁ then ((a₀ : F) * p.2 + b₀, (a₁ : F) * p.1 + b₁)
       else ((a₀ : F) * p.1 + b₀, (a₁ : F) * p.2 + b₁)) =
      (if s₂ then ((c₀ : F) * p.2 + d₀, (c₁ : F) * p.1 + d₁)
       else ((c₀ : F) * p.1 + d₀, (c₁ : F) * p.2 + d₁))) :
    s₁ = s₂ ∧ a₀ = c₀ ∧ a₁ = c₁ ∧ b₀ = d₀ ∧ b₁ = d₁ := by
  have h00 := heq (0, 0)
  have h10 := heq (1, 0)
  have h01 := heq (0, 1)
  have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
  have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
  cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
    mul_zero, mul_one, zero_add] at h00 h10 h01
  · exact ⟨rfl, Subtype.ext (by linear_combination h10.1 - h00.1),
      Subtype.ext (by linear_combination h01.2 - h00.2), h00.1, h00.2⟩
  · exact (h0 (by linear_combination h10.1 - h00.1)).elim
  · exact (h0 (by linear_combination h01.1 - h00.1)).elim
  · exact ⟨rfl, Subtype.ext (by linear_combination h01.1 - h00.1),
      Subtype.ext (by linear_combination h10.2 - h00.2), h00.1, h00.2⟩

/-- Convert a `targetGroup` parameter tuple to its `monomialAffineGroup` permutation. -/
def targetParamToMon {F : Type*} [Field F] (K : Subfield F)
    (sw : Bool) (a₀ a₁ : K) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (b₀ b₁ : F) :
    Equiv.Perm (F × F) :=
  if sw then mkMonomialPerm K true a₁ a₀ ha₁ ha₀ b₁ b₀
  else mkMonomialPerm K false a₀ a₁ ha₀ ha₁ b₀ b₁

/-- Canonical group isomorphism `targetGroup K ≃* monomialAffineGroup K`. -/
noncomputable def targetToMonomialEquiv {F : Type*} [Field F] (K : Subfield F) :
    targetGroup K ≃* monomialAffineGroup K :=
  let toM : targetGroup K → monomialAffineGroup K := fun g =>
    let s := g.2.choose
    let a₀ := g.2.choose_spec.choose
    let a₁ := g.2.choose_spec.choose_spec.choose
    let b₀ := g.2.choose_spec.choose_spec.choose_spec.choose
    let b₁ := g.2.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let ha₀ := g.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    let ha₁ := g.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    ⟨targetParamToMon K s a₀ a₁ ha₀ ha₁ b₀ b₁, by
      cases s <;> simp only [targetParamToMon, Bool.false_eq_true, ↓reduceIte]
      · exact mkMonomialPerm_isMem K false a₀ a₁ ha₀ ha₁ b₀ b₁
      · exact mkMonomialPerm_isMem K true a₁ a₀ ha₁ ha₀ b₁ b₀⟩
  have htoM : ∀ (g : targetGroup K) (s : Bool) (a₀ a₁ : K) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
      (b₀ b₁ : F),
      (∀ p : Fin 2 × F, g.1 p =
        match p.1 with
        | ⟨0, _⟩ => (if s then 1 else 0, (a₀ : F) * p.2 + b₀)
        | ⟨1, _⟩ => (if s then 0 else 1, (a₁ : F) * p.2 + b₁)) →
      (toM g).1 = targetParamToMon K s a₀ a₁ ha₀ ha₁ b₀ b₁ := by
    intro g s a₀ a₁ ha₀ ha₁ b₀ b₁ hg
    have hsp := g.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have ⟨hs, ha0, ha1, hb0, hb1⟩ := target_param_unique (fun p => (hsp p).symm.trans (hg p))
    dsimp only [toM]
    subst hs ha0 ha1 hb0 hb1; rfl
  let hom : targetGroup K →* monomialAffineGroup K :=
    { toFun := toM
      map_one' := by
        apply Subtype.ext
        rw [htoM 1 false 1 1 one_ne_zero one_ne_zero 0 0 (fun ⟨i, x⟩ => by fin_cases i <;> simp)]
        ext p <;> simp [targetParamToMon, mkMonomialPerm]
      map_mul' := fun g h => by
        obtain ⟨sw₁, a₀, a₁, b₀, b₁, ha₀, ha₁, h₁⟩ := g.2
        obtain ⟨sw₂, c₀, c₁, d₀, d₁, hc₀, hc₁, h₂⟩ := h.2
        apply Subtype.ext
        change (toM (g * h)).1 = (toM g).1 * (toM h).1
        rw [htoM g sw₁ a₀ a₁ ha₀ ha₁ b₀ b₁ h₁, htoM h sw₂ c₀ c₁ hc₀ hc₁ d₀ d₁ h₂]
        cases sw₁ <;> cases sw₂
        · rw [htoM (g * h) false (a₀ * c₀) (a₁ * c₁) (mul_ne_zero ha₀ hc₀) (mul_ne_zero ha₁ hc₁)
            ((a₀ : F) * d₀ + b₀) ((a₁ : F) * d₁ + b₁)
            (fun ⟨i, x⟩ => by fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂, Subfield.coe_mul] <;> ring)]
          ext p <;> simp [targetParamToMon, mkMonomialPerm, Subfield.coe_mul] <;> ring
        · rw [htoM (g * h) true (a₁ * c₀) (a₀ * c₁) (mul_ne_zero ha₁ hc₀) (mul_ne_zero ha₀ hc₁)
            ((a₁ : F) * d₀ + b₁) ((a₀ : F) * d₁ + b₀)
            (fun ⟨i, x⟩ => by fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂, Subfield.coe_mul] <;> ring)]
          ext p <;> simp [targetParamToMon, mkMonomialPerm, Subfield.coe_mul] <;> ring
        · rw [htoM (g * h) true (a₀ * c₀) (a₁ * c₁) (mul_ne_zero ha₀ hc₀) (mul_ne_zero ha₁ hc₁)
            ((a₀ : F) * d₀ + b₀) ((a₁ : F) * d₁ + b₁)
            (fun ⟨i, x⟩ => by fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂, Subfield.coe_mul] <;> ring)]
          ext p <;> simp [targetParamToMon, mkMonomialPerm, Subfield.coe_mul] <;> ring
        · rw [htoM (g * h) false (a₁ * c₀) (a₀ * c₁) (mul_ne_zero ha₁ hc₀) (mul_ne_zero ha₀ hc₁)
            ((a₁ : F) * d₀ + b₁) ((a₀ : F) * d₁ + b₀)
            (fun ⟨i, x⟩ => by fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂, Subfield.coe_mul] <;> ring)]
          ext p <;> simp [targetParamToMon, mkMonomialPerm, Subfield.coe_mul] <;> ring }
  MulEquiv.ofBijective hom
    ⟨by
      intro g₁ g₂ heq
      obtain ⟨s₁, a₀, a₁, b₀, b₁, ha₀, ha₁, h₁⟩ := g₁.2
      obtain ⟨s₂, c₀, c₁, d₀, d₁, hc₀, hc₁, h₂⟩ := g₂.2
      have hm : targetParamToMon K s₁ a₀ a₁ ha₀ ha₁ b₀ b₁ =
                targetParamToMon K s₂ c₀ c₁ hc₀ hc₁ d₀ d₁ := by
        have := congrArg Subtype.val heq
        simpa [hom, htoM g₁ s₁ a₀ a₁ ha₀ ha₁ b₀ b₁ h₁,
          htoM g₂ s₂ c₀ c₁ hc₀ hc₁ d₀ d₁ h₂] using this
      have hpeq : ∀ p : F × F,
          targetParamToMon K s₁ a₀ a₁ ha₀ ha₁ b₀ b₁ p =
          targetParamToMon K s₂ c₀ c₁ hc₀ hc₁ d₀ d₁ p := fun p => by rw [hm]
      cases s₁ <;> cases s₂
      · obtain ⟨_, ea0, ea1, eb0, eb1⟩ := monomial_param_unique (s₁ := false) (s₂ := false) ha₀ ha₁ (fun p => by simpa [targetParamToMon, mkMonomialPerm] using hpeq p)
        subst ea0 ea1 eb0 eb1; apply Subtype.ext; apply Equiv.ext; intro p; exact (h₁ p).trans (h₂ p).symm
      · exact (Bool.false_ne_true (monomial_param_unique (s₁ := false) (s₂ := true) ha₀ ha₁ (fun p => by simpa [targetParamToMon, mkMonomialPerm] using hpeq p)).1).elim
      · exact ((by decide : (true : Bool) ≠ false) (monomial_param_unique (s₁ := true) (s₂ := false) ha₁ ha₀ (fun p => by simpa [targetParamToMon, mkMonomialPerm] using hpeq p)).1).elim
      · obtain ⟨_, ea1, ea0, eb1, eb0⟩ := monomial_param_unique (s₁ := true) (s₂ := true) ha₁ ha₀ (fun p => by simpa [targetParamToMon, mkMonomialPerm] using hpeq p)
        subst ea0 ea1 eb0 eb1; apply Subtype.ext; apply Equiv.ext; intro p; exact (h₁ p).trans (h₂ p).symm,
     by
      rintro ⟨m, sw, a₀, a₁, b₀, b₁, ha₀, ha₁, hm⟩
      cases sw
      · let g : targetGroup K := ⟨mkTargetPerm K false a₀ a₁ ha₀ ha₁ b₀ b₁,
          ⟨false, a₀, a₁, b₀, b₁, ha₀, ha₁, fun _ => rfl⟩⟩
        refine ⟨g, Subtype.ext ?_⟩
        change (toM g).1 = m
        rw [htoM g false a₀ a₁ ha₀ ha₁ b₀ b₁ (fun _ => rfl)]
        ext p <;> simp [targetParamToMon, mkMonomialPerm, hm]
      · let g : targetGroup K := ⟨mkTargetPerm K true a₁ a₀ ha₁ ha₀ b₁ b₀,
          ⟨true, a₁, a₀, b₁, b₀, ha₁, ha₀, fun _ => rfl⟩⟩
        refine ⟨g, Subtype.ext ?_⟩
        change (toM g).1 = m
        rw [htoM g true a₁ a₀ ha₁ ha₀ b₁ b₀ (fun _ => rfl)]
        ext p <;> simp [targetParamToMon, mkMonomialPerm, hm]⟩

/-- Translation part `b = (b₀, b₁) ∈ F × F` of a permutation `g` is simply `g (0, 0)`. -/
def monTrans {F : Type*} [Field F] (g : Equiv.Perm (F × F)) : F × F := g (0, 0)

/-- Linear part `M` of `g` applied to `(x, y)` is `g (x, y) - g (0, 0)`. -/
def monLin {F : Type*} [Field F] (g : Equiv.Perm (F × F)) (p : F × F) : F × F :=
  (g p - g (0, 0))

lemma monLin_of_mem {F : Type*} [Field F] {K : Subfield F} {g : Equiv.Perm (F × F)}
    (hg : IsMonomialAffinePerm K g) :
    ∃ (sw : Bool) (a₀ a₁ : K), a₀ ≠ 0 ∧ a₁ ≠ 0 ∧
      ∀ p : F × F,
        monLin g p =
          if sw then ((a₀ : F) * p.2, (a₁ : F) * p.1)
          else ((a₀ : F) * p.1, (a₁ : F) * p.2) := by
  obtain ⟨sw, a₀, a₁, b₀, b₁, ha₀, ha₁, h⟩ := hg
  refine ⟨sw, a₀, a₁, ha₀, ha₁, fun p => ?_⟩
  cases sw <;> simp [monLin, h]

/-- Conjugating `g` by translation `T_u : p ↦ p + u` preserves `monLin` and shifts `monTrans`
by `(M - I) u`. -/
def transPerm {F : Type*} [Field F] (u : F × F) : Equiv.Perm (F × F) where
  toFun p := p + u
  invFun p := p - u
  left_inv p := by simp
  right_inv p := by simp

lemma transPerm_conj_apply {F : Type*} [Field F] {K : Subfield F}
    {g : Equiv.Perm (F × F)} (hg : IsMonomialAffinePerm K g) (u : F × F) :
    monTrans ((transPerm u)⁻¹ * g * transPerm u) = monTrans g + (monLin g u - u) ∧
    monLin ((transPerm u)⁻¹ * g * transPerm u) = monLin g := by
  obtain ⟨sw, a₀, a₁, b₀, b₁, _, _, h⟩ := hg
  constructor
  · cases sw <;> ext <;> simp [monTrans, monLin, transPerm, h] <;> ring
  · funext p; cases sw <;> ext <;> simp [monLin, transPerm, h] <;> ring

/-- **Section 7 Lower Bound:** Every generating set `S` of `monomialAffineGroup K` satisfies
`2 * S.card - 2 ≥ Module.finrank K F`. -/
theorem monomialAffineGroup_genCount_ge {F : Type*} [Field F] (K : Subfield F)
    [FiniteDimensional K F] (hK_ge : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1)
    (S : Finset (Equiv.Perm (F × F)))
    (hS : Subgroup.closure (S : Set (Equiv.Perm (F × F))) = monomialAffineGroup K) :
    Module.finrank K F ≤ 2 * S.card - 2 := by
  classical
  have hS_mem : ∀ g ∈ S, IsMonomialAffinePerm K g := fun g hg => by
    have : g ∈ monomialAffineGroup K := hS ▸ Subgroup.subset_closure hg
    exact this
  -- Define row vectors `r_{g, 0}, r_{g, 1} ∈ K × K` of `M_g - I`
  let rowVec : Equiv.Perm (F × F) → Fin 2 → K × K := fun g r =>
    if hg : IsMonomialAffinePerm K g then
      let sw := hg.choose
      let a₀ := hg.choose_spec.choose
      let a₁ := hg.choose_spec.choose_spec.choose
      match r with
      | ⟨0, _⟩ => if sw then (-1, a₀) else (a₀ - 1, 0)
      | ⟨1, _⟩ => if sw then (a₁, -1) else (0, a₁ - 1)
    else (0, 0)
  have hrow_eval : ∀ g ∈ S, ∀ (u : F × F),
      monLin g u - u =
        ((rowVec g 0).1 * u.1 + (rowVec g 0).2 * u.2,
         (rowVec g 1).1 * u.1 + (rowVec g 1).2 * u.2) := by
    intro g hg u
    have hmem := hS_mem g hg
    have hspec := hmem.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have hrv0 : rowVec g 0 = if hmem.choose then (-1, hmem.choose_spec.choose) else (hmem.choose_spec.choose - 1, 0) := by
      dsimp only [rowVec]; rw [dite_eq_left hmem]
    have hrv1 : rowVec g 1 = if hmem.choose then (hmem.choose_spec.choose_spec.choose, -1) else (0, hmem.choose_spec.choose_spec.choose - 1) := by
      dsimp only [rowVec]; rw [dite_eq_left hmem]
    rw [hrv0, hrv1]
    dsimp only [monLin]; rw [hspec u, hspec (0, 0)]
    by_cases hsw : hmem.choose = true <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] <;> ext <;> dsimp <;> ring
  -- The `K`-span of all rows `{rowVec g r | g ∈ S, r ∈ Fin 2}` is all of `K × K`!
  let rows : Set (K × K) := {v | ∃ g ∈ S, ∃ r : Fin 2, rowVec g r = v}
  have hrows_span : Submodule.span K rows = ⊤ := by
    by_contra hne
    -- Pick a nonzero vector `(v₁, v₂) ∈ K × K` orthogonal to every row in `rows`!
    have hex_orth : ∃ v : K × K, v ≠ 0 ∧ ∀ w ∈ rows, w.1 * v.1 + w.2 * v.2 = 0 := by
      have hrank_lt : Module.finrank K (Submodule.span K rows) < 2 := by
        have htop : Module.finrank K (⊤ : Submodule K (K × K)) = 2 := by simp
        have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
        omega
      by_cases h0 : Submodule.span K rows = ⊥
      · refine ⟨(1, 0), by simp, fun w hw => ?_⟩
        have : w = 0 := (Submodule.mem_bot K).mp (h0 ▸ Submodule.subset_span hw)
        simp [this]
      · obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ Submodule.span K rows, w₀ ≠ 0 := by
          by_contra h; push Not at h; exact h0 ((Submodule.eq_bot_iff _).mpr h)
        let v : K × K := (-w₀.2, w₀.1)
        have hv_ne : v ≠ 0 := by
          intro h; exact hw₀_ne (Prod.ext (congrArg Prod.snd h) (neg_eq_zero.mp (congrArg Prod.fst h)))
        refine ⟨v, hv_ne, fun w hw => ?_⟩
        -- Since `finrank (span rows) = 1`, `w` is a `K`-scalar multiple of `w₀`!
        have h1 : ∀ c : K, (c • w₀).1 * v.1 + (c • w₀).2 * v.2 = 0 := fun c => by
          simp [v]; ring
        have hdep : ∃ c : K, w = c • w₀ := by
          have hsub : Submodule.span K {w₀} ≤ Submodule.span K rows :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_mem)
          have hdim1 : Module.finrank K (Submodule.span K {w₀}) = 1 :=
            finrank_span_singleton hw₀_ne
          have hdim_eq : Module.finrank K (Submodule.span K {w₀}) =
              Module.finrank K (Submodule.span K rows) := by
            have hpos : 0 < Module.finrank K (Submodule.span K rows) := by
              have : Module.finrank K (Submodule.span K {w₀}) ≤ Module.finrank K (Submodule.span K rows) :=
                Submodule.finrank_mono hsub
              omega
            omega
          have heq : Submodule.span K {w₀} = Submodule.span K rows :=
            Submodule.eq_of_le_of_finrank_eq hsub hdim_eq
          have : w ∈ Submodule.span K {w₀} := heq ▸ Submodule.subset_span hw
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp this
          exact ⟨c, rfl⟩
        obtain ⟨c, rfl⟩ := hdep
        exact h1 c
    obtain ⟨v, hv_ne, horth⟩ := hex_orth
    let vF : F × F := (v.1, v.2)
    have hfix_sub : ∀ g ∈ Subgroup.closure (S : Set (Equiv.Perm (F × F))),
        monLin g vF = vF := by
      intro g hg
      have hfix_set : ∀ g ∈ monomialAffineGroup K, monLin g vF = vF →
          ∀ h ∈ monomialAffineGroup K, monLin h vF = vF → monLin (g * h) vF = vF := by
        intro g hg hfg h hh hfh
        obtain ⟨sw₁, a₀, a₁, b₀, b₁, _, _, h1⟩ := hg
        obtain ⟨sw₂, c₀, c₁, d₀, d₁, _, _, h2⟩ := hh
        have : monLin (g * h) vF = monLin g (monLin h vF) := by
          cases sw₁ <;> cases sw₂ <;> ext <;> simp [monLin, Equiv.Perm.mul_apply, h1, h2] <;> ring
        rw [this, hfh, hfg]
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · intro g hgS
        have h0 := horth (rowVec g 0) ⟨g, hgS, 0, rfl⟩
        have h1 := horth (rowVec g 1) ⟨g, hgS, 1, rfl⟩
        have hev := hrow_eval g hgS vF
        have : monLin g vF - vF = 0 := by
          rw [hev]; ext
          · have := congrArg Subtype.val h0; simpa using this
          · have := congrArg Subtype.val h1; simpa using this
        exact sub_eq_zero.mp this
      · ext <;> simp [monLin]
      · intro g h hgm hhm ihg ihh
        exact hfix_set g (hS ▸ hgm) ihg h (hS ▸ hhm) ihh
      · intro g hgm ihg
        have hmem : g ∈ monomialAffineGroup K := hS ▸ hgm
        have hinv : g⁻¹ ∈ monomialAffineGroup K := (monomialAffineGroup K).inv_mem hmem
        obtain ⟨sw₁, a₀, a₁, b₀, b₁, _, _, h1⟩ := hmem
        obtain ⟨sw₂, c₀, c₁, d₀, d₁, _, _, h2⟩ := hinv
        have hmul : monLin (g⁻¹ * g) vF = monLin g⁻¹ (monLin g vF) := by
          simp only [monLin, Equiv.Perm.mul_apply]
          have hlin_sub : ∀ p q : F × F, g⁻¹ p - g⁻¹ q = monLin g⁻¹ (p - q) := by
            intro p q; cases sw₂ <;> ext <;> simp [monLin, h2] <;> ring
          have hgv : g⁻¹ (g vF) = vF := by change (g⁻¹ * g) vF = vF; simp
          have hg0 : g⁻¹ (g (0, 0)) = (0, 0) := by change (g⁻¹ * g) (0, 0) = (0, 0); simp
          exact hlin_sub (g vF) (g (0, 0))
        rw [inv_mul_cancel, ihg] at hmul
        have h10 : monLin (1 : Equiv.Perm (F × F)) vF = vF := by ext <;> simp [monLin]
        rw [h10] at hmul; exact hmul.symm
    -- Apply to the scalar dilation `lam * I_2`!
    obtain ⟨lam, hlam0, hlam1⟩ := hK_ge
    let dil := mkMonomialPerm K false lam lam hlam0 hlam0 0 0
    have hdil : dil ∈ Subgroup.closure (S : Set _) := hS ▸ mkMonomialPerm_isMem K false lam lam hlam0 hlam0 0 0
    have hfix_dil := hfix_sub dil hdil
    have : (lam : F) * v.1 = v.1 ∧ (lam : F) * v.2 = v.2 := by
      simpa [monLin, dil, mkMonomialPerm, vF, Prod.ext_iff] using hfix_dil
    have hlamF : (lam : F) ≠ 1 := by intro h; exact hlam1 (Subtype.ext h)
    have hv1 : (v.1 : F) = 0 := by
      have : ((lam : F) - 1) * v.1 = 0 := by linear_combination this.1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hlamF)
    have hv2 : (v.2 : F) = 0 := by
      have : ((lam : F) - 1) * v.2 = 0 := by linear_combination this.2
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hlamF)
    exact hv_ne (Prod.ext (Subtype.ext hv1) (Subtype.ext hv2))
  -- Pick two linearly independent rows `(g₁, r₁)` and `(g₂, r₂)` in `rows`!
  have htwo_indep : ∃ (p₁ p₂ : Equiv.Perm (F × F) × Fin 2),
      p₁.1 ∈ S ∧ p₂.1 ∈ S ∧ p₁ ≠ p₂ ∧
      (rowVec p₁.1 p₁.2).1 * (rowVec p₂.1 p₂.2).2 -
        (rowVec p₁.1 p₁.2).2 * (rowVec p₂.1 p₂.2).1 ≠ 0 := by
    by_contra hnone; push Not at hnone
    -- Pick any nonzero row `w₀ ∈ rows`; every row in `rows` is a scalar multiple of `w₀`!
    have hex_nz : ∃ p₁ : Equiv.Perm (F × F) × Fin 2, p₁.1 ∈ S ∧ rowVec p₁.1 p₁.2 ≠ 0 := by
      by_contra hall; push Not at hall
      have : Submodule.span K rows = ⊥ :=
        Submodule.span_eq_bot.mpr fun w ⟨g, hg, r, hr⟩ => by rw [← hr]; exact hall (g, r) hg
      exact (by simp : (⊤ : Submodule K (K × K)) ≠ ⊥) (hrows_span ▸ this)
    obtain ⟨p₁, hp₁S, hp₁_ne⟩ := hex_nz
    let w₀ := rowVec p₁.1 p₁.2
    have hsub : rows ⊆ (Submodule.span K {w₀} : Set (K × K)) := by
      rintro w ⟨g, hg, r, rfl⟩
      by_cases hpeq : (g, r) = p₁
      · have : rowVec g r = w₀ := by
          have h1' : g = p₁.1 := congrArg Prod.fst hpeq
          have h2' : r = p₁.2 := congrArg Prod.snd hpeq
          rw [h1', h2']
        rw [this]; exact Submodule.subset_span rfl
      · have hdet : w₀.1 * (rowVec g r).2 - w₀.2 * (rowVec g r).1 = 0 :=
          hnone p₁ (g, r) hp₁S hg (Ne.symm hpeq)
        by_cases h1 : w₀.1 ≠ 0
        · refine Submodule.mem_span_singleton.mpr ⟨(rowVec g r).1 / w₀.1, ?_⟩
          apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · field_simp [h1]
          · field_simp [h1]; have hdetF : (w₀.1 : F) * (rowVec g r).2 - (w₀.2 : F) * (rowVec g r).1 = 0 := by exact_mod_cast hdet
            have := congrArg (fun x : K => x) hdet; linear_combination -hdet
        · push Not at h1
          have h2 : w₀.2 ≠ 0 := fun h2 => hp₁_ne (Prod.ext h1 h2)
          refine Submodule.mem_span_singleton.mpr ⟨(rowVec g r).2 / w₀.2, ?_⟩
          apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · rw [h1, mul_zero]; rw [h1] at hdet; simp at hdet; exact (hdet.resolve_left h2).symm
          · field_simp [h2]
    have hle : Submodule.span K rows ≤ Submodule.span K {w₀} := Submodule.span_le.mpr hsub
    rw [hrows_span] at hle
    have hdim_top : Module.finrank K (⊤ : Submodule K (K × K)) = 2 := by simp
    have hdim_one : Module.finrank K (Submodule.span K {w₀}) = 1 := finrank_span_singleton hp₁_ne
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨p₁, p₂, hp₁S, hp₂S, hne_p, hdet_ne⟩ := htwo_indep
  -- Solve the `2 × 2` linear system `(M_{p₁} - I)_{r₁} · u = -b_{p₁, r₁}`, `(M_{p₂} - I)_{r₂} · u = -b_{p₂, r₂}`!
  let coord : F × F → Fin 2 → F := fun b r => match r with | ⟨0, _⟩ => b.1 | ⟨1, _⟩ => b.2
  let detK : K := (rowVec p₁.1 p₁.2).1 * (rowVec p₂.1 p₂.2).2 -
                  (rowVec p₁.1 p₁.2).2 * (rowVec p₂.1 p₂.2).1
  have hdetF : (detK : F) ≠ 0 := by exact_mod_cast hdet_ne
  let rhs₁ : F := -(coord (monTrans p₁.1) p₁.2)
  let rhs₂ : F := -(coord (monTrans p₂.1) p₂.2)
  let u : F × F :=
    (((rowVec p₂.1 p₂.2).2 * rhs₁ - (rowVec p₁.1 p₁.2).2 * rhs₂) / (detK : F),
     (-(rowVec p₂.1 p₂.2).1 * rhs₁ + (rowVec p₁.1 p₁.2).1 * rhs₂) / (detK : F))
  -- Conjugate `S` by `transPerm u`!
  let S' : Finset (Equiv.Perm (F × F)) := S.image fun g => (transPerm u)⁻¹ * g * transPerm u
  have hS'_cl : Subgroup.closure (S' : Set (Equiv.Perm (F × F))) = monomialAffineGroup K := by
    have hTu : transPerm u ∈ monomialAffineGroup K :=
      ⟨false, 1, 1, u.1, u.2, one_ne_zero, one_ne_zero, fun p => by ext <;> simp [transPerm]⟩
    let conj : Equiv.Perm (F × F) ≃* Equiv.Perm (F × F) := MulAut.conj (transPerm u)⁻¹
    have hmap : S' = S.image conj := by
      ext g; simp [S', conj]
    have hmap' : (S' : Set (Equiv.Perm (F × F))) = conj.toMonoidHom '' (S : Set (Equiv.Perm (F × F))) := by
      ext g; simp [S', conj]
    rw [hmap', ← MonoidHom.map_closure, hS]
    ext g; constructor
    · rintro ⟨h, hh, rfl⟩
      exact (monomialAffineGroup K).mul_mem
        ((monomialAffineGroup K).mul_mem ((monomialAffineGroup K).inv_mem hTu) hh) hTu
    · intro hg
      refine ⟨transPerm u * g * (transPerm u)⁻¹, ?_, ?_⟩
      · exact (monomialAffineGroup K).mul_mem
          ((monomialAffineGroup K).mul_mem hTu hg) ((monomialAffineGroup K).inv_mem hTu)
      · dsimp [conj, MulAut.conj_apply]; group
  -- Two entries of the conjugated generators are `0`!
  have hsolve :
      (rowVec p₁.1 p₁.2).1 * u.1 + (rowVec p₁.1 p₁.2).2 * u.2 = rhs₁ ∧
      (rowVec p₂.1 p₂.2).1 * u.1 + (rowVec p₂.1 p₂.2).2 * u.2 = rhs₂ := by
    have hd : (detK : F) = (rowVec p₁.1 p₁.2).1 * (rowVec p₂.1 p₂.2).2 -
        (rowVec p₁.1 p₁.2).2 * (rowVec p₂.1 p₂.2).1 := by simp [detK]
    constructor
    · dsimp only [u]; field_simp [hdetF]; rw [hd]; ring
    · dsimp only [u]; field_simp [hdetF]; rw [hd]; ring
  have hzero₁ : coord (monTrans ((transPerm u)⁻¹ * p₁.1 * transPerm u)) p₁.2 = 0 := by
    rw [(transPerm_conj_apply (hS_mem p₁.1 hp₁S) u).1, hrow_eval p₁.1 hp₁S u]
    have hs : (rowVec p₁.1 p₁.2).1 * u.1 + (rowVec p₁.1 p₁.2).2 * u.2 = rhs₁ := hsolve.1
    cases h : p₁.2 using Fin.cases with
    | zero =>
      rw [h] at hs
      change (monTrans p₁.1).1 + ((rowVec p₁.1 0).1 * u.1 + (rowVec p₁.1 0).2 * u.2) = 0
      rw [hs]; simp [rhs₁, h, coord]
    | succ j =>
      have h1 : p₁.2 = 1 := by have : j = 0 := Subsingleton.elim _ _; rw [h, this]; rfl
      have hj : j.succ = (1 : Fin 2) := by rw [← h, h1]
      rw [h1] at hs; rw [hj]
      change (monTrans p₁.1).2 + ((rowVec p₁.1 1).1 * u.1 + (rowVec p₁.1 1).2 * u.2) = 0
      rw [hs]; simp [rhs₁, h1, coord]
  have hzero₂ : coord (monTrans ((transPerm u)⁻¹ * p₂.1 * transPerm u)) p₂.2 = 0 := by
    rw [(transPerm_conj_apply (hS_mem p₂.1 hp₂S) u).1, hrow_eval p₂.1 hp₂S u]
    have hs : (rowVec p₂.1 p₂.2).1 * u.1 + (rowVec p₂.1 p₂.2).2 * u.2 = rhs₂ := hsolve.2
    cases h : p₂.2 using Fin.cases with
    | zero =>
      rw [h] at hs
      change (monTrans p₂.1).1 + ((rowVec p₂.1 0).1 * u.1 + (rowVec p₂.1 0).2 * u.2) = 0
      rw [hs]; simp [rhs₂, h, coord]
    | succ j =>
      have h1 : p₂.2 = 1 := by have : j = 0 := Subsingleton.elim _ _; rw [h, this]; rfl
      have hj : j.succ = (1 : Fin 2) := by rw [← h, h1]
      rw [h1] at hs; rw [hj]
      change (monTrans p₂.1).2 + ((rowVec p₂.1 1).1 * u.1 + (rowVec p₂.1 1).2 * u.2) = 0
      rw [hs]; simp [rhs₂, h1, coord]
  -- Remaining `≤ 2 * S.card - 2` entries span a `K`-submodule `W ≤ F`!
  let allEntries : Finset (Equiv.Perm (F × F) × Fin 2) := S.product Finset.univ
  let remEntries : Finset (Equiv.Perm (F × F) × Fin 2) := (allEntries.erase p₁).erase p₂
  have hrem_card : remEntries.card = 2 * S.card - 2 := by
    have hp₁_mem : p₁ ∈ allEntries := Finset.mem_product.mpr ⟨hp₁S, Finset.mem_univ _⟩
    have hp₂_mem : p₂ ∈ allEntries.erase p₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hne_p, Finset.mem_product.mpr ⟨hp₂S, Finset.mem_univ _⟩⟩
    have hp_all : allEntries.card = 2 * S.card := by
      simp [allEntries, Finset.card_product, mul_comm]
    rw [Finset.card_erase_of_mem hp₂_mem, Finset.card_erase_of_mem hp₁_mem, hp_all]; omega
  let gens : Finset F := remEntries.image fun p =>
    coord (monTrans ((transPerm u)⁻¹ * p.1 * transPerm u)) p.2
  let W : Submodule K F := Submodule.span K (gens : Set F)
  -- `{g ∈ monomialAffineGroup K | (monTrans g).1 ∈ W ∧ (monTrans g).2 ∈ W}` is a subgroup!
  let subW : Subgroup (Equiv.Perm (F × F)) :=
    { carrier := {g | IsMonomialAffinePerm K g ∧ (monTrans g).1 ∈ W ∧ (monTrans g).2 ∈ W}
      one_mem' := ⟨(monomialAffineGroup K).one_mem, W.zero_mem, W.zero_mem⟩
      mul_mem' := by
        rintro g h ⟨hg, hg1, hg2⟩ ⟨hh, hh1, hh2⟩
        refine ⟨(monomialAffineGroup K).mul_mem hg hh, ?_, ?_⟩
        · obtain ⟨sw, a₀, a₁, b₀, b₁, _, _, hge⟩ := hg
          have hb : b₀ ∈ W ∧ b₁ ∈ W := by
            have hg0 : g (0, 0) = (b₀, b₁) := by cases sw <;> simp [hge]
            rw [monTrans, hg0] at hg1 hg2; exact ⟨hg1, hg2⟩
          cases sw <;> simp only [monTrans, Equiv.Perm.mul_apply, hge, Bool.false_eq_true, ↓reduceIte]
          · exact W.add_mem (W.smul_mem a₀ hh1) hb.1
          · exact W.add_mem (W.smul_mem a₀ hh2) hb.1
        · obtain ⟨sw, a₀, a₁, b₀, b₁, _, _, hge⟩ := hg
          have hb : b₀ ∈ W ∧ b₁ ∈ W := by
            have hg0 : g (0, 0) = (b₀, b₁) := by cases sw <;> simp [hge]
            rw [monTrans, hg0] at hg1 hg2; exact ⟨hg1, hg2⟩
          cases sw <;> simp only [monTrans, Equiv.Perm.mul_apply, hge, Bool.false_eq_true, ↓reduceIte]
          · exact W.add_mem (W.smul_mem a₁ hh2) hb.2
          · exact W.add_mem (W.smul_mem a₁ hh1) hb.2
      inv_mem' := by
        rintro g ⟨hg, hg1, hg2⟩
        refine ⟨(monomialAffineGroup K).inv_mem hg, ?_, ?_⟩
        · obtain ⟨sw, a₀, a₁, b₀, b₁, ha₀, ha₁, hge⟩ := hg
          have hb : b₀ ∈ W ∧ b₁ ∈ W := by
            have hg0 : g (0, 0) = (b₀, b₁) := by cases sw <;> simp [hge]
            rw [monTrans, hg0] at hg1 hg2; exact ⟨hg1, hg2⟩
          have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
          have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
          have hginv : g⁻¹ (0, 0) =
              if sw then (-(a₁ : F)⁻¹ * b₁, -(a₀ : F)⁻¹ * b₀)
              else (-(a₀ : F)⁻¹ * b₀, -(a₁ : F)⁻¹ * b₁) := by
            apply g.injective; have hL : g (g⁻¹ (0, 0)) = (0, 0) := by change (g * g⁻¹) (0, 0) = (0, 0); simp
            rw [hL]; cases sw <;> simp [hge] <;> constructor <;> field_simp [h0, h1] <;> ring
          cases sw <;> simp only [monTrans, hginv, Bool.false_eq_true, ↓reduceIte]
          · have := W.neg_mem (W.smul_mem a₀⁻¹ hb.1); simpa only [Subfield.smul_def, Subfield.coe_inv, smul_eq_mul, neg_mul] using this
          · have := W.neg_mem (W.smul_mem a₁⁻¹ hb.2); simpa only [Subfield.smul_def, Subfield.coe_inv, smul_eq_mul, neg_mul] using this
        · obtain ⟨sw, a₀, a₁, b₀, b₁, ha₀, ha₁, hge⟩ := hg
          have hb : b₀ ∈ W ∧ b₁ ∈ W := by
            have hg0 : g (0, 0) = (b₀, b₁) := by cases sw <;> simp [hge]
            rw [monTrans, hg0] at hg1 hg2; exact ⟨hg1, hg2⟩
          have h0 : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀
          have h1 : (a₁ : F) ≠ 0 := by exact_mod_cast ha₁
          have hginv : g⁻¹ (0, 0) =
              if sw then (-(a₁ : F)⁻¹ * b₁, -(a₀ : F)⁻¹ * b₀)
              else (-(a₀ : F)⁻¹ * b₀, -(a₁ : F)⁻¹ * b₁) := by
            apply g.injective; have hL : g (g⁻¹ (0, 0)) = (0, 0) := by change (g * g⁻¹) (0, 0) = (0, 0); simp
            rw [hL]; cases sw <;> simp [hge] <;> constructor <;> field_simp [h0, h1] <;> ring
          cases sw <;> simp only [monTrans, hginv, Bool.false_eq_true, ↓reduceIte]
          · have := W.neg_mem (W.smul_mem a₁⁻¹ hb.2); simpa only [Subfield.smul_def, Subfield.coe_inv, smul_eq_mul, neg_mul] using this
          · have := W.neg_mem (W.smul_mem a₀⁻¹ hb.1); simpa only [Subfield.smul_def, Subfield.coe_inv, smul_eq_mul, neg_mul] using this }
  have hS'_in_subW : (S' : Set (Equiv.Perm (F × F))) ⊆ (subW : Set (Equiv.Perm (F × F))) := by
    intro g' hg'
    obtain ⟨g, hgS, rfl⟩ := Finset.mem_image.mp hg'
    have hmem : IsMonomialAffinePerm K ((transPerm u)⁻¹ * g * transPerm u) :=
      (monomialAffineGroup K).mul_mem
        ((monomialAffineGroup K).mul_mem
          ((monomialAffineGroup K).inv_mem ⟨false, 1, 1, u.1, u.2, one_ne_zero, one_ne_zero,
            fun p => by ext <;> simp [transPerm]⟩)
          (hS_mem g hgS))
        ⟨false, 1, 1, u.1, u.2, one_ne_zero, one_ne_zero, fun p => by ext <;> simp [transPerm]⟩
    have hentry : ∀ r : Fin 2, coord (monTrans ((transPerm u)⁻¹ * g * transPerm u)) r ∈ W := by
      intro r
      by_cases h1 : (g, r) = p₁
      · have hg1' : g = p₁.1 := congrArg Prod.fst h1
        have hr1' : r = p₁.2 := congrArg Prod.snd h1
        rw [hg1', hr1', hzero₁]; exact W.zero_mem
      · by_cases h2 : (g, r) = p₂
        · have hg2' : g = p₂.1 := congrArg Prod.fst h2
          have hr2' : r = p₂.2 := congrArg Prod.snd h2
          rw [hg2', hr2', hzero₂]; exact W.zero_mem
        · apply Submodule.subset_span
          exact Finset.mem_image.mpr ⟨(g, r),
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1,
              Finset.mem_product.mpr ⟨hgS, Finset.mem_univ _⟩⟩⟩, rfl⟩
    exact ⟨hmem, hentry 0, hentry 1⟩
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]; intro x _
    have htx : transPerm (x, 0) ∈ monomialAffineGroup K :=
      ⟨false, 1, 1, x, 0, one_ne_zero, one_ne_zero, fun p => by ext <;> simp [transPerm]⟩
    rw [← hS'_cl] at htx
    have := ((Subgroup.closure_le subW).mpr hS'_in_subW) htx
    simpa [monTrans, transPerm] using this.2.1
  calc Module.finrank K F
      = Module.finrank K W := by rw [hW_top, finrank_top]
    _ ≤ gens.card := by
        simpa [W] using finrank_span_le_card (R := K) (s := (gens : Set F))
    _ ≤ remEntries.card := Finset.card_image_le
    _ = 2 * S.card - 2 := hrem_card

/-- **Section 7 Main Theorem:** For any finite field `F` of characteristic `2`, subfield `K`
with `4 ≤ |K|` and primitive root `λ ∈ K*`, and `k ≥ 3` with `finrank K F = 2k - 2`,
`monomialAffineGroup K` has exact minimum generator count `k`. -/
theorem monomialAffineGroup_minGenCount {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (K : Subfield F) [Fintype K] (k : ℕ) (hk : 3 ≤ k)
    (hdim : Module.finrank K F = 2 * k - 2)
    (hK_ge : 4 ≤ Fintype.card K) :
    HasMinGenCount (monomialAffineGroup K) k := by
  classical
  have : CharP K 2 := ⟨fun n =>
    ⟨fun h => (CharP.cast_eq_zero_iff F 2 n).mp (by rw [show (n : F) = ((n : K) : F) by simp, h]; rfl), fun h => Subtype.ext (by rw [show ((n : K) : F) = (n : F) by simp]; exact (CharP.cast_eq_zero_iff F 2 n).mpr h)⟩⟩
  -- Choose a generator `lam` of `Kˣ`
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  let lam : K := u.1
  have hlam0 : lam ≠ 0 := u.ne_zero
  have hlam1 : lam ≠ 1 := by
    intro h1
    have hu1 : u = 1 := Units.ext h1
    have : ∀ x : Kˣ, x = 1 := fun x => by
      obtain ⟨n, hn⟩ := hu x; simp [hu1] at hn; exact hn.symm
    have hcard : Fintype.card Kˣ = 1 := Fintype.card_eq_one_iff.mpr ⟨1, this⟩
    have : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
    omega
  have hlam_gen : ∀ a : K, a ≠ 0 → ∃ m : ℕ, lam ^ m = a := fun a ha => by
    obtain ⟨n, hn⟩ := hu (Units.mk0 a ha)
    have hpos : orderOf u > 0 := orderOf_pos u
    have hnn : 0 ≤ n % (orderOf u : ℤ) := Int.emod_nonneg n (by omega)
    refine ⟨(n % (orderOf u : ℤ)).toNat, ?_⟩
    have : u ^ (n % (orderOf u : ℤ)).toNat = u ^ n := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]; exact zpow_mod_orderOf u n
    exact congrArg Units.val (this.trans hn)
  -- Lower bound: `k ≤ S.card` for every generating set `S`
  have hlow : ∀ S : Finset (Equiv.Perm (F × F)),
      Subgroup.closure (S : Set (Equiv.Perm (F × F))) = monomialAffineGroup K → k ≤ S.card := by
    intro S hS
    have : FiniteDimensional K F := Module.finite_of_finrank_pos (by omega)
    have h := monomialAffineGroup_genCount_ge K ⟨lam, hlam0, hlam1⟩ S hS
    omega
  -- Upper bound: explicit `k` generators from a `K`-basis `b : Fin (2k - 2) → F`
  let h := 2 * k - 2
  have hh_eq : Module.finrank K F = h := hdim
  let b : Module.Basis (Fin h) K F := Module.finBasisOfFinrankEq K F hh_eq
  let g0 : Equiv.Perm (F × F) := mkMonomialPerm K true 1 1 one_ne_zero one_ne_zero (b ⟨0, by omega⟩) 0
  let g1 : Equiv.Perm (F × F) := mkMonomialPerm K false lam 1 hlam0 one_ne_zero 0 (b ⟨1, by omega⟩)
  let gTrans : Fin (k - 2) → Equiv.Perm (F × F) := fun m =>
    mkMonomialPerm K false 1 1 one_ne_zero one_ne_zero
      (b ⟨2 + 2 * m.val, by omega⟩) (b ⟨3 + 2 * m.val, by omega⟩)
  let S : Finset (Equiv.Perm (F × F)) :=
    insert g0 (insert g1 ((Finset.univ : Finset (Fin (k - 2))).image gTrans))
  have hS_le : S.card ≤ k := by
    calc S.card
        ≤ 1 + (insert g1 ((Finset.univ : Finset (Fin (k - 2))).image gTrans)).card := by
          have := Finset.card_insert_le g0 (insert g1 ((Finset.univ : Finset (Fin (k - 2))).image gTrans)); simp only [add_comm 1]; omega
      _ ≤ 1 + (1 + ((Finset.univ : Finset (Fin (k - 2))).image gTrans).card) := by
          have := Finset.card_insert_le g1 ((Finset.univ : Finset (Fin (k - 2))).image gTrans); omega
      _ ≤ 1 + (1 + (Finset.univ : Finset (Fin (k - 2))).card) := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (k - 2)))) (f := gTrans); omega
      _ = k := by simp; omega
  have hS_cl : Subgroup.closure (S : Set (Equiv.Perm (F × F))) = monomialAffineGroup K := by
    let G := Subgroup.closure (S : Set (Equiv.Perm (F × F)))
    have hg0 : g0 ∈ G := Subgroup.subset_closure (by simp [S])
    have hg1 : g1 ∈ G := Subgroup.subset_closure (by simp [S])
    have hgt : ∀ m : Fin (k - 2), gTrans m ∈ G := fun m =>
      Subgroup.subset_closure (by simp [S])
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with rfl | rfl | ⟨m, rfl⟩ <;> exact mkMonomialPerm_isMem ..
    · -- Generate `S_lam = (x, y) ↦ (lam * x, y)`, `swap = (x, y) ↦ (y, x)`, and all translations!
      let t := Fintype.card K
      have ht_even : Even t := by
        obtain ⟨n, _, hn⟩ := FiniteField.card K 2
        refine ⟨2 ^ (n.val - 1), ?_⟩
        have hpos : 0 < n.val := n.2
        have h1 : 2 ^ n.val = 2 ^ (n.val - 1) + 2 ^ (n.val - 1) := by
          have : 2 ^ n.val = 2 * 2 ^ (n.val - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          omega
        change Fintype.card K = _
        rw [hn, h1]
      have ht_odd : Odd (t - 1) := by
        obtain ⟨r, hr⟩ := ht_even
        have : 4 ≤ t := hK_ge
        exact ⟨r - 1, by omega⟩
      have hlam_t1 : lam ^ (t - 1) = 1 := by
        have : u ^ (t - 1) = 1 := by
          have := pow_card_eq_one (G := Kˣ) (x := u)
          rwa [Fintype.card_units] at this
        exact congrArg Units.val this
      have hchar2_add : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
      have hodd_nsmul : ∀ (n : ℕ) (x : F), Odd n → (n : F) * x = x := fun n x hn => by
        obtain ⟨r, hr⟩ := hn; rw [hr]; push_cast
        have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
        simp [h2]
      have hg1_pow : g1 ^ (t - 1) = transPerm (0, b ⟨1, by omega⟩) := by
        have hpow : ∀ n : ℕ, ∀ p : F × F,
            (g1 ^ n) p = ((lam : F) ^ n * p.1, p.2 + (n : F) * b ⟨1, by omega⟩) := by
          intro n; induction n with
          | zero => intro p; simp
          | succ n ih =>
            intro p; ext
            · rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [g1, mkMonomialPerm]; ring
            · rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [g1, mkMonomialPerm]; ring
        apply Equiv.ext; intro p; rw [hpow]
        have h1 : (lam : F) ^ (t - 1) = 1 := by exact_mod_cast hlam_t1
        have h2' := hodd_nsmul (t - 1) (b ⟨1, by omega⟩) ht_odd
        exact Prod.ext (by simp [transPerm, h1]) (by simp [transPerm, h2'])
      have hTb1 : transPerm (0, b ⟨1, by omega⟩) ∈ G := hg1_pow ▸ G.pow_mem hg1 (t - 1)
      have hSlam : mkMonomialPerm K false lam 1 hlam0 one_ne_zero 0 0 ∈ G := by
        have heq : mkMonomialPerm K false lam 1 hlam0 one_ne_zero 0 0 =
            g1 * (transPerm (0, b ⟨1, by omega⟩))⁻¹ := by
          ext p <;> simp [g1, mkMonomialPerm, transPerm]
        rw [heq]; exact G.mul_mem hg1 (G.inv_mem hTb1)
      let Slam := mkMonomialPerm K false lam 1 hlam0 one_ne_zero 0 0
      have hSlam_pow : ∀ (m : ℕ) (p : F × F), (Slam ^ m) p = ((lam : F) ^ m * p.1, p.2) := by
        intro m; induction m with
        | zero => intro p; simp
        | succ m ih => intro p; rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [Slam, mkMonomialPerm]; ring
      -- Helper: from any `transPerm (x, y) ∈ G`, get `transPerm (c * x, 0) ∈ G` for all `c ∈ K`!
      have hproj_x : ∀ (x y : F), transPerm (x, y) ∈ G → ∀ c : K, transPerm ((c : F) * x, 0) ∈ G := by
        intro x y hxy c
        by_cases hc : c = 0
        · subst hc; convert G.one_mem; ext p <;> simp [transPerm]
        · have hlam1F : (lam : F) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlam1)
          have hdiff : transPerm (((lam : F) - 1) * x, 0) ∈ G := by
            have heq : Slam * transPerm (x, y) * Slam⁻¹ * (transPerm (x, y))⁻¹ =
                transPerm (((lam : F) - 1) * x, 0) := by
              have hinv : ∀ p : F × F, Slam⁻¹ p = ((lam : F)⁻¹ * p.1, p.2) := fun p =>
                Slam.injective (by
                  have hL : Slam (Slam⁻¹ p) = p := by change (Slam * Slam⁻¹) p = p; simp
                  rw [hL]; simp [Slam, mkMonomialPerm, show (lam : F) ≠ 0 by exact_mod_cast hlam0])
              have hlamF0 : (lam : F) ≠ 0 := by exact_mod_cast hlam0
              apply Equiv.ext; intro p; exact Prod.ext (by simp only [Equiv.Perm.mul_apply, Slam, mkMonomialPerm, transPerm, Equiv.coe_fn_mk, Prod.add_def]; dsimp; field_simp [hlamF0]; ring) (by simp [Slam, mkMonomialPerm, transPerm])
            rw [← heq]
            exact G.mul_mem (G.mul_mem (G.mul_mem hSlam hxy) (G.inv_mem hSlam)) (G.inv_mem hxy)
          obtain ⟨m, hm⟩ := hlam_gen (c * (lam - 1)⁻¹) (mul_ne_zero hc (inv_ne_zero (sub_ne_zero.mpr hlam1)))
          have hconj : Slam ^ m * transPerm (((lam : F) - 1) * x, 0) * (Slam ^ m)⁻¹ =
              transPerm ((c : F) * x, 0) := by
            have hinv : ∀ p : F × F, (Slam ^ m)⁻¹ p = (((lam : F) ^ m)⁻¹ * p.1, p.2) := fun p =>
              (Slam ^ m).injective (by
                have hL : (Slam ^ m) ((Slam ^ m)⁻¹ p) = p := by change ((Slam ^ m) * (Slam ^ m)⁻¹) p = p; simp
                rw [hL, hSlam_pow]
                ext <;> simp [show (lam : F) ^ m ≠ 0 by exact_mod_cast pow_ne_zero m hlam0])
            apply Equiv.ext; intro p; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hSlam_pow, hinv]
            simp only [transPerm, Equiv.coe_fn_mk, Prod.add_def, add_zero]
            have hmF : (lam : F) ^ m = (c : F) * ((lam : F) - 1)⁻¹ := by exact_mod_cast hm
            ext
            · have hcF0 : (c : F) ≠ 0 := by exact_mod_cast hc
              rw [hmF]; field_simp [hcF0, hlam1F]
            · simp
          rw [← hconj]
          exact G.mul_mem (G.mul_mem (G.pow_mem hSlam m) hdiff) (G.inv_mem (G.pow_mem hSlam m))
      have hproj_y : ∀ (x y : F), transPerm (x, y) ∈ G → transPerm (0, y) ∈ G := by
        intro x y hxy
        have hx : transPerm (x, 0) ∈ G := by simpa using hproj_x x y hxy 1
        have heq : transPerm (0, y) = transPerm (x, y) * (transPerm (x, 0))⁻¹ := by
          ext p <;> simp [transPerm]
        rw [heq]; exact G.mul_mem hxy (G.inv_mem hx)
      -- From `g0^2 = transPerm (b 0, b 0)`, isolate `transPerm (b 0, 0)` and hence `swap = (x, y) ↦ (y, x)`!
      have hg0_sq : g0 ^ 2 = transPerm (b ⟨0, by omega⟩, b ⟨0, by omega⟩) := by
        ext p <;> simp [sq, g0, mkMonomialPerm, transPerm]
      have hTb0 : transPerm (b ⟨0, by omega⟩, 0) ∈ G := by
        simpa using hproj_x _ _ (hg0_sq ▸ G.pow_mem hg0 2) 1
      let swapP : Equiv.Perm (F × F) := mkMonomialPerm K true 1 1 one_ne_zero one_ne_zero 0 0
      have hswap : swapP ∈ G := by
        have heq : swapP = (transPerm (b ⟨0, by omega⟩, 0))⁻¹ * g0 := by
          ext p <;> simp [swapP, g0, mkMonomialPerm, transPerm]
        rw [heq]; exact G.mul_mem (G.inv_mem hTb0) hg0
      have hflip : ∀ (x y : F), transPerm (x, y) ∈ G → transPerm (y, x) ∈ G := fun x y hxy => by
        have heq : swapP * transPerm (x, y) * swapP⁻¹ = transPerm (y, x) := by
          have hinv : ∀ p : F × F, swapP⁻¹ p = (p.2, p.1) := fun p =>
            swapP.injective (by
              have hL : swapP (swapP⁻¹ p) = p := by change (swapP * swapP⁻¹) p = p; simp
              rw [hL]; simp [swapP, mkMonomialPerm])
          ext p <;> simp [swapP, mkMonomialPerm, transPerm]
        rw [← heq]; exact G.mul_mem (G.mul_mem hswap hxy) (G.inv_mem hswap)
      -- All basis translations `(c * b i, 0)` and `(0, c * b i)` are in `G`!
      have hbasis_x : ∀ (i : Fin h) (c : K), transPerm ((c : F) * b i, 0) ∈ G := by
        intro i c
        by_cases h0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this]
          exact hproj_x _ _ (hg0_sq ▸ G.pow_mem hg0 2) c
        · by_cases h1 : i.val = 1
          · have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [this]
            exact hproj_x _ _ (hflip _ _ hTb1) c
          · let m : Fin (k - 2) := ⟨(i.val - 2) / 2, by omega⟩
            have htm : transPerm (b ⟨2 + 2 * m.val, by omega⟩, b ⟨3 + 2 * m.val, by omega⟩) ∈ G := by
              convert hgt m; ext p <;> simp [gTrans, mkMonomialPerm, transPerm]
            by_cases heven : Even i.val
            · have : i = ⟨2 + 2 * m.val, by omega⟩ := Fin.ext (by obtain ⟨r, hr⟩ := heven; simp [m]; omega)
              rw [this]; exact hproj_x _ _ htm c
            · have : i = ⟨3 + 2 * m.val, by omega⟩ := Fin.ext (by
                have hodd := Nat.not_even_iff_odd.mp heven; obtain ⟨r, hr⟩ := hodd; simp [m]; omega)
              rw [this]; exact hproj_x _ _ (hflip _ _ (hproj_y _ _ htm)) c
      -- All translations `transPerm (x, y)` belong to `G`!
      have hall_x : ∀ x : F, transPerm (x, 0) ∈ G := by
        intro x
        rw [← b.sum_repr x]
        have hsum : ∀ s : Finset (Fin h),
            transPerm (∑ i ∈ s, b.repr x i • b i, 0) ∈ G := by
          intro s
          induction s using Finset.induction_on with
          | empty => convert G.one_mem; ext p <;> simp [transPerm]
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi]
            have heq : transPerm (b.repr x i • b i + ∑ j ∈ s, b.repr x j • b j, 0) =
                transPerm ((b.repr x i : F) * b i, 0) * transPerm (∑ j ∈ s, b.repr x j • b j, 0) := by
              apply Equiv.ext; intro p; exact Prod.ext (by simp only [transPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Prod.add_def, Algebra.smul_def]; change p.1 + ((b.repr x i : F) * b i + _) = p.1 + _ + (b.repr x i : F) * b i; ring) (by simp [transPerm])
            rw [heq]; exact G.mul_mem (hbasis_x i (b.repr x i)) ih
        exact hsum Finset.univ
      have hall_trans : ∀ x y : F, transPerm (x, y) ∈ G := fun x y => by
        have heq : transPerm (x, y) = transPerm (x, 0) * transPerm (0, y) := by
          ext p <;> simp [transPerm]
        rw [heq]; exact G.mul_mem (hall_x x) (hflip y 0 (hall_x y))
      -- All diagonal scalings `(x, y) ↦ (a₀ x, a₁ y)` belong to `G`!
      have hdiag : ∀ (a₀ a₁ : K) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0),
          mkMonomialPerm K false a₀ a₁ ha₀ ha₁ 0 0 ∈ G := by
        intro a₀ a₁ ha₀ ha₁
        obtain ⟨m₀, hm₀⟩ := hlam_gen a₀ ha₀
        obtain ⟨m₁, hm₁⟩ := hlam_gen a₁ ha₁
        have heq : mkMonomialPerm K false a₀ a₁ ha₀ ha₁ 0 0 =
            Slam ^ m₀ * (swapP * Slam ^ m₁ * swapP⁻¹) := by
          have hinv : ∀ p : F × F, swapP⁻¹ p = (p.2, p.1) := fun p =>
            swapP.injective (by
              have hL : swapP (swapP⁻¹ p) = p := by change (swapP * swapP⁻¹) p = p; simp
              rw [hL]; simp [swapP, mkMonomialPerm])
          ext p <;> simp [mkMonomialPerm, hSlam_pow, swapP,
            show (lam : F) ^ m₀ = (a₀ : F) by exact_mod_cast hm₀,
            show (lam : F) ^ m₁ = (a₁ : F) by exact_mod_cast hm₁]
        rw [heq]
        exact G.mul_mem (G.pow_mem hSlam m₀)
          (G.mul_mem (G.mul_mem hswap (G.pow_mem hSlam m₁)) (G.inv_mem hswap))
      -- Every element of `monomialAffineGroup K` belongs to `G`!
      rintro g ⟨sw, a₀, a₁, b₀, b₁, ha₀, ha₁, hg⟩
      have hfac : g = transPerm (b₀, b₁) * mkMonomialPerm K false a₀ a₁ ha₀ ha₁ 0 0 *
          (if sw then swapP else 1) := by
        ext p <;> cases sw <;> simp [hg, transPerm, mkMonomialPerm, swapP]
      rw [hfac]
      refine G.mul_mem (G.mul_mem (hall_trans b₀ b₁) (hdiag a₀ a₁ ha₀ ha₁)) ?_
      cases sw <;> simp [hswap]
  have hS_eq : S.card = k := le_antisymm hS_le (hlow S hS_cl)
  exact ⟨⟨S, hS_eq, hS_cl⟩, hlow⟩

end FiniteGroupRankConjecture
