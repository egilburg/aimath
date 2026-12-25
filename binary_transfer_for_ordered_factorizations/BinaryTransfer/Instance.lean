module

public import BinaryTransfer.Transfer
public import BinaryTransfer.FiveFactorOverlap
public import BinaryTransfer.Foundation.FourLetter

@[expose] public section

/-!
# Binary Instance and Overlap-Bound Pullback (Sections 4 & 5)

This module instantiates the general results of `BinaryTransfer` on the four-letter
ordered factorization `Sigma4.factor4` (`BinaryTransfer.Foundation.FourLetter`):
1. `binary_instance_from_transfer`: applying `theorem_1_binary_transfer` at `Sigma4.x` yields a
   binary 5-factor regular ordered factorization `N : Fin 5 → Set (List AB)` with nonfree middle
   `N 2` and free outer factors `N 0, N 1, N 3, N 4`, together with an injective monoid morphism
   `e : List Sigma4 → List AB` satisfying `e ⁻¹' (N i) = Sigma4.factor4 i`.
2. `binary_middle_fails_all_overlapCond`: the binary middle `N 2` fails every finite overlap
   condition `OverlapCond (N 2) p q` — proved both via `theorem_2_five_factor_overlap_equiv`
   and directly via the explicit counterexample chain `e [x], e [y, z], e [t]` with `[]` padding.
3. `transfer_overlapCond_pullback`: for any slot `i` in `theorem_1_binary_transfer`,
   `OverlapCond (N i) p q → OverlapCond (M i) p q`.
-/

set_option autoImplicit false

namespace BinaryTransfer

open BinaryTransfer.Foundation
open BinaryTransfer.Foundation.Sigma4
open BinaryTransfer.Foundation.AB
open Computability

section FourLetterInstance

/-- Every nonempty word in `(xy)*` (`Sigma4.factor4 4`) begins with `Sigma4.x`. -/
theorem factor4_last_starts_with_x :
    ∀ w ∈ Sigma4.factor4 ⟨5 - 1, by omega⟩, w ≠ [] → ∃ t : List Sigma4, w = Sigma4.x :: t := by
  intro w hw hne
  obtain ⟨m, rfl⟩ := mem_wordMonoid_singleton_iff.mp hw
  cases m with
  | zero => simp at hne
  | succ m =>
    rw [wordPower_succ]
    exact ⟨Sigma4.y :: wordPower [Sigma4.x, Sigma4.y] m, rfl⟩

/-- Applying **Theorem 1** (`theorem_1_binary_transfer`) to `Sigma4.factor4` at `Sigma4.x`
produces a binary 5-factor regular ordered factorization with a nonfree middle factor. -/
theorem binary_instance_from_transfer :
    ∃ (N : Fin 5 → Set (List AB)) (e : List Sigma4 → List AB),
      e [] = [] ∧
      (∀ u v, e (u ++ v) = e u ++ e v) ∧
      Function.Injective e ∧
      OrderedFactorization N ∧
      (∀ i : Fin 5, Language.IsRegular (N i)) ∧
      (∀ i : Fin 5, e ⁻¹' (N i) = Sigma4.factor4 i) ∧
      IsFreeSubmonoid (N 0) ∧
      IsFreeSubmonoid (N 1) ∧
      ¬ IsFreeSubmonoid (N 2) ∧
      IsFreeSubmonoid (N 3) ∧
      IsFreeSubmonoid (N 4) := by
  obtain ⟨N, e, he_nil, he_app, he_inj, hN, hpre, hfree, hreg⟩ :=
    theorem_1_binary_transfer Sigma4.x (by omega) Sigma4.orderedFactorization_fourLetter
      factor4_last_starts_with_x
  have hreg4 : ∀ i : Fin 5, Language.IsRegular (Sigma4.factor4 i) := by
    intro i
    fin_cases i
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.z, Sigma4.t])
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.y])
    · exact Sigma4.L4_isRegular
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.z])
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.x, Sigma4.y])
  refine ⟨N, e, he_nil, he_app, he_inj, hN, fun i => (hreg i).mpr (hreg4 i), hpre, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hfree 0).mpr (isFreeSubmonoid_singleton (by simp))
  · exact (hfree 1).mpr (isFreeSubmonoid_singleton (by simp))
  · intro h
    exact Sigma4.L4_not_isFreeSubmonoid ((hfree 2).mp h)
  · exact (hfree 3).mpr (isFreeSubmonoid_singleton (by simp))
  · exact (hfree 4).mpr (isFreeSubmonoid_singleton (by simp))

/-- For any 5-factor ordered factorization `N` whose middle factor `N 2` is not free,
the middle factor fails `OverlapCond (N 2) p q` for every `p, q : ℕ`. -/
theorem binary_middle_fails_all_overlapCond
    {N : Fin 5 → Set (List AB)} (hN : OrderedFactorization N)
    (hnfree : ¬ IsFreeSubmonoid (N 2)) :
    ∀ p q : ℕ, ¬ OverlapCond (N 2) p q := by
  intro p q hC
  exact hnfree ((theorem_2_five_factor_overlap_equiv hN).2.mpr ⟨p, q, hC⟩)

/-- Direct counterexample witness (Section 5, final paragraph):
for any word set `N` and monoid morphism `e : List Sigma4 → List AB` with `e ⁻¹' N = L4`,
pulling back along `e` on `e [x], e [y, z], e [t]` witnesses `¬ OverlapCond N p q` directly
without invoking Theorem 2. -/
theorem binary_middle_direct_counterexample {N : Set (List AB)}
    (e : List Sigma4 → List AB)
    (he_app : ∀ u v, e (u ++ v) = e u ++ e v) (hpre : e ⁻¹' N = Sigma4.L4) :
    ∀ p q : ℕ, ¬ OverlapCond N p q := by
  intro p q hC
  have hL4 : OverlapCond Sigma4.L4 p q := overlapCond_pullback e he_app hpre hC
  have hst : IsStable Sigma4.L4 := overlapCond_implies_stable Sigma4.L4_isWordSubmonoid hL4
  have hyz : [Sigma4.y, Sigma4.z] ∈ Sigma4.L4 :=
    hst [Sigma4.x] [Sigma4.y, Sigma4.z] [Sigma4.t]
      Sigma4.x_mem_L4 Sigma4.xyz_mem_L4 Sigma4.yzt_mem_L4 Sigma4.t_mem_L4
  exact Sigma4.yz_notMem_L4 hyz

/-- Instantiating the binary transfer on `Sigma4.factor4` gives a regular 5-factor binary ordered
factorization whose middle is nonfree, not finitely generated, and fails every finite overlap bound. -/
theorem binary_instance_summary :
    ∃ (N : Fin 5 → Set (List AB)) (e : List Sigma4 → List AB),
      e [] = [] ∧
      (∀ u v, e (u ++ v) = e u ++ e v) ∧
      Function.Injective e ∧
      OrderedFactorization N ∧
      (∀ i : Fin 5, Language.IsRegular (N i)) ∧
      (∀ i : Fin 5, e ⁻¹' (N i) = Sigma4.factor4 i) ∧
      IsFreeSubmonoid (N 0) ∧
      IsFreeSubmonoid (N 1) ∧
      ¬ IsFreeSubmonoid (N 2) ∧
      ¬ IsFinitelyGenerated (N 2) ∧
      IsFreeSubmonoid (N 3) ∧
      IsFreeSubmonoid (N 4) ∧
      (∀ p q : ℕ, ¬ OverlapCond (N 2) p q) := by
  let N := transferFactors Sigma4.x Sigma4.factor4
  let e := eGen Sigma4.x
  have hN : OrderedFactorization N :=
    orderedFactorization_transfer Sigma4.x Sigma4.orderedFactorization_fourLetter
      (by simpa [Fin.last] using factor4_last_starts_with_x)
  have hreg4 : ∀ i : Fin 5, Language.IsRegular (Sigma4.factor4 i) := by
    intro i
    fin_cases i
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.z, Sigma4.t])
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.y])
    · exact Sigma4.L4_isRegular
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.z])
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.x, Sigma4.y])
  have hreg : ∀ i : Fin 5, Language.IsRegular (N i) := by
    intro i
    dsimp [N, transferFactors]
    split_ifs
    · exact (isRegular_transferH_iff Sigma4.x).mpr (hreg4 i)
    · exact (isRegular_transferK_iff Sigma4.x).mpr (hreg4 i)
  have h0 : IsFreeSubmonoid (N 0) :=
    (isFreeSubmonoid_transferK_iff Sigma4.x (Sigma4.factor4_isWordSubmonoid 0)).mpr
      (isFreeSubmonoid_singleton (by simp))
  have h1 : IsFreeSubmonoid (N 1) :=
    (isFreeSubmonoid_transferK_iff Sigma4.x (Sigma4.factor4_isWordSubmonoid 1)).mpr
      (isFreeSubmonoid_singleton (by simp))
  have h2 : ¬ IsFreeSubmonoid (N 2) := by
    intro h
    exact Sigma4.L4_not_isFreeSubmonoid
      ((isFreeSubmonoid_transferK_iff Sigma4.x (Sigma4.factor4_isWordSubmonoid 2)).mp h)
  have hnfg2 : ¬ IsFinitelyGenerated (N 2) := by
    change ¬ IsFinitelyGenerated (transferK Sigma4.x Sigma4.L4)
    exact not_isFinitelyGenerated_transferK Sigma4.x Sigma4.L4_isWordSubmonoid
      Sigma4.L4_infinite_indecomposables
  have h3 : IsFreeSubmonoid (N 3) :=
    (isFreeSubmonoid_transferK_iff Sigma4.x (Sigma4.factor4_isWordSubmonoid 3)).mpr
      (isFreeSubmonoid_singleton (by simp))
  have h4 : IsFreeSubmonoid (N 4) :=
    (isFreeSubmonoid_transferH_iff Sigma4.x (Sigma4.factor4_isWordSubmonoid 4)
      (by simpa [Fin.last] using factor4_last_starts_with_x)).mpr
      (isFreeSubmonoid_singleton (by simp))
  exact ⟨N, e, eGen_nil Sigma4.x, eGen_append Sigma4.x, eGen_injective Sigma4.x, hN, hreg,
    preimage_eGen_transferFactors Sigma4.x Sigma4.factor4, h0, h1, h2, hnfg2, h3, h4,
    binary_middle_fails_all_overlapCond hN h2⟩

end FourLetterInstance

section OverlapPullback

/-- **Section 5 overlap pullback**: for every slot `i`, including the merged last slot,
if `e` is a monoid morphism with `e ⁻¹' (N i) = M i`, then `OverlapCond (N i) p q → OverlapCond (M i) p q`. -/
theorem transfer_overlapCond_pullback {A B : Type*} {n : ℕ}
    {M : Fin n → Set (List A)} {N : Fin n → Set (List B)}
    (e : List A → List B) (he_app : ∀ u v, e (u ++ v) = e u ++ e v)
    (hpre : ∀ i : Fin n, e ⁻¹' (N i) = M i)
    (i : Fin n) (p q : ℕ) :
    OverlapCond (N i) p q → OverlapCond (M i) p q :=
  overlapCond_pullback e he_app (hpre i)

end OverlapPullback

end BinaryTransfer
