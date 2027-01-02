module

public import FullCyclesInPrefixCodes

@[expose] public section

set_option autoImplicit false

/-!
# Palomar Solution for *Full cycles in the groups of finite maximal codes*

Supplies complete, unconditional proofs of all 14 headline Comparator endpoints from
`Challenge.lean`, using only the standard Lean axioms `propext`, `Quot.sound`, and
`Classical.choice`, with zero `sorry`.
-/

namespace FullCyclesInPrefixCodesPalomar

open FullCyclesInPrefixCodes

private theorem subgroup_eq_dfaGroup {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) {D : Finset Q} (hD : IsMinImage M D)
    (G : Subgroup (Equiv.Perm {q : Q // q ∈ D}))
    (hG : ∀ g : Equiv.Perm {q : Q // q ∈ D}, g ∈ G ↔ g ∈ dfaPermSet M D) :
    G = dfaGroup M D hD := by
  ext g; exact hG g

theorem bifix_letter_order_eq_degree {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hret : EventuallyReturns M)
    (hbifix : IsBifixCode (firstReturns M))
    (b : α) (m : ℕ) (hm : IsLetterOrder (firstReturns M) b m)
    {D : Finset Q} (hD : IsMinImage M D) :
    D.card = m :=
  FullCyclesInPrefixCodes.bifix_letter_order_eq_degree M hret hbifix b m hm hD

theorem prefix_letter_order_eq_degree_hasFullCycle {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hret : EventuallyReturns M)
    (b : α) (m : ℕ) (hm : IsLetterOrder (firstReturns M) b m)
    {D : Finset Q} (hD : IsMinImage M D) (hdm : D.card = m)
    (G : Subgroup (Equiv.Perm {q : Q // q ∈ D}))
    (hG : ∀ g : Equiv.Perm {q : Q // q ∈ D}, g ∈ G ↔ g ∈ dfaPermSet M D) :
    HasFullCycle G := by
  rw [subgroup_eq_dfaGroup M hD G hG]
  exact FullCyclesInPrefixCodes.prefix_letter_order_eq_degree_hasFullCycle M hret b m hm hD hdm

theorem arbitrary_code_letter_order_ge_two_mul_degree {α Ω : Type*}
    [DecidableEq α] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {a : α} {m : ℕ} (hm : IsLetterOrder X a m)
    {G : Subgroup (Equiv.Perm Ω)} (hG : IsCodeGroupOf X G)
    (hno : ¬ HasFullCycle G) :
    2 * Fintype.card Ω ≤ m :=
  FullCyclesInPrefixCodes.finite_code_letter_order_ge_two_mul_degree hfin hmax hm hG hno

theorem base_k3_code_groups :
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      IsLetterOrder X 0 24 ∧ IsLetterOrder X 1 12 ∧
      ∃ G : Subgroup (Equiv.Perm (Fin 6)), IsCodeGroupOf X G ∧
        (∀ g, g ∈ G ↔ IsEvenBlockPerm 3 g) ∧ Nat.card G = 36 ∧
        Group.IsSolvable G ∧ ¬ HasFullCycle G) ∧
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      IsIndecomposablePrefixCode X ∧
      IsLetterOrder X 0 24 ∧ IsLetterOrder X 1 12 ∧
      ∃ G : Subgroup (Equiv.Perm (Fin 6)), IsCodeGroupOf X G ∧
        G = alternatingGroup (Fin 6) ∧ Nat.card G = 360 ∧
        IsPrimitivePerm G ∧ IsSimpleGroup G ∧ ¬ HasFullCycle G) ∧
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      IsIndecomposablePrefixCode X ∧
      IsLetterOrder X 0 24 ∧ IsLetterOrder X 1 12 ∧
      ∃ G : Subgroup (Equiv.Perm (Fin 6)), IsCodeGroupOf X G ∧
        G = ⊤ ∧ Nat.card G = 720 ∧ HasFullCycle G) := by
  have hk : 3 ≤ 3 := le_rfl
  have hodd : Odd 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hord := baseDFA_letter_orders hk .base
    have hsol := base_k3_group_solvable_order_36
    have hG := isCodeGroupOf_map_permCongr
      (isCodeGroupOf_firstReturns (baseDFA hk .base) (baseDFA_accessible hk .base)
        (baseDFA_eventuallyReturns hk .base) (baseDFA_minImage_F hk hodd .base))
      (baseFEquiv hk).symm
    exact ⟨firstReturns (baseDFA hk .base), (baseDFA_isFiniteMaximalPrefixCode hk .base).1,
      hord.1, hord.2, baseConjGroup hk hodd .base, hG,
      fun g => by rw [hsol.1]; rfl, hsol.2.1, hsol.2.2.1, hsol.2.2.2⟩
  · have hord := baseDFA_letter_orders hk .simple
    have hsim := simple_group_eq_alternating hk hodd
    have hG := isCodeGroupOf_map_permCongr
      (isCodeGroupOf_firstReturns (baseDFA hk .simple) (baseDFA_accessible hk .simple)
        (baseDFA_eventuallyReturns hk .simple) (baseDFA_minImage_F hk hodd .simple))
      (baseFEquiv hk).symm
    exact ⟨firstReturns (baseDFA hk .simple), (baseDFA_isFiniteMaximalPrefixCode hk .simple).1,
      base_simple_indecomposable hk hodd, hord.1, hord.2, baseConjGroup hk hodd .simple, hG,
      hsim.1, hsim.2.1.trans (by decide), hsim.2.2.2.1, hsim.2.2.2.2.1, hsim.2.2.2.2.2⟩
  · have hord := baseDFA_letter_orders hk .symm
    have hsym := symm_group_eq_symmetric hk hodd
    have hG := isCodeGroupOf_map_permCongr
      (isCodeGroupOf_firstReturns (baseDFA hk .symm) (baseDFA_accessible hk .symm)
        (baseDFA_eventuallyReturns hk .symm) (baseDFA_minImage_F hk hodd .symm))
      (baseFEquiv hk).symm
    exact ⟨firstReturns (baseDFA hk .symm), (baseDFA_isFiniteMaximalPrefixCode hk .symm).1,
      base_symm_indecomposable hk hodd, hord.1, hord.2, baseConjGroup hk hodd .symm, hG,
      hsym.1, hsym.2.1.trans (by decide), hsym.2.2⟩

theorem base_family_groups (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      IsLetterOrder X 0 (8 * k) ∧ IsLetterOrder X 1 (4 * k) ∧
      ∃ G : Subgroup (Equiv.Perm (Fin (2 * k))), IsCodeGroupOf X G ∧
        (∀ g, g ∈ G ↔ IsEvenBlockPerm k g) ∧ Nat.card G = Nat.factorial k * Nat.factorial k ∧
        ¬ HasFullCycle G) ∧
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      IsIndecomposablePrefixCode X ∧
      IsLetterOrder X 0 (8 * k) ∧ IsLetterOrder X 1 (4 * k) ∧
      ∃ G : Subgroup (Equiv.Perm (Fin (2 * k))), IsCodeGroupOf X G ∧
        G = alternatingGroup (Fin (2 * k)) ∧ Nat.card G = Nat.factorial (2 * k) / 2 ∧
        IsKTransitivePerm G (2 * k - 2) ∧ IsPrimitivePerm G ∧ IsSimpleGroup G ∧
        ¬ HasFullCycle G) ∧
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      IsIndecomposablePrefixCode X ∧
      IsLetterOrder X 0 (8 * k) ∧ IsLetterOrder X 1 (4 * k) ∧
      ∃ G : Subgroup (Equiv.Perm (Fin (2 * k))), IsCodeGroupOf X G ∧
        G = ⊤ ∧ Nat.card G = Nat.factorial (2 * k) ∧ HasFullCycle G) := by
  refine ⟨?_, ?_, ?_⟩
  · have hord := baseDFA_letter_orders hk .base
    have hbase := base_group_eq_partition_stab hk hodd
    have hG := isCodeGroupOf_map_permCongr
      (isCodeGroupOf_firstReturns (baseDFA hk .base) (baseDFA_accessible hk .base)
        (baseDFA_eventuallyReturns hk .base) (baseDFA_minImage_F hk hodd .base))
      (baseFEquiv hk).symm
    exact ⟨firstReturns (baseDFA hk .base), (baseDFA_isFiniteMaximalPrefixCode hk .base).1,
      hord.1, hord.2, baseConjGroup hk hodd .base, hG,
      fun g => by rw [hbase.1]; rfl, hbase.2.1.trans (pow_two _), hbase.2.2⟩
  · have hord := baseDFA_letter_orders hk .simple
    have hsim := simple_group_eq_alternating hk hodd
    have hG := isCodeGroupOf_map_permCongr
      (isCodeGroupOf_firstReturns (baseDFA hk .simple) (baseDFA_accessible hk .simple)
        (baseDFA_eventuallyReturns hk .simple) (baseDFA_minImage_F hk hodd .simple))
      (baseFEquiv hk).symm
    exact ⟨firstReturns (baseDFA hk .simple), (baseDFA_isFiniteMaximalPrefixCode hk .simple).1,
      base_simple_indecomposable hk hodd, hord.1, hord.2, baseConjGroup hk hodd .simple, hG,
      hsim.1, hsim.2.1, hsim.2.2.1, hsim.2.2.2.1, hsim.2.2.2.2.1, hsim.2.2.2.2.2⟩
  · have hord := baseDFA_letter_orders hk .symm
    have hsym := symm_group_eq_symmetric hk hodd
    have hG := isCodeGroupOf_map_permCongr
      (isCodeGroupOf_firstReturns (baseDFA hk .symm) (baseDFA_accessible hk .symm)
        (baseDFA_eventuallyReturns hk .symm) (baseDFA_minImage_F hk hodd .symm))
      (baseFEquiv hk).symm
    exact ⟨firstReturns (baseDFA hk .symm), (baseDFA_isFiniteMaximalPrefixCode hk .symm).1,
      base_symm_indecomposable hk hodd, hord.1, hord.2, baseConjGroup hk hodd .symm, hG,
      hsym.1, hsym.2.1, hsym.2.2⟩

theorem general_no_full_cycle_bounds {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hcard : 2 ≤ Fintype.card Ω) {G : Subgroup (Equiv.Perm Ω)} (hno : ¬ HasFullCycle G) :
    Nat.card G ≤ Nat.factorial (Fintype.card Ω) / 2 ∧
    ¬ IsKTransitivePerm G (Fintype.card Ω - 1) := by
  classical
  exact ⟨by have := card_le_half_factorial_of_no_full_cycle hcard hno; rw [Nat.card_eq_fintype_card]; omega,
    not_kTransitive_pred_of_no_full_cycle hcard hno⟩

theorem degree_four_hasFullCycle {α Ω : Type*} [DecidableEq α] [Nonempty α]
    [Fintype Ω] [DecidableEq Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {G : Subgroup (Equiv.Perm Ω)} (hG : IsCodeGroupOf X G)
    (hcard : Fintype.card Ω = 4) :
    HasFullCycle G :=
  FullCyclesInPrefixCodes.degree_four_hasFullCycle hfin hmax hG hcard

theorem least_degree_six :
    (∀ {α Ω : Type*} [DecidableEq α] [Nonempty α] [Fintype Ω] [DecidableEq Ω]
      {X : Set (List α)}, X.Finite → IsMaximalCode X →
      ∀ {G : Subgroup (Equiv.Perm Ω)}, IsCodeGroupOf X G →
      Fintype.card Ω < 6 → HasFullCycle G) ∧
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      ∃ G : Subgroup (Equiv.Perm (Fin 6)), IsCodeGroupOf X G ∧
        (∀ g, g ∈ G ↔ IsEvenBlockPerm 3 g) ∧ Nat.card G = 36 ∧
        Group.IsSolvable G ∧ ¬ HasFullCycle G) ∧
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      ∃ G : Subgroup (Equiv.Perm (Fin 6)), IsCodeGroupOf X G ∧
        G = alternatingGroup (Fin 6) ∧ Nat.card G = 360 ∧
        IsPrimitivePerm G ∧ IsSimpleGroup G ∧ ¬ HasFullCycle G) := by
  have ⟨h1, ⟨X₁, hX₁, G₁, hG₁, heq₁, hc₁, hs₁, hn₁⟩, h3⟩ := FullCyclesInPrefixCodes.least_degree_six
  exact ⟨h1, ⟨X₁, hX₁, G₁, hG₁, fun g => by rw [heq₁]; rfl, hc₁, hs₁, hn₁⟩, h3⟩

theorem condition_four_criteria :
    (∀ {α Q : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
      (M : CompleteDFA α Q), EventuallyReturns M →
      ∀ {D : Finset Q}, IsMinImage M D →
      ∀ (G : Subgroup (Equiv.Perm {q : Q // q ∈ D})),
        (∀ g, g ∈ G ↔ g ∈ dfaPermSet M D) → SatisfiesCond4 G) ∧
    (∀ {α Ω : Type*} [DecidableEq α] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
      {X : Set (List α)}, X.Finite → IsMaximalCode X →
      ∀ {a : α} {m : ℕ}, IsLetterOrder X a m →
      ∀ {G : Subgroup (Equiv.Perm Ω)}, IsCodeGroupOf X G →
      (m / Fintype.card Ω).Prime → SatisfiesCond4 G) :=
  ⟨fun M hret _ hD G hG => by
      rw [subgroup_eq_dfaGroup M hD G hG]
      exact prefix_code_satisfiesCond4 M hret hD,
   fun hfin hmax _ _ hm _ hG hprime =>
      finite_code_prime_quot_satisfiesCond4 hfin hmax hm hG hprime⟩

theorem primitive_solvable_normal_code_hasFullCycle {α Ω : Type*}
    [DecidableEq α] [Nonempty α] [Fintype Ω] [DecidableEq Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {G : Subgroup (Equiv.Perm Ω)} (hG : IsCodeGroupOf X G)
    (hprim : IsPrimitivePerm G)
    (hsolv : ∃ N : Subgroup G, N ≠ ⊥ ∧ N.Normal ∧ Group.IsSolvable N)
    (hcond : SatisfiesCond4 G) :
    HasFullCycle G :=
  FullCyclesInPrefixCodes.primitive_solvable_normal_code_hasFullCycle hfin hmax hG hprim hsolv hcond

theorem degree_six_classification_cond4 {G : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitivePerm G) (hcond : SatisfiesCond4 G) (hno : ¬ HasFullCycle G) :
    (∃ H : Subgroup (Equiv.Perm (Fin 6)),
      (∀ g, g ∈ H ↔ IsEvenBlockPerm 3 g) ∧ PermGroupIso G H) ∨
    PermGroupIso G (alternatingGroup (Fin 6)) :=
  (degree_six_classification htrans hcond hno).imp
    (fun h => ⟨evenStabTwoTriples, fun _ => Iff.rfl, h⟩) id

theorem degree_six_prefix_code_classification {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hacc : IsAccessible M) (hret : EventuallyReturns M)
    {D : Finset Q} (hD : IsMinImage M D) (hcard : D.card = 6)
    (G : Subgroup (Equiv.Perm {q : Q // q ∈ D}))
    (hG : ∀ g, g ∈ G ↔ g ∈ dfaPermSet M D)
    (hno : ¬ HasFullCycle G) :
    (∃ H : Subgroup (Equiv.Perm (Fin 6)),
      (∀ g, g ∈ H ↔ IsEvenBlockPerm 3 g) ∧ PermGroupIso G H) ∨
    PermGroupIso G (alternatingGroup (Fin 6)) := by
  have hEq := subgroup_eq_dfaGroup M hD G hG
  subst hEq
  exact (FullCyclesInPrefixCodes.degree_six_prefix_code_classification M hacc hret hD hcard hno).imp
    (fun h => ⟨evenStabTwoTriples, fun _ => Iff.rfl, h⟩) id

theorem even_non_pow_two_alternating_indecomposable (d : ℕ) (hd : 6 ≤ d)
    (heven : Even d) (hnpow : ¬ ∃ t : ℕ, d = 2 ^ t) :
    ∃ (X : Set (List (Fin 2))) (G : Subgroup (Equiv.Perm (Fin d))),
      IsFiniteMaximalPrefixCode X ∧
      IsIndecomposablePrefixCode X ∧
      IsCodeGroupOf X G ∧
      G = alternatingGroup (Fin d) ∧
      Nat.card G = Nat.factorial d / 2 ∧
      IsKTransitivePerm G (d - 2) ∧
      IsPrimitivePerm G ∧
      IsSimpleGroup G ∧
      ¬ HasFullCycle G :=
  FullCyclesInPrefixCodes.even_non_pow_two_alternating_indecomposable d hd heven hnpow

theorem alt10_simultaneous_equality :
    ∃ X : Set (List (Fin 2)),
      IsFiniteMaximalPrefixCode X ∧
      IsLetterOrder X 0 20 ∧
      IsLetterOrder X 1 20 ∧
      ∃ G : Subgroup (Equiv.Perm (Fin 10)),
        IsCodeGroupOf X G ∧
        G = alternatingGroup (Fin 10) ∧
        ¬ HasFullCycle G :=
  ⟨firstReturns alt10DFA, FullCyclesInPrefixCodes.alt10_simultaneous_equality⟩

end FullCyclesInPrefixCodesPalomar
