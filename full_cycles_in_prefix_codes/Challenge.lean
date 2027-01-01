module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Solvable

@[expose] public section

set_option autoImplicit false

/-!
# Palomar Challenge for *Full cycles in the groups of finite maximal codes*

Standalone Mathlib-only formal statements covering Sections 2–14 of
*Full cycles in the groups of finite maximal codes*. Binary alphabets are encoded
as `Fin 2` (`0 = a`, `1 = b`), avoiding `String` and `Char` primitives.
All definitions and theorem types are tactic-free.
-/

namespace FullCyclesInPrefixCodes

/-! ### Codes, maximality, and prefix / suffix / bifix conditions -/

def InStar {α : Type*} (X : Set (List α)) (w : List α) : Prop :=
  ∃ L : List (List α), (∀ u ∈ L, u ∈ X) ∧ L.flatten = w

def IsCode {α : Type*} (X : Set (List α)) : Prop :=
  (∀ u ∈ X, u ≠ []) ∧
  ∀ L₁ L₂ : List (List α),
    (∀ u ∈ L₁, u ∈ X) → (∀ u ∈ L₂, u ∈ X) → L₁.flatten = L₂.flatten → L₁ = L₂

def IsMaximalCode {α : Type*} (X : Set (List α)) : Prop :=
  IsCode X ∧ ∀ Y : Set (List α), X ⊆ Y → IsCode Y → Y = X

def IsPrefixCode {α : Type*} (X : Set (List α)) : Prop :=
  (∀ u ∈ X, u ≠ []) ∧ ∀ u ∈ X, ∀ v ∈ X, u <+: v → u = v

def IsSuffixCode {α : Type*} (X : Set (List α)) : Prop :=
  (∀ u ∈ X, u ≠ []) ∧ ∀ u ∈ X, ∀ v ∈ X, u <:+ v → u = v

def IsBifixCode {α : Type*} (X : Set (List α)) : Prop :=
  IsPrefixCode X ∧ IsSuffixCode X

def IsMaximalPrefixCode {α : Type*} (X : Set (List α)) : Prop :=
  IsPrefixCode X ∧ ∀ Y : Set (List α), X ⊆ Y → IsPrefixCode Y → Y = X

def IsFiniteMaximalCode {α : Type*} (X : Set (List α)) : Prop :=
  X.Finite ∧ IsMaximalCode X

def IsFiniteMaximalPrefixCode {α : Type*} (X : Set (List α)) : Prop :=
  X.Finite ∧ IsMaximalPrefixCode X

def IsLetterOrder {α : Type*} (X : Set (List α)) (a : α) (m : ℕ) : Prop :=
  0 < m ∧ List.replicate m a ∈ X

/-! ### Nondeterministic automata, flower automaton, and Suschkewitch group -/

structure LetterAutomaton (α Q : Type*) where
  root : Q
  step : α → Q → Q → Prop

def relComp {Q : Type*} (R S : Q → Q → Prop) (q r : Q) : Prop :=
  ∃ s : Q, R q s ∧ S s r

def wordRel {α Q : Type*} (A : LetterAutomaton α Q) : List α → Q → Q → Prop
  | [], q, r => q = r
  | a :: w, q, r => ∃ s : Q, A.step a q s ∧ wordRel A w s r

def transMonoid {α Q : Type*} (A : LetterAutomaton α Q) : Set (Q → Q → Prop) :=
  Set.range (wordRel A)

def IsIdempotent {α Q : Type*} (A : LetterAutomaton α Q) (e : Q → Q → Prop) : Prop :=
  e ∈ transMonoid A ∧ relComp e e = e

def InMinIdeal {α Q : Type*} (A : LetterAutomaton α Q) (m : Q → Q → Prop) : Prop :=
  m ∈ transMonoid A ∧
  ∀ n ∈ transMonoid A, ∃ x ∈ transMonoid A, ∃ y ∈ transMonoid A,
    relComp x (relComp n y) = m

def IsMinIdealIdempotent {α Q : Type*} (A : LetterAutomaton α Q) (f : Q → Q → Prop) : Prop :=
  IsIdempotent A f ∧ InMinIdeal A f

def FixPts {Q : Type*} (f : Q → Q → Prop) : Type _ :=
  {q : Q // f q q}

inductive FlowerState {α : Type*} (X : Set (List α)) : Type _
  | root : FlowerState X
  | mid : (u : List α) → u ∈ X → (i : ℕ) → 0 < i → i < u.length → FlowerState X

def flowerStep {α : Type*} (X : Set (List α)) (a : α) :
    FlowerState X → FlowerState X → Prop
  | .root, .root => [a] ∈ X
  | .root, .mid u _ i _ _ => ∃ h0 : 0 < u.length, i = 1 ∧ u.get ⟨0, h0⟩ = a
  | .mid u _ i _ hlt, .root => i + 1 = u.length ∧ u.get ⟨i, hlt⟩ = a
  | .mid u _ i _ hlt, .mid v _ j _ _ =>
      u = v ∧ j = i + 1 ∧ u.get ⟨i, hlt⟩ = a

def flowerAutomaton {α : Type*} (X : Set (List α)) : LetterAutomaton α (FlowerState X) where
  root := .root
  step := flowerStep X

def InducesFixPerm {Q : Type*} (f m : Q → Q → Prop) (g : Equiv.Perm (FixPts f)) : Prop :=
  ∀ x y : FixPts f, relComp f (relComp m f) x.1 y.1 ↔ g x = y

def localPermSet {α Q : Type*} (A : LetterAutomaton α Q) (f : Q → Q → Prop) :
    Set (Equiv.Perm (FixPts f)) :=
  {g | ∃ m ∈ transMonoid A, InducesFixPerm f m g}

def PermGroupIso {Ω₁ Ω₂ : Type*}
    (G₁ : Subgroup (Equiv.Perm Ω₁)) (G₂ : Subgroup (Equiv.Perm Ω₂)) : Prop :=
  ∃ e : Ω₁ ≃ Ω₂, ∀ g : Equiv.Perm Ω₁, e.permCongr g ∈ G₂ ↔ g ∈ G₁

def IsCodeGroupOf {α Ω : Type*} (X : Set (List α)) (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ (f : FlowerState X → FlowerState X → Prop) (e : FixPts f ≃ Ω),
    IsMinIdealIdempotent (flowerAutomaton X) f ∧
    ∀ g : Equiv.Perm (FixPts f), e.permCongr g ∈ G ↔ g ∈ localPermSet (flowerAutomaton X) f

/-! ### Complete deterministic automata and first-return codes -/

structure CompleteDFA (α Q : Type*) where
  root : Q
  step : Q → α → Q

def CompleteDFA.run {α Q : Type*} (M : CompleteDFA α Q) (q : Q) : List α → Q
  | [] => q
  | a :: w => M.run (M.step q a) w

def firstReturns {α Q : Type*} (M : CompleteDFA α Q) : Set (List α) :=
  {w | w ≠ [] ∧ M.run M.root w = M.root ∧
    ∀ v : List α, v ≠ [] → v <+: w → v ≠ w → M.run M.root v ≠ M.root}

def IsAccessible {α Q : Type*} (M : CompleteDFA α Q) : Prop :=
  ∀ q : Q, ∃ w : List α, M.run M.root w = q

def EventuallyReturns {α Q : Type*} (M : CompleteDFA α Q) : Prop :=
  ∃ N : ℕ, ∀ q : Q, ∀ w : List α, N ≤ w.length →
    ∃ v : List α, v ≠ [] ∧ v <+: w ∧ M.run q v = M.root

def dfaImage {α Q : Type*} [DecidableEq Q] (M : CompleteDFA α Q)
    (S : Finset Q) (w : List α) : Finset Q :=
  S.image (fun q => M.run q w)

def IsMinImage {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (D : Finset Q) : Prop :=
  (∃ w : List α, dfaImage M Finset.univ w = D) ∧
  ∀ w : List α, D.card ≤ (dfaImage M Finset.univ w).card

def InducesDFAPerm {α Q : Type*} (M : CompleteDFA α Q) (D : Finset Q)
    (w : List α) (g : Equiv.Perm {q : Q // q ∈ D}) : Prop :=
  ∀ x : {q : Q // q ∈ D}, M.run x.1 w = (g x).1

def dfaPermSet {α Q : Type*} (M : CompleteDFA α Q) (D : Finset Q) :
    Set (Equiv.Perm {q : Q // q ∈ D}) :=
  {g | ∃ w : List α, InducesDFAPerm M D w g}

/-! ### Permutation-group properties and code composition -/

def IsTransitivePerm {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ x y : Ω, ∃ g ∈ G, g x = y

def IsKTransitivePerm {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) (t : ℕ) : Prop :=
  ∀ f₁ f₂ : Fin t ↪ Ω, ∃ g ∈ G, ∀ i : Fin t, g (f₁ i) = f₂ i

def IsPrimitivePerm {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  IsTransitivePerm G ∧
  ∀ B : Set Ω, B.Nontrivial → B ≠ Set.univ →
    ∃ g ∈ G, ¬ (g '' B = B ∨ Disjoint (g '' B) B)

def HasFullCycle {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ g ∈ G, ∀ x y : Ω, ∃ n : ℕ, (g ^ n) x = y

def IsEvenBlockPerm (k : ℕ) (σ : Equiv.Perm (Fin (2 * k))) : Prop :=
  Equiv.Perm.sign σ = 1 ∧
  ((∀ t : Fin (2 * k), (σ t).val < k ↔ t.val < k) ∨
   (∀ t : Fin (2 * k), (σ t).val < k ↔ ¬ t.val < k))

def SatisfiesCond4 {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (F : ZMod m → Ω) (s : Ω → ZMod m),
    (∀ x : Ω, F (s x) = x) ∧
    (∀ t : ZMod m, ∃ g ∈ G, ∀ x : Ω, g x = F (t + s x))

def IsPrefixDecomposable {α : Type*} (X : Set (List α)) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (Y : Set (List β)) (φ : β → List α),
    Function.Injective φ ∧
    IsFiniteMaximalPrefixCode Y ∧
    (∀ b : β, ∃ w ∈ Y, b ∈ w) ∧
    IsFiniteMaximalPrefixCode (Set.range φ) ∧
    X = (fun w : List β => (w.map φ).flatten) '' Y ∧
    (∃ w ∈ Y, 2 ≤ w.length) ∧
    (∃ b : β, 2 ≤ (φ b).length)

def IsIndecomposablePrefixCode {α : Type*} (X : Set (List α)) : Prop :=
  IsFiniteMaximalPrefixCode X ∧ ¬ IsPrefixDecomposable X

end FullCyclesInPrefixCodes

namespace FullCyclesInPrefixCodesPalomar

open FullCyclesInPrefixCodes

/-! ### Comparator Headline Endpoints (Sections 2–14) -/

/-- **Section 3.3 (bifix order equals degree)**: For any finite maximal bifix code
`firstReturns M` and any letter `b` of order `m`, the degree equals `m`. -/
theorem bifix_letter_order_eq_degree {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hret : EventuallyReturns M)
    (hbifix : IsBifixCode (firstReturns M))
    (b : α) (m : ℕ) (hm : IsLetterOrder (firstReturns M) b m)
    {D : Finset Q} (hD : IsMinImage M D) :
    D.card = m := sorry

/-- **Section 3.3 (prefix letter of order `d` yields a full cycle)**: If a finite maximal prefix
code `firstReturns M` has a letter of order `m = d`, then its group contains a full `d`-cycle. -/
theorem prefix_letter_order_eq_degree_hasFullCycle {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hret : EventuallyReturns M)
    (b : α) (m : ℕ) (hm : IsLetterOrder (firstReturns M) b m)
    {D : Finset Q} (hD : IsMinImage M D) (hdm : D.card = m)
    (G : Subgroup (Equiv.Perm {q : Q // q ∈ D}))
    (hG : ∀ g : Equiv.Perm {q : Q // q ∈ D}, g ∈ G ↔ g ∈ dfaPermSet M D) :
    HasFullCycle G := sorry

/-- **Section 8.1 (letter-order lower bound `m ≥ 2d`)**: For any arbitrary finite maximal code `X`
of degree `d` whose Suschkewitch group has no full `d`-cycle, every letter order `m` satisfies
`2 * d ≤ m`. -/
theorem arbitrary_code_letter_order_ge_two_mul_degree {α Ω : Type*}
    [DecidableEq α] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {a : α} {m : ℕ} (hm : IsLetterOrder X a m)
    {G : Subgroup (Equiv.Perm Ω)} (hG : IsCodeGroupOf X G)
    (hno : ¬ HasFullCycle G) :
    2 * Fintype.card Ω ≤ m := sorry

/-- **Sections 4–7 and 13 (`k = 3`, degree 6 binary prefix codes)**: Explicit binary maximal
prefix codes of degree 6 realize (1) the solvable 36-element even stabilizer of two triples
(no 6-cycle), (2) the indecomposable primitive simple group `Alt_6` of order 360 (no 6-cycle),
and (3) the indecomposable group `Sym_6` of order 720 (with a 6-cycle). -/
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
        G = ⊤ ∧ Nat.card G = 720 ∧ HasFullCycle G) := sorry

/-- **Sections 4–7 and 13 (infinite odd-`k` family, `k ≥ 3`, degree `2k`)**: For every odd `k ≥ 3`,
there exist binary maximal prefix codes of degree `2k` with letter orders `8k, 4k` realizing
(1) the even block stabilizer of order `(k!)^2` (no `2k`-cycle),
(2) the indecomposable `Alt_{2k}` (primitive, simple, order `(2k)!/2`, `(2k - 2)`-transitive, no `2k`-cycle), and
(3) the indecomposable `Sym_{2k}` (order `(2k)!`, with a `2k`-cycle). -/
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
        G = ⊤ ∧ Nat.card G = Nat.factorial (2 * k) ∧ HasFullCycle G) := sorry

/-- **Section 7 (general bounds without a full cycle)**: Any subgroup of `Sym(Ω)` (`|Ω| ≥ 2`)
containing no full cycle has order at most `|Ω|!/2` and is not `(|Ω| - 1)`-transitive. -/
theorem general_no_full_cycle_bounds {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hcard : 2 ≤ Fintype.card Ω) {G : Subgroup (Equiv.Perm Ω)} (hno : ¬ HasFullCycle G) :
    Nat.card G ≤ Nat.factorial (Fintype.card Ω) / 2 ∧
    ¬ IsKTransitivePerm G (Fintype.card Ω - 1) := sorry

/-- **Section 8 (Degree 4 Theorem)**: Every finite maximal code (arbitrary, not just prefix)
of degree `4` over a nonempty alphabet has a full `4`-cycle in its Suschkewitch group. -/
theorem degree_four_hasFullCycle {α Ω : Type*} [DecidableEq α] [Nonempty α]
    [Fintype Ω] [DecidableEq Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {G : Subgroup (Equiv.Perm Ω)} (hG : IsCodeGroupOf X G)
    (hcard : Fintype.card Ω = 4) :
    HasFullCycle G := sorry

/-- **Sections 4–8 (Least degree 6)**: Every finite maximal code (arbitrary) of degree `< 6`
has a full cycle, and binary maximal prefix codes of degree `6` fail to have one both
imprimitively (solvable, order `36`) and primitively (`Alt_6`, order `360`). -/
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
        IsPrimitivePerm G ∧ IsSimpleGroup G ∧ ¬ HasFullCycle G) := sorry

/-- **Section 9 (Condition (4) criteria)**: Condition (4) holds (a) for every finite maximal
prefix code represented by a complete DFA with `EventuallyReturns`, and (b) for every arbitrary
finite maximal code whenever some letter order `m` satisfies `(m / d).Prime`. -/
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
      (m / Fintype.card Ω).Prime → SatisfiesCond4 G) := sorry

/-- **Sections 8 and 10 (primitive solvable normal subgroup)**: For any finite maximal code
over a nonempty alphabet satisfying Condition (4) (in particular every finite maximal prefix
code), if `G(X)` is primitive and contains a nontrivial solvable normal subgroup, then `G(X)`
contains a full cycle (for every degree, including `d = 4`). -/
theorem primitive_solvable_normal_code_hasFullCycle {α Ω : Type*}
    [DecidableEq α] [Nonempty α] [Fintype Ω] [DecidableEq Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {G : Subgroup (Equiv.Perm Ω)} (hG : IsCodeGroupOf X G)
    (hprim : IsPrimitivePerm G)
    (hsolv : ∃ N : Subgroup G, N ≠ ⊥ ∧ N.Normal ∧ Group.IsSolvable N)
    (hcond : SatisfiesCond4 G) :
    HasFullCycle G := sorry

/-- **Section 11 (Degree-6 classification under Condition (4))**: Every transitive subgroup
of `Sym_6` satisfying Condition (4) with no `6`-cycle is permutationally isomorphic to either
the 36-element even stabilizer of two triples or `Alt_6`. -/
theorem degree_six_classification_cond4 {G : Subgroup (Equiv.Perm (Fin 6))}
    (htrans : IsTransitivePerm G) (hcond : SatisfiesCond4 G) (hno : ¬ HasFullCycle G) :
    (∃ H : Subgroup (Equiv.Perm (Fin 6)),
      (∀ g, g ∈ H ↔ IsEvenBlockPerm 3 g) ∧ PermGroupIso G H) ∨
    PermGroupIso G (alternatingGroup (Fin 6)) := sorry

/-- **Section 11 (Unconditional degree-6 prefix-code classification)**: For every finite maximal
prefix code `firstReturns M` of degree `6` whose Suschkewitch group has no `6`-cycle, the group
is permutationally isomorphic to either the 36-element even stabilizer of two triples or `Alt_6`. -/
theorem degree_six_prefix_code_classification {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hacc : IsAccessible M) (hret : EventuallyReturns M)
    {D : Finset Q} (hD : IsMinImage M D) (hcard : D.card = 6)
    (G : Subgroup (Equiv.Perm {q : Q // q ∈ D}))
    (hG : ∀ g, g ∈ G ↔ g ∈ dfaPermSet M D)
    (hno : ¬ HasFullCycle G) :
    (∃ H : Subgroup (Equiv.Perm (Fin 6)),
      (∀ g, g ∈ H ↔ IsEvenBlockPerm 3 g) ∧ PermGroupIso G H) ∨
    PermGroupIso G (alternatingGroup (Fin 6)) := sorry

/-- **Sections 12–13 (Every even non-power-of-two degree `d ≥ 6`)**: There exists an
indecomposable finite maximal binary prefix code of degree `d` whose Suschkewitch group is
`Alt_d` — primitive, simple, of order `d!/2`, `(d - 2)`-transitive, and with no `d`-cycle. -/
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
      ¬ HasFullCycle G := sorry

/-- **Section 14 (Simultaneous equality `m_a = m_b = 20 = 2d` at degree 10)**: There exists a
finite maximal binary prefix code of degree `10` with Suschkewitch group `Alt_{10}` (no
`10`-cycle) and both letter orders equal to `20`. -/
theorem alt10_simultaneous_equality :
    ∃ X : Set (List (Fin 2)),
      IsFiniteMaximalPrefixCode X ∧
      IsLetterOrder X 0 20 ∧
      IsLetterOrder X 1 20 ∧
      ∃ G : Subgroup (Equiv.Perm (Fin 10)),
        IsCodeGroupOf X G ∧
        G = alternatingGroup (Fin 10) ∧
        ¬ HasFullCycle G := sorry

end FullCyclesInPrefixCodesPalomar
