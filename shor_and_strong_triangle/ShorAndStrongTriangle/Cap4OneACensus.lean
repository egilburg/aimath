module

public import ShorAndStrongTriangle.Cap4Foundations
public import ShorAndStrongTriangle.BayonetCBC

/-!
# Sparse `X2` Seed, Literal 1-`a` Bayonet Table Census, and Rank-0/1 Algebraic Reductions

This module formalizes the first half of Theorem 8 (`t:cap`) in `shor_and_strong_triangle.tex`:
1. **Concrete published seed `X2`** (13 words of length ≤ 12 with `bCount = 1`),
   `X2_card`, `X2_nodup`, `X2_all_bayonet_le_12`, `b_not_mem_of_X2`, and `one_le_bDeg_of_X2`.
2. **Literal 1-`a` bayonet table extraction** from any binary finite maximal code `C` containing
   `X2` with `∀ w ∈ C, bCount w ≤ cap` (`cap ∈ {3, 4}`), via `lemma_1_necessary` applied with
   letters swapped (`AB.b, AB.a`).
3. **Pure `decide +kernel` 1-`a` survivor census** (`census_cap3_m3_empty`, `census_cap3_m2`,
   `census_cap4_m2`, `census_cap4_m3`, `census_cap4_m4`) with explicit collision witnesses
   verified by `verifyUDFail`.
4. **Rank-0 / rank-1 `a`-layer (`aLayer`) identities and classifications** for `cap = 3` and
   `cap = 4` (`m ∈ {2, 3, 4}`), eliminating `{(1, 0), (2, 2)}` (`cap4_m2_22_impossible`) and
   `j = 2` (`cap4_m3_j2_impossible`) and pinning down `(P^{[0]}, Q^{[0]}, P^{[1]}, Q^{[1]})`
   in every surviving branch.
-/

set_option autoImplicit false


@[expose] public section

namespace ShorAndStrongTriangle

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section X2Seed

/-- The 13 `(i, j)` exponent pairs of the sparse `X2` seed (`a^i b a^j`). -/
def X2Pairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 3), (0, 9), (0, 11), (1, 8), (1, 10),
   (4, 0), (4, 2), (5, 0), (5, 3), (5, 6), (9, 0), (9, 2)]

/-- Concrete 13-word seed `X2` over `AB = {a, b}`. -/
def X2 : List (List AB) :=
  X2Pairs.map (fun ij => bayonetWord AB.a AB.b ij.1 ij.2)

theorem X2_card : X2.length = 13 := by decide +kernel

theorem X2_nodup : X2.Nodup := by decide +kernel

theorem X2_all_bayonet_le_12 : ∀ w ∈ X2, bCount w = 1 ∧ w.length ≤ 12 := by decide +kernel

theorem ba_mem_X2 : bayonetWord AB.b AB.a 1 0 ∈ X2 := by decide +kernel

theorem a4b_mem_X2 : bayonetWord AB.a AB.b 4 0 ∈ X2 := by decide +kernel

theorem a5b_mem_X2 : bayonetWord AB.a AB.b 5 0 ∈ X2 := by decide +kernel

theorem a5ba3_mem_X2 : bayonetWord AB.a AB.b 5 3 ∈ X2 := by decide +kernel

private theorem isCode_subset {A : Type*} {C D : Set (List A)} (hD : IsCode D) (hsub : C ⊆ D) :
    IsCode C :=
  ⟨fun _ hx => hD.ne_nil (hsub hx),
   fun _ _ h₁ h₂ hflat =>
     hD.unique (fun x hx => hsub (h₁ x hx)) (fun y hy => hsub (h₂ y hy)) hflat⟩

private theorem check_b_X2_fail :
    verifyUDFail ([AB.b] :: X2) [0, 9] [1, 7] = true := by decide +kernel

theorem b_not_mem_of_X2 {C : Set (List AB)} (hX2 : {w | w ∈ X2} ⊆ C) (hC : IsCode C) :
    [AB.b] ∉ C := by
  intro hb
  have hsub : ({w | w ∈ [AB.b] :: X2} : Set (List AB)) ⊆ C := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwX
    · exact hb
    · exact hX2 hwX
  exact not_isCode_of_verifyUDFail check_b_X2_fail (isCode_subset hC hsub)

private theorem check_a_X2_fail :
    verifyUDFail ([AB.a] :: X2) [0, 7] [9] = true := by decide +kernel

theorem a_not_mem_of_X2 {C : Set (List AB)} (hX2 : {w | w ∈ X2} ⊆ C) (hC : IsCode C) :
    [AB.a] ∉ C := by
  intro ha
  have hsub : ({w | w ∈ [AB.a] :: X2} : Set (List AB)) ⊆ C := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwX
    · exact ha
    · exact hX2 hwX
  exact not_isCode_of_verifyUDFail check_a_X2_fail (isCode_subset hC hsub)

theorem one_le_bDeg_of_X2 {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    1 ≤ bDeg P ∧ 1 ≤ bDeg Q := by
  have hcontra : ∀ (hPnn : ∀ u, 0 ≤ P.coeff u) (hQnn : ∀ w, 0 ≤ Q.coeff w), False := by
    intro hPnn hQnn
    have hle := triangle_bound_of_nonneg hC hCfin hPp hQp heq hPnn hQnn 12
    have hsub : X2.toFinset ⊆
        Finset.filter (fun w => bCount w = 1 ∧ w.length ≤ 12) hCfin.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hX2 hw, X2_all_bayonet_le_12 w hw⟩
    have hcard_sub := Finset.card_le_card hsub
    have hcard_X2 : X2.toFinset.card = 13 := by
      rw [List.toFinset_card_of_nodup X2_nodup, X2_card]
    omega
  constructor
  · by_contra h0
    have hd0 : bDeg P = 0 := by omega
    obtain ⟨hPnn, hQnn⟩ := nonneg_of_bDeg_left_zero hC hCfin hPp hQp hP0 hQ0 heq hd0
    exact hcontra hPnn hQnn
  · by_contra h0
    have he0 : bDeg Q = 0 := by omega
    obtain ⟨hPnn, hQnn⟩ := nonneg_of_bDeg_right_zero hC hCfin hPp hQp hP0 hQ0 heq he0
    exact hcontra hPnn hQnn

end X2Seed

section OneACensus

/-- All `(i, j)` with `i + j ≤ cap`. -/
def oneADomain (cap : ℕ) : List (ℕ × ℕ) :=
  (List.range (cap + 1)).flatMap fun i =>
    (List.range (cap + 1 - i)).map fun j => (i, j)

/-- All `k`-element sublists of `xs` preserving list order. -/
def combSublists {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (combSublists k xs).map (x :: ·) ++ combSublists (k + 1) xs

theorem mem_combSublists_of_sublist {α : Type*} {L l : List α} {k : ℕ}
    (hsub : l.Sublist L) (hlen : l.length = k) :
    l ∈ combSublists k L := by
  induction L generalizing l k with
  | nil =>
    cases hsub
    cases k with
    | zero => simp [combSublists]
    | succ k => simp at hlen
  | cons x xs ih =>
    cases hsub with
    | cons _ h =>
      cases k with
      | zero =>
        obtain rfl : l = [] := List.length_eq_zero_iff.mp hlen
        simp [combSublists]
      | succ k =>
        simp only [combSublists, List.mem_append]
        right
        exact ih h hlen
    | cons_cons _ h =>
      cases k with
      | zero => simp at hlen
      | succ k =>
        simp only [combSublists, List.mem_append, List.mem_map]
        left
        refine ⟨_, ih h (by simpa using hlen), rfl⟩

/-- Candidate ordered 1-`a` tables of size `m` with `i + j ≤ cap`, `(1, 0)` present, and
distinct `(i % m, j % m)` residue pairs. -/
def oneACandidates (cap m : ℕ) : List (List (ℕ × ℕ)) :=
  (combSublists m (oneADomain cap)).filter fun pairs =>
    (1, 0) ∈ pairs && (pairs.map (fun ij => (ij.1 % m, ij.2 % m))).Nodup

/-- Explicit dictionary `X2 ++ [b^m] ++ {b^i a b^j}` for a candidate 1-`a` table. -/
def tableDict (m : ℕ) (pairs : List (ℕ × ℕ)) : List (List AB) :=
  X2 ++ [List.replicate m AB.b] ++ pairs.map (fun ij => bayonetWord AB.b AB.a ij.1 ij.2)

/-- Linear-time aligned checker comparing each non-survivor candidate in `cands` against the
next `(xs, ys)` collision witness in `ws`. -/
def checkAligned (m : ℕ) (survivors : List (List (ℕ × ℕ))) :
    List (List (ℕ × ℕ)) → List (List ℕ × List ℕ) → Bool
  | [], [] => true
  | p :: ps, ws =>
    if p ∈ survivors then checkAligned m survivors ps ws
    else match ws with
      | [] => false
      | (xs, ys) :: ws' =>
        verifyUDFail (tableDict m p) xs ys && checkAligned m survivors ps ws'
  | _, _ => false

theorem checkAligned_sound {m : ℕ} {survivors cands : List (List (ℕ × ℕ))}
    {ws : List (List ℕ × List ℕ)}
    (h : checkAligned m survivors cands ws = true) :
    ∀ p ∈ cands, p ∈ survivors ∨ ∃ xs ys, verifyUDFail (tableDict m p) xs ys = true := by
  induction cands generalizing ws with
  | nil =>
    intro p hp
    simp at hp
  | cons q qs ih =>
    intro p hp
    by_cases hq : q ∈ survivors
    · simp only [checkAligned, ite_eq_left hq] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inl hq
      · exact ih h p hp'
    · simp only [checkAligned, ite_eq_right hq] at h
      cases ws with
      | nil => simp at h
      | cons w ws' =>
        rcases Bool.and_eq_true_iff.mp h with ⟨hw, hrest⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inr ⟨w.1, w.2, hw⟩
        · exact ih hrest p hp'

private def witnessesCap3M2 : List (List ℕ × List ℕ) := [
  ([14, 6], [8]), ([0, 11], [2, 14]), ([0, 11, 0, 6], [2, 14, 8]), ([0, 11, 13], [2, 14]),
  ([0, 0, 6], [15, 8]), ([13, 8], [15, 6])
]

private def witnessesCap3M3 : List (List ℕ × List ℕ) := [
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([14, 0, 6], [15, 8]), ([0, 0, 6], [16, 8]), ([0, 13, 14], [16, 16]),
  ([0, 11, 16], [2, 14, 0]), ([0, 11, 0, 6], [2, 14, 8]), ([13, 8], [16, 6]),
  ([0, 0, 6], [16, 8]), ([0, 13, 8], [16, 0, 6]), ([0, 11, 13, 0], [2, 14, 16]),
  ([0, 11, 13, 8], [2, 14, 0, 6]), ([0, 0, 6], [15, 8]), ([0, 16], [15, 0]),
  ([0, 16], [15, 15]), ([13, 8], [16, 6]), ([0, 13, 0], [15, 16]), ([0, 13, 8], [15, 0, 6]),
  ([0, 16], [15, 0]), ([15, 15], [16, 0]), ([13, 8], [16, 6]), ([13, 8], [16, 6])
]

private def witnessesCap4M2 : List (List ℕ × List ℕ) := [
  ([14, 6], [8]), ([0, 11], [2, 14]), ([0, 11, 0, 6], [2, 14, 8]), ([0, 11, 13], [2, 14]),
  ([0, 11, 13, 0, 6], [2, 14, 8]), ([0, 0, 6], [15, 8]), ([0, 13, 0, 6], [15, 8]),
  ([13, 8], [15, 6]), ([13, 0, 0, 6], [15, 8]), ([13, 13, 8], [15, 6])
]

private def witnessesCap4M3 : List (List ℕ × List ℕ) := [
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([14, 0, 6], [15, 8]),
  ([0, 11, 13], [2, 15]), ([0, 0, 6], [16, 8]), ([0, 13, 14], [16, 16]),
  ([0, 11, 16], [2, 14, 0]), ([0, 11, 0, 6], [2, 14, 8]), ([0, 11, 0, 6], [2, 14, 8]),
  ([13, 8], [16, 6]), ([13, 14, 8], [16, 0, 6]), ([0, 11, 13], [2, 15]), ([0, 0, 6], [16, 8]),
  ([0, 13, 8], [16, 0, 6]), ([0, 11, 13, 0], [2, 14, 16]), ([0, 11, 13, 8], [2, 14, 0, 6]),
  ([0, 11, 13, 8], [2, 14, 0, 6]), ([13, 14, 0, 6], [16, 13, 8]), ([0, 11, 13], [2, 14]),
  ([0, 11, 13], [2, 14]), ([0, 11, 13], [2, 14]), ([0, 11, 13], [2, 14]),
  ([0, 11, 13], [2, 14]), ([13, 8], [16, 6]), ([0, 0, 6], [15, 8]), ([0, 16], [15, 0]),
  ([0, 16], [15, 15]), ([0, 0, 6], [15, 8]), ([13, 8], [16, 6]), ([0, 0, 6], [15, 8]),
  ([0, 13, 0], [15, 16]), ([0, 13, 8], [15, 0, 6]), ([0, 13, 15], [15, 16]),
  ([0, 16], [15, 0]), ([0, 13, 8], [15, 0, 6]), ([15, 15], [16, 0]), ([15, 13, 0], [16, 15]),
  ([13, 8], [16, 6]), ([15, 0, 6], [16, 8]), ([13, 8], [16, 6]), ([13, 8], [16, 6]),
  ([13, 8], [15, 6])
]

private def witnessesCap4M4 : List (List ℕ × List ℕ) := [
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]), ([14, 6], [8]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]), ([0, 11], [2, 14]),
  ([0, 11], [2, 14]), ([14, 0, 6], [15, 8]), ([0, 0, 6], [17, 8]), ([14, 17], [15, 14]),
  ([14, 17], [15, 15]), ([14, 17], [15, 0]), ([14, 0, 6], [15, 8]), ([14, 0, 6], [15, 8]),
  ([14, 0, 6], [15, 8]), ([14, 0, 6], [15, 8]), ([13, 8], [17, 6]), ([0, 0, 6], [17, 8]),
  ([0, 11, 17], [2, 14, 14]), ([0, 13, 8], [17, 0, 6]), ([14, 17, 6], [15, 8]),
  ([0, 11, 0, 6], [2, 14, 8]), ([14, 17], [15, 14]), ([14, 17], [15, 0]),
  ([0, 11, 0, 6], [2, 14, 8]), ([0, 17], [16, 14]), ([0, 0, 6], [16, 8]), ([0, 17], [16, 0]),
  ([0, 17], [16, 16]), ([0, 0, 6], [16, 8]), ([0, 0, 6], [16, 8]), ([0, 0, 6], [16, 8]),
  ([13, 8], [17, 6]), ([16, 16], [17, 14]), ([0, 17, 6], [16, 8]), ([0, 11, 16], [2, 14, 14]),
  ([0, 17], [16, 14]), ([0, 17], [16, 0]), ([0, 11, 16], [2, 14, 14]), ([13, 8], [17, 6]),
  ([0, 13, 0], [16, 17]), ([0, 13, 8], [16, 0, 6]), ([0, 13, 8], [16, 0, 6]),
  ([0, 17, 6], [16, 8]), ([0, 13, 8], [16, 0, 6]), ([0, 17], [16, 0]), ([16, 16], [17, 0]),
  ([16, 17], [17, 14]), ([0, 11, 16], [2, 14, 0]), ([0, 11, 16], [2, 14, 0]),
  ([13, 8], [17, 6]), ([16, 0, 6], [17, 8]), ([0, 11, 0, 6], [2, 14, 8]),
  ([0, 11, 17], [2, 14, 16]), ([13, 8], [17, 6]), ([0, 11, 0, 6], [2, 14, 8]),
  ([0, 11, 0, 6], [2, 14, 8]), ([13, 8], [17, 6]), ([16, 0, 6], [17, 8]), ([13, 8], [17, 6]),
  ([13, 8], [17, 6]), ([0, 0, 6], [17, 8]), ([14, 0, 6], [15, 8]), ([14, 17], [15, 14]),
  ([14, 17], [15, 0]), ([14, 0, 6], [15, 8]), ([14, 0, 6], [15, 8]), ([14, 0, 6], [15, 8]),
  ([14, 0, 6], [15, 8]), ([0, 0, 6], [16, 8]), ([0, 17], [16, 14]), ([0, 17], [16, 0]),
  ([0, 17], [16, 16]), ([0, 0, 6], [16, 8]), ([0, 0, 6], [16, 8]), ([0, 0, 6], [16, 8]),
  ([13, 8], [17, 6]), ([16, 17], [17, 14]), ([0, 17, 6], [16, 8]),
  ([0, 17, 17], [16, 14, 16]), ([0, 17], [16, 0]), ([0, 17, 8], [16, 0, 0, 6]),
  ([13, 8], [17, 6]), ([0, 13, 14], [16, 16]), ([0, 13, 14], [16, 16]),
  ([0, 13, 14], [16, 16]), ([0, 13, 14], [16, 16]), ([0, 13, 14], [16, 16]),
  ([0, 17], [16, 0]), ([16, 16], [17, 0]), ([16, 16, 6], [17, 8]), ([0, 11, 17], [2, 14, 0]),
  ([0, 11, 16, 6], [2, 14, 8]), ([13, 8], [17, 6]), ([16, 0, 6], [17, 8]),
  ([0, 11, 17], [2, 14, 0]), ([0, 11, 17, 16], [2, 14, 0, 17]), ([13, 8], [17, 6]),
  ([0, 11, 17], [2, 14, 0]), ([0, 11, 16, 0, 6], [2, 14, 14, 8]), ([13, 8], [17, 6]),
  ([16, 0, 6], [17, 8]), ([13, 8], [17, 6]), ([13, 8], [17, 6]), ([0, 0, 6], [16, 8]),
  ([0, 0, 6], [16, 8]), ([0, 17], [16, 0]), ([0, 17], [16, 16]), ([0, 0, 6], [16, 8]),
  ([0, 0, 6], [16, 8]), ([0, 0, 6], [16, 8]), ([16, 0, 6], [17, 8]), ([0, 17, 6], [16, 8]),
  ([0, 11, 13, 8], [2, 14, 0, 6]), ([0, 11, 13, 16], [2, 14, 17]), ([0, 17], [16, 0]),
  ([0, 17, 8], [16, 0, 0, 6]), ([0, 13, 0], [16, 17]), ([0, 13, 8], [16, 0, 6]),
  ([0, 13, 8], [16, 0, 6]), ([0, 17, 6], [16, 8]), ([0, 13, 8], [16, 0, 6]),
  ([16, 16], [17, 0]), ([16, 16, 6], [17, 8]), ([0, 11, 13, 0], [2, 14, 16]),
  ([0, 11, 13, 0], [2, 14, 16]), ([16, 0, 6], [17, 8]), ([0, 11, 17, 6], [2, 14, 8]),
  ([0, 11, 13, 16], [2, 14, 17]), ([0, 11, 17, 6], [2, 14, 8]),
  ([0, 11, 13, 8], [2, 14, 0, 6]), ([16, 0, 6], [17, 8]), ([0, 0, 6], [15, 8]),
  ([0, 17], [15, 0]), ([0, 17], [15, 15]), ([0, 17], [15, 16]), ([0, 17], [16, 0]),
  ([0, 17], [16, 15]), ([13, 8], [17, 6]), ([0, 17], [15, 0]), ([0, 17], [15, 15]),
  ([0, 0, 6], [15, 8]), ([15, 17], [16, 0]), ([15, 17], [16, 15]), ([0, 17], [16, 0]),
  ([0, 16], [15, 0]), ([0, 16], [15, 0]), ([0, 16], [15, 0]), ([0, 16], [15, 0]),
  ([0, 16], [15, 0]), ([0, 16], [15, 15]), ([0, 16], [15, 15]), ([0, 16], [15, 15]),
  ([0, 16], [15, 15]), ([0, 0, 6], [15, 8]), ([0, 0, 6], [15, 8]), ([13, 8], [17, 6]),
  ([0, 0, 6], [15, 8]), ([0, 17], [15, 16]), ([13, 8], [17, 6]), ([15, 17], [16, 0]),
  ([15, 0, 6], [16, 8]), ([15, 17], [16, 15]), ([0, 17], [15, 0]), ([15, 0, 6], [16, 8]),
  ([0, 17], [16, 0]), ([16, 16], [17, 0]), ([0, 16, 6], [15, 8]), ([0, 17], [15, 0]),
  ([0, 16, 6], [15, 8]), ([0, 17], [15, 16]), ([16, 17], [17, 15]), ([0, 17], [15, 0]),
  ([0, 17, 16], [15, 0, 17]), ([13, 8], [17, 6]), ([0, 17], [15, 0]),
  ([0, 17, 15], [15, 0, 16]), ([13, 8], [17, 6]), ([0, 16], [15, 0]), ([0, 16], [15, 0]),
  ([13, 8], [17, 6]), ([16, 16], [17, 0]), ([0, 13, 0], [15, 16]), ([0, 13, 0], [15, 16]),
  ([0, 13, 0], [15, 16]), ([0, 17], [15, 0]), ([16, 0, 6], [17, 8]), ([0, 17, 6], [15, 8]),
  ([0, 13, 16], [15, 17]), ([0, 17], [15, 0]), ([0, 17, 6], [15, 8]),
  ([0, 13, 8], [15, 0, 6]), ([0, 17], [15, 0]), ([0, 16, 6], [15, 8]), ([0, 17], [15, 0]),
  ([0, 17], [15, 0]), ([15, 15], [16, 0]), ([15, 15], [16, 0]), ([15, 15], [16, 0]),
  ([13, 8], [17, 6]), ([15, 17], [16, 0]), ([15, 15, 6], [16, 8]), ([13, 8], [17, 6]),
  ([16, 15], [17, 0]), ([13, 8], [17, 6]), ([13, 8], [17, 6]), ([15, 0, 6], [16, 8]),
  ([15, 17], [16, 15]), ([13, 8], [17, 6]), ([16, 17], [17, 15]), ([13, 8], [17, 6]),
  ([13, 8], [17, 6]), ([16, 0, 6], [17, 8]), ([13, 8], [17, 6]), ([13, 8], [17, 6]),
  ([13, 8], [17, 6])
]

private theorem cert_cap3_m2 :
    checkAligned 2 [[(1, 0), (2, 1)]] (oneACandidates 3 2) witnessesCap3M2 = true := by
  decide +kernel

private theorem cert_cap3_m3 :
    checkAligned 3 [] (oneACandidates 3 3) witnessesCap3M3 = true := by
  decide +kernel

private theorem cert_cap4_m2 :
    checkAligned 2 [[(1, 0), (2, 1)], [(1, 0), (2, 2)]]
      (oneACandidates 4 2) witnessesCap4M2 = true := by
  decide +kernel

private theorem cert_cap4_m3 :
    checkAligned 3 [[(1, 0), (2, 0), (3, 1)], [(1, 0), (2, 1), (3, 1)], [(1, 0), (2, 2), (3, 1)]]
      (oneACandidates 4 3) witnessesCap4M3 = true := by
  decide +kernel

private theorem cert_cap4_m4 :
    checkAligned 4 [[(0, 3), (1, 0), (1, 2), (2, 1)]]
      (oneACandidates 4 4) witnessesCap4M4 = true := by
  decide +kernel

theorem mem_oneADomain_iff (cap : ℕ) (ij : ℕ × ℕ) :
    ij ∈ oneADomain cap ↔ ij.1 + ij.2 ≤ cap := by
  simp only [oneADomain, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    omega
  · intro hij
    exact ⟨ij.1, by omega, ij.2, by omega, rfl⟩

theorem oneADomain_nodup (cap : ℕ) : (oneADomain cap).Nodup := by
  dsimp only [oneADomain]
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    refine List.nodup_range.map ?_
    intro j₁ j₂ h
    injection h
  · refine List.nodup_range.pairwise_of_forall_ne ?_
    intro i₁ _ i₂ _ hne p hp₁ hp₂
    simp only [List.mem_map, List.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, h⟩
    injection h with h1 _
    exact hne h1.symm

/-- Canonical ordered list of 1-`a` exponent pairs `(i, j)` with `b^i a b^j ∈ C` and `i + j ≤ cap`. -/
noncomputable def oneAPairs (C : Set (List AB)) (cap : ℕ) : List (ℕ × ℕ) := by
  classical exact (oneADomain cap).filter (fun ij => decide (bayonetWord AB.b AB.a ij.1 ij.2 ∈ C))

theorem mem_oneAPairs_iff (C : Set (List AB)) (cap : ℕ) (ij : ℕ × ℕ) :
    ij ∈ oneAPairs C cap ↔ ij.1 + ij.2 ≤ cap ∧ bayonetWord AB.b AB.a ij.1 ij.2 ∈ C := by
  classical
  simp [oneAPairs, mem_oneADomain_iff]

theorem oneAPairs_nodup (C : Set (List AB)) (cap : ℕ) : (oneAPairs C cap).Nodup := by
  classical
  exact (List.filter_sublist).nodup (oneADomain_nodup cap)

@[simp]
theorem bCount_bayonetWord_ba (i j : ℕ) :
    bCount (bayonetWord AB.b AB.a i j) = i + j := by
  simp [bayonetWord, bCount_replicate_b]

@[simp]
theorem aCount_bayonetWord_ba (i j : ℕ) :
    aCount (bayonetWord AB.b AB.a i j) = 1 := by
  simp [bayonetWord, aCount, List.count_append, List.count_replicate]

private theorem replicate_b_count_a (k : ℕ) :
    aCount (List.replicate k AB.b) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem exists_b_power_and_oneAPairs {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) {cap : ℕ} (hcap : ∀ w ∈ C, bCount w ≤ cap) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ cap ∧
      List.replicate m AB.b ∈ C ∧
      (∀ m' : ℕ, 1 ≤ m' → List.replicate m' AB.b ∈ C → m' = m) ∧
      oneAPairs C cap ∈ oneACandidates cap m ∧
      (∀ ij : ℕ × ℕ, bayonetWord AB.b AB.a ij.1 ij.2 ∈ C ↔ ij ∈ oneAPairs C cap) ∧
      IsCode {w | w ∈ tableDict m (oneAPairs C cap)} := by
  obtain ⟨m, hm_pos, hm_mem, hm_uniq, T, hT, hmap, huniq⟩ :=
    lemma_1_necessary hC hCfin (by decide : AB.b ≠ AB.a)
  have hm_ne_1 : m ≠ 1 := by
    intro hm1
    subst hm1
    exact b_not_mem_of_X2 hX2 hC.isCode (by simpa using hm_mem)
  have hm_ge_2 : 2 ≤ m := by omega
  have hm_le_cap : m ≤ cap := by
    simpa [bCount_replicate_b] using hcap _ hm_mem
  have hij_iff : ∀ ij : ℕ × ℕ, bayonetWord AB.b AB.a ij.1 ij.2 ∈ C ↔ ij ∈ oneAPairs C cap := by
    intro ij
    rw [mem_oneAPairs_iff]
    constructor
    · intro hmem
      have hle := hcap _ hmem
      simp only [bCount_bayonetWord_ba] at hle
      exact ⟨hle, hmem⟩
    · exact fun h => h.2
  have hpairs_nodup : (oneAPairs C cap).Nodup := oneAPairs_nodup C cap
  have hT_nodup : T.Nodup := isCBC_nodup hT
  have hcard : (oneAPairs C cap).toFinset.card = T.toFinset.card := by
    refine Finset.card_bij (fun ij _ => (ij.1 % m, ij.2 % m)) ?_ ?_ ?_
    · intro ij hij
      rw [List.mem_toFinset] at hij ⊢
      exact hmap ij.1 ij.2 ((hij_iff ij).mpr hij)
    · intro ij₁ hij₁ ij₂ hij₂ heq
      rw [List.mem_toFinset] at hij₁ hij₂
      have hp : (ij₁.1 % m, ij₁.2 % m) ∈ T := hmap ij₁.1 ij₁.2 ((hij_iff ij₁).mpr hij₁)
      obtain ⟨u, _, hu_uniq⟩ := huniq _ hp
      have h1 : ij₁ = u := hu_uniq ij₁ ⟨(hij_iff ij₁).mpr hij₁, rfl, rfl⟩
      have h2 : ij₂ = u := hu_uniq ij₂ ⟨(hij_iff ij₂).mpr hij₂,
        congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
      exact h1.trans h2.symm
    · intro p hp
      rw [List.mem_toFinset] at hp
      obtain ⟨ij, hij_spec, _⟩ := huniq p hp
      refine ⟨ij, List.mem_toFinset.mpr ((hij_iff ij).mp hij_spec.1), ?_⟩
      exact Prod.ext hij_spec.2.1 hij_spec.2.2
  have hlen : (oneAPairs C cap).length = m := by
    rw [← List.toFinset_card_of_nodup hpairs_nodup, hcard,
      List.toFinset_card_of_nodup hT_nodup, isCBC_length hT]
  have hsublist : (oneAPairs C cap).Sublist (oneADomain cap) := by
    classical exact List.filter_sublist
  have hcomb : oneAPairs C cap ∈ combSublists m (oneADomain cap) :=
    mem_combSublists_of_sublist hsublist hlen
  have h10 : (1, 0) ∈ oneAPairs C cap := by
    rw [mem_oneAPairs_iff]
    refine ⟨by omega, hX2 ba_mem_X2⟩
  have hres_nodup : ((oneAPairs C cap).map (fun ij => (ij.1 % m, ij.2 % m))).Nodup := by
    refine hpairs_nodup.map_on ?_
    intro ij₁ hij₁ ij₂ hij₂ heq
    have hp : (ij₁.1 % m, ij₁.2 % m) ∈ T := hmap ij₁.1 ij₁.2 ((hij_iff ij₁).mpr hij₁)
    obtain ⟨u, _, hu_uniq⟩ := huniq _ hp
    have h1 : ij₁ = u := hu_uniq ij₁ ⟨(hij_iff ij₁).mpr hij₁, rfl, rfl⟩
    have h2 : ij₂ = u := hu_uniq ij₂ ⟨(hij_iff ij₂).mpr hij₂,
      congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
    exact h1.trans h2.symm
  have hcand : oneAPairs C cap ∈ oneACandidates cap m := by
    simp only [oneACandidates, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hcomb, h10, hres_nodup⟩
  have hdict_sub : {w | w ∈ tableDict m (oneAPairs C cap)} ⊆ C := by
    intro w hw
    simp only [Set.mem_ofPred_eq, tableDict, List.mem_append, List.mem_singleton,
      List.mem_map] at hw
    rcases hw with (hwX | rfl) | ⟨ij, hij, rfl⟩
    · exact hX2 hwX
    · exact hm_mem
    · exact (hij_iff ij).mpr hij
  exact ⟨m, hm_ge_2, hm_le_cap, hm_mem, hm_uniq, hcand, hij_iff, isCode_subset hC.isCode hdict_sub⟩

private theorem census_of_cert {cap m : ℕ} {surv : List (List (ℕ × ℕ))}
    {ws : List (List ℕ × List ℕ)}
    (hcert : checkAligned m surv (oneACandidates cap m) ws = true)
    {pairs : List (ℕ × ℕ)} (hp : pairs ∈ oneACandidates cap m)
    (hcode : IsCode {w | w ∈ tableDict m pairs}) :
    pairs ∈ surv := by
  rcases checkAligned_sound hcert pairs hp with hmem | ⟨xs, ys, hfail⟩
  · exact hmem
  · exact absurd hcode (not_isCode_of_verifyUDFail hfail)

private theorem canonicalize_table {cap m : ℕ} (pairs : List (ℕ × ℕ))
    (hlen : pairs.length = m) (h10 : (1, 0) ∈ pairs)
    (hbound : ∀ ij ∈ pairs, ij.1 + ij.2 ≤ cap)
    (hres : (pairs.map (fun ij => (ij.1 % m, ij.2 % m))).Nodup)
    (hcode : IsCode {w | w ∈ tableDict m pairs}) :
    let pairs' := (oneADomain cap).filter (fun ij => decide (ij ∈ pairs))
    pairs' ∈ oneACandidates cap m ∧
      (∀ ij, ij ∈ pairs ↔ ij ∈ pairs') ∧
      IsCode {w | w ∈ tableDict m pairs'} := by
  intro pairs'
  have hnodup_p : pairs.Nodup := List.Nodup.of_map _ hres
  have hnodup_p'' : pairs'.Nodup := (List.filter_sublist).nodup (oneADomain_nodup cap)
  have hiff : ∀ ij, ij ∈ pairs ↔ ij ∈ pairs' := by
    intro ij
    simp only [pairs', List.mem_filter, decide_eq_true_eq, mem_oneADomain_iff]
    exact ⟨fun h => ⟨hbound ij h, h⟩, fun h => h.2⟩
  have hcard : pairs'.toFinset.card = pairs.toFinset.card := by
    congr 1
    ext ij
    simp [hiff ij]
  have hlen' : pairs'.length = m := by
    rw [← List.toFinset_card_of_nodup hnodup_p'', hcard,
      List.toFinset_card_of_nodup hnodup_p, hlen]
  have hcomb : pairs' ∈ combSublists m (oneADomain cap) :=
    mem_combSublists_of_sublist List.filter_sublist hlen'
  have h10' : (1, 0) ∈ pairs' := (hiff (1, 0)).mp h10
  have hres' : (pairs'.map (fun ij => (ij.1 % m, ij.2 % m))).Nodup := by
    refine hnodup_p''.map_on ?_
    intro a ha b hb heq
    have ha' : a ∈ pairs := (hiff a).mpr ha
    have hb' : b ∈ pairs := (hiff b).mpr hb
    by_contra hne
    have hmem_a : pairs.idxOf a < pairs.length := List.idxOf_lt_length_iff.mpr ha'
    have hmem_b : pairs.idxOf b < pairs.length := List.idxOf_lt_length_iff.mpr hb'
    have hne_idx : pairs.idxOf a ≠ pairs.idxOf b := fun h => by
      have hget_opt : pairs[pairs.idxOf a]? = pairs[pairs.idxOf b]? := congrArg (pairs[·]?) h
      rw [List.getElem?_eq_getElem hmem_a, List.getElem?_eq_getElem hmem_b,
        List.getElem_idxOf hmem_a, List.getElem_idxOf hmem_b] at hget_opt
      exact hne (Option.some.inj hget_opt)
    have hget : (pairs.map (fun ij => (ij.1 % m, ij.2 % m)))[pairs.idxOf a]'(by simpa) =
        (pairs.map (fun ij => (ij.1 % m, ij.2 % m)))[pairs.idxOf b]'(by simpa) := by
      simp [List.getElem_idxOf hmem_a, List.getElem_idxOf hmem_b, heq]
    have hinj := List.nodup_iff_injective_getElem.mp hres
      (a₁ := ⟨pairs.idxOf a, by simpa⟩) (a₂ := ⟨pairs.idxOf b, by simpa⟩) hget
    exact hne_idx (Fin.val_eq_of_eq hinj)
  have hcand : pairs' ∈ oneACandidates cap m := by
    simp only [oneACandidates, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hcomb, h10', hres'⟩
  have hset_eq : {w | w ∈ tableDict m pairs'} = {w | w ∈ tableDict m pairs} := by
    ext w
    simp only [Set.mem_ofPred_eq, tableDict, List.mem_append, List.mem_singleton, List.mem_map]
    constructor
    · rintro ((h | h) | ⟨ij, hij, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨ij, (hiff ij).mpr hij, rfl⟩
    · rintro ((h | h) | ⟨ij, hij, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨ij, (hiff ij).mp hij, rfl⟩
  refine ⟨hcand, hiff, ?_⟩
  rw [hset_eq]
  exact hcode

theorem census_cap3_m3_empty_cand {pairs : List (ℕ × ℕ)} (hp : pairs ∈ oneACandidates 3 3) :
    ¬ IsCode {w | w ∈ tableDict 3 pairs} := by
  intro hcode
  have hmem := census_of_cert cert_cap3_m3 hp hcode
  simp at hmem

theorem census_cap3_m3_empty {pairs : List (ℕ × ℕ)} (hlen : pairs.length = 3)
    (h10 : (1, 0) ∈ pairs) (hbound : ∀ ij ∈ pairs, ij.1 + ij.2 ≤ 3)
    (hres : (pairs.map (fun ij => (ij.1 % 3, ij.2 % 3))).Nodup) :
    ¬ IsCode {w | w ∈ tableDict 3 pairs} := by
  intro hcode
  obtain ⟨hcand, _, hcode'⟩ := canonicalize_table pairs hlen h10 hbound hres hcode
  exact census_cap3_m3_empty_cand hcand hcode'

theorem census_cap3_m2_cand {pairs : List (ℕ × ℕ)} (hp : pairs ∈ oneACandidates 3 2)
    (hcode : IsCode {w | w ∈ tableDict 2 pairs}) :
    pairs = [(1, 0), (2, 1)] := by
  have hmem := census_of_cert cert_cap3_m2 hp hcode
  simpa using hmem

theorem census_cap3_m2 {pairs : List (ℕ × ℕ)} (hlen : pairs.length = 2)
    (h10 : (1, 0) ∈ pairs) (hbound : ∀ ij ∈ pairs, ij.1 + ij.2 ≤ 3)
    (hres : (pairs.map (fun ij => (ij.1 % 2, ij.2 % 2))).Nodup)
    (hcode : IsCode {w | w ∈ tableDict 2 pairs}) :
    ∀ ij, ij ∈ pairs ↔ ij ∈ ([(1, 0), (2, 1)] : List (ℕ × ℕ)) := by
  obtain ⟨hcand, hiff, hcode'⟩ := canonicalize_table pairs hlen h10 hbound hres hcode
  have heq := census_cap3_m2_cand hcand hcode'
  intro ij
  rw [hiff ij, heq]

theorem census_cap4_m2_cand {pairs : List (ℕ × ℕ)} (hp : pairs ∈ oneACandidates 4 2)
    (hcode : IsCode {w | w ∈ tableDict 2 pairs}) :
    pairs = [(1, 0), (2, 1)] ∨ pairs = [(1, 0), (2, 2)] := by
  have hmem := census_of_cert cert_cap4_m2 hp hcode
  simpa using hmem

theorem census_cap4_m2 {pairs : List (ℕ × ℕ)} (hlen : pairs.length = 2)
    (h10 : (1, 0) ∈ pairs) (hbound : ∀ ij ∈ pairs, ij.1 + ij.2 ≤ 4)
    (hres : (pairs.map (fun ij => (ij.1 % 2, ij.2 % 2))).Nodup)
    (hcode : IsCode {w | w ∈ tableDict 2 pairs}) :
    (∀ ij, ij ∈ pairs ↔ ij ∈ ([(1, 0), (2, 1)] : List (ℕ × ℕ))) ∨
    (∀ ij, ij ∈ pairs ↔ ij ∈ ([(1, 0), (2, 2)] : List (ℕ × ℕ))) := by
  obtain ⟨hcand, hiff, hcode'⟩ := canonicalize_table pairs hlen h10 hbound hres hcode
  rcases census_cap4_m2_cand hcand hcode' with heq | heq
  · left; intro ij; rw [hiff ij, heq]
  · right; intro ij; rw [hiff ij, heq]

theorem census_cap4_m3_cand {pairs : List (ℕ × ℕ)} (hp : pairs ∈ oneACandidates 4 3)
    (hcode : IsCode {w | w ∈ tableDict 3 pairs}) :
    pairs = [(1, 0), (2, 0), (3, 1)] ∨
    pairs = [(1, 0), (2, 1), (3, 1)] ∨
    pairs = [(1, 0), (2, 2), (3, 1)] := by
  have hmem := census_of_cert cert_cap4_m3 hp hcode
  simpa [or_assoc] using hmem

theorem census_cap4_m3 {pairs : List (ℕ × ℕ)} (hlen : pairs.length = 3)
    (h10 : (1, 0) ∈ pairs) (hbound : ∀ ij ∈ pairs, ij.1 + ij.2 ≤ 4)
    (hres : (pairs.map (fun ij => (ij.1 % 3, ij.2 % 3))).Nodup)
    (hcode : IsCode {w | w ∈ tableDict 3 pairs}) :
    ∃ j : ℕ, (j = 0 ∨ j = 1 ∨ j = 2) ∧
      ∀ ij, ij ∈ pairs ↔ ij ∈ ([(1, 0), (2, j), (3, 1)] : List (ℕ × ℕ)) := by
  obtain ⟨hcand, hiff, hcode'⟩ := canonicalize_table pairs hlen h10 hbound hres hcode
  rcases census_cap4_m3_cand hcand hcode' with heq | heq | heq
  · exact ⟨0, Or.inl rfl, fun ij => by rw [hiff ij, heq]⟩
  · exact ⟨1, Or.inr (Or.inl rfl), fun ij => by rw [hiff ij, heq]⟩
  · exact ⟨2, Or.inr (Or.inr rfl), fun ij => by rw [hiff ij, heq]⟩

theorem census_cap4_m4_cand {pairs : List (ℕ × ℕ)} (hp : pairs ∈ oneACandidates 4 4)
    (hcode : IsCode {w | w ∈ tableDict 4 pairs}) :
    pairs = [(0, 3), (1, 0), (1, 2), (2, 1)] := by
  have hmem := census_of_cert cert_cap4_m4 hp hcode
  simpa using hmem

theorem census_cap4_m4 {pairs : List (ℕ × ℕ)} (hlen : pairs.length = 4)
    (h10 : (1, 0) ∈ pairs) (hbound : ∀ ij ∈ pairs, ij.1 + ij.2 ≤ 4)
    (hres : (pairs.map (fun ij => (ij.1 % 4, ij.2 % 4))).Nodup)
    (hcode : IsCode {w | w ∈ tableDict 4 pairs}) :
    ∀ ij, ij ∈ pairs ↔ ij ∈ ([(0, 3), (1, 0), (1, 2), (2, 1)] : List (ℕ × ℕ)) := by
  obtain ⟨hcand, hiff, hcode'⟩ := canonicalize_table pairs hlen h10 hbound hres hcode
  have heq := census_cap4_m4_cand hcand hcode'
  intro ij
  rw [hiff ij, heq]

end OneACensus

section ALayer

/-- `a`-homogeneous layer of `F` at `a`-count `r`. -/
def aLayer (F : FPS AB ℤ) (r : ℕ) : FPS AB ℤ :=
  ⟨fun w => if aCount w = r then F.coeff w else 0⟩

@[simp]
theorem aLayer_coeff (F : FPS AB ℤ) (r : ℕ) (w : List AB) :
    (aLayer F r).coeff w = if aCount w = r then F.coeff w else 0 := rfl

theorem aLayer_isPoly {F : FPS AB ℤ} (hF : F.IsPoly) (r : ℕ) :
    (aLayer F r).IsPoly := by
  refine hF.subset ?_
  intro w hw
  simp only [mem_wsSupport, aLayer_coeff] at hw ⊢
  split_ifs at hw <;> simp_all

@[simp]
theorem aLayer_zero (r : ℕ) : aLayer (0 : FPS AB ℤ) r = 0 := by
  ext w; simp

@[simp]
theorem aLayer_add (F G : FPS AB ℤ) (r : ℕ) :
    aLayer (F + G) r = aLayer F r + aLayer G r := by
  ext w; by_cases h : aCount w = r <;> simp [h]

@[simp]
theorem aLayer_neg (F : FPS AB ℤ) (r : ℕ) :
    aLayer (-F) r = -aLayer F r := by
  ext w; by_cases h : aCount w = r <;> simp [h]

@[simp]
theorem aLayer_sub (F G : FPS AB ℤ) (r : ℕ) :
    aLayer (F - G) r = aLayer F r - aLayer G r := by
  ext w; by_cases h : aCount w = r <;> simp [h]

theorem aLayer_one_zero : aLayer (1 : FPS AB ℤ) 0 = 1 := by
  ext w
  by_cases hw : w = []
  · subst hw; simp
  · simp [hw]

theorem aLayer_one_pos {r : ℕ} (hr : 0 < r) : aLayer (1 : FPS AB ℤ) r = 0 := by
  ext w
  by_cases hw : w = []
  · subst hw; simp [show (0 : ℕ) ≠ r by omega]
  · simp [hw]

theorem aLayer_alpha_zero :
    aLayer (FPS.alpha AB : FPS AB ℤ) 0 = FPS.single [AB.b] 1 := by
  ext w
  simp only [aLayer_coeff, FPS.alpha_coeff, FPS.single_coeff]
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · cases c <;> simp [aCount]
  · simp [aCount]

theorem aLayer_alpha_one :
    aLayer (FPS.alpha AB : FPS AB ℤ) 1 = FPS.single [AB.a] 1 := by
  ext w
  simp only [aLayer_coeff, FPS.alpha_coeff, FPS.single_coeff]
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp
  · cases c <;> simp [aCount]
  · simp [aCount]

theorem aLayer_alpha_sub_one_zero :
    aLayer (FPS.alpha AB - 1 : FPS AB ℤ) 0 = FPS.single [AB.b] 1 - 1 := by
  rw [aLayer_sub, aLayer_alpha_zero, aLayer_one_zero]

theorem aLayer_alpha_sub_one_one :
    aLayer (FPS.alpha AB - 1 : FPS AB ℤ) 1 = FPS.single [AB.a] 1 := by
  rw [aLayer_sub, aLayer_alpha_one, aLayer_one_pos (by decide), sub_zero]

theorem aLayer_mul (F G : FPS AB ℤ) (k : ℕ) :
    aLayer (F * G) k = ∑ i ∈ Finset.range (k + 1), aLayer F i * aLayer G (k - i) := by
  ext w
  rw [aLayer_coeff, sum_coeff]
  simp only [mul_coeff, aLayer_coeff]
  by_cases haw : aCount w = k
  · rw [ite_eq_left haw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : aCount (w.take j) + aCount (w.drop j) = k := by
      rw [← aCount_append, List.take_append_drop, haw]
    have hmem : aCount (w.take j) ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (aCount (w.take j))]
    · have hdrop : aCount (w.drop j) = k - aCount (w.take j) := by omega
      simp [hdrop]
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right haw, Finset.sum_eq_zero]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_eq_zero]
    intro j _
    have hsplit : aCount (w.take j) + aCount (w.drop j) = aCount w := by
      rw [← aCount_append, List.take_append_drop]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

theorem aCount_eq_zero_iff (w : List AB) :
    aCount w = 0 ↔ w = List.replicate w.length AB.b := by
  constructor
  · intro h
    induction w with
    | nil => rfl
    | cons c w ih =>
      cases c with
      | a => simp at h
      | b =>
        simp only [aCount_cons_b] at h
        rw [List.length_cons, List.replicate_succ, ← ih h]
  · intro h
    rw [h, replicate_b_count_a]

theorem exists_split_aCount_one {w : List AB} (hw : aCount w = 1) :
    ∃ i j : ℕ, w = bayonetWord AB.b AB.a i j := by
  induction w with
  | nil => simp at hw
  | cons c w ih =>
    cases c with
    | a =>
      simp only [aCount_cons_a] at hw
      have hw0 : aCount w = 0 := by omega
      have hrep := (aCount_eq_zero_iff w).mp hw0
      exact ⟨0, w.length, by rw [bayonetWord, List.replicate_zero, List.nil_append,
        List.singleton_append, ← hrep]⟩
    | b =>
      simp only [aCount_cons_b] at hw
      obtain ⟨i, j, rfl⟩ := ih hw
      exact ⟨i + 1, j, by simp [bayonetWord, List.replicate_succ]⟩

theorem aLayer_char_zero {C : Set (List AB)} (hC : IsCode C) {m : ℕ} (_hm : 1 ≤ m)
    (hm_mem : List.replicate m AB.b ∈ C)
    (hm_uniq : ∀ m' : ℕ, 1 ≤ m' → List.replicate m' AB.b ∈ C → m' = m) :
    aLayer (FPS.char C : FPS AB ℤ) 0 = FPS.single (List.replicate m AB.b) 1 := by
  classical
  ext w
  rw [aLayer_coeff]
  by_cases hw : aCount w = 0
  · rw [ite_eq_left hw]
    by_cases hwm : w = List.replicate m AB.b
    · subst hwm; simp [FPS.char_coeff_mem hm_mem]
    · have hw_rep := (aCount_eq_zero_iff w).mp hw
      have hnotC : w ∉ C := by
        intro hmem
        rw [hw_rep] at hmem
        rcases Nat.eq_zero_or_pos w.length with h0 | hpos
        · rw [h0] at hmem; exact hC.ne_nil hmem rfl
        · exact hwm (hw_rep.trans (congrArg (fun k => List.replicate k AB.b) (hm_uniq w.length hpos hmem)))
      rw [FPS.char_coeff_not_mem hnotC, FPS.single_coeff_of_ne hwm]
  · rw [ite_eq_right hw]
    have hwm : w ≠ List.replicate m AB.b := fun h => by
      rw [h, replicate_b_count_a] at hw; exact hw rfl
    rw [FPS.single_coeff_of_ne hwm]

theorem aLayer_zero_eq {C : Set (List AB)} (hC : IsCode C) {m : ℕ} (hm : 1 ≤ m)
    (hm_mem : List.replicate m AB.b ∈ C)
    (hm_uniq : ∀ m' : ℕ, 1 ≤ m' → List.replicate m' AB.b ∈ C → m' = m)
    {P Q : FPS AB ℤ} (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    FPS.single (List.replicate m AB.b) (1 : ℤ) - 1 =
      aLayer P 0 * (FPS.single [AB.b] 1 - 1) * aLayer Q 0 := by
  have hl : aLayer (FPS.char C - 1 : FPS AB ℤ) 0 =
      FPS.single (List.replicate m AB.b) 1 - 1 := by
    rw [aLayer_sub, aLayer_char_zero hC hm hm_mem hm_uniq, aLayer_one_zero]
  rw [← hl, heq, aLayer_mul, Finset.sum_range_one, Nat.sub_zero,
    aLayer_mul, Finset.sum_range_one, Nat.sub_zero, aLayer_alpha_sub_one_zero]

theorem aLayer_one_eq {C : Set (List AB)}
    {P Q : FPS AB ℤ} (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    aLayer (FPS.char C : FPS AB ℤ) 1 =
      aLayer P 0 * FPS.single [AB.a] 1 * aLayer Q 0 +
      (aLayer P 1 * (FPS.single [AB.b] 1 - 1) * aLayer Q 0 +
       aLayer P 0 * (FPS.single [AB.b] 1 - 1) * aLayer Q 1) := by
  have hl : aLayer (FPS.char C - 1 : FPS AB ℤ) 1 = aLayer (FPS.char C : FPS AB ℤ) 1 := by
    rw [aLayer_sub, aLayer_one_pos (by decide), sub_zero]
  rw [← hl, heq, aLayer_mul, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self]
  rw [aLayer_mul, Finset.sum_range_one, Nat.sub_zero, aLayer_mul, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self]
  rw [aLayer_alpha_sub_one_zero, aLayer_alpha_sub_one_one]
  simp only [add_mul]
  abel

theorem aLayer_zero_eq_sum_single {F : FPS AB ℤ} (hFp : F.IsPoly) {N : ℕ}
    (hdeg : bDeg F ≤ N) :
    aLayer F 0 =
      ∑ k ∈ Finset.range (N + 1),
        FPS.single (List.replicate k AB.b) (F.coeff (List.replicate k AB.b)) := by
  ext w
  rw [aLayer_coeff, sum_coeff]
  by_cases haw : aCount w = 0
  · rw [ite_eq_left haw]
    have hw_rep := (aCount_eq_zero_iff w).mp haw
    by_cases hlen : w.length ≤ N
    · rw [Finset.sum_eq_single w.length]
      · rw [FPS.single_coeff, ite_eq_left hw_rep, hw_rep, List.length_replicate]
      · intro k _ hkne
        have hne : w ≠ List.replicate k AB.b := fun h => by
          have := congrArg List.length h
          simp at this
          exact hkne this.symm
        exact FPS.single_coeff_of_ne hne _
      · intro hnot
        simp [Finset.mem_range] at hnot
        omega
    · have hgt : bDeg F < bCount w := by
        have hbw : bCount w = w.length := by
          conv_lhs => rw [hw_rep]
          exact bCount_replicate_b w.length
        omega
      rw [coeff_eq_zero_of_bDeg_lt hFp hgt, Finset.sum_eq_zero]
      intro k hk
      rw [Finset.mem_range] at hk
      have hne : w ≠ List.replicate k AB.b := fun h => by
        have := congrArg List.length h
        rw [List.length_replicate] at this
        omega
      exact FPS.single_coeff_of_ne hne _
  · rw [ite_eq_right haw, Finset.sum_eq_zero]
    intro k _
    have hne : w ≠ List.replicate k AB.b := fun h => by
      rw [h, replicate_b_count_a] at haw; exact haw rfl
    exact FPS.single_coeff_of_ne hne _

theorem aLayer_one_eq_sum_single {F : FPS AB ℤ} (hFp : F.IsPoly) {N : ℕ}
    (hdeg : bDeg F ≤ N) :
    aLayer F 1 =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        FPS.single (bayonetWord AB.b AB.a i j) (F.coeff (bayonetWord AB.b AB.a i j)) := by
  ext w
  rw [aLayer_coeff, sum_coeff]
  simp_rw [sum_coeff]
  by_cases haw : aCount w = 1
  · rw [ite_eq_left haw]
    obtain ⟨i₀, j₀, rfl⟩ := exists_split_aCount_one haw
    by_cases hij : i₀ + j₀ ≤ N
    · rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hjne
          have hne : bayonetWord AB.b AB.a i₀ j₀ ≠ bayonetWord AB.b AB.a i₀ j := fun h =>
            hjne (Prod.ext_iff.mp (@bayonetWord_injective AB AB.b AB.a (by decide) (i₀, j₀) (i₀, j) h)).2.symm
          exact FPS.single_coeff_of_ne hne _
        · intro hnot
          simp [Finset.mem_range] at hnot
          omega
      · intro i _ hine
        rw [Finset.sum_eq_zero]
        intro j _
        have hne : bayonetWord AB.b AB.a i₀ j₀ ≠ bayonetWord AB.b AB.a i j := fun h =>
          hine (Prod.ext_iff.mp (@bayonetWord_injective AB AB.b AB.a (by decide) (i₀, j₀) (i, j) h)).1.symm
        exact FPS.single_coeff_of_ne hne _
      · intro hnot
        simp [Finset.mem_range] at hnot
        omega
    · have hgt : bDeg F < bCount (bayonetWord AB.b AB.a i₀ j₀) := by
        rw [bCount_bayonetWord_ba]; omega
      rw [coeff_eq_zero_of_bDeg_lt hFp hgt, Finset.sum_eq_zero]
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.sum_eq_zero]
      intro j hj
      rw [Finset.mem_range] at hj
      have hne : bayonetWord AB.b AB.a i₀ j₀ ≠ bayonetWord AB.b AB.a i j := fun h => by
        have heq := @bayonetWord_injective AB AB.b AB.a (by decide) (i₀, j₀) (i, j) h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
        omega
      exact FPS.single_coeff_of_ne hne _
  · rw [ite_eq_right haw, Finset.sum_eq_zero]
    intro i _
    rw [Finset.sum_eq_zero]
    intro j _
    have hne : w ≠ bayonetWord AB.b AB.a i j := fun h => by
      rw [h, aCount_bayonetWord_ba] at haw; exact haw rfl
    exact FPS.single_coeff_of_ne hne _

theorem aLayer_zero_mul_zero_coeff_replicate (F G : FPS AB ℤ) (k : ℕ) :
    (aLayer F 0 * aLayer G 0).coeff (List.replicate k AB.b) =
      ∑ i ∈ Finset.range (k + 1),
        F.coeff (List.replicate i AB.b) * G.coeff (List.replicate (k - i) AB.b) := by
  rw [mul_coeff, Fin.sum_univ_eq_sum_range (fun i =>
    (aLayer F 0).coeff ((List.replicate k AB.b).take i) *
      (aLayer G 0).coeff ((List.replicate k AB.b).drop i)), List.length_replicate]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hik]
  simp [replicate_b_count_a]

private theorem aLayer_zero_mul_single_b_comm (F : FPS AB ℤ) :
    aLayer F 0 * FPS.single [AB.b] (1 : ℤ) = FPS.single [AB.b] 1 * aLayer F 0 := by
  ext w
  rw [FPS.mul_single_coeff, FPS.single_mul_coeff]
  by_cases haw : aCount w = 0
  · obtain hw_rep := (aCount_eq_zero_iff w).mp haw
    cases hwlen : w.length with
    | zero =>
      have hwnil : w = [] := List.length_eq_zero_iff.mp hwlen
      subst hwnil
      simp
    | succ t =>
      have hw_eq : w = List.replicate (t + 1) AB.b := by rw [hw_rep, hwlen]
      have hpre : [AB.b] <+: w := by
        rw [hw_eq, List.replicate_succ]; exact ⟨List.replicate t AB.b, rfl⟩
      have hsuf : [AB.b] <:+ w := by
        rw [hw_eq, List.replicate_succ']; exact ⟨List.replicate t AB.b, rfl⟩
      rw [ite_eq_left hsuf, ite_eq_left hpre]
      have hlen_w : w.length - [AB.b].length = t := by rw [hwlen]; rfl
      have htake : w.take (w.length - [AB.b].length) = List.replicate t AB.b := by
        rw [hlen_w, hw_eq]; simp [List.take_replicate]
      have hdrop : w.drop [AB.b].length = List.replicate t AB.b := by
        rw [hw_eq]; simp [List.drop_replicate]
      rw [← hwlen, htake, hdrop, mul_one, one_mul]
  · have lhs0 : (if [AB.b] <:+ w then
        (aLayer F 0).coeff (w.take (w.length - [AB.b].length)) * 1 else 0) = 0 := by
      split_ifs with hsuf
      · rcases hsuf with ⟨p, hp⟩
        have hlen : w.length - [AB.b].length = p.length := by
          rw [← hp, List.length_append, List.length_singleton, Nat.add_sub_cancel]
        have htake : w.take (w.length - [AB.b].length) = p := by
          rw [hlen, ← hp]; simp
        have hpa : aCount p ≠ 0 := fun hp0 => haw (by rw [← hp]; simpa using hp0)
        rw [htake, aLayer_coeff, ite_eq_right hpa, zero_mul]
      · rfl
    have rhs0 : (if [AB.b] <+: w then
        1 * (aLayer F 0).coeff (w.drop [AB.b].length) else 0) = 0 := by
      split_ifs with hpre
      · rcases hpre with ⟨s, hs⟩
        have hdrop : w.drop [AB.b].length = s := by
          rw [← hs]; simp
        have hsa : aCount s ≠ 0 := fun hs0 => haw (by rw [← hs]; simpa using hs0)
        rw [hdrop, aLayer_coeff, ite_eq_right hsa, mul_zero]
      · rfl
    convert lhs0.trans rhs0.symm

theorem aLayer_zero_conv_eq {F G : FPS AB ℤ} {m : ℕ} (hm : 1 ≤ m)
    (heq : FPS.single (List.replicate m AB.b) (1 : ℤ) - 1 =
      aLayer F 0 * (FPS.single [AB.b] 1 - 1) * aLayer G 0) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        F.coeff (List.replicate i AB.b) * G.coeff (List.replicate (k - i) AB.b) =
      if k < m then 1 else 0 := by
  let S : ℕ → ℤ := fun t =>
    ∑ i ∈ Finset.range (t + 1),
      F.coeff (List.replicate i AB.b) * G.coeff (List.replicate (t - i) AB.b)
  change S k = if k < m then 1 else 0
  have hstep : ∀ t : ℕ,
      (aLayer F 0 * (FPS.single [AB.b] 1 - 1) * aLayer G 0).coeff (List.replicate t AB.b) =
        (if t = 0 then 0 else S (t - 1)) - S t := by
    intro t
    have hcomm : aLayer F 0 * (FPS.single [AB.b] (1 : ℤ) - 1) * aLayer G 0 =
        FPS.single [AB.b] 1 * (aLayer F 0 * aLayer G 0) - aLayer F 0 * aLayer G 0 := by
      rw [mul_sub, sub_mul, aLayer_zero_mul_single_b_comm, mul_assoc, mul_one]
    rw [hcomm, sub_coeff, aLayer_zero_mul_zero_coeff_replicate]
    cases t with
    | zero =>
      simp only [List.replicate_zero, FPS.single_singleton_mul_nil, ↓reduceIte, S]
    | succ t' =>
      rw [List.replicate_succ, FPS.single_singleton_mul_cons, ite_eq_left rfl, one_mul,
        aLayer_zero_mul_zero_coeff_replicate]
      simp [S]
  induction k with
  | zero =>
    have h0 := congrArg (fun H : FPS AB ℤ => H.coeff (List.replicate 0 AB.b)) heq
    rw [hstep 0] at h0
    simp only [↓reduceIte, zero_sub, sub_coeff, FPS.single_coeff,
      show (List.replicate 0 AB.b : List AB) = [] from rfl, one_coeff] at h0
    have hne : ([] : List AB) ≠ List.replicate m AB.b := fun h => by
      have := congrArg List.length h
      simp at this
      omega
    rw [ite_eq_right hne] at h0
    have hS0 : S 0 = 1 := by linarith
    rw [hS0, ite_eq_left (by omega : 0 < m)]
  | succ k ih =>
    have hk := congrArg (fun H : FPS AB ℤ => H.coeff (List.replicate (k + 1) AB.b)) heq
    rw [hstep (k + 1)] at hk
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sub_coeff, FPS.single_coeff,
      one_coeff] at hk
    have hne_nil : List.replicate (k + 1) AB.b ≠ [] := by simp
    rw [ite_eq_right hne_nil, sub_zero] at hk
    have hrep_eq : (List.replicate (k + 1) AB.b = List.replicate m AB.b) ↔ k + 1 = m := by
      constructor
      · intro h; simpa using congrArg List.length h
      · intro h; rw [h]
    by_cases hkm : k + 1 = m
    · rw [ite_eq_left (hrep_eq.mpr hkm)] at hk
      have hk_lt : k < m := by omega
      rw [ite_eq_left hk_lt] at ih
      rw [ite_eq_right (by omega : ¬ k + 1 < m)]
      linarith
    · rw [ite_eq_right (by rw [hrep_eq]; exact hkm)] at hk
      have hSk := ih
      by_cases hlt : k + 1 < m
      · have hlt' : k < m := by omega
        rw [ite_eq_left hlt'] at hSk
        rw [ite_eq_left hlt]
        linarith
      · have hlt' : ¬ k < m := by omega
        rw [ite_eq_right hlt'] at hSk
        rw [ite_eq_right hlt]
        linarith

theorem aLayer_zero_mul_a_mul_zero_coeff (F G : FPS AB ℤ) (i j : ℕ) :
    (aLayer F 0 * FPS.single [AB.a] 1 * aLayer G 0).coeff (bayonetWord AB.b AB.a i j) =
      F.coeff (List.replicate i AB.b) * G.coeff (List.replicate j AB.b) := by
  let w := bayonetWord AB.b AB.a i j
  have hw_eq : w = List.replicate i AB.b ++ [AB.a] ++ List.replicate j AB.b := rfl
  have hlen : w.length = i + 1 + j := length_bayonetWord AB.b AB.a i j
  change (aLayer F 0 * FPS.single [AB.a] 1 * aLayer G 0).coeff w = _
  rw [mul_coeff]
  have hsum_range :
      (∑ t : Fin (w.length + 1),
        (aLayer F 0 * FPS.single [AB.a] 1).coeff (w.take t) * (aLayer G 0).coeff (w.drop t)) =
      ∑ t ∈ Finset.range (i + 1 + j + 1),
        (aLayer F 0 * FPS.single [AB.a] 1).coeff (w.take t) * (aLayer G 0).coeff (w.drop t) := by
    rw [← hlen]
    exact Fin.sum_univ_eq_sum_range
      (fun t => (aLayer F 0 * FPS.single [AB.a] 1).coeff (w.take t) * (aLayer G 0).coeff (w.drop t))
      (w.length + 1)
  rw [hsum_range]
  rw [Finset.sum_eq_single (i + 1)]
  · have htake : w.take (i + 1) = List.replicate i AB.b ++ [AB.a] := by
      rw [hw_eq, List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    have hdrop : w.drop (i + 1) = List.replicate j AB.b := by
      rw [hw_eq, List.drop_append_of_le_length (by simp)]
      simp
    rw [htake, hdrop, FPS.mul_single_append_coeff]
    simp [replicate_b_count_a]
  · intro t ht hne
    rw [Finset.mem_range] at ht
    rw [FPS.mul_single_coeff]
    split_ifs with hsuf
    · exfalso
      rcases hsuf with ⟨p, hp⟩
      have ht_le : t ≤ i + 1 + j := by omega
      have hlen_t : (w.take t).length = t := List.length_take_of_le (by rw [hlen]; exact ht_le)
      have htpos : 1 ≤ t := by
        have := congrArg List.length hp
        rw [List.length_append, List.length_singleton, hlen_t] at this
        omega
      have hlen_p : p.length = t - 1 := by
        have := congrArg List.length hp
        rw [List.length_append, List.length_singleton, hlen_t] at this
        omega
      have hget_last : (w.take t)[t - 1]? = some AB.a := by
        rw [← hp, List.getElem?_append_right (by omega), hlen_p, Nat.sub_self]
        rfl
      have hget_w : w[t - 1]? = some AB.a := by
        rw [← List.getElem?_take_of_lt (j := t) (by omega)]
        exact hget_last
      have hne_i : t - 1 ≠ i := by omega
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · have hb : w[t - 1]? = some AB.b := by
          rw [hw_eq, List.append_assoc, List.getElem?_append_left (by simp; omega)]
          simp [hlt]
        rw [hb] at hget_w
        cases hget_w
      · have hidx : t - 1 - (i + 1) < j := by omega
        have hb : w[t - 1]? = some AB.b := by
          rw [hw_eq, List.getElem?_append_right (by simp; omega)]
          simp [hidx]
        rw [hb] at hget_w
        cases hget_w
    · simp
  · intro hnot
    simp [Finset.mem_range] at hnot

theorem aLayer_one_mul_aZero_coeff (F H : FPS AB ℤ)
    (hH : ∀ u, aCount u ≠ 0 → H.coeff u = 0) (i j : ℕ) :
    (aLayer F 1 * H).coeff (bayonetWord AB.b AB.a i j) =
      ∑ k ∈ Finset.range (j + 1),
        F.coeff (bayonetWord AB.b AB.a i k) * H.coeff (List.replicate (j - k) AB.b) := by
  let w := bayonetWord AB.b AB.a i j
  have hw_eq : w = List.replicate i AB.b ++ [AB.a] ++ List.replicate j AB.b := rfl
  have hlen : w.length = i + 1 + j := length_bayonetWord AB.b AB.a i j
  change (aLayer F 1 * H).coeff w = _
  rw [mul_coeff]
  have hsum_range :
      (∑ t : Fin (w.length + 1), (aLayer F 1).coeff (w.take t) * H.coeff (w.drop t)) =
      ∑ t ∈ Finset.range (i + 1 + j + 1), (aLayer F 1).coeff (w.take t) * H.coeff (w.drop t) := by
    rw [← hlen]
    exact Fin.sum_univ_eq_sum_range
      (fun t => (aLayer F 1).coeff (w.take t) * H.coeff (w.drop t)) (w.length + 1)
  rw [hsum_range]
  let S : Finset ℕ := (Finset.range (j + 1)).image (fun k => i + 1 + k)
  have hsub : S ⊆ Finset.range (i + 1 + j + 1) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub (fun t ht hnot => by
    rw [Finset.mem_range] at ht
    have hle : t ≤ i := by
      by_contra hgt
      apply hnot
      refine Finset.mem_image.mpr ⟨t - (i + 1), ?_, by omega⟩
      rw [Finset.mem_range]; omega
    have hdrop_a : aCount (w.drop t) ≠ 0 := by
      have hdrop_eq : w.drop t = List.replicate (i - t) AB.b ++ [AB.a] ++ List.replicate j AB.b := by
        rw [hw_eq, List.append_assoc, List.drop_append_of_le_length (by simp; omega),
          List.drop_replicate, List.append_assoc]
      rw [hdrop_eq]
      simp [aCount, List.count_append]
    rw [hH _ hdrop_a, mul_zero])]
  rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkj : k ≤ j := by omega
  have htake : w.take (i + 1 + k) = bayonetWord AB.b AB.a i k := by
    rw [hw_eq, List.take_append, List.take_of_length_le (by simp)]
    simp [bayonetWord, List.take_replicate, Nat.min_eq_left hkj]
  have hdrop : w.drop (i + 1 + k) = List.replicate (j - k) AB.b := by
    rw [hw_eq, List.drop_append, List.drop_of_length_le (by simp), List.nil_append]
    have hlen_ib : (List.replicate i AB.b ++ [AB.a]).length = i + 1 := by simp
    rw [hlen_ib, Nat.add_sub_cancel_left, List.drop_replicate]
  rw [htake, hdrop, aLayer_coeff, ite_eq_left (aCount_bayonetWord_ba i k)]

theorem aZero_mul_aLayer_one_coeff (H G : FPS AB ℤ)
    (hH : ∀ u, aCount u ≠ 0 → H.coeff u = 0) (i j : ℕ) :
    (H * aLayer G 1).coeff (bayonetWord AB.b AB.a i j) =
      ∑ k ∈ Finset.range (i + 1),
        H.coeff (List.replicate k AB.b) * G.coeff (bayonetWord AB.b AB.a (i - k) j) := by
  let w := bayonetWord AB.b AB.a i j
  have hw_eq : w = List.replicate i AB.b ++ [AB.a] ++ List.replicate j AB.b := rfl
  have hlen : w.length = i + 1 + j := length_bayonetWord AB.b AB.a i j
  change (H * aLayer G 1).coeff w = _
  rw [mul_coeff]
  have hsum_range :
      (∑ t : Fin (w.length + 1), H.coeff (w.take t) * (aLayer G 1).coeff (w.drop t)) =
      ∑ t ∈ Finset.range (i + 1 + j + 1), H.coeff (w.take t) * (aLayer G 1).coeff (w.drop t) := by
    rw [← hlen]
    exact Fin.sum_univ_eq_sum_range
      (fun t => H.coeff (w.take t) * (aLayer G 1).coeff (w.drop t)) (w.length + 1)
  rw [hsum_range]
  have hsub : Finset.range (i + 1) ⊆ Finset.range (i + 1 + j + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun k hk hnot => by
    rw [Finset.mem_range] at hk hnot
    have hk_ge : i + 1 ≤ k := by omega
    have htake_a : aCount (w.take k) ≠ 0 := by
      have hpre : List.replicate i AB.b ++ [AB.a] <+: w.take k := by
        refine ⟨(List.replicate j AB.b).take (k - (i + 1)), ?_⟩
        have h1 : (List.replicate i AB.b ++ [AB.a]).take k = List.replicate i AB.b ++ [AB.a] :=
          List.take_of_length_le (by simp; omega)
        rw [hw_eq, List.take_append, h1, List.length_append, List.length_replicate,
          List.length_singleton, List.append_assoc]
      rcases hpre with ⟨s, hs⟩
      rw [← hs]
      simp [aCount, List.count_append]
    rw [hH _ htake_a, zero_mul])]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hki : k ≤ i := by omega
  have htake : w.take k = List.replicate k AB.b := by
    rw [hw_eq, List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_replicate, Nat.min_eq_left hki]
  have hdrop : w.drop k = bayonetWord AB.b AB.a (i - k) j := by
    rw [hw_eq, List.append_assoc, List.drop_append_of_le_length (by simp; omega),
      List.drop_replicate, ← List.append_assoc]
    rfl
  rw [htake, hdrop, aLayer_coeff, ite_eq_left (aCount_bayonetWord_ba (i - k) j)]

theorem sub_one_mul_aZero_supp (G : FPS AB ℤ) (u : List AB) (hu : aCount u ≠ 0) :
    ((FPS.single [AB.b] 1 - 1) * aLayer G 0).coeff u = 0 := by
  rw [sub_mul, one_mul, sub_coeff, FPS.single_mul_coeff]
  simp only [aLayer_coeff, ite_eq_right hu, sub_zero]
  split_ifs with hpre hdrop
  · rcases hpre with ⟨s, rfl⟩
    simp only [List.length_singleton, List.singleton_append, List.drop_succ_cons,
      List.drop_zero] at hdrop
    have hs : aCount s ≠ 0 := by simpa using hu
    exact absurd hdrop hs
  · rfl
  · rfl

theorem aZero_mul_sub_one_supp (F : FPS AB ℤ) (u : List AB) (hu : aCount u ≠ 0) :
    (aLayer F 0 * (FPS.single [AB.b] 1 - 1)).coeff u = 0 := by
  rw [mul_sub, mul_one, sub_coeff, FPS.mul_single_coeff]
  simp only [aLayer_coeff, ite_eq_right hu, sub_zero]
  split_ifs with hsuf htake
  · rcases hsuf with ⟨p, rfl⟩
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.take_left] at htake
    have hp : aCount p ≠ 0 := by simpa using hu
    exact absurd htake hp
  · rfl
  · rfl

theorem sub_one_mul_aZero_coeff_replicate (G : FPS AB ℤ) (k : ℕ) :
    ((FPS.single [AB.b] 1 - 1) * aLayer G 0).coeff (List.replicate k AB.b) =
      (if k = 0 then 0 else G.coeff (List.replicate (k - 1) AB.b)) -
        G.coeff (List.replicate k AB.b) := by
  rw [sub_mul, one_mul, sub_coeff, aLayer_coeff, ite_eq_left (replicate_b_count_a k)]
  cases k with
  | zero => simp
  | succ k' =>
    rw [List.replicate_succ, FPS.single_singleton_mul_cons]
    simp [replicate_b_count_a]

theorem aZero_mul_sub_one_coeff_replicate (F : FPS AB ℤ) (k : ℕ) :
    (aLayer F 0 * (FPS.single [AB.b] 1 - 1)).coeff (List.replicate k AB.b) =
      (if k = 0 then 0 else F.coeff (List.replicate (k - 1) AB.b)) -
        F.coeff (List.replicate k AB.b) := by
  rw [mul_sub, mul_one, sub_coeff, aLayer_coeff, ite_eq_left (replicate_b_count_a k)]
  cases k with
  | zero =>
    rw [List.replicate_zero, FPS.mul_single_coeff]
    have hnsuf : ¬ ([AB.b] <:+ ([] : List AB)) := by
      rintro ⟨p, hp⟩; simp at hp
    rw [ite_eq_right hnsuf]
    simp
  | succ k' =>
    have hrep : List.replicate (k' + 1) AB.b = List.replicate k' AB.b ++ [AB.b] :=
      List.replicate_succ'
    rw [hrep, FPS.mul_single_append_coeff]
    simp [replicate_b_count_a]

theorem aLayer_one_char_bayonet_eq {C : Set (List AB)} (P Q : FPS AB ℤ)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) (i j : ℕ) :
    (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
      P.coeff (List.replicate i AB.b) * Q.coeff (List.replicate j AB.b) +
      (∑ k ∈ Finset.range (j + 1),
        P.coeff (bayonetWord AB.b AB.a i k) *
          ((if j - k = 0 then 0 else Q.coeff (List.replicate (j - k - 1) AB.b)) -
            Q.coeff (List.replicate (j - k) AB.b))) +
      (∑ k ∈ Finset.range (i + 1),
        ((if k = 0 then 0 else P.coeff (List.replicate (k - 1) AB.b)) -
          P.coeff (List.replicate k AB.b)) *
          Q.coeff (bayonetWord AB.b AB.a (i - k) j)) := by
  have h1 := congrArg (fun H : FPS AB ℤ => H.coeff (bayonetWord AB.b AB.a i j))
    (aLayer_one_eq heq)
  rw [aLayer_coeff, ite_eq_left (aCount_bayonetWord_ba i j)] at h1
  rw [add_coeff, add_coeff, aLayer_zero_mul_a_mul_zero_coeff,
    mul_assoc (aLayer P 1), aLayer_one_mul_aZero_coeff P _ (sub_one_mul_aZero_supp Q),
    aZero_mul_aLayer_one_coeff _ Q (aZero_mul_sub_one_supp P)] at h1
  simp_rw [sub_one_mul_aZero_coeff_replicate, aZero_mul_sub_one_coeff_replicate] at h1
  rw [h1]
  ring

end ALayer

section Rank0And1Classifications

private theorem rank0_m2_de11 {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (hd : bDeg P ≤ 1) (he : bDeg Q ≤ 1)
    (hconv : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1),
      P.coeff (List.replicate i AB.b) * Q.coeff (List.replicate (k - i) AB.b) =
        if k < 2 then 1 else 0) :
    (aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1) ∨
    (aLayer P 0 = 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1) := by
  have hp2 : P.coeff (List.replicate 2 AB.b) = 0 :=
    coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
  have hq2 : Q.coeff (List.replicate 2 AB.b) = 0 :=
    coeff_eq_zero_of_bDeg_lt hQp (by simp; omega)
  have hc1 := hconv 1
  have hc2 := hconv 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, show (1 : ℕ) < 2 by decide, ↓reduceIte,
    show ¬ ((2 : ℕ) < 2) by decide, hp2, hq2, zero_mul, mul_zero, add_zero] at hc1 hc2
  have hp0 : P.coeff (List.replicate 0 AB.b) = 1 := hP0
  have hq0 : Q.coeff (List.replicate 0 AB.b) = 1 := hQ0
  rw [hp0, hq0, one_mul, mul_one] at hc1
  have hc2' : P.coeff [AB.b] * Q.coeff [AB.b] = 0 := by simpa using hc2
  rcases mul_eq_zero.mp hc2' with hp1 | hq1
  · right
    have hq1_val : Q.coeff [AB.b] = 1 := by simpa [hp1] using hc1
    have hP_sum := aLayer_zero_eq_sum_single hPp hd
    have hQ_sum := aLayer_zero_eq_sum_single hQp he
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hP_sum hQ_sum
    simp only [List.replicate_zero, List.replicate_one, hP0, hQ0, hp1, hq1_val,
      FPS.single_nil_one, FPS.single_zero, add_zero] at hP_sum hQ_sum
    exact ⟨hP_sum, hQ_sum⟩
  · left
    have hp1_val : P.coeff [AB.b] = 1 := by simpa [hq1] using hc1
    have hP_sum := aLayer_zero_eq_sum_single hPp hd
    have hQ_sum := aLayer_zero_eq_sum_single hQp he
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hP_sum hQ_sum
    simp only [List.replicate_zero, List.replicate_one, hP0, hQ0, hp1_val, hq1,
      FPS.single_nil_one, FPS.single_zero, add_zero] at hP_sum hQ_sum
    exact ⟨hP_sum, hQ_sum⟩

private theorem rank0_m2_de12 {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (hd : bDeg P ≤ 1) (he : bDeg Q ≤ 2)
    (hconv : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1),
      P.coeff (List.replicate i AB.b) * Q.coeff (List.replicate (k - i) AB.b) =
        if k < 2 then 1 else 0) :
    (aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1) ∨
    (aLayer P 0 = 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1) := by
  have hp2 : P.coeff (List.replicate 2 AB.b) = 0 := coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
  have hp3 : P.coeff (List.replicate 3 AB.b) = 0 := coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
  have hq3 : Q.coeff (List.replicate 3 AB.b) = 0 := coeff_eq_zero_of_bDeg_lt hQp (by simp; omega)
  have hc1 := hconv 1
  have hc2 := hconv 2
  have hc3 := hconv 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, show (1 : ℕ) < 2 by decide, ↓reduceIte,
    show ¬ ((2 : ℕ) < 2) by decide, show ¬ ((3 : ℕ) < 2) by decide,
    hp2, hp3, hq3, zero_mul, mul_zero, add_zero] at hc1 hc2 hc3
  have hp0 : P.coeff (List.replicate 0 AB.b) = 1 := hP0
  have hq0 : Q.coeff (List.replicate 0 AB.b) = 1 := hQ0
  simp only [hp0, hq0, one_mul, mul_one, show (2 : ℕ) - 1 = 1 from rfl,
    show (3 : ℕ) - 1 = 2 from rfl, show List.replicate 1 AB.b = [AB.b] from rfl,
    show List.replicate 2 AB.b = [AB.b, AB.b] from rfl] at hc1 hc2 hc3
  have hq2_zero : Q.coeff [AB.b, AB.b] = 0 := by
    rcases mul_eq_zero.mp hc3 with hp1 | hq2
    · rw [hp1, zero_mul, add_zero] at hc2
      exact hc2
    · exact hq2
  have hc2' : P.coeff [AB.b] * Q.coeff [AB.b] = 0 := by
    rw [hq2_zero, zero_add] at hc2
    exact hc2
  have hP_sum := aLayer_zero_eq_sum_single hPp hd
  have hQ_sum := aLayer_zero_eq_sum_single hQp he
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hP_sum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hQ_sum
  rcases mul_eq_zero.mp hc2' with hp1 | hq1
  · right
    have hq1' : Q.coeff [AB.b] = 1 := by linarith
    simp only [List.replicate_zero, List.replicate_one, hP0, hQ0, hp1, hq1',
      show List.replicate 2 AB.b = [AB.b, AB.b] from rfl, hq2_zero,
      FPS.single_nil_one, FPS.single_zero, add_zero] at hP_sum hQ_sum
    exact ⟨hP_sum, hQ_sum⟩
  · left
    have hp1' : P.coeff [AB.b] = 1 := by linarith
    simp only [List.replicate_zero, List.replicate_one, hP0, hQ0, hp1', hq1,
      show List.replicate 2 AB.b = [AB.b, AB.b] from rfl, hq2_zero,
      FPS.single_nil_one, FPS.single_zero, add_zero] at hP_sum hQ_sum
    exact ⟨hP_sum, hQ_sum⟩

private theorem rank0_m2_de21 {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (hd : bDeg P ≤ 2) (he : bDeg Q ≤ 1)
    (hconv : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1),
      P.coeff (List.replicate i AB.b) * Q.coeff (List.replicate (k - i) AB.b) =
        if k < 2 then 1 else 0) :
    (aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1) ∨
    (aLayer P 0 = 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1) := by
  have hconv' : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1),
      Q.coeff (List.replicate i AB.b) * P.coeff (List.replicate (k - i) AB.b) =
        if k < 2 then 1 else 0 := by
    intro k
    rw [← hconv k, ← Finset.sum_range_reflect (fun i =>
      P.coeff (List.replicate i AB.b) * Q.coeff (List.replicate (k - i) AB.b)) (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hki : k + 1 - 1 - i = k - i := by omega
    have hki2 : k - (k - i) = i := by omega
    rw [hki, hki2, mul_comm]
  rcases rank0_m2_de12 hQp hPp hQ0 hP0 he hd hconv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

private theorem rank0_m3 {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (hd1 : 1 ≤ bDeg P) (he1 : 1 ≤ bDeg Q) (hde : bDeg P + bDeg Q ≤ 3)
    (hconv : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1),
      P.coeff (List.replicate i AB.b) * Q.coeff (List.replicate (k - i) AB.b) =
        if k < 3 then 1 else 0) :
    (bDeg P = 2 ∧ bDeg Q = 1 ∧
      aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1 ∧ aLayer Q 0 = 1) ∨
    (bDeg P = 1 ∧ bDeg Q = 2 ∧
      aLayer P 0 = 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1) := by
  have hd : bDeg P ≤ 2 := by omega
  have he : bDeg Q ≤ 2 := by omega
  have hp3 : P.coeff (List.replicate 3 AB.b) = 0 := coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
  have hq3 : Q.coeff (List.replicate 3 AB.b) = 0 := coeff_eq_zero_of_bDeg_lt hQp (by simp; omega)
  have hc1 := hconv 1
  have hc2 := hconv 2
  have hc3 := hconv 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, ↓reduceIte,
    show ¬ ((3 : ℕ) < 3) by decide, hp3, hq3, zero_mul, mul_zero, add_zero] at hc1 hc2 hc3
  have hp0 : P.coeff (List.replicate 0 AB.b) = 1 := hP0
  have hq0 : Q.coeff (List.replicate 0 AB.b) = 1 := hQ0
  simp only [hp0, hq0, one_mul, mul_one, show (2 : ℕ) - 1 = 1 from rfl,
    show (3 : ℕ) - 1 = 2 from rfl, show List.replicate 1 AB.b = [AB.b] from rfl,
    show List.replicate 2 AB.b = [AB.b, AB.b] from rfl] at hc1 hc2 hc3
  by_cases hd_le1 : bDeg P ≤ 1
  · have hp2 : P.coeff [AB.b, AB.b] = 0 := coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
    have hc3' : P.coeff [AB.b] * Q.coeff [AB.b, AB.b] = 0 := by
      rw [hp2, zero_mul, add_zero] at hc3
      exact hc3
    rcases mul_eq_zero.mp hc3' with hp1 | hq2
    · have hq1 : Q.coeff [AB.b] = 1 := by linarith
      have hq2 : Q.coeff [AB.b, AB.b] = 1 := by
        rw [hp1, hp2, zero_mul, add_zero, add_zero] at hc2
        exact hc2
      have he2 : bDeg Q = 2 := by
        have : 2 ≤ bDeg Q := by
          by_contra hlt
          have := coeff_eq_zero_of_bDeg_lt hQp (show bDeg Q < bCount [AB.b, AB.b] by simp; omega)
          omega
        omega
      have hd_eq1 : bDeg P = 1 := by omega
      have hP_sum := aLayer_zero_eq_sum_single hPp hd_le1
      have hQ_sum := aLayer_zero_eq_sum_single hQp he
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hP_sum
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hQ_sum
      simp only [List.replicate_zero, List.replicate_one, hP0, hQ0, hp1, hq1,
        show List.replicate 2 AB.b = [AB.b, AB.b] from rfl, hq2,
        FPS.single_nil_one, FPS.single_zero, add_zero] at hP_sum hQ_sum
      exact Or.inr ⟨hd_eq1, he2, hP_sum, hQ_sum⟩
    · exfalso
      have : P.coeff [AB.b] * Q.coeff [AB.b] = 1 := by
        rw [hq2, hp2, zero_add, add_zero] at hc2
        exact hc2
      nlinarith [sq_nonneg (P.coeff [AB.b] - Q.coeff [AB.b])]
  · have hd2 : bDeg P = 2 := by omega
    have he_le1 : bDeg Q ≤ 1 := by omega
    have he1' : bDeg Q = 1 := by omega
    have hq2 : Q.coeff [AB.b, AB.b] = 0 := coeff_eq_zero_of_bDeg_lt hQp (by simp; omega)
    have hc3' : P.coeff [AB.b, AB.b] * Q.coeff [AB.b] = 0 := by
      rw [hq2, mul_zero, zero_add] at hc3
      exact hc3
    rcases mul_eq_zero.mp hc3' with hp2 | hq1
    · exfalso
      have : P.coeff [AB.b] * Q.coeff [AB.b] = 1 := by
        rw [hq2, hp2, zero_add, add_zero] at hc2
        exact hc2
      nlinarith [sq_nonneg (P.coeff [AB.b] - Q.coeff [AB.b])]
    · have hp1 : P.coeff [AB.b] = 1 := by linarith
      have hp2 : P.coeff [AB.b, AB.b] = 1 := by
        simp only [hq1, hq2, mul_zero, zero_add] at hc2
        exact hc2
      have hP_sum := aLayer_zero_eq_sum_single hPp hd
      have hQ_sum := aLayer_zero_eq_sum_single hQp he_le1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hP_sum
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hQ_sum
      simp only [List.replicate_zero, List.replicate_one, hP0, hQ0, hp1, hq1,
        show List.replicate 2 AB.b = [AB.b, AB.b] from rfl, hp2,
        FPS.single_nil_one, FPS.single_zero, add_zero] at hP_sum hQ_sum
      exact Or.inl ⟨hd2, he1', hP_sum, hQ_sum⟩

private theorem rank0_m4 {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (hd1 : 1 ≤ bDeg P) (he1 : 1 ≤ bDeg Q) (hde : bDeg P + bDeg Q ≤ 3)
    (hconv : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1),
      P.coeff (List.replicate i AB.b) * Q.coeff (List.replicate (k - i) AB.b) =
        if k < 4 then 1 else 0) :
    (bDeg P = 1 ∧ bDeg Q = 2 ∧
      aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b, AB.b] 1) ∨
    (bDeg P = 2 ∧ bDeg Q = 1 ∧
      aLayer P 0 = 1 + FPS.single [AB.b, AB.b] 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1) := by
  have hd : bDeg P ≤ 2 := by omega
  have he : bDeg Q ≤ 2 := by omega
  have hp3 : P.coeff (List.replicate 3 AB.b) = 0 := coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
  have hq3 : Q.coeff (List.replicate 3 AB.b) = 0 := coeff_eq_zero_of_bDeg_lt hQp (by simp; omega)
  have hc1 := hconv 1
  have hc2 := hconv 2
  have hc3 := hconv 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, show (1 : ℕ) < 4 by decide, show (2 : ℕ) < 4 by decide,
    show (3 : ℕ) < 4 by decide, ↓reduceIte,
    hp3, hq3, zero_mul, mul_zero, add_zero] at hc1 hc2 hc3
  have hp0 : P.coeff (List.replicate 0 AB.b) = 1 := hP0
  have hq0 : Q.coeff (List.replicate 0 AB.b) = 1 := hQ0
  simp only [hp0, hq0, one_mul, mul_one, show (2 : ℕ) - 1 = 1 from rfl,
    show (3 : ℕ) - 1 = 2 from rfl, show List.replicate 1 AB.b = [AB.b] from rfl,
    show List.replicate 2 AB.b = [AB.b, AB.b] from rfl] at hc1 hc2 hc3
  by_cases hd_le1 : bDeg P ≤ 1
  · have hp2 : P.coeff [AB.b, AB.b] = 0 := coeff_eq_zero_of_bDeg_lt hPp (by simp; omega)
    have hc3' : P.coeff [AB.b] * Q.coeff [AB.b, AB.b] = 1 := by
      rw [hp2, zero_mul, add_zero] at hc3
      exact hc3
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc3' with ⟨hp1, hq2⟩ | ⟨hp1, hq2⟩
    · have hq1 : Q.coeff [AB.b] = 0 := by linarith
      have he2 : bDeg Q = 2 := by
        have : 2 ≤ bDeg Q := by
          by_contra hlt
          have := coeff_eq_zero_of_bDeg_lt hQp (show bDeg Q < bCount [AB.b, AB.b] by simp; omega)
          omega
        omega
      have hd_eq1 : bDeg P = 1 := by omega
      have hP_sum := aLayer_zero_eq_sum_single hPp hd_le1
      have hQ_sum := aLayer_zero_eq_sum_single hQp he
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hP_sum
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hQ_sum
      simp only [List.replicate_zero, List.replicate_one, hP0, hQ0, hp1, hq1,
        show List.replicate 2 AB.b = [AB.b, AB.b] from rfl, hq2,
        FPS.single_nil_one, FPS.single_zero, add_zero] at hP_sum hQ_sum
      exact Or.inl ⟨hd_eq1, he2, hP_sum, hQ_sum⟩
    · exfalso
      have hq1 : Q.coeff [AB.b] = 2 := by linarith
      rw [hp1, hq1, hp2, hq2] at hc2
      norm_num at hc2
  · have hd2 : bDeg P = 2 := by omega
    have he_le1 : bDeg Q ≤ 1 := by omega
    have he1' : bDeg Q = 1 := by omega
    have hq2 : Q.coeff [AB.b, AB.b] = 0 := coeff_eq_zero_of_bDeg_lt hQp (by simp; omega)
    have hc3' : P.coeff [AB.b, AB.b] * Q.coeff [AB.b] = 1 := by
      rw [hq2, mul_zero, zero_add] at hc3
      exact hc3
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hc3' with ⟨hp2, hq1⟩ | ⟨hp2, hq1⟩
    · have hp1 : P.coeff [AB.b] = 0 := by linarith
      have hP_sum := aLayer_zero_eq_sum_single hPp hd
      have hQ_sum := aLayer_zero_eq_sum_single hQp he_le1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hP_sum
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hQ_sum
      simp only [List.replicate_zero, List.replicate_one, hP0, hQ0, hp1, hq1,
        show List.replicate 2 AB.b = [AB.b, AB.b] from rfl, hp2,
        FPS.single_nil_one, FPS.single_zero, add_zero] at hP_sum hQ_sum
      exact Or.inr ⟨hd2, he1', hP_sum, hQ_sum⟩
    · exfalso
      have hp1 : P.coeff [AB.b] = 2 := by linarith
      rw [hp1, hq1, hp2, hq2] at hc2
      norm_num at hc2

private theorem coeff_bayonet_eq_zero_of_bDeg_lt {F : FPS AB ℤ} (hFp : F.IsPoly)
    {N i j : ℕ} (hN : bDeg F ≤ N) (hij : N < i + j) :
    F.coeff (bayonetWord AB.b AB.a i j) = 0 :=
  coeff_eq_zero_of_bDeg_lt hFp (by rw [bCount_bayonetWord_ba]; omega)

private theorem coeff_replicate_b_eq_zero_of_bDeg_lt {F : FPS AB ℤ} (hFp : F.IsPoly)
    {N k : ℕ} (hN : bDeg F ≤ N) (hk : N < k) :
    F.coeff (List.replicate k AB.b) = 0 :=
  coeff_eq_zero_of_bDeg_lt hFp (by rw [bCount_replicate_b]; omega)

private theorem pure_b_coeff_of_aLayer_eq {F H : FPS AB ℤ} (h : aLayer F 0 = H) (k : ℕ) :
    F.coeff (List.replicate k AB.b) = H.coeff (List.replicate k AB.b) := by
  have := congrArg (fun G : FPS AB ℤ => G.coeff (List.replicate k AB.b)) h
  simpa [aLayer_coeff, replicate_b_count_a] using this

theorem cap3_m2_classification {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) (hcap : ∀ w ∈ C, bCount w ≤ 3)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    List.replicate 2 AB.b ∈ C ∧
    oneAPairs C 3 = [(1, 0), (2, 1)] ∧
    bDeg P = 1 ∧ bDeg Q = 1 ∧
    aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 ∧
    aLayer P 1 = FPS.single [AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a, AB.b] 1 := by
  obtain ⟨m, hm2, hm3, hm_mem, hm_uniq, hcand, hij_iff, hcode⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hcap
  have hm_eq : m = 2 := by
    have : m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl
    · rfl
    · exact absurd hcode (census_cap3_m3_empty_cand hcand)
  subst hm_eq
  have hpairs : oneAPairs C 3 = [(1, 0), (2, 1)] := census_cap3_m2_cand hcand hcode
  obtain ⟨hd1, he1⟩ := one_le_bDeg_of_X2 hC hCfin hX2 hPp hQp hP0 hQ0 heq
  have hde := bDeg_sum_add_one_le hC hCfin hPp hQp hP0 hQ0 heq hcap
  have hd_eq : bDeg P = 1 := by omega
  have he_eq : bDeg Q = 1 := by omega
  have hconv := aLayer_zero_conv_eq (by decide : 1 ≤ 2)
    (aLayer_zero_eq hC.isCode (by decide) hm_mem hm_uniq heq)
  have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
      if (i, j) ∈ ([(1, 0), (2, 1)] : List (ℕ × ℕ)) then 1 else 0 := by
    intro i j
    by_cases hmem : (i, j) ∈ ([(1, 0), (2, 1)] : List (ℕ × ℕ))
    · rw [ite_eq_left hmem]
      have hC_mem : bayonetWord AB.b AB.a i j ∈ C := (hij_iff (i, j)).mpr (by rw [hpairs]; exact hmem)
      exact FPS.char_coeff_mem hC_mem
    · rw [ite_eq_right hmem]
      have hC_nmem : bayonetWord AB.b AB.a i j ∉ C := fun h => hmem (by rw [← hpairs]; exact (hij_iff (i, j)).mp h)
      exact FPS.char_coeff_not_mem hC_nmem
  have h0_split := rank0_m2_de11 hPp hQp hP0 hQ0 (by omega) (by omega) hconv
  have hp_hi : ∀ i j, 1 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
    fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
  have hq_hi : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
    fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
  rcases h0_split with ⟨hP0_eq, hQ0_eq⟩ | ⟨hP0_eq, hQ0_eq⟩
  · have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k ≤ 1 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      rcases k with _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      cases k <;> simp [one_coeff]
    have eq_at : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) = _ :=
      aLayer_one_char_bayonet_eq P Q heq
    have e00 := eq_at 0 0
    have e01 := eq_at 0 1
    have e02 := eq_at 0 2
    have e10 := eq_at 1 0
    have e11 := eq_at 1 1
    have e20 := eq_at 2 0
    have e21 := eq_at 2 1
    simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
      hp_hi 0 2 (by decide), hp_hi 1 1 (by decide), hp_hi 2 0 (by decide),
      hp_hi 2 1 (by decide), hq_hi 0 2 (by decide), hq_hi 1 1 (by decide),
      hq_hi 2 0 (by decide), hq_hi 2 1 (by decide)] at e00 e01 e02 e10 e11 e20 e21
    norm_num at e00 e01 e02 e10 e11 e20 e21
    have hp00 : P.coeff (bayonetWord AB.b AB.a 0 0) = 1 := by linarith
    have hp10 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
    have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 0 := by linarith
    have hq00 : Q.coeff (bayonetWord AB.b AB.a 0 0) = 0 := by linarith
    have hq10 : Q.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
    have hq01 : Q.coeff (bayonetWord AB.b AB.a 0 1) = 1 := by linarith
    have hP1_sum := aLayer_one_eq_sum_single hPp (by omega : bDeg P ≤ 1)
    have hQ1_sum := aLayer_one_eq_sum_single hQp (by omega : bDeg Q ≤ 1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hp00, hp10, hp01, hq00, hq10, hq01, FPS.single_zero, add_zero] at hP1_sum hQ1_sum
    refine ⟨hm_mem, hpairs, hd_eq, he_eq, hP0_eq, hQ0_eq, ?_, ?_⟩
    · simpa [bayonetWord] using hP1_sum
    · simpa [bayonetWord] using hQ1_sum
  · exfalso
    have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      cases k <;> simp [one_coeff]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k ≤ 1 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      rcases k with _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have e21 := aLayer_one_char_bayonet_eq P Q heq 2 1
    simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
      hp_hi 2 0 (by decide), hp_hi 2 1 (by decide),
      hq_hi 1 1 (by decide), hq_hi 2 1 (by decide)] at e21
    norm_num at e21

theorem cap4_m4_classification {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) (hcap : ∀ w ∈ C, bCount w ≤ 4)
    (hm_mem : List.replicate 4 AB.b ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    oneAPairs C 4 = [(0, 3), (1, 0), (1, 2), (2, 1)] ∧
    bDeg P = 1 ∧ bDeg Q = 2 ∧
    aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b, AB.b] 1 ∧
    aLayer P 1 = FPS.single [AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a, AB.b] 1 := by
  obtain ⟨m, _, _, _, hm_uniq, hcand, hij_iff, hcode⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hcap
  have hm_eq : 4 = m := hm_uniq 4 (by decide) hm_mem
  subst hm_eq
  have hpairs : oneAPairs C 4 = [(0, 3), (1, 0), (1, 2), (2, 1)] := census_cap4_m4_cand hcand hcode
  obtain ⟨hd1, he1⟩ := one_le_bDeg_of_X2 hC hCfin hX2 hPp hQp hP0 hQ0 heq
  have hde := bDeg_sum_add_one_le hC hCfin hPp hQp hP0 hQ0 heq hcap
  have hconv := aLayer_zero_conv_eq (by decide : 1 ≤ 4)
    (aLayer_zero_eq hC.isCode (by decide) hm_mem hm_uniq heq)
  have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
      if (i, j) ∈ ([(0, 3), (1, 0), (1, 2), (2, 1)] : List (ℕ × ℕ)) then 1 else 0 := by
    intro i j
    by_cases hmem : (i, j) ∈ ([(0, 3), (1, 0), (1, 2), (2, 1)] : List (ℕ × ℕ))
    · rw [ite_eq_left hmem]
      exact FPS.char_coeff_mem ((hij_iff (i, j)).mpr (by rw [hpairs]; exact hmem))
    · rw [ite_eq_right hmem]
      exact FPS.char_coeff_not_mem (fun h => hmem (by rw [← hpairs]; exact (hij_iff (i, j)).mp h))
  rcases rank0_m4 hPp hQp hP0 hQ0 hd1 he1 (by omega) hconv with
    ⟨hd_eq, he_eq, hP0_eq, hQ0_eq⟩ | ⟨hd_eq, he_eq, hP0_eq, hQ0_eq⟩
  · have hp_hi : ∀ i j, 1 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
    have hq_hi : ∀ i j, 2 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
    have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k ≤ 1 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      rcases k with _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k = 0 ∨ k = 2 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      rcases k with _ | _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have eq_at := aLayer_one_char_bayonet_eq P Q heq
    have e00 := eq_at 0 0
    have e01 := eq_at 0 1
    have e02 := eq_at 0 2
    have e03 := eq_at 0 3
    have e04 := eq_at 0 4
    have e10 := eq_at 1 0
    have e11 := eq_at 1 1
    have e12 := eq_at 1 2
    have e20 := eq_at 2 0
    have e21 := eq_at 2 1
    have e22 := eq_at 2 2
    have e30 := eq_at 3 0
    simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
      hp_hi 0 2 (by decide), hp_hi 0 3 (by decide), hp_hi 0 4 (by decide),
      hp_hi 1 1 (by decide), hp_hi 1 2 (by decide),
      hp_hi 2 0 (by decide), hp_hi 2 1 (by decide), hp_hi 2 2 (by decide), hp_hi 3 0 (by decide),
      hq_hi 0 3 (by decide), hq_hi 0 4 (by decide), hq_hi 1 2 (by decide),
      hq_hi 2 1 (by decide), hq_hi 2 2 (by decide), hq_hi 3 0 (by decide)] at e00 e01 e02 e03 e04 e10 e11 e12 e20 e21 e22 e30
    norm_num at e00 e01 e02 e03 e04 e10 e11 e12 e20 e21 e22 e30
    have hp00 : P.coeff (bayonetWord AB.b AB.a 0 0) = 1 := by linarith
    have hp10 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
    have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 0 := by linarith
    have hq00 : Q.coeff (bayonetWord AB.b AB.a 0 0) = 0 := by linarith
    have hq10 : Q.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
    have hq01 : Q.coeff (bayonetWord AB.b AB.a 0 1) = 1 := by linarith
    have hq20 : Q.coeff (bayonetWord AB.b AB.a 2 0) = 0 := by linarith
    have hq11 : Q.coeff (bayonetWord AB.b AB.a 1 1) = 0 := by linarith
    have hq02 : Q.coeff (bayonetWord AB.b AB.a 0 2) = 0 := by linarith
    have hP1_sum := aLayer_one_eq_sum_single hPp (by omega : bDeg P ≤ 1)
    have hQ1_sum := aLayer_one_eq_sum_single hQp (by omega : bDeg Q ≤ 2)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hp00, hp10, hp01, hq00, hq10, hq01, hq20, hq11, hq02, FPS.single_zero, add_zero] at hP1_sum hQ1_sum
    refine ⟨hpairs, hd_eq, he_eq, hP0_eq, hQ0_eq, ?_, ?_⟩
    · simpa [bayonetWord] using hP1_sum
    · simpa [bayonetWord] using hQ1_sum
  · exfalso
    have hp_hi : ∀ i j, 2 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
    have hq_hi : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
    have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k = 0 ∨ k = 2 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      rcases k with _ | _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k ≤ 1 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      rcases k with _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have eq_at := aLayer_one_char_bayonet_eq P Q heq
    have e00 := eq_at 0 0
    have e01 := eq_at 0 1
    have e02 := eq_at 0 2
    have e03 := eq_at 0 3
    have e10 := eq_at 1 0
    have e11 := eq_at 1 1
    have e12 := eq_at 1 2
    have e20 := eq_at 2 0
    have e21 := eq_at 2 1
    have e22 := eq_at 2 2
    have e30 := eq_at 3 0
    have e31 := eq_at 3 1
    simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
      hp_hi 0 3 (by decide), hp_hi 1 2 (by decide), hp_hi 2 1 (by decide),
      hp_hi 2 2 (by decide), hp_hi 3 0 (by decide), hp_hi 3 1 (by decide),
      hq_hi 0 3 (by decide), hq_hi 0 2 (by decide), hq_hi 1 2 (by decide),
      hq_hi 2 1 (by decide), hq_hi 1 1 (by decide), hq_hi 2 0 (by decide),
      hq_hi 2 2 (by decide), hq_hi 3 0 (by decide), hq_hi 3 1 (by decide)]
      at e00 e01 e02 e03 e10 e11 e12 e20 e21 e22 e30 e31
    norm_num at e00 e01 e02 e03 e10 e11 e12 e20 e21 e22 e30 e31
    linarith

theorem cap4_m3_j2_impossible {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) (hcap : ∀ w ∈ C, bCount w ≤ 4)
    (hm_mem : List.replicate 3 AB.b ∈ C)
    (hpairs : oneAPairs C 4 = [(1, 0), (2, 2), (3, 1)]) :
    False := by
  obtain ⟨P, Q, hPp, hQp, hP0, hQ0, heq⟩ := reutenauer_factorization_fps hC hCfin
  obtain ⟨m, _, _, _, hm_uniq, _, hij_iff, _⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hcap
  have hm_eq : 3 = m := hm_uniq 3 (by decide) hm_mem
  subst hm_eq
  obtain ⟨hd1, he1⟩ := one_le_bDeg_of_X2 hC hCfin hX2 hPp hQp hP0 hQ0 heq
  have hde := bDeg_sum_add_one_le hC hCfin hPp hQp hP0 hQ0 heq hcap
  have hconv := aLayer_zero_conv_eq (by decide : 1 ≤ 3)
    (aLayer_zero_eq hC.isCode (by decide) hm_mem hm_uniq heq)
  have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
      if (i, j) ∈ ([(1, 0), (2, 2), (3, 1)] : List (ℕ × ℕ)) then 1 else 0 := by
    intro i j
    by_cases hmem : (i, j) ∈ ([(1, 0), (2, 2), (3, 1)] : List (ℕ × ℕ))
    · rw [ite_eq_left hmem]
      exact FPS.char_coeff_mem ((hij_iff (i, j)).mpr (by rw [hpairs]; exact hmem))
    · rw [ite_eq_right hmem]
      exact FPS.char_coeff_not_mem (fun h => hmem (by rw [← hpairs]; exact (hij_iff (i, j)).mp h))
  rcases rank0_m3 hPp hQp hP0 hQ0 hd1 he1 (by omega) hconv with
    ⟨hd_eq, he_eq, hP0_eq, hQ0_eq⟩ | ⟨hd_eq, he_eq, hP0_eq, hQ0_eq⟩
  · have hp_hi : ∀ i j, 2 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
    have hq_hi : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
    have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k ≤ 2 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      rcases k with _ | _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      cases k <;> simp [one_coeff]
    have eq_at := aLayer_one_char_bayonet_eq P Q heq
    have e22 := eq_at 2 2
    simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
      hp_hi 2 1 (by decide), hp_hi 2 2 (by decide),
      hq_hi 0 2 (by decide), hq_hi 1 2 (by decide), hq_hi 2 2 (by decide)
      ] at e22
    norm_num at e22
  · have hp_hi : ∀ i j, 1 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
    have hq_hi : ∀ i j, 2 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
    have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      cases k <;> simp [one_coeff]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k ≤ 2 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      rcases k with _ | _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have eq_at := aLayer_one_char_bayonet_eq P Q heq
    have e31 := eq_at 3 1
    simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
      hp_hi 3 0 (by decide), hp_hi 3 1 (by decide),
      hq_hi 2 1 (by decide), hq_hi 3 1 (by decide)] at e31
    norm_num at e31

theorem cap4_m3_classification {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) (hcap : ∀ w ∈ C, bCount w ≤ 4)
    (hm_mem : List.replicate 3 AB.b ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    (oneAPairs C 4 = [(1, 0), (2, 0), (3, 1)] ∨ oneAPairs C 4 = [(1, 0), (2, 1), (3, 1)]) ∧
    bDeg P = 2 ∧ bDeg Q = 1 ∧
    aLayer P 0 = 1 + FPS.single [AB.b] 1 + FPS.single [AB.b, AB.b] 1 ∧ aLayer Q 0 = 1 ∧
    aLayer Q 1 = FPS.single [AB.a, AB.b] 1 ∧
    ((oneAPairs C 4 = [(1, 0), (2, 0), (3, 1)] ∧ aLayer P 1 = FPS.single [AB.a] 1) ∨
     (oneAPairs C 4 = [(1, 0), (2, 1), (3, 1)] ∧
       aLayer P 1 = FPS.single [AB.a] 1 + FPS.single [AB.b, AB.b, AB.a] 1)) := by
  obtain ⟨m, _, _, _, hm_uniq, hcand, hij_iff, hcode⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hcap
  have hm_eq : 3 = m := hm_uniq 3 (by decide) hm_mem
  subst hm_eq
  have hsurv := census_cap4_m3_cand hcand hcode
  have hnot_j2 : oneAPairs C 4 ≠ [(1, 0), (2, 2), (3, 1)] := fun h =>
    cap4_m3_j2_impossible hC hCfin hX2 hcap hm_mem h
  have hpairs : oneAPairs C 4 = [(1, 0), (2, 0), (3, 1)] ∨
      oneAPairs C 4 = [(1, 0), (2, 1), (3, 1)] := by
    rcases hsurv with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hnot_j2
  obtain ⟨hd1, he1⟩ := one_le_bDeg_of_X2 hC hCfin hX2 hPp hQp hP0 hQ0 heq
  have hde := bDeg_sum_add_one_le hC hCfin hPp hQp hP0 hQ0 heq hcap
  have hconv := aLayer_zero_conv_eq (by decide : 1 ≤ 3)
    (aLayer_zero_eq hC.isCode (by decide) hm_mem hm_uniq heq)
  rcases rank0_m3 hPp hQp hP0 hQ0 hd1 he1 (by omega) hconv with
    ⟨hd_eq, he_eq, hP0_eq, hQ0_eq⟩ | ⟨hd_eq, he_eq, hP0_eq, hQ0_eq⟩
  · have hp_hi : ∀ i j, 2 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
    have hq_hi : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
    have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k ≤ 2 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      rcases k with _ | _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      cases k <;> simp [one_coeff]
    rcases hpairs with hp0 | hp1
    · have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
          if (i, j) ∈ ([(1, 0), (2, 0), (3, 1)] : List (ℕ × ℕ)) then 1 else 0 := by
        intro i j
        by_cases hmem : (i, j) ∈ ([(1, 0), (2, 0), (3, 1)] : List (ℕ × ℕ))
        · rw [ite_eq_left hmem]; exact FPS.char_coeff_mem ((hij_iff (i, j)).mpr (by rw [hp0]; exact hmem))
        · rw [ite_eq_right hmem]; exact FPS.char_coeff_not_mem (fun h => hmem (by rw [← hp0]; exact (hij_iff (i, j)).mp h))
      have eq_at := aLayer_one_char_bayonet_eq P Q heq
      have e00 := eq_at 0 0; have e01 := eq_at 0 1; have e02 := eq_at 0 2
      have e10 := eq_at 1 0; have e11 := eq_at 1 1; have e12 := eq_at 1 2
      have e20 := eq_at 2 0; have e21 := eq_at 2 1
      have e30 := eq_at 3 0; have e31 := eq_at 3 1
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 1 2 (by decide), hp_hi 2 1 (by decide),
        hp_hi 3 0 (by decide), hp_hi 3 1 (by decide),
        hq_hi 0 2 (by decide), hq_hi 1 1 (by decide), hq_hi 1 2 (by decide),
        hq_hi 2 0 (by decide), hq_hi 2 1 (by decide), hq_hi 3 0 (by decide),
        hq_hi 3 1 (by decide)] at e00 e01 e02 e10 e11 e12 e20 e21 e30 e31
      norm_num at e00 e01 e02 e10 e11 e12 e20 e21 e30 e31
      have hp00 : P.coeff (bayonetWord AB.b AB.a 0 0) = 1 := by linarith
      have hp10 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
      have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 0 := by linarith
      have hp20 : P.coeff (bayonetWord AB.b AB.a 2 0) = 0 := by linarith
      have hp11 : P.coeff (bayonetWord AB.b AB.a 1 1) = 0 := by linarith
      have hp02 : P.coeff (bayonetWord AB.b AB.a 0 2) = 0 := by linarith
      have hq00 : Q.coeff (bayonetWord AB.b AB.a 0 0) = 0 := by linarith
      have hq10 : Q.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
      have hq01 : Q.coeff (bayonetWord AB.b AB.a 0 1) = 1 := by linarith
      have hP1_sum := aLayer_one_eq_sum_single hPp (by omega : bDeg P ≤ 2)
      have hQ1_sum := aLayer_one_eq_sum_single hQp (by omega : bDeg Q ≤ 1)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hp00, hp10, hp01, hp20, hp11, hp02, hq00, hq10, hq01, FPS.single_zero, add_zero] at hP1_sum hQ1_sum
      refine ⟨Or.inl hp0, hd_eq, he_eq, hP0_eq, hQ0_eq, ?_, Or.inl ⟨hp0, ?_⟩⟩
      · simpa [bayonetWord] using hQ1_sum
      · simpa [bayonetWord] using hP1_sum
    · have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
          if (i, j) ∈ ([(1, 0), (2, 1), (3, 1)] : List (ℕ × ℕ)) then 1 else 0 := by
        intro i j
        by_cases hmem : (i, j) ∈ ([(1, 0), (2, 1), (3, 1)] : List (ℕ × ℕ))
        · rw [ite_eq_left hmem]; exact FPS.char_coeff_mem ((hij_iff (i, j)).mpr (by rw [hp1]; exact hmem))
        · rw [ite_eq_right hmem]; exact FPS.char_coeff_not_mem (fun h => hmem (by rw [← hp1]; exact (hij_iff (i, j)).mp h))
      have eq_at := aLayer_one_char_bayonet_eq P Q heq
      have e00 := eq_at 0 0; have e01 := eq_at 0 1; have e02 := eq_at 0 2
      have e10 := eq_at 1 0; have e11 := eq_at 1 1; have e12 := eq_at 1 2
      have e20 := eq_at 2 0; have e21 := eq_at 2 1
      have e30 := eq_at 3 0; have e31 := eq_at 3 1
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 1 2 (by decide), hp_hi 2 1 (by decide),
        hp_hi 3 0 (by decide), hp_hi 3 1 (by decide),
        hq_hi 0 2 (by decide), hq_hi 1 1 (by decide), hq_hi 1 2 (by decide),
        hq_hi 2 0 (by decide), hq_hi 2 1 (by decide), hq_hi 3 0 (by decide),
        hq_hi 3 1 (by decide)] at e00 e01 e02 e10 e11 e12 e20 e21 e30 e31
      norm_num at e00 e01 e02 e10 e11 e12 e20 e21 e30 e31
      have hp00 : P.coeff (bayonetWord AB.b AB.a 0 0) = 1 := by linarith
      have hp10 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
      have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 0 := by linarith
      have hp20 : P.coeff (bayonetWord AB.b AB.a 2 0) = 1 := by linarith
      have hp11 : P.coeff (bayonetWord AB.b AB.a 1 1) = 0 := by linarith
      have hp02 : P.coeff (bayonetWord AB.b AB.a 0 2) = 0 := by linarith
      have hq00 : Q.coeff (bayonetWord AB.b AB.a 0 0) = 0 := by linarith
      have hq10 : Q.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
      have hq01 : Q.coeff (bayonetWord AB.b AB.a 0 1) = 1 := by linarith
      have hP1_sum := aLayer_one_eq_sum_single hPp (by omega : bDeg P ≤ 2)
      have hQ1_sum := aLayer_one_eq_sum_single hQp (by omega : bDeg Q ≤ 1)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hp00, hp10, hp01, hp20, hp11, hp02, hq00, hq10, hq01, FPS.single_zero, add_zero] at hP1_sum hQ1_sum
      refine ⟨Or.inr hp1, hd_eq, he_eq, hP0_eq, hQ0_eq, ?_, Or.inr ⟨hp1, ?_⟩⟩
      · simpa [bayonetWord] using hQ1_sum
      · simpa [bayonetWord] using hP1_sum
  · exfalso
    have hp_hi : ∀ i j, 1 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
    have hq_hi : ∀ i j, 2 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
    have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      cases k <;> simp [one_coeff]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k ≤ 2 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      rcases k with _ | _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    rcases hpairs with hp0 | hp1
    · have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
          if (i, j) ∈ ([(1, 0), (2, 0), (3, 1)] : List (ℕ × ℕ)) then 1 else 0 := by
        intro i j
        by_cases hmem : (i, j) ∈ ([(1, 0), (2, 0), (3, 1)] : List (ℕ × ℕ))
        · rw [ite_eq_left hmem]; exact FPS.char_coeff_mem ((hij_iff (i, j)).mpr (by rw [hp0]; exact hmem))
        · rw [ite_eq_right hmem]; exact FPS.char_coeff_not_mem (fun h => hmem (by rw [← hp0]; exact (hij_iff (i, j)).mp h))
      have e31 := aLayer_one_char_bayonet_eq P Q heq 3 1
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 3 0 (by decide), hp_hi 3 1 (by decide),
        hq_hi 2 1 (by decide), hq_hi 3 1 (by decide)] at e31
      norm_num at e31
    · have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
          if (i, j) ∈ ([(1, 0), (2, 1), (3, 1)] : List (ℕ × ℕ)) then 1 else 0 := by
        intro i j
        by_cases hmem : (i, j) ∈ ([(1, 0), (2, 1), (3, 1)] : List (ℕ × ℕ))
        · rw [ite_eq_left hmem]; exact FPS.char_coeff_mem ((hij_iff (i, j)).mpr (by rw [hp1]; exact hmem))
        · rw [ite_eq_right hmem]; exact FPS.char_coeff_not_mem (fun h => hmem (by rw [← hp1]; exact (hij_iff (i, j)).mp h))
      have e31 := aLayer_one_char_bayonet_eq P Q heq 3 1
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 3 0 (by decide), hp_hi 3 1 (by decide),
        hq_hi 2 1 (by decide), hq_hi 3 1 (by decide)] at e31
      norm_num at e31

private theorem check_m2_22_fail :
    verifyUDFail ([AB.a, AB.b, AB.b, AB.a, AB.b, AB.b] :: [AB.b, AB.b] :: X2)
      [11, 0] [10, 8, 2, 1] = true := by
  decide +kernel

theorem cap4_m2_22_impossible {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) (hcap : ∀ w ∈ C, bCount w ≤ 4)
    (hm_mem : List.replicate 2 AB.b ∈ C)
    (hpairs : oneAPairs C 4 = [(1, 0), (2, 2)]) :
    False := by
  obtain ⟨P, Q, hPp, hQp, hP0, hQ0, heq⟩ := reutenauer_factorization_fps hC hCfin
  obtain ⟨m, _, _, _, hm_uniq, _, hij_iff, _⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hcap
  have hm_eq : 2 = m := hm_uniq 2 (by decide) hm_mem
  subst hm_eq
  obtain ⟨hd1, he1⟩ := one_le_bDeg_of_X2 hC hCfin hX2 hPp hQp hP0 hQ0 heq
  have hde := bDeg_sum_add_one_le hC hCfin hPp hQp hP0 hQ0 heq hcap
  have hconv := aLayer_zero_conv_eq (by decide : 1 ≤ 2)
    (aLayer_zero_eq hC.isCode (by decide) hm_mem hm_uniq heq)
  have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
      if (i, j) ∈ ([(1, 0), (2, 2)] : List (ℕ × ℕ)) then 1 else 0 := by
    intro i j
    by_cases hmem : (i, j) ∈ ([(1, 0), (2, 2)] : List (ℕ × ℕ))
    · rw [ite_eq_left hmem]; exact FPS.char_coeff_mem ((hij_iff (i, j)).mpr (by rw [hpairs]; exact hmem))
    · rw [ite_eq_right hmem]; exact FPS.char_coeff_not_mem (fun h => hmem (by rw [← hpairs]; exact (hij_iff (i, j)).mp h))
  have hP_le2 : bDeg P ≤ 2 := by omega
  have hQ_le2 : bDeg Q ≤ 2 := by omega
  have h0_split : (aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1) ∨
      (aLayer P 0 = 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1) := by
    by_cases hP1 : bDeg P ≤ 1
    · exact rank0_m2_de12 hPp hQp hP0 hQ0 hP1 hQ_le2 hconv
    · exact rank0_m2_de21 hPp hQp hP0 hQ0 hP_le2 (by omega) hconv
  rcases h0_split with ⟨hP0_eq, hQ0_eq⟩ | ⟨hP0_eq, hQ0_eq⟩
  · have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k ≤ 1 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      rcases k with _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      cases k <;> simp [one_coeff]
    by_cases hP1_deg : bDeg P = 1
    · by_cases hQ2_deg : bDeg Q = 2
      · have hp_hi : ∀ i j, 1 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
          fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
        have hq_hi : ∀ i j, 2 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
          fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
        have eq_at := aLayer_one_char_bayonet_eq P Q heq
        have e00 := eq_at 0 0; have e01 := eq_at 0 1; have e02 := eq_at 0 2; have e03 := eq_at 0 3
        have e10 := eq_at 1 0; have e11 := eq_at 1 1; have e12 := eq_at 1 2
        have e20 := eq_at 2 0; have e21 := eq_at 2 1; have e22 := eq_at 2 2
        simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
          hp_hi 0 2 (by decide), hp_hi 0 3 (by decide), hp_hi 1 1 (by decide), hp_hi 1 2 (by decide),
          hp_hi 2 0 (by decide), hp_hi 2 1 (by decide), hp_hi 2 2 (by decide),
          hq_hi 0 3 (by decide), hq_hi 1 2 (by decide), hq_hi 2 1 (by decide),
          hq_hi 2 2 (by decide)] at e00 e01 e02 e03 e10 e11 e12 e20 e21 e22
        norm_num at e00 e01 e02 e03 e10 e11 e12 e20 e21 e22
        have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 1 := by linarith
        have hq02 : Q.coeff (bayonetWord AB.b AB.a 0 2) = 1 := by linarith
        have htop := (bLayer_top_eq hCfin hPp hQp heq).1
        have hmul := bLayer_top_single_b_mul_coeff P Q (bDeg P) (bDeg Q)
          (u := [AB.a, AB.b]) (v := [AB.a, AB.b, AB.b]) (by simp [hP1_deg]) (by simp [hQ2_deg])
        have hcoeff : (FPS.char C : FPS AB ℤ).coeff [AB.a, AB.b, AB.b, AB.a, AB.b, AB.b] = 1 := by
          have hbw : bCount [AB.a, AB.b, AB.b, AB.a, AB.b, AB.b] = bDeg P + bDeg Q + 1 := by
            simp [bCount, hP1_deg, hQ2_deg]
          have htop_c := congrArg (fun H : FPS AB ℤ => H.coeff [AB.a, AB.b, AB.b, AB.a, AB.b, AB.b]) htop
          rw [bLayer_coeff, ite_eq_left hbw] at htop_c
          rw [htop_c]
          have hseq : [AB.a, AB.b] ++ [AB.b] ++ [AB.a, AB.b, AB.b] =
              [AB.a, AB.b, AB.b, AB.a, AB.b, AB.b] := rfl
          rw [← hseq, hmul]
          have hp01' : P.coeff [AB.a, AB.b] = 1 := by simpa [bayonetWord] using hp01
          have hq02' : Q.coeff [AB.a, AB.b, AB.b] = 1 := by simpa [bayonetWord] using hq02
          rw [hp01', hq02', mul_one]
        have hmem_word : [AB.a, AB.b, AB.b, AB.a, AB.b, AB.b] ∈ C := by
          by_contra hnot
          have := FPS.char_coeff_not_mem hnot (R := ℤ)
          omega
        have hsub : ({w | w ∈ [AB.a, AB.b, AB.b, AB.a, AB.b, AB.b] :: [AB.b, AB.b] :: X2} : Set (List AB)) ⊆ C := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hmem_word
          · rcases List.mem_cons.mp hw' with rfl | hwX
            · exact hm_mem
            · exact hX2 hwX
        exact not_isCode_of_verifyUDFail check_m2_22_fail (isCode_subset hC.isCode hsub)
      · have hQ1_deg : bDeg Q = 1 := by omega
        have hp_hi : ∀ i j, 2 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
          fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
        have hq_hi : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
          fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
        have eq_at := aLayer_one_char_bayonet_eq P Q heq
        have e22 := eq_at 2 2
        simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
          hp_hi 2 1 (by decide), hp_hi 2 2 (by decide),
          hq_hi 0 2 (by decide), hq_hi 1 2 (by decide), hq_hi 2 2 (by decide)] at e22
        norm_num at e22
    · have hP2_deg : bDeg P = 2 := by omega
      have hQ1_deg : bDeg Q = 1 := by omega
      have hp_hi : ∀ i j, 2 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
      have hq_hi : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
      have eq_at := aLayer_one_char_bayonet_eq P Q heq
      have e22 := eq_at 2 2
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 2 1 (by decide), hp_hi 2 2 (by decide),
        hq_hi 0 2 (by decide), hq_hi 1 2 (by decide), hq_hi 2 2 (by decide)] at e22
      norm_num at e22
  · have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      cases k <;> simp [one_coeff]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k ≤ 1 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      rcases k with _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have hp_hi : ∀ i j, 2 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
    have hq_hi : ∀ i j, 2 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
      fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
    have eq_at := aLayer_one_char_bayonet_eq P Q heq
    have e00 := eq_at 0 0
    have e10 := eq_at 1 0
    have e22 := eq_at 2 2
    have e20 := eq_at 2 0
    have e12 := eq_at 1 2
    have e02 := eq_at 0 2
    have e04 := eq_at 0 4
    simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
      hp_hi 2 1 (by decide), hp_hi 2 2 (by decide), hp_hi 1 2 (by decide), hp_hi 0 4 (by decide),
      hq_hi 1 2 (by decide), hq_hi 2 2 (by decide), hq_hi 0 4 (by decide)]
      at e00 e10 e22 e20 e12 e02 e04
    norm_num at e00 e10 e22 e20 e12 e02 e04
    by_cases hP1_deg : bDeg P ≤ 1
    · have hp_hi1 : ∀ i j, 1 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
      rw [hp_hi1 2 0 (by decide)] at e22
      linarith
    · have hQ1_deg : bDeg Q ≤ 1 := by omega
      have hq_hi1 : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
      simp only [hq_hi1 2 0 (by decide), hq_hi1 0 2 (by decide)] at e00 e10 e22 e20 e12 e02 e04
      linarith

/-- Rank-0/1 classification for `cap = 4, m = 2` with `d + e = 3`, giving the exact four
branches A, B, C, D of Theorem 8 (`t:cap`). -/
theorem cap4_m2_branches_of_sum_eq_3 {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) (hcap : ∀ w ∈ C, bCount w ≤ 4)
    (hm_mem : List.replicate 2 AB.b ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hsum3 : bDeg P + bDeg Q = 3) :
    oneAPairs C 4 = [(1, 0), (2, 1)] ∧
    ((bDeg P = 2 ∧ bDeg Q = 1 ∧ aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 ∧
        aLayer P 1 = FPS.single [AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a, AB.b] 1) ∨
     (bDeg P = 2 ∧ bDeg Q = 1 ∧ aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 ∧
        aLayer P 1 = FPS.single [AB.b, AB.b, AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a] 1) ∨
     (bDeg P = 1 ∧ bDeg Q = 2 ∧ aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 ∧
        aLayer P 1 = FPS.single [AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a, AB.b] 1) ∨
     (bDeg P = 1 ∧ bDeg Q = 2 ∧ aLayer P 0 = 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1 ∧
        aLayer P 1 = 0 ∧
        aLayer Q 1 = FPS.single [AB.a] 1 + FPS.single [AB.a, AB.b] 1 +
          FPS.single [AB.b, AB.a, AB.b] 1)) := by
  obtain ⟨m, _, _, _, hm_uniq, hcand, hij_iff, hcode⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hcap
  have hm_eq : 2 = m := hm_uniq 2 (by decide) hm_mem
  subst hm_eq
  have hpairs : oneAPairs C 4 = [(1, 0), (2, 1)] := by
    rcases census_cap4_m2_cand hcand hcode with h | h
    · exact h
    · exact False.elim (cap4_m2_22_impossible hC hCfin hX2 hcap hm_mem h)
  obtain ⟨hd1, he1⟩ := one_le_bDeg_of_X2 hC hCfin hX2 hPp hQp hP0 hQ0 heq
  have htop := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
  have hconv := aLayer_zero_conv_eq (by decide : 1 ≤ 2)
    (aLayer_zero_eq hC.isCode (by decide) hm_mem hm_uniq heq)
  have hc_mem : ∀ i j, (FPS.char C : FPS AB ℤ).coeff (bayonetWord AB.b AB.a i j) =
      if (i, j) ∈ ([(1, 0), (2, 1)] : List (ℕ × ℕ)) then 1 else 0 := by
    intro i j
    by_cases hmem : (i, j) ∈ ([(1, 0), (2, 1)] : List (ℕ × ℕ))
    · rw [ite_eq_left hmem]; exact FPS.char_coeff_mem ((hij_iff (i, j)).mpr (by rw [hpairs]; exact hmem))
    · rw [ite_eq_right hmem]; exact FPS.char_coeff_not_mem (fun h => hmem (by rw [← hpairs]; exact (hij_iff (i, j)).mp h))
  refine ⟨hpairs, ?_⟩
  have hP_le2 : bDeg P ≤ 2 := by omega
  have hQ_le2 : bDeg Q ≤ 2 := by omega
  have h0_split : (aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1) ∨
      (aLayer P 0 = 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1) := by
    by_cases hP1 : bDeg P ≤ 1
    · exact rank0_m2_de12 hPp hQp hP0 hQ0 hP1 hQ_le2 hconv
    · exact rank0_m2_de21 hPp hQp hP0 hQ0 hP_le2 (by omega) hconv
  rcases h0_split with ⟨hP0_eq, hQ0_eq⟩ | ⟨hP0_eq, hQ0_eq⟩
  · have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k ≤ 1 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      rcases k with _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      cases k <;> simp [one_coeff]
    by_cases hP2 : bDeg P = 2
    · have hQ1 : bDeg Q = 1 := by omega
      have hp_hi : ∀ i j, 2 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
      have hq_hi : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
      have eq_at := aLayer_one_char_bayonet_eq P Q heq
      have e00 := eq_at 0 0; have e01 := eq_at 0 1; have e02 := eq_at 0 2
      have e10 := eq_at 1 0; have e11 := eq_at 1 1; have e12 := eq_at 1 2
      have e20 := eq_at 2 0; have e21 := eq_at 2 1
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 1 2 (by decide), hp_hi 2 1 (by decide),
        hq_hi 0 2 (by decide), hq_hi 1 1 (by decide), hq_hi 1 2 (by decide),
        hq_hi 2 0 (by decide), hq_hi 2 1 (by decide)] at e00 e01 e02 e10 e11 e12 e20 e21
      norm_num at e00 e01 e02 e10 e11 e12 e20 e21
      have hq01_01 : Q.coeff (bayonetWord AB.b AB.a 0 1) = 0 ∨
          Q.coeff (bayonetWord AB.b AB.a 0 1) = 1 := by
        have h := htop.2 (bayonetWord AB.b AB.a 0 1)
        rw [bLayer_coeff, ite_eq_left (by simp [hQ1])] at h
        exact h
      have hP1_sum := aLayer_one_eq_sum_single hPp (by omega : bDeg P ≤ 2)
      have hQ1_sum := aLayer_one_eq_sum_single hQp (by omega : bDeg Q ≤ 1)
      rcases hq01_01 with hq01 | hq01
      · right; left
        have hp00 : P.coeff (bayonetWord AB.b AB.a 0 0) = 0 := by linarith
        have hp10 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
        have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 0 := by linarith
        have hp20 : P.coeff (bayonetWord AB.b AB.a 2 0) = 1 := by linarith
        have hp11 : P.coeff (bayonetWord AB.b AB.a 1 1) = 0 := by linarith
        have hp02 : P.coeff (bayonetWord AB.b AB.a 0 2) = 0 := by linarith
        have hq00 : Q.coeff (bayonetWord AB.b AB.a 0 0) = 1 := by linarith
        have hq10 : Q.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          hp00, hp10, hp01, hp20, hp11, hp02, hq00, hq10, hq01, FPS.single_zero, add_zero] at hP1_sum hQ1_sum
        refine ⟨hP2, hQ1, hP0_eq, hQ0_eq, ?_, ?_⟩
        · simpa [bayonetWord] using hP1_sum
        · simpa [bayonetWord] using hQ1_sum
      · left
        have hp00 : P.coeff (bayonetWord AB.b AB.a 0 0) = 1 := by linarith
        have hp10 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
        have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 0 := by linarith
        have hp20 : P.coeff (bayonetWord AB.b AB.a 2 0) = 0 := by linarith
        have hp11 : P.coeff (bayonetWord AB.b AB.a 1 1) = 0 := by linarith
        have hp02 : P.coeff (bayonetWord AB.b AB.a 0 2) = 0 := by linarith
        have hq00 : Q.coeff (bayonetWord AB.b AB.a 0 0) = 0 := by linarith
        have hq10 : Q.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          hp00, hp10, hp01, hp20, hp11, hp02, hq00, hq10, hq01, FPS.single_zero, add_zero] at hP1_sum hQ1_sum
        refine ⟨hP2, hQ1, hP0_eq, hQ0_eq, ?_, ?_⟩
        · simpa [bayonetWord] using hP1_sum
        · simpa [bayonetWord] using hQ1_sum
    · have hP1 : bDeg P = 1 := by omega
      have hQ2 : bDeg Q = 2 := by omega
      right; right; left
      have hp_hi : ∀ i j, 1 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
      have hq_hi : ∀ i j, 2 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
      have eq_at := aLayer_one_char_bayonet_eq P Q heq
      have e00 := eq_at 0 0; have e01 := eq_at 0 1; have e02 := eq_at 0 2; have e03 := eq_at 0 3
      have e10 := eq_at 1 0; have e11 := eq_at 1 1; have e12 := eq_at 1 2
      have e20 := eq_at 2 0; have e21 := eq_at 2 1; have e22 := eq_at 2 2; have e30 := eq_at 3 0
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 0 2 (by decide), hp_hi 0 3 (by decide), hp_hi 1 1 (by decide), hp_hi 1 2 (by decide),
        hp_hi 2 0 (by decide), hp_hi 2 1 (by decide), hp_hi 2 2 (by decide), hp_hi 3 0 (by decide),
        hq_hi 0 3 (by decide), hq_hi 1 2 (by decide), hq_hi 2 1 (by decide),
        hq_hi 2 2 (by decide), hq_hi 3 0 (by decide)] at e00 e01 e02 e03 e10 e11 e12 e20 e21 e22 e30
      norm_num at e00 e01 e02 e03 e10 e11 e12 e20 e21 e22 e30
      have hp00 : P.coeff (bayonetWord AB.b AB.a 0 0) = 1 := by linarith
      have hp10 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
      have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 0 := by linarith
      have hq00 : Q.coeff (bayonetWord AB.b AB.a 0 0) = 0 := by linarith
      have hq10 : Q.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
      have hq01 : Q.coeff (bayonetWord AB.b AB.a 0 1) = 1 := by linarith
      have hq20 : Q.coeff (bayonetWord AB.b AB.a 2 0) = 0 := by linarith
      have hq11 : Q.coeff (bayonetWord AB.b AB.a 1 1) = 0 := by linarith
      have hq02 : Q.coeff (bayonetWord AB.b AB.a 0 2) = 0 := by linarith
      have hP1_sum := aLayer_one_eq_sum_single hPp (by omega : bDeg P ≤ 1)
      have hQ1_sum := aLayer_one_eq_sum_single hQp (by omega : bDeg Q ≤ 2)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hp00, hp10, hp01, hq00, hq10, hq01, hq20, hq11, hq02, FPS.single_zero, add_zero] at hP1_sum hQ1_sum
      refine ⟨hP1, hQ2, hP0_eq, hQ0_eq, ?_, ?_⟩
      · simpa [bayonetWord] using hP1_sum
      · simpa [bayonetWord] using hQ1_sum
  · have hp0_val : ∀ k, P.coeff (List.replicate k AB.b) = if k = 0 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hP0_eq k]
      cases k <;> simp [one_coeff]
    have hq0_val : ∀ k, Q.coeff (List.replicate k AB.b) = if k ≤ 1 then 1 else 0 := fun k => by
      rw [pure_b_coeff_of_aLayer_eq hQ0_eq k]
      rcases k with _ | _ | k <;> simp [FPS.single_coeff, List.replicate_succ]
    by_cases hP2 : bDeg P = 2
    · exfalso
      have hQ1 : bDeg Q = 1 := by omega
      have hp_hi : ∀ i j, 2 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
      have hq_hi : ∀ i j, 1 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
      have e21 := aLayer_one_char_bayonet_eq P Q heq 2 1
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 2 1 (by decide),
        hq_hi 1 1 (by decide), hq_hi 2 1 (by decide)] at e21
      norm_num at e21
    · have hP1 : bDeg P = 1 := by omega
      have hQ2 : bDeg Q = 2 := by omega
      right; right; right
      have hp_hi : ∀ i j, 1 < i + j → P.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hPp (by omega) hij
      have hq_hi : ∀ i j, 2 < i + j → Q.coeff (bayonetWord AB.b AB.a i j) = 0 :=
        fun i j hij => coeff_bayonet_eq_zero_of_bDeg_lt hQp (by omega) hij
      have eq_at := aLayer_one_char_bayonet_eq P Q heq
      have e00 := eq_at 0 0; have e01 := eq_at 0 1; have e02 := eq_at 0 2; have e03 := eq_at 0 3
      have e10 := eq_at 1 0; have e11 := eq_at 1 1; have e12 := eq_at 1 2
      have e20 := eq_at 2 0; have e21 := eq_at 2 1
      simp only [hc_mem, hp0_val, hq0_val, Finset.sum_range_succ, Finset.sum_range_zero,
        hp_hi 0 2 (by decide), hp_hi 0 3 (by decide), hp_hi 1 1 (by decide), hp_hi 1 2 (by decide),
        hp_hi 2 0 (by decide), hp_hi 2 1 (by decide),
        hq_hi 0 3 (by decide), hq_hi 1 2 (by decide), hq_hi 2 1 (by decide)] at e00 e01 e02 e03 e10 e11 e12 e20 e21
      norm_num at e00 e01 e02 e03 e10 e11 e12 e20 e21
      have hp10_01 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 ∨
          P.coeff (bayonetWord AB.b AB.a 1 0) = 1 := by
        have h := htop.1 (bayonetWord AB.b AB.a 1 0)
        rw [bLayer_coeff, ite_eq_left (by simp [hP1])] at h
        exact h
      have hq02_01 : Q.coeff (bayonetWord AB.b AB.a 0 2) = 0 ∨
          Q.coeff (bayonetWord AB.b AB.a 0 2) = 1 := by
        have h := htop.2 (bayonetWord AB.b AB.a 0 2)
        rw [bLayer_coeff, ite_eq_left (by simp [hQ2])] at h
        exact h
      have hq02_zero : Q.coeff (bayonetWord AB.b AB.a 0 2) = 0 := by
        have hpq : P.coeff (bayonetWord AB.b AB.a 1 0) + Q.coeff (bayonetWord AB.b AB.a 0 2) = 0 := by
          linarith
        rcases hp10_01 with h1 | h1 <;> rcases hq02_01 with h2 | h2 <;> omega
      have hp00 : P.coeff (bayonetWord AB.b AB.a 0 0) = 0 := by linarith
      have hp10 : P.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
      have hp01 : P.coeff (bayonetWord AB.b AB.a 0 1) = 0 := by linarith
      have hq00 : Q.coeff (bayonetWord AB.b AB.a 0 0) = 1 := by linarith
      have hq10 : Q.coeff (bayonetWord AB.b AB.a 1 0) = 0 := by linarith
      have hq01 : Q.coeff (bayonetWord AB.b AB.a 0 1) = 1 := by linarith
      have hq20 : Q.coeff (bayonetWord AB.b AB.a 2 0) = 0 := by linarith
      have hq11 : Q.coeff (bayonetWord AB.b AB.a 1 1) = 1 := by linarith
      have hP1_sum := aLayer_one_eq_sum_single hPp (by omega : bDeg P ≤ 1)
      have hQ1_sum := aLayer_one_eq_sum_single hQp (by omega : bDeg Q ≤ 2)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hp00, hp10, hp01, hq00, hq10, hq01, hq20, hq11, hq02_zero, FPS.single_zero, add_zero] at hP1_sum hQ1_sum
      refine ⟨hP1, hQ2, hP0_eq, hQ0_eq, ?_, ?_⟩
      · exact hP1_sum
      · simpa [bayonetWord, add_assoc] using hQ1_sum

theorem cap4_m2_classification {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) (hcap : ∀ w ∈ C, bCount w ≤ 4)
    (hm_mem : List.replicate 2 AB.b ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) :
    oneAPairs C 4 = [(1, 0), (2, 1)] ∧
    ((bDeg P = 1 ∧ bDeg Q = 1 ∧ aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 ∧
        aLayer P 1 = FPS.single [AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a, AB.b] 1) ∨
     (bDeg P = 2 ∧ bDeg Q = 1 ∧ aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 ∧
        aLayer P 1 = FPS.single [AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a, AB.b] 1) ∨
     (bDeg P = 2 ∧ bDeg Q = 1 ∧ aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 ∧
        aLayer P 1 = FPS.single [AB.b, AB.b, AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a] 1) ∨
     (bDeg P = 1 ∧ bDeg Q = 2 ∧ aLayer P 0 = 1 + FPS.single [AB.b] 1 ∧ aLayer Q 0 = 1 ∧
        aLayer P 1 = FPS.single [AB.a] 1 ∧ aLayer Q 1 = FPS.single [AB.a, AB.b] 1) ∨
     (bDeg P = 1 ∧ bDeg Q = 2 ∧ aLayer P 0 = 1 ∧ aLayer Q 0 = 1 + FPS.single [AB.b] 1 ∧
        aLayer P 1 = 0 ∧
        aLayer Q 1 = FPS.single [AB.a] 1 + FPS.single [AB.a, AB.b] 1 +
          FPS.single [AB.b, AB.a, AB.b] 1)) := by
  obtain ⟨hd1, he1⟩ := one_le_bDeg_of_X2 hC hCfin hX2 hPp hQp hP0 hQ0 heq
  have hde := bDeg_sum_add_one_le hC hCfin hPp hQp hP0 hQ0 heq hcap
  by_cases hsum3 : bDeg P + bDeg Q = 3
  · obtain ⟨hpairs, hbr⟩ :=
      cap4_m2_branches_of_sum_eq_3 hC hCfin hX2 hcap hm_mem hPp hQp hP0 hQ0 heq hsum3
    exact ⟨hpairs, Or.inr hbr⟩
  · have hP1 : bDeg P = 1 := by omega
    have hQ1 : bDeg Q = 1 := by omega
    have hcap3 : ∀ w ∈ C, bCount w ≤ 3 := by
      intro w hw
      by_contra hlt
      have hC0 : (bLayer (FPS.char C : FPS AB ℤ) (bCount w)).coeff w = 0 := by
        rw [(bLayer_top_eq hCfin hPp hQp heq).2 (bCount w) (by omega), zero_coeff]
      rw [bLayer_coeff, ite_eq_left rfl, FPS.char_coeff_mem hw] at hC0
      omega
    obtain ⟨_, _, _, _, hP0_eq, hQ0_eq, hP1_eq, hQ1_eq⟩ :=
      cap3_m2_classification hC hCfin hX2 hcap3 hPp hQp hP0 hQ0 heq
    obtain ⟨m, _, _, _, hm_uniq, hcand, _, hcode⟩ :=
      exists_b_power_and_oneAPairs hC hCfin hX2 hcap
    have hm_eq : 2 = m := hm_uniq 2 (by decide) hm_mem
    subst hm_eq
    have hpairs : oneAPairs C 4 = [(1, 0), (2, 1)] := by
      rcases census_cap4_m2_cand hcand hcode with h | h
      · exact h
      · exact False.elim (cap4_m2_22_impossible hC hCfin hX2 hcap hm_mem h)
    exact ⟨hpairs, Or.inl ⟨hP1, hQ1, hP0_eq, hQ0_eq, hP1_eq, hQ1_eq⟩⟩

end Rank0And1Classifications

end ShorAndStrongTriangle
