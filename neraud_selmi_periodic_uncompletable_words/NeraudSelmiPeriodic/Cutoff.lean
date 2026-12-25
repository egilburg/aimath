module

public import NeraudSelmiPeriodic.LinearExcess

@[expose] public section

/-! The height-87 endpoint of the binary lift in Appendix B. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace NeraudSelmiPeriodic

private def firstTokens : List (List Bool) :=
  [[false, true, true, false, false, false, false, false, false, false], [false, true, true, false, false, false, false, false, false, false], [false, true, true, false, false, false, false, false, false, false], [false, true, true, false, false, false, false, false, false, false], [true, true, true, false, false, false, false, false, false], [false, false, true, true, false, false, false, false, false]]

private def secondTokens : List (List Bool) :=
  [[false, false, true, true, true, false, false, false, false], [false, false, false, true, true, true, false, false, false], [false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false]]

private theorem tokenList_mem_liftCode (k : ℕ) (ys : List (List Bool))
    (h : ∀ y ∈ ys, y.length = yTargetLen (liftDelta (liftL k)) (liftM (liftL k)) y)
    (hp : ys.map yProj ∈ seedDict) : ys.flatten ∈ liftCode k := by
  have hx : ys.flatten ∈ liftCode0 (liftDelta (liftL k)) (liftM (liftL k)) := by
    rw [mem_liftCode0_iff]
    exact ⟨ys, fun y hy => (mem_yCode_iff y).2 (h y hy), hp, rfl⟩
  by_cases hj : liftJ k = 0
  · simpa only [liftCode, hj, ↓reduceIte] using hx
  · have h' : ys.flatten ∈ insert
        (liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) ++ List.replicate (liftJ k) false)
        (liftCode0 (liftDelta (liftL k)) (liftM (liftL k))) := Finset.mem_insert_of_mem hx
    simpa only [liftCode, hj, ↓reduceIte] using h'

private theorem root_prefix_of_two_tokens (k : ℕ) (left right : List (List Bool))
    (hl : ∀ y ∈ left, y.length = yTargetLen (liftDelta (liftL k)) (liftM (liftL k)) y)
    (hr : ∀ y ∈ right, y.length = yTargetLen (liftDelta (liftL k)) (liftM (liftL k)) y)
    (hpl : left.map yProj ∈ seedDict)
    (hpr : right.map yProj ∈ seedDict)
    (s : List Bool) (hs : liftRoot k ++ s = left.flatten ++ right.flatten) :
    liftRoot k ∈ Pref (WordMonoid (liftCode k : Set (List Bool))) := by
  refine ⟨s, [left.flatten, right.flatten], ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Finset.mem_coe.mpr (tokenList_mem_liftCode k left hl hpl)
    · have eq : x = right.flatten := List.mem_singleton.mp hx
      rw [eq]
      exact Finset.mem_coe.mpr (tokenList_mem_liftCode k right hr hpr)
  · simpa using hs.symm

/-- At height 87, appending 25 zeroes completes the proposed root to two lift codewords. -/
theorem liftRoot_87_prefix_readable :
    liftRoot 87 ∈ Pref (WordMonoid (liftCode 87 : Set (List Bool))) := by
  have hl : ∀ y ∈ firstTokens, y.length = yTargetLen 1 9 y := by
    simp only [firstTokens, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    decide
  have hr : ∀ y ∈ secondTokens, y.length = yTargetLen 1 9 y := by
    simp only [secondTokens, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    decide
  exact root_prefix_of_two_tokens 87 firstTokens secondTokens hl hr
    (mem_seedDict_iff.mpr (by decide)) (mem_seedDict_iff.mpr (by decide))
    (List.replicate 25 false) (by rfl)

/-- 88 is the least onset that works at every subsequent height for this construction. -/
theorem liftConstruction_cutoff :
    (∀ k, 88 ≤ k → liftRoot k ∉ Pref (WordMonoid (liftCode k : Set (List Bool)))) ∧
    (∀ h, (∀ k, h ≤ k → liftRoot k ∉ Pref (WordMonoid (liftCode k : Set (List Bool)))) →
      88 ≤ h) := by
  refine ⟨fun _ hk => liftRoot_not_mem_pref hk, ?_⟩
  intro h hw
  by_contra h88
  exact hw 87 (by omega) liftRoot_87_prefix_readable

end NeraudSelmiPeriodic
