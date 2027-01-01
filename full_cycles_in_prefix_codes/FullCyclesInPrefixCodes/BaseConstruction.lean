module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.ThreeCycleGen
public import FullCyclesInPrefixCodes.CodeFoundations
public import Mathlib.GroupTheory.Solvable

@[expose] public section

set_option autoImplicit false

/-!
# Binary prefix code family in degree `2k` for odd `k ≥ 3` (§§4–7)

Formalizes `baseDFA hk v` for odd `k ≥ 3` and `v ∈ {base, simple, symm}`:
- Timeout `T_i` and transition maps `h_j` on `Fin (4 * k)` (Section 4).
- Equation (2): `0 ≤ j < T_i → h_j(i) = 0 ∨ i < h_j(i)`, hence `EventuallyReturns` and
  `firstReturns (baseDFA hk v)` is a finite maximal prefix code (Section 5).
- Return-alignment identity `h_{T_i + j}(i) = h_j(0)` for all `j ≥ 0` (Section 5.1).
- Exact letter orders `m_a = 8k` and `m_b = 4k`.
- Minimal image `F = A ∪ D` of size `2k` (attained by `b a^5 b`), evenness of all
  transitions before `ρ` on the four ordered column pairs `(A, D), (B, A), (C, B), (D, C)`
  (Section 6.1).
- Exact groups for `k = 3` (`base`: order 36 solvable even stabilizer of two triples;
  `simple`: `Alt_6`, order 360; `symm`: `Sym_6`, order 720; explicit `a^5 b` actions)
  and for all odd `k ≥ 3` (`simple`: `Alt_{2k}`; `symm`: `Sym_{2k}`) (Sections 6.2–7).
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### The three variants of `ρ` -/

inductive BaseVariant : Type
  | base
  | simple
  | symm
  deriving DecidableEq, Repr

/-- The permutation `ρ` applied on `j = 5` (positions `7, 11, 8` are `D_1, D_2, A_2`). -/
def baseRho (v : BaseVariant) (q : ℕ) : ℕ :=
  match v with
  | .base => q
  | .simple =>
      if q = 7 then 11 else if q = 11 then 8 else if q = 8 then 7 else q
  | .symm =>
      if q = 7 then 8 else if q = 8 then 7 else q

theorem baseRho_lt {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) {q : ℕ} (hq : q < 4 * k) :
    baseRho v q < 4 * k := by
  cases v with
  | base => exact hq
  | simple =>
    dsimp [baseRho]
    split_ifs <;> omega
  | symm =>
    dsimp [baseRho]
    split_ifs <;> omega

theorem baseRho_of_ne (v : BaseVariant) {q : ℕ}
    (h7 : q ≠ 7) (h8 : q ≠ 8) (h11 : q ≠ 11) : baseRho v q = q := by
  cases v with
  | base => rfl
  | simple => simp [baseRho, h7, h8, h11]
  | symm => simp [baseRho, h7, h8]

/-! ### Timeout `T_i` and maps `h_j` (§4) -/

/-- `T_i`: number of `a`-steps from `(i, 0)` until the first visit to `0`. -/
def baseTimeout (k i : ℕ) : ℕ :=
  8 * (k - i / 4) - (if i % 4 = 0 then 0 else 4 + i % 4)

theorem baseTimeout_pos {k i : ℕ} (hi : i < 4 * k) : 0 < baseTimeout k i := by
  unfold baseTimeout
  have hx : i / 4 < k := by omega
  have hc : i % 4 < 4 := Nat.mod_lt _ (by omega)
  by_cases h0 : i % 4 = 0 <;> simp only [h0, ite_true, ite_false] <;> omega

theorem baseTimeout_le {k i : ℕ} : baseTimeout k i ≤ 8 * k := by
  unfold baseTimeout
  by_cases h0 : i % 4 = 0 <;> simp only [h0, ite_true, ite_false] <;> omega

/-- Swap `0` and `1` on `0 ≤ x < k`. -/
def swapT (x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then 0 else x

/-- Swap `0` and `k - 1` on `0 ≤ x < k`. -/
def swapU (k x : ℕ) : ℕ :=
  if x = 0 then k - 1 else if x = k - 1 then 0 else x

/-- Raw table entry for `j ∈ {4, 5, 6, 7, 8, 12, 13}` before applying `ρ`. -/
def baseTableRaw (k i j : ℕ) : ℕ :=
  let x := i / 4
  let c := i % 4
  let y := swapT x
  let z := swapU k x
  let out (d r : ℕ) (x' : ℕ) : ℕ := 4 * ((x' + r) % k) + d
  match j, c with
  | 4, 0 => out 3 0 x
  | 4, 1 => out 2 1 y
  | 4, 2 => out 3 1 y
  | 4, 3 => out 0 2 y
  | 5, 0 => out 0 1 x
  | 5, 1 => out 3 1 y
  | 5, 2 => out 0 2 y
  | 5, 3 => out 3 1 x
  | 6, 0 => out 3 0 x
  | 6, 1 => out 0 2 x
  | 6, 2 => out 3 1 y
  | 6, 3 => out 0 2 y
  | 7, 0 => out 0 1 x
  | 7, 1 => out 3 1 y
  | 7, 2 => out 0 2 y
  | 7, 3 => out 3 1 x
  | 8, 0 => out 1 1 x
  | 8, 1 => out 0 2 y
  | 8, 2 => out 3 1 x
  | 8, 3 => out 0 2 x
  | 12, 0 => out 3 1 y
  | 12, 1 => out 2 2 x
  | 12, 2 => out 3 2 x
  | 12, 3 => out 0 3 x
  | 13, 0 => out 0 2 y
  | 13, 1 => out 3 2 x
  | 13, 2 => out 0 3 x
  | 13, 3 => out 3 2 z
  | _, _ => 0

/-- The unperturbed map `h_j^0(i)` (with `ρ = id`). -/
def baseH0 (k i j : ℕ) : ℕ :=
  if j ≤ 3 then (i + j + 1) % (4 * k)
  else if 9 ≤ j ∧ j ≤ 11 then (i + j - 3) % (4 * k)
  else if 14 ≤ j then baseH0 k ((i + 4) % (4 * k)) (j - 8)
  else baseTableRaw k i j
termination_by j

/-- The map `h_j(i)` including `ρ` at `j = 5`. -/
def baseH (k : ℕ) (v : BaseVariant) (i j : ℕ) : ℕ :=
  if j = 5 then baseRho v (baseH0 k i 5)
  else baseH0 k i j

theorem baseH_eq_baseH0_of_ne_five (k : ℕ) (v : BaseVariant) (i j : ℕ) (hj : j ≠ 5) :
    baseH k v i j = baseH0 k i j := by
  simp [baseH, hj]

theorem baseH_recurrence (k : ℕ) (v : BaseVariant) (i j : ℕ) (hj : 6 ≤ j) :
    baseH k v i (j + 8) = baseH k v ((i + 4) % (4 * k)) j := by
  have h1 : j + 8 ≠ 5 := by omega
  have h2 : j ≠ 5 := by omega
  rw [baseH_eq_baseH0_of_ne_five _ _ _ _ h1, baseH_eq_baseH0_of_ne_five _ _ _ _ h2]
  rw [baseH0]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [Nat.add_sub_cancel]

theorem baseTableRaw_lt {k i j : ℕ} (hk : 0 < k) : baseTableRaw k i j < 4 * k := by
  have hbound : ∀ (a d : ℕ), d < 4 → 4 * (a % k) + d < 4 * k := fun a d hd => by
    have := Nat.mod_lt a hk; omega
  have h0 : 0 < 4 * k := by omega
  have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  by_cases hj : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 12 ∨ j = 13
  · unfold baseTableRaw
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with hc | hc | hc | hc <;>
      simp only [hc] <;> exact hbound _ _ (by omega)
  · have hzero : baseTableRaw k i j = 0 := by
      unfold baseTableRaw
      have hne : j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 12 ∧ j ≠ 13 := by tauto
      rcases hc with hc | hc | hc | hc <;> simp only [hc]
      all_goals
        cases j with
        | zero => rfl
        | succ j1 => cases j1 with
          | zero => rfl
          | succ j2 => cases j2 with
            | zero => rfl
            | succ j3 => cases j3 with
              | zero => rfl
              | succ j4 => cases j4 with
                | zero => exact absurd rfl hne.1
                | succ j5 => cases j5 with
                  | zero => exact absurd rfl hne.2.1
                  | succ j6 => cases j6 with
                    | zero => exact absurd rfl hne.2.2.1
                    | succ j7 => cases j7 with
                      | zero => exact absurd rfl hne.2.2.2.1
                      | succ j8 => cases j8 with
                        | zero => exact absurd rfl hne.2.2.2.2.1
                        | succ j9 => cases j9 with
                          | zero => rfl
                          | succ j10 => cases j10 with
                            | zero => rfl
                            | succ j11 => cases j11 with
                              | zero => rfl
                              | succ j12 => cases j12 with
                                | zero => exact absurd rfl hne.2.2.2.2.2.1
                                | succ j13 => cases j13 with
                                  | zero => exact absurd rfl hne.2.2.2.2.2.2
                                  | succ _ => rfl
    rw [hzero]; exact h0

theorem baseH0_lt {k : ℕ} (hk : 0 < k) (i j : ℕ) : baseH0 k i j < 4 * k := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    rw [baseH0]
    split_ifs with h1 h2 h3
    · exact Nat.mod_lt _ (by omega)
    · exact Nat.mod_lt _ (by omega)
    · exact ih (j - 8) (by omega) _
    · exact baseTableRaw_lt hk

theorem baseH_lt {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) (i j : ℕ) :
    baseH k v i j < 4 * k := by
  unfold baseH
  split_ifs
  · exact baseRho_lt hk v (baseH0_lt (by omega) i 5)
  · exact baseH0_lt (by omega) i j

/-! ### States and complete DFA `baseDFA hk v` -/

/-- States `(i, j)` with `0 ≤ i < 4k` and `0 ≤ j < T_i`. -/
@[ext]
structure BaseState (k : ℕ) where
  i : ℕ
  hi : i < 4 * k
  j : ℕ
  hj : j < baseTimeout k i
  deriving DecidableEq

instance (k : ℕ) : Fintype (BaseState k) where
  elems :=
    (Finset.univ : Finset (Fin (4 * k) × Fin (8 * k))).filterMap
      (fun p => if hj : p.2.val < baseTimeout k p.1.val then
        some ⟨p.1.val, p.1.isLt, p.2.val, hj⟩ else none)
      (by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ b h1 h2
        dsimp only at h1 h2
        by_cases hj1 : j₁.val < baseTimeout k i₁.val <;>
          by_cases hj2 : j₂.val < baseTimeout k i₂.val <;>
          simp only [hj1, hj2, dite_true, dite_false, Option.mem_def, reduceCtorEq] at h1 h2
        have he := (Option.some.inj h1).trans (Option.some.inj h2).symm
        exact Prod.ext (Fin.ext (congrArg BaseState.i he)) (Fin.ext (congrArg BaseState.j he)))
  complete := by
    intro ⟨i, hi, j, hj⟩
    simp only [Finset.mem_filterMap, Finset.mem_univ, true_and]
    refine ⟨(⟨i, hi⟩, ⟨j, lt_of_lt_of_le hj baseTimeout_le⟩), ?_⟩
    simp [hj]

/-- Initial state `(0, 0)`. -/
def baseRoot {k : ℕ} (hk : 3 ≤ k) : BaseState k :=
  ⟨0, by omega, 0, baseTimeout_pos (by omega)⟩

/-- The complete binary DFA (`0 = a`, `1 = b`) of Section 4. -/
def baseDFA {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) : CompleteDFA (Fin 2) (BaseState k) where
  root := baseRoot hk
  step s a :=
    if a = 0 then
      if h : s.j + 1 < baseTimeout k s.i then
        ⟨s.i, s.hi, s.j + 1, h⟩
      else
        baseRoot hk
    else
      ⟨baseH k v s.i s.j, baseH_lt hk v s.i s.j, 0, baseTimeout_pos (baseH_lt hk v s.i s.j)⟩

/-! ### Equation (2): First-return inequality (§5) -/

theorem baseH0_eq_two {k : ℕ} (hk : 3 ≤ k) {i j : ℕ}
    (hi : i < 4 * k) (hj : j < baseTimeout k i) :
    baseH0 k i j = 0 ∨ i < baseH0 k i j := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    by_cases h14 : 14 ≤ j
    · have hi4 : i + 4 < 4 * k := by
        unfold baseTimeout at hj
        by_cases h0 : i % 4 = 0 <;> simp only [h0, ite_true, ite_false] at hj <;> omega
      have hj8 : j - 8 < baseTimeout k (i + 4) := by
        unfold baseTimeout at hj ⊢
        rw [show (i + 4) / 4 = i / 4 + 1 by omega, show (i + 4) % 4 = i % 4 by omega]
        by_cases h0 : i % 4 = 0 <;> simp only [h0, ite_true, ite_false] at hj ⊢ <;> omega
      have heq : baseH0 k i j = baseH0 k (i + 4) (j - 8) := by
        rw [baseH0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h14,
          Nat.mod_eq_of_lt hi4]
      rw [heq]
      rcases ih (j - 8) (by omega) hi4 hj8 with h0 | hgt
      · exact Or.inl h0
      · exact Or.inr (by omega)
    · push Not at h14
      rw [baseH0]
      by_cases hle3 : j ≤ 3
      · rw [ite_eq_left hle3]
        by_cases hlt : i + j + 1 < 4 * k
        · rw [Nat.mod_eq_of_lt hlt]; exact Or.inr (by omega)
        · left
          unfold baseTimeout at hj
          have h4k : i + j + 1 = 4 * k := by
            by_cases h0 : i % 4 = 0 <;> simp only [h0, ite_true, ite_false] at hj <;> omega
          rw [h4k, Nat.mod_self]
      · rw [ite_eq_right hle3]
        by_cases h911 : 9 ≤ j ∧ j ≤ 11
        · rw [ite_eq_left h911]
          by_cases hlt : i + j - 3 < 4 * k
          · rw [Nat.mod_eq_of_lt hlt]; exact Or.inr (by omega)
          · left
            unfold baseTimeout at hj
            have h4k : i + j - 3 = 4 * k := by
              by_cases h0 : i % 4 = 0 <;> simp only [h0, ite_true, ite_false] at hj <;> omega
            rw [h4k, Nat.mod_self]
        · rw [ite_eq_right h911, ite_eq_right (by omega)]
          have hj_cases : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 12 ∨ j = 13 := by omega
          have hc_cases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
          unfold baseTimeout at hj
          have hmod_le : ∀ (a : ℕ), a < k + 3 →
              (a < k ∧ a % k = a) ∨ (k ≤ a ∧ a % k = a - k) := fun a ha => by
            by_cases hlt : a < k
            · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
            · exact Or.inr ⟨by omega, by
                conv_lhs => rw [show a = k + (a - k) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]⟩
          have hfin : ∀ (d x' : ℕ),
              ((x' < k ∧ (4 * x' + d = 0 ∨ i < 4 * x' + d)) ∨
               (k ≤ x' ∧ x' < k + 3 ∧ (4 * (x' - k) + d = 0 ∨ i < 4 * (x' - k) + d))) →
              4 * (x' % k) + d = 0 ∨ i < 4 * (x' % k) + d := by
            intro d x' h
            rcases h with ⟨hlt, hor⟩ | ⟨hge, hlt, hor⟩
            · rwa [Nat.mod_eq_of_lt hlt]
            · rwa [show x' % k = x' - k by
                conv_lhs => rw [show x' = k + (x' - k) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
          have hfin0 : ∀ (x' : ℕ),
              ((x' < k ∧ (4 * x' = 0 ∨ i < 4 * x')) ∨
               (k ≤ x' ∧ x' < k + 3 ∧ (4 * (x' - k) = 0 ∨ i < 4 * (x' - k)))) →
              4 * (x' % k) = 0 ∨ i < 4 * (x' % k) := fun x' h => by
            simpa using hfin 0 x' (by simpa using h)
          have hcase_mod : ∀ (d a : ℕ), a < k + 3 →
              ((a < k ∧ (4 * a + d = 0 ∨ i < 4 * a + d)) ∨
               (k ≤ a ∧ (4 * (a - k) + d = 0 ∨ i < 4 * (a - k) + d))) →
              4 * (a % k) + d = 0 ∨ i < 4 * (a % k) + d := fun d a ha hor => by
            rcases hmod_le a ha with ⟨hlt, hm⟩ | ⟨hge, hm⟩
            · rw [hm]; exact hor.elim (fun h => h.2) (fun h => absurd hlt (not_lt.mpr h.1))
            · rw [hm]; exact hor.elim (fun h => absurd hge (not_le.mpr h.1)) (fun h => h.2)
          rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hc_cases with hc | hc | hc | hc
          all_goals
            simp only [baseTableRaw, hc, swapT, swapU, Nat.add_zero] at hj ⊢
            split_ifs at hj ⊢
            all_goals
              first
              | contradiction
              | exact Or.inl (by omega)
              | exact Or.inr (by omega)
              | (rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inr (by omega))
              | (rcases hmod_le (1 + 2) (by omega) with ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm] <;>
                   first | exact Or.inl (by omega) | exact Or.inr (by omega))
              | (rw [show k - 1 + 2 = k + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; exact Or.inr (by omega))
              | (rcases hmod_le (i / 4 + 1) (by omega) with ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm] <;>
                   first | exact Or.inl (by omega) | exact Or.inr (by omega))
              | (rcases hmod_le (i / 4 + 2) (by omega) with ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm] <;>
                   first | exact Or.inl (by omega) | exact Or.inr (by omega))
              | (rcases hmod_le (i / 4 + 3) (by omega) with ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm] <;>
                   first | exact Or.inl (by omega) | exact Or.inr (by omega))

theorem baseH_eq_two {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) {i j : ℕ}
    (hi : i < 4 * k) (hj : j < baseTimeout k i) :
    baseH k v i j = 0 ∨ i < baseH k v i j := by
  by_cases hj5 : j = 5
  · subst hj5
    have h0 := baseH0_eq_two hk hi hj
    simp only [baseH, ite_true]
    have hmod_eq : ∀ a m : ℕ, a < k + 2 → m < k → a % k = m → a = m ∨ a = k + m :=
      fun a m ha hm h => by
        by_cases hlt : a < k
        · left; rw [Nat.mod_eq_of_lt hlt] at h; exact h
        · right
          have hsub : a - k < k := by omega
          rw [show a = k + (a - k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hsub] at h
          omega
    have hpre7 : baseH0 k i 5 = 7 → i = 3 ∨ i = 5 := fun heq => by
      have h5 : baseH0 k i 5 = baseTableRaw k i 5 := by rw [baseH0]; simp
      rw [h5] at heq; unfold baseTableRaw at heq
      have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hc with hc | hc | hc | hc <;> simp only [hc, swapT] at heq
      · omega
      · split_ifs at heq
        · rw [Nat.mod_eq_of_lt (by omega : 2 < k)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at heq; omega
        · have := hmod_eq (i / 4 + 1) 1 (by omega) (by omega) (by omega); omega
      · omega
      · have := hmod_eq (i / 4 + 1) 1 (by omega) (by omega) (by omega); omega
    have hpre11 : baseH0 k i 5 = 11 → i = 1 ∨ i = 7 := fun heq => by
      have h5 : baseH0 k i 5 = baseTableRaw k i 5 := by rw [baseH0]; simp
      rw [h5] at heq; unfold baseTableRaw at heq
      have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hc with hc | hc | hc | hc <;> simp only [hc, swapT] at heq
      · omega
      · split_ifs at heq
        · rw [Nat.mod_eq_of_lt (by omega : 2 < k)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at heq; omega
        · have := hmod_eq (i / 4 + 1) 2 (by omega) (by omega) (by omega); omega
      · omega
      · have := hmod_eq (i / 4 + 1) 2 (by omega) (by omega) (by omega); omega
    have hpre8 : baseH0 k i 5 = 8 → i = 4 ∨ i = 6 := fun heq => by
      have h5 : baseH0 k i 5 = baseTableRaw k i 5 := by rw [baseH0]; simp
      rw [h5] at heq; unfold baseTableRaw at heq
      have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hc with hc | hc | hc | hc <;> simp only [hc, swapT] at heq
      · have := hmod_eq (i / 4 + 1) 2 (by omega) (by omega) (by omega); omega
      · omega
      · split_ifs at heq
        · by_cases hk3 : k = 3
          · subst hk3; norm_num at heq
          · rw [Nat.mod_eq_of_lt (by omega : 3 < k)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega : 2 < k)] at heq; omega
        · have := hmod_eq (i / 4 + 2) 2 (by omega) (by omega) (by omega); omega
      · omega
    cases v with
    | base => exact h0
    | simple =>
      dsimp only [baseRho]
      split_ifs with h7 h11 h8
      · exact Or.inr (by rcases hpre7 h7 with rfl | rfl <;> omega)
      · exact Or.inr (by rcases hpre11 h11 with rfl | rfl <;> omega)
      · exact Or.inr (by rcases hpre8 h8 with rfl | rfl <;> omega)
      · exact h0
    | symm =>
      dsimp only [baseRho]
      split_ifs with h7 h8
      · exact Or.inr (by rcases hpre7 h7 with rfl | rfl <;> omega)
      · exact Or.inr (by rcases hpre8 h8 with rfl | rfl <;> omega)
      · exact h0
  · rw [baseH_eq_baseH0_of_ne_five k v i j hj5]
    exact baseH0_eq_two hk hi hj

/-- Potential strictly decreases on every non-root transition, so `EventuallyReturns` holds! -/
theorem baseDFA_eventuallyReturns {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) :
    EventuallyReturns (baseDFA hk v) := by
  let B := 4 * k * (8 * k + 1) + 8 * k
  refine ⟨B, ?_⟩
  let pot (s : BaseState k) : ℕ := (4 * k - s.i) * (8 * k + 1) + (baseTimeout k s.i - s.j)
  have hpot_pos : ∀ s : BaseState k, 1 ≤ pot s := fun s => by
    have := s.hj; dsimp [pot]; omega
  have hpot_le : ∀ s : BaseState k, pot s ≤ B := fun s => by
    have h1 : 4 * k - s.i ≤ 4 * k := by omega
    have h2 : baseTimeout k s.i - s.j ≤ 8 * k := by have := baseTimeout_le (k := k) (i := s.i); omega
    dsimp [pot, B]
    have := Nat.mul_le_mul_right (8 * k + 1) h1
    omega
  have hstep_dec : ∀ (s : BaseState k) (a : Fin 2),
      (baseDFA hk v).step s a = baseRoot hk ∨ pot ((baseDFA hk v).step s a) < pot s := by
    intro s a
    fin_cases a
    · by_cases h : s.j + 1 < baseTimeout k s.i
      · right
        have hst : (baseDFA hk v).step s 0 = ⟨s.i, s.hi, s.j + 1, h⟩ := by
          simp [baseDFA, h]
        change pot ((baseDFA hk v).step s 0) < pot s
        rw [hst]; dsimp [pot]
        omega
      · left; simp [baseDFA, h]
    · change (⟨baseH k v s.i s.j, baseH_lt hk v s.i s.j, 0, baseTimeout_pos (baseH_lt hk v s.i s.j)⟩ :
          BaseState k) = baseRoot hk ∨ _
      rcases baseH_eq_two hk v s.hi s.hj with h0 | hgt
      · exact Or.inl (BaseState.ext h0 rfl)
      · right
        dsimp only [pot]
        have hi' := baseH_lt hk v s.i s.j
        have hT' := baseTimeout_le (k := k) (i := baseH k v s.i s.j)
        have hdrop : (4 * k - baseH k v s.i s.j) + 1 ≤ 4 * k - s.i := by omega
        calc (4 * k - baseH k v s.i s.j) * (8 * k + 1) + (baseTimeout k (baseH k v s.i s.j) - 0)
            ≤ (4 * k - baseH k v s.i s.j) * (8 * k + 1) + 8 * k := by omega
          _ < (4 * k - baseH k v s.i s.j + 1) * (8 * k + 1) := by ring_nf; omega
          _ ≤ (4 * k - s.i) * (8 * k + 1) := Nat.mul_le_mul_right _ hdrop
          _ ≤ (4 * k - s.i) * (8 * k + 1) + (baseTimeout k s.i - s.j) := Nat.le_add_right _ _
  have haux : ∀ (n : ℕ) (s : BaseState k) (w : List (Fin 2)),
      pot s ≤ n → n ≤ w.length →
      ∃ u : List (Fin 2), u ≠ [] ∧ u <+: w ∧ (baseDFA hk v).run s u = baseRoot hk := by
    intro n
    induction n with
    | zero => intro s _ hs _; have := hpot_pos s; omega
    | succ n ih =>
      intro s w hs hw
      cases w with
      | nil => simp at hw
      | cons a rest =>
        rcases hstep_dec s a with h0 | hdec
        · exact ⟨[a], by simp, ⟨rest, rfl⟩, by simpa [CompleteDFA.run] using h0⟩
        · obtain ⟨u, hune, hupref, huret⟩ := ih ((baseDFA hk v).step s a) rest (by omega)
            (by simp at hw; omega)
          refine ⟨a :: u, by simp, ?_, by simpa [CompleteDFA.run] using huret⟩
          obtain ⟨t, ht⟩ := hupref
          exact ⟨t, by simp [ht]⟩
  intro s w hw
  exact haux B s w (hpot_le s) hw

/-- Every `baseDFA hk v` produces a finite maximal prefix code (and finite maximal code). -/
theorem baseDFA_isFiniteMaximalPrefixCode {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) :
    IsFiniteMaximalPrefixCode (firstReturns (baseDFA hk v)) ∧
    IsFiniteMaximalCode (firstReturns (baseDFA hk v)) := by
  have := firstReturns_isFiniteMaximalPrefixCode (baseDFA hk v) (baseDFA_eventuallyReturns hk v)
  exact ⟨this.1, this.2.1⟩

/-- Exact letter orders: `a` has order `8k` and `b` has order `4k`. -/
theorem baseDFA_letter_orders {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) :
    IsLetterOrder (firstReturns (baseDFA hk v)) 0 (8 * k) ∧
    IsLetterOrder (firstReturns (baseDFA hk v)) 1 (4 * k) := by
  have hT0 : baseTimeout k 0 = 8 * k := by simp [baseTimeout]
  have ha_run : ∀ (j : ℕ) (hj : j < 8 * k),
      (baseDFA hk v).run (baseRoot hk) (List.replicate j 0) =
      ⟨0, by omega, j, by rw [hT0]; exact hj⟩ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [List.replicate_succ', CompleteDFA.run_append, ih (by omega)]
      simp only [CompleteDFA.run, baseDFA, ite_true]
      rw [dite_eq_left (by omega)]
  have ha_ret : (baseDFA hk v).run (baseRoot hk) (List.replicate (8 * k) 0) = baseRoot hk := by
    rw [show 8 * k = (8 * k - 1) + 1 by omega, List.replicate_succ', CompleteDFA.run_append,
      ha_run (8 * k - 1) (by omega)]
    simp only [CompleteDFA.run, baseDFA, ite_true]
    rw [dite_eq_right (by omega)]
  have hb_run : ∀ j : ℕ, j ≤ 4 * k →
      (baseDFA hk v).run (baseRoot hk) (List.replicate j 1) =
      ⟨j % (4 * k), Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [List.replicate_succ', CompleteDFA.run_append, ih (by omega)]
      simp only [CompleteDFA.run, baseDFA, Fin.one_eq_zero_iff]
      have h0 : baseH k v (j % (4 * k)) 0 = (j + 1) % (4 * k) := by
        rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
        rw [Nat.mod_eq_of_lt (by omega : j < 4 * k)]
      exact BaseState.ext h0 rfl
  constructor
  · refine ⟨by omega, ?_, ha_ret, fun u hune hupref huneq => ?_⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · obtain ⟨t, ht⟩ := hupref
      have hlen_lt : u.length < 8 * k := by
        have h1 := congrArg List.length ht; simp only [List.length_append, List.length_replicate] at h1
        have htn : t ≠ [] := fun h0 => huneq (by rw [h0, List.append_nil] at ht; exact ht)
        have := List.length_pos_of_ne_nil htn; omega
      have hu_eq : u = List.replicate u.length 0 := by
        have := congrArg (List.take u.length) ht
        rw [List.take_left, List.take_replicate] at this
        simpa [Nat.min_eq_left hlen_lt.le] using this
      change (baseDFA hk v).run (baseRoot hk) u ≠ baseRoot hk
      rw [hu_eq, ha_run u.length hlen_lt]
      intro h; have := congrArg BaseState.j h; dsimp [baseRoot] at this
      have := List.length_pos_of_ne_nil hune; omega
  · refine ⟨by omega, ?_, ?_, fun u hune hupref huneq => ?_⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · change (baseDFA hk v).run (baseRoot hk) (List.replicate (4 * k) 1) = baseRoot hk
      rw [hb_run (4 * k) le_rfl]; exact BaseState.ext (Nat.mod_self _) rfl
    · obtain ⟨t, ht⟩ := hupref
      have hlen_lt : u.length < 4 * k := by
        have h1 := congrArg List.length ht; simp only [List.length_append, List.length_replicate] at h1
        have htn : t ≠ [] := fun h0 => huneq (by rw [h0, List.append_nil] at ht; exact ht)
        have := List.length_pos_of_ne_nil htn; omega
      have hu_eq : u = List.replicate u.length 1 := by
        have := congrArg (List.take u.length) ht
        rw [List.take_left, List.take_replicate] at this
        simpa [Nat.min_eq_left hlen_lt.le] using this
      change (baseDFA hk v).run (baseRoot hk) u ≠ baseRoot hk
      rw [hu_eq, hb_run u.length hlen_lt.le]
      intro h; have := congrArg BaseState.i h; dsimp [baseRoot] at this
      rw [Nat.mod_eq_of_lt hlen_lt] at this
      have := List.length_pos_of_ne_nil hune; omega

end FullCyclesInPrefixCodes
