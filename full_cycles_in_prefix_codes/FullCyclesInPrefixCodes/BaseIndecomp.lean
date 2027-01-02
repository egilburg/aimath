module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.CodeFoundations
public import FullCyclesInPrefixCodes.BaseConstruction
public import FullCyclesInPrefixCodes.BaseGroup
public import FullCyclesInPrefixCodes.Indecomposability

@[expose] public section

set_option autoImplicit false

/-!
# Indecomposability of the primitive base examples (§13, `q = 1`)

Instantiates `indecomposable_of_witness_nonmin` for both primitive base families
`baseDFA hk .simple` (group `Alt_{2k}`) and `baseDFA hk .symm` (group `Sym_{2k}`)
for every odd `k ≥ 3`.
-/

namespace FullCyclesInPrefixCodes

private theorem baseDFA_run_a_add {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant)
    (i : ℕ) (hi : i < 4 * k) (j n : ℕ) (hn : j + n < baseTimeout k i) :
    (baseDFA hk v).run ⟨i, hi, j, by omega⟩ (List.replicate n 0) =
    ⟨i, hi, j + n, hn⟩ := by
  induction n with
  | zero => simp [CompleteDFA.run]
  | succ n ih =>
    rw [List.replicate_succ', CompleteDFA.run_append, ih (by omega)]
    simp only [CompleteDFA.run, baseDFA, ite_true]
    rw [dite_eq_left (by omega)]
    exact BaseState.ext rfl (by dsimp; omega)

private theorem baseDFA_run_a_ret {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant)
    (i : ℕ) (hi : i < 4 * k) (j : ℕ) (hj : j < baseTimeout k i) :
    (baseDFA hk v).run ⟨i, hi, j, hj⟩ (List.replicate (baseTimeout k i - j) 0) = baseRoot hk := by
  have hpos : 0 < baseTimeout k i - j := by omega
  rw [show baseTimeout k i - j = (baseTimeout k i - j - 1) + 1 by omega,
    List.replicate_succ', CompleteDFA.run_append,
    baseDFA_run_a_add hk v i hi j (baseTimeout k i - j - 1) (by omega)]
  simp only [CompleteDFA.run, baseDFA, ite_true]
  rw [dite_eq_right (by omega)]

private theorem baseDFA_run_b_mod {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant)
    (i : ℕ) (hi : i < 4 * k) (n : ℕ) :
    (baseDFA hk v).run ⟨i, hi, 0, baseTimeout_pos hi⟩ (List.replicate n 1) =
    ⟨(i + n) % (4 * k), Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, CompleteDFA.run, Nat.add_zero]
    exact BaseState.ext (Nat.mod_eq_of_lt hi).symm rfl
  | succ n ih =>
    rw [List.replicate_succ', CompleteDFA.run_append, ih]
    simp only [CompleteDFA.run, baseDFA, Fin.one_eq_zero_iff]
    have h0 : baseH k v ((i + n) % (4 * k)) 0 = (i + (n + 1)) % (4 * k) := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
      rw [Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc]
    exact BaseState.ext h0 rfl

theorem baseDFA_accessible {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) :
    IsAccessible (baseDFA hk v) := by
  intro s
  refine ⟨List.replicate s.i 1 ++ List.replicate s.j 0, ?_⟩
  rw [CompleteDFA.run_append]
  have hb' : (baseDFA hk v).run (baseDFA hk v).root (List.replicate s.i 1) =
      ⟨s.i, s.hi, 0, baseTimeout_pos s.hi⟩ := by
    have hb := baseDFA_run_b_mod hk v 0 (by omega) s.i
    exact hb.trans (BaseState.ext (by dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt s.hi]) rfl)
  rw [hb']
  exact (baseDFA_run_a_add hk v s.i s.hi 0 s.j (by have := s.hj; omega)).trans
    (BaseState.ext rfl (by dsimp; omega))

theorem baseDFA_v_witness {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) :
    ∃ w : List (Fin 2),
      (baseDFA hk v).run (baseRoot hk) w = baseRoot hk ∧
      (baseDFA hk v).run (baseRoot hk) (List.replicate 2 1 ++ w) = baseRoot hk := by
  refine ⟨List.replicate 4 1 ++ List.replicate 7 0 ++ List.replicate (4 * k - 7) 1, ?_, ?_⟩
  · rw [CompleteDFA.run_append, CompleteDFA.run_append]
    have hb4 : (baseDFA hk v).run (baseRoot hk) (List.replicate 4 1) =
        ⟨4, by omega, 0, baseTimeout_pos (by omega)⟩ :=
      (baseDFA_run_b_mod hk v 0 (by omega) 4).trans
        (BaseState.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]) rfl)
    rw [hb4]
    have hT4 : 7 < baseTimeout k 4 := by simp [baseTimeout]; omega
    rw [baseDFA_run_a_add hk v 4 (by omega) 0 7 (by omega)]
    rw [show 4 * k - 7 = 1 + (4 * k - 8) by omega, List.replicate_add, CompleteDFA.run_append]
    have hh7 : baseH k v 4 7 = 8 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
      simp only [show ¬(7 ≤ 3) by omega, show ¬(9 ≤ 7 ∧ 7 ≤ 11) by omega,
        show ¬(14 ≤ 7) by omega, ite_false]
      unfold baseTableRaw; simp [show 4 / 4 + 1 = 2 by omega, Nat.mod_eq_of_lt (by omega : 2 < k)]
    have hstep1 : (baseDFA hk v).run ⟨4, by omega, 0 + 7, by omega⟩ (List.replicate 1 1) =
        ⟨8, by omega, 0, baseTimeout_pos (by omega)⟩ := by
      simp only [List.replicate_one, CompleteDFA.run, baseDFA, Fin.one_eq_zero_iff]
      exact BaseState.ext hh7 rfl
    rw [hstep1, baseDFA_run_b_mod hk v 8 (by omega) (4 * k - 8)]
    exact BaseState.ext (by
      change (8 + (4 * k - 8)) % (4 * k) = 0
      rw [show 8 + (4 * k - 8) = 4 * k by omega, Nat.mod_self]) rfl
  · rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
      show (2 : ℕ) + 4 = 6 by omega, CompleteDFA.run_append, CompleteDFA.run_append]
    have hb6 : (baseDFA hk v).run (baseRoot hk) (List.replicate 6 1) =
        ⟨6, by omega, 0, baseTimeout_pos (by omega)⟩ :=
      (baseDFA_run_b_mod hk v 0 (by omega) 6).trans
        (BaseState.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]) rfl)
    rw [hb6]
    have hT6 : 7 < baseTimeout k 6 := by simp [baseTimeout]; omega
    rw [baseDFA_run_a_add hk v 6 (by omega) 0 7 (by omega)]
    rw [show 4 * k - 7 = 1 + (4 * k - 8) by omega, List.replicate_add, CompleteDFA.run_append]
    have hh7 : baseH k v 6 7 = 8 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
      simp only [show ¬(7 ≤ 3) by omega, show ¬(9 ≤ 7 ∧ 7 ≤ 11) by omega,
        show ¬(14 ≤ 7) by omega, ite_false]
      unfold baseTableRaw; simp [swapT, Nat.mod_eq_of_lt (by omega : 2 < k)]
    have hstep1 : (baseDFA hk v).run ⟨6, by omega, 0 + 7, by omega⟩ (List.replicate 1 1) =
        ⟨8, by omega, 0, baseTimeout_pos (by omega)⟩ := by
      simp only [List.replicate_one, CompleteDFA.run, baseDFA, Fin.one_eq_zero_iff]
      exact BaseState.ext hh7 rfl
    rw [hstep1, baseDFA_run_b_mod hk v 8 (by omega) (4 * k - 8)]
    exact BaseState.ext (by
      change (8 + (4 * k - 8)) % (4 * k) = 0
      rw [show 8 + (4 * k - 8) = 4 * k by omega, Nat.mod_self]) rfl

private theorem baseH_zero_pos_ge_two {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant)
    {j : ℕ} (hj0 : 0 < j) (hjT : j < baseTimeout k 0) :
    baseH k v 0 j = 0 ∨ 2 ≤ baseH k v 0 j := by
  by_cases hj14 : 14 ≤ j
  · have hj' : j - 8 < baseTimeout k 4 := by
      have h0 : baseTimeout k 0 = 8 * k := by simp [baseTimeout]
      have h4 : baseTimeout k 4 = 8 * (k - 1) := by simp [baseTimeout]
      omega
    have h2 := baseH_eq_two hk v (i := 4) (j := j - 8) (by omega) hj'
    rw [show baseH k v 0 j = baseH k v 4 (j - 8) by
      have := baseH_recurrence k v 0 (j - 8) (by omega)
      simp only [Nat.zero_add, show j - 8 + 8 = j by omega, Nat.mod_eq_of_lt (by omega : 4 < 4 * k)] at this
      exact this]
    omega
  · have hj_le : j ≤ 13 := by omega
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp; rw [Nat.mod_eq_of_lt (by omega)]
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp [baseTableRaw]
    · right
      have h5 : baseH0 k 0 5 = 4 := by
        rw [baseH0]; simp [baseTableRaw, Nat.mod_eq_of_lt (by omega : 1 < k)]
      simp only [baseH, ite_true, h5]
      cases v <;> simp [baseRho]
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp [baseTableRaw]
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp [baseTableRaw, Nat.mod_eq_of_lt (by omega : 1 < k)]
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp [baseTableRaw, Nat.mod_eq_of_lt (by omega : 1 < k)]
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]; simp [baseTableRaw, swapT, Nat.mod_eq_of_lt (by omega : 2 < k)]
    · rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
      simp only [show ¬(13 ≤ 3) by omega, show ¬(9 ≤ 13 ∧ 13 ≤ 11) by omega, show ¬(14 ≤ 13) by omega, ite_false]
      unfold baseTableRaw; simp only [Nat.zero_div, swapT, ite_true]
      by_cases hk3 : k = 3
      · subst hk3; left; decide
      · right; rw [Nat.mod_eq_of_lt (by omega : 3 < k)]; omega

theorem baseDFA_no_2d_ret {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) :
    ∀ st : BaseState k, st ≠ baseRoot hk →
      ∃ t : ℕ, 0 < t ∧ t < 4 * k ∧ (baseDFA hk v).run st (List.replicate t 1) = baseRoot hk := by
  intro st hne
  have hge2 : baseH k v st.i st.j = 0 ∨ 2 ≤ baseH k v st.i st.j := by
    by_cases hi0 : st.i = 0
    · have hj0 : 0 < st.j := by
        by_contra h0; exact hne (BaseState.ext hi0 (by change st.j = 0; omega))
      have hjT : st.j < baseTimeout k 0 := hi0 ▸ st.hj
      simpa [hi0] using baseH_zero_pos_ge_two hk v hj0 hjT
    · rcases baseH_eq_two hk v st.hi st.hj with h0 | hgt
      · exact Or.inl h0
      · exact Or.inr (by omega)
  have hlt := baseH_lt hk v st.i st.j
  rcases hge2 with h0 | h2
  · refine ⟨1, by omega, by omega, ?_⟩
    simp only [List.replicate_one, CompleteDFA.run, baseDFA, Fin.one_eq_zero_iff]
    exact BaseState.ext h0 rfl
  · refine ⟨1 + (4 * k - baseH k v st.i st.j), by omega, by omega, ?_⟩
    rw [List.replicate_add, CompleteDFA.run_append]
    have hstep1 : (baseDFA hk v).run st (List.replicate 1 1) =
        ⟨baseH k v st.i st.j, hlt, 0, baseTimeout_pos hlt⟩ := by
      simp [List.replicate_one, CompleteDFA.run, baseDFA]
    rw [hstep1, baseDFA_run_b_mod hk v (baseH k v st.i st.j) hlt (4 * k - baseH k v st.i st.j)]
    exact BaseState.ext (by
      change (baseH k v st.i st.j + (4 * k - baseH k v st.i st.j)) % (4 * k) = 0
      rw [show baseH k v st.i st.j + (4 * k - baseH k v st.i st.j) = 4 * k by omega,
        Nat.mod_self]) rfl

private theorem baseH0_zero_imp_odd {k : ℕ} (hk : 3 ≤ k) :
    ∀ {j i : ℕ}, i < 4 * k → j < baseTimeout k i → baseH0 k i j = 0 → Odd (i + j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro i hi hj hz
    by_cases hj14 : 14 ≤ j
    · have hi4 : i + 4 < 4 * k := by
        by_contra hge
        have hlast : i / 4 = k - 1 := by omega
        have hT_le : baseTimeout k i ≤ 8 := by
          simp only [baseTimeout, hlast, show k - (k - 1) = 1 by omega]; omega
        omega
      have hT : baseTimeout k i = baseTimeout k (i + 4) + 8 := by
        simp only [baseTimeout, show (i + 4) % 4 = i % 4 by omega, show (i + 4) / 4 = i / 4 + 1 by omega]
        have hsub : k - (i / 4 + 1) + 1 = k - i / 4 := by omega
        have : 8 * (k - i / 4) = 8 * (k - (i / 4 + 1)) + 8 := by omega
        split_ifs <;> omega
      rw [show baseH0 k i j = baseH0 k (i + 4) (j - 8) by
        have hrec := baseH_recurrence k .base i (j - 8) (by omega)
        rw [show j - 8 + 8 = j by omega, Nat.mod_eq_of_lt hi4,
          baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega : j ≠ 5),
          baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega : j - 8 ≠ 5)] at hrec
        exact hrec] at hz
      have hodd := ih (j - 8) (by omega) hi4 (by omega) hz
      rcases hodd with ⟨m, hm⟩
      exact ⟨m + 2, by omega⟩
    · have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      have hj_cases : j ≤ 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
          (9 ≤ j ∧ j ≤ 11) ∨ j = 12 ∨ j = 13 := by omega
      rcases hj_cases with hj3 | rfl | rfl | rfl | rfl | rfl | hj9 | rfl | rfl
      · rw [baseH0, ite_eq_left hj3] at hz
        have : i + j + 1 = 4 * k := by
          by_cases hlt : i + j + 1 < 4 * k
          · rw [Nat.mod_eq_of_lt hlt] at hz; omega
          · have : (i + j + 1) % (4 * k) = i + j + 1 - 4 * k := by
              conv_lhs => rw [show i + j + 1 = 4 * k + (i + j + 1 - 4 * k) by omega, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by omega)
            omega
        exact ⟨2 * k - 1, by omega⟩
      · rw [baseH0] at hz; simp only [show ¬(4 ≤ 3) by omega, show ¬(9 ≤ 4 ∧ 4 ≤ 11) by omega, show ¬(14 ≤ 4) by omega, ite_false] at hz
        unfold baseTableRaw at hz
        rcases hc with hc | hc | hc | hc <;> simp only [hc] at hz
        · omega
        · omega
        · omega
        · exact ⟨2 * (i / 4) + 3, by omega⟩
      · rw [baseH0] at hz; simp only [show ¬(5 ≤ 3) by omega, show ¬(9 ≤ 5 ∧ 5 ≤ 11) by omega, show ¬(14 ≤ 5) by omega, ite_false] at hz
        unfold baseTableRaw at hz
        rcases hc with hc | hc | hc | hc <;> simp only [hc] at hz
        · exact ⟨i / 4 * 2 + 2, by omega⟩
        · omega
        · exact ⟨i / 4 * 2 + 3, by omega⟩
        · omega
      · rw [baseH0] at hz; simp only [show ¬(6 ≤ 3) by omega, show ¬(9 ≤ 6 ∧ 6 ≤ 11) by omega, show ¬(14 ≤ 6) by omega, ite_false] at hz
        unfold baseTableRaw at hz
        rcases hc with hc | hc | hc | hc <;> simp only [hc] at hz
        · omega
        · exact ⟨i / 4 * 2 + 3, by omega⟩
        · omega
        · exact ⟨i / 4 * 2 + 4, by omega⟩
      · rw [baseH0] at hz; simp only [show ¬(7 ≤ 3) by omega, show ¬(9 ≤ 7 ∧ 7 ≤ 11) by omega, show ¬(14 ≤ 7) by omega, ite_false] at hz
        unfold baseTableRaw at hz
        rcases hc with hc | hc | hc | hc <;> simp only [hc] at hz
        · exact ⟨i / 4 * 2 + 3, by omega⟩
        · omega
        · exact ⟨i / 4 * 2 + 4, by omega⟩
        · omega
      · rw [baseH0] at hz; simp only [show ¬(8 ≤ 3) by omega, show ¬(9 ≤ 8 ∧ 8 ≤ 11) by omega, show ¬(14 ≤ 8) by omega, ite_false] at hz
        unfold baseTableRaw at hz
        rcases hc with hc | hc | hc | hc <;> simp only [hc] at hz
        · omega
        · exact ⟨i / 4 * 2 + 4, by omega⟩
        · omega
        · exact ⟨i / 4 * 2 + 5, by omega⟩
      · rw [baseH0, ite_eq_right (by omega), ite_eq_left hj9] at hz
        have : i + j - 3 = 4 * k := by
          by_cases hlt : i + j - 3 < 4 * k
          · rw [Nat.mod_eq_of_lt hlt] at hz; omega
          · have : (i + j - 3) % (4 * k) = i + j - 3 - 4 * k := by
              conv_lhs => rw [show i + j - 3 = 4 * k + (i + j - 3 - 4 * k) by omega, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by omega)
            omega
        exact ⟨2 * k + 1, by omega⟩
      · rw [baseH0] at hz; simp only [show ¬(12 ≤ 3) by omega, show ¬(9 ≤ 12 ∧ 12 ≤ 11) by omega, show ¬(14 ≤ 12) by omega, ite_false] at hz
        unfold baseTableRaw at hz
        rcases hc with hc | hc | hc | hc <;> simp only [hc] at hz
        · omega
        · omega
        · omega
        · exact ⟨i / 4 * 2 + 7, by omega⟩
      · rw [baseH0] at hz; simp only [show ¬(13 ≤ 3) by omega, show ¬(9 ≤ 13 ∧ 13 ≤ 11) by omega, show ¬(14 ≤ 13) by omega, ite_false] at hz
        unfold baseTableRaw at hz
        rcases hc with hc | hc | hc | hc <;> simp only [hc] at hz
        · exact ⟨i / 4 * 2 + 6, by omega⟩
        · omega
        · exact ⟨i / 4 * 2 + 7, by omega⟩
        · omega

theorem baseDFA_a_ret_odd {k : ℕ} (hk : 3 ≤ k) (v : BaseVariant) :
    ∀ st : BaseState k, (baseDFA hk v).step st 1 = baseRoot hk →
      ∀ t : ℕ, 0 < t → (baseDFA hk v).run st (List.replicate t 0) = baseRoot hk →
      (∀ j, 0 < j → j < t → (baseDFA hk v).run st (List.replicate j 0) ≠ baseRoot hk) → Odd t := by
  intro st hstep t ht0 htret hmin
  have hh0 : baseH k v st.i st.j = 0 := congrArg BaseState.i hstep
  have hbase0 : baseH0 k st.i st.j = 0 := by
    by_cases hj5 : st.j = 5
    · rw [hj5] at hh0 ⊢
      rw [baseH, ite_eq_left rfl] at hh0
      cases v with
      | base => exact hh0
      | simple => dsimp [baseRho] at hh0; split_ifs at hh0; omega
      | symm => dsimp [baseRho] at hh0; split_ifs at hh0; omega
    · rwa [baseH_eq_baseH0_of_ne_five _ _ _ _ hj5] at hh0
  have hodd_ij : Odd (st.i + st.j) := baseH0_zero_imp_odd hk st.hi st.hj hbase0
  have hst_j : st.j < baseTimeout k st.i := st.hj
  have hst_i : st.i < 4 * k := st.hi
  have ht_eq : t = baseTimeout k st.i - st.j := by
    have hret' := baseDFA_run_a_ret hk v st.i hst_i st.j hst_j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := baseDFA_run_a_add hk v st.i hst_i st.j t (by omega)
      rw [this] at htret
      have hge := congrArg BaseState.j htret
      change st.j + t = 0 at hge; omega
    · exact hmin (baseTimeout k st.i - st.j) (by omega) hgt hret'
  have hT_parity : baseTimeout k st.i % 2 = st.i % 2 := by
    have hge8 : 8 ≤ 8 * (k - st.i / 4) := by omega
    have hc : st.i % 4 = 0 ∨ st.i % 4 = 1 ∨ st.i % 4 = 2 ∨ st.i % 4 = 3 := by omega
    rcases hc with hc | hc | hc | hc <;> (simp only [baseTimeout, hc]; norm_num; omega)
  rcases hodd_ij with ⟨m, hm⟩
  rw [ht_eq]
  exact ⟨(baseTimeout k st.i - st.j) / 2, by omega⟩

private theorem isPrimitivePerm_of_map_permCongr {α β : Type*} {G : Subgroup (Equiv.Perm α)}
    (e : α ≃ β) (hprim : IsPrimitivePerm (G.map (Equiv.permCongrHom e).toMonoidHom)) :
    IsPrimitivePerm G := by
  refine ⟨fun x y => ?_, fun B hBnt hBne => ?_⟩
  · obtain ⟨_, ⟨g, hg, rfl⟩, hgx⟩ := hprim.1 (e x) (e y)
    exact ⟨g, hg, e.injective (by simpa [Equiv.permCongr_apply] using hgx)⟩
  · have hB'nt : (e '' B).Nontrivial := hBnt.image e.injective
    have hB'ne : e '' B ≠ Set.univ := fun hu => hBne (by
      ext y; simp; obtain ⟨x, hx, hxe⟩ := hu ▸ Set.mem_univ (e y)
      rwa [e.injective hxe] at hx)
    obtain ⟨_, ⟨g, hg, rfl⟩, hnot⟩ := hprim.2 (e '' B) hB'nt hB'ne
    refine ⟨g, hg, fun hdisj => hnot ?_⟩
    rcases hdisj with hfix | hdis
    · left; ext z; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨g x, hfix ▸ ⟨x, hx, rfl⟩, by simp [Equiv.permCongr_apply]⟩
      · rintro ⟨x, hx, rfl⟩
        have hinv : g⁻¹ x ∈ B := by
          obtain ⟨y, hy, hyx⟩ := hfix.symm ▸ hx
          rwa [← hyx, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        exact ⟨e (g⁻¹ x), ⟨g⁻¹ x, hinv, rfl⟩, by
          simp [Equiv.permCongr_apply]⟩
    · right; rw [Set.disjoint_left] at hdis ⊢
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hye⟩
      exact hdis ⟨x, hx, e.injective (by simpa [Equiv.permCongr_apply] using hye.symm)⟩ hy

/-- **§13 (base indecomposability)**: Both primitive base binary prefix codes (`simple` with
group `Alt_{2k}` and `symm` with group `Sym_{2k}`) are indecomposable for every odd `k ≥ 3`. -/
theorem base_simple_indecomposable {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    IsIndecomposablePrefixCode (firstReturns (baseDFA hk .simple)) := by
  have hmin := baseDFA_minImage_F hk hodd .simple
  have hcard : (baseF hk).card = 2 * k := by
    have := Fintype.card_congr (baseFEquiv hk); simpa using this.symm
  have hprim : IsPrimitivePerm (dfaGroup (baseDFA hk .simple) (baseF hk) hmin) :=
    isPrimitivePerm_of_map_permCongr (baseFEquiv hk).symm (simple_group_eq_alternating hk hodd).2.2.2.1
  have ⟨ha, hb⟩ := baseDFA_letter_orders hk .simple
  have ha_min : ∀ i, 0 < i → i < 8 * k → (baseDFA hk .simple).run (baseRoot hk) (List.replicate i 0) ≠ baseRoot hk :=
    fun i hi0 hilt hri => ha.2.2.2 (List.replicate i 0) (by intro h; have := congrArg List.length h; simp at this; omega)
      ⟨List.replicate (8 * k - i) 0, by rw [← List.replicate_add, show i + (8 * k - i) = 8 * k by omega]⟩
      (by intro h; have := congrArg List.length h; simp at this; omega) hri
  have hb_min : ∀ i, 0 < i → i < 4 * k → (baseDFA hk .simple).run (baseRoot hk) (List.replicate i 1) ≠ baseRoot hk :=
    fun i hi0 hilt hri => hb.2.2.2 (List.replicate i 1) (by intro h; have := congrArg List.length h; simp at this; omega)
      ⟨List.replicate (4 * k - i) 1, by rw [← List.replicate_add, show i + (4 * k - i) = 4 * k by omega]⟩
      (by intro h; have := congrArg List.length h; simp at this; omega) hri
  exact indecomposable_of_witness_nonmin (baseDFA hk .simple) (baseDFA_accessible hk .simple)
    (baseDFA_eventuallyReturns hk .simple) hmin hprim (q := 1) le_rfl (by omega)
    ⟨by rw [hcard, show 4 * (2 * k) = 8 * k by ring]; exact ha.2.2.1,
     fun i hi0 hilt => ha_min i hi0 (by rw [hcard] at hilt; omega)⟩
    ⟨by rw [hcard, show 2 * (2 * k) = 4 * k by ring]; exact hb.2.2.1,
     fun i hi0 hilt => hb_min i hi0 (by rw [hcard] at hilt; omega)⟩
    (baseDFA_v_witness hk .simple)
    (by rw [hcard, show 2 * (2 * k) = 4 * k by ring]; exact baseDFA_no_2d_ret hk .simple)
    (baseDFA_a_ret_odd hk .simple)

theorem base_symm_indecomposable {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    IsIndecomposablePrefixCode (firstReturns (baseDFA hk .symm)) := by
  have hmin := baseDFA_minImage_F hk hodd .symm
  have hcard : (baseF hk).card = 2 * k := by
    have := Fintype.card_congr (baseFEquiv hk); simpa using this.symm
  have hsym := (symm_group_eq_symmetric hk hodd).1
  have hprim_conj : IsPrimitivePerm (baseConjGroup hk hodd .symm) := by
    rw [hsym]
    refine ⟨fun x y => ⟨Equiv.swap x y, Subgroup.mem_top _, Equiv.swap_apply_left x y⟩,
      fun B hBnt hBne => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hBnt
    have hex_z : ∃ z : Fin (2 * k), z ∉ B := by
      by_contra hall; push Not at hall
      exact hBne (Set.eq_univ_of_forall hall)
    obtain ⟨z, hz⟩ := hex_z
    refine ⟨Equiv.swap y z, Subgroup.mem_top _, fun h => ?_⟩
    rcases h with hfix | hdis
    · have hz_in : Equiv.swap y z y ∈ B := hfix ▸ ⟨y, hy, rfl⟩
      rw [Equiv.swap_apply_left] at hz_in; exact hz hz_in
    · have hzx : x ≠ z := fun he => hz (he ▸ hx)
      have hx_in : Equiv.swap y z x ∈ B := by
        rw [Equiv.swap_apply_of_ne_of_ne hxy hzx]; exact hx
      exact Set.disjoint_left.mp hdis ⟨x, hx, rfl⟩ hx_in
  have hprim : IsPrimitivePerm (dfaGroup (baseDFA hk .symm) (baseF hk) hmin) :=
    isPrimitivePerm_of_map_permCongr (baseFEquiv hk).symm hprim_conj
  have ⟨ha, hb⟩ := baseDFA_letter_orders hk .symm
  have ha_min : ∀ i, 0 < i → i < 8 * k → (baseDFA hk .symm).run (baseRoot hk) (List.replicate i 0) ≠ baseRoot hk :=
    fun i hi0 hilt hri => ha.2.2.2 (List.replicate i 0) (by intro h; have := congrArg List.length h; simp at this; omega)
      ⟨List.replicate (8 * k - i) 0, by rw [← List.replicate_add, show i + (8 * k - i) = 8 * k by omega]⟩
      (by intro h; have := congrArg List.length h; simp at this; omega) hri
  have hb_min : ∀ i, 0 < i → i < 4 * k → (baseDFA hk .symm).run (baseRoot hk) (List.replicate i 1) ≠ baseRoot hk :=
    fun i hi0 hilt hri => hb.2.2.2 (List.replicate i 1) (by intro h; have := congrArg List.length h; simp at this; omega)
      ⟨List.replicate (4 * k - i) 1, by rw [← List.replicate_add, show i + (4 * k - i) = 4 * k by omega]⟩
      (by intro h; have := congrArg List.length h; simp at this; omega) hri
  exact indecomposable_of_witness_nonmin (baseDFA hk .symm) (baseDFA_accessible hk .symm)
    (baseDFA_eventuallyReturns hk .symm) hmin hprim (q := 1) le_rfl (by omega)
    ⟨by rw [hcard, show 4 * (2 * k) = 8 * k by ring]; exact ha.2.2.1,
     fun i hi0 hilt => ha_min i hi0 (by rw [hcard] at hilt; omega)⟩
    ⟨by rw [hcard, show 2 * (2 * k) = 4 * k by ring]; exact hb.2.2.1,
     fun i hi0 hilt => hb_min i hi0 (by rw [hcard] at hilt; omega)⟩
    (baseDFA_v_witness hk .symm)
    (by rw [hcard, show 2 * (2 * k) = 4 * k by ring]; exact baseDFA_no_2d_ret hk .symm)
    (baseDFA_a_ret_odd hk .symm)

end FullCyclesInPrefixCodes
