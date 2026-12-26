module

public import ComplexityFMCInclusion.LocalCertFast

set_option Elab.async false
set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

private theorem list_take_add {α : Type*} :
    ∀ (l : List α) (m n : ℕ), l.take (m + n) = l.take m ++ (l.drop m).take n
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | a :: as, m + 1, n => by simp [Nat.succ_add, list_take_add as m n]

theorem profiles_0_ok : (profilesOfCount 0).all checkProfileFast = true := by
  decide +kernel

theorem profiles_1_ok : (profilesOfCount 1).all checkProfileFast = true := by
  decide +kernel

private theorem part_a : (((profilesOfCount 2).drop 0).take 21).all checkProfileFast = true := by
  decide +kernel

private theorem part_b : (((profilesOfCount 2).drop 21).take 21).all checkProfileFast = true := by
  decide +kernel

private theorem part_c : (((profilesOfCount 2).drop 42).take 20).all checkProfileFast = true := by
  decide +kernel

private theorem part_d : (((profilesOfCount 2).drop 62).take 20).all checkProfileFast = true := by
  decide +kernel

theorem profiles_2_slice_01_ok :
    ∀ prof ∈ ((profilesOfCount 2).drop 0).take 82, checkProfileFast prof = true := by
  intro prof hmem
  have hsplit : ((profilesOfCount 2).drop 0).take 82 =
      ((profilesOfCount 2).drop 0).take 21 ++
      (((profilesOfCount 2).drop 21).take 21 ++
       (((profilesOfCount 2).drop 42).take 20 ++ ((profilesOfCount 2).drop 62).take 20)) := by
    rw [show (82 : ℕ) = 21 + (21 + (20 + 20)) from rfl]
    rw [list_take_add, List.drop_drop, show (21 : ℕ) + 0 = 21 from rfl]
    rw [list_take_add, List.drop_drop, show (21 : ℕ) + 21 = 42 from rfl]
    rw [list_take_add, List.drop_drop, show (20 : ℕ) + 42 = 62 from rfl]
  rw [hsplit, List.mem_append, List.mem_append, List.mem_append] at hmem
  rcases hmem with h | h | h | h
  · exact List.all_eq_true.mp part_a prof h
  · exact List.all_eq_true.mp part_b prof h
  · exact List.all_eq_true.mp part_c prof h
  · exact List.all_eq_true.mp part_d prof h

end ComplexityFMCInclusion
