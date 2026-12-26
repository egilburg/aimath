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

private theorem part_a : (((profilesOfCount 2).drop 1160).take 25).all checkProfileFast = true := by
  decide +kernel

private theorem part_b : (((profilesOfCount 2).drop 1185).take 25).all checkProfileFast = true := by
  decide +kernel

private theorem part_c : (((profilesOfCount 2).drop 1210).take 25).all checkProfileFast = true := by
  decide +kernel

private theorem part_d : (((profilesOfCount 2).drop 1235).take 23).all checkProfileFast = true := by
  decide +kernel

theorem profiles_2_slice_13_ok :
    ∀ prof ∈ ((profilesOfCount 2).drop 1160).take 98, checkProfileFast prof = true := by
  intro prof hmem
  have hsplit : ((profilesOfCount 2).drop 1160).take 98 =
      ((profilesOfCount 2).drop 1160).take 25 ++
      (((profilesOfCount 2).drop 1185).take 25 ++
       (((profilesOfCount 2).drop 1210).take 25 ++ ((profilesOfCount 2).drop 1235).take 23)) := by
    rw [show (98 : ℕ) = 25 + (25 + (25 + 23)) from rfl]
    rw [list_take_add, List.drop_drop, show (25 : ℕ) + 1160 = 1185 from rfl]
    rw [list_take_add, List.drop_drop, show (25 : ℕ) + 1185 = 1210 from rfl]
    rw [list_take_add, List.drop_drop, show (25 : ℕ) + 1210 = 1235 from rfl]
  rw [hsplit, List.mem_append, List.mem_append, List.mem_append] at hmem
  rcases hmem with h | h | h | h
  · exact List.all_eq_true.mp part_a prof h
  · exact List.all_eq_true.mp part_b prof h
  · exact List.all_eq_true.mp part_c prof h
  · exact List.all_eq_true.mp part_d prof h

end ComplexityFMCInclusion
