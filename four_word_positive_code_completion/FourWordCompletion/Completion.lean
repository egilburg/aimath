module

public import FourWordCompletion.Obstruction
public import FourWordCompletion.Li.Unique
public import FourWordCompletion.Li.Maximal
public import Mathlib.Data.Set.Finite.List

/-!
# An ordinary finite maximal completion (Section 3 of the report)

Li's 111-word binary code `C` (ported in `FourWordCompletion.Li`) is a finite maximal code
containing `{aa, aaba, abab, babab}`. For a larger alphabet, the letter map `π` fixes `a`,
sends every other letter to `b`, and `D = π⁻¹(C)` is a finite maximal code containing the
four words.

Unique decipherability of `C` uses Li's Sardinas–Patterson certificate and maximality uses
Li's ten-state automaton (`aa·w·bbab ∈ C*` for every `w`). The report's own arguments for
these two facts (the series `F` and the Kraft-sum criterion) are not formalized; the
resulting statements are the same.
-/

@[expose] public section

namespace FourWordCompletion

universe u

/-- Li's 111-word binary code (`a = false`, `b = true`). -/
def liCode : Set (List Bool) := {w | w ∈ Li.words}

theorem mem_liCode {w : List Bool} : w ∈ liCode ↔ w ∈ Li.words := Iff.rfl

instance : DecidablePred (· ∈ liCode) := fun w => inferInstanceAs (Decidable (w ∈ Li.words))

theorem liCode_isCode : IsCode liCode := ⟨Li.code_isCode.1, Li.code_isCode.2⟩

theorem liCode_isMaximalCode : IsMaximalCode liCode :=
  ⟨liCode_isCode, fun Y hY hs w hw => Li.code_isMaximal (· ∈ Y) hY hs w hw⟩

theorem liCode_finite : liCode.Finite := Li.words.finite_toSet

theorem liCode_ncard : liCode.ncard = 111 := by
  have hnd : Li.words.Nodup := by decide +kernel
  rw [show liCode = (Li.words.toFinset : Set (List Bool)) by ext; simp [liCode],
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  exact Li.word_count

theorem liCode_length_le {w : List Bool} (hw : w ∈ liCode) : w.length ≤ 15 := by
  have : ∀ u ∈ Li.words, u.length ≤ 15 := by decide +kernel
  exact this w hw

theorem exists_liCode_length_eq : ∃ w ∈ liCode, w.length = 15 :=
  ⟨[false, false, true, false, true, true, true, false, true, true, false, true, true, false,
    true], by decide +kernel, rfl⟩

theorem fourWord_subset_liCode : fourWord false true ⊆ liCode := by
  intro w hw
  simp only [fourWord, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide +kernel

/-- In the binary case, `{aa, aaba, abab, babab}` has the finite maximal completion `C`. -/
theorem liCode_isFiniteMaximalCompletion :
    IsFiniteMaximalCompletion (fourWord false true) liCode :=
  ⟨liCode_finite, fourWord_subset_liCode, liCode_isMaximalCode⟩

/-! ## Enlargement of the alphabet -/

variable {A : Type u} [DecidableEq A]

/-- The letter map `π`: `a ↦ a` (`false`), every other letter `↦ b` (`true`). -/
def proj (a : A) : A → Bool := fun x => !decide (x = a)

/-- The enlarged completion `D = π⁻¹(C)`. -/
def completion (a : A) : Set (List A) := pre (proj a) liCode

theorem completion_isCode (a : A) : IsCode (completion a) := isCode_pre _ liCode_isCode

theorem completion_length_le (a : A) {w : List A} (hw : w ∈ completion a) :
    w.length ≤ 15 := by
  simpa using liCode_length_le hw

theorem completion_finite [Finite A] (a : A) : (completion a).Finite :=
  (List.finite_length_le A 15).subset fun _ hw => completion_length_le a hw

theorem proj_b {a b : A} (hab : a ≠ b) : proj a b = true := by
  simp [proj, Ne.symm hab]

theorem fourWord_subset_completion {a b : A} (hab : a ≠ b) :
    fourWord a b ⊆ completion a := by
  intro w hw
  simp only [fourWord, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  have ha : proj a a = false := by simp [proj]
  have hb := proj_b hab
  rcases hw with rfl | rfl | rfl | rfl <;>
    simp only [completion, mem_pre, List.map_cons, List.map_nil, ha, hb] <;> decide +kernel

theorem completion_isMaximalCode {a b : A} (hab : a ≠ b) :
    IsMaximalCode (completion a) := by
  refine ⟨completion_isCode a, fun Y hY hsub w hw => ?_⟩
  have ha : proj a a = false := by simp [proj]
  have hb := proj_b hab
  have hstar : ([a, a] ++ w ++ [b, b, a, b]).map (proj a) ∈ Star liCode := by
    have h := Li.Maximality.sandwich (w.map (proj a))
    simp only [List.map_append, List.map_cons, List.map_nil, ha, hb]
    exact h
  obtain ⟨xs, hp, he⟩ := mem_star_pre_of_map_mem_star hstar
  have haa : [a, a] ∈ completion a := fourWord_subset_completion hab (by simp [fourWord])
  have hbbab : [b, b, a, b] ∈ completion a := by
    show [b, b, a, b].map (proj a) ∈ liCode
    simp only [List.map_cons, List.map_nil, ha, hb]
    decide +kernel
  have heq := hY.2 xs [[a, a], w, [b, b, a, b]] (fun x hx => hsub (hp x hx))
    (by simp [hsub haa, hsub hbbab, hw]) (by simpa using he)
  exact hp w (by rw [heq]; simp)

omit [DecidableEq A] in
/-- **Theorem 1, completion part.** Over a finite alphabet containing distinct letters
`a, b`, the code `{aa, aaba, abab, babab}` has a finite maximal completion. -/
theorem exists_finite_maximal_completion [Finite A] {a b : A} (hab : a ≠ b) :
    ∃ C : Set (List A), IsFiniteMaximalCompletion (fourWord a b) C := by
  classical
  exact ⟨completion a, completion_finite a, fourWord_subset_completion hab,
    completion_isMaximalCode hab⟩

/-- The enlargement preserves the maximum word length `15`. -/
theorem completion_max_length {a b : A} (hab : a ≠ b) :
    (∀ w ∈ completion a, w.length ≤ 15) ∧ ∃ w ∈ completion a, w.length = 15 := by
  refine ⟨fun w hw => completion_length_le a hw, ?_⟩
  obtain ⟨v, hv, hl⟩ := exists_liCode_length_eq
  refine ⟨v.map (binEmbed a b), ?_, by simpa using hl⟩
  have : (v.map (binEmbed a b)).map (proj a) = v := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id v]
    refine List.map_congr_left fun c _ => ?_
    cases c <;> simp [binEmbed, proj, Ne.symm hab]
  show (v.map (binEmbed a b)).map (proj a) ∈ liCode
  rw [this]; exact hv

omit [DecidableEq A] in
/-- `{aa, aaba, abab, babab}` is a code (when `a ≠ b`). -/
theorem fourWord_isCode {a b : A} (hab : a ≠ b) : IsCode (fourWord a b) := by
  classical
  exact (completion_isCode a).mono (fourWord_subset_completion hab)

end FourWordCompletion
