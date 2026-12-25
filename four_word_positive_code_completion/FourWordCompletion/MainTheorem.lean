module

public import FourWordCompletion.Completion
public import FourWordCompletion.Unary
public import Mathlib.Data.Finset.Card

/-!
# Theorem 1 of the report

*Let `a, b` be distinct letters in a finite alphabet `A`. Then
`W = {aa, aaba, abab, babab}` has a finite maximal completion over `A`. For every code
`X ⊇ W` over `A`, the concatenation map `S × X* × P → A*` fails to be bijective for all
languages `S, P ⊆ A*`. Thus the least size of a finite code that has a finite maximal
completion and has no positive one is four on every finite alphabet of size at least two.*

The lower bound in the last sentence is Theorem 1 of the cited report [small] (every code of
at most three words has a positive finite maximal completion on the same alphabet). It is
not proved here: `least_size_four` takes it as the explicit hypothesis
`SmallCodeCompletion A`.
-/

@[expose] public section

namespace FourWordCompletion

universe u

variable {A : Type u}

/-- **Theorem 1, parts (i) and (ii).** -/
theorem main_theorem [Finite A] {a b : A} (hab : a ≠ b) :
    (∃ C : Set (List A), IsFiniteMaximalCompletion (fourWord a b) C) ∧
      ∀ X : Set (List A), IsCode X → fourWord a b ⊆ X →
        ∀ S P : Set (List A), ¬ Function.Bijective (concatMap S X P) := by
  classical
  exact ⟨exists_finite_maximal_completion hab,
    fun X hX hW S P => not_bijective_concatMap a b hX hW S P⟩

/-- `W` has a finite maximal completion but no positive one. -/
theorem fourWord_completableNotPositive [Finite A] {a b : A} (hab : a ≠ b) :
    CompletableNotPositive (fourWord a b) := by
  refine ⟨(main_theorem hab).1, ?_⟩
  rintro ⟨C, ⟨-, hsub, hmax⟩, S, P, -, -, hbij⟩
  exact (main_theorem hab).2 C hmax.1 hsub S P hbij

/-- The cited lower bound (Theorem 1 of [small]): every code of at most three words over `A`
has a positive finite maximal completion over `A`. Used only as a hypothesis. -/
def SmallCodeCompletion (A : Type u) : Prop :=
  ∀ Y : Finset (List A), IsCode (Y : Set (List A)) → Y.card ≤ 3 →
    HasPositiveCompletion (Y : Set (List A))

/-- `W` as a finite set. -/
noncomputable def fourWordFinset (a b : A) : Finset (List A) := by
  classical
  exact {[a, a], [a, a, b, a], [a, b, a, b], [b, a, b, a, b]}

theorem coe_fourWordFinset (a b : A) : (fourWordFinset a b : Set (List A)) = fourWord a b := by
  classical
  simp [fourWordFinset, fourWord]

theorem fourWordFinset_card {a b : A} (hab : a ≠ b) : (fourWordFinset a b).card = 4 := by
  classical
  have h1 : [a, a] ∉ ({[a, a, b, a], [a, b, a, b], [b, a, b, a, b]} : Finset (List A)) := by
    simp
  have h2 : [a, a, b, a] ∉ ({[a, b, a, b], [b, a, b, a, b]} : Finset (List A)) := by
    simp [hab]
  have h3 : [a, b, a, b] ∉ ({[b, a, b, a, b]} : Finset (List A)) := by simp
  simp only [fourWordFinset]
  convert (Finset.card_insert_of_notMem h1).trans (congrArg (· + 1)
    ((Finset.card_insert_of_notMem h2).trans (congrArg (· + 1)
      (Finset.card_insert_of_notMem h3)))) using 1
  simp

/-- `W` has exactly four words. -/
theorem fourWord_ncard {a b : A} (hab : a ≠ b) : (fourWord a b).ncard = 4 := by
  rw [← coe_fourWordFinset, Set.ncard_coe_finset, fourWordFinset_card hab]

/-- **Theorem 1, part (iii)**, conditional on the cited three-word completion theorem:
on a finite alphabet with two distinct letters, the least size of a finite code that has a
finite maximal completion but no positive one is four. -/
theorem least_size_four [Finite A] {a b : A} (hab : a ≠ b) (hsmall : SmallCodeCompletion A) :
    IsLeast {n | ∃ Y : Finset (List A), IsCode (Y : Set (List A)) ∧ Y.card = n ∧
      CompletableNotPositive (Y : Set (List A))} 4 := by
  refine ⟨⟨fourWordFinset a b, ?_, fourWordFinset_card hab, ?_⟩, ?_⟩
  · rw [coe_fourWordFinset]; exact fourWord_isCode hab
  · rw [coe_fourWordFinset]; exact fourWord_completableNotPositive hab
  · rintro n ⟨Y, hY, rfl, hc⟩
    by_contra h
    exact hc.2 (hsmall Y hY (by omega))

/-- Two letters are necessary: over a one-letter alphabet no code has a finite maximal
completion without a positive one. -/
theorem two_letters_necessary (a : A) (hA : ∀ x : A, x = a) :
    ¬ ∃ Y : Set (List A), IsCode Y ∧ CompletableNotPositive Y :=
  fun ⟨_, hY, hc⟩ => unary_not_completableNotPositive a hA hY hc

end FourWordCompletion
