import BoundedCodeFactors.WordBasis

/-!
# Word morphisms and regular inverse images

These definitions support binary decoding and the transfer of regularity.
-/

set_option autoImplicit false

namespace BoundedCodeFactors.WordMorphism

open Computability

section RegularPreimage

variable {A : Type*} {B : Type*}

/-- Extension of a letter map `f : A → List B` to a monoid morphism `List A → List B`. -/
def extendHom (f : A → List B) (w : List A) : List B :=
  w.flatMap f

@[simp]
theorem extendHom_nil (f : A → List B) : extendHom f [] = [] := rfl

@[simp]
theorem extendHom_cons (f : A → List B) (a : A) (w : List A) :
    extendHom f (a :: w) = f a ++ extendHom f w := by
  simp [extendHom]

theorem extendHom_append (f : A → List B) (u v : List A) :
    extendHom f (u ++ v) = extendHom f u ++ extendHom f v := by
  simp [extendHom]

/-- Inverse image under any word morphism `extendHom f` preserves regularity:
given a DFA `M` for `L`, run `fun s a => M.evalFrom s (f a)` on `A`. -/
theorem isRegular_preimage_hom (f : A → List B) {L : Set (List B)} (hL : Language.IsRegular L) :
    Language.IsRegular (extendHom f ⁻¹' L) := by
  rcases hL with ⟨σ, hfin, M, hM⟩
  let M' : DFA A σ :=
    { step := fun s a => M.evalFrom s (f a)
      start := M.start
      accept := M.accept }
  have heval : ∀ (w : List A) (s : σ), M'.evalFrom s w = M.evalFrom s (extendHom f w) := by
    intro w
    induction w with
    | nil => intro s; simp [DFA.evalFrom_nil]
    | cons a w ih =>
      intro s
      rw [DFA.evalFrom_cons, extendHom_cons, DFA.evalFrom_of_append]
      exact ih (M.evalFrom s (f a))
  refine ⟨σ, hfin, M', ?_⟩
  ext w
  change w ∈ M'.accepts ↔ extendHom f w ∈ L
  rw [← hM]
  simp only [DFA.mem_accepts, DFA.eval, heval]
  rfl

end RegularPreimage

end BoundedCodeFactors.WordMorphism
