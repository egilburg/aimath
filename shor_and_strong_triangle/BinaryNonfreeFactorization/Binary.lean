module

public import Mathlib.Data.Fintype.Basic

/-!
# Binary Alphabet `{a, b}`

Provides the two-letter binary alphabet `BinaryNonfreeFactorization.AB` used by
the binary reduction in `ComplexityFMCInclusion`.
-/

set_option autoImplicit false

@[expose] public section

namespace BinaryNonfreeFactorization

/-- Binary alphabet `{a, b}`. -/
inductive AB : Type
  | a
  | b
  deriving DecidableEq, Repr, Inhabited

instance : Fintype AB where
  elems := {.a, .b}
  complete c := by cases c <;> simp

end BinaryNonfreeFactorization
