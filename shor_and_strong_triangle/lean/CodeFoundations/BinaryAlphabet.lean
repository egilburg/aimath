import Mathlib.Data.Fintype.Card

/-! The binary alphabet and its enumeration. -/

namespace WordCodeFoundations

/-- Binary alphabet `{a, b}` from Section 4. -/
inductive AB : Type
  | a
  | b
  deriving DecidableEq, Repr, Inhabited

instance : Fintype AB where
  elems := {.a, .b}
  complete c := by cases c <;> simp

end WordCodeFoundations
