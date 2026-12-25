/-
Adapted from Siyuan Li, "A Binary Counterexample to Schützenberger's Factorization
Conjecture", https://github.com/SatoriYoukai/schutzenberger-counterexample at commit
23a117132fbbf41099a13ebc510beecc0a87f773, file lean/Schutzenberger/Unique.lean.
Copyright (c) 2026 Siyuan Li. Released under the MIT License; the full license text
is in FourWordCompletion/Li/LICENSE-MIT.txt. Modifications: module paths and the
enclosing namespace were renamed (Schutzenberger -> FourWordCompletion.Li), and
Lean module-system headers (`module`, `public import`, `@[expose] public section`)
were added.
-/
module

public import FourWordCompletion.Li.Trie

/-!
# Unique decoding of the binary witness

We prove the sufficient direction of the Sardinas–Patterson criterion.
A residual is the suffix left over when comparing two partially read parses.
The finite calculation builds a candidate set of residuals from `words` and
checks closure under both possible prefix cancellations. The argument for
arbitrarily long parses uses the verified inclusions and the exclusion of
the empty word from both the code and the residuals.
-/

@[expose] public section

namespace FourWordCompletion.Li
namespace UD

section Criterion

variable {α : Type} {C R : Language α}

/-- A residual followed by a parse cannot equal a parse. Comparing the
residual with the first word on the other side consumes one codeword.
If that word is longer, the two sides exchange roles. -/
private theorem noResidual
    (hR : ¬ R [])
    (hCR : ∀ {x z}, C x → R (x ++ z) → R z)
    (hRC : ∀ {x z}, R x → C (x ++ z) → R z)
    {x : Word α} {xs ys : List (Word α)}
    (hx : R x) (hxs : Parses C xs) (hys : Parses C ys)
    (heq : x ++ xs.flatten = ys.flatten) : False := by
  match ys with
  | [] =>
    have h : x = [] := (List.append_eq_nil_iff.mp heq).1
    exact hR (h ▸ hx)
  | y :: ys =>
    obtain ⟨hy, hys'⟩ := List.forall_mem_cons.mp hys
    rw [List.flatten_cons] at heq
    rcases List.append_eq_append_iff.mp heq with ⟨z, rfl, h⟩ | ⟨z, rfl, h⟩
    · exact noResidual hR hCR hRC (hRC hx hy) hys' hxs h.symm
    · exact noResidual hR hCR hRC (hCR hy hx) hxs hys' h.symm
termination_by xs.length + ys.length
decreasing_by
  · rw [Nat.add_comm ys.length xs.length]
    exact Nat.lt_succ_self _
  · exact Nat.lt_succ_self _

/-- Cancel equal initial words. At a first mismatch, one word must be a
proper prefix of the other and the remaining suffix belongs to `R`. -/
private theorem isCode_of_closed
    (hC : ¬ C []) (hR : ¬ R [])
    (hCC : ∀ {x z}, C x → C (x ++ z) → z = [] ∨ R z)
    (hCR : ∀ {x z}, C x → R (x ++ z) → R z)
    (hRC : ∀ {x z}, R x → C (x ++ z) → R z) : IsCode C := by
  refine ⟨hC, ?_⟩
  intro xs ys hxs hys heq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h : y = [] := (List.append_eq_nil_iff.mp heq.symm).1
      exact (hC (h ▸ hys y (by simp))).elim
  | cons x xs ih =>
    obtain ⟨hx, hxs'⟩ := List.forall_mem_cons.mp hxs
    cases ys with
    | nil =>
      have h : x = [] := (List.append_eq_nil_iff.mp heq).1
      exact (hC (h ▸ hx)).elim
    | cons y ys =>
      obtain ⟨hy, hys'⟩ := List.forall_mem_cons.mp hys
      simp only [List.flatten_cons] at heq
      rcases List.append_eq_append_iff.mp heq with ⟨z, rfl, h⟩ | ⟨z, rfl, h⟩
      · rcases hCC hx hy with rfl | hz
        · simpa using ih ys hxs' hys' h
        · exact (noResidual hR hCR hRC hz hys' hxs' h.symm).elim
      · rcases hCC hy hx with rfl | hz
        · simpa using ih ys hxs' hys' h.symm
        · exact (noResidual hR hCR hRC hz hxs' hys' h.symm).elim

end Criterion

open Trie

/-- Left quotient. Follow a common prefix through both tries. Whenever
the first accepts that prefix, include the whole remaining second trie. -/
private def quotient : Trie → Trie → Trie
  | .empty, _ => .empty
  | _, .empty => .empty
  | .node e l r, .node f s t =>
    merge (if e then .node f s t else .empty) (merge (quotient l s) (quotient r t))

/-- A sufficient test for inclusion. It may reject a redundant node with
no accepting descendants when compared against `.empty`. -/
private def subset : Trie → Trie → Bool
  | .empty, _ => true
  | .node _ _ _, .empty => false
  | .node e l r, .node f s t => (!e || f) && subset l s && subset r t

/-- Every possible suffix is covered by the computed quotient. -/
private theorem mem_quotient {c d : Trie} {x z : Word Bool}
    (hx : c.mem x) (hy : d.mem (x ++ z)) : (quotient c d).mem z := by
  induction c generalizing d x with
  | empty => simp [mem] at hx
  | node e l r ihl ihr =>
    cases d with
    | empty => simp [mem] at hy
    | node f s t =>
      simp only [quotient, mem_merge, Bool.or_eq_true]
      cases x with
      | nil =>
        left
        simp only [mem] at hx
        simpa [hx] using hy
      | cons x xs =>
        right
        cases x
        · exact Or.inl (ihl (d := s) (x := xs) hx hy)
        · exact Or.inr (ihr (d := t) (x := xs) hx hy)

private theorem mem_of_subset {c d : Trie} {w : Word Bool}
    (h : subset c d) (hw : c.mem w) : d.mem w := by
  induction c generalizing d w with
  | empty => simp [mem] at hw
  | node e l r ihl ihr =>
    cases d with
    | empty => simp [subset] at h
    | node f s t =>
      simp only [subset, Bool.and_eq_true] at h
      cases w with
      | nil =>
        simp only [mem] at hw ⊢
        simpa [hw] using h.1.1
      | cons x xs =>
        cases x
        · exact ihl (d := s) (w := xs) h.1.2 hw
        · exact ihr (d := t) (w := xs) h.2 hw

/- Two rounds of prefix cancellation give a candidate. This depth is
not an assumption: the inclusions in `checked` certify closure under
all further cancellations. -/
private def C := dictionary

private def R₀ := match quotient C C with
  | .empty => Trie.empty
  | .node _ l r => .node false l r

private def R := merge R₀ (merge (quotient C R₀) (quotient R₀ C))

private theorem checked :
    mem R [] = false ∧
    subset (quotient C C) (merge (single []) R) = true ∧
    subset (quotient C R) R = true ∧
    subset (quotient R C) R = true := by decide +kernel

end UD

open UD Trie in
/-- The binary witness admits unique decoding. -/
theorem code_isCode : IsCode code := by
  obtain ⟨hR, hCC, hCR, hRC⟩ := checked
  have hc : ∀ {x}, code x → mem C x = true := fun {x} => (mem_dictionary x).mpr
  refine isCode_of_closed (R := fun w => mem R w = true) code_nonempty_words ?_ ?_ ?_ ?_
  · simp [hR]
  · intro x z hx hxz
    have h := mem_of_subset hCC (mem_quotient (hc hx) (hc hxz))
    rwa [mem_merge, Bool.or_eq_true, mem_single] at h
  · intro x z hx hxz
    exact mem_of_subset hCR (mem_quotient (hc hx) hxz)
  · intro x z hx hxz
    exact mem_of_subset hRC (mem_quotient hx (hc hxz))

end FourWordCompletion.Li
