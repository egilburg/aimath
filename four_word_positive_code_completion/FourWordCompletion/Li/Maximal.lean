/-
Adapted from Siyuan Li, "A Binary Counterexample to Schützenberger's Factorization
Conjecture", https://github.com/SatoriYoukai/schutzenberger-counterexample at commit
23a117132fbbf41099a13ebc510beecc0a87f773, file lean/Schutzenberger/Maximal.lean.
Copyright (c) 2026 Siyuan Li. Released under the MIT License; the full license text
is in FourWordCompletion/Li/LICENSE-MIT.txt. Modifications: module paths and the
enclosing namespace were renamed (Schutzenberger -> FourWordCompletion.Li), Lean
module-system headers (`module`, `public import`, `@[expose] public section`) were
added, and the theorem `Maximality.sandwich` was made public (it was `private`) so
that the alphabet enlargement can reuse it.
-/
module

public import FourWordCompletion.Li.Trie

/-!
# Maximality by a fixed pair of contexts

For every word `w` the word `aa w bbab` lies in the star of the witness.
We check a ten-state certificate for this assertion. The states store finite
sets of possible completions as binary tries. Starting with the singleton
containing the empty word, read `aa` to reach the first state. The ten states
are closed under both letters and reading `bbab` from any of them ends at a
final node. Induction now covers arbitrary middle words.

The proof uses unique decoding only for the proposed extension.
-/

@[expose] public section

namespace FourWordCompletion.Li
namespace Maximality

open Trie

/-- Every stored completion brings u into the star. -/
private def Good (t : Trie) (u : Word Bool) : Prop :=
  ∀ v, t.mem v → Star code (u ++ v)

private theorem good_nil {t : Trie} {u : Word Bool} (h : Good t u)
    (hf : t.mem []) : Star code u := by
  simpa using h [] hf

private theorem append_word {u v : Word Bool} (hu : Star code u) (hv : code v) :
    Star code (u ++ v) := by
  obtain ⟨xs, hp, rfl⟩ := hu
  refine ⟨xs ++ [v], ?_, by simp⟩
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hp w hw
  · exact List.mem_singleton.mp hw ▸ hv

/-- At a word boundary we may start any codeword before reading the next letter. -/
private def step (t : Trie) (x : Bool) : Trie :=
  (if t.mem [] then t.merge dictionary else t).child x

private theorem good_step {t : Trie} {u : Word Bool} (h : Good t u) (x : Bool) :
    Good (step t x) (u ++ [x]) := by
  intro v hv
  rw [List.append_assoc, List.singleton_append]
  rw [step, mem_child] at hv
  split at hv
  · rw [mem_merge, Bool.or_eq_true] at hv
    exact hv.elim (h _) (fun hw => append_word (good_nil h ‹_›) ((mem_dictionary _).mp hw))
  · exact h _ hv

private def read (t : Trie) (v : Word Bool) : Trie := v.foldl step t

private theorem good_read {t : Trie} {u : Word Bool} (h : Good t u) (v : Word Bool) :
    Good (read t v) (u ++ v) := by
  induction v generalizing t u with
  | nil => simpa [read] using h
  | cons x v ih => simpa [read] using ih (good_step h x)

private def start : Trie := single []

private theorem good_start : Good start [] := by
  intro v hv
  have hv' := (mem_single [] v).mp hv
  subst v
  exact ⟨[], by simp [Parses], rfl⟩

private inductive State where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9

/-- A representative input specifies the entire trie for each state.
Checking the transition table requires only these ten tries. -/
private def state : State → Trie
  | .q0 => read start [a, a]
  | .q1 => read start [a, a, a]
  | .q2 => read start [a, a, b]
  | .q3 => read start [a, a, a, b]
  | .q4 => read start [a, a, b, a]
  | .q5 => read start [a, a, a, b, b]
  | .q6 => read start [a, a, b, a, a]
  | .q7 => read start [a, a, b, a, b]
  | .q8 => read start [a, a, a, b, b, a]
  | .q9 => read start [a, a, b, a, a, b]

private def next (q : State) (x : Bool) : State :=
  match q with
  | .q0 => if x then .q2 else .q1
  | .q1 => if x then .q3 else .q0
  | .q2 => if x then .q3 else .q4
  | .q3 => if x then .q5 else .q1
  | .q4 => if x then .q7 else .q6
  | .q5 => if x then .q3 else .q8
  | .q6 => if x then .q9 else .q0
  | .q7 => if x then .q9 else .q8
  | .q8 => .q3
  | .q9 => if x then .q5 else .q8

private theorem transition (q : State) (x : Bool) :
    step (state q) x = state (next q x) := by
  cases q <;> cases x <;> decide +kernel

private theorem finish (q : State) : (read (state q) [b, b, a, b]).mem [] = true := by
  cases q <;> rfl

private theorem complete {q : State} {u : Word Bool} (h : Good (state q) u)
    (w : Word Bool) : Star code (u ++ w ++ [b, b, a, b]) := by
  induction w generalizing q u with
  | nil =>
    rw [List.append_nil]
    exact good_nil (good_read h _) (finish q)
  | cons x w ih =>
    have h' := good_step h x
    rw [transition] at h'
    simpa using ih h'

theorem sandwich (w : Word Bool) : Star code ([a, a] ++ w ++ [b, b, a, b]) :=
  complete (q := .q0) (good_read good_start [a, a]) w

end Maximality

/-- In any code extension, the parse `[aa, w, bbab]` must coincide with the
existing parse into witness words, so its middle word already belongs to the witness. -/
theorem code_isMaximal : IsMaximal code := by
  intro D hD hsub w hw
  obtain ⟨xs, hp, he⟩ := Maximality.sandwich w
  have ht : Parses D [[a, a], w, [b, b, a, b]] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hsub _ (by decide)
    · exact hw
    · exact hsub _ (by decide)
  have heq := hD.2 xs _ (fun x hx => hsub x (hp x hx)) ht (by simpa using he)
  exact hp w (by rw [heq]; simp)

end FourWordCompletion.Li
