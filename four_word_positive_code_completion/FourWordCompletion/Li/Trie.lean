/-
Adapted from Siyuan Li, "A Binary Counterexample to Schützenberger's Factorization
Conjecture", https://github.com/SatoriYoukai/schutzenberger-counterexample at commit
23a117132fbbf41099a13ebc510beecc0a87f773, file lean/Schutzenberger/Trie.lean.
Copyright (c) 2026 Siyuan Li. Released under the MIT License; the full license text
is in FourWordCompletion/Li/LICENSE-MIT.txt. Modifications: module paths and the
enclosing namespace were renamed (Schutzenberger -> FourWordCompletion.Li), and
Lean module-system headers (`module`, `public import`, `@[expose] public section`)
were added.
-/
module

public import FourWordCompletion.Li.Witness

/-!
# Binary tries

The same finite language representation is used by the residual check
and by the proof of maximality. We establish that the dictionary accepts
exactly the literal list in the witness file.
-/

@[expose] public section

namespace FourWordCompletion.Li

/-- A node records acceptance at the current prefix. The two children
extend it by `false` and `true`, respectively. -/
inductive Trie where
  | empty
  | node (accept : Bool) (left right : Trie)
  deriving DecidableEq

namespace Trie

def mem : Trie → Word Bool → Bool
  | .empty, _ => false
  | .node e _ _, [] => e
  | .node _ l _, false :: w => mem l w
  | .node _ _ r, true :: w => mem r w

def merge : Trie → Trie → Trie
  | .empty, d => d
  | c, .empty => c
  | .node e l r, .node f s t => .node (e || f) (merge l s) (merge r t)

def single : Word Bool → Trie
  | [] => .node true .empty .empty
  | false :: w => .node false (single w) .empty
  | true :: w => .node false .empty (single w)

def child : Trie → Bool → Trie
  | .empty, _ => .empty
  | .node _ l _, false => l
  | .node _ _ r, true => r

theorem mem_merge (c d : Trie) (w : Word Bool) :
    (merge c d).mem w = (c.mem w || d.mem w) := by
  induction c generalizing d w with
  | empty => simp [merge, mem]
  | node e l r ihl ihr =>
    cases d with
    | empty => simp [merge, mem]
    | node f s t =>
      cases w with
      | nil => rfl
      | cons x w => cases x <;> simp [merge, mem, ihl, ihr]

theorem mem_single (u w : Word Bool) :
    (single u).mem w = true ↔ w = u := by
  induction u generalizing w with
  | nil => cases w with
    | nil => simp [single, mem]
    | cons x xs => cases x <;> simp [single, mem]
  | cons x xs ih =>
    cases w with
    | nil => cases x <;> simp [single, mem]
    | cons y ys => cases x <;> cases y <;> simp [single, mem, ih]

theorem mem_child (t : Trie) (x : Bool) (w : Word Bool) :
    (t.child x).mem w = t.mem (x :: w) := by
  cases t <;> cases x <;> rfl

def ofWords (ws : List (Word Bool)) : Trie :=
  ws.foldr (fun w t => merge (single w) t) .empty

theorem mem_ofWords (ws : List (Word Bool)) (w : Word Bool) :
    (ofWords ws).mem w = true ↔ w ∈ ws := by
  induction ws with
  | nil => simp [ofWords, mem]
  | cons v vs ih =>
    change (merge (single v) (ofWords vs)).mem w = true ↔ w ∈ v :: vs
    rw [mem_merge, Bool.or_eq_true, mem_single, ih, List.mem_cons]

def dictionary : Trie := ofWords words

theorem mem_dictionary (w : Word Bool) : dictionary.mem w = true ↔ code w :=
  mem_ofWords words w

end Trie
end FourWordCompletion.Li
