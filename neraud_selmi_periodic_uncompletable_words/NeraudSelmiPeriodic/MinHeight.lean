module

public import NeraudSelmiPeriodic.Example
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# Minimum Height at Delay Zero (Theorem 5 and Corollary 6)

This module formalizes Section 4 of *A counterexample to the Néraud–Selmi conjecture on
periodic uncompletable words* (r2):
- **Canonical Root Patterns** (`firstOccurrences`, `isCanonical`, `wordsFin4`, `canonicalPatterns`,
  `canonicalizeWord`):
  For `1 ≤ h ≤ 4`, renaming distinct letters of any `t` of length `h` in order of first
  occurrence yields one of the `1 + 2 + 5 + 15 = 23` canonical root patterns over `Fin 4`.
- **Certified Trie Refutation Checker** (`Trie4`, `RefuteTree`, `checkRefuteTree`, `refutationTrees`):
  A sound, kernel-verified `decide` refutation tree checker using a 4-ary prefix-free trie `Trie4`
  for all 23 canonical patterns (`refutationTrees_verified`).
  If `X` is a finite nonempty prefix code of height `≤ h` (`1 ≤ h ≤ 4`) over `Fin 4` with
  `t ∉ Pref(WordMonoid X)`, `checkRefuteTree` guarantees an explicit separator `s`
  (`s.length ≤ h`, letters in `t`) whose boundary graph has no cycle.
- **Theorem 5** (`theorem_5_min_height_delay_zero`):
  For any `[DecidableEq A]`, `1 ≤ h ≤ 4`, nonempty prefix code `X : Finset (List A)` of height `≤ h`,
  and `t : List A` of length `h` outside `Pref(WordMonoid X)`, there exists `s : List A` with
  `s.length ≤ h`, `∀ c ∈ s, c ∈ t`, and `wordPower (t ++ s) h ∉ Fact (WordMonoid X)`.
- **Corollary 6** (`corollary_6_min_height_five_arbitrary_alphabet`):
  Over every `[Fintype B]` with `2 ≤ Fintype.card B`, height `5` is minimal for a delay-zero
  counterexample: heights `1 ≤ h ≤ 4` admit no counterexample, while lifting `exDict` via any
  surjection `π : B → Bool` produces a nonempty prefix code `Y = π⁻¹(exDict)` of height `5`
  whose length-5 right-uncompletable words are nonempty and all require a separator of length `6`.
-/

set_option autoImplicit false

namespace NeraudSelmiPeriodic

open NeraudSelmiPeriodic.Foundation

section CanonicalPatterns

/-- Distinct letters of `w` in order of first occurrence. -/
def firstOccurrences {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => a :: (firstOccurrences rest).filter (· != a)

/-- Check that a canonical pattern `t : List (Fin 4)` has `firstOccurrences t` equal to `[0, ..., k-1]`. -/
def isCanonical (t : List (Fin 4)) : Bool :=
  let occ := firstOccurrences t
  occ == (List.range occ.length).map (fun i => ⟨i % 4, Nat.mod_lt _ (by decide)⟩)

/-- All words of length `n` over `Fin 4` whose letters are `< m`. -/
def wordsFin4 (m : Nat) : Nat → List (List (Fin 4))
  | 0 => [[]]
  | n + 1 =>
    ((List.finRange 4).filter (·.val < m)).flatMap fun a =>
      (wordsFin4 m n).map (a :: ·)

/-- The 23 canonical root patterns for `1 ≤ h ≤ 4`. -/
def canonicalPatterns : List (List (Fin 4)) :=
  (List.range 4).flatMap fun i =>
    let h := i + 1
    (wordsFin4 h h).filter isCanonical

/-- Map a word `w : List A` to `List (Fin 4)` by replacing each letter with the index
of its first occurrence in `t`. -/
def canonicalizeWord {A : Type*} [DecidableEq A] (t w : List A) : List (Fin 4) :=
  let occ := firstOccurrences t
  w.map fun a => ⟨(occ.idxOf a) % 4, Nat.mod_lt _ (by decide)⟩

private theorem mem_firstOccurrences_iff {α : Type*} [DecidableEq α] (w : List α) (x : α) :
    x ∈ firstOccurrences w ↔ x ∈ w := by
  induction w with
  | nil => simp [firstOccurrences]
  | cons a rest ih =>
    simp only [firstOccurrences, List.mem_cons, List.mem_filter, bne_iff_ne]
    constructor
    · rintro (rfl | ⟨hx, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp hx)
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨ih.mpr hx, hxa⟩

theorem canonicalPatterns_count : canonicalPatterns.length = 23 := by
  decide

end CanonicalPatterns

section CertifiedRefutation

/-- 4-ary prefix trie over `Fin 4` representing a finite set of words (used for `O(|w|)`
prefix-freeness and `t ∉ Pref(cur*)` checks inside kernel `decide`). -/
inductive Trie4 : Type
  | empty : Trie4
  | node (isEnd : Bool) (c0 c1 c2 c3 : Trie4) : Trie4
  deriving DecidableEq

/-- Child sub-trie corresponding to symbol `a : Fin 4`. -/
def Trie4.child : Trie4 → Fin 4 → Trie4
  | .empty, _ => .empty
  | .node _ c0 _ _ _, ⟨0, _⟩ => c0
  | .node _ _ c1 _ _, ⟨1, _⟩ => c1
  | .node _ _ _ c2 _, ⟨2, _⟩ => c2
  | .node _ _ _ _ c3, ⟨3, _⟩ => c3

/-- Update a single child of a `Trie4.node`. -/
def Trie4.setChild (isEnd : Bool) (c0 c1 c2 c3 : Trie4) : Fin 4 → Trie4 → Trie4
  | ⟨0, _⟩, ch => .node isEnd ch c1 c2 c3
  | ⟨1, _⟩, ch => .node isEnd c0 ch c2 c3
  | ⟨2, _⟩, ch => .node isEnd c0 c1 ch c3
  | ⟨3, _⟩, ch => .node isEnd c0 c1 c2 ch

/-- Membership in a `Trie4`. -/
def Trie4.contains : Trie4 → List (Fin 4) → Bool
  | .empty, _ => false
  | .node isEnd _ _ _ _, [] => isEnd
  | tr, a :: rest => (tr.child a).contains rest

/-- Insert `w` into a prefix-free trie `tr`, returning `none` if `w` violates prefix-freeness
with an existing word in `tr`, or `some (tr', changed)` otherwise. -/
def Trie4.insertPF : Trie4 → List (Fin 4) → Option (Trie4 × Bool)
  | .empty, [] => some (.node true .empty .empty .empty .empty, true)
  | .empty, a :: rest =>
    match Trie4.insertPF .empty rest with
    | none => none
    | some (ch, _) => some (Trie4.setChild false .empty .empty .empty .empty a ch, true)
  | .node true c0 c1 c2 c3, [] => some (.node true c0 c1 c2 c3, false)
  | .node true _ _ _ _, _ :: _ => none
  | .node false c0 c1 c2 c3, [] =>
    match c0, c1, c2, c3 with
    | .empty, .empty, .empty, .empty => some (.node true .empty .empty .empty .empty, true)
    | _, _, _, _ => none
  | .node false c0 c1 c2 c3, a :: rest =>
    let ch := match a with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3
    match Trie4.insertPF ch rest with
    | none => none
    | some (ch', changed) =>
      if changed then some (Trie4.setChild false c0 c1 c2 c3 a ch', true)
      else some (.node false c0 c1 c2 c3, false)

/-- Walk a nonempty word `t` through a canonical prefix-free trie `root`, returning `true` iff
`t ∉ Pref (WordMonoid root)`. -/
def Trie4.notPref (root : Trie4) : Trie4 → List (Fin 4) → Bool
  | .empty, _ => true
  | .node _ _ _ _ _, [] => false
  | .node true _ _ _ _, a :: rest => Trie4.notPref root (root.child a) rest
  | .node false c0 c1 c2 c3, a :: rest =>
    let ch := match a with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3
    Trie4.notPref root ch rest

/-- Hereditary canonical invariant: every `.node` in a `Trie4` contains at least one word. -/
def Trie4.Canonical : Trie4 → Prop
  | .empty => True
  | .node isEnd c0 c1 c2 c3 =>
    (isEnd = true ∨ c0 ≠ .empty ∨ c1 ≠ .empty ∨ c2 ≠ .empty ∨ c3 ≠ .empty) ∧
    c0.Canonical ∧ c1.Canonical ∧ c2.Canonical ∧ c3.Canonical

/-- Predicate characterizing canonical prefix-free tries representing finite subset `S ⊆ X`. -/
def Trie4.RepresentsSubset (tr : Trie4) (X : Finset (List (Fin 4))) : Prop :=
  tr.Canonical ∧ ∀ w : List (Fin 4), tr.contains w = true → w ∈ X

private theorem trie4_contains_cons {tr : Trie4} (a : Fin 4) (u : List (Fin 4)) :
    tr.contains (a :: u) = (tr.child a).contains u := by
  cases tr with
  | empty => cases u <;> rfl
  | node => rfl

private theorem trie4_canonical_exists_mem {tr : Trie4} (hcan : tr.Canonical) (hne : tr ≠ .empty) :
    ∃ suf : List (Fin 4), tr.contains suf = true := by
  induction tr with
  | empty => exact absurd rfl hne
  | node isEnd c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    rcases hcan with ⟨hroot, hc0, hc1, hc2, hc3⟩
    rcases hroot with rfl | h0 | h1 | h2 | h3
    · exact ⟨[], rfl⟩
    · obtain ⟨suf, hsuf⟩ := ih0 hc0 h0
      exact ⟨0 :: suf, by rw [trie4_contains_cons]; exact hsuf⟩
    · obtain ⟨suf, hsuf⟩ := ih1 hc1 h1
      exact ⟨1 :: suf, by rw [trie4_contains_cons]; exact hsuf⟩
    · obtain ⟨suf, hsuf⟩ := ih2 hc2 h2
      exact ⟨2 :: suf, by rw [trie4_contains_cons]; exact hsuf⟩
    · obtain ⟨suf, hsuf⟩ := ih3 hc3 h3
      exact ⟨3 :: suf, by rw [trie4_contains_cons]; exact hsuf⟩

private theorem trie4_canonical_child {tr : Trie4} (hcan : tr.Canonical) (a : Fin 4) :
    (tr.child a).Canonical := by
  cases tr with
  | empty => simp [Trie4.child, Trie4.Canonical]
  | node isEnd c0 c1 c2 c3 =>
    rcases hcan with ⟨_, hc0, hc1, hc2, hc3⟩
    fin_cases a <;> assumption

private theorem trie4_notPref_false_aux {X : Finset (List (Fin 4))} {root : Trie4}
    (hroot : root.RepresentsSubset X) :
    ∀ (rem : List (Fin 4)) (cur : Trie4) (pref : List (Fin 4)),
      cur.Canonical →
      (∀ suf, cur.contains suf = true → pref ++ suf ∈ WordMonoid (X : Set (List (Fin 4)))) →
      Trie4.notPref root cur rem = false →
      pref ++ rem ∈ Pref (WordMonoid (X : Set (List (Fin 4)))) := by
  intro rem
  induction rem with
  | nil =>
    intro cur pref hcan hinv hnp
    cases cur with
    | empty => simp [Trie4.notPref] at hnp
    | node isEnd c0 c1 c2 c3 =>
      obtain ⟨suf, hsuf⟩ := trie4_canonical_exists_mem hcan (by simp)
      refine ⟨suf, ?_⟩
      simpa using hinv suf hsuf
  | cons a rest ih =>
    intro cur pref hcan hinv hnp
    cases cur with
    | empty => simp [Trie4.notPref] at hnp
    | node isEnd c0 c1 c2 c3 =>
      cases isEnd with
      | true =>
        simp only [Trie4.notPref] at hnp
        have hpref_mem : pref ∈ WordMonoid (X : Set (List (Fin 4))) := by
          simpa using hinv [] rfl
        have hchild_can : (root.child a).Canonical := trie4_canonical_child hroot.1 a
        have hchild_inv : ∀ suf, (root.child a).contains suf = true →
            (pref ++ [a]) ++ suf ∈ WordMonoid (X : Set (List (Fin 4))) := by
          intro suf hsuf
          have hroot_mem : a :: suf ∈ X := by
            apply hroot.2
            rw [trie4_contains_cons]
            exact hsuf
          rw [List.append_assoc, List.singleton_append]
          exact append_mem_wordMonoid hpref_mem (mem_wordMonoid_of_mem hroot_mem)
        simpa [List.append_assoc] using ih (root.child a) (pref ++ [a]) hchild_can hchild_inv hnp
      | false =>
        simp only [Trie4.notPref] at hnp
        let ch := match a with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3
        have hch_eq : ch = (Trie4.node false c0 c1 c2 c3).child a := by
          fin_cases a <;> rfl
        have hchild_can : ch.Canonical := by
          rw [hch_eq]
          exact trie4_canonical_child hcan a
        have hchild_inv : ∀ suf, ch.contains suf = true →
            (pref ++ [a]) ++ suf ∈ WordMonoid (X : Set (List (Fin 4))) := by
          intro suf hsuf
          rw [List.append_assoc, List.singleton_append]
          apply hinv (a :: suf)
          rw [trie4_contains_cons, ← hch_eq]
          exact hsuf
        simpa [List.append_assoc] using ih ch (pref ++ [a]) hchild_can hchild_inv hnp

theorem trie4_notPref_sound {t : List (Fin 4)} (_ht_ne : t ≠ [])
    {X : Finset (List (Fin 4))} (ht_pref : t ∉ Pref (WordMonoid (X : Set (List (Fin 4)))))
    {tr : Trie4} (htr : tr.RepresentsSubset X) :
    Trie4.notPref tr tr t = true := by
  cases h : Trie4.notPref tr tr t with
  | true => rfl
  | false =>
    exfalso
    apply ht_pref
    have hinv : ∀ suf, tr.contains suf = true → [] ++ suf ∈ WordMonoid (X : Set (List (Fin 4))) := by
      intro suf hsuf
      simpa using mem_wordMonoid_of_mem (htr.2 suf hsuf)
    simpa using trie4_notPref_false_aux htr t tr [] htr.1 hinv h

private theorem trie4_setChild_canonical {isEnd : Bool} {c0 c1 c2 c3 : Trie4}
    (hc0 : c0.Canonical) (hc1 : c1.Canonical) (hc2 : c2.Canonical) (hc3 : c3.Canonical)
    {a : Fin 4} {ch : Trie4} (hch_can : ch.Canonical) (hch_ne : ch ≠ .empty) :
    (Trie4.setChild isEnd c0 c1 c2 c3 a ch).Canonical := by
  fin_cases a <;> simp [Trie4.setChild, Trie4.Canonical, hc0, hc1, hc2, hc3, hch_can, hch_ne]

private theorem trie4_setChild_contains {isEnd : Bool} {c0 c1 c2 c3 : Trie4}
    (a : Fin 4) (ch : Trie4) (u : List (Fin 4)) :
    (Trie4.setChild isEnd c0 c1 c2 c3 a ch).contains u =
      match u with
      | [] => isEnd
      | b :: rest => if b == a then ch.contains rest else ((Trie4.node isEnd c0 c1 c2 c3).child b).contains rest := by
  cases u with
  | nil => fin_cases a <;> rfl
  | cons b rest =>
    fin_cases a <;> fin_cases b <;> rfl

private theorem trie4_insertPF_node_false (c0 c1 c2 c3 : Trie4) (a : Fin 4) (rest : List (Fin 4)) :
    (Trie4.node false c0 c1 c2 c3).insertPF (a :: rest) =
      match ((Trie4.node false c0 c1 c2 c3).child a).insertPF rest with
      | none => none
      | some (ch', changed) =>
        if changed then some (Trie4.setChild false c0 c1 c2 c3 a ch', true)
        else some (.node false c0 c1 c2 c3, false) := by
  fin_cases a <;> rfl

private theorem trie4_insertPF_aux :
    ∀ (w : List (Fin 4)) (tr : Trie4),
      tr.Canonical →
      (∀ u, tr.contains u = true → u <+: w → u = w) →
      (∀ u, tr.contains u = true → w <+: u → u = w) →
      ∃ tr' changed, tr.insertPF w = some (tr', changed) ∧
        tr'.Canonical ∧
        (changed = false → tr' = tr) ∧
        (∀ u, tr'.contains u = true ↔ tr.contains u = true ∨ u = w) := by
  intro w
  induction w with
  | nil =>
    intro tr hcan hno_pref hno_ext
    cases tr with
    | empty =>
      refine ⟨.node true .empty .empty .empty .empty, true, rfl, ?_, by simp, ?_⟩
      · simp [Trie4.Canonical]
      · intro u
        cases u with
        | nil => simp [Trie4.contains]
        | cons b rest =>
          simp only [trie4_contains_cons, List.cons_ne_nil, or_false]
          fin_cases b <;> cases rest <;> rfl
    | node isEnd c0 c1 c2 c3 =>
      cases isEnd with
      | true =>
        refine ⟨.node true c0 c1 c2 c3, false, rfl, hcan, fun _ => rfl, ?_⟩
        intro u
        cases u with
        | nil => simp [Trie4.contains]
        | cons b rest => simp
      | false =>
        have hchildren : c0 = .empty ∧ c1 = .empty ∧ c2 = .empty ∧ c3 = .empty := by
          rcases hcan with ⟨_, hc0, hc1, hc2, hc3⟩
          have hnot_true : ∀ (i : Fin 4) (ci : Trie4), ci.Canonical → ci ≠ .empty →
              (Trie4.node false c0 c1 c2 c3).child i = ci → False := by
            intro i ci hci_can hci_ne hch
            obtain ⟨suf, hsuf⟩ := trie4_canonical_exists_mem hci_can hci_ne
            have hmem : (Trie4.node false c0 c1 c2 c3).contains (i :: suf) = true := by
              rw [trie4_contains_cons, hch]; exact hsuf
            have heq := hno_ext _ hmem List.nil_prefix
            simp at heq
          refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hne
          · exact hnot_true 0 c0 hc0 hne rfl
          · exact hnot_true 1 c1 hc1 hne rfl
          · exact hnot_true 2 c2 hc2 hne rfl
          · exact hnot_true 3 c3 hc3 hne rfl
        rcases hchildren with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨.node true .empty .empty .empty .empty, true, rfl, by simp [Trie4.Canonical], by simp, ?_⟩
        intro u
        cases u with
        | nil => simp [Trie4.contains]
        | cons b rest =>
          simp only [trie4_contains_cons, List.cons_ne_nil, or_false]
          fin_cases b <;> cases rest <;> rfl
  | cons a rest ih =>
    intro tr hcan hno_pref hno_ext
    cases tr with
    | empty =>
      obtain ⟨ch, changed, hins, hch_can, _, hch_cont⟩ :=
        ih .empty trivial (by simp [Trie4.contains]) (by simp [Trie4.contains])
      have hch_ne : ch ≠ .empty := by
        intro hnil
        have := (hch_cont rest).mpr (Or.inr rfl)
        rw [hnil] at this
        simp [Trie4.contains] at this
      have hempty_can : Trie4.empty.Canonical := trivial
      refine ⟨Trie4.setChild false .empty .empty .empty .empty a ch, true, ?_, ?_, by simp, ?_⟩
      · simp [Trie4.insertPF, hins]
      · exact trie4_setChild_canonical hempty_can hempty_can hempty_can hempty_can hch_can hch_ne
      · intro u
        rw [trie4_setChild_contains]
        cases u with
        | nil => simp [Trie4.contains]
        | cons b u' =>
          simp only [Trie4.contains, Bool.false_eq_true, false_or]
          by_cases hba : b = a
          · subst hba
            have heq : (Trie4.empty.contains u' = true) ↔ False := by
              cases u' <;> simp [Trie4.contains]
            simp [hch_cont u', heq]
          · have hba_b : (b == a) = false := beq_false_of_ne hba
            simp only [hba_b, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, hba, false_and,
              iff_false, Bool.not_eq_true]
            fin_cases b <;> cases u' <;> rfl
    | node isEnd c0 c1 c2 c3 =>
      cases isEnd with
      | true =>
        exfalso
        have heq := hno_pref [] rfl List.nil_prefix
        simp at heq
      | false =>
        let ch := (Trie4.node false c0 c1 c2 c3).child a
        have hch_can : ch.Canonical := trie4_canonical_child hcan a
        have hch_pref : ∀ u, ch.contains u = true → u <+: rest → u = rest := by
          intro u hu hup
          have hmem : (Trie4.node false c0 c1 c2 c3).contains (a :: u) = true := by
            rw [trie4_contains_cons]; exact hu
          have heq := hno_pref (a :: u) hmem (List.cons_prefix_cons.mpr ⟨rfl, hup⟩)
          exact (List.cons.inj heq).2
        have hch_ext : ∀ u, ch.contains u = true → rest <+: u → u = rest := by
          intro u hu hru
          have hmem : (Trie4.node false c0 c1 c2 c3).contains (a :: u) = true := by
            rw [trie4_contains_cons]; exact hu
          have heq := hno_ext (a :: u) hmem (List.cons_prefix_cons.mpr ⟨rfl, hru⟩)
          exact (List.cons.inj heq).2
        obtain ⟨ch', changed, hins, hch'_can, hunch, hch'_cont⟩ := ih ch hch_can hch_pref hch_ext
        have hch'_ne : ch' ≠ .empty := by
          intro hnil
          have := (hch'_cont rest).mpr (Or.inr rfl)
          rw [hnil] at this
          simp [Trie4.contains] at this
        cases changed with
        | true =>
          refine ⟨Trie4.setChild false c0 c1 c2 c3 a ch', true, ?_, ?_, by simp, ?_⟩
          · rw [trie4_insertPF_node_false, hins]
            rfl
          · rcases hcan with ⟨_, hc0, hc1, hc2, hc3⟩
            exact trie4_setChild_canonical hc0 hc1 hc2 hc3 hch'_can hch'_ne
          · intro u
            rw [trie4_setChild_contains]
            cases u with
            | nil => simp [Trie4.contains]
            | cons b u' =>
              rw [trie4_contains_cons]
              by_cases hba : b = a
              · subst hba
                simp [ch, hch'_cont u']
              · have hba_b : (b == a) = false := beq_false_of_ne hba
                simp [hba_b, hba]
        | false =>
          have heq_ch := hunch rfl
          subst heq_ch
          refine ⟨.node false c0 c1 c2 c3, false, ?_, hcan, fun _ => rfl, ?_⟩
          · rw [trie4_insertPF_node_false, hins]
            rfl
          · intro u
            constructor
            · exact Or.inl
            · rintro (hu | rfl)
              · exact hu
              · rw [trie4_contains_cons]
                exact (hch'_cont rest).mpr (Or.inr rfl)

theorem trie4_insertPF_sound
    {X : Finset (List (Fin 4))} (hprefix : IsPrefixCode (X : Set (List (Fin 4))))
    {tr : Trie4} (htr : tr.RepresentsSubset X) {w : List (Fin 4)} (hw : w ∈ X) :
    ∃ tr' changed, tr.insertPF w = some (tr', changed) ∧
      tr'.RepresentsSubset X ∧
      (∀ u : List (Fin 4), tr'.contains u = true ↔ tr.contains u = true ∨ u = w) := by
  have hno_pref : ∀ u, tr.contains u = true → u <+: w → u = w :=
    fun u hu hup => hprefix.2 u (htr.2 u hu) w hw hup
  have hno_ext : ∀ u, tr.contains u = true → w <+: u → u = w :=
    fun u hu hwu => (hprefix.2 w hw u (htr.2 u hu) hwu).symm
  obtain ⟨tr', changed, hins, hcan, _, hcont⟩ := trie4_insertPF_aux w tr htr.1 hno_pref hno_ext
  refine ⟨tr', changed, hins, ⟨hcan, ?_⟩, hcont⟩
  intro u hu
  rcases (hcont u).mp hu with htr_u | rfl
  · exact htr.2 u htr_u
  · exact hw

/-- Cyclic block of length `len` starting at phase `i` on periodic stream `v^∞`
(for `len ≤ v.length` and `i < v.length`). -/
def cyclicBlock4 (v : List (Fin 4)) (i len : Nat) : List (Fin 4) :=
  ((v ++ v).drop i).take len

/-- Certified refutation tree for a canonical root pattern `t` of length `h`:
at node `(s, children)`, we assert that `s` is a valid separator (`s.length ≤ h`, letters in `t`)
such that every admissible simple cycle in the boundary graph of `v = t ++ s` collects a token
set containing some child's witness list `lbls`, whose subtree recursively rules out all
admissible extensions containing `lbls`. -/
inductive RefuteTree : Type
  | node (s : List (Fin 4)) (children : List (List (List (Fin 4)) × RefuteTree)) : RefuteTree

def foldInsertPF : Trie4 → List (List (Fin 4)) → Option Trie4
  | tr, [] => some tr
  | tr, w :: ws =>
    match tr.insertPF w with
    | none => none
    | some (tr', _) => foldInsertPF tr' ws

def checkLoopLen (t v : List (Fin 4)) (h : Nat) (childKeys : List (List (List (Fin 4))))
    (start i : Nat) (used : List Nat) (cur : Trie4)
    (recCall : Nat → Nat → List Nat → Trie4 → Bool) : Nat → Bool
  | 0 => true
  | d + 1 =>
    let len := h - d
    let p := v.length
    let j := (i + len) % p
    let ok :=
      if j < start || used.contains j then true
      else
        let w := cyclicBlock4 v i len
        match cur.insertPF w with
        | none => true
        | some (ext, changed) =>
          let adm := if changed then Trie4.notPref ext ext t else true
          if adm then
            if j == start then
              childKeys.any fun lbls => lbls.all fun u => ext.contains u
            else
              recCall start j (j :: used) ext
          else true
    ok && checkLoopLen t v h childKeys start i used cur recCall d

def checkCycles (t v : List (Fin 4)) (h : Nat) (childKeys : List (List (List (Fin 4)))) :
    Nat → Nat → Nat → List Nat → Trie4 → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, start, i, used, cur =>
    checkLoopLen t v h childKeys start i used cur
      (checkCycles t v h childKeys fuel) h

def checkStarts (t v : List (Fin 4)) (h : Nat) (childKeys : List (List (List (Fin 4))))
    (cur : Trie4) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let start := v.length - (k + 1)
    checkCycles t v h childKeys v.length start start [] cur &&
      checkStarts t v h childKeys cur k

mutual
  /-- Verify a `RefuteTree` node under accumulated prefix-free trie `cur`. -/
  def checkRefuteTree (t : List (Fin 4)) (h : Nat) (cur : Trie4) : RefuteTree → Bool
    | .node s children =>
      let occ := firstOccurrences t
      decide (s.length ≤ h) &&
      s.all (fun a => occ.contains a) &&
      checkRefuteChildren t h cur children &&
      let v := t ++ s
      let childKeys := children.map Prod.fst
      checkStarts t v h childKeys cur v.length

  def checkRefuteChildren (t : List (Fin 4)) (h : Nat) (cur : Trie4) :
      List (List (List (Fin 4)) × RefuteTree) → Bool
    | [] => true
    | (lbls, child) :: rest =>
      match foldInsertPF cur lbls with
      | none => false
      | some ext => checkRefuteTree t h ext child && checkRefuteChildren t h cur rest
end

private theorem cyclicBlock4_eq_streamBlock (v : List (Fin 4)) (hv : v ≠ [])
    (i len : ℕ) (hi : i < v.length) (hlen : len ≤ v.length) :
    cyclicBlock4 v i len = streamBlock v hv i len := by
  apply List.ext_getElem
  · simp only [cyclicBlock4, List.length_take, List.length_drop, List.length_append,
      length_streamBlock]
    omega
  · intro k hk1 hk2
    simp only [cyclicBlock4, List.getElem_take, List.getElem_drop, streamBlock,
      List.getElem_ofFn, streamLetter]
    have hk_lt : k < len := by simpa [length_streamBlock] using hk2
    by_cases hik : i + k < v.length
    · rw [List.getElem_append_left hik]
      congr 1
      exact (Nat.mod_eq_of_lt hik).symm
    · have hv_le : v.length ≤ i + k := Nat.le_of_not_lt hik
      have h2 : i + k - v.length < v.length := by omega
      rw [List.getElem_append_right hv_le]
      congr 1
      have hsum : i + k = v.length + (i + k - v.length) := by omega
      conv_rhs => rw [hsum]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]

private theorem foldInsertPF_sound {X : Finset (List (Fin 4))}
    (hprefix : IsPrefixCode (X : Set (List (Fin 4)))) :
    ∀ (lbls : List (List (Fin 4))) (cur ext : Trie4),
      cur.RepresentsSubset X →
      (∀ u ∈ lbls, u ∈ X) →
      foldInsertPF cur lbls = some ext →
      ext.RepresentsSubset X := by
  intro lbls
  induction lbls with
  | nil =>
    intro cur ext hcur _ hfold
    simp only [foldInsertPF, Option.some.injEq] at hfold
    exact hfold ▸ hcur
  | cons w ws ih =>
    intro cur ext hcur hmem hfold
    simp only [foldInsertPF] at hfold
    obtain ⟨tr', changed, hins, htr', _⟩ :=
      trie4_insertPF_sound hprefix hcur (hmem w (by simp))
    rw [hins] at hfold
    exact ih tr' ext htr' (fun u hu => hmem u (by simp [hu])) hfold

private theorem checkStarts_spec (t v : List (Fin 4)) (h : ℕ)
    (childKeys : List (List (List (Fin 4)))) (cur : Trie4) :
    ∀ k ≤ v.length,
      checkStarts t v h childKeys cur k = true →
      ∀ start, v.length - k ≤ start → start < v.length →
        checkCycles t v h childKeys v.length start start [] cur = true := by
  intro k
  induction k with
  | zero =>
    intro _ _ start h1 h2
    omega
  | succ k ih =>
    intro hk hchk start h1 h2
    simp only [checkStarts, Bool.and_eq_true] at hchk
    by_cases hstart : start = v.length - (k + 1)
    · subst hstart
      exact hchk.1
    · exact ih (by omega) hchk.2 start (by omega) h2

private theorem checkLoopLen_spec (t v : List (Fin 4)) (h : ℕ)
    (childKeys : List (List (List (Fin 4)))) (start i : ℕ) (used : List ℕ) (cur : Trie4)
    (recCall : ℕ → ℕ → List ℕ → Trie4 → Bool) :
    ∀ d ≤ h,
      checkLoopLen t v h childKeys start i used cur recCall d = true →
      ∀ len, h - d < len → len ≤ h →
        (if (i + len) % v.length < start || used.contains ((i + len) % v.length) then true
         else
           match cur.insertPF (cyclicBlock4 v i len) with
           | none => true
           | some (ext, changed) =>
             if (if changed then Trie4.notPref ext ext t else true) then
               if (i + len) % v.length == start then
                 childKeys.any fun lbls => lbls.all fun u => ext.contains u
               else recCall start ((i + len) % v.length) ((i + len) % v.length :: used) ext
             else true) = true := by
  intro d
  induction d with
  | zero =>
    intro _ _ len h1 h2
    omega
  | succ d ih =>
    intro hd hchk len h1 h2
    simp only [checkLoopLen, Bool.and_eq_true] at hchk
    by_cases hlen : len = h - d
    · subst hlen
      exact hchk.1
    · exact ih (by omega) hchk.2 len (by omega) h2

private theorem boundaryWalk_to_fn {A : Type*} {X : Set (List A)} {v : List A} {hv : v ≠ []}
    {n : ℕ} {i j : Fin v.length} (hw : BoundaryWalk X v hv i j n) :
    ∃ g : ℕ → Fin v.length, g 0 = i ∧ g n = j ∧
      ∀ k < n, BoundaryEdge X v hv (g k) (g (k + 1)) := by
  induction hw with
  | refl a =>
    exact ⟨fun _ => a, rfl, rfl, fun k hk => by omega⟩
  | @step a b c p hedge _ ih =>
    rcases ih with ⟨g', hg'0, hg'n, hgedge⟩
    refine ⟨fun k => match k with | 0 => a | k + 1 => g' k, rfl, hg'n, fun k hk => ?_⟩
    cases k with
    | zero => simpa [hg'0] using hedge
    | succ k' => exact hgedge k' (by omega)

private theorem boundaryWalk_of_fn {A : Type*} {X : Set (List A)} {v : List A} {hv : v ≠ []}
    (g : ℕ → Fin v.length) (a d : ℕ)
    (hedge : ∀ k, a ≤ k → k < a + d → BoundaryEdge X v hv (g k) (g (k + 1))) :
    BoundaryWalk X v hv (g a) (g (a + d)) d := by
  induction d generalizing a with
  | zero =>
    simpa using BoundaryWalk.refl (g a)
  | succ d ih =>
    have h1 : BoundaryEdge X v hv (g a) (g (a + 1)) := hedge a (le_refl a) (by omega)
    have h2 := ih (a + 1) (fun k hk1 hk2 => hedge k (by omega) (by omega))
    have hidx : a + 1 + d = a + (d + 1) := by omega
    rw [hidx] at h2
    have hstep := BoundaryWalk.step h1 h2
    simpa [Nat.add_comm d 1] using hstep

private theorem exists_min_simple_cycle {A : Type*} {X : Set (List A)} {v : List A} {hv : v ≠ []}
    (hcyc : HasBoundaryCycle X v hv) :
    ∃ (n : ℕ) (f : ℕ → Fin v.length),
      0 < n ∧
      f n = f 0 ∧
      (∀ k < n, BoundaryEdge X v hv (f k) (f (k + 1))) ∧
      (∀ k, 0 < k → k < n → (f 0).val < (f k).val) ∧
      (∀ a b, a < n → b < n → f a = f b → a = b) := by
  classical
  have hex : ∃ n, 0 < n ∧ ∃ i : Fin v.length, BoundaryWalk X v hv i i n := by
    rcases hcyc with ⟨i, n, hn, hw⟩
    exact ⟨n, hn, i, hw⟩
  let n := Nat.find hex
  have hn_spec := Nat.find_spec hex
  have hn_pos : 0 < n := hn_spec.1
  obtain ⟨i₀, hw₀⟩ := hn_spec.2
  obtain ⟨g, hg0, hgn, hgedge⟩ := boundaryWalk_to_fn hw₀
  have hg_inj : ∀ a b, a < n → b < n → g a = g b → a = b := by
    intro a b ha hb hgab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : BoundaryWalk X v hv (g a) (g b) (b - a) := by
        have := boundaryWalk_of_fn g a (b - a) (fun k hk1 hk2 => hgedge k (by omega))
        have hidx : a + (b - a) = b := by omega
        rwa [hidx] at this
      rw [← hgab] at hsub
      exact Nat.find_min hex (by omega : b - a < n) ⟨by omega, g a, hsub⟩
    · have hsub : BoundaryWalk X v hv (g b) (g a) (a - b) := by
        have := boundaryWalk_of_fn g b (a - b) (fun k hk1 hk2 => hgedge k (by omega))
        have hidx : b + (a - b) = a := by omega
        rwa [hidx] at this
      rw [hgab] at hsub
      exact Nat.find_min hex (by omega : a - b < n) ⟨by omega, g b, hsub⟩
  have hn_ne : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨k₀, _, hk₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) (fun k => (g k.val).val) Finset.univ_nonempty
  let f : ℕ → Fin v.length := fun m => g ((k₀.val + m) % n)
  refine ⟨n, f, hn_pos, ?_, ?_, ?_, ?_⟩
  · dsimp [f]
    rw [Nat.add_mod_right]
  · intro m hm
    dsimp [f]
    have hlt : (k₀.val + m) % n < n := Nat.mod_lt _ hn_pos
    have he := hgedge ((k₀.val + m) % n) hlt
    by_cases hwrap : (k₀.val + m) % n + 1 < n
    · have hmod : (k₀.val + (m + 1)) % n = (k₀.val + m) % n + 1 := by
        rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
        have h1 : (k₀.val + m) % n + 1 < n := hwrap
        exact Nat.mod_eq_of_lt h1
      rwa [hmod]
    · have heq_last : (k₀.val + m) % n + 1 = n := by omega
      have hmod : (k₀.val + (m + 1)) % n = 0 := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod, heq_last, Nat.mod_self]
      rw [hmod]
      rw [heq_last, hgn, ← hg0] at he
      exact he
  · intro m hm0 hmn
    have hmod_ne : (k₀.val + m) % n ≠ k₀.val := by
      by_cases hsum : k₀.val + m < n
      · rw [Nat.mod_eq_of_lt hsum]
        omega
      · have hsub : k₀.val + m = n + (k₀.val + m - n) := by omega
        have hlt2 : k₀.val + m - n < n := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        omega
    have hne_f : f m ≠ f 0 := by
      intro hEq
      dsimp [f] at hEq
      rw [Nat.mod_eq_of_lt k₀.isLt] at hEq
      exact hmod_ne (hg_inj _ _ (Nat.mod_lt _ hn_pos) k₀.isLt hEq)
    have hle : (f 0).val ≤ (f m).val := by
      dsimp [f]
      rw [Nat.mod_eq_of_lt k₀.isLt]
      exact hk₀_min ⟨(k₀.val + m) % n, Nat.mod_lt _ hn_pos⟩ (Finset.mem_univ _)
    have hne_val : (f m).val ≠ (f 0).val := fun h => hne_f (Fin.ext h)
    omega
  · intro a b ha hb hfab
    dsimp [f] at hfab
    have hmod_eq := hg_inj _ _ (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) hfab
    by_cases ha_lt : k₀.val + a < n <;> by_cases hb_lt : k₀.val + b < n
    · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod_eq
      omega
    · rw [Nat.mod_eq_of_lt ha_lt] at hmod_eq
      have hsub : k₀.val + b = n + (k₀.val + b - n) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k₀.val + b - n < n)] at hmod_eq
      omega
    · rw [Nat.mod_eq_of_lt hb_lt] at hmod_eq
      have hsub : k₀.val + a = n + (k₀.val + a - n) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k₀.val + a - n < n)] at hmod_eq
      omega
    · have ha_sub : k₀.val + a = n + (k₀.val + a - n) := by omega
      have hb_sub : k₀.val + b = n + (k₀.val + b - n) := by omega
      rw [ha_sub, hb_sub, Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : k₀.val + a - n < n),
        Nat.mod_eq_of_lt (by omega : k₀.val + b - n < n)] at hmod_eq
      omega

private theorem checkCycles_cycle_hits_child
    {t v : List (Fin 4)} {h : ℕ} (hh : 1 ≤ h) (ht_len : t.length = h) (hv_len : h ≤ v.length)
    (hv : v ≠ [])
    {X : Finset (List (Fin 4))} (hprefix : IsPrefixCode (X : Set (List (Fin 4))))
    (hheight : HasMaxHeight (X : Set (List (Fin 4))) h)
    (ht_pref : t ∉ Pref (WordMonoid (X : Set (List (Fin 4)))))
    {childKeys : List (List (List (Fin 4)))}
    {n : ℕ} (f : ℕ → Fin v.length) (_hn_pos : 0 < n) (hfn : f n = f 0)
    (hf_edge : ∀ k < n, BoundaryEdge (X : Set (List (Fin 4))) v hv (f k) (f (k + 1)))
    (hf_min : ∀ k, 0 < k → k < n → (f 0).val < (f k).val)
    (hf_inj : ∀ a b, a < n → b < n → f a = f b → a = b) :
    ∀ d k fuel used cur,
      k + d = n →
      0 < d →
      cur.RepresentsSubset X →
      (∀ u ∈ used, ∃ r ≤ k, 0 < r ∧ u = (f r).val) →
      checkCycles t v h childKeys fuel (f 0).val (f k).val used cur = true →
      ∃ lbls ∈ childKeys, ∀ u ∈ lbls, u ∈ X := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k fuel used cur hkd hd_pos hcur hused hcyc
    cases fuel with
    | zero => simp [checkCycles] at hcyc
    | succ fuel' =>
      simp only [checkCycles] at hcyc
      have hk_lt : k < n := by omega
      rcases hf_edge k hk_lt with ⟨x, hxX, hblock, hj_eq⟩
      have hx_ne : x ≠ [] := hprefix.1 x (Finset.mem_coe.mpr hxX)
      have hx_pos : 1 ≤ x.length := List.length_pos_iff.mpr hx_ne
      have hx_le_h : x.length ≤ h := hheight x (Finset.mem_coe.mpr hxX)
      have hx_le_v : x.length ≤ v.length := le_trans hx_le_h hv_len
      have hok := checkLoopLen_spec t v h childKeys (f 0).val (f k).val used cur
        (checkCycles t v h childKeys fuel') h (le_refl h) hcyc x.length (by omega) hx_le_h
      have hmod_eq : ((f k).val + x.length) % v.length = (f (k + 1)).val := hj_eq.symm
      rw [hmod_eq] at hok
      have hw_eq : cyclicBlock4 v (f k).val x.length = x := by
        rw [cyclicBlock4_eq_streamBlock v hv (f k).val x.length (f k).isLt hx_le_v]
        exact hblock
      rw [hw_eq] at hok
      obtain ⟨ext, changed, hins, hext, _⟩ :=
        trie4_insertPF_sound hprefix hcur (Finset.mem_coe.mp hxX)
      have ht_ne : t ≠ [] := by
        intro hnil
        simp [hnil] at ht_len
        omega
      have hadm : (if changed then Trie4.notPref ext ext t else true) = true := by
        cases changed <;> simp [trie4_notPref_sound ht_ne ht_pref hext]
      by_cases hlast : k + 1 = n
      · have hj_start : f (k + 1) = f 0 := hlast ▸ hfn
        have hnot_used : used.contains (f 0).val = false := by
          rw [Bool.eq_false_iff]
          intro hmem
          rw [List.contains_eq_mem, decide_eq_true_eq] at hmem
          obtain ⟨r, hrk, hr0, hr_eq⟩ := hused _ hmem
          have hmin := hf_min r hr0 (by omega)
          omega
        rw [hj_start] at hok
        simp only [Nat.lt_irrefl, decide_false, hnot_used, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, hins, hadm, beq_self_eq_true] at hok
        simp only [List.any_eq_true, List.all_eq_true] at hok
        rcases hok with ⟨lbls, hmem, hall⟩
        exact ⟨lbls, hmem, fun u hu => hext.2 u (hall u hu)⟩
      · have hk1_lt : k + 1 < n := by omega
        have hmin := hf_min (k + 1) (by omega) hk1_lt
        have hlt_false : decide ((f (k + 1)).val < (f 0).val) = false :=
          decide_eq_false (by omega)
        have hnot_used : used.contains (f (k + 1)).val = false := by
          rw [Bool.eq_false_iff]
          intro hmem
          rw [List.contains_eq_mem, decide_eq_true_eq] at hmem
          obtain ⟨r, hrk, hr0, hr_eq⟩ := hused _ hmem
          have heq_idx := hf_inj (k + 1) r hk1_lt (by omega) (Fin.ext hr_eq)
          omega
        have hbeq_false : ((f (k + 1)).val == (f 0).val) = false :=
          beq_false_of_ne (by omega)
        simp only [hlt_false, hnot_used, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          hins, hadm, hbeq_false] at hok
        refine ih (d - 1) (by omega) (k + 1) fuel' ((f (k + 1)).val :: used) ext
          (by omega) (by omega) hext ?_ hok
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨k + 1, by omega, by omega, rfl⟩
        · obtain ⟨r, hrk, hr0, hr_eq⟩ := hused u hu
          exact ⟨r, by omega, hr0, hr_eq⟩

mutual
  private theorem checkRefuteTree_sound_aux {t : List (Fin 4)} {h : ℕ}
      (hh : 1 ≤ h) (ht_len : t.length = h)
      {X : Finset (List (Fin 4))} (hprefix : IsPrefixCode (X : Set (List (Fin 4))))
      (hheight : HasMaxHeight (X : Set (List (Fin 4))) h)
      (ht_pref : t ∉ Pref (WordMonoid (X : Set (List (Fin 4))))) :
      ∀ (tree : RefuteTree) (cur : Trie4),
        cur.RepresentsSubset X →
        checkRefuteTree t h cur tree = true →
        ∃ s : List (Fin 4), ∃ hv : t ++ s ≠ [],
          s.length ≤ h ∧ (∀ c ∈ s, c ∈ t) ∧
          ¬ HasBoundaryCycle (X : Set (List (Fin 4))) (t ++ s) hv := by
    intro tree cur hcur hcheck
    cases tree with
    | node s children =>
      simp only [checkRefuteTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.contains_eq_mem] at hcheck
      rcases hcheck with ⟨⟨⟨hs_len, hs_occ⟩, hchildren⟩, hstarts⟩
      have hs_t : ∀ c ∈ s, c ∈ t := fun c hc =>
        (mem_firstOccurrences_iff t c).mp (hs_occ c hc)
      have hv : t ++ s ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp [ht_len] at this
        omega
      by_cases hcyc : HasBoundaryCycle (X : Set (List (Fin 4))) (t ++ s) hv
      · obtain ⟨n, f, hn_pos, hfn, hf_edge, hf_min, hf_inj⟩ := exists_min_simple_cycle hcyc
        have hv_len : h ≤ (t ++ s).length := by simp [ht_len]
        have hstart := checkStarts_spec t (t ++ s) h (children.map Prod.fst) cur
          (t ++ s).length (le_refl _) hstarts (f 0).val (by simp) (f 0).isLt
        obtain ⟨lbls, hmem_keys, hlbls_X⟩ := checkCycles_cycle_hits_child hh ht_len hv_len hv
          hprefix hheight ht_pref f hn_pos hfn hf_edge hf_min hf_inj
          n 0 (t ++ s).length [] cur (by simp) hn_pos hcur (by simp) hstart
        rcases List.mem_map.mp hmem_keys with ⟨⟨lbls', child⟩, hp_mem, hlbls_eq⟩
        dsimp only at hlbls_eq
        subst hlbls_eq
        exact checkRefuteChildren_sound_aux hh ht_len hprefix hheight ht_pref children cur
          hcur hchildren (lbls', child) hp_mem hlbls_X
      · exact ⟨s, hv, hs_len, hs_t, hcyc⟩

  private theorem checkRefuteChildren_sound_aux {t : List (Fin 4)} {h : ℕ}
      (hh : 1 ≤ h) (ht_len : t.length = h)
      {X : Finset (List (Fin 4))} (hprefix : IsPrefixCode (X : Set (List (Fin 4))))
      (hheight : HasMaxHeight (X : Set (List (Fin 4))) h)
      (ht_pref : t ∉ Pref (WordMonoid (X : Set (List (Fin 4))))) :
      ∀ (children : List (List (List (Fin 4)) × RefuteTree)) (cur : Trie4),
        cur.RepresentsSubset X →
        checkRefuteChildren t h cur children = true →
        ∀ p ∈ children, (∀ u ∈ p.1, u ∈ X) →
        ∃ s : List (Fin 4), ∃ hv : t ++ s ≠ [],
          s.length ≤ h ∧ (∀ c ∈ s, c ∈ t) ∧
          ¬ HasBoundaryCycle (X : Set (List (Fin 4))) (t ++ s) hv := by
    intro children cur hcur hcheck p hp hlbls
    cases children with
    | nil => simp at hp
    | cons hd rest =>
      rcases hd with ⟨lbls, child⟩
      simp only [checkRefuteChildren] at hcheck
      cases hfold : foldInsertPF cur lbls with
      | none =>
        rw [hfold] at hcheck
        simp at hcheck
      | some ext =>
        rw [hfold, Bool.and_eq_true] at hcheck
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · have hext := foldInsertPF_sound hprefix lbls cur ext hcur hlbls hfold
          exact checkRefuteTree_sound_aux hh ht_len hprefix hheight ht_pref child ext hext hcheck.1
        · exact checkRefuteChildren_sound_aux hh ht_len hprefix hheight ht_pref rest cur
            hcur hcheck.2 p hp_rest hlbls
end

/-- Soundness of `checkRefuteTree`: if `checkRefuteTree t h cur tree = true`, `t.length = h`,
`1 ≤ h`, and `X : Finset (List (Fin 4))` is a prefix code of height `≤ h` with `t ∉ Pref(WordMonoid X)`
and `cur.RepresentsSubset X`, then some separator `s` (`s.length ≤ h`, letters in `t`) has
`¬ HasBoundaryCycle (X : Set (List (Fin 4))) (t ++ s) _`. -/
theorem checkRefuteTree_sound {t : List (Fin 4)} {h : ℕ} (hh : 1 ≤ h) (ht_len : t.length = h)
    {X : Finset (List (Fin 4))} (hprefix : IsPrefixCode (X : Set (List (Fin 4))))
    (hheight : HasMaxHeight (X : Set (List (Fin 4))) h)
    (ht_pref : t ∉ Pref (WordMonoid (X : Set (List (Fin 4)))))
    {cur : Trie4} (hcur : cur.RepresentsSubset X)
    {tree : RefuteTree} (hcheck : checkRefuteTree t h cur tree = true) :
    ∃ s : List (Fin 4), ∃ hv : t ++ s ≠ [],
      s.length ≤ h ∧ (∀ c ∈ s, c ∈ t) ∧
      ¬ HasBoundaryCycle (X : Set (List (Fin 4))) (t ++ s) hv :=
  checkRefuteTree_sound_aux hh ht_len hprefix hheight ht_pref tree cur hcur hcheck

/-- Certified refutation trees for all 23 canonical patterns `1 ≤ h ≤ 4`. -/
def refutationTrees : List (List (Fin 4) × RefuteTree) := [
  ([0], .node [] []),
  ([0, 0], .node [] []),
  ([0, 1], .node [1] []),
  ([0, 0, 0], .node [] []),
  ([0, 0, 1], .node [0, 1] [([[0, 1, 0], [1, 0]], .node [1] [])]),
  ([0, 1, 0], .node [1] [([[1, 0]], .node [0, 1] [])]),
  ([0, 1, 1], .node [1] [([[1, 0], [1, 1]], .node [] [])]),
  ([0, 1, 2], .node [] [([[1, 2, 0]], .node [2] []), ([[2, 0, 1]], .node [1, 2] [([[2, 1]], .node [1] [([[1, 0], [1, 2]], .node [2] [([[2, 2, 0]], .node [0, 1, 1] [])])])]), ([[1], [2, 0]], .node [2] [([[2, 2, 0]], .node [1, 2] [([[2, 1]], .node [0, 1, 1] [])])])]),
  ([0, 0, 0, 0], .node [] []),
  ([0, 0, 0, 1], .node [0, 0, 1] [([[0, 0, 1, 0], [0, 1, 0]], .node [1] []), ([[0, 1, 0, 0], [1, 0, 0]], .node [0, 1] []), ([[0, 0, 1, 0], [0, 1, 0, 0], [1, 0]], .node [1] [])]),
  ([0, 0, 1, 0], .node [0, 1] [([[0, 1, 0]], .node [0, 0, 1] [([[0, 0, 0], [1, 0, 0, 1]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [0, 1, 0, 1] [])])]), ([[1, 0, 0]], .node [0, 0, 1] [([[0, 1, 0, 0]], .node [1] [])]), ([[0, 1, 0, 0], [1, 0]], .node [0, 0, 1] [])]),
  ([0, 0, 1, 1], .node [] [([[0, 1, 1, 0]], .node [1] [([[1, 0, 0], [1, 1]], .node [1, 1] [])]), ([[1, 0, 0, 1]], .node [0, 1, 1] [([[0, 1, 1, 0], [1, 1, 0]], .node [1] []), ([[1, 0, 1]], .node [0, 1] [([[0, 1, 0], [0, 1, 1]], .node [0, 0, 1] [([[0, 0, 1, 0]], .node [0, 0, 0, 1] [([[1, 0, 0, 0]], .node [1, 0, 1] [([[1, 1, 0]], .node [0, 0, 1, 0] [([[0, 0, 0, 1]], .node [0] [])])])])]), ([[0, 1, 0, 0], [1, 1]], .node [1] [])])]), ([[1, 1, 0, 0]], .node [1] [([[0, 1, 1], [1, 0]], .node [1, 1] [([[1, 1, 1]], .node [0, 1, 1] [])]), ([[0, 1], [1, 1, 1, 0]], .node [0, 0, 1] [([[1, 0, 0]], .node [0, 1, 1] [([[1, 1, 0, 1]], .node [1, 1, 1] [([[1, 1, 1, 1]], .node [0, 1] [([[1, 0, 1, 0]], .node [0, 0, 0, 1] [])])])])]), ([[0, 1, 1], [1, 0, 0], [1, 1, 1, 0]], .node [1, 1] []), ([[0, 1, 1], [1, 0, 0, 1], [1, 1, 1, 0]], .node [1, 1] [])]), ([[0, 1], [1, 0]], .node [0] [([[0, 0, 0], [1, 1]], .node [1] [])]), ([[0, 1], [1, 0, 0], [1, 1, 0]], .node [0, 1, 1] [([[1, 0, 1]], .node [0, 0, 1] [])])]),
  ([0, 0, 1, 2], .node [] [([[0, 1, 2, 0]], .node [2] [([[1], [2, 2, 0, 0]], .node [1] [([[2, 1, 0, 0]], .node [0] [([[2, 0, 0, 0]], .node [0, 1, 2] [([[2, 0, 0, 1], [2, 0, 1]], .node [2, 2, 2] [([[2, 2, 2]], .node [2, 2] [])])])])]), ([[1, 2], [2, 0, 0]], .node [0, 1, 2] []), ([[1, 2], [2, 0, 0, 1], [2, 2, 0, 0]], .node [0, 1, 2] [([[2, 0, 1]], .node [0, 1, 1, 2] [([[1, 1, 2, 0]], .node [1, 1, 2] [([[2, 1, 1]], .node [1, 2] [([[0, 1, 2, 1], [2, 1, 2, 0]], .node [1, 2, 0] [([[0, 0, 0]], .node [2, 0] [([[2, 0, 0, 0]], .node [0, 0, 1, 0] [([[0, 1, 0, 0]], .node [0, 0, 1] [([[0, 0, 1, 0]], .node [1, 2, 2] [])])])])])])])])])]), ([[1, 2, 0, 0]], .node [0, 1, 2] [([[1, 2, 0, 1], [2, 0, 0]], .node [0, 0] [([[0, 0, 0], [0, 1, 2]], .node [2] [([[1, 2, 2, 0]], .node [2, 2] [([[2, 2, 0]], .node [0, 2] [([[0, 2, 0]], .node [1, 2] [([[1, 2, 1]], .node [0, 1] [([[0, 1, 0]], .node [2, 1] [([[2, 1, 0]], .node [1, 2, 1] [([[1, 0, 0, 1], [2, 1, 2]], .node [0, 0, 1, 1] [([[1, 1, 0, 0]], .node [1, 1] [([[2, 1, 1, 0]], .node [0, 0, 2, 2] [([[0, 0, 2]], .node [0, 2, 0, 2] [([[1, 2, 0, 2]], .node [0, 0, 1, 0] [([[1, 0, 0, 0]], .node [2, 2, 2, 2] [([[1, 2, 2, 2], [2, 2, 2]], .node [1, 0, 0, 1] [])])])])])])])])])])])])])])]), ([[2, 0, 0, 1], [2, 0, 1]], .node [0, 1] [([[0, 1, 0], [0, 1, 2]], .node [0, 2] [([[0, 2, 0]], .node [0, 0, 2] [([[0, 0, 2, 0]], .node [0, 0, 0, 2] [([[2, 0, 0, 0]], .node [0, 0] [([[0, 0, 0]], .node [2, 0] [([[1, 2, 2]], .node [2] [([[2, 2, 0]], .node [0, 0, 2, 2] [([[2, 0, 0, 2]], .node [0, 1, 1, 2] [([[1, 2, 0, 1]], .node [0, 0, 1, 0] [([[1, 0, 0, 0]], .node [0, 1, 0, 1] [([[1, 0, 0, 1]], .node [0, 0, 1] [([[0, 0, 1, 0]], .node [1, 0] [([[1, 2, 1]], .node [1] [([[2, 1, 0]], .node [1, 2] [([[2, 1, 2, 0]], .node [1, 2, 1] [])])])])])])])])])])])])])])]), ([[0, 1, 2, 0], [1, 0]], .node [2] [])]), ([[0, 1], [1, 2, 0, 1], [2, 0]], .node [0] []), ([[0, 1, 2, 0], [1, 2, 0, 1], [2, 0]], .node [2] [])]), ([[2, 0, 0, 1]], .node [0, 1, 2] [([[0, 1, 2, 0], [1, 2, 0]], .node [2] []), ([[2, 0, 1]], .node [0, 0, 2] [([[0, 0, 2, 0], [0, 1, 2]], .node [0, 0, 0, 2] [([[0, 2, 0, 0], [1, 2, 0, 0]], .node [0, 2] []), ([[2, 0, 0, 0]], .node [0, 0, 1, 1] [([[1, 0, 0, 1]], .node [0, 1] [([[0, 1, 0]], .node [0, 0, 1] [([[0, 0, 1, 0]], .node [1, 0, 0, 1] [([[2, 1, 0, 0]], .node [1, 0, 1] [([[1, 0, 1, 0]], .node [2, 0, 1] [([[2, 2, 0]], .node [0, 0, 2, 2] [([[2, 0, 0, 2]], .node [2, 0, 0, 0] [([[0, 0, 0, 0], [1, 2, 2, 0]], .node [1] [([[1, 2, 1, 0]], .node [0] [([[0, 0, 0, 1], [1, 2, 0, 0]], .node [0, 2] [([[0, 2, 0]], .node [1, 2] [])])])])])])])])])]), ([[0, 1, 0, 0], [1, 2]], .node [1, 2] [([[2, 1]], .node [1] [])])]), ([[1, 1, 0, 0], [1, 2, 0, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 1] [([[0, 1, 0]], .node [0, 0] [([[0, 0, 0]], .node [2, 0] [([[1, 2, 2]], .node [2] [([[2, 2, 0]], .node [0, 0, 2, 2] [([[2, 0, 0, 2]], .node [0, 1, 1, 2] [([[1, 2, 0, 1]], .node [0, 0, 1, 0] [([[1, 0, 0, 0]], .node [0, 1, 0, 1] [([[1, 0, 0, 1]], .node [0, 0, 1] [([[0, 0, 1, 0]], .node [1, 0] [([[1, 2, 1]], .node [1] [([[2, 1, 0]], .node [1, 2] [([[2, 1, 2, 0]], .node [1, 1] [([[2, 1, 1, 0]], .node [1, 2, 1] [])])])])])])])])])])])])])])])])]), ([[0, 1, 2, 0], [0, 2, 0]], .node [0, 2] [([[2, 0, 2, 0]], .node [2] [([[1], [2, 2, 0, 0]], .node [1] [([[2, 1, 0, 0]], .node [2, 2, 2] [([[2, 2, 2]], .node [0] [([[2, 0, 0, 0]], .node [2, 2] [])])])]), ([[1, 2], [2, 2, 0, 0]], .node [0, 2, 2] [([[0, 2, 2, 0]], .node [0, 1, 1, 2] [([[1, 1, 2, 0]], .node [0, 2, 0] [])])])])]), ([[0, 2, 0, 0], [1, 2, 0]], .node [0] []), ([[0, 0, 2, 0], [0, 1, 2, 0], [0, 2, 0, 0], [1, 2]], .node [2] [([[2, 2, 0, 0]], .node [0, 1, 1, 2] [([[1, 1, 2, 0]], .node [1, 1, 2] [([[2, 1, 1]], .node [1, 2] [([[0, 1, 2, 1], [2, 1, 2, 0]], .node [1, 2, 0] [([[0, 0, 0]], .node [2, 0] [([[2, 0, 0, 0]], .node [0, 0, 1, 0] [([[0, 1, 0, 0]], .node [0, 0, 1] [([[0, 0, 1, 0]], .node [1, 2, 2] [])])])])])])])])])])]), ([[0, 1], [2, 0]], .node [0] [([[0, 0, 0], [1, 2]], .node [0, 1, 2] [])]), ([[1], [2, 0, 0]], .node [0, 1, 2] [([[2, 0, 1]], .node [0, 1] [([[0, 1, 0], [0, 1, 2]], .node [1] [([[2, 1, 0, 0]], .node [1, 2] [([[2, 1, 2, 0]], .node [1, 1] [])])])])]), ([[0, 1], [1, 2, 0], [2, 0, 0]], .node [0, 1, 2] [([[2, 0, 1]], .node [0, 1] [([[1, 0, 0]], .node [0, 0] [([[0, 0, 0]], .node [1, 0, 1] [([[1, 2, 1, 0]], .node [1, 2] [([[2, 1, 2, 0]], .node [1, 1] [([[2, 1, 1, 0]], .node [1, 2, 1] [([[1, 2, 1, 2]], .node [0, 1, 0, 1] [])])])])])])])])]),
  ([0, 1, 0, 0], .node [0, 1, 0] [([[0, 0, 0], [1, 0, 0, 1]], .node [1, 0] [([[0, 0, 1]], .node [1, 0, 0, 1] [])]), ([[0, 0, 0, 1], [0, 0, 1]], .node [1, 0, 0, 1] []), ([[0, 0, 0], [0, 0, 1], [1]], .node [1, 0, 0, 1] [])]),
  ([0, 1, 0, 1], .node [] [([[1, 0]], .node [0, 0, 1] []), ([[1, 0, 1, 0]], .node [0, 0, 1] [([[1, 0, 0]], .node [0, 1, 1] [([[1, 1, 0]], .node [0, 0, 0, 1] [([[0, 0, 1, 0]], .node [1] [])])])])]),
  ([0, 1, 0, 2], .node [] [([[0, 2, 0, 1]], .node [0, 2] [([[1, 0], [2, 0]], .node [0] []), ([[1, 0], [2, 0, 2, 0]], .node [0, 1] [([[2, 0, 1, 0]], .node [0, 0] [([[2, 0, 0, 0]], .node [0] [([[0, 2, 0, 0], [2, 0, 0, 1]], .node [0, 0, 2] [])])])]), ([[1, 0, 2, 0], [2, 0]], .node [1] []), ([[1, 0, 2, 0], [2, 0, 1, 0], [2, 0, 2, 0]], .node [1] [])]), ([[1, 0, 2, 0]], .node [2] [([[0, 2], [2, 0, 1]], .node [0, 2] []), ([[0, 2], [2, 0, 1, 0], [2, 2, 0, 1]], .node [0, 2] [([[2, 0, 2, 0]], .node [1, 0, 2] [([[2, 1, 0]], .node [1] [([[1, 0, 1]], .node [0, 1, 0, 1] [])])])])]), ([[2, 0, 1, 0]], .node [0, 2] [([[0, 2, 0], [1, 0, 2]], .node [0, 1, 0, 1] [([[1, 0, 1, 0]], .node [0, 1] [([[0, 1, 0, 1]], .node [1, 0, 2] [([[2, 1, 0]], .node [0, 1, 2, 2] [([[2, 0, 1, 2]], .node [0, 1, 0, 0] [([[0, 0, 1, 0]], .node [0] [([[2, 0, 0]], .node [0, 0] [([[0, 0, 0]], .node [1, 0] [([[1, 0, 0]], .node [0, 2, 0] [([[2, 0, 2]], .node [0, 1, 1, 2] [([[2, 0, 1, 1]], .node [1, 0, 1, 1] [([[0, 2, 1, 0], [1, 1, 0, 1]], .node [1, 1] [])])])])])])])])])])])]), ([[1, 0], [2, 0, 2, 0]], .node [0, 0, 2] [([[2, 0, 0]], .node [0, 2, 2] [([[0, 2, 0], [2, 2, 0, 1]], .node [2] [([[0, 2, 2, 0]], .node [2, 1] [([[2, 2, 1, 0]], .node [2, 2] [([[2, 2, 2, 0]], .node [2, 2, 2] [])])])])])]), ([[1, 0, 2, 0], [2, 0, 2, 0]], .node [2] [([[0, 2], [2, 2, 0, 1]], .node [1, 0, 2] [([[2, 1, 0]], .node [1] [([[1, 0, 1]], .node [0, 1, 0, 1] [])])])]), ([[0, 2, 0], [1], [2, 0, 2, 0]], .node [1] [([[0, 2, 1, 0]], .node [2] [([[0, 2, 2, 0]], .node [0, 1, 0, 1] [([[0, 1, 0, 1]], .node [0, 1] [])])])])]), ([[0], [2, 0, 1]], .node [0, 2] []), ([[0, 2, 0], [1]], .node [1] [([[0, 2, 1, 0]], .node [2] [([[0, 2, 2, 0]], .node [0, 1] [])])]), ([[1, 0], [2, 0]], .node [0] [([[0, 0, 1], [0, 2]], .node [2, 2, 2] [([[2, 2, 2]], .node [2, 2] [([[2, 2, 0, 1]], .node [1, 0, 2] [([[2, 1, 0]], .node [2, 1] [([[2, 2, 1, 0]], .node [0, 0, 2] [])])])])])]), ([[0, 2, 0], [1, 0], [2, 0, 1]], .node [0, 1, 0, 1] [([[0, 1, 0, 1]], .node [0, 1] [])])]),
  ([0, 1, 1, 0], .node [1, 1] [([[1, 0, 1]], .node [1, 0, 1, 1] []), ([[1, 1, 0]], .node [1, 1, 1] [([[1, 1, 1, 0]], .node [1, 1, 1, 1] [([[0, 1, 1, 1], [1, 0, 1, 1]], .node [0, 1, 1] [([[0, 0, 1]], .node [1, 0, 1, 1] [([[0, 1, 0, 1]], .node [] [([[1, 0, 0, 1]], .node [0, 1, 1, 1] [])])])])])]), ([[1, 0], [1, 1, 0, 1]], .node [1, 1, 1] [([[1, 1, 1, 0]], .node [0, 1, 1] [])])]),
  ([0, 1, 1, 1], .node [1] [([[1, 0], [1, 1, 1]], .node [] [([[1, 1, 0, 1]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [0, 1, 1, 0] [])])]), ([[1, 0, 1], [1, 1]], .node [] []), ([[1, 0, 1, 1], [1, 1, 0], [1, 1, 1]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [0, 1, 1, 0] [([[0, 0, 1, 1]], .node [0, 0, 1, 1] [([[1, 0, 0, 1]], .node [0, 1, 0, 1] [([[1, 0, 1, 0]], .node [1, 0, 1, 1] [])])])])])]),
  ([0, 1, 1, 2], .node [] [([[1, 1, 2, 0]], .node [2] [([[1, 2], [2, 0, 1]], .node [1, 2] []), ([[1, 2], [2, 0, 1, 1], [2, 2, 0, 1]], .node [0, 1, 2] [])]), ([[1, 2, 0, 1]], .node [0, 1, 2] [([[0, 1, 2, 0], [1, 1, 2]], .node [0, 2] [([[0, 2, 0]], .node [1, 2, 0, 2] [([[2, 0, 1, 1], [2, 1, 2, 0]], .node [1, 2] [([[1, 2, 1]], .node [1, 2, 1] [([[2, 1, 0, 1]], .node [1] [([[1, 0]], .node [0, 1, 1, 1] [([[1, 1, 0, 1]], .node [1, 1, 1, 1] [([[1, 1, 1]], .node [2, 1] [([[1, 2, 2]], .node [2] [([[2, 2, 0]], .node [0, 1, 2, 2] [([[2, 0, 1, 2]], .node [0, 0] [([[0, 0, 0]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [0, 1] [([[0, 1, 0]], .node [1, 0] [([[0, 0, 1]], .node [0] [([[1, 2, 0, 0]], .node [1, 2, 2] [])])])])])])])])])])])])])])])]), ([[2, 0, 1]], .node [1, 2] [([[1, 1], [2, 1, 2, 0]], .node [0, 1, 1, 1] []), ([[1, 2, 1]], .node [0, 1, 1, 1] [([[1, 1, 0, 1]], .node [2] [([[1, 1, 2], [1, 2, 2, 0]], .node [2, 2] [([[2, 2, 0]], .node [0, 2] [([[0, 2, 0]], .node [2, 1] [([[2, 1, 0]], .node [1, 2, 1] [([[1, 0, 1, 1], [2, 1, 2]], .node [1, 1, 1, 1] [([[2, 1, 1, 1]], .node [1, 1] [([[2, 1, 1, 0]], .node [0, 0, 1, 2] [([[1, 2, 0, 0]], .node [0, 1, 2, 2] [([[0, 1, 2]], .node [0, 0] [([[0, 0, 0]], .node [1, 0, 1, 1] [])])])])])])])])])])]), ([[1, 1, 1, 0], [1, 1, 2, 0]], .node [2] [])])]), ([[0, 1, 2, 0], [1, 1], [2]], .node [2] []), ([[1, 1], [2, 0]], .node [0] []), ([[1, 1, 2, 0], [2, 0]], .node [2] [])]), ([[2, 0, 1, 1]], .node [0, 1, 2] [([[0, 1, 2, 0], [1, 1, 2]], .node [0, 1, 1, 1] [([[1, 0, 1, 1]], .node [0, 1, 2, 2] [([[1, 2, 0, 1], [2, 2, 0, 1]], .node [2] [([[1, 2, 2, 0]], .node [2, 2] [])]), ([[2, 0, 1, 2]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [1, 0, 1, 1] [([[2, 1, 0, 1]], .node [1, 2] [([[1, 2, 0]], .node [1] [([[1, 2, 1, 0]], .node [1, 1] [([[1, 1, 0]], .node [1, 1, 2] [([[2, 1, 1]], .node [1, 1, 1, 1] [([[1, 1, 1]], .node [2, 1, 1] [([[2, 2, 1]], .node [2, 1] [])])])])])]), ([[1, 2, 0, 1], [1, 2, 1], [2, 1, 2, 0]], .node [1] [])]), ([[1, 1, 0, 1], [1, 2, 1, 0]], .node [1, 1] [([[2, 1]], .node [1, 1, 1, 1] [([[1, 2, 1, 1]], .node [1] [])])])]), ([[1, 1, 0, 1], [1, 2, 0]], .node [1, 1, 2] [([[2, 1, 1]], .node [1, 1, 1, 1] [([[1, 2, 1, 1]], .node [1, 1] [])])])])]), ([[1, 1, 0, 1], [1, 2, 0, 1]], .node [0, 2] [([[0, 2, 0]], .node [0, 0] [([[0, 0, 0]], .node [0, 1] [([[0, 1, 0]], .node [0, 1, 0, 2] [([[2, 0, 1, 0]], .node [0, 1, 0] [([[0, 0, 1]], .node [0] [([[1, 2, 0, 0]], .node [0, 1, 1, 0] [([[1, 0, 0, 1]], .node [1, 0] [([[1, 2, 1]], .node [1, 1, 1, 1] [([[1, 0, 1, 1], [2, 1, 1, 1]], .node [1, 2] [([[2, 1, 2, 0]], .node [1] [([[2, 1, 0]], .node [1, 1] [([[2, 1, 1, 0]], .node [1, 2, 1] [])])])])])])])])])])])])])]), ([[1, 1, 2, 0], [1, 2, 0]], .node [2] [])]), ([[1], [2, 0]], .node [1, 1, 1] []), ([[1], [2, 0, 1]], .node [1, 1, 1] []), ([[1, 1], [2, 0]], .node [0] [([[0, 0, 1], [1, 2]], .node [0, 1, 2] [])]), ([[1, 1], [1, 2, 0], [2, 0, 1]], .node [0, 1, 1, 1] [([[1, 0, 1]], .node [1, 1, 1] [([[1, 2, 1, 1]], .node [1, 2] [([[2, 1, 2, 0]], .node [1, 1, 1, 1] [])])])])]),
  ([0, 1, 2, 0], .node [1, 2] [([[1, 2, 0]], .node [0, 1, 2] [([[0, 0, 1], [2, 0, 1, 2]], .node [] [([[2, 0, 0, 1]], .node [1, 2, 2] [([[1, 2, 2, 0]], .node [1, 2, 0, 2] [([[0, 2, 0, 1]], .node [2] [([[2, 0, 2, 0]], .node [2, 2] [([[2, 2, 0]], .node [0] [([[2, 0, 0, 0]], .node [0, 2] [])])])])])])]), ([[2, 0, 0, 1], [2, 0, 1]], .node [1, 0, 1, 2] [([[1, 0]], .node [1, 2, 0, 2] [([[2, 0, 2, 0]], .node [2, 2] [([[2, 2, 0]], .node [1, 2, 2] [([[1, 2, 2, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 1, 2, 2] [])])])])])])]), ([[2, 0, 1]], .node [1, 0, 1, 2] [([[1, 0], [1, 2, 0]], .node [0, 1, 2] [([[2, 0, 0, 1]], .node [1, 2, 0, 2] [([[2, 0, 2, 0]], .node [2, 2] [([[2, 2, 0]], .node [1, 2, 2] [([[1, 2, 2, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 1, 2, 2] [])])])])])])]), ([[1], [2, 0]], .node [] [([[0, 0, 1, 2]], .node [0, 1, 2] [])]), ([[1, 2, 0, 1], [2, 0]], .node [0, 1, 2] [])]),
  ([0, 1, 2, 1], .node [] [([[1, 0, 1, 2]], .node [2, 1] [([[1, 2]], .node [2] [([[2, 0, 1], [2, 1]], .node [1, 1, 1] [([[1, 1, 1]], .node [1, 1] [([[1, 1, 0, 1]], .node [1, 2] [([[1, 1, 2, 0]], .node [0, 1, 0, 1] [([[1, 0, 1, 0]], .node [0, 1, 1] [])])])])])]), ([[1, 2, 1], [2, 1, 0]], .node [0, 1, 0, 1] [([[1, 0, 1, 0]], .node [2, 1, 2, 1] [([[2, 1, 2]], .node [1, 2, 1] [([[1, 1, 2]], .node [0, 1, 1, 1] [([[1, 0, 1, 1]], .node [0, 1, 2, 2] [([[2, 0, 1, 2]], .node [2] [([[1, 2, 0]], .node [2, 0, 1, 2] [])])])])])])]), ([[1, 2, 1, 0], [1, 2, 1, 2]], .node [1] [([[1, 1, 0, 1], [2]], .node [2] [([[1, 2, 0, 1]], .node [1, 1, 1] [([[1, 1, 1]], .node [1, 1] [])])]), ([[1, 1, 0, 1], [2, 1]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [1, 2, 1] [([[1, 1, 2]], .node [0, 2, 1] [([[1, 0, 2]], .node [2, 1, 1] [])])])])])]), ([[1, 2, 1, 0]], .node [2] [([[1, 2, 0, 1], [2]], .node [1] [([[1, 1, 0, 1]], .node [2, 2] [])]), ([[2, 0, 1], [2, 1]], .node [1, 2, 1] [([[1, 0, 1, 2], [1, 1, 2]], .node [2, 1] [([[1, 2, 1, 2]], .node [1] [([[1, 1, 0, 1]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [0, 1, 2, 2] [([[1, 2, 2, 0]], .node [0, 2, 1] [([[1, 0, 2]], .node [2, 1, 1] [])])])])])])]), ([[1, 2, 0, 1], [2, 0, 1, 2], [2, 1]], .node [2, 1, 2] [])]), ([[2, 1, 0, 1]], .node [0, 1] [([[0, 1, 0], [1, 2, 1]], .node [2, 1, 0, 1] []), ([[1, 0], [1, 2]], .node [2] []), ([[1, 0], [1, 2, 1, 0]], .node [2] []), ([[1, 0, 1, 0], [1, 2]], .node [2] []), ([[1, 0, 1, 0], [1, 0, 1, 2], [1, 2, 1, 0]], .node [2] [])]), ([[1], [2, 1, 0]], .node [2, 1] []), ([[1, 0], [1, 2]], .node [2] [([[2, 0, 1], [2, 1]], .node [1, 1, 1] [([[1, 1, 1]], .node [1, 1] [([[1, 1, 0, 1]], .node [0] [([[0, 0, 1]], .node [1, 2] [([[1, 1, 2, 0]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [1, 2, 1] [])])])])])])]), ([[1, 0, 1], [2]], .node [2] [([[1, 2, 0, 1]], .node [2, 1] [([[1, 2, 1, 0], [1, 2, 1, 2]], .node [1] [([[1, 1, 0, 1]], .node [1, 1, 1] [([[1, 1, 1]], .node [1, 1] [])])])])]), ([[1, 0, 1], [1, 2], [2, 1, 0]], .node [2] [])]),
  ([0, 1, 2, 2], .node [] [([[1, 2, 2, 0]], .node [2] [([[2, 0, 1], [2, 2]], .node [2, 2] [])]), ([[2, 0, 1, 2]], .node [2, 2] [([[1, 2], [2, 2, 2, 0]], .node [2, 2, 2] []), ([[1, 2, 2], [2, 2, 0]], .node [1, 2, 2] [([[2, 1, 2]], .node [0, 1, 2, 0] [([[0, 0, 1, 2]], .node [0] [([[2, 0, 0]], .node [1, 2] [([[1, 2, 0]], .node [0, 1, 2] [([[0, 1, 2, 0]], .node [0, 1, 2, 1] [([[1, 0, 1, 2]], .node [0, 0] [([[0, 0, 0]], .node [0, 0, 2, 2] [([[0, 0, 2]], .node [0, 1, 1, 2] [([[2, 0, 1, 1]], .node [0, 1, 0, 2] [([[2, 0, 1, 0]], .node [2, 1, 2] [([[2, 2, 1]], .node [1] [([[2, 1, 0]], .node [2, 2, 1] [([[2, 2, 2]], .node [2, 0, 1, 2] [])])])])])])])])])])])])])]), ([[2, 2]], .node [2] []), ([[1, 2, 2, 2], [2, 2, 2, 0]], .node [2] [])]), ([[2, 2, 0, 1]], .node [2] [([[1], [2, 2, 2, 0]], .node [2, 2] []), ([[1, 2, 2], [2, 0]], .node [2, 2] [([[2, 2, 2]], .node [1, 2, 2] [([[2, 2, 1]], .node [0, 1, 2, 0] [])])]), ([[1, 2], [2, 2, 2, 0]], .node [2, 2, 2] [([[2, 0, 1], [2, 2, 2, 2]], .node [0, 2, 2, 2] [([[2, 2, 0, 2]], .node [0, 2] [([[2, 0, 2, 0]], .node [2, 1] [([[2, 2, 1, 0]], .node [1, 2, 2] [([[2, 2, 1, 2]], .node [1, 2] [([[2, 1, 2, 0]], .node [1, 1] [([[2, 1, 1, 0]], .node [0, 0] [([[2, 0, 0, 0]], .node [0] [([[2, 0, 0, 1], [2, 2, 0, 0]], .node [1, 2, 1] [([[1, 0, 1]], .node [0, 1, 1, 2] [])])])])])])])])])])]), ([[1, 2, 2], [2, 0, 1], [2, 2, 2, 0]], .node [2, 2] []), ([[1, 2, 2], [2, 0, 1, 2], [2, 2, 2, 0]], .node [2, 2] [])]), ([[1], [2, 2, 0]], .node [2] [([[2, 2, 2, 0]], .node [2, 2] [])]), ([[1, 2], [2, 0]], .node [0] [([[0, 0, 1], [2, 2]], .node [2] [])]), ([[1, 2], [2, 0, 1], [2, 2, 0]], .node [0] [([[2, 0, 0]], .node [0, 1, 2] [])])]),
  ([0, 1, 2, 3], .node [] [([[1, 2, 3, 0]], .node [3] [([[2], [3, 3, 0, 1]], .node [1] [([[3, 1, 0, 1]], .node [2] [([[3, 2, 0, 1]], .node [0] [([[3, 0, 0, 1]], .node [2, 2] [])])])]), ([[2, 3], [3, 0, 1]], .node [2, 3] []), ([[2, 3], [3, 0, 1, 2], [3, 3, 0, 1]], .node [1, 2, 3] [([[3, 1, 2]], .node [0, 2, 3] [([[3, 0, 2]], .node [0, 2, 2, 3] [([[2, 2, 3, 0]], .node [2, 2, 3] [([[3, 2, 2]], .node [2, 3] [([[1, 2, 3, 2], [3, 2, 3, 0]], .node [2, 3, 3] [])])])])])])]), ([[2, 3, 0, 1]], .node [0, 3] [([[0, 3, 0], [1, 2, 3]], .node [2, 3, 0, 3] [([[3, 0, 1, 2], [3, 2, 3, 0]], .node [2, 3] [([[2, 3, 2]], .node [2, 3, 2] [([[3, 2, 0, 1]], .node [2] [([[2, 0]], .node [3, 2] [([[2, 3, 3]], .node [3] [([[3, 3, 0]], .node [0, 1, 2, 2] [([[2, 2, 0, 1]], .node [0, 1, 3] [([[0, 1, 3, 0]], .node [0, 0] [([[0, 0, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 1, 3, 3] [([[3, 0, 1, 3]], .node [2, 2, 2, 2] [([[2, 2, 2]], .node [0, 1] [([[0, 1, 0]], .node [0, 1, 0, 3] [([[3, 0, 1, 0]], .node [0, 1, 2] [([[0, 1, 2, 0]], .node [2, 3, 3] [])])])])])])])])])])])])])])])]), ([[1, 2], [3, 0]], .node [0] []), ([[1, 2], [3, 0, 3, 0]], .node [0, 1, 3] [([[3, 0, 1]], .node [0, 2, 3] [([[2, 3, 0, 2]], .node [0, 0] [([[3, 0, 0, 0]], .node [0] [([[2, 3, 0, 0], [3, 0, 0, 1]], .node [0, 2] [([[3, 0, 2, 0]], .node [0, 3, 3] [([[2, 3, 0, 3]], .node [0, 1] [])])])])])])]), ([[1, 2, 3, 0], [3, 0]], .node [3] []), ([[0, 3, 0], [1, 2], [3]], .node [3] []), ([[1, 2, 3, 0], [3, 0, 1, 2], [3, 0, 3, 0]], .node [3] [])]), ([[3, 0, 1, 2]], .node [0, 1, 1, 3] [([[1, 1, 3, 0], [1, 2, 3, 0]], .node [3] [([[2], [3, 3, 0, 1]], .node [1] [([[3, 1, 0, 1]], .node [2] [([[3, 2, 0, 1]], .node [3, 3, 3] [([[3, 3, 3]], .node [2, 3] [([[1, 2, 3, 2], [3, 2, 3, 0]], .node [3, 3] [])])])])]), ([[2, 3], [3, 3, 0, 1]], .node [1, 2, 3] [([[3, 1, 2]], .node [0, 2, 3] [([[3, 0, 2]], .node [0, 2, 2, 3] [([[2, 2, 3, 0]], .node [2, 2, 3] [([[3, 2, 2]], .node [2, 3] [([[1, 2, 3, 2], [3, 2, 3, 0]], .node [2, 3, 3] [])])])])])])]), ([[1, 3, 0, 1], [2, 3, 0, 1]], .node [0, 1, 3] [([[0, 1, 3, 0], [1, 2, 3]], .node [0, 3] [([[0, 3, 0]], .node [0, 0] [([[0, 0, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 1] [([[0, 1, 0]], .node [0, 1, 0, 3] [([[3, 0, 1, 0]], .node [0, 1, 0] [([[0, 0, 1]], .node [0] [([[2, 3, 0, 0]], .node [0, 1, 2, 0] [([[2, 0, 0, 1]], .node [2, 0] [([[2, 3, 2]], .node [2] [([[2, 0, 1, 2], [3, 2, 0]], .node [2, 3] [([[3, 2, 3, 0]], .node [2, 3, 2] [])])])])])])])])])])])])]), ([[3, 0, 1, 1]], .node [0, 2, 3] [([[0, 2, 3, 0], [1, 2, 3]], .node [0, 1, 3] [([[0, 1, 3, 0]], .node [0, 1, 2, 2] [([[2, 0, 1, 2]], .node [0, 1, 3, 3] [([[2, 3, 0, 1], [3, 3, 0, 1]], .node [3] [([[2, 3, 3, 0]], .node [3, 3] [])]), ([[3, 0, 1, 3]], .node [0, 1, 2, 1] [([[1, 0, 1, 2]], .node [0, 1, 1] [([[0, 1, 1, 0]], .node [0, 1, 0, 3] [([[0, 3, 0, 1], [2, 3, 0, 1]], .node [0, 3] []), ([[3, 0, 1, 0]], .node [0, 1, 2] [([[0, 1, 2, 0]], .node [2, 0, 1, 2] [([[1, 2, 0, 1], [2, 3, 2, 0]], .node [3] [([[3, 3, 0]], .node [0, 2, 3, 3] [([[3, 0, 2, 3]], .node [3, 0, 1, 3] [([[1, 3, 0, 1], [2, 3, 3, 0]], .node [3, 2] [([[3, 2, 0]], .node [2, 3] [([[2, 3, 0]], .node [2, 2] [([[2, 2, 0]], .node [1, 2, 3] [([[3, 1, 2]], .node [1, 2] [])])])])])])]), ([[2, 3, 3, 0], [3, 3, 0, 1]], .node [3, 3] [])]), ([[3, 2, 0, 1]], .node [2] [([[2, 3]], .node [2, 3] []), ([[2, 3, 2, 0]], .node [2, 3] [([[2, 3, 0]], .node [2, 2] [([[2, 2, 0]], .node [1, 2, 3] [([[3, 1, 2]], .node [1, 2] [([[1, 2, 0]], .node [2, 1] [([[2, 1, 0]], .node [2, 0] [([[2, 0, 0]], .node [3, 1, 2] [([[3, 3, 1]], .node [3, 2] [([[2, 3, 3], [3, 3, 2, 0]], .node [3] [([[3, 3, 0]], .node [3, 1] [([[3, 1, 0]], .node [2, 3, 3] [([[3, 2, 3]], .node [3, 2, 3] [])])])])])])])])])])])])])]), ([[1, 2, 0, 1], [2, 3, 0]], .node [1, 2, 3] [([[3, 1, 2]], .node [1, 2] [])])])]), ([[1, 1, 0, 1], [2, 3, 0]], .node [1, 2, 3] [([[3, 1, 2]], .node [1, 2] [([[1, 2, 0]], .node [1, 1] [([[2, 3, 1], [3, 1, 1, 0]], .node [1] [([[3, 1, 0]], .node [1, 1, 1, 1] [([[3, 1, 1, 1]], .node [1, 1, 2] [([[1, 1, 2, 0]], .node [0, 1, 0, 3] [([[3, 0, 1, 0]], .node [0, 1, 2] [([[0, 1, 2, 0]], .node [3, 1, 2] [([[3, 3, 1]], .node [1, 1, 2, 3] [([[3, 1, 1, 2]], .node [2, 0, 1, 2] [([[3, 2, 0, 1]], .node [2] [([[2, 3, 2, 0]], .node [2, 2] [([[2, 2, 0]], .node [3, 2] [([[2, 3, 3], [3, 3, 2, 0]], .node [3] [([[3, 3, 0]], .node [2, 1] [([[2, 1, 0]], .node [2, 3, 3] [([[3, 2, 3]], .node [3, 2, 3] [])])])])])])])])])])])])])])])])])])]), ([[2, 1, 0, 1], [2, 3, 0, 1]], .node [0, 3] [([[0, 3, 0]], .node [0, 0] [([[0, 0, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 1] [([[0, 1, 0]], .node [0, 1, 0, 3] [([[3, 0, 1, 0]], .node [0, 1, 2] [([[0, 1, 2, 0]], .node [0, 1, 0] [([[0, 0, 1]], .node [0] [([[2, 3, 0, 0]], .node [0, 1, 2, 0] [([[2, 0, 0, 1]], .node [2, 0] [([[2, 3, 2]], .node [2] [([[3, 2, 0]], .node [2, 3] [([[3, 2, 3, 0]], .node [2, 3, 2] [])])])])])])])])])])])])])])]), ([[2, 2, 0, 1], [2, 3, 0, 1]], .node [0, 3] [([[0, 3, 0]], .node [0, 0] [([[0, 0, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 1] [([[0, 1, 0]], .node [0, 1, 0, 3] [([[3, 0, 1, 0]], .node [0, 1, 0] [([[0, 0, 1]], .node [0] [([[2, 3, 0, 0]], .node [0, 1, 2, 0] [([[2, 0, 0, 1]], .node [2, 0] [([[2, 3, 2]], .node [2] [([[2, 0, 1, 2], [3, 2, 0]], .node [2, 3] [([[3, 2, 3, 0]], .node [2, 2] [([[3, 2, 2, 0]], .node [2, 3, 2] [])])])])])])])])])])])])])]), ([[1, 3, 0, 1], [2, 3, 0]], .node [1, 2, 3] [([[3, 1, 2]], .node [0, 1, 2, 2] [([[2, 0, 1, 2]], .node [1, 2] [([[1, 2, 0]], .node [1, 3] [([[2, 3, 1], [3, 1, 3, 0]], .node [0, 1, 3, 3] [([[3, 0, 1, 3]], .node [0, 1, 2, 1] [([[1, 0, 1, 2]], .node [1] [([[3, 1, 0]], .node [1, 3, 1] [([[1, 3, 1, 0]], .node [0, 1, 0, 3] [([[3, 0, 1, 0]], .node [0, 1, 2] [([[0, 1, 2, 0]], .node [3, 1, 2] [([[3, 3, 1]], .node [2, 0, 1, 2] [([[3, 2, 0, 1]], .node [2] [([[2, 3, 2, 0]], .node [2, 2] [([[2, 2, 0]], .node [3, 2] [([[2, 3, 3], [3, 3, 2, 0]], .node [3] [([[3, 3, 0]], .node [2, 1] [([[2, 1, 0]], .node [2, 3, 3] [([[3, 2, 3]], .node [3, 2, 3] [])])])])])])])])])])])])])])])])])])])]), ([[1], [2, 3, 0]], .node [3] [([[2, 3, 3, 0]], .node [1] [([[2, 3, 1, 0]], .node [2] [([[2, 3, 2, 0]], .node [3, 3, 3] [([[3, 3, 3]], .node [2, 3] [([[3, 2]], .node [3, 3] [])])])])])]), ([[1, 2, 3, 0], [2, 3, 0]], .node [3] []), ([[3, 0, 2]], .node [0, 1, 3] [([[0, 1, 3, 0], [1, 2, 3]], .node [0, 1, 2, 2] [([[2, 0, 1, 2]], .node [0, 2] [([[0, 2, 0]], .node [3, 0, 2] [([[3, 3, 0]], .node [0, 1, 3, 3] [([[3, 0, 1, 3]], .node [0, 2, 3, 3] [([[0, 2, 3]], .node [3, 0, 1, 3] [([[1, 3, 0, 1], [2, 3, 3, 0]], .node [3, 2] [([[3, 2, 0]], .node [3, 1] [([[3, 1, 0]], .node [1, 3] [([[2, 3, 1], [3, 1, 3, 0]], .node [3, 0] [([[3, 0, 0]], .node [1, 3, 1] [([[1, 3, 1, 0]], .node [2, 0, 1, 2] [([[1, 2, 0, 1], [2, 3, 2, 0]], .node [2, 3] [([[2, 3, 0]], .node [2, 2] [([[2, 2, 0]], .node [1, 2, 3] [([[3, 1, 2]], .node [1, 2] [])])])])])])])])])])])])])]), ([[0, 2, 0, 1], [2, 3]], .node [2, 3] [([[3, 2]], .node [2] [])])]), ([[2, 2, 0, 1], [2, 3, 0, 1]], .node [0, 3] [([[0, 3, 0]], .node [0, 0] [([[0, 0, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 1] [([[0, 1, 0]], .node [0, 2, 2, 3] [([[2, 3, 0, 2]], .node [0, 1, 0, 3] [([[3, 0, 1, 0]], .node [0, 1, 0] [([[0, 0, 1]], .node [0] [([[2, 3, 0, 0]], .node [0, 1, 2, 0] [([[2, 0, 0, 1]], .node [2, 0] [([[2, 3, 2]], .node [2] [([[2, 0, 1, 2], [3, 2, 0]], .node [2, 3] [([[3, 2, 3, 0]], .node [2, 2] [([[3, 2, 2, 0]], .node [2, 3, 2] [])])])])])])])])])])])])])])]), ([[1, 2, 3, 0], [1, 3, 0]], .node [3] [([[2], [3, 3, 0, 1]], .node [1] [([[3, 1, 0, 1]], .node [2] [([[3, 2, 0, 1]], .node [3, 3, 3] [([[3, 3, 3]], .node [2, 3] [([[1, 2, 3, 2], [3, 2, 3, 0]], .node [3, 3] [])])])])]), ([[2, 3], [3, 3, 0, 1]], .node [1, 2, 3] [([[3, 1, 2]], .node [1, 3] [([[1, 2, 3, 1], [3, 1, 3, 0]], .node [0, 2, 2, 3] [([[2, 2, 3, 0]], .node [2, 2, 3] [([[3, 2, 2]], .node [2, 3] [([[1, 2, 3, 2], [3, 2, 3, 0]], .node [2, 3, 3] [])])])])])])]), ([[1, 3, 0, 1], [2, 3, 0]], .node [0, 1, 3, 3] [([[1, 2, 3, 0], [1, 3, 3, 0]], .node [3] []), ([[3, 0, 1, 3]], .node [0, 1, 0, 3] [([[1, 0, 3, 0], [1, 2, 3, 0]], .node [3] []), ([[3, 0, 1, 0]], .node [0] [([[0, 0], [1, 2, 3]], .node [1, 2, 3] [([[3, 1, 2]], .node [0, 1, 2, 2] [([[2, 0, 1, 2]], .node [1, 2] [([[1, 2, 0]], .node [1, 3] [([[2, 3, 1], [3, 1, 3, 0]], .node [0, 0] [])])])])]), ([[1, 2], [3, 0, 0]], .node [0, 3] [([[3, 0, 3, 0]], .node [0, 0] [([[0, 0, 1]], .node [0, 2] [([[2, 0, 1]], .node [0, 3, 3] [([[3, 3, 0, 1]], .node [3] [([[2, 3, 3, 0]], .node [3, 3, 3] [([[3, 3, 3]], .node [3, 3] [])])])])])])]), ([[0, 0, 1, 2], [1, 2, 3], [3, 0, 0]], .node [1, 2, 3] [([[3, 1, 2]], .node [0, 1, 2, 2] [([[2, 0, 1, 2]], .node [1, 2] [([[1, 2, 0]], .node [1, 3] [([[2, 3, 1], [3, 1, 3, 0]], .node [0, 0] [([[0, 0, 0]], .node [0, 2] [([[0, 2, 0]], .node [0, 0, 2, 3] [([[0, 0, 2]], .node [0, 1, 2, 1] [([[1, 0, 1, 2]], .node [1] [([[3, 1, 0]], .node [1, 3, 1] [([[1, 3, 1, 0]], .node [0, 2, 2, 3] [([[0, 2, 2]], .node [0, 1, 2] [([[0, 1, 2, 0]], .node [3, 1, 2] [([[3, 3, 1]], .node [1, 0] [([[1, 0, 0]], .node [2, 0, 1, 2] [([[3, 2, 0, 1]], .node [2] [([[2, 3, 2, 0]], .node [2, 2] [([[2, 2, 0]], .node [3, 2] [([[2, 3, 3], [3, 3, 2, 0]], .node [3] [([[3, 3, 0]], .node [2, 1] [([[2, 1, 0]], .node [2, 3, 3] [([[3, 2, 3]], .node [3, 2, 3] [])])])])])])])])])])])])])])])])])])])])])])])])]), ([[0], [1, 3, 0, 1], [2, 3]], .node [3] [([[3, 3, 0, 1]], .node [3, 3, 3] [([[3, 3, 3]], .node [2, 3] [([[3, 2]], .node [2] [([[2, 0, 1]], .node [0] [])])])])]), ([[0, 1, 3, 0], [1], [2, 3]], .node [1] []), ([[0, 1, 3, 0], [1, 2, 3, 0], [1, 3, 0, 1], [2, 3]], .node [3] [([[3, 3, 0, 1]], .node [1, 2, 3] [([[3, 1, 2]], .node [0, 2, 2, 3] [([[2, 2, 3, 0]], .node [2, 2, 3] [([[3, 2, 2]], .node [2, 3] [([[1, 2, 3, 2], [3, 2, 3, 0]], .node [2, 3, 3] [])])])])])])]), ([[0, 2, 3, 0], [1], [2, 3]], .node [1] [])]), ([[0, 1], [1, 2, 3], [1, 3, 0]], .node [3] [([[3, 3, 0]], .node [2, 3] [([[3, 2]], .node [2] [([[2, 0]], .node [2, 2] [([[2, 2, 0]], .node [1, 2, 3] [([[3, 1, 2]], .node [0, 3] [([[0, 3, 0]], .node [1, 2] [([[1, 2, 0]], .node [3, 2] [])])])])])])])])]), ([[1], [2, 3, 0]], .node [3] [([[2, 3, 3, 0]], .node [1] [([[2, 3, 1, 0]], .node [3, 3] [([[3, 0, 1, 2], [3, 3]], .node [2] [([[2, 3, 2, 0]], .node [3, 3, 3] [])])])])]), ([[1, 2], [3, 0]], .node [0] [([[0, 0, 1], [2, 3]], .node [3, 3, 3] [([[3, 3, 3]], .node [3, 3] [([[3, 3, 0, 1]], .node [1, 2, 3] [([[3, 1, 2]], .node [1, 2] [])])])])]), ([[2], [3, 0, 1]], .node [0, 1, 2, 2] [([[1, 2, 2, 0], [1, 2, 3, 0]], .node [3] [([[3, 3, 0, 1]], .node [1] [([[3, 1, 0, 1]], .node [2] [([[3, 2, 0, 1]], .node [3, 3, 3] [([[3, 3, 3]], .node [2, 3] [([[1, 2, 3, 2], [3, 2, 3, 0]], .node [3, 3] [])])])])])])]), ([[1], [2], [3, 0]], .node [3, 3, 3] [([[3, 3, 3]], .node [3, 3] [])]), ([[1, 2], [2, 3, 0], [3, 0, 1]], .node [0] [([[3, 0, 0]], .node [0, 2, 3] [([[3, 0, 2]], .node [0, 0] [([[0, 0, 1]], .node [0, 2] [([[2, 0, 1]], .node [0, 1] [([[1, 0, 1]], .node [1, 1, 2] [([[2, 3, 1, 1]], .node [1, 2] [([[3, 1, 2, 0]], .node [1, 2, 3] [([[2, 3, 1, 2]], .node [1, 1] [([[3, 1, 1, 0]], .node [1, 3] [([[3, 1, 3, 0]], .node [1, 3, 1] [([[2, 3, 1, 3]], .node [0, 1, 2] [])])])])])])])])])])])])])
]

private theorem refutationTrees_keys :
    refutationTrees.map Prod.fst = canonicalPatterns := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem refutationTrees_part1 :
    ((refutationTrees.take 16).all fun (t, tree) =>
      checkRefuteTree t t.length .empty tree) = true := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem refutationTrees_part2 :
    (((refutationTrees.drop 16).take 6).all fun (t, tree) =>
      checkRefuteTree t t.length .empty tree) = true := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem refutationTrees_part3 :
    ((refutationTrees.drop 22).all fun (t, tree) =>
      checkRefuteTree t t.length .empty tree) = true := by
  decide

theorem refutationTrees_verified :
    refutationTrees.map Prod.fst = canonicalPatterns ∧
    ∀ p ∈ refutationTrees, checkRefuteTree p.1 p.1.length .empty p.2 = true := by
  refine ⟨refutationTrees_keys, fun p hp => ?_⟩
  have h1 := List.all_eq_true.mp refutationTrees_part1
  have h2 := List.all_eq_true.mp refutationTrees_part2
  have h3 := List.all_eq_true.mp refutationTrees_part3
  have hsplit : refutationTrees.take 16 ++ ((refutationTrees.drop 16).take 6 ++ (refutationTrees.drop 16).drop 6) =
      refutationTrees := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [← hsplit, List.mem_append, List.mem_append] at hp
  rcases hp with hp1 | hp2 | hp3
  · exact h1 p hp1
  · exact h2 p hp2
  · have hp3' : p ∈ refutationTrees.drop 22 := by simpa [List.drop_drop] using hp3
    exact h3 p hp3'

end CertifiedRefutation

section Theorem5AndCorollary6

/-- **Canonical Pattern Reduction** (Section 4, p. 4):
For any alphabet `[DecidableEq A]` and word `t : List A` with `1 ≤ t.length ≤ 4`,
let `φ := fun a : A => ⟨((firstOccurrences t).idxOf a) % 4, Nat.mod_lt _ (by decide)⟩`.
If `X : Finset (List A)` is a prefix code of height `≤ h` (`h = t.length`) with
`t ∉ Pref (WordMonoid X)`, then the image `X₀ := (X.filter (fun x => ∀ c ∈ x, c ∈ t)).image (List.map φ)`
is a prefix code of height `≤ h` over `Fin 4` with `t.map φ ∈ canonicalPatterns`
and `t.map φ ∉ Pref (WordMonoid X₀)`; furthermore any separator `s₀ : List (Fin 4)`
with letters in `t.map φ` lifts back along `t` to a separator `s` over `t` whose
boundary graph cycle embeds into the boundary graph of `X₀` on `t.map φ ++ s₀`. -/
private theorem firstOccurrences_nodup {α : Type*} [DecidableEq α] (w : List α) :
    (firstOccurrences w).Nodup := by
  induction w with
  | nil => simp [firstOccurrences]
  | cons a rest ih =>
    simp only [firstOccurrences, List.nodup_cons, List.mem_filter, bne_iff_ne]
    refine ⟨fun h => h.2 rfl, ih.filter _⟩

private theorem firstOccurrences_length_le {α : Type*} [DecidableEq α] (w : List α) :
    (firstOccurrences w).length ≤ w.length := by
  induction w with
  | nil => simp [firstOccurrences]
  | cons a rest ih =>
    simp only [firstOccurrences, List.length_cons]
    have hle := List.length_filter_le (· != a) (firstOccurrences rest)
    omega

private theorem filter_map_eq_map_filter {α β : Type*} (f : α → β) (p : β → Bool) (q : α → Bool)
    (l : List α) (hpq : ∀ x ∈ l, p (f x) = q x) :
    (l.map f).filter p = (l.filter q).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := hpq x (by simp)
    have ih' := ih (fun y hy => hpq y (by simp [hy]))
    simp only [List.map_cons, List.filter_cons, hx]
    cases q x <;> simp [ih']

private theorem firstOccurrences_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (w : List α) (hinj : ∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b) :
    firstOccurrences (w.map f) = (firstOccurrences w).map f := by
  induction w with
  | nil => simp [firstOccurrences]
  | cons a rest ih =>
    have ih' := ih (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))
    simp only [List.map_cons, firstOccurrences, ih']
    congr 1
    apply filter_map_eq_map_filter
    intro x hx
    have hx_in : x ∈ rest := (mem_firstOccurrences_iff rest x).mp hx
    by_cases hxa : x = a
    · subst hxa; simp
    · have hf : f x ≠ f a := fun h => hxa (hinj x (by simp [hx_in]) a (by simp) h)
      have h1 : (f x != f a) = true := bne_iff_ne.mpr hf
      have h2 : (x != a) = true := bne_iff_ne.mpr hxa
      rw [h1, h2]

private theorem mem_wordsFin4_iff (m n : ℕ) (w : List (Fin 4)) :
    w ∈ wordsFin4 m n ↔ w.length = n ∧ ∀ c ∈ w, c.val < m := by
  induction n generalizing w with
  | zero =>
    simp only [wordsFin4, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨rfl, fun c hc => by simp at hc⟩
    · exact fun h => h.1
  | succ n ih =>
    simp only [wordsFin4, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨a, ha, u, hu, rfl⟩
      obtain ⟨hlen, hlt⟩ := (ih u).mp hu
      refine ⟨by simp [hlen], fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact hlt c hc
    · rintro ⟨hlen, hlt⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        refine ⟨a, hlt a (by simp), u, (ih u).mpr ⟨by simpa using hlen, fun c hc => hlt c (by simp [hc])⟩, rfl⟩

theorem reduction_to_canonical_pattern {A : Type*} [DecidableEq A]
    {h : ℕ} (hh₁ : 1 ≤ h) (hh₄ : h ≤ 4)
    (X : Finset (List A)) (hprefix : IsPrefixCode (X : Set (List A)))
    (hheight : HasMaxHeight (X : Set (List A)) h)
    (t : List A) (ht_len : t.length = h) (ht_pref : t ∉ Pref (WordMonoid (X : Set (List A)))) :
    let occ := firstOccurrences t
    let φ : A → Fin 4 := fun a => ⟨(occ.idxOf a) % 4, Nat.mod_lt _ (by decide)⟩
    let t₀ := t.map φ
    let X₀ : Finset (List (Fin 4)) := (X.filter fun x => ∀ c ∈ x, c ∈ t).image (List.map φ)
    t₀ ∈ canonicalPatterns ∧
    t₀.length = h ∧
    IsPrefixCode (X₀ : Set (List (Fin 4))) ∧
    HasMaxHeight (X₀ : Set (List (Fin 4))) h ∧
    t₀ ∉ Pref (WordMonoid (X₀ : Set (List (Fin 4)))) ∧
    (∀ s₀ : List (Fin 4), (∀ c ∈ s₀, c ∈ t₀) →
      ∃ s : List A, s.map φ = s₀ ∧ s.length = s₀.length ∧ (∀ c ∈ s, c ∈ t) ∧
        (∀ hv : t ++ s ≠ [], ∀ hv₀ : t₀ ++ s₀ ≠ [],
          HasBoundaryCycle (X : Set (List A)) (t ++ s) hv →
          HasBoundaryCycle (X₀ : Set (List (Fin 4))) (t₀ ++ s₀) hv₀)) := by
  intro occ φ t₀ X₀
  have hocc_le_h : occ.length ≤ h := ht_len ▸ firstOccurrences_length_le t
  have hocc_le_4 : occ.length ≤ 4 := le_trans hocc_le_h hh₄
  have hocc_nodup : occ.Nodup := firstOccurrences_nodup t
  have hφ_lt : ∀ c ∈ t, (φ c).val < h := by
    intro c hc
    have hmem : c ∈ occ := (mem_firstOccurrences_iff t c).mpr hc
    have hidx : occ.idxOf c < occ.length := List.idxOf_lt_length_of_mem hmem
    have hidx4 : occ.idxOf c < 4 := lt_of_lt_of_le hidx hocc_le_4
    dsimp [φ]
    rw [Nat.mod_eq_of_lt hidx4]
    exact lt_of_lt_of_le hidx hocc_le_h
  have hφ_inj : ∀ a ∈ t, ∀ b ∈ t, φ a = φ b → a = b := by
    intro a ha b hb hfab
    have hmem_a : a ∈ occ := (mem_firstOccurrences_iff t a).mpr ha
    have hmem_b : b ∈ occ := (mem_firstOccurrences_iff t b).mpr hb
    have hia : occ.idxOf a < 4 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem_a) hocc_le_4
    have hib : occ.idxOf b < 4 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem_b) hocc_le_4
    have hval := congrArg Fin.val hfab
    dsimp [φ] at hval
    rw [Nat.mod_eq_of_lt hia, Nat.mod_eq_of_lt hib] at hval
    have hgeta := List.getElem_idxOf (xs := occ) (x := a) (List.idxOf_lt_length_of_mem hmem_a)
    have hgetb := List.getElem_idxOf (xs := occ) (x := b) (List.idxOf_lt_length_of_mem hmem_b)
    calc a = occ[occ.idxOf a]'(List.idxOf_lt_length_of_mem hmem_a) := hgeta.symm
      _ = occ[occ.idxOf b]'(List.idxOf_lt_length_of_mem hmem_b) := by simp only [hval]
      _ = b := hgetb
  have hmap_inj : ∀ u v : List A, (∀ c ∈ u, c ∈ t) → (∀ c ∈ v, c ∈ t) →
      u.map φ = v.map φ → u = v := by
    intro u
    induction u with
    | nil =>
      intro v _ _ hmap
      cases v with
      | nil => rfl
      | cons _ _ => simp at hmap
    | cons a us ih =>
      intro v hu hv hmap
      cases v with
      | nil => simp at hmap
      | cons b vs =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        have hab : a = b := hφ_inj a (hu a (by simp)) b (hv b (by simp)) hmap.1
        subst hab
        congr 1
        exact ih vs (fun c hc => hu c (by simp [hc])) (fun c hc => hv c (by simp [hc])) hmap.2
  have ht₀_can : t₀ ∈ canonicalPatterns := by
    simp only [canonicalPatterns, List.mem_flatMap, List.mem_range, List.mem_filter]
    refine ⟨h - 1, by omega, ?_, ?_⟩
    · have hh_eq : h - 1 + 1 = h := by omega
      rw [hh_eq, mem_wordsFin4_iff]
      refine ⟨by simp [t₀, ht_len], fun c hc => ?_⟩
      rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
      exact hφ_lt a ha
    · dsimp [isCanonical]
      rw [beq_iff_eq]
      have hocc_map : firstOccurrences t₀ = occ.map φ := firstOccurrences_map_inj φ t hφ_inj
      rw [hocc_map, List.length_map]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_map, List.length_map, List.getElem_range] at hk1 hk2 ⊢
        apply Fin.ext
        dsimp [φ]
        have hidx_eq : occ.idxOf (occ[k]'hk1) = k := List.Nodup.idxOf_getElem hocc_nodup k hk1
        simp [hidx_eq]
  have ht₀_len : t₀.length = h := by simp [t₀, ht_len]
  have hX₀_prefix : IsPrefixCode (X₀ : Set (List (Fin 4))) := by
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hne := hprefix.1 x (Finset.mem_coe.mpr hxX)
      intro hnil
      apply hne
      simpa using congrArg List.length hnil
    · intro y₁ hy₁ y₂ hy₂ hpref
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨x₂, hx₂, rfl⟩
      have hx₁X : x₁ ∈ X := (Finset.mem_filter.mp hx₁).1
      have hx₁_t : ∀ c ∈ x₁, c ∈ t := (Finset.mem_filter.mp hx₁).2
      have hx₂X : x₂ ∈ X := (Finset.mem_filter.mp hx₂).1
      have hx₂_t : ∀ c ∈ x₂, c ∈ t := (Finset.mem_filter.mp hx₂).2
      rcases hpref with ⟨c, hc⟩
      have htake_map : (x₂.take x₁.length).map φ = x₁.map φ := by
        rw [List.map_take, ← hc, List.take_left' (by simp)]
      have htake_eq : x₂.take x₁.length = x₁ :=
        hmap_inj _ _ (fun a ha => hx₂_t a (List.mem_of_mem_take ha)) hx₁_t htake_map
      have hpref_A : x₁ <+: x₂ := by
        refine ⟨x₂.drop x₁.length, ?_⟩
        have h := List.take_append_drop x₁.length x₂
        rwa [htake_eq] at h
      have heq_A := hprefix.2 x₁ (Finset.mem_coe.mpr hx₁X) x₂ (Finset.mem_coe.mpr hx₂X) hpref_A
      rw [heq_A]
  have hX₀_height : HasMaxHeight (X₀ : Set (List (Fin 4))) h := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    simpa using hheight x (Finset.mem_coe.mpr hxX)
  have ht₀_pref : t₀ ∉ Pref (WordMonoid (X₀ : Set (List (Fin 4)))) := by
    rintro ⟨s₀, ws₀, hws₀, hflat₀⟩
    have hws_lift : ∀ y ∈ ws₀, ∃ x ∈ X, (∀ c ∈ x, c ∈ t) ∧ x.map φ = y := by
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp (hws₀ y hy)) with ⟨x, hx, rfl⟩
      exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, rfl⟩
    have hlist_lift : ∃ ws : List (List A),
        (∀ x ∈ ws, x ∈ X ∧ ∀ c ∈ x, c ∈ t) ∧ ws.map (List.map φ) = ws₀ := by
      clear hflat₀
      induction ws₀ with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons y ys ih =>
        obtain ⟨x, hxX, hxt, rfl⟩ := hws_lift y (by simp)
        obtain ⟨xs, hxs, hmap⟩ := ih (fun z hz => hws₀ z (by simp [hz]))
          (fun z hz => hws_lift z (by simp [hz]))
        refine ⟨x :: xs, fun z hz => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hxX, hxt⟩
        · exact hxs z hz
    obtain ⟨ws, hws, hws_map⟩ := hlist_lift
    have h1 : (ws.flatten).map φ = t₀ ++ s₀ := by
      rw [List.map_flatten, hws_map, hflat₀]
    have hpref_map : (ws.flatten.take t.length).map φ = t.map φ := by
      rw [List.map_take, h1, List.take_left' (by simp [t₀])]
    have hws_t : ∀ c ∈ ws.flatten, c ∈ t := by
      intro c hc
      rcases List.mem_flatten.mp hc with ⟨x, hx, hcx⟩
      exact (hws x hx).2 c hcx
    have htake_eq : ws.flatten.take t.length = t :=
      hmap_inj _ _ (fun c hc => hws_t c (List.mem_of_mem_take hc)) (fun _ h => h) hpref_map
    have hs_eq : ws.flatten = t ++ ws.flatten.drop t.length := by
      have h := List.take_append_drop t.length ws.flatten
      rw [htake_eq] at h
      exact h.symm
    exact ht_pref ⟨ws.flatten.drop t.length, ws, fun x hx => Finset.mem_coe.mpr (hws x hx).1, hs_eq⟩
  refine ⟨ht₀_can, ht₀_len, hX₀_prefix, hX₀_height, ht₀_pref, ?_⟩
  intro s₀ hs₀
  have hchar_lift : ∀ c : Fin 4, c ∈ t₀ → ∃ a : A, a ∈ t ∧ φ a = c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  have hs_lift : ∃ s : List A, s.map φ = s₀ ∧ ∀ c ∈ s, c ∈ t := by
    induction s₀ with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons c cs ih =>
      obtain ⟨a, ha, rfl⟩ := hchar_lift c (hs₀ c (by simp))
      obtain ⟨s', hs', hs'_t⟩ := ih (fun d hd => hs₀ d (by simp [hd]))
      refine ⟨a :: s', by simp [hs'], fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ha
      · exact hs'_t d hd
  obtain ⟨s, hs_map, hs_t⟩ := hs_lift
  have hs_len : s.length = s₀.length := by
    simpa using congrArg List.length hs_map
  refine ⟨s, hs_map, hs_len, hs_t, ?_⟩
  intro hv hv₀ hcyc
  have hv_map : (t ++ s).map φ = t₀ ++ s₀ := by
    simp [t₀, List.map_append, hs_map]
  have hv_len : (t ++ s).length = (t₀ ++ s₀).length := by
    simpa using congrArg List.length hv_map
  have hv_t : ∀ c ∈ t ++ s, c ∈ t := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hc
    · exact hs_t c hc
  have hstream_map : ∀ i len : ℕ,
      (streamBlock (t ++ s) hv i len).map φ = streamBlock (t₀ ++ s₀) hv₀ i len := by
    intro i len
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, streamBlock, List.getElem_ofFn, streamLetter]
      simp only [← hv_map, List.getElem_map, List.length_map]
  have hmem_stream : ∀ (i len : ℕ) (c : A),
      c ∈ streamBlock (t ++ s) hv i len → c ∈ t := by
    intro i len c hc
    simp only [streamBlock, List.mem_ofFn] at hc
    rcases hc with ⟨k, rfl⟩
    exact hv_t _ (List.getElem_mem _)
  have hedge_map : ∀ i j : Fin (t ++ s).length,
      BoundaryEdge (X : Set (List A)) (t ++ s) hv i j →
      BoundaryEdge (X₀ : Set (List (Fin 4))) (t₀ ++ s₀) hv₀
        ⟨i.val, hv_len ▸ i.isLt⟩ ⟨j.val, hv_len ▸ j.isLt⟩ := by
    rintro i j ⟨x, hxX, hblock, hj⟩
    have hx_t : ∀ c ∈ x, c ∈ t := by
      intro c hc
      rw [← hblock] at hc
      exact hmem_stream i.val x.length c hc
    have hx₀ : x.map φ ∈ (X₀ : Set (List (Fin 4))) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxX, hx_t⟩))
    refine ⟨x.map φ, hx₀, ?_, ?_⟩
    · simp only [List.length_map]
      rw [← hstream_map, hblock]
    · simpa [hv_len] using hj
  have hwalk_map : ∀ {n : ℕ} {i j : Fin (t ++ s).length},
      BoundaryWalk (X : Set (List A)) (t ++ s) hv i j n →
      BoundaryWalk (X₀ : Set (List (Fin 4))) (t₀ ++ s₀) hv₀
        ⟨i.val, hv_len ▸ i.isLt⟩ ⟨j.val, hv_len ▸ j.isLt⟩ n := by
    intro n i j hw
    induction hw with
    | refl a => exact BoundaryWalk.refl _
    | step hedge _ ih => exact BoundaryWalk.step (hedge_map _ _ hedge) ih
  rcases hcyc with ⟨i, n, hn_pos, hwalk⟩
  exact ⟨⟨i.val, hv_len ▸ i.isLt⟩, n, hn_pos, hwalk_map hwalk⟩

/-- **Theorem 5** (Section 4, p. 4):
Let `1 ≤ h ≤ 4` and let `X` be a nonempty prefix code of height at most `h` over any alphabet `A`.
If `t` has length `h` and `t ∉ Pref (WordMonoid X)`, then there exists a separator `s` of length
at most `h`, using only letters of `t`, for which `wordPower (t ++ s) h ∉ Fact (WordMonoid X)`. -/
theorem theorem_5_min_height_delay_zero {A : Type*} [DecidableEq A]
    {h : ℕ} (hh₁ : 1 ≤ h) (hh₄ : h ≤ 4)
    (X : Finset (List A)) (hX : X.Nonempty)
    (hprefix : IsPrefixCode (X : Set (List A)))
    (hheight : HasMaxHeight (X : Set (List A)) h)
    (t : List A) (ht_len : t.length = h) (ht_pref : t ∉ Pref (WordMonoid (X : Set (List A)))) :
    ∃ s : List A, s.length ≤ h ∧ (∀ c ∈ s, c ∈ t) ∧
      wordPower (t ++ s) h ∉ Fact (WordMonoid (X : Set (List A))) := by
  have hred := reduction_to_canonical_pattern hh₁ hh₄ X hprefix hheight t ht_len ht_pref
  dsimp only at hred
  rcases hred with ⟨ht₀_mem, ht₀_len, hprefix₀, hheight₀, ht₀_pref, hlift⟩
  set occ := firstOccurrences t
  set φ : A → Fin 4 := fun a => ⟨(occ.idxOf a) % 4, Nat.mod_lt _ (by decide)⟩
  set t₀ := t.map φ
  set X₀ : Finset (List (Fin 4)) := (X.filter fun x => ∀ c ∈ x, c ∈ t).image (List.map φ)
  have ht₀_key : t₀ ∈ refutationTrees.map Prod.fst := by
    rw [refutationTrees_verified.1]
    exact ht₀_mem
  rcases List.mem_map.mp ht₀_key with ⟨⟨t', tree⟩, hp_mem, ht'⟩
  dsimp only at ht'
  subst ht'
  have hcheck : checkRefuteTree t₀ h .empty tree = true := by
    have hchk := refutationTrees_verified.2 (t₀, tree) hp_mem
    simpa [ht₀_len] using hchk
  have hcur_empty : Trie4.RepresentsSubset .empty X₀ := by
    refine ⟨trivial, fun w hw => ?_⟩
    cases w <;> simp [Trie4.contains] at hw
  obtain ⟨s₀, hv₀, hs₀_len, hs₀_mem_t₀, hno_cyc₀⟩ :=
    checkRefuteTree_sound hh₁ ht₀_len hprefix₀ hheight₀ ht₀_pref hcur_empty hcheck
  obtain ⟨s, _, hs_len, hs_mem_t, hcyc_imp⟩ := hlift s₀ hs₀_mem_t₀
  have hv : t ++ s ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [ht_len] at this
    omega
  have hno_cyc : ¬ HasBoundaryCycle (X : Set (List A)) (t ++ s) hv :=
    fun hc => hno_cyc₀ (hcyc_imp hv hv₀ hc)
  have hiff := lemma_3_prefix_cycle_iff_pow X hX hprefix hheight t s ht_len ht_pref
  refine ⟨s, hs_len ▸ hs₀_len, hs_mem_t, ?_⟩
  intro hfact
  exact hno_cyc (hiff.mpr hfact)

private def wordsOfLen {B : Type*} [Fintype B] [DecidableEq B] : ℕ → Finset (List B)
  | 0 => {[]}
  | n + 1 => (Finset.univ : Finset B).biUnion fun b => (wordsOfLen n).image (b :: ·)

private theorem mem_wordsOfLen_iff {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {w : List B} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [wordsOfLen, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    constructor
    · rintro ⟨b, u, hu, rfl⟩
      simp [ih.mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b u =>
        refine ⟨b, u, ih.mpr (by simpa using hlen), rfl⟩

private theorem exDict_length_four_or_five :
    ∀ x ∈ exDict, x.length = 4 ∨ x.length = 5 := by
  intro x hx
  have hx' : x ∈ exDict := hx
  revert x hx'
  decide

private theorem list_map_wordPower {α β : Type*} (f : α → β) (u : List α) (m : ℕ) :
    (wordPower u m).map f = wordPower (u.map f) m := by
  induction m with
  | zero => simp
  | succ m ih => simp [wordPower_succ, List.map_append, ih]

/-- **Corollary 6** (Section 4, p. 4):
The smallest height of a counterexample with `d = 0` and `|t| = k` is `5` on every finite
alphabet `B` with `2 ≤ Fintype.card B`:
1. No delay-zero counterexample exists at any height `1 ≤ h ≤ 4` (by `theorem_5_min_height_delay_zero`).
2. For any `[Fintype B]` with `2 ≤ Fintype.card B`, there exists a nonempty finite prefix code
   `Y : Finset (List B)` of height `5` (obtained as `π⁻¹(exDict)` for a surjection `π : B → Bool`)
   such that:
   - the set of length-5 words outside `Pref (WordMonoid Y)` is nonempty (`∃ t', ...`),
   - every `t'` of length `5` outside `Pref (WordMonoid Y)` satisfies:
     - for all `s'` with `s'.length ≤ 5` and all `m ≥ 1`, `wordPower (t' ++ s') m ∈ Fact (WordMonoid Y)`,
     - there exists `s'` of length `6` with `wordPower (t' ++ s') 5 ∉ Fact (WordMonoid Y)`. -/
theorem corollary_6_min_height_five_arbitrary_alphabet {B : Type*} [Fintype B] [DecidableEq B]
    (hcard : 2 ≤ Fintype.card B) :
    (∀ (h : ℕ), 1 ≤ h → h ≤ 4 →
      ∀ (X : Finset (List B)), X.Nonempty → IsPrefixCode (X : Set (List B)) →
        HasMaxHeight (X : Set (List B)) h →
        ∀ t : List B, t.length = h → t ∉ Pref (WordMonoid (X : Set (List B))) →
          ∃ s : List B, s.length ≤ h ∧ (∀ c ∈ s, c ∈ t) ∧
            wordPower (t ++ s) h ∉ Fact (WordMonoid (X : Set (List B)))) ∧
    (∃ (Y : Finset (List B)) (hY : Y.Nonempty),
      IsPrefixCode (Y : Set (List B)) ∧
      Height Y hY = 5 ∧
      (∃ t' : List B, t'.length = 5 ∧ t' ∉ Pref (WordMonoid (Y : Set (List B)))) ∧
      ∀ t' : List B, t'.length = 5 → t' ∉ Pref (WordMonoid (Y : Set (List B))) →
        (∀ s' : List B, s'.length ≤ 5 → ∀ m : ℕ, 1 ≤ m →
          wordPower (t' ++ s') m ∈ Fact (WordMonoid (Y : Set (List B)))) ∧
        (∃ s' : List B, s'.length = 6 ∧
          wordPower (t' ++ s') 5 ∉ Fact (WordMonoid (Y : Set (List B))))) := by
  refine ⟨fun h hh1 hh4 X hX hprefix hheight t ht_len ht_pref =>
    theorem_5_min_height_delay_zero hh1 hh4 X hX hprefix hheight t ht_len ht_pref, ?_⟩
  have h1lt : 1 < Fintype.card B := by omega
  obtain ⟨b₀, b₁, hne⟩ := Fintype.one_lt_card_iff.mp h1lt
  let π : B → Bool := fun b => decide (b = b₁)
  let liftBool : Bool → B := fun b => if b then b₁ else b₀
  have hπ_lift : ∀ b : Bool, π (liftBool b) = b := by
    intro b
    cases b
    · simp [π, liftBool, hne]
    · simp [π, liftBool]
  have hmap_lift : ∀ w : List Bool, (w.map liftBool).map π = w := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => simp [hπ_lift, ih]
  let Y : Finset (List B) := (wordsOfLen 4 ∪ wordsOfLen 5).filter (fun w => w.map π ∈ exDict)
  have hY_mem : ∀ w : List B, w ∈ Y ↔ w.map π ∈ exDict := by
    intro w
    simp only [Y, Finset.mem_filter, Finset.mem_union, mem_wordsOfLen_iff]
    constructor
    · exact fun h => h.2
    · intro hw
      refine ⟨?_, hw⟩
      have hlen := exDict_length_four_or_five (w.map π) hw
      simpa using hlen
  obtain ⟨x₀, hx₀⟩ := exDict_nonempty
  have hY_ne : Y.Nonempty := ⟨x₀.map liftBool, (hY_mem _).mpr (by simpa [hmap_lift] using hx₀)⟩
  have hY_prefix : IsPrefixCode (Y : Set (List B)) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx' : x.map π ∈ exDict := (hY_mem x).mp (Finset.mem_coe.mp hx)
      have hne_map := exDict_isPrefixCode.1 (x.map π) (Finset.mem_coe.mpr hx')
      intro hnil
      apply hne_map
      simp [hnil]
    · intro x hx y hy hpref
      have hx' : x.map π ∈ exDict := (hY_mem x).mp (Finset.mem_coe.mp hx)
      have hy' : y.map π ∈ exDict := (hY_mem y).mp (Finset.mem_coe.mp hy)
      rcases hpref with ⟨c, rfl⟩
      have hpref_map : x.map π <+: (x ++ c).map π := ⟨c.map π, by simp⟩
      have heq_map := exDict_isPrefixCode.2 _ (Finset.mem_coe.mpr hx') _ (Finset.mem_coe.mpr hy') hpref_map
      have hlen : x.length = (x ++ c).length := by
        simpa using congrArg List.length heq_map
      simp only [List.length_append] at hlen
      have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hc0
      simp
  have hY_height : Height Y hY_ne = 5 := by
    apply le_antisymm
    · rw [height_le_iff]
      intro w hw
      have hw' : w.map π ∈ exDict := (hY_mem w).mp (Finset.mem_coe.mp hw)
      simpa using exDict_hasMaxHeight_five (w.map π) (Finset.mem_coe.mpr hw')
    · have hex5 : ∃ x ∈ exDict, x.length = 5 := by
        have hmem := Finset.max'_mem (exDict.image List.length) (by simpa using exDict_nonempty)
        change Height exDict exDict_nonempty ∈ exDict.image List.length at hmem
        rw [exDict_height_eq_five, Finset.mem_image] at hmem
        rcases hmem with ⟨x, hx, hlen⟩
        exact ⟨x, hx, hlen⟩
      rcases hex5 with ⟨x, hx, hlen⟩
      have hmemY : x.map liftBool ∈ Y := (hY_mem _).mpr (by simpa [hmap_lift] using hx)
      have hle := le_height_of_mem (hX := hY_ne) hmemY
      simpa [hlen] using hle
  have hWM_iff : ∀ w : List B,
      w ∈ WordMonoid (Y : Set (List B)) ↔ w.map π ∈ WordMonoid (exDict : Set (List Bool)) := by
    intro w
    constructor
    · rintro ⟨ws, hws, rfl⟩
      refine ⟨ws.map (List.map π), ?_, ?_⟩
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_coe.mpr ((hY_mem x).mp (Finset.mem_coe.mp (hws x hx)))
      · simp [List.map_flatten]
    · rintro ⟨xs, hxs, hflat⟩
      induction xs generalizing w with
      | nil =>
        simp only [List.flatten_nil] at hflat
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length hflat.symm)
        subst hw0
        exact nil_mem_wordMonoid _
      | cons y ys ih =>
        simp only [List.flatten_cons] at hflat
        have hy_ex : y ∈ exDict := Finset.mem_coe.mp (hxs y (by simp))
        let x := w.take y.length
        let w' := w.drop y.length
        have hxw' : x ++ w' = w := List.take_append_drop y.length w
        have hx_map : x.map π = y := by
          dsimp [x]
          rw [List.map_take, ← hflat, List.take_left' (by simp)]
        have hw'_map : w'.map π = ys.flatten := by
          dsimp [w']
          rw [List.map_drop, ← hflat, List.drop_left' (by simp)]
        have hx_Y : x ∈ Y := (hY_mem x).mpr (hx_map ▸ hy_ex)
        have hw'_WM : w' ∈ WordMonoid (Y : Set (List B)) :=
          ih w' (fun z hz => hxs z (by simp [hz])) hw'_map.symm
        rw [← hxw']
        exact append_mem_wordMonoid (mem_wordMonoid_of_mem (Finset.mem_coe.mpr hx_Y)) hw'_WM
  have hPref_iff : ∀ w : List B,
      w ∈ Pref (WordMonoid (Y : Set (List B))) ↔ w.map π ∈ Pref (WordMonoid (exDict : Set (List Bool))) := by
    intro w
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s.map π, by simpa [List.map_append] using (hWM_iff (w ++ s)).mp hs⟩
    · rintro ⟨s₀, hs₀⟩
      refine ⟨s₀.map liftBool, (hWM_iff _).mpr ?_⟩
      simpa [List.map_append, hmap_lift] using hs₀
  have hFact_iff : ∀ w : List B,
      w ∈ Fact (WordMonoid (Y : Set (List B))) ↔ w.map π ∈ Fact (WordMonoid (exDict : Set (List Bool))) := by
    intro w
    constructor
    · rintro ⟨p, s, hps⟩
      exact ⟨p.map π, s.map π, by simpa [List.map_append, List.append_assoc] using (hWM_iff _).mp hps⟩
    · rintro ⟨p₀, s₀, hps₀⟩
      refine ⟨p₀.map liftBool, s₀.map liftBool, (hWM_iff _).mpr ?_⟩
      simpa [List.map_append, List.append_assoc, hmap_lift] using hps₀
  refine ⟨Y, hY_ne, hY_prefix, hY_height, ?_, ?_⟩
  · refine ⟨exT.map liftBool, by simp [exT_length], ?_⟩
    rw [hPref_iff, hmap_lift]
    exact exT_not_mem_pref
  · intro t' ht'_len ht'_pref
    have ht'_map_len : (t'.map π).length = 5 := by simpa using ht'_len
    have ht'_map_pref : t'.map π ∉ Pref (WordMonoid (exDict : Set (List Bool))) := by
      rwa [← hPref_iff]
    have ht'_eq : t'.map π = exT :=
      exT_unique_length_five_outside_pref (t'.map π) ht'_map_len ht'_map_pref
    constructor
    · intro s' hs' m hm
      rw [hFact_iff, list_map_wordPower, List.map_append, ht'_eq]
      exact ex_all_powers_factor (s'.map π) (by simpa using hs') m
    · refine ⟨exSep6.map liftBool, by simp [exSep6_length], ?_⟩
      rw [hFact_iff, list_map_wordPower, List.map_append, ht'_eq, hmap_lift]
      exact ex_sep6_pow5_not_mem_fact

end Theorem5AndCorollary6

end NeraudSelmiPeriodic
