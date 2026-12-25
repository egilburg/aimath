module

public import NeraudSelmiPeriodic.Foundation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# General Definitions, Deterministic Reader, and Boundary-Cycle Lemmas

This module provides the general alphabet-independent definitions and Section 3 lemmas for
`NeraudSelmiPeriodic` (*A counterexample to the Néraud–Selmi conjecture on periodic
uncompletable words*, r2):
- Re-exported submonoid and code primitives from the word foundations:
  `WordMonoid`, `IsPrefixCode`, `IsCode`, `wordPower`.
- Prefix, factor, uncompletable, and height predicates (`Pref`, `Fact`, `Uncompletable`,
  `HasMaxHeight`, `Height`).
- Periodic stream letters and blocks (`streamLetter`, `streamBlock`), boundary graph
  (`BoundaryEdge`, `BoundaryWalk`, `HasBoundaryCycle`).
- Deterministic reader for finite prefix codes (`ProperPrefixes`, `readerStep`, `readerRun`)
  and its characterization of `Pref (WordMonoid X)` and `Fact (WordMonoid X)`.
- **Lemma 2** (`lemma_2_boundary_cycle_iff`): boundary cycle iff all powers `v^m` (`m ≥ 1`)
  are factors of `X*`.
- **Lemma 3** (`lemma_3_prefix_cycle_iff_pow`): for a nonempty prefix code of height `≤ h`
  and `t` of length `h` with `t ∉ Pref(X*)`, `(t ++ s)` has a boundary cycle iff
  `(t ++ s)^h ∈ Fact(X*)`.
-/

set_option autoImplicit false

namespace NeraudSelmiPeriodic

open NeraudSelmiPeriodic.Foundation
export NeraudSelmiPeriodic.Foundation (WordMonoid IsPrefixCode IsCode wordPower)

section BasicLanguages

variable {A : Type*}

/-- Prefixes `Pref(L) = {p | ∃ s, p ++ s ∈ L}` of a language `L ⊆ A*`. -/
def Pref (L : Set (List A)) : Set (List A) :=
  {p | ∃ s : List A, p ++ s ∈ L}

/-- Contiguous factors `Fact(L) = {w | ∃ p s, p ++ w ++ s ∈ L}` of a language `L ⊆ A*`. -/
def Fact (L : Set (List A)) : Set (List A) :=
  {w | ∃ p s : List A, p ++ w ++ s ∈ L}

/-- A word `w` is uncompletable with respect to `X` if `w ∉ Fact(X*)`. -/
def Uncompletable (X : Set (List A)) (w : List A) : Prop :=
  w ∉ Fact (WordMonoid X)

/-- Every word in `X` has length at most `h`. -/
def HasMaxHeight (X : Set (List A)) (h : ℕ) : Prop :=
  ∀ x ∈ X, x.length ≤ h

/-- The height `max_{x ∈ X} |x|` of a nonempty finite dictionary `X : Finset (List A)`. -/
def Height (X : Finset (List A)) (hX : X.Nonempty) : ℕ :=
  (X.image List.length).max' (by simpa using hX)

@[simp]
theorem mem_pref_iff {L : Set (List A)} {p : List A} :
    p ∈ Pref L ↔ ∃ s : List A, p ++ s ∈ L :=
  Iff.rfl

@[simp]
theorem mem_fact_iff {L : Set (List A)} {w : List A} :
    w ∈ Fact L ↔ ∃ p s : List A, p ++ w ++ s ∈ L :=
  Iff.rfl

theorem mem_pref_of_mem {L : Set (List A)} {w : List A} (hw : w ∈ L) : w ∈ Pref L :=
  ⟨[], by simpa using hw⟩

theorem mem_fact_of_mem {L : Set (List A)} {w : List A} (hw : w ∈ L) : w ∈ Fact L :=
  ⟨[], [], by simpa using hw⟩

theorem mem_fact_of_infix {L : Set (List A)} {u w : List A}
    (huw : u <:+: w) (hw : w ∈ Fact L) : u ∈ Fact L := by
  rcases huw with ⟨a, b, rfl⟩
  rcases hw with ⟨p, s, hps⟩
  refine ⟨p ++ a, b ++ s, ?_⟩
  simpa [List.append_assoc] using hps

theorem pref_mono {L₁ L₂ : Set (List A)} (h : L₁ ⊆ L₂) : Pref L₁ ⊆ Pref L₂ :=
  fun _ ⟨s, hs⟩ => ⟨s, h hs⟩

theorem fact_mono {L₁ L₂ : Set (List A)} (h : L₁ ⊆ L₂) : Fact L₁ ⊆ Fact L₂ :=
  fun _ ⟨p, s, hps⟩ => ⟨p, s, h hps⟩

theorem wordMonoid_le_height {X : Set (List A)} {h : ℕ} (hX : HasMaxHeight X h) :
    ∀ x ∈ X, x.length ≤ h :=
  hX

theorem le_height_of_mem {X : Finset (List A)} {hX : X.Nonempty} {x : List A} (hx : x ∈ X) :
    x.length ≤ Height X hX :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)

theorem height_le_iff {X : Finset (List A)} {hX : X.Nonempty} {h : ℕ} :
    Height X hX ≤ h ↔ HasMaxHeight (X : Set (List A)) h := by
  simp [Height, HasMaxHeight, Finset.max'_le_iff]

end BasicLanguages

section PeriodicStreamAndBoundaryGraph

variable {A : Type*}

/-- The `i`-th letter of the periodic stream `v^∞` for a nonempty period `v`. -/
def streamLetter (v : List A) (hv : v ≠ []) (i : ℕ) : A :=
  v[i % v.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hv))

/-- The block of `len` letters of `v^∞` starting at position `i`. -/
def streamBlock (v : List A) (hv : v ≠ []) (i len : ℕ) : List A :=
  List.ofFn (fun j : Fin len => streamLetter v hv (i + j.val))

@[simp]
theorem length_streamBlock (v : List A) (hv : v ≠ []) (i len : ℕ) :
    (streamBlock v hv i len).length = len := by
  simp [streamBlock]

theorem streamLetter_mod (v : List A) (hv : v ≠ []) (i : ℕ) :
    streamLetter v hv (i % v.length) = streamLetter v hv i := by
  simp [streamLetter]

theorem streamLetter_add_length (v : List A) (hv : v ≠ []) (i : ℕ) :
    streamLetter v hv (i + v.length) = streamLetter v hv i := by
  simp [streamLetter, Nat.add_mod_right]

theorem streamBlock_add (v : List A) (hv : v ≠ []) (i m n : ℕ) :
    streamBlock v hv i (m + n) = streamBlock v hv i m ++ streamBlock v hv (i + m) n := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [streamBlock, List.getElem_ofFn, List.getElem_append, List.length_ofFn] at *
    split_ifs with hkm
    · rfl
    · congr 1
      omega

theorem streamBlock_zero (v : List A) (hv : v ≠ []) (i : ℕ) :
    streamBlock v hv i 0 = [] := by
  simp [streamBlock]

theorem streamBlock_length_self (v : List A) (hv : v ≠ []) :
    streamBlock v hv 0 v.length = v := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [streamBlock, List.getElem_ofFn, streamLetter, Nat.zero_add]
    have hlt : k < v.length := by simpa using hk₁
    simp [Nat.mod_eq_of_lt hlt]

theorem streamBlock_wordPower (v : List A) (hv : v ≠ []) (m : ℕ) :
    streamBlock v hv 0 (m * v.length) = wordPower v m := by
  induction m with
  | zero => simp [streamBlock_zero]
  | succ m ih =>
    rw [Nat.succ_mul, streamBlock_add, ih, wordPower_succ_right]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂
      simp only [streamBlock, List.getElem_ofFn, streamLetter]
      have hlt : k < v.length := by simpa using hk₁
      simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]

/-- Directed edge `i ⟶ j` in the boundary graph of `X` on `v^∞` labeled by a codeword `x ∈ X`
matching `v^∞` starting at phase `i`, with `j ≡ i + |x| (mod |v|)`. -/
def BoundaryEdge (X : Set (List A)) (v : List A) (hv : v ≠ []) (i j : Fin v.length) : Prop :=
  ∃ x ∈ X, streamBlock v hv i.val x.length = x ∧ j.val = (i.val + x.length) % v.length

/-- A directed walk of length `steps` from `i` to `j` in the boundary graph of `X` on `v^∞`. -/
inductive BoundaryWalk (X : Set (List A)) (v : List A) (hv : v ≠ []) :
    Fin v.length → Fin v.length → ℕ → Prop
  | refl (i : Fin v.length) : BoundaryWalk X v hv i i 0
  | step {i j k : Fin v.length} {n : ℕ} :
      BoundaryEdge X v hv i j → BoundaryWalk X v hv j k n → BoundaryWalk X v hv i k (n + 1)

/-- The boundary graph of `X` on `v^∞` has a nonempty directed cycle. -/
def HasBoundaryCycle (X : Set (List A)) (v : List A) (hv : v ≠ []) : Prop :=
  ∃ (i : Fin v.length) (n : ℕ), 0 < n ∧ BoundaryWalk X v hv i i n

theorem streamBlock_mod (v : List A) (hv : v ≠ []) (i len : ℕ) :
    streamBlock v hv (i % v.length) len = streamBlock v hv i len := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ _
    simp only [streamBlock, List.getElem_ofFn, streamLetter, Nat.mod_add_mod]

/-- Helper: a `BoundaryWalk` of `n` steps corresponds to reading `len` letters of `v^∞`
from phase `i` using codewords in `X`. -/
theorem boundaryWalk_sound {X : Set (List A)} {v : List A} {hv : v ≠ []}
    {i j : Fin v.length} {n : ℕ} (h : BoundaryWalk X v hv i j n)
    (hne : ∀ x ∈ X, x ≠ []) :
    ∃ len : ℕ, streamBlock v hv i.val len ∈ WordMonoid X ∧
      j.val = (i.val + len) % v.length ∧ (n > 0 → len ≥ n) := by
  induction h with
  | refl i =>
    refine ⟨0, ?_, ?_, by omega⟩
    · simp [streamBlock_zero]
    · simp [Nat.mod_eq_of_lt i.isLt]
  | @step i j k n hedge _ ih =>
    rcases hedge with ⟨x, hxX, hblock, hj⟩
    rcases ih with ⟨len, hmem, hk, hge⟩
    refine ⟨x.length + len, ?_, ?_, ?_⟩
    · rw [streamBlock_add, hblock]
      have hsub : streamBlock v hv (i.val + x.length) len = streamBlock v hv j.val len := by
        rw [hj, streamBlock_mod]
      rw [hsub]
      exact append_mem_wordMonoid (mem_wordMonoid_of_mem hxX) hmem
    · rw [hk, hj, Nat.mod_add_mod, Nat.add_assoc]
    · intro _
      have hxlen : 1 ≤ x.length := List.length_pos_iff.mpr (hne x hxX)
      cases n with
      | zero => omega
      | succ m =>
        have := hge (Nat.succ_pos m)
        omega

end PeriodicStreamAndBoundaryGraph

section DeterministicReader

variable {A : Type*} [DecidableEq A]

/-- Set of proper prefixes `Q` of codewords in `X`, including `[]` when `X` is nonempty. -/
def ProperPrefixes (X : Finset (List A)) : Finset (List A) :=
  X.biUnion fun x => (List.range x.length).toFinset.image fun i => x.take i

/-- Deterministic reader step for a finite prefix code `X`:
from state `q` on letter `a`, returns `some []` if `q ++ [a] ∈ X`,
`some (q ++ [a])` if `q ++ [a]` is a proper prefix of some codeword in `X`, and `none` otherwise. -/
def readerStep (X : Finset (List A)) (q : List A) (a : A) : Option (List A) :=
  let next := q ++ [a]
  if next ∈ X then some []
  else if ∃ x ∈ X, next.length < x.length ∧ next <+: x then some next
  else none

/-- Run the deterministic reader of `X` from state `q` over a word `w`. -/
def readerRun (X : Finset (List A)) : List A → List A → Option (List A)
  | q, [] => some q
  | q, a :: w => (readerStep X q a).bind fun q' => readerRun X q' w

theorem readerRun_append (X : Finset (List A)) (q u w : List A) :
    readerRun X q (u ++ w) = (readerRun X q u).bind fun q' => readerRun X q' w := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, readerRun]
    cases h : readerStep X q a with
    | none => rfl
    | some q' => exact ih q'

theorem mem_properPrefixes_iff {X : Finset (List A)} {q : List A} :
    q ∈ ProperPrefixes X ↔ ∃ x ∈ X, q.length < x.length ∧ q <+: x := by
  simp only [ProperPrefixes, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
    List.mem_range]
  constructor
  · rintro ⟨x, hxX, i, hi, rfl⟩
    refine ⟨x, hxX, ?_, List.take_prefix i x⟩
    simp [Nat.le_of_lt hi, hi]
  · rintro ⟨x, hxX, hlt, ⟨s, rfl⟩⟩
    refine ⟨q ++ s, hxX, q.length, hlt, ?_⟩
    simp

theorem nil_mem_properPrefixes {X : Finset (List A)} (hX : X.Nonempty)
    (hne : ∀ x ∈ X, x ≠ []) : [] ∈ ProperPrefixes X := by
  obtain ⟨x, hxX⟩ := hX
  rw [mem_properPrefixes_iff]
  exact ⟨x, hxX, List.length_pos_iff.mpr (hne x hxX), List.nil_prefix⟩

/-- Helper: every state `q ∈ ProperPrefixes X` is reachable from `[]` by reading `q`. -/
theorem readerRun_nil_properPrefix {X : Finset (List A)} (hprefix : IsPrefixCode (X : Set (List A)))
    {q : List A} (hq : q ∈ ProperPrefixes X) :
    readerRun X [] q = some q := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q a ih =>
    rw [mem_properPrefixes_iff] at hq
    rcases hq with ⟨x, hxX, hlen, hpref⟩
    have hq_mem : q ∈ ProperPrefixes X := by
      rw [mem_properPrefixes_iff]
      refine ⟨x, hxX, ?_, List.IsPrefix.trans ⟨[a], rfl⟩ hpref⟩
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    have hrun_q : readerRun X [] q = some q := ih hq_mem
    rw [readerRun_append, hrun_q]
    simp only [Option.bind_some, readerRun, readerStep]
    have hnotmem : q ++ [a] ∉ X := by
      intro hmem
      have heq := hprefix.2 (q ++ [a]) hmem x hxX hpref
      rw [heq] at hlen
      omega
    simp only [hnotmem, ↓reduceIte]
    have hex : ∃ y ∈ X, (q ++ [a]).length < y.length ∧ q ++ [a] <+: y :=
      ⟨x, hxX, hlen, hpref⟩
    simp only [hex, ↓reduceIte]
    rfl

theorem readerRun_codeword {X : Finset (List A)} (hprefix : IsPrefixCode (X : Set (List A)))
    {x : List A} (hx : x ∈ X) :
    readerRun X [] x = some [] := by
  have hxne : x ≠ [] := hprefix.1 x hx
  rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hxne) with ⟨a, qrev, hrev⟩
  have hq : qrev.reverse ++ [a] = x := by
    have := congrArg List.reverse hrev
    simpa using this.symm
  set q := qrev.reverse
  have hq_mem : q ∈ ProperPrefixes X := by
    rw [mem_properPrefixes_iff]
    refine ⟨x, hx, ?_, ⟨[a], hq⟩⟩
    rw [← hq]
    simp
  rw [← hq, readerRun_append, readerRun_nil_properPrefix hprefix hq_mem]
  simp only [Option.bind_some, readerRun, readerStep]
  simp only [hq ▸ hx, ↓reduceIte]
  rfl

theorem readerRun_wordMonoid {X : Finset (List A)} (hprefix : IsPrefixCode (X : Set (List A)))
    {u : List A} (hu : u ∈ WordMonoid (X : Set (List A))) :
    readerRun X [] u = some [] := by
  rcases hu with ⟨ws, hws, rfl⟩
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons]
    rw [readerRun_append, readerRun_codeword hprefix (hws x (by simp))]
    exact ih fun y hy => hws y (by simp [hy])

theorem readerRun_mem_properPrefixes {X : Finset (List A)}
    (hX : X.Nonempty) (hprefix : IsPrefixCode (X : Set (List A)))
    {q w q' : List A} (hq : q ∈ ProperPrefixes X) (hrun : readerRun X q w = some q') :
    q' ∈ ProperPrefixes X ∧
      ∃ m ∈ WordMonoid (X : Set (List A)), q ++ w = m ++ q' := by
  induction w generalizing q with
  | nil =>
    simp only [readerRun, Option.some.injEq] at hrun
    subst hrun
    exact ⟨hq, [], nil_mem_wordMonoid _, by simp⟩
  | cons a w ih =>
    simp only [readerRun] at hrun
    cases hstep : readerStep X q a with
    | none =>
      rw [hstep] at hrun
      simp at hrun
    | some q1 =>
      rw [hstep] at hrun
      simp only [Option.bind_some] at hrun
      have hq1 : q1 ∈ ProperPrefixes X := by
        dsimp [readerStep] at hstep
        split_ifs at hstep with h1 h2
        · injection hstep with h1'
          rw [← h1']
          exact nil_mem_properPrefixes hX hprefix.1
        · injection hstep with h2'
          rw [← h2', mem_properPrefixes_iff]
          exact h2
      rcases ih hq1 hrun with ⟨hq', m, hm, heq⟩
      refine ⟨hq', ?_⟩
      dsimp [readerStep] at hstep
      split_ifs at hstep with h1 h2
      · injection hstep with h1'
        subst h1'
        refine ⟨(q ++ [a]) ++ m, append_mem_wordMonoid (mem_wordMonoid_of_mem h1) hm, ?_⟩
        simpa [List.append_assoc] using heq
      · injection hstep with h2'
        subst h2'
        refine ⟨m, hm, ?_⟩
        simpa [List.append_assoc] using heq

/-- Helper: reading a word `w` from `[]` succeeds iff `w ∈ Pref(WordMonoid X)`. -/
theorem mem_pref_wordMonoid_iff_readerRun {X : Finset (List A)}
    (hX : X.Nonempty) (hprefix : IsPrefixCode (X : Set (List A))) (w : List A) :
    w ∈ Pref (WordMonoid (X : Set (List A))) ↔ (readerRun X [] w).isSome := by
  constructor
  · rintro ⟨s, hs⟩
    have hrun : readerRun X [] (w ++ s) = some [] := readerRun_wordMonoid hprefix hs
    rw [readerRun_append] at hrun
    cases hw : readerRun X [] w with
    | none =>
      rw [hw] at hrun
      simp at hrun
    | some q => simp
  · intro hsome
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
    rcases readerRun_mem_properPrefixes hX hprefix (nil_mem_properPrefixes hX hprefix.1) hq with
      ⟨hq_mem, m, hm, heq⟩
    rw [mem_properPrefixes_iff] at hq_mem
    rcases hq_mem with ⟨x, hxX, _, ⟨s, hxs⟩⟩
    refine ⟨s, ?_⟩
    rw [List.nil_append] at heq
    have h1 : w ++ s = m ++ (q ++ s) := by rw [← List.append_assoc, heq]
    rw [h1, hxs]
    exact append_mem_wordMonoid hm (mem_wordMonoid_of_mem hxX)

/-- Helper: reading `w` from some `q ∈ ProperPrefixes X` succeeds iff `w ∈ Fact(WordMonoid X)`. -/
theorem mem_fact_wordMonoid_iff_readerRun {X : Finset (List A)}
    (hX : X.Nonempty) (hprefix : IsPrefixCode (X : Set (List A))) (w : List A) :
    w ∈ Fact (WordMonoid (X : Set (List A))) ↔
      ∃ q ∈ ProperPrefixes X, (readerRun X q w).isSome := by
  constructor
  · rintro ⟨p, s, hps⟩
    have hrun : readerRun X [] (p ++ w ++ s) = some [] := readerRun_wordMonoid hprefix hps
    rw [List.append_assoc, readerRun_append] at hrun
    cases hp : readerRun X [] p with
    | none =>
      rw [hp] at hrun
      simp at hrun
    | some q =>
      rw [hp] at hrun
      simp only [Option.bind_some, readerRun_append] at hrun
      have hq_mem : q ∈ ProperPrefixes X :=
        (readerRun_mem_properPrefixes hX hprefix (nil_mem_properPrefixes hX hprefix.1) hp).1
      refine ⟨q, hq_mem, ?_⟩
      cases hw : readerRun X q w with
      | none =>
        rw [hw] at hrun
        simp at hrun
      | some _ => simp
  · rintro ⟨q, hq_mem, hsome⟩
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hsome
    rcases readerRun_mem_properPrefixes hX hprefix hq_mem hq' with ⟨hq'_mem, m, hm, heq⟩
    rw [mem_properPrefixes_iff] at hq'_mem
    rcases hq'_mem with ⟨x', hx'X, _, ⟨s, hxs'⟩⟩
    exact ⟨q, s, by
      rw [List.append_assoc, ← List.append_assoc q w s, heq, List.append_assoc, hxs']
      exact append_mem_wordMonoid hm (mem_wordMonoid_of_mem hx'X)⟩

end DeterministicReader

section Section3Lemmas

variable {A : Type*}

theorem boundaryWalk_trans {X : Set (List A)} {v : List A} {hv : v ≠ []}
    {i j k : Fin v.length} {m n : ℕ}
    (h₁ : BoundaryWalk X v hv i j m) (h₂ : BoundaryWalk X v hv j k n) :
    BoundaryWalk X v hv i k (m + n) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | @step a b c p hedge _ ih =>
    rw [Nat.add_right_comm]
    exact BoundaryWalk.step hedge (ih h₂)

theorem boundaryWalk_cycle_pow {X : Set (List A)} {v : List A} {hv : v ≠ []}
    {i : Fin v.length} {n : ℕ} (h : BoundaryWalk X v hv i i n) (k : ℕ) :
    BoundaryWalk X v hv i i (k * n) := by
  induction k with
  | zero => simpa using BoundaryWalk.refl i
  | succ k ih =>
    rw [Nat.succ_mul]
    exact boundaryWalk_trans ih h

theorem streamBlock_add_mul_length (v : List A) (hv : v ≠ []) (i m len : ℕ) :
    streamBlock v hv (i + m * v.length) len = streamBlock v hv i len := by
  apply List.ext_getElem
  · simp
  · intro k _ _
    simp only [streamBlock, List.getElem_ofFn, streamLetter]
    congr 1
    rw [Nat.add_right_comm, Nat.add_mul_mod_self_right]

theorem wordPower_infix_streamBlock {v : List A} (hv : v ≠ []) {i len m : ℕ}
    (hlen : (m + 1) * v.length ≤ len) :
    wordPower v m <:+: streamBlock v hv i len := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  let r := (v.length - i % v.length) % v.length
  have hr_lt : r < v.length := Nat.mod_lt _ hvpos
  have hir : (i + r) % v.length = 0 := by
    have h1 : i % v.length < v.length := Nat.mod_lt _ hvpos
    dsimp [r]
    rw [Nat.add_mod, Nat.mod_mod]
    have h2 : (i % v.length + (v.length - i % v.length) % v.length) % v.length =
        (i % v.length + (v.length - i % v.length)) % v.length := by
      simp [Nat.add_mod]
    rw [h2, Nat.add_sub_of_le (Nat.le_of_lt h1), Nat.mod_self]
  have hle : r + m * v.length ≤ len := by
    have : (m + 1) * v.length = m * v.length + v.length := Nat.succ_mul m v.length
    omega
  let tail := len - (r + m * v.length)
  have hdecomp : len = r + (m * v.length + tail) := by omega
  have hblk : streamBlock v hv i len =
      streamBlock v hv i r ++
        (streamBlock v hv (i + r) (m * v.length) ++ streamBlock v hv (i + r + m * v.length) tail) := by
    rw [hdecomp, streamBlock_add, streamBlock_add, Nat.add_assoc]
  have hmid : streamBlock v hv (i + r) (m * v.length) = wordPower v m := by
    rw [← streamBlock_mod v hv (i + r) (m * v.length), hir, streamBlock_wordPower]
  rw [hmid] at hblk
  exact ⟨streamBlock v hv i r, streamBlock v hv (i + r + m * v.length) tail,
    by simpa [List.append_assoc] using hblk.symm⟩

theorem boundaryWalk_no_cycle_length_lt {X : Set (List A)} {v : List A} {hv : v ≠ []}
    (hno : ¬ HasBoundaryCycle X v hv)
    {i j : Fin v.length} {n : ℕ} (h : BoundaryWalk X v hv i j n) :
    n < v.length := by
  by_contra hge
  have hlen : v.length ≤ n := Nat.le_of_not_lt hge
  have hverts : ∀ (k : ℕ) (a b : Fin v.length), BoundaryWalk X v hv a b k →
      ∃ f : Fin (k + 1) → Fin v.length, f 0 = a ∧
        ∀ t : Fin k, BoundaryWalk X v hv (f t.castSucc) (f t.succ) 1 := by
    intro k a b hw
    induction hw with
    | refl a =>
      exact ⟨fun _ => a, rfl, fun t => Fin.elim0 t⟩
    | @step a b c p hedge _ ih =>
      rcases ih with ⟨f, hf0, hfstep⟩
      refine ⟨Fin.cons a f, rfl, fun t => ?_⟩
      refine Fin.cases ?_ ?_ t
      · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
        rw [hf0]
        exact BoundaryWalk.step hedge (BoundaryWalk.refl b)
      · intro s
        simpa [Fin.castSucc_succ, Fin.succ_mk, Fin.cons_succ] using hfstep s
  obtain ⟨f, _, hfstep⟩ := hverts n i j h
  have hwalk_seg : ∀ (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n),
      BoundaryWalk X v hv (f ⟨p, by omega⟩) (f ⟨q, by omega⟩) (q - p) := by
    intro p q hpq hq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    induction d with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_self]
      exact BoundaryWalk.refl _
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have hstep1 := hfstep ⟨p + d, by omega⟩
      have hsub : p + (d + 1) - p = (p + d - p) + 1 := by omega
      rw [hsub]
      exact boundaryWalk_trans h1 hstep1
  have hcard : Fintype.card (Fin v.length) < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨u, w, huw, hfuw⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  rcases lt_or_gt_of_ne huw with hlt | hlt
  · have hcyc : BoundaryWalk X v hv (f u) (f u) (w.val - u.val) := by
      have hw1 := hwalk_seg u.val w.val (Nat.le_of_lt hlt) (Nat.le_of_lt_succ w.isLt)
      simpa [hfuw] using hw1
    exact hno ⟨f u, w.val - u.val, Nat.sub_pos_of_lt hlt, hcyc⟩
  · have hcyc : BoundaryWalk X v hv (f w) (f w) (u.val - w.val) := by
      have hw1 := hwalk_seg w.val u.val (Nat.le_of_lt hlt) (Nat.le_of_lt_succ u.isLt)
      simpa [hfuw] using hw1
    exact hno ⟨f w, u.val - w.val, Nat.sub_pos_of_lt hlt, hcyc⟩

theorem boundaryWalk_of_wordMonoid_streamBlock {X : Set (List A)} {v : List A} {hv : v ≠ []}
    {ws : List (List A)} (hws : ∀ x ∈ ws, x ∈ X) {i : ℕ}
    (heq : ws.flatten = streamBlock v hv i ws.flatten.length) :
    ∃ j : Fin v.length,
      BoundaryWalk X v hv ⟨i % v.length, Nat.mod_lt i (List.length_pos_iff.mpr hv)⟩ j ws.length := by
  induction ws generalizing i with
  | nil =>
    exact ⟨⟨i % v.length, Nat.mod_lt i (List.length_pos_iff.mpr hv)⟩, BoundaryWalk.refl _⟩
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append] at heq
    rw [streamBlock_add] at heq
    have hsplit : x = streamBlock v hv i x.length ∧
        xs.flatten = streamBlock v hv (i + x.length) xs.flatten.length :=
      List.append_inj heq (by simp)
    have hedge : BoundaryEdge X v hv
        ⟨i % v.length, Nat.mod_lt i (List.length_pos_iff.mpr hv)⟩
        ⟨(i + x.length) % v.length, Nat.mod_lt _ (List.length_pos_iff.mpr hv)⟩ := by
      refine ⟨x, hws x (by simp), ?_, ?_⟩
      · rw [streamBlock_mod]
        exact hsplit.1.symm
      · simp [Nat.mod_add_mod]
    obtain ⟨j, hj⟩ := ih (fun y hy => hws y (by simp [hy])) hsplit.2
    rw [List.length_cons]
    exact ⟨j, BoundaryWalk.step hedge hj⟩

/-- **Lemma 2** (Section 3, p. 2):
Let `X` be any finite nonempty dictionary of nonempty words. For a nonempty word `v`,
the boundary graph of `X` on `v^∞` has a directed cycle if and only if
`wordPower v m ∈ Fact (WordMonoid X)` for every `m ≥ 1`. -/
theorem lemma_2_boundary_cycle_iff (X : Finset (List A)) (hX : X.Nonempty)
    (hne : ∀ x ∈ X, x ≠ []) (v : List A) (hv : v ≠ []) :
    HasBoundaryCycle (X : Set (List A)) v hv ↔
      ∀ m : ℕ, 1 ≤ m → wordPower v m ∈ Fact (WordMonoid (X : Set (List A))) := by
  constructor
  · rintro ⟨i, n, hn_pos, hwalk⟩ m _
    have hpow := boundaryWalk_cycle_pow hwalk ((m + 1) * v.length)
    obtain ⟨len, hmem, _, hge⟩ := boundaryWalk_sound hpow hne
    have hpos : 0 < (m + 1) * v.length * n :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (List.length_pos_iff.mpr hv)) hn_pos
    have hlen : (m + 1) * v.length ≤ len := by
      have h1 := hge hpos
      have h2 : (m + 1) * v.length ≤ (m + 1) * v.length * n :=
        Nat.le_mul_of_pos_right _ hn_pos
      omega
    exact mem_fact_of_infix (wordPower_infix_streamBlock hv hlen) (mem_fact_of_mem hmem)
  · intro hfact
    by_contra hno
    let k := Height X hX
    let m := k * v.length + 2 * k + 1
    have hm_pos : 1 ≤ m := by omega
    obtain ⟨p, s, hps⟩ := hfact m hm_pos
    rcases hps with ⟨ws, hws, hflat⟩
    have hdecomp : ∀ (zs : List (List A)) (p' u s' : List A),
        (∀ x ∈ zs, x ∈ X) → zs.flatten = p' ++ u ++ s' →
        u.length ≤ 2 * k ∨
          ∃ (a b : List A) (zs_mid : List (List A)),
            (∀ x ∈ zs_mid, x ∈ X) ∧
            a.length ≤ k ∧ b.length ≤ k ∧
            u = a ++ zs_mid.flatten ++ b := by
      intro zs
      induction zs with
      | nil =>
        intro p' u s' _ hnil
        simp only [List.flatten_nil] at hnil
        have hu0 : u = [] := by
          have := congrArg List.length hnil
          simp only [List.length_nil, List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        left; simp [hu0]
      | cons x xs ih =>
        intro p' u s' hxs hcons
        simp only [List.flatten_cons] at hcons
        have hxX : x ∈ X := hxs x (by simp)
        have hxk : x.length ≤ k := le_height_of_mem hxX
        by_cases hpx : p'.length ≥ x.length
        · obtain ⟨p'', hp''⟩ : ∃ p'', p' = x ++ p'' := by
            have := List.append_eq_append_iff.mp (by simpa [List.append_assoc] using hcons)
            rcases this with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
            · exact ⟨c, hc1⟩
            · have hlen := congrArg List.length hc1
              simp only [List.length_append] at hlen
              have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hc0
              exact ⟨[], by simpa using hc1.symm⟩
          have hcons' : xs.flatten = p'' ++ u ++ s' := by
            rw [hp'', List.append_assoc, List.append_assoc] at hcons
            simpa [List.append_assoc] using List.append_cancel_left hcons
          exact ih p'' u s' (fun y hy => hxs y (by simp [hy])) hcons'
        · have hpx_lt : p'.length < x.length := Nat.lt_of_not_le hpx
          obtain ⟨x_rem, hx_rem⟩ : ∃ x_rem, x = p' ++ x_rem := by
            rcases List.append_eq_append_iff.mp (by simpa [List.append_assoc] using hcons) with
              ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
            · have hlen := congrArg List.length hc1
              simp only [List.length_append] at hlen
              omega
            · exact ⟨c, hc1⟩
          have hcons' : x_rem ++ xs.flatten = u ++ s' := by
            have := hcons
            rw [hx_rem, List.append_assoc, List.append_assoc] at this
            exact List.append_cancel_left this
          by_cases hux : u.length ≤ x_rem.length
          · left
            have : x_rem.length ≤ k := by
              have := congrArg List.length hx_rem
              simp only [List.length_append] at this
              omega
            omega
          · have hux_lt : x_rem.length < u.length := Nat.lt_of_not_le hux
            obtain ⟨u_rem, hu_rem⟩ : ∃ u_rem, u = x_rem ++ u_rem := by
              rcases List.append_eq_append_iff.mp hcons' with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
              · exact ⟨c, hc1⟩
              · have hlen := congrArg List.length hc1
                simp only [List.length_append] at hlen
                omega
            have hcons'' : xs.flatten = u_rem ++ s' := by
              rw [hu_rem, List.append_assoc] at hcons'
              exact List.append_cancel_left hcons'
            have hpref_split : ∀ (ys : List (List A)) (v' t : List A),
                (∀ y ∈ ys, y ∈ X) → ys.flatten = v' ++ t →
                ∃ (b : List A) (ys_mid : List (List A)),
                  (∀ y ∈ ys_mid, y ∈ X) ∧ b.length ≤ k ∧ v' = ys_mid.flatten ++ b := by
              intro ys
              induction ys with
              | nil =>
                intro v' t _ hnil
                simp only [List.flatten_nil] at hnil
                have hv0 : v' = [] := by
                  have := congrArg List.length hnil
                  simp only [List.length_nil, List.length_append] at this
                  exact List.eq_nil_of_length_eq_zero (by omega)
                exact ⟨[], [], by simp, by simp, by simp [hv0]⟩
              | cons y ys' ihy =>
                intro v' t hys hys_eq
                simp only [List.flatten_cons] at hys_eq
                have hyX : y ∈ X := hys y (by simp)
                have hyk : y.length ≤ k := le_height_of_mem hyX
                by_cases hvy : v'.length ≤ y.length
                · exact ⟨v', [], by simp, le_trans hvy hyk, by simp⟩
                · have hvy_lt : y.length < v'.length := Nat.lt_of_not_le hvy
                  obtain ⟨v_rem, hv_rem⟩ : ∃ v_rem, v' = y ++ v_rem := by
                    rcases List.append_eq_append_iff.mp hys_eq with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
                    · exact ⟨c, hc1⟩
                    · have hlen := congrArg List.length hc1
                      simp only [List.length_append] at hlen
                      omega
                  have hys_eq' : ys'.flatten = v_rem ++ t := by
                    rw [hv_rem, List.append_assoc] at hys_eq
                    exact List.append_cancel_left hys_eq
                  obtain ⟨b, ys_mid, hmid, hbk, hvrem⟩ :=
                    ihy v_rem t (fun z hz => hys z (by simp [hz])) hys_eq'
                  refine ⟨b, y :: ys_mid, fun z hz => ?_, hbk, ?_⟩
                  · rcases List.mem_cons.mp hz with rfl | hz
                    · exact hyX
                    · exact hmid z hz
                  · simp [hv_rem, hvrem, List.append_assoc]
            obtain ⟨b, zs_mid, hmid, hbk, hu_rem_eq⟩ :=
              hpref_split xs u_rem s' (fun y hy => hxs y (by simp [hy])) hcons''
            right
            refine ⟨x_rem, b, zs_mid, hmid, ?_, hbk, ?_⟩
            · have := congrArg List.length hx_rem
              simp only [List.length_append] at this
              omega
            · simp [hu_rem, hu_rem_eq, List.append_assoc]
    have hwsX : ∀ x ∈ ws, x ∈ X := fun x hx => Finset.mem_coe.mp (hws x hx)
    rcases hdecomp ws p (wordPower v m) s hwsX hflat with hsmall | ⟨a, b, zs_mid, hmid, hak, hbk, heq_pow⟩
    · have hlen : (wordPower v m).length = m * v.length := length_wordPower v m
      have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
      have hm_le : m ≤ m * v.length := Nat.le_mul_of_pos_right m hvpos
      have hm_def : m = k * v.length + 2 * k + 1 := rfl
      omega
    · have hpow_stream : wordPower v m = streamBlock v hv 0 (m * v.length) :=
        (streamBlock_wordPower v hv m).symm
      have hlen_pow : m * v.length = a.length + zs_mid.flatten.length + b.length := by
        have := congrArg List.length heq_pow
        simpa [length_wordPower, List.length_append, Nat.add_assoc] using this
      have hmid_stream : zs_mid.flatten = streamBlock v hv a.length zs_mid.flatten.length := by
        rw [heq_pow, hlen_pow, streamBlock_add, streamBlock_add] at hpow_stream
        have h2 := List.append_inj hpow_stream (by simp [List.length_append])
        have h3 := List.append_inj h2.1 (by simp)
        simpa using h3.2
      obtain ⟨j, hjwalk⟩ := boundaryWalk_of_wordMonoid_streamBlock
        (fun x hx => Finset.mem_coe.mpr (hmid x hx)) hmid_stream
      have hzslen_lt : zs_mid.length < v.length :=
        boundaryWalk_no_cycle_length_lt hno hjwalk
      have hflat_le : zs_mid.flatten.length ≤ zs_mid.length * k := by
        clear hmid_stream hjwalk hzslen_lt hpow_stream hlen_pow heq_pow hflat
        induction zs_mid with
        | nil => simp
        | cons z zs ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have hzk : z.length ≤ k := le_height_of_mem (hmid z (by simp))
          have hzs := ih (fun y hy => hmid y (by simp [hy]))
          omega
      have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
      have hm_bound : m * v.length ≤ 2 * k + (v.length - 1) * k := by
        have h1 : zs_mid.length ≤ v.length - 1 := Nat.le_pred_of_lt hzslen_lt
        have h2 : zs_mid.length * k ≤ (v.length - 1) * k := Nat.mul_le_mul_right k h1
        omega
      have hcontra : k * v.length + 2 * k + 1 ≤ (k * v.length + 2 * k) := by
        have h1 : (v.length - 1) * k ≤ v.length * k := Nat.mul_le_mul_right k (Nat.sub_le _ _)
        have h2 : m ≤ m * v.length := Nat.le_mul_of_pos_right m hvpos
        have h3 : v.length * k = k * v.length := Nat.mul_comm _ _
        omega
      omega

/-- **Lemma 3** (Section 3, p. 2):
Let `X` be a nonempty prefix code of height at most `h`, and let `t` have length `h` with
`t ∉ Pref (WordMonoid X)`. For any `s : List A`, the boundary graph of `t ++ s` has a cycle
if and only if `wordPower (t ++ s) h ∈ Fact (WordMonoid X)`. -/
theorem lemma_3_prefix_cycle_iff_pow
    {h : ℕ} (X : Finset (List A)) (hX : X.Nonempty)
    (hprefix : IsPrefixCode (X : Set (List A)))
    (hheight : HasMaxHeight (X : Set (List A)) h)
    (t s : List A) (ht_len : t.length = h) (ht_pref : t ∉ Pref (WordMonoid (X : Set (List A)))) :
    HasBoundaryCycle (X : Set (List A)) (t ++ s) (by
      intro hnil
      have h0 : h = 0 := by
        have := congrArg List.length hnil
        simp only [List.length_append, ht_len, List.length_nil] at this
        omega
      subst h0
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero ht_len
      exact ht_pref (ht0 ▸ mem_pref_of_mem (nil_mem_wordMonoid _))) ↔
      wordPower (t ++ s) h ∈ Fact (WordMonoid (X : Set (List A))) := by
  have hv : t ++ s ≠ [] := by
    intro hnil
    have h0 : h = 0 := by
      have := congrArg List.length hnil
      simp only [List.length_append, ht_len, List.length_nil] at this
      omega
    subst h0
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero ht_len
    exact ht_pref (ht0 ▸ mem_pref_of_mem (nil_mem_wordMonoid _))
  have hh_pos : 1 ≤ h := by
    by_contra hh0
    have h0 : h = 0 := by omega
    subst h0
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero ht_len
    exact ht_pref (ht0 ▸ mem_pref_of_mem (nil_mem_wordMonoid _))
  have hne : ∀ x ∈ X, x ≠ [] := fun x hx => hprefix.1 x (Finset.mem_coe.mpr hx)
  constructor
  · intro hcyc
    exact (lemma_2_boundary_cycle_iff X hX hne (t ++ s) hv).mp hcyc h hh_pos
  · intro hfact
    set v := t ++ s
    have hv_ge : h ≤ v.length := by
      simp [v, ht_len]
    have hv_pos : 0 < v.length := Nat.lt_of_lt_of_le hh_pos hv_ge
    rcases hfact with ⟨p, s', ws, hws, hflat⟩
    let L : ℕ → ℕ := fun k => (ws.take k).flatten.length
    have hL0 : L 0 = 0 := by simp [L]
    have hLlen : L ws.length = p.length + h * v.length + s'.length := by
      dsimp [L]
      rw [List.take_length, hflat]
      simp [length_wordPower, List.length_append, Nat.add_assoc]
    have htake_split : ∀ (zs : List (List A)) (a b : ℕ), a ≤ b →
        zs.take b = zs.take a ++ (zs.drop a).take (b - a) := by
      intro zs
      induction zs with
      | nil =>
        intro a b _
        simp
      | cons z zs ih =>
        intro a b hab
        cases a with
        | zero =>
          simp
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            simp only [List.take_succ_cons, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub,
              List.cons_append]
            congr 1
            exact ih a' b' (Nat.succ_le_succ_iff.mp hab)
    have hL_mono : ∀ {a b : ℕ}, a ≤ b → L a ≤ L b := by
      intro a b hab
      dsimp [L]
      rw [htake_split ws a b hab, List.flatten_append, List.length_append]
      omega
    have htake_succ : ∀ {k : ℕ} (hk : k < ws.length),
        ws.take (k + 1) = ws.take k ++ [ws[k]] := by
      intro k hk
      have h1 := htake_split ws k (k + 1) (Nat.le_succ k)
      rw [h1, Nat.add_sub_cancel_left]
      congr 1
      have hdrop : ws.drop k = ws[k] :: ws.drop (k + 1) := List.drop_eq_getElem_cons hk
      rw [hdrop]
      rfl
    have hL_step : ∀ {k : ℕ} (hk : k < ws.length), L (k + 1) = L k + ws[k].length := by
      intro k hk
      dsimp [L]
      rw [htake_succ hk, List.flatten_append, List.flatten_singleton, List.length_append]
    have hex_k : ∀ {n a : ℕ}, L 0 ≤ a → a < L n → ∃ k < n, L k ≤ a ∧ a < L (k + 1) := by
      intro n a ha0 han
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hLn : a < L n
        · obtain ⟨k, hk_lt, h1, h2⟩ := ih hLn
          exact ⟨k, by omega, h1, h2⟩
        · exact ⟨n, Nat.lt_succ_self n, Nat.le_of_not_lt hLn, han⟩
    have hm : ∀ i : Fin h, ∃ m : ℕ, m ≤ ws.length ∧
        p.length + i.val * v.length < L m ∧
        L m - (p.length + i.val * v.length) - 1 < h - 1 := by
      intro i
      let a := p.length + i.val * v.length
      have ha_lt_end : a + h ≤ L ws.length := by
        have hi_le : i.val + 1 ≤ h := i.isLt
        have hmul : (i.val + 1) * v.length ≤ h * v.length := Nat.mul_le_mul_right _ hi_le
        have hstep : i.val * v.length + h ≤ (i.val + 1) * v.length := by
          rw [Nat.succ_mul]
          omega
        rw [hLlen]
        omega
      have ha_lt : a < L ws.length := by omega
      obtain ⟨k, hk_lt, hLk_le, ha_lt_succ⟩ := hex_k (by rw [hL0]; omega) ha_lt
      have hLk_ne : L k ≠ a := by
        intro hEq
        have hws_split : ws.flatten = (ws.take k).flatten ++ (ws.drop k).flatten := by
          conv_lhs => rw [← List.take_append_drop k ws, List.flatten_append]
        have hpow_split : wordPower v h =
            wordPower v i.val ++ (t ++ (s ++ wordPower v (h - i.val - 1))) := by
          have hi_sum : i.val + (h - i.val) = h := Nat.add_sub_of_le (Nat.le_of_lt i.isLt)
          have hsub_pos : h - i.val = 1 + (h - i.val - 1) := by omega
          conv_lhs => rw [← hi_sum, wordPower_add, hsub_pos, wordPower_add, wordPower_one]
          simp [v, List.append_assoc]
        have hflat2 : (ws.take k).flatten ++ (ws.drop k).flatten =
            (p ++ wordPower v i.val) ++ (t ++ (s ++ wordPower v (h - i.val - 1) ++ s')) := by
          rw [← hws_split, hflat, hpow_split]
          simp only [List.append_assoc]
        have hlen_left : (ws.take k).flatten.length = (p ++ wordPower v i.val).length := by
          have hLk_def : (ws.take k).flatten.length = L k := rfl
          rw [hLk_def, hEq, List.length_append, length_wordPower]
        have hdrop_eq : (ws.drop k).flatten =
            t ++ (s ++ wordPower v (h - i.val - 1) ++ s') :=
          (List.append_inj hflat2 hlen_left).2
        have hdrop_mem : (ws.drop k).flatten ∈ WordMonoid (X : Set (List A)) :=
          ⟨ws.drop k, fun x hx => hws x (List.mem_of_mem_drop hx), rfl⟩
        rw [hdrop_eq] at hdrop_mem
        exact ht_pref ⟨s ++ wordPower v (h - i.val - 1) ++ s', hdrop_mem⟩
      have hLk_lt : L k < a := Nat.lt_of_le_of_ne hLk_le hLk_ne
      have hx_mem : ws[k] ∈ (X : Set (List A)) := hws _ (List.getElem_mem hk_lt)
      have hx_le : ws[k].length ≤ h := hheight _ hx_mem
      have hLsucc : L (k + 1) = L k + ws[k].length := hL_step hk_lt
      refine ⟨k + 1, hk_lt, ha_lt_succ, ?_⟩
      omega
    let m : Fin h → ℕ := fun i => Classical.choose (hm i)
    have hm_spec : ∀ i : Fin h, m i ≤ ws.length ∧
        p.length + i.val * v.length < L (m i) ∧
        L (m i) - (p.length + i.val * v.length) - 1 < h - 1 :=
      fun i => Classical.choose_spec (hm i)
    let f : Fin h → Fin (h - 1) := fun i =>
      ⟨L (m i) - (p.length + i.val * v.length) - 1, (hm_spec i).2.2⟩
    have hcard : Fintype.card (Fin (h - 1)) < Fintype.card (Fin h) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ∃ i₁ i₂ : Fin h, i₁.val < i₂.val ∧ f i₁ = f i₂ := by
      rcases lt_or_gt_of_ne hjne with hlt | hlt
      · exact ⟨j₁, j₂, hlt, hfeq⟩
      · exact ⟨j₂, j₁, hlt, hfeq.symm⟩
    obtain ⟨i₁, i₂, hi_lt, hfeq⟩ := hpair
    have hfval : L (m i₁) - (p.length + i₁.val * v.length) - 1 =
        L (m i₂) - (p.length + i₂.val * v.length) - 1 :=
      congrArg Fin.val hfeq
    let r : ℕ := L (m i₁) - (p.length + i₁.val * v.length)
    have hr1 : 1 ≤ r := by
      have := (hm_spec i₁).2.1
      omega
    have hr_lt_h : r < h := by
      have := (hm_spec i₁).2.2
      omega
    have hr_lt_v : r < v.length := lt_of_lt_of_le hr_lt_h hv_ge
    have hL_m1 : L (m i₁) = p.length + i₁.val * v.length + r := by
      have := (hm_spec i₁).2.1
      omega
    have hL_m2 : L (m i₂) = p.length + i₂.val * v.length + r := by
      have := (hm_spec i₂).2.1
      omega
    have hm_lt : m i₁ < m i₂ := by
      by_contra hnot
      have hle := hL_mono (Nat.le_of_not_lt hnot)
      have hmul : i₁.val * v.length < i₂.val * v.length :=
        Nat.mul_lt_mul_of_pos_right hi_lt hv_pos
      omega
    let ws_mid : List (List A) := (ws.drop (m i₁)).take (m i₂ - m i₁)
    have hmid_len_pos : 0 < ws_mid.length := by
      have h2 := (hm_spec i₂).1
      dsimp [ws_mid]
      rw [List.length_take, List.length_drop]
      omega
    have hmid_mem : ∀ x ∈ ws_mid, x ∈ (X : Set (List A)) := by
      intro x hx
      exact hws x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hws_mid_split : ws.take (m i₂) = ws.take (m i₁) ++ ws_mid :=
      htake_split ws (m i₁) (m i₂) (Nat.le_of_lt hm_lt)
    have hmid_flat_len : ws_mid.flatten.length = (i₂.val - i₁.val) * v.length := by
      have h1 : L (m i₂) = L (m i₁) + ws_mid.flatten.length := by
        dsimp [L]
        rw [hws_mid_split, List.flatten_append, List.length_append]
      have h2 : i₁.val * v.length + (i₂.val - i₁.val) * v.length = i₂.val * v.length := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hi_lt)]
      omega
    have hmid_stream : ws_mid.flatten = streamBlock v hv r ws_mid.flatten.length := by
      let d := i₂.val - i₁.val
      have hd_eq : i₂.val * v.length = i₁.val * v.length + d * v.length := by
        dsimp [d]
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hi_lt)]
      have hi2_bound : i₂.val * v.length + r ≤ h * v.length := by
        have hi2_le : i₂.val + 1 ≤ h := i₂.isLt
        have hmul : (i₂.val + 1) * v.length ≤ h * v.length := Nat.mul_le_mul_right _ hi2_le
        rw [Nat.succ_mul] at hmul
        omega
      let tail_len := h * v.length - (i₂.val * v.length + r)
      have hdecomp : h * v.length = (i₁.val * v.length + r) + (d * v.length + tail_len) := by
        dsimp [tail_len]
        omega
      have hpow_blk : wordPower v h =
          streamBlock v hv 0 (i₁.val * v.length + r) ++
          streamBlock v hv (i₁.val * v.length + r) (d * v.length) ++
          streamBlock v hv (i₁.val * v.length + r + d * v.length) tail_len := by
        rw [← streamBlock_wordPower v hv h, hdecomp, streamBlock_add, Nat.zero_add,
          List.append_assoc]
        congr 1
        exact streamBlock_add v hv (i₁.val * v.length + r) (d * v.length) tail_len
      have hws_eq : ((ws.take (m i₁)).flatten ++ ws_mid.flatten) ++ (ws.drop (m i₂)).flatten =
          ((p ++ streamBlock v hv 0 (i₁.val * v.length + r)) ++
            streamBlock v hv (i₁.val * v.length + r) (d * v.length)) ++
          (streamBlock v hv (i₁.val * v.length + r + d * v.length) tail_len ++ s') := by
        have hleft : ((ws.take (m i₁)).flatten ++ ws_mid.flatten) ++ (ws.drop (m i₂)).flatten =
            ws.flatten := by
          rw [← List.flatten_append, ← hws_mid_split, ← List.flatten_append, List.take_append_drop]
        rw [hleft, hflat, hpow_blk]
        simp only [List.append_assoc]
      have hlen_12 : ((ws.take (m i₁)).flatten ++ ws_mid.flatten).length =
          ((p ++ streamBlock v hv 0 (i₁.val * v.length + r)) ++
            streamBlock v hv (i₁.val * v.length + r) (d * v.length)).length := by
        have : (ws.take (m i₁)).flatten.length = L (m i₁) := rfl
        simp only [List.length_append, length_streamBlock]
        rw [this, hL_m1, hmid_flat_len]
        dsimp [d]
        omega
      have hpref12 := (List.append_inj hws_eq hlen_12).1
      have hlen_1 : (ws.take (m i₁)).flatten.length =
          (p ++ streamBlock v hv 0 (i₁.val * v.length + r)).length := by
        have : (ws.take (m i₁)).flatten.length = L (m i₁) := rfl
        simp only [List.length_append, length_streamBlock]
        rw [this, hL_m1]
        omega
      have hmid_eq := (List.append_inj hpref12 hlen_1).2
      rw [hmid_flat_len]
      change ws_mid.flatten = streamBlock v hv r (d * v.length)
      rw [hmid_eq, Nat.add_comm (i₁.val * v.length) r, streamBlock_add_mul_length]
    have hwalk_exact : ∀ (zs : List (List A)) (j : ℕ),
        (∀ x ∈ zs, x ∈ (X : Set (List A))) →
        zs.flatten = streamBlock v hv j zs.flatten.length →
        BoundaryWalk (X : Set (List A)) v hv
          ⟨j % v.length, Nat.mod_lt j hv_pos⟩
          ⟨(j + zs.flatten.length) % v.length, Nat.mod_lt _ hv_pos⟩
          zs.length := by
      intro zs
      induction zs with
      | nil =>
        intro j _ _
        simp only [List.flatten_nil, List.length_nil, Nat.add_zero, List.length_nil]
        exact BoundaryWalk.refl _
      | cons x xs ih =>
        intro j hxs heq
        simp only [List.flatten_cons, List.length_append] at heq
        rw [streamBlock_add] at heq
        have hsplit : x = streamBlock v hv j x.length ∧
            xs.flatten = streamBlock v hv (j + x.length) xs.flatten.length :=
          List.append_inj heq (by simp)
        have hedge : BoundaryEdge (X : Set (List A)) v hv
            ⟨j % v.length, Nat.mod_lt j hv_pos⟩
            ⟨(j + x.length) % v.length, Nat.mod_lt _ hv_pos⟩ := by
          refine ⟨x, hxs x (by simp), ?_, ?_⟩
          · rw [streamBlock_mod]
            exact hsplit.1.symm
          · simp [Nat.mod_add_mod]
        have hxs_walk := ih (j + x.length) (fun y hy => hxs y (by simp [hy])) hsplit.2
        have hend_fin :
            (⟨(j + x.length + xs.flatten.length) % v.length, Nat.mod_lt _ hv_pos⟩ :
              Fin v.length) =
            ⟨(j + (x :: xs).flatten.length) % v.length, Nat.mod_lt _ hv_pos⟩ := by
          apply Fin.ext
          simp [Nat.add_assoc]
        rw [hend_fin] at hxs_walk
        rw [List.length_cons]
        exact BoundaryWalk.step hedge hxs_walk
    have hwalk := hwalk_exact ws_mid r hmid_mem hmid_stream
    have hend_cycle :
        (⟨(r + ws_mid.flatten.length) % v.length, Nat.mod_lt _ hv_pos⟩ : Fin v.length) =
        ⟨r % v.length, Nat.mod_lt r hv_pos⟩ := by
      apply Fin.ext
      change (r + ws_mid.flatten.length) % v.length = r % v.length
      rw [hmid_flat_len, Nat.add_mul_mod_self_right]
    rw [hend_cycle] at hwalk
    exact ⟨⟨r % v.length, Nat.mod_lt r hv_pos⟩, ws_mid.length, hmid_len_pos, hwalk⟩

end Section3Lemmas

end NeraudSelmiPeriodic
