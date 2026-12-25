module

public import Std

@[expose] public section

set_option autoImplicit false

/-!
# Literal Certificate for the Height-Five Binary Counterexample

Adapted from `PeriodicLiteralCertificate.lean` in `egilburg/aimath`
(`neraud_selmi_periodic_uncompletable_words-r2`), preserving the exact `CodeDegree.Periodic`
declarations and kernel-checked `decide` proofs for Theorem 1's explicit counterexample.
-/

/- A kernel-checked literal certificate for the height-five example.
Every permitted separator survives every positive exponent. A longer power is missing. -/

namespace CodeDegree.Periodic

abbrev Word := List Bool

def bits (s : String) : Word := s.toList.map fun c => c == '1'

def words : Nat → List Word
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def t : Word := [false, false, true, false, true]

def shortTokens : List Word :=
  (words 4).filter fun w => w.take 2 == [false, true] || w.take 3 == [true, false, true]

def dictionary : List Word :=
  shortTokens ++ (words 5).filter fun w => !(shortTokens.contains (w.take 4)) && w != t

def generated (w : Word) : Prop :=
  ∃ tokens : List Word, (∀ tok ∈ tokens, tok ∈ dictionary) ∧ tokens.flatten = w

def factor (w : Word) : Prop :=
  ∃ left right : Word, generated (left ++ w ++ right)

def repetition (w : Word) : Nat → Word
  | 0 => []
  | n + 1 => w ++ repetition w n

private theorem rep_add (w : Word) (n m : Nat) :
    repetition w (n + m) = repetition w n ++ repetition w m := by
  induction n with
  | zero => simp [repetition]
  | succ n ih => simp [Nat.succ_add, repetition, ih, List.append_assoc]

private theorem rep_mul (w : Word) (d n : Nat) :
    repetition (repetition w d) n = repetition w (d * n) := by
  induction n with
  | zero => simp [repetition]
  | succ n ih => rw [repetition, ih, Nat.mul_succ, Nat.add_comm (d*n) d, rep_add]

private theorem rep_rotate (left right : Word) (n : Nat) :
    repetition (right ++ left) (n + 1) = right ++ repetition (left ++ right) n ++ left := by
  induction n with
  | zero => simp [repetition]
  | succ n ih => rw [repetition, ih, repetition]; simp [List.append_assoc]

private theorem generated_append {u v : Word} (hu : generated u) (hv : generated v) :
    generated (u ++ v) := by
  rcases hu with ⟨x, hmemX, rfl⟩
  rcases hv with ⟨y, hmemY, rfl⟩
  refine ⟨x ++ y, ?_, List.flatten_append⟩
  intro tok htok
  rcases List.mem_append.mp htok with hl | hr
  · exact hmemX tok hl
  · exact hmemY tok hr

private theorem generated_repetition {w : Word} (hw : generated w) (n : Nat) :
    generated (repetition w n) := by
  induction n with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ _ ih => exact generated_append hw ih

private theorem factor_from_rotation (left right : Word) (d n : Nat)
    (h : generated (repetition (right ++ left) (d+1))) :
    factor (repetition (left ++ right) n) := by
  have hlarge := generated_repetition h (n+1)
  rw [rep_mul, Nat.succ_mul, Nat.add_comm (d*(n+1)) (n+1), rep_add, rep_rotate] at hlarge
  exact ⟨right, left ++ repetition (right ++ left) (d*(n+1)), by
    simpa only [List.append_assoc] using hlarge⟩

private theorem mem_words_length (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => decide
  | cons bit rest ih =>
    cases bit <;> simp [words, List.mem_map, ih]

private def separators : List Word := (List.range 6).flatMap words

private theorem mem_separators (s : Word) (h : s.length ≤ 5) : s ∈ separators := by
  apply List.mem_flatMap.mpr
  exact ⟨s.length, List.mem_range.mpr (by omega), mem_words_length s⟩

private def parse : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, w =>
    match dictionary.find? (fun tok => w.take tok.length == tok) with
    | none => []
    | some tok => tok :: parse fuel (w.drop tok.length)

private def cycleRows : List (Word × Nat × Nat) := [
    ([], 4, 1),
    ([false], 1, 3),
    ([true], 1, 3),
    ([false, false], 2, 2),
    ([false, true], 1, 3),
    ([true, false], 2, 2),
    ([true, true], 2, 2),
    ([false, false, false], 1, 4),
    ([false, false, true], 2, 1),
    ([false, true, false], 1, 1),
    ([false, true, true], 1, 1),
    ([true, false, false], 1, 4),
    ([true, false, true], 2, 1),
    ([true, true, false], 1, 4),
    ([true, true, true], 1, 4),
    ([false, false, false, false], 3, 1),
    ([false, false, false, true], 1, 1),
    ([false, false, true, false], 3, 1),
    ([false, false, true, true], 3, 1),
    ([false, true, false, false], 3, 1),
    ([false, true, false, true], 4, 1),
    ([false, true, true, false], 3, 1),
    ([false, true, true, true], 3, 1),
    ([true, false, false, false], 3, 1),
    ([true, false, false, true], 1, 1),
    ([true, false, true, false], 3, 1),
    ([true, false, true, true], 3, 1),
    ([true, true, false, false], 3, 1),
    ([true, true, false, true], 1, 1),
    ([true, true, true, false], 3, 1),
    ([true, true, true, true], 3, 1),
    ([false, false, false, false, false], 4, 1),
    ([false, false, false, false, true], 4, 1),
    ([false, false, false, true, false], 4, 1),
    ([false, false, false, true, true], 4, 1),
    ([false, false, true, false, false], 4, 1),
    ([false, false, true, false, true], 4, 1),
    ([false, false, true, true, false], 4, 1),
    ([false, false, true, true, true], 4, 1),
    ([false, true, false, false, false], 1, 4),
    ([false, true, false, false, true], 1, 3),
    ([false, true, false, true, false], 1, 3),
    ([false, true, false, true, true], 1, 3),
    ([false, true, true, false, false], 1, 4),
    ([false, true, true, false, true], 1, 3),
    ([false, true, true, true, false], 1, 4),
    ([false, true, true, true, true], 1, 4),
    ([true, false, false, false, false], 4, 1),
    ([true, false, false, false, true], 4, 1),
    ([true, false, false, true, false], 4, 1),
    ([true, false, false, true, true], 4, 1),
    ([true, false, true, false, false], 4, 1),
    ([true, false, true, false, true], 4, 1),
    ([true, false, true, true, false], 4, 1),
    ([true, false, true, true, true], 4, 1),
    ([true, true, false, false, false], 4, 1),
    ([true, true, false, false, true], 4, 1),
    ([true, true, false, true, false], 4, 1),
    ([true, true, false, true, true], 4, 1),
    ([true, true, true, false, false], 4, 1),
    ([true, true, true, false, true], 4, 1),
    ([true, true, true, true, false], 4, 1),
    ([true, true, true, true, true], 4, 1)
  ]

private def verifyCycle (s : Word) (phase copies : Nat) : Bool :=
  let period := t ++ s
  let w := repetition (period.drop phase ++ period.take phase) copies
  let p := parse w.length w
  (copies > 0) && (p.all fun tok => dictionary.contains tok) && p.flatten == w

private def checkSeparator (s : Word) : Bool :=
  match cycleRows.find? (fun row => row.1 == s) with
  | none => false
  | some (_, phase, copies) => verifyCycle s phase copies

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verified : separators.all checkSeparator = true := by decide

/-- Every permitted separator has a completable power of every exponent. -/
theorem all_powers_factor (s : Word) (h : s.length ≤ 5) (n : Nat) :
    factor (repetition (t ++ s) n) := by
  have hs := List.all_eq_true.mp verified s (mem_separators s h)
  cases hfind : cycleRows.find? (fun row => row.1 == s) with
  | none => simp [checkSeparator, hfind] at hs
  | some row =>
    obtain ⟨_, phase, copies⟩ := row
    have hc : verifyCycle s phase copies = true := by simpa only [checkSeparator, hfind] using hs
    simp only [verifyCycle, Bool.and_eq_true_iff] at hc
    rcases hc with ⟨⟨hpos, hmem⟩, hparse⟩
    let left := (t ++ s).take phase
    let right := (t ++ s).drop phase
    have hsplit : left ++ right = t ++ s := List.take_append_drop ..
    have hpath : generated (repetition (right ++ left) copies) := by
      let w := repetition (right ++ left) copies
      refine ⟨parse w.length w, ?_, ?_⟩
      · intro tok ht
        simpa using List.all_eq_true.mp hmem tok ht
      · exact beq_iff_eq.mp hparse
    cases copies with
    | zero => simp at hpos
    | succ d =>
      rw [← hsplit]
      exact factor_from_rotation left right d n hpath

private theorem token_check :
    dictionary.all (fun tok => decide (tok.length ≤ t.length) && !(t.take tok.length == tok)) = true := by
  decide

/-- The prescribed word cannot be read from a codeword boundary. -/
theorem t_root_uncompletable : ¬ ∃ right : Word, generated (t ++ right) := by
  rintro ⟨right, tokens, htokens, hword⟩
  cases tokens with
  | nil =>
    have h := congrArg List.length hword
    have ht : t.length = 5 := by decide
    simp [ht] at h
    omega
  | cons first rest =>
    have hc := List.all_eq_true.mp token_check first (htokens first (by simp))
    have hparts := Bool.and_eq_true_iff.mp hc
    have hlen : first.length ≤ t.length := of_decide_eq_true hparts.1
    have ht := congrArg (List.take first.length) hword
    rw [List.flatten_cons, List.take_left, List.take_append_of_le_length hlen] at ht
    have htest : (t.take first.length == first) = true := beq_iff_eq.mpr ht.symm
    simp [htest] at hparts

private def prefixFreeCheck : Bool :=
  dictionary.all fun x => dictionary.all fun y =>
    !(y.take x.length == x) || x == y

private theorem prefix_free_verified : prefixFreeCheck = true := by decide

theorem dictionary_prefix_free {x y : Word} (hx : x ∈ dictionary) (hy : y ∈ dictionary)
    (hxy : y.take x.length = x) : x = y := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp prefix_free_verified x hx) y hy
  simp [hxy] at h
  exact h

theorem height_five : (dictionary.map List.length).foldl max 0 = 5 := by decide

private def isLeaf (word : Word) : Bool :=
  let short := word.take 2 == [false, true] || word.take 3 == [true, false, true]
  (word.length == 4 && short) || (word.length == 5 && !short && word != t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_membership :
    separators.all (fun state => dictionary.contains state == isLeaf state) = true := by decide

private theorem contains_eq_leaf {state : Word} (h : state.length ≤ 5) :
    dictionary.contains state = isLeaf state :=
  beq_iff_eq.mp (List.all_eq_true.mp checked_membership state (mem_separators state h))

private def readStep (state : Word) (letter : Bool) : Option Word :=
  let next := state ++ [letter]
  if isLeaf next then some []
  else if next.length ≤ 4 then some next else none

private def run : Word → Word → Option Word
  | state, [] => some state
  | state, letter :: tail => (readStep state letter).bind fun next => run next tail

private theorem run_append (state x y : Word) :
    run state (x ++ y) = (run state x).bind fun next => run next y := by
  induction x generalizing state with
  | nil => rfl
  | cons letter rest ih =>
    simp only [List.cons_append, run]
    cases h : readStep state letter with
    | none => rfl
    | some next => exact ih next

private theorem length_limits :
    dictionary.all (fun tok => decide (0 < tok.length ∧ tok.length ≤ 5)) = true := by
  decide

private theorem token_bounds {tok : Word} (htok : tok ∈ dictionary) :
    0 < tok.length ∧ tok.length ≤ 5 :=
  of_decide_eq_true (List.all_eq_true.mp length_limits tok htok)

private theorem read_to_token (front rest : Word) (h : front ++ rest ∈ dictionary)
    (hne : rest ≠ []) : run front rest = some [] := by
  induction rest generalizing front with
  | nil => contradiction
  | cons bit tail ih =>
    cases tail with
    | nil =>
      have hmem : dictionary.contains (front ++ [bit]) = true := by simpa using h
      have hleaf := (contains_eq_leaf (token_bounds h).2).symm.trans hmem
      simp [run, readStep, hleaf]
    | cons next more =>
      let stem := front ++ [bit]
      let tail := next :: more
      have hsplit : stem ++ tail = front ++ bit :: next :: more := by
        simp [stem, tail, List.append_assoc]
      have hwhole : stem ++ tail ∈ dictionary := by rwa [hsplit]
      have hstem : stem ∉ dictionary := by
        intro hmem
        have heq := dictionary_prefix_free hmem hwhole (List.take_left ..)
        have hlen := congrArg List.length heq
        simp [tail] at hlen
      have hlen := (token_bounds hwhole).2
      simp only [List.length_append, tail, List.length_cons] at hlen
      have hstemlen : stem.length ≤ 4 := by omega
      have hcontains : dictionary.contains stem = false := by simpa using hstem
      have hleaf := (contains_eq_leaf (by omega : stem.length ≤ 5)).symm.trans hcontains
      have hstep : readStep front bit = some stem := by
        change (if isLeaf stem then some [] else if stem.length ≤ 4 then some stem else none) = some stem
        simp [hleaf, hstemlen]
      change (readStep front bit).bind (fun state => run state tail) = some []
      rw [hstep]
      exact ih stem hwhole (by simp)

private theorem generated_reads {w : Word} (h : generated w) : run [] w = some [] := by
  rcases h with ⟨tokens, hmem, rfl⟩
  induction tokens with
  | nil => rfl
  | cons token rest ih =>
    have ht : token ∈ dictionary := hmem token (by simp)
    have hne : token ≠ [] := by
      have hlen := (token_bounds ht).1
      intro hnil
      simp [hnil] at hlen
    have hread : run [] token = some [] := read_to_token [] token (by simpa using ht) hne
    simp only [List.flatten_cons, run_append, hread, Option.bind]
    exact ih (fun tok hh => hmem tok (by simp [hh]))

private theorem step_bound {state next : Word} {letter : Bool}
    (h : readStep state letter = some next) : next.length ≤ 4 := by
  unfold readStep at h
  dsimp only at h
  split at h
  · have hn := Option.some.inj h
    simp [← hn]
  · split at h
    · rename_i hlen
      exact (Option.some.inj h) ▸ hlen
    · contradiction

private theorem run_bound {start w finish : Word} (hstart : start.length ≤ 4)
    (h : run start w = some finish) : finish.length ≤ 4 := by
  induction w generalizing start with
  | nil =>
    have hsame := Option.some.inj h
    exact hsame ▸ hstart
  | cons bit rest ih =>
    simp only [run] at h
    cases hs : readStep start bit with
    | none => simp [hs] at h
    | some next =>
      have hnext : run next rest = some finish := by simpa only [hs, Option.bind] using h
      exact ih (step_bound hs) hnext

def longPeriod : Word := t ++ [false, false, false, false, false, true]

/-- A witness to incompleteness for the same concrete dictionary. -/
def excludedPower : Word := repetition longPeriod 5

private def stateNumber (state : Word) : Nat :=
  state.foldl (fun index bit => 2 * index + (if bit then 1 else 0)) 1

private def rankBudget (state : Word) : Nat :=
  let ranks : List Nat := [0, 0, 2, 2, 4, 1, 4, 4, 1, 1, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 0, 0, 0, 3, 3, 0, 0, 3, 3, 3, 3]
  ranks[stateNumber state]?.getD 0

private def descending (state : Word) : Bool :=
  decide (rankBudget state ≤ 4) &&
  match run state longPeriod with
  | none => true
  | some next => decide (rankBudget next < rankBudget state)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_descent (depth : Nat) (h : depth ≤ 4) :
    (words depth).all descending = true := by
  have cases : depth = 0 ∨ depth = 1 ∨ depth = 2 ∨ depth = 3 ∨ depth = 4 := by omega
  rcases cases with z | o | tw | th | f
  all_goals subst depth
  all_goals decide

private theorem descent_bound {state : Word} (hstate : state.length ≤ 4) :
    rankBudget state ≤ 4 ∧
      (∀ next, run state longPeriod = some next → rankBudget next < rankBudget state) := by
  have checked := List.all_eq_true.mp (checked_descent state.length hstate) state
    (mem_words_length state)
  have facts := Bool.and_eq_true_iff.mp checked
  refine ⟨of_decide_eq_true facts.1, ?_⟩
  intro next hread
  have hh := facts.2
  rw [hread] at hh
  exact of_decide_eq_true hh

private theorem iterate_exclusion {state : Word} (hstate : state.length ≤ 4) (n : Nat)
    (h : rankBudget state < n) : run state (repetition longPeriod n) = none := by
  induction n generalizing state with
  | zero => omega
  | succ n ih =>
    rw [repetition, run_append]
    cases step : run state longPeriod with
    | none => rfl
    | some next =>
      have hz := (descent_bound hstate).2 next step
      exact ih (run_bound hstate step) (by omega)

theorem excluded_power_missing : ¬ factor excludedPower := by
  rintro ⟨left, right, h⟩
  have hc := generated_reads h
  rw [run_append, run_append] at hc
  cases hp : run [] left with
  | none => simp [hp] at hc
  | some state =>
    have hbound : state.length ≤ 4 := run_bound (by decide) hp
    have hrank := (descent_bound hbound).1
    have hdead : run state excludedPower = none :=
      iterate_exclusion hbound 5 (by omega)
    simp [hp, hdead, Option.bind] at hc

end CodeDegree.Periodic
