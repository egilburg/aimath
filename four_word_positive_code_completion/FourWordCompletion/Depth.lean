module

public import FourWordCompletion.Obstruction

/-!
# Depth of the cut obstruction (Section 4 of the report)

With `S = {ε, ba}` and `X = W = {aa, aaba, abab, babab}`, some right factor `P` gives every
word of length at most five exactly one decomposition `s x p`. Together with
`local_obstruction` (length six always fails) this shows that the six-letter obstruction is
sharp.

The witness `P` is computed over the three-letter alphabet `Option Bool`
(`some false = a`, `some true = b`, `none =` any other letter) and pulled back along the
letter map `a ↦ some false`, `b ↦ some true`, other letters `↦ none`. Over `Option Bool`,
`P` consists of the words of length at most five that start with none of `aa, ba, abab`,
together with `baba`, `babaa` and `baba·c` for the other letter `c`. It was found by
computer search; the report's coefficient recurrence is not formalized, but any `P` with the
stated property agrees with it on these lengths because the right factor is unique.
-/

@[expose] public section

namespace FourWordCompletion

universe u

section StarDecision

variable {α : Type u} [DecidableEq α]

/-- Decide membership in `{u | u ∈ ws}*` (fuel `n` at least the word length). -/
def starB (ws : List (List α)) : Nat → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, c :: w => (splits (c :: w)).any fun q =>
      !q.1.isEmpty && ws.contains q.1 && starB ws n q.2

theorem starB_iff {ws : List (List α)} (hws : [] ∉ ws) :
    ∀ (n : Nat) (x : List α), x.length ≤ n →
      (starB ws n x = true ↔ x ∈ Star {u | u ∈ ws})
  | _, [], _ => by simp [starB, star_nil]
  | 0, _ :: _, hl => by simp at hl
  | n + 1, c :: w, hl => by
    simp only [starB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.contains_iff_mem]
    constructor
    · rintro ⟨⟨u, v⟩, hq, ⟨hu0, hu⟩, hv⟩
      have he := mem_splits.mp hq
      have hlen : v.length ≤ n := by
        have := congrArg List.length he
        simp only [List.length_append, List.length_cons] at this hl
        have : 0 < u.length := List.length_pos_iff.mpr hu0
        omega
      rw [← he]
      exact star_append (mem_star_of_mem hu) ((starB_iff hws n v hlen).mp hv)
    · intro hx
      rcases star_cases hx with h0 | ⟨u, v, hu, hv, he⟩
      · exact absurd h0 (List.cons_ne_nil _ _)
      · have hu0 : u ≠ [] := fun h => hws (h ▸ hu)
        have hlen : v.length ≤ n := by
          have := congrArg List.length he
          simp only [List.length_append, List.length_cons] at this hl
          have : 0 < u.length := List.length_pos_iff.mpr hu0
          omega
        exact ⟨(u, v), mem_splits.mpr he, ⟨hu0, hu⟩, (starB_iff hws n v hlen).mpr hv⟩

omit [DecidableEq α] in
/-- Unique decomposition from a computed count of valid cuts. -/
theorem uniqueDecomp_of_count {S X P : Set (List α)} (f : List α × List α × List α → Bool)
    {w : List α} (hf : ∀ t ∈ triples w, f t = true ↔ (t.1 ∈ S ∧ t.2.1 ∈ Star X ∧ t.2.2 ∈ P))
    (hc : (triples w).countP f = 1) : UniqueDecomp S X P w := by
  obtain ⟨t₀, h₀, hf₀, hu⟩ : ∃ t₀ ∈ triples w, f t₀ = true ∧
      ∀ t ∈ triples w, f t = true → t = t₀ := by
    clear hf
    generalize triples w = L at hc ⊢
    induction L with
    | nil => simp at hc
    | cons x L ih =>
      by_cases hx : f x = true
      · rw [List.countP_cons_of_pos hx] at hc
        have h0 : L.countP f = 0 := by omega
        rw [List.countP_eq_zero] at h0
        refine ⟨x, List.mem_cons_self, hx, fun t ht hft => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · exact absurd hft (h0 t ht)
      · rw [List.countP_cons_of_neg hx] at hc
        obtain ⟨t₀, h₀, hQ, hu⟩ := ih hc
        refine ⟨t₀, List.mem_cons_of_mem _ h₀, hQ, fun t ht hft => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact absurd hft hx
        · exact hu t ht hft
  obtain ⟨s, x, p⟩ := t₀
  obtain ⟨hs, hx, hp⟩ := (hf _ h₀).mp hf₀
  refine ⟨(s, x, p), ⟨hs, hx, hp, mem_triples.mp h₀⟩, ?_⟩
  rintro ⟨s', x', p'⟩ ⟨hs', hx', hp', he'⟩
  have hm := mem_triples.mpr he'
  exact hu _ hm ((hf _ hm).mpr ⟨hs', hx', hp'⟩)

end StarDecision

/-! ## The computation over `Option Bool` -/

namespace Depth

/-- `aa, aaba, abab, babab` over `Option Bool`. -/
def wList : List (List (Option Bool)) :=
  [[false, false], [false, false, true, false], [false, true, false, true],
    [true, false, true, false, true]].map (List.map some)

/-- `ε, ba` over `Option Bool`. -/
def sList : List (List (Option Bool)) := [[], [true, false]].map (List.map some)

/-- The right factor through length five. -/
def pB (p : List (Option Bool)) : Bool :=
  decide (p.length ≤ 5) &&
    ((([[false, false], [true, false], [false, true, false, true]].map (List.map some)).all
        fun t => !t.isPrefixOf p) ||
      decide (p ∈ [[some true, some false, some true, some false],
        [some true, some false, some true, some false, some false],
        [some true, some false, some true, some false, none]]))

def letters3 : List (Option Bool) := [none, some false, some true]

/-- All words of length at most `n` over `Option Bool`. -/
def allWords : Nat → List (List (Option Bool))
  | 0 => [[]]
  | n + 1 => [] :: letters3.flatMap fun c => (allWords n).map (c :: ·)

theorem mem_allWords : ∀ (n : Nat) (w : List (Option Bool)), w.length ≤ n → w ∈ allWords n
  | 0, [], _ => by simp [allWords]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by simp [allWords]
  | n + 1, c :: w, h => by
    simp only [allWords, List.mem_cons, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨c, by cases c with
      | none => simp [letters3]
      | some c => cases c <;> simp [letters3], w, mem_allWords n w (by simpa using h), rfl⟩

/-- The counting check: every word of length at most five has exactly one valid cut. -/
def check : Bool :=
  (allWords 5).all fun w => (triples w).countP (fun t =>
    decide (t.1 ∈ sList) && starB wList t.2.1.length t.2.1 && pB t.2.2) == 1

theorem check_eq_true : check = true := by decide +kernel

theorem uniqueDecomp_option (w : List (Option Bool)) (hw : w.length ≤ 5) :
    UniqueDecomp {v | v ∈ sList} {v | v ∈ wList} {v | pB v = true} w := by
  have hc := List.all_eq_true.mp check_eq_true w (mem_allWords 5 w hw)
  simp only [beq_iff_eq] at hc
  refine uniqueDecomp_of_count _ (fun t _ => ?_) hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq]
  rw [starB_iff (by decide) _ _ le_rfl]
  exact and_assoc

end Depth

/-! ## Transfer to an arbitrary alphabet -/

variable {A : Type u} [DecidableEq A]

/-- The letter map `a ↦ some false`, `b ↦ some true`, other letters `↦ none`. -/
def sig (a b : A) : A → Option Bool := fun x =>
  if x = a then some false else if x = b then some true else none

theorem map_sig_eq_map_some {a b : A} (hab : a ≠ b) :
    ∀ (w : List A) (v : List Bool), w.map (sig a b) = v.map some ↔ w = v.map (binEmbed a b)
  | [], v => by cases v <;> simp
  | x :: w, [] => by simp
  | x :: w, c :: v => by
    simp only [List.map_cons, List.cons.injEq, map_sig_eq_map_some hab w v]
    apply and_congr_left'
    cases c <;> by_cases hxa : x = a <;> by_cases hxb : x = b <;>
      simp_all [sig, binEmbed, Ne.symm hab]

theorem mem_pre_sig_iff {a b : A} (hab : a ≠ b) (L : List (List Bool)) (w : List A) :
    w ∈ pre (sig a b) {v | v ∈ L.map (List.map some)} ↔ w ∈ L.map (List.map (binEmbed a b)) := by
  simp only [mem_pre, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨v, hv, he⟩; exact ⟨v, hv, ((map_sig_eq_map_some hab w v).mp he.symm).symm⟩
  · rintro ⟨v, hv, he⟩; exact ⟨v, hv, ((map_sig_eq_map_some hab w v).mpr he.symm).symm⟩

/-- **Section 4, depth.** With `S = {ε, ba}` and `X = W`, a suitable `P` gives every word of
length at most five a unique decomposition. -/
theorem consistent_through_five {a b : A} (hab : a ≠ b) :
    ∃ P : Set (List A), ∀ w : List A, w.length ≤ 5 →
      UniqueDecomp {[], [b, a]} (fourWord a b) P w := by
  refine ⟨pre (sig a b) {v | Depth.pB v = true}, fun w hw => ?_⟩
  have h := uniqueDecomp_pre (sig a b) (Depth.uniqueDecomp_option (w.map (sig a b))
    (by simpa using hw))
  have hS : pre (sig a b) {v | v ∈ Depth.sList} = {[], [b, a]} := by
    ext w
    rw [Depth.sList, mem_pre_sig_iff hab]
    simp [binEmbed]
  have hX : pre (sig a b) {v | v ∈ Depth.wList} = fourWord a b := by
    ext w
    rw [Depth.wList, mem_pre_sig_iff hab]
    simp [binEmbed, fourWord]
  rw [hS, hX] at h
  exact h

end FourWordCompletion
