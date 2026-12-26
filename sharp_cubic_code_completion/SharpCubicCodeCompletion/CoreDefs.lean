module

public import Mathlib.Tactic
public import ReutenauerFactorization.Corollaries
public import ShorAndStrongTriangle.BayonetCBC
public import BinaryNonfreeFactorization.Binary
public import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions, Base Cases, and Computable Reutenauer Verifier (`SharpCubicCodeCompletion`)

This module provides the foundational definitions and base-case lemmas for
`SharpCubicCodeCompletion`:
1. `nonACount`: number of marker letters (`≠ a`) in a word, with `simp` lemmas.
2. `maxARunAux` / `maxARun`: longest contiguous run of `a` in a word, characterized via
   `List.replicate k a <:+: w`.
3. `wordRuns` and `buildWordFromRuns`: exact decomposition of a word into alternating
   `a`-run lengths and non-`a` letters, with round-trip identities and `maxARun` agreement.
4. `heightBound` and `finHeightBound`: `max 1 (maxARun a ·)` over sets and finite lists.
5. `HasCapCompletion` and `HasCapCompletionOrder`: cap-`k` finite maximal code completion
   predicates, equivalence via `exists_unique_pure_power`, monotonicity, and reversal.
6. `isMaximalCode_reverse_general`: general alphabet reversal invariance of `IsMaximalCode`.
7. `char_maximalCode_of_factorization` and `char_completion_of_factorization`: direct
   Reutenauer converse certification from finite `{0, 1}` factorizations.
8. `subsingleton_alpha_cap_iff` and `subsingleton_alpha_cap_order_iff`: unary alphabet base case.
9. `verifyCapWitnessCore`, `verifyCapWitness`, `verifyCapWitnessAB` and their soundness
   theorems: fast sparse-polynomial computable Reutenauer witness checkers for `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization ShorAndStrongTriangle

section NonACount

variable {A : Type*} [DecidableEq A]

/-- Number of non-`a` letters (markers) in a word `w`. -/
def nonACount (a : A) (w : List A) : ℕ :=
  w.countP (fun c => decide (c ≠ a))

@[simp]
theorem nonACount_nil (a : A) : nonACount a [] = 0 := rfl

@[simp]
theorem nonACount_cons (a c : A) (w : List A) :
    nonACount a (c :: w) = if c = a then nonACount a w else nonACount a w + 1 := by
  unfold nonACount
  rw [List.countP_cons]
  by_cases h : c = a <;> simp [h]

theorem nonACount_cons_self (a : A) (w : List A) :
    nonACount a (a :: w) = nonACount a w := by
  simp

theorem nonACount_cons_of_ne {a c : A} (hc : c ≠ a) (w : List A) :
    nonACount a (c :: w) = nonACount a w + 1 := by
  simp [hc]

@[simp]
theorem nonACount_singleton_self (a : A) : nonACount a [a] = 0 := by
  simp

theorem nonACount_singleton_of_ne {a c : A} (hc : c ≠ a) : nonACount a [c] = 1 := by
  simp [hc]

@[simp]
theorem nonACount_append (a : A) (u v : List A) :
    nonACount a (u ++ v) = nonACount a u + nonACount a v := by
  simp [nonACount, List.countP_append]

@[simp]
theorem nonACount_reverse (a : A) (w : List A) :
    nonACount a w.reverse = nonACount a w := by
  simp [nonACount, List.countP_reverse]

@[simp]
theorem nonACount_replicate_self (a : A) (k : ℕ) :
    nonACount a (List.replicate k a) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem nonACount_le_length (a : A) (w : List A) : nonACount a w ≤ w.length := by
  simp [nonACount, List.countP_le_length]

theorem nonACount_eq_zero_iff_forall (a : A) (w : List A) :
    nonACount a w = 0 ↔ ∀ c ∈ w, c = a := by
  simp [nonACount, List.countP_eq_zero]

theorem nonACount_eq_zero_iff (a : A) (w : List A) :
    nonACount a w = 0 ↔ w = List.replicate w.length a := by
  rw [nonACount_eq_zero_iff_forall]
  constructor
  · intro h
    exact List.eq_replicate_iff.mpr ⟨rfl, h⟩
  · intro h c hc
    rw [h] at hc
    exact (List.mem_replicate.mp hc).2

theorem nonACount_eq_zero_iff_exists_replicate (a : A) (w : List A) :
    nonACount a w = 0 ↔ ∃ k : ℕ, w = List.replicate k a :=
  ⟨fun h => ⟨w.length, (nonACount_eq_zero_iff a w).mp h⟩,
   fun ⟨k, hk⟩ => by rw [hk, nonACount_replicate_self]⟩

end NonACount

section MaxARun

variable {A : Type*} [DecidableEq A]

/-- Auxiliary accumulator for computing the longest contiguous run of `a`. -/
def maxARunAux (a : A) : ℕ → ℕ → List A → ℕ
  | cur, best, [] => max best cur
  | cur, best, c :: w =>
    if c = a then maxARunAux a (cur + 1) best w
    else maxARunAux a 0 (max best cur) w

/-- Length of the longest contiguous run of `a` in `w`. -/
def maxARun (a : A) (w : List A) : ℕ :=
  maxARunAux a 0 0 w

@[simp]
theorem maxARun_nil (a : A) : maxARun a [] = 0 := rfl

private theorem replicate_isInfix_replicate_iff {B : Type*} {a : B} {k m : ℕ} :
    List.replicate k a <:+: List.replicate m a ↔ k ≤ m := by
  constructor
  · intro h
    simpa using h.length_le
  · intro h
    refine ⟨[], List.replicate (m - k) a, ?_⟩
    simp only [List.nil_append, ← List.replicate_add]
    congr 1
    omega

omit [DecidableEq A] in
private theorem replicate_isInfix_append_nonA {a c : A} (hc : c ≠ a) {u v : List A} {k : ℕ} :
    List.replicate k a <:+: u ++ c :: v ↔
      List.replicate k a <:+: u ∨ List.replicate k a <:+: v := by
  constructor
  · rintro ⟨p, s, hps⟩
    rcases le_or_gt (p.length + k) u.length with hle | hgt
    · left
      refine ⟨p, u.drop (p.length + k), ?_⟩
      have htake := congrArg (List.take (p.length + k)) hps
      have hlhs : (p ++ List.replicate k a ++ s).take (p.length + k) =
          p ++ List.replicate k a := by
        rw [List.append_assoc]
        have hlen : (p ++ List.replicate k a).length = p.length + k := by simp
        rw [← hlen, ← List.append_assoc]
        exact List.take_left
      have hrhs : (u ++ c :: v).take (p.length + k) = u.take (p.length + k) :=
        List.take_append_of_le_length hle
      rw [hlhs, hrhs] at htake
      rw [htake, List.take_append_drop]
    · right
      have hge : u.length + 1 ≤ p.length := by
        by_contra hlt
        have hp_le : p.length ≤ u.length := by omega
        have hget1 : (u ++ c :: v)[u.length]? = some c := by simp
        have hget2 : (p ++ List.replicate k a ++ s)[u.length]? = some a := by
          rw [List.append_assoc, List.getElem?_append_right hp_le,
            List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show u.length - p.length < k by omega]
        rw [hps, hget1] at hget2
        exact hc (Option.some.inj hget2)
      refine ⟨p.drop (u.length + 1), s, ?_⟩
      have hdrop := congrArg (List.drop (u.length + 1)) hps
      have hlhs : (p ++ List.replicate k a ++ s).drop (u.length + 1) =
          p.drop (u.length + 1) ++ List.replicate k a ++ s := by
        rw [List.append_assoc, List.drop_append_of_le_length hge, List.append_assoc]
      have hrhs : (u ++ c :: v).drop (u.length + 1) = v := by
        rw [← List.singleton_append, ← List.append_assoc]
        simp
      rw [hlhs, hrhs] at hdrop
      exact hdrop
  · rintro (⟨p, s, rfl⟩ | ⟨p, s, rfl⟩)
    · exact ⟨p, s ++ c :: v, by simp [List.append_assoc]⟩
    · exact ⟨u ++ c :: p, s, by simp [List.append_assoc]⟩

private theorem le_maxARunAux_iff (a : A) (cur best : ℕ) (w : List A) (k : ℕ) :
    k ≤ maxARunAux a cur best w ↔
      k ≤ best ∨ List.replicate k a <:+: List.replicate cur a ++ w := by
  induction w generalizing cur best with
  | nil =>
    simp only [maxARunAux, List.append_nil, le_max_iff, replicate_isInfix_replicate_iff]
  | cons c w ih =>
    by_cases hca : c = a
    · subst hca
      simp only [maxARunAux, ↓reduceIte, ih (cur + 1) best]
      have happ : List.replicate (cur + 1) c ++ w = List.replicate cur c ++ (c :: w) := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [happ]
    · simp only [maxARunAux, hca, ↓reduceIte, ih 0 (max best cur), List.replicate_zero,
        List.nil_append, le_max_iff, replicate_isInfix_append_nonA hca,
        replicate_isInfix_replicate_iff, or_assoc]

theorem le_maxARun_iff_replicate_isInfix (a : A) (w : List A) (k : ℕ) :
    k ≤ maxARun a w ↔ List.replicate k a <:+: w := by
  rw [maxARun, le_maxARunAux_iff]
  simp only [Nat.le_zero, List.replicate_zero, List.nil_append, or_iff_right_iff_imp]
  rintro rfl
  exact ⟨[], w, by simp⟩

theorem replicate_isInfix_of_le_maxARun {a : A} {w : List A} {k : ℕ}
    (hk : k ≤ maxARun a w) : List.replicate k a <:+: w :=
  (le_maxARun_iff_replicate_isInfix a w k).mp hk

theorem le_maxARun_of_replicate_isInfix {a : A} {w : List A} {k : ℕ}
    (hk : List.replicate k a <:+: w) : k ≤ maxARun a w :=
  (le_maxARun_iff_replicate_isInfix a w k).mpr hk

theorem maxARun_le_iff (a : A) (w : List A) (m : ℕ) :
    maxARun a w ≤ m ↔ ∀ k, List.replicate k a <:+: w → k ≤ m := by
  constructor
  · intro hm k hk
    exact le_trans (le_maxARun_of_replicate_isInfix hk) hm
  · intro h
    exact h (maxARun a w) (replicate_isInfix_of_le_maxARun le_rfl)

theorem maxARun_le_iff_not_replicate_isInfix (a : A) (w : List A) (m : ℕ) :
    maxARun a w ≤ m ↔ ¬ List.replicate (m + 1) a <:+: w := by
  rw [← le_maxARun_iff_replicate_isInfix, not_le]
  omega

theorem maxARun_le_length (a : A) (w : List A) : maxARun a w ≤ w.length := by
  have h := (replicate_isInfix_of_le_maxARun (a := a) (w := w) le_rfl).length_le
  simpa using h

@[simp]
theorem maxARun_replicate_self (a : A) (k : ℕ) :
    maxARun a (List.replicate k a) = k := by
  apply le_antisymm
  · simpa using maxARun_le_length a (List.replicate k a)
  · exact le_maxARun_of_replicate_isInfix List.infix_rfl

private theorem eq_of_le_iff_le {m n : ℕ} (h : ∀ k, k ≤ m ↔ k ≤ n) : m = n :=
  le_antisymm ((h m).mp le_rfl) ((h n).mpr le_rfl)

@[simp]
theorem maxARun_reverse (a : A) (w : List A) :
    maxARun a w.reverse = maxARun a w := by
  apply eq_of_le_iff_le
  intro k
  rw [le_maxARun_iff_replicate_isInfix, le_maxARun_iff_replicate_isInfix]
  constructor
  · intro h
    have hr := h.reverse
    simpa [List.reverse_replicate] using hr
  · intro h
    have hr := h.reverse
    simpa [List.reverse_replicate] using hr

theorem maxARun_append_nonA {a c : A} (hc : c ≠ a) (u v : List A) :
    maxARun a (u ++ c :: v) = max (maxARun a u) (maxARun a v) := by
  apply eq_of_le_iff_le
  intro k
  rw [le_maxARun_iff_replicate_isInfix, replicate_isInfix_append_nonA hc,
    le_max_iff, le_maxARun_iff_replicate_isInfix, le_maxARun_iff_replicate_isInfix]

theorem maxARun_replicate_append_nonA {a c : A} (hc : c ≠ a) (r : ℕ) (v : List A) :
    maxARun a (List.replicate r a ++ c :: v) = max r (maxARun a v) := by
  rw [maxARun_append_nonA hc, maxARun_replicate_self]

theorem maxARun_eq_zero_iff (a : A) (w : List A) :
    maxARun a w = 0 ↔ a ∉ w := by
  constructor
  · intro h ha
    have hinf : List.replicate 1 a <:+: w := by
      rcases List.mem_iff_append.mp ha with ⟨p, s, rfl⟩
      exact ⟨p, s, by simp⟩
    have h1 := le_maxARun_of_replicate_isInfix hinf
    omega
  · intro h
    apply Nat.eq_zero_of_le_zero
    rw [maxARun_le_iff_not_replicate_isInfix]
    rintro ⟨p, s, hps⟩
    apply h
    rw [← hps]
    simp

end MaxARun

section WordRuns

variable {A : Type*} [DecidableEq A]

/-- Auxiliary accumulator decomposing a word into alternating `a`-run lengths and markers `≠ a`. -/
def wordRunsAux (a : A) (cur : ℕ) : List A → List ℕ × List A
  | [] => ([cur], [])
  | c :: w =>
    if c = a then wordRunsAux a (cur + 1) w
    else
      let res := wordRunsAux a 0 w
      (cur :: res.1, c :: res.2)

/-- Decomposes `w` into `([r₀, r₁, ..., rₘ], [b₁, ..., bₘ])` with `rᵢ` the `a`-run lengths
and every `bᵢ ≠ a`. -/
def wordRuns (a : A) (w : List A) : List ℕ × List A :=
  wordRunsAux a 0 w

/-- Inverse of `wordRuns`: interleaves `a`-runs `r₀, r₁, ..., rₘ` with markers `b₁, ..., bₘ`. -/
def buildWordFromRuns {A : Type*} (a : A) : List ℕ → List A → List A
  | [], _ => []
  | r :: _, [] => List.replicate r a
  | r :: rs, b :: bs => List.replicate r a ++ b :: buildWordFromRuns a rs bs

@[simp]
theorem wordRuns_nil (a : A) : wordRuns a [] = ([0], []) := rfl

@[simp]
theorem buildWordFromRuns_nil_left {A : Type*} (a : A) (bs : List A) :
    buildWordFromRuns a [] bs = [] := rfl

@[simp]
theorem buildWordFromRuns_singleton {A : Type*} (a : A) (r : ℕ) (rs : List ℕ) :
    buildWordFromRuns a (r :: rs) [] = List.replicate r a := rfl

@[simp]
theorem buildWordFromRuns_cons {A : Type*} (a : A) (r : ℕ) (rs : List ℕ) (b : A) (bs : List A) :
    buildWordFromRuns a (r :: rs) (b :: bs) =
      List.replicate r a ++ b :: buildWordFromRuns a rs bs := rfl

private theorem wordRunsAux_length (a : A) (cur : ℕ) (w : List A) :
    (wordRunsAux a cur w).1.length = (wordRunsAux a cur w).2.length + 1 := by
  induction w generalizing cur with
  | nil => simp [wordRunsAux]
  | cons c w ih =>
    by_cases hca : c = a
    · simp [wordRunsAux, hca, ih (cur + 1)]
    · simp [wordRunsAux, hca, ih 0]

theorem wordRuns_length (a : A) (w : List A) :
    (wordRuns a w).1.length = (wordRuns a w).2.length + 1 :=
  wordRunsAux_length a 0 w

private theorem wordRunsAux_mem_snd_ne (a : A) (cur : ℕ) (w : List A) :
    ∀ b ∈ (wordRunsAux a cur w).2, b ≠ a := by
  induction w generalizing cur with
  | nil => simp [wordRunsAux]
  | cons c w ih =>
    intro b hb
    by_cases hca : c = a
    · simp only [wordRunsAux, hca, ↓reduceIte] at hb
      exact ih (cur + 1) b hb
    · simp only [wordRunsAux, hca, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hca
      · exact ih 0 b hb

theorem wordRuns_mem_snd_ne (a : A) (w : List A) :
    ∀ b ∈ (wordRuns a w).2, b ≠ a :=
  wordRunsAux_mem_snd_ne a 0 w

private theorem wordRunsAux_snd_length (a : A) (cur : ℕ) (w : List A) :
    (wordRunsAux a cur w).2.length = nonACount a w := by
  induction w generalizing cur with
  | nil => simp [wordRunsAux]
  | cons c w ih =>
    by_cases hca : c = a
    · simp [wordRunsAux, hca, ih (cur + 1)]
    · simp [wordRunsAux, hca, ih 0]

theorem wordRuns_snd_length (a : A) (w : List A) :
    (wordRuns a w).2.length = nonACount a w :=
  wordRunsAux_snd_length a 0 w

private theorem buildWordFromRuns_wordRunsAux (a : A) (cur : ℕ) (w : List A) :
    buildWordFromRuns a (wordRunsAux a cur w).1 (wordRunsAux a cur w).2 =
      List.replicate cur a ++ w := by
  induction w generalizing cur with
  | nil => simp [wordRunsAux]
  | cons c w ih =>
    by_cases hca : c = a
    · subst hca
      simp only [wordRunsAux, ↓reduceIte, ih (cur + 1)]
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    · simp only [wordRunsAux, hca, ↓reduceIte]
      have hne : (wordRunsAux a 0 w).1 ≠ [] := by
        intro hnil
        have hlen := wordRunsAux_length a 0 w
        rw [hnil] at hlen
        simp at hlen
      cases h1 : (wordRunsAux a 0 w).1 with
      | nil => exact absurd h1 hne
      | cons r₀ rs =>
        have h2 := ih 0
        rw [h1, List.replicate_zero, List.nil_append] at h2
        cases hb : (wordRunsAux a 0 w).2 with
        | nil =>
          simp only [buildWordFromRuns]
          rw [← h2]
          simp [hb]
        | cons b bs =>
          simp only [buildWordFromRuns]
          rw [← h2]
          simp [hb]

theorem buildWordFromRuns_wordRuns (a : A) (w : List A) :
    buildWordFromRuns a (wordRuns a w).1 (wordRuns a w).2 = w := by
  have h := buildWordFromRuns_wordRunsAux a 0 w
  rw [List.replicate_zero, List.nil_append] at h
  exact h

private theorem wordRunsAux_replicate_append (a : A) (cur r : ℕ) (w : List A) :
    wordRunsAux a cur (List.replicate r a ++ w) = wordRunsAux a (cur + r) w := by
  induction r generalizing cur with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [wordRunsAux, ↓reduceIte]
    rw [ih (cur + 1), Nat.add_assoc, Nat.add_comm 1 r]

private theorem wordRunsAux_buildWordFromRuns (a : A) (cur r : ℕ) (rs : List ℕ) (bs : List A)
    (hlen : rs.length = bs.length) (hbs : ∀ b ∈ bs, b ≠ a) :
    wordRunsAux a cur (buildWordFromRuns a (r :: rs) bs) = ((cur + r) :: rs, bs) := by
  induction bs generalizing cur r rs with
  | nil =>
    cases rs with
    | nil =>
      simp only [buildWordFromRuns_singleton]
      have h := wordRunsAux_replicate_append a cur r []
      rw [List.append_nil] at h
      exact h
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r' rs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hb_ne : b ≠ a := hbs b (by simp)
      have hbs' : ∀ x ∈ bs, x ≠ a := fun x hx => hbs x (by simp [hx])
      rw [buildWordFromRuns_cons, wordRunsAux_replicate_append]
      simp only [wordRunsAux, hb_ne, ↓reduceIte]
      have hrec := ih 0 r' rs' hlen hbs'
      rw [Nat.zero_add] at hrec
      rw [hrec]

theorem wordRuns_buildWordFromRuns (a : A) (rs : List ℕ) (bs : List A)
    (hlen : rs.length = bs.length + 1) (hbs : ∀ b ∈ bs, b ≠ a) :
    wordRuns a (buildWordFromRuns a rs bs) = (rs, bs) := by
  cases rs with
  | nil => simp at hlen
  | cons r rs' =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simpa [wordRuns] using wordRunsAux_buildWordFromRuns a 0 r rs' bs hlen hbs

private theorem foldl_max_wordRunsAux (a : A) (cur best : ℕ) (w : List A) :
    (wordRunsAux a cur w).1.foldl max best = maxARunAux a cur best w := by
  induction w generalizing cur best with
  | nil => simp [wordRunsAux, maxARunAux]
  | cons c w ih =>
    by_cases hca : c = a
    · simp only [wordRunsAux, maxARunAux, hca, ↓reduceIte]
      exact ih (cur + 1) best
    · simp only [wordRunsAux, maxARunAux, hca, ↓reduceIte, List.foldl_cons]
      exact ih 0 (max best cur)

theorem maxARun_eq_wordRuns_foldl (a : A) (w : List A) :
    maxARun a w = (wordRuns a w).1.foldl max 0 :=
  (foldl_max_wordRunsAux a 0 0 w).symm

private theorem mem_le_foldl_max {L : List ℕ} {init x : ℕ} (hx : x ∈ L) :
    x ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    have hinit : ∀ (M : List ℕ) (a : ℕ), a ≤ M.foldl max a := by
      intro M
      induction M with
      | nil => intro a; exact le_rfl
      | cons z zs ihz =>
        intro a
        exact le_trans (le_max_left a z) (ihz (max a z))
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [List.foldl_cons]
      exact le_trans (le_max_right init x) (hinit ys (max init x))
    · simp only [List.foldl_cons]
      exact ih hx

theorem mem_wordRuns_le_maxARun {a : A} {w : List A} {r : ℕ} (hr : r ∈ (wordRuns a w).1) :
    r ≤ maxARun a w := by
  rw [maxARun_eq_wordRuns_foldl]
  exact mem_le_foldl_max hr

theorem nonACount_buildWordFromRuns (a : A) (rs : List ℕ) (bs : List A)
    (hlen : rs.length = bs.length + 1) (hbs : ∀ b ∈ bs, b ≠ a) :
    nonACount a (buildWordFromRuns a rs bs) = bs.length := by
  rw [← wordRuns_snd_length a, wordRuns_buildWordFromRuns a rs bs hlen hbs]

end WordRuns

section HeightBound

variable {A : Type*} [DecidableEq A]

/-- Height bound `H = max 1 (sup_{w ∈ X} maxARun a w)`. -/
noncomputable def heightBound (a : A) (X : Set (List A)) : ℕ :=
  max 1 (sSup (insert 0 ((maxARun a) '' X)))

/-- Computable finite-list height bound `max 1 (max_{w ∈ D} maxARun a w)`. -/
def finHeightBound (a : A) (D : List (List A)) : ℕ :=
  D.foldl (fun acc w => max acc (maxARun a w)) 1

theorem one_le_heightBound (a : A) (X : Set (List A)) : 1 ≤ heightBound a X :=
  le_max_left 1 _

theorem one_le_finHeightBound (a : A) (D : List (List A)) : 1 ≤ finHeightBound a D := by
  have h : ∀ (L : List (List A)) (init : ℕ),
      init ≤ L.foldl (fun acc w => max acc (maxARun a w)) init := by
    intro L
    induction L with
    | nil => intro init; exact le_rfl
    | cons w ws ih =>
      intro init
      exact le_trans (le_max_left init _) (ih _)
  exact h D 1

theorem maxARun_le_heightBound {a : A} {X : Set (List A)} (hX : X.Finite)
    {w : List A} (hw : w ∈ X) : maxARun a w ≤ heightBound a X := by
  have hbdd : BddAbove (insert 0 ((maxARun a) '' X)) :=
    ((hX.image (maxARun a)).insert 0).bddAbove
  have hmem : maxARun a w ∈ insert 0 ((maxARun a) '' X) :=
    Set.mem_insert_of_mem 0 ⟨w, hw, rfl⟩
  exact le_trans (le_csSup hbdd hmem) (le_max_right 1 _)

theorem maxARun_le_finHeightBound {a : A} {D : List (List A)} {w : List A} (hw : w ∈ D) :
    maxARun a w ≤ finHeightBound a D := by
  have h : ∀ (L : List (List A)) (init : ℕ), w ∈ L →
      maxARun a w ≤ L.foldl (fun acc x => max acc (maxARun a x)) init := by
    intro L
    induction L with
    | nil => intro _ hmem; simp at hmem
    | cons x xs ih =>
      intro init hmem
      simp only [List.mem_cons] at hmem
      simp only [List.foldl_cons]
      rcases hmem with rfl | hmem
      · have hmono : ∀ (M : List (List A)) (k : ℕ),
            k ≤ M.foldl (fun acc y => max acc (maxARun a y)) k := by
          intro M
          induction M with
          | nil => intro k; exact le_rfl
          | cons y ys ihy =>
            intro k
            exact le_trans (le_max_left k _) (ihy _)
        exact le_trans (le_max_right init _) (hmono xs _)
      · exact ih _ hmem
  exact h D 1 hw

theorem heightBound_mono {a : A} {X Y : Set (List A)} (hXY : X ⊆ Y) (hY : Y.Finite) :
    heightBound a X ≤ heightBound a Y := by
  refine max_le (one_le_heightBound a Y) (le_trans ?_ (le_max_right 1 _))
  refine csSup_le_csSup ((hY.image (maxARun a)).insert 0).bddAbove ⟨0, Set.mem_insert 0 _⟩ ?_
  intro n hn
  rcases hn with rfl | ⟨w, hw, rfl⟩
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 ⟨w, hXY hw, rfl⟩

@[simp]
theorem heightBound_empty (a : A) : heightBound a (∅ : Set (List A)) = 1 := by
  simp [heightBound]

theorem heightBound_eq_finHeightBound (a : A) (D : List (List A)) :
    heightBound a {w | w ∈ D} = finHeightBound a D := by
  have hDfin : ({w | w ∈ D} : Set (List A)).Finite := List.finite_toSet D
  apply le_antisymm
  · refine max_le (one_le_finHeightBound a D) ?_
    refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro n (rfl | ⟨w, hw, rfl⟩)
    · exact Nat.zero_le _
    · exact maxARun_le_finHeightBound hw
  · have hfold : ∀ (L : List (List A)) (init m : ℕ),
        init ≤ m → (∀ w ∈ L, maxARun a w ≤ m) →
        L.foldl (fun acc w => max acc (maxARun a w)) init ≤ m := by
      intro L
      induction L with
      | nil => intro init m hinit _; exact hinit
      | cons w ws ih =>
        intro init m hinit hL
        simp only [List.foldl_cons]
        exact ih (max init (maxARun a w)) m (max_le hinit (hL w (by simp)))
          (fun x hx => hL x (by simp [hx]))
    exact hfold D 1 (heightBound a {w | w ∈ D}) (one_le_heightBound a _)
      (fun w hw => maxARun_le_heightBound hDfin hw)

@[simp]
theorem heightBound_reverse (a : A) (X : Set (List A)) :
    heightBound a (List.reverse '' X) = heightBound a X := by
  have himg : (maxARun a) '' (List.reverse '' X) = (maxARun a) '' X := by
    ext n
    simp only [Set.mem_image, exists_exists_and_eq_and, maxARun_reverse]
  simp [heightBound, himg]

end HeightBound

section CapCompletion

/-- `X` admits a finite maximal code completion over `A` in which every word has at most `k`
non-`a` letters. -/
def HasCapCompletion {A : Type*} [DecidableEq A] (a : A) (k : ℕ) (X : Set (List A)) : Prop :=
  ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ X ⊆ C ∧ ∀ w ∈ C, nonACount a w ≤ k

/-- `X` admits a finite maximal code completion of cap `k` and pure `a`-order `n`. -/
def HasCapCompletionOrder {A : Type*} [DecidableEq A] (a : A) (k n : ℕ)
    (X : Set (List A)) : Prop :=
  ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ X ⊆ C ∧
    (∀ w ∈ C, nonACount a w ≤ k) ∧ List.replicate n a ∈ C

theorem hasCapCompletion_iff_exists_order {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (k : ℕ) (X : Set (List A)) :
    HasCapCompletion a k X ↔ ∃ n : ℕ, 1 ≤ n ∧ HasCapCompletionOrder a k n X := by
  constructor
  · rintro ⟨C, hfin, hmax, hsub, hcap⟩
    obtain ⟨n, ⟨hn1, hnC⟩, _⟩ := exists_unique_pure_power hmax hfin a
    exact ⟨n, hn1, C, hfin, hmax, hsub, hcap, hnC⟩
  · rintro ⟨n, _, C, hfin, hmax, hsub, hcap, _⟩
    exact ⟨C, hfin, hmax, hsub, hcap⟩

theorem hasCapCompletion_mono_cap {A : Type*} [DecidableEq A] {a : A} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {X : Set (List A)} (h : HasCapCompletion a k₁ X) :
    HasCapCompletion a k₂ X := by
  rcases h with ⟨C, hfin, hmax, hsub, hcap⟩
  exact ⟨C, hfin, hmax, hsub, fun w hw => le_trans (hcap w hw) hk⟩

theorem hasCapCompletionOrder_mono_cap {A : Type*} [DecidableEq A] {a : A} {k₁ k₂ n : ℕ}
    (hk : k₁ ≤ k₂) {X : Set (List A)} (h : HasCapCompletionOrder a k₁ n X) :
    HasCapCompletionOrder a k₂ n X := by
  rcases h with ⟨C, hfin, hmax, hsub, hcap, hn⟩
  exact ⟨C, hfin, hmax, hsub, fun w hw => le_trans (hcap w hw) hk, hn⟩

theorem hasCapCompletion_mono_subset {A : Type*} [DecidableEq A] {a : A} {k : ℕ}
    {X Y : Set (List A)} (hXY : X ⊆ Y) (h : HasCapCompletion a k Y) :
    HasCapCompletion a k X := by
  rcases h with ⟨C, hfin, hmax, hsub, hcap⟩
  exact ⟨C, hfin, hmax, hXY.trans hsub, hcap⟩

theorem hasCapCompletionOrder_mono_subset {A : Type*} [DecidableEq A] {a : A} {k n : ℕ}
    {X Y : Set (List A)} (hXY : X ⊆ Y) (h : HasCapCompletionOrder a k n Y) :
    HasCapCompletionOrder a k n X := by
  rcases h with ⟨C, hfin, hmax, hsub, hcap, hn⟩
  exact ⟨C, hfin, hmax, hXY.trans hsub, hcap, hn⟩

private theorem image_reverse_image_reverse {A : Type*} (C : Set (List A)) :
    List.reverse '' (List.reverse '' C) = C := by
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · intro hw
    exact ⟨w.reverse, ⟨w, hw, rfl⟩, List.reverse_reverse w⟩

theorem isCode_reverse_general {A : Type*} {C : Set (List A)} :
    IsCode (List.reverse '' C) ↔ IsCode C := by
  constructor
  · intro h
    rw [← image_reverse_image_reverse C]
    exact isCode_reverse h
  · exact isCode_reverse

theorem isMaximalCode_reverse_general {A : Type*} {C : Set (List A)} :
    IsMaximalCode (List.reverse '' C) ↔ IsMaximalCode C := by
  constructor
  · intro h
    rw [← image_reverse_image_reverse C]
    exact isMaximalCode_reverse h
  · exact isMaximalCode_reverse

theorem hasCapCompletionOrder_reverse {A : Type*} [DecidableEq A]
    (a : A) (k n : ℕ) (X : Set (List A)) :
    HasCapCompletionOrder a k n (List.reverse '' X) ↔ HasCapCompletionOrder a k n X := by
  have hf : ∀ (Y : Set (List A)),
      HasCapCompletionOrder a k n Y → HasCapCompletionOrder a k n (List.reverse '' Y) := by
    rintro Y ⟨C, hfin, hmax, hsub, hcap, hn⟩
    refine ⟨List.reverse '' C, hfin.image List.reverse, isMaximalCode_reverse hmax,
      Set.image_mono hsub, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [nonACount_reverse]
      exact hcap w hw
    · exact ⟨List.replicate n a, hn, by simp⟩
  constructor
  · intro h
    rw [← image_reverse_image_reverse X]
    exact hf (List.reverse '' X) h
  · exact hf X

theorem hasCapCompletion_reverse {A : Type*} [DecidableEq A]
    (a : A) (k : ℕ) (X : Set (List A)) :
    HasCapCompletion a k (List.reverse '' X) ↔ HasCapCompletion a k X := by
  have hf : ∀ (Y : Set (List A)),
      HasCapCompletion a k Y → HasCapCompletion a k (List.reverse '' Y) := by
    rintro Y ⟨C, hfin, hmax, hsub, hcap⟩
    refine ⟨List.reverse '' C, hfin.image List.reverse, isMaximalCode_reverse hmax,
      Set.image_mono hsub, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [nonACount_reverse]
    exact hcap w hw
  constructor
  · intro h
    rw [← image_reverse_image_reverse X]
    exact hf (List.reverse '' X) h
  · exact hf X

end CapCompletion

section ReutenauerCertification

/-- Direct Reutenauer converse certification: if `P, Q` are finite sets containing `[]` and
`F = 1 + P * (α - 1) * Q` has coefficients in `{0, 1}`, then `{w | F.coeff w = 1}` is a
finite maximal code with characteristic series `F`. -/
theorem char_maximalCode_of_factorization {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Finset (List A)) (hP0 : [] ∈ P) (hQ0 : [] ∈ Q)
    (h01 : ∀ w,
      (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))).coeff w = 0 ∨
      (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))).coeff w = 1) :
    let F : FPS A ℤ :=
      1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))
    let C : Set (List A) := {w | F.coeff w = 1}
    C.Finite ∧ IsMaximalCode C ∧ (FPS.char C : FPS A ℤ) = F := by
  intro F C
  have hF0 : F.coeff [] = 0 := by
    have hPnil : (FPS.char (P : Set (List A)) : FPS A ℤ).coeff [] = 1 :=
      FPS.char_coeff_mem (Finset.mem_coe.mpr hP0)
    have hQnil : (FPS.char (Q : Set (List A)) : FPS A ℤ).coeff [] = 1 :=
      FPS.char_coeff_mem (Finset.mem_coe.mpr hQ0)
    change (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
      FPS.char (Q : Set (List A))).coeff [] = 0
    simp [hPnil, hQnil]
  have hC0 : ([] : List A) ∉ C := by
    change F.coeff [] ≠ 1
    rw [hF0]
    decide
  have hchar : (FPS.char C : FPS A ℤ) = F := by
    ext w
    by_cases hw : w ∈ C
    · have hFw : F.coeff w = 1 := hw
      rw [FPS.char_coeff_mem (R := ℤ) hw, hFw]
    · have hne : F.coeff w ≠ 1 := hw
      have h0 : F.coeff w = 0 := (h01 w).resolve_right hne
      rw [FPS.char_coeff_not_mem (R := ℤ) hw, h0]
  have heq_ws : wsSub (wsChar C : WordSeries A ℤ) wsOne =
      wsMul (wsChar (P : Set (List A)))
        (wsMul (wsSub (wsAlpha A) wsOne) (wsChar (Q : Set (List A)))) := by
    have heq_fps : (FPS.char C : FPS A ℤ) - 1 =
        (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
          FPS.char (Q : Set (List A)) := by
      rw [hchar]
      dsimp [F]
      exact add_sub_cancel_left _ _
    have hcoeff := congrArg FPS.coeff heq_fps
    change wsSub (wsChar C) wsOne =
      wsMul (wsMul (wsChar (P : Set (List A))) (wsSub (wsAlpha A) wsOne))
        (wsChar (Q : Set (List A))) at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  have hPfin : (wsSupport (wsChar (P : Set (List A)) : WordSeries A ℤ)).Finite := by
    rw [wsSupport_wsChar]
    exact P.finite_toSet
  have hQfin : (wsSupport (wsChar (Q : Set (List A)) : WordSeries A ℤ)).Finite := by
    rw [wsSupport_wsChar]
    exact Q.finite_toSet
  obtain ⟨hCfin, hCmax, _⟩ := reutenauer_converse_char hC0 hPfin hQfin heq_ws
  exact ⟨hCfin, hCmax, hchar⟩

/-- Direct Reutenauer completion witness theorem for `HasCapCompletionOrder`. -/
theorem char_completion_of_factorization {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (k n : ℕ) (X : Set (List A))
    (P Q : Finset (List A)) (hP0 : [] ∈ P) (hQ0 : [] ∈ Q)
    (h01 : ∀ w,
      (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))).coeff w = 0 ∨
      (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))).coeff w = 1)
    (hX : ∀ w ∈ X,
      (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))).coeff w = 1)
    (hcap : ∀ w,
      (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))).coeff w = 1 → nonACount a w ≤ k)
    (hn :
      (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Q : Set (List A))).coeff (List.replicate n a) = 1) :
    HasCapCompletionOrder a k n X := by
  let C : Set (List A) :=
    {w | (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
      FPS.char (Q : Set (List A))).coeff w = 1}
  obtain ⟨hCfin, hCmax, _⟩ := char_maximalCode_of_factorization P Q hP0 hQ0 h01
  exact ⟨C, hCfin, hCmax, hX, hcap, hn⟩

end ReutenauerCertification

section UnaryAlphabet

private theorem flatten_replicate_replicate {A : Type*} (n m : ℕ) (a : A) :
    (List.replicate n (List.replicate m a)).flatten = List.replicate (n * m) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, add_comm, List.replicate_add]

private theorem eq_replicate_of_subsingleton {A : Type*} [Subsingleton A] (a : A) (w : List A) :
    w = List.replicate w.length a :=
  List.eq_replicate_iff.mpr ⟨rfl, fun c _ => Subsingleton.elim c a⟩

private theorem isMaximalCode_singleton_replicate_of_subsingleton {A : Type*} [Subsingleton A]
    (a : A) {n : ℕ} (hn : 1 ≤ n) :
    IsMaximalCode ({List.replicate n a} : Set (List A)) := by
  have hne : List.replicate n a ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  refine ⟨isCode_singleton hne, ?_⟩
  intro C' hC' hsub
  apply Set.Subset.antisymm _ hsub
  intro w hw
  have hw_ne : w ≠ [] := hC'.ne_nil hw
  have hw_len : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
  have hw_rep : w = List.replicate w.length a := eq_replicate_of_subsingleton a w
  have hn_mem : List.replicate n a ∈ C' := hsub (Set.mem_singleton _)
  let L₁ : List (List A) := List.replicate n (List.replicate w.length a)
  let L₂ : List (List A) := List.replicate w.length (List.replicate n a)
  have hL₁ : ∀ x ∈ L₁, x ∈ C' := fun x hx => by
    rw [(List.mem_replicate.mp hx).2, ← hw_rep]
    exact hw
  have hL₂ : ∀ x ∈ L₂, x ∈ C' := fun x hx => by
    rw [(List.mem_replicate.mp hx).2]
    exact hn_mem
  have hflat : L₁.flatten = L₂.flatten := by
    dsimp [L₁, L₂]
    rw [flatten_replicate_replicate, flatten_replicate_replicate, mul_comm]
  have hlen := congrArg List.length (hC'.unique hL₁ hL₂ hflat)
  simp only [L₁, L₂, List.length_replicate] at hlen
  rw [hw_rep, ← hlen]
  exact Set.mem_singleton _

theorem subsingleton_alpha_cap_order_iff {A : Type*} [Fintype A] [DecidableEq A] [Subsingleton A]
    (a : A) (k n : ℕ) (X : Set (List A)) :
    HasCapCompletionOrder a k n X ↔ 1 ≤ n ∧ (X = ∅ ∨ X = {List.replicate n a}) := by
  constructor
  · rintro ⟨C, hfin, hmax, hXC, _, hnC⟩
    have hn1 : 1 ≤ n := by
      have hne : List.replicate n a ≠ [] := hmax.isCode.ne_nil hnC
      have hlen := List.length_pos_iff.mpr hne
      simp only [List.length_replicate] at hlen
      omega
    refine ⟨hn1, ?_⟩
    obtain ⟨m, ⟨hm1, hmC⟩, hm_uniq⟩ := exists_unique_pure_power hmax hfin a
    have hmn : n = m := hm_uniq n ⟨hn1, hnC⟩
    subst hmn
    have hCsub : C ⊆ {List.replicate n a} := by
      intro w hw
      have hw_ne : w ≠ [] := hmax.isCode.ne_nil hw
      have hw_len : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
      have hw_rep : w = List.replicate w.length a := eq_replicate_of_subsingleton a w
      have hwm : List.replicate w.length a ∈ C := by rwa [← hw_rep]
      have hlen_eq : w.length = n := hm_uniq w.length ⟨hw_len, hwm⟩
      rw [hw_rep, hlen_eq]
      exact Set.mem_singleton _
    exact Set.subset_singleton_iff_eq.mp (hXC.trans hCsub)
  · rintro ⟨hn1, hX⟩
    refine ⟨{List.replicate n a}, Set.finite_singleton _,
      isMaximalCode_singleton_replicate_of_subsingleton a hn1, ?_, ?_, Set.mem_singleton _⟩
    · rcases hX with rfl | rfl
      · exact Set.empty_subset _
      · exact Set.Subset.rfl
    · intro w hw
      rw [Set.mem_singleton_iff] at hw
      rw [hw, nonACount_replicate_self]
      exact Nat.zero_le k

theorem subsingleton_alpha_cap_iff {A : Type*} [Fintype A] [DecidableEq A] [Subsingleton A]
    (a : A) (k : ℕ) (X : Set (List A)) :
    HasCapCompletion a k X ↔ X = ∅ ∨ ∃ n ≥ 1, X = {List.replicate n a} := by
  rw [hasCapCompletion_iff_exists_order]
  constructor
  · rintro ⟨n, hn1, hord⟩
    rcases (subsingleton_alpha_cap_order_iff a k n X).mp hord with ⟨_, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨n, hn1, rfl⟩
  · rintro (rfl | ⟨n, hn1, rfl⟩)
    · exact ⟨1, le_rfl, (subsingleton_alpha_cap_order_iff a k 1 ∅).mpr ⟨le_rfl, Or.inl rfl⟩⟩
    · exact ⟨n, hn1, (subsingleton_alpha_cap_order_iff a k n _).mpr ⟨hn1, Or.inr rfl⟩⟩

end UnaryAlphabet

section ComputableWitnessChecker

/-- Lexicographic comparison on lists from a letter comparator `cmpA`. -/
def listCmp {A : Type*} (cmpA : A → A → Ordering) : List A → List A → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match cmpA x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => listCmp cmpA xs ys

private theorem listCmp_eq {A : Type*} {cmpA : A → A → Ordering}
    (heq : ∀ x y, cmpA x y = .eq → x = y) :
    ∀ u v : List A, listCmp cmpA u v = .eq → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons _ _ => simp [listCmp] at hv
  | cons x xs ih =>
    intro v hv
    cases v with
    | nil => simp [listCmp] at hv
    | cons y ys =>
      simp only [listCmp] at hv
      cases hxy : cmpA x y with
      | lt => rw [hxy] at hv; simp at hv
      | gt => rw [hxy] at hv; simp at hv
      | eq =>
        rw [hxy] at hv
        rw [heq x y hxy, ih ys hv]

private theorem listCmp_refl {A : Type*} {cmpA : A → A → Ordering}
    (hrefl : ∀ x, cmpA x x = .eq) (u : List A) : listCmp cmpA u u = .eq := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [listCmp, hrefl x, ih]

private theorem listCmp_lt_trans {A : Type*} {cmpA : A → A → Ordering}
    (heq : ∀ x y, cmpA x y = .eq → x = y)
    (hrefl : ∀ x, cmpA x x = .eq)
    (hlt_trans : ∀ x y z, cmpA x y = .lt → cmpA y z = .lt → cmpA x z = .lt) :
    ∀ u v w : List A, listCmp cmpA u v = .lt → listCmp cmpA v w = .lt → listCmp cmpA u w = .lt := by
  intro u
  induction u with
  | nil =>
    intro v w huv hvw
    cases v with
    | nil => simp [listCmp] at huv
    | cons _ _ =>
      cases w with
      | nil => simp [listCmp] at hvw
      | cons _ _ => rfl
  | cons x xs ih =>
    intro v w huv hvw
    cases v with
    | nil => simp [listCmp] at huv
    | cons y ys =>
      cases w with
      | nil => simp [listCmp] at hvw
      | cons z zs =>
        simp only [listCmp] at huv hvw ⊢
        cases hxy : cmpA x y <;> rw [hxy] at huv
        · cases hyz : cmpA y z <;> rw [hyz] at hvw
          · rw [hlt_trans x y z hxy hyz]
          · rw [heq y z hyz] at hxy; rw [hxy]
          · simp at hvw
        · cases hyz : cmpA y z <;> rw [hyz] at hvw
          · rw [heq x y hxy, hyz]
          · rw [heq x y hxy, heq y z hyz, hrefl z]
            exact ih ys zs huv hvw
          · simp at hvw
        · simp at huv

/-- Evaluates a sparse word polynomial `List (List A × ℤ)` at a word `w`. -/
def evalSparse {A : Type*} [DecidableEq A] (t : List (List A × ℤ)) (w : List A) : ℤ :=
  match t with
  | [] => 0
  | (u, c) :: rest => (if u = w then c else 0) + evalSparse rest w

@[simp]
theorem evalSparse_nil {A : Type*} [DecidableEq A] (w : List A) :
    evalSparse ([] : List (List A × ℤ)) w = 0 := rfl

@[simp]
theorem evalSparse_cons {A : Type*} [DecidableEq A] (u : List A) (c : ℤ)
    (t : List (List A × ℤ)) (w : List A) :
    evalSparse ((u, c) :: t) w = (if u = w then c else 0) + evalSparse t w := rfl

theorem evalSparse_append {A : Type*} [DecidableEq A] (t₁ t₂ : List (List A × ℤ)) (w : List A) :
    evalSparse (t₁ ++ t₂) w = evalSparse t₁ w + evalSparse t₂ w := by
  induction t₁ with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    simp only [List.cons_append, evalSparse_cons, ih, add_assoc]

/-- Interprets a sparse polynomial as an `FPS A ℤ`. -/
noncomputable def sparseToFPS {A : Type*} [DecidableEq A] (t : List (List A × ℤ)) : FPS A ℤ :=
  ⟨evalSparse t⟩

@[simp]
theorem sparseToFPS_coeff {A : Type*} [DecidableEq A] (t : List (List A × ℤ)) (w : List A) :
    (sparseToFPS t).coeff w = evalSparse t w := rfl

@[simp]
theorem sparseToFPS_nil {A : Type*} [DecidableEq A] :
    (sparseToFPS ([] : List (List A × ℤ))) = 0 := by
  ext w; simp

theorem sparseToFPS_cons {A : Type*} [DecidableEq A] (u : List A) (c : ℤ)
    (t : List (List A × ℤ)) :
    sparseToFPS ((u, c) :: t) = FPS.single u c + sparseToFPS t := by
  ext w
  classical
  by_cases h : w = u
  · subst h; simp
  · simp [h, Ne.symm h]

theorem sparseToFPS_append {A : Type*} [DecidableEq A] (t₁ t₂ : List (List A × ℤ)) :
    sparseToFPS (t₁ ++ t₂) = sparseToFPS t₁ + sparseToFPS t₂ := by
  ext w
  simp [evalSparse_append]

/-- Sparse polynomial multiplication on lists. -/
def sparseMul {A : Type*} (t₁ t₂ : List (List A × ℤ)) : List (List A × ℤ) :=
  t₁.flatMap (fun p => t₂.map (fun q => (p.1 ++ q.1, p.2 * q.2)))

theorem sparseToFPS_mul {A : Type*} [DecidableEq A] (t₁ t₂ : List (List A × ℤ)) :
    sparseToFPS (sparseMul t₁ t₂) = sparseToFPS t₁ * sparseToFPS t₂ := by
  have hrow : ∀ (u : List A) (c : ℤ) (l : List (List A × ℤ)),
      sparseToFPS (l.map (fun q => (u ++ q.1, c * q.2))) = FPS.single u c * sparseToFPS l := by
    intro u c l
    induction l with
    | nil => simp
    | cons q qs ih =>
      rcases q with ⟨v, d⟩
      simp only [List.map_cons, sparseToFPS_cons, ih, mul_add, FPS.single_mul_single]
  induction t₁ with
  | nil => simp [sparseMul]
  | cons p ps ih =>
    rcases p with ⟨u, c⟩
    simp only [sparseMul, List.flatMap_cons, sparseToFPS_append, hrow, sparseToFPS_cons, add_mul]
    rw [← ih]
    rfl

/-- Helper for `mergeCombine`, structurally recursive on the second list. -/
def mergeCombineGo {K : Type*} (cmp : K → K → Ordering)
    (recCombine : List (K × ℤ) → List (K × ℤ)) (kx : K) (cx : ℤ) :
    List (K × ℤ) → List (K × ℤ)
  | [] => (kx, cx) :: recCombine []
  | (ky, cy) :: ys =>
    match cmp kx ky with
    | .lt => (kx, cx) :: recCombine ((ky, cy) :: ys)
    | .gt => (ky, cy) :: mergeCombineGo cmp recCombine kx cx ys
    | .eq =>
      let c := cx + cy
      if c = 0 then recCombine ys
      else (kx, c) :: recCombine ys

/-- Structurally recursive merge of two sparse polynomials combining equal keys and dropping zeros. -/
def mergeCombine {K : Type*} (cmp : K → K → Ordering) :
    List (K × ℤ) → List (K × ℤ) → List (K × ℤ)
  | [], ys => ys
  | (kx, cx) :: xs, ys => mergeCombineGo cmp (mergeCombine cmp xs) kx cx ys

private theorem evalSparse_mergeCombine_aux {A : Type*} [DecidableEq A]
    {cmp : List A → List A → Ordering} (heq : ∀ u v, cmp u v = .eq → u = v) :
    ∀ xs ys : List (List A × ℤ), ∀ w : List A,
      evalSparse (mergeCombine cmp xs ys) w = evalSparse xs w + evalSparse ys w := by
  intro xs
  induction xs with
  | nil =>
    intro ys w
    simp [mergeCombine]
  | cons p xs ih =>
    rcases p with ⟨kx, cx⟩
    intro ys w
    simp only [mergeCombine]
    induction ys with
    | nil =>
      simp only [mergeCombineGo, evalSparse_cons, ih [], evalSparse_nil, add_zero]
    | cons q ys ihy =>
      rcases q with ⟨ky, cy⟩
      simp only [mergeCombineGo]
      cases hcmp : cmp kx ky
      · simp only [evalSparse_cons, ih ((ky, cy) :: ys)]
        ring
      · have hxy : kx = ky := heq kx ky hcmp
        subst hxy
        by_cases hc : cx + cy = 0
        · simp only [hc, ↓reduceIte, evalSparse_cons, ih ys]
          split_ifs <;> omega
        · simp only [hc, ↓reduceIte, evalSparse_cons, ih ys]
          split_ifs <;> omega
      · simp only [evalSparse_cons, ihy]
        ring

/-- One pass of pairwise `mergeCombine`. -/
def mergeCombinePairs {K : Type*} (cmp : K → K → Ordering) :
    List (List (K × ℤ)) → List (List (K × ℤ))
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeCombine cmp a b :: mergeCombinePairs cmp rest

private theorem evalSparse_mergeCombinePairs_flatten {A : Type*} [DecidableEq A]
    {cmp : List A → List A → Ordering} (heq : ∀ u v, cmp u v = .eq → u = v)
    (xss : List (List (List A × ℤ))) (w : List A) :
    evalSparse (mergeCombinePairs cmp xss).flatten w = evalSparse xss.flatten w := by
  match xss with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [mergeCombinePairs, List.flatten_cons, evalSparse_append,
      evalSparse_mergeCombine_aux heq, evalSparse_mergeCombinePairs_flatten heq rest, add_assoc]

/-- Fuel-bounded structurally recursive bottom-up merge-combine sort. -/
def mergeCombineAll {K : Type*} (cmp : K → K → Ordering) :
    ℕ → List (List (K × ℤ)) → List (K × ℤ)
  | _, [] => []
  | _, [a] => a
  | 0, xss => xss.flatten
  | fuel + 1, xss => mergeCombineAll cmp fuel (mergeCombinePairs cmp xss)

private theorem evalSparse_mergeCombineAll {A : Type*} [DecidableEq A]
    {cmp : List A → List A → Ordering} (heq : ∀ u v, cmp u v = .eq → u = v)
    (fuel : ℕ) (xss : List (List (List A × ℤ))) (w : List A) :
    evalSparse (mergeCombineAll cmp fuel xss) w = evalSparse xss.flatten w := by
  induction fuel generalizing xss with
  | zero =>
    cases xss with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [mergeCombineAll]
      | cons b rest' => rfl
  | succ fuel ih =>
    cases xss with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [mergeCombineAll]
      | cons b rest' =>
        simp only [mergeCombineAll]
        rw [ih (mergeCombinePairs cmp (a :: b :: rest')),
          evalSparse_mergeCombinePairs_flatten heq]

/-- Sort and combine duplicate keys in a sparse polynomial. -/
def sortCombine {K : Type*} (cmp : K → K → Ordering) (xs : List (K × ℤ)) : List (K × ℤ) :=
  mergeCombineAll cmp xs.length (xs.map (fun x => [x]))

theorem evalSparse_sortCombine {A : Type*} [DecidableEq A] {cmp : List A → List A → Ordering}
    (heq : ∀ u v, cmp u v = .eq → u = v) (xs : List (List A × ℤ)) (w : List A) :
    evalSparse (sortCombine cmp xs) w = evalSparse xs w := by
  have hflat : (xs.map (fun x => [x])).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [sortCombine, evalSparse_mergeCombineAll heq, hflat]

/-- Helper for `mergeDedup`, structurally recursive on the second list. -/
def mergeDedupGo {K : Type*} (cmp : K → K → Ordering)
    (recDedup : List K → List K) (x : K) : List K → List K
  | [] => x :: recDedup []
  | y :: ys =>
    match cmp x y with
    | .lt => x :: recDedup (y :: ys)
    | .gt => y :: mergeDedupGo cmp recDedup x ys
    | .eq => x :: recDedup ys

/-- Structurally recursive merge-dedup of keys. -/
def mergeDedup {K : Type*} (cmp : K → K → Ordering) : List K → List K → List K
  | [], ys => ys
  | x :: xs, ys => mergeDedupGo cmp (mergeDedup cmp xs) x ys

private theorem mem_mergeDedup {K : Type*} {cmp : K → K → Ordering}
    (heq : ∀ u v, cmp u v = .eq → u = v) (xs ys : List K) (k : K) :
    k ∈ mergeDedup cmp xs ys ↔ k ∈ xs ∨ k ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeDedup]
  | cons x xs ih =>
    simp only [mergeDedup]
    induction ys with
    | nil => simp [mergeDedupGo, ih []]
    | cons y ys ihy =>
      simp only [mergeDedupGo]
      cases hcmp : cmp x y
      · simp only [List.mem_cons, ih (y :: ys)]
        tauto
      · have hxy : x = y := heq x y hcmp
        subst hxy
        simp only [List.mem_cons, ih ys]
        tauto
      · simp only [List.mem_cons, ihy]
        tauto

/-- One pass of pairwise `mergeDedup`. -/
def mergeDedupPairs {K : Type*} (cmp : K → K → Ordering) : List (List K) → List (List K)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeDedup cmp a b :: mergeDedupPairs cmp rest

private theorem mem_mergeDedupPairs_flatten {K : Type*} {cmp : K → K → Ordering}
    (heq : ∀ u v, cmp u v = .eq → u = v) (xss : List (List K)) (k : K) :
    k ∈ (mergeDedupPairs cmp xss).flatten ↔ k ∈ xss.flatten := by
  match xss with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [mergeDedupPairs, List.flatten_cons, List.mem_append, mem_mergeDedup heq,
      mem_mergeDedupPairs_flatten heq rest, or_assoc]

/-- Fuel-bounded structurally recursive bottom-up merge-dedup sort. -/
def mergeDedupAll {K : Type*} (cmp : K → K → Ordering) : ℕ → List (List K) → List K
  | _, [] => []
  | _, [a] => a
  | 0, xss => xss.flatten
  | fuel + 1, xss => mergeDedupAll cmp fuel (mergeDedupPairs cmp xss)

private theorem mem_mergeDedupAll {K : Type*} {cmp : K → K → Ordering}
    (heq : ∀ u v, cmp u v = .eq → u = v) (fuel : ℕ) (xss : List (List K)) (k : K) :
    k ∈ mergeDedupAll cmp fuel xss ↔ k ∈ xss.flatten := by
  induction fuel generalizing xss with
  | zero =>
    cases xss with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [mergeDedupAll]
      | cons b rest' => rfl
  | succ fuel ih =>
    cases xss with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [mergeDedupAll]
      | cons b rest' =>
        simp only [mergeDedupAll]
        rw [ih (mergeDedupPairs cmp (a :: b :: rest')), mem_mergeDedupPairs_flatten heq]

/-- Sort and deduplicate a list of keys. -/
def sortDedup {K : Type*} (cmp : K → K → Ordering) (xs : List K) : List K :=
  mergeDedupAll cmp xs.length (xs.map (fun x => [x]))

theorem mem_sortDedup {K : Type*} {cmp : K → K → Ordering}
    (heq : ∀ u v, cmp u v = .eq → u = v) (xs : List K) (k : K) :
    k ∈ sortDedup cmp xs ↔ k ∈ xs := by
  have hflat : (xs.map (fun x => [x])).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [sortDedup, mem_mergeDedupAll heq, hflat]

/-- Linear `Bool` check that consecutive elements satisfy `cmp x y == .lt`. -/
def isStrictSorted {K : Type*} (cmp : K → K → Ordering) : List K → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (cmp x y == .lt) && isStrictSorted cmp (y :: rest)

private theorem pairwise_of_isStrictSorted {K : Type*} {cmp : K → K → Ordering}
    (htrans : ∀ x y z, cmp x y = .lt → cmp y z = .lt → cmp x z = .lt)
    {xs : List K} (h : isStrictSorted cmp xs = true) :
    xs.Pairwise (fun x y => cmp x y = .lt) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases xs with
    | nil => exact List.pairwise_singleton _ _
    | cons y rest =>
      simp only [isStrictSorted, Bool.and_eq_true, beq_iff_eq] at h
      have htail := ih h.2
      refine List.Pairwise.cons (fun z hz => ?_) htail
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1
      · exact htrans x y z h.1 (List.rel_of_pairwise_cons htail hz)

private theorem nodup_of_isStrictSorted {K : Type*} {cmp : K → K → Ordering}
    (hrefl : ∀ x, cmp x x = .eq)
    (htrans : ∀ x y z, cmp x y = .lt → cmp y z = .lt → cmp x z = .lt)
    {xs : List K} (h : isStrictSorted cmp xs = true) :
    xs.Nodup := by
  refine (pairwise_of_isStrictSorted htrans h).imp ?_
  intro x y hlt heq
  subst heq
  have h0 := hrefl x
  rw [h0] at hlt
  cases hlt

private theorem evalSparse_eq_zero_of_not_mem {A : Type*} [DecidableEq A]
    {t : List (List A × ℤ)} {w : List A} (hnot : w ∉ t.map Prod.fst) :
    evalSparse t w = 0 := by
  induction t with
  | nil => rfl
  | cons p ts ih =>
    rcases p with ⟨u, c⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [evalSparse_cons, ite_eq_right (Ne.symm hnot.1), zero_add]
    exact ih hnot.2

private theorem evalSparse_eq_of_mem_nodup {A : Type*} [DecidableEq A]
    {t : List (List A × ℤ)} (hnodup : (t.map Prod.fst).Nodup)
    {w : List A} {c : ℤ} (hm : (w, c) ∈ t) :
    evalSparse t w = c := by
  induction t with
  | nil => simp at hm
  | cons p ts ih =>
    rcases p with ⟨u, d⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.mem_cons] at hm
    rcases hm with h | hm
    · cases h
      have hnot : w ∉ ts.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨q, hq, hqw⟩
        exact hnodup.1 ⟨q, hq, hqw⟩
      simp [evalSparse_eq_zero_of_not_mem hnot]
    · have hu : u ≠ w := by
        intro heq
        apply hnodup.1
        exact ⟨(w, c), hm, heq.symm⟩
      simp [ite_eq_right hu, ih hnodup.2 hm]

private theorem sparseToFPS_map_one_eq_char {A : Type*} [DecidableEq A]
    {L : List (List A)} (hnodup : L.Nodup) :
    sparseToFPS (L.map (fun w => (w, (1 : ℤ)))) =
      FPS.char ({w | w ∈ L} : Set (List A)) := by
  ext w
  rw [sparseToFPS_coeff]
  have hmap_nodup : ((L.map (fun w => (w, (1 : ℤ)))).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hnodup
  by_cases hw : w ∈ L
  · have hm : (w, (1 : ℤ)) ∈ L.map (fun u => (u, (1 : ℤ))) :=
      List.mem_map.mpr ⟨w, hw, rfl⟩
    rw [evalSparse_eq_of_mem_nodup hmap_nodup hm,
      FPS.char_coeff_mem (show w ∈ ({w | w ∈ L} : Set (List A)) from hw)]
  · have hnot : w ∉ (L.map (fun u => (u, (1 : ℤ)))).map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using hw
    rw [evalSparse_eq_zero_of_not_mem hnot,
      FPS.char_coeff_not_mem (show w ∉ ({w | w ∈ L} : Set (List A)) from hw)]

private theorem sparseToFPS_alpha_eq {A : Type*} [DecidableEq A]
    {alphaList : List A} (hmem : ∀ c : A, c ∈ alphaList) (hnodup : alphaList.Nodup) :
    sparseToFPS (alphaList.map (fun c => ([c], (1 : ℤ)))) = FPS.alpha A := by
  ext w
  rw [sparseToFPS_coeff, FPS.alpha_coeff]
  have hmap_nodup : ((alphaList.map (fun c => ([c], (1 : ℤ)))).map Prod.fst).Nodup := by
    have hinj : Function.Injective (fun c : A => [c]) := fun _ _ h => (List.singleton_inj).mp h
    simpa [List.map_map, Function.comp_def] using hnodup.map hinj
  cases w with
  | nil =>
    have hnot : ([] : List A) ∉ (alphaList.map (fun c => ([c], (1 : ℤ)))).map Prod.fst := by
      simp [List.map_map, Function.comp_def]
    rw [evalSparse_eq_zero_of_not_mem hnot]
    simp
  | cons a rest =>
    cases rest with
    | nil =>
      have hm : ([a], (1 : ℤ)) ∈ alphaList.map (fun c => ([c], (1 : ℤ))) :=
        List.mem_map.mpr ⟨a, hmem a, rfl⟩
      rw [evalSparse_eq_of_mem_nodup hmap_nodup hm]
      simp
    | cons b bs =>
      have hnot : (a :: b :: bs) ∉ (alphaList.map (fun c => ([c], (1 : ℤ)))).map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [evalSparse_eq_zero_of_not_mem hnot]
      simp

/-- Computes the normalized sparse polynomial `1 + P * (α - 1) * Q` from deduplicated lists `Pu, Qu`. -/
def computeWitnessPoly {A : Type*} (alphaList : List A) (cmpA : A → A → Ordering)
    (Pu Qu : List (List A)) : List (List A × ℤ) :=
  let cmp := listCmp cmpA
  let alphaSubOne : List (List A × ℤ) :=
    alphaList.map (fun c => ([c], (1 : ℤ))) ++ [([], -1)]
  let PA := sortCombine cmp (sparseMul (Pu.map (fun w => (w, (1 : ℤ)))) alphaSubOne)
  sortCombine cmp (([], (1 : ℤ)) :: sparseMul PA (Qu.map (fun w => (w, (1 : ℤ)))))

/-- Generic computable finite Reutenauer witness verifier using sparse polynomials. -/
def verifyCapWitnessCore {A : Type*} [DecidableEq A]
    (alphaList : List A) (cmpA : A → A → Ordering) (a : A) (k n : ℕ)
    (X P Q : List (List A)) : Bool :=
  let cmp := listCmp cmpA
  let cmpPair : (List A × ℤ) → (List A × ℤ) → Ordering := fun x y => cmp x.1 y.1
  let Pu := sortDedup cmp P
  let Qu := sortDedup cmp Q
  if !isStrictSorted cmp Pu then false
  else if !isStrictSorted cmp Qu then false
  else if !Pu.any (fun w => decide (w = [])) then false
  else if !Qu.any (fun w => decide (w = [])) then false
  else
    let Fnorm := computeWitnessPoly alphaList cmpA Pu Qu
    isStrictSorted cmpPair Fnorm &&
    Fnorm.all (fun p => decide (p.2 = 0 ∨ p.2 = 1)) &&
    Fnorm.all (fun p => decide (p.2 ≠ 1 ∨ nonACount a p.1 ≤ k)) &&
    X.all (fun w => Fnorm.any (fun p => decide (p.1 = w ∧ p.2 = 1))) &&
    Fnorm.any (fun p => decide (p.1 = List.replicate n a ∧ p.2 = 1))

/-- Soundness of `verifyCapWitnessCore`. -/
theorem verifyCapWitnessCore_sound {A : Type*} [Fintype A] [DecidableEq A]
    (alphaList : List A) (hA_mem : ∀ c : A, c ∈ alphaList) (hA_nodup : alphaList.Nodup)
    (cmpA : A → A → Ordering)
    (hcmp_eq : ∀ x y, cmpA x y = .eq → x = y)
    (hcmp_refl : ∀ x, cmpA x x = .eq)
    (hcmp_trans : ∀ x y z, cmpA x y = .lt → cmpA y z = .lt → cmpA x z = .lt)
    (a : A) (k n : ℕ) (X P Q : List (List A))
    (hver : verifyCapWitnessCore alphaList cmpA a k n X P Q = true) :
    HasCapCompletionOrder a k n ({w | w ∈ X} : Set (List A)) := by
  let cmp := listCmp cmpA
  let cmpPair : (List A × ℤ) → (List A × ℤ) → Ordering := fun x y => cmp x.1 y.1
  let Pu := sortDedup cmp P
  let Qu := sortDedup cmp Q
  let Fnorm := computeWitnessPoly alphaList cmpA Pu Qu
  have hlist_eq : ∀ u v, cmp u v = .eq → u = v := listCmp_eq hcmp_eq
  have hlist_refl : ∀ u, cmp u u = .eq := listCmp_refl hcmp_refl
  have hlist_trans : ∀ u v w, cmp u v = .lt → cmp v w = .lt → cmp u w = .lt :=
    listCmp_lt_trans hcmp_eq hcmp_refl hcmp_trans
  dsimp only [verifyCapWitnessCore] at hver
  change (if !isStrictSorted cmp Pu then false
    else if !isStrictSorted cmp Qu then false
    else if !Pu.any (fun w => decide (w = [])) then false
    else if !Qu.any (fun w => decide (w = [])) then false
    else
      isStrictSorted cmpPair Fnorm &&
      Fnorm.all (fun p => decide (p.2 = 0 ∨ p.2 = 1)) &&
      Fnorm.all (fun p => decide (p.2 ≠ 1 ∨ nonACount a p.1 ≤ k)) &&
      X.all (fun w => Fnorm.any (fun p => decide (p.1 = w ∧ p.2 = 1))) &&
      Fnorm.any (fun p => decide (p.1 = List.replicate n a ∧ p.2 = 1))) = true at hver
  cases hPu : isStrictSorted cmp Pu <;> simp only [hPu, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true] at hver
  cases hQu : isStrictSorted cmp Qu <;> simp only [hQu, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true] at hver
  cases hP0 : Pu.any (fun w => decide (w = [])) <;> simp only [hP0, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true] at hver
  cases hQ0 : Qu.any (fun w => decide (w = [])) <;> simp only [hQ0, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true] at hver
  have hPu_sorted : isStrictSorted cmp Pu = true := hPu
  have hQu_sorted : isStrictSorted cmp Qu = true := hQu
  have hP0_any : Pu.any (fun w => decide (w = [])) = true := hP0
  have hQ0_any : Qu.any (fun w => decide (w = [])) = true := hQ0
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨⟨⟨⟨hF_sorted, hF_01⟩, hF_cap⟩, hX_check⟩, hrep_check⟩
  have hPu_nodup : Pu.Nodup := nodup_of_isStrictSorted hlist_refl hlist_trans hPu_sorted
  have hQu_nodup : Qu.Nodup := nodup_of_isStrictSorted hlist_refl hlist_trans hQu_sorted
  have hF_nodup : (Fnorm.map Prod.fst).Nodup := by
    have hpw := pairwise_of_isStrictSorted (cmp := cmpPair)
      (fun x y z hxy hyz => hlist_trans x.1 y.1 z.1 hxy hyz) hF_sorted
    change (Fnorm.map Prod.fst).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    refine hpw.imp ?_
    intro x y hlt heq
    dsimp only [cmpPair] at hlt
    have h0 := hlist_refl y.1
    rw [heq] at hlt
    rw [h0] at hlt
    cases hlt
  let alphaSubOne : List (List A × ℤ) :=
    alphaList.map (fun c => ([c], (1 : ℤ))) ++ [([], -1)]
  let PA := sortCombine cmp (sparseMul (Pu.map (fun w => (w, (1 : ℤ)))) alphaSubOne)
  have halphaSubOne : sparseToFPS alphaSubOne = FPS.alpha A - 1 := by
    dsimp [alphaSubOne]
    rw [sparseToFPS_append, sparseToFPS_alpha_eq hA_mem hA_nodup,
      sparseToFPS_cons, sparseToFPS_nil, add_zero]
    ext w
    by_cases hw : w = [] <;> simp [hw]
  have hPA_fps : sparseToFPS PA =
      (FPS.char (Pu.toFinset : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) := by
    have h1 : sparseToFPS PA =
        sparseToFPS (sparseMul (Pu.map (fun w => (w, (1 : ℤ)))) alphaSubOne) := by
      ext w
      exact evalSparse_sortCombine hlist_eq _ w
    rw [h1, sparseToFPS_mul, sparseToFPS_map_one_eq_char hPu_nodup, halphaSubOne]
    congr 1
    ext w
    simp
  have hF_fps : sparseToFPS Fnorm =
      1 + (FPS.char (Pu.toFinset : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Qu.toFinset : Set (List A)) := by
    have h1 : sparseToFPS Fnorm =
        sparseToFPS (([], (1 : ℤ)) :: sparseMul PA (Qu.map (fun w => (w, (1 : ℤ))))) := by
      ext w
      exact evalSparse_sortCombine hlist_eq _ w
    rw [h1, sparseToFPS_cons, FPS.single_nil_one, sparseToFPS_mul, hPA_fps,
      sparseToFPS_map_one_eq_char hQu_nodup]
    congr 2
    ext w
    simp
  have hP0_mem : [] ∈ Pu.toFinset := by
    rcases List.any_eq_true.mp hP0_any with ⟨w, hw, heq⟩
    rw [decide_eq_true_eq] at heq
    subst heq
    simpa using hw
  have hQ0_mem : [] ∈ Qu.toFinset := by
    rcases List.any_eq_true.mp hQ0_any with ⟨w, hw, heq⟩
    rw [decide_eq_true_eq] at heq
    subst heq
    simpa using hw
  have hF_coeff : ∀ w,
      (1 + (FPS.char (Pu.toFinset : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
        FPS.char (Qu.toFinset : Set (List A))).coeff w = evalSparse Fnorm w := by
    intro w
    rw [← hF_fps, sparseToFPS_coeff]
  refine char_completion_of_factorization a k n {w | w ∈ X} Pu.toFinset Qu.toFinset
    hP0_mem hQ0_mem ?_ ?_ ?_ ?_
  · intro w
    rw [hF_coeff w]
    by_cases hw : w ∈ Fnorm.map Prod.fst
    · rcases List.mem_map.mp hw with ⟨⟨u, c⟩, hm, rfl⟩
      rw [evalSparse_eq_of_mem_nodup hF_nodup hm]
      exact hF_01 (u, c) hm
    · rw [evalSparse_eq_zero_of_not_mem hw]
      exact Or.inl rfl
  · intro w hwX
    rw [hF_coeff w]
    rcases hX_check w hwX with ⟨⟨u, c⟩, hm, huw, hc1⟩
    dsimp at huw hc1
    subst huw hc1
    exact evalSparse_eq_of_mem_nodup hF_nodup hm
  · intro w hw1
    rw [hF_coeff w] at hw1
    have hmem : w ∈ Fnorm.map Prod.fst := by
      by_contra hnot
      rw [evalSparse_eq_zero_of_not_mem hnot] at hw1
      omega
    rcases List.mem_map.mp hmem with ⟨⟨u, c⟩, hm, huw⟩
    dsimp at huw
    subst huw
    rw [evalSparse_eq_of_mem_nodup hF_nodup hm] at hw1
    rcases hF_cap (u, c) hm with hne | hle
    · exact absurd hw1 hne
    · exact hle
  · rw [hF_coeff]
    rcases hrep_check with ⟨⟨u, c⟩, hm, hu, hc⟩
    dsimp at hu hc
    subst hu hc
    exact evalSparse_eq_of_mem_nodup hF_nodup hm

def cmpFin (n : ℕ) (x y : Fin n) : Ordering :=
  compare x.val y.val

/-- Computable finite Reutenauer witness verifier over `Fin A_size`. -/
def verifyCapWitness (A_size : ℕ) (a : Fin A_size) (k n : ℕ)
    (X P Q : List (List (Fin A_size))) : Bool :=
  verifyCapWitnessCore (List.finRange A_size) (cmpFin A_size) a k n X P Q

theorem verifyCapWitness_sound (A_size : ℕ) (a : Fin A_size) (k n : ℕ)
    (X P Q : List (List (Fin A_size)))
    (hver : verifyCapWitness A_size a k n X P Q = true) :
    HasCapCompletionOrder a k n ({w | w ∈ X} : Set (List (Fin A_size))) := by
  refine verifyCapWitnessCore_sound (List.finRange A_size)
    (fun c => List.mem_finRange c) (List.nodup_finRange A_size)
    (cmpFin A_size) ?_ ?_ ?_ a k n X P Q hver
  · intro x y h
    exact Fin.ext (Nat.compare_eq_eq.mp h)
  · intro x
    exact Nat.compare_eq_eq.mpr rfl
  · intro x y z hxy hyz
    rw [cmpFin, Nat.compare_eq_lt] at hxy hyz ⊢
    exact lt_trans hxy hyz

def cmpAB : AB → AB → Ordering
  | .a, .a => .eq
  | .b, .b => .eq
  | .a, .b => .lt
  | .b, .a => .gt

/-- Computable finite Reutenauer witness verifier over the binary alphabet `AB = {a, b}`. -/
def verifyCapWitnessAB (a₀ : AB) (k n : ℕ) (X P Q : List (List AB)) : Bool :=
  verifyCapWitnessCore [AB.a, AB.b] cmpAB a₀ k n X P Q

theorem verifyCapWitnessAB_sound (a₀ : AB) (k n : ℕ) (X P Q : List (List AB))
    (hver : verifyCapWitnessAB a₀ k n X P Q = true) :
    HasCapCompletionOrder a₀ k n ({w | w ∈ X} : Set (List AB)) := by
  refine verifyCapWitnessCore_sound [AB.a, AB.b]
    (fun c => by cases c <;> simp) (by decide)
    cmpAB ?_ ?_ ?_ a₀ k n X P Q hver
  · intro x y h
    cases x <;> cases y <;> simp [cmpAB] at h ⊢
  · intro x
    cases x <;> rfl
  · intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp [cmpAB] at hxy hyz ⊢

end ComputableWitnessChecker

end SharpCubicCodeCompletion
