module

public import ShorAndStrongTriangle.Cap4OneACensus

/-!
# Elimination of Small and Medium Cap-4 Branches (`cap = 3`, `cap = 4` `m = 4`, and `m = 2` Branches A, B, D)

This module formalizes the rank-flow eliminations of all small and medium branches of Theorem 8
(`t:cap`) in `shor_and_strong_triangle.tex`, leaving only Branch C (`m = 2, (d, e) = (1, 2)`)
for `Cap4EliminationBranchC.lean`:
1. `cap3_m2_impossible`: `cap = 3` (`d = 1, e = 1, m = 2`), eliminated at rank 5 (`[2, 1, 1, 0]`).
2. `cap4_m4_impossible`: `cap = 4, m = 4` (`d = 1, e = 2`), eliminated at rank 4 (`[8, 8, 0]`).
3. `cap4_m2_branchB_impossible`: `cap = 4, m = 2` Branch B (`(2, 1)`), eliminated at rank 2 (`[0]`).
4. `cap4_m2_branchD_impossible`: `cap = 4, m = 2` Branch D (`(1, 2)`), eliminated at rank 5 (`[3, 1, 2, 0]`).
5. `cap4_m2_branchA_impossible`: `cap = 4, m = 2` Branch A (`(2, 1)`), eliminated at rank 5 (`[12, 12, 128, 0]`).

Every pruning step uses either `penultimate_layer_alternative`, top-layer bounds (`top_layer_nonneg`
and `bLayer_top_eq`), or explicit literal collision witnesses verified by `verifyUDFail` via
pure `decide +kernel`.
-/

set_option autoImplicit false
set_option Elab.async false


@[expose] public section

namespace ShorAndStrongTriangle

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section RunsWordAndPoly

/-- Binary word from its list of `b`-run lengths separated by single `a`'s. -/
def runsWord : List ℕ → List AB
  | [] => []
  | [n] => List.replicate n AB.b
  | n :: m :: ns => List.replicate n AB.b ++ [AB.a] ++ runsWord (m :: ns)

/-- Inverse of `runsWord` on nonempty `List ℕ`. -/
def wordToRuns : List AB → List ℕ
  | [] => [0]
  | AB.a :: w => 0 :: wordToRuns w
  | AB.b :: w =>
    match wordToRuns w with
    | [] => [1]
    | n :: ns => (n + 1) :: ns

/-- Merge two nonempty run lists separated by `midB` copies of `b` (0 for `ε`, 1 for `b`). -/
def mergeRuns (midB : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ns₂ => ns₂
  | [x], y :: ns₂ => (x + midB + y) :: ns₂
  | [x], [] => [x + midB]
  | x :: m :: ns₁, ns₂ => x :: mergeRuns midB (m :: ns₁) ns₂

theorem wordToRuns_ne_nil (w : List AB) : wordToRuns w ≠ [] := by
  induction w with
  | nil => simp [wordToRuns]
  | cons c w ih =>
    cases c with
    | a => simp [wordToRuns]
    | b =>
      simp only [wordToRuns]
      cases h : wordToRuns w with
      | nil => simp
      | cons n ns => simp

theorem runsWord_wordToRuns (w : List AB) : runsWord (wordToRuns w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | a =>
      simp only [wordToRuns]
      have hne := wordToRuns_ne_nil w
      cases h : wordToRuns w with
      | nil => exact absurd h hne
      | cons n ns =>
        rw [runsWord, List.replicate_zero, List.nil_append, List.singleton_append]
        rw [← h, ih]
    | b =>
      simp only [wordToRuns]
      have hne := wordToRuns_ne_nil w
      cases h : wordToRuns w with
      | nil => exact absurd h hne
      | cons n ns =>
        rw [h] at ih
        cases ns with
        | nil =>
          simpa [runsWord, List.replicate_succ] using ih
        | cons m ns' =>
          simp only [runsWord, List.replicate_succ, List.cons_append] at ih ⊢
          exact congrArg (AB.b :: ·) ih

theorem wordToRuns_runsWord (n : ℕ) (ns : List ℕ) :
    wordToRuns (runsWord (n :: ns)) = n :: ns := by
  induction ns generalizing n with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [runsWord, List.replicate_succ, wordToRuns] at ih ⊢
      rw [ih]
  | cons m ms ih =>
    induction n with
    | zero =>
      simp [runsWord, wordToRuns, ih m]
    | succ n ihn =>
      simp only [runsWord, List.replicate_succ, List.cons_append, wordToRuns] at ihn ⊢
      rw [ihn]

theorem runsWord_inj {ns₁ ns₂ : List ℕ} (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ [])
    (heq : runsWord ns₁ = runsWord ns₂) : ns₁ = ns₂ := by
  cases ns₁ with
  | nil => exact absurd rfl h1
  | cons n₁ r₁ =>
    cases ns₂ with
    | nil => exact absurd rfl h2
    | cons n₂ r₂ =>
      have h := congrArg wordToRuns heq
      rwa [wordToRuns_runsWord, wordToRuns_runsWord] at h

@[simp]
theorem aCount_runsWord (n : ℕ) (ns : List ℕ) :
    aCount (runsWord (n :: ns)) = ns.length := by
  induction ns generalizing n with
  | nil =>
    simp [runsWord, aCount, List.count_replicate]
  | cons m ns ih =>
    have h0 : aCount (List.replicate n AB.b) = 0 := by
      simp [aCount, List.count_replicate]
    have hih := ih m
    rw [runsWord, aCount_append, aCount_append, h0, zero_add]
    simp only [aCount] at hih
    simp [aCount, hih]
    omega

@[simp]
theorem bCount_runsWord (ns : List ℕ) : bCount (runsWord ns) = ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => simp [runsWord, bCount_replicate_b]
    | cons m ms =>
      simp only [runsWord, bCount_append, bCount_replicate_b, bCount_singleton_a]
      simp only [List.sum_cons] at ih ⊢
      omega

theorem wordToRuns_length (w : List AB) : (wordToRuns w).length = aCount w + 1 := by
  have hne := wordToRuns_ne_nil w
  cases h : wordToRuns w with
  | nil => exact absurd h hne
  | cons n ns =>
    have hw : w = runsWord (n :: ns) := by rw [← runsWord_wordToRuns w, h]
    conv_rhs => rw [hw]
    rw [aCount_runsWord]
    simp

theorem runsWord_append_a (ns₁ ns₂ : List ℕ) (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ []) :
    runsWord ns₁ ++ [AB.a] ++ runsWord ns₂ = runsWord (ns₁ ++ ns₂) := by
  induction ns₁ with
  | nil => exact absurd rfl h1
  | cons n₁ r₁ ih =>
    cases r₁ with
    | nil =>
      cases ns₂ with
      | nil => exact absurd rfl h2
      | cons n₂ r₂ => simp [runsWord]
    | cons m₁ r₁' =>
      have hne : m₁ :: r₁' ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne
      calc
        runsWord (n₁ :: m₁ :: r₁') ++ [AB.a] ++ runsWord ns₂
            = List.replicate n₁ AB.b ++ [AB.a] ++ (runsWord (m₁ :: r₁') ++ [AB.a] ++ runsWord ns₂) := by
          simp [runsWord, List.append_assoc]
        _ = List.replicate n₁ AB.b ++ [AB.a] ++ runsWord ((m₁ :: r₁') ++ ns₂) := by rw [hih]
        _ = runsWord ((n₁ :: m₁ :: r₁') ++ ns₂) := by
          simp [runsWord, List.cons_append]

theorem mergeRuns_ne_nil (midB : ℕ) (ns₁ ns₂ : List ℕ) (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ []) :
    mergeRuns midB ns₁ ns₂ ≠ [] := by
  cases ns₁ with
  | nil => exact absurd rfl h1
  | cons x xs =>
    cases xs with
    | nil =>
      cases ns₂ with
      | nil => exact absurd rfl h2
      | cons y ys => simp [mergeRuns]
    | cons m ms => simp [mergeRuns]

theorem runsWord_mergeRuns_zero (ns₁ ns₂ : List ℕ) (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ []) :
    runsWord ns₁ ++ runsWord ns₂ = runsWord (mergeRuns 0 ns₁ ns₂) := by
  induction ns₁ with
  | nil => exact absurd rfl h1
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ns₂ with
      | nil => exact absurd rfl h2
      | cons y ys =>
        cases ys with
        | nil =>
          simp [runsWord, mergeRuns]
        | cons z zs =>
          simp [runsWord, mergeRuns, ← List.append_assoc]
    | cons m ms =>
      have hne : m :: ms ≠ [] := List.cons_ne_nil _ _
      have hmne : mergeRuns 0 (m :: ms) ns₂ ≠ [] := mergeRuns_ne_nil 0 (m :: ms) ns₂ hne h2
      have hih := ih hne
      cases hm : mergeRuns 0 (m :: ms) ns₂ with
      | nil => exact absurd hm hmne
      | cons u us =>
        rw [hm] at hih
        simp only [runsWord, mergeRuns, hm, List.append_assoc] at hih ⊢
        rw [hih]

theorem runsWord_mergeRuns_one (ns₁ ns₂ : List ℕ) (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ []) :
    runsWord ns₁ ++ [AB.b] ++ runsWord ns₂ = runsWord (mergeRuns 1 ns₁ ns₂) := by
  induction ns₁ with
  | nil => exact absurd rfl h1
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ns₂ with
      | nil => exact absurd rfl h2
      | cons y ys =>
        cases ys with
        | nil =>
          simp [runsWord, mergeRuns, List.replicate_add, List.replicate_one, List.append_assoc]
        | cons z zs =>
          simp [runsWord, mergeRuns, ← List.append_assoc, List.replicate_add, List.replicate_one]
    | cons m ms =>
      have hne : m :: ms ≠ [] := List.cons_ne_nil _ _
      have hmne : mergeRuns 1 (m :: ms) ns₂ ≠ [] := mergeRuns_ne_nil 1 (m :: ms) ns₂ hne h2
      have hih := ih hne
      cases hm : mergeRuns 1 (m :: ms) ns₂ with
      | nil => exact absurd hm hmne
      | cons u us =>
        rw [hm] at hih
        simp only [runsWord, mergeRuns, hm, List.append_assoc] at hih ⊢
        rw [hih]

theorem runsWord_cons_mid_snoc (i : ℕ) (mid : List ℕ) (j : ℕ) :
    runsWord (i :: mid ++ [j]) = runsWord (i :: mid) ++ [AB.a] ++ List.replicate j AB.b := by
  have h := runsWord_append_a (i :: mid) [j] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  simpa [runsWord] using h.symm

theorem runsWord_cons_mid_snoc_left (i : ℕ) (mid : List ℕ) (j : ℕ) :
    runsWord (i :: mid ++ [j]) = List.replicate i AB.b ++ [AB.a] ++ runsWord (mid ++ [j]) := by
  have h := runsWord_append_a [i] (mid ++ [j]) (List.cons_ne_nil _ _) (by simp)
  simpa [runsWord] using h.symm

/-- Sparse `a`-rank-homogeneous polynomial encoded by `b`-run lists. -/
abbrev RunPoly := List (List ℕ × ℤ)

def rpCoeff (p : RunPoly) (ns : List ℕ) : ℤ :=
  p.foldr (fun x acc => if x.1 == ns then x.2 + acc else acc) 0

@[simp]
theorem rpCoeff_nil (ns : List ℕ) : rpCoeff [] ns = 0 := rfl

@[simp]
theorem rpCoeff_cons (x : List ℕ × ℤ) (xs : RunPoly) (ns : List ℕ) :
    rpCoeff (x :: xs) ns = (if x.1 == ns then x.2 else 0) + rpCoeff xs ns := by
  dsimp [rpCoeff]
  split_ifs <;> ring

noncomputable def rpEval (p : RunPoly) : FPS AB ℤ :=
  (p.map fun x => FPS.single (runsWord x.1) x.2).sum

@[simp]
theorem rpEval_nil : rpEval [] = 0 := by simp [rpEval]

@[simp]
theorem rpEval_cons (x : List ℕ × ℤ) (xs : RunPoly) :
    rpEval (x :: xs) = FPS.single (runsWord x.1) x.2 + rpEval xs := by
  simp [rpEval]

theorem rpEval_isPoly (p : RunPoly) : (rpEval p).IsPoly := by
  induction p with
  | nil => simp [FPS.isPoly_zero]
  | cons x xs ih =>
    rw [rpEval_cons]
    exact (FPS.isPoly_single _ _).add ih

theorem rpEval_coeff_runsWord (p : RunPoly) (hp : ∀ x ∈ p, x.1 ≠ []) (n : ℕ) (ns : List ℕ) :
    (rpEval p).coeff (runsWord (n :: ns)) = rpCoeff p (n :: ns) := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    have hx : k ≠ [] := hp (k, c) (by simp)
    have hxs : ∀ y ∈ xs, y.1 ≠ [] := fun y hy => hp y (by simp [hy])
    rw [rpEval_cons, add_coeff, ih hxs, rpCoeff_cons]
    congr 1
    dsimp only
    by_cases heq : k = n :: ns
    · subst heq
      simp [FPS.single_coeff]
    · have hne : runsWord k ≠ runsWord (n :: ns) := fun h =>
        heq (runsWord_inj hx (List.cons_ne_nil _ _) h)
      rw [FPS.single_coeff_of_ne hne.symm c]
      simp [heq]

theorem rpEval_coeff_ne_aCount (p : RunPoly) {r : ℕ} (hp : ∀ x ∈ p, x.1.length = r + 1)
    {w : List AB} (hw : aCount w ≠ r) : (rpEval p).coeff w = 0 := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    have hx := hp (k, c) (by simp)
    have hxs : ∀ y ∈ xs, y.1.length = r + 1 := fun y hy => hp y (by simp [hy])
    rw [rpEval_cons, add_coeff, ih hxs, add_zero]
    have hne : w ≠ runsWord k := by
      intro h
      subst h
      cases k with
      | nil => simp at hx
      | cons n ns =>
        rw [List.length_cons] at hx
        rw [aCount_runsWord] at hw
        omega
    exact FPS.single_coeff_of_ne hne c

theorem rpEval_append (p q : RunPoly) : rpEval (p ++ q) = rpEval p + rpEval q := by
  simp [rpEval]

def rpAddTerm (k : List ℕ) (c : ℤ) : RunPoly → RunPoly
  | [] => if c == 0 then [] else [(k, c)]
  | (k', c') :: xs =>
    if k == k' then
      if c + c' == 0 then xs else (k', c + c') :: xs
    else (k', c') :: rpAddTerm k c xs

def rpNorm : RunPoly → RunPoly
  | [] => []
  | (k, c) :: xs => rpAddTerm k c (rpNorm xs)

theorem rpCoeff_rpAddTerm (k : List ℕ) (c : ℤ) (p : RunPoly) (ns : List ℕ) :
    rpCoeff (rpAddTerm k c p) ns = (if k == ns then c else 0) + rpCoeff p ns := by
  induction p with
  | nil =>
    dsimp [rpAddTerm]
    by_cases hc : c == 0
    · rw [ite_eq_left hc]; have hc0 : c = 0 := eq_of_beq hc; simp [hc0]
    · rw [ite_eq_right hc]; simp
  | cons x xs ih =>
    rcases x with ⟨k', c'⟩
    dsimp [rpAddTerm]
    by_cases hkk' : k == k'
    · rw [ite_eq_left hkk']
      have hk_eq : k = k' := eq_of_beq hkk'
      subst hk_eq
      by_cases hcc : c + c' == 0
      · rw [ite_eq_left hcc]
        have hcc' : c + c' = 0 := eq_of_beq hcc
        rw [rpCoeff_cons]
        dsimp only
        by_cases hkn : k == ns
        · rw [ite_eq_left hkn, ite_eq_left hkn]; linarith
        · rw [ite_eq_right hkn, ite_eq_right hkn]; ring
      · rw [ite_eq_right hcc]
        rw [rpCoeff_cons, rpCoeff_cons]
        dsimp only
        by_cases hkn : k == ns
        · simp [hkn]; ring
        · simp [hkn]
    · rw [ite_eq_right hkk', rpCoeff_cons, ih, rpCoeff_cons]
      ring

theorem rpCoeff_rpNorm (p : RunPoly) (ns : List ℕ) :
    rpCoeff (rpNorm p) ns = rpCoeff p ns := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    dsimp [rpNorm]
    rw [rpCoeff_rpAddTerm, ih, rpCoeff_cons]

theorem rpAddTerm_keys (k : List ℕ) (c : ℤ) (p : RunPoly) (r : ℕ)
    (hk : k.length = r + 1) (hp : ∀ x ∈ p, x.1.length = r + 1) :
    ∀ x ∈ rpAddTerm k c p, x.1.length = r + 1 := by
  induction p with
  | nil =>
    dsimp [rpAddTerm]
    split_ifs
    · intro x hx; simp at hx
    · intro x hx; simp at hx; subst hx; exact hk
  | cons x xs ih =>
    rcases x with ⟨k', c'⟩
    dsimp [rpAddTerm]
    by_cases hkk' : k == k'
    · rw [ite_eq_left hkk']
      split_ifs
      · intro y hy; exact hp y (by simp [hy])
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hp (k', c') (by simp)
        · exact hp y (by simp [hy'])
    · rw [ite_eq_right hkk']
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hp (k', c') (by simp)
      · exact ih (fun z hz => hp z (by simp [hz])) y hy'

theorem rpNorm_keys (p : RunPoly) (r : ℕ) (hp : ∀ x ∈ p, x.1.length = r + 1) :
    ∀ x ∈ rpNorm p, x.1.length = r + 1 := by
  induction p with
  | nil => intro x hx; simp [rpNorm] at hx
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    exact rpAddTerm_keys k c (rpNorm xs) r (hp (k, c) (by simp))
      (ih (fun z hz => hp z (by simp [hz])))

theorem rpAddTerm_nonzero (k : List ℕ) (c : ℤ) (p : RunPoly) (hp : ∀ x ∈ p, x.2 ≠ 0) :
    ∀ x ∈ rpAddTerm k c p, x.2 ≠ 0 := by
  induction p with
  | nil =>
    dsimp [rpAddTerm]
    split_ifs with h0
    · intro x hx; simp at hx
    · intro x hx; simp at hx; subst hx; exact fun h => h0 (beq_iff_eq.mpr h)
  | cons x xs ih =>
    rcases x with ⟨k', c'⟩
    dsimp [rpAddTerm]
    by_cases hkk' : k == k'
    · rw [ite_eq_left hkk']
      split_ifs with h0
      · intro y hy; exact hp y (by simp [hy])
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact fun h => h0 (beq_iff_eq.mpr h)
        · exact hp y (by simp [hy'])
    · rw [ite_eq_right hkk']
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hp (k', c') (by simp)
      · exact ih (fun z hz => hp z (by simp [hz])) y hy'

theorem rpNorm_nonzero (p : RunPoly) : ∀ x ∈ rpNorm p, x.2 ≠ 0 := by
  induction p with
  | nil => intro x hx; simp [rpNorm] at hx
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    exact rpAddTerm_nonzero k c (rpNorm xs) ih

theorem rpEval_eq_of_coeff_eq {p q : RunPoly} {r : ℕ}
    (hp : ∀ x ∈ p, x.1.length = r + 1) (hq : ∀ x ∈ q, x.1.length = r + 1)
    (hcoeff : ∀ ns, ns.length = r + 1 → rpCoeff p ns = rpCoeff q ns) :
    rpEval p = rpEval q := by
  ext w
  by_cases hw : aCount w = r
  · have hlen := wordToRuns_length w
    rw [hw] at hlen
    have hne := wordToRuns_ne_nil w
    cases hruns : wordToRuns w with
    | nil => exact absurd hruns hne
    | cons n ns =>
      have hw' : w = runsWord (n :: ns) := by rw [← runsWord_wordToRuns w, hruns]
      rw [hw']
      have hp' : ∀ x ∈ p, x.1 ≠ [] := fun x hx => by
        intro hnil; have := hp x hx; simp [hnil] at this
      have hq' : ∀ x ∈ q, x.1 ≠ [] := fun x hx => by
        intro hnil; have := hq x hx; simp [hnil] at this
      rw [rpEval_coeff_runsWord p hp', rpEval_coeff_runsWord q hq']
      apply hcoeff
      rw [← hruns, hlen]
  · rw [rpEval_coeff_ne_aCount p hp hw, rpEval_coeff_ne_aCount q hq hw]

theorem rpEval_rpNorm (p : RunPoly) {r : ℕ} (hp : ∀ x ∈ p, x.1.length = r + 1) :
    rpEval (rpNorm p) = rpEval p :=
  rpEval_eq_of_coeff_eq (rpNorm_keys p r hp) hp (fun ns _ => rpCoeff_rpNorm p ns)

def rpMulA (p q : RunPoly) : RunPoly :=
  p.flatMap fun x => q.map fun y => (x.1 ++ y.1, x.2 * y.2)

def rpMulBSubOne (p q : RunPoly) : RunPoly :=
  p.flatMap fun x => q.flatMap fun y =>
    [(mergeRuns 1 x.1 y.1, x.2 * y.2), (mergeRuns 0 x.1 y.1, -(x.2 * y.2))]

theorem rpMulA_keys (p q : RunPoly) (r₁ r₂ : ℕ)
    (hp : ∀ x ∈ p, x.1.length = r₁ + 1) (hq : ∀ y ∈ q, y.1.length = r₂ + 1) :
    ∀ z ∈ rpMulA p q, z.1.length = (r₁ + r₂ + 1) + 1 := by
  intro z hz
  simp only [rpMulA, List.mem_flatMap, List.mem_map] at hz
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  simp [hp x hx, hq y hy]
  omega

theorem rpMulBSubOne_keys (p q : RunPoly) (r₁ r₂ : ℕ)
    (hp : ∀ x ∈ p, x.1.length = r₁ + 1) (hq : ∀ y ∈ q, y.1.length = r₂ + 1) :
    ∀ z ∈ rpMulBSubOne p q, z.1.length = (r₁ + r₂) + 1 := by
  intro z hz
  simp only [rpMulBSubOne, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with ⟨x, hx, y, hy, rfl | rfl⟩ <;>
  · have hxlen := hp x hx
    have hylen := hq y hy
    have hmerge : ∀ (k : ℕ) (a b : List ℕ), a ≠ [] → b ≠ [] →
        (mergeRuns k a b).length = a.length + b.length - 1 := by
      intro k a b ha hb
      induction a with
      | nil => exact absurd rfl ha
      | cons u us ih =>
        cases us with
        | nil =>
          cases b with
          | nil => exact absurd rfl hb
          | cons v vs => simp [mergeRuns]
        | cons m ms =>
          have ih' := ih (List.cons_ne_nil _ _)
          simp only [mergeRuns, List.length_cons] at ih' ⊢
          omega
    have ha : x.1 ≠ [] := fun h => by simp [h] at hxlen
    have hb : y.1 ≠ [] := fun h => by simp [h] at hylen
    dsimp only
    rw [hmerge _ x.1 y.1 ha hb, hxlen, hylen]
    omega

theorem rpEval_rpMulA (p q : RunPoly) (hp : ∀ x ∈ p, x.1 ≠ []) (hq : ∀ y ∈ q, y.1 ≠ []) :
    rpEval (rpMulA p q) = rpEval p * FPS.single [AB.a] 1 * rpEval q := by
  induction p with
  | nil => simp [rpMulA]
  | cons x xs ih =>
    have hx : x.1 ≠ [] := hp x (by simp)
    have hxs : ∀ z ∈ xs, z.1 ≠ [] := fun z hz => hp z (by simp [hz])
    rw [rpMulA, List.flatMap_cons, rpEval_append, ← rpMulA, ih hxs]
    rw [rpEval_cons, add_mul, add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp
    | cons y ys ihy =>
      have hy : y.1 ≠ [] := hq y (by simp)
      have hys : ∀ z ∈ ys, z.1 ≠ [] := fun z hz => hq z (by simp [hz])
      rw [List.map_cons, rpEval_cons, rpEval_cons, mul_add, ihy hys]
      congr 1
      rw [FPS.single_mul_single, mul_one, FPS.single_mul_single, runsWord_append_a x.1 y.1 hx hy]

private theorem single_neg_eq (w : List AB) (c : ℤ) :
    FPS.single w (-c) = -FPS.single w c := by
  ext u
  by_cases h : u = w <;> simp [FPS.single_coeff, h]

theorem rpEval_rpMulBSubOne (p q : RunPoly) (hp : ∀ x ∈ p, x.1 ≠ []) (hq : ∀ y ∈ q, y.1 ≠ []) :
    rpEval (rpMulBSubOne p q) = rpEval p * (FPS.single [AB.b] 1 - 1) * rpEval q := by
  induction p with
  | nil => simp [rpMulBSubOne]
  | cons x xs ih =>
    have hx : x.1 ≠ [] := hp x (by simp)
    have hxs : ∀ z ∈ xs, z.1 ≠ [] := fun z hz => hp z (by simp [hz])
    rw [rpMulBSubOne, List.flatMap_cons, rpEval_append, ← rpMulBSubOne, ih hxs]
    rw [rpEval_cons, add_mul, add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp
    | cons y ys ihy =>
      have hy : y.1 ≠ [] := hq y (by simp)
      have hys : ∀ z ∈ ys, z.1 ≠ [] := fun z hz => hq z (by simp [hz])
      conv_rhs => rw [rpEval_cons, mul_add]
      rw [List.flatMap_cons, rpEval_append, ihy hys]
      congr 1
      rw [rpEval_cons, rpEval_cons, rpEval_nil, add_zero]
      rw [mul_sub, mul_one, sub_mul, FPS.single_mul_single, mul_one, FPS.single_mul_single,
        FPS.single_mul_single, runsWord_mergeRuns_one x.1 y.1 hx hy,
        runsWord_mergeRuns_zero x.1 y.1 hx hy, single_neg_eq, ← sub_eq_add_neg]

def knownRaw (pastP pastQ : List RunPoly) (r : ℕ) : RunPoly :=
  let t1 := (List.range r).flatMap fun i =>
    rpMulA (pastP.getD i []) (pastQ.getD (r - 1 - i) [])
  let t2 := (List.range (r - 1)).flatMap fun k =>
    let i := k + 1
    rpMulBSubOne (pastP.getD i []) (pastQ.getD (r - i) [])
  t1 ++ t2

def knownPoly (pastP pastQ : List RunPoly) (r : ℕ) : RunPoly :=
  rpNorm (knownRaw pastP pastQ r)

theorem knownRaw_keys (pastP pastQ : List RunPoly) (r : ℕ) (hr : 1 ≤ r)
    (hp : ∀ i < r, ∀ x ∈ pastP.getD i [], x.1.length = i + 1)
    (hq : ∀ i < r, ∀ x ∈ pastQ.getD i [], x.1.length = i + 1) :
    ∀ x ∈ knownRaw pastP pastQ r, x.1.length = r + 1 := by
  intro z hz
  simp only [knownRaw, List.mem_append, List.mem_flatMap, List.mem_range] at hz
  rcases hz with ⟨i, hi, hmem⟩ | ⟨k, hk, hmem⟩
  · have hlen := rpMulA_keys _ _ i (r - 1 - i) (hp i hi) (hq (r - 1 - i) (by omega)) z hmem
    omega
  · have hlen := rpMulBSubOne_keys _ _ (k + 1) (r - (k + 1))
      (hp (k + 1) (by omega)) (hq (r - (k + 1)) (by omega)) z hmem
    omega

theorem knownPoly_keys (pastP pastQ : List RunPoly) (r : ℕ) (hr : 1 ≤ r)
    (hp : ∀ i < r, ∀ x ∈ pastP.getD i [], x.1.length = i + 1)
    (hq : ∀ i < r, ∀ x ∈ pastQ.getD i [], x.1.length = i + 1) :
    ∀ x ∈ knownPoly pastP pastQ r, x.1.length = r + 1 :=
  rpNorm_keys _ r (knownRaw_keys pastP pastQ r hr hp hq)

theorem rpCoeff_knownPoly (pastP pastQ : List RunPoly) (r : ℕ) (ns : List ℕ) :
    rpCoeff (knownPoly pastP pastQ r) ns = rpCoeff (knownRaw pastP pastQ r) ns :=
  rpCoeff_rpNorm _ ns

theorem rpEval_knownPoly {P Q : FPS AB ℤ} (pastP pastQ : List RunPoly) (r : ℕ) (hr : 1 ≤ r)
    (hp_keys : ∀ i < r, ∀ x ∈ pastP.getD i [], x.1.length = i + 1)
    (hq_keys : ∀ i < r, ∀ x ∈ pastQ.getD i [], x.1.length = i + 1)
    (hp_eq : ∀ i < r, aLayer P i = rpEval (pastP.getD i []))
    (hq_eq : ∀ i < r, aLayer Q i = rpEval (pastQ.getD i [])) :
    rpEval (knownPoly pastP pastQ r) =
      (∑ i ∈ Finset.range r, aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i)) +
      (∑ i ∈ Finset.Ico 1 r, aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i)) := by
  have hk := knownRaw_keys pastP pastQ r hr hp_keys hq_keys
  rw [knownPoly, rpEval_rpNorm _ hk, knownRaw, rpEval_append]
  have hflat : ∀ (L : List ℕ) (f : ℕ → RunPoly),
      rpEval (L.flatMap f) = (L.map (fun i => rpEval (f i))).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons a as ih => simp [rpEval_append, ih]
  congr 1
  · rw [hflat]
    have hgen : ∀ n ≤ r,
        (List.map (fun i => rpEval (rpMulA (pastP.getD i []) (pastQ.getD (r - 1 - i) [])))
          (List.range n)).sum =
          ∑ i ∈ Finset.range n, aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ihn (by omega), Finset.sum_range_succ]
        congr 1
        have hp_ne : ∀ x ∈ pastP.getD n [], x.1 ≠ [] := fun x hx => by
          have := hp_keys n (by omega) x hx; intro h0; simp [h0] at this
        have hq_ne : ∀ y ∈ pastQ.getD (r - 1 - n) [], y.1 ≠ [] := fun y hy => by
          have := hq_keys (r - 1 - n) (by omega) y hy; intro h0; simp [h0] at this
        rw [rpEval_rpMulA _ _ hp_ne hq_ne, hp_eq n (by omega), hq_eq (r - 1 - n) (by omega)]
    exact hgen r le_rfl
  · rw [hflat]
    have hgen : ∀ n ≤ r - 1,
        (List.map (fun k => rpEval (rpMulBSubOne (pastP.getD (k + 1) []) (pastQ.getD (r - (k + 1)) [])))
          (List.range n)).sum =
          ∑ k ∈ Finset.range n, aLayer P (k + 1) * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - (k + 1)) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ihn (by omega), Finset.sum_range_succ]
        congr 1
        have hp_ne : ∀ x ∈ pastP.getD (n + 1) [], x.1 ≠ [] := fun x hx => by
          have := hp_keys (n + 1) (by omega) x hx; intro h0; simp [h0] at this
        have hq_ne : ∀ y ∈ pastQ.getD (r - (n + 1)) [], y.1 ≠ [] := fun y hy => by
          have := hq_keys (r - (n + 1)) (by omega) y hy; intro h0; simp [h0] at this
        rw [rpEval_rpMulBSubOne _ _ hp_ne hq_ne, hp_eq (n + 1) (by omega), hq_eq (r - (n + 1)) (by omega)]
    rw [hgen (r - 1) le_rfl]
    have hIco : Finset.Ico 1 r = (Finset.range (r - 1)).image (· + 1) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIco, Finset.sum_image (fun a _ b _ h => by omega)]

theorem aLayer_char_eq_rank {C : Set (List AB)} {P Q : FPS AB ℤ}
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q) {r : ℕ} (hr : 1 ≤ r) :
    aLayer (FPS.char C : FPS AB ℤ) r =
      aLayer P r * ((FPS.single [AB.b] 1 - 1) * aLayer Q 0) +
      (aLayer P 0 * (FPS.single [AB.b] 1 - 1)) * aLayer Q r +
      ((∑ i ∈ Finset.range r, aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i)) +
       (∑ i ∈ Finset.Ico 1 r, aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i))) := by
  have hl : aLayer (FPS.char C - 1 : FPS AB ℤ) r = aLayer (FPS.char C : FPS AB ℤ) r := by
    rw [aLayer_sub, aLayer_one_pos hr, sub_zero]
  rw [← hl, heq, aLayer_mul]
  have halpha_gt : ∀ k : ℕ, 1 < k → aLayer (FPS.alpha AB - 1 : FPS AB ℤ) k = 0 := by
    intro k hk
    ext w
    rw [aLayer_coeff, zero_coeff]
    split_ifs with haw
    · rw [sub_coeff, FPS.alpha_coeff, one_coeff]
      rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
      · simp at haw; omega
      · cases c <;> simp at haw <;> omega
      · simp
    · rfl
  have hterm : ∀ i ∈ Finset.range (r + 1),
      aLayer (P * (FPS.alpha AB - 1)) i * aLayer Q (r - i) =
        (if i = 0 then 0 else aLayer P (i - 1) * FPS.single [AB.a] 1 * aLayer Q (r - i)) +
        aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i) := by
    intro i _
    rw [aLayer_mul]
    cases i with
    | zero =>
      rw [Finset.sum_range_one, Nat.sub_zero, aLayer_alpha_sub_one_zero]
      simp
    | succ i' =>
      have hsub : {i', i' + 1} ⊆ Finset.range (i' + 2) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [Finset.mem_range]
        rcases ht with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub (fun t ht hnot => by
        rw [Finset.mem_range] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [halpha_gt (i' + 1 - t) (by omega), mul_zero])]
      rw [Finset.sum_pair (by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
        aLayer_alpha_sub_one_one, aLayer_alpha_sub_one_zero, show i' + 1 - i' = 1 by omega]
      rw [add_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum1 : (∑ i ∈ Finset.range (r + 1),
      (if i = 0 then 0 else aLayer P (i - 1) * FPS.single [AB.a] 1 * aLayer Q (r - i))) =
      ∑ i ∈ Finset.range r, aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show r - (x + 1) = r - 1 - x by omega]
  have hsum2 : (∑ i ∈ Finset.range (r + 1),
      aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i)) =
      aLayer P 0 * (FPS.single [AB.b] 1 - 1) * aLayer Q r +
      (∑ i ∈ Finset.Ico 1 r, aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i)) +
      aLayer P r * (FPS.single [AB.b] 1 - 1) * aLayer Q 0 := by
    rw [Finset.sum_range_succ']
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs =>
      arg 1
      rw [hr1, Finset.sum_range_succ]
    have hIco : Finset.Ico 1 r = (Finset.range (r - 1)).image (· + 1) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIco, Finset.sum_image (fun a _ b _ h => by omega)]
    rw [← hr1, Nat.sub_zero, Nat.sub_self]
    abel
  rw [hsum1, hsum2]
  simp only [mul_assoc]
  abel

end RunsWordAndPoly

section LayerCoeffFormulas

private theorem replicate_b_count_a' (k : ℕ) : aCount (List.replicate k AB.b) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem aLayer_mul_aZero_coeff (F H : FPS AB ℤ) (r : ℕ)
    (hH : ∀ u, aCount u ≠ 0 → H.coeff u = 0)
    (i : ℕ) (mid : List ℕ) (hmid : mid.length + 1 = r) (j : ℕ) :
    (aLayer F r * H).coeff (runsWord (i :: mid ++ [j])) =
      ∑ k ∈ Finset.range (j + 1),
        F.coeff (runsWord (i :: mid ++ [k])) * H.coeff (List.replicate (j - k) AB.b) := by
  let u := runsWord (i :: mid)
  let w := runsWord (i :: mid ++ [j])
  have hw_eq : w = u ++ [AB.a] ++ List.replicate j AB.b := runsWord_cons_mid_snoc i mid j
  have hlen : w.length = u.length + 1 + j := by
    rw [hw_eq, List.length_append, List.length_append, List.length_singleton, List.length_replicate]
  change (aLayer F r * H).coeff w = _
  rw [mul_coeff, Fin.sum_univ_eq_sum_range (fun t => (aLayer F r).coeff (w.take t) * H.coeff (w.drop t)), hlen]
  let S : Finset ℕ := (Finset.range (j + 1)).image (fun k => u.length + 1 + k)
  have hsub : S ⊆ Finset.range (u.length + 1 + j + 1) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub (fun t ht hnot => by
    rw [Finset.mem_range] at ht
    have hle : t ≤ u.length := by
      by_contra hgt
      apply hnot
      refine Finset.mem_image.mpr ⟨t - (u.length + 1), ?_, by omega⟩
      rw [Finset.mem_range]; omega
    have hdrop_a : aCount (w.drop t) ≠ 0 := by
      have hdrop_eq : w.drop t = u.drop t ++ [AB.a] ++ List.replicate j AB.b := by
        rw [hw_eq, List.append_assoc, List.drop_append_of_le_length hle, List.append_assoc]
      rw [hdrop_eq]
      simp [aCount, List.count_append]
    rw [hH _ hdrop_a, mul_zero])]
  rw [Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkj : k ≤ j := by omega
  have htake : w.take (u.length + 1 + k) = runsWord (i :: mid ++ [k]) := by
    rw [hw_eq, List.take_append, List.take_of_length_le (by simp)]
    rw [runsWord_cons_mid_snoc]
    simp [u, List.take_replicate, Nat.min_eq_left hkj]
  have hdrop : w.drop (u.length + 1 + k) = List.replicate (j - k) AB.b := by
    rw [hw_eq, List.drop_append, List.drop_of_length_le (by simp), List.nil_append]
    have hlen_ua : (u ++ [AB.a]).length = u.length + 1 := by simp
    rw [hlen_ua, Nat.add_sub_cancel_left, List.drop_replicate]
  have ha_take : aCount (runsWord (i :: mid ++ [k])) = r := by
    rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]
    exact hmid
  rw [htake, hdrop, aLayer_coeff, ite_eq_left ha_take]

theorem aZero_mul_aLayer_coeff (H G : FPS AB ℤ) (r : ℕ)
    (hH : ∀ u, aCount u ≠ 0 → H.coeff u = 0)
    (i : ℕ) (mid : List ℕ) (hmid : mid.length + 1 = r) (j : ℕ) :
    (H * aLayer G r).coeff (runsWord (i :: mid ++ [j])) =
      ∑ k ∈ Finset.range (i + 1),
        H.coeff (List.replicate k AB.b) * G.coeff (runsWord ((i - k) :: mid ++ [j])) := by
  let v := runsWord (mid ++ [j])
  let w := runsWord (i :: mid ++ [j])
  have hw_eq : w = List.replicate i AB.b ++ [AB.a] ++ v := runsWord_cons_mid_snoc_left i mid j
  have hlen : w.length = i + 1 + v.length := by
    rw [hw_eq, List.length_append, List.length_append, List.length_replicate, List.length_singleton]
  change (H * aLayer G r).coeff w = _
  rw [mul_coeff, Fin.sum_univ_eq_sum_range (fun t => H.coeff (w.take t) * (aLayer G r).coeff (w.drop t)), hlen]
  have hsub : Finset.range (i + 1) ⊆ Finset.range (i + 1 + v.length + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun k hk hnot => by
    rw [Finset.mem_range] at hk hnot
    have hk_ge : i + 1 ≤ k := by omega
    have htake_a : aCount (w.take k) ≠ 0 := by
      have hpre : List.replicate i AB.b ++ [AB.a] <+: w.take k := by
        refine ⟨v.take (k - (i + 1)), ?_⟩
        have h1 : (List.replicate i AB.b ++ [AB.a]).take k = List.replicate i AB.b ++ [AB.a] :=
          List.take_of_length_le (by simp; omega)
        rw [hw_eq, List.take_append, h1, List.length_append, List.length_replicate,
          List.length_singleton, List.append_assoc]
      rcases hpre with ⟨s, hs⟩
      rw [← hs]
      simp [aCount, List.count_append]
    rw [hH _ htake_a, zero_mul])]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hki : k ≤ i := by omega
  have htake : w.take k = List.replicate k AB.b := by
    rw [hw_eq, List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_replicate, Nat.min_eq_left hki]
  have hdrop : w.drop k = runsWord ((i - k) :: mid ++ [j]) := by
    rw [hw_eq, List.append_assoc, List.drop_append_of_le_length (by simp; omega),
      List.drop_replicate, ← List.append_assoc, runsWord_cons_mid_snoc_left]
  have ha_drop : aCount (runsWord ((i - k) :: mid ++ [j])) = r := by
    rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]
    exact hmid
  rw [htake, hdrop, aLayer_coeff, ite_eq_left ha_drop]

private theorem replicate_b_mul_single_b_coeff (k t : ℕ) :
    (FPS.single (List.replicate k AB.b) (1 : ℤ) * (FPS.single [AB.b] 1 - 1)).coeff
      (List.replicate t AB.b) = (if t = k + 1 then 1 else 0) - (if t = k then 1 else 0) := by
  rw [mul_sub, mul_one, sub_coeff, FPS.single_mul_single, FPS.single_coeff, FPS.single_coeff]
  have hrep : List.replicate k AB.b ++ [AB.b] = List.replicate (k + 1) AB.b :=
    List.replicate_succ'.symm
  rw [hrep]
  simp

private theorem single_b_mul_replicate_b_coeff (k t : ℕ) :
    ((FPS.single [AB.b] (1 : ℤ) - 1) * FPS.single (List.replicate k AB.b) 1).coeff
      (List.replicate t AB.b) = (if t = k + 1 then 1 else 0) - (if t = k then 1 else 0) := by
  rw [sub_mul, one_mul, sub_coeff, FPS.single_mul_single, FPS.single_coeff, FPS.single_coeff]
  have hrep : [AB.b] ++ List.replicate k AB.b = List.replicate (k + 1) AB.b :=
    List.replicate_succ.symm
  rw [hrep]
  simp

private theorem pure_b_aCount_ne_zero (k : ℕ) (u : List AB) (hu : aCount u ≠ 0) :
    (FPS.single (List.replicate k AB.b) (1 : ℤ) * (FPS.single [AB.b] 1 - 1)).coeff u = 0 ∧
    ((FPS.single [AB.b] (1 : ℤ) - 1) * FPS.single (List.replicate k AB.b) 1).coeff u = 0 := by
  have hrep1 : List.replicate k AB.b ++ [AB.b] = List.replicate (k + 1) AB.b :=
    List.replicate_succ'.symm
  have hrep2 : [AB.b] ++ List.replicate k AB.b = List.replicate (k + 1) AB.b :=
    List.replicate_succ.symm
  have hne : ∀ m : ℕ, u ≠ List.replicate m AB.b := fun m h => by
    rw [h, replicate_b_count_a'] at hu; exact hu rfl
  constructor
  · rw [mul_sub, mul_one, sub_coeff, FPS.single_mul_single, hrep1,
      FPS.single_coeff_of_ne (hne (k + 1)), FPS.single_coeff_of_ne (hne k), sub_zero]
  · rw [sub_mul, one_mul, sub_coeff, FPS.single_mul_single, hrep2,
      FPS.single_coeff_of_ne (hne (k + 1)), FPS.single_coeff_of_ne (hne k), sub_zero]

theorem step_poly_coeff_one (j : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (j + 1),
      f k * ((if j - k = 1 then (1 : ℤ) else 0) - (if j - k = 0 then 1 else 0)) =
    (if 1 ≤ j then f (j - 1) else 0) - f j := by
  cases j with
  | zero => simp
  | succ j' =>
    have hsub : {j', j' + 1} ⊆ Finset.range (j' + 2) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_range]; rcases ht with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub (fun k hk hnot => by
      rw [Finset.mem_range] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h1 : j' + 1 - k ≠ 1 := by omega
      have h0 : j' + 1 - k ≠ 0 := by omega
      simp [h1, h0])]
    rw [Finset.sum_pair (by omega)]
    simp [show j' + 1 - j' = 1 by omega]
    ring

theorem step_poly_coeff_two (j : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (j + 1),
      f k * (((if j - k = 1 then (1 : ℤ) else 0) - (if j - k = 0 then 1 else 0)) +
             ((if j - k = 2 then (1 : ℤ) else 0) - (if j - k = 1 then 1 else 0))) =
    (if 2 ≤ j then f (j - 2) else 0) - f j := by
  have hsimp : ∀ k : ℕ,
      (((if j - k = 1 then (1 : ℤ) else 0) - (if j - k = 0 then 1 else 0)) +
       ((if j - k = 2 then (1 : ℤ) else 0) - (if j - k = 1 then 1 else 0))) =
      (if j - k = 2 then (1 : ℤ) else 0) - (if j - k = 0 then 1 else 0) := fun k => by ring
  simp_rw [hsimp]
  rcases j with _ | _ | j'
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  · have hsub : {j', j' + 2} ⊆ Finset.range (j' + 3) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_range]; rcases ht with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub (fun k hk hnot => by
      rw [Finset.mem_range] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h2 : j' + 2 - k ≠ 2 := by omega
      have h0 : j' + 2 - k ≠ 0 := by omega
      simp [h2, h0])]
    rw [Finset.sum_pair (by omega)]
    simp [show j' + 2 - j' = 2 by omega]
    ring

theorem step_poly_coeff_m4_q (j : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (j + 1),
      f k * (((if j - k = 1 then (1 : ℤ) else 0) - (if j - k = 0 then 1 else 0)) +
             ((if j - k = 3 then (1 : ℤ) else 0) - (if j - k = 2 then 1 else 0))) =
    (if 3 ≤ j then f (j - 3) else 0) - (if 2 ≤ j then f (j - 2) else 0) +
    (if 1 ≤ j then f (j - 1) else 0) - f j := by
  rcases j with _ | _ | _ | j'
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp; ring
  · have hsub : {j', j' + 1, j' + 2, j' + 3} ⊆ Finset.range (j' + 4) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_range]; rcases ht with rfl | rfl | rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub (fun k hk hnot => by
      rw [Finset.mem_range] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : j' + 3 - k ≠ 0 := by omega
      have h1 : j' + 3 - k ≠ 1 := by omega
      have h2 : j' + 3 - k ≠ 2 := by omega
      have h3 : j' + 3 - k ≠ 3 := by omega
      simp [h0, h1, h2, h3])]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    simp [show j' + 3 - j' = 3 by omega, show j' + 3 - (j' + 1) = 2 by omega,
      show j' + 3 - (j' + 2) = 1 by omega]
    ring

end LayerCoeffFormulas

section FlowGraphAndSolver

structure FlowEdge where
  tail : ℕ × ℕ
  head : ℕ × ℕ
  isQ : Bool
  isTop : Bool
  deriving DecidableEq, Repr

structure FlowStep where
  leaf : ℕ × ℕ
  other : ℕ × ℕ
  edge : FlowEdge
  deriving DecidableEq, Repr

structure BlockGraph where
  vertices : List (ℕ × ℕ)
  edges : List FlowEdge
  parts : List (List (ℕ × ℕ))
  fixed : Option FlowEdge
  order : List FlowStep
  deriving DecidableEq, Repr, Inhabited

def edgeFlow (edges : List FlowEdge) (w : FlowEdge → ℤ) (v : ℕ × ℕ) : ℤ :=
  (edges.map fun ed => (if ed.head == v then w ed else 0) - (if ed.tail == v then w ed else 0)).sum

def validOrder (fixed : Option FlowEdge) : List FlowStep → Bool
  | [] => true
  | st :: rest =>
    st.leaf != st.other &&
    ((st.leaf == st.edge.head && st.other == st.edge.tail) ||
     (st.leaf == st.edge.tail && st.other == st.edge.head)) &&
    fixed != some st.edge &&
    rest.all (fun st' => st'.edge != st.edge && st'.edge.tail != st.leaf && st'.edge.head != st.leaf) &&
    validOrder fixed rest

def expectedVertices (cap inner : ℕ) : List (ℕ × ℕ) :=
  (List.range (cap + 1 - inner)).flatMap fun i =>
    (List.range (cap + 1 - inner - i)).map fun j => (i, j)

def expectedEdges (d e ps qs cap inner : ℕ) : List FlowEdge :=
  (expectedVertices cap inner).flatMap fun (i, j) =>
    let deg := i + j + inner
    (if deg ≤ d then [⟨(i, j), (i, j + qs), false, deg == d⟩] else []) ++
    (if deg ≤ e then [⟨(i, j), (i + ps, j), true, deg == e⟩] else [])

def validBlockGraph (d e ps qs cap inner : ℕ) (g : BlockGraph) : Bool :=
  g.vertices == expectedVertices cap inner &&
  g.edges == expectedEdges d e ps qs cap inner &&
  g.parts.flatten.Nodup &&
  g.vertices.all (fun v => v ∈ g.parts.flatten) &&
  g.parts.flatten.all (fun v => v ∈ g.vertices) &&
  g.edges.all (fun ed => ed.tail ∈ g.vertices && ed.head ∈ g.vertices) &&
  g.parts.all (fun pt => g.edges.all (fun ed => (ed.head ∈ pt) == (ed.tail ∈ pt))) &&
  (match g.fixed with
   | none => true
   | some fed => fed ∈ g.edges && fed.isTop && fed.tail != fed.head) &&
  g.edges.all (fun ed => (g.fixed == some ed) || ed ∈ g.order.map (·.edge)) &&
  g.order.all (fun st => st.edge ∈ g.edges) &&
  validOrder g.fixed g.order

def bgCap3 : List BlockGraph := [
  -- inner = 0
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)], [⟨(0, 0), (0, 1), false, false⟩, ⟨(0, 0), (2, 0), true, false⟩, ⟨(0, 1), (0, 2), false, true⟩, ⟨(0, 1), (2, 1), true, true⟩, ⟨(1, 0), (1, 1), false, true⟩, ⟨(1, 0), (3, 0), true, true⟩], [[(0, 0), (0, 1), (0, 2), (2, 0), (2, 1)], [(0, 3)], [(1, 0), (1, 1), (3, 0)], [(1, 2)]], none, [⟨(0, 2), (0, 1), ⟨(0, 1), (0, 2), false, true⟩⟩, ⟨(1, 1), (1, 0), ⟨(1, 0), (1, 1), false, true⟩⟩, ⟨(1, 0), (3, 0), ⟨(1, 0), (3, 0), true, true⟩⟩, ⟨(2, 0), (0, 0), ⟨(0, 0), (2, 0), true, false⟩⟩, ⟨(0, 0), (0, 1), ⟨(0, 0), (0, 1), false, false⟩⟩, ⟨(0, 1), (2, 1), ⟨(0, 1), (2, 1), true, true⟩⟩]⟩,
  -- inner = 1
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], [⟨(0, 0), (0, 1), false, true⟩, ⟨(0, 0), (2, 0), true, true⟩], [[(0, 0), (0, 1), (2, 0)], [(0, 2)], [(1, 0)], [(1, 1)]], none, [⟨(0, 1), (0, 0), ⟨(0, 0), (0, 1), false, true⟩⟩, ⟨(0, 0), (2, 0), ⟨(0, 0), (2, 0), true, true⟩⟩]⟩,
  -- inner = 2
  ⟨[(0, 0), (0, 1), (1, 0)], [], [[(0, 0)], [(0, 1)], [(1, 0)]], none, []⟩,
  -- inner = 3
  ⟨[(0, 0)], [], [[(0, 0)]], none, []⟩
]

def bg21 : List BlockGraph := [
  -- inner = 0
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)], [⟨(0, 0), (0, 1), false, false⟩, ⟨(0, 0), (2, 0), true, false⟩, ⟨(0, 1), (0, 2), false, false⟩, ⟨(0, 1), (2, 1), true, true⟩, ⟨(0, 2), (0, 3), false, true⟩, ⟨(1, 0), (1, 1), false, false⟩, ⟨(1, 0), (3, 0), true, true⟩, ⟨(1, 1), (1, 2), false, true⟩, ⟨(2, 0), (2, 1), false, true⟩], [[(0, 0), (0, 1), (0, 2), (0, 3), (2, 0), (2, 1)], [(0, 4)], [(1, 0), (1, 1), (1, 2), (3, 0)], [(1, 3)], [(2, 2)], [(3, 1)], [(4, 0)]], some ⟨(0, 1), (2, 1), true, true⟩, [⟨(0, 3), (0, 2), ⟨(0, 2), (0, 3), false, true⟩⟩, ⟨(0, 2), (0, 1), ⟨(0, 1), (0, 2), false, false⟩⟩, ⟨(0, 1), (0, 0), ⟨(0, 0), (0, 1), false, false⟩⟩, ⟨(0, 0), (2, 0), ⟨(0, 0), (2, 0), true, false⟩⟩, ⟨(1, 2), (1, 1), ⟨(1, 1), (1, 2), false, true⟩⟩, ⟨(1, 1), (1, 0), ⟨(1, 0), (1, 1), false, false⟩⟩, ⟨(1, 0), (3, 0), ⟨(1, 0), (3, 0), true, true⟩⟩, ⟨(2, 0), (2, 1), ⟨(2, 0), (2, 1), false, true⟩⟩]⟩,
  -- inner = 1
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)], [⟨(0, 0), (0, 1), false, false⟩, ⟨(0, 0), (2, 0), true, true⟩, ⟨(0, 1), (0, 2), false, true⟩, ⟨(1, 0), (1, 1), false, true⟩], [[(0, 0), (0, 1), (0, 2), (2, 0)], [(0, 3)], [(1, 0), (1, 1)], [(1, 2)], [(2, 1)], [(3, 0)]], none, [⟨(0, 2), (0, 1), ⟨(0, 1), (0, 2), false, true⟩⟩, ⟨(0, 1), (0, 0), ⟨(0, 0), (0, 1), false, false⟩⟩, ⟨(0, 0), (2, 0), ⟨(0, 0), (2, 0), true, true⟩⟩, ⟨(1, 0), (1, 1), ⟨(1, 0), (1, 1), false, true⟩⟩]⟩,
  -- inner = 2
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], [⟨(0, 0), (0, 1), false, true⟩], [[(0, 0), (0, 1)], [(0, 2)], [(1, 0)], [(1, 1)], [(2, 0)]], none, [⟨(0, 0), (0, 1), ⟨(0, 0), (0, 1), false, true⟩⟩]⟩,
  -- inner = 3
  ⟨[(0, 0), (0, 1), (1, 0)], [], [[(0, 0)], [(0, 1)], [(1, 0)]], none, []⟩,
  -- inner = 4
  ⟨[(0, 0)], [], [[(0, 0)]], none, []⟩
]

def bg12 : List BlockGraph := [
  -- inner = 0
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)], [⟨(0, 0), (0, 2), false, false⟩, ⟨(0, 0), (1, 0), true, false⟩, ⟨(0, 1), (0, 3), false, true⟩, ⟨(0, 1), (1, 1), true, false⟩, ⟨(0, 2), (1, 2), true, true⟩, ⟨(1, 0), (1, 2), false, true⟩, ⟨(1, 0), (2, 0), true, false⟩, ⟨(1, 1), (2, 1), true, true⟩, ⟨(2, 0), (3, 0), true, true⟩], [[(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (3, 0)], [(0, 1), (0, 3), (1, 1), (2, 1)], [(0, 4)], [(1, 3)], [(2, 2)], [(3, 1)], [(4, 0)]], some ⟨(0, 2), (1, 2), true, true⟩, [⟨(0, 2), (0, 0), ⟨(0, 0), (0, 2), false, false⟩⟩, ⟨(0, 0), (1, 0), ⟨(0, 0), (1, 0), true, false⟩⟩, ⟨(0, 3), (0, 1), ⟨(0, 1), (0, 3), false, true⟩⟩, ⟨(0, 1), (1, 1), ⟨(0, 1), (1, 1), true, false⟩⟩, ⟨(1, 1), (2, 1), ⟨(1, 1), (2, 1), true, true⟩⟩, ⟨(1, 2), (1, 0), ⟨(1, 0), (1, 2), false, true⟩⟩, ⟨(1, 0), (2, 0), ⟨(1, 0), (2, 0), true, false⟩⟩, ⟨(2, 0), (3, 0), ⟨(2, 0), (3, 0), true, true⟩⟩]⟩,
  -- inner = 1
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)], [⟨(0, 0), (0, 2), false, true⟩, ⟨(0, 0), (1, 0), true, false⟩, ⟨(0, 1), (1, 1), true, true⟩, ⟨(1, 0), (2, 0), true, true⟩], [[(0, 0), (0, 2), (1, 0), (2, 0)], [(0, 1), (1, 1)], [(0, 3)], [(1, 2)], [(2, 1)], [(3, 0)]], none, [⟨(0, 1), (1, 1), ⟨(0, 1), (1, 1), true, true⟩⟩, ⟨(0, 2), (0, 0), ⟨(0, 0), (0, 2), false, true⟩⟩, ⟨(0, 0), (1, 0), ⟨(0, 0), (1, 0), true, false⟩⟩, ⟨(1, 0), (2, 0), ⟨(1, 0), (2, 0), true, true⟩⟩]⟩,
  -- inner = 2
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], [⟨(0, 0), (1, 0), true, true⟩], [[(0, 0), (1, 0)], [(0, 1)], [(0, 2)], [(1, 1)], [(2, 0)]], none, [⟨(0, 0), (1, 0), ⟨(0, 0), (1, 0), true, true⟩⟩]⟩,
  -- inner = 3
  ⟨[(0, 0), (0, 1), (1, 0)], [], [[(0, 0)], [(0, 1)], [(1, 0)]], none, []⟩,
  -- inner = 4
  ⟨[(0, 0)], [], [[(0, 0)]], none, []⟩
]

private theorem bgCap3_valid :
    (List.range 4).all (fun k => validBlockGraph 1 1 2 1 3 k (bgCap3.getD k default)) = true := by
  decide +kernel

private theorem bg21_valid :
    (List.range 5).all (fun k => validBlockGraph 2 1 2 1 4 k (bg21.getD k default)) = true := by
  decide +kernel

private theorem bg12_valid :
    (List.range 5).all (fun k => validBlockGraph 1 2 1 2 4 k (bg12.getD k default)) = true := by
  decide +kernel

def listProduct {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (listProduct xss).map (x :: ·)

theorem mem_listProduct {α : Type*} {L : List (List α)} {xs : List α}
    (hlen : xs.length = L.length) (hmem : ∀ i (hi : i < L.length), xs[i]'(by omega) ∈ L[i]'hi) :
    xs ∈ listProduct L := by
  induction L generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [listProduct]
    | cons _ _ => simp at hlen
  | cons A As ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs' =>
      simp only [listProduct, List.mem_flatMap, List.mem_map]
      refine ⟨x, hmem 0 (by simp), xs', ih (by simpa using hlen) (fun i hi => hmem (i + 1) (by simpa using hi)), rfl⟩

def pairCoeff (L : List ((ℕ × ℕ) × ℤ)) (v : ℕ × ℕ) : ℤ :=
  L.foldr (fun x acc => if x.1 == v then x.2 + acc else acc) 0

@[simp]
theorem pairCoeff_nil (v : ℕ × ℕ) : pairCoeff [] v = 0 := rfl

@[simp]
theorem pairCoeff_cons (x : (ℕ × ℕ) × ℤ) (xs : List ((ℕ × ℕ) × ℤ)) (v : ℕ × ℕ) :
    pairCoeff (x :: xs) v = (if x.1 == v then x.2 else 0) + pairCoeff xs v := by
  dsimp [pairCoeff]
  split_ifs <;> ring

def elimOrder (order : List FlowStep) (remAcc : List ((ℕ × ℕ) × ℤ))
    (accP accQ : List ((ℕ × ℕ) × ℤ)) :
    Option (List ((ℕ × ℕ) × ℤ) × List ((ℕ × ℕ) × ℤ)) :=
  match order with
  | [] => some (accP, accQ)
  | st :: rest =>
    let r := pairCoeff remAcc st.leaf
    let coeff := if st.leaf == st.edge.head then r else -r
    if st.edge.isTop && !(coeff == 0 || coeff == 1) then none
    else
      let remAcc' := if r == 0 then remAcc else (st.other, r) :: (st.leaf, -r) :: remAcc
      let accP' := if !st.edge.isQ && coeff != 0 then (st.edge.tail, coeff) :: accP else accP
      let accQ' := if st.edge.isQ && coeff != 0 then (st.edge.tail, coeff) :: accQ else accQ
      elimOrder rest remAcc' accP' accQ'

def solveBlockM2 (g : BlockGraph) (must may : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℤ) :
    List (List ((ℕ × ℕ) × ℤ) × List ((ℕ × ℕ) × ℤ) × List (ℕ × ℕ)) :=
  let partChoices : Option (List (List (List (ℕ × ℕ)))) :=
    g.parts.foldr (fun part accOpt =>
      match accOpt with
      | none => none
      | some acc =>
        let total := (part.map f).sum
        let mandatory := part.filter must
        let optional := part.filter (fun v => !must v && may v)
        if total < (mandatory.length : ℤ) ||
            ((mandatory.length + optional.length : ℕ) : ℤ) < total then none
        else
          let k := total.toNat - mandatory.length
          let cs := (combSublists k optional).map (mandatory ++ ·)
          some (cs :: acc)) (some [])
  match partChoices with
  | none => []
  | some pcs =>
    let fNegList : List ((ℕ × ℕ) × ℤ) := g.vertices.filterMap fun v =>
      let fv := f v
      if fv == 0 then none else some (v, -fv)
    (listProduct pcs).flatMap fun supParts =>
      let visited := supParts.flatten
      let rem0List : List ((ℕ × ℕ) × ℤ) := visited.map (·, (1 : ℤ)) ++ fNegList
      let vals : List ℤ := match g.fixed with | none => [0] | some _ => [0, 1]
      vals.filterMap fun val =>
        let rem1List : List ((ℕ × ℕ) × ℤ) := match g.fixed with
          | none => rem0List
          | some fed =>
            if val == 0 then rem0List
            else (fed.tail, val) :: (fed.head, -val) :: rem0List
        let accP0 := match g.fixed with
          | some fed => if !fed.isQ && val != 0 then [(fed.tail, val)] else []
          | none => []
        let accQ0 := match g.fixed with
          | some fed => if fed.isQ && val != 0 then [(fed.tail, val)] else []
          | none => []
        match elimOrder g.order rem1List accP0 accQ0 with
        | none => none
        | some (pList, qList) => some (pList, qList, visited)

theorem mem_expectedVertices_iff (cap inner : ℕ) (v : ℕ × ℕ) :
    v ∈ expectedVertices cap inner ↔ v.1 + v.2 + inner ≤ cap := by
  simp only [expectedVertices, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; omega
  · intro hv; exact ⟨v.1, by omega, v.2, by omega, rfl⟩

theorem expectedVertices_nodup (cap inner : ℕ) : (expectedVertices cap inner).Nodup := by
  dsimp only [expectedVertices]
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    refine List.nodup_range.map ?_
    intro j₁ j₂ h; injection h
  · refine List.nodup_range.pairwise_of_forall_ne ?_
    intro i₁ _ i₂ _ hne p hp₁ hp₂
    simp only [List.mem_map, List.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, h⟩
    injection h with h1 _
    exact hne h1.symm

theorem expectedEdges_nodup (d e ps qs cap inner : ℕ) (hps : 0 < ps) (hqs : 0 < qs) :
    (expectedEdges d e ps qs cap inner).Nodup := by
  let _ := hps
  let _ := hqs
  dsimp only [expectedEdges]
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨i, j⟩ _
    dsimp only
    by_cases hd : i + j + inner ≤ d <;> by_cases he : i + j + inner ≤ e <;> simp [hd, he]
  · refine (expectedVertices_nodup cap inner).pairwise_of_forall_ne ?_
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne ed hed₁ hed₂
    dsimp only at hed₁ hed₂
    have htail₁ : ed.tail = (i₁, j₁) := by
      simp only [List.mem_append] at hed₁
      rcases hed₁ with h | h <;> split_ifs at h <;> simp at h <;> subst h <;> rfl
    have htail₂ : ed.tail = (i₂, j₂) := by
      simp only [List.mem_append] at hed₂
      rcases hed₂ with h | h <;> split_ifs at h <;> simp at h <;> subst h <;> rfl
    exact hne (htail₁.symm.trans htail₂)

private theorem sum_ite_eq_nodup {α : Type*} [BEq α] [LawfulBEq α] (L : List α) (hL : L.Nodup)
    (u : α) (c : ℤ) :
    (L.map (fun v => if u == v then c else 0)).sum = if u ∈ L then c else 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxs : xs.Nodup := (List.nodup_cons.mp hL).2
    have hx_not : x ∉ xs := (List.nodup_cons.mp hL).1
    rw [List.map_cons, List.sum_cons, ih hxs]
    by_cases hux : u = x
    · subst hux
      simp [hx_not]
    · have hbeq : (u == x) = false := beq_false_of_ne hux
      simp [hbeq, hux]

private theorem list_map_add_sum {α : Type*} (L : List α) (f g : α → ℤ) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private theorem list_map_sub_sum {α : Type*} (L : List α) (f g : α → ℤ) :
    (L.map (fun x => f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private theorem sum_edgeFlow_over_part (pt : List (ℕ × ℕ)) (hpt : pt.Nodup)
    (edges : List FlowEdge) (w : FlowEdge → ℤ)
    (hpart : ∀ ed ∈ edges, (ed.head ∈ pt) = (ed.tail ∈ pt)) :
    (pt.map (edgeFlow edges w)).sum = 0 := by
  induction edges with
  | nil =>
    have hz : ∀ L : List (ℕ × ℕ), (L.map (edgeFlow [] w)).sum = 0 := fun L => by
      induction L with
      | nil => simp
      | cons _ _ ihL => simp [edgeFlow, ihL]
    exact hz pt
  | cons ed rest ih =>
    have hsplit : ∀ v : ℕ × ℕ, edgeFlow (ed :: rest) w v =
        ((if ed.head == v then w ed else 0) - (if ed.tail == v then w ed else 0)) +
          edgeFlow rest w v := fun v => by
      dsimp [edgeFlow]; rw [List.map_cons, List.sum_cons]
    have hmap : pt.map (edgeFlow (ed :: rest) w) = pt.map (fun v =>
        ((if ed.head == v then w ed else 0) - (if ed.tail == v then w ed else 0)) +
          edgeFlow rest w v) := List.map_congr_left fun v _ => hsplit v
    rw [hmap, list_map_add_sum, list_map_sub_sum,
      sum_ite_eq_nodup pt hpt ed.head (w ed),
      sum_ite_eq_nodup pt hpt ed.tail (w ed)]
    simp only [hpart ed List.mem_cons_self, sub_self, zero_add]
    exact ih (fun e he => hpart e (List.mem_cons_of_mem _ he))

private theorem edgeFlow_perm {L₁ L₂ : List FlowEdge} (hperm : L₁.Perm L₂)
    (w : FlowEdge → ℤ) (v : ℕ × ℕ) :
    edgeFlow L₁ w v = edgeFlow L₂ w v := by
  dsimp [edgeFlow]
  exact (hperm.map _).sum_eq

private theorem edgeFlow_eq_zero_of_ne {edges : List FlowEdge} {w : FlowEdge → ℤ} {v : ℕ × ℕ}
    (h : ∀ ed ∈ edges, ed.head ≠ v ∧ ed.tail ≠ v) :
    edgeFlow edges w v = 0 := by
  induction edges with
  | nil => rfl
  | cons ed rest ih =>
    obtain ⟨hh, ht⟩ := h ed List.mem_cons_self
    simp only [edgeFlow, List.map_cons, List.sum_cons, beq_false_of_ne hh, beq_false_of_ne ht]
    rw [sub_self, zero_add]
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

private theorem pairCoeff_append (L₁ L₂ : List ((ℕ × ℕ) × ℤ)) (v : ℕ × ℕ) :
    pairCoeff (L₁ ++ L₂) v = pairCoeff L₁ v + pairCoeff L₂ v := by
  induction L₁ with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private theorem pairCoeff_map_one_nodup {L : List (ℕ × ℕ)} (hL : L.Nodup) (v : ℕ × ℕ) :
    pairCoeff (L.map (·, (1 : ℤ))) v = if v ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxs := (List.nodup_cons.mp hL).2
    have hx := (List.nodup_cons.mp hL).1
    rw [List.map_cons, pairCoeff_cons, ih hxs]
    by_cases hv : v = x
    · subst hv; simp [hx]
    · have hbx : (x == v) = false := beq_false_of_ne (Ne.symm hv)
      simp [hbx, hv]

private theorem pairCoeff_filterMap_neg_nodup {L : List (ℕ × ℕ)} (hL : L.Nodup)
    (f : ℕ × ℕ → ℤ) (v : ℕ × ℕ) :
    pairCoeff (L.filterMap fun u => if f u == 0 then none else some (u, -f u)) v =
      if v ∈ L then -f v else 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxs := (List.nodup_cons.mp hL).2
    have hx := (List.nodup_cons.mp hL).1
    rw [List.filterMap_cons]
    by_cases hfx : f x == 0
    · rw [ite_eq_left hfx, ih hxs]
      have hfx0 : f x = 0 := eq_of_beq hfx
      by_cases hv : v = x
      · subst hv; simp [hx, hfx0]
      · simp [hv]
    · rw [ite_eq_right hfx, pairCoeff_cons, ih hxs]
      by_cases hv : v = x
      · subst hv; simp [hx]
      · have hbx : (x == v) = false := beq_false_of_ne (Ne.symm hv)
        simp [hbx, hv]

private theorem elimOrder_sound (fixed : Option FlowEdge) (order : List FlowStep)
    (hord : validOrder fixed order = true)
    (w : FlowEdge → ℤ)
    (htop : ∀ st ∈ order, st.edge.isTop = true → w st.edge = 0 ∨ w st.edge = 1)
    (remAcc accP accQ : List ((ℕ × ℕ) × ℤ))
    (hrem : ∀ v, pairCoeff remAcc v = edgeFlow (order.map (·.edge)) w v) :
    ∃ pList qList, elimOrder order remAcc accP accQ = some (pList, qList) ∧
      (∀ u, pairCoeff pList u =
        pairCoeff accP u + (((order.map (·.edge)).filter (fun ed => !ed.isQ && ed.tail == u)).map w).sum) ∧
      (∀ u, pairCoeff qList u =
        pairCoeff accQ u + (((order.map (·.edge)).filter (fun ed => ed.isQ && ed.tail == u)).map w).sum) ∧
      (∀ x ∈ pList, x ∈ accP ∨ ∃ st ∈ order, st.edge.isQ = false ∧ x.1 = st.edge.tail) ∧
      (∀ x ∈ qList, x ∈ accQ ∨ ∃ st ∈ order, st.edge.isQ = true ∧ x.1 = st.edge.tail) := by
  induction order generalizing remAcc accP accQ with
  | nil =>
    exact ⟨accP, accQ, rfl, fun u => by simp, fun u => by simp,
      fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩
  | cons st rest ih =>
    simp only [validOrder, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq, List.all_eq_true] at hord
    rcases hord with ⟨⟨⟨⟨hne_lo, hed_ends⟩, _⟩, hrest_cond⟩, hord_rest⟩
    have hrest_flow_leaf : edgeFlow (rest.map (·.edge)) w st.leaf = 0 := by
      refine edgeFlow_eq_zero_of_ne fun ed hed => ?_
      rcases List.mem_map.mp hed with ⟨st', hst', rfl⟩
      exact ⟨(hrest_cond st' hst').2, (hrest_cond st' hst').1.2⟩
    have hr_eq : pairCoeff remAcc st.leaf =
        (if st.edge.head == st.leaf then w st.edge else 0) -
          (if st.edge.tail == st.leaf then w st.edge else 0) := by
      rw [hrem st.leaf, List.map_cons, edgeFlow, List.map_cons, List.sum_cons]
      have hrest_sum : ((rest.map (·.edge)).map fun ed =>
          (if ed.head == st.leaf then w ed else 0) -
            (if ed.tail == st.leaf then w ed else 0)).sum = 0 := hrest_flow_leaf
      rw [hrest_sum, add_zero]
    have hcoeff_eq : (if st.leaf == st.edge.head then pairCoeff remAcc st.leaf else -pairCoeff remAcc st.leaf) =
        w st.edge := by
      rw [hr_eq]
      rcases hed_ends with ⟨hl, ho⟩ | ⟨hl, ho⟩
      · have hne : st.edge.tail ≠ st.leaf := by rw [← ho]; exact Ne.symm hne_lo
        simp [← hl, beq_false_of_ne hne]
      · have hne : st.edge.head ≠ st.leaf := by rw [← ho]; exact Ne.symm hne_lo
        simp [← hl, beq_false_of_ne hne, beq_false_of_ne (Ne.symm hne)]
    have htop_guard : (st.edge.isTop &&
        !((if st.leaf == st.edge.head then pairCoeff remAcc st.leaf else -pairCoeff remAcc st.leaf) == 0 ||
          (if st.leaf == st.edge.head then pairCoeff remAcc st.leaf else -pairCoeff remAcc st.leaf) == 1)) =
        false := by
      rw [hcoeff_eq]
      by_cases hst_top : st.edge.isTop = true
      · rcases htop st List.mem_cons_self hst_top with h0 | h1 <;> simp [*]
      · simp [hst_top]
    let r := pairCoeff remAcc st.leaf
    let coeff := if st.leaf == st.edge.head then r else -r
    let remAcc' := if r == 0 then remAcc else (st.other, r) :: (st.leaf, -r) :: remAcc
    let accP' := if !st.edge.isQ && coeff != 0 then (st.edge.tail, coeff) :: accP else accP
    let accQ' := if st.edge.isQ && coeff != 0 then (st.edge.tail, coeff) :: accQ else accQ
    have hrem' : ∀ v, pairCoeff remAcc' v = edgeFlow (rest.map (·.edge)) w v := by
      intro v
      have hupd : pairCoeff remAcc' v =
          (if st.other == v then r else 0) - (if st.leaf == v then r else 0) + pairCoeff remAcc v := by
        dsimp [remAcc']
        by_cases hr0 : r == 0
        · rw [ite_eq_left hr0]
          have hr0' : r = 0 := eq_of_beq hr0
          simp [hr0']
        · rw [ite_eq_right hr0, pairCoeff_cons, pairCoeff_cons]
          by_cases h1 : (st.other == v) = true <;> by_cases h2 : (st.leaf == v) = true <;>
            simp [h1, h2]
      rw [hupd, hrem v, List.map_cons, edgeFlow, List.map_cons, List.sum_cons]
      have hcancel : (if st.other == v then r else 0) - (if st.leaf == v then r else 0) +
          ((if st.edge.head == v then w st.edge else 0) -
            (if st.edge.tail == v then w st.edge else 0)) = 0 := by
        rcases hed_ends with ⟨hl, ho⟩ | ⟨hl, ho⟩
        · have hr_w : r = w st.edge := by
            have hne : st.edge.tail ≠ st.leaf := by rw [← ho]; exact Ne.symm hne_lo
            dsimp [r]; rw [hr_eq]; simp [← hl, beq_false_of_ne hne]
          rw [hr_w, ← hl, ← ho]
          ring
        · have hr_w : r = -w st.edge := by
            have hne : st.edge.head ≠ st.leaf := by rw [← ho]; exact Ne.symm hne_lo
            dsimp [r]; rw [hr_eq]; simp [← hl, beq_false_of_ne hne]
          rw [hr_w, ← hl, ← ho]
          by_cases h1 : (st.other == v) = true <;> by_cases h2 : (st.leaf == v) = true <;>
            simp [h1, h2]
      change (if st.other == v then r else 0) - (if st.leaf == v then r else 0) +
          (((if st.edge.head == v then w st.edge else 0) -
            (if st.edge.tail == v then w st.edge else 0)) +
           edgeFlow (rest.map (·.edge)) w v) = edgeFlow (rest.map (·.edge)) w v
      linarith
    obtain ⟨pList, qList, heq_elim, hP_eq, hQ_eq, hP_keys, hQ_keys⟩ :=
      ih hord_rest (fun st' hst' => htop st' (List.mem_cons_of_mem _ hst')) remAcc' accP' accQ' hrem'
    have heq_step : elimOrder (st :: rest) remAcc accP accQ = some (pList, qList) := by
      change (if st.edge.isTop && !(coeff == 0 || coeff == 1) then none
        else elimOrder rest remAcc' accP' accQ') = some (pList, qList)
      rw [htop_guard, ite_eq_right (by decide)]
      exact heq_elim
    refine ⟨pList, qList, heq_step, ?_, ?_, ?_, ?_⟩
    · intro u
      rw [hP_eq u, List.map_cons, List.filter_cons]
      have haccP_eq : pairCoeff accP' u =
          pairCoeff accP u + (if !st.edge.isQ && st.edge.tail == u then w st.edge else 0) := by
        dsimp [accP']
        by_cases hcond : (!st.edge.isQ && coeff != 0) = true
        · rw [ite_eq_left hcond, pairCoeff_cons]
          have hq : st.edge.isQ = false := by simpa using (Bool.and_eq_true_iff.mp hcond).1
          have hcw : coeff = w st.edge := hcoeff_eq
          simp [hq, hcw, add_comm]
        · rw [ite_eq_right hcond]
          by_cases hq : st.edge.isQ = false
          · have hc0 : coeff = 0 := by
              by_contra hnz
              exact hcond (Bool.and_eq_true_iff.mpr ⟨by simp [hq], bne_iff_ne.mpr hnz⟩)
            have hw0 : w st.edge = 0 := hcoeff_eq.symm.trans hc0
            simp [hq, hw0]
          · simp [hq]
      rw [haccP_eq]
      by_cases hf : (!st.edge.isQ && st.edge.tail == u) = true
      · have hf' : st.edge.isQ = false ∧ st.edge.tail = u := by simpa using hf
        simp [hf']; ring
      · have hf' : ¬(st.edge.isQ = false ∧ st.edge.tail = u) := by simpa using hf
        simp [hf]
    · intro u
      rw [hQ_eq u, List.map_cons, List.filter_cons]
      have haccQ_eq : pairCoeff accQ' u =
          pairCoeff accQ u + (if st.edge.isQ && st.edge.tail == u then w st.edge else 0) := by
        dsimp [accQ']
        by_cases hcond : (st.edge.isQ && coeff != 0) = true
        · rw [ite_eq_left hcond, pairCoeff_cons]
          have hq : st.edge.isQ = true := (Bool.and_eq_true_iff.mp hcond).1
          have hcw : coeff = w st.edge := hcoeff_eq
          simp [hq, hcw, add_comm]
        · rw [ite_eq_right hcond]
          by_cases hq : st.edge.isQ = true
          · have hc0 : coeff = 0 := by
              by_contra hnz
              exact hcond (Bool.and_eq_true_iff.mpr ⟨hq, bne_iff_ne.mpr hnz⟩)
            have hw0 : w st.edge = 0 := hcoeff_eq.symm.trans hc0
            simp [hq, hw0]
          · simp [hq]
      rw [haccQ_eq]
      by_cases hf : (st.edge.isQ && st.edge.tail == u) = true
      · have hf' : st.edge.isQ = true ∧ st.edge.tail = u := by simpa using hf
        simp [hf']; ring
      · have hf' : ¬(st.edge.isQ = true ∧ st.edge.tail = u) := by simpa using hf
        simp [hf]
    · intro x hx
      rcases hP_keys x hx with hx' | ⟨st', hst', hq', htx'⟩
      · dsimp [accP'] at hx'
        split_ifs at hx' with hcond
        · rcases List.mem_cons.mp hx' with rfl | hx_acc
          · refine Or.inr ⟨st, List.mem_cons_self, ?_, rfl⟩
            have h1 := (Bool.and_eq_true_iff.mp hcond).1
            simpa using h1
          · exact Or.inl hx_acc
        · exact Or.inl hx'
      · exact Or.inr ⟨st', List.mem_cons_of_mem _ hst', hq', htx'⟩
    · intro x hx
      rcases hQ_keys x hx with hx' | ⟨st', hst', hq', htx'⟩
      · dsimp [accQ'] at hx'
        split_ifs at hx' with hcond
        · rcases List.mem_cons.mp hx' with rfl | hx_acc
          · refine Or.inr ⟨st, List.mem_cons_self, ?_, rfl⟩
            exact (Bool.and_eq_true_iff.mp hcond).1
          · exact Or.inl hx_acc
        · exact Or.inl hx'
      · exact Or.inr ⟨st', List.mem_cons_of_mem _ hst', hq', htx'⟩

private theorem validOrder_nodup (fixed : Option FlowEdge) (order : List FlowStep)
    (hord : validOrder fixed order = true) :
    (order.map (·.edge)).Nodup ∧ ∀ st ∈ order, fixed ≠ some st.edge := by
  induction order with
  | nil => simp
  | cons st rest ih =>
    simp only [validOrder, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hord
    rcases hord with ⟨⟨⟨⟨_, _⟩, hfix⟩, hrest⟩, hord_rest⟩
    obtain ⟨hnd, hfix_rest⟩ := ih hord_rest
    constructor
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨st', hst', heq⟩
      exact (hrest st' hst').1.1 heq
    · intro st' hst'
      rcases List.mem_cons.mp hst' with rfl | hst_rest
      · exact hfix
      · exact hfix_rest st' hst_rest

private theorem list_perm_of_nodup_ext {α : Type*} [DecidableEq α] {L₁ L₂ : List α}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hext : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    L₁.Perm L₂ := by
  rw [List.perm_iff_count]
  intro x
  by_cases hx : x ∈ L₁
  · have hx2 : x ∈ L₂ := (hext x).mp hx
    have h1le := List.nodup_iff_count_le_one.mp h1 x
    have h1pos := List.count_pos_iff.mpr hx
    have h2le := List.nodup_iff_count_le_one.mp h2 x
    have h2pos := List.count_pos_iff.mpr hx2
    omega
  · have hx2 : x ∉ L₂ := fun h => hx ((hext x).mpr h)
    rw [List.count_eq_zero.mpr hx, List.count_eq_zero.mpr hx2]

private theorem expectedEdges_unique_tail {d e ps qs cap inner : ℕ}
    {ed₁ ed₂ : FlowEdge}
    (h1 : ed₁ ∈ expectedEdges d e ps qs cap inner)
    (h2 : ed₂ ∈ expectedEdges d e ps qs cap inner)
    (htail : ed₁.tail = ed₂.tail) (hisQ : ed₁.isQ = ed₂.isQ) : ed₁ = ed₂ := by
  simp only [expectedEdges, List.mem_flatMap, List.mem_append] at h1 h2
  rcases h1 with ⟨⟨i₁, j₁⟩, _, h1'⟩
  rcases h2 with ⟨⟨i₂, j₂⟩, _, h2'⟩
  rcases h1' with h1' | h1' <;> split_ifs at h1' <;> simp at h1' <;> subst h1' <;>
  (rcases h2' with h2' | h2' <;> split_ifs at h2' <;> simp at h2' <;> subst h2' <;>
    simp_all)

private theorem nodup_of_flatten_nodup {α : Type*} :
    ∀ (parts supParts : List (List α)),
      parts.flatten.Nodup →
      ∀ (hlen : supParts.length = parts.length),
      (∀ i (hi : i < parts.length),
        (supParts[i]'(hlen ▸ hi)).Nodup ∧ ∀ v ∈ supParts[i]'(hlen ▸ hi), v ∈ parts[i]'hi) →
      supParts.flatten.Nodup
  | [], [], _, _, _ => by simp
  | p :: ps, s :: ss, hflat, hlen, hspec => by
    rw [List.flatten_cons, List.nodup_append] at hflat ⊢
    obtain ⟨hp_nd, hps_nd, hdisj⟩ := hflat
    obtain ⟨hs_nd, hs_sub⟩ := hspec 0 (by simp)
    refine ⟨hs_nd, nodup_of_flatten_nodup ps ss hps_nd (by simpa using hlen)
      (fun i hi => hspec (i + 1) (by simpa using hi)), ?_⟩
    intro a ha b hb hab
    subst hab
    have hap : a ∈ p := hs_sub a ha
    have haps : a ∈ ps.flatten := by
      rw [List.mem_flatten] at hb ⊢
      rcases hb with ⟨s', hs'_mem, ha'⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs'_mem
      have hi' : i < ps.length := by simp only [List.length_cons] at hlen; omega
      exact ⟨ps[i], List.getElem_mem hi', (hspec (i + 1) (by simpa using hi')).2 a ha'⟩
    exact hdisj a hap a haps rfl
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen

private theorem nodup_flatten_parts {α : Type*} :
    ∀ {parts : List (List α)} {pt : List α},
      parts.flatten.Nodup → pt ∈ parts → pt.Nodup
  | [], _, _, h => by simp at h
  | p :: ps, pt, hflat, h => by
    rw [List.flatten_cons, List.nodup_append] at hflat
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hflat.1
    · exact nodup_flatten_parts hflat.2.1 hrest

theorem solveBlockM2_sound {d e ps qs cap inner : ℕ} (hps : 0 < ps) (hqs : 0 < qs)
    {g : BlockGraph} (hvalid : validBlockGraph d e ps qs cap inner g = true)
    (must may : ℕ × ℕ → Bool) (f wP wQ c : ℕ × ℕ → ℤ)
    (hEq : ∀ v ∈ g.vertices, c v - f v = edgeFlow g.edges (fun ed => if ed.isQ then wQ ed.tail else wP ed.tail) v)
    (hc01 : ∀ v ∈ g.vertices, c v = 0 ∨ c v = 1)
    (hmust : ∀ v ∈ g.vertices, must v = true → c v = 1)
    (hmay : ∀ v ∈ g.vertices, may v = false → c v = 0)
    (htop : ∀ ed ∈ g.edges, ed.isTop = true →
      (if ed.isQ then wQ ed.tail else wP ed.tail) = 0 ∨
      (if ed.isQ then wQ ed.tail else wP ed.tail) = 1) :
    ∃ pList qList visited,
      (pList, qList, visited) ∈ solveBlockM2 g must may f ∧
      (∀ v ∈ g.vertices, v ∈ visited ↔ c v = 1) ∧
      (∀ ed ∈ g.edges, ed.isQ = false → pairCoeff pList ed.tail = wP ed.tail) ∧
      (∀ ed ∈ g.edges, ed.isQ = true → pairCoeff qList ed.tail = wQ ed.tail) ∧
      (∀ u, (¬∃ ed ∈ g.edges, ed.isQ = false ∧ ed.tail = u) → pairCoeff pList u = 0) ∧
      (∀ u, (¬∃ ed ∈ g.edges, ed.isQ = true ∧ ed.tail = u) → pairCoeff qList u = 0) ∧
      (∀ x ∈ pList, ∃ ed ∈ g.edges, ed.isQ = false ∧ ed.tail = x.1) ∧
      (∀ x ∈ qList, ∃ ed ∈ g.edges, ed.isQ = true ∧ ed.tail = x.1) ∧
      (∀ v ∈ visited, v ∈ g.vertices) := by
  let w : FlowEdge → ℤ := fun ed => if ed.isQ then wQ ed.tail else wP ed.tail
  simp only [validBlockGraph, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hverts, hedges⟩, hparts_nd⟩, hv_in_p⟩, hp_in_v⟩, hed_verts⟩, hparts_eq⟩, hfixed⟩, hed_cov⟩, hord_edges⟩, hord⟩
  have hverts_nd : g.vertices.Nodup := by rw [hverts]; exact expectedVertices_nodup cap inner
  have hedges_nd : g.edges.Nodup := by rw [hedges]; exact expectedEdges_nodup d e ps qs cap inner hps hqs
  have hparts_spec : ∀ part ∈ g.parts,
      part.Nodup ∧ (∀ v ∈ part, v ∈ g.vertices) ∧
      (∀ ed ∈ g.edges, (ed.head ∈ part) = (ed.tail ∈ part)) := by
    intro part hpart
    refine ⟨nodup_flatten_parts hparts_nd hpart, fun v hv => hp_in_v v (List.mem_flatten.mpr ⟨part, hpart, hv⟩),
      fun ed hed => ?_⟩
    exact propext (decide_eq_decide.mp (hparts_eq part hpart ed hed))
  let partChoicesFn : List (List (ℕ × ℕ)) → Option (List (List (List (ℕ × ℕ)))) :=
    fun parts => parts.foldr (fun part accOpt =>
      match accOpt with
      | none => none
      | some acc =>
        let total := (part.map f).sum
        let mandatory := part.filter must
        let optional := part.filter (fun v => !must v && may v)
        if total < (mandatory.length : ℤ) ||
            ((mandatory.length + optional.length : ℕ) : ℤ) < total then none
        else
          let k := total.toNat - mandatory.length
          let cs := (combSublists k optional).map (mandatory ++ ·)
          some (cs :: acc)) (some [])
  have hfold_gen : ∀ (parts : List (List (ℕ × ℕ))),
      (∀ part ∈ parts, part.Nodup ∧ (∀ v ∈ part, v ∈ g.vertices) ∧
        (∀ ed ∈ g.edges, (ed.head ∈ part) = (ed.tail ∈ part))) →
      ∃ pcs, partChoicesFn parts = some pcs ∧
        let supParts := parts.map (fun part =>
          part.filter must ++ (part.filter (fun v => !must v && may v)).filter (fun v => c v == 1))
        supParts ∈ listProduct pcs := by
    intro parts hps_spec
    induction parts with
    | nil => exact ⟨[], rfl, by simp [listProduct]⟩
    | cons part rest ih =>
      obtain ⟨hpt_nd, hpt_v, hpt_ed⟩ := hps_spec part List.mem_cons_self
      obtain ⟨pcsRest, hpcs_rest, hsup_rest⟩ := ih (fun p hp => hps_spec p (List.mem_cons_of_mem _ hp))
      have hsum_diff : (part.map (fun v => c v - f v)).sum = 0 := by
        have h1 : part.map (fun v => c v - f v) = part.map (edgeFlow g.edges w) := by
          refine List.map_congr_left fun v hv => hEq v (hpt_v v hv)
        rw [h1]
        exact sum_edgeFlow_over_part part hpt_nd g.edges w hpt_ed
      have hsum_eq : (part.map f).sum = (part.map c).sum := by
        have hsub : (part.map (fun v => c v - f v)).sum = (part.map c).sum - (part.map f).sum :=
          list_map_sub_sum part c f
        linarith
      let mandatory := part.filter must
      let optional := part.filter (fun v => !must v && may v)
      let chosen := optional.filter (fun v => c v == 1)
      have hdecomp : ∀ v ∈ part, c v =
          (if must v then (1 : ℤ) else 0) +
            (if !must v && may v && (c v == 1) then (1 : ℤ) else 0) := by
        intro v hv
        have hv_g := hpt_v v hv
        by_cases hm : must v = true
        · simp [hm, hmust v hv_g hm]
        · have hmf : must v = false := Bool.eq_false_iff.mpr hm
          by_cases hmy : may v = true
          · rcases hc01 v hv_g with h0 | h1 <;> simp [*]
          · have hmyf : may v = false := Bool.eq_false_iff.mpr hmy
            simp [hmf, hmyf, hmay v hv_g hmyf]
      have hsum_c : (part.map c).sum = (mandatory.length : ℤ) + (chosen.length : ℤ) := by
        have hsum_ite : ∀ (L : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool),
            (L.map (fun v => if p v then (1 : ℤ) else 0)).sum = ((L.filter p).length : ℤ) := by
          intro L p
          induction L with
          | nil => simp
          | cons x xs ihx =>
            by_cases hx : p x = true
            · simp [hx, ihx]; ring
            · have hxf : p x = false := Bool.eq_false_iff.mpr hx
              simp [hxf, ihx]
        have h1 : part.map c = part.map (fun v =>
            (if must v then (1 : ℤ) else 0) +
              (if !must v && may v && (c v == 1) then (1 : ℤ) else 0)) :=
          List.map_congr_left hdecomp
        rw [h1, list_map_add_sum]
        have hm_len : (part.map (fun v => if must v then (1 : ℤ) else 0)).sum = (mandatory.length : ℤ) :=
          hsum_ite part must
        have hfilt_comm : chosen = part.filter (fun v => !must v && may v && (c v == 1)) := by
          dsimp [chosen, optional]
          rw [List.filter_filter]
          congr 1
          ext v
          exact Bool.and_comm _ _
        have hc_len : (part.map (fun v => if !must v && may v && (c v == 1) then (1 : ℤ) else 0)).sum =
            (chosen.length : ℤ) := by
          rw [hfilt_comm]
          exact hsum_ite part (fun v => !must v && may v && (c v == 1))
        rw [hm_len, hc_len]
      have htot_eq : (part.map f).sum = (mandatory.length : ℤ) + (chosen.length : ℤ) :=
        hsum_eq.trans hsum_c
      have hchosen_le : chosen.length ≤ optional.length := List.length_filter_le _ _
      have hguard : ((part.map f).sum < (mandatory.length : ℤ) ||
          ((mandatory.length + optional.length : ℕ) : ℤ) < (part.map f).sum) = false := by
        rw [htot_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        omega
      have hk_eq : (part.map f).sum.toNat - mandatory.length = chosen.length := by
        rw [htot_eq]
        omega
      have hchosen_mem : chosen ∈ combSublists ((part.map f).sum.toNat - mandatory.length) optional := by
        rw [hk_eq]
        exact mem_combSublists_of_sublist List.filter_sublist rfl
      have hstep_mem : mandatory ++ chosen ∈
          (combSublists ((part.map f).sum.toNat - mandatory.length) optional).map (mandatory ++ ·) :=
        List.mem_map.mpr ⟨chosen, hchosen_mem, rfl⟩
      refine ⟨((combSublists ((part.map f).sum.toNat - mandatory.length) optional).map (mandatory ++ ·)) :: pcsRest, ?_, ?_⟩
      · change (match partChoicesFn rest with
          | none => none
          | some acc =>
            if (part.map f).sum < (mandatory.length : ℤ) ||
                ((mandatory.length + optional.length : ℕ) : ℤ) < (part.map f).sum then none
            else some (((combSublists ((part.map f).sum.toNat - mandatory.length) optional).map (mandatory ++ ·)) :: acc)) =
            some (((combSublists ((part.map f).sum.toNat - mandatory.length) optional).map (mandatory ++ ·)) :: pcsRest)
        rw [hpcs_rest]
        dsimp only
        rw [hguard, ite_eq_right (by decide)]
      · simp only [List.map_cons, listProduct, List.mem_flatMap]
        exact ⟨mandatory ++ chosen, hstep_mem, List.mem_map.mpr ⟨_, hsup_rest, rfl⟩⟩
  obtain ⟨pcs, hpcs, hsup_mem⟩ := hfold_gen g.parts hparts_spec
  let supParts := g.parts.map (fun part =>
    part.filter must ++ (part.filter (fun v => !must v && may v)).filter (fun v => c v == 1))
  let visited := supParts.flatten
  have hsup_sub : ∀ i (hi : i < g.parts.length),
      (supParts[i]'(by simp [supParts, hi])).Nodup ∧
      ∀ v ∈ supParts[i]'(by simp [supParts, hi]), v ∈ g.parts[i]'hi := by
    intro i hi
    simp only [supParts, List.getElem_map]
    have hpt_nd := nodup_flatten_parts hparts_nd (List.getElem_mem hi)
    constructor
    · rw [List.nodup_append]
      refine ⟨List.filter_sublist.nodup hpt_nd,
        List.filter_sublist.nodup (List.filter_sublist.nodup hpt_nd), ?_⟩
      intro a ha b hb hab
      subst hab
      simp only [List.mem_filter] at ha hb
      simp [ha.2] at hb
    · intro v hv
      simp only [List.mem_append, List.mem_filter] at hv
      rcases hv with h | h
      · exact h.1
      · exact h.1.1
  have hvis_nd : visited.Nodup :=
    nodup_of_flatten_nodup g.parts supParts hparts_nd (by simp [supParts]) hsup_sub
  have hvis_verts : ∀ v ∈ visited, v ∈ g.vertices := by
    intro v hv
    rw [List.mem_flatten] at hv
    rcases hv with ⟨sp, hsp, hvsp⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsp
    have hi' : i < g.parts.length := by simpa [supParts] using hi
    have hv_pt := (hsup_sub i hi').2 v hvsp
    exact hp_in_v v (List.mem_flatten.mpr ⟨g.parts[i], List.getElem_mem hi', hv_pt⟩)
  have hvis_iff : ∀ v ∈ g.vertices, v ∈ visited ↔ c v = 1 := by
    intro v hv
    have hv_flat := hv_in_p v hv
    rw [List.mem_flatten] at hv_flat
    rcases hv_flat with ⟨part, hpart, hv_part⟩
    constructor
    · intro hvis
      rw [List.mem_flatten] at hvis
      rcases hvis with ⟨sp, hsp, hv_sp⟩
      simp only [supParts, List.mem_map] at hsp
      rcases hsp with ⟨part', _, rfl⟩
      simp only [List.mem_append, List.mem_filter, beq_iff_eq] at hv_sp
      rcases hv_sp with ⟨_, hm⟩ | ⟨⟨_, _⟩, hc1⟩
      · exact hmust v hv hm
      · exact hc1
    · intro hc1
      rw [List.mem_flatten]
      refine ⟨part.filter must ++ (part.filter (fun u => !must u && may u)).filter (fun u => c u == 1),
        List.mem_map.mpr ⟨part, hpart, rfl⟩, ?_⟩
      simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq]
      by_cases hm : must v = true
      · exact Or.inl ⟨hv_part, hm⟩
      · have hmf : must v = false := Bool.eq_false_iff.mpr hm
        have hmy : may v = true := by
          by_contra hmy_false
          have hmyf : may v = false := Bool.eq_false_iff.mpr hmy_false
          have := hmay v hv hmyf
          omega
        exact Or.inr ⟨⟨hv_part, hmf, hmy⟩, hc1⟩
  let fNegList : List ((ℕ × ℕ) × ℤ) := g.vertices.filterMap fun v =>
    let fv := f v
    if fv == 0 then none else some (v, -fv)
  let rem0List : List ((ℕ × ℕ) × ℤ) := visited.map (·, (1 : ℤ)) ++ fNegList
  have hrem0 : ∀ v, pairCoeff rem0List v = edgeFlow g.edges w v := by
    intro v
    dsimp [rem0List, fNegList]
    rw [pairCoeff_append, pairCoeff_map_one_nodup hvis_nd v, pairCoeff_filterMap_neg_nodup hverts_nd f v]
    by_cases hv : v ∈ g.vertices
    · rw [ite_eq_left hv, ← hEq v hv]
      by_cases hvis : v ∈ visited
      · have hc1 : c v = 1 := (hvis_iff v hv).mp hvis
        simp [hvis, hc1]; ring
      · have hc0 : c v = 0 := by
          rcases hc01 v hv with h0 | h1
          · exact h0
          · exact absurd ((hvis_iff v hv).mpr h1) hvis
        simp [hvis, hc0]
    · have hvis_not : v ∉ visited := fun h => hv (hvis_verts v h)
      rw [ite_eq_right hvis_not, ite_eq_right hv, add_zero]
      exact (edgeFlow_eq_zero_of_ne fun ed hed =>
        ⟨fun h => hv (by rw [← h]; exact (hed_verts ed hed).2),
         fun h => hv (by rw [← h]; exact (hed_verts ed hed).1)⟩).symm
  obtain ⟨hord_nd, hord_nfix⟩ := validOrder_nodup g.fixed g.order hord
  let val : ℤ := match g.fixed with | none => 0 | some fed => w fed
  have hval_mem : val ∈ (match g.fixed with | none => ([0] : List ℤ) | some _ => [0, 1]) := by
    cases hfx : g.fixed with
    | none => simp [val, hfx]
    | some fed =>
      rw [hfx] at hfixed
      dsimp only at hfixed
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hfixed
      have hval_eq : val = w fed := by dsimp [val]; rw [hfx]
      rw [hval_eq]
      dsimp [w]
      rcases htop fed hfixed.1.1 hfixed.1.2 with h0 | h1
      · simp [h0]
      · simp [h1]
  let rem1List : List ((ℕ × ℕ) × ℤ) := match g.fixed with
    | none => rem0List
    | some fed => if val == 0 then rem0List else (fed.tail, val) :: (fed.head, -val) :: rem0List
  let accP0 : List ((ℕ × ℕ) × ℤ) := match g.fixed with
    | some fed => if !fed.isQ && val != 0 then [(fed.tail, val)] else []
    | none => []
  let accQ0 : List ((ℕ × ℕ) × ℤ) := match g.fixed with
    | some fed => if fed.isQ && val != 0 then [(fed.tail, val)] else []
    | none => []
  have hperm_edges : (match g.fixed with
      | none => g.order.map FlowStep.edge
      | some fed => fed :: g.order.map FlowStep.edge).Perm g.edges := by
    cases hfx : g.fixed with
    | none =>
      refine list_perm_of_nodup_ext hord_nd hedges_nd fun ed => ?_
      constructor
      · intro hed
        rcases List.mem_map.mp hed with ⟨st, hst, rfl⟩
        exact hord_edges st hst
      · intro hed
        simpa [hfx] using hed_cov ed hed
    | some fed =>
      rw [hfx] at hfixed hord_nfix
      dsimp only at hfixed
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hfixed
      have hfed_mem : fed ∈ g.edges := hfixed.1.1
      have hfed_not : fed ∉ g.order.map (·.edge) := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨st, hst, heq_st⟩
        exact hord_nfix st hst (congrArg some heq_st.symm)
      refine list_perm_of_nodup_ext (List.nodup_cons.mpr ⟨hfed_not, hord_nd⟩) hedges_nd fun ed => ?_
      constructor
      · intro hed
        rcases List.mem_cons.mp hed with rfl | hrest
        · exact hfed_mem
        · rcases List.mem_map.mp hrest with ⟨st, hst, rfl⟩
          exact hord_edges st hst
      · intro hed
        have hcov := hed_cov ed hed
        rw [hfx] at hcov
        by_cases hfe : fed = ed
        · subst hfe; exact List.mem_cons_self
        · have hbeq : (some fed == some ed) = false := beq_false_of_ne (fun h => hfe (Option.some.inj h))
          simp only [hbeq, Bool.false_or, decide_eq_true_eq] at hcov
          exact List.mem_cons_of_mem _ hcov
  have hrem1 : ∀ v, pairCoeff rem1List v = edgeFlow (g.order.map (·.edge)) w v := by
    intro v
    cases hfx : g.fixed with
    | none =>
      have hpm : (g.order.map (·.edge)).Perm g.edges := by simpa [hfx] using hperm_edges
      have hrem1_def : rem1List = rem0List := by dsimp [rem1List]; rw [hfx]
      rw [hrem1_def, hrem0 v, edgeFlow_perm hpm]
    | some fed =>
      have hpm : (fed :: g.order.map (·.edge)).Perm g.edges := by simpa [hfx] using hperm_edges
      have hef := edgeFlow_perm hpm w v
      rw [edgeFlow, List.map_cons, List.sum_cons] at hef
      have hrem1_def : rem1List =
          if val == 0 then rem0List else (fed.tail, val) :: (fed.head, -val) :: rem0List := by
        dsimp [rem1List]; rw [hfx]
      have hrem1_eq : pairCoeff rem1List v =
          pairCoeff rem0List v + (if fed.tail == v then w fed else 0) -
            (if fed.head == v then w fed else 0) := by
        rw [hrem1_def]
        by_cases hv0 : val == 0
        · rw [ite_eq_left hv0]
          have hw0 : w fed = 0 := by dsimp [val] at hv0; rw [hfx] at hv0; exact eq_of_beq hv0
          simp [hw0]
        · rw [ite_eq_right hv0, pairCoeff_cons, pairCoeff_cons]
          have hvw : val = w fed := by dsimp [val]; rw [hfx]
          rw [hvw]
          by_cases ht : (fed.tail == v) = true <;> by_cases hh : (fed.head == v) = true <;>
            simp [ht, hh] <;> ring
      rw [hrem1_eq, hrem0 v, ← hef]
      change ((if fed.head == v then w fed else 0) - (if fed.tail == v then w fed else 0)) +
          edgeFlow (g.order.map (·.edge)) w v +
          (if fed.tail == v then w fed else 0) - (if fed.head == v then w fed else 0) =
          edgeFlow (g.order.map (·.edge)) w v
      ring
  have htop_ord : ∀ st ∈ g.order, st.edge.isTop = true → w st.edge = 0 ∨ w st.edge = 1 :=
    fun st hst hst_top => htop st.edge (hord_edges st hst) hst_top
  obtain ⟨pList, qList, helim, hP_eq, hQ_eq, hP_keys, hQ_keys⟩ :=
    elimOrder_sound g.fixed g.order hord w htop_ord rem1List accP0 accQ0 hrem1
  have hP_sum : ∀ u, pairCoeff pList u =
      ((g.edges.filter (fun ed => !ed.isQ && ed.tail == u)).map w).sum := by
    intro u
    rw [hP_eq u]
    cases hfx : g.fixed with
    | none =>
      have hpm : (g.order.map (·.edge)).Perm g.edges := by simpa [hfx] using hperm_edges
      have hacc0 : pairCoeff accP0 u = 0 := by simp [accP0, hfx]
      rw [hacc0, zero_add]
      exact ((hpm.filter _).map w).sum_eq
    | some fed =>
      have hpm : (fed :: g.order.map (·.edge)).Perm g.edges := by simpa [hfx] using hperm_edges
      have hacc_def : accP0 = if !fed.isQ && val != 0 then [(fed.tail, val)] else [] := by
        dsimp [accP0]; rw [hfx]
      have hacc_eq : pairCoeff accP0 u =
          if !fed.isQ && fed.tail == u then w fed else 0 := by
        rw [hacc_def]
        have hvw : val = w fed := by dsimp [val]; rw [hfx]
        rw [hvw]
        by_cases hcond : (!fed.isQ && w fed != 0) = true
        · rw [ite_eq_left hcond, pairCoeff_cons, pairCoeff_nil, add_zero]
          have hq : fed.isQ = false := by simpa using (Bool.and_eq_true_iff.mp hcond).1
          simp [hq]
        · rw [ite_eq_right hcond]
          by_cases hq : fed.isQ = false
          · have hw0 : w fed = 0 := by
              by_contra hnz
              exact hcond (Bool.and_eq_true_iff.mpr ⟨by simp [hq], bne_iff_ne.mpr hnz⟩)
            simp [hq, hw0]
          · simp [hq]
      rw [hacc_eq, ← ((hpm.filter _).map w).sum_eq, List.filter_cons]
      by_cases hf : (!fed.isQ && fed.tail == u) = true
      · have hf' : fed.isQ = false ∧ fed.tail = u := by simpa using hf
        simp [hf']
      · simp [hf]
  have hQ_sum : ∀ u, pairCoeff qList u =
      ((g.edges.filter (fun ed => ed.isQ && ed.tail == u)).map w).sum := by
    intro u
    rw [hQ_eq u]
    cases hfx : g.fixed with
    | none =>
      have hpm : (g.order.map (·.edge)).Perm g.edges := by simpa [hfx] using hperm_edges
      have hacc0 : pairCoeff accQ0 u = 0 := by simp [accQ0, hfx]
      rw [hacc0, zero_add]
      exact ((hpm.filter _).map w).sum_eq
    | some fed =>
      have hpm : (fed :: g.order.map (·.edge)).Perm g.edges := by simpa [hfx] using hperm_edges
      have hacc_def : accQ0 = if fed.isQ && val != 0 then [(fed.tail, val)] else [] := by
        dsimp [accQ0]; rw [hfx]
      have hacc_eq : pairCoeff accQ0 u =
          if fed.isQ && fed.tail == u then w fed else 0 := by
        rw [hacc_def]
        have hvw : val = w fed := by dsimp [val]; rw [hfx]
        rw [hvw]
        by_cases hcond : (fed.isQ && w fed != 0) = true
        · rw [ite_eq_left hcond, pairCoeff_cons, pairCoeff_nil, add_zero]
          have hq : fed.isQ = true := (Bool.and_eq_true_iff.mp hcond).1
          simp [hq]
        · rw [ite_eq_right hcond]
          by_cases hq : fed.isQ = true
          · have hw0 : w fed = 0 := by
              by_contra hnz
              exact hcond (Bool.and_eq_true_iff.mpr ⟨hq, bne_iff_ne.mpr hnz⟩)
            simp [hq, hw0]
          · simp [hq]
      rw [hacc_eq, ← ((hpm.filter _).map w).sum_eq, List.filter_cons]
      by_cases hf : (fed.isQ && fed.tail == u) = true
      · have hf' : fed.isQ = true ∧ fed.tail = u := by simpa using hf
        simp [hf']
      · simp [hf]
  have hmem_res : (pList, qList, visited) ∈ solveBlockM2 g must may f := by
    dsimp only [solveBlockM2]
    change (pList, qList, visited) ∈ (match partChoicesFn g.parts with
      | none => ([] : List (List ((ℕ × ℕ) × ℤ) × List ((ℕ × ℕ) × ℤ) × List (ℕ × ℕ)))
      | some (pcs : List (List (List (ℕ × ℕ)))) =>
        let fNegList : List ((ℕ × ℕ) × ℤ) := g.vertices.filterMap fun v =>
          let fv := f v
          if fv == 0 then none else some (v, -fv)
        (listProduct pcs).flatMap fun (supParts : List (List (ℕ × ℕ))) =>
          let visited : List (ℕ × ℕ) := supParts.flatten
          let rem0List : List ((ℕ × ℕ) × ℤ) := visited.map (·, (1 : ℤ)) ++ fNegList
          let vals : List ℤ := match g.fixed with | none => [0] | some _ => [0, 1]
          vals.filterMap fun val =>
            let rem1List := match g.fixed with
              | none => rem0List
              | some fed => if val == 0 then rem0List else (fed.tail, val) :: (fed.head, -val) :: rem0List
            let accP0 := match g.fixed with
              | some fed => if !fed.isQ && val != 0 then [(fed.tail, val)] else []
              | none => []
            let accQ0 := match g.fixed with
              | some fed => if fed.isQ && val != 0 then [(fed.tail, val)] else []
              | none => []
            match elimOrder g.order rem1List accP0 accQ0 with
            | none => none
            | some (pList, qList) => some (pList, qList, visited))
    rw [hpcs]
    dsimp only
    rw [List.mem_flatMap]
    refine ⟨supParts, hsup_mem, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨val, hval_mem, ?_⟩
    change (match elimOrder g.order rem1List accP0 accQ0 with
      | none => none
      | some (pList, qList) => some (pList, qList, visited)) = some (pList, qList, visited)
    rw [helim]
  refine ⟨pList, qList, visited, hmem_res, hvis_iff, ?_, ?_, ?_, ?_, ?_, ?_, hvis_verts⟩
  · intro ed hed hq
    rw [hP_sum ed.tail]
    have hfilt_nd : (g.edges.filter (fun x => !x.isQ && x.tail == ed.tail)).Nodup :=
      List.filter_sublist.nodup hedges_nd
    have hfilt_perm : (g.edges.filter (fun x => !x.isQ && x.tail == ed.tail)).Perm [ed] := by
      refine list_perm_of_nodup_ext hfilt_nd (List.nodup_singleton ed) fun x => ?_
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.mem_singleton]
      constructor
      · rintro ⟨hx, hxq, hxt⟩
        exact expectedEdges_unique_tail (hedges ▸ hx) (hedges ▸ hed) hxt (hq ▸ hxq)
      · rintro rfl
        exact ⟨hed, hq, rfl⟩
    rw [((hfilt_perm.map w).sum_eq)]
    simp [w, hq]
  · intro ed hed hq
    rw [hQ_sum ed.tail]
    have hfilt_nd : (g.edges.filter (fun x => x.isQ && x.tail == ed.tail)).Nodup :=
      List.filter_sublist.nodup hedges_nd
    have hfilt_perm : (g.edges.filter (fun x => x.isQ && x.tail == ed.tail)).Perm [ed] := by
      refine list_perm_of_nodup_ext hfilt_nd (List.nodup_singleton ed) fun x => ?_
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.mem_singleton]
      constructor
      · rintro ⟨hx, hxq, hxt⟩
        exact expectedEdges_unique_tail (hedges ▸ hx) (hedges ▸ hed) hxt (hq ▸ hxq)
      · rintro rfl
        exact ⟨hed, hq, rfl⟩
    rw [((hfilt_perm.map w).sum_eq)]
    simp [w, hq]
  · intro u hno
    rw [hP_sum u]
    have hnil : g.edges.filter (fun x => !x.isQ && x.tail == u) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ed hed
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      rintro ⟨hq, ht⟩
      exact hno ⟨ed, hed, hq, ht⟩
    rw [hnil]
    simp
  · intro u hno
    rw [hQ_sum u]
    have hnil : g.edges.filter (fun x => x.isQ && x.tail == u) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ed hed
      simp only [Bool.and_eq_true, beq_iff_eq]
      rintro ⟨hq, ht⟩
      exact hno ⟨ed, hed, hq, ht⟩
    rw [hnil]
    simp
  · intro x hx
    rcases hP_keys x hx with hx0 | ⟨st, hst, hq, hxt⟩
    · cases hfx : g.fixed with
      | none => simp [accP0, hfx] at hx0
      | some fed =>
        rw [hfx] at hfixed
        dsimp only at hfixed
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hfixed
        have hacc_def : accP0 = if !fed.isQ && val != 0 then [(fed.tail, val)] else [] := by
          dsimp [accP0]; rw [hfx]
        rw [hacc_def] at hx0
        split_ifs at hx0 with hcond
        · simp only [List.mem_singleton] at hx0
          exact ⟨fed, hfixed.1.1, by simpa using (Bool.and_eq_true_iff.mp hcond).1, by rw [hx0]⟩
        · simp at hx0
    · exact ⟨st.edge, hord_edges st hst, hq, hxt.symm⟩
  · intro x hx
    rcases hQ_keys x hx with hx0 | ⟨st, hst, hq, hxt⟩
    · cases hfx : g.fixed with
      | none => simp [accQ0, hfx] at hx0
      | some fed =>
        rw [hfx] at hfixed
        dsimp only at hfixed
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hfixed
        have hacc_def : accQ0 = if fed.isQ && val != 0 then [(fed.tail, val)] else [] := by
          dsimp [accQ0]; rw [hfx]
        rw [hacc_def] at hx0
        split_ifs at hx0 with hcond
        · simp only [List.mem_singleton] at hx0
          exact ⟨fed, hfixed.1.1, (Bool.and_eq_true_iff.mp hcond).1, by rw [hx0]⟩
        · simp at hx0
    · exact ⟨st.edge, hord_edges st hst, hq, hxt.symm⟩

def m4Valid (must may : ℕ × ℕ → Bool) (v : ℕ × ℕ) (rhs : ℤ) : Bool :=
  (rhs == 0 || rhs == 1) && (!must v || rhs == 1) && (may v || rhs == 0)

def solveM4Q (inner : ℕ) (must may : ℕ × ℕ → Bool) (cellChoices : ℕ × ℕ → List ℤ) (f : ℕ × ℕ → ℤ) :
    List (ℕ × ℕ) → List ((ℕ × ℕ) × ℤ) → List (List ((ℕ × ℕ) × ℤ))
  | [], qAcc => [qAcc]
  | v :: rest, qAcc =>
    let cell := (v.1 + 2, v.2)
    let base := -f cell + (if v.1 + 2 + v.2 + inner ≤ 2 then pairCoeff qAcc cell else 0)
    (cellChoices cell).flatMap fun cVal =>
      let val := cVal + base
      if v.1 + v.2 + inner == 2 && !(val == 0 || val == 1) then []
      else
        let okQ :=
          if inner == 0 then
            if v == (1, 0) then
              ([0, 1] : List ℤ).any fun p10 =>
                m4Valid must may (1, 3) (f (1, 3) + p10) &&
                m4Valid must may (1, 2) (f (1, 2) - p10) &&
                m4Valid must may (1, 1) (f (1, 1) + p10 - pairCoeff qAcc (1, 1)) &&
                m4Valid must may (1, 0) (f (1, 0) - p10 - val)
            else if v == (0, 2) then
              (cellChoices (0, 2)).any fun c02 =>
                (cellChoices (0, 3)).any fun c03 => c02 + c03 == f (0, 2) + f (0, 3) - val
            else if v == (0, 0) then
              (cellChoices (0, 0)).any fun c00 =>
                (cellChoices (0, 1)).any fun c01 =>
                  (cellChoices (0, 4)).any fun c04 =>
                    c00 + c01 + c04 == f (0, 0) + f (0, 1) + f (0, 4) - val - pairCoeff qAcc (0, 1)
            else true
          else if inner == 1 then
            if v == (1, 0) then
              m4Valid must may (1, 0) (f (1, 0) - val)
            else if v == (0, 0) then
              ([0, 1] : List ℤ).any fun p00 =>
                m4Valid must may (0, 3) (f (0, 3) + p00) &&
                m4Valid must may (0, 2) (f (0, 2) - p00) &&
                m4Valid must may (0, 1) (f (0, 1) + p00 - pairCoeff qAcc (0, 1)) &&
                m4Valid must may (0, 0) (f (0, 0) - p00 - val)
            else true
          else if inner == 2 then
            if v == (0, 0) then m4Valid must may (0, 0) (f (0, 0) - val) else true
          else true
        if !okQ then []
        else
          let qAcc' := if val == 0 then qAcc else (v, val) :: qAcc
          solveM4Q inner must may cellChoices f rest qAcc'

def solveM4P (inner : ℕ) (must may : ℕ × ℕ → Bool) (cellChoices : ℕ × ℕ → List ℤ) (f : ℕ × ℕ → ℤ)
    (qVal : ℕ × ℕ → ℤ) :
    List (ℕ × ℕ) → List ((ℕ × ℕ) × ℤ) → List (List ((ℕ × ℕ) × ℤ))
  | [], pAcc => [pAcc]
  | v :: rest, pAcc =>
    let prevP := if 1 ≤ v.2 then pairCoeff pAcc (v.1, v.2 - 1) else 0
    let base := f v + prevP - qVal v
    (cellChoices v).flatMap fun cVal =>
      let val := base - cVal
      if v.1 + v.2 + inner == 1 && !(val == 0 || val == 1) then []
      else
        let okP :=
          if inner == 0 then
            if v == (0, 1) then
              let p00 := pairCoeff pAcc (0, 0)
              m4Valid must may (0, 4) (f (0, 4) + val) &&
              m4Valid must may (0, 3) (f (0, 3) + p00 - val) &&
              m4Valid must may (0, 2) (f (0, 2) - p00 + val - qVal (0, 2))
            else if v == (1, 0) then
              m4Valid must may (1, 3) (f (1, 3) + val) &&
              m4Valid must may (1, 2) (f (1, 2) - val) &&
              m4Valid must may (1, 1) (f (1, 1) + val - qVal (1, 1))
            else true
          else if inner == 1 then
            if v == (0, 0) then
              m4Valid must may (0, 3) (f (0, 3) + val) && m4Valid must may (0, 2) (f (0, 2) - val)
            else true
          else true
        if !okP then []
        else
          let pAcc' := if val == 0 then pAcc else (v, val) :: pAcc
          solveM4P inner must may cellChoices f qVal rest pAcc'

def collectVisitedM4 (must may : ℕ × ℕ → Bool) (f pVal qVal : ℕ × ℕ → ℤ) :
    List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [] => some []
  | (ci, cj) :: rest =>
    let rhs := f (ci, cj) +
      (if 3 ≤ cj then pVal (ci, cj - 3) else 0) -
      (if 2 ≤ cj then pVal (ci, cj - 2) else 0) +
      (if 1 ≤ cj then pVal (ci, cj - 1) else 0) -
      pVal (ci, cj) +
      (if 2 ≤ ci then qVal (ci - 2, cj) else 0) -
      qVal (ci, cj)
    if (rhs == 0 || rhs == 1) && (!must (ci, cj) || rhs == 1) && (may (ci, cj) || rhs == 0) then
      match collectVisitedM4 must may f pVal qVal rest with
      | none => none
      | some vis => some (if rhs == 1 then (ci, cj) :: vis else vis)
    else none

def solveBlockM4 (inner : ℕ) (must may : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℤ) :
    List (List ((ℕ × ℕ) × ℤ) × List ((ℕ × ℕ) × ℤ) × List (ℕ × ℕ)) :=
  let preOk :=
    if inner == 0 then
      ([0, 1] : List ℤ).any (fun p10 =>
        m4Valid must may (1, 3) (f (1, 3) + p10) && m4Valid must may (1, 2) (f (1, 2) - p10)) &&
      ([0, 1] : List ℤ).any (fun p01 =>
        m4Valid must may (0, 4) (f (0, 4) + p01))
    else if inner == 1 then
      ([0, 1] : List ℤ).any (fun p00 =>
        m4Valid must may (0, 3) (f (0, 3) + p00) && m4Valid must may (0, 2) (f (0, 2) - p00)) &&
      m4Valid must may (1, 1) (f (1, 1)) && m4Valid must may (1, 2) (f (1, 2))
    else if inner == 2 then
      m4Valid must may (0, 1) (f (0, 1)) && m4Valid must may (0, 2) (f (0, 2)) &&
      m4Valid must may (1, 0) (f (1, 0)) && m4Valid must may (1, 1) (f (1, 1))
    else true
  if !preOk then []
  else
    let cPos := expectedVertices 4 inner
    let qVars := (expectedVertices 2 inner).reverse
    let pVars := expectedVertices 1 inner
    let cellChoices (v : ℕ × ℕ) : List ℤ :=
      if must v then [1] else if may v then [0, 1] else [0]
    (solveM4Q inner must may cellChoices f qVars []).flatMap fun qList =>
      let qVal (v : ℕ × ℕ) : ℤ := pairCoeff qList v
      (solveM4P inner must may cellChoices f qVal pVars []).filterMap fun pList =>
        let pVal (v : ℕ × ℕ) : ℤ := pairCoeff pList v
        match collectVisitedM4 must may f pVal qVal cPos with
        | none => none
        | some vis => some (pList, qList, vis)

private theorem bgCap3_inactive_trivial :
    (List.range 3).all (fun k =>
      let g := bgCap3.getD (k + 1) default
      g.fixed == none &&
      solveBlockM2 g (fun _ => false) (fun _ => true) (fun _ => 0) == [([], [], [])]) = true := by
  decide +kernel

private theorem bg21_inactive_trivial :
    (List.range 4).all (fun k =>
      let g := bg21.getD (k + 1) default
      g.fixed == none &&
      solveBlockM2 g (fun _ => false) (fun _ => true) (fun _ => 0) == [([], [], [])]) = true := by
  decide +kernel

private theorem bg12_inactive_trivial :
    (List.range 4).all (fun k =>
      let g := bg12.getD (k + 1) default
      g.fixed == none &&
      solveBlockM2 g (fun _ => false) (fun _ => true) (fun _ => 0) == [([], [], [])]) = true := by
  decide +kernel

private theorem m4_inactive_trivial :
    (List.range 4).all (fun k =>
      solveBlockM4 (k + 1) (fun _ => false) (fun _ => true) (fun _ => 0) == [([], [], [])]) = true := by
  decide +kernel

private def lexLt (u v : ℕ × ℕ) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

private theorem lexLt_asymm {u v : ℕ × ℕ} (h1 : lexLt u v) (h2 : lexLt v u) : False := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> omega

private theorem pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_range, List.mem_singleton] at ha hb
    omega

private theorem expectedVertices_pairwise (cap inner : ℕ) :
    (expectedVertices cap inner).Pairwise lexLt := by
  dsimp only [expectedVertices]
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    refine (pairwise_lt_range _).imp ?_
    intro j₁ j₂ hj
    exact Or.inr ⟨rfl, hj⟩
  · refine (pairwise_lt_range _).imp ?_
    intro i₁ i₂ hi u hu v hv
    simp only [List.mem_map, List.mem_range] at hu hv
    rcases hu with ⟨j₁, _, rfl⟩
    rcases hv with ⟨j₂, _, rfl⟩
    exact Or.inl hi

private theorem solveM4Q_sound (inner : ℕ) (must may : ℕ × ℕ → Bool) (f wP wQ c : ℕ × ℕ → ℤ)
    (hEq : ∀ ci cj, ci + cj + inner ≤ 4 →
      c (ci, cj) = f (ci, cj) +
        (if 3 ≤ cj then wP (ci, cj - 3) else 0) -
        (if 2 ≤ cj then wP (ci, cj - 2) else 0) +
        (if 1 ≤ cj then wP (ci, cj - 1) else 0) -
        wP (ci, cj) +
        (if 2 ≤ ci then wQ (ci - 2, cj) else 0) -
        wQ (ci, cj))
    (hP_supp : ∀ pi pj, 1 < pi + pj + inner → wP (pi, pj) = 0)
    (hQ_supp : ∀ qi qj, 2 < qi + qj + inner → wQ (qi, qj) = 0)
    (hc01 : ∀ ci cj, ci + cj + inner ≤ 4 → c (ci, cj) = 0 ∨ c (ci, cj) = 1)
    (hmust : ∀ ci cj, ci + cj + inner ≤ 4 → must (ci, cj) = true → c (ci, cj) = 1)
    (hmay : ∀ ci cj, ci + cj + inner ≤ 4 → may (ci, cj) = false → c (ci, cj) = 0)
    (htopP : ∀ pi pj, pi + pj + inner = 1 → wP (pi, pj) = 0 ∨ wP (pi, pj) = 1)
    (htopQ : ∀ qi qj, qi + qj + inner = 2 → wQ (qi, qj) = 0 ∨ wQ (qi, qj) = 1) :
    ∀ (done todo : List (ℕ × ℕ)),
      done ++ todo = (expectedVertices 2 inner).reverse →
      ∀ qAcc : List ((ℕ × ℕ) × ℤ),
        (∀ u ∈ done, pairCoeff qAcc u = wQ u) →
        (∀ x ∈ qAcc, x.1 ∈ done) →
        ∃ qList ∈ solveM4Q inner must may (fun v => if must v then [1] else if may v then [0, 1] else [0]) f todo qAcc,
          (∀ u ∈ expectedVertices 2 inner, pairCoeff qList u = wQ u) ∧
          (∀ x ∈ qList, x.1 ∈ expectedVertices 2 inner) := by
  let cellChoices (v : ℕ × ℕ) : List ℤ := if must v then [1] else if may v then [0, 1] else [0]
  have hrev_pw : ((expectedVertices 2 inner).reverse).Pairwise (fun u v => lexLt v u) :=
    List.pairwise_reverse.mpr (expectedVertices_pairwise 2 inner)
  have hrev_nd : ((expectedVertices 2 inner).reverse).Nodup :=
    List.nodup_reverse.mpr (expectedVertices_nodup 2 inner)
  have hcell_mem : ∀ ci cj, ci + cj + inner ≤ 4 → c (ci, cj) ∈ cellChoices (ci, cj) := by
    intro ci cj hle
    dsimp [cellChoices]
    by_cases hm : must (ci, cj) = true
    · rw [ite_eq_left hm, List.mem_singleton]; exact hmust ci cj hle hm
    · rw [ite_eq_right hm]
      by_cases hmy : may (ci, cj) = true
      · rw [ite_eq_left hmy]
        rcases hc01 ci cj hle with h0 | h1
        · simp [h0]
        · simp [h1]
      · have hmyf : may (ci, cj) = false := Bool.eq_false_iff.mpr hmy
        rw [ite_eq_right hmy, List.mem_singleton]; exact hmay ci cj hle hmyf
  have hvalid_c : ∀ {ci cj}, ci + cj + inner ≤ 4 → m4Valid must may (ci, cj) (c (ci, cj)) = true := by
    intro ci cj hle
    dsimp [m4Valid]
    rcases hc01 ci cj hle with h0 | h1
    · have hm : must (ci, cj) = false := Bool.eq_false_iff.mpr fun h => by
        have := hmust ci cj hle h; omega
      simp [h0, hm]
    · have hmy : may (ci, cj) = true := by
        by_contra hf
        have := hmay ci cj hle (Bool.eq_false_iff.mpr hf); omega
      simp [h1, hmy]
  intro done todo
  induction todo generalizing done with
  | nil =>
    intro hdone qAcc hmatch hkeys
    rw [List.append_nil] at hdone
    refine ⟨qAcc, by simp [solveM4Q], ?_, ?_⟩
    · intro u hu
      exact hmatch u (hdone ▸ List.mem_reverse.mpr hu)
    · intro x hx
      exact List.mem_reverse.mp (hdone ▸ hkeys x hx)
  | cons v rest ih =>
    intro hsplit qAcc hmatch hkeys
    have hv_mem : v ∈ expectedVertices 2 inner := by
      have : v ∈ done ++ v :: rest := by simp
      rw [hsplit, List.mem_reverse] at this
      exact this
    have hv_bound : v.1 + v.2 + inner ≤ 2 := (mem_expectedVertices_iff 2 inner v).mp hv_mem
    have hv_not_done : v ∉ done := by
      have hnd := hrev_nd
      rw [← hsplit, List.nodup_append] at hnd
      exact fun h => hnd.2.2 v h v List.mem_cons_self rfl
    let cell := (v.1 + 2, v.2)
    have hcell_bound : cell.1 + cell.2 + inner ≤ 4 := by dsimp [cell]; omega
    have hc_mem : c cell ∈ cellChoices cell := hcell_mem cell.1 cell.2 hcell_bound
    have hprevQ : (if v.1 + 2 + v.2 + inner ≤ 2 then pairCoeff qAcc cell else 0) = wQ cell := by
      by_cases h2 : v.1 + 2 + v.2 + inner ≤ 2
      · rw [ite_eq_left h2]
        have hcell_rev : cell ∈ (expectedVertices 2 inner).reverse :=
          List.mem_reverse.mpr ((mem_expectedVertices_iff 2 inner cell).mpr h2)
        rw [← hsplit, List.mem_append] at hcell_rev
        rcases hcell_rev with hcell_done | hcell_todo
        · exact hmatch cell hcell_done
        · exfalso
          rcases List.mem_cons.mp hcell_todo with hceqv | hcell_rest
          · have : cell.1 = v.1 := congrArg Prod.fst hceqv
            dsimp [cell] at this; omega
          · have hpw := hrev_pw
            rw [← hsplit, List.pairwise_append] at hpw
            have hpw_vr := List.pairwise_cons.mp hpw.2.1
            exact lexLt_asymm (Or.inl (by dsimp [cell]; omega)) (hpw_vr.1 cell hcell_rest)
      · rw [ite_eq_right h2]
        exact (hQ_supp cell.1 cell.2 (by dsimp [cell]; omega)).symm
    have hval_eq : c cell + (-f cell + (if v.1 + 2 + v.2 + inner ≤ 2 then pairCoeff qAcc cell else 0)) =
        wQ v := by
      rw [hprevQ]
      have heqc := hEq cell.1 cell.2 hcell_bound
      have hp0 : wP (cell.1, cell.2) = 0 := hP_supp cell.1 cell.2 (by dsimp [cell]; omega)
      have hp1 : (if 1 ≤ cell.2 then wP (cell.1, cell.2 - 1) else 0) = 0 := by
        split_ifs <;> [exact hP_supp _ _ (by dsimp [cell]; omega); rfl]
      have hp2 : (if 2 ≤ cell.2 then wP (cell.1, cell.2 - 2) else 0) = 0 := by
        split_ifs <;> [exact hP_supp _ _ (by dsimp [cell]; omega); rfl]
      have hp3 : (if 3 ≤ cell.2 then wP (cell.1, cell.2 - 3) else 0) = 0 := by
        split_ifs <;> [exact hP_supp _ _ (by dsimp [cell]; omega); rfl]
      have hqsub : (if 2 ≤ cell.1 then wQ (cell.1 - 2, cell.2) else 0) = wQ v := by
        rw [ite_eq_left (by dsimp [cell]; omega)]
        rfl
      change c cell = f cell + _ - _ + _ - _ + _ - wQ cell at heqc
      rw [hp0, hp1, hp2, hp3, hqsub] at heqc
      linarith
    have hguard : (v.1 + v.2 + inner == 2 &&
        !(wQ v == 0 || wQ v == 1)) = false := by
      by_cases h2 : v.1 + v.2 + inner = 2
      · rcases htopQ v.1 v.2 h2 with h0 | h1
        · simp [h2, h0]
        · simp [h2, h1]
      · simp [beq_false_of_ne h2]
    have hokQ : (if inner == 0 then
          if v == (1, 0) then
            ([0, 1] : List ℤ).any fun p10 =>
              m4Valid must may (1, 3) (f (1, 3) + p10) &&
              m4Valid must may (1, 2) (f (1, 2) - p10) &&
              m4Valid must may (1, 1) (f (1, 1) + p10 - pairCoeff qAcc (1, 1)) &&
              m4Valid must may (1, 0) (f (1, 0) - p10 - wQ v)
          else if v == (0, 2) then
            (cellChoices (0, 2)).any fun c02 =>
              (cellChoices (0, 3)).any fun c03 => c02 + c03 == f (0, 2) + f (0, 3) - wQ v
          else if v == (0, 0) then
            (cellChoices (0, 0)).any fun c00 =>
              (cellChoices (0, 1)).any fun c01 =>
                (cellChoices (0, 4)).any fun c04 =>
                  c00 + c01 + c04 == f (0, 0) + f (0, 1) + f (0, 4) - wQ v - pairCoeff qAcc (0, 1)
          else true
        else if inner == 1 then
          if v == (1, 0) then
            m4Valid must may (1, 0) (f (1, 0) - wQ v)
          else if v == (0, 0) then
            ([0, 1] : List ℤ).any fun p00 =>
              m4Valid must may (0, 3) (f (0, 3) + p00) &&
              m4Valid must may (0, 2) (f (0, 2) - p00) &&
              m4Valid must may (0, 1) (f (0, 1) + p00 - pairCoeff qAcc (0, 1)) &&
              m4Valid must may (0, 0) (f (0, 0) - p00 - wQ v)
          else true
        else if inner == 2 then
          if v == (0, 0) then m4Valid must may (0, 0) (f (0, 0) - wQ v) else true
        else true) = true := by
      have hdone_of_lex : ∀ {u : ℕ × ℕ}, u ∈ expectedVertices 2 inner → u ≠ v → lexLt v u → u ∈ done := by
        intro u hu hne hlt
        have hurev : u ∈ (expectedVertices 2 inner).reverse := List.mem_reverse.mpr hu
        rw [← hsplit, List.mem_append] at hurev
        rcases hurev with hd | ht
        · exact hd
        · exfalso
          rcases List.mem_cons.mp ht with heqv | hrest
          · exact hne heqv
          · have hpw := hrev_pw
            rw [← hsplit, List.pairwise_append] at hpw
            have hpw_vr := List.pairwise_cons.mp hpw.2.1
            exact lexLt_asymm hlt (hpw_vr.1 u hrest)
      by_cases h0 : inner = 0
      · subst h0
        rw [ite_eq_left (by decide)]
        by_cases hv10 : v = (1, 0)
        · subst hv10
          rw [ite_eq_left (by decide)]
          have hq11_done : (1, 1) ∈ done :=
            hdone_of_lex ((mem_expectedVertices_iff 2 0 _).mpr (by decide)) (by decide) (Or.inr ⟨rfl, by omega⟩)
          have hq11 : pairCoeff qAcc (1, 1) = wQ (1, 1) := hmatch (1, 1) hq11_done
          have hc13 : c (1, 3) = f (1, 3) + wP (1, 0) := by
            have := hEq 1 3 (by omega)
            simp [hP_supp 1 1 (by omega), hP_supp 1 2 (by omega), hP_supp 1 3 (by omega), hQ_supp 1 3 (by omega)] at this ⊢
            linarith
          have hc12 : c (1, 2) = f (1, 2) - wP (1, 0) := by
            have := hEq 1 2 (by omega)
            simp [hP_supp 1 1 (by omega), hP_supp 1 2 (by omega), hQ_supp 1 2 (by omega)] at this ⊢
            linarith
          have hc11 : c (1, 1) = f (1, 1) + wP (1, 0) - wQ (1, 1) := by
            have := hEq 1 1 (by omega)
            simp [hP_supp 1 1 (by omega)] at this ⊢
            linarith
          have hc10 : c (1, 0) = f (1, 0) - wP (1, 0) - wQ (1, 0) := by
            have := hEq 1 0 (by omega)
            simp at this ⊢
            linarith
          refine List.any_eq_true.mpr ⟨wP (1, 0), by rcases htopP 1 0 rfl with h | h <;> simp [h], ?_⟩
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, hq11, ← hc13, ← hc12, ← hc11, ← hc10]
          exact ⟨⟨⟨hvalid_c (by omega), hvalid_c (by omega)⟩, hvalid_c (by omega)⟩, hvalid_c (by omega)⟩
        · rw [ite_eq_right (by simp [hv10])]
          by_cases hv02 : v = (0, 2)
          · subst hv02
            rw [ite_eq_left (by decide)]
            have hc02 : c (0, 2) = f (0, 2) - wP (0, 0) + wP (0, 1) - wQ (0, 2) := by
              have := hEq 0 2 (by omega)
              simp [hP_supp 0 2 (by omega)] at this ⊢
              linarith
            have hc03 : c (0, 3) = f (0, 3) + wP (0, 0) - wP (0, 1) := by
              have := hEq 0 3 (by omega)
              simp [hP_supp 0 2 (by omega), hP_supp 0 3 (by omega), hQ_supp 0 3 (by omega)] at this ⊢
              linarith
            refine List.any_eq_true.mpr ⟨c (0, 2), hcell_mem 0 2 (by omega), ?_⟩
            refine List.any_eq_true.mpr ⟨c (0, 3), hcell_mem 0 3 (by omega), ?_⟩
            rw [beq_iff_eq]; linarith
          · rw [ite_eq_right (by simp [hv02])]
            by_cases hv00 : v = (0, 0)
            · subst hv00
              rw [ite_eq_left (by decide)]
              have hq01_done : (0, 1) ∈ done :=
                hdone_of_lex ((mem_expectedVertices_iff 2 0 _).mpr (by decide)) (by decide) (Or.inr ⟨rfl, by omega⟩)
              have hq01 : pairCoeff qAcc (0, 1) = wQ (0, 1) := hmatch (0, 1) hq01_done
              have hc00 : c (0, 0) = f (0, 0) - wP (0, 0) - wQ (0, 0) := by
                have := hEq 0 0 (by omega)
                simp at this ⊢
                linarith
              have hc01 : c (0, 1) = f (0, 1) + wP (0, 0) - wP (0, 1) - wQ (0, 1) := by
                have := hEq 0 1 (by omega)
                simp at this ⊢
                linarith
              have hc04 : c (0, 4) = f (0, 4) + wP (0, 1) := by
                have := hEq 0 4 (by omega)
                simp [hP_supp 0 2 (by omega), hP_supp 0 3 (by omega), hP_supp 0 4 (by omega), hQ_supp 0 4 (by omega)] at this ⊢
                linarith
              refine List.any_eq_true.mpr ⟨c (0, 0), hcell_mem 0 0 (by omega), ?_⟩
              refine List.any_eq_true.mpr ⟨c (0, 1), hcell_mem 0 1 (by omega), ?_⟩
              refine List.any_eq_true.mpr ⟨c (0, 4), hcell_mem 0 4 (by omega), ?_⟩
              rw [hq01, beq_iff_eq]; linarith
            · rw [ite_eq_right (by simp [hv00])]
      · rw [ite_eq_right (by simp [h0])]
        by_cases h1 : inner = 1
        · subst h1
          rw [ite_eq_left (by decide)]
          by_cases hv10 : v = (1, 0)
          · subst hv10
            rw [ite_eq_left (by decide)]
            have hc10 : c (1, 0) = f (1, 0) - wQ (1, 0) := by
              have := hEq 1 0 (by omega)
              simp [hP_supp 1 0 (by omega)] at this ⊢
              linarith
            rw [← hc10]; exact hvalid_c (by omega)
          · rw [ite_eq_right (by simp [hv10])]
            by_cases hv00 : v = (0, 0)
            · subst hv00
              rw [ite_eq_left (by decide)]
              have hq01_done : (0, 1) ∈ done :=
                hdone_of_lex ((mem_expectedVertices_iff 2 1 _).mpr (by decide)) (by decide) (Or.inr ⟨rfl, by omega⟩)
              have hq01 : pairCoeff qAcc (0, 1) = wQ (0, 1) := hmatch (0, 1) hq01_done
              have hc03 : c (0, 3) = f (0, 3) + wP (0, 0) := by
                have := hEq 0 3 (by omega)
                simp [hP_supp 0 1 (by omega), hP_supp 0 2 (by omega), hP_supp 0 3 (by omega), hQ_supp 0 3 (by omega)] at this ⊢
                linarith
              have hc02 : c (0, 2) = f (0, 2) - wP (0, 0) := by
                have := hEq 0 2 (by omega)
                simp [hP_supp 0 1 (by omega), hP_supp 0 2 (by omega), hQ_supp 0 2 (by omega)] at this ⊢
                linarith
              have hc01 : c (0, 1) = f (0, 1) + wP (0, 0) - wQ (0, 1) := by
                have := hEq 0 1 (by omega)
                simp [hP_supp 0 1 (by omega)] at this ⊢
                linarith
              have hc00 : c (0, 0) = f (0, 0) - wP (0, 0) - wQ (0, 0) := by
                have := hEq 0 0 (by omega)
                simp at this ⊢
                linarith
              refine List.any_eq_true.mpr ⟨wP (0, 0), by rcases htopP 0 0 rfl with h | h <;> simp [h], ?_⟩
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, hq01, ← hc03, ← hc02, ← hc01, ← hc00]
              exact ⟨⟨⟨hvalid_c (by omega), hvalid_c (by omega)⟩, hvalid_c (by omega)⟩, hvalid_c (by omega)⟩
            · rw [ite_eq_right (by simp [hv00])]
        · rw [ite_eq_right (by simp [h1])]
          by_cases h2 : inner = 2
          · subst h2
            rw [ite_eq_left (by decide)]
            by_cases hv00 : v = (0, 0)
            · subst hv00
              rw [ite_eq_left (by decide)]
              have hc00 : c (0, 0) = f (0, 0) - wQ (0, 0) := by
                have := hEq 0 0 (by omega)
                simp [hP_supp 0 0 (by omega)] at this ⊢
                linarith
              rw [← hc00]; exact hvalid_c (by omega)
            · rw [ite_eq_right (by simp [hv00])]
          · rw [ite_eq_right (by simp [h2])]
    let qAcc' := if wQ v == 0 then qAcc else (v, wQ v) :: qAcc
    have hdone' : (done ++ [v]) ++ rest = (expectedVertices 2 inner).reverse := by
      simpa [List.append_assoc] using hsplit
    have hmatch' : ∀ u ∈ done ++ [v], pairCoeff qAcc' u = wQ u := by
      intro u hu
      have hq_not : pairCoeff qAcc v = 0 := by
        have hzero : ∀ (L : List ((ℕ × ℕ) × ℤ)), (∀ x ∈ L, x.1 ≠ v) → pairCoeff L v = 0 := by
          intro L hL
          induction L with
          | nil => rfl
          | cons x xs ihx =>
            rw [pairCoeff_cons, beq_false_of_ne (hL x List.mem_cons_self), ite_eq_right (by decide), zero_add]
            exact ihx fun y hy => hL y (List.mem_cons_of_mem _ hy)
        exact hzero qAcc fun x hx h => hv_not_done (h ▸ hkeys x hx)
      rcases List.mem_append.mp hu with hud | huv
      · have huv_ne : v ≠ u := fun h => hv_not_done (h ▸ hud)
        dsimp [qAcc']
        by_cases hw0 : wQ v == 0
        · rw [ite_eq_left hw0]; exact hmatch u hud
        · rw [ite_eq_right hw0, pairCoeff_cons, beq_false_of_ne huv_ne]; simp [hmatch u hud]
      · simp only [List.mem_singleton] at huv
        rw [huv]
        dsimp [qAcc']
        by_cases hw0 : wQ v == 0
        · rw [ite_eq_left hw0, hq_not]; exact (eq_of_beq hw0).symm
        · rw [ite_eq_right hw0, pairCoeff_cons, hq_not]; simp
    have hkeys' : ∀ x ∈ qAcc', x.1 ∈ done ++ [v] := by
      intro x hx
      dsimp [qAcc'] at hx
      split_ifs at hx
      · exact List.mem_append_left _ (hkeys x hx)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hkeys x hx')
    obtain ⟨qList, hq_mem, hq_match, hq_keys⟩ := ih (done ++ [v]) hdone' qAcc' hmatch' hkeys'
    refine ⟨qList, ?_, hq_match, hq_keys⟩
    dsimp only [solveM4Q]
    rw [List.mem_flatMap]
    refine ⟨c cell, hc_mem, ?_⟩
    rw [hval_eq, hguard, ite_eq_right (by decide), hokQ, ite_eq_right (by decide)]
    exact hq_mem

private theorem solveM4P_sound (inner : ℕ) (must may : ℕ × ℕ → Bool) (f wP wQ c : ℕ × ℕ → ℤ)
    (qVal : ℕ × ℕ → ℤ) (hqVal : ∀ v ∈ expectedVertices 2 inner, qVal v = wQ v)
    (hEq : ∀ ci cj, ci + cj + inner ≤ 4 →
      c (ci, cj) = f (ci, cj) +
        (if 3 ≤ cj then wP (ci, cj - 3) else 0) -
        (if 2 ≤ cj then wP (ci, cj - 2) else 0) +
        (if 1 ≤ cj then wP (ci, cj - 1) else 0) -
        wP (ci, cj) +
        (if 2 ≤ ci then wQ (ci - 2, cj) else 0) -
        wQ (ci, cj))
    (hP_supp : ∀ pi pj, 1 < pi + pj + inner → wP (pi, pj) = 0)
    (hQ_supp : ∀ qi qj, 2 < qi + qj + inner → wQ (qi, qj) = 0)
    (hc01 : ∀ ci cj, ci + cj + inner ≤ 4 → c (ci, cj) = 0 ∨ c (ci, cj) = 1)
    (hmust : ∀ ci cj, ci + cj + inner ≤ 4 → must (ci, cj) = true → c (ci, cj) = 1)
    (hmay : ∀ ci cj, ci + cj + inner ≤ 4 → may (ci, cj) = false → c (ci, cj) = 0)
    (htopP : ∀ pi pj, pi + pj + inner = 1 → wP (pi, pj) = 0 ∨ wP (pi, pj) = 1) :
    ∀ (done todo : List (ℕ × ℕ)),
      done ++ todo = expectedVertices 1 inner →
      ∀ pAcc : List ((ℕ × ℕ) × ℤ),
        (∀ u ∈ done, pairCoeff pAcc u = wP u) →
        (∀ x ∈ pAcc, x.1 ∈ done) →
        ∃ pList ∈ solveM4P inner must may (fun v => if must v then [1] else if may v then [0, 1] else [0])
            f qVal todo pAcc,
          (∀ u ∈ expectedVertices 1 inner, pairCoeff pList u = wP u) ∧
          (∀ x ∈ pList, x.1 ∈ expectedVertices 1 inner) := by
  let cellChoices (v : ℕ × ℕ) : List ℤ := if must v then [1] else if may v then [0, 1] else [0]
  have hpw : (expectedVertices 1 inner).Pairwise lexLt := expectedVertices_pairwise 1 inner
  have hnd : (expectedVertices 1 inner).Nodup := expectedVertices_nodup 1 inner
  have hvalid_c : ∀ {ci cj}, ci + cj + inner ≤ 4 → m4Valid must may (ci, cj) (c (ci, cj)) = true := by
    intro ci cj hle
    dsimp [m4Valid]
    rcases hc01 ci cj hle with h0 | h1
    · have hm : must (ci, cj) = false := Bool.eq_false_iff.mpr fun h => by
        have := hmust ci cj hle h; omega
      simp [h0, hm]
    · have hmy : may (ci, cj) = true := by
        by_contra hf
        have := hmay ci cj hle (Bool.eq_false_iff.mpr hf); omega
      simp [h1, hmy]
  intro done todo
  induction todo generalizing done with
  | nil =>
    intro hdone pAcc hmatch hkeys
    rw [List.append_nil] at hdone
    exact ⟨pAcc, by simp [solveM4P], fun u hu => hmatch u (hdone ▸ hu), fun x hx => hdone ▸ hkeys x hx⟩
  | cons v rest ih =>
    intro hsplit pAcc hmatch hkeys
    have hv_mem : v ∈ expectedVertices 1 inner := by rw [← hsplit]; simp
    have hv_bound : v.1 + v.2 + inner ≤ 1 := (mem_expectedVertices_iff 1 inner v).mp hv_mem
    have hv_not_done : v ∉ done := by
      have hnd' := hnd
      rw [← hsplit, List.nodup_append] at hnd'
      exact fun h => hnd'.2.2 v h v List.mem_cons_self rfl
    have hc_mem : c v ∈ cellChoices v := by
      dsimp [cellChoices]
      by_cases hm : must v = true
      · rw [ite_eq_left hm, List.mem_singleton]; exact hmust v.1 v.2 (by omega) hm
      · rw [ite_eq_right hm]
        by_cases hmy : may v = true
        · rw [ite_eq_left hmy]; rcases hc01 v.1 v.2 (by omega) with h0 | h1
          · simp [h0]
          · simp [h1]
        · have hmyf : may v = false := Bool.eq_false_iff.mpr hmy
          rw [ite_eq_right hmy, List.mem_singleton]; exact hmay v.1 v.2 (by omega) hmyf
    have hprevP : (if 1 ≤ v.2 then pairCoeff pAcc (v.1, v.2 - 1) else 0) =
        (if 1 ≤ v.2 then wP (v.1, v.2 - 1) else 0) := by
      by_cases h1 : 1 ≤ v.2
      · rw [ite_eq_left h1, ite_eq_left h1]
        have hpmem : (v.1, v.2 - 1) ∈ expectedVertices 1 inner :=
          (mem_expectedVertices_iff 1 inner _).mpr (by omega)
        rw [← hsplit, List.mem_append] at hpmem
        rcases hpmem with hp_done | hp_todo
        · exact hmatch _ hp_done
        · exfalso
          rcases List.mem_cons.mp hp_todo with hpeq | hp_rest
          · have : v.2 - 1 = v.2 := congrArg Prod.snd hpeq; omega
          · have hpw' := hpw
            rw [← hsplit, List.pairwise_append] at hpw'
            have hpw_vr := List.pairwise_cons.mp hpw'.2.1
            rcases hpw_vr.1 _ hp_rest with hlt | ⟨_, hlt⟩ <;> dsimp [lexLt] at hlt <;> omega
      · rw [ite_eq_right h1, ite_eq_right h1]
    have hval_eq : f v + (if 1 ≤ v.2 then pairCoeff pAcc (v.1, v.2 - 1) else 0) - qVal v - c v = wP v := by
      rw [hprevP, hqVal v ((mem_expectedVertices_iff 2 inner v).mpr (by omega))]
      have heqv := hEq v.1 v.2 (by omega)
      have h2j : ¬(2 ≤ v.2) := by omega
      have h3j : ¬(3 ≤ v.2) := by omega
      have h2i : ¬(2 ≤ v.1) := by omega
      change c v = f v + _ - _ + _ - wP v + _ - wQ v at heqv
      rw [ite_eq_right h3j, ite_eq_right h2j, ite_eq_right h2i] at heqv
      linarith
    have hguard : (v.1 + v.2 + inner == 1 && !(wP v == 0 || wP v == 1)) = false := by
      by_cases h1 : v.1 + v.2 + inner = 1
      · rcases htopP v.1 v.2 h1 with h0 | h1'
        · simp [h1, h0]
        · simp [h1, h1']
      · simp [beq_false_of_ne h1]
    have hokP : (if inner == 0 then
          if v == (0, 1) then
            let p00 := pairCoeff pAcc (0, 0)
            m4Valid must may (0, 4) (f (0, 4) + wP v) &&
            m4Valid must may (0, 3) (f (0, 3) + p00 - wP v) &&
            m4Valid must may (0, 2) (f (0, 2) - p00 + wP v - qVal (0, 2))
          else if v == (1, 0) then
            m4Valid must may (1, 3) (f (1, 3) + wP v) &&
            m4Valid must may (1, 2) (f (1, 2) - wP v) &&
            m4Valid must may (1, 1) (f (1, 1) + wP v - qVal (1, 1))
          else true
        else if inner == 1 then
          if v == (0, 0) then
            m4Valid must may (0, 3) (f (0, 3) + wP v) && m4Valid must may (0, 2) (f (0, 2) - wP v)
          else true
        else true) = true := by
      by_cases h0 : inner = 0
      · subst h0
        rw [ite_eq_left (by decide)]
        by_cases hv01 : v = (0, 1)
        · subst hv01
          rw [ite_eq_left (by decide), Bool.and_eq_true, Bool.and_eq_true]
          have hp00_done : (0, 0) ∈ done := by
            have hmem : (0, 0) ∈ expectedVertices 1 0 := (mem_expectedVertices_iff 1 0 _).mpr (by decide)
            rw [← hsplit, List.mem_append] at hmem
            rcases hmem with hd | ht
            · exact hd
            · exfalso
              rcases List.mem_cons.mp ht with heq0 | hrest
              · cases heq0
              · have hpw' := hpw
                rw [← hsplit, List.pairwise_append] at hpw'
                have hpw_vr := List.pairwise_cons.mp hpw'.2.1
                rcases hpw_vr.1 _ hrest with hlt | ⟨_, hlt⟩ <;> dsimp [lexLt] at hlt <;> omega
          have hp00 : pairCoeff pAcc (0, 0) = wP (0, 0) := hmatch (0, 0) hp00_done
          have hq02 : qVal (0, 2) = wQ (0, 2) := hqVal (0, 2) ((mem_expectedVertices_iff 2 0 _).mpr (by decide))
          have hc04 : c (0, 4) = f (0, 4) + wP (0, 1) := by
            have := hEq 0 4 (by omega)
            simp [hP_supp 0 2 (by omega), hP_supp 0 3 (by omega), hP_supp 0 4 (by omega), hQ_supp 0 4 (by omega)] at this ⊢
            linarith
          have hc03 : c (0, 3) = f (0, 3) + wP (0, 0) - wP (0, 1) := by
            have := hEq 0 3 (by omega)
            simp [hP_supp 0 2 (by omega), hP_supp 0 3 (by omega), hQ_supp 0 3 (by omega)] at this ⊢
            linarith
          have hc02 : c (0, 2) = f (0, 2) - wP (0, 0) + wP (0, 1) - wQ (0, 2) := by
            have := hEq 0 2 (by omega)
            simp [hP_supp 0 2 (by omega)] at this ⊢
            linarith
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [← hc04]; exact hvalid_c (by omega)
          · rw [hp00, ← hc03]; exact hvalid_c (by omega)
          · rw [hp00, hq02, ← hc02]; exact hvalid_c (by omega)
        · rw [ite_eq_right (by simp [hv01])]
          by_cases hv10 : v = (1, 0)
          · subst hv10
            rw [ite_eq_left (by decide), Bool.and_eq_true, Bool.and_eq_true]
            have hq11 : qVal (1, 1) = wQ (1, 1) := hqVal (1, 1) ((mem_expectedVertices_iff 2 0 _).mpr (by decide))
            have hc13 : c (1, 3) = f (1, 3) + wP (1, 0) := by
              have := hEq 1 3 (by omega)
              simp [hP_supp 1 1 (by omega), hP_supp 1 2 (by omega), hP_supp 1 3 (by omega), hQ_supp 1 3 (by omega)] at this ⊢
              linarith
            have hc12 : c (1, 2) = f (1, 2) - wP (1, 0) := by
              have := hEq 1 2 (by omega)
              simp [hP_supp 1 1 (by omega), hP_supp 1 2 (by omega), hQ_supp 1 2 (by omega)] at this ⊢
              linarith
            have hc11 : c (1, 1) = f (1, 1) + wP (1, 0) - wQ (1, 1) := by
              have := hEq 1 1 (by omega)
              simp [hP_supp 1 1 (by omega)] at this ⊢
              linarith
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · rw [← hc13]; exact hvalid_c (by omega)
            · rw [← hc12]; exact hvalid_c (by omega)
            · rw [hq11, ← hc11]; exact hvalid_c (by omega)
          · rw [ite_eq_right (by simp [hv10])]
      · rw [ite_eq_right (by simp [h0])]
        by_cases h1 : inner = 1
        · subst h1
          rw [ite_eq_left (by decide)]
          by_cases hv00 : v = (0, 0)
          · subst hv00
            rw [ite_eq_left (by decide), Bool.and_eq_true]
            have hc03 : c (0, 3) = f (0, 3) + wP (0, 0) := by
              have := hEq 0 3 (by omega)
              simp [hP_supp 0 1 (by omega), hP_supp 0 2 (by omega), hP_supp 0 3 (by omega), hQ_supp 0 3 (by omega)] at this ⊢
              linarith
            have hc02 : c (0, 2) = f (0, 2) - wP (0, 0) := by
              have := hEq 0 2 (by omega)
              simp [hP_supp 0 1 (by omega), hP_supp 0 2 (by omega), hQ_supp 0 2 (by omega)] at this ⊢
              linarith
            refine ⟨?_, ?_⟩
            · rw [← hc03]; exact hvalid_c (by omega)
            · rw [← hc02]; exact hvalid_c (by omega)
          · rw [ite_eq_right (by simp [hv00])]
        · rw [ite_eq_right (by simp [h1])]
    let pAcc' := if wP v == 0 then pAcc else (v, wP v) :: pAcc
    have hdone' : (done ++ [v]) ++ rest = expectedVertices 1 inner := by
      simpa [List.append_assoc] using hsplit
    have hmatch' : ∀ u ∈ done ++ [v], pairCoeff pAcc' u = wP u := by
      intro u hu
      have hp_not : pairCoeff pAcc v = 0 := by
        have hzero : ∀ (L : List ((ℕ × ℕ) × ℤ)), (∀ x ∈ L, x.1 ≠ v) → pairCoeff L v = 0 := by
          intro L hL
          induction L with
          | nil => rfl
          | cons x xs ihx =>
            rw [pairCoeff_cons, beq_false_of_ne (hL x List.mem_cons_self), ite_eq_right (by decide), zero_add]
            exact ihx fun y hy => hL y (List.mem_cons_of_mem _ hy)
        exact hzero pAcc fun x hx h => hv_not_done (h ▸ hkeys x hx)
      rcases List.mem_append.mp hu with hud | huv
      · have huv_ne : v ≠ u := fun h => hv_not_done (h ▸ hud)
        dsimp [pAcc']
        by_cases hw0 : wP v == 0
        · rw [ite_eq_left hw0]; exact hmatch u hud
        · rw [ite_eq_right hw0, pairCoeff_cons, beq_false_of_ne huv_ne]; simp [hmatch u hud]
      · simp only [List.mem_singleton] at huv
        rw [huv]
        dsimp [pAcc']
        by_cases hw0 : wP v == 0
        · rw [ite_eq_left hw0, hp_not]; exact (eq_of_beq hw0).symm
        · rw [ite_eq_right hw0, pairCoeff_cons, hp_not]; simp
    have hkeys' : ∀ x ∈ pAcc', x.1 ∈ done ++ [v] := by
      intro x hx
      dsimp [pAcc'] at hx
      split_ifs at hx
      · exact List.mem_append_left _ (hkeys x hx)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hkeys x hx')
    obtain ⟨pList, hp_mem, hp_match, hp_keys⟩ := ih (done ++ [v]) hdone' pAcc' hmatch' hkeys'
    refine ⟨pList, ?_, hp_match, hp_keys⟩
    dsimp only [solveM4P]
    rw [List.mem_flatMap]
    refine ⟨c v, hc_mem, ?_⟩
    rw [hval_eq, hguard, ite_eq_right (by decide), hokP, ite_eq_right (by decide)]
    exact hp_mem

private theorem collectVisitedM4_sound (inner : ℕ) (must may : ℕ × ℕ → Bool)
    (f pVal qVal wP wQ c : ℕ × ℕ → ℤ)
    (hpVal : ∀ v, pVal v = wP v) (hqVal : ∀ v, qVal v = wQ v)
    (hEq : ∀ ci cj, ci + cj + inner ≤ 4 →
      c (ci, cj) = f (ci, cj) +
        (if 3 ≤ cj then wP (ci, cj - 3) else 0) -
        (if 2 ≤ cj then wP (ci, cj - 2) else 0) +
        (if 1 ≤ cj then wP (ci, cj - 1) else 0) -
        wP (ci, cj) +
        (if 2 ≤ ci then wQ (ci - 2, cj) else 0) -
        wQ (ci, cj))
    (hc01 : ∀ ci cj, ci + cj + inner ≤ 4 → c (ci, cj) = 0 ∨ c (ci, cj) = 1)
    (hmust : ∀ ci cj, ci + cj + inner ≤ 4 → must (ci, cj) = true → c (ci, cj) = 1)
    (hmay : ∀ ci cj, ci + cj + inner ≤ 4 → may (ci, cj) = false → c (ci, cj) = 0)
    (cells : List (ℕ × ℕ)) (hcells : ∀ v ∈ cells, v.1 + v.2 + inner ≤ 4) :
    ∃ vis, collectVisitedM4 must may f pVal qVal cells = some vis ∧
      (∀ v ∈ cells, v ∈ vis ↔ c v = 1) ∧
      (∀ v ∈ vis, v ∈ cells) := by
  induction cells with
  | nil => exact ⟨[], rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons v rest ih =>
    rcases v with ⟨ci, cj⟩
    have hv_b : ci + cj + inner ≤ 4 := hcells (ci, cj) List.mem_cons_self
    obtain ⟨vis, hvis_eq, hvis_iff, hvis_sub⟩ :=
      ih (fun u hu => hcells u (List.mem_cons_of_mem _ hu))
    have hrhs : f (ci, cj) +
        (if 3 ≤ cj then pVal (ci, cj - 3) else 0) -
        (if 2 ≤ cj then pVal (ci, cj - 2) else 0) +
        (if 1 ≤ cj then pVal (ci, cj - 1) else 0) -
        pVal (ci, cj) +
        (if 2 ≤ ci then qVal (ci - 2, cj) else 0) -
        qVal (ci, cj) = c (ci, cj) := by
      simp_rw [hpVal, hqVal]
      exact (hEq ci cj hv_b).symm
    have hok : ((c (ci, cj) == 0 || c (ci, cj) == 1) &&
        (!must (ci, cj) || c (ci, cj) == 1) && (may (ci, cj) || c (ci, cj) == 0)) = true := by
      rcases hc01 ci cj hv_b with h0 | h1
      · have hm : must (ci, cj) = false := Bool.eq_false_iff.mpr fun h => by
          have := hmust ci cj hv_b h; omega
        simp [h0, hm]
      · have hmy : may (ci, cj) = true := by
          by_contra hmy_f
          have := hmay ci cj hv_b (Bool.eq_false_iff.mpr hmy_f)
          omega
        simp [h1, hmy]
    refine ⟨if c (ci, cj) == 1 then (ci, cj) :: vis else vis, ?_, ?_, ?_⟩
    · dsimp only [collectVisitedM4]
      rw [hrhs, hok, ite_eq_left rfl, hvis_eq]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu_rest
      · by_cases hc1 : c (ci, cj) = 1
        · simp [hc1]
        · have hne : (c (ci, cj) == 1) = false := beq_false_of_ne hc1
          rw [ite_eq_right (by simp [hne])]
          constructor
          · intro hmem; exact absurd ((hvis_iff _ (hvis_sub _ hmem)).mp hmem) hc1
          · intro h1; exact absurd h1 hc1
      · by_cases hc1 : c (ci, cj) == 1
        · rw [ite_eq_left hc1, List.mem_cons]
          constructor
          · rintro (rfl | hmem)
            · exact eq_of_beq hc1
            · exact (hvis_iff u hu_rest).mp hmem
          · intro huc; exact Or.inr ((hvis_iff u hu_rest).mpr huc)
        · rw [ite_eq_right hc1]
          exact hvis_iff u hu_rest
    · intro u hu
      split_ifs at hu
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hvis_sub u hu')
      · exact List.mem_cons_of_mem _ (hvis_sub u hu)

theorem solveBlockM4_sound (inner : ℕ) (must may : ℕ × ℕ → Bool) (f wP wQ c : ℕ × ℕ → ℤ)
    (hEq : ∀ ci cj, ci + cj + inner ≤ 4 →
      c (ci, cj) = f (ci, cj) +
        (if 3 ≤ cj then wP (ci, cj - 3) else 0) -
        (if 2 ≤ cj then wP (ci, cj - 2) else 0) +
        (if 1 ≤ cj then wP (ci, cj - 1) else 0) -
        wP (ci, cj) +
        (if 2 ≤ ci then wQ (ci - 2, cj) else 0) -
        wQ (ci, cj))
    (hP_supp : ∀ pi pj, 1 < pi + pj + inner → wP (pi, pj) = 0)
    (hQ_supp : ∀ qi qj, 2 < qi + qj + inner → wQ (qi, qj) = 0)
    (hc01 : ∀ ci cj, ci + cj + inner ≤ 4 → c (ci, cj) = 0 ∨ c (ci, cj) = 1)
    (hmust : ∀ ci cj, ci + cj + inner ≤ 4 → must (ci, cj) = true → c (ci, cj) = 1)
    (hmay : ∀ ci cj, ci + cj + inner ≤ 4 → may (ci, cj) = false → c (ci, cj) = 0)
    (htopP : ∀ pi pj, pi + pj + inner = 1 → wP (pi, pj) = 0 ∨ wP (pi, pj) = 1)
    (htopQ : ∀ qi qj, qi + qj + inner = 2 → wQ (qi, qj) = 0 ∨ wQ (qi, qj) = 1) :
    ∃ pList qList visited,
      (pList, qList, visited) ∈ solveBlockM4 inner must may f ∧
      (∀ v ∈ expectedVertices 4 inner, v ∈ visited ↔ c v = 1) ∧
      (∀ v ∈ expectedVertices 1 inner, pairCoeff pList v = wP v) ∧
      (∀ v ∈ expectedVertices 2 inner, pairCoeff qList v = wQ v) ∧
      (∀ x ∈ pList, x.1 ∈ expectedVertices 1 inner) ∧
      (∀ x ∈ qList, x.1 ∈ expectedVertices 2 inner) ∧
      (∀ v ∈ visited, v ∈ expectedVertices 4 inner) := by
  obtain ⟨qList, hq_mem, hq_match, hq_keys⟩ :=
    solveM4Q_sound inner must may f wP wQ c hEq hP_supp hQ_supp hc01 hmust hmay htopP htopQ
      [] (expectedVertices 2 inner).reverse rfl [] (fun _ h => by simp at h) (fun _ h => by simp at h)
  obtain ⟨pList, hp_mem, hp_match, hp_keys⟩ :=
    solveM4P_sound inner must may f wP wQ c (pairCoeff qList) hq_match hEq hP_supp hQ_supp hc01 hmust hmay htopP
      [] (expectedVertices 1 inner) rfl [] (fun _ h => by simp at h) (fun _ h => by simp at h)
  have hp_all : ∀ v, pairCoeff pList v = wP v := by
    intro v
    by_cases hv : v ∈ expectedVertices 1 inner
    · exact hp_match v hv
    · have hv_gt : 1 < v.1 + v.2 + inner := by
        by_contra hle
        exact hv ((mem_expectedVertices_iff 1 inner v).mpr (by omega))
      rw [hP_supp v.1 v.2 hv_gt]
      have hzero : ∀ (L : List ((ℕ × ℕ) × ℤ)), (∀ x ∈ L, x.1 ≠ v) → pairCoeff L v = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons x xs ihx =>
          rw [pairCoeff_cons, beq_false_of_ne (hL x List.mem_cons_self), ite_eq_right (by decide), zero_add]
          exact ihx fun y hy => hL y (List.mem_cons_of_mem _ hy)
      exact hzero pList fun x hx h => hv (h ▸ hp_keys x hx)
  have hq_all : ∀ v, pairCoeff qList v = wQ v := by
    intro v
    by_cases hv : v ∈ expectedVertices 2 inner
    · exact hq_match v hv
    · have hv_gt : 2 < v.1 + v.2 + inner := by
        by_contra hle
        exact hv ((mem_expectedVertices_iff 2 inner v).mpr (by omega))
      rw [hQ_supp v.1 v.2 hv_gt]
      have hzero : ∀ (L : List ((ℕ × ℕ) × ℤ)), (∀ x ∈ L, x.1 ≠ v) → pairCoeff L v = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons x xs ihx =>
          rw [pairCoeff_cons, beq_false_of_ne (hL x List.mem_cons_self), ite_eq_right (by decide), zero_add]
          exact ihx fun y hy => hL y (List.mem_cons_of_mem _ hy)
      exact hzero qList fun x hx h => hv (h ▸ hq_keys x hx)
  obtain ⟨visited, hvis_eq, hvis_iff, hvis_sub⟩ :=
    collectVisitedM4_sound inner must may f (pairCoeff pList) (pairCoeff qList) wP wQ c
      hp_all hq_all hEq hc01 hmust hmay (expectedVertices 4 inner)
      (fun v hv => (mem_expectedVertices_iff 4 inner v).mp hv)
  have hvalid_c : ∀ {ci cj}, ci + cj + inner ≤ 4 → m4Valid must may (ci, cj) (c (ci, cj)) = true := by
    intro ci cj hle
    dsimp [m4Valid]
    rcases hc01 ci cj hle with h0 | h1
    · have hm : must (ci, cj) = false := Bool.eq_false_iff.mpr fun h => by
        have := hmust ci cj hle h; omega
      simp [h0, hm]
    · have hmy : may (ci, cj) = true := by
        by_contra hf
        have := hmay ci cj hle (Bool.eq_false_iff.mpr hf); omega
      simp [h1, hmy]
  have hpre : (if inner == 0 then
        ([0, 1] : List ℤ).any (fun p10 =>
          m4Valid must may (1, 3) (f (1, 3) + p10) && m4Valid must may (1, 2) (f (1, 2) - p10)) &&
        ([0, 1] : List ℤ).any (fun p01 =>
          m4Valid must may (0, 4) (f (0, 4) + p01))
      else if inner == 1 then
        ([0, 1] : List ℤ).any (fun p00 =>
          m4Valid must may (0, 3) (f (0, 3) + p00) && m4Valid must may (0, 2) (f (0, 2) - p00)) &&
        m4Valid must may (1, 1) (f (1, 1)) && m4Valid must may (1, 2) (f (1, 2))
      else if inner == 2 then
        m4Valid must may (0, 1) (f (0, 1)) && m4Valid must may (0, 2) (f (0, 2)) &&
        m4Valid must may (1, 0) (f (1, 0)) && m4Valid must may (1, 1) (f (1, 1))
      else true) = true := by
    by_cases h0 : inner = 0
    · subst h0
      rw [ite_eq_left (by decide), Bool.and_eq_true]
      have hc13 : c (1, 3) = f (1, 3) + wP (1, 0) := by
        have := hEq 1 3 (by omega)
        simp [hP_supp 1 1 (by omega), hP_supp 1 2 (by omega), hP_supp 1 3 (by omega), hQ_supp 1 3 (by omega)] at this ⊢
        linarith
      have hc12 : c (1, 2) = f (1, 2) - wP (1, 0) := by
        have := hEq 1 2 (by omega)
        simp [hP_supp 1 1 (by omega), hP_supp 1 2 (by omega), hQ_supp 1 2 (by omega)] at this ⊢
        linarith
      have hc04 : c (0, 4) = f (0, 4) + wP (0, 1) := by
        have := hEq 0 4 (by omega)
        simp [hP_supp 0 2 (by omega), hP_supp 0 3 (by omega), hP_supp 0 4 (by omega), hQ_supp 0 4 (by omega)] at this ⊢
        linarith
      constructor
      · refine List.any_eq_true.mpr ⟨wP (1, 0), by rcases htopP 1 0 rfl with h | h <;> simp [h], ?_⟩
        rw [Bool.and_eq_true, ← hc13, ← hc12]
        exact ⟨hvalid_c (by omega), hvalid_c (by omega)⟩
      · refine List.any_eq_true.mpr ⟨wP (0, 1), by rcases htopP 0 1 rfl with h | h <;> simp [h], ?_⟩
        rw [← hc04]
        exact hvalid_c (by omega)
    · rw [ite_eq_right (by simp [h0])]
      by_cases h1 : inner = 1
      · subst h1
        rw [ite_eq_left (by decide), Bool.and_eq_true, Bool.and_eq_true]
        have hc03 : c (0, 3) = f (0, 3) + wP (0, 0) := by
          have := hEq 0 3 (by omega)
          simp [hP_supp 0 1 (by omega), hP_supp 0 2 (by omega), hP_supp 0 3 (by omega), hQ_supp 0 3 (by omega)] at this ⊢
          linarith
        have hc02 : c (0, 2) = f (0, 2) - wP (0, 0) := by
          have := hEq 0 2 (by omega)
          simp [hP_supp 0 1 (by omega), hP_supp 0 2 (by omega), hQ_supp 0 2 (by omega)] at this ⊢
          linarith
        have hc11 : c (1, 1) = f (1, 1) := by
          have := hEq 1 1 (by omega)
          simp [hP_supp 1 0 (by omega), hP_supp 1 1 (by omega), hQ_supp 1 1 (by omega)] at this ⊢
          linarith
        have hc12 : c (1, 2) = f (1, 2) := by
          have := hEq 1 2 (by omega)
          simp [hP_supp 1 0 (by omega), hP_supp 1 1 (by omega), hP_supp 1 2 (by omega), hQ_supp 1 2 (by omega)] at this ⊢
          linarith
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · refine List.any_eq_true.mpr ⟨wP (0, 0), by rcases htopP 0 0 rfl with h | h <;> simp [h], ?_⟩
          rw [Bool.and_eq_true, ← hc03, ← hc02]
          exact ⟨hvalid_c (by omega), hvalid_c (by omega)⟩
        · rw [← hc11]; exact hvalid_c (by omega)
        · rw [← hc12]; exact hvalid_c (by omega)
      · rw [ite_eq_right (by simp [h1])]
        by_cases h2 : inner = 2
        · subst h2
          rw [ite_eq_left (by decide), Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
          have hc01 : c (0, 1) = f (0, 1) := by
            have := hEq 0 1 (by omega)
            simp [hP_supp 0 0 (by omega), hP_supp 0 1 (by omega), hQ_supp 0 1 (by omega)] at this ⊢
            linarith
          have hc02 : c (0, 2) = f (0, 2) := by
            have := hEq 0 2 (by omega)
            simp [hP_supp 0 0 (by omega), hP_supp 0 1 (by omega), hP_supp 0 2 (by omega), hQ_supp 0 2 (by omega)] at this ⊢
            linarith
          have hc10 : c (1, 0) = f (1, 0) := by
            have := hEq 1 0 (by omega)
            simp [hP_supp 1 0 (by omega), hQ_supp 1 0 (by omega)] at this ⊢
            linarith
          have hc11 : c (1, 1) = f (1, 1) := by
            have := hEq 1 1 (by omega)
            simp [hP_supp 1 0 (by omega), hP_supp 1 1 (by omega), hQ_supp 1 1 (by omega)] at this ⊢
            linarith
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [← hc01]; exact hvalid_c (by omega)
          · rw [← hc02]; exact hvalid_c (by omega)
          · rw [← hc10]; exact hvalid_c (by omega)
          · rw [← hc11]; exact hvalid_c (by omega)
        · rw [ite_eq_right (by simp [h2])]
  refine ⟨pList, qList, visited, ?_, hvis_iff, hp_match, hq_match, hp_keys, hq_keys, hvis_sub⟩
  dsimp only [solveBlockM4]
  rw [ite_eq_right (by rw [hpre]; decide), List.mem_flatMap]
  refine ⟨qList, hq_mem, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨pList, hp_mem, ?_⟩
  rw [hvis_eq]

end FlowGraphAndSolver

section CertificateChecker

mutual
inductive ChildAction where
  | prunePenult : ChildAction
  | pruneUD : List ℕ → List ℕ → ChildAction
  | step : FlowTree → ChildAction
  deriving Repr

inductive FlowTree where
  | killMid : List ℕ → List ((ℕ × ℕ) × (List ℕ × List ℕ)) → FlowTree
  | killPart : List ℕ → ℕ → List ((ℕ × ℕ) × (List ℕ × List ℕ)) → FlowTree
  | focusBranch : List ℕ → List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))) →
      List (ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))) → FlowTree
  | branch : List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))) → List ChildAction → FlowTree
  deriving Repr
end

inductive FlowMode where
  | cap3
  | branchA
  | branchB
  | branchD
  | m4
  deriving DecidableEq, Repr

def FlowMode.cap : FlowMode → ℕ
  | .cap3 => 3
  | _ => 4

def FlowMode.d : FlowMode → ℕ
  | .cap3 => 1
  | .branchA => 2
  | .branchB => 2
  | .branchD => 1
  | .m4 => 1

def FlowMode.e : FlowMode → ℕ
  | .cap3 => 1
  | .branchA => 1
  | .branchB => 1
  | .branchD => 2
  | .m4 => 2

def FlowMode.isM4 : FlowMode → Bool
  | .m4 => true
  | _ => false

def FlowMode.bgs : FlowMode → List BlockGraph
  | .cap3 => bgCap3
  | .branchA => bg21
  | .branchB => bg21
  | .branchD => bg12
  | .m4 => []

def runsCap : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, lim => (List.range (lim + 1)).flatMap fun first =>
      (runsCap n (lim - first)).map (first :: ·)

def midOfRuns (rs : List ℕ) : List ℕ := (rs.drop 1).dropLast

def dedupNew (seen : List (List AB)) : List (List AB) → List (List AB)
  | [] => []
  | w :: ws => if seen.elem w then dedupNew seen ws else w :: dedupNew (w :: seen) ws

def dedupAppend (base extra : List (List AB)) : List (List AB) :=
  base ++ dedupNew base extra

def listNodupB {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && listNodupB xs

def extractMidPair (mid : List ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | i :: rest =>
    if rest.isEmpty then none
    else if rest.dropLast == mid then some (i, rest.getLast!)
    else none

def knownForMid (pastP pastQ : List RunPoly) (r : ℕ) (mid : List ℕ) : List ((ℕ × ℕ) × ℤ) :=
  let t1 := (List.range r).flatMap fun i =>
    let pref := mid.take i
    let suf := mid.drop i
    (pastP.getD i []).flatMap fun (x, cx) =>
      if cx == 0 || x.tail != pref then [] else
      (pastQ.getD (r - 1 - i) []).filterMap fun (y, cy) =>
        if cy == 0 || y.dropLast != suf then none else
        some ((x.head!, y.getLast!), cx * cy)
  let t2 := (List.range (r - 1)).flatMap fun k =>
    let i := k + 1
    let pref := mid.take k
    let target := mid.getD k 0
    let suf := mid.drop i
    (pastP.getD i []).flatMap fun (x, cx) =>
      if cx == 0 || x.tail.dropLast != pref then [] else
      (pastQ.getD (r - i) []).flatMap fun (y, cy) =>
        if cy == 0 || y.tail.dropLast != suf then [] else
        let s := x.getLast! + y.head!
        let c := cx * cy
        if s + 1 == target then [((x.head!, y.getLast!), c)]
        else if s == target then [((x.head!, y.getLast!), -c)]
        else []
  t1 ++ t2

def pairMergeAux (k : ℕ × ℕ) (v : ℤ) : List ((ℕ × ℕ) × ℤ) → List ((ℕ × ℕ) × ℤ)
  | [] => if v == 0 then [] else [(k, v)]
  | (k0, v0) :: rest =>
    if k == k0 then
      let nv := v0 + v
      if nv == 0 then rest else (k0, nv) :: rest
    else (k0, v0) :: pairMergeAux k v rest

def pairNormFast (L : List ((ℕ × ℕ) × ℤ)) : List ((ℕ × ℕ) × ℤ) :=
  L.foldl (fun acc (k, v) => if v == 0 then acc else pairMergeAux k v acc) []

def partImpossible (g : BlockGraph) (must may : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℤ) : Bool :=
  g.parts.any fun part =>
    let total := (part.map f).sum
    let mandatory := (part.filter must).length
    let optional := (part.filter fun v => !must v && may v).length
    total < (mandatory : ℤ) || ((mandatory + optional : ℕ) : ℤ) < total

def activeMids (cap rank : ℕ) (known : RunPoly) (reqRuns : List (List ℕ)) : List (List ℕ) :=
  (runsCap (rank - 1) cap).filter fun mid =>
    mid.sum == 0 ||
    known.any (fun (k, v) => v != 0 && midOfRuns k == mid) ||
    reqRuns.any (fun k => midOfRuns k == mid)

def checkDisWitnesses (mid : List ℕ) (partialWords : List (List AB))
    (dis : List ((ℕ × ℕ) × (List ℕ × List ℕ))) : Bool :=
  dis.all fun (v, (xs, ys)) =>
    verifyUDFail (runsWord (v.1 :: mid ++ [v.2]) :: partialWords) xs ys

def runBlockSolver (mode : FlowMode) (mid : List ℕ) (knownMid : List ((ℕ × ℕ) × ℤ))
    (reqRuns : List (List ℕ)) (dis : List ((ℕ × ℕ) × (List ℕ × List ℕ))) :
    List (RunPoly × RunPoly × List (List ℕ)) :=
  let reqMid : List (ℕ × ℕ) := reqRuns.filterMap (extractMidPair mid)
  let disKeys : List (ℕ × ℕ) := dis.map Prod.fst
  let kn := pairNormFast knownMid
  let must : ℕ × ℕ → Bool := fun v => reqMid.elem v
  let may : ℕ × ℕ → Bool := fun v => !(disKeys.elem v)
  let f : ℕ × ℕ → ℤ := fun v => pairCoeff kn v
  let bg := mode.bgs.getD mid.sum default
  if !mode.isM4 && partImpossible bg must may f then []
  else
    let raw :=
      if mode.isM4 then
        solveBlockM4 mid.sum must may f
      else
        solveBlockM2 bg must may f
    raw.map fun (pL, qL, vis) =>
      let pM := pL.reverse.map fun (v, c) => (v.1 :: mid ++ [v.2], c)
      let qM := qL.reverse.map fun (v, c) => (v.1 :: mid ++ [v.2], c)
      let visSorted :=
        if mode.isM4 then vis
        else bg.vertices.filter (vis.elem ·)
      let codeM := visSorted.map fun v => v.1 :: mid ++ [v.2]
      (pM, qM, codeM)

def checkKillPart (mode : FlowMode) (rank : ℕ) (pastP pastQ : List RunPoly)
    (partialWords : List (List AB)) (mid : List ℕ) (partIdx : ℕ)
    (dis : List ((ℕ × ℕ) × (List ℕ × List ℕ))) : Bool :=
  !mode.isM4 &&
  mid.length == rank - 1 && mid.sum ≤ mode.cap &&
  (let bg := mode.bgs.getD mid.sum default
   partIdx < bg.parts.length &&
   checkDisWitnesses mid partialWords dis &&
   (let part := bg.parts.getD partIdx []
    let knownMid := pairNormFast (knownForMid pastP pastQ rank mid)
    let reqRuns := partialWords.filterMap fun w =>
      if aCount w == rank then some (wordToRuns w) else none
    let reqMid := reqRuns.filterMap (extractMidPair mid)
    let disKeys := dis.map Prod.fst
    let must : ℕ × ℕ → Bool := fun v => reqMid.elem v
    let may : ℕ × ℕ → Bool := fun v => !(disKeys.elem v)
    let f : ℕ × ℕ → ℤ := fun v => pairCoeff knownMid v
    let total := (part.map f).sum
    let mandatory := (part.filter must).length
    let optional := (part.filter fun v => !must v && may v).length
    total < (mandatory : ℤ) || ((mandatory + optional : ℕ) : ℤ) < total))

def checkFocusKills (mode : FlowMode) (rank : ℕ) (targetMid : List ℕ)
    (pastP pastQ : List RunPoly) (partialWords : List (List AB))
    (pastPTops pastQTops : List (List ℕ)) :
    List (List (RunPoly × RunPoly × List (List ℕ))) →
    List (ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))) → Bool
  | [], [] => true
  | choices :: combosRest, (partIdx, dis) :: killsRest =>
      let pR : RunPoly := choices.flatMap (·.1)
      let qR : RunPoly := choices.flatMap (·.2.1)
      let codeR : List (List ℕ) := choices.flatMap (·.2.2)
      let newP := pastP ++ [pR]
      let newQ := pastQ ++ [qR]
      let pTops := pastPTops ++ pR.filterMap fun (rs, _) =>
        if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none
      let qTops := pastQTops ++ qR.filterMap fun (rs, _) =>
        if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none
      let forcedWords := pTops.flatMap fun rs1 =>
        qTops.map fun rs2 => runsWord (mergeRuns 1 rs1 rs2)
      let codeWords := codeR.map runsWord
      let newPartial := dedupAppend partialWords (codeWords ++ forcedWords)
      checkKillPart mode (rank + 1) newP newQ newPartial targetMid partIdx dis &&
      checkFocusKills mode rank targetMid pastP pastQ partialWords
        pastPTops pastQTops combosRest killsRest
  | _, _ => false

mutual
def checkFlowTree (mode : FlowMode) (rank : ℕ) (pastP pastQ : List RunPoly)
    (partialWords : List (List AB)) : FlowTree → Bool
  | .killMid mid dis =>
      let knownMid := knownForMid pastP pastQ rank mid
      let reqRuns := partialWords.filterMap fun w =>
        if aCount w == rank then some (wordToRuns w) else none
      (mid.length == rank - 1 && mid.sum ≤ mode.cap) &&
      checkDisWitnesses mid partialWords dis &&
      (runBlockSolver mode mid knownMid reqRuns dis).isEmpty
  | .killPart mid partIdx dis =>
      checkKillPart mode rank pastP pastQ partialWords mid partIdx dis
  | .focusBranch targetMid focusInfo killParts =>
      let focusMids := focusInfo.map Prod.fst
      if !(!mode.isM4 && targetMid.length == rank && targetMid.sum ≤ mode.cap &&
          listNodupB focusMids &&
          focusMids.all (fun mid => mid.length == rank - 1 && mid.sum ≤ mode.cap) &&
          focusMids.elem targetMid.dropLast &&
          focusMids.elem targetMid.tail) then false
      else if !(focusInfo.all fun (mid, dis) => checkDisWitnesses mid partialWords dis) then false
      else
        let reqRuns := partialWords.filterMap fun w =>
          if aCount w == rank then some (wordToRuns w) else none
        let framesOpts := focusInfo.map fun (mid, dis) =>
          let knownMid := knownForMid pastP pastQ rank mid
          runBlockSolver mode mid knownMid reqRuns dis
        if framesOpts.any (·.isEmpty) then false
        else
          let frames := framesOpts.filter fun opts =>
            match opts with
            | [([], [], [])] => false
            | _ => true
          let combos := listProduct frames
          let pastPTops := pastP.flatMap fun layer =>
            layer.filterMap fun (rs, _) =>
              if rpCoeff layer rs != 0 && rs.sum == mode.d then some rs else none
          let pastQTops := pastQ.flatMap fun layer =>
            layer.filterMap fun (rs, _) =>
              if rpCoeff layer rs != 0 && rs.sum == mode.e then some rs else none
          checkFocusKills mode rank targetMid pastP pastQ partialWords
            pastPTops pastQTops combos killParts
  | .branch activeInfo children =>
      let known := knownRaw pastP pastQ rank
      let reqRuns := partialWords.filterMap fun w =>
        if aCount w == rank then some (wordToRuns w) else none
      let mids := activeInfo.map Prod.fst
      if !(listNodupB mids &&
          mids.all (fun mid => mid.length == rank - 1 && mid.sum ≤ mode.cap) &&
          mids.elem (List.replicate (rank - 1) 0) &&
          (rpNorm (known.filter fun (k, _) => !(mids.elem (midOfRuns k)))).isEmpty &&
          reqRuns.all (fun k => mids.elem (midOfRuns k))) then false
      else if !(activeInfo.all fun (mid, dis) => checkDisWitnesses mid partialWords dis) then false
      else
        let framesOpts := activeInfo.map fun (mid, dis) =>
          let knownMid : List ((ℕ × ℕ) × ℤ) := known.filterMap fun (k, v) =>
            if v == 0 then none else (extractMidPair mid k).map fun ij => (ij, v)
          runBlockSolver mode mid knownMid reqRuns dis
        if framesOpts.any (·.isEmpty) then false
        else
          let frames := framesOpts.filter fun opts =>
            match opts with
            | [([], [], [])] => false
            | _ => true
          let combos := listProduct frames
          let pastPNeg := pastP.any fun layer =>
            layer.any fun (rs, _) => rpCoeff layer rs < 0 && rs.sum == mode.d - 1
          let pastQNeg := pastQ.any fun layer =>
            layer.any fun (rs, _) => rpCoeff layer rs < 0 && rs.sum == mode.e - 1
          let pastPTops := pastP.flatMap fun layer =>
            layer.filterMap fun (rs, _) =>
              if rpCoeff layer rs != 0 && rs.sum == mode.d then some rs else none
          let pastQTops := pastQ.flatMap fun layer =>
            layer.filterMap fun (rs, _) =>
              if rpCoeff layer rs != 0 && rs.sum == mode.e then some rs else none
          checkFlowChildren mode rank pastP pastQ partialWords
            pastPNeg pastQNeg pastPTops pastQTops combos children

def checkFlowChildren (mode : FlowMode) (rank : ℕ) (pastP pastQ : List RunPoly)
    (partialWords : List (List AB))
    (pastPNeg pastQNeg : Bool) (pastPTops pastQTops : List (List ℕ)) :
    List (List (RunPoly × RunPoly × List (List ℕ))) → List ChildAction → Bool
  | [], [] => true
  | choices :: combosRest, child :: childrenRest =>
      let pR : RunPoly := choices.flatMap (·.1)
      let qR : RunPoly := choices.flatMap (·.2.1)
      let codeR : List (List ℕ) := choices.flatMap (·.2.2)
      let newP := pastP ++ [pR]
      let newQ := pastQ ++ [qR]
      let okThis :=
        match child with
        | .prunePenult =>
            let pNeg := pastPNeg || pR.any fun (rs, _) => rpCoeff pR rs < 0 && rs.sum == mode.d - 1
            let qNeg := pastQNeg || qR.any fun (rs, _) => rpCoeff qR rs < 0 && rs.sum == mode.e - 1
            pNeg && qNeg
        | .pruneUD xs ys =>
            let pTops := pastPTops ++ pR.filterMap fun (rs, _) =>
              if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none
            let qTops := pastQTops ++ qR.filterMap fun (rs, _) =>
              if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none
            let forcedWords := pTops.flatMap fun rs1 =>
              qTops.map fun rs2 => runsWord (mergeRuns 1 rs1 rs2)
            let codeWords := codeR.map runsWord
            let newPartial := dedupAppend partialWords (codeWords ++ forcedWords)
            verifyUDFail newPartial xs ys
        | .step sub =>
            let pTops := pastPTops ++ pR.filterMap fun (rs, _) =>
              if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none
            let qTops := pastQTops ++ qR.filterMap fun (rs, _) =>
              if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none
            let forcedWords := pTops.flatMap fun rs1 =>
              qTops.map fun rs2 => runsWord (mergeRuns 1 rs1 rs2)
            let codeWords := codeR.map runsWord
            let newPartial := dedupAppend partialWords (codeWords ++ forcedWords)
            checkFlowTree mode (rank + 1) newP newQ newPartial sub
      okThis && checkFlowChildren mode rank pastP pastQ partialWords
        pastPNeg pastQNeg pastPTops pastQTops combosRest childrenRest
  | _, _ => false
end

def seedM2 : List (List AB) :=
  X2 ++ [[AB.b, AB.b], [AB.b, AB.b, AB.a, AB.b]]

def seedM4 : List (List AB) :=
  X2 ++ [[AB.b, AB.b, AB.b, AB.b], [AB.a, AB.b, AB.b, AB.b],
    [AB.b, AB.a, AB.b, AB.b], [AB.b, AB.b, AB.a, AB.b]]

def initPastP : FlowMode → List RunPoly
  | .cap3 => [[([0], 1), ([1], 1)], [([0, 0], 1)]]
  | .branchA => [[([0], 1), ([1], 1)], [([0, 0], 1)]]
  | .branchB => [[([0], 1), ([1], 1)], [([2, 0], 1)]]
  | .branchD => [[([0], 1)], []]
  | .m4 => [[([0], 1), ([1], 1)], [([0, 0], 1)]]

def initPastQ : FlowMode → List RunPoly
  | .cap3 => [[([0], 1)], [([0, 1], 1)]]
  | .branchA => [[([0], 1)], [([0, 1], 1)]]
  | .branchB => [[([0], 1)], [([0, 0], 1)]]
  | .branchD => [[([0], 1), ([1], 1)], [([0, 0], 1), ([0, 1], 1), ([1, 1], 1)]]
  | .m4 => [[([0], 1), ([2], 1)], [([0, 1], 1)]]

def initPartial : FlowMode → List (List AB)
  | .m4 => seedM4
  | _ => seedM2

private def certCap3 : FlowTree :=
  .branch [
      ([0], [((0, 0), ([2], [1, 0])), ((0, 1), ([1, 7], [2, 0])), ((0, 2), ([1, 0], [2, 14]))]),
      ([1], [])
    ] [
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((2, 0), ([17, 9], [0, 7]))]),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([3, 0, 0], [1, 13, 1, 16]))])
          ] [
            .step (
              .branch [
                  ([0, 0, 0], []),
                  ([0, 1, 0], []),
                  ([1, 0, 0], []),
                  ([1, 1, 0], [])
                ] [
                  .step (
                    .killPart [0, 0, 0, 1] 0 [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))]
                  )
                ]
            )
          ]
      ),
      .step (
        .killMid [0, 0] [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14]))]
      )
    ]

private def certBranchB : FlowTree :=
  .killMid [1] [((0, 0), ([15, 0], [14, 0, 1])), ((2, 0), ([15, 9], [0, 7]))]

private def certBranchD : FlowTree :=
  let l0 : ChildAction := .step (.killPart [0, 1] 0 [((0, 0), ([1, 0], [2, 1])), ((0, 2), ([1, 0], [2, 1, 14])), ((1, 0), ([1, 6, 0], [0, 13, 1])), ((2, 0), ([17, 9], [0, 7]))])
  let l1 : ChildAction := .step (.killPart [0, 0, 0, 0] 1 [])
  .branch [
      ([0], [((0, 0), ([2], [1, 0])), ((0, 2), ([1, 0], [2, 14])), ((1, 0), ([1, 9], [0, 7])), ((3, 0), ([14, 1, 9], [0, 7])), ((0, 1), ([1, 7], [2, 0])), ((0, 3), ([2, 0], [1, 7, 14]))]),
      ([1], [((1, 1), ([0, 9], [1, 1, 1, 7]))])
    ] [
      .pruneUD [16, 8] [15, 0, 6],
      .pruneUD [16, 8] [15, 0, 6],
      l0,
      l0,
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0])), ((0, 3), ([2, 0], [1, 9, 14])), ((1, 1), ([0, 9], [2, 1, 7]))]),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 2), ([3, 0], [1, 13, 14])), ((1, 0), ([1, 1, 9], [0, 7]))])
          ] [
            .step (
              .branch [
                  ([0, 0, 0], [((0, 0), ([12], [0, 9])), ((0, 2), ([0, 9], [7, 1, 7])), ((1, 0), ([2, 9], [0, 7])), ((2, 0), ([14, 12], [0, 9])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 1, 0], [((0, 0), ([1, 8], [2, 0])), ((0, 2), ([2, 0], [1, 8, 14])), ((2, 0), ([17, 1, 9], [0, 7]))]),
                  ([1, 0, 0], [((1, 1), ([0, 9], [1, 2, 1, 7]))]),
                  ([1, 1, 0], [((1, 0), ([1, 1, 1, 9], [0, 7]))])
                ] [
                  l1,
                  l1
                ]
            )
          ]
      ),
      .pruneUD [16, 8] [15, 0, 6]
    ]

private def certCap4M4 : FlowTree :=
  let l0 : ChildAction := .step (.killMid [0, 0, 0] [((0, 3), ([9, 0], [10, 15]))])
  .branch [
      ([0], [((0, 0), ([2], [1, 0])), ((0, 2), ([2, 0, 9], [1, 7, 1, 7])), ((0, 3), ([2, 14, 0], [1, 0, 1, 15])), ((0, 4), ([1, 0], [2, 14]))]),
      ([1], [])
    ] [
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0]))]),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 3), ([1, 13, 14, 9], [3, 0, 1, 7]))])
          ] [
            l0
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0]))]),
            ([0, 1], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 3), ([1, 13, 14, 9], [3, 0, 1, 7]))]),
            ([1, 1], [])
          ] [
            l0
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0]))]),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 3), ([1, 13, 14, 9], [3, 0, 1, 7]))]),
            ([2, 0], [])
          ] [
            l0
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0]))]),
            ([0, 1], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 3), ([1, 13, 14, 9], [3, 0, 1, 7]))]),
            ([1, 1], []),
            ([2, 0], [])
          ] [
            l0
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0]))]),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 3), ([1, 13, 14, 9], [3, 0, 1, 7]))]),
            ([2, 0], []),
            ([3, 0], [])
          ] [
            l0
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0]))]),
            ([0, 1], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 3), ([1, 13, 14, 9], [3, 0, 1, 7]))]),
            ([1, 1], []),
            ([2, 0], []),
            ([3, 0], [])
          ] [
            l0
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0]))]),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 3), ([1, 13, 14, 9], [3, 0, 1, 7]))]),
            ([2, 0], []),
            ([3, 0], [])
          ] [
            l0
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 1), ([1, 9], [2, 0]))]),
            ([0, 1], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 3), ([1, 13, 14, 9], [3, 0, 1, 7]))]),
            ([1, 1], []),
            ([2, 0], []),
            ([3, 0], [])
          ] [
            l0
          ]
      )
    ]

private def certBranchA : FlowTree :=
  let l0 : ChildAction := .step (.killMid [0, 0, 0] [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))])
  let l1 : ChildAction := .step (.killPart [0, 1] 0 [((0, 0), ([1, 0], [2, 1])), ((0, 1), ([2, 1, 17], [1, 0, 16])), ((0, 2), ([1, 0], [2, 1, 14])), ((2, 0), ([17, 9], [0, 7]))])
  .branch [
      ([0], [((0, 0), ([2], [1, 0])), ((0, 1), ([1, 7], [2, 0])), ((0, 2), ([1, 0], [2, 14])), ((0, 3), ([2, 0], [1, 7, 14])), ((1, 0), ([1, 9], [0, 7])), ((3, 0), ([14, 1, 9], [0, 7]))]),
      ([1], [((0, 0), ([15, 0], [14, 0, 1])), ((2, 0), ([15, 9], [0, 7]))])
    ] [
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((0, 3), ([2, 0], [1, 9, 14])), ((2, 0), ([17, 9], [0, 7]))]),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([3, 0, 0], [1, 13, 1, 16])), ((0, 2), ([3, 0], [1, 13, 14]))])
          ] [
            .pruneUD [20] [16, 17],
            .step (
              .focusBranch [0, 0, 0, 1] [
                  ([0, 0, 0], [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 0, 1], [])
                ] [
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((0, 2), ([10, 18, 21], [9, 0, 7])), ((2, 0), ([14, 7, 9], [0, 7]))]),
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((0, 2), ([9, 0, 9], [10, 18, 1, 7])), ((2, 0), ([14, 7, 9], [0, 7]))])
                ]
            )
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((0, 3), ([2, 0], [1, 9, 14])), ((2, 0), ([17, 9], [0, 7]))]),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([3, 0, 0], [1, 13, 1, 16])), ((0, 2), ([3, 0], [1, 13, 14]))]),
            ([1, 1], []),
            ([1, 2], [])
          ] [
            .pruneUD [16, 17, 8] [22, 0, 6],
            .step (
              .focusBranch [0, 0, 0, 1] [
                  ([0, 0, 0], [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 0, 1], [])
                ] [
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0, 27], [10, 18, 7])), ((0, 2), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))]),
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([10, 18, 9], [9, 0, 1, 7])), ((0, 2), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))])
                ]
            )
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((0, 3), ([2, 0], [1, 9, 14])), ((2, 0), ([17, 9], [0, 7]))]),
            ([0, 1], []),
            ([0, 2], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([3, 0, 9], [1, 13, 1, 7])), ((0, 2), ([3, 0], [1, 13, 14]))])
          ] [
            .pruneUD [22] [16, 17],
            .step (
              .focusBranch [0, 0, 0, 1] [
                  ([0, 0, 0], [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 0, 1], [])
                ] [
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((0, 2), ([10, 18, 27], [9, 0, 7])), ((2, 0), ([14, 7, 9], [0, 7]))]),
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((0, 2), ([9, 0, 9], [10, 18, 1, 7])), ((2, 0), ([14, 7, 9], [0, 7]))])
                ]
            )
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((0, 3), ([2, 0], [1, 9, 14])), ((2, 0), ([17, 9], [0, 7]))]),
            ([0, 1], []),
            ([0, 2], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([3, 0, 9], [1, 13, 1, 7])), ((0, 2), ([3, 0], [1, 13, 14]))]),
            ([1, 1], []),
            ([1, 2], [])
          ] [
            .pruneUD [16, 17, 8] [24, 0, 6],
            .step (
              .focusBranch [0, 0, 0, 1] [
                  ([0, 0, 0], [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 0, 1], [])
                ] [
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0, 33], [10, 18, 7])), ((0, 2), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))]),
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([10, 18, 9], [9, 0, 1, 7])), ((0, 2), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))])
                ]
            )
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((0, 3), ([2, 0], [1, 9, 14]))]),
            ([0, 1], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([1, 13, 17], [3, 0, 16])), ((0, 2), ([3, 0], [1, 13, 14]))])
          ] [
            .pruneUD [19, 0, 16] [22, 15],
            l0,
            .step (
              .focusBranch [0, 0, 0, 1] [
                  ([0, 0, 0], [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 0, 1], [])
                ] [
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((0, 2), ([10, 18, 17], [9, 0, 16])), ((2, 0), ([14, 7, 9], [0, 7]))]),
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((0, 2), ([10, 18, 17], [9, 0, 16])), ((2, 0), ([14, 7, 9], [0, 7]))])
                ]
            )
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((0, 3), ([2, 0], [1, 9, 14]))]),
            ([0, 1], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([1, 13, 17], [3, 0, 16])), ((0, 2), ([3, 0], [1, 13, 14]))]),
            ([1, 1], []),
            ([1, 2], [])
          ] [
            .pruneUD [20, 0, 16] [24, 15],
            l0,
            .step (
              .focusBranch [0, 0, 0, 1] [
                  ([0, 0, 0], [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 0, 1], [])
                ] [
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0, 17], [10, 18, 16])), ((0, 2), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))]),
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0, 17], [10, 18, 16])), ((0, 2), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))])
                ]
            )
          ]
      ),
      l1,
      l1,
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((0, 3), ([2, 0], [1, 9, 14]))]),
            ([0, 1], []),
            ([0, 2], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([3, 0, 9], [1, 13, 1, 7])), ((0, 2), ([3, 0], [1, 13, 14]))])
          ] [
            .pruneUD [20, 0, 20] [24, 1],
            l0,
            .step (
              .focusBranch [0, 0, 0, 1] [
                  ([0, 0, 0], [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 0, 1], [])
                ] [
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((0, 2), ([10, 18, 33], [9, 0, 7])), ((2, 0), ([14, 7, 9], [0, 7]))]),
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0], [10, 18])), ((0, 2), ([9, 0, 9], [10, 18, 1, 7])), ((2, 0), ([14, 7, 9], [0, 7]))])
                ]
            )
          ]
      ),
      .step (
        .branch [
            ([0, 0], [((0, 0), ([10], [9, 0])), ((0, 1), ([1, 9], [2, 0])), ((0, 2), ([9, 0], [10, 14])), ((0, 3), ([2, 0], [1, 9, 14]))]),
            ([0, 1], []),
            ([0, 2], []),
            ([1, 0], [((0, 0), ([1, 13], [3, 0])), ((0, 1), ([3, 0, 9], [1, 13, 1, 7])), ((0, 2), ([3, 0], [1, 13, 14]))]),
            ([1, 1], []),
            ([1, 2], [])
          ] [
            .pruneUD [21, 0, 21] [26, 1],
            l0,
            .step (
              .focusBranch [0, 0, 0, 1] [
                  ([0, 0, 0], [((1, 0), ([2, 9], [0, 7])), ((3, 0), ([14, 2, 9], [0, 7]))]),
                  ([0, 0, 1], [])
                ] [
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([9, 0, 39], [10, 18, 7])), ((0, 2), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))]),
                  (0, [((0, 0), ([7, 9], [0, 7])), ((0, 1), ([10, 18, 9], [9, 0, 1, 7])), ((0, 2), ([9, 0], [10, 18])), ((2, 0), ([14, 7, 9], [0, 7]))])
                ]
            )
          ]
      ),
      .step (
        .killPart [0, 1] 0 [((0, 0), ([1, 0], [2, 1])), ((0, 1), ([1, 0, 0], [2, 1, 1, 18])), ((0, 2), ([1, 0], [2, 1, 14])), ((2, 0), ([17, 9], [0, 7]))]
      ),
      .step (
        .killPart [0, 1] 0 [((0, 0), ([1, 0], [2, 1])), ((0, 1), ([1, 0, 9], [2, 1, 1, 7])), ((0, 2), ([1, 0], [2, 1, 14])), ((2, 0), ([17, 9], [0, 7]))]
      )
    ]

private theorem certCap3_valid :
    checkFlowTree .cap3 2 (initPastP .cap3) (initPastQ .cap3) (initPartial .cap3) certCap3 = true := by
  decide +kernel

private theorem certBranchB_valid :
    checkFlowTree .branchB 2 (initPastP .branchB) (initPastQ .branchB) (initPartial .branchB) certBranchB = true := by
  decide +kernel

private theorem certBranchD_valid :
    checkFlowTree .branchD 2 (initPastP .branchD) (initPastQ .branchD) (initPartial .branchD) certBranchD = true := by
  decide +kernel

private theorem certCap4M4_valid :
    checkFlowTree .m4 2 (initPastP .m4) (initPastQ .m4) (initPartial .m4) certCap4M4 = true := by
  decide +kernel

private theorem certBranchA_valid :
    checkFlowTree .branchA 2 (initPastP .branchA) (initPastQ .branchA) (initPartial .branchA) certBranchA = true := by
  decide +kernel

private theorem pairCoeff_reverse (L : List ((ℕ × ℕ) × ℤ)) (v : ℕ × ℕ) :
    pairCoeff L.reverse v = pairCoeff L v := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons, pairCoeff_append, ih, pairCoeff_cons, pairCoeff_nil, add_zero, pairCoeff_cons]
    ring

private theorem pairCoeff_pairMergeAux (k : ℕ × ℕ) (v : ℤ) (acc : List ((ℕ × ℕ) × ℤ)) (u : ℕ × ℕ) :
    pairCoeff (pairMergeAux k v acc) u = (if k == u then v else 0) + pairCoeff acc u := by
  induction acc with
  | nil =>
    dsimp [pairMergeAux]
    by_cases hv : (v == 0) = true
    · rw [ite_eq_left hv, pairCoeff_nil]
      have hv0 : v = 0 := eq_of_beq hv
      subst hv0; simp
    · rw [ite_eq_right hv, pairCoeff_cons, pairCoeff_nil, add_zero]
  | cons x xs ih =>
    rcases x with ⟨k0, v0⟩
    dsimp [pairMergeAux]
    by_cases hkk0 : k = k0
    · subst hkk0
      rw [ite_eq_left (beq_self_eq_true k)]
      by_cases hnv : (v0 + v == 0) = true
      · rw [ite_eq_left hnv]
        have hnv0 : v0 + v = 0 := eq_of_beq hnv
        rw [pairCoeff_cons]
        by_cases hku : k = u
        · subst hku
          simp; omega
        · have hne : (k == u) = false := beq_false_of_ne hku
          simp [hne]
      · rw [ite_eq_right hnv, pairCoeff_cons, pairCoeff_cons]
        by_cases hku : k = u
        · subst hku
          simp; ring
        · have hne : (k == u) = false := beq_false_of_ne hku
          simp [hne]
    · have hne0 : (k == k0) = false := beq_false_of_ne hkk0
      rw [ite_eq_right (by simp [hne0]), pairCoeff_cons, pairCoeff_cons, ih]
      ring

private theorem pairCoeff_pairNormFast (L : List ((ℕ × ℕ) × ℤ)) (u : ℕ × ℕ) :
    pairCoeff (pairNormFast L) u = pairCoeff L u := by
  have hfold : ∀ (xs acc : List ((ℕ × ℕ) × ℤ)),
      pairCoeff (xs.foldl (fun acc (k, v) => if v == 0 then acc else pairMergeAux k v acc) acc) u =
        pairCoeff xs u + pairCoeff acc u := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rcases x with ⟨k, v⟩
      simp only [List.foldl_cons, pairCoeff_cons]
      by_cases hv : (v == 0) = true
      · rw [ite_eq_left hv, ih]
        have hv0 : v = 0 := eq_of_beq hv
        subst hv0
        simp
      · rw [ite_eq_right hv, ih, pairCoeff_pairMergeAux]
        ring
  simpa [pairNormFast] using hfold L []

private theorem mem_dedupNew {seen ws : List (List AB)} {w : List AB}
    (hw : w ∈ dedupNew seen ws) : w ∈ ws := by
  induction ws generalizing seen with
  | nil => simp [dedupNew] at hw
  | cons a as ih =>
    dsimp [dedupNew] at hw
    split_ifs at hw
    · exact List.mem_cons_of_mem _ (ih hw)
    · rcases List.mem_cons.mp hw with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem mem_dedupAppend {base extra : List (List AB)} {w : List AB}
    (hw : w ∈ dedupAppend base extra) : w ∈ base ∨ w ∈ extra := by
  rcases List.mem_append.mp hw with h | h
  · exact Or.inl h
  · exact Or.inr (mem_dedupNew h)

private theorem list_getLast!_cons_cons {α : Type*} [Inhabited α] (a b : α) (bs : List α) :
    (a :: b :: bs).getLast! = (b :: bs).getLast! := by
  simp [List.getLast!]

private theorem list_dropLast_append_getLast_ne_nil {α : Type*} [Inhabited α] (L : List α) (hL : L ≠ []) :
    L.dropLast ++ [L.getLast!] = L := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have ih' := ih (List.cons_ne_nil b bs)
      rw [list_getLast!_cons_cons]
      simp only [List.dropLast_cons_cons, List.cons_append]
      exact congrArg (a :: ·) ih'

private theorem list_dropLast_append_singleton {α : Type*} (L : List α) (x : α) :
    (L ++ [x]).dropLast = L := by
  induction L with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [List.cons_append, List.dropLast_cons_cons] at ih ⊢
      exact congrArg (a :: ·) ih

private theorem list_getLast!_append_singleton {α : Type*} [Inhabited α] (L : List α) (x : α) :
    (L ++ [x]).getLast! = x := by
  induction L with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [List.cons_append, List.cons_append, list_getLast!_cons_cons, ← List.cons_append]
      exact ih

private theorem list_decomp_ge2 {α : Type*} [Inhabited α] (xs : List α) (h : 2 ≤ xs.length) :
    xs = xs.head! :: xs.tail.dropLast ++ [xs.getLast!] := by
  cases xs with
  | nil => simp at h
  | cons a as =>
    cases as with
    | nil => simp at h
    | cons b bs =>
      have h1 := list_dropLast_append_getLast_ne_nil (b :: bs) (List.cons_ne_nil b bs)
      have h2 : (a :: b :: bs).getLast! = (b :: bs).getLast! := list_getLast!_cons_cons a b bs
      change a :: b :: bs = (a :: (b :: bs).dropLast) ++ [(a :: b :: bs).getLast!]
      rw [h2, List.cons_append, h1]

private theorem extractMidPair_eq_some {mid rs : List ℕ} {ij : ℕ × ℕ} :
    extractMidPair mid rs = some ij ↔ rs = ij.1 :: mid ++ [ij.2] := by
  constructor
  · intro h
    cases rs with
    | nil => simp [extractMidPair] at h
    | cons i rest =>
      dsimp [extractMidPair] at h
      by_cases hemp : rest.isEmpty = true
      · rw [ite_eq_left hemp] at h; cases h
      · rw [ite_eq_right hemp] at h
        have hne : rest ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp)
        by_cases hdl : (rest.dropLast == mid) = true
        · rw [ite_eq_left hdl] at h
          injection h with hij
          have hrest := list_dropLast_append_getLast_ne_nil rest hne
          have hmid : rest.dropLast = mid := eq_of_beq hdl
          subst hij
          dsimp only
          rw [← hmid, List.cons_append, hrest]
        · rw [ite_eq_right hdl] at h; cases h
  · intro h
    subst h
    dsimp [extractMidPair]
    have hne : (mid ++ [ij.2]).isEmpty = false := by
      cases mid <;> simp
    rw [hne]
    rw [list_dropLast_append_singleton, list_getLast!_append_singleton]
    simp

private theorem midOfRuns_cons_mid_snoc (i : ℕ) (mid : List ℕ) (j : ℕ) :
    midOfRuns (i :: mid ++ [j]) = mid := by
  simp [midOfRuns]

private theorem listNodupB_eq_true {α : Type*} [BEq α] [LawfulBEq α] (L : List α) :
    listNodupB L = true → L.Nodup := by
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private theorem rpCoeff_filter_key (L : RunPoly) (p : List ℕ → Bool) (ns : List ℕ) :
    rpCoeff (L.filter fun x => p x.1) ns = if p ns then rpCoeff L ns else 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    rw [List.filter_cons]
    by_cases hpk : p k = true
    · rw [ite_eq_left hpk, rpCoeff_cons, rpCoeff_cons, ih]
      by_cases hkn : k = ns
      · subst hkn; simp [hpk]
      · have hne : (k == ns) = false := beq_false_of_ne hkn
        simp [hne]
    · have hpkf : p k = false := Bool.eq_false_iff.mpr hpk
      rw [ite_eq_right hpk, rpCoeff_cons, ih]
      by_cases hkn : k = ns
      · subst hkn; simp [hpkf]
      · have hne : (k == ns) = false := beq_false_of_ne hkn
        simp [hne]

private theorem rpNorm_isEmpty_coeff_zero {L : RunPoly} (h : (rpNorm L).isEmpty = true) (ns : List ℕ) :
    rpCoeff L ns = 0 := by
  have heq : rpNorm L = [] := List.isEmpty_iff.mp h
  rw [← rpCoeff_rpNorm L ns, heq, rpCoeff_nil]

private theorem pairCoeff_eq_zero_of_forall_ne (L : List ((ℕ × ℕ) × ℤ)) (v : ℕ × ℕ)
    (h : ∀ x ∈ L, x.1 ≠ v) : pairCoeff L v = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [pairCoeff_cons, beq_false_of_ne (h x List.mem_cons_self), ite_eq_right (by decide), zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem rpCoeff_map_mid (L : List ((ℕ × ℕ) × ℤ)) (mid : List ℕ) (rs : List ℕ) :
    rpCoeff (L.map fun (v, c) => (v.1 :: mid ++ [v.2], c)) rs =
      match extractMidPair mid rs with
      | none => 0
      | some ij => pairCoeff L ij := by
  induction L with
  | nil =>
    cases h : extractMidPair mid rs <;> simp
  | cons x xs ih =>
    rcases x with ⟨⟨i, j⟩, c⟩
    rw [List.map_cons, rpCoeff_cons, ih]
    cases h : extractMidPair mid rs with
    | none =>
      have hne : i :: mid ++ [j] ≠ rs := fun heq => by
        have := (@extractMidPair_eq_some mid rs (i, j)).mpr heq.symm
        rw [h] at this; cases this
      dsimp only
      simp only [List.cons_append] at hne ⊢
      simp [hne]
    | some ij =>
      rw [extractMidPair_eq_some] at h
      subst h
      dsimp only
      rw [pairCoeff_cons]
      congr 1
      by_cases hij : (i, j) = ij
      · subst hij; simp
      · have hne1 : i :: mid ++ [j] ≠ ij.1 :: mid ++ [ij.2] := by
          intro heq
          simp only [List.cons_append] at heq
          apply hij
          have h1 : i = ij.1 := (List.cons.inj heq).1
          have htail : mid ++ [j] = mid ++ [ij.2] := (List.cons.inj heq).2
          have h2 : [j] = [ij.2] := List.append_cancel_left htail
          have h3 : j = ij.2 := (List.cons.inj h2).1
          exact Prod.ext h1 h3
        rw [beq_false_of_ne hne1, beq_false_of_ne hij]

private theorem pairCoeff_filterMap_extractMidPair (L : RunPoly) (mid : List ℕ) (ij : ℕ × ℕ) :
    pairCoeff (L.filterMap fun (k, v) =>
        if v == 0 then none else (extractMidPair mid k).map fun p => (p, v)) ij =
      rpCoeff L (ij.1 :: mid ++ [ij.2]) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨k, v⟩
    rw [List.filterMap_cons, rpCoeff_cons]
    dsimp only
    by_cases hv : (v == 0) = true
    · have hv0 : v = 0 := eq_of_beq hv
      subst hv0
      rw [ite_eq_left hv]
      dsimp only
      rw [ih]
      simp
    · rw [ite_eq_right hv]
      cases hk : extractMidPair mid k with
      | none =>
        rw [Option.map_none]
        dsimp only
        rw [ih]
        have hne : k ≠ ij.1 :: mid ++ [ij.2] := fun h => by
          have := extractMidPair_eq_some.mpr h
          rw [hk] at this; cases this
        simp only [List.cons_append] at hne ⊢
        simp [hne]
      | some p =>
        rw [Option.map_some]
        dsimp only
        rw [pairCoeff_cons, ih]
        rw [extractMidPair_eq_some] at hk
        subst hk
        congr 1
        by_cases hp : p = ij
        · subst hp; simp
        · have hne : p.1 :: mid ++ [p.2] ≠ ij.1 :: mid ++ [ij.2] := by
            intro heq
            simp only [List.cons_append] at heq
            apply hp
            have h1 : p.1 = ij.1 := (List.cons.inj heq).1
            have h2 : [p.2] = [ij.2] := List.append_cancel_left (List.cons.inj heq).2
            exact Prod.ext h1 (List.cons.inj h2).1
          rw [beq_false_of_ne hne, beq_false_of_ne hp]

private theorem isCode_subset_here {A : Type*} {C D : Set (List A)} (hD : IsCode D) (hsub : C ⊆ D) :
    IsCode C :=
  ⟨fun _ hx => hD.ne_nil (hsub hx),
   fun _ _ h₁ h₂ hflat =>
     hD.unique (fun x hx => hsub (h₁ x hx)) (fun y hy => hsub (h₂ y hy)) hflat⟩

private theorem partChoices_eq_none_of_partImpossible (g : BlockGraph) (must may : ℕ × ℕ → Bool)
    (f : ℕ × ℕ → ℤ) (himp : partImpossible g must may f = true) :
    solveBlockM2 g must may f = [] := by
  dsimp only [solveBlockM2]
  have hnone : ∀ (parts : List (List (ℕ × ℕ))),
      (parts.any fun part =>
        let total := (part.map f).sum
        let mandatory := (part.filter must).length
        let optional := (part.filter fun v => !must v && may v).length
        total < (mandatory : ℤ) || ((mandatory + optional : ℕ) : ℤ) < total) = true →
      parts.foldr (fun part accOpt =>
        match accOpt with
        | none => none
        | some acc =>
          let total := (part.map f).sum
          let mandatory := part.filter must
          let optional := part.filter fun v => !must v && may v
          if total < (mandatory.length : ℤ) || ((mandatory.length + optional.length : ℕ) : ℤ) < total then none
          else
            let k := total.toNat - mandatory.length
            let cs := (combSublists k optional).map (mandatory ++ ·)
            some (cs :: acc)) (some []) = none := by
    intro parts hany
    induction parts with
    | nil => simp at hany
    | cons part rest ih =>
      simp only [List.any_cons] at hany
      rw [List.foldr_cons]
      rcases Bool.or_eq_true_iff.mp hany with hpart | hrest
      · cases hrec : List.foldr _ (some []) rest with
        | none => rfl
        | some acc =>
          dsimp only
          rw [ite_eq_left hpart]
      · dsimp only
        rw [ih hrest]
  rw [hnone g.parts himp]

private theorem exists_runPoly_aLayer {F : FPS AB ℤ} (hF : F.IsPoly) (r : ℕ) :
    ∃ rp : RunPoly, (∀ x ∈ rp, x.1.length = r + 1) ∧ rpEval rp = aLayer F r := by
  classical
  have hAr : (aLayer F r).IsPoly := aLayer_isPoly hF r
  let S : Finset (List AB) := hAr.toFinset
  have hS : ∀ w ∈ S, aCount w = r := by
    intro w hw
    have hnz : (aLayer F r).coeff w ≠ 0 := hAr.mem_toFinset.mp hw
    by_contra hne
    apply hnz
    rw [aLayer_coeff, ite_eq_right hne]
  have hind : ∀ (T : Finset (List AB)), (∀ w ∈ T, aCount w = r) →
      ∃ rp : RunPoly, (∀ x ∈ rp, x.1.length = r + 1) ∧
        (∀ w, w ∈ T → (rpEval rp).coeff w = F.coeff w) ∧
        (∀ w, w ∉ T → (rpEval rp).coeff w = 0) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ => by simp⟩
    | @insert w₀ s hnot ih =>
      have hs : ∀ w ∈ s, aCount w = r := fun w hw => hT w (Finset.mem_insert_of_mem hw)
      obtain ⟨rp, hkeys, hin, hout⟩ := ih hs
      refine ⟨(wordToRuns w₀, F.coeff w₀) :: rp, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · dsimp only
          rw [wordToRuns_length, hT w₀ (Finset.mem_insert_self w₀ s)]
        · exact hkeys x hx'
      · intro w hw
        rw [rpEval_cons, add_coeff, runsWord_wordToRuns]
        rcases Finset.mem_insert.mp hw with hw_eq | hws
        · rw [hw_eq, FPS.single_coeff, ite_eq_left rfl, hout w₀ hnot, add_zero]
        · have hne : w ≠ w₀ := fun h => hnot (h ▸ hws)
          rw [FPS.single_coeff_of_ne hne, zero_add, hin w hws]
      · intro w hw
        rw [rpEval_cons, add_coeff, runsWord_wordToRuns]
        have hw0 : w ≠ w₀ := fun h => hw (h ▸ Finset.mem_insert_self w₀ s)
        have hws : w ∉ s := fun h => hw (Finset.mem_insert_of_mem h)
        rw [FPS.single_coeff_of_ne hw0, hout w hws, add_zero]
  obtain ⟨rp, hkeys, hin, hout⟩ := hind S hS
  refine ⟨rp, hkeys, ?_⟩
  ext w
  rw [aLayer_coeff]
  by_cases hw : w ∈ S
  · rw [hin w hw, ite_eq_left (hS w hw)]
  · rw [hout w hw]
    by_cases ha : aCount w = r
    · rw [ite_eq_left ha]
      by_contra hnz
      exact hw (hAr.mem_toFinset.mpr (by
        change (aLayer F r).coeff w ≠ 0
        rw [aLayer_coeff, ite_eq_left ha]; exact Ne.symm hnz))
    · rw [ite_eq_right ha]

private theorem pairCoeff_flatMap {α : Type*} (L : List α) (g : α → List ((ℕ × ℕ) × ℤ)) (v : ℕ × ℕ) :
    pairCoeff (L.flatMap g) v = (L.map fun a => pairCoeff (g a) v).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [pairCoeff_append, ih]

private theorem rpCoeff_append (p q : RunPoly) (ns : List ℕ) :
    rpCoeff (p ++ q) ns = rpCoeff p ns + rpCoeff q ns := by
  induction p with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private theorem rpCoeff_flatMap (L : List ℕ) (g : ℕ → RunPoly) (ns : List ℕ) :
    rpCoeff (L.flatMap g) ns = (L.map fun a => rpCoeff (g a) ns).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [rpCoeff_append, ih]

private theorem list_sum_map_eq_map {α : Type*} (L : List α) (f g : α → ℤ)
    (h : ∀ a ∈ L, f a = g a) : (L.map f).sum = (L.map g).sum := by
  congr 1
  exact List.map_congr_left h

private theorem mergeRuns_wrap_mid (midB : ℕ) (a₀ : ℕ) (p : List ℕ) (lx fy : ℕ) (s : List ℕ) (b₀ : ℕ) :
    mergeRuns midB (a₀ :: p ++ [lx]) (fy :: s ++ [b₀]) =
      a₀ :: p ++ [lx + midB + fy] ++ s ++ [b₀] := by
  induction p generalizing a₀ with
  | nil => simp [mergeRuns]
  | cons u us ih =>
    have hih := ih u
    simp only [List.cons_append] at hih ⊢
    cases h : us ++ [lx] with
    | nil =>
      have : (us ++ [lx]).length = 0 := by rw [h]; rfl
      simp at this
    | cons v vs =>
      rw [← h]
      dsimp [mergeRuns]
      rw [hih]

private theorem pairCoeff_knownForMid_eq_rpCoeff_knownRaw
    (pastP pastQ : List RunPoly) (r : ℕ) (hr : 2 ≤ r)
    (mid : List ℕ) (hmid : mid.length = r - 1)
    (hp_keys : ∀ a < r, ∀ x ∈ pastP.getD a [], x.1.length = a + 1)
    (hq_keys : ∀ b < r, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1)
    (i₀ j₀ : ℕ) :
    pairCoeff (knownForMid pastP pastQ r mid) (i₀, j₀) =
      rpCoeff (knownRaw pastP pastQ r) (i₀ :: mid ++ [j₀]) := by
  dsimp [knownForMid, knownRaw]
  rw [pairCoeff_append, rpCoeff_append, pairCoeff_flatMap, rpCoeff_flatMap,
    pairCoeff_flatMap, rpCoeff_flatMap]
  congr 1
  · refine list_sum_map_eq_map _ _ _ fun a ha => ?_
    have har : a < r := List.mem_range.mp ha
    have hpa : ∀ x ∈ pastP.getD a [], x.1.length = a + 1 := hp_keys a har
    have hqb : ∀ y ∈ pastQ.getD (r - 1 - a) [], y.1.length = (r - 1 - a) + 1 :=
      hq_keys (r - 1 - a) (by omega)
    dsimp [rpMulA]
    have hP_flat : ∀ (P : List (List ℕ × ℤ)),
        (∀ x ∈ P, x.1.length = a + 1) →
        pairCoeff (P.flatMap fun (x, cx) =>
          if cx == 0 || x.tail != mid.take a then [] else
          (pastQ.getD (r - 1 - a) []).filterMap fun (y, cy) =>
            if cy == 0 || y.dropLast != mid.drop a then none else
            some ((x.head!, y.getLast!), cx * cy)) (i₀, j₀) =
        rpCoeff (P.flatMap fun x => (pastQ.getD (r - 1 - a) []).map fun y =>
          (x.1 ++ y.1, x.2 * y.2)) (i₀ :: mid ++ [j₀]) := by
      intro P hP
      induction P with
      | nil => simp
      | cons x xs ih =>
        rcases x with ⟨xk, cx⟩
        have hxk_len : xk.length = a + 1 := hP (xk, cx) List.mem_cons_self
        have ih' := ih (fun z hz => hP z (List.mem_cons_of_mem _ hz))
        rw [List.flatMap_cons, List.flatMap_cons, pairCoeff_append, rpCoeff_append, ih']
        congr 1
        dsimp only
        have hQ_inner : ∀ (Q : List (List ℕ × ℤ)),
            (∀ y ∈ Q, y.1.length = (r - 1 - a) + 1) →
            pairCoeff (if cx == 0 || xk.tail != mid.take a then [] else
              Q.filterMap fun (y, cy) =>
                if cy == 0 || y.dropLast != mid.drop a then none else
                some ((xk.head!, y.getLast!), cx * cy)) (i₀, j₀) =
            rpCoeff (Q.map fun y => (xk ++ y.1, cx * y.2)) (i₀ :: mid ++ [j₀]) := by
          intro Q hQ
          induction Q with
          | nil => split_ifs <;> simp
          | cons y ys ihy =>
            rcases y with ⟨yk, cy⟩
            have hyk_len : yk.length = (r - 1 - a) + 1 := hQ (yk, cy) List.mem_cons_self
            have ihy' := ihy (fun z hz => hQ z (List.mem_cons_of_mem _ hz))
            have hxk_decomp : xk = xk.head! :: xk.tail := by
              cases xk with
              | nil => simp at hxk_len
              | cons u us => rfl
            have hyk_ne : yk ≠ [] := fun h => by simp [h] at hyk_len
            have hyk_decomp : yk = yk.dropLast ++ [yk.getLast!] :=
              (list_dropLast_append_getLast_ne_nil yk hyk_ne).symm
            by_cases hcondx : (cx == 0 || xk.tail != mid.take a) = true
            · rw [ite_eq_left hcondx] at ihy' ⊢
              rw [pairCoeff_nil, List.map_cons, rpCoeff_cons]
              rw [pairCoeff_nil] at ihy'
              rw [← ihy', add_zero]
              rcases Bool.or_eq_true_iff.mp hcondx with hcx | hxt
              · have hcx0 : cx = 0 := eq_of_beq hcx
                subst hcx0; simp
              · have hxt_ne : xk.tail ≠ mid.take a := by simpa using hxt
                have hne_app : xk ++ yk ≠ i₀ :: mid ++ [j₀] := by
                  intro heq
                  apply hxt_ne
                  have htk := congrArg (List.take (a + 1)) heq
                  rw [List.take_left' hxk_len] at htk
                  have htk2 : (i₀ :: mid ++ [j₀]).take (a + 1) = i₀ :: mid.take a := by
                    simp [List.take_append_of_le_length (by omega : a ≤ mid.length)]
                  rw [htk2] at htk
                  rw [htk]
                  rfl
                simp only [List.cons_append] at hne_app ⊢
                simp [hne_app]
            · have hcondxf : (cx == 0 || xk.tail != mid.take a) = false := Bool.eq_false_iff.mpr hcondx
              rw [ite_eq_right hcondx] at ihy' ⊢
              have hxt_eq : xk.tail = mid.take a := by
                have h2 := (Bool.or_eq_false_iff.mp hcondxf).2
                simpa using h2
              rw [List.filterMap_cons, List.map_cons, rpCoeff_cons]
              dsimp only
              by_cases hcondy : (cy == 0 || yk.dropLast != mid.drop a) = true
              · rw [ite_eq_left hcondy]
                dsimp only
                rw [ihy']
                rcases Bool.or_eq_true_iff.mp hcondy with hcy | hyd
                · have hcy0 : cy = 0 := eq_of_beq hcy
                  subst hcy0; simp
                · have hyd_ne : yk.dropLast ≠ mid.drop a := by simpa using hyd
                  have hne_app : xk ++ yk ≠ i₀ :: mid ++ [j₀] := by
                    intro heq
                    apply hyd_ne
                    have hdr := congrArg (List.drop (a + 1)) heq
                    rw [List.drop_left' hxk_len] at hdr
                    have hdr2 : (i₀ :: mid ++ [j₀]).drop (a + 1) = mid.drop a ++ [j₀] := by
                      simp [List.drop_append_of_le_length (by omega : a ≤ mid.length)]
                    rw [hdr2] at hdr
                    rw [hdr, list_dropLast_append_singleton]
                  simp only [List.cons_append] at hne_app ⊢
                  simp [hne_app]
              · have hcondyf : (cy == 0 || yk.dropLast != mid.drop a) = false := Bool.eq_false_iff.mpr hcondy
                have hyd_eq : yk.dropLast = mid.drop a := by
                  have h2 := (Bool.or_eq_false_iff.mp hcondyf).2
                  simpa using h2
                rw [ite_eq_right hcondy]
                dsimp only
                rw [pairCoeff_cons, ihy']
                congr 1
                have heq_iff : (xk.head!, yk.getLast!) = (i₀, j₀) ↔ xk ++ yk = i₀ :: mid ++ [j₀] := by
                  constructor
                  · intro hpair
                    have h1 : xk.head! = i₀ := congrArg Prod.fst hpair
                    have h2 : yk.getLast! = j₀ := congrArg Prod.snd hpair
                    conv_lhs => rw [hxk_decomp, hyk_decomp, h1, hxt_eq, h2, hyd_eq]
                    simp only [List.cons_append]
                    congr 1
                    rw [← List.append_assoc, List.take_append_drop]
                  · intro heq
                    have htk := congrArg (List.take (a + 1)) heq
                    rw [List.take_left' hxk_len] at htk
                    have htk2 : (i₀ :: mid ++ [j₀]).take (a + 1) = i₀ :: mid.take a := by
                      simp [List.take_append_of_le_length (by omega : a ≤ mid.length)]
                    rw [htk2] at htk
                    have hdr := congrArg (List.drop (a + 1)) heq
                    rw [List.drop_left' hxk_len] at hdr
                    have hdr2 : (i₀ :: mid ++ [j₀]).drop (a + 1) = mid.drop a ++ [j₀] := by
                      simp [List.drop_append_of_le_length (by omega : a ≤ mid.length)]
                    rw [hdr2] at hdr
                    refine Prod.ext ?_ ?_
                    · rw [htk]; rfl
                    · rw [hdr, list_getLast!_append_singleton]
                by_cases hcase : (xk.head!, yk.getLast!) = (i₀, j₀)
                · have hcase2 := heq_iff.mp hcase
                  dsimp only
                  simp only [beq_iff_eq.mpr hcase, beq_iff_eq.mpr hcase2]
                · have hcase2 : xk ++ yk ≠ i₀ :: mid ++ [j₀] := fun h => hcase (heq_iff.mpr h)
                  dsimp only
                  simp only [beq_false_of_ne hcase, beq_false_of_ne hcase2]
        exact hQ_inner (pastQ.getD (r - 1 - a) []) hqb
    exact hP_flat (pastP.getD a []) hpa
  · refine list_sum_map_eq_map _ _ _ fun k hk => ?_
    have hkr : k < r - 1 := List.mem_range.mp hk
    let i := k + 1
    have hi_len := hp_keys i (by omega)
    have hri_len := hq_keys (r - i) (by omega)
    dsimp [rpMulBSubOne]
    have hP_flat : ∀ (P : List (List ℕ × ℤ)),
        (∀ x ∈ P, x.1.length = i + 1) →
        pairCoeff (P.flatMap fun (x, cx) =>
          if cx == 0 || x.tail.dropLast != mid.take k then [] else
          (pastQ.getD (r - i) []).flatMap fun (y, cy) =>
            if cy == 0 || y.tail.dropLast != mid.drop i then [] else
            let s := x.getLast! + y.head!
            let c := cx * cy
            if s + 1 == mid.getD k 0 then [((x.head!, y.getLast!), c)]
            else if s == mid.getD k 0 then [((x.head!, y.getLast!), -c)]
            else []) (i₀, j₀) =
        rpCoeff (P.flatMap fun x => (pastQ.getD (r - i) []).flatMap fun y =>
          [(mergeRuns 1 x.1 y.1, x.2 * y.2), (mergeRuns 0 x.1 y.1, -(x.2 * y.2))]) (i₀ :: mid ++ [j₀]) := by
      intro P hP
      induction P with
      | nil => simp
      | cons x xs ih =>
        rcases x with ⟨xk, cx⟩
        have hxk_len : xk.length = i + 1 := hP (xk, cx) List.mem_cons_self
        have ih' := ih (fun z hz => hP z (List.mem_cons_of_mem _ hz))
        rw [List.flatMap_cons, List.flatMap_cons, pairCoeff_append, rpCoeff_append, ih']
        congr 1
        dsimp only
        have hxk_decomp : xk = xk.head! :: xk.tail.dropLast ++ [xk.getLast!] :=
          list_decomp_ge2 xk (by omega)
        have hpx_len : xk.tail.dropLast.length = k := by
          have := hxk_len
          cases xk with
          | nil => simp at this
          | cons a as =>
            simp only [List.tail_cons, List.length_dropLast, List.length_cons] at this ⊢
            omega
        have hQ_inner : ∀ (Q : List (List ℕ × ℤ)),
            (∀ y ∈ Q, y.1.length = (r - i) + 1) →
            pairCoeff (if cx == 0 || xk.tail.dropLast != mid.take k then [] else
              Q.flatMap fun (y, cy) =>
                if cy == 0 || y.tail.dropLast != mid.drop i then [] else
                let s := xk.getLast! + y.head!
                let c := cx * cy
                if s + 1 == mid.getD k 0 then [((xk.head!, y.getLast!), c)]
                else if s == mid.getD k 0 then [((xk.head!, y.getLast!), -c)]
                else []) (i₀, j₀) =
            rpCoeff (Q.flatMap fun y =>
              [(mergeRuns 1 xk y.1, cx * y.2), (mergeRuns 0 xk y.1, -(cx * y.2))]) (i₀ :: mid ++ [j₀]) := by
          intro Q hQ
          induction Q with
          | nil => split_ifs <;> simp
          | cons y ys ihy =>
            rcases y with ⟨yk, cy⟩
            have hyk_len : yk.length = (r - i) + 1 := hQ (yk, cy) List.mem_cons_self
            have ihy' := ihy (fun z hz => hQ z (List.mem_cons_of_mem _ hz))
            have hyk_decomp : yk = yk.head! :: yk.tail.dropLast ++ [yk.getLast!] :=
              list_decomp_ge2 yk (by omega)
            have hmid_split : mid = mid.take k ++ [mid.getD k 0] ++ mid.drop (k + 1) := by
              have hlt : k < mid.length := by omega
              calc
                mid = mid.take k ++ mid.drop k := (List.take_append_drop k mid).symm
                _ = mid.take k ++ (mid[k] :: mid.drop (k + 1)) := by
                  congr 1; exact List.drop_eq_getElem_cons hlt
                _ = mid.take k ++ [mid.getD k 0] ++ mid.drop (k + 1) := by
                  simp [List.getD, hlt]
            have hmerge_eq : ∀ midB : ℕ,
                mergeRuns midB xk yk =
                  xk.head! :: xk.tail.dropLast ++ [xk.getLast! + midB + yk.head!] ++
                    yk.tail.dropLast ++ [yk.getLast!] := fun midB => by
              conv_lhs => rw [hxk_decomp, hyk_decomp]
              exact mergeRuns_wrap_mid midB xk.head! xk.tail.dropLast xk.getLast! yk.head! yk.tail.dropLast yk.getLast!
            have htarget_eq : ∀ midB : ℕ,
                mergeRuns midB xk yk = i₀ :: mid ++ [j₀] ↔
                  xk.head! = i₀ ∧ xk.tail.dropLast = mid.take k ∧
                    xk.getLast! + midB + yk.head! = mid.getD k 0 ∧
                    yk.tail.dropLast = mid.drop i ∧ yk.getLast! = j₀ := fun midB => by
              rw [hmerge_eq midB]
              constructor
              · intro heq
                have hlen1 : (xk.head! :: xk.tail.dropLast).length = k + 1 := by simp [hpx_len]
                have hlen2 : (i₀ :: mid.take k).length = k + 1 := by
                  simp [List.length_take, Nat.min_eq_left (by omega : k ≤ mid.length)]
                have htk := congrArg (List.take (k + 1)) heq
                have hdr := congrArg (List.drop (k + 1)) heq
                have hleft1 : ((xk.head! :: xk.tail.dropLast) ++ [xk.getLast! + midB + yk.head!] ++
                    yk.tail.dropLast ++ [yk.getLast!]).take (k + 1) = xk.head! :: xk.tail.dropLast := by
                  simp only [List.append_assoc]
                  exact List.take_left' hlen1
                have hleft2 : (i₀ :: mid ++ [j₀]).take (k + 1) = i₀ :: mid.take k := by
                  simp [List.take_append_of_le_length (by omega : k ≤ mid.length)]
                rw [hleft1, hleft2] at htk
                have hright1 : ((xk.head! :: xk.tail.dropLast) ++ [xk.getLast! + midB + yk.head!] ++
                    yk.tail.dropLast ++ [yk.getLast!]).drop (k + 1) =
                    (xk.getLast! + midB + yk.head!) :: (yk.tail.dropLast ++ [yk.getLast!]) := by
                  simp only [List.append_assoc]
                  rw [List.drop_left' hlen1]
                  rfl
                have hright2 : (i₀ :: mid ++ [j₀]).drop (k + 1) =
                    mid.getD k 0 :: (mid.drop (k + 1) ++ [j₀]) := by
                  have hmid_app : i₀ :: mid ++ [j₀] =
                      (i₀ :: mid.take k) ++ (mid.getD k 0 :: (mid.drop (k + 1) ++ [j₀])) := by
                    conv_lhs => rw [hmid_split]
                    simp [List.cons_append, List.append_assoc]
                  rw [hmid_app, List.drop_left' hlen2]
                rw [hright1, hright2] at hdr
                have ha0 : xk.head! = i₀ := (List.cons.inj htk).1
                have hp_eq : xk.tail.dropLast = mid.take k := (List.cons.inj htk).2
                have hm_eq : xk.getLast! + midB + yk.head! = mid.getD k 0 := (List.cons.inj hdr).1
                have hsuf_eq := (List.cons.inj hdr).2
                have hs_len : yk.tail.dropLast.length = r - i - 1 := by
                  have := hyk_len
                  cases yk with
                  | nil => simp at this
                  | cons a as =>
                    simp only [List.tail_cons, List.length_dropLast, List.length_cons] at this ⊢
                    omega
                have hmd_len : (mid.drop (k + 1)).length = r - i - 1 := by
                  simp [List.length_drop]; omega
                have hsuf_left := congrArg (List.take (r - i - 1)) hsuf_eq
                rw [List.take_left' hs_len, List.take_left' hmd_len] at hsuf_left
                have hsuf_right := congrArg (List.drop (r - i - 1)) hsuf_eq
                rw [List.drop_left' hs_len, List.drop_left' hmd_len] at hsuf_right
                exact ⟨ha0, hp_eq, hm_eq, hsuf_left, (List.cons.inj hsuf_right).1⟩
              · rintro ⟨h1, h2, h3, h4, h5⟩
                rw [h1, h2, h3, h4, h5]
                conv_rhs => rw [hmid_split]
                simp [List.cons_append, List.append_assoc, i]
            by_cases hcondx : (cx == 0 || xk.tail.dropLast != mid.take k) = true
            · rw [ite_eq_left hcondx] at ihy' ⊢
              rw [pairCoeff_nil] at ihy' ⊢
              rw [List.flatMap_cons, rpCoeff_append, ← ihy', add_zero]
              rcases Bool.or_eq_true_iff.mp hcondx with hcx | hxp
              · have hcx0 : cx = 0 := eq_of_beq hcx; subst hcx0; simp
              · have hxp_ne : xk.tail.dropLast ≠ mid.take k := by simpa using hxp
                have hn1 : mergeRuns 1 xk yk ≠ i₀ :: mid ++ [j₀] := fun h =>
                  hxp_ne ((htarget_eq 1).mp h).2.1
                have hn0 : mergeRuns 0 xk yk ≠ i₀ :: mid ++ [j₀] := fun h =>
                  hxp_ne ((htarget_eq 0).mp h).2.1
                simp only [List.cons_append] at hn1 hn0 ⊢
                simp [hn1, hn0]
            · have hcondxf : (cx == 0 || xk.tail.dropLast != mid.take k) = false :=
                Bool.eq_false_iff.mpr hcondx
              have hxp_eq : xk.tail.dropLast = mid.take k := by
                have h2 := (Bool.or_eq_false_iff.mp hcondxf).2
                simpa using h2
              rw [ite_eq_right hcondx] at ihy' ⊢
              rw [List.flatMap_cons, List.flatMap_cons, pairCoeff_append, rpCoeff_append, ihy']
              congr 1
              dsimp only
              by_cases hcondy : (cy == 0 || yk.tail.dropLast != mid.drop i) = true
              · rw [ite_eq_left hcondy, pairCoeff_nil]
                rcases Bool.or_eq_true_iff.mp hcondy with hcy | hys
                · have hcy0 : cy = 0 := eq_of_beq hcy; subst hcy0; simp
                · have hys_ne : yk.tail.dropLast ≠ mid.drop i := by simpa using hys
                  have hn1 : mergeRuns 1 xk yk ≠ i₀ :: mid ++ [j₀] := fun h =>
                    hys_ne ((htarget_eq 1).mp h).2.2.2.1
                  have hn0 : mergeRuns 0 xk yk ≠ i₀ :: mid ++ [j₀] := fun h =>
                    hys_ne ((htarget_eq 0).mp h).2.2.2.1
                  simp only [List.cons_append] at hn1 hn0 ⊢
                  simp [hn1, hn0]
              · have hcondyf : (cy == 0 || yk.tail.dropLast != mid.drop i) = false :=
                  Bool.eq_false_iff.mpr hcondy
                have hys_eq : yk.tail.dropLast = mid.drop i := by
                  have h2 := (Bool.or_eq_false_iff.mp hcondyf).2
                  simpa using h2
                rw [ite_eq_right hcondy]
                have h1_iff : ((xk.getLast! + yk.head! + 1 == mid.getD k 0) = true ∧
                    (xk.head!, yk.getLast!) = (i₀, j₀)) ↔ mergeRuns 1 xk yk = i₀ :: mid ++ [j₀] := by
                  rw [htarget_eq 1]
                  constructor
                  · rintro ⟨hs, hp⟩
                    have hs' : xk.getLast! + 1 + yk.head! = mid.getD k 0 := by
                      have := eq_of_beq hs; omega
                    exact ⟨congrArg Prod.fst hp, hxp_eq, hs', hys_eq, congrArg Prod.snd hp⟩
                  · rintro ⟨h1, _, h3, _, h5⟩
                    exact ⟨beq_iff_eq.mpr (by omega), Prod.ext h1 h5⟩
                have h0_iff : ((xk.getLast! + yk.head! == mid.getD k 0) = true ∧
                    (xk.head!, yk.getLast!) = (i₀, j₀)) ↔ mergeRuns 0 xk yk = i₀ :: mid ++ [j₀] := by
                  rw [htarget_eq 0]
                  constructor
                  · rintro ⟨hs, hp⟩
                    have hs' : xk.getLast! + 0 + yk.head! = mid.getD k 0 := by
                      have := eq_of_beq hs; omega
                    exact ⟨congrArg Prod.fst hp, hxp_eq, hs', hys_eq, congrArg Prod.snd hp⟩
                  · rintro ⟨h1, _, h3, _, h5⟩
                    exact ⟨beq_iff_eq.mpr (by omega), Prod.ext h1 h5⟩
                by_cases hm1 : (xk.getLast! + yk.head! + 1 == mid.getD k 0) = true
                · have hm0 : (xk.getLast! + yk.head! == mid.getD k 0) = false :=
                    beq_false_of_ne (by have := eq_of_beq hm1; omega)
                  have hm0' : mergeRuns 0 xk yk ≠ i₀ :: mid ++ [j₀] := fun h => by
                    have hne := (h0_iff.mpr h).1; rw [hm0] at hne; cases hne
                  rw [ite_eq_left hm1, pairCoeff_cons, pairCoeff_nil, add_zero]
                  rw [rpCoeff_cons, rpCoeff_cons, rpCoeff_nil, add_zero, beq_false_of_ne hm0']
                  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
                  by_cases hp : (xk.head!, yk.getLast!) = (i₀, j₀)
                  · have hmg := h1_iff.mp ⟨hm1, hp⟩
                    rw [beq_iff_eq.mpr hp, beq_iff_eq.mpr hmg]
                  · have hmg : mergeRuns 1 xk yk ≠ i₀ :: mid ++ [j₀] := fun h =>
                      hp (h1_iff.mpr h).2
                    rw [beq_false_of_ne hp, beq_false_of_ne hmg]
                · rw [ite_eq_right hm1]
                  have hmg1 : mergeRuns 1 xk yk ≠ i₀ :: mid ++ [j₀] := fun h =>
                    hm1 (h1_iff.mpr h).1
                  by_cases hm0 : (xk.getLast! + yk.head! == mid.getD k 0) = true
                  · rw [ite_eq_left hm0, pairCoeff_cons, pairCoeff_nil, add_zero]
                    rw [rpCoeff_cons, rpCoeff_cons, rpCoeff_nil, add_zero, beq_false_of_ne hmg1]
                    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                    by_cases hp : (xk.head!, yk.getLast!) = (i₀, j₀)
                    · have hmg := h0_iff.mp ⟨hm0, hp⟩
                      rw [beq_iff_eq.mpr hp, beq_iff_eq.mpr hmg]
                    · have hmg : mergeRuns 0 xk yk ≠ i₀ :: mid ++ [j₀] := fun h =>
                        hp (h0_iff.mpr h).2
                      rw [beq_false_of_ne hp, beq_false_of_ne hmg]
                  · rw [ite_eq_right hm0, pairCoeff_nil]
                    have hmg0 : mergeRuns 0 xk yk ≠ i₀ :: mid ++ [j₀] := fun h =>
                      hm0 (h0_iff.mpr h).1
                    rw [rpCoeff_cons, rpCoeff_cons, rpCoeff_nil, add_zero,
                      beq_false_of_ne hmg1, beq_false_of_ne hmg0]
                    simp
        exact hQ_inner (pastQ.getD (r - i) []) hri_len
    exact hP_flat (pastP.getD i []) hi_len

private theorem rpCoeff_knownRaw_local_eq {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (pastP pastQ : List RunPoly) (r : ℕ) (hr : 2 ≤ r)
    (mid : List ℕ) (hmid : mid.length = r - 1)
    (hp_keys : ∀ a < r, ∀ x ∈ pastP.getD a [], x.1.length = a + 1)
    (hq_keys : ∀ b < r, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1)
    (hp_lt : ∀ a < r - 1, aLayer P a = rpEval (pastP.getD a []))
    (hq_lt : ∀ b < r - 1, aLayer Q b = rpEval (pastQ.getD b []))
    (hp_top : ∀ x, x.length = r → (r = 2 ∨ midOfRuns x = mid.dropLast) →
      (aLayer P (r - 1)).coeff (runsWord x) = rpCoeff (pastP.getD (r - 1) []) x)
    (hq_top : ∀ y, y.length = r → (r = 2 ∨ midOfRuns y = mid.tail) →
      (aLayer Q (r - 1)).coeff (runsWord y) = rpCoeff (pastQ.getD (r - 1) []) y)
    (i₀ j₀ : ℕ) :
    pairCoeff (knownForMid pastP pastQ r mid) (i₀, j₀) =
      ((∑ i ∈ Finset.range r, aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i)) +
       (∑ i ∈ Finset.Ico 1 r, aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i))).coeff
        (runsWord (i₀ :: mid ++ [j₀])) := by
  obtain ⟨trueTopP, htp_keys, htp_eval⟩ := exists_runPoly_aLayer hPp (r - 1)
  obtain ⟨trueTopQ, htq_keys, htq_eval⟩ := exists_runPoly_aLayer hQp (r - 1)
  have htp_keys' : ∀ x ∈ trueTopP, x.1.length = (r - 1) + 1 := fun x hx => by
    have := htp_keys x hx; omega
  have htq_keys' : ∀ y ∈ trueTopQ, y.1.length = (r - 1) + 1 := fun y hy => by
    have := htq_keys y hy; omega
  let pastP' : List RunPoly := List.ofFn fun idx : Fin r =>
    if idx.1 < r - 1 then pastP.getD idx.1 [] else trueTopP
  let pastQ' : List RunPoly := List.ofFn fun idx : Fin r =>
    if idx.1 < r - 1 then pastQ.getD idx.1 [] else trueTopQ
  have hp'_getD : ∀ a < r, pastP'.getD a [] = if a < r - 1 then pastP.getD a [] else trueTopP := by
    intro a ha
    simp [pastP', List.getD, ha]
  have hq'_getD : ∀ b < r, pastQ'.getD b [] = if b < r - 1 then pastQ.getD b [] else trueTopQ := by
    intro b hb
    simp [pastQ', List.getD, hb]
  have hp'_keys : ∀ a < r, ∀ x ∈ pastP'.getD a [], x.1.length = a + 1 := by
    intro a ha x hx
    rw [hp'_getD a ha] at hx
    split_ifs at hx with hlt
    · exact hp_keys a ha x hx
    · obtain rfl : a = r - 1 := by omega
      exact htp_keys' x hx
  have hq'_keys : ∀ b < r, ∀ y ∈ pastQ'.getD b [], y.1.length = b + 1 := by
    intro b hb y hy
    rw [hq'_getD b hb] at hy
    split_ifs at hy with hlt
    · exact hq_keys b hb y hy
    · obtain rfl : b = r - 1 := by omega
      exact htq_keys' y hy
  have hp'_eq : ∀ a < r, aLayer P a = rpEval (pastP'.getD a []) := by
    intro a ha
    rw [hp'_getD a ha]
    split_ifs with hlt
    · exact hp_lt a hlt
    · obtain rfl : a = r - 1 := by omega
      exact htp_eval.symm
  have hq'_eq : ∀ b < r, aLayer Q b = rpEval (pastQ'.getD b []) := by
    intro b hb
    rw [hq'_getD b hb]
    split_ifs with hlt
    · exact hq_lt b hlt
    · obtain rfl : b = r - 1 := by omega
      exact htq_eval.symm
  have hknown_prime : pairCoeff (knownForMid pastP' pastQ' r mid) (i₀, j₀) =
      ((∑ i ∈ Finset.range r, aLayer P i * FPS.single [AB.a] 1 * aLayer Q (r - 1 - i)) +
       (∑ i ∈ Finset.Ico 1 r, aLayer P i * (FPS.single [AB.b] 1 - 1) * aLayer Q (r - i))).coeff
        (runsWord (i₀ :: mid ++ [j₀])) := by
    rw [pairCoeff_knownForMid_eq_rpCoeff_knownRaw pastP' pastQ' r hr mid hmid hp'_keys hq'_keys i₀ j₀]
    rw [← rpCoeff_rpNorm (knownRaw pastP' pastQ' r) (i₀ :: mid ++ [j₀])]
    change rpCoeff (knownPoly pastP' pastQ' r) (i₀ :: mid ++ [j₀]) = _
    have hk_keys := knownPoly_keys pastP' pastQ' r (by omega) hp'_keys hq'_keys
    simp only [List.cons_append]
    rw [← rpEval_coeff_runsWord (knownPoly pastP' pastQ' r) (fun x hx => by
      intro h0; have := hk_keys x hx; simp [h0] at this) i₀ (mid ++ [j₀])]
    rw [rpEval_knownPoly pastP' pastQ' r (by omega) hp'_keys hq'_keys hp'_eq hq'_eq]
  rw [← hknown_prime]
  -- Compare knownForMid on (pastP, pastQ) vs (pastP', pastQ')
  have hp_top_coeff : ∀ x, x.length = r → (r = 2 ∨ midOfRuns x = mid.dropLast) →
      rpCoeff (pastP.getD (r - 1) []) x = rpCoeff trueTopP x := by
    intro x hx hcond
    rw [← hp_top x hx hcond, ← htp_eval]
    cases x with
    | nil => simp at hx; omega
    | cons a as =>
      exact rpEval_coeff_runsWord trueTopP (fun z hz => by
        intro h0; have := htp_keys z hz; simp [h0] at this) a as
  have hq_top_coeff : ∀ y, y.length = r → (r = 2 ∨ midOfRuns y = mid.tail) →
      rpCoeff (pastQ.getD (r - 1) []) y = rpCoeff trueTopQ y := by
    intro y hy hcond
    rw [← hq_top y hy hcond, ← htq_eval]
    cases y with
    | nil => simp at hy; omega
    | cons a as =>
      exact rpEval_coeff_runsWord trueTopQ (fun z hz => by
        intro h0; have := htq_keys z hz; simp [h0] at this) a as
  -- Helper: t1 bilinear sum via rpCoeff
  have ht1_sum : ∀ (P : RunPoly) (Q : RunPoly) (a : ℕ) (ha : a < r)
      (hP : ∀ x ∈ P, x.1.length = a + 1) (hQ : ∀ y ∈ Q, y.1.length = (r - 1 - a) + 1),
      pairCoeff (P.flatMap fun (x, cx) =>
        if cx == 0 || x.tail != mid.take a then [] else
        Q.filterMap fun (y, cy) =>
          if cy == 0 || y.dropLast != mid.drop a then none else
          some ((x.head!, y.getLast!), cx * cy)) (i₀, j₀) =
      rpCoeff P (i₀ :: mid.take a) * rpCoeff Q (mid.drop a ++ [j₀]) := by
    intro P Q a ha hP hQ
    induction P with
    | nil => simp
    | cons x xs ih =>
      rcases x with ⟨xk, cx⟩
      have hxk_len : xk.length = a + 1 := hP (xk, cx) List.mem_cons_self
      rw [List.flatMap_cons, pairCoeff_append, ih (fun z hz => hP z (List.mem_cons_of_mem _ hz)),
        rpCoeff_cons, add_mul]
      congr 1
      dsimp only
      have hQ_sum : ∀ (R : RunPoly) (hR : ∀ y ∈ R, y.1.length = (r - 1 - a) + 1),
          pairCoeff (R.filterMap fun (y, cy) =>
            if cy == 0 || y.dropLast != mid.drop a then none else
            some ((xk.head!, y.getLast!), cx * cy)) (i₀, j₀) =
          (if xk.head! = i₀ then cx else 0) * rpCoeff R (mid.drop a ++ [j₀]) := by
        intro R hR
        induction R with
        | nil => simp
        | cons y ys ihy =>
          rcases y with ⟨yk, cy⟩
          have hyk_len : yk.length = (r - 1 - a) + 1 := hR (yk, cy) List.mem_cons_self
          have hyk_ne : yk ≠ [] := fun h => by simp [h] at hyk_len
          have hyk_dec := (list_dropLast_append_getLast_ne_nil yk hyk_ne).symm
          rw [List.filterMap_cons, rpCoeff_cons]
          dsimp only
          by_cases hcondy : (cy == 0 || yk.dropLast != mid.drop a) = true
          · rw [ite_eq_left hcondy]
            dsimp only
            rw [mul_add, ihy (fun z hz => hR z (List.mem_cons_of_mem _ hz))]
            rcases Bool.or_eq_true_iff.mp hcondy with hcy | hyd
            · have hcy0 : cy = 0 := eq_of_beq hcy; subst hcy0; simp
            · have hyd_ne : yk.dropLast ≠ mid.drop a := by simpa using hyd
              have hne : yk ≠ mid.drop a ++ [j₀] := fun h => by
                apply hyd_ne
                rw [h, list_dropLast_append_singleton]
              simp [beq_false_of_ne hne]
          · have hcondyf : (cy == 0 || yk.dropLast != mid.drop a) = false := Bool.eq_false_iff.mpr hcondy
            have hyd_eq : yk.dropLast = mid.drop a := by simpa using (Bool.or_eq_false_iff.mp hcondyf).2
            rw [ite_eq_right hcondy]
            dsimp only
            rw [pairCoeff_cons, mul_add, ihy (fun z hz => hR z (List.mem_cons_of_mem _ hz))]
            congr 1
            by_cases hxi : xk.head! = i₀ <;> by_cases hyj : yk.getLast! = j₀
            · have heq : yk = mid.drop a ++ [j₀] := by rw [hyk_dec, hyd_eq, hyj]
              simp [hxi, heq]
            · have hne : yk ≠ mid.drop a ++ [j₀] := fun h => by
                apply hyj; rw [h, list_getLast!_append_singleton]
              have hb1 : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                beq_false_of_ne (fun h => hyj (congrArg Prod.snd h))
              rw [hb1, beq_false_of_ne hne]; simp
            · have hb1 : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                beq_false_of_ne (fun h => hxi (congrArg Prod.fst h))
              rw [hb1]; simp [hxi]
            · have hb1 : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                beq_false_of_ne (fun h => hxi (congrArg Prod.fst h))
              rw [hb1]; simp [hxi]
      have hxk_dec : xk = xk.head! :: xk.tail := by
        cases xk with
        | nil => simp at hxk_len
        | cons u us => rfl
      by_cases hcondx : (cx == 0 || xk.tail != mid.take a) = true
      · rw [ite_eq_left hcondx, pairCoeff_nil]
        rcases Bool.or_eq_true_iff.mp hcondx with hcx | hxt
        · have hcx0 : cx = 0 := eq_of_beq hcx; subst hcx0; simp
        · have hxt_ne : xk.tail ≠ mid.take a := by simpa using hxt
          have hne : xk ≠ i₀ :: mid.take a := fun h => hxt_ne (by rw [h]; rfl)
          simp [beq_false_of_ne hne]
      · have hcondxf : (cx == 0 || xk.tail != mid.take a) = false := Bool.eq_false_iff.mpr hcondx
        have hxt_eq : xk.tail = mid.take a := by simpa using (Bool.or_eq_false_iff.mp hcondxf).2
        rw [ite_eq_right hcondx, hQ_sum Q hQ]
        by_cases hxi : xk.head! = i₀
        · have heq : xk = i₀ :: mid.take a := by rw [hxk_dec, hxi, hxt_eq]
          simp [heq]
        · have hne : xk ≠ i₀ :: mid.take a := fun h => hxi (by rw [h]; rfl)
          simp [hxi, beq_false_of_ne hne]
  -- Helper: t2 bilinear sum via rpCoeff
  have ht2_sum : ∀ (P Q : RunPoly) (k : ℕ) (hk : k < r - 1)
      (hP : ∀ x ∈ P, x.1.length = (k + 1) + 1)
      (hQ : ∀ y ∈ Q, y.1.length = (r - (k + 1)) + 1),
      pairCoeff (P.flatMap fun (x, cx) =>
        if cx == 0 || x.tail.dropLast != mid.take k then [] else
        Q.flatMap fun (y, cy) =>
          if cy == 0 || y.tail.dropLast != mid.drop (k + 1) then [] else
          let s := x.getLast! + y.head!
          let c := cx * cy
          if s + 1 == mid.getD k 0 then [((x.head!, y.getLast!), c)]
          else if s == mid.getD k 0 then [((x.head!, y.getLast!), -c)]
          else []) (i₀, j₀) =
      ∑ lx ∈ Finset.range (mid.getD k 0 + 1),
        rpCoeff P (i₀ :: mid.take k ++ [lx]) *
        ((if lx + 1 ≤ mid.getD k 0 then rpCoeff Q ((mid.getD k 0 - lx - 1) :: mid.drop (k + 1) ++ [j₀]) else 0) -
         rpCoeff Q ((mid.getD k 0 - lx) :: mid.drop (k + 1) ++ [j₀])) := by
    intro P Q k hk hP hQ
    let target := mid.getD k 0
    induction P with
    | nil => simp
    | cons x xs ih =>
      rcases x with ⟨xk, cx⟩
      have hxk_len : xk.length = (k + 1) + 1 := hP (xk, cx) List.mem_cons_self
      have hxk_dec : xk = xk.head! :: xk.tail.dropLast ++ [xk.getLast!] :=
        list_decomp_ge2 xk (by omega)
      rw [List.flatMap_cons, pairCoeff_append, ih (fun z hz => hP z (List.mem_cons_of_mem _ hz))]
      have hsum_split' : (∑ lx ∈ Finset.range (target + 1),
          rpCoeff ((xk, cx) :: xs) (i₀ :: mid.take k ++ [lx]) *
          ((if lx + 1 ≤ target then rpCoeff Q ((target - lx - 1) :: mid.drop (k + 1) ++ [j₀]) else 0) -
           rpCoeff Q ((target - lx) :: mid.drop (k + 1) ++ [j₀]))) =
          (∑ lx ∈ Finset.range (target + 1),
            (if xk == i₀ :: mid.take k ++ [lx] then cx else 0) *
            ((if lx + 1 ≤ target then rpCoeff Q ((target - lx - 1) :: mid.drop (k + 1) ++ [j₀]) else 0) -
             rpCoeff Q ((target - lx) :: mid.drop (k + 1) ++ [j₀]))) +
          (∑ lx ∈ Finset.range (target + 1),
            rpCoeff xs (i₀ :: mid.take k ++ [lx]) *
            ((if lx + 1 ≤ target then rpCoeff Q ((target - lx - 1) :: mid.drop (k + 1) ++ [j₀]) else 0) -
             rpCoeff Q ((target - lx) :: mid.drop (k + 1) ++ [j₀]))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun lx _ => ?_
        rw [rpCoeff_cons]
        ring
      rw [hsum_split']
      congr 1
      dsimp only
      have hQ_inner : ∀ (R : RunPoly) (hR : ∀ y ∈ R, y.1.length = (r - (k + 1)) + 1),
          pairCoeff (R.flatMap fun (y, cy) =>
            if cy == 0 || y.tail.dropLast != mid.drop (k + 1) then [] else
            let s := xk.getLast! + y.head!
            let c := cx * cy
            if s + 1 == target then [((xk.head!, y.getLast!), c)]
            else if s == target then [((xk.head!, y.getLast!), -c)]
            else []) (i₀, j₀) =
          (if xk.head! = i₀ ∧ xk.getLast! ≤ target then
            cx * ((if xk.getLast! + 1 ≤ target then rpCoeff R ((target - xk.getLast! - 1) :: mid.drop (k + 1) ++ [j₀]) else 0) -
              rpCoeff R ((target - xk.getLast!) :: mid.drop (k + 1) ++ [j₀]))
          else 0) := by
        intro R hR
        induction R with
        | nil => simp
        | cons y ys ihy =>
          rcases y with ⟨yk, cy⟩
          have hyk_len : yk.length = (r - (k + 1)) + 1 := hR (yk, cy) List.mem_cons_self
          have hyk_dec : yk = yk.head! :: yk.tail.dropLast ++ [yk.getLast!] :=
            list_decomp_ge2 yk (by omega)
          rw [List.flatMap_cons, pairCoeff_append, ihy (fun z hz => hR z (List.mem_cons_of_mem _ hz))]
          rw [rpCoeff_cons, rpCoeff_cons]
          dsimp only
          by_cases hcondy : (cy == 0 || yk.tail.dropLast != mid.drop (k + 1)) = true
          · rw [ite_eq_left hcondy, pairCoeff_nil, zero_add]
            rcases Bool.or_eq_true_iff.mp hcondy with hcy | hys
            · have hcy0 : cy = 0 := eq_of_beq hcy; subst hcy0
              split_ifs <;> ring
            · have hys_ne : yk.tail.dropLast ≠ mid.drop (k + 1) := by simpa using hys
              have hne1 : ∀ m, yk ≠ m :: mid.drop (k + 1) ++ [j₀] := fun m h => by
                apply hys_ne
                rw [h, List.cons_append, List.tail_cons, list_dropLast_append_singleton]
              have hb1 : (yk == (target - xk.getLast! - 1) :: mid.drop (k + 1) ++ [j₀]) = false :=
                beq_false_of_ne (hne1 _)
              have hb0 : (yk == (target - xk.getLast!) :: mid.drop (k + 1) ++ [j₀]) = false :=
                beq_false_of_ne (hne1 _)
              rw [hb1, hb0]
              simp
          · have hcondyf : (cy == 0 || yk.tail.dropLast != mid.drop (k + 1)) = false :=
              Bool.eq_false_iff.mpr hcondy
            have hys_eq : yk.tail.dropLast = mid.drop (k + 1) := by
              simpa using (Bool.or_eq_false_iff.mp hcondyf).2
            rw [ite_eq_right hcondy]
            by_cases hm1 : (xk.getLast! + yk.head! + 1 == target) = true
            · have hm1_eq : xk.getLast! + yk.head! + 1 = target := eq_of_beq hm1
              have hle : xk.getLast! ≤ target := by omega
              have hle1 : xk.getLast! + 1 ≤ target := by omega
              have hyh_eq : yk.head! = target - xk.getLast! - 1 := by omega
              have hyh_ne : yk.head! ≠ target - xk.getLast! := by omega
              rw [ite_eq_left hm1, pairCoeff_cons, pairCoeff_nil, add_zero]
              by_cases hxi : xk.head! = i₀ <;> by_cases hyj : yk.getLast! = j₀
              · have hpair : (xk.head!, yk.getLast!) = (i₀, j₀) := Prod.ext hxi hyj
                have hy1 : yk = (target - xk.getLast! - 1) :: mid.drop (k + 1) ++ [j₀] := by
                  rw [hyk_dec, hyh_eq, hys_eq, hyj]
                have hy0 : yk ≠ (target - xk.getLast!) :: mid.drop (k + 1) ++ [j₀] := fun h =>
                  hyh_ne (by rw [h]; rfl)
                rw [beq_iff_eq.mpr hpair, beq_iff_eq.mpr hy1, beq_false_of_ne hy0]
                simp only [eq_true (And.intro hxi hle), eq_true hle1, eq_self, Bool.false_eq_true, ↓reduceIte, zero_add]
                ring
              · have hb : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                  beq_false_of_ne (fun h => hyj (congrArg Prod.snd h))
                have hy1 : yk ≠ (target - xk.getLast! - 1) :: mid.drop (k + 1) ++ [j₀] := fun h =>
                  hyj (by rw [h, list_getLast!_append_singleton])
                have hy0 : yk ≠ (target - xk.getLast!) :: mid.drop (k + 1) ++ [j₀] := fun h =>
                  hyj (by rw [h, list_getLast!_append_singleton])
                rw [hb, beq_false_of_ne hy1, beq_false_of_ne hy0]
                simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              · have hb : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                  beq_false_of_ne (fun h => hxi (congrArg Prod.fst h))
                rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                rw [ite_eq_right (fun h => hxi h.1), ite_eq_right (fun h => hxi h.1)]
              · have hb : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                  beq_false_of_ne (fun h => hxi (congrArg Prod.fst h))
                rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                rw [ite_eq_right (fun h => hxi h.1), ite_eq_right (fun h => hxi h.1)]
            · rw [ite_eq_right hm1]
              have hm1_ne : xk.getLast! + yk.head! + 1 ≠ target := by simpa using hm1
              by_cases hm0 : (xk.getLast! + yk.head! == target) = true
              · have hm0_eq : xk.getLast! + yk.head! = target := eq_of_beq hm0
                have hle : xk.getLast! ≤ target := by omega
                have hyh_eq : yk.head! = target - xk.getLast! := by omega
                rw [ite_eq_left hm0, pairCoeff_cons, pairCoeff_nil, add_zero]
                by_cases hxi : xk.head! = i₀ <;> by_cases hyj : yk.getLast! = j₀
                · have hpair : (xk.head!, yk.getLast!) = (i₀, j₀) := Prod.ext hxi hyj
                  have hy0 : yk = (target - xk.getLast!) :: mid.drop (k + 1) ++ [j₀] := by
                    rw [hyk_dec, hyh_eq, hys_eq, hyj]
                  rw [beq_iff_eq.mpr hpair, beq_iff_eq.mpr hy0]
                  simp only [eq_true (And.intro hxi hle), eq_self, ↓reduceIte]
                  by_cases hle1 : xk.getLast! + 1 ≤ target
                  · have hy1 : yk ≠ (target - xk.getLast! - 1) :: mid.drop (k + 1) ++ [j₀] := fun h => by
                      have hh : yk.head! = target - xk.getLast! - 1 := by rw [h]; rfl
                      omega
                    rw [beq_false_of_ne hy1]
                    simp only [eq_true hle1, Bool.false_eq_true, ↓reduceIte, zero_add]
                    ring
                  · simp only [eq_false hle1, ↓reduceIte]
                    ring
                · have hb : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                    beq_false_of_ne (fun h => hyj (congrArg Prod.snd h))
                  have hy0 : yk ≠ (target - xk.getLast!) :: mid.drop (k + 1) ++ [j₀] := fun h =>
                    hyj (by rw [h, list_getLast!_append_singleton])
                  rw [hb, beq_false_of_ne hy0]
                  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                  by_cases hle1 : xk.getLast! + 1 ≤ target
                  · have hy1 : yk ≠ (target - xk.getLast! - 1) :: mid.drop (k + 1) ++ [j₀] := fun h =>
                      hyj (by rw [h, list_getLast!_append_singleton])
                    rw [beq_false_of_ne hy1]
                    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                  · rw [ite_eq_right hle1, ite_eq_right hle1]
                · have hb : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                    beq_false_of_ne (fun h => hxi (congrArg Prod.fst h))
                  rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                  rw [ite_eq_right (fun h => hxi h.1), ite_eq_right (fun h => hxi h.1)]
                · have hb : ((xk.head!, yk.getLast!) == (i₀, j₀)) = false :=
                    beq_false_of_ne (fun h => hxi (congrArg Prod.fst h))
                  rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                  rw [ite_eq_right (fun h => hxi h.1), ite_eq_right (fun h => hxi h.1)]
              · have hm0_ne : xk.getLast! + yk.head! ≠ target := by simpa using hm0
                rw [ite_eq_right hm0, pairCoeff_nil, zero_add]
                by_cases hs : xk.head! = i₀ ∧ xk.getLast! ≤ target
                · rw [ite_eq_left hs, ite_eq_left hs]
                  have hle := hs.2
                  have hy0 : yk ≠ (target - xk.getLast!) :: mid.drop (k + 1) ++ [j₀] := fun h => by
                    have hh : yk.head! = target - xk.getLast! := by rw [h]; rfl
                    omega
                  by_cases hle1 : xk.getLast! + 1 ≤ target
                  · have hy1 : yk ≠ (target - xk.getLast! - 1) :: mid.drop (k + 1) ++ [j₀] := fun h => by
                      have hh : yk.head! = target - xk.getLast! - 1 := by rw [h]; rfl
                      omega
                    rw [ite_eq_left hle1, ite_eq_left hle1, beq_false_of_ne hy1, beq_false_of_ne hy0]
                    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                  · rw [ite_eq_right hle1, ite_eq_right hle1, beq_false_of_ne hy0]
                    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                · rw [ite_eq_right hs, ite_eq_right hs]
      by_cases hcondx : (cx == 0 || xk.tail.dropLast != mid.take k) = true
      · rw [ite_eq_left hcondx, pairCoeff_nil]
        rcases Bool.or_eq_true_iff.mp hcondx with hcx | hxp
        · have hcx0 : cx = 0 := eq_of_beq hcx; subst hcx0
          symm; apply Finset.sum_eq_zero; intro lx _; simp
        · have hxp_ne : xk.tail.dropLast ≠ mid.take k := by simpa using hxp
          symm; apply Finset.sum_eq_zero; intro lx _
          have hne : xk ≠ i₀ :: mid.take k ++ [lx] := fun h => by
            apply hxp_ne; rw [h, List.cons_append, List.tail_cons, list_dropLast_append_singleton]
          rw [beq_false_of_ne hne]
          simp
      · have hcondxf : (cx == 0 || xk.tail.dropLast != mid.take k) = false :=
          Bool.eq_false_iff.mpr hcondx
        have hxp_eq : xk.tail.dropLast = mid.take k := by
          simpa using (Bool.or_eq_false_iff.mp hcondxf).2
        rw [ite_eq_right hcondx, hQ_inner Q hQ]
        by_cases hcond_top : xk.head! = i₀ ∧ xk.getLast! ≤ target
        · rw [ite_eq_left hcond_top]
          have hsub : {xk.getLast!} ⊆ Finset.range (target + 1) := by
            intro t ht; simp only [Finset.mem_singleton] at ht; subst ht
            rw [Finset.mem_range]; exact Nat.lt_succ_of_le hcond_top.2
          symm
          rw [← Finset.sum_subset hsub (fun lx _ hnot => by
            simp only [Finset.mem_singleton] at hnot
            have hne : xk ≠ i₀ :: mid.take k ++ [lx] := fun h => by
              apply hnot; rw [h, list_getLast!_append_singleton]
            rw [beq_false_of_ne hne]
            simp)]
          rw [Finset.sum_singleton]
          have heq_xk : xk = i₀ :: mid.take k ++ [xk.getLast!] := by
            conv_lhs => rw [hxk_dec, hcond_top.1, hxp_eq]
          rw [beq_iff_eq.mpr heq_xk]
          simp
        · rw [ite_eq_right hcond_top]
          symm; apply Finset.sum_eq_zero; intro lx hlx
          rw [Finset.mem_range] at hlx
          have hne : xk ≠ i₀ :: mid.take k ++ [lx] := fun h => by
            apply hcond_top
            refine ⟨by rw [h]; rfl, ?_⟩
            rw [h, list_getLast!_append_singleton]
            exact Nat.lt_succ_iff.mp hlx
          rw [beq_false_of_ne hne]
          simp
  dsimp [knownForMid]
  rw [pairCoeff_append, pairCoeff_append, pairCoeff_flatMap, pairCoeff_flatMap,
    pairCoeff_flatMap, pairCoeff_flatMap]
  congr 1
  · refine list_sum_map_eq_map _ _ _ fun a ha => ?_
    have har : a < r := List.mem_range.mp ha
    rw [ht1_sum (pastP.getD a []) (pastQ.getD (r - 1 - a) []) a har (hp_keys a har) (hq_keys (r - 1 - a) (by omega))]
    rw [ht1_sum (pastP'.getD a []) (pastQ'.getD (r - 1 - a) []) a har (hp'_keys a har) (hq'_keys (r - 1 - a) (by omega))]
    rw [hp'_getD a har, hq'_getD (r - 1 - a) (by omega)]
    have hP_match_a : rpCoeff (pastP.getD a []) (i₀ :: mid.take a) =
        rpCoeff (if a < r - 1 then pastP.getD a [] else trueTopP) (i₀ :: mid.take a) := by
      split_ifs with hlt
      · rfl
      · obtain rfl : a = r - 1 := by omega
        have hxlen : (i₀ :: mid.take (r - 1)).length = r := by
          simp [List.length_take, Nat.min_eq_left (by omega : r - 1 ≤ mid.length)]; omega
        have hcond : r = 2 ∨ midOfRuns (i₀ :: mid.take (r - 1)) = mid.dropLast := by
          right
          have htk : mid.take (r - 1) = mid := List.take_of_length_le (by omega)
          simp [midOfRuns, htk]
        exact hp_top_coeff (i₀ :: mid.take (r - 1)) hxlen hcond
    have hQ_match_b : rpCoeff (pastQ.getD (r - 1 - a) []) (mid.drop a ++ [j₀]) =
        rpCoeff (if r - 1 - a < r - 1 then pastQ.getD (r - 1 - a) [] else trueTopQ) (mid.drop a ++ [j₀]) := by
      split_ifs with hlt
      · rfl
      · obtain ha0 : a = 0 := by omega
        subst ha0
        simp only [Nat.sub_zero, List.drop_zero]
        have hylen : (mid ++ [j₀]).length = r := by simp [hmid]; omega
        have hcond : r = 2 ∨ midOfRuns (mid ++ [j₀]) = mid.tail := by
          right
          cases mid with
          | nil => simp at hmid; omega
          | cons m ms => simp [midOfRuns]
        exact hq_top_coeff (mid ++ [j₀]) hylen hcond
    rw [hP_match_a, hQ_match_b]
  · refine list_sum_map_eq_map _ _ _ fun k hk => ?_
    have hkr : k < r - 1 := List.mem_range.mp hk
    rw [ht2_sum (pastP.getD (k + 1) []) (pastQ.getD (r - (k + 1)) []) k hkr
      (hp_keys (k + 1) (by omega)) (hq_keys (r - (k + 1)) (by omega))]
    rw [ht2_sum (pastP'.getD (k + 1) []) (pastQ'.getD (r - (k + 1)) []) k hkr
      (hp'_keys (k + 1) (by omega)) (hq'_keys (r - (k + 1)) (by omega))]
    rw [hp'_getD (k + 1) (by omega), hq'_getD (r - (k + 1)) (by omega)]
    refine Finset.sum_congr rfl fun lx _ => ?_
    have hP_match : rpCoeff (pastP.getD (k + 1) []) (i₀ :: mid.take k ++ [lx]) =
        rpCoeff (if k + 1 < r - 1 then pastP.getD (k + 1) [] else trueTopP) (i₀ :: mid.take k ++ [lx]) := by
      split_ifs with hlt
      · rfl
      · have hkeq : k = r - 2 := by omega
        have hkeq1 : k + 1 = r - 1 := by omega
        rw [hkeq1]
        have hxlen : (i₀ :: mid.take k ++ [lx]).length = r := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]
          omega
        have hcond : r = 2 ∨ midOfRuns (i₀ :: mid.take k ++ [lx]) = mid.dropLast := by
          by_cases hr2 : r = 2
          · exact Or.inl hr2
          · right
            rw [midOfRuns_cons_mid_snoc]
            have hdl : mid.dropLast = mid.take (mid.length - 1) := by
              cases hmt : mid using List.reverseRecOn with
              | nil => simp [hmt] at hmid; omega
              | append_singleton xs x =>
                rw [list_dropLast_append_singleton]
                simp [List.length_append]
            rw [hdl, hmid]
            exact congrArg (fun n => mid.take n) (by omega)
        exact hp_top_coeff _ hxlen hcond
    have hQ_match : ∀ m : ℕ,
        rpCoeff (pastQ.getD (r - (k + 1)) []) (m :: mid.drop (k + 1) ++ [j₀]) =
        rpCoeff (if r - (k + 1) < r - 1 then pastQ.getD (r - (k + 1)) [] else trueTopQ)
          (m :: mid.drop (k + 1) ++ [j₀]) := by
      intro m
      split_ifs with hlt
      · rfl
      · have hk0 : k = 0 := by omega
        have hrk : r - (k + 1) = r - 1 := by omega
        rw [hrk]
        have hylen : (m :: mid.drop (k + 1) ++ [j₀]).length = r := by
          simp [hmid, hk0]; omega
        have hcond : r = 2 ∨ midOfRuns (m :: mid.drop (k + 1) ++ [j₀]) = mid.tail := by
          right
          rw [midOfRuns_cons_mid_snoc, hk0, List.drop_one]
        exact hq_top_coeff _ hylen hcond
    rw [hP_match, hQ_match, hQ_match]

private theorem edgeFlow_expectedEdges {d e ps qs cap inner : ℕ} (hps : 0 < ps) (hqs : 0 < qs)
    (wP wQ : ℕ × ℕ → ℤ)
    (hP_supp : ∀ pi pj, d < pi + pj + inner → wP (pi, pj) = 0)
    (hQ_supp : ∀ qi qj, e < qi + qj + inner → wQ (qi, qj) = 0)
    (ci cj : ℕ) (hci : ci + cj + inner ≤ cap) :
    edgeFlow (expectedEdges d e ps qs cap inner)
      (fun ed => if ed.isQ then wQ ed.tail else wP ed.tail) (ci, cj) =
      ((if qs ≤ cj then wP (ci, cj - qs) else 0) - wP (ci, cj)) +
      ((if ps ≤ ci then wQ (ci - ps, cj) else 0) - wQ (ci, cj)) := by
  let w : FlowEdge → ℤ := fun ed => if ed.isQ then wQ ed.tail else wP ed.tail
  have hflat : ∀ (L : List (ℕ × ℕ)) (g : ℕ × ℕ → List FlowEdge),
      edgeFlow (L.flatMap g) w (ci, cj) = (L.map fun x => edgeFlow (g x) w (ci, cj)).sum := by
    intro L g
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
      dsimp [edgeFlow]
      rw [List.map_append, List.sum_append]
  dsimp [expectedEdges]
  rw [hflat]
  have hitem : ∀ v ∈ expectedVertices cap inner,
      edgeFlow
        ((if v.1 + v.2 + inner ≤ d then
            [{ tail := v, head := (v.1, v.2 + qs), isQ := false, isTop := v.1 + v.2 + inner == d }]
          else []) ++
         (if v.1 + v.2 + inner ≤ e then
            [{ tail := v, head := (v.1 + ps, v.2), isQ := true, isTop := v.1 + v.2 + inner == e }]
          else [])) w (ci, cj) =
      ((if (v.1, v.2 + qs) == (ci, cj) then if v.1 + v.2 + inner ≤ d then wP v else 0 else 0) -
       (if v == (ci, cj) then if v.1 + v.2 + inner ≤ d then wP v else 0 else 0)) +
      ((if (v.1 + ps, v.2) == (ci, cj) then if v.1 + v.2 + inner ≤ e then wQ v else 0 else 0) -
       (if v == (ci, cj) then if v.1 + v.2 + inner ≤ e then wQ v else 0 else 0)) := by
    rintro ⟨i, j⟩ _
    dsimp [edgeFlow, w]
    by_cases hd : i + j + inner ≤ d <;> by_cases he : i + j + inner ≤ e <;>
      simp [hd, he]
  rw [list_sum_map_eq_map _ _ _ hitem]
  rw [list_map_add_sum, list_map_sub_sum, list_map_sub_sum]
  have hnd : (expectedVertices cap inner).Nodup := expectedVertices_nodup cap inner
  have hp_head :
      ((expectedVertices cap inner).map fun v =>
        if (v.1, v.2 + qs) == (ci, cj) then if v.1 + v.2 + inner ≤ d then wP v else 0 else 0).sum =
      if qs ≤ cj then wP (ci, cj - qs) else 0 := by
    have hmap : ((expectedVertices cap inner).map fun v =>
        if (v.1, v.2 + qs) == (ci, cj) then if v.1 + v.2 + inner ≤ d then wP v else 0 else 0) =
        ((expectedVertices cap inner).map fun v =>
          if (ci, cj - qs) == v then
            if qs ≤ cj ∧ ci + (cj - qs) + inner ≤ d then wP (ci, cj - qs) else 0
          else 0) := by
      refine List.map_congr_left fun ⟨i, j⟩ _ => ?_
      by_cases hqs_le : qs ≤ cj
      · by_cases h1 : (i, j + qs) = (ci, cj)
        · have hci_eq : i = ci := (Prod.ext_iff.mp h1).1
          have hcj_eq : j + qs = cj := (Prod.ext_iff.mp h1).2
          have hj_eq : j = cj - qs := by omega
          subst hci_eq; subst hj_eq
          simp [hqs_le]
        · have hne : (ci, cj - qs) ≠ (i, j) := fun h => by
            apply h1
            have hi : ci = i := (Prod.ext_iff.mp h).1
            have hj : cj - qs = j := (Prod.ext_iff.mp h).2
            exact Prod.ext hi.symm (by omega)
          simp [beq_false_of_ne h1, beq_false_of_ne hne]
      · have hne1 : (i, j + qs) ≠ (ci, cj) := fun h => hqs_le (by
          have hj : j + qs = cj := (Prod.ext_iff.mp h).2; omega)
        simp [beq_false_of_ne hne1, hqs_le]
    rw [hmap]
    rw [sum_ite_eq_nodup _ hnd (ci, cj - qs) _]
    by_cases hqs_le : qs ≤ cj
    · rw [ite_eq_left hqs_le]
      have hmem : (ci, cj - qs) ∈ expectedVertices cap inner :=
        (mem_expectedVertices_iff cap inner _).mpr (by omega)
      rw [ite_eq_left hmem]
      by_cases hd : ci + (cj - qs) + inner ≤ d
      · simp [hqs_le, hd]
      · simp [hqs_le, hd, hP_supp ci (cj - qs) (by omega)]
    · rw [ite_eq_right hqs_le]
      simp [hqs_le]
  have hp_tail :
      ((expectedVertices cap inner).map fun v =>
        if v == (ci, cj) then if v.1 + v.2 + inner ≤ d then wP v else 0 else 0).sum = wP (ci, cj) := by
    have hmap : ((expectedVertices cap inner).map fun v =>
        if v == (ci, cj) then if v.1 + v.2 + inner ≤ d then wP v else 0 else 0) =
        ((expectedVertices cap inner).map fun v =>
          if (ci, cj) == v then if ci + cj + inner ≤ d then wP (ci, cj) else 0 else 0) := by
      refine List.map_congr_left fun v _ => ?_
      by_cases hv : v = (ci, cj)
      · subst hv; simp
      · simp [beq_false_of_ne hv, beq_false_of_ne (Ne.symm hv)]
    rw [hmap, sum_ite_eq_nodup _ hnd (ci, cj) _]
    have hmem : (ci, cj) ∈ expectedVertices cap inner := (mem_expectedVertices_iff cap inner _).mpr hci
    rw [ite_eq_left hmem]
    split_ifs with hd
    · rfl
    · exact (hP_supp ci cj (by omega)).symm
  have hq_head :
      ((expectedVertices cap inner).map fun v =>
        if (v.1 + ps, v.2) == (ci, cj) then if v.1 + v.2 + inner ≤ e then wQ v else 0 else 0).sum =
      if ps ≤ ci then wQ (ci - ps, cj) else 0 := by
    have hmap : ((expectedVertices cap inner).map fun v =>
        if (v.1 + ps, v.2) == (ci, cj) then if v.1 + v.2 + inner ≤ e then wQ v else 0 else 0) =
        ((expectedVertices cap inner).map fun v =>
          if (ci - ps, cj) == v then
            if ps ≤ ci ∧ (ci - ps) + cj + inner ≤ e then wQ (ci - ps, cj) else 0
          else 0) := by
      refine List.map_congr_left fun ⟨i, j⟩ _ => ?_
      by_cases hps_le : ps ≤ ci
      · by_cases h1 : (i + ps, j) = (ci, cj)
        · have hci_eq : i + ps = ci := (Prod.ext_iff.mp h1).1
          have hcj_eq : j = cj := (Prod.ext_iff.mp h1).2
          have hi_eq : i = ci - ps := by omega
          subst hcj_eq; subst hi_eq
          simp [hps_le]
        · have hne : (ci - ps, cj) ≠ (i, j) := fun h => by
            apply h1
            have hi : ci - ps = i := (Prod.ext_iff.mp h).1
            have hj : cj = j := (Prod.ext_iff.mp h).2
            exact Prod.ext (by omega) hj.symm
          simp [beq_false_of_ne h1, beq_false_of_ne hne]
      · have hne1 : (i + ps, j) ≠ (ci, cj) := fun h => hps_le (by
          have hi : i + ps = ci := (Prod.ext_iff.mp h).1; omega)
        simp [beq_false_of_ne hne1, hps_le]
    rw [hmap, sum_ite_eq_nodup _ hnd (ci - ps, cj) _]
    by_cases hps_le : ps ≤ ci
    · rw [ite_eq_left hps_le]
      have hmem : (ci - ps, cj) ∈ expectedVertices cap inner :=
        (mem_expectedVertices_iff cap inner _).mpr (by omega)
      rw [ite_eq_left hmem]
      by_cases he : (ci - ps) + cj + inner ≤ e
      · simp [hps_le, he]
      · simp [hps_le, he, hQ_supp (ci - ps) cj (by omega)]
    · rw [ite_eq_right hps_le]
      simp [hps_le]
  have hq_tail :
      ((expectedVertices cap inner).map fun v =>
        if v == (ci, cj) then if v.1 + v.2 + inner ≤ e then wQ v else 0 else 0).sum = wQ (ci, cj) := by
    have hmap : ((expectedVertices cap inner).map fun v =>
        if v == (ci, cj) then if v.1 + v.2 + inner ≤ e then wQ v else 0 else 0) =
        ((expectedVertices cap inner).map fun v =>
          if (ci, cj) == v then if ci + cj + inner ≤ e then wQ (ci, cj) else 0 else 0) := by
      refine List.map_congr_left fun v _ => ?_
      by_cases hv : v = (ci, cj)
      · subst hv; simp
      · simp [beq_false_of_ne hv, beq_false_of_ne (Ne.symm hv)]
    rw [hmap, sum_ite_eq_nodup _ hnd (ci, cj) _]
    have hmem : (ci, cj) ∈ expectedVertices cap inner := (mem_expectedVertices_iff cap inner _).mpr hci
    rw [ite_eq_left hmem]
    split_ifs with he
    · rfl
    · exact (hQ_supp ci cj (by omega)).symm
  rw [hp_head, hp_tail, hq_head, hq_tail]

private theorem sum_range_reflect_fn (n : ℕ) (g : ℕ → ℤ) :
    ∑ k ∈ Finset.range (n + 1), g (n - k) = ∑ k ∈ Finset.range (n + 1), g k := by
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro b hb; rw [Finset.mem_range] at hb; exact ⟨n - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

private theorem layer_block_equation (mode : FlowMode)
    {C : Set (List AB)} (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = mode.d) (he : bDeg Q = mode.e)
    (r : ℕ) (hr : 2 ≤ r)
    (pastP pastQ : List RunPoly) (hpLen : pastP.length = r) (hqLen : pastQ.length = r)
    (hp0 : pastP.getD 0 [] = (initPastP mode).getD 0 [])
    (hq0 : pastQ.getD 0 [] = (initPastQ mode).getD 0 [])
    (hp_keys : ∀ a < r, ∀ x ∈ pastP.getD a [], x.1.length = a + 1)
    (hq_keys : ∀ b < r, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1)
    (hp_lt : ∀ a < r - 1, aLayer P a = rpEval (pastP.getD a []))
    (hq_lt : ∀ b < r - 1, aLayer Q b = rpEval (pastQ.getD b []))
    (mid : List ℕ) (hmid : mid.length = r - 1)
    (hp_top : ∀ x, x.length = r → (r = 2 ∨ midOfRuns x = mid.dropLast) →
      (aLayer P (r - 1)).coeff (runsWord x) = rpCoeff (pastP.getD (r - 1) []) x)
    (hq_top : ∀ y, y.length = r → (r = 2 ∨ midOfRuns y = mid.tail) →
      (aLayer Q (r - 1)).coeff (runsWord y) = rpCoeff (pastQ.getD (r - 1) []) y)
    (ci cj : ℕ) :
    let wP : ℕ × ℕ → ℤ := fun (i, j) => P.coeff (runsWord (i :: mid ++ [j]))
    let wQ : ℕ × ℕ → ℤ := fun (i, j) => Q.coeff (runsWord (i :: mid ++ [j]))
    let c : ℕ × ℕ → ℤ := fun (i, j) => (FPS.char C : FPS AB ℤ).coeff (runsWord (i :: mid ++ [j]))
    let f : ℕ × ℕ → ℤ := fun v => pairCoeff (knownForMid pastP pastQ r mid) v
    c (ci, cj) - f (ci, cj) =
      (if mode.isM4 then
        ((if 3 ≤ cj then wP (ci, cj - 3) else 0) - (if 2 ≤ cj then wP (ci, cj - 2) else 0) +
         (if 1 ≤ cj then wP (ci, cj - 1) else 0) - wP (ci, cj)) +
        ((if 2 ≤ ci then wQ (ci - 2, cj) else 0) - wQ (ci, cj))
      else
        let qs := if mode = .branchD then 2 else 1
        let ps := if mode = .branchD then 1 else 2
        ((if qs ≤ cj then wP (ci, cj - qs) else 0) - wP (ci, cj)) +
        ((if ps ≤ ci then wQ (ci - ps, cj) else 0) - wQ (ci, cj))) := by
  let _ := hCfin
  let _ := hd
  let _ := he
  let _ := hpLen
  let _ := hqLen
  dsimp only
  have hchar := congrArg (fun F : FPS AB ℤ => F.coeff (runsWord (ci :: mid ++ [cj])))
    (aLayer_char_eq_rank heq (by omega : 1 ≤ r))
  have ha_w : aCount (runsWord (ci :: mid ++ [cj])) = r := by
    rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]
    omega
  rw [aLayer_coeff, ite_eq_left ha_w] at hchar
  rw [add_coeff, add_coeff] at hchar
  have hkn := rpCoeff_knownRaw_local_eq hPp hQp pastP pastQ r hr mid hmid hp_keys hq_keys
    hp_lt hq_lt hp_top hq_top ci cj
  rw [← hkn] at hchar
  have hP0_eq : aLayer P 0 = rpEval (pastP.getD 0 []) := hp_lt 0 (by omega)
  have hQ0_eq : aLayer Q 0 = rpEval (pastQ.getD 0 []) := hq_lt 0 (by omega)
  rw [hp0] at hP0_eq
  rw [hq0] at hQ0_eq
  have hmid1 : mid.length + 1 = r := by omega
  have haP_w : ∀ i j, (aLayer P r).coeff (runsWord (i :: mid ++ [j])) = P.coeff (runsWord (i :: mid ++ [j])) := by
    intro i j
    rw [aLayer_coeff, ite_eq_left]
    rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]; exact hmid1
  have haQ_w : ∀ i j, (aLayer Q r).coeff (runsWord (i :: mid ++ [j])) = Q.coeff (runsWord (i :: mid ++ [j])) := by
    intro i j
    rw [aLayer_coeff, ite_eq_left]
    rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]; exact hmid1
  have hstep1Q :
      ((FPS.single [AB.b] 1 - 1) * aLayer Q r).coeff (runsWord (ci :: mid ++ [cj])) =
        (if 1 ≤ ci then Q.coeff (runsWord ((ci - 1) :: mid ++ [cj])) else 0) -
        Q.coeff (runsWord (ci :: mid ++ [cj])) := by
    have h1 : (FPS.single [AB.b] (1 : ℤ) - 1) = (FPS.single [AB.b] 1 - 1) * FPS.single (List.replicate 0 AB.b) 1 := by
      simp
    rw [h1, aZero_mul_aLayer_coeff _ _ r (fun u hu => (pure_b_aCount_ne_zero 0 u hu).2) ci mid hmid1 cj]
    simp_rw [single_b_mul_replicate_b_coeff 0]
    have hre : (∑ k ∈ Finset.range (ci + 1),
        (((if k = 1 then (1 : ℤ) else 0) - (if k = 0 then 1 else 0)) *
         Q.coeff (runsWord ((ci - k) :: mid ++ [cj])))) =
        ∑ k ∈ Finset.range (ci + 1),
          Q.coeff (runsWord (k :: mid ++ [cj])) *
          ((if ci - k = 1 then (1 : ℤ) else 0) - (if ci - k = 0 then 1 else 0)) := by
      have hcomm : (∑ k ∈ Finset.range (ci + 1),
          (((if k = 1 then (1 : ℤ) else 0) - (if k = 0 then 1 else 0)) *
           Q.coeff (runsWord ((ci - k) :: mid ++ [cj])))) =
          ∑ k ∈ Finset.range (ci + 1),
            (fun t => Q.coeff (runsWord (t :: mid ++ [cj])) *
              ((if ci - t = 1 then (1 : ℤ) else 0) - (if ci - t = 0 then 1 else 0))) (ci - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        dsimp only
        rw [show ci - (ci - k) = k by omega, mul_comm]
      rw [hcomm, sum_range_reflect_fn ci (fun t =>
        Q.coeff (runsWord (t :: mid ++ [cj])) * ((if ci - t = 1 then (1 : ℤ) else 0) - (if ci - t = 0 then 1 else 0)))]
    rw [hre, step_poly_coeff_one ci]
  have hstep2Q :
      (((1 + FPS.single [AB.b] 1) * (FPS.single [AB.b] 1 - 1)) * aLayer Q r).coeff (runsWord (ci :: mid ++ [cj])) =
        (if 2 ≤ ci then Q.coeff (runsWord ((ci - 2) :: mid ++ [cj])) else 0) -
        Q.coeff (runsWord (ci :: mid ++ [cj])) := by
    have h1 : (1 + FPS.single [AB.b] (1 : ℤ)) * (FPS.single [AB.b] 1 - 1) =
        (FPS.single [AB.b] 1 - 1) * FPS.single (List.replicate 0 AB.b) 1 +
        (FPS.single [AB.b] 1 - 1) * FPS.single (List.replicate 1 AB.b) 1 := by
      simp only [List.replicate_zero, List.replicate_one, FPS.single_nil_one, mul_one]
      rw [add_mul, one_mul, mul_sub, sub_mul, mul_one, one_mul]
    rw [h1]
    have ha0 : ∀ u, aCount u ≠ 0 →
        ((FPS.single [AB.b] (1 : ℤ) - 1) * FPS.single (List.replicate 0 AB.b) 1 +
         (FPS.single [AB.b] 1 - 1) * FPS.single (List.replicate 1 AB.b) 1).coeff u = 0 := by
      intro u hu
      rw [add_coeff, (pure_b_aCount_ne_zero 0 u hu).2, (pure_b_aCount_ne_zero 1 u hu).2, add_zero]
    rw [aZero_mul_aLayer_coeff _ _ r ha0 ci mid hmid1 cj]
    simp_rw [add_coeff, single_b_mul_replicate_b_coeff]
    have hre : (∑ k ∈ Finset.range (ci + 1),
        (((if k = 1 then (1 : ℤ) else 0) - (if k = 0 then 1 else 0) +
          ((if k = 2 then 1 else 0) - (if k = 1 then 1 else 0))) *
         Q.coeff (runsWord ((ci - k) :: mid ++ [cj])))) =
        ∑ k ∈ Finset.range (ci + 1),
          Q.coeff (runsWord (k :: mid ++ [cj])) *
          (((if ci - k = 1 then (1 : ℤ) else 0) - (if ci - k = 0 then 1 else 0)) +
           ((if ci - k = 2 then 1 else 0) - (if ci - k = 1 then 1 else 0))) := by
      have hcomm : (∑ k ∈ Finset.range (ci + 1),
          (((if k = 1 then (1 : ℤ) else 0) - (if k = 0 then 1 else 0) +
            ((if k = 2 then 1 else 0) - (if k = 1 then 1 else 0))) *
           Q.coeff (runsWord ((ci - k) :: mid ++ [cj])))) =
          ∑ k ∈ Finset.range (ci + 1),
            (fun t => Q.coeff (runsWord (t :: mid ++ [cj])) *
              (((if ci - t = 1 then (1 : ℤ) else 0) - (if ci - t = 0 then 1 else 0)) +
               ((if ci - t = 2 then 1 else 0) - (if ci - t = 1 then 1 else 0)))) (ci - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        dsimp only
        rw [show ci - (ci - k) = k by omega, mul_comm]
      rw [hcomm, sum_range_reflect_fn ci (fun t =>
        Q.coeff (runsWord (t :: mid ++ [cj])) *
          (((if ci - t = 1 then (1 : ℤ) else 0) - (if ci - t = 0 then 1 else 0)) +
           ((if ci - t = 2 then 1 else 0) - (if ci - t = 1 then 1 else 0))))]
    rw [hre, step_poly_coeff_two ci]
  have hstep1P :
      (aLayer P r * (FPS.single [AB.b] 1 - 1)).coeff (runsWord (ci :: mid ++ [cj])) =
        (if 1 ≤ cj then P.coeff (runsWord (ci :: mid ++ [cj - 1])) else 0) -
        P.coeff (runsWord (ci :: mid ++ [cj])) := by
    have h1 : (FPS.single [AB.b] (1 : ℤ) - 1) = FPS.single (List.replicate 0 AB.b) 1 * (FPS.single [AB.b] 1 - 1) := by
      simp
    rw [h1, aLayer_mul_aZero_coeff P _ r (fun u hu => (pure_b_aCount_ne_zero 0 u hu).1) ci mid hmid1 cj]
    simp_rw [replicate_b_mul_single_b_coeff 0]
    exact step_poly_coeff_one cj _
  have hstep2P :
      (aLayer P r * ((FPS.single [AB.b] 1 - 1) * (1 + FPS.single [AB.b] 1))).coeff (runsWord (ci :: mid ++ [cj])) =
        (if 2 ≤ cj then P.coeff (runsWord (ci :: mid ++ [cj - 2])) else 0) -
        P.coeff (runsWord (ci :: mid ++ [cj])) := by
    have h1 : (FPS.single [AB.b] (1 : ℤ) - 1) * (1 + FPS.single [AB.b] 1) =
        FPS.single (List.replicate 0 AB.b) 1 * (FPS.single [AB.b] 1 - 1) +
        FPS.single (List.replicate 1 AB.b) 1 * (FPS.single [AB.b] 1 - 1) := by
      simp only [List.replicate_zero, List.replicate_one, FPS.single_nil_one, one_mul]
      rw [mul_add, mul_one, mul_sub, sub_mul, mul_one, one_mul]
    rw [h1]
    have ha0 : ∀ u, aCount u ≠ 0 →
        (FPS.single (List.replicate 0 AB.b) (1 : ℤ) * (FPS.single [AB.b] 1 - 1) +
         FPS.single (List.replicate 1 AB.b) 1 * (FPS.single [AB.b] 1 - 1)).coeff u = 0 := by
      intro u hu
      rw [add_coeff, (pure_b_aCount_ne_zero 0 u hu).1, (pure_b_aCount_ne_zero 1 u hu).1, add_zero]
    rw [aLayer_mul_aZero_coeff P _ r ha0 ci mid hmid1 cj]
    simp_rw [add_coeff, replicate_b_mul_single_b_coeff]
    exact step_poly_coeff_two cj _
  have hstepM4P :
      (aLayer P r * ((FPS.single [AB.b] 1 - 1) * (1 + FPS.single [AB.b, AB.b] 1))).coeff (runsWord (ci :: mid ++ [cj])) =
        (if 3 ≤ cj then P.coeff (runsWord (ci :: mid ++ [cj - 3])) else 0) -
        (if 2 ≤ cj then P.coeff (runsWord (ci :: mid ++ [cj - 2])) else 0) +
        (if 1 ≤ cj then P.coeff (runsWord (ci :: mid ++ [cj - 1])) else 0) -
        P.coeff (runsWord (ci :: mid ++ [cj])) := by
    have h1 : (FPS.single [AB.b] (1 : ℤ) - 1) * (1 + FPS.single [AB.b, AB.b] 1) =
        FPS.single (List.replicate 0 AB.b) 1 * (FPS.single [AB.b] 1 - 1) +
        FPS.single (List.replicate 2 AB.b) 1 * (FPS.single [AB.b] 1 - 1) := by
      simp [List.replicate_succ, mul_add, sub_mul, mul_sub, FPS.single_mul_single]
    rw [h1]
    have ha0 : ∀ u, aCount u ≠ 0 →
        (FPS.single (List.replicate 0 AB.b) (1 : ℤ) * (FPS.single [AB.b] 1 - 1) +
         FPS.single (List.replicate 2 AB.b) 1 * (FPS.single [AB.b] 1 - 1)).coeff u = 0 := by
      intro u hu
      rw [add_coeff, (pure_b_aCount_ne_zero 0 u hu).1, (pure_b_aCount_ne_zero 2 u hu).1, add_zero]
    rw [aLayer_mul_aZero_coeff P _ r ha0 ci mid hmid1 cj]
    simp_rw [add_coeff, replicate_b_mul_single_b_coeff]
    exact step_poly_coeff_m4_q cj _
  cases mode with
  | cap3 =>
    have hP0' : aLayer P 0 = 1 + FPS.single [AB.b] 1 := by
      simpa [initPastP, rpEval, runsWord, List.replicate_succ, FPS.single_nil_one] using hP0_eq
    have hQ0' : aLayer Q 0 = 1 := by
      simpa [initPastQ, rpEval, runsWord, FPS.single_nil_one] using hQ0_eq
    rw [hP0', hQ0', mul_one] at hchar
    rw [hchar, hstep1P, hstep2Q]
    simp only [FlowMode.isM4, Bool.false_eq_true, ↓reduceIte,
      eq_false (by decide : FlowMode.cap3 ≠ FlowMode.branchD)]
    ring
  | branchA =>
    have hP0' : aLayer P 0 = 1 + FPS.single [AB.b] 1 := by
      simpa [initPastP, rpEval, runsWord, List.replicate_succ, FPS.single_nil_one] using hP0_eq
    have hQ0' : aLayer Q 0 = 1 := by
      simpa [initPastQ, rpEval, runsWord, FPS.single_nil_one] using hQ0_eq
    rw [hP0', hQ0', mul_one] at hchar
    rw [hchar, hstep1P, hstep2Q]
    simp only [FlowMode.isM4, Bool.false_eq_true, ↓reduceIte,
      eq_false (by decide : FlowMode.branchA ≠ FlowMode.branchD)]
    ring
  | branchB =>
    have hP0' : aLayer P 0 = 1 + FPS.single [AB.b] 1 := by
      simpa [initPastP, rpEval, runsWord, List.replicate_succ, FPS.single_nil_one] using hP0_eq
    have hQ0' : aLayer Q 0 = 1 := by
      simpa [initPastQ, rpEval, runsWord, FPS.single_nil_one] using hQ0_eq
    rw [hP0', hQ0', mul_one] at hchar
    rw [hchar, hstep1P, hstep2Q]
    simp only [FlowMode.isM4, Bool.false_eq_true, ↓reduceIte,
      eq_false (by decide : FlowMode.branchB ≠ FlowMode.branchD)]
    ring
  | branchD =>
    have hP0' : aLayer P 0 = 1 := by
      simpa [initPastP, rpEval, runsWord, FPS.single_nil_one] using hP0_eq
    have hQ0' : aLayer Q 0 = 1 + FPS.single [AB.b] 1 := by
      simpa [initPastQ, rpEval, runsWord, List.replicate_succ, FPS.single_nil_one] using hQ0_eq
    rw [hP0', hQ0', one_mul] at hchar
    rw [hchar, hstep2P, hstep1Q]
    simp only [FlowMode.isM4, Bool.false_eq_true, ↓reduceIte]
    ring
  | m4 =>
    have hP0' : aLayer P 0 = 1 + FPS.single [AB.b] 1 := by
      simpa [initPastP, rpEval, runsWord, List.replicate_succ, FPS.single_nil_one] using hP0_eq
    have hQ0' : aLayer Q 0 = 1 + FPS.single [AB.b, AB.b] 1 := by
      simpa [initPastQ, rpEval, runsWord, List.replicate_succ, FPS.single_nil_one] using hQ0_eq
    rw [hP0', hQ0'] at hchar
    rw [hchar, hstepM4P, hstep2Q]
    simp only [FlowMode.isM4, ↓reduceIte]
    ring

private theorem runBlockSolver_sound (mode : FlowMode)
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hCap : ∀ w ∈ C, bCount w ≤ mode.cap)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = mode.d) (he : bDeg Q = mode.e)
    (r : ℕ) (hr : 2 ≤ r)
    (pastP pastQ : List RunPoly) (hpLen : pastP.length = r) (hqLen : pastQ.length = r)
    (hp0 : pastP.getD 0 [] = (initPastP mode).getD 0 [])
    (hq0 : pastQ.getD 0 [] = (initPastQ mode).getD 0 [])
    (hp_keys : ∀ a < r, ∀ x ∈ pastP.getD a [], x.1.length = a + 1)
    (hq_keys : ∀ b < r, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1)
    (hp_lt : ∀ a < r - 1, aLayer P a = rpEval (pastP.getD a []))
    (hq_lt : ∀ b < r - 1, aLayer Q b = rpEval (pastQ.getD b []))
    (partialWords : List (List AB)) (hpartC : ∀ w ∈ partialWords, w ∈ C)
    (mid : List ℕ) (hmid_len : mid.length = r - 1) (hmid_sum : mid.sum ≤ mode.cap)
    (hp_top : ∀ x, x.length = r → (r = 2 ∨ midOfRuns x = mid.dropLast) →
      (aLayer P (r - 1)).coeff (runsWord x) = rpCoeff (pastP.getD (r - 1) []) x)
    (hq_top : ∀ y, y.length = r → (r = 2 ∨ midOfRuns y = mid.tail) →
      (aLayer Q (r - 1)).coeff (runsWord y) = rpCoeff (pastQ.getD (r - 1) []) y)
    (knownMid : List ((ℕ × ℕ) × ℤ))
    (hkn_eq : ∀ v, pairCoeff knownMid v = pairCoeff (knownForMid pastP pastQ r mid) v)
    (dis : List ((ℕ × ℕ) × (List ℕ × List ℕ)))
    (hdis : checkDisWitnesses mid partialWords dis = true) :
    let reqRuns := partialWords.filterMap fun w => if aCount w == r then some (wordToRuns w) else none
    ∃ pM qM codeM,
      (pM, qM, codeM) ∈ runBlockSolver mode mid knownMid reqRuns dis ∧
      (∀ x ∈ pM, ∃ i j, x.1 = i :: mid ++ [j]) ∧
      (∀ y ∈ qM, ∃ i j, y.1 = i :: mid ++ [j]) ∧
      (∀ i j, rpCoeff pM (i :: mid ++ [j]) = (aLayer P r).coeff (runsWord (i :: mid ++ [j]))) ∧
      (∀ i j, rpCoeff qM (i :: mid ++ [j]) = (aLayer Q r).coeff (runsWord (i :: mid ++ [j]))) ∧
      (∀ rs ∈ codeM, runsWord rs ∈ C) := by
  let _ := hCap
  intro reqRuns
  let reqMid : List (ℕ × ℕ) := reqRuns.filterMap (extractMidPair mid)
  let disKeys : List (ℕ × ℕ) := dis.map Prod.fst
  let kn := pairNormFast knownMid
  let must : ℕ × ℕ → Bool := fun v => reqMid.elem v
  let may : ℕ × ℕ → Bool := fun v => !(disKeys.elem v)
  let f : ℕ × ℕ → ℤ := fun v => pairCoeff kn v
  let wP : ℕ × ℕ → ℤ := fun (i, j) => P.coeff (runsWord (i :: mid ++ [j]))
  let wQ : ℕ × ℕ → ℤ := fun (i, j) => Q.coeff (runsWord (i :: mid ++ [j]))
  let c : ℕ × ℕ → ℤ := fun (i, j) => (FPS.char C : FPS AB ℤ).coeff (runsWord (i :: mid ++ [j]))
  have hf_eq : ∀ v, f v = pairCoeff (knownForMid pastP pastQ r mid) v := fun v => by
    dsimp [f, kn]; rw [pairCoeff_pairNormFast, hkn_eq]
  have hc01_all : ∀ v, c v = 0 ∨ c v = 1 := fun (i, j) => by
    dsimp [c]
    by_cases hw : runsWord (i :: mid ++ [j]) ∈ C
    · right; exact FPS.char_coeff_mem hw
    · left; exact FPS.char_coeff_not_mem hw
  have hmust_all : ∀ v, must v = true → c v = 1 := fun v hm => by
    have hv_mem : v ∈ reqMid := by simpa [must] using hm
    simp only [reqMid, reqRuns, List.mem_filterMap] at hv_mem
    rcases hv_mem with ⟨rs, ⟨w, hw_part, hwa⟩, hrs⟩
    split_ifs at hwa with hac
    injection hwa with hrs_eq
    rw [← hrs_eq] at hrs
    have hrs' := extractMidPair_eq_some.mp hrs
    have hw_runs : w = runsWord (v.1 :: mid ++ [v.2]) := by
      rw [← runsWord_wordToRuns w, hrs']
    have hwc : runsWord (v.1 :: mid ++ [v.2]) ∈ C := hw_runs ▸ hpartC w hw_part
    exact FPS.char_coeff_mem hwc
  have hmay_all : ∀ v, may v = false → c v = 0 := fun v hm => by
    have hv_dis : v ∈ disKeys := by simpa [may] using hm
    simp only [disKeys, List.mem_map] at hv_dis
    rcases hv_dis with ⟨⟨u, ⟨xs, ys⟩⟩, hwit, hu⟩
    dsimp only at hu
    have hfail : verifyUDFail (runsWord (v.1 :: mid ++ [v.2]) :: partialWords) xs ys = true := by
      simpa [hu] using List.all_eq_true.mp hdis (u, (xs, ys)) hwit
    have hncode : ¬IsCode {w | w ∈ runsWord (v.1 :: mid ++ [v.2]) :: partialWords} :=
      not_isCode_of_verifyUDFail hfail
    have hnotC : runsWord (v.1 :: mid ++ [v.2]) ∉ C := by
      intro hmemC
      apply hncode
      refine isCode_subset_here hC.isCode fun w hw => ?_
      rcases List.mem_cons.mp hw with rfl | hwp
      · exact hmemC
      · exact hpartC w hwp
    exact FPS.char_coeff_not_mem hnotC
  have hP_supp : ∀ pi pj, mode.d < pi + pj + mid.sum → wP (pi, pj) = 0 := fun pi pj hlt => by
    dsimp [wP]
    refine coeff_eq_zero_of_bDeg_lt hPp ?_
    rw [bCount_runsWord, hd]; simp only [List.sum_cons, List.sum_append]; omega
  have hQ_supp : ∀ qi qj, mode.e < qi + qj + mid.sum → wQ (qi, qj) = 0 := fun qi qj hlt => by
    dsimp [wQ]
    refine coeff_eq_zero_of_bDeg_lt hQp ?_
    rw [bCount_runsWord, he]; simp only [List.sum_cons, List.sum_append]; omega
  have htop_pair := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
  have htopP : ∀ pi pj, pi + pj + mid.sum = mode.d → wP (pi, pj) = 0 ∨ wP (pi, pj) = 1 := fun pi pj heq_b => by
    have h1 := htop_pair.1 (runsWord (pi :: mid ++ [pj]))
    rw [bLayer_coeff, bCount_runsWord, hd, List.sum_append, List.sum_cons, List.sum_singleton,
      show pi + mid.sum + pj = pi + pj + mid.sum by omega, ite_eq_left heq_b] at h1
    exact h1
  have htopQ : ∀ qi qj, qi + qj + mid.sum = mode.e → wQ (qi, qj) = 0 ∨ wQ (qi, qj) = 1 := fun qi qj heq_b => by
    have h1 := htop_pair.2 (runsWord (qi :: mid ++ [qj]))
    rw [bLayer_coeff, bCount_runsWord, he, List.sum_append, List.sum_cons, List.sum_singleton,
      show qi + mid.sum + qj = qi + qj + mid.sum by omega, ite_eq_left heq_b] at h1
    exact h1
  have haP_eq : ∀ i j, (aLayer P r).coeff (runsWord (i :: mid ++ [j])) = wP (i, j) := fun i j => by
    rw [aLayer_coeff, ite_eq_left]
    rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]; omega
  have haQ_eq : ∀ i j, (aLayer Q r).coeff (runsWord (i :: mid ++ [j])) = wQ (i, j) := fun i j => by
    rw [aLayer_coeff, ite_eq_left]
    rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]; omega
  have hblock := fun ci cj => layer_block_equation mode hCfin hPp hQp heq hd he r hr pastP pastQ hpLen hqLen
    hp0 hq0 hp_keys hq_keys hp_lt hq_lt mid hmid_len hp_top hq_top ci cj
  by_cases hm4 : mode.isM4 = true
  · obtain rfl : mode = .m4 := by cases mode with | m4 => rfl | _ => cases hm4
    have hEq_m4 : ∀ ci cj, ci + cj + mid.sum ≤ 4 →
        c (ci, cj) =
          ((((f (ci, cj) + if 3 ≤ cj then wP (ci, cj - 3) else 0) -
              if 2 ≤ cj then wP (ci, cj - 2) else 0) +
             if 1 ≤ cj then wP (ci, cj - 1) else 0) - wP (ci, cj) +
           if 2 ≤ ci then wQ (ci - 2, cj) else 0) - wQ (ci, cj) := by
      intro ci cj _
      have hb := hblock ci cj
      dsimp only at hb
      rw [ite_eq_left hm4] at hb
      rw [hf_eq (ci, cj)]
      change c (ci, cj) - pairCoeff (knownForMid pastP pastQ r mid) (ci, cj) = _ at hb
      rw [sub_eq_iff_eq_add.mp hb]; ring
    obtain ⟨pL, qL, visited, hmem, hvis_iff, hpL_eq, hqL_eq, hpL_keys, hqL_keys, hvis_verts⟩ :=
      solveBlockM4_sound mid.sum must may f wP wQ c hEq_m4 hP_supp hQ_supp
        (fun ci cj _ => hc01_all (ci, cj))
        (fun ci cj _ h => hmust_all (ci, cj) h)
        (fun ci cj _ h => hmay_all (ci, cj) h)
        htopP htopQ
    let pM := pL.reverse.map fun (v, val) => (v.1 :: mid ++ [v.2], val)
    let qM := qL.reverse.map fun (v, val) => (v.1 :: mid ++ [v.2], val)
    let codeM := visited.map fun v => v.1 :: mid ++ [v.2]
    refine ⟨pM, qM, codeM, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [runBlockSolver]
      rw [ite_eq_right (by simp [FlowMode.isM4]), ite_eq_left (by simp [FlowMode.isM4]), List.mem_map]
      exact ⟨(pL, qL, visited), hmem, rfl⟩
    · intro x hx
      simp only [pM, List.mem_map] at hx
      rcases hx with ⟨⟨⟨i, j⟩, _⟩, _, rfl⟩
      exact ⟨i, j, rfl⟩
    · intro y hy
      simp only [qM, List.mem_map] at hy
      rcases hy with ⟨⟨⟨i, j⟩, _⟩, _, rfl⟩
      exact ⟨i, j, rfl⟩
    · intro i j
      have hex_mid : extractMidPair mid (i :: mid ++ [j]) = some (i, j) := extractMidPair_eq_some.mpr rfl
      rw [haP_eq, rpCoeff_map_mid, hex_mid]
      dsimp only
      rw [pairCoeff_reverse]
      by_cases hij : i + j + mid.sum ≤ 1
      · exact hpL_eq (i, j) ((mem_expectedVertices_iff 1 mid.sum _).mpr hij)
      · have hzero_p : pairCoeff pL (i, j) = 0 := by
          have hno : ∀ x ∈ pL, x.1 ≠ (i, j) := fun x hx h => by
            have := (mem_expectedVertices_iff 1 mid.sum _).mp (hpL_keys x hx)
            rw [h] at this; exact hij this
          exact pairCoeff_eq_zero_of_forall_ne _ (i, j) hno
        rw [hzero_p, hP_supp i j (by simpa [FlowMode.d] using hij)]
    · intro i j
      have hex_mid : extractMidPair mid (i :: mid ++ [j]) = some (i, j) := extractMidPair_eq_some.mpr rfl
      rw [haQ_eq, rpCoeff_map_mid, hex_mid]
      dsimp only
      rw [pairCoeff_reverse]
      by_cases hij : i + j + mid.sum ≤ 2
      · exact hqL_eq (i, j) ((mem_expectedVertices_iff 2 mid.sum _).mpr hij)
      · have hzero_q : pairCoeff qL (i, j) = 0 := by
          have hno : ∀ x ∈ qL, x.1 ≠ (i, j) := fun x hx h => by
            have := (mem_expectedVertices_iff 2 mid.sum _).mp (hqL_keys x hx)
            rw [h] at this; exact hij this
          exact pairCoeff_eq_zero_of_forall_ne _ (i, j) hno
        rw [hzero_q, hQ_supp i j (by simpa [FlowMode.e] using hij)]
    · intro rs hrs
      simp only [codeM, List.mem_map] at hrs
      rcases hrs with ⟨v, hv, rfl⟩
      have hc1 : c v = 1 := (hvis_iff v (hvis_verts v hv)).mp hv
      by_contra hnotC
      have hc0 : c v = 0 := FPS.char_coeff_not_mem hnotC
      omega
  · have hm4f : mode.isM4 = false := Bool.eq_false_iff.mpr hm4
    let ps := if mode = .branchD then 1 else 2
    let qs := if mode = .branchD then 2 else 1
    let bg := mode.bgs.getD mid.sum default
    have hps_pos : 0 < ps := by cases mode <;> simp [ps]
    have hqs_pos : 0 < qs := by cases mode <;> simp [qs]
    have hvalid : validBlockGraph mode.d mode.e ps qs mode.cap mid.sum bg = true := by
      cases mode with
      | cap3 =>
        have hlt : mid.sum ∈ List.range 4 := List.mem_range.mpr (by simp [FlowMode.cap] at hmid_sum; omega)
        exact List.all_eq_true.mp bgCap3_valid mid.sum hlt
      | branchA =>
        have hlt : mid.sum ∈ List.range 5 := List.mem_range.mpr (by simp [FlowMode.cap] at hmid_sum; omega)
        exact List.all_eq_true.mp bg21_valid mid.sum hlt
      | branchB =>
        have hlt : mid.sum ∈ List.range 5 := List.mem_range.mpr (by simp [FlowMode.cap] at hmid_sum; omega)
        exact List.all_eq_true.mp bg21_valid mid.sum hlt
      | branchD =>
        have hlt : mid.sum ∈ List.range 5 := List.mem_range.mpr (by simp [FlowMode.cap] at hmid_sum; omega)
        exact List.all_eq_true.mp bg12_valid mid.sum hlt
      | m4 => cases hm4f
    have hvalid' := hvalid
    simp only [validBlockGraph, Bool.and_eq_true, beq_iff_eq] at hvalid'
    have hverts : bg.vertices = expectedVertices mode.cap mid.sum := hvalid'.1.1.1.1.1.1.1.1.1.1
    have hedges : bg.edges = expectedEdges mode.d mode.e ps qs mode.cap mid.sum :=
      hvalid'.1.1.1.1.1.1.1.1.1.2
    have hEq_m2 : ∀ v ∈ bg.vertices, c v - f v =
        edgeFlow bg.edges (fun ed => if ed.isQ then wQ ed.tail else wP ed.tail) v := by
      rintro ⟨ci, cj⟩ hv
      rw [hverts, mem_expectedVertices_iff] at hv
      rw [hedges, edgeFlow_expectedEdges hps_pos hqs_pos wP wQ hP_supp hQ_supp ci cj hv]
      have hb := hblock ci cj
      dsimp only at hb
      simp only [hm4f, Bool.false_eq_true, ↓reduceIte] at hb
      rw [hf_eq (ci, cj)]
      exact hb
    have htop_m2 : ∀ ed ∈ bg.edges, ed.isTop = true →
        (if ed.isQ then wQ ed.tail else wP ed.tail) = 0 ∨
        (if ed.isQ then wQ ed.tail else wP ed.tail) = 1 := by
      intro ed hed htop
      rw [hedges] at hed
      dsimp [expectedEdges] at hed
      rw [List.mem_flatMap] at hed
      rcases hed with ⟨⟨i, j⟩, _, hed_mem⟩
      rw [List.mem_append] at hed_mem
      rcases hed_mem with hed_p | hed_q
      · split_ifs at hed_p with hd'
        · simp only [List.mem_singleton] at hed_p; subst hed_p
          exact htopP i j (eq_of_beq htop)
        · simp at hed_p
      · split_ifs at hed_q with he'
        · simp only [List.mem_singleton] at hed_q; subst hed_q
          exact htopQ i j (eq_of_beq htop)
        · simp at hed_q
    obtain ⟨pL, qL, visited, hmem, hvis_iff, hpL_eq, hqL_eq, hpL_no, hqL_no, hpL_keys, hqL_keys, hvis_verts⟩ :=
      solveBlockM2_sound hps_pos hqs_pos hvalid must may f wP wQ c hEq_m2
        (fun v _ => hc01_all v) (fun v _ h => hmust_all v h) (fun v _ h => hmay_all v h) htop_m2
    have hpart_imp : partImpossible bg must may f = false := by
      by_contra htrue
      have htrue' : partImpossible bg must may f = true := Bool.eq_true_of_not_eq_false htrue
      rw [partChoices_eq_none_of_partImpossible bg must may f htrue'] at hmem
      simp at hmem
    let pM := pL.reverse.map fun (v, val) => (v.1 :: mid ++ [v.2], val)
    let qM := qL.reverse.map fun (v, val) => (v.1 :: mid ++ [v.2], val)
    let visSorted := bg.vertices.filter (visited.elem ·)
    let codeM := visSorted.map fun v => v.1 :: mid ++ [v.2]
    refine ⟨pM, qM, codeM, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (pM, qM, codeM) ∈
          if !mode.isM4 && partImpossible bg must may f then []
          else
            (if mode.isM4 then solveBlockM4 mid.sum must may f else solveBlockM2 bg must may f).map
              fun (pL, qL, vis) =>
                (pL.reverse.map fun (v, val) => (v.1 :: mid ++ [v.2], val),
                 qL.reverse.map fun (v, val) => (v.1 :: mid ++ [v.2], val),
                 (if mode.isM4 then vis else bg.vertices.filter (vis.elem ·)).map fun v =>
                   v.1 :: mid ++ [v.2])
      simp only [hm4f, hpart_imp, Bool.false_eq_true, Bool.not_false,
        Bool.and_false, ↓reduceIte, List.mem_map]
      exact ⟨(pL, qL, visited), hmem, rfl⟩
    · intro x hx
      simp only [pM, List.mem_map] at hx
      rcases hx with ⟨⟨⟨i, j⟩, _⟩, _, rfl⟩
      exact ⟨i, j, rfl⟩
    · intro y hy
      simp only [qM, List.mem_map] at hy
      rcases hy with ⟨⟨⟨i, j⟩, _⟩, _, rfl⟩
      exact ⟨i, j, rfl⟩
    · intro i j
      have hex_mid : extractMidPair mid (i :: mid ++ [j]) = some (i, j) := extractMidPair_eq_some.mpr rfl
      rw [haP_eq, rpCoeff_map_mid, hex_mid]
      dsimp only
      rw [pairCoeff_reverse]
      by_cases hex : ∃ ed ∈ bg.edges, ed.isQ = false ∧ ed.tail = (i, j)
      · rcases hex with ⟨ed, hed, hq, htail⟩
        rw [← htail]
        exact hpL_eq ed hed hq
      · rw [hpL_no (i, j) hex]
        by_cases hle : i + j + mid.sum ≤ mode.d
        · exfalso; apply hex
          have hmem_v : (i, j) ∈ expectedVertices mode.cap mid.sum :=
            (mem_expectedVertices_iff mode.cap mid.sum _).mpr (by cases mode <;> simp [FlowMode.d, FlowMode.cap] at hle ⊢ <;> omega)
          refine ⟨{ tail := (i, j), head := (i, j + qs), isQ := false, isTop := i + j + mid.sum == mode.d }, ?_, rfl, rfl⟩
          rw [hedges]; dsimp [expectedEdges]
          refine List.mem_flatMap.mpr ⟨(i, j), hmem_v, List.mem_append.mpr (Or.inl ?_)⟩
          rw [ite_eq_left hle]; exact List.mem_singleton_self _
        · exact (hP_supp i j (by cases mode <;> simp [FlowMode.d] at hle ⊢ <;> omega)).symm
    · intro i j
      have hex_mid : extractMidPair mid (i :: mid ++ [j]) = some (i, j) := extractMidPair_eq_some.mpr rfl
      rw [haQ_eq, rpCoeff_map_mid, hex_mid]
      dsimp only
      rw [pairCoeff_reverse]
      by_cases hex : ∃ ed ∈ bg.edges, ed.isQ = true ∧ ed.tail = (i, j)
      · rcases hex with ⟨ed, hed, hq, htail⟩
        rw [← htail]
        exact hqL_eq ed hed hq
      · rw [hqL_no (i, j) hex]
        by_cases hle : i + j + mid.sum ≤ mode.e
        · exfalso; apply hex
          have hmem_v : (i, j) ∈ expectedVertices mode.cap mid.sum :=
            (mem_expectedVertices_iff mode.cap mid.sum _).mpr (by cases mode <;> simp [FlowMode.e, FlowMode.cap] at hle ⊢ <;> omega)
          refine ⟨{ tail := (i, j), head := (i + ps, j), isQ := true, isTop := i + j + mid.sum == mode.e }, ?_, rfl, rfl⟩
          rw [hedges]; dsimp [expectedEdges]
          refine List.mem_flatMap.mpr ⟨(i, j), hmem_v, List.mem_append.mpr (Or.inr ?_)⟩
          rw [ite_eq_left hle]; exact List.mem_singleton_self _
        · exact (hQ_supp i j (by cases mode <;> simp [FlowMode.e] at hle ⊢ <;> omega)).symm
    · intro rs hrs
      simp only [codeM, visSorted, List.mem_map, List.mem_filter, List.elem_eq_mem,
        decide_eq_true_eq] at hrs
      rcases hrs with ⟨v, ⟨hv_verts, hv_vis⟩, rfl⟩
      have hc1 : c v = 1 := (hvis_iff v hv_verts).mp hv_vis
      by_contra hnotC
      have hc0 : c v = 0 := FPS.char_coeff_not_mem hnotC
      omega

private theorem checkKillPart_local_sound (mode : FlowMode)
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hCap : ∀ w ∈ C, bCount w ≤ mode.cap)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = mode.d) (he : bDeg Q = mode.e)
    (r : ℕ) (hr : 2 ≤ r)
    (pastP pastQ : List RunPoly) (hpLen : pastP.length = r) (hqLen : pastQ.length = r)
    (hp0 : pastP.getD 0 [] = (initPastP mode).getD 0 [])
    (hq0 : pastQ.getD 0 [] = (initPastQ mode).getD 0 [])
    (hp_keys : ∀ a < r, ∀ x ∈ pastP.getD a [], x.1.length = a + 1)
    (hq_keys : ∀ b < r, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1)
    (hp_lt : ∀ a < r - 1, aLayer P a = rpEval (pastP.getD a []))
    (hq_lt : ∀ b < r - 1, aLayer Q b = rpEval (pastQ.getD b []))
    (partialWords : List (List AB)) (hpartC : ∀ w ∈ partialWords, w ∈ C)
    (mid : List ℕ) (partIdx : ℕ) (dis : List ((ℕ × ℕ) × (List ℕ × List ℕ)))
    (hp_top : ∀ x, x.length = r → (r = 2 ∨ midOfRuns x = mid.dropLast) →
      (aLayer P (r - 1)).coeff (runsWord x) = rpCoeff (pastP.getD (r - 1) []) x)
    (hq_top : ∀ y, y.length = r → (r = 2 ∨ midOfRuns y = mid.tail) →
      (aLayer Q (r - 1)).coeff (runsWord y) = rpCoeff (pastQ.getD (r - 1) []) y)
    (hkp : checkKillPart mode r pastP pastQ partialWords mid partIdx dis = true) :
    False := by
  dsimp [checkKillPart] at hkp
  obtain ⟨hkpL, hkpR⟩ := Bool.and_eq_true_iff.mp hkp
  obtain ⟨hkpLL, hmid_sum_b⟩ := Bool.and_eq_true_iff.mp hkpL
  obtain ⟨hm4n, hmid_len_b⟩ := Bool.and_eq_true_iff.mp hkpLL
  obtain ⟨hkpRL, hfail⟩ := Bool.and_eq_true_iff.mp hkpR
  obtain ⟨hpidx_b, hdis⟩ := Bool.and_eq_true_iff.mp hkpRL
  have hm4f : mode.isM4 = false := by simpa using hm4n
  have hmid_len : mid.length = r - 1 := beq_iff_eq.mp hmid_len_b
  have hmid_sum : mid.sum ≤ mode.cap := decide_eq_true_eq.mp hmid_sum_b
  have hpidx : partIdx < (mode.bgs.getD mid.sum default).parts.length := decide_eq_true_eq.mp hpidx_b
  let knownMid := knownForMid pastP pastQ r mid
  obtain ⟨pM, qM, codeM, hmem, _⟩ :=
    runBlockSolver_sound mode hC hCfin hCap hPp hQp hP0 hQ0 heq hd he r hr
      pastP pastQ hpLen hqLen hp0 hq0 hp_keys hq_keys hp_lt hq_lt
      partialWords hpartC mid hmid_len hmid_sum hp_top hq_top knownMid (fun _ => rfl) dis hdis
  dsimp [runBlockSolver] at hmem
  simp only [hm4f, Bool.not_false, Bool.true_and] at hmem
  have himp : partImpossible (mode.bgs.getD mid.sum default)
      (fun v => ((partialWords.filterMap fun w => if aCount w == r then some (wordToRuns w) else none).filterMap
        (extractMidPair mid)).elem v)
      (fun v => !((dis.map Prod.fst).elem v))
      (fun v => pairCoeff (pairNormFast knownMid) v) = true := by
    rw [partImpossible, List.any_eq_true]
    refine ⟨(mode.bgs.getD mid.sum default).parts.getD partIdx [], ?_, hfail⟩
    have hparts : ∀ (ps : List (List (ℕ × ℕ))) (hps : partIdx < ps.length),
        ps.getD partIdx [] = ps[partIdx]'hps := by
      intro ps hps
      simp [List.getD, List.getElem?_eq_getElem hps]
    rw [hparts _ hpidx]; exact List.getElem_mem hpidx
  rw [ite_eq_left himp] at hmem
  simp at hmem

private theorem mem_listProduct_filter_singleton_nil
    (optsList : List (List (RunPoly × RunPoly × List (List ℕ))))
    (pick : List (RunPoly × RunPoly × List (List ℕ)))
    (hp : pick.length = optsList.length)
    (hmem : ∀ k (hk : k < optsList.length), pick[k]'(hp ▸ hk) ∈ optsList[k]) :
    ∃ choices ∈ listProduct (optsList.filter fun opts =>
        match opts with | [([], [], [])] => false | _ => true),
      choices.flatMap (·.1) = pick.flatMap (·.1) ∧
      choices.flatMap (·.2.1) = pick.flatMap (·.2.1) ∧
      choices.flatMap (·.2.2) = pick.flatMap (·.2.2) := by
  induction optsList generalizing pick with
  | nil =>
    cases pick with
    | nil => exact ⟨[], by simp [listProduct], rfl, rfl, rfl⟩
    | cons _ _ => simp at hp
  | cons opts rest ih =>
    cases pick with
    | nil => simp at hp
    | cons x xs =>
      have hp' : xs.length = rest.length := by simp at hp; exact hp
      have hmem' : ∀ k (hk : k < rest.length), xs[k]'(hp' ▸ hk) ∈ rest[k] := fun k hk =>
        hmem (k + 1) (Nat.succ_lt_succ hk)
      obtain ⟨choicesRest, hch_mem, h1, h2, h3⟩ := ih xs hp' hmem'
      have hx_mem : x ∈ opts := hmem 0 (Nat.zero_lt_succ rest.length)
      rw [List.filter_cons]
      split_ifs with hskip
      · refine ⟨x :: choicesRest, ?_, by simp [h1], by simp [h2], by simp [h3]⟩
        simp only [listProduct, List.mem_flatMap, List.mem_map]
        exact ⟨x, hx_mem, choicesRest, hch_mem, rfl⟩
      · have hnil : opts = [([], [], [])] := by
          cases opts with
          | nil => exact absurd (by rfl) hskip
          | cons a as =>
            rcases a with ⟨a1, a21, a22⟩
            cases a1 with
            | cons _ _ => exact absurd (by rfl) hskip
            | nil => cases a21 with
              | cons _ _ => exact absurd (by rfl) hskip
              | nil => cases a22 with
                | cons _ _ => exact absurd (by rfl) hskip
                | nil => cases as with
                  | nil => rfl
                  | cons _ _ => exact absurd (by rfl) hskip
        subst hnil
        have hx0 : x = ([], [], []) := by simpa using hx_mem
        subst hx0
        refine ⟨choicesRest, hch_mem, by simp [h1], by simp [h2], by simp [h3]⟩

private theorem pTops_forcedWords_in_C (mode : FlowMode)
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = mode.d) (he : bDeg Q = mode.e)
    (pTops qTops : List (List ℕ))
    (hpTops : ∀ rs ∈ pTops, rs ≠ [] ∧ rs.sum = mode.d ∧ P.coeff (runsWord rs) ≠ 0)
    (hqTops : ∀ rs ∈ qTops, rs ≠ [] ∧ rs.sum = mode.e ∧ Q.coeff (runsWord rs) ≠ 0) :
    ∀ rs₁ ∈ pTops, ∀ rs₂ ∈ qTops, runsWord (mergeRuns 1 rs₁ rs₂) ∈ C := by
  intro rs₁ hrs₁ rs₂ hrs₂
  obtain ⟨hne1, hsum1, hnz1⟩ := hpTops rs₁ hrs₁
  obtain ⟨hne2, hsum2, hnz2⟩ := hqTops rs₂ hrs₂
  have htop := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
  have hb1 : bCount (runsWord rs₁) = mode.d := by rw [bCount_runsWord, hsum1]
  have hb2 : bCount (runsWord rs₂) = mode.e := by rw [bCount_runsWord, hsum2]
  have hP1 : P.coeff (runsWord rs₁) = 1 := by
    have h := htop.1 (runsWord rs₁)
    rw [bLayer_coeff, ite_eq_left (by omega)] at h
    rcases h with h0 | h1
    · exact absurd h0 hnz1
    · exact h1
  have hQ1 : Q.coeff (runsWord rs₂) = 1 := by
    have h := htop.2 (runsWord rs₂)
    rw [bLayer_coeff, ite_eq_left (by omega)] at h
    rcases h with h0 | h1
    · exact absurd h0 hnz2
    · exact h1
  have hmul := bLayer_top_single_b_mul_coeff P Q mode.d mode.e hb1 hb2
  rw [hP1, hQ1, mul_one, ← hd, ← he] at hmul
  have htop_eq := (bLayer_top_eq hCfin hPp hQp heq).1
  have hcb : (bLayer (FPS.char C : FPS AB ℤ) (bDeg P + bDeg Q + 1)).coeff
      (runsWord rs₁ ++ [AB.b] ++ runsWord rs₂) = 1 := by
    rw [htop_eq]; exact hmul
  have hb_all : bCount (runsWord rs₁ ++ [AB.b] ++ runsWord rs₂) = bDeg P + bDeg Q + 1 := by
    simp only [bCount_append, bCount_singleton_b, hb1, hb2, hd, he]; omega
  rw [bLayer_coeff, ite_eq_left hb_all] at hcb
  rw [← runsWord_mergeRuns_one rs₁ rs₂ hne1 hne2]
  by_contra hnotC
  have h0 : (FPS.char C : FPS AB ℤ).coeff (runsWord rs₁ ++ [AB.b] ++ runsWord rs₂) = 0 :=
    FPS.char_coeff_not_mem hnotC
  omega

private theorem rpCoeff_eq_zero_of_ne_mid (L : RunPoly) (m₀ m : List ℕ)
    (hkeys : ∀ x ∈ L, ∃ i' j', x.1 = i' :: m₀ ++ [j']) (hne : m₀ ≠ m) (i j : ℕ) :
    rpCoeff L (i :: m ++ [j]) = 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [rpCoeff_cons, ih (fun z hz => hkeys z (List.mem_cons_of_mem _ hz))]
    obtain ⟨i', j', hxi⟩ := hkeys x List.mem_cons_self
    have hne_rs : x.1 ≠ i :: m ++ [j] := fun heq => by
      apply hne
      have := congrArg midOfRuns heq
      rwa [hxi, midOfRuns_cons_mid_snoc, midOfRuns_cons_mid_snoc] at this
    simp only [List.cons_append] at hne_rs ⊢
    simp [hne_rs]

private theorem rpCoeff_flatMap_not_mem_mid {α : Type*} (L : List α)
    (getPoly : α → RunPoly) (getMid : α → List ℕ)
    (hkeys : ∀ a ∈ L, ∀ x ∈ getPoly a, ∃ i j, x.1 = i :: getMid a ++ [j])
    {mid : List ℕ} (hnot : mid ∉ L.map getMid) (i j : ℕ) :
    rpCoeff (L.flatMap getPoly) (i :: mid ++ [j]) = 0 := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, rpCoeff_append]
    have hnot1 : getMid a ≠ mid := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot2 : mid ∉ as.map getMid := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [rpCoeff_eq_zero_of_ne_mid (getPoly a) (getMid a) mid
      (hkeys a List.mem_cons_self) hnot1 i j, zero_add]
    exact ih (fun b hb => hkeys b (List.mem_cons_of_mem _ hb)) hnot2

private theorem rpCoeff_flatMap_mid_dist {α : Type*} (L : List α)
    (getPoly : α → RunPoly) (getMid : α → List ℕ)
    (hkeys : ∀ a ∈ L, ∀ x ∈ getPoly a, ∃ i j, x.1 = i :: getMid a ++ [j])
    (a₀ : α) (ha₀ : a₀ ∈ L) (hnd : (L.map getMid).Nodup) (i j : ℕ) :
    rpCoeff (L.flatMap getPoly) (i :: getMid a₀ ++ [j]) =
      rpCoeff (getPoly a₀) (i :: getMid a₀ ++ [j]) := by
  induction L with
  | nil => simp at ha₀
  | cons a as ih =>
    rw [List.flatMap_cons, rpCoeff_append]
    rw [List.map_cons, List.nodup_cons] at hnd
    have has_keys : ∀ b ∈ as, ∀ x ∈ getPoly b, ∃ i' j', x.1 = i' :: getMid b ++ [j'] :=
      fun b hb => hkeys b (List.mem_cons_of_mem _ hb)
    rcases List.mem_cons.mp ha₀ with rfl | ha_as
    · have hrest : rpCoeff (as.flatMap getPoly) (i :: getMid a₀ ++ [j]) = 0 :=
        rpCoeff_flatMap_not_mem_mid as getPoly getMid has_keys hnd.1 i j
      rw [hrest, add_zero]
    · have ha_ne : getMid a ≠ getMid a₀ := fun h =>
        hnd.1 (h ▸ List.mem_map.mpr ⟨a₀, ha_as, rfl⟩)
      rw [rpCoeff_eq_zero_of_ne_mid (getPoly a) (getMid a) (getMid a₀)
        (hkeys a List.mem_cons_self) ha_ne i j, zero_add]
      exact ih has_keys ha_as hnd.2

private def childActionSize : ChildAction → ℕ
  | .step t => 1 + flowTreeSize t
  | _ => 1
where
  flowTreeSize : FlowTree → ℕ
    | .branch _ cs => 1 + (cs.map childActionSize).sum
    | _ => 1

private theorem flowTreeSize_step_lt (activeInfo : List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))))
    (cs : List ChildAction) {sub : FlowTree} (hmem : ChildAction.step sub ∈ cs) :
    childActionSize.flowTreeSize sub < childActionSize.flowTreeSize (.branch activeInfo cs) := by
  have hle : ∀ (L : List ChildAction) (c : ChildAction), c ∈ L → childActionSize c ≤ (L.map childActionSize).sum := by
    intro L c hc
    induction L with
    | nil => simp at hc
    | cons a as ih =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp
      · have := ih hc'; simp; omega
  have h := hle cs (.step sub) hmem
  unfold childActionSize at h
  conv_rhs => unfold childActionSize.flowTreeSize
  omega

private theorem childActionSize_lt_branch
    (activeInfo : List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))))
    (cs : List ChildAction) {c : ChildAction} (hc : c ∈ cs) :
    childActionSize c < childActionSize.flowTreeSize (.branch activeInfo cs) := by
  have hle : ∀ (L : List ChildAction) (x : ChildAction), x ∈ L → childActionSize x ≤ (L.map childActionSize).sum := by
    intro L x hx
    induction L with
    | nil => simp at hx
    | cons a as ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · have := ih hx'; simp; omega
  have h := hle cs c hc
  conv_rhs => unfold childActionSize.flowTreeSize
  omega

private theorem list_exists_paired {α β : Type _} (L : List α) (P : α → β → Prop)
    (h : ∀ a ∈ L, ∃ b, P a b) :
    ∃ paired : List (α × β), paired.map Prod.fst = L ∧ ∀ ab ∈ paired, P ab.1 ab.2 := by
  induction L with
  | nil => exact ⟨[], rfl, fun _ hc => by simp at hc⟩
  | cons a as ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨ps, hps_fst, hps_P⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨(a, b) :: ps, by simp [hps_fst], fun ab hab => ?_⟩
    rcases List.mem_cons.mp hab with rfl | hab'
    · exact hb
    · exact hps_P ab hab'

private theorem flowMode_d_pos (mode : FlowMode) : 1 ≤ mode.d := by cases mode <;> decide

private theorem flowMode_e_pos (mode : FlowMode) : 1 ≤ mode.e := by cases mode <;> decide

private theorem checkFlowChildren_cons_cons (mode : FlowMode) (rank : ℕ)
    (pastP pastQ : List RunPoly) (partialWords : List (List AB))
    (pastPNeg pastQNeg : Bool) (pastPTops pastQTops : List (List ℕ))
    (choices : List (RunPoly × RunPoly × List (List ℕ)))
    (combosRest : List (List (RunPoly × RunPoly × List (List ℕ))))
    (child : ChildAction) (childrenRest : List ChildAction) :
    checkFlowChildren mode rank pastP pastQ partialWords pastPNeg pastQNeg pastPTops pastQTops
      (choices :: combosRest) (child :: childrenRest) =
    (let pR : RunPoly := choices.flatMap (·.1)
     let qR : RunPoly := choices.flatMap (·.2.1)
     let codeR : List (List ℕ) := choices.flatMap (·.2.2)
     let newP := pastP ++ [pR]
     let newQ := pastQ ++ [qR]
     let okThis :=
       match child with
       | .prunePenult =>
           let pNeg := pastPNeg || pR.any fun (rs, _) => rpCoeff pR rs < 0 && rs.sum == mode.d - 1
           let qNeg := pastQNeg || qR.any fun (rs, _) => rpCoeff qR rs < 0 && rs.sum == mode.e - 1
           pNeg && qNeg
       | .pruneUD xs ys =>
           let pTops := pastPTops ++ pR.filterMap fun (rs, _) =>
             if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none
           let qTops := pastQTops ++ qR.filterMap fun (rs, _) =>
             if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none
           let forcedWords := pTops.flatMap fun rs1 =>
             qTops.map fun rs2 => runsWord (mergeRuns 1 rs1 rs2)
           let codeWords := codeR.map runsWord
           let newPartial := dedupAppend partialWords (codeWords ++ forcedWords)
           verifyUDFail newPartial xs ys
       | .step sub =>
           let pTops := pastPTops ++ pR.filterMap fun (rs, _) =>
             if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none
           let qTops := pastQTops ++ qR.filterMap fun (rs, _) =>
             if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none
           let forcedWords := pTops.flatMap fun rs1 =>
             qTops.map fun rs2 => runsWord (mergeRuns 1 rs1 rs2)
           let codeWords := codeR.map runsWord
           let newPartial := dedupAppend partialWords (codeWords ++ forcedWords)
           checkFlowTree mode (rank + 1) newP newQ newPartial sub
     okThis && checkFlowChildren mode rank pastP pastQ partialWords
       pastPNeg pastQNeg pastPTops pastQTops combosRest childrenRest) := by
  cases child <;>
    (first
      | rw [checkFlowChildren.eq_2]
      | rw [checkFlowChildren.eq_3]
      | rw [checkFlowChildren.eq_4])

private theorem inactive_mid_zero (mode : FlowMode)
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = mode.d) (he : bDeg Q = mode.e)
    (r : ℕ) (hr : 2 ≤ r)
    (pastP pastQ : List RunPoly) (hpLen : pastP.length = r) (hqLen : pastQ.length = r)
    (hp0 : pastP.getD 0 [] = (initPastP mode).getD 0 [])
    (hq0 : pastQ.getD 0 [] = (initPastQ mode).getD 0 [])
    (hp_keys : ∀ a < r, ∀ x ∈ pastP.getD a [], x.1.length = a + 1)
    (hq_keys : ∀ b < r, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1)
    (hpMatch : ∀ k (hk : k < r), aLayer P k = rpEval (pastP[k]))
    (hqMatch : ∀ k (hk : k < r), aLayer Q k = rpEval (pastQ[k]))
    (mid : List ℕ) (hmid_len : mid.length = r - 1)
    (hmid_pos : 0 < mid.sum)
    (hknown0 : ∀ i j, pairCoeff (knownForMid pastP pastQ r mid) (i, j) = 0) :
    ∀ i j, P.coeff (runsWord (i :: mid ++ [j])) = 0 ∧ Q.coeff (runsWord (i :: mid ++ [j])) = 0 := by
  by_cases hsum : mid.sum ≤ mode.cap
  · have hp_lt : ∀ a < r - 1, aLayer P a = rpEval (pastP.getD a []) := fun a ha => by
      simpa [List.getD, (by omega : a < pastP.length)] using hpMatch a (by omega)
    have hq_lt : ∀ b < r - 1, aLayer Q b = rpEval (pastQ.getD b []) := fun b hb => by
      simpa [List.getD, (by omega : b < pastQ.length)] using hqMatch b (by omega)
    have hp_top : ∀ x, x.length = r → (r = 2 ∨ midOfRuns x = mid.dropLast) →
        (aLayer P (r - 1)).coeff (runsWord x) = rpCoeff (pastP.getD (r - 1) []) x := fun x hx _ => by
      have hgetP : pastP.getD (r - 1) [] = pastP[r - 1]'(by omega) := by
        simp [List.getD, List.getElem?_eq_getElem (by omega : r - 1 < pastP.length)]
      rw [hgetP, hpMatch (r - 1) (by omega)]
      cases x with
      | nil => simp at hx; omega
      | cons u us =>
        exact rpEval_coeff_runsWord _ (fun z hz => by
          intro h0
          rw [← hgetP] at hz
          have := hp_keys (r - 1) (by omega) z hz; simp [h0] at this) u us
    have hq_top : ∀ y, y.length = r → (r = 2 ∨ midOfRuns y = mid.tail) →
        (aLayer Q (r - 1)).coeff (runsWord y) = rpCoeff (pastQ.getD (r - 1) []) y := fun y hy _ => by
      have hgetQ : pastQ.getD (r - 1) [] = pastQ[r - 1]'(by omega) := by
        simp [List.getD, List.getElem?_eq_getElem (by omega : r - 1 < pastQ.length)]
      rw [hgetQ, hqMatch (r - 1) (by omega)]
      cases y with
      | nil => simp at hy; omega
      | cons u us =>
        exact rpEval_coeff_runsWord _ (fun z hz => by
          intro h0
          rw [← hgetQ] at hz
          have := hq_keys (r - 1) (by omega) z hz; simp [h0] at this) u us
    let wP : ℕ × ℕ → ℤ := fun (i, j) => P.coeff (runsWord (i :: mid ++ [j]))
    let wQ : ℕ × ℕ → ℤ := fun (i, j) => Q.coeff (runsWord (i :: mid ++ [j]))
    let c : ℕ × ℕ → ℤ := fun (i, j) => (FPS.char C : FPS AB ℤ).coeff (runsWord (i :: mid ++ [j]))
    have hc01 : ∀ v, c v = 0 ∨ c v = 1 := fun (i, j) => by
      by_cases hw : runsWord (i :: mid ++ [j]) ∈ C
      · right; exact FPS.char_coeff_mem hw
      · left; exact FPS.char_coeff_not_mem hw
    have hP_supp : ∀ pi pj, mode.d < pi + pj + mid.sum → wP (pi, pj) = 0 := fun pi pj hlt => by
      refine coeff_eq_zero_of_bDeg_lt hPp ?_
      rw [bCount_runsWord, hd, List.sum_append, List.sum_cons, List.sum_singleton]; omega
    have hQ_supp : ∀ qi qj, mode.e < qi + qj + mid.sum → wQ (qi, qj) = 0 := fun qi qj hlt => by
      refine coeff_eq_zero_of_bDeg_lt hQp ?_
      rw [bCount_runsWord, he, List.sum_append, List.sum_cons, List.sum_singleton]; omega
    have htop_pair := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
    have htopP : ∀ pi pj, pi + pj + mid.sum = mode.d → wP (pi, pj) = 0 ∨ wP (pi, pj) = 1 := fun pi pj h => by
      have h1 := htop_pair.1 (runsWord (pi :: mid ++ [pj]))
      rw [bLayer_coeff, bCount_runsWord, hd, List.sum_append, List.sum_cons, List.sum_singleton,
        show pi + mid.sum + pj = pi + pj + mid.sum by omega, ite_eq_left h] at h1
      exact h1
    have htopQ : ∀ qi qj, qi + qj + mid.sum = mode.e → wQ (qi, qj) = 0 ∨ wQ (qi, qj) = 1 := fun qi qj h => by
      have h1 := htop_pair.2 (runsWord (qi :: mid ++ [qj]))
      rw [bLayer_coeff, bCount_runsWord, he, List.sum_append, List.sum_cons, List.sum_singleton,
        show qi + mid.sum + qj = qi + qj + mid.sum by omega, ite_eq_left h] at h1
      exact h1
    have hblock := fun ci cj => layer_block_equation mode hCfin hPp hQp heq hd he r hr
      pastP pastQ hpLen hqLen hp0 hq0 hp_keys hq_keys hp_lt hq_lt mid hmid_len hp_top hq_top ci cj
    by_cases hm4 : mode.isM4 = true
    · obtain rfl : mode = .m4 := by cases mode with | m4 => rfl | _ => cases hm4
      have htriv : solveBlockM4 mid.sum (fun _ => false) (fun _ => true) (fun _ => 0) = [([], [], [])] := by
        have hlt : mid.sum - 1 ∈ List.range 4 := List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega)
        have h := List.all_eq_true.mp m4_inactive_trivial (mid.sum - 1) hlt
        rw [show (mid.sum - 1) + 1 = mid.sum by omega] at h
        exact eq_of_beq h
      have hEq_m4 : ∀ ci cj, ci + cj + mid.sum ≤ 4 →
          c (ci, cj) =
            ((((0 + if 3 ≤ cj then wP (ci, cj - 3) else 0) -
                if 2 ≤ cj then wP (ci, cj - 2) else 0) +
               if 1 ≤ cj then wP (ci, cj - 1) else 0) - wP (ci, cj) +
             if 2 ≤ ci then wQ (ci - 2, cj) else 0) - wQ (ci, cj) := by
        intro ci cj _
        have hb := hblock ci cj
        dsimp only at hb
        rw [ite_eq_left hm4, hknown0 ci cj] at hb
        change c (ci, cj) - 0 = _ at hb
        rw [sub_zero] at hb
        rw [hb]; ring
      obtain ⟨pL, qL, visited, hmem, _, hpL_eq, hqL_eq, _⟩ :=
        solveBlockM4_sound mid.sum (fun _ => false) (fun _ => true) (fun _ => 0) wP wQ c hEq_m4
          hP_supp hQ_supp (fun ci cj _ => hc01 (ci, cj))
          (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) htopP htopQ
      rw [htriv, List.mem_singleton] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, hrem⟩
      rcases Prod.mk.inj hrem with ⟨rfl, _⟩
      intro i j
      constructor
      · by_cases hij : i + j + mid.sum ≤ 1
        · exact (hpL_eq (i, j) ((mem_expectedVertices_iff 1 mid.sum _).mpr hij)).symm
        · exact hP_supp i j (by simp [FlowMode.d]; omega)
      · by_cases hij : i + j + mid.sum ≤ 2
        · exact (hqL_eq (i, j) ((mem_expectedVertices_iff 2 mid.sum _).mpr hij)).symm
        · exact hQ_supp i j (by simp [FlowMode.e]; omega)
    · have hm4f : mode.isM4 = false := Bool.eq_false_iff.mpr hm4
      let ps := if mode = .branchD then 1 else 2
      let qs := if mode = .branchD then 2 else 1
      let bg := mode.bgs.getD mid.sum default
      have hps_pos : 0 < ps := by cases mode <;> simp [ps]
      have hqs_pos : 0 < qs := by cases mode <;> simp [qs]
      have hvalid : validBlockGraph mode.d mode.e ps qs mode.cap mid.sum bg = true := by
        cases mode with
        | cap3 =>
          exact List.all_eq_true.mp bgCap3_valid mid.sum
            (List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega))
        | branchA =>
          exact List.all_eq_true.mp bg21_valid mid.sum
            (List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega))
        | branchB =>
          exact List.all_eq_true.mp bg21_valid mid.sum
            (List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega))
        | branchD =>
          exact List.all_eq_true.mp bg12_valid mid.sum
            (List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega))
        | m4 => cases hm4f
      have hvalid' := hvalid
      simp only [validBlockGraph, Bool.and_eq_true, beq_iff_eq] at hvalid'
      have hverts : bg.vertices = expectedVertices mode.cap mid.sum := hvalid'.1.1.1.1.1.1.1.1.1.1
      have hedges : bg.edges = expectedEdges mode.d mode.e ps qs mode.cap mid.sum :=
        hvalid'.1.1.1.1.1.1.1.1.1.2
      have htriv : solveBlockM2 bg (fun _ => false) (fun _ => true) (fun _ => 0) = [([], [], [])] := by
        cases mode with
        | cap3 =>
          have hlt : mid.sum - 1 ∈ List.range 3 := List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega)
          have h := List.all_eq_true.mp bgCap3_inactive_trivial (mid.sum - 1) hlt
          dsimp only at h
          rw [show (mid.sum - 1) + 1 = mid.sum by omega] at h
          exact eq_of_beq (Bool.and_eq_true_iff.mp h).2
        | branchA =>
          have hlt : mid.sum - 1 ∈ List.range 4 := List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega)
          have h := List.all_eq_true.mp bg21_inactive_trivial (mid.sum - 1) hlt
          dsimp only at h
          rw [show (mid.sum - 1) + 1 = mid.sum by omega] at h
          exact eq_of_beq (Bool.and_eq_true_iff.mp h).2
        | branchB =>
          have hlt : mid.sum - 1 ∈ List.range 4 := List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega)
          have h := List.all_eq_true.mp bg21_inactive_trivial (mid.sum - 1) hlt
          dsimp only at h
          rw [show (mid.sum - 1) + 1 = mid.sum by omega] at h
          exact eq_of_beq (Bool.and_eq_true_iff.mp h).2
        | branchD =>
          have hlt : mid.sum - 1 ∈ List.range 4 := List.mem_range.mpr (by simp [FlowMode.cap] at hsum; omega)
          have h := List.all_eq_true.mp bg12_inactive_trivial (mid.sum - 1) hlt
          dsimp only at h
          rw [show (mid.sum - 1) + 1 = mid.sum by omega] at h
          exact eq_of_beq (Bool.and_eq_true_iff.mp h).2
        | m4 => cases hm4f
      have hEq_m2 : ∀ v ∈ bg.vertices, c v - (fun _ => (0 : ℤ)) v =
          edgeFlow bg.edges (fun ed => if ed.isQ then wQ ed.tail else wP ed.tail) v := by
        rintro ⟨ci, cj⟩ hv
        rw [hverts, mem_expectedVertices_iff] at hv
        rw [hedges, edgeFlow_expectedEdges hps_pos hqs_pos wP wQ hP_supp hQ_supp ci cj hv]
        have hb := hblock ci cj
        dsimp only at hb
        simp only [hm4f, Bool.false_eq_true, ↓reduceIte] at hb
        rw [hknown0 ci cj] at hb
        exact hb
      have htop_m2 : ∀ ed ∈ bg.edges, ed.isTop = true →
          (if ed.isQ then wQ ed.tail else wP ed.tail) = 0 ∨
          (if ed.isQ then wQ ed.tail else wP ed.tail) = 1 := by
        intro ed hed htop
        rw [hedges] at hed
        dsimp [expectedEdges] at hed
        rw [List.mem_flatMap] at hed
        rcases hed with ⟨⟨i, j⟩, _, hed_mem⟩
        rw [List.mem_append] at hed_mem
        rcases hed_mem with hed_p | hed_q
        · split_ifs at hed_p with hd'
          · simp only [List.mem_singleton] at hed_p; subst hed_p
            exact htopP i j (eq_of_beq htop)
          · simp at hed_p
        · split_ifs at hed_q with he'
          · simp only [List.mem_singleton] at hed_q; subst hed_q
            exact htopQ i j (eq_of_beq htop)
          · simp at hed_q
      obtain ⟨pL, qL, visited, hmem, _, hpL_eq, hqL_eq, _⟩ :=
        solveBlockM2_sound hps_pos hqs_pos hvalid (fun _ => false) (fun _ => true) (fun _ => 0) wP wQ c
          hEq_m2 (fun v _ => hc01 v) (fun _ _ h => by cases h) (fun _ _ h => by cases h) htop_m2
      rw [htriv, List.mem_singleton] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, hrem⟩
      rcases Prod.mk.inj hrem with ⟨rfl, _⟩
      intro i j
      constructor
      · by_cases hle : i + j + mid.sum ≤ mode.d
        · have hmem_v : (i, j) ∈ expectedVertices mode.cap mid.sum :=
            (mem_expectedVertices_iff mode.cap mid.sum _).mpr
              (by cases mode <;> simp [FlowMode.d, FlowMode.cap] at hle ⊢ <;> omega)
          have hed : { tail := (i, j), head := (i, j + qs), isQ := false, isTop := i + j + mid.sum == mode.d } ∈ bg.edges := by
            rw [hedges]; dsimp [expectedEdges]
            refine List.mem_flatMap.mpr ⟨(i, j), hmem_v, List.mem_append.mpr (Or.inl ?_)⟩
            rw [ite_eq_left hle]; exact List.mem_singleton_self _
          exact (hpL_eq _ hed rfl).symm
        · exact hP_supp i j (by cases mode <;> simp [FlowMode.d] at hle ⊢ <;> omega)
      · by_cases hle : i + j + mid.sum ≤ mode.e
        · have hmem_v : (i, j) ∈ expectedVertices mode.cap mid.sum :=
            (mem_expectedVertices_iff mode.cap mid.sum _).mpr
              (by cases mode <;> simp [FlowMode.e, FlowMode.cap] at hle ⊢ <;> omega)
          have hed : { tail := (i, j), head := (i + ps, j), isQ := true, isTop := i + j + mid.sum == mode.e } ∈ bg.edges := by
            rw [hedges]; dsimp [expectedEdges]
            refine List.mem_flatMap.mpr ⟨(i, j), hmem_v, List.mem_append.mpr (Or.inr ?_)⟩
            rw [ite_eq_left hle]; exact List.mem_singleton_self _
          exact (hqL_eq _ hed rfl).symm
        · exact hQ_supp i j (by cases mode <;> simp [FlowMode.e] at hle ⊢ <;> omega)
  · intro i j
    constructor
    · refine coeff_eq_zero_of_bDeg_lt hPp ?_
      rw [bCount_runsWord, hd]
      have : mode.d ≤ mode.cap := by cases mode <;> simp [FlowMode.d, FlowMode.cap]
      simp [List.sum_append]; omega
    · refine coeff_eq_zero_of_bDeg_lt hQp ?_
      rw [bCount_runsWord, he]
      have : mode.e ≤ mode.cap := by cases mode <;> simp [FlowMode.e, FlowMode.cap]
      simp [List.sum_append]; omega

theorem checkFlowTree_sound (mode : FlowMode)
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hCap : ∀ w ∈ C, bCount w ≤ mode.cap)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = mode.d) (he : bDeg Q = mode.e)
    (rank : ℕ) (hrank : 2 ≤ rank)
    (pastP pastQ : List RunPoly) (partialWords : List (List AB))
    (hpLen : pastP.length = rank) (hqLen : pastQ.length = rank)
    (hp0 : pastP.getD 0 [] = (initPastP mode).getD 0 [])
    (hq0 : pastQ.getD 0 [] = (initPastQ mode).getD 0 [])
    (hpKeys : ∀ k (hk : k < rank), ∀ x ∈ pastP[k], x.1.length = k + 1)
    (hqKeys : ∀ k (hk : k < rank), ∀ y ∈ pastQ[k], y.1.length = k + 1)
    (hpMatch : ∀ k (hk : k < rank), aLayer P k = rpEval (pastP[k]))
    (hqMatch : ∀ k (hk : k < rank), aLayer Q k = rpEval (pastQ[k]))
    (hpartC : ∀ w ∈ partialWords, w ∈ C)
    (tree : FlowTree)
    (hcheck : checkFlowTree mode rank pastP pastQ partialWords tree = true) :
    False := by
  have hmain : ∀ (n : ℕ) (rank : ℕ) (hrank : 2 ≤ rank)
      (pastP pastQ : List RunPoly) (partialWords : List (List AB))
      (hpLen : pastP.length = rank) (hqLen : pastQ.length = rank)
      (hp0 : pastP.getD 0 [] = (initPastP mode).getD 0 [])
      (hq0 : pastQ.getD 0 [] = (initPastQ mode).getD 0 [])
      (hpKeys : ∀ k (hk : k < rank), ∀ x ∈ pastP[k], x.1.length = k + 1)
      (hqKeys : ∀ k (hk : k < rank), ∀ y ∈ pastQ[k], y.1.length = k + 1)
      (hpMatch : ∀ k (hk : k < rank), aLayer P k = rpEval (pastP[k]))
      (hqMatch : ∀ k (hk : k < rank), aLayer Q k = rpEval (pastQ[k]))
      (hpartC : ∀ w ∈ partialWords, w ∈ C)
      (tree : FlowTree) (hsz : childActionSize.flowTreeSize tree ≤ n)
      (hcheck : checkFlowTree mode rank pastP pastQ partialWords tree = true), False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro rank hrank pastP pastQ partialWords hpLen hqLen hp0 hq0
        hpKeys hqKeys hpMatch hqMatch hpartC tree hsz hcheck
      have hp_keys_getD : ∀ a < rank, ∀ x ∈ pastP.getD a [], x.1.length = a + 1 := fun a ha x hx => by
        have hx' : x ∈ pastP[a]'(by omega) := by simpa [List.getD, hpLen, ha] using hx
        exact hpKeys a ha x hx'
      have hq_keys_getD : ∀ b < rank, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1 := fun b hb y hy => by
        have hy' : y ∈ pastQ[b]'(by omega) := by simpa [List.getD, hqLen, hb] using hy
        exact hqKeys b hb y hy'
      have hp_lt_getD : ∀ a < rank - 1, aLayer P a = rpEval (pastP.getD a []) := fun a ha => by
        simpa [List.getD, (by omega : a < pastP.length)] using hpMatch a (by omega)
      have hq_lt_getD : ∀ b < rank - 1, aLayer Q b = rpEval (pastQ.getD b []) := fun b hb => by
        simpa [List.getD, (by omega : b < pastQ.length)] using hqMatch b (by omega)
      have hp_top_full : ∀ mid : List ℕ, ∀ x, x.length = rank →
          (rank = 2 ∨ midOfRuns x = mid.dropLast) →
          (aLayer P (rank - 1)).coeff (runsWord x) = rpCoeff (pastP.getD (rank - 1) []) x := by
        intro mid x hx _
        have hgetP : pastP.getD (rank - 1) [] = pastP[rank - 1]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : rank - 1 < pastP.length)]
        rw [hgetP, hpMatch (rank - 1) (by omega)]
        cases x with
        | nil => simp at hx; omega
        | cons u us =>
          exact rpEval_coeff_runsWord _ (fun z hz => by
            intro h0; have := hpKeys (rank - 1) (by omega) z hz; simp [h0] at this) u us
      have hq_top_full : ∀ mid : List ℕ, ∀ y, y.length = rank →
          (rank = 2 ∨ midOfRuns y = mid.tail) →
          (aLayer Q (rank - 1)).coeff (runsWord y) = rpCoeff (pastQ.getD (rank - 1) []) y := by
        intro mid y hy _
        have hgetQ : pastQ.getD (rank - 1) [] = pastQ[rank - 1]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : rank - 1 < pastQ.length)]
        rw [hgetQ, hqMatch (rank - 1) (by omega)]
        cases y with
        | nil => simp at hy; omega
        | cons u us =>
          exact rpEval_coeff_runsWord _ (fun z hz => by
            intro h0; have := hqKeys (rank - 1) (by omega) z hz; simp [h0] at this) u us
      have hpTops_past : ∀ rs ∈ (pastP.flatMap fun layer =>
            layer.filterMap fun (rs, _) => if rpCoeff layer rs != 0 && rs.sum == mode.d then some rs else none),
          rs ≠ [] ∧ rs.sum = mode.d ∧ P.coeff (runsWord rs) ≠ 0 := by
        intro rs hrs
        rw [List.mem_flatMap] at hrs
        rcases hrs with ⟨layer, hlayer, hrs_f⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hlayer
        have hkr : k < rank := hpLen ▸ hk
        simp only [List.mem_filterMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hrs_f
        rcases hrs_f with ⟨⟨rs', c'⟩, hrs_mem, hif⟩
        dsimp only at hif
        by_cases hc : rpCoeff (pastP[k]) rs' ≠ 0 ∧ rs'.sum = mode.d
        · rw [ite_eq_left hc] at hif
          injection hif with hrs_eq
          subst rs'
          have hlen := hpKeys k hkr (rs, c') hrs_mem
          have hne : rs ≠ [] := fun h => by simp [h] at hlen
          refine ⟨hne, hc.2, ?_⟩
          have hcoeff : (aLayer P k).coeff (runsWord rs) = rpCoeff (pastP[k]) rs := by
            rw [hpMatch k hkr]
            cases rs with
            | nil => exact absurd rfl hne
            | cons u us =>
              exact rpEval_coeff_runsWord _ (fun z hz => by
                intro h0; have := hpKeys k hkr z hz; simp [h0] at this) u us
          have ha : aCount (runsWord rs) = k := by
            cases rs with
            | nil => exact absurd rfl hne
            | cons u us => rw [aCount_runsWord]; simp at hlen; omega
          rw [aLayer_coeff, ite_eq_left ha] at hcoeff
          rw [hcoeff]; exact hc.1
        · rw [ite_eq_right hc] at hif; cases hif
      have hqTops_past : ∀ rs ∈ (pastQ.flatMap fun layer =>
            layer.filterMap fun (rs, _) => if rpCoeff layer rs != 0 && rs.sum == mode.e then some rs else none),
          rs ≠ [] ∧ rs.sum = mode.e ∧ Q.coeff (runsWord rs) ≠ 0 := by
        intro rs hrs
        rw [List.mem_flatMap] at hrs
        rcases hrs with ⟨layer, hlayer, hrs_f⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hlayer
        have hkr : k < rank := hqLen ▸ hk
        simp only [List.mem_filterMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hrs_f
        rcases hrs_f with ⟨⟨rs', c'⟩, hrs_mem, hif⟩
        dsimp only at hif
        by_cases hc : rpCoeff (pastQ[k]) rs' ≠ 0 ∧ rs'.sum = mode.e
        · rw [ite_eq_left hc] at hif
          injection hif with hrs_eq
          subst rs'
          have hlen := hqKeys k hkr (rs, c') hrs_mem
          have hne : rs ≠ [] := fun h => by simp [h] at hlen
          refine ⟨hne, hc.2, ?_⟩
          have hcoeff : (aLayer Q k).coeff (runsWord rs) = rpCoeff (pastQ[k]) rs := by
            rw [hqMatch k hkr]
            cases rs with
            | nil => exact absurd rfl hne
            | cons u us =>
              exact rpEval_coeff_runsWord _ (fun z hz => by
                intro h0; have := hqKeys k hkr z hz; simp [h0] at this) u us
          have ha : aCount (runsWord rs) = k := by
            cases rs with
            | nil => exact absurd rfl hne
            | cons u us => rw [aCount_runsWord]; simp at hlen; omega
          rw [aLayer_coeff, ite_eq_left ha] at hcoeff
          rw [hcoeff]; exact hc.1
        · rw [ite_eq_right hc] at hif; cases hif
      cases tree with
      | killMid mid dis =>
        rw [checkFlowTree.eq_1] at hcheck
        simp only [Bool.and_eq_true, and_assoc] at hcheck
        have hmid_len : mid.length = rank - 1 := beq_iff_eq.mp hcheck.1
        have hmid_sum : mid.sum ≤ mode.cap := decide_eq_true_eq.mp hcheck.2.1
        have hdis : checkDisWitnesses mid partialWords dis = true := hcheck.2.2.1
        have hemp : (runBlockSolver mode mid (knownForMid pastP pastQ rank mid)
            (partialWords.filterMap fun w => if aCount w == rank then some (wordToRuns w) else none) dis) = [] :=
          List.isEmpty_iff.mp hcheck.2.2.2
        obtain ⟨pM, qM, codeM, hmem, _⟩ :=
          runBlockSolver_sound mode hC hCfin hCap hPp hQp hP0 hQ0 heq hd he rank hrank
            pastP pastQ hpLen hqLen hp0 hq0 hp_keys_getD hq_keys_getD hp_lt_getD hq_lt_getD
            partialWords hpartC mid hmid_len hmid_sum (hp_top_full mid) (hq_top_full mid)
            (knownForMid pastP pastQ rank mid) (fun _ => rfl) dis hdis
        rw [hemp] at hmem
        simp at hmem
      | killPart mid partIdx dis =>
        rw [checkFlowTree.eq_2] at hcheck
        exact checkKillPart_local_sound mode hC hCfin hCap hPp hQp hP0 hQ0 heq hd he rank hrank
          pastP pastQ hpLen hqLen hp0 hq0 hp_keys_getD hq_keys_getD hp_lt_getD hq_lt_getD
          partialWords hpartC mid partIdx dis (hp_top_full mid) (hq_top_full mid) hcheck
      | focusBranch targetMid focusInfo killParts =>
        rw [checkFlowTree.eq_3] at hcheck
        dsimp only at hcheck
        by_cases hpre : (!mode.isM4 && targetMid.length == rank && targetMid.sum ≤ mode.cap &&
            listNodupB (focusInfo.map Prod.fst) &&
            (focusInfo.map Prod.fst).all (fun mid => mid.length == rank - 1 && mid.sum ≤ mode.cap) &&
            (focusInfo.map Prod.fst).elem targetMid.dropLast &&
            (focusInfo.map Prod.fst).elem targetMid.tail) = true
        · rw [ite_eq_right (by rw [hpre]; decide)] at hcheck
          by_cases hdis_all : (focusInfo.all fun (mid, dis) => checkDisWitnesses mid partialWords dis) = true
          · rw [ite_eq_right (by rw [hdis_all]; decide)] at hcheck
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
              List.elem_eq_mem] at hpre
            rcases hpre with ⟨⟨⟨⟨⟨⟨_, htm_len⟩, htm_sum⟩, hfm_ndb⟩, hfm_bounds⟩, hdl_mem⟩, htl_mem⟩
            have hfm_nd : (focusInfo.map Prod.fst).Nodup := listNodupB_eq_true _ hfm_ndb
            let reqRuns := partialWords.filterMap fun w => if aCount w == rank then some (wordToRuns w) else none
            let framesOpts := focusInfo.map fun (mid, dis) =>
              runBlockSolver mode mid (knownForMid pastP pastQ rank mid) reqRuns dis
            have hno_emp : framesOpts.any (·.isEmpty) = false := by
              by_contra h
              have ht : framesOpts.any (·.isEmpty) = true := Bool.eq_true_of_not_eq_false h
              rw [ite_eq_left ht] at hcheck; cases hcheck
            rw [ite_eq_right (by rw [hno_emp]; decide)] at hcheck
            have hper : ∀ a ∈ focusInfo,
                ∃ opt, opt ∈ runBlockSolver mode a.1 (knownForMid pastP pastQ rank a.1) reqRuns a.2 ∧
                  (∀ x ∈ opt.1, ∃ i j, x.1 = i :: a.1 ++ [j]) ∧
                  (∀ y ∈ opt.2.1, ∃ i j, y.1 = i :: a.1 ++ [j]) ∧
                  (∀ i j, rpCoeff opt.1 (i :: a.1 ++ [j]) = (aLayer P rank).coeff (runsWord (i :: a.1 ++ [j]))) ∧
                  (∀ i j, rpCoeff opt.2.1 (i :: a.1 ++ [j]) = (aLayer Q rank).coeff (runsWord (i :: a.1 ++ [j]))) ∧
                  (∀ rs ∈ opt.2.2, runsWord rs ∈ C) := by
              rintro ⟨mid, dis⟩ ha
              have hmb := hfm_bounds mid (List.mem_map.mpr ⟨(mid, dis), ha, rfl⟩)
              have hdis_a : checkDisWitnesses mid partialWords dis = true := List.all_eq_true.mp hdis_all _ ha
              obtain ⟨pM, qM, codeM, hmem, hp_k, hq_k, hp_eq, hq_eq, hcode⟩ :=
                runBlockSolver_sound mode hC hCfin hCap hPp hQp hP0 hQ0 heq hd he rank hrank
                  pastP pastQ hpLen hqLen hp0 hq0 hp_keys_getD hq_keys_getD hp_lt_getD hq_lt_getD
                  partialWords hpartC mid hmb.1 hmb.2 (hp_top_full mid) (hq_top_full mid)
                  (knownForMid pastP pastQ rank mid) (fun _ => rfl) dis hdis_a
              exact ⟨(pM, qM, codeM), hmem, hp_k, hq_k, hp_eq, hq_eq, hcode⟩
            obtain ⟨paired, hpaired_fst, hpaired_spec⟩ := list_exists_paired focusInfo _ hper
            let pick := paired.map Prod.snd
            have hpick_len : pick.length = focusInfo.length := by simp [pick, ← hpaired_fst]
            have hmem_opts : ∀ k (hk : k < framesOpts.length),
                pick[k]'(by simp [framesOpts] at hk; omega) ∈ framesOpts[k] := fun k hk => by
              have hkf : k < focusInfo.length := by simpa [framesOpts] using hk
              have hkp : k < paired.length := by
                have := hkf; rw [← hpaired_fst, List.length_map] at this; exact this
              simp only [framesOpts, List.getElem_map, pick]
              have hmem_p : paired[k] ∈ paired := List.getElem_mem hkp
              have hfst : paired[k].1 = focusInfo[k] := by
                have := congrArg (fun L => L[k]?) hpaired_fst
                simp only [List.getElem?_map, List.getElem?_eq_getElem hkf,
                  List.getElem?_eq_getElem hkp] at this
                exact Option.some.inj (by simpa using this)
              simpa [hfst] using (hpaired_spec _ hmem_p).1
            obtain ⟨choices, hchoices_mem, hflat1, hflat21, hflat22⟩ :=
              mem_listProduct_filter_singleton_nil framesOpts pick (by simp [framesOpts, hpick_len]) hmem_opts
            let pR : RunPoly := choices.flatMap (·.1)
            let qR : RunPoly := choices.flatMap (·.2.1)
            let codeR : List (List ℕ) := choices.flatMap (·.2.2)
            have hpR_eq_pair : pR = paired.flatMap (fun ab => ab.2.1) := by
              dsimp only [pR]; rw [hflat1]; simp [pick, List.flatMap_map]
            have hqR_eq_pair : qR = paired.flatMap (fun ab => ab.2.2.1) := by
              dsimp only [qR]; rw [hflat21]; simp [pick, List.flatMap_map]
            have hcodeR_eq_pair : codeR = paired.flatMap (fun ab => ab.2.2.2) := by
              dsimp only [codeR]; rw [hflat22]; simp [pick, List.flatMap_map]
            have hpR_keys : ∀ x ∈ pR, x.1.length = rank + 1 := fun x hx => by
              rw [hpR_eq_pair, List.mem_flatMap] at hx
              rcases hx with ⟨ab, hab, hx_ab⟩
              obtain ⟨i, j, hxeq⟩ := (hpaired_spec ab hab).2.1 x hx_ab
              have hmb := hfm_bounds ab.1.1 (List.mem_map.mpr ⟨ab.1, hpaired_fst ▸ List.mem_map.mpr ⟨ab, hab, rfl⟩, rfl⟩)
              rw [hxeq]; simp only [List.length_append, List.length_cons, List.length_nil]; rw [hmb.1]; omega
            have hqR_keys : ∀ y ∈ qR, y.1.length = rank + 1 := fun y hy => by
              rw [hqR_eq_pair, List.mem_flatMap] at hy
              rcases hy with ⟨ab, hab, hy_ab⟩
              obtain ⟨i, j, hyeq⟩ := (hpaired_spec ab hab).2.2.1 y hy_ab
              have hmb := hfm_bounds ab.1.1 (List.mem_map.mpr ⟨ab.1, hpaired_fst ▸ List.mem_map.mpr ⟨ab, hab, rfl⟩, rfl⟩)
              rw [hyeq]; simp only [List.length_append, List.length_cons, List.length_nil]; rw [hmb.1]; omega
            have hcodeR_C : ∀ rs ∈ codeR, runsWord rs ∈ C := fun rs hrs => by
              rw [hcodeR_eq_pair, List.mem_flatMap] at hrs
              rcases hrs with ⟨ab, hab, hrs_ab⟩
              exact (hpaired_spec ab hab).2.2.2.2.2 rs hrs_ab
            have hnd_p : (paired.map fun ab => ab.1.1).Nodup := by
              have h1 : (paired.map fun ab => ab.1.1) = focusInfo.map Prod.fst := by
                simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hpaired_fst
              rw [h1]; exact hfm_nd
            have hpR_match_mid : ∀ mid ∈ focusInfo.map Prod.fst, ∀ i j,
                rpCoeff pR (i :: mid ++ [j]) = (aLayer P rank).coeff (runsWord (i :: mid ++ [j])) := by
              intro mid hmid i j
              have hmid_p : mid ∈ (paired.map fun ab => ab.1).map Prod.fst := by rw [hpaired_fst]; exact hmid
              rw [List.mem_map] at hmid_p
              rcases hmid_p with ⟨a, ha_m, rfl⟩
              rw [List.mem_map] at ha_m
              rcases ha_m with ⟨ab, hab, rfl⟩
              rw [hpR_eq_pair, rpCoeff_flatMap_mid_dist paired (fun p => p.2.1) (fun p => p.1.1)
                (fun p hp => (hpaired_spec p hp).2.1) ab hab hnd_p i j]
              exact (hpaired_spec ab hab).2.2.2.1 i j
            have hqR_match_mid : ∀ mid ∈ focusInfo.map Prod.fst, ∀ i j,
                rpCoeff qR (i :: mid ++ [j]) = (aLayer Q rank).coeff (runsWord (i :: mid ++ [j])) := by
              intro mid hmid i j
              have hmid_p : mid ∈ (paired.map fun ab => ab.1).map Prod.fst := by rw [hpaired_fst]; exact hmid
              rw [List.mem_map] at hmid_p
              rcases hmid_p with ⟨a, ha_m, rfl⟩
              rw [List.mem_map] at ha_m
              rcases ha_m with ⟨ab, hab, rfl⟩
              rw [hqR_eq_pair, rpCoeff_flatMap_mid_dist paired (fun p => p.2.2.1) (fun p => p.1.1)
                (fun p hp => (hpaired_spec p hp).2.2.1) ab hab hnd_p i j]
              exact (hpaired_spec ab hab).2.2.2.2.1 i j
            let pastPTops := pastP.flatMap fun layer =>
              layer.filterMap fun (rs, _) => if rpCoeff layer rs != 0 && rs.sum == mode.d then some rs else none
            let pastQTops := pastQ.flatMap fun layer =>
              layer.filterMap fun (rs, _) => if rpCoeff layer rs != 0 && rs.sum == mode.e then some rs else none
            have hpR_top_d : ∀ rs ∈ pR.filterMap (fun (rs, _) =>
                  if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none),
                rs ≠ [] ∧ rs.sum = mode.d ∧ P.coeff (runsWord rs) ≠ 0 := by
              intro rs hrs
              simp only [List.mem_filterMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hrs
              rcases hrs with ⟨⟨rs', c'⟩, hrs_mem, hif⟩
              dsimp only at hif
              by_cases hc : rpCoeff pR rs' ≠ 0 ∧ rs'.sum = mode.d
              · rw [ite_eq_left hc] at hif
                injection hif with hrs_eq
                subst rs'
                rw [hpR_eq_pair, List.mem_flatMap] at hrs_mem
                rcases hrs_mem with ⟨ab, hab, hrs_ab⟩
                obtain ⟨i, j, hrs_form⟩ := (hpaired_spec ab hab).2.1 (rs, c') hrs_ab
                dsimp only at hrs_form
                have hne : rs ≠ [] := fun h => by rw [hrs_form] at h; simp at h
                refine ⟨hne, hc.2, ?_⟩
                have hma : ab.1.1 ∈ focusInfo.map Prod.fst :=
                  hpaired_fst ▸ List.mem_map.mpr ⟨ab.1, List.mem_map.mpr ⟨ab, hab, rfl⟩, rfl⟩
                have hm := hpR_match_mid ab.1.1 hma i j
                rw [← hrs_form] at hm
                have ha_cnt : aCount (runsWord rs) = rank := by
                  have hlen := hpR_keys (rs, c') (by rw [hpR_eq_pair]; exact List.mem_flatMap.mpr ⟨ab, hab, hrs_ab⟩)
                  cases rs with
                  | nil => exact absurd rfl hne
                  | cons u us => rw [aCount_runsWord]; simp at hlen; omega
                rw [aLayer_coeff, ite_eq_left ha_cnt] at hm
                rw [← hm]; exact hc.1
              · rw [ite_eq_right hc] at hif; cases hif
            have hqR_top_e : ∀ rs ∈ qR.filterMap (fun (rs, _) =>
                  if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none),
                rs ≠ [] ∧ rs.sum = mode.e ∧ Q.coeff (runsWord rs) ≠ 0 := by
              intro rs hrs
              simp only [List.mem_filterMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hrs
              rcases hrs with ⟨⟨rs', c'⟩, hrs_mem, hif⟩
              dsimp only at hif
              by_cases hc : rpCoeff qR rs' ≠ 0 ∧ rs'.sum = mode.e
              · rw [ite_eq_left hc] at hif
                injection hif with hrs_eq
                subst rs'
                rw [hqR_eq_pair, List.mem_flatMap] at hrs_mem
                rcases hrs_mem with ⟨ab, hab, hrs_ab⟩
                obtain ⟨i, j, hrs_form⟩ := (hpaired_spec ab hab).2.2.1 (rs, c') hrs_ab
                dsimp only at hrs_form
                have hne : rs ≠ [] := fun h => by rw [hrs_form] at h; simp at h
                refine ⟨hne, hc.2, ?_⟩
                have hma : ab.1.1 ∈ focusInfo.map Prod.fst :=
                  hpaired_fst ▸ List.mem_map.mpr ⟨ab.1, List.mem_map.mpr ⟨ab, hab, rfl⟩, rfl⟩
                have hm := hqR_match_mid ab.1.1 hma i j
                rw [← hrs_form] at hm
                have ha_cnt : aCount (runsWord rs) = rank := by
                  have hlen := hqR_keys (rs, c') (by rw [hqR_eq_pair]; exact List.mem_flatMap.mpr ⟨ab, hab, hrs_ab⟩)
                  cases rs with
                  | nil => exact absurd rfl hne
                  | cons u us => rw [aCount_runsWord]; simp at hlen; omega
                rw [aLayer_coeff, ite_eq_left ha_cnt] at hm
                rw [← hm]; exact hc.1
              · rw [ite_eq_right hc] at hif; cases hif
            have hfk_loop : ∀ (combos : List (List (RunPoly × RunPoly × List (List ℕ))))
                (kills : List (ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ)))),
                choices ∈ combos →
                checkFocusKills mode rank targetMid pastP pastQ partialWords pastPTops pastQTops combos kills = true →
                ∃ partIdx dis,
                  checkKillPart mode (rank + 1) (pastP ++ [pR]) (pastQ ++ [qR])
                    (dedupAppend partialWords ((codeR.map runsWord) ++
                      ((pastPTops ++ pR.filterMap fun (rs, _) =>
                          if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none).flatMap fun rs1 =>
                        (pastQTops ++ qR.filterMap fun (rs, _) =>
                          if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none).map fun rs2 =>
                          runsWord (mergeRuns 1 rs1 rs2))))
                    targetMid partIdx dis = true := by
              intro combos
              induction combos with
              | nil => intro _ hc; simp at hc
              | cons c cs ihc =>
                intro kills hc_mem hfk
                cases kills with
                | nil => simp [checkFocusKills] at hfk
                | cons kp ks =>
                  rcases kp with ⟨partIdx, dis⟩
                  dsimp [checkFocusKills] at hfk
                  rw [Bool.and_eq_true] at hfk
                  rcases List.mem_cons.mp hc_mem with rfl | hc_rest
                  · exact ⟨partIdx, dis, hfk.1⟩
                  · exact ihc ks hc_rest hfk.2
            obtain ⟨partIdx, dis, hkp⟩ := hfk_loop _ killParts hchoices_mem hcheck
            let newP := pastP ++ [pR]
            let newQ := pastQ ++ [qR]
            let pTops := pastPTops ++ pR.filterMap fun (rs, _) =>
              if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none
            let qTops := pastQTops ++ qR.filterMap fun (rs, _) =>
              if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none
            let forcedWords := pTops.flatMap fun rs1 => qTops.map fun rs2 => runsWord (mergeRuns 1 rs1 rs2)
            let codeWords := codeR.map runsWord
            let newPartial := dedupAppend partialWords (codeWords ++ forcedWords)
            have hnewC : ∀ w ∈ newPartial, w ∈ C := by
              intro w hw
              rcases mem_dedupAppend hw with hw_p | hw_e
              · exact hpartC w hw_p
              · rcases List.mem_append.mp hw_e with hw_code | hw_forced
                · simp only [codeWords, List.mem_map] at hw_code
                  rcases hw_code with ⟨rs, hrs, rfl⟩
                  exact hcodeR_C rs hrs
                · simp only [forcedWords, List.mem_flatMap, List.mem_map] at hw_forced
                  rcases hw_forced with ⟨rs1, hrs1, rs2, hrs2, rfl⟩
                  refine pTops_forcedWords_in_C mode hC hCfin hPp hQp hP0 hQ0 heq hd he pTops qTops ?_ ?_ rs1 hrs1 rs2 hrs2
                  · intro rs hrs
                    rcases List.mem_append.mp hrs with h1 | h2
                    · exact hpTops_past rs h1
                    · exact hpR_top_d rs h2
                  · intro rs hrs
                    rcases List.mem_append.mp hrs with h1 | h2
                    · exact hqTops_past rs h1
                    · exact hqR_top_e rs h2
            have hp_new_len : newP.length = rank + 1 := by simp only [newP, List.length_append, List.length_singleton, hpLen]
            have hq_new_len : newQ.length = rank + 1 := by simp only [newQ, List.length_append, List.length_singleton, hqLen]
            have hp0_new : newP.getD 0 [] = (initPastP mode).getD 0 [] := by
              simp only [newP, List.getD, List.getElem?_append_left (by omega : 0 < pastP.length)]
              exact hp0
            have hq0_new : newQ.getD 0 [] = (initPastQ mode).getD 0 [] := by
              simp only [newQ, List.getD, List.getElem?_append_left (by omega : 0 < pastQ.length)]
              exact hq0
            have hp_keys_new : ∀ a < rank + 1, ∀ x ∈ newP.getD a [], x.1.length = a + 1 := by
              intro a ha x hx
              by_cases har : a < rank
              · have hgd : newP.getD a [] = pastP.getD a [] := by
                  simp only [newP, List.getD, List.getElem?_append_left (by omega : a < pastP.length)]
                rw [hgd] at hx
                exact hp_keys_getD a har x hx
              · have har_eq : a = rank := by omega
                subst a
                have hgd : newP.getD rank [] = pR := by
                  simp only [newP, List.getD, List.getElem?_append_right hpLen.le, hpLen, Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hgd] at hx
                exact hpR_keys x hx
            have hq_keys_new : ∀ b < rank + 1, ∀ y ∈ newQ.getD b [], y.1.length = b + 1 := by
              intro b hb y hy
              by_cases hbr : b < rank
              · have hgd : newQ.getD b [] = pastQ.getD b [] := by
                  simp only [newQ, List.getD, List.getElem?_append_left (by omega : b < pastQ.length)]
                rw [hgd] at hy
                exact hq_keys_getD b hbr y hy
              · have hbr_eq : b = rank := by omega
                subst b
                have hgd : newQ.getD rank [] = qR := by
                  simp only [newQ, List.getD, List.getElem?_append_right hqLen.le, hqLen, Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hgd] at hy
                exact hqR_keys y hy
            have hp_lt_new : ∀ a < (rank + 1) - 1, aLayer P a = rpEval (newP.getD a []) := by
              intro a ha
              have har : a < rank := by omega
              have hgd : newP.getD a [] = pastP.getD a [] := by
                simp only [newP, List.getD, List.getElem?_append_left (by omega : a < pastP.length)]
              rw [hgd, List.getD, List.getElem?_eq_getElem (by omega : a < pastP.length), Option.getD_some]
              exact hpMatch a har
            have hq_lt_new : ∀ b < (rank + 1) - 1, aLayer Q b = rpEval (newQ.getD b []) := by
              intro b hb
              have hbr : b < rank := by omega
              have hgd : newQ.getD b [] = pastQ.getD b [] := by
                simp only [newQ, List.getD, List.getElem?_append_left (by omega : b < pastQ.length)]
              rw [hgd, List.getD, List.getElem?_eq_getElem (by omega : b < pastQ.length), Option.getD_some]
              exact hqMatch b hbr
            have hp_top_new : ∀ x, x.length = rank + 1 → (rank + 1 = 2 ∨ midOfRuns x = targetMid.dropLast) →
                (aLayer P ((rank + 1) - 1)).coeff (runsWord x) = rpCoeff (newP.getD ((rank + 1) - 1) []) x := by
              intro x hx hcond
              rcases hcond with h2 | hmid_x
              · omega
              · have hmid_x_eq : midOfRuns x = x.tail.dropLast := by
                  cases x with | nil => rfl | cons a as => cases as <;> rfl
                have hx_dec : x = x.head! :: midOfRuns x ++ [x.getLast!] := by
                  rw [hmid_x_eq]; exact list_decomp_ge2 x (by omega)
                rw [show (rank + 1) - 1 = rank by omega]
                have hgd : newP.getD rank [] = pR := by
                  simp only [newP, List.getD, List.getElem?_append_right hpLen.le, hpLen, Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hgd]
                conv_lhs => rw [hx_dec, hmid_x]
                conv_rhs => rw [hx_dec, hmid_x]
                exact (hpR_match_mid targetMid.dropLast hdl_mem x.head! x.getLast!).symm
            have hq_top_new : ∀ y, y.length = rank + 1 → (rank + 1 = 2 ∨ midOfRuns y = targetMid.tail) →
                (aLayer Q ((rank + 1) - 1)).coeff (runsWord y) = rpCoeff (newQ.getD ((rank + 1) - 1) []) y := by
              intro y hy hcond
              rcases hcond with h2 | hmid_y
              · omega
              · have hmid_y_eq : midOfRuns y = y.tail.dropLast := by
                  cases y with | nil => rfl | cons a as => cases as <;> rfl
                have hy_dec : y = y.head! :: midOfRuns y ++ [y.getLast!] := by
                  rw [hmid_y_eq]; exact list_decomp_ge2 y (by omega)
                rw [show (rank + 1) - 1 = rank by omega]
                have hgd : newQ.getD rank [] = qR := by
                  simp only [newQ, List.getD, List.getElem?_append_right hqLen.le, hqLen, Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hgd]
                conv_lhs => rw [hy_dec, hmid_y]
                conv_rhs => rw [hy_dec, hmid_y]
                exact (hqR_match_mid targetMid.tail htl_mem y.head! y.getLast!).symm
            exact checkKillPart_local_sound mode hC hCfin hCap hPp hQp hP0 hQ0 heq hd he
              (rank + 1) (by omega) newP newQ hp_new_len hq_new_len hp0_new hq0_new
              hp_keys_new hq_keys_new hp_lt_new hq_lt_new newPartial hnewC targetMid partIdx dis
              hp_top_new hq_top_new hkp
          · rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr hdis_all]; decide)] at hcheck; cases hcheck
        · rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr hpre]; decide)] at hcheck; cases hcheck
      | branch activeInfo children =>
        rw [checkFlowTree.eq_4] at hcheck
        dsimp only at hcheck
        let known := knownRaw pastP pastQ rank
        let reqRuns := partialWords.filterMap fun w => if aCount w == rank then some (wordToRuns w) else none
        let mids := activeInfo.map Prod.fst
        by_cases hpre : (listNodupB mids &&
            mids.all (fun mid => mid.length == rank - 1 && mid.sum ≤ mode.cap) &&
            mids.elem (List.replicate (rank - 1) 0) &&
            (rpNorm (known.filter fun (k, _) => !(mids.elem (midOfRuns k)))).isEmpty &&
            reqRuns.all (fun k => mids.elem (midOfRuns k))) = true
        · rw [ite_eq_right (by rw [hpre]; decide)] at hcheck
          by_cases hdis_all : (activeInfo.all fun (mid, dis) => checkDisWitnesses mid partialWords dis) = true
          · rw [ite_eq_right (by rw [hdis_all]; decide)] at hcheck
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
              List.elem_eq_mem] at hpre
            rcases hpre with ⟨⟨⟨⟨hm_ndb, hm_bounds⟩, hzero_mem⟩, hkn_emp⟩, hreq_cov⟩
            have hm_nd : mids.Nodup := listNodupB_eq_true _ hm_ndb
            let framesOpts := activeInfo.map fun (mid, dis) =>
              let knownMid : List ((ℕ × ℕ) × ℤ) := known.filterMap fun (k, v) =>
                if v == 0 then none else (extractMidPair mid k).map fun ij => (ij, v)
              runBlockSolver mode mid knownMid reqRuns dis
            have hno_emp : framesOpts.any (·.isEmpty) = false := by
              by_contra h
              have ht : framesOpts.any (·.isEmpty) = true := Bool.eq_true_of_not_eq_false h
              rw [ite_eq_left ht] at hcheck; cases hcheck
            rw [ite_eq_right (by rw [hno_emp]; decide)] at hcheck
            have hper : ∀ a ∈ activeInfo,
                ∃ opt, opt ∈ runBlockSolver mode a.1
                    (known.filterMap fun (k, v) =>
                      if v == 0 then none else (extractMidPair a.1 k).map fun ij => (ij, v))
                    reqRuns a.2 ∧
                  (∀ x ∈ opt.1, ∃ i j, x.1 = i :: a.1 ++ [j]) ∧
                  (∀ y ∈ opt.2.1, ∃ i j, y.1 = i :: a.1 ++ [j]) ∧
                  (∀ i j, rpCoeff opt.1 (i :: a.1 ++ [j]) = (aLayer P rank).coeff (runsWord (i :: a.1 ++ [j]))) ∧
                  (∀ i j, rpCoeff opt.2.1 (i :: a.1 ++ [j]) = (aLayer Q rank).coeff (runsWord (i :: a.1 ++ [j]))) ∧
                  (∀ rs ∈ opt.2.2, runsWord rs ∈ C) := by
              rintro ⟨mid, dis⟩ ha
              have hmb := hm_bounds mid (List.mem_map.mpr ⟨(mid, dis), ha, rfl⟩)
              have hdis_a : checkDisWitnesses mid partialWords dis = true := List.all_eq_true.mp hdis_all _ ha
              have hkn_eq : ∀ v, pairCoeff (known.filterMap fun (k, v) =>
                    if v == 0 then none else (extractMidPair mid k).map fun ij => (ij, v)) v =
                  pairCoeff (knownForMid pastP pastQ rank mid) v := fun (i, j) => by
                rw [pairCoeff_filterMap_extractMidPair,
                  ← pairCoeff_knownForMid_eq_rpCoeff_knownRaw pastP pastQ rank hrank mid hmb.1
                    hp_keys_getD hq_keys_getD i j]
              obtain ⟨pM, qM, codeM, hmem, hp_k, hq_k, hp_eq, hq_eq, hcode⟩ :=
                runBlockSolver_sound mode hC hCfin hCap hPp hQp hP0 hQ0 heq hd he rank hrank
                  pastP pastQ hpLen hqLen hp0 hq0 hp_keys_getD hq_keys_getD hp_lt_getD hq_lt_getD
                  partialWords hpartC mid hmb.1 hmb.2 (hp_top_full mid) (hq_top_full mid)
                  _ hkn_eq dis hdis_a
              exact ⟨(pM, qM, codeM), hmem, hp_k, hq_k, hp_eq, hq_eq, hcode⟩
            obtain ⟨paired, hpaired_fst, hpaired_spec⟩ := list_exists_paired activeInfo _ hper
            let pick := paired.map Prod.snd
            have hpick_len : pick.length = activeInfo.length := by simp [pick, ← hpaired_fst]
            have hmem_opts : ∀ k (hk : k < framesOpts.length),
                pick[k]'(by simp [framesOpts] at hk; omega) ∈ framesOpts[k] := fun k hk => by
              have hkf : k < activeInfo.length := by simpa [framesOpts] using hk
              have hkp : k < paired.length := by
                have := hkf; rw [← hpaired_fst, List.length_map] at this; exact this
              simp only [framesOpts, List.getElem_map, pick]
              have hmem_p : paired[k] ∈ paired := List.getElem_mem hkp
              have hfst : paired[k].1 = activeInfo[k] := by
                have := congrArg (fun L => L[k]?) hpaired_fst
                simp only [List.getElem?_map, List.getElem?_eq_getElem hkf,
                  List.getElem?_eq_getElem hkp] at this
                exact Option.some.inj (by simpa using this)
              simpa [hfst] using (hpaired_spec _ hmem_p).1
            obtain ⟨choices, hchoices_mem, hflat1, hflat21, hflat22⟩ :=
              mem_listProduct_filter_singleton_nil framesOpts pick (by simp [framesOpts, hpick_len]) hmem_opts
            let pR : RunPoly := choices.flatMap (·.1)
            let qR : RunPoly := choices.flatMap (·.2.1)
            let codeR : List (List ℕ) := choices.flatMap (·.2.2)
            have hpR_eq_pair : pR = paired.flatMap (fun ab => ab.2.1) := by
              dsimp only [pR]; rw [hflat1]; simp [pick, List.flatMap_map]
            have hqR_eq_pair : qR = paired.flatMap (fun ab => ab.2.2.1) := by
              dsimp only [qR]; rw [hflat21]; simp [pick, List.flatMap_map]
            have hcodeR_eq_pair : codeR = paired.flatMap (fun ab => ab.2.2.2) := by
              dsimp only [codeR]; rw [hflat22]; simp [pick, List.flatMap_map]
            have hpR_keys : ∀ x ∈ pR, x.1.length = rank + 1 := fun x hx => by
              rw [hpR_eq_pair, List.mem_flatMap] at hx
              rcases hx with ⟨ab, hab, hx_ab⟩
              obtain ⟨i, j, hxeq⟩ := (hpaired_spec ab hab).2.1 x hx_ab
              have hmb := hm_bounds ab.1.1 (List.mem_map.mpr ⟨ab.1, hpaired_fst ▸ List.mem_map.mpr ⟨ab, hab, rfl⟩, rfl⟩)
              rw [hxeq]; simp only [List.length_append, List.length_cons, List.length_nil]; rw [hmb.1]; omega
            have hqR_keys : ∀ y ∈ qR, y.1.length = rank + 1 := fun y hy => by
              rw [hqR_eq_pair, List.mem_flatMap] at hy
              rcases hy with ⟨ab, hab, hy_ab⟩
              obtain ⟨i, j, hyeq⟩ := (hpaired_spec ab hab).2.2.1 y hy_ab
              have hmb := hm_bounds ab.1.1 (List.mem_map.mpr ⟨ab.1, hpaired_fst ▸ List.mem_map.mpr ⟨ab, hab, rfl⟩, rfl⟩)
              rw [hyeq]; simp only [List.length_append, List.length_cons, List.length_nil]; rw [hmb.1]; omega
            have hcodeR_C : ∀ rs ∈ codeR, runsWord rs ∈ C := fun rs hrs => by
              rw [hcodeR_eq_pair, List.mem_flatMap] at hrs
              rcases hrs with ⟨ab, hab, hrs_ab⟩
              exact (hpaired_spec ab hab).2.2.2.2.2 rs hrs_ab
            have hnd_p : (paired.map fun ab => ab.1.1).Nodup := by
              have h1 : (paired.map fun ab => ab.1.1) = mids := by
                dsimp only [mids]
                simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hpaired_fst
              rw [h1]; exact hm_nd
            have hpR_match_mid : ∀ mid ∈ mids, ∀ i j,
                rpCoeff pR (i :: mid ++ [j]) = (aLayer P rank).coeff (runsWord (i :: mid ++ [j])) := by
              intro mid hmid i j
              have hmid_p : mid ∈ (paired.map fun ab => ab.1).map Prod.fst := by rw [hpaired_fst]; exact hmid
              rw [List.mem_map] at hmid_p
              rcases hmid_p with ⟨a, ha_m, rfl⟩
              rw [List.mem_map] at ha_m
              rcases ha_m with ⟨ab, hab, rfl⟩
              rw [hpR_eq_pair, rpCoeff_flatMap_mid_dist paired (fun p => p.2.1) (fun p => p.1.1)
                (fun p hp => (hpaired_spec p hp).2.1) ab hab hnd_p i j]
              exact (hpaired_spec ab hab).2.2.2.1 i j
            have hqR_match_mid : ∀ mid ∈ mids, ∀ i j,
                rpCoeff qR (i :: mid ++ [j]) = (aLayer Q rank).coeff (runsWord (i :: mid ++ [j])) := by
              intro mid hmid i j
              have hmid_p : mid ∈ (paired.map fun ab => ab.1).map Prod.fst := by rw [hpaired_fst]; exact hmid
              rw [List.mem_map] at hmid_p
              rcases hmid_p with ⟨a, ha_m, rfl⟩
              rw [List.mem_map] at ha_m
              rcases ha_m with ⟨ab, hab, rfl⟩
              rw [hqR_eq_pair, rpCoeff_flatMap_mid_dist paired (fun p => p.2.2.1) (fun p => p.1.1)
                (fun p hp => (hpaired_spec p hp).2.2.1) ab hab hnd_p i j]
              exact (hpaired_spec ab hab).2.2.2.2.1 i j
            have hinact : ∀ (mid : List ℕ), mid.length = rank - 1 → mid ∉ mids →
                ∀ i j, P.coeff (runsWord (i :: mid ++ [j])) = 0 ∧ Q.coeff (runsWord (i :: mid ++ [j])) = 0 := by
              intro mid hmid_len hnot
              have hmid_pos : 0 < mid.sum := by
                by_contra hz
                have hz0 : mid.sum = 0 := by omega
                have hrep : mid = List.replicate (rank - 1) 0 := List.eq_replicate_iff.mpr
                  ⟨hmid_len, fun x hx => Nat.eq_zero_of_le_zero (by simpa using (List.le_sum_of_mem hx).trans hz0.le)⟩
                exact hnot (hrep ▸ hzero_mem)
              have hkn0 : ∀ i j, pairCoeff (knownForMid pastP pastQ rank mid) (i, j) = 0 := fun i j => by
                rw [pairCoeff_knownForMid_eq_rpCoeff_knownRaw pastP pastQ rank hrank mid hmid_len
                  hp_keys_getD hq_keys_getD i j]
                have hfilt_eq : (known.filter fun (k, _) => !(decide (midOfRuns k ∈ mids))) =
                    (known.filter fun x => !(decide (midOfRuns x.1 ∈ mids))) := rfl
                have hkn_emp' : (rpNorm (known.filter fun x => !(decide (midOfRuns x.1 ∈ mids)))).isEmpty = true := by
                  rw [← hfilt_eq]; exact hkn_emp
                have hk_zero := rpNorm_isEmpty_coeff_zero hkn_emp' (i :: mid ++ [j])
                rw [rpCoeff_filter_key known (fun k => !(decide (midOfRuns k ∈ mids)))] at hk_zero
                have hnot_b : (!(decide (midOfRuns (i :: mid ++ [j]) ∈ mids))) = true := by
                  rw [midOfRuns_cons_mid_snoc]; simp [hnot]
                rw [ite_eq_left hnot_b] at hk_zero
                exact hk_zero
              exact inactive_mid_zero mode hC hCfin hPp hQp hP0 hQ0 heq hd he rank hrank
                pastP pastQ hpLen hqLen hp0 hq0 hp_keys_getD hq_keys_getD hpMatch hqMatch
                mid hmid_len hmid_pos hkn0
            have hpR_eval : aLayer P rank = rpEval pR := by
              ext w
              by_cases haw : aCount w = rank
              · have hlen := wordToRuns_length w
                rw [haw] at hlen
                have hw_ne := wordToRuns_ne_nil w
                cases hrs : wordToRuns w with
                | nil => exact absurd hrs hw_ne
                | cons i rest =>
                  have hw' : w = runsWord (i :: rest) := by rw [← runsWord_wordToRuns w, hrs]
                  have hrest_ne : rest ≠ [] := by intro h; simp [hrs, h] at hlen; omega
                  have hrest_dec := list_dropLast_append_getLast_ne_nil rest hrest_ne
                  let mid := rest.dropLast
                  let j := rest.getLast!
                  have hmid_len : mid.length = rank - 1 := by
                    simp [mid, List.length_dropLast]; rw [hrs, List.length_cons] at hlen; omega
                  have hw'' : w = runsWord (i :: mid ++ [j]) := by
                    rw [List.cons_append]; dsimp only [mid, j]; rw [hrest_dec]; exact hw'
                  rw [hw'']
                  simp only [List.cons_append]
                  rw [rpEval_coeff_runsWord pR (fun x hx => by
                    intro h0; have := hpR_keys x hx; simp [h0] at this) i (mid ++ [j])]
                  by_cases hm : mid ∈ mids
                  · simpa only [List.cons_append] using (hpR_match_mid mid hm i j).symm
                  · have hzero := (hinact mid hmid_len hm i j).1
                    have ha_eq : aCount (runsWord (i :: mid ++ [j])) = rank := by
                      rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]; omega
                    rw [List.cons_append] at ha_eq hzero
                    rw [aLayer_coeff, ite_eq_left ha_eq, hzero]
                    have hnot_p : mid ∉ paired.map (fun p => p.1.1) := by
                      have : paired.map (fun p => p.1.1) = mids := by
                        dsimp only [mids]
                        simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hpaired_fst
                      rwa [this]
                    have h0_rp := rpCoeff_flatMap_not_mem_mid paired (fun p => p.2.1) (fun p => p.1.1)
                      (fun p hp => (hpaired_spec p hp).2.1) hnot_p i j
                    rw [← hpR_eq_pair] at h0_rp
                    simpa only [List.cons_append] using h0_rp.symm
              · rw [aLayer_coeff, ite_eq_right haw, rpEval_coeff_ne_aCount pR hpR_keys haw]
            have hqR_eval : aLayer Q rank = rpEval qR := by
              ext w
              by_cases haw : aCount w = rank
              · have hlen := wordToRuns_length w
                rw [haw] at hlen
                have hw_ne := wordToRuns_ne_nil w
                cases hrs : wordToRuns w with
                | nil => exact absurd hrs hw_ne
                | cons i rest =>
                  have hw' : w = runsWord (i :: rest) := by rw [← runsWord_wordToRuns w, hrs]
                  have hrest_ne : rest ≠ [] := by intro h; simp [hrs, h] at hlen; omega
                  have hrest_dec := list_dropLast_append_getLast_ne_nil rest hrest_ne
                  let mid := rest.dropLast
                  let j := rest.getLast!
                  have hmid_len : mid.length = rank - 1 := by
                    simp [mid, List.length_dropLast]; rw [hrs, List.length_cons] at hlen; omega
                  have hw'' : w = runsWord (i :: mid ++ [j]) := by
                    rw [List.cons_append]; dsimp only [mid, j]; rw [hrest_dec]; exact hw'
                  rw [hw'']
                  simp only [List.cons_append]
                  rw [rpEval_coeff_runsWord qR (fun y hy => by
                    intro h0; have := hqR_keys y hy; simp [h0] at this) i (mid ++ [j])]
                  by_cases hm : mid ∈ mids
                  · simpa only [List.cons_append] using (hqR_match_mid mid hm i j).symm
                  · have hzero := (hinact mid hmid_len hm i j).2
                    have ha_eq : aCount (runsWord (i :: mid ++ [j])) = rank := by
                      rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]; omega
                    rw [List.cons_append] at ha_eq hzero
                    rw [aLayer_coeff, ite_eq_left ha_eq, hzero]
                    have hnot_q : mid ∉ paired.map (fun p => p.1.1) := by
                      have : paired.map (fun p => p.1.1) = mids := by
                        dsimp only [mids]
                        simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hpaired_fst
                      rwa [this]
                    have h0_rp := rpCoeff_flatMap_not_mem_mid paired (fun p => p.2.2.1) (fun p => p.1.1)
                      (fun p hp => (hpaired_spec p hp).2.2.1) hnot_q i j
                    rw [← hqR_eq_pair] at h0_rp
                    simpa only [List.cons_append] using h0_rp.symm
              · rw [aLayer_coeff, ite_eq_right haw, rpEval_coeff_ne_aCount qR hqR_keys haw]
            let pastPNeg := pastP.any fun layer => layer.any fun (rs, _) => rpCoeff layer rs < 0 && rs.sum == mode.d - 1
            let pastQNeg := pastQ.any fun layer => layer.any fun (rs, _) => rpCoeff layer rs < 0 && rs.sum == mode.e - 1
            let pastPTops := pastP.flatMap fun layer =>
              layer.filterMap fun (rs, _) => if rpCoeff layer rs != 0 && rs.sum == mode.d then some rs else none
            let pastQTops := pastQ.flatMap fun layer =>
              layer.filterMap fun (rs, _) => if rpCoeff layer rs != 0 && rs.sum == mode.e then some rs else none
            have hpNeg_past : pastPNeg = true → ∃ u, bCount u = mode.d - 1 ∧ P.coeff u < 0 := by
              intro hpn
              simp only [pastPNeg, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpn
              rcases hpn with ⟨layer, hlayer, ⟨rs, c'⟩, hrs_mem, hlt, hsum⟩
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hlayer
              have hkr : k < rank := hpLen ▸ hk
              have hlen := hpKeys k hkr (rs, c') hrs_mem
              have hne : rs ≠ [] := fun h => by simp [h] at hlen
              refine ⟨runsWord rs, by rw [bCount_runsWord, hsum], ?_⟩
              have hcoeff : (aLayer P k).coeff (runsWord rs) = rpCoeff (pastP[k]) rs := by
                rw [hpMatch k hkr]
                cases rs with
                | nil => exact absurd rfl hne
                | cons u us =>
                  exact rpEval_coeff_runsWord _ (fun z hz => by
                    intro h0; have := hpKeys k hkr z hz; simp [h0] at this) u us
              have ha : aCount (runsWord rs) = k := by
                cases rs with
                | nil => exact absurd rfl hne
                | cons u us => rw [aCount_runsWord]; simp at hlen; omega
              rw [aLayer_coeff, ite_eq_left ha] at hcoeff
              rw [hcoeff]; exact hlt
            have hqNeg_past : pastQNeg = true → ∃ v, bCount v = mode.e - 1 ∧ Q.coeff v < 0 := by
              intro hqn
              simp only [pastQNeg, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqn
              rcases hqn with ⟨layer, hlayer, ⟨rs, c'⟩, hrs_mem, hlt, hsum⟩
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hlayer
              have hkr : k < rank := hqLen ▸ hk
              have hlen := hqKeys k hkr (rs, c') hrs_mem
              have hne : rs ≠ [] := fun h => by simp [h] at hlen
              refine ⟨runsWord rs, by rw [bCount_runsWord, hsum], ?_⟩
              have hcoeff : (aLayer Q k).coeff (runsWord rs) = rpCoeff (pastQ[k]) rs := by
                rw [hqMatch k hkr]
                cases rs with
                | nil => exact absurd rfl hne
                | cons u us =>
                  exact rpEval_coeff_runsWord _ (fun z hz => by
                    intro h0; have := hqKeys k hkr z hz; simp [h0] at this) u us
              have ha : aCount (runsWord rs) = k := by
                cases rs with
                | nil => exact absurd rfl hne
                | cons u us => rw [aCount_runsWord]; simp at hlen; omega
              rw [aLayer_coeff, ite_eq_left ha] at hcoeff
              rw [hcoeff]; exact hlt
            have hpR_top_d : ∀ rs ∈ pR.filterMap (fun (rs, _) =>
                  if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none),
                rs ≠ [] ∧ rs.sum = mode.d ∧ P.coeff (runsWord rs) ≠ 0 := by
              intro rs hrs
              simp only [List.mem_filterMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hrs
              rcases hrs with ⟨⟨rs', c'⟩, hrs_mem, hif⟩
              dsimp only at hif
              by_cases hc : rpCoeff pR rs' ≠ 0 ∧ rs'.sum = mode.d
              · rw [ite_eq_left hc] at hif
                injection hif with hrs_eq
                subst rs'
                have hlen := hpR_keys (rs, c') hrs_mem
                have hne : rs ≠ [] := fun h => by simp [h] at hlen
                refine ⟨hne, hc.2, ?_⟩
                have hcoeff : (aLayer P rank).coeff (runsWord rs) = rpCoeff pR rs := by
                  rw [hpR_eval]
                  cases rs with
                  | nil => exact absurd rfl hne
                  | cons u us =>
                    exact rpEval_coeff_runsWord _ (fun z hz => by
                      intro h0; have := hpR_keys z hz; simp [h0] at this) u us
                have ha : aCount (runsWord rs) = rank := by
                  cases rs with
                  | nil => exact absurd rfl hne
                  | cons u us => rw [aCount_runsWord]; simp at hlen; omega
                rw [aLayer_coeff, ite_eq_left ha] at hcoeff
                rw [hcoeff]; exact hc.1
              · rw [ite_eq_right hc] at hif; cases hif
            have hqR_top_e : ∀ rs ∈ qR.filterMap (fun (rs, _) =>
                  if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none),
                rs ≠ [] ∧ rs.sum = mode.e ∧ Q.coeff (runsWord rs) ≠ 0 := by
              intro rs hrs
              simp only [List.mem_filterMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hrs
              rcases hrs with ⟨⟨rs', c'⟩, hrs_mem, hif⟩
              dsimp only at hif
              by_cases hc : rpCoeff qR rs' ≠ 0 ∧ rs'.sum = mode.e
              · rw [ite_eq_left hc] at hif
                injection hif with hrs_eq
                subst rs'
                have hlen := hqR_keys (rs, c') hrs_mem
                have hne : rs ≠ [] := fun h => by simp [h] at hlen
                refine ⟨hne, hc.2, ?_⟩
                have hcoeff : (aLayer Q rank).coeff (runsWord rs) = rpCoeff qR rs := by
                  rw [hqR_eval]
                  cases rs with
                  | nil => exact absurd rfl hne
                  | cons u us =>
                    exact rpEval_coeff_runsWord _ (fun z hz => by
                      intro h0; have := hqR_keys z hz; simp [h0] at this) u us
                have ha : aCount (runsWord rs) = rank := by
                  cases rs with
                  | nil => exact absurd rfl hne
                  | cons u us => rw [aCount_runsWord]; simp at hlen; omega
                rw [aLayer_coeff, ite_eq_left ha] at hcoeff
                rw [hcoeff]; exact hc.1
              · rw [ite_eq_right hc] at hif; cases hif
            have hchildren : ∀ (combos : List (List (RunPoly × RunPoly × List (List ℕ))))
                (cs : List ChildAction),
                (∀ c ∈ cs, childActionSize c < childActionSize.flowTreeSize (.branch activeInfo children)) →
                choices ∈ combos →
                checkFlowChildren mode rank pastP pastQ partialWords pastPNeg pastQNeg pastPTops pastQTops
                  combos cs = true → False := by
              intro combos
              induction combos with
              | nil => intro _ _ hc; simp at hc
              | cons c cs_rem ihc =>
                intro cs hsz_cs hc_mem hchk
                cases cs with
                | nil => simp [checkFlowChildren] at hchk
                | cons child childrenRest =>
                  rw [checkFlowChildren_cons_cons] at hchk
                  dsimp only at hchk
                  rw [Bool.and_eq_true] at hchk
                  rcases List.mem_cons.mp hc_mem with rfl | hc_rest
                  · have hok := hchk.1
                    cases child with
                    | prunePenult =>
                      dsimp only at hok
                      rw [Bool.and_eq_true] at hok
                      have hPu : ∃ u, bCount u = bDeg P - 1 ∧ P.coeff u < 0 := by
                        rw [hd]
                        rcases Bool.or_eq_true_iff.mp hok.1 with h1 | h2
                        · exact hpNeg_past h1
                        · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
                          rcases h2 with ⟨⟨rs, c'⟩, hrs_mem, hlt, hsum⟩
                          have hlen := hpR_keys (rs, c') hrs_mem
                          have hne : rs ≠ [] := fun h => by simp [h] at hlen
                          refine ⟨runsWord rs, by rw [bCount_runsWord, hsum], ?_⟩
                          have hcoeff : (aLayer P rank).coeff (runsWord rs) = rpCoeff pR rs := by
                            rw [hpR_eval]
                            cases rs with
                            | nil => exact absurd rfl hne
                            | cons u us =>
                              exact rpEval_coeff_runsWord _ (fun z hz => by
                                intro h0; have := hpR_keys z hz; simp [h0] at this) u us
                          have ha : aCount (runsWord rs) = rank := by
                            cases rs with
                            | nil => exact absurd rfl hne
                            | cons u us => rw [aCount_runsWord]; simp at hlen; omega
                          rw [aLayer_coeff, ite_eq_left ha] at hcoeff
                          rw [hcoeff]; exact hlt
                      have hQv : ∃ v, bCount v = bDeg Q - 1 ∧ Q.coeff v < 0 := by
                        rw [he]
                        rcases Bool.or_eq_true_iff.mp hok.2 with h1 | h2
                        · exact hqNeg_past h1
                        · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
                          rcases h2 with ⟨⟨rs, c'⟩, hrs_mem, hlt, hsum⟩
                          have hlen := hqR_keys (rs, c') hrs_mem
                          have hne : rs ≠ [] := fun h => by simp [h] at hlen
                          refine ⟨runsWord rs, by rw [bCount_runsWord, hsum], ?_⟩
                          have hcoeff : (aLayer Q rank).coeff (runsWord rs) = rpCoeff qR rs := by
                            rw [hqR_eval]
                            cases rs with
                            | nil => exact absurd rfl hne
                            | cons u us =>
                              exact rpEval_coeff_runsWord _ (fun z hz => by
                                intro h0; have := hqR_keys z hz; simp [h0] at this) u us
                          have ha : aCount (runsWord rs) = rank := by
                            cases rs with
                            | nil => exact absurd rfl hne
                            | cons u us => rw [aCount_runsWord]; simp at hlen; omega
                          rw [aLayer_coeff, ite_eq_left ha] at hcoeff
                          rw [hcoeff]; exact hlt
                      have hd1 : 1 ≤ bDeg P := hd ▸ flowMode_d_pos mode
                      have he1 : 1 ≤ bDeg Q := he ▸ flowMode_e_pos mode
                      exact penultimate_layer_alternative hC hCfin hPp hQp hP0 hQ0 heq hd1 he1 ⟨hPu, hQv⟩
                    | pruneUD xs ys =>
                      dsimp only at hok
                      have hncode := not_isCode_of_verifyUDFail hok
                      apply hncode
                      refine isCode_subset_here hC.isCode fun w hw => ?_
                      rcases mem_dedupAppend hw with hw_p | hw_e
                      · exact hpartC w hw_p
                      · rcases List.mem_append.mp hw_e with hw_code | hw_forced
                        · simp only [List.mem_map] at hw_code
                          rcases hw_code with ⟨rs, hrs, rfl⟩
                          exact hcodeR_C rs hrs
                        · simp only [List.mem_flatMap, List.mem_map] at hw_forced
                          rcases hw_forced with ⟨rs1, hrs1, rs2, hrs2, rfl⟩
                          refine pTops_forcedWords_in_C mode hC hCfin hPp hQp hP0 hQ0 heq hd he _ _ ?_ ?_ rs1 hrs1 rs2 hrs2
                          · intro rs hrs
                            rcases List.mem_append.mp hrs with h1 | h2
                            · exact hpTops_past rs h1
                            · exact hpR_top_d rs h2
                          · intro rs hrs
                            rcases List.mem_append.mp hrs with h1 | h2
                            · exact hqTops_past rs h1
                            · exact hqR_top_e rs h2
                    | step sub =>
                      dsimp only at hok
                      let newP := pastP ++ [pR]
                      let newQ := pastQ ++ [qR]
                      let pTops := pastPTops ++ pR.filterMap fun (rs, _) =>
                        if rpCoeff pR rs != 0 && rs.sum == mode.d then some rs else none
                      let qTops := pastQTops ++ qR.filterMap fun (rs, _) =>
                        if rpCoeff qR rs != 0 && rs.sum == mode.e then some rs else none
                      let forcedWords := pTops.flatMap fun rs1 => qTops.map fun rs2 => runsWord (mergeRuns 1 rs1 rs2)
                      let codeWords := codeR.map runsWord
                      let newPartial := dedupAppend partialWords (codeWords ++ forcedWords)
                      have hnewC : ∀ w ∈ newPartial, w ∈ C := by
                        intro w hw
                        rcases mem_dedupAppend hw with hw_p | hw_e
                        · exact hpartC w hw_p
                        · rcases List.mem_append.mp hw_e with hw_code | hw_forced
                          · simp only [codeWords, List.mem_map] at hw_code
                            rcases hw_code with ⟨rs, hrs, rfl⟩
                            exact hcodeR_C rs hrs
                          · simp only [forcedWords, List.mem_flatMap, List.mem_map] at hw_forced
                            rcases hw_forced with ⟨rs1, hrs1, rs2, hrs2, rfl⟩
                            refine pTops_forcedWords_in_C mode hC hCfin hPp hQp hP0 hQ0 heq hd he pTops qTops ?_ ?_ rs1 hrs1 rs2 hrs2
                            · intro rs hrs
                              rcases List.mem_append.mp hrs with h1 | h2
                              · exact hpTops_past rs h1
                              · exact hpR_top_d rs h2
                            · intro rs hrs
                              rcases List.mem_append.mp hrs with h1 | h2
                              · exact hqTops_past rs h1
                              · exact hqR_top_e rs h2
                      have hsz_sub : childActionSize.flowTreeSize sub < n := by
                        have hc_sz := hsz_cs (.step sub) List.mem_cons_self
                        unfold childActionSize at hc_sz
                        omega
                      have hp_new_len : newP.length = rank + 1 := by simp only [newP, List.length_append, List.length_singleton, hpLen]
                      have hq_new_len : newQ.length = rank + 1 := by simp only [newQ, List.length_append, List.length_singleton, hqLen]
                      have hp0_new : newP.getD 0 [] = (initPastP mode).getD 0 [] := by
                        simp only [newP, List.getD, List.getElem?_append_left (by omega : 0 < pastP.length)]
                        exact hp0
                      have hq0_new : newQ.getD 0 [] = (initPastQ mode).getD 0 [] := by
                        simp only [newQ, List.getD, List.getElem?_append_left (by omega : 0 < pastQ.length)]
                        exact hq0
                      refine ih (childActionSize.flowTreeSize sub) hsz_sub (rank + 1) (by omega)
                        newP newQ newPartial hp_new_len hq_new_len hp0_new hq0_new
                        ?_ ?_ ?_ ?_ hnewC sub le_rfl hok
                      · intro k hk x hx
                        by_cases hkr : k < rank
                        · rw [show newP[k] = pastP[k]'(by omega) from List.getElem_append_left (by omega)] at hx
                          exact hpKeys k hkr x hx
                        · have hk_eq : k = rank := by omega
                          subst k
                          rw [show newP[rank] = pR by simp only [newP, List.getElem_append_right hpLen.le, hpLen, Nat.sub_self, List.getElem_cons_zero]] at hx
                          exact hpR_keys x hx
                      · intro k hk y hy
                        by_cases hkr : k < rank
                        · rw [show newQ[k] = pastQ[k]'(by omega) from List.getElem_append_left (by omega)] at hy
                          exact hqKeys k hkr y hy
                        · have hk_eq : k = rank := by omega
                          subst k
                          rw [show newQ[rank] = qR by simp only [newQ, List.getElem_append_right hqLen.le, hqLen, Nat.sub_self, List.getElem_cons_zero]] at hy
                          exact hqR_keys y hy
                      · intro k hk
                        by_cases hkr : k < rank
                        · rw [show newP[k] = pastP[k]'(by omega) from List.getElem_append_left (by omega)]
                          exact hpMatch k hkr
                        · have hk_eq : k = rank := by omega
                          subst k
                          rw [show newP[rank] = pR by simp only [newP, List.getElem_append_right hpLen.le, hpLen, Nat.sub_self, List.getElem_cons_zero]]
                          exact hpR_eval
                      · intro k hk
                        by_cases hkr : k < rank
                        · rw [show newQ[k] = pastQ[k]'(by omega) from List.getElem_append_left (by omega)]
                          exact hqMatch k hkr
                        · have hk_eq : k = rank := by omega
                          subst k
                          rw [show newQ[rank] = qR by simp only [newQ, List.getElem_append_right hqLen.le, hqLen, Nat.sub_self, List.getElem_cons_zero]]
                          exact hqR_eval
                  · exact ihc childrenRest (fun c hc => hsz_cs c (List.mem_cons_of_mem _ hc)) hc_rest hchk.2
            exact hchildren _ children (fun c hc =>
              childActionSize_lt_branch activeInfo children hc)
              hchoices_mem hcheck
          · rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr hdis_all]; decide)] at hcheck; cases hcheck
        · rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr hpre]; decide)] at hcheck; cases hcheck
  exact hmain (childActionSize.flowTreeSize tree) rank hrank pastP pastQ partialWords
    hpLen hqLen hp0 hq0 hpKeys hqKeys hpMatch hqMatch hpartC tree (le_rfl) hcheck

end CertificateChecker

section Eliminations

theorem cap3_m2_impossible
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 1) : False := by
  let _ := hCap
  have hcap3 : ∀ w ∈ C, bCount w ≤ 3 := by
    intro w hw
    by_contra hlt
    have hC0 : (bLayer (FPS.char C : FPS AB ℤ) (bCount w)).coeff w = 0 := by
      rw [(bLayer_top_eq hCfin hPp hQp heq).2 (bCount w) (by omega), zero_coeff]
    rw [bLayer_coeff, ite_eq_left rfl, FPS.char_coeff_mem hw] at hC0
    omega
  obtain ⟨hm2, hpairs, _, _, hP0_eq, hQ0_eq, hP1_eq, hQ1_eq⟩ :=
    cap3_m2_classification hC hCfin hX2 hcap3 hPp hQp hP0 hQ0 heq
  obtain ⟨m, _, _, _, hm_uniq, _, hij_iff, _⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hcap3
  have hm_eq : 2 = m := hm_uniq 2 (by decide) hm2
  subst hm_eq
  have hbbab : [AB.b, AB.b, AB.a, AB.b] ∈ C := by
    have := (hij_iff (2, 1)).mpr (by rw [hpairs]; simp)
    simpa [bayonetWord] using this
  refine checkFlowTree_sound .cap3 hC hCfin hcap3 hPp hQp hP0 hQ0 heq hd he 2 (le_refl 2)
    (initPastP .cap3) (initPastQ .cap3) (initPartial .cap3) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ certCap3 certCap3_valid
  · intro k hk x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastP] at hx; rcases hx with rfl | rfl <;> rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastP] at hx; subst hx; rfl
  · intro k hk y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastQ] at hy; subst hy; rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastQ] at hy; subst hy; rfl
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastP, rpEval, runsWord, List.replicate_succ] using hP0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastP, rpEval, runsWord] using hP1_eq
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastQ, rpEval, runsWord] using hQ0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastQ, rpEval, runsWord] using hQ1_eq
  · intro w hw
    simp only [initPartial, seedM2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hwX | rfl | rfl
    · exact hX2 w hwX
    · exact hm2
    · exact hbbab

theorem cap4_m4_impossible
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    (hb4 : List.replicate 4 AB.b ∈ C) : False := by
  obtain ⟨P, Q, hPp, hQp, hP0, hQ0, heq⟩ := reutenauer_factorization_fps hC hCfin
  obtain ⟨hpairs, hd, he, hP0_eq, hQ0_eq, hP1_eq, hQ1_eq⟩ :=
    cap4_m4_classification hC hCfin hX2 hCap hb4 hPp hQp hP0 hQ0 heq
  obtain ⟨m, _, _, _, hm_uniq, _, hij_iff, _⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hCap
  have hm_eq : 4 = m := hm_uniq 4 (by decide) hb4
  subst hm_eq
  have habbb : [AB.a, AB.b, AB.b, AB.b] ∈ C := by
    have := (hij_iff (0, 3)).mpr (by rw [hpairs]; simp)
    simpa [bayonetWord] using this
  have hbabb : [AB.b, AB.a, AB.b, AB.b] ∈ C := by
    have := (hij_iff (1, 2)).mpr (by rw [hpairs]; simp)
    simpa [bayonetWord] using this
  have hbbab : [AB.b, AB.b, AB.a, AB.b] ∈ C := by
    have := (hij_iff (2, 1)).mpr (by rw [hpairs]; simp)
    simpa [bayonetWord] using this
  refine checkFlowTree_sound .m4 hC hCfin hCap hPp hQp hP0 hQ0 heq hd he 2 (le_refl 2)
    (initPastP .m4) (initPastQ .m4) (initPartial .m4) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ certCap4M4 certCap4M4_valid
  · intro k hk x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastP] at hx; rcases hx with rfl | rfl <;> rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastP] at hx; subst hx; rfl
  · intro k hk y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastQ] at hy; rcases hy with rfl | rfl <;> rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastQ] at hy; subst hy; rfl
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastP, rpEval, runsWord, List.replicate_succ] using hP0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastP, rpEval, runsWord] using hP1_eq
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastQ, rpEval, runsWord, List.replicate_succ] using hQ0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastQ, rpEval, runsWord] using hQ1_eq
  · intro w hw
    simp only [initPartial, seedM4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hwX | rfl | rfl | rfl | rfl
    · exact hX2 w hwX
    · exact hb4
    · exact habbb
    · exact hbabb
    · exact hbbab

theorem cap4_m2_branchB_impossible
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    (hm2 : List.replicate 2 AB.b ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 2) (he : bDeg Q = 1)
    (hP0_eq : aLayer P 0 = 1 + FPS.single [AB.b] 1) (hQ0_eq : aLayer Q 0 = 1)
    (hP1_eq : aLayer P 1 = FPS.single [AB.b, AB.b, AB.a] 1)
    (hQ1_eq : aLayer Q 1 = FPS.single [AB.a] 1) : False := by
  have hsum3 : bDeg P + bDeg Q = 3 := by omega
  obtain ⟨hpairs, _⟩ :=
    cap4_m2_branches_of_sum_eq_3 hC hCfin hX2 hCap hm2 hPp hQp hP0 hQ0 heq hsum3
  obtain ⟨m, _, _, _, hm_uniq, _, hij_iff, _⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hCap
  have hm_eq : 2 = m := hm_uniq 2 (by decide) hm2
  subst hm_eq
  have hbbab : [AB.b, AB.b, AB.a, AB.b] ∈ C := by
    have := (hij_iff (2, 1)).mpr (by rw [hpairs]; simp)
    simpa [bayonetWord] using this
  refine checkFlowTree_sound .branchB hC hCfin hCap hPp hQp hP0 hQ0 heq hd he 2 (le_refl 2)
    (initPastP .branchB) (initPastQ .branchB) (initPartial .branchB) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ certBranchB certBranchB_valid
  · intro k hk x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastP] at hx; rcases hx with rfl | rfl <;> rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastP] at hx; subst hx; rfl
  · intro k hk y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastQ] at hy; subst hy; rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastQ] at hy; subst hy; rfl
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastP, rpEval, runsWord, List.replicate_succ] using hP0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastP, rpEval, runsWord, List.replicate_succ] using hP1_eq
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastQ, rpEval, runsWord] using hQ0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastQ, rpEval, runsWord] using hQ1_eq
  · intro w hw
    simp only [initPartial, seedM2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hwX | rfl | rfl
    · exact hX2 w hwX
    · exact hm2
    · exact hbbab

theorem cap4_m2_branchD_impossible
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    (hm2 : List.replicate 2 AB.b ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 2)
    (hP0_eq : aLayer P 0 = 1) (hQ0_eq : aLayer Q 0 = 1 + FPS.single [AB.b] 1)
    (hP1_eq : aLayer P 1 = 0)
    (hQ1_eq : aLayer Q 1 = FPS.single [AB.a] 1 + FPS.single [AB.a, AB.b] 1 +
      FPS.single [AB.b, AB.a, AB.b] 1) : False := by
  have hsum3 : bDeg P + bDeg Q = 3 := by omega
  obtain ⟨hpairs, _⟩ :=
    cap4_m2_branches_of_sum_eq_3 hC hCfin hX2 hCap hm2 hPp hQp hP0 hQ0 heq hsum3
  obtain ⟨m, _, _, _, hm_uniq, _, hij_iff, _⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hCap
  have hm_eq : 2 = m := hm_uniq 2 (by decide) hm2
  subst hm_eq
  have hbbab : [AB.b, AB.b, AB.a, AB.b] ∈ C := by
    have := (hij_iff (2, 1)).mpr (by rw [hpairs]; simp)
    simpa [bayonetWord] using this
  refine checkFlowTree_sound .branchD hC hCfin hCap hPp hQp hP0 hQ0 heq hd he 2 (le_refl 2)
    (initPastP .branchD) (initPastQ .branchD) (initPartial .branchD) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ certBranchD certBranchD_valid
  · intro k hk x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastP] at hx; subst hx; rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastP] at hx
  · intro k hk y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastQ] at hy; rcases hy with rfl | rfl <;> rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastQ] at hy; rcases hy with rfl | rfl | rfl <;> rfl
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastP, rpEval, runsWord] using hP0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastP, rpEval] using hP1_eq
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastQ, rpEval, runsWord, List.replicate_succ] using hQ0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastQ, rpEval, runsWord, add_assoc] using hQ1_eq
  · intro w hw
    simp only [initPartial, seedM2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hwX | rfl | rfl
    · exact hX2 w hwX
    · exact hm2
    · exact hbbab

theorem cap4_m2_branchA_impossible
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    (hm2 : List.replicate 2 AB.b ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 2) (he : bDeg Q = 1)
    (hP0_eq : aLayer P 0 = 1 + FPS.single [AB.b] 1) (hQ0_eq : aLayer Q 0 = 1)
    (hP1_eq : aLayer P 1 = FPS.single [AB.a] 1)
    (hQ1_eq : aLayer Q 1 = FPS.single [AB.a, AB.b] 1) : False := by
  have hsum3 : bDeg P + bDeg Q = 3 := by omega
  obtain ⟨hpairs, _⟩ :=
    cap4_m2_branches_of_sum_eq_3 hC hCfin hX2 hCap hm2 hPp hQp hP0 hQ0 heq hsum3
  obtain ⟨m, _, _, _, hm_uniq, _, hij_iff, _⟩ :=
    exists_b_power_and_oneAPairs hC hCfin hX2 hCap
  have hm_eq : 2 = m := hm_uniq 2 (by decide) hm2
  subst hm_eq
  have hbbab : [AB.b, AB.b, AB.a, AB.b] ∈ C := by
    have := (hij_iff (2, 1)).mpr (by rw [hpairs]; simp)
    simpa [bayonetWord] using this
  refine checkFlowTree_sound .branchA hC hCfin hCap hPp hQp hP0 hQ0 heq hd he 2 (le_refl 2)
    (initPastP .branchA) (initPastQ .branchA) (initPartial .branchA) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ certBranchA certBranchA_valid
  · intro k hk x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastP] at hx; rcases hx with rfl | rfl <;> rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastP] at hx; subst hx; rfl
  · intro k hk y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simp [initPastQ] at hy; subst hy; rfl
    · obtain rfl : k = 1 := by omega
      simp [initPastQ] at hy; subst hy; rfl
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastP, rpEval, runsWord, List.replicate_succ] using hP0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastP, rpEval, runsWord] using hP1_eq
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      simpa [initPastQ, rpEval, runsWord] using hQ0_eq
    · obtain rfl : k = 1 := by omega
      simpa [initPastQ, rpEval, runsWord] using hQ1_eq
  · intro w hw
    simp only [initPartial, seedM2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hwX | rfl | rfl
    · exact hX2 w hwX
    · exact hm2
    · exact hbbab

end Eliminations

end ShorAndStrongTriangle
