module

public import ShorAndStrongTriangle.Cap4OneACensus

/-!
# Elimination of Theorem 8 `cap = 4, m = 2` Branch C

This module formalizes the rank-flow elimination of Branch C of Theorem 8 (`t:cap`)
(`cap = 4, m = 2, d = 1, e = 2, P^{[0]} = 1 + b, Q^{[0]} = 1, P^{[1]} = a, Q^{[1]} = a b`):
`cap4_m2_branchC_impossible`.

To keep `decide +kernel` fast and single-threaded (`Elab.async false`):
- All words inside the search checker are encoded as `W := ℕ × ℕ` (`wEnc`) with `WTrie` lookup.
- Seed-incompatible bad words (`badSeedCerts`) are verified ONCE against `seedM2` and stored in
  `badSeedTrie`, turning block/branch pruning on those words into `O(|w|)` trie lookups.
- All 5 block graphs (`bgC`, `d = 1, e = 2, ps = 2, qs = 1, cap = 4`) are forests (`fixed = none`),
  and parts with `total = 0` and empty `must` short-circuit immediately.
- The `1,141`-node tree is verified in balanced `decide +kernel` chunks.
-/

set_option autoImplicit false
set_option Elab.async false


@[expose] public section

namespace ShorAndStrongTriangle

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

namespace BranchC

section RunsWordAndPoly

/-- Binary word from its list of `b`-run lengths separated by single `a`'s. -/
private def runsWord : List ℕ → List AB
  | [] => []
  | [n] => List.replicate n AB.b
  | n :: m :: ns => List.replicate n AB.b ++ [AB.a] ++ runsWord (m :: ns)

/-- Inverse of `runsWord` on nonempty `List ℕ`. -/
private def wordToRuns : List AB → List ℕ
  | [] => [0]
  | AB.a :: w => 0 :: wordToRuns w
  | AB.b :: w =>
    match wordToRuns w with
    | [] => [1]
    | n :: ns => (n + 1) :: ns

/-- Merge two nonempty run lists separated by `midB` copies of `b` (0 for `ε`, 1 for `b`). -/
private def mergeRuns (midB : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ns₂ => ns₂
  | [x], y :: ns₂ => (x + midB + y) :: ns₂
  | [x], [] => [x + midB]
  | x :: m :: ns₁, ns₂ => x :: mergeRuns midB (m :: ns₁) ns₂

private theorem wordToRuns_ne_nil (w : List AB) : wordToRuns w ≠ [] := by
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

private theorem runsWord_wordToRuns (w : List AB) : runsWord (wordToRuns w) = w := by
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
        | nil => simpa [runsWord, List.replicate_succ] using ih
        | cons m ns' =>
          simp only [runsWord, List.replicate_succ, List.cons_append] at ih ⊢
          exact congrArg (AB.b :: ·) ih

private theorem wordToRuns_runsWord (n : ℕ) (ns : List ℕ) :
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
    | zero => simp [runsWord, wordToRuns, ih m]
    | succ n ihn =>
      simp only [runsWord, List.replicate_succ, List.cons_append, wordToRuns] at ihn ⊢
      rw [ihn]

private theorem runsWord_inj {ns₁ ns₂ : List ℕ} (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ [])
    (heq : runsWord ns₁ = runsWord ns₂) : ns₁ = ns₂ := by
  cases ns₁ with
  | nil => exact absurd rfl h1
  | cons n₁ r₁ =>
    cases ns₂ with
    | nil => exact absurd rfl h2
    | cons n₂ r₂ =>
      have h := congrArg wordToRuns heq
      rwa [wordToRuns_runsWord, wordToRuns_runsWord] at h

private theorem aCount_runsWord (n : ℕ) (ns : List ℕ) :
    aCount (runsWord (n :: ns)) = ns.length := by
  induction ns generalizing n with
  | nil => simp [runsWord, aCount, List.count_replicate]
  | cons m ns ih =>
    have h0 : aCount (List.replicate n AB.b) = 0 := by
      simp [aCount, List.count_replicate]
    have hih := ih m
    rw [runsWord, aCount_append, aCount_append, h0, zero_add]
    simp only [aCount] at hih
    simp [aCount, hih]
    omega

private theorem bCount_runsWord (ns : List ℕ) : bCount (runsWord ns) = ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => simp [runsWord, bCount_replicate_b]
    | cons m ms =>
      simp only [runsWord, bCount_append, bCount_replicate_b, bCount_singleton_a]
      simp only [List.sum_cons] at ih ⊢
      omega

private theorem wordToRuns_length (w : List AB) : (wordToRuns w).length = aCount w + 1 := by
  have hne := wordToRuns_ne_nil w
  cases h : wordToRuns w with
  | nil => exact absurd h hne
  | cons n ns =>
    have hw : w = runsWord (n :: ns) := by rw [← runsWord_wordToRuns w, h]
    conv_rhs => rw [hw]
    rw [aCount_runsWord]
    simp

private theorem runsWord_append_a (ns₁ ns₂ : List ℕ) (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ []) :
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

private theorem mergeRuns_ne_nil (midB : ℕ) (ns₁ ns₂ : List ℕ) (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ []) :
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

private theorem runsWord_mergeRuns_zero (ns₁ ns₂ : List ℕ) (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ []) :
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
        | nil => simp [runsWord, mergeRuns]
        | cons z zs => simp [runsWord, mergeRuns, ← List.append_assoc]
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

private theorem runsWord_mergeRuns_one (ns₁ ns₂ : List ℕ) (h1 : ns₁ ≠ []) (h2 : ns₂ ≠ []) :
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

private theorem runsWord_cons_mid_snoc (i : ℕ) (mid : List ℕ) (j : ℕ) :
    runsWord (i :: mid ++ [j]) = runsWord (i :: mid) ++ [AB.a] ++ List.replicate j AB.b := by
  have h := runsWord_append_a (i :: mid) [j] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  simpa [runsWord] using h.symm

private theorem runsWord_cons_mid_snoc_left (i : ℕ) (mid : List ℕ) (j : ℕ) :
    runsWord (i :: mid ++ [j]) = List.replicate i AB.b ++ [AB.a] ++ runsWord (mid ++ [j]) := by
  have h := runsWord_append_a [i] (mid ++ [j]) (List.cons_ne_nil _ _) (by simp)
  simpa [runsWord] using h.symm

/-- Sparse `a`-rank-homogeneous polynomial encoded by `b`-run lists. -/
private abbrev RunPoly := List (List ℕ × ℤ)

private def rpCoeff (p : RunPoly) (ns : List ℕ) : ℤ :=
  p.foldr (fun x acc => if x.1 == ns then x.2 + acc else acc) 0

@[simp]
private theorem rpCoeff_nil (ns : List ℕ) : rpCoeff [] ns = 0 := rfl

@[simp]
private theorem rpCoeff_cons (x : List ℕ × ℤ) (xs : RunPoly) (ns : List ℕ) :
    rpCoeff (x :: xs) ns = (if x.1 == ns then x.2 else 0) + rpCoeff xs ns := by
  dsimp [rpCoeff]
  split_ifs <;> ring

private noncomputable def rpEval (p : RunPoly) : FPS AB ℤ :=
  (p.map fun x => FPS.single (runsWord x.1) x.2).sum

@[simp]
private theorem rpEval_nil : rpEval [] = 0 := by simp [rpEval]

@[simp]
private theorem rpEval_cons (x : List ℕ × ℤ) (xs : RunPoly) :
    rpEval (x :: xs) = FPS.single (runsWord x.1) x.2 + rpEval xs := by
  simp [rpEval]

private theorem rpEval_coeff_runsWord (p : RunPoly) (hp : ∀ x ∈ p, x.1 ≠ []) (n : ℕ) (ns : List ℕ) :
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

private theorem rpEval_coeff_ne_aCount (p : RunPoly) {r : ℕ} (hp : ∀ x ∈ p, x.1.length = r + 1)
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

private theorem rpEval_append (p q : RunPoly) : rpEval (p ++ q) = rpEval p + rpEval q := by
  simp [rpEval]

private def rpAddTerm (k : List ℕ) (c : ℤ) : RunPoly → RunPoly
  | [] => if c == 0 then [] else [(k, c)]
  | (k', c') :: xs =>
    if k == k' then
      if c + c' == 0 then xs else (k', c + c') :: xs
    else (k', c') :: rpAddTerm k c xs

private def rpNorm : RunPoly → RunPoly
  | [] => []
  | (k, c) :: xs => rpAddTerm k c (rpNorm xs)

private theorem rpCoeff_rpAddTerm (k : List ℕ) (c : ℤ) (p : RunPoly) (ns : List ℕ) :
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

private theorem rpCoeff_rpNorm (p : RunPoly) (ns : List ℕ) :
    rpCoeff (rpNorm p) ns = rpCoeff p ns := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    dsimp [rpNorm]
    rw [rpCoeff_rpAddTerm, ih, rpCoeff_cons]

private theorem rpAddTerm_keys (k : List ℕ) (c : ℤ) (p : RunPoly) (r : ℕ)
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

private theorem rpNorm_keys (p : RunPoly) (r : ℕ) (hp : ∀ x ∈ p, x.1.length = r + 1) :
    ∀ x ∈ rpNorm p, x.1.length = r + 1 := by
  induction p with
  | nil => intro x hx; simp [rpNorm] at hx
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    exact rpAddTerm_keys k c (rpNorm xs) r (hp (k, c) (by simp))
      (ih (fun z hz => hp z (by simp [hz])))

private theorem rpEval_eq_of_coeff_eq {p q : RunPoly} {r : ℕ}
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

private theorem rpEval_rpNorm (p : RunPoly) {r : ℕ} (hp : ∀ x ∈ p, x.1.length = r + 1) :
    rpEval (rpNorm p) = rpEval p :=
  rpEval_eq_of_coeff_eq (rpNorm_keys p r hp) hp (fun ns _ => rpCoeff_rpNorm p ns)

private def rpMulA (p q : RunPoly) : RunPoly :=
  p.flatMap fun x => q.map fun y => (x.1 ++ y.1, x.2 * y.2)

private def rpMulBSubOne (p q : RunPoly) : RunPoly :=
  p.flatMap fun x => q.flatMap fun y =>
    [(mergeRuns 1 x.1 y.1, x.2 * y.2), (mergeRuns 0 x.1 y.1, -(x.2 * y.2))]

private theorem rpMulA_keys (p q : RunPoly) (r₁ r₂ : ℕ)
    (hp : ∀ x ∈ p, x.1.length = r₁ + 1) (hq : ∀ y ∈ q, y.1.length = r₂ + 1) :
    ∀ z ∈ rpMulA p q, z.1.length = (r₁ + r₂ + 1) + 1 := by
  intro z hz
  simp only [rpMulA, List.mem_flatMap, List.mem_map] at hz
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  simp [hp x hx, hq y hy]
  omega

private theorem rpMulBSubOne_keys (p q : RunPoly) (r₁ r₂ : ℕ)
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

private theorem rpEval_rpMulA (p q : RunPoly) (hp : ∀ x ∈ p, x.1 ≠ []) (hq : ∀ y ∈ q, y.1 ≠ []) :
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

private theorem rpEval_rpMulBSubOne (p q : RunPoly) (hp : ∀ x ∈ p, x.1 ≠ []) (hq : ∀ y ∈ q, y.1 ≠ []) :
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

private def knownRaw (pastP pastQ : List RunPoly) (r : ℕ) : RunPoly :=
  let t1 := (List.range r).flatMap fun i =>
    rpMulA (pastP.getD i []) (pastQ.getD (r - 1 - i) [])
  let t2 := (List.range (r - 1)).flatMap fun k =>
    let i := k + 1
    rpMulBSubOne (pastP.getD i []) (pastQ.getD (r - i) [])
  t1 ++ t2

private def knownPoly (pastP pastQ : List RunPoly) (r : ℕ) : RunPoly :=
  rpNorm (knownRaw pastP pastQ r)

private theorem knownRaw_keys (pastP pastQ : List RunPoly) (r : ℕ) (hr : 1 ≤ r)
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

private theorem knownPoly_keys (pastP pastQ : List RunPoly) (r : ℕ) (hr : 1 ≤ r)
    (hp : ∀ i < r, ∀ x ∈ pastP.getD i [], x.1.length = i + 1)
    (hq : ∀ i < r, ∀ x ∈ pastQ.getD i [], x.1.length = i + 1) :
    ∀ x ∈ knownPoly pastP pastQ r, x.1.length = r + 1 :=
  rpNorm_keys _ r (knownRaw_keys pastP pastQ r hr hp hq)

private theorem rpCoeff_knownPoly (pastP pastQ : List RunPoly) (r : ℕ) (ns : List ℕ) :
    rpCoeff (knownPoly pastP pastQ r) ns = rpCoeff (knownRaw pastP pastQ r) ns :=
  rpCoeff_rpNorm _ ns

private theorem rpEval_knownPoly {P Q : FPS AB ℤ} (pastP pastQ : List RunPoly) (r : ℕ) (hr : 1 ≤ r)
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

private theorem aLayer_char_eq_rank {C : Set (List AB)} {P Q : FPS AB ℤ}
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

private theorem aLayer_mul_aZero_coeff (F H : FPS AB ℤ) (r : ℕ)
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

private theorem aZero_mul_aLayer_coeff (H G : FPS AB ℤ) (r : ℕ)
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

private theorem step_poly_coeff_one (j : ℕ) (f : ℕ → ℤ) :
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

private theorem step_poly_coeff_two (j : ℕ) (f : ℕ → ℤ) :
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

end LayerCoeffFormulas

section WordEncodingAndTrie

private abbrev W := ℕ × ℕ

private def wEnc : List AB → W
  | [] => (0, 0)
  | AB.a :: rest => let p := wEnc rest; (p.1 + 1, 2 * p.2)
  | AB.b :: rest => let p := wEnc rest; (p.1 + 1, 2 * p.2 + 1)

private def wAppend (u v : W) : W := (u.1 + v.1, u.2 + v.2 * (2 ^ u.1))
private def wRepB (k : ℕ) : W := (k, (2 ^ k) - 1)

private def wRunsWord : List ℕ → W
  | [] => (0, 0)
  | [n] => wRepB n
  | n :: m :: ns => wAppend (wRepB n) (wAppend (1, 0) (wRunsWord (m :: ns)))

private inductive WTrie where
  | empty
  | node (has : Bool) (c0 c1 : WTrie)
  deriving DecidableEq, Repr

private def wtMem : WTrie → ℕ → ℕ → Bool
  | .empty, _, _ => false
  | .node has _ _, 0, _ => has
  | .node _ c0 c1, l + 1, b =>
    if b % 2 == 0 then wtMem c0 l (b / 2) else wtMem c1 l (b / 2)

private def wtInsert : WTrie → ℕ → ℕ → WTrie
  | .empty, 0, _ => .node true .empty .empty
  | .empty, l + 1, b =>
    if b % 2 == 0 then .node false (wtInsert .empty l (b / 2)) .empty
    else .node false .empty (wtInsert .empty l (b / 2))
  | .node _ c0 c1, 0, _ => .node true c0 c1
  | .node has c0 c1, l + 1, b =>
    if b % 2 == 0 then .node has (wtInsert c0 l (b / 2)) c1
    else .node has c0 (wtInsert c1 l (b / 2))

private def wtOfList (xs : List W) : WTrie :=
  xs.foldl (fun t w => wtInsert t w.1 w.2) .empty

private def wFlatten : List W → W
  | [] => (0, 0)
  | w :: ws => wAppend w (wFlatten ws)

private def verifyUDFailW (dict : List W) (xs ys : List ℕ) : Bool :=
  let n := dict.length
  xs.all (· < n) && ys.all (· < n) &&
  (let wx := xs.map (dict.getD · (0, 0))
   let wy := ys.map (dict.getD · (0, 0))
   wx != wy && wFlatten wx == wFlatten wy)

private lemma wEnc_append (u v : List AB) : wEnc (u ++ v) = wAppend (wEnc u) (wEnc v) := by
  induction u with
  | nil => simp [wEnc, wAppend]
  | cons x xs ih =>
    cases x
    · simp only [List.cons_append, wEnc, wAppend, ih, Nat.pow_succ']
      ext <;> [omega; ring]
    · simp only [List.cons_append, wEnc, wAppend, ih, Nat.pow_succ']
      ext <;> [omega; ring]

private lemma wEnc_inj {u v : List AB} (h : wEnc u = wEnc v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons y ys => cases y <;> simp [wEnc] at h
  | cons x xs ih =>
    cases v with
    | nil => cases x <;> simp [wEnc] at h
    | cons y ys =>
      cases x <;> cases y <;> simp [wEnc] at h
      · exact congrArg (AB.a :: ·) (ih (Prod.ext (by omega) (by omega)))
      · omega
      · omega
      · exact congrArg (AB.b :: ·) (ih (Prod.ext (by omega) (by omega)))

private lemma wEnc_beq (u v : List AB) : (wEnc u == wEnc v) = (u == v) := by
  cases h : (u == v)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq
    exact h (wEnc_inj heq)
  · simp only [beq_iff_eq] at h ⊢
    rw [h]

private lemma wEnc_repB (k : ℕ) : wEnc (List.replicate k AB.b) = wRepB k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [List.replicate_succ, wEnc, ih, wRepB, Nat.pow_succ']
    ext <;> omega

private theorem wRunsWord_eq : ∀ ns : List ℕ, wRunsWord ns = wEnc (runsWord ns)
  | [] => rfl
  | [n] => by simp [wRunsWord, runsWord, wEnc_repB]
  | n :: m :: ns => by
    have ih := wRunsWord_eq (m :: ns)
    have ha : (1, 0) = wEnc [AB.a] := rfl
    rw [wRunsWord, ih, runsWord, ha, ← wEnc_repB n, ← wEnc_append, ← wEnc_append, List.append_assoc]

private def WTInv (xs : List (List AB)) (t : WTrie) : Prop :=
  ∀ w, wtMem t (wEnc w).1 (wEnc w).2 = true ↔ w ∈ xs

private lemma wtMem_wtInsert (t : WTrie) (u v : List AB) :
    wtMem (wtInsert t (wEnc u).1 (wEnc u).2) (wEnc v).1 (wEnc v).2 =
      (decide (u = v) || wtMem t (wEnc v).1 (wEnc v).2) := by
  have hm0 : ∀ n, ((2 * n) % 2 == 0) = true := fun n => by simp
  have hd0 : ∀ n, (2 * n) / 2 = n := fun n => by omega
  have hm1 : ∀ n, ((2 * n + 1) % 2 == 0) = false := fun n => by simp [Nat.add_mod]
  have hd1 : ∀ n, (2 * n + 1) / 2 = n := fun n => by omega
  induction u generalizing t v with
  | nil =>
    cases t <;> cases v with
    | nil => simp [wEnc, wtInsert, wtMem]
    | cons y ys => cases y <;> simp [wEnc, wtInsert, wtMem]
  | cons x xs ih =>
    cases t with
    | empty =>
      cases v with
      | nil => cases x <;> simp [wEnc, wtInsert, wtMem]
      | cons y ys =>
        cases x <;> cases y
        · simp [wEnc, wtInsert, wtMem, hd0, ih .empty ys]
        · simp [wEnc, wtInsert, wtMem, hd0]
        · simp [wEnc, wtInsert, wtMem, hd1]
        · simp [wEnc, wtInsert, wtMem, hd1, ih .empty ys]
    | node has c0 c1 =>
      cases v with
      | nil => cases x <;> simp [wEnc, wtInsert, wtMem]
      | cons y ys =>
        cases x <;> cases y
        · simp [wEnc, wtInsert, wtMem, hd0, ih c0 ys]
        · simp [wEnc, wtInsert, wtMem, hd0, hd1]
        · simp [wEnc, wtInsert, wtMem, hd0, hd1]
        · simp [wEnc, wtInsert, wtMem, hd1, ih c1 ys]

private lemma WTInv_insert {xs : List (List AB)} {t : WTrie}
    (ht : WTInv xs t) (u : List AB) :
    WTInv (xs ++ [u]) (wtInsert t (wEnc u).1 (wEnc u).2) := by
  intro w
  rw [wtMem_wtInsert, Bool.or_eq_true, decide_eq_true_eq, ht w, List.mem_append, List.mem_singleton]
  tauto

private lemma WTInv_wtOfList_aux (xs acc : List (List AB)) (t : WTrie) (ht : WTInv acc t) :
    WTInv (acc ++ xs) ((xs.map wEnc).foldl (fun t w => wtInsert t w.1 w.2) t) := by
  induction xs generalizing acc t with
  | nil => simpa using ht
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have h1 := ih (acc ++ [x]) (wtInsert t (wEnc x).1 (wEnc x).2) (WTInv_insert ht x)
    simpa [List.append_assoc] using h1

private lemma WTInv_wtOfList (xs : List (List AB)) : WTInv xs (wtOfList (xs.map wEnc)) := by
  have h0 : WTInv [] .empty := fun w => by simp [wtMem]
  simpa [wtOfList] using WTInv_wtOfList_aux xs [] .empty h0

private lemma getD_map_eq {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) (d : α)
    (bd : β) (hbd : bd = f d) :
    (xs.map f).getD i bd = f (xs.getD i d) := by
  subst hbd
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ n => simp [List.getD]

private lemma wFlatten_map (ws : List (List AB)) :
    wFlatten (ws.map wEnc) = wEnc ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wFlatten, ih, wEnc_append]

private lemma verifyUDFailW_eq (dict : List (List AB)) (xs ys : List ℕ) :
    verifyUDFailW (dict.map wEnc) xs ys = verifyUDFail dict xs ys := by
  let lx := xs.map (fun i => dict[i]?.getD [])
  let ly := ys.map (fun i => dict[i]?.getD [])
  have hwx : List.map (fun x => (List.map wEnc dict).getD x (0, 0)) xs = lx.map wEnc := by
    simp only [lx, List.map_map, Function.comp_def]
    congr 1; funext i
    rw [getD_map_eq wEnc dict i [] (0, 0) rfl, List.getD_eq_getElem?_getD]
  have hwy : List.map (fun x => (List.map wEnc dict).getD x (0, 0)) ys = ly.map wEnc := by
    simp only [ly, List.map_map, Function.comp_def]
    congr 1; funext i
    rw [getD_map_eq wEnc dict i [] (0, 0) rfl, List.getD_eq_getElem?_getD]
  have hneq : (lx.map wEnc != ly.map wEnc) = decide (lx ≠ ly) := by
    by_cases h : lx = ly
    · simp [h]
    · have hne : lx.map wEnc ≠ ly.map wEnc :=
        fun heq => h (List.map_injective_iff.mpr @wEnc_inj heq)
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
      exact ⟨fun _ => h, fun _ => hne⟩
  have heq : (wEnc lx.flatten == wEnc ly.flatten) = decide (lx.flatten = ly.flatten) := by
    rw [wEnc_beq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  dsimp only [verifyUDFailW, verifyUDFail]
  rw [List.length_map, hwx, hwy, wFlatten_map, wFlatten_map, hneq, heq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

private def wExtendRunsGo (t : WTrie) (accWRev : List W) (accRRev : List (List ℕ)) :
    List (List ℕ) → List W × WTrie × List (List ℕ)
  | [] => (accWRev.reverse, t, accRRev.reverse)
  | rs :: rss =>
    let w := wRunsWord rs
    if wtMem t w.1 w.2 then wExtendRunsGo t accWRev accRRev rss
    else wExtendRunsGo (wtInsert t w.1 w.2) (w :: accWRev) (rs :: accRRev) rss

private def wExtendRuns (baseW : List W) (t : WTrie) (baseR extraR : List (List ℕ)) :
    List W × WTrie × List (List ℕ) :=
  let res := wExtendRunsGo t [] [] extraR
  (baseW ++ res.1, res.2.1, baseR ++ res.2.2)

private lemma wExtendRunsGo_spec (extraR baseR accRRev : List (List ℕ)) (accWRev : List W)
    (t : WTrie) (hw : accWRev = accRRev.map wRunsWord)
    (ht : WTInv ((baseR ++ accRRev.reverse).map runsWord) t) :
    let res := wExtendRunsGo t accWRev accRRev extraR
    res.1 = res.2.2.map wRunsWord ∧
    WTInv ((baseR ++ res.2.2).map runsWord) res.2.1 ∧
    ∀ r ∈ res.2.2, r ∈ accRRev ∨ r ∈ extraR := by
  induction extraR generalizing t accWRev accRRev with
  | nil =>
    simp only [wExtendRunsGo, List.map_reverse]
    refine ⟨hw ▸ rfl, ht, fun r hr => Or.inl (List.mem_reverse.mp hr)⟩
  | cons rs rss ih =>
    simp only [wExtendRunsGo]
    by_cases hmem : wtMem t (wRunsWord rs).1 (wRunsWord rs).2 = true
    · rw [ite_eq_left hmem]
      obtain ⟨h1, h2, h3⟩ := ih accRRev accWRev t hw ht
      refine ⟨h1, h2, fun r hr => ?_⟩
      rcases h3 r hr with hacc | hrss
      · exact Or.inl hacc
      · exact Or.inr (List.mem_cons_of_mem _ hrss)
    · rw [ite_eq_right hmem]
      have hw' : wRunsWord rs :: accWRev = (rs :: accRRev).map wRunsWord := by simp [hw]
      have hrev : baseR ++ (rs :: accRRev).reverse = (baseR ++ accRRev.reverse) ++ [rs] := by
        simp [List.reverse_cons, List.append_assoc]
      have ht' : WTInv ((baseR ++ (rs :: accRRev).reverse).map runsWord)
          (wtInsert t (wRunsWord rs).1 (wRunsWord rs).2) := by
        rw [hrev, List.map_append, List.map_singleton, wRunsWord_eq]
        exact WTInv_insert ht (runsWord rs)
      obtain ⟨h1, h2, h3⟩ := ih (rs :: accRRev) (wRunsWord rs :: accWRev)
        (wtInsert t (wRunsWord rs).1 (wRunsWord rs).2) hw' ht'
      refine ⟨h1, h2, fun r hr => ?_⟩
      rcases h3 r hr with hacc | hrss
      · rcases List.mem_cons.mp hacc with rfl | hacc'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hacc'
      · exact Or.inr (List.mem_cons_of_mem _ hrss)

private lemma wExtendRuns_spec (baseW : List W) (t : WTrie) (baseR extraR : List (List ℕ))
    (hbase : baseW = baseR.map wRunsWord) (ht : WTInv (baseR.map runsWord) t) :
    let res := wExtendRuns baseW t baseR extraR
    res.1 = res.2.2.map wRunsWord ∧
    WTInv (res.2.2.map runsWord) res.2.1 ∧
    ∀ r ∈ res.2.2, r ∈ baseR ∨ r ∈ extraR := by
  have h := wExtendRunsGo_spec extraR baseR [] [] t rfl (by simpa using ht)
  dsimp only [wExtendRuns]
  refine ⟨?_, h.2.1, fun r hr => ?_⟩
  · rw [hbase, List.map_append, h.1]
  · rcases List.mem_append.mp hr with hb | he
    · exact Or.inl hb
    · rcases h.2.2 r he with hnil | hex
      · simp at hnil
      · exact Or.inr hex

end WordEncodingAndTrie

section FlowGraphAndSolver

private structure FlowEdge where
  tail : ℕ × ℕ
  head : ℕ × ℕ
  isQ : Bool
  isTop : Bool
  deriving DecidableEq, Repr

private structure FlowStep where
  leaf : ℕ × ℕ
  other : ℕ × ℕ
  edge : FlowEdge
  deriving DecidableEq, Repr

private structure BlockGraph where
  vertices : List (ℕ × ℕ)
  edges : List FlowEdge
  parts : List (List (ℕ × ℕ))
  order : List FlowStep
  deriving DecidableEq, Repr, Inhabited

private def edgeFlow (edges : List FlowEdge) (w : FlowEdge → ℤ) (v : ℕ × ℕ) : ℤ :=
  (edges.map fun ed => (if ed.head == v then w ed else 0) - (if ed.tail == v then w ed else 0)).sum

private def validOrder : List FlowStep → Bool
  | [] => true
  | st :: rest =>
    st.leaf != st.other &&
    ((st.leaf == st.edge.head && st.other == st.edge.tail) ||
     (st.leaf == st.edge.tail && st.other == st.edge.head)) &&
    rest.all (fun st' => st'.edge != st.edge && st'.edge.tail != st.leaf && st'.edge.head != st.leaf) &&
    validOrder rest

private def expectedVertices (cap inner : ℕ) : List (ℕ × ℕ) :=
  (List.range (cap + 1 - inner)).flatMap fun i =>
    (List.range (cap + 1 - inner - i)).map fun j => (i, j)

private def expectedEdgesC (inner : ℕ) : List FlowEdge :=
  (expectedVertices 4 inner).flatMap fun (i, j) =>
    let deg := i + j + inner
    (if deg ≤ 1 then [⟨(i, j), (i, j + 1), false, deg == 1⟩] else []) ++
    (if deg ≤ 2 then [⟨(i, j), (i + 2, j), true, deg == 2⟩] else [])

private def validBlockGraphC (inner : ℕ) (g : BlockGraph) : Bool :=
  g.vertices == expectedVertices 4 inner &&
  g.edges == expectedEdgesC inner &&
  g.parts.flatten.Nodup &&
  g.vertices.all (fun v => v ∈ g.parts.flatten) &&
  g.parts.flatten.all (fun v => v ∈ g.vertices) &&
  g.edges.all (fun ed => ed.tail ∈ g.vertices && ed.head ∈ g.vertices) &&
  g.parts.all (fun pt => g.edges.all (fun ed => (ed.head ∈ pt) == (ed.tail ∈ pt))) &&
  g.edges.all (fun ed => ed ∈ g.order.map (·.edge)) &&
  g.order.all (fun st => st.edge ∈ g.edges) &&
  validOrder g.order

private def bgC : List BlockGraph := [
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)], [⟨(0, 0), (0, 1), false, false⟩, ⟨(0, 0), (2, 0), true, false⟩, ⟨(0, 1), (0, 2), false, true⟩, ⟨(0, 1), (2, 1), true, false⟩, ⟨(0, 2), (2, 2), true, true⟩, ⟨(1, 0), (1, 1), false, true⟩, ⟨(1, 0), (3, 0), true, false⟩, ⟨(1, 1), (3, 1), true, true⟩, ⟨(2, 0), (4, 0), true, true⟩], [[(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2), (4, 0)], [(0, 3)], [(0, 4)], [(1, 0), (1, 1), (3, 0), (3, 1)], [(1, 2)], [(1, 3)]], [⟨(2, 1), (0, 1), ⟨(0, 1), (2, 1), true, false⟩⟩, ⟨(2, 2), (0, 2), ⟨(0, 2), (2, 2), true, true⟩⟩, ⟨(0, 2), (0, 1), ⟨(0, 1), (0, 2), false, true⟩⟩, ⟨(0, 1), (0, 0), ⟨(0, 0), (0, 1), false, false⟩⟩, ⟨(0, 0), (2, 0), ⟨(0, 0), (2, 0), true, false⟩⟩, ⟨(2, 0), (4, 0), ⟨(2, 0), (4, 0), true, true⟩⟩, ⟨(3, 0), (1, 0), ⟨(1, 0), (3, 0), true, false⟩⟩, ⟨(1, 0), (1, 1), ⟨(1, 0), (1, 1), false, true⟩⟩, ⟨(1, 1), (3, 1), ⟨(1, 1), (3, 1), true, true⟩⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)], [⟨(0, 0), (0, 1), false, true⟩, ⟨(0, 0), (2, 0), true, false⟩, ⟨(0, 1), (2, 1), true, true⟩, ⟨(1, 0), (3, 0), true, true⟩], [[(0, 0), (0, 1), (2, 0), (2, 1)], [(0, 2)], [(0, 3)], [(1, 0), (3, 0)], [(1, 1)], [(1, 2)]], [⟨(1, 0), (3, 0), ⟨(1, 0), (3, 0), true, true⟩⟩, ⟨(2, 0), (0, 0), ⟨(0, 0), (2, 0), true, false⟩⟩, ⟨(0, 0), (0, 1), ⟨(0, 0), (0, 1), false, true⟩⟩, ⟨(0, 1), (2, 1), ⟨(0, 1), (2, 1), true, true⟩⟩]⟩,
  ⟨[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], [⟨(0, 0), (2, 0), true, true⟩], [[(0, 0), (2, 0)], [(0, 1)], [(0, 2)], [(1, 0)], [(1, 1)]], [⟨(0, 0), (2, 0), ⟨(0, 0), (2, 0), true, true⟩⟩]⟩,
  ⟨[(0, 0), (0, 1), (1, 0)], [], [[(0, 0)], [(0, 1)], [(1, 0)]], []⟩,
  ⟨[(0, 0)], [], [[(0, 0)]], []⟩
]

private theorem bgC_valid :
    (List.range 5).all (fun k => validBlockGraphC k (bgC.getD k default)) = true := by
  decide +kernel

private def listProduct {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (listProduct xss).map (x :: ·)

private theorem mem_listProduct {α : Type*} {L : List (List α)} {xs : List α}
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

private def pairCoeff (L : List ((ℕ × ℕ) × ℤ)) (v : ℕ × ℕ) : ℤ :=
  L.foldr (fun x acc => if x.1 == v then x.2 + acc else acc) 0

@[simp]
private theorem pairCoeff_nil (v : ℕ × ℕ) : pairCoeff [] v = 0 := rfl

@[simp]
private theorem pairCoeff_cons (x : (ℕ × ℕ) × ℤ) (xs : List ((ℕ × ℕ) × ℤ)) (v : ℕ × ℕ) :
    pairCoeff (x :: xs) v = (if x.1 == v then x.2 else 0) + pairCoeff xs v := by
  dsimp [pairCoeff]
  split_ifs <;> ring

private def elimOrder (order : List FlowStep) (remAcc : List ((ℕ × ℕ) × ℤ))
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

private def solveBlockC (g : BlockGraph) (must may : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℤ) :
    List (List ((ℕ × ℕ) × ℤ) × List ((ℕ × ℕ) × ℤ) × List (ℕ × ℕ)) :=
  let partChoices : Option (List (List (List (ℕ × ℕ)))) :=
    g.parts.foldr (fun part accOpt =>
      match accOpt with
      | none => none
      | some acc =>
        let total := (part.map f).sum
        let mandatory := part.filter must
        if total == 0 && mandatory.isEmpty then some ([[]] :: acc)
        else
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
    (listProduct pcs).filterMap fun supParts =>
      let visited := supParts.flatten
      let rem0List : List ((ℕ × ℕ) × ℤ) := visited.map (·, (1 : ℤ)) ++ fNegList
      match elimOrder g.order rem0List [] [] with
      | none => none
      | some (pList, qList) => some (pList, qList, visited)

private theorem bgC_inactive_trivial :
    (List.range 4).all (fun k =>
      let g := bgC.getD (k + 1) default
      solveBlockC g (fun _ => false) (fun _ => true) (fun _ => 0) == [([], [], [])]) = true := by
  decide +kernel

private theorem mem_expectedVertices_iff (cap inner : ℕ) (v : ℕ × ℕ) :
    v ∈ expectedVertices cap inner ↔ v.1 + v.2 + inner ≤ cap := by
  simp only [expectedVertices, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; omega
  · intro hv; exact ⟨v.1, by omega, v.2, by omega, rfl⟩

private theorem expectedVertices_nodup (cap inner : ℕ) : (expectedVertices cap inner).Nodup := by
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

private theorem expectedEdgesC_nodup (inner : ℕ) : (expectedEdgesC inner).Nodup := by
  dsimp only [expectedEdgesC]
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨i, j⟩ _
    dsimp only
    by_cases hd : i + j + inner ≤ 1 <;> by_cases he : i + j + inner ≤ 2 <;> simp [hd, he]
  · refine (expectedVertices_nodup 4 inner).pairwise_of_forall_ne ?_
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
    · subst hux; simp [hx_not]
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

private theorem elimOrder_sound (order : List FlowStep)
    (hord : validOrder order = true)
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
    rcases hord with ⟨⟨⟨hne_lo, hed_ends⟩, hrest_cond⟩, hord_rest⟩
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
      · simp [hf]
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
      · simp [hf]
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

private theorem validOrder_nodup (order : List FlowStep) (hord : validOrder order = true) :
    (order.map (·.edge)).Nodup := by
  induction order with
  | nil => simp
  | cons st rest ih =>
    simp only [validOrder, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hord
    rcases hord with ⟨⟨_, hrest⟩, hord_rest⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hord_rest⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨st', hst', heq⟩
    exact (hrest st' hst').1.1 heq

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

private theorem expectedEdgesC_unique_tail {inner : ℕ} {ed₁ ed₂ : FlowEdge}
    (h1 : ed₁ ∈ expectedEdgesC inner)
    (h2 : ed₂ ∈ expectedEdgesC inner)
    (htail : ed₁.tail = ed₂.tail) (hisQ : ed₁.isQ = ed₂.isQ) : ed₁ = ed₂ := by
  simp only [expectedEdgesC, List.mem_flatMap, List.mem_append] at h1 h2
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

private theorem solveBlockC_sound {inner : ℕ}
    {g : BlockGraph} (hvalid : validBlockGraphC inner g = true)
    (must may : ℕ × ℕ → Bool) (f wP wQ c : ℕ × ℕ → ℤ)
    (hEq : ∀ v ∈ g.vertices, c v - f v = edgeFlow g.edges (fun ed => if ed.isQ then wQ ed.tail else wP ed.tail) v)
    (hc01 : ∀ v ∈ g.vertices, c v = 0 ∨ c v = 1)
    (hmust : ∀ v ∈ g.vertices, must v = true → c v = 1)
    (hmay : ∀ v ∈ g.vertices, may v = false → c v = 0)
    (htop : ∀ ed ∈ g.edges, ed.isTop = true →
      (if ed.isQ then wQ ed.tail else wP ed.tail) = 0 ∨
      (if ed.isQ then wQ ed.tail else wP ed.tail) = 1) :
    ∃ pList qList visited,
      (pList, qList, visited) ∈ solveBlockC g must may f ∧
      (∀ v ∈ g.vertices, v ∈ visited ↔ c v = 1) ∧
      (∀ ed ∈ g.edges, ed.isQ = false → pairCoeff pList ed.tail = wP ed.tail) ∧
      (∀ ed ∈ g.edges, ed.isQ = true → pairCoeff qList ed.tail = wQ ed.tail) ∧
      (∀ u, (¬∃ ed ∈ g.edges, ed.isQ = false ∧ ed.tail = u) → pairCoeff pList u = 0) ∧
      (∀ u, (¬∃ ed ∈ g.edges, ed.isQ = true ∧ ed.tail = u) → pairCoeff qList u = 0) ∧
      (∀ x ∈ pList, ∃ ed ∈ g.edges, ed.isQ = false ∧ ed.tail = x.1) ∧
      (∀ x ∈ qList, ∃ ed ∈ g.edges, ed.isQ = true ∧ ed.tail = x.1) ∧
      (∀ v ∈ visited, v ∈ g.vertices) := by
  let w : FlowEdge → ℤ := fun ed => if ed.isQ then wQ ed.tail else wP ed.tail
  simp only [validBlockGraphC, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hverts, hedges⟩, hparts_nd⟩, hv_in_p⟩, hp_in_v⟩, hed_verts⟩, hparts_eq⟩, hed_cov⟩, hord_edges⟩, hord⟩
  have hverts_nd : g.vertices.Nodup := by rw [hverts]; exact expectedVertices_nodup 4 inner
  have hedges_nd : g.edges.Nodup := by rw [hedges]; exact expectedEdgesC_nodup inner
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
        if total == 0 && mandatory.isEmpty then some ([[]] :: acc)
        else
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
      by_cases hzero : ((part.map f).sum == 0 && mandatory.isEmpty) = true
      · obtain ⟨hz_tot, hz_mand⟩ := Bool.and_eq_true_iff.mp hzero
        have htot0 : (part.map f).sum = 0 := eq_of_beq hz_tot
        have hmand_nil : mandatory = [] := List.isEmpty_iff.mp hz_mand
        have hchosen_len : chosen.length = 0 := by
          rw [htot0, hmand_nil, List.length_nil] at htot_eq; omega
        have hchosen_nil : chosen = [] := List.length_eq_zero_iff.mp hchosen_len
        refine ⟨[[]] :: pcsRest, ?_, ?_⟩
        · change (match partChoicesFn rest with
            | none => none
            | some acc =>
              if (part.map f).sum == 0 && mandatory.isEmpty then some ([[]] :: acc)
              else _) = some ([[]] :: pcsRest)
          rw [hpcs_rest]; simp [hzero]
        · simp only [List.map_cons, listProduct, List.mem_flatMap, List.mem_map, List.mem_singleton]
          refine ⟨[], rfl, _, hsup_rest, ?_⟩
          have hmc : mandatory ++ chosen = [] := by rw [hmand_nil, hchosen_nil]; rfl
          rw [hmc]
      · have hzero_f : ((part.map f).sum == 0 && mandatory.isEmpty) = false :=
          Bool.eq_false_iff.mpr hzero
        have hchosen_le : chosen.length ≤ optional.length := List.length_filter_le _ _
        have hguard : ((part.map f).sum < (mandatory.length : ℤ) ||
            ((mandatory.length + optional.length : ℕ) : ℤ) < (part.map f).sum) = false := by
          rw [htot_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          omega
        have hk_eq : (part.map f).sum.toNat - mandatory.length = chosen.length := by
          rw [htot_eq]; omega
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
              if (part.map f).sum == 0 && mandatory.isEmpty then some ([[]] :: acc)
              else
                if (part.map f).sum < (mandatory.length : ℤ) ||
                    ((mandatory.length + optional.length : ℕ) : ℤ) < (part.map f).sum then none
                else some (((combSublists ((part.map f).sum.toNat - mandatory.length) optional).map (mandatory ++ ·)) :: acc)) =
              some (((combSublists ((part.map f).sum.toNat - mandatory.length) optional).map (mandatory ++ ·)) :: pcsRest)
          rw [hpcs_rest]
          dsimp only
          rw [hzero_f, ite_eq_right (by decide), hguard, ite_eq_right (by decide)]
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
  have hord_nd := validOrder_nodup g.order hord
  have hperm_edges : (g.order.map FlowStep.edge).Perm g.edges := by
    refine list_perm_of_nodup_ext hord_nd hedges_nd fun ed => ?_
    constructor
    · intro hed
      rcases List.mem_map.mp hed with ⟨st, hst, rfl⟩
      exact hord_edges st hst
    · intro hed
      exact hed_cov ed hed
  have hrem1 : ∀ v, pairCoeff rem0List v = edgeFlow (g.order.map (·.edge)) w v := fun v => by
    rw [hrem0 v, edgeFlow_perm hperm_edges]
  have htop_ord : ∀ st ∈ g.order, st.edge.isTop = true → w st.edge = 0 ∨ w st.edge = 1 :=
    fun st hst hst_top => htop st.edge (hord_edges st hst) hst_top
  obtain ⟨pList, qList, helim, hP_eq, hQ_eq, hP_keys, hQ_keys⟩ :=
    elimOrder_sound g.order hord w htop_ord rem0List [] [] hrem1
  have hP_sum : ∀ u, pairCoeff pList u =
      ((g.edges.filter (fun ed => !ed.isQ && ed.tail == u)).map w).sum := by
    intro u
    rw [hP_eq u, pairCoeff_nil, zero_add]
    exact ((hperm_edges.filter _).map w).sum_eq
  have hQ_sum : ∀ u, pairCoeff qList u =
      ((g.edges.filter (fun ed => ed.isQ && ed.tail == u)).map w).sum := by
    intro u
    rw [hQ_eq u, pairCoeff_nil, zero_add]
    exact ((hperm_edges.filter _).map w).sum_eq
  have hmem_res : (pList, qList, visited) ∈ solveBlockC g must may f := by
    dsimp only [solveBlockC]
    change (pList, qList, visited) ∈ (match partChoicesFn g.parts with
      | none => ([] : List (List ((ℕ × ℕ) × ℤ) × List ((ℕ × ℕ) × ℤ) × List (ℕ × ℕ)))
      | some (pcs : List (List (List (ℕ × ℕ)))) =>
        let fNegList : List ((ℕ × ℕ) × ℤ) := g.vertices.filterMap fun v =>
          let fv := f v
          if fv == 0 then none else some (v, -fv)
        (listProduct pcs).filterMap fun (supParts : List (List (ℕ × ℕ))) =>
          let visited : List (ℕ × ℕ) := supParts.flatten
          let rem0List : List ((ℕ × ℕ) × ℤ) := visited.map (·, (1 : ℤ)) ++ fNegList
          match elimOrder g.order rem0List [] [] with
          | none => none
          | some (pList, qList) => some (pList, qList, visited))
    rw [hpcs]
    dsimp only
    rw [List.mem_filterMap]
    refine ⟨supParts, hsup_mem, ?_⟩
    change (match elimOrder g.order rem0List [] [] with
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
        exact expectedEdgesC_unique_tail (hedges ▸ hx) (hedges ▸ hed) hxt (hq ▸ hxq)
      · rintro rfl
        exact ⟨hed, hq, rfl⟩
    rw [(hfilt_perm.map w).sum_eq]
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
        exact expectedEdgesC_unique_tail (hedges ▸ hx) (hedges ▸ hed) hxt (hq ▸ hxq)
      · rintro rfl
        exact ⟨hed, hq, rfl⟩
    rw [(hfilt_perm.map w).sum_eq]
    simp [w, hq]
  · intro u hno
    rw [hP_sum u]
    have hnil : g.edges.filter (fun x => !x.isQ && x.tail == u) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ed hed
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      rintro ⟨hq, ht⟩
      exact hno ⟨ed, hed, hq, ht⟩
    rw [hnil]; simp
  · intro u hno
    rw [hQ_sum u]
    have hnil : g.edges.filter (fun x => x.isQ && x.tail == u) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ed hed
      simp only [Bool.and_eq_true, beq_iff_eq]
      rintro ⟨hq, ht⟩
      exact hno ⟨ed, hed, hq, ht⟩
    rw [hnil]; simp
  · intro x hx
    rcases hP_keys x hx with hx0 | ⟨st, hst, hq, hxt⟩
    · simp at hx0
    · exact ⟨st.edge, hord_edges st hst, hq, hxt.symm⟩
  · intro x hx
    rcases hQ_keys x hx with hx0 | ⟨st, hst, hq, hxt⟩
    · simp at hx0
    · exact ⟨st.edge, hord_edges st hst, hq, hxt.symm⟩

end FlowGraphAndSolver

section SeedAndBadWordDictionary

private def seedM2 : List (List AB) :=
  X2 ++ [[AB.b, AB.b], [AB.b, AB.b, AB.a, AB.b]]

private def seedRuns : List (List ℕ) :=
  seedM2.map wordToRuns

private def initPastP : List RunPoly :=
  [[([0], 1), ([1], 1)], [([0, 0], 1)]]

private def initPastQ : List RunPoly :=
  [[([0], 1)], [([0, 1], 1)]]

private def badSeedCerts : List (List AB × List ℕ × List ℕ) := [
  ([AB.a, AB.a], [1, 0], [2]),
  ([AB.a, AB.a, AB.a], [9, 0], [10]),
  ([AB.a, AB.a, AB.a, AB.a], [0, 9], [12]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a], [0, 2], [10]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a], [1, 0], [3]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a], [0, 3], [12, 0]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b], [12, 1, 7], [0, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b], [9, 0], [10, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b], [1, 0], [3, 14]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b], [9, 0, 9], [10, 9, 2, 9, 1, 7]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b], [9, 0, 9], [10, 9, 1, 8, 1, 7]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b, AB.a, AB.b, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [9, 0, 7], [10, 9, 1, 2, 1, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [9, 0], [10, 9, 14, 8]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a], [1, 0, 7], [2, 9, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [1, 13], [2, 0]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b], [1, 13, 1, 7], [2, 0, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a], [2, 0], [3, 1]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a], [2, 0], [3, 2]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a, AB.b], [2, 0, 9], [3, 2, 1, 7]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b], [2, 0, 9], [3, 1, 1, 7]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.a], [2, 0, 7], [3, 1, 1, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a], [0, 0], [11, 1]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [0, 0], [10, 8]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a, AB.b], [10, 1, 7], [0, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b], [9, 1, 7], [0, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a], [0, 9], [8, 7]),
  ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a], [8, 9], [0, 7]),
  ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b], [8, 1, 7], [0, 9]),
  ([AB.a, AB.a, AB.a, AB.a, AB.b, AB.b], [7, 1, 7], [0, 9]),
  ([AB.a, AB.a, AB.a, AB.b], [1, 9], [2, 0]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a], [9, 0], [10, 1]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [2, 13], [3, 0]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a], [1, 10], [2, 0]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a, AB.b], [1, 10, 1, 7], [2, 0, 9]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [1, 10, 1, 9], [2, 0, 7]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b], [2, 13, 1, 7], [3, 0, 9]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.a, AB.a, AB.b], [2, 13, 1, 2, 1, 7], [3, 0, 9]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.b], [2, 13, 1, 1, 1, 7], [3, 0, 9]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.b, AB.a, AB.a], [2, 13, 1, 1, 1, 9], [3, 0, 7]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b], [2, 13, 14, 7], [3, 0]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b, AB.b, AB.b, AB.a, AB.a], [2, 13, 14, 1, 9], [3, 0, 7]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.b], [9, 0, 9], [10, 1, 1, 7]),
  ([AB.a, AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.a], [9, 0, 7], [10, 1, 1, 9]),
  ([AB.a, AB.a, AB.a, AB.b, AB.b], [9, 0], [10, 14]),
  ([AB.a, AB.a, AB.a, AB.b, AB.b, AB.a, AB.a, AB.a, AB.b, AB.b], [1, 9, 2, 14], [2, 0]),
  ([AB.a, AB.a, AB.a, AB.b, AB.b, AB.a, AB.b, AB.a, AB.b], [1, 9, 1, 1, 1, 7], [2, 0, 9]),
  ([AB.a, AB.a, AB.a, AB.b, AB.b, AB.b, AB.b, AB.a, AB.a], [1, 9, 14, 1, 9], [2, 0, 7]),
  ([AB.a, AB.a, AB.b], [1, 7], [2, 0]),
  ([AB.a, AB.a, AB.b, AB.a, AB.a], [1, 8], [2, 0]),
  ([AB.a, AB.a, AB.b, AB.a, AB.a, AB.a, AB.a], [1, 0, 7], [2, 2, 9]),
  ([AB.a, AB.a, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b], [1, 7, 7], [2, 0]),
  ([AB.a, AB.a, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [1, 7, 8], [2, 0]),
  ([AB.a, AB.a, AB.b, AB.a, AB.a, AB.b], [1, 8, 1, 7], [2, 0, 9]),
  ([AB.a, AB.a, AB.b, AB.a, AB.a, AB.b, AB.a, AB.a], [1, 8, 1, 9], [2, 0, 7]),
  ([AB.a, AB.a, AB.b, AB.b], [1, 0], [2, 14]),
  ([AB.a, AB.a, AB.b, AB.b, AB.a, AB.a], [1, 7, 1, 9], [2, 0, 7]),
  ([AB.a, AB.a, AB.b, AB.b, AB.a, AB.b, AB.a, AB.b], [1, 7, 1, 1, 1, 7], [2, 0, 9]),
  ([AB.a, AB.b, AB.a], [14, 0, 1], [15, 0]),
  ([AB.a, AB.b, AB.a, AB.a], [0, 13], [6, 0]),
  ([AB.a, AB.b, AB.a, AB.a, AB.a], [0, 10], [5, 2]),
  ([AB.a, AB.b, AB.a, AB.a, AB.b], [1, 13, 1, 7], [3, 0, 9]),
  ([AB.a, AB.b, AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.b], [1, 13, 1, 1, 1, 7], [3, 0, 9]),
  ([AB.a, AB.b, AB.a, AB.a, AB.b, AB.b, AB.b, AB.a, AB.a], [1, 13, 14, 1, 9], [3, 0, 7]),
  ([AB.b, AB.a, AB.a], [0, 9], [2, 7]),
  ([AB.b, AB.a, AB.a, AB.a, AB.a], [0, 10], [3, 2]),
  ([AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b], [3, 0], [0, 12]),
  ([AB.b, AB.a, AB.a, AB.a, AB.b], [2, 1, 7], [0, 9]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a], [14, 12], [0, 9]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a], [14, 10], [0, 2]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a], [14, 12, 3], [0, 0]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b], [14, 12], [0]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b], [14, 12, 0], [0, 3, 14]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b], [14, 9], [0]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a], [14, 9, 9], [0, 7]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [14, 10, 7], [0, 9]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a], [14, 10], [0]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a, AB.b], [14, 10, 1, 7], [0, 9]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b], [14, 9, 1, 7], [0, 9]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b], [14, 7], [0]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a], [14, 7, 9], [0, 7]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a], [14, 8], [0]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.a], [14, 8, 9], [0, 7]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.a, AB.a, AB.b], [14, 8, 1, 7], [0, 9]),
  ([AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.b, AB.b], [14, 7, 1, 7], [0, 9]),
  ([AB.b, AB.b, AB.a, AB.b, AB.a], [15, 9], [0, 7]),
  ([AB.b, AB.b, AB.a, AB.b, AB.a, AB.a, AB.a], [14, 5, 2], [0, 10]),
  ([AB.b, AB.b, AB.b, AB.a, AB.a], [14, 1, 9], [0, 7]),
  ([AB.b, AB.b, AB.b, AB.a, AB.a, AB.a], [14, 2], [0]),
  ([AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a], [14, 2, 9], [0, 7]),
  ([AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a], [14, 3], [0]),
  ([AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.b], [14, 3, 0], [0, 14, 12]),
  ([AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.b], [14, 2, 1, 7], [0, 9]),
  ([AB.b, AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a], [14, 14, 12], [0, 9]),
  ([AB.b, AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a], [14, 14, 10], [0, 2]),
  ([AB.b, AB.b, AB.b, AB.b, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a, AB.a], [14, 14, 12, 14, 3], [0, 0])
]

private theorem badSeedCerts_valid :
    badSeedCerts.all (fun p => verifyUDFail (p.1 :: seedM2) p.2.1 p.2.2) = true := by
  decide +kernel

private def badSeedTrieLit : WTrie :=
  (.node false (.node false (.node true (.node true (.node true (.node true (.node false (.node false (.node true (.node true .empty (.node false .empty (.node true .empty .empty))) (.node true .empty (.node true (.node false (.node false (.node false (.node false (.node false (.node false (.node false (.node false .empty (.node false .empty (.node true .empty .empty))) .empty) .empty) (.node false (.node false (.node false .empty (.node true .empty .empty)) .empty) .empty)) .empty) .empty) .empty) (.node false (.node false (.node false (.node false .empty (.node false (.node false (.node true .empty .empty) .empty) .empty)) .empty) .empty) .empty)) (.node false (.node false (.node false (.node false (.node false .empty (.node false (.node false (.node true .empty .empty) .empty) .empty)) .empty) .empty) .empty) .empty)))) (.node false (.node true (.node true .empty (.node true .empty .empty)) .empty) .empty)) (.node false (.node true (.node false (.node true .empty (.node true .empty .empty)) .empty) (.node true (.node false (.node true .empty .empty) .empty) .empty)) .empty)) (.node false (.node true (.node true (.node false .empty (.node true .empty .empty)) .empty) .empty) (.node true .empty .empty))) (.node false (.node true (.node false (.node true .empty .empty) (.node true .empty .empty)) .empty) (.node true .empty .empty))) (.node true (.node true (.node true (.node true .empty (.node true (.node false (.node true .empty .empty) .empty) .empty)) (.node true (.node false .empty (.node false (.node false (.node false (.node false .empty (.node true .empty .empty)) .empty) (.node true (.node false (.node true .empty .empty) .empty) .empty)) .empty)) (.node false (.node false (.node false (.node false (.node false .empty (.node true .empty .empty)) .empty) .empty) .empty) (.node false (.node false (.node true .empty .empty) .empty) .empty)))) (.node true (.node false (.node true .empty .empty) .empty) .empty)) (.node true (.node false (.node false (.node false .empty (.node false .empty (.node true .empty .empty))) .empty) (.node false (.node false .empty (.node true .empty .empty)) .empty)) (.node false .empty (.node false (.node false (.node true .empty .empty) .empty) .empty))))) (.node true (.node false (.node true (.node false (.node true .empty (.node true (.node false (.node true .empty .empty) .empty) .empty)) .empty) (.node true (.node false (.node true .empty .empty) .empty) .empty)) .empty) (.node true (.node false (.node true .empty .empty) (.node false (.node false .empty (.node true .empty .empty)) .empty)) .empty))) (.node false (.node true (.node true (.node true .empty .empty) (.node true (.node false .empty (.node false (.node false .empty (.node true .empty .empty)) .empty)) (.node false .empty (.node false (.node false (.node true .empty .empty) .empty) .empty)))) .empty) .empty)) (.node false (.node false (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false .empty (.node true .empty .empty)) .empty) .empty) .empty) .empty) .empty) (.node true .empty .empty)) .empty) .empty) (.node false (.node false (.node false (.node false (.node true (.node true (.node false (.node false (.node false (.node true .empty (.node true .empty (.node true .empty .empty))) .empty) .empty) .empty) (.node true (.node true (.node true (.node true .empty (.node true .empty .empty)) .empty) .empty) (.node true .empty .empty))) (.node true (.node true (.node true (.node true .empty .empty) (.node true .empty .empty)) .empty) (.node true .empty .empty))) .empty) .empty) (.node false (.node true (.node false (.node true .empty .empty) .empty) .empty) .empty)) (.node false (.node false (.node true (.node true (.node true (.node false (.node false (.node false (.node false (.node true .empty (.node true .empty .empty)) .empty) .empty) .empty) .empty) .empty) (.node true .empty .empty)) .empty) .empty) (.node false (.node false (.node false (.node false (.node true (.node true (.node false (.node false (.node false (.node true .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)))))

private def initWTrieLit : WTrie :=
  (.node false (.node false (.node false (.node false (.node false (.node false (.node false (.node false (.node false (.node false .empty (.node true (.node false (.node true .empty .empty) .empty) .empty)) .empty) .empty) .empty) (.node true (.node false (.node false (.node true (.node false (.node false (.node true .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node true (.node false (.node true .empty .empty) .empty) .empty)) .empty) .empty) (.node false (.node false (.node false (.node false (.node false (.node false (.node false (.node false (.node true (.node false (.node true .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty)) (.node false (.node true (.node false (.node true (.node false (.node false (.node false (.node false (.node false (.node true (.node false (.node true .empty .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) .empty) (.node true (.node false .empty (.node true .empty .empty)) .empty)))

private theorem badSeedTrieLit_eq :
    badSeedTrieLit = wtOfList (badSeedCerts.map fun p => wEnc p.1) := by
  decide +kernel

private theorem initWTrieLit_eq :
    initWTrieLit = wtOfList (seedRuns.map wRunsWord) := by
  decide +kernel

private def badSeedTrie : WTrie := badSeedTrieLit

private theorem isCode_subset_here {A : Type*} {C D : Set (List A)} (hD : IsCode D) (hsub : C ⊆ D) :
    IsCode C :=
  ⟨fun _ hx => hD.ne_nil (hsub hx),
   fun _ _ h₁ h₂ hflat =>
     hD.unique (fun x hx => hsub (h₁ x hx)) (fun y hy => hsub (h₂ y hy)) hflat⟩

private theorem not_mem_C_of_wtMem_badSeedTrie {C : Set (List AB)} (hC : IsCode C)
    (hseed : ∀ w ∈ seedM2, w ∈ C) {w : List AB}
    (hmem : wtMem badSeedTrie (wEnc w).1 (wEnc w).2 = true) : w ∉ C := by
  have hinv : WTInv (badSeedCerts.map Prod.fst) badSeedTrie := by
    rw [badSeedTrie, badSeedTrieLit_eq]
    simpa [List.map_map, Function.comp_def] using WTInv_wtOfList (badSeedCerts.map Prod.fst)
  have hw_in : w ∈ badSeedCerts.map Prod.fst := (hinv w).mp hmem
  rcases List.mem_map.mp hw_in with ⟨p, hp, rfl⟩
  have hfail : verifyUDFail (p.1 :: seedM2) p.2.1 p.2.2 = true :=
    List.all_eq_true.mp badSeedCerts_valid p hp
  have hncode := not_isCode_of_verifyUDFail hfail
  intro hwC
  apply hncode
  refine isCode_subset_here hC fun u hu => ?_
  rcases List.mem_cons.mp hu with rfl | hus
  · exact hwC
  · exact hseed u hus

end SeedAndBadWordDictionary

section CertificateChecker

mutual
private inductive ChildAction where
  | pruneSeed : ChildAction
  | pruneUD : List ℕ → List ℕ → ChildAction
  | step : FlowTree → ChildAction
  deriving Repr

private inductive FlowTree where
  | killMid : List ℕ → List ((ℕ × ℕ) × (List ℕ × List ℕ)) → FlowTree
  | branch : List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))) → List ChildAction → FlowTree
  deriving Repr
end

private structure FlowState where
  pLayers : List RunPoly
  qLayers : List RunPoly
  partialW : List W
  partialT : WTrie
  partialR : List (List ℕ)
  pTops : List (List ℕ)
  qTops : List (List ℕ)
  deriving DecidableEq, Repr

private def initStateC : FlowState :=
  let sw := seedRuns.map wRunsWord
  ⟨initPastP, initPastQ, sw, initWTrieLit, seedRuns, [[1]], []⟩

private def midOfRuns (rs : List ℕ) : List ℕ := (rs.drop 1).dropLast

private def listNodupB {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && listNodupB xs

private def extractMidPair (mid : List ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | i :: rest =>
    if rest.isEmpty then none
    else if rest.dropLast == mid then some (i, rest.getLast!)
    else none

private def knownForMid (pastP pastQ : List RunPoly) (r : ℕ) (mid : List ℕ) : List ((ℕ × ℕ) × ℤ) :=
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

private def pairMergeAux (k : ℕ × ℕ) (v : ℤ) : List ((ℕ × ℕ) × ℤ) → List ((ℕ × ℕ) × ℤ)
  | [] => if v == 0 then [] else [(k, v)]
  | (k0, v0) :: rest =>
    if k == k0 then
      let nv := v0 + v
      if nv == 0 then rest else (k0, nv) :: rest
    else (k0, v0) :: pairMergeAux k v rest

private def pairNormFast (L : List ((ℕ × ℕ) × ℤ)) : List ((ℕ × ℕ) × ℤ) :=
  L.foldl (fun acc (k, v) => if v == 0 then acc else pairMergeAux k v acc) []

private def partImpossible (g : BlockGraph) (must may : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℤ) : Bool :=
  g.parts.any fun part =>
    let total := (part.map f).sum
    let mandatory := (part.filter must).length
    if total == 0 && mandatory == 0 then false
    else
      let optional := (part.filter fun v => !must v && may v).length
      total < (mandatory : ℤ) || ((mandatory + optional : ℕ) : ℤ) < total

private def checkDisWitnessesW (mid : List ℕ) (partialW : List W)
    (dis : List ((ℕ × ℕ) × (List ℕ × List ℕ))) : Bool :=
  dis.all fun (v, (xs, ys)) =>
    verifyUDFailW (wRunsWord (v.1 :: mid ++ [v.2]) :: partialW) xs ys

private def runBlockSolverC (mid : List ℕ) (knownMid : List ((ℕ × ℕ) × ℤ))
    (reqRuns : List (List ℕ)) (dis : List ((ℕ × ℕ) × (List ℕ × List ℕ))) :
    List (RunPoly × RunPoly × List (List ℕ)) :=
  let reqMid : List (ℕ × ℕ) := reqRuns.filterMap (extractMidPair mid)
  let disKeys : List (ℕ × ℕ) := dis.map Prod.fst
  let kn := pairNormFast knownMid
  let must : ℕ × ℕ → Bool := fun v => reqMid.elem v
  let may : ℕ × ℕ → Bool := fun v =>
    let w := wRunsWord (v.1 :: mid ++ [v.2])
    !(wtMem badSeedTrie w.1 w.2) && !(disKeys.elem v)
  let f : ℕ × ℕ → ℤ := fun v => pairCoeff kn v
  let bg := bgC.getD mid.sum default
  if partImpossible bg must may f then []
  else
    (solveBlockC bg must may f).map fun (pL, qL, vis) =>
      let pM := pL.reverse.map fun (v, c) => (v.1 :: mid ++ [v.2], c)
      let qM := qL.reverse.map fun (v, c) => (v.1 :: mid ++ [v.2], c)
      let visSorted := bg.vertices.filter (vis.elem ·)
      let codeM := visSorted.map fun v => v.1 :: mid ++ [v.2]
      (pM, qM, codeM)

private def branchCombos (rank : ℕ) (st : FlowState)
    (activeInfo : List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ)))) :
    Option (List (List (RunPoly × RunPoly × List (List ℕ)))) :=
  let known := knownRaw st.pLayers st.qLayers rank
  let reqRuns := st.partialR.filter fun rs => rs.length == rank + 1
  let mids := activeInfo.map Prod.fst
  if !(listNodupB mids &&
      mids.all (fun mid => mid.length == rank - 1 && mid.sum ≤ 4) &&
      mids.elem (List.replicate (rank - 1) 0) &&
      (rpNorm (known.filter fun (k, _) => !(mids.elem (midOfRuns k)))).isEmpty &&
      reqRuns.all (fun k => mids.elem (midOfRuns k))) then none
  else if !(activeInfo.all fun (mid, dis) => checkDisWitnessesW mid st.partialW dis) then none
  else
    let framesOpts := activeInfo.map fun (mid, dis) =>
      let knownMid : List ((ℕ × ℕ) × ℤ) := known.filterMap fun (k, v) =>
        if v == 0 then none else (extractMidPair mid k).map fun ij => (ij, v)
      runBlockSolverC mid knownMid reqRuns dis
    if framesOpts.any (·.isEmpty) then none
    else
      let frames := framesOpts.filter fun opts =>
        match opts with
        | [([], [], [])] => false
        | _ => true
      some (listProduct frames)

private def advanceNewRuns (st : FlowState) (choices : List (RunPoly × RunPoly × List (List ℕ))) :
    RunPoly × RunPoly × List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  let pR : RunPoly := choices.flatMap (·.1)
  let qR : RunPoly := choices.flatMap (·.2.1)
  let codeR : List (List ℕ) := choices.flatMap (·.2.2)
  let newPTops := st.pTops ++ pR.filterMap fun (rs, _) =>
    if rpCoeff pR rs != 0 && rs.sum == 1 then some rs else none
  let newQTops := st.qTops ++ qR.filterMap fun (rs, _) =>
    if rpCoeff qR rs != 0 && rs.sum == 2 then some rs else none
  let forcedRuns := newPTops.flatMap fun rs1 =>
    newQTops.map fun rs2 => mergeRuns 1 rs1 rs2
  (pR, qR, codeR, newPTops, newQTops, codeR ++ forcedRuns)

private def advanceState (st : FlowState) (choices : List (RunPoly × RunPoly × List (List ℕ))) :
    FlowState :=
  let (pR, qR, _, newPTops, newQTops, newRuns) := advanceNewRuns st choices
  let ext := wExtendRuns st.partialW st.partialT st.partialR newRuns
  ⟨st.pLayers ++ [pR], st.qLayers ++ [qR], ext.1, ext.2.1, ext.2.2, newPTops, newQTops⟩

mutual
private def checkChildAction (rank : ℕ) (st : FlowState)
    (choices : List (RunPoly × RunPoly × List (List ℕ))) : ChildAction → Bool
  | .pruneSeed =>
      let (_, _, _, _, _, newRuns) := advanceNewRuns st choices
      newRuns.any fun rs => let w := wRunsWord rs; wtMem badSeedTrie w.1 w.2
  | .pruneUD xs ys =>
      let (_, _, _, _, _, newRuns) := advanceNewRuns st choices
      let ext := wExtendRuns st.partialW st.partialT st.partialR newRuns
      verifyUDFailW ext.1 xs ys
  | .step sub =>
      checkFlowTree (rank + 1) (advanceState st choices) sub

private def checkFlowTree (rank : ℕ) (st : FlowState) : FlowTree → Bool
  | .killMid mid dis =>
      let knownMid := knownForMid st.pLayers st.qLayers rank mid
      let reqRuns := st.partialR.filter fun rs => rs.length == rank + 1
      (mid.length == rank - 1 && mid.sum ≤ 4) &&
      checkDisWitnessesW mid st.partialW dis &&
      (runBlockSolverC mid knownMid reqRuns dis).isEmpty
  | .branch activeInfo children =>
      match branchCombos rank st activeInfo with
      | none => false
      | some combos =>
        combos.length == children.length &&
        checkFlowChildren rank st combos children

private def checkFlowChildren (rank : ℕ) (st : FlowState) :
    List (List (RunPoly × RunPoly × List (List ℕ))) → List ChildAction → Bool
  | [], [] => true
  | c :: cs, ch :: chs =>
      checkChildAction rank st c ch && checkFlowChildren rank st cs chs
  | _, _ => false
end

private def sub00ActiveInfo : List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))) :=
  [([0, 0, 0], []), ([0, 1, 0], []), ([1, 0, 0], []), ([1, 1, 0], [])]

private def sub00Ch0 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))])] [
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ]),
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], []), ([0, 0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 1, 0, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ]),
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], []), ([0, 0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([1, 0, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ]),
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], []), ([0, 0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 1, 0], []), ([0, 1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ]),
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], []), ([0, 0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 1, 0], []), ([0, 1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([1, 0, 0, 0, 0, 1], [])] [
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], [((0, 1), ([2, 0], [3, 18])), ((2, 0), ([17, 38], [0, 30]))]), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ]),
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], [((0, 1), ([2, 0], [3, 18])), ((2, 0), ([17, 38], [0, 30]))]), ([0, 0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], [((0, 1), ([2, 0], [3, 18])), ((2, 0), ([17, 40], [0, 30]))]), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ]),
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], [((0, 1), ([2, 0], [3, 18])), ((2, 0), ([17, 40], [0, 30]))]), ([0, 0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], [((0, 1), ([2, 0], [3, 18])), ((2, 0), ([17, 40], [0, 30]))]), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ]),
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], [((0, 1), ([2, 0], [3, 18])), ((2, 0), ([17, 40], [0, 30]))]), ([0, 0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], [((0, 1), ([2, 0], [3, 18])), ((2, 0), ([17, 42], [0, 30]))]), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 1, 0], []), ([0, 1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ]),
        .step (.branch [([0, 0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 0, 1], [((0, 1), ([2, 0], [3, 18])), ((2, 0), ([17, 42], [0, 30]))]), ([0, 0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 0, 1, 0, 1], []), ([0, 0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 1, 0], []), ([0, 1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0, 0], []), ([1, 0, 0, 0, 1, 1, 0], [])] [
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 0, 0, 0, 0] []),
          .pruneSeed,
          .pruneSeed,
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] []),
          .step (.killMid [0, 0, 0, 0, 1, 0, 0, 0] [])
        ])
      ])
    ]),
    .pruneUD [1, 12, 1, 17] [2, 26]
  ])

private def sub00Ch1 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 1, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch2 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 1, 0, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 0, 0], [((2, 0), ([26, 9], [0, 7]))]), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([1, 0, 0, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch3 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 0, 0], [((2, 0), ([26, 9], [0, 7]))]), ([0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch4 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([1, 0, 1, 0], []), ([2, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 1, 0] [((0, 0), ([9, 0], [10, 28]))])
      ])
    ]),
    .pruneUD [8, 28] [9, 0, 27]
  ])

private def sub00Ch5 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 1, 0], []), ([0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch6 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 0, 0], [((2, 0), ([26, 9], [0, 7]))]), ([0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch7 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 0, 0], [((2, 0), ([26, 9], [0, 7]))]), ([0, 0, 1, 1, 0], []), ([0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch8 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([1, 0, 0, 0], []), ([2, 0, 0, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 1, 0, 0, 0], [((2, 0), ([17, 2, 9], [0, 7]))]), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 1, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 28]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch9 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 0], [((2, 0), ([17, 2, 9], [0, 7]))]), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 29]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch10 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 0, 0], [((2, 0), ([26, 9], [0, 7]))]), ([0, 1, 0, 0, 0], [((2, 0), ([17, 2, 9], [0, 7]))]), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch11 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 0, 0], [((2, 0), ([26, 9], [0, 7]))]), ([0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 0], [((2, 0), ([17, 2, 9], [0, 7]))]), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch12 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 1, 0, 0, 0], [((2, 0), ([17, 2, 9], [0, 7]))]), ([0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))]),
        .step (.killMid [0, 0, 0, 2, 0, 0, 0] [((0, 1), ([9, 0], [10, 29]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch13 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 0], [((2, 0), ([17, 2, 9], [0, 7]))]), ([0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], [((0, 1), ([9, 0], [10, 23]))]), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 1, 0] [((0, 0), ([9, 0], [10, 30]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch14 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 0, 0], [((2, 0), ([26, 9], [0, 7]))]), ([0, 1, 0, 0, 0], [((2, 0), ([17, 2, 9], [0, 7]))]), ([0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], [((0, 0), ([9, 0], [10, 24]))]), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 30]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Ch15 : ChildAction :=
  .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
    .step (.branch [([0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 1], []), ([0, 0, 0, 1, 0], []), ([0, 0, 1, 0, 0], [((2, 0), ([26, 9], [0, 7]))]), ([0, 0, 1, 1, 0], []), ([0, 1, 0, 0, 0], [((2, 0), ([17, 2, 9], [0, 7]))]), ([0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))])
      ]),
      .step (.branch [([0, 0, 0, 0, 0, 0], []), ([0, 0, 0, 0, 0, 1], [((2, 0), ([17, 7, 9], [0, 7]))]), ([0, 0, 0, 0, 1, 0], []), ([0, 0, 0, 1, 0, 0], []), ([0, 0, 0, 1, 1, 0], []), ([0, 0, 1, 0, 0, 0], []), ([0, 0, 1, 0, 1, 0], []), ([0, 1, 0, 0, 1, 0], []), ([1, 0, 0, 0, 0, 1], []), ([1, 0, 0, 0, 1, 0], []), ([1, 0, 0, 1, 0, 0], []), ([1, 0, 0, 1, 1, 0], []), ([1, 0, 1, 0, 0, 0], []), ([1, 0, 1, 0, 1, 0], []), ([1, 1, 0, 0, 1, 0], []), ([2, 0, 0, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))]),
        .step (.killMid [0, 0, 0, 1, 1, 0, 0] [((0, 1), ([9, 0], [10, 31]))])
      ])
    ]),
    .pruneSeed
  ])

private def sub00Children : List ChildAction := [sub00Ch0, sub00Ch1, sub00Ch2, sub00Ch3, sub00Ch4, sub00Ch5, sub00Ch6, sub00Ch7, sub00Ch8, sub00Ch9, sub00Ch10, sub00Ch11, sub00Ch12, sub00Ch13, sub00Ch14, sub00Ch15]

private def sub0ActiveInfo : List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))) :=
  [([0, 0], [((2, 0), ([17, 9], [0, 7])), ((4, 0), ([14, 17, 9], [0, 7]))]), ([1, 0], [])]

private def sub0Ch1 : ChildAction :=
  .pruneUD [0, 12, 0, 15] [2, 20]

private def sub0Ch2 : ChildAction :=
  .pruneSeed

private def sub0Ch3 : ChildAction :=
  .pruneSeed

private def sub0ChildrenRest : List ChildAction := [sub0Ch1, sub0Ch2, sub0Ch3]

private def rootActiveInfo : List (List ℕ × List ((ℕ × ℕ) × (List ℕ × List ℕ))) :=
  [([0], []), ([1], [])]

private def rootCh1 : ChildAction :=
  .step (.branch [([0, 0], [((2, 0), ([17, 9], [0, 7])), ((4, 0), ([14, 17, 9], [0, 7]))]), ([0, 1], []), ([1, 0], []), ([1, 1], [])] [
    .step (.branch [([0, 0, 0], []), ([0, 0, 1], [((2, 0), ([19, 9], [0, 7]))]), ([0, 1, 0], []), ([1, 0, 0], []), ([1, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([1, 0, 0, 1], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 1], []), ([1, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ])
    ]),
    .pruneSeed,
    .pruneSeed,
    .pruneSeed
  ])

private def rootCh2 : ChildAction :=
  .step (.branch [([0, 0], [((2, 0), ([16, 9], [0, 7])), ((4, 0), ([14, 16, 9], [0, 7]))]), ([1, 0], []), ([2, 0], [])] [
    .step (.branch [([0, 0, 0], []), ([0, 1, 0], [((2, 0), ([16, 1, 9], [0, 7]))]), ([1, 0, 0], []), ([1, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneUD [1, 12, 28] [2, 34]
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([1, 0, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneUD [1, 12, 28] [2, 37]
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ])
    ]),
    .pruneUD [0, 12, 19] [2, 23],
    .pruneSeed,
    .pruneSeed
  ])

private def rootCh3 : ChildAction :=
  .step (.branch [([0, 0], [((2, 0), ([16, 9], [0, 7])), ((4, 0), ([14, 16, 9], [0, 7]))]), ([0, 1], []), ([1, 0], []), ([1, 1], []), ([2, 0], [])] [
    .step (.branch [([0, 0, 0], []), ([0, 0, 1], [((2, 0), ([19, 9], [0, 7]))]), ([0, 1, 0], [((2, 0), ([16, 1, 9], [0, 7]))]), ([1, 0, 0], []), ([1, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ])
    ]),
    .pruneSeed,
    .pruneSeed,
    .pruneSeed
  ])

private def rootCh4 : ChildAction :=
  .step (.killMid [0, 0] [])

private def rootCh5 : ChildAction :=
  .step (.killMid [0, 0] [])

private def rootCh6 : ChildAction :=
  .step (.killMid [0, 0] [])

private def rootCh7 : ChildAction :=
  .step (.killMid [0, 0] [])

private def rootCh8 : ChildAction :=
  .pruneUD [0, 18] [1, 16]

private def rootCh9 : ChildAction :=
  .pruneSeed

private def rootCh10 : ChildAction :=
  .pruneUD [0, 18] [1, 15]

private def rootCh11 : ChildAction :=
  .pruneSeed

private def rootCh12 : ChildAction :=
  .step (.branch [([0, 0], [((2, 0), ([14, 0, 7], [17, 9])), ((4, 0), ([17, 9], [0, 7]))]), ([1, 0], []), ([2, 0], []), ([3, 0], [])] [
    .step (.branch [([0, 0, 0], []), ([0, 1, 0], []), ([0, 2, 0], []), ([1, 0, 0], []), ([1, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 2, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 0], []), ([1, 0, 2, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 3, 0] [((0, 0), ([9, 0], [10, 22]))]),
        .pruneSeed
      ])
    ]),
    .pruneSeed,
    .pruneSeed,
    .pruneSeed
  ])

private def rootCh13 : ChildAction :=
  .step (.branch [([0, 0], [((2, 0), ([14, 0, 7], [17, 9])), ((4, 0), ([17, 9], [0, 7]))]), ([0, 1], []), ([1, 0], []), ([1, 1], []), ([2, 0], []), ([3, 0], [])] [
    .step (.branch [([0, 0, 0], []), ([0, 0, 1], [((2, 0), ([19, 9], [0, 7]))]), ([0, 1, 0], []), ([0, 2, 0], []), ([1, 0, 0], []), ([1, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 1], []), ([1, 0, 2, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 2, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ])
    ]),
    .pruneSeed,
    .pruneSeed,
    .pruneSeed
  ])

private def rootCh14 : ChildAction :=
  .step (.branch [([0, 0], [((2, 0), ([14, 0, 7], [17, 9])), ((4, 0), ([17, 9], [0, 7]))]), ([1, 0], []), ([2, 0], []), ([3, 0], [])] [
    .step (.branch [([0, 0, 0], []), ([0, 1, 0], [((2, 0), ([1, 0, 7], [23, 1, 9]))]), ([0, 2, 0], []), ([1, 0, 0], []), ([1, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], [((0, 1), ([9, 0], [10, 18]))]), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 2, 0] [((0, 1), ([9, 0], [10, 22]))]),
        .pruneSeed
      ])
    ]),
    .pruneSeed,
    .pruneSeed,
    .pruneSeed
  ])

private def rootCh15 : ChildAction :=
  .step (.branch [([0, 0], [((2, 0), ([14, 0, 7], [17, 9])), ((4, 0), ([17, 9], [0, 7]))]), ([0, 1], []), ([1, 0], []), ([1, 1], []), ([2, 0], []), ([3, 0], [])] [
    .step (.branch [([0, 0, 0], []), ([0, 0, 1], [((2, 0), ([19, 9], [0, 7]))]), ([0, 1, 0], [((2, 0), ([1, 0, 7], [25, 1, 9]))]), ([0, 2, 0], []), ([1, 0, 0], []), ([1, 1, 0], [])] [
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ]),
      .step (.branch [([0, 0, 0, 0], []), ([0, 0, 0, 1], []), ([0, 0, 1, 0], []), ([0, 0, 2, 0], []), ([0, 1, 0, 0], []), ([0, 1, 1, 0], []), ([1, 0, 0, 0], []), ([1, 0, 0, 1], []), ([1, 0, 1, 0], []), ([1, 0, 2, 0], []), ([1, 1, 0, 0], []), ([1, 1, 1, 0], []), ([2, 0, 0, 0], []), ([2, 0, 1, 0], [])] [
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed,
        .step (.killMid [0, 0, 0, 1, 1] [((0, 1), ([9, 0], [10, 23]))]),
        .pruneSeed
      ])
    ]),
    .pruneSeed,
    .pruneSeed,
    .pruneSeed
  ])

private def rootChildrenRest : List ChildAction := [rootCh1, rootCh2, rootCh3, rootCh4, rootCh5, rootCh6, rootCh7, rootCh8, rootCh9, rootCh10, rootCh11, rootCh12, rootCh13, rootCh14, rootCh15]

private def rootCombo0 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0], 1)], [[1, 0, 1], [2, 0, 0]]), ([], [], [[0, 1, 1]])]
private def rootCombo1 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0], 1)], [[1, 0, 1], [2, 0, 0]]), ([], [([0, 1, 1], 1)], [[2, 1, 1]])]
private def rootCombo2 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0], 1), ([1, 0, 1], 1)], [[2, 0, 0], [3, 0, 1]]), ([], [], [[0, 1, 1]])]
private def rootCombo3 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0], 1), ([1, 0, 1], 1)], [[2, 0, 0], [3, 0, 1]]), ([], [([0, 1, 1], 1)], [[2, 1, 1]])]
private def rootCombo4 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0], 1)], [([0, 0, 1], 1)], [[1, 0, 1], [2, 0, 1]]), ([], [], [[0, 1, 1]])]
private def rootCombo5 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0], 1)], [([0, 0, 1], 1)], [[1, 0, 1], [2, 0, 1]]), ([], [([0, 1, 1], 1)], [[2, 1, 1]])]
private def rootCombo6 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0], 1)], [([0, 0, 1], 1), ([1, 0, 1], 1)], [[2, 0, 1], [3, 0, 1]]), ([], [], [[0, 1, 1]])]
private def rootCombo7 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0], 1)], [([0, 0, 1], 1), ([1, 0, 1], 1)], [[2, 0, 1], [3, 0, 1]]), ([], [([0, 1, 1], 1)], [[2, 1, 1]])]
private def rootCombo8 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 1], 1), ([0, 0, 0], 1)], [([0, 0, 2], 1)], [[1, 0, 1], [2, 0, 2]]), ([], [], [[0, 1, 1]])]
private def rootCombo9 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 1], 1), ([0, 0, 0], 1)], [([0, 0, 2], 1)], [[1, 0, 1], [2, 0, 2]]), ([], [([0, 1, 1], 1)], [[2, 1, 1]])]
private def rootCombo10 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 1], 1), ([0, 0, 0], 1)], [([0, 0, 2], 1), ([1, 0, 1], 1)], [[2, 0, 2], [3, 0, 1]]), ([], [], [[0, 1, 1]])]
private def rootCombo11 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 1], 1), ([0, 0, 0], 1)], [([0, 0, 2], 1), ([1, 0, 1], 1)], [[2, 0, 2], [3, 0, 1]]), ([], [([0, 1, 1], 1)], [[2, 1, 1]])]
private def rootCombo12 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0], 1), ([2, 0, 0], 1)], [[1, 0, 1], [4, 0, 0]]), ([], [], [[0, 1, 1]])]
private def rootCombo13 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0], 1), ([2, 0, 0], 1)], [[1, 0, 1], [4, 0, 0]]), ([], [([0, 1, 1], 1)], [[2, 1, 1]])]
private def rootCombo14 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0], 1), ([2, 0, 0], 1), ([1, 0, 1], 1)], [[3, 0, 1], [4, 0, 0]]), ([], [], [[0, 1, 1]])]
private def rootCombo15 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0], 1), ([2, 0, 0], 1), ([1, 0, 1], 1)], [[3, 0, 1], [4, 0, 0]]), ([], [([0, 1, 1], 1)], [[2, 1, 1]])]
private def rootCombosLit : List (List (RunPoly × RunPoly × List (List ℕ))) := [rootCombo0, rootCombo1, rootCombo2, rootCombo3, rootCombo4, rootCombo5, rootCombo6, rootCombo7, rootCombo8, rootCombo9, rootCombo10, rootCombo11, rootCombo12, rootCombo13, rootCombo14, rootCombo15]
private def st3Lit : FlowState := { pLayers := [[([0], 1), ([1], 1)], [([0, 0], 1)], []], qLayers := [[([0], 1)], [([0, 1], 1)], [([0, 0, 0], 1)]], partialW := [(2, 1), (4, 1), (10, 1), (12, 1), (10, 2), (12, 2), (5, 16), (7, 16), (6, 32), (9, 32), (12, 32), (10, 512), (12, 512), (2, 3), (4, 11), (4, 9), (4, 3), (4, 10)], partialT := WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.empty) (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty))) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.node true (WTrie.node false (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty))) (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty))) (WTrie.empty)) (WTrie.empty)) (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.node true (WTrie.empty) (WTrie.empty))) (WTrie.empty))) (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.node true (WTrie.empty) (WTrie.empty))) (WTrie.empty)) (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.node true (WTrie.empty) (WTrie.empty))) (WTrie.empty))), partialR := [[1, 0], [1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [2], [2, 1], [1, 0, 1], [2, 0, 0], [0, 1, 1]], pTops := [[1]], qTops := [] }
private def sub0Combo0 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0, 1], 1)], [[1, 0, 0, 0], [2, 0, 0, 1]]), ([], [([0, 1, 0, 0], 1)], [[2, 1, 0, 0]])]
private def sub0Combo1 : List (RunPoly × RunPoly × List (List ℕ)) := [([], [([0, 0, 0, 1], 1)], [[1, 0, 0, 0], [2, 0, 0, 1]]), ([([0, 1, 0, 0], 1)], [([0, 1, 0, 1], 1)], [[2, 1, 0, 1]])]
private def sub0Combo2 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 1], 1)], [([0, 0, 0, 2], 1)], [[1, 0, 0, 0], [2, 0, 0, 2]]), ([], [([0, 1, 0, 0], 1)], [[2, 1, 0, 0]])]
private def sub0Combo3 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 1], 1)], [([0, 0, 0, 2], 1)], [[1, 0, 0, 0], [2, 0, 0, 2]]), ([([0, 1, 0, 0], 1)], [([0, 1, 0, 1], 1)], [[2, 1, 0, 1]])]
private def sub0CombosLit : List (List (RunPoly × RunPoly × List (List ℕ))) := [sub0Combo0, sub0Combo1, sub0Combo2, sub0Combo3]
private def st4Lit : FlowState := { pLayers := [[([0], 1), ([1], 1)], [([0, 0], 1)], [], []], qLayers := [[([0], 1)], [([0, 1], 1)], [([0, 0, 0], 1)], [([0, 0, 0, 1], 1), ([0, 1, 0, 0], 1)]], partialW := [(2, 1), (4, 1), (10, 1), (12, 1), (10, 2), (12, 2), (5, 16), (7, 16), (6, 32), (9, 32), (12, 32), (10, 512), (12, 512), (2, 3), (4, 11), (4, 9), (4, 3), (4, 10), (6, 35), (6, 11)], partialT := WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.empty) (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty))) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.node true (WTrie.node false (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty))) (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty))) (WTrie.empty)) (WTrie.empty)) (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.node true (WTrie.empty) (WTrie.empty))) (WTrie.empty))) (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.empty)) (WTrie.node true (WTrie.empty) (WTrie.empty))) (WTrie.empty)) (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.node false (WTrie.empty) (WTrie.node true (WTrie.empty) (WTrie.empty))) (WTrie.empty)) (WTrie.node true (WTrie.node false (WTrie.node true (WTrie.empty) (WTrie.empty)) (WTrie.empty)) (WTrie.empty))) (WTrie.empty))), partialR := [[1, 0], [1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [2], [2, 1], [1, 0, 1], [2, 0, 0], [0, 1, 1], [2, 0, 0, 1], [2, 1, 0, 0]], pTops := [[1]], qTops := [] }
private def sub00Combo0 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [], [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]]), ([], [], [[1, 0, 1, 0, 0]]), ([], [], [[0, 1, 0, 0, 1]]), ([], [], [[0, 1, 1, 0, 0]])]
private def sub00Combo1 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [], [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]]), ([], [], [[1, 0, 1, 0, 0]]), ([], [], [[0, 1, 0, 0, 1]]), ([], [([0, 1, 1, 0, 0], 1)], [[2, 1, 1, 0, 0]])]
private def sub00Combo2 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [], [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]]), ([], [], [[1, 0, 1, 0, 0]]), ([], [([0, 1, 0, 0, 1], 1)], [[2, 1, 0, 0, 1]]), ([], [], [[0, 1, 1, 0, 0]])]
private def sub00Combo3 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [], [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]]), ([], [], [[1, 0, 1, 0, 0]]), ([], [([0, 1, 0, 0, 1], 1)], [[2, 1, 0, 0, 1]]), ([], [([0, 1, 1, 0, 0], 1)], [[2, 1, 1, 0, 0]])]
private def sub00Combo4 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [], [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]]), ([], [([1, 0, 1, 0, 0], 1)], [[3, 0, 1, 0, 0]]), ([], [], [[0, 1, 0, 0, 1]]), ([], [], [[0, 1, 1, 0, 0]])]
private def sub00Combo5 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [], [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]]), ([], [([1, 0, 1, 0, 0], 1)], [[3, 0, 1, 0, 0]]), ([], [], [[0, 1, 0, 0, 1]]), ([], [([0, 1, 1, 0, 0], 1)], [[2, 1, 1, 0, 0]])]
private def sub00Combo6 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [], [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]]), ([], [([1, 0, 1, 0, 0], 1)], [[3, 0, 1, 0, 0]]), ([], [([0, 1, 0, 0, 1], 1)], [[2, 1, 0, 0, 1]]), ([], [], [[0, 1, 1, 0, 0]])]
private def sub00Combo7 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [], [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]]), ([], [([1, 0, 1, 0, 0], 1)], [[3, 0, 1, 0, 0]]), ([], [([0, 1, 0, 0, 1], 1)], [[2, 1, 0, 0, 1]]), ([], [([0, 1, 1, 0, 0], 1)], [[2, 1, 1, 0, 0]])]
private def sub00Combo8 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [([1, 0, 0, 0, 1], 1)], [[0, 0, 0, 0, 1], [3, 0, 0, 0, 1]]), ([], [], [[1, 0, 1, 0, 0]]), ([], [], [[0, 1, 0, 0, 1]]), ([], [], [[0, 1, 1, 0, 0]])]
private def sub00Combo9 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [([1, 0, 0, 0, 1], 1)], [[0, 0, 0, 0, 1], [3, 0, 0, 0, 1]]), ([], [], [[1, 0, 1, 0, 0]]), ([], [], [[0, 1, 0, 0, 1]]), ([], [([0, 1, 1, 0, 0], 1)], [[2, 1, 1, 0, 0]])]
private def sub00Combo10 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [([1, 0, 0, 0, 1], 1)], [[0, 0, 0, 0, 1], [3, 0, 0, 0, 1]]), ([], [], [[1, 0, 1, 0, 0]]), ([], [([0, 1, 0, 0, 1], 1)], [[2, 1, 0, 0, 1]]), ([], [], [[0, 1, 1, 0, 0]])]
private def sub00Combo11 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [([1, 0, 0, 0, 1], 1)], [[0, 0, 0, 0, 1], [3, 0, 0, 0, 1]]), ([], [], [[1, 0, 1, 0, 0]]), ([], [([0, 1, 0, 0, 1], 1)], [[2, 1, 0, 0, 1]]), ([], [([0, 1, 1, 0, 0], 1)], [[2, 1, 1, 0, 0]])]
private def sub00Combo12 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [([1, 0, 0, 0, 1], 1)], [[0, 0, 0, 0, 1], [3, 0, 0, 0, 1]]), ([], [([1, 0, 1, 0, 0], 1)], [[3, 0, 1, 0, 0]]), ([], [], [[0, 1, 0, 0, 1]]), ([], [], [[0, 1, 1, 0, 0]])]
private def sub00Combo13 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [([1, 0, 0, 0, 1], 1)], [[0, 0, 0, 0, 1], [3, 0, 0, 0, 1]]), ([], [([1, 0, 1, 0, 0], 1)], [[3, 0, 1, 0, 0]]), ([], [], [[0, 1, 0, 0, 1]]), ([], [([0, 1, 1, 0, 0], 1)], [[2, 1, 1, 0, 0]])]
private def sub00Combo14 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [([1, 0, 0, 0, 1], 1)], [[0, 0, 0, 0, 1], [3, 0, 0, 0, 1]]), ([], [([1, 0, 1, 0, 0], 1)], [[3, 0, 1, 0, 0]]), ([], [([0, 1, 0, 0, 1], 1)], [[2, 1, 0, 0, 1]]), ([], [], [[0, 1, 1, 0, 0]])]
private def sub00Combo15 : List (RunPoly × RunPoly × List (List ℕ)) := [([([0, 0, 0, 0, 0], 1)], [([1, 0, 0, 0, 1], 1)], [[0, 0, 0, 0, 1], [3, 0, 0, 0, 1]]), ([], [([1, 0, 1, 0, 0], 1)], [[3, 0, 1, 0, 0]]), ([], [([0, 1, 0, 0, 1], 1)], [[2, 1, 0, 0, 1]]), ([], [([0, 1, 1, 0, 0], 1)], [[2, 1, 1, 0, 0]])]
private def sub00CombosLit : List (List (RunPoly × RunPoly × List (List ℕ))) := [sub00Combo0, sub00Combo1, sub00Combo2, sub00Combo3, sub00Combo4, sub00Combo5, sub00Combo6, sub00Combo7, sub00Combo8, sub00Combo9, sub00Combo10, sub00Combo11, sub00Combo12, sub00Combo13, sub00Combo14, sub00Combo15]

private def sub00Tree : FlowTree := .branch sub00ActiveInfo sub00Children
private def sub0Tree : FlowTree := .branch sub0ActiveInfo (.step sub00Tree :: sub0ChildrenRest)
private def rootTree : FlowTree := .branch rootActiveInfo (.step sub0Tree :: rootChildrenRest)

private theorem root_combos_eq : (branchCombos 2 initStateC rootActiveInfo == some rootCombosLit) = true := by decide +kernel
private theorem st3_eq : advanceState initStateC rootCombo0 = st3Lit := by decide +kernel
private theorem sub0_combos_eq : (branchCombos 3 st3Lit sub0ActiveInfo == some sub0CombosLit) = true := by decide +kernel
private theorem st4_eq : advanceState st3Lit sub0Combo0 = st4Lit := by decide +kernel
private theorem sub00_combos_eq : (branchCombos 4 st4Lit sub00ActiveInfo == some sub00CombosLit) = true := by decide +kernel

private theorem sub00_ok_0 : checkChildAction 4 st4Lit sub00Combo0 sub00Ch0 = true := by decide +kernel
private theorem sub00_ok_1 : checkChildAction 4 st4Lit sub00Combo1 sub00Ch1 = true := by decide +kernel
private theorem sub00_ok_2 : checkChildAction 4 st4Lit sub00Combo2 sub00Ch2 = true := by decide +kernel
private theorem sub00_ok_3 : checkChildAction 4 st4Lit sub00Combo3 sub00Ch3 = true := by decide +kernel
private theorem sub00_ok_4 : checkChildAction 4 st4Lit sub00Combo4 sub00Ch4 = true := by decide +kernel
private theorem sub00_ok_5 : checkChildAction 4 st4Lit sub00Combo5 sub00Ch5 = true := by decide +kernel
private theorem sub00_ok_6 : checkChildAction 4 st4Lit sub00Combo6 sub00Ch6 = true := by decide +kernel
private theorem sub00_ok_7 : checkChildAction 4 st4Lit sub00Combo7 sub00Ch7 = true := by decide +kernel
private theorem sub00_ok_8 : checkChildAction 4 st4Lit sub00Combo8 sub00Ch8 = true := by decide +kernel
private theorem sub00_ok_9 : checkChildAction 4 st4Lit sub00Combo9 sub00Ch9 = true := by decide +kernel
private theorem sub00_ok_10 : checkChildAction 4 st4Lit sub00Combo10 sub00Ch10 = true := by decide +kernel
private theorem sub00_ok_11 : checkChildAction 4 st4Lit sub00Combo11 sub00Ch11 = true := by decide +kernel
private theorem sub00_ok_12 : checkChildAction 4 st4Lit sub00Combo12 sub00Ch12 = true := by decide +kernel
private theorem sub00_ok_13 : checkChildAction 4 st4Lit sub00Combo13 sub00Ch13 = true := by decide +kernel
private theorem sub00_ok_14 : checkChildAction 4 st4Lit sub00Combo14 sub00Ch14 = true := by decide +kernel
private theorem sub00_ok_15 : checkChildAction 4 st4Lit sub00Combo15 sub00Ch15 = true := by decide +kernel

private theorem sub0_ok_1 : checkChildAction 3 st3Lit sub0Combo1 sub0Ch1 = true := by decide +kernel
private theorem sub0_ok_2 : checkChildAction 3 st3Lit sub0Combo2 sub0Ch2 = true := by decide +kernel
private theorem sub0_ok_3 : checkChildAction 3 st3Lit sub0Combo3 sub0Ch3 = true := by decide +kernel

private theorem root_ok_1 : checkChildAction 2 initStateC rootCombo1 rootCh1 = true := by decide +kernel
private theorem root_ok_2 : checkChildAction 2 initStateC rootCombo2 rootCh2 = true := by decide +kernel
private theorem root_ok_3 : checkChildAction 2 initStateC rootCombo3 rootCh3 = true := by decide +kernel
private theorem root_ok_4 : checkChildAction 2 initStateC rootCombo4 rootCh4 = true := by decide +kernel
private theorem root_ok_5 : checkChildAction 2 initStateC rootCombo5 rootCh5 = true := by decide +kernel
private theorem root_ok_6 : checkChildAction 2 initStateC rootCombo6 rootCh6 = true := by decide +kernel
private theorem root_ok_7 : checkChildAction 2 initStateC rootCombo7 rootCh7 = true := by decide +kernel
private theorem root_ok_8 : checkChildAction 2 initStateC rootCombo8 rootCh8 = true := by decide +kernel
private theorem root_ok_9 : checkChildAction 2 initStateC rootCombo9 rootCh9 = true := by decide +kernel
private theorem root_ok_10 : checkChildAction 2 initStateC rootCombo10 rootCh10 = true := by decide +kernel
private theorem root_ok_11 : checkChildAction 2 initStateC rootCombo11 rootCh11 = true := by decide +kernel
private theorem root_ok_12 : checkChildAction 2 initStateC rootCombo12 rootCh12 = true := by decide +kernel
private theorem root_ok_13 : checkChildAction 2 initStateC rootCombo13 rootCh13 = true := by decide +kernel
private theorem root_ok_14 : checkChildAction 2 initStateC rootCombo14 rootCh14 = true := by decide +kernel
private theorem root_ok_15 : checkChildAction 2 initStateC rootCombo15 rootCh15 = true := by decide +kernel

private theorem sub00_ok : checkFlowTree 4 st4Lit sub00Tree = true := by
  dsimp only [sub00Tree]
  rw [checkFlowTree.eq_2, eq_of_beq sub00_combos_eq]
  dsimp only [sub00CombosLit, sub00Children]
  simp only [checkFlowChildren, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    sub00_ok_0, sub00_ok_1, sub00_ok_2, sub00_ok_3,
    sub00_ok_4, sub00_ok_5, sub00_ok_6, sub00_ok_7,
    sub00_ok_8, sub00_ok_9, sub00_ok_10, sub00_ok_11,
    sub00_ok_12, sub00_ok_13, sub00_ok_14, sub00_ok_15]

private theorem sub0_ok : checkFlowTree 3 st3Lit sub0Tree = true := by
  have h0 : checkChildAction 3 st3Lit sub0Combo0 (.step sub00Tree) = true := by
    rw [checkChildAction.eq_3, st4_eq]
    exact sub00_ok
  dsimp only [sub0Tree]
  rw [checkFlowTree.eq_2, eq_of_beq sub0_combos_eq]
  dsimp only [sub0CombosLit, sub0ChildrenRest]
  simp only [checkFlowChildren, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    h0, sub0_ok_1, sub0_ok_2, sub0_ok_3]

private theorem certBranchC_valid : checkFlowTree 2 initStateC rootTree = true := by
  have h0 : checkChildAction 2 initStateC rootCombo0 (.step sub0Tree) = true := by
    rw [checkChildAction.eq_3, st3_eq]
    exact sub0_ok
  dsimp only [rootTree]
  rw [checkFlowTree.eq_2, eq_of_beq root_combos_eq]
  dsimp only [rootCombosLit, rootChildrenRest]
  simp only [checkFlowChildren, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    h0, root_ok_1, root_ok_2, root_ok_3, root_ok_4, root_ok_5,
    root_ok_6, root_ok_7, root_ok_8, root_ok_9, root_ok_10,
    root_ok_11, root_ok_12, root_ok_13, root_ok_14, root_ok_15]


end CertificateChecker

section Soundness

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
        · subst hku; simp; omega
        · have hne : (k == u) = false := beq_false_of_ne hku
          simp [hne]
      · rw [ite_eq_right hnv, pairCoeff_cons, pairCoeff_cons]
        by_cases hku : k = u
        · subst hku; simp; ring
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
        subst hv0; simp
      · rw [ite_eq_right hv, ih, pairCoeff_pairMergeAux]
        ring
  simpa [pairNormFast] using hfold L []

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
  | nil => cases h : extractMidPair mid rs <;> simp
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
      rw [ih]; simp
    · rw [ite_eq_right hv]
      cases hk : extractMidPair mid k with
      | none =>
        rw [Option.map_none]; dsimp only; rw [ih]
        have hne : k ≠ ij.1 :: mid ++ [ij.2] := fun h => by
          have := extractMidPair_eq_some.mpr h
          rw [hk] at this; cases this
        simp only [List.cons_append] at hne ⊢
        simp [hne]
      | some p =>
        rw [Option.map_some]; dsimp only; rw [pairCoeff_cons, ih]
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

private theorem partChoices_eq_none_of_partImpossible (g : BlockGraph) (must may : ℕ × ℕ → Bool)
    (f : ℕ × ℕ → ℤ) (himp : partImpossible g must may f = true) :
    solveBlockC g must may f = [] := by
  dsimp only [solveBlockC]
  have hnone : ∀ (parts : List (List (ℕ × ℕ))),
      (parts.any fun part =>
        let total := (part.map f).sum
        let mandatory := (part.filter must).length
        if total == 0 && mandatory == 0 then false
        else
          let optional := (part.filter fun v => !must v && may v).length
          total < (mandatory : ℤ) || ((mandatory + optional : ℕ) : ℤ) < total) = true →
      parts.foldr (fun part accOpt =>
        match accOpt with
        | none => none
        | some acc =>
          let total := (part.map f).sum
          let mandatory := part.filter must
          if total == 0 && mandatory.isEmpty then some ([[]] :: acc)
          else
            let optional := part.filter (fun v => !must v && may v)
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
          by_cases hz : ((part.map f).sum == 0 && (part.filter must).length == 0) = true
          · rw [ite_eq_left hz] at hpart; cases hpart
          · have hle : (part.filter must).isEmpty = ((part.filter must).length == 0) := by
              cases part.filter must <;> rfl
            have hzf : ((part.map f).sum == 0 && (part.filter must).isEmpty) = false := by
              rw [hle]
              exact Bool.eq_false_iff.mpr hz
            rw [ite_eq_right (by rw [Bool.eq_false_iff.mpr hz]; decide)] at hpart
            rw [ite_eq_right (by rw [hzf]; decide), ite_eq_left hpart]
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
                  rw [htk]; rfl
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
                  rw [List.drop_left' hlen1]; rfl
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
    intro a ha; simp [pastP', List.getD, ha]
  have hq'_getD : ∀ b < r, pastQ'.getD b [] = if b < r - 1 then pastQ.getD b [] else trueTopQ := by
    intro b hb; simp [pastQ', List.getD, hb]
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
  have ht1_sum : ∀ (P Q : RunPoly) (a : ℕ) (_ha : a < r)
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
      have hQ_sum : ∀ (R : RunPoly) (_hR : ∀ y ∈ R, y.1.length = (r - 1 - a) + 1),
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
                apply hyd_ne; rw [h, list_dropLast_append_singleton]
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
  have ht2_sum : ∀ (P Q : RunPoly) (k : ℕ) (_hk : k < r - 1)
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
        rw [rpCoeff_cons]; ring
      rw [hsum_split']
      congr 1
      dsimp only
      have hQ_inner : ∀ (R : RunPoly) (_hR : ∀ y ∈ R, y.1.length = (r - (k + 1)) + 1),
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
              rw [hb1, hb0]; simp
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
                    simp only [eq_true hle1, Bool.false_eq_true, ↓reduceIte, zero_add]; ring
                  · simp only [eq_false hle1, ↓reduceIte]; ring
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
          rw [beq_false_of_ne hne]; simp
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
            rw [beq_false_of_ne hne]; simp)]
          rw [Finset.sum_singleton]
          have heq_xk : xk = i₀ :: mid.take k ++ [xk.getLast!] := by
            conv_lhs => rw [hxk_dec, hcond_top.1, hxp_eq]
          rw [beq_iff_eq.mpr heq_xk]; simp
        · rw [ite_eq_right hcond_top]
          symm; apply Finset.sum_eq_zero; intro lx hlx
          rw [Finset.mem_range] at hlx
          have hne : xk ≠ i₀ :: mid.take k ++ [lx] := fun h => by
            apply hcond_top
            refine ⟨by rw [h]; rfl, ?_⟩
            rw [h, list_getLast!_append_singleton]
            exact Nat.lt_succ_iff.mp hlx
          rw [beq_false_of_ne hne]; simp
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
      · have hkeq1 : k + 1 = r - 1 := by omega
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

private theorem edgeFlow_expectedEdgesC {inner : ℕ}
    (wP wQ : ℕ × ℕ → ℤ)
    (hP_supp : ∀ pi pj, 1 < pi + pj + inner → wP (pi, pj) = 0)
    (hQ_supp : ∀ qi qj, 2 < qi + qj + inner → wQ (qi, qj) = 0)
    (ci cj : ℕ) (hci : ci + cj + inner ≤ 4) :
    edgeFlow (expectedEdgesC inner)
      (fun ed => if ed.isQ then wQ ed.tail else wP ed.tail) (ci, cj) =
      ((if 1 ≤ cj then wP (ci, cj - 1) else 0) - wP (ci, cj)) +
      ((if 2 ≤ ci then wQ (ci - 2, cj) else 0) - wQ (ci, cj)) := by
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
  dsimp [expectedEdgesC]
  rw [hflat]
  have hitem : ∀ v ∈ expectedVertices 4 inner,
      edgeFlow
        ((if v.1 + v.2 + inner ≤ 1 then
            [{ tail := v, head := (v.1, v.2 + 1), isQ := false, isTop := v.1 + v.2 + inner == 1 }]
          else []) ++
         (if v.1 + v.2 + inner ≤ 2 then
            [{ tail := v, head := (v.1 + 2, v.2), isQ := true, isTop := v.1 + v.2 + inner == 2 }]
          else [])) w (ci, cj) =
      ((if (v.1, v.2 + 1) == (ci, cj) then if v.1 + v.2 + inner ≤ 1 then wP v else 0 else 0) -
       (if v == (ci, cj) then if v.1 + v.2 + inner ≤ 1 then wP v else 0 else 0)) +
      ((if (v.1 + 2, v.2) == (ci, cj) then if v.1 + v.2 + inner ≤ 2 then wQ v else 0 else 0) -
       (if v == (ci, cj) then if v.1 + v.2 + inner ≤ 2 then wQ v else 0 else 0)) := by
    rintro ⟨i, j⟩ _
    dsimp [edgeFlow, w]
    by_cases hd : i + j + inner ≤ 1 <;> by_cases he : i + j + inner ≤ 2 <;>
      simp [hd, he]
  rw [list_sum_map_eq_map _ _ _ hitem]
  rw [list_map_add_sum, list_map_sub_sum, list_map_sub_sum]
  have hnd : (expectedVertices 4 inner).Nodup := expectedVertices_nodup 4 inner
  have hp_head :
      ((expectedVertices 4 inner).map fun v =>
        if (v.1, v.2 + 1) == (ci, cj) then if v.1 + v.2 + inner ≤ 1 then wP v else 0 else 0).sum =
      if 1 ≤ cj then wP (ci, cj - 1) else 0 := by
    have hmap : ((expectedVertices 4 inner).map fun v =>
        if (v.1, v.2 + 1) == (ci, cj) then if v.1 + v.2 + inner ≤ 1 then wP v else 0 else 0) =
        ((expectedVertices 4 inner).map fun v =>
          if (ci, cj - 1) == v then
            if 1 ≤ cj ∧ ci + (cj - 1) + inner ≤ 1 then wP (ci, cj - 1) else 0
          else 0) := by
      refine List.map_congr_left fun ⟨i, j⟩ _ => ?_
      by_cases hqs_le : 1 ≤ cj
      · by_cases h1 : (i, j + 1) = (ci, cj)
        · have hci_eq : i = ci := (Prod.ext_iff.mp h1).1
          have hcj_eq : j + 1 = cj := (Prod.ext_iff.mp h1).2
          have hj_eq : j = cj - 1 := by omega
          subst hci_eq; subst hj_eq; simp [hqs_le]
        · have hne : (ci, cj - 1) ≠ (i, j) := fun h => by
            apply h1
            have hi : ci = i := (Prod.ext_iff.mp h).1
            have hj : cj - 1 = j := (Prod.ext_iff.mp h).2
            exact Prod.ext hi.symm (by omega)
          simp [beq_false_of_ne h1, beq_false_of_ne hne]
      · have hne1 : (i, j + 1) ≠ (ci, cj) := fun h => hqs_le (by
          have hj : j + 1 = cj := (Prod.ext_iff.mp h).2; omega)
        simp [beq_false_of_ne hne1, hqs_le]
    rw [hmap, sum_ite_eq_nodup _ hnd (ci, cj - 1) _]
    by_cases hqs_le : 1 ≤ cj
    · rw [ite_eq_left hqs_le]
      have hmem : (ci, cj - 1) ∈ expectedVertices 4 inner :=
        (mem_expectedVertices_iff 4 inner _).mpr (by omega)
      rw [ite_eq_left hmem]
      by_cases hd : ci + (cj - 1) + inner ≤ 1
      · simp [hqs_le, hd]
      · simp [hqs_le, hd, hP_supp ci (cj - 1) (by omega)]
    · rw [ite_eq_right hqs_le]; simp [hqs_le]
  have hp_tail :
      ((expectedVertices 4 inner).map fun v =>
        if v == (ci, cj) then if v.1 + v.2 + inner ≤ 1 then wP v else 0 else 0).sum = wP (ci, cj) := by
    have hmap : ((expectedVertices 4 inner).map fun v =>
        if v == (ci, cj) then if v.1 + v.2 + inner ≤ 1 then wP v else 0 else 0) =
        ((expectedVertices 4 inner).map fun v =>
          if (ci, cj) == v then if ci + cj + inner ≤ 1 then wP (ci, cj) else 0 else 0) := by
      refine List.map_congr_left fun v _ => ?_
      by_cases hv : v = (ci, cj)
      · subst hv; simp
      · simp [beq_false_of_ne hv, beq_false_of_ne (Ne.symm hv)]
    rw [hmap, sum_ite_eq_nodup _ hnd (ci, cj) _]
    have hmem : (ci, cj) ∈ expectedVertices 4 inner := (mem_expectedVertices_iff 4 inner _).mpr hci
    rw [ite_eq_left hmem]
    split_ifs with hd
    · rfl
    · exact (hP_supp ci cj (by omega)).symm
  have hq_head :
      ((expectedVertices 4 inner).map fun v =>
        if (v.1 + 2, v.2) == (ci, cj) then if v.1 + v.2 + inner ≤ 2 then wQ v else 0 else 0).sum =
      if 2 ≤ ci then wQ (ci - 2, cj) else 0 := by
    have hmap : ((expectedVertices 4 inner).map fun v =>
        if (v.1 + 2, v.2) == (ci, cj) then if v.1 + v.2 + inner ≤ 2 then wQ v else 0 else 0) =
        ((expectedVertices 4 inner).map fun v =>
          if (ci - 2, cj) == v then
            if 2 ≤ ci ∧ (ci - 2) + cj + inner ≤ 2 then wQ (ci - 2, cj) else 0
          else 0) := by
      refine List.map_congr_left fun ⟨i, j⟩ _ => ?_
      by_cases hps_le : 2 ≤ ci
      · by_cases h1 : (i + 2, j) = (ci, cj)
        · have hci_eq : i + 2 = ci := (Prod.ext_iff.mp h1).1
          have hcj_eq : j = cj := (Prod.ext_iff.mp h1).2
          have hi_eq : i = ci - 2 := by omega
          subst hcj_eq; subst hi_eq; simp [hps_le]
        · have hne : (ci - 2, cj) ≠ (i, j) := fun h => by
            apply h1
            have hi : ci - 2 = i := (Prod.ext_iff.mp h).1
            have hj : cj = j := (Prod.ext_iff.mp h).2
            exact Prod.ext (by omega) hj.symm
          simp [beq_false_of_ne h1, beq_false_of_ne hne]
      · have hne1 : (i + 2, j) ≠ (ci, cj) := fun h => hps_le (by
          have hi : i + 2 = ci := (Prod.ext_iff.mp h).1; omega)
        simp [beq_false_of_ne hne1, hps_le]
    rw [hmap, sum_ite_eq_nodup _ hnd (ci - 2, cj) _]
    by_cases hps_le : 2 ≤ ci
    · rw [ite_eq_left hps_le]
      have hmem : (ci - 2, cj) ∈ expectedVertices 4 inner :=
        (mem_expectedVertices_iff 4 inner _).mpr (by omega)
      rw [ite_eq_left hmem]
      by_cases he : (ci - 2) + cj + inner ≤ 2
      · simp [hps_le, he]
      · simp [hps_le, he, hQ_supp (ci - 2) cj (by omega)]
    · rw [ite_eq_right hps_le]; simp [hps_le]
  have hq_tail :
      ((expectedVertices 4 inner).map fun v =>
        if v == (ci, cj) then if v.1 + v.2 + inner ≤ 2 then wQ v else 0 else 0).sum = wQ (ci, cj) := by
    have hmap : ((expectedVertices 4 inner).map fun v =>
        if v == (ci, cj) then if v.1 + v.2 + inner ≤ 2 then wQ v else 0 else 0) =
        ((expectedVertices 4 inner).map fun v =>
          if (ci, cj) == v then if ci + cj + inner ≤ 2 then wQ (ci, cj) else 0 else 0) := by
      refine List.map_congr_left fun v _ => ?_
      by_cases hv : v = (ci, cj)
      · subst hv; simp
      · simp [beq_false_of_ne hv, beq_false_of_ne (Ne.symm hv)]
    rw [hmap, sum_ite_eq_nodup _ hnd (ci, cj) _]
    have hmem : (ci, cj) ∈ expectedVertices 4 inner := (mem_expectedVertices_iff 4 inner _).mpr hci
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

private theorem layer_block_equation_C
    {C : Set (List AB)} {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (r : ℕ) (hr : 2 ≤ r)
    (pastP pastQ : List RunPoly) (hpLen : pastP.length = r) (hqLen : pastQ.length = r)
    (hp0 : pastP.getD 0 [] = initPastP.getD 0 [])
    (hq0 : pastQ.getD 0 [] = initPastQ.getD 0 [])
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
      ((if 1 ≤ cj then wP (ci, cj - 1) else 0) - wP (ci, cj)) +
      ((if 2 ≤ ci then wQ (ci - 2, cj) else 0) - wQ (ci, cj)) := by
  let _ := hpLen
  let _ := hqLen
  dsimp only
  have hchar := congrArg (fun F : FPS AB ℤ => F.coeff (runsWord (ci :: mid ++ [cj])))
    (aLayer_char_eq_rank heq (by omega : 1 ≤ r))
  have ha_w : aCount (runsWord (ci :: mid ++ [cj])) = r := by
    rw [List.cons_append, aCount_runsWord, List.length_append, List.length_singleton]; omega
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
  have hP0' : aLayer P 0 = 1 + FPS.single [AB.b] 1 := by
    simpa [initPastP, rpEval, runsWord, List.replicate_succ, FPS.single_nil_one] using hP0_eq
  have hQ0' : aLayer Q 0 = 1 := by
    simpa [initPastQ, rpEval, runsWord, FPS.single_nil_one] using hQ0_eq
  rw [hP0', hQ0', mul_one] at hchar
  rw [hchar, hstep1P, hstep2Q]
  ring

private theorem runBlockSolverC_sound
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hseed : ∀ w ∈ seedM2, w ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 2)
    (r : ℕ) (hr : 2 ≤ r)
    (pastP pastQ : List RunPoly) (hpLen : pastP.length = r) (hqLen : pastQ.length = r)
    (hp0 : pastP.getD 0 [] = initPastP.getD 0 [])
    (hq0 : pastQ.getD 0 [] = initPastQ.getD 0 [])
    (hp_keys : ∀ a < r, ∀ x ∈ pastP.getD a [], x.1.length = a + 1)
    (hq_keys : ∀ b < r, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1)
    (hp_lt : ∀ a < r - 1, aLayer P a = rpEval (pastP.getD a []))
    (hq_lt : ∀ b < r - 1, aLayer Q b = rpEval (pastQ.getD b []))
    (partialW : List W) (partialR : List (List ℕ))
    (hpW : partialW = partialR.map wRunsWord)
    (hpartC : ∀ rs ∈ partialR, rs ≠ [] ∧ runsWord rs ∈ C)
    (mid : List ℕ) (hmid_len : mid.length = r - 1) (hmid_sum : mid.sum ≤ 4)
    (hp_top : ∀ x, x.length = r → (r = 2 ∨ midOfRuns x = mid.dropLast) →
      (aLayer P (r - 1)).coeff (runsWord x) = rpCoeff (pastP.getD (r - 1) []) x)
    (hq_top : ∀ y, y.length = r → (r = 2 ∨ midOfRuns y = mid.tail) →
      (aLayer Q (r - 1)).coeff (runsWord y) = rpCoeff (pastQ.getD (r - 1) []) y)
    (knownMid : List ((ℕ × ℕ) × ℤ))
    (hkn_eq : ∀ v, pairCoeff knownMid v = pairCoeff (knownForMid pastP pastQ r mid) v)
    (dis : List ((ℕ × ℕ) × (List ℕ × List ℕ)))
    (hdis : checkDisWitnessesW mid partialW dis = true) :
    let reqRuns := partialR.filter fun rs => rs.length == r + 1
    ∃ pM qM codeM,
      (pM, qM, codeM) ∈ runBlockSolverC mid knownMid reqRuns dis ∧
      (∀ x ∈ pM, ∃ i j, x.1 = i :: mid ++ [j]) ∧
      (∀ y ∈ qM, ∃ i j, y.1 = i :: mid ++ [j]) ∧
      (∀ i j, rpCoeff pM (i :: mid ++ [j]) = (aLayer P r).coeff (runsWord (i :: mid ++ [j]))) ∧
      (∀ i j, rpCoeff qM (i :: mid ++ [j]) = (aLayer Q r).coeff (runsWord (i :: mid ++ [j]))) ∧
      (∀ rs ∈ codeM, runsWord rs ∈ C) := by
  intro reqRuns
  let reqMid : List (ℕ × ℕ) := reqRuns.filterMap (extractMidPair mid)
  let disKeys : List (ℕ × ℕ) := dis.map Prod.fst
  let kn := pairNormFast knownMid
  let must : ℕ × ℕ → Bool := fun v => reqMid.elem v
  let may : ℕ × ℕ → Bool := fun v =>
    let w := wRunsWord (v.1 :: mid ++ [v.2])
    !(wtMem badSeedTrie w.1 w.2) && !(disKeys.elem v)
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
    simp only [reqMid, reqRuns, List.mem_filterMap, List.mem_filter] at hv_mem
    rcases hv_mem with ⟨rs, ⟨hrs_part, _⟩, hrs⟩
    have hrs' := extractMidPair_eq_some.mp hrs
    have hwc : runsWord (v.1 :: mid ++ [v.2]) ∈ C := hrs' ▸ (hpartC rs hrs_part).2
    exact FPS.char_coeff_mem hwc
  have hmay_all : ∀ v, may v = false → c v = 0 := fun v hm => by
    dsimp [may] at hm
    rw [Bool.and_eq_false_iff] at hm
    have hnotC : runsWord (v.1 :: mid ++ [v.2]) ∉ C := by
      rcases hm with hseed_hit | hdis_hit
      · have hwt : wtMem badSeedTrie (wRunsWord (v.1 :: mid ++ [v.2])).1
            (wRunsWord (v.1 :: mid ++ [v.2])).2 = true := by
          simpa using hseed_hit
        rw [wRunsWord_eq] at hwt
        exact not_mem_C_of_wtMem_badSeedTrie hC.isCode hseed hwt
      · have hv_dis : v ∈ disKeys := by simpa using hdis_hit
        simp only [disKeys, List.mem_map] at hv_dis
        rcases hv_dis with ⟨⟨u, ⟨xs, ys⟩⟩, hwit, hu⟩
        dsimp only at hu
        have hfailW : verifyUDFailW (wRunsWord (v.1 :: mid ++ [v.2]) :: partialW) xs ys = true := by
          simpa [hu] using List.all_eq_true.mp hdis (u, (xs, ys)) hwit
        have hdict_eq : (wRunsWord (v.1 :: mid ++ [v.2]) :: partialW) =
            ((runsWord (v.1 :: mid ++ [v.2]) :: partialR.map runsWord).map wEnc) := by
          rw [hpW, List.map_cons, wRunsWord_eq, List.map_map]
          congr 1
          exact List.map_congr_left fun rs _ => wRunsWord_eq rs
        rw [hdict_eq, verifyUDFailW_eq] at hfailW
        have hncode := not_isCode_of_verifyUDFail hfailW
        intro hmemC
        apply hncode
        refine isCode_subset_here hC.isCode fun w hw => ?_
        rcases List.mem_cons.mp hw with rfl | hwp
        · exact hmemC
        · rcases List.mem_map.mp hwp with ⟨rs, hrs, rfl⟩
          exact (hpartC rs hrs).2
    exact FPS.char_coeff_not_mem hnotC
  have hP_supp : ∀ pi pj, 1 < pi + pj + mid.sum → wP (pi, pj) = 0 := fun pi pj hlt => by
    dsimp [wP]
    refine coeff_eq_zero_of_bDeg_lt hPp ?_
    rw [bCount_runsWord, hd]; simp only [List.sum_cons, List.sum_append]; omega
  have hQ_supp : ∀ qi qj, 2 < qi + qj + mid.sum → wQ (qi, qj) = 0 := fun qi qj hlt => by
    dsimp [wQ]
    refine coeff_eq_zero_of_bDeg_lt hQp ?_
    rw [bCount_runsWord, he]; simp only [List.sum_cons, List.sum_append]; omega
  have htop_pair := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
  have htopP : ∀ pi pj, pi + pj + mid.sum = 1 → wP (pi, pj) = 0 ∨ wP (pi, pj) = 1 := fun pi pj heq_b => by
    have h1 := htop_pair.1 (runsWord (pi :: mid ++ [pj]))
    rw [bLayer_coeff, bCount_runsWord, hd, List.sum_append, List.sum_cons, List.sum_singleton,
      show pi + mid.sum + pj = pi + pj + mid.sum by omega, ite_eq_left heq_b] at h1
    exact h1
  have htopQ : ∀ qi qj, qi + qj + mid.sum = 2 → wQ (qi, qj) = 0 ∨ wQ (qi, qj) = 1 := fun qi qj heq_b => by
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
  have hblock := fun ci cj => layer_block_equation_C hPp hQp heq r hr pastP pastQ hpLen hqLen
    hp0 hq0 hp_keys hq_keys hp_lt hq_lt mid hmid_len hp_top hq_top ci cj
  let bg := bgC.getD mid.sum default
  have hlt : mid.sum ∈ List.range 5 := List.mem_range.mpr (by omega)
  have hvalid : validBlockGraphC mid.sum bg = true := List.all_eq_true.mp bgC_valid mid.sum hlt
  have hvalid' := hvalid
  simp only [validBlockGraphC, Bool.and_eq_true, beq_iff_eq] at hvalid'
  have hverts : bg.vertices = expectedVertices 4 mid.sum := hvalid'.1.1.1.1.1.1.1.1.1
  have hedges : bg.edges = expectedEdgesC mid.sum := hvalid'.1.1.1.1.1.1.1.1.2
  have hEq_c : ∀ v ∈ bg.vertices, c v - f v =
      edgeFlow bg.edges (fun ed => if ed.isQ then wQ ed.tail else wP ed.tail) v := by
    rintro ⟨ci, cj⟩ hv
    rw [hverts, mem_expectedVertices_iff] at hv
    rw [hedges, edgeFlow_expectedEdgesC wP wQ hP_supp hQ_supp ci cj hv]
    have hb := hblock ci cj
    dsimp only at hb
    rw [hf_eq (ci, cj)]
    exact hb
  have htop_c : ∀ ed ∈ bg.edges, ed.isTop = true →
      (if ed.isQ then wQ ed.tail else wP ed.tail) = 0 ∨
      (if ed.isQ then wQ ed.tail else wP ed.tail) = 1 := by
    intro ed hed htop
    rw [hedges] at hed
    dsimp [expectedEdgesC] at hed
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
  obtain ⟨pL, qL, visited, hmem, hvis_iff, hpL_eq, hqL_eq, hpL_no, hqL_no, _, _, hvis_verts⟩ :=
    solveBlockC_sound hvalid must may f wP wQ c hEq_c
      (fun v _ => hc01_all v) (fun v _ h => hmust_all v h) (fun v _ h => hmay_all v h) htop_c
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
  · dsimp only [runBlockSolverC]
    rw [ite_eq_right (by rw [hpart_imp]; decide), List.mem_map]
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
      rw [← htail]; exact hpL_eq ed hed hq
    · rw [hpL_no (i, j) hex]
      by_cases hle : i + j + mid.sum ≤ 1
      · exfalso; apply hex
        have hmem_v : (i, j) ∈ expectedVertices 4 mid.sum :=
          (mem_expectedVertices_iff 4 mid.sum _).mpr (by omega)
        refine ⟨{ tail := (i, j), head := (i, j + 1), isQ := false, isTop := i + j + mid.sum == 1 }, ?_, rfl, rfl⟩
        rw [hedges]; dsimp [expectedEdgesC]
        refine List.mem_flatMap.mpr ⟨(i, j), hmem_v, List.mem_append.mpr (Or.inl ?_)⟩
        rw [ite_eq_left hle]; exact List.mem_singleton_self _
      · exact (hP_supp i j (by omega)).symm
  · intro i j
    have hex_mid : extractMidPair mid (i :: mid ++ [j]) = some (i, j) := extractMidPair_eq_some.mpr rfl
    rw [haQ_eq, rpCoeff_map_mid, hex_mid]
    dsimp only
    rw [pairCoeff_reverse]
    by_cases hex : ∃ ed ∈ bg.edges, ed.isQ = true ∧ ed.tail = (i, j)
    · rcases hex with ⟨ed, hed, hq, htail⟩
      rw [← htail]; exact hqL_eq ed hed hq
    · rw [hqL_no (i, j) hex]
      by_cases hle : i + j + mid.sum ≤ 2
      · exfalso; apply hex
        have hmem_v : (i, j) ∈ expectedVertices 4 mid.sum :=
          (mem_expectedVertices_iff 4 mid.sum _).mpr (by omega)
        refine ⟨{ tail := (i, j), head := (i + 2, j), isQ := true, isTop := i + j + mid.sum == 2 }, ?_, rfl, rfl⟩
        rw [hedges]; dsimp [expectedEdgesC]
        refine List.mem_flatMap.mpr ⟨(i, j), hmem_v, List.mem_append.mpr (Or.inr ?_)⟩
        rw [ite_eq_left hle]; exact List.mem_singleton_self _
      · exact (hQ_supp i j (by omega)).symm
  · intro rs hrs
    simp only [codeM, visSorted, List.mem_map, List.mem_filter, List.elem_eq_mem,
      decide_eq_true_eq] at hrs
    rcases hrs with ⟨v, ⟨hv_verts, hv_vis⟩, rfl⟩
    have hc1 : c v = 1 := (hvis_iff v hv_verts).mp hv_vis
    by_contra hnotC
    have hc0 : c v = 0 := FPS.char_coeff_not_mem hnotC
    omega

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

private theorem pTops_forcedWords_in_C
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 2)
    (pTops qTops : List (List ℕ))
    (hpTops : ∀ rs ∈ pTops, rs ≠ [] ∧ rs.sum = 1 ∧ P.coeff (runsWord rs) ≠ 0)
    (hqTops : ∀ rs ∈ qTops, rs ≠ [] ∧ rs.sum = 2 ∧ Q.coeff (runsWord rs) ≠ 0) :
    ∀ rs₁ ∈ pTops, ∀ rs₂ ∈ qTops, runsWord (mergeRuns 1 rs₁ rs₂) ∈ C := by
  intro rs₁ hrs₁ rs₂ hrs₂
  obtain ⟨hne1, hsum1, hnz1⟩ := hpTops rs₁ hrs₁
  obtain ⟨hne2, hsum2, hnz2⟩ := hqTops rs₂ hrs₂
  have htop := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
  have hb1 : bCount (runsWord rs₁) = 1 := by rw [bCount_runsWord, hsum1]
  have hb2 : bCount (runsWord rs₂) = 2 := by rw [bCount_runsWord, hsum2]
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
  have hmul := bLayer_top_single_b_mul_coeff P Q 1 2 hb1 hb2
  rw [hP1, hQ1, mul_one, ← hd, ← he] at hmul
  have htop_eq := (bLayer_top_eq hCfin hPp hQp heq).1
  have hcb : (bLayer (FPS.char C : FPS AB ℤ) (bDeg P + bDeg Q + 1)).coeff
      (runsWord rs₁ ++ [AB.b] ++ runsWord rs₂) = 1 := by
    rw [htop_eq]; exact hmul
  have hb_all : bCount (runsWord rs₁ ++ [AB.b] ++ runsWord rs₂) = bDeg P + bDeg Q + 1 := by
    simp only [bCount_append, bCount_singleton_b, hb1, hb2, hd, he]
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

private theorem list_exists_paired {α β : Type*} (L : List α) (P : α → β → Prop)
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

private theorem inactive_mid_zero
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 2)
    (r : ℕ) (hr : 2 ≤ r)
    (pastP pastQ : List RunPoly) (hpLen : pastP.length = r) (hqLen : pastQ.length = r)
    (hp0 : pastP.getD 0 [] = initPastP.getD 0 [])
    (hq0 : pastQ.getD 0 [] = initPastQ.getD 0 [])
    (hp_keys : ∀ a < r, ∀ x ∈ pastP.getD a [], x.1.length = a + 1)
    (hq_keys : ∀ b < r, ∀ y ∈ pastQ.getD b [], y.1.length = b + 1)
    (hpMatch : ∀ k (hk : k < r), aLayer P k = rpEval (pastP[k]))
    (hqMatch : ∀ k (hk : k < r), aLayer Q k = rpEval (pastQ[k]))
    (mid : List ℕ) (hmid_len : mid.length = r - 1)
    (hmid_pos : 0 < mid.sum)
    (hknown0 : ∀ i j, pairCoeff (knownForMid pastP pastQ r mid) (i, j) = 0) :
    ∀ i j, P.coeff (runsWord (i :: mid ++ [j])) = 0 ∧ Q.coeff (runsWord (i :: mid ++ [j])) = 0 := by
  by_cases hsum : mid.sum ≤ 4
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
    have hP_supp : ∀ pi pj, 1 < pi + pj + mid.sum → wP (pi, pj) = 0 := fun pi pj hlt => by
      refine coeff_eq_zero_of_bDeg_lt hPp ?_
      rw [bCount_runsWord, hd, List.sum_append, List.sum_cons, List.sum_singleton]; omega
    have hQ_supp : ∀ qi qj, 2 < qi + qj + mid.sum → wQ (qi, qj) = 0 := fun qi qj hlt => by
      refine coeff_eq_zero_of_bDeg_lt hQp ?_
      rw [bCount_runsWord, he, List.sum_append, List.sum_cons, List.sum_singleton]; omega
    have htop_pair := top_layer_nonneg hC hCfin hPp hQp hP0 hQ0 heq
    have htopP : ∀ pi pj, pi + pj + mid.sum = 1 → wP (pi, pj) = 0 ∨ wP (pi, pj) = 1 := fun pi pj h => by
      have h1 := htop_pair.1 (runsWord (pi :: mid ++ [pj]))
      rw [bLayer_coeff, bCount_runsWord, hd, List.sum_append, List.sum_cons, List.sum_singleton,
        show pi + mid.sum + pj = pi + pj + mid.sum by omega, ite_eq_left h] at h1
      exact h1
    have htopQ : ∀ qi qj, qi + qj + mid.sum = 2 → wQ (qi, qj) = 0 ∨ wQ (qi, qj) = 1 := fun qi qj h => by
      have h1 := htop_pair.2 (runsWord (qi :: mid ++ [qj]))
      rw [bLayer_coeff, bCount_runsWord, he, List.sum_append, List.sum_cons, List.sum_singleton,
        show qi + mid.sum + qj = qi + qj + mid.sum by omega, ite_eq_left h] at h1
      exact h1
    have hblock := fun ci cj => layer_block_equation_C hPp hQp heq r hr
      pastP pastQ hpLen hqLen hp0 hq0 hp_keys hq_keys hp_lt hq_lt mid hmid_len hp_top hq_top ci cj
    let bg := bgC.getD mid.sum default
    have hvalid : validBlockGraphC mid.sum bg = true :=
      List.all_eq_true.mp bgC_valid mid.sum (List.mem_range.mpr (by omega))
    have hvalid' := hvalid
    simp only [validBlockGraphC, Bool.and_eq_true, beq_iff_eq] at hvalid'
    have hverts : bg.vertices = expectedVertices 4 mid.sum := hvalid'.1.1.1.1.1.1.1.1.1
    have hedges : bg.edges = expectedEdgesC mid.sum := hvalid'.1.1.1.1.1.1.1.1.2
    have htriv : solveBlockC bg (fun _ => false) (fun _ => true) (fun _ => 0) = [([], [], [])] := by
      have hlt : mid.sum - 1 ∈ List.range 4 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp bgC_inactive_trivial (mid.sum - 1) hlt
      dsimp only at h
      rw [show (mid.sum - 1) + 1 = mid.sum by omega] at h
      exact eq_of_beq h
    have hEq_c : ∀ v ∈ bg.vertices, c v - (fun _ => (0 : ℤ)) v =
        edgeFlow bg.edges (fun ed => if ed.isQ then wQ ed.tail else wP ed.tail) v := by
      rintro ⟨ci, cj⟩ hv
      rw [hverts, mem_expectedVertices_iff] at hv
      rw [hedges, edgeFlow_expectedEdgesC wP wQ hP_supp hQ_supp ci cj hv]
      have hb := hblock ci cj
      dsimp only at hb
      rw [hknown0 ci cj] at hb
      exact hb
    have htop_c : ∀ ed ∈ bg.edges, ed.isTop = true →
        (if ed.isQ then wQ ed.tail else wP ed.tail) = 0 ∨
        (if ed.isQ then wQ ed.tail else wP ed.tail) = 1 := by
      intro ed hed htop
      rw [hedges] at hed
      dsimp [expectedEdgesC] at hed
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
      solveBlockC_sound hvalid (fun _ => false) (fun _ => true) (fun _ => 0) wP wQ c
        hEq_c (fun v _ => hc01 v) (fun _ _ h => by cases h) (fun _ _ h => by cases h) htop_c
    rw [htriv, List.mem_singleton] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, hrem⟩
    rcases Prod.mk.inj hrem with ⟨rfl, _⟩
    intro i j
    constructor
    · by_cases hle : i + j + mid.sum ≤ 1
      · have hmem_v : (i, j) ∈ expectedVertices 4 mid.sum :=
          (mem_expectedVertices_iff 4 mid.sum _).mpr (by omega)
        have hed : { tail := (i, j), head := (i, j + 1), isQ := false, isTop := i + j + mid.sum == 1 } ∈ bg.edges := by
          rw [hedges]; dsimp [expectedEdgesC]
          refine List.mem_flatMap.mpr ⟨(i, j), hmem_v, List.mem_append.mpr (Or.inl ?_)⟩
          rw [ite_eq_left hle]; exact List.mem_singleton_self _
        exact (hpL_eq _ hed rfl).symm
      · exact hP_supp i j (by omega)
    · by_cases hle : i + j + mid.sum ≤ 2
      · have hmem_v : (i, j) ∈ expectedVertices 4 mid.sum :=
          (mem_expectedVertices_iff 4 mid.sum _).mpr (by omega)
        have hed : { tail := (i, j), head := (i + 2, j), isQ := true, isTop := i + j + mid.sum == 2 } ∈ bg.edges := by
          rw [hedges]; dsimp [expectedEdgesC]
          refine List.mem_flatMap.mpr ⟨(i, j), hmem_v, List.mem_append.mpr (Or.inr ?_)⟩
          rw [ite_eq_left hle]; exact List.mem_singleton_self _
        exact (hqL_eq _ hed rfl).symm
      · exact hQ_supp i j (by omega)
  · intro i j
    constructor
    · refine coeff_eq_zero_of_bDeg_lt hPp ?_
      rw [bCount_runsWord, hd]; simp [List.sum_append]; omega
    · refine coeff_eq_zero_of_bDeg_lt hQp ?_
      rw [bCount_runsWord, he]; simp [List.sum_append]; omega

private structure FlowStateInv (C : Set (List AB)) (P Q : FPS AB ℤ) (rank : ℕ) (st : FlowState) : Prop where
  hpLen : st.pLayers.length = rank
  hqLen : st.qLayers.length = rank
  hp0 : st.pLayers.getD 0 [] = initPastP.getD 0 []
  hq0 : st.qLayers.getD 0 [] = initPastQ.getD 0 []
  hpKeys : ∀ k (hk : k < rank), ∀ x ∈ st.pLayers[k], x.1.length = k + 1
  hqKeys : ∀ k (hk : k < rank), ∀ y ∈ st.qLayers[k], y.1.length = k + 1
  hpMatch : ∀ k (hk : k < rank), aLayer P k = rpEval (st.pLayers[k])
  hqMatch : ∀ k (hk : k < rank), aLayer Q k = rpEval (st.qLayers[k])
  hpW : st.partialW = st.partialR.map wRunsWord
  hpT : WTInv (st.partialR.map runsWord) st.partialT
  hpartC : ∀ rs ∈ st.partialR, rs ≠ [] ∧ runsWord rs ∈ C
  hpTops : ∀ rs ∈ st.pTops, rs ≠ [] ∧ rs.sum = 1 ∧ P.coeff (runsWord rs) ≠ 0
  hqTops : ∀ rs ∈ st.qTops, rs ≠ [] ∧ rs.sum = 2 ∧ Q.coeff (runsWord rs) ≠ 0

private theorem checkFlowTree_sound
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hseed : ∀ w ∈ seedM2, w ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 2)
    (rank : ℕ) (hrank : 2 ≤ rank) (st : FlowState) (hinv : FlowStateInv C P Q rank st)
    (tree : FlowTree) (hcheck : checkFlowTree rank st tree = true) : False := by
  have hmain : ∀ (n : ℕ) (rank : ℕ) (hrank : 2 ≤ rank) (st : FlowState)
      (hinv : FlowStateInv C P Q rank st)
      (tree : FlowTree) (hsz : childActionSize.flowTreeSize tree ≤ n)
      (hcheck : checkFlowTree rank st tree = true), False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro rank hrank st hinv tree hsz hcheck
      have hpL : st.pLayers.length = rank := hinv.hpLen
      have hqL : st.qLayers.length = rank := hinv.hqLen
      have hgetP : ∀ a (ha : a < rank), st.pLayers.getD a [] = st.pLayers[a]'(by omega) :=
        fun a ha => by simp [List.getD, (by omega : a < st.pLayers.length)]
      have hgetQ : ∀ b (hb : b < rank), st.qLayers.getD b [] = st.qLayers[b]'(by omega) :=
        fun b hb => by simp [List.getD, (by omega : b < st.qLayers.length)]
      have hp_keys_getD : ∀ a < rank, ∀ x ∈ st.pLayers.getD a [], x.1.length = a + 1 := fun a ha x hx => by
        rw [hgetP a ha] at hx
        exact hinv.hpKeys a ha x hx
      have hq_keys_getD : ∀ b < rank, ∀ y ∈ st.qLayers.getD b [], y.1.length = b + 1 := fun b hb y hy => by
        rw [hgetQ b hb] at hy
        exact hinv.hqKeys b hb y hy
      have hp_lt_getD : ∀ a < rank - 1, aLayer P a = rpEval (st.pLayers.getD a []) := fun a ha => by
        rw [hgetP a (by omega)]
        exact hinv.hpMatch a (by omega)
      have hq_lt_getD : ∀ b < rank - 1, aLayer Q b = rpEval (st.qLayers.getD b []) := fun b hb => by
        rw [hgetQ b (by omega)]
        exact hinv.hqMatch b (by omega)
      have hp_top_full : ∀ mid : List ℕ, ∀ x, x.length = rank →
          (rank = 2 ∨ midOfRuns x = mid.dropLast) →
          (aLayer P (rank - 1)).coeff (runsWord x) = rpCoeff (st.pLayers.getD (rank - 1) []) x := by
        intro mid x hx _
        rw [hgetP (rank - 1) (by omega), hinv.hpMatch (rank - 1) (by omega)]
        cases x with
        | nil => simp at hx; omega
        | cons u us =>
          exact rpEval_coeff_runsWord _ (fun z hz => by
            intro h0; have := hinv.hpKeys (rank - 1) (by omega) z hz; simp [h0] at this) u us
      have hq_top_full : ∀ mid : List ℕ, ∀ y, y.length = rank →
          (rank = 2 ∨ midOfRuns y = mid.tail) →
          (aLayer Q (rank - 1)).coeff (runsWord y) = rpCoeff (st.qLayers.getD (rank - 1) []) y := by
        intro mid y hy _
        rw [hgetQ (rank - 1) (by omega), hinv.hqMatch (rank - 1) (by omega)]
        cases y with
        | nil => simp at hy; omega
        | cons u us =>
          exact rpEval_coeff_runsWord _ (fun z hz => by
            intro h0; have := hinv.hqKeys (rank - 1) (by omega) z hz; simp [h0] at this) u us
      cases tree with
      | killMid mid dis =>
        rw [checkFlowTree.eq_1] at hcheck
        simp only [Bool.and_eq_true, and_assoc] at hcheck
        have hmid_len : mid.length = rank - 1 := beq_iff_eq.mp hcheck.1
        have hmid_sum : mid.sum ≤ 4 := decide_eq_true_eq.mp hcheck.2.1
        have hdis : checkDisWitnessesW mid st.partialW dis = true := hcheck.2.2.1
        have hemp : (runBlockSolverC mid (knownForMid st.pLayers st.qLayers rank mid)
            (st.partialR.filter fun rs => rs.length == rank + 1) dis) = [] :=
          List.isEmpty_iff.mp hcheck.2.2.2
        obtain ⟨pM, qM, codeM, hmem, _⟩ :=
          runBlockSolverC_sound hC hCfin hseed hPp hQp hP0 hQ0 heq hd he rank hrank
            st.pLayers st.qLayers hinv.hpLen hinv.hqLen hinv.hp0 hinv.hq0 hp_keys_getD hq_keys_getD
            hp_lt_getD hq_lt_getD st.partialW st.partialR hinv.hpW hinv.hpartC
            mid hmid_len hmid_sum (hp_top_full mid) (hq_top_full mid)
            (knownForMid st.pLayers st.qLayers rank mid) (fun _ => rfl) dis hdis
        rw [hemp] at hmem; simp at hmem
      | branch activeInfo children =>
        rw [checkFlowTree.eq_2] at hcheck
        cases hbc : branchCombos rank st activeInfo with
        | none => rw [hbc] at hcheck; cases hcheck
        | some combos =>
          rw [hbc] at hcheck
          simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
          have hcb_len : combos.length = children.length := hcheck.1
          have hch_ok : checkFlowChildren rank st combos children = true := hcheck.2
          dsimp only [branchCombos] at hbc
          let known := knownRaw st.pLayers st.qLayers rank
          let reqRuns := st.partialR.filter fun rs => rs.length == rank + 1
          let mids := activeInfo.map Prod.fst
          by_cases hpre : (listNodupB mids &&
              mids.all (fun mid => mid.length == rank - 1 && mid.sum ≤ 4) &&
              mids.elem (List.replicate (rank - 1) 0) &&
              (rpNorm (known.filter fun (k, _) => !(mids.elem (midOfRuns k)))).isEmpty &&
              reqRuns.all (fun k => mids.elem (midOfRuns k))) = true
          · rw [ite_eq_right (by rw [hpre]; decide)] at hbc
            by_cases hdis_all : (activeInfo.all fun (mid, dis) => checkDisWitnessesW mid st.partialW dis) = true
            · rw [ite_eq_right (by rw [hdis_all]; decide)] at hbc
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
                List.elem_eq_mem] at hpre
              rcases hpre with ⟨⟨⟨⟨hm_ndb, hm_bounds⟩, hzero_mem⟩, hkn_emp⟩, _⟩
              have hm_nd : mids.Nodup := listNodupB_eq_true _ hm_ndb
              let framesOpts := activeInfo.map fun (mid, dis) =>
                let knownMid : List ((ℕ × ℕ) × ℤ) := known.filterMap fun (k, v) =>
                  if v == 0 then none else (extractMidPair mid k).map fun ij => (ij, v)
                runBlockSolverC mid knownMid reqRuns dis
              have hno_emp : framesOpts.any (·.isEmpty) = false := by
                by_contra h
                have ht : framesOpts.any (·.isEmpty) = true := Bool.eq_true_of_not_eq_false h
                rw [ite_eq_left ht] at hbc; cases hbc
              rw [ite_eq_right (by rw [hno_emp]; decide)] at hbc
              injection hbc with hcombos_eq
              subst hcombos_eq
              have hper : ∀ a ∈ activeInfo,
                  ∃ opt, opt ∈ runBlockSolverC a.1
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
                have hdis_a : checkDisWitnessesW mid st.partialW dis = true := List.all_eq_true.mp hdis_all _ ha
                have hkn_eq : ∀ v, pairCoeff (known.filterMap fun (k, v) =>
                      if v == 0 then none else (extractMidPair mid k).map fun ij => (ij, v)) v =
                    pairCoeff (knownForMid st.pLayers st.qLayers rank mid) v := fun (i, j) => by
                  rw [pairCoeff_filterMap_extractMidPair,
                    ← pairCoeff_knownForMid_eq_rpCoeff_knownRaw st.pLayers st.qLayers rank hrank mid hmb.1
                      hp_keys_getD hq_keys_getD i j]
                obtain ⟨pM, qM, codeM, hmem, hp_k, hq_k, hp_eq, hq_eq, hcode⟩ :=
                  runBlockSolverC_sound hC hCfin hseed hPp hQp hP0 hQ0 heq hd he rank hrank
                    st.pLayers st.qLayers hinv.hpLen hinv.hqLen hinv.hp0 hinv.hq0 hp_keys_getD hq_keys_getD
                    hp_lt_getD hq_lt_getD st.partialW st.partialR hinv.hpW hinv.hpartC
                    mid hmb.1 hmb.2 (hp_top_full mid) (hq_top_full mid)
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
              have hcodeR_props : ∀ rs ∈ codeR, rs ≠ [] ∧ runsWord rs ∈ C := fun rs hrs => by
                rw [hcodeR_eq_pair, List.mem_flatMap] at hrs
                rcases hrs with ⟨ab, hab, hrs_ab⟩
                refine ⟨?_, (hpaired_spec ab hab).2.2.2.2.2 rs hrs_ab⟩
                have hspec := (hpaired_spec ab hab).1
                dsimp [runBlockSolverC] at hspec
                split_ifs at hspec
                · simp at hspec
                · rw [List.mem_map] at hspec
                  rcases hspec with ⟨⟨pL, qL, vis⟩, _, hopt_eq⟩
                  have hcm : ab.2.2.2 = (bgC.getD ab.1.1.sum default |>.vertices.filter (vis.elem ·)).map
                      fun v => v.1 :: ab.1.1 ++ [v.2] := by
                    have := congrArg (fun t : RunPoly × RunPoly × List (List ℕ) => t.2.2) hopt_eq
                    exact this.symm
                  rw [hcm, List.mem_map] at hrs_ab
                  rcases hrs_ab with ⟨v, _, rfl⟩
                  exact List.cons_ne_nil _ _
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
                have hkn0 : ∀ i j, pairCoeff (knownForMid st.pLayers st.qLayers rank mid) (i, j) = 0 := fun i j => by
                  rw [pairCoeff_knownForMid_eq_rpCoeff_knownRaw st.pLayers st.qLayers rank hrank mid hmid_len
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
                exact inactive_mid_zero hC hCfin hPp hQp hP0 hQ0 heq hd he rank hrank
                  st.pLayers st.qLayers hinv.hpLen hinv.hqLen hinv.hp0 hinv.hq0 hp_keys_getD hq_keys_getD
                  hinv.hpMatch hinv.hqMatch mid hmid_len hmid_pos hkn0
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
              have hpR_top_d : ∀ rs ∈ pR.filterMap (fun (rs, _) =>
                    if rpCoeff pR rs != 0 && rs.sum == 1 then some rs else none),
                  rs ≠ [] ∧ rs.sum = 1 ∧ P.coeff (runsWord rs) ≠ 0 := by
                intro rs hrs
                simp only [List.mem_filterMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hrs
                rcases hrs with ⟨⟨rs', c'⟩, hrs_mem, hif⟩
                dsimp only at hif
                by_cases hc : rpCoeff pR rs' ≠ 0 ∧ rs'.sum = 1
                · rw [ite_eq_left hc] at hif
                  injection hif with hrs_eq; subst rs'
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
                    if rpCoeff qR rs != 0 && rs.sum == 2 then some rs else none),
                  rs ≠ [] ∧ rs.sum = 2 ∧ Q.coeff (runsWord rs) ≠ 0 := by
                intro rs hrs
                simp only [List.mem_filterMap, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hrs
                rcases hrs with ⟨⟨rs', c'⟩, hrs_mem, hif⟩
                dsimp only at hif
                by_cases hc : rpCoeff qR rs' ≠ 0 ∧ rs'.sum = 2
                · rw [ite_eq_left hc] at hif
                  injection hif with hrs_eq; subst rs'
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
                  checkFlowChildren rank st combos cs = true → False := by
                intro combos
                induction combos with
                | nil => intro _ _ hc; simp at hc
                | cons c cs_rem ihc =>
                  intro cs hsz_cs hc_mem hchk
                  cases cs with
                  | nil => simp [checkFlowChildren] at hchk
                  | cons child childrenRest =>
                    rw [checkFlowChildren.eq_2, Bool.and_eq_true] at hchk
                    rcases List.mem_cons.mp hc_mem with rfl | hc_rest
                    · have hok := hchk.1
                      let newPTops := st.pTops ++ pR.filterMap fun (rs, _) =>
                        if rpCoeff pR rs != 0 && rs.sum == 1 then some rs else none
                      let newQTops := st.qTops ++ qR.filterMap fun (rs, _) =>
                        if rpCoeff qR rs != 0 && rs.sum == 2 then some rs else none
                      have hpTops_new : ∀ rs ∈ newPTops, rs ≠ [] ∧ rs.sum = 1 ∧ P.coeff (runsWord rs) ≠ 0 := by
                        intro rs hrs
                        rcases List.mem_append.mp hrs with h1 | h2
                        · exact hinv.hpTops rs h1
                        · exact hpR_top_d rs h2
                      have hqTops_new : ∀ rs ∈ newQTops, rs ≠ [] ∧ rs.sum = 2 ∧ Q.coeff (runsWord rs) ≠ 0 := by
                        intro rs hrs
                        rcases List.mem_append.mp hrs with h1 | h2
                        · exact hinv.hqTops rs h1
                        · exact hqR_top_e rs h2
                      let forcedRuns := newPTops.flatMap fun rs1 => newQTops.map fun rs2 => mergeRuns 1 rs1 rs2
                      let newRuns := codeR ++ forcedRuns
                      have hnewRuns_props : ∀ rs ∈ newRuns, rs ≠ [] ∧ runsWord rs ∈ C := by
                        intro rs hrs
                        rcases List.mem_append.mp hrs with hcode | hforced
                        · exact hcodeR_props rs hcode
                        · simp only [forcedRuns, List.mem_flatMap, List.mem_map] at hforced
                          rcases hforced with ⟨rs1, hrs1, rs2, hrs2, rfl⟩
                          exact ⟨mergeRuns_ne_nil 1 rs1 rs2 (hpTops_new rs1 hrs1).1 (hqTops_new rs2 hrs2).1,
                            pTops_forcedWords_in_C hC hCfin hPp hQp hP0 hQ0 heq hd he
                              newPTops newQTops hpTops_new hqTops_new rs1 hrs1 rs2 hrs2⟩
                      cases child with
                      | pruneSeed =>
                        rw [checkChildAction.eq_1] at hok
                        change (newRuns.any fun rs => let w := wRunsWord rs; wtMem badSeedTrie w.1 w.2) = true at hok
                        rw [List.any_eq_true] at hok
                        rcases hok with ⟨rs, hrs, hwt⟩
                        have hnotC : runsWord rs ∉ C := by
                          rw [wRunsWord_eq] at hwt
                          exact not_mem_C_of_wtMem_badSeedTrie hC.isCode hseed hwt
                        exact hnotC (hnewRuns_props rs hrs).2
                      | pruneUD xs ys =>
                        rw [checkChildAction.eq_2] at hok
                        let ext := wExtendRuns st.partialW st.partialT st.partialR newRuns
                        have hext := wExtendRuns_spec st.partialW st.partialT st.partialR newRuns hinv.hpW hinv.hpT
                        change verifyUDFailW ext.1 xs ys = true at hok
                        rw [hext.1] at hok
                        have hmap_eq : ext.2.2.map wRunsWord = (ext.2.2.map runsWord).map wEnc := by
                          rw [List.map_map]; exact List.map_congr_left fun rs _ => wRunsWord_eq rs
                        rw [hmap_eq, verifyUDFailW_eq] at hok
                        have hncode := not_isCode_of_verifyUDFail hok
                        apply hncode
                        refine isCode_subset_here hC.isCode fun w hw => ?_
                        rcases List.mem_map.mp hw with ⟨rs, hrs, rfl⟩
                        rcases hext.2.2 rs hrs with hold | hnew
                        · exact (hinv.hpartC rs hold).2
                        · exact (hnewRuns_props rs hnew).2
                      | step sub =>
                        rw [checkChildAction.eq_3] at hok
                        let newSt := advanceState st choices
                        have hext := wExtendRuns_spec st.partialW st.partialT st.partialR newRuns hinv.hpW hinv.hpT
                        have hinv' : FlowStateInv C P Q (rank + 1) newSt := by
                          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · simp [newSt, advanceState, advanceNewRuns, hinv.hpLen]
                          · simp [newSt, advanceState, advanceNewRuns, hinv.hqLen]
                          · simp only [newSt, advanceState, advanceNewRuns, List.getD,
                              List.getElem?_append_left (by omega : 0 < st.pLayers.length)]
                            exact hinv.hp0
                          · simp only [newSt, advanceState, advanceNewRuns, List.getD,
                              List.getElem?_append_left (by omega : 0 < st.qLayers.length)]
                            exact hinv.hq0
                          · intro k hk x hx
                            change x ∈ (st.pLayers ++ [pR])[k]'(by simp [hpL]; omega) at hx
                            by_cases hkr : k < rank
                            · rw [List.getElem_append_left (by omega)] at hx
                              exact hinv.hpKeys k hkr x hx
                            · have hk_eq : k = rank := by omega
                              subst k
                              simp [hpL] at hx
                              exact hpR_keys x hx
                          · intro k hk y hy
                            change y ∈ (st.qLayers ++ [qR])[k]'(by simp [hqL]; omega) at hy
                            by_cases hkr : k < rank
                            · rw [List.getElem_append_left (by omega)] at hy
                              exact hinv.hqKeys k hkr y hy
                            · have hk_eq : k = rank := by omega
                              subst k
                              simp [hqL] at hy
                              exact hqR_keys y hy
                          · intro k hk
                            change aLayer P k = rpEval ((st.pLayers ++ [pR])[k]'(by simp [hpL]; omega))
                            by_cases hkr : k < rank
                            · rw [List.getElem_append_left (by omega)]
                              exact hinv.hpMatch k hkr
                            · have hk_eq : k = rank := by omega
                              subst k
                              simp [hpL]
                              exact hpR_eval
                          · intro k hk
                            change aLayer Q k = rpEval ((st.qLayers ++ [qR])[k]'(by simp [hqL]; omega))
                            by_cases hkr : k < rank
                            · rw [List.getElem_append_left (by omega)]
                              exact hinv.hqMatch k hkr
                            · have hk_eq : k = rank := by omega
                              subst k
                              simp [hqL]
                              exact hqR_eval
                          · exact hext.1
                          · exact hext.2.1
                          · intro rs hrs
                            rcases hext.2.2 rs hrs with hold | hnew
                            · exact hinv.hpartC rs hold
                            · exact hnewRuns_props rs hnew
                          · exact hpTops_new
                          · exact hqTops_new
                        have hsz_sub : childActionSize.flowTreeSize sub < n := by
                          have hc_sz := hsz_cs (.step sub) List.mem_cons_self
                          unfold childActionSize at hc_sz
                          omega
                        exact ih (childActionSize.flowTreeSize sub) hsz_sub (rank + 1) (by omega)
                          newSt hinv' sub le_rfl hok
                    · exact ihc childrenRest (fun c hc => hsz_cs c (List.mem_cons_of_mem _ hc)) hc_rest hchk.2
              exact hchildren _ children (fun c hc => childActionSize_lt_branch activeInfo children hc)
                hchoices_mem hch_ok
            · rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr hdis_all]; decide)] at hbc; cases hbc
          · rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr hpre]; decide)] at hbc; cases hbc
  exact hmain (childActionSize.flowTreeSize tree) rank hrank st hinv tree le_rfl hcheck

end Soundness

end BranchC

open BranchC in
/-- **Theorem 8 (`cap = 4, m = 2`, Branch C)**: No binary finite maximal code `C` containing
`X2` with `∀ w ∈ C, bCount w ≤ 4` and `b^2 ∈ C` can have `(bDeg P, bDeg Q) = (1, 2)` with
`P^{[0]} = 1 + b, Q^{[0]} = 1, P^{[1]} = a, Q^{[1]} = a b`. -/
theorem cap4_m2_branchC_impossible
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4)
    (hm2 : List.replicate 2 AB.b ∈ C)
    {P Q : FPS AB ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C - 1 = P * (FPS.alpha AB - 1) * Q)
    (hd : bDeg P = 1) (he : bDeg Q = 2)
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
  have hseed : ∀ w ∈ seedM2, w ∈ C := by
    intro w hw
    simp only [seedM2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hwX | rfl | rfl
    · exact hX2 w hwX
    · exact hm2
    · exact hbbab
  have hinv0 : FlowStateInv C P Q 2 initStateC := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro k hk x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
      · obtain rfl : k = 0 := by omega
        simp [initStateC, initPastP] at hx; rcases hx with rfl | rfl <;> rfl
      · obtain rfl : k = 1 := by omega
        simp [initStateC, initPastP] at hx; subst hx; rfl
    · intro k hk y hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
      · obtain rfl : k = 0 := by omega
        simp [initStateC, initPastQ] at hy; subst hy; rfl
      · obtain rfl : k = 1 := by omega
        simp [initStateC, initPastQ] at hy; subst hy; rfl
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
      · obtain rfl : k = 0 := by omega
        simpa [initStateC, initPastP, rpEval, runsWord, List.replicate_succ] using hP0_eq
      · obtain rfl : k = 1 := by omega
        simpa [initStateC, initPastP, rpEval, runsWord] using hP1_eq
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
      · obtain rfl : k = 0 := by omega
        simpa [initStateC, initPastQ, rpEval, runsWord] using hQ0_eq
      · obtain rfl : k = 1 := by omega
        simpa [initStateC, initPastQ, rpEval, runsWord] using hQ1_eq
    · have hmap : seedRuns.map runsWord = seedM2 := by
        dsimp [seedRuns]
        rw [List.map_map]
        conv_rhs => rw [← List.map_id seedM2]
        congr 1; funext w; exact runsWord_wordToRuns w
      have hwmap : seedRuns.map wRunsWord = seedM2.map wEnc := by
        rw [← hmap, List.map_map]; congr 1; funext rs; exact wRunsWord_eq rs
      dsimp only [initStateC]
      rw [hmap, initWTrieLit_eq]
      change WTInv seedM2 (wtOfList (seedRuns.map wRunsWord))
      rw [hwmap]
      exact WTInv_wtOfList seedM2
    · intro rs hrs
      simp only [initStateC, seedRuns, List.mem_map] at hrs
      rcases hrs with ⟨w, hw, rfl⟩
      exact ⟨wordToRuns_ne_nil w, by rw [runsWord_wordToRuns]; exact hseed w hw⟩
    · intro rs hrs
      simp only [initStateC, List.mem_singleton] at hrs
      subst hrs
      refine ⟨by decide, by decide, ?_⟩
      have h := congrArg (fun F : FPS AB ℤ => F.coeff [AB.b]) hP0_eq
      rw [aLayer_coeff, ite_eq_left (by decide), add_coeff, one_coeff, ite_eq_right (by decide),
        zero_add, FPS.single_coeff_self] at h
      simp [runsWord, h]
    · intro rs hrs
      simp [initStateC] at hrs
  exact checkFlowTree_sound hC hCfin hseed hPp hQp hP0 hQ0 heq hd he
    2 (le_refl 2) initStateC hinv0 rootTree certBranchC_valid

end ShorAndStrongTriangle
