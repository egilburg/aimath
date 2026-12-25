module

public import CommutativeEquivalenceCounterexample.CodeTheory
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

/-!
# Verified Binary Trie and Explicit Construction of `codeC`

This module evaluates the noncommutative polynomial `ncC = 1 + P(A - 1)Q`
from Section 3 using a verified binary trie `Trie` over `{a, b}` equipped with
exact trie addition, scaling, and noncommutative multiplication (`Trie.mulTrie`),
establishing:
- `ncC_coeff_zero_or_one`: every coefficient of `ncC` is `0` or `1`.
- `ncPoly_codeC_eq_ncC`: `ncPoly codeC = ncC`.
- `codeC_eq_toFinset`: `codeC = codeCWords.toFinset` with `codeCWords.Nodup`.
- Exact finite statistics of `codeC`, `codeC39`, and `setT`:
  `codeC.card = 307`, max length `21`, Kraft sum `1`, `codeC39.card = 39`,
  places required `127 > 126`, `setT.card = 12`, `¬ IsPrefixSet codeC`,
  `¬ IsSuffixSet codeC`, and membership of `aaa`, `bbbb`, `aabaaa`, `aaababbb`.
-/

namespace CommutativeEquivalenceCounterexample

/-- Binary trie storing integer coefficients indexed by binary words `Word`. -/
inductive Trie : Type
  | leaf
  | node (val : ℤ) (left right : Trie)
  deriving DecidableEq, Repr

namespace Trie

/-- Coefficient of a word `w` stored in trie `t`. -/
def lookup : Trie → Word → ℤ
  | .leaf, _ => 0
  | .node v _ _, [] => v
  | .node _ l _, .a :: xs => lookup l xs
  | .node _ _ r, .b :: xs => lookup r xs

/-- Add integer `c` to the coefficient of word `w` in trie `t`. -/
def add : Trie → Word → ℤ → Trie
  | .leaf, [], c => .node c .leaf .leaf
  | .leaf, .a :: xs, c => .node 0 (add .leaf xs c) .leaf
  | .leaf, .b :: xs, c => .node 0 .leaf (add .leaf xs c)
  | .node v l r, [], c => .node (v + c) l r
  | .node v l r, .a :: xs, c => .node v (add l xs c) r
  | .node v l r, .b :: xs, c => .node v l (add r xs c)

/-- Pointwise addition of two tries. -/
def addTrie : Trie → Trie → Trie
  | .leaf, t => t
  | t, .leaf => t
  | .node v1 l1 r1, .node v2 l2 r2 => .node (v1 + v2) (addTrie l1 l2) (addTrie r1 r2)

/-- Scalar multiplication of a trie by an integer. -/
def scale (c : ℤ) : Trie → Trie
  | .leaf => .leaf
  | .node v l r => if c = 0 then .leaf else .node (c * v) (scale c l) (scale c r)

/-- Build a zero-value node, collapsing two leaves into a leaf. -/
def mkNode0 : Trie → Trie → Trie
  | .leaf, .leaf => .leaf
  | l, r => .node 0 l r

/-- Noncommutative concatenation product of two tries. -/
def mulTrie : Trie → Trie → Trie
  | .leaf, _ => .leaf
  | .node v l r, t2 =>
      let tail := mkNode0 (mulTrie l t2) (mulTrie r t2)
      if v = 0 then tail else addTrie (scale v t2) tail

lemma add_lookup (t : Trie) (w u : Word) (c : ℤ) :
    (t.add w c).lookup u = t.lookup u + if u = w then c else 0 := by
  induction w generalizing t u with
  | nil =>
    cases t <;> cases u with
    | nil => simp [add, lookup]
    | cons x xs => cases x <;> simp [add, lookup]
  | cons x xs ih =>
    cases x <;> cases t <;> cases u with
    | nil => simp [add, lookup]
    | cons y ys =>
      cases y <;> simp [add, lookup, ih]

lemma addTrie_lookup (t1 t2 : Trie) (w : Word) :
    (addTrie t1 t2).lookup w = t1.lookup w + t2.lookup w := by
  induction t1 generalizing t2 w with
  | leaf => cases t2 <;> simp [addTrie, lookup]
  | node v1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf => simp [addTrie, lookup]
    | node v2 l2 r2 =>
      cases w with
      | nil => simp [addTrie, lookup]
      | cons x xs =>
        cases x
        · simp [addTrie, lookup, ihl]
        · simp [addTrie, lookup, ihr]

lemma scale_lookup (c : ℤ) (t : Trie) (w : Word) :
    (scale c t).lookup w = c * t.lookup w := by
  induction t generalizing w with
  | leaf => simp [scale, lookup]
  | node v l r ihl ihr =>
    by_cases hc : c = 0
    · subst hc; simp [scale, lookup]
    · cases w with
      | nil => simp [scale, hc, lookup]
      | cons x xs =>
        cases x
        · simp [scale, hc, lookup, ihl]
        · simp [scale, hc, lookup, ihr]

/-- Interpret a trie as an element of `MonoidAlgebra ℤ (FreeMonoid Letter)`. -/
noncomputable def toNc : Trie → MonoidAlgebra ℤ (FreeMonoid Letter)
  | .leaf => 0
  | .node v l r =>
      MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) v +
      MonoidAlgebra.single (FreeMonoid.of Letter.a) 1 * l.toNc +
      MonoidAlgebra.single (FreeMonoid.of Letter.b) 1 * r.toNc

lemma single_letter_mul_coeff (x : Letter) (f : MonoidAlgebra ℤ (FreeMonoid Letter)) (w : Word) :
    (MonoidAlgebra.single (FreeMonoid.of x) (1 : ℤ) * f).coeff (FreeMonoid.ofList w) =
      match w with
      | [] => 0
      | y :: ys => if y = x then f.coeff (FreeMonoid.ofList ys) else 0 := by
  cases w with
  | nil =>
    refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne 1 f fun d h => ?_
    have := congrArg FreeMonoid.toList h
    simp [FreeMonoid.toList_mul] at this
  | cons y ys =>
    dsimp only
    by_cases hy : y = x
    · subst hy
      simp only [ite_true]
      have h := MonoidAlgebra.coeff_single_mul_eq_mul_coeff
        (m := FreeMonoid.of y) (r := (1 : ℤ)) (x := f)
        (m₁ := FreeMonoid.ofList (y :: ys)) (m₂ := FreeMonoid.ofList ys) fun m' _ => by
          constructor
          · intro hm
            have := congrArg FreeMonoid.toList hm
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
              List.singleton_append, List.cons.injEq, true_and] at this
            rw [← FreeMonoid.ofList_toList m', this]
          · rintro rfl
            rw [← FreeMonoid.ofList_toList (FreeMonoid.of y * FreeMonoid.ofList ys)]
            simp [FreeMonoid.toList_mul]
      simp
    · simp only [hy, ite_false]
      refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne 1 f fun d h => ?_
      have := congrArg FreeMonoid.toList h
      simp [FreeMonoid.toList_mul] at this
      exact hy this.1.symm

lemma toNc_coeff (t : Trie) (w : Word) :
    t.toNc.coeff (FreeMonoid.ofList w) = t.lookup w := by
  induction t generalizing w with
  | leaf =>
    simp [toNc, lookup]
  | node v l r ihl ihr =>
    simp only [toNc, MonoidAlgebra.coeff_add, add_apply, MonoidAlgebra.coeff_single,
      single_letter_mul_coeff]
    cases w with
    | nil =>
      simp [lookup]
    | cons x xs =>
      cases x
      · simp [lookup, ihl]
      · simp [lookup, ihr]

lemma toNc_add (t : Trie) (w : Word) (c : ℤ) :
    (t.add w c).toNc = t.toNc + MonoidAlgebra.single (FreeMonoid.ofList w) c := by
  ext m
  have hm : m = FreeMonoid.ofList (FreeMonoid.toList m) := (FreeMonoid.ofList_toList m).symm
  rw [hm, toNc_coeff, MonoidAlgebra.coeff_add, add_apply, toNc_coeff, add_lookup,
    MonoidAlgebra.coeff_single]
  by_cases h : FreeMonoid.toList m = w
  · subst h
    simp
  · have hne : FreeMonoid.ofList w ≠ FreeMonoid.ofList (FreeMonoid.toList m) := by
      intro heq
      apply h
      have := congrArg FreeMonoid.toList heq
      simpa using this.symm
    simp [h, hne]

lemma toNc_addTrie (t1 t2 : Trie) :
    (addTrie t1 t2).toNc = t1.toNc + t2.toNc := by
  ext m
  have hm : m = FreeMonoid.ofList (FreeMonoid.toList m) := (FreeMonoid.ofList_toList m).symm
  rw [hm, toNc_coeff, MonoidAlgebra.coeff_add, add_apply, toNc_coeff, toNc_coeff,
    addTrie_lookup]

lemma toNc_scale (c : ℤ) (t : Trie) :
    (scale c t).toNc = MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) c * t.toNc := by
  have hsmul : MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) c * t.toNc = c • t.toNc := by
    have h1 : MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) c =
        c • (1 : MonoidAlgebra ℤ (FreeMonoid Letter)) := by
      change MonoidAlgebra.single (1 : FreeMonoid Letter) c =
        c • MonoidAlgebra.single (1 : FreeMonoid Letter) (1 : ℤ)
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, smul_mul_assoc, one_mul]
  rw [hsmul]
  ext m
  have hm : m = FreeMonoid.ofList (FreeMonoid.toList m) := (FreeMonoid.ofList_toList m).symm
  rw [hm, toNc_coeff, MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
    toNc_coeff, scale_lookup]

lemma toNc_mkNode0 (l r : Trie) :
    (mkNode0 l r).toNc =
      MonoidAlgebra.single (FreeMonoid.of Letter.a) 1 * l.toNc +
      MonoidAlgebra.single (FreeMonoid.of Letter.b) 1 * r.toNc := by
  cases l <;> cases r <;> simp [mkNode0, toNc]

lemma toNc_mulTrie (t1 t2 : Trie) :
    (mulTrie t1 t2).toNc = t1.toNc * t2.toNc := by
  induction t1 with
  | leaf => simp [mulTrie, toNc]
  | node v l r ihl ihr =>
    unfold mulTrie
    dsimp only
    by_cases hv : v = 0
    · subst hv
      simp only [ite_true, toNc_mkNode0, ihl, ihr, toNc, MonoidAlgebra.single_zero,
        zero_add, add_mul, mul_assoc]
    · simp only [hv, ite_false, toNc_addTrie, toNc_scale, toNc_mkNode0, ihl, ihr,
        toNc, add_mul, mul_assoc]
      abel

/-- Check that every coefficient stored in `t` is `0` or `1`. -/
def allZeroOrOne : Trie → Bool
  | .leaf => true
  | .node v l r => (v == 0 || v == 1) && allZeroOrOne l && allZeroOrOne r

lemma lookup_zero_or_one_of_allZeroOrOne {t : Trie} (h : t.allZeroOrOne = true) (w : Word) :
    t.lookup w = 0 ∨ t.lookup w = 1 := by
  induction t generalizing w with
  | leaf => exact Or.inl rfl
  | node v l r ihl ihr =>
    simp only [allZeroOrOne, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hv, hl⟩, hr⟩
    cases w with
    | nil => exact hv
    | cons x xs =>
      cases x
      · exact ihl hl xs
      · exact ihr hr xs

/-- List of all words with nonzero coefficient in `t`, in canonical trie order. -/
def words : Trie → List Word
  | .leaf => []
  | .node v l r =>
      (if v ≠ 0 then [ ([] : Word) ] else []) ++
      l.words.map (Letter.a :: ·) ++
      r.words.map (Letter.b :: ·)

lemma mem_words_iff (t : Trie) (w : Word) :
    w ∈ t.words ↔ t.lookup w ≠ 0 := by
  induction t generalizing w with
  | leaf => simp [words, lookup]
  | node v l r ihl ihr =>
    cases w with
    | nil =>
      simp [words, lookup]
    | cons x xs =>
      cases x
      · simp [words, lookup, ihl]
      · simp [words, lookup, ihr]

lemma nodup_words (t : Trie) : t.words.Nodup := by
  induction t with
  | leaf => simp [words]
  | node v l r ihl ihr =>
    simp only [words]
    have h1 : (if v ≠ 0 then [ ([] : Word) ] else []).Nodup := by
      split_ifs <;> simp
    have h2 : (l.words.map (Letter.a :: ·)).Nodup :=
      ihl.map (fun _ _ h => (List.cons.inj h).2)
    have h3 : (r.words.map (Letter.b :: ·)).Nodup :=
      ihr.map (fun _ _ h => (List.cons.inj h).2)
    have hd12 : ∀ w ∈ (if v ≠ 0 then [ ([] : Word) ] else []),
        w ∉ l.words.map (Letter.a :: ·) := by
      intro w hw
      split_ifs at hw <;> simp_all
    have hd12_3 : ∀ w ∈ ((if v ≠ 0 then [ ([] : Word) ] else []) ++ l.words.map (Letter.a :: ·)),
        w ∉ r.words.map (Letter.b :: ·) := by
      intro w hw
      simp only [List.mem_append, List.mem_map] at hw ⊢
      rintro ⟨u, _, rfl⟩
      rcases hw with hw1 | ⟨u', _, h'⟩
      · split_ifs at hw1 <;> simp_all
      · cases h'
    have h12 : ((if v ≠ 0 then [ ([] : Word) ] else []) ++ l.words.map (Letter.a :: ·)).Nodup :=
      List.nodup_append.mpr ⟨h1, h2, fun w hw1 _ hw2 heq => hd12 w hw1 (heq ▸ hw2)⟩
    exact List.nodup_append.mpr ⟨h12, h3, fun w hw1 _ hw2 heq => hd12_3 w hw1 (heq ▸ hw2)⟩

/-- Tree-recursive count of nonzero entries in `t` (recursion depth = height of `t`). -/
def card : Trie → ℕ
  | .leaf => 0
  | .node v l r => (if v ≠ 0 then 1 else 0) + l.card + r.card

lemma card_eq_words_length (t : Trie) : t.card = t.words.length := by
  induction t with
  | leaf => rfl
  | node v l r ihl ihr =>
    simp only [card, words, List.length_append, List.length_map, ihl, ihr]
    split_ifs <;> simp

/-- Tree-recursive check that all nonzero words in `t` have length at most `m`. -/
def allLenLe : ℕ → Trie → Bool
  | _, .leaf => true
  | 0, .node _ l r => l.card == 0 && r.card == 0
  | m + 1, .node _ l r => allLenLe m l && allLenLe m r

lemma len_le_of_allLenLe {t : Trie} {m : ℕ} (h : t.allLenLe m = true)
    {w : Word} (hw : t.lookup w ≠ 0) : w.length ≤ m := by
  induction t generalizing m w with
  | leaf => simp [lookup] at hw
  | node v l r ihl ihr =>
    cases m with
    | zero =>
      simp only [allLenLe, Bool.and_eq_true, beq_iff_eq] at h
      cases w with
      | nil => exact Nat.le_refl 0
      | cons x xs =>
        exfalso
        cases x
        · have hmem : xs ∈ l.words := (mem_words_iff l xs).mpr hw
          have hlen : 0 < l.words.length := List.length_pos_of_mem hmem
          rw [← card_eq_words_length] at hlen
          omega
        · have hmem : xs ∈ r.words := (mem_words_iff r xs).mpr hw
          have hlen : 0 < r.words.length := List.length_pos_of_mem hmem
          rw [← card_eq_words_length] at hlen
          omega
    | succ m =>
      simp only [allLenLe, Bool.and_eq_true] at h
      cases w with
      | nil => exact Nat.zero_le _
      | cons x xs =>
        simp only [List.length_cons]
        cases x
        · exact Nat.succ_le_succ (ihl h.1 hw)
        · exact Nat.succ_le_succ (ihr h.2 hw)

/-- Tree-recursive check that some nonzero word in `t` has exact length `m`. -/
def anyLenEq : ℕ → Trie → Bool
  | _, .leaf => false
  | 0, .node v _ _ => decide (v ≠ 0)
  | m + 1, .node _ l r => anyLenEq m l || anyLenEq m r

lemma exists_len_eq_of_anyLenEq {t : Trie} {m : ℕ} (h : t.anyLenEq m = true) :
    ∃ w : Word, t.lookup w ≠ 0 ∧ w.length = m := by
  induction t generalizing m with
  | leaf => simp [anyLenEq] at h
  | node v l r ihl ihr =>
    cases m with
    | zero =>
      simp only [anyLenEq, decide_eq_true_eq] at h
      exact ⟨[], h, rfl⟩
    | succ m =>
      simp only [anyLenEq, Bool.or_eq_true] at h
      rcases h with hl | hr
      · rcases ihl hl with ⟨w, hw, hlen⟩
        exact ⟨.a :: w, hw, by simp [hlen]⟩
      · rcases ihr hr with ⟨w, hw, hlen⟩
        exact ⟨.b :: w, hw, by simp [hlen]⟩

/-- Tree-recursive scaled Kraft sum `∑_{w ∈ t.words} 2^(m - |w|)`. -/
def kraftScaled : ℕ → Trie → ℕ
  | _, .leaf => 0
  | 0, .node v _ _ => if v ≠ 0 then 1 else 0
  | m + 1, .node v l r => (if v ≠ 0 then 2 ^ (m + 1) else 0) + l.kraftScaled m + r.kraftScaled m

lemma kraftScaled_eq_sum {t : Trie} {m : ℕ} (h : t.allLenLe m = true) :
    t.kraftScaled m = (t.words.map fun w => 2 ^ (m - w.length)).sum := by
  induction t generalizing m with
  | leaf => simp [kraftScaled, words]
  | node v l r ihl ihr =>
    cases m with
    | zero =>
      simp only [allLenLe, Bool.and_eq_true, beq_iff_eq] at h
      have hl0 : l.words = [] := by
        rw [← List.length_eq_zero_iff, ← card_eq_words_length]; exact h.1
      have hr0 : r.words = [] := by
        rw [← List.length_eq_zero_iff, ← card_eq_words_length]; exact h.2
      simp only [kraftScaled, words, hl0, hr0, List.map_nil, List.append_nil]
      split_ifs <;> simp
    | succ m =>
      simp only [allLenLe, Bool.and_eq_true] at h
      simp only [kraftScaled, words, List.map_append, List.sum_append, List.map_map]
      rw [ihl h.1, ihr h.2]
      have hmap_a :
          (List.map ((fun w : Word => 2 ^ (m + 1 - w.length)) ∘ (Letter.a :: ·)) l.words) =
          List.map (fun w : Word => 2 ^ (m - w.length)) l.words := by
        refine List.map_congr_left fun w _ => ?_
        simp
      have hmap_b :
          (List.map ((fun w : Word => 2 ^ (m + 1 - w.length)) ∘ (Letter.b :: ·)) r.words) =
          List.map (fun w : Word => 2 ^ (m - w.length)) r.words := by
        refine List.map_congr_left fun w _ => ?_
        simp
      rw [hmap_a, hmap_b]
      split_ifs <;> simp

/-- Tree-recursive filter of words in `t` satisfying a predicate `p` (depth = height of `t`). -/
def filterWords (p : Word → Bool) (t : Trie) : List Word :=
  go [] t
where
  go (revPref : Word) : Trie → List Word
    | .leaf => []
    | .node v l r =>
        let w := revPref.reverse
        (if v ≠ 0 && p w then [w] else []) ++
        go (.a :: revPref) l ++
        go (.b :: revPref) r

lemma filterWords_go_eq (p : Word → Bool) (revPref : Word) (t : Trie) :
    filterWords.go p revPref t =
      (t.words.map (revPref.reverse ++ ·)).filter p := by
  induction t generalizing revPref with
  | leaf => simp [filterWords.go, words]
  | node v l r ihl ihr =>
    simp only [filterWords.go, words, List.map_append, List.filter_append,
      List.map_map, ihl, ihr]
    have ha : List.map ((revPref.reverse ++ ·) ∘ (Letter.a :: ·)) l.words =
        List.map ((Letter.a :: revPref).reverse ++ ·) l.words := by
      refine List.map_congr_left fun u _ => ?_
      simp [List.reverse_cons]
    have hb : List.map ((revPref.reverse ++ ·) ∘ (Letter.b :: ·)) r.words =
        List.map ((Letter.b :: revPref).reverse ++ ·) r.words := by
      refine List.map_congr_left fun u _ => ?_
      simp [List.reverse_cons]
    rw [ha, hb]
    congr 2
    by_cases hv : v ≠ 0
    · by_cases hp : p revPref.reverse = true
      · simp [hv, hp]
      · simp [hv, hp]
    · simp [hv]

lemma filterWords_eq (p : Word → Bool) (t : Trie) :
    t.filterWords p = t.words.filter p := by
  unfold filterWords
  rw [filterWords_go_eq]
  simp

/-- Insert a small list of `(word, coeff)` pairs into a trie. -/
def ofListAux : Trie → List (Word × ℤ) → Trie
  | t, [] => t
  | t, (w, c) :: xs => ofListAux (t.add w c) xs

def ofList (L : List (Word × ℤ)) : Trie := ofListAux .leaf L

lemma ofListAux_toNc (t : Trie) (L : List (Word × ℤ)) :
    (ofListAux t L).toNc =
      t.toNc + (L.map fun p => MonoidAlgebra.single (FreeMonoid.ofList p.1) p.2).sum := by
  induction L generalizing t with
  | nil => simp [ofListAux]
  | cons p xs ih =>
    rcases p with ⟨w, c⟩
    simp only [ofListAux, ih, toNc_add, List.map_cons, List.sum_cons]
    abel

lemma ofList_toNc (L : List (Word × ℤ)) :
    (ofList L).toNc =
      (L.map fun p => MonoidAlgebra.single (FreeMonoid.ofList p.1) p.2).sum := by
  simp [ofList, ofListAux_toNc, toNc]

end Trie

/-- Noncommutative polynomial represented by a list of `(word, coeff)` pairs. -/
noncomputable def ncOfList (L : List (Word × ℤ)) : MonoidAlgebra ℤ (FreeMonoid Letter) :=
  (L.map fun p => MonoidAlgebra.single (FreeMonoid.ofList p.1) p.2).sum

lemma ncOfList_append (L₁ L₂ : List (Word × ℤ)) :
    ncOfList (L₁ ++ L₂) = ncOfList L₁ + ncOfList L₂ := by
  simp [ncOfList, List.map_append, List.sum_append]

/-- Explicit word list for `U`. -/
def listU : List Word :=
  [ [], [.a], [.b], [.a, .a], [.a, .b] ]

/-- Explicit word list for `H`. -/
def listH : List Word :=
  [ [.b, .a], [.b, .b], [.a, .a, .b], [.a, .b, .a], [.a, .b, .b],
    [.b, .b, .a], [.b, .b, .b], [.a, .a, .b, .b], [.a, .b, .b, .a],
    [.a, .b, .b, .b], [.b, .a, .a, .b], [.a, .a, .a, .b, .b],
    [.a, .b, .a, .a, .b], [.a, .a, .a, .a, .b, .b] ]

/-- Explicit word list for `P`. -/
def listP : List Word :=
  [ [], [.b, .a], [.b, .b], [.a, .a, .b], [.b, .a, .b],
    [.b, .a, .a, .a, .a], [.b, .a, .a, .a, .b], [.b, .b, .a, .a, .b],
    [.b, .b, .b, .a, .b], [.a, .a, .b, .b, .a, .b], [.b, .a, .b, .a, .a, .b],
    [.b, .a, .b, .b, .a, .b], [.b, .a, .a, .a, .a, .b, .a],
    [.b, .a, .a, .a, .a, .a, .a, .b], [.b, .b, .a, .a, .b, .b, .a, .b],
    [.b, .a, .a, .a, .a, .b, .a, .a, .a, .b], [.b, .a, .a, .a, .a, .b, .a, .b, .a, .b] ]

/-- Trie for `P` (17 words). -/
def trieP : Trie := Trie.ofList (listP.map (·, (1 : ℤ)))

/-- Trie for `A - 1 = a + b - 1`. -/
def trieAsub1 : Trie := Trie.ofList [ ([.a], 1), ([.b], 1), ([], -1) ]

/-- Trie for `Q = U + (H - 1)X` (20 terms). -/
def trieQ : Trie :=
  Trie.ofList (listU.map (·, (1 : ℤ)) ++ listH.map (fun h => (h ++ wordX, (1 : ℤ))) ++ [(wordX, -1)])

/-- Verified binary trie for `ncC = 1 + P(A - 1)Q` via direct trie multiplication. -/
def trieC : Trie :=
  Trie.add (Trie.mulTrie (Trie.mulTrie trieP trieAsub1) trieQ) [] 1

/-- The canonical 307-word list of `codeC`, extracted directly from `trieC`. -/
def codeCWords : List Word := trieC.words

lemma ncPoly_of_toFinset {L : List Word} (hnd : L.Nodup) :
    ncPoly L.toFinset = ncOfList (L.map (·, (1 : ℤ))) := by
  unfold ncPoly ncOfList
  rw [List.sum_toFinset _ hnd]
  simp [List.map_map, Function.comp_def]

lemma setU_eq_toFinset : setU = listU.toFinset := by decide
lemma setH_eq_toFinset : setH = listH.toFinset := by decide
lemma setP_eq_toFinset : setP = listP.toFinset := by decide
lemma listU_nodup : listU.Nodup := by decide
lemma listH_nodup : listH.Nodup := by decide
lemma listP_nodup : listP.Nodup := by decide

lemma trieP_toNc : trieP.toNc = ncPoly setP := by
  rw [trieP, Trie.ofList_toNc, setP_eq_toFinset, ncPoly_of_toFinset listP_nodup]
  rfl

lemma trieAsub1_toNc : trieAsub1.toNc = ncA - 1 := by
  rw [trieAsub1, Trie.ofList_toNc]
  unfold ncA
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 : (1 : MonoidAlgebra ℤ (FreeMonoid Letter)) =
      MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) 1 := rfl
  have hneg : MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) (-1 : ℤ) =
      -(MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) (1 : ℤ)) := by
    simp [MonoidAlgebra.single_neg]
  rw [hneg, ← h1]
  have ha : FreeMonoid.ofList [Letter.a] = FreeMonoid.of Letter.a := rfl
  have hb : FreeMonoid.ofList [Letter.b] = FreeMonoid.of Letter.b := rfl
  rw [ha, hb]
  abel

lemma trieQ_toNc : trieQ.toNc = ncQ := by
  rw [trieQ, Trie.ofList_toNc]
  change ncOfList (listU.map (·, (1 : ℤ)) ++ listH.map (fun h => (h ++ wordX, (1 : ℤ))) ++ [(wordX, -1)]) = ncQ
  unfold ncQ
  rw [ncOfList_append, ncOfList_append, setU_eq_toFinset, setH_eq_toFinset,
    ncPoly_of_toFinset listU_nodup, ncPoly_of_toFinset listH_nodup]
  have hmulH : ncOfList (listH.map (·, (1 : ℤ))) *
      MonoidAlgebra.single (FreeMonoid.ofList wordX) (1 : ℤ) =
      ncOfList (listH.map fun h => (h ++ wordX, (1 : ℤ))) := by
    unfold ncOfList
    induction listH with
    | nil => simp
    | cons h hs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, ih]
      congr 1
      rw [MonoidAlgebra.single_mul_single, one_mul]
      congr 1
  have hnegX : -(1 * MonoidAlgebra.single (FreeMonoid.ofList wordX) (1 : ℤ)) =
      ncOfList [(wordX, -1)] := by
    simp [ncOfList, MonoidAlgebra.single_neg]
  rw [sub_mul, hmulH, sub_eq_add_neg, hnegX, add_assoc]

lemma trieC_toNc_eq_ncC : trieC.toNc = ncC := by
  unfold trieC ncC
  rw [Trie.toNc_add, Trie.toNc_mulTrie, Trie.toNc_mulTrie,
    trieP_toNc, trieAsub1_toNc, trieQ_toNc]
  have h1 : MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) (1 : ℤ) =
      (1 : MonoidAlgebra ℤ (FreeMonoid Letter)) := rfl
  rw [h1, add_comm]

lemma ncC_coeff_eq_lookup (w : Word) :
    ncC.coeff (FreeMonoid.ofList w) = trieC.lookup w := by
  rw [← trieC_toNc_eq_ncC, Trie.toNc_coeff]

lemma trieC_allZeroOrOne : trieC.allZeroOrOne = true := by decide

/-- Every coefficient of `ncC = 1 + P(A - 1)Q` is `0` or `1`. -/
theorem ncC_coeff_zero_or_one (m : FreeMonoid Letter) :
    ncC.coeff m = 0 ∨ ncC.coeff m = 1 := by
  have hm : m = FreeMonoid.ofList (FreeMonoid.toList m) := (FreeMonoid.ofList_toList m).symm
  rw [hm, ncC_coeff_eq_lookup]
  exact Trie.lookup_zero_or_one_of_allZeroOrOne trieC_allZeroOrOne _

lemma mem_codeC_iff (w : Word) : w ∈ codeC ↔ w ∈ codeCWords := by
  unfold codeC codeCWords
  rw [Finset.mem_image, Trie.mem_words_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [Finsupp.mem_support_iff] at hm
    rwa [← ncC_coeff_eq_lookup, FreeMonoid.ofList_toList]
  · intro hne
    refine ⟨FreeMonoid.ofList w, ?_, FreeMonoid.toList_ofList w⟩
    rw [Finsupp.mem_support_iff, ncC_coeff_eq_lookup]
    exact hne

lemma codeC_eq_toFinset : codeC = codeCWords.toFinset := by
  ext w
  rw [mem_codeC_iff, List.mem_toFinset]

lemma codeCWords_nodup : codeCWords.Nodup := Trie.nodup_words trieC

lemma ncOfList_ones_coeff (L : List Word) (hnd : L.Nodup) (w : Word) :
    (ncOfList (L.map (·, (1 : ℤ)))).coeff (FreeMonoid.ofList w) =
      if w ∈ L then 1 else 0 := by
  unfold ncOfList
  rw [List.map_map]
  induction L with
  | nil => simp
  | cons u us ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu, hus⟩
    simp only [List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add, add_apply,
      Function.comp_apply, MonoidAlgebra.coeff_single, ih hus]
    by_cases hwu : w = u
    · subst hwu
      simp [hu]
    · simp [hwu]

/-- `ncPoly codeC = ncC`. -/
theorem ncPoly_codeC_eq_ncC : ncPoly codeC = ncC := by
  ext m
  have hm : m = FreeMonoid.ofList (FreeMonoid.toList m) := (FreeMonoid.ofList_toList m).symm
  rw [hm]
  set w := FreeMonoid.toList m
  rw [codeC_eq_toFinset, ncPoly_of_toFinset codeCWords_nodup,
    ncOfList_ones_coeff codeCWords codeCWords_nodup w, ncC_coeff_eq_lookup]
  rcases Trie.lookup_zero_or_one_of_allZeroOrOne trieC_allZeroOrOne w with h0 | h1'
  · have hnot : w ∉ codeCWords := by
      rw [codeCWords, Trie.mem_words_iff]; simp [h0]
    simp [h0, hnot]
  · have hmem : w ∈ codeCWords := by
      rw [codeCWords, Trie.mem_words_iff]; simp [h1']
    simp [h1', hmem]

/-- `codeC` has exactly `307` words. -/
theorem codeC_card : codeC.card = 307 := by
  rw [codeC_eq_toFinset, List.toFinset_card_of_nodup codeCWords_nodup,
    codeCWords, ← Trie.card_eq_words_length]
  decide

/-- Every word of `codeC` is nonempty. -/
theorem codeC_nonempty : ∀ w ∈ codeC, w ≠ [] := by
  intro w hw hnil
  subst hnil
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff] at hw
  exact hw (by decide)

lemma trieC_allLenLe_21 : trieC.allLenLe 21 = true := by decide

/-- Every word of `codeC` has length at most `21`. -/
theorem codeC_len_le : ∀ w ∈ codeC, w.length ≤ 21 := by
  intro w hw
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff] at hw
  exact Trie.len_le_of_allLenLe trieC_allLenLe_21 hw

/-- `codeC` contains a word of length `21`. -/
theorem codeC_exists_len_21 : ∃ w ∈ codeC, w.length = 21 := by
  have hcheck : trieC.anyLenEq 21 = true := by decide
  rcases Trie.exists_len_eq_of_anyLenEq hcheck with ⟨w, hw, hlen⟩
  exact ⟨w, (mem_codeC_iff w).mpr ((Trie.mem_words_iff trieC w).mpr hw), hlen⟩

/-- Exact integer Kraft sum `∑_{w ∈ codeC} 2^(21 - |w|) = 2^21`. -/
theorem codeC_kraft_nat :
    ∑ w ∈ codeC, (2 : ℕ) ^ (21 - w.length) = 2 ^ 21 := by
  rw [codeC_eq_toFinset, List.sum_toFinset _ codeCWords_nodup,
    codeCWords, ← Trie.kraftScaled_eq_sum trieC_allLenLe_21]
  decide

/-- `kraftSum codeC = 1`. -/
theorem codeC_kraftSum : kraftSum codeC = 1 := by
  rw [kraftSum_eq_div_pow codeC_len_le, codeC_kraft_nat]
  norm_num

/-- Computable list of the 39 words in `codeC39` (extracted directly by trie traversal). -/
def codeC39Words : List Word :=
  trieC.filterWords fun w => decide (w.count Letter.a ≤ 5 ∧ w.count Letter.b ≤ 4)

lemma codeC39Words_eq_filter :
    codeC39Words = codeCWords.filter fun w => decide (w.count Letter.a ≤ 5 ∧ w.count Letter.b ≤ 4) :=
  Trie.filterWords_eq _ trieC

lemma codeC39_eq_toFinset : codeC39 = codeC39Words.toFinset := by
  rw [codeC39Words_eq_filter]
  ext w
  simp only [codeC39, Finset.mem_filter, mem_codeC_iff, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]

lemma codeC39Words_nodup : codeC39Words.Nodup := by
  rw [codeC39Words_eq_filter]
  exact codeCWords_nodup.filter _

theorem codeC39_card : codeC39.card = 39 := by
  rw [codeC39_eq_toFinset, List.toFinset_card_of_nodup codeC39Words_nodup]
  decide

theorem codeC39_places :
    ∑ w ∈ codeC39, Nat.choose (9 - w.length) (5 - w.count Letter.a) = 127 := by
  rw [codeC39_eq_toFinset, List.sum_toFinset _ codeC39Words_nodup]
  decide

/-- Section 7 obstruction: no superset of `codeC39` is commutatively equivalent to a prefix set. -/
theorem codeC39_no_comm_equiv_prefix {S : Set Word} (hsub : (codeC39 : Set Word) ⊆ S) :
    ¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent S B := by
  refine not_comm_equiv_prefix_of_places_gt (F := codeC39) (I := 5) (J := 4) ?_ ?_ hsub
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · rw [codeC39_places]
    decide

/-- Theorem 1 obstruction for `codeC` itself. -/
theorem codeC_no_comm_equiv_prefix :
    ¬ ∃ B : Set Word, IsPrefixSet B ∧ CommutativelyEquivalent (codeC : Set Word) B :=
  codeC39_no_comm_equiv_prefix (Finset.filter_subset _ codeC)

/-- Computable list of the 12 words in `setT` with composition `(6, 9)`. -/
def setTWords : List Word :=
  trieC.filterWords fun w => decide (w.count Letter.a = 6 ∧ w.count Letter.b = 9)

lemma setTWords_eq_filter :
    setTWords = codeCWords.filter fun w => decide (w.count Letter.a = 6 ∧ w.count Letter.b = 9) :=
  Trie.filterWords_eq _ trieC

lemma setT_eq_toFinset : setT = setTWords.toFinset := by
  rw [setTWords_eq_filter]
  ext w
  simp only [setT, Finset.mem_filter, mem_codeC_iff, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]

lemma setTWords_nodup : setTWords.Nodup := by
  rw [setTWords_eq_filter]
  exact codeCWords_nodup.filter _

theorem setT_card : setT.card = 12 := by
  rw [setT_eq_toFinset, List.toFinset_card_of_nodup setTWords_nodup]
  decide

/-- Concrete membership witnesses in `codeC` used in Sections 4 and 6. -/
theorem mem_codeC_aaa : ([Letter.a, Letter.a, Letter.a] : Word) ∈ codeC := by
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; decide

theorem mem_codeC_bbbb : ([Letter.b, Letter.b, Letter.b, Letter.b] : Word) ∈ codeC := by
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; decide

theorem mem_codeC_baba : ([Letter.b, Letter.a, Letter.b, Letter.a] : Word) ∈ codeC := by
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; decide

theorem mem_codeC_babaa : ([Letter.b, Letter.a, Letter.b, Letter.a, Letter.a] : Word) ∈ codeC := by
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; decide

theorem mem_codeC_bbaaa : ([Letter.b, Letter.b, Letter.a, Letter.a, Letter.a] : Word) ∈ codeC := by
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; decide

theorem mem_codeC_sync_u :
    ([Letter.a, Letter.a, Letter.b, Letter.a, Letter.a, Letter.a] : Word) ∈ codeC := by
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; decide

theorem mem_codeC_sync_v :
    ([Letter.a, Letter.a, Letter.a, Letter.b, Letter.a, Letter.b, Letter.b, Letter.b] : Word) ∈
      codeC := by
  rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; decide

/-- `codeC` is not a prefix set (`baba <+: babaa`). -/
theorem codeC_not_prefix : ¬ IsPrefixSet (codeC : Set Word) := by
  intro hpref
  have h := hpref _ mem_codeC_baba _ mem_codeC_babaa ⟨[.a], rfl⟩
  cases h

/-- `codeC` is not a suffix set (`aaa <:+ bbaaa`). -/
theorem codeC_not_suffix : ¬ IsSuffixSet (codeC : Set Word) := by
  intro hsuff
  have h := hsuff _ mem_codeC_aaa _ mem_codeC_bbaaa ⟨[.b, .b], rfl⟩
  cases h

end CommutativeEquivalenceCounterexample
