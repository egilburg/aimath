module

public import Mathlib.Data.Finset.Card

/-!
# Active-Clause LRAT Verifier and Exact CNF Soundness (`ActiveRUPCheck`)

This module formalizes a kernel-verified (`decide +kernel`, zero `native_decide`, zero `sorry`,
zero `axiom`) active-clause LRAT (hint-guided RUP) refutation checker together with exact CNF
soundness for the `exact_model.py` / `numeric_cert.py` complete bayonet code (CBC) encoding:

1. **SAT / Literal / Clause Semantics**:
   - `Lit := Int`, `evalLit`, `evalClause`, `Satisfies`.
2. **Kernel-Fast Data Structures (`BinTree`, `Trie`)**:
   - Bottom-up balanced `BinTree` (`buildTree`, `BinTree.get?`) for `O(log N)` verified random access.
   - Binary `Trie` (`Trie.get?`, `Trie.set`) with native `Nat.mod 2` / `Nat.div 2` branching for
     `O(log N)` derived-clause storage and `O(N)` uniqueness checking (`checkUnique`).
3. **LRAT Refutation Checker (`checkLRATProof` & `checkLRATProof_sound`)**:
   - Hint-guided unit propagation (`scanClause`, `runHints`, `checkLRATStep`, `checkLRATLoop`)
     requiring only linear scans over active step literals and `O(log N)` clause lookups.
   - Soundness theorem `checkLRATProof_sound`: any model satisfying `initClauses` yields `False`.
4. **Inductive Threshold Merge Tree (`ThreshTree`) and Canonical Valuation (`canonicalVal`)**:
   - Exact unary threshold merge tree matching `exact_model.py`'s `thresholds` construction.
   - Canonical Boolean valuation `canonicalVal T allowed tree` determined by any valid `T : Finset Cell`.
   - Soundness of all active CNF clause kinds (`ClauseProof`): rectangle coverage (`.rect`),
     rectangle/external pairwise conflicts (`.conflictRect`, `.conflictExt`), monotone and
     upper-bound threshold merge clauses (`.mergePos`, `.mergeNeg`), and the short-word top unit
     clause (`.topUnit`).
5. **Master Soundness Theorems (`verifyActiveLRATWith_sound`, `verifyActiveLRAT_sound`)**:
   - If `verifyActiveLRAT ... = true`, no `T : Finset (Nat × Nat)` subset of `allowed` hits every
     rectangle `(cliques[c], selectors[s])` once while having at least `target` short cells
     `i + j + 1 ≤ k`.
-/

set_option autoImplicit false


@[expose] public section

namespace ShorAndStrongTriangle

section SATSemantics

/-- SAT literal: nonzero integer (`l > 0` is positive `l.natAbs`, `l < 0` is negated `l.natAbs`). -/
abbrev Lit := Int

/-- Evaluate a literal under a Boolean assignment `σ : Nat → Bool`. -/
def evalLit (σ : Nat → Bool) (l : Lit) : Bool :=
  if l > 0 then σ l.natAbs else !(σ l.natAbs)

/-- Evaluate a disjunctive clause under `σ`. -/
def evalClause (σ : Nat → Bool) (c : List Lit) : Bool :=
  c.any (evalLit σ)

/-- Assignment `σ` satisfies CNF formula `F`. -/
def Satisfies (σ : Nat → Bool) (F : List (List Lit)) : Prop :=
  ∀ c ∈ F, evalClause σ c = true

theorem evalLit_neg {σ : Nat → Bool} {l : Lit} (hl : l ≠ 0) :
    evalLit σ (-l) = !(evalLit σ l) := by
  cases l with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hl rfl)
    | succ k =>
      have h1 : Int.ofNat (k + 1) > 0 := Int.ofNat_lt.mpr (Nat.succ_pos k)
      have h2 : ¬(-(Int.ofNat (k + 1)) > 0) :=
        Int.not_lt.mpr (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg (k + 1)))
      rw [evalLit, evalLit, ite_eq_left h1, ite_eq_right h2, Int.natAbs_neg]
  | negSucc k =>
    have h1 : ¬(Int.negSucc k > 0) := Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k))
    have h2 : -(Int.negSucc k) > 0 := Int.ofNat_lt.mpr (Nat.succ_pos k)
    rw [evalLit, evalLit, ite_eq_right h1, ite_eq_left h2, Int.natAbs_neg]
    exact (Bool.not_not _).symm

@[simp]
theorem evalClause_nil (σ : Nat → Bool) : evalClause σ [] = false := rfl

@[simp]
theorem evalClause_cons (σ : Nat → Bool) (l : Lit) (c : List Lit) :
    evalClause σ (l :: c) = (evalLit σ l || evalClause σ c) := rfl

theorem evalClause_of_mem_true {σ : Nat → Bool} {c : List Lit} {l : Lit}
    (hl : l ∈ c) (htrue : evalLit σ l = true) : evalClause σ c = true := by
  unfold evalClause
  exact List.any_eq_true.mpr ⟨l, hl, htrue⟩

theorem evalLit_false_of_evalClause_false {σ : Nat → Bool} {c : List Lit}
    (hc : evalClause σ c = false) {l : Lit} (hl : l ∈ c) : evalLit σ l = false := by
  unfold evalClause at hc
  cases hval : evalLit σ l with
  | false => rfl
  | true =>
    have htrue : c.any (evalLit σ) = true := List.any_eq_true.mpr ⟨l, hl, hval⟩
    rw [htrue] at hc
    cases hc

end SATSemantics

section KernelContainers

/-- Balanced binary tree for `O(log N)` random access under `decide +kernel`. -/
inductive BinTree (α : Type) where
  | empty : BinTree α
  | leaf (v : α) : BinTree α
  | node (leftSize : Nat) (l r : BinTree α) : BinTree α
  deriving Repr

/-- Pair adjacent trees in a forest for bottom-up tree construction. -/
def pairUp {α : Type} : List (BinTree α × Nat) → List (BinTree α × Nat)
  | (a, sa) :: (b, sb) :: rest => (.node sa a b, sa + sb) :: pairUp rest
  | xs => xs

/-- Bottom-up tree construction with explicit structural fuel. -/
def buildTreeAux {α : Type} : Nat → List (BinTree α × Nat) → BinTree α
  | _, [] => .empty
  | _, [(t, _)] => t
  | 0, (t, _) :: _ => t
  | fuel + 1, ts => buildTreeAux fuel (pairUp ts)

/-- Build a balanced `BinTree` from a list in `O(N)` steps. -/
def buildTree {α : Type} (xs : List α) : BinTree α :=
  buildTreeAux xs.length (xs.map fun x => (.leaf x, 1))

/-- Lookup index `i` in a `BinTree`. -/
def BinTree.get? {α : Type} : BinTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, i => if i == 0 then some v else none
  | .node sl l r, i => if i < sl then l.get? i else r.get? (i - sl)

/-- Every value stored in a `BinTree` satisfies `P`. -/
def BinTree.All {α : Type} (P : α → Prop) : BinTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node _ l r => l.All P ∧ r.All P

/-- Flatten a `BinTree` to a list. -/
def BinTree.toList {α : Type} : BinTree α → List α
  | .empty => []
  | .leaf v => [v]
  | .node _ l r => l.toList ++ r.toList

/-- Left-subtree size annotations match actual flattened lengths. -/
def BinTree.Sized {α : Type} : BinTree α → Prop
  | .empty => True
  | .leaf _ => True
  | .node sl l r => sl = l.toList.length ∧ l.Sized ∧ r.Sized

theorem BinTree.get?_all {α : Type} {P : α → Prop} {t : BinTree α}
    (ht : t.All P) {i : Nat} {v : α} (hget : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => simp [BinTree.get?] at hget
  | leaf w =>
    simp only [BinTree.get?] at hget
    split_ifs at hget
    cases hget
    exact ht
  | node sl l r ihl ihr =>
    simp only [BinTree.get?] at hget
    split_ifs at hget with hlt
    · exact ihl ht.1 hget
    · exact ihr ht.2 hget

theorem BinTree.get?_eq_toList {α : Type} {t : BinTree α} (hs : t.Sized) (i : Nat) :
    t.get? i = t.toList[i]? := by
  induction t generalizing i with
  | empty => simp [BinTree.get?, BinTree.toList]
  | leaf v =>
    cases i with
    | zero => simp [BinTree.get?, BinTree.toList]
    | succ k => simp [BinTree.get?, BinTree.toList]
  | node sl l r ihl ihr =>
    rcases hs with ⟨hsl, hl, hr⟩
    subst hsl
    simp only [BinTree.get?, BinTree.toList]
    split_ifs with hlt
    · rw [List.getElem?_append_left hlt]
      exact ihl hl i
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)]
      exact ihr hr (i - l.toList.length)

private theorem pairUp_length {α : Type} (ts : List (BinTree α × Nat)) :
    (pairUp ts).length ≤ ts.length ∧ (2 ≤ ts.length → (pairUp ts).length < ts.length) := by
  match ts with
  | [] => simp [pairUp]
  | [x] => simp [pairUp]
  | a :: b :: rest =>
    have ih := pairUp_length rest
    simp only [pairUp, List.length_cons]
    constructor <;> omega

private theorem pairUp_all {α : Type} {P : α → Prop} {ts : List (BinTree α × Nat)}
    (hts : ∀ p ∈ ts, p.1.All P) : ∀ p ∈ pairUp ts, p.1.All P := by
  match ts with
  | [] => intro p hp; simp [pairUp] at hp
  | [a] => exact hts
  | (a, sa) :: (b, sb) :: rest =>
    intro p hp
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hts (a, sa) (by simp), hts (b, sb) (by simp)⟩
    · exact pairUp_all (fun q hq => hts q (by simp [hq])) p hp

private theorem pairUp_sized {α : Type} {ts : List (BinTree α × Nat)}
    (hts : ∀ p ∈ ts, p.1.Sized ∧ p.2 = p.1.toList.length) :
    ∀ p ∈ pairUp ts, p.1.Sized ∧ p.2 = p.1.toList.length := by
  match ts with
  | [] => intro p hp; simp [pairUp] at hp
  | [a] => exact hts
  | (a, sa) :: (b, sb) :: rest =>
    intro p hp
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hp
    · have ha := hts (a, sa) (by simp)
      have hb := hts (b, sb) (by simp)
      dsimp only at ha hb
      refine ⟨⟨ha.2, ha.1, hb.1⟩, ?_⟩
      simp only [BinTree.toList, List.length_append]
      rw [ha.2, hb.2]
    · exact pairUp_sized (fun q hq => hts q (by simp [hq])) p hp

private theorem pairUp_flatMap {α : Type} (ts : List (BinTree α × Nat)) :
    (pairUp ts).flatMap (fun p => p.1.toList) = ts.flatMap (fun p => p.1.toList) := by
  match ts with
  | [] => simp [pairUp]
  | [a] => simp [pairUp]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [pairUp, List.flatMap_cons, BinTree.toList, List.append_assoc]
    rw [pairUp_flatMap rest]

private theorem buildTreeAux_all {α : Type} {P : α → Prop} (fuel : Nat)
    {ts : List (BinTree α × Nat)} (hts : ∀ p ∈ ts, p.1.All P) :
    (buildTreeAux fuel ts).All P := by
  induction fuel generalizing ts with
  | zero =>
    cases ts with
    | nil => trivial
    | cons p rest =>
      cases rest with
      | nil => exact hts p (by simp)
      | cons q rest' => exact hts p (by simp)
  | succ f ih =>
    cases ts with
    | nil => trivial
    | cons p rest =>
      cases rest with
      | nil => exact hts p (by simp)
      | cons q rest' =>
        exact ih (pairUp_all hts)

private theorem buildTreeAux_spec {α : Type} (fuel : Nat) (ts : List (BinTree α × Nat))
    (hlen : ts.length ≤ fuel)
    (hs : ∀ p ∈ ts, p.1.Sized ∧ p.2 = p.1.toList.length) :
    (buildTreeAux fuel ts).Sized ∧
      (buildTreeAux fuel ts).toList = ts.flatMap (fun p => p.1.toList) := by
  induction fuel generalizing ts with
  | zero =>
    have hnil : ts = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    simp [buildTreeAux, BinTree.Sized, BinTree.toList]
  | succ f ih =>
    cases ts with
    | nil => simp [buildTreeAux, BinTree.Sized, BinTree.toList]
    | cons p rest =>
      cases rest with
      | nil =>
        have hp := hs p (by simp)
        simp [buildTreeAux, hp.1]
      | cons q rest' =>
        have hlt := (pairUp_length (p :: q :: rest')).2 (by simp)
        have hlen' : (pairUp (p :: q :: rest')).length ≤ f := by omega
        have hres := ih (pairUp (p :: q :: rest')) hlen' (pairUp_sized hs)
        rw [pairUp_flatMap] at hres
        exact hres

theorem buildTree_all {α : Type} {P : α → Prop} {xs : List α}
    (hxs : ∀ x ∈ xs, P x) : (buildTree xs).All P := by
  apply buildTreeAux_all
  intro p hp
  rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
  exact hxs x hx

theorem buildTree_sized_and_toList {α : Type} (xs : List α) :
    (buildTree xs).Sized ∧ (buildTree xs).toList = xs := by
  unfold buildTree
  have hspec := buildTreeAux_spec xs.length (xs.map fun x => (.leaf x, 1))
    (by simp)
    (by
      intro p hp
      rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
      simp [BinTree.Sized, BinTree.toList])
  refine ⟨hspec.1, ?_⟩
  rw [hspec.2]
  clear hspec
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [BinTree.toList, ih]

theorem buildTree_get? {α : Type} (xs : List α) (i : Nat) :
    (buildTree xs).get? i = xs[i]? := by
  have h := buildTree_sized_and_toList xs
  rw [BinTree.get?_eq_toList h.1, h.2]

/-- Binary trie indexed by `Nat` using native `Nat.mod 2` and `Nat.div 2`. -/
inductive Trie (α : Type) where
  | empty : Trie α
  | leaf (v : α) : Trie α
  | node (l r : Trie α) : Trie α
  deriving Repr

/-- Lookup key `k` in a `Trie` with depth `fuel`. -/
def Trie.get? {α : Type} : Nat → Nat → Trie α → Option α
  | _, _, .empty => none
  | _, _, .leaf v => some v
  | 0, _, .node _ _ => none
  | fuel + 1, k, .node l r =>
    if k % 2 == 0 then Trie.get? fuel (k / 2) l else Trie.get? fuel (k / 2) r

/-- Insert/update key `k` with value `v` in a `Trie` of depth `fuel`. -/
def Trie.set {α : Type} : Nat → Nat → α → Trie α → Trie α
  | 0, _, v, _ => .leaf v
  | fuel + 1, k, v, t =>
    match t with
    | .node l r =>
      if k % 2 == 0 then .node (Trie.set fuel (k / 2) v l) r
      else .node l (Trie.set fuel (k / 2) v r)
    | _ =>
      if k % 2 == 0 then .node (Trie.set fuel (k / 2) v .empty) .empty
      else .node .empty (Trie.set fuel (k / 2) v .empty)

/-- Every value stored in a `Trie` satisfies `P`. -/
def Trie.All {α : Type} (P : α → Prop) : Trie α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

/-- Structural depth invariant for `Trie`. -/
def Trie.WF {α : Type} : Nat → Trie α → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | fuel + 1, .node l r => l.WF fuel ∧ r.WF fuel

theorem Trie.get?_all {α : Type} {P : α → Prop} {fuel k : Nat} {t : Trie α}
    (ht : t.All P) {v : α} (hget : t.get? fuel k = some v) : P v := by
  induction fuel generalizing k t with
  | zero =>
    cases t with
    | empty => simp [Trie.get?] at hget
    | leaf w => simp [Trie.get?] at hget; subst hget; exact ht
    | node _ _ => simp [Trie.get?] at hget
  | succ f ih =>
    cases t with
    | empty => simp [Trie.get?] at hget
    | leaf w => simp [Trie.get?] at hget; subst hget; exact ht
    | node l r =>
      simp only [Trie.get?] at hget
      split_ifs at hget
      · exact ih ht.1 hget
      · exact ih ht.2 hget

theorem Trie.set_all {α : Type} {P : α → Prop} {fuel k : Nat} {v : α} {t : Trie α}
    (ht : t.All P) (hv : P v) : (Trie.set fuel k v t).All P := by
  induction fuel generalizing k t with
  | zero => exact hv
  | succ f ih =>
    cases t with
    | empty =>
      simp only [Trie.set]
      split_ifs
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf _ =>
      simp only [Trie.set]
      split_ifs
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | node l r =>
      simp only [Trie.set]
      split_ifs
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩

theorem Trie.WF_empty {α : Type} (fuel : Nat) : (Trie.empty : Trie α).WF fuel := by
  cases fuel <;> trivial

theorem Trie.WF_set {α : Type} {fuel k : Nat} {v : α} {t : Trie α}
    (ht : t.WF fuel) : (Trie.set fuel k v t).WF fuel := by
  induction fuel generalizing k t with
  | zero => trivial
  | succ f ih =>
    cases t with
    | empty =>
      simp only [Trie.set]
      split_ifs
      · exact ⟨ih (Trie.WF_empty f), Trie.WF_empty f⟩
      · exact ⟨Trie.WF_empty f, ih (Trie.WF_empty f)⟩
    | leaf _ => exact False.elim ht
    | node l r =>
      simp only [Trie.set]
      split_ifs
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩

theorem Trie.get?_set_eq {α : Type} (fuel k : Nat) (v : α) (t : Trie α) :
    (Trie.set fuel k v t).get? fuel k = some v := by
  induction fuel generalizing k t with
  | zero => simp [Trie.set, Trie.get?]
  | succ f ih =>
    cases t with
    | empty =>
      simp only [Trie.set]
      split_ifs with h
      · simp [Trie.get?, h, ih]
      · simp [Trie.get?, h, ih]
    | leaf _ =>
      simp only [Trie.set]
      split_ifs with h
      · simp [Trie.get?, h, ih]
      · simp [Trie.get?, h, ih]
    | node l r =>
      simp only [Trie.set]
      split_ifs with h
      · simp [Trie.get?, h, ih]
      · simp [Trie.get?, h, ih]

theorem Trie.get?_set_ne {α : Type} {fuel k₁ k₂ : Nat} {v : α} {t : Trie α}
    (ht : t.WF fuel) (hk₁ : k₁ < 2 ^ fuel) (hk₂ : k₂ < 2 ^ fuel) (hne : k₁ ≠ k₂) :
    (Trie.set fuel k₁ v t).get? fuel k₂ = t.get? fuel k₂ := by
  induction fuel generalizing k₁ k₂ t with
  | zero => omega
  | succ f ih =>
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : k₁ / 2 < 2 ^ f := by omega
    have h2 : k₂ / 2 < 2 ^ f := by omega
    cases t with
    | leaf _ => exact False.elim ht
    | empty =>
      simp only [Trie.set]
      by_cases p1 : k₁ % 2 == 0 <;> by_cases p2 : k₂ % 2 == 0
      · have hdiv : k₁ / 2 ≠ k₂ / 2 := by
          simp only [beq_iff_eq] at p1 p2
          omega
        simp [p1, p2, Trie.get?, ih (Trie.WF_empty f) h1 h2 hdiv]
      · simp [p1, p2, Trie.get?]
      · simp [p1, p2, Trie.get?]
      · have hdiv : k₁ / 2 ≠ k₂ / 2 := by
          simp only [beq_iff_eq] at p1 p2
          omega
        simp [p1, p2, Trie.get?, ih (Trie.WF_empty f) h1 h2 hdiv]
    | node l r =>
      simp only [Trie.set]
      by_cases p1 : k₁ % 2 == 0 <;> by_cases p2 : k₂ % 2 == 0
      · have hdiv : k₁ / 2 ≠ k₂ / 2 := by
          simp only [beq_iff_eq] at p1 p2
          omega
        simp [p1, p2, Trie.get?, ih ht.1 h1 h2 hdiv]
      · simp [p1, p2, Trie.get?]
      · simp [p1, p2, Trie.get?]
      · have hdiv : k₁ / 2 ≠ k₂ / 2 := by
          simp only [beq_iff_eq] at p1 p2
          omega
        simp [p1, p2, Trie.get?, ih ht.2 h1 h2 hdiv]

/-- Linear-time `Nodup` check for `Nat` keys below `bound ≤ 2 ^ depth`. -/
def checkUniqueAux (depth bound : Nat) (seen : Trie Bool) : List Nat → Bool
  | [] => true
  | x :: xs =>
    if x < bound then
      match seen.get? depth x with
      | some _ => false
      | none => checkUniqueAux depth bound (seen.set depth x true) xs
    else
      false

private theorem checkUniqueAux_not_mem {depth bound : Nat} (hb : bound ≤ 2 ^ depth)
    {seen : Trie Bool} (hwf : seen.WF depth) {y : Nat} (hyb : y < bound)
    (hyseen : seen.get? depth y = some true) {xs : List Nat}
    (hok : checkUniqueAux depth bound seen xs = true) : y ∉ xs := by
  induction xs generalizing seen with
  | nil => simp
  | cons z zs ih =>
    simp only [checkUniqueAux] at hok
    split_ifs at hok with hz
    cases hget : seen.get? depth z with
    | some _ =>
      rw [hget] at hok
      cases hok
    | none =>
      rw [hget] at hok
      have hne : z ≠ y := by
        intro heq
        subst heq
        rw [hyseen] at hget
        cases hget
      have hget' : (seen.set depth z true).get? depth y = some true := by
        rw [Trie.get?_set_ne hwf (Nat.lt_of_lt_of_le hz hb) (Nat.lt_of_lt_of_le hyb hb) hne]
        exact hyseen
      have hnotmem := ih (Trie.WF_set hwf) hget' hok
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hne rfl
      · exact hnotmem hmem'

theorem checkUniqueAux_sound {depth bound : Nat} (hb : bound ≤ 2 ^ depth)
    {seen : Trie Bool} (hwf : seen.WF depth) {xs : List Nat}
    (hok : checkUniqueAux depth bound seen xs = true) : xs.Nodup := by
  induction xs generalizing seen with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [checkUniqueAux] at hok
    split_ifs at hok with hx
    cases hget : seen.get? depth x with
    | some _ =>
      rw [hget] at hok
      cases hok
    | none =>
      rw [hget] at hok
      refine List.nodup_cons.mpr ⟨?_, ih (Trie.WF_set hwf) hok⟩
      exact checkUniqueAux_not_mem hb (Trie.WF_set hwf) hx (Trie.get?_set_eq depth x true seen) hok

/-- Fast `Nodup` check for `List Nat`, falling back to `decide xs.Nodup` if keys exceed `65535`. -/
def checkUniqueNat (xs : List Nat) : Bool :=
  if xs.all (· < 65536) then
    checkUniqueAux 16 65536 .empty xs
  else
    decide xs.Nodup

theorem checkUniqueNat_sound {xs : List Nat} (h : checkUniqueNat xs = true) : xs.Nodup := by
  unfold checkUniqueNat at h
  split_ifs at h
  · exact checkUniqueAux_sound (by decide) (Trie.WF_empty 16) h
  · exact of_decide_eq_true h

/-- Fast `Nodup` check for `List (Nat × Nat)` bounded by `n × n`. -/
def checkCellsNodup (n : Nat) (cells : List (Nat × Nat)) : Bool :=
  if 0 < n && n * n ≤ 65536 && cells.all (fun p => p.1 < n && p.2 < n) then
    checkUniqueAux 16 65536 .empty (cells.map fun p => p.1 * n + p.2)
  else
    decide cells.Nodup

private theorem nodup_of_map_injOn {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (hmap : (xs.map f).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hmap
    rw [List.nodup_cons]
    refine ⟨fun hx => hmap.1 ?_, ih (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])) hmap.2⟩
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem checkCellsNodup_sound {n : Nat} {cells : List (Nat × Nat)}
    (h : checkCellsNodup n cells = true) : cells.Nodup := by
  unfold checkCellsNodup at h
  split_ifs at h with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
    rcases hcond with ⟨⟨hn, _⟩, hbounds⟩
    have hnodup := checkUniqueAux_sound (by decide) (Trie.WF_empty 16) h
    have hinj : ∀ p ∈ cells, ∀ q ∈ cells, p.1 * n + p.2 = q.1 * n + q.2 → p = q := by
      intro p hp q hq heq
      have hp' := hbounds p hp
      have hq' := hbounds q hq
      have hp2 : p.2 < n := hp'.2
      have hq2 : q.2 < n := hq'.2
      have hfst : p.1 = q.1 := by
        have h1 : (p.1 * n + p.2) / n = p.1 := by
          rw [Nat.mul_comm p.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hp2, Nat.add_zero]
        have h2 : (q.1 * n + q.2) / n = q.1 := by
          rw [Nat.mul_comm q.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hq2, Nat.add_zero]
        have hdiv := congrArg (· / n) heq
        rw [h1, h2] at hdiv
        exact hdiv
      have hsnd : p.2 = q.2 := by
        rw [hfst] at heq
        omega
      exact Prod.ext hfst hsnd
    exact nodup_of_map_injOn hinj hnodup
  · exact of_decide_eq_true h

end KernelContainers

section LRATChecker

/-- Outcome of scanning a clause against the currently falsified literals. -/
inductive ScanResult where
  | conflict
  | unit (u : Lit)
  | nonUnit
  deriving DecidableEq, Repr

/-- Scan a clause `cl` against `falsified` literals:
    - `.conflict` if all literals in `cl` belong to `falsified`,
    - `.unit u` if exactly one literal `u` is not in `falsified`,
    - `.nonUnit` if two or more literals are not in `falsified`. -/
def scanClause (falsified : List Lit) : List Lit → ScanResult
  | [] => .conflict
  | l :: ls =>
    if falsified.any (· == l) then
      scanClause falsified ls
    else if ls.all (fun x => falsified.any (· == x)) then
      .unit l
    else
      .nonUnit

theorem scanClause_sound {σ : Nat → Bool} {falsified cl : List Lit}
    (hf : ∀ x ∈ falsified, evalLit σ x = false)
    (hcl : evalClause σ cl = true) :
    match scanClause falsified cl with
    | .conflict => False
    | .unit u => evalLit σ u = true
    | .nonUnit => True := by
  induction cl with
  | nil => simp [evalClause] at hcl
  | cons l ls ih =>
    simp only [scanClause]
    split_ifs with hl hall
    · have hl_false : evalLit σ l = false := by
        rcases List.any_eq_true.mp hl with ⟨x, hx, hbeq⟩
        have hxeq : x = l := by simpa using hbeq
        subst hxeq
        exact hf x hx
      rw [evalClause_cons, hl_false, Bool.false_or] at hcl
      exact ih hcl
    · have hls_false : evalClause σ ls = false := by
        unfold evalClause
        rw [List.any_eq_false]
        intro y hy
        have hy' := List.all_eq_true.mp hall y hy
        rcases List.any_eq_true.mp hy' with ⟨x, hx, hbeq⟩
        have hxeq : x = y := by simpa using hbeq
        subst hxeq
        simp [hf x hx]
      rw [evalClause_cons, hls_false, Bool.or_false] at hcl
      exact hcl
    · trivial

/-- Replay a single LRAT hint sequence starting from `falsified`. -/
def runHints (getClause : Nat → Option (List Lit)) (falsified : List Lit) : List Nat → Bool
  | [] => false
  | h :: hs =>
    match getClause h with
    | none => false
    | some cl =>
      match scanClause falsified cl with
      | .conflict => true
      | .unit u =>
        if u == 0 then false
        else runHints getClause ((-u) :: falsified) hs
      | .nonUnit => false

theorem runHints_sound {σ : Nat → Bool} {getClause : Nat → Option (List Lit)}
    (hdb : ∀ idx cl, getClause idx = some cl → evalClause σ cl = true)
    {falsified : List Lit} (hf : ∀ x ∈ falsified, evalLit σ x = false)
    {hints : List Nat} (hok : runHints getClause falsified hints = true) :
    False := by
  induction hints generalizing falsified with
  | nil => simp [runHints] at hok
  | cons h hs ih =>
    simp only [runHints] at hok
    cases hget : getClause h with
    | none => rw [hget] at hok; cases hok
    | some cl =>
      rw [hget] at hok
      dsimp only at hok
      have hcl : evalClause σ cl = true := hdb h cl hget
      have hscan := scanClause_sound hf hcl
      cases hres : scanClause falsified cl with
      | conflict =>
        rw [hres] at hscan
        exact hscan
      | unit u =>
        rw [hres] at hscan
        rw [hres] at hok
        dsimp only at hok
        by_cases hu0 : (u == 0) = true
        · rw [ite_eq_left hu0] at hok; cases hok
        · rw [ite_eq_right hu0] at hok
          have hne0 : u ≠ 0 := by
            intro heq
            simp [heq] at hu0
          have hneg : evalLit σ (-u) = false := by
            rw [evalLit_neg hne0, hscan]
            rfl
          apply ih (falsified := (-u) :: falsified)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hneg
            · exact hf x hx'
          · exact hok
      | nonUnit =>
        rw [hres] at hok
        cases hok

/-- Check one LRAT derivation step `(C, hints)` against `getClause`. -/
def checkLRATStep (getClause : Nat → Option (List Lit)) (C : List Lit) (hints : List Nat) : Bool :=
  runHints getClause C hints

theorem checkLRATStep_sound {σ : Nat → Bool} {getClause : Nat → Option (List Lit)}
    (hdb : ∀ idx cl, getClause idx = some cl → evalClause σ cl = true)
    {C : List Lit} {hints : List Nat} (hok : checkLRATStep getClause C hints = true) :
    evalClause σ C = true := by
  cases hC : evalClause σ C with
  | true => rfl
  | false =>
    exfalso
    exact runHints_sound hdb (fun x hx => evalLit_false_of_evalClause_false hC hx) hok

/-- Replay a sequence of LRAT derivation steps, indexing initial clauses `0..initSize-1`
    in `initTree` and derived clauses `initSize + stepIdx` in `derived`. -/
def checkLRATLoop (initTree : BinTree (List Lit)) (initSize depth : Nat) :
    Nat → Trie (List Lit) → Bool → List (List Lit × List Nat) → Bool
  | _, _, hasEmpty, [] => hasEmpty
  | stepIdx, derived, hasEmpty, (C, hints) :: rest =>
    let getClause : Nat → Option (List Lit) := fun idx =>
      if idx < initSize then initTree.get? idx
      else derived.get? depth (idx - initSize)
    if checkLRATStep getClause C hints then
      checkLRATLoop initTree initSize depth (stepIdx + 1)
        (Trie.set depth stepIdx C derived) (hasEmpty || C.isEmpty) rest
    else
      false

theorem checkLRATLoop_sound {σ : Nat → Bool} {initTree : BinTree (List Lit)}
    {initSize depth : Nat} (hinit : initTree.All (fun cl => evalClause σ cl = true))
    {stepIdx : Nat} {derived : Trie (List Lit)}
    (hder : derived.All (fun cl => evalClause σ cl = true))
    {hasEmpty : Bool} (hempty : hasEmpty = true → False)
    {steps : List (List Lit × List Nat)}
    (hok : checkLRATLoop initTree initSize depth stepIdx derived hasEmpty steps = true) :
    False := by
  induction steps generalizing stepIdx derived hasEmpty with
  | nil =>
    simp only [checkLRATLoop] at hok
    exact hempty hok
  | cons step rest ih =>
    rcases step with ⟨C, hints⟩
    simp only [checkLRATLoop] at hok
    split_ifs at hok with hstep
    · have hdb : ∀ idx cl,
          (if idx < initSize then initTree.get? idx else derived.get? depth (idx - initSize)) = some cl →
          evalClause σ cl = true := by
        intro idx cl hget
        split_ifs at hget
        · exact BinTree.get?_all hinit hget
        · exact Trie.get?_all hder hget
      have hC : evalClause σ C = true := checkLRATStep_sound hdb hstep
      have hder' : (Trie.set depth stepIdx C derived).All (fun cl => evalClause σ cl = true) :=
        Trie.set_all hder hC
      have hempty' : (hasEmpty || C.isEmpty) = true → False := by
        intro h
        rcases Bool.or_eq_true_iff.mp h with h1 | h2
        · exact hempty h1
        · have hnil : C = [] := List.isEmpty_iff.mp h2
          subst hnil
          simp at hC
      exact ih hder' hempty' hok

/-- Verify an LRAT refutation from `initClauses`. -/
def checkLRATProof (initClauses : List (List Lit)) (steps : List (List Lit × List Nat))
    (depth : Nat := 16) : Bool :=
  initClauses.any List.isEmpty ||
    checkLRATLoop (buildTree initClauses) initClauses.length depth 0 .empty false steps

theorem checkLRATProof_sound {σ : Nat → Bool} {initClauses : List (List Lit)}
    {steps : List (List Lit × List Nat)} {depth : Nat}
    (hsat : Satisfies σ initClauses)
    (hok : checkLRATProof initClauses steps depth = true) :
    False := by
  unfold checkLRATProof at hok
  rcases Bool.or_eq_true_iff.mp hok with hnil | hloop
  · rcases List.any_eq_true.mp hnil with ⟨c, hc, hempty⟩
    have hc_nil : c = [] := List.isEmpty_iff.mp hempty
    have htrue := hsat c hc
    subst hc_nil
    simp at htrue
  · have hinit : (buildTree initClauses).All (fun cl => evalClause σ cl = true) :=
      buildTree_all (fun c hc => hsat c hc)
    exact checkLRATLoop_sound hinit (by trivial) (fun h => by cases h) hloop

end LRATChecker

section ThreshTreeModel

/-- Board cell `(i, j)`. -/
abbrev Cell := Nat × Nat

/-- Inductive unary threshold merge tree matching `exact_model.py`'s `thresholds`. -/
inductive ThreshTree where
  | leaf (cellIdx : Nat) (varId : Nat)
  | merge (left right : ThreshTree) (outVars : List Nat)
  deriving Repr

/-- Number of selected short cells under a subtree. -/
def ThreshTree.evalWeight (T : Finset Cell) (allowed : Array Cell) : ThreshTree → Nat
  | .leaf idx _ => if allowed.getD idx (0, 0) ∈ T then 1 else 0
  | .merge l r _ => l.evalWeight T allowed + r.evalWeight T allowed

/-- Number of leaves in a subtree. -/
def ThreshTree.numLeaves : ThreshTree → Nat
  | .leaf _ _ => 1
  | .merge l r _ => l.numLeaves + r.numLeaves

/-- Output threshold variable list of a node (`[varId]` for a leaf, `outVars` for a merge). -/
def ThreshTree.outVars : ThreshTree → List Nat
  | .leaf _ v => [v]
  | .merge _ _ vs => vs

/-- Navigate to a subtree by left/right path (`false` = left, `true` = right). -/
def ThreshTree.getSubtree : ThreshTree → List Bool → Option ThreshTree
  | t, [] => some t
  | .leaf _ _, _ :: _ => none
  | .merge l _ _, false :: rest => l.getSubtree rest
  | .merge _ r _, true :: rest => r.getSubtree rest

/-- Leaf cell indices appearing in `t`. -/
def ThreshTree.leafIndices : ThreshTree → List Nat
  | .leaf idx _ => [idx]
  | .merge l r _ => l.leafIndices ++ r.leafIndices

/-- Cells corresponding to the leaves of `t`. -/
def ThreshTree.leafCells (allowed : Array Cell) (t : ThreshTree) : List Cell :=
  t.leafIndices.map fun idx => allowed.getD idx (0, 0)

/-- All internal merge-node output variables in `t`. -/
def ThreshTree.mergeVars : ThreshTree → List Nat
  | .leaf _ _ => []
  | .merge l r vs => vs ++ l.mergeVars ++ r.mergeVars

/-- Structural check: every leaf uses `(cellIdx, cellIdx + 1)` with `cellIdx < numAllowed`,
    and every merge node uses variables strictly greater than `numAllowed`. -/
def ThreshTree.checkStructure (numAllowed : Nat) : ThreshTree → Bool
  | .leaf cellIdx varId => (cellIdx < numAllowed) && (varId == cellIdx + 1)
  | .merge l r vs =>
    vs.all (· > numAllowed) && l.checkStructure numAllowed && r.checkStructure numAllowed

theorem ThreshTree.checkStructure_subtree {numAllowed : Nat} {t node : ThreshTree}
    {path : List Bool} (ht : t.checkStructure numAllowed = true)
    (hsub : t.getSubtree path = some node) :
    node.checkStructure numAllowed = true := by
  induction path generalizing t with
  | nil =>
    simp [ThreshTree.getSubtree] at hsub
    subst hsub
    exact ht
  | cons b rest ih =>
    cases t with
    | leaf _ _ => simp [ThreshTree.getSubtree] at hsub
    | merge l r vs =>
      simp only [ThreshTree.checkStructure, Bool.and_eq_true] at ht
      cases b with
      | false =>
        simp only [ThreshTree.getSubtree] at hsub
        exact ih ht.1.2 hsub
      | true =>
        simp only [ThreshTree.getSubtree] at hsub
        exact ih ht.2 hsub

theorem ThreshTree.evalWeight_le_numLeaves (T : Finset Cell) (allowed : Array Cell)
    (t : ThreshTree) : t.evalWeight T allowed ≤ t.numLeaves := by
  induction t with
  | leaf idx _ =>
    simp only [ThreshTree.evalWeight, ThreshTree.numLeaves]
    split_ifs <;> omega
  | merge l r _ ihl ihr =>
    simp only [ThreshTree.evalWeight, ThreshTree.numLeaves]
    omega

theorem ThreshTree.leafCells_merge (allowed : Array Cell) (l r : ThreshTree) (vs : List Nat) :
    (ThreshTree.merge l r vs).leafCells allowed = l.leafCells allowed ++ r.leafCells allowed := by
  simp [ThreshTree.leafCells, ThreshTree.leafIndices, List.map_append]

theorem ThreshTree.card_le_evalWeight {T : Finset Cell} {allowed : Array Cell}
    (t : ThreshTree) (S : Finset Cell) (hST : S ⊆ T)
    (hcov : ∀ p ∈ S, p ∈ t.leafCells allowed) :
    S.card ≤ t.evalWeight T allowed := by
  induction t generalizing S with
  | leaf idx _ =>
    simp only [ThreshTree.leafCells, ThreshTree.leafIndices, List.map_cons, List.map_nil,
      List.mem_singleton] at hcov
    simp only [ThreshTree.evalWeight]
    by_cases hne : S = ∅
    · subst hne; simp
    · obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hp_eq : p = allowed.getD idx (0, 0) := hcov p hp
      have hinT : allowed.getD idx (0, 0) ∈ T := hp_eq ▸ hST hp
      rw [ite_eq_left hinT]
      have hsub : S ⊆ {allowed.getD idx (0, 0)} := by
        intro q hq
        simp [hcov q hq]
      exact (Finset.card_le_card hsub).trans (by simp)
  | merge l r vs ihl ihr =>
    classical
    let S₁ := S.filter (fun p => p ∈ l.leafCells allowed)
    let S₂ := S.filter (fun p => ¬ (p ∈ l.leafCells allowed))
    have hsplit : S₁.card + S₂.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p ∈ l.leafCells allowed)
    have h1 : S₁.card ≤ l.evalWeight T allowed := by
      apply ihl S₁ (Finset.Subset.trans (Finset.filter_subset _ _) hST)
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    have h2 : S₂.card ≤ r.evalWeight T allowed := by
      apply ihr S₂ (Finset.Subset.trans (Finset.filter_subset _ _) hST)
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpnotL := (Finset.mem_filter.mp hp).2
      have hpin := hcov p hpS
      rw [ThreshTree.leafCells_merge, List.mem_append] at hpin
      rcases hpin with hinL | hinR
      · exact False.elim (hpnotL hinL)
      · exact hinR
    simp only [ThreshTree.evalWeight]
    omega

def checkCoversShortGo (k : Nat) (leafTrie : Trie Bool) : Nat → List Cell → Bool
  | _, [] => true
  | idx, p :: rest =>
    (if p.1 + p.2 + 1 ≤ k then (leafTrie.get? 16 idx == some true) else true) &&
    checkCoversShortGo k leafTrie (idx + 1) rest

def checkCoversShortGoSlow (k : Nat) (leaves : List Nat) : Nat → List Cell → Bool
  | _, [] => true
  | idx, p :: rest =>
    (if p.1 + p.2 + 1 ≤ k then leaves.contains idx else true) &&
    checkCoversShortGoSlow k leaves (idx + 1) rest

/-- Check that every short allowed cell (`p.1 + p.2 + 1 ≤ k`) appears in `t.leafIndices`. -/
def checkCoversShort (k : Nat) (allowed : Array Cell) (t : ThreshTree) : Bool :=
  let leaves := t.leafIndices
  if allowed.size < 65536 && leaves.all (· < 65536) then
    let leafTrie : Trie Bool := leaves.foldl (fun (tr : Trie Bool) i => Trie.set 16 i true tr) Trie.empty
    checkCoversShortGo k leafTrie 0 allowed.toList
  else
    checkCoversShortGoSlow k leaves 0 allowed.toList

private theorem foldl_trie_set_sound {depth bound : Nat} (hb : bound ≤ 2 ^ depth)
    {xs : List Nat} (hxs : ∀ x ∈ xs, x < bound)
    {t : Trie Bool} (hwf : t.WF depth)
    {S : Nat → Prop} (hS : ∀ k < bound, t.get? depth k = some true → S k)
    {idx : Nat} (hidx : idx < bound)
    (hget : (xs.foldl (fun (tr : Trie Bool) x => tr.set depth x true) t).get? depth idx = some true) :
    idx ∈ xs ∨ S idx := by
  induction xs generalizing t S with
  | nil => exact Or.inr (hS idx hidx hget)
  | cons x xs ih =>
    simp only [List.foldl_cons] at hget
    have hx : x < bound := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y < bound := fun y hy => hxs y (by simp [hy])
    have hS' : ∀ k < bound, (t.set depth x true).get? depth k = some true → k = x ∨ S k := by
      intro k hk htk
      by_cases hkx : k = x
      · exact Or.inl hkx
      · rw [Trie.get?_set_ne hwf (Nat.lt_of_lt_of_le hx hb) (Nat.lt_of_lt_of_le hk hb) (Ne.symm hkx)] at htk
        exact Or.inr (hS k hk htk)
    rcases ih hxs' (Trie.WF_set hwf) hS' hget with hmem | hor
    · exact Or.inl (List.mem_cons_of_mem x hmem)
    · rcases hor with rfl | hSidx
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hSidx

private theorem checkCoversShortGoSlow_sound {k : Nat} {leaves : List Nat}
    {base : Nat} {xs : List Cell}
    (hok : checkCoversShortGoSlow k leaves base xs = true)
    {j : Nat} (hj : j < xs.length) (hshort : xs[j].1 + xs[j].2 + 1 ≤ k) :
    base + j ∈ leaves := by
  induction xs generalizing base j with
  | nil => simp at hj
  | cons p rest ih =>
    simp only [checkCoversShortGoSlow, Bool.and_eq_true] at hok
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hshort
      have h1 := hok.1
      rw [ite_eq_left hshort] at h1
      simpa using h1
    | succ j' =>
      simp only [List.getElem_cons_succ] at hshort
      have h2 := ih hok.2 (by simp at hj; omega) hshort
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h2

theorem checkCoversShort_sound {k : Nat} {allowed : Array Cell} {t : ThreshTree}
    (hok : checkCoversShort k allowed t = true)
    {idx : Nat} (hidx : idx < allowed.size)
    (hshort : (allowed.getD idx (0, 0)).1 + (allowed.getD idx (0, 0)).2 + 1 ≤ k) :
    idx ∈ t.leafIndices := by
  have hget : allowed.getD idx (0, 0) = allowed.toList[idx] := by
    simp [Array.getD, hidx]
  rw [hget] at hshort
  unfold checkCoversShort at hok
  dsimp only at hok
  split_ifs at hok with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
    have hleaf : ∀ i, i < allowed.size →
        (t.leafIndices.foldl (fun (tr : Trie Bool) x => tr.set 16 x true) Trie.empty).get? 16 i = some true →
        i ∈ t.leafIndices := by
      intro i hi hgi
      have hlt : i < 65536 := Nat.lt_trans hi hcond.1
      have hmem := foldl_trie_set_sound (depth := 16) (bound := 65536) (by decide)
        (fun x hx => hcond.2 x hx) (Trie.WF_empty 16)
        (S := fun _ => False) (fun _ _ h => by simp [Trie.get?] at h) hlt hgi
      rcases hmem with h1 | h2
      · exact h1
      · exact False.elim h2
    clear hcond
    suffices ∀ (xs : List Cell) (base : Nat),
        checkCoversShortGo k (t.leafIndices.foldl (fun (tr : Trie Bool) x => tr.set 16 x true) Trie.empty) base xs = true →
        ∀ (j : Nat) (hj : j < xs.length), base + j < allowed.size → xs[j].1 + xs[j].2 + 1 ≤ k →
        base + j ∈ t.leafIndices by
      simpa using this allowed.toList 0 hok idx (by simpa using hidx) (by simpa using hidx) hshort
    intro xs
    induction xs with
    | nil =>
      intro base hgo j hj
      simp at hj
    | cons p rest ih =>
      intro base hgo j hj hbound hs
      simp only [checkCoversShortGo, Bool.and_eq_true] at hgo
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hs
        have h1 := hgo.1
        rw [ite_eq_left hs] at h1
        simp only [beq_iff_eq] at h1
        exact hleaf (base + 0) hbound h1
      | succ j' =>
        simp only [List.getElem_cons_succ] at hs
        have h2 := ih (base + 1) hgo.2 j' (by simp at hj; omega) (by omega) hs
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h2
  · have := checkCoversShortGoSlow_sound hok (by simpa using hidx) hshort
    simpa using this

theorem short_card_le_evalWeight {k : Nat} {allowed : Array Cell} {t : ThreshTree}
    (hcov : checkCoversShort k allowed t = true)
    {T : Finset Cell} (hT : ∀ p ∈ T, p ∈ allowed.toList) :
    (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).card ≤ t.evalWeight T allowed := by
  apply ThreshTree.card_le_evalWeight t _ (Finset.filter_subset _ _)
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hp_mem : p ∈ allowed.toList := hT p hp'.1
  rcases List.getElem_of_mem hp_mem with ⟨idx, hidx, rfl⟩
  have hidx_size : idx < allowed.size := by simpa using hidx
  have hget : allowed.getD idx (0, 0) = allowed.toList[idx] := by
    simp [Array.getD, hidx_size]
  have hshort : (allowed.getD idx (0, 0)).1 + (allowed.getD idx (0, 0)).2 + 1 ≤ k := by
    simpa [hget] using hp'.2
  have hleaf : idx ∈ t.leafIndices := checkCoversShort_sound hcov hidx_size hshort
  simp only [ThreshTree.leafCells, List.mem_map]
  exact ⟨idx, hleaf, hget⟩

/-- Evaluate an internal threshold variable `v` by searching `ThreshTree`. -/
def evalTreeVar (T : Finset Cell) (allowed : Array Cell) (v : Nat) : ThreshTree → Option Bool
  | .leaf _ _ => none
  | .merge l r vs =>
    match vs.findIdx? (· == v) with
    | some idx => some (decide (idx + 1 ≤ l.evalWeight T allowed + r.evalWeight T allowed))
    | none =>
      match evalTreeVar T allowed v l with
      | some b => some b
      | none => evalTreeVar T allowed v r

private theorem evalTreeVar_none_of_not_mem (T : Finset Cell) (allowed : Array Cell)
    {v : Nat} {t : ThreshTree} (hnot : v ∉ t.mergeVars) :
    evalTreeVar T allowed v t = none := by
  induction t with
  | leaf _ _ => rfl
  | merge l r vs ihl ihr =>
    simp only [ThreshTree.mergeVars, List.mem_append, not_or] at hnot
    have hnot_vs : v ∉ vs := hnot.1.1
    have hnot_l : v ∉ l.mergeVars := hnot.1.2
    have hnot_r : v ∉ r.mergeVars := hnot.2
    have hfind : vs.findIdx? (· == v) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro x hx
      rw [beq_eq_false_iff_ne]
      intro heq
      subst heq
      exact hnot_vs hx
    simp [evalTreeVar, hfind, ihl hnot_l, ihr hnot_r]

private theorem mergeVars_subtree {t node : ThreshTree} {path : List Bool}
    (hsub : t.getSubtree path = some node) :
    ∀ v ∈ node.mergeVars, v ∈ t.mergeVars := by
  induction path generalizing t with
  | nil =>
    simp [ThreshTree.getSubtree] at hsub
    subst hsub
    exact fun _ h => h
  | cons b rest ih =>
    cases t with
    | leaf _ _ => simp [ThreshTree.getSubtree] at hsub
    | merge l r vs =>
      cases b with
      | false =>
        simp only [ThreshTree.getSubtree] at hsub
        intro v hv
        simp only [ThreshTree.mergeVars, List.mem_append]
        exact Or.inl (Or.inr (ih hsub v hv))
      | true =>
        simp only [ThreshTree.getSubtree] at hsub
        intro v hv
        simp only [ThreshTree.mergeVars, List.mem_append]
        exact Or.inr (ih hsub v hv)

private theorem findIdx?_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hnodup : xs.Nodup) {i : Nat} (hi : i < xs.length) :
    xs.findIdx? (· == xs[i]) = some i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    cases i with
    | zero =>
      simp [List.findIdx?_cons]
    | succ i' =>
      have hi' : i' < xs.length := by simp at hi; omega
      have hne : x ≠ xs[i'] := fun heq => hnodup.1 (heq ▸ List.getElem_mem hi')
      have hbeq : (x == xs[i']) = false := beq_false_of_ne hne
      simp only [List.getElem_cons_succ, List.findIdx?_cons, hbeq]
      rw [ih hnodup.2 hi']
      rfl

private theorem evalTreeVar_subtree (T : Finset Cell) (allowed : Array Cell)
    {t node : ThreshTree} {path : List Bool}
    (hnodup : t.mergeVars.Nodup)
    (hsub : t.getSubtree path = some node)
    {v : Nat} (hv : v ∈ node.mergeVars) :
    evalTreeVar T allowed v t = evalTreeVar T allowed v node := by
  induction path generalizing t with
  | nil =>
    simp [ThreshTree.getSubtree] at hsub
    subst hsub
    rfl
  | cons b rest ih =>
    cases t with
    | leaf _ _ => simp [ThreshTree.getSubtree] at hsub
    | merge l r vs =>
      simp only [ThreshTree.mergeVars] at hnodup
      have hdisj_vs_lr := List.disjoint_of_nodup_append hnodup
      have hnodup_vsl : (vs ++ l.mergeVars).Nodup := List.Nodup.of_append_left hnodup
      have hnodup_l : l.mergeVars.Nodup := List.Nodup.of_append_right hnodup_vsl
      have hnodup_r : r.mergeVars.Nodup := List.Nodup.of_append_right hnodup
      have hdisj_vs_l := List.disjoint_of_nodup_append hnodup_vsl
      cases b with
      | false =>
        simp only [ThreshTree.getSubtree] at hsub
        have hv_l : v ∈ l.mergeVars := mergeVars_subtree hsub v hv
        have hv_not_vs : v ∉ vs := fun h => hdisj_vs_l h hv_l
        have hfind : vs.findIdx? (· == v) = none := by
          rw [List.findIdx?_eq_none_iff]
          intro x hx
          rw [beq_eq_false_iff_ne]
          intro heq
          subst heq
          exact hv_not_vs hx
        have hrec := ih hnodup_l hsub
        simp only [evalTreeVar, hfind]
        have hv_not_r : v ∉ r.mergeVars := fun h => hdisj_vs_lr (by simp [hv_l]) h
        have hr_none : evalTreeVar T allowed v r = none := evalTreeVar_none_of_not_mem T allowed hv_not_r
        rw [hrec]
        cases evalTreeVar T allowed v node <;> simp [hr_none]
      | true =>
        simp only [ThreshTree.getSubtree] at hsub
        have hv_r : v ∈ r.mergeVars := mergeVars_subtree hsub v hv
        have hv_not_vsl : v ∉ vs ++ l.mergeVars := fun h => hdisj_vs_lr h hv_r
        have hv_not_vs : v ∉ vs := fun h => hv_not_vsl (by simp [h])
        have hv_not_l : v ∉ l.mergeVars := fun h => hv_not_vsl (by simp [h])
        have hfind : vs.findIdx? (· == v) = none := by
          rw [List.findIdx?_eq_none_iff]
          intro x hx
          rw [beq_eq_false_iff_ne]
          intro heq
          subst heq
          exact hv_not_vs hx
        have hl_none : evalTreeVar T allowed v l = none := evalTreeVar_none_of_not_mem T allowed hv_not_l
        simp only [evalTreeVar, hfind, hl_none]
        exact ih hnodup_r hsub

/-- Canonical Boolean valuation `σ_T : Nat → Bool` determined by `T : Finset Cell`,
    mapping cell variable `idx + 1` to `decide (allowed[idx] ∈ T)` and internal merge node
    variable `outVars[i]` to `decide (i + 1 ≤ node.evalWeight T allowed)`. -/
noncomputable def canonicalVal (T : Finset Cell) (allowed : Array Cell) (tree : ThreshTree)
    (v : Nat) : Bool :=
  if 1 ≤ v ∧ v ≤ allowed.size then
    decide (allowed.getD (v - 1) (0, 0) ∈ T)
  else
    (evalTreeVar T allowed v tree).getD false

theorem canonicalVal_cell (T : Finset Cell) (allowed : Array Cell) (tree : ThreshTree)
    {idx : Nat} (hidx : idx < allowed.size) :
    canonicalVal T allowed tree (idx + 1) = decide (allowed.getD idx (0, 0) ∈ T) := by
  unfold canonicalVal
  have h : 1 ≤ idx + 1 ∧ idx + 1 ≤ allowed.size := by omega
  simp [h]

theorem canonicalVal_subtree {T : Finset Cell} {allowed : Array Cell} {tree node : ThreshTree}
    {path : List Bool}
    (hstruct : tree.checkStructure allowed.size = true)
    (hnodup : tree.mergeVars.Nodup)
    (hsub : tree.getSubtree path = some node)
    {i : Nat} (hi : i < node.outVars.length) :
    canonicalVal T allowed tree (node.outVars[i]) = decide (i + 1 ≤ node.evalWeight T allowed) := by
  have hnode_struct := ThreshTree.checkStructure_subtree hstruct hsub
  cases node with
  | leaf cellIdx varId =>
    simp only [ThreshTree.outVars, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [ThreshTree.outVars, List.getElem_cons_zero, ThreshTree.evalWeight]
    simp only [ThreshTree.checkStructure, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnode_struct
    rw [hnode_struct.2, canonicalVal_cell T allowed tree hnode_struct.1]
    by_cases hmem : allowed.getD cellIdx (0, 0) ∈ T
    · simp only [hmem, ↓reduceIte]; decide
    · simp only [hmem, ↓reduceIte]; decide
  | merge l r vs =>
    simp only [ThreshTree.outVars] at hi ⊢
    simp only [ThreshTree.checkStructure, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hnode_struct
    have hv_gt : vs[i] > allowed.size := hnode_struct.1.1 vs[i] (List.getElem_mem hi)
    have hnot_cell : ¬ (1 ≤ vs[i] ∧ vs[i] ≤ allowed.size) := by omega
    unfold canonicalVal
    rw [ite_eq_right hnot_cell]
    have hv_mem : vs[i] ∈ (ThreshTree.merge l r vs).mergeVars := by
      simp [ThreshTree.mergeVars, List.getElem_mem hi]
    have heq := evalTreeVar_subtree T allowed hnodup hsub hv_mem
    rw [heq]
    have hnodup_node : (ThreshTree.merge l r vs).mergeVars.Nodup := by
      clear heq hnot_cell hv_gt hnode_struct hv_mem hi hstruct
      induction path generalizing tree with
      | nil =>
        simp [ThreshTree.getSubtree] at hsub
        subst hsub
        exact hnodup
      | cons b rest ih =>
        cases tree with
        | leaf _ _ => simp [ThreshTree.getSubtree] at hsub
        | merge l' r' vs' =>
          simp only [ThreshTree.mergeVars] at hnodup
          have hnodup_l' := List.Nodup.of_append_right (List.Nodup.of_append_left hnodup)
          have hnodup_r' := List.Nodup.of_append_right hnodup
          cases b with
          | false => exact ih hnodup_l' hsub
          | true => exact ih hnodup_r' hsub
    have hnodup_vs : vs.Nodup :=
      List.Nodup.of_append_left (List.Nodup.of_append_left hnodup_node)
    have hfind : vs.findIdx? (· == vs[i]) = some i := findIdx?_getElem_of_nodup hnodup_vs hi
    simp [evalTreeVar, hfind, ThreshTree.evalWeight, Option.getD]
    rfl

end ThreshTreeModel

section ActiveClauseProofs

/-- Certificate explaining why an active CNF clause is valid for every qualifying `T`. -/
inductive ClauseProof where
  | rect (cIdx sIdx : Nat)
  | conflictRect (cIdx sIdx idx₁ idx₂ : Nat)
  | conflictExt (idx₁ idx₂ : Nat)
  | mergePos (path : List Bool) (i j : Nat)
  | mergeNeg (path : List Bool) (i j : Nat)
  | topUnit
  deriving Repr

/-- Fast linear scan verifying that every allowed cell in rectangle `(c, s)` has its positive
    variable `(idx + 1)` inside `cl`. -/
def checkRectAux (c s : List Nat) (cl : List Lit) : Nat → List Cell → Bool
  | _, [] => true
  | idx, p :: rest =>
    (if c.contains p.1 && s.contains p.2 then cl.contains (Int.ofNat (idx + 1)) else true) &&
    checkRectAux c s cl (idx + 1) rest

theorem checkRectAux_sound {c s : List Nat} {cl : List Lit} {base : Nat} {xs : List Cell}
    (hok : checkRectAux c s cl base xs = true)
    {j : Nat} (hj : j < xs.length) (hc : xs[j].1 ∈ c) (hs : xs[j].2 ∈ s) :
    Int.ofNat (base + j + 1) ∈ cl := by
  induction xs generalizing base j with
  | nil => simp at hj
  | cons p rest ih =>
    simp only [checkRectAux, Bool.and_eq_true] at hok
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hc hs
      have h1 := hok.1
      have hcond : c.contains p.1 = true ∧ s.contains p.2 = true := by
        simpa using And.intro hc hs
      rw [ite_eq_left hcond] at h1
      simpa using h1
    | succ j' =>
      simp only [List.getElem_cons_succ] at hc hs
      have h2 := ih hok.2 (by simp at hj; omega) hc hs
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h2

/-- Check that active clause `cl` is justified by certificate `pf`. -/
def checkClauseProof (target : Nat)
    (cliquesTree selectorsTree : BinTree (List Nat))
    (allowedList : List Cell)
    (allowedTree : BinTree Cell)
    (tree : ThreshTree)
    (conflictPred : Cell → Cell → Bool)
    (cl : List Lit) : ClauseProof → Bool
  | .rect cIdx sIdx =>
    match cliquesTree.get? cIdx, selectorsTree.get? sIdx with
    | some c, some s => checkRectAux c s cl 0 allowedList
    | _, _ => false
  | .conflictRect cIdx sIdx idx₁ idx₂ =>
    if idx₁ == idx₂ then false
    else
      match cliquesTree.get? cIdx, selectorsTree.get? sIdx,
            allowedTree.get? idx₁, allowedTree.get? idx₂ with
      | some c, some s, some p₁, some p₂ =>
        c.contains p₁.1 && s.contains p₁.2 &&
        c.contains p₂.1 && s.contains p₂.2 &&
        cl.contains (-(Int.ofNat (idx₁ + 1))) &&
        cl.contains (-(Int.ofNat (idx₂ + 1)))
      | _, _, _, _ => false
  | .conflictExt idx₁ idx₂ =>
    if idx₁ == idx₂ then false
    else
      match allowedTree.get? idx₁, allowedTree.get? idx₂ with
      | some p₁, some p₂ =>
        conflictPred p₁ p₂ &&
        cl.contains (-(Int.ofNat (idx₁ + 1))) &&
        cl.contains (-(Int.ofNat (idx₂ + 1)))
      | _, _ => false
  | .mergePos path i j =>
    match tree.getSubtree path with
    | some (.merge l r outVars) =>
      let lVars := l.outVars
      let rVars := r.outVars
      let okL := if h : 0 < i then
          if hi : i ≤ lVars.length then cl.contains (-(Int.ofNat lVars[i - 1])) else false
        else true
      let okR := if h : 0 < j then
          if hj : j ≤ rVars.length then cl.contains (-(Int.ofNat rVars[j - 1])) else false
        else true
      let okOut := if hsum : 0 < i + j ∧ i + j ≤ outVars.length then
          cl.contains (Int.ofNat outVars[i + j - 1])
        else false
      okL && okR && okOut
    | _ => false
  | .mergeNeg path i j =>
    match tree.getSubtree path with
    | some (.merge l r outVars) =>
      let lVars := l.outVars
      let rVars := r.outVars
      let okL := if hi : i < lVars.length then cl.contains (Int.ofNat lVars[i])
        else (i == lVars.length) && (l.numLeaves ≤ i)
      let okR := if hj : j < rVars.length then cl.contains (Int.ofNat rVars[j])
        else (j == rVars.length) && (r.numLeaves ≤ j)
      let okOut := if hsum : i + j < outVars.length then
          cl.contains (-(Int.ofNat outVars[i + j]))
        else false
      okL && okR && okOut
    | _ => false
  | .topUnit =>
    if ht0 : target == 0 then false
    else
      let out := tree.outVars
      if h : target ≤ out.length then
        cl.contains (Int.ofNat (out[target - 1]'(by simp at ht0; omega)))
      else
        tree.numLeaves < target

private theorem getSubtree_left {t : ThreshTree} {path : List Bool} {l r : ThreshTree}
    {vs : List Nat} (hsub : t.getSubtree path = some (.merge l r vs)) :
    t.getSubtree (path ++ [false]) = some l := by
  induction path generalizing t with
  | nil =>
    simp [ThreshTree.getSubtree] at hsub
    subst hsub
    simp [ThreshTree.getSubtree]
  | cons b rest ih =>
    cases t with
    | leaf _ _ => simp [ThreshTree.getSubtree] at hsub
    | merge l' r' _ =>
      cases b <;> simp only [ThreshTree.getSubtree] at hsub ⊢
      · exact ih hsub
      · exact ih hsub

private theorem getSubtree_right {t : ThreshTree} {path : List Bool} {l r : ThreshTree}
    {vs : List Nat} (hsub : t.getSubtree path = some (.merge l r vs)) :
    t.getSubtree (path ++ [true]) = some r := by
  induction path generalizing t with
  | nil =>
    simp [ThreshTree.getSubtree] at hsub
    subst hsub
    simp [ThreshTree.getSubtree]
  | cons b rest ih =>
    cases t with
    | leaf _ _ => simp [ThreshTree.getSubtree] at hsub
    | merge l' r' _ =>
      cases b <;> simp only [ThreshTree.getSubtree] at hsub ⊢
      · exact ih hsub
      · exact ih hsub

private theorem not_neg_ofNat_gt_zero (n : Nat) : ¬ (-(Int.ofNat n) > 0) :=
  Int.not_lt.mpr (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n))

private theorem ofNat_pos_of_gt {n : Nat} (hn : 0 < n) : Int.ofNat n > 0 :=
  Int.ofNat_lt.mpr hn

private theorem canonicalVal_merge_outVar {T : Finset Cell} {allowed : Array Cell}
    {tree l r : ThreshTree} {outVars : List Nat} {path : List Bool}
    (hstruct : tree.checkStructure allowed.size = true)
    (hmvars : tree.mergeVars.Nodup)
    (hsub : tree.getSubtree path = some (.merge l r outVars))
    {k : Nat} (hk : k < outVars.length) :
    canonicalVal T allowed tree outVars[k] =
      decide (k + 1 ≤ l.evalWeight T allowed + r.evalWeight T allowed) :=
  canonicalVal_subtree hstruct hmvars hsub (i := k) (by simpa [ThreshTree.outVars] using hk)

private theorem outVars_pos_of_checkStructure {numAllowed : Nat} {t : ThreshTree}
    (hs : t.checkStructure numAllowed = true) : ∀ v ∈ t.outVars, 0 < v := by
  cases t with
  | leaf idx vid =>
    simp only [ThreshTree.checkStructure, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    intro v hv
    simp only [ThreshTree.outVars, List.mem_singleton] at hv
    omega
  | merge l r vs =>
    simp only [ThreshTree.checkStructure, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hs
    intro v hv
    have hgt := hs.1.1 v hv
    omega

private theorem getElem_ne_of_nodup {α : Type} {xs : List α} (hn : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    xs[i] ≠ xs[j] := by
  intro heq
  have hfin : (⟨i, hi⟩ : Fin xs.length) = ⟨j, hj⟩ :=
    (List.nodup_iff_injective_getElem.mp hn) heq
  exact hne (Fin.val_eq_of_eq hfin)

theorem checkClauseProof_sound
    {k target : Nat}
    {cliques selectors : Array (List Nat)}
    {allowed : Array Cell}
    {tree : ThreshTree}
    {conflictPred : Cell → Cell → Bool}
    (hallowed_nodup : allowed.toList.Nodup)
    (hstruct : tree.checkStructure allowed.size = true)
    (hmvars_nodup : tree.mergeVars.Nodup)
    (hcov : checkCoversShort k allowed tree = true)
    {T : Finset Cell}
    (hT_sub : ∀ p ∈ T, p ∈ allowed.toList)
    (hT_rect : ∀ (c : Nat) (hc : c < cliques.size) (s : Nat) (hs : s < selectors.size),
      (T.filter (fun p => p.1 ∈ cliques[c] ∧ p.2 ∈ selectors[s])).card = 1)
    (hT_conflict : ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁ ≠ p₂ → conflictPred p₁ p₂ = true → False)
    (hT_short : (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).card ≥ target)
    {cl : List Lit} {pf : ClauseProof}
    (hok : checkClauseProof target (buildTree cliques.toList) (buildTree selectors.toList)
      allowed.toList (buildTree allowed.toList) tree conflictPred cl pf = true) :
    evalClause (canonicalVal T allowed tree) cl = true := by
  let σ := canonicalVal T allowed tree
  change evalClause σ cl = true
  cases pf with
  | rect cIdx sIdx =>
    simp only [checkClauseProof] at hok
    cases hcget : (buildTree cliques.toList).get? cIdx with
    | none => rw [hcget] at hok; cases hok
    | some c =>
      cases hsget : (buildTree selectors.toList).get? sIdx with
      | none => rw [hcget, hsget] at hok; dsimp only at hok; cases hok
      | some s =>
        rw [hcget, hsget] at hok
        dsimp only at hok
        rw [buildTree_get?] at hcget hsget
        have hc_lt : cIdx < cliques.size := by
          have : cIdx < cliques.toList.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hcget
          simpa using this
        have hs_lt : sIdx < selectors.size := by
          have : sIdx < selectors.toList.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsget
          simpa using this
        have hc_eq : cliques[cIdx] = c := by
          have := hcget
          rw [List.getElem?_eq_getElem (by simpa using hc_lt)] at this
          cases this
          rfl
        have hs_eq : selectors[sIdx] = s := by
          have := hsget
          rw [List.getElem?_eq_getElem (by simpa using hs_lt)] at this
          cases this
          rfl
        have hcard := hT_rect cIdx hc_lt sIdx hs_lt
        rw [hc_eq, hs_eq] at hcard
        have hne : (T.filter (fun p => p.1 ∈ c ∧ p.2 ∈ s)).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨p, hp⟩ := hne
        rw [Finset.mem_filter] at hp
        have hp_mem : p ∈ allowed.toList := hT_sub p hp.1
        rcases List.getElem_of_mem hp_mem with ⟨idx, hidx, rfl⟩
        have hidx_size : idx < allowed.size := by simpa using hidx
        have hlit_mem : Int.ofNat (idx + 1) ∈ cl := by
          simpa using checkRectAux_sound hok hidx hp.2.1 hp.2.2
        apply evalClause_of_mem_true hlit_mem
        have hget : allowed.getD idx (0, 0) = allowed.toList[idx] := by
          simp [Array.getD, hidx_size]
        have hval : σ (idx + 1) = decide (allowed.getD idx (0, 0) ∈ T) :=
          canonicalVal_cell T allowed tree hidx_size
        simp only [evalLit]
        have hpos : Int.ofNat (idx + 1) > 0 := Int.ofNat_lt.mpr (Nat.succ_pos idx)
        have hnat : (Int.ofNat (idx + 1)).natAbs = idx + 1 := rfl
        rw [ite_eq_left hpos, hnat, hval, hget]
        exact decide_eq_true hp.1
  | conflictRect cIdx sIdx idx₁ idx₂ =>
    simp only [checkClauseProof] at hok
    by_cases hsame : (idx₁ == idx₂) = true
    · rw [ite_eq_left hsame] at hok; cases hok
    · rw [ite_eq_right hsame] at hok
      have hne_idx : idx₁ ≠ idx₂ := fun h => by simp [h] at hsame
      cases hcget : (buildTree cliques.toList).get? cIdx with
      | none => rw [hcget] at hok; simp at hok
      | some c =>
        cases hsget : (buildTree selectors.toList).get? sIdx with
        | none => rw [hcget, hsget] at hok; simp at hok
        | some s =>
          cases ha1 : (buildTree allowed.toList).get? idx₁ with
          | none => rw [hcget, hsget, ha1] at hok; simp at hok
          | some p₁ =>
            cases ha2 : (buildTree allowed.toList).get? idx₂ with
            | none => rw [hcget, hsget, ha1, ha2] at hok; simp at hok
            | some p₂ =>
              rw [hcget, hsget, ha1, ha2] at hok
              dsimp only at hok
              simp only [Bool.and_eq_true] at hok
              rcases hok with ⟨⟨⟨⟨⟨hc1_b, hs1_b⟩, hc2_b⟩, hs2_b⟩, hcl1_b⟩, hcl2_b⟩
              have hc1 : p₁.1 ∈ c := by simpa using hc1_b
              have hs1 : p₁.2 ∈ s := by simpa using hs1_b
              have hc2 : p₂.1 ∈ c := by simpa using hc2_b
              have hs2 : p₂.2 ∈ s := by simpa using hs2_b
              have hcl1 : -(Int.ofNat (idx₁ + 1)) ∈ cl := by simpa using hcl1_b
              have hcl2 : -(Int.ofNat (idx₂ + 1)) ∈ cl := by simpa using hcl2_b
              rw [buildTree_get?] at hcget hsget ha1 ha2
              have hc_lt : cIdx < cliques.size := by
                by_contra hge
                have hge' : cliques.toList.length ≤ cIdx := by simpa using hge
                simp [List.getElem?_eq_none hge'] at hcget
              have hs_lt : sIdx < selectors.size := by
                by_contra hge
                have hge' : selectors.toList.length ≤ sIdx := by simpa using hge
                simp [List.getElem?_eq_none hge'] at hsget
              have hi1_lt : idx₁ < allowed.size := by
                by_contra hge
                have hge' : allowed.toList.length ≤ idx₁ := by simpa using hge
                simp [List.getElem?_eq_none hge'] at ha1
              have hi2_lt : idx₂ < allowed.size := by
                by_contra hge
                have hge' : allowed.toList.length ≤ idx₂ := by simpa using hge
                simp [List.getElem?_eq_none hge'] at ha2
              have hc_eq : cliques[cIdx] = c := by
                have := hcget; rw [List.getElem?_eq_getElem (by simpa using hc_lt)] at this; cases this; rfl
              have hs_eq : selectors[sIdx] = s := by
                have := hsget; rw [List.getElem?_eq_getElem (by simpa using hs_lt)] at this; cases this; rfl
              have hp1_eq : allowed.getD idx₁ (0, 0) = p₁ := by
                have := ha1; rw [List.getElem?_eq_getElem (by simpa using hi1_lt)] at this
                cases this; simp [Array.getD, hi1_lt]
              have hp2_eq : allowed.getD idx₂ (0, 0) = p₂ := by
                have := ha2; rw [List.getElem?_eq_getElem (by simpa using hi2_lt)] at this
                cases this; simp [Array.getD, hi2_lt]
              have hp12_ne : p₁ ≠ p₂ := by
                have h1 : allowed.toList[idx₁]'(by simpa using hi1_lt) = p₁ := by
                  have := ha1; rw [List.getElem?_eq_getElem (by simpa using hi1_lt)] at this; cases this; rfl
                have h2 : allowed.toList[idx₂]'(by simpa using hi2_lt) = p₂ := by
                  have := ha2; rw [List.getElem?_eq_getElem (by simpa using hi2_lt)] at this; cases this; rfl
                rw [← h1, ← h2]
                exact getElem_ne_of_nodup hallowed_nodup (by simpa using hi1_lt) (by simpa using hi2_lt) hne_idx
              by_cases hp1T : p₁ ∈ T <;> by_cases hp2T : p₂ ∈ T
              · exfalso
                have hcard := hT_rect cIdx hc_lt sIdx hs_lt
                rw [hc_eq, hs_eq] at hcard
                have hsub : ({p₁, p₂} : Finset Cell) ⊆ T.filter (fun p => p.1 ∈ c ∧ p.2 ∈ s) := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rw [Finset.mem_filter]
                  rcases hx with rfl | rfl
                  · exact ⟨hp1T, hc1, hs1⟩
                  · exact ⟨hp2T, hc2, hs2⟩
                have h2le : 2 ≤ (T.filter (fun p => p.1 ∈ c ∧ p.2 ∈ s)).card := by
                  have hc2_eq : ({p₁, p₂} : Finset Cell).card = 2 := Finset.card_pair hp12_ne
                  exact hc2_eq ▸ Finset.card_le_card hsub
                omega
              · apply evalClause_of_mem_true hcl2
                have hval := canonicalVal_cell T allowed tree hi2_lt
                have hneg := not_neg_ofNat_gt_zero (idx₂ + 1)
                have hnat : (-(Int.ofNat (idx₂ + 1))).natAbs = idx₂ + 1 := Int.natAbs_neg _
                simp only [evalLit, hneg, ↓reduceIte, hnat]
                change (!canonicalVal T allowed tree (idx₂ + 1)) = true
                rw [hval, hp2_eq]
                simp [hp2T]
              · apply evalClause_of_mem_true hcl1
                have hval := canonicalVal_cell T allowed tree hi1_lt
                have hneg := not_neg_ofNat_gt_zero (idx₁ + 1)
                have hnat : (-(Int.ofNat (idx₁ + 1))).natAbs = idx₁ + 1 := Int.natAbs_neg _
                simp only [evalLit, hneg, ↓reduceIte, hnat]
                change (!canonicalVal T allowed tree (idx₁ + 1)) = true
                rw [hval, hp1_eq]
                simp [hp1T]
              · apply evalClause_of_mem_true hcl1
                have hval := canonicalVal_cell T allowed tree hi1_lt
                have hneg := not_neg_ofNat_gt_zero (idx₁ + 1)
                have hnat : (-(Int.ofNat (idx₁ + 1))).natAbs = idx₁ + 1 := Int.natAbs_neg _
                simp only [evalLit, hneg, ↓reduceIte, hnat]
                change (!canonicalVal T allowed tree (idx₁ + 1)) = true
                rw [hval, hp1_eq]
                simp [hp1T]
  | conflictExt idx₁ idx₂ =>
    simp only [checkClauseProof] at hok
    by_cases hsame : (idx₁ == idx₂) = true
    · rw [ite_eq_left hsame] at hok; cases hok
    · rw [ite_eq_right hsame] at hok
      have hne_idx : idx₁ ≠ idx₂ := fun h => by simp [h] at hsame
      cases ha1 : (buildTree allowed.toList).get? idx₁ with
      | none => rw [ha1] at hok; simp at hok
      | some p₁ =>
        cases ha2 : (buildTree allowed.toList).get? idx₂ with
        | none => rw [ha1, ha2] at hok; simp at hok
        | some p₂ =>
          rw [ha1, ha2] at hok
          dsimp only at hok
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hpred, hcl1_b⟩, hcl2_b⟩
          have hcl1 : -(Int.ofNat (idx₁ + 1)) ∈ cl := by simpa using hcl1_b
          have hcl2 : -(Int.ofNat (idx₂ + 1)) ∈ cl := by simpa using hcl2_b
          rw [buildTree_get?] at ha1 ha2
          have hi1_lt : idx₁ < allowed.size := by
            by_contra hge
            have hge' : allowed.toList.length ≤ idx₁ := by simpa using hge
            simp [List.getElem?_eq_none hge'] at ha1
          have hi2_lt : idx₂ < allowed.size := by
            by_contra hge
            have hge' : allowed.toList.length ≤ idx₂ := by simpa using hge
            simp [List.getElem?_eq_none hge'] at ha2
          have hp1_eq : allowed.getD idx₁ (0, 0) = p₁ := by
            have := ha1; rw [List.getElem?_eq_getElem (by simpa using hi1_lt)] at this
            cases this; simp [Array.getD, hi1_lt]
          have hp2_eq : allowed.getD idx₂ (0, 0) = p₂ := by
            have := ha2; rw [List.getElem?_eq_getElem (by simpa using hi2_lt)] at this
            cases this; simp [Array.getD, hi2_lt]
          have hp12_ne : p₁ ≠ p₂ := by
            have h1 : allowed.toList[idx₁]'(by simpa using hi1_lt) = p₁ := by
              have := ha1; rw [List.getElem?_eq_getElem (by simpa using hi1_lt)] at this; cases this; rfl
            have h2 : allowed.toList[idx₂]'(by simpa using hi2_lt) = p₂ := by
              have := ha2; rw [List.getElem?_eq_getElem (by simpa using hi2_lt)] at this; cases this; rfl
            rw [← h1, ← h2]
            exact getElem_ne_of_nodup hallowed_nodup (by simpa using hi1_lt) (by simpa using hi2_lt) hne_idx
          by_cases hp1T : p₁ ∈ T <;> by_cases hp2T : p₂ ∈ T
          · exact False.elim (hT_conflict p₁ hp1T p₂ hp2T hp12_ne hpred)
          · apply evalClause_of_mem_true hcl2
            have hval := canonicalVal_cell T allowed tree hi2_lt
            have hneg := not_neg_ofNat_gt_zero (idx₂ + 1)
            have hnat : (-(Int.ofNat (idx₂ + 1))).natAbs = idx₂ + 1 := Int.natAbs_neg _
            simp only [evalLit, hneg, ↓reduceIte, hnat]
            change (!canonicalVal T allowed tree (idx₂ + 1)) = true
            rw [hval, hp2_eq]
            simp [hp2T]
          · apply evalClause_of_mem_true hcl1
            have hval := canonicalVal_cell T allowed tree hi1_lt
            have hneg := not_neg_ofNat_gt_zero (idx₁ + 1)
            have hnat : (-(Int.ofNat (idx₁ + 1))).natAbs = idx₁ + 1 := Int.natAbs_neg _
            simp only [evalLit, hneg, ↓reduceIte, hnat]
            change (!canonicalVal T allowed tree (idx₁ + 1)) = true
            rw [hval, hp1_eq]
            simp [hp1T]
          · apply evalClause_of_mem_true hcl1
            have hval := canonicalVal_cell T allowed tree hi1_lt
            have hneg := not_neg_ofNat_gt_zero (idx₁ + 1)
            have hnat : (-(Int.ofNat (idx₁ + 1))).natAbs = idx₁ + 1 := Int.natAbs_neg _
            simp only [evalLit, hneg, ↓reduceIte, hnat]
            change (!canonicalVal T allowed tree (idx₁ + 1)) = true
            rw [hval, hp1_eq]
            simp [hp1T]
  | mergePos path i j =>
    simp only [checkClauseProof] at hok
    cases hsub : tree.getSubtree path with
    | none => rw [hsub] at hok; dsimp only at hok; cases hok
    | some node =>
      cases node with
      | leaf _ _ => rw [hsub] at hok; dsimp only at hok; cases hok
      | merge l r outVars =>
        rw [hsub] at hok
        dsimp only at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hokL, hokR⟩, hokOut⟩
        have hsubL := getSubtree_left hsub
        have hsubR := getSubtree_right hsub
        have hsum_bounds : 0 < i + j ∧ i + j ≤ outVars.length := by
          by_contra h
          rw [dite_eq_right h] at hokOut
          cases hokOut
        rw [dite_eq_left hsum_bounds] at hokOut
        have hclOut : Int.ofNat outVars[i + j - 1] ∈ cl := by simpa using hokOut
        by_contra hnot
        have hcf : evalClause σ cl = false := Bool.eq_false_iff.mpr hnot
        have hwL : i ≤ l.evalWeight T allowed := by
          by_cases hi0 : 0 < i
          · rw [dite_eq_left hi0] at hokL
            have hi_le : i ≤ l.outVars.length := by
              by_contra h
              rw [dite_eq_right h] at hokL
              cases hokL
            rw [dite_eq_left hi_le] at hokL
            have hclL : -(Int.ofNat l.outVars[i - 1]) ∈ cl := by simpa using hokL
            have hlitF := evalLit_false_of_evalClause_false hcf hclL
            have hneg := not_neg_ofNat_gt_zero l.outVars[i - 1]
            have hnat : (-(Int.ofNat l.outVars[i - 1])).natAbs = l.outVars[i - 1] := by simp
            simp only [evalLit, hneg, ↓reduceIte, hnat, Bool.not_eq_false'] at hlitF
            have hcan := canonicalVal_subtree (T := T) hstruct hmvars_nodup hsubL (i := i - 1) (by omega)
            change canonicalVal T allowed tree l.outVars[i - 1] = true at hlitF
            rw [hcan] at hlitF
            have hle := of_decide_eq_true hlitF
            omega
          · omega
        have hwR : j ≤ r.evalWeight T allowed := by
          by_cases hj0 : 0 < j
          · rw [dite_eq_left hj0] at hokR
            have hj_le : j ≤ r.outVars.length := by
              by_contra h
              rw [dite_eq_right h] at hokR
              cases hokR
            rw [dite_eq_left hj_le] at hokR
            have hclR : -(Int.ofNat r.outVars[j - 1]) ∈ cl := by simpa using hokR
            have hlitF := evalLit_false_of_evalClause_false hcf hclR
            have hneg := not_neg_ofNat_gt_zero r.outVars[j - 1]
            have hnat : (-(Int.ofNat r.outVars[j - 1])).natAbs = r.outVars[j - 1] := by simp
            simp only [evalLit, hneg, ↓reduceIte, hnat, Bool.not_eq_false'] at hlitF
            have hcan := canonicalVal_subtree (T := T) hstruct hmvars_nodup hsubR (i := j - 1) (by omega)
            change canonicalVal T allowed tree r.outVars[j - 1] = true at hlitF
            rw [hcan] at hlitF
            have hle := of_decide_eq_true hlitF
            omega
          · omega
        have hlitOut := evalLit_false_of_evalClause_false hcf hclOut
        have hpos : Int.ofNat outVars[i + j - 1] > 0 := by
          have hns := ThreshTree.checkStructure_subtree hstruct hsub
          simp only [ThreshTree.checkStructure, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq] at hns
          have hgt := hns.1.1 outVars[i + j - 1] (List.getElem_mem (by omega))
          exact ofNat_pos_of_gt (by omega)
        have hnatOut : (Int.ofNat outVars[i + j - 1]).natAbs = outVars[i + j - 1] := rfl
        simp only [evalLit, hpos, ↓reduceIte, hnatOut] at hlitOut
        have hcan := canonicalVal_merge_outVar (T := T) hstruct hmvars_nodup hsub (k := i + j - 1) (by omega)
        change canonicalVal T allowed tree outVars[i + j - 1] = false at hlitOut
        rw [hcan] at hlitOut
        have hlt : l.evalWeight T allowed + r.evalWeight T allowed < i + j := by
          have hnotle := of_decide_eq_false hlitOut
          omega
        omega
  | mergeNeg path i j =>
    simp only [checkClauseProof] at hok
    cases hsub : tree.getSubtree path with
    | none => rw [hsub] at hok; dsimp only at hok; cases hok
    | some node =>
      cases node with
      | leaf _ _ => rw [hsub] at hok; dsimp only at hok; cases hok
      | merge l r outVars =>
        rw [hsub] at hok
        dsimp only at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hokL, hokR⟩, hokOut⟩
        have hsubL := getSubtree_left hsub
        have hsubR := getSubtree_right hsub
        have hsum_lt : i + j < outVars.length := by
          by_contra h
          rw [dite_eq_right h] at hokOut
          cases hokOut
        rw [dite_eq_left hsum_lt] at hokOut
        have hclOut : -(Int.ofNat outVars[i + j]) ∈ cl := by simpa using hokOut
        by_contra hnot
        have hcf : evalClause σ cl = false := Bool.eq_false_iff.mpr hnot
        have hwL : l.evalWeight T allowed ≤ i := by
          by_cases hi_lt : i < l.outVars.length
          · rw [dite_eq_left hi_lt] at hokL
            have hclL : Int.ofNat l.outVars[i] ∈ cl := by simpa using hokL
            have hlitF := evalLit_false_of_evalClause_false hcf hclL
            have hpos : Int.ofNat l.outVars[i] > 0 :=
              ofNat_pos_of_gt (outVars_pos_of_checkStructure
                (ThreshTree.checkStructure_subtree hstruct hsubL) _ (List.getElem_mem hi_lt))
            have hnatL : (Int.ofNat l.outVars[i]).natAbs = l.outVars[i] := rfl
            simp only [evalLit, hpos, ↓reduceIte, hnatL] at hlitF
            have hcan := canonicalVal_subtree (T := T) hstruct hmvars_nodup hsubL (i := i) hi_lt
            change canonicalVal T allowed tree l.outVars[i] = false at hlitF
            rw [hcan] at hlitF
            have hnotle := of_decide_eq_false hlitF
            omega
          · rw [dite_eq_right hi_lt] at hokL
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hokL
            exact (l.evalWeight_le_numLeaves T allowed).trans hokL.2
        have hwR : r.evalWeight T allowed ≤ j := by
          by_cases hj_lt : j < r.outVars.length
          · rw [dite_eq_left hj_lt] at hokR
            have hclR : Int.ofNat r.outVars[j] ∈ cl := by simpa using hokR
            have hlitF := evalLit_false_of_evalClause_false hcf hclR
            have hpos : Int.ofNat r.outVars[j] > 0 :=
              ofNat_pos_of_gt (outVars_pos_of_checkStructure
                (ThreshTree.checkStructure_subtree hstruct hsubR) _ (List.getElem_mem hj_lt))
            have hnatR : (Int.ofNat r.outVars[j]).natAbs = r.outVars[j] := rfl
            simp only [evalLit, hpos, ↓reduceIte, hnatR] at hlitF
            have hcan := canonicalVal_subtree (T := T) hstruct hmvars_nodup hsubR (i := j) hj_lt
            change canonicalVal T allowed tree r.outVars[j] = false at hlitF
            rw [hcan] at hlitF
            have hnotle := of_decide_eq_false hlitF
            omega
          · rw [dite_eq_right hj_lt] at hokR
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hokR
            exact (r.evalWeight_le_numLeaves T allowed).trans hokR.2
        have hlitOut := evalLit_false_of_evalClause_false hcf hclOut
        have hneg := not_neg_ofNat_gt_zero outVars[i + j]
        have hnatOut : (-(Int.ofNat outVars[i + j])).natAbs = outVars[i + j] := by simp
        simp only [evalLit, hneg, ↓reduceIte, hnatOut, Bool.not_eq_false'] at hlitOut
        have hcan := canonicalVal_merge_outVar (T := T) hstruct hmvars_nodup hsub (k := i + j) hsum_lt
        change canonicalVal T allowed tree outVars[i + j] = true at hlitOut
        rw [hcan] at hlitOut
        have hle := of_decide_eq_true hlitOut
        omega
  | topUnit =>
    simp only [checkClauseProof] at hok
    by_cases ht0 : (target == 0) = true
    · rw [dite_eq_left ht0] at hok; cases hok
    · rw [dite_eq_right ht0] at hok
      have ht_pos : 0 < target := by
        simp only [beq_iff_eq] at ht0
        omega
      by_cases hlen : target ≤ tree.outVars.length
      · rw [dite_eq_left hlen] at hok
        have hcl_mem : Int.ofNat tree.outVars[target - 1] ∈ cl := by simpa using hok
        have hroot : tree.getSubtree [] = some tree := by simp [ThreshTree.getSubtree]
        have hcan := canonicalVal_subtree (T := T) hstruct hmvars_nodup hroot (i := target - 1) (by omega)
        have hw_ge : target ≤ tree.evalWeight T allowed :=
          hT_short.trans (short_card_le_evalWeight hcov hT_sub)
        apply evalClause_of_mem_true hcl_mem
        have hpos : Int.ofNat tree.outVars[target - 1] > 0 :=
          ofNat_pos_of_gt (outVars_pos_of_checkStructure hstruct _ (List.getElem_mem (by omega)))
        have hnat : (Int.ofNat tree.outVars[target - 1]).natAbs = tree.outVars[target - 1] := rfl
        simp only [evalLit, hpos, ↓reduceIte, hnat]
        change canonicalVal T allowed tree tree.outVars[target - 1] = true
        rw [hcan]
        exact decide_eq_true (by omega)
      · rw [dite_eq_right hlen] at hok
        exfalso
        have hlt : tree.numLeaves < target := of_decide_eq_true hok
        have hw_le := tree.evalWeight_le_numLeaves T allowed
        have hw_ge := hT_short.trans (short_card_le_evalWeight hcov hT_sub)
        omega

end ActiveClauseProofs

section MasterSoundness

/-- Check that `activeClauses` and `clauseProofs` have matching lengths and every active clause
    is certified by its corresponding `ClauseProof`. -/
def checkActiveClauses (target : Nat)
    (cliquesTree selectorsTree : BinTree (List Nat))
    (allowedList : List Cell)
    (allowedTree : BinTree Cell)
    (tree : ThreshTree)
    (conflictPred : Cell → Cell → Bool) :
    List (List Lit) → List ClauseProof → Bool
  | [], [] => true
  | cl :: cls, pf :: pfs =>
    checkClauseProof target cliquesTree selectorsTree allowedList allowedTree tree conflictPred cl pf &&
    checkActiveClauses target cliquesTree selectorsTree allowedList allowedTree tree conflictPred cls pfs
  | _, _ => false

theorem checkActiveClauses_sound
    {k target : Nat}
    {cliques selectors : Array (List Nat)}
    {allowed : Array Cell}
    {tree : ThreshTree}
    {conflictPred : Cell → Cell → Bool}
    (hallowed_nodup : allowed.toList.Nodup)
    (hstruct : tree.checkStructure allowed.size = true)
    (hmvars_nodup : tree.mergeVars.Nodup)
    (hcov : checkCoversShort k allowed tree = true)
    {T : Finset Cell}
    (hT_sub : ∀ p ∈ T, p ∈ allowed.toList)
    (hT_rect : ∀ (c : Nat) (hc : c < cliques.size) (s : Nat) (hs : s < selectors.size),
      (T.filter (fun p => p.1 ∈ cliques[c] ∧ p.2 ∈ selectors[s])).card = 1)
    (hT_conflict : ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁ ≠ p₂ → conflictPred p₁ p₂ = true → False)
    (hT_short : (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).card ≥ target)
    {activeClauses : List (List Lit)} {clauseProofs : List ClauseProof}
    (hok : checkActiveClauses target (buildTree cliques.toList) (buildTree selectors.toList)
      allowed.toList (buildTree allowed.toList) tree conflictPred activeClauses clauseProofs = true) :
    Satisfies (canonicalVal T allowed tree) activeClauses := by
  induction activeClauses generalizing clauseProofs with
  | nil =>
    intro c hc
    simp at hc
  | cons cl cls ih =>
    cases clauseProofs with
    | nil => simp [checkActiveClauses] at hok
    | cons pf pfs =>
      simp only [checkActiveClauses, Bool.and_eq_true] at hok
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact checkClauseProof_sound hallowed_nodup hstruct hmvars_nodup hcov
          hT_sub hT_rect hT_conflict hT_short hok.1
      · exact ih hok.2 c hc'

/-- Full active-clause LRAT verifier with optional external conflict predicate `conflictPred`. -/
def verifyActiveLRATWith (n k : Nat)
    (cliques selectors : Array (List Nat))
    (allowed : Array Cell)
    (tree : ThreshTree)
    (target : Nat)
    (conflictPred : Cell → Cell → Bool)
    (activeClauses : List (List Lit))
    (clauseProofs : List ClauseProof)
    (lratSteps : List (List Lit × List Nat)) : Bool :=
  let cliquesTree := buildTree cliques.toList
  let selectorsTree := buildTree selectors.toList
  let allowedTree := buildTree allowed.toList
  checkCellsNodup n allowed.toList &&
  tree.checkStructure allowed.size &&
  checkUniqueNat tree.mergeVars &&
  checkCoversShort k allowed tree &&
  checkActiveClauses target cliquesTree selectorsTree allowed.toList allowedTree tree conflictPred
    activeClauses clauseProofs &&
  checkLRATProof activeClauses lratSteps

/-- Pure rectangle-only active-clause LRAT verifier (`conflictPred := fun _ _ => false`). -/
def verifyActiveLRAT (n k : Nat)
    (cliques selectors : Array (List Nat))
    (allowed : Array Cell)
    (tree : ThreshTree)
    (target : Nat)
    (activeClauses : List (List Lit))
    (clauseProofs : List ClauseProof)
    (lratSteps : List (List Lit × List Nat)) : Bool :=
  verifyActiveLRATWith n k cliques selectors allowed tree target (fun _ _ => false)
    activeClauses clauseProofs lratSteps

theorem verifyActiveLRATWith_sound {n k target : Nat}
    {cliques selectors : Array (List Nat)}
    {allowed : Array Cell}
    {tree : ThreshTree}
    {conflictPred : Cell → Cell → Bool}
    {activeClauses : List (List Lit)}
    {clauseProofs : List ClauseProof}
    {lratSteps : List (List Lit × List Nat)}
    (hver : verifyActiveLRATWith n k cliques selectors allowed tree target conflictPred
      activeClauses clauseProofs lratSteps = true) :
    ¬ ∃ T : Finset Cell,
      (∀ p ∈ T, p ∈ allowed.toList) ∧
      (∀ (c : Nat) (hc : c < cliques.size) (s : Nat) (hs : s < selectors.size),
        (T.filter (fun p => p.1 ∈ cliques[c] ∧ p.2 ∈ selectors[s])).card = 1) ∧
      (∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁ ≠ p₂ → conflictPred p₁ p₂ = true → False) ∧
      (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).card ≥ target := by
  unfold verifyActiveLRATWith at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨⟨⟨⟨⟨hnodup, hstruct⟩, hmvars⟩, hcov⟩, hact⟩, hlrat⟩
  have hallowed_nodup := checkCellsNodup_sound hnodup
  have hmvars_nodup := checkUniqueNat_sound hmvars
  rintro ⟨T, hT_sub, hT_rect, hT_conflict, hT_short⟩
  have hsat : Satisfies (canonicalVal T allowed tree) activeClauses :=
    checkActiveClauses_sound hallowed_nodup hstruct hmvars_nodup hcov
      hT_sub hT_rect hT_conflict hT_short hact
  exact checkLRATProof_sound hsat hlrat

/-- Master soundness theorem for `verifyActiveLRAT`:
    no subset `T ⊆ allowed` can hit every rectangle `(cliques[c], selectors[s])` once
    while containing at least `target` short cells `p.1 + p.2 + 1 ≤ k`. -/
theorem verifyActiveLRAT_sound {n k target : Nat}
    {cliques selectors : Array (List Nat)}
    {allowed : Array Cell}
    {tree : ThreshTree}
    {activeClauses : List (List Lit)}
    {clauseProofs : List ClauseProof}
    {lratSteps : List (List Lit × List Nat)}
    (hver : verifyActiveLRAT n k cliques selectors allowed tree target
      activeClauses clauseProofs lratSteps = true) :
    ¬ ∃ T : Finset Cell,
      (∀ p ∈ T, p ∈ allowed.toList) ∧
      (∀ (c : Nat) (hc : c < cliques.size) (s : Nat) (hs : s < selectors.size),
        (T.filter (fun p => p.1 ∈ cliques[c] ∧ p.2 ∈ selectors[s])).card = 1) ∧
      (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).card ≥ target := by
  rintro ⟨T, hT_sub, hT_rect, hT_short⟩
  exact verifyActiveLRATWith_sound hver
    ⟨T, hT_sub, hT_rect, fun _ _ _ _ _ h => False.elim (Bool.false_ne_true h), hT_short⟩

end MasterSoundness

section KernelSmokeTest

/-!
  End-to-end `decide +kernel` smoke test:
  Consider `n = 2`, `k = 2`, `target = 2`, `cliques = #[[0, 1]]`, `selectors = #[[0, 1]]`,
  `allowed = #[(0, 0), (0, 1), (1, 0)]` (all three cells have `i + j + 1 ≤ 2`).
  No `T ⊆ allowed` can hit the single rectangle `{0,1} × {0,1}` once AND have `≥ 2` short cells.
-/

def smokeCliques : Array (List Nat) := #[[0, 1]]
def smokeSelectors : Array (List Nat) := #[[0, 1]]
def smokeAllowed : Array Cell := #[(0, 0), (0, 1), (1, 0)]
def smokeTree : ThreshTree :=
  .merge (.leaf 0 1) (.merge (.leaf 1 2) (.leaf 2 3) [4, 5]) [6, 7]

def smokeClauses : List (List Lit) :=
  [ [-1, -2]      -- 0: conflictRect 0 0 0 1
  , [-1, -3]      -- 1: conflictRect 0 0 0 2
  , [-2, -3]      -- 2: conflictRect 0 0 1 2
  , [2, 3, -4]    -- 3: mergeNeg [true] 0 0
  , [4, -7]       -- 4: mergeNeg [] 1 0
  , [3, -5]       -- 5: mergeNeg [true] 1 0
  , [2, -5]       -- 6: mergeNeg [true] 0 1
  , [1, 5, -7]    -- 7: mergeNeg [] 0 1
  , [7]           -- 8: topUnit
  ]

def smokeProofs : List ClauseProof :=
  [ .conflictRect 0 0 0 1
  , .conflictRect 0 0 0 2
  , .conflictRect 0 0 1 2
  , .mergeNeg [true] 0 0
  , .mergeNeg [] 1 0
  , .mergeNeg [true] 1 0
  , .mergeNeg [true] 0 1
  , .mergeNeg [] 0 1
  , .topUnit
  ]

def smokeLRAT : List (List Lit × List Nat) :=
  [ ([-1], [0, 1, 3, 4, 8])    -- 9: assume 1=T -> -2 (0), -3 (1), -4 (3), -7 (4), conflict (8)
  , ([-2], [2, 9, 5, 7, 8])    -- 10: assume 2=T -> -3 (2), 1=F (9), -5 (5), -7 (7), conflict (8)
  , ([],   [9, 10, 6, 7, 8])   -- 11: assume [] -> 1=F (9), 2=F (10), -5 (6), -7 (7), conflict (8)
  ]

private theorem smoke_verified :
    verifyActiveLRAT 2 2 smokeCliques smokeSelectors smokeAllowed smokeTree 2
      smokeClauses smokeProofs smokeLRAT = true := by
  decide +kernel

theorem smoke_no_cbc :
    ¬ ∃ T : Finset Cell,
      (∀ p ∈ T, p ∈ smokeAllowed.toList) ∧
      (∀ (c : Nat) (hc : c < smokeCliques.size) (s : Nat) (hs : s < smokeSelectors.size),
        (T.filter (fun p => p.1 ∈ smokeCliques[c] ∧ p.2 ∈ smokeSelectors[s])).card = 1) ∧
      (T.filter (fun p => p.1 + p.2 + 1 ≤ 2)).card ≥ 2 :=
  verifyActiveLRAT_sound smoke_verified

end KernelSmokeTest


end ShorAndStrongTriangle
