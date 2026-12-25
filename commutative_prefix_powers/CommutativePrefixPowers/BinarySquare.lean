module

public import CommutativePrefixPowers.PersistentObstruction
public import CommutativePrefixPowers.CodeCriteria
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Section 7: Complete 307-word binary code whose square is commutatively prefix

This module proves **Theorem 2** and all supporting quantitative claims of Section 7:
1. Constructs `E = 1 - P' D Q'` (`307` binary words, maximum length `21`, Kraft sum `2^21`).
2. Verifies unique decipherability (`IsCode E`) unconditionally via a `454`-word
   Sardinas–Patterson remainder closure certificate checked in the Lean kernel on `BinTrie Bool`.
3. Deduces maximality (`IsMaximalCode E`) from Kraft equality and completeness (`IsCompleteCode E`)
   from maximality.
4. Evaluates `T = P' Q'`, `G = 1 + E = 2 - D T`, and `T G` on a dense 2D integer polynomial grid:
   - `treeExcess E ![5, 4] = -1` (the unique negative entry of `T`), so `E` is not commutatively
     prefix.
   - `∀ v, 0 ≤ treeExcess (codePowFinset E 2) v` (`417` nonzero entries, all positive; `G` has `94`
     support pairs; all `14` column sizes and minima match Section 7), so `E^2` is commutatively
     prefix by `prefix_tree_criterion`.
-/

namespace CommutativePrefixPowers

/-! ### 1. Linear-depth trie utilities for length, Kraft sum, and Sardinas–Patterson -/

def allDepthLeZ (d M : ℕ) : BinTrie ℤ → Bool
  | .leaf => true
  | .node v l r =>
    decide (v = 0 ∨ d ≤ M) && allDepthLeZ (d + 1) M l && allDepthLeZ (d + 1) M r

theorem length_le_of_allDepthLeZ {d M : ℕ} {t : BinTrie ℤ}
    (h : allDepthLeZ d M t = true) (w : List (Fin 2)) (hw : t.getZ w ≠ 0) :
    d + w.length ≤ M := by
  induction t generalizing d w with
  | leaf => simp [BinTrie.getZ] at hw
  | node v l r ihl ihr =>
    simp only [allDepthLeZ, Bool.and_eq_true] at h
    cases w with
    | nil =>
      simp only [BinTrie.getZ] at hw
      have hv := of_decide_eq_true h.1.1
      rcases hv with rfl | hle
      · exact absurd rfl hw
      · simpa using hle
    | cons c cs =>
      simp only [BinTrie.getZ] at hw
      by_cases hc : c = 0
      · simp only [hc, ite_true] at hw
        have := ihl h.1.2 cs hw
        simp; omega
      · simp only [hc, ite_false] at hw
        have := ihr h.2 cs hw
        simp; omega

def kraftSumZ (d M : ℕ) : BinTrie ℤ → ℕ
  | .leaf => 0
  | .node v l r =>
    (if v ≠ 0 then 2 ^ (M - d) else 0) + kraftSumZ (d + 1) M l + kraftSumZ (d + 1) M r

theorem kraftSumZ_eq_sum_supportList (d M : ℕ) (t : BinTrie ℤ) :
    kraftSumZ d M t = (t.supportList.map fun w => 2 ^ (M - (d + w.length))).sum := by
  induction t generalizing d with
  | leaf => simp [kraftSumZ, BinTrie.supportList]
  | node v l r ihl ihr =>
    simp only [kraftSumZ, BinTrie.supportList, List.map_append, List.sum_append, List.map_map]
    rw [ihl (d + 1), ihr (d + 1)]
    have hl : (l.supportList.map ((fun w : List (Fin 2) => 2 ^ (M - (d + w.length))) ∘ List.cons 0)) =
        l.supportList.map (fun w => 2 ^ (M - (d + 1 + w.length))) := by
      apply List.map_congr_left
      intro w _
      simp only [Function.comp_apply, List.length_cons]
      have : d + (w.length + 1) = d + 1 + w.length := by omega
      rw [this]
    have hr : (r.supportList.map ((fun w : List (Fin 2) => 2 ^ (M - (d + w.length))) ∘ List.cons 1)) =
        r.supportList.map (fun w => 2 ^ (M - (d + 1 + w.length))) := by
      apply List.map_congr_left
      intro w _
      simp only [Function.comp_apply, List.length_cons]
      have : d + (w.length + 1) = d + 1 + w.length := by omega
      rw [this]
    rw [hl, hr]
    by_cases hv : v ≠ 0 <;> simp [hv]

theorem finset_kraft_eq_kraftSumZ (M : ℕ) (t : BinTrie ℤ) :
    (∑ w ∈ t.supportList.toFinset, 2 ^ (M - w.length)) = kraftSumZ 0 M t := by
  rw [kraftSumZ_eq_sum_supportList 0 M t]
  rw [List.sum_toFinset _ (BinTrie.nodup_supportList t)]
  simp only [zero_add]

def toBoolZ : BinTrie ℤ → BinTrie Bool
  | .leaf => .leaf
  | .node v l r => .node (decide (v ≠ 0)) (toBoolZ l) (toBoolZ r)

theorem getB_toBoolZ (t : BinTrie ℤ) (w : List (Fin 2)) :
    (toBoolZ t).getB w = decide (t.getZ w ≠ 0) := by
  induction t generalizing w with
  | leaf => simp [toBoolZ, BinTrie.getB, BinTrie.getZ]
  | node v l r ihl ihr =>
    cases w with
    | nil => rfl
    | cons c cs =>
      by_cases hc : c = 0 <;> simp [toBoolZ, BinTrie.getB, BinTrie.getZ, hc, ihl, ihr]

def unionB : BinTrie Bool → BinTrie Bool → BinTrie Bool
  | .leaf, t => t
  | t, .leaf => t
  | .node v₁ l₁ r₁, .node v₂ l₂ r₂ => .node (v₁ || v₂) (unionB l₁ l₂) (unionB r₁ r₂)

theorem getB_unionB (t₁ t₂ : BinTrie Bool) (w : List (Fin 2)) :
    (unionB t₁ t₂).getB w = (t₁.getB w || t₂.getB w) := by
  induction t₁ generalizing t₂ w with
  | leaf => simp [unionB, BinTrie.getB]
  | node v₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf => simp [unionB, BinTrie.getB]
    | node v₂ l₂ r₂ =>
      cases w with
      | nil => simp [unionB, BinTrie.getB]
      | cons c cs =>
        by_cases hc : c = 0 <;> simp [unionB, BinTrie.getB, hc, ihl, ihr]

def countB : BinTrie Bool → ℕ
  | .leaf => 0
  | .node v l r => (if v then 1 else 0) + countB l + countB r

def isDisjointB : BinTrie Bool → BinTrie Bool → Bool
  | .leaf, _ => true
  | _, .leaf => true
  | .node v₁ l₁ r₁, .node v₂ l₂ r₂ =>
    !(v₁ && v₂) && isDisjointB l₁ l₂ && isDisjointB r₁ r₂

theorem isDisjointB_spec {t₁ t₂ : BinTrie Bool} (h : isDisjointB t₁ t₂ = true) (w : List (Fin 2)) :
    ¬ (t₁.getB w = true ∧ t₂.getB w = true) := by
  induction t₁ generalizing t₂ w with
  | leaf => simp [BinTrie.getB]
  | node v₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf => simp [BinTrie.getB]
    | node v₂ l₂ r₂ =>
      simp only [isDisjointB, Bool.and_eq_true, Bool.not_eq_true'] at h
      cases w with
      | nil =>
        simp only [BinTrie.getB]
        rintro ⟨hv₁, hv₂⟩
        rw [hv₁, hv₂] at h
        simp at h
      | cons c cs =>
        by_cases hc : c = 0
        · simpa [BinTrie.getB, hc] using ihl h.1.2 cs
        · simpa [BinTrie.getB, hc] using ihr h.2 cs

def allWordsB (p : List (Fin 2) → Bool) (revPref : List (Fin 2)) : BinTrie Bool → Bool
  | .leaf => true
  | .node v l r =>
    (!v || p revPref.reverse) &&
    allWordsB p (0 :: revPref) l &&
    allWordsB p (1 :: revPref) r

theorem allWordsB_spec {p : List (Fin 2) → Bool} {revPref : List (Fin 2)} {t : BinTrie Bool}
    (h : allWordsB p revPref t = true) (w : List (Fin 2)) (hw : t.getB w = true) :
    p (revPref.reverse ++ w) = true := by
  induction t generalizing revPref w with
  | leaf => simp [BinTrie.getB] at hw
  | node v l r ihl ihr =>
    simp only [allWordsB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases w with
    | nil =>
      simp only [BinTrie.getB] at hw
      simp only [List.append_nil]
      rcases h.1.1 with hv | hp
      · exact absurd hw (by simp [hv])
      · exact hp
    | cons c cs =>
      have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      rcases hc with rfl | rfl
      · simp only [BinTrie.getB, ite_true] at hw
        have hres := ihl h.1.2 cs hw
        simpa [List.reverse_cons, List.append_assoc] using hres
      · simp only [BinTrie.getB, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hw
        have hres := ihr h.2 cs hw
        simpa [List.reverse_cons, List.append_assoc] using hres

/-! ### 2. Dense 2D integer polynomial grid (`Poly2`) for fast kernel convolution -/

def p1Get (p : List ℤ) (j : ℕ) : ℤ := p.getD j 0

def p1Add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: p1Add as bs

def p1Scale (k : ℤ) (p : List ℤ) : List ℤ :=
  if k = 0 then [] else p.map (k * ·)

def p1Mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => p1Add (p1Scale a q) (0 :: p1Mul as q)

theorem p1Get_nil (j : ℕ) : p1Get [] j = 0 := rfl

theorem p1Get_cons_zero (a : ℤ) (as : List ℤ) : p1Get (a :: as) 0 = a := rfl

theorem p1Get_cons_succ (a : ℤ) (as : List ℤ) (j : ℕ) : p1Get (a :: as) (j + 1) = p1Get as j := rfl

theorem p1Get_p1Add (p q : List ℤ) (j : ℕ) :
    p1Get (p1Add p q) j = p1Get p j + p1Get q j := by
  induction p generalizing q j with
  | nil => simp [p1Add, p1Get]
  | cons a as ih =>
    cases q with
    | nil => simp [p1Add, p1Get]
    | cons b bs =>
      cases j with
      | zero => rfl
      | succ m => exact ih bs m

theorem p1Get_p1Scale (k : ℤ) (p : List ℤ) (j : ℕ) :
    p1Get (p1Scale k p) j = k * p1Get p j := by
  unfold p1Scale
  by_cases hk : k = 0
  · subst hk; simp [p1Get]
  · simp only [hk, ite_false]
    induction p generalizing j with
    | nil => simp [p1Get]
    | cons a as ih =>
      cases j with
      | zero => rfl
      | succ m => exact ih m

theorem p1Get_p1Mul (p q : List ℤ) (j : ℕ) :
    p1Get (p1Mul p q) j = ∑ k ∈ Finset.range (j + 1), p1Get p k * p1Get q (j - k) := by
  induction p generalizing j with
  | nil => simp [p1Mul, p1Get]
  | cons a as ih =>
    simp only [p1Mul, p1Get_p1Add, p1Get_p1Scale]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, p1Get_cons_zero]
    rw [add_comm]
    congr 1
    cases j with
    | zero => simp [p1Get]
    | succ m =>
      rw [p1Get_cons_succ, ih m]
      apply Finset.sum_congr rfl
      intro k _
      simp only [p1Get_cons_succ, Nat.succ_sub_succ_eq_sub]

def p2Get (P : List (List ℤ)) (v : Fin 2 → ℕ) : ℤ :=
  p1Get (P.getD (v 0) []) (v 1)

def p2Add : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], Q => Q
  | P, [] => P
  | r₁ :: rs₁, r₂ :: rs₂ => p1Add r₁ r₂ :: p2Add rs₁ rs₂

def p2Neg (P : List (List ℤ)) : List (List ℤ) :=
  P.map (fun r => r.map (-·))

def p2Sub (P Q : List (List ℤ)) : List (List ℤ) :=
  p2Add P (p2Neg Q)

def p2ScaleRow (r : List ℤ) (Q : List (List ℤ)) : List (List ℤ) :=
  if r.all (fun c => decide (c = 0)) then [] else Q.map (p1Mul r)

def p2Mul : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | r :: rs, Q => p2Add (p2ScaleRow r Q) ([] :: p2Mul rs Q)

def p1Single (b : ℕ) (k : ℤ) : List ℤ :=
  List.replicate b 0 ++ [k]

def p2Single (a b : ℕ) (k : ℤ) : List (List ℤ) :=
  List.replicate a [] ++ [p1Single b k]

def p2OfBiv (p : BivPoly) : List (List ℤ) :=
  p.foldl (fun acc x => p2Add acc (p2Single x.1.1 x.1.2 x.2)) []

theorem p2Get_p2Add (P Q : List (List ℤ)) (v : Fin 2 → ℕ) :
    p2Get (p2Add P Q) v = p2Get P v + p2Get Q v := by
  unfold p2Get
  generalize v 0 = i
  induction P generalizing Q i with
  | nil => simp [p2Add, p1Get]
  | cons r₁ rs₁ ih =>
    cases Q with
    | nil => simp [p2Add, p1Get]
    | cons r₂ rs₂ =>
      cases i with
      | zero => exact p1Get_p1Add r₁ r₂ (v 1)
      | succ m => exact ih rs₂ m

theorem p2Get_p2Neg (P : List (List ℤ)) (v : Fin 2 → ℕ) :
    p2Get (p2Neg P) v = -p2Get P v := by
  unfold p2Get p2Neg
  generalize v 0 = i
  induction P generalizing i with
  | nil => simp [p1Get]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [List.map_cons, List.getD_cons_zero]
      generalize v 1 = j
      induction r generalizing j with
      | nil => simp [p1Get]
      | cons a as iha =>
        cases j with
        | zero => rfl
        | succ m => exact iha m
    | succ m => exact ih m

theorem p2Get_p2Sub (P Q : List (List ℤ)) :
    p2Get (p2Sub P Q) = csSub (p2Get P) (p2Get Q) := by
  funext v
  rw [p2Sub, p2Get_p2Add, p2Get_p2Neg, csSub, sub_eq_add_neg]

theorem p2Get_p2ScaleRow (r : List ℤ) (Q : List (List ℤ)) (i j : ℕ) :
    p1Get ((p2ScaleRow r Q).getD i []) j =
      ∑ k ∈ Finset.range (j + 1), p1Get r k * p1Get (Q.getD i []) (j - k) := by
  unfold p2ScaleRow
  by_cases h0 : r.all (fun c => decide (c = 0)) = true
  · simp only [h0, ite_true, List.getD_nil, p1Get_nil]
    have hr_zero : ∀ (l : List ℤ) (k : ℕ), l.all (fun c => decide (c = 0)) = true → p1Get l k = 0 := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a as ih =>
        intro k hl
        simp only [List.all_cons, Bool.and_eq_true] at hl
        cases k with
        | zero => exact of_decide_eq_true hl.1
        | succ m => exact ih m hl.2
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [hr_zero r k h0, zero_mul]
  · simp only [h0]
    induction Q generalizing i with
    | nil => simp [p1Get]
    | cons q qs ih =>
      cases i with
      | zero => exact p1Get_p1Mul r q j
      | succ m => exact ih m

theorem p2Get_p2Mul (P Q : List (List ℤ)) :
    p2Get (p2Mul P Q) = csMul (p2Get P) (p2Get Q) := by
  funext v
  have hsum : ∀ (R : List (List ℤ)) (i j : ℕ),
      p1Get ((p2Mul R Q).getD i []) j =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        p1Get (R.getD a []) b * p1Get (Q.getD (i - a) []) (j - b) := by
    intro R
    induction R with
    | nil => intro i j; simp [p2Mul, p1Get]
    | cons r rs ih =>
      intro i j
      have hadd := p2Get_p2Add (p2ScaleRow r Q) ([] :: p2Mul rs Q) ![i, j]
      simp only [p2Get, Matrix.cons_val_zero, Matrix.cons_val_one] at hadd
      rw [p2Mul, hadd, p2Get_p2ScaleRow]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, List.getD_cons_zero]
      rw [add_comm]
      congr 1
      cases i with
      | zero => simp [p1Get]
      | succ m =>
        simp only [List.getD_cons_succ]
        rw [ih m j]
        apply Finset.sum_congr rfl
        intro a _
        simp only [Nat.succ_sub_succ_eq_sub]
  unfold p2Get csMul
  rw [hsum P (v 0) (v 1)]
  symm
  let e : (ℕ × ℕ) ↪ (Fin 2 → ℕ) :=
    ⟨fun p => ![p.1, p.2], fun p₁ p₂ h => Prod.ext (congrFun h 0) (congrFun h 1)⟩
  have hbox : boxFinset v = (Finset.range (v 0 + 1) ×ˢ Finset.range (v 1 + 1)).map e := by
    ext u
    simp only [mem_boxFinset, Finset.mem_map, Finset.mem_product, Finset.mem_range]
    constructor
    · intro h
      refine ⟨(u 0, u 1), ⟨Nat.lt_succ_of_le (h 0), Nat.lt_succ_of_le (h 1)⟩, ?_⟩
      funext c; fin_cases c <;> rfl
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ c
      fin_cases c
      · change a ≤ v 0; omega
      · change b ≤ v 1; omega
  rw [hbox, Finset.sum_map, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rfl

theorem p2Get_p2Single (a b : ℕ) (k : ℤ) (v : Fin 2 → ℕ) :
    p2Get (p2Single a b k) v = if v 0 = a ∧ v 1 = b then k else 0 := by
  have h1 : ∀ (n : ℕ) (j : ℕ), p1Get (p1Single n k) j = if j = n then k else 0 := by
    intro n
    induction n with
    | zero =>
      intro j; cases j with
      | zero => rfl
      | succ m => simp [p1Single, p1Get]
    | succ n ih =>
      intro j; cases j with
      | zero => simp [p1Single, p1Get]
      | succ m =>
        simpa [p1Single, List.replicate_succ, p1Get_cons_succ] using ih m
  unfold p2Get p2Single
  generalize v 0 = i
  induction a generalizing i with
  | zero =>
    cases i with
    | zero => simpa using h1 b (v 1)
    | succ m => simp [p1Get]
  | succ a ih =>
    cases i with
    | zero => simp [p1Get]
    | succ m =>
      simpa [List.replicate_succ, List.getD_cons_succ] using ih m

theorem p2Get_p2OfBiv (p : BivPoly) : p2Get (p2OfBiv p) = bivEval p := by
  have haux : ∀ (acc : List (List ℤ)) (ps : BivPoly) (v : Fin 2 → ℕ),
      p2Get (ps.foldl (fun a x => p2Add a (p2Single x.1.1 x.1.2 x.2)) acc) v =
      p2Get acc v + bivEval ps v := by
    intro acc ps v
    induction ps generalizing acc with
    | nil => simp [bivEval]
    | cons x xs ih =>
      simp only [List.foldl_cons, ih, p2Get_p2Add, p2Get_p2Single, bivEval, List.map_cons,
        List.sum_cons]
      ring
  funext v
  simpa [p2OfBiv, p2Get, p1Get] using haux [] p v

theorem p2Get_nonneg_of_all (P : List (List ℤ))
    (h : P.all (fun row => row.all fun c => decide (0 ≤ c)) = true) (v : Fin 2 → ℕ) :
    0 ≤ p2Get P v := by
  have h1 : ∀ (r : List ℤ) (j : ℕ), r.all (fun c => decide (0 ≤ c)) = true → 0 ≤ p1Get r j := by
    intro r
    induction r with
    | nil => intro _ _; simp [p1Get]
    | cons a as ih =>
      intro j hr
      simp only [List.all_cons, Bool.and_eq_true] at hr
      cases j with
      | zero => exact of_decide_eq_true hr.1
      | succ m => exact ih m hr.2
  unfold p2Get
  generalize v 0 = i
  induction P generalizing i with
  | nil => simp [p1Get]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => exact h1 r (v 1) h.1
    | succ m => exact ih h.2 m

/-! ### 3. Section 7 explicit 307-word binary code `E = 1 - P' D Q'` -/

def U_list : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1]]

def H'_list : List (List (Fin 2)) :=
  [ [1, 0], [1, 1], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 1, 0], [1, 1, 1],
    [0, 0, 1, 1], [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 1],
    [0, 0, 0, 1, 1], [0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 1] ]

def P'_list : List (List (Fin 2)) :=
  [ [], [1, 0], [1, 1], [0, 0, 1], [1, 0, 1],
    [1, 0, 0, 0, 0], [1, 0, 0, 0, 1], [1, 1, 0, 0, 1], [1, 1, 1, 0, 1],
    [0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1],
    [1, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 1, 1, 0, 1],
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1, 0, 1, 0, 1] ]

def P'_sparse : List (List (Fin 2) × ℤ) := P'_list.map (·, 1)

def Q'_sparse : List (List (Fin 2) × ℤ) :=
  (U_list.map (·, 1)) ++
  (H'_list.map fun h => (h ++ [0, 1, 1, 1], 1)) ++
  [([0, 1, 1, 1], -1)]

def P'_trie : BinTrie ℤ := BinTrie.ofSparse P'_sparse
def Q'_trie : BinTrie ℤ := BinTrie.ofSparse Q'_sparse
def V'_trie : BinTrie ℤ := BinTrie.mulSparse D_sparse Q'_trie
def E_trie : BinTrie ℤ :=
  BinTrie.subZ (BinTrie.singleZ [] 1) (BinTrie.mulSparse P'_sparse V'_trie)

def E_finset : Finset (List (Fin 2)) := E_trie.supportList.toFinset

theorem E_bit : BinTrie.allZ (fun k => decide (k = 0 ∨ k = 1)) E_trie = true := by
  decide

theorem E_card : E_finset.card = 307 := by
  rw [E_finset, List.toFinset_card_of_nodup (BinTrie.nodup_supportList E_trie),
    BinTrie.length_supportList]
  decide

theorem E_nonempty : ∀ w ∈ E_finset, w ≠ [] := by
  intro w hw h0
  subst h0
  have hmem := (BinTrie.mem_supportList_iff E_trie []).mp (List.mem_toFinset.mp hw)
  have hzero : E_trie.getZ [] = 0 := by decide
  exact hmem hzero

theorem E_len_le : ∀ w ∈ E_finset, w.length ≤ 21 := by
  have hall : allDepthLeZ 0 21 E_trie = true := by decide
  intro w hw
  have hne := (BinTrie.mem_supportList_iff E_trie w).mp (List.mem_toFinset.mp hw)
  simpa using length_le_of_allDepthLeZ hall w hne

theorem E_has_len_21 : ∃ w ∈ E_finset, w.length = 21 := by
  let w₂₁ : List (Fin 2) := [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]
  refine ⟨w₂₁, ?_, rfl⟩
  rw [E_finset, List.mem_toFinset, BinTrie.mem_supportList_iff]
  decide

theorem E_kraft_eq : ∑ w ∈ E_finset, 2 ^ (21 - w.length) = 2 ^ 21 := by
  rw [E_finset, finset_kraft_eq_kraftSumZ 21 E_trie]
  decide

/-! ### 4. Sardinas–Patterson unique decipherability, maximality, and completeness of `E` -/

def remChunk0 : List (List (Fin 2)) := [
  [0], [1], [0, 0], [0, 1, 0],
  [0, 1, 1], [1, 1, 0], [1, 1, 1], [0, 0, 0, 0],
  [0, 0, 1, 1], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0],
  [1, 0, 0, 0], [1, 0, 0, 1], [1, 1, 0, 0], [1, 1, 0, 1],
  [0, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 1, 0, 1], [0, 0, 1, 1, 1],
  [0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [0, 1, 0, 1, 0], [0, 1, 0, 1, 1],
  [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1],
  [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 1, 1],
  [0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0],
  [1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0], [1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 0, 1], [0, 0, 1, 0, 0, 0, 0],
  [0, 0, 1, 0, 1, 0, 0], [0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0], [0, 1, 1, 0, 1, 1, 0],
  [0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 0],
  [1, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 0], [1, 1, 0, 1, 0, 0, 1], [1, 1, 0, 1, 1, 0, 0]
]

def remChunk1 : List (List (Fin 2)) := [
  [1, 1, 0, 1, 1, 0, 1], [1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 1, 0, 1, 1, 0],
  [0, 1, 1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 0, 1, 1, 0, 0], [0, 1, 1, 0, 1, 1, 0, 1],
  [1, 0, 0, 1, 0, 1, 1, 1], [1, 1, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 0],
  [0, 0, 1, 0, 1, 0, 1, 1, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 0, 1, 1, 0, 0],
  [0, 1, 0, 0, 0, 1, 1, 0, 1], [0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 0, 0],
  [0, 1, 0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1, 1, 1],
  [0, 1, 1, 0, 1, 0, 1, 1, 1], [0, 1, 1, 1, 0, 0, 1, 1, 1], [0, 1, 1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 0, 1, 0, 1, 1, 1],
  [1, 0, 0, 1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0], [1, 1, 0, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 1, 1, 1],
  [1, 1, 1, 1, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0, 1, 1, 0, 1]
]

def remChunk2 : List (List (Fin 2)) := [
  [0, 0, 1, 0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 1, 0, 1, 0, 0, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0], [0, 0, 1, 0, 1, 0, 1, 1, 0, 1],
  [0, 0, 1, 1, 1, 0, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 1, 1, 0, 1, 1, 1],
  [0, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
  [0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 0], [1, 0, 0, 1, 1, 0, 1, 0, 0, 1],
  [1, 0, 0, 1, 1, 0, 1, 1, 0, 0], [1, 0, 0, 1, 1, 0, 1, 1, 0, 1], [1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1, 0, 1, 1, 1],
  [1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0], [0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1],
  [0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1],
  [0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1], [0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1]
]

def remChunk3 : List (List (Fin 2)) := [
  [0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1],
  [1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1],
  [1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
  [1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1]
]

def remChunk4 : List (List (Fin 2)) := [
  [0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
  [0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1],
  [1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1],
  [1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1],
  [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1],
  [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
  [0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1],
  [1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1]
]

def remChunk5 : List (List (Fin 2)) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1],
  [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1],
  [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
]

def remChunk6 : List (List (Fin 2)) := [
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1],
  [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]
]

def remChunk7 : List (List (Fin 2)) := [
  [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1]
]

def tE_bool : BinTrie Bool := toBoolZ E_trie

def tR_bool : BinTrie Bool :=
  unionB
    (unionB (unionB (BinTrie.ofWordsB remChunk0) (BinTrie.ofWordsB remChunk1))
            (unionB (BinTrie.ofWordsB remChunk2) (BinTrie.ofWordsB remChunk3)))
    (unionB (unionB (BinTrie.ofWordsB remChunk4) (BinTrie.ofWordsB remChunk5))
            (unionB (BinTrie.ofWordsB remChunk6) (BinTrie.ofWordsB remChunk7)))

theorem tR_count : countB tR_bool = 454 := by
  decide

theorem sp_E_root_false : tR_bool.getB [] = false := by
  decide

theorem sp_E_disjoint : isDisjointB tE_bool tR_bool = true := by
  decide

theorem sp_E_init :
    allWordsB (fun u => BinTrie.isSubsetOfB (BinTrie.clearRootB (BinTrie.subTrieB tE_bool u)) tR_bool)
      [] tE_bool = true := by
  decide

theorem sp_E_step1 :
    allWordsB (fun r => BinTrie.isSubsetOfB (BinTrie.subTrieB tE_bool r) tR_bool)
      [] tR_bool = true := by
  decide

theorem sp_E_step2 :
    allWordsB (fun r => BinTrie.prefixesDropInB tE_bool tR_bool r)
      [] tR_bool = true := by
  decide

theorem E_isCode : IsCode (E_finset : Set (List (Fin 2))) := by
  have hmemE : ∀ w, w ∈ (E_finset : Set (List (Fin 2))) ↔ tE_bool.getB w = true := by
    intro w
    change w ∈ E_trie.supportList.toFinset ↔ (toBoolZ E_trie).getB w = true
    rw [List.mem_toFinset, BinTrie.mem_supportList_iff, getB_toBoolZ, decide_eq_true_eq]
  apply isCode_of_sardinas_patterson (E_finset : Set (List (Fin 2))) E_nonempty
    (fun w => tR_bool.getB w = true)
  · intro hnil
    rw [sp_E_root_false] at hnil
    cases hnil
  · intro u hu v hv huv s hEq
    have hs : s ≠ [] := by
      intro h0; subst h0; simp at hEq; exact huv hEq
    have huB : tE_bool.getB u = true := (hmemE u).mp hu
    have hvB : tE_bool.getB (u ++ s) = true := (hmemE (u ++ s)).mp (hEq ▸ hv)
    have hsub := allWordsB_spec sp_E_init u huB
    simp only [List.reverse_nil, List.nil_append] at hsub
    have hcl : (BinTrie.clearRootB (BinTrie.subTrieB tE_bool u)).getB s = true := by
      rw [BinTrie.getB_clearRootB, BinTrie.getB_subTrieB]
      simp [hs, hvB]
    exact BinTrie.isSubsetOfB_spec hsub s hcl
  · intro r hr v hv s hEq
    have hvB : tE_bool.getB (r ++ s) = true := (hmemE (r ++ s)).mp (hEq ▸ hv)
    have hsub := allWordsB_spec sp_E_step1 r hr
    simp only [List.reverse_nil, List.nil_append] at hsub
    have hst : (BinTrie.subTrieB tE_bool r).getB s = true := by
      rw [BinTrie.getB_subTrieB]; exact hvB
    exact BinTrie.isSubsetOfB_spec hsub s hst
  · intro r hr u hu s hEq
    have huB : tE_bool.getB u = true := (hmemE u).mp hu
    have hpref := allWordsB_spec sp_E_step2 r hr
    simp only [List.reverse_nil, List.nil_append] at hpref
    exact BinTrie.prefixesDropInB_spec hpref u s hEq huB

theorem E_isMaximal : IsMaximalCode (E_finset : Set (List (Fin 2))) :=
  maximal_of_kraft_eq_one (by decide) E_finset 21 E_isCode E_len_le E_kraft_eq

theorem E_isComplete : IsCompleteCode (E_finset : Set (List (Fin 2))) :=
  complete_of_maximal (a := (0 : Fin 2)) (b := 1) (by decide) E_isMaximal

/-! ### 5. Exact commutative series for `E` and `E^2`, and Section 7 grid checks -/

def P'_comm : CommSeries (Fin 2) := trieToComm P'_trie
def Q'_comm : CommSeries (Fin 2) := trieToComm Q'_trie
def T_comm : CommSeries (Fin 2) := csMul P'_comm Q'_comm
def E_comm : CommSeries (Fin 2) := trieToComm E_trie

theorem E_comm_eq_csHist : E_comm = csHist E_finset :=
  trieToComm_eq_csHist_of_bit E_trie E_bit

theorem one_sub_E_comm :
    csSub csOne E_comm = csMul (csD (α := Fin 2)) T_comm := by
  unfold E_comm T_comm P'_comm Q'_comm E_trie V'_trie
  rw [trieToComm_subZ, trieToComm_mulSparse, trieToComm_mulSparse, trieToComm_D_sparse]
  have h1 : trieToComm (BinTrie.singleZ [] 1) = csOne := by
    rw [trieToComm_singleZ]
    funext v; simp only [List.count_nil, csSingle, csOne, one_mul]
    have h0 : (v = ![0, 0]) ↔ (v = 0) := by
      constructor
      · intro h; subst h; funext c; fin_cases c <;> rfl
      · intro h; subst h; funext c; fin_cases c <;> rfl
    simp only [h0]
  rw [h1]
  have hsub : ∀ F : CommSeries (Fin 2), csSub csOne (csSub csOne F) = F := by
    intro F; funext v; simp only [csSub]; ring
  rw [hsub]
  change csMul P'_comm (csMul (csD (α := Fin 2)) Q'_comm) =
    csMul (csD (α := Fin 2)) (csMul P'_comm Q'_comm)
  rw [← csMul_assoc, csMul_comm P'_comm (csD (α := Fin 2)), csMul_assoc]

theorem treeExcess_E_eq : treeExcess E_finset = T_comm := by
  apply csMul_left_cancel_of_const_one (P := csD (α := Fin 2)) csD_zero_eq_one
  rw [csD_mul_treeExcess, ← E_comm_eq_csHist, one_sub_E_comm]

theorem treeExcess_E_pow2_eq :
    treeExcess (codePowFinset E_finset 2) = csMul T_comm (csAdd csOne E_comm) := by
  apply csMul_left_cancel_of_const_one (P := csD (α := Fin 2)) csD_zero_eq_one
  rw [csD_mul_treeExcess, csHist_codePowFinset E_finset E_isCode 2, ← E_comm_eq_csHist]
  rw [← csMul_assoc, ← one_sub_E_comm, csSub_mul, csOne_mul, csMul_add, csMul_one]
  have hpow2 : csPow E_comm 2 = csMul E_comm E_comm := by
    simp [csPow, csMul_one]
  rw [hpow2]
  funext v; simp only [csAdd, csSub]; ring

def P'_grid : List (List ℤ) := p2OfBiv (bivOfTrie P'_trie)
def Q'_grid : List (List ℤ) := p2OfBiv (bivOfTrie Q'_trie)
def T_grid : List (List ℤ) := p2Mul P'_grid Q'_grid
def D_grid : List (List ℤ) := [[1, -1], [-1]]
def G_grid : List (List ℤ) := p2Sub [[2]] (p2Mul D_grid T_grid)
def TG_grid : List (List ℤ) := p2Mul T_grid G_grid

theorem p2Get_D_grid : p2Get D_grid = csD (α := Fin 2) := by
  funext v
  unfold p2Get D_grid csD p1Get
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have hv : v = 0 := by funext c; fin_cases c <;> simp [h0, h1]
      subst hv; rfl
    · by_cases h11 : v 1 = 1
      · have hv0 : v ≠ 0 := fun h => h1 (by rw [h]; rfl)
        have hex : ∃ c : Fin 2, v = Pi.single c 1 :=
          ⟨1, by funext c; fin_cases c <;> simp [h0, h11]⟩
        simp [h0, h11, hv0, hex]
      · have hv0 : v ≠ 0 := fun h => h1 (by rw [h]; rfl)
        have hnex : ¬ ∃ c : Fin 2, v = Pi.single c 1 := by
          rintro ⟨c, rfl⟩; fin_cases c <;> simp at h0 h1 h11
        have hnone : ([1, -1] : List ℤ)[v 1]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [h0, hv0, hnex, List.getD_eq_getElem?_getD, hnone]
  · by_cases h01 : v 0 = 1
    · by_cases h1 : v 1 = 0
      · have hv0 : v ≠ 0 := fun h => h0 (by rw [h]; rfl)
        have hex : ∃ c : Fin 2, v = Pi.single c 1 :=
          ⟨0, by funext c; fin_cases c <;> simp [h01, h1]⟩
        simp [h01, h1, hv0, hex]
      · have hv0 : v ≠ 0 := fun h => h0 (by rw [h]; rfl)
        have hnex : ¬ ∃ c : Fin 2, v = Pi.single c 1 := by
          rintro ⟨c, rfl⟩; fin_cases c <;> simp at h0 h01 h1
        have hnone : ([-1] : List ℤ)[v 1]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [h01, hv0, hnex, List.getD_eq_getElem?_getD, hnone]
    · have hv0 : v ≠ 0 := fun h => h0 (by rw [h]; rfl)
      have hnex : ¬ ∃ c : Fin 2, v = Pi.single c 1 := by
        rintro ⟨c, rfl⟩; fin_cases c <;> simp at h0 h01
      have hnone : ([[1, -1], [-1]] : List (List ℤ))[v 0]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [hv0, hnex, List.getD_eq_getElem?_getD, hnone]

theorem p2Get_T_grid : p2Get T_grid = T_comm := by
  rw [T_grid, p2Get_p2Mul, P'_grid, Q'_grid, p2Get_p2OfBiv, p2Get_p2OfBiv,
    bivEval_bivOfTrie, bivEval_bivOfTrie]
  rfl

theorem p2Get_G_grid : p2Get G_grid = csAdd csOne E_comm := by
  rw [G_grid, p2Get_p2Sub, p2Get_p2Mul, p2Get_D_grid, p2Get_T_grid, ← one_sub_E_comm]
  funext v
  have h2 : p2Get [[2]] v = 2 * csOne (α := Fin 2) v := by
    unfold p2Get p1Get csOne
    by_cases h0 : v = 0
    · subst h0; rfl
    · simp only [h0, ite_false, mul_zero]
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h1 => h0 (by funext c; fin_cases c <;> simp [hv0, h1])
        have hnone : ([2] : List ℤ)[v 1]? = none := List.getElem?_eq_none (by simp; omega)
        simp [hv0, List.getD_eq_getElem?_getD, hnone]
      · have hnone : ([[2]] : List (List ℤ))[v 0]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [List.getD_eq_getElem?_getD, hnone]
  simp only [csSub, csAdd, h2]
  ring

theorem p2Get_TG_grid : p2Get TG_grid = treeExcess (codePowFinset E_finset 2) := by
  rw [TG_grid, p2Get_p2Mul, p2Get_T_grid, p2Get_G_grid, treeExcess_E_pow2_eq]

theorem treeExcess_E_5_4 : treeExcess E_finset ![5, 4] = -1 := by
  rw [treeExcess_E_eq, ← p2Get_T_grid]
  decide

/-- Unique negative coefficient of `T = P' Q'` is `-1` at `(5, 4)`. -/
theorem T_grid_unique_neg :
    (List.range T_grid.length).all (fun i =>
      let row := T_grid.getD i []
      (List.range row.length).all (fun j =>
        let c := row.getD j 0
        if i = 5 ∧ j = 4 then decide (c = -1) else decide (0 ≤ c))) = true := by
  decide

theorem E_not_commutativelyPrefix : ¬ IsCommutativelyPrefix (E_finset : Set (List (Fin 2))) := by
  intro hcp
  have hall := (prefix_tree_criterion E_finset E_nonempty).mp hcp
  have hge := hall ![5, 4]
  have hneg := treeExcess_E_5_4
  omega

theorem TG_grid_all_nonneg :
    TG_grid.all (fun row => row.all fun c => decide (0 ≤ c)) = true := by
  decide

theorem treeExcess_E_pow2_nonneg (v : Fin 2 → ℕ) :
    0 ≤ treeExcess (codePowFinset E_finset 2) v := by
  rw [← p2Get_TG_grid]
  exact p2Get_nonneg_of_all TG_grid TG_grid_all_nonneg v

private theorem codePowFinset_nonempty_of_nonempty {α : Type*} [DecidableEq α]
    (Y : Finset (List α)) (hY : ∀ w ∈ Y, w ≠ []) (r : ℕ) (hr : r ≠ 0) :
    ∀ w ∈ codePowFinset Y r, w ≠ [] := by
  intro w hw
  have hw' : w ∈ codePow (Y : Set (List α)) r := by
    rw [← codePowFinset_coe]
    exact Finset.mem_coe.mpr hw
  rcases hw' with ⟨l, hlen, hl, rfl⟩
  cases l with
  | nil => simp at hlen; exact absurd hlen.symm hr
  | cons u us =>
    intro hfl
    exact hY u (hl u List.mem_cons_self) (List.append_eq_nil_iff.mp hfl).1

theorem E_pow2_commutativelyPrefix :
    IsCommutativelyPrefix (codePow (E_finset : Set (List (Fin 2))) 2) := by
  rw [← codePowFinset_coe]
  exact (prefix_tree_criterion (codePowFinset E_finset 2)
    (codePowFinset_nonempty_of_nonempty E_finset E_nonempty 2 (by decide))).mpr
    treeExcess_E_pow2_nonneg

def gridCountNZ (P : List (List ℤ)) : ℕ :=
  (P.map fun row => (row.filter fun c => decide (c ≠ 0)).length).sum

def sec7ColVals (i : ℕ) : List ℤ :=
  let row := G_grid.getD i []
  (List.range row.length).filterMap fun j =>
    if row.getD j 0 ≠ 0 then some (p1Get (TG_grid.getD (5 + i) []) (4 + j)) else none

def sec7ColMin (vals : List ℤ) : ℤ :=
  match vals with
  | [] => 0
  | x :: xs => xs.foldl min x

theorem sec7_G_support_card : gridCountNZ G_grid = 94 := by
  decide

theorem sec7_TG_support_card : gridCountNZ TG_grid = 417 := by
  decide

theorem sec7_col_counts :
    ((List.range 14).map fun i => (sec7ColVals i).length) =
      [2, 2, 9, 10, 11, 10, 9, 10, 10, 7, 6, 4, 3, 1] := by
  decide

theorem sec7_col_mins :
    ((List.range 14).map fun i => sec7ColMin (sec7ColVals i)) =
      [68, 176, 124, 64, 164, 103, 135, 58, 56, 42, 36, 210, 162, 109] := by
  decide

/-- Section 7 quantitative verification: `G` has `94` support pairs, `T G` has `417` nonzero
entries, and the `14` columns `(5 + i, 4 + j)` for `(i, j) ∈ supp(G)` match the exact counts
`[2, 2, 9, 10, 11, 10, 9, 10, 10, 7, 6, 4, 3, 1]` and minima
`[68, 176, 124, 64, 164, 103, 135, 58, 56, 42, 36, 210, 162, 109]`. -/
theorem sec7_quantitative_table :
    gridCountNZ G_grid = 94 ∧
    gridCountNZ TG_grid = 417 ∧
    ((List.range 14).map fun i => (sec7ColVals i).length) =
      [2, 2, 9, 10, 11, 10, 9, 10, 10, 7, 6, 4, 3, 1] ∧
    ((List.range 14).map fun i => sec7ColMin (sec7ColVals i)) =
      [68, 176, 124, 64, 164, 103, 135, 58, 56, 42, 36, 210, 162, 109] :=
  ⟨sec7_G_support_card, sec7_TG_support_card, sec7_col_counts, sec7_col_mins⟩

theorem theorem_2_complete_binary_code_square_prefix_proof :
    ∃ E : Finset (List (Fin 2)),
      IsCompleteCode (E : Set (List (Fin 2))) ∧
      ¬ IsCommutativelyPrefix (E : Set (List (Fin 2))) ∧
      IsCommutativelyPrefix (codePow (E : Set (List (Fin 2))) 2) :=
  ⟨E_finset, E_isComplete, E_not_commutativelyPrefix, E_pow2_commutativelyPrefix⟩

theorem theorem_2_explicit_307_properties_proof :
    ∃ E : Finset (List (Fin 2)),
      IsCompleteCode (E : Set (List (Fin 2))) ∧
      IsMaximalCode (E : Set (List (Fin 2))) ∧
      E.card = 307 ∧
      (∀ w ∈ E, w.length ≤ 21) ∧
      (∃ w ∈ E, w.length = 21) ∧
      (∑ w ∈ E, 2 ^ (21 - w.length) = 2 ^ 21) ∧
      treeExcess E ![5, 4] = -1 ∧
      ¬ IsCommutativelyPrefix (E : Set (List (Fin 2))) ∧
      (∀ v : Fin 2 → ℕ, 0 ≤ treeExcess (codePowFinset E 2) v) ∧
      IsCommutativelyPrefix (codePow (E : Set (List (Fin 2))) 2) :=
  ⟨E_finset, E_isComplete, E_isMaximal, E_card, E_len_le, E_has_len_21, E_kraft_eq,
    treeExcess_E_5_4, E_not_commutativelyPrefix, treeExcess_E_pow2_nonneg,
    E_pow2_commutativelyPrefix⟩

end CommutativePrefixPowers
