module

public import CommutativePrefixPowers.PrefixTree
public import CommutativePrefixPowers.TernaryExample
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Sections 5–6: Commutative bridge, persistent obstruction for all powers, and `X₀` comparison

This module proves:
1. The exact commutative bridge `trieToComm` and deduplicated bivariate polynomial evaluator
   `BivPoly` for kernel-decidable finite commutative identities and nonnegativity checks.
2. The Section 6 weight filtration `w(a^i b^j) = i - 2j` and weight-slice multiplication lemma.
3. Equation (3) for `[z] B_r` and the boxed formula
   `treeExcess (codePowFinset X_finset r) ![8 * r - 2, 3 * r, 1] = -1` for every `r ≥ 1`,
   along with the Section 5 concrete check at `r = 1`, `(6, 3, 1)` (`840` vs `841`).
4. **Theorem 1** (`theorem_1_no_commutatively_prefix_power`) and supercode persistence
   (`theorem_1_obstruction_and_extensions`).
5. The Section 6 uniform right-part comparison (`section_6_uniform_right_part_comparison`:
   `X₀` has `331` words and is already commutatively prefix, hence every `X₀^r` is) and the
   probability-simplex second-order vanishing identities.
-/

namespace CommutativePrefixPowers

open Polynomial

/-! ### 1. Commutative image of a `BinTrie ℤ` and finite `BivPoly` evaluation -/

def csSingle {α : Type*} [Fintype α] [DecidableEq α] (u : α → ℕ) : CommSeries α :=
  fun v => if v = u then 1 else 0

theorem csMul_csSingle {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℕ) (F : CommSeries α) (v : α → ℕ) :
    csMul (csSingle u) F v =
      if ∀ c : α, u c ≤ v c then F (fun c => v c - u c) else 0 := by
  unfold csMul csSingle
  by_cases hle : ∀ c : α, u c ≤ v c
  · simp only [hle]
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (mem_boxFinset.mpr hle) h
  · simp only [hle, ite_false]
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ u := fun h => hle (h ▸ mem_boxFinset.mp hx)
    simp [hne]

theorem csSingle_add {α : Type*} [Fintype α] [DecidableEq α] (u₁ u₂ : α → ℕ) :
    csMul (csSingle u₁) (csSingle u₂) = csSingle (fun c => u₁ c + u₂ c) := by
  funext v
  rw [csMul_csSingle]
  unfold csSingle
  by_cases hv : v = fun c => u₁ c + u₂ c
  · subst hv
    have hle : ∀ c, u₁ c ≤ u₁ c + u₂ c := fun c => Nat.le_add_right _ _
    simp only [hle, ite_true]
    simp
  · simp only [hv, ite_false]
    split_ifs with hle hsub
    · exfalso
      apply hv
      funext c
      have h1 := congrFun hsub c
      have h2 := hle c
      omega
    · rfl
    · rfl

theorem csSingle_zero {α : Type*} [Fintype α] [DecidableEq α] :
    csSingle (0 : α → ℕ) = csOne := rfl

def trieToCommAux (a b : ℕ) : BinTrie ℤ → CommSeries (Fin 2)
  | .leaf => fun _ => 0
  | .node val l r => fun v =>
    (if v 0 = a ∧ v 1 = b then val else 0) +
      trieToCommAux (a + 1) b l v +
      trieToCommAux a (b + 1) r v

def trieToComm (t : BinTrie ℤ) : CommSeries (Fin 2) :=
  trieToCommAux 0 0 t

theorem trieToCommAux_addZ (a b : ℕ) (t₁ t₂ : BinTrie ℤ) (v : Fin 2 → ℕ) :
    trieToCommAux a b (BinTrie.addZ t₁ t₂) v =
      trieToCommAux a b t₁ v + trieToCommAux a b t₂ v := by
  induction t₁ generalizing a b t₂ with
  | leaf => simp [BinTrie.addZ, trieToCommAux]
  | node v₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf => simp [BinTrie.addZ, trieToCommAux]
    | node v₂ l₂ r₂ =>
      simp only [BinTrie.addZ, trieToCommAux, ihl, ihr]
      split_ifs <;> ring

theorem trieToCommAux_negZ (a b : ℕ) (t : BinTrie ℤ) (v : Fin 2 → ℕ) :
    trieToCommAux a b (BinTrie.negZ t) v = -trieToCommAux a b t v := by
  induction t generalizing a b with
  | leaf => simp [BinTrie.negZ, trieToCommAux]
  | node val l r ihl ihr =>
    simp only [BinTrie.negZ, trieToCommAux, ihl, ihr]
    split_ifs <;> ring

theorem trieToCommAux_subZ (a b : ℕ) (t₁ t₂ : BinTrie ℤ) (v : Fin 2 → ℕ) :
    trieToCommAux a b (BinTrie.subZ t₁ t₂) v =
      trieToCommAux a b t₁ v - trieToCommAux a b t₂ v := by
  rw [BinTrie.subZ, trieToCommAux_addZ, trieToCommAux_negZ, sub_eq_add_neg]

theorem trieToCommAux_scaleZ (a b : ℕ) (k : ℤ) (t : BinTrie ℤ) (v : Fin 2 → ℕ) :
    trieToCommAux a b (BinTrie.scaleZ k t) v = k * trieToCommAux a b t v := by
  induction t generalizing a b with
  | leaf => simp [BinTrie.scaleZ, trieToCommAux]
  | node val l r ihl ihr =>
    simp only [BinTrie.scaleZ, trieToCommAux, ihl, ihr]
    split_ifs <;> ring

theorem trieToCommAux_shiftZ (a b : ℕ) (u : List (Fin 2)) (t : BinTrie ℤ) (v : Fin 2 → ℕ) :
    trieToCommAux a b (BinTrie.shiftZ u t) v =
      trieToCommAux (a + u.count 0) (b + u.count 1) t v := by
  induction u generalizing a b with
  | nil => simp [BinTrie.shiftZ]
  | cons c cs ih =>
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · simp only [BinTrie.shiftZ, ite_true, trieToCommAux, ite_self, zero_add, add_zero,
        List.count_cons_self, List.count_cons, show (0 : Fin 2) ≠ 1 by decide, beq_iff_eq,
        ite_false]
      rw [ih (a + 1) b]
      congr 1; omega
    · simp only [BinTrie.shiftZ, show (1 : Fin 2) ≠ 0 by decide, ite_false, trieToCommAux,
        ite_self, zero_add, List.count_cons_self, List.count_cons, beq_iff_eq, add_zero]
      rw [ih a (b + 1)]
      have hb : b + 1 + cs.count 1 = b + (cs.count 1 + 1) := by omega
      rw [hb]

theorem trieToCommAux_eq_csMul (a b : ℕ) (t : BinTrie ℤ) :
    trieToCommAux a b t = csMul (csSingle ![a, b]) (trieToComm t) := by
  funext v
  rw [csMul_csSingle]
  have hgen : ∀ (a b : ℕ) (t : BinTrie ℤ) (v : Fin 2 → ℕ),
      trieToCommAux a b t v =
        if a ≤ v 0 ∧ b ≤ v 1 then trieToCommAux 0 0 t ![v 0 - a, v 1 - b] else 0 := by
    intro a b t
    induction t generalizing a b with
    | leaf => intro v; simp [trieToCommAux]
    | node val l r ihl ihr =>
      intro v
      simp only [trieToCommAux]
      rw [ihl (a + 1) b v, ihr a (b + 1) v, ihl 1 0 ![v 0 - a, v 1 - b], ihr 0 1 ![v 0 - a, v 1 - b]]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hab : a ≤ v 0 ∧ b ≤ v 1
      · simp only [hab]
        have h0 : (v 0 = a ∧ v 1 = b) ↔ (v 0 - a = 0 ∧ v 1 - b = 0) := by omega
        have hl_vec : (![v 0 - (a + 1), v 1 - b] : Fin 2 → ℕ) = ![v 0 - a - 1, v 1 - b - 0] := by
          funext c; fin_cases c
          · simp; omega
          · simp
        have hr_vec : (![v 0 - a, v 1 - (b + 1)] : Fin 2 → ℕ) = ![v 0 - a - 0, v 1 - b - 1] := by
          funext c; fin_cases c
          · simp
          · simp; omega
        have hl_c : (a + 1 ≤ v 0) ↔ (1 ≤ v 0 - a) := by omega
        have hr_c : (b + 1 ≤ v 1) ↔ (1 ≤ v 1 - b) := by omega
        simp only [h0, hl_c, hr_c, hl_vec, hr_vec, Nat.zero_le, and_true, true_and, ite_true]
        by_cases c1 : v 0 - a = 0 ∧ v 1 - b = 0 <;>
          by_cases c2 : 1 ≤ v 0 - a <;>
          by_cases c3 : 1 ≤ v 1 - b <;>
          simp [c1, c2, c3]
      · simp only [hab, ite_false]
        have h1 : ¬ (v 0 = a ∧ v 1 = b) := by omega
        have h2 : ¬ (a + 1 ≤ v 0 ∧ b ≤ v 1) := by omega
        have h3 : ¬ (a ≤ v 0 ∧ b + 1 ≤ v 1) := by omega
        simp only [h1, h2, h3, ite_false, add_zero]
  rw [hgen a b t v]
  have hcond : (∀ c : Fin 2, (![a, b] : Fin 2 → ℕ) c ≤ v c) ↔ (a ≤ v 0 ∧ b ≤ v 1) := by
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · intro h c; fin_cases c
      · exact h.1
      · exact h.2
  have hvec : (fun c : Fin 2 => v c - (![a, b] : Fin 2 → ℕ) c) = ![v 0 - a, v 1 - b] := by
    funext c; fin_cases c <;> rfl
  simp only [hcond, hvec, trieToComm]

theorem trieToComm_addZ (t₁ t₂ : BinTrie ℤ) :
    trieToComm (BinTrie.addZ t₁ t₂) = csAdd (trieToComm t₁) (trieToComm t₂) := by
  funext v; exact trieToCommAux_addZ 0 0 t₁ t₂ v

theorem trieToComm_subZ (t₁ t₂ : BinTrie ℤ) :
    trieToComm (BinTrie.subZ t₁ t₂) = csSub (trieToComm t₁) (trieToComm t₂) := by
  funext v; exact trieToCommAux_subZ 0 0 t₁ t₂ v

theorem trieToComm_shiftZ (u : List (Fin 2)) (t : BinTrie ℤ) :
    trieToComm (BinTrie.shiftZ u t) = csMul (csSingle ![u.count 0, u.count 1]) (trieToComm t) := by
  rw [trieToComm, ← trieToCommAux_eq_csMul]
  funext v
  simpa using trieToCommAux_shiftZ 0 0 u t v

theorem trieToComm_singleZ (u : List (Fin 2)) (k : ℤ) :
    trieToComm (BinTrie.singleZ u k) = fun v => k * csSingle ![u.count 0, u.count 1] v := by
  funext v
  unfold BinTrie.singleZ trieToComm
  rw [trieToCommAux_shiftZ]
  simp only [zero_add, trieToCommAux, add_zero, csSingle]
  have hiff : (v 0 = u.count 0 ∧ v 1 = u.count 1) ↔ v = ![u.count 0, u.count 1] := by
    constructor
    · intro h; funext c; fin_cases c
      · exact h.1
      · exact h.2
    · intro h; subst h; simp
  simp only [hiff]
  split_ifs <;> ring

theorem trieToComm_mulSparse (l : List (List (Fin 2) × ℤ)) (t : BinTrie ℤ) :
    trieToComm (BinTrie.mulSparse l t) =
      csMul (trieToComm (BinTrie.ofSparse l)) (trieToComm t) := by
  have haux : ∀ (acc₁ acc₂ : BinTrie ℤ) (ms : List (List (Fin 2) × ℤ)),
      trieToComm acc₁ = csMul (trieToComm acc₂) (trieToComm t) →
      trieToComm (ms.foldl (fun a p => BinTrie.addZ a (BinTrie.shiftZ p.1 (BinTrie.scaleZ p.2 t))) acc₁) =
      csMul (trieToComm (ms.foldl (fun a p => BinTrie.addZ a (BinTrie.singleZ p.1 p.2)) acc₂)) (trieToComm t) := by
    intro acc₁ acc₂ ms
    induction ms generalizing acc₁ acc₂ with
    | nil => intro h; exact h
    | cons p ps ih =>
      intro h
      simp only [List.foldl_cons]
      apply ih
      rw [trieToComm_addZ, trieToComm_addZ, csAdd_mul, h]
      congr 1
      rw [trieToComm_shiftZ, trieToComm_singleZ]
      funext v
      unfold csMul
      apply Finset.sum_congr rfl
      intro u _
      have hsc : trieToComm (BinTrie.scaleZ p.2 t) (fun c => v c - u c) =
          p.2 * trieToComm t (fun c => v c - u c) := trieToCommAux_scaleZ 0 0 p.2 t _
      rw [hsc]; ring
  apply haux .leaf .leaf l
  funext v
  simp [trieToComm, trieToCommAux, csMul]

theorem trieToComm_D_sparse :
    trieToComm (BinTrie.ofSparse D_sparse) = csD (α := Fin 2) := by
  funext v
  unfold D_sparse BinTrie.ofSparse
  simp only [List.foldl_cons, List.foldl_nil]
  rw [trieToComm_addZ, trieToComm_addZ, trieToComm_addZ,
    trieToComm_singleZ, trieToComm_singleZ, trieToComm_singleZ]
  unfold csAdd csSingle csD
  have hleaf : trieToComm .leaf v = 0 := rfl
  rw [hleaf]
  have hv0 : v = ![0, 0] ↔ v = 0 := by
    constructor
    · intro h; subst h; funext c; fin_cases c <;> rfl
    · intro h; subst h; funext c; fin_cases c <;> rfl
  have hv1 : v = ![1, 0] ↔ v = Pi.single (0 : Fin 2) 1 := by
    constructor
    · intro h; subst h; funext c; fin_cases c <;> rfl
    · intro h; subst h; funext c; fin_cases c <;> rfl
  have hv2 : v = ![0, 1] ↔ v = Pi.single (1 : Fin 2) 1 := by
    constructor
    · intro h; subst h; funext c; fin_cases c <;> rfl
    · intro h; subst h; funext c; fin_cases c <;> rfl
  have hex : (∃ c : Fin 2, v = Pi.single c 1) ↔ (v = ![1, 0] ∨ v = ![0, 1]) := by
    constructor
    · rintro ⟨c, rfl⟩; fin_cases c
      · left; exact hv1.mpr rfl
      · right; exact hv2.mpr rfl
    · rintro (h | h)
      · exact ⟨0, hv1.mp h⟩
      · exact ⟨1, hv2.mp h⟩
  simp only [List.count_nil, List.count_cons_self, List.count_cons,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, beq_iff_eq, ite_false,
    add_zero, zero_add, hv0, hex]
  by_cases h0 : v = 0
  · subst h0
    have h1 : (0 : Fin 2 → ℕ) ≠ ![1, 0] := by intro h; have := congrFun h 0; simp at this
    have h2 : (0 : Fin 2 → ℕ) ≠ ![0, 1] := by intro h; have := congrFun h 1; simp at this
    simp [h1, h2]
  · by_cases h1 : v = ![1, 0]
    · subst h1
      have h2 : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by intro h; have := congrFun h 0; simp at this
      simp [h0, h2]
    · by_cases h2 : v = ![0, 1]
      · subst h2; simp [h0, h1]
      · simp [h0, h1, h2]

theorem trieToComm_eq_csHist_of_bit (t : BinTrie ℤ)
    (hbit : BinTrie.allZ (fun k => decide (k = 0 ∨ k = 1)) t = true) :
    trieToComm t = csHist t.supportList.toFinset := by
  have hgen : ∀ (a b : ℕ) (t : BinTrie ℤ),
      BinTrie.allZ (fun k => decide (k = 0 ∨ k = 1)) t = true →
      ∀ v : Fin 2 → ℕ,
        trieToCommAux a b t v =
          ((t.supportList.filter fun w => v 0 = a + w.count 0 ∧ v 1 = b + w.count 1).length : ℤ) := by
    intro a b t
    induction t generalizing a b with
    | leaf => intro _ v; simp [trieToCommAux, BinTrie.supportList]
    | node val l r ihl ihr =>
      intro hbt v
      simp only [BinTrie.allZ, Bool.and_eq_true] at hbt
      have hval : val = 0 ∨ val = 1 := of_decide_eq_true hbt.1.1
      simp only [trieToCommAux, BinTrie.supportList, List.filter_append, List.length_append,
        Nat.cast_add, List.filter_map, List.length_map]
      rw [ihl (a + 1) b hbt.1.2 v, ihr a (b + 1) hbt.2 v]
      have hfl : (l.supportList.filter
            ((fun w => decide (v 0 = a + w.count 0 ∧ v 1 = b + w.count 1)) ∘ List.cons 0)) =
          l.supportList.filter (fun w => decide (v 0 = a + 1 + w.count 0 ∧ v 1 = b + w.count 1)) := by
        apply List.filter_congr
        intro w _
        simp only [Function.comp_apply, List.count_cons_self, List.count_cons,
          show (0 : Fin 2) ≠ 1 by decide, beq_iff_eq, ite_false, add_zero, decide_eq_decide]
        omega
      have hfr : (r.supportList.filter
            ((fun w => decide (v 0 = a + w.count 0 ∧ v 1 = b + w.count 1)) ∘ List.cons 1)) =
          r.supportList.filter (fun w => decide (v 0 = a + w.count 0 ∧ v 1 = b + 1 + w.count 1)) := by
        apply List.filter_congr
        intro w _
        simp only [Function.comp_apply, List.count_cons_self, List.count_cons,
          show (1 : Fin 2) ≠ 0 by decide, beq_iff_eq, ite_false, add_zero, decide_eq_decide]
        omega
      rw [hfl, hfr]
      congr 1; congr 1
      rcases hval with rfl | rfl
      · simp
      · by_cases h : v 0 = a ∧ v 1 = b <;> simp [h]
  funext v
  rw [trieToComm, hgen 0 0 t hbit v]
  unfold csHist
  congr 1
  have hnd : t.supportList.Nodup := BinTrie.nodup_supportList t
  have hfilt_nd : (t.supportList.filter fun w => v 0 = 0 + w.count 0 ∧ v 1 = 0 + w.count 1).Nodup :=
    hnd.filter _
  rw [← List.toFinset_card_of_nodup hfilt_nd]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq, zero_add]
  constructor
  · rintro ⟨hw, h0, h1⟩
    refine ⟨hw, fun c => ?_⟩
    fin_cases c
    · exact h0.symm
    · exact h1.symm
  · rintro ⟨hw, hc⟩
    exact ⟨hw, (hc 0).symm, (hc 1).symm⟩

/-! ### 2. Deduplicated bivariate polynomial table (`BivPoly`) for kernel `decide` checks -/

abbrev BivPoly := List ((ℕ × ℕ) × ℤ)

def bivInsert (i j : ℕ) (k : ℤ) : BivPoly → BivPoly
  | [] => if k = 0 then [] else [((i, j), k)]
  | ((a, b), c) :: rest =>
    if a = i ∧ b = j then
      if c + k = 0 then rest else ((a, b), c + k) :: rest
    else ((a, b), c) :: bivInsert i j k rest

def bivAddAux (p : BivPoly) : BivPoly → BivPoly
  | [] => p
  | ((i, j), k) :: rest => bivAddAux (bivInsert i j k p) rest

def bivMul (p q : BivPoly) : BivPoly :=
  p.foldl (fun acc x => q.foldl (fun acc' y =>
    bivInsert (x.1.1 + y.1.1) (x.1.2 + y.1.2) (x.2 * y.2) acc') acc) []

def bivOfTrieAux (a b : ℕ) (acc : BivPoly) : BinTrie ℤ → BivPoly
  | .leaf => acc
  | .node val l r =>
    let acc1 := if val = 0 then acc else bivInsert a b val acc
    let acc2 := bivOfTrieAux (a + 1) b acc1 l
    bivOfTrieAux a (b + 1) acc2 r

def bivOfTrie (t : BinTrie ℤ) : BivPoly :=
  bivOfTrieAux 0 0 [] t

def bivEval (p : BivPoly) : CommSeries (Fin 2) :=
  fun v => (p.map fun x => if v 0 = x.1.1 ∧ v 1 = x.1.2 then x.2 else 0).sum

theorem bivEval_bivInsert (i j : ℕ) (k : ℤ) (p : BivPoly) (v : Fin 2 → ℕ) :
    bivEval (bivInsert i j k p) v =
      bivEval p v + if v 0 = i ∧ v 1 = j then k else 0 := by
  induction p with
  | nil =>
    unfold bivInsert bivEval
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  | cons x rest ih =>
    rcases x with ⟨⟨a, b⟩, c⟩
    unfold bivInsert bivEval
    by_cases hab : a = i ∧ b = j
    · rcases hab with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      by_cases hck : c + k = 0
      · simp only [hck, ite_true, List.map_cons, List.sum_cons]
        by_cases hv : v 0 = a ∧ v 1 = b
        · simp only [hv, and_self, ite_true]; linarith
        · simp [hv]
      · simp only [hck, ite_false, List.map_cons, List.sum_cons]
        by_cases hv : v 0 = a ∧ v 1 = b
        · simp only [hv, and_self, ite_true]; ring
        · simp [hv]
    · simp only [hab, ite_false, List.map_cons, List.sum_cons]
      have ih' : bivEval (bivInsert i j k rest) v =
          bivEval rest v + if v 0 = i ∧ v 1 = j then k else 0 := ih
      unfold bivEval at ih'
      linarith

theorem bivEval_ofTrieAux (a b : ℕ) (acc : BivPoly) (t : BinTrie ℤ) (v : Fin 2 → ℕ) :
    bivEval (bivOfTrieAux a b acc t) v = bivEval acc v + trieToCommAux a b t v := by
  induction t generalizing a b acc with
  | leaf => simp [bivOfTrieAux, trieToCommAux]
  | node val l r ihl ihr =>
    simp only [bivOfTrieAux, trieToCommAux]
    rw [ihr, ihl]
    by_cases hv : val = 0
    · subst hv; simp; ring
    · simp only [hv, ite_false, bivEval_bivInsert]; ring

theorem bivEval_bivOfTrie (t : BinTrie ℤ) :
    bivEval (bivOfTrie t) = trieToComm t := by
  funext v
  simpa [bivOfTrie, bivEval, trieToComm] using bivEval_ofTrieAux 0 0 [] t v

theorem bivEval_bivMul (p q : BivPoly) :
    bivEval (bivMul p q) = csMul (bivEval p) (bivEval q) := by
  have hinner : ∀ (acc : BivPoly) (x : (ℕ × ℕ) × ℤ) (qs : BivPoly) (v : Fin 2 → ℕ),
      bivEval (qs.foldl (fun a y => bivInsert (x.1.1 + y.1.1) (x.1.2 + y.1.2) (x.2 * y.2) a) acc) v =
      bivEval acc v +
        (qs.map fun y => if v 0 = x.1.1 + y.1.1 ∧ v 1 = x.1.2 + y.1.2 then x.2 * y.2 else 0).sum := by
    intro acc x qs v
    induction qs generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, bivEval_bivInsert]
      ring
  have houter : ∀ (acc : BivPoly) (ps : BivPoly) (v : Fin 2 → ℕ),
      bivEval (ps.foldl (fun a x => q.foldl (fun a' y =>
        bivInsert (x.1.1 + y.1.1) (x.1.2 + y.1.2) (x.2 * y.2) a') a) acc) v =
      bivEval acc v +
        (ps.map fun x => (q.map fun y =>
          if v 0 = x.1.1 + y.1.1 ∧ v 1 = x.1.2 + y.1.2 then x.2 * y.2 else 0).sum).sum := by
    intro acc ps v
    induction ps generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hinner]
      ring
  funext v
  rw [bivMul, houter [] p v]
  simp only [bivEval, List.map_nil, List.sum_nil, zero_add]
  unfold csMul bivEval
  have hswap : ∀ (ps : BivPoly),
      (∑ u ∈ boxFinset v,
        (ps.map fun x => if u 0 = x.1.1 ∧ u 1 = x.1.2 then x.2 else 0).sum *
        (q.map fun y => if v 0 - u 0 = y.1.1 ∧ v 1 - u 1 = y.1.2 then y.2 else 0).sum) =
      (ps.map fun x => (q.map fun y =>
        if v 0 = x.1.1 + y.1.1 ∧ v 1 = x.1.2 + y.1.2 then x.2 * y.2 else 0).sum).sum := by
    intro ps
    induction ps with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      congr 1
      by_cases hx : x.1.1 ≤ v 0 ∧ x.1.2 ≤ v 1
      · let u₀ : Fin 2 → ℕ := ![x.1.1, x.1.2]
        have hu₀ : u₀ ∈ boxFinset v := mem_boxFinset.mpr fun c => by
          fin_cases c
          · exact hx.1
          · exact hx.2
        rw [Finset.sum_eq_single u₀]
        · simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, and_self, ite_true]
          have hmul : ∀ (qs : BivPoly),
              x.2 * (qs.map fun y => if v 0 - x.1.1 = y.1.1 ∧ v 1 - x.1.2 = y.1.2 then y.2 else 0).sum =
              (qs.map fun y => if v 0 = x.1.1 + y.1.1 ∧ v 1 = x.1.2 + y.1.2 then x.2 * y.2 else 0).sum := by
            intro qs
            induction qs with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.map_cons, List.sum_cons, mul_add, ihy]
              congr 1
              have hiff : (v 0 - x.1.1 = y.1.1 ∧ v 1 - x.1.2 = y.1.2) ↔
                  (v 0 = x.1.1 + y.1.1 ∧ v 1 = x.1.2 + y.1.2) := by omega
              simp only [hiff]; split_ifs <;> ring
          exact hmul q
        · intro u _ hne
          have hne' : ¬ (u 0 = x.1.1 ∧ u 1 = x.1.2) := by
            intro h; apply hne; funext c; fin_cases c
            · exact h.1
            · exact h.2
          simp [hne']
        · intro h; exact absurd hu₀ h
      · have h0 : (∑ u ∈ boxFinset v,
            (if u 0 = x.1.1 ∧ u 1 = x.1.2 then x.2 else 0) *
            (q.map fun y => if v 0 - u 0 = y.1.1 ∧ v 1 - u 1 = y.1.2 then y.2 else 0).sum) = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          have hle := mem_boxFinset.mp hu
          have hle0 := hle 0
          have hle1 := hle 1
          have hne : ¬ (u 0 = x.1.1 ∧ u 1 = x.1.2) := by omega
          simp [hne]
        rw [h0]
        symm
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
        have hne : ¬ (v 0 = x.1.1 + y.1.1 ∧ v 1 = x.1.2 + y.1.2) := by omega
        simp [hne]
  exact (hswap p).symm

theorem bivEval_nonneg_of_all (p : BivPoly)
    (hall : p.all (fun x => decide (0 ≤ x.2)) = true) (v : Fin 2 → ℕ) :
    0 ≤ bivEval p v := by
  unfold bivEval
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hx : 0 ≤ x.2 := of_decide_eq_true hall.1
    have hxs := ih hall.2
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> linarith

/-! ### 3. Section 6 weight filtration `w(a^i b^j) = i - 2j` -/

/-- A bivariate series `F` has weight at most `M` (for `w(a^i b^j) = i - 2j`) if every nonzero
monomial `(i, j)` satisfies `i - 2j ≤ M`. -/
def WeightLe (F : CommSeries (Fin 2)) (M : ℤ) : Prop :=
  ∀ i j : ℕ, F ![i, j] ≠ 0 → (i : ℤ) - 2 * (j : ℤ) ≤ M

/-- A bivariate polynomial `F` is represented by `(M, q)` at its leading weight `M` if
`WeightLe F M` and for every `j`, the weight-`M` entry equals `q.coeff j`. -/
def HasLeadingWeight (F : CommSeries (Fin 2)) (M : ℤ) (q : Polynomial ℤ) : Prop :=
  WeightLe F M ∧
    ∀ j : ℕ, (if 0 ≤ M + 2 * (j : ℤ) then F ![(M + 2 * (j : ℤ)).toNat, j] else 0) = q.coeff j

theorem HasLeadingWeight.add {F G : CommSeries (Fin 2)} {M : ℤ} {p q : Polynomial ℤ}
    (hF : HasLeadingWeight F M p) (hG : HasLeadingWeight G M q) :
    HasLeadingWeight (csAdd F G) M (p + q) := by
  refine ⟨fun i j hne => ?_, fun j => ?_⟩
  · unfold csAdd at hne
    by_cases h1 : F ![i, j] = 0
    · rw [h1, zero_add] at hne; exact hG.1 i j hne
    · exact hF.1 i j h1
  · rw [Polynomial.coeff_add, ← hF.2 j, ← hG.2 j]
    unfold csAdd
    split_ifs <;> simp

theorem HasLeadingWeight.sub {F G : CommSeries (Fin 2)} {M : ℤ} {p q : Polynomial ℤ}
    (hF : HasLeadingWeight F M p) (hG : HasLeadingWeight G M q) :
    HasLeadingWeight (csSub F G) M (p - q) := by
  refine ⟨fun i j hne => ?_, fun j => ?_⟩
  · unfold csSub at hne
    by_cases h1 : F ![i, j] = 0
    · rw [h1, zero_sub, neg_ne_zero] at hne; exact hG.1 i j hne
    · exact hF.1 i j h1
  · rw [Polynomial.coeff_sub, ← hF.2 j, ← hG.2 j]
    unfold csSub
    split_ifs <;> simp

theorem HasLeadingWeight.zero_of_lt {F : CommSeries (Fin 2)} {M₁ M₂ : ℤ} {p : Polynomial ℤ}
    (hF : HasLeadingWeight F M₁ p) (hlt : M₁ < M₂) :
    HasLeadingWeight F M₂ 0 := by
  refine ⟨fun i j hne => le_trans (hF.1 i j hne) (le_of_lt hlt), fun j => ?_⟩
  simp only [Polynomial.coeff_zero]
  split_ifs with hnn
  · by_contra hne
    have hle := hF.1 (M₂ + 2 * (j : ℤ)).toNat j hne
    have hto : ((M₂ + 2 * (j : ℤ)).toNat : ℤ) = M₂ + 2 * (j : ℤ) := Int.toNat_of_nonneg hnn
    omega
  · rfl

theorem HasLeadingWeight.scale {F : CommSeries (Fin 2)} {M : ℤ} {p : Polynomial ℤ} (k : ℤ)
    (hF : HasLeadingWeight F M p) :
    HasLeadingWeight (fun v => k * F v) M (Polynomial.C k * p) := by
  refine ⟨fun i j hne => hF.1 i j (fun h0 => hne (by simp [h0])), fun j => ?_⟩
  rw [Polynomial.coeff_C_mul, ← hF.2 j]
  split_ifs <;> ring

theorem HasLeadingWeight.mul {F G : CommSeries (Fin 2)} {M₁ M₂ : ℤ} {p q : Polynomial ℤ}
    (hF : HasLeadingWeight F M₁ p) (hG : HasLeadingWeight G M₂ q) :
    HasLeadingWeight (csMul F G) (M₁ + M₂) (p * q) := by
  refine ⟨fun i j hne => ?_, fun j => ?_⟩
  · unfold csMul at hne
    obtain ⟨u, hu, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hFne : F ![u 0, u 1] ≠ 0 := by
      have : u = ![u 0, u 1] := by funext c; fin_cases c <;> rfl
      rw [← this]; exact left_ne_zero_of_mul hterm
    have hGne : G ![i - u 0, j - u 1] ≠ 0 := by
      have : (fun c : Fin 2 => (![i, j] : Fin 2 → ℕ) c - u c) = ![i - u 0, j - u 1] := by
        funext c; fin_cases c <;> rfl
      rw [← this]; exact right_ne_zero_of_mul hterm
    have hle_u := mem_boxFinset.mp hu
    have hle0 : u 0 ≤ i := hle_u 0
    have hle1 : u 1 ≤ j := hle_u 1
    have h1 := hF.1 (u 0) (u 1) hFne
    have h2 := hG.1 (i - u 0) (j - u 1) hGne
    omega
  · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)]
    by_cases hnn : 0 ≤ M₁ + M₂ + 2 * (j : ℤ)
    · simp only [hnn, ite_true]
      let i : ℕ := (M₁ + M₂ + 2 * (j : ℤ)).toNat
      have hi : (i : ℤ) = M₁ + M₂ + 2 * (j : ℤ) := Int.toNat_of_nonneg hnn
      unfold csMul
      have hsum_j :
          (∑ u ∈ boxFinset ![i, j], F u * G (fun c => (![i, j] : Fin 2 → ℕ) c - u c)) =
          ∑ k ∈ Finset.range (j + 1),
            (if 0 ≤ M₁ + 2 * (k : ℤ) then F ![(M₁ + 2 * (k : ℤ)).toNat, k] else 0) *
            (if 0 ≤ M₂ + 2 * ((j - k : ℕ) : ℤ) then
              G ![(M₂ + 2 * ((j - k : ℕ) : ℤ)).toNat, j - k] else 0) := by
        have hmaps : ∀ u ∈ boxFinset ![i, j], u 1 ∈ Finset.range (j + 1) := by
          intro u hu; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_boxFinset.mp hu 1))
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        apply Finset.sum_congr rfl
        intro k hk
        have hk_le : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        by_cases hnn1 : 0 ≤ M₁ + 2 * (k : ℤ)
        · by_cases hnn2 : 0 ≤ M₂ + 2 * ((j - k : ℕ) : ℤ)
          · simp only [hnn1, hnn2, ite_true]
            let a : ℕ := (M₁ + 2 * (k : ℤ)).toNat
            have ha : (a : ℤ) = M₁ + 2 * (k : ℤ) := Int.toNat_of_nonneg hnn1
            have ha_le : a ≤ i := by
              have h2 : (M₂ + 2 * ((j - k : ℕ) : ℤ)) ≥ 0 := hnn2
              have hjk : ((j - k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) := by omega
              omega
            let u₀ : Fin 2 → ℕ := ![a, k]
            rw [Finset.sum_eq_single u₀]
            · have hsub : (fun c : Fin 2 => (![i, j] : Fin 2 → ℕ) c - u₀ c) =
                  ![(M₂ + 2 * ((j - k : ℕ) : ℤ)).toNat, j - k] := by
                funext c; fin_cases c
                · change i - a = (M₂ + 2 * ((j - k : ℕ) : ℤ)).toNat
                  have hjk : ((j - k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) := by omega
                  have hb : ((M₂ + 2 * ((j - k : ℕ) : ℤ)).toNat : ℤ) = M₂ + 2 * ((j - k : ℕ) : ℤ) :=
                    Int.toNat_of_nonneg hnn2
                  omega
                · rfl
              rw [hsub]
            · intro u hu hne
              rcases Finset.mem_filter.mp hu with ⟨hubox, huk⟩
              have hu0_le : u 0 ≤ i := mem_boxFinset.mp hubox 0
              by_contra hterm
              have hFne : F ![u 0, k] ≠ 0 := by
                have : u = ![u 0, k] := by funext c; fin_cases c <;> simp [huk]
                rw [← this]; exact left_ne_zero_of_mul hterm
              have hGne : G ![i - u 0, j - k] ≠ 0 := by
                have : (fun c : Fin 2 => (![i, j] : Fin 2 → ℕ) c - u c) = ![i - u 0, j - k] := by
                  funext c; fin_cases c <;> simp [huk]
                rw [← this]; exact right_ne_zero_of_mul hterm
              have h1 := hF.1 (u 0) k hFne
              have h2 := hG.1 (i - u 0) (j - k) hGne
              have hu0_eq : u 0 = a := by omega
              apply hne
              funext c; fin_cases c <;> simp [u₀, hu0_eq, huk]
            · intro hnot
              exfalso; apply hnot
              exact Finset.mem_filter.mpr ⟨mem_boxFinset.mpr (fun c => by
                fin_cases c <;> simp [u₀, ha_le, hk_le]), rfl⟩
          · simp only [hnn1, hnn2, ite_true, ite_false, mul_zero]
            apply Finset.sum_eq_zero
            intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hubox, huk⟩
            have hu0_le : u 0 ≤ i := mem_boxFinset.mp hubox 0
            by_contra hterm
            have hFne : F ![u 0, k] ≠ 0 := by
              have : u = ![u 0, k] := by funext c; fin_cases c <;> simp [huk]
              rw [← this]; exact left_ne_zero_of_mul hterm
            have hGne : G ![i - u 0, j - k] ≠ 0 := by
              have : (fun c : Fin 2 => (![i, j] : Fin 2 → ℕ) c - u c) = ![i - u 0, j - k] := by
                funext c; fin_cases c <;> simp [huk]
              rw [← this]; exact right_ne_zero_of_mul hterm
            have h1 := hF.1 (u 0) k hFne
            have h2 := hG.1 (i - u 0) (j - k) hGne
            omega
        · simp only [hnn1, ite_false, zero_mul]
          apply Finset.sum_eq_zero
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨_, huk⟩
          by_contra hterm
          have hFne : F ![u 0, k] ≠ 0 := by
            have : u = ![u 0, k] := by funext c; fin_cases c <;> simp [huk]
            rw [← this]; exact left_ne_zero_of_mul hterm
          have h1 := hF.1 (u 0) k hFne
          omega
      rw [hsum_j]
      apply Finset.sum_congr rfl
      intro k _
      rw [hF.2 k, hG.2 (j - k)]
    · simp only [hnn, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hk_le : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [← hF.2 k, ← hG.2 (j - k)]
      by_cases h1 : 0 ≤ M₁ + 2 * (k : ℤ)
      · have h2 : ¬ (0 ≤ M₂ + 2 * ((j - k : ℕ) : ℤ)) := by omega
        simp [h1, h2]
      · simp [h1]

theorem HasLeadingWeight.pow {F : CommSeries (Fin 2)} {M : ℤ} {p : Polynomial ℤ}
    (hF : HasLeadingWeight F M p) :
    ∀ k : ℕ, HasLeadingWeight (csPow F k) (k * M) (p ^ k)
  | 0 => by
    simp only [csPow, Nat.cast_zero, zero_mul, pow_zero]
    refine ⟨fun i j hne => ?_, fun j => ?_⟩
    · unfold csOne at hne
      have h0 : (![i, j] : Fin 2 → ℕ) = 0 := by by_contra h; exact hne (by simp [h])
      have hi : i = 0 := congrFun h0 0
      have hj : j = 0 := congrFun h0 1
      omega
    · cases j with
      | zero => simp [csOne]
      | succ m =>
        have hnn : (0 : ℤ) ≤ 0 + 2 * ((m + 1 : ℕ) : ℤ) := by omega
        simp only [hnn, ite_true, Polynomial.coeff_one, Nat.succ_ne_zero, ite_false, csOne]
        have hne : (![(0 + 2 * ((m + 1 : ℕ) : ℤ)).toNat, m + 1] : Fin 2 → ℕ) ≠ 0 := by
          intro h; have := congrFun h 1; simp at this
        simp
  | k + 1 => by
    rw [csPow, pow_succ']
    have hih := HasLeadingWeight.pow hF k
    have hmul := hF.mul hih
    have hM : M + (k : ℤ) * M = ((k + 1 : ℕ) : ℤ) * M := by push_cast; ring
    rwa [hM] at hmul

/-! ### 4. Checking the Section 6 weight table via `BivPoly` and algebra -/

def P_comm : CommSeries (Fin 2) := trieToComm P_trie
def Q_comm : CommSeries (Fin 2) := trieToComm Q_trie
def C_comm : CommSeries (Fin 2) := trieToComm C_trie
def R_comm : CommSeries (Fin 2) := trieToComm R_trie
def S_comm : CommSeries (Fin 2) := trieToComm S_trie

def tau_trie : BinTrie ℤ :=
  BinTrie.addZ (BinTrie.shiftZ word_d P_trie) (BinTrie.singleZ word_du 1)

def PQ_biv : BivPoly := bivMul (bivOfTrie P_trie) (bivOfTrie Q_trie)
def P_biv : BivPoly := bivOfTrie P_trie
def Q_biv : BivPoly := bivOfTrie Q_trie
def tau_biv : BivPoly := bivOfTrie tau_trie

def tau_comm : CommSeries (Fin 2) := trieToComm tau_trie
def L_comm : CommSeries (Fin 2) := csSub (csMul P_comm Q_comm) (csMul tau_comm (csMul (csD (α := Fin 2)) Q_comm))

theorem one_sub_C_comm :
    csSub csOne C_comm = csMul P_comm (csMul (csD (α := Fin 2)) Q_comm) := by
  unfold C_comm P_comm Q_comm C_trie PV_trie V_trie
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
  funext v
  simp only [csSub, P_trie]
  ring

theorem R_comm_eq :
    R_comm = csSub Q_comm (csMul (csSingle ![1, 1]) (csMul (csD (α := Fin 2)) Q_comm)) := by
  unfold R_comm Q_comm R_trie dV_trie V_trie word_d
  rw [trieToComm_subZ, trieToComm_shiftZ, trieToComm_mulSparse, trieToComm_D_sparse]
  rfl

theorem S_comm_eq :
    S_comm = csSub R_comm (csMul (csSingle ![3, 2]) (csMul (csD (α := Fin 2)) Q_comm)) := by
  unfold S_comm R_comm Q_comm S_trie duV_trie V_trie word_du
  rw [trieToComm_subZ, trieToComm_shiftZ, trieToComm_mulSparse, trieToComm_D_sparse]
  rfl

theorem tau_comm_eq :
    tau_comm = csAdd (csMul P_comm (csSingle ![1, 1])) (csSingle ![3, 2]) := by
  unfold tau_comm P_comm tau_trie word_d word_du
  rw [trieToComm_addZ, trieToComm_shiftZ, trieToComm_singleZ, csMul_comm]
  funext v; simp [csAdd]

theorem L_comm_eq_PR_S :
    L_comm = csAdd (csMul (csSub P_comm csOne) R_comm) S_comm := by
  rw [S_comm_eq, R_comm_eq, L_comm, tau_comm_eq]
  have h1 : csMul (csSub P_comm csOne)
        (csSub Q_comm (csMul (csSingle ![1, 1]) (csMul (csD (α := Fin 2)) Q_comm))) =
      csSub (csMul P_comm (csSub Q_comm (csMul (csSingle ![1, 1]) (csMul (csD (α := Fin 2)) Q_comm))))
        (csSub Q_comm (csMul (csSingle ![1, 1]) (csMul (csD (α := Fin 2)) Q_comm))) := by
    rw [csSub_mul, csOne_mul]
  rw [h1]
  funext v
  simp only [csAdd, csSub, csAdd_mul, csMul_sub, csMul_assoc]
  ring

/-- Check `HasLeadingWeight (bivEval p) M q` from a finite `BivPoly` table `p`. -/
def checkLeadingWeight (p : BivPoly) (M : ℤ) (coeffs : List ℤ) : Bool :=
  p.all (fun x => decide (x.2 = 0 ∨ (x.1.1 : ℤ) - 2 * (x.1.2 : ℤ) ≤ M)) &&
  (List.range coeffs.length).all (fun j =>
    let lhs : ℤ := if 0 ≤ M + 2 * (j : ℤ) then
      bivEval p ![(M + 2 * (j : ℤ)).toNat, j] else 0
    decide (lhs = coeffs.getD j 0)) &&
  p.all (fun x =>
    decide (x.2 = 0 ∨ (x.1.1 : ℤ) - 2 * (x.1.2 : ℤ) ≠ M ∨ x.1.2 < coeffs.length))

noncomputable def polyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

theorem coeff_polyOfList (coeffs : List ℤ) (j : ℕ) :
    (polyOfList coeffs).coeff j = coeffs.getD j 0 := by
  induction coeffs generalizing j with
  | nil => simp [polyOfList]
  | cons c cs ih =>
    cases j with
    | zero => simp [polyOfList]
    | succ m =>
      simp only [polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

private theorem exists_mem_ne_zero_of_sum_ne_zero : ∀ {l : List ℤ}, l.sum ≠ 0 → ∃ x ∈ l, x ≠ 0
  | [], h => absurd rfl h
  | x :: xs, h => by
    by_cases hx : x = 0
    · rw [List.sum_cons, hx, zero_add] at h
      obtain ⟨y, hy, hy0⟩ := exists_mem_ne_zero_of_sum_ne_zero h
      exact ⟨y, List.mem_cons_of_mem x hy, hy0⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

theorem hasLeadingWeight_of_check (p : BivPoly) (M : ℤ) (coeffs : List ℤ)
    (h : checkLeadingWeight p M coeffs = true) :
    HasLeadingWeight (bivEval p) M (polyOfList coeffs) := by
  unfold checkLeadingWeight at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hwt, hmatch⟩, hdeg⟩
  refine ⟨fun i j hne => ?_, fun j => ?_⟩
  · unfold bivEval at hne
    obtain ⟨x, hx_mem, hx_term⟩ := exists_mem_ne_zero_of_sum_ne_zero hne
    rcases List.mem_map.mp hx_mem with ⟨y, hy_mem, rfl⟩
    split_ifs at hx_term with hxy
    · have hy := of_decide_eq_true (List.all_eq_true.mp hwt y hy_mem)
      rcases hy with hy0 | hyle
      · exact absurd hy0 hx_term
      · rcases hxy with ⟨h0, h1⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        omega
    · exact absurd rfl hx_term
  · rw [coeff_polyOfList]
    by_cases hj : j < coeffs.length
    · have hmj := List.all_eq_true.mp hmatch j (List.mem_range.mpr hj)
      exact of_decide_eq_true hmj
    · have hget : coeffs.getD j 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      rw [hget]
      split_ifs with hnn
      · unfold bivEval
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨y, hy_mem, rfl⟩
        split_ifs with hxy
        · rcases hxy with ⟨h0, h1⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          have hyd := of_decide_eq_true (List.all_eq_true.mp hdeg y hy_mem)
          rcases hyd with hy0 | hyne | hylt
          · exact hy0
          · exfalso; apply hyne
            have hto : ((M + 2 * (j : ℤ)).toNat : ℤ) = M + 2 * (j : ℤ) := Int.toNat_of_nonneg hnn
            omega
          · omega
        · rfl
      · rfl

theorem sec6_weight_P :
    HasLeadingWeight P_comm 0 (polyOfList [1, 1]) := by
  have h : checkLeadingWeight P_biv 0 [1, 1] = true := by decide
  simpa [P_comm, P_biv, bivEval_bivOfTrie] using hasLeadingWeight_of_check P_biv 0 [1, 1] h

theorem sec6_weight_Q :
    HasLeadingWeight Q_comm 1 (polyOfList [1, -1, 1]) := by
  have h : checkLeadingWeight Q_biv 1 [1, -1, 1] = true := by decide
  simpa [Q_comm, Q_biv, bivEval_bivOfTrie] using hasLeadingWeight_of_check Q_biv 1 [1, -1, 1] h

theorem sec6_weight_tau :
    HasLeadingWeight tau_comm (-1) (polyOfList [0, 1, 2]) := by
  have h : checkLeadingWeight tau_biv (-1) [0, 1, 2] = true := by decide
  simpa [tau_comm, tau_biv, bivEval_bivOfTrie] using hasLeadingWeight_of_check tau_biv (-1) [0, 1, 2] h

theorem sec6_weight_csD :
    HasLeadingWeight (csD (α := Fin 2)) 1 (Polynomial.C (-1)) := by
  refine ⟨fun i j hne => ?_, fun j => ?_⟩
  · unfold csD at hne
    by_cases h0 : (![i, j] : Fin 2 → ℕ) = 0
    · have hi : i = 0 := congrFun h0 0
      have hj : j = 0 := congrFun h0 1
      omega
    · simp only [h0, ite_false] at hne
      by_cases hex : ∃ c : Fin 2, (![i, j] : Fin 2 → ℕ) = Pi.single c 1
      · rcases hex with ⟨c, hc⟩
        fin_cases c
        · have hi : i = 1 := congrFun hc 0
          have hj : j = 0 := congrFun hc 1
          omega
        · have hi : i = 0 := congrFun hc 0
          have hj : j = 1 := congrFun hc 1
          omega
      · simp [hex] at hne
  · cases j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero, Polynomial.coeff_C_zero]
      have hnn : (0 : ℤ) ≤ 1 := by omega
      simp only [hnn, ite_true]
      unfold csD
      have hne0 : (![(1 : ℤ).toNat, 0] : Fin 2 → ℕ) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hex : ∃ c : Fin 2, (![(1 : ℤ).toNat, 0] : Fin 2 → ℕ) = Pi.single c 1 :=
        ⟨0, by funext c; fin_cases c <;> rfl⟩
      simp only [hne0, ite_false, hex, ite_true]
    | succ m =>
      have hnn : (0 : ℤ) ≤ 1 + 2 * ((m + 1 : ℕ) : ℤ) := by omega
      simp only [hnn, ite_true, Polynomial.coeff_C_succ]
      unfold csD
      have hne0 : (![(1 + 2 * ((m + 1 : ℕ) : ℤ)).toNat, m + 1] : Fin 2 → ℕ) ≠ 0 := by
        intro h; have := congrFun h 1; simp at this
      have hnex : ¬ ∃ c : Fin 2, (![(1 + 2 * ((m + 1 : ℕ) : ℤ)).toNat, m + 1] : Fin 2 → ℕ) = Pi.single c 1 := by
        rintro ⟨c, hc⟩
        fin_cases c
        · have := congrFun hc 1; simp at this
        · have := congrFun hc 0
          have hpos : 0 < (1 + 2 * ((m + 1 : ℕ) : ℤ)).toNat := by omega
          simp at this; omega
      simp only [hne0, hnex, ite_false]

theorem sec6_weight_C :
    HasLeadingWeight C_comm 2 (polyOfList [1, 0, 0, 1]) := by
  have hC_eq : C_comm = csSub csOne (csMul P_comm (csMul (csD (α := Fin 2)) Q_comm)) := by
    have h := one_sub_C_comm
    funext v; have hv := congrFun h v; simp only [csSub] at hv ⊢; linarith
  rw [hC_eq]
  have h1 : HasLeadingWeight (csOne (α := Fin 2)) 2 0 :=
    (sec6_weight_P.pow 0).zero_of_lt (by decide)
  have hPDQ : HasLeadingWeight (csMul P_comm (csMul (csD (α := Fin 2)) Q_comm)) 2
      (polyOfList [1, 1] * (Polynomial.C (-1) * polyOfList [1, -1, 1])) := by
    simpa using sec6_weight_P.mul (sec6_weight_csD.mul sec6_weight_Q)
  have hsub := h1.sub hPDQ
  have hpol : 0 - polyOfList [1, 1] * (Polynomial.C (-1) * polyOfList [1, -1, 1]) =
      polyOfList [1, 0, 0, 1] := by
    simp [polyOfList]; ring
  rwa [hpol] at hsub

theorem sec6_weight_L :
    HasLeadingWeight L_comm 1 (polyOfList [1, 1, 1, 0, 2]) := by
  rw [L_comm]
  have hPQ : HasLeadingWeight (csMul P_comm Q_comm) 1
      (polyOfList [1, 1] * polyOfList [1, -1, 1]) := by
    simpa using sec6_weight_P.mul sec6_weight_Q
  have htauDQ : HasLeadingWeight (csMul tau_comm (csMul (csD (α := Fin 2)) Q_comm)) 1
      (polyOfList [0, 1, 2] * (Polynomial.C (-1) * polyOfList [1, -1, 1])) := by
    have h := sec6_weight_tau.mul (sec6_weight_csD.mul sec6_weight_Q)
    have hM : (-1 : ℤ) + (1 + 1) = 1 := by ring
    rwa [hM] at h
  have hsub := hPQ.sub htauDQ
  have hpol : polyOfList [1, 1] * polyOfList [1, -1, 1] -
      polyOfList [0, 1, 2] * (Polynomial.C (-1) * polyOfList [1, -1, 1]) =
      polyOfList [1, 1, 1, 0, 2] := by
    simp [polyOfList]; ring
  rwa [hpol] at hsub

/-! ### 5. Slices of ternary commutative series and Equation (3) -/

def slice0 (F : CommSeries (Fin 3)) : CommSeries (Fin 2) :=
  fun v => F ![v 0, v 1, 0]

def slice1 (F : CommSeries (Fin 3)) : CommSeries (Fin 2) :=
  fun v => F ![v 0, v 1, 1]

theorem slice0_csMul (F G : CommSeries (Fin 3)) :
    slice0 (csMul F G) = csMul (slice0 F) (slice0 G) := by
  funext v
  unfold slice0 csMul
  refine Finset.sum_bij (fun u _ => ![u 0, u 1]) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_boxFinset] at hu ⊢
    intro c; fin_cases c
    · exact hu 0
    · exact hu 1
  · intro u₁ hu₁ u₂ hu₂ h
    have h0 : u₁ 0 = u₂ 0 := congrFun h 0
    have h1 : u₁ 1 = u₂ 1 := congrFun h 1
    have h2₁ : u₁ 2 = 0 := Nat.le_zero.mp (mem_boxFinset.mp hu₁ 2)
    have h2₂ : u₂ 2 = 0 := Nat.le_zero.mp (mem_boxFinset.mp hu₂ 2)
    funext c; fin_cases c
    · exact h0
    · exact h1
    · exact h2₁.trans h2₂.symm
  · intro w hw
    rw [mem_boxFinset] at hw
    refine ⟨![w 0, w 1, 0], mem_boxFinset.mpr (fun c => by
      fin_cases c
      · exact hw 0
      · exact hw 1
      · exact le_rfl), ?_⟩
    funext c; fin_cases c <;> rfl
  · intro u hu
    have h2 : u 2 = 0 := Nat.le_zero.mp (mem_boxFinset.mp hu 2)
    have hu_eq : u = ![u 0, u 1, 0] := by funext c; fin_cases c <;> simp [h2]
    have hsub : (fun c : Fin 3 => (![v 0, v 1, 0] : Fin 3 → ℕ) c - u c) =
        ![v 0 - u 0, v 1 - u 1, 0] := by
      funext c; fin_cases c <;> simp [h2]
    dsimp only
    rw [hsub]
    congr 1
    conv_lhs => rw [hu_eq]
    simp

theorem slice1_csMul (F G : CommSeries (Fin 3)) :
    slice1 (csMul F G) =
      csAdd (csMul (slice0 F) (slice1 G)) (csMul (slice1 F) (slice0 G)) := by
  funext v
  unfold slice1 slice0 csMul csAdd
  have hpart : boxFinset ![v 0, v 1, 1] =
      (boxFinset ![v 0, v 1, 1]).filter (fun u => u 2 = 0) ∪
      (boxFinset ![v 0, v 1, 1]).filter (fun u => u 2 = 1) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, mem_boxFinset]
    constructor
    · intro h
      have h2 : u 2 ≤ 1 := h 2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h0 | h1
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint
      ((boxFinset ![v 0, v 1, 1]).filter (fun u => u 2 = 0))
      ((boxFinset ![v 0, v 1, 1]).filter (fun u => u 2 = 1)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun u _ => ![u 0, u 1]) ?_ ?_ ?_ ?_
    · intro u hu
      have h := mem_boxFinset.mp (Finset.mem_filter.mp hu).1
      exact mem_boxFinset.mpr fun c => by fin_cases c; exact h 0; exact h 1
    · intro u₁ hu₁ u₂ hu₂ h
      have h0 : u₁ 0 = u₂ 0 := congrFun h 0
      have h1 : u₁ 1 = u₂ 1 := congrFun h 1
      have h2₁ : u₁ 2 = 0 := (Finset.mem_filter.mp hu₁).2
      have h2₂ : u₂ 2 = 0 := (Finset.mem_filter.mp hu₂).2
      funext c; fin_cases c
      · exact h0
      · exact h1
      · exact h2₁.trans h2₂.symm
    · intro w hw
      rw [mem_boxFinset] at hw
      refine ⟨![w 0, w 1, 0], Finset.mem_filter.mpr ⟨mem_boxFinset.mpr (fun c => by
        fin_cases c
        · exact hw 0
        · exact hw 1
        · exact Nat.zero_le 1), rfl⟩, ?_⟩
      funext c; fin_cases c <;> rfl
    · intro u hu
      have h2 : u 2 = 0 := (Finset.mem_filter.mp hu).2
      have hu_eq : u = ![u 0, u 1, 0] := by funext c; fin_cases c <;> simp [h2]
      have hsub : (fun c : Fin 3 => (![v 0, v 1, 1] : Fin 3 → ℕ) c - u c) =
          ![v 0 - u 0, v 1 - u 1, 1] := by
        funext c; fin_cases c <;> simp [h2]
      dsimp only
      rw [hsub]
      congr 1
      conv_lhs => rw [hu_eq]
      simp
  · refine Finset.sum_bij (fun u _ => ![u 0, u 1]) ?_ ?_ ?_ ?_
    · intro u hu
      have h := mem_boxFinset.mp (Finset.mem_filter.mp hu).1
      exact mem_boxFinset.mpr fun c => by fin_cases c; exact h 0; exact h 1
    · intro u₁ hu₁ u₂ hu₂ h
      have h0 : u₁ 0 = u₂ 0 := congrFun h 0
      have h1 : u₁ 1 = u₂ 1 := congrFun h 1
      have h2₁ : u₁ 2 = 1 := (Finset.mem_filter.mp hu₁).2
      have h2₂ : u₂ 2 = 1 := (Finset.mem_filter.mp hu₂).2
      funext c; fin_cases c
      · exact h0
      · exact h1
      · exact h2₁.trans h2₂.symm
    · intro w hw
      rw [mem_boxFinset] at hw
      refine ⟨![w 0, w 1, 1], Finset.mem_filter.mpr ⟨mem_boxFinset.mpr (fun c => by
        fin_cases c
        · exact hw 0
        · exact hw 1
        · exact le_rfl), rfl⟩, ?_⟩
      funext c; fin_cases c <;> rfl
    · intro u hu
      have h2 : u 2 = 1 := (Finset.mem_filter.mp hu).2
      have hu_eq : u = ![u 0, u 1, 1] := by funext c; fin_cases c <;> simp [h2]
      have hsub : (fun c : Fin 3 => (![v 0, v 1, 1] : Fin 3 → ℕ) c - u c) =
          ![v 0 - u 0, v 1 - u 1, 0] := by
        funext c; fin_cases c <;> simp [h2]
      dsimp only
      rw [hsub]
      congr 1
      conv_lhs => rw [hu_eq]
      simp

theorem slice0_csD : slice0 (csD (α := Fin 3)) = csD (α := Fin 2) := by
  funext v
  unfold slice0 csD
  have h0 : (![v 0, v 1, 0] : Fin 3 → ℕ) = 0 ↔ v = 0 := by
    constructor
    · intro h; funext c; fin_cases c
      · exact congrFun h 0
      · exact congrFun h 1
    · intro h; subst h; funext c; fin_cases c <;> rfl
  have hex : (∃ c : Fin 3, (![v 0, v 1, 0] : Fin 3 → ℕ) = Pi.single c 1) ↔
      (∃ c : Fin 2, v = Pi.single c 1) := by
    constructor
    · rintro ⟨c, hc⟩
      fin_cases c
      · exact ⟨0, by funext i; fin_cases i; exact congrFun hc 0; exact congrFun hc 1⟩
      · exact ⟨1, by funext i; fin_cases i; exact congrFun hc 0; exact congrFun hc 1⟩
      · exfalso; have := congrFun hc 2; simp at this
    · rintro ⟨c, rfl⟩
      fin_cases c
      · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
      · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  simp only [h0, hex]
  by_cases hv0 : v = 0 <;> by_cases hv1 : ∃ c : Fin 2, v = Pi.single c 1 <;> simp [hv0, hv1]

theorem slice1_csD : slice1 (csD (α := Fin 3)) = fun v => -csOne v := by
  funext v
  unfold slice1 csD csOne
  have h0 : (![v 0, v 1, 1] : Fin 3 → ℕ) ≠ 0 := by
    intro h; have := congrFun h 2; simp at this
  have hex : (∃ c : Fin 3, (![v 0, v 1, 1] : Fin 3 → ℕ) = Pi.single c 1) ↔ v = 0 := by
    constructor
    · rintro ⟨c, hc⟩
      fin_cases c
      · exfalso; have := congrFun hc 2; simp at this
      · exfalso; have := congrFun hc 2; simp at this
      · funext i; fin_cases i
        · exact congrFun hc 0
        · exact congrFun hc 1
    · intro h; subst h
      exact ⟨2, by funext i; fin_cases i <;> rfl⟩
  simp only [h0, ite_false, hex]
  split_ifs <;> rfl

theorem slice0_csPow (F : CommSeries (Fin 3)) (r : ℕ) :
    slice0 (csPow F r) = csPow (slice0 F) r := by
  induction r with
  | zero =>
    funext v; unfold slice0 csPow csOne
    have h0 : (![v 0, v 1, 0] : Fin 3 → ℕ) = 0 ↔ v = 0 := by
      constructor
      · intro h; funext c; fin_cases c
        · exact congrFun h 0
        · exact congrFun h 1
      · intro h; subst h; funext c; fin_cases c <;> rfl
    simp [h0]
  | succ r ih =>
    rw [csPow, slice0_csMul, ih, csPow]

theorem slice1_csPow (F : CommSeries (Fin 3)) :
    ∀ r : ℕ, slice1 (csPow F (r + 1)) =
      fun v => ((r + 1 : ℕ) : ℤ) * csMul (slice1 F) (csPow (slice0 F) r) v
  | 0 => by
    funext v
    simp only [csPow, csMul_one, zero_add, Nat.cast_one, one_mul]
  | r + 1 => by
    have ih := slice1_csPow F r
    rw [csPow, slice1_csMul, ih, slice0_csPow]
    funext v
    have hcomm : csMul (slice0 F) (fun w => ((r + 1 : ℕ) : ℤ) * csMul (slice1 F) (csPow (slice0 F) r) w) v =
        ((r + 1 : ℕ) : ℤ) * csMul (slice1 F) (csPow (slice0 F) (r + 1)) v := by
      rw [csPow, ← csMul_assoc, csMul_comm (slice1 F) (slice0 F), csMul_assoc]
      unfold csMul
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _; ring
    unfold csAdd
    rw [hcomm]
    push_cast; ring

theorem count_embed2_castSucc (w : List (Fin 2)) (i : Fin 2) :
    (embed2 w).count i.castSucc = w.count i :=
  List.count_map_of_injective w Fin.castSucc (Fin.castSucc_injective 2) i

theorem count_embed2_two (w : List (Fin 2)) :
    (embed2 w).count (2 : Fin 3) = 0 :=
  List.count_eq_zero.mpr (embed2_no_z w)

private theorem mem_buildMarkedCode_or (rightSet : List (Fin 2) → Finset (List (Fin 2)))
    {w : List (Fin 3)} (hw : w ∈ buildMarkedCode rightSet) :
    (∃ c ∈ C_finset, w = embed2 c) ∨
    (∃ p ∈ P_finset, ∃ q ∈ rightSet p, w = embed2 p ++ [2] ++ embed2 q) := by
  unfold buildMarkedCode at hw
  rcases Finset.mem_union.mp hw with hwC | hwY
  · rcases Finset.mem_image.mp hwC with ⟨c, hc, rfl⟩
    exact Or.inl ⟨c, hc, rfl⟩
  · rcases Finset.mem_biUnion.mp hwY with ⟨p, hp, hwq⟩
    rcases Finset.mem_image.mp hwq with ⟨q, hq, rfl⟩
    exact Or.inr ⟨p, hp, q, hq, rfl⟩

private theorem split_at_z_local {a₁ a₂ : List (Fin 2)} {s₁ s₂ : List (Fin 3)}
    (heq : embed2 a₁ ++ [2] ++ s₁ = embed2 a₂ ++ [2] ++ s₂) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  have hprefix : ∀ (u v : List (Fin 2)) (t₁ t₂ : List (Fin 3)),
      embed2 u ++ 2 :: t₁ = embed2 v ++ 2 :: t₂ → u = v ∧ t₁ = t₂ := by
    intro u
    induction u with
    | nil =>
      intro v t₁ t₂ h
      cases v with
      | nil => exact ⟨rfl, List.cons.inj h |>.2⟩
      | cons b vs =>
        have : (2 : Fin 3) = Fin.castSucc b := (List.cons.inj h).1
        fin_cases b <;> cases this
    | cons a us ih =>
      intro v t₁ t₂ h
      cases v with
      | nil =>
        have : Fin.castSucc a = (2 : Fin 3) := (List.cons.inj h).1
        fin_cases a <;> cases this
      | cons b vs =>
        simp only [embed2, List.map_cons, List.cons_append, List.cons.injEq] at h
        have hab : a = b := Fin.castSucc_injective 2 h.1
        subst hab
        obtain ⟨huv, ht⟩ := ih vs t₁ t₂ h.2
        exact ⟨congrArg (List.cons a) huv, ht⟩
  exact hprefix a₁ a₂ s₁ s₂ (by simpa [List.append_assoc] using heq)

theorem csHist_buildMarkedCode (rightSet : List (Fin 2) → Finset (List (Fin 2))) :
    slice0 (csHist (buildMarkedCode rightSet)) = C_comm ∧
    slice1 (csHist (buildMarkedCode rightSet)) =
      fun v => ∑ p ∈ P_finset, csMul (csSingle ![p.count 0, p.count 1]) (csHist (rightSet p)) v := by
  have hC : C_comm = csHist C_finset := trieToComm_eq_csHist_of_bit C_trie C_bit
  constructor
  · rw [hC]
    funext v
    unfold slice0 csHist
    have hfilt : (buildMarkedCode rightSet).filter
          (fun w => ∀ c : Fin 3, w.count c = (![v 0, v 1, 0] : Fin 3 → ℕ) c) =
        (C_finset.filter (fun w => ∀ c : Fin 2, w.count c = v c)).image embed2 := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hw, hcnt⟩
        rcases mem_buildMarkedCode_or rightSet hw with ⟨c, hc, rfl⟩ | ⟨p, _, q, _, rfl⟩
        · refine ⟨c, ⟨hc, fun i => ?_⟩, rfl⟩
          have hi := hcnt i.castSucc
          rw [count_embed2_castSucc] at hi
          fin_cases i <;> exact hi
        · exfalso
          have h2 := hcnt 2
          simp only [List.count_append, count_embed2_two, zero_add, add_zero] at h2
          have h2' : ([2] : List (Fin 3)).count (2 : Fin 3) = 1 := rfl
          rw [h2'] at h2
          simp at h2
      · rintro ⟨c, ⟨hc, hcnt⟩, rfl⟩
        refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc), fun i => ?_⟩
        fin_cases i
        · simpa using (count_embed2_castSucc c 0).trans (hcnt 0)
        · simpa using (count_embed2_castSucc c 1).trans (hcnt 1)
        · exact count_embed2_two c
    have hdec1 : (@Finset.filter (List (Fin 3))
          (fun w => ∀ c : Fin 3, w.count c = (![v 0, v 1, 0] : Fin 3 → ℕ) c)
          (fun _ => Fintype.decidableForallFintype) (buildMarkedCode rightSet)) =
        (buildMarkedCode rightSet).filter
          (fun w => ∀ c : Fin 3, w.count c = (![v 0, v 1, 0] : Fin 3 → ℕ) c) := by
      ext w; simp
    have hdec2 : (@Finset.filter (List (Fin 2))
          (fun w => ∀ c : Fin 2, w.count c = v c)
          (fun _ => Fintype.decidableForallFintype) C_finset) =
        C_finset.filter (fun w => ∀ c : Fin 2, w.count c = v c) := by
      ext w; simp
    exact congrArg (fun n : ℕ => (n : ℤ))
      (by rw [hdec1, hdec2, hfilt, Finset.card_image_of_injective _ embed2_inj])
  · funext v
    unfold slice1 csHist
    have hfilt : (buildMarkedCode rightSet).filter
          (fun w => ∀ c : Fin 3, w.count c = (![v 0, v 1, 1] : Fin 3 → ℕ) c) =
        P_finset.biUnion fun p =>
          ((rightSet p).filter (fun q => ∀ i : Fin 2, p.count i + q.count i = v i)).image
            (fun q => embed2 p ++ [2] ++ embed2 q) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨hw, hcnt⟩
        rcases mem_buildMarkedCode_or rightSet hw with ⟨c, _, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
        · exfalso
          have h2 := hcnt 2
          rw [count_embed2_two] at h2
          simp at h2
        · refine ⟨p, hp, q, ⟨hq, fun i => ?_⟩, rfl⟩
          have hi := hcnt i.castSucc
          simp only [List.count_append, count_embed2_castSucc] at hi
          have h2i : ([2] : List (Fin 3)).count i.castSucc = 0 := by fin_cases i <;> rfl
          rw [h2i, add_zero] at hi
          fin_cases i <;> exact hi
      · rintro ⟨p, hp, q, ⟨hq, hcnt⟩, rfl⟩
        refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, hp, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩), fun c => ?_⟩
        fin_cases c
        · change (embed2 p ++ [2] ++ embed2 q).count (0 : Fin 2).castSucc = v 0
          have h0 : ([2] : List (Fin 3)).count (0 : Fin 2).castSucc = 0 := rfl
          simp only [List.count_append, count_embed2_castSucc, h0, add_zero]
          exact hcnt 0
        · change (embed2 p ++ [2] ++ embed2 q).count (1 : Fin 2).castSucc = v 1
          have h1 : ([2] : List (Fin 3)).count (1 : Fin 2).castSucc = 0 := rfl
          simp only [List.count_append, count_embed2_castSucc, h1, add_zero]
          exact hcnt 1
        · change (embed2 p ++ [2] ++ embed2 q).count (2 : Fin 3) = 1
          have h2 : ([2] : List (Fin 3)).count (2 : Fin 3) = 1 := rfl
          simp only [List.count_append, count_embed2_two, h2, zero_add, add_zero]
    have hdec1 : (@Finset.filter (List (Fin 3))
          (fun w => ∀ c : Fin 3, w.count c = (![v 0, v 1, 1] : Fin 3 → ℕ) c)
          (fun _ => Fintype.decidableForallFintype) (buildMarkedCode rightSet)) =
        (buildMarkedCode rightSet).filter
          (fun w => ∀ c : Fin 3, w.count c = (![v 0, v 1, 1] : Fin 3 → ℕ) c) := by
      ext w; simp
    rw [hdec1, hfilt, Finset.card_biUnion]
    · rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.card_image_of_injective]
      · unfold csMul csSingle
        by_cases hle : p.count 0 ≤ v 0 ∧ p.count 1 ≤ v 1
        · let u₀ : Fin 2 → ℕ := ![p.count 0, p.count 1]
          have hu₀ : u₀ ∈ boxFinset v := mem_boxFinset.mpr fun c => by
            fin_cases c; exact hle.1; exact hle.2
          rw [Finset.sum_eq_single u₀]
          · simp only [u₀, ite_true, one_mul]
            congr 1; congr 1
            ext q
            simp only [Finset.mem_filter, and_congr_right_iff]
            intro _
            constructor
            · intro h i; fin_cases i
              · have := h 0; simp at this ⊢; omega
              · have := h 1; simp at this ⊢; omega
            · intro h i; fin_cases i
              · have := h 0; simp at this ⊢; omega
              · have := h 1; simp at this ⊢; omega
          · intro u _ hne
            change u ≠ ![p.count 0, p.count 1] at hne
            simp [hne]
          · intro h; exact absurd hu₀ h
        · have h0 : (rightSet p).filter (fun q => ∀ i : Fin 2, p.count i + q.count i = v i) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro q _ hq
            have hq0 := hq 0; have hq1 := hq 1
            omega
          rw [h0, Finset.card_empty, Nat.cast_zero]
          symm
          apply Finset.sum_eq_zero
          intro u hu
          have hle_u := mem_boxFinset.mp hu
          have hne : u ≠ ![p.count 0, p.count 1] := by
            intro heq
            have h0' := hle_u 0; have h1' := hle_u 1
            rw [heq] at h0' h1'
            exact hle ⟨h0', h1'⟩
          simp [hne]
      · intro q₁ q₂ h
        exact embed2_inj (split_at_z_local h).2
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨q₂, _, h⟩
      exact hne (split_at_z_local h.symm).1

theorem sum_csSingle_eq_csHist (W : Finset (List (Fin 2))) (F : CommSeries (Fin 2)) (v : Fin 2 → ℕ) :
    (∑ p ∈ W, csMul (csSingle ![p.count 0, p.count 1]) F v) = csMul (csHist W) F v := by
  unfold csMul csSingle csHist
  have hswap :
      (∑ p ∈ W, ∑ u ∈ boxFinset v,
        (if u = ![p.count 0, p.count 1] then (1 : ℤ) else 0) * F (fun c => v c - u c)) =
      ∑ u ∈ boxFinset v,
        (∑ p ∈ W, if u = ![p.count 0, p.count 1] then (1 : ℤ) else 0) * F (fun c => v c - u c) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_mul]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  rw [← Finset.sum_filter]
  have hfilt : W.filter (fun p => u = ![p.count 0, p.count 1]) =
      @Finset.filter (List (Fin 2)) (fun w => ∀ c : Fin 2, w.count c = u c)
        (fun _ => Fintype.decidableForallFintype) W := by
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h c; fin_cases c
      · exact (congrFun h 0).symm
      · exact (congrFun h 1).symm
    · intro h; funext c; fin_cases c
      · exact (h 0).symm
      · exact (h 1).symm
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem P_trie_support_eq_P_finset : P_trie.supportList.toFinset = P_finset := by
  decide

theorem P_comm_eq_csHist : P_comm = csHist P_finset := by
  rw [← P_trie_support_eq_P_finset]
  exact trieToComm_eq_csHist_of_bit P_trie P_bit

theorem slice0_csHist_X : slice0 (csHist X_finset) = C_comm :=
  (csHist_buildMarkedCode X_rightSet).1

theorem slice1_csHist_X : slice1 (csHist X_finset) = L_comm := by
  change slice1 (csHist (buildMarkedCode X_rightSet)) = L_comm
  rw [(csHist_buildMarkedCode X_rightSet).2, L_comm_eq_PR_S]
  have hP : P_comm = csHist P_finset := P_comm_eq_csHist
  have hR : R_comm = csHist R_finset := trieToComm_eq_csHist_of_bit R_trie R_bit
  have hS : S_comm = csHist S_finset := trieToComm_eq_csHist_of_bit S_trie S_bit
  funext v
  rw [← Finset.add_sum_erase P_finset _ nil_mem_P]
  have hnil : csMul (csSingle ![([] : List (Fin 2)).count 0, ([] : List (Fin 2)).count 1])
      (csHist (X_rightSet [])) v = S_comm v := by
    have h1 : csSingle ![([] : List (Fin 2)).count 0, ([] : List (Fin 2)).count 1] = csOne := by
      funext u; simp only [List.count_nil, csSingle, csOne]
      have h0 : (u = ![0, 0]) ↔ u = 0 := by
        constructor
        · intro h; subst h; funext c; fin_cases c <;> rfl
        · intro h; subst h; funext c; fin_cases c <;> rfl
      simp only [h0]
    rw [h1, csOne_mul, show X_rightSet [] = S_finset by simp [X_rightSet], ← hS]
  have hrest :
      (∑ p ∈ P_finset.erase [],
        csMul (csSingle ![p.count 0, p.count 1]) (csHist (X_rightSet p)) v) =
      csMul (csSub P_comm csOne) R_comm v := by
    have hcongr :
        (∑ p ∈ P_finset.erase [],
          csMul (csSingle ![p.count 0, p.count 1]) (csHist (X_rightSet p)) v) =
        ∑ p ∈ P_finset.erase [], csMul (csSingle ![p.count 0, p.count 1]) R_comm v := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp0 : p ≠ [] := (Finset.mem_erase.mp hp).1
      rw [show X_rightSet p = R_finset by simp [X_rightSet, hp0], ← hR]
    rw [hcongr, sum_csSingle_eq_csHist]
    have hPsub : csHist (P_finset.erase []) = csSub P_comm csOne := by
      rw [hP]
      funext u
      unfold csHist csSub csOne
      by_cases hu : u = 0
      · subst hu
        have h1 : (@Finset.filter (List (Fin 2))
              (fun w => ∀ c : Fin 2, w.count c = (0 : Fin 2 → ℕ) c)
              (fun _ => Fintype.decidableForallFintype) P_finset) = {[]} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Pi.zero_apply]
          constructor
          · rintro ⟨_, h0⟩
            have hlen : w.length = 0 := by
              rw [← list_sum_count w]; simp [Fin.sum_univ_two, h0 0, h0 1]
            exact List.length_eq_zero_iff.mp hlen
          · rintro rfl; exact ⟨nil_mem_P, fun _ => rfl⟩
        have h2 : (@Finset.filter (List (Fin 2))
              (fun w => ∀ c : Fin 2, w.count c = (0 : Fin 2 → ℕ) c)
              (fun _ => Fintype.decidableForallFintype) (P_finset.erase [])) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, Pi.zero_apply]
          intro hw h0
          have hne : w ≠ [] := (Finset.mem_erase.mp hw).1
          have hlen : w.length = 0 := by
            rw [← list_sum_count w]; simp [Fin.sum_univ_two, h0 0, h0 1]
          exact hne (List.length_eq_zero_iff.mp hlen)
        simp only [ite_true]
        rw [h1, h2]
        simp
      · simp only [hu, ite_false, sub_zero]
        congr 1; congr 1
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hw⟩, hcnt⟩; exact ⟨hw, hcnt⟩
        · rintro ⟨hw, hcnt⟩
          refine ⟨⟨?_, hw⟩, hcnt⟩
          rintro rfl
          apply hu; funext c; simpa using (hcnt c).symm
    rw [hPsub]
  rw [hnil, hrest]
  simp only [csAdd]; ring

theorem slice0_csHist_X0 : slice0 (csHist X0_finset) = C_comm :=
  (csHist_buildMarkedCode X0_rightSet).1

theorem slice1_csHist_X0 : slice1 (csHist X0_finset) = csMul P_comm R_comm := by
  change slice1 (csHist (buildMarkedCode X0_rightSet)) = csMul P_comm R_comm
  rw [(csHist_buildMarkedCode X0_rightSet).2]
  have hP : P_comm = csHist P_finset := P_comm_eq_csHist
  have hR : R_comm = csHist R_finset := trieToComm_eq_csHist_of_bit R_trie R_bit
  funext v
  simp only [X0_rightSet, ← hR]
  rw [sum_csSingle_eq_csHist, ← hP]

/-! ### 6. Equation (3) and Theorem 1 persistent obstruction -/

def csSumPow {α : Type*} [Fintype α] [DecidableEq α] (F : CommSeries α) : ℕ → CommSeries α
  | 0 => fun _ => 0
  | n + 1 => csAdd (csSumPow F n) (csPow F n)

def csWeightedSumPow {α : Type*} [Fintype α] [DecidableEq α] (F : CommSeries α) : ℕ → CommSeries α
  | 0 => fun _ => 0
  | n + 1 => csAdd (csWeightedSumPow F n) (fun v => ((n + 1 : ℕ) : ℤ) * csPow F n v)

theorem csMul_one_sub_sumPow {α : Type*} [Fintype α] [DecidableEq α] (F : CommSeries α) :
    ∀ n : ℕ, csMul (csSub csOne F) (csSumPow F n) = csSub csOne (csPow F n)
  | 0 => by
    funext v
    simp [csSumPow, csPow, csMul, csSub]
  | n + 1 => by
    rw [csSumPow, csMul_add, csMul_one_sub_sumPow F n, csSub_mul, csOne_mul, csPow]
    funext v; simp only [csAdd, csSub]; ring

theorem csMul_one_sub_weightedSumPow {α : Type*} [Fintype α] [DecidableEq α] (F : CommSeries α) :
    ∀ n : ℕ, csMul (csSub csOne F) (csWeightedSumPow F n) =
      csSub (csSumPow F (n + 1)) (fun v => ((n + 1 : ℕ) : ℤ) * csPow F n v)
  | 0 => by
    funext v
    simp only [csWeightedSumPow, csSumPow, csPow, csMul, csAdd, csSub, mul_zero,
      Finset.sum_const_zero, Nat.cast_one, one_mul, zero_add, sub_self]
  | n + 1 => by
    rw [csWeightedSumPow, csMul_add, csMul_one_sub_weightedSumPow F n]
    have hterm : csMul (csSub csOne F) (fun v => ((n + 1 : ℕ) : ℤ) * csPow F n v) =
        fun v => ((n + 1 : ℕ) : ℤ) * csPow F n v - ((n + 1 : ℕ) : ℤ) * csPow F (n + 1) v := by
      have hscale : ∀ G : CommSeries α,
          csMul G (fun v => ((n + 1 : ℕ) : ℤ) * csPow F n v) =
          fun v => ((n + 1 : ℕ) : ℤ) * csMul G (csPow F n) v := by
        intro G; funext v; unfold csMul; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [hscale, csSub_mul, csOne_mul]
      funext v; simp only [csSub, csPow]; ring
    rw [hterm]
    funext v
    simp only [csAdd, csSub, csSumPow]
    push_cast; ring

theorem csD_zero_eq_one {α : Type*} [Fintype α] [DecidableEq α] : csD (α := α) 0 = 1 := by
  simp [csD]

theorem slice0_treeExcess_X_pow (r : ℕ) :
    slice0 (treeExcess (codePowFinset X_finset r)) =
      csMul (csMul P_comm Q_comm) (csSumPow C_comm r) := by
  apply csMul_left_cancel_of_const_one (P := csD (α := Fin 2)) csD_zero_eq_one
  have hD := congrArg slice0 (csD_mul_treeExcess (codePowFinset X_finset r))
  rw [slice0_csMul, slice0_csD, csHist_codePowFinset X_finset X_isCode r] at hD
  have hrhs : slice0 (csSub csOne (csPow (csHist X_finset) r)) = csSub csOne (csPow C_comm r) := by
    funext v
    have h1 : slice0 (csOne (α := Fin 3)) v = csOne (α := Fin 2) v := by
      unfold slice0 csOne
      have h0 : (![v 0, v 1, 0] : Fin 3 → ℕ) = 0 ↔ v = 0 := by
        constructor
        · intro h; funext c; fin_cases c
          · exact congrFun h 0
          · exact congrFun h 1
        · intro h; subst h; funext c; fin_cases c <;> rfl
      simp only [h0]
    have h2 : slice0 (csPow (csHist X_finset) r) v = csPow C_comm r v := by
      rw [slice0_csPow, slice0_csHist_X]
    change slice0 csOne v - slice0 (csPow (csHist X_finset) r) v = csOne v - csPow C_comm r v
    rw [h1, h2]
  rw [hrhs] at hD
  rw [hD, ← csMul_one_sub_sumPow C_comm r, one_sub_C_comm]
  rw [← csMul_assoc, csMul_comm P_comm (csD (α := Fin 2)), csMul_assoc, csMul_assoc, ← csMul_assoc P_comm]

theorem slice1_treeExcess_X_pow (m : ℕ) :
    slice1 (treeExcess (codePowFinset X_finset (m + 1))) =
      csAdd
        (fun v => ((m + 1 : ℕ) : ℤ) * csMul (csMul tau_comm Q_comm) (csPow C_comm m) v)
        (csMul (csMul (csMul P_comm Q_comm) (csMul P_comm Q_comm)) (csWeightedSumPow C_comm m)) := by
  apply csMul_left_cancel_of_const_one (P := csD (α := Fin 2)) csD_zero_eq_one
  have hD := congrArg slice1 (csD_mul_treeExcess (codePowFinset X_finset (m + 1)))
  rw [slice1_csMul, slice0_csD, slice1_csD, csHist_codePowFinset X_finset X_isCode (m + 1)] at hD
  have hneg : csMul (fun v => -csOne v) (slice0 (treeExcess (codePowFinset X_finset (m + 1)))) =
      fun v => -slice0 (treeExcess (codePowFinset X_finset (m + 1))) v := by
    have hscale : ∀ F : CommSeries (Fin 2), csMul (fun v => -csOne v) F = fun v => -csMul csOne F v := by
      intro F; funext v; unfold csMul; rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [hscale, csOne_mul]
  rw [hneg, slice0_treeExcess_X_pow (m + 1)] at hD
  have hrhs : slice1 (csSub csOne (csPow (csHist X_finset) (m + 1))) =
      fun v => -(((m + 1 : ℕ) : ℤ) * csMul L_comm (csPow C_comm m) v) := by
    have h1 : slice1 (csOne (α := Fin 3)) = fun _ => 0 := by
      funext v; unfold slice1 csOne
      have : (![v 0, v 1, 1] : Fin 3 → ℕ) ≠ 0 := by intro h; have := congrFun h 2; simp at this
      simp [this]
    funext v
    change slice1 csOne v - slice1 (csPow (csHist X_finset) (m + 1)) v = _
    rw [h1, slice1_csPow, slice0_csHist_X, slice1_csHist_X]
    ring
  rw [hrhs] at hD
  have hLHS : csMul (csD (α := Fin 2)) (slice1 (treeExcess (codePowFinset X_finset (m + 1)))) =
      csSub (csMul (csMul P_comm Q_comm) (csSumPow C_comm (m + 1)))
        (fun v => ((m + 1 : ℕ) : ℤ) * csMul L_comm (csPow C_comm m) v) := by
    funext v
    have hAt := congrFun hD v
    simp only [csAdd, csSub] at hAt ⊢
    linarith
  rw [hLHS]
  rw [csMul_add]
  have hterm1 : csMul (csD (α := Fin 2))
        (fun v => ((m + 1 : ℕ) : ℤ) * csMul (csMul tau_comm Q_comm) (csPow C_comm m) v) =
      fun v => ((m + 1 : ℕ) : ℤ) *
        csMul (csMul tau_comm (csMul (csD (α := Fin 2)) Q_comm)) (csPow C_comm m) v := by
    have hsc : ∀ G H : CommSeries (Fin 2),
        csMul G (fun v => ((m + 1 : ℕ) : ℤ) * H v) = fun v => ((m + 1 : ℕ) : ℤ) * csMul G H v := by
      intro G H; funext v; unfold csMul; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [hsc]
    funext v; congr 1
    rw [← csMul_assoc, ← csMul_assoc]
    congr 1
    rw [csMul_comm (csD (α := Fin 2)) tau_comm, csMul_assoc]
  have hterm2 : csMul (csD (α := Fin 2))
        (csMul (csMul (csMul P_comm Q_comm) (csMul P_comm Q_comm)) (csWeightedSumPow C_comm m)) =
      csMul (csMul P_comm Q_comm)
        (csSub (csSumPow C_comm (m + 1)) (fun v => ((m + 1 : ℕ) : ℤ) * csPow C_comm m v)) := by
    rw [← csMul_one_sub_weightedSumPow C_comm m, one_sub_C_comm]
    have hrearr : csMul (csD (α := Fin 2)) (csMul (csMul P_comm Q_comm) (csMul P_comm Q_comm)) =
        csMul (csMul P_comm Q_comm) (csMul P_comm (csMul (csD (α := Fin 2)) Q_comm)) := by
      rw [csMul_comm (csD (α := Fin 2)), csMul_assoc]
      congr 1
      rw [csMul_comm (csMul P_comm Q_comm), ← csMul_assoc, csMul_comm (csD (α := Fin 2)) P_comm,
        csMul_assoc]
    rw [← csMul_assoc, hrearr, csMul_assoc]
  rw [hterm1, hterm2, csMul_sub, L_comm, csSub_mul]
  have hsc2 : csMul (csMul P_comm Q_comm) (fun v => ((m + 1 : ℕ) : ℤ) * csPow C_comm m v) =
      fun v => ((m + 1 : ℕ) : ℤ) * csMul (csMul P_comm Q_comm) (csPow C_comm m) v := by
    funext v; unfold csMul; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring
  rw [hsc2]
  funext v
  simp only [csAdd, csSub]
  ring

noncomputable def polyF : Polynomial ℤ := polyOfList [1, 0, 0, 1]
noncomputable def polyG : Polynomial ℤ := polyOfList [1, 1, 1, 0, 2]

theorem polyF_eq : polyF = 1 + Polynomial.X ^ 3 := by
  simp [polyF, polyOfList, pow_succ]
  ring

theorem polyG_eq : polyG = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X ^ 4 := by
  simp [polyG, polyOfList, pow_succ]
  ring

theorem coeff_mul_polyF (p : Polynomial ℤ) (j : ℕ) :
    (p * polyF).coeff j = p.coeff j + if 3 ≤ j then p.coeff (j - 3) else 0 := by
  rw [polyF_eq, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']

theorem polyF_pow_coeff_gt : ∀ (k j : ℕ), 3 * k < j → (polyF ^ k).coeff j = 0
  | 0, j, hj => by
    simp only [pow_zero, Polynomial.coeff_one]
    have : j ≠ 0 := by omega
    simp [this]
  | k + 1, j, hj => by
    rw [pow_succ, coeff_mul_polyF]
    have h1 : (polyF ^ k).coeff j = 0 := polyF_pow_coeff_gt k j (by omega)
    rw [h1, zero_add]
    split_ifs with h3
    · exact polyF_pow_coeff_gt k (j - 3) (by omega)
    · rfl

theorem polyF_pow_coeff_mod : ∀ (k j : ℕ), j % 3 ≠ 0 → (polyF ^ k).coeff j = 0
  | 0, j, hj => by
    simp only [pow_zero, Polynomial.coeff_one]
    have : j ≠ 0 := by omega
    simp [this]
  | k + 1, j, hj => by
    rw [pow_succ, coeff_mul_polyF]
    have h1 : (polyF ^ k).coeff j = 0 := polyF_pow_coeff_mod k j hj
    rw [h1, zero_add]
    split_ifs with h3
    · exact polyF_pow_coeff_mod k (j - 3) (by omega)
    · rfl

theorem polyF_pow_coeff_top : ∀ k : ℕ, (polyF ^ k).coeff (3 * k) = 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, coeff_mul_polyF]
    have h1 : (polyF ^ k).coeff (3 * (k + 1)) = 0 := polyF_pow_coeff_gt k (3 * (k + 1)) (by omega)
    have h3 : 3 ≤ 3 * (k + 1) := by omega
    have hsub : 3 * (k + 1) - 3 = 3 * k := by omega
    simp only [h1, zero_add, h3, ite_true, hsub]
    exact polyF_pow_coeff_top k

theorem polyF_pow_mul_polyG_coeff_zero (m : ℕ) :
    (polyF ^ m * polyG).coeff (3 * (m + 1)) = 0 := by
  rw [polyG_eq]
  have hexp : polyF ^ m * (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X ^ 4) =
      polyF ^ m + polyF ^ m * Polynomial.X + polyF ^ m * Polynomial.X ^ 2 +
        Polynomial.C 2 * (polyF ^ m * Polynomial.X ^ 4) := by ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
  have h0 : (polyF ^ m).coeff (3 * (m + 1)) = 0 := polyF_pow_coeff_gt m _ (by omega)
  have h1 : (polyF ^ m * Polynomial.X).coeff (3 * (m + 1)) = 0 := by
    have hsucc : 3 * (m + 1) = (3 * (m + 1) - 1) + 1 := by omega
    rw [hsucc, Polynomial.coeff_mul_X]
    exact polyF_pow_coeff_gt m _ (by omega)
  have h2 : (polyF ^ m).coeff (3 * (m + 1) - 2) = 0 := polyF_pow_coeff_gt m _ (by omega)
  have h3 : (if 4 ≤ 3 * (m + 1) then (polyF ^ m).coeff (3 * (m + 1) - 4) else 0) = 0 := by
    split_ifs with h4
    · exact polyF_pow_coeff_mod m (3 * (m + 1) - 4) (by omega)
    · rfl
  have h2le : 2 ≤ 3 * (m + 1) := by omega
  simp only [h0, h1, h2le, ite_true, h2, h3, mul_zero, add_zero]

theorem hasLeadingWeight_weightedSumPow_C :
    ∀ m : ℕ, HasLeadingWeight (csWeightedSumPow C_comm m) (2 * (m : ℤ) - 2)
      (if m = 0 then 0 else Polynomial.C (m : ℤ) * polyF ^ (m - 1))
  | 0 => by
    simp only [csWeightedSumPow, ite_true]
    exact ⟨fun _ _ h => absurd rfl h, fun _ => by simp⟩
  | m + 1 => by
    rw [csWeightedSumPow]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have htop := (sec6_weight_C.pow m).scale ((m + 1 : ℕ) : ℤ)
    have hM : (m : ℤ) * 2 = 2 * ((m + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
    rw [hM] at htop
    have hprev := hasLeadingWeight_weightedSumPow_C m
    have hprev0 : HasLeadingWeight (csWeightedSumPow C_comm m) (2 * ((m + 1 : ℕ) : ℤ) - 2) 0 :=
      hprev.zero_of_lt (by push_cast; omega)
    simpa [polyF] using hprev0.add htop

theorem slice1_treeExcess_X_pow_leadingWeight (m : ℕ) :
    HasLeadingWeight (slice1 (treeExcess (codePowFinset X_finset (m + 1)))) (2 * (m : ℤ))
      (polyF ^ m * (Polynomial.C ((m + 1 : ℕ) : ℤ) * polyG - polyF)) := by
  rw [slice1_treeExcess_X_pow m]
  have hPQ : HasLeadingWeight (csMul P_comm Q_comm) 1 polyF := by
    have h := sec6_weight_P.mul sec6_weight_Q
    have hpol : polyOfList [1, 1] * polyOfList [1, -1, 1] = polyF := by
      simp [polyOfList, polyF]; ring
    simpa [hpol] using h
  have htauQ : HasLeadingWeight (csMul tau_comm Q_comm) 0 (polyG - polyF) := by
    have h := sec6_weight_tau.mul sec6_weight_Q
    have hpol : polyOfList [0, 1, 2] * polyOfList [1, -1, 1] = polyG - polyF := by
      simp [polyOfList, polyG, polyF]; ring
    simpa [hpol] using h
  have hterm1 : HasLeadingWeight
      (fun v => ((m + 1 : ℕ) : ℤ) * csMul (csMul tau_comm Q_comm) (csPow C_comm m) v)
      (2 * (m : ℤ))
      (Polynomial.C ((m + 1 : ℕ) : ℤ) * ((polyG - polyF) * polyF ^ m)) := by
    have h := (htauQ.mul (sec6_weight_C.pow m)).scale ((m + 1 : ℕ) : ℤ)
    have hM : (0 : ℤ) + (m : ℤ) * 2 = 2 * (m : ℤ) := by ring
    rwa [hM] at h
  have hterm2 : HasLeadingWeight
      (csMul (csMul (csMul P_comm Q_comm) (csMul P_comm Q_comm)) (csWeightedSumPow C_comm m))
      (2 * (m : ℤ))
      (Polynomial.C (m : ℤ) * polyF ^ (m + 1)) := by
    have hPQ2 := hPQ.mul hPQ
    have hw := hasLeadingWeight_weightedSumPow_C m
    have hmul := hPQ2.mul hw
    have hM : (1 + 1 : ℤ) + (2 * (m : ℤ) - 2) = 2 * (m : ℤ) := by ring
    rw [hM] at hmul
    have hpol : (polyF * polyF) * (if m = 0 then 0 else Polynomial.C (m : ℤ) * polyF ^ (m - 1)) =
        Polynomial.C (m : ℤ) * polyF ^ (m + 1) := by
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        ring
    rwa [hpol] at hmul
  have hsum := hterm1.add hterm2
  have hpol : Polynomial.C ((m + 1 : ℕ) : ℤ) * ((polyG - polyF) * polyF ^ m) +
      Polynomial.C (m : ℤ) * polyF ^ (m + 1) =
      polyF ^ m * (Polynomial.C ((m + 1 : ℕ) : ℤ) * polyG - polyF) := by
    push_cast
    rw [map_add, map_one, pow_succ]
    ring
  rwa [hpol] at hsum

theorem treeExcess_X_pow_neg_one (r : ℕ) (hr : 1 ≤ r) :
    treeExcess (codePowFinset X_finset r) ![8 * r - 2, 3 * r, 1] = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hlw := (slice1_treeExcess_X_pow_leadingWeight m).2 (3 * (m + 1))
  have hnn : (0 : ℤ) ≤ 2 * (m : ℤ) + 2 * ((3 * (m + 1) : ℕ) : ℤ) := by omega
  have hto : (2 * (m : ℤ) + 2 * ((3 * (m + 1) : ℕ) : ℤ)).toNat = 8 * (m + 1) - 2 := by omega
  simp only [hnn, ite_true, hto] at hlw
  change treeExcess (codePowFinset X_finset (m + 1)) ![8 * (m + 1) - 2, 3 * (m + 1), 1] = _ at hlw
  rw [hlw]
  have hexp : polyF ^ m * (Polynomial.C ((m + 1 : ℕ) : ℤ) * polyG - polyF) =
      Polynomial.C ((m + 1 : ℕ) : ℤ) * (polyF ^ m * polyG) - polyF ^ (m + 1) := by
    rw [pow_succ]; ring
  rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, polyF_pow_mul_polyG_coeff_zero m,
    polyF_pow_coeff_top (m + 1)]
  ring

/-- Section 5 concrete `(6, 3, 1)` counts: `multinomial (6, 3, 1) = 840`, blocked sum `= 841`,
and prefix-tree excess `= -1`. -/
theorem sec5_multinomial_6_3_1 :
    Nat.multinomial Finset.univ (![6, 3, 1] : Fin 3 → ℕ) = 840 := by
  decide

theorem sec5_treeExcess_X_6_3_1 :
    treeExcess X_finset ![6, 3, 1] = -1 := by
  have h := treeExcess_X_pow_neg_one 1 le_rfl
  have h1 : codePowFinset X_finset 1 = X_finset := by
    ext w; simp [codePowFinset]
  rw [h1] at h
  exact h

theorem X_pow_not_commutativelyPrefix (r : ℕ) (hr : 1 ≤ r) :
    ¬ IsCommutativelyPrefix (codePow (X_finset : Set (List (Fin 3))) r) := by
  rw [← codePowFinset_coe]
  intro hcp
  have hne : ∀ w ∈ codePowFinset X_finset r, w ≠ [] := by
    intro w hw
    have hw' : w ∈ codePow (X_finset : Set (List (Fin 3))) r := by
      rw [← codePowFinset_coe]; exact hw
    rcases hw' with ⟨l, hlen, hl, rfl⟩
    cases l with
    | nil => simp at hlen; omega
    | cons u us =>
      intro hfl
      have hu0 : u = [] := (List.append_eq_nil_iff.mp hfl).1
      exact X_isCode.1 u (hl u List.mem_cons_self) hu0
  have hall := (prefix_tree_criterion (codePowFinset X_finset r) hne).mp hcp
  have hneg := treeExcess_X_pow_neg_one r hr
  have hge := hall ![8 * r - 2, 3 * r, 1]
  omega

theorem theorem_1_no_commutatively_prefix_power_proof :
    ∃ X : Finset (List (Fin 3)),
      IsCode (X : Set (List (Fin 3))) ∧
      X.card = 342 ∧
      (∀ w ∈ X, w.length ≤ 18) ∧
      (∃ w ∈ X, w.length = 18) ∧
      ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow (X : Set (List (Fin 3))) r) :=
  ⟨X_finset, X_isCode, X_card, X_len_le, X_has_len_18, X_pow_not_commutativelyPrefix⟩

theorem theorem_1_obstruction_and_extensions_proof :
    ∃ X : Finset (List (Fin 3)),
      IsCode (X : Set (List (Fin 3))) ∧
      X.card = 342 ∧
      (∀ w ∈ X, w.length ≤ 18) ∧
      (∃ w ∈ X, w.length = 18) ∧
      ¬ IsCompleteCode (X : Set (List (Fin 3))) ∧
      (let w₀ : List (Fin 3) := [2, 2, 0, 1, 2, 1]
       w₀ ∉ X ∧ IsCode (insert w₀ (X : Set (List (Fin 3))))) ∧
      (∀ r : ℕ, 1 ≤ r →
        treeExcess (codePowFinset X r) ![8 * r - 2, 3 * r, 1] = -1) ∧
      (∀ Z : Set (List (Fin 3)), IsCode Z → (X : Set (List (Fin 3))) ⊆ Z →
        ∀ r : ℕ, 1 ≤ r → ¬ IsCommutativelyPrefix (codePow Z r)) := by
  refine ⟨X_finset, X_isCode, X_card, X_len_le, X_has_len_18, X_not_complete,
    ⟨word_zzabzb_not_mem_X, X_insert_zzabzb_isCode⟩, treeExcess_X_pow_neg_one, ?_⟩
  intro Z _ hXZ r hr hcpZ
  exact X_pow_not_commutativelyPrefix r hr (hcpZ.mono (codePow_mono hXZ r))

/-! ### 7. Section 6 uniform right-part comparison `X₀` and probability-simplex identities -/

theorem PQ_biv_all_nonneg : PQ_biv.all (fun x => decide (0 ≤ x.2)) = true := by
  decide

theorem PQ_comm_nonneg (v : Fin 2 → ℕ) : 0 ≤ csMul P_comm Q_comm v := by
  have h : csMul P_comm Q_comm = bivEval PQ_biv := by
    rw [PQ_biv, bivEval_bivMul, bivEval_bivOfTrie, bivEval_bivOfTrie]
    rfl
  rw [h]
  exact bivEval_nonneg_of_all PQ_biv PQ_biv_all_nonneg v

def lift2 (F : CommSeries (Fin 2)) : CommSeries (Fin 3) :=
  fun v => if v 2 = 0 then F ![v 0, v 1] else 0

theorem lift2_csAdd (F G : CommSeries (Fin 2)) :
    lift2 (csAdd F G) = csAdd (lift2 F) (lift2 G) := by
  funext v; by_cases h : v 2 = 0 <;> simp [lift2, csAdd, h]

theorem lift2_csSub (F G : CommSeries (Fin 2)) :
    lift2 (csSub F G) = csSub (lift2 F) (lift2 G) := by
  funext v; by_cases h : v 2 = 0 <;> simp [lift2, csSub, h]

theorem lift2_csOne : lift2 (csOne (α := Fin 2)) = csOne (α := Fin 3) := by
  funext v; unfold lift2 csOne
  by_cases hv2 : v 2 = 0
  · simp only [hv2, ite_true]
    have hiff : (![v 0, v 1] : Fin 2 → ℕ) = 0 ↔ v = 0 := by
      constructor
      · intro h; funext c; fin_cases c
        · exact congrFun h 0
        · exact congrFun h 1
        · exact hv2
      · intro h; subst h; funext c; fin_cases c <;> rfl
    simp [hiff]
  · simp only [hv2, ite_false]
    have hne : v ≠ 0 := fun h => hv2 (by rw [h]; rfl)
    simp [hne]

theorem lift2_csSingle (i j : ℕ) :
    lift2 (csSingle ![i, j]) = csSingle ![i, j, 0] := by
  funext v; unfold lift2 csSingle
  by_cases hv2 : v 2 = 0
  · simp only [hv2, ite_true]
    have hiff : (![v 0, v 1] : Fin 2 → ℕ) = ![i, j] ↔ v = ![i, j, 0] := by
      constructor
      · intro h; funext c; fin_cases c
        · exact congrFun h 0
        · exact congrFun h 1
        · exact hv2
      · intro h; subst h; funext c; fin_cases c <;> rfl
    simp [hiff]
  · simp only [hv2, ite_false]
    have hne : v ≠ ![i, j, 0] := fun h => hv2 (by rw [h]; rfl)
    simp [hne]

theorem lift2_csMul (F G : CommSeries (Fin 2)) :
    lift2 (csMul F G) = csMul (lift2 F) (lift2 G) := by
  funext v
  unfold lift2 csMul
  by_cases hv2 : v 2 = 0
  · simp only [hv2, ite_true]
    refine Finset.sum_bij (fun u _ => ![u 0, u 1, 0]) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_boxFinset] at hu ⊢
      intro c; fin_cases c
      · exact hu 0
      · exact hu 1
      · exact Nat.zero_le _
    · intro u₁ _ u₂ _ h
      funext c; fin_cases c
      · exact congrFun h 0
      · exact congrFun h 1
    · intro w hw
      rw [mem_boxFinset] at hw
      have hw2 : w 2 = 0 := by have := hw 2; omega
      refine ⟨![w 0, w 1], mem_boxFinset.mpr (fun c => by
        fin_cases c; exact hw 0; exact hw 1), ?_⟩
      funext c; fin_cases c <;> simp [hw2]
    · intro u _
      have h0 : (![u 0, u 1, 0] : Fin 3 → ℕ) 2 = 0 := rfl
      simp only [h0, ite_true, Nat.sub_zero]
      congr 1
      · congr 1; funext c; fin_cases c <;> rfl
      · congr 1; funext c; fin_cases c <;> rfl
  · simp only [hv2, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu2 : u 2 = 0
    · simp [hu2, hv2]
    · simp [hu2]

theorem lift2_csD :
    lift2 (csD (α := Fin 2)) = csAdd (csD (α := Fin 3)) (csSingle ![0, 0, 1]) := by
  funext v
  unfold lift2 csD csAdd csSingle
  by_cases hv2 : v 2 = 0
  · simp only [hv2, ite_true]
    have hne : v ≠ ![0, 0, 1] := fun h => by have := congrFun h 2; simp at this; omega
    simp only [hne, ite_false, add_zero]
    have h0 : (![v 0, v 1] : Fin 2 → ℕ) = 0 ↔ v = 0 := by
      constructor
      · intro h; funext c; fin_cases c
        · exact congrFun h 0
        · exact congrFun h 1
        · exact hv2
      · intro h; subst h; funext c; fin_cases c <;> rfl
    have hex : (∃ c : Fin 2, (![v 0, v 1] : Fin 2 → ℕ) = Pi.single c 1) ↔
        (∃ c : Fin 3, v = Pi.single c 1) := by
      constructor
      · rintro ⟨c, hc⟩
        fin_cases c
        · exact ⟨0, by funext i; fin_cases i; exact congrFun hc 0; exact congrFun hc 1; exact hv2⟩
        · exact ⟨1, by funext i; fin_cases i; exact congrFun hc 0; exact congrFun hc 1; exact hv2⟩
      · rintro ⟨c, rfl⟩
        fin_cases c
        · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
        · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
        · simp at hv2
    simp only [h0, hex]
    by_cases hv0 : v = 0 <;> by_cases hv1 : ∃ c : Fin 3, v = Pi.single c 1 <;> simp [hv0, hv1]
  · simp only [hv2, ite_false]
    have h0 : v ≠ 0 := fun h => hv2 (by rw [h]; rfl)
    simp only [h0, ite_false]
    by_cases hv : v = ![0, 0, 1]
    · subst hv
      have hex : ∃ c : Fin 3, (![0, 0, 1] : Fin 3 → ℕ) = Pi.single c 1 :=
        ⟨2, by funext i; fin_cases i <;> rfl⟩
      simp [hex]
    · have hnex : ¬ ∃ c : Fin 3, v = Pi.single c 1 := by
        rintro ⟨c, rfl⟩
        fin_cases c
        · exact hv2 rfl
        · exact hv2 rfl
        · exact hv (by funext i; fin_cases i <;> rfl)
      simp [hv, hnex]

theorem csHist_X0_eq :
    csHist X0_finset =
      csAdd (lift2 C_comm) (csMul (csSingle ![0, 0, 1]) (lift2 (csMul P_comm R_comm))) := by
  funext v
  by_cases hv2 : v 2 = 0
  · have hv : v = ![v 0, v 1, 0] := by funext c; fin_cases c <;> simp [hv2]
    have h0 := congrFun slice0_csHist_X0 ![v 0, v 1]
    unfold slice0 at h0
    have hmul0 : csMul (csSingle ![0, 0, 1]) (lift2 (csMul P_comm R_comm)) v = 0 := by
      unfold csMul csSingle
      apply Finset.sum_eq_zero
      intro u hu
      have hle := mem_boxFinset.mp hu 2
      have hne : u ≠ ![0, 0, 1] := fun h => by rw [h] at hle; simp at hle; omega
      simp [hne]
    unfold csAdd
    rw [hmul0, add_zero]
    simp only [lift2, hv2, ite_true]
    conv_lhs => rw [hv]
    exact h0
  · by_cases hv1 : v 2 = 1
    · have hv : v = ![v 0, v 1, 1] := by funext c; fin_cases c <;> simp [hv1]
      have h1 := congrFun slice1_csHist_X0 ![v 0, v 1]
      unfold slice1 at h1
      have hmul1 : csMul (csSingle ![0, 0, 1]) (lift2 (csMul P_comm R_comm)) v =
          csMul P_comm R_comm ![v 0, v 1] := by
        unfold csMul csSingle lift2
        let u₀ : Fin 3 → ℕ := ![0, 0, 1]
        have hu₀ : u₀ ∈ boxFinset v := mem_boxFinset.mpr fun c => by
          fin_cases c <;> simp [u₀, hv1]
        rw [Finset.sum_eq_single u₀]
        · have hsub2 : v 2 - u₀ 2 = 0 := by simp [u₀, hv1]
          simp only [u₀, ite_true, one_mul, hsub2]
          apply congrArg (csMul P_comm R_comm)
          funext c; fin_cases c <;> simp
        · intro u _ hne
          change u ≠ ![0, 0, 1] at hne
          simp [hne]
        · intro h; exact absurd hu₀ h
      unfold csAdd
      simp only [lift2, hv2, ite_false, zero_add]
      change csHist X0_finset v = csMul (csSingle ![0, 0, 1]) (lift2 (csMul P_comm R_comm)) v
      rw [hmul1]
      conv_lhs => rw [hv]
      exact h1
    · have hge2 : 2 ≤ v 2 := by omega
      have hlhs : csHist X0_finset v = 0 := by
        unfold csHist
        have hfilt : X0_finset.filter (fun w => ∀ c : Fin 3, w.count c = v c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w hw hcnt
          have h2 := hcnt 2
          rcases mem_buildMarkedCode_or X0_rightSet hw with ⟨c, _, rfl⟩ | ⟨p, _, q, _, rfl⟩
          · rw [count_embed2_two] at h2; omega
          · have h1' : ([2] : List (Fin 3)).count (2 : Fin 3) = 1 := rfl
            simp only [List.count_append, count_embed2_two, h1', zero_add, add_zero] at h2
            omega
        rw [Finset.filter_congr_decidable, hfilt, Finset.card_empty, Nat.cast_zero]
      have hmul2 : csMul (csSingle ![0, 0, 1]) (lift2 (csMul P_comm R_comm)) v = 0 := by
        unfold csMul csSingle lift2
        apply Finset.sum_eq_zero
        intro u _
        by_cases hu : u = ![0, 0, 1]
        · subst hu
          have hsub : v 2 - 1 ≠ 0 := by omega
          simp [hsub]
        · simp [hu]
      unfold csAdd
      rw [hlhs]
      simp only [lift2, hv2, ite_false, zero_add]
      exact hmul2.symm

theorem treeExcess_X0_eq :
    treeExcess X0_finset =
      csMul (lift2 (csMul P_comm Q_comm))
        (csAdd csOne
          (csMul (csSingle ![1, 1, 1])
            (csAdd csOne (csMul (csSingle ![0, 0, 1]) (csMult (α := Fin 3)))))) := by
  apply csMul_left_cancel_of_const_one (P := csD (α := Fin 3)) csD_zero_eq_one
  rw [csD_mul_treeExcess, csHist_X0_eq]
  have h1 : csMul (csSingle ![0, 0, 1]) (csSingle ![1, 1, 0]) = csSingle ![1, 1, 1] := by
    funext v; unfold csMul csSingle
    by_cases hv : v = ![1, 1, 1]
    · subst hv
      let u₀ : Fin 3 → ℕ := ![0, 0, 1]
      have hu₀ : u₀ ∈ boxFinset (![1, 1, 1] : Fin 3 → ℕ) := mem_boxFinset.mpr fun c => by
        fin_cases c <;> decide
      rw [Finset.sum_eq_single u₀]
      · have hsub : (fun c : Fin 3 => (![1, 1, 1] : Fin 3 → ℕ) c - u₀ c) = ![1, 1, 0] := by
          funext c; fin_cases c <;> rfl
        simp [u₀, hsub]
      · intro u _ hne
        change u ≠ ![0, 0, 1] at hne
        simp [hne]
      · intro h; exact absurd hu₀ h
    · simp only [hv, ite_false]
      apply Finset.sum_eq_zero
      intro u hu
      by_cases hu0 : u = ![0, 0, 1]
      · subst hu0
        have hne : (fun c : Fin 3 => v c - (![0, 0, 1] : Fin 3 → ℕ) c) ≠ ![1, 1, 0] := by
          intro heq
          apply hv
          have hle := mem_boxFinset.mp hu
          funext c; fin_cases c
          · have := congrFun heq 0; simp at this; exact this
          · have := congrFun heq 1; simp at this; exact this
          · have h2 := congrFun heq 2
            have hle2 : 1 ≤ v 2 := hle 2
            change v 2 - 1 = 0 at h2
            change v 2 = 1
            omega
        simp [hne]
      · simp [hu0]
  have hLHS : csSub csOne (csAdd (lift2 C_comm)
        (csMul (csSingle ![0, 0, 1]) (lift2 (csMul P_comm R_comm)))) =
      csMul (lift2 (csMul P_comm Q_comm))
        (csAdd (csD (α := Fin 3))
          (csMul (csSingle ![1, 1, 1]) (lift2 (csD (α := Fin 2))))) := by
    have hsubC : csSub csOne (lift2 C_comm) =
        csMul (lift2 (csMul P_comm Q_comm)) (lift2 (csD (α := Fin 2))) := by
      rw [← lift2_csOne, ← lift2_csSub, one_sub_C_comm, ← lift2_csMul]
      congr 1
      rw [csMul_assoc, csMul_comm (csD (α := Fin 2)) Q_comm, ← csMul_assoc]
    have hPR : csMul P_comm R_comm =
        csSub (csMul P_comm Q_comm)
          (csMul (csMul P_comm Q_comm) (csMul (csSingle ![1, 1]) (csD (α := Fin 2)))) := by
      rw [R_comm_eq, csMul_sub]
      congr 1
      rw [csMul_assoc P_comm Q_comm]
      congr 1
      rw [csMul_comm (csSingle ![1, 1]), csMul_assoc, csMul_comm (csD (α := Fin 2)),
        csMul_assoc]
    have hliftPR : lift2 (csMul P_comm R_comm) =
        csSub (lift2 (csMul P_comm Q_comm))
          (csMul (lift2 (csMul P_comm Q_comm))
            (csMul (csSingle ![1, 1, 0]) (lift2 (csD (α := Fin 2))))) := by
      rw [hPR, lift2_csSub, lift2_csMul (csMul P_comm Q_comm),
        lift2_csMul (csSingle ![1, 1]), lift2_csSingle]
    rw [hliftPR, csMul_sub]
    have hz : csMul (csSingle ![0, 0, 1])
          (csMul (lift2 (csMul P_comm Q_comm)) (csMul (csSingle ![1, 1, 0]) (lift2 (csD (α := Fin 2))))) =
        csMul (lift2 (csMul P_comm Q_comm))
          (csMul (csSingle ![1, 1, 1]) (lift2 (csD (α := Fin 2)))) := by
      rw [← csMul_assoc, csMul_comm (csSingle ![0, 0, 1]), csMul_assoc]
      congr 1
      rw [← csMul_assoc, h1]
    rw [hz]
    have hstep : ∀ A B C' : CommSeries (Fin 3),
        csSub csOne (csAdd A (csSub B C')) = csAdd (csSub (csSub csOne A) B) C' := by
      intro A B C'; funext v; simp only [csAdd, csSub]; ring
    rw [hstep, hsubC]
    rw [csMul_comm (csSingle ![0, 0, 1]) (lift2 (csMul P_comm Q_comm)), ← csMul_sub,
      ← csMul_add, lift2_csD]
    congr 1
    funext v; simp only [csAdd, csSub]; ring
  rw [hLHS]
  rw [← csMul_assoc, csMul_comm (csD (α := Fin 3)) (lift2 (csMul P_comm Q_comm)), csMul_assoc]
  congr 1
  rw [csMul_add, csMul_one]
  congr 1
  rw [csMul_comm (csD (α := Fin 3)), csMul_assoc]
  congr 1
  rw [csMul_comm _ (csD (α := Fin 3)), csMul_add, csMul_one,
    ← csMul_assoc, csMul_comm (csD (α := Fin 3)) (csSingle ![0, 0, 1]), csMul_assoc,
    csD_mul_csMult, csMul_one, lift2_csD]

theorem treeExcess_X0_nonneg (v : Fin 3 → ℕ) : 0 ≤ treeExcess X0_finset v := by
  rw [treeExcess_X0_eq]
  apply csMul_nonneg
  · intro u
    unfold lift2
    split_ifs
    · exact PQ_comm_nonneg _
    · exact le_rfl
  · intro u
    have hsingle : ∀ a b c w, 0 ≤ csSingle (α := Fin 3) ![a, b, c] w := by
      intro a b c w; unfold csSingle; split_ifs <;> decide
    have h1 : 0 ≤ csOne (α := Fin 3) u := by unfold csOne; split_ifs <;> decide
    have hmult : ∀ w, 0 ≤ csMult (α := Fin 3) w := fun w => Int.natCast_nonneg _
    have h2 : 0 ≤ csMul (csSingle ![1, 1, 1])
        (csAdd csOne (csMul (csSingle ![0, 0, 1]) (csMult (α := Fin 3)))) u := by
      apply csMul_nonneg (hsingle 1 1 1)
      intro w
      have hw1 : 0 ≤ csOne (α := Fin 3) w := by unfold csOne; split_ifs <;> decide
      have hw2 : 0 ≤ csMul (csSingle ![0, 0, 1]) (csMult (α := Fin 3)) w :=
        csMul_nonneg (hsingle 0 0 1) hmult w
      exact add_nonneg hw1 hw2
    exact add_nonneg h1 h2

theorem X0_commutativelyPrefix :
    IsCommutativelyPrefix (X0_finset : Set (List (Fin 3))) :=
  (prefix_tree_criterion X0_finset X0_isCode.1).mpr treeExcess_X0_nonneg

theorem section_6_uniform_right_part_comparison_proof :
    ∃ X₀ : Finset (List (Fin 3)),
      IsCode (X₀ : Set (List (Fin 3))) ∧
      X₀.card = 331 ∧
      IsCommutativelyPrefix (X₀ : Set (List (Fin 3))) ∧
      ∀ r : ℕ, 1 ≤ r → IsCommutativelyPrefix (codePow (X₀ : Set (List (Fin 3))) r) := by
  refine ⟨X0_finset, X0_isCode, X0_card, X0_commutativelyPrefix, ?_⟩
  intro r hr
  exact X0_commutativelyPrefix.codePow X0_isCode hr

/-- Section 6 probability-simplex evaluation: given `a + b + z = 1` in a commutative ring `R`,
evaluating `1 - X` gives `z^2 * τ(a, b) * Q(a, b)` and evaluating `1 - X₀` gives
`z^2 * P(a, b) * a * b * Q(a, b)`. -/
def evalSeries {R : Type*} [CommRing R] (N : ℕ) (F : CommSeries (Fin 2)) (a b : R) : R :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (F ![i, j] : R) * a ^ i * b ^ j

def evalWord {R : Type*} [CommRing R] (w : List (Fin 3)) (a b z : R) : R :=
  a ^ w.count 0 * b ^ w.count 1 * z ^ w.count 2

theorem sec6_simplex_identities {R : Type*} [CommRing R] (a b z : R) (hsum : a + b + z = 1)
    (Pval Qval Cval Rval Sval tauval : R)
    (hC : 1 - Cval = Pval * (1 - a - b) * Qval)
    (hR : Rval = Qval - a * b * (1 - a - b) * Qval)
    (hS : Sval = Rval - a ^ 3 * b ^ 2 * (1 - a - b) * Qval)
    (htau : tauval = a * b * Pval + a ^ 3 * b ^ 2) :
    (1 - (Cval + z * ((Pval - 1) * Rval + Sval)) = z ^ 2 * tauval * Qval) ∧
    (1 - (Cval + z * Pval * Rval) = z ^ 2 * Pval * a * b * Qval) := by
  have hz : 1 - a - b = z := by linear_combination -hsum
  rw [hz] at hC hR hS
  constructor
  · linear_combination hC - z * (Pval - 1) * hR - z * hS - z * hR - z ^ 2 * Qval * htau
  · linear_combination hC - z * Pval * hR

end CommutativePrefixPowers


