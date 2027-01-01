module

public import FullCyclesInPrefixCodes.BaseGroup
public import FullCyclesInPrefixCodes.ThreeCycleGen
public import FullCyclesInPrefixCodes.CodeFoundations
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

set_option autoImplicit false

/-!
# Multiplying the degree by a power of two (§12)

For every odd `k ≥ 3` and every `q = 2^s ≥ 2` (`s ≥ 1`), constructs the complete binary DFA
`expandedDFA hk hq` over state space `BaseState k × Fin q × Fin (11 * q)` with:
- Unbordered trigger word `W = a^q b^q a^{7q} b^{2q}` (length `11 * q`),
- Exact KMP tracker `wNext q t c` on `Fin (11 * q)` (reset to `0` on returning to root),
- Extra 3-cycle `((A_{k-1}, 0) (B_{k-1}, 0) (A_{k-1}, 1))` applied whenever `W` completes,
- `EventuallyReturns (expandedDFA hk hq)`, so `firstReturns (expandedDFA hk hq)` is a finite
  maximal prefix code (and finite maximal code),
- Exact letter orders `m_a = 8kq = 4d` and `m_b = 4kq = 2d`,
- Unreset simulation theorem (`proper_suffixes_aba7bb_stay_in_base_cycle`),
- Minimal image `expandedE = E × Fin q × {0}` of size `d = 2kq` (attained by `b^{2q} L`),
- Interleaved `Y_3 Y_4` / `Y_4 Y_3` commutator isolation giving a 3-cycle in copy `0`,
- Exact group identification: **`dfaGroup = Alt_{2kq}`** (primitive, simple, order `(2kq)!/2`,
  `(2kq - 2)`-transitive, no `2kq`-cycle)!
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### Phase-repeated words and the unbordered trigger word `W = a^q b^q a^{7q} b^{2q}` -/

/-- Repeat each letter of `v` exactly `q` times. -/
def repWord {α : Type*} (q : ℕ) (v : List α) : List α :=
  v.flatMap (fun c => List.replicate q c)

@[simp]
theorem repWord_nil {α : Type*} (q : ℕ) : repWord q ([] : List α) = [] := rfl

@[simp]
theorem repWord_cons {α : Type*} (q : ℕ) (c : α) (v : List α) :
    repWord q (c :: v) = List.replicate q c ++ repWord q v := rfl

theorem repWord_append {α : Type*} (q : ℕ) (u v : List α) :
    repWord q (u ++ v) = repWord q u ++ repWord q v := by
  simp [repWord, List.flatMap_append]

theorem repWord_length {α : Type*} (q : ℕ) (v : List α) :
    (repWord q v).length = q * v.length := by
  induction v with
  | nil => simp
  | cons c v ih => simp [ih]; ring

/-- `W = a^q b^q a^{7q} b^{2q}` (length `11 * q`). -/
def mulW (q : ℕ) : List (Fin 2) :=
  repWord q [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]

/-- `L = \widehat{b a^5 b b}` (length `8 * q`). -/
def mulL (q : ℕ) : List (Fin 2) :=
  repWord q [1, 0, 0, 0, 0, 0, 1, 1]

theorem mulW_length (q : ℕ) : (mulW q).length = 11 * q := by
  simp [mulW]; ring

theorem mulL_length (q : ℕ) : (mulL q).length = 8 * q := by
  simp [mulL]; ring

/-- The `t`-th letter of `W` (`0 ≤ t < 11 * q`). -/
def wLetter (q t : ℕ) : Fin 2 :=
  if (q ≤ t ∧ t < 2 * q) ∨ (9 * q ≤ t ∧ t < 11 * q) then 1 else 0

theorem mulW_eq_replicates (q : ℕ) :
    mulW q =
      List.replicate q 0 ++
        (List.replicate q 1 ++
          (List.replicate (7 * q) 0 ++ List.replicate (2 * q) 1)) := by
  unfold mulW repWord
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.replicate_add]
  have h2 : q + q = 2 * q := by omega
  have h7 : List.replicate q (0 : Fin 2) ++ (List.replicate q 0 ++ (List.replicate q 0 ++
      (List.replicate q 0 ++ (List.replicate q 0 ++ (List.replicate q 0 ++
      (List.replicate q 0 ++ List.replicate (2 * q) 1)))))) =
      List.replicate (7 * q) 0 ++ List.replicate (2 * q) 1 := by
    simp only [← List.append_assoc, ← List.replicate_add]; congr 2; omega
  rw [h2, h7]

theorem mulW_getElem (q t : ℕ) (ht : t < 11 * q) :
    (mulW q)[t]'(by rw [mulW_length]; exact ht) = wLetter q t := by
  simp only [mulW_eq_replicates]
  unfold wLetter
  by_cases h1 : t < q
  · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
    simp [show ¬ (q ≤ t) by omega, show ¬ (9 * q ≤ t) by omega]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases h2 : t < 2 * q
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      simp [show q ≤ t ∧ t < 2 * q by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      by_cases h3 : t < 9 * q
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp [show ¬ (q ≤ t ∧ t < 2 * q) by omega, show ¬ (9 * q ≤ t) by omega]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [show 9 * q ≤ t ∧ t < 11 * q by omega]

theorem mulL_eq_replicates (q : ℕ) :
    mulL q = List.replicate q 1 ++ (List.replicate (5 * q) 0 ++ List.replicate (2 * q) 1) := by
  unfold mulL repWord
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.replicate_add]
  have h2 : q + q = 2 * q := by omega
  have h5 : List.replicate q (0 : Fin 2) ++ (List.replicate q 0 ++ (List.replicate q 0 ++
      (List.replicate q 0 ++ (List.replicate q 0 ++ List.replicate (2 * q) 1)))) =
      List.replicate (5 * q) 0 ++ List.replicate (2 * q) 1 := by
    simp only [← List.append_assoc, ← List.replicate_add]; congr 2; omega
  rw [h2, h5]

/-- Exact KMP transition function for the unbordered word `W = a^q b^q a^{7q} b^{2q}`.
Returns `0` when `t = 11 * q - 1 ∧ c = 1` (completion of `W`). -/
def wNext (q t : ℕ) (c : Fin 2) : ℕ :=
  if c = wLetter q t then
    if t + 1 < 11 * q then t + 1 else 0
  else if c = 0 then
    if t = q ∨ t = 9 * q then q
    else if t = 10 * q then 2 * q + 1
    else 1
  else
    if 3 * q ≤ t ∧ t < 9 * q then q + 1 else 0

theorem wNext_lt {q t : ℕ} (hq : 2 ≤ q) (_ht : t < 11 * q) (c : Fin 2) :
    wNext q t c < 11 * q := by
  unfold wNext; split_ifs <;> omega

theorem wNext_zero_one (q : ℕ) (_hq : 2 ≤ q) : wNext q 0 1 = 0 := by
  simp [wNext, wLetter]

theorem wNext_step_zero {q s : ℕ} (_hq : 2 ≤ q) (_hs : s < 11 * q) :
    wNext q s 0 =
      if s < q then s + 1
      else if s = q ∨ s = 9 * q then q
      else if s = 10 * q then 2 * q + 1
      else if q < s ∧ s < 2 * q then 1
      else if 2 * q ≤ s ∧ s < 9 * q then s + 1
      else 1 := by
  unfold wNext wLetter
  split_ifs <;> omega

theorem wNext_step_one {q s : ℕ} (_hq : 2 ≤ q) (_hs : s < 11 * q) :
    wNext q s 1 =
      if q ≤ s ∧ s < 2 * q then s + 1
      else if 9 * q ≤ s ∧ s < 11 * q then (if s + 1 < 11 * q then s + 1 else 0)
      else if 3 * q ≤ s ∧ s < 9 * q then q + 1
      else 0 := by
  unfold wNext wLetter
  split_ifs <;> omega

/-- `W` is unbordered: no proper nonempty prefix of `W` is also a suffix of `W`. -/
theorem mulW_unbordered {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (hl0 : 0 < l) (hlt : l < 11 * q) :
    (mulW q).take l ≠ (mulW q).drop (11 * q - l) := by
  intro heq
  have hget : ∀ i : ℕ, i < l → wLetter q i = wLetter q (11 * q - l + i) := fun i hi => by
    have h1 := congrArg (fun u : List (Fin 2) => u[i]?) heq
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_eq_getElem (by rw [mulW_length]; omega),
      List.getElem?_eq_getElem (by rw [mulW_length]; omega),
      mulW_getElem q i (by omega), mulW_getElem q (11 * q - l + i) (by omega)] at h1
    exact Option.some.inj h1
  have hend := hget (l - 1) (by omega)
  rw [show 11 * q - l + (l - 1) = 11 * q - 1 by omega] at hend
  have hlast1 : wLetter q (11 * q - 1) = 1 := by simp [wLetter]; omega
  rw [hlast1] at hend
  have h1 : q < l ∧ l ≤ 2 * q ∨ 9 * q < l ∧ l ≤ 11 * q := by
    unfold wLetter at hend; split_ifs at hend with h
    · omega
    · exact absurd hend (by decide)
  rcases h1 with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
  · have h0 := hget 0 hl0
    simp only [Nat.add_zero] at h0
    have hwl0 : wLetter q 0 = 0 := by simp [wLetter]
    have hwls : wLetter q (11 * q - l) = 1 := by simp [wLetter]; omega
    rw [hwl0, hwls] at h0; exact absurd h0 (by decide)
  · set r := l - 9 * q
    by_cases hr : r ≤ q
    · have hi := hget (r - 1) (by omega)
      have ha : wLetter q (r - 1) = 0 := by simp [wLetter]; omega
      have hb : wLetter q (11 * q - l + (r - 1)) = 1 := by simp [wLetter]; omega
      rw [ha, hb] at hi; exact absurd hi (by decide)
    · have hi := hget r (by omega)
      have ha : wLetter q r = 1 := by simp [wLetter]; omega
      have hb : wLetter q (11 * q - l + r) = 0 := by simp [wLetter]; omega
      rw [ha, hb] at hi; exact absurd hi (by decide)

/-- Helper: feeding `b^m` into `wNext q` from state `0` stays `0`. -/
theorem wNext_foldl_replicate_one_zero {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (List.replicate m (1 : Fin 2)).foldl (wNext q) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.foldl_cons, wNext_zero_one q hq, ih]

/-- Feeding `b^{2q}` from ANY state `t₀ < 11 * q` ends at `0`. -/
theorem wNext_zero_after_b2q {q : ℕ} (hq : 2 ≤ q) (t₀ : ℕ) (ht₀ : t₀ < 11 * q) :
    (List.replicate (2 * q) (1 : Fin 2)).foldl (wNext q) t₀ = 0 := by
  have hrun_q : ∀ (m s : ℕ), q ≤ s → s ≤ 2 * q →
      (List.replicate m (1 : Fin 2)).foldl (wNext q) s =
        if s + m ≤ 2 * q then s + m else 0 := by
    intro m
    induction m with
    | zero => intro s _ hle; simp [hle]
    | succ m ih =>
      intro s hge hle
      rw [List.replicate_succ, List.foldl_cons, wNext_step_one hq (by omega)]
      by_cases hlt : s < 2 * q
      · simp only [hge, hlt, and_self, ↓reduceIte]
        rw [ih (s + 1) (by omega) (by omega)]
        split_ifs <;> omega
      · have hseq : s = 2 * q := by omega
        subst hseq
        have h0 : (if q ≤ 2 * q ∧ 2 * q < 2 * q then 2 * q + 1
            else if 9 * q ≤ 2 * q ∧ 2 * q < 11 * q then (if 2 * q + 1 < 11 * q then 2 * q + 1 else 0)
            else if 3 * q ≤ 2 * q ∧ 2 * q < 9 * q then q + 1 else 0) = 0 := by split_ifs <;> omega
        rw [h0, wNext_foldl_replicate_one_zero hq m]
        split_ifs <;> omega
  have hrun_9 : ∀ (m s : ℕ), 9 * q ≤ s → s < 11 * q →
      (List.replicate m (1 : Fin 2)).foldl (wNext q) s =
        if s + m < 11 * q then s + m else 0 := by
    intro m
    induction m with
    | zero => intro s _ hlt; simp [hlt]
    | succ m ih =>
      intro s hge hlt
      rw [List.replicate_succ, List.foldl_cons, wNext_step_one hq hlt]
      have hn1 : ¬ (q ≤ s ∧ s < 2 * q) := by omega
      have h2 : 9 * q ≤ s ∧ s < 11 * q := ⟨hge, hlt⟩
      simp only [hn1, h2, and_self, ↓reduceIte]
      by_cases h1 : s + 1 < 11 * q
      · rw [ite_eq_left h1, ih (s + 1) (by omega) h1]
        split_ifs <;> omega
      · rw [ite_eq_right h1, wNext_foldl_replicate_one_zero hq m]
        split_ifs <;> omega
  by_cases h1 : q ≤ t₀ ∧ t₀ ≤ 2 * q
  · rw [hrun_q (2 * q) t₀ h1.1 h1.2]; split_ifs <;> omega
  · by_cases h2 : 9 * q ≤ t₀ ∧ t₀ < 11 * q
    · rw [hrun_9 (2 * q) t₀ h2.1 h2.2]; split_ifs <;> omega
    · rw [show 2 * q = (2 * q - 1) + 1 by omega, List.replicate_succ, List.foldl_cons,
        wNext_step_one hq ht₀]
      have hn1 : ¬ (q ≤ t₀ ∧ t₀ < 2 * q) := by omega
      have hn2 : ¬ (9 * q ≤ t₀ ∧ t₀ < 11 * q) := by omega
      by_cases h3 : 3 * q ≤ t₀ ∧ t₀ < 9 * q
      · simp only [hn1, hn2, h3, and_self, ↓reduceIte]
        rw [hrun_q (2 * q - 1) (q + 1) (by omega) (by omega)]
        split_ifs <;> omega
      · simp only [hn1, hn2, h3, ↓reduceIte]
        exact wNext_foldl_replicate_one_zero hq (2 * q - 1)

/-- Feeding `W` from ANY state `t < 11 * q` ends at `0`. -/
theorem wNext_eq_zero_after_mulW {q : ℕ} (hq : 2 ≤ q) (t : ℕ) (ht : t < 11 * q) :
    (mulW q).foldl (wNext q) t = 0 := by
  have hsplit : mulW q =
      (List.replicate q 0 ++ (List.replicate q 1 ++ List.replicate (7 * q) 0)) ++
        List.replicate (2 * q) 1 := by
    rw [mulW_eq_replicates]; simp [List.append_assoc]
  rw [hsplit, List.foldl_append]
  apply wNext_zero_after_b2q hq
  have hlt : ∀ (u : List (Fin 2)) (s : ℕ), s < 11 * q → u.foldl (wNext q) s < 11 * q := by
    intro u; induction u with
    | nil => intro s hs; exact hs
    | cons c cs ih => intro s hs; exact ih _ (wNext_lt hq hs c)
  exact hlt _ t ht

/-- Exact KMP state invariant: `t < 11 * q` is the length of the longest proper prefix of `W`
which is a suffix of `u`, and no prefix of `W` of length `l` with `t < l ≤ 11 * q` is a suffix of `u`. -/
def IsKMPState (q : ℕ) (u : List (Fin 2)) (t : ℕ) : Prop :=
  t < 11 * q ∧
  (mulW q).take t <:+ u ∧
  ∀ l : ℕ, t < l → l ≤ 11 * q → ¬ ((mulW q).take l <:+ u)

theorem isKMPState_nil {q : ℕ} (hq : 2 ≤ q) : IsKMPState q [] 0 := by
  refine ⟨by omega, by simp, fun l hl0 hl => ?_⟩
  intro hs
  have hlen := hs.length_le
  rw [List.length_take, mulW_length, Nat.min_eq_left hl] at hlen
  simp at hlen
  omega

/-- Helper: if `W.take l <:+ u ++ [c]` and `l > 0`, then `W.take (l - 1) <:+ u` and `wLetter q (l - 1) = c`. -/
private theorem take_suffix_snoc {q : ℕ} (u : List (Fin 2)) (c : Fin 2) {l : ℕ}
    (hl0 : 0 < l) (hl : l ≤ 11 * q) (hs : (mulW q).take l <:+ u ++ [c]) :
    (mulW q).take (l - 1) <:+ u ∧ wLetter q (l - 1) = c := by
  obtain ⟨p, hp⟩ := hs
  have hsplit : (mulW q).take l = (mulW q).take (l - 1) ++ [wLetter q (l - 1)] := by
    have h1 := List.take_succ_eq_append_getElem (l := mulW q) (i := l - 1) (by rw [mulW_length]; omega)
    rw [show l - 1 + 1 = l by omega, mulW_getElem q (l - 1) (by omega)] at h1
    exact h1
  rw [hsplit, ← List.append_assoc] at hp
  have hlast := congrArg List.getLast? hp
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hlast
  have hwc : wLetter q (l - 1) = c := Option.some.inj hlast
  rw [hwc] at hp
  exact ⟨⟨p, List.append_cancel_right hp⟩, hwc⟩

/-- Exact KMP step theorem for `wNext q`: if `t` is the exact KMP state for `u`, then
1. `mulW q <:+ u ++ [c]` iff `t = 11 * q - 1 ∧ c = 1`, and
2. if `¬ (t = 11 * q - 1 ∧ c = 1)`, then `wNext q t c` is the exact KMP state for `u ++ [c]`. -/
theorem wNext_kmp_step {q : ℕ} (hq : 2 ≤ q) (u : List (Fin 2)) (t : ℕ) (c : Fin 2)
    (ht : IsKMPState q u t) :
    (mulW q <:+ u ++ [c] ↔ t = 11 * q - 1 ∧ c = 1) ∧
    (¬ (t = 11 * q - 1 ∧ c = 1) → IsKMPState q (u ++ [c]) (wNext q t c)) := by
  obtain ⟨htlt, htsuf, htmax⟩ := ht
  have hhit_iff : mulW q <:+ u ++ [c] ↔ t = 11 * q - 1 ∧ c = 1 := by
    constructor
    · intro hW
      have htake : (mulW q).take (11 * q) <:+ u ++ [c] := by
        rw [show (mulW q).take (11 * q) = mulW q by rw [List.take_of_length_le (by rw [mulW_length])]]
        exact hW
      obtain ⟨hprev, hwc⟩ := take_suffix_snoc u c (by omega) le_rfl htake
      have ht_ge : 11 * q - 1 ≤ t := by
        by_contra hlt; push Not at hlt
        exact htmax (11 * q - 1) hlt (by omega) hprev
      have ht_eq : t = 11 * q - 1 := by omega
      have hwl : wLetter q (11 * q - 1) = 1 := by simp [wLetter]; omega
      exact ⟨ht_eq, hwc.symm.trans hwl⟩
    · rintro ⟨hteq, rfl⟩
      have hwl : wLetter q t = 1 := by simp [wLetter]; omega
      have hsplit : mulW q = (mulW q).take t ++ [1] := by
        have h1 := List.take_succ_eq_append_getElem (l := mulW q) (i := t) (by rw [mulW_length]; omega)
        rw [show t + 1 = 11 * q by omega,
          List.take_of_length_le (by rw [mulW_length]),
          mulW_getElem q t htlt, hwl] at h1
        exact h1
      rw [hsplit]
      obtain ⟨p, hp⟩ := htsuf
      exact ⟨p, by rw [← hp, List.append_assoc]⟩
  refine ⟨hhit_iff, fun hno => ?_⟩
  have hbound : wNext q t c < 11 * q := wNext_lt hq htlt c
  have htrans : ∀ l, (mulW q).take l <:+ (mulW q).take t ++ [c] → (mulW q).take l <:+ u ++ [c] := by
    intro l ⟨p, hp⟩
    obtain ⟨p', hp'⟩ := htsuf
    exact ⟨p' ++ p, by rw [← hp', List.append_assoc, hp, List.append_assoc]⟩
  have hback : ∀ l, l ≤ 11 * q → (mulW q).take l <:+ u ++ [c] →
      l ≤ t + 1 ∧ (mulW q).take l <:+ (mulW q).take t ++ [c] := by
    intro l hl hs
    by_cases hl0 : l = 0
    · subst hl0; exact ⟨by omega, by simp⟩
    · obtain ⟨hprev, hwc⟩ := take_suffix_snoc u c (by omega) hl hs
      have hle : l - 1 ≤ t := by
        by_contra hgt; push Not at hgt
        exact htmax (l - 1) hgt (by omega) hprev
      refine ⟨by omega, ?_⟩
      have hsplit : (mulW q).take l = (mulW q).take (l - 1) ++ [c] := by
        have h1 := List.take_succ_eq_append_getElem (l := mulW q) (i := l - 1) (by rw [mulW_length]; omega)
        rw [show l - 1 + 1 = l by omega, mulW_getElem q (l - 1) (by omega), hwc] at h1
        exact h1
      rw [hsplit]
      have hsuf_prev : (mulW q).take (l - 1) <:+ (mulW q).take t := by
        have hlen_l : ((mulW q).take (l - 1)).length = l - 1 := by rw [List.length_take, mulW_length]; omega
        have hlen_t : ((mulW q).take t).length = t := by rw [List.length_take, mulW_length]; omega
        obtain ⟨p1, hp1⟩ := hprev
        obtain ⟨p2, hp2⟩ := htsuf
        have heq_len : p1.length + (l - 1) = p2.length + t := by
          have := congrArg List.length (hp1.trans hp2.symm)
          simpa [hlen_l, hlen_t] using this
        have hsub : (mulW q).take t = p1.drop p2.length ++ (mulW q).take (l - 1) := by
          have h := congrArg (List.drop p2.length) (hp2.trans hp1.symm)
          rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h
          exact h
        exact ⟨p1.drop p2.length, hsub.symm⟩
      obtain ⟨p, hp⟩ := hsuf_prev
      exact ⟨p, by rw [← hp, List.append_assoc]⟩
  have hsuf_iff : ∀ k, k ≤ t + 1 → k ≤ 11 * q →
      ((mulW q).take k <:+ (mulW q).take t ++ [c] ↔
        k = 0 ∨ (0 < k ∧ wLetter q (k - 1) = c ∧ ∀ i, i < k - 1 → wLetter q i = wLetter q (t + 1 - k + i))) := by
    intro k hk1 hk2
    constructor
    · intro hs
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        obtain ⟨hprev, hwc⟩ := take_suffix_snoc ((mulW q).take t) c (by omega) hk2 hs
        refine ⟨by omega, hwc, fun i hi => ?_⟩
        obtain ⟨p, hp⟩ := hprev
        have hlen_p : p.length = t - (k - 1) := by
          have := congrArg List.length hp
          simp only [List.length_append, List.length_take, mulW_length] at this
          omega
        have h1 := congrArg (fun l : List (Fin 2) => l[i + p.length]?) hp
        rw [List.getElem?_append_right (by omega),
          show i + p.length - p.length = i by omega,
          List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem (by rw [mulW_length]; omega),
          List.getElem?_eq_getElem (by rw [mulW_length]; omega),
          mulW_getElem q i (by omega), mulW_getElem q (i + p.length) (by omega)] at h1
        have heq := Option.some.inj h1
        rwa [show i + p.length = t + 1 - k + i by omega] at heq
    · rintro (rfl | ⟨hk0, hwc, hmatch⟩)
      · simp
      · refine ⟨(mulW q).take (t + 1 - k), ?_⟩
        apply List.ext_getElem?
        intro i
        have hlen_tk : ((mulW q).take (t + 1 - k)).length = t + 1 - k := by
          rw [List.length_take, mulW_length]; omega
        have hlen_t : ((mulW q).take t).length = t := by
          rw [List.length_take, mulW_length]; omega
        by_cases hi1 : i < t + 1 - k
        · rw [List.getElem?_append_left (by omega),
            List.getElem?_append_left (by omega),
            List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
        · by_cases hi2 : i < t
          · rw [List.getElem?_append_right (by omega),
              List.getElem?_append_left (by omega),
              hlen_tk,
              List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
              List.getElem?_eq_getElem (by rw [mulW_length]; omega),
              List.getElem?_eq_getElem (by rw [mulW_length]; omega),
              mulW_getElem q (i - (t + 1 - k)) (by omega), mulW_getElem q i (by omega)]
            congr 1
            have := hmatch (i - (t + 1 - k)) (by omega)
            rwa [show t + 1 - k + (i - (t + 1 - k)) = i by omega] at this
          · by_cases hi3 : i = t
            · rw [hi3, List.getElem?_append_right (by omega),
                List.getElem?_append_right (by omega),
                hlen_tk, hlen_t,
                show t - (t + 1 - k) = k - 1 by omega, Nat.sub_self,
                List.getElem?_take_of_lt (by omega),
                List.getElem?_eq_getElem (by rw [mulW_length]; omega),
                mulW_getElem q (k - 1) (by omega), hwc]
              simp
            · rw [List.getElem?_eq_none (by simp [List.length_append, List.length_take, mulW_length]; omega),
                List.getElem?_eq_none (by simp [List.length_append, List.length_take, mulW_length]; omega)]
  have hw_a : ∀ i, i < q ∨ (2 * q ≤ i ∧ i < 9 * q) → wLetter q i = 0 := fun i hi => by
    unfold wLetter; split_ifs <;> omega
  have hw_b : ∀ i, (q ≤ i ∧ i < 2 * q) ∨ (9 * q ≤ i ∧ i < 11 * q) → wLetter q i = 1 := fun i hi => by
    unfold wLetter; split_ifs; omega
  refine ⟨hbound, ?_, fun l hl hlle hs => ?_⟩
  · apply htrans
    rw [hsuf_iff (wNext q t c) (by unfold wNext; split_ifs <;> omega) (by omega)]
    match c with
    | ⟨0, _⟩ =>
      change wNext q t 0 = 0 ∨ (0 < wNext q t 0 ∧ wLetter q (wNext q t 0 - 1) = 0 ∧
        ∀ i, i < wNext q t 0 - 1 → wLetter q i = wLetter q (t + 1 - wNext q t 0 + i))
      by_cases h1 : t < q
      · have hval : wNext q t 0 = t + 1 := by rw [wNext_step_zero hq htlt]; simp only [h1, ↓reduceIte]
        rw [hval]; exact Or.inr ⟨by omega, hw_a t (by omega), fun i hi => by rw [show t + 1 - (t + 1) + i = i by omega]⟩
      · by_cases h2 : t = q ∨ t = 9 * q
        · have hval : wNext q t 0 = q := by rw [wNext_step_zero hq htlt]; simp only [h1, h2, ↓reduceIte]
          rw [hval]; rcases h2 with hqeq | h9qeq
          · rw [hqeq]; exact Or.inr ⟨by omega, hw_a (q - 1) (by omega), fun i hi => by
              rw [hw_a i (by omega), hw_a (q + 1 - q + i) (by omega)]⟩
          · rw [h9qeq]; exact Or.inr ⟨by omega, hw_a (q - 1) (by omega), fun i hi => by
              rw [hw_a i (by omega), hw_a (9 * q + 1 - q + i) (by omega)]⟩
        · by_cases h3 : t = 10 * q
          · have hval : wNext q t 0 = 2 * q + 1 := by
              rw [wNext_step_zero hq htlt, h3]
              simp only [show ¬(10 * q < q) by omega, show ¬(10 * q = q ∨ 10 * q = 9 * q) by omega,
                ↓reduceIte]
            rw [hval, h3]
            refine Or.inr ⟨by omega, hw_a (2 * q) (by omega), fun i hi => ?_⟩
            by_cases hi1 : i < q
            · rw [hw_a i (by omega), hw_a (10 * q + 1 - (2 * q + 1) + i) (by omega)]
            · rw [hw_b i (by omega), hw_b (10 * q + 1 - (2 * q + 1) + i) (by omega)]
          · by_cases h4 : q < t ∧ t < 2 * q
            · have hval : wNext q t 0 = 1 := by
                rw [wNext_step_zero hq htlt]; simp only [h1, h2, h3, h4, and_self, ↓reduceIte]
              rw [hval]; exact Or.inr ⟨by omega, hw_a 0 (by omega), fun i hi => by omega⟩
            · by_cases h5 : 2 * q ≤ t ∧ t < 9 * q
              · have hval : wNext q t 0 = t + 1 := by
                  rw [wNext_step_zero hq htlt]; simp only [h1, h2, h3, h4, h5, and_self, ↓reduceIte]
                rw [hval]; exact Or.inr ⟨by omega, hw_a t (by omega), fun i hi => by rw [show t + 1 - (t + 1) + i = i by omega]⟩
              · have hval : wNext q t 0 = 1 := by
                  rw [wNext_step_zero hq htlt]; simp only [h1, h2, h3, h4, h5, ↓reduceIte]
                rw [hval]; exact Or.inr ⟨by omega, hw_a 0 (by omega), fun i hi => by omega⟩
    | ⟨1, _⟩ =>
      change wNext q t 1 = 0 ∨ (0 < wNext q t 1 ∧ wLetter q (wNext q t 1 - 1) = 1 ∧
        ∀ i, i < wNext q t 1 - 1 → wLetter q i = wLetter q (t + 1 - wNext q t 1 + i))
      by_cases h1 : q ≤ t ∧ t < 2 * q
      · have hval : wNext q t 1 = t + 1 := by rw [wNext_step_one hq htlt]; simp only [h1, and_self, ↓reduceIte]
        rw [hval]; exact Or.inr ⟨by omega, hw_b t (by omega), fun i hi => by rw [show t + 1 - (t + 1) + i = i by omega]⟩
      · by_cases h2 : 9 * q ≤ t ∧ t < 11 * q
        · have hlt11 : t + 1 < 11 * q := by by_contra hge; exact hno ⟨by omega, rfl⟩
          have hval : wNext q t 1 = t + 1 := by
            rw [wNext_step_one hq htlt]; simp only [h1, h2, hlt11, and_self, ↓reduceIte]
          rw [hval]; exact Or.inr ⟨by omega, hw_b t (by omega), fun i hi => by rw [show t + 1 - (t + 1) + i = i by omega]⟩
        · by_cases h3 : 3 * q ≤ t ∧ t < 9 * q
          · have hval : wNext q t 1 = q + 1 := by
              rw [wNext_step_one hq htlt]; simp only [h1, h2, h3, and_self, ↓reduceIte]
            rw [hval]; exact Or.inr ⟨by omega, hw_b q (by omega), fun i hi => by
              rw [hw_a i (by omega), hw_a (t + 1 - (q + 1) + i) (by omega)]⟩
          · have hval : wNext q t 1 = 0 := by
              rw [wNext_step_one hq htlt]; simp only [h1, h2, h3, ↓reduceIte]
            rw [hval]; exact Or.inl rfl
  · obtain ⟨hl_le, hl_suf⟩ := hback l hlle hs
    rw [hsuf_iff l hl_le hlle] at hl_suf
    rcases hl_suf with rfl | ⟨hl0, hwc, hmatch⟩
    · omega
    · match c with
      | ⟨0, _⟩ =>
        change wNext q t 0 < l at hl
        change wLetter q (l - 1) = 0 at hwc
        rw [wNext_step_zero hq htlt] at hl
        have hno_b_prefix : ∀ (s : ℕ), s = t + 1 - l → 0 < s → l > 2 * q →
            (s < q ∨ (q ≤ s ∧ s < 2 * q) ∨ (2 * q ≤ s ∧ s < 8 * q)) → False := by
          intro s hs_eq hs_pos hl2q hs_cases
          rcases hs_cases with hs1 | hs2 | hs3
          · have hqs := hmatch (q - s) (by omega)
            rw [← hs_eq, hw_a (q - s) (by omega), hw_b (s + (q - s)) (by omega)] at hqs
            exact absurd hqs (by decide)
          · have h0 := hmatch 0 (by omega)
            rw [← hs_eq, hw_a 0 (by omega), hw_b (s + 0) (by omega)] at h0
            exact absurd h0 (by decide)
          · have hq_i := hmatch q (by omega)
            rw [← hs_eq, hw_b q (by omega), hw_a (s + q) (by omega)] at hq_i
            exact absurd hq_i (by decide)
        have hl_a_cases : l ≤ q ∨ (2 * q < l ∧ l ≤ 9 * q) := by
          unfold wLetter at hwc; split_ifs at hwc with hw
          · exact absurd hwc (by decide)
          · omega
        split_ifs at hl with h1 h2 h3 h4 h5
        · omega
        · rcases h2 with hqeq | h9qeq
          · rw [hqeq] at hl_le; omega
          · rcases hl_a_cases with hlq | ⟨hl2q, _⟩
            · omega
            · exact hno_b_prefix (t + 1 - l) rfl (by omega) hl2q (by omega)
        · exact hno_b_prefix (t + 1 - l) rfl (by omega) (by omega) (by omega)
        · rcases hl_a_cases with hlq | ⟨hl2q, _⟩
          · have hi := hmatch (l - 2) (by omega)
            rw [hw_a (l - 2) (by omega), hw_b (t + 1 - l + (l - 2)) (by omega)] at hi
            exact absurd hi (by decide)
          · omega
        · omega
        · rcases hl_a_cases with hlq | ⟨hl2q, _⟩
          · have hi := hmatch (l - 2) (by omega)
            rw [hw_a (l - 2) (by omega), hw_b (t + 1 - l + (l - 2)) (by omega)] at hi
            exact absurd hi (by decide)
          · have hs_ne_8q : t + 1 - l ≠ 8 * q := by
              intro heq
              have h2q1 := hmatch (2 * q) (by omega)
              rw [hw_a (2 * q) (by omega), hw_b (t + 1 - l + 2 * q) (by omega)] at h2q1
              exact absurd h2q1 (by decide)
            have hs_lt_9q : t + 1 - l < 9 * q := by omega
            by_cases hlt8 : t + 1 - l < 8 * q
            · exact hno_b_prefix (t + 1 - l) rfl (by omega) hl2q (by omega)
            · have hi := hmatch (q - 1) (by omega)
              rw [hw_a (q - 1) (by omega), hw_b (t + 1 - l + (q - 1)) (by omega)] at hi
              exact absurd hi (by decide)
      | ⟨1, _⟩ =>
        change wNext q t 1 < l at hl
        change wLetter q (l - 1) = 1 at hwc
        rw [wNext_step_one hq htlt] at hl
        split_ifs at hl with h1 h2 h3 h4
        · omega
        · omega
        · exfalso; exact hno ⟨by omega, rfl⟩
        · have hl_cases : l ≤ 2 * q ∨ 9 * q < l := by
            unfold wLetter at hwc; split_ifs at hwc with hw
            · omega
            · exact absurd hwc (by decide)
          rcases hl_cases with hl2q | hl9q
          · have hq_lt : q < l := by
              unfold wLetter at hwc; split_ifs at hwc with hw
              · omega
              · exact absurd hwc (by decide)
            by_cases hql1 : l = q + 1
            · have h0 := hmatch 0 (by omega)
              rw [hw_a 0 (by omega), hw_b (t + 1 - l + 0) (by omega)] at h0
              exact absurd h0 (by decide)
            · have hi := hmatch (l - 2) (by omega)
              rw [hw_b (l - 2) (by omega), hw_a (t + 1 - l + (l - 2)) (by omega)] at hi
              exact absurd hi (by decide)
          · omega
        · have hq_lt : q < l := by
            unfold wLetter at hwc; split_ifs at hwc with hw
            · omega
            · exact absurd hwc (by decide)
          have hl2q : l ≤ 2 * q := by
            unfold wLetter at hwc; split_ifs at hwc with hw
            · omega
            · exact absurd hwc (by decide)
          by_cases hsq : t + 1 - l < q
          · have hqs := hmatch (q - (t + 1 - l)) (by omega)
            rw [hw_a (q - (t + 1 - l)) (by omega), hw_b (t + 1 - l + (q - (t + 1 - l))) (by omega)] at hqs
            exact absurd hqs (by decide)
          · have h0 := hmatch 0 (by omega)
            rw [hw_a 0 (by omega), hw_b (t + 1 - l + 0) (by omega)] at h0
            exact absurd h0 (by decide)

/-- If a word `u` contains no run `0^{7q}`, then `wNext q` stays strictly below `9q`
starting from `0` (so `hitW` never fires!). -/
theorem wNext_lt_9q_of_no_7q_zeros {q : ℕ} (hq : 2 ≤ q) (u : List (Fin 2))
    (hno : ¬ (List.replicate (7 * q) (0 : Fin 2) <:+: u)) :
    ∀ p : List (Fin 2), p <+: u → p.foldl (wNext q) 0 < 9 * q := by
  have hinv : ∀ (v : List (Fin 2)), (¬ (List.replicate (7 * q) (0 : Fin 2) <:+: v)) →
      ∃ cnt : ℕ, List.replicate cnt 0 <:+ v ∧ cnt < 7 * q ∧
        v.foldl (wNext q) 0 < 9 * q ∧
        (2 * q < v.foldl (wNext q) 0 → v.foldl (wNext q) 0 ≤ 2 * q + cnt) := by
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨0, by simp, by omega, ?_, ?_⟩
      · simp; omega
      · simp
    | append_singleton v c ih =>
      intro hno'
      have hnov : ¬ (List.replicate (7 * q) (0 : Fin 2) <:+: v) := fun h =>
        hno' (h.trans List.infix_append_left)
      obtain ⟨cnt, hcsuf, hclt, hlt9, hle⟩ := ih hnov
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      match c with
      | ⟨0, _⟩ =>
        have hsuf' : List.replicate (cnt + 1) (0 : Fin 2) <:+ v ++ [0] := by
          obtain ⟨r, hr⟩ := hcsuf
          exact ⟨r, by rw [← hr, List.append_assoc, ← List.replicate_succ']⟩
        have hcnt' : cnt + 1 < 7 * q := by
          by_contra hge; push Not at hge
          have h7 : List.replicate (7 * q) (0 : Fin 2) <:+ List.replicate (cnt + 1) 0 := by
            rw [show cnt + 1 = (cnt + 1 - 7 * q) + 7 * q by omega, List.replicate_add]
            exact List.suffix_append _ _
          exact hno' (h7.trans hsuf').isInfix
        refine ⟨cnt + 1, hsuf', hcnt', ?_, fun hgt => ?_⟩
        · change wNext q (v.foldl (wNext q) 0) 0 < 9 * q
          rw [wNext_step_zero hq (by omega)]; split_ifs <;> omega
        · change 2 * q < wNext q (v.foldl (wNext q) 0) 0 at hgt
          change wNext q (v.foldl (wNext q) 0) 0 ≤ _
          rw [wNext_step_zero hq (by omega)] at hgt ⊢; split_ifs at hgt ⊢ <;> omega
      | ⟨1, _⟩ =>
        refine ⟨0, by simp, by omega, ?_, fun hgt => ?_⟩
        · change wNext q (v.foldl (wNext q) 0) 1 < 9 * q
          rw [wNext_step_one hq (by omega)]; split_ifs <;> omega
        · change 2 * q < wNext q (v.foldl (wNext q) 0) 1 at hgt
          rw [wNext_step_one hq (by omega)] at hgt
          exfalso; split_ifs at hgt <;> omega
  intro p hp
  have hnop : ¬ (List.replicate (7 * q) (0 : Fin 2) <:+: p) := fun h => hno (h.trans hp.isInfix)
  obtain ⟨_, _, _, hlt9, _⟩ := hinv p hnop
  exact hlt9

/-- From `t = 0`, any word of the form `b^m ++ a^n ++ b^r` keeps `wNext q` at most `2 * q`. -/
theorem wNext_lt_2q_of_b_a_b {q : ℕ} (hq : 2 ≤ q) (m n r : ℕ) :
    ∀ p : List (Fin 2),
      p <+: List.replicate m 1 ++ List.replicate n 0 ++ List.replicate r 1 →
      p.foldl (wNext q) 0 ≤ 2 * q := by
  have hzeros : ∀ (j s : ℕ), s ≤ q →
      (List.replicate j (0 : Fin 2)).foldl (wNext q) s = min (s + j) q := fun j => by
    induction j with
    | zero => intro s hs; simp [hs]
    | succ j ih =>
      intro s hs
      rw [List.replicate_succ, List.foldl_cons, wNext_step_zero hq (by omega)]
      by_cases hsq : s < q
      · rw [ite_eq_left hsq, ih (s + 1) (by omega)]; omega
      · have hseq : s = q := by omega
        subst hseq
        simp only [lt_irrefl, ite_false, true_or, ite_true]
        rw [ih s le_rfl]; omega
  have hrun_q : ∀ (a b : ℕ), q ≤ b → b ≤ 2 * q →
      (List.replicate a (1 : Fin 2)).foldl (wNext q) b ≤ 2 * q := by
    intro a
    induction a with
    | zero => intro b _ hle; simp [hle]
    | succ a iha =>
      intro b hge hle
      rw [List.replicate_succ, List.foldl_cons, wNext_step_one hq (by omega)]
      by_cases hlt : b < 2 * q
      · simp only [hge, hlt, and_self, ↓reduceIte]
        exact iha (b + 1) (by omega) (by omega)
      · have : b = 2 * q := by omega
        subst this
        have h0 : (if q ≤ 2 * q ∧ 2 * q < 2 * q then 2 * q + 1
            else if 9 * q ≤ 2 * q ∧ 2 * q < 11 * q then (if 2 * q + 1 < 11 * q then 2 * q + 1 else 0)
            else if 3 * q ≤ 2 * q ∧ 2 * q < 9 * q then q + 1 else 0) = 0 := by split_ifs <;> omega
        rw [h0, wNext_foldl_replicate_one_zero hq a]; omega
  have hones_le : ∀ (j s : ℕ), s ≤ q →
      (List.replicate j (1 : Fin 2)).foldl (wNext q) s ≤ 2 * q := fun j s hs => by
    by_cases hsq : s = q
    · exact hrun_q j s (by omega) (by omega)
    · cases j with
      | zero => simp; omega
      | succ j' =>
        rw [List.replicate_succ, List.foldl_cons, wNext_step_one hq (by omega)]
        simp only [show ¬ (q ≤ s ∧ s < 2 * q) by omega,
          show ¬ (9 * q ≤ s ∧ s < 11 * q) by omega,
          show ¬ (3 * q ≤ s ∧ s < 9 * q) by omega, ite_false]
        rw [wNext_foldl_replicate_one_zero hq j']; omega
  intro p hp
  obtain ⟨rest, hrest⟩ := hp
  have hlen := congrArg List.length hrest
  simp only [List.length_append, List.length_replicate] at hlen
  have htake_eq : p = (List.replicate m (1 : Fin 2) ++ List.replicate n 0 ++ List.replicate r 1).take p.length := by
    have := congrArg (List.take p.length) hrest
    rwa [List.take_left] at this
  rw [htake_eq]
  by_cases h1 : p.length ≤ m
  · rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_replicate, Nat.min_eq_left h1, wNext_foldl_replicate_one_zero hq]; omega
  · by_cases h2 : p.length ≤ m + n
    · rw [List.append_assoc, List.take_append, List.length_replicate,
        List.take_of_length_le (by simp; omega),
        List.take_append_of_le_length (by simp; omega),
        List.take_replicate, Nat.min_eq_left (by omega),
        List.foldl_append, wNext_foldl_replicate_one_zero hq, hzeros _ 0 (by omega)]
      omega
    · rw [List.take_append, List.length_append, List.length_replicate, List.length_replicate,
        List.take_of_length_le (by simp; omega),
        List.take_replicate, Nat.min_eq_left (by omega),
        List.foldl_append, List.foldl_append, wNext_foldl_replicate_one_zero hq,
        hzeros _ 0 (by omega)]
      exact hones_le _ _ (Nat.min_le_right _ _)

/-! ### The complete binary DFA `expandedDFA hk hq` (§12.1) -/

/-- State space of `expandedDFA hk hq`: `(s, r, t)` where `s : BaseState k`,
`r : Fin q` (phase), and `t : Fin (11 * q)` (proper prefix length of `W`). -/
abbrev ExpandedState (k q : ℕ) : Type := BaseState k × Fin q × Fin (11 * q)

/-- The extra 3-cycle `((A_{k-1}, 0) (B_{k-1}, 0) (A_{k-1}, 1))` applied when `W` completes. -/
def extraRho {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (s : BaseState k) (r : Fin q) :
    BaseState k × Fin q :=
  if s.j = 0 ∧ s.i = 4 * (k - 1) ∧ r.val = 0 then
    (⟨4 * (k - 1) + 1, by omega, 0, baseTimeout_pos (by omega)⟩, ⟨0, by omega⟩)
  else if s.j = 0 ∧ s.i = 4 * (k - 1) + 1 ∧ r.val = 0 then
    (⟨4 * (k - 1), by omega, 0, baseTimeout_pos (by omega)⟩, ⟨1, by omega⟩)
  else if s.j = 0 ∧ s.i = 4 * (k - 1) ∧ r.val = 1 then
    (⟨4 * (k - 1), by omega, 0, baseTimeout_pos (by omega)⟩, ⟨0, by omega⟩)
  else (s, r)

/-- Initial state `((0, 0), 0, 0)`. -/
def expandedRoot {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) : ExpandedState k q :=
  (baseRoot hk, ⟨0, by omega⟩, ⟨0, by omega⟩)

/-- Single step of the plain phase-expanded base automaton (without `W` or `extraRho`). -/
def phaseStep {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (sr : BaseState k × Fin q) (c : Fin 2) :
    BaseState k × Fin q :=
  if h : sr.2.val + 1 < q then (sr.1, ⟨sr.2.val + 1, h⟩)
  else ((baseDFA hk .simple).step sr.1 c, ⟨0, by omega⟩)

/-- The plain phase-expanded complete DFA (without `W` or `extraRho`). -/
def phaseDFA {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    CompleteDFA (Fin 2) (BaseState k × Fin q) where
  root := (baseRoot hk, ⟨0, by omega⟩)
  step := phaseStep hk hq

/-- The complete binary DFA of Section 12.1 (degree `2kq`). -/
def expandedDFA {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    CompleteDFA (Fin 2) (ExpandedState k q) where
  root := expandedRoot hk hq
  step st c :=
    let (s₁, r₁) := phaseStep hk hq (st.1, st.2.1) c
    let hitW : Bool := decide (st.2.2.val = 11 * q - 1 ∧ c = 1)
    let (s₂, r₂) := if hitW then extraRho hk hq s₁ r₁ else (s₁, r₁)
    let t₂ : Fin (11 * q) :=
      if s₂ = baseRoot hk ∧ r₂.val = 0 then ⟨0, by omega⟩
      else ⟨wNext q st.2.2.val c, wNext_lt hq st.2.2.isLt c⟩
    (s₂, r₂, t₂)

/-- The unreset variant of `expandedDFA hk hq` (does NOT reset `t` to `0` at `(baseRoot, 0)`). -/
def expandedDFAUnreset {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    CompleteDFA (Fin 2) (ExpandedState k q) where
  root := expandedRoot hk hq
  step st c :=
    let (s₁, r₁) := phaseStep hk hq (st.1, st.2.1) c
    let hitW : Bool := decide (st.2.2.val = 11 * q - 1 ∧ c = 1)
    let (s₂, r₂) := if hitW then extraRho hk hq s₁ r₁ else (s₁, r₁)
    (s₂, r₂, ⟨wNext q st.2.2.val c, wNext_lt hq st.2.2.isLt c⟩)

/-! ### Phase-expanded automaton lemmas -/

theorem phaseDFA_snd_val {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (sr : BaseState k × Fin q) (w : List (Fin 2)) :
    ((phaseDFA hk hq).run sr w).2.val = (sr.2.val + w.length) % q := by
  induction w generalizing sr with
  | nil => simp [CompleteDFA.run, Nat.mod_eq_of_lt sr.2.isLt]
  | cons c w ih =>
    simp only [CompleteDFA.run, List.length_cons]
    change ((phaseDFA hk hq).run (phaseStep hk hq sr c) w).2.val = _
    rw [ih (phaseStep hk hq sr c)]
    dsimp [phaseStep]
    by_cases h : sr.2.val + 1 < q
    · rw [dite_eq_left h]; dsimp; congr 1; omega
    · rw [dite_eq_right h]; dsimp
      have hsr : sr.2.val + 1 = q := by have := sr.2.isLt; omega
      rw [zero_add, show sr.2.val + (w.length + 1) = q + w.length by omega, Nat.add_mod_left]

theorem phaseDFA_run_replicate {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (s : BaseState k) (r : Fin q) (c : Fin 2) (m : ℕ) :
    (phaseDFA hk hq).run (s, r) (List.replicate m c) =
      ((baseDFA hk .simple).run s (List.replicate ((r.val + m) / q) c),
       ⟨(r.val + m) % q, Nat.mod_lt _ (by omega)⟩) := by
  induction m generalizing s r with
  | zero =>
    simp [CompleteDFA.run, Nat.div_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt]
  | succ m ih =>
    rw [List.replicate_succ, CompleteDFA.run]
    show (phaseDFA hk hq).run (phaseStep hk hq (s, r) c) (List.replicate m c) = _
    dsimp [phaseStep]
    by_cases h : r.val + 1 < q
    · rw [dite_eq_left h, ih s ⟨r.val + 1, h⟩]
      refine Prod.ext ?_ (Fin.ext ?_)
      · dsimp; rw [show r.val + 1 + m = r.val + (m + 1) by omega]
      · dsimp; rw [show r.val + 1 + m = r.val + (m + 1) by omega]
    · rw [dite_eq_right h, ih ((baseDFA hk .simple).step s c) ⟨0, by omega⟩]
      have hr : r.val + 1 = q := by have := r.isLt; omega
      have hdiv : (r.val + (m + 1)) / q = (m / q) + 1 := by
        rw [show r.val + (m + 1) = q + m by omega, Nat.add_div_left m (by omega), add_comm]
      have hmod : (r.val + (m + 1)) % q = m % q := by
        rw [show r.val + (m + 1) = q + m by omega, Nat.add_mod_left]
      refine Prod.ext ?_ (Fin.ext ?_)
      · rw [hdiv, List.replicate_succ]; simp [CompleteDFA.run]
      · dsimp; rw [hmod, zero_add]

/-- Repeating each letter `q` times executes `baseDFA` verbatim and preserves phase `r`! -/
theorem phaseDFA_run_repWord {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (s : BaseState k) (r : Fin q) (v : List (Fin 2)) :
    (phaseDFA hk hq).run (s, r) (repWord q v) = ((baseDFA hk .simple).run s v, r) := by
  induction v generalizing s with
  | nil => rfl
  | cons c v ih =>
    rw [repWord_cons, CompleteDFA.run_append, phaseDFA_run_replicate]
    have hdiv : (r.val + q) / q = 1 := by
      have := r.isLt
      rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt this]
    have hmod : (r.val + q) % q = r.val := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hpair : ((baseDFA hk .simple).run s (List.replicate ((r.val + q) / q) c),
        (⟨(r.val + q) % q, Nat.mod_lt _ (by omega)⟩ : Fin q)) =
        ((baseDFA hk .simple).step s c, r) :=
      Prod.ext (by rw [hdiv]; rfl) (Fin.ext hmod)
    rw [hpair]
    exact ih ((baseDFA hk .simple).step s c)

theorem expandedDFA_run_snd_val {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (st : ExpandedState k q) (w : List (Fin 2)) :
    ((expandedDFA hk hq).run st w).2.2.val ≤ 11 * q - 1 := by
  have := ((expandedDFA hk hq).run st w).2.2.isLt; omega

theorem expandedDFAUnreset_trd_val {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (st : ExpandedState k q) (w : List (Fin 2)) :
    ((expandedDFAUnreset hk hq).run st w).2.2.val = w.foldl (wNext q) st.2.2.val := by
  induction w generalizing st with
  | nil => rfl
  | cons c w ih => exact ih ((expandedDFAUnreset hk hq).step st c)

/-- If `w` never hits `t = 11 * q - 1` on `c = 1` from `t₀ = 0`, then `expandedDFAUnreset`
agrees with `phaseDFA` on `(s, r)`! -/
theorem expandedDFAUnreset_eq_phase_of_no_hitW {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (st : ExpandedState k q) (w : List (Fin 2))
    (hno : ∀ p : List (Fin 2), ∀ c : Fin 2, p ++ [c] <+: w →
      ¬ (p.foldl (wNext q) st.2.2.val = 11 * q - 1 ∧ c = 1)) :
    ((expandedDFAUnreset hk hq).run st w).1 = ((phaseDFA hk hq).run (st.1, st.2.1) w).1 ∧
    ((expandedDFAUnreset hk hq).run st w).2.1 = ((phaseDFA hk hq).run (st.1, st.2.1) w).2 := by
  induction w generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons c w ih =>
    have h0 : ¬ (st.2.2.val = 11 * q - 1 ∧ c = 1) := hno [] c ⟨w, rfl⟩
    let sr' := phaseStep hk hq (st.1, st.2.1) c
    let st' : ExpandedState k q := (sr'.1, sr'.2, ⟨wNext q st.2.2.val c, wNext_lt hq st.2.2.isLt c⟩)
    have hstep : (expandedDFAUnreset hk hq).step st c = st' := by
      simp [expandedDFAUnreset, h0, sr', st']
    change ((expandedDFAUnreset hk hq).run ((expandedDFAUnreset hk hq).step st c) w).1 =
        ((phaseDFA hk hq).run sr' w).1 ∧
      ((expandedDFAUnreset hk hq).run ((expandedDFAUnreset hk hq).step st c) w).2.1 =
        ((phaseDFA hk hq).run sr' w).2
    rw [hstep]
    exact ih st' fun p d hp => by
      have hp' : (c :: p) ++ [d] <+: c :: w := by
        obtain ⟨r, hr⟩ := hp; exact ⟨r, by simp [hr]⟩
      simpa [st', List.foldl_cons] using hno (c :: p) d hp'

/-! ### Unreset simulation theorem (§12.1) -/

/-- Monotonicity of KMP state with respect to suffixes. -/
private theorem kmp_le_of_suffix {q : ℕ} {u v : List (Fin 2)} {t₁ t₂ : ℕ}
    (huv : u <:+ v) (h1 : IsKMPState q u t₁) (h2 : IsKMPState q v t₂) :
    t₁ ≤ t₂ := by
  by_contra hlt; push Not at hlt
  exact h2.2.2 t₁ hlt h1.1.le (h1.2.1.trans huv)

/-- Proper suffix of `mulW q` has exact KMP state `0` (by `mulW_unbordered`). -/
private theorem isKMPState_zero_of_proper_suffix_mulW {q : ℕ} (hq : 2 ≤ q)
    {u : List (Fin 2)} (hsuf : u <:+ mulW q) (hproper : u.length < 11 * q) :
    IsKMPState q u 0 := by
  refine ⟨by omega, by simp, fun l hl0 hl hlsuf => ?_⟩
  have hlen_l : l ≤ u.length := by
    have := hlsuf.length_le; rw [List.length_take, mulW_length, Nat.min_eq_left hl] at this; exact this
  have hlt_l : l < 11 * q := lt_of_le_of_lt hlen_l hproper
  have htake_suf : (mulW q).take l <:+ mulW q := hlsuf.trans hsuf
  obtain ⟨p, hp⟩ := htake_suf
  have hp_len : p.length = 11 * q - l := by
    have := congrArg List.length hp
    rw [List.length_append, List.length_take, mulW_length, Nat.min_eq_left hlt_l.le] at this
    omega
  have hdrop : (mulW q).drop (11 * q - l) = (mulW q).take l := by
    have h := congrArg (List.drop p.length) hp
    rw [List.drop_left, hp_len] at h
    exact h.symm
  exact mulW_unbordered hq l hl0 hlt_l hdrop.symm

/-- Sampling `phaseDFA` on a proper suffix of `mulW q` from `(baseRoot, 0)` gives the same
`BaseState` as running `baseDFA` on some proper suffix of `a b a^7 b b`! -/
theorem phaseDFA_proper_suffix_mulW_eq_base {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (u : List (Fin 2)) (hsuf : u <:+ mulW q) (hproper : u.length < 11 * q) :
    ∃ v : List (Fin 2),
      v <:+ ([0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) ∧
      v.length < 11 ∧
      ((phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩) u).1 =
        (baseDFA hk .simple).run (baseRoot hk) v := by
  let w0 : List (Fin 2) := [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]
  have hsample : ∀ (v : List (Fin 2)) (rem : ℕ), rem < q →
      ∀ c : Fin 2,
      ((phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩)
        (List.replicate rem c ++ repWord q v)).1 =
      (baseDFA hk .simple).run (baseRoot hk) v := fun v rem hrem c => by
    rw [CompleteDFA.run_append, phaseDFA_run_replicate]
    have hdiv : (0 + rem) / q = 0 := by rw [zero_add]; exact Nat.div_eq_of_lt hrem
    have hmod : (0 + rem) % q = rem := by rw [zero_add]; exact Nat.mod_eq_of_lt hrem
    have hpair : ((baseDFA hk .simple).run (baseRoot hk) (List.replicate ((0 + rem) / q) c),
        (⟨(0 + rem) % q, Nat.mod_lt _ (by omega)⟩ : Fin q)) =
        (baseRoot hk, ⟨rem, hrem⟩) :=
      Prod.ext (by rw [hdiv]; rfl) (Fin.ext hmod)
    rw [hpair, phaseDFA_run_repWord hk hq (baseRoot hk) ⟨rem, hrem⟩ v]
  have hu_eq : u = (mulW q).drop (11 * q - u.length) := by
    obtain ⟨p, hp⟩ := hsuf
    have hp_len : p.length = 11 * q - u.length := by
      have := congrArg List.length hp; rw [List.length_append, mulW_length] at this; omega
    have h := congrArg (List.drop p.length) hp
    rw [List.drop_left, hp_len] at h
    exact h
  let d := 11 * q - u.length
  have hd_pos : 0 < d := by omega
  have hdecomp : ∀ (v : List (Fin 2)) (idx : ℕ), idx < q * v.length →
      ∃ (m : ℕ) (c : Fin 2) (v' : List (Fin 2)),
        m < q ∧ v' <:+ v ∧ (m > 0 → v'.length < v.length) ∧
        (repWord q v).drop idx = List.replicate m c ++ repWord q v' := by
    intro v
    induction v with
    | nil => intro idx hidx; simp at hidx
    | cons x xs ih =>
      intro idx hidx
      rw [repWord_cons]
      by_cases h : idx < q
      · rw [List.drop_append_of_le_length (by simp [h.le]), List.drop_replicate]
        by_cases h0 : idx = 0
        · subst h0
          refine ⟨0, x, x :: xs, by omega, List.suffix_refl _, fun h' => by omega, ?_⟩
          simp [repWord_cons]
        · refine ⟨q - idx, x, xs, by omega, List.suffix_cons _ _, fun _ => by simp, ?_⟩
          simp
      · rw [List.drop_append]
        have hlen_rep : (List.replicate q x).length = q := List.length_replicate
        rw [hlen_rep, List.drop_eq_nil_of_le (by omega), List.nil_append]
        have hlt : idx - q < q * xs.length := by
          simp [List.length_cons, Nat.mul_succ] at hidx; omega
        obtain ⟨m, c, v', hm, hv's, hmv, heq⟩ := ih (idx - q) hlt
        refine ⟨m, c, v', hm, hv's.trans (List.suffix_cons _ _), fun hpos => by
          have := hmv hpos; simp; omega, heq⟩
  by_cases hnil : u = []
  · exact ⟨[], List.nil_suffix, by simp, by rw [hnil]; rfl⟩
  · have hd_lt : d < q * w0.length := by
      have : 0 < u.length := List.length_pos_of_ne_nil hnil
      change 11 * q - u.length < q * 11; omega
    obtain ⟨m, c, v', hm, hv's, hmv, heq⟩ := hdecomp w0 d hd_lt
    have hv'_lt : v'.length < 11 := by
      by_cases hm0 : m = 0
      · subst hm0
        have hlen := congrArg List.length heq
        rw [show (repWord q w0) = mulW q from rfl, ← hu_eq, List.replicate_zero,
          List.nil_append, repWord_length] at hlen
        have : q * v'.length < q * 11 := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      · exact hmv (by omega)
    refine ⟨v', hv's, hv'_lt, ?_⟩
    rw [hu_eq]
    change ((phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩) ((repWord q w0).drop d)).1 = _
    rw [heq, hsample v' m hm c]

/-- Proper suffixes of `a b a^7 b b` take `0` to `{0, 1, 2, 3, 4, 5, 12 % (4k)}`,
all disjoint from `{4(k-1), 4(k-1)+1}`. -/
theorem proper_suffixes_aba7bb_stay_in_base_cycle {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (v : List (Fin 2)) (hv : v <:+ ([0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)))
    (hlt : v.length < 11) :
    let s := (baseDFA hk .simple).run (baseRoot hk) v
    s.i ≠ 4 * (k - 1) ∧ s.i ≠ 4 * (k - 1) + 1 := by
  have hk_ne4 : k ≠ 4 := fun h => by rcases hodd with ⟨m, hm⟩; omega
  have h11 : ([0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)).length = 11 := rfl
  have hdrop : v = ([0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)).drop (11 - v.length) := by
    obtain ⟨p, hp⟩ := hv
    have hp_len : p.length = 11 - v.length := by
      have := congrArg List.length hp; rw [List.length_append, h11] at this; omega
    have h := congrArg (List.drop p.length) hp
    rw [List.drop_left, hp_len] at h
    exact h
  have h0_val : ∀ i : ℕ, i < 4 * k → baseH k .simple i 0 = (i + 1) % (4 * k) := fun i _ => by
    rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega), Nat.add_zero]
  have hajbb : ∀ j : ℕ,
      ((baseDFA hk .simple).run (baseRoot hk) (List.replicate j 0 ++ [1, 1])).i =
      (baseH k .simple 0 j + 1) % (4 * k) := fun j => by
    rw [show List.replicate j (0 : Fin 2) ++ [1, 1] = (List.replicate j 0 ++ [1]) ++ [1] by simp,
      CompleteDFA.run_append]
    change ((baseDFA hk .simple).run
      ((baseDFA hk .simple).run ⟨0, by omega, 0, baseTimeout_pos (by omega)⟩ (List.replicate j 0 ++ [1])) [1]).i = _
    rw [baseDFA_run_a_b hk .simple 0 j (by omega)]
    exact h0_val (baseH k .simple 0 j) (baseH_lt hk .simple 0 j)
  rw [hdrop]
  have hcases : 11 - v.length = 1 ∨ 11 - v.length = 2 ∨ 11 - v.length = 3 ∨
      11 - v.length = 4 ∨ 11 - v.length = 5 ∨ 11 - v.length = 6 ∨
      11 - v.length = 7 ∨ 11 - v.length = 8 ∨ 11 - v.length = 9 ∨
      11 - v.length = 10 ∨ 11 - v.length = 11 := by omega
  have hdrop_eq : ∀ n, 1 ≤ n → n ≤ 11 →
      ([0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)).drop n =
      if n = 1 then [1] ++ (List.replicate 7 0 ++ [1]) ++ [1]
      else if n = 10 then [1]
      else if n = 11 then []
      else List.replicate (9 - n) 0 ++ [1, 1] := by
    intro n h1 hn; interval_cases n <;> rfl
  rw [hdrop_eq _ (by omega) (by omega)]
  rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd <;>
    simp only [hd, ↓reduceIte,
      show ¬ ((2 : ℕ) = 1) by omega, show ¬ ((2 : ℕ) = 10) by omega, show ¬ ((2 : ℕ) = 11) by omega,
      show ¬ ((3 : ℕ) = 1) by omega, show ¬ ((3 : ℕ) = 10) by omega, show ¬ ((3 : ℕ) = 11) by omega,
      show ¬ ((4 : ℕ) = 1) by omega, show ¬ ((4 : ℕ) = 10) by omega, show ¬ ((4 : ℕ) = 11) by omega,
      show ¬ ((5 : ℕ) = 1) by omega, show ¬ ((5 : ℕ) = 10) by omega, show ¬ ((5 : ℕ) = 11) by omega,
      show ¬ ((6 : ℕ) = 1) by omega, show ¬ ((6 : ℕ) = 10) by omega, show ¬ ((6 : ℕ) = 11) by omega,
      show ¬ ((7 : ℕ) = 1) by omega, show ¬ ((7 : ℕ) = 10) by omega, show ¬ ((7 : ℕ) = 11) by omega,
      show ¬ ((8 : ℕ) = 1) by omega, show ¬ ((8 : ℕ) = 10) by omega, show ¬ ((8 : ℕ) = 11) by omega,
      show ¬ ((9 : ℕ) = 1) by omega, show ¬ ((9 : ℕ) = 10) by omega, show ¬ ((9 : ℕ) = 11) by omega,
      show ¬ ((10 : ℕ) = 1) by omega, show ¬ ((11 : ℕ) = 1) by omega, show ¬ ((11 : ℕ) = 10) by omega,
      show 9 - 2 = 7 by omega, show 9 - 3 = 6 by omega, show 9 - 4 = 5 by omega,
      show 9 - 5 = 4 by omega, show 9 - 6 = 3 by omega, show 9 - 7 = 2 by omega,
      show 9 - 8 = 1 by omega, show 9 - 9 = 0 by omega]
  · change ((baseDFA hk .simple).run (baseRoot hk) ([1] ++ (List.replicate 7 0 ++ [1]) ++ [1])).i ≠ _ ∧ _
    rw [CompleteDFA.run_append, CompleteDFA.run_append]
    have h1 : (baseDFA hk .simple).run (baseRoot hk) [1] =
        ⟨1, by omega, 0, baseTimeout_pos (by omega)⟩ := by
      have := h0_val 0 (by omega)
      rw [Nat.mod_eq_of_lt (by omega : 1 < 4 * k)] at this
      exact BaseState.ext this rfl
    rw [h1, baseDFA_run_a_b hk .simple 1 7 (by omega)]
    have h7_1 : baseH k .simple 1 7 = 11 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
      simp only [show ¬ (7 ≤ 3) by omega, show ¬ (9 ≤ 7 ∧ 7 ≤ 11) by omega,
        show ¬ (14 ≤ 7) by omega, ite_false, baseTableRaw, swapT]
      simp [Nat.mod_eq_of_lt (by omega : 2 < k)]
    have hfinal : baseH k .simple (baseH k .simple 1 7) 0 = 12 % (4 * k) := by
      rw [h7_1, h0_val 11 (by omega)]
    change baseH k .simple (baseH k .simple 1 7) 0 ≠ 4 * (k - 1) ∧
      baseH k .simple (baseH k .simple 1 7) 0 ≠ 4 * (k - 1) + 1
    rw [hfinal]
    by_cases hk3 : k = 3
    · subst hk3; simp
    · rw [Nat.mod_eq_of_lt (by omega : 12 < 4 * k)]; omega
  · rw [hajbb 7]
    have h7 : baseH k .simple 0 7 = 4 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
      simp only [show ¬ (7 ≤ 3) by omega, show ¬ (9 ≤ 7 ∧ 7 ≤ 11) by omega,
        show ¬ (14 ≤ 7) by omega, ite_false, baseTableRaw]
      simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
    rw [h7, Nat.mod_eq_of_lt (by omega : 5 < 4 * k)]; omega
  · rw [hajbb 6]
    have h6 : baseH k .simple 0 6 = 3 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
      simp only [show ¬ (6 ≤ 3) by omega, show ¬ (9 ≤ 6 ∧ 6 ≤ 11) by omega,
        show ¬ (14 ≤ 6) by omega, ite_false, baseTableRaw]
      simp
    rw [h6, Nat.mod_eq_of_lt (by omega : 4 < 4 * k)]; omega
  · rw [hajbb 5]
    have h5 : baseH k .simple 0 5 = 4 := by
      rw [baseH, ite_eq_left rfl, baseH0]
      simp only [show ¬ (5 ≤ 3) by omega, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega,
        show ¬ (14 ≤ 5) by omega, ite_false, baseTableRaw]
      simp [Nat.mod_eq_of_lt (by omega : 1 < k), baseRho]
    rw [h5, Nat.mod_eq_of_lt (by omega : 5 < 4 * k)]; omega
  · rw [hajbb 4]
    have h4 : baseH k .simple 0 4 = 3 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
      simp only [show ¬ (4 ≤ 3) by omega, show ¬ (9 ≤ 4 ∧ 4 ≤ 11) by omega,
        show ¬ (14 ≤ 4) by omega, ite_false, baseTableRaw]
      simp
    rw [h4, Nat.mod_eq_of_lt (by omega : 4 < 4 * k)]; omega
  · rw [hajbb 3]
    have h3 : baseH k .simple 0 3 = 4 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h3, Nat.mod_eq_of_lt (by omega : 5 < 4 * k)]; omega
  · rw [hajbb 2]
    have h2 : baseH k .simple 0 2 = 3 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h2, Nat.mod_eq_of_lt (by omega : 4 < 4 * k)]; omega
  · rw [hajbb 1]
    have h1 : baseH k .simple 0 1 = 2 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega : 3 < 4 * k)]; omega
  · rw [hajbb 0]
    have h0 : baseH k .simple 0 0 = 1 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h0, Nat.mod_eq_of_lt (by omega : 2 < 4 * k)]; omega
  · change baseH k .simple 0 0 ≠ 4 * (k - 1) ∧ baseH k .simple 0 0 ≠ 4 * (k - 1) + 1
    have h0 : baseH k .simple 0 0 = 1 := by
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h0]; omega
  · change 0 ≠ _ ∧ 0 ≠ _; omega

/-- Coupling relation between `expandedDFA` (with reset) and `expandedDFAUnreset` (no reset). -/
def ExpandedCoupled {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (stR stU : ExpandedState k q) : Prop :=
  stR.1 = stU.1 ∧ stR.2.1 = stU.2.1 ∧
  ∃ u v : List (Fin 2), u <:+ v ∧ IsKMPState q u stR.2.2.val ∧ IsKMPState q v stU.2.2.val ∧
    (u = v ∨ (phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩) u = (stU.1, stU.2.1))

theorem expandedCoupled_step {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    {stR stU : ExpandedState k q} (hc : ExpandedCoupled hk hq stR stU) (c : Fin 2) :
    ExpandedCoupled hk hq ((expandedDFA hk hq).step stR c) ((expandedDFAUnreset hk hq).step stU c) := by
  obtain ⟨hs, hr, u, v, huv, huK, hvK, hor⟩ := hc
  have hle : stR.2.2.val ≤ stU.2.2.val := kmp_le_of_suffix huv huK hvK
  have hU_step := wNext_kmp_step hq v stU.2.2.val c hvK
  have hR_step := wNext_kmp_step hq u stR.2.2.val c huK
  set sr₁ := phaseStep hk hq (stU.1, stU.2.1) c
  by_cases hhitU : stU.2.2.val = 11 * q - 1 ∧ c = 1
  · -- `W` completes in `expandedDFAUnreset`!
    have hWU : mulW q <:+ v ++ [c] := hU_step.1.mpr hhitU
    have htU' : wNext q stU.2.2.val c = 0 := by
      rw [hhitU.1, hhitU.2, wNext_step_one hq (by omega)]; split_ifs <;> omega
    by_cases hhitR : stR.2.2.val = 11 * q - 1
    · -- `W` completes in `expandedDFA` too!
      have hhitR' : stR.2.2.val = 11 * q - 1 ∧ c = 1 := ⟨hhitR, hhitU.2⟩
      have htR' : wNext q stR.2.2.val c = 0 := by
        rw [hhitR, hhitU.2, wNext_step_one hq (by omega)]; split_ifs <;> omega
      simp only [expandedDFA, expandedDFAUnreset, hs, hr, decide_eq_true hhitR',
        decide_eq_true hhitU, ↓reduceIte, htR', htU']
      split_ifs <;> exact ⟨rfl, rfl, [], [], List.suffix_refl _, isKMPState_nil hq, isKMPState_nil hq, Or.inl rfl⟩
    · -- `W` straddles a reset! `u ++ [c]` is a proper suffix of `mulW q`.
      have hne_uv : u ≠ v := fun heq => hhitR (by
        have hlt_eq : stR.2.2.val = stU.2.2.val := by
          subst heq
          exact le_antisymm hle (kmp_le_of_suffix (List.suffix_refl _) hvK huK)
        rw [hlt_eq, hhitU.1])
      have hphase_u : (phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩) u = (stU.1, stU.2.1) :=
        hor.resolve_left hne_uv
      have hphase_uc : (phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩) (u ++ [c]) = sr₁ := by
        rw [CompleteDFA.run_append, hphase_u]; rfl
      have hnot_hitR : ¬ (stR.2.2.val = 11 * q - 1 ∧ c = 1) := fun h => hhitR h.1
      have huc_suf_vc : u ++ [c] <:+ v ++ [c] := by
        obtain ⟨p, hp⟩ := huv; exact ⟨p, by rw [← hp, List.append_assoc]⟩
      -- Either `u ++ [c]` contains `mulW q` as a suffix (impossible by `hR_step`),
      -- or `u ++ [c]` is a proper suffix of `mulW q`!
      have hnot_W_uc : ¬ (mulW q <:+ u ++ [c]) := mt hR_step.1.mp hnot_hitR
      have huc_proper_W : u ++ [c] <:+ mulW q ∧ (u ++ [c]).length < 11 * q := by
        obtain ⟨p1, hp1⟩ := huc_suf_vc
        obtain ⟨p2, hp2⟩ := hWU
        have hlen_eq : p1.length + (u ++ [c]).length = p2.length + (mulW q).length := by
          have := congrArg List.length (hp1.trans hp2.symm)
          simpa using this
        by_cases hle_len : (u ++ [c]).length ≤ (mulW q).length
        · have hsub : mulW q = p1.drop p2.length ++ (u ++ [c]) := by
            have h := congrArg (List.drop p2.length) (hp2.trans hp1.symm)
            rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h
            exact h
          have hlt_len : (u ++ [c]).length < 11 * q := by
            have heq_lt : (u ++ [c]).length ≠ 11 * q := fun heq => by
              have : p1.drop p2.length = [] := by
                have := congrArg List.length hsub
                rw [List.length_append, mulW_length] at this
                exact List.eq_nil_of_length_eq_zero (by omega)
              rw [this, List.nil_append] at hsub
              exact hnot_W_uc ⟨[], by simp [hsub]⟩
            rw [mulW_length] at hle_len; omega
          exact ⟨⟨p1.drop p2.length, hsub.symm⟩, hlt_len⟩
        · exfalso
          have hsub : u ++ [c] = p2.drop p1.length ++ mulW q := by
            have h := congrArg (List.drop p1.length) (hp1.trans hp2.symm)
            rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h
            exact h
          exact hnot_W_uc ⟨p2.drop p1.length, hsub.symm⟩
      obtain ⟨w', hw's, hw'lt, hsr1_eq⟩ :=
        phaseDFA_proper_suffix_mulW_eq_base hk hq (u ++ [c]) huc_proper_W.1 huc_proper_W.2
      rw [hphase_uc] at hsr1_eq
      have hne_i := proper_suffixes_aba7bb_stay_in_base_cycle hk hodd w' hw's hw'lt
      rw [← hsr1_eq] at hne_i
      have hfix : extraRho hk hq sr₁.1 sr₁.2 = (sr₁.1, sr₁.2) := by
        unfold extraRho; split_ifs with h1 h2 h3
        · exact absurd h1.2.1 hne_i.1
        · exact absurd h2.2.1 hne_i.2
        · exact absurd h3.2.1 hne_i.1
        · rfl
      have htR_zero : wNext q stR.2.2.val c = 0 := by
        have h1 := hR_step.2 hnot_hitR
        have h2 := isKMPState_zero_of_proper_suffix_mulW hq huc_proper_W.1 huc_proper_W.2
        exact Nat.eq_zero_of_le_zero (kmp_le_of_suffix (List.suffix_refl _) h1 h2)
      simp only [expandedDFA, expandedDFAUnreset, hs, hr, decide_eq_false hnot_hitR,
        decide_eq_true hhitU, Bool.false_eq_true, ↓reduceIte, sr₁, hfix, htR_zero, htU']
      split_ifs <;> exact ⟨rfl, rfl, [], [], List.suffix_refl _, isKMPState_nil hq, isKMPState_nil hq, Or.inl rfl⟩
  · have hnot_hitR : ¬ (stR.2.2.val = 11 * q - 1 ∧ c = 1) := fun h => hhitU ⟨by omega, h.2⟩
    have huK' := hR_step.2 hnot_hitR
    have hvK' := hU_step.2 hhitU
    simp only [expandedDFA, expandedDFAUnreset, hs, hr, decide_eq_false hnot_hitR,
      decide_eq_false hhitU, Bool.false_eq_true, ↓reduceIte]
    by_cases hreset : sr₁.1 = baseRoot hk ∧ sr₁.2.val = 0
    · rw [ite_eq_left hreset]
      exact ⟨rfl, rfl, [], v ++ [c], List.nil_suffix, isKMPState_nil hq, hvK',
        Or.inr (Prod.ext hreset.1.symm (Fin.ext hreset.2.symm))⟩
    · rw [ite_eq_right hreset]
      refine ⟨rfl, rfl, u ++ [c], v ++ [c], ?_, huK', hvK', ?_⟩
      · obtain ⟨p, hp⟩ := huv; exact ⟨p, by rw [← hp, List.append_assoc]⟩
      · rcases hor with rfl | hpu
        · exact Or.inl rfl
        · exact Or.inr (by rw [CompleteDFA.run_append, hpu]; rfl)

/-- **§12.1 Unreset Simulation Theorem**: from any coupled initial pair (in particular from
`(expandedRoot, expandedRoot)` or any `(s, r, 0)`), `expandedDFA` and `expandedDFAUnreset`
agree on `(s, r)` for ALL words `w`! -/
theorem expandedDFA_unreset_sim {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    {stR stU : ExpandedState k q} (hc : ExpandedCoupled hk hq stR stU) (w : List (Fin 2)) :
    ExpandedCoupled hk hq ((expandedDFA hk hq).run stR w) ((expandedDFAUnreset hk hq).run stU w) := by
  induction w generalizing stR stU with
  | nil => exact hc
  | cons c w ih => exact ih (expandedCoupled_step hk hodd hq hc c)

theorem expandedCoupled_zero {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (s : BaseState k) (r : Fin q) :
    ExpandedCoupled hk hq (s, r, ⟨0, by omega⟩) (s, r, ⟨0, by omega⟩) :=
  ⟨rfl, rfl, [], [], List.suffix_refl _, isKMPState_nil hq, isKMPState_nil hq, Or.inl rfl⟩

/-- If `w` never triggers `hitW` from `t₀ = 0`, then `expandedDFA` agrees with `phaseDFA` on `(s, r)`. -/
theorem expandedDFA_eq_phase_of_no_hitW_zero {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (s : BaseState k) (r : Fin q) (w : List (Fin 2))
    (hno : ∀ p : List (Fin 2), ∀ c : Fin 2, p ++ [c] <+: w →
      ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1)) :
    ((expandedDFA hk hq).run (s, r, ⟨0, by omega⟩) w).1 = ((phaseDFA hk hq).run (s, r) w).1 ∧
    ((expandedDFA hk hq).run (s, r, ⟨0, by omega⟩) w).2.1 = ((phaseDFA hk hq).run (s, r) w).2 := by
  have hgen : ∀ (rem : List (Fin 2)) (s : BaseState k) (r : Fin q)
      (tR tU : ℕ) (htR : tR < 11 * q) (htU : tU < 11 * q) (u v : List (Fin 2)),
      u <:+ v → IsKMPState q u tR → IsKMPState q v tU →
      (∀ p c, p ++ [c] <+: rem → ¬ (p.foldl (wNext q) tU = 11 * q - 1 ∧ c = 1)) →
      ((expandedDFA hk hq).run (s, r, ⟨tR, htR⟩) rem).1 = ((phaseDFA hk hq).run (s, r) rem).1 ∧
      ((expandedDFA hk hq).run (s, r, ⟨tR, htR⟩) rem).2.1 = ((phaseDFA hk hq).run (s, r) rem).2 := by
    intro rem
    induction rem with
    | nil => intro _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨rfl, rfl⟩
    | cons c rem ih =>
      intro s r tR tU htR htU u v huv huK hvK hno'
      have hle : tR ≤ tU := kmp_le_of_suffix huv huK hvK
      have hnoU : ¬ (tU = 11 * q - 1 ∧ c = 1) := hno' [] c ⟨rem, rfl⟩
      have hnoR : ¬ (tR = 11 * q - 1 ∧ c = 1) := fun h => hnoU ⟨by omega, h.2⟩
      have huK' := (wNext_kmp_step hq u tR c huK).2 hnoR
      have hvK' := (wNext_kmp_step hq v tU c hvK).2 hnoU
      have hno_rest : ∀ p d, p ++ [d] <+: rem →
          ¬ (p.foldl (wNext q) (wNext q tU c) = 11 * q - 1 ∧ d = 1) := fun p d hp => by
        have hp' : (c :: p) ++ [d] <+: c :: rem := by obtain ⟨z, hz⟩ := hp; exact ⟨z, by simp [hz]⟩
        simpa [List.foldl_cons] using hno' (c :: p) d hp'
      set sr' := phaseStep hk hq (s, r) c
      have hstep : (expandedDFA hk hq).step (s, r, ⟨tR, htR⟩) c =
          (sr'.1, sr'.2, if sr'.1 = baseRoot hk ∧ sr'.2.val = 0 then ⟨0, by omega⟩
            else ⟨wNext q tR c, wNext_lt hq htR c⟩) := by
        dsimp only [expandedDFA]; rw [decide_eq_false hnoR, ite_eq_right (by decide)]
      change ((expandedDFA hk hq).run ((expandedDFA hk hq).step (s, r, ⟨tR, htR⟩) c) rem).1 =
          ((phaseDFA hk hq).run sr' rem).1 ∧
        ((expandedDFA hk hq).run ((expandedDFA hk hq).step (s, r, ⟨tR, htR⟩) c) rem).2.1 =
          ((phaseDFA hk hq).run sr' rem).2
      rw [hstep]
      by_cases hres : sr'.1 = baseRoot hk ∧ sr'.2.val = 0
      · rw [ite_eq_left hres]
        exact ih sr'.1 sr'.2 0 (wNext q tU c) (by omega) (wNext_lt hq htU c) [] (v ++ [c])
          List.nil_suffix (isKMPState_nil hq) hvK' hno_rest
      · rw [ite_eq_right hres]
        have huv' : u ++ [c] <:+ v ++ [c] := by obtain ⟨p, hp⟩ := huv; exact ⟨p, by rw [← hp, List.append_assoc]⟩
        exact ih sr'.1 sr'.2 (wNext q tR c) (wNext q tU c) (wNext_lt hq htR c) (wNext_lt hq htU c)
          (u ++ [c]) (v ++ [c]) huv' huK' hvK' hno_rest
  exact hgen w s r 0 0 (by omega) (by omega) [] [] (List.suffix_refl _)
    (isKMPState_nil hq) (isKMPState_nil hq) hno

/-- Also, if `w` ends in `b^{2q}`, then `expandedDFA` ends with `t = 0`! -/
theorem expandedDFA_trd_zero_of_ends_in_b2q {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (st : ExpandedState k q) (w : List (Fin 2)) :
    ((expandedDFA hk hq).run st (w ++ List.replicate (2 * q) 1)).2.2.val = 0 := by
  rw [CompleteDFA.run_append]
  have hzero : ∀ (s0 : ExpandedState k q) (r' : ℕ), s0.2.2.val = 0 →
      ((expandedDFA hk hq).run s0 (List.replicate r' 1)).2.2.val = 0 := fun s0 r' hs0 => by
    induction r' generalizing s0 with
    | zero => exact hs0
    | succ r' ihr =>
      rw [List.replicate_succ, CompleteDFA.run]
      apply ihr
      dsimp only [expandedDFA]
      by_cases h : (if decide (s0.2.2.val = 11 * q - 1 ∧ (1 : Fin 2) = 1) then
          extraRho hk hq (phaseStep hk hq (s0.1, s0.2.1) 1).1 (phaseStep hk hq (s0.1, s0.2.1) 1).2
          else phaseStep hk hq (s0.1, s0.2.1) 1).1 = baseRoot hk ∧
          (if decide (s0.2.2.val = 11 * q - 1 ∧ (1 : Fin 2) = 1) then
          extraRho hk hq (phaseStep hk hq (s0.1, s0.2.1) 1).1 (phaseStep hk hq (s0.1, s0.2.1) 1).2
          else phaseStep hk hq (s0.1, s0.2.1) 1).2.val = 0
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; change wNext q s0.2.2.val 1 = 0; rw [hs0, wNext_zero_one q hq]
  have hrun_b : ∀ (st' : ExpandedState k q) (m : ℕ),
      ((expandedDFA hk hq).run st' (List.replicate m 1)).2.2.val = 0 ∨
      ((expandedDFA hk hq).run st' (List.replicate m 1)).2.2.val =
        (List.replicate m (1 : Fin 2)).foldl (wNext q) st'.2.2.val := by
    intro st' m
    induction m generalizing st' with
    | zero => exact Or.inr rfl
    | succ m ih =>
      rw [List.replicate_succ, CompleteDFA.run, List.foldl_cons]
      have hst_trd : ((expandedDFA hk hq).step st' 1).2.2.val = 0 ∨
          ((expandedDFA hk hq).step st' 1).2.2.val = wNext q st'.2.2.val 1 := by
        dsimp only [expandedDFA]
        by_cases h : (if decide (st'.2.2.val = 11 * q - 1 ∧ (1 : Fin 2) = 1) then
            extraRho hk hq (phaseStep hk hq (st'.1, st'.2.1) 1).1 (phaseStep hk hq (st'.1, st'.2.1) 1).2
            else phaseStep hk hq (st'.1, st'.2.1) 1).1 = baseRoot hk ∧
            (if decide (st'.2.2.val = 11 * q - 1 ∧ (1 : Fin 2) = 1) then
            extraRho hk hq (phaseStep hk hq (st'.1, st'.2.1) 1).1 (phaseStep hk hq (st'.1, st'.2.1) 1).2
            else phaseStep hk hq (st'.1, st'.2.1) 1).2.val = 0
        · rw [ite_eq_left h]; exact Or.inl rfl
        · rw [ite_eq_right h]; exact Or.inr rfl
      rcases hst_trd with h0 | heq
      · exact Or.inl (hzero _ m h0)
      · rcases ih ((expandedDFA hk hq).step st' 1) with h0' | heq'
        · exact Or.inl h0'
        · exact Or.inr (heq'.trans (by rw [heq]))
  rcases hrun_b ((expandedDFA hk hq).run st w) (2 * q) with h0 | heq
  · exact h0
  · rw [heq]; exact wNext_zero_after_b2q hq _ ((expandedDFA hk hq).run st w).2.2.isLt

/-! ### Part 2: `EventuallyReturns` and finite maximal prefix code (§12.1) -/

/-- From any state `s` of `baseDFA hk .simple` with `4 * (k - 1) ≤ s.i`, every step either
returns to `baseRoot hk` or strictly decreases `baseTimeout k s.i - s.j`. -/
theorem baseDFA_tail_step_dec {k : ℕ} (hk : 3 ≤ k) (s : BaseState k) (hs : 4 * (k - 1) ≤ s.i)
    (c : Fin 2) :
    (baseDFA hk .simple).step s c = baseRoot hk ∨
      (4 * (k - 1) ≤ ((baseDFA hk .simple).step s c).i ∧
       baseTimeout k ((baseDFA hk .simple).step s c).i - ((baseDFA hk .simple).step s c).j <
         baseTimeout k s.i - s.j) := by
  match c with
  | ⟨0, _⟩ =>
    by_cases h : s.j + 1 < baseTimeout k s.i
    · right
      change 4 * (k - 1) ≤ ((baseDFA hk .simple).step s 0).i ∧
        baseTimeout k ((baseDFA hk .simple).step s 0).i - ((baseDFA hk .simple).step s 0).j <
          baseTimeout k s.i - s.j
      have hstep0 : (baseDFA hk .simple).step s 0 = ⟨s.i, s.hi, s.j + 1, h⟩ := by
        dsimp only [baseDFA]; exact dite_eq_left h
      rw [hstep0]; refine ⟨hs, ?_⟩; dsimp; omega
    · left
      dsimp only [baseDFA]; exact dite_eq_right h
  | ⟨1, _⟩ =>
    change (⟨baseH k .simple s.i s.j, baseH_lt hk .simple s.i s.j, 0,
      baseTimeout_pos (baseH_lt hk .simple s.i s.j)⟩ : BaseState k) = baseRoot hk ∨ _
    have hhi := s.hi; have hhj := s.hj
    have hi_cases : s.i = 4 * (k - 1) ∨ s.i = 4 * (k - 1) + 1 ∨
        s.i = 4 * (k - 1) + 2 ∨ s.i = 4 * (k - 1) + 3 := by omega
    have hT0 : baseTimeout k (4 * (k - 1)) = 8 := by
      unfold baseTimeout; simp [show 4 * (k - 1) / 4 = k - 1 by omega, show 4 * (k - 1) % 4 = 0 by omega]; omega
    have hT1 : baseTimeout k (4 * (k - 1) + 1) = 3 := by
      unfold baseTimeout; simp [show (4 * (k - 1) + 1) / 4 = k - 1 by omega, show (4 * (k - 1) + 1) % 4 = 1 by omega]; omega
    have hT2 : baseTimeout k (4 * (k - 1) + 2) = 2 := by
      unfold baseTimeout; simp [show (4 * (k - 1) + 2) / 4 = k - 1 by omega, show (4 * (k - 1) + 2) % 4 = 2 by omega]; omega
    have hT3 : baseTimeout k (4 * (k - 1) + 3) = 1 := by
      unfold baseTimeout; simp [show (4 * (k - 1) + 3) / 4 = k - 1 by omega, show (4 * (k - 1) + 3) % 4 = 3 by omega]; omega
    by_cases h0 : baseH k .simple s.i s.j = 0
    · left; exact BaseState.ext h0 rfl
    · have hgt : baseH k .simple s.i s.j > s.i := by
        rcases baseH_eq_two hk .simple s.hi s.hj with hz | hge
        · exact absurd hz h0
        · omega
      right
      have hgt' : 4 * (k - 1) ≤ baseH k .simple s.i s.j := by omega
      refine ⟨hgt', ?_⟩
      change baseTimeout k (baseH k .simple s.i s.j) - 0 < baseTimeout k s.i - s.j
      rw [Nat.sub_zero]
      have hlt' := baseH_lt hk .simple s.i s.j
      rcases hi_cases with hi | hi | hi | hi
      · rw [hi, hT0] at hhj ⊢
        rw [hi] at h0 hgt hlt'
        have hlt_T : baseTimeout k (baseH k .simple (4 * (k - 1)) s.j) ≤ 3 := by
          have : baseH k .simple (4 * (k - 1)) s.j = 4 * (k - 1) + 1 ∨
              baseH k .simple (4 * (k - 1)) s.j = 4 * (k - 1) + 2 ∨
              baseH k .simple (4 * (k - 1)) s.j = 4 * (k - 1) + 3 := by omega
          rcases this with h | h | h <;> rw [h] <;> omega
        by_cases hj4 : s.j ≤ 4
        · omega
        · have hj_cases : s.j = 5 ∨ s.j = 6 ∨ s.j = 7 := by omega
          rcases hj_cases with hj5 | hj6 | hj7
          · rw [hj5] at h0
            have hval : baseH k .simple (4 * (k - 1)) 5 = 0 := by
              rw [baseH, ite_eq_left rfl, baseH0]
              simp only [show ¬ (5 ≤ 3) by omega, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega,
                show ¬ (14 ≤ 5) by omega, ite_false, baseTableRaw,
                show 4 * (k - 1) / 4 = k - 1 by omega, show 4 * (k - 1) % 4 = 0 by omega]
              rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
              simp [baseRho]
            exact absurd hval h0
          · rw [hj6]
            have hval : baseH k .simple (4 * (k - 1)) 6 = 4 * (k - 1) + 3 := by
              rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
              simp only [show ¬ (6 ≤ 3) by omega, show ¬ (9 ≤ 6 ∧ 6 ≤ 11) by omega,
                show ¬ (14 ≤ 6) by omega, ite_false, baseTableRaw,
                show 4 * (k - 1) / 4 = k - 1 by omega, show 4 * (k - 1) % 4 = 0 by omega]
              simp [Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            rw [hval, hT3]; omega
          · rw [hj7] at h0
            have hval : baseH k .simple (4 * (k - 1)) 7 = 0 := by
              rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
              simp only [show ¬ (7 ≤ 3) by omega, show ¬ (9 ≤ 7 ∧ 7 ≤ 11) by omega,
                show ¬ (14 ≤ 7) by omega, ite_false, baseTableRaw,
                show 4 * (k - 1) / 4 = k - 1 by omega, show 4 * (k - 1) % 4 = 0 by omega]
              rw [show (k - 1 + 1) % k = 0 by rw [show k - 1 + 1 = k by omega, Nat.mod_self]]
            exact absurd hval h0
      · rw [hi, hT1] at hhj ⊢
        rw [hi] at h0 hgt hlt'
        have hcases_i : baseH k .simple (4 * (k - 1) + 1) s.j = 4 * (k - 1) + 2 ∨
            baseH k .simple (4 * (k - 1) + 1) s.j = 4 * (k - 1) + 3 := by omega
        rcases hcases_i with h | h <;> rw [h]
        · rw [hT2]
          by_cases hj0 : s.j = 0
          · omega
          · by_cases hj1 : s.j = 1
            · rw [hj1] at h
              have hv : baseH k .simple (4 * (k - 1) + 1) 1 = 4 * (k - 1) + 3 := by
                rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
                exact Nat.mod_eq_of_lt (by omega)
              omega
            · have hj2' : s.j = 2 := by omega
              rw [hj2'] at h0
              have hv : baseH k .simple (4 * (k - 1) + 1) 2 = 0 := by
                rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
                rw [show 4 * (k - 1) + 1 + 2 + 1 = 4 * k by omega, Nat.mod_self]
              exact absurd hv h0
        · rw [hT3]
          by_cases hj2 : s.j = 2
          · rw [hj2] at h0
            have hv : baseH k .simple (4 * (k - 1) + 1) 2 = 0 := by
              rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
              rw [show 4 * (k - 1) + 1 + 2 + 1 = 4 * k by omega, Nat.mod_self]
            exact absurd hv h0
          · omega
      · rw [hi, hT2] at hhj ⊢
        rw [hi] at h0 hgt hlt'
        have hval : baseH k .simple (4 * (k - 1) + 2) s.j = 4 * (k - 1) + 3 := by omega
        rw [hval, hT3]
        by_cases hj1 : s.j = 0
        · rw [hj1]; omega
        · have hj1' : s.j = 1 := by omega
          rw [hj1'] at h0
          have hv : baseH k .simple (4 * (k - 1) + 2) 1 = 0 := by
            rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
            rw [show 4 * (k - 1) + 2 + 1 + 1 = 4 * k by omega, Nat.mod_self]
          exact absurd hv h0
      · rw [hi, hT3] at hhj ⊢
        rw [hi] at hgt hlt'; omega

/-- Clean fast return from tail using exact measure `(baseTimeout k s.i - s.j) * q - r.val`. -/
private theorem expandedDFA_fast_return_tail' {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (s : BaseState k) (r : Fin q) (t : Fin (11 * q))
    (hs : 4 * (k - 1) ≤ s.i)
    (ht : t.val + ((baseTimeout k s.i - s.j) * q - r.val) < 11 * q)
    (w : List (Fin 2)) (hw : (baseTimeout k s.i - s.j) * q - r.val ≤ w.length) :
    ∃ u : List (Fin 2), u ≠ [] ∧ u <+: w ∧ (expandedDFA hk hq).run (s, r, t) u = expandedRoot hk hq := by
  have hpos_m : ∀ (s' : BaseState k) (r' : Fin q), 0 < (baseTimeout k s'.i - s'.j) * q - r'.val := by
    intro s' r'
    have h1 : 1 ≤ baseTimeout k s'.i - s'.j := by have := s'.hj; omega
    have h2 : q ≤ (baseTimeout k s'.i - s'.j) * q := Nat.le_mul_of_pos_left q h1
    have := r'.isLt; omega
  induction hm : (baseTimeout k s.i - s.j) * q - r.val using Nat.strong_induction_on
      generalizing s r t w with
  | ind m ih =>
    have hm_pos : 0 < m := hm ▸ hpos_m s r
    cases w with
    | nil => simp at hw; omega
    | cons c rest =>
      have hnoW : ¬ (t.val = 11 * q - 1 ∧ c = 1) := by omega
      have ht_next : wNext q t.val c ≤ t.val + 1 := by unfold wNext; split_ifs <;> omega
      by_cases hr_lt : r.val + 1 < q
      · have hne_root : ¬ (s = baseRoot hk ∧ r.val + 1 = 0) := fun h => by omega
        have hstep : (expandedDFA hk hq).step (s, r, t) c =
            (s, ⟨r.val + 1, hr_lt⟩, ⟨wNext q t.val c, wNext_lt hq t.isLt c⟩) := by
          simp only [expandedDFA, phaseStep, decide_eq_false hnoW, Bool.false_eq_true, ↓reduceIte,
            hr_lt, ↓reduceDIte, Fin.val_mk, hne_root]
        obtain ⟨u, hune, hupref, huret⟩ := ih (m - 1) (by omega) s ⟨r.val + 1, hr_lt⟩
          ⟨wNext q t.val c, wNext_lt hq t.isLt c⟩ hs (by change wNext q t.val c + ((baseTimeout k s.i - s.j) * q - (r.val + 1)) < 11 * q; omega) rest
          (by change (baseTimeout k s.i - s.j) * q - (r.val + 1) ≤ rest.length; simp at hw; omega)
          (by change (baseTimeout k s.i - s.j) * q - (r.val + 1) = m - 1; omega)
        obtain ⟨z, hz⟩ := hupref
        exact ⟨c :: u, by simp, ⟨z, by simp [hz]⟩, by simpa [CompleteDFA.run, hstep] using huret⟩
      · have hr_eq : r.val = q - 1 := by have := r.isLt; omega
        set s' := (baseDFA hk .simple).step s c
        rcases baseDFA_tail_step_dec hk s hs c with hroot | ⟨hs', hdec⟩
        · have hstep : (expandedDFA hk hq).step (s, r, t) c = expandedRoot hk hq := by
            simp only [expandedDFA, phaseStep, decide_eq_false hnoW, Bool.false_eq_true, ↓reduceIte,
              hr_lt, ↓reduceDIte, hroot, Fin.val_mk, and_self, expandedRoot]
          exact ⟨[c], by simp, ⟨rest, rfl⟩, by simpa [CompleteDFA.run] using hstep⟩
        · let t' : Fin (11 * q) :=
            if s' = baseRoot hk ∧ (0 : ℕ) = 0 then ⟨0, by omega⟩
            else ⟨wNext q t.val c, wNext_lt hq t.isLt c⟩
          have ht'_le : t'.val ≤ t.val + 1 := by
            dsimp [t']; split_ifs
            · exact Nat.zero_le _
            · exact ht_next
          have hstep : (expandedDFA hk hq).step (s, r, t) c = (s', ⟨0, by omega⟩, t') := by
            simp only [expandedDFA, phaseStep, decide_eq_false hnoW, Bool.false_eq_true, ↓reduceIte,
              hr_lt, ↓reduceDIte, Fin.val_mk, s', t']
          have h1 : (baseTimeout k s'.i - s'.j + 1) * q ≤ (baseTimeout k s.i - s.j) * q :=
            Nat.mul_le_mul_right q (Nat.succ_le_of_lt hdec)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hm'_lt : (baseTimeout k s'.i - s'.j) * q - 0 < m := by
            rw [Nat.sub_zero, ← hm, hr_eq]; omega
          have ht'_bound : t'.val + ((baseTimeout k s'.i - s'.j) * q - 0) < 11 * q := by
            rw [Nat.sub_zero]
            have : r.val + 1 = q := by have := r.isLt; omega
            have hle : (baseTimeout k s'.i - s'.j) * q + q ≤ (baseTimeout k s.i - s.j) * q := h1
            have : t'.val ≤ t.val + 1 := ht'_le
            have : t.val + ((baseTimeout k s.i - s.j) * q - r.val) < 11 * q := ht
            omega
          obtain ⟨u, hune, hupref, huret⟩ := ih ((baseTimeout k s'.i - s'.j) * q - 0) hm'_lt
            s' ⟨0, by omega⟩ t' hs' ht'_bound rest (by simp at hw; omega) rfl
          obtain ⟨z, hz⟩ := hupref
          exact ⟨c :: u, by simp, ⟨z, by simp [hz]⟩, by simpa [CompleteDFA.run, hstep] using huret⟩

/-- **§12.1 Eventual return**: every sufficiently long word from any state of `expandedDFA hk hq`
visits `expandedRoot hk hq`! -/
theorem expandedDFA_eventuallyReturns {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    EventuallyReturns (expandedDFA hk hq) := by
  let B : ℕ := 4 * k * (8 * k + 1) + 8 * k
  let pot (s : BaseState k) : ℕ := (4 * k - s.i) * (8 * k + 1) + (baseTimeout k s.i - s.j)
  have hpot_pos : ∀ s : BaseState k, 1 ≤ pot s := fun s => by have := s.hj; dsimp [pot]; omega
  have hpot_le : ∀ s : BaseState k, pot s ≤ B := fun s => by
    have h1 : 4 * k - s.i ≤ 4 * k := by omega
    have h2 : baseTimeout k s.i - s.j ≤ 8 * k := by have := baseTimeout_le (k := k) (i := s.i); omega
    have := Nat.mul_le_mul_right (8 * k + 1) h1
    dsimp [pot, B]; omega
  have hstep_dec : ∀ (s : BaseState k) (a : Fin 2),
      (baseDFA hk .simple).step s a = baseRoot hk ∨ pot ((baseDFA hk .simple).step s a) < pot s := by
    intro s a
    match a with
    | ⟨0, _⟩ =>
      by_cases h : s.j + 1 < baseTimeout k s.i
      · right
        have hs0 : (baseDFA hk .simple).step s ⟨0, by omega⟩ = ⟨s.i, s.hi, s.j + 1, h⟩ := by
          dsimp only [baseDFA]; exact dite_eq_left h
        rw [hs0]; dsimp only [pot]; omega
      · left
        dsimp only [baseDFA]; exact dite_eq_right h
    | ⟨1, _⟩ =>
      change (⟨baseH k .simple s.i s.j, baseH_lt hk .simple s.i s.j, 0,
          baseTimeout_pos (baseH_lt hk .simple s.i s.j)⟩ : BaseState k) = baseRoot hk ∨ _
      rcases baseH_eq_two hk .simple s.hi s.hj with h0 | hgt
      · exact Or.inl (BaseState.ext h0 rfl)
      · right; dsimp only [pot]
        have hi' := baseH_lt hk .simple s.i s.j
        have hT' := baseTimeout_le (k := k) (i := baseH k .simple s.i s.j)
        have hdrop : (4 * k - baseH k .simple s.i s.j) + 1 ≤ 4 * k - s.i := by omega
        calc (4 * k - baseH k .simple s.i s.j) * (8 * k + 1) + (baseTimeout k (baseH k .simple s.i s.j) - 0)
            ≤ (4 * k - baseH k .simple s.i s.j) * (8 * k + 1) + 8 * k := by omega
          _ < (4 * k - baseH k .simple s.i s.j + 1) * (8 * k + 1) := by ring_nf; omega
          _ ≤ (4 * k - s.i) * (8 * k + 1) := Nat.mul_le_mul_right _ hdrop
          _ ≤ (4 * k - s.i) * (8 * k + 1) + (baseTimeout k s.i - s.j) := Nat.le_add_right _ _
  refine ⟨B * q + 8 * q, fun st w hw => ?_⟩
  let m (s : BaseState k) (r : Fin q) : ℕ := pot s * q - r.val
  have hm_pos : ∀ s r, 0 < m s r := fun s r => by
    have h1 := Nat.le_mul_of_pos_left q (hpot_pos s); have := r.isLt; dsimp [m]; omega
  have haux : ∀ (n : ℕ) (st : ExpandedState k q) (w : List (Fin 2)),
      m st.1 st.2.1 ≤ n → n + 8 * q ≤ w.length →
      ∃ u : List (Fin 2), u ≠ [] ∧ u <+: w ∧ (expandedDFA hk hq).run st u = expandedRoot hk hq := by
    intro n
    induction n with
    | zero => intro st _ hle _; have := hm_pos st.1 st.2.1; omega
    | succ n ih =>
      intro ⟨s, r, t⟩ w hle hw
      cases w with
      | nil => simp at hw
      | cons c rest =>
        set sr₁ := phaseStep hk hq (s, r) c
        have hnormal : (expandedDFA hk hq).step (s, r, t) c =
            (sr₁.1, sr₁.2,
             if sr₁.1 = baseRoot hk ∧ sr₁.2.val = 0 then ⟨0, by omega⟩
             else ⟨wNext q t.val c, wNext_lt hq t.isLt c⟩) →
            ∃ u : List (Fin 2), u ≠ [] ∧ u <+: c :: rest ∧
              (expandedDFA hk hq).run (s, r, t) u = expandedRoot hk hq := fun hstep => by
          by_cases hr_lt : r.val + 1 < q
          · have hsr1 : sr₁ = (s, ⟨r.val + 1, hr_lt⟩) := by simp [sr₁, phaseStep, hr_lt]
            rw [hsr1] at hstep
            have hle' : m s ⟨r.val + 1, hr_lt⟩ ≤ n := by
              dsimp only [m] at hle ⊢; omega
            obtain ⟨u, hune, hupref, huret⟩ := ih (s, ⟨r.val + 1, hr_lt⟩,
              if s = baseRoot hk ∧ r.val + 1 = 0 then ⟨0, by omega⟩
              else ⟨wNext q t.val c, wNext_lt hq t.isLt c⟩) rest hle' (by simp at hw; omega)
            obtain ⟨z, hz⟩ := hupref
            exact ⟨c :: u, by simp, ⟨z, by simp [hz]⟩, by simpa [CompleteDFA.run, hstep] using huret⟩
          · have hsr1 : sr₁ = ((baseDFA hk .simple).step s c, ⟨0, by omega⟩) := by
              simp [sr₁, phaseStep, hr_lt]
            rw [hsr1] at hstep
            rcases hstep_dec s c with hroot | hdec
            · rw [hroot] at hstep
              exact ⟨[c], by simp, ⟨rest, rfl⟩, by simpa [CompleteDFA.run, expandedRoot] using hstep⟩
            · have hm' : m ((baseDFA hk .simple).step s c) ⟨0, by omega⟩ ≤ n := by
                dsimp only [m] at hle ⊢
                rw [Nat.sub_zero]
                have hr_eq : r.val = q - 1 := by have := r.isLt; omega
                have h1 : (pot ((baseDFA hk .simple).step s c) + 1) * q ≤ pot s * q :=
                  Nat.mul_le_mul_right q (Nat.succ_le_of_lt hdec)
                rw [Nat.add_mul, Nat.one_mul] at h1
                omega
              obtain ⟨u, hune, hupref, huret⟩ := ih ((baseDFA hk .simple).step s c, ⟨0, by omega⟩,
                if (baseDFA hk .simple).step s c = baseRoot hk ∧ (0 : ℕ) = 0 then ⟨0, by omega⟩
                else ⟨wNext q t.val c, wNext_lt hq t.isLt c⟩) rest hm' (by simp at hw; omega)
              obtain ⟨z, hz⟩ := hupref
              exact ⟨c :: u, by simp, ⟨z, by simp [hz]⟩, by simpa [CompleteDFA.run, hstep] using huret⟩
        by_cases hhit : t.val = 11 * q - 1 ∧ c = 1
        · by_cases hmov : extraRho hk hq sr₁.1 sr₁.2 ≠ sr₁
          · have hsr2_tail : 4 * (k - 1) ≤ (extraRho hk hq sr₁.1 sr₁.2).1.i ∧
                (extraRho hk hq sr₁.1 sr₁.2).1.j = 0 ∧
                (extraRho hk hq sr₁.1 sr₁.2).2.val ≤ 1 := by
              unfold extraRho at hmov ⊢
              split_ifs at hmov ⊢ with h1 h2 h3
              · exact ⟨by dsimp; omega, rfl, by dsimp; omega⟩
              · exact ⟨by dsimp; omega, rfl, by dsimp; omega⟩
              · exact ⟨by dsimp; omega, rfl, by dsimp; omega⟩
              · exact absurd rfl hmov
            have hT_le8 : baseTimeout k (extraRho hk hq sr₁.1 sr₁.2).1.i ≤ 8 := by
              unfold baseTimeout
              have : (extraRho hk hq sr₁.1 sr₁.2).1.i / 4 = k - 1 := by
                have := (extraRho hk hq sr₁.1 sr₁.2).1.hi; omega
              rw [this]; by_cases h0 : (extraRho hk hq sr₁.1 sr₁.2).1.i % 4 = 0 <;>
                simp only [h0, ite_true, ite_false] <;> omega
            have ht'_zero : wNext q t.val c = 0 := by
              rw [hhit.1, hhit.2, wNext_step_one hq (by omega)]; split_ifs <;> omega
            have hstep : (expandedDFA hk hq).step (s, r, t) c =
                ((extraRho hk hq sr₁.1 sr₁.2).1, (extraRho hk hq sr₁.1 sr₁.2).2, ⟨0, by omega⟩) := by
              have hne_r : ¬ ((extraRho hk hq sr₁.1 sr₁.2).1 = baseRoot hk ∧ (extraRho hk hq sr₁.1 sr₁.2).2.val = 0) := by
                intro ⟨h1, _⟩; have := congrArg BaseState.i h1; dsimp [baseRoot] at this; omega
              have hstep_eq : (expandedDFA hk hq).step (s, r, t) c =
                  ((extraRho hk hq sr₁.1 sr₁.2).1, (extraRho hk hq sr₁.1 sr₁.2).2,
                   if (extraRho hk hq sr₁.1 sr₁.2).1 = baseRoot hk ∧ (extraRho hk hq sr₁.1 sr₁.2).2.val = 0
                   then ⟨0, by omega⟩
                   else ⟨wNext q t.val c, wNext_lt hq t.isLt c⟩) := by
                dsimp only [expandedDFA]
                rw [decide_eq_true hhit, ite_eq_left rfl]
              rw [hstep_eq, ite_eq_right hne_r]
              exact Prod.ext rfl (Prod.ext rfl (Fin.ext ht'_zero))
            have hlen_tail : (baseTimeout k (extraRho hk hq sr₁.1 sr₁.2).1.i -
                (extraRho hk hq sr₁.1 sr₁.2).1.j) * q - (extraRho hk hq sr₁.1 sr₁.2).2.val ≤ 8 * q := by
              calc _ ≤ baseTimeout k (extraRho hk hq sr₁.1 sr₁.2).1.i * q := by
                    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right q (Nat.sub_le _ _))
                _ ≤ 8 * q := Nat.mul_le_mul_right q hT_le8
            obtain ⟨u, hune, hupref, huret⟩ := expandedDFA_fast_return_tail' hk hq
              (extraRho hk hq sr₁.1 sr₁.2).1 (extraRho hk hq sr₁.1 sr₁.2).2 ⟨0, by omega⟩
              hsr2_tail.1 (by dsimp; omega) rest (by simp at hw; omega)
            obtain ⟨z, hz⟩ := hupref
            exact ⟨c :: u, by simp, ⟨z, by simp [hz]⟩, by simpa [CompleteDFA.run, hstep] using huret⟩
          · push Not at hmov
            exact hnormal (by
              dsimp only [expandedDFA]
              rw [decide_eq_true hhit, ite_eq_left rfl, hmov])
        · exact hnormal (by
            dsimp only [expandedDFA]
            rw [decide_eq_false hhit, ite_eq_right (by decide)])
  exact haux (B * q) st w (by dsimp [m]; have := hpot_le st.1; have := Nat.mul_le_mul_right q this; omega) hw

/-- `firstReturns (expandedDFA hk hq)` is a finite maximal prefix code (and finite maximal code). -/
theorem expandedDFA_isFiniteMaximalPrefixCode {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    IsFiniteMaximalPrefixCode (firstReturns (expandedDFA hk hq)) ∧
    IsFiniteMaximalCode (firstReturns (expandedDFA hk hq)) := by
  have := firstReturns_isFiniteMaximalPrefixCode (expandedDFA hk hq) (expandedDFA_eventuallyReturns hk hq)
  exact ⟨this.1, this.2.1⟩

/-! ### Part 3: Letter orders and §13 helper invariants -/

/-- Exact letter orders: `a` has order `8kq` and `b` has order `4kq`. -/
theorem expandedDFA_letter_orders {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    IsLetterOrder (firstReturns (expandedDFA hk hq)) 0 (8 * k * q) ∧
    IsLetterOrder (firstReturns (expandedDFA hk hq)) 1 (4 * k * q) := by
  have hT0 : baseTimeout k 0 = 8 * k := by simp [baseTimeout]
  have ha_base : ∀ (j : ℕ) (hj : j < 8 * k),
      (baseDFA hk .simple).run (baseRoot hk) (List.replicate j 0) =
        ⟨0, by omega, j, by rw [hT0]; exact hj⟩ := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [List.replicate_succ', CompleteDFA.run_append, ih (by omega)]
      simp only [CompleteDFA.run, baseDFA, ite_true]
      rw [dite_eq_left (by omega)]
  have ha_base_ret : (baseDFA hk .simple).run (baseRoot hk) (List.replicate (8 * k) 0) = baseRoot hk := by
    rw [show 8 * k = (8 * k - 1) + 1 by omega, List.replicate_succ', CompleteDFA.run_append,
      ha_base (8 * k - 1) (by omega)]
    simp only [CompleteDFA.run, baseDFA, ite_true]
    rw [dite_eq_right (by omega)]
  have hb_base : ∀ j : ℕ, j ≤ 4 * k →
      (baseDFA hk .simple).run (baseRoot hk) (List.replicate j 1) =
        ⟨j % (4 * k), Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [List.replicate_succ', CompleteDFA.run_append, ih (by omega)]
      simp only [CompleteDFA.run, baseDFA, Fin.one_eq_zero_iff]
      have h0 : baseH k .simple (j % (4 * k)) 0 = (j + 1) % (4 * k) := by
        rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega),
          Nat.mod_eq_of_lt (by omega : j < 4 * k)]
      exact BaseState.ext h0 rfl
  have ha_no_hitW : ∀ m : ℕ, ∀ p c, p ++ [c] <+: List.replicate m (0 : Fin 2) →
      ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := fun m p c hp ⟨_, hc⟩ => by
    subst hc
    have hmem : (1 : Fin 2) ∈ List.replicate m (0 : Fin 2) := hp.subset (by simp)
    exact absurd (List.eq_of_mem_replicate hmem) (by decide)
  have hb_run : ∀ m : ℕ,
      (expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate m 1) =
        (((phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩) (List.replicate m 1)).1,
         ((phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩) (List.replicate m 1)).2,
         ⟨0, by omega⟩) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ', CompleteDFA.run_append, CompleteDFA.run_append, ih]
      simp only [CompleteDFA.run, expandedDFA, phaseDFA]
      have hno : ¬ ((0 : ℕ) = 11 * q - 1 ∧ (1 : Fin 2) = 1) := by omega
      have hstep_eq : ∀ (st0 : BaseState k × Fin q),
          (expandedDFA hk hq).step (st0.1, st0.2, ⟨0, by omega⟩) 1 =
            ((phaseStep hk hq st0 1).1, (phaseStep hk hq st0 1).2, ⟨0, by omega⟩) := fun st0 => by
        dsimp only [expandedDFA]
        rw [decide_eq_false hno, ite_eq_right (by decide)]
        by_cases hr : (phaseStep hk hq st0 1).1 = baseRoot hk ∧ (phaseStep hk hq st0 1).2.val = 0
        · rw [ite_eq_left hr]
        · rw [ite_eq_right hr]; exact Prod.ext rfl (Prod.ext rfl (Fin.ext (wNext_zero_one q hq)))
      exact hstep_eq ((phaseDFA hk hq).run (baseRoot hk, ⟨0, by omega⟩) (List.replicate m 1))
  have ha_ret : (expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (8 * k * q) 0) = expandedRoot hk hq := by
    have hph := expandedDFA_eq_phase_of_no_hitW_zero hk hq (baseRoot hk) ⟨0, by omega⟩
      (List.replicate (8 * k * q) 0) (ha_no_hitW (8 * k * q))
    rw [phaseDFA_run_replicate] at hph
    have hdiv : (0 + 8 * k * q) / q = 8 * k := by rw [zero_add, Nat.mul_div_cancel _ (by omega)]
    have hmod : (0 + 8 * k * q) % q = 0 := by rw [zero_add, Nat.mul_mod_left]
    have hs : ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (8 * k * q) 0)).1 = baseRoot hk := by
      have := hph.1; dsimp at this; rw [hdiv, ha_base_ret] at this; exact this
    have hr : ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (8 * k * q) 0)).2.1 = ⟨0, by omega⟩ :=
      Fin.ext (by have := congrArg Fin.val hph.2; dsimp at this; rwa [hmod] at this)
    have ht : ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (8 * k * q) 0)).2.2 = ⟨0, by omega⟩ := by
      have hpos : 0 < 8 * k * q := by positivity
      rw [show 8 * k * q = (8 * k * q - 1) + 1 by omega, List.replicate_succ', CompleteDFA.run_append] at hs hr ⊢
      change ((expandedDFA hk hq).step _ 0).1 = baseRoot hk at hs
      change ((expandedDFA hk hq).step _ 0).2.1 = ⟨0, by omega⟩ at hr
      change ((expandedDFA hk hq).step _ 0).2.2 = ⟨0, by omega⟩
      dsimp only [expandedDFA] at hs hr ⊢
      rw [ite_eq_left ⟨hs, congrArg Fin.val hr⟩]
    exact Prod.ext hs (Prod.ext hr ht)
  have hb_ret : (expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (4 * k * q) 1) = expandedRoot hk hq := by
    rw [hb_run, phaseDFA_run_replicate]
    have hdiv : (0 + 4 * k * q) / q = 4 * k := by rw [zero_add, Nat.mul_div_cancel _ (by omega)]
    have hmod : (0 + 4 * k * q) % q = 0 := by rw [zero_add, Nat.mul_mod_left]
    refine Prod.ext ?_ (Prod.ext (Fin.ext hmod) rfl)
    dsimp; rw [hdiv, hb_base (4 * k) le_rfl]; exact BaseState.ext (Nat.mod_self _) rfl
  constructor
  · refine ⟨by positivity, ?_, ha_ret, fun u hune hupref huneq => ?_⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · obtain ⟨z, hz⟩ := hupref
      have hlen_lt : u.length < 8 * k * q := by
        have h1 := congrArg List.length hz; simp only [List.length_append, List.length_replicate] at h1
        have hzn : z ≠ [] := fun h0 => huneq (by rw [h0, List.append_nil] at hz; exact hz)
        have := List.length_pos_of_ne_nil hzn; omega
      have hu_eq : u = List.replicate u.length 0 := by
        have := congrArg (List.take u.length) hz
        rw [List.take_left, List.take_replicate] at this
        simpa [Nat.min_eq_left hlen_lt.le] using this
      rw [hu_eq]
      intro hret
      have hph := expandedDFA_eq_phase_of_no_hitW_zero hk hq (baseRoot hk) ⟨0, by omega⟩
        (List.replicate u.length 0) (ha_no_hitW u.length)
      rw [phaseDFA_run_replicate] at hph
      have hdiv_lt : (0 + u.length) / q < 8 * k := by
        rw [zero_add]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      change ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate u.length 0)) = expandedRoot hk hq at hret
      have h1 : ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate u.length 0)).1 =
          (baseDFA hk .simple).run (baseRoot hk) (List.replicate ((0 + u.length) / q) 0) := hph.1
      rw [hret] at h1
      have h1j := congrArg BaseState.j h1.symm
      rw [ha_base _ hdiv_lt] at h1j
      dsimp [baseRoot, expandedRoot] at h1j
      have h2 := congrArg Fin.val hph.2
      change ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate u.length 0)).2.1.val =
        (0 + u.length) % q at h2
      rw [hret] at h2
      dsimp [expandedRoot] at h2
      have hlen_pos := List.length_pos_of_ne_nil hune
      have hda := Nat.div_add_mod u.length q
      rw [zero_add] at h1j h2
      rw [h1j, ← h2, Nat.mul_zero, Nat.add_zero] at hda
      rw [hda] at hlen_pos
      omega
  · refine ⟨by positivity, ?_, hb_ret, fun u hune hupref huneq => ?_⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · obtain ⟨z, hz⟩ := hupref
      have hlen_lt : u.length < 4 * k * q := by
        have h1 := congrArg List.length hz; simp only [List.length_append, List.length_replicate] at h1
        have hzn : z ≠ [] := fun h0 => huneq (by rw [h0, List.append_nil] at hz; exact hz)
        have := List.length_pos_of_ne_nil hzn; omega
      have hu_eq : u = List.replicate u.length 1 := by
        have := congrArg (List.take u.length) hz
        rw [List.take_left, List.take_replicate] at this
        simpa [Nat.min_eq_left hlen_lt.le] using this
      rw [hu_eq]
      change (expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate u.length 1) ≠ expandedRoot hk hq
      rw [hb_run, phaseDFA_run_replicate]
      intro hret
      have hdiv_lt : (0 + u.length) / q < 4 * k := by
        rw [zero_add]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have h1 := congrArg (fun st : ExpandedState k q => st.1.i) hret
      dsimp at h1; rw [hb_base _ hdiv_lt.le] at h1
      dsimp [expandedRoot, baseRoot] at h1
      rw [Nat.mod_eq_of_lt hdiv_lt] at h1
      have h2 := congrArg (fun st : ExpandedState k q => st.2.1.val) hret
      dsimp [expandedRoot] at h2
      have hlen_pos := List.length_pos_of_ne_nil hune
      have hda := Nat.div_add_mod u.length q
      rw [zero_add] at h1 h2
      rw [h1, h2, Nat.mul_zero, Nat.add_zero] at hda
      rw [hda] at hlen_pos
      omega

/-- **§13 helper (v-witness)**: there exists `v` such that both `v` and `b^{2q} ++ v`
map `expandedRoot hk hq` to `expandedRoot hk hq`. -/
theorem expandedDFA_v_witness {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    ∃ v : List (Fin 2),
      (expandedDFA hk hq).run (expandedRoot hk hq) v = expandedRoot hk hq ∧
      (expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (2 * q) 1 ++ v) = expandedRoot hk hq := by
  let v0 : List (Fin 2) :=
    List.replicate 4 1 ++ List.replicate 7 0 ++ [1] ++ List.replicate (4 * k - 8) 1
  let v : List (Fin 2) := repWord q v0
  have hrep_repl : ∀ (c : Fin 2) (m : ℕ), repWord q (List.replicate m c) = List.replicate (m * q) c := by
    intro c m; induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih]; ring
  have hb_run : ∀ (i r : ℕ) (hi : i < 4 * k),
      (baseDFA hk .simple).run ⟨i, hi, 0, baseTimeout_pos hi⟩ (List.replicate r 1) =
        ⟨(i + r) % (4 * k), Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ :=
    fun i r hi => by
      induction r with
      | zero => simp [CompleteDFA.run, Nat.mod_eq_of_lt hi]
      | succ r ih =>
        rw [List.replicate_succ', CompleteDFA.run_append, ih]
        simp only [CompleteDFA.run, baseDFA, Fin.one_eq_zero_iff]
        have h0 : baseH k .simple ((i + r) % (4 * k)) 0 = (i + (r + 1)) % (4 * k) := by
          rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega),
            Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc]
        exact BaseState.ext h0 rfl
  have hv0_eq : v0 = List.replicate 4 1 ++ (List.replicate 7 0 ++ [1]) ++ List.replicate (4 * k - 8) 1 := by
    simp only [v0, List.append_assoc]
  have hv_base : (baseDFA hk .simple).run (baseRoot hk) v0 = baseRoot hk := by
    rw [hv0_eq, CompleteDFA.run_append, CompleteDFA.run_append]
    have h4 : (baseDFA hk .simple).run (baseRoot hk) (List.replicate 4 1) =
        ⟨4, by omega, 0, baseTimeout_pos (by omega)⟩ := by
      have h := hb_run 0 4 (by omega)
      exact h.trans (BaseState.ext (by change (0 + 4) % (4 * k) = 4; rw [zero_add, Nat.mod_eq_of_lt (by omega)]) rfl)
    rw [h4]
    have h47 : (baseDFA hk .simple).run ⟨4, by omega, 0, baseTimeout_pos (by omega)⟩
        (List.replicate 7 0 ++ [1]) = ⟨8, by omega, 0, baseTimeout_pos (by omega)⟩ := by
      rw [baseDFA_run_a_b hk .simple 4 7 (by omega)]
      have h7_4 : baseH k .simple 4 7 = 8 := by
        rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
        simp only [show ¬ (7 ≤ 3) by omega, show ¬ (9 ≤ 7 ∧ 7 ≤ 11) by omega,
          show ¬ (14 ≤ 7) by omega, ite_false, baseTableRaw]
        simp [Nat.mod_eq_of_lt (by omega : 2 < k)]
      exact BaseState.ext h7_4 rfl
    rw [h47, hb_run 8 (4 * k - 8) (by omega)]
    exact BaseState.ext (by change (8 + (4 * k - 8)) % (4 * k) = 0; rw [show 8 + (4 * k - 8) = 4 * k by omega, Nat.mod_self]) rfl
  have hb2v_base : (baseDFA hk .simple).run (baseRoot hk) (List.replicate 2 1 ++ v0) = baseRoot hk := by
    rw [CompleteDFA.run_append]
    have h2 : (baseDFA hk .simple).run (baseRoot hk) (List.replicate 2 1) =
        ⟨2, by omega, 0, baseTimeout_pos (by omega)⟩ := by
      have h := hb_run 0 2 (by omega)
      exact h.trans (BaseState.ext (by change (0 + 2) % (4 * k) = 2; rw [zero_add, Nat.mod_eq_of_lt (by omega)]) rfl)
    rw [h2, hv0_eq, CompleteDFA.run_append, CompleteDFA.run_append]
    have h6 : (baseDFA hk .simple).run ⟨2, by omega, 0, baseTimeout_pos (by omega)⟩
        (List.replicate 4 1) = ⟨6, by omega, 0, baseTimeout_pos (by omega)⟩ := by
      have h := hb_run 2 4 (by omega)
      exact h.trans (BaseState.ext (by change (2 + 4) % (4 * k) = 6; rw [Nat.mod_eq_of_lt (by omega)]) rfl)
    rw [h6]
    have h67 : (baseDFA hk .simple).run ⟨6, by omega, 0, baseTimeout_pos (by omega)⟩
        (List.replicate 7 0 ++ [1]) = ⟨8, by omega, 0, baseTimeout_pos (by omega)⟩ := by
      rw [baseDFA_run_a_b hk .simple 6 7 (by omega)]
      have h7_6 : baseH k .simple 6 7 = 8 := by
        rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
        simp only [show ¬ (7 ≤ 3) by omega, show ¬ (9 ≤ 7 ∧ 7 ≤ 11) by omega,
          show ¬ (14 ≤ 7) by omega, ite_false, baseTableRaw, swapT]
        simp [Nat.mod_eq_of_lt (by omega : 2 < k)]
      exact BaseState.ext h7_6 rfl
    rw [h67, hb_run 8 (4 * k - 8) (by omega)]
    exact BaseState.ext (by change (8 + (4 * k - 8)) % (4 * k) = 0; rw [show 8 + (4 * k - 8) = 4 * k by omega, Nat.mod_self]) rfl
  have hv_eq : v = List.replicate (4 * q) 1 ++ List.replicate (7 * q) 0 ++ List.replicate ((4 * k - 7) * q) 1 := by
    change repWord q (List.replicate 4 1 ++ List.replicate 7 0 ++ [1] ++ List.replicate (4 * k - 8) 1) = _
    rw [repWord_append, repWord_append, repWord_append,
      hrep_repl 1 4, hrep_repl 0 7, hrep_repl 1 (4 * k - 8)]
    simp only [repWord_cons, repWord_nil, List.append_nil, List.append_assoc, ← List.replicate_add]
    congr 3; rw [show 4 * k - 7 = 1 + (4 * k - 8) by omega, Nat.add_mul, Nat.one_mul]
  have hb2v_eq : List.replicate (2 * q) 1 ++ v =
      List.replicate (6 * q) 1 ++ List.replicate (7 * q) 0 ++ List.replicate ((4 * k - 7) * q) 1 := by
    rw [hv_eq]; simp only [← List.append_assoc, ← List.replicate_add]; congr 3; ring
  have hsplit_tail : (4 * k - 7) * q = (4 * k - 9) * q + 2 * q := by
    rw [show 4 * k - 7 = (4 * k - 9) + 2 by omega, Nat.add_mul]
  refine ⟨v, ?_, ?_⟩
  · have hno : ∀ p c, p ++ [c] <+: v → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
      intro p c hp ⟨heq, _⟩
      have hle := wNext_lt_2q_of_b_a_b hq (4 * q) (7 * q) ((4 * k - 7) * q) p
        (by rw [← hv_eq]; obtain ⟨z, hz⟩ := hp; exact ⟨[c] ++ z, by simpa [List.append_assoc] using hz⟩)
      omega
    have hph := expandedDFA_eq_phase_of_no_hitW_zero hk hq (baseRoot hk) ⟨0, by omega⟩ v hno
    rw [phaseDFA_run_repWord hk hq (baseRoot hk) ⟨0, by omega⟩ v0, hv_base] at hph
    have ht0 : ((expandedDFA hk hq).run (expandedRoot hk hq) v).2.2.val = 0 := by
      rw [hv_eq, hsplit_tail, List.replicate_add, ← List.append_assoc]
      exact expandedDFA_trd_zero_of_ends_in_b2q hk hq _ _
    exact Prod.ext hph.1 (Prod.ext hph.2 (Fin.ext ht0))
  · have hrep2 : List.replicate (2 * q) 1 ++ v = repWord q (List.replicate 2 1 ++ v0) := by
      rw [repWord_append, hrep_repl 1 2]
    have hno : ∀ p c, p ++ [c] <+: List.replicate (2 * q) 1 ++ v →
        ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
      intro p c hp ⟨heq, _⟩
      have hle := wNext_lt_2q_of_b_a_b hq (6 * q) (7 * q) ((4 * k - 7) * q) p
        (by rw [← hb2v_eq]; obtain ⟨z, hz⟩ := hp; exact ⟨[c] ++ z, by simpa [List.append_assoc] using hz⟩)
      omega
    have hph := expandedDFA_eq_phase_of_no_hitW_zero hk hq (baseRoot hk) ⟨0, by omega⟩
      (List.replicate (2 * q) 1 ++ v) hno
    have hph2 : ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (2 * q) 1 ++ v)).1 = baseRoot hk ∧
        ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (2 * q) 1 ++ v)).2.1 = ⟨0, by omega⟩ := by
      rw [hrep2, phaseDFA_run_repWord hk hq (baseRoot hk) ⟨0, by omega⟩ _, hb2v_base] at hph
      rw [← hrep2] at hph
      exact hph
    have ht0 : ((expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate (2 * q) 1 ++ v)).2.2.val = 0 := by
      rw [hb2v_eq, hsplit_tail, List.replicate_add, ← List.append_assoc]
      exact expandedDFA_trd_zero_of_ends_in_b2q hk hq _ _
    exact Prod.ext hph2.1 (Prod.ext hph2.2 (Fin.ext ht0))

/-- **§13 helper (no 2d return)**: every non-root accessible state `st` (more generally, every
`st ≠ expandedRoot hk hq` with `st.1 = baseRoot hk → st.2.1.val ≠ 0`) returns to `expandedRoot`
on some `1^t` with `0 < t < 4 * k * q`. -/
theorem expandedDFA_no_2d_ret {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (st : ExpandedState k q) (_hne : st ≠ expandedRoot hk hq)
    (hwf : st.1 = baseRoot hk → st.2.1.val ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ t < 4 * k * q ∧
      (expandedDFA hk hq).run st (List.replicate t 1) = expandedRoot hk hq := by
  have hb_base_step : ∀ (i r : ℕ) (hi : i < 4 * k),
      (baseDFA hk .simple).run ⟨i, hi, 0, baseTimeout_pos hi⟩ (List.replicate r 1) =
        ⟨(i + r) % (4 * k), Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ :=
    fun i r hi => by
      induction r with
      | zero => simp [CompleteDFA.run, Nat.mod_eq_of_lt hi]
      | succ r ih =>
        rw [List.replicate_succ', CompleteDFA.run_append, ih]
        simp only [CompleteDFA.run, baseDFA, Fin.one_eq_zero_iff]
        have h0 : baseH k .simple ((i + r) % (4 * k)) 0 = (i + (r + 1)) % (4 * k) := by
          rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega),
            Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc]
        exact BaseState.ext h0 rfl
  have hret_row0 : ∀ (i : ℕ) (hi : i < 4 * k) (r : Fin q),
      (expandedDFA hk hq).run (⟨i, hi, 0, baseTimeout_pos hi⟩, r, ⟨0, by omega⟩)
        (List.replicate ((4 * k - i) * q - r.val) 1) = expandedRoot hk hq := by
    intro i hi r
    have hrun_eq : ∀ m : ℕ,
        (expandedDFA hk hq).run (⟨i, hi, 0, baseTimeout_pos hi⟩, r, ⟨0, by omega⟩) (List.replicate m 1) =
          (((phaseDFA hk hq).run (⟨i, hi, 0, baseTimeout_pos hi⟩, r) (List.replicate m 1)).1,
           ((phaseDFA hk hq).run (⟨i, hi, 0, baseTimeout_pos hi⟩, r) (List.replicate m 1)).2,
           ⟨0, by omega⟩) := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ', CompleteDFA.run_append, CompleteDFA.run_append, ih]
        simp only [CompleteDFA.run, expandedDFA, phaseDFA]
        have hno : ¬ ((0 : ℕ) = 11 * q - 1 ∧ (1 : Fin 2) = 1) := by omega
        have hstep_eq : ∀ (st0 : BaseState k × Fin q),
            (expandedDFA hk hq).step (st0.1, st0.2, ⟨0, by omega⟩) 1 =
              ((phaseStep hk hq st0 1).1, (phaseStep hk hq st0 1).2, ⟨0, by omega⟩) := fun st0 => by
          dsimp only [expandedDFA]
          rw [decide_eq_false hno, ite_eq_right (by decide)]
          by_cases hr : (phaseStep hk hq st0 1).1 = baseRoot hk ∧ (phaseStep hk hq st0 1).2.val = 0
          · rw [ite_eq_left hr]
          · rw [ite_eq_right hr]; exact Prod.ext rfl (Prod.ext rfl (Fin.ext (wNext_zero_one q hq)))
        exact hstep_eq ((phaseDFA hk hq).run (⟨i, hi, 0, baseTimeout_pos hi⟩, r) (List.replicate m 1))
    rw [hrun_eq, phaseDFA_run_replicate]
    have hle : r.val ≤ (4 * k - i) * q := by
      have := Nat.le_mul_of_pos_left q (by omega : 1 ≤ 4 * k - i); have := r.isLt; omega
    have hdiv : (r.val + ((4 * k - i) * q - r.val)) / q = 4 * k - i := by
      rw [Nat.add_sub_of_le hle, Nat.mul_div_cancel _ (by omega)]
    have hmod : (r.val + ((4 * k - i) * q - r.val)) % q = 0 := by
      rw [Nat.add_sub_of_le hle, Nat.mul_mod_left]
    refine Prod.ext ?_ (Prod.ext (Fin.ext hmod) rfl)
    dsimp; rw [hdiv, hb_base_step i (4 * k - i) hi]
    exact BaseState.ext (by change (i + (4 * k - i)) % (4 * k) = 0; rw [show i + (4 * k - i) = 4 * k by omega, Nat.mod_self]) rfl
  have hb_step_jpos : ∀ (s : BaseState k), s.j > 0 →
      baseH k .simple s.i s.j = 0 ∨ 2 ≤ baseH k .simple s.i s.j := by
    intro s hjp
    by_cases hi0 : s.i = 0
    · have hjlt := s.hj; rw [hi0] at hjlt
      have hT0 : baseTimeout k 0 = 8 * k := by simp [baseTimeout]
      rw [hT0] at hjlt; rw [hi0]
      by_cases h14 : 14 ≤ s.j
      · have hrec : baseH k .simple 0 s.j = baseH0 k 4 (s.j - 8) := by
          rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h14]
          simp [Nat.mod_eq_of_lt (by omega : 4 < 4 * k)]
        rw [hrec]
        have hj8 : s.j - 8 < baseTimeout k 4 := by
          unfold baseTimeout; simp [show 4 / 4 = 1 by omega]; omega
        rcases baseH0_eq_two hk (by omega : 4 < 4 * k) hj8 with h0' | hgt'
        · exact Or.inl h0'
        · exact Or.inr (by omega)
      · have hj_cases : s.j = 1 ∨ s.j = 2 ∨ s.j = 3 ∨ s.j = 4 ∨ s.j = 5 ∨ s.j = 6 ∨
            s.j = 7 ∨ s.j = 8 ∨ s.j = 9 ∨ s.j = 10 ∨ s.j = 11 ∨ s.j = 12 ∨ s.j = 13 := by omega
        have h911 : ∀ j, 9 ≤ j → j ≤ 11 → baseH k .simple 0 j = j - 3 := fun j h1 h2 => by
          rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_right (by omega),
            ite_eq_left ⟨h1, h2⟩, zero_add, Nat.mod_eq_of_lt (by omega)]
        rcases hj_cases with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;> rw [hj]
        · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega),
            Nat.mod_eq_of_lt (by omega)]
        · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; simp [baseTableRaw]
        · right; rw [baseH, ite_eq_left rfl, baseH0, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]; simp [baseTableRaw, Nat.mod_eq_of_lt (by omega : 1 < k), baseRho]
        · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; simp [baseTableRaw]
        · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; simp [baseTableRaw, Nat.mod_eq_of_lt (by omega : 1 < k)]
        · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; simp [baseTableRaw, Nat.mod_eq_of_lt (by omega : 1 < k)]
        · right; rw [h911 9 (by omega) (by omega)]; omega
        · right; rw [h911 10 (by omega) (by omega)]; omega
        · right; rw [h911 11 (by omega) (by omega)]; omega
        · right; rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; simp [baseTableRaw, swapT, Nat.mod_eq_of_lt (by omega : 2 < k)]
        · have h13 : baseH k .simple 0 13 = 4 * (3 % k) := by
            rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
            simp [baseTableRaw, swapT]
          rw [h13]
          by_cases hk3 : k = 3
          · left; subst hk3; simp
          · right; rw [Nat.mod_eq_of_lt (by omega : 3 < k)]; omega
    · rcases baseH_eq_two hk .simple s.hi s.hj with h0 | hgt
      · exact Or.inl h0
      · exact Or.inr (by omega)
  have hmain : ∀ (s : BaseState k) (r : Fin q) (t : Fin (11 * q)),
      (s.j = 0 → s.i = 0 → r.val ≠ 0) →
      ∃ d : ℕ, 0 < d ∧ d < 4 * k * q ∧
        (expandedDFA hk hq).run (s, r, t) (List.replicate d 1) = expandedRoot hk hq := by
    intro s r t hwf0
    have hstep_b : ∀ (m : ℕ) (s : BaseState k) (r : Fin q) (t : Fin (11 * q)),
        m ≤ 2 * q →
        (∀ d, 0 < d → d ≤ m → (expandedDFA hk hq).run (s, r, t) (List.replicate d 1) ≠ expandedRoot hk hq) →
        (∃ d, m < d ∧ d < 4 * k * q ∧ (expandedDFA hk hq).run (s, r, t) (List.replicate d 1) = expandedRoot hk hq) ∨
        (let st' := (expandedDFA hk hq).run (s, r, t) (List.replicate m 1)
         st'.1 = ((phaseDFA hk hq).run (s, r) (List.replicate m 1)).1 ∧
         st'.2.1 = ((phaseDFA hk hq).run (s, r) (List.replicate m 1)).2 ∧
         (st'.2.2.val = 0 ∨ st'.2.2.val = (List.replicate m (1 : Fin 2)).foldl (wNext q) t.val)) := by
      intro m
      induction m with
      | zero => intro s r t _ _; exact Or.inr ⟨rfl, rfl, Or.inr rfl⟩
      | succ m ih =>
        intro s r t hm hno
        have hno' : ∀ d, 0 < d → d ≤ m →
            (expandedDFA hk hq).run (s, r, t) (List.replicate d 1) ≠ expandedRoot hk hq :=
          fun d h0 hd => hno d h0 (by omega)
        rcases ih s r t (by omega) hno' with hwin | ⟨hs1, hr1, ht1⟩
        · obtain ⟨d, hmd, hdlt, hret⟩ := hwin
          by_cases heq : d = m + 1
          · exact absurd (heq ▸ hret) (hno (m + 1) (by omega) le_rfl)
          · exact Or.inl ⟨d, by omega, hdlt, hret⟩
        · set st1 := (expandedDFA hk hq).run (s, r, t) (List.replicate m 1)
          set sr2 := phaseStep hk hq (st1.1, st1.2.1) 1
          have hsr2_eq : sr2 = (phaseDFA hk hq).run (s, r) (List.replicate (m + 1) 1) := by
            rw [List.replicate_succ', CompleteDFA.run_append]
            change phaseStep hk hq (st1.1, st1.2.1) 1 =
              phaseStep hk hq ((phaseDFA hk hq).run (s, r) (List.replicate m 1)) 1
            rw [hs1, hr1]
          have hrun_step : (expandedDFA hk hq).run (s, r, t) (List.replicate (m + 1) 1) =
              (expandedDFA hk hq).step st1 1 := by
            rw [List.replicate_succ', CompleteDFA.run_append]; rfl
          by_cases hhit : st1.2.2.val = 11 * q - 1
          · by_cases hmov : extraRho hk hq sr2.1 sr2.2 ≠ sr2
            · left
              have hsr2 : 4 * (k - 1) ≤ (extraRho hk hq sr2.1 sr2.2).1.i ∧
                  (extraRho hk hq sr2.1 sr2.2).1.j = 0 ∧
                  (extraRho hk hq sr2.1 sr2.2).2.val ≤ 1 := by
                unfold extraRho at hmov ⊢
                split_ifs at hmov ⊢ with ha hb hc
                · exact ⟨by dsimp; omega, rfl, by dsimp; omega⟩
                · exact ⟨by dsimp; omega, rfl, by dsimp; omega⟩
                · exact ⟨by dsimp; omega, rfl, by dsimp; omega⟩
                · exact absurd rfl hmov
              have ht2_zero : wNext q st1.2.2.val 1 = 0 := by
                rw [hhit, wNext_step_one hq (by omega)]; split_ifs <;> omega
              have hst_next : (expandedDFA hk hq).step st1 1 =
                  ((extraRho hk hq sr2.1 sr2.2).1, (extraRho hk hq sr2.1 sr2.2).2, ⟨0, by omega⟩) := by
                have hcond : (st1.2.2.val = 11 * q - 1 ∧ (1 : Fin 2) = 1) := ⟨hhit, rfl⟩
                have hne_r : ¬ ((extraRho hk hq sr2.1 sr2.2).1 = baseRoot hk ∧ (extraRho hk hq sr2.1 sr2.2).2.val = 0) := by
                  intro ⟨h1, _⟩; have := congrArg BaseState.i h1; dsimp [baseRoot] at this; omega
                have hstep_eq : (expandedDFA hk hq).step st1 1 =
                    ((extraRho hk hq sr2.1 sr2.2).1, (extraRho hk hq sr2.1 sr2.2).2,
                     if (extraRho hk hq sr2.1 sr2.2).1 = baseRoot hk ∧ (extraRho hk hq sr2.1 sr2.2).2.val = 0
                     then ⟨0, by omega⟩
                     else ⟨wNext q st1.2.2.val 1, wNext_lt hq st1.2.2.isLt 1⟩) := by
                  dsimp only [expandedDFA]
                  rw [decide_eq_true hcond, ite_eq_left rfl]
                rw [hstep_eq, ite_eq_right hne_r]
                exact Prod.ext rfl (Prod.ext rfl (Fin.ext ht2_zero))
              set d := (4 * k - (extraRho hk hq sr2.1 sr2.2).1.i) * q - (extraRho hk hq sr2.1 sr2.2).2.val
              have hd_le : d ≤ 4 * q := by
                dsimp [d]
                calc _ ≤ (4 * k - (extraRho hk hq sr2.1 sr2.2).1.i) * q := Nat.sub_le _ _
                  _ ≤ 4 * q := Nat.mul_le_mul_right q (by omega)
              have hd_pos : 0 < d := by
                have := Nat.le_mul_of_pos_left q (by have := (extraRho hk hq sr2.1 sr2.2).1.hi; omega :
                  1 ≤ 4 * k - (extraRho hk hq sr2.1 sr2.2).1.i)
                have := (extraRho hk hq sr2.1 sr2.2).2.isLt; dsimp [d]; omega
              have hret := hret_row0 (extraRho hk hq sr2.1 sr2.2).1.i
                (extraRho hk hq sr2.1 sr2.2).1.hi (extraRho hk hq sr2.1 sr2.2).2
              have hmk : (⟨(extraRho hk hq sr2.1 sr2.2).1.i, (extraRho hk hq sr2.1 sr2.2).1.hi, 0,
                  baseTimeout_pos (extraRho hk hq sr2.1 sr2.2).1.hi⟩ : BaseState k) =
                  (extraRho hk hq sr2.1 sr2.2).1 := BaseState.ext rfl hsr2.2.1.symm
              rw [hmk] at hret
              refine ⟨m + 1 + d, by omega, by have := Nat.mul_le_mul_right q (by omega : 6 < 4 * k); omega, ?_⟩
              rw [show m + 1 + d = m + (1 + d) by omega, List.replicate_add, CompleteDFA.run_append,
                show 1 + d = d + 1 by omega, List.replicate_succ, CompleteDFA.run, hst_next, hret]
            · push Not at hmov
              right
              have hst_next : (expandedDFA hk hq).step st1 1 =
                  (sr2.1, sr2.2,
                   if sr2.1 = baseRoot hk ∧ sr2.2.val = 0 then ⟨0, by omega⟩
                   else ⟨wNext q st1.2.2.val 1, wNext_lt hq st1.2.2.isLt 1⟩) := by
                simp [expandedDFA, sr2, hhit, hmov]
              rw [hrun_step, hst_next, ← hsr2_eq]
              refine ⟨rfl, rfl, Or.inl ?_⟩
              dsimp only; split_ifs
              · rfl
              · change wNext q st1.2.2.val 1 = 0
                rw [hhit, wNext_step_one hq (by omega)]; split_ifs <;> omega
          · right
            have hst_next : (expandedDFA hk hq).step st1 1 =
                (sr2.1, sr2.2,
                 if sr2.1 = baseRoot hk ∧ sr2.2.val = 0 then ⟨0, by omega⟩
                 else ⟨wNext q st1.2.2.val 1, wNext_lt hq st1.2.2.isLt 1⟩) := by
              simp [expandedDFA, sr2, hhit]
            rw [hrun_step, hst_next, ← hsr2_eq]
            refine ⟨rfl, rfl, ?_⟩
            dsimp only; split_ifs
            · exact Or.inl rfl
            · rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
              change wNext q st1.2.2.val 1 = 0 ∨ wNext q st1.2.2.val 1 = _
              rcases ht1 with h0 | hrec
              · left; rw [h0, wNext_zero_one q hq]
              · right; rw [hrec]
    by_cases hhit_early : ∃ d, 0 < d ∧ d ≤ 2 * q ∧
        (expandedDFA hk hq).run (s, r, t) (List.replicate d 1) = expandedRoot hk hq
    · obtain ⟨d, h0, hle, hret⟩ := hhit_early
      exact ⟨d, h0, by have := Nat.mul_le_mul_right q (by omega : 2 < 4 * k); omega, hret⟩
    · push Not at hhit_early
      rcases hstep_b (2 * q) s r t le_rfl hhit_early with hwin | ⟨hs1, hr1, ht1⟩
      · obtain ⟨d, hmd, hdlt, hret⟩ := hwin
        exact ⟨d, by omega, hdlt, hret⟩
      · have ht_zero : ((expandedDFA hk hq).run (s, r, t) (List.replicate (2 * q) 1)).2.2.val = 0 := by
          rcases ht1 with h0 | hrec
          · exact h0
          · rw [hrec]; exact wNext_zero_after_b2q hq t.val t.isLt
        rw [phaseDFA_run_replicate] at hs1 hr1
        have hdiv_eq : (r.val + 2 * q) / q = 2 := by
          rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt]
        have hmod_eq : (r.val + 2 * q) % q = r.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have h11_s : (baseDFA hk .simple).run s [1, 1] =
            ⟨(baseH k .simple s.i s.j + 1) % (4 * k), Nat.mod_lt _ (by omega), 0,
             baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ := by
          have h0_val : baseH k .simple (baseH k .simple s.i s.j) 0 =
              (baseH k .simple s.i s.j + 1) % (4 * k) := by
            rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega), Nat.add_zero]
          exact BaseState.ext h0_val rfl
        set i1 := (baseH k .simple s.i s.j + 1) % (4 * k)
        have hi1_lt : i1 < 4 * k := Nat.mod_lt _ (by omega)
        have hst2q : (expandedDFA hk hq).run (s, r, t) (List.replicate (2 * q) 1) =
            (⟨i1, hi1_lt, 0, baseTimeout_pos hi1_lt⟩, r, ⟨0, by omega⟩) := by
          refine Prod.ext ?_ (Prod.ext (Fin.ext (by have := congrArg Fin.val hr1; dsimp at this; rwa [hmod_eq] at this)) (Fin.ext ht_zero))
          dsimp at hs1; rw [hdiv_eq] at hs1
          exact hs1.trans h11_s
        have hhit_qr : baseH k .simple s.i s.j = 0 →
            ∃ d : ℕ, 0 < d ∧ d < 4 * k * q ∧
              (expandedDFA hk hq).run (s, r, t) (List.replicate d 1) = expandedRoot hk hq := fun h0_base => by
          have hd_lt : q - r.val ≤ 2 * q := by omega
          have hd_pos : 0 < q - r.val := by have := r.isLt; omega
          rcases hstep_b (q - r.val) s r t hd_lt (fun d h0 hd => hhit_early d h0 (by omega)) with hwin' | ⟨hs', hr', _⟩
          · obtain ⟨d, hmd, hdlt, hret⟩ := hwin'
            exact ⟨d, by omega, hdlt, hret⟩
          · rw [phaseDFA_run_replicate] at hs' hr'
            have hdiv' : (r.val + (q - r.val)) / q = 1 := by
              rw [Nat.add_sub_of_le (by have := r.isLt; omega), Nat.div_self (by omega)]
            have hmod' : (r.val + (q - r.val)) % q = 0 := by
              rw [Nat.add_sub_of_le (by have := r.isLt; omega), Nat.mod_self]
            have hs'_root : ((expandedDFA hk hq).run (s, r, t) (List.replicate (q - r.val) 1)).1 = baseRoot hk := by
              dsimp at hs'; rw [hdiv'] at hs'; exact hs'.trans (BaseState.ext h0_base rfl)
            have hr'_root : ((expandedDFA hk hq).run (s, r, t) (List.replicate (q - r.val) 1)).2.1.val = 0 := by
              have h := congrArg Fin.val hr'; dsimp at h; rwa [hmod'] at h
            have ht'_root : ((expandedDFA hk hq).run (s, r, t) (List.replicate (q - r.val) 1)).2.2.val = 0 := by
              rw [show q - r.val = (q - r.val - 1) + 1 by omega, List.replicate_succ', CompleteDFA.run_append] at hs'_root hr'_root ⊢
              change ((expandedDFA hk hq).step _ 1).1 = baseRoot hk at hs'_root
              change ((expandedDFA hk hq).step _ 1).2.1.val = 0 at hr'_root
              change ((expandedDFA hk hq).step _ 1).2.2.val = 0
              dsimp only [expandedDFA] at hs'_root hr'_root ⊢
              rw [ite_eq_left ⟨hs'_root, hr'_root⟩]
            exact absurd (Prod.ext hs'_root (Prod.ext (Fin.ext hr'_root) (Fin.ext ht'_root)))
              (hhit_early (q - r.val) hd_pos hd_lt)
        by_cases hi1_0 : i1 = 0
        · have hr_pos : 0 < r.val := by
            by_contra hr0; push Not at hr0
            have hreq : r.val = 0 := by omega
            have heq_root : (expandedDFA hk hq).run (s, r, t) (List.replicate (2 * q) 1) = expandedRoot hk hq := by
              rw [hst2q]; exact Prod.ext (BaseState.ext hi1_0 rfl) (Prod.ext (Fin.ext hreq) rfl)
            exact hhit_early (2 * q) (by omega) le_rfl heq_root
          have hd_lt : 2 * q - r.val ≤ 2 * q := by omega
          have hd_pos : 0 < 2 * q - r.val := by have := r.isLt; omega
          rcases hstep_b (2 * q - r.val) s r t hd_lt (fun d h0 hd => hhit_early d h0 (by omega)) with hwin' | ⟨hs', hr', _⟩
          · obtain ⟨d, hmd, hdlt, hret⟩ := hwin'
            exact ⟨d, by omega, hdlt, hret⟩
          · rw [phaseDFA_run_replicate] at hs' hr'
            have hdiv' : (r.val + (2 * q - r.val)) / q = 2 := by
              rw [Nat.add_sub_of_le (by have := r.isLt; omega), Nat.mul_div_cancel _ (by omega)]
            have hmod' : (r.val + (2 * q - r.val)) % q = 0 := by
              rw [Nat.add_sub_of_le (by have := r.isLt; omega), Nat.mul_mod_left]
            have hs'_root : ((expandedDFA hk hq).run (s, r, t) (List.replicate (2 * q - r.val) 1)).1 = baseRoot hk := by
              dsimp at hs'; rw [hdiv'] at hs'; exact hs'.trans (h11_s.trans (BaseState.ext hi1_0 rfl))
            have hr'_root : ((expandedDFA hk hq).run (s, r, t) (List.replicate (2 * q - r.val) 1)).2.1.val = 0 := by
              have h := congrArg Fin.val hr'; dsimp at h; rwa [hmod'] at h
            have ht'_root : ((expandedDFA hk hq).run (s, r, t) (List.replicate (2 * q - r.val) 1)).2.2.val = 0 := by
              rw [show 2 * q - r.val = (2 * q - r.val - 1) + 1 by omega, List.replicate_succ', CompleteDFA.run_append] at hs'_root hr'_root ⊢
              change ((expandedDFA hk hq).step _ 1).1 = baseRoot hk at hs'_root
              change ((expandedDFA hk hq).step _ 1).2.1.val = 0 at hr'_root
              change ((expandedDFA hk hq).step _ 1).2.2.val = 0
              dsimp only [expandedDFA] at hs'_root hr'_root ⊢
              rw [ite_eq_left ⟨hs'_root, hr'_root⟩]
            exact absurd (Prod.ext hs'_root (Prod.ext (Fin.ext hr'_root) (Fin.ext ht'_root)))
              (hhit_early (2 * q - r.val) hd_pos hd_lt)
        · by_cases hi1_ge3 : 3 ≤ i1
          · set d := (4 * k - i1) * q - r.val
            have hd_pos : 0 < d := by
              have := Nat.le_mul_of_pos_left q (by omega : 1 ≤ 4 * k - i1)
              have := r.isLt; dsimp [d]; omega
            refine ⟨2 * q + d, by omega, ?_, ?_⟩
            · dsimp [d]
              have h1 : (4 * k - i1) * q ≤ (4 * k - 3) * q := Nat.mul_le_mul_right q (by omega)
              have h2 : 2 * q + (4 * k - 3) * q = (4 * k - 1) * q := by
                rw [← Nat.add_mul, show 2 + (4 * k - 3) = 4 * k - 1 by omega]
              have h3 : (4 * k - 1) * q < 4 * k * q :=
                Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              omega
            · rw [List.replicate_add, CompleteDFA.run_append, hst2q, hret_row0 i1 hi1_lt r]
          · by_cases hjp : s.j > 0
            · rcases hb_step_jpos s hjp with h0 | h2
              · exact hhit_qr h0
              · exfalso; dsimp [i1] at hi1_0 hi1_ge3
                by_cases hlast : baseH k .simple s.i s.j + 1 = 4 * k
                · rw [hlast, Nat.mod_self] at hi1_0; exact hi1_0 rfl
                · have := baseH_lt hk .simple s.i s.j
                  rw [Nat.mod_eq_of_lt (by omega)] at hi1_ge3; omega
            · have hj0 : s.j = 0 := by omega
              have h0_val : baseH k .simple s.i 0 = (s.i + 1) % (4 * k) := by
                rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega), Nat.add_zero]
              have hi1_eq : i1 = (s.i + 2) % (4 * k) := by
                dsimp [i1]; rw [hj0, h0_val, Nat.mod_add_mod, Nat.add_assoc]
              by_cases hi0 : s.i = 0
              · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : 2 < 4 * k)] at hi1_eq
                have hr_ne0 : r.val ≠ 0 := hwf0 hj0 hi0
                set d := (4 * k - i1) * q - r.val
                have hd_pos : 0 < d := by
                  have := Nat.le_mul_of_pos_left q (by omega : 1 ≤ 4 * k - i1)
                  have := r.isLt; dsimp [d]; omega
                refine ⟨2 * q + d, by omega, ?_, ?_⟩
                · dsimp [d]
                  have h1 : (4 * k - i1) * q ≤ (4 * k - 2) * q := Nat.mul_le_mul_right q (by omega)
                  have heq_mul : 2 * q + (4 * k - 2) * q = 4 * k * q := by
                    rw [← Nat.add_mul, show 2 + (4 * k - 2) = 4 * k by omega]
                  omega
                · rw [List.replicate_add, CompleteDFA.run_append, hst2q, hret_row0 i1 hi1_lt r]
              · by_cases hwrap : 4 * k ≤ s.i + 2
                · have : s.i + 2 = 4 * k ∨ s.i + 2 = 4 * k + 1 := by have := s.hi; omega
                  rcases this with hw0 | hw1
                  · rw [hw0, Nat.mod_self] at hi1_eq; exact absurd hi1_eq hi1_0
                  · have : baseH k .simple s.i s.j = 0 := by
                      rw [hj0, h0_val, show s.i + 1 = 4 * k by omega, Nat.mod_self]
                    exact hhit_qr this
                · rw [Nat.mod_eq_of_lt (by omega)] at hi1_eq; omega
  exact hmain st.1 st.2.1 st.2.2 (fun hj0 hi0 => hwf (BaseState.ext hi0 hj0))

/-- **§13 helper (`a` return time)**: if `M.step st 1 = M.root`, then the first return time `t > 0`
from `st` on `0` (`a`) satisfies `t % q = 1 % q` (and hence `Odd t` when `2 ∣ q`). -/
theorem expandedDFA_a_ret_odd {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (st : ExpandedState k q) (h1 : (expandedDFA hk hq).step st 1 = expandedRoot hk hq)
    (t : ℕ) (ht0 : 0 < t)
    (hret : (expandedDFA hk hq).run st (List.replicate t 0) = expandedRoot hk hq)
    (_hfirst : ∀ j : ℕ, 0 < j → j < t →
      (expandedDFA hk hq).run st (List.replicate j 0) ≠ expandedRoot hk hq) :
    t % q = 1 % q := by
  have hsr1 : phaseStep hk hq (st.1, st.2.1) 1 = (baseRoot hk, ⟨0, by omega⟩) := by
    have h1' : (let sr₁ := phaseStep hk hq (st.1, st.2.1) 1
        let sr₂ := if decide (st.2.2.val = 11 * q - 1 ∧ (1 : Fin 2) = 1) then extraRho hk hq sr₁.1 sr₁.2 else sr₁
        sr₂) = (baseRoot hk, ⟨0, by omega⟩) := by
      have hs := congrArg Prod.fst h1
      have hr := congrArg (fun x : ExpandedState k q => x.2.1) h1
      exact Prod.ext hs hr
    dsimp only at h1'
    split_ifs at h1' with hhit
    · unfold extraRho at h1'
      split_ifs at h1' with ha hb hc
      · have := congrArg (fun p : BaseState k × Fin q => p.1.i) h1'; dsimp [baseRoot] at this; omega
      · have := congrArg (fun p : BaseState k × Fin q => p.1.i) h1'; dsimp [baseRoot] at this; omega
      · have := congrArg (fun p : BaseState k × Fin q => p.1.i) h1'; dsimp [baseRoot] at this; omega
      · exact h1'
    · exact h1'
  have hr_eq : st.2.1.val = q - 1 := by
    have hr1 : (phaseStep hk hq (st.1, st.2.1) 1).2.val = 0 := congrArg (fun p => p.2.val) hsr1
    dsimp [phaseStep] at hr1
    split_ifs at hr1 with hlt
    · omega
  have ha_run : ∀ (m : ℕ) (st0 : ExpandedState k q),
      ((expandedDFA hk hq).run st0 (List.replicate m 0)).2.1.val = (st0.2.1.val + m) % q := fun m => by
    induction m with
    | zero => intro st0; simp [CompleteDFA.run, Nat.mod_eq_of_lt st0.2.1.isLt]
    | succ m ih =>
      intro st0
      rw [List.replicate_succ, CompleteDFA.run]
      have hstep_r : ((expandedDFA hk hq).step st0 0).2.1.val = (st0.2.1.val + 1) % q := by
        have hno : ¬ (st0.2.2.val = 11 * q - 1 ∧ (0 : Fin 2) = 1) := by simp
        simp only [expandedDFA, decide_eq_false hno, Bool.false_eq_true, ↓reduceIte, phaseStep]
        by_cases hlt : st0.2.1.val + 1 < q
        · simp only [hlt, ↓reduceDIte]
          exact (Nat.mod_eq_of_lt hlt).symm
        · have hqeq : st0.2.1.val + 1 = q := by have := st0.2.1.isLt; omega
          rw [dite_eq_right hlt]
          change (0 : ℕ) = (st0.2.1.val + 1) % q
          rw [hqeq, Nat.mod_self]
      rw [ih ((expandedDFA hk hq).step st0 0), hstep_r, Nat.mod_add_mod,
        show st0.2.1.val + 1 + m = st0.2.1.val + (m + 1) by omega]
  have hret_r := ha_run t st
  rw [hret] at hret_r
  dsimp [expandedRoot] at hret_r
  rw [hr_eq] at hret_r
  have hmod_eq : (t - 1) % q = 0 := by
    have : q - 1 + t = q + (t - 1) := by omega
    rw [this, Nat.add_mod_left] at hret_r
    exact hret_r.symm
  rw [show t = (t - 1) + 1 by omega, Nat.add_mod, hmod_eq, zero_add, Nat.mod_mod]

theorem expandedDFA_a_ret_odd_of_even {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (heven : 2 ∣ q)
    (st : ExpandedState k q) (h1 : (expandedDFA hk hq).step st 1 = expandedRoot hk hq)
    (t : ℕ) (ht0 : 0 < t)
    (hret : (expandedDFA hk hq).run st (List.replicate t 0) = expandedRoot hk hq)
    (hfirst : ∀ j : ℕ, 0 < j → j < t →
      (expandedDFA hk hq).run st (List.replicate j 0) ≠ expandedRoot hk hq) :
    Odd t := by
  have hm := expandedDFA_a_ret_odd hk hq st h1 t ht0 hret hfirst
  have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1q] at hm
  obtain ⟨c, hc⟩ := heven
  have hdiv := Nat.div_add_mod t q
  rw [hm] at hdiv
  exact ⟨c * (t / q), by calc
    t = q * (t / q) + 1 := hdiv.symm
    _ = 2 * (c * (t / q)) + 1 := by rw [hc]; ring⟩

/-! ### Part 4: Minimal image `expandedE`, evenness, and Suschkewitch group (§12.2–12.3) -/

/-- The word fed to `baseDFA hk .simple` when `phaseDFA hk hq` starts at phase `r` and reads `w`
(letters are emitted whenever the phase wraps from `q - 1` to `0`). -/
def sampleWord (q : ℕ) : ℕ → List (Fin 2) → List (Fin 2)
  | _, [] => []
  | r, c :: rest =>
    if r + 1 < q then sampleWord q (r + 1) rest
    else c :: sampleWord q 0 rest

@[simp]
theorem sampleWord_nil (q r : ℕ) : sampleWord q r [] = [] := rfl

theorem sampleWord_append {q r : ℕ} (hr : r < q) (u v : List (Fin 2)) :
    sampleWord q r (u ++ v) = sampleWord q r u ++ sampleWord q ((r + u.length) % q) v := by
  induction u generalizing r with
  | nil => simp [sampleWord, Nat.mod_eq_of_lt hr]
  | cons c u ih =>
    simp only [List.cons_append, sampleWord, List.length_cons]
    split_ifs with h
    · rw [ih h]; congr 2; congr 1; omega
    · have hreq : r + 1 = q := by omega
      rw [ih (by omega : 0 < q), List.cons_append]; congr 2
      rw [show r + (u.length + 1) = q + u.length by omega, Nat.add_mod_left, zero_add]

theorem sampleWord_replicate {q r : ℕ} (hr : r < q) (c : Fin 2) (m : ℕ) :
    sampleWord q r (List.replicate m c) = List.replicate ((r + m) / q) c := by
  induction m generalizing r with
  | zero => simp [Nat.div_eq_of_lt hr]
  | succ m ih =>
    rw [List.replicate_succ, sampleWord]
    split_ifs with h
    · rw [ih h]; congr 1; congr 1; omega
    · have hreq : r + 1 = q := by omega
      rw [ih (by omega : 0 < q), show r + (m + 1) = q + m by omega,
        Nat.add_div_left m (by omega), zero_add, List.replicate_succ]

theorem sampleWord_repWord {q r : ℕ} (hq : 0 < q) (hr : r < q) (u : List (Fin 2)) :
    sampleWord q r (repWord q u) = u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [repWord_cons, sampleWord_append hr, sampleWord_replicate hr, List.length_replicate]
    have hdiv : (r + q) / q = 1 := by
      rw [show r + q = q + r by omega, Nat.add_div_left r hq, Nat.div_eq_of_lt hr]
    have hmod : (r + q) % q = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [hdiv, hmod, ih]; rfl

theorem sampleWord_ends_in_one_of_b2q {q r : ℕ} (hq : 2 ≤ q) (hr : r < q) (u : List (Fin 2)) :
    ∃ v : List (Fin 2), sampleWord q r (u ++ List.replicate (2 * q) 1) = v ++ [1] := by
  rw [sampleWord_append hr, sampleWord_replicate (Nat.mod_lt _ (by omega))]
  have hge : 2 ≤ ((r + u.length) % q + 2 * q) / q := by
    rw [show (r + u.length) % q + 2 * q = 2 * q + (r + u.length) % q by omega,
      show 2 * q = q * 2 by ring, Nat.mul_add_div (by omega)]; exact Nat.le_add_right 2 _
  refine ⟨sampleWord q r u ++ List.replicate (((r + u.length) % q + 2 * q) / q - 1) 1, ?_⟩
  rw [List.append_assoc, ← List.replicate_succ', show ((r + u.length) % q + 2 * q) / q - 1 + 1 =
    ((r + u.length) % q + 2 * q) / q by omega]

theorem sampleWord_mulW {q r : ℕ} (hq : 2 ≤ q) (hr : r < q) :
    sampleWord q r (mulW q) = [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] :=
  sampleWord_repWord (by omega) hr _

theorem sampleWord_mulL {q r : ℕ} (hq : 2 ≤ q) (hr : r < q) :
    sampleWord q r (mulL q) = [1, 0, 0, 0, 0, 0, 1, 1] :=
  sampleWord_repWord (by omega) hr _

theorem phaseDFA_run_eq_sampleWord {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (s : BaseState k) (r : Fin q) (w : List (Fin 2)) :
    (phaseDFA hk hq).run (s, r) w =
      ((baseDFA hk .simple).run s (sampleWord q r.val w),
       ⟨(r.val + w.length) % q, Nat.mod_lt _ (by omega)⟩) := by
  induction w generalizing s r with
  | nil => simp [CompleteDFA.run, sampleWord, Nat.mod_eq_of_lt r.isLt]
  | cons c w ih =>
    simp only [CompleteDFA.run, sampleWord, List.length_cons]
    change (phaseDFA hk hq).run (phaseStep hk hq (s, r) c) w = _
    dsimp only [phaseStep]
    by_cases h : r.val + 1 < q
    · rw [dite_eq_left h, ite_eq_left h, ih s ⟨r.val + 1, h⟩]
      refine Prod.ext (by dsimp) (Fin.ext (by dsimp; congr 1; omega))
    · have hreq : r.val + 1 = q := by have := r.isLt; omega
      rw [dite_eq_right h, ite_eq_right h, ih ((baseDFA hk .simple).step s c) ⟨0, by omega⟩]
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp; rw [show r.val + (w.length + 1) = q + w.length by omega, Nat.add_mod_left, zero_add]

/-! ### Base-automaton pair helpers for `baseDFA hk .simple` -/

/-- State `⟨basePairVal k p t, _, 0, _⟩` in `baseDFA hk .simple`. -/
def basePairState (k : ℕ) (_hk : 3 ≤ k) (p : Fin 4) (t : Fin (2 * k)) : BaseState k :=
  ⟨basePairVal k p t, basePairVal_lt p t, 0, baseTimeout_pos (basePairVal_lt p t)⟩

theorem basePairState_injective {k : ℕ} (hk : 3 ≤ k) (p : Fin 4) :
    Function.Injective (basePairState k hk p) := fun _ _ h =>
  basePairVal_injective p (congrArg BaseState.i h)

/-- Bijection `bEquiv` realizing `+1 mod 4k` from pair `0` (`A ∪ D`) to pair `1` (`B ∪ A`). -/
def bEquiv (k : ℕ) (hk : 3 ≤ k) : Perm (Fin (2 * k)) :=
  blockSamePerm 1 (shiftPerm k 1 (by omega))

theorem basePairVal_add_one {k : ℕ} (hk : 3 ≤ k) (t : Fin (2 * k)) :
    (basePairVal k 0 t + 1) % (4 * k) = basePairVal k 1 (bEquiv k hk t) := by
  by_cases ht : t.val < k
  · have hv := blockSamePerm_apply_lt (1 : Perm (Fin k)) (shiftPerm k 1 (by omega)) ht
    have hvlt : (bEquiv k hk t).val < k := by rw [bEquiv, hv]; exact ht
    unfold basePairVal; dsimp only; rw [ite_eq_left ht, ite_eq_left hvlt]
    have hval : (bEquiv k hk t).val = t.val := by rw [bEquiv, hv]; rfl
    rw [hval, Nat.mod_eq_of_lt (by omega)]; simp
  · have hv := blockSamePerm_apply_ge (1 : Perm (Fin k)) (shiftPerm k 1 (by omega)) (by omega : k ≤ t.val)
    have hvge : ¬ (bEquiv k hk t).val < k := by rw [bEquiv, hv]; omega
    unfold basePairVal; dsimp only; rw [ite_eq_right ht, ite_eq_right hvge]
    have hval : (bEquiv k hk t).val = k + (t.val - k + 1) % k := by rw [bEquiv, hv]; rfl
    rw [hval, show k + (t.val - k + 1) % k - k = (t.val - k + 1) % k by omega]
    have hdiv := Nat.div_add_mod (t.val - k + 1) k
    have hc0 : ((0 : Fin 4).val + 3) % 4 = 3 := rfl
    have hc1 : ((1 : Fin 4).val + 3) % 4 = 0 := rfl
    rw [hc0, hc1, Nat.add_zero]
    rw [show 4 * (t.val - k) + 3 + 1 =
      4 * k * ((t.val - k + 1) / k) + 4 * ((t.val - k + 1) % k) by linarith,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val - k + 1) (by omega : 0 < k); omega)]
    exact (Nat.add_zero _).symm

theorem baseH_simple_seven_to_pair0 {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (p : Fin 4) :
    ∃ σ : Perm (Fin (2 * k)), Perm.sign σ = 1 ∧
      ∀ t : Fin (2 * k), baseH k .simple (basePairVal k p t) 7 = basePairVal k 0 (σ t) := by
  obtain ⟨p', σ, hσ, hact⟩ := baseH_pair_even_simple hk hodd p 7
  have hp'0 : p' = 0 := by
    have hvals : ∀ t : Fin (2 * k),
        (basePairVal k p t % 4 = 0 ∨ basePairVal k p t % 4 = 2 → basePairVal k p' (σ t) % 4 = 0) ∧
        (basePairVal k p t % 4 = 1 ∨ basePairVal k p t % 4 = 3 → basePairVal k p' (σ t) % 4 = 3) := fun t => by
      have ht := hact t
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0] at ht
      simp only [show ¬ (7 ≤ 3) by omega, show ¬ (9 ≤ 7 ∧ 7 ≤ 11) by omega,
        show ¬ (14 ≤ 7) by omega, ite_false] at ht
      rw [← ht]; unfold baseTableRaw
      constructor <;> intro hc <;> (rcases hc with h | h <;> simp [h])
    have hp0 := hvals ⟨0, by omega⟩
    have hpk := hvals ⟨k, by omega⟩
    have hc0 : basePairVal k p ⟨0, by omega⟩ % 4 = p.val := by
      unfold basePairVal; dsimp only; rw [ite_eq_left (by omega : (0 : ℕ) < k)]; have := p.isLt; omega
    have hck : basePairVal k p ⟨k, by omega⟩ % 4 = (p.val + 3) % 4 := by
      unfold basePairVal; dsimp only; rw [ite_eq_right (by omega : ¬ (k : ℕ) < k)]; have := p.isLt; omega
    have hboth : (∃ t, basePairVal k p' t % 4 = 0) ∧ (∃ t, basePairVal k p' t % 4 = 3) := by
      fin_cases p
      · exact ⟨⟨σ ⟨0, by omega⟩, hp0.1 (Or.inl hc0)⟩, ⟨σ ⟨k, by omega⟩, hpk.2 (Or.inr hck)⟩⟩
      · exact ⟨⟨σ ⟨k, by omega⟩, hpk.1 (Or.inl hck)⟩, ⟨σ ⟨0, by omega⟩, hp0.2 (Or.inl hc0)⟩⟩
      · exact ⟨⟨σ ⟨0, by omega⟩, hp0.1 (Or.inr hc0)⟩, ⟨σ ⟨k, by omega⟩, hpk.2 (Or.inl hck)⟩⟩
      · exact ⟨⟨σ ⟨k, by omega⟩, hpk.1 (Or.inr hck)⟩, ⟨σ ⟨0, by omega⟩, hp0.2 (Or.inr hc0)⟩⟩
    obtain ⟨⟨t0, ht0⟩, ⟨t3, ht3⟩⟩ := hboth
    have hmod_pair : ∀ t : Fin (2 * k),
        basePairVal k p' t % 4 = p'.val ∨ basePairVal k p' t % 4 = (p'.val + 3) % 4 := fun t => by
      unfold basePairVal; dsimp only; split_ifs <;> have := p'.isLt <;> omega
    have h1 := hmod_pair t0; rw [ht0] at h1
    have h2 := hmod_pair t3; rw [ht3] at h2
    exact Fin.ext (by have := p'.isLt; omega)
  rw [hp'0] at hact
  exact ⟨σ, hσ, hact⟩

/-- In `baseDFA hk .simple`, any word that is `[]` or ends in `1` maps each pair `p` to some
pair `p'` via an **even** permutation. -/
theorem baseDFA_run_pair_even {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (u : List (Fin 2)) (hu : u = [] ∨ ∃ u', u = u' ++ [1]) (p : Fin 4) :
    ∃ (p' : Fin 4) (σ : Perm (Fin (2 * k))), Perm.sign σ = 1 ∧
      ∀ t : Fin (2 * k), (baseDFA hk .simple).run (basePairState k hk p t) u = basePairState k hk p' (σ t) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u p with
  | ind n ih =>
    rcases hu with rfl | ⟨u', rfl⟩
    · exact ⟨p, 1, map_one _, fun _ => rfl⟩
    · have hsplit : ∀ w : List (Fin 2), ∃ j : ℕ, ∃ rest : List (Fin 2),
          w ++ [1] = List.replicate j 0 ++ [1] ++ rest ∧ (rest = [] ∨ ∃ r', rest = r' ++ [1]) := by
        intro w
        induction w with
        | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
        | cons c w ihw =>
          match c with
          | ⟨0, _⟩ =>
            obtain ⟨j, rest, heq, hrest⟩ := ihw
            exact ⟨j + 1, rest, by rw [List.cons_append, heq, List.replicate_succ]; simp [List.append_assoc], hrest⟩
          | ⟨1, _⟩ =>
            exact ⟨0, w ++ [1], rfl, Or.inr ⟨w, rfl⟩⟩
      obtain ⟨j, rest, heq, hrest⟩ := hsplit u'
      obtain ⟨p1, σ1, hs1, hact1⟩ := baseH_pair_even_simple hk hodd p j
      have hlen_lt : rest.length < n := by
        have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen hn
        omega
      obtain ⟨p2, σ2, hs2, hact2⟩ := ih rest.length hlen_lt rest hrest p1 rfl
      refine ⟨p2, σ2 * σ1, by rw [map_mul, hs2, hs1, mul_one], fun t => ?_⟩
      rw [heq, CompleteDFA.run_append]
      dsimp only [basePairState]
      rw [baseDFA_run_a_b hk .simple (basePairVal k p t) j (basePairVal_lt p t)]
      have hmid : (⟨baseH k .simple (basePairVal k p t) j, baseH_lt hk .simple _ j, 0,
          baseTimeout_pos (baseH_lt hk .simple _ j)⟩ : BaseState k) = basePairState k hk p1 (σ1 t) :=
        BaseState.ext (hact1 t) rfl
      rw [hmid, hact2 (σ1 t)]; rfl

/-- Reading `[0,0,0,0,0,0,0,1,1]` from ANY pair `p` maps bijectively onto pair `1` (`E`) via an
even permutation! -/
theorem baseDFA_run_a7b2_to_E {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (p : Fin 4) :
    ∃ σ : Perm (Fin (2 * k)), Perm.sign σ = 1 ∧
      ∀ t : Fin (2 * k),
        (baseDFA hk .simple).run (basePairState k hk p t) [0, 0, 0, 0, 0, 0, 0, 1, 1] =
          basePairState k hk 1 (σ t) := by
  obtain ⟨σ7, hs7, hact7⟩ := baseH_simple_seven_to_pair0 hk hodd p
  refine ⟨bEquiv k hk * σ7, ?_, fun t => ?_⟩
  · rw [map_mul, hs7, mul_one]
    dsimp [bEquiv]
    rw [sign_blockSamePerm, map_one, one_mul, sign_shiftPerm hodd]
  · rw [show ([0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) = (List.replicate 7 0 ++ [1]) ++ [1] from rfl,
      CompleteDFA.run_append]
    change (baseDFA hk .simple).step
      ((baseDFA hk .simple).run (basePairState k hk p t) (List.replicate 7 0 ++ [1])) 1 = _
    dsimp only [basePairState]
    rw [baseDFA_run_a_b hk .simple (basePairVal k p t) 7 (basePairVal_lt p t)]
    refine BaseState.ext ?_ rfl
    change baseH k .simple (baseH k .simple (basePairVal k p t) 7) 0 =
      basePairVal k 1 (bEquiv k hk (σ7 t))
    rw [hact7 t, baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega), Nat.add_zero]
    exact basePairVal_add_one hk (σ7 t)

/-- If `u` maps `basePairState k hk 1` *injectively* into
`basePairSet hk 1`, then `u = []` or `u` ends in `1`. -/
theorem word_bijecting_E_ends_in_b {k : ℕ} (hk : 3 ≤ k) (u : List (Fin 2))
    (hstab : ∀ t : Fin (2 * k), (baseDFA hk .simple).run (basePairState k hk 1 t) u ∈ basePairSet hk 1)
    (hinj : Function.Injective (fun t : Fin (2 * k) => (baseDFA hk .simple).run (basePairState k hk 1 t) u)) :
    u = [] ∨ ∃ u', u = u' ++ [1] := by
  by_cases hnil : u = []
  · exact Or.inl hnil
  · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hnil) with ⟨c, r, hr⟩
    have hu : u = r.reverse ++ [c] := by
      have := congrArg List.reverse hr; simpa using this
    match c with
    | ⟨1, _⟩ => exact Or.inr ⟨r.reverse, hu⟩
    | ⟨0, _⟩ =>
      exfalso
      have hroot : ∀ t : Fin (2 * k),
          (baseDFA hk .simple).run (basePairState k hk 1 t) u = baseRoot hk := fun t => by
        obtain ⟨t', ht'⟩ := Finset.mem_image.mp (hstab t)
        have hj0 : ((baseDFA hk .simple).run (basePairState k hk 1 t) u).j = 0 := by rw [← ht'.2]
        rw [hu, CompleteDFA.run_append] at hj0 ⊢
        have hstep0 : ∀ s : BaseState k, ((baseDFA hk .simple).step s 0).j = 0 →
            (baseDFA hk .simple).step s 0 = baseRoot hk := fun s hj => by
          dsimp only [baseDFA] at hj ⊢
          rw [ite_eq_left rfl] at hj ⊢
          by_cases h : s.j + 1 < baseTimeout k s.i <;> simp [h] at hj ⊢
        exact hstep0 _ hj0
      have h01 : (⟨0, by omega⟩ : Fin (2 * k)) = ⟨1, by omega⟩ :=
        hinj ((hroot ⟨0, by omega⟩).trans (hroot ⟨1, by omega⟩).symm)
      have := congrArg Fin.val h01; dsimp at this; omega

/-! ### The minimal image `expandedE` of cardinality `2kq` -/

/-- The minimal image `expandedE = E × Fin q × {0}` (where `E = B ∪ A = basePairSet hk 1`). -/
def expandedE {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) : Finset (ExpandedState k q) :=
  Finset.univ.image fun p : Fin (2 * k) × Fin q => (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩)

/-- Canonical bijection `Fin (2 * k) × Fin q ≃ expandedE hk hq`. -/
noncomputable def expandedEEquiv {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    Fin (2 * k) × Fin q ≃ {st : ExpandedState k q // st ∈ expandedE hk hq} :=
  Equiv.ofBijective
    (fun p => ⟨(basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩),
      Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun a b hab => by
      have h1 := congrArg (fun x => x.1.1) hab
      have h2 := congrArg (fun x => x.1.2.1) hab
      exact Prod.ext (basePairState_injective hk 1 h1) h2,
     fun ⟨st, hst⟩ => by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hst
      exact ⟨p, Subtype.ext hp⟩⟩

theorem expandedEEquiv_val {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (p : Fin (2 * k) × Fin q) :
    (expandedEEquiv hk hq p).1 = (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) := rfl

theorem expandedE_card {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    (expandedE hk hq).card = 2 * k * q := by
  have := Fintype.card_congr (expandedEEquiv hk hq)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at this
  exact this.symm

theorem mem_expandedE_iff {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (st : ExpandedState k q) :
    st ∈ expandedE hk hq ↔ st.1 ∈ basePairSet hk 1 ∧ st.2.2.val = 0 := by
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    rw [← hp]
    exact ⟨Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩, rfl⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨t, _, ht'⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨(t, st.2.1), Finset.mem_univ _, ?_⟩
    exact Prod.ext ht' (Prod.ext rfl (Fin.ext ht.symm))

/-! ### Permutation combinators on `Fin (2 * k) × Fin q` and their signs -/

/-- Phase shift `(t, r) ↦ (t, (r + s) % q)` on `Fin (2 * k) × Fin q`. -/
def phaseShiftPerm (k q : ℕ) (hq : 0 < q) (s : ℕ) : Perm (Fin (2 * k) × Fin q) where
  toFun p := (p.1, ⟨(p.2.val + s) % q, Nat.mod_lt _ hq⟩)
  invFun p := (p.1, ⟨(p.2.val + (q - s % q)) % q, Nat.mod_lt _ hq⟩)
  left_inv p := by
    refine Prod.ext rfl (Fin.ext ?_)
    dsimp; rw [Nat.mod_add_mod, show p.2.val + s + (q - s % q) = p.2.val + q * (s / q + 1) by
      have h1 := Nat.div_add_mod s q; have h2 := Nat.mod_lt s hq; rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
  right_inv p := by
    refine Prod.ext rfl (Fin.ext ?_)
    dsimp; rw [Nat.mod_add_mod, show p.2.val + (q - s % q) + s = p.2.val + q * (s / q + 1) by
      have h1 := Nat.div_add_mod s q; have h2 := Nat.mod_lt s hq; rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

theorem phaseShiftPerm_mul {k q : ℕ} (hq : 0 < q) (s₁ s₂ : ℕ) :
    phaseShiftPerm k q hq s₁ * phaseShiftPerm k q hq s₂ = phaseShiftPerm k q hq (s₁ + s₂) := by
  ext p
  · rfl
  · change (p.2.val + s₂) % q + s₁ ≡ p.2.val + (s₁ + s₂) [MOD q]
    exact (Nat.mod_add_mod ..).trans (by congr 1; omega)

theorem phaseShiftPerm_pow {k q : ℕ} (hq : 0 < q) (s : ℕ) :
    (phaseShiftPerm k q hq 1) ^ s = phaseShiftPerm k q hq s := by
  induction s with
  | zero =>
    ext p
    · rfl
    · change p.2.val = (p.2.val + 0) % q; simp [Nat.mod_eq_of_lt p.2.isLt]
  | succ s ih =>
    rw [pow_succ', ih, phaseShiftPerm_mul hq 1 s]; congr 1; omega

/-- Swap phase `r₁` and phase `r₂` across all `2 * k` coordinates (product of `2 * k` swaps, even!). -/
def phaseSwapPerm (k q : ℕ) (r₁ r₂ : Fin q) : Perm (Fin (2 * k) × Fin q) :=
  (Equiv.refl (Fin (2 * k))).prodCongr (Equiv.swap r₁ r₂)

theorem sign_phaseSwapPerm (k q : ℕ) (r₁ r₂ : Fin q) :
    Perm.sign (phaseSwapPerm k q r₁ r₂) = 1 := by
  by_cases h : r₁ = r₂
  · subst h; have : phaseSwapPerm k q r₁ r₁ = 1 := by ext p <;> simp [phaseSwapPerm]
    rw [this, map_one]
  · let sw (t : Fin (2 * k)) : Perm (Fin (2 * k) × Fin q) := Equiv.swap (t, r₁) (t, r₂)
    have hprod : ∀ (L : List (Fin (2 * k))), L.Nodup →
        Perm.sign (L.map sw).prod = (-1 : ℤˣ) ^ L.length := by
      intro L hnd
      induction L with
      | nil => simp
      | cons t L ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ']
        rw [ih hnd.of_cons, Perm.sign_swap (fun he => h (congrArg Prod.snd he))]
    have hact : ∀ (L : List (Fin (2 * k))), L.Nodup → ∀ p : Fin (2 * k) × Fin q,
        (L.map sw).prod p = if p.1 ∈ L then (p.1, Equiv.swap r₁ r₂ p.2) else p := by
      intro L hnd
      induction L with
      | nil => intro p; simp
      | cons t L ih =>
        intro p
        simp only [List.map_cons, List.prod_cons, Perm.mul_apply, List.mem_cons]
        rw [ih hnd.of_cons p]
        by_cases hpL : p.1 ∈ L
        · have hne : p.1 ≠ t := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hpL)
          rw [ite_eq_left hpL, ite_eq_left (Or.inr hpL)]
          exact Equiv.swap_apply_of_ne_of_ne (fun he => hne (congrArg Prod.fst he))
            (fun he => hne (congrArg Prod.fst he))
        · rw [ite_eq_right hpL]
          by_cases hpt : p.1 = t
          · rw [ite_eq_left (Or.inl hpt)]
            by_cases hr1 : p.2 = r₁
            · have : p = (t, r₁) := Prod.ext hpt hr1
              rw [this, Equiv.swap_apply_left, Equiv.swap_apply_left]
            · by_cases hr2 : p.2 = r₂
              · have : p = (t, r₂) := Prod.ext hpt hr2
                rw [this, Equiv.swap_apply_right, Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne (fun he => hr1 (congrArg Prod.snd he))
                  (fun he => hr2 (congrArg Prod.snd he)), Equiv.swap_apply_of_ne_of_ne hr1 hr2]
          · rw [ite_eq_right (by tauto)]
            exact Equiv.swap_apply_of_ne_of_ne (fun he => hpt (congrArg Prod.fst he))
              (fun he => hpt (congrArg Prod.fst he))
    have heq : phaseSwapPerm k q r₁ r₂ = ((List.finRange (2 * k)).map sw).prod := by
      ext p
      · rw [hact _ (List.nodup_finRange _)]; simp [phaseSwapPerm, List.mem_finRange]
      · rw [hact _ (List.nodup_finRange _)]; simp [phaseSwapPerm, List.mem_finRange]
    rw [heq, hprod _ (List.nodup_finRange _), List.length_finRange, pow_mul]
    simp

theorem sign_phaseShiftPerm {k q : ℕ} (hq : 0 < q) (s : ℕ) :
    Perm.sign (phaseShiftPerm k q hq s) = 1 := by
  rw [← phaseShiftPerm_pow hq s, map_pow]
  suffices h1 : Perm.sign (phaseShiftPerm k q hq 1) = 1 by rw [h1, one_pow]
  have hcyc : ∀ m : ℕ, (hm : m < q) →
      ∃ L : List (Perm (Fin (2 * k) × Fin q)),
        (∀ g ∈ L, Perm.sign g = 1) ∧
        ∀ p : Fin (2 * k) × Fin q, L.prod p =
          (p.1, if p.2.val ≤ m then ⟨(p.2.val + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ else p.2) := by
    intro m
    induction m with
    | zero =>
      intro _; refine ⟨[], by simp, fun p => ?_⟩
      simp only [List.prod_nil, Perm.one_apply]
      split_ifs with h
      · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · rfl
    | succ m ih =>
      intro hm
      obtain ⟨L, hLsign, hLact⟩ := ih (by omega)
      refine ⟨phaseSwapPerm k q ⟨0, by omega⟩ ⟨m + 1, hm⟩ :: L, ?_, fun p => ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact sign_phaseSwapPerm ..
        · exact hLsign g hg'
      · simp only [List.prod_cons, Perm.mul_apply, hLact p, phaseSwapPerm, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.refl_apply]
        by_cases h1 : p.2.val ≤ m
        · rw [ite_eq_left h1, ite_eq_left (by omega : p.2.val ≤ m + 1)]
          by_cases hpm : p.2.val = m
          · have h0 : (⟨(p.2.val + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin q) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; rw [hpm, Nat.mod_self])
            rw [h0, Equiv.swap_apply_left]
            exact Prod.ext rfl (Fin.ext (by dsimp; rw [hpm, Nat.mod_eq_of_lt (by omega)]))
          · have hlt : p.2.val + 1 < m + 1 := by omega
            have hne0 : (⟨(p.2.val + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin q) ≠ ⟨0, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; rw [Nat.mod_eq_of_lt hlt] at this; omega
            have hnem : (⟨(p.2.val + 1) % (m + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ : Fin q) ≠ ⟨m + 1, hm⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; rw [Nat.mod_eq_of_lt hlt] at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hnem]
            exact Prod.ext rfl (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]))
        · by_cases h2 : p.2.val = m + 1
          · rw [ite_eq_right h1, ite_eq_left (by omega : p.2.val ≤ m + 1)]
            have heq : p.2 = ⟨m + 1, hm⟩ := Fin.ext h2
            rw [heq, Equiv.swap_apply_right]
            exact Prod.ext rfl (Fin.ext (by dsimp; rw [Nat.mod_self]))
          · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ p.2.val ≤ m + 1)]
            have hne0 : p.2 ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hnem : p.2 ≠ ⟨m + 1, hm⟩ := fun h => h2 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hnem]
  obtain ⟨L, hLsign, hLact⟩ := hcyc (q - 1) (by omega)
  have heq : phaseShiftPerm k q hq 1 = L.prod := by
    ext p
    · rw [hLact p]; rfl
    · rw [hLact p]; dsimp [phaseShiftPerm]
      rw [ite_eq_left (by have := p.2.isLt; omega)]
      simp [show q - 1 + 1 = q by omega]
  rw [heq]
  have hprod_sign : ∀ (M : List (Perm (Fin (2 * k) × Fin q))), (∀ g ∈ M, Perm.sign g = 1) → Perm.sign M.prod = 1 := by
    intro M hM
    induction M with
    | nil => simp
    | cons g M ih =>
      simp only [List.prod_cons, map_mul]
      rw [hM g List.mem_cons_self, ih (fun x hx => hM x (List.mem_cons_of_mem _ hx)), mul_one]
  exact hprod_sign L hLsign

/-- Apply `τ : Perm (Fin (2 * k))` on copy `r : Fin q`, fixing all other copies. -/
def copyPerm {k q : ℕ} (r : Fin q) (τ : Perm (Fin (2 * k))) : Perm (Fin (2 * k) × Fin q) where
  toFun p := if p.2 = r then (τ p.1, p.2) else p
  invFun p := if p.2 = r then (τ⁻¹ p.1, p.2) else p
  left_inv p := by by_cases h : p.2 = r <;> simp [h, Prod.ext_iff]
  right_inv p := by by_cases h : p.2 = r <;> simp [h, Prod.ext_iff]

theorem copyPerm_one {k q : ℕ} (r : Fin q) : copyPerm r (1 : Perm (Fin (2 * k))) = 1 := by
  ext p
  · by_cases h : p.2 = r <;> simp [copyPerm]
  · by_cases h : p.2 = r <;> simp [copyPerm]

theorem copyPerm_mul {k q : ℕ} (r : Fin q) (σ τ : Perm (Fin (2 * k))) :
    copyPerm r (σ * τ) = copyPerm r σ * copyPerm r τ := by
  ext p <;> by_cases h : p.2 = r <;> simp [copyPerm, h]

theorem copyPerm_inv {k q : ℕ} (r : Fin q) (σ : Perm (Fin (2 * k))) :
    copyPerm r σ⁻¹ = (copyPerm r σ)⁻¹ := by
  ext p <;> by_cases h : p.2 = r <;> simp [copyPerm, h]

theorem copyPerm_swap {k q : ℕ} (r : Fin q) (a b : Fin (2 * k)) :
    copyPerm r (Equiv.swap a b) = Equiv.swap (a, r) (b, r) := by
  ext p
  · by_cases h : p.2 = r
    · simp only [copyPerm, Equiv.coe_fn_mk, h, ↓reduceIte]
      by_cases ha : p.1 = a
      · have : p = (a, r) := Prod.ext ha h; rw [this]; simp
      · by_cases hb : p.1 = b
        · have : p = (b, r) := Prod.ext hb h; rw [this]; simp
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
            Equiv.swap_apply_of_ne_of_ne (fun he => ha (congrArg Prod.fst he))
              (fun he => hb (congrArg Prod.fst he))]
    · simp only [copyPerm, Equiv.coe_fn_mk, h, ↓reduceIte]
      rw [Equiv.swap_apply_of_ne_of_ne (fun he => h (congrArg Prod.snd he))
        (fun he => h (congrArg Prod.snd he))]
  · by_cases h : p.2 = r
    · simp only [copyPerm, Equiv.coe_fn_mk, h, ↓reduceIte]
      by_cases ha : p.1 = a
      · have : p = (a, r) := Prod.ext ha h; rw [this]; simp
      · by_cases hb : p.1 = b
        · have : p = (b, r) := Prod.ext hb h; rw [this]; simp
        · rw [Equiv.swap_apply_of_ne_of_ne (fun he => ha (congrArg Prod.fst he))
            (fun he => hb (congrArg Prod.fst he)), h]
    · simp only [copyPerm, Equiv.coe_fn_mk, h, ↓reduceIte]
      rw [Equiv.swap_apply_of_ne_of_ne (fun he => h (congrArg Prod.snd he))
        (fun he => h (congrArg Prod.snd he))]

theorem copyPerm_c3 {k q : ℕ} (r : Fin q) (a b c : Fin (2 * k)) :
    copyPerm r (c3 a b c) = c3 (a, r) (b, r) (c, r) := by
  dsimp [c3]; rw [copyPerm_mul, copyPerm_swap, copyPerm_swap]

theorem sign_copyPerm {k q : ℕ} (r : Fin q) (τ : Perm (Fin (2 * k))) :
    Perm.sign (copyPerm r τ) = Perm.sign τ := by
  refine Equiv.Perm.swap_induction_on τ ?_ fun f a b hab ih => ?_
  · rw [copyPerm_one, map_one, map_one]
  · rw [copyPerm_mul, map_mul, map_mul, copyPerm_swap,
      Perm.sign_swap (fun h => hab (congrArg Prod.fst h)), Perm.sign_swap hab, ih]

/-- Apply `σ r` on each copy `r : Fin q`. -/
def fiberPerm {k q : ℕ} (σ : Fin q → Perm (Fin (2 * k))) : Perm (Fin (2 * k) × Fin q) where
  toFun p := (σ p.2 p.1, p.2)
  invFun p := ((σ p.2)⁻¹ p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem sign_fiberPerm {k q : ℕ} (σ : Fin q → Perm (Fin (2 * k)))
    (hσ : ∀ r : Fin q, Perm.sign (σ r) = 1) :
    Perm.sign (fiberPerm σ) = 1 := by
  have hact : ∀ (L : List (Fin q)), L.Nodup → ∀ p : Fin (2 * k) × Fin q,
      (L.map (fun r => copyPerm r (σ r))).prod p = if p.2 ∈ L then (σ p.2 p.1, p.2) else p := by
    intro L hnd
    induction L with
    | nil => intro p; simp
    | cons r L ih =>
      intro p
      simp only [List.map_cons, List.prod_cons, Perm.mul_apply, List.mem_cons]
      rw [ih hnd.of_cons p]
      by_cases hpL : p.2 ∈ L
      · have hne : p.2 ≠ r := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hpL)
        simp [copyPerm, hpL, hne]
      · simp only [hpL, ↓reduceIte, or_false, copyPerm, Equiv.coe_fn_mk]
        by_cases hpr : p.2 = r
        · subst hpr; simp
        · simp [hpr]
  have heq : fiberPerm σ = ((List.finRange q).map (fun r => copyPerm r (σ r))).prod := by
    ext p
    · rw [hact _ (List.nodup_finRange _)]; simp [fiberPerm, List.mem_finRange]
    · rw [hact _ (List.nodup_finRange _)]; simp [fiberPerm, List.mem_finRange]
  rw [heq]
  have hs : ∀ L : List (Fin q), Perm.sign (L.map (fun r => copyPerm r (σ r))).prod = 1 := fun L => by
    induction L with
    | nil => simp
    | cons r L ih => simp [map_mul, sign_copyPerm, hσ r, ih]
  exact hs _

/-- Diagonal permutation `(t, r) ↦ (τ t, r)` on `Fin (2 * k) × Fin q`. -/
def diagPerm {k q : ℕ} (τ : Perm (Fin (2 * k))) : Perm (Fin (2 * k) × Fin q) :=
  fiberPerm (fun _ => τ)

/-- The extra 3-cycle `((A_{k-1}, 0) (B_{k-1}, 0) (A_{k-1}, 1))` on `Fin (2 * k) × Fin q`. -/
def extraRhoProd (k q : ℕ) (hk : 3 ≤ k) (hq : 2 ≤ q) : Perm (Fin (2 * k) × Fin q) :=
  c3 (⟨2 * k - 1, by omega⟩, ⟨0, by omega⟩)
     (⟨k - 1, by omega⟩, ⟨0, by omega⟩)
     (⟨2 * k - 1, by omega⟩, ⟨1, by omega⟩)

theorem sign_extraRhoProd {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    Perm.sign (extraRhoProd k q hk hq) = 1 := by
  dsimp [extraRhoProd, c3]
  rw [map_mul,
    Perm.sign_swap (by intro h; have := congrArg (fun p : Fin (2 * k) × Fin q => p.1.val) h; dsimp at this; omega),
    Perm.sign_swap (by intro h; have := congrArg (fun p : Fin (2 * k) × Fin q => p.2.val) h; dsimp at this; omega)]
  simp

theorem extraRho_on_expandedE {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (p : Fin (2 * k) × Fin q) :
    extraRho hk hq (basePairState k hk 1 p.1) p.2 =
      (basePairState k hk 1 (extraRhoProd k q hk hq p).1, (extraRhoProd k q hk hq p).2) := by
  let a : Fin (2 * k) × Fin q := (⟨2 * k - 1, by omega⟩, ⟨0, by omega⟩)
  let b : Fin (2 * k) × Fin q := (⟨k - 1, by omega⟩, ⟨0, by omega⟩)
  let c : Fin (2 * k) × Fin q := (⟨2 * k - 1, by omega⟩, ⟨1, by omega⟩)
  have hab : a ≠ b := fun h => by have := congrArg (fun x => x.1.val) h; dsimp [a, b] at this; omega
  have hac : a ≠ c := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := fun h => by have := congrArg (fun x => x.2.val) h; dsimp [b, c] at this; omega
  have hA_val : basePairVal k 1 ⟨2 * k - 1, by omega⟩ = 4 * (k - 1) := by
    unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
  have hB_val : basePairVal k 1 ⟨k - 1, by omega⟩ = 4 * (k - 1) + 1 := by
    unfold basePairVal; dsimp only; rw [ite_eq_left (by omega)]; omega
  by_cases ha : p = a
  · rw [ha]; change extraRho hk hq (basePairState k hk 1 a.1) a.2 = _
    rw [show extraRhoProd k q hk hq a = b from c3_apply_first hab hac hbc]
    unfold extraRho; rw [ite_eq_left ⟨rfl, hA_val, rfl⟩]
    exact Prod.ext (BaseState.ext hB_val.symm rfl) rfl
  · by_cases hb : p = b
    · rw [hb]; change extraRho hk hq (basePairState k hk 1 b.1) b.2 = _
      rw [show extraRhoProd k q hk hq b = c from c3_apply_second hab hac hbc]
      unfold extraRho
      have h1 : ¬ ((basePairState k hk 1 b.1).j = 0 ∧ (basePairState k hk 1 b.1).i = 4 * (k - 1) ∧ b.2.val = 0) := by
        dsimp [basePairState, b]; rw [hB_val]; omega
      have h2 : (basePairState k hk 1 b.1).j = 0 ∧ (basePairState k hk 1 b.1).i = 4 * (k - 1) + 1 ∧ b.2.val = 0 :=
        ⟨rfl, hB_val, rfl⟩
      rw [ite_eq_right h1, ite_eq_left h2]
      exact Prod.ext (BaseState.ext hA_val.symm rfl) rfl
    · by_cases hc : p = c
      · rw [hc]; change extraRho hk hq (basePairState k hk 1 c.1) c.2 = _
        rw [show extraRhoProd k q hk hq c = a from c3_apply_third hab hac hbc]
        unfold extraRho
        rw [ite_eq_right (by dsimp [c]; omega), ite_eq_right (by dsimp [c]; omega),
          ite_eq_left ⟨rfl, hA_val, rfl⟩]
        exact Prod.ext (BaseState.ext hA_val.symm rfl) rfl
      · rw [show extraRhoProd k q hk hq p = p from c3_apply_of_ne ha hb hc]
        unfold extraRho
        split_ifs with h1 h2 h3
        · exfalso; apply ha; exact Prod.ext (basePairVal_injective 1 (h1.2.1.trans hA_val.symm)) (Fin.ext h1.2.2)
        · exfalso; apply hb; exact Prod.ext (basePairVal_injective 1 (h2.2.1.trans hB_val.symm)) (Fin.ext h2.2.2)
        · exfalso; apply hc; exact Prod.ext (basePairVal_injective 1 (h3.2.1.trans hA_val.symm)) (Fin.ext h3.2.2)
        · rfl

/-! ### Action and evenness on `expandedE` via `expandedDFAUnreset` -/

private theorem isKMPState_foldl {q : ℕ} (hq : 2 ≤ q) (u : List (Fin 2))
    (hno : ∀ p c, p ++ [c] <+: u → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1)) :
    IsKMPState q u (u.foldl (wNext q) 0) := by
  induction u using List.reverseRecOn with
  | nil => exact isKMPState_nil hq
  | append_singleton u c ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (wNext_kmp_step hq u _ c (ih (fun p d hp => hno p d (hp.trans ⟨[c], rfl⟩)))).2
      (hno u c (List.prefix_refl _))

private theorem pair_eq_one_of_eq_set {k : ℕ} (hk : 3 ≤ k) (p' : Fin 4)
    (heq_set : basePairSet hk p' = basePairSet hk 1) : p' = 1 := by
  have h0_in : basePairState k hk p' ⟨0, by omega⟩ ∈ basePairSet hk 1 :=
    heq_set ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hk_in : basePairState k hk p' ⟨k, by omega⟩ ∈ basePairSet hk 1 :=
    heq_set ▸ Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨t1, _, ht1⟩ := Finset.mem_image.mp h0_in
  obtain ⟨t2, _, ht2⟩ := Finset.mem_image.mp hk_in
  have hm1 : basePairVal k 1 t1 % 4 = 1 ∨ basePairVal k 1 t1 % 4 = 0 := by
    unfold basePairVal; dsimp only; split_ifs <;> omega
  have hm2 : basePairVal k 1 t2 % 4 = 1 ∨ basePairVal k 1 t2 % 4 = 0 := by
    unfold basePairVal; dsimp only; split_ifs <;> omega
  have hv1 : basePairVal k 1 t1 % 4 = p'.val := by
    have := congrArg (fun s : BaseState k => s.i % 4) ht1
    change basePairVal k 1 t1 % 4 = basePairVal k p' ⟨0, by omega⟩ % 4 at this
    rw [this]; unfold basePairVal; dsimp only; rw [ite_eq_left (by omega : (0 : ℕ) < k)]
    have := p'.isLt; omega
  have hv2 : basePairVal k 1 t2 % 4 = (p'.val + 3) % 4 := by
    have := congrArg (fun s : BaseState k => s.i % 4) ht2
    change basePairVal k 1 t2 % 4 = basePairVal k p' ⟨k, by omega⟩ % 4 at this
    rw [this]; unfold basePairVal; dsimp only; rw [ite_eq_right (by omega : ¬ (k : ℕ) < k)]
    have := p'.isLt; omega
  rw [hv1] at hm1; rw [hv2] at hm2
  exact Fin.ext (by have := p'.isLt; omega)

private theorem no_7q_zeros_mulL {q : ℕ} (hq : 2 ≤ q) :
    ¬ (List.replicate (7 * q) (0 : Fin 2) <:+: mulL q) := by
  rintro ⟨p, s, hps⟩
  rw [mulL_eq_replicates] at hps
  have hcnt := congrArg (List.count (0 : Fin 2)) hps
  simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
    show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true] at hcnt
  omega

private theorem wL_eq_repWord (q : ℕ) :
    List.replicate (2 * q) (1 : Fin 2) ++ mulL q = repWord q [1, 1, 1, 0, 0, 0, 0, 0, 1, 1] := by
  rw [mulL_eq_replicates]
  unfold repWord
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.replicate_add]
  have h1 : 2 * q + q = q + (q + q) := by omega
  have h5 : 5 * q = q + (q + (q + (q + q))) := by omega
  have h2 : 2 * q = q + q := by omega
  rw [← List.append_assoc, ← List.replicate_add, h1, h5, h2]
  simp only [List.replicate_add, List.append_assoc]

private theorem mulL_eq_b_add_a5_b2 (q : ℕ) :
    List.replicate (2 * q) (1 : Fin 2) ++ mulL q =
      (List.replicate (3 * q) 1 ++ List.replicate (5 * q) 0) ++ List.replicate (2 * q) 1 := by
  rw [mulL_eq_replicates]
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.replicate (2 * q) 1), ← List.replicate_add,
    show 2 * q + q = 3 * q by omega]

/-- A single `mulW q`-ending chunk (with no earlier `hitW` from `t = 0`) acts on `expandedE`
as an **even** permutation of `Fin (2 * k) × Fin q` and resets `t` to `0`! -/
theorem expandedDFAUnreset_chunk_hitW_even {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (w : List (Fin 2)) (hW : mulW q <:+ w)
    (hno_prev : ∀ p c, p ++ [c] <+: w → p ++ [c] ≠ w →
      ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1)) :
    ∃ π : Perm (Fin (2 * k) × Fin q), Perm.sign π = 1 ∧
      ∀ p : Fin (2 * k) × Fin q,
        (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w =
          (basePairState k hk 1 (π p).1, (π p).2, ⟨0, by omega⟩) := by
  obtain ⟨z, hz⟩ := hW
  have hWlen : (mulW q).length = 11 * q := mulW_length q
  have hW_snoc : mulW q = (mulW q).take (11 * q - 1) ++ [1] := by
    have hlast : (mulW q)[11 * q - 1]'(by omega) = 1 := by
      rw [mulW_getElem q (11 * q - 1) (by omega)]; unfold wLetter; rw [ite_eq_left (by omega)]
    have htake : (mulW q).take (11 * q - 1) ++ [(mulW q)[11 * q - 1]'(by omega)] =
        (mulW q).take ((11 * q - 1) + 1) :=
      (List.take_succ_eq_append_getElem (l := mulW q) (i := 11 * q - 1) (by omega)).symm
    rw [show (11 * q - 1) + 1 = (mulW q).length by omega, List.take_length, hlast] at htake
    exact htake.symm
  have hpre_eq : w = (z ++ (mulW q).take (11 * q - 1)) ++ [1] := by
    rw [← hz, List.append_assoc]; congr 1
  set pre := z ++ (mulW q).take (11 * q - 1)
  have hno_pre : ∀ p c, p ++ [c] <+: pre → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
    intro p c hp
    have hpref : p ++ [c] <+: w := hp.trans (by rw [hpre_eq]; exact ⟨[1], rfl⟩)
    have hne : p ++ [c] ≠ w := fun he => by
      have hlen1 := congrArg List.length he
      have hlen2 := List.IsPrefix.length_le hp
      have hlen3 : w.length = pre.length + 1 := by rw [hpre_eq]; simp
      omega
    exact hno_prev p c hpref hne
  have htrd_pre : pre.foldl (wNext q) 0 = 11 * q - 1 := by
    have hK := isKMPState_foldl hq pre hno_pre
    have hstep := (wNext_kmp_step hq pre (pre.foldl (wNext q) 0) 1 hK).1
    exact (hstep.mp (by rw [← hpre_eq]; exact ⟨z, hz⟩)).1
  have hno_z : ∀ p : Fin (2 * k) × Fin q,
      (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w =
        ((extraRho hk hq
          ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) w).1
          ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) w).2).1,
         (extraRho hk hq
          ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) w).1
          ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) w).2).2,
         ⟨0, by omega⟩) := fun p => by
    rw [hpre_eq, CompleteDFA.run_append]
    have hph := expandedDFAUnreset_eq_phase_of_no_hitW hk hq
      (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) pre hno_pre
    have htrd := expandedDFAUnreset_trd_val hk hq
      (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) pre
    set stM := (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) pre
    have hstM_eq : stM = (((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) pre).1,
        ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) pre).2,
        ⟨pre.foldl (wNext q) 0, by rw [← htrd]; exact stM.2.2.isLt⟩) :=
      Prod.ext hph.1 (Prod.ext hph.2 (Fin.ext htrd))
    change (expandedDFAUnreset hk hq).step stM 1 = _
    rw [hstM_eq]
    have hhit : decide (pre.foldl (wNext q) 0 = 11 * q - 1 ∧ (1 : Fin 2) = 1) = true :=
      decide_eq_true ⟨htrd_pre, rfl⟩
    have ht0 : wNext q (pre.foldl (wNext q) 0) 1 = 0 := by
      rw [htrd_pre, wNext_step_one hq (by omega)]; split_ifs <;> omega
    dsimp only [expandedDFAUnreset]
    rw [hhit, ite_eq_left rfl]
    have hph_succ : (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) (pre ++ [1]) =
        phaseStep hk hq ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) pre) 1 :=
      CompleteDFA.run_append ..
    rw [hph_succ]
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext ht0))
  have hfib : ∀ r : Fin q, ∃ σ : Perm (Fin (2 * k)), Perm.sign σ = 1 ∧
      ∀ t : Fin (2 * k),
        (baseDFA hk .simple).run (basePairState k hk 1 t) (sampleWord q r.val w) =
          basePairState k hk 1 (σ t) := fun r => by
    rw [← hz, sampleWord_append r.isLt, sampleWord_mulW hq (Nat.mod_lt _ (by omega))]
    have hsplitW : ([0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) =
        [0, 1] ++ [0, 0, 0, 0, 0, 0, 0, 1, 1] := rfl
    rw [hsplitW, ← List.append_assoc]
    obtain ⟨p1, σ1, hs1, hact1⟩ :=
      baseDFA_run_pair_even hk hodd (sampleWord q r.val z ++ [0, 1])
        (Or.inr ⟨sampleWord q r.val z ++ [0], by simp⟩) 1
    obtain ⟨σ2, hs2, hact2⟩ := baseDFA_run_a7b2_to_E hk hodd p1
    refine ⟨σ2 * σ1, by rw [map_mul, hs2, hs1, mul_one], fun t => ?_⟩
    rw [CompleteDFA.run_append, hact1 t, hact2 (σ1 t)]; rfl
  choose σ hσ_sign hσ_act using hfib
  refine ⟨extraRhoProd k q hk hq * phaseShiftPerm k q (by omega) w.length * fiberPerm σ, ?_, fun p => ?_⟩
  · rw [map_mul, map_mul, sign_extraRhoProd hk hq, sign_phaseShiftPerm, sign_fiberPerm σ hσ_sign]
    simp
  · rw [hno_z p, phaseDFA_run_eq_sampleWord, hσ_act p.2 p.1]
    let r' : Fin q := ⟨(p.2.val + w.length) % q, Nat.mod_lt _ (by omega)⟩
    have hex := extraRho_on_expandedE hk hq (σ p.2 p.1, r')
    have h1 : (extraRho hk hq (basePairState k hk 1 (σ p.2 p.1)) r').1 =
        basePairState k hk 1 (extraRhoProd k q hk hq (σ p.2 p.1, r')).1 := congrArg Prod.fst hex
    have h2 : (extraRho hk hq (basePairState k hk 1 (σ p.2 p.1)) r').2 =
        (extraRhoProd k q hk hq (σ p.2 p.1, r')).2 := congrArg Prod.snd hex
    rw [Perm.mul_apply, Perm.mul_apply]
    exact Prod.ext h1 (Prod.ext h2 rfl)

/-- Every word `w` starting at `t = 0` that hits `hitW` at least once, ending at a `hitW` step,
maps `expandedE` bijectively onto `expandedE` via an **even** permutation and ends with `t = 0`! -/
theorem expandedDFAUnreset_prefix_hitW_even {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (w : List (Fin 2))
    (hend : ∃ pre, w = pre ++ [1] ∧ pre.foldl (wNext q) 0 = 11 * q - 1) :
    ∃ π : Perm (Fin (2 * k) × Fin q), Perm.sign π = 1 ∧
      ∀ p : Fin (2 * k) × Fin q,
        (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w =
          (basePairState k hk 1 (π p).1, (π p).2, ⟨0, by omega⟩) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have hex : ∃ m : ℕ, m < w.length ∧
        (w.take m).foldl (wNext q) 0 = 11 * q - 1 ∧
        (if h : m < w.length then w[m]'h = 1 else False) := by
      obtain ⟨pre, hw, hpre⟩ := hend
      have hlt : pre.length < w.length := by rw [hw]; simp
      refine ⟨pre.length, hlt, ?_, ?_⟩
      · rw [hw, List.take_left]; exact hpre
      · rw [dite_eq_left hlt]; simp [hw]
    let m₀ := Nat.find hex
    have hm₀ := Nat.find_spec hex
    have hm₀_lt : m₀ < w.length := hm₀.1
    have hm₀_fold : (w.take m₀).foldl (wNext q) 0 = 11 * q - 1 := hm₀.2.1
    have hm₀_c : w[m₀]'hm₀_lt = 1 := by
      have h := hm₀.2.2; rw [dite_eq_left hm₀_lt] at h; exact h
    let u := w.take (m₀ + 1)
    let rest := w.drop (m₀ + 1)
    have hsplit : u ++ rest = w := List.take_append_drop (m₀ + 1) w
    have hu_eq : u = w.take m₀ ++ [w[m₀]'hm₀_lt] := List.take_succ_eq_append_getElem hm₀_lt
    have hu_len : u.length = m₀ + 1 := by simp [u]; omega
    have hno_prev : ∀ p c, p ++ [c] <+: u → p ++ [c] ≠ u →
        ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := fun p c hp hne ⟨hpw, hc⟩ => by
      obtain ⟨z, hz⟩ := hp
      have hz_ne : z ≠ [] := fun h0 => hne (by rw [h0, List.append_nil] at hz; exact hz)
      have hz_pos : 0 < z.length := List.length_pos_of_ne_nil hz_ne
      have hplen : p.length < m₀ := by
        have := congrArg List.length hz
        simp only [List.length_append, List.length_singleton, hu_len] at this; omega
      have hfull : p ++ [c] ++ (z ++ rest) = w := by
        rw [← List.append_assoc, hz, hsplit]
      have hptake : w.take p.length = p := by
        rw [← hfull, List.append_assoc, List.take_left]
      have hwc : w[p.length]'(by omega) = c := by
        have h : (p ++ [c] ++ (z ++ rest))[p.length]'(by simp) =
            w[p.length]'(by omega) := by congr 1
        rw [List.getElem_append_left (by simp : p.length < (p ++ [c]).length),
          List.getElem_append_right (le_refl _)] at h
        simpa using h.symm
      exact Nat.find_min hex hplen ⟨by omega, by rwa [hptake], by rw [dite_eq_left (by omega), hwc, hc]⟩
    have hW_u : mulW q <:+ u := by
      have hK := isKMPState_foldl hq (w.take m₀) fun p c hp => by
        have hpu : p ++ [c] <+: u := hp.trans (by rw [hu_eq]; exact ⟨[w[m₀]'hm₀_lt], rfl⟩)
        have hne : p ++ [c] ≠ u := fun he => by
          have := congrArg List.length he
          have h1 := List.IsPrefix.length_le hp
          have hwt : (w.take m₀).length = m₀ := by simp; omega
          rw [hwt] at h1
          simp only [List.length_append, List.length_singleton, hu_len] at this h1; omega
        exact hno_prev p c hpu hne
      rw [hu_eq, hm₀_c]
      exact (wNext_kmp_step hq (w.take m₀) _ 1 hK).1.mpr ⟨hm₀_fold, rfl⟩
    obtain ⟨π1, hs1, hact1⟩ := expandedDFAUnreset_chunk_hitW_even hk hodd hq u hW_u hno_prev
    by_cases hrest_nil : rest = []
    · have : u = w := by rwa [hrest_nil, List.append_nil] at hsplit
      rw [this] at hact1
      exact ⟨π1, hs1, hact1⟩
    · have hrest_end : ∃ pre', rest = pre' ++ [1] ∧ pre'.foldl (wNext q) 0 = 11 * q - 1 := by
        obtain ⟨pre, hw, hpre⟩ := hend
        have hrest_pos : 0 < rest.length := List.length_pos_of_ne_nil hrest_nil
        have h1 : u.length ≤ pre.length := by
          have hlen := congrArg List.length (hsplit.trans hw)
          simp only [List.length_append, List.length_singleton] at hlen; omega
        have hpre_take : pre.take u.length = u := by
          have h := congrArg (List.take u.length) (hw.symm.trans hsplit.symm)
          rw [List.take_append_of_le_length h1, List.take_left] at h
          exact h
        have hpre_eq : pre = u ++ pre.drop u.length := by
          conv_lhs => rw [← List.take_append_drop u.length pre]
          rw [hpre_take]
        refine ⟨pre.drop u.length, ?_, ?_⟩
        · have : u ++ rest = u ++ (pre.drop u.length ++ [1]) := by
            rw [hsplit, hw, ← List.append_assoc, ← hpre_eq]
          exact List.append_cancel_left this
        · have hu_zero : u.foldl (wNext q) 0 = 0 := by
            rw [hu_eq, hm₀_c, List.foldl_append, List.foldl_cons, List.foldl_nil,
              hm₀_fold, wNext_step_one hq (by omega)]; split_ifs <;> omega
          rw [hpre_eq, List.foldl_append, hu_zero] at hpre
          exact hpre
      have hlen_lt : rest.length < n := by
        have := congrArg List.length hsplit; rw [List.length_append] at this; omega
      obtain ⟨π2, hs2, hact2⟩ := ih rest.length hlen_lt rest hrest_end rfl
      refine ⟨π2 * π1, by rw [map_mul, hs2, hs1, mul_one], fun p => ?_⟩
      have hrun_split : (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w =
          (expandedDFAUnreset hk hq).run
            ((expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) u) rest := by
        rw [← CompleteDFA.run_append]
        exact congrArg ((expandedDFAUnreset hk hq).run _) hsplit.symm
      rw [hrun_split, hact1 p, hact2 (π1 p)]; rfl

/-- **Exact image of `b^{2q} L`**: `dfaImage (expandedDFA hk hq) Finset.univ (b^{2q} ++ mulL q) = expandedE hk hq`! -/
theorem expandedDFA_image_b2q_mulL {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q) :
    dfaImage (expandedDFA hk hq) Finset.univ (List.replicate (2 * q) 1 ++ mulL q) = expandedE hk hq := by
  let wL := List.replicate (2 * q) (1 : Fin 2) ++ mulL q
  have hno_hitL : ∀ p c, p ++ [c] <+: mulL q → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) :=
    fun p c hp ⟨ht, _⟩ => by
      have := wNext_lt_9q_of_no_7q_zeros hq (mulL q) (no_7q_zeros_mulL hq) p
        ((List.prefix_append p [c]).trans hp)
      omega
  have hno_7q_wL : ¬ (List.replicate (7 * q) (0 : Fin 2) <:+: wL) := by
    rintro ⟨p, s, hps⟩
    have hL : wL = (List.replicate (3 * q) 1 ++ List.replicate (5 * q) 0) ++ List.replicate (2 * q) 1 :=
      mulL_eq_b_add_a5_b2 q
    rw [hL] at hps
    have hcnt := congrArg (List.count (0 : Fin 2)) hps
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true] at hcnt
    omega
  have hno_hit_wL : ∀ p c, p ++ [c] <+: wL → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) :=
    fun p c hp ⟨ht, _⟩ => by
      have := wNext_lt_9q_of_no_7q_zeros hq wL hno_7q_wL p ((List.prefix_append p [c]).trans hp)
      omega
  have hsub : dfaImage (expandedDFA hk hq) Finset.univ wL ⊆ expandedE hk hq := by
    intro st hst
    obtain ⟨st0, _, rfl⟩ := Finset.mem_image.mp hst
    rw [mem_expandedE_iff hk hq]
    constructor
    · rw [CompleteDFA.run_append]
      set st1 := (expandedDFA hk hq).run st0 (List.replicate (2 * q) 1)
      have ht1 : st1.2.2 = ⟨0, by omega⟩ := Fin.ext (by
        have := expandedDFA_trd_zero_of_ends_in_b2q hk hq st0 []
        simpa using this)
      have hj1 : st1.1.j = 0 := by
        have hstep_b_j : ∀ (s : ExpandedState k q), s.2.1.val = q - 1 →
            ((expandedDFA hk hq).step s 1).1.j = 0 := fun s hr => by
          dsimp only [expandedDFA, phaseStep]
          rw [dite_eq_right (by omega)]
          split_ifs
          · unfold extraRho; split_ifs <;> rfl
          · rfl
        have hstep_j0 : ∀ (s : ExpandedState k q), s.1.j = 0 → s.2.1.val + 1 < q →
            ((expandedDFA hk hq).step s 1).1.j = 0 := fun s hj hr => by
          dsimp only [expandedDFA, phaseStep]
          rw [dite_eq_left hr]
          split_ifs
          · unfold extraRho; split_ifs <;> first | rfl | exact hj
          · exact hj
        have hkeep : ∀ (k' : ℕ) (s'' : ExpandedState k q), s''.1.j = 0 →
            ((expandedDFA hk hq).run s'' (List.replicate k' 1)).1.j = 0 := fun k' => by
          induction k' with
          | zero => intro s'' hs''; exact hs''
          | succ k' ihk =>
            intro s'' hs''
            rw [List.replicate_succ, CompleteDFA.run]
            apply ihk
            by_cases hr'' : s''.2.1.val + 1 < q
            · exact hstep_j0 s'' hs'' hr''
            · exact hstep_b_j s'' (by have := s''.2.1.isLt; omega)
        have hreach : ∀ (m : ℕ) (s' : ExpandedState k q),
            q - s'.2.1.val ≤ m → ((expandedDFA hk hq).run s' (List.replicate m 1)).1.j = 0 := by
          intro m
          induction m with
          | zero => intro s' hs'; have := s'.2.1.isLt; omega
          | succ m ih =>
            intro s' hs'
            rw [List.replicate_succ, CompleteDFA.run]
            by_cases hreq : s'.2.1.val = q - 1
            · exact hkeep m _ (hstep_b_j s' hreq)
            · have hlt : s'.2.1.val + 1 < q := by have := s'.2.1.isLt; omega
              have hj_or : ((expandedDFA hk hq).step s' 1).1.j = 0 ∨
                  ((expandedDFA hk hq).step s' 1).2.1.val = s'.2.1.val + 1 := by
                dsimp only [expandedDFA, phaseStep]
                rw [dite_eq_left hlt]
                split_ifs
                · unfold extraRho; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
                · exact Or.inr rfl
              rcases hj_or with hj0 | hnext
              · exact hkeep m _ hj0
              · exact ih _ (by omega)
        exact hreach (2 * q) st0 (by omega)
      have hst1_eq : st1 = (st1.1, st1.2.1, ⟨0, by omega⟩) := Prod.ext rfl (Prod.ext rfl ht1)
      rw [hst1_eq]
      have hph := (expandedDFA_eq_phase_of_no_hitW_zero hk hq st1.1 st1.2.1 (mulL q) hno_hitL).1
      rw [hph, phaseDFA_run_eq_sampleWord]
      dsimp only; rw [sampleWord_mulL hq st1.2.1.isLt]
      rw [show ([1, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) = ([1] ++ (List.replicate 5 0 ++ [1])) ++ [1] from rfl,
        CompleteDFA.run_append, CompleteDFA.run_append]
      have hst1_step : (baseDFA hk .simple).run st1.1 [1] =
          ⟨baseH k .simple st1.1.i st1.1.j, baseH_lt hk .simple _ _, 0,
            baseTimeout_pos (baseH_lt hk .simple _ _)⟩ := rfl
      rw [hst1_step, baseDFA_run_a_b hk .simple _ 5 (baseH_lt hk .simple _ _)]
      set x := baseH k .simple st1.1.i st1.1.j
      have h5 := baseH_five_mem_F hk .simple x (baseH_lt hk .simple _ _)
      have hF : (⟨baseH k .simple x 5, baseH_lt hk .simple _ 5, 0,
          baseTimeout_pos (baseH_lt hk .simple _ 5)⟩ : BaseState k) ∈ baseF hk :=
        (mem_baseF_iff hk _).mpr ⟨rfl, h5⟩
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hF
      have hval := congrArg BaseState.i ht
      change basePairVal k 0 t = baseH k .simple x 5 at hval
      refine Finset.mem_image.mpr ⟨bEquiv k hk t, Finset.mem_univ _, ?_⟩
      refine BaseState.ext ?_ rfl
      change basePairVal k 1 (bEquiv k hk t) = baseH k .simple (baseH k .simple x 5) 0
      rw [← hval, baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega), Nat.add_zero]
      exact (basePairVal_add_one hk t).symm
    · have := expandedDFA_trd_zero_of_ends_in_b2q hk hq st0
        (List.replicate (3 * q) 1 ++ List.replicate (5 * q) 0)
      simpa [wL, mulL_eq_b_add_a5_b2] using this
  have hsurj : expandedE hk hq ⊆ dfaImage (expandedDFA hk hq) Finset.univ wL := by
    have hact : ∃ σ : Perm (Fin (2 * k)), Perm.sign σ = 1 ∧
        ∀ p : Fin (2 * k) × Fin q,
          (expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) wL =
            (basePairState k hk 1 (σ p.1), p.2, ⟨0, by omega⟩) := by
      have hwL_rep : wL = repWord q [1, 1, 1, 0, 0, 0, 0, 0, 1, 1] := wL_eq_repWord q
      obtain ⟨p', σ, hσ, hbase⟩ := baseDFA_run_pair_even hk hodd [1, 1, 1, 0, 0, 0, 0, 0, 1, 1]
        (Or.inr ⟨[1, 1, 1, 0, 0, 0, 0, 0, 1], rfl⟩) 1
      have hmem_E : ∀ t : Fin (2 * k),
          (baseDFA hk .simple).run (basePairState k hk 1 t) [1, 1, 1, 0, 0, 0, 0, 0, 1, 1] ∈ basePairSet hk 1 := by
        intro t
        have hst1 : (baseDFA hk .simple).run (basePairState k hk 1 t) [1, 1, 1] =
            ⟨(((basePairVal k 1 t + 1) % (4 * k) + 1) % (4 * k) + 1) % (4 * k),
              Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ := by
          have hs : ∀ (i : ℕ) (hi : i < 4 * k),
              (baseDFA hk .simple).step ⟨i, hi, 0, baseTimeout_pos hi⟩ 1 =
                ⟨(i + 1) % (4 * k), Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ :=
            fun i _ => BaseState.ext (by
              change baseH k .simple i 0 = _
              rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega), Nat.add_zero]) rfl
          change (baseDFA hk .simple).step ((baseDFA hk .simple).step
            ((baseDFA hk .simple).step (basePairState k hk 1 t) 1) 1) 1 = _
          dsimp only [basePairState]; rw [hs, hs, hs]
        rw [show ([1, 1, 1, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) =
            [1, 1, 1] ++ ((List.replicate 5 0 ++ [1]) ++ [1]) from rfl,
          CompleteDFA.run_append, hst1, CompleteDFA.run_append,
          baseDFA_run_a_b hk .simple _ 5 (Nat.mod_lt _ (by omega))]
        set x := (((basePairVal k 1 t + 1) % (4 * k) + 1) % (4 * k) + 1) % (4 * k)
        have hF : (⟨baseH k .simple x 5, baseH_lt hk .simple _ 5, 0,
            baseTimeout_pos (baseH_lt hk .simple _ 5)⟩ : BaseState k) ∈ baseF hk :=
          (mem_baseF_iff hk _).mpr ⟨rfl, baseH_five_mem_F hk .simple x (Nat.mod_lt _ (by omega))⟩
        obtain ⟨t', _, ht'⟩ := Finset.mem_image.mp hF
        have hval := congrArg BaseState.i ht'
        change basePairVal k 0 t' = baseH k .simple x 5 at hval
        refine Finset.mem_image.mpr ⟨bEquiv k hk t', Finset.mem_univ _, BaseState.ext ?_ rfl⟩
        change basePairVal k 1 (bEquiv k hk t') = baseH k .simple (baseH k .simple x 5) 0
        rw [← hval, baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega), Nat.add_zero]
        exact (basePairVal_add_one hk t').symm
      have hp'1 : p' = 1 := pair_eq_one_of_eq_set hk p' <|
        Finset.eq_of_subset_of_card_le (fun s hs => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
          have hmem := hmem_E (σ⁻¹ t)
          rw [hbase (σ⁻¹ t), Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hmem
          exact hmem) (by rw [basePairSet_card, basePairSet_card])
      rw [hp'1] at hbase
      refine ⟨σ, hσ, fun p => ?_⟩
      have hph := expandedDFA_eq_phase_of_no_hitW_zero hk hq (basePairState k hk 1 p.1) p.2 wL hno_hit_wL
      have hph_eq : (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) wL =
          (basePairState k hk 1 (σ p.1), p.2) := by
        rw [hwL_rep, phaseDFA_run_repWord, hbase p.1]
      have ht0 : ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) wL).2.2 = ⟨0, by omega⟩ :=
        Fin.ext (by
          have := expandedDFA_trd_zero_of_ends_in_b2q hk hq (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩)
            (List.replicate (3 * q) 1 ++ List.replicate (5 * q) 0)
          simpa [wL, mulL_eq_b_add_a5_b2] using this)
      exact Prod.ext (hph.1.trans (congrArg Prod.fst hph_eq))
        (Prod.ext (hph.2.trans (congrArg Prod.snd hph_eq)) ht0)
    obtain ⟨σ, _, hact⟩ := hact
    intro st hst
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hst
    exact Finset.mem_image.mpr ⟨(basePairState k hk 1 (σ⁻¹ p.1), p.2, ⟨0, by omega⟩),
      Finset.mem_univ _, by simpa using hact (σ⁻¹ p.1, p.2)⟩
  exact Finset.Subset.antisymm hsub hsurj

/-- Any word `w` that maps `expandedE` **injectively** into `expandedE` acts as an
**even** permutation of `Fin (2 * k) × Fin q`! -/
theorem expandedDFA_word_even_on_E {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (w : List (Fin 2))
    (hstab : ∀ p : Fin (2 * k) × Fin q,
      (expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w ∈ expandedE hk hq)
    (hinj : Function.Injective (fun p : Fin (2 * k) × Fin q =>
      (expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w)) :
    ∃ π : Perm (Fin (2 * k) × Fin q), Perm.sign π = 1 ∧
      ∀ p : Fin (2 * k) × Fin q,
        (expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w =
          (basePairState k hk 1 (π p).1, (π p).2, ⟨0, by omega⟩) := by
  have hsim : ∀ p : Fin (2 * k) × Fin q,
      ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).1 =
        ((expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).1 ∧
      ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).2.1 =
        ((expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).2.1 := by
    intro p
    have hc := expandedDFA_unreset_sim hk hodd hq (expandedCoupled_zero hk hq (basePairState k hk 1 p.1) p.2) w
    exact ⟨hc.1, hc.2.1⟩
  have htail_even : ∀ (tail : List (Fin 2)),
      (∀ p : Fin (2 * k) × Fin q,
        ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) tail).1 ∈ basePairSet hk 1) →
      Function.Injective (fun p : Fin (2 * k) × Fin q =>
        (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) tail) →
      ∃ τ : Perm (Fin (2 * k) × Fin q), Perm.sign τ = 1 ∧
        ∀ p : Fin (2 * k) × Fin q,
          (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) tail =
            (basePairState k hk 1 (τ p).1, (τ p).2) := by
    intro tail htstab htinj
    have hfib : ∀ r : Fin q, ∃ σ : Perm (Fin (2 * k)), Perm.sign σ = 1 ∧
        ∀ t : Fin (2 * k),
          (baseDFA hk .simple).run (basePairState k hk 1 t) (sampleWord q r.val tail) =
            basePairState k hk 1 (σ t) := fun r => by
      have hrs : ∀ t : Fin (2 * k),
          (baseDFA hk .simple).run (basePairState k hk 1 t) (sampleWord q r.val tail) ∈ basePairSet hk 1 := fun t => by
        have := htstab (t, r)
        rwa [phaseDFA_run_eq_sampleWord] at this
      have hrinj : Function.Injective (fun t : Fin (2 * k) =>
          (baseDFA hk .simple).run (basePairState k hk 1 t) (sampleWord q r.val tail)) := fun a b hab => by
        have hpair : (a, r) = (b, r) := htinj (show
            (phaseDFA hk hq).run (basePairState k hk 1 a, r) tail =
            (phaseDFA hk hq).run (basePairState k hk 1 b, r) tail by
          rw [phaseDFA_run_eq_sampleWord, phaseDFA_run_eq_sampleWord]; exact Prod.ext hab rfl)
        exact congrArg Prod.fst hpair
      obtain ⟨p', σ, hs, hact⟩ :=
        baseDFA_run_pair_even hk hodd (sampleWord q r.val tail)
          (word_bijecting_E_ends_in_b hk _ hrs hrinj) 1
      have hp'1 : p' = 1 := pair_eq_one_of_eq_set hk p' <|
        Finset.eq_of_subset_of_card_le (fun s hs' => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs'
          have hmem := hrs (σ⁻¹ t)
          rw [hact (σ⁻¹ t), Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hmem
          exact hmem) (by rw [basePairSet_card, basePairSet_card])
      rw [hp'1] at hact
      exact ⟨σ, hs, hact⟩
    choose σ hσ_sign hσ_act using hfib
    refine ⟨phaseShiftPerm k q (by omega) tail.length * fiberPerm σ,
      by rw [map_mul, sign_phaseShiftPerm, sign_fiberPerm σ hσ_sign, mul_one], fun p => ?_⟩
    rw [phaseDFA_run_eq_sampleWord, hσ_act p.2 p.1]; rfl
  by_cases hhit : ∃ m : ℕ, m < w.length ∧
      (w.take m).foldl (wNext q) 0 = 11 * q - 1 ∧
      (if h : m < w.length then w[m]'h = 1 else False)
  · let S := (Finset.range w.length).filter (fun m =>
      (w.take m).foldl (wNext q) 0 = 11 * q - 1 ∧
        if h : m < w.length then w[m]'h = 1 else False)
    have hSne : S.Nonempty := by
      obtain ⟨m, hm1, hm2, hm3⟩ := hhit
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, hm2, hm3⟩⟩
    let mMax := S.max' hSne
    have hmMax := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hm_lt : mMax < w.length := Finset.mem_range.mp hmMax.1
    have hm_eq : (w.take mMax).foldl (wNext q) 0 = 11 * q - 1 := hmMax.2.1
    have hm_c : w[mMax]'hm_lt = 1 := by
      have h := hmMax.2.2; rw [dite_eq_left hm_lt] at h; exact h
    let pre := w.take (mMax + 1)
    let tail := w.drop (mMax + 1)
    have hsplit : pre ++ tail = w := List.take_append_drop (mMax + 1) w
    have hpre_len : pre.length = mMax + 1 := by simp [pre]; omega
    have hpre_end : ∃ p0, pre = p0 ++ [1] ∧ p0.foldl (wNext q) 0 = 11 * q - 1 :=
      ⟨w.take mMax, by rw [show pre = w.take mMax ++ [w[mMax]'hm_lt] from List.take_succ_eq_append_getElem hm_lt, hm_c], hm_eq⟩
    obtain ⟨π1, hs1, hact1⟩ := expandedDFAUnreset_prefix_hitW_even hk hodd hq pre hpre_end
    have hpre_zero : pre.foldl (wNext q) 0 = 0 := by
      obtain ⟨p0, hp0, hpf⟩ := hpre_end
      rw [hp0, List.foldl_append, List.foldl_cons, List.foldl_nil, hpf, wNext_step_one hq (by omega)]
      split_ifs <;> omega
    have hno_tail : ∀ p c, p ++ [c] <+: tail → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
      intro p c hp ⟨hpt, hc⟩
      let m := mMax + 1 + p.length
      obtain ⟨z, hz⟩ := hp
      have hfull : pre ++ (p ++ [c] ++ z) = w := by rw [hz, hsplit]
      have hmlt : m < w.length := by
        have := congrArg List.length hfull
        simp only [List.length_append, List.length_singleton, hpre_len] at this; omega
      have htake_eq : w.take m = pre ++ p := by
        rw [← hfull, List.take_append, hpre_len, List.take_of_length_le (by omega),
          show m - (mMax + 1) = p.length by omega, List.append_assoc, List.take_left]
      have hwm : w[m]'hmlt = 1 := by
        have h : (pre ++ (p ++ [c] ++ z))[pre.length + p.length]'(by simp [hpre_len]) =
            w[m]'hmlt := by
          congr 1; exact (by omega : pre.length + p.length = m)
        rw [List.getElem_append_right (by omega)] at h
        have hidx : pre.length + p.length - pre.length = p.length := by omega
        simp only [hidx, List.getElem_append_left (by simp : p.length < (p ++ [c]).length),
          List.getElem_append_right (le_refl _)] at h
        simpa [hc] using h.symm
      have hm_in : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt,
        by rw [htake_eq, List.foldl_append, hpre_zero]; exact hpt,
        by rw [dite_eq_left hmlt]; exact hwm⟩
      have := Finset.le_max' S m hm_in
      omega
    have htail_sr : ∀ p : Fin (2 * k) × Fin q,
        ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).1 =
          ((phaseDFA hk hq).run (basePairState k hk 1 (π1 p).1, (π1 p).2) tail).1 ∧
        ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).2.1 =
          ((phaseDFA hk hq).run (basePairState k hk 1 (π1 p).1, (π1 p).2) tail).2 := by
      intro p
      obtain ⟨h1, h2⟩ := hsim p
      have hrun_u : (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w =
          (expandedDFAUnreset hk hq).run (basePairState k hk 1 (π1 p).1, (π1 p).2, ⟨0, by omega⟩) tail := by
        have h := congrArg ((expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩)) hsplit.symm
        rw [CompleteDFA.run_append, hact1 p] at h
        exact h
      rw [hrun_u] at h1 h2
      have hph := expandedDFAUnreset_eq_phase_of_no_hitW hk hq
        (basePairState k hk 1 (π1 p).1, (π1 p).2, ⟨0, by omega⟩) tail hno_tail
      exact ⟨h1.trans hph.1, h2.trans hph.2⟩
    have htstab : ∀ p : Fin (2 * k) × Fin q,
        ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) tail).1 ∈ basePairSet hk 1 := fun p => by
      have hm := (mem_expandedE_iff hk hq _).mp (hstab (π1⁻¹ p))
      rw [(htail_sr (π1⁻¹ p)).1, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hm
      exact hm.1
    have htinj : Function.Injective (fun p : Fin (2 * k) × Fin q =>
        (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) tail) := fun a b hab => by
      have hwa : (expandedDFA hk hq).run (basePairState k hk 1 (π1⁻¹ a).1, (π1⁻¹ a).2, ⟨0, by omega⟩) w =
          (expandedDFA hk hq).run (basePairState k hk 1 (π1⁻¹ b).1, (π1⁻¹ b).2, ⟨0, by omega⟩) w := by
        have hma := (mem_expandedE_iff hk hq _).mp (hstab (π1⁻¹ a))
        have hmb := (mem_expandedE_iff hk hq _).mp (hstab (π1⁻¹ b))
        have hsr_a := htail_sr (π1⁻¹ a)
        have hsr_b := htail_sr (π1⁻¹ b)
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hsr_a hsr_b
        exact Prod.ext (hsr_a.1.trans ((congrArg Prod.fst hab).trans hsr_b.1.symm))
          (Prod.ext (hsr_a.2.trans ((congrArg Prod.snd hab).trans hsr_b.2.symm))
            (Fin.ext (hma.2.trans hmb.2.symm)))
      exact (π1⁻¹).injective (hinj hwa)
    obtain ⟨π2, hs2, hact2⟩ := htail_even tail htstab htinj
    refine ⟨π2 * π1, by rw [map_mul, hs2, hs1, mul_one], fun p => ?_⟩
    have hm := (mem_expandedE_iff hk hq _).mp (hstab p)
    have hsr := htail_sr p
    rw [hact2 (π1 p)] at hsr
    exact Prod.ext hsr.1 (Prod.ext hsr.2 (Fin.ext hm.2))
  · push Not at hhit
    have hno : ∀ p c, p ++ [c] <+: w → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
      intro p c hp ⟨hpf, hc⟩
      obtain ⟨z, hz⟩ := hp
      have hplen : p.length < w.length := by
        have := congrArg List.length hz; simp at this; omega
      have htake : w.take p.length = p := by
        rw [← hz, List.append_assoc, List.take_left]
      have hwp : w[p.length]'hplen = c := by
        have h : (p ++ [c] ++ z)[p.length]'(by simp) = w[p.length]'hplen := by congr 1
        simp only [List.getElem_append_left (by simp : p.length < (p ++ [c]).length),
          List.getElem_append_right (le_refl _)] at h
        simpa using h.symm
      have hf := hhit p.length hplen (by rwa [htake])
      rw [dite_eq_left hplen] at hf
      exact hf (by rw [hwp, hc])
    have hsr : ∀ p : Fin (2 * k) × Fin q,
        ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).1 =
          ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) w).1 ∧
        ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).2.1 =
          ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) w).2 := fun p =>
      expandedDFA_eq_phase_of_no_hitW_zero hk hq _ _ w hno
    have htstab : ∀ p : Fin (2 * k) × Fin q,
        ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) w).1 ∈ basePairSet hk 1 := fun p => by
      have hm := (mem_expandedE_iff hk hq _).mp (hstab p)
      exact (hsr p).1 ▸ hm.1
    have htinj : Function.Injective (fun p : Fin (2 * k) × Fin q =>
        (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) w) := fun a b hab => by
      have hma := (mem_expandedE_iff hk hq _).mp (hstab a)
      have hmb := (mem_expandedE_iff hk hq _).mp (hstab b)
      exact hinj (Prod.ext ((hsr a).1.trans ((congrArg Prod.fst hab).trans (hsr b).1.symm))
        (Prod.ext ((hsr a).2.trans ((congrArg Prod.snd hab).trans (hsr b).2.symm))
          (Fin.ext (hma.2.trans hmb.2.symm))))
    obtain ⟨π, hs, hact⟩ := htail_even w htstab htinj
    refine ⟨π, hs, fun p => ?_⟩
    have hm := (mem_expandedE_iff hk hq _).mp (hstab p)
    have h := hsr p; rw [hact p] at h
    exact Prod.ext h.1 (Prod.ext h.2 (Fin.ext hm.2))

/-- **§12.2 Minimal image theorem**: `expandedE hk hq` is a minimal image of `expandedDFA hk hq`,
of cardinality `2 * k * q`! -/
theorem expandedDFA_minImage_E {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q) :
    IsMinImage (expandedDFA hk hq) (expandedE hk hq) := by
  let wL := List.replicate (2 * q) (1 : Fin 2) ++ mulL q
  refine ⟨⟨wL, expandedDFA_image_b2q_mulL hk hodd hq⟩, fun w => ?_⟩
  suffices hbij : (dfaImage (expandedDFA hk hq) (expandedE hk hq) (w ++ wL)).card = (expandedE hk hq).card by
    have h1 : (dfaImage (expandedDFA hk hq) (expandedE hk hq) (w ++ wL)).card ≤
        (dfaImage (expandedDFA hk hq) (expandedE hk hq) w).card := by
      rw [dfaImage_append]; exact Finset.card_image_le
    have h2 : (dfaImage (expandedDFA hk hq) (expandedE hk hq) w).card ≤
        (dfaImage (expandedDFA hk hq) Finset.univ w).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
    omega
  have hinj_wL : Function.Injective (fun st : {x // x ∈ expandedE hk hq} =>
      (expandedDFA hk hq).run st.1 (w ++ wL)) := by
    have hsample_inj : ∀ (tail : List (Fin 2)),
        (∀ r : Fin q, sampleWord q r.val tail = [] ∨ ∃ u', sampleWord q r.val tail = u' ++ [1]) →
        Function.Injective (fun p : Fin (2 * k) × Fin q =>
          (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) tail) := by
      intro tail hend a b hab
      dsimp only at hab
      rw [phaseDFA_run_eq_sampleWord, phaseDFA_run_eq_sampleWord] at hab
      have hr : a.2 = b.2 := by
        have h1 : (a.2.val + tail.length) % q = (b.2.val + tail.length) % q :=
          congrArg (fun x => x.2.val) hab
        have hsh : phaseShiftPerm k q (by omega) tail.length a =
            phaseShiftPerm k q (by omega) tail.length (a.1, b.2) := Prod.ext rfl (Fin.ext h1)
        have hsh' := (phaseShiftPerm k q (by omega) tail.length).injective hsh
        simpa using congrArg Prod.snd hsh'
      obtain ⟨p', σ, _, hact⟩ := baseDFA_run_pair_even hk hodd (sampleWord q b.2.val tail) (hend b.2) 1
      have hs := congrArg Prod.fst hab
      rw [hr, hact a.1, hact b.1] at hs
      exact Prod.ext (σ.injective (basePairState_injective hk p' hs)) hr
    have hrun_b2q_mulL_inj : ∀ (u : List (Fin 2)),
        Function.Injective (fun p : Fin (2 * k) × Fin q =>
          let st := (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) (u ++ wL)
          (st.1, st.2.1)) := by
      intro u
      let full := u ++ wL
      have hsample_ends_b : ∀ (tail : List (Fin 2)),
          mulL q <:+ tail →
          ∀ r : Fin q, sampleWord q r.val tail = [] ∨ ∃ u', sampleWord q r.val tail = u' ++ [1] := by
        intro tail ⟨z, hz⟩ r
        rw [← hz, sampleWord_append r.isLt, sampleWord_mulL hq (Nat.mod_lt _ (by omega))]
        exact Or.inr ⟨sampleWord q r.val z ++ [1, 0, 0, 0, 0, 0, 1], by simp⟩
      have hno_hit_after_u : ∀ (m : ℕ) (hm : m < full.length),
          (full.take m).foldl (wNext q) 0 = 11 * q - 1 →
          m < (u ++ List.replicate (2 * q) 1).length := by
        intro m hm hfold
        by_contra hge; push Not at hge
        have h1 : full = (u ++ List.replicate (2 * q) 1) ++ mulL q := by
          dsimp [full, wL]; rw [List.append_assoc]
        have ht0_zero : (u ++ List.replicate (2 * q) 1).foldl (wNext q) 0 = 0 := by
          rw [List.foldl_append]
          refine wNext_zero_after_b2q hq _ ?_
          have hlt : ∀ (v : List (Fin 2)) (s : ℕ), s < 11 * q → v.foldl (wNext q) s < 11 * q := fun v => by
            induction v with
            | nil => intro s hs; exact hs
            | cons c v ihv => intro s hs; exact ihv _ (wNext_lt hq hs c)
          exact hlt u 0 (by omega)
        have h2 : full.take m = (u ++ List.replicate (2 * q) 1) ++
            (mulL q).take (m - (u ++ List.replicate (2 * q) 1).length) := by
          conv_lhs => rw [h1]
          rw [List.take_append, List.take_of_length_le hge]
        have hlt9 : ((mulL q).take (m - (u ++ List.replicate (2 * q) 1).length)).foldl (wNext q) 0 < 9 * q :=
          wNext_lt_9q_of_no_7q_zeros hq (mulL q) (no_7q_zeros_mulL hq) _ (List.take_prefix _ _)
        rw [h2, List.foldl_append, ht0_zero] at hfold
        omega
      by_cases hhit : ∃ m : ℕ, m < full.length ∧
          (full.take m).foldl (wNext q) 0 = 11 * q - 1 ∧
          (if h : m < full.length then full[m]'h = 1 else False)
      · let S := (Finset.range full.length).filter (fun m =>
          (full.take m).foldl (wNext q) 0 = 11 * q - 1 ∧
            if h : m < full.length then full[m]'h = 1 else False)
        have hSne : S.Nonempty := by
          obtain ⟨m, hm1, hm2, hm3⟩ := hhit
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, hm2, hm3⟩⟩
        let mMax := S.max' hSne
        have hmMax := Finset.mem_filter.mp (Finset.max'_mem S hSne)
        have hm_lt : mMax < full.length := Finset.mem_range.mp hmMax.1
        have hm_eq : (full.take mMax).foldl (wNext q) 0 = 11 * q - 1 := hmMax.2.1
        have hm_c : full[mMax]'hm_lt = 1 := by
          have h := hmMax.2.2; rw [dite_eq_left hm_lt] at h; exact h
        have hm_before : mMax < (u ++ List.replicate (2 * q) 1).length :=
          hno_hit_after_u mMax hm_lt hm_eq
        let pre := full.take (mMax + 1)
        let tail := full.drop (mMax + 1)
        have hsplit : pre ++ tail = full := List.take_append_drop (mMax + 1) full
        have hpre_len : pre.length = mMax + 1 := by simp [pre]; omega
        have hpre_end : ∃ p0, pre = p0 ++ [1] ∧ p0.foldl (wNext q) 0 = 11 * q - 1 :=
          ⟨full.take mMax, by rw [show pre = full.take mMax ++ [full[mMax]'hm_lt] from List.take_succ_eq_append_getElem hm_lt, hm_c], hm_eq⟩
        obtain ⟨π1, _, hact1⟩ := expandedDFAUnreset_prefix_hitW_even hk hodd hq pre hpre_end
        have hpre_zero : pre.foldl (wNext q) 0 = 0 := by
          obtain ⟨p0, hp0, hpf⟩ := hpre_end
          rw [hp0, List.foldl_append, List.foldl_cons, List.foldl_nil, hpf, wNext_step_one hq (by omega)]
          split_ifs <;> omega
        have hno_tail : ∀ p c, p ++ [c] <+: tail → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
          intro p c hp ⟨hpt, hc⟩
          let m := mMax + 1 + p.length
          obtain ⟨z, hz⟩ := hp
          have hfull_eq : pre ++ (p ++ [c] ++ z) = full := by rw [hz, hsplit]
          have hmlt : m < full.length := by
            have := congrArg List.length hfull_eq
            simp only [List.length_append, List.length_singleton, hpre_len] at this; omega
          have htake_eq : full.take m = pre ++ p := by
            rw [← hfull_eq, List.take_append, hpre_len, List.take_of_length_le (by omega),
              show m - (mMax + 1) = p.length by omega, List.append_assoc, List.take_left]
          have hwm : full[m]'hmlt = 1 := by
            have h : (pre ++ (p ++ [c] ++ z))[pre.length + p.length]'(by simp [hpre_len]) =
                full[m]'hmlt := by
              congr 1; exact (by omega : pre.length + p.length = m)
            rw [List.getElem_append_right (by omega)] at h
            have hidx : pre.length + p.length - pre.length = p.length := by omega
            simp only [hidx, List.getElem_append_left (by simp : p.length < (p ++ [c]).length),
              List.getElem_append_right (le_refl _)] at h
            simpa [hc] using h.symm
          have hm_in : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlt,
            by rw [htake_eq, List.foldl_append, hpre_zero]; exact hpt,
            by rw [dite_eq_left hmlt]; exact hwm⟩
          have := Finset.le_max' S m hm_in
          omega
        have hmulL_tail : mulL q <:+ tail := by
          refine ⟨(u ++ List.replicate (2 * q) 1).drop (mMax + 1), ?_⟩
          have h1 : full = (u ++ List.replicate (2 * q) 1) ++ mulL q := by
            dsimp [full, wL]; rw [List.append_assoc]
          have hdrop : tail = List.drop (mMax + 1) ((u ++ List.replicate (2 * q) 1) ++ mulL q) :=
            congrArg (List.drop (mMax + 1)) h1
          rw [hdrop, List.drop_append_of_le_length (l₁ := u ++ List.replicate (2 * q) 1) (l₂ := mulL q) (by omega)]
        intro a b hab
        dsimp only at hab
        have hsr_a := expandedDFAUnreset_eq_phase_of_no_hitW hk hq
          (basePairState k hk 1 (π1 a).1, (π1 a).2, ⟨0, by omega⟩) tail hno_tail
        have hsr_b := expandedDFAUnreset_eq_phase_of_no_hitW hk hq
          (basePairState k hk 1 (π1 b).1, (π1 b).2, ⟨0, by omega⟩) tail hno_tail
        have ha : ((expandedDFAUnreset hk hq).run (basePairState k hk 1 a.1, a.2, ⟨0, by omega⟩) full).1 =
            ((phaseDFA hk hq).run (basePairState k hk 1 (π1 a).1, (π1 a).2) tail).1 ∧
            ((expandedDFAUnreset hk hq).run (basePairState k hk 1 a.1, a.2, ⟨0, by omega⟩) full).2.1 =
            ((phaseDFA hk hq).run (basePairState k hk 1 (π1 a).1, (π1 a).2) tail).2 := by
          rw [← hsplit, CompleteDFA.run_append, hact1 a]; exact hsr_a
        have hb : ((expandedDFAUnreset hk hq).run (basePairState k hk 1 b.1, b.2, ⟨0, by omega⟩) full).1 =
            ((phaseDFA hk hq).run (basePairState k hk 1 (π1 b).1, (π1 b).2) tail).1 ∧
            ((expandedDFAUnreset hk hq).run (basePairState k hk 1 b.1, b.2, ⟨0, by omega⟩) full).2.1 =
            ((phaseDFA hk hq).run (basePairState k hk 1 (π1 b).1, (π1 b).2) tail).2 := by
          rw [← hsplit, CompleteDFA.run_append, hact1 b]; exact hsr_b
        have hab' : (phaseDFA hk hq).run (basePairState k hk 1 (π1 a).1, (π1 a).2) tail =
            (phaseDFA hk hq).run (basePairState k hk 1 (π1 b).1, (π1 b).2) tail :=
          Prod.ext (ha.1.symm.trans ((congrArg Prod.fst hab).trans hb.1))
            (ha.2.symm.trans ((congrArg Prod.snd hab).trans hb.2))
        exact π1.injective (hsample_inj tail (hsample_ends_b tail hmulL_tail) hab')
      · push Not at hhit
        have hno : ∀ p c, p ++ [c] <+: full → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
          intro p c hp ⟨hpf, hc⟩
          obtain ⟨z, hz⟩ := hp
          have hplen : p.length < full.length := by
            have := congrArg List.length hz; simp at this; omega
          have htake : full.take p.length = p := by
            rw [← hz, List.append_assoc, List.take_left]
          have hwp : full[p.length]'hplen = c := by
            have h : (p ++ [c] ++ z)[p.length]'(by simp) = full[p.length]'hplen := by congr 1
            simp only [List.getElem_append_left (by simp : p.length < (p ++ [c]).length),
              List.getElem_append_right (le_refl _)] at h
            simpa using h.symm
          have hf := hhit p.length hplen (by rwa [htake])
          rw [dite_eq_left hplen] at hf
          exact hf (by rw [hwp, hc])
        have hmulL_full : mulL q <:+ full :=
          ⟨u ++ List.replicate (2 * q) 1, by dsimp [full, wL]; rw [List.append_assoc]⟩
        intro a b hab
        dsimp only at hab
        have hsr_a := expandedDFAUnreset_eq_phase_of_no_hitW hk hq
          (basePairState k hk 1 a.1, a.2, ⟨0, by omega⟩) full hno
        have hsr_b := expandedDFAUnreset_eq_phase_of_no_hitW hk hq
          (basePairState k hk 1 b.1, b.2, ⟨0, by omega⟩) full hno
        exact hsample_inj full (hsample_ends_b full hmulL_full)
          (Prod.ext (hsr_a.1.symm.trans ((congrArg Prod.fst hab).trans hsr_b.1))
            (hsr_a.2.symm.trans ((congrArg Prod.snd hab).trans hsr_b.2)))
    intro st₁ st₂ heq
    let p₁ := (expandedEEquiv hk hq).symm st₁
    let p₂ := (expandedEEquiv hk hq).symm st₂
    have h1 : (expandedEEquiv hk hq p₁).1 = st₁.1 := congrArg Subtype.val ((expandedEEquiv hk hq).apply_symm_apply st₁)
    have h2 : (expandedEEquiv hk hq p₂).1 = st₂.1 := congrArg Subtype.val ((expandedEEquiv hk hq).apply_symm_apply st₂)
    have hc₁ := expandedDFA_unreset_sim hk hodd hq (expandedCoupled_zero hk hq (basePairState k hk 1 p₁.1) p₁.2) (w ++ wL)
    have hc₂ := expandedDFA_unreset_sim hk hodd hq (expandedCoupled_zero hk hq (basePairState k hk 1 p₂.1) p₂.2) (w ++ wL)
    have heq' : (expandedDFA hk hq).run (basePairState k hk 1 p₁.1, p₁.2, ⟨0, by omega⟩) (w ++ wL) =
        (expandedDFA hk hq).run (basePairState k hk 1 p₂.1, p₂.2, ⟨0, by omega⟩) (w ++ wL) := by
      rw [← expandedEEquiv_val hk hq p₁, ← expandedEEquiv_val hk hq p₂, h1, h2]
      exact heq
    have hpair : p₁ = p₂ := hrun_b2q_mulL_inj w (Prod.ext
      (hc₁.1.symm.trans ((congrArg Prod.fst heq').trans hc₂.1))
      (hc₁.2.1.symm.trans ((congrArg (fun x => x.2.1) heq').trans hc₂.2.1)))
    exact (expandedEEquiv hk hq).symm.injective hpair
  rw [show dfaImage (expandedDFA hk hq) (expandedE hk hq) (w ++ wL) =
      (expandedE hk hq).attach.image (fun st => (expandedDFA hk hq).run st.1 (w ++ wL)) by
        ext x; simp [dfaImage]]
  rw [Finset.card_image_of_injective _ hinj_wL, Finset.card_attach]

/-- Group isomorphism `Perm α ≃* Perm β` induced by a bijection `e : α ≃ β`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toFun := e.permCongr
  invFun := e.symm.permCongr
  left_inv g := by ext x; simp [Equiv.permCongr_apply]
  right_inv g := by ext x; simp [Equiv.permCongr_apply]
  map_mul' g h := by ext x; simp [Equiv.permCongr_apply]

/-- The Suschkewitch group of `expandedDFA hk hq` transported to `Fin (2 * k) × Fin q`. -/
noncomputable def expandedProdGroup {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q) :
    Subgroup (Perm (Fin (2 * k) × Fin q)) :=
  (dfaGroup (expandedDFA hk hq) (expandedE hk hq) (expandedDFA_minImage_E hk hodd hq)).map
    (permCongrMulEquiv (expandedEEquiv hk hq).symm).toMonoidHom

/-- The Suschkewitch group of `expandedDFA hk hq` transported to `Fin (2 * k * q)`. -/
noncomputable def expandedConjGroup {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q) :
    Subgroup (Perm (Fin (2 * k * q))) :=
  (expandedProdGroup hk hodd hq).map (permCongrMulEquiv finProdFinEquiv).toMonoidHom

theorem mem_expandedProdGroup_of_word {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (w : List (Fin 2)) (π : Perm (Fin (2 * k) × Fin q))
    (hact : ∀ p : Fin (2 * k) × Fin q,
      (expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w =
        (basePairState k hk 1 (π p).1, (π p).2, ⟨0, by omega⟩)) :
    π ∈ expandedProdGroup hk hodd hq := by
  let g : Perm {st : ExpandedState k q // st ∈ expandedE hk hq} :=
    (expandedEEquiv hk hq).permCongr π
  have hg : g ∈ dfaGroup (expandedDFA hk hq) (expandedE hk hq) (expandedDFA_minImage_E hk hodd hq) := by
    refine ⟨w, fun x => ?_⟩
    let p := (expandedEEquiv hk hq).symm x
    have hx : expandedEEquiv hk hq p = x := (expandedEEquiv hk hq).apply_symm_apply x
    rw [← hx]
    have hg_eq : g (expandedEEquiv hk hq p) = expandedEEquiv hk hq (π p) := by
      simp [g]
    rw [hg_eq]
    exact hact p
  refine ⟨g, hg, ?_⟩
  ext p
  · change (((permCongrMulEquiv (expandedEEquiv hk hq).symm) g) p).1.val = (π p).1.val
    simp [permCongrMulEquiv, g, Equiv.permCongr_apply]
  · change (((permCongrMulEquiv (expandedEEquiv hk hq).symm) g) p).2.val = (π p).2.val
    simp [permCongrMulEquiv, g, Equiv.permCongr_apply]

/-- Every element of `expandedProdGroup hk hodd hq` is an **even** permutation! -/
theorem expandedProdGroup_le_alternating {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q) :
    expandedProdGroup hk hodd hq ≤ alternatingGroup (Fin (2 * k) × Fin q) := by
  rintro π ⟨g, ⟨w, hw⟩, rfl⟩
  rw [mem_alternatingGroup]
  have hstab : ∀ p : Fin (2 * k) × Fin q,
      (expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w ∈ expandedE hk hq := fun p => by
    have := hw (expandedEEquiv hk hq p)
    rw [expandedEEquiv_val] at this
    rw [this]; exact (g (expandedEEquiv hk hq p)).2
  have hinj : Function.Injective (fun p : Fin (2 * k) × Fin q =>
      (expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w) := fun a b hab => by
    have ha := hw (expandedEEquiv hk hq a)
    have hb := hw (expandedEEquiv hk hq b)
    rw [expandedEEquiv_val] at ha hb
    have hgab : g (expandedEEquiv hk hq a) = g (expandedEEquiv hk hq b) :=
      Subtype.ext (ha.symm.trans (hab.trans hb))
    exact (expandedEEquiv hk hq).injective (g.injective hgab)
  obtain ⟨π', hs', hact⟩ := expandedDFA_word_even_on_E hk hodd hq w hstab hinj
  have heq : (permCongrMulEquiv (expandedEEquiv hk hq).symm).toMonoidHom g = π' := by
    ext p
    · have h1 := hact p
      have h2 := hw (expandedEEquiv hk hq p)
      rw [expandedEEquiv_val] at h2
      have h4 : expandedEEquiv hk hq (π' p) = g (expandedEEquiv hk hq p) := Subtype.ext (h1.symm.trans h2)
      have h5 := congrArg (expandedEEquiv hk hq).symm h4
      rw [Equiv.symm_apply_apply] at h5
      exact congrArg (fun x => x.1.val) h5.symm
    · have h1 := hact p
      have h2 := hw (expandedEEquiv hk hq p)
      rw [expandedEEquiv_val] at h2
      have h4 : expandedEEquiv hk hq (π' p) = g (expandedEEquiv hk hq p) := Subtype.ext (h1.symm.trans h2)
      have h5 := congrArg (expandedEEquiv hk hq).symm h4
      rw [Equiv.symm_apply_apply] at h5
      exact congrArg (fun x => x.2.val) h5.symm
  rw [heq]; exact hs'

/-! ### Part 5: Exact identification `expandedConjGroup = Alt_{2kq}` and corollary (§12.3) -/

private theorem sign_permCongr' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (g : Perm α) : Perm.sign (e.permCongr g) = Perm.sign g := by
  induction g using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul q a b hab ih =>
    have heq : e.permCongr (Equiv.swap a b * q) = Equiv.swap (e a) (e b) * e.permCongr q := by
      ext x; simp only [Equiv.permCongr_apply, Perm.mul_apply]
      by_cases ha : e (q (e.symm x)) = e a
      · rw [e.injective ha, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hb : e (q (e.symm x)) = e b
        · rw [e.injective hb, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (congrArg e h)) (fun h => hb (congrArg e h)),
            Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [heq, map_mul, map_mul, Perm.sign_swap (fun h => hab (e.injective h)), Perm.sign_swap hab, ih]

private theorem shiftPerm_mul' {k : ℕ} (hk : 0 < k) (r s : ℕ) :
    shiftPerm k r hk * shiftPerm k s hk = shiftPerm k (r + s) hk := by
  ext x; change ((x.val + s) % k + r) % k = (x.val + (r + s)) % k
  rw [Nat.mod_add_mod]; congr 1; omega

private theorem shiftPerm_conj_swap' {k : ℕ} (hk : 0 < k) (r : ℕ) (a b : Fin k) :
    shiftPerm k r hk * Equiv.swap a b * (shiftPerm k r hk)⁻¹ =
      Equiv.swap (shiftPerm k r hk a) (shiftPerm k r hk b) := by
  ext x; rw [Perm.mul_apply, Perm.mul_apply]
  by_cases ha : (shiftPerm k r hk)⁻¹ x = a
  · have hx : x = shiftPerm k r hk a := by rw [← ha, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [ha, hx, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hb : (shiftPerm k r hk)⁻¹ x = b
    · have hx : x = shiftPerm k r hk b := by rw [← hb, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rw [hb, hx, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hxa : x ≠ shiftPerm k r hk a := fun hx => ha (by rw [hx, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      have hxb : x ≠ shiftPerm k r hk b := fun hx => hb (by rw [hx, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hxa hxb,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]

private theorem perm_fin_top_of_adj_swaps' {k : ℕ} (H : Subgroup (Perm (Fin k)))
    (hadj : ∀ r : ℕ, (hr : r + 1 < k) → Equiv.swap (⟨r, by omega⟩ : Fin k) ⟨r + 1, hr⟩ ∈ H) :
    H = ⊤ := by
  have hlt_swap : ∀ (d i : ℕ) (hid : i + d < k), 0 < d →
      Equiv.swap (⟨i, by omega⟩ : Fin k) ⟨i + d, hid⟩ ∈ H := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro i hid _
      by_cases hd0 : d = 0
      · subst hd0; exact hadj i hid
      · have h1 := ih i (by omega) (by omega)
        have h2 := hadj (i + d) (by omega)
        have hconj : Equiv.swap (⟨i + d, by omega⟩ : Fin k) ⟨i + d + 1, by omega⟩ *
            Equiv.swap (⟨i, by omega⟩ : Fin k) ⟨i + d, by omega⟩ *
            Equiv.swap (⟨i + d, by omega⟩ : Fin k) ⟨i + d + 1, by omega⟩ =
            Equiv.swap (⟨i, by omega⟩ : Fin k) ⟨i + (d + 1), hid⟩ := by
          ext x; rw [Perm.mul_apply, Perm.mul_apply]
          have hne1 : (⟨i, by omega⟩ : Fin k) ≠ ⟨i + d, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨i, by omega⟩ : Fin k) ≠ ⟨i + (d + 1), hid⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne3 : (⟨i + d, by omega⟩ : Fin k) ≠ ⟨i + (d + 1), hid⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have heq_last : (⟨i + d + 1, by omega⟩ : Fin k) = ⟨i + (d + 1), hid⟩ := Fin.ext (by dsimp; omega)
          rw [heq_last]
          by_cases hx1 : x = ⟨i, by omega⟩
          · rw [hx1, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hx2 : x = ⟨i + (d + 1), hid⟩
            · rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]
            · by_cases hx3 : x = ⟨i + d, by omega⟩
              · rw [hx3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne2.symm hne3.symm, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1.symm hne3]
              · rw [Equiv.swap_apply_of_ne_of_ne hx3 hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx3, Equiv.swap_apply_of_ne_of_ne hx3 hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        rw [← hconj]; exact H.mul_mem (H.mul_mem h2 h1) h2
  have hall_swap : ∀ a b : Fin k, Equiv.swap a b ∈ H := fun a b => by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · have hb : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
      have := hlt_swap (b.val - a.val) a.val (by have := b.isLt; omega) (by omega)
      rwa [show (⟨a.val, a.isLt⟩ : Fin k) = a from rfl, hb] at this
    · rw [Fin.ext heq, Equiv.swap_self]; exact H.one_mem
    · rw [Equiv.swap_comm]
      have ha : (⟨b.val + (a.val - b.val), by have := a.isLt; omega⟩ : Fin k) = a := Fin.ext (by dsimp; omega)
      have := hlt_swap (a.val - b.val) b.val (by have := a.isLt; omega) (by omega)
      rwa [show (⟨b.val, b.isLt⟩ : Fin k) = b from rfl, ha] at this
  exact eq_top_iff.mpr fun p _ => by
    suffices h : ∀ q : Perm (Fin k), q ∈ H from h p
    intro q
    induction q using Equiv.Perm.swap_induction_on with
    | one => exact H.one_mem
    | swap_mul q a b _ ih => exact H.mul_mem (hall_swap a b) ih

/-! #### Zero-run separation helpers -/

private theorem not_zero_infix_append_one_sep {M : ℕ} (_hM : 0 < M)
    {l₁ l₂ : List (Fin 2)}
    (h₁ : ¬ List.replicate M (0 : Fin 2) <:+: l₁)
    (h₂ : ¬ List.replicate M (0 : Fin 2) <:+: l₂) :
    ¬ List.replicate M (0 : Fin 2) <:+: l₁ ++ [1] ++ l₂ := by
  rintro ⟨p, s, hps⟩
  by_cases hle : p.length + M ≤ l₁.length
  · apply h₁
    refine ⟨p, s.take (l₁.length - (p.length + M)), ?_⟩
    have h1 := congrArg (List.take l₁.length) hps
    have hrhs : (l₁ ++ [1] ++ l₂).take l₁.length = l₁ := by
      rw [List.append_assoc, List.take_left]
    have h2 : (p ++ List.replicate M 0 ++ s).take l₁.length =
        p ++ List.replicate M 0 ++ s.take (l₁.length - (p.length + M)) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]
      simp [List.length_append, List.length_replicate]
    rw [hrhs, h2] at h1
    exact h1
  · by_cases hgt : l₁.length < p.length
    · apply h₂
      refine ⟨p.drop (l₁.length + 1), s, ?_⟩
      have h1 := congrArg (List.drop (l₁.length + 1)) hps
      have hrhs : (l₁ ++ [1] ++ l₂).drop (l₁.length + 1) = l₂ := by
        rw [List.drop_left' (by simp)]
      have hlhs : (p ++ List.replicate M 0 ++ s).drop (l₁.length + 1) =
          p.drop (l₁.length + 1) ++ List.replicate M 0 ++ s := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
      rw [hrhs, hlhs] at h1; exact h1
    · have hidx_lt_l : l₁.length < (l₁ ++ [1] ++ l₂).length := by simp
      have hidx_lt_p : l₁.length < (p ++ List.replicate M 0 ++ s).length := by rw [hps]; exact hidx_lt_l
      have hget : (p ++ List.replicate M 0 ++ s)[l₁.length]'hidx_lt_p =
          (l₁ ++ [1] ++ l₂)[l₁.length]'hidx_lt_l := by congr 1
      have hgetR : (l₁ ++ [1] ++ l₂)[l₁.length]'hidx_lt_l = 1 := by
        rw [List.getElem_append_left (by simp : l₁.length < (l₁ ++ [1]).length),
          List.getElem_append_right (le_refl _)]; simp
      have hgetL : (p ++ List.replicate M 0 ++ s)[l₁.length]'hidx_lt_p = 0 := by
        rw [List.getElem_append_left (by simp; omega : l₁.length < (p ++ List.replicate M 0).length),
          List.getElem_append_right (by omega)]; simp
      rw [hgetL, hgetR] at hget
      exact (by decide : (0 : Fin 2) ≠ 1) hget

private theorem not_zero_infix_replicate_zero {M m : ℕ} (hm : m < M) :
    ¬ List.replicate M (0 : Fin 2) <:+: List.replicate m (0 : Fin 2) := by
  rintro ⟨p, s, hps⟩
  have := congrArg List.length hps
  simp at this; omega

private theorem not_zero_infix_replicate_one {M m : ℕ} (hM : 0 < M) :
    ¬ List.replicate M (0 : Fin 2) <:+: List.replicate m (1 : Fin 2) := by
  rintro ⟨p, s, hps⟩
  have := congrArg (List.count (0 : Fin 2)) hps
  simp [List.count_replicate, show ((1 : Fin 2) == 0) = false by decide] at this; omega

private theorem not_zero_infix_append_one_left {M : ℕ} (hM : 0 < M) {l : List (Fin 2)}
    (hl : ¬ List.replicate M (0 : Fin 2) <:+: l) :
    ¬ List.replicate M (0 : Fin 2) <:+: [1] ++ l := by
  have := not_zero_infix_append_one_sep hM (l₁ := []) (l₂ := l)
    (by rintro ⟨p, s, hps⟩; have := congrArg List.length hps; simp at this; omega) hl
  simpa using this

private theorem not_zero_infix_append_one_right {M : ℕ} (hM : 0 < M) {l : List (Fin 2)}
    (hl : ¬ List.replicate M (0 : Fin 2) <:+: l) :
    ¬ List.replicate M (0 : Fin 2) <:+: l ++ [1] := by
  have := not_zero_infix_append_one_sep hM (l₁ := l) (l₂ := []) hl
    (by rintro ⟨p, s, hps⟩; have := congrArg List.length hps; simp at this; omega)
  simpa using this

/-! #### Base-automaton words `baseY k j` and general `expandedProdGroup` membership -/

private theorem baseDFA_run_replicate_one {k : ℕ} (hk : 3 ≤ k) (i m : ℕ) (hi : i < 4 * k) :
    (baseDFA hk .simple).run ⟨i, hi, 0, baseTimeout_pos hi⟩ (List.replicate m 1) =
      ⟨(i + m) % (4 * k), Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ := by
  induction m generalizing i with
  | zero => exact BaseState.ext (by change i = (i + 0) % (4 * k); simp [Nat.mod_eq_of_lt hi]) rfl
  | succ m ih =>
    rw [List.replicate_succ, CompleteDFA.run]
    have hstep : (baseDFA hk .simple).step ⟨i, hi, 0, baseTimeout_pos hi⟩ 1 =
        ⟨(i + 1) % (4 * k), Nat.mod_lt _ (by omega), 0, baseTimeout_pos (Nat.mod_lt _ (by omega))⟩ := by
      refine BaseState.ext ?_ rfl
      change baseH k .simple i 0 = (i + 1) % (4 * k)
      rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
    rw [hstep, ih ((i + 1) % (4 * k)) (Nat.mod_lt _ (by omega))]
    exact BaseState.ext (by dsimp only; rw [Nat.mod_add_mod]; congr 1; omega) rfl

/-- The §12.3 generator word `Y_j = b^{4k-1} a^j b^2` for `baseDFA hk .simple`. -/
def baseY (k j : ℕ) : List (Fin 2) :=
  List.replicate (4 * k - 1) 1 ++ List.replicate j 0 ++ [1, 1]

private theorem baseDFA_run_baseY {k : ℕ} (hk : 3 ≤ k) (j : ℕ) (σ : Perm (Fin (2 * k)))
    (hact : ∀ t : Fin (2 * k), baseH k .simple (basePairVal k 0 t) j = basePairVal k 0 (σ t))
    (t : Fin (2 * k)) :
    (baseDFA hk .simple).run (basePairState k hk 1 t) (baseY k j) =
      basePairState k hk 1 ((bEquiv k hk).permCongr σ t) := by
  have hsplit : baseY k j = List.replicate (4 * k - 1) 1 ++ (List.replicate j 0 ++ [1]) ++ [1] := by
    simp [baseY, List.append_assoc]
  rw [hsplit, CompleteDFA.run_append, CompleteDFA.run_append]
  have hstep1 : (baseDFA hk .simple).run (basePairState k hk 1 t) (List.replicate (4 * k - 1) 1) =
      basePairState k hk 0 ((bEquiv k hk)⁻¹ t) := by
    dsimp only [basePairState]
    rw [baseDFA_run_replicate_one hk (basePairVal k 1 t) (4 * k - 1) (basePairVal_lt 1 t)]
    refine BaseState.ext ?_ rfl
    dsimp only
    have hadd := basePairVal_add_one hk ((bEquiv k hk)⁻¹ t)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hadd
    rw [← hadd, Nat.mod_add_mod]
    have hlt := basePairVal_lt (k := k) 0 ((bEquiv k hk)⁻¹ t)
    have hsymm : (bEquiv k hk).symm t = (bEquiv k hk)⁻¹ t := rfl
    rw [hsymm, show basePairVal k 0 ((bEquiv k hk)⁻¹ t) + 1 + (4 * k - 1) =
      basePairVal k 0 ((bEquiv k hk)⁻¹ t) + 4 * k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  rw [hstep1]
  dsimp only [basePairState]
  rw [baseDFA_run_a_b hk .simple _ j (basePairVal_lt 0 _)]
  have hstep2 : (⟨baseH k .simple (basePairVal k 0 ((bEquiv k hk)⁻¹ t)) j,
      baseH_lt hk .simple _ j, 0, baseTimeout_pos (baseH_lt hk .simple _ j)⟩ : BaseState k) =
      basePairState k hk 0 (σ ((bEquiv k hk)⁻¹ t)) := BaseState.ext (hact _) rfl
  rw [hstep2]
  have hstep3 : (baseDFA hk .simple).run (basePairState k hk 0 (σ ((bEquiv k hk)⁻¹ t))) [1] =
      basePairState k hk 1 (bEquiv k hk (σ ((bEquiv k hk)⁻¹ t))) := by
    have := baseDFA_run_replicate_one hk (basePairVal k 0 (σ ((bEquiv k hk)⁻¹ t))) 1 (basePairVal_lt 0 _)
    refine this.trans (BaseState.ext ?_ rfl)
    exact basePairVal_add_one hk _
  exact hstep3

private theorem expandedProdGroup_of_no_hitW_ends_b2q {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (w : List (Fin 2)) (hno7 : ¬ List.replicate (7 * q) (0 : Fin 2) <:+: w)
    (hb2q : ∃ u, w = u ++ List.replicate (2 * q) 1)
    (σ : Fin q → Perm (Fin (2 * k)))
    (hact : ∀ (r : Fin q) (t : Fin (2 * k)),
      (baseDFA hk .simple).run (basePairState k hk 1 t) (sampleWord q r.val w) =
        basePairState k hk 1 (σ r t)) :
    phaseShiftPerm k q (by omega) w.length * fiberPerm σ ∈ expandedProdGroup hk hodd hq := by
  have hno_hit : ∀ p c, p ++ [c] <+: w → ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) :=
    fun p c hp ⟨ht, _⟩ => by
      have := wNext_lt_9q_of_no_7q_zeros hq w hno7 p ((List.prefix_append p [c]).trans hp)
      omega
  refine mem_expandedProdGroup_of_word hk hodd hq w _ fun p => ?_
  have hph := expandedDFA_eq_phase_of_no_hitW_zero hk hq (basePairState k hk 1 p.1) p.2 w hno_hit
  have htrd : ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) w).2.2 = ⟨0, by omega⟩ := by
    obtain ⟨u, rfl⟩ := hb2q
    exact Fin.ext (expandedDFA_trd_zero_of_ends_in_b2q hk hq _ u)
  have hrun := phaseDFA_run_eq_sampleWord hk hq (basePairState k hk 1 p.1) p.2 w
  rw [hact p.2 p.1] at hrun
  exact Prod.ext (hph.1.trans (congrArg Prod.fst hrun))
    (Prod.ext (hph.2.trans (congrArg Prod.snd hrun)) htrd)

private theorem repWord_replicate (q m : ℕ) (c : Fin 2) :
    repWord q (List.replicate m c) = List.replicate (m * q) c := by
  induction m with
  | zero => simp [repWord]
  | succ m ih =>
    rw [List.replicate_succ, repWord_cons, ih, Nat.succ_mul, Nat.add_comm, List.replicate_add]

private theorem no_7q_zeros_repWord_baseY {k q j : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (hj : j ≤ 5) :
    ¬ List.replicate (7 * q) (0 : Fin 2) <:+: repWord q (baseY k j) := by
  have h2 : repWord q [(1 : Fin 2), 1] = [1] ++ List.replicate (2 * q - 1) 1 := by
    rw [repWord_cons, repWord_cons, repWord_nil, List.append_nil, ← List.replicate_add,
      show q + q = (2 * q - 1) + 1 by omega, List.replicate_succ]; rfl
  rw [baseY, repWord_append, repWord_append, repWord_replicate, repWord_replicate, h2]
  simp only [← List.append_assoc]
  refine not_zero_infix_append_one_sep (by omega) ?_ (not_zero_infix_replicate_one (by omega))
  have h1 : (4 * k - 1) * q = ((4 * k - 1) * q - 1) + 1 := by
    have : 1 ≤ (4 * k - 1) * q := Nat.mul_pos (by omega) (by omega); omega
  rw [h1, List.replicate_succ', List.append_assoc]
  simpa [List.append_assoc] using not_zero_infix_append_one_sep (by omega)
    (not_zero_infix_replicate_one (by omega)) (not_zero_infix_replicate_zero (by nlinarith))

private theorem diagPerm_baseY_mem {k q j : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (hj : j ≤ 5) (σ : Perm (Fin (2 * k)))
    (hact : ∀ t : Fin (2 * k), baseH k .simple (basePairVal k 0 t) j = basePairVal k 0 (σ t)) :
    diagPerm ((bEquiv k hk).permCongr σ) ∈ expandedProdGroup hk hodd hq := by
  have hb2q : ∃ u, repWord q (baseY k j) = u ++ List.replicate (2 * q) 1 := by
    refine ⟨repWord q (List.replicate (4 * k - 1) 1 ++ List.replicate j 0), ?_⟩
    rw [baseY, repWord_append, repWord_cons, repWord_cons, repWord_nil, List.append_nil,
      ← List.replicate_add, show q + q = 2 * q by ring]
  have hmem := expandedProdGroup_of_no_hitW_ends_b2q hk hodd hq (repWord q (baseY k j))
    (no_7q_zeros_repWord_baseY hk hq hj) hb2q (fun _ => (bEquiv k hk).permCongr σ) fun r t => by
      rw [sampleWord_repWord (by omega) r.isLt]
      exact baseDFA_run_baseY hk j σ hact t
  have hlen : (repWord q (baseY k j)).length % q = 0 := by
    rw [repWord_length]; exact Nat.mul_mod_right _ _
  have hsh1 : phaseShiftPerm k q (by omega) (repWord q (baseY k j)).length = 1 := by
    ext p
    · rfl
    · change (p.2.val + (repWord q (baseY k j)).length) % q = p.2.val
      rw [Nat.add_mod, hlen, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt p.2.isLt]
  rw [hsh1, one_mul] at hmem
  exact hmem

private theorem baseH_simple_action_3 {k : ℕ} (hk : 3 ≤ k) (t : Fin (2 * k)) :
    baseH k .simple (basePairVal k 0 t) 3 =
      basePairVal k 0 (blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) t) := by
  rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0, ite_eq_left (by omega)]
  by_cases ht : t.val < k
  · have hv := blockSamePerm_apply_lt (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) ht
    have hvlt : (blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) t).val < k := by
      rw [hv]; exact (shiftPerm k 1 (by omega) _).isLt
    unfold basePairVal; rw [ite_eq_left ht, ite_eq_left hvlt, hv]; dsimp [shiftPerm]
    have hdiv := Nat.div_add_mod (t.val + 1) k
    rw [show 4 * t.val + 0 + 3 + 1 = 4 * k * ((t.val + 1) / k) + (4 * ((t.val + 1) % k) + 0) by linarith,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val + 1) (by omega : 0 < k); omega), Nat.add_zero]
  · have hv := blockSamePerm_apply_ge (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) (by omega : k ≤ t.val)
    unfold basePairVal; rw [ite_eq_right ht, ite_eq_right (by omega), hv]; dsimp [shiftPerm]
    rw [show k + (t.val - k + 1) % k - k = (t.val - k + 1) % k by omega]
    have hdiv := Nat.div_add_mod (t.val - k + 1) k
    rw [show 4 * (t.val - k) + 3 + 3 + 1 = 4 * k * ((t.val - k + 1) / k) + (4 * ((t.val - k + 1) % k) + 3) by linarith,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (t.val - k + 1) (by omega : 0 < k); omega)]

private theorem baseH_simple_action_4 {k : ℕ} (hk : 3 ≤ k) (t : Fin (2 * k)) :
    baseH k .simple (basePairVal k 0 t) 4 =
      basePairVal k 0 (blockCrossPerm 1 (shiftPerm k 2 (by omega) * swapTPerm k hk) t) := by
  rw [baseH_eq_baseH0_of_ne_five _ _ _ _ (by omega), baseH0]
  simp only [show ¬ (4 ≤ 3) by omega, show ¬ (9 ≤ 4 ∧ 4 ≤ 11) by omega, show ¬ (14 ≤ 4) by omega, ite_false]
  by_cases ht : t.val < k
  · have hv := blockCrossPerm_apply_lt (1 : Perm (Fin k)) (shiftPerm k 2 (by omega) * swapTPerm k hk) ht
    unfold basePairVal; rw [ite_eq_left ht, ite_eq_right (by omega), hv]; dsimp
    rw [show k + t.val - k = t.val by omega]
    simp [baseTableRaw, show (4 * t.val) / 4 = t.val by omega, show (4 * t.val) % 4 = 0 by omega, Nat.mod_eq_of_lt ht]
  · have hv := blockCrossPerm_apply_ge (1 : Perm (Fin k)) (shiftPerm k 2 (by omega) * swapTPerm k hk) (by omega : k ≤ t.val)
    have hvlt : (blockCrossPerm (1 : Perm (Fin k)) (shiftPerm k 2 (by omega) * swapTPerm k hk) t).val < k := by
      rw [hv]; exact ((shiftPerm k 2 (by omega) * swapTPerm k hk) _).isLt
    unfold basePairVal; rw [ite_eq_right ht, ite_eq_left hvlt, hv]; dsimp [shiftPerm]
    have hst := swapTPerm_val hk ⟨t.val - k, by have := t.isLt; omega⟩
    simp [baseTableRaw, show (4 * (t.val - k) + 3) / 4 = t.val - k by omega,
      show (4 * (t.val - k) + 3) % 4 = 3 by omega, hst]

private theorem baseH_simple_action_5 {k : ℕ} (hk : 3 ≤ k) (t : Fin (2 * k)) :
    baseH k .simple (basePairVal k 0 t) 5 =
      basePairVal k 0 ((c3 (⟨k + 1, by omega⟩ : Fin (2 * k)) ⟨k + 2, by omega⟩ ⟨2, by omega⟩ *
        blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega))) t) := by
  let ρ : Perm (Fin (2 * k)) := c3 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ⟨2, by omega⟩
  have hρ_val : ∀ s : Fin (2 * k), basePairVal k 0 (ρ s) = baseRho .simple (basePairVal k 0 s) := fun s => by
    have hne1 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne3 : (⟨k + 2, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have h7eq : basePairVal k 0 ⟨k + 1, by omega⟩ = 7 := by
      unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
    have h11eq : basePairVal k 0 ⟨k + 2, by omega⟩ = 11 := by
      unfold basePairVal; dsimp only; rw [ite_eq_right (by omega)]; omega
    have h8eq : basePairVal k 0 ⟨2, by omega⟩ = 8 := by
      unfold basePairVal; dsimp only; rw [ite_eq_left (by omega)]; rfl
    by_cases h7 : s = ⟨k + 1, by omega⟩
    · rw [h7, c3_apply_first hne1 hne2 hne3, h11eq, h7eq]; rfl
    · by_cases h11 : s = ⟨k + 2, by omega⟩
      · rw [h11, c3_apply_second hne1 hne2 hne3, h8eq, h11eq]; rfl
      · by_cases h8 : s = ⟨2, by omega⟩
        · rw [h8, c3_apply_third hne1 hne2 hne3, h7eq, h8eq]; rfl
        · rw [c3_apply_of_ne h7 h11 h8]
          have hne7 : basePairVal k 0 s ≠ 7 := fun he => h7 (basePairVal_injective 0 (he.trans h7eq.symm))
          have hne11 : basePairVal k 0 s ≠ 11 := fun he => h11 (basePairVal_injective 0 (he.trans h11eq.symm))
          have hne8 : basePairVal k 0 s ≠ 8 := fun he => h8 (basePairVal_injective 0 (he.trans h8eq.symm))
          simp only [baseRho, hne7, hne11, hne8, ite_false]
  rw [baseH, ite_eq_left rfl, Perm.mul_apply, hρ_val]
  congr 1
  rw [baseH0]
  simp only [show ¬ (5 ≤ 3) by omega, show ¬ (9 ≤ 5 ∧ 5 ≤ 11) by omega, show ¬ (14 ≤ 5) by omega, ite_false]
  by_cases ht : t.val < k
  · have hv := blockSamePerm_apply_lt (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) ht
    have hvlt : (blockSamePerm (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) t).val < k := by
      rw [hv]; exact (shiftPerm k 1 (by omega) _).isLt
    unfold basePairVal; rw [ite_eq_left ht, ite_eq_left hvlt, hv]; dsimp [shiftPerm]
    simp [baseTableRaw, show (4 * t.val) / 4 = t.val by omega, show (4 * t.val) % 4 = 0 by omega]
  · have hv := blockSamePerm_apply_ge (shiftPerm k 1 (by omega)) (shiftPerm k 1 (by omega)) (by omega : k ≤ t.val)
    unfold basePairVal; rw [ite_eq_right ht, ite_eq_right (by omega), hv]; dsimp [shiftPerm]
    rw [show k + (t.val - k + 1) % k - k = (t.val - k + 1) % k by omega]
    simp [baseTableRaw, show (4 * (t.val - k) + 3) / 4 = t.val - k by omega, show (4 * (t.val - k) + 3) % 4 = 3 by omega]

/-! #### Diagonal `Alt_{2k}` inside `expandedProdGroup` -/

private theorem diagPerm_alt_mem_expandedProdGroup {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (τ : Perm (Fin (2 * k))) (hτ : τ ∈ alternatingGroup (Fin (2 * k))) :
    diagPerm τ ∈ expandedProdGroup hk hodd hq := by
  let G := expandedProdGroup hk hodd hq
  let H : Subgroup (Perm (Fin (2 * k))) :=
    { carrier := {g | diagPerm ((bEquiv k hk).permCongr g) ∈ G}
      one_mem' := by
        change diagPerm ((bEquiv k hk).permCongr 1) ∈ G
        have : diagPerm (k := k) (q := q) 1 = 1 := by ext p <;> rfl
        rw [show (bEquiv k hk).permCongr 1 = 1 from (permCongrMulEquiv (bEquiv k hk)).map_one, this]; exact G.one_mem
      mul_mem' := fun {a b} ha hb => by
        change diagPerm ((bEquiv k hk).permCongr (a * b)) ∈ G
        have hdm : ∀ x y : Perm (Fin (2 * k)), diagPerm (k := k) (q := q) (x * y) = diagPerm x * diagPerm y :=
          fun _ _ => by ext p <;> rfl
        rw [show (bEquiv k hk).permCongr (a * b) = (bEquiv k hk).permCongr a * (bEquiv k hk).permCongr b from
          (permCongrMulEquiv (bEquiv k hk)).map_mul a b, hdm]
        exact G.mul_mem ha hb
      inv_mem' := fun {a} ha => by
        change diagPerm ((bEquiv k hk).permCongr a⁻¹) ∈ G
        have hdi : ∀ x : Perm (Fin (2 * k)), diagPerm (k := k) (q := q) x⁻¹ = (diagPerm x)⁻¹ :=
          fun _ => by ext p <;> rfl
        rw [show (bEquiv k hk).permCongr a⁻¹ = ((bEquiv k hk).permCongr a)⁻¹ from
          (permCongrMulEquiv (bEquiv k hk)).map_inv a, hdi]
        exact G.inv_mem ha }
  let sh := fun r : ℕ => shiftPerm k r (by omega)
  let sT := swapTPerm k hk
  let σ3 : Perm (Fin (2 * k)) := blockSamePerm (sh 1) (sh 1)
  let σ4 : Perm (Fin (2 * k)) := blockCrossPerm 1 (sh 2 * sT)
  let ρ : Perm (Fin (2 * k)) := c3 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ⟨2, by omega⟩
  have hσ3 : σ3 ∈ H := diagPerm_baseY_mem hk hodd hq (j := 3) (by omega) σ3 (baseH_simple_action_3 hk)
  have hσ4 : σ4 ∈ H := diagPerm_baseY_mem hk hodd hq (j := 4) (by omega) σ4 (baseH_simple_action_4 hk)
  have hσ5 : ρ * σ3 ∈ H := diagPerm_baseY_mem hk hodd hq (j := 5) (by omega) (ρ * σ3) (baseH_simple_action_5 hk)
  have hρ : ρ ∈ H := by
    have : ρ = (ρ * σ3) * σ3⁻¹ := by group
    rw [this]; exact H.mul_mem hσ5 (H.inv_mem hσ3)
  -- Show `blockSamePerm f f ∈ H` for all `f` and `blockSamePerm 1 (c3 a b c) ∈ H`.
  have hσ3_pow : ∀ r : ℕ, σ3 ^ r = blockSamePerm (sh r) (sh r) := fun r => by
    induction r with
    | zero =>
      rw [pow_zero]; ext t
      by_cases h : t.val < k
      · rw [blockSamePerm_apply_lt _ _ h]; change t.val = (t.val + 0) % k; rw [Nat.add_zero, Nat.mod_eq_of_lt h]
      · rw [blockSamePerm_apply_ge _ _ (by omega)]
        change t.val = k + (t.val - k + 0) % k; rw [Nat.add_zero, Nat.mod_eq_of_lt (by have := t.isLt; omega)]; omega
    | succ r ih => rw [pow_succ', ih, blockSamePerm_mul, shiftPerm_mul', add_comm]
  have hsTsT : blockSamePerm sT sT ∈ H := by
    have h4sq : σ4 * σ4 = blockSamePerm (sh 2 * sT) (sh 2 * sT) := by
      dsimp [σ4]; rw [blockCrossPerm_mul_blockCrossPerm, mul_one, one_mul]
    have hcalc : (σ3 ^ 2)⁻¹ * (σ4 * σ4) = blockSamePerm sT sT := by
      rw [hσ3_pow 2, h4sq, blockSamePerm_inv, blockSamePerm_mul]; simp
    rw [← hcalc]; exact H.mul_mem (H.inv_mem (H.pow_mem hσ3 2)) (H.mul_mem hσ4 hσ4)
  let diagH : Subgroup (Perm (Fin k)) :=
    { carrier := {f | blockSamePerm f f ∈ H}
      one_mem' := by change blockSamePerm 1 1 ∈ H; rw [blockSamePerm_one]; exact H.one_mem
      mul_mem' := fun ha hb => by change blockSamePerm _ _ ∈ H; rw [← blockSamePerm_mul]; exact H.mul_mem ha hb
      inv_mem' := fun ha => by change blockSamePerm _ _ ∈ H; rw [← blockSamePerm_inv]; exact H.inv_mem ha }
  have hdiag_top : diagH = ⊤ := perm_fin_top_of_adj_swaps' diagH fun r hr => by
    change blockSamePerm (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) ∈ H
    have hconj : sh r * sT * (sh r)⁻¹ = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by
      rw [show sT = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ from rfl, shiftPerm_conj_swap']
      congr 1 <;> apply Fin.ext <;> dsimp [sh, shiftPerm]
      · rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show 1 + r = r + 1 by omega, Nat.mod_eq_of_lt hr]
    rw [← hconj, ← blockSamePerm_mul, ← blockSamePerm_mul, ← blockSamePerm_inv, ← hσ3_pow r]
    exact H.mul_mem (H.mul_mem (H.pow_mem hσ3 r) hsTsT) (H.inv_mem (H.pow_mem hσ3 r))
  have hdiag_mem : ∀ f : Perm (Fin k), blockSamePerm f f ∈ H := fun f =>
    (hdiag_top.symm ▸ Subgroup.mem_top f : f ∈ diagH)
  have hc3_right : blockSamePerm 1 (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) ∈ H := by
    have hσ4_inv : σ4⁻¹ = blockSamePerm 1 (sh 2 * sT)⁻¹ * blockSwapPerm k := by
      dsimp [σ4, blockCrossPerm]; rw [mul_inv_rev, blockSamePerm_inv, blockSwapPerm_inv, inv_one]
    have hcom : σ4⁻¹ * σ3 * σ4 * σ3⁻¹ = blockSamePerm 1 (sT * sh 1 * sT * (sh 1)⁻¹) := by
      rw [hσ4_inv]; dsimp [σ4, σ3, blockCrossPerm]
      have h1 : blockSamePerm 1 (sh 2 * sT)⁻¹ * blockSwapPerm k * blockSamePerm (sh 1) (sh 1) *
          (blockSwapPerm k * blockSamePerm 1 (sh 2 * sT)) =
          blockSamePerm 1 (sh 2 * sT)⁻¹ * (blockSwapPerm k * blockSamePerm (sh 1) (sh 1) * blockSwapPerm k) *
          blockSamePerm 1 (sh 2 * sT) := by group
      rw [h1, blockSwapPerm_conj_blockSamePerm, blockSamePerm_mul, blockSamePerm_mul, blockSamePerm_inv, blockSamePerm_mul]
      congr 1
      · simp
      · have hcomm : (sh 2)⁻¹ * sh 1 * sh 2 = sh 1 := by
          have : sh 1 * sh 2 = sh 2 * sh 1 := by rw [shiftPerm_mul', shiftPerm_mul']
          rw [mul_assoc, this, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [mul_inv_rev, show sT⁻¹ = sT from Equiv.swap_inv _ _]
        calc sT * (sh 2)⁻¹ * sh 1 * (sh 2 * sT) * (sh 1)⁻¹
            = sT * ((sh 2)⁻¹ * sh 1 * sh 2) * sT * (sh 1)⁻¹ := by group
          _ = sT * sh 1 * sT * (sh 1)⁻¹ := by rw [hcomm]
    have heq_c3 : sT * sh 1 * sT * (sh 1)⁻¹ = c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      have hconj : sh 1 * sT * (sh 1)⁻¹ = Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        rw [show sT = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ from rfl, shiftPerm_conj_swap']
        congr 1 <;> apply Fin.ext <;> dsimp [sh, shiftPerm] <;> rw [Nat.mod_eq_of_lt (by omega)]
      rw [mul_assoc, mul_assoc, show sh 1 * (sT * (sh 1)⁻¹) = sh 1 * sT * (sh 1)⁻¹ by group, hconj]; rfl
    rw [← heq_c3, ← hcom]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hσ4) hσ3) hσ4) (H.inv_mem hσ3)
  -- Show `c3 a b c ∈ H` for all distinct `a, b, c` in the same block, and conjugate across via `ρ`.
  have hright_c3 : ∀ a b c : Fin k, a ≠ b → a ≠ c → b ≠ c → blockSamePerm 1 (c3 a b c) ∈ H := by
    intro a b c hab hac hbc
    let e1 : Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ a
    let e2 : Perm (Fin k) := Equiv.swap ⟨1, by omega⟩ (e1⁻¹ b)
    have he2_0 : e2 ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) fun h => by
        have h1 : e1 ⟨0, by omega⟩ = b := by rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        dsimp [e1] at h1; rw [Equiv.swap_apply_left] at h1; exact hab h1
    let e12 := e1 * e2
    have h0 : e12 ⟨0, by omega⟩ = a := by change e1 (e2 ⟨0, by omega⟩) = a; rw [he2_0]; exact Equiv.swap_apply_left _ _
    have h1 : e12 ⟨1, by omega⟩ = b := by
      change e1 (e2 ⟨1, by omega⟩) = b; rw [show e2 ⟨1, by omega⟩ = e1⁻¹ b from Equiv.swap_apply_left _ _,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    let e3 : Perm (Fin k) := Equiv.swap ⟨2, by omega⟩ (e12⁻¹ c)
    have he3_0 : e3 ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) fun h => by
        have := congrArg e12 h; rw [h0, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact hac this
    have he3_1 : e3 ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) fun h => by
        have := congrArg e12 h; rw [h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact hbc this
    let f := e12 * e3
    have hf0 : f ⟨0, by omega⟩ = a := by change e12 (e3 ⟨0, by omega⟩) = a; rw [he3_0, h0]
    have hf1 : f ⟨1, by omega⟩ = b := by change e12 (e3 ⟨1, by omega⟩) = b; rw [he3_1, h1]
    have hf2 : f ⟨2, by omega⟩ = c := by
      change e12 (e3 ⟨2, by omega⟩) = c; rw [show e3 ⟨2, by omega⟩ = e12⁻¹ c from Equiv.swap_apply_left _ _,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hconj : blockSamePerm f f * blockSamePerm 1 (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) *
        (blockSamePerm f f)⁻¹ = blockSamePerm 1 (c3 a b c) := by
      rw [blockSamePerm_inv, blockSamePerm_mul, blockSamePerm_mul]
      congr 1
      · simp
      · rw [c3_conj f (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hf0, hf1, hf2]
    rw [← hconj]; exact H.mul_mem (H.mul_mem (hdiag_mem f) hc3_right) (H.inv_mem (hdiag_mem f))
  have hc3_D : ∀ a b c : Fin k, a ≠ b → a ≠ c → b ≠ c →
      c3 (⟨k + a.val, by omega⟩ : Fin (2 * k)) ⟨k + b.val, by omega⟩ ⟨k + c.val, by omega⟩ ∈ H := by
    intro a b c hab hac hbc
    have heq : blockSamePerm 1 (c3 a b c) =
        c3 (⟨k + a.val, by omega⟩ : Fin (2 * k)) ⟨k + b.val, by omega⟩ ⟨k + c.val, by omega⟩ := by
      ext t
      by_cases ht : t.val < k
      · rw [blockSamePerm_apply_lt _ _ ht]
        have ht1 : t ≠ ⟨k + a.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have ht2 : t ≠ ⟨k + b.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have ht3 : t ≠ ⟨k + c.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [c3_apply_of_ne ht1 ht2 ht3]; rfl
      · rw [blockSamePerm_apply_ge _ _ (by omega)]
        let x : Fin k := ⟨t.val - k, by have := t.isLt; omega⟩
        change k + (c3 a b c x).val =
          (c3 ⟨k + a.val, by omega⟩ ⟨k + b.val, by omega⟩ ⟨k + c.val, by omega⟩ t).val
        have hne1' : (⟨k + a.val, by omega⟩ : Fin (2 * k)) ≠ ⟨k + b.val, by omega⟩ := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hne2' : (⟨k + a.val, by omega⟩ : Fin (2 * k)) ≠ ⟨k + c.val, by omega⟩ := fun h => hac (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hne3' : (⟨k + b.val, by omega⟩ : Fin (2 * k)) ≠ ⟨k + c.val, by omega⟩ := fun h => hbc (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        by_cases hx1 : x = a
        · have ht1 : t = ⟨k + a.val, by omega⟩ := Fin.ext (by have := congrArg Fin.val hx1; dsimp [x] at this ⊢; omega)
          rw [hx1, ht1, c3_apply_first hab hac hbc, c3_apply_first hne1' hne2' hne3']
        · by_cases hx2 : x = b
          · have ht2 : t = ⟨k + b.val, by omega⟩ := Fin.ext (by have := congrArg Fin.val hx2; dsimp [x] at this ⊢; omega)
            rw [hx2, ht2, c3_apply_second hab hac hbc, c3_apply_second hne1' hne2' hne3']
          · by_cases hx3 : x = c
            · have ht3 : t = ⟨k + c.val, by omega⟩ := Fin.ext (by have := congrArg Fin.val hx3; dsimp [x] at this ⊢; omega)
              rw [hx3, ht3, c3_apply_third hab hac hbc, c3_apply_third hne1' hne2' hne3']
            · have ht1 : t ≠ ⟨k + a.val, by omega⟩ := fun h => hx1 (Fin.ext (by have := congrArg Fin.val h; dsimp [x] at this ⊢; omega))
              have ht2 : t ≠ ⟨k + b.val, by omega⟩ := fun h => hx2 (Fin.ext (by have := congrArg Fin.val h; dsimp [x] at this ⊢; omega))
              have ht3 : t ≠ ⟨k + c.val, by omega⟩ := fun h => hx3 (Fin.ext (by have := congrArg Fin.val h; dsimp [x] at this ⊢; omega))
              rw [c3_apply_of_ne hx1 hx2 hx3, c3_apply_of_ne ht1 ht2 ht3]; dsimp [x]; omega
    rw [← heq]; exact hright_c3 a b c hab hac hbc
  have hc3_A' : ∀ a b c : Fin k, a ≠ b → a ≠ c → b ≠ c →
      c3 (⟨a.val, by omega⟩ : Fin (2 * k)) ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ ∈ H := by
    intro a b c hab hac hbc
    let ψ := (sh 2 * sT)⁻¹
    have hD := hc3_D (ψ a) (ψ b) (ψ c) (fun h => hab (ψ.injective h))
      (fun h => hac (ψ.injective h)) (fun h => hbc (ψ.injective h))
    have hmap : ∀ x : Fin k, σ4 ⟨k + (ψ x).val, by omega⟩ = ⟨x.val, by omega⟩ := fun x => by
      have hv := blockCrossPerm_apply_ge (1 : Perm (Fin k)) (sh 2 * sT) (t := ⟨k + (ψ x).val, by omega⟩) (by dsimp; omega)
      refine Fin.ext (hv.trans ?_)
      have hx : (⟨k + (ψ x).val - k, by omega⟩ : Fin k) = ψ x := Fin.ext (by dsimp; omega)
      rw [hx]
      change ((sh 2 * sT) ((sh 2 * sT)⁻¹ x)).val = x.val
      simp
    have hconj : σ4 * c3 ⟨k + (ψ a).val, by omega⟩ ⟨k + (ψ b).val, by omega⟩ ⟨k + (ψ c).val, by omega⟩ * σ4⁻¹ =
        c3 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ := by
      rw [c3_conj σ4
        (fun h => hab (ψ.injective (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))))
        (fun h => hac (ψ.injective (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))))
        (fun h => hbc (ψ.injective (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))),
        hmap a, hmap b, hmap c]
    rw [← hconj]; exact H.mul_mem (H.mul_mem hσ4 hD) (H.inv_mem hσ4)
  have hAlt_le_H : alternatingGroup (Fin (2 * k)) ≤ H := by
    let br : Finset (Fin (2 * k)) := {⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩, ⟨2, by omega⟩}
    let T : Set (Finset (Fin (2 * k))) :=
      {t | t.card = 3 ∧ ((∀ x ∈ t, x.val < k) ∨ (∀ x ∈ t, k ≤ x.val) ∨ t = br)}
    have hgen : ∀ t ∈ T, ∀ a b c : Fin (2 * k), t = {a, b, c} → c3 a b c ∈ H := by
      intro t ⟨ht3, hcase⟩ a b c ht
      have hcard : ({a, b, c} : Finset (Fin (2 * k))).card = 3 := ht ▸ ht3
      have hab : a ≠ b := by
        intro h; subst h
        have hle := Finset.card_le_two (a := a) (b := c)
        rw [show ({a, a, c} : Finset _) = {a, c} by ext p; simp] at hcard; omega
      have hac : a ≠ c := by
        intro h; subst h
        have hle := Finset.card_le_two (a := b) (b := a)
        rw [show ({a, b, a} : Finset _) = {b, a} by ext p; simp [or_comm]] at hcard; omega
      have hbc : b ≠ c := by
        intro h; subst h
        have hle := Finset.card_le_two (a := a) (b := b)
        rw [show ({a, b, b} : Finset _) = {a, b} by ext p; simp] at hcard; omega
      rcases hcase with hA | hD | rfl
      · exact hc3_A' ⟨a.val, hA a (ht ▸ by simp)⟩ ⟨b.val, hA b (ht ▸ by simp)⟩ ⟨c.val, hA c (ht ▸ by simp)⟩
          (fun h => hab (Fin.ext (congrArg (fun x : Fin k => x.val) h)))
          (fun h => hac (Fin.ext (congrArg (fun x : Fin k => x.val) h)))
          (fun h => hbc (Fin.ext (congrArg (fun x : Fin k => x.val) h)))
      · have heq := hc3_D ⟨a.val - k, by have := hD a (ht ▸ by simp); have := a.isLt; omega⟩
          ⟨b.val - k, by have := hD b (ht ▸ by simp); have := b.isLt; omega⟩
          ⟨c.val - k, by have := hD c (ht ▸ by simp); have := c.isLt; omega⟩
          (fun h => hab (Fin.ext (by have := hD a (ht ▸ by simp); have := hD b (ht ▸ by simp); have := congrArg Fin.val h; dsimp at this; omega)))
          (fun h => hac (Fin.ext (by have := hD a (ht ▸ by simp); have := hD c (ht ▸ by simp); have := congrArg Fin.val h; dsimp at this; omega)))
          (fun h => hbc (Fin.ext (by have := hD b (ht ▸ by simp); have := hD c (ht ▸ by simp); have := congrArg Fin.val h; dsimp at this; omega)))
        have ha' : (⟨k + (a.val - k), by have := a.isLt; omega⟩ : Fin (2 * k)) = a := Fin.ext (by have := hD a (ht ▸ by simp); dsimp; omega)
        have hb' : (⟨k + (b.val - k), by have := b.isLt; omega⟩ : Fin (2 * k)) = b := Fin.ext (by have := hD b (ht ▸ by simp); dsimp; omega)
        have hc' : (⟨k + (c.val - k), by have := c.isLt; omega⟩ : Fin (2 * k)) = c := Fin.ext (by have := hD c (ht ▸ by simp); dsimp; omega)
        rwa [ha', hb', hc'] at heq
      · have hne1 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨k + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne3 : (⟨k + 2, by omega⟩ : Fin (2 * k)) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have ha : a ∈ br := ht ▸ by simp
        have hb : b ∈ br := ht ▸ by simp
        have hc : c ∈ br := ht ▸ by simp
        have hρ_inv : c3 (⟨k + 1, by omega⟩ : Fin (2 * k)) ⟨2, by omega⟩ ⟨k + 2, by omega⟩ ∈ H := by
          have := H.inv_mem hρ; rwa [c3_inv hne1 hne2 hne3] at this
        simp only [br, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hab
          | exact absurd rfl hac
          | exact absurd rfl hbc
          | exact hρ
          | exact hρ_inv
          | (rw [← c3_rot hne1 hne2 hne3]; exact hρ)
          | (rw [c3_rot hne2.symm hne3.symm hne1]; exact hρ)
          | (rw [c3_rot hne1.symm hne3 hne2]; exact hρ_inv)
          | (rw [← c3_rot hne2 hne1 hne3.symm]; exact hρ_inv)
    have hbr_mem : br ∈ T := ⟨by
      dsimp [br]; rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton], Or.inr (Or.inr rfl)⟩
    have hto_2 : ∀ x : Fin (2 * k), Relation.ReflTransGen
        (fun u v => ∃ t ∈ T, u ∈ t ∧ v ∈ t) x ⟨2, by omega⟩ := fun x => by
      by_cases hx : x.val < k
      · refine Relation.ReflTransGen.single ?_
        by_cases hx2 : x.val = 2
        · exact ⟨{(⟨0, by omega⟩ : Fin (2 * k)), ⟨1, by omega⟩, ⟨2, by omega⟩}, ⟨by
            rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
              Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton],
            Or.inl fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> dsimp <;> omega⟩,
            by rw [show x = ⟨2, by omega⟩ from Fin.ext hx2]; simp, by simp⟩
        · let w : Fin (2 * k) := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hw_lt : w.val < k := by dsimp [w]; split_ifs <;> dsimp <;> omega
          have hwx : w ≠ x := fun h => by dsimp [w] at h; split_ifs at h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
          have hw2 : w ≠ ⟨2, by omega⟩ := fun h => by dsimp [w] at h; split_ifs at h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
          have hx2' : x ≠ ⟨2, by omega⟩ := fun h => hx2 (congrArg Fin.val h)
          refine ⟨{x, ⟨2, by omega⟩, w}, ⟨by
            rw [Finset.card_insert_of_notMem (by simp [hx2', hwx.symm]),
              Finset.card_insert_of_notMem (by simp [hw2.symm]), Finset.card_singleton],
            Or.inl fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption⟩,
            by simp, by simp⟩
      · have hD_to_k1 : ∃ t ∈ T, x ∈ t ∧ (⟨k + 1, by omega⟩ : Fin (2 * k)) ∈ t := by
          by_cases hx1 : x.val = k + 1
          · exact ⟨{(⟨k, by omega⟩ : Fin (2 * k)), ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩}, ⟨by
              rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
                Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton],
              Or.inr (Or.inl fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> dsimp <;> omega)⟩,
              by simp [Fin.ext_iff, hx1], by simp⟩
          · let w : Fin (2 * k) := if x.val = k then ⟨k + 2, by omega⟩ else ⟨k, by omega⟩
            have hw_ge : k ≤ w.val := by dsimp [w]; split_ifs <;> dsimp <;> omega
            have hwx : w ≠ x := fun h => by dsimp [w] at h; split_ifs at h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
            have hwk : w ≠ ⟨k + 1, by omega⟩ := fun h => by dsimp [w] at h; split_ifs at h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
            have hxk : x ≠ ⟨k + 1, by omega⟩ := fun h => hx1 (congrArg Fin.val h)
            exact ⟨{x, ⟨k + 1, by omega⟩, w}, ⟨by
              rw [Finset.card_insert_of_notMem (by simp [hxk, hwx.symm]),
                Finset.card_insert_of_notMem (by simp [hwk.symm]), Finset.card_singleton],
              Or.inr (Or.inl fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · omega
                · dsimp; omega
                · exact hw_ge)⟩,
              by simp, by simp⟩
        exact Relation.ReflTransGen.head hD_to_k1
          (Relation.ReflTransGen.single ⟨br, hbr_mem, by simp [br], by simp [br]⟩)
    have hrt_symm : ∀ {a b : Fin (2 * k)},
        Relation.ReflTransGen (fun u v => ∃ t ∈ T, u ∈ t ∧ v ∈ t) a b →
        Relation.ReflTransGen (fun u v => ∃ t ∈ T, u ∈ t ∧ v ∈ t) b a := fun hab => by
      induction hab with
      | refl => exact .refl
      | tail _ hstep ih => obtain ⟨t, ht, hu, hv⟩ := hstep; exact Relation.ReflTransGen.head ⟨t, ht, hv, hu⟩ ih
    exact alternating_le_of_connected_c3 T (fun t ht => ht.1) hgen fun x y => (hto_2 x).trans (hrt_symm (hto_2 y))
  have hmem : (bEquiv k hk).symm.permCongr τ ∈ alternatingGroup (Fin (2 * k)) := by
    rw [mem_alternatingGroup, sign_permCongr']; exact mem_alternatingGroup.mp hτ
  have hres : (bEquiv k hk).permCongr ((bEquiv k hk).symm.permCongr τ) = τ := by
    ext x; simp
  have := hAlt_le_H hmem
  change diagPerm ((bEquiv k hk).permCongr ((bEquiv k hk).symm.permCongr τ)) ∈ G at this
  rwa [hres] at this

/-! #### Interleaving words to isolate a 3-cycle in copy `0` -/

/-- Interleave two equal-length words `u, v`: block `i` is `v[i]^{q-1} u[i]`, so phase `0`
reads `u` and every phase `r ∈ {1, ..., q-1}` reads `v`. -/
def interleaveWords (q : ℕ) : List (Fin 2) → List (Fin 2) → List (Fin 2)
  | c :: u, d :: v => List.replicate (q - 1) d ++ [c] ++ interleaveWords q u v
  | _, _ => []

private theorem interleaveWords_length (q : ℕ) (hq : 1 ≤ q) :
    ∀ u v : List (Fin 2), u.length = v.length → (interleaveWords q u v).length = q * u.length
  | [], [], _ => by simp [interleaveWords]
  | c :: u, d :: v, hlen => by
    simp only [interleaveWords, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at hlen ⊢
    rw [interleaveWords_length q hq u v (by omega)]
    rw [show q - 1 + (0 + 1) = q by omega]; ring

private theorem interleaveWords_append (q : ℕ) :
    ∀ u₁ u₂ v₁ v₂ : List (Fin 2), u₁.length = v₁.length →
      interleaveWords q (u₁ ++ u₂) (v₁ ++ v₂) =
        interleaveWords q u₁ v₁ ++ interleaveWords q u₂ v₂
  | [], u₂, [], v₂, _ => by simp [interleaveWords]
  | c :: u₁, u₂, d :: v₁, v₂, hlen => by
    simp only [List.cons_append, interleaveWords, List.append_assoc]
    rw [interleaveWords_append q u₁ u₂ v₁ v₂ (by simpa using hlen)]

private theorem interleaveWords_self (q : ℕ) (hq : 1 ≤ q) :
    ∀ u : List (Fin 2), interleaveWords q u u = repWord q u
  | [] => rfl
  | c :: u => by
    rw [interleaveWords, repWord_cons, interleaveWords_self q hq u,
      show List.replicate (q - 1) c ++ [c] = List.replicate q c by
        rw [← List.replicate_succ', show q - 1 + 1 = q by omega]]

private theorem sampleWord_interleave_zero (q : ℕ) (hq : 2 ≤ q) :
    ∀ u v : List (Fin 2), u.length = v.length → sampleWord q 0 (interleaveWords q u v) = u
  | [], [], _ => rfl
  | c :: u, d :: v, hlen => by
    rw [interleaveWords, sampleWord_append (by omega : 0 < q),
      sampleWord_append (by omega : 0 < q),
      sampleWord_replicate (by omega : 0 < q) d (q - 1),
      List.length_replicate, List.length_append, List.length_replicate, List.length_singleton,
      show (0 + (q - 1)) / q = 0 from Nat.div_eq_of_lt (by omega),
      List.replicate_zero, List.nil_append,
      show (0 + (q - 1)) % q = q - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega)],
      show sampleWord q (q - 1) [c] = [c] by simp [sampleWord, show ¬ (q - 1 + 1 < q) by omega],
      show (0 + (q - 1 + 1)) % q = 0 by rw [show 0 + (q - 1 + 1) = q by omega, Nat.mod_self],
      sampleWord_interleave_zero q hq u v (by simpa using hlen)]
    rfl

private theorem sampleWord_interleave_pos (q r : ℕ) (hq : 2 ≤ q) (hr0 : 1 ≤ r) (hr : r < q) :
    ∀ u v : List (Fin 2), u.length = v.length → sampleWord q r (interleaveWords q u v) = v
  | [], [], _ => rfl
  | c :: u, d :: v, hlen => by
    rw [interleaveWords, sampleWord_append hr, sampleWord_append hr,
      sampleWord_replicate hr d (q - 1), List.length_replicate, List.length_append,
      List.length_replicate, List.length_singleton,
      show (r + (q - 1)) / q = 1 by
        rw [show r + (q - 1) = q + (r - 1) by omega, Nat.add_div_left _ (by omega),
          Nat.div_eq_of_lt (by omega)],
      show (r + (q - 1)) % q = r - 1 by
        rw [show r + (q - 1) = q + (r - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
      show sampleWord q (r - 1) [c] = [] by simp [sampleWord, show r - 1 + 1 < q by omega],
      show (r + (q - 1 + 1)) % q = r by
        rw [show q - 1 + 1 = q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr],
      sampleWord_interleave_pos q r hq hr0 hr u v (by simpa using hlen)]
    rfl

private theorem copy0_c3_mem_expandedProdGroup {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (a b c : Fin (2 * k)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    copyPerm (⟨0, by omega⟩ : Fin q) (c3 a b c) ∈ expandedProdGroup hk hodd hq := by
  let G := expandedProdGroup hk hodd hq
  let u := baseY k 3 ++ baseY k 4
  let v := baseY k 4 ++ baseY k 3
  have hlen_uv : u.length = v.length := by simp [u, v, baseY]
  let w := interleaveWords q u v
  have hno7 : ¬ List.replicate (7 * q) (0 : Fin 2) <:+: w := by
    have hu_eq : u = List.replicate (4 * k - 1) 1 ++ [0, 0, 0, 1, 1] ++
        List.replicate (4 * k - 1) 1 ++ [0, 0, 0, 0, 1, 1] := by
      simp [u, baseY, List.append_assoc]
    have hv_eq : v = List.replicate (4 * k - 1) 1 ++ [0, 0, 0, 0, 1] ++
        List.replicate (4 * k - 1) 1 ++ [1, 0, 0, 0, 1, 1] := by
      have h1rep : (1 : Fin 2) :: List.replicate (4 * k - 1) 1 = List.replicate (4 * k - 1) 1 ++ [1] := by
        rw [← List.replicate_succ, List.replicate_succ']
      simp [v, baseY, List.append_assoc]
      have h := congrArg (· ++ [0, 0, 0, 1, 1]) h1rep
      simpa [List.append_assoc] using h
    have hw_eq : w =
        (List.replicate ((4 * k - 1) * q) 1 ++ List.replicate (3 * q + (q - 1)) 0) ++ [1] ++
        (List.replicate (q + (4 * k - 1) * q + (q - 1)) 1 ++ [0] ++ List.replicate (3 * q) 0) ++ [1] ++
        List.replicate (2 * q - 1) 1 := by
      have hq_rep : ∀ c : Fin 2, List.replicate (q - 1) c ++ [c] = List.replicate q c := fun c => by
        rw [← List.replicate_succ', show q - 1 + 1 = q by omega]
      have hpiece2 : interleaveWords q [0, 0, 0, 1, 1] [0, 0, 0, 0, 1] =
          List.replicate (3 * q + (q - 1)) 0 ++ [1] ++ List.replicate q 1 := by
        simp only [interleaveWords, List.append_nil]
        rw [hq_rep 0, hq_rep 1]
        simp only [← List.append_assoc, ← List.replicate_add]
        rw [show q + (q + (q + (q - 1))) = 3 * q + (q - 1) by omega]
      have hpiece4 : interleaveWords q [0, 0, 0, 0, 1, 1] [1, 0, 0, 0, 1, 1] =
          List.replicate (q - 1) 1 ++ [0] ++ List.replicate (3 * q) 0 ++ [1] ++ List.replicate (2 * q - 1) 1 := by
        simp only [interleaveWords, List.append_nil]
        rw [hq_rep 0, hq_rep 1]
        have h2q : List.replicate (q + q) (1 : Fin 2) = [1] ++ List.replicate (2 * q - 1) 1 := by
          rw [show q + q = (2 * q - 1) + 1 by omega, List.replicate_succ]; rfl
        have h3q : q + (q + q) = 3 * q := by omega
        have hrep_app : ∀ (m n : ℕ) (a : Fin 2) (l : List (Fin 2)),
            List.replicate m a ++ (List.replicate n a ++ l) = List.replicate (m + n) a ++ l :=
          fun m n a l => by rw [← List.append_assoc, ← List.replicate_add]
        calc List.replicate (q - 1) (1 : Fin 2) ++ [0] ++
              (List.replicate q 0 ++ (List.replicate q 0 ++ (List.replicate q 0 ++ (List.replicate q 1 ++ List.replicate q 1))))
            = List.replicate (q - 1) 1 ++ [0] ++
              (List.replicate q 0 ++ (List.replicate q 0 ++ List.replicate q 0)) ++
              List.replicate (q + q) 1 := by
                simp only [← List.replicate_add, List.append_assoc, hrep_app]
          _ = List.replicate (q - 1) 1 ++ [0] ++ List.replicate (3 * q) 0 ++ List.replicate (q + q) 1 := by
                rw [← List.replicate_add, ← List.replicate_add, h3q]
          _ = List.replicate (q - 1) 1 ++ [0] ++ List.replicate (3 * q) 0 ++ ([1] ++ List.replicate (2 * q - 1) 1) := by
                rw [h2q]
          _ = List.replicate (q - 1) 1 ++ [0] ++ List.replicate (3 * q) 0 ++ [1] ++ List.replicate (2 * q - 1) 1 := by
                simp [List.append_assoc]
      have hrep_app : ∀ (m n : ℕ) (a : Fin 2) (l : List (Fin 2)),
          List.replicate m a ++ (List.replicate n a ++ l) = List.replicate (m + n) a ++ l :=
        fun m n a l => by rw [← List.append_assoc, ← List.replicate_add]
      dsimp only [w]; rw [hu_eq, hv_eq,
        interleaveWords_append q _ _ _ _ (by simp),
        interleaveWords_append q _ _ _ _ (by simp),
        interleaveWords_append q _ _ _ _ (by simp),
        interleaveWords_self q (by omega),
        repWord_replicate, hpiece2, hpiece4]
      simp only [List.append_assoc, ← List.replicate_add, hrep_app, Nat.add_assoc]
    rw [hw_eq]
    refine not_zero_infix_append_one_sep (by omega) ?_ (not_zero_infix_replicate_one (by omega))
    refine not_zero_infix_append_one_sep (by omega) ?_ ?_
    · rw [show (4 * k - 1) * q = ((4 * k - 1) * q - 1) + 1 by
        have : 1 ≤ (4 * k - 1) * q := Nat.mul_pos (by omega) (by omega); omega,
        List.replicate_succ', List.append_assoc]
      simpa [List.append_assoc] using not_zero_infix_append_one_sep (by omega)
        (not_zero_infix_replicate_one (by omega)) (not_zero_infix_replicate_zero (by omega))
    · have h1 : q + (4 * k - 1) * q + (q - 1) = (q + (4 * k - 1) * q + (q - 1) - 1) + 1 := by omega
      rw [h1, List.replicate_succ', List.append_assoc]
      simpa [List.append_assoc] using not_zero_infix_append_one_sep (by omega)
        (not_zero_infix_replicate_one (by omega))
        (by rw [show (0 : Fin 2) :: List.replicate (3 * q) 0 = List.replicate (3 * q + 1) 0 from (List.replicate_succ).symm]
            exact not_zero_infix_replicate_zero (by omega))
  have hb2q : ∃ pre, w = pre ++ List.replicate (2 * q) 1 := by
    have hu_end : u = (baseY k 3 ++ List.replicate (4 * k - 1) 1 ++ List.replicate 4 0) ++ [1, 1] := by
      simp [u, baseY, List.append_assoc]
    have hv_end : v = (baseY k 4 ++ List.replicate (4 * k - 1) 1 ++ List.replicate 3 0) ++ [1, 1] := by
      simp [v, baseY, List.append_assoc]
    refine ⟨interleaveWords q (baseY k 3 ++ List.replicate (4 * k - 1) 1 ++ List.replicate 4 0)
        (baseY k 4 ++ List.replicate (4 * k - 1) 1 ++ List.replicate 3 0), ?_⟩
    dsimp only [w]; rw [hu_end, hv_end, interleaveWords_append q _ _ _ _ (by simp [baseY])]
    congr 1; simp only [interleaveWords, List.append_nil]
    rw [show List.replicate (q - 1) (1 : Fin 2) ++ [1] = List.replicate q 1 by
      rw [← List.replicate_succ', show q - 1 + 1 = q by omega],
      ← List.replicate_add, show q + q = 2 * q by ring]
  let sh := fun r : ℕ => shiftPerm k r (by omega)
  let sT := swapTPerm k hk
  let σ3 : Perm (Fin (2 * k)) := blockSamePerm (sh 1) (sh 1)
  let σ4 : Perm (Fin (2 * k)) := blockCrossPerm 1 (sh 2 * sT)
  let τu := (bEquiv k hk).permCongr (σ4 * σ3)
  let τv := (bEquiv k hk).permCongr (σ3 * σ4)
  have hw_mem : fiberPerm (fun r : Fin q => if r.val = 0 then τu else τv) ∈ G := by
    have hmem := expandedProdGroup_of_no_hitW_ends_b2q hk hodd hq w hno7 hb2q
      (fun r : Fin q => if r.val = 0 then τu else τv) fun r t => by
        by_cases hr0 : r.val = 0
        · rw [hr0, sampleWord_interleave_zero q hq u v hlen_uv, ite_eq_left rfl]
          dsimp [u, τu]
          rw [CompleteDFA.run_append,
            baseDFA_run_baseY hk 3 σ3 (baseH_simple_action_3 hk),
            baseDFA_run_baseY hk 4 σ4 (baseH_simple_action_4 hk)]
          congr 1; simp
        · rw [sampleWord_interleave_pos q r.val hq (by omega) r.isLt u v hlen_uv, ite_eq_right hr0]
          dsimp [v, τv]
          rw [CompleteDFA.run_append,
            baseDFA_run_baseY hk 4 σ4 (baseH_simple_action_4 hk),
            baseDFA_run_baseY hk 3 σ3 (baseH_simple_action_3 hk)]
          congr 1; simp
    have hlen_mod : w.length % q = 0 := by
      rw [interleaveWords_length q (by omega) u v hlen_uv]; exact Nat.mul_mod_right _ _
    have hsh1 : phaseShiftPerm k q (by omega) w.length = 1 := by
      ext p
      · rfl
      · change (p.2.val + w.length) % q = p.2.val
        rw [Nat.add_mod, hlen_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt p.2.isLt]
    rw [hsh1, one_mul] at hmem; exact hmem
  have hτv_even : τv ∈ alternatingGroup (Fin (2 * k)) := by
    rw [mem_alternatingGroup, sign_permCongr', map_mul,
      show Perm.sign σ3 = 1 by dsimp [σ3]; rw [sign_blockSamePerm, sign_shiftPerm hodd]; simp,
      show Perm.sign σ4 = 1 by dsimp [σ4]; rw [sign_blockCrossPerm hodd, map_one, map_mul, sign_shiftPerm hodd, sign_swapTPerm hk]; simp,
      mul_one]
  have hcomm_mem : copyPerm (⟨0, by omega⟩ : Fin q) ((bEquiv k hk).permCongr (σ4⁻¹ * σ3⁻¹ * σ4 * σ3)) ∈ G := by
    have heq : (diagPerm τv)⁻¹ * fiberPerm (fun r : Fin q => if r.val = 0 then τu else τv) =
        copyPerm (⟨0, by omega⟩ : Fin q) ((bEquiv k hk).permCongr (σ4⁻¹ * σ3⁻¹ * σ4 * σ3)) := by
      ext p
      · rw [Perm.mul_apply]
        by_cases hr0 : p.2.val = 0
        · have hp2 : p.2 = ⟨0, by omega⟩ := Fin.ext hr0
          change (τv⁻¹ ((if p.2.val = 0 then τu else τv) p.1)).val =
            ((if p.2 = ⟨0, by omega⟩ then ((bEquiv k hk).permCongr (σ4⁻¹ * σ3⁻¹ * σ4 * σ3) p.1, p.2) else p).1).val
          rw [ite_eq_left hr0, ite_eq_left hp2]
          have h1 : τv⁻¹ * τu = (bEquiv k hk).permCongr (σ4⁻¹ * σ3⁻¹ * σ4 * σ3) := by
            have := (permCongrMulEquiv (bEquiv k hk)).map_mul (σ3 * σ4)⁻¹ (σ4 * σ3)
            have hinv := (permCongrMulEquiv (bEquiv k hk)).map_inv (σ3 * σ4)
            have hmul : (σ3 * σ4)⁻¹ * (σ4 * σ3) = σ4⁻¹ * σ3⁻¹ * σ4 * σ3 := by group
            rw [hmul] at this
            exact (congrArg (· * τu) hinv.symm).trans this.symm
          exact congrArg (fun g : Perm (Fin (2 * k)) => (g p.1).val) h1
        · have hne : p.2 ≠ ⟨0, by omega⟩ := fun h => hr0 (congrArg Fin.val h)
          change (τv⁻¹ ((if p.2.val = 0 then τu else τv) p.1)).val =
            ((if p.2 = ⟨0, by omega⟩ then ((bEquiv k hk).permCongr (σ4⁻¹ * σ3⁻¹ * σ4 * σ3) p.1, p.2) else p).1).val
          rw [ite_eq_right hr0, ite_eq_right hne, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      · by_cases hr0 : p.2.val = 0
        · have : p.2 = ⟨0, by omega⟩ := Fin.ext hr0
          simp [diagPerm, fiberPerm, copyPerm, this]
        · have : p.2 ≠ ⟨0, by omega⟩ := fun h => hr0 (congrArg Fin.val h)
          simp [diagPerm, fiberPerm, copyPerm, this]
    rw [← heq]
    exact G.mul_mem (G.inv_mem (diagPerm_alt_mem_expandedProdGroup hk hodd hq τv hτv_even)) hw_mem
  have hcomm_eq : σ4⁻¹ * σ3⁻¹ * σ4 * σ3 =
      blockSamePerm 1 (c3 ⟨k - 1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) := by
    have hσ4_inv : σ4⁻¹ = blockSamePerm 1 (sh 2 * sT)⁻¹ * blockSwapPerm k := by
      dsimp [σ4, blockCrossPerm]; rw [mul_inv_rev, blockSamePerm_inv, blockSwapPerm_inv, inv_one]
    rw [hσ4_inv]; dsimp [σ4, σ3, blockCrossPerm]
    rw [blockSamePerm_inv]
    have h1 : blockSamePerm 1 (sh 2 * sT)⁻¹ * blockSwapPerm k * blockSamePerm (sh 1)⁻¹ (sh 1)⁻¹ *
        (blockSwapPerm k * blockSamePerm 1 (sh 2 * sT)) =
        blockSamePerm 1 (sh 2 * sT)⁻¹ * (blockSwapPerm k * blockSamePerm (sh 1)⁻¹ (sh 1)⁻¹ * blockSwapPerm k) *
        blockSamePerm 1 (sh 2 * sT) := by group
    rw [h1, blockSwapPerm_conj_blockSamePerm, blockSamePerm_mul, blockSamePerm_mul, blockSamePerm_mul]
    congr 1
    · simp
    · have hcomm : (sh 2)⁻¹ * (sh 1)⁻¹ * sh 2 = (sh 1)⁻¹ := by
        have : sh 1 * sh 2 = sh 2 * sh 1 := by rw [shiftPerm_mul', shiftPerm_mul']
        have : (sh 1)⁻¹ * sh 2 = sh 2 * (sh 1)⁻¹ := by
          apply mul_left_cancel (a := sh 1)
          rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, this, mul_assoc, mul_inv_cancel, mul_one]
        rw [mul_assoc, this, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [mul_inv_rev, show sT⁻¹ = sT from Equiv.swap_inv _ _]
      calc sT * (sh 2)⁻¹ * (sh 1)⁻¹ * (sh 2 * sT) * sh 1
          = sT * ((sh 2)⁻¹ * (sh 1)⁻¹ * sh 2) * sT * sh 1 := by group
        _ = sT * (sh 1)⁻¹ * sT * sh 1 := by rw [hcomm]
        _ = c3 ⟨k - 1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ := by
          ext x; rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
          have hsh1 : ∀ y : Fin k, (sh 1 y).val = (y.val + 1) % k := fun _ => rfl
          have hsh1_inv : ∀ y : Fin k, ((sh 1)⁻¹ y).val = (y.val + (k - 1)) % k := fun y => by
            have heq : (sh 1) ⟨(y.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = y := by
              apply Fin.ext; rw [hsh1]; dsimp
              rw [Nat.mod_add_mod, show y.val + (k - 1) + 1 = y.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
            have hinv := congrArg ((sh 1)⁻¹ : Perm (Fin k)) heq
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hinv
            exact congrArg Fin.val hinv.symm
          have hne1 : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne3 : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          by_cases h0 : x = ⟨0, by omega⟩
          · rw [h0, c3_apply_third hne1 hne2 hne3]
            have : sh 1 ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by rw [hsh1]; dsimp; rw [Nat.mod_eq_of_lt (by omega)])
            rw [this, show sT ⟨1, by omega⟩ = ⟨0, by omega⟩ from Equiv.swap_apply_right _ _]
            have : (sh 1)⁻¹ ⟨0, by omega⟩ = ⟨k - 1, by omega⟩ := Fin.ext (by rw [hsh1_inv]; dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
            rw [this]; exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hne2 hne1)
          · by_cases h1 : x = ⟨1, by omega⟩
            · rw [h1, c3_apply_second hne1 hne2 hne3]
              have hsh : sh 1 ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (by rw [hsh1]; dsimp; rw [Nat.mod_eq_of_lt (by omega)])
              rw [hsh, show sT ⟨2, by omega⟩ = ⟨2, by omega⟩ from Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
              have hinv : (sh 1)⁻¹ ⟨2, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by rw [hsh1_inv]; dsimp; rw [show 2 + (k - 1) = k + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
              rw [hinv]; exact congrArg Fin.val (Equiv.swap_apply_right _ _)
            · by_cases hk1 : x = ⟨k - 1, by omega⟩
              · rw [hk1, c3_apply_first hne1 hne2 hne3]
                have hsh : sh 1 ⟨k - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by rw [hsh1]; dsimp; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
                rw [hsh, show sT ⟨0, by omega⟩ = ⟨1, by omega⟩ from Equiv.swap_apply_left _ _]
                have hinv : (sh 1)⁻¹ ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by rw [hsh1_inv]; dsimp; rw [show 1 + (k - 1) = k by omega, Nat.mod_self])
                rw [hinv]; exact congrArg Fin.val (Equiv.swap_apply_left _ _)
              · rw [c3_apply_of_ne hk1 h1 h0]
                have hxv : x.val ≠ 0 ∧ x.val ≠ 1 ∧ x.val ≠ k - 1 :=
                  ⟨fun h => h0 (Fin.ext h), fun h => h1 (Fin.ext h), fun h => hk1 (Fin.ext h)⟩
                have hshv : (sh 1 x).val = x.val + 1 := by rw [hsh1, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
                have hs1 : sT (sh 1 x) = sh 1 x := Equiv.swap_apply_of_ne_of_ne
                  (fun h => by have := congrArg Fin.val h; rw [hshv] at this; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; rw [hshv] at this; dsimp at this; omega)
                rw [hs1, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
                exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
  rw [hcomm_eq] at hcomm_mem
  have hbase_c3 : ∃ a₀ b₀ c₀ : Fin (2 * k), a₀ ≠ b₀ ∧ a₀ ≠ c₀ ∧ b₀ ≠ c₀ ∧
      copyPerm (⟨0, by omega⟩ : Fin q) (c3 a₀ b₀ c₀) ∈ G := by
    let e := bEquiv k hk
    let p1 : Fin (2 * k) := ⟨k + (k - 1), by omega⟩
    let p2 : Fin (2 * k) := ⟨k + 1, by omega⟩
    let p3 : Fin (2 * k) := ⟨k + 0, by omega⟩
    refine ⟨e p1, e p2, e p3,
      fun h => by have := congrArg Fin.val (e.injective h); dsimp [p1, p2] at this; omega,
      fun h => by have := congrArg Fin.val (e.injective h); dsimp [p1, p3] at this; omega,
      fun h => by have := congrArg Fin.val (e.injective h); dsimp [p2, p3] at this; omega, ?_⟩
    have hconj_eq : e.permCongr (blockSamePerm 1 (c3 ⟨k - 1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩)) =
        c3 (e p1) (e p2) (e p3) := by
      have hbl : blockSamePerm 1 (c3 ⟨k - 1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) = c3 p1 p2 p3 := by
        ext t
        by_cases ht : t.val < k
        · rw [blockSamePerm_apply_lt _ _ ht]
          have ht1 : t ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p1] at this; omega
          have ht2 : t ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p2] at this; omega
          have ht3 : t ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp [p3] at this; omega
          rw [c3_apply_of_ne ht1 ht2 ht3]; rfl
        · rw [blockSamePerm_apply_ge _ _ (by omega)]
          let x : Fin k := ⟨t.val - k, by have := t.isLt; omega⟩
          change k + (c3 ⟨k - 1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ x).val = (c3 p1 p2 p3 t).val
          have hne1 : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne3 : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne1' : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
          have hne2' : p1 ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp [p1, p3] at this; omega
          have hne3' : p2 ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp [p2, p3] at this; omega
          by_cases hx1 : x = ⟨k - 1, by omega⟩
          · have ht1 : t = p1 := Fin.ext (by have := congrArg Fin.val hx1; dsimp [x, p1] at this ⊢; omega)
            rw [hx1, ht1, c3_apply_first hne1 hne2 hne3, c3_apply_first hne1' hne2' hne3']
          · by_cases hx2 : x = ⟨1, by omega⟩
            · have ht2 : t = p2 := Fin.ext (by have := congrArg Fin.val hx2; dsimp [x, p2] at this ⊢; omega)
              rw [hx2, ht2, c3_apply_second hne1 hne2 hne3, c3_apply_second hne1' hne2' hne3']
            · by_cases hx3 : x = ⟨0, by omega⟩
              · have ht3 : t = p3 := Fin.ext (by have := congrArg Fin.val hx3; dsimp [x, p3] at this ⊢; omega)
                rw [hx3, ht3, c3_apply_third hne1 hne2 hne3, c3_apply_third hne1' hne2' hne3']
              · have ht1 : t ≠ p1 := fun h => hx1 (Fin.ext (by have := congrArg Fin.val h; dsimp [x, p1] at this ⊢; omega))
                have ht2 : t ≠ p2 := fun h => hx2 (Fin.ext (by have := congrArg Fin.val h; dsimp [x, p2] at this ⊢; omega))
                have ht3 : t ≠ p3 := fun h => hx3 (Fin.ext (by have := congrArg Fin.val h; dsimp [x, p3] at this ⊢; omega))
                rw [c3_apply_of_ne hx1 hx2 hx3, c3_apply_of_ne ht1 ht2 ht3]; dsimp [x]; omega
      rw [hbl]
      ext t
      have hne1' : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
      have hne2' : p1 ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp [p1, p3] at this; omega
      have hne3' : p2 ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp [p2, p3] at this; omega
      have hc := c3_conj e hne1' hne2' hne3'
      rw [Equiv.permCongr_apply, ← hc]; rfl
    rwa [← hconj_eq]
  obtain ⟨a₀, b₀, c₀, hab0, hac0, hbc0, hmem0⟩ := hbase_c3
  -- Conjugate `c3 a₀ b₀ c₀` to `c3 a b c` by an even permutation `τ ∈ Alt_{2k}` (since `2k ≥ 6`!).
  have hτ_ex : ∃ τ : Perm (Fin (2 * k)), τ ∈ alternatingGroup (Fin (2 * k)) ∧ τ a₀ = a ∧ τ b₀ = b ∧ τ c₀ = c := by
    let e1 : Perm (Fin (2 * k)) := Equiv.swap a₀ a
    let e2 : Perm (Fin (2 * k)) := Equiv.swap b₀ (e1⁻¹ b)
    have he2_a : e2 a₀ = a₀ := Equiv.swap_apply_of_ne_of_ne hab0 fun h => by
      have := congrArg e1 h; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      dsimp [e1] at this; rw [Equiv.swap_apply_left] at this; exact hab this
    let e12 := e1 * e2
    have ha : e12 a₀ = a := by change e1 (e2 a₀) = a; rw [he2_a]; exact Equiv.swap_apply_left _ _
    have hb : e12 b₀ = b := by
      change e1 (e2 b₀) = b; rw [show e2 b₀ = e1⁻¹ b from Equiv.swap_apply_left _ _,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    let e3 : Perm (Fin (2 * k)) := Equiv.swap c₀ (e12⁻¹ c)
    have he3_a : e3 a₀ = a₀ := Equiv.swap_apply_of_ne_of_ne hac0 fun h => by
      have := congrArg e12 h; rw [ha, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact hac this
    have he3_b : e3 b₀ = b₀ := Equiv.swap_apply_of_ne_of_ne hbc0 fun h => by
      have := congrArg e12 h; rw [hb, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact hbc this
    let f := e12 * e3
    have hfa : f a₀ = a := by change e12 (e3 a₀) = a; rw [he3_a, ha]
    have hfb : f b₀ = b := by change e12 (e3 b₀) = b; rw [he3_b, hb]
    have hfc : f c₀ = c := by
      change e12 (e3 c₀) = c; rw [show e3 c₀ = e12⁻¹ c from Equiv.swap_apply_left _ _,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    by_cases hs : Perm.sign f = 1
    · exact ⟨f, mem_alternatingGroup.mpr hs, hfa, hfb, hfc⟩
    · have hs_neg : Perm.sign f = -1 := (Int.units_eq_one_or _).resolve_left hs
      have hcard : ({a, b, c} : Finset (Fin (2 * k))).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hlt : ({a, b, c} : Finset (Fin (2 * k))).card < (Finset.univ : Finset (Fin (2 * k))).card := by
        rw [Finset.card_fin]; omega
      obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      have hlt2 : ({a, b, c, d} : Finset (Fin (2 * k))).card < (Finset.univ : Finset (Fin (2 * k))).card := by
        have h1 : ({a, b, c, d} : Finset (Fin (2 * k))).card ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
        rw [Finset.card_fin]; omega
      obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      refine ⟨Equiv.swap d e * f, mem_alternatingGroup.mpr (by rw [map_mul, Perm.sign_swap (Ne.symm he.2.2.2), hs_neg]; simp), ?_, ?_, ?_⟩
      · change Equiv.swap d e (f a₀) = a; rw [hfa]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hd.1) (Ne.symm he.1)
      · change Equiv.swap d e (f b₀) = b; rw [hfb]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hd.2.1) (Ne.symm he.2.1)
      · change Equiv.swap d e (f c₀) = c; rw [hfc]; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hd.2.2) (Ne.symm he.2.2.1)
  obtain ⟨τ, hτ_even, hτa, hτb, hτc⟩ := hτ_ex
  have hconj : diagPerm τ * copyPerm (⟨0, by omega⟩ : Fin q) (c3 a₀ b₀ c₀) * (diagPerm τ)⁻¹ =
      copyPerm (⟨0, by omega⟩ : Fin q) (c3 a b c) := by
    have hτc3 : τ * c3 a₀ b₀ c₀ * τ⁻¹ = c3 a b c := by rw [c3_conj τ hab0 hac0 hbc0, hτa, hτb, hτc]
    ext p
    · by_cases hr : p.2 = ⟨0, by omega⟩
      · simp [diagPerm, fiberPerm, copyPerm, hr, ← hτc3]
      · simp [diagPerm, fiberPerm, copyPerm, hr]
    · by_cases hr : p.2 = ⟨0, by omega⟩
      · simp [diagPerm, fiberPerm, copyPerm, hr]
      · simp [diagPerm, fiberPerm, copyPerm, hr]
  rw [← hconj]
  exact G.mul_mem (G.mul_mem (diagPerm_alt_mem_expandedProdGroup hk hodd hq τ hτ_even) hmem0)
    (G.inv_mem (diagPerm_alt_mem_expandedProdGroup hk hodd hq τ hτ_even))

/-! #### General alternating-group properties for even `n ≥ 6` -/

private theorem alternating_properties {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    Nat.card (alternatingGroup (Fin n)) = Nat.factorial n / 2 ∧
    IsKTransitivePerm (alternatingGroup (Fin n)) (n - 2) ∧
    IsPrimitivePerm (alternatingGroup (Fin n)) ∧
    IsSimpleGroup (alternatingGroup (Fin n)) ∧
    ¬ HasFullCycle (alternatingGroup (Fin n)) := by
  have hcard : Nat.card (alternatingGroup (Fin n)) = Nat.factorial n / 2 := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [nat_card_alternatingGroup, Nat.card_fin]
  have hktrans : IsKTransitivePerm (alternatingGroup (Fin n)) (n - 2) := by
    intro f₁ f₂
    have hrem : ∀ f : Fin (n - 2) ↪ Fin n,
        ∃ u v : Fin n, u ≠ v ∧ u ∉ Set.range f ∧ v ∉ Set.range f := fun f => by
      let S : Finset (Fin n) := Finset.univ.image f
      have hScard : S.card = n - 2 := by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      have hCcard : Sᶜ.card = 2 := by have := Finset.card_compl S; rw [Fintype.card_fin, hScard] at this; omega
      obtain ⟨u, v, huv, hcompl⟩ := Finset.card_eq_two.mp hCcard
      refine ⟨u, v, huv, ?_, ?_⟩
      · intro hu; exact (Finset.mem_compl.mp (hcompl ▸ by simp : u ∈ Sᶜ))
          (by rcases hu with ⟨i, hi⟩; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      · intro hv; exact (Finset.mem_compl.mp (hcompl ▸ by simp : v ∈ Sᶜ))
          (by rcases hv with ⟨i, hi⟩; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨u₁, v₁, huv₁, hu₁, hv₁⟩ := hrem f₁
    obtain ⟨u₂, v₂, huv₂, hu₂, hv₂⟩ := hrem f₂
    have hext : ∀ (f : Fin (n - 2) ↪ Fin n) (u v : Fin n),
        u ≠ v → u ∉ Set.range f → v ∉ Set.range f →
        ∃ e : Perm (Fin n), ∀ i : Fin (n - 2), e ⟨i.val, by omega⟩ = f i := fun f u v huv hu hv => by
      let φ : Fin n → Fin n := fun i => if h : i.val < n - 2 then f ⟨i.val, h⟩ else if i.val = n - 2 then u else v
      have hinj : Function.Injective φ := fun a b hab => by
        dsimp [φ] at hab
        by_cases ha : a.val < n - 2 <;> by_cases hb : b.val < n - 2
        · rw [dite_eq_left ha, dite_eq_left hb] at hab
          exact Fin.ext (congrArg (fun x : Fin (n - 2) => x.val) (f.injective hab))
        · rw [dite_eq_left ha, dite_eq_right hb] at hab
          split_ifs at hab
          · exact absurd ⟨⟨a.val, ha⟩, hab⟩ hu
          · exact absurd ⟨⟨a.val, ha⟩, hab⟩ hv
        · rw [dite_eq_right ha, dite_eq_left hb] at hab
          split_ifs at hab
          · exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ hu
          · exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ hv
        · rw [dite_eq_right ha, dite_eq_right hb] at hab
          have := a.isLt; have := b.isLt
          split_ifs at hab with h1 h2
          · exact Fin.ext (by omega)
          · exact absurd hab huv
          · exact absurd hab.symm huv
          · exact Fin.ext (by omega)
      refine ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj), fun i => ?_⟩
      change φ ⟨i.val, by omega⟩ = f i; dsimp only [φ]; rw [dite_eq_left i.isLt]
    obtain ⟨e₁, he₁⟩ := hext f₁ u₁ v₁ huv₁ hu₁ hv₁
    obtain ⟨e₂, he₂⟩ := hext f₂ u₂ v₂ huv₂ hu₂ hv₂
    let σ := e₂ * e₁⁻¹
    have hσ_map : ∀ i : Fin (n - 2), σ (f₁ i) = f₂ i := fun i => by
      change e₂ (e₁⁻¹ (f₁ i)) = f₂ i
      rw [← he₁ i, Equiv.Perm.inv_def, Equiv.symm_apply_apply, he₂ i]
    by_cases hs : Perm.sign σ = 1
    · exact ⟨σ, mem_alternatingGroup.mpr hs, hσ_map⟩
    · have hs_neg : Perm.sign σ = -1 := (Int.units_eq_one_or _).resolve_left hs
      refine ⟨Equiv.swap u₂ v₂ * σ, mem_alternatingGroup.mpr (by rw [map_mul, Perm.sign_swap huv₂, hs_neg]; simp), fun i => ?_⟩
      change Equiv.swap u₂ v₂ (σ (f₁ i)) = f₂ i; rw [hσ_map i]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hu₂ ⟨i, h⟩) (fun h => hv₂ ⟨i, h⟩)
  have hprim : IsPrimitivePerm (alternatingGroup (Fin n)) := by
    refine ⟨fun x y => ?_, fun B hnt hne => ?_⟩
    · by_cases hxy : x = y
      · exact ⟨1, Subgroup.one_mem _, by simp [hxy]⟩
      · have hlt : ({x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          have := Finset.card_le_two (a := x) (b := y); rw [Finset.card_fin]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨c3 x y w, mem_alternatingGroup.mpr (by
          dsimp [c3]; rw [map_mul, Perm.sign_swap hxy, Perm.sign_swap (Ne.symm hw.2)]; simp),
          c3_apply_first hxy (Ne.symm hw.1) (Ne.symm hw.2)⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      have hz_ex : ∃ z : Fin n, z ∉ B := by
        by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
      obtain ⟨z, hz⟩ := hz_ex
      have hxz : x ≠ z := fun h => hz (h ▸ hx)
      have hyz : y ≠ z := fun h => hz (h ▸ hy)
      have hlt : ({x, y, z} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        have := (Finset.card_insert_le x {y, z}).trans (Nat.add_le_add_right Finset.card_le_two 1)
        rw [Finset.card_fin]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      refine ⟨c3 y z w, mem_alternatingGroup.mpr (by
        dsimp [c3]; rw [map_mul, Perm.sign_swap hyz, Perm.sign_swap (Ne.symm hw.2.2)]; simp), ?_⟩
      rintro (heqB | hdisj)
      · exact hz (heqB ▸ ⟨y, hy, c3_apply_first hyz (Ne.symm hw.2.1) (Ne.symm hw.2.2)⟩)
      · exact Set.disjoint_left.mp hdisj ⟨x, hx, c3_apply_of_ne hxy hxz (Ne.symm hw.1)⟩ hx
  have hsimple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  have hno : ¬ HasFullCycle (alternatingGroup (Fin n)) :=
    not_hasFullCycle_alternating_even (Ω := Fin n) (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega)
  exact ⟨hcard, hktrans, hprim, hsimple, hno⟩

/-! #### Main §12 theorem and combined corollary -/

/-- **§12.3 Main theorem (degree multiplication)**: For every odd `k ≥ 3` and every `q ≥ 2`,
the Suschkewitch group of `expandedDFA hk hq` (transported to `Fin (2 * k * q)`) equals
`alternatingGroup (Fin (2 * k * q))`, hence has order `(2kq)! / 2`, is `(2kq - 2)`-transitive,
primitive, simple, and contains no full `(2kq)`-cycle. -/
theorem expanded_group_eq_alternating {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q) :
    expandedConjGroup hk hodd hq = alternatingGroup (Fin (2 * k * q)) ∧
    Nat.card (expandedConjGroup hk hodd hq) = Nat.factorial (2 * k * q) / 2 ∧
    IsKTransitivePerm (expandedConjGroup hk hodd hq) (2 * k * q - 2) ∧
    IsPrimitivePerm (expandedConjGroup hk hodd hq) ∧
    IsSimpleGroup (expandedConjGroup hk hodd hq) ∧
    ¬ HasFullCycle (expandedConjGroup hk hodd hq) := by
  let G := expandedProdGroup hk hodd hq
  -- Step 1: Phase rotator `bL := [1] ++ mulL q ∈ G`.
  have hrot_ex : ∃ ψ : Fin q → Perm (Fin (2 * k)),
      (∀ r : Fin q, Perm.sign (ψ r) = 1) ∧
      phaseShiftPerm k q (by omega) 1 * fiberPerm ψ ∈ G := by
    have hrun_end : ∀ (u : List (Fin 2)), (u = [] ∨ ∃ u', u = u' ++ [1]) →
        ∃ σ : Perm (Fin (2 * k)), Perm.sign σ = 1 ∧
          ∀ t : Fin (2 * k),
            (baseDFA hk .simple).run (basePairState k hk 1 t) (u ++ [0, 0, 0, 0, 0, 1, 1]) =
              basePairState k hk 1 (σ t) := fun u hu => by
      obtain ⟨p1, σ1, hs1, hact1⟩ := baseDFA_run_pair_even hk hodd u hu 1
      obtain ⟨p2, σ2, hs2, hact2⟩ := baseH_pair_even_simple hk hodd p1 5
      have hp2 : p2 = 0 := by
        have hp2_cases : ∀ t : Fin (2 * k), basePairVal k p2 t % 4 = 0 ∨ basePairVal k p2 t % 4 = 3 := fun t => by
          have := baseH_five_mem_F hk .simple (basePairVal k p1 (σ2⁻¹ t)) (basePairVal_lt p1 _)
          rwa [hact2 (σ2⁻¹ t), Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
        have hc0 := hp2_cases ⟨0, by omega⟩
        have hck := hp2_cases ⟨k, by omega⟩
        unfold basePairVal at hc0 hck; dsimp only at hc0 hck
        rw [ite_eq_left (by omega : (0 : ℕ) < k)] at hc0
        rw [ite_eq_right (by omega : ¬ (k : ℕ) < k)] at hck
        exact Fin.ext (by have := p2.isLt; omega)
      rw [hp2] at hact2
      refine ⟨bEquiv k hk * σ2 * σ1, ?_, fun t => ?_⟩
      · rw [map_mul, map_mul, hs1, hs2, mul_one, mul_one]
        dsimp [bEquiv]; rw [sign_blockSamePerm, map_one, one_mul, sign_shiftPerm hodd]
      · rw [show ([0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) = (List.replicate 5 0 ++ [1]) ++ [1] from rfl,
          ← List.append_assoc, CompleteDFA.run_append, CompleteDFA.run_append, hact1 t]
        dsimp only [basePairState]
        rw [baseDFA_run_a_b hk .simple (basePairVal k p1 (σ1 t)) 5 (basePairVal_lt p1 _)]
        have hmid : (⟨baseH k .simple (basePairVal k p1 (σ1 t)) 5, baseH_lt hk .simple _ 5, 0,
            baseTimeout_pos (baseH_lt hk .simple _ 5)⟩ : BaseState k) =
            basePairState k hk 0 (σ2 (σ1 t)) := BaseState.ext (hact2 (σ1 t)) rfl
        rw [hmid]
        have := baseDFA_run_replicate_one hk (basePairVal k 0 (σ2 (σ1 t))) 1 (basePairVal_lt 0 _)
        exact this.trans (BaseState.ext (basePairVal_add_one hk _) rfl)
    obtain ⟨τ0, hs0, hact0⟩ := hrun_end [1] (Or.inr ⟨[], rfl⟩)
    obtain ⟨τ1, hs1, hact1⟩ := hrun_end [1, 1] (Or.inr ⟨[1], rfl⟩)
    let ψ : Fin q → Perm (Fin (2 * k)) := fun r => if r.val = q - 1 then τ1 else τ0
    let bL : List (Fin 2) := [1] ++ mulL q
    have hno7 : ¬ List.replicate (7 * q) (0 : Fin 2) <:+: bL := by
      have hL : bL = List.replicate (q + 1) 1 ++ List.replicate (5 * q) 0 ++ List.replicate (2 * q) 1 := by
        have h1 : repWord q [(1 : Fin 2), 0, 0, 0, 0, 0, 1, 1] =
            repWord q (List.replicate 1 (1 : Fin 2) ++ List.replicate 5 (0 : Fin 2) ++ List.replicate 2 (1 : Fin 2)) := rfl
        rw [show bL = [(1 : Fin 2)] ++ repWord q [(1 : Fin 2), 0, 0, 0, 0, 0, 1, 1] from rfl, h1,
          repWord_append, repWord_append, repWord_replicate, repWord_replicate, repWord_replicate]
        have h1s : [(1 : Fin 2)] ++ List.replicate (1 * q) (1 : Fin 2) = List.replicate (q + 1) 1 := by
          rw [one_mul, List.replicate_succ]; rfl
        rw [show [(1 : Fin 2)] ++ (List.replicate (1 * q) (1 : Fin 2) ++ List.replicate (5 * q) (0 : Fin 2) ++ List.replicate (2 * q) (1 : Fin 2)) =
            ([(1 : Fin 2)] ++ List.replicate (1 * q) (1 : Fin 2)) ++ List.replicate (5 * q) (0 : Fin 2) ++ List.replicate (2 * q) (1 : Fin 2) by
              simp [List.append_assoc], h1s]
      rw [hL, show List.replicate (q + 1) (1 : Fin 2) = List.replicate q 1 ++ [1] from List.replicate_succ',
        show List.replicate (2 * q) (1 : Fin 2) = [1] ++ List.replicate (2 * q - 1) 1 by
          rw [show 2 * q = (2 * q - 1) + 1 by omega, List.replicate_succ]; rfl]
      rw [show List.replicate q (1 : Fin 2) ++ [1] ++ List.replicate (5 * q) 0 ++ ([1] ++ List.replicate (2 * q - 1) 1) =
          List.replicate q 1 ++ [1] ++ (List.replicate (5 * q) 0 ++ [1] ++ List.replicate (2 * q - 1) 1) by
            simp [List.append_assoc]]
      exact not_zero_infix_append_one_sep (M := 7 * q) (by omega)
        (not_zero_infix_replicate_one (by omega))
        (not_zero_infix_append_one_sep (M := 7 * q) (by omega)
          (not_zero_infix_replicate_zero (M := 7 * q) (m := 5 * q) (by omega))
          (not_zero_infix_replicate_one (by omega)))
    have hb2q : ∃ u, bL = u ++ List.replicate (2 * q) 1 := by
      refine ⟨[(1 : Fin 2)] ++ repWord q [(1 : Fin 2), 0, 0, 0, 0, 0], ?_⟩
      have h1 : repWord q [(1 : Fin 2), 0, 0, 0, 0, 0, 1, 1] =
          repWord q ([(1 : Fin 2), 0, 0, 0, 0, 0] ++ List.replicate 2 (1 : Fin 2)) := rfl
      rw [show bL = [(1 : Fin 2)] ++ repWord q [(1 : Fin 2), 0, 0, 0, 0, 0, 1, 1] from rfl, h1,
        repWord_append, repWord_replicate, List.append_assoc]
    have hmem := expandedProdGroup_of_no_hitW_ends_b2q hk hodd hq bL hno7 hb2q ψ fun r t => by
      dsimp only [bL, ψ]
      rw [sampleWord_append r.isLt, List.length_singleton]
      by_cases hr : r.val = q - 1
      · rw [ite_eq_left hr, show sampleWord q r.val [1] = [1] by simp [sampleWord, hr, show ¬ (q - 1 + 1 < q) by omega],
          show (r.val + 1) % q = 0 by rw [hr, show q - 1 + 1 = q by omega, Nat.mod_self],
          sampleWord_mulL hq (by omega)]
        exact hact1 t
      · have hlt : r.val + 1 < q := by have := r.isLt; omega
        rw [ite_eq_right hr, show sampleWord q r.val [1] = [] by simp [sampleWord, hlt],
          List.nil_append, show (r.val + 1) % q = r.val + 1 from Nat.mod_eq_of_lt hlt,
          sampleWord_mulL hq hlt]
        exact hact0 t
    have hsh_eq : phaseShiftPerm k q (by omega) bL.length = phaseShiftPerm k q (by omega) 1 := by
      ext p
      · rfl
      · change (p.2.val + bL.length) % q = (p.2.val + 1) % q
        rw [show bL.length = 1 + 8 * q by dsimp [bL]; rw [mulL_length]; omega,
          show p.2.val + (1 + 8 * q) = (p.2.val + 1) + q * 8 by ring, Nat.add_mul_mod_self_left]
    rw [hsh_eq] at hmem
    exact ⟨ψ, fun r => by dsimp [ψ]; split_ifs <;> assumption, hmem⟩
  obtain ⟨ψ, _, hrot_mem⟩ := hrot_ex
  let rot := phaseShiftPerm k q (by omega) 1 * fiberPerm ψ
  -- Step 2: `copyPerm r (c3 a b c) ∈ G` for ALL `r : Fin q` and ALL distinct `a, b, c : Fin (2 * k)`.
  have hcopy_c3 : ∀ (r : Fin q) (a b c : Fin (2 * k)), a ≠ b → a ≠ c → b ≠ c →
      copyPerm r (c3 a b c) ∈ G := by
    have hind : ∀ m : ℕ, (hm : m < q) → ∀ (a b c : Fin (2 * k)), a ≠ b → a ≠ c → b ≠ c →
        copyPerm (⟨m, hm⟩ : Fin q) (c3 a b c) ∈ G := by
      intro m
      induction m with
      | zero => intro _ a b c hab hac hbc; exact copy0_c3_mem_expandedProdGroup hk hodd hq a b c hab hac hbc
      | succ m ih =>
        intro hm a b c hab hac hbc
        let rm : Fin q := ⟨m, by omega⟩
        let f := ψ rm
        have hprev := ih (by omega) (f⁻¹ a) (f⁻¹ b) (f⁻¹ c)
          (fun h => hab (f⁻¹.injective h)) (fun h => hac (f⁻¹.injective h)) (fun h => hbc (f⁻¹.injective h))
        have hconj : rot * copyPerm rm (c3 (f⁻¹ a) (f⁻¹ b) (f⁻¹ c)) * rot⁻¹ =
            copyPerm ⟨m + 1, hm⟩ (c3 a b c) := by
          have hrot_app : ∀ p : Fin (2 * k) × Fin q,
              rot p = (ψ p.2 p.1, ⟨(p.2.val + 1) % q, Nat.mod_lt _ (by omega)⟩) := fun p => rfl
          have hrot_inv : ∀ p : Fin (2 * k) × Fin q,
              rot⁻¹ p = ((ψ ⟨(p.2.val + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩)⁻¹ p.1,
                ⟨(p.2.val + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩) := fun p => by
            apply rot.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hrot_app]
            refine Prod.ext (by simp) (Fin.ext ?_)
            dsimp; rw [Nat.mod_add_mod, show p.2.val + (q - 1) + 1 = p.2.val + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt p.2.isLt]
          have hidx_eq : ∀ r : Fin q,
              (⟨(r.val + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = rm ↔ r = ⟨m + 1, hm⟩ := fun r => by
            constructor
            · intro he; apply Fin.ext
              have hv : (r.val + (q - 1)) % q = m := congrArg Fin.val he
              have hrlt := r.isLt
              by_cases hp0 : r.val = 0
              · rw [hp0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · rw [show r.val + (q - 1) = (r.val - 1) + q by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hv; dsimp; omega
            · intro he; rw [he]; apply Fin.ext
              change (m + 1 + (q - 1)) % q = m
              rw [show m + 1 + (q - 1) = m + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          ext p
          · rw [Perm.mul_apply, Perm.mul_apply, hrot_inv p]
            by_cases hr : p.2 = ⟨m + 1, hm⟩
            · have hi := (hidx_eq p.2).mpr hr
              simp only [copyPerm, Equiv.coe_fn_mk, hrot_app]
              rw [ite_eq_left hi, ite_eq_left hr]
              have hc := c3_conj f (fun h => hab (f⁻¹.injective h))
                (fun h => hac (f⁻¹.injective h)) (fun h => hbc (f⁻¹.injective h))
              rw [show f (f⁻¹ a) = a by simp, show f (f⁻¹ b) = b by simp, show f (f⁻¹ c) = c by simp] at hc
              have heq_f : ψ ⟨(p.2.val + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩ = f := congrArg ψ hi
              rw [heq_f]
              change (f (c3 (f⁻¹ a) (f⁻¹ b) (f⁻¹ c) (f⁻¹ p.1))).val = (c3 a b c p.1).val
              rw [← hc]; rfl
            · have hi : ¬ (⟨(p.2.val + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = rm := fun h => hr ((hidx_eq p.2).mp h)
              simp only [copyPerm, Equiv.coe_fn_mk, hi, hr, ↓reduceIte, hrot_app, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          · rw [Perm.mul_apply, Perm.mul_apply, hrot_inv p]
            by_cases hr : (⟨(p.2.val + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = rm
            · have hp2 : p.2 = ⟨m + 1, hm⟩ := (hidx_eq p.2).mp hr
              simp only [copyPerm, Equiv.coe_fn_mk, ↓reduceIte, hrot_app, hp2]
              have hrm_eq : (⟨(m + 1 + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = rm :=
                Fin.ext (by change (m + 1 + (q - 1)) % q = m
                            rw [show m + 1 + (q - 1) = m + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
              rw [ite_eq_left hrm_eq]
              dsimp only; rw [Nat.mod_add_mod, show m + 1 + (q - 1) + 1 = m + 1 + q by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hm]
            · have hr' : p.2 ≠ ⟨m + 1, hm⟩ := fun h => hr ((hidx_eq p.2).mpr h)
              simp only [copyPerm, Equiv.coe_fn_mk, hr, hr', ↓reduceIte, hrot_app]
              rw [Nat.mod_add_mod, show p.2.val + (q - 1) + 1 = p.2.val + q by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt p.2.isLt]
        rw [← hconj]; exact G.mul_mem (G.mul_mem hrot_mem hprev) (G.inv_mem hrot_mem)
    intro r; exact hind r.val r.isLt
  -- Step 3: `extraRhoProd ∈ G` via `mulW q`!
  have hextra_mem : extraRhoProd k q hk hq ∈ G := by
    have hW_no_prev : ∀ p c, p ++ [c] <+: mulW q → p ++ [c] ≠ mulW q →
        ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
      -- Prove by strong induction on `p.length`!
      have : ∀ m : ℕ, ∀ p c, p.length = m → p ++ [c] <+: mulW q → p ++ [c] ≠ mulW q →
          ¬ (p.foldl (wNext q) 0 = 11 * q - 1 ∧ c = 1) := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro p c hpm hpref hne ⟨hfold, hc⟩
          have hK : IsKMPState q p (p.foldl (wNext q) 0) :=
            isKMPState_foldl hq p fun p' c' hp' => by
              have hlen_lt : p'.length < m := by
                have := List.IsPrefix.length_le hp'; simp at this; omega
              have hpp' : p' ++ [c'] <+: mulW q := hp'.trans ((List.prefix_append p [c]).trans hpref)
              have hne' : p' ++ [c'] ≠ mulW q := fun he => by
                have h1 := congrArg List.length he
                have h2 := List.IsPrefix.length_le hpref
                simp at h1 h2; omega
              exact ih p'.length hlen_lt p' c' rfl hpp' hne'
          have hsuf : mulW q <:+ p ++ [c] := (wNext_kmp_step hq p _ c hK).1.mpr ⟨hfold, hc⟩
          have hle1 := List.IsSuffix.length_le hsuf
          have hle2 := List.IsPrefix.length_le hpref
          obtain ⟨t, ht⟩ := hpref
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
            have h1 := congrArg List.length ht; simp at h1
            have h2 := List.IsSuffix.length_le hsuf; simp at h2; omega)
          exact hne (by simpa [ht0] using ht)
      intro p c; exact this p.length p c rfl
    have hτW_ex : ∃ τW : Perm (Fin (2 * k)), Perm.sign τW = 1 ∧
        ∀ t : Fin (2 * k),
          (baseDFA hk .simple).run (basePairState k hk 1 t) [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] =
            basePairState k hk 1 (τW t) := by
      obtain ⟨p1, σ1, hs1, hact1⟩ := baseDFA_run_pair_even hk hodd [0, 1] (Or.inr ⟨[0], rfl⟩) 1
      obtain ⟨σ2, hs2, hact2⟩ := baseDFA_run_a7b2_to_E hk hodd p1
      refine ⟨σ2 * σ1, by rw [map_mul, hs2, hs1, mul_one], fun t => ?_⟩
      rw [show ([0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List (Fin 2)) = [0, 1] ++ [0, 0, 0, 0, 0, 0, 0, 1, 1] from rfl,
        CompleteDFA.run_append, hact1 t, hact2 (σ1 t)]; rfl
    obtain ⟨τW, hsτW, hactτW⟩ := hτW_ex
    have hmulW_mem : extraRhoProd k q hk hq * diagPerm (q := q) τW ∈ G := by
      refine mem_expandedProdGroup_of_word hk hodd hq (mulW q) (extraRhoProd k q hk hq * diagPerm (q := q) τW) fun p => ?_
      have hsim := expandedDFA_unreset_sim hk hodd hq (expandedCoupled_zero hk hq (basePairState k hk 1 p.1) p.2) (mulW q)
      have htrd : ((expandedDFA hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) (mulW q)).2.2 = ⟨0, by omega⟩ := by
        refine Fin.ext ?_
        rw [mulW_eq_replicates q, ← List.append_assoc, ← List.append_assoc]
        exact expandedDFA_trd_zero_of_ends_in_b2q hk hq (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩)
          (List.replicate q 0 ++ List.replicate q 1 ++ List.replicate (7 * q) 0)
      have hunr : (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) (mulW q) =
          (basePairState k hk 1 ((extraRhoProd k q hk hq * diagPerm (q := q) τW) p).1,
           ((extraRhoProd k q hk hq * diagPerm (q := q) τW) p).2, ⟨0, by omega⟩) := by
        have hlenW : 1 ≤ (mulW q).length := by rw [mulW_length]; omega
        let pre := (mulW q).take ((mulW q).length - 1)
        have hlast : (mulW q)[(mulW q).length - 1]'(by omega) = 1 := by
          have := mulW_getElem q ((mulW q).length - 1) (by rw [mulW_length]; omega)
          rw [this]; unfold wLetter; rw [mulW_length]; split_ifs <;> first | rfl | omega
        have hsplit : pre ++ [1] = mulW q := by
          have h := List.take_succ_eq_append_getElem (l := mulW q) (i := (mulW q).length - 1) (by omega)
          rw [show (mulW q).length - 1 + 1 = (mulW q).length by omega, List.take_length, hlast] at h
          exact h.symm
        have hno_pre : ∀ p' c', p' ++ [c'] <+: pre → ¬ (p'.foldl (wNext q) 0 = 11 * q - 1 ∧ c' = 1) :=
          fun p' c' hp' => hW_no_prev p' c' (hp'.trans (by rw [← hsplit]; exact List.prefix_append _ _))
            (fun he => by
              have h1 := congrArg List.length he
              have h2 := List.IsPrefix.length_le hp'
              have h3 : pre.length = (mulW q).length - 1 := by simp [pre]
              rw [h3] at h2
              omega)
        have hph := expandedDFAUnreset_eq_phase_of_no_hitW hk hq (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) pre hno_pre
        have htrd_pre : ((expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) pre).2.2.val =
            pre.foldl (wNext q) 0 := expandedDFAUnreset_trd_val hk hq _ pre
        have hfold_pre : pre.foldl (wNext q) 0 = 11 * q - 1 := by
          have hK := isKMPState_foldl hq pre fun p' c' hp' => hno_pre p' c' hp'
          have hiff := (wNext_kmp_step hq pre _ 1 hK).1
          rw [← hsplit] at hiff
          exact (hiff.mp (List.suffix_refl _)).1
        have hph_run : (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) (mulW q) =
            let s' := (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) (mulW q)
            ((extraRho hk hq s'.1 s'.2).1, (extraRho hk hq s'.1 s'.2).2, ⟨0, by omega⟩) := by
          have hrun_sp : (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) (mulW q) =
              (expandedDFAUnreset hk hq).step
                ((expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) pre) 1 := by
            have := congrArg ((expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩)) hsplit.symm
            exact this.trans (CompleteDFA.run_append ..)
          rw [hrun_sp]
          set stM := (expandedDFAUnreset hk hq).run (basePairState k hk 1 p.1, p.2, ⟨0, by omega⟩) pre
          have hstM_eq : stM = (((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) pre).1,
              ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) pre).2,
              ⟨pre.foldl (wNext q) 0, by rw [← htrd_pre]; exact stM.2.2.isLt⟩) :=
            Prod.ext hph.1 (Prod.ext hph.2 (Fin.ext htrd_pre))
          rw [hstM_eq]
          have hhit : decide (pre.foldl (wNext q) 0 = 11 * q - 1 ∧ (1 : Fin 2) = 1) = true :=
            decide_eq_true ⟨hfold_pre, rfl⟩
          have ht0 : wNext q (pre.foldl (wNext q) 0) 1 = 0 := by
            rw [hfold_pre, wNext_step_one hq (by omega)]; split_ifs <;> omega
          dsimp only [expandedDFAUnreset]
          rw [hhit, ite_eq_left rfl]
          have hph_succ : (phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) (mulW q) =
              phaseStep hk hq ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2) pre) 1 := by
            have := congrArg ((phaseDFA hk hq).run (basePairState k hk 1 p.1, p.2)) hsplit.symm
            exact this.trans (CompleteDFA.run_append ..)
          rw [hph_succ]
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext ht0))
        rw [hph_run, phaseDFA_run_eq_sampleWord, sampleWord_mulW hq p.2.isLt, hactτW p.1]
        have hlen_mod : (p.2.val + (mulW q).length) % q = p.2.val := by
          rw [mulW_length, show p.2.val + 11 * q = p.2.val + q * 11 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
        have hfin : (⟨(p.2.val + (mulW q).length) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = p.2 := Fin.ext hlen_mod
        rw [hfin]
        have hex := extraRho_on_expandedE hk hq (τW p.1, p.2)
        have h1 : (extraRho hk hq (basePairState k hk 1 (τW p.1)) p.2).1 =
            basePairState k hk 1 (extraRhoProd k q hk hq (τW p.1, p.2)).1 := congrArg Prod.fst hex
        have h2 : (extraRho hk hq (basePairState k hk 1 (τW p.1)) p.2).2 =
            (extraRhoProd k q hk hq (τW p.1, p.2)).2 := congrArg Prod.snd hex
        rw [Perm.mul_apply]
        exact Prod.ext h1 (Prod.ext h2 rfl)
      exact Prod.ext (hsim.1.trans (congrArg Prod.fst hunr))
        (Prod.ext (hsim.2.1.trans (congrArg (fun x => x.2.1) hunr)) htrd)
    have hdiag_mem : diagPerm (q := q) τW ∈ G := diagPerm_alt_mem_expandedProdGroup hk hodd hq τW (mem_alternatingGroup.mpr hsτW)
    have : extraRhoProd k q hk hq = (extraRhoProd k q hk hq * diagPerm (q := q) τW) * (diagPerm (q := q) τW)⁻¹ := by group
    rw [this]; exact G.mul_mem hmulW_mem (G.inv_mem hdiag_mem)
  -- Step 4: Conjugate `extraRhoProd` by `rot^m` to get bridges between copy `m` and copy `(m+1)%q`.
  have hbridge : ∀ (m : ℕ) (hm : m < q),
      ∃ (x y : Fin (2 * k)) (z : Fin (2 * k)),
        (x, (⟨m, hm⟩ : Fin q)) ≠ (y, ⟨m, hm⟩) ∧
        (x, (⟨m, hm⟩ : Fin q)) ≠ (z, ⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩) ∧
        (y, (⟨m, hm⟩ : Fin q)) ≠ (z, ⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩) ∧
        c3 (x, (⟨m, hm⟩ : Fin q)) (y, ⟨m, hm⟩) (z, ⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩) ∈ G := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h01 : (⟨(0 + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨1, by omega⟩ :=
        Fin.ext (by change (0 + 1) % q = 1; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
      refine ⟨⟨2 * k - 1, by omega⟩, ⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩,
        fun h => by have := congrArg (fun p => p.1.val) h; dsimp at this; omega,
        fun h => by have := congrArg (fun p => p.2.val) h; dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega,
        fun h => by have := congrArg (fun p => p.2.val) h; dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega, ?_⟩
      rw [h01]; exact hextra_mem
    | succ m ih =>
      intro hm
      obtain ⟨x, y, z, h1, h2, h3, hmem⟩ := ih (by omega)
      let f0 := ψ ⟨m, by omega⟩
      let f1 := ψ ⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩
      refine ⟨f0 x, f0 y, f1 z, ?_, ?_, ?_, ?_⟩
      · intro h; exact h1 (Prod.ext (f0.injective (congrArg Prod.fst h)) rfl)
      · intro h; have hv : m + 1 = (m + 1 + 1) % q := congrArg (fun p => p.2.val) h
        by_cases hlast : m + 1 + 1 = q
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · intro h; have hv : m + 1 = (m + 1 + 1) % q := congrArg (fun p => p.2.val) h
        by_cases hlast : m + 1 + 1 = q
        · rw [hlast, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hrot_eq : ∀ (a : Fin (2 * k)) (r : Fin q),
            rot (a, r) = (ψ r a, ⟨(r.val + 1) % q, Nat.mod_lt _ (by omega)⟩) := fun _ _ => rfl
        have hconj := c3_conj rot h1 h2 h3
        rw [hrot_eq, hrot_eq, hrot_eq] at hconj
        have hr1 : (⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨m + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
        have hr2 : (⟨((m + 1) % q + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨(m + 1 + 1) % q, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by change ((m + 1) % q + 1) % q = (m + 1 + 1) % q; rw [Nat.mod_eq_of_lt hm])
        have hconj' : rot * c3 (x, ⟨m, by omega⟩) (y, ⟨m, by omega⟩) (z, ⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩) * rot⁻¹ =
            c3 (f0 x, ⟨m + 1, hm⟩) (f0 y, ⟨m + 1, hm⟩) (f1 z, ⟨(m + 1 + 1) % q, Nat.mod_lt _ (by omega)⟩) := by
          rw [hconj]
          have hpx : ((ψ ⟨m, by omega⟩) x, (⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q)) = (f0 x, ⟨m + 1, hm⟩) :=
            Prod.ext rfl hr1
          have hpy : ((ψ ⟨m, by omega⟩) y, (⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q)) = (f0 y, ⟨m + 1, hm⟩) :=
            Prod.ext rfl hr1
          have hpz : ((ψ ⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩) z, (⟨((m + 1) % q + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q)) =
              (f1 z, ⟨(m + 1 + 1) % q, Nat.mod_lt _ (by omega)⟩) := Prod.ext rfl hr2
          exact congrArg₂ (c3 · · _) hpx hpy |>.trans (congrArg _ hpz)
        rw [← hconj']; exact G.mul_mem (G.mul_mem hrot_mem hmem) (G.inv_mem hrot_mem)
  -- Step 5: Apply `alternating_le_of_connected_c3`!
  let T : Set (Finset (Fin (2 * k) × Fin q)) :=
    {t | t.card = 3 ∧ ((∃ r : Fin q, ∀ p ∈ t, p.2 = r) ∨ ∃ a b c, t = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c3 a b c ∈ G)}
  have hgen : ∀ t ∈ T, ∀ a b c : Fin (2 * k) × Fin q, t = {a, b, c} → c3 a b c ∈ G := by
    intro t ⟨ht3, hcase⟩ a b c ht
    have hcard : ({a, b, c} : Finset (Fin (2 * k) × Fin q)).card = 3 := ht ▸ ht3
    have hab : a ≠ b := by
      intro h; subst h
      have hle := Finset.card_le_two (a := a) (b := c)
      rw [show ({a, a, c} : Finset _) = {a, c} by ext p; simp] at hcard; omega
    have hac : a ≠ c := by
      intro h; subst h
      have hle := Finset.card_le_two (a := b) (b := a)
      rw [show ({a, b, a} : Finset _) = {b, a} by ext p; simp [or_comm]] at hcard; omega
    have hbc : b ≠ c := by
      intro h; subst h
      have hle := Finset.card_le_two (a := a) (b := b)
      rw [show ({a, b, b} : Finset _) = {a, b} by ext p; simp] at hcard; omega
    rcases hcase with ⟨r, hr⟩ | ⟨a', b', c', ht', hab', hac', hbc', hmem'⟩
    · have ha : a.2 = r := hr a (ht ▸ by simp)
      have hb : b.2 = r := hr b (ht ▸ by simp)
      have hc : c.2 = r := hr c (ht ▸ by simp)
      have heq := hcopy_c3 r a.1 b.1 c.1
        (fun h => hab (Prod.ext h (ha.trans hb.symm)))
        (fun h => hac (Prod.ext h (ha.trans hc.symm)))
        (fun h => hbc (Prod.ext h (hb.trans hc.symm)))
      rw [copyPerm_c3, show (a.1, r) = a from Prod.ext rfl ha.symm,
        show (b.1, r) = b from Prod.ext rfl hb.symm,
        show (c.1, r) = c from Prod.ext rfl hc.symm] at heq
      exact heq
    · have ha : a ∈ ({a', b', c'} : Finset _) := ht' ▸ ht ▸ by simp
      have hb : b ∈ ({a', b', c'} : Finset _) := ht' ▸ ht ▸ by simp
      have hc : c ∈ ({a', b', c'} : Finset _) := ht' ▸ ht ▸ by simp
      have hmem'_inv : c3 a' c' b' ∈ G := by
        have := G.inv_mem hmem'; rwa [c3_inv hab' hac' hbc'] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | exact hmem'
        | exact hmem'_inv
        | (rw [← c3_rot hab' hac' hbc']; exact hmem')
        | (rw [c3_rot hac'.symm hbc'.symm hab']; exact hmem')
        | (rw [c3_rot hab'.symm hbc' hac']; exact hmem'_inv)
        | (rw [← c3_rot hac' hab' hbc'.symm]; exact hmem'_inv)
  let R := fun u v : Fin (2 * k) × Fin q => ∃ t ∈ T, u ∈ t ∧ v ∈ t
  have hsame_copy : ∀ (r : Fin q) (x y : Fin (2 * k)), R (x, r) (y, r) := fun r x y => by
    by_cases hxy : x = y
    · have hlt : ({x, y} : Finset (Fin (2 * k))).card < (Finset.univ : Finset (Fin (2 * k))).card := by
        have := Finset.card_le_two (a := x) (b := y); rw [Finset.card_fin]; omega
      obtain ⟨w₁, _, hw₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁
      have hlt2 : ({x, y, w₁} : Finset (Fin (2 * k))).card < (Finset.univ : Finset (Fin (2 * k))).card := by
        have := (Finset.card_insert_le x {y, w₁}).trans (Nat.add_le_add_right Finset.card_le_two 1)
        rw [Finset.card_fin]; omega
      obtain ⟨w₂, _, hw₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₂
      refine ⟨{(x, r), (w₁, r), (w₂, r)}, ⟨?_, Or.inl ⟨r, fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> rfl⟩⟩, by simp, by simp [hxy]⟩
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hw₁.1, Ne.symm hw₂.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hw₂.2.2]), Finset.card_singleton]
    · have hlt : ({x, y} : Finset (Fin (2 * k))).card < (Finset.univ : Finset (Fin (2 * k))).card := by
        have := Finset.card_le_two (a := x) (b := y); rw [Finset.card_fin]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      refine ⟨{(x, r), (y, r), (w, r)}, ⟨?_, Or.inl ⟨r, fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> rfl⟩⟩, by simp, by simp⟩
      rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hw.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hw.2]), Finset.card_singleton]
  have hcopy_to_zero : ∀ (m : ℕ) (hm : m < q), ∀ x : Fin (2 * k),
      Relation.ReflTransGen R (x, ⟨m, hm⟩) (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _ x; exact Relation.ReflTransGen.single (hsame_copy ⟨0, by omega⟩ x ⟨0, by omega⟩)
    | succ m ih =>
      intro hm x
      obtain ⟨a, b, c, h1, h2, h3, hmem⟩ := hbridge m (by omega)
      have hbr_mem : ({(a, ⟨m, by omega⟩), (b, ⟨m, by omega⟩), (c, ⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩)} : Finset _) ∈ T := by
        refine ⟨?_, Or.inr ⟨_, _, _, rfl, h1, h2, h3, hmem⟩⟩
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
      have hr_eq : (⟨(m + 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = ⟨m + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
      rw [hr_eq] at hbr_mem
      exact (Relation.ReflTransGen.single (hsame_copy ⟨m + 1, hm⟩ x c)).trans
        ((Relation.ReflTransGen.single ⟨_, hbr_mem, by simp, by simp⟩).trans (ih (by omega) a))
  have hrt_symm : ∀ {u v}, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := fun huv => by
    induction huv with
    | refl => exact .refl
    | tail _ hstep ih => obtain ⟨t, ht, hu, hv⟩ := hstep; exact Relation.ReflTransGen.head ⟨t, ht, hv, hu⟩ ih
  have hprod_eq : G = alternatingGroup (Fin (2 * k) × Fin q) :=
    le_antisymm (expandedProdGroup_le_alternating hk hodd hq)
      (alternating_le_of_connected_c3 T (fun t ht => ht.1) hgen fun x y =>
        (hcopy_to_zero x.2.val x.2.isLt x.1).trans (hrt_symm (hcopy_to_zero y.2.val y.2.isLt y.1)))
  -- Step 6: Transport to `Fin (2 * k * q)` via `finProdFinEquiv`.
  have heq : expandedConjGroup hk hodd hq = alternatingGroup (Fin (2 * k * q)) := by
    ext g
    simp only [expandedConjGroup, Subgroup.mem_map, mem_alternatingGroup]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      have hσ' : Perm.sign σ = 1 := mem_alternatingGroup.mp (hprod_eq ▸ hσ)
      change Perm.sign (finProdFinEquiv.permCongr σ) = 1
      rw [sign_permCongr']; exact hσ'
    · intro hg
      refine ⟨finProdFinEquiv.symm.permCongr g, ?_, ?_⟩
      · have : finProdFinEquiv.symm.permCongr g ∈ alternatingGroup (Fin (2 * k) × Fin q) := by
          rw [mem_alternatingGroup, sign_permCongr']; exact hg
        change finProdFinEquiv.symm.permCongr g ∈ G
        rw [hprod_eq]; exact this
      · ext x
        change (finProdFinEquiv (finProdFinEquiv.symm (g (finProdFinEquiv (finProdFinEquiv.symm x))))).val = (g x).val
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hprops := alternating_properties (n := 2 * k * q) (by nlinarith) ⟨k * q, by ring⟩
  rw [heq]
  exact ⟨rfl, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2⟩

/-- **§12 Main corollary**: Every even integer `d ≥ 6` that is NOT a power of `2` is the degree of
a finite maximal binary prefix code whose Suschkewitch group is `Alt_d` — hence has order `d! / 2`,
is `(d - 2)`-transitive, primitive, simple, and contains no full `d`-cycle! -/
theorem even_non_pow_two_has_alternating_prefix_code (d : ℕ) (hd : 6 ≤ d)
    (heven : Even d) (hnpow : ¬ ∃ t : ℕ, d = 2 ^ t) :
    ∃ (X : Set (List (Fin 2))) (G : Subgroup (Perm (Fin d))),
      IsFiniteMaximalPrefixCode X ∧
      G = alternatingGroup (Fin d) ∧
      Nat.card G = Nat.factorial d / 2 ∧
      IsKTransitivePerm G (d - 2) ∧
      IsPrimitivePerm G ∧
      IsSimpleGroup G ∧
      ¬ HasFullCycle G := by
  have hd_pos : d ≠ 0 := by omega
  obtain ⟨a, m, hm_odd, hd_eq⟩ := Nat.exists_eq_two_pow_mul_odd hd_pos
  have ha_ge1 : 1 ≤ a := by
    by_contra h0; push Not at h0
    have ha0 : a = 0 := by omega
    subst ha0; simp at hd_eq
    obtain ⟨r, hr⟩ := heven; obtain ⟨s, hs⟩ := hm_odd; omega
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm1 : m = 1 := by obtain ⟨s, hs⟩ := hm_odd; omega
    subst hm1; simp at hd_eq; exact hnpow ⟨a, hd_eq⟩
  by_cases ha1 : a = 1
  · subst ha1
    have hd_2m : d = 2 * m := by simpa using hd_eq
    subst hd_2m
    have hspec := simple_group_eq_alternating hm_ge3 hm_odd
    exact ⟨firstReturns (baseDFA hm_ge3 .simple), baseConjGroup hm_ge3 hm_odd .simple,
      (firstReturns_isFiniteMaximalPrefixCode _ (baseDFA_eventuallyReturns hm_ge3 .simple)).1,
      hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
  · let q := 2 ^ (a - 1)
    have hq_ge2 : 2 ≤ q := by
      have : 1 ≤ a - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) this
    have hd_eq' : d = 2 * m * q := by
      rw [hd_eq]; dsimp only [q]
      have : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      rw [this]; ring
    subst hd_eq'
    have hspec := expanded_group_eq_alternating hm_ge3 hm_odd hq_ge2
    exact ⟨firstReturns (expandedDFA hm_ge3 hq_ge2), expandedConjGroup hm_ge3 hm_odd hq_ge2,
      (firstReturns_isFiniteMaximalPrefixCode _ (expandedDFA_eventuallyReturns hm_ge3 hq_ge2)).1,
      hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

end FullCyclesInPrefixCodes
