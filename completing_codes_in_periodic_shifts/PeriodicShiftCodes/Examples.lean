module

public import PeriodicShiftCodes.Overlap
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Examples from the Manuscript

This module formalizes the two concrete binary-alphabet examples from the manuscript:
1. **Example 2** (Section 2): Over the binary alphabet `AB := a | b`, consider the
   alternating periodic sequence `altSeq = (ab)^ℤ` and the singleton code `X₂ = {aba}`.
   - `X₂` is a code (`example2_isCode`).
   - Every unbordered factor of `PeriodicOrbit altSeq` (`[a]`, `[b]`, `[a, b]`, `[b, a]`)
     occurs as a factor of `aba`, so no unbordered factor is available to adjoin (`example2_unbordered_in_aba`).
   - `X₂` is incomplete in `PeriodicOrbit altSeq` (`example2_not_complete`).
   - `[a, b, a, b]` (which is `(ab)^2`) lies outside `Fact (WordMonoid X₂)` (`example2_abab_not_mem_fact`).
   - `insert [a, b, a, b] X₂` is a code (`example2_insert_abab_isCode`) and is complete in
     `PeriodicOrbit altSeq` (`example2_insert_abab_complete`).
2. **Section 3 Bordered Counterexample**: Over `AB`, consider the period-5 sequence
   `p5Seq = (ababa)^ℤ` and `X₃ = {[b], [b, a, b]}`.
   - `X₃` is a code (`counterexample_isCode`).
   - `[a, b, a, b, a]` (which is the bordered shortest period word `ababa`) is missing from
     `Fact (WordMonoid X₃)` (`counterexample_ababa_not_mem_fact`).
   - However, `insert [a, b, a, b, a] X₃` is NOT a code (`counterexample_insert_ababa_not_isCode`),
     witnessed by `(bab)(ababa)(b) = (b)(ababa)(bab)`.
-/

set_option autoImplicit false

namespace PeriodicShiftCodes

/-- Two-letter binary alphabet `{a, b}` for the manuscript examples. -/
inductive AB : Type
  | a
  | b
  deriving DecidableEq, Repr, Inhabited

instance : Fintype AB where
  elems := {.a, .b}
  complete x := by cases x <;> simp

section Example2

open AB

/-- The alternating bi-infinite sequence `(ab)^ℤ`: `a` at even indices, `b` at odd indices. -/
def altSeq (n : ℤ) : AB :=
  if n % 2 = 0 then a else b

theorem altSeq_hasSeqPeriod : HasSeqPeriod altSeq 2 := by
  refine ⟨by omega, fun n => ?_⟩
  simp [altSeq]

theorem altSeq_isPeriodic : IsPeriodic altSeq :=
  ⟨2, altSeq_hasSeqPeriod⟩

/-- `X₂ = {[a, b, a]}` from Example 2. -/
def ex2Code : Set (List AB) := {[a, b, a]}

theorem ex2Code_subset :
    ex2Code ⊆ ShiftFact (PeriodicOrbit altSeq) ∩ NonemptyWords AB := by
  intro w hw
  rcases hw with rfl
  refine ⟨?_, by simp [NonemptyWords]⟩
  rw [mem_shiftFact_periodicOrbit_iff]
  refine ⟨0, ?_⟩
  decide

/-- `X₂ = {aba}` is a code (every singleton of a nonempty word is a code). -/
theorem example2_isCode : IsCode ex2Code := by
  refine ⟨fun x hx => by rcases hx with rfl; simp, ?_⟩
  intro ws₁ ws₂ h₁ h₂ hflat
  have h1 : ∀ x ∈ ws₁, x = [a, b, a] := fun x hx => by simpa [ex2Code] using h₁ x hx
  have h2 : ∀ x ∈ ws₂, x = [a, b, a] := fun x hx => by simpa [ex2Code] using h₂ x hx
  have hrep : ∀ l : List (List AB), (∀ x ∈ l, x = [a, b, a]) → l = List.replicate l.length [a, b, a] := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.replicate_succ]
      rw [hl x (by simp)]
      congr 1
      exact ih (fun y hy => hl y (by simp [hy]))
  have hlen : ws₁.length = ws₂.length := by
    have hflat_len : ∀ l : List (List AB), (∀ x ∈ l, x = [a, b, a]) → l.flatten.length = 3 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        rw [hl x (by simp)]
        have ih1 := ih (fun y hy => hl y (by simp [hy]))
        simp [ih1]
        omega
    have h := congrArg List.length hflat
    rw [hflat_len ws₁ h1, hflat_len ws₂ h2] at h
    omega
  rw [hrep ws₁ h1, hrep ws₂ h2, hlen]

/-- Every unbordered factor of `PeriodicOrbit altSeq` is one of `a, b, ab, ba` and occurs in `aba`. -/
theorem example2_unbordered_in_aba {u : List AB}
    (huS : u ∈ ShiftFact (PeriodicOrbit altSeq)) (hu : Unbordered u) :
    IsFactor u [a, b, a] := by
  rw [mem_shiftFact_periodicOrbit_iff] at huS
  rcases huS with ⟨start, hu_eq⟩
  have hne : u ≠ [] := hu.1
  have hlen_lt : u.length < 3 := by
    by_contra hge
    have h3 : 3 ≤ u.length := Nat.le_of_not_lt hge
    by_cases heven : u.length % 2 = 0
    · have h4 : 4 ≤ u.length := by omega
      have hbd : u.take 2 = u.drop (u.length - 2) := by
        apply List.ext_getElem (by simp; omega)
        intro idx hi₁ hi₂
        simp only [List.getElem_take, List.getElem_drop]
        have hidx1 : idx < u.length := by simp at hi₁; omega
        have hidx2 : u.length - 2 + idx < u.length := by simp at hi₁; omega
        have hidx1' : idx < (seqBlock altSeq start u.length).length := by simp; omega
        have hidx2' : u.length - 2 + idx < (seqBlock altSeq start u.length).length := by simp; omega
        have hu1 : u[idx]'hidx1 = (seqBlock altSeq start u.length)[idx]'hidx1' := by congr 1
        have hu2 : u[u.length - 2 + idx]'hidx2 = (seqBlock altSeq start u.length)[u.length - 2 + idx]'hidx2' := by congr 1
        rw [hu1, hu2]
        simp only [seqBlock, List.getElem_ofFn, altSeq]
        have hdiff : (start + ((u.length - 2 + idx : ℕ) : ℤ)) % 2 = (start + (idx : ℤ)) % 2 := by
          have : ((u.length - 2 + idx : ℕ) : ℤ) = (idx : ℤ) + ((u.length - 2 : ℕ) : ℤ) := by omega
          omega
        rw [hdiff]
      have hpref : u.take 2 <+: u := List.take_prefix 2 u
      have hsuf : u.take 2 <:+ u := by rw [hbd]; exact List.drop_suffix _ _
      exact hu.2 (u.take 2) (by
        have hlen2 : (u.take 2).length = 2 := by simp; omega
        intro h; rw [h] at hlen2; simp at hlen2) (by simp; omega) ⟨hpref, hsuf⟩
    · have hbd : u.take 1 = u.drop (u.length - 1) := by
        apply List.ext_getElem (by simp; omega)
        intro idx hi₁ hi₂
        simp only [List.getElem_take, List.getElem_drop]
        have hidx1 : idx < u.length := by simp at hi₁; omega
        have hidx2 : u.length - 1 + idx < u.length := by simp at hi₁; omega
        have hidx1' : idx < (seqBlock altSeq start u.length).length := by simp; omega
        have hidx2' : u.length - 1 + idx < (seqBlock altSeq start u.length).length := by simp; omega
        have hu1 : u[idx]'hidx1 = (seqBlock altSeq start u.length)[idx]'hidx1' := by congr 1
        have hu2 : u[u.length - 1 + idx]'hidx2 = (seqBlock altSeq start u.length)[u.length - 1 + idx]'hidx2' := by congr 1
        rw [hu1, hu2]
        simp only [seqBlock, List.getElem_ofFn, altSeq]
        have hdiff : (start + ((u.length - 1 + idx : ℕ) : ℤ)) % 2 = (start + (idx : ℤ)) % 2 := by omega
        rw [hdiff]
      have hpref : u.take 1 <+: u := List.take_prefix 1 u
      have hsuf : u.take 1 <:+ u := by rw [hbd]; exact List.drop_suffix _ _
      exact hu.2 (u.take 1) (by
        have hlen1 : (u.take 1).length = 1 := by simp; omega
        intro h; rw [h] at hlen1; simp at hlen1) (by simp; omega) ⟨hpref, hsuf⟩
  have hstart_eq : seqBlock altSeq start u.length = seqBlock altSeq (start % 2) u.length := by
    apply List.ext_getElem (by simp)
    intro idx hi₁ hi₂
    simp only [seqBlock, List.getElem_ofFn, altSeq]
    have : (start + (idx : ℤ)) % 2 = (start % 2 + (idx : ℤ)) % 2 := by omega
    rw [this]
  rw [hstart_eq] at hu_eq
  have hm : start % 2 = 0 ∨ start % 2 = 1 := by omega
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
  rcases hm with hm0 | hm1
  · rw [hm0] at hu_eq
    rcases Nat.lt_trichotomy u.length 2 with h1 | h2 | h3
    · have hu1 : u.length = 1 := by omega
      rw [hu1] at hu_eq; rw [hu_eq]; refine ⟨[], [b, a], by decide⟩
    · rw [h2] at hu_eq; rw [hu_eq]; refine ⟨[], [a], by decide⟩
    · omega
  · rw [hm1] at hu_eq
    rcases Nat.lt_trichotomy u.length 2 with h1 | h2 | h3
    · have hu1 : u.length = 1 := by omega
      rw [hu1] at hu_eq; rw [hu_eq]; refine ⟨[a], [a], by decide⟩
    · rw [h2] at hu_eq; rw [hu_eq]; refine ⟨[a], [], by decide⟩
    · omega

/-- Helper: in any concatenation of `[a, b, a]`, `[b, a, b]` cannot occur as a factor. -/
private theorem no_bab_in_ex2_flatten (ws : List (List AB)) (hws : ∀ x ∈ ws, x ∈ ex2Code) :
    ¬IsFactor [b, a, b] ws.flatten := by
  have h1 : ∀ x ∈ ws, x = [a, b, a] := fun x hx => by simpa [ex2Code] using hws x hx
  clear hws
  rintro ⟨pre, suf, hsplit⟩
  have hidx : ∃ j : ℕ, j + 2 < ws.flatten.length ∧
      ws.flatten[j]? = some b ∧ ws.flatten[j + 2]? = some b := by
    refine ⟨pre.length, ?_, ?_, ?_⟩
    · have := congrArg List.length hsplit; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    · rw [← hsplit, List.append_assoc]; simp
    · rw [← hsplit, List.append_assoc, List.getElem?_append_right (by omega)]
      have heq : pre.length + 2 - pre.length = 2 := by omega
      rw [heq]; simp
  have hb_mod : ∀ (l : List (List AB)), (∀ x ∈ l, x = [a, b, a]) →
      ∀ j : ℕ, l.flatten[j]? = some b → j % 3 = 1 := by
    intro l hl
    induction l with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
      intro j hbj
      rw [hl x (by simp)] at hbj
      simp only [List.flatten_cons] at hbj
      rcases Nat.lt_trichotomy j 2 with hj2 | rfl | hj2
      · rcases j with _ | j
        · simp at hbj
        · rcases j with _ | j
          · simp
          · omega
      · simp at hbj
      · by_cases hj3 : j = 2
        · subst hj3; simp at hbj
        · have hj_ge : 3 ≤ j := by omega
          have hbj' : xs.flatten[j - 3]? = some b := by
            rw [List.getElem?_append_right (by simp; omega)] at hbj
            simpa using hbj
          have hmod := ih (fun y hy => hl y (by simp [hy])) (j - 3) hbj'
          omega
  rcases hidx with ⟨j, _, hjb0, hjb2⟩
  have hm0 := hb_mod ws h1 j hjb0
  have hm2 := hb_mod ws h1 (j + 2) hjb2
  omega

/-- `abab` is missing from `Fact (WordMonoid {aba})`. -/
theorem example2_abab_not_mem_fact :
    [a, b, a, b] ∉ Fact (WordMonoid ex2Code) := by
  rintro ⟨z, ⟨ws, hws, rfl⟩, hfac⟩
  have hbab : IsFactor [b, a, b] [a, b, a, b] := ⟨[a], [], by decide⟩
  exact no_bab_in_ex2_flatten ws hws (hbab.trans hfac)

theorem example2_not_complete : ¬CompleteIn (PeriodicOrbit altSeq) ex2Code := by
  intro hc
  apply example2_abab_not_mem_fact
  apply hc
  rw [mem_shiftFact_periodicOrbit_iff]
  exact ⟨0, by decide⟩

/-- `[a, b]` is unbordered, so Lemma 3 proves `{aba, abab}` is a code. -/
theorem example2_insert_abab_isCode : IsCode (insert [a, b, a, b] ex2Code) := by
  have hunb : Unbordered [a, b] := by
    refine ⟨by simp, fun v hvne hvlt ⟨hpref, hsuf⟩ => ?_⟩
    have hvlen : v.length < 2 := by simpa using hvlt
    have hvpos : 0 < v.length := List.length_pos_of_ne_nil hvne
    have hv1 : v.length = 1 := by omega
    rcases hpref with ⟨t1, ht1⟩
    rcases hsuf with ⟨t2, ht2⟩
    have hv_a : v = [a] := by
      cases v with
      | nil => simp at hv1
      | cons x xs =>
        have hxs : xs = [] := by cases xs with | nil => rfl | cons _ _ => simp at hv1
        subst hxs; simp at ht1; rw [ht1.1]
    rw [hv_a] at ht2
    cases t2 with
    | nil => simp at ht2
    | cons y ys =>
      cases ys with
      | nil => simp at ht2
      | cons _ _ => simp at ht2
  have hpow : [a, b, a, b] = wordPower [a, b] 2 := by decide
  rw [hpow]
  exact isCode_insert_wordPower_of_unbordered example2_isCode hunb (by omega)
    (by simpa [← hpow] using example2_abab_not_mem_fact)

/-- `{aba, abab}` is complete in `PeriodicOrbit altSeq`. -/
theorem example2_insert_abab_complete :
    CompleteIn (PeriodicOrbit altSeq) (insert [a, b, a, b] ex2Code) := by
  intro w hw
  rw [mem_shiftFact_periodicOrbit_iff] at hw
  rcases hw with ⟨start, hw_eq⟩
  have hstart_eq : seqBlock altSeq start w.length = seqBlock altSeq (start % 2) w.length := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp only [seqBlock, List.getElem_ofFn, altSeq]
    have : (start + (i : ℤ)) % 2 = (start % 2 + (i : ℤ)) % 2 := by omega
    rw [this]
  rw [hstart_eq] at hw_eq
  have hseq_add : ∀ (s : ℤ) (m n : ℕ),
      seqBlock altSeq s (m + n) = seqBlock altSeq s m ++ seqBlock altSeq (s + m) n := by
    intro s m n
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp only [seqBlock, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · rfl
    · congr 1; omega
  have hblock : ∀ k : ℕ, seqBlock altSeq 0 (4 * k) = wordPower [a, b, a, b] k := by
    intro k
    induction k with
    | zero => simp [seqBlock]
    | succ k ih =>
      rw [wordPower_succ, Nat.mul_succ, Nat.add_comm, hseq_add]
      have h4 : seqBlock altSeq (0 + (4 : ℕ)) (4 * k) = seqBlock altSeq 0 (4 * k) := by
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂
        simp only [seqBlock, List.getElem_ofFn, altSeq]
        have : ((0 + (4 : ℕ) : ℤ) + i) % 2 = (0 + (i : ℤ)) % 2 := by omega
        rw [this]
      have hhead : seqBlock altSeq 0 4 = [a, b, a, b] := by decide
      rw [hhead, h4, ih]
  have hm : start % 2 = 0 ∨ start % 2 = 1 := by omega
  rcases hm with hm0 | hm1
  · refine ⟨wordPower [a, b, a, b] (w.length + 1),
      wordPower_mem_wordMonoid (mem_wordMonoid_of_mem (Set.mem_insert _ _)) _, ?_⟩
    rw [← hblock, hw_eq, hm0]
    refine ⟨[], seqBlock altSeq (w.length : ℤ) (4 * (w.length + 1) - w.length), ?_⟩
    rw [List.nil_append]
    have hs := (hseq_add 0 w.length (4 * (w.length + 1) - w.length)).symm
    rw [Int.zero_add] at hs
    rw [hs]
    congr 1
    simp only [length_seqBlock]
    omega
  · refine ⟨wordPower [a, b, a, b] (w.length + 2),
      wordPower_mem_wordMonoid (mem_wordMonoid_of_mem (Set.mem_insert _ _)) _, ?_⟩
    rw [← hblock, hw_eq, hm1]
    refine ⟨[a], seqBlock altSeq (1 + (w.length : ℤ)) (4 * (w.length + 2) - 1 - w.length), ?_⟩
    have ha1 : [a] = seqBlock altSeq 0 1 := by decide
    rw [ha1, List.append_assoc]
    have hs1 := (hseq_add 1 w.length (4 * (w.length + 2) - 1 - w.length)).symm
    rw [hs1]
    have hs2 := (hseq_add 0 1 (w.length + (4 * (w.length + 2) - 1 - w.length))).symm
    rw [Int.zero_add, Int.natCast_one] at hs2
    rw [hs2]
    congr 1
    simp only [length_seqBlock]
    omega

end Example2

section BorderedCounterexample

open AB

/-- The period-5 sequence `(ababa)^ℤ`. -/
def p5Word : List AB := [a, b, a, b, a]

def p5Seq (n : ℤ) : AB :=
  if n.natMod 5 = 0 ∨ n.natMod 5 = 2 ∨ n.natMod 5 = 4 then a else b

theorem p5Seq_hasSeqPeriod : HasSeqPeriod p5Seq 5 := by
  refine ⟨by omega, fun n => ?_⟩
  change (if (n + 5).natMod 5 = 0 ∨ (n + 5).natMod 5 = 2 ∨ (n + 5).natMod 5 = 4 then a else b) =
    (if n.natMod 5 = 0 ∨ n.natMod 5 = 2 ∨ n.natMod 5 = 4 then a else b)
  have hmod : (n + 5).natMod 5 = n.natMod 5 := by
    simp only [Int.natMod]
    have : (n + 5) % 5 = n % 5 := by omega
    rw [this]
  rw [hmod]

theorem p5Seq_isPeriodic : IsPeriodic p5Seq :=
  ⟨5, p5Seq_hasSeqPeriod⟩

/-- `X₃ = {[b], [b, a, b]}` from Section 3. -/
def ex3Code : Set (List AB) := {[b], [b, a, b]}

theorem ex3Code_subset :
    ex3Code ⊆ ShiftFact (PeriodicOrbit p5Seq) ∩ NonemptyWords AB := by
  intro w hw
  rcases hw with rfl | rfl
  · refine ⟨(mem_shiftFact_periodicOrbit_iff.mpr ⟨1, by decide⟩), by simp [NonemptyWords]⟩
  · refine ⟨(mem_shiftFact_periodicOrbit_iff.mpr ⟨1, by decide⟩), by simp [NonemptyWords]⟩

/-- `X₃ = {b, bab}` is a code: each `a` forces the codeword `bab` and remaining `b`'s stand alone. -/
theorem counterexample_isCode : IsCode ex3Code := by
  refine ⟨fun x hx => by rcases hx with rfl | rfl <;> simp, ?_⟩
  intro ws₁ ws₂ h₁ h₂ hflat
  induction ws₁ generalizing ws₂ with
  | nil =>
    cases ws₂ with
    | nil => rfl
    | cons y ys =>
      have hy := h₂ y (by simp)
      rcases hy with rfl | rfl <;> simp at hflat
  | cons x xs ih =>
    cases ws₂ with
    | nil =>
      have hx := h₁ x (by simp)
      rcases hx with rfl | rfl <;> simp at hflat
    | cons y ys =>
      have hx := h₁ x (by simp)
      have hy := h₂ y (by simp)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq] at hflat
        rw [ih ys (fun z hz => h₁ z (by simp [hz])) (fun z hz => h₂ z (by simp [hz])) hflat.2]
      · simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq] at hflat
        cases xs with
        | nil => simp at hflat
        | cons x' xs' =>
          have hx' := h₁ x' (by simp)
          rcases hx' with rfl | rfl <;> simp at hflat
      · simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq] at hflat
        cases ys with
        | nil => simp at hflat
        | cons y' ys' =>
          have hy' := h₂ y' (by simp)
          rcases hy' with rfl | rfl <;> simp at hflat
      · simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq] at hflat
        rw [ih ys (fun z hz => h₁ z (by simp [hz])) (fun z hz => h₂ z (by simp [hz])) hflat.2.2.2]

/-- Helper: in any flattening of words from `ex3Code`, `[a, b, a]` never occurs as a factor. -/
private theorem no_aba_in_ex3_flatten (ws : List (List AB)) (hws : ∀ x ∈ ws, x ∈ ex3Code) :
    ¬IsFactor [a, b, a] ws.flatten := by
  have hadj : ∀ (l : List (List AB)), (∀ x ∈ l, x ∈ ex3Code) →
      ∀ j : ℕ, l.flatten[j]? = some a → l.flatten[j + 2]? ≠ some a := by
    intro l hl
    induction l with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
      intro j ha
      have hx := hl x (by simp)
      have hxs : ∀ y ∈ xs, y ∈ ex3Code := fun y hy => hl y (by simp [hy])
      rcases hx with rfl | rfl
      · simp only [List.flatten_cons, List.singleton_append] at ha ⊢
        rcases j with _ | j
        · simp at ha
        · simp only [List.getElem?_cons_succ] at ha ⊢
          exact ih hxs j ha
      · simp only [List.flatten_cons] at ha ⊢
        rcases Nat.lt_trichotomy j 2 with hj2 | rfl | hj2
        · rcases j with _ | j
          · simp at ha
          · rcases j with _ | j
            · intro ha2
              rw [List.getElem?_append_right (by simp)] at ha2
              have ha2' : xs.flatten[0]? = some a := by simpa using ha2
              cases xs with
              | nil => simp at ha2'
              | cons y ys =>
                rcases hxs y (by simp) with rfl | rfl <;> simp at ha2'
            · omega
        · simp at ha
        · have hj_ge : 3 ≤ j := by omega
          have ha' : xs.flatten[j - 3]? = some a := by
            rw [List.getElem?_append_right (by simp; omega)] at ha
            simpa using ha
          have ha2_eq : ([b, a, b] ++ xs.flatten)[j + 2]? = xs.flatten[j - 3 + 2]? := by
            rw [List.getElem?_append_right (by simp; omega)]
            congr 1; simp; omega
          rw [ha2_eq]
          exact ih hxs (j - 3) ha'
  rintro ⟨pre, suf, hsplit⟩
  have h1 : ws.flatten[pre.length]? = some a := by
    rw [← hsplit, List.append_assoc]; simp
  have h2 : ws.flatten[pre.length + 2]? = some a := by
    rw [← hsplit, List.append_assoc, List.getElem?_append_right (by omega)]
    have heq : pre.length + 2 - pre.length = 2 := by omega
    rw [heq]; simp
  exact hadj ws hws pre.length h1 h2

/-- `ababa` is missing from `Fact (WordMonoid {b, bab})`. -/
theorem counterexample_ababa_not_mem_fact :
    p5Word ∉ Fact (WordMonoid ex3Code) := by
  rintro ⟨z, ⟨ws, hws, rfl⟩, hfac⟩
  have haba : IsFactor [a, b, a] p5Word := ⟨[], [b, a], by decide⟩
  exact no_aba_in_ex3_flatten ws hws (haba.trans hfac)

/-- Adjoining the bordered shortest period word `ababa` to `{b, bab}` destroys the code property:
`(bab)(ababa)(b) = (b)(ababa)(bab)`. -/
theorem counterexample_insert_ababa_not_isCode :
    ¬IsCode (insert p5Word ex3Code) := by
  intro hc
  have h1 : ∀ x ∈ [[b, a, b], p5Word, [b]], x ∈ insert p5Word ex3Code := by
    intro x hx; simp [ex3Code] at hx ⊢; tauto
  have h2 : ∀ x ∈ [[b], p5Word, [b, a, b]], x ∈ insert p5Word ex3Code := by
    intro x hx; simp [ex3Code] at hx ⊢; tauto
  have heq := hc.2 [[b, a, b], p5Word, [b]] [[b], p5Word, [b, a, b]] h1 h2 (by decide)
  simp at heq

end BorderedCounterexample

end PeriodicShiftCodes
