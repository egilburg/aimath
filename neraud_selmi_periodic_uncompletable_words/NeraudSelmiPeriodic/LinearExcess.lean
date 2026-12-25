module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import NeraudSelmiPeriodic.Certificate
public import NeraudSelmiPeriodic.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Linear Excess for One Repeated Separator (Theorem 7 and Appendix B)

This module formalizes Section 5 (`\label{sec:lift}`) and Appendix B (`\label{app:lift}`) of
*A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words* (revision r4):
- Repeated-separator minimum length `sigma X t` and its equivalence with the height-exponent
  criterion for prefix codes (`exists_pow_not_mem_fact_iff_pow_height_not_mem_fact`).
- The explicit height-eight binary prefix seed `seedDict` and unbordered hole
  `seedHole = 00001011`, together with pure kernel-`decide` proofs of all Appendix B finite
  checks:
  1. All `2047` seed gaps of length `≤ 10` yield a boundary cycle (`seedDict_short_gaps_cycle`),
     hence every nonempty binary period of length `≤ 18` has a boundary cycle in `seedDict`
     (`seedDict_all_short_periods_cycle`).
  2. All seven explicit `19`-letter periods `u ++ v` (`seedTailPairs`) are acyclic in `seedDict`
     (`seedTailPairs_acyclic`).
  3. All heights `L ∈ [11, 82]` produce one of the seven tails (`computedTail_mem_seedTailPairs`).
- For every `k ≥ 88` (`k = 8 * L + j`, `0 ≤ j < 8`, `δ = ⌈(L - 1) / 9⌉ = (L + 7) / 9`,
  `M = L - δ`):
  - The binary prefix code `liftCode k` of height `k` and rooted failure `liftRoot k` satisfy
    `sigma ↑(liftCode k) (liftRoot k) = 10 * M + 1 - j` (**Theorem 7**, first part).
  - The unique-rooted-failure incomplete binary prefix code `uniqueRootCode k` of height `k`
    has `liftRoot k` as its unique length-`k` word outside `Pref(WordMonoid ↑(uniqueRootCode k))`
    and satisfies `10 * M + 1 - j ≤ sigma ↑(uniqueRootCode k) (liftRoot k)` (**Theorem 7**,
    second part).
  - Consequently, no uniform additive bound `k + C` holds, even when the root may be chosen
    (`theorem_7_refutes_uniform_additive_bound`).
-/

set_option autoImplicit false

namespace NeraudSelmiPeriodic

open NeraudSelmiPeriodic.Foundation

section SigmaDefinition

variable {A : Type*}

/-- The repeated-separator minimum length
`σ_X(t) = min { |s| : s ∈ A* , ∃ m ≥ 1, (t ++ s)^m ∉ Fact(X*) }`.
For a nonempty finite prefix code `X` of height `k` and `t` of length `k` outside `Pref(X*)`,
`∃ m ≥ 1, (t ++ s)^m ∉ Fact(X*)` is equivalent to `(t ++ s)^k ∉ Fact(X*)` by Lemmas 2 and 3. -/
noncomputable def sigma (X : Set (List A)) (t : List A) : ℕ :=
  sInf {n : ℕ | ∃ s : List A, s.length = n ∧
    ∃ m : ℕ, 1 ≤ m ∧ wordPower (t ++ s) m ∉ Fact (WordMonoid X)}

theorem exists_pow_not_mem_fact_iff_pow_height_not_mem_fact
    {k : ℕ} (X : Finset (List A)) (hX : X.Nonempty)
    (hprefix : IsPrefixCode (X : Set (List A)))
    (hheight : HasMaxHeight (X : Set (List A)) k)
    (t s : List A) (ht_len : t.length = k)
    (ht_pref : t ∉ Pref (WordMonoid (X : Set (List A)))) :
    (∃ m : ℕ, 1 ≤ m ∧ wordPower (t ++ s) m ∉ Fact (WordMonoid (X : Set (List A)))) ↔
      wordPower (t ++ s) k ∉ Fact (WordMonoid (X : Set (List A))) := by
  have hne : ∀ x ∈ X, x ≠ [] := fun x hx => hprefix.1 x (Finset.mem_coe.mpr hx)
  have hk_pos : 1 ≤ k := by
    obtain ⟨x, hxX⟩ := hX
    have hx_ne := hne x hxX
    have hx_pos := List.length_pos_iff.mpr hx_ne
    have hx_le := hheight x (Finset.mem_coe.mpr hxX)
    omega
  have hv : t ++ s ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_append, ht_len, List.length_nil] at hlen
    omega
  have h2 := lemma_2_boundary_cycle_iff X hX hne (t ++ s) hv
  have h3 := lemma_3_prefix_cycle_iff_pow X hX hprefix hheight t s ht_len ht_pref
  constructor
  · rintro ⟨m, hm, hm_not⟩ hk_mem
    have hcyc := h3.mpr hk_mem
    exact hm_not (h2.mp hcyc m hm)
  · intro hk_not
    exact ⟨k, hk_pos, hk_not⟩

theorem sigma_eq_sInf_height_pow
    {k : ℕ} (X : Finset (List A)) (hX : X.Nonempty)
    (hprefix : IsPrefixCode (X : Set (List A)))
    (hheight : HasMaxHeight (X : Set (List A)) k)
    (t : List A) (ht_len : t.length = k)
    (ht_pref : t ∉ Pref (WordMonoid (X : Set (List A)))) :
    sigma (X : Set (List A)) t =
      sInf {n : ℕ | ∃ s : List A, s.length = n ∧
        wordPower (t ++ s) k ∉ Fact (WordMonoid (X : Set (List A)))} := by
  unfold sigma
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨s, hs, h⟩
  · exact ⟨s, hs, (exists_pow_not_mem_fact_iff_pow_height_not_mem_fact
      X hX hprefix hheight t s ht_len ht_pref).mp h⟩
  · exact ⟨s, hs, (exists_pow_not_mem_fact_iff_pow_height_not_mem_fact
      X hX hprefix hheight t s ht_len ht_pref).mpr h⟩

theorem sigma_le_of_witness {X : Set (List A)} {t s : List A} {m : ℕ}
    (hm : 1 ≤ m) (hnot : wordPower (t ++ s) m ∉ Fact (WordMonoid X)) :
    sigma X t ≤ s.length :=
  Nat.sInf_le ⟨s, rfl, m, hm, hnot⟩

theorem le_sigma_of_forall_lt {X : Set (List A)} {t : List A} {N : ℕ}
    (hex : ∃ s : List A, ∃ m : ℕ, 1 ≤ m ∧ wordPower (t ++ s) m ∉ Fact (WordMonoid X))
    (hlb : ∀ s : List A, s.length < N → ∀ m : ℕ, 1 ≤ m →
      wordPower (t ++ s) m ∈ Fact (WordMonoid X)) :
    N ≤ sigma X t := by
  rcases hex with ⟨s₀, m₀, hm₀, hnot₀⟩
  have hne : {n : ℕ | ∃ s : List A, s.length = n ∧
      ∃ m : ℕ, 1 ≤ m ∧ wordPower (t ++ s) m ∉ Fact (WordMonoid X)}.Nonempty :=
    ⟨s₀.length, s₀, rfl, m₀, hm₀, hnot₀⟩
  apply le_csInf hne
  rintro n ⟨s, rfl, m, hm, hnot⟩
  by_contra hlt
  exact hnot (hlb s (Nat.lt_of_not_le hlt) m hm)

theorem sigma_eq_of_bounds {X : Set (List A)} {t : List A} {N : ℕ}
    (hlb : ∀ s : List A, s.length < N → ∀ m : ℕ, 1 ≤ m →
      wordPower (t ++ s) m ∈ Fact (WordMonoid X))
    (hub : ∃ s : List A, s.length = N ∧ ∃ m : ℕ, 1 ≤ m ∧
      wordPower (t ++ s) m ∉ Fact (WordMonoid X)) :
    sigma X t = N := by
  rcases hub with ⟨s, hs_len, m, hm, hnot⟩
  apply le_antisymm
  · rw [← hs_len]
    exact sigma_le_of_witness hm hnot
  · exact le_sigma_of_forall_lt ⟨s, m, hm, hnot⟩ hlb

theorem exists_pow_not_mem_fact_of_incomplete {X : Set (List A)} (t : List A)
    {k : ℕ} (hk : 1 ≤ k) (hincomp : ∃ w : List A, w ∉ Fact (WordMonoid X)) :
    ∃ s : List A, wordPower (t ++ s) k ∉ Fact (WordMonoid X) := by
  obtain ⟨w, hw⟩ := hincomp
  refine ⟨w, fun hfact => hw ?_⟩
  have h1 : w <:+: wordPower (t ++ w) 1 := ⟨t, [], by simp⟩
  have h2 : wordPower (t ++ w) 1 <:+: wordPower (t ++ w) k := by
    have hk_eq : k = 1 + (k - 1) := by omega
    refine ⟨[], wordPower (t ++ w) (k - 1), ?_⟩
    conv_rhs => rw [hk_eq, wordPower_add]
    simp
  exact mem_fact_of_infix (List.IsInfix.trans h1 h2) hfact

end SigmaDefinition

section SeedCodeAndAppendixB

open CodeDegree.Periodic (words)

/-- The unbordered seed root `t = 00001011` of length 8 (`\label{sec:lift}`). -/
def seedHole : List Bool :=
  [false, false, false, false, true, false, true, true]

/-- The 21 six-bit prefixes `E` whose extensions to length 8 (except `seedHole`) form the long
codewords of the height-eight seed `X`. -/
def seedE : List (List Bool) :=
  [[false, false, false, false, false, true], [false, false, false, false, true, false], [false, false, false, true, false, false], [false, false, false, true, true, false], [false, false, false, true, true, true], [false, false, true, false, false, false], [false, false, true, false, true, false], [false, false, true, false, true, true], [false, false, true, true, false, false], [false, false, true, true, true, false], [false, true, false, true, false, true], [false, true, false, true, true, false], [false, true, false, true, true, true], [false, true, true, false, false, true], [false, true, true, false, true, true], [false, true, true, true, false, true], [false, true, true, true, true, true], [true, false, false, false, false, true], [true, false, true, false, false, true], [true, true, false, false, false, true], [true, true, true, false, false, true]]

/-- Ordered list of codewords of the height-eight seed `X`. -/
def seedDictList : List (List Bool) :=
  (words 6).filter (fun w => !seedE.contains w) ++
  (words 8).filter (fun w => seedE.contains (w.take 6) && w != seedHole)

/-- The height-eight binary prefix code `X` (`\label{sec:lift}`). -/
def seedDict : Finset (List Bool) :=
  seedDictList.toFinset

theorem mem_seedDict_iff {w : List Bool} :
    w ∈ seedDict ↔ w ∈ seedDictList := by
  simp [seedDict]

private theorem mem_words_length_bool (w : List Bool) : w ∈ words w.length := by
  induction w with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp [words, List.mem_map, ih]

theorem seedDict_nonempty : seedDict.Nonempty :=
  ⟨[false, false, false, false, false, false], mem_seedDict_iff.mpr (by decide)⟩

private theorem length_mem_words {n : ℕ} {w : List Bool} (hw : w ∈ words n) : w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [words, List.mem_singleton] at hw
    simp [hw]
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih hu]

theorem seedDict_len_six_or_eight :
    ∀ x ∈ seedDict, x.length = 6 ∨ x.length = 8 := by
  intro x hx
  rw [mem_seedDict_iff, seedDictList, List.mem_append, List.mem_filter, List.mem_filter] at hx
  rcases hx with ⟨hx6, _⟩ | ⟨hx8, _⟩
  · exact Or.inl (length_mem_words hx6)
  · exact Or.inr (length_mem_words hx8)

theorem seedDict_hasMaxHeight : HasMaxHeight (seedDict : Set (List Bool)) 8 := by
  intro x hx
  rcases seedDict_len_six_or_eight x (Finset.mem_coe.mp hx) with h6 | h8 <;> omega

theorem seedDict_height_eq : Height seedDict seedDict_nonempty = 8 := by
  apply le_antisymm
  · exact height_le_iff.mpr seedDict_hasMaxHeight
  · have hmem : [false, false, false, false, false, true, false, false] ∈ seedDict := mem_seedDict_iff.mpr (by decide)
    have hle := le_height_of_mem (hX := seedDict_nonempty) hmem
    have hlen : ([false, false, false, false, false, true, false, false]).length = 8 := by decide
    omega

theorem seedDict_isPrefixCode : IsPrefixCode (seedDict : Set (List Bool)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases seedDict_len_six_or_eight x (Finset.mem_coe.mp hx) with h6 | h8
    · intro hnil; rw [hnil] at h6; simp at h6
    · intro hnil; rw [hnil] at h8; simp at h8
  · intro x hx y hy hpref
    have hx' : x ∈ seedDictList := mem_seedDict_iff.mp (Finset.mem_coe.mp hx)
    have hy' : y ∈ seedDictList := mem_seedDict_iff.mp (Finset.mem_coe.mp hy)
    rw [seedDictList, List.mem_append, List.mem_filter, List.mem_filter] at hx' hy'
    rcases hpref with ⟨c, hc⟩
    have hlen_le : x.length ≤ y.length := by rw [← hc, List.length_append]; omega
    rcases hx' with ⟨hx6, hxE⟩ | ⟨hx8, hxE⟩ <;> rcases hy' with ⟨hy6, hyE⟩ | ⟨hy8, hyE⟩
    · have h6x := length_mem_words hx6
      have h6y := length_mem_words hy6
      have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hc; simp only [List.length_append] at this; omega)
      subst hc0; simpa using hc
    · have h6x := length_mem_words hx6
      have htake : y.take 6 = x := by
        rw [← hc, ← h6x, List.take_left]
      simp only [Bool.not_eq_true'] at hxE
      simp only [Bool.and_eq_true, bne_iff_ne] at hyE
      rw [htake] at hyE
      rw [hxE] at hyE
      simp at hyE
    · have h8x := length_mem_words hx8
      have h6y := length_mem_words hy6
      omega
    · have h8x := length_mem_words hx8
      have h8y := length_mem_words hy8
      have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hc; simp only [List.length_append] at this; omega)
      subst hc0; simpa using hc

theorem seedHole_length : seedHole.length = 8 := by
  decide

theorem seedHole_unbordered :
    ∀ b : List Bool, b ≠ [] → b.length < seedHole.length → ¬ (b <+: seedHole ∧ b <:+ seedHole) := by
  intro b hne hlt ⟨⟨s, hs⟩, ⟨p, hp⟩⟩
  have htake : seedHole.take b.length = b := by
    rw [← hs, List.take_left]
  have hdrop : seedHole.drop (seedHole.length - b.length) = b := by
    have hlen : seedHole.length = p.length + b.length := by rw [← hp, List.length_append]
    rw [hlen, Nat.add_sub_cancel, ← hp, List.drop_left]
  have hb : b.length ∈ [1, 2, 3, 4, 5, 6, 7] := by
    have hpos : 0 < b.length := List.length_pos_iff.mpr hne
    have hlt8 : b.length < 8 := by simpa [seedHole_length] using hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hall : ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all
      (fun k => !(seedHole.drop (seedHole.length - k) == seedHole.take k)) = true := by
    decide
  have h1 := List.all_eq_true.mp hall b.length hb
  rw [htake, hdrop] at h1
  simp at h1

private theorem seedHole_take6_mem_seedE : seedE.contains (seedHole.take 6) = true := by
  decide

theorem seedHole_not_mem_pref : seedHole ∉ Pref (WordMonoid (seedDict : Set (List Bool))) := by
  rintro ⟨right, tokens, htokens, hword⟩
  cases tokens with
  | nil =>
    have h := congrArg List.length hword
    simp [seedHole_length] at h
    omega
  | cons first rest =>
    have hmem : first ∈ seedDictList :=
      mem_seedDict_iff.mp (Finset.mem_coe.mp (htokens first (by simp)))
    rw [seedDictList, List.mem_append, List.mem_filter, List.mem_filter] at hmem
    simp only [List.flatten_cons] at hword
    rcases hmem with ⟨hf6, hfE⟩ | ⟨hf8, hfE⟩
    · have hlen6 := length_mem_words hf6
      have htake6 : first = seedHole.take 6 := by
        have h := congrArg (List.take 6) hword
        rw [List.take_left' hlen6,
          List.take_append_of_le_length (by rw [seedHole_length]; omega)] at h
        exact h
      rw [htake6, seedHole_take6_mem_seedE] at hfE
      simp at hfE
    · have hlen8 := length_mem_words hf8
      have htake8 : first = seedHole := by
        have h := congrArg (List.take 8) hword
        rw [List.take_left' hlen8,
          List.take_append_of_le_length (by rw [seedHole_length]),
          List.take_of_length_le (by rw [seedHole_length])] at h
        exact h
      simp only [Bool.and_eq_true, bne_iff_ne] at hfE
      exact hfE.2 htake8

theorem seedDict_window_edge {w : List Bool} (hw : w.length = 8) (hne : w ≠ seedHole) :
    (seedE.contains (w.take 6) = true ∧ w ∈ seedDict) ∨
    (seedE.contains (w.take 6) = false ∧ w.take 6 ∈ seedDict) := by
  have hw8 : w ∈ words 8 := hw ▸ mem_words_length_bool w
  have h6 : (w.take 6).length = 6 := by simp [hw]
  have hw6 : w.take 6 ∈ words 6 := by simpa [h6] using mem_words_length_bool (w.take 6)
  cases hE : seedE.contains (w.take 6) with
  | true =>
    refine Or.inl ⟨rfl, mem_seedDict_iff.mpr ?_⟩
    rw [seedDictList, List.mem_append, List.mem_filter, List.mem_filter]
    right
    exact ⟨hw8, Bool.and_eq_true_iff.mpr ⟨hE, bne_iff_ne.mpr hne⟩⟩
  | false =>
    refine Or.inr ⟨rfl, mem_seedDict_iff.mpr ?_⟩
    rw [seedDictList, List.mem_append, List.mem_filter, List.mem_filter]
    left
    refine ⟨hw6, ?_⟩
    simpa [Bool.not_eq_true'] using hE

theorem seedDict_boundaryCycle_of_no_seedHole (v : List Bool) (hv : v ≠ [])
    (hno : ∀ i : Fin v.length, streamBlock v hv i.val 8 ≠ seedHole) :
    HasBoundaryCycle (seedDict : Set (List Bool)) v hv := by
  have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
  have hedge : ∀ i : Fin v.length,
      ∃ j : Fin v.length, BoundaryEdge (seedDict : Set (List Bool)) v hv i j := by
    intro i
    let w := streamBlock v hv i.val 8
    have hw_len : w.length = 8 := length_streamBlock v hv i.val 8
    rcases seedDict_window_edge hw_len (hno i) with ⟨_, h8⟩ | ⟨_, h6⟩
    · refine ⟨⟨(i.val + w.length) % v.length, Nat.mod_lt _ hv_pos⟩,
        w, Finset.mem_coe.mpr h8, ?_, rfl⟩
      rw [hw_len]
    · refine ⟨⟨(i.val + (w.take 6).length) % v.length, Nat.mod_lt _ hv_pos⟩,
        w.take 6, Finset.mem_coe.mpr h6, ?_, rfl⟩
      have hxlen : (w.take 6).length = 6 := by simp [hw_len]
      rw [hxlen]
      have hsplit : w = streamBlock v hv i.val 6 ++ streamBlock v hv (i.val + 6) 2 :=
        streamBlock_add v hv i.val 6 2
      change streamBlock v hv i.val 6 = w.take 6
      rw [hsplit, List.take_left' (by simp)]
  let next : Fin v.length → Fin v.length := fun i => Classical.choose (hedge i)
  have hnext : ∀ i : Fin v.length, BoundaryEdge (seedDict : Set (List Bool)) v hv i (next i) :=
    fun i => Classical.choose_spec (hedge i)
  let walk : ℕ → Fin v.length := fun k => Nat.iterate next k ⟨0, hv_pos⟩
  have hwalk_seg : ∀ (p d : ℕ),
      BoundaryWalk (seedDict : Set (List Bool)) v hv (walk p) (walk (p + d)) d := by
    intro p d
    induction d generalizing p with
    | zero => exact BoundaryWalk.refl _
    | succ d ih =>
      have hstep : walk (p + 1) = next (walk p) := by
        simp [walk, Function.iterate_succ_apply']
      have h1 : BoundaryEdge (seedDict : Set (List Bool)) v hv (walk p) (walk (p + 1)) := by
        rw [hstep]
        exact hnext (walk p)
      have h2 := ih (p + 1)
      have hidx : p + 1 + d = p + (d + 1) := by omega
      rw [hidx] at h2
      exact BoundaryWalk.step h1 h2
  let f : Fin (v.length + 1) → Fin v.length := fun k => walk k.val
  have hcard : Fintype.card (Fin v.length) < Fintype.card (Fin (v.length + 1)) := by simp
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hcyc := hwalk_seg a.val (b.val - a.val)
    have hidx : a.val + (b.val - a.val) = b.val := by omega
    rw [hidx] at hcyc
    have hfab' : walk b.val = walk a.val := hfab.symm
    rw [hfab'] at hcyc
    exact ⟨walk a.val, b.val - a.val, by omega, hcyc⟩
  · have hcyc := hwalk_seg b.val (a.val - b.val)
    have hidx : b.val + (a.val - b.val) = a.val := by omega
    rw [hidx] at hcyc
    have hfab' : walk a.val = walk b.val := hfab
    rw [hfab'] at hcyc
    exact ⟨walk b.val, a.val - b.val, by omega, hcyc⟩

/-! ### Bit-packed kernel `decide` checker for Appendix B (`\label{app:lift}`) -/

/-- LSB-first bit packing of a binary word `w : List Bool`. -/
def encodeLSB : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * encodeLSB bs

private def eMaskLSB : ℕ := 4994567763215323408
private def holeLSB : ℕ := 208

private def stepWord (p streamLSB i : ℕ) : Option ℕ :=
  let w8 := (streamLSB >>> i) &&& 255
  if w8 == holeLSB then none
  else
    let w6 := w8 &&& 63
    let adv := if ((eMaskLSB >>> w6) &&& 1) == 1 then 8 else 6
    some ((i + adv) % p)

private def walkReturns (p streamLSB target : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | rem + 1, cur =>
    match stepWord p streamLSB cur with
    | none => false
    | some nxt => nxt == target || walkReturns p streamLSB target rem nxt

private def hasCycleWord (p wLSB : ℕ) : Bool :=
  let streamLSB := wLSB ||| (wLSB <<< p) ||| (wLSB <<< (2 * p))
  walkReturns p streamLSB 1 5 1 ||
  walkReturns p streamLSB 2 5 2 ||
  walkReturns p streamLSB 3 5 3 ||
  walkReturns p streamLSB 4 5 4 ||
  walkReturns p streamLSB 5 5 5 ||
  walkReturns p streamLSB 7 5 7

private def forallBits (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, acc => f acc
  | n + 1, acc => forallBits f n acc && forallBits f n (acc ||| (1 <<< n))

private def checkSeedGapLen (len : ℕ) : Bool :=
  let p := 8 + len
  forallBits (fun sLSB => hasCycleWord p (holeLSB ||| (sLSB <<< 8))) len 0

private theorem holeLSB_eq : encodeLSB seedHole = holeLSB := by
  decide

private theorem eMaskLSB_spec_check :
    (words 6).all (fun w => (((eMaskLSB >>> encodeLSB w) &&& 1) == 1) == seedE.contains w) = true := by
  decide

private theorem seedGaps_0_8_ok : (List.range 9).all checkSeedGapLen = true := by
  decide

private theorem seedGaps_9_ok : checkSeedGapLen 9 = true := by
  decide

private theorem seedGaps_10a_ok :
    forallBits (fun sLSB => hasCycleWord 18 (holeLSB ||| (sLSB <<< 8))) 9 0 = true := by
  decide

private theorem seedGaps_10b_ok :
    forallBits (fun sLSB => hasCycleWord 18 (holeLSB ||| (sLSB <<< 8))) 9 512 = true := by
  decide

private theorem seedGaps_10_ok : checkSeedGapLen 10 = true := by
  change (forallBits (fun sLSB => hasCycleWord 18 (holeLSB ||| (sLSB <<< 8))) 9 0 &&
    forallBits (fun sLSB => hasCycleWord 18 (holeLSB ||| (sLSB <<< 8))) 9 (0 ||| (1 <<< 9))) = true
  have h1 : 0 ||| (1 <<< 9) = 512 := by decide
  rw [h1, seedGaps_10a_ok, seedGaps_10b_ok]
  rfl

private theorem testBit_add_pow2_of_lt {a n i : ℕ} (hi : i < n) :
    (a + 2 ^ n).testBit i = a.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
  rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
  have htwo : 2 ∣ 2 ^ (n - i) := dvd_pow_self 2 (by omega)
  rcases htwo with ⟨k, hk⟩
  rw [hk, Nat.add_mul_mod_self_left]

private theorem add_mul_pow2_eq_or_shiftLeft (a b n : ℕ) (ha : a < 2 ^ n) :
    a + b * 2 ^ n = a ||| (b <<< n) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < n
  · have hnot : ¬ (k ≥ n) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
    rw [hpow]
    have hmul : b * (2 ^ k * 2 ^ (n - k)) = (b * 2 ^ (n - k)) * 2 ^ k := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
    have htwo : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
    rcases htwo with ⟨m, hm⟩
    rw [hm, show b * (2 * m) = (b * m) * 2 by ring, Nat.add_mul_mod_self_right]
  · have hge : k ≥ n := by omega
    have hlt_a : a < 2 ^ k := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge)
    have ha0 : a.testBit k = false := Nat.testBit_lt_two_pow hlt_a
    simp only [ha0, Bool.false_or, hge, decide_true, Bool.true_and]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (a + b * 2 ^ n) / 2 ^ n = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

private theorem forallBits_spec (f : ℕ → Bool) (n acc : ℕ)
    (hacc : ∀ i, i < n → acc.testBit i = false)
    (hchk : forallBits f n acc = true) :
    ∀ x : ℕ, x < 2 ^ n → f (acc ||| x) = true := by
  induction n generalizing acc with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simpa [forallBits] using hchk
  | succ n ih =>
    intro x hx
    simp only [forallBits, Bool.and_eq_true] at hchk
    have h0 := ih acc (fun i hi => hacc i (by omega)) hchk.1
    have hacc1 : ∀ i, i < n → (acc ||| (1 <<< n)).testBit i = false := by
      intro i hi
      simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨hacc i (by omega), by omega⟩
    have h1 := ih (acc ||| (1 <<< n)) hacc1 hchk.2
    by_cases hxn : x.testBit n = true
    · have hle : 2 ^ n ≤ x := by
        by_contra hlt
        have htb : x.testBit n = false := Nat.testBit_lt_two_pow (Nat.lt_of_not_le hlt)
        rw [htb] at hxn
        simp at hxn
      let y := x - 2 ^ n
      have hy_lt : y < 2 ^ n := by
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, mul_two]
        omega
      have hx_eq : acc ||| x = (acc ||| (1 <<< n)) ||| y := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hin : i = n
        · subst hin
          have hy_false : y.testBit i = false := Nat.testBit_lt_two_pow hy_lt
          simp [hxn, hy_false]
        · have hy_eq : y.testBit i = x.testBit i := by
            by_cases hil : i < n
            · have hadd : x = y + 2 ^ n := by dsimp [y]; omega
              rw [hadd, testBit_add_pow2_of_lt hil]
            · have hge : n + 1 ≤ i := by omega
              have hpx : x < 2 ^ i := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge)
              have hpy : y < 2 ^ i := lt_of_lt_of_le hy_lt (Nat.pow_le_pow_right (by omega) (by omega))
              rw [Nat.testBit_lt_two_pow hpx, Nat.testBit_lt_two_pow hpy]
          have hni : decide (n = i) = false := decide_eq_false (Ne.symm hin)
          simp [hy_eq, hni]
      rw [hx_eq]
      exact h1 y hy_lt
    · have hxn_f : x.testBit n = false := Bool.eq_false_iff.mpr hxn
      have hx_lt : x < 2 ^ n := by
        by_contra hge
        have hle : 2 ^ n ≤ x := Nat.le_of_not_lt hge
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, mul_two]
        have hsub_lt : x - 2 ^ n < 2 ^ n := by omega
        have hx_eq : x = (x - 2 ^ n) + 1 * 2 ^ n := by omega
        have htb : x.testBit n = true := by
          rw [hx_eq, add_mul_pow2_eq_or_shiftLeft (x - 2 ^ n) 1 n hsub_lt]
          simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        rw [htb] at hxn_f
        simp at hxn_f
      exact h0 x hx_lt

private theorem encodeLSB_lt (w : List Bool) : encodeLSB w < 2 ^ w.length := by
  induction w with
  | nil => simp [encodeLSB]
  | cons b bs ih =>
    simp only [encodeLSB, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem encodeLSB_append (u v : List Bool) :
    encodeLSB (u ++ v) = encodeLSB u + encodeLSB v * 2 ^ u.length := by
  induction u with
  | nil => simp [encodeLSB]
  | cons b us ih =>
    simp only [List.cons_append, encodeLSB, List.length_cons, Nat.pow_succ]
    rw [ih]
    ring

private theorem encodeLSB_testBit (w : List Bool) (i : ℕ) :
    (encodeLSB w).testBit i = if h : i < w.length then w[i] else false := by
  induction w generalizing i with
  | nil => simp [encodeLSB]
  | cons b bs ih =>
    simp only [encodeLSB, List.length_cons]
    cases i with
    | zero =>
      cases b <;> simp [Nat.testBit_zero]
    | succ i' =>
      have hdiv : ((if b then 1 else 0) + 2 * encodeLSB bs) / 2 = encodeLSB bs := by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      rw [Nat.testBit_succ, hdiv, ih i']
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl

private theorem encodeLSB_streamWindow (w : List Bool) (hw : w ≠ []) (hw8 : 8 ≤ w.length)
    (i : ℕ) (hi : i < w.length) :
    let wLSB := encodeLSB w
    let streamLSB := wLSB ||| (wLSB <<< w.length) ||| (wLSB <<< (2 * w.length))
    (streamLSB >>> i) &&& 255 = encodeLSB (streamBlock w hw i 8) := by
  intro wLSB streamLSB
  apply Nat.eq_of_testBit_eq
  intro k
  have h255 : (255 : ℕ) = 2 ^ 8 - 1 := rfl
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, h255, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 8
  · simp only [hk, decide_true, Bool.and_true]
    have hlt_blk : k < (streamBlock w hw i 8).length := by simp [hk]
    rw [encodeLSB_testBit]; simp only [hlt_blk, ↓reduceDIte]
    simp only [streamBlock, List.getElem_ofFn, streamLetter]
    have hb_stream : streamLSB.testBit (i + k) = w[(i + k) % w.length]'(Nat.mod_lt _ (by omega)) := by
      dsimp [streamLSB, wLSB]
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hik1 : i + k < w.length
      · have h1 : (encodeLSB w).testBit (i + k) = w[i + k] := by
          rw [encodeLSB_testBit]; simp only [hik1, ↓reduceDIte]
        have hmod : (i + k) % w.length = i + k := Nat.mod_eq_of_lt hik1
        have hnot1 : ¬ w.length ≤ i + k := by omega
        have hnot2 : ¬ 2 * w.length ≤ i + k := by omega
        simp [h1, hnot1, hnot2, hmod]
      · by_cases hik2 : i + k < 2 * w.length
        · have hlt_w : encodeLSB w < 2 ^ (i + k) :=
            lt_of_lt_of_le (encodeLSB_lt w) (Nat.pow_le_pow_right (by omega) (by omega))
          have h0 : (encodeLSB w).testBit (i + k) = false := Nat.testBit_lt_two_pow hlt_w
          have hsub_lt : i + k - w.length < w.length := by omega
          have h1 : (encodeLSB w).testBit (i + k - w.length) = w[i + k - w.length] := by
            rw [encodeLSB_testBit]; simp only [hsub_lt, ↓reduceDIte]
          have hnot2 : ¬ 2 * w.length ≤ i + k := by omega
          have hmod : (i + k) % w.length = i + k - w.length := by
            have hsum : i + k = w.length + (i + k - w.length) := by omega
            conv_lhs => rw [hsum]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
          simp [h0, h1, hnot2, Nat.le_of_not_lt hik1, hmod]
        · have hlt_w : encodeLSB w < 2 ^ (i + k) :=
            lt_of_lt_of_le (encodeLSB_lt w) (Nat.pow_le_pow_right (by omega) (by omega))
          have h0 : (encodeLSB w).testBit (i + k) = false := Nat.testBit_lt_two_pow hlt_w
          have hlt_w2 : encodeLSB w < 2 ^ (i + k - w.length) :=
            lt_of_lt_of_le (encodeLSB_lt w) (Nat.pow_le_pow_right (by omega) (by omega))
          have h1 : (encodeLSB w).testBit (i + k - w.length) = false := Nat.testBit_lt_two_pow hlt_w2
          have hsub_lt : i + k - 2 * w.length < w.length := by omega
          have h2 : (encodeLSB w).testBit (i + k - 2 * w.length) = w[i + k - 2 * w.length] := by
            rw [encodeLSB_testBit]; simp only [hsub_lt, ↓reduceDIte]
          have hmod : (i + k) % w.length = i + k - 2 * w.length := by
            have hsum : i + k = w.length * 2 + (i + k - 2 * w.length) := by omega
            conv_lhs => rw [hsum]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
          simp [h0, h1, h2, Nat.le_of_not_lt hik2, hmod]
    simpa [Nat.add_comm] using hb_stream
  · simp only [hk, decide_false, Bool.and_false]
    rw [encodeLSB_testBit]; simp [hk]

private theorem encodeLSB_take6 (u : List Bool) (hu : u.length = 8) :
    encodeLSB (u.take 6) = encodeLSB u &&& 63 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := rfl
  simp only [Nat.testBit_and, h63, Nat.testBit_two_pow_sub_one, encodeLSB_testBit]
  have htake_len : (u.take 6).length = 6 := by simp [hu]
  by_cases hk : k < 6
  · have h1 : k < (u.take 6).length := by omega
    have h2 : k < u.length := by omega
    simp [h2, hk]
  · have h1 : ¬ k < (u.take 6).length := by omega
    simp [hk]

private theorem encodeLSB_inj {u v : List Bool} (hlen : u.length = v.length)
    (heq : encodeLSB u = encodeLSB v) : u = v := by
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have h := congrArg (fun n => n.testBit i) heq
  rw [encodeLSB_testBit, encodeLSB_testBit] at h; simp only [hi₁, hi₂, ↓reduceDIte] at h
  exact h

private theorem stepWord_sound (v : List Bool) (hv : v ≠ []) (hv8 : 8 ≤ v.length)
    (i nxt : ℕ) (hi : i < v.length)
    (hstep : stepWord v.length (encodeLSB v ||| (encodeLSB v <<< v.length) ||| (encodeLSB v <<< (2 * v.length))) i = some nxt) :
    ∃ hnxt : nxt < v.length,
      BoundaryEdge (seedDict : Set (List Bool)) v hv ⟨i, hi⟩ ⟨nxt, hnxt⟩ := by
  have hwin := encodeLSB_streamWindow v hv hv8 i hi
  dsimp only at hwin
  set streamLSB := encodeLSB v ||| (encodeLSB v <<< v.length) ||| (encodeLSB v <<< (2 * v.length))
  set w := streamBlock v hv i 8
  have hw_len : w.length = 8 := length_streamBlock v hv i 8
  dsimp [stepWord] at hstep
  rw [hwin] at hstep
  cases hbeq : (encodeLSB w == holeLSB) with
  | true =>
    rw [hbeq] at hstep
    simp at hstep
  | false =>
    rw [hbeq] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
    have hw_ne_hole : w ≠ seedHole := by
      intro heq
      rw [heq, holeLSB_eq, beq_self_eq_true] at hbeq
      simp at hbeq
    have hw6 : w.take 6 ∈ words 6 := by
      have : (w.take 6).length = 6 := by simp [hw_len]
      exact this ▸ mem_words_length_bool (w.take 6)
    have hE_chk := List.all_eq_true.mp eMaskLSB_spec_check (w.take 6) hw6
    rw [encodeLSB_take6 w hw_len] at hE_chk
    have hE_eq : (((eMaskLSB >>> (encodeLSB w &&& 63)) &&& 1) == 1) = seedE.contains (w.take 6) := by
      simpa using hE_chk
    rw [hE_eq] at hstep
    rcases seedDict_window_edge hw_len hw_ne_hole with ⟨hE_t, hw_mem⟩ | ⟨hE_f, hw6_mem⟩
    · rw [hE_t] at hstep
      simp only [↓reduceIte] at hstep
      have hnxt_lt : nxt < v.length := by rw [← hstep]; exact Nat.mod_lt _ (by omega)
      refine ⟨hnxt_lt, w, Finset.mem_coe.mpr hw_mem, ?_, ?_⟩
      · simp [w, hw_len]
      · simp [← hstep, hw_len]
    · rw [hE_f] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hnxt_lt : nxt < v.length := by rw [← hstep]; exact Nat.mod_lt _ (by omega)
      refine ⟨hnxt_lt, w.take 6, Finset.mem_coe.mpr hw6_mem, ?_, ?_⟩
      · have hxlen : (w.take 6).length = 6 := by simp [hw_len]
        rw [hxlen]
        have hsplit : w = streamBlock v hv i 6 ++ streamBlock v hv (i + 6) 2 :=
          streamBlock_add v hv i 6 2
        change streamBlock v hv i 6 = w.take 6
        rw [hsplit, List.take_left' (by simp)]
      · have hxlen : (w.take 6).length = 6 := by simp [hw_len]
        simp [← hstep, hxlen]

private theorem walkReturns_sound (v : List Bool) (hv : v ≠ []) (hv8 : 8 ≤ v.length)
    (target : ℕ) (htarg : target < v.length) :
    ∀ (rem cur : ℕ) (hcur : cur < v.length),
      walkReturns v.length (encodeLSB v ||| (encodeLSB v <<< v.length) ||| (encodeLSB v <<< (2 * v.length)))
        target rem cur = true →
      ∃ n : ℕ, 0 < n ∧
        BoundaryWalk (seedDict : Set (List Bool)) v hv ⟨cur, hcur⟩ ⟨target, htarg⟩ n := by
  intro rem
  induction rem with
  | zero =>
    intro cur _ hwalk
    simp [walkReturns] at hwalk
  | succ rem ih =>
    intro cur hcur hwalk
    simp only [walkReturns] at hwalk
    cases hst : stepWord v.length
        (encodeLSB v ||| (encodeLSB v <<< v.length) ||| (encodeLSB v <<< (2 * v.length))) cur with
    | none =>
      rw [hst] at hwalk
      simp at hwalk
    | some nxt =>
      rw [hst] at hwalk
      obtain ⟨hnxt, hedge⟩ := stepWord_sound v hv hv8 cur nxt hcur hst
      simp only [Bool.or_eq_true, beq_iff_eq] at hwalk
      rcases hwalk with rfl | hrec
      · exact ⟨1, by omega, BoundaryWalk.step hedge (BoundaryWalk.refl _)⟩
      · obtain ⟨n, hn, hwalk'⟩ := ih nxt hnxt hrec
        exact ⟨n + 1, by omega, BoundaryWalk.step hedge hwalk'⟩

private theorem hasCycleWord_sound (v : List Bool) (hv : v ≠ []) (hv8 : 8 ≤ v.length)
    (hchk : hasCycleWord v.length (encodeLSB v) = true) :
    HasBoundaryCycle (seedDict : Set (List Bool)) v hv := by
  dsimp [hasCycleWord] at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with ((((h1 | h2) | h3) | h4) | h5) | h7
  · obtain ⟨n, hn, hw⟩ := walkReturns_sound v hv hv8 1 (by omega) 5 1 (by omega) h1
    exact ⟨⟨1, by omega⟩, n, hn, hw⟩
  · obtain ⟨n, hn, hw⟩ := walkReturns_sound v hv hv8 2 (by omega) 5 2 (by omega) h2
    exact ⟨⟨2, by omega⟩, n, hn, hw⟩
  · obtain ⟨n, hn, hw⟩ := walkReturns_sound v hv hv8 3 (by omega) 5 3 (by omega) h3
    exact ⟨⟨3, by omega⟩, n, hn, hw⟩
  · obtain ⟨n, hn, hw⟩ := walkReturns_sound v hv hv8 4 (by omega) 5 4 (by omega) h4
    exact ⟨⟨4, by omega⟩, n, hn, hw⟩
  · obtain ⟨n, hn, hw⟩ := walkReturns_sound v hv hv8 5 (by omega) 5 5 (by omega) h5
    exact ⟨⟨5, by omega⟩, n, hn, hw⟩
  · obtain ⟨n, hn, hw⟩ := walkReturns_sound v hv hv8 7 (by omega) 5 7 (by omega) h7
    exact ⟨⟨7, by omega⟩, n, hn, hw⟩

/-- **Appendix B finite check 1**: Every seed gap `s` of length `≤ 10` yields a boundary cycle
in `seedDict` on `(seedHole ++ s)^∞`. -/
theorem seedDict_short_gaps_cycle (s : List Bool) (hs : s.length ≤ 10) :
    ∃ hv : seedHole ++ s ≠ [], HasBoundaryCycle (seedDict : Set (List Bool)) (seedHole ++ s) hv := by
  have hv : seedHole ++ s ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [seedHole_length] at hlen
  have hv8 : 8 ≤ (seedHole ++ s).length := by simp [seedHole_length]
  refine ⟨hv, hasCycleWord_sound (seedHole ++ s) hv hv8 ?_⟩
  have hlen_ok : checkSeedGapLen s.length = true := by
    by_cases h9 : s.length < 9
    · exact List.all_eq_true.mp seedGaps_0_8_ok s.length (List.mem_range.mpr h9)
    · by_cases heq9 : s.length = 9
      · rw [heq9]; exact seedGaps_9_ok
      · have heq10 : s.length = 10 := by omega
        rw [heq10]; exact seedGaps_10_ok
  dsimp [checkSeedGapLen] at hlen_ok
  have hfor := forallBits_spec
    (fun sLSB => hasCycleWord (8 + s.length) (holeLSB ||| (sLSB <<< 8)))
    s.length 0 (fun _ _ => by simp) hlen_ok (encodeLSB s) (encodeLSB_lt s)
  have henc : encodeLSB (seedHole ++ s) = holeLSB ||| (encodeLSB s <<< 8) := by
    rw [encodeLSB_append, holeLSB_eq, seedHole_length]
    exact add_mul_pow2_eq_or_shiftLeft holeLSB (encodeLSB s) 8 (by decide)
  have hplen : (seedHole ++ s).length = 8 + s.length := by simp [seedHole_length]
  rw [hplen, henc]
  simpa using hfor

/-- Every nonempty binary period `v` of length `≤ 18` has a boundary cycle in `seedDict`. -/
theorem seedDict_all_short_periods_cycle (v : List Bool) (hv : v ≠ []) (hv_le : v.length ≤ 18) :
    HasBoundaryCycle (seedDict : Set (List Bool)) v hv := by
  by_cases hex : ∃ i : Fin v.length, streamBlock v hv i.val 8 = seedHole
  · obtain ⟨i, hi⟩ := hex
    have hv8 : 8 ≤ v.length := by
      by_contra hlt
      have hv_lt8 : v.length < 8 := Nat.lt_of_not_le hlt
      let k := v.length
      let b := seedHole.take (8 - k)
      have hk_pos : 0 < k := List.length_pos_iff.mpr hv
      have hb_ne : b ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [b, List.length_take, seedHole_length, List.length_nil] at this
        omega
      have hb_lt : b.length < seedHole.length := by
        simp only [b, List.length_take, seedHole_length]
        omega
      have hb_pref : b <+: seedHole := List.take_prefix (8 - k) seedHole
      have hdrop_eq : seedHole.drop k = b := by
        apply List.ext_getElem
        · simp [b, seedHole_length]
        · intro j hj1 hj2
          simp only [List.getElem_drop, List.getElem_take, b]
          simp only [← hi, streamBlock, List.getElem_ofFn]
          have hadd : i.val + (k + j) = (i.val + j) + v.length := by
            dsimp [k]; omega
          rw [hadd, streamLetter_add_length]
      have hb_suf : b <:+ seedHole := hdrop_eq ▸ List.drop_suffix k seedHole
      exact seedHole_unbordered b hb_ne hb_lt ⟨hb_pref, hb_suf⟩
    let v' := streamBlock v hv i.val v.length
    let s := streamBlock v hv (i.val + 8) (v.length - 8)
    have hv'_eq : v' = seedHole ++ s := by
      dsimp [v', s]
      have hblk := streamBlock_add v hv i.val 8 (v.length - 8)
      rw [show 8 + (v.length - 8) = v.length from by omega, hi] at hblk
      exact hblk
    have hs_len : s.length ≤ 10 := by
      simp only [s, length_streamBlock]
      omega
    obtain ⟨hv'_ne, hcyc'⟩ := seedDict_short_gaps_cycle s hs_len
    have hne_seed : ∀ x ∈ seedDict, x ≠ [] := fun x hx =>
      seedDict_isPrefixCode.1 x (Finset.mem_coe.mpr hx)
    have hpow_fact : ∀ m : ℕ, 1 ≤ m →
        wordPower v' m ∈ Fact (WordMonoid (seedDict : Set (List Bool))) := by
      intro m hm
      rw [hv'_eq]
      exact (lemma_2_boundary_cycle_iff seedDict seedDict_nonempty hne_seed
        (seedHole ++ s) hv'_ne).mp hcyc' m hm
    have hpow_v_fact : ∀ m : ℕ, 1 ≤ m →
        wordPower v m ∈ Fact (WordMonoid (seedDict : Set (List Bool))) := by
      intro m _
      have hpow_stream : streamBlock v hv i.val ((m + 1) * v.length) = wordPower v' (m + 1) := by
        clear hpow_fact hv'_eq hv'_ne hcyc' s hs_len hv8 hi hv_le
        generalize m + 1 = r
        induction r with
        | zero => simp [streamBlock_zero]
        | succ n ih =>
          rw [Nat.succ_mul, streamBlock_add, ih, wordPower_succ_right, streamBlock_add_mul_length]
      have hinfix : wordPower v m <:+: wordPower v' (m + 1) := by
        rw [← hpow_stream]
        exact wordPower_infix_streamBlock hv (le_refl _)
      exact mem_fact_of_infix hinfix (hpow_fact (m + 1) (by omega))
    exact (lemma_2_boundary_cycle_iff seedDict seedDict_nonempty hne_seed v hv).mpr hpow_v_fact
  · push Not at hex
    exact seedDict_boundaryCycle_of_no_seedHole v hv hex

/-- The seven `(tail v, prefix u)` pairs from Table 2 (`\label{tab:tails}`, Appendix B). -/
def seedTailPairs : List (List Bool × List Bool) := [
  ([false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, true, false, true, true]),
  ([false, false, false, false, false, false, false, true], [true, false, false, false, false, false, true, false, true, true, false]),
  ([false, false, false, false, false, false, true, false], [true, false, false, false, false, false, false, true, false, true, true]),
  ([false, false, false, false, false, false, true, true], [true, false, false, false, false, false, false, true, false, true, true]),
  ([false, false, false, false, false, true, false, true], [true, false, false, false, false, false, false, false, false, true, false]),
  ([false, false, false, false, true, false, true, true], [true, false, false, false, false, false, false, false, true, false, false]),
  ([false, false, false, true, false, false, true, true], [true, false, false, false, false, true, false, true, true, false, false])
]

private def iterStep19 (streamLSB : ℕ) : ℕ → ℕ → Option ℕ
  | 0, cur => some cur
  | n + 1, cur => (stepWord 19 streamLSB cur).bind (iterStep19 streamLSB n)

set_option maxRecDepth 8192 in
private theorem seedTailPairs_check :
    seedTailPairs.all (fun p =>
      let w := p.2 ++ p.1
      let wLSB := encodeLSB w
      let streamLSB := wLSB ||| (wLSB <<< 19) ||| (wLSB <<< 38)
      decide (p.1.length = 8 ∧ p.2.length = 11 ∧ p.2.head? = some true) &&
      (List.range 19).all (fun i => (iterStep19 streamLSB 19 i).isNone)) = true := by
  decide

private theorem boundaryWalk_iterStep19 (w : List Bool) (hw : w ≠ []) (hwlen : w.length = 19) :
    ∀ (n i j : ℕ) (hi : i < 19) (hj : j < 19),
      BoundaryWalk (seedDict : Set (List Bool)) w hw ⟨i, hwlen ▸ hi⟩ ⟨j, hwlen ▸ hj⟩ n →
      ∃ k : ℕ, k < 19 ∧
        iterStep19 (encodeLSB w ||| (encodeLSB w <<< 19) ||| (encodeLSB w <<< 38)) n i = some k := by
  intro n
  induction n with
  | zero =>
    intro i j hi hj _
    exact ⟨i, hi, rfl⟩
  | succ n ih =>
    intro i j hi hj hwalk
    cases hwalk with
    | @step _ mid _ _ hedge hrest =>
      rcases hedge with ⟨x, hxX, hblock, hmid⟩
      have hxlen : x.length = 6 ∨ x.length = 8 :=
        seedDict_len_six_or_eight x (Finset.mem_coe.mp hxX)
      have hwin := encodeLSB_streamWindow w hw (by omega) i (hwlen ▸ hi)
      dsimp only at hwin
      rw [hwlen] at hwin
      set streamLSB := encodeLSB w ||| (encodeLSB w <<< 19) ||| (encodeLSB w <<< 38)
      set win := streamBlock w hw i 8
      have hwin_len : win.length = 8 := length_streamBlock w hw i 8
      have hwin6 : win.take 6 ∈ words 6 := by
        have : (win.take 6).length = 6 := by simp [hwin_len]
        exact this ▸ mem_words_length_bool (win.take 6)
      have hwin_ne_hole : win ≠ seedHole := by
        intro heq
        rcases hxlen with hx6 | hx8
        · have hwin_eq : win.take 6 = x := by
            have hs := streamBlock_add w hw i 6 2
            change streamBlock w hw i 6 ++ streamBlock w hw (i + 6) 2 = win at hs
            have hblk6 : streamBlock w hw i 6 = x := by
              simpa [hx6] using hblock
            rw [← hs, List.take_left' (by simp), hblk6]
          have h6not : seedHole.take 6 ∉ seedDict := by
            rw [mem_seedDict_iff]
            decide
          rw [← heq, hwin_eq] at h6not
          exact h6not (Finset.mem_coe.mp hxX)
        · have hwin_eq : win = x := by
            simpa [win, hx8] using hblock
          rw [heq] at hwin_eq
          exact seedHole_not_mem_pref (hwin_eq ▸ mem_pref_of_mem (mem_wordMonoid_of_mem hxX))
      have hhole_f : (encodeLSB win == holeLSB) = false := by
        apply beq_false_of_ne
        intro heq
        apply hwin_ne_hole
        apply encodeLSB_inj (by simp [hwin_len, seedHole_length])
        rw [heq, holeLSB_eq]
      have hE_eq : (((eMaskLSB >>> (encodeLSB win &&& 63)) &&& 1) == 1) = seedE.contains (win.take 6) := by
        have h := List.all_eq_true.mp eMaskLSB_spec_check (win.take 6) hwin6
        rw [encodeLSB_take6 win hwin_len] at h
        simpa using h
      have hstep_val : stepWord 19 streamLSB i = some mid.val := by
        dsimp [stepWord]
        rw [hwin, hhole_f]
        simp only [Bool.false_eq_true, ↓reduceIte, hE_eq]
        rcases hxlen with hx6 | hx8
        · have hx_eq : win.take 6 = x := by
            have hs := streamBlock_add w hw i 6 2
            change streamBlock w hw i 6 ++ streamBlock w hw (i + 6) 2 = win at hs
            have hblk6 : streamBlock w hw i 6 = x := by
              simpa [hx6] using hblock
            rw [← hs, List.take_left' (by simp), hblk6]
          have hnotE : seedE.contains (win.take 6) = false := by
            by_contra hE
            have hE' : seedE.contains (win.take 6) = true := Bool.eq_true_of_not_eq_false hE
            have h8 := seedDict_window_edge hwin_len hwin_ne_hole
            rcases h8 with ⟨_, hwin_mem⟩ | ⟨hf, _⟩
            · have hpref : x <+: win := ⟨win.drop 6, by rw [← hx_eq, List.take_append_drop]⟩
              have heq_x := seedDict_isPrefixCode.2 x hxX win (Finset.mem_coe.mpr hwin_mem) hpref
              have := congrArg List.length heq_x
              omega
            · rw [hf] at hE'; simp at hE'
          rw [hnotE]
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
          simp [hmid, hwlen, hx6]
        · have hx_eq : win = x := by simpa [win, hx8] using hblock
          have hE_t : seedE.contains (win.take 6) = true := by
            by_contra hE
            have hE' : seedE.contains (win.take 6) = false := Bool.eq_false_iff.mpr hE
            have h8 := seedDict_window_edge hwin_len hwin_ne_hole
            rcases h8 with ⟨ht, _⟩ | ⟨_, h6_mem⟩
            · rw [ht] at hE'; simp at hE'
            · have hpref : win.take 6 <+: x := ⟨win.drop 6, by rw [List.take_append_drop, hx_eq]⟩
              have heq_x := seedDict_isPrefixCode.2 (win.take 6) (Finset.mem_coe.mpr h6_mem) x hxX hpref
              have := congrArg List.length heq_x
              simp [hwin_len, hx8] at this
          rw [hE_t]
          simp only [↓reduceIte, Option.some.injEq]
          simp [hmid, hwlen, hx8]
      obtain ⟨k, hk19, hk_iter⟩ := ih mid.val j (hwlen ▸ mid.isLt) hj hrest
      exact ⟨k, hk19, by simp [iterStep19, hstep_val, hk_iter]⟩

/-- **Appendix B finite check 2**: All seven 19-letter seed periods `u ++ v` from
`seedTailPairs` are acyclic in `seedDict`. -/
theorem seedTailPairs_acyclic :
    ∀ p ∈ seedTailPairs, p.1.length = 8 ∧ p.2.length = 11 ∧ p.2.head? = some true ∧
      ∃ hv : (p.2 ++ p.1) ≠ [], ¬ HasBoundaryCycle (seedDict : Set (List Bool)) (p.2 ++ p.1) hv := by
  intro p hp
  have hchk := List.all_eq_true.mp seedTailPairs_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨h1, h2, hhead⟩, hiter⟩
  have hwlen : (p.2 ++ p.1).length = 19 := by simp [h1, h2]
  have hv : p.2 ++ p.1 ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [h1, h2] at hlen
  refine ⟨h1, h2, hhead, hv, ?_⟩
  rintro ⟨i, n, hn_pos, hwalk⟩
  have hpow := boundaryWalk_cycle_pow hwalk 19
  have hge19 : 19 ≤ 19 * n := Nat.le_mul_of_pos_right 19 hn_pos
  have hfn := boundaryWalk_to_fn_walk hpow hge19
  rcases hfn with ⟨j, hw19⟩
  have ⟨k, _, hk⟩ := boundaryWalk_iterStep19 (p.2 ++ p.1) hv hwlen 19 i.val j.val
    (hwlen ▸ i.isLt) (hwlen ▸ j.isLt) hw19
  have hnone := hiter i.val (hwlen ▸ i.isLt)
  rw [hk] at hnone
  simp at hnone
where
  boundaryWalk_to_fn_walk {X : Set (List Bool)} {w : List Bool} {hw : w ≠ []}
      {i j : Fin w.length} {m : ℕ} (h : BoundaryWalk X w hw i j m) {d : ℕ} (hd : d ≤ m) :
      ∃ k : Fin w.length, BoundaryWalk X w hw i k d := by
    induction d generalizing i m with
    | zero => exact ⟨i, BoundaryWalk.refl i⟩
    | succ d ih =>
      cases h with
      | refl => omega
      | @step _ mid _ m' hedge hrest =>
        obtain ⟨k, hk⟩ := ih hrest (by omega)
        exact ⟨k, BoundaryWalk.step hedge hk⟩

/-- The projected 8-bit tail `v = v_0 ⋯ v_7` produced by entering `T` at offset `M - 1`
for parameter `L ≥ 11`. -/
def computedTail (L : ℕ) : List Bool :=
  let δ := (L + 7) / 9
  let M := L - δ
  (List.range 8).map fun i =>
    let a := M - 1 - i * δ
    decide (a = δ + 1 ∨ (a = 0 ∧ seedHole[i]! = true))

private theorem computedTail_11_82_check :
    ((List.range 72).map (· + 11)).all
      (fun L => (seedTailPairs.map Prod.fst).contains (computedTail L)) = true := by
  decide

private theorem computedTail_zero_eq : [false, false, false, false, false, false, false, false] = List.replicate 8 false := by
  decide

/-- **Appendix B finite check 3** (plus `L ≥ 83` asymptotic tail):
For every `L ≥ 11`, `computedTail L` equals one of the seven tails in `seedTailPairs`. -/
theorem computedTail_mem_seedTailPairs (L : ℕ) (hL : 11 ≤ L) :
    computedTail L ∈ seedTailPairs.map Prod.fst := by
  by_cases h83 : L ≤ 82
  · have hmem : L ∈ (List.range 72).map (· + 11) := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨L - 11, by omega, by omega⟩
    have hc := List.all_eq_true.mp computedTail_11_82_check L hmem
    simpa using hc
  · have hL83 : 83 ≤ L := by omega
    have hL_ge : 9 * ((L + 7) / 9) ≤ L + 7 := Nat.mul_div_le (L + 7) 9
    have hL_lt : L + 7 < 9 * ((L + 7) / 9 + 1) := by
      have := Nat.lt_mul_div_succ (L + 7) (by omega : 0 < 9)
      linarith
    have hdelta10 : 10 ≤ (L + 7) / 9 := by omega
    have hM_ge : 7 * ((L + 7) / 9) + 2 ≤ L - (L + 7) / 9 - 1 := by omega
    have hM_le : L - (L + 7) / 9 - 1 ≤ 8 * ((L + 7) / 9) := by omega
    have hzero : computedTail L = [false, false, false, false, false, false, false, false] := by
      rw [computedTail_zero_eq]
      apply List.ext_getElem
      · simp [computedTail]
      · intro i hi1 hi2
        have hi8 : i < 8 := by simpa [computedTail] using hi1
        simp only [computedTail, List.getElem_map, List.getElem_range, List.getElem_replicate,
          decide_eq_false_iff_not, not_or, not_and]
        set δ := (L + 7) / 9
        set M := L - δ
        by_cases hi7 : i ≤ 6
        · have hiδ : i * δ ≤ 6 * δ := Nat.mul_le_mul_right δ hi7
          have ha_gt : δ + 1 < M - 1 - i * δ := by omega
          exact ⟨by omega, fun h0 _ => by omega⟩
        · have hi_eq : i = 7 := by omega
          subst hi_eq
          have ha_ge : 2 ≤ M - 1 - 7 * δ := by omega
          have ha_le : M - 1 - 7 * δ ≤ δ := by omega
          exact ⟨by omega, fun h0 _ => by omega⟩
    rw [hzero]
    decide

end SeedCodeAndAppendixB

section LiftingConstruction

/-- All binary words of exact length `n`. -/
def wordsLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (Finset.univ : Finset Bool).biUnion fun b => (wordsLen n).image (b :: ·)

theorem mem_wordsLen_iff {n : ℕ} {w : List Bool} : w ∈ wordsLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsLen, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [wordsLen, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    constructor
    · rintro ⟨b, u, hu, rfl⟩
      simp [ih.mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b u => exact ⟨b, u, ih.mpr (by simpa using hlen), rfl⟩

/-- Parameter helper for `k ≥ 88`. -/
def liftL (k : ℕ) : ℕ := k / 8
def liftJ (k : ℕ) : ℕ := k % 8
def liftDelta (L : ℕ) : ℕ := (L + 7) / 9
def liftM (L : ℕ) : ℕ := L - liftDelta L

theorem lift_params_spec {k : ℕ} (hk : 88 ≤ k) :
    let L := liftL k
    let j := liftJ k
    let δ := liftDelta L
    let M := liftM L
    k = 8 * L + j ∧ j < 8 ∧ 11 ≤ L ∧ 2 ≤ δ ∧ δ + 2 ≤ M ∧ M - 1 ≤ 8 * δ ∧ M + δ = L := by
  dsimp only [liftL, liftJ, liftDelta, liftM]
  have h1 : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  have h2 : k % 8 < 8 := Nat.mod_lt k (by omega)
  have hL : 11 ≤ k / 8 := by omega
  have hL_ge : 9 * ((k / 8 + 7) / 9) ≤ k / 8 + 7 := Nat.mul_div_le (k / 8 + 7) 9
  have hL_lt : k / 8 + 7 < 9 * ((k / 8 + 7) / 9 + 1) := by
    have := Nat.lt_mul_div_succ (k / 8 + 7) (by omega : 0 < 9)
    linarith
  have hδ : 2 ≤ (k / 8 + 7) / 9 := by omega
  have hM_ge : ((k / 8 + 7) / 9) + 2 ≤ k / 8 - (k / 8 + 7) / 9 := by omega
  have hM_le : k / 8 - (k / 8 + 7) / 9 - 1 ≤ 8 * ((k / 8 + 7) / 9) := by omega
  exact ⟨h1, h2, hL, hδ, hM_ge, hM_le, by omega⟩

/-- First offset `b ∈ [0, δ]` where `[true, true]` occurs in `w`. -/
def first11Offset (δ : ℕ) (w : List Bool) : Option ℕ :=
  (List.range (δ + 1)).find? (fun b => w[b]? == some true && w[b + 1]? == some true)

/-- Target `Y`-token length `M + b` if `first11Offset δ w = some b`, else `M`. -/
def yTargetLen (δ M : ℕ) (w : List Bool) : ℕ :=
  match first11Offset δ w with
  | some b => M + b
  | none => M

/-- The complete binary prefix code `Y` of parameters `(δ, M)`. -/
def yCode (δ M : ℕ) : Finset (List Bool) :=
  ((Finset.range (δ + 1)).biUnion fun b => wordsLen (M + b)).filter
    (fun y => y.length = yTargetLen δ M y)

/-- Projection `Y → Bool`: first bit of `y`, except that words starting with `11` project to `0`. -/
def yProj : List Bool → Bool
  | true :: true :: _ => false
  | a :: _ => a
  | [] => false

/-- The long `Y`-token `B(x) = x 0^{δ-1} 11 0^{M-2}` of length `L = δ + M` projecting to `x`. -/
def yBlockB (δ M : ℕ) (x : Bool) : List Bool :=
  [x] ++ List.replicate (δ - 1) false ++ [true, true] ++ List.replicate (M - 2) false

/-- The short `Y`-token `C(x) = x 0^{M-1}` of length `M` projecting to `x`. -/
def yBlockC (M : ℕ) (x : Bool) : List Bool :=
  [x] ++ List.replicate (M - 1) false

/-- All lists of length `n` of elements from `Y`. -/
def yListsOfLen (Y : Finset (List Bool)) : ℕ → Finset (List (List Bool))
  | 0 => {[]}
  | n + 1 => Y.biUnion fun y => (yListsOfLen Y n).image (y :: ·)

theorem mem_yListsOfLen_iff (Y : Finset (List Bool)) (n : ℕ) (ys : List (List Bool)) :
    ys ∈ yListsOfLen Y n ↔ ys.length = n ∧ ∀ y ∈ ys, y ∈ Y := by
  induction n generalizing ys with
  | zero =>
    simp only [yListsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ h => by simp at h⟩
    · exact fun h => h.1
  | succ n ih =>
    simp only [yListsOfLen, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, zs, hzs, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih zs).mp hzs
      refine ⟨by simp [hlen], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hy
      · exact hmem u hu
    · rintro ⟨hlen, hmem⟩
      cases ys with
      | nil => simp at hlen
      | cons y zs =>
        exact ⟨y, hmem y (by simp), zs,
          (ih zs).mpr ⟨by simpa using hlen, fun u hu => hmem u (by simp [hu])⟩, rfl⟩

/-- The lifted base binary code `Z` (for `j = 0`, height `8 * L`) consisting of concatenations of
`Y`-tokens whose `yProj`-projection lies in `seedDict`. -/
def liftCode0 (δ M : ℕ) : Finset (List Bool) :=
  ((yListsOfLen (yCode δ M) 6 ∪ yListsOfLen (yCode δ M) 8).filter
    (fun ys => ys.map yProj ∈ seedDict)).image List.flatten

/-- The lifted base root `T = B(t₀) ⋯ B(t₇)` of length `8 * L`. -/
def liftRoot0 (δ M : ℕ) : List Bool :=
  (seedHole.map (yBlockB δ M)).flatten

/-- The lifted prefix code `Z_k` of exact height `k = 8 * L + j` (`k ≥ 88`). -/
def liftCode (k : ℕ) : Finset (List Bool) :=
  let L := liftL k
  let j := liftJ k
  let δ := liftDelta L
  let M := liftM L
  if j = 0 then liftCode0 δ M
  else insert (liftRoot0 δ M ++ List.replicate j false) (liftCode0 δ M)

/-- The rooted failure `T_k` of length `k = 8 * L + j` (`k ≥ 88`). -/
def liftRoot (k : ℕ) : List Bool :=
  let L := liftL k
  let j := liftJ k
  let δ := liftDelta L
  let M := liftM L
  if j = 0 then liftRoot0 δ M
  else liftRoot0 δ M ++ [true] ++ List.replicate (j - 1) false

/-- The unique-rooted-failure code `Z'_k` obtained from `Z_k` by adding every binary word of
length `k`, other than `T_k`, having no prefix in `Z_k`. -/
def uniqueRootCode (k : ℕ) : Finset (List Bool) :=
  liftCode k ∪ (wordsLen k).filter (fun w => w ≠ liftRoot k ∧ ∀ z ∈ liftCode k, ¬ z <+: w)

/-! ### Basic structural properties of `yCode`, `yBlockB`, `yBlockC`, `liftCode0`, `liftCode` -/

theorem yTargetLen_bounds (δ M : ℕ) (w : List Bool) :
    M ≤ yTargetLen δ M w ∧ yTargetLen δ M w ≤ M + δ := by
  unfold yTargetLen
  cases h : first11Offset δ w with
  | none => simp
  | some b =>
    have hmem : b ∈ List.range (δ + 1) := List.mem_of_find?_eq_some h
    rw [List.mem_range] at hmem
    simp only
    omega

private theorem list_find?_congr {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, hpq a (by simp)]
    cases q a <;> simp [ih (fun x hx => hpq x (by simp [hx]))]

theorem yTargetLen_depends_take (δ M : ℕ) (u w : List Bool)
    (_hu : δ + 2 ≤ u.length) (_hw : δ + 2 ≤ w.length) (heq : u.take (δ + 2) = w.take (δ + 2)) :
    yTargetLen δ M u = yTargetLen δ M w := by
  dsimp [yTargetLen, first11Offset]
  have hfind :
      (List.range (δ + 1)).find? (fun b => u[b]? == some true && u[b + 1]? == some true) =
      (List.range (δ + 1)).find? (fun b => w[b]? == some true && w[b + 1]? == some true) := by
    apply list_find?_congr
    intro b hb
    rw [List.mem_range] at hb
    have hu_b : u[b]? = w[b]? := by
      have := congrArg (·[b]?) heq
      simpa [List.getElem?_take, show b < δ + 2 by omega] using this
    have hu_b1 : u[b + 1]? = w[b + 1]? := by
      have := congrArg (·[b + 1]?) heq
      simpa [List.getElem?_take, show b + 1 < δ + 2 by omega] using this
    rw [hu_b, hu_b1]
  rw [hfind]

theorem mem_yCode_iff {δ M : ℕ} (y : List Bool) :
    y ∈ yCode δ M ↔ y.length = yTargetLen δ M y := by
  simp only [yCode, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_wordsLen_iff]
  constructor
  · exact fun h => h.2
  · intro hlen
    refine ⟨?_, hlen⟩
    obtain ⟨hlo, hhi⟩ := yTargetLen_bounds δ M y
    refine ⟨yTargetLen δ M y - M, by omega, ?_⟩
    omega

theorem yCode_isPrefixCode {δ M : ℕ} (hM : δ + 2 ≤ M) :
    IsPrefixCode (yCode δ M : Set (List Bool)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    have hlen := (mem_yCode_iff y).mp (Finset.mem_coe.mp hy)
    intro hnil
    subst hnil
    obtain ⟨hlo, _⟩ := yTargetLen_bounds δ M []
    simp only [List.length_nil] at hlen
    omega
  · intro y₁ hy₁ y₂ hy₂ hpref
    have h1 := (mem_yCode_iff y₁).mp (Finset.mem_coe.mp hy₁)
    have h2 := (mem_yCode_iff y₂).mp (Finset.mem_coe.mp hy₂)
    obtain ⟨hlo1, _⟩ := yTargetLen_bounds δ M y₁
    obtain ⟨hlo2, _⟩ := yTargetLen_bounds δ M y₂
    rcases hpref with ⟨c, rfl⟩
    have htake : y₁.take (δ + 2) = (y₁ ++ c).take (δ + 2) := by
      rw [List.take_append_of_le_length (by omega)]
    have hteq := yTargetLen_depends_take δ M y₁ (y₁ ++ c) (by omega)
      (by simp only [List.length_append]; omega) htake
    have hlen_eq : y₁.length = (y₁ ++ c).length := by rw [h1, h2, hteq]
    simp only [List.length_append] at hlen_eq
    have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0
    simp

theorem yBlockB_length {δ M : ℕ} (hδ : 1 ≤ δ) (hM : 2 ≤ M) (x : Bool) :
    (yBlockB δ M x).length = δ + M := by
  simp [yBlockB]
  omega

theorem yBlockC_length {M : ℕ} (hM : 1 ≤ M) (x : Bool) :
    (yBlockC M x).length = M := by
  simp [yBlockC]
  omega

private theorem range_find?_eq_some {n b : ℕ} {p : ℕ → Bool}
    (hb : b < n) (hp : p b = true) (hprev : ∀ a < b, p a = false) :
    (List.range n).find? p = some b := by
  have hn : n = b + (n - b) := by omega
  rw [hn, List.range_add, List.find?_append]
  have hnone : (List.range b).find? p = none := by
    rw [List.find?_eq_none]
    intro a ha
    rw [List.mem_range] at ha
    simp [hprev a ha]
  have hnb : n - b = (n - b - 1) + 1 := by omega
  have hr : List.range (n - b) = 0 :: (List.range (n - b - 1)).map Nat.succ := by
    conv_lhs => rw [hnb, List.range_succ_eq_map]
  rw [hnone, hr]
  simp [hp]

theorem yBlockB_mem_yCode {δ M : ℕ} (hδ : 2 ≤ δ) (hM : δ + 2 ≤ M) (x : Bool) :
    yBlockB δ M x ∈ yCode δ M := by
  rw [mem_yCode_iff, yBlockB_length (by omega) (by omega) x]
  dsimp [yTargetLen, first11Offset]
  have hget : ∀ i : ℕ,
      (yBlockB δ M x)[i]? =
        if i = 0 then some x
        else if i < δ then some false
        else if i < δ + 2 then some true
        else if i < δ + M then some false
        else none := by
    intro i
    cases i with
    | zero => simp [yBlockB]
    | succ i' =>
      dsimp [yBlockB]
      by_cases hiδ : i' < δ - 1
      · have hi_lt : i' + 1 < δ := by omega
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
        simp [hi_lt, hiδ]
      · by_cases hiδ2 : i' < δ + 1
        · have hnot : ¬ (i' + 1 < δ) := by omega
          have hi2 : i' + 1 < δ + 2 := by omega
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega)]
          simp only [List.length_replicate]
          rcases (by omega : i' - (δ - 1) = 0 ∨ i' - (δ - 1) = 1) with h0 | h1
          · simp [hnot, hi2, h0]
          · simp [hnot, hi2, h1]
        · by_cases hiM : i' < δ + M - 1
          · have hnot1 : ¬ (i' + 1 < δ) := by omega
            have hnot2 : ¬ (i' + 1 < δ + 2) := by omega
            have hiM' : i' + 1 < δ + M := by omega
            rw [List.getElem?_append_right (by simp; omega)]
            simp [hnot1, hnot2, hiM', show i' - (δ - 1 + 2) < M - 2 by omega]
          · have hnot1 : ¬ (i' + 1 < δ) := by omega
            have hnot2 : ¬ (i' + 1 < δ + 2) := by omega
            have hnot3 : ¬ (i' + 1 < δ + M) := by omega
            rw [List.getElem?_eq_none (by simp; omega)]
            simp [hnot1, hnot2, hnot3]
  have hfind : (List.range (δ + 1)).find?
      (fun b => (yBlockB δ M x)[b]? == some true && (yBlockB δ M x)[b + 1]? == some true) =
      some δ := by
    apply range_find?_eq_some (by omega)
    · rw [hget δ, hget (δ + 1)]
      simp [show δ ≠ 0 by omega]
    · intro a ha
      rw [hget a, hget (a + 1)]
      by_cases ha0 : a = 0
      · subst ha0
        simp [show 1 < δ by omega]
      · simp [ha0, ha]
  rw [hfind]
  simp only
  omega

theorem yBlockC_mem_yCode {δ M : ℕ} (hδ : 2 ≤ δ) (hM : δ + 2 ≤ M) (x : Bool) :
    yBlockC M x ∈ yCode δ M := by
  rw [mem_yCode_iff, yBlockC_length (by omega) x]
  dsimp [yTargetLen, first11Offset]
  have hnone : (List.range (δ + 1)).find?
      (fun b => (yBlockC M x)[b]? == some true && (yBlockC M x)[b + 1]? == some true) =
      none := by
    rw [List.find?_eq_none]
    intro b hb
    rw [List.mem_range] at hb
    have hget : (yBlockC M x)[b + 1]? = some false := by
      dsimp [yBlockC]
      simp [show b < M - 1 by omega]
    simp [hget]
  rw [hnone]

theorem yProj_yBlockB {δ M : ℕ} (hδ : 2 ≤ δ) (x : Bool) :
    yProj (yBlockB δ M x) = x := by
  have hrep : List.replicate (δ - 1) false = false :: List.replicate (δ - 2) false := by
    rw [show δ - 1 = (δ - 2) + 1 by omega, List.replicate_succ]
  dsimp [yBlockB]
  rw [hrep]
  cases x <;> simp [yProj]

theorem yProj_yBlockC {M : ℕ} (hM : 2 ≤ M) (x : Bool) :
    yProj (yBlockC M x) = x := by
  have hrep : List.replicate (M - 1) false = false :: List.replicate (M - 2) false := by
    rw [show M - 1 = (M - 2) + 1 by omega, List.replicate_succ]
  dsimp [yBlockC]
  rw [hrep]
  cases x <;> simp [yProj]

theorem yCode_nonempty {δ M : ℕ} (hδ : 2 ≤ δ) (hM : δ + 2 ≤ M) :
    (yCode δ M).Nonempty :=
  ⟨yBlockC M false, yBlockC_mem_yCode hδ hM false⟩

theorem mem_liftCode0_iff {δ M : ℕ} (w : List Bool) :
    w ∈ liftCode0 δ M ↔
      ∃ ys : List (List Bool),
        (∀ y ∈ ys, y ∈ yCode δ M) ∧ ys.map yProj ∈ seedDict ∧ ys.flatten = w := by
  simp only [liftCode0, Finset.mem_image, Finset.mem_filter, Finset.mem_union,
    mem_yListsOfLen_iff]
  constructor
  · rintro ⟨ys, ⟨h68, hproj⟩, rfl⟩
    rcases h68 with ⟨_, hmem⟩ | ⟨_, hmem⟩
    · exact ⟨ys, hmem, hproj, rfl⟩
    · exact ⟨ys, hmem, hproj, rfl⟩
  · rintro ⟨ys, hmem, hproj, rfl⟩
    have hlen : ys.length = 6 ∨ ys.length = 8 := by
      have := seedDict_len_six_or_eight _ hproj
      simpa using this
    rcases hlen with h6 | h8
    · exact ⟨ys, ⟨Or.inl ⟨h6, hmem⟩, hproj⟩, rfl⟩
    · exact ⟨ys, ⟨Or.inr ⟨h8, hmem⟩, hproj⟩, rfl⟩

theorem liftCode0_nonempty {δ M : ℕ} (hδ : 2 ≤ δ) (hM : δ + 2 ≤ M) :
    (liftCode0 δ M).Nonempty := by
  obtain ⟨x, hx⟩ := seedDict_nonempty
  refine ⟨(x.map (yBlockC M)).flatten, (mem_liftCode0_iff _).mpr ⟨x.map (yBlockC M), ?_, ?_, rfl⟩⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    exact yBlockC_mem_yCode hδ hM b
  · have hmap : (x.map (yBlockC M)).map yProj = x := by
      rw [List.map_map]
      simp [Function.comp_def, yProj_yBlockC (by omega : 2 ≤ M)]
    rw [hmap]
    exact hx

private theorem isPrefix_of_flatten_isPrefix {A : Type*} {Y : Set (List A)} (hY : IsPrefixCode Y)
    {ys₁ ys₂ : List (List A)} (h₁ : ∀ y ∈ ys₁, y ∈ Y) (h₂ : ∀ y ∈ ys₂, y ∈ Y)
    (hpref : ys₁.flatten <+: ys₂.flatten) : ys₁ <+: ys₂ := by
  induction ys₁ generalizing ys₂ with
  | nil => simp
  | cons y₁ ys₁ ih =>
    cases ys₂ with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.prefix_nil] at hpref
      have hy₁ : y₁ ≠ [] := hY.1 y₁ (h₁ y₁ (by simp))
      exact absurd (List.append_eq_nil_iff.mp hpref).1 hy₁
    | cons y₂ ys₂ =>
      simp only [List.flatten_cons] at hpref
      rcases hpref with ⟨c, hc⟩
      rw [List.append_assoc] at hc
      have hy₁ : y₁ ∈ Y := h₁ y₁ (by simp)
      have hy₂ : y₂ ∈ Y := h₂ y₂ (by simp)
      have heq : y₁ = y₂ := by
        rcases List.append_eq_append_iff.mp hc with ⟨d, hd, _⟩ | ⟨d, hd, _⟩
        · exact hY.2 y₁ hy₁ y₂ hy₂ ⟨d, hd.symm⟩
        · exact (hY.2 y₂ hy₂ y₁ hy₁ ⟨d, hd.symm⟩).symm
      subst heq
      have htail : ys₁.flatten <+: ys₂.flatten := ⟨c, List.append_cancel_left hc⟩
      exact List.cons_prefix_cons.mpr ⟨rfl, ih (fun z hz => h₁ z (by simp [hz]))
        (fun z hz => h₂ z (by simp [hz])) htail⟩

theorem liftCode0_isPrefixCode {δ M : ℕ} (_hδ : 2 ≤ δ) (hM : δ + 2 ≤ M) :
    IsPrefixCode (liftCode0 δ M : Set (List Bool)) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨ys, hmem, hproj, rfl⟩ := (mem_liftCode0_iff z).mp (Finset.mem_coe.mp hz)
    cases ys with
    | nil =>
      have hne := seedDict_isPrefixCode.1 _ (Finset.mem_coe.mpr hproj)
      simp at hne
    | cons y ys =>
      intro hnil
      have hy_ne := (yCode_isPrefixCode hM).1 y (Finset.mem_coe.mpr (hmem y (by simp)))
      simp only [List.flatten_cons, List.append_eq_nil_iff] at hnil
      exact hy_ne hnil.1
  · intro z₁ hz₁ z₂ hz₂ hpref
    obtain ⟨ys₁, hmem₁, hproj₁, rfl⟩ := (mem_liftCode0_iff z₁).mp (Finset.mem_coe.mp hz₁)
    obtain ⟨ys₂, hmem₂, hproj₂, rfl⟩ := (mem_liftCode0_iff z₂).mp (Finset.mem_coe.mp hz₂)
    have hys_pref : ys₁ <+: ys₂ :=
      isPrefix_of_flatten_isPrefix (yCode_isPrefixCode hM)
        (fun y hy => Finset.mem_coe.mpr (hmem₁ y hy))
        (fun y hy => Finset.mem_coe.mpr (hmem₂ y hy))
        hpref
    have hmap_pref : ys₁.map yProj <+: ys₂.map yProj := hys_pref.map yProj
    have hmap_eq : ys₁.map yProj = ys₂.map yProj :=
      seedDict_isPrefixCode.2 _ (Finset.mem_coe.mpr hproj₁) _ (Finset.mem_coe.mpr hproj₂) hmap_pref
    have hlen : ys₁.length = ys₂.length := by
      have := congrArg List.length hmap_eq
      simpa using this
    rcases hys_pref with ⟨r, hr⟩
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hr
      simp only [List.length_append] at this
      omega)
    subst hr0
    simp [← hr]

theorem liftCode0_height {δ M : ℕ} (hδ : 2 ≤ δ) (hM : δ + 2 ≤ M)
    (hne : (liftCode0 δ M).Nonempty := liftCode0_nonempty hδ hM) :
    HasMaxHeight (liftCode0 δ M : Set (List Bool)) (8 * (δ + M)) ∧
    Height (liftCode0 δ M) hne = 8 * (δ + M) := by
  have hmax : HasMaxHeight (liftCode0 δ M : Set (List Bool)) (8 * (δ + M)) := by
    intro z hz
    obtain ⟨ys, hmem, hproj, rfl⟩ := (mem_liftCode0_iff z).mp (Finset.mem_coe.mp hz)
    have hlen_ys : ys.length ≤ 8 := by
      have h8 := seedDict_hasMaxHeight _ (Finset.mem_coe.mpr hproj)
      simpa using h8
    have hsum : ∀ ls : List (List Bool), (∀ y ∈ ls, y ∈ yCode δ M) →
        (ls.map List.length).sum ≤ ls.length * (δ + M) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons y ls ih =>
        have hy_le : y.length ≤ δ + M := by
          have hy' := (mem_yCode_iff y).mp (hls y (by simp))
          have hbd := (yTargetLen_bounds δ M y).2
          omega
        have ih' := ih (fun u hu => hls u (by simp [hu]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.add_mul, one_mul, Nat.add_comm y.length]
        exact Nat.add_le_add ih' hy_le
    have hsum_ys := hsum ys hmem
    rw [List.length_flatten]
    have hmul : ys.length * (δ + M) ≤ 8 * (δ + M) := Nat.mul_le_mul_right _ hlen_ys
    omega
  refine ⟨hmax, le_antisymm (height_le_iff.mpr hmax) ?_⟩
  let x₈ := [false, false, false, false, false, true, false, false]
  have hx₈_mem : x₈ ∈ seedDict := mem_seedDict_iff.mpr (by decide)
  have hx₈_len : x₈.length = 8 := by decide
  let ys₈ := x₈.map (yBlockB δ M)
  have hys₈_mem : ys₈.flatten ∈ liftCode0 δ M := by
    rw [mem_liftCode0_iff]
    refine ⟨ys₈, ?_, ?_, rfl⟩
    · intro y hy
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      exact yBlockB_mem_yCode hδ hM b
    · have hmap : ys₈.map yProj = x₈ := by
        dsimp [ys₈]
        rw [List.map_map]
        simp [Function.comp_def, yProj_yBlockB hδ]
      rw [hmap]
      exact hx₈_mem
  have hys₈_len : ys₈.flatten.length = 8 * (δ + M) := by
    rw [List.length_flatten]
    have hmap_len : ys₈.map List.length = List.replicate 8 (δ + M) := by
      apply List.ext_getElem
      · simp [ys₈, hx₈_len]
      · intro i hi1 hi2
        simp only [ys₈, List.getElem_map, List.getElem_replicate]
        exact yBlockB_length (by omega) (by omega) _
    rw [hmap_len, List.sum_replicate]
    simp
  have hle := le_height_of_mem (hX := hne) hys₈_mem
  omega

theorem liftRoot0_length {δ M : ℕ} (hδ : 1 ≤ δ) (hM : 2 ≤ M) :
    (liftRoot0 δ M).length = 8 * (δ + M) := by
  dsimp [liftRoot0]
  rw [List.length_flatten]
  have hmap_len : (seedHole.map (yBlockB δ M)).map List.length = List.replicate 8 (δ + M) := by
    apply List.ext_getElem
    · simp [seedHole_length]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate]
      exact yBlockB_length hδ hM _
  rw [hmap_len, List.sum_replicate]
  simp

private theorem isPrefix_of_isPrefix_append {A : Type*} {x a b : List A}
    (h : x <+: a ++ b) (hlen : x.length ≤ a.length) : x <+: a := by
  rcases h with ⟨c, hc⟩
  have htake := congrArg (List.take x.length) hc
  rw [List.take_left, List.take_append_of_le_length hlen] at htake
  exact htake ▸ List.take_prefix x.length a

private theorem not_isPrefix_liftRoot0_of_mem_liftCode0 {δ M : ℕ} (hδ : 2 ≤ δ) (hM : δ + 2 ≤ M)
    {z : List Bool} (hz : z ∈ liftCode0 δ M) (hpref : z <+: liftRoot0 δ M) : False := by
  obtain ⟨ys, hys_mem, hys_proj, rfl⟩ := (mem_liftCode0_iff z).mp hz
  have hys_pref : ys <+: seedHole.map (yBlockB δ M) :=
    isPrefix_of_flatten_isPrefix (yCode_isPrefixCode hM)
      (fun y hy => Finset.mem_coe.mpr (hys_mem y hy))
      (fun y hy => by
        rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
        exact Finset.mem_coe.mpr (yBlockB_mem_yCode hδ hM b))
      hpref
  have hmap_pref : ys.map yProj <+: (seedHole.map (yBlockB δ M)).map yProj := hys_pref.map yProj
  have hmap_hole : (seedHole.map (yBlockB δ M)).map yProj = seedHole := by
    rw [List.map_map]
    simp [Function.comp_def, yProj_yBlockB hδ]
  rw [hmap_hole] at hmap_pref
  rcases seedDict_len_six_or_eight _ hys_proj with h6 | h8
  · rcases hmap_pref with ⟨s, hs⟩
    have htake : ys.map yProj = seedHole.take 6 := by
      have ht := congrArg (List.take 6) hs
      rwa [List.take_left' h6] at ht
    have hmem_list : seedHole.take 6 ∈ seedDictList :=
      mem_seedDict_iff.mp (htake ▸ hys_proj)
    rw [seedDictList, List.mem_append, List.mem_filter, List.mem_filter] at hmem_list
    rcases hmem_list with ⟨_, hnotE⟩ | ⟨hw8, _⟩
    · rw [seedHole_take6_mem_seedE] at hnotE
      simp at hnotE
    · have := length_mem_words hw8
      simp [seedHole_length] at this
  · rcases hmap_pref with ⟨s, hs⟩
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hs
      simp only [List.length_append, seedHole_length] at this
      omega)
    subst hs0
    simp only [List.append_nil] at hs
    exact seedHole_not_mem_pref
      (mem_pref_of_mem (mem_wordMonoid_of_mem (Finset.mem_coe.mpr (hs ▸ hys_proj))))

theorem liftRoot0_not_mem_pref {δ M : ℕ} (hδ : 2 ≤ δ) (hM : δ + 2 ≤ M) :
    liftRoot0 δ M ∉ Pref (WordMonoid (liftCode0 δ M : Set (List Bool))) := by
  rintro ⟨r, zs, hzs, hword⟩
  cases zs with
  | nil =>
    have hlen := congrArg List.length hword
    simp only [List.flatten_nil, List.length_nil, List.length_append] at hlen
    rw [liftRoot0_length (by omega) (by omega)] at hlen
    omega
  | cons z₀ zs' =>
    have hz₀_mem : z₀ ∈ liftCode0 δ M := Finset.mem_coe.mp (hzs z₀ (by simp))
    have hz₀_len : z₀.length ≤ (liftRoot0 δ M).length := by
      rw [liftRoot0_length (by omega) (by omega)]
      exact (liftCode0_height hδ hM).1 z₀ (Finset.mem_coe.mpr hz₀_mem)
    have hz₀_pref : z₀ <+: liftRoot0 δ M :=
      isPrefix_of_isPrefix_append ⟨zs'.flatten, by simpa using hword⟩ hz₀_len
    exact not_isPrefix_liftRoot0_of_mem_liftCode0 hδ hM hz₀_mem hz₀_pref

theorem liftCode_nonempty {k : ℕ} (hk : 88 ≤ k) : (liftCode k).Nonempty := by
  have ⟨_, _, _, hδ, hM, _, _⟩ := lift_params_spec hk
  dsimp [liftCode]
  split_ifs
  · exact liftCode0_nonempty hδ hM
  · exact Finset.insert_nonempty _ _

theorem liftCode_isPrefixCode {k : ℕ} (hk : 88 ≤ k) :
    IsPrefixCode (liftCode k : Set (List Bool)) := by
  have ⟨hk_eq, hj_lt, hL, hδ, hM, _, hML⟩ := lift_params_spec hk
  dsimp [liftCode]
  split_ifs with hj0
  · exact liftCode0_isPrefixCode hδ hM
  · have ht0z_len : (liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) ++
        List.replicate (liftJ k) false).length = k := by
      rw [List.length_append, liftRoot0_length (by omega) (by omega), List.length_replicate,
        show liftDelta (liftL k) + liftM (liftL k) = liftL k by omega]
      omega
    have h0_pref := liftCode0_isPrefixCode hδ hM
    have h0_max := (liftCode0_height hδ hM).1
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx0
      · intro hnil
        rw [hnil, List.length_nil] at ht0z_len
        omega
      · exact h0_pref.1 x (Finset.mem_coe.mpr hx0)
    · intro x hx y hy hpref
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx0 <;> rcases hy with rfl | hy0
      · rfl
      · exfalso
        have hlen_le := List.IsPrefix.length_le hpref
        have hy_le := h0_max y (Finset.mem_coe.mpr hy0)
        rw [ht0z_len] at hlen_le
        rw [show liftDelta (liftL k) + liftM (liftL k) = liftL k by omega] at hy_le
        omega
      · exfalso
        have hx_le := h0_max x (Finset.mem_coe.mpr hx0)
        have hlen_r0 : (liftRoot0 (liftDelta (liftL k)) (liftM (liftL k))).length =
            8 * (liftDelta (liftL k) + liftM (liftL k)) :=
          liftRoot0_length (by omega) (by omega)
        have hx_pref : x <+: liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) :=
          isPrefix_of_isPrefix_append hpref (by omega)
        exact not_isPrefix_liftRoot0_of_mem_liftCode0 hδ hM hx0 hx_pref
      · exact h0_pref.2 x (Finset.mem_coe.mpr hx0) y (Finset.mem_coe.mpr hy0) hpref

theorem liftCode_height {k : ℕ} (hk : 88 ≤ k) (hne : (liftCode k).Nonempty := liftCode_nonempty hk) :
    HasMaxHeight (liftCode k : Set (List Bool)) k ∧ Height (liftCode k) hne = k := by
  have ⟨hk_eq, hj_lt, hL, hδ, hM, _, hML⟩ := lift_params_spec hk
  have h0_max := (liftCode0_height hδ hM).1
  have hmax : HasMaxHeight (liftCode k : Set (List Bool)) k := by
    intro x hx
    dsimp [liftCode] at hx
    split_ifs at hx with hj0
    · have := h0_max x (Finset.mem_coe.mpr hx)
      omega
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx0
      · rw [List.length_append, liftRoot0_length (by omega) (by omega), List.length_replicate]
        omega
      · have := h0_max x (Finset.mem_coe.mpr hx0)
        omega
  refine ⟨hmax, le_antisymm (height_le_iff.mpr hmax) ?_⟩
  by_cases hj0 : liftJ k = 0
  · let x₈ := [false, false, false, false, false, true, false, false]
    have hx₈_mem : x₈ ∈ seedDict := mem_seedDict_iff.mpr (by decide)
    have hx₈_len : x₈.length = 8 := by decide
    let ys₈ := x₈.map (yBlockB (liftDelta (liftL k)) (liftM (liftL k)))
    have hys₈_mem0 : ys₈.flatten ∈ liftCode0 (liftDelta (liftL k)) (liftM (liftL k)) := by
      rw [mem_liftCode0_iff]
      refine ⟨ys₈, ?_, ?_, rfl⟩
      · intro y hy
        rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
        exact yBlockB_mem_yCode hδ hM b
      · have hmap : ys₈.map yProj = x₈ := by
          dsimp [ys₈]
          rw [List.map_map]
          simp [Function.comp_def, yProj_yBlockB hδ]
        rw [hmap]
        exact hx₈_mem
    have hys₈_mem : ys₈.flatten ∈ liftCode k := by
      dsimp [liftCode]
      simp [hj0, hys₈_mem0]
    have hys₈_len : ys₈.flatten.length = k := by
      rw [List.length_flatten]
      have hmap_len : ys₈.map List.length =
          List.replicate 8 (liftDelta (liftL k) + liftM (liftL k)) := by
        apply List.ext_getElem
        · simp [ys₈, hx₈_len]
        · intro i hi1 hi2
          simp only [ys₈, List.getElem_map, List.getElem_replicate]
          exact yBlockB_length (by omega) (by omega) _
      rw [hmap_len, List.sum_replicate]
      simp
      omega
    have hle := le_height_of_mem (hX := hne) hys₈_mem
    omega
  · let t0z := liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) ++ List.replicate (liftJ k) false
    have hmem : t0z ∈ liftCode k := by
      dsimp [liftCode]
      simp [hj0, t0z]
    have ht0z_len : t0z.length = k := by
      dsimp [t0z]
      rw [List.length_append, liftRoot0_length (by omega) (by omega), List.length_replicate]
      omega
    have hle := le_height_of_mem (hX := hne) hmem
    omega

theorem liftRoot_length {k : ℕ} (hk : 88 ≤ k) : (liftRoot k).length = k := by
  have ⟨hk_eq, _, _, hδ, hM, _, hML⟩ := lift_params_spec hk
  dsimp [liftRoot]
  split_ifs with hj0
  · rw [liftRoot0_length (by omega) (by omega)]
    omega
  · rw [List.length_append, List.length_append, liftRoot0_length (by omega) (by omega),
      List.length_singleton, List.length_replicate]
    omega

theorem liftRoot_not_mem_pref {k : ℕ} (hk : 88 ≤ k) :
    liftRoot k ∉ Pref (WordMonoid (liftCode k : Set (List Bool))) := by
  have ⟨hk_eq, hj_lt, hL, hδ, hM, _, hML⟩ := lift_params_spec hk
  rintro ⟨r, zs, hzs, hword⟩
  cases zs with
  | nil =>
    have hlen := congrArg List.length hword
    simp only [List.flatten_nil, List.length_nil, List.length_append] at hlen
    rw [liftRoot_length hk] at hlen
    omega
  | cons z₀ zs' =>
    have hz₀_mem : z₀ ∈ liftCode k := Finset.mem_coe.mp (hzs z₀ (by simp))
    have hz₀_len : z₀.length ≤ (liftRoot k).length := by
      rw [liftRoot_length hk]
      exact (liftCode_height hk).1 z₀ (Finset.mem_coe.mpr hz₀_mem)
    have hz₀_pref : z₀ <+: liftRoot k :=
      isPrefix_of_isPrefix_append ⟨zs'.flatten, by simpa using hword⟩ hz₀_len
    dsimp [liftCode] at hz₀_mem
    dsimp [liftRoot] at hz₀_pref
    split_ifs at hz₀_mem hz₀_pref with hj0
    · exact not_isPrefix_liftRoot0_of_mem_liftCode0 hδ hM hz₀_mem hz₀_pref
    · simp only [Finset.mem_insert] at hz₀_mem
      rcases hz₀_mem with rfl | hz₀_0
      · set r0 := liftRoot0 (liftDelta (liftL k)) (liftM (liftL k))
        rcases hz₀_pref with ⟨c, hc⟩
        have hidx := congrArg (·[r0.length]?) hc
        have h1 : (r0 ++ List.replicate (liftJ k) false ++ c)[r0.length]? = some false := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_append_left (by simp; omega)]
          simp [show 0 < liftJ k by omega]
        have h2 : (r0 ++ [true] ++ List.replicate (liftJ k - 1) false)[r0.length]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
          simp
        rw [h1, h2] at hidx
        simp at hidx
      · have hz₀_le : z₀.length ≤ (liftRoot0 (liftDelta (liftL k)) (liftM (liftL k))).length := by
          rw [liftRoot0_length (by omega) (by omega)]
          exact (liftCode0_height hδ hM).1 z₀ (Finset.mem_coe.mpr hz₀_0)
        rw [List.append_assoc] at hz₀_pref
        have hz₀_r0 : z₀ <+: liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) :=
          isPrefix_of_isPrefix_append hz₀_pref hz₀_le
        exact not_isPrefix_liftRoot0_of_mem_liftCode0 hδ hM hz₀_0 hz₀_r0

/-! ### Alignment and Lower Bound (`\label{sec:lift}`) -/

/-- Deterministic `Y`-parse step on periodic stream `v^∞` at position `pos`:
returns the length (`∈ [M, δ + M]`) of the unique `Y`-token starting at `pos` in `v^∞`. -/
def yParseStepLen (δ M : ℕ) (v : List Bool) (hv : v ≠ []) (pos : ℕ) : ℕ :=
  yTargetLen δ M (streamBlock v hv pos (δ + 2))

/-- Cut positions of the deterministic `Y`-parse starting at `pos₀` in `v^∞`. -/
def yParsePos (δ M : ℕ) (v : List Bool) (hv : v ≠ []) (pos₀ : ℕ) : ℕ → ℕ
  | 0 => pos₀
  | n + 1 => yParsePos δ M v hv pos₀ n + yParseStepLen δ M v hv (yParsePos δ M v hv pos₀ n)

/-- The `n`-th `Y`-token along the deterministic `Y`-parse from `pos₀` in `v^∞`. -/
def yParseTok (δ M : ℕ) (v : List Bool) (hv : v ≠ []) (pos₀ n : ℕ) : List Bool :=
  streamBlock v hv (yParsePos δ M v hv pos₀ n)
    (yParseStepLen δ M v hv (yParsePos δ M v hv pos₀ n))

theorem yParseTok_mem_yCode {δ M : ℕ} (hM : δ + 2 ≤ M) (v : List Bool) (hv : v ≠ [])
    (pos₀ n : ℕ) : yParseTok δ M v hv pos₀ n ∈ yCode δ M := by
  rw [mem_yCode_iff]
  set pos := yParsePos δ M v hv pos₀ n
  set len := yParseStepLen δ M v hv pos
  have hlen_tok : (yParseTok δ M v hv pos₀ n).length = len := length_streamBlock v hv pos len
  have hlen_ge : δ + 2 ≤ len := by
    have := (yTargetLen_bounds δ M (streamBlock v hv pos (δ + 2))).1
    dsimp [len, yParseStepLen] at *
    omega
  have htake : (yParseTok δ M v hv pos₀ n).take (δ + 2) =
      (streamBlock v hv pos (δ + 2)).take (δ + 2) := by
    have hsplit : len = (δ + 2) + (len - (δ + 2)) := by omega
    change (streamBlock v hv pos len).take (δ + 2) = (streamBlock v hv pos (δ + 2)).take (δ + 2)
    conv_lhs => rw [hsplit, streamBlock_add]
    rw [List.take_left' (by simp), List.take_of_length_le (by simp)]
  have hteq := yTargetLen_depends_take δ M (yParseTok δ M v hv pos₀ n)
    (streamBlock v hv pos (δ + 2)) (by omega) (by simp) htake
  rw [hlen_tok, hteq]
  rfl

private theorem list_flatten_getElem?_uniform {A : Type*} (l : List (List A)) (L : ℕ)
    (hl : ∀ x ∈ l, x.length = L) (i c : ℕ) (hi : i < l.length) (hc : c < L) :
    l.flatten[i * L + c]? = l[i][c]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have ha : a.length = L := hl a (by simp)
    cases i with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hidx : (i' + 1) * L + c = L + (i' * L + c) := by ring
      rw [hidx, List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left]
      exact ih (fun x hx => hl x (by simp [hx])) i' (by simpa using hi)

private theorem yBlockB_getElem? {δ M : ℕ} (hδ : 1 ≤ δ) (hM : 2 ≤ M) (x : Bool) (c : ℕ) :
    (yBlockB δ M x)[c]? =
      if c = 0 then some x
      else if c < δ then some false
      else if c < δ + 2 then some true
      else if c < δ + M then some false
      else none := by
  cases c with
  | zero => simp [yBlockB]
  | succ c' =>
    dsimp [yBlockB]
    by_cases hcδ : c' < δ - 1
    · have hc_lt : c' + 1 < δ := by omega
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      simp [hc_lt, hcδ]
    · by_cases hcδ2 : c' < δ + 1
      · have hnot : ¬ (c' + 1 < δ) := by omega
        have hc2 : c' + 1 < δ + 2 := by omega
        rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by simp; omega)]
        simp only [List.length_replicate]
        rcases (by omega : c' - (δ - 1) = 0 ∨ c' - (δ - 1) = 1) with h0 | h1
        · simp [hnot, hc2, h0]
        · simp [hnot, hc2, h1]
      · by_cases hcM : c' < δ + M - 1
        · have hnot1 : ¬ (c' + 1 < δ) := by omega
          have hnot2 : ¬ (c' + 1 < δ + 2) := by omega
          have hcM' : c' + 1 < δ + M := by omega
          rw [List.getElem?_append_right (by simp; omega)]
          simp [hnot1, hnot2, hcM', show c' - (δ - 1 + 2) < M - 2 by omega]
        · have hnot1 : ¬ (c' + 1 < δ) := by omega
          have hnot2 : ¬ (c' + 1 < δ + 2) := by omega
          have hnot3 : ¬ (c' + 1 < δ + M) := by omega
          rw [List.getElem?_eq_none (by simp; omega)]
          simp [hnot1, hnot2, hnot3]

private theorem liftRoot0_getElem? {L : ℕ} (hL : 11 ≤ L) {i c : ℕ} (hi : i < 8) (hc : c < L) :
    let δ := liftDelta L
    let M := liftM L
    (liftRoot0 δ M)[i * L + c]? =
      if c = 0 then some seedHole[i]!
      else if c < δ then some false
      else if c < δ + 2 then some true
      else some false := by
  have ⟨_, _, _, hδ, hM, _, hML⟩ := lift_params_spec (k := 8 * L) (by omega)
  have hL_eq : liftL (8 * L) = L := by simp [liftL]
  rw [hL_eq] at hδ hM hML
  dsimp [liftRoot0]
  have hlen : ∀ y ∈ seedHole.map (yBlockB (liftDelta L) (liftM L)), y.length = L := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    rw [yBlockB_length (by omega) (by omega) b]
    omega
  have hi' : i < (seedHole.map (yBlockB (liftDelta L) (liftM L))).length := by
    simp [seedHole_length, hi]
  rw [list_flatten_getElem?_uniform _ L hlen i c hi' hc]
  have hi_hole : i < seedHole.length := by simpa [seedHole_length] using hi
  simp only [List.getElem_map]
  rw [yBlockB_getElem? (by omega) (by omega) seedHole[i] c]
  have hc_dm : c < liftDelta L + liftM L := by omega
  simp [hc_dm, hi_hole]

private theorem seedHole_zero_eq_false : seedHole[0]! = false := by
  decide

private theorem streamBlock_getElem (v : List Bool) (hv : v ≠ []) (pos len k : ℕ)
    (hk : k < (streamBlock v hv pos len).length) :
    (streamBlock v hv pos len)[k] = streamLetter v hv (pos + k) := by
  simp only [streamBlock, List.getElem_ofFn]

private theorem streamBlock_getElem? (v : List Bool) (hv : v ≠ []) (pos len k : ℕ)
    (hk : k < len) :
    (streamBlock v hv pos len)[k]? = some (streamLetter v hv (pos + k)) := by
  rw [List.getElem?_eq_getElem (by simp [hk]), streamBlock_getElem]

private theorem yProj_streamBlock (v : List Bool) (hv : v ≠ [])
    (pos len : ℕ) (hlen : 2 ≤ len) :
    yProj (streamBlock v hv pos len) =
      (streamLetter v hv pos && !streamLetter v hv (pos + 1)) := by
  let b := streamBlock v hv pos len
  have hb_len : b.length = len := length_streamBlock v hv pos len
  have h0 : b[0]'(by omega) = streamLetter v hv pos := by
    simpa [b] using streamBlock_getElem v hv pos len 0 (by simp; omega)
  have h1 : b[1]'(by omega) = streamLetter v hv (pos + 1) := by
    simpa [b] using streamBlock_getElem v hv pos len 1 (by simp; omega)
  have hy_eq : ∀ y : List Bool, (hy : 2 ≤ y.length) →
      yProj y = (y[0]'(by omega) && !y[1]'(by omega)) := by
    intro y hy
    rcases y with _ | ⟨x₀, _ | ⟨x₁, xs⟩⟩
    · simp at hy
    · simp at hy
    · cases x₀ <;> cases x₁ <;> rfl
  change yProj b = _
  rw [hy_eq b (by omega), h0, h1]

private theorem yParseStepLen_bounds (δ M : ℕ) (v : List Bool) (hv : v ≠ []) (pos : ℕ) :
    M ≤ yParseStepLen δ M v hv pos ∧ yParseStepLen δ M v hv pos ≤ M + δ :=
  yTargetLen_bounds δ M (streamBlock v hv pos (δ + 2))

private theorem yParsePos_add (δ M : ℕ) (v : List Bool) (hv : v ≠ []) (pos₀ a b : ℕ) :
    yParsePos δ M v hv pos₀ (a + b) = yParsePos δ M v hv (yParsePos δ M v hv pos₀ a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, yParsePos, yParsePos, ih]

private theorem yParseTok_add (δ M : ℕ) (v : List Bool) (hv : v ≠ []) (pos₀ a b : ℕ) :
    yParseTok δ M v hv pos₀ (a + b) = yParseTok δ M v hv (yParsePos δ M v hv pos₀ a) b := by
  dsimp [yParseTok]
  rw [yParsePos_add]

private theorem yParseStepLen_add_mul_length (δ M : ℕ) (v : List Bool) (hv : v ≠ [])
    (pos q : ℕ) :
    yParseStepLen δ M v hv (pos + q * v.length) = yParseStepLen δ M v hv pos := by
  dsimp [yParseStepLen]
  rw [streamBlock_add_mul_length]

private theorem yParsePos_add_mul_length (δ M : ℕ) (v : List Bool) (hv : v ≠ [])
    (pos q n : ℕ) :
    yParsePos δ M v hv (pos + q * v.length) n = yParsePos δ M v hv pos n + q * v.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [yParsePos]
    rw [ih, yParseStepLen_add_mul_length]
    omega

private theorem yParseTok_add_mul_length (δ M : ℕ) (v : List Bool) (hv : v ≠ [])
    (pos q n : ℕ) :
    yParseTok δ M v hv (pos + q * v.length) n = yParseTok δ M v hv pos n := by
  dsimp [yParseTok]
  rw [yParsePos_add_mul_length, yParseStepLen_add_mul_length, streamBlock_add_mul_length]

private theorem yParsePos_ge_add_mul (δ M : ℕ) (v : List Bool) (hv : v ≠ []) (pos₀ n : ℕ) :
    pos₀ + n * M ≤ yParsePos δ M v hv pos₀ n := by
  induction n with
  | zero => simp [yParsePos]
  | succ n ih =>
    simp only [yParsePos]
    have hbd := (yParseStepLen_bounds δ M v hv (yParsePos δ M v hv pos₀ n)).1
    rw [Nat.succ_mul]
    omega

private theorem yParsePos_mono {δ M : ℕ} (hM_pos : 0 < M) (v : List Bool) (hv : v ≠ [])
    (pos₀ : ℕ) {a b : ℕ} (hab : a < b) :
    yParsePos δ M v hv pos₀ a < yParsePos δ M v hv pos₀ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have h1 : 1 ≤ d + 1 := by omega
  rw [show a.succ + d = a + (d + 1) by omega, yParsePos_add]
  have h2 := yParsePos_ge_add_mul δ M v hv (yParsePos δ M v hv pos₀ a) (d + 1)
  have hmul : 1 ≤ (d + 1) * M := Nat.mul_pos (by omega) hM_pos
  omega

/-- **Alignment Lemma** (`\label{sec:lift}`, lines 401–421):
1. Whenever a `Y`-parse crosses into an occurrence of `T = liftRoot0 δ M` at `posT`
   (`pos_r < posT ≤ pos_{r+1}`), the landing offset `a = pos_{r+1} - posT` satisfies `a ≤ M - 1`
   (because `T[0 .. δ - 1] = 0^δ`).
2. Starting at offset `a ≤ M - 1` in `T`, eight `Y`-steps advance through `B(t₀), ..., B(t₇)` at
   offsets `a_i = max(0, a - i * δ)` and land at `posT + 8 * (δ + M)` (the exact end of `T`),
   with `yProj` of the `i`-th token equal to `a_i = δ + 1 ∨ (a_i = 0 ∧ seedHole[i]! = true)`. -/
theorem yParse_cross_liftRoot0_alignment
    {L : ℕ} (hL : 11 ≤ L) (v : List Bool) (hv : v ≠ [])
    (pos₀ posT : ℕ) (hT : streamBlock v hv posT (8 * L) = liftRoot0 (liftDelta L) (liftM L)) :
    let δ := liftDelta L
    let M := liftM L
    (∀ r : ℕ, yParsePos δ M v hv pos₀ r < posT → posT ≤ yParsePos δ M v hv pos₀ (r + 1) →
      yParsePos δ M v hv pos₀ (r + 1) - posT ≤ M - 1) ∧
    (∀ (k₀ : ℕ) (a : ℕ), a ≤ M - 1 → yParsePos δ M v hv pos₀ k₀ = posT + a →
      yParsePos δ M v hv pos₀ (k₀ + 8) = posT + 8 * L ∧
      (∀ i : Fin 8,
        yProj (yParseTok δ M v hv pos₀ (k₀ + i.val)) =
          decide (a - i.val * δ = δ + 1 ∨ (a - i.val * δ = 0 ∧ seedHole[i.val]! = true)))) := by
  have ⟨_, _, _, hδ, hM, hML8, hML⟩ := lift_params_spec (k := 8 * L) (by omega)
  have hL_eq : liftL (8 * L) = L := by simp [liftL]
  rw [hL_eq] at hδ hM hML8 hML
  dsimp only
  set δ := liftDelta L
  set M := liftM L
  have hstream_at : ∀ {i c : ℕ}, i < 8 → c < L →
      streamLetter v hv (posT + (i * L + c)) =
        if c = 0 then seedHole[i]!
        else if c < δ then false
        else if c < δ + 2 then true
        else false := by
    intro i c hi hc
    have hic : i * L + c < 8 * L := by
      calc i * L + c < i * L + L := by omega
      _ = (i + 1) * L := by ring
      _ ≤ 8 * L := Nat.mul_le_mul_right L hi
    have hget := streamBlock_getElem? v hv posT (8 * L) (i * L + c) hic
    rw [hT, liftRoot0_getElem? hL hi hc] at hget
    apply Option.some.inj
    rw [← hget]
    split_ifs <;> rfl
  constructor
  · intro r hr_lt hr_ge
    set pos_r := yParsePos δ M v hv pos₀ r
    set len := yParseStepLen δ M v hv pos_r
    change pos_r + len - posT ≤ M - 1
    change pos_r < posT at hr_lt
    change posT ≤ pos_r + len at hr_ge
    have hbd := yParseStepLen_bounds δ M v hv pos_r
    set ℓ := posT - pos_r
    by_cases hℓ : δ + 1 ≤ ℓ
    · omega
    · have hℓ_pos : 1 ≤ ℓ := by omega
      have hℓ_le : ℓ ≤ δ := by omega
      dsimp [len, yParseStepLen, yTargetLen]
      cases hfind : first11Offset δ (streamBlock v hv pos_r (δ + 2)) with
      | none =>
        simp only
        omega
      | some b =>
        simp only
        have hb_mem : b ∈ List.range (δ + 1) := List.mem_of_find?_eq_some hfind
        have hb_le : b ≤ δ := by rw [List.mem_range] at hb_mem; omega
        have hsome := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hsome
        by_cases hbl : b < ℓ
        · omega
        · exfalso
          have hℓ_le_b : ℓ ≤ b := Nat.le_of_not_lt hbl
          have hb_lt_win : b < δ + 2 := by omega
          have hget_b := streamBlock_getElem? v hv pos_r (δ + 2) b hb_lt_win
          rw [hsome.1] at hget_b
          have hletter : streamLetter v hv (pos_r + b) = true := Option.some.inj hget_b.symm
          have hpos_eq : pos_r + b = posT + (0 * L + (b - ℓ)) := by
            dsimp [ℓ]
            omega
          rw [hpos_eq, hstream_at (i := 0) (c := b - ℓ) (by omega) (by omega)] at hletter
          have hc_lt : b - ℓ < δ := by omega
          by_cases hc0 : b - ℓ = 0
          · simp only [hc0, ↓reduceIte] at hletter
            have hf := seedHole_zero_eq_false
            rw [hf] at hletter
            contradiction
          · simp [hc0, hc_lt] at hletter
  · intro k₀ a ha hk₀
    have hstep : ∀ i : ℕ, i < 8 →
        yParsePos δ M v hv pos₀ (k₀ + i) = posT + i * L + (a - i * δ) →
        yParsePos δ M v hv pos₀ (k₀ + (i + 1)) = posT + (i + 1) * L + (a - (i + 1) * δ) ∧
        yProj (yParseTok δ M v hv pos₀ (k₀ + i)) =
          decide (a - i * δ = δ + 1 ∨ (a - i * δ = 0 ∧ seedHole[i]! = true)) := by
      intro i hi hpos_i
      set a_i := a - i * δ
      have ha_i_le : a_i ≤ M - 1 := by omega
      set pos := yParsePos δ M v hv pos₀ (k₀ + i)
      have hpos_eq : pos = posT + i * L + a_i := hpos_i
      by_cases ha_le : a_i ≤ δ
      · have ha_next : a - (i + 1) * δ = 0 := by
          rw [Nat.succ_mul]
          omega
        have hletter_at : ∀ b : ℕ, b ≤ δ + 1 →
            streamLetter v hv (pos + b) =
              if a_i + b = 0 then seedHole[i]!
              else if a_i + b < δ then false
              else if a_i + b < δ + 2 then true
              else false := by
          intro b hb
          have hpos_b : pos + b = posT + (i * L + (a_i + b)) := by
            rw [hpos_eq]
            omega
          have hc_lt : a_i + b < L := by omega
          rw [hpos_b, hstream_at hi hc_lt]
        have hw_get : ∀ b : ℕ, b ≤ δ + 1 →
            (streamBlock v hv pos (δ + 2))[b]? = some (streamLetter v hv (pos + b)) := by
          intro b hb
          exact streamBlock_getElem? v hv pos (δ + 2) b (by omega)
        have hfind : first11Offset δ (streamBlock v hv pos (δ + 2)) = some (δ - a_i) := by
          dsimp [first11Offset]
          apply range_find?_eq_some (by omega)
          · have h1 := hw_get (δ - a_i) (by omega)
            have h2 := hw_get (δ - a_i + 1) (by omega)
            rw [hletter_at (δ - a_i) (by omega)] at h1
            rw [hletter_at (δ - a_i + 1) (by omega)] at h2
            have hsum1 : a_i + (δ - a_i) = δ := by omega
            have hsum2 : a_i + (δ - a_i + 1) = δ + 1 := by omega
            rw [hsum1] at h1
            rw [hsum2] at h2
            simp only [show δ ≠ 0 by omega, ↓reduceIte, lt_self_iff_false,
              show δ < δ + 2 by omega] at h1
            simp only [show δ + 1 ≠ 0 by omega, ↓reduceIte,
              show ¬ (δ + 1 < δ) by omega, show δ + 1 < δ + 2 by omega] at h2
            simp [h1, h2]
          · intro b hb
            have h1 := hw_get b (by omega)
            have h2 := hw_get (b + 1) (by omega)
            rw [hletter_at b (by omega)] at h1
            rw [hletter_at (b + 1) (by omega)] at h2
            by_cases hb1 : a_i + (b + 1) < δ
            · simp only [show a_i + (b + 1) ≠ 0 by omega, ↓reduceIte, hb1] at h2
              simp [h2]
            · have heq_δ : a_i + (b + 1) = δ := by omega
              have hb0 : 0 < a_i + b := by omega
              have hb_lt : a_i + b < δ := by omega
              simp only [show a_i + b ≠ 0 by omega, ↓reduceIte, hb_lt] at h1
              simp [h1]
        have hstep_len : yParseStepLen δ M v hv pos = L - a_i := by
          dsimp [yParseStepLen, yTargetLen]
          rw [hfind]
          simp only
          omega
        have hnext_pos : yParsePos δ M v hv pos₀ (k₀ + (i + 1)) =
            posT + (i + 1) * L + (a - (i + 1) * δ) := by
          rw [← Nat.add_assoc, yParsePos]
          change pos + yParseStepLen δ M v hv pos = _
          rw [hstep_len, hpos_eq, ha_next]
          have : (i + 1) * L = i * L + L := Nat.succ_mul i L
          omega
        refine ⟨hnext_pos, ?_⟩
        dsimp [yParseTok]
        change yProj (streamBlock v hv pos (yParseStepLen δ M v hv pos)) = _
        have hlen2 : 2 ≤ yParseStepLen δ M v hv pos := by
          have := (yParseStepLen_bounds δ M v hv pos).1
          omega
        rw [yProj_streamBlock v hv pos _ hlen2]
        have hl0 := hletter_at 0 (by omega)
        rw [Nat.add_zero] at hl0
        rw [hl0, hletter_at 1 (by omega)]
        by_cases ha0 : a_i = 0
        · simp [ha0, show 1 < δ by omega]
        · by_cases ha_eq : a_i = δ
          · simp [ha_eq, show δ ≠ 0 by omega, show δ + 1 < δ + 2 by omega]
          · have ha_lt : a_i < δ := by omega
            simp [ha0, ha_lt, show a_i ≠ δ + 1 by omega]
      · have ha_gt : δ + 1 ≤ a_i := by omega
        have ha_next : a - (i + 1) * δ = a_i - δ := by
          rw [Nat.succ_mul]
          omega
        have hfind : first11Offset δ (streamBlock v hv pos (δ + 2)) = none := by
          dsimp [first11Offset]
          rw [List.find?_eq_none]
          intro b hb
          rw [List.mem_range] at hb
          by_cases hlt : a_i + b + 1 < L
          · have hpos_b1 : pos + (b + 1) = posT + (i * L + (a_i + (b + 1))) := by
              rw [hpos_eq]
              omega
            have hget := streamBlock_getElem? v hv pos (δ + 2) (b + 1) (by omega)
            rw [hpos_b1, hstream_at hi (by omega)] at hget
            have hge2 : δ + 2 ≤ a_i + (b + 1) := by omega
            simp only [show a_i + (b + 1) ≠ 0 by omega, ↓reduceIte,
              show ¬ (a_i + (b + 1) < δ) by omega,
              show ¬ (a_i + (b + 1) < δ + 2) by omega] at hget
            simp [hget]
          · have heq_L : a_i + b = L - 1 := by omega
            have hpos_b : pos + b = posT + (i * L + (a_i + b)) := by
              rw [hpos_eq]
              omega
            have hget := streamBlock_getElem? v hv pos (δ + 2) b (by omega)
            rw [hpos_b, hstream_at hi (by omega)] at hget
            have hge2 : δ + 2 ≤ a_i + b := by omega
            simp only [show a_i + b ≠ 0 by omega, ↓reduceIte,
              show ¬ (a_i + b < δ) by omega,
              show ¬ (a_i + b < δ + 2) by omega] at hget
            simp [hget]
        have hstep_len : yParseStepLen δ M v hv pos = M := by
          dsimp [yParseStepLen, yTargetLen]
          rw [hfind]
        have hnext_pos : yParsePos δ M v hv pos₀ (k₀ + (i + 1)) =
            posT + (i + 1) * L + (a - (i + 1) * δ) := by
          rw [← Nat.add_assoc, yParsePos]
          change pos + yParseStepLen δ M v hv pos = _
          rw [hstep_len, hpos_eq, ha_next]
          have : (i + 1) * L = i * L + L := Nat.succ_mul i L
          omega
        refine ⟨hnext_pos, ?_⟩
        dsimp [yParseTok]
        change yProj (streamBlock v hv pos (yParseStepLen δ M v hv pos)) = _
        have hlen2 : 2 ≤ yParseStepLen δ M v hv pos := by
          have := (yParseStepLen_bounds δ M v hv pos).1
          omega
        rw [yProj_streamBlock v hv pos _ hlen2]
        have hpos0 : pos = posT + (i * L + a_i) := by omega
        have hpos1 : pos + 1 = posT + (i * L + (a_i + 1)) := by omega
        have ha0_lt : a_i < L := by omega
        have ha1_lt : a_i + 1 < L := by omega
        have hlet0 := hstream_at hi ha0_lt
        rw [← hpos0] at hlet0
        have hlet1 := hstream_at hi ha1_lt
        rw [← hpos1] at hlet1
        rw [hlet0, hlet1]
        by_cases ha_eq : a_i = δ + 1
        · simp [ha_eq, show ¬ (δ + 1 < δ) by omega,
            show δ + 1 < δ + 2 by omega, show ¬ (δ + 2 < δ) by omega]
        · have hge2 : δ + 2 ≤ a_i := by omega
          simp [show a_i ≠ 0 by omega, show ¬ (a_i < δ) by omega,
            show ¬ (a_i < δ + 2) by omega, show a_i ≠ δ + 1 by omega]
    have hm_pos : ∀ m : ℕ, m ≤ 8 →
        yParsePos δ M v hv pos₀ (k₀ + m) = posT + m * L + (a - m * δ) := by
      intro m hm
      induction m with
      | zero => simpa using hk₀
      | succ m ih => exact (hstep m (by omega) (ih (by omega))).1
    refine ⟨?_, ?_⟩
    · have h8 := hm_pos 8 (le_refl 8)
      have ha8 : a - 8 * δ = 0 := by omega
      rw [ha8, Nat.add_zero] at h8
      exact h8
    · intro i
      exact (hstep i.val i.isLt (hm_pos i.val (by omega))).2

private theorem liftCode0_cycle_of_yParse_period {L : ℕ} (hL : 11 ≤ L) (v : List Bool) (hv : v ≠ [])
    (pos₀ N : ℕ) (hN_pos : 0 < N) (hN_le : N ≤ 18)
    (hper : yParsePos (liftDelta L) (liftM L) v hv pos₀ N = pos₀ + v.length) :
    HasBoundaryCycle (liftCode0 (liftDelta L) (liftM L) : Set (List Bool)) v hv := by
  have ⟨_, _, _, hδ, hM, _, hML⟩ := lift_params_spec (k := 8 * L) (by omega)
  have hL_eq : liftL (8 * L) = L := by simp [liftL]
  rw [hL_eq] at hδ hM hML
  set δ := liftDelta L
  set M := liftM L
  have hpos_add_N : ∀ t : ℕ,
      yParsePos δ M v hv pos₀ (t + N) = yParsePos δ M v hv pos₀ t + v.length := by
    intro t
    induction t with
    | zero => rw [Nat.zero_add]; exact hper
    | succ t ih =>
      simp only [Nat.succ_add, yParsePos]
      have hstep : yParseStepLen δ M v hv (yParsePos δ M v hv pos₀ (t + N)) =
          yParseStepLen δ M v hv (yParsePos δ M v hv pos₀ t) := by
        rw [ih]
        dsimp [yParseStepLen]
        congr 1
        simpa using streamBlock_add_mul_length v hv (yParsePos δ M v hv pos₀ t) 1 (δ + 2)
      rw [hstep, ih]
      omega
  have hpos_mul_N : ∀ q t : ℕ,
      yParsePos δ M v hv pos₀ (q * N + t) = yParsePos δ M v hv pos₀ t + q * v.length := by
    intro q t
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N t, ← Nat.add_assoc, hpos_add_N, ih]
      ring
  have htok_add_N : ∀ t : ℕ, yParseTok δ M v hv pos₀ (t + N) = yParseTok δ M v hv pos₀ t := by
    intro t
    dsimp [yParseTok]
    have hstep : yParseStepLen δ M v hv (yParsePos δ M v hv pos₀ (t + N)) =
        yParseStepLen δ M v hv (yParsePos δ M v hv pos₀ t) := by
      rw [hpos_add_N]
      dsimp [yParseStepLen]
      congr 1
      simpa using streamBlock_add_mul_length v hv (yParsePos δ M v hv pos₀ t) 1 (δ + 2)
    rw [hstep, hpos_add_N]
    simpa using streamBlock_add_mul_length v hv (yParsePos δ M v hv pos₀ t) 1
      (yParseStepLen δ M v hv (yParsePos δ M v hv pos₀ t))
  have htok_mod_N : ∀ t : ℕ, yParseTok δ M v hv pos₀ t = yParseTok δ M v hv pos₀ (t % N) := by
    intro t
    have hdiv : t = (t / N) * N + t % N := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod t N).symm
    conv_lhs => rw [hdiv]
    clear hdiv
    generalize t / N = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N (t % N), ← Nat.add_assoc, htok_add_N, ih]
  let p_seed : List Bool := (List.range N).map (fun t => yProj (yParseTok δ M v hv pos₀ t))
  have hp_len : p_seed.length = N := by simp [p_seed]
  have hp_ne : p_seed ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp [hp_len] at this
    omega
  obtain ⟨i₀, steps, hsteps_pos, hwalk_seed⟩ :=
    seedDict_all_short_periods_cycle p_seed hp_ne (hp_len ▸ hN_le)
  have hpos_le : ∀ t len : ℕ, yParsePos δ M v hv pos₀ t ≤ yParsePos δ M v hv pos₀ (t + len) := by
    intro t len
    induction len with
    | zero => simp
    | succ len ih =>
      rw [← Nat.add_assoc, yParsePos]
      omega
  have htok_flat : ∀ t len : ℕ,
      ((List.range len).map (fun d => yParseTok δ M v hv pos₀ (t + d))).flatten =
        streamBlock v hv (yParsePos δ M v hv pos₀ t)
          (yParsePos δ M v hv pos₀ (t + len) - yParsePos δ M v hv pos₀ t) := by
    intro t len
    induction len with
    | zero => simp [streamBlock_zero]
    | succ len ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih, List.map_singleton,
        List.flatten_singleton]
      have hpos1 : yParsePos δ M v hv pos₀ t ≤ yParsePos δ M v hv pos₀ (t + len) := hpos_le t len
      have hlen_eq : yParsePos δ M v hv pos₀ (t + (len + 1)) - yParsePos δ M v hv pos₀ t =
          (yParsePos δ M v hv pos₀ (t + len) - yParsePos δ M v hv pos₀ t) +
            yParseStepLen δ M v hv (yParsePos δ M v hv pos₀ (t + len)) := by
        rw [← Nat.add_assoc, yParsePos]
        omega
      rw [hlen_eq, streamBlock_add]
      congr 1
      have hadd : yParsePos δ M v hv pos₀ t +
          (yParsePos δ M v hv pos₀ (t + len) - yParsePos δ M v hv pos₀ t) =
          yParsePos δ M v hv pos₀ (t + len) := by omega
      rw [hadd]
      rfl
  have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
  let toV : Fin p_seed.length → Fin v.length := fun i =>
    ⟨yParsePos δ M v hv pos₀ i.val % v.length, Nat.mod_lt _ hv_pos⟩
  have hwalk_lift : ∀ (i j : Fin p_seed.length) (n : ℕ),
      BoundaryWalk (seedDict : Set (List Bool)) p_seed hp_ne i j n →
      BoundaryWalk (liftCode0 δ M : Set (List Bool)) v hv (toV i) (toV j) n := by
    intro i j n hw
    induction hw with
    | refl i => exact BoundaryWalk.refl (toV i)
    | @step i mid j n hedge hrest ih =>
      rcases hedge with ⟨x, hx, hblock, hmid⟩
      let ys := (List.range x.length).map (fun d => yParseTok δ M v hv pos₀ (i.val + d))
      let z := ys.flatten
      have hz_mem : z ∈ liftCode0 δ M := by
        rw [mem_liftCode0_iff]
        refine ⟨ys, ?_, ?_, rfl⟩
        · intro y hy
          rcases List.mem_map.mp hy with ⟨d, _, rfl⟩
          exact yParseTok_mem_yCode hM v hv pos₀ (i.val + d)
        · have hmap : ys.map yProj = streamBlock p_seed hp_ne i.val x.length := by
            apply List.ext_getElem
            · simp [ys]
            · intro d hd1 hd2
              have hd_lt : d < x.length := by simpa [ys] using hd1
              simp only [ys, List.getElem_map, List.getElem_range, streamBlock, List.getElem_ofFn,
                streamLetter]
              have hmod_lt : (i.val + d) % p_seed.length < (List.range N).length := by
                simp only [List.length_range, ← hp_len]
                exact Nat.mod_lt _ (by omega)
              have hmod_eq : (i.val + d) % p_seed.length = (i.val + d) % N :=
                congrArg ((i.val + d) % ·) hp_len
              dsimp only [p_seed]
              rw [List.getElem_map, List.getElem_range, hmod_eq, htok_mod_N (i.val + d)]
          rw [hmap, hblock]
          exact Finset.mem_coe.mp hx
      have hz_len : z.length =
          yParsePos δ M v hv pos₀ (i.val + x.length) - yParsePos δ M v hv pos₀ i.val := by
        dsimp [z, ys]
        rw [htok_flat, length_streamBlock]
      have hz_block : streamBlock v hv (toV i).val z.length = z := by
        dsimp [toV]
        rw [streamBlock_mod]
        dsimp [z, ys]
        rw [htok_flat, length_streamBlock]
      have hpos_step : yParsePos δ M v hv pos₀ (i.val + x.length) =
          yParsePos δ M v hv pos₀ i.val + z.length := by
        have := hpos_le i.val x.length
        omega
      have hmid_val : (toV mid).val = ((toV i).val + z.length) % v.length := by
        dsimp [toV]
        rw [hmid]
        have hdiv : i.val + x.length = ((i.val + x.length) / N) * N + (i.val + x.length) % N := by
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod _ N).symm
        have hpos_div : yParsePos δ M v hv pos₀ (i.val + x.length) =
            yParsePos δ M v hv pos₀ ((i.val + x.length) % N) +
              ((i.val + x.length) / N) * v.length := by
          conv_lhs => rw [hdiv]
          exact hpos_mul_N _ _
        have hp_mod : (i.val + x.length) % p_seed.length = (i.val + x.length) % N :=
          congrArg ((i.val + x.length) % ·) hp_len
        rw [hp_mod, Nat.mod_add_mod, ← hpos_step, hpos_div, Nat.add_mul_mod_self_right]
      exact BoundaryWalk.step ⟨z, Finset.mem_coe.mpr hz_mem, hz_block, hmid_val⟩ ih
  exact ⟨toV i₀, steps, hsteps_pos, hwalk_lift i₀ i₀ steps hwalk_seed⟩

/-- **Lower bound for base code `Z`** (`\label{sec:lift}`, lines 423–436):
For `L ≥ 11` and every gap `s'` of length `≤ 10 * M`, `(T ++ s')` has a boundary cycle in `Z`,
hence every positive power of `T ++ s'` belongs to `Fact (WordMonoid ↑Z)`. -/
theorem liftCode0_short_gaps_cycle {L : ℕ} (hL : 11 ≤ L) (s' : List Bool)
    (hs' : s'.length ≤ 10 * liftM L) :
    let δ := liftDelta L
    let M := liftM L
    let T := liftRoot0 δ M
    ∃ hv : T ++ s' ≠ [],
      HasBoundaryCycle (liftCode0 δ M : Set (List Bool)) (T ++ s') hv ∧
      ∀ m : ℕ, 1 ≤ m → wordPower (T ++ s') m ∈ Fact (WordMonoid (liftCode0 δ M : Set (List Bool))) := by
  have ⟨_, _, _, hδ, hM, _, hML⟩ := lift_params_spec (k := 8 * L) (by omega)
  have hL_eq : liftL (8 * L) = L := by simp [liftL]
  rw [hL_eq] at hδ hM hML
  dsimp only
  set δ := liftDelta L
  set M := liftM L
  set T := liftRoot0 δ M
  have hT_len : T.length = 8 * L := by
    rw [liftRoot0_length (by omega) (by omega), show δ + M = L by omega]
  have hv : T ++ s' ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_append, hT_len, List.length_nil] at hlen
    omega
  set v := T ++ s'
  have hT_blk0 : streamBlock v hv 0 (8 * L) = T := by
    apply List.ext_getElem
    · simp [hT_len]
    · intro i hi1 hi2
      rw [streamBlock_getElem v hv 0 (8 * L) i hi1]
      simp only [streamLetter]
      have hi_lt : i < v.length := by
        simp only [v, List.length_append, hT_len]
        omega
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hv)),
        Nat.zero_add, Nat.mod_eq_of_lt hi_lt, ← List.getElem?_eq_getElem hi2]
      simp only [v]
      rw [List.getElem?_append_left (by omega)]
  have hT_blk : streamBlock v hv v.length (8 * L) = T := by
    simpa using (streamBlock_add_mul_length v hv 0 1 (8 * L)).trans hT_blk0
  have halign := yParse_cross_liftRoot0_alignment hL v hv (8 * L) v.length hT_blk
  have hper_ex : ∃ N : ℕ, 0 < N ∧ N ≤ 18 ∧ yParsePos δ M v hv (8 * L) N = (8 * L) + v.length := by
    by_cases hs0 : s'.length = 0
    · have hv_len : v.length = 8 * L := by
        simp [v, List.length_append, hT_len, hs0]
      have h2 := halign.2 0 0 (by omega) (by simp [yParsePos, hv_len])
      refine ⟨8, by omega, by omega, ?_⟩
      rw [Nat.zero_add] at h2
      rw [h2.1, hv_len]
    · have hv_gt : 8 * L < v.length := by
        simp only [v, List.length_append, hT_len]
        omega
      have hex : ∃ n : ℕ, v.length ≤ yParsePos δ M v hv (8 * L) n := by
        refine ⟨v.length, ?_⟩
        have hge := yParsePos_ge_add_mul δ M v hv (8 * L) v.length
        have hmul : v.length ≤ v.length * M := Nat.le_mul_of_pos_right _ (by omega)
        omega
      classical
      let k₀ := Nat.find hex
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        have hspec : v.length ≤ yParsePos δ M v hv (8 * L) k₀ := Nat.find_spec hex
        rw [hk0, yParsePos] at hspec
        omega
      set r := k₀ - 1
      have hk₀_eq : k₀ = r + 1 := by omega
      have hr_lt : yParsePos δ M v hv (8 * L) r < v.length := by
        by_contra hge
        have hmin := Nat.find_min hex (show r < k₀ by omega)
        exact hmin (Nat.le_of_not_lt hge)
      have hr_ge : v.length ≤ yParsePos δ M v hv (8 * L) (r + 1) := by
        have hspec : v.length ≤ yParsePos δ M v hv (8 * L) k₀ := Nat.find_spec hex
        rwa [hk₀_eq] at hspec
      have ha_le : yParsePos δ M v hv (8 * L) (r + 1) - v.length ≤ M - 1 :=
        halign.1 r hr_lt hr_ge
      have hpos_r1 : yParsePos δ M v hv (8 * L) (r + 1) =
          v.length + (yParsePos δ M v hv (8 * L) (r + 1) - v.length) := by
        omega
      have h2 := halign.2 (r + 1) _ ha_le hpos_r1
      have hr_bound : r * M < 10 * M := by
        have hge := yParsePos_ge_add_mul δ M v hv (8 * L) r
        have hv_len : v.length = 8 * L + s'.length := by simp [v, hT_len]
        omega
      have hr_lt10 : r < 10 := by
        by_contra hge10
        have h10 : 10 ≤ r := Nat.le_of_not_lt hge10
        have hmul := Nat.mul_le_mul_right M h10
        omega
      refine ⟨r + 1 + 8, by omega, by omega, ?_⟩
      rw [h2.1]
      have hv_len : v.length = 8 * L + s'.length := by simp [v, hT_len]
      omega
  rcases hper_ex with ⟨N, hN_pos, hN_le, hper⟩
  have hcyc : HasBoundaryCycle (liftCode0 δ M : Set (List Bool)) v hv :=
    liftCode0_cycle_of_yParse_period hL v hv (8 * L) N hN_pos hN_le hper
  have hne : ∀ x ∈ liftCode0 δ M, x ≠ [] := fun x hx =>
    (liftCode0_isPrefixCode (by omega) hM).1 x (Finset.mem_coe.mpr hx)
  exact ⟨hv, hcyc, (lemma_2_boundary_cycle_iff (liftCode0 δ M) (liftCode0_nonempty (by omega) hM)
    hne v hv).mp hcyc⟩

/-- **Lower bound for `Z_k, T_k` (`k ≥ 88`)**:
Every separator `s` with `s.length < 10 * M + 1 - j` satisfies
`wordPower (liftRoot k ++ s) m ∈ Fact (WordMonoid ↑(liftCode k))` for all `m ≥ 1`. -/
theorem liftCode_short_gaps_fact {k : ℕ} (hk : 88 ≤ k) (s : List Bool)
    (hs : s.length < 10 * liftM (liftL k) + 1 - liftJ k) (m : ℕ) (hm : 1 ≤ m) :
    wordPower (liftRoot k ++ s) m ∈ Fact (WordMonoid (liftCode k : Set (List Bool))) := by
  have ⟨_, hj_lt, hL, hδ, hM, _, _⟩ := lift_params_spec hk
  dsimp [liftRoot, liftCode]
  split_ifs with hj0
  · rw [hj0, Nat.sub_zero] at hs
    obtain ⟨_, _, hfact⟩ := liftCode0_short_gaps_cycle hL s (by omega)
    exact hfact m hm
  · let s' := [true] ++ List.replicate (liftJ k - 1) false ++ s
    have hs'_len : s'.length ≤ 10 * liftM (liftL k) := by
      simp only [s', List.length_append, List.length_singleton, List.length_replicate]
      omega
    obtain ⟨_, _, hfact⟩ := liftCode0_short_gaps_cycle hL s' hs'_len
    have hword : liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) ++ [true] ++
        List.replicate (liftJ k - 1) false ++ s =
        liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) ++ s' := by
      simp [s', List.append_assoc]
    rw [hword]
    have hsub : (liftCode0 (liftDelta (liftL k)) (liftM (liftL k)) : Set (List Bool)) ⊆
        (insert (liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) ++
          List.replicate (liftJ k) false) (liftCode0 (liftDelta (liftL k)) (liftM (liftL k))) : Finset (List Bool)) := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))
    exact fact_mono (wordMonoid_mono hsub) (hfact m hm)

/-! ### Exact Gap and Upper Bound (`\label{sec:lift}`, lines 438–476) -/

/-- Total computable lookup of the 11-bit seed prefix `u` for a tail `v`, defaulting to the
`00000000` prefix `10000001011`. -/
def seedPrefixForTail (v : List Bool) : List Bool :=
  match seedTailPairs.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => [true, false, false, false, false, false, false, true, false, true, true]

theorem seedPrefixForTail_spec {L : ℕ} (hL : 11 ≤ L) :
    (computedTail L, seedPrefixForTail (computedTail L)) ∈ seedTailPairs := by
  have hmem := computedTail_mem_seedTailPairs L hL
  rcases List.mem_map.mp hmem with ⟨p, hp, hp1⟩
  dsimp only [seedPrefixForTail]
  cases hf : seedTailPairs.find? (fun q => q.1 == computedTail L) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf p hp
    simp [hp1] at this
  | some q =>
    rcases q with ⟨q1, q2⟩
    have hq_mem := List.mem_of_find?_eq_some hf
    have hq_eq : q1 = computedTail L := by
      simpa using List.find?_some hf
    simpa [hq_eq] using hq_mem

/-- The explicit separator `S_k` of exact length `10 * M + 1 - j` for height `k ≥ 88`:
`fullGap = C(u₀) ⋯ C(u₉) u₁₀` of length `10 * M + 1`, with the first `j` letters
`1 0^{j-1}` absorbed into `T_k = T 1 0^{j-1}` when `1 ≤ j ≤ 7`. -/
def exactGap (k : ℕ) : List Bool :=
  let L := liftL k
  let j := liftJ k
  let M := liftM L
  let u := seedPrefixForTail (computedTail L)
  let fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
  fullGap.drop j

private theorem seedPrefixForTail_props {L : ℕ} (hL : 11 ≤ L) :
    let u := seedPrefixForTail (computedTail L)
    u.length = 11 ∧ u.head? = some true := by
  have hmem := seedPrefixForTail_spec hL
  have h := seedTailPairs_acyclic (computedTail L, seedPrefixForTail (computedTail L)) hmem
  exact ⟨h.2.1, h.2.2.1⟩

theorem exactGap_concat {k : ℕ} (hk : 88 ≤ k) :
    let L := liftL k
    let δ := liftDelta L
    let M := liftM L
    let u := seedPrefixForTail (computedTail L)
    let fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
    (exactGap k).length = 10 * M + 1 - liftJ k ∧
    liftRoot k ++ exactGap k = liftRoot0 δ M ++ fullGap := by
  have ⟨hk_eq, hj_lt, hL, hδ, hM, _, hML⟩ := lift_params_spec hk
  have ⟨hu_len, hu_head⟩ := seedPrefixForTail_props hL
  set L := liftL k
  set δ := liftDelta L
  set M := liftM L
  set u := seedPrefixForTail (computedTail L)
  set fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
  have hfull_len : fullGap.length = 10 * M + 1 := by
    dsimp [fullGap]
    rw [List.length_append, List.length_singleton, List.length_flatten]
    have hmap_len : ((u.take 10).map (yBlockC M)).map List.length = List.replicate 10 M := by
      apply List.ext_getElem
      · simp [hu_len]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact yBlockC_length (by omega) _
    rw [hmap_len, List.sum_replicate]
    simp
  have hexact_len : (exactGap k).length = 10 * M + 1 - liftJ k := by
    dsimp [exactGap]
    change (fullGap.drop (liftJ k)).length = 10 * M + 1 - liftJ k
    rw [List.length_drop, hfull_len]
  refine ⟨hexact_len, ?_⟩
  dsimp [liftRoot, exactGap]
  change (if liftJ k = 0 then liftRoot0 δ M
      else liftRoot0 δ M ++ [true] ++ List.replicate (liftJ k - 1) false) ++
      fullGap.drop (liftJ k) =
    liftRoot0 δ M ++ fullGap
  split_ifs with hj0
  · simp [hj0, fullGap]
  · have hu_cons : ∃ u_rest, u.take 10 = true :: u_rest := by
      cases hu : u with
      | nil => simp [hu] at hu_len
      | cons a as =>
        rw [hu] at hu_head
        simp only [List.head?_cons, Option.some.injEq] at hu_head
        subst hu_head
        exact ⟨as.take 9, by simp⟩
    rcases hu_cons with ⟨u_rest, hu_take⟩
    have hM9 : 9 ≤ M := by
      have h9 : 9 * δ ≤ L + 7 := Nat.mul_div_le (L + 7) 9
      omega
    have hj_pos : 1 ≤ liftJ k := Nat.pos_of_ne_zero hj0
    have hrep_split : List.replicate (M - 1) false =
        List.replicate (liftJ k - 1) false ++ List.replicate (M - liftJ k) false := by
      rw [← List.replicate_add]
      congr 1
      omega
    have hfull_eq : fullGap =
        ([true] ++ List.replicate (liftJ k - 1) false) ++
          (List.replicate (M - liftJ k) false ++ (u_rest.map (yBlockC M)).flatten ++ [u[10]!]) := by
      dsimp [fullGap]
      rw [hu_take, List.map_cons, List.flatten_cons]
      dsimp [yBlockC]
      rw [hrep_split]
      simp only [List.append_assoc]
    have hpref_len : ([true] ++ List.replicate (liftJ k - 1) false).length = liftJ k := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]
      omega
    have hdrop : fullGap.drop (liftJ k) =
        List.replicate (M - liftJ k) false ++ (u_rest.map (yBlockC M)).flatten ++ [u[10]!] := by
      conv_lhs => rw [hfull_eq]; arg 1; rw [← hpref_len]
      exact List.drop_left
    rw [hdrop, List.append_assoc, List.append_assoc]
    congr 1
    rw [hfull_eq]
    simp only [List.append_assoc]

private theorem yBlockC_getElem? {M : ℕ} (hM : 1 ≤ M) (x : Bool) (c : ℕ) :
    (yBlockC M x)[c]? =
      if c = 0 then some x
      else if c < M then some false
      else none := by
  cases c with
  | zero => simp [yBlockC]
  | succ c' =>
    dsimp [yBlockC]
    simp [List.getElem?_replicate,
      show c' + 1 < M ↔ c' < M - 1 by omega]

private theorem exactFullGap_specs {k : ℕ} (hk : 88 ≤ k) :
    let L := liftL k
    let M := liftM L
    let u := seedPrefixForTail (computedTail L)
    let fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
    u.length = 11 ∧
    u[0]! = true ∧
    fullGap.length = 10 * M + 1 ∧
    (∀ m c : ℕ, m < 10 → c < M →
      fullGap[m * M + c]? = if c = 0 then some u[m]! else some false) ∧
    fullGap[10 * M]? = some u[10]! := by
  have ⟨_, _, hL, hδ, hM, _, _⟩ := lift_params_spec hk
  have ⟨hu_len, hu_head⟩ := seedPrefixForTail_props hL
  dsimp only
  set L := liftL k
  set M := liftM L
  set u := seedPrefixForTail (computedTail L)
  set fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
  have hu0 : u[0]! = true := by
    cases hu : u with
    | nil => simp [hu] at hu_len
    | cons a as =>
      rw [hu] at hu_head
      simp only [List.head?_cons, Option.some.injEq] at hu_head
      simp [hu_head]
  have hflat_len : ((u.take 10).map (yBlockC M)).flatten.length = 10 * M := by
    rw [List.length_flatten]
    have hmap : ((u.take 10).map (yBlockC M)).map List.length = List.replicate 10 M := by
      apply List.ext_getElem
      · simp [hu_len]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact yBlockC_length (by omega) _
    rw [hmap, List.sum_replicate]
    simp
  have hfull_len : fullGap.length = 10 * M + 1 := by
    dsimp [fullGap]
    rw [List.length_append, hflat_len, List.length_singleton]
  refine ⟨hu_len, hu0, hfull_len, ?_, ?_⟩
  · intro m c hm hc
    have hlt : m * M + c < 10 * M := by
      calc m * M + c < m * M + M := by omega
      _ = (m + 1) * M := by ring
      _ ≤ 10 * M := Nat.mul_le_mul_right M hm
    dsimp [fullGap]
    rw [List.getElem?_append_left (by omega)]
    have hlen_m : ∀ y ∈ (u.take 10).map (yBlockC M), y.length = M := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      exact yBlockC_length (by omega) b
    rw [list_flatten_getElem?_uniform _ M hlen_m m c (by simp [hu_len, hm]) hc]
    have hm_take : m < (u.take 10).length := by simp [hu_len, hm]
    simp only [List.getElem_map, List.getElem_take]
    rw [yBlockC_getElem? (by omega)]
    have hu_some : u[m] = u[m]! := by
      have hm_u : m < u.length := by omega
      simp [hm_u]
    rw [hu_some]
    split_ifs with hc0
    · rfl
    · simp
  · dsimp [fullGap]
    rw [List.getElem?_append_right (by omega), hflat_len, Nat.sub_self]
    simp

theorem no_extended_root_in_exact_stream {k : ℕ} (hk : 88 ≤ k) (hj : 1 ≤ liftJ k) :
    let L := liftL k
    let δ := liftDelta L
    let M := liftM L
    let T := liftRoot0 δ M
    let u := seedPrefixForTail (computedTail L)
    let fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
    ∀ (hv : T ++ fullGap ≠ []) (p : ℕ),
      streamBlock (T ++ fullGap) hv p k ≠ T ++ List.replicate (liftJ k) false := by
  have ⟨hk_eq, hj_lt, hL, hδ, hM, _, hML⟩ := lift_params_spec hk
  have ⟨hu_len, hu0, hfull_len, hfull_get, hfull_last⟩ := exactFullGap_specs hk
  dsimp only
  set L := liftL k
  set δ := liftDelta L
  set M := liftM L
  set T := liftRoot0 δ M
  set u := seedPrefixForTail (computedTail L)
  set fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
  set v := T ++ fullGap
  have hT_len : T.length = 8 * L := by
    rw [liftRoot0_length (by omega) (by omega), show δ + M = L by omega]
  have hv_len : v.length = 8 * L + 10 * M + 1 := by
    simp only [v, List.length_append, hT_len, hfull_len]
    omega
  have h9_le : 9 * δ ≤ L + 7 := Nat.mul_div_le (L + 7) 9
  have h16L : 16 * L < v.length := by omega
  have hT_get : ∀ i c : ℕ, i < 8 → c < L →
      T[i * L + c]? =
        if c = 0 then some seedHole[i]!
        else if c < δ then some false
        else if c < δ + 2 then some true
        else some false :=
    fun i c hi hc => liftRoot0_getElem? hL hi hc
  have h11_loc : ∀ q : ℕ, ∀ hv : v ≠ [],
      streamLetter v hv q = true → streamLetter v hv (q + 1) = true →
      ∃ i < 8, q % v.length = i * L + δ := by
    intro q hv hq hq1
    have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
    set r := q % v.length
    have hr_lt : r < v.length := Nat.mod_lt q hv_pos
    have hq_eq : v[r]? = some true := by
      rw [List.getElem?_eq_getElem hr_lt]
      exact congrArg some hq
    have hq1_eq : v[(q + 1) % v.length]? = some true := by
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ hv_pos)]
      exact congrArg some hq1
    by_cases hr1 : r < 8 * L
    · set i := r / L
      set c := r % L
      have hi : i < 8 := Nat.div_lt_of_lt_mul (by omega)
      have hc : c < L := Nat.mod_lt r (by omega)
      have hric : i * L + c = r := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod r L
      have hvr : v[r]? = T[i * L + c]? := by
        simp only [v]
        rw [List.getElem?_append_left (by omega), hric]
      rw [hvr, hT_get i c hi hc] at hq_eq
      by_cases hc0 : c = 0
      · have hr1_next : (q + 1) % v.length = r + 1 := by
          have hmod1 : (q + 1) % v.length = (r + 1) % v.length := by
            dsimp [r]; simp [Nat.add_mod]
          rw [hmod1, Nat.mod_eq_of_lt (by omega)]
        have hnext_lt : i * L + (c + 1) < 8 * L := by
          have : c + 1 < L := by omega
          calc i * L + (c + 1) < i * L + L := by omega
          _ = (i + 1) * L := by ring
          _ ≤ 8 * L := Nat.mul_le_mul_right L hi
        have hvr1 : v[(q + 1) % v.length]? = T[i * L + (c + 1)]? := by
          rw [hr1_next]
          simp only [v]
          rw [List.getElem?_append_left (by omega), show r + 1 = i * L + (c + 1) by omega]
        rw [hvr1, hT_get i (c + 1) hi (by omega)] at hq1_eq
        simp [hc0, show 1 < δ by omega] at hq1_eq
      · by_cases hc_lt : c < δ
        · simp [hc0, hc_lt] at hq_eq
        · by_cases hc_eq : c = δ
          · exact ⟨i, hi, by rw [← hric, hc_eq]⟩
          · by_cases hc_eq1 : c = δ + 1
            · have hc2 : c + 1 = δ + 2 := by omega
              have hc2_lt : c + 1 < L := by omega
              have hr1_next : (q + 1) % v.length = r + 1 := by
                have hmod1 : (q + 1) % v.length = (r + 1) % v.length := by
                  dsimp [r]; simp [Nat.add_mod]
                rw [hmod1, Nat.mod_eq_of_lt (by omega)]
              have hnext_lt : i * L + (c + 1) < 8 * L := by
                calc i * L + (c + 1) < i * L + L := by omega
                _ = (i + 1) * L := by ring
                _ ≤ 8 * L := Nat.mul_le_mul_right L hi
              have hvr1 : v[(q + 1) % v.length]? = T[i * L + (c + 1)]? := by
                rw [hr1_next]
                simp only [v]
                rw [List.getElem?_append_left (by omega), show r + 1 = i * L + (c + 1) by omega]
              rw [hvr1, hT_get i (c + 1) hi hc2_lt] at hq1_eq
              simp [hc2, show ¬ (δ + 2 < δ) by omega] at hq1_eq
            · have hge2 : δ + 2 ≤ c := by omega
              simp [hc0, show ¬ (c < δ) by omega, show ¬ (c < δ + 2) by omega] at hq_eq
    · by_cases hr2 : r < 8 * L + 10 * M
      · set s := r - 8 * L
        have hs_lt : s < 10 * M := by omega
        set m := s / M
        set c := s % M
        have hm : m < 10 := Nat.div_lt_of_lt_mul (by omega)
        have hc : c < M := Nat.mod_lt s (by omega)
        have hsmc : m * M + c = s := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod s M
        by_cases hc0 : c = 0
        · have hs1_lt : s + 1 < 10 * M := by
            have : c + 1 < M := by omega
            calc s + 1 = m * M + 1 := by omega
            _ < m * M + M := by omega
            _ = (m + 1) * M := by ring
            _ ≤ 10 * M := Nat.mul_le_mul_right M hm
          have hr1_next : (q + 1) % v.length = r + 1 := by
            have hmod1 : (q + 1) % v.length = (r + 1) % v.length := by
              dsimp [r]; simp [Nat.add_mod]
            rw [hmod1, Nat.mod_eq_of_lt (by omega)]
          have hvr1 : v[(q + 1) % v.length]? = fullGap[m * M + 1]? := by
            rw [hr1_next]
            simp only [v]
            rw [List.getElem?_append_right (by omega), hT_len]
            congr 1
            omega
          rw [hvr1, hfull_get m 1 hm (by omega)] at hq1_eq
          simp at hq1_eq
        · have hvr : v[r]? = fullGap[m * M + c]? := by
            simp only [v]
            rw [List.getElem?_append_right (by omega), hT_len, hsmc]
          rw [hvr, hfull_get m c hm hc] at hq_eq
          simp [hc0] at hq_eq
      · have hr_eq : r = 8 * L + 10 * M := by omega
        have hr1_next : (q + 1) % v.length = 0 := by
          have hmod1 : (q + 1) % v.length = (r + 1) % v.length := by
            dsimp [r]; simp [Nat.add_mod]
          rw [hmod1, show r + 1 = v.length by omega, Nat.mod_self]
        have hvr1 : v[(q + 1) % v.length]? = T[0 * L + 0]? := by
          rw [hr1_next]
          simp only [v]
          rw [List.getElem?_append_left (by omega)]
          simp
        rw [hvr1, hT_get 0 0 (by omega) (by omega)] at hq1_eq
        simp only [↓reduceIte] at hq1_eq
        exact absurd hq1_eq (by decide)
  intro hv p hblk
  have hmatch : ∀ i : ℕ, i < 8 →
      streamLetter v hv (p + (i * L + δ)) = true ∧
      streamLetter v hv (p + (i * L + δ + 1)) = true := by
    intro i hi
    have hidx0 : i * L + δ < k := by
      have : (i + 1) * L ≤ 8 * L := Nat.mul_le_mul_right L hi
      rw [Nat.succ_mul] at this
      omega
    have hidx1 : i * L + δ + 1 < k := by
      have : (i + 1) * L ≤ 8 * L := Nat.mul_le_mul_right L hi
      rw [Nat.succ_mul] at this
      omega
    have hT0 : i * L + δ < T.length := by
      rw [hT_len]
      calc i * L + δ < i * L + L := by omega
      _ = (i + 1) * L := by ring
      _ ≤ 8 * L := Nat.mul_le_mul_right L hi
    have hT1 : i * L + δ + 1 < T.length := by
      rw [hT_len]
      calc i * L + δ + 1 < i * L + L := by omega
      _ = (i + 1) * L := by ring
      _ ≤ 8 * L := Nat.mul_le_mul_right L hi
    have hg0 := congrArg (·[i * L + δ]?) hblk
    have hg1 := congrArg (·[i * L + δ + 1]?) hblk
    rw [streamBlock_getElem? v hv p k (i * L + δ) hidx0,
      List.getElem?_append_left hT0, hT_get i δ hi (by omega)] at hg0
    rw [streamBlock_getElem? v hv p k (i * L + δ + 1) hidx1,
      List.getElem?_append_left hT1, show i * L + δ + 1 = i * L + (δ + 1) by omega,
      hT_get i (δ + 1) hi (by omega)] at hg1
    simp only [show δ ≠ 0 by omega, ↓reduceIte, lt_self_iff_false,
      show δ < δ + 2 by omega, Option.some.injEq] at hg0
    simp only [show δ + 1 ≠ 0 by omega, ↓reduceIte, show ¬ (δ + 1 < δ) by omega,
      show δ + 1 < δ + 2 by omega, Option.some.injEq] at hg1
    exact ⟨hg0, hg1⟩
  obtain ⟨h0a, h0b⟩ := hmatch 0 (by omega)
  obtain ⟨h7a, h7b⟩ := hmatch 7 (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at h0a h0b
  obtain ⟨i₀, hi₀, hm0⟩ := h11_loc (p + δ) hv h0a (by simpa [Nat.add_assoc] using h0b)
  obtain ⟨i₇, hi₇, hm7⟩ := h11_loc (p + (7 * L + δ)) hv h7a (by simpa [Nat.add_assoc] using h7b)
  have hmod7 : (p + (7 * L + δ)) % v.length = ((i₀ + 7) * L + δ) % v.length := by
    rw [show p + (7 * L + δ) = (p + δ) + 7 * L by omega, Nat.add_mod, hm0,
      ← Nat.mod_eq_of_lt (show i₀ * L + δ < v.length by
        have : i₀ * L ≤ 7 * L := Nat.mul_le_mul_right L (by omega)
        omega),
      ← Nat.add_mod]
    congr 1
    ring
  rw [hm7] at hmod7
  have hlt15 : (i₀ + 7) * L + δ < v.length := by
    have : (i₀ + 7) * L + δ ≤ 14 * L + δ := by
      have : (i₀ + 7) * L ≤ 14 * L := Nat.mul_le_mul_right L (by omega)
      omega
    omega
  rw [Nat.mod_eq_of_lt hlt15] at hmod7
  have hi0_eq : i₀ = 0 := by
    have hmul_eq : (i₀ + 7) * L = i₇ * L := by omega
    have h7_eq : i₀ + 7 = i₇ := Nat.mul_right_cancel (by omega) hmul_eq
    omega
  rw [hi0_eq, Nat.zero_mul, Nat.zero_add] at hm0
  have hp_mod : p % v.length = 0 := by
    have hsum : (p % v.length + δ) % v.length = δ := by
      simpa [Nat.add_mod] using hm0
    have hp_lt : p % v.length < v.length := Nat.mod_lt p (List.length_pos_iff.mpr hv)
    by_contra hne
    have hp_pos : 0 < p % v.length := Nat.pos_of_ne_zero hne
    by_cases hlt_v : p % v.length + δ < v.length
    · rw [Nat.mod_eq_of_lt hlt_v] at hsum
      omega
    · have hge_v : v.length ≤ p % v.length + δ := Nat.le_of_not_lt hlt_v
      have hlt_2v : p % v.length + δ - v.length < v.length := by omega
      have heq_sub : (p % v.length + δ) % v.length = p % v.length + δ - v.length := by
        have h1 : p % v.length + δ = v.length + (p % v.length + δ - v.length) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt_2v]
      rw [heq_sub] at hsum
      omega
  have hidx8 : 8 * L < k := by omega
  have h8 := congrArg (·[8 * L]?) hblk
  rw [streamBlock_getElem? v hv p k (8 * L) hidx8] at h8
  have hp8_mod : (p + 8 * L) % v.length = 8 * L := by
    rw [Nat.add_mod, hp_mod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hletter8 : streamLetter v hv (p + 8 * L) = true := by
    dsimp [streamLetter]
    have hget_v : v[(p + 8 * L) % v.length]? = some true := by
      rw [hp8_mod]
      simp only [v]
      rw [List.getElem?_append_right (by omega), hT_len, Nat.sub_self]
      have hg0 := hfull_get 0 0 (by omega) (by omega)
      simpa [hu0] using hg0
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hv))] at hget_v
    exact Option.some.inj hget_v
  rw [hletter8] at h8
  rw [List.getElem?_append_right (by rw [hT_len]), hT_len, Nat.sub_self] at h8
  have hrep0 : (List.replicate (liftJ k) false)[0]? = some false := by
    rw [List.getElem?_replicate]; simp [show 0 < liftJ k by omega]
  rw [hrep0] at h8
  simp at h8

private theorem list_flatten_getElem_take {A : Type*} (l : List (List A)) (m idx : ℕ)
    (hm : m < l.length) (hidx : idx < l[m].length) :
    (l.take m).flatten.length + idx < l.flatten.length ∧
    l.flatten[(l.take m).flatten.length + idx]? = some l[m][idx] := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a as ih =>
    cases m with
    | zero =>
      have hidx' : idx < a.length := by simpa using hidx
      simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add,
        List.flatten_cons, List.length_append, List.getElem_cons_zero]
      refine ⟨by omega, ?_⟩
      rw [List.getElem?_append_left hidx', List.getElem?_eq_getElem hidx']
    | succ m' =>
      have hm' : m' < as.length := by simpa using hm
      have hidx' : idx < as[m'].length := by simpa using hidx
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append,
        List.getElem_cons_succ]
      obtain ⟨hlt, hget⟩ := ih m' hm' hidx'
      refine ⟨by omega, ?_⟩
      rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hget

private theorem list_take_succ_flatten_length {A : Type*} (l : List (List A)) (m : ℕ)
    (hm : m < l.length) :
    (l.take (m + 1)).flatten.length = (l.take m).flatten.length + l[m].length := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a as ih =>
    cases m with
    | zero => simp
    | succ m' =>
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append,
        List.getElem_cons_succ]
      rw [ih m' (by simpa using hm)]
      omega

private theorem yCode_parse_eq_yParseTok {δ M : ℕ} (hM : δ + 2 ≤ M)
    (v : List Bool) (hv : v ≠ []) (pos : ℕ) (ys : List (List Bool))
    (hys : ∀ y ∈ ys, y ∈ yCode δ M)
    (hflat : ys.flatten = streamBlock v hv pos ys.flatten.length) :
    yParsePos δ M v hv pos ys.length = pos + ys.flatten.length ∧
    ∀ m : ℕ, (hm : m < ys.length) → ys[m] = yParseTok δ M v hv pos m := by
  induction ys generalizing pos with
  | nil =>
    simp [yParsePos]
  | cons y ys ih =>
    have hy_mem : y ∈ yCode δ M := hys y (by simp)
    have hy_len_eq : y.length = yTargetLen δ M y := (mem_yCode_iff y).mp hy_mem
    have hy_bd := yTargetLen_bounds δ M y
    simp only [List.flatten_cons, List.length_append] at hflat
    rw [streamBlock_add] at hflat
    have hsplit := List.append_inj hflat (by simp)
    have hy_blk : y = streamBlock v hv pos y.length := hsplit.1
    have hys_blk : ys.flatten = streamBlock v hv (pos + y.length) ys.flatten.length := hsplit.2
    have htake : y.take (δ + 2) = (streamBlock v hv pos (δ + 2)).take (δ + 2) := by
      have hsp : y.length = (δ + 2) + (y.length - (δ + 2)) := by omega
      conv_lhs => rw [hy_blk, hsp, streamBlock_add]
      rw [List.take_left' (by simp), List.take_of_length_le (by simp)]
    have hteq := yTargetLen_depends_take δ M y (streamBlock v hv pos (δ + 2))
      (by omega) (by simp) htake
    have hstep_len : yParseStepLen δ M v hv pos = y.length := by
      dsimp [yParseStepLen]
      rw [← hteq, ← hy_len_eq]
    have hpos1 : yParsePos δ M v hv pos 1 = pos + y.length := by
      simp [yParsePos, hstep_len]
    have htok0 : yParseTok δ M v hv pos 0 = y := by
      dsimp [yParseTok, yParsePos]
      rw [hstep_len]
      exact hy_blk.symm
    obtain ⟨ih_pos, ih_tok⟩ := ih (pos + y.length) (fun z hz => hys z (by simp [hz])) hys_blk
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, List.flatten_cons, List.length_append]
      rw [show ys.length + 1 = 1 + ys.length by omega, yParsePos_add, hpos1, ih_pos]
      omega
    · intro m hm
      cases m with
      | zero => exact htok0.symm
      | succ m' =>
        have hm' : m' < ys.length := by simp only [List.length_cons] at hm; omega
        have hsucc : (y :: ys)[m' + 1] = ys[m'] := rfl
        rw [hsucc, show m' + 1 = 1 + m' by omega, yParseTok_add, hpos1]
        exact ih_tok m' hm'

private theorem yParse_exact_stream_period {k : ℕ} (hk : 88 ≤ k) :
    let L := liftL k
    let δ := liftDelta L
    let M := liftM L
    let T := liftRoot0 δ M
    let u := seedPrefixForTail (computedTail L)
    let fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
    let v := T ++ fullGap
    ∀ hv : v ≠ [],
      yParsePos δ M v hv (8 * L) 19 = (8 * L) + v.length ∧
      (List.range 19).map (fun r => yProj (yParseTok δ M v hv (8 * L) r)) =
        u ++ computedTail L := by
  have ⟨_, _, hL, hδ, hM, _, hML⟩ := lift_params_spec hk
  have ⟨hu_len, hu0, hfull_len, hfull_get, hfull_last⟩ := exactFullGap_specs hk
  dsimp only
  set L := liftL k
  set δ := liftDelta L
  set M := liftM L
  set T := liftRoot0 δ M
  set u := seedPrefixForTail (computedTail L)
  set fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
  set v := T ++ fullGap
  intro hv
  have hT_len : T.length = 8 * L := by
    rw [liftRoot0_length (by omega) (by omega), show δ + M = L by omega]
  have hv_len : v.length = 8 * L + 10 * M + 1 := by
    simp only [v, List.length_append, hT_len, hfull_len]
    omega
  let ys_gap := (u.take 10).map (yBlockC M)
  have hys_len : ys_gap.length = 10 := by simp [ys_gap, hu_len]
  have hys_mem : ∀ y ∈ ys_gap, y ∈ yCode δ M := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    exact yBlockC_mem_yCode hδ hM b
  have hys_flat_len : ys_gap.flatten.length = 10 * M := by
    rw [List.length_flatten]
    have hmap : ys_gap.map List.length = List.replicate 10 M := by
      apply List.ext_getElem
      · simp [ys_gap, hu_len]
      · intro i hi1 hi2
        simp only [ys_gap, List.getElem_map, List.getElem_replicate]
        exact yBlockC_length (by omega) _
    rw [hmap, List.sum_replicate]
    simp
  have hys_blk : ys_gap.flatten = streamBlock v hv (8 * L) ys_gap.flatten.length := by
    rw [hys_flat_len]
    apply List.ext_getElem
    · simp [hys_flat_len]
    · intro i hi1 hi2
      have hi10 : i < 10 * M := by simpa [hys_flat_len] using hi1
      rw [streamBlock_getElem v hv (8 * L) (10 * M) i hi2]
      simp only [streamLetter]
      have hlt_v : 8 * L + i < v.length := by omega
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hv)),
        Nat.mod_eq_of_lt hlt_v]
      have h1 : fullGap[i]? = some ys_gap.flatten[i] := by
        dsimp [fullGap, ys_gap]
        rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      have h2 : v[8 * L + i]? = fullGap[i]? := by
        simp only [v]
        rw [List.getElem?_append_right (by omega), hT_len, Nat.add_sub_cancel_left]
      rw [h2, h1]
  obtain ⟨hpos10, htok10⟩ := yCode_parse_eq_yParseTok hM v hv (8 * L) ys_gap hys_mem hys_blk
  rw [hys_len, hys_flat_len] at hpos10
  have hpos10_eq : yParsePos δ M v hv (8 * L) 10 = v.length - 1 := by omega
  have hT_blk0 : streamBlock v hv 0 (8 * L) = T := by
    apply List.ext_getElem
    · simp [hT_len]
    · intro i hi1 hi2
      rw [streamBlock_getElem v hv 0 (8 * L) i hi1]
      simp only [streamLetter]
      have hlt : i < v.length := by omega
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hv)),
        Nat.zero_add, Nat.mod_eq_of_lt hlt, ← List.getElem?_eq_getElem hi2]
      simp only [v]
      rw [List.getElem?_append_left (by omega)]
  have hT_blk : streamBlock v hv v.length (8 * L) = T := by
    simpa using (streamBlock_add_mul_length v hv 0 1 (8 * L)).trans hT_blk0
  have hT_at : ∀ c : ℕ, c < L →
      streamLetter v hv (v.length + c) =
        if c = 0 then seedHole[0]!
        else if c < δ then false
        else if c < δ + 2 then true
        else false := by
    intro c hc
    have hlt8 : 0 * L + c < 8 * L := by omega
    have hget := streamBlock_getElem? v hv v.length (8 * L) (0 * L + c) hlt8
    rw [hT_blk, liftRoot0_getElem? hL (by omega) hc] at hget
    rw [Nat.zero_mul, Nat.zero_add] at hget
    apply Option.some.inj
    rw [← hget]
    split_ifs <;> rfl
  have hfind10 : first11Offset δ (streamBlock v hv (v.length - 1) (δ + 2)) = none := by
    dsimp [first11Offset]
    rw [List.find?_eq_none]
    intro b hb
    rw [List.mem_range] at hb
    by_cases hbδ : b < δ
    · have hpos_b1 : v.length - 1 + (b + 1) = v.length + b := by omega
      have hget := streamBlock_getElem? v hv (v.length - 1) (δ + 2) (b + 1) (by omega)
      rw [hpos_b1, hT_at b (by omega)] at hget
      by_cases hb0 : b = 0
      · simp only [hb0, ↓reduceIte] at hget
        have hfalse : (streamBlock v hv (v.length - 1) (δ + 2))[0 + 1]? = some false := by
          rw [hget, seedHole_zero_eq_false]
        rw [hb0, hfalse]
        simp
      · simp only [hb0, ↓reduceIte, hbδ] at hget
        simp [hget]
    · have hb_eq : b = δ := by omega
      have hpos_b : v.length - 1 + b = v.length + (δ - 1) := by omega
      have hget := streamBlock_getElem? v hv (v.length - 1) (δ + 2) b (by omega)
      rw [hpos_b, hT_at (δ - 1) (by omega)] at hget
      have h1 : δ - 1 ≠ 0 := by omega
      have h2 : δ - 1 < δ := by omega
      simp only [h1, ↓reduceIte, h2] at hget
      simp [hget]
  have hstep10 : yParseStepLen δ M v hv (v.length - 1) = M := by
    dsimp [yParseStepLen, yTargetLen]
    rw [hfind10]
  have hpos11 : yParsePos δ M v hv (8 * L) 11 = v.length + (M - 1) := by
    rw [yParsePos, hpos10_eq, hstep10]
    omega
  have htok10_proj : yProj (yParseTok δ M v hv (8 * L) 10) = u[10]! := by
    dsimp [yParseTok]
    rw [hpos10_eq, hstep10, yProj_streamBlock v hv (v.length - 1) M (by omega)]
    have hlet0 : streamLetter v hv (v.length - 1) = u[10]! := by
      dsimp [streamLetter]
      have hlt : v.length - 1 < v.length := by omega
      have hT_le : T.length ≤ v.length - 1 := by omega
      have hv_sub : v.length - 1 - T.length = 10 * M := by omega
      have hv_get : v[(v.length - 1) % v.length]? = fullGap[10 * M]? := by
        rw [Nat.mod_eq_of_lt hlt]
        change (T ++ fullGap)[v.length - 1]? = fullGap[10 * M]?
        rw [List.getElem?_append_right hT_le, hv_sub]
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hv)), hfull_last] at hv_get
      exact Option.some.inj hv_get
    have hlet1 : streamLetter v hv (v.length - 1 + 1) = false := by
      rw [show v.length - 1 + 1 = v.length + 0 by omega, hT_at 0 (by omega)]
      exact seedHole_zero_eq_false
    rw [hlet0, hlet1]
    simp
  have halign := (yParse_cross_liftRoot0_alignment hL v hv (8 * L) v.length hT_blk).2
    11 (M - 1) (by omega) hpos11
  refine ⟨?_, ?_⟩
  · rw [show (19 : ℕ) = 11 + 8 by rfl, halign.1]
    omega
  · apply List.ext_getElem
    · simp [hu_len, computedTail]
    · intro r hr1 hr2
      have hr19 : r < 19 := by simpa using hr1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hr10 : r < 10
      · have htok_r := (htok10 r (by omega)).symm
        have hproj_r : yProj (yParseTok δ M v hv (8 * L) r) = u[r]! := by
          rw [htok_r]
          dsimp [ys_gap]
          rw [List.getElem_map, List.getElem_take, yProj_yBlockC (by omega)]
          simp [show r < u.length by omega]
        rw [hproj_r, List.getElem_append_left (by omega)]
        simp [show r < u.length by omega]
      · by_cases hr_eq10 : r = 10
        · subst hr_eq10
          rw [htok10_proj, List.getElem_append_left (by omega)]
          simp [show 10 < u.length by omega]
        · have hr_ge11 : 11 ≤ r := by omega
          have hi_lt : r - 11 < 8 := by omega
          have htok_r := halign.2 ⟨r - 11, hi_lt⟩
          rw [show 11 + (r - 11) = r by omega] at htok_r
          rw [htok_r, List.getElem_append_right (by omega)]
          simp only [hu_len, computedTail, List.getElem_map, List.getElem_range]
          rfl

private theorem liftCode0_walk_blocks {δ M : ℕ} (hδ : 2 ≤ δ) (hM : δ + 2 ≤ M)
    {v : List Bool} {hv : v ≠ []} {i j : Fin v.length} {m : ℕ}
    (hw : BoundaryWalk (liftCode0 δ M : Set (List Bool)) v hv i j m) :
    ∃ blocks : List (List (List Bool)),
      (∀ ys ∈ blocks, (∀ y ∈ ys, y ∈ yCode δ M) ∧ ys.map yProj ∈ seedDict) ∧
      blocks.flatten.flatten = streamBlock v hv i.val blocks.flatten.flatten.length ∧
      j.val = (i.val + blocks.flatten.flatten.length) % v.length ∧
      m ≤ blocks.flatten.flatten.length := by
  induction hw with
  | refl i =>
    refine ⟨[], fun _ h => by simp at h, ?_, ?_, by omega⟩
    · simp [streamBlock_zero]
    · simp [Nat.mod_eq_of_lt i.isLt]
  | @step i mid j n hedge hrest ih =>
    rcases hedge with ⟨z, hz_mem, hblock, hmid⟩
    have hz_ne : z ≠ [] := (liftCode0_isPrefixCode hδ hM).1 z (Finset.mem_coe.mpr hz_mem)
    obtain ⟨ys, hys_mem, hys_proj, rfl⟩ := (mem_liftCode0_iff z).mp (Finset.mem_coe.mp hz_mem)
    obtain ⟨blocks, hblocks, hflat_rest, hj_rest, hm_rest⟩ := ih
    have hz_pos : 0 < ys.flatten.length := List.length_pos_iff.mpr hz_ne
    refine ⟨ys :: blocks, fun b hb => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hys_mem, hys_proj⟩
      · exact hblocks b hb
    · simp only [List.flatten_cons, List.flatten_append, List.length_append]
      rw [streamBlock_add, hblock]
      congr 1
      rw [← streamBlock_mod v hv (i.val + ys.flatten.length) blocks.flatten.flatten.length,
        ← hmid]
      exact hflat_rest
    · simp only [List.flatten_cons, List.flatten_append, List.length_append]
      rw [hj_rest, hmid, Nat.mod_add_mod, Nat.add_assoc]
    · simp only [List.flatten_cons, List.flatten_append, List.length_append]
      omega

/-- **Upper bound for `Z_k, T_k` (`k ≥ 88`)**:
`wordPower (liftRoot k ++ exactGap k) k ∉ Fact (WordMonoid ↑(liftCode k))`. -/
theorem liftCode_exact_gap_missing {k : ℕ} (hk : 88 ≤ k) :
    wordPower (liftRoot k ++ exactGap k) k ∉ Fact (WordMonoid (liftCode k : Set (List Bool))) := by
  have ⟨hk_eq, hj_lt, hL, hδ, hM, _, hML⟩ := lift_params_spec hk
  have ⟨hu_len, _, hfull_len, _, _⟩ := exactFullGap_specs hk
  set L := liftL k
  set δ := liftDelta L
  set M := liftM L
  set T := liftRoot0 δ M
  set u := seedPrefixForTail (computedTail L)
  set fullGap := ((u.take 10).map (yBlockC M)).flatten ++ [u[10]!]
  set v := T ++ fullGap
  have hT_len : T.length = 8 * L := by
    rw [liftRoot0_length (by omega) (by omega), show δ + M = L by omega]
  have hv : v ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [v, List.length_append, hT_len, List.length_nil] at hlen
    omega
  have hv_len : v.length = 8 * L + 10 * M + 1 := by
    simp only [v, List.length_append, hT_len, hfull_len]
    omega
  have hveq : liftRoot k ++ exactGap k = v := (exactGap_concat hk).2
  intro hfact
  have hcyc_k : HasBoundaryCycle (liftCode k : Set (List Bool)) (liftRoot k ++ exactGap k)
      (hveq ▸ hv) :=
    (lemma_3_prefix_cycle_iff_pow (liftCode k) (liftCode_nonempty hk) (liftCode_isPrefixCode hk)
      (liftCode_height hk).1 (liftRoot k) (exactGap k) (liftRoot_length hk)
      (liftRoot_not_mem_pref hk)).mpr hfact
  have hcyc_v : HasBoundaryCycle (liftCode k : Set (List Bool)) v hv := by
    simpa [hveq] using hcyc_k
  have hcyc_0 : HasBoundaryCycle (liftCode0 δ M : Set (List Bool)) v hv := by
    rcases hcyc_v with ⟨i₀, n, hn_pos, hw⟩
    have hedge_0 : ∀ a b : Fin v.length,
        BoundaryEdge (liftCode k : Set (List Bool)) v hv a b →
        BoundaryEdge (liftCode0 δ M : Set (List Bool)) v hv a b := by
      intro a b ⟨z, hz, hblk, hb⟩
      dsimp [liftCode] at hz
      split_ifs at hz with hj0
      · exact ⟨z, hz, hblk, hb⟩
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz
        rcases hz with rfl | hz0
        · exfalso
          have hlen_z : (T ++ List.replicate (liftJ k) false).length = k := by
            rw [List.length_append, hT_len, List.length_replicate]
            omega
          rw [hlen_z] at hblk
          exact no_extended_root_in_exact_stream hk (Nat.pos_of_ne_zero hj0) hv a.val hblk
        · exact ⟨z, Finset.mem_coe.mpr hz0, hblk, hb⟩
    have hw_0 : ∀ {a b : Fin v.length} {m : ℕ},
        BoundaryWalk (liftCode k : Set (List Bool)) v hv a b m →
        BoundaryWalk (liftCode0 δ M : Set (List Bool)) v hv a b m := by
      intro a b m hwalk_ab
      induction hwalk_ab with
      | refl a => exact BoundaryWalk.refl a
      | step hedge _ ih => exact BoundaryWalk.step (hedge_0 _ _ hedge) ih
    exact ⟨i₀, n, hn_pos, hw_0 hw⟩
  rcases hcyc_0 with ⟨i₀, n, hn_pos, hwalk⟩
  have hwalk_big := boundaryWalk_cycle_pow hwalk (22 * v.length)
  obtain ⟨blocks, hblocks, hflat_blk, _, hlen_big⟩ := liftCode0_walk_blocks hδ hM hwalk_big
  have h22 : 22 * v.length ≤ blocks.flatten.flatten.length := by
    have : 22 * v.length ≤ (22 * v.length) * n := Nat.le_mul_of_pos_right _ hn_pos
    omega
  set ys_all := blocks.flatten
  have hys_mem : ∀ y ∈ ys_all, y ∈ yCode δ M := by
    intro y hy
    rcases List.mem_flatten.mp hy with ⟨ys, hys, hy_in⟩
    exact (hblocks ys hys).1 y hy_in
  obtain ⟨hparse_pos, hparse_tok⟩ := yCode_parse_eq_yParseTok hM v hv i₀.val ys_all hys_mem hflat_blk
  have hex : ∃ m : ℕ, v.length ≤ yParsePos δ M v hv i₀.val m := by
    refine ⟨v.length, ?_⟩
    have hge := yParsePos_ge_add_mul δ M v hv i₀.val v.length
    have hmul : v.length ≤ v.length * M := Nat.le_mul_of_pos_right _ (by omega)
    omega
  classical
  let k₀ := Nat.find hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    have hspec : v.length ≤ yParsePos δ M v hv i₀.val k₀ := Nat.find_spec hex
    rw [hk0, yParsePos] at hspec
    omega
  set r := k₀ - 1
  have hk₀_eq : k₀ = r + 1 := by omega
  have hr_lt : yParsePos δ M v hv i₀.val r < v.length := by
    by_contra hge
    have hmin := Nat.find_min hex (show r < k₀ by omega)
    exact hmin (Nat.le_of_not_lt hge)
  have hr_ge : v.length ≤ yParsePos δ M v hv i₀.val (r + 1) := by
    have hspec : v.length ≤ yParsePos δ M v hv i₀.val k₀ := Nat.find_spec hex
    rwa [hk₀_eq] at hspec
  have hT_blk0 : streamBlock v hv 0 (8 * L) = T := by
    apply List.ext_getElem
    · simp [hT_len]
    · intro i hi1 hi2
      rw [streamBlock_getElem v hv 0 (8 * L) i hi1]
      simp only [streamLetter]
      have hlt : i < v.length := by omega
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hv)),
        Nat.zero_add, Nat.mod_eq_of_lt hlt, ← List.getElem?_eq_getElem hi2]
      simp only [v]
      rw [List.getElem?_append_left (by omega)]
  have hT_blk : streamBlock v hv v.length (8 * L) = T := by
    simpa using (streamBlock_add_mul_length v hv 0 1 (8 * L)).trans hT_blk0
  have halign := yParse_cross_liftRoot0_alignment hL v hv i₀.val v.length hT_blk
  have ha_le : yParsePos δ M v hv i₀.val (r + 1) - v.length ≤ M - 1 :=
    halign.1 r hr_lt hr_ge
  have hpos_r1 : yParsePos δ M v hv i₀.val (r + 1) =
      v.length + (yParsePos δ M v hv i₀.val (r + 1) - v.length) := by
    omega
  have halign2 := (halign.2 (r + 1) _ ha_le hpos_r1).1
  set t₁ := r + 1 + 8
  have ht₁_pos : yParsePos δ M v hv i₀.val t₁ = 8 * L + 1 * v.length := by
    dsimp [t₁]
    rw [halign2]
    omega
  obtain ⟨hper19_raw, hproj19_raw⟩ := yParse_exact_stream_period hk hv
  have hper19 : yParsePos δ M v hv (8 * L) 19 = 8 * L + 1 * v.length := by
    rw [one_mul]
    exact hper19_raw
  have hper_add : ∀ c : ℕ,
      yParsePos δ M v hv (8 * L) (c * 19) = 8 * L + c * v.length := by
    intro c
    induction c with
    | zero => simp [yParsePos]
    | succ c ih =>
      rw [Nat.succ_mul c 19, Nat.add_comm (c * 19) 19, yParsePos_add, hper19,
        yParsePos_add_mul_length, ih]
      ring
  have htok19_add : ∀ s : ℕ,
      yParseTok δ M v hv (8 * L) (s + 19) = yParseTok δ M v hv (8 * L) s := by
    intro s
    rw [Nat.add_comm s 19, yParseTok_add, hper19, yParseTok_add_mul_length]
  have htok19_mod : ∀ s : ℕ,
      yParseTok δ M v hv (8 * L) s = yParseTok δ M v hv (8 * L) (s % 19) := by
    intro s
    have hdiv : s = (s / 19) * 19 + s % 19 := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod s 19).symm
    conv_lhs => rw [hdiv]
    clear hdiv
    generalize s / 19 = c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul c 19, Nat.add_assoc (c * 19) 19 (s % 19),
        Nat.add_comm 19 (s % 19), ← Nat.add_assoc (c * 19) (s % 19) 19, htok19_add, ih]
  have ht₁_tok : ∀ s : ℕ,
      yParseTok δ M v hv i₀.val (t₁ + s) = yParseTok δ M v hv (8 * L) (s % 19) := by
    intro s
    rw [yParseTok_add, ht₁_pos, yParseTok_add_mul_length, htok19_mod]
  have ht₁_pos_20 : t₁ + 20 * 19 < ys_all.length := by
    by_contra hge
    have hle : ys_all.length ≤ t₁ + 20 * 19 := Nat.le_of_not_lt hge
    have hmono : yParsePos δ M v hv i₀.val ys_all.length ≤
        yParsePos δ M v hv i₀.val (t₁ + 20 * 19) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact le_of_lt (yParsePos_mono (by omega) v hv i₀.val hlt)
    have hpos_20 : yParsePos δ M v hv i₀.val (t₁ + 20 * 19) = 8 * L + 21 * v.length := by
      rw [yParsePos_add, ht₁_pos, yParsePos_add_mul_length, hper_add 20]
      ring
    rw [hparse_pos, hpos_20] at hmono
    omega
  let P : ℕ → ℕ := fun m => (blocks.take m).flatten.length
  have hP0 : P 0 = 0 := by simp [P]
  have hPend : P blocks.length = ys_all.length := by
    dsimp [P, ys_all]
    rw [List.take_length]
  have hblock_len : ∀ (m : ℕ) (_ : m < blocks.length),
      1 ≤ blocks[m].length ∧ blocks[m].length ≤ 8 := by
    intro m hm
    have hmem := (hblocks blocks[m] (List.getElem_mem hm)).2
    have h68 := seedDict_len_six_or_eight _ hmem
    simp only [List.length_map] at h68
    omega
  have hP_step : ∀ (m : ℕ) (_ : m < blocks.length),
      P (m + 1) = P m + blocks[m].length :=
    fun m hm => list_take_succ_flatten_length blocks m hm
  have hex_m : ∃ m : ℕ, m ≤ blocks.length ∧ t₁ ≤ P m :=
    ⟨blocks.length, le_refl _, by rw [hPend]; omega⟩
  let m₀ := Nat.find hex_m
  have hm₀_spec := Nat.find_spec hex_m
  have hm₀_le : m₀ ≤ blocks.length := hm₀_spec.1
  have hm₀_ge : t₁ ≤ P m₀ := hm₀_spec.2
  have hm₀_lt : P m₀ < t₁ + 8 := by
    by_cases hm0 : m₀ = 0
    · rw [hm0, hP0]
      omega
    · have hprev_lt : P (m₀ - 1) < t₁ := by
        by_contra hge
        exact Nat.find_min hex_m (show m₀ - 1 < m₀ by omega) ⟨by omega, Nat.le_of_not_lt hge⟩
      have hstep := hP_step (m₀ - 1) (by omega)
      have hlen := (hblock_len (m₀ - 1) (by omega)).2
      rw [show m₀ - 1 + 1 = m₀ by omega] at hstep
      omega
  have hP_bound : ∀ j : ℕ, m₀ + j ≤ blocks.length → P (m₀ + j) ≤ P m₀ + 8 * j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, hP_step (m₀ + j) (by omega)]
      have hlen := (hblock_len (m₀ + j) (by omega)).2
      have := ih (by omega)
      omega
  have hm₀_19 : m₀ + 19 < blocks.length := by
    by_contra hle
    have hblk_le : blocks.length ≤ m₀ + 19 := Nat.le_of_not_lt hle
    have hsub := hP_bound (blocks.length - m₀) (by omega)
    rw [show m₀ + (blocks.length - m₀) = blocks.length by omega, hPend] at hsub
    have : 8 * (blocks.length - m₀) ≤ 8 * 19 := Nat.mul_le_mul_left 8 (by omega)
    omega
  let w₁₉ := u ++ computedTail L
  have hw₁₉_len : w₁₉.length = 19 := by
    simp [w₁₉, hu_len, computedTail]
  have hw₁₉_ne : w₁₉ ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [hw₁₉_len] at hlen
  have hproj19 : (List.range 19).map (fun r => yProj (yParseTok δ M v hv (8 * L) r)) = w₁₉ :=
    hproj19_raw
  have hw₁₉_at : ∀ s : ℕ,
      streamLetter w₁₉ hw₁₉_ne s = yProj (yParseTok δ M v hv i₀.val (t₁ + s)) := by
    intro s
    rw [ht₁_tok]
    have hs19 : s % 19 < 19 := Nat.mod_lt s (by omega)
    have hmod_lt : s % w₁₉.length < w₁₉.length := Nat.mod_lt s (List.length_pos_iff.mpr hw₁₉_ne)
    have hmod_eq : s % w₁₉.length = s % 19 := by rw [hw₁₉_len]
    have hget_lhs :
        ((List.range 19).map (fun r => yProj (yParseTok δ M v hv (8 * L) r)))[s % 19]? =
          some (yProj (yParseTok δ M v hv (8 * L) (s % 19))) := by
      rw [List.getElem?_eq_getElem (by simp [hs19])]
      simp
    have hget_rhs : w₁₉[s % w₁₉.length]? = some (streamLetter w₁₉ hw₁₉_ne s) :=
      List.getElem?_eq_getElem hmod_lt
    have hget_eq : w₁₉[s % w₁₉.length]? =
        ((List.range 19).map (fun r => yProj (yParseTok δ M v hv (8 * L) r)))[s % 19]? := by
      rw [hproj19, hmod_eq]
    rw [hget_rhs, hget_lhs] at hget_eq
    exact Option.some.inj hget_eq
  let phase : Fin 20 → Fin 19 := fun j =>
    ⟨(P (m₀ + j.val) - t₁) % 19, Nat.mod_lt _ (by omega)⟩
  have hcard : Fintype.card (Fin 19) < Fintype.card (Fin 20) := by simp
  obtain ⟨a₁, a₂, hne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt phase hcard
  have hpair : ∃ j₁ j₂ : Fin 20, j₁.val < j₂.val ∧ phase j₁ = phase j₂ := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a₁, a₂, hlt, hpeq⟩
    · exact ⟨a₂, a₁, hlt, hpeq.symm⟩
  obtain ⟨j₁, j₂, hj_lt12, hph_eq⟩ := hpair
  have hP_mono : ∀ a b : ℕ, a ≤ b → b ≤ blocks.length → P a ≤ P b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, hP_step (a + d) (by omega)]
      have := ih (by omega)
      omega
  have hwalk_seed : ∀ (d a : ℕ), t₁ ≤ P a → a + d ≤ blocks.length →
      BoundaryWalk (seedDict : Set (List Bool)) w₁₉ hw₁₉_ne
        ⟨(P a - t₁) % 19, by rw [hw₁₉_len]; exact Nat.mod_lt _ (by omega)⟩
        ⟨(P (a + d) - t₁) % 19, by rw [hw₁₉_len]; exact Nat.mod_lt _ (by omega)⟩ d := by
    intro d
    induction d with
    | zero =>
      intro a _ _
      simpa using BoundaryWalk.refl _
    | succ d ih =>
      intro a ha had
      have ha_lt : a < blocks.length := by omega
      have ha1_le : t₁ ≤ P (a + 1) := by
        have := hP_mono a (a + 1) (by omega) (by omega)
        omega
      let x := blocks[a].map yProj
      have hx_mem : x ∈ seedDict := (hblocks blocks[a] (List.getElem_mem ha_lt)).2
      have hx_len : x.length = blocks[a].length := by simp [x]
      have hPa1 : P (a + 1) = P a + x.length := by
        rw [hx_len]
        exact hP_step a ha_lt
      have hmid_val : ((P (a + 1) - t₁) % 19 : ℕ) = ((P a - t₁) % 19 + x.length) % 19 := by
        rw [hPa1, show P a + x.length - t₁ = (P a - t₁) + x.length by omega, Nat.mod_add_mod]
      have hblk_x : streamBlock w₁₉ hw₁₉_ne ((P a - t₁) % 19) x.length = x := by
        apply List.ext_getElem
        · simp
        · intro idx hi1 hi2
          have hidx_lt : idx < blocks[a].length := by simpa [x] using hi2
          rw [streamBlock_getElem w₁₉ hw₁₉_ne ((P a - t₁) % 19) x.length idx hi1]
          have hletter_mod : streamLetter w₁₉ hw₁₉_ne ((P a - t₁) % 19 + idx) =
              streamLetter w₁₉ hw₁₉_ne ((P a - t₁) + idx) := by
            apply Option.some.inj
            dsimp only [streamLetter]
            rw [← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hw₁₉_ne)),
              ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hw₁₉_ne))]
            congr 1
            rw [hw₁₉_len, Nat.mod_add_mod]
          rw [hletter_mod, hw₁₉_at ((P a - t₁) + idx), show t₁ + ((P a - t₁) + idx) = P a + idx by omega]
          obtain ⟨hflat_lt, hflat_get⟩ := list_flatten_getElem_take blocks a idx ha_lt hidx_lt
          have hidx_ys : P a + idx < ys_all.length := hflat_lt
          have htok_eq : yParseTok δ M v hv i₀.val (P a + idx) = ys_all[P a + idx] :=
            (hparse_tok (P a + idx) hidx_ys).symm
          have hys_get : ys_all[P a + idx] = blocks[a][idx] := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem hidx_ys]
            exact hflat_get
          rw [htok_eq, hys_get]
          simp [x]
      have hedge : BoundaryEdge (seedDict : Set (List Bool)) w₁₉ hw₁₉_ne
          ⟨(P a - t₁) % 19, by rw [hw₁₉_len]; exact Nat.mod_lt _ (by omega)⟩
          ⟨(P (a + 1) - t₁) % 19, by rw [hw₁₉_len]; exact Nat.mod_lt _ (by omega)⟩ := by
        refine ⟨x, Finset.mem_coe.mpr hx_mem, hblk_x, ?_⟩
        change (P (a + 1) - t₁) % 19 = ((P a - t₁) % 19 + x.length) % w₁₉.length
        rw [hw₁₉_len]
        exact hmid_val
      have hrest := ih (a + 1) ha1_le (by omega)
      rw [show a + 1 + d = a + (d + 1) by omega] at hrest
      exact BoundaryWalk.step hedge hrest
  have hm0_j1 : t₁ ≤ P (m₀ + j₁.val) := by
    have := hP_mono m₀ (m₀ + j₁.val) (by omega) (by omega)
    omega
  have hwalk_cyc := hwalk_seed (j₂.val - j₁.val) (m₀ + j₁.val) hm0_j1 (by omega)
  rw [show m₀ + j₁.val + (j₂.val - j₁.val) = m₀ + j₂.val by omega] at hwalk_cyc
  have hend_eq :
      (⟨(P (m₀ + j₂.val) - t₁) % 19, by rw [hw₁₉_len]; exact Nat.mod_lt _ (by omega)⟩ :
        Fin w₁₉.length) =
      ⟨(P (m₀ + j₁.val) - t₁) % 19, by rw [hw₁₉_len]; exact Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    have := congrArg Fin.val hph_eq
    simpa [phase] using this.symm
  rw [hend_eq] at hwalk_cyc
  have hseed_cyc : HasBoundaryCycle (seedDict : Set (List Bool)) w₁₉ hw₁₉_ne :=
    ⟨⟨(P (m₀ + j₁.val) - t₁) % 19, by rw [hw₁₉_len]; exact Nat.mod_lt _ (by omega)⟩,
      j₂.val - j₁.val, by omega, hwalk_cyc⟩
  have hacyc := (seedTailPairs_acyclic (computedTail L, u) (seedPrefixForTail_spec hL)).2.2.2
  rcases hacyc with ⟨hw19', hno⟩
  exact hno hseed_cyc

/-! ### Unique-Root Code `Z'_k` (`\label{sec:lift}`, lines 477–499) -/

theorem uniqueRootCode_nonempty {k : ℕ} (hk : 88 ≤ k) : (uniqueRootCode k).Nonempty :=
  Finset.Nonempty.mono Finset.subset_union_left (liftCode_nonempty hk)

theorem uniqueRootCode_isPrefixCode {k : ℕ} (hk : 88 ≤ k) :
    IsPrefixCode (uniqueRootCode k : Set (List Bool)) := by
  have h0 := liftCode_isPrefixCode hk
  have h0_max := (liftCode_height hk).1
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [uniqueRootCode, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      Finset.mem_filter, mem_wordsLen_iff] at hx
    rcases hx with hx0 | ⟨hx_len, _, _⟩
    · exact h0.1 x (Finset.mem_coe.mpr hx0)
    · intro hnil
      rw [hnil, List.length_nil] at hx_len
      omega
  · intro x hx y hy hpref
    simp only [uniqueRootCode, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      Finset.mem_filter, mem_wordsLen_iff] at hx hy
    rcases hx with hx0 | ⟨hx_len, _, hx_nopref⟩ <;>
      rcases hy with hy0 | ⟨hy_len, _, hy_nopref⟩
    · exact h0.2 x (Finset.mem_coe.mpr hx0) y (Finset.mem_coe.mpr hy0) hpref
    · exact absurd hpref (hy_nopref x hx0)
    · have hy_le : y.length ≤ k := h0_max y (Finset.mem_coe.mpr hy0)
      rcases hpref with ⟨c, hc⟩
      have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hc
        simp only [List.length_append] at this
        omega)
      subst hc0
      simpa using hc
    · rcases hpref with ⟨c, hc⟩
      have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hc
        simp only [List.length_append] at this
        omega)
      subst hc0
      simpa using hc

theorem uniqueRootCode_height {k : ℕ} (hk : 88 ≤ k)
    (hne : (uniqueRootCode k).Nonempty := uniqueRootCode_nonempty hk) :
    HasMaxHeight (uniqueRootCode k : Set (List Bool)) k ∧ Height (uniqueRootCode k) hne = k := by
  have h0_max := (liftCode_height hk).1
  have h0_eq := (liftCode_height hk).2
  have hmax : HasMaxHeight (uniqueRootCode k : Set (List Bool)) k := by
    intro x hx
    simp only [uniqueRootCode, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      Finset.mem_filter, mem_wordsLen_iff] at hx
    rcases hx with hx0 | ⟨hx_len, _, _⟩
    · exact h0_max x (Finset.mem_coe.mpr hx0)
    · omega
  refine ⟨hmax, le_antisymm (height_le_iff.mpr hmax) ?_⟩
  have hsub : (liftCode k).image List.length ⊆ (uniqueRootCode k).image List.length :=
    Finset.image_subset_image Finset.subset_union_left
  have hle : Height (liftCode k) (liftCode_nonempty hk) ≤ Height (uniqueRootCode k) hne :=
    Finset.max'_subset _ hsub
  omega

private theorem not_isPrefix_liftRoot_of_mem_liftCode {k : ℕ} (hk : 88 ≤ k)
    {z : List Bool} (hz : z ∈ liftCode k) : ¬ z <+: liftRoot k := by
  have ⟨_, hj_lt, _, hδ, hM, _, _⟩ := lift_params_spec hk
  dsimp [liftCode] at hz
  dsimp [liftRoot]
  intro hpref
  split_ifs at hz hpref with hj0
  · exact not_isPrefix_liftRoot0_of_mem_liftCode0 hδ hM hz hpref
  · simp only [Finset.mem_insert] at hz
    rcases hz with rfl | hz0
    · set r0 := liftRoot0 (liftDelta (liftL k)) (liftM (liftL k))
      rcases hpref with ⟨c, hc⟩
      have hidx := congrArg (·[r0.length]?) hc
      have h1 : (r0 ++ List.replicate (liftJ k) false ++ c)[r0.length]? = some false := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_append_left (by simp; omega)]
        simp [show 0 < liftJ k by omega]
      have h2 : (r0 ++ [true] ++ List.replicate (liftJ k - 1) false)[r0.length]? = some true := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
        simp
      rw [h1, h2] at hidx
      simp at hidx
    · have hz0_le : z.length ≤ (liftRoot0 (liftDelta (liftL k)) (liftM (liftL k))).length := by
        rw [liftRoot0_length (by omega) (by omega)]
        exact (liftCode0_height hδ hM).1 z (Finset.mem_coe.mpr hz0)
      rw [List.append_assoc] at hpref
      have hz0_r0 : z <+: liftRoot0 (liftDelta (liftL k)) (liftM (liftL k)) :=
        isPrefix_of_isPrefix_append hpref hz0_le
      exact not_isPrefix_liftRoot0_of_mem_liftCode0 hδ hM hz0 hz0_r0

theorem uniqueRootCode_root_not_mem_pref {k : ℕ} (hk : 88 ≤ k) :
    liftRoot k ∉ Pref (WordMonoid (uniqueRootCode k : Set (List Bool))) := by
  rintro ⟨r, zs, hzs, hword⟩
  cases zs with
  | nil =>
    have hlen := congrArg List.length hword
    simp only [List.flatten_nil, List.length_nil, List.length_append] at hlen
    rw [liftRoot_length hk] at hlen
    omega
  | cons z₀ zs' =>
    have hz₀_mem : z₀ ∈ uniqueRootCode k := Finset.mem_coe.mp (hzs z₀ (by simp))
    have hz₀_len : z₀.length ≤ (liftRoot k).length := by
      rw [liftRoot_length hk]
      exact (uniqueRootCode_height hk).1 z₀ (Finset.mem_coe.mpr hz₀_mem)
    have hz₀_pref : z₀ <+: liftRoot k :=
      isPrefix_of_isPrefix_append ⟨zs'.flatten, by simpa using hword⟩ hz₀_len
    simp only [uniqueRootCode, Finset.mem_union, Finset.mem_filter, mem_wordsLen_iff] at hz₀_mem
    rcases hz₀_mem with hz₀_0 | ⟨hz₀_k, hz₀_ne, _⟩
    · exact not_isPrefix_liftRoot_of_mem_liftCode hk hz₀_0 hz₀_pref
    · rcases hz₀_pref with ⟨c, hc⟩
      have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hc
        simp only [List.length_append, liftRoot_length hk] at this
        omega)
      subst hc0
      exact hz₀_ne (by simpa using hc)

theorem uniqueRootCode_root_unique {k : ℕ} (hk : 88 ≤ k) (w : List Bool) (hw : w.length = k)
    (hnot : w ∉ Pref (WordMonoid (uniqueRootCode k : Set (List Bool)))) :
    w = liftRoot k := by
  have hclaim : ∀ n : ℕ, ∀ u : List Bool, u.length = n → u.length ≤ k → u ≠ liftRoot k →
      u ∈ Pref (WordMonoid (uniqueRootCode k : Set (List Bool))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hun hu_le hu_ne
      subst hun
      by_cases hex : ∃ z ∈ uniqueRootCode k, z <+: u
      · obtain ⟨z, hz, ⟨u', hu'⟩⟩ := hex
        have hz_ne : z ≠ [] := (uniqueRootCode_isPrefixCode hk).1 z (Finset.mem_coe.mpr hz)
        have hz_pos : 0 < z.length := List.length_pos_iff.mpr hz_ne
        have hu'_len : u'.length < u.length := by
          have := congrArg List.length hu'
          simp only [List.length_append] at this
          omega
        have hu'_le : u'.length ≤ k := by omega
        have hu'_ne : u' ≠ liftRoot k := by
          intro heq
          rw [heq, liftRoot_length hk] at hu'_len
          omega
        obtain ⟨s, hs⟩ := ih u'.length hu'_len u' rfl hu'_le hu'_ne
        refine ⟨s, ?_⟩
        rw [← hu', List.append_assoc]
        exact append_mem_wordMonoid (mem_wordMonoid_of_mem (Finset.mem_coe.mpr hz)) hs
      · push Not at hex
        by_cases hu_eq : u.length = k
        · have hu_mem : u ∈ uniqueRootCode k := by
            simp only [uniqueRootCode, Finset.mem_union, Finset.mem_filter, mem_wordsLen_iff]
            right
            exact ⟨hu_eq, hu_ne, fun z hz => hex z (Finset.mem_union_left _ hz)⟩
          exact mem_pref_of_mem (mem_wordMonoid_of_mem (Finset.mem_coe.mpr hu_mem))
        · have hu_lt : u.length < k := by omega
          let d := k - u.length
          let w1 := u ++ List.replicate d false
          let w2 := u ++ List.replicate d true
          have hw1_len : w1.length = k := by simp [w1, d]; omega
          have hw2_len : w2.length = k := by simp [w2, d]; omega
          have hw12_ne : w1 ≠ w2 := by
            intro heq
            have hidx := congrArg (·[u.length]?) heq
            have hd : 0 < d := by omega
            simp [w1, w2, hd] at hidx
          have hex_w' : ∃ w' : List Bool, w'.length = k ∧ w' ≠ liftRoot k ∧ u <+: w' := by
            by_cases h1 : w1 = liftRoot k
            · exact ⟨w2, hw2_len, fun h2 => hw12_ne (h1.trans h2.symm), ⟨_, rfl⟩⟩
            · exact ⟨w1, hw1_len, h1, ⟨_, rfl⟩⟩
          obtain ⟨w', hw'_len, hw'_ne, ⟨r, hr⟩⟩ := hex_w'
          by_cases hex_lift : ∃ z ∈ liftCode k, z <+: w'
          · obtain ⟨z, hz, ⟨c, hc⟩⟩ := hex_lift
            have hzu_not : ¬ z <+: u := hex z (Finset.mem_union_left _ hz)
            have huz : u <+: z := by
              by_cases hle : z.length ≤ u.length
              · exfalso
                apply hzu_not
                have hzc : z <+: u ++ r := ⟨c, by rw [hc, hr]⟩
                exact isPrefix_of_isPrefix_append hzc hle
              · have hlt : u.length < z.length := Nat.lt_of_not_le hle
                have heq' : u ++ r = z ++ c := by rw [hr, hc]
                have htake := congrArg (List.take u.length) heq'
                rw [List.take_left, List.take_append_of_le_length (by omega)] at htake
                exact htake ▸ List.take_prefix u.length z
            rcases huz with ⟨s, hs⟩
            exact ⟨s, hs ▸ mem_wordMonoid_of_mem (Finset.mem_coe.mpr (Finset.mem_union_left _ hz))⟩
          · push Not at hex_lift
            have hw'_mem : w' ∈ uniqueRootCode k := by
              simp only [uniqueRootCode, Finset.mem_union, Finset.mem_filter, mem_wordsLen_iff]
              right
              exact ⟨hw'_len, hw'_ne, hex_lift⟩
            exact ⟨r, hr ▸ mem_wordMonoid_of_mem (Finset.mem_coe.mpr hw'_mem)⟩
  by_contra hne
  exact hnot (hclaim w.length w rfl (le_of_eq hw) hne)

theorem uniqueRootCode_incomplete {k : ℕ} (hk : 88 ≤ k) :
    ∃ w : List Bool, w ∉ Fact (WordMonoid (uniqueRootCode k : Set (List Bool))) := by
  let X := uniqueRootCode k
  have hX : X.Nonempty := uniqueRootCode_nonempty hk
  have hpref : IsPrefixCode (X : Set (List Bool)) := uniqueRootCode_isPrefixCode hk
  have hkill : ∀ n : ℕ, ∀ S : Finset (List Bool),
      S.card = n → S ⊆ ProperPrefixes X →
      ∃ w : List Bool, ∀ q ∈ S, readerRun X q w = none := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hsub
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨[], fun q hq => by simp at hq⟩
      · obtain ⟨q₀, hq₀⟩ := hSne
        have hq₀_pp : q₀ ∈ ProperPrefixes X := hsub hq₀
        obtain ⟨x, hxX, hlt, ⟨suf, hxsuf⟩⟩ := mem_properPrefixes_iff.mp hq₀_pp
        have hrun_suf : readerRun X q₀ suf = some [] := by
          have h1 := readerRun_codeword hpref hxX
          have h2 := readerRun_nil_properPrefix hpref hq₀_pp
          rw [← hxsuf, readerRun_append, h2] at h1
          simpa using h1
        let u := suf ++ liftRoot k
        have hrun_u_q0 : readerRun X q₀ u = none := by
          dsimp [u]
          rw [readerRun_append, hrun_suf]
          simp only [Option.bind_some]
          cases hr : readerRun X [] (liftRoot k) with
          | none => rfl
          | some q' =>
            exfalso
            apply uniqueRootCode_root_not_mem_pref hk
            rw [mem_pref_wordMonoid_iff_readerRun hX hpref]
            simp [hr]
        let stepSet : List Bool → Finset (List Bool) := fun q =>
          match readerRun X q u with
          | none => ∅
          | some q' => {q'}
        let S' := (S.erase q₀).biUnion stepSet
        have hS'_sub : S' ⊆ ProperPrefixes X := by
          intro q' hq'
          simp only [S', Finset.mem_biUnion, Finset.mem_erase] at hq'
          rcases hq' with ⟨q, ⟨_, hqS⟩, hstep⟩
          cases hr : readerRun X q u with
          | none => simp [stepSet, hr] at hstep
          | some q'' =>
            simp only [stepSet, hr, Finset.mem_singleton] at hstep
            subst hstep
            exact (readerRun_mem_properPrefixes hX hpref (hsub hqS) hr).1
        have hS'_card : S'.card < n := by
          let f : List Bool → List Bool := fun q => (readerRun X q u).getD []
          have hsub_img : S' ⊆ (S.erase q₀).image f := by
            intro q' hq'
            simp only [S', Finset.mem_biUnion, Finset.mem_erase] at hq'
            rcases hq' with ⟨q, ⟨hqq0, hqS⟩, hstep⟩
            cases hr : readerRun X q u with
            | none => simp [stepSet, hr] at hstep
            | some q'' =>
              simp only [stepSet, hr, Finset.mem_singleton] at hstep
              subst hstep
              refine Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqq0, hqS⟩, ?_⟩
              simp [f, hr]
          have h1 : S'.card ≤ ((S.erase q₀).image f).card := Finset.card_le_card hsub_img
          have h2 : ((S.erase q₀).image f).card ≤ (S.erase q₀).card := Finset.card_image_le
          have h3 : (S.erase q₀).card < S.card := Finset.card_erase_lt_of_mem hq₀
          omega
        obtain ⟨w', hw'⟩ := ih S'.card hS'_card S' rfl hS'_sub
        refine ⟨u ++ w', fun q hq => ?_⟩
        by_cases hqq0 : q = q₀
        · subst hqq0
          rw [readerRun_append, hrun_u_q0]
          rfl
        · rw [readerRun_append]
          cases hr : readerRun X q u with
          | none => rfl
          | some q' =>
            simp only [Option.bind_some]
            apply hw' q'
            simp only [S', Finset.mem_biUnion, Finset.mem_erase]
            exact ⟨q, ⟨hqq0, hq⟩, by simp [stepSet, hr]⟩
  obtain ⟨w, hw⟩ := hkill (ProperPrefixes X).card (ProperPrefixes X) rfl (Finset.Subset.refl _)
  refine ⟨w, ?_⟩
  rw [mem_fact_wordMonoid_iff_readerRun hX hpref]
  rintro ⟨q, hq, hsome⟩
  rw [hw q hq] at hsome
  simp at hsome

/-! ### Main Theorem 7 and Corollaries -/

/-- **Theorem 7** (`\label{thm:lift}`, Section 5):
For every integer `k ≥ 88`, with `k = 8 * L + j` (`L = liftL k`, `j = liftJ k`),
`δ = liftDelta L = ⌈(L - 1) / 9⌉`, and `M = liftM L = L - δ`:
1. `liftCode k` is a nonempty binary prefix code of exact height `k`, `liftRoot k` has length `k`
   and lies outside `Pref (WordMonoid ↑(liftCode k))`, and
   `sigma ↑(liftCode k) (liftRoot k) = 10 * M + 1 - j` (with both explicit lower and upper bounds
   and the `10/9 * k + O(1)` inequalities `10 * k ≤ 9 * σ + 194 ∧ 9 * σ ≤ 10 * k + 19`).
2. `uniqueRootCode k` is an incomplete nonempty binary prefix code of exact height `k` whose
   ONLY length-`k` word outside `Pref (WordMonoid ↑(uniqueRootCode k))` is `liftRoot k`, and
   `10 * M + 1 - j ≤ sigma ↑(uniqueRootCode k) (liftRoot k)`. -/
theorem theorem_7_lift (k : ℕ) (hk : 88 ≤ k) :
    let L := liftL k
    let j := liftJ k
    let M := liftM L
    let sig := 10 * M + 1 - j
    (∃ hZ : (liftCode k).Nonempty,
      IsPrefixCode (liftCode k : Set (List Bool)) ∧
      Height (liftCode k) hZ = k ∧
      (liftRoot k).length = k ∧
      liftRoot k ∉ Pref (WordMonoid (liftCode k : Set (List Bool))) ∧
      sigma (liftCode k : Set (List Bool)) (liftRoot k) = sig ∧
      (∀ s : List Bool, s.length < sig → ∀ m : ℕ, 1 ≤ m →
        wordPower (liftRoot k ++ s) m ∈ Fact (WordMonoid (liftCode k : Set (List Bool)))) ∧
      (∃ s : List Bool, s.length = sig ∧
        wordPower (liftRoot k ++ s) k ∉ Fact (WordMonoid (liftCode k : Set (List Bool)))) ∧
      10 * k ≤ 9 * sig + 194 ∧ 9 * sig ≤ 10 * k + 19) ∧
    (∃ hZ' : (uniqueRootCode k).Nonempty,
      IsPrefixCode (uniqueRootCode k : Set (List Bool)) ∧
      Height (uniqueRootCode k) hZ' = k ∧
      (∃ w : List Bool, w ∉ Fact (WordMonoid (uniqueRootCode k : Set (List Bool)))) ∧
      (liftRoot k).length = k ∧
      liftRoot k ∉ Pref (WordMonoid (uniqueRootCode k : Set (List Bool))) ∧
      (∀ w : List Bool, w.length = k →
        w ∉ Pref (WordMonoid (uniqueRootCode k : Set (List Bool))) → w = liftRoot k) ∧
      sig ≤ sigma (uniqueRootCode k : Set (List Bool)) (liftRoot k) ∧
      (∀ s : List Bool, s.length < sig → ∀ m : ℕ, 1 ≤ m →
        wordPower (liftRoot k ++ s) m ∈ Fact (WordMonoid (uniqueRootCode k : Set (List Bool))))) := by
  dsimp only
  have ⟨hk_eq, hj_lt, hL, hδ, hM, _, hML⟩ := lift_params_spec hk
  set L := liftL k
  set j := liftJ k
  set δ := liftDelta L
  set M := liftM L
  set sig := 10 * M + 1 - j
  have h9_le : 9 * δ ≤ L + 7 := Nat.mul_div_le (L + 7) 9
  have h9_lt : L + 7 < 9 * (δ + 1) := Nat.lt_mul_div_succ (L + 7) (by omega : 0 < 9)
  have hM9 : 9 ≤ M := by omega
  have hsig_eq : sig + j = 10 * M + 1 := by
    dsimp [sig]
    omega
  have hbound1 : 10 * k ≤ 9 * sig + 194 := by omega
  have hbound2 : 9 * sig ≤ 10 * k + 19 := by omega
  have hZ_short : ∀ s : List Bool, s.length < sig → ∀ m : ℕ, 1 ≤ m →
      wordPower (liftRoot k ++ s) m ∈ Fact (WordMonoid (liftCode k : Set (List Bool))) :=
    fun s hs m hm => liftCode_short_gaps_fact hk s hs m hm
  have hZ_witness : ∃ s : List Bool, s.length = sig ∧
      wordPower (liftRoot k ++ s) k ∉ Fact (WordMonoid (liftCode k : Set (List Bool))) :=
    ⟨exactGap k, (exactGap_concat hk).1, liftCode_exact_gap_missing hk⟩
  have hZ_sig : sigma (liftCode k : Set (List Bool)) (liftRoot k) = sig := by
    apply sigma_eq_of_bounds hZ_short
    obtain ⟨s, hs_len, hs_not⟩ := hZ_witness
    exact ⟨s, hs_len, k, by omega, hs_not⟩
  have hZ'_short : ∀ s : List Bool, s.length < sig → ∀ m : ℕ, 1 ≤ m →
      wordPower (liftRoot k ++ s) m ∈ Fact (WordMonoid (uniqueRootCode k : Set (List Bool))) := by
    intro s hs m hm
    have hsub : (liftCode k : Set (List Bool)) ⊆ (uniqueRootCode k : Set (List Bool)) :=
      Finset.coe_subset.mpr Finset.subset_union_left
    exact fact_mono (wordMonoid_mono hsub) (hZ_short s hs m hm)
  have hZ'_incomp := uniqueRootCode_incomplete hk
  have hZ'_sig : sig ≤ sigma (uniqueRootCode k : Set (List Bool)) (liftRoot k) := by
    apply le_sigma_of_forall_lt
    · obtain ⟨s, hs_not⟩ := exists_pow_not_mem_fact_of_incomplete (liftRoot k) (by omega : 1 ≤ k) hZ'_incomp
      exact ⟨s, k, by omega, hs_not⟩
    · exact hZ'_short
  refine ⟨⟨liftCode_nonempty hk, liftCode_isPrefixCode hk, (liftCode_height hk).2,
      liftRoot_length hk, liftRoot_not_mem_pref hk, hZ_sig, hZ_short, hZ_witness,
      hbound1, hbound2⟩,
    ⟨uniqueRootCode_nonempty hk, uniqueRootCode_isPrefixCode hk, (uniqueRootCode_height hk).2,
      hZ'_incomp, liftRoot_length hk, uniqueRootCode_root_not_mem_pref hk,
      uniqueRootCode_root_unique hk, hZ'_sig, hZ'_short⟩⟩

/-- **Corollary to Theorem 7** (`\label{thm:lift}`):
Every proposed uniform repeated-separator bound `k + C` (with `C` constant) fails even when the
height-`k` right-uncompletable root `t` may be chosen. -/
theorem theorem_7_refutes_uniform_additive_bound :
    ∀ C : ℕ, ∃ (k : ℕ) (X : Finset (List Bool)) (hX : X.Nonempty),
      IsPrefixCode (X : Set (List Bool)) ∧
      Height X hX = k ∧
      (∃ t : List Bool, t.length = k ∧ t ∉ Pref (WordMonoid (X : Set (List Bool)))) ∧
      ∀ t : List Bool, t.length = k → t ∉ Pref (WordMonoid (X : Set (List Bool))) →
        ∀ s : List Bool, s.length ≤ k + C → ∀ m : ℕ, 1 ≤ m →
          wordPower (t ++ s) m ∈ Fact (WordMonoid (X : Set (List Bool))) := by
  intro C
  let L := 9 * (C + 20)
  let k := 8 * L
  have hk : 88 ≤ k := by omega
  have hL_eq : liftL k = L := by simp [liftL, k]
  have hj_eq : liftJ k = 0 := by simp [liftJ, k]
  have hδ_eq : liftDelta L = C + 20 := by
    dsimp [liftDelta, L]
    have h1 := Nat.mul_div_le (9 * (C + 20) + 7) 9
    have h2 := Nat.lt_mul_div_succ (9 * (C + 20) + 7) (by omega : 0 < 9)
    omega
  have hM_eq : liftM L = 8 * (C + 20) := by
    dsimp [liftM]
    rw [hδ_eq]
    omega
  have hsig_gt : k + C < 10 * liftM (liftL k) + 1 - liftJ k := by
    rw [hL_eq, hj_eq, hM_eq]
    omega
  obtain ⟨hX, hpref, hht, _, htlen, htpref, huniq, _, hfact⟩ := (theorem_7_lift k hk).2
  refine ⟨k, uniqueRootCode k, hX, hpref, hht, ⟨liftRoot k, htlen, htpref⟩, ?_⟩
  intro t ht_len ht_pref s hs m hm
  have ht_eq : t = liftRoot k := huniq t ht_len ht_pref
  rw [ht_eq]
  exact hfact s (by omega) m hm

/-- **Witness-length lower bound** (`\label{sec:lift}`, lines 497–499):
For `k ≥ 88`, any missing `k`-fold witness `(liftRoot k ++ s)^k ∉ Fact (WordMonoid ↑(uniqueRootCode k))`
satisfies `9 * (wordPower (liftRoot k ++ s) k).length ≥ 19 * k ^ 2 - 194 * k`
(i.e. `(19 / 9) * k^2 - O(k)`). -/
theorem lift_witness_length_lower_bound {k : ℕ} (hk : 88 ≤ k) (s : List Bool)
    (hnot : wordPower (liftRoot k ++ s) k ∉ Fact (WordMonoid (uniqueRootCode k : Set (List Bool)))) :
    19 * k ^ 2 ≤ 9 * (wordPower (liftRoot k ++ s) k).length + 194 * k := by
  have h7 := theorem_7_lift k hk
  have hbound := h7.1.2.2.2.2.2.2.2.2.1
  have hsig_le := h7.2.2.2.2.2.2.2.2.1
  have hσ_le : sigma (uniqueRootCode k : Set (List Bool)) (liftRoot k) ≤ s.length :=
    sigma_le_of_witness (by omega : 1 ≤ k) hnot
  have h10k : 10 * k ≤ 9 * s.length + 194 := by omega
  have hmul : 10 * k * k ≤ (9 * s.length + 194) * k := Nat.mul_le_mul_right k h10k
  have hlen : (wordPower (liftRoot k ++ s) k).length = k * (k + s.length) := by
    rw [length_wordPower, List.length_append, liftRoot_length hk, Nat.mul_comm]
  rw [hlen]
  nlinarith

end LiftingConstruction

end NeraudSelmiPeriodic
