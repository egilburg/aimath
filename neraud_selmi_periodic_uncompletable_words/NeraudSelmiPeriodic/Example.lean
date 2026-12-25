module

public import NeraudSelmiPeriodic.Certificate
public import NeraudSelmiPeriodic.Defs
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Explicit Height-Five Counterexample, Corollary 4, and Shortest Missing Factor

This module bridges `CodeDegree.Periodic` (`NeraudSelmiPeriodic.Certificate`) into the general
`NeraudSelmiPeriodic` framework and formalizes:
- **Complete Theorem 1** (`theorem_1_complete`):
  - `exDict` is a nonempty prefix code of height `5`,
  - `exT` (`00101`) is the **unique** word of length `5` outside `Pref (WordMonoid exDict)`,
  - for every separator `s` with `s.length ≤ 5` and every `m ≥ 1`, `(exT ++ s)^m ∈ Fact (WordMonoid exDict)`,
  - `(exT ++ [false, false, false, false, false, true])^5 ∉ Fact (WordMonoid exDict)`,
  - `6` is the least separator length for which `(exT ++ s)^5` is uncompletable.
- **Corollary 4** (`corollary_4_shortest_excluded_period`):
  Every nonempty periodic word `v : List Bool` of length `< 11` has `wordPower v m ∈ Fact (WordMonoid exDict)`
  for all `m ≥ 1` (equivalently, every factor of `v^∞` lies in `Fact (WordMonoid exDict)`), while
  `v = exT ++ [false, false, false, false, false, true]` has length `11` and `wordPower v 5 ∉ Fact (WordMonoid exDict)`.
- **Appendix A Shortest Missing Factor** (`shortest_missing_factor_eq_20`):
  - Explicit witness `w20 := [false, true, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, true, false, true]` of length `20`
    satisfies `w20 ∉ Fact (WordMonoid exDict)`.
  - Every `w : List Bool` with `w.length < 20` satisfies `w ∈ Fact (WordMonoid exDict)`,
    verified via a closed 254-entry bitmask reachability table (`bfsCertTable`) checked by `decide`.
-/

set_option autoImplicit false

namespace NeraudSelmiPeriodic

open NeraudSelmiPeriodic.Foundation

section BridgeToCertificate

/-- The explicit binary prefix code `X` from Theorem 1, bridged from `CodeDegree.Periodic.dictionary`. -/
def exDict : Finset (List Bool) :=
  CodeDegree.Periodic.dictionary.toFinset

/-- The unique right-uncompletable length-five word `t = 00101`. -/
def exT : List Bool :=
  CodeDegree.Periodic.t

/-- The successful length-six separator `s = 000001`. -/
def exSep6 : List Bool :=
  [false, false, false, false, false, true]

/-- The shortest missing factor `w20` of length 20 (Appendix A). -/
def w20 : List Bool :=
  [false, true, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, true, false, true]

theorem mem_exDict_iff {w : List Bool} :
    w ∈ exDict ↔ w ∈ CodeDegree.Periodic.dictionary := by
  simp [exDict]

theorem mem_wordMonoid_exDict_iff {w : List Bool} :
    w ∈ WordMonoid (exDict : Set (List Bool)) ↔ CodeDegree.Periodic.generated w := by
  constructor
  · rintro ⟨ws, hws, rfl⟩
    exact ⟨ws, fun tok htok => mem_exDict_iff.mp (hws tok htok), rfl⟩
  · rintro ⟨ws, hws, rfl⟩
    exact ⟨ws, fun tok htok => mem_exDict_iff.mpr (hws tok htok), rfl⟩

theorem mem_fact_exDict_iff {w : List Bool} :
    w ∈ Fact (WordMonoid (exDict : Set (List Bool))) ↔ CodeDegree.Periodic.factor w := by
  simp only [mem_fact_iff, CodeDegree.Periodic.factor, mem_wordMonoid_exDict_iff]

theorem wordPower_eq_repetition (u : List Bool) (m : ℕ) :
    wordPower u m = CodeDegree.Periodic.repetition u m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [wordPower_succ, CodeDegree.Periodic.repetition, ih]

theorem exDict_nonempty : exDict.Nonempty := by
  decide

theorem exDict_isPrefixCode : IsPrefixCode (exDict : Set (List Bool)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x ∈ exDict := hx
    revert x hx'
    decide
  · intro x hx y hy hpref
    rcases hpref with ⟨c, hc⟩
    have htake : y.take x.length = x := by
      rw [← hc, List.take_left]
    exact CodeDegree.Periodic.dictionary_prefix_free
      (mem_exDict_iff.mp hx) (mem_exDict_iff.mp hy) htake

theorem exDict_hasMaxHeight_five : HasMaxHeight (exDict : Set (List Bool)) 5 := by
  intro x hx
  have hx' : x ∈ exDict := hx
  revert x hx'
  decide

theorem exDict_height_eq_five : Height exDict exDict_nonempty = 5 := by
  decide

theorem exT_length : exT.length = 5 := by
  decide

theorem exT_not_mem_pref : exT ∉ Pref (WordMonoid (exDict : Set (List Bool))) := by
  rintro ⟨right, h⟩
  exact CodeDegree.Periodic.t_root_uncompletable ⟨right, mem_wordMonoid_exDict_iff.mp h⟩

/-- **Uniqueness of `exT`** (Theorem 1, p. 2):
Every length-five binary word other than `exT` belongs to `Pref (WordMonoid exDict)`. -/
theorem exT_unique_length_five_outside_pref (w : List Bool) (hw : w.length = 5)
    (hnot : w ∉ Pref (WordMonoid (exDict : Set (List Bool)))) : w = exT := by
  by_contra hne
  have hmem_words : ∀ u : List Bool, u ∈ CodeDegree.Periodic.words u.length := by
    intro u
    induction u with
    | nil => decide
    | cons b rest ih => cases b <;> simp [CodeDegree.Periodic.words, List.mem_map, ih]
  have hw5 : w ∈ CodeDegree.Periodic.words 5 := hw ▸ hmem_words w
  have hw_filt : w ∈ (CodeDegree.Periodic.words 5).filter (· != exT) :=
    List.mem_filter.mpr ⟨hw5, bne_iff_ne.mpr hne⟩
  have hall : ((CodeDegree.Periodic.words 5).filter (· != exT)).all
      (fun u => (readerRun exDict [] u).isSome) = true := by
    decide
  have hsome : (readerRun exDict [] w).isSome = true :=
    List.all_eq_true.mp hall w hw_filt
  exact hnot ((mem_pref_wordMonoid_iff_readerRun exDict_nonempty exDict_isPrefixCode w).mpr hsome)

theorem exSep6_length : exSep6.length = 6 := by
  decide

theorem ex_all_powers_factor (s : List Bool) (hs : s.length ≤ 5) (m : ℕ) :
    wordPower (exT ++ s) m ∈ Fact (WordMonoid (exDict : Set (List Bool))) := by
  rw [wordPower_eq_repetition, mem_fact_exDict_iff]
  exact CodeDegree.Periodic.all_powers_factor s hs m

theorem ex_sep6_pow5_not_mem_fact :
    wordPower (exT ++ exSep6) 5 ∉ Fact (WordMonoid (exDict : Set (List Bool))) := by
  rw [wordPower_eq_repetition, mem_fact_exDict_iff]
  exact CodeDegree.Periodic.excluded_power_missing

/-- **Complete Theorem 1** (Section 2, p. 2):
`exDict` is a nonempty prefix code of height `5` with `exT` its unique length-5 word outside
`Pref (WordMonoid exDict)`; every separator `s` of length `≤ 5` has all powers `(exT ++ s)^m`
in `Fact (WordMonoid exDict)`; `(exT ++ exSep6)^5 ∉ Fact (WordMonoid exDict)`; and `6` is the
minimum length of a separator `s` with `(exT ++ s)^5 ∉ Fact (WordMonoid exDict)`. -/
theorem theorem_1_complete :
    exDict.Nonempty ∧
    IsPrefixCode (exDict : Set (List Bool)) ∧
    Height exDict exDict_nonempty = 5 ∧
    exT.length = 5 ∧
    exT ∉ Pref (WordMonoid (exDict : Set (List Bool))) ∧
    (∀ w : List Bool, w.length = 5 → w ∉ Pref (WordMonoid (exDict : Set (List Bool))) → w = exT) ∧
    (∀ s : List Bool, s.length ≤ 5 → ∀ m : ℕ, 1 ≤ m →
      wordPower (exT ++ s) m ∈ Fact (WordMonoid (exDict : Set (List Bool)))) ∧
    (exSep6.length = 6 ∧
      wordPower (exT ++ exSep6) 5 ∉ Fact (WordMonoid (exDict : Set (List Bool)))) ∧
    (∀ s : List Bool,
      wordPower (exT ++ s) 5 ∉ Fact (WordMonoid (exDict : Set (List Bool))) → 6 ≤ s.length) := by
  refine ⟨exDict_nonempty, exDict_isPrefixCode, exDict_height_eq_five, exT_length,
    exT_not_mem_pref, exT_unique_length_five_outside_pref,
    fun s hs m _ => ex_all_powers_factor s hs m, ⟨exSep6_length, ex_sep6_pow5_not_mem_fact⟩, ?_⟩
  intro s hs
  by_contra hlt
  have hle : s.length ≤ 5 := by omega
  exact hs (ex_all_powers_factor s hle 5)

end BridgeToCertificate

section Corollary4

/-- `exT = 00101` is unbordered: it has no nonempty proper prefix that is also a suffix. -/
theorem exT_unbordered :
    ∀ b : List Bool, b ≠ [] → b.length < exT.length → ¬ (b <+: exT ∧ b <:+ exT) := by
  intro b hne hlt ⟨⟨s, hs⟩, ⟨p, hp⟩⟩
  have htake : exT.take b.length = b := by
    rw [← hs, List.take_left]
  have hdrop : exT.drop (exT.length - b.length) = b := by
    have hlen : exT.length = p.length + b.length := by rw [← hp, List.length_append]
    rw [hlen, Nat.add_sub_cancel, ← hp, List.drop_left]
  have hb : b.length ∈ [1, 2, 3, 4] := by
    have hpos : 0 < b.length := List.length_pos_iff.mpr hne
    have hlt5 : b.length < 5 := by simpa [exT_length] using hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hall : ([1, 2, 3, 4] : List ℕ).all (fun k => !(exT.drop (exT.length - k) == exT.take k)) = true := by
    decide
  have h1 := List.all_eq_true.mp hall b.length hb
  rw [htake, hdrop] at h1
  simp at h1

/-- If `v ≠ []` contains no occurrence of `exT` in `v^∞` (i.e., `∀ i : Fin v.length, streamBlock v hv i.val 5 ≠ exT`),
then `HasBoundaryCycle (exDict : Set (List Bool)) v hv`. -/
theorem exDict_boundaryCycle_of_no_exT (v : List Bool) (hv : v ≠ [])
    (hno : ∀ i : Fin v.length, streamBlock v hv i.val 5 ≠ exT) :
    HasBoundaryCycle (exDict : Set (List Bool)) v hv := by
  have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
  have hmem_words : ∀ u : List Bool, u ∈ CodeDegree.Periodic.words u.length := by
    intro u
    induction u with
    | nil => decide
    | cons b rest ih => cases b <;> simp [CodeDegree.Periodic.words, List.mem_map, ih]
  have hall : ((CodeDegree.Periodic.words 5).filter (· != exT)).all
      (fun w => decide (w.take 4 ∈ CodeDegree.Periodic.dictionary ∨
        w ∈ CodeDegree.Periodic.dictionary)) = true := by
    decide
  have hedge : ∀ i : Fin v.length,
      ∃ j : Fin v.length, BoundaryEdge (exDict : Set (List Bool)) v hv i j := by
    intro i
    let w := streamBlock v hv i.val 5
    have hw_len : w.length = 5 := length_streamBlock v hv i.val 5
    have hw5 : w ∈ CodeDegree.Periodic.words 5 := hw_len ▸ hmem_words w
    have hw_filt : w ∈ (CodeDegree.Periodic.words 5).filter (· != exT) :=
      List.mem_filter.mpr ⟨hw5, bne_iff_ne.mpr (hno i)⟩
    have hdisj : w.take 4 ∈ CodeDegree.Periodic.dictionary ∨ w ∈ CodeDegree.Periodic.dictionary :=
      of_decide_eq_true (List.all_eq_true.mp hall w hw_filt)
    rcases hdisj with h4 | h5
    · refine ⟨⟨(i.val + (w.take 4).length) % v.length, Nat.mod_lt _ hv_pos⟩,
        w.take 4, Finset.mem_coe.mpr (mem_exDict_iff.mpr h4), ?_, rfl⟩
      have hxlen : (w.take 4).length = 4 := by simp [hw_len]
      rw [hxlen]
      have hsplit : w = streamBlock v hv i.val 4 ++ streamBlock v hv (i.val + 4) 1 :=
        streamBlock_add v hv i.val 4 1
      change (streamBlock v hv i.val 4) = w.take 4
      rw [hsplit, List.take_left' (by simp)]
    · refine ⟨⟨(i.val + w.length) % v.length, Nat.mod_lt _ hv_pos⟩,
        w, Finset.mem_coe.mpr (mem_exDict_iff.mpr h5), ?_, rfl⟩
      rw [hw_len]
  let next : Fin v.length → Fin v.length := fun i => Classical.choose (hedge i)
  have hnext : ∀ i : Fin v.length, BoundaryEdge (exDict : Set (List Bool)) v hv i (next i) :=
    fun i => Classical.choose_spec (hedge i)
  let walk : ℕ → Fin v.length := fun k => Nat.iterate next k ⟨0, hv_pos⟩
  have hwalk_seg : ∀ (p d : ℕ),
      BoundaryWalk (exDict : Set (List Bool)) v hv (walk p) (walk (p + d)) d := by
    intro p d
    induction d generalizing p with
    | zero => exact BoundaryWalk.refl _
    | succ d ih =>
      have hstep : walk (p + 1) = next (walk p) := by
        simp [walk, Function.iterate_succ_apply']
      have h1 : BoundaryEdge (exDict : Set (List Bool)) v hv (walk p) (walk (p + 1)) := by
        rw [hstep]
        exact hnext (walk p)
      have h2 := ih (p + 1)
      have hidx : p + 1 + d = p + (d + 1) := by omega
      rw [hidx] at h2
      exact BoundaryWalk.step h1 h2
  let f : Fin (v.length + 1) → Fin v.length := fun k => walk k.val
  have hcard : Fintype.card (Fin v.length) < Fintype.card (Fin (v.length + 1)) := by
    simp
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

/-- **Corollary 4** (Section 3, p. 3):
The shortest period length of any periodic stream with an uncompletable factor for `exDict` is `11`:
1. Every nonempty period `v` of length `< 11` has `wordPower v m ∈ Fact (WordMonoid exDict)` for all `m ≥ 1`
   (and hence every factor `streamBlock v hv i len` of `v^∞` lies in `Fact (WordMonoid exDict)`).
2. `v₁₁ := exT ++ exSep6` has length `11` and `wordPower v₁₁ 5 ∉ Fact (WordMonoid exDict)`. -/
theorem corollary_4_shortest_excluded_period :
    (∀ v : List Bool, ∀ _ : v ≠ [], v.length < 11 →
      ∀ m : ℕ, 1 ≤ m → wordPower v m ∈ Fact (WordMonoid (exDict : Set (List Bool)))) ∧
    (∀ v : List Bool, ∀ hv : v ≠ [], v.length < 11 →
      ∀ i len : ℕ, streamBlock v hv i len ∈ Fact (WordMonoid (exDict : Set (List Bool)))) ∧
    ((exT ++ exSep6).length = 11 ∧
      wordPower (exT ++ exSep6) 5 ∉ Fact (WordMonoid (exDict : Set (List Bool)))) := by
  have hpart1 : ∀ v : List Bool, ∀ hv : v ≠ [], v.length < 11 →
      ∀ m : ℕ, 1 ≤ m → wordPower v m ∈ Fact (WordMonoid (exDict : Set (List Bool))) := by
    intro v hv hv_lt m hm
    by_cases hex : ∃ i : Fin v.length, streamBlock v hv i.val 5 = exT
    · obtain ⟨i, hi⟩ := hex
      have hv5 : 5 ≤ v.length := by
        by_contra hlt
        have hv_lt5 : v.length < 5 := Nat.lt_of_not_le hlt
        have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
        let k := v.length
        let b := exT.take (5 - k)
        have hb_ne : b ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [b, List.length_take, exT_length, List.length_nil] at this
          omega
        have hb_lt : b.length < exT.length := by
          simp only [b, List.length_take, exT_length]
          omega
        have hb_pref : b <+: exT := List.take_prefix (5 - k) exT
        have hdrop_eq : exT.drop k = b := by
          apply List.ext_getElem
          · simp [b, exT_length]
          · intro j hj1 hj2
            simp only [List.getElem_drop, List.getElem_take, b]
            simp only [← hi, streamBlock, List.getElem_ofFn]
            have hadd : i.val + (k + j) = (i.val + j) + v.length := by
              dsimp [k]; omega
            rw [hadd, streamLetter_add_length]
        have hb_suf : b <:+ exT := hdrop_eq ▸ List.drop_suffix k exT
        exact exT_unbordered b hb_ne hb_lt ⟨hb_pref, hb_suf⟩
      let v' := streamBlock v hv i.val v.length
      let s := streamBlock v hv (i.val + 5) (v.length - 5)
      have hv'_eq : v' = exT ++ s := by
        dsimp [v', s]
        have hblk := streamBlock_add v hv i.val 5 (v.length - 5)
        rw [show 5 + (v.length - 5) = v.length from by omega, hi] at hblk
        exact hblk
      have hs_len : s.length ≤ 5 := by
        simp only [s, length_streamBlock]
        omega
      have hpow_fact : wordPower v' (m + 1) ∈ Fact (WordMonoid (exDict : Set (List Bool))) := by
        rw [hv'_eq]
        exact ex_all_powers_factor s hs_len (m + 1)
      have hpow_stream : streamBlock v hv i.val ((m + 1) * v.length) = wordPower v' (m + 1) := by
        clear hpow_fact hs_len hv'_eq s hv5 hi hv_lt hm
        generalize m + 1 = r
        induction r with
        | zero => simp [streamBlock_zero]
        | succ n ih =>
          rw [Nat.succ_mul, streamBlock_add, ih, wordPower_succ_right,
            streamBlock_add_mul_length]
      have hinfix : wordPower v m <:+: wordPower v' (m + 1) := by
        rw [← hpow_stream]
        exact wordPower_infix_streamBlock hv (le_refl _)
      exact mem_fact_of_infix hinfix hpow_fact
    · push Not at hex
      have hcyc := exDict_boundaryCycle_of_no_exT v hv hex
      exact (lemma_2_boundary_cycle_iff exDict exDict_nonempty
        (fun x hx => exDict_isPrefixCode.1 x (Finset.mem_coe.mpr hx)) v hv).mp hcyc m hm
  refine ⟨hpart1, ?_, ⟨by simp [exT_length, exSep6_length], ex_sep6_pow5_not_mem_fact⟩⟩
  intro v hv hv_lt i len
  have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
  let n := i + len + 1
  have hle : i + len ≤ n * v.length := by
    have h1 : i + len ≤ n := by omega
    have h2 : n ≤ n * v.length := Nat.le_mul_of_pos_right n hv_pos
    omega
  have hblk : wordPower v n =
      streamBlock v hv 0 i ++ streamBlock v hv i len ++
        streamBlock v hv (i + len) (n * v.length - (i + len)) := by
    rw [← streamBlock_wordPower v hv n]
    have hdecomp : n * v.length = (i + len) + (n * v.length - (i + len)) := by omega
    conv_lhs => rw [hdecomp, streamBlock_add, streamBlock_add]; simp only [Nat.zero_add]
  have hinfix : streamBlock v hv i len <:+: wordPower v n :=
    ⟨streamBlock v hv 0 i, streamBlock v hv (i + len) (n * v.length - (i + len)), hblk.symm⟩
  exact mem_fact_of_infix hinfix (hpart1 v hv hv_lt n (by omega))

end Corollary4

section AppendixAShortestMissingFactor

/-- Canonical ordered list of the 25 proper-prefix states of `exDict`. -/
private def exPrefStates : List (List Bool) := [
  [], [false], [false, false], [false, false, false], [false, false, false, false],
  [false, false, false, true], [false, false, true], [false, false, true, false],
  [false, false, true, true], [false, true], [false, true, false], [false, true, true],
  [true], [true, false], [true, false, false], [true, false, false, false],
  [true, false, false, true], [true, false, true], [true, true], [true, true, false],
  [true, true, false, false], [true, true, false, true], [true, true, true],
  [true, true, true, false], [true, true, true, true]
]

private def step0Masks : List Nat :=
  [2, 4, 8, 16, 1, 1, 128, 1, 1, 1024, 1, 1, 8192, 16384, 32768, 1, 1, 1, 524288, 1048576, 1, 1, 8388608, 1, 1]

private def step1Masks : List Nat :=
  [4096, 512, 64, 32, 1, 1, 256, 0, 1, 2048, 1, 1, 262144, 131072, 65536, 1, 1, 1, 4194304, 2097152, 1, 1, 16777216, 1, 1]

private def applyBitStep (stepMasks : List Nat) (mask : Nat) : Nat :=
  (List.range 25).foldl (fun acc i =>
    if mask.testBit i then acc ||| (stepMasks[i]?.getD 0) else acc) 0

private def runBitMask (mask : Nat) : List Bool → Nat
  | [] => mask
  | false :: rest => runBitMask (applyBitStep step0Masks mask) rest
  | true :: rest => runBitMask (applyBitStep step1Masks mask) rest

private def allStatesMask : Nat := 33554431 -- 2^25 - 1

/-- Certified BFS table of all 254 reachable nonempty subsets of `exPrefStates` at depth `≤ 19`.
Each tuple `(mask, depth, idx0, idx1)` stores a 25-bit mask `mask > 0`, its minimum BFS depth
`depth ≤ 19`, and for `depth < 19` the indices `idx0, idx1` in `bfsCertTable` of its
`false`- and `true`-successors. -/
private def bfsCertTable : List (Nat × Nat × Nat × Nat) := [
  (33554431, 0, 1, 2),
  (10019999, 1, 3, 4),
  (23534433, 1, 5, 6),
  (1097759, 2, 7, 8),
  (2298465, 2, 9, 10),
  (8922243, 2, 11, 12),
  (21240065, 2, 13, 14),
  (32799, 3, 15, 16),
  (70241, 3, 9, 10),
  (9347, 3, 17, 18),
  (268545, 3, 19, 20),
  (1064967, 3, 21, 22),
  (2232833, 3, 23, 24),
  (8921091, 3, 11, 12),
  (21237761, 3, 13, 14),
  (31, 4, 15, 16),
  (4705, 4, 9, 10),
  (16391, 4, 25, 26),
  (135681, 4, 23, 24),
  (532483, 4, 27, 28),
  (4460545, 4, 29, 30),
  (32783, 4, 15, 16),
  (70209, 4, 9, 10),
  (9219, 4, 17, 18),
  (268289, 4, 19, 20),
  (32782, 5, 31, 32),
  (70208, 5, 33, 34),
  (1064966, 5, 35, 36),
  (2232832, 5, 37, 38),
  (8921090, 5, 39, 40),
  (21237760, 5, 41, 42),
  (29, 6, 43, 44),
  (609, 6, 45, 46),
  (9345, 6, 47, 48),
  (264449, 6, 49, 50),
  (32781, 6, 43, 44),
  (66113, 6, 45, 46),
  (9217, 6, 47, 48),
  (264193, 6, 49, 50),
  (1064965, 6, 51, 52),
  (2228737, 6, 53, 54),
  (8921089, 6, 55, 56),
  (21233665, 6, 57, 58),
  (27, 7, 59, 60),
  (4193, 7, 61, 62),
  (1155, 7, 63, 64),
  (6401, 7, 65, 66),
  (16387, 7, 67, 68),
  (135169, 7, 65, 66),
  (524291, 7, 69, 70),
  (4198401, 7, 71, 72),
  (32779, 7, 59, 60),
  (69697, 7, 61, 62),
  (1027, 7, 63, 64),
  (6145, 7, 65, 66),
  (1064963, 7, 73, 74),
  (2232321, 7, 65, 66),
  (8912899, 7, 75, 76),
  (20975617, 7, 77, 78),
  (23, 8, 79, 80),
  (4641, 8, 23, 24),
  (8323, 8, 17, 81),
  (266497, 8, 19, 20),
  (7, 8, 82, 83),
  (4609, 8, 84, 85),
  (8195, 8, 86, 81),
  (266241, 8, 87, 88),
  (32774, 8, 89, 90),
  (70144, 8, 37, 38),
  (1048582, 8, 89, 90),
  (2101760, 8, 37, 38),
  (8396802, 8, 91, 92),
  (17043456, 8, 93, 94),
  (32775, 8, 79, 80),
  (70145, 8, 23, 24),
  (1048583, 8, 79, 80),
  (2101761, 8, 23, 24),
  (8396803, 8, 17, 18),
  (17043457, 8, 19, 20),
  (15, 9, 95, 96),
  (4673, 9, 97, 98),
  (135680, 9, 37, 38),
  (14, 9, 99, 100),
  (4672, 9, 101, 102),
  (9218, 9, 91, 92),
  (268288, 9, 93, 94),
  (16390, 9, 103, 104),
  (532482, 9, 105, 106),
  (4460544, 9, 107, 108),
  (13, 9, 109, 110),
  (577, 9, 111, 112),
  (16389, 9, 113, 114),
  (131585, 9, 53, 54),
  (532481, 9, 115, 116),
  (4456449, 9, 117, 118),
  (30, 10, 31, 32),
  (4704, 10, 33, 34),
  (9346, 10, 91, 92),
  (268544, 10, 93, 94),
  (28, 10, 119, 120),
  (608, 10, 121, 122),
  (9344, 10, 123, 124),
  (264448, 10, 125, 126),
  (32780, 10, 119, 120),
  (66112, 10, 121, 122),
  (1064964, 10, 127, 128),
  (2228736, 10, 129, 130),
  (8921088, 10, 131, 132),
  (21233664, 10, 133, 134),
  (26, 10, 135, 136),
  (4192, 10, 137, 138),
  (1154, 10, 139, 140),
  (6400, 10, 141, 142),
  (32778, 10, 135, 136),
  (69696, 10, 137, 138),
  (1064962, 10, 143, 144),
  (2232320, 10, 141, 142),
  (8912898, 10, 145, 146),
  (20975616, 10, 147, 148),
  (25, 11, 149, 150),
  (97, 11, 151, 152),
  (1153, 11, 153, 154),
  (2305, 11, 153, 154),
  (16385, 11, 155, 156),
  (131073, 11, 153, 154),
  (524289, 11, 157, 158),
  (4194305, 11, 159, 160),
  (32777, 11, 149, 150),
  (65601, 11, 151, 152),
  (1025, 11, 153, 154),
  (2049, 11, 153, 154),
  (1064961, 11, 161, 162),
  (2228225, 11, 153, 154),
  (8912897, 11, 163, 164),
  (20971521, 11, 165, 166),
  (21, 11, 167, 168),
  (545, 11, 53, 54),
  (8321, 11, 47, 169),
  (262401, 11, 49, 50),
  (5, 11, 170, 171),
  (513, 11, 172, 173),
  (8193, 11, 174, 169),
  (262145, 11, 175, 176),
  (32773, 11, 167, 168),
  (66049, 11, 53, 54),
  (1048581, 11, 167, 168),
  (2097665, 11, 53, 54),
  (8396801, 11, 47, 48),
  (17039361, 11, 49, 50),
  (19, 12, 63, 64),
  (4129, 12, 65, 66),
  (131, 12, 63, 177),
  (4353, 12, 65, 66),
  (3, 12, 178, 177),
  (4097, 12, 179, 180),
  (32770, 12, 139, 140),
  (69632, 12, 141, 142),
  (1048578, 12, 139, 140),
  (2101248, 12, 141, 142),
  (8388610, 12, 139, 140),
  (16781312, 12, 141, 142),
  (32771, 12, 63, 64),
  (69633, 12, 65, 66),
  (1048579, 12, 63, 64),
  (2101249, 12, 65, 66),
  (8388611, 12, 63, 64),
  (16781313, 12, 65, 66),
  (11, 12, 181, 182),
  (4161, 12, 183, 184),
  (135168, 12, 141, 142),
  (10, 12, 185, 186),
  (4160, 12, 187, 188),
  (1026, 12, 139, 140),
  (6144, 12, 141, 142),
  (16386, 12, 189, 190),
  (524290, 12, 191, 192),
  (4198400, 12, 193, 194),
  (4608, 13, 195, 196),
  (6, 13, 197, 198),
  (8194, 13, 199, 200),
  (266240, 13, 201, 202),
  (22, 13, 89, 90),
  (4640, 13, 37, 38),
  (8322, 13, 91, 200),
  (266496, 13, 93, 94),
  (20, 13, 203, 204),
  (544, 13, 129, 130),
  (8320, 13, 123, 205),
  (262400, 13, 125, 126),
  (32772, 13, 203, 204),
  (66048, 13, 129, 130),
  (1048580, 13, 203, 204),
  (2097664, 13, 129, 130),
  (8396800, 13, 123, 124),
  (17039360, 13, 125, 126),
  (9216, 14, 123, 124),
  (264192, 14, 125, 126),
  (12, 14, 206, 207),
  (576, 14, 208, 209),
  (16388, 14, 210, 211),
  (131584, 14, 129, 130),
  (532480, 14, 212, 213),
  (4456448, 14, 214, 215),
  (9, 14, 216, 217),
  (65, 14, 218, 219),
  (131072, 14, 220, 220),
  (24, 15, 221, 222),
  (96, 15, 223, 224),
  (1152, 15, 220, 220),
  (2304, 15, 220, 220),
  (32776, 15, 221, 222),
  (65600, 15, 223, 224),
  (1064960, 15, 225, 226),
  (2228224, 15, 220, 220),
  (8912896, 15, 227, 228),
  (20971520, 15, 229, 230),
  (18, 15, 139, 140),
  (4128, 15, 141, 142),
  (130, 15, 139, 231),
  (4352, 15, 141, 142),
  (1, 15, 232, 233),
  (17, 16, 153, 154),
  (33, 16, 153, 154),
  (129, 16, 153, 233),
  (257, 16, 153, 154),
  (32769, 16, 153, 154),
  (65537, 16, 153, 154),
  (1048577, 16, 153, 154),
  (2097153, 16, 153, 154),
  (8388609, 16, 153, 154),
  (16777217, 16, 153, 154),
  (512, 16, 234, 235),
  (2, 16, 236, 231),
  (4096, 16, 237, 238),
  (1024, 17, 220, 220),
  (2048, 17, 220, 220),
  (4, 17, 239, 240),
  (8192, 17, 241, 205),
  (262144, 17, 242, 243),
  (8, 18, 244, 245),
  (64, 18, 246, 247),
  (16384, 18, 248, 249),
  (524288, 18, 250, 251),
  (4194304, 18, 252, 253),
  (16, 19, 0, 0),
  (32, 19, 0, 0),
  (128, 19, 0, 0),
  (256, 19, 0, 0),
  (32768, 19, 0, 0),
  (65536, 19, 0, 0),
  (1048576, 19, 0, 0),
  (2097152, 19, 0, 0),
  (8388608, 19, 0, 0),
  (16777216, 19, 0, 0)
]

private def checkBfsEntry (entry : Nat × Nat × Nat × Nat) : Bool :=
  let (m, d, i0, i1) := entry
  decide (0 < m ∧ d ≤ 19) &&
    if d < 19 then
      match bfsCertTable[i0]?, bfsCertTable[i1]? with
      | some (m0, d0, _, _), some (m1, d1, _, _) =>
        decide (m0 = applyBitStep step0Masks m ∧ d0 ≤ d + 1 ∧
                m1 = applyBitStep step1Masks m ∧ d1 ≤ d + 1)
      | _, _ => false
    else true

private theorem bfsCertTable_head : bfsCertTable[0]? = some (allStatesMask, 0, 1, 2) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bfsCertTable_valid : bfsCertTable.all checkBfsEntry = true := by
  decide

private def exPrefList : List (List Bool) :=
  CodeDegree.Periodic.dictionary.flatMap fun x =>
    (List.range x.length).map fun i => x.take i

private def checkStepMask (a : Bool) (masks : List Nat) (i : Fin 25) : Bool :=
  match readerStep exDict (exPrefStates[i.val]) a with
  | none => masks[i.val]! == 0
  | some q' => (List.finRange 25).any fun j =>
      exPrefStates[j.val] == q' && masks[i.val]! == 2 ^ j.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exPrefList_sub :
    exPrefList.all (fun q => exPrefStates.contains q) = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exPrefStates_sub :
    exPrefStates.all (fun q => exPrefList.contains q) = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exStepMasks_ok :
    (List.finRange 25).all (fun i =>
      checkStepMask false step0Masks i && checkStepMask true step1Masks i) = true := by
  decide

private theorem exPrefStates_valid :
    exPrefStates.length = 25 ∧
    (∀ q, q ∈ ProperPrefixes exDict ↔ q ∈ exPrefStates) ∧
    (∀ i : Fin 25,
      (match readerStep exDict (exPrefStates[i.val]) false with
        | none => step0Masks[i.val]! = 0
        | some q' => ∃ j : Fin 25, exPrefStates[j.val] = q' ∧ step0Masks[i.val]! = 2 ^ j.val) ∧
      (match readerStep exDict (exPrefStates[i.val]) true with
        | none => step1Masks[i.val]! = 0
        | some q' => ∃ j : Fin 25, exPrefStates[j.val] = q' ∧ step1Masks[i.val]! = 2 ^ j.val)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro q
    have hmem_list : q ∈ ProperPrefixes exDict ↔ q ∈ exPrefList := by
      simp only [ProperPrefixes, exPrefList, Finset.mem_biUnion, Finset.mem_image,
        List.mem_toFinset, List.mem_range, List.mem_flatMap, List.mem_map, mem_exDict_iff]
    rw [hmem_list]
    constructor
    · intro hq
      simpa using List.all_eq_true.mp exPrefList_sub q hq
    · intro hq
      simpa using List.all_eq_true.mp exPrefStates_sub q hq
  · intro i
    have hi := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp exStepMasks_ok i (List.mem_finRange i))
    constructor
    · have h0 := hi.1
      dsimp [checkStepMask] at h0
      cases hstep : readerStep exDict (exPrefStates[i.val]) false with
      | none =>
        rw [hstep] at h0
        simpa using h0
      | some q' =>
        rw [hstep] at h0
        simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, beq_iff_eq,
          true_and] at h0
        exact h0
    · have h1 := hi.2
      dsimp [checkStepMask] at h1
      cases hstep : readerStep exDict (exPrefStates[i.val]) true with
      | none =>
        rw [hstep] at h1
        simpa using h1
      | some q' =>
        rw [hstep] at h1
        simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, beq_iff_eq,
          true_and] at h1
        exact h1

private theorem w20_not_readerRun :
    exPrefStates.all (fun q => (readerRun exDict q w20).isNone) = true := by
  decide

private theorem allStatesMask_testBit_lt (k : ℕ) (hk : allStatesMask.testBit k = true) :
    k < 25 := by
  by_contra hge
  have hk25 : 25 ≤ k := Nat.le_of_not_lt hge
  have hlt : allStatesMask < 2 ^ k := by
    have h1 : allStatesMask < 2 ^ 25 := by decide
    have h2 : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk25
    omega
  rw [Nat.testBit_lt_two_pow hlt] at hk
  simp at hk

private theorem foldl_applyBitStep_testBit (stepMasks : List Nat) (mask : Nat)
    (L : List Nat) (acc k : Nat) :
    (L.foldl (fun a i => if mask.testBit i then a ||| stepMasks[i]?.getD 0 else a) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ i ∈ L, mask.testBit i = true ∧ (stepMasks[i]?.getD 0).testBit k = true := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hmx : mask.testBit x = true
    · simp only [hmx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro (h | ⟨i, hi, hmi, hsi⟩)
        · rcases h with ha | hs
          · exact Or.inl ha
          · exact Or.inr ⟨x, Or.inl rfl, hmx, hs⟩
        · exact Or.inr ⟨i, Or.inr hi, hmi, hsi⟩
      · rintro (ha | ⟨i, rfl | hi, hmi, hsi⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hsi)
        · exact Or.inr ⟨i, hi, hmi, hsi⟩
    · have hmxf : mask.testBit x = false := Bool.eq_false_iff.mpr hmx
      simp only [hmxf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (ha | ⟨i, hi, hmi, hsi⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨i, Or.inr hi, hmi, hsi⟩
      · rintro (ha | ⟨i, rfl | hi, hmi, hsi⟩)
        · exact Or.inl ha
        · exact absurd hmi hmx
        · exact Or.inr ⟨i, hi, hmi, hsi⟩

private theorem applyBitStep_spec (a : Bool) (mask k : Nat)
    (hk : (applyBitStep (if a then step1Masks else step0Masks) mask).testBit k = true) :
    ∃ (i j : Fin 25),
      j.val = k ∧ mask.testBit i.val = true ∧
      readerStep exDict (exPrefStates[i.val]) a = some (exPrefStates[j.val]) := by
  dsimp [applyBitStep] at hk
  rw [foldl_applyBitStep_testBit] at hk
  rcases hk with h0 | ⟨i, hi_range, hmi, hsi⟩
  · simp at h0
  · have hi25 : i < 25 := List.mem_range.mp hi_range
    let i' : Fin 25 := ⟨i, hi25⟩
    have hvalid := exPrefStates_valid.2.2 i'
    cases a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsi
      have h0 := hvalid.1
      have hget : step0Masks[i]?.getD 0 = step0Masks[i'.val]! := by
        have hlen : step0Masks.length = 25 := by decide
        simp [i', getElem!_def, List.getElem?_eq_getElem (by omega : i < step0Masks.length)]
      rw [hget] at hsi
      split at h0
      · rename_i hstep
        simp [h0] at hsi
      · rename_i q' hstep
        rcases h0 with ⟨j, hj_eq, hj_mask⟩
        rw [hj_mask, Nat.testBit_two_pow] at hsi
        have hkj : j.val = k := by simpa using hsi
        exact ⟨i', j, hkj, hmi, by simpa [hj_eq] using hstep⟩
    | true =>
      simp only [↓reduceIte] at hsi
      have h1 := hvalid.2
      have hget : step1Masks[i]?.getD 0 = step1Masks[i'.val]! := by
        have hlen : step1Masks.length = 25 := by decide
        simp [i', getElem!_def, List.getElem?_eq_getElem (by omega : i < step1Masks.length)]
      rw [hget] at hsi
      split at h1
      · rename_i hstep
        simp [h1] at hsi
      · rename_i q' hstep
        rcases h1 with ⟨j, hj_eq, hj_mask⟩
        rw [hj_mask, Nat.testBit_two_pow] at hsi
        have hkj : j.val = k := by simpa using hsi
        exact ⟨i', j, hkj, hmi, by simpa [hj_eq] using hstep⟩

private theorem runBitMask_sound (w : List Bool) (mask : Nat)
    (hmask : ∀ k, mask.testBit k = true → k < 25)
    (k : Nat) (hk : (runBitMask mask w).testBit k = true) :
    ∃ (i j : Fin 25),
      j.val = k ∧ mask.testBit i.val = true ∧
      readerRun exDict (exPrefStates[i.val]) w = some (exPrefStates[j.val]) := by
  induction w generalizing mask with
  | nil =>
    have hk25 : k < 25 := hmask k hk
    exact ⟨⟨k, hk25⟩, ⟨k, hk25⟩, rfl, hk, rfl⟩
  | cons a rest ih =>
    have hstep_lt : ∀ m, (applyBitStep (if a then step1Masks else step0Masks) mask).testBit m = true → m < 25 := by
      intro m hm
      obtain ⟨_, j, rfl, _, _⟩ := applyBitStep_spec a mask m hm
      exact j.isLt
    have hk' : (runBitMask (applyBitStep (if a then step1Masks else step0Masks) mask) rest).testBit k = true := by
      cases a <;> simpa [runBitMask] using hk
    obtain ⟨i1, j, rfl, hm1, hrun1⟩ := ih (applyBitStep (if a then step1Masks else step0Masks) mask) hstep_lt hk'
    obtain ⟨i0, j0, hj0, hm0, hstep0⟩ := applyBitStep_spec a mask i1.val hm1
    have hj0_fin : j0 = i1 := Fin.ext hj0
    subst hj0_fin
    refine ⟨i0, j, rfl, hm0, ?_⟩
    simp only [readerRun, hstep0, Option.bind_some]
    exact hrun1

private theorem bfsCertTable_reach (w : List Bool) (idx m d i0 i1 : Nat)
    (hidx : bfsCertTable[idx]? = some (m, d, i0, i1)) (hlen : d + w.length ≤ 19) :
    ∃ (idx' m' d' i0' i1' : Nat),
      bfsCertTable[idx']? = some (m', d', i0', i1') ∧ m' = runBitMask m w ∧ d' ≤ d + w.length := by
  induction w generalizing idx m d i0 i1 with
  | nil =>
    exact ⟨idx, m, d, i0, i1, hidx, rfl, by omega⟩
  | cons a rest ih =>
    have hmem : (m, d, i0, i1) ∈ bfsCertTable := List.mem_of_getElem? hidx
    have hchk := List.all_eq_true.mp bfsCertTable_valid (m, d, i0, i1) hmem
    simp only [checkBfsEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_lt : d < 19 := by simp only [List.length_cons] at hlen; omega
    have hbranch := hchk.2
    simp only [hd_lt, ↓reduceIte] at hbranch
    cases h0 : bfsCertTable[i0]? with
    | none => rw [h0] at hbranch; simp at hbranch
    | some e0 =>
      cases h1 : bfsCertTable[i1]? with
      | none => rw [h0, h1] at hbranch; simp at hbranch
      | some e1 =>
        rcases e0 with ⟨m0, d0, i00, i01⟩
        rcases e1 with ⟨m1, d1, i10, i11⟩
        rw [h0, h1] at hbranch
        simp only [decide_eq_true_eq] at hbranch
        rcases hbranch with ⟨hm0, hd0, hm1, hd1⟩
        cases a with
        | false =>
          obtain ⟨idx', m', d', i0', i1', hres, hrun, hd'⟩ :=
            ih i0 m0 d0 i00 i01 h0 (by simp only [List.length_cons] at hlen; omega)
          refine ⟨idx', m', d', i0', i1', hres, ?_, ?_⟩
          · simpa [runBitMask, hm0] using hrun
          · simp only [List.length_cons]; omega
        | true =>
          obtain ⟨idx', m', d', i0', i1', hres, hrun, hd'⟩ :=
            ih i1 m1 d1 i10 i11 h1 (by simp only [List.length_cons] at hlen; omega)
          refine ⟨idx', m', d', i0', i1', hres, ?_, ?_⟩
          · simpa [runBitMask, hm1] using hrun
          · simp only [List.length_cons]; omega

/-- **Appendix A: Shortest Missing Factor = 20** (Section 5 & Appendix A, pp. 4–6):
1. `w20 := [false, true, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, true, false, true]` has length `20` and `w20 ∉ Fact (WordMonoid exDict)`.
2. Every binary word `w` with `w.length < 20` satisfies `w ∈ Fact (WordMonoid exDict)`. -/
theorem shortest_missing_factor_eq_20 :
    w20.length = 20 ∧
    w20 ∉ Fact (WordMonoid (exDict : Set (List Bool))) ∧
    ∀ w : List Bool, w.length < 20 → w ∈ Fact (WordMonoid (exDict : Set (List Bool))) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hfact
    rw [mem_fact_wordMonoid_iff_readerRun exDict_nonempty exDict_isPrefixCode] at hfact
    obtain ⟨q, hq_mem, hsome⟩ := hfact
    have hq_ex : q ∈ exPrefStates := (exPrefStates_valid.2.1 q).mp hq_mem
    have hnone : (readerRun exDict q w20).isNone = true :=
      List.all_eq_true.mp w20_not_readerRun q hq_ex
    cases hrun : readerRun exDict q w20 with
    | none => rw [hrun] at hsome; simp at hsome
    | some _ => rw [hrun] at hnone; simp at hnone
  · intro w hw
    obtain ⟨idx', m', d', i0', i1', hres, hm', _⟩ :=
      bfsCertTable_reach w 0 allStatesMask 0 1 2 bfsCertTable_head (by omega)
    have hmem : (m', d', i0', i1') ∈ bfsCertTable := List.mem_of_getElem? hres
    have hchk := List.all_eq_true.mp bfsCertTable_valid (m', d', i0', i1') hmem
    simp only [checkBfsEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hm'_pos : 0 < m' := hchk.1.1
    have hex_bit : ∃ j : ℕ, m'.testBit j = true := by
      by_contra hno
      push Not at hno
      have hm'_zero : m' = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        simpa using Bool.eq_false_iff.mpr (hno j)
      omega
    obtain ⟨j, hj⟩ := hex_bit
    rw [hm'] at hj
    obtain ⟨i, _, _, _, hrun⟩ := runBitMask_sound w allStatesMask allStatesMask_testBit_lt j hj
    rw [mem_fact_wordMonoid_iff_readerRun exDict_nonempty exDict_isPrefixCode]
    refine ⟨exPrefStates[i.val], (exPrefStates_valid.2.1 _).mpr ?_, ?_⟩
    · exact List.getElem_mem (by rw [exPrefStates_valid.1]; exact i.isLt)
    · simp [hrun]

end AppendixAShortestMissingFactor

end NeraudSelmiPeriodic
