import BoundedCodeFactors.Mass
import BoundedCodeFactors.WordMorphism
import Mathlib.Data.Finset.Card
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases

/-!
# Endpoint Counterexample (Sections 4–5 and Theorem 1)

This module formalizes Sections 4 and 5 (**Theorem 1: The unrestricted question**, pp. 1, 4–6)
of the manuscript:
- Eight-letter source alphabet `Src8 := b0 | b1 | c | d | e | f | a | g`, unmarked predicate
  `isUnmarkedLetter`, binary slice `Σ = {b0, b1}` (`Bool`), tag letters `c, d, e, f`, and mark `a`.
- Binary prefix dictionary `hDict : Src8 → List Bin` (`0, 10, 110, 1110, 11110, 111110, 1111110,
  1111111` where `Bin := Bool` with `false = 0`, `true = 1`), extended via `extendHom hDict`.
- Red/blue coloring on nonempty `Σ`-words (`isRed w := w.head? = w.getLast?`), finite red suffix
  cliques `IsRedSuffixClique`, finite blue prefix cliques `IsBluePrefixClique`, injective positive
  numbering `cliqueIndex`, tagged sets `taggedI, taggedJ`, truncated sets `taggedITrunc N`,
  `taggedJTrunc N`, source codes, and binary codes `endpointBinaryCode`, `truncBinaryCode N`.
- Core structural properties: `endpointBinaryCode_isCode`, `endpointBinaryCode_isThin`,
  `endpointBinaryCode_isMaximalCode`, `endpointBinaryCode_infinite`,
  `endpointBinaryCode_not_isRegular`, and regular truncation counterparts.
- Section 4 forced-boundary identity (`forced_boundary_cut_bounds`), Section 5 slice equation
  (`slice_equation`), clique test sum bounds (`left_test_sum_bound`, `right_test_sum_bound`),
  and averaging inequality `N + 1 ≤ (1 + 24 * D_Q) * (1 + 16 * D_P)`.
- **Theorem 1** (`theorem_1_endpoint_counterexample`) and the finite-`N` regular truncation
  tradeoff (`truncation_tradeoff`).

*Scope note*: Formal polynomial-time Turing-machine decidability (p. 1, p. 6) and Appendix A's
secondary unary-rotation counterexample are outside the scope of this module.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis
open BoundedCodeFactors.WordMorphism
open Computability

section SourceAndDictionary

/-- Binary alphabet `Bin = {0, 1}` represented as `Bool` (`false = 0`, `true = 1`). -/
abbrev Bin : Type := Bool

/-- The eight-letter source alphabet `A₀ = {b0, b1, c, d, e, f, a, g}` from Sections 4–5. -/
inductive Src8 : Type
  | b0 | b1 | c | d | e | f | a | g
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Src8 where
  elems := {.b0, .b1, .c, .d, .e, .f, .a, .g}
  complete x := by cases x <;> simp

/-- Seven-letter unmarked alphabet `B = {b0, b1, c, d, e, f, g}` (`Src8 \ {a}`). -/
def isUnmarkedLetter : Src8 → Bool
  | .a => false
  | _ => true

/-- `UnmarkedWords`: words in `B*` (containing no `a`). -/
def UnmarkedWords : Set (List Src8) :=
  {w | ∀ x ∈ w, isUnmarkedLetter x = true}

/-- Binary slice `Σ = {b0, b1}` embedded into `Src8`. -/
def sigmaToSrc8 : Bool → Src8
  | false => .b0
  | true => .b1

/-- Embed a binary `Σ`-word (`List Bool`) into `List Src8`. -/
def liftSigma (w : List Bool) : List Src8 :=
  w.map sigmaToSrc8

@[simp]
theorem liftSigma_nil : liftSigma [] = [] := rfl

@[simp]
theorem liftSigma_append (u v : List Bool) :
    liftSigma (u ++ v) = liftSigma u ++ liftSigma v :=
  List.map_append

theorem liftSigma_injective : Function.Injective liftSigma := by
  intro u v h
  apply List.map_injective_iff.mpr _ h
  intro x y hxy
  cases x <;> cases y <;> simp_all [sigmaToSrc8]

/-- Complete binary prefix dictionary `h(A₀)` from Section 5 (p. 5):
`0, 10, 110, 1110, 11110, 111110, 1111110, 1111111` (with `false = 0`, `true = 1`). -/
def hDict : Src8 → List Bin
  | .b0 => [false]
  | .b1 => [true, false]
  | .c  => [true, true, false]
  | .d  => [true, true, true, false]
  | .e  => [true, true, true, true, false]
  | .f  => [true, true, true, true, true, false]
  | .a  => [true, true, true, true, true, true, false]
  | .g  => [true, true, true, true, true, true, true]

/-- Extended binary encoding morphism `h : List Src8 → List Bin`. -/
def hMap : List Src8 → List Bin :=
  extendHom hDict

@[simp]
theorem hMap_nil : hMap [] = [] := rfl

theorem hMap_append (u v : List Src8) : hMap (u ++ v) = hMap u ++ hMap v :=
  extendHom_append hDict u v

theorem hDict_isPrefixCode : IsPrefixCode (Set.range hDict) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    cases x <;> simp [hDict]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨s, hs⟩
    cases x <;> cases y <;> simp [hDict] at hs ⊢

theorem hMap_injective : Function.Injective hMap := by
  intro u v huv
  have hcode : IsCode (Set.range hDict) := hDict_isPrefixCode.isCode
  have hmap_eq : u.map hDict = v.map hDict := by
    apply hcode.unique
    · intro x hx
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩
    · simpa [hMap, extendHom, List.flatMap_def] using huv
  exact List.map_injective_iff.mpr (fun x y hxy => by
    cases x <;> cases y <;> simp_all [hDict]) hmap_eq

theorem hDict_mass_eq_one : langMass (Set.range hDict) = 1 := by
  classical
  have hinj : Function.Injective hDict := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [hDict]
  let S : Finset (List Bin) := Finset.univ.image hDict
  rw [langMass]
  refine (tsum_eq_sum (s := S) fun w hw => ?_).trans ?_
  · split_ifs with h
    · exfalso
      rcases h with ⟨x, rfl⟩
      exact hw (Finset.mem_image_of_mem hDict (Finset.mem_univ x))
    · rfl
  have hmem : ∀ w ∈ S, w ∈ Set.range hDict := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have hsum1 : (∑ w ∈ S, if w ∈ Set.range hDict then wordMass w else 0) = ∑ w ∈ S, wordMass w :=
    Finset.sum_congr rfl fun w hw => by simp [hmem w hw]
  trans ∑ w ∈ S, wordMass w
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp [hmem w hw]
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  have hwm : ∀ x : Src8, wordMass (hDict x) = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (hDict x).length) := by
    intro x
    have hcard : (Fintype.card Bin : ENNReal) = ENNReal.ofReal (2 : ℝ) := by simp
    rw [wordMass, hcard, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
  simp_rw [hwm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
  have hreal : (∑ x : Src8, ((2 : ℝ)⁻¹) ^ (hDict x).length) = 1 := by
    change Finset.sum {.b0, .b1, .c, .d, .e, .f, .a, .g}
      (fun x : Src8 => ((2 : ℝ)⁻¹) ^ (hDict x).length) = 1
    simp [hDict]
    norm_num
  rw [hreal, ENNReal.ofReal_one]

end SourceAndDictionary

section CliquesAndTaggedCode

/-- Color of a nonempty `Σ`-word: red (`true`) when `head? = getLast?`, blue (`false`) otherwise. -/
def isRed (w : List Bool) : Bool :=
  w.head? == w.getLast?

/-- A finite nonempty set `S` of `Σ`-words is a red suffix clique if whenever two distinct
suffix-comparable members have `d ++ i = i'` (`i, i' ∈ S`, `d ≠ []`), `d` is red. -/
def IsRedSuffixClique (S : Finset (List Bool)) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∀ i' ∈ S, ∀ d : List Bool, d ≠ [] → d ++ i = i' → isRed d = true

/-- A finite nonempty set `T` of `Σ`-words is a blue prefix clique if whenever two distinct
prefix-comparable members have `j ++ d = j'` (`j, j' ∈ T`, `d ≠ []`), `d` is blue. -/
def IsBluePrefixClique (T : Finset (List Bool)) : Prop :=
  T.Nonempty ∧ ∀ j ∈ T, ∀ j' ∈ T, ∀ d : List Bool, d ≠ [] → j ++ d = j' → isRed d = false

/-- Exact shortlex bijection `List Bool → ℕ` (0 ↔ `[]`, 1 ↔ `[false]`, 2 ↔ `[true]`,
3 ↔ `[false, false]`, ...): prepend a leading `1` bit, evaluate in binary, and subtract `1`. -/
def shortlexEncode (w : List Bool) : ℕ :=
  w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 - 1

private def shortlexDecodeAux : ℕ → List Bool → List Bool
  | 0, acc => acc
  | 1, acc => acc
  | n + 2, acc => shortlexDecodeAux ((n + 2) / 2) (decide ((n + 2) % 2 = 1) :: acc)
termination_by n => n

/-- Exact inverse to `shortlexEncode`: binary digits of `k + 1` with the leading `1` dropped. -/
def shortlexDecode (k : ℕ) : List Bool :=
  shortlexDecodeAux (k + 1) []

private def shortlexFoldVal (acc : ℕ) (w : List Bool) : ℕ :=
  w.foldl (fun a b => 2 * a + if b then 1 else 0) acc

private theorem shortlexFoldVal_pos {a : ℕ} (ha : 0 < a) (w : List Bool) :
    0 < shortlexFoldVal a w := by
  induction w generalizing a with
  | nil => exact ha
  | cons b w ih =>
    simp only [shortlexFoldVal, List.foldl_cons]
    apply ih
    omega

private theorem shortlexFoldVal_append (a : ℕ) (u v : List Bool) :
    shortlexFoldVal a (u ++ v) = shortlexFoldVal (shortlexFoldVal a u) v := by
  simp [shortlexFoldVal, List.foldl_append]

private theorem shortlexFoldVal_shortlexDecodeAux (n : ℕ) (hn : 1 ≤ n) (acc : List Bool) :
    shortlexFoldVal 1 (shortlexDecodeAux n acc) = shortlexFoldVal n acc := by
  match n with
  | 0 => omega
  | 1 => rw [shortlexDecodeAux]
  | m + 2 =>
    rw [shortlexDecodeAux]
    have hdiv_ge : 1 ≤ (m + 2) / 2 := by omega
    have hdiv_lt : (m + 2) / 2 < m + 2 := Nat.div_lt_self (by omega) (by omega)
    rw [shortlexFoldVal_shortlexDecodeAux ((m + 2) / 2) hdiv_ge _]
    simp only [shortlexFoldVal, List.foldl_cons]
    congr 1
    by_cases hmod : (m + 2) % 2 = 1
    · have hdec : (if decide ((m + 2) % 2 = 1) then 1 else 0) = 1 := by
        rw [decide_eq_true hmod]; rfl
      rw [hdec]; omega
    · have hdec : (if decide ((m + 2) % 2 = 1) then 1 else 0) = 0 := by
        rw [decide_eq_false hmod]; rfl
      rw [hdec]; omega
termination_by n

private theorem shortlexDecodeAux_double (m : ℕ) (hm : 1 ≤ m) (b : Bool) (acc : List Bool) :
    shortlexDecodeAux (2 * m + if b then 1 else 0) acc = shortlexDecodeAux m (b :: acc) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m + (if b then 1 else 0) = k + 2 :=
    ⟨2 * m + (if b then 1 else 0) - 2, by cases b <;> omega⟩
  rw [hk, shortlexDecodeAux]
  have hdiv : (k + 2) / 2 = m := by
    rw [← hk]
    cases b
    · simp
    · simp; omega
  have hmod : decide ((k + 2) % 2 = 1) = b := by
    rw [← hk]
    cases b
    · simp
    · simp
  rw [hdiv, hmod]

private theorem shortlexDecodeAux_foldVal (a : ℕ) (ha : 1 ≤ a) (w acc : List Bool) :
    shortlexDecodeAux (shortlexFoldVal a w) acc = shortlexDecodeAux a (w ++ acc) := by
  induction w using List.reverseRecOn generalizing acc with
  | nil => simp [shortlexFoldVal]
  | append_singleton w b ih =>
    rw [shortlexFoldVal_append]
    have hpos : 1 ≤ shortlexFoldVal a w := shortlexFoldVal_pos ha w
    have hsnoc : shortlexFoldVal (shortlexFoldVal a w) [b] =
        2 * shortlexFoldVal a w + if b then 1 else 0 := rfl
    rw [hsnoc, shortlexDecodeAux_double _ hpos b acc, ih (b :: acc), List.append_assoc]
    rfl

theorem shortlexEncode_shortlexDecode (k : ℕ) : shortlexEncode (shortlexDecode k) = k := by
  have h := shortlexFoldVal_shortlexDecodeAux (k + 1) (Nat.succ_pos k) []
  change shortlexFoldVal 1 (shortlexDecodeAux (k + 1) []) - 1 = k
  rw [h]
  simp [shortlexFoldVal]

theorem shortlexDecode_shortlexEncode (w : List Bool) : shortlexDecode (shortlexEncode w) = w := by
  have hpos : 1 ≤ shortlexFoldVal 1 w := shortlexFoldVal_pos (by omega) w
  have hadd : shortlexEncode w + 1 = shortlexFoldVal 1 w := by
    change shortlexFoldVal 1 w - 1 + 1 = shortlexFoldVal 1 w
    omega
  rw [shortlexDecode, hadd, shortlexDecodeAux_foldVal 1 (by omega) w [], List.append_nil,
    shortlexDecodeAux]

theorem shortlexEncode_injective : Function.Injective shortlexEncode := by
  intro w₁ w₂ h
  have := congrArg shortlexDecode h
  rwa [shortlexDecode_shortlexEncode, shortlexDecode_shortlexEncode] at this

/-- Explicit injective positive numbering `m(S)` of finite sets of `Σ`-words:
`∑ x ∈ S, 2 ^ (shortlexEncode x) + 1` (the exact shortlex binary-mask encoding from p. 6). -/
def cliqueIndex (S : Finset (List Bool)) : ℕ :=
  (∑ x ∈ S, 2 ^ shortlexEncode x) + 1

theorem cliqueIndex_pos (S : Finset (List Bool)) : 0 < cliqueIndex S :=
  Nat.succ_pos _

theorem cliqueIndex_injective : Function.Injective cliqueIndex := by
  intro S₁ S₂ h
  have hsum : ∑ x ∈ S₁, 2 ^ shortlexEncode x = ∑ x ∈ S₂, 2 ^ shortlexEncode x :=
    Nat.succ.inj h
  have himg : S₁.image shortlexEncode = S₂.image shortlexEncode → S₁ = S₂ := by
    intro him
    ext x
    have hx := Finset.ext_iff.mp him (shortlexEncode x)
    simpa [shortlexEncode_injective.eq_iff] using hx
  apply himg
  set A₁ := S₁.image shortlexEncode
  set A₂ := S₂.image shortlexEncode
  have hA : ∑ k ∈ A₁, 2 ^ k = ∑ k ∈ A₂, 2 ^ k := by
    have h1 : ∑ k ∈ A₁, 2 ^ k = ∑ x ∈ S₁, 2 ^ shortlexEncode x :=
      Finset.sum_image (fun x _ y _ hxy => shortlexEncode_injective hxy)
    have h2 : ∑ k ∈ A₂, 2 ^ k = ∑ x ∈ S₂, 2 ^ shortlexEncode x :=
      Finset.sum_image (fun x _ y _ hxy => shortlexEncode_injective hxy)
    rw [h1, h2, hsum]
  by_contra hne
  have hdiff : (symmDiff A₁ A₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  let m := (symmDiff A₁ A₂).max' hdiff
  have hm_mem : m ∈ symmDiff A₁ A₂ := Finset.max'_mem _ hdiff
  have hm_ge : ∀ k ∈ symmDiff A₁ A₂, k ≤ m := fun k hk => Finset.le_max' _ k hk
  have hrange : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hlt_pow : ∀ B : Finset ℕ, (∀ k ∈ B, k < m) → ∑ k ∈ B, 2 ^ k < 2 ^ m := by
    intro B hB
    calc ∑ k ∈ B, 2 ^ k ≤ ∑ k ∈ Finset.range m, 2 ^ k :=
          Finset.sum_le_sum_of_subset (fun k hk => Finset.mem_range.mpr (hB k hk))
      _ < 2 ^ m := hrange m
  have hsplit : ∀ B₁ B₂ : Finset ℕ, m ∈ B₁ → m ∉ B₂ →
      (∀ k ∈ symmDiff B₁ B₂, k ≤ m) →
      ∑ k ∈ B₁, 2 ^ k = ∑ k ∈ B₂, 2 ^ k → False := by
    intro B₁ B₂ hm₁ hm₂ hle hsumB
    have hgt : ∀ k, m < k → (k ∈ B₁ ↔ k ∈ B₂) := by
      intro k hk
      by_contra hneq
      have hk_diff : k ∈ symmDiff B₁ B₂ := by
        rw [Finset.mem_symmDiff]
        tauto
      exact absurd (hle k hk_diff) (not_le_of_gt hk)
    have hfilter_gt : B₁.filter (m < ·) = B₂.filter (m < ·) := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hk1, hk2⟩ => ⟨(hgt k hk2).mp hk1, hk2⟩,
             fun ⟨hk1, hk2⟩ => ⟨(hgt k hk2).mpr hk1, hk2⟩⟩
    have hpart : ∀ B : Finset ℕ, ∑ k ∈ B, 2 ^ k =
        ∑ k ∈ B.filter (· < m), 2 ^ k + ∑ k ∈ B.filter (m ≤ ·), 2 ^ k := by
      intro B
      rw [← Finset.sum_filter_add_sum_filter_not B (· < m)]
      congr 1
      refine Finset.sum_congr (by ext k; simp [not_lt]) (fun _ _ => rfl)
    have hge1 : B₁.filter (m ≤ ·) = insert m (B₁.filter (m < ·)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hk, hmk⟩
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · left; rfl
        · right; exact ⟨hk, hlt⟩
      · rintro (rfl | ⟨hk, hlt⟩)
        · exact ⟨hm₁, le_rfl⟩
        · exact ⟨hk, le_of_lt hlt⟩
    have hge2 : B₂.filter (m ≤ ·) = B₂.filter (m < ·) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hmk⟩
        refine ⟨hk, lt_of_le_of_ne hmk ?_⟩
        rintro rfl
        exact hm₂ hk
      · rintro ⟨hk, hmk⟩
        exact ⟨hk, le_of_lt hmk⟩
    have hm_not_gt : m ∉ B₁.filter (m < ·) := by simp
    have h1 := hpart B₁
    have h2 := hpart B₂
    rw [hge1, Finset.sum_insert hm_not_gt, hfilter_gt] at h1
    rw [hge2] at h2
    have hlt2 : ∑ k ∈ B₂.filter (· < m), 2 ^ k < 2 ^ m :=
      hlt_pow _ (fun k hk => (Finset.mem_filter.mp hk).2)
    omega
  rw [Finset.mem_symmDiff] at hm_mem
  rcases hm_mem with ⟨hm₁, hm₂⟩ | ⟨hm₂, hm₁⟩
  · exact hsplit A₁ A₂ hm₁ hm₂ hm_ge hA
  · exact hsplit A₂ A₁ hm₂ hm₁ (fun k hk => hm_ge k (by rw [symmDiff_comm]; exact hk)) hA.symm

/-- Key ambiguity-prevention lemma (Section 5): if `S` is a red suffix clique, `T` is a blue
prefix clique, `i, i' ∈ S`, `j, j' ∈ T`, and `j ++ i = j' ++ i'`, then `j = j'` and `i = i'`. -/
theorem clique_product_unambiguous
    {S T : Finset (List Bool)} (hS : IsRedSuffixClique S) (hT : IsBluePrefixClique T)
    {i i' j j' : List Bool} (hi : i ∈ S) (hi' : i' ∈ S) (hj : j ∈ T) (hj' : j' ∈ T)
    (heq : j ++ i = j' ++ i') :
    j = j' ∧ i = i' := by
  rcases lt_trichotomy j.length j'.length with hlt | hlen | hgt
  · exfalso
    let d := (j'.drop j.length)
    have hjd : j ++ d = j' := by
      have htake : j = j'.take j.length := by
        have := congrArg (List.take j.length) heq
        simpa [List.take_left, List.take_append_of_le_length hlt.le] using this
      conv_rhs => rw [← List.take_append_drop j.length j', ← htake]
    have hdne : d ≠ [] := by
      intro hd0
      have hlen_eq : j.length = j'.length := by
        have := congrArg List.length hjd
        simp [hd0] at this
        exact this
      omega
    have hdi' : d ++ i' = i := by
      have h1 : j ++ i = j ++ (d ++ i') := by
        calc j ++ i = j' ++ i' := heq
          _ = (j ++ d) ++ i' := by rw [hjd]
          _ = j ++ (d ++ i') := List.append_assoc _ _ _
      exact (List.append_cancel_left h1).symm
    have hblue : isRed d = false := hT.2 j hj j' hj' d hdne hjd
    have hred : isRed d = true := hS.2 i' hi' i hi d hdne hdi'
    simp_all
  · have hj_eq : j = j' := (List.append_inj heq hlen).1
    have hi_eq : i = i' := (List.append_inj heq hlen).2
    exact ⟨hj_eq, hi_eq⟩
  · exfalso
    let d := j.drop j'.length
    have hjd : j' ++ d = j := by
      have htake : j' = j.take j'.length := by
        have := congrArg (List.take j'.length) heq.symm
        simpa [List.take_left, List.take_append_of_le_length hgt.le] using this
      conv_rhs => rw [← List.take_append_drop j'.length j, ← htake]
    have hdne : d ≠ [] := by
      intro hd0
      have hlen_eq : j'.length = j.length := by
        have := congrArg List.length hjd
        simp [hd0] at this
        exact this
      omega
    have hdi : d ++ i = i' := by
      have h1 : j' ++ i' = j' ++ (d ++ i) := by
        calc j' ++ i' = j ++ i := heq.symm
          _ = (j' ++ d) ++ i := by rw [hjd]
          _ = j' ++ (d ++ i) := List.append_assoc _ _ _
      exact (List.append_cancel_left h1).symm
    have hblue : isRed d = false := hT.2 j' hj' j hj d hdne hjd
    have hred : isRed d = true := hS.2 i hi i' hi' d hdne hdi
    simp_all

/-- Left tagged set `I = {[]} ∪ {liftSigma i ++ [d] ++ c^(cliqueIndex S) | i ∈ S, IsRedSuffixClique S}`. -/
def taggedI : Set (List Src8) :=
  {[]} ∪ {w | ∃ (S : Finset (List Bool)) (i : List Bool),
    IsRedSuffixClique S ∧ i ∈ S ∧
      w = liftSigma i ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c}

/-- Right tagged set `J = {[]} ∪ {e^(cliqueIndex T) ++ [f] ++ liftSigma j | j ∈ T, IsBluePrefixClique T}`. -/
def taggedJ : Set (List Src8) :=
  {[]} ∪ {w | ∃ (T : Finset (List Bool)) (j : List Bool),
    IsBluePrefixClique T ∧ j ∈ T ∧
      w = List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma j}

/-- Truncated left tagged set `I_N`: cliques `S` whose elements all have length `≤ N + 1`. -/
def taggedITrunc (N : ℕ) : Set (List Src8) :=
  {[]} ∪ {w | ∃ (S : Finset (List Bool)) (i : List Bool),
    IsRedSuffixClique S ∧ (∀ x ∈ S, x.length ≤ N + 1) ∧ i ∈ S ∧
      w = liftSigma i ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c}

/-- Truncated right tagged set `J_N`: cliques `T` whose elements all have length `≤ N + 1`. -/
def taggedJTrunc (N : ℕ) : Set (List Src8) :=
  {[]} ∪ {w | ∃ (T : Finset (List Bool)) (j : List Bool),
    IsBluePrefixClique T ∧ (∀ y ∈ T, y.length ≤ N + 1) ∧ j ∈ T ∧
      w = List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma j}

/-- `B* \ JI` for interior gaps between marks `a`. -/
def interiorGap (I J : Set (List Src8)) : Set (List Src8) :=
  UnmarkedWords \ langMul J I

/-- Source code `C = I a ((B* \ JI) a)* J`. -/
def taggedSourceCode (I J : Set (List Src8)) : Set (List Src8) :=
  langMul I (langMul {[Src8.a]}
    (langMul (WordMonoid (langMul (interiorGap I J) {[Src8.a]})) J))

/-- The Section 5 endpoint source code `C_ep`. -/
def endpointSourceCode : Set (List Src8) :=
  taggedSourceCode taggedI taggedJ

/-- The Section 5 binary counterexample code `W = h(C_ep)`. -/
def endpointBinaryCode : Set (List Bin) :=
  hMap '' endpointSourceCode

/-- Truncated finite-horizon regular source code `C_N` (`I_N, J_N`). -/
def truncSourceCode (N : ℕ) : Set (List Src8) :=
  taggedSourceCode (taggedITrunc N) (taggedJTrunc N)

/-- Truncated regular binary code `W_N = h(C_N)`. -/
def truncBinaryCode (N : ℕ) : Set (List Bin) :=
  hMap '' truncSourceCode N

end CliquesAndTaggedCode

section CodeProperties

theorem taggedI_subset_unmarked : taggedI ⊆ UnmarkedWords := by
  rintro w (rfl | ⟨S, i, _, _, rfl⟩)
  · intro x hx; simp at hx
  · intro x hx
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
    rcases hx with (hx | rfl) | ⟨_, rfl⟩
    · rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      cases b <;> rfl
    · rfl
    · rfl

theorem taggedJ_subset_unmarked : taggedJ ⊆ UnmarkedWords := by
  rintro w (rfl | ⟨T, j, _, _, rfl⟩)
  · intro x hx; simp at hx
  · intro x hx
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | hx
    · rfl
    · rfl
    · rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      cases b <;> rfl

theorem taggedITrunc_subset_taggedI (N : ℕ) : taggedITrunc N ⊆ taggedI := by
  rintro w (rfl | ⟨S, i, hS, _, hi, rfl⟩)
  · left; rfl
  · right; exact ⟨S, i, hS, hi, rfl⟩

theorem taggedJTrunc_subset_taggedJ (N : ℕ) : taggedJTrunc N ⊆ taggedJ := by
  rintro w (rfl | ⟨T, j, hT, _, hj, rfl⟩)
  · left; rfl
  · right; exact ⟨T, j, hT, hj, rfl⟩

theorem langMul_taggedJ_taggedI_unambiguous :
    ∀ u₁ ∈ taggedJ, ∀ v₁ ∈ taggedI, ∀ u₂ ∈ taggedJ, ∀ v₂ ∈ taggedI,
      u₁ ++ v₁ = u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  have hmem_lift : ∀ (w : List Bool) (x : Src8), x ∈ liftSigma w → x = .b0 ∨ x = .b1 := by
    intro w x hx
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    cases b <;> simp [sigmaToSrc8]
  have hnot_f_I : ∀ v ∈ taggedI, Src8.f ∉ v := by
    rintro v (rfl | ⟨S, i, _, _, rfl⟩) hf
    · simp at hf
    · simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hf
      rcases hf with (hf | hf) | ⟨_, hf⟩
      · rcases hmem_lift i .f hf with h | h <;> cases h
      · cases hf
      · cases hf
  have hnot_d_J : ∀ u ∈ taggedJ, Src8.d ∉ u := by
    rintro u (rfl | ⟨T, j, _, _, rfl⟩) hd
    · simp at hd
    · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
      rcases hd with (⟨_, hd⟩ | hd) | hd
      · cases hd
      · cases hd
      · rcases hmem_lift j .d hd with h | h <;> cases h
  have hnot_e_I : ∀ v ∈ taggedI, Src8.e ∉ v := by
    rintro v (rfl | ⟨S, i, _, _, rfl⟩) he
    · simp at he
    · simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at he
      rcases he with (he | he) | ⟨_, he⟩
      · rcases hmem_lift i .e he with h | h <;> cases h
      · cases he
      · cases he
  have hnot_c_J : ∀ u ∈ taggedJ, Src8.c ∉ u := by
    rintro u (rfl | ⟨T, j, _, _, rfl⟩) hc
    · simp at hc
    · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
      rcases hc with (⟨_, hc⟩ | hc) | hc
      · cases hc
      · cases hc
      · rcases hmem_lift j .c hc with h | h <;> cases h
  have hsplit_eq : ∀ {c₀ : Src8} {p₁ q₁ p₂ q₂ : List Src8},
      c₀ ∉ p₁ → c₀ ∉ q₁ → c₀ ∉ p₂ → c₀ ∉ q₂ →
      p₁ ++ [c₀] ++ q₁ = p₂ ++ [c₀] ++ q₂ → p₁ = p₂ ∧ q₁ = q₂ := by
    intro c₀ p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ heq
    have hlen : p₁.length = p₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : c₀ ∈ p₂ := by
          have hidx : (p₁ ++ ([c₀] ++ q₁))[p₁.length]? = (p₂ ++ ([c₀] ++ q₂))[p₁.length]? := by
            simpa [List.append_assoc] using congrArg (fun l => l[p₁.length]?) heq
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
              List.getElem?_append_left hlt] at hidx
          change some c₀ = p₂[p₁.length]? at hidx
          exact List.mem_of_getElem? hidx.symm
        exact hp₂ hmem
      · have hmem : c₀ ∈ p₁ := by
          have hidx : (p₁ ++ ([c₀] ++ q₁))[p₂.length]? = (p₂ ++ ([c₀] ++ q₂))[p₂.length]? := by
            simpa [List.append_assoc] using congrArg (fun l => l[p₂.length]?) heq
          rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _),
              Nat.sub_self] at hidx
          change p₁[p₂.length]? = some c₀ at hidx
          exact List.mem_of_getElem? hidx
        exact hp₁ hmem
    have h1 := List.append_inj (by simpa [List.append_assoc] using heq) hlen
    exact ⟨h1.1, List.cons.inj h1.2 |>.2⟩
  intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq
  rcases hu₁ with rfl | ⟨T₁, j₁, hT₁, hj₁, rfl⟩ <;> rcases hu₂ with rfl | ⟨T₂, j₂, hT₂, hj₂, rfl⟩
  · simp_all
  · exfalso
    have hf : Src8.f ∈ v₁ := by
      have : Src8.f ∈ ([] ++ v₁) := by
        rw [heq]
        simp
      simpa using this
    exact hnot_f_I v₁ hv₁ hf
  · exfalso
    have hf : Src8.f ∈ v₂ := by
      have : Src8.f ∈ ([] ++ v₂) := by
        rw [← heq]
        simp
      simpa using this
    exact hnot_f_I v₂ hv₂ hf
  · have h_e_f_split := hsplit_eq (c₀ := Src8.f)
      (p₁ := List.replicate (cliqueIndex T₁) Src8.e) (q₁ := liftSigma j₁ ++ v₁)
      (p₂ := List.replicate (cliqueIndex T₂) Src8.e) (q₂ := liftSigma j₂ ++ v₂)
      (fun hf => by rcases List.mem_replicate.mp hf with ⟨_, h⟩; cases h)
      (fun hf => by
        rcases List.mem_append.mp hf with hf | hf
        · rcases hmem_lift j₁ .f hf with h | h <;> cases h
        · exact hnot_f_I v₁ hv₁ hf)
      (fun hf => by rcases List.mem_replicate.mp hf with ⟨_, h⟩; cases h)
      (fun hf => by
        rcases List.mem_append.mp hf with hf | hf
        · rcases hmem_lift j₂ .f hf with h | h <;> cases h
        · exact hnot_f_I v₂ hv₂ hf)
      (by simpa [List.append_assoc] using heq)
    have hT_eq : T₁ = T₂ := by
      apply cliqueIndex_injective
      have := congrArg List.length h_e_f_split.1
      simpa [List.length_replicate] using this
    subst hT_eq
    have hrem := h_e_f_split.2
    rcases hv₁ with rfl | ⟨S₁, i₁, hS₁, hi₁, rfl⟩ <;> rcases hv₂ with rfl | ⟨S₂, i₂, hS₂, hi₂, rfl⟩
    · have hj_eq : j₁ = j₂ := liftSigma_injective (by simpa using hrem)
      subst hj_eq
      exact ⟨rfl, rfl⟩
    · exfalso
      have hd : Src8.d ∈ liftSigma j₁ := by
        have : Src8.d ∈ liftSigma j₁ ++ [] := by rw [hrem]; simp
        simpa using this
      rcases hmem_lift j₁ .d hd with h | h <;> cases h
    · exfalso
      have hd : Src8.d ∈ liftSigma j₂ := by
        have : Src8.d ∈ liftSigma j₂ ++ [] := by rw [← hrem]; simp
        simpa using this
      rcases hmem_lift j₂ .d hd with h | h <;> cases h
    · have h_d_split := hsplit_eq (c₀ := Src8.d)
        (p₁ := liftSigma j₁ ++ liftSigma i₁) (q₁ := List.replicate (cliqueIndex S₁) Src8.c)
        (p₂ := liftSigma j₂ ++ liftSigma i₂) (q₂ := List.replicate (cliqueIndex S₂) Src8.c)
        (fun hd => by
          rcases List.mem_append.mp hd with hd | hd <;>
          rcases hmem_lift _ .d hd with h | h <;> cases h)
        (fun hd => by rcases List.mem_replicate.mp hd with ⟨_, h⟩; cases h)
        (fun hd => by
          rcases List.mem_append.mp hd with hd | hd <;>
          rcases hmem_lift _ .d hd with h | h <;> cases h)
        (fun hd => by rcases List.mem_replicate.mp hd with ⟨_, h⟩; cases h)
        (by simpa [List.append_assoc] using hrem)
      have hS_eq : S₁ = S₂ := by
        apply cliqueIndex_injective
        have := congrArg List.length h_d_split.2
        simpa [List.length_replicate] using this
      subst hS_eq
      have hji : j₁ ++ i₁ = j₂ ++ i₂ := by
        apply liftSigma_injective
        simpa [liftSigma_append] using h_d_split.1
      obtain ⟨rfl, rfl⟩ := clique_product_unambiguous hS₁ hT₁ hi₁ hi₂ hj₁ hj₂ hji
      exact ⟨rfl, rfl⟩

private theorem unmarked_append_a_inj {u₁ v₁ u₂ v₂ : List Src8}
    (hu₁ : u₁ ∈ UnmarkedWords) (hu₂ : u₂ ∈ UnmarkedWords)
    (heq : u₁ ++ [Src8.a] ++ v₁ = u₂ ++ [Src8.a] ++ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hlen : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : Src8.a ∈ u₂ := by
        have hidx : (u₁ ++ ([Src8.a] ++ v₁))[u₁.length]? =
            (u₂ ++ ([Src8.a] ++ v₂))[u₁.length]? := by
          simpa [List.append_assoc] using congrArg (fun l => l[u₁.length]?) heq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_append_left hlt] at hidx
        change some Src8.a = u₂[u₁.length]? at hidx
        exact List.mem_of_getElem? hidx.symm
      exact absurd (hu₂ .a ha) (by decide)
    · have ha : Src8.a ∈ u₁ := by
        have hidx : (u₁ ++ ([Src8.a] ++ v₁))[u₂.length]? =
            (u₂ ++ ([Src8.a] ++ v₂))[u₂.length]? := by
          simpa [List.append_assoc] using congrArg (fun l => l[u₂.length]?) heq
        rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _),
            Nat.sub_self] at hidx
        change u₁[u₂.length]? = some Src8.a at hidx
        exact List.mem_of_getElem? hidx
      exact absurd (hu₁ .a ha) (by decide)
  have h1 := List.append_inj (by simpa [List.append_assoc] using heq) hlen
  exact ⟨h1.1, List.cons.inj h1.2 |>.2⟩

theorem taggedSourceCode_isCode {I J : Set (List Src8)}
    (hI : I ⊆ UnmarkedWords) (hJ : J ⊆ UnmarkedWords)
    (hJI : ∀ u₁ ∈ J, ∀ v₁ ∈ I, ∀ u₂ ∈ J, ∀ v₂ ∈ I,
      u₁ ++ v₁ = u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    IsCode (taggedSourceCode I J) := by
  refine ⟨?_, ?_⟩
  · rintro w ⟨i, _, _, ⟨_, rfl, _, ⟨m, _, j, _, rfl⟩, rfl⟩, rfl⟩ hnil
    have := congrArg (fun l => Src8.a ∈ l) hnil
    simp at this
  · have hsplit_head : ∀ {x : List Src8}, x ∈ taggedSourceCode I J →
        ∃ i m j, i ∈ I ∧ m ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) ∧ j ∈ J ∧
          x = i ++ [Src8.a] ++ m ++ j := by
      rintro x ⟨i, hi, _, ⟨_, rfl, _, ⟨m, hm, j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, m, j, hi, hm, hj, by simp [List.append_assoc]⟩
    have hunm_append : ∀ {u v : List Src8}, u ∈ UnmarkedWords → v ∈ UnmarkedWords →
        u ++ v ∈ UnmarkedWords := by
      intro u v hu hv c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hu c hc
      · exact hv c hc
    have hrem : ∀ (n : ℕ) (m₁ m₂ j₁ j₂ : List Src8) (xs₁ xs₂ : List (List Src8)),
        (m₁ ++ j₁ ++ xs₁.flatten).length ≤ n →
        m₁ ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) →
        m₂ ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) →
        j₁ ∈ J → j₂ ∈ J →
        (∀ x ∈ xs₁, x ∈ taggedSourceCode I J) →
        (∀ x ∈ xs₂, x ∈ taggedSourceCode I J) →
        m₁ ++ j₁ ++ xs₁.flatten = m₂ ++ j₂ ++ xs₂.flatten →
        m₁ = m₂ ∧ j₁ = j₂ ∧ xs₁ = xs₂ := by
      intro n
      induction n with
      | zero =>
        intro m₁ m₂ j₁ j₂ xs₁ xs₂ hlen hm₁ hm₂ hj₁ hj₂ hxs₁ hxs₂ hflat
        have hnil1 : m₁ ++ j₁ ++ xs₁.flatten = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hm₁0 : m₁ = [] := by
          rcases List.append_eq_nil_iff.mp hnil1 with ⟨hmj, _⟩
          exact (List.append_eq_nil_iff.mp hmj).1
        have hj₁0 : j₁ = [] := by
          rcases List.append_eq_nil_iff.mp hnil1 with ⟨hmj, _⟩
          exact (List.append_eq_nil_iff.mp hmj).2
        have hxs₁0 : xs₁.flatten = [] := (List.append_eq_nil_iff.mp hnil1).2
        have hnil2 : m₂ ++ j₂ ++ xs₂.flatten = [] := by rw [← hflat, hnil1]
        have hm₂0 : m₂ = [] := by
          rcases List.append_eq_nil_iff.mp hnil2 with ⟨hmj, _⟩
          exact (List.append_eq_nil_iff.mp hmj).1
        have hj₂0 : j₂ = [] := by
          rcases List.append_eq_nil_iff.mp hnil2 with ⟨hmj, _⟩
          exact (List.append_eq_nil_iff.mp hmj).2
        have hxs₂0 : xs₂.flatten = [] := (List.append_eq_nil_iff.mp hnil2).2
        have hxs₁_nil : xs₁ = [] := by
          cases xs₁ with
          | nil => rfl
          | cons x _ =>
            obtain ⟨i, m, j, _, _, _, rfl⟩ := hsplit_head (hxs₁ x (by simp))
            simp at hxs₁0
        have hxs₂_nil : xs₂ = [] := by
          cases xs₂ with
          | nil => rfl
          | cons x _ =>
            obtain ⟨i, m, j, _, _, _, rfl⟩ := hsplit_head (hxs₂ x (by simp))
            simp at hxs₂0
        subst hm₁0; subst hj₁0; subst hm₂0; subst hj₂0; subst hxs₁_nil; subst hxs₂_nil
        exact ⟨rfl, rfl, rfl⟩
      | succ n ih =>
        intro m₁ m₂ j₁ j₂ xs₁ xs₂ hlen hm₁ hm₂ hj₁ hj₂ hxs₁ hxs₂ hflat
        rcases hm₁ with ⟨gs₁, hgs₁, rfl⟩
        rcases hm₂ with ⟨gs₂, hgs₂, rfl⟩
        cases gs₁ with
        | nil =>
          simp only [List.flatten_nil, List.nil_append] at hflat hlen ⊢
          cases gs₂ with
          | nil =>
            simp only [List.flatten_nil, List.nil_append] at hflat
            cases xs₁ with
            | nil =>
              cases xs₂ with
              | nil => exact ⟨rfl, by simpa using hflat, rfl⟩
              | cons x₂ xs₂' =>
                exfalso
                obtain ⟨i₂, m₂', j₂', _, _, _, rfl⟩ := hsplit_head (hxs₂ x₂ (by simp))
                have ha : Src8.a ∈ j₁ := by
                  have h1 : Src8.a ∈ j₁ ++ [].flatten := by rw [hflat]; simp
                  simpa using h1
                exact absurd (hJ hj₁ .a ha) (by decide)
            | cons x₁ xs₁' =>
              cases xs₂ with
              | nil =>
                exfalso
                obtain ⟨i₁, m₁', j₁', _, _, _, rfl⟩ := hsplit_head (hxs₁ x₁ (by simp))
                have ha : Src8.a ∈ j₂ := by
                  have h1 : Src8.a ∈ j₂ ++ [].flatten := by rw [← hflat]; simp
                  simpa using h1
                exact absurd (hJ hj₂ .a ha) (by decide)
              | cons x₂ xs₂' =>
                obtain ⟨i₁, m₁', j₁', hi₁, hm₁', hj₁', rfl⟩ := hsplit_head (hxs₁ x₁ (by simp))
                obtain ⟨i₂, m₂', j₂', hi₂, hm₂', hj₂', rfl⟩ := hsplit_head (hxs₂ x₂ (by simp))
                have heq_a : (j₁ ++ i₁) ++ [Src8.a] ++ (m₁' ++ j₁' ++ xs₁'.flatten) =
                    (j₂ ++ i₂) ++ [Src8.a] ++ (m₂' ++ j₂' ++ xs₂'.flatten) := by
                  simpa [List.append_assoc] using hflat
                obtain ⟨hji_eq, htail_eq⟩ := unmarked_append_a_inj
                  (hunm_append (hJ hj₁) (hI hi₁)) (hunm_append (hJ hj₂) (hI hi₂)) heq_a
                obtain ⟨rfl, rfl⟩ := hJI j₁ hj₁ i₁ hi₁ j₂ hj₂ i₂ hi₂ hji_eq
                have hlen' : (m₁' ++ j₁' ++ xs₁'.flatten).length ≤ n := by
                  simp only [List.flatten_cons, List.length_append, List.length_cons,
                    List.length_nil] at hlen ⊢
                  omega
                obtain ⟨rfl, rfl, rfl⟩ := ih m₁' m₂' j₁' j₂' xs₁' xs₂' hlen' hm₁' hm₂' hj₁' hj₂'
                  (fun x hx => hxs₁ x (by simp [hx])) (fun x hx => hxs₂ x (by simp [hx])) htail_eq
                exact ⟨rfl, rfl, rfl⟩
          | cons g₂ gs₂' =>
            rcases hgs₂ g₂ (by simp) with ⟨u₂, hu₂, y₂, hy₂, rfl⟩
            rw [Set.mem_singleton_iff] at hy₂; subst hy₂
            exfalso
            cases xs₁ with
            | nil =>
              have ha : Src8.a ∈ j₁ := by
                have h1 : Src8.a ∈ j₁ ++ [].flatten := by rw [hflat]; simp
                simpa using h1
              exact absurd (hJ hj₁ .a ha) (by decide)
            | cons x₁ xs₁' =>
              obtain ⟨i₁, m₁', j₁', hi₁, _, _, rfl⟩ := hsplit_head (hxs₁ x₁ (by simp))
              have heq_a : (j₁ ++ i₁) ++ [Src8.a] ++ (m₁' ++ j₁' ++ xs₁'.flatten) =
                  u₂ ++ [Src8.a] ++ (gs₂'.flatten ++ j₂ ++ xs₂.flatten) := by
                simpa [List.append_assoc] using hflat
              obtain ⟨hji_eq, _⟩ := unmarked_append_a_inj
                (hunm_append (hJ hj₁) (hI hi₁)) hu₂.1 heq_a
              exact hu₂.2 ⟨j₁, hj₁, i₁, hi₁, hji_eq⟩
        | cons g₁ gs₁' =>
          rcases hgs₁ g₁ (by simp) with ⟨u₁, hu₁, y₁, hy₁, rfl⟩
          rw [Set.mem_singleton_iff] at hy₁; subst hy₁
          cases gs₂ with
          | nil =>
            simp only [List.flatten_nil, List.nil_append] at hflat
            exfalso
            cases xs₂ with
            | nil =>
              have ha : Src8.a ∈ j₂ := by
                have h1 : Src8.a ∈ j₂ ++ [].flatten := by rw [← hflat]; simp
                simpa using h1
              exact absurd (hJ hj₂ .a ha) (by decide)
            | cons x₂ xs₂' =>
              obtain ⟨i₂, m₂', j₂', hi₂, _, _, rfl⟩ := hsplit_head (hxs₂ x₂ (by simp))
              have heq_a : u₁ ++ [Src8.a] ++ (gs₁'.flatten ++ j₁ ++ xs₁.flatten) =
                  (j₂ ++ i₂) ++ [Src8.a] ++ (m₂' ++ j₂' ++ xs₂'.flatten) := by
                simpa [List.append_assoc] using hflat
              obtain ⟨hji_eq, _⟩ := unmarked_append_a_inj
                hu₁.1 (hunm_append (hJ hj₂) (hI hi₂)) heq_a
              exact hu₁.2 ⟨j₂, hj₂, i₂, hi₂, hji_eq.symm⟩
          | cons g₂ gs₂' =>
            rcases hgs₂ g₂ (by simp) with ⟨u₂, hu₂, y₂, hy₂, rfl⟩
            rw [Set.mem_singleton_iff] at hy₂; subst hy₂
            have heq_a : u₁ ++ [Src8.a] ++ (gs₁'.flatten ++ j₁ ++ xs₁.flatten) =
                u₂ ++ [Src8.a] ++ (gs₂'.flatten ++ j₂ ++ xs₂.flatten) := by
              simpa [List.append_assoc] using hflat
            obtain ⟨rfl, htail_eq⟩ := unmarked_append_a_inj hu₁.1 hu₂.1 heq_a
            have hm₁' : gs₁'.flatten ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) :=
              ⟨gs₁', fun z hz => hgs₁ z (by simp [hz]), rfl⟩
            have hm₂' : gs₂'.flatten ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) :=
              ⟨gs₂', fun z hz => hgs₂ z (by simp [hz]), rfl⟩
            have hlen' : (gs₁'.flatten ++ j₁ ++ xs₁.flatten).length ≤ n := by
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                List.length_nil] at hlen ⊢
              omega
            obtain ⟨hgs_eq, rfl, rfl⟩ :=
              ih gs₁'.flatten gs₂'.flatten j₁ j₂ xs₁ xs₂ hlen' hm₁' hm₂' hj₁ hj₂ hxs₁ hxs₂ htail_eq
            refine ⟨?_, rfl, rfl⟩
            simp [hgs_eq]
    intro ws₁ ws₂ h₁ h₂ heq
    cases ws₁ with
    | nil =>
      cases ws₂ with
      | nil => rfl
      | cons x₂ xs₂ =>
        exfalso
        obtain ⟨i₂, m₂, j₂, _, _, _, rfl⟩ := hsplit_head (h₂ x₂ (by simp))
        simp at heq
    | cons x₁ xs₁ =>
      cases ws₂ with
      | nil =>
        exfalso
        obtain ⟨i₁, m₁, j₁, _, _, _, rfl⟩ := hsplit_head (h₁ x₁ (by simp))
        simp at heq
      | cons x₂ xs₂ =>
        obtain ⟨i₁, m₁, j₁, hi₁, hm₁, hj₁, rfl⟩ := hsplit_head (h₁ x₁ (by simp))
        obtain ⟨i₂, m₂, j₂, hi₂, hm₂, hj₂, rfl⟩ := hsplit_head (h₂ x₂ (by simp))
        have heq_a : i₁ ++ [Src8.a] ++ (m₁ ++ j₁ ++ xs₁.flatten) =
            i₂ ++ [Src8.a] ++ (m₂ ++ j₂ ++ xs₂.flatten) := by
          simpa [List.append_assoc] using heq
        obtain ⟨rfl, htail_eq⟩ := unmarked_append_a_inj (hI hi₁) (hI hi₂) heq_a
        obtain ⟨rfl, rfl, rfl⟩ := hrem (m₁ ++ j₁ ++ xs₁.flatten).length m₁ m₂ j₁ j₂ xs₁ xs₂
          (le_refl _) hm₁ hm₂ hj₁ hj₂
          (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) htail_eq
        rfl

theorem endpointSourceCode_isCode : IsCode endpointSourceCode :=
  taggedSourceCode_isCode taggedI_subset_unmarked taggedJ_subset_unmarked
    langMul_taggedJ_taggedI_unambiguous

theorem endpointBinaryCode_isCode : IsCode endpointBinaryCode := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ hnil
    have hne : w ≠ [] := endpointSourceCode_isCode.ne_nil hw
    exact hne (hMap_injective (by simpa [hMap_nil] using hnil))
  · intro bs₁ bs₂ hbs₁ hbs₂ heq
    have hex : ∀ bs : List (List Bin), (∀ b ∈ bs, b ∈ endpointBinaryCode) →
        ∃ ws : List (List Src8), (∀ w ∈ ws, w ∈ endpointSourceCode) ∧ ws.map hMap = bs := by
      intro bs hbs
      induction bs with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons b bs' ih =>
        obtain ⟨w, hw, rfl⟩ := hbs b (by simp)
        obtain ⟨ws', hws', hmap'⟩ := ih (fun x hx => hbs x (by simp [hx]))
        exact ⟨w :: ws', fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hw
          · exact hws' x hx, by simp [hmap']⟩
    obtain ⟨ws₁, hws₁, rfl⟩ := hex bs₁ hbs₁
    obtain ⟨ws₂, hws₂, rfl⟩ := hex bs₂ hbs₂
    have hflat_hom : ∀ ws : List (List Src8), (ws.map hMap).flatten = hMap ws.flatten := by
      intro ws
      induction ws with
      | nil => simp [hMap_nil]
      | cons w ws' ih => simp [hMap_append, ih]
    rw [hflat_hom ws₁, hflat_hom ws₂] at heq
    have hws_eq : ws₁ = ws₂ :=
      endpointSourceCode_isCode.unique hws₁ hws₂ (hMap_injective heq)
    rw [hws_eq]

private theorem hMap_split_after_false :
    ∀ (u : List Src8) (p z : List Bin),
      hMap u = p ++ [false] ++ z →
      ∃ u₁ u₂ : List Src8, u = u₁ ++ u₂ ∧ hMap u₁ = p ++ [false] ∧ hMap u₂ = z := by
  intro u
  induction u with
  | nil =>
    intro p z h
    simp [hMap_nil] at h
  | cons x u' ih =>
    intro p z h
    rw [show hMap (x :: u') = hDict x ++ hMap u' by rfl] at h
    by_cases hle : (hDict x).length ≤ (p ++ [false]).length
    · have htake : hDict x = (p ++ [false]).take (hDict x).length := by
        have ht := congrArg (List.take (hDict x).length) h
        have hl : (hDict x ++ hMap u').take (hDict x).length = hDict x := List.take_left
        have hr : (p ++ [false] ++ z).take (hDict x).length = (p ++ [false]).take (hDict x).length :=
          List.take_append_of_le_length hle
        rw [hl, hr] at ht
        exact ht
      let p' := (p ++ [false]).drop (hDict x).length
      have hp_eq : p ++ [false] = hDict x ++ p' := by
        calc
          p ++ [false] = (p ++ [false]).take (hDict x).length ++ (p ++ [false]).drop (hDict x).length :=
            (List.take_append_drop _ _).symm
          _ = hDict x ++ p' := by rw [← htake]
      have hrem : hMap u' = p' ++ z := by
        have h1 : hDict x ++ hMap u' = hDict x ++ (p' ++ z) := by
          simpa [hp_eq, List.append_assoc] using h
        exact List.append_cancel_left h1
      by_cases hp'0 : p' = []
      · rw [hp'0, List.append_nil] at hp_eq
        rw [hp'0, List.nil_append] at hrem
        refine ⟨[x], u', rfl, ?_, hrem⟩
        simpa [hMap, extendHom] using hp_eq.symm
      · have hlast : p'.getLast? = some false := by
          have hl1 : (p ++ [false]).getLast? = some false := by simp
          have hl2 : (hDict x ++ p').getLast? = p'.getLast? := List.getLast?_append_of_ne_nil _ hp'0
          rw [← hp_eq, hl1] at hl2
          exact hl2.symm
        have hp'_split : p' = p'.dropLast ++ [false] := by
          have hne : p' ≠ [] := hp'0
          have h1 := List.dropLast_append_getLast hne
          have h2 : p'.getLast hne = false := by
            have := List.getLast?_eq_some_getLast hne
            rw [hlast] at this
            exact Option.some.inj this.symm
          rw [h2] at h1
          exact h1.symm
        have hrem' : hMap u' = p'.dropLast ++ [false] ++ z := by
          rw [hrem]
          conv_lhs => rw [hp'_split]
        obtain ⟨u₁', u₂, rfl, hu₁', hu₂⟩ := ih p'.dropLast z hrem'
        refine ⟨x :: u₁', u₂, rfl, ?_, hu₂⟩
        rw [show hMap (x :: u₁') = hDict x ++ hMap u₁' by rfl, hu₁', ← hp'_split, hp_eq]
    · exfalso
      have hlt : p.length < (hDict x).length - 1 := by
        simp only [List.length_append, List.length_singleton] at hle
        omega
      have hidx : (hDict x ++ hMap u')[p.length]? = (p ++ ([false] ++ z))[p.length]? := by
        simpa [List.append_assoc] using congrArg (fun l : List Bin => l[p.length]?) h
      have hl : (hDict x ++ hMap u')[p.length]? = (hDict x)[p.length]? :=
        List.getElem?_append_left (by omega)
      have hr : (p ++ ([false] ++ z))[p.length]? = some false := by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      have htrue : ∀ (y : Src8) (k : ℕ), k < (hDict y).length - 1 → (hDict y)[k]? = some true := by
        intro y k hk
        have hk6 : k < 6 := by cases y <;> simp [hDict] at hk <;> omega
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases y <;> simp [hDict] at hk ⊢
      rw [hl, hr, htrue x p.length hlt] at hidx
      cases hidx

private theorem hMap_eq_hDict_append :
    ∀ (u : List Src8) (x : Src8) (r : List Bin),
      hMap u = hDict x ++ r → ∃ u' : List Src8, u = x :: u' ∧ hMap u' = r := by
  intro u x r h
  cases u with
  | nil =>
    simp [hMap_nil] at h
    cases x <;> simp [hDict] at h
  | cons y u' =>
    rw [show hMap (y :: u') = hDict y ++ hMap u' by rfl] at h
    have hyx : hDict y = hDict x := by
      rcases List.append_eq_append_iff.mp h with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
      · exact hDict_isPrefixCode.2 (hDict y) ⟨y, rfl⟩ (hDict x) ⟨x, rfl⟩ ⟨c, hc1.symm⟩
      · exact (hDict_isPrefixCode.2 (hDict x) ⟨x, rfl⟩ (hDict y) ⟨y, rfl⟩ ⟨c, hc1.symm⟩).symm
    have hyx_eq : y = x := by cases x <;> cases y <;> simp_all [hDict]
    subst hyx_eq
    exact ⟨u', rfl, List.append_cancel_left h⟩

private theorem noAdjA_append {u v : List Src8}
    (hu : ∀ k : ℕ, u[k]? = some .a → u[k + 1]? ≠ some .a)
    (hv : ∀ k : ℕ, v[k]? = some .a → v[k + 1]? ≠ some .a)
    (hboundary : u.length = 0 ∨ u[u.length - 1]? ≠ some .a ∨ v[0]? ≠ some .a) :
    ∀ k : ℕ, (u ++ v)[k]? = some .a → (u ++ v)[k + 1]? ≠ some .a := by
  intro k hk hkn
  by_cases hk1 : k + 1 < u.length
  · rw [List.getElem?_append_left (by omega)] at hk hkn
    exact hu k hk hkn
  · by_cases hk2 : u.length ≤ k
    · rw [List.getElem?_append_right hk2] at hk
      rw [List.getElem?_append_right (by omega : u.length ≤ k + 1)] at hkn
      have hadd : k + 1 - u.length = (k - u.length) + 1 := by omega
      rw [hadd] at hkn
      exact hv (k - u.length) hk hkn
    · have hkeq : k + 1 = u.length := by omega
      have hu_pos : u.length ≠ 0 := by omega
      rw [List.getElem?_append_left (by omega)] at hk
      rw [List.getElem?_append_right (by omega), hkeq, Nat.sub_self] at hkn
      have hkm : k = u.length - 1 := by omega
      rw [hkm] at hk
      rcases hboundary with h0 | hlu | hrv
      · exact hu_pos h0
      · exact hlu hk
      · exact hrv hkn

private theorem taggedSourceCode_no_aa {I J : Set (List Src8)}
    (hI : I ⊆ UnmarkedWords) (hJ : J ⊆ UnmarkedWords)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J) :
    ∀ w ∈ taggedSourceCode I J, ¬ IsFactor [Src8.a, Src8.a] w := by
  have hunm_noA : ∀ {u : List Src8}, u ∈ UnmarkedWords → ∀ k : ℕ, u[k]? ≠ some .a := by
    intro u hu k hk
    have hmem : Src8.a ∈ u := List.mem_of_getElem? hk
    exact absurd (hu .a hmem) (by decide)
  have hgap_ne : ∀ {g : List Src8}, g ∈ interiorGap I J → g ≠ [] := by
    intro g hg hnil
    subst hnil
    exact hg.2 ⟨[], hJ0, [], hI0, rfl⟩
  have hm_prop : ∀ {m : List Src8},
      m ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) →
      (∀ k : ℕ, m[k]? = some .a → m[k + 1]? ≠ some .a) ∧ m[0]? ≠ some .a := by
    rintro m ⟨gs, hgs, rfl⟩
    induction gs with
    | nil =>
      refine ⟨fun k hk => by simp at hk, by simp⟩
    | cons b gs' ih =>
      obtain ⟨hgs'_adj, hgs'_head⟩ := ih (fun z hz => hgs z (by simp [hz]))
      rcases hgs b (by simp) with ⟨g, hg, y, hy, rfl⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      have hg_ne : g ≠ [] := hgap_ne hg
      have hg_pos : 0 < g.length := List.length_pos_iff.mpr hg_ne
      have hb_adj : ∀ k : ℕ, (g ++ [Src8.a])[k]? = some .a → (g ++ [Src8.a])[k + 1]? ≠ some .a := by
        intro k hk hkn
        by_cases hkg : k < g.length
        · rw [List.getElem?_append_left hkg] at hk
          exact hunm_noA hg.1 k hk
        · have hk_eq : k = g.length := by
            by_contra hne
            have hgt : g.length < k := by omega
            have hnone : (g ++ [Src8.a])[k]? = none := List.getElem?_eq_none (by simp; omega)
            rw [hnone] at hk
            cases hk
          have hnone : (g ++ [Src8.a])[k + 1]? = none := List.getElem?_eq_none (by simp; omega)
          rw [hnone] at hkn
          cases hkn
      have hb_head : (g ++ [Src8.a])[0]? ≠ some .a := by
        rw [List.getElem?_append_left hg_pos]
        exact hunm_noA hg.1 0
      refine ⟨noAdjA_append hb_adj hgs'_adj (Or.inr (Or.inr hgs'_head)), ?_⟩
      simp only [List.flatten_cons]
      rw [List.getElem?_append_left (by simp)]
      exact hb_head
  rintro w ⟨i, hi, _, ⟨_, rfl, _, ⟨m, hm, j, hj, rfl⟩, rfl⟩, hweq⟩ ⟨p, s, hps⟩
  dsimp only at hweq
  subst hweq
  have hi_adj : ∀ k : ℕ, (i ++ [Src8.a])[k]? = some .a → (i ++ [Src8.a])[k + 1]? ≠ some .a := by
    intro k hk hkn
    by_cases hki : k < i.length
    · rw [List.getElem?_append_left hki] at hk
      exact hunm_noA (hI hi) k hk
    · have hk_eq : k = i.length := by
        by_contra hne
        have hnone : (i ++ [Src8.a])[k]? = none := List.getElem?_eq_none (by simp; omega)
        rw [hnone] at hk
        cases hk
      have hnone : (i ++ [Src8.a])[k + 1]? = none := List.getElem?_eq_none (by simp; omega)
      rw [hnone] at hkn
      cases hkn
  obtain ⟨hm_adj, hm_head⟩ := hm_prop hm
  have hj_adj : ∀ k : ℕ, j[k]? = some .a → j[k + 1]? ≠ some .a :=
    fun k hk _ => hunm_noA (hJ hj) k hk
  have hmj_adj : ∀ k : ℕ, (m ++ j)[k]? = some .a → (m ++ j)[k + 1]? ≠ some .a := by
    by_cases hm0 : m = []
    · subst hm0
      simpa using hj_adj
    · exact noAdjA_append hm_adj hj_adj (Or.inr (Or.inr (fun hk => hunm_noA (hJ hj) 0 hk)))
  have hmj_head : (m ++ j)[0]? ≠ some .a := by
    by_cases hm0 : m = []
    · subst hm0
      simpa using hunm_noA (hJ hj) 0
    · rw [List.getElem?_append_left (List.length_pos_iff.mpr hm0)]
      exact hm_head
  have hw_adj : ∀ k : ℕ, ((i ++ [Src8.a]) ++ (m ++ j))[k]? = some .a →
      ((i ++ [Src8.a]) ++ (m ++ j))[k + 1]? ≠ some .a :=
    noAdjA_append hi_adj hmj_adj (Or.inr (Or.inr hmj_head))
  have hps' : (i ++ [Src8.a]) ++ (m ++ j) = p ++ [Src8.a, Src8.a] ++ s := by
    simpa [List.append_assoc] using hps.symm
  have h1 : ((i ++ [Src8.a]) ++ (m ++ j))[p.length]? = some .a := by
    rw [hps', List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have h2 : ((i ++ [Src8.a]) ++ (m ++ j))[p.length + 1]? = some .a := by
    rw [hps', List.append_assoc, List.getElem?_append_right (by omega),
      show p.length + 1 - p.length = 1 by omega]
    rfl
  exact hw_adj p.length h1 h2

private theorem taggedBinaryCode_isThin {I J : Set (List Src8)}
    (hI : I ⊆ UnmarkedWords) (hJ : J ⊆ UnmarkedWords)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J) :
    IsThin (hMap '' taggedSourceCode I J) := by
  refine ⟨[false] ++ hDict .a ++ hDict .a, by simp, ?_⟩
  rintro _ ⟨w, hw, rfl⟩ ⟨p, s, hps⟩
  have hps' : hMap w = p ++ [false] ++ (hDict .a ++ hDict .a ++ s) := by
    simpa [List.append_assoc] using hps.symm
  obtain ⟨u₁, u₂, rfl, _, hu₂⟩ := hMap_split_after_false w p (hDict .a ++ hDict .a ++ s) hps'
  obtain ⟨u₃, rfl, hu₃⟩ := hMap_eq_hDict_append u₂ .a (hDict .a ++ s) hu₂
  obtain ⟨u₄, rfl, _⟩ := hMap_eq_hDict_append u₃ .a s hu₃
  exact taggedSourceCode_no_aa hI hJ hI0 hJ0 (u₁ ++ [Src8.a, Src8.a] ++ u₄)
    (by simpa [List.append_assoc] using hw) ⟨u₁, u₄, rfl⟩

theorem endpointBinaryCode_isThin : IsThin endpointBinaryCode :=
  taggedBinaryCode_isThin taggedI_subset_unmarked taggedJ_subset_unmarked
    (Or.inl rfl) (Or.inl rfl)

private theorem list_exists_first_mem {α : Type*} [DecidableEq α] (a : α) :
    ∀ u : List α, a ∈ u → ∃ u₁ u₂ : List α, u = u₁ ++ [a] ++ u₂ ∧ a ∉ u₁ := by
  intro u hu
  induction u with
  | nil => simp at hu
  | cons x u' ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], u', rfl, by simp⟩
    · have hu' : a ∈ u' := (List.mem_cons.mp hu).resolve_left (Ne.symm hxa)
      obtain ⟨u₁, u₂, rfl, hna⟩ := ih hu'
      exact ⟨x :: u₁, u₂, rfl, fun hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hxa rfl
        · exact hna hmem⟩

private theorem taggedSourceCode_sandwiched_mem_wordMonoid {I J : Set (List Src8)}
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J) :
    ∀ (n : ℕ) (u : List Src8), u.length ≤ n →
      ∀ i₀ ∈ I, ∀ m₀ ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}), ∀ j₁ ∈ J,
        i₀ ++ [Src8.a] ++ m₀ ++ u ++ [Src8.a] ++ j₁ ∈ WordMonoid (taggedSourceCode I J) := by
  intro n
  induction n with
  | zero =>
    intro u hu i₀ hi₀ m₀ hm₀ j₁ hj₁
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    have hleft : i₀ ++ [Src8.a] ++ m₀ ∈ taggedSourceCode I J :=
      ⟨i₀, hi₀, [Src8.a] ++ (m₀ ++ []),
        ⟨[Src8.a], rfl, m₀ ++ [], ⟨m₀, hm₀, [], hJ0, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
    have hright : [Src8.a] ++ j₁ ∈ taggedSourceCode I J :=
      ⟨[], hI0, [Src8.a] ++ ([] ++ j₁),
        ⟨[Src8.a], rfl, [] ++ j₁, ⟨[], nil_mem_wordMonoid _, j₁, hj₁, rfl⟩, rfl⟩,
        by simp [List.append_assoc]⟩
    have heq : i₀ ++ [Src8.a] ++ m₀ ++ [] ++ [Src8.a] ++ j₁ =
        (i₀ ++ [Src8.a] ++ m₀) ++ ([Src8.a] ++ j₁) := by
      simp [List.append_assoc]
    rw [heq]
    exact append_mem_wordMonoid (mem_wordMonoid_of_mem hleft) (mem_wordMonoid_of_mem hright)
  | succ n ih =>
    intro u hu i₀ hi₀ m₀ hm₀ j₁ hj₁
    by_cases ha : Src8.a ∈ u
    · obtain ⟨u₁, u₂, rfl, hna⟩ := list_exists_first_mem Src8.a u ha
      have hu₁_unm : u₁ ∈ UnmarkedWords := by
        intro x hx
        cases x <;> simp [isUnmarkedLetter]
        exact hna hx
      have hu₂_len : u₂.length ≤ n := by
        simp only [List.length_append, List.length_singleton] at hu
        omega
      by_cases hji : u₁ ∈ langMul J I
      · rcases hji with ⟨j, hj, i, hi, rfl⟩
        have hleft : i₀ ++ [Src8.a] ++ m₀ ++ j ∈ taggedSourceCode I J :=
          ⟨i₀, hi₀, [Src8.a] ++ (m₀ ++ j),
            ⟨[Src8.a], rfl, m₀ ++ j, ⟨m₀, hm₀, j, hj, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
        have hright : i ++ [Src8.a] ++ [] ++ u₂ ++ [Src8.a] ++ j₁ ∈ WordMonoid (taggedSourceCode I J) :=
          ih u₂ hu₂_len i hi [] (nil_mem_wordMonoid _) j₁ hj₁
        have heq : i₀ ++ [Src8.a] ++ m₀ ++ (j ++ i ++ [Src8.a] ++ u₂) ++ [Src8.a] ++ j₁ =
            (i₀ ++ [Src8.a] ++ m₀ ++ j) ++ (i ++ [Src8.a] ++ [] ++ u₂ ++ [Src8.a] ++ j₁) := by
          simp [List.append_assoc]
        rw [heq]
        exact append_mem_wordMonoid (mem_wordMonoid_of_mem hleft) hright
      · have hu₁_gap : u₁ ∈ interiorGap I J := ⟨hu₁_unm, hji⟩
        have hm₀' : m₀ ++ (u₁ ++ [Src8.a]) ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) :=
          append_mem_wordMonoid hm₀ (mem_wordMonoid_of_mem ⟨u₁, hu₁_gap, [Src8.a], rfl, rfl⟩)
        have heq : i₀ ++ [Src8.a] ++ m₀ ++ (u₁ ++ [Src8.a] ++ u₂) ++ [Src8.a] ++ j₁ =
            i₀ ++ [Src8.a] ++ (m₀ ++ (u₁ ++ [Src8.a])) ++ u₂ ++ [Src8.a] ++ j₁ := by
          simp [List.append_assoc]
        rw [heq]
        exact ih u₂ hu₂_len i₀ hi₀ (m₀ ++ (u₁ ++ [Src8.a])) hm₀' j₁ hj₁
    · have hu_unm : u ∈ UnmarkedWords := by
        intro x hx
        cases x <;> simp [isUnmarkedLetter]
        exact ha hx
      by_cases hji : u ∈ langMul J I
      · rcases hji with ⟨j, hj, i, hi, rfl⟩
        have hleft : i₀ ++ [Src8.a] ++ m₀ ++ j ∈ taggedSourceCode I J :=
          ⟨i₀, hi₀, [Src8.a] ++ (m₀ ++ j),
            ⟨[Src8.a], rfl, m₀ ++ j, ⟨m₀, hm₀, j, hj, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
        have hright : i ++ [Src8.a] ++ j₁ ∈ taggedSourceCode I J :=
          ⟨i, hi, [Src8.a] ++ ([] ++ j₁),
            ⟨[Src8.a], rfl, [] ++ j₁, ⟨[], nil_mem_wordMonoid _, j₁, hj₁, rfl⟩, rfl⟩,
            by simp [List.append_assoc]⟩
        have heq : i₀ ++ [Src8.a] ++ m₀ ++ (j ++ i) ++ [Src8.a] ++ j₁ =
            (i₀ ++ [Src8.a] ++ m₀ ++ j) ++ (i ++ [Src8.a] ++ j₁) := by
          simp [List.append_assoc]
        rw [heq]
        exact append_mem_wordMonoid (mem_wordMonoid_of_mem hleft) (mem_wordMonoid_of_mem hright)
      · have hu_gap : u ∈ interiorGap I J := ⟨hu_unm, hji⟩
        have hm₀' : m₀ ++ (u ++ [Src8.a]) ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) :=
          append_mem_wordMonoid hm₀ (mem_wordMonoid_of_mem ⟨u, hu_gap, [Src8.a], rfl, rfl⟩)
        have hmem : i₀ ++ [Src8.a] ++ (m₀ ++ (u ++ [Src8.a])) ++ j₁ ∈ taggedSourceCode I J :=
          ⟨i₀, hi₀, [Src8.a] ++ ((m₀ ++ (u ++ [Src8.a])) ++ j₁),
            ⟨[Src8.a], rfl, (m₀ ++ (u ++ [Src8.a])) ++ j₁,
              ⟨m₀ ++ (u ++ [Src8.a]), hm₀', j₁, hj₁, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
        have heq : i₀ ++ [Src8.a] ++ m₀ ++ u ++ [Src8.a] ++ j₁ =
            i₀ ++ [Src8.a] ++ (m₀ ++ (u ++ [Src8.a])) ++ j₁ := by
          simp [List.append_assoc]
        rw [heq]
        exact mem_wordMonoid_of_mem hmem

private theorem hMap_wordMonoid_subset {C : Set (List Src8)} :
    hMap '' WordMonoid C ⊆ WordMonoid (hMap '' C) := by
  rintro _ ⟨w, ⟨ws, hws, rfl⟩, rfl⟩
  refine ⟨ws.map hMap, fun z hz => ?_, ?_⟩
  · rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact ⟨x, hws x hx, rfl⟩
  · induction ws with
    | nil => simp [hMap_nil]
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, hMap_append]
      rw [ih (fun z hz => hws z (by simp [hz]))]

private theorem taggedBinaryCode_isMaximalCode {I J : Set (List Src8)}
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (hCode : IsCode (hMap '' taggedSourceCode I J)) :
    IsMaximalCode (hMap '' taggedSourceCode I J) := by
  classical
  let W : Set (List Bin) := hMap '' taggedSourceCode I J
  have hsub_wordMonoid : ∀ u : List Src8, hDict .a ++ hMap u ++ hDict .a ∈ WordMonoid W := by
    intro u
    have hu : [] ++ [Src8.a] ++ [] ++ u ++ [Src8.a] ++ [] ∈ WordMonoid (taggedSourceCode I J) :=
      taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 u.length u (le_refl _) [] hI0 []
        (nil_mem_wordMonoid _) [] hJ0
    have hmem : hMap ([Src8.a] ++ u ++ [Src8.a]) ∈ WordMonoid W :=
      hMap_wordMonoid_subset ⟨[Src8.a] ++ u ++ [Src8.a], by simpa [List.append_assoc] using hu, rfl⟩
    have hmap_eq : hMap ([Src8.a] ++ u ++ [Src8.a]) = hDict .a ++ hMap u ++ hDict .a := by
      rw [hMap_append, hMap_append]
      rfl
    rwa [← hmap_eq]
  let f : List Src8 → WordMonoid W := fun u =>
    ⟨hDict .a ++ hMap u ++ hDict .a, hsub_wordMonoid u⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    have heq : hDict .a ++ (hMap u₁ ++ hDict .a) = hDict .a ++ (hMap u₂ ++ hDict .a) := by
      simpa [f, List.append_assoc] using congrArg Subtype.val h
    have h1 := List.append_cancel_left heq
    have h2 := List.append_cancel_right h1
    exact hMap_injective h2
  have hdict_monoid : langMass (WordMonoid (Set.range hDict)) = ⊤ := by
    rw [langMass_wordMonoid_eq_tsum_pow hDict_isPrefixCode.isCode, hDict_mass_eq_one]
    simp
  have hrange_eq : WordMonoid (Set.range hDict) = Set.range hMap := by
    ext w
    constructor
    · rintro ⟨ws, hws, rfl⟩
      have hex : ∃ u : List Src8, u.map hDict = ws := by
        induction ws with
        | nil => exact ⟨[], rfl⟩
        | cons b bs ih =>
          obtain ⟨x, rfl⟩ := hws b (by simp)
          obtain ⟨u', hu'⟩ := ih (fun z hz => hws z (by simp [hz]))
          exact ⟨x :: u', by simp [hu']⟩
      obtain ⟨u, rfl⟩ := hex
      exact ⟨u, by simp [hMap, extendHom, List.flatMap_def]⟩
    · rintro ⟨u, rfl⟩
      refine ⟨u.map hDict, fun z hz => ?_, by simp [hMap, extendHom, List.flatMap_def]⟩
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
  let e : List Src8 ≃ WordMonoid (Set.range hDict) :=
    Equiv.ofBijective
      (fun u => ⟨hMap u, hrange_eq ▸ ⟨u, rfl⟩⟩)
      ⟨fun u₁ u₂ h => hMap_injective (congrArg Subtype.val h),
       fun ⟨w, hw⟩ => by
         rw [hrange_eq] at hw
         rcases hw with ⟨u, rfl⟩
         exact ⟨u, rfl⟩⟩
  have htsum_hMap : (∑' u : List Src8, wordMass (hMap u)) = ⊤ := by
    have hsub : langMass (WordMonoid (Set.range hDict)) =
        ∑' w : WordMonoid (Set.range hDict), wordMass w.1 := by
      rw [langMass]
      simp_rw [← Set.indicator_apply (s := WordMonoid (Set.range hDict)) (f := wordMass)]
      exact (tsum_subtype _ wordMass).symm
    rw [← hdict_monoid, hsub, ← e.tsum_eq (fun w : WordMonoid (Set.range hDict) => wordMass w.1)]
    rfl
  have hsubW : langMass (WordMonoid W) = ∑' w : WordMonoid W, wordMass w.1 := by
    rw [langMass]
    simp_rw [← Set.indicator_apply (s := WordMonoid W) (f := wordMass)]
    exact (tsum_subtype _ wordMass).symm
  have hle_W : (∑' u : List Src8, wordMass (f u).1) ≤ langMass (WordMonoid W) := by
    rw [hsubW]
    exact ENNReal.tsum_comp_le_tsum_of_injective hf_inj (fun w : WordMonoid W => wordMass w.1)
  have hsum_f : (∑' u : List Src8, wordMass (f u).1) = ⊤ := by
    have hpt : ∀ u : List Src8,
        wordMass (f u).1 = (wordMass (hDict .a) * wordMass (hDict .a)) * wordMass (hMap u) := by
      intro u
      change wordMass (hDict .a ++ hMap u ++ hDict .a) = _
      rw [wordMass_append, wordMass_append]
      ring
    simp_rw [hpt, ENNReal.tsum_mul_left, htsum_hMap]
    have hpos : wordMass (hDict .a) * wordMass (hDict .a) ≠ 0 :=
      mul_ne_zero (wordMass_pos _).ne' (wordMass_pos _).ne'
    exact ENNReal.mul_top hpos
  have htop : langMass (WordMonoid W) = ⊤ := top_le_iff.mp (hsum_f ▸ hle_W)
  have hone : langMass W = 1 := langMass_eq_one_of_isCode_wordMonoid_top hCode htop
  exact isMaximalCode_of_isCode_langMass_eq_one hCode hone

theorem endpointBinaryCode_isMaximalCode : IsMaximalCode endpointBinaryCode :=
  taggedBinaryCode_isMaximalCode (Or.inl rfl) (Or.inl rfl) endpointBinaryCode_isCode

theorem endpointBinaryCode_infinite : endpointBinaryCode.Infinite := by
  let srcWord : List Bool → List Src8 := fun w =>
    liftSigma w ++ [Src8.d] ++ List.replicate (cliqueIndex {w}) Src8.c ++ [Src8.a]
  have hmem_src : ∀ w : List Bool, srcWord w ∈ endpointSourceCode := by
    intro w
    have hS : IsRedSuffixClique ({w} : Finset (List Bool)) := by
      refine ⟨Finset.singleton_nonempty w, ?_⟩
      intro i hi i' hi' d hd hdi
      rw [Finset.mem_singleton] at hi hi'
      subst hi; subst hi'
      have hlen := congrArg List.length hdi
      simp only [List.length_append] at hlen
      have hd0 : d.length = 0 := by omega
      exact absurd (List.eq_nil_of_length_eq_zero hd0) hd
    have hi : liftSigma w ++ [Src8.d] ++ List.replicate (cliqueIndex {w}) Src8.c ∈ taggedI :=
      Or.inr ⟨{w}, w, hS, Finset.mem_singleton_self w, rfl⟩
    refine ⟨liftSigma w ++ [Src8.d] ++ List.replicate (cliqueIndex {w}) Src8.c, hi,
      [Src8.a], ⟨[Src8.a], rfl, [], ⟨[], nil_mem_wordMonoid _, [], Or.inl rfl, rfl⟩, rfl⟩, ?_⟩
    simp [srcWord, List.append_assoc]
  have hinj_src : Function.Injective srcWord := by
    intro w₁ w₂ heq
    have heq' : (liftSigma w₁ ++ [Src8.d]) ++ List.replicate (cliqueIndex {w₁}) Src8.c =
        (liftSigma w₂ ++ [Src8.d]) ++ List.replicate (cliqueIndex {w₂}) Src8.c := by
      have h1 : (liftSigma w₁ ++ [Src8.d] ++ List.replicate (cliqueIndex {w₁}) Src8.c) ++ [Src8.a] =
          (liftSigma w₂ ++ [Src8.d] ++ List.replicate (cliqueIndex {w₂}) Src8.c) ++ [Src8.a] := by
        simpa [srcWord, List.append_assoc] using heq
      simpa [List.append_assoc] using List.append_cancel_right h1
    have hd_not_mem : ∀ w : List Bool, Src8.d ∉ liftSigma w := by
      intro w hd
      rcases List.mem_map.mp hd with ⟨b, _, hb⟩
      cases b <;> cases hb
    have hlen : (liftSigma w₁).length = (liftSigma w₂).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd2 : Src8.d ∈ liftSigma w₂ := by
          have hidx := congrArg (fun l : List Src8 => l[(liftSigma w₁).length]?) heq'
          simp only [List.append_assoc] at hidx
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_append_left hlt] at hidx
          change some Src8.d = (liftSigma w₂)[(liftSigma w₁).length]? at hidx
          exact List.mem_of_getElem? hidx.symm
        exact hd_not_mem w₂ hd2
      · have hd1 : Src8.d ∈ liftSigma w₁ := by
          have hidx := congrArg (fun l : List Src8 => l[(liftSigma w₂).length]?) heq'
          simp only [List.append_assoc] at hidx
          rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _),
            Nat.sub_self] at hidx
          change (liftSigma w₁)[(liftSigma w₂).length]? = some Src8.d at hidx
          exact List.mem_of_getElem? hidx
        exact hd_not_mem w₁ hd1
    have h1 := List.append_inj (by simpa [List.append_assoc] using heq') hlen
    exact liftSigma_injective h1.1
  let f : List Bool → List Bin := fun w => hMap (srcWord w)
  have hf_inj : Function.Injective f := hMap_injective.comp hinj_src
  exact Set.infinite_of_injective_forall_mem hf_inj (fun w => ⟨srcWord w, hmem_src w, rfl⟩)

theorem endpointBinaryCode_not_isRegular : ¬ Language.IsRegular endpointBinaryCode := by
  intro hreg_bin
  have hpre_eq : endpointSourceCode = extendHom hDict ⁻¹' endpointBinaryCode := by
    ext w
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨y, hy, hyw⟩
      have heq : y = w := hMap_injective hyw
      subst heq
      exact hy
  have hreg_src : Language.IsRegular endpointSourceCode := by
    rw [hpre_eq]
    exact BoundedCodeFactors.WordMorphism.isRegular_preimage_hom hDict hreg_bin
  let L : Language Src8 := endpointSourceCode
  have hfin_quot : Finite (Set.range L.leftQuotient) :=
    Language.isRegular_iff_finite_range_leftQuotient.mp hreg_src
  let p : List Bool → List Src8 := fun i => liftSigma i ++ [Src8.d]
  let q : List Bool → List Src8 := fun i => List.replicate (cliqueIndex {i}) Src8.c ++ [Src8.a]
  have hpq_mem : ∀ i : List Bool, p i ++ q i ∈ endpointSourceCode := by
    intro i
    have hS : IsRedSuffixClique ({i} : Finset (List Bool)) := by
      refine ⟨Finset.singleton_nonempty i, ?_⟩
      intro x hx x' hx' d hd hdx
      rw [Finset.mem_singleton] at hx hx'
      subst hx; subst hx'
      have hlen := congrArg List.length hdx
      simp only [List.length_append] at hlen
      have hd0 : d.length = 0 := by omega
      exact absurd (List.eq_nil_of_length_eq_zero hd0) hd
    have hi : liftSigma i ++ [Src8.d] ++ List.replicate (cliqueIndex {i}) Src8.c ∈ taggedI :=
      Or.inr ⟨{i}, i, hS, Finset.mem_singleton_self i, rfl⟩
    refine ⟨liftSigma i ++ [Src8.d] ++ List.replicate (cliqueIndex {i}) Src8.c, hi,
      [Src8.a], ⟨[Src8.a], rfl, [], ⟨[], nil_mem_wordMonoid _, [], Or.inl rfl, rfl⟩, rfl⟩, ?_⟩
    simp [p, q, List.append_assoc]
  have hpq_not_mem : ∀ {i i' : List Bool}, i ≠ i' → p i' ++ q i ∉ endpointSourceCode := by
    intro i i' hne ⟨i₀, hi₀, _, ⟨y₀, hy₀, _, ⟨m₀, _, j₀, _, rfl⟩, rfl⟩, hflat⟩
    rw [Set.mem_singleton_iff] at hy₀; subst hy₀
    have hunm_pq : liftSigma i' ++ [Src8.d] ++ List.replicate (cliqueIndex {i}) Src8.c ∈ UnmarkedWords := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
      rcases hx with (hx | rfl) | ⟨_, rfl⟩
      · rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
        cases b <;> rfl
      · rfl
      · rfl
    have heq_a : (liftSigma i' ++ [Src8.d] ++ List.replicate (cliqueIndex {i}) Src8.c) ++ [Src8.a] ++ [] =
        i₀ ++ [Src8.a] ++ (m₀ ++ j₀) := by
      simpa [p, q, List.append_assoc] using hflat.symm
    obtain ⟨hi₀_eq, _⟩ := unmarked_append_a_inj hunm_pq (taggedI_subset_unmarked hi₀) heq_a
    rcases hi₀ with rfl | ⟨S, i'', hS, hi'', rfl⟩
    · simp at hi₀_eq
    · have hd_not_lift : ∀ w : List Bool, Src8.d ∉ liftSigma w := by
        intro w hd
        rcases List.mem_map.mp hd with ⟨b, _, hb⟩
        cases b <;> cases hb
      have hlen : (liftSigma i').length = (liftSigma i'').length := by
        by_contra hlen_ne
        rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
        · have hd : Src8.d ∈ liftSigma i'' := by
            have hidx := congrArg (fun l : List Src8 => l[(liftSigma i').length]?) hi₀_eq
            simp only [List.append_assoc] at hidx
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
              List.getElem?_append_left hlt] at hidx
            change some Src8.d = (liftSigma i'')[(liftSigma i').length]? at hidx
            exact List.mem_of_getElem? hidx.symm
          exact hd_not_lift i'' hd
        · have hd : Src8.d ∈ liftSigma i' := by
            have hidx := congrArg (fun l : List Src8 => l[(liftSigma i'').length]?) hi₀_eq
            simp only [List.append_assoc] at hidx
            rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _),
              Nat.sub_self] at hidx
            change (liftSigma i')[(liftSigma i'').length]? = some Src8.d at hidx
            exact List.mem_of_getElem? hidx
          exact hd_not_lift i' hd
      have hsplit := List.append_inj (by simpa [List.append_assoc] using hi₀_eq) hlen
      have hi'_eq : i' = i'' := liftSigma_injective hsplit.1
      have hrep_eq : List.replicate (cliqueIndex {i}) Src8.c = List.replicate (cliqueIndex S) Src8.c :=
        List.cons.inj hsplit.2 |>.2
      have hS_eq : ({i} : Finset (List Bool)) = S := by
        apply cliqueIndex_injective
        have := congrArg List.length hrep_eq
        simpa [List.length_replicate] using this
      subst hi'_eq
      rw [← hS_eq, Finset.mem_singleton] at hi''
      exact hne hi''.symm
  have hinj_quot : Function.Injective (fun i : List Bool =>
      (⟨L.leftQuotient (p i), ⟨p i, rfl⟩⟩ : Set.range L.leftQuotient)) := by
    intro i₁ i₂ heq
    by_contra hne
    have hq_eq : L.leftQuotient (p i₁) = L.leftQuotient (p i₂) := congrArg Subtype.val heq
    have hmem1 : q i₁ ∈ L.leftQuotient (p i₁) := hpq_mem i₁
    rw [hq_eq] at hmem1
    exact hpq_not_mem hne hmem1
  have hfin_bool : Finite (List Bool) := Finite.of_injective _ hinj_quot
  exact not_finite (List Bool)

private theorem truncSourceCode_isCode (N : ℕ) : IsCode (truncSourceCode N) :=
  taggedSourceCode_isCode
    ((taggedITrunc_subset_taggedI N).trans taggedI_subset_unmarked)
    ((taggedJTrunc_subset_taggedJ N).trans taggedJ_subset_unmarked)
    (fun _ hu₁ _ hv₁ _ hu₂ _ hv₂ =>
      langMul_taggedJ_taggedI_unambiguous _ (taggedJTrunc_subset_taggedJ N hu₁)
        _ (taggedITrunc_subset_taggedI N hv₁)
        _ (taggedJTrunc_subset_taggedJ N hu₂)
        _ (taggedITrunc_subset_taggedI N hv₂))

theorem truncBinaryCode_isCode (N : ℕ) : IsCode (truncBinaryCode N) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ hnil
    have hne : w ≠ [] := (truncSourceCode_isCode N).ne_nil hw
    exact hne (hMap_injective (by simpa [hMap_nil] using hnil))
  · intro bs₁ bs₂ hbs₁ hbs₂ heq
    have hex : ∀ bs : List (List Bin), (∀ b ∈ bs, b ∈ truncBinaryCode N) →
        ∃ ws : List (List Src8), (∀ w ∈ ws, w ∈ truncSourceCode N) ∧ ws.map hMap = bs := by
      intro bs hbs
      induction bs with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons b bs' ih =>
        obtain ⟨w, hw, rfl⟩ := hbs b (by simp)
        obtain ⟨ws', hws', hmap'⟩ := ih (fun x hx => hbs x (by simp [hx]))
        exact ⟨w :: ws', fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hw
          · exact hws' x hx, by simp [hmap']⟩
    obtain ⟨ws₁, hws₁, rfl⟩ := hex bs₁ hbs₁
    obtain ⟨ws₂, hws₂, rfl⟩ := hex bs₂ hbs₂
    have hflat_hom : ∀ ws : List (List Src8), (ws.map hMap).flatten = hMap ws.flatten := by
      intro ws
      induction ws with
      | nil => simp [hMap_nil]
      | cons w ws' ih => simp [hMap_append, ih]
    rw [hflat_hom ws₁, hflat_hom ws₂] at heq
    have hws_eq : ws₁ = ws₂ :=
      (truncSourceCode_isCode N).unique hws₁ hws₂ (hMap_injective heq)
    rw [hws_eq]

theorem truncBinaryCode_isMaximalCode (N : ℕ) : IsMaximalCode (truncBinaryCode N) :=
  taggedBinaryCode_isMaximalCode (Or.inl rfl) (Or.inl rfl) (truncBinaryCode_isCode N)

theorem truncBinaryCode_isRegular (N : ℕ) : Language.IsRegular (truncBinaryCode N) := by
  have hI_fin : (taggedITrunc N).Finite := by
    have hwords_fin : {x : List Bool | x.length ≤ N + 1}.Finite := by
      have hsub : {x : List Bool | x.length ≤ N + 1} ⊆
          (⋃ k ∈ Finset.range (N + 2), Set.range (List.ofFn : (Fin k → Bool) → List Bool)) := by
        intro x hx
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_range, exists_prop]
        exact ⟨x.length, Nat.lt_succ_of_le hx, fun i => x[i.1], by simp [List.ofFn_getElem]⟩
      refine Set.Finite.subset ?_ hsub
      refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
      exact Set.finite_range _
    let U : Finset (List Bool) := hwords_fin.toFinset
    have hsub : taggedITrunc N ⊆
        insert [] (⋃ S ∈ U.powerset, ⋃ i ∈ S,
          {liftSigma i ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c}) := by
      rintro w (rfl | ⟨S, i, _, hlen, hi, rfl⟩)
      · exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ ?_
        have hSU : S ∈ U.powerset := Finset.mem_powerset.mpr fun x hx =>
          hwords_fin.mem_toFinset.mpr (hlen x hx)
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
        exact ⟨S, hSU, i, hi, rfl⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.insert _ ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun S _ => ?_
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ => Set.finite_singleton _
  have hJ_fin : (taggedJTrunc N).Finite := by
    have hwords_fin : {x : List Bool | x.length ≤ N + 1}.Finite := by
      have hsub : {x : List Bool | x.length ≤ N + 1} ⊆
          (⋃ k ∈ Finset.range (N + 2), Set.range (List.ofFn : (Fin k → Bool) → List Bool)) := by
        intro x hx
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_range, exists_prop]
        exact ⟨x.length, Nat.lt_succ_of_le hx, fun i => x[i.1], by simp [List.ofFn_getElem]⟩
      refine Set.Finite.subset ?_ hsub
      refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
      exact Set.finite_range _
    let U : Finset (List Bool) := hwords_fin.toFinset
    have hsub : taggedJTrunc N ⊆
        insert [] (⋃ T ∈ U.powerset, ⋃ j ∈ T,
          {List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma j}) := by
      rintro w (rfl | ⟨T, j, _, hlen, hj, rfl⟩)
      · exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ ?_
        have hTU : T ∈ U.powerset := Finset.mem_powerset.mpr fun y hy =>
          hwords_fin.mem_toFinset.mpr (hlen y hy)
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
        exact ⟨T, hTU, j, hj, rfl⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.insert _ ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun T _ => ?_
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ => Set.finite_singleton _
  have hI_reg : Language.IsRegular (taggedITrunc N) := isRegular_finite hI_fin
  have hJ_reg : Language.IsRegular (taggedJTrunc N) := isRegular_finite hJ_fin
  have hUnm_reg : Language.IsRegular UnmarkedWords := by
    refine ⟨Bool, inferInstance,
      ⟨fun s x => s && isUnmarkedLetter x, true, {true}⟩, ?_⟩
    ext w
    have hfold : ∀ s : Bool, ∀ l : List Src8,
        List.foldl (fun s x => s && isUnmarkedLetter x) s l = true ↔
          s = true ∧ ∀ x ∈ l, isUnmarkedLetter x = true := by
      intro s l
      induction l generalizing s with
      | nil => simp
      | cons ch l ih =>
        simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
        tauto
    change (List.foldl (fun s x => s && isUnmarkedLetter x) true w ∈ ({true} : Set Bool)) ↔
      w ∈ UnmarkedWords
    simpa [UnmarkedWords] using hfold true w
  have hsrc_reg : Language.IsRegular (truncSourceCode N) := by
    unfold truncSourceCode taggedSourceCode interiorGap
    exact isRegular_langMul hI_reg
      (isRegular_langMul (isRegular_singleton [Src8.a])
        (isRegular_langMul
          (isRegular_wordMonoid
            (isRegular_langMul (isRegular_sdiff hUnm_reg (isRegular_langMul hJ_reg hI_reg))
              (isRegular_singleton [Src8.a])))
          hJ_reg))
  rcases hsrc_reg with ⟨σ, hfin, M, hM⟩
  let stepD : (σ × Fin 7) → Bin → Option (σ × Fin 7) := fun ⟨s, k⟩ b =>
    match b with
    | false =>
      match k.1 with
      | 0 => some (M.step s .b0, 0)
      | 1 => some (M.step s .b1, 0)
      | 2 => some (M.step s .c, 0)
      | 3 => some (M.step s .d, 0)
      | 4 => some (M.step s .e, 0)
      | 5 => some (M.step s .f, 0)
      | 6 => some (M.step s .a, 0)
      | _ => none
    | true =>
      if h : k.1 < 6 then some (s, ⟨k.1 + 1, by omega⟩)
      else some (M.step s .g, 0)
  let D : DFA Bin (Option (σ × Fin 7)) :=
    { step := fun st b => st.bind (fun sk => stepD sk b)
      start := some (M.start, 0)
      accept := {some (s, 0) | s ∈ M.accept} }
  refine ⟨Option (σ × Fin 7), inferInstance, D, ?_⟩
  have htoken : ∀ (s : σ) (ch : Src8),
      D.evalFrom (some (s, 0)) (hDict ch) = some (M.step s ch, 0) := by
    intro s ch
    cases ch <;> rfl
  have heval_hMap : ∀ (u : List Src8) (s : σ),
      D.evalFrom (some (s, 0)) (hMap u) = some (M.evalFrom s u, 0) := by
    intro u
    induction u with
    | nil => intro s; rfl
    | cons ch u ih =>
      intro s
      rw [show hMap (ch :: u) = hDict ch ++ hMap u by rfl, DFA.evalFrom_of_append, htoken, ih]
      rfl
  have hback : ∀ (w : List Bin) (s : σ) (k : Fin 7),
      D.evalFrom (some (s, k)) w ∈ D.accept →
        ∃ u : List Src8, hMap u = (List.replicate k.1 true) ++ w ∧
          M.evalFrom s u ∈ M.accept := by
    intro w
    induction w with
    | nil =>
      intro s k h
      simp only [DFA.evalFrom_nil, D, Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨s', hs', rfl, hk0⟩
      have hk : k.1 = 0 := by simpa using congrArg Fin.val hk0.symm
      exact ⟨[], by simp [hk, hMap_nil], hs'⟩
    | cons b bs ih =>
      intro s k h
      simp only [DFA.evalFrom_cons] at h
      cases b with
      | false =>
        have hcase : ∃ ch : Src8, stepD (s, k) false = some (M.step s ch, 0) ∧
            hDict ch = List.replicate k.1 true ++ [false] := by
          fin_cases k
          · exact ⟨.b0, rfl, rfl⟩
          · exact ⟨.b1, rfl, rfl⟩
          · exact ⟨.c, rfl, rfl⟩
          · exact ⟨.d, rfl, rfl⟩
          · exact ⟨.e, rfl, rfl⟩
          · exact ⟨.f, rfl, rfl⟩
          · exact ⟨.a, rfl, rfl⟩
        rcases hcase with ⟨ch, hstep, hdict_ch⟩
        have hstep' : D.step (some (s, k)) false = some (M.step s ch, 0) := hstep
        rw [hstep'] at h
        obtain ⟨u, hu, hacc⟩ := ih (M.step s ch) 0 h
        refine ⟨ch :: u, ?_, ?_⟩
        · rw [show hMap (ch :: u) = hDict ch ++ hMap u by rfl, hdict_ch]
          simp only [Fin.val_zero, List.replicate_zero, List.nil_append] at hu
          rw [hu, List.append_assoc]
          rfl
        · simpa [DFA.evalFrom_cons] using hacc
      | true =>
        by_cases hk : k.1 < 6
        · have hstep' : D.step (some (s, k)) true = some (s, ⟨k.1 + 1, by omega⟩) := by
            simp [D, stepD, hk]
          rw [hstep'] at h
          obtain ⟨u, hu, hacc⟩ := ih s ⟨k.1 + 1, by omega⟩ h
          refine ⟨u, ?_, hacc⟩
          simpa [List.replicate_succ', List.append_assoc] using hu
        · have hk6 : k.1 = 6 := by omega
          have hstep' : D.step (some (s, k)) true = some (M.step s .g, 0) := by
            simp [D, stepD, hk]
          rw [hstep'] at h
          obtain ⟨u, hu, hacc⟩ := ih (M.step s .g) 0 h
          refine ⟨.g :: u, ?_, ?_⟩
          · rw [show hMap (.g :: u) = hDict .g ++ hMap u by rfl]
            simp only [Fin.val_zero, List.replicate_zero, List.nil_append] at hu
            rw [hu, hk6]
            rfl
          · simpa [DFA.evalFrom_cons] using hacc
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  constructor
  · intro hw
    obtain ⟨u, hu, hacc⟩ := hback w M.start 0 hw
    refine ⟨u, ?_, hu⟩
    rw [← hM]
    exact hacc
  · rintro ⟨u, hu, rfl⟩
    rw [heval_hMap u M.start]
    refine ⟨M.evalFrom M.start u, ?_, rfl⟩
    rw [← hM] at hu
    exact hu

end CodeProperties

section ForcedBoundaryAndSlice

/-- Normalized complex factorization of a binary code `W`:
`W - 1 = P * (A - 1) * Q` with bounded thin complex factors and `P [] = Q [] = 1`. -/
structure BoundedThinComplexFactors (W : Set (List Bin)) where
  P : WordSeries Bin ℂ
  Q : WordSeries Bin ℂ
  P_bound : ℝ
  Q_bound : ℝ
  P_bound_nonneg : 0 ≤ P_bound
  Q_bound_nonneg : 0 ≤ Q_bound
  P_le : ∀ w : List Bin, ‖P w‖ ≤ P_bound
  Q_le : ∀ w : List Bin, ‖Q w‖ ≤ Q_bound
  P_omitted : List Bin
  Q_omitted : List Bin
  P_omitted_ne_nil : P_omitted ≠ []
  Q_omitted_ne_nil : Q_omitted ≠ []
  P_thin : ∀ w ∈ wsSupport P, ¬ IsFactor P_omitted w
  Q_thin : ∀ w ∈ wsSupport Q, ¬ IsFactor Q_omitted w
  P_nil : P [] = 1
  Q_nil : Q [] = 1
  factor_eq : wsSub (wsChar W) wsOne = wsMul (wsMul P (wsSub (wsAlpha Bin) wsOne)) Q

theorem exists_normalized_factors_of_exists
    {W : Set (List Bin)} (hW : ∀ x ∈ W, x ≠ [])
    (hex : ∃ P' Q' : WordSeries Bin ℂ,
      IsBoundedComplex P' ∧ IsBoundedComplex Q' ∧
      IsThin (wsSupport P') ∧ IsThin (wsSupport Q') ∧
      wsSub (wsChar W) wsOne = wsMul (wsMul P' (wsSub (wsAlpha Bin) wsOne)) Q') :
    Nonempty (BoundedThinComplexFactors W) := by
  rcases hex with ⟨P', Q', hPb, hQb, hPt, hQt, hfac⟩
  rcases hPb with ⟨M_P, hM_P⟩
  rcases hQb with ⟨M_Q, hM_Q⟩
  rcases hPt with ⟨u_P, hu_P_ne, hu_P⟩
  rcases hQt with ⟨u_Q, hu_Q_ne, hu_Q⟩
  have hnil_not_mem : [] ∉ W := fun h => hW [] h rfl
  have h0 : (-1 : ℂ) = P' [] * (-1 : ℂ) * Q' [] := by
    have h := congrFun hfac []
    simpa [wsSub_apply, wsChar_not_mem hnil_not_mem, wsOne_nil, wsMul_nil, wsAlpha_apply] using h
  have hPQ : P' [] * Q' [] = 1 := by
    calc P' [] * Q' [] = -(P' [] * (-1 : ℂ) * Q' []) := by ring
      _ = -(-1 : ℂ) := by rw [← h0]
      _ = 1 := by ring
  have hP0_ne : P' [] ≠ 0 := by
    intro hp0
    rw [hp0, zero_mul] at hPQ
    exact zero_ne_one hPQ
  have hQ0_ne : Q' [] ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hPQ
    exact zero_ne_one hPQ
  let cP : ℂ := (P' [])⁻¹
  let cQ : ℂ := (Q' [])⁻¹
  have hcPQ : cP * cQ = 1 := by
    dsimp [cP, cQ]
    rw [← mul_inv, hPQ, inv_one]
  let P : WordSeries Bin ℂ := fun w => cP * P' w
  let Q : WordSeries Bin ℂ := fun w => cQ * Q' w
  have hP_nonneg : 0 ≤ ‖cP‖ * |M_P| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have hQ_nonneg : 0 ≤ ‖cQ‖ * |M_Q| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
  refine ⟨⟨P, Q, ‖cP‖ * |M_P|, ‖cQ‖ * |M_Q|, hP_nonneg, hQ_nonneg, ?_, ?_,
    u_P, u_Q, hu_P_ne, hu_Q_ne, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w
    dsimp [P]
    rw [Complex.norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM_P w).trans (le_abs_self _)) (norm_nonneg _)
  · intro w
    dsimp [Q]
    rw [Complex.norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM_Q w).trans (le_abs_self _)) (norm_nonneg _)
  · intro w hw
    apply hu_P w
    intro h0'
    apply hw
    simp [P, h0']
  · intro w hw
    apply hu_Q w
    intro h0'
    apply hw
    simp [Q, h0']
  · dsimp [P, cP]
    exact inv_mul_cancel₀ hP0_ne
  · dsimp [Q, cQ]
    exact inv_mul_cancel₀ hQ0_ne
  · ext w
    have hws := congrFun hfac w
    rw [hws]
    simp only [wsMul_apply, wsSub_apply, P, Q]
    have hsum : ∀ u : List Bin,
        (∑ i : Fin (u.length + 1),
          (cP * P' (u.take i)) * (wsAlpha Bin (u.drop i) - wsOne (u.drop i))) =
        cP * (∑ i : Fin (u.length + 1),
          P' (u.take i) * (wsAlpha Bin (u.drop i) - wsOne (u.drop i))) := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    symm
    calc ∑ i : Fin (w.length + 1),
        (∑ j : Fin ((w.take i).length + 1),
          (cP * P' ((w.take i).take j)) *
            (wsAlpha Bin ((w.take i).drop j) - wsOne ((w.take i).drop j))) *
          (cQ * Q' (w.drop i))
        = ∑ i : Fin (w.length + 1),
            (cP * cQ) * ((∑ j : Fin ((w.take i).length + 1),
              P' ((w.take i).take j) *
                (wsAlpha Bin ((w.take i).drop j) - wsOne ((w.take i).drop j))) *
              Q' (w.drop i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsum (w.take i)]
          ring
      _ = ∑ i : Fin (w.length + 1),
            (∑ j : Fin ((w.take i).length + 1),
              P' ((w.take i).take j) *
                (wsAlpha Bin ((w.take i).drop j) - wsOne ((w.take i).drop j))) *
              Q' (w.drop i) := by
          simp_rw [hcPQ, one_mul]

/-- Combined pad norm error constants `D_Q` and `D_P` from Section 4 (p. 4):
`D_Q = |c₀| + (|s| + 1) * ‖Q‖_∞` and `D_P = |c₀⁻¹| + (|t| + 1) * ‖P‖_∞`.
Notice that `(|s| + 1) ≤ (L_Q + 1 + |h(a u_Q?)|)` and `D_Q = O((L_Q + 1) ‖Q‖_∞)` since
`|c₀| ≤ (L_Q + |h(a b0 a)| + 1) ‖Q‖_∞` (by evaluating at `x = []`!). -/
noncomputable def padErrorQ (c₀ : ℂ) (s : List Bin) (Q_bound : ℝ) : ℝ :=
  ‖c₀‖ + ((s.length + 1 : ℕ) : ℝ) * Q_bound

noncomputable def padErrorP (c₀ : ℂ) (t : List Bin) (P_bound : ℝ) : ℝ :=
  ‖c₀⁻¹‖ + ((t.length + 1 : ℕ) : ℝ) * P_bound

/-- Section 4 forced-boundary identity and clique subsum bounds (pp. 4–5):
For any tagged code `W = hMap '' taggedSourceCode I J` satisfying the hypotheses (`I, J ⊆ B*`,
`[] ∈ I, [] ∈ J`, and `W` a code) and any normalized bounded thin complex factorization `F` of `W`,
there exist fixed reset/context words `s, t : List Bin` (with `|s| = O(L_Q + 1)` and
`|t| = O(L_P + 1)` where `L_Q, L_P` are the lengths of `F.Q_omitted, F.P_omitted`) and a nonzero
constant `c₀ : ℂ` such that `(Q * W*)[x ++ s] * (W* * P)[t ++ y] = 1` for all `x, y : List Bin`.
Below `V0, V1, U0` are the slice coefficient restrictions along `Σ = {b0, b1}` from Section 5. -/
private theorem wsMul_left_cancel_of_ne_zero {A : Type*}
    {G H₁ H₂ : WordSeries A ℂ} (hG0 : G [] ≠ 0)
    (heq : wsMul G H₁ = wsMul G H₂) :
    H₁ = H₂ := by
  funext w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    have hw := congrFun heq w
    rw [wsMul_apply, wsMul_apply,
      Fin.sum_univ_eq_sum_range (fun i => G (w.take i) * H₁ (w.drop i)),
      Fin.sum_univ_eq_sum_range (fun i => G (w.take i) * H₂ (w.drop i)),
      Finset.sum_range_succ', Finset.sum_range_succ'] at hw
    simp only [List.take_zero, List.drop_zero] at hw
    have htail : (∑ i ∈ Finset.range w.length, G (w.take (i + 1)) * H₁ (w.drop (i + 1))) =
        ∑ i ∈ Finset.range w.length, G (w.take (i + 1)) * H₂ (w.drop (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < w.length := Finset.mem_range.mp hi
      have hlt : (w.drop (i + 1)).length < w.length := by
        rw [List.length_drop]
        omega
      rw [ih (w.drop (i + 1)).length hlt (w.drop (i + 1)) rfl]
    rw [htail] at hw
    have hmul : G [] * H₁ w = G [] * H₂ w := add_left_cancel hw
    exact mul_left_cancel₀ hG0 hmul

private theorem wsChar_univ_eq_Q_mul_Wstar_mul_P
    {W : Set (List Bin)} (hW : IsCode W) (F : BoundedThinComplexFactors W) :
    (wsChar (Set.univ : Set (List Bin)) : WordSeries Bin ℂ) =
      wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P := by
  let U : WordSeries Bin ℂ := wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P
  have h1subW : wsSub wsOne (wsChar W) =
      wsMul (wsMul F.P (wsSub wsOne (wsAlpha Bin))) F.Q := by
    calc
      wsSub wsOne (wsChar W) = wsNeg (wsSub (wsChar W) wsOne) := by
        funext u
        simp [wsNeg_apply, wsSub_apply]
      _ = wsNeg (wsMul (wsMul F.P (wsSub (wsAlpha Bin) wsOne)) F.Q) :=
        congrArg wsNeg F.factor_eq
      _ = wsMul (wsMul F.P (wsSub wsOne (wsAlpha Bin))) F.Q := by
        rw [← neg_wsMul, ← wsMul_neg]
        congr 2
        funext u
        simp [wsNeg_apply, wsSub_apply]
  have hPU : wsMul F.P (wsMul (wsSub wsOne (wsAlpha Bin)) U) = wsMul F.P wsOne := by
    calc
      wsMul F.P (wsMul (wsSub wsOne (wsAlpha Bin)) U)
          = wsMul (wsMul F.P (wsSub wsOne (wsAlpha Bin)))
              (wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P) := (wsMul_assoc _ _ _).symm
      _ = wsMul (wsMul (wsMul F.P (wsSub wsOne (wsAlpha Bin))) F.Q)
            (wsMul (wsChar (WordMonoid W)) F.P) := by
          rw [wsMul_assoc (wsMul F.P (wsSub wsOne (wsAlpha Bin))) F.Q
            (wsMul (wsChar (WordMonoid W)) F.P), wsMul_assoc F.Q (wsChar (WordMonoid W)) F.P]
      _ = wsMul (wsSub wsOne (wsChar W)) (wsMul (wsChar (WordMonoid W)) F.P) := by rw [← h1subW]
      _ = wsMul (wsMul (wsSub wsOne (wsChar W)) (wsChar (WordMonoid W))) F.P :=
          (wsMul_assoc _ _ _).symm
      _ = wsMul wsOne F.P := by rw [wsOne_sub_wsChar_wsMul_wordMonoid hW]
      _ = F.P := one_wsMul F.P
      _ = wsMul F.P wsOne := (wsMul_one F.P).symm
  have hP0 : F.P [] ≠ 0 := by rw [F.P_nil]; exact one_ne_zero
  have h1AU : wsMul (wsSub wsOne (wsAlpha Bin)) U = wsOne :=
    wsMul_left_cancel_of_ne_zero hP0 hPU
  have h1A_univ :
      wsMul (wsSub wsOne (wsAlpha Bin)) (wsChar (Set.univ : Set (List Bin)) : WordSeries Bin ℂ) =
        wsOne := by
    rw [sub_wsMul, one_wsMul]
    funext w
    rw [wsSub_apply, wsAlpha_wsMul_apply]
    cases w <;> simp
  have h1A0 : (wsSub wsOne (wsAlpha Bin) : WordSeries Bin ℂ) [] ≠ 0 := by
    simp [wsSub_apply, wsOne_nil, wsAlpha_apply]
  exact wsMul_left_cancel_of_ne_zero h1A0 (h1A_univ.trans h1AU.symm)

private theorem taggedSourceCode_mem_has_a {I J : Set (List Src8)} :
    ∀ w ∈ taggedSourceCode I J, Src8.a ∈ w := by
  rintro w ⟨i, _, _, ⟨_, rfl, _, ⟨m, _, j, _, rfl⟩, rfl⟩, rfl⟩
  simp

private theorem hDict_a_factor_of_mem_taggedBinaryCode {I J : Set (List Src8)} :
    ∀ w ∈ hMap '' taggedSourceCode I J, IsFactor (hDict .a) w := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, s, hps⟩ := List.append_of_mem (taggedSourceCode_mem_has_a w hw)
  have hw_eq : w = p ++ [Src8.a] ++ s := by simpa [List.append_assoc] using hps
  rw [hw_eq, hMap_append, hMap_append]
  exact ⟨hMap p, hMap s, by simp [hMap, extendHom]⟩

private theorem not_isFactor_hDict_a_hMap_liftSigma (x : List Bool) :
    ¬ IsFactor (hDict .a) (hMap (liftSigma x)) := by
  have hno_tt : ∀ u : List Bool, ¬ IsFactor [true, true] (hMap (liftSigma u)) := by
    intro u ⟨p, s, hps⟩
    induction u generalizing p with
    | nil =>
      simp [liftSigma, hMap_nil] at hps
    | cons b u ih =>
      rw [show hMap (liftSigma (b :: u)) = hDict (sigmaToSrc8 b) ++ hMap (liftSigma u) by rfl] at hps
      cases b
      · cases p with
        | nil =>
          simp [sigmaToSrc8, hDict] at hps
        | cons b0 p' =>
          simp only [sigmaToSrc8, hDict, List.cons_append, List.cons.injEq] at hps
          exact ih p' (by simpa [List.append_assoc] using hps.2)
      · cases p with
        | nil =>
          simp [sigmaToSrc8, hDict] at hps
        | cons b0 p' =>
          cases p' with
          | nil =>
            simp [sigmaToSrc8, hDict] at hps
          | cons b1 p'' =>
            simp only [sigmaToSrc8, hDict, List.cons_append, List.cons.injEq] at hps
            exact ih p'' (by simpa [List.append_assoc] using hps.2.2)
  intro hfac
  have htt : IsFactor [true, true] (hDict .a) :=
    ⟨[], [true, true, true, true, false], rfl⟩
  exact hno_tt x (htt.trans hfac)

private theorem hMap_liftSigma_split_at (w : List Bool) (i : ℕ) (hi : i ≤ (hMap (liftSigma w)).length) :
    (∃ k : Fin (w.length + 1),
      (hMap (liftSigma w)).take i = hMap (liftSigma (w.take k)) ∧
      (hMap (liftSigma w)).drop i = hMap (liftSigma (w.drop k))) ∨
    (∃ k : Fin w.length, w[k] = true ∧
      (hMap (liftSigma w)).take i = hMap (liftSigma (w.take k)) ++ [true] ∧
      (hMap (liftSigma w)).drop i = hMap (liftSigma (false :: w.drop (k.val + 1)))) := by
  induction w generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa [liftSigma, hMap_nil] using hi
    subst hi0
    left
    exact ⟨0, by simp [hMap_nil], by simp [hMap_nil]⟩
  | cons b u ih =>
    have hstep : hMap (liftSigma (b :: u)) = hDict (sigmaToSrc8 b) ++ hMap (liftSigma u) := rfl
    cases b
    · simp only [sigmaToSrc8, hDict, List.singleton_append] at hstep
      cases i with
      | zero =>
        left
        exact ⟨0, by simp [hMap_nil], by simp⟩
      | succ i' =>
        have hi' : i' ≤ (hMap (liftSigma u)).length := by
          rw [hstep, List.length_cons] at hi
          omega
        rcases ih i' hi' with ⟨k, ht, hd⟩ | ⟨k, hk_true, ht, hd⟩
        · left
          refine ⟨k.succ, ?_, ?_⟩
          · rw [hstep, List.take_succ_cons, Fin.val_succ, List.take_succ_cons]
            change false :: (hMap (liftSigma u)).take i' = hMap (liftSigma (false :: u.take k))
            rw [ht]
            rfl
          · rw [hstep, List.drop_succ_cons, Fin.val_succ, List.drop_succ_cons, hd]
        · right
          refine ⟨k.succ, hk_true, ?_, ?_⟩
          · rw [hstep, List.take_succ_cons, Fin.val_succ, List.take_succ_cons]
            change false :: (hMap (liftSigma u)).take i' =
              hMap (liftSigma (false :: u.take k)) ++ [true]
            rw [ht]
            rfl
          · rw [hstep, List.drop_succ_cons, Fin.val_succ, List.drop_succ_cons, hd]
    · simp only [sigmaToSrc8, hDict, List.cons_append, List.nil_append] at hstep
      cases i with
      | zero =>
        left
        exact ⟨0, by simp [hMap_nil], by simp⟩
      | succ i' =>
        cases i' with
        | zero =>
          right
          refine ⟨0, rfl, ?_, ?_⟩
          · rw [hstep]
            simp [hMap_nil]
          · rw [hstep]
            simp [liftSigma, hMap, extendHom, sigmaToSrc8, hDict]
        | succ i'' =>
          have hi'' : i'' ≤ (hMap (liftSigma u)).length := by
            rw [hstep, List.length_cons, List.length_cons] at hi
            omega
          rcases ih i'' hi'' with ⟨k, ht, hd⟩ | ⟨k, hk_true, ht, hd⟩
          · left
            refine ⟨k.succ, ?_, ?_⟩
            · rw [hstep, List.take_succ_cons, List.take_succ_cons, Fin.val_succ, List.take_succ_cons]
              change true :: false :: (hMap (liftSigma u)).take i'' =
                hMap (liftSigma (true :: u.take k))
              rw [ht]
              rfl
            · rw [hstep, List.drop_succ_cons, List.drop_succ_cons, Fin.val_succ, List.drop_succ_cons, hd]
          · right
            refine ⟨k.succ, hk_true, ?_, ?_⟩
            · rw [hstep, List.take_succ_cons, List.take_succ_cons, Fin.val_succ, List.take_succ_cons]
              change true :: false :: (hMap (liftSigma u)).take i'' =
                hMap (liftSigma (true :: u.take k)) ++ [true]
              rw [ht]
              rfl
            · rw [hstep, List.drop_succ_cons, List.drop_succ_cons, Fin.val_succ, List.drop_succ_cons, hd]

private theorem hMap_liftSigma_split_inj_aligned (w : List Bool) {k₁ k₂ : Fin (w.length + 1)}
    (h : hMap (liftSigma (w.take k₁)) = hMap (liftSigma (w.take k₂))) : k₁ = k₂ := by
  have h1 : liftSigma (w.take k₁) = liftSigma (w.take k₂) := hMap_injective h
  have h2 : w.take k₁ = w.take k₂ := liftSigma_injective h1
  have hlen := congrArg List.length h2
  rw [List.length_take_of_le (Nat.lt_succ_iff.mp k₁.2),
    List.length_take_of_le (Nat.lt_succ_iff.mp k₂.2)] at hlen
  exact Fin.ext hlen

private theorem hMap_liftSigma_split_inj_unaligned (w : List Bool) {k₁ k₂ : Fin w.length}
    (h : hMap (liftSigma (w.take k₁)) ++ [true] = hMap (liftSigma (w.take k₂)) ++ [true]) :
    k₁ = k₂ := by
  have h0 := List.append_cancel_right h
  have h1 : liftSigma (w.take k₁) = liftSigma (w.take k₂) := hMap_injective h0
  have h2 : w.take k₁ = w.take k₂ := liftSigma_injective h1
  have hlen := congrArg List.length h2
  rw [List.length_take_of_le (le_of_lt k₁.2), List.length_take_of_le (le_of_lt k₂.2)] at hlen
  exact Fin.ext hlen

private theorem hMap_liftSigma_aligned_ne_unaligned (w : List Bool)
    (k₁ : Fin (w.length + 1)) (k₂ : Fin w.length) :
    hMap (liftSigma (w.take k₁)) ≠ hMap (liftSigma (w.take k₂)) ++ [true] := by
  intro heq
  have hlast1 : ∀ u : List Bool, (hMap (liftSigma u)).getLast? ≠ some true := by
    intro u
    induction u with
    | nil => simp [liftSigma, hMap_nil]
    | cons b u ih =>
      rw [show hMap (liftSigma (b :: u)) = hDict (sigmaToSrc8 b) ++ hMap (liftSigma u) by rfl]
      by_cases hu : hMap (liftSigma u) = []
      · rw [hu, List.append_nil]
        cases b <;> simp [sigmaToSrc8, hDict]
      · rw [List.getLast?_append_of_ne_nil _ hu]
        exact ih
  have hlast2 : (hMap (liftSigma (w.take k₂)) ++ [true]).getLast? = some true := by simp
  rw [← heq] at hlast2
  exact hlast1 (w.take k₁) hlast2

private theorem slice_equation_gen
    {W : Set (List Bin)} (hW : IsCode W) (hWa : ∀ z ∈ W, IsFactor (hDict .a) z)
    (F : BoundedThinComplexFactors W) (w : List Bool) :
    (1 : ℂ) =
      (∑ k : Fin (w.length + 1),
        F.Q (hMap (liftSigma (w.take k))) * F.P (hMap (liftSigma (w.drop k)))) +
      (∑ k : Fin w.length,
        if w[k] = true then
          F.Q (hMap (liftSigma (w.take k)) ++ [true]) *
            F.P (hMap (liftSigma (false :: w.drop (k.val + 1))))
        else 0) := by
  let x := hMap (liftSigma w)
  have h1 : (1 : ℂ) = wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P x := by
    have hu := congrFun (wsChar_univ_eq_Q_mul_Wstar_mul_P hW F) x
    simpa [wsChar_mem (Set.mem_univ x)] using hu
  have hno_Wstar : ∀ {u : List Bin}, IsFactor u x → u ∈ WordMonoid W → u = [] := by
    intro u hu ⟨ws, hws, hflat⟩
    cases ws with
    | nil => simpa using hflat.symm
    | cons z zs =>
      exfalso
      have hfac_z : IsFactor z u := ⟨[], zs.flatten, by simpa using hflat⟩
      have hfac_a : IsFactor (hDict .a) x :=
        (hWa z (hws z (by simp))).trans (hfac_z.trans hu)
      exact not_isFactor_hDict_a_hMap_liftSigma w hfac_a
  have hQP_eq : wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P x =
      ∑ i : Fin (x.length + 1), F.Q (x.take i) * F.P (x.drop i) := by
    rw [wsMul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : wsMul F.Q (wsChar (WordMonoid W)) (x.take i) = F.Q (x.take i) := by
      rw [wsMul_apply]
      let idxLast : Fin ((x.take i).length + 1) := Fin.last (x.take i).length
      have hsingle : (∑ j : Fin ((x.take i).length + 1),
          F.Q ((x.take i).take j) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((x.take i).drop j)) =
          F.Q ((x.take i).take idxLast) *
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((x.take i).drop idxLast) := by
        refine Finset.sum_eq_single idxLast (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)
        by_cases hmem : (x.take i).drop j ∈ WordMonoid W
        · exfalso
          have hfac : IsFactor ((x.take i).drop j) x :=
            (isFactor_of_suffix ⟨(x.take i).take j, List.take_append_drop _ _⟩).trans
              (isFactor_of_prefix ⟨x.drop i, List.take_append_drop _ _⟩)
          have hnil := hno_Wstar hfac hmem
          have hlen0 := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at hlen0
          apply hj
          ext
          simp only [idxLast, Fin.val_last]
          omega
        · rw [wsChar_not_mem hmem, mul_zero]
      rw [hsingle]
      have ht_last : (x.take i).take idxLast = x.take i := by simp [idxLast]
      have hd_last : (x.take i).drop idxLast = [] := by simp [idxLast]
      rw [ht_last, hd_last, wsChar_mem (nil_mem_wordMonoid W), mul_one]
    rw [hinner]
  rw [hQP_eq] at h1
  let toSum : Fin (x.length + 1) → Fin (w.length + 1) ⊕ {k : Fin w.length // w[k] = true} :=
    fun i =>
      if h : ∃ k : Fin (w.length + 1), x.take i = hMap (liftSigma (w.take k)) then
        Sum.inl (Classical.choose h)
      else
        let h2 : ∃ k : Fin w.length, w[k] = true ∧
            x.take i = hMap (liftSigma (w.take k)) ++ [true] := by
          rcases hMap_liftSigma_split_at w i (Nat.lt_succ_iff.mp i.2) with ⟨k, ht, _⟩ | ⟨k, hk, ht, _⟩
          · exact absurd ⟨k, ht⟩ h
          · exact ⟨k, hk, ht⟩
        Sum.inr ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩
  let lenInl : Fin (w.length + 1) → Fin (x.length + 1) := fun k =>
    ⟨(hMap (liftSigma (w.take k))).length, by
      have hp : hMap (liftSigma (w.take k)) <+: x :=
        ⟨hMap (liftSigma (w.drop k)), by
          change hMap (liftSigma (w.take k)) ++ hMap (liftSigma (w.drop k)) = hMap (liftSigma w)
          rw [← hMap_append, ← liftSigma_append, List.take_append_drop]⟩
      exact Nat.lt_succ_of_le hp.length_le⟩
  let lenInr : {k : Fin w.length // w[k] = true} → Fin (x.length + 1) := fun k =>
    ⟨(hMap (liftSigma (w.take k.1)) ++ [true]).length, by
      have hk_val : w.take (k.1.val + 1) = w.take k.1 ++ [true] := by
        have hts := List.take_succ_eq_append_getElem k.1.2
        have hkw : w[k.1.val] = true := k.2
        rw [hkw] at hts
        exact hts
      have hp : hMap (liftSigma (w.take k.1)) ++ [true] <+: x := by
        refine ⟨[false] ++ hMap (liftSigma (w.drop (k.1.val + 1))), ?_⟩
        have hsplit : w = w.take k.1 ++ [true] ++ w.drop (k.1.val + 1) := by
          rw [← hk_val, List.take_append_drop]
        conv_rhs => rw [show x = hMap (liftSigma w) by rfl, hsplit]
        simp only [liftSigma_append, hMap_append, List.append_assoc]
        rfl
      exact Nat.lt_succ_of_le hp.length_le⟩
  let e : Fin (x.length + 1) ≃ Fin (w.length + 1) ⊕ {k : Fin w.length // w[k] = true} :=
    { toFun := toSum
      invFun := Sum.elim lenInl lenInr
      left_inv := fun i => by
        dsimp [toSum]
        by_cases h : ∃ k : Fin (w.length + 1), x.take i = hMap (liftSigma (w.take k))
        · rw [dif_pos h, Sum.elim_inl]
          ext
          let k₀ : Fin (w.length + 1) := Classical.choose h
          have hk₀ : x.take i = hMap (liftSigma (w.take k₀)) := Classical.choose_spec h
          change (hMap (liftSigma (w.take k₀))).length = i.1
          rw [← hk₀, List.length_take_of_le (Nat.lt_succ_iff.mp i.2)]
        · rw [dif_neg h, Sum.elim_inr]
          have h2 : ∃ k : Fin w.length, w[k] = true ∧
              x.take i = hMap (liftSigma (w.take k)) ++ [true] := by
            rcases hMap_liftSigma_split_at w i (Nat.lt_succ_iff.mp i.2) with ⟨k, ht, _⟩ | ⟨k, hk, ht, _⟩
            · exact absurd ⟨k, ht⟩ h
            · exact ⟨k, hk, ht⟩
          ext
          let k₀ : Fin w.length := Classical.choose h2
          have hk₀ : x.take i = hMap (liftSigma (w.take k₀)) ++ [true] := (Classical.choose_spec h2).2
          change (hMap (liftSigma (w.take k₀)) ++ [true]).length = i.1
          rw [← hk₀, List.length_take_of_le (Nat.lt_succ_iff.mp i.2)]
      right_inv := fun s => by
        dsimp [toSum]
        rcases s with k | ⟨k, hk⟩
        · have hx_take : x.take (hMap (liftSigma (w.take k))).length =
              hMap (liftSigma (w.take k)) := by
            have hx_eq : hMap (liftSigma (w.take k)) ++ hMap (liftSigma (w.drop k)) = x := by
              change hMap (liftSigma (w.take k)) ++ hMap (liftSigma (w.drop k)) = hMap (liftSigma w)
              rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
            rw [← hx_eq]
            exact List.take_left
          have h : ∃ k' : Fin (w.length + 1),
              x.take (lenInl k).1 = hMap (liftSigma (w.take k')) := ⟨k, hx_take⟩
          change (if h : ∃ k' : Fin (w.length + 1),
              x.take (lenInl k).1 = hMap (liftSigma (w.take k')) then
            Sum.inl (Classical.choose h) else _) = Sum.inl k
          rw [dif_pos h]
          congr 1
          exact hMap_liftSigma_split_inj_aligned w ((Classical.choose_spec h).symm.trans hx_take)
        · have hx_take : x.take (hMap (liftSigma (w.take k)) ++ [true]).length =
              hMap (liftSigma (w.take k)) ++ [true] := by
            have hk_val : w.take (k.val + 1) = w.take k ++ [true] := by
              have hts := List.take_succ_eq_append_getElem k.2
              have hkw : w[k.val] = true := hk
              rw [hkw] at hts
              exact hts
            have hsplit : w = w.take k ++ [true] ++ w.drop (k.val + 1) := by
              rw [← hk_val, List.take_append_drop]
            have hx_eq : (hMap (liftSigma (w.take k)) ++ [true]) ++
                ([false] ++ hMap (liftSigma (w.drop (k.val + 1)))) = x := by
              change _ = hMap (liftSigma w)
              conv_rhs => rw [hsplit]
              simp only [liftSigma_append, hMap_append, List.append_assoc]
              rfl
            rw [← hx_eq]
            exact List.take_left
          have hnot : ¬ ∃ k' : Fin (w.length + 1),
              x.take (lenInr ⟨k, hk⟩).1 = hMap (liftSigma (w.take k')) := by
            rintro ⟨k', hk'⟩
            exact hMap_liftSigma_aligned_ne_unaligned w k' k (hk'.symm.trans hx_take)
          have h2 : ∃ k' : Fin w.length, w[k'] = true ∧
              x.take (lenInr ⟨k, hk⟩).1 = hMap (liftSigma (w.take k')) ++ [true] :=
            ⟨k, hk, hx_take⟩
          let k₀ : Fin w.length := Classical.choose h2
          change (if h : ∃ k' : Fin (w.length + 1),
              x.take (lenInr ⟨k, hk⟩).1 = hMap (liftSigma (w.take k')) then
            Sum.inl (Classical.choose h) else
            Sum.inr (⟨k₀, (Classical.choose_spec h2).1⟩ : {k : Fin w.length // w[k] = true})) =
              (Sum.inr ⟨k, hk⟩ : Fin (w.length + 1) ⊕ {k : Fin w.length // w[k] = true})
          rw [dif_neg hnot]
          congr 1
          ext1
          exact hMap_liftSigma_split_inj_unaligned w ((Classical.choose_spec h2).2.symm.trans hx_take) }
  rw [h1, ← e.symm.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hx_eq : hMap (liftSigma (w.take k)) ++ hMap (liftSigma (w.drop k)) = x := by
      change hMap (liftSigma (w.take k)) ++ hMap (liftSigma (w.drop k)) = hMap (liftSigma w)
      rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
    have ht : x.take (e.symm (Sum.inl k)) = hMap (liftSigma (w.take k)) := by
      change x.take (hMap (liftSigma (w.take k))).length = hMap (liftSigma (w.take k))
      rw [← hx_eq]
      exact List.take_left
    have hd : x.drop (e.symm (Sum.inl k)) = hMap (liftSigma (w.drop k)) := by
      change x.drop (hMap (liftSigma (w.take k))).length = hMap (liftSigma (w.drop k))
      rw [← hx_eq]
      exact List.drop_left
    rw [ht, hd]
  · have hsub_eq :
        (∑ k : {k : Fin w.length // w[k] = true},
          F.Q (x.take (e.symm (Sum.inr k))) * F.P (x.drop (e.symm (Sum.inr k)))) =
        ∑ k : {k : Fin w.length // w[k] = true},
          F.Q (hMap (liftSigma (w.take k.1)) ++ [true]) *
            F.P (hMap (liftSigma (false :: w.drop (k.1.val + 1)))) := by
      refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ => ?_
      have hk_val : w.take (k.val + 1) = w.take k ++ [true] := by
        have hts := List.take_succ_eq_append_getElem k.2
        have hkw : w[k.val] = true := hk
        rw [hkw] at hts
        exact hts
      have hsplit : w = w.take k ++ [true] ++ w.drop (k.val + 1) := by
        rw [← hk_val, List.take_append_drop]
      have hx_eq : (hMap (liftSigma (w.take k)) ++ [true]) ++
          ([false] ++ hMap (liftSigma (w.drop (k.val + 1)))) = x := by
        change _ = hMap (liftSigma w)
        conv_rhs => rw [hsplit]
        simp only [liftSigma_append, hMap_append, List.append_assoc]
        rfl
      have ht : x.take (e.symm (Sum.inr ⟨k, hk⟩)) = hMap (liftSigma (w.take k)) ++ [true] := by
        change x.take (hMap (liftSigma (w.take k)) ++ [true]).length =
          hMap (liftSigma (w.take k)) ++ [true]
        rw [← hx_eq]
        exact List.take_left
      have hd : x.drop (e.symm (Sum.inr ⟨k, hk⟩)) =
          hMap (liftSigma (false :: w.drop (k.val + 1))) := by
        change x.drop (hMap (liftSigma (w.take k)) ++ [true]).length =
          hMap (liftSigma (false :: w.drop (k.val + 1)))
        rw [← hx_eq, List.drop_left]
        rfl
      rw [ht, hd]
    rw [hsub_eq]
    symm
    let p : Fin w.length → Prop := fun k => w[k] = true
    have hfilt : (∑ k : Fin w.length, if w[k] = true then
          F.Q (hMap (liftSigma (w.take k)) ++ [true]) *
            F.P (hMap (liftSigma (false :: w.drop (k.val + 1))))
        else 0) =
        ∑ k ∈ (Finset.univ.filter p),
          F.Q (hMap (liftSigma (w.take k)) ++ [true]) *
            F.P (hMap (liftSigma (false :: w.drop (k.val + 1)))) :=
      (Finset.sum_filter _ _).symm
    rw [hfilt]
    exact Finset.sum_subtype (Finset.univ.filter p) (by simp [p])
      (fun k => F.Q (hMap (liftSigma (w.take k)) ++ [true]) *
        F.P (hMap (liftSigma (false :: w.drop (k.val + 1)))))

def V0 (F : BoundedThinComplexFactors endpointBinaryCode) (x : List Bool) : ℂ :=
  F.Q (hMap (liftSigma x))

def V1 (F : BoundedThinComplexFactors endpointBinaryCode) (x : List Bool) : ℂ :=
  F.Q (hMap (liftSigma x) ++ [true])

def U0 (F : BoundedThinComplexFactors endpointBinaryCode) (y : List Bool) : ℂ :=
  F.P (hMap (liftSigma y))

/-- **Section 5 slice equation (p. 5)**:
For any `w : List Bool` of length `n`,
`1 = ∑_{k = 0}^n V₀(w[:k]) * U₀(w[k:]) + ∑_{k < n, w[k] = true} V₁(w[:k]) * U₀(false :: w[k+1:])`. -/
theorem slice_equation
    (F : BoundedThinComplexFactors endpointBinaryCode) (w : List Bool) :
    (1 : ℂ) =
      (∑ k : Fin (w.length + 1),
        V0 F (w.take k) * U0 F (w.drop k)) +
      (∑ k : Fin w.length,
        if w[k] = true then
          V1 F (w.take k) * U0 F (false :: w.drop (k.val + 1))
        else 0) :=
  slice_equation_gen endpointBinaryCode_isCode hDict_a_factor_of_mem_taggedBinaryCode F w

/-- Length-`k` mean `v0(k) + v1(k)` over `Bool^k` and `u0(k)` over `Bool^k`. -/
noncomputable def meanV (F : BoundedThinComplexFactors endpointBinaryCode) (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ x : Fin k → Bool,
    (‖V0 F (List.ofFn x)‖ + ‖V1 F (List.ofFn x)‖)

noncomputable def meanU (F : BoundedThinComplexFactors endpointBinaryCode) (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ y : Fin k → Bool, ‖U0 F (List.ofFn y)‖

/-- Splitting by signs of `re` and `im`: if every subsum of `z` over `S ⊆ T` has norm `≤ D`,
then the sum of norms over `T` is at most `4 * D`. -/
private theorem sum_norm_le_four_mul_of_subsum_le
    {ι : Type*} [DecidableEq ι] (T : Finset ι) (z : ι → ℂ) (D : ℝ)
    (hD : ∀ S ⊆ T, ‖∑ i ∈ S, z i‖ ≤ D) :
    ∑ i ∈ T, ‖z i‖ ≤ 4 * D := by
  let S_rp : Finset ι := T.filter (fun i => 0 ≤ (z i).re)
  let S_rn : Finset ι := T.filter (fun i => ¬ 0 ≤ (z i).re)
  let S_ip : Finset ι := T.filter (fun i => 0 ≤ (z i).im)
  let S_in : Finset ι := T.filter (fun i => ¬ 0 ≤ (z i).im)
  have hre_pos : ∑ i ∈ S_rp, |(z i).re| ≤ D := by
    have hcongr : ∑ i ∈ S_rp, |(z i).re| = ∑ i ∈ S_rp, (z i).re :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
    have hsum : (∑ i ∈ S_rp, z i).re = ∑ i ∈ S_rp, (z i).re :=
      map_sum Complex.reAddGroupHom z S_rp
    rw [hcongr, ← hsum]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hD S_rp (Finset.filter_subset _ _)))
  have hre_neg : ∑ i ∈ S_rn, |(z i).re| ≤ D := by
    have hcongr : ∑ i ∈ S_rn, |(z i).re| = - ∑ i ∈ S_rn, (z i).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    have hsum : (∑ i ∈ S_rn, z i).re = ∑ i ∈ S_rn, (z i).re :=
      map_sum Complex.reAddGroupHom z S_rn
    rw [hcongr, ← hsum]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hD S_rn (Finset.filter_subset _ _)))
  have him_pos : ∑ i ∈ S_ip, |(z i).im| ≤ D := by
    have hcongr : ∑ i ∈ S_ip, |(z i).im| = ∑ i ∈ S_ip, (z i).im :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
    have hsum : (∑ i ∈ S_ip, z i).im = ∑ i ∈ S_ip, (z i).im :=
      map_sum Complex.imAddGroupHom z S_ip
    rw [hcongr, ← hsum]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hD S_ip (Finset.filter_subset _ _)))
  have him_neg : ∑ i ∈ S_in, |(z i).im| ≤ D := by
    have hcongr : ∑ i ∈ S_in, |(z i).im| = - ∑ i ∈ S_in, (z i).im := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    have hsum : (∑ i ∈ S_in, z i).im = ∑ i ∈ S_in, (z i).im :=
      map_sum Complex.imAddGroupHom z S_in
    rw [hcongr, ← hsum]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hD S_in (Finset.filter_subset _ _)))
  have hre_total : ∑ i ∈ T, |(z i).re| = (∑ i ∈ S_rp, |(z i).re|) + ∑ i ∈ S_rn, |(z i).re| :=
    (Finset.sum_filter_add_sum_filter_not T (fun i => 0 ≤ (z i).re) (fun i => |(z i).re|)).symm
  have him_total : ∑ i ∈ T, |(z i).im| = (∑ i ∈ S_ip, |(z i).im|) + ∑ i ∈ S_in, |(z i).im| :=
    (Finset.sum_filter_add_sum_filter_not T (fun i => 0 ≤ (z i).im) (fun i => |(z i).im|)).symm
  calc
    ∑ i ∈ T, ‖z i‖ ≤ ∑ i ∈ T, (|(z i).re| + |(z i).im|) :=
      Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (z i)
    _ = (∑ i ∈ T, |(z i).re|) + ∑ i ∈ T, |(z i).im| := Finset.sum_add_distrib
    _ = (∑ i ∈ S_rp, |(z i).re|) + (∑ i ∈ S_rn, |(z i).re|) +
          ((∑ i ∈ S_ip, |(z i).im|) + ∑ i ∈ S_in, |(z i).im|) := by
      rw [hre_total, him_total]
    _ ≤ D + D + (D + D) := add_le_add (add_le_add hre_pos hre_neg) (add_le_add him_pos him_neg)
    _ = 4 * D := by ring

private theorem hDict_split_of_getLast_false (w : List Bin)
    (hw : w ≠ []) (hlast : w.getLast? = some false) :
    ∃ (x : Src8) (r : List Bin),
      w = hDict x ++ r ∧ (r = [] ∨ r.getLast? = some false) ∧ r.length < w.length := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b0 bs0 =>
    cases b0
    · refine ⟨.b0, bs0, by simp [hDict], ?_, by simp⟩
      cases bs0 with
      | nil => left; rfl
      | cons b1 bs1 => right; simpa using hlast
    · cases bs0 with
      | nil => simp at hlast
      | cons b1 bs1 =>
        cases b1
        · refine ⟨.b1, bs1, by simp [hDict], ?_, by simp⟩
          cases bs1 with
          | nil => left; rfl
          | cons b2 bs2 => right; simpa using hlast
        · cases bs1 with
          | nil => simp at hlast
          | cons b2 bs2 =>
            cases b2
            · refine ⟨.c, bs2, by simp [hDict], ?_, by simp; omega⟩
              cases bs2 with
              | nil => left; rfl
              | cons b3 bs3 => right; simpa using hlast
            · cases bs2 with
              | nil => simp at hlast
              | cons b3 bs3 =>
                cases b3
                · refine ⟨.d, bs3, by simp [hDict], ?_, by simp; omega⟩
                  cases bs3 with
                  | nil => left; rfl
                  | cons b4 bs4 => right; simpa using hlast
                · cases bs3 with
                  | nil => simp at hlast
                  | cons b4 bs4 =>
                    cases b4
                    · refine ⟨.e, bs4, by simp [hDict], ?_, by simp; omega⟩
                      cases bs4 with
                      | nil => left; rfl
                      | cons b5 bs5 => right; simpa using hlast
                    · cases bs4 with
                      | nil => simp at hlast
                      | cons b5 bs5 =>
                        cases b5
                        · refine ⟨.f, bs5, by simp [hDict], ?_, by simp; omega⟩
                          cases bs5 with
                          | nil => left; rfl
                          | cons b6 bs6 => right; simpa using hlast
                        · cases bs5 with
                          | nil => simp at hlast
                          | cons b6 bs6 =>
                            cases b6
                            · refine ⟨.a, bs6, by simp [hDict], ?_, by simp; omega⟩
                              cases bs6 with
                              | nil => left; rfl
                              | cons b7 bs7 => right; simpa using hlast
                            · refine ⟨.g, bs6, by simp [hDict], ?_, by simp; omega⟩
                              cases bs6 with
                              | nil => left; rfl
                              | cons b7 bs7 => right; simpa using hlast

/-- Any nonempty binary word ending in `false` (`[0]`) is the `hMap` image of a source word!
More precisely, for every `v : List Bin`, `v ++ [false]` lies in `Set.range hMap`, and
the preimage word has length at most `v.length + 1`. -/
private theorem exists_hMap_eq_append_false :
    ∀ (n : ℕ) (v : List Bin), v.length ≤ n →
      ∃ u : List Src8, hMap u = v ++ [false] ∧ u.length ≤ v.length + 1 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hv0
    exact ⟨[.b0], by simp [hMap, extendHom, hDict], by simp⟩
  | succ n ih =>
    intro v hv
    let v' := v ++ [false]
    have hv'_ne : v' ≠ [] := by simp [v']
    have hv'_last : v'.getLast? = some false := by simp [v']
    obtain ⟨x, r, hxr, hr_case, hr_lt⟩ := hDict_split_of_getLast_false v' hv'_ne hv'_last
    rcases hr_case with rfl | hr_last
    · refine ⟨[x], ?_, ?_⟩
      · simpa [hMap, extendHom, List.append_nil, v'] using hxr.symm
      · simp
    · have hr_ne : r ≠ [] := by
        intro hr0
        subst hr0
        simp at hr_last
      have hr_split : r = r.dropLast ++ [false] := by
        have h1 := List.dropLast_append_getLast hr_ne
        have h2 : r.getLast hr_ne = false := by
          have := List.getLast?_eq_some_getLast hr_ne
          rw [hr_last] at this
          exact Option.some.inj this.symm
        rw [h2] at h1
        exact h1.symm
      have hr_drop_len : r.dropLast.length ≤ n := by
        have hv'len : v'.length = v.length + 1 := by simp [v']
        have h1 : r.length ≤ v.length := by omega
        have h2 : r.dropLast.length = r.length - 1 := List.length_dropLast
        omega
      obtain ⟨u', hu'_eq, hu'_len⟩ := ih r.dropLast hr_drop_len
      refine ⟨x :: u', ?_, ?_⟩
      · rw [show hMap (x :: u') = hDict x ++ hMap u' by rfl, hu'_eq, ← hr_split, ← hxr]
      · simp only [List.length_cons]
        have h1 : r.dropLast.length + 1 = r.length := by
          rw [List.length_dropLast]
          have := List.length_pos_iff.mpr hr_ne
          omega
        have hv'len : v'.length = v.length + 1 := by simp [v']
        omega

private theorem hMap_append_prefix_eq :
    ∀ (u₁ m_src : List Src8) (r : List Bin),
      hMap m_src = hMap u₁ ++ r → ∃ u₃ : List Src8, m_src = u₁ ++ u₃ ∧ hMap u₃ = r := by
  intro u₁
  induction u₁ with
  | nil =>
    intro m_src r h
    exact ⟨m_src, rfl, by simpa [hMap_nil] using h⟩
  | cons x u₁' ih =>
    intro m_src r h
    rw [show hMap (x :: u₁') = hDict x ++ hMap u₁' by rfl, List.append_assoc] at h
    obtain ⟨m', rfl, hm'⟩ := hMap_eq_hDict_append m_src x (hMap u₁' ++ r) h
    obtain ⟨u₃, rfl, hu₃⟩ := ih m' r hm'
    exact ⟨u₃, rfl, hu₃⟩

private theorem hMap_prefix_of_hMap_prefix {u₁ u₂ : List Src8}
    (h : hMap u₁ <+: hMap u₂) : u₁ <+: u₂ := by
  rcases h with ⟨r, hr⟩
  obtain ⟨u₃, hu, _⟩ := hMap_append_prefix_eq u₁ u₂ r hr.symm
  exact ⟨u₃, hu.symm⟩

private theorem wordMonoid_split_at_aa {C : Set (List Src8)}
    (hno_aa : ∀ z ∈ C, ¬ IsFactor [Src8.a, Src8.a] z) :
    ∀ (ws : List (List Src8)) (p q : List Src8),
      (∀ z ∈ ws, z ∈ C) →
      ws.flatten = p ++ [Src8.a, Src8.a] ++ q →
      ∃ ws₁ ws₂ : List (List Src8),
        ws = ws₁ ++ ws₂ ∧ ws₁.flatten = p ++ [Src8.a] ∧ ws₂.flatten = [Src8.a] ++ q := by
  intro ws
  induction ws with
  | nil =>
    intro p q _ h
    simp at h
  | cons z ws' ih =>
    intro p q hws hflat
    simp only [List.flatten_cons] at hflat
    by_cases hle : z.length ≤ p.length
    · have hp_eq : p = z ++ p.drop z.length := by
        have htake := congrArg (List.take z.length) hflat
        have hl : (z ++ ws'.flatten).take z.length = z := List.take_left
        have hr : (p ++ [Src8.a, Src8.a] ++ q).take z.length = p.take z.length := by
          rw [List.append_assoc, List.take_append_of_le_length hle]
        rw [hl, hr] at htake
        calc
          p = p.take z.length ++ p.drop z.length := (List.take_append_drop _ _).symm
          _ = z ++ p.drop z.length := by rw [← htake]
      have hrem : ws'.flatten = p.drop z.length ++ [Src8.a, Src8.a] ++ q := by
        have h1 : z ++ ws'.flatten = z ++ (p.drop z.length ++ [Src8.a, Src8.a] ++ q) := by
          conv_lhs => rw [hflat]
          conv_rhs => rw [← List.append_assoc, ← List.append_assoc, ← hp_eq]
        exact List.append_cancel_left h1
      obtain ⟨ws₁, ws₂, rfl, h1, h2⟩ := ih (p.drop z.length) q (fun x hx => hws x (by simp [hx])) hrem
      refine ⟨z :: ws₁, ws₂, rfl, ?_, h2⟩
      simp only [List.flatten_cons, h1, ← List.append_assoc, ← hp_eq]
    · by_cases heq1 : z.length = p.length + 1
      · have hsplit : z = p ++ [Src8.a] ∧ ws'.flatten = [Src8.a] ++ q := by
          have hflat' : z ++ ws'.flatten = (p ++ [Src8.a]) ++ ([Src8.a] ++ q) := by
            simpa [List.append_assoc] using hflat
          have hlen : z.length = (p ++ [Src8.a]).length := by simp [heq1]
          exact List.append_inj hflat' hlen
        exact ⟨[z], ws', rfl, by simp [hsplit.1], hsplit.2⟩
      · exfalso
        have hge2 : p.length + 2 ≤ z.length := by omega
        have hz_pref : p ++ [Src8.a, Src8.a] <+: z := by
          have htake := congrArg (List.take (p.length + 2)) hflat
          have hl : (z ++ ws'.flatten).take (p.length + 2) = z.take (p.length + 2) :=
            List.take_append_of_le_length hge2
          have hr : (p ++ [Src8.a, Src8.a] ++ q).take (p.length + 2) = p ++ [Src8.a, Src8.a] := by
            have hlen : (p ++ [Src8.a, Src8.a]).length = p.length + 2 := by simp
            rw [← hlen]
            exact List.take_left
          rw [hl, hr] at htake
          exact ⟨z.drop (p.length + 2), by rw [← htake, List.take_append_drop]⟩
        exact hno_aa z (hws z (by simp))
          ((isFactor_append_right p [Src8.a, Src8.a]).trans (isFactor_of_prefix hz_pref))

private theorem wordMonoid_hMap_split_mid {I J : Set (List Src8)}
    (hI : I ⊆ UnmarkedWords) (hJ : J ⊆ UnmarkedWords) (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {a b : List Bin}
    (hab : a ++ [false] ++ hDict .b0 ++ hDict .a ++ hDict .a ++ b ∈
      WordMonoid (hMap '' taggedSourceCode I J)) :
    a ++ [false] ++ hDict .b0 ++ hDict .a ∈ WordMonoid (hMap '' taggedSourceCode I J) ∧
      hDict .a ++ b ∈ WordMonoid (hMap '' taggedSourceCode I J) := by
  let W := hMap '' taggedSourceCode I J
  rcases hab with ⟨ws, hws, hflat⟩
  have hex_src : ∃ ws_s : List (List Src8),
      (∀ z ∈ ws_s, z ∈ taggedSourceCode I J) ∧ ws_s.map hMap = ws := by
    clear hflat
    induction ws with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons c cs ih =>
      obtain ⟨z, hz, rfl⟩ := hws c (by simp)
      obtain ⟨zs, hzs, hmap⟩ := ih (fun d hd => hws d (by simp [hd]))
      exact ⟨z :: zs, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hz
        · exact hzs x hx, by simp [hmap]⟩
  obtain ⟨ws_s, hws_s, rfl⟩ := hex_src
  have hmap_flat : ∀ l : List (List Src8), (l.map hMap).flatten = hMap l.flatten := by
    intro l
    induction l with
    | nil => simp [hMap_nil]
    | cons x xs ih => simp [hMap_append, ih]
  have hflat_src : hMap ws_s.flatten =
      a ++ [false] ++ (hDict .b0 ++ hDict .a ++ hDict .a ++ b) := by
    rw [← hmap_flat]
    simpa [List.append_assoc] using hflat
  obtain ⟨u₁, u₂, hu_eq, hu₁, hu₂⟩ := hMap_split_after_false ws_s.flatten _ _ hflat_src
  obtain ⟨u₂', hu₂'_eq, hu₂'⟩ := hMap_eq_hDict_append u₂ .b0 _ hu₂
  obtain ⟨u₂'', hu₂''_eq, hu₂''⟩ := hMap_eq_hDict_append u₂' .a _ hu₂'
  obtain ⟨u₃, hu₃_eq, hu₃⟩ := hMap_eq_hDict_append u₂'' .a _ hu₂''
  have hws_flat : ws_s.flatten = (u₁ ++ [.b0]) ++ [Src8.a, Src8.a] ++ u₃ := by
    rw [hu_eq, hu₂'_eq, hu₂''_eq, hu₃_eq]
    simp [List.append_assoc]
  obtain ⟨ws₁, ws₂, rfl, hws₁, hws₂⟩ := wordMonoid_split_at_aa
    (taggedSourceCode_no_aa hI hJ hI0 hJ0) ws_s (u₁ ++ [.b0]) u₃ hws_s hws_flat
  constructor
  · refine ⟨ws₁.map hMap, fun c hc => ?_, ?_⟩
    · rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
      exact ⟨z, hws_s z (by simp [hz]), rfl⟩
    · rw [hmap_flat, hws₁, hMap_append, hMap_append, hu₁]
      simp [hMap, extendHom, List.append_assoc]
  · refine ⟨ws₂.map hMap, fun c hc => ?_, ?_⟩
    · rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
      exact ⟨z, hws_s z (by simp [hz]), rfl⟩
    · rw [hmap_flat, hws₂, hMap_append, hu₃]
      rfl

/-- Section 4 forced-boundary identity: for reset words `s, t` containing `Q_omitted, P_omitted`
between marks `hDict .a`, `(Q * W*)[x ++ s] * (W* * P)[t ++ y] = 1` for all `x, y : List Bin`. -/
private theorem forced_boundary_identity
    {I J : Set (List Src8)}
    (hI : I ⊆ UnmarkedWords) (hJ : J ⊆ UnmarkedWords)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (hW : IsCode (hMap '' taggedSourceCode I J))
    (F : BoundedThinComplexFactors (hMap '' taggedSourceCode I J))
    (s t : List Bin)
    (hs_split : s = (hDict .a ++ F.Q_omitted) ++ ([false] ++ hDict .b0 ++ hDict .a))
    (ht_split : t = hDict .a ++ (F.P_omitted ++ [false] ++ hDict .a))
    (x y : List Bin) :
    wsMul F.Q (wsChar (WordMonoid (hMap '' taggedSourceCode I J))) (x ++ s) *
      wsMul (wsChar (WordMonoid (hMap '' taggedSourceCode I J))) F.P (t ++ y) = 1 := by
  let W : Set (List Bin) := hMap '' taggedSourceCode I J
  let L := x ++ s
  let R := t ++ y
  let w := L ++ R
  have hw_one : wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P w = 1 := by
    have hu := congrFun (wsChar_univ_eq_Q_mul_Wstar_mul_P hW F) w
    simpa [wsChar_mem (Set.mem_univ w)] using hu.symm
  have hLHS_eq : wsMul F.Q (wsChar (WordMonoid W)) L * wsMul (wsChar (WordMonoid W)) F.P R =
      ∑ p : Fin (L.length + 1) × Fin (R.length + 1),
        (F.Q (L.take p.1) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (L.drop p.1)) *
          ((wsChar (WordMonoid W) : WordSeries Bin ℂ) (R.take p.2) * F.P (R.drop p.2)) := by
    rw [wsMul_apply, wsMul_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    symm
    exact Fintype.sum_prod_type (fun p : Fin (L.length + 1) × Fin (R.length + 1) =>
      (F.Q (L.take p.1) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (L.drop p.1)) *
        ((wsChar (WordMonoid W) : WordSeries Bin ℂ) (R.take p.2) * F.P (R.drop p.2)))
  have hRHS_eq : wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P w =
      ∑ q : Fin (w.length + 1) × Fin (w.length + 1),
        if q.1.1 ≤ q.2.1 then
          F.Q (w.take q.1) *
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take q.2).drop q.1) *
            F.P (w.drop q.2)
        else 0 := by
    rw [wsMul_apply]
    have hinner : (∑ j : Fin (w.length + 1),
        wsMul F.Q (wsChar (WordMonoid W)) (w.take j) * F.P (w.drop j)) =
        ∑ j : Fin (w.length + 1), ∑ i : Fin (w.length + 1),
          if i.1 ≤ j.1 then
            F.Q (w.take i) *
              (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take j).drop i) *
              F.P (w.drop j)
          else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wsMul_apply, Finset.sum_mul]
      have hj_le : j.1 ≤ w.length := Nat.lt_succ_iff.mp j.2
      have hj_len : (w.take j).length = j.1 := List.length_take_of_le hj_le
      let g : ℕ → ℂ := fun i =>
        if hi : i ≤ j.1 then
          F.Q (w.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take j).drop i) *
            F.P (w.drop j)
        else 0
      have h1 : (∑ i : Fin ((w.take j).length + 1),
          F.Q ((w.take j).take i) *
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take j).drop i) *
            F.P (w.drop j)) = ∑ i ∈ Finset.range (j.1 + 1), g i := by
        rw [Fin.sum_univ_eq_sum_range (fun i =>
          F.Q ((w.take j).take i) *
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take j).drop i) *
            F.P (w.drop j)), hj_len]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [g, hi_le, ↓reduceDIte, List.take_take, Nat.min_eq_left hi_le]
      have h2 : (∑ i : Fin (w.length + 1),
          if i.1 ≤ j.1 then
            F.Q (w.take i) *
              (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take j).drop i) *
              F.P (w.drop j)
          else 0) = ∑ i ∈ Finset.range (w.length + 1), g i := by
        rw [Fin.sum_univ_eq_sum_range (fun i =>
          if i ≤ j.1 then
            F.Q (w.take i) *
              (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take j).drop i) *
              F.P (w.drop j)
          else 0)]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ≤ j.1 <;> simp [g, hi]
      rw [h1, h2]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj_le)) fun i _ hi => ?_
      have hgt : ¬ i ≤ j.1 := by
        simp only [Finset.mem_range] at hi
        omega
      simp [g, hgt]
    rw [hinner, Finset.sum_comm]
    symm
    exact Fintype.sum_prod_type (fun q : Fin (w.length + 1) × Fin (w.length + 1) =>
      if q.1.1 ≤ q.2.1 then
        F.Q (w.take q.1) *
          (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take q.2).drop q.1) *
          F.P (w.drop q.2)
      else 0)
  let p_pre := x ++ hDict .a ++ F.Q_omitted
  let p_mid := [false] ++ hDict .b0 ++ hDict .a ++ hDict .a
  let p_post := F.P_omitted ++ [false] ++ hDict .a ++ y
  have hw_split : w = p_pre ++ p_mid ++ p_post := by
    simp only [w, L, R, hs_split, ht_split, p_pre, p_mid, p_post, List.append_assoc]
  have hL_split : L = p_pre ++ ([false] ++ hDict .b0 ++ hDict .a) := by
    simp only [L, hs_split, p_pre, List.append_assoc]
  have hR_split : R = hDict .a ++ p_post := by
    simp only [R, ht_split, p_post, List.append_assoc]
  have hLHS_filter :
      (∑ p : Fin (L.length + 1) × Fin (R.length + 1),
        (F.Q (L.take p.1) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (L.drop p.1)) *
          ((wsChar (WordMonoid W) : WordSeries Bin ℂ) (R.take p.2) * F.P (R.drop p.2))) =
      ∑ p ∈ (Finset.univ.filter (fun p : Fin (L.length + 1) × Fin (R.length + 1) =>
          p.1.1 < p_pre.length ∧ (hDict .a).length < p.2.1)),
        (F.Q (L.take p.1) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (L.drop p.1)) *
          ((wsChar (WordMonoid W) : WordSeries Bin ℂ) (R.take p.2) * F.P (R.drop p.2)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hp
    by_cases hp1 : p.1.1 < p_pre.length
    · have hp2 : p.2.1 ≤ (hDict .a).length := hp hp1
      have hP0 : F.P (R.drop p.2) = 0 := by
        by_contra hne
        apply F.P_thin (R.drop p.2) hne
        have hdrop : (hDict .a).drop p.2.1 ++ p_post = R.drop p.2.1 := by
          rw [congrArg (List.drop p.2.1) hR_split, List.drop_append_of_le_length hp2]
        have hsub : p_post <:+ R.drop p.2 := ⟨(hDict .a).drop p.2.1, hdrop⟩
        exact IsFactor.trans ⟨[], [false] ++ hDict .a ++ y, by simp [p_post, List.append_assoc]⟩
          (isFactor_of_suffix hsub)
      simp [hP0]
    · have hp1' : p_pre.length ≤ p.1.1 := Nat.le_of_not_lt hp1
      have hQ0 : F.Q (L.take p.1) = 0 := by
        by_contra hne
        apply F.Q_thin (L.take p.1) hne
        have htake : L.take p.1.1 = p_pre ++ ([false] ++ hDict .b0 ++ hDict .a).take (p.1.1 - p_pre.length) := by
          rw [congrArg (List.take p.1.1) hL_split, List.take_append, List.take_of_length_le hp1']
        have hsub : p_pre <+: L.take p.1 :=
          ⟨([false] ++ hDict .b0 ++ hDict .a).take (p.1.1 - p_pre.length), htake.symm⟩
        exact IsFactor.trans ⟨x ++ hDict .a, [], by simp [p_pre, List.append_assoc]⟩
          (isFactor_of_prefix hsub)
      simp [hQ0]
  have hp_pre_le_L : p_pre.length ≤ L.length := by
    rw [hL_split]
    simp [List.length_append]
  have hRHS_filter :
      (∑ q : Fin (w.length + 1) × Fin (w.length + 1),
        if q.1.1 ≤ q.2.1 then
          F.Q (w.take q.1) *
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take q.2).drop q.1) *
            F.P (w.drop q.2)
        else 0) =
      ∑ q ∈ (Finset.univ.filter (fun q : Fin (w.length + 1) × Fin (w.length + 1) =>
          q.1.1 < p_pre.length ∧ L.length + (hDict .a).length < q.2.1)),
        F.Q (w.take q.1) *
          (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take q.2).drop q.1) *
          F.P (w.drop q.2) := by
    have hite : (∑ q : Fin (w.length + 1) × Fin (w.length + 1),
        if q.1.1 ≤ q.2.1 then
          F.Q (w.take q.1) *
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take q.2).drop q.1) *
            F.P (w.drop q.2)
        else 0) =
        ∑ q ∈ (Finset.univ.filter (fun q : Fin (w.length + 1) × Fin (w.length + 1) =>
          q.1.1 ≤ q.2.1)),
        F.Q (w.take q.1) *
          (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take q.2).drop q.1) *
          F.P (w.drop q.2) := by
      rw [Finset.sum_filter]
    rw [hite]
    symm
    refine Finset.sum_subset (fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      omega) (fun q hq1 hq2 => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hq1 hq2
    by_cases hq_left : q.1.1 < p_pre.length
    · have hq_right : q.2.1 ≤ L.length + (hDict .a).length := hq2 hq_left
      have hP0 : F.P (w.drop q.2) = 0 := by
        by_contra hne
        apply F.P_thin (w.drop q.2) hne
        have hw_drop : w.drop q.2.1 = ((L ++ hDict .a).drop q.2.1) ++ p_post := by
          have hw_eq : w = (L ++ hDict .a) ++ p_post := by
            simp only [w, hR_split, List.append_assoc]
          rw [congrArg (List.drop q.2.1) hw_eq,
            List.drop_append_of_le_length (by simpa [List.length_append] using hq_right)]
        exact IsFactor.trans ⟨[], [false] ++ hDict .a ++ y, by simp [p_post, List.append_assoc]⟩
          (isFactor_of_suffix ⟨(L ++ hDict .a).drop q.2.1, hw_drop.symm⟩)
      simp [hP0]
    · have hq_left' : p_pre.length ≤ q.1.1 := Nat.le_of_not_lt hq_left
      have hQ0 : F.Q (w.take q.1) = 0 := by
        by_contra hne
        apply F.Q_thin (w.take q.1) hne
        have hsub : p_pre <+: w.take q.1 := by
          have hw_eq : w = p_pre ++ (p_mid ++ p_post) := by
            simp only [hw_split, List.append_assoc]
          have htake : w.take q.1.1 = p_pre ++ (p_mid ++ p_post).take (q.1.1 - p_pre.length) := by
            rw [congrArg (List.take q.1.1) hw_eq, List.take_append, List.take_of_length_le hq_left']
          exact ⟨(p_mid ++ p_post).take (q.1.1 - p_pre.length), htake.symm⟩
        exact IsFactor.trans ⟨x ++ hDict .a, [], by simp [p_pre, List.append_assoc]⟩
          (isFactor_of_prefix hsub)
      simp [hQ0]
  rw [← hw_one, hRHS_eq, hRHS_filter, hLHS_eq, hLHS_filter]
  refine Finset.sum_bij
    (fun p hp => (⟨p.1.1, by simp [w]; omega⟩, ⟨L.length + p.2.1, by simp [w]; omega⟩))
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, by omega⟩)
    (fun p₁ _ p₂ _ h => by
      have h1 : p₁.1.1 = p₂.1.1 := by simpa using congrArg (fun x => x.1.1) h
      have h2 : L.length + p₁.2.1 = L.length + p₂.2.1 := by simpa using congrArg (fun x => x.2.1) h
      ext
      · exact h1
      · omega)
    (fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hL_le : q.1.1 ≤ L.length := by omega
      have hR_le : q.2.1 - L.length ≤ R.length := by
        have : q.2.1 ≤ L.length + R.length := by
          simpa [w, List.length_append] using Nat.lt_succ_iff.mp q.2.2
        omega
      refine ⟨(⟨q.1.1, Nat.lt_succ_of_le hL_le⟩, ⟨q.2.1 - L.length, Nat.lt_succ_of_le hR_le⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext <;> simp; omega)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1_le_L : p.1.1 ≤ L.length := by omega
      have hQ_take : L.take p.1.1 = w.take p.1.1 := by
        conv_rhs => rw [show w = L ++ R from rfl, List.take_append_of_le_length hp1_le_L]
      have hP_drop : R.drop p.2.1 = w.drop (L.length + p.2.1) := by
        conv_rhs =>
          rw [show w = L ++ R from rfl, List.drop_append,
            List.drop_of_length_le (Nat.le_add_right L.length p.2.1),
            List.nil_append, Nat.add_sub_cancel_left]
      have hmid_eq : L.drop p.1.1 ++ R.take p.2.1 = (w.take (L.length + p.2.1)).drop p.1.1 := by
        conv_rhs =>
          rw [show w = L ++ R from rfl, List.take_append,
            List.take_of_length_le (Nat.le_add_right L.length p.2.1),
            Nat.add_sub_cancel_left, List.drop_append_of_le_length hp1_le_L]
      have hL_drop : L.drop p.1.1 = p_pre.drop p.1.1 ++ [false] ++ hDict .b0 ++ hDict .a := by
        rw [congrArg (List.drop p.1.1) hL_split, List.drop_append_of_le_length hp.1.le]
        simp [List.append_assoc]
      have hR_take : R.take p.2.1 = hDict .a ++ p_post.take (p.2.1 - (hDict .a).length) := by
        rw [congrArg (List.take p.2.1) hR_split, List.take_append, List.take_of_length_le hp.2.le]
      have hchar_eq :
          (wsChar (WordMonoid W) : WordSeries Bin ℂ) (L.drop p.1) *
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) (R.take p.2) =
          (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take (L.length + p.2.1)).drop p.1) := by
        by_cases h12 : (w.take (L.length + p.2.1)).drop p.1.1 ∈ WordMonoid W
        · have h12' : p_pre.drop p.1.1 ++ [false] ++ hDict .b0 ++ hDict .a ++ hDict .a ++
              p_post.take (p.2.1 - (hDict .a).length) ∈ WordMonoid W := by
            rw [← hmid_eq, hL_drop, hR_take] at h12
            simpa [List.append_assoc] using h12
          obtain ⟨h1, h2⟩ := wordMonoid_hMap_split_mid hI hJ hI0 hJ0 h12'
          rw [← hL_drop] at h1
          rw [← hR_take] at h2
          rw [wsChar_mem h1, wsChar_mem h2, wsChar_mem h12, mul_one]
        · by_cases h1 : L.drop p.1.1 ∈ WordMonoid W
          · have h2 : R.take p.2.1 ∉ WordMonoid W := fun h2 =>
              h12 (hmid_eq ▸ append_mem_wordMonoid h1 h2)
            rw [wsChar_mem h1, wsChar_not_mem h2, wsChar_not_mem h12, mul_zero]
          · rw [wsChar_not_mem h1, zero_mul, wsChar_not_mem h12]
      rw [hQ_take, hP_drop]
      calc
        (F.Q (w.take p.1) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (L.drop p.1)) *
            ((wsChar (WordMonoid W) : WordSeries Bin ℂ) (R.take p.2) * F.P (w.drop (L.length + p.2.1)))
            = F.Q (w.take p.1) *
                ((wsChar (WordMonoid W) : WordSeries Bin ℂ) (L.drop p.1) *
                  (wsChar (WordMonoid W) : WordSeries Bin ℂ) (R.take p.2)) *
                F.P (w.drop (L.length + p.2.1)) := by ring
        _ = F.Q (w.take p.1) *
              (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((w.take (L.length + p.2.1)).drop p.1) *
              F.P (w.drop (L.length + p.2.1)) := by rw [hchar_eq])

/-- Section 4 forced-boundary identity and cut-sum error bounds `D_Q, D_P` (pp. 4–5):
for any `I, J ⊆ UnmarkedWords` containing `[]` whose binary image `W = hMap '' taggedSourceCode I J`
is a code, and any normalized `F : BoundedThinComplexFactors W`, there exist reset/context words
`s, t : List Bin` (with `|s| = |Q_omitted| + 16`, `|t| = |P_omitted| + 15`) and `c₀ ≠ 0`
satisfying the forced-boundary identity `(Q * W*)[x ++ s] * (W* * P)[t ++ y] = 1` and the
left/right interior cut-sum bounds by `padErrorQ c₀ s F.Q_bound` and `padErrorP c₀ t F.P_bound`. -/
private theorem forced_boundary_cut_bounds
    {I J : Set (List Src8)}
    (hI : I ⊆ UnmarkedWords) (hJ : J ⊆ UnmarkedWords)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (hW : IsCode (hMap '' taggedSourceCode I J))
    (F : BoundedThinComplexFactors (hMap '' taggedSourceCode I J)) :
    ∃ (s t : List Bin) (c₀ : ℂ),
      c₀ ≠ 0 ∧
      (∃ u_Q : List Src8, s = hMap ([Src8.a] ++ u_Q ++ [.b0, .a])) ∧
      (∃ u_P : List Src8, t = hMap ([Src8.a] ++ u_P ++ [.a])) ∧
      s.length = F.Q_omitted.length + 16 ∧
      t.length = F.P_omitted.length + 15 ∧
      ‖c₀‖ ≤ ((s.length + 1 : ℕ) : ℝ) * F.Q_bound ∧
      ‖c₀⁻¹‖ ≤ ((t.length + 1 : ℕ) : ℝ) * F.P_bound ∧
      (∀ x : List Bin,
        ‖∑ i : Fin x.length,
          F.Q (x.take i) * (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
            (x.drop i ++ s)‖ ≤ padErrorQ c₀ s F.Q_bound) ∧
      (∀ y : List Bin,
        ‖∑ i : Fin y.length,
          (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
            (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤
          padErrorP c₀ t F.P_bound) := by
  let W : Set (List Bin) := hMap '' taggedSourceCode I J
  obtain ⟨u_Q, huQ_eq, _⟩ := exists_hMap_eq_append_false F.Q_omitted.length F.Q_omitted (le_refl _)
  obtain ⟨u_P, huP_eq, _⟩ := exists_hMap_eq_append_false F.P_omitted.length F.P_omitted (le_refl _)
  let s : List Bin := hMap ([.a] ++ u_Q ++ [.b0, .a])
  let t : List Bin := hMap ([.a] ++ u_P ++ [.a])
  have hs_split : s = (hDict .a ++ F.Q_omitted) ++ ([false] ++ hDict .b0 ++ hDict .a) := by
    simp only [s, hMap_append]
    have ha : hMap [.a] = hDict .a := by simp [hMap, extendHom]
    have hba : hMap [.b0, .a] = hDict .b0 ++ hDict .a := by simp [hMap, extendHom]
    rw [ha, hba, huQ_eq]
    simp [List.append_assoc]
  have ht_split : t = hDict .a ++ (F.P_omitted ++ [false] ++ hDict .a) := by
    simp only [t, hMap_append]
    have ha : hMap [.a] = hDict .a := by simp [hMap, extendHom]
    rw [ha, huP_eq]
    simp [List.append_assoc]
  have hs_len : s.length = F.Q_omitted.length + 16 := by
    rw [hs_split]
    simp [hDict]
  have ht_len : t.length = F.P_omitted.length + 15 := by
    rw [ht_split]
    simp [hDict]
  have hforced : ∀ x y : List Bin,
      wsMul F.Q (wsChar (WordMonoid W)) (x ++ s) *
        wsMul (wsChar (WordMonoid W)) F.P (t ++ y) = 1 :=
    fun x y => forced_boundary_identity hI hJ hI0 hJ0 hW F s t hs_split ht_split x y
  let c₀ : ℂ := wsMul F.Q (wsChar (WordMonoid W)) s
  let d₀ : ℂ := wsMul (wsChar (WordMonoid W)) F.P t
  have hc0d0 : c₀ * d₀ = 1 := by simpa [c₀, d₀] using hforced [] []
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc0d0
    exact zero_ne_one hc0d0
  have hd₀_eq : d₀ = c₀⁻¹ := eq_inv_of_mul_eq_one_right hc0d0
  have hQ_const : ∀ x : List Bin, wsMul F.Q (wsChar (WordMonoid W)) (x ++ s) = c₀ := by
    intro x
    have h := hforced x []
    rw [List.append_nil] at h
    change wsMul F.Q (wsChar (WordMonoid W)) (x ++ s) * d₀ = 1 at h
    rw [hd₀_eq] at h
    calc
      wsMul F.Q (wsChar (WordMonoid W)) (x ++ s)
          = (wsMul F.Q (wsChar (WordMonoid W)) (x ++ s) * c₀⁻¹) * c₀ := by
            rw [mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]
      _ = 1 * c₀ := by rw [h]
      _ = c₀ := one_mul c₀
  have hP_const : ∀ y : List Bin, wsMul (wsChar (WordMonoid W)) F.P (t ++ y) = c₀⁻¹ := by
    intro y
    have h := hforced [] y
    rw [List.nil_append] at h
    change c₀ * wsMul (wsChar (WordMonoid W)) F.P (t ++ y) = 1 at h
    calc
      wsMul (wsChar (WordMonoid W)) F.P (t ++ y)
          = c₀⁻¹ * (c₀ * wsMul (wsChar (WordMonoid W)) F.P (t ++ y)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc₀_ne, one_mul]
      _ = c₀⁻¹ * 1 := by rw [h]
      _ = c₀⁻¹ := mul_one _
  have hchar_norm_le_one : ∀ (L : Set (List Bin)) (z : List Bin),
      ‖(wsChar L : WordSeries Bin ℂ) z‖ ≤ 1 := by
    intro L z
    by_cases hz : z ∈ L
    · rw [wsChar_mem hz, ← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
    · rw [wsChar_not_mem hz, norm_zero]
      exact zero_le_one
  have hc₀_norm : ‖c₀‖ ≤ ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by
    dsimp [c₀]
    rw [wsMul_apply]
    calc
      ‖∑ i : Fin (s.length + 1),
          F.Q (s.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (s.drop i)‖
          ≤ ∑ i : Fin (s.length + 1),
              ‖F.Q (s.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (s.drop i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin (s.length + 1), F.Q_bound := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Complex.norm_mul]
        calc
          ‖F.Q (s.take i)‖ * ‖(wsChar (WordMonoid W) : WordSeries Bin ℂ) (s.drop i)‖
              ≤ F.Q_bound * 1 :=
            mul_le_mul (F.Q_le _) (hchar_norm_le_one _ _) (norm_nonneg _) F.Q_bound_nonneg
          _ = F.Q_bound := mul_one _
      _ = ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by simp
  have hd₀_norm : ‖c₀⁻¹‖ ≤ ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by
    rw [← hd₀_eq]
    dsimp [d₀]
    rw [wsMul_apply]
    calc
      ‖∑ i : Fin (t.length + 1),
          (wsChar (WordMonoid W) : WordSeries Bin ℂ) (t.take i) * F.P (t.drop i)‖
          ≤ ∑ i : Fin (t.length + 1),
              ‖(wsChar (WordMonoid W) : WordSeries Bin ℂ) (t.take i) * F.P (t.drop i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin (t.length + 1), F.P_bound := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Complex.norm_mul]
        calc
          ‖(wsChar (WordMonoid W) : WordSeries Bin ℂ) (t.take i)‖ * ‖F.P (t.drop i)‖
              ≤ 1 * F.P_bound :=
            mul_le_mul (hchar_norm_le_one _ _) (F.P_le _) (norm_nonneg _) (by positivity)
          _ = F.P_bound := one_mul _
      _ = ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by simp
  refine ⟨s, t, c₀, hc₀_ne, ⟨u_Q, rfl⟩, ⟨u_P, rfl⟩, hs_len, ht_len, hc₀_norm, hd₀_norm, ?_, ?_⟩
  · intro x
    let tailQ : ℂ := ∑ k ∈ Finset.range (s.length + 1),
      F.Q ((x ++ s).take (x.length + k)) *
        (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((x ++ s).drop (x.length + k))
    have hsplit_Q :
        c₀ = (∑ i : Fin x.length,
            F.Q (x.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (x.drop i ++ s)) + tailQ := by
      rw [← hQ_const x, wsMul_apply,
        Fin.sum_univ_eq_sum_range (fun i =>
          F.Q ((x ++ s).take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((x ++ s).drop i)),
        List.length_append, show x.length + s.length + 1 = x.length + (s.length + 1) by omega,
        Finset.sum_range_add]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        F.Q (x.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (x.drop i ++ s))]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < x.length := Finset.mem_range.mp hi
      rw [List.take_append_of_le_length hi_lt.le, List.drop_append_of_le_length hi_lt.le]
    have hsum_eq :
        (∑ i : Fin x.length,
            F.Q (x.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (x.drop i ++ s)) =
          c₀ - tailQ := eq_sub_of_add_eq hsplit_Q.symm
    have htail_norm : ‖tailQ‖ ≤ ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by
      calc
        ‖tailQ‖ ≤ ∑ k ∈ Finset.range (s.length + 1),
            ‖F.Q ((x ++ s).take (x.length + k)) *
              (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((x ++ s).drop (x.length + k))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (s.length + 1), F.Q_bound := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Complex.norm_mul]
          calc
            ‖F.Q ((x ++ s).take (x.length + k))‖ *
                ‖(wsChar (WordMonoid W) : WordSeries Bin ℂ) ((x ++ s).drop (x.length + k))‖
                ≤ F.Q_bound * 1 :=
              mul_le_mul (F.Q_le _) (hchar_norm_le_one _ _) (norm_nonneg _) F.Q_bound_nonneg
            _ = F.Q_bound := mul_one _
        _ = ((s.length + 1 : ℕ) : ℝ) * F.Q_bound := by simp
    change ‖∑ i : Fin x.length,
      F.Q (x.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (x.drop i ++ s)‖ ≤
      padErrorQ c₀ s F.Q_bound
    rw [hsum_eq, padErrorQ]
    linarith [norm_sub_le c₀ tailQ]
  · intro y
    let headP : ℂ := ∑ k ∈ Finset.range (t.length + 1),
      (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((t ++ y).take k) * F.P ((t ++ y).drop k)
    have hsplit_P :
        c₀⁻¹ = headP + ∑ i : Fin y.length,
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) (t ++ y.take (i.val + 1)) *
              F.P (y.drop (i.val + 1)) := by
      rw [← hP_const y, wsMul_apply,
        Fin.sum_univ_eq_sum_range (fun k =>
          (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((t ++ y).take k) * F.P ((t ++ y).drop k)),
        List.length_append, show t.length + y.length + 1 = (t.length + 1) + y.length by omega,
        Finset.sum_range_add]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        (wsChar (WordMonoid W) : WordSeries Bin ℂ) (t ++ y.take (i + 1)) * F.P (y.drop (i + 1)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hidx : t.length + 1 + i = t.length + (i + 1) := by omega
      have hle : t.length ≤ t.length + (i + 1) := Nat.le_add_right t.length (i + 1)
      have htake : (t ++ y).take (t.length + 1 + i) = t ++ y.take (i + 1) := by
        rw [hidx, List.take_append, List.take_of_length_le hle, Nat.add_sub_cancel_left]
      have hdrop : (t ++ y).drop (t.length + 1 + i) = y.drop (i + 1) := by
        rw [hidx, List.drop_append, List.drop_of_length_le hle, List.nil_append,
          Nat.add_sub_cancel_left]
      rw [htake, hdrop]
    have hsum_eq :
        (∑ i : Fin y.length,
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) (t ++ y.take (i.val + 1)) *
              F.P (y.drop (i.val + 1))) =
          c₀⁻¹ - headP := eq_sub_of_add_eq (by rw [add_comm]; exact hsplit_P.symm)
    have hhead_norm : ‖headP‖ ≤ ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by
      calc
        ‖headP‖ ≤ ∑ k ∈ Finset.range (t.length + 1),
            ‖(wsChar (WordMonoid W) : WordSeries Bin ℂ) ((t ++ y).take k) * F.P ((t ++ y).drop k)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (t.length + 1), F.P_bound := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Complex.norm_mul]
          calc
            ‖(wsChar (WordMonoid W) : WordSeries Bin ℂ) ((t ++ y).take k)‖ *
                ‖F.P ((t ++ y).drop k)‖
                ≤ 1 * F.P_bound :=
              mul_le_mul (hchar_norm_le_one _ _) (F.P_le _) (norm_nonneg _) (by positivity)
            _ = F.P_bound := one_mul _
        _ = ((t.length + 1 : ℕ) : ℝ) * F.P_bound := by simp
    change ‖∑ i : Fin y.length,
      (wsChar (WordMonoid W) : WordSeries Bin ℂ) (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤
      padErrorP c₀ t F.P_bound
    rw [hsum_eq, padErrorP]
    linarith [norm_sub_le c₀⁻¹ headP]





private theorem hMap_liftSigma_getLast_false {x : List Bool} (hx : x ≠ []) :
    (hMap (liftSigma x)).getLast? = some false := by
  have hx_rev : ∃ x' b, x = x' ++ [b] := ⟨x.dropLast, x.getLast hx, (List.dropLast_append_getLast hx).symm⟩
  rcases hx_rev with ⟨x', b, rfl⟩
  rw [liftSigma_append, hMap_append]
  have hne : hMap (liftSigma [b]) ≠ [] := by
    cases b <;> simp [liftSigma, hMap, extendHom, sigmaToSrc8, hDict]
  rw [List.getLast?_append_of_ne_nil _ hne]
  cases b <;> simp [liftSigma, hMap, extendHom, sigmaToSrc8, hDict]

private theorem taggedSourceCode_mem_wordMonoid_of_mem_I {I J : Set (List Src8)}
    (hJ0 : [] ∈ J) {i : List Src8} (hi : i ∈ I) :
    i ++ [Src8.a] ∈ WordMonoid (taggedSourceCode I J) :=
  mem_wordMonoid_of_mem
    ⟨i, hi, [Src8.a], ⟨[Src8.a], rfl, [], ⟨[], nil_mem_wordMonoid _, [], hJ0, rfl⟩, rfl⟩,
      by simp [List.append_assoc]⟩

private theorem taggedSourceCode_mem_wordMonoid_of_mem_J {I J : Set (List Src8)}
    (hI0 : [] ∈ I) {j : List Src8} (hj : j ∈ J) :
    [Src8.a] ++ j ∈ WordMonoid (taggedSourceCode I J) :=
  mem_wordMonoid_of_mem
    ⟨[], hI0, [Src8.a] ++ j, ⟨[Src8.a], rfl, j, ⟨[], nil_mem_wordMonoid _, j, hj, rfl⟩, rfl⟩,
      by simp [List.append_assoc]⟩

private theorem liftSigma_mem_unmarkedWords (w : List Bool) : liftSigma w ∈ UnmarkedWords := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨b, _, rfl⟩
  cases b <;> rfl

private theorem Src8_d_not_mem_liftSigma (w : List Bool) : Src8.d ∉ liftSigma w := by
  intro hd
  rcases List.mem_map.mp hd with ⟨b, _, hb⟩
  cases b <;> cases hb

private theorem Src8_f_not_mem_liftSigma (w : List Bool) : Src8.f ∉ liftSigma w := by
  intro hf
  rcases List.mem_map.mp hf with ⟨b, _, hb⟩
  cases b <;> cases hb

private theorem no_four_trues_hDict_d_c :
    ∀ (m : ℕ), ¬ IsFactor [true, true, true, true]
      (hDict .d ++ hMap (List.replicate m Src8.c)) := by
  have hno_c : ∀ k : ℕ, ¬ IsFactor [true, true, true, true] (hMap (List.replicate k Src8.c)) := by
    intro k ⟨q₁, q₂, hq⟩
    induction k generalizing q₁ with
    | zero => simp [hMap_nil] at hq
    | succ k ih =>
      rw [List.replicate_succ, show hMap (.c :: List.replicate k .c) =
        hDict .c ++ hMap (List.replicate k .c) by rfl] at hq
      cases q₁ with
      | nil => simp [hDict] at hq
      | cons b0 q₁' =>
        cases q₁' with
        | nil => simp [hDict] at hq
        | cons b1 q₁'' =>
          cases q₁'' with
          | nil => simp [hDict] at hq
          | cons b2 q₁''' =>
            simp only [hDict, List.cons_append, List.cons.injEq] at hq
            exact ih q₁''' (by simpa [List.append_assoc] using hq.2.2.2)
  intro m ⟨q₁, q₂, hq⟩
  cases q₁ with
  | nil => simp [hDict] at hq
  | cons b0 q₁' =>
    cases q₁' with
    | nil => simp [hDict] at hq
    | cons b1 q₁'' =>
      cases q₁'' with
      | nil => simp [hDict] at hq
      | cons b2 q₁''' =>
        cases q₁''' with
        | nil => simp [hDict] at hq
        | cons b3 q₁'''' =>
          simp only [hDict, List.cons_append, List.cons.injEq] at hq
          exact hno_c m ⟨q₁'''', q₂, by simpa [List.append_assoc] using hq.2.2.2.2⟩

private theorem no_three_trues_drop_d_c (m k : ℕ) (hk : 1 ≤ k) :
    ¬ IsFactor [true, true, true]
      ((hDict .d ++ hMap (List.replicate m Src8.c)).drop k) := by
  have hno_c : ∀ n : ℕ, ¬ IsFactor [true, true, true] (hMap (List.replicate n Src8.c)) := by
    intro n ⟨q₁, q₂, hq⟩
    induction n generalizing q₁ with
    | zero => simp [hMap_nil] at hq
    | succ n ih =>
      rw [List.replicate_succ, show hMap (.c :: List.replicate n .c) =
        hDict .c ++ hMap (List.replicate n .c) by rfl] at hq
      cases q₁ with
      | nil => simp [hDict] at hq
      | cons b0 q₁' =>
        cases q₁' with
        | nil => simp [hDict] at hq
        | cons b1 q₁'' =>
          cases q₁'' with
          | nil => simp [hDict] at hq
          | cons b2 q₁''' =>
            simp only [hDict, List.cons_append, List.cons.injEq] at hq
            exact ih q₁''' (by simpa [List.append_assoc] using hq.2.2.2)
  intro hfac
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
  · rcases hfac with ⟨q₁, q₂, hq⟩
    change q₁ ++ [true, true, true] ++ q₂ = [true, true, false] ++ hMap (List.replicate m Src8.c) at hq
    cases q₁ with
    | nil => simp at hq
    | cons b0 q₁' =>
      cases q₁' with
      | nil => simp at hq
      | cons b1 q₁'' =>
        cases q₁'' with
        | nil => simp at hq
        | cons b2 q₁''' =>
          simp only [List.cons_append, List.cons.injEq] at hq
          exact hno_c m ⟨q₁''', q₂, by simpa [List.append_assoc] using hq.2.2.2⟩
  · rcases hfac with ⟨q₁, q₂, hq⟩
    change q₁ ++ [true, true, true] ++ q₂ = [true, false] ++ hMap (List.replicate m Src8.c) at hq
    cases q₁ with
    | nil => simp at hq
    | cons b0 q₁' =>
      cases q₁' with
      | nil => simp at hq
      | cons b1 q₁'' =>
        simp only [List.cons_append, List.cons.injEq] at hq
        exact hno_c m ⟨q₁'', q₂, by simpa [List.append_assoc] using hq.2.2⟩
  · rcases hfac with ⟨q₁, q₂, hq⟩
    change q₁ ++ [true, true, true] ++ q₂ = [false] ++ hMap (List.replicate m Src8.c) at hq
    cases q₁ with
    | nil => simp at hq
    | cons b0 q₁' =>
      simp only [List.cons_append, List.cons.injEq] at hq
      exact hno_c m ⟨q₁', q₂, by simpa [List.append_assoc] using hq.2⟩
  · rw [List.drop_append, List.drop_of_length_le (by simp [hDict]; omega), List.nil_append] at hfac
    have hfac_suf : IsFactor ((hMap (List.replicate m Src8.c)).drop (k - (hDict .d).length))
        (hMap (List.replicate m Src8.c)) :=
      isFactor_of_suffix ⟨(hMap (List.replicate m Src8.c)).take (k - (hDict .d).length),
        List.take_append_drop _ _⟩
    exact hno_c m (hfac.trans hfac_suf)

private theorem no_six_trues_e_f_liftSigma :
    ∀ (m : ℕ) (y : List Bool),
      ¬ IsFactor [true, true, true, true, true, true]
        (hMap (List.replicate m Src8.e ++ [Src8.f] ++ liftSigma y)) := by
  have hno_y : ∀ (z : List Bool),
      ¬ IsFactor [true, true] (hMap (liftSigma z)) := by
    intro z ⟨q₁, q₂, hq⟩
    induction z generalizing q₁ with
    | nil => simp [liftSigma, hMap_nil] at hq
    | cons b z ih =>
      rw [show hMap (liftSigma (b :: z)) = hDict (sigmaToSrc8 b) ++ hMap (liftSigma z) by rfl] at hq
      cases b
      · cases q₁ with
        | nil => simp [sigmaToSrc8, hDict] at hq
        | cons b0 q₁' =>
          simp only [sigmaToSrc8, hDict, List.cons_append, List.cons.injEq] at hq
          exact ih q₁' (by simpa [List.append_assoc] using hq.2)
      · cases q₁ with
        | nil => simp [sigmaToSrc8, hDict] at hq
        | cons b0 q₁' =>
          cases q₁' with
          | nil => simp [sigmaToSrc8, hDict] at hq
          | cons b1 q₁'' =>
            simp only [sigmaToSrc8, hDict, List.cons_append, List.cons.injEq] at hq
            exact ih q₁'' (by simpa [List.append_assoc] using hq.2.2)
  have hno_fy : ∀ (z : List Bool),
      ¬ IsFactor [true, true, true, true, true, true] (hDict .f ++ hMap (liftSigma z)) := by
    intro z ⟨q₁, q₂, hq⟩
    cases q₁ with
    | nil => simp [hDict] at hq
    | cons b0 q₁' =>
      cases q₁' with
      | nil => simp [hDict] at hq
      | cons b1 q₁'' =>
        cases q₁'' with
        | nil => simp [hDict] at hq
        | cons b2 q₁''' =>
          cases q₁''' with
          | nil => simp [hDict] at hq
          | cons b3 q₁'''' =>
            cases q₁'''' with
            | nil => simp [hDict] at hq
            | cons b4 q₁''''' =>
              cases q₁''''' with
              | nil => simp [hDict] at hq
              | cons b5 q₁'''''' =>
                simp only [hDict, List.cons_append, List.cons.injEq] at hq
                exact hno_y z ⟨q₁'''''', [true, true, true, true] ++ q₂,
                  by simpa [List.append_assoc] using hq.2.2.2.2.2.2⟩
  intro m y hfac
  rw [hMap_append, hMap_append] at hfac
  have hf : hMap [Src8.f] = hDict .f := by simp [hMap, extendHom]
  rw [hf] at hfac
  induction m with
  | zero =>
    simp only [List.replicate_zero, hMap_nil, List.nil_append] at hfac
    exact hno_fy y hfac
  | succ m ih =>
    rw [List.replicate_succ, show hMap (.e :: List.replicate m .e) =
      hDict .e ++ hMap (List.replicate m .e) by rfl, List.append_assoc] at hfac
    rcases hfac with ⟨q₁, q₂, hq⟩
    cases q₁ with
    | nil => simp [hDict] at hq
    | cons b0 q₁' =>
      cases q₁' with
      | nil => simp [hDict] at hq
      | cons b1 q₁'' =>
        cases q₁'' with
        | nil => simp [hDict] at hq
        | cons b2 q₁''' =>
          cases q₁''' with
          | nil => simp [hDict] at hq
          | cons b3 q₁'''' =>
            cases q₁'''' with
            | nil => simp [hDict] at hq
            | cons b4 q₁''''' =>
              have he : hDict .e = [true, true, true, true, false] := rfl
              rw [he] at hq
              simp only [List.cons_append, List.cons.injEq] at hq
              exact ih ⟨q₁''''', q₂, by simpa [List.append_assoc] using hq.2.2.2.2.2⟩

private theorem no_five_trues_e_f_liftSigma_prefix (m : ℕ) (y : List Bool) (r : ℕ)
    (_hr : r < (hMap (List.replicate m Src8.e ++ [Src8.f] ++ liftSigma y)).length) :
    ¬ IsFactor [true, true, true, true, true, true]
      ((hMap (List.replicate m Src8.e ++ [Src8.f] ++ liftSigma y)).take r) := by
  intro hfac
  exact no_six_trues_e_f_liftSigma m y
    (hfac.trans (isFactor_of_prefix ⟨_, List.take_append_drop r _⟩))

/-- **Left test characterization (Section 5, p. 5)**:
For any `I ⊆ taggedI`, `J ⊆ taggedJ` containing `[]`, any nonempty red suffix clique `S` whose
elements are tagged in `I`, and any binary `Σ`-word `w : List Bool`, the left test word
`x = hMap (liftSigma w ++ [d] ++ c^(cliqueIndex S))` has `(x.drop i ++ s) ∈ W*` iff `i` is either
an aligned cut `w.drop k ∈ S` or an unaligned split in `b1` with `false :: w.drop (k + 1) ∈ S`. -/
private theorem left_test_cut_iff
    {I J : Set (List Src8)}
    (hI_sub : I ⊆ taggedI) (hJ_sub : J ⊆ taggedJ)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {s : List Bin} (hs_eq : ∃ u_Q : List Src8, s = hMap ([Src8.a] ++ u_Q ++ [.b0, .a]))
    (S : Finset (List Bool)) (_hS_ne : S.Nonempty)
    (hS_in_I : ∀ i ∈ S, liftSigma i ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c ∈ I)
    (w : List Bool) :
    let x := hMap (liftSigma w ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c)
    ∀ i : Fin x.length,
      (x.drop i ++ s ∈ WordMonoid (hMap '' taggedSourceCode I J)) ↔
      ((∃ k : Fin (w.length + 1),
          i.1 = (hMap (liftSigma (w.take k))).length ∧ w.drop k ∈ S) ∨
       (∃ k : Fin w.length, w[k] = true ∧
          i.1 = (hMap (liftSigma (w.take k)) ++ [true]).length ∧
          false :: w.drop (k.val + 1) ∈ S)) := by
  intro x i
  rcases hs_eq with ⟨u_Q, hs⟩
  have hI : I ⊆ UnmarkedWords := hI_sub.trans taggedI_subset_unmarked
  let W := hMap '' taggedSourceCode I J
  have hsplit_head : ∀ {z : List Src8}, z ∈ taggedSourceCode I J →
      ∃ i₀ m₀ j₀, i₀ ∈ I ∧ m₀ ∈ WordMonoid (langMul (interiorGap I J) {[Src8.a]}) ∧ j₀ ∈ J ∧
        z = i₀ ++ [Src8.a] ++ m₀ ++ j₀ := by
    rintro z ⟨i₀, hi₀, _, ⟨_, rfl, _, ⟨m₀, hm₀, j₀, hj₀, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i₀, m₀, j₀, hi₀, hm₀, hj₀, by simp [List.append_assoc]⟩
  have hx_split : x = hMap (liftSigma w) ++ (hDict .d ++
      hMap (List.replicate (cliqueIndex S) Src8.c)) := by
    simp only [x, hMap_append]
    have hd : hMap [Src8.d] = hDict .d := by simp [hMap, extendHom]
    rw [hd, List.append_assoc]
  have hcm_ne : hMap (List.replicate (cliqueIndex S) Src8.c) ≠ [] := by
    have hcpos : 0 < cliqueIndex S := cliqueIndex_pos S
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcpos.ne'
    rw [hm, List.replicate_succ]
    simp [hMap, extendHom, hDict]
  have hcm_last : (hMap (List.replicate (cliqueIndex S) Src8.c)).getLast? = some false := by
    have hcpos : 0 < cliqueIndex S := cliqueIndex_pos S
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcpos.ne'
    rw [hm, List.replicate_succ', hMap_append]
    have hc : hMap [Src8.c] = [true, true, false] := by simp [hMap, extendHom, hDict]
    rw [hc]
    simp
  have hdrop_ne : x.drop i ≠ [] := by
    intro h0
    have hle : x.length ≤ i.1 := List.drop_eq_nil_iff.mp h0
    exact absurd i.isLt (Nat.not_lt.mpr hle)
  have hx_drop_last : (x.drop i).getLast? = some false := by
    have hdc_ne : hDict .d ++ hMap (List.replicate (cliqueIndex S) Src8.c) ≠ [] := by
      simp [hDict]
    have hx_last : x.getLast? = some false := by
      rw [hx_split, List.getLast?_append_of_ne_nil _ hdc_ne,
        List.getLast?_append_of_ne_nil _ hcm_ne]
      exact hcm_last
    have htake_drop := List.take_append_drop i.1 x
    have this := congrArg List.getLast? htake_drop
    rw [List.getLast?_append_of_ne_nil _ hdrop_ne] at this
    exact this.trans hx_last
  have hx_drop_split : x.drop i = (x.drop i).dropLast ++ [false] := by
    have h1 := List.dropLast_append_getLast hdrop_ne
    have h2 : (x.drop i).getLast hdrop_ne = false := by
      have := List.getLast?_eq_some_getLast hdrop_ne
      rw [hx_drop_last] at this
      exact Option.some.inj this.symm
    rw [h2] at h1
    exact h1.symm
  constructor
  · intro hmem
    rcases hmem with ⟨ws, hws, hflat⟩
    have hex_src : ∃ ws_s : List (List Src8),
        (∀ z ∈ ws_s, z ∈ taggedSourceCode I J) ∧ ws_s.map hMap = ws := by
      clear hflat
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons b bs ih =>
        obtain ⟨z, hz, rfl⟩ := hws b (by simp)
        obtain ⟨zs, hzs, hmap⟩ := ih (fun c hc => hws c (by simp [hc]))
        exact ⟨z :: zs, fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hz
          · exact hzs c hc, by simp [hmap]⟩
    obtain ⟨ws_s, hws_s, rfl⟩ := hex_src
    have hmap_flat : ∀ l : List (List Src8), (l.map hMap).flatten = hMap l.flatten := by
      intro l
      induction l with
      | nil => simp [hMap_nil]
      | cons z zs ih => simp [hMap_append, ih]
    have hflat_eq : hMap ws_s.flatten = x.drop i ++ s := by
      rwa [← hmap_flat]
    cases ws_s with
    | nil =>
      have hlen := congrArg List.length hflat_eq
      simp [hs, hMap_append, hMap, extendHom, hDict] at hlen
    | cons z₁ ws_s' =>
      obtain ⟨i₀, m₀, j₀, hi₀, hm₀, hj₀, rfl⟩ := hsplit_head (hws_s z₁ (by simp))
      have hflat_z : hMap (i₀ ++ [Src8.a] ++ (m₀ ++ j₀ ++ ws_s'.flatten)) = x.drop i ++ s := by
        simpa [List.flatten_cons, List.append_assoc, hMap_append] using hflat_eq
      have hflat_false : hMap (i₀ ++ [Src8.a] ++ (m₀ ++ j₀ ++ ws_s'.flatten)) =
          (x.drop i).dropLast ++ [false] ++ (hDict .a ++ hMap (u_Q ++ [.b0, .a])) := by
        rw [hflat_z]
        conv_lhs => rw [hx_drop_split, hs]
        simp only [hMap_append, List.append_assoc]
        rfl
      obtain ⟨p₁, p₂, hp_eq, hp₁, hp₂⟩ := hMap_split_after_false _ _ _ hflat_false
      obtain ⟨p₂', rfl, _⟩ := hMap_eq_hDict_append p₂ .a _ hp₂
      have hp₁_no_a : Src8.a ∉ p₁ := by
        intro ha
        obtain ⟨r₁, r₂, hr₁₂⟩ := List.append_of_mem ha
        have hfac_a : IsFactor (hDict .a) (x.drop i) := by
          rw [hx_drop_split, ← hp₁, hr₁₂, hMap_append,
            show hMap (Src8.a :: r₂) = hDict Src8.a ++ hMap r₂ by rfl]
          exact ⟨hMap r₁, hMap r₂, by simp [List.append_assoc]⟩
        have hno_tttt_w : ∀ u : List Bool, ¬ IsFactor [true, true, true, true] (hMap (liftSigma u)) := by
          intro u ⟨q₁, q₂, hq⟩
          induction u generalizing q₁ with
          | nil => simp [liftSigma, hMap_nil] at hq
          | cons b u ih =>
            rw [show hMap (liftSigma (b :: u)) = hDict (sigmaToSrc8 b) ++ hMap (liftSigma u) by rfl] at hq
            cases b
            · cases q₁ with
              | nil => simp [sigmaToSrc8, hDict] at hq
              | cons b0 q₁' =>
                simp only [sigmaToSrc8, hDict, List.cons_append, List.cons.injEq] at hq
                exact ih q₁' (by simpa [List.append_assoc] using hq.2)
            · cases q₁ with
              | nil => simp [sigmaToSrc8, hDict] at hq
              | cons b0 q₁' =>
                cases q₁' with
                | nil => simp [sigmaToSrc8, hDict] at hq
                | cons b1 q₁'' =>
                  simp only [sigmaToSrc8, hDict, List.cons_append, List.cons.injEq] at hq
                  exact ih q₁'' (by simpa [List.append_assoc] using hq.2.2)
        have hno_tttt_x : ¬ IsFactor [true, true, true, true] x := by
          intro hfac
          rw [hx_split] at hfac
          rcases isFactor_append_split hfac with hL | hR | ⟨v₁, _v₂, hv₁, _hv₂, hsplit, hv₁_suf, _hv₂_pref⟩
          · exact hno_tttt_w w hL
          · exact no_four_trues_hDict_d_c (cliqueIndex S) hR
          · have hw_ne : w ≠ [] := by
              intro hw0
              subst hw0
              rcases hv₁_suf with ⟨p, hp⟩
              simp [liftSigma, hMap_nil] at hp
              exact hv₁ hp.2
            have hfalse_last : (hMap (liftSigma w)).getLast? = some false :=
              hMap_liftSigma_getLast_false hw_ne
            have hv₁_last_f : v₁.getLast? = some false := by
              rcases hv₁_suf with ⟨p, hp⟩
              have := congrArg List.getLast? hp
              rw [List.getLast?_append_of_ne_nil _ hv₁] at this
              exact this.trans hfalse_last
            have hfalse_in_v₁ : false ∈ v₁ := List.mem_of_getLast? hv₁_last_f
            have hfalse_in_tt : false ∈ [true, true, true, true] := by
              rw [hsplit]
              simp [hfalse_in_v₁]
            simp at hfalse_in_tt
        have htttt_a : IsFactor [true, true, true, true] (hDict .a) :=
          ⟨[], [true, true, false], rfl⟩
        exact hno_tttt_x (htttt_a.trans (hfac_a.trans (isFactor_of_suffix ⟨x.take i, List.take_append_drop _ _⟩)))
      have hp₁_unm : p₁ ∈ UnmarkedWords := by
        intro x_c hc
        cases x_c <;> simp [isUnmarkedLetter]
        exact hp₁_no_a hc
      have hp_eq' : p₁ ++ [Src8.a] ++ p₂' = i₀ ++ [Src8.a] ++ (m₀ ++ j₀ ++ ws_s'.flatten) := by
        simpa [List.append_assoc] using hp_eq.symm
      obtain ⟨hp₁_eq, _⟩ := unmarked_append_a_inj hp₁_unm (hI hi₀) hp_eq'
      have hi₀_map : hMap i₀ = x.drop i := by rw [← hp₁_eq, hp₁, ← hx_drop_split]
      have hi₀_ne : i₀ ≠ [] := by
        intro h0
        subst h0
        rw [hMap_nil] at hi₀_map
        exact hdrop_ne hi₀_map.symm
      have hi₀_tagged := hI_sub hi₀
      rcases hi₀_tagged with rfl | ⟨S', i', hS', hi', rfl⟩
      · exact absurd rfl hi₀_ne
      have hi_le_w : i.1 ≤ (hMap (liftSigma w)).length := by
        by_contra hgt
        have hlt : (hMap (liftSigma w)).length < i.1 := Nat.lt_of_not_ge hgt
        have hdx : x.drop i = (hDict .d ++ hMap (List.replicate (cliqueIndex S) Src8.c)).drop
            (i.1 - (hMap (liftSigma w)).length) := by
          rw [congrArg (List.drop i.1) hx_split, List.drop_append,
            List.drop_of_length_le hlt.le, List.nil_append]
        have httt_d : IsFactor [true, true, true] (x.drop i) := by
          rw [← hi₀_map, hMap_append, hMap_append]
          have hd : hMap [Src8.d] = hDict .d := by simp [hMap, extendHom]
          rw [hd]
          have h1 : IsFactor [true, true, true] (hDict .d) := ⟨[], [false], rfl⟩
          exact h1.trans (⟨hMap (liftSigma i'), hMap (List.replicate (cliqueIndex S') Src8.c), rfl⟩)
        rw [hdx] at httt_d
        exact no_three_trues_drop_d_c (cliqueIndex S) (i.1 - (hMap (liftSigma w)).length)
          (by omega) httt_d
      have hdrop_split : x.drop i = (hMap (liftSigma w)).drop i ++
          (hDict .d ++ hMap (List.replicate (cliqueIndex S) Src8.c)) := by
        rw [congrArg (List.drop i.1) hx_split, List.drop_append_of_le_length hi_le_w]
      rw [hdrop_split] at hi₀_map
      rcases hMap_liftSigma_split_at w i.1 hi_le_w with ⟨k, htk, hdk⟩ | ⟨k, hk_true, htk, hdk⟩
      · left
        have hk_len : i.1 = (hMap (liftSigma (w.take k))).length := by
          rw [← htk, List.length_take_of_le hi_le_w]
        rw [hdk] at hi₀_map
        have hsrc_eq : liftSigma i' ++ [Src8.d] ++ List.replicate (cliqueIndex S') Src8.c =
            liftSigma (w.drop k) ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c := by
          apply hMap_injective
          have hd : ∀ m, hMap (Src8.d :: List.replicate m Src8.c) =
              hDict Src8.d ++ hMap (List.replicate m Src8.c) := fun m => rfl
          simpa [hMap_append, List.append_assoc, hd] using hi₀_map
        have hlen_d : (liftSigma i').length = (liftSigma (w.drop k)).length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hd : Src8.d ∈ liftSigma (w.drop k) := by
              have hidx := congrArg (fun l : List Src8 => l[(liftSigma i').length]?) hsrc_eq
              simp only [List.append_assoc] at hidx
              rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_append_left hlt] at hidx
              change some Src8.d = (liftSigma (w.drop k))[(liftSigma i').length]? at hidx
              exact List.mem_of_getElem? hidx.symm
            exact Src8_d_not_mem_liftSigma _ hd
          · have hd : Src8.d ∈ liftSigma i' := by
              have hidx := congrArg (fun l : List Src8 => l[(liftSigma (w.drop k)).length]?) hsrc_eq
              simp only [List.append_assoc] at hidx
              rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _),
                Nat.sub_self] at hidx
              change (liftSigma i')[(liftSigma (w.drop k)).length]? = some Src8.d at hidx
              exact List.mem_of_getElem? hidx
            exact Src8_d_not_mem_liftSigma _ hd
        have hsplit := List.append_inj (by simpa [List.append_assoc] using hsrc_eq) hlen_d
        have hi'_eq : i' = w.drop k := liftSigma_injective hsplit.1
        have hrep_eq : List.replicate (cliqueIndex S') Src8.c =
            List.replicate (cliqueIndex S) Src8.c := (List.cons.inj hsplit.2).2
        have hS_eq : S' = S := by
          apply cliqueIndex_injective
          have := congrArg List.length hrep_eq
          simpa [List.length_replicate] using this
        exact ⟨k, hk_len, by rwa [← hS_eq, ← hi'_eq]⟩
      · right
        have hk_len : i.1 = (hMap (liftSigma (w.take k)) ++ [true]).length := by
          rw [← htk, List.length_take_of_le hi_le_w]
        rw [hdk] at hi₀_map
        have hsrc_eq : liftSigma i' ++ [Src8.d] ++ List.replicate (cliqueIndex S') Src8.c =
            liftSigma (false :: w.drop (k.val + 1)) ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c := by
          apply hMap_injective
          have hd : ∀ m, hMap (Src8.d :: List.replicate m Src8.c) =
              hDict Src8.d ++ hMap (List.replicate m Src8.c) := fun m => rfl
          simpa [hMap_append, List.append_assoc, hd] using hi₀_map
        have hlen_d : (liftSigma i').length = (liftSigma (false :: w.drop (k.val + 1))).length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hd : Src8.d ∈ liftSigma (false :: w.drop (k.val + 1)) := by
              have hidx := congrArg (fun l : List Src8 => l[(liftSigma i').length]?) hsrc_eq
              simp only [List.append_assoc] at hidx
              rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_append_left hlt] at hidx
              change some Src8.d = (liftSigma (false :: w.drop (k.val + 1)))[(liftSigma i').length]? at hidx
              exact List.mem_of_getElem? hidx.symm
            exact Src8_d_not_mem_liftSigma _ hd
          · have hd : Src8.d ∈ liftSigma i' := by
              have hidx := congrArg (fun l : List Src8 => l[(liftSigma (false :: w.drop (k.val + 1))).length]?) hsrc_eq
              simp only [List.append_assoc] at hidx
              rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _),
                Nat.sub_self] at hidx
              change (liftSigma i')[(liftSigma (false :: w.drop (k.val + 1))).length]? = some Src8.d at hidx
              exact List.mem_of_getElem? hidx
            exact Src8_d_not_mem_liftSigma _ hd
        have hsplit := List.append_inj (by simpa [List.append_assoc] using hsrc_eq) hlen_d
        have hi'_eq : i' = false :: w.drop (k.val + 1) := liftSigma_injective hsplit.1
        have hrep_eq : List.replicate (cliqueIndex S') Src8.c =
            List.replicate (cliqueIndex S) Src8.c := (List.cons.inj hsplit.2).2
        have hS_eq : S' = S := by
          apply cliqueIndex_injective
          have := congrArg List.length hrep_eq
          simpa [List.length_replicate] using this
        exact ⟨k, hk_true, hk_len, by rwa [← hS_eq, ← hi'_eq]⟩
  · have hleft_in : ∀ (v : List Bool), v ∈ S →
        hMap (liftSigma v ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c) ++ s ∈ WordMonoid W := by
      intro v hv
      have h12 : (liftSigma v ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c) ++
          [Src8.a] ++ [] ++ (u_Q ++ [Src8.b0]) ++ [Src8.a] ++ [] ∈
          WordMonoid (taggedSourceCode I J) :=
        taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 (u_Q ++ [Src8.b0]).length
          (u_Q ++ [Src8.b0]) (le_refl _) _ (hS_in_I v hv) [] (nil_mem_wordMonoid _) [] hJ0
      have hmem : hMap ((liftSigma v ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c) ++
          ([Src8.a] ++ u_Q ++ [.b0, .a])) ∈ WordMonoid W :=
        hMap_wordMonoid_subset ⟨_, by simpa [List.append_assoc] using h12, rfl⟩
      rwa [hMap_append, ← hs] at hmem
    rintro (⟨k, hk_len, hk_S⟩ | ⟨k, hk_true, hk_len, hk_S⟩)
    · have htake_eq : hMap (liftSigma (w.take k)) ++ hMap (liftSigma (w.drop k)) =
          hMap (liftSigma w) := by
        rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
      have hdrop_x : x.drop i = hMap (liftSigma (w.drop k) ++ [Src8.d] ++
          List.replicate (cliqueIndex S) Src8.c) := by
        have hx_eq' : x = hMap (liftSigma (w.take k)) ++
            hMap (liftSigma (w.drop k) ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c) := by
          rw [hx_split, ← htake_eq, hMap_append, hMap_append]
          simp [hMap, extendHom, List.append_assoc]
        rw [hk_len, hx_eq', List.drop_left]
      rw [hdrop_x]
      exact hleft_in (w.drop k) hk_S
    · have hk_val : w.take (k.val + 1) = w.take k ++ [true] := by
        have hts := List.take_succ_eq_append_getElem k.2
        have hkw : w[k.val] = true := hk_true
        rw [hkw] at hts
        exact hts
      have hsplit : w = w.take k ++ [true] ++ w.drop (k.val + 1) := by
        rw [← hk_val, List.take_append_drop]
      have htake_eq : (hMap (liftSigma (w.take k)) ++ [true]) ++
          hMap (liftSigma (false :: w.drop (k.val + 1))) = hMap (liftSigma w) := by
        conv_rhs => rw [hsplit]
        simp only [liftSigma_append, hMap_append, List.append_assoc]
        rfl
      have hdrop_x : x.drop i = hMap (liftSigma (false :: w.drop (k.val + 1)) ++
          [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c) := by
        have hx_eq' : x = (hMap (liftSigma (w.take k)) ++ [true]) ++
            hMap (liftSigma (false :: w.drop (k.val + 1)) ++
              [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c) := by
          rw [hx_split, ← htake_eq, hMap_append, hMap_append]
          simp [hMap, extendHom, List.append_assoc]
        rw [hk_len, hx_eq', List.drop_left]
      rw [hdrop_x]
      exact hleft_in (false :: w.drop (k.val + 1)) hk_S

/-- **Right test characterization (Section 5, p. 5)**:
For any `I ⊆ taggedI`, `J ⊆ taggedJ` containing `[]`, any nonempty blue prefix clique `T` whose
elements are tagged in `J`, and any binary `Σ`-word `w : List Bool`, the right test word
`y = hMap (e^(cliqueIndex T) ++ [f] ++ liftSigma w)` has `(t ++ y.take (i + 1)) ∈ W*` iff `i` is
an aligned source cut `(hMap (liftSigma (w.take k))).length + (hMap (e^(cliqueIndex T) ++ [f])).length - 1`
(specifically `y.take (i + 1) = hMap (e^(cliqueIndex T) ++ [f] ++ liftSigma (w.take k))`)
with `w.take k ∈ T` and `0 < k` (or if `k = 0`, wait: `[]` is NOT in `T`? Wait: if `[] ∈ T` then `k = 0` could still happen!
Wait: if `k = 0` and `[] ∈ T`, `y.take (i + 1)` ends at `f`, so `i + 1 = |hMap(e^m f)|`). -/
private theorem right_test_cut_iff
    {I J : Set (List Src8)}
    (_hI_sub : I ⊆ taggedI) (hJ_sub : J ⊆ taggedJ)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {t : List Bin} (ht_eq : ∃ u_P : List Src8, t = hMap ([Src8.a] ++ u_P ++ [.a]))
    (T : Finset (List Bool)) (_hT_ne : T.Nonempty)
    (hT_in_J : ∀ j ∈ T, List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma j ∈ J)
    (w : List Bool) :
    let y := hMap (List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma w)
    ∀ i : Fin y.length,
      (t ++ y.take (i.val + 1) ∈ WordMonoid (hMap '' taggedSourceCode I J)) ↔
      (∃ k : Fin (w.length + 1),
        y.take (i.val + 1) =
          hMap (List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma (w.take k)) ∧
        w.take k ∈ T) := by
  intro y i
  rcases ht_eq with ⟨u_P, ht⟩
  have hJ : J ⊆ UnmarkedWords := hJ_sub.trans taggedJ_subset_unmarked
  let W := hMap '' taggedSourceCode I J
  constructor
  · intro hmem
    rcases hmem with ⟨ws, hws, hflat⟩
    have hex_src : ∃ ws_s : List (List Src8),
        (∀ z ∈ ws_s, z ∈ taggedSourceCode I J) ∧ ws_s.map hMap = ws := by
      clear hflat
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons b bs ih =>
        obtain ⟨z, hz, rfl⟩ := hws b (by simp)
        obtain ⟨zs, hzs, hmap⟩ := ih (fun c hc => hws c (by simp [hc]))
        exact ⟨z :: zs, fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hz
          · exact hzs c hc, by simp [hmap]⟩
    obtain ⟨ws_s, hws_s, rfl⟩ := hex_src
    have hmap_flat : ∀ l : List (List Src8), (l.map hMap).flatten = hMap l.flatten := by
      intro l
      induction l with
      | nil => simp [hMap_nil]
      | cons z zs ih => simp [hMap_append, ih]
    have hflat_eq : hMap ws_s.flatten = t ++ y.take (i.val + 1) := by
      rwa [← hmap_flat]
    have ht_src : t = hMap ([Src8.a] ++ u_P ++ [Src8.a]) := ht
    have hflat_pref : hMap ws_s.flatten = hMap ([Src8.a] ++ u_P ++ [Src8.a]) ++ y.take (i.val + 1) := by
      rw [hflat_eq, ht_src]
    obtain ⟨u₃, hu₃_eq, hu₃_map⟩ := hMap_append_prefix_eq ([Src8.a] ++ u_P ++ [Src8.a]) ws_s.flatten _ hflat_pref
    have hu₃_no_a : Src8.a ∉ u₃ := by
      intro ha
      obtain ⟨r₁, r₂, hr₁₂⟩ := List.append_of_mem ha
      have hfac_a : IsFactor (hDict .a) (y.take (i.val + 1)) := by
        rw [← hu₃_map, hr₁₂, hMap_append,
          show hMap (Src8.a :: r₂) = hDict Src8.a ++ hMap r₂ by rfl]
        exact ⟨hMap r₁, hMap r₂, by simp [List.append_assoc]⟩
      have h6t : IsFactor [true, true, true, true, true, true] (hDict .a) :=
        ⟨[], [false], rfl⟩
      have hlt : i.val + 1 ≤ y.length := i.2
      by_cases heq : i.val + 1 = y.length
      · rw [heq, List.take_length] at hfac_a
        exact no_six_trues_e_f_liftSigma (cliqueIndex T) w (h6t.trans hfac_a)
      · have hi_lt : i.val + 1 < y.length := Nat.lt_of_le_of_ne hlt heq
        exact no_five_trues_e_f_liftSigma_prefix (cliqueIndex T) w (i.val + 1) hi_lt
          (h6t.trans hfac_a)
    have hws_s_ne : ws_s ≠ [] := by
      intro h0
      subst h0
      simp at hu₃_eq
    obtain ⟨ws_pre, z_last, hws_split⟩ := List.eq_nil_or_concat ws_s |>.resolve_left hws_s_ne
    have hz_last_mem : z_last ∈ taggedSourceCode I J := hws_s z_last (by rw [hws_split]; simp)
    rcases hz_last_mem with ⟨iL, hiL, _, ⟨_, rfl, _, ⟨mL, hmL, jL, hjL, rfl⟩, rfl⟩, rfl⟩
    have hflat_concat : ws_s.flatten =
        (ws_pre.flatten ++ iL ++ [Src8.a] ++ mL) ++ jL := by
      rw [hws_split]
      simp [List.append_assoc]
    have hmL_end_a : mL = [] ∨ ∃ mL', mL = mL' ++ [Src8.a] := by
      rcases hmL with ⟨gs, hgs, rfl⟩
      cases gs with
      | nil => left; rfl
      | cons g gs' =>
        obtain ⟨gs_pre, g_last, hgs_split⟩ := List.eq_nil_or_concat (g :: gs') |>.resolve_left (by simp)
        rcases hgs g_last (by rw [hgs_split]; simp) with ⟨u_g, _, a_g, ha_g, rfl⟩
        rw [Set.mem_singleton_iff] at ha_g
        subst ha_g
        right
        refine ⟨gs_pre.flatten ++ u_g, ?_⟩
        rw [hgs_split]
        simp [List.append_assoc]
    have hu₃_eq_jL : u₃ = jL := by
      have hjL_no_a : Src8.a ∉ jL := by
        intro ha
        exact absurd (hJ hjL .a ha) (by decide)
      have hsrc_split : ∃ pref : List Src8, ws_s.flatten = pref ++ [Src8.a] ++ jL := by
        rcases hmL_end_a with rfl | ⟨mL', rfl⟩
        · refine ⟨ws_pre.flatten ++ iL, ?_⟩
          rw [hflat_concat]
          simp [List.append_assoc]
        · refine ⟨ws_pre.flatten ++ iL ++ [Src8.a] ++ mL', ?_⟩
          rw [hflat_concat]
          simp [List.append_assoc]
      rcases hsrc_split with ⟨pref, hpref⟩
      have heq_a : (([Src8.a] ++ u_P) ++ [Src8.a]) ++ u₃ = (pref ++ [Src8.a]) ++ jL := by
        rw [← hu₃_eq, hpref]
      have hlen_a : ([Src8.a] ++ u_P).length = pref.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have ha_in : Src8.a ∈ u₃ := by
            have hidx := congrArg (fun l : List Src8 => l[pref.length]?) heq_a
            have hlen_lhs : (([Src8.a] ++ u_P) ++ [Src8.a]).length ≤ pref.length := by
              simp at hlt ⊢; omega
            rw [List.getElem?_append_right hlen_lhs,
              List.getElem?_append_left (by simp),
              List.getElem?_append_right (le_refl _), Nat.sub_self] at hidx
            exact List.mem_of_getElem? (by simpa using hidx)
          exact absurd ha_in hu₃_no_a
        · have ha_in : Src8.a ∈ jL := by
            have hidx := congrArg (fun l : List Src8 => l[([Src8.a] ++ u_P).length]?) heq_a
            have hlen_rhs : (pref ++ [Src8.a]).length ≤ ([Src8.a] ++ u_P).length := by
              simp at hgt ⊢; omega
            rw [List.getElem?_append_left (by simp),
              List.getElem?_append_right (le_refl _), Nat.sub_self,
              List.getElem?_append_right hlen_rhs] at hidx
            exact List.mem_of_getElem? (by simpa using hidx.symm)
          exact absurd ha_in hjL_no_a
      have heq_a' : ([Src8.a] ++ u_P) ++ ([Src8.a] ++ u₃) = pref ++ ([Src8.a] ++ jL) := by
        simpa [List.append_assoc] using heq_a
      have hsplit_a := List.append_inj heq_a' hlen_a
      exact (List.cons.inj hsplit_a.2).2
    have hjL_tagged := hJ_sub hjL
    have hjL_ne : jL ≠ [] := by
      intro h0
      rw [hu₃_eq_jL, h0, hMap_nil] at hu₃_map
      have := congrArg List.length hu₃_map
      rw [List.length_nil, List.length_take_of_le i.2] at this
      omega
    rcases hjL_tagged with rfl | ⟨T', j', hT', hj', rfl⟩
    · exact absurd rfl hjL_ne
    have hy_pref : hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma j') <+: y := by
      rw [hu₃_eq_jL] at hu₃_map
      exact ⟨y.drop (i.val + 1), by rw [hu₃_map, List.take_append_drop]⟩
    have hsrc_pref : (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma j') <+:
        (List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma w) :=
      hMap_prefix_of_hMap_prefix hy_pref
    rcases hsrc_pref with ⟨rem, hrem⟩
    have hlen_e : (List.replicate (cliqueIndex T') Src8.e).length =
        (List.replicate (cliqueIndex T) Src8.e).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hf : Src8.f ∈ List.replicate (cliqueIndex T) Src8.e := by
          have hidx := congrArg (fun l : List Src8 => l[(List.replicate (cliqueIndex T') Src8.e).length]?) hrem
          simp only [List.append_assoc] at hidx
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_append_left hlt] at hidx
          have h1 : (List.replicate (cliqueIndex T) Src8.e)[(List.replicate (cliqueIndex T') Src8.e).length]? =
              some Src8.f := by
            simpa using hidx.symm
          exact List.mem_of_getElem? h1
        rcases List.mem_replicate.mp hf with ⟨_, h⟩
        cases h
      · have hf : Src8.f ∈ List.replicate (cliqueIndex T') Src8.e := by
          have hidx := congrArg (fun l : List Src8 => l[(List.replicate (cliqueIndex T) Src8.e).length]?) hrem
          simp only [List.append_assoc] at hidx
          rw [List.getElem?_append_left hgt,
            List.getElem?_append_right (le_refl _), Nat.sub_self] at hidx
          have h1 : (List.replicate (cliqueIndex T') Src8.e)[(List.replicate (cliqueIndex T) Src8.e).length]? =
              some Src8.f := by
            simpa using hidx
          exact List.mem_of_getElem? h1
        rcases List.mem_replicate.mp hf with ⟨_, h⟩
        cases h
    have hT_eq : T' = T := by
      apply cliqueIndex_injective
      simpa [List.length_replicate] using hlen_e
    subst hT_eq
    have hrem_j : liftSigma j' ++ rem = liftSigma w := by
      simpa [List.append_assoc] using hrem
    have hj'_le : j'.length ≤ w.length := by
      have := congrArg List.length hrem_j
      simp only [List.length_append, liftSigma, List.length_map] at this
      omega
    have hj'_eq : j' = w.take j'.length := by
      apply liftSigma_injective
      have htake := congrArg (List.take (liftSigma j').length) hrem_j
      have hl : (liftSigma j' ++ rem).take (liftSigma j').length = liftSigma j' := List.take_left
      rw [hl] at htake
      have hlen_l : (liftSigma j').length = j'.length := by simp [liftSigma]
      rw [htake, hlen_l, liftSigma, ← List.map_take]
      rfl
    let k : Fin (w.length + 1) := ⟨j'.length, Nat.lt_succ_of_le hj'_le⟩
    refine ⟨k, ?_, ?_⟩
    · rw [← hu₃_map, hu₃_eq_jL, ← hj'_eq]
    · rwa [← hj'_eq]
  · rintro ⟨k, hk_take, hk_T⟩
    have hsrc : ([Src8.a] ++ u_P ++ [Src8.a]) ++
        (List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma (w.take k)) ∈
        WordMonoid (taggedSourceCode I J) := by
      have h12 := taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 u_P.length u_P (le_refl _)
        [] hI0 [] (nil_mem_wordMonoid _) _ (hT_in_J (w.take k) hk_T)
      simpa [List.append_assoc] using h12
    have hmem : hMap (([Src8.a] ++ u_P ++ [Src8.a]) ++
        (List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma (w.take k))) ∈ WordMonoid W :=
      hMap_wordMonoid_subset ⟨_, hsrc, rfl⟩
    rw [hMap_append, ← ht, ← hk_take] at hmem
    exact hmem

private noncomputable def V0_gen {W : Set (List Bin)} (F : BoundedThinComplexFactors W)
    (x : List Bool) : ℂ :=
  F.Q (hMap (liftSigma x))

private noncomputable def V1_gen {W : Set (List Bin)} (F : BoundedThinComplexFactors W)
    (x : List Bool) : ℂ :=
  F.Q (hMap (liftSigma x) ++ [true])

private noncomputable def U0_gen {W : Set (List Bin)} (F : BoundedThinComplexFactors W)
    (y : List Bool) : ℂ :=
  F.P (hMap (liftSigma y))

private noncomputable def meanV0_gen {W : Set (List Bin)} (F : BoundedThinComplexFactors W)
    (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ x : Fin k → Bool, ‖V0_gen F (List.ofFn x)‖

private noncomputable def meanV1_gen {W : Set (List Bin)} (F : BoundedThinComplexFactors W)
    (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ x : Fin k → Bool, ‖V1_gen F (List.ofFn x)‖

private noncomputable def meanU0_gen {W : Set (List Bin)} (F : BoundedThinComplexFactors W)
    (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ y : Fin k → Bool, ‖U0_gen F (List.ofFn y)‖

private theorem meanV0_gen_nonneg {W : Set (List Bin)} (F : BoundedThinComplexFactors W) (k : ℕ) :
    0 ≤ meanV0_gen F k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem meanV1_gen_nonneg {W : Set (List Bin)} (F : BoundedThinComplexFactors W) (k : ℕ) :
    0 ≤ meanV1_gen F k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem meanU0_gen_nonneg {W : Set (List Bin)} (F : BoundedThinComplexFactors W) (k : ℕ) :
    0 ≤ meanU0_gen F k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem meanV0_gen_zero {W : Set (List Bin)} (F : BoundedThinComplexFactors W) :
    meanV0_gen F 0 = 1 := by
  have h0 : ∀ x : Fin 0 → Bool, ‖V0_gen F (List.ofFn x)‖ = 1 := by
    intro x
    have hx : List.ofFn x = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hx, V0_gen, liftSigma_nil, hMap_nil, F.Q_nil, ← Complex.ofReal_one,
      Complex.norm_real, Real.norm_eq_abs, abs_one]
  simp only [meanV0_gen, pow_zero, one_mul]
  calc ∑ x : Fin 0 → Bool, ‖V0_gen F (List.ofFn x)‖
      = ∑ _x : Fin 0 → Bool, (1 : ℝ) := Finset.sum_congr rfl fun x _ => h0 x
    _ = 1 := by simp

private theorem meanU0_gen_zero {W : Set (List Bin)} (F : BoundedThinComplexFactors W) :
    meanU0_gen F 0 = 1 := by
  have h0 : ∀ y : Fin 0 → Bool, ‖U0_gen F (List.ofFn y)‖ = 1 := by
    intro y
    have hy : List.ofFn y = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hy, U0_gen, liftSigma_nil, hMap_nil, F.P_nil, ← Complex.ofReal_one,
      Complex.norm_real, Real.norm_eq_abs, abs_one]
  simp only [meanU0_gen, pow_zero, one_mul]
  calc ∑ y : Fin 0 → Bool, ‖U0_gen F (List.ofFn y)‖
      = ∑ _y : Fin 0 → Bool, (1 : ℝ) := Finset.sum_congr rfl fun y _ => h0 y
    _ = 1 := by simp

private def splitFinFunCut {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Fin n → Bool) ≃ (Fin k → Bool) × (Fin (n - k) → Bool) where
  toFun w := (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨k + j.1, by omega⟩)
  invFun p t := if ht : t.1 < k then p.1 ⟨t.1, ht⟩ else p.2 ⟨t.1 - k, by omega⟩
  left_inv w := by
    ext t
    by_cases ht : t.1 < k
    · simp [ht]
    · simp [ht, show k + (t.1 - k) = t.1 by omega]
  right_inv p := by
    ext t
    · simp [t.isLt]
    · simp [show ¬ k + t.1 < k by omega]

private theorem ofFn_splitFinFunCut_take {n k : ℕ} (hk : k ≤ n)
    (x : Fin k → Bool) (y : Fin (n - k) → Bool) :
    (List.ofFn ((splitFinFunCut k hk).symm (x, y))).take k = List.ofFn x := by
  apply List.ext_getElem
  · simp [hk]
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hik : i < k := by simpa using hi2
    simp [splitFinFunCut, hik]

private theorem ofFn_splitFinFunCut_drop {n k : ℕ} (hk : k ≤ n)
    (x : Fin k → Bool) (y : Fin (n - k) → Bool) :
    (List.ofFn ((splitFinFunCut k hk).symm (x, y))).drop k = List.ofFn y := by
  apply List.ext_getElem
  · simp [hk]
  · intro i hi1 hi2
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    simp [splitFinFunCut]

private def splitFinFunHead (r : ℕ) : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) where
  toFun y := (y 0, fun j => y ⟨1 + j.1, by omega⟩)
  invFun p t := if ht : t.1 = 0 then p.1 else p.2 ⟨t.1 - 1, by omega⟩
  left_inv y := by
    ext t
    by_cases ht : t.1 = 0
    · simp only [ht, ↓reduceDIte]
      exact congrArg y (Fin.ext ht.symm)
    · simp [ht, show 1 + (t.1 - 1) = t.1 by omega]
  right_inv p := by
    ext t
    · simp
    · simp

private theorem ofFn_splitFinFunHead {r : ℕ} (b : Bool) (y : Fin r → Bool) :
    List.ofFn ((splitFinFunHead r).symm (b, y)) = b :: List.ofFn y := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    cases i with
    | zero => simp [splitFinFunHead]
    | succ i' =>
      rw [List.getElem_cons_succ, List.getElem_ofFn]
      simp [splitFinFunHead]

private theorem sum_norm_cons_false_le (f : List Bool → ℝ) (hf : ∀ l, 0 ≤ f l) (m : ℕ) :
    ∑ r : Fin m → Bool, f (false :: List.ofFn r) ≤
    ∑ y : Fin (m + 1) → Bool, f (List.ofFn y) := by
  rw [← (splitFinFunHead m).symm.sum_comp, Fintype.sum_prod_type]
  have hpair : ∑ b : Bool, ∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (b, r))) =
      (∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (false, r)))) +
      (∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (true, r)))) := by
    simp [add_comm]
  rw [hpair]
  have h1 : ∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (false, r))) =
      ∑ r : Fin m → Bool, f (false :: List.ofFn r) :=
    Finset.sum_congr rfl fun r _ => by rw [ofFn_splitFinFunHead]
  have h2 : 0 ≤ ∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (true, r))) :=
    Finset.sum_nonneg fun r _ => hf _
  linarith

private def splitFinFunAt {n : ℕ} (k : Fin n) :
    (Fin n → Bool) ≃ (Fin k.1 → Bool) × Bool × (Fin (n - 1 - k.1) → Bool) where
  toFun w := (fun i => w ⟨i.1, by omega⟩, w k, fun j => w ⟨k.1 + 1 + j.1, by omega⟩)
  invFun p t :=
    if h1 : t.1 < k.1 then p.1 ⟨t.1, h1⟩
    else if h2 : t.1 = k.1 then p.2.1
    else p.2.2 ⟨t.1 - (k.1 + 1), by omega⟩
  left_inv w := by
    ext t
    dsimp
    by_cases h1 : t.1 < k.1
    · simp [h1]
    · by_cases h2 : t.1 = k.1
      · simp [h1, h2]
        exact congrArg w (Fin.ext h2.symm)
      · simp [h1, h2, show k.1 + 1 + (t.1 - (k.1 + 1)) = t.1 by omega]
  right_inv p := by
    rcases p with ⟨x, b, r⟩
    ext t
    · simp [t.isLt]
    · simp
    · simp [show ¬ k.1 + 1 + t.1 < k.1 by omega, show k.1 + 1 + t.1 ≠ k.1 by omega]

private theorem ofFn_splitFinFunAt_take {n : ℕ} (k : Fin n)
    (x : Fin k.1 → Bool) (b : Bool) (r : Fin (n - 1 - k.1) → Bool) :
    (List.ofFn ((splitFinFunAt k).symm (x, b, r))).take k.1 = List.ofFn x := by
  apply List.ext_getElem
  · simp [Nat.le_of_lt k.isLt]
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hik : i < k.1 := by simpa using hi2
    dsimp [splitFinFunAt]
    simp [hik]

private theorem ofFn_splitFinFunAt_drop {n : ℕ} (k : Fin n)
    (x : Fin k.1 → Bool) (b : Bool) (r : Fin (n - 1 - k.1) → Bool) :
    (List.ofFn ((splitFinFunAt k).symm (x, b, r))).drop (k.1 + 1) = List.ofFn r := by
  apply List.ext_getElem
  · have := k.isLt; simp; omega
  · intro i hi1 hi2
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    have h1 : ¬ k.1 + 1 + i < k.1 := by omega
    have h2 : k.1 + 1 + i ≠ k.1 := by omega
    dsimp [splitFinFunAt]
    simp [h1, h2]

private def splitFinFunSnoc (k : ℕ) : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool where
  toFun x := (fun i => x ⟨i.1, by omega⟩, x ⟨k, Nat.lt_succ_self k⟩)
  invFun p t := if ht : t.1 < k then p.1 ⟨t.1, ht⟩ else p.2
  left_inv x := by
    ext t
    dsimp
    by_cases ht : t.1 < k
    · simp [ht]
    · simp only [ht, ↓reduceDIte]
      have htk : t.1 = k := by omega
      exact congrArg x (Fin.ext htk.symm)
  right_inv p := by
    ext t
    · simp [t.isLt]
    · simp

private theorem ofFn_splitFinFunSnoc_cast {k : ℕ} (x : Fin k → Bool) (b : Bool) :
    ((splitFinFunSnoc k).symm (x, b)) ⟨k, Nat.lt_succ_self k⟩ = b := by
  simp [splitFinFunSnoc]

private theorem left_aligned_clique_sum_le
    {I J : Set (List Src8)}
    (hI_sub : I ⊆ taggedI) (hJ_sub : J ⊆ taggedJ)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hI_cliques : ∀ S : Finset (List Bool), IsRedSuffixClique S → (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ u ∈ S, liftSigma u ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c ∈ I)
    (F : BoundedThinComplexFactors (hMap '' taggedSourceCode I J))
    {s : List Bin} (hs_eq : ∃ u_Q : List Src8, s = hMap ([Src8.a] ++ u_Q ++ [.b0, .a]))
    (D_Q : ℝ) (hD_nonneg : 0 ≤ D_Q)
    (hcutQ : ∀ x : List Bin,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) * (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (x.drop i ++ s)‖ ≤ D_Q)
    (w : Fin (N + 1) → Bool) (b : Bool) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = b ∧ w m.succ = b),
      ‖V0_gen F ((List.ofFn w).take (m.1 + 1))‖ ≤ 4 * D_Q := by
  let W := hMap '' taggedSourceCode I J
  let wL : List Bool := List.ofFn w
  let T_b : Finset (Fin N) :=
    Finset.univ.filter (fun m : Fin N => w m.castSucc = b ∧ w m.succ = b)
  have hwL_len : wL.length = N + 1 := List.length_ofFn
  have hwL_get : ∀ (idx : ℕ) (hidx : idx < N + 1), wL[idx]'(by rw [hwL_len]; exact hidx) = w ⟨idx, hidx⟩ := by
    intro idx hidx
    exact List.getElem_ofFn (by rw [hwL_len]; exact hidx)
  apply sum_norm_le_four_mul_of_subsum_le T_b (fun m => V0_gen F (wL.take (m.1 + 1))) D_Q
  intro A hA
  by_cases hAne : A.Nonempty
  · let S' : Finset (List Bool) := A.image (fun m : Fin N => wL.drop (m.1 + 1))
    have hS'_ne : S'.Nonempty := hAne.image _
    have hS'_len : ∀ u ∈ S', u.length ≤ N := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
      rw [List.length_drop, hwL_len]
      omega
    have hS'_clique : IsRedSuffixClique S' := by
      refine ⟨hS'_ne, ?_⟩
      intro u₁ hu₁ u₂ hu₂ d hd_ne hd_eq
      rcases Finset.mem_image.mp hu₁ with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨m₂, hm₂, rfl⟩
      have hm₁T : m₁ ∈ T_b := hA hm₁
      have hm₂T : m₂ ∈ T_b := hA hm₂
      have hm₁_b : w m₁.castSucc = b := (Finset.mem_filter.mp hm₁T).2.1
      have hm₂_b : w m₂.succ = b := (Finset.mem_filter.mp hm₂T).2.2
      have hlen_lt : (wL.drop (m₁.1 + 1)).length < (wL.drop (m₂.1 + 1)).length := by
        have := congrArg List.length hd_eq
        rw [List.length_append] at this
        have hpos : 0 < d.length := List.length_pos_iff.mpr hd_ne
        omega
      have hm_lt : m₂.1 < m₁.1 := by
        simp only [List.length_drop, hwL_len] at hlen_lt
        have hm₁l := m₁.isLt; have hm₂l := m₂.isLt
        omega
      have hd_head : d.head? = some b := by
        have hh := congrArg List.head? hd_eq
        rw [List.head?_append_of_ne_nil _ hd_ne] at hh
        have hu₂_head : (wL.drop (m₂.1 + 1)).head? = some b := by
          have hlt : m₂.1 + 1 < wL.length := by rw [hwL_len]; omega
          rw [List.head?_drop, List.getElem?_eq_getElem hlt]
          have hget : wL[m₂.1 + 1]'hlt = b := by
            rw [hwL_get (m₂.1 + 1) (by omega)]
            exact hm₂_b
          simp [hget]
        exact hh.trans hu₂_head
      have hd_last : d.getLast? = some b := by
        have hsplit1 : wL.take (m₂.1 + 1) ++ d ++ wL.drop (m₁.1 + 1) =
            wL.take (m₁.1 + 1) ++ wL.drop (m₁.1 + 1) := by
          rw [List.append_assoc, hd_eq, List.take_append_drop, List.take_append_drop]
        have htake_eq : wL.take (m₂.1 + 1) ++ d = wL.take (m₁.1 + 1) :=
          List.append_cancel_right hsplit1
        have hl := congrArg List.getLast? htake_eq
        rw [List.getLast?_append_of_ne_nil _ hd_ne] at hl
        have hlast1 : (wL.take (m₁.1 + 1)).getLast? = some b := by
          have hlt : m₁.1 < wL.length := by rw [hwL_len]; omega
          rw [List.take_succ_eq_append_getElem hlt, List.getLast?_append_of_ne_nil _ (by simp)]
          have hget : wL[m₁.1]'hlt = b := by
            rw [hwL_get m₁.1 (by omega)]
            exact hm₁_b
          simp [hget]
        exact hl.trans hlast1
      rw [isRed, hd_head, hd_last]
      simp
    have hS'_in_I : ∀ u ∈ S', liftSigma u ++ [Src8.d] ++ List.replicate (cliqueIndex S') Src8.c ∈ I :=
      hI_cliques S' hS'_clique (fun u hu => (hS'_len u hu).trans (Nat.le_succ N))
    let x' : List Bin := hMap (liftSigma wL ++ [Src8.d] ++ List.replicate (cliqueIndex S') Src8.c)
    have hx'_split : x' = hMap (liftSigma wL) ++
        (hDict .d ++ hMap (List.replicate (cliqueIndex S') Src8.c)) := by
      simp only [x', hMap_append]
      have hd : hMap [Src8.d] = hDict .d := by simp [hMap, extendHom]
      rw [hd, List.append_assoc]
    let toCut : Fin N → Fin x'.length := fun m =>
      ⟨(hMap (liftSigma (wL.take (m.1 + 1)))).length, by
        have hp : hMap (liftSigma (wL.take (m.1 + 1))) <+: hMap (liftSigma wL) :=
          ⟨hMap (liftSigma (wL.drop (m.1 + 1))), by
            rw [← hMap_append, ← liftSigma_append, List.take_append_drop]⟩
        have hlen_w : (hMap (liftSigma (wL.take (m.1 + 1)))).length ≤ (hMap (liftSigma wL)).length :=
          hp.length_le
        have hlen_x : x'.length = (hMap (liftSigma wL)).length +
            (hDict .d ++ hMap (List.replicate (cliqueIndex S') Src8.c)).length := by
          rw [hx'_split, List.length_append]
        have hd_pos : 0 < (hDict .d ++ hMap (List.replicate (cliqueIndex S') Src8.c)).length := by
          simp [hDict]
        omega⟩
    have htoCut_inj : Function.Injective toCut := by
      intro m₁ m₂ h
      have hlen := congrArg Fin.val h
      change (hMap (liftSigma (wL.take (m₁.1 + 1)))).length =
          (hMap (liftSigma (wL.take (m₂.1 + 1)))).length at hlen
      have htake1 : (hMap (liftSigma wL)).take (hMap (liftSigma (wL.take (m₁.1 + 1)))).length =
          hMap (liftSigma (wL.take (m₁.1 + 1))) := by
        have hsplit : hMap (liftSigma (wL.take (m₁.1 + 1))) ++
            hMap (liftSigma (wL.drop (m₁.1 + 1))) = hMap (liftSigma wL) := by
          rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
        rw [← hsplit]; exact List.take_left
      have htake2 : (hMap (liftSigma wL)).take (hMap (liftSigma (wL.take (m₂.1 + 1)))).length =
          hMap (liftSigma (wL.take (m₂.1 + 1))) := by
        have hsplit : hMap (liftSigma (wL.take (m₂.1 + 1))) ++
            hMap (liftSigma (wL.drop (m₂.1 + 1))) = hMap (liftSigma wL) := by
          rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
        rw [← hsplit]; exact List.take_left
      have heq_map : hMap (liftSigma (wL.take (m₁.1 + 1))) = hMap (liftSigma (wL.take (m₂.1 + 1))) := by
        rw [← htake1, hlen, htake2]
      have heq_w : wL.take (m₁.1 + 1) = wL.take (m₂.1 + 1) := liftSigma_injective (hMap_injective heq_map)
      have hlw := congrArg List.length heq_w
      simp only [List.length_take, hwL_len] at hlw
      have hm₁l := m₁.isLt; have hm₂l := m₂.isLt
      exact Fin.ext (by omega)
    let gQ : Fin x'.length → ℂ := fun i =>
      F.Q (x'.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (x'.drop i ++ s)
    have hsum_eq : ∑ m ∈ A, V0_gen F (wL.take (m.1 + 1)) = ∑ i : Fin x'.length, gQ i := by
      have hterm : ∀ m ∈ A, V0_gen F (wL.take (m.1 + 1)) = gQ (toCut m) := by
        intro m hm
        have htake_x : x'.take (toCut m) = hMap (liftSigma (wL.take (m.1 + 1))) := by
          have hsplit : hMap (liftSigma (wL.take (m.1 + 1))) ++
              (hMap (liftSigma (wL.drop (m.1 + 1))) ++
                (hDict .d ++ hMap (List.replicate (cliqueIndex S') Src8.c))) = x' := by
            rw [hx'_split, ← List.append_assoc, ← hMap_append, ← liftSigma_append, List.take_append_drop]
          change x'.take (hMap (liftSigma (wL.take (m.1 + 1)))).length = _
          rw [← hsplit]; exact List.take_left
        have hmem_cut : x'.drop (toCut m) ++ s ∈ WordMonoid W := by
          rw [left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs_eq S' hS'_ne hS'_in_I wL (toCut m)]
          left
          refine ⟨⟨m.1 + 1, by rw [hwL_len]; omega⟩, rfl, ?_⟩
          exact Finset.mem_image_of_mem _ hm
        dsimp [gQ]
        rw [htake_x, V0_gen, wsChar_mem hmem_cut, mul_one]
      have hzero : ∀ i : Fin x'.length, i ∉ A.image toCut → gQ i = 0 := by
        intro i hi
        have hnot_mem : x'.drop i ++ s ∉ WordMonoid W := by
          intro hmem
          rw [left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs_eq S' hS'_ne hS'_in_I wL i] at hmem
          rcases hmem with ⟨k, hki, hk_S'⟩ | ⟨k, hk_true, _, hk_S'⟩
          · rcases Finset.mem_image.mp hk_S' with ⟨m, hmA, hm_eq⟩
            have hk_eq : k.1 = m.1 + 1 := by
              have hlen := congrArg List.length hm_eq
              simp only [List.length_drop] at hlen
              have hm_l := m.isLt
              have hk_le : k.1 ≤ wL.length := Nat.lt_succ_iff.mp k.isLt
              have hm1_le : m.1 + 1 ≤ wL.length := by omega
              omega
            apply hi
            refine Finset.mem_image.mpr ⟨m, hmA, Fin.ext ?_⟩
            simpa [toCut, hk_eq] using hki.symm
          · rcases Finset.mem_image.mp hk_S' with ⟨m, hmA, hm_eq⟩
            have hm_b : w m.succ = b := (Finset.mem_filter.mp (hA hmA)).2.2
            have hk_eq : k.1 = m.1 + 1 := by
              have hlen := congrArg List.length hm_eq
              simp only [List.length_cons, List.length_drop] at hlen
              have hm_l := m.isLt
              have hk_lt : k.1 < wL.length := k.isLt
              have hm1_le : m.1 + 1 ≤ wL.length := by omega
              omega
            have hb_false : b = false := by
              have hhead := congrArg List.head? hm_eq
              have hlt : m.1 + 1 < wL.length := by rw [hwL_len]; omega
              rw [List.head?_drop, List.getElem?_eq_getElem hlt] at hhead
              have hget : wL[m.1 + 1]'hlt = b := by
                rw [hwL_get (m.1 + 1) (by omega)]
                exact hm_b
              simp only [List.head?_cons, hget, Option.some.injEq] at hhead
              exact hhead
            have h1 : wL[k.1]'(k.isLt) = true := hk_true
            have hm1_lt : m.1 + 1 < N + 1 := by omega
            have h2 : wL[m.1 + 1]'(by rw [hwL_len]; exact hm1_lt) = false := by
              rw [hwL_get (m.1 + 1) hm1_lt]
              have hsucc : (⟨m.1 + 1, hm1_lt⟩ : Fin (N + 1)) = m.succ := rfl
              rw [hsucc, hm_b, hb_false]
            simp only [hk_eq] at h1
            rw [h1] at h2
            cases h2
        dsimp [gQ]
        rw [wsChar_not_mem hnot_mem, mul_zero]
      calc ∑ m ∈ A, V0_gen F (wL.take (m.1 + 1))
          = ∑ m ∈ A, gQ (toCut m) := Finset.sum_congr rfl hterm
        _ = ∑ i ∈ A.image toCut, gQ i :=
            (Finset.sum_image (fun x _ y _ => @htoCut_inj x y)).symm
        _ = ∑ i : Fin x'.length, gQ i :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
    rw [hsum_eq]
    exact hcutQ x'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    simpa using hD_nonneg

private theorem left_unaligned_clique_sum_le
    {I J : Set (List Src8)}
    (hI_sub : I ⊆ taggedI) (hJ_sub : J ⊆ taggedJ)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hI_cliques : ∀ S : Finset (List Bool), IsRedSuffixClique S → (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ u ∈ S, liftSigma u ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c ∈ I)
    (F : BoundedThinComplexFactors (hMap '' taggedSourceCode I J))
    {s : List Bin} (hs_eq : ∃ u_Q : List Src8, s = hMap ([Src8.a] ++ u_Q ++ [.b0, .a]))
    (D_Q : ℝ) (hD_nonneg : 0 ≤ D_Q)
    (hcutQ : ∀ x : List Bin,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) * (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (x.drop i ++ s)‖ ≤ D_Q)
    (w : Fin (N + 1) → Bool) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => w k = true),
      ‖V1_gen F ((List.ofFn w).take k)‖ ≤ 4 * D_Q := by
  let W := hMap '' taggedSourceCode I J
  let wL : List Bool := List.ofFn w
  let T_un : Finset (Fin (N + 1)) :=
    Finset.univ.filter (fun k : Fin (N + 1) => w k = true)
  have hwL_len : wL.length = N + 1 := List.length_ofFn
  have hwL_get : ∀ (idx : ℕ) (hidx : idx < N + 1), wL[idx]'(by rw [hwL_len]; exact hidx) = w ⟨idx, hidx⟩ := by
    intro idx hidx
    exact List.getElem_ofFn (by rw [hwL_len]; exact hidx)
  apply sum_norm_le_four_mul_of_subsum_le T_un (fun k => V1_gen F (wL.take k)) D_Q
  intro A hA
  by_cases hAne : A.Nonempty
  · let S' : Finset (List Bool) := A.image (fun k : Fin (N + 1) => false :: wL.drop (k.1 + 1))
    have hS'_ne : S'.Nonempty := hAne.image _
    have hS'_len : ∀ u ∈ S', u.length ≤ N + 1 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
      rw [List.length_cons, List.length_drop, hwL_len]
      omega
    have hS'_clique : IsRedSuffixClique S' := by
      refine ⟨hS'_ne, ?_⟩
      intro u₁ hu₁ u₂ hu₂ d hd_ne hd_eq
      exfalso
      rcases Finset.mem_image.mp hu₁ with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨k₂, hk₂, rfl⟩
      have hk₁_true : w k₁ = true := (Finset.mem_filter.mp (hA hk₁)).2
      have hlen_lt : (false :: wL.drop (k₁.1 + 1)).length < (false :: wL.drop (k₂.1 + 1)).length := by
        have := congrArg List.length hd_eq
        rw [List.length_append] at this
        have hpos : 0 < d.length := List.length_pos_iff.mpr hd_ne
        omega
      have hd_len : d.length = k₁.1 - k₂.1 := by
        have hlen := congrArg List.length hd_eq
        simp only [List.length_append, List.length_cons, List.length_drop, hwL_len] at hlen
        have hk₁l := k₁.isLt; have hk₂l := k₂.isLt
        omega
      have hk_lt : k₂.1 < k₁.1 := by
        simp only [List.length_cons, List.length_drop, hwL_len] at hlen_lt
        have hk₁l := k₁.isLt; have hk₂l := k₂.isLt
        omega
      have hidx := congrArg (fun l : List Bool => l[d.length]?) hd_eq
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
      have hidx_r : (false :: wL.drop (k₂.1 + 1))[d.length]? = some true := by
        have hpos : 0 < d.length := List.length_pos_iff.mpr hd_ne
        have hd_eq' : d.length = (d.length - 1) + 1 := by omega
        rw [hd_eq', List.getElem?_cons_succ, List.getElem?_drop,
          show k₂.1 + 1 + (d.length - 1) = k₁.1 by omega,
          List.getElem?_eq_getElem (by rw [hwL_len]; exact k₁.isLt)]
        have hget : wL[k₁.1]'(by rw [hwL_len]; exact k₁.isLt) = true := by
          rw [hwL_get k₁.1 k₁.isLt]; exact hk₁_true
        simp [hget]
      rw [hidx_r] at hidx
      cases hidx
    have hS'_in_I : ∀ u ∈ S', liftSigma u ++ [Src8.d] ++ List.replicate (cliqueIndex S') Src8.c ∈ I :=
      hI_cliques S' hS'_clique hS'_len
    let x' : List Bin := hMap (liftSigma wL ++ [Src8.d] ++ List.replicate (cliqueIndex S') Src8.c)
    have hx'_split : x' = hMap (liftSigma wL) ++
        (hDict .d ++ hMap (List.replicate (cliqueIndex S') Src8.c)) := by
      simp only [x', hMap_append]
      have hd : hMap [Src8.d] = hDict .d := by simp [hMap, extendHom]
      rw [hd, List.append_assoc]
    let toCut : Fin (N + 1) → Fin x'.length := fun k =>
      ⟨(hMap (liftSigma (wL.take k)) ++ [true]).length, by
        have hp : hMap (liftSigma (wL.take k)) <+: hMap (liftSigma wL) :=
          ⟨hMap (liftSigma (wL.drop k)), by
            rw [← hMap_append, ← liftSigma_append, List.take_append_drop]⟩
        have hlen_w : (hMap (liftSigma (wL.take k))).length ≤ (hMap (liftSigma wL)).length :=
          hp.length_le
        have hlen_x : x'.length = (hMap (liftSigma wL)).length +
            (hDict .d ++ hMap (List.replicate (cliqueIndex S') Src8.c)).length := by
          rw [hx'_split, List.length_append]
        have hd_pos : 1 < (hDict .d ++ hMap (List.replicate (cliqueIndex S') Src8.c)).length := by
          simp [hDict]
        have hlen_t : (hMap (liftSigma (wL.take k)) ++ [true]).length =
            (hMap (liftSigma (wL.take k))).length + 1 := by simp
        omega⟩
    have htoCut_inj : Function.Injective toCut := by
      intro k₁ k₂ h
      have hlen := congrArg Fin.val h
      change (hMap (liftSigma (wL.take k₁)) ++ [true]).length =
          (hMap (liftSigma (wL.take k₂)) ++ [true]).length at hlen
      have hlen' : (hMap (liftSigma (wL.take k₁))).length =
          (hMap (liftSigma (wL.take k₂))).length := by
        simpa using hlen
      have htake1 : (hMap (liftSigma wL)).take (hMap (liftSigma (wL.take k₁))).length =
          hMap (liftSigma (wL.take k₁)) := by
        have hsplit : hMap (liftSigma (wL.take k₁)) ++
            hMap (liftSigma (wL.drop k₁)) = hMap (liftSigma wL) := by
          rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
        rw [← hsplit]; exact List.take_left
      have htake2 : (hMap (liftSigma wL)).take (hMap (liftSigma (wL.take k₂))).length =
          hMap (liftSigma (wL.take k₂)) := by
        have hsplit : hMap (liftSigma (wL.take k₂)) ++
            hMap (liftSigma (wL.drop k₂)) = hMap (liftSigma wL) := by
          rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
        rw [← hsplit]; exact List.take_left
      have heq_map : hMap (liftSigma (wL.take k₁)) = hMap (liftSigma (wL.take k₂)) := by
        rw [← htake1, hlen', htake2]
      have heq_w : wL.take k₁ = wL.take k₂ := liftSigma_injective (hMap_injective heq_map)
      have hlw := congrArg List.length heq_w
      simp only [List.length_take, hwL_len] at hlw
      have hk₁l := k₁.isLt; have hk₂l := k₂.isLt
      exact Fin.ext (by omega)
    let gQ : Fin x'.length → ℂ := fun i =>
      F.Q (x'.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (x'.drop i ++ s)
    have hsum_eq : ∑ k ∈ A, V1_gen F (wL.take k) = ∑ i : Fin x'.length, gQ i := by
      have hterm : ∀ k ∈ A, V1_gen F (wL.take k) = gQ (toCut k) := by
        intro k hk
        have hk_true : w k = true := (Finset.mem_filter.mp (hA hk)).2
        have hkwL : wL[k.1]'(by rw [hwL_len]; exact k.isLt) = true := by
          rw [hwL_get k.1 k.isLt]; exact hk_true
        have hk_val : wL.take (k.1 + 1) = wL.take k ++ [true] := by
          have hts := List.take_succ_eq_append_getElem (by rw [hwL_len]; exact k.isLt)
          rw [hkwL] at hts
          exact hts
        have hsplit_wL : wL = wL.take k ++ [true] ++ wL.drop (k.1 + 1) := by
          rw [← hk_val, List.take_append_drop]
        have htake_eq : (hMap (liftSigma (wL.take k)) ++ [true]) ++
            ([false] ++ hMap (liftSigma (wL.drop (k.1 + 1)))) = hMap (liftSigma wL) := by
          conv_rhs => rw [hsplit_wL]
          simp only [liftSigma_append, hMap_append, List.append_assoc]
          rfl
        have htake_x : x'.take (toCut k) = hMap (liftSigma (wL.take k)) ++ [true] := by
          have hsplit : (hMap (liftSigma (wL.take k)) ++ [true]) ++
              (([false] ++ hMap (liftSigma (wL.drop (k.1 + 1)))) ++
                (hDict .d ++ hMap (List.replicate (cliqueIndex S') Src8.c))) = x' := by
            rw [hx'_split, ← htake_eq]
            simp [List.append_assoc]
          change x'.take (hMap (liftSigma (wL.take k)) ++ [true]).length = _
          rw [← hsplit]; exact List.take_left
        have hmem_cut : x'.drop (toCut k) ++ s ∈ WordMonoid W := by
          rw [left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs_eq S' hS'_ne hS'_in_I wL (toCut k)]
          right
          exact ⟨⟨k.1, by rw [hwL_len]; exact k.isLt⟩, hkwL, rfl, Finset.mem_image_of_mem _ hk⟩
        dsimp [gQ]
        rw [htake_x, V1_gen, wsChar_mem hmem_cut, mul_one]
      have hzero : ∀ i : Fin x'.length, i ∉ A.image toCut → gQ i = 0 := by
        intro i hi
        have hnot_mem : x'.drop i ++ s ∉ WordMonoid W := by
          intro hmem
          rw [left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs_eq S' hS'_ne hS'_in_I wL i] at hmem
          rcases hmem with ⟨k, _, hk_S'⟩ | ⟨k, _, hki, hk_S'⟩
          · rcases Finset.mem_image.mp hk_S' with ⟨m, hmA, hm_eq⟩
            have hm_true : w m = true := (Finset.mem_filter.mp (hA hmA)).2
            have hhead := congrArg List.head? hm_eq
            have hk_eq_m : k.1 = m.1 := by
              have hlen := congrArg List.length hm_eq
              simp only [List.length_cons, List.length_drop] at hlen
              have hm_l := m.isLt
              have hk_le : k.1 ≤ wL.length := Nat.lt_succ_iff.mp k.isLt
              have hm1_le : m.1 + 1 ≤ wL.length := by rw [hwL_len]; omega
              omega
            have hfalse_true : false = true := by
              have hlt : k.1 < wL.length :=
                calc k.1 = m.1 := hk_eq_m
                  _ < N + 1 := m.isLt
                  _ = wL.length := hwL_len.symm
              rw [List.head?_drop, List.getElem?_eq_getElem hlt] at hhead
              have hkw : wL[k.1]'hlt = true := by
                have hget : wL[m.1]'(by rw [hwL_len]; exact m.isLt) = true := by
                  rw [hwL_get m.1 m.isLt]; exact hm_true
                simpa [hk_eq_m] using hget
              simp only [List.head?_cons, hkw, Option.some.injEq] at hhead
              exact hhead
            cases hfalse_true
          · rcases Finset.mem_image.mp hk_S' with ⟨m, hmA, hm_eq⟩
            have hm_eq_k : k.1 = m.1 := by
              have hlen := congrArg List.length hm_eq
              simp only [List.length_cons, List.length_drop] at hlen
              have hk_lt : k.1 < wL.length := k.isLt
              have hm_l := m.isLt
              have hm1_le : m.1 + 1 ≤ wL.length := by rw [hwL_len]; omega
              omega
            apply hi
            refine Finset.mem_image.mpr ⟨m, hmA, Fin.ext ?_⟩
            simpa [toCut, hm_eq_k] using hki.symm
        dsimp [gQ]
        rw [wsChar_not_mem hnot_mem, mul_zero]
      calc ∑ k ∈ A, V1_gen F (wL.take k)
          = ∑ k ∈ A, gQ (toCut k) := Finset.sum_congr rfl hterm
        _ = ∑ i ∈ A.image toCut, gQ i :=
            (Finset.sum_image (fun x _ y _ => @htoCut_inj x y)).symm
        _ = ∑ i : Fin x'.length, gQ i :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
    rw [hsum_eq]
    exact hcutQ x'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    simpa using hD_nonneg

private theorem right_prefix_clique_sum_le
    {I J : Set (List Src8)}
    (hI_sub : I ⊆ taggedI) (hJ_sub : J ⊆ taggedJ)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hJ_cliques : ∀ T : Finset (List Bool), IsBluePrefixClique T → (∀ u ∈ T, u.length ≤ N + 1) →
      ∀ u ∈ T, List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma u ∈ J)
    (F : BoundedThinComplexFactors (hMap '' taggedSourceCode I J))
    {t : List Bin} (ht_eq : ∃ u_P : List Src8, t = hMap ([Src8.a] ++ u_P ++ [.a]))
    (D_P : ℝ) (hD_nonneg : 0 ≤ D_P)
    (hcutP : ∀ y : List Bin,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P)
    (w : Fin (N + 1) → Bool) (a b : Bool) (hab : a ≠ b) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = a ∧ w m.succ = b),
      ‖U0_gen F ((List.ofFn w).drop (m.1 + 1))‖ ≤ 4 * D_P := by
  let W := hMap '' taggedSourceCode I J
  let wL : List Bool := List.ofFn w
  let S_ab : Finset (Fin N) :=
    Finset.univ.filter (fun m : Fin N => w m.castSucc = a ∧ w m.succ = b)
  have hwL_len : wL.length = N + 1 := List.length_ofFn
  have hwL_get : ∀ (idx : ℕ) (hidx : idx < N + 1), wL[idx]'(by rw [hwL_len]; exact hidx) = w ⟨idx, hidx⟩ := by
    intro idx hidx
    exact List.getElem_ofFn (by rw [hwL_len]; exact hidx)
  apply sum_norm_le_four_mul_of_subsum_le S_ab (fun m => U0_gen F (wL.drop (m.1 + 1))) D_P
  intro A hA
  by_cases hAne : A.Nonempty
  · let T' : Finset (List Bool) := A.image (fun m : Fin N => wL.take (m.1 + 1))
    have hT'_ne : T'.Nonempty := hAne.image _
    have hT'_len : ∀ u ∈ T', u.length ≤ N + 1 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
      rw [List.length_take, hwL_len]
      omega
    have hT'_clique : IsBluePrefixClique T' := by
      refine ⟨hT'_ne, ?_⟩
      intro u₁ hu₁ u₂ hu₂ d hd_ne hd_eq
      rcases Finset.mem_image.mp hu₁ with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨m₂, hm₂, rfl⟩
      have hm₁S : m₁ ∈ S_ab := hA hm₁
      have hm₂S : m₂ ∈ S_ab := hA hm₂
      have hm₁_b : w m₁.succ = b := (Finset.mem_filter.mp hm₁S).2.2
      have hm₂_a : w m₂.castSucc = a := (Finset.mem_filter.mp hm₂S).2.1
      have hm_lt : m₁.1 < m₂.1 := by
        have hlen := congrArg List.length hd_eq
        rw [List.length_append] at hlen
        simp only [List.length_take, hwL_len] at hlen
        have hpos : 0 < d.length := List.length_pos_iff.mpr hd_ne
        have hm₁l := m₁.isLt; have hm₂l := m₂.isLt
        omega
      have hd_head : d.head? = some b := by
        have hsplit1 : wL.take (m₁.1 + 1) ++ (d ++ wL.drop (m₂.1 + 1)) =
            wL.take (m₁.1 + 1) ++ wL.drop (m₁.1 + 1) := by
          rw [← List.append_assoc, hd_eq, List.take_append_drop, List.take_append_drop]
        have hdrop_eq : d ++ wL.drop (m₂.1 + 1) = wL.drop (m₁.1 + 1) :=
          List.append_cancel_left hsplit1
        have hh := congrArg List.head? hdrop_eq
        rw [List.head?_append_of_ne_nil _ hd_ne] at hh
        have h1_head : (wL.drop (m₁.1 + 1)).head? = some b := by
          have hlt : m₁.1 + 1 < wL.length := by rw [hwL_len]; omega
          rw [List.head?_drop, List.getElem?_eq_getElem hlt]
          have hget : wL[m₁.1 + 1]'hlt = b := by
            rw [hwL_get (m₁.1 + 1) (by omega)]; exact hm₁_b
          simp [hget]
        exact hh.trans h1_head
      have hd_last : d.getLast? = some a := by
        have hl := congrArg List.getLast? hd_eq
        rw [List.getLast?_append_of_ne_nil _ hd_ne] at hl
        have h2_last : (wL.take (m₂.1 + 1)).getLast? = some a := by
          have hlt : m₂.1 < wL.length := by rw [hwL_len]; omega
          rw [List.take_succ_eq_append_getElem hlt, List.getLast?_append_of_ne_nil _ (by simp)]
          have hget : wL[m₂.1]'hlt = a := by
            rw [hwL_get m₂.1 (by omega)]; exact hm₂_a
          simp [hget]
        exact hl.trans h2_last
      rw [isRed, hd_head, hd_last]
      simp [hab.symm]
    have hT'_in_J : ∀ u ∈ T', List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma u ∈ J :=
      hJ_cliques T' hT'_clique hT'_len
    let y' : List Bin := hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma wL)
    let toCut : Fin N → Fin y'.length := fun m =>
      ⟨(hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma (wL.take (m.1 + 1)))).length - 1, by
        have hp : hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma (wL.take (m.1 + 1))) <+: y' :=
          ⟨hMap (liftSigma (wL.drop (m.1 + 1))), by
            change _ = hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma wL)
            rw [← hMap_append]
            congr 1
            simp only [List.append_assoc, ← liftSigma_append, List.take_append_drop]⟩
        have hpos : 0 < (hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++
            liftSigma (wL.take (m.1 + 1)))).length := by
          simp [hMap, extendHom, hDict]
        have := hp.length_le
        omega⟩
    have hcut_succ : ∀ m : Fin N,
        (toCut m).1 + 1 = (hMap (List.replicate (cliqueIndex T') Src8.e ++
          [Src8.f] ++ liftSigma (wL.take (m.1 + 1)))).length := by
      intro m
      have hpos : 0 < (hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++
          liftSigma (wL.take (m.1 + 1)))).length := by
        simp [hMap, extendHom, hDict]
      dsimp [toCut]
      omega
    have htoCut_inj : Function.Injective toCut := by
      intro m₁ m₂ h
      have hs1 := hcut_succ m₁
      have hs2 := hcut_succ m₂
      have heq_len : (hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++
          liftSigma (wL.take (m₁.1 + 1)))).length =
          (hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++
          liftSigma (wL.take (m₂.1 + 1)))).length := by
        rw [← hs1, ← hs2, congrArg Fin.val h]
      simp only [hMap_append, List.length_append] at heq_len
      have hlen' : (hMap (liftSigma (wL.take (m₁.1 + 1)))).length =
          (hMap (liftSigma (wL.take (m₂.1 + 1)))).length := by omega
      have htake1 : (hMap (liftSigma wL)).take (hMap (liftSigma (wL.take (m₁.1 + 1)))).length =
          hMap (liftSigma (wL.take (m₁.1 + 1))) := by
        have hsplit : hMap (liftSigma (wL.take (m₁.1 + 1))) ++
            hMap (liftSigma (wL.drop (m₁.1 + 1))) = hMap (liftSigma wL) := by
          rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
        rw [← hsplit]; exact List.take_left
      have htake2 : (hMap (liftSigma wL)).take (hMap (liftSigma (wL.take (m₂.1 + 1)))).length =
          hMap (liftSigma (wL.take (m₂.1 + 1))) := by
        have hsplit : hMap (liftSigma (wL.take (m₂.1 + 1))) ++
            hMap (liftSigma (wL.drop (m₂.1 + 1))) = hMap (liftSigma wL) := by
          rw [← hMap_append, ← liftSigma_append, List.take_append_drop]
        rw [← hsplit]; exact List.take_left
      have heq_map : hMap (liftSigma (wL.take (m₁.1 + 1))) = hMap (liftSigma (wL.take (m₂.1 + 1))) := by
        rw [← htake1, hlen', htake2]
      have heq_w : wL.take (m₁.1 + 1) = wL.take (m₂.1 + 1) := liftSigma_injective (hMap_injective heq_map)
      have hlw := congrArg List.length heq_w
      simp only [List.length_take, hwL_len] at hlw
      have hm₁l := m₁.isLt; have hm₂l := m₂.isLt
      exact Fin.ext (by omega)
    let gP : Fin y'.length → ℂ := fun i =>
      (wsChar (WordMonoid W) : WordSeries Bin ℂ) (t ++ y'.take (i.val + 1)) * F.P (y'.drop (i.val + 1))
    have hsum_eq : ∑ m ∈ A, U0_gen F (wL.drop (m.1 + 1)) = ∑ i : Fin y'.length, gP i := by
      have hterm : ∀ m ∈ A, U0_gen F (wL.drop (m.1 + 1)) = gP (toCut m) := by
        intro m hm
        have hsplit_y : hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++
            liftSigma (wL.take (m.1 + 1))) ++
            hMap (liftSigma (wL.drop (m.1 + 1))) = y' := by
          change _ = hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma wL)
          rw [← hMap_append]
          congr 1
          simp only [List.append_assoc, ← liftSigma_append, List.take_append_drop]
        have htake_y : y'.take ((toCut m).val + 1) =
            hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma (wL.take (m.1 + 1))) := by
          rw [hcut_succ m, ← hsplit_y]
          exact List.take_left
        have hdrop_y : y'.drop ((toCut m).val + 1) = hMap (liftSigma (wL.drop (m.1 + 1))) := by
          rw [hcut_succ m, ← hsplit_y]
          exact List.drop_left
        have hmem_cut : t ++ y'.take ((toCut m).val + 1) ∈ WordMonoid W := by
          rw [right_test_cut_iff hI_sub hJ_sub hI0 hJ0 ht_eq T' hT'_ne hT'_in_J wL (toCut m)]
          refine ⟨⟨m.1 + 1, by rw [hwL_len]; omega⟩, htake_y, Finset.mem_image_of_mem _ hm⟩
        dsimp [gP]
        rw [hdrop_y, U0_gen, wsChar_mem hmem_cut, one_mul]
      have hzero : ∀ i : Fin y'.length, i ∉ A.image toCut → gP i = 0 := by
        intro i hi
        have hnot_mem : t ++ y'.take (i.val + 1) ∉ WordMonoid W := by
          intro hmem
          rw [right_test_cut_iff hI_sub hJ_sub hI0 hJ0 ht_eq T' hT'_ne hT'_in_J wL i] at hmem
          rcases hmem with ⟨k, htake_y, hk_T'⟩
          rcases Finset.mem_image.mp hk_T' with ⟨m, hmA, hm_eq⟩
          have hk_eq : k.1 = m.1 + 1 := by
            have hlen := congrArg List.length hm_eq
            simp only [List.length_take] at hlen
            have hk_le : k.1 ≤ wL.length := Nat.lt_succ_iff.mp k.isLt
            have hm_l := m.isLt
            have hm1_le : m.1 + 1 ≤ wL.length := by rw [hwL_len]; omega
            omega
          have htake_len : i.val + 1 =
              (hMap (List.replicate (cliqueIndex T') Src8.e ++ [Src8.f] ++ liftSigma (wL.take (m.1 + 1)))).length := by
            have hlen := congrArg List.length htake_y
            rw [List.length_take_of_le i.2, hk_eq] at hlen
            exact hlen
          apply hi
          refine Finset.mem_image.mpr ⟨m, hmA, Fin.ext ?_⟩
          have hs_m := hcut_succ m
          omega
        dsimp [gP]
        rw [wsChar_not_mem hnot_mem, zero_mul]
      calc ∑ m ∈ A, U0_gen F (wL.drop (m.1 + 1))
          = ∑ m ∈ A, gP (toCut m) := Finset.sum_congr rfl hterm
        _ = ∑ i ∈ A.image toCut, gP i :=
            (Finset.sum_image (fun x _ y _ => @htoCut_inj x y)).symm
        _ = ∑ i : Fin y'.length, gP i :=
            Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
    rw [hsum_eq]
    exact hcutP y'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    simpa using hD_nonneg

private theorem left_test_sum_bound_gen
    {I J : Set (List Src8)}
    (hI_sub : I ⊆ taggedI) (hJ_sub : J ⊆ taggedJ)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hI_cliques : ∀ S : Finset (List Bool), IsRedSuffixClique S → (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ u ∈ S, liftSigma u ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c ∈ I)
    (F : BoundedThinComplexFactors (hMap '' taggedSourceCode I J))
    {s : List Bin} (hs_eq : ∃ u_Q : List Src8, s = hMap ([Src8.a] ++ u_Q ++ [.b0, .a]))
    (D_Q : ℝ) (hD_nonneg : 0 ≤ D_Q)
    (hcutQ : ∀ x : List Bin,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) * (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (x.drop i ++ s)‖ ≤ D_Q) :
    ∑ k ∈ Finset.range (N + 1), (meanV0_gen F k + meanV1_gen F k) ≤ 1 + 24 * D_Q := by
  have hsum_aligned : ∑ m : Fin N, meanV0_gen F (m.1 + 1) ≤ 16 * D_Q := by
    have hw_bound : ∀ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ = w m.castSucc then
            ‖V0_gen F ((List.ofFn w).take (m.1 + 1))‖
          else 0) ≤ 8 * D_Q := by
      intro w
      have hff := left_aligned_clique_sum_le hI_sub hJ_sub hI0 hJ0 hI_cliques F hs_eq D_Q hD_nonneg hcutQ w false
      have htt := left_aligned_clique_sum_le hI_sub hJ_sub hI0 hJ0 hI_cliques F hs_eq D_Q hD_nonneg hcutQ w true
      have hsplit : (∑ m : Fin N, if w m.succ = w m.castSucc then
            ‖V0_gen F ((List.ofFn w).take (m.1 + 1))‖ else 0) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = false ∧ w m.succ = false),
            ‖V0_gen F ((List.ofFn w).take (m.1 + 1))‖) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = true ∧ w m.succ = true),
            ‖V0_gen F ((List.ofFn w).take (m.1 + 1))‖) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        cases w m.castSucc <;> cases w m.succ <;> simp
      linarith
    have havg : ∑ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ = w m.castSucc then
            ‖V0_gen F ((List.ofFn w).take (m.1 + 1))‖
          else 0) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q) := by
      calc ∑ w : Fin (N + 1) → Bool, _
          ≤ ∑ _w : Fin (N + 1) → Bool, (8 * D_Q) := Finset.sum_le_sum fun w _ => hw_bound w
        _ = ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q) := by simp
    have hswap :
        ∑ w : Fin (N + 1) → Bool,
          ∑ m : Fin N,
            (if w m.succ = w m.castSucc then
              ‖V0_gen F ((List.ofFn w).take (m.1 + 1))‖
            else 0) =
        ∑ m : Fin N, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
          ∑ x : Fin (m.1 + 1) → Bool, ‖V0_gen F (List.ofFn x)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      let e := splitFinFunAt m.succ
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      have hpt : ∀ x : Fin (m.1 + 1) → Bool, ∀ b : Bool, ∀ r : Fin (N + 1 - 1 - (m.1 + 1)) → Bool,
          (if (e.symm (x, b, r)) m.succ = (e.symm (x, b, r)) m.castSucc then
            ‖V0_gen F ((List.ofFn (e.symm (x, b, r))).take (m.1 + 1))‖ else 0) =
          (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then ‖V0_gen F (List.ofFn x)‖ else 0) := by
        intro x b r
        have htake : (List.ofFn (e.symm (x, b, r))).take (m.1 + 1) = List.ofFn x :=
          ofFn_splitFinFunAt_take m.succ x b r
        have hcast : (e.symm (x, b, r)) m.castSucc = x ⟨m.1, Nat.lt_succ_self m.1⟩ := by
          have hlt : (m.castSucc : Fin (N + 1)).1 < m.succ.1 := Nat.lt_succ_self m.1
          change (if h1 : (m.castSucc : Fin (N + 1)).1 < m.succ.1 then x ⟨(m.castSucc : Fin (N + 1)).1, h1⟩ else _) = _
          rw [dif_pos hlt]
          rfl
        have hsucc : (e.symm (x, b, r)) m.succ = b := by
          simp [e, splitFinFunAt]
        rw [htake, hcast, hsucc]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      calc ∑ b : Bool, ∑ r : Fin (N + 1 - 1 - (m.1 + 1)) → Bool,
            (if (e.symm (x, b, r)) m.succ = (e.symm (x, b, r)) m.castSucc then
              ‖V0_gen F ((List.ofFn (e.symm (x, b, r))).take (m.1 + 1))‖ else 0)
          = ∑ b : Bool, ∑ _r : Fin (N + 1 - 1 - (m.1 + 1)) → Bool,
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then ‖V0_gen F (List.ofFn x)‖ else 0) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => hpt x b r
        _ = ∑ b : Bool, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then ‖V0_gen F (List.ofFn x)‖ else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              show N + 1 - 1 - (m.1 + 1) = N - 1 - m.1 by omega, nsmul_eq_mul]
        _ = ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) * ∑ b : Bool,
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then ‖V0_gen F (List.ofFn x)‖ else 0) := by
            rw [← Finset.mul_sum]
        _ = ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) * ‖V0_gen F (List.ofFn x)‖ := by
            congr 1
            cases x ⟨m.1, Nat.lt_succ_self m.1⟩ <;> simp
    rw [hswap] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N + 1))
    have hpow : ∀ m : Fin N,
        (2 : ℝ)⁻¹ ^ (N + 1) * ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m.1 + 1)) := by
      intro m
      have hml := m.isLt
      push_cast
      rw [inv_pow, inv_pow]
      field_simp
      rw [← pow_succ, ← pow_add, show N - 1 - m.1 + 1 + (m.1 + 1) = N + 1 by omega]
    have hlhs :
        (2 : ℝ)⁻¹ ^ (N + 1) *
          ∑ m : Fin N, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
            ∑ x : Fin (m.1 + 1) → Bool, ‖V0_gen F (List.ofFn x)‖ =
        (2 : ℝ)⁻¹ * ∑ m : Fin N, meanV0_gen F (m.1 + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, hpow m, mul_assoc]
      rfl
    have hrhs : (2 : ℝ)⁻¹ ^ (N + 1) * (((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q)) = 8 * D_Q := by
      push_cast
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  have hsum_unaligned : ∑ k ∈ Finset.range (N + 1), meanV1_gen F k ≤ 8 * D_Q := by
    have hw_bound : ∀ w : Fin (N + 1) → Bool,
        ∑ k : Fin (N + 1),
          (if w k = true then ‖V1_gen F ((List.ofFn w).take k)‖ else 0) ≤ 4 * D_Q := by
      intro w
      have h := left_unaligned_clique_sum_le hI_sub hJ_sub hI0 hJ0 hI_cliques F hs_eq D_Q hD_nonneg hcutQ w
      rwa [Finset.sum_filter] at h
    have havg : ∑ w : Fin (N + 1) → Bool,
        ∑ k : Fin (N + 1),
          (if w k = true then ‖V1_gen F ((List.ofFn w).take k)‖ else 0) ≤
        ((2 ^ (N + 1) : ℕ) : ℝ) * (4 * D_Q) := by
      calc ∑ w : Fin (N + 1) → Bool, _
          ≤ ∑ _w : Fin (N + 1) → Bool, (4 * D_Q) := Finset.sum_le_sum fun w _ => hw_bound w
        _ = ((2 ^ (N + 1) : ℕ) : ℝ) * (4 * D_Q) := by simp
    have hswap :
        ∑ w : Fin (N + 1) → Bool,
          ∑ k : Fin (N + 1),
            (if w k = true then ‖V1_gen F ((List.ofFn w).take k)‖ else 0) =
        ∑ k : Fin (N + 1), ((2 ^ (N - k.1) : ℕ) : ℝ) *
          ∑ x : Fin k.1 → Bool, ‖V1_gen F (List.ofFn x)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      let e := splitFinFunAt k
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      have hpt : ∀ x : Fin k.1 → Bool, ∀ b : Bool, ∀ r : Fin (N + 1 - 1 - k.1) → Bool,
          (if (e.symm (x, b, r)) k = true then
            ‖V1_gen F ((List.ofFn (e.symm (x, b, r))).take k)‖ else 0) =
          (if b = true then ‖V1_gen F (List.ofFn x)‖ else 0) := by
        intro x b r
        have htake : (List.ofFn (e.symm (x, b, r))).take k = List.ofFn x :=
          ofFn_splitFinFunAt_take k x b r
        have hwk : (e.symm (x, b, r)) k = b := by
          simp [e, splitFinFunAt]
        rw [htake, hwk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      calc ∑ b : Bool, ∑ r : Fin (N + 1 - 1 - k.1) → Bool,
            (if (e.symm (x, b, r)) k = true then
              ‖V1_gen F ((List.ofFn (e.symm (x, b, r))).take k)‖ else 0)
          = ∑ b : Bool, ∑ _r : Fin (N + 1 - 1 - k.1) → Bool,
              (if b = true then ‖V1_gen F (List.ofFn x)‖ else 0) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => hpt x b r
        _ = ∑ b : Bool, ((2 ^ (N - k.1) : ℕ) : ℝ) *
              (if b = true then ‖V1_gen F (List.ofFn x)‖ else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              show N + 1 - 1 - k.1 = N - k.1 by omega, nsmul_eq_mul]
        _ = ((2 ^ (N - k.1) : ℕ) : ℝ) * ∑ b : Bool,
              (if b = true then ‖V1_gen F (List.ofFn x)‖ else 0) := by
            rw [← Finset.mul_sum]
        _ = ((2 ^ (N - k.1) : ℕ) : ℝ) * ‖V1_gen F (List.ofFn x)‖ := by simp
    rw [hswap] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N + 1))
    have hpow : ∀ k : Fin (N + 1),
        (2 : ℝ)⁻¹ ^ (N + 1) * ((2 ^ (N - k.1) : ℕ) : ℝ) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ k.1) := by
      intro k
      have hkl := k.isLt
      push_cast
      rw [inv_pow, inv_pow]
      field_simp
      rw [← pow_succ, ← pow_add, show N - k.1 + 1 + k.1 = N + 1 by omega]
    have hlhs :
        (2 : ℝ)⁻¹ ^ (N + 1) *
          ∑ k : Fin (N + 1), ((2 ^ (N - k.1) : ℕ) : ℝ) *
            ∑ x : Fin k.1 → Bool, ‖V1_gen F (List.ofFn x)‖ =
        (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), meanV1_gen F k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ)⁻¹ * meanV1_gen F k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, hpow k, mul_assoc]
      rfl
    have hrhs : (2 : ℝ)⁻¹ ^ (N + 1) * (((2 ^ (N + 1) : ℕ) : ℝ) * (4 * D_Q)) = 4 * D_Q := by
      push_cast
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  have hsum_v0 : ∑ k ∈ Finset.range (N + 1), meanV0_gen F k ≤ 1 + 16 * D_Q := by
    rw [Finset.sum_range_succ', meanV0_gen_zero, ← Fin.sum_univ_eq_sum_range (fun m => meanV0_gen F (m + 1))]
    linarith
  rw [Finset.sum_add_distrib]
  linarith

private theorem right_test_sum_bound_gen
    {I J : Set (List Src8)}
    (hI_sub : I ⊆ taggedI) (hJ_sub : J ⊆ taggedJ)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hJ_cliques : ∀ T : Finset (List Bool), IsBluePrefixClique T → (∀ u ∈ T, u.length ≤ N + 1) →
      ∀ u ∈ T, List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma u ∈ J)
    (F : BoundedThinComplexFactors (hMap '' taggedSourceCode I J))
    {t : List Bin} (ht_eq : ∃ u_P : List Src8, t = hMap ([Src8.a] ++ u_P ++ [.a]))
    (D_P : ℝ) (hD_nonneg : 0 ≤ D_P)
    (hcutP : ∀ y : List Bin,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P) :
    ∑ n ∈ Finset.range (N + 1), meanU0_gen F n ≤ 1 + 16 * D_P := by
  have hsum_pos : ∑ m : Fin N, meanU0_gen F (N - m.1) ≤ 16 * D_P := by
    have hw_bound : ∀ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ ≠ w m.castSucc then
            ‖U0_gen F ((List.ofFn w).drop (m.1 + 1))‖
          else 0) ≤ 8 * D_P := by
      intro w
      have h01 := right_prefix_clique_sum_le hI_sub hJ_sub hI0 hJ0 hJ_cliques F ht_eq D_P hD_nonneg hcutP
        w false true (by decide)
      have h10 := right_prefix_clique_sum_le hI_sub hJ_sub hI0 hJ0 hJ_cliques F ht_eq D_P hD_nonneg hcutP
        w true false (by decide)
      have hsplit : (∑ m : Fin N, if w m.succ ≠ w m.castSucc then
            ‖U0_gen F ((List.ofFn w).drop (m.1 + 1))‖ else 0) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = false ∧ w m.succ = true),
            ‖U0_gen F ((List.ofFn w).drop (m.1 + 1))‖) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = true ∧ w m.succ = false),
            ‖U0_gen F ((List.ofFn w).drop (m.1 + 1))‖) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        cases w m.castSucc <;> cases w m.succ <;> simp
      linarith
    have havg : ∑ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ ≠ w m.castSucc then
            ‖U0_gen F ((List.ofFn w).drop (m.1 + 1))‖
          else 0) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P) := by
      calc ∑ w : Fin (N + 1) → Bool, _
          ≤ ∑ _w : Fin (N + 1) → Bool, (8 * D_P) := Finset.sum_le_sum fun w _ => hw_bound w
        _ = ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P) := by simp
    have hswap :
        ∑ w : Fin (N + 1) → Bool,
          ∑ m : Fin N,
            (if w m.succ ≠ w m.castSucc then
              ‖U0_gen F ((List.ofFn w).drop (m.1 + 1))‖
            else 0) =
        ∑ m : Fin N, ((2 ^ m.1 : ℕ) : ℝ) *
          ∑ y : Fin (N - m.1) → Bool, ‖U0_gen F (List.ofFn y)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      let e := splitFinFunAt m.castSucc
      rw [← e.symm.sum_comp]
      simp_rw [Fintype.sum_prod_type]
      have hpt : ∀ x : Fin m.castSucc.1 → Bool, ∀ b : Bool, ∀ r : Fin (N + 1 - 1 - m.castSucc.1) → Bool,
          (if (e.symm (x, b, r)) m.succ ≠ (e.symm (x, b, r)) m.castSucc then
            ‖U0_gen F ((List.ofFn (e.symm (x, b, r))).drop (m.1 + 1))‖ else 0) =
          (if r ⟨0, by have := m.isLt; simp only [Fin.val_castSucc]; omega⟩ ≠ b then ‖U0_gen F (List.ofFn r)‖ else 0) := by
        intro x b r
        have hdrop : (List.ofFn (e.symm (x, b, r))).drop (m.1 + 1) = List.ofFn r :=
          ofFn_splitFinFunAt_drop m.castSucc x b r
        have hcast : (e.symm (x, b, r)) m.castSucc = b := by
          simp [e, splitFinFunAt]
        have hsucc : (e.symm (x, b, r)) m.succ = r ⟨0, by have := m.isLt; simp only [Fin.val_castSucc]; omega⟩ := by
          have h1 : ¬ m.1 + 1 < m.1 := by omega
          change (if h1 : m.1 + 1 < m.1 then x ⟨m.1 + 1, h1⟩ else if h2 : m.1 + 1 = m.1 then b else r ⟨m.1 + 1 - (m.1 + 1), _⟩) = _
          simp [h1]
        rw [hdrop, hcast, hsucc]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun r _ => hpt x b r]
      simp only [Fin.val_castSucc]
      calc ∑ _x : Fin m.1 → Bool, ∑ b : Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool,
            (if r ⟨0, by have := m.isLt; omega⟩ ≠ b then ‖U0_gen F (List.ofFn r)‖ else 0)
          = ∑ _x : Fin m.1 → Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool, ∑ b : Bool,
              (if r ⟨0, by have := m.isLt; omega⟩ ≠ b then ‖U0_gen F (List.ofFn r)‖ else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ _x : Fin m.1 → Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool, ‖U0_gen F (List.ofFn r)‖ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun r _ => ?_
            cases r ⟨0, by have := m.isLt; omega⟩ <;> simp
        _ = ((2 ^ m.1 : ℕ) : ℝ) * ∑ r : Fin (N - m.1) → Bool, ‖U0_gen F (List.ofFn r)‖ := by
            simp
    rw [hswap] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N + 1))
    have hpow : ∀ m : Fin N,
        (2 : ℝ)⁻¹ ^ (N + 1) * ((2 ^ m.1 : ℕ) : ℝ) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (N - m.1)) := by
      intro m
      have hml := m.isLt
      push_cast
      rw [inv_pow, inv_pow]
      field_simp
      rw [← pow_succ, ← pow_add, show m.1 + 1 + (N - m.1) = N + 1 by omega]
    have hlhs :
        (2 : ℝ)⁻¹ ^ (N + 1) *
          ∑ m : Fin N, ((2 ^ m.1 : ℕ) : ℝ) *
            ∑ y : Fin (N - m.1) → Bool, ‖U0_gen F (List.ofFn y)‖ =
        (2 : ℝ)⁻¹ * ∑ m : Fin N, meanU0_gen F (N - m.1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, hpow m, mul_assoc]
      rfl
    have hrhs : (2 : ℝ)⁻¹ ^ (N + 1) * (((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P)) = 8 * D_P := by
      push_cast
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  have hrev : ∑ m : Fin N, meanU0_gen F (m.1 + 1) = ∑ m : Fin N, meanU0_gen F (N - m.1) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hml := m.isLt
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [Finset.sum_range_succ', meanU0_gen_zero, ← Fin.sum_univ_eq_sum_range (fun n => meanU0_gen F (n + 1)),
    hrev]
  linarith

private theorem slice_mean_inequality_gen
    {W : Set (List Bin)} (hW : IsCode W) (hWa : ∀ z ∈ W, IsFactor (hDict .a) z)
    (F : BoundedThinComplexFactors W) (n : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (n + 1), (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k) := by
  have hw_bound : ∀ w : Fin n → Bool, (1 : ℝ) ≤
      (∑ k : Fin (n + 1),
        ‖V0_gen F ((List.ofFn w).take k.1)‖ * ‖U0_gen F ((List.ofFn w).drop k.1)‖) +
      (∑ k : Fin n,
        if w k = true then
          ‖V1_gen F ((List.ofFn w).take k.1)‖ * ‖U0_gen F (false :: (List.ofFn w).drop (k.1 + 1))‖
        else 0) := by
    intro w
    have hwL_len : (List.ofFn w).length = n := List.length_ofFn
    have hseq := slice_equation_gen hW hWa F (List.ofFn w)
    have h1eq : (∑ k : Fin ((List.ofFn w).length + 1),
        F.Q (hMap (liftSigma ((List.ofFn w).take k))) * F.P (hMap (liftSigma ((List.ofFn w).drop k)))) =
        ∑ k : Fin (n + 1),
          V0_gen F ((List.ofFn w).take k.1) * U0_gen F ((List.ofFn w).drop k.1) := by
      let e1 : Fin ((List.ofFn w).length + 1) ≃ Fin (n + 1) := finCongr (by rw [hwL_len])
      rw [← e1.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ => rfl
    have h2eq : (∑ k : Fin (List.ofFn w).length,
        if (List.ofFn w)[k] = true then
          F.Q (hMap (liftSigma ((List.ofFn w).take k)) ++ [true]) *
            F.P (hMap (liftSigma (false :: (List.ofFn w).drop (k.val + 1))))
        else 0) =
        ∑ k : Fin n,
          if w k = true then
            V1_gen F ((List.ofFn w).take k.1) * U0_gen F (false :: (List.ofFn w).drop (k.1 + 1))
          else 0 := by
      let e : Fin (List.ofFn w).length ≃ Fin n := finCongr hwL_len
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_lt : (e.symm k).1 < (List.ofFn w).length := (e.symm k).isLt
      have hk_get : (List.ofFn w)[(e.symm k).1]'hk_lt = w k := by
        rw [List.getElem_ofFn]
        rfl
      change (if (List.ofFn w)[(e.symm k).1]'hk_lt = true then
          V1_gen F ((List.ofFn w).take k.1) * U0_gen F (false :: (List.ofFn w).drop (k.1 + 1))
        else 0) = _
      rw [hk_get]
    rw [h1eq, h2eq] at hseq
    have h1c : (1 : ℝ) = ‖(1 : ℂ)‖ := by rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
    rw [h1c, hseq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Complex.norm_mul]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      by_cases hwk : w k = true
      · simp [hwk, Complex.norm_mul]
      · simp [hwk]
  have havg : ((2 ^ n : ℕ) : ℝ) ≤
      (∑ w : Fin n → Bool, ∑ k : Fin (n + 1),
        ‖V0_gen F ((List.ofFn w).take k.1)‖ * ‖U0_gen F ((List.ofFn w).drop k.1)‖) +
      (∑ w : Fin n → Bool, ∑ k : Fin n,
        if w k = true then
          ‖V1_gen F ((List.ofFn w).take k.1)‖ * ‖U0_gen F (false :: (List.ofFn w).drop (k.1 + 1))‖
        else 0) := by
    calc ((2 ^ n : ℕ) : ℝ) = ∑ _w : Fin n → Bool, (1 : ℝ) := by simp
      _ ≤ ∑ w : Fin n → Bool, _ := Finset.sum_le_sum fun w _ => hw_bound w
      _ = _ := Finset.sum_add_distrib
  have hS0 :
      (∑ w : Fin n → Bool, ∑ k : Fin (n + 1),
        ‖V0_gen F ((List.ofFn w).take k.1)‖ * ‖U0_gen F ((List.ofFn w).drop k.1)‖) =
      ∑ k : Fin (n + 1),
        (∑ x : Fin k.1 → Bool, ‖V0_gen F (List.ofFn x)‖) *
        (∑ y : Fin (n - k.1) → Bool, ‖U0_gen F (List.ofFn y)‖) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_le : k.1 ≤ n := Nat.lt_succ_iff.mp k.isLt
    let e := splitFinFunCut k.1 hk_le
    rw [← e.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ x : Fin k.1 → Bool, ∀ y : Fin (n - k.1) → Bool,
        ‖V0_gen F ((List.ofFn (e.symm (x, y))).take k.1)‖ *
          ‖U0_gen F ((List.ofFn (e.symm (x, y))).drop k.1)‖ =
        ‖V0_gen F (List.ofFn x)‖ * ‖U0_gen F (List.ofFn y)‖ := by
      intro x y
      rw [ofFn_splitFinFunCut_take hk_le x y, ofFn_splitFinFunCut_drop hk_le x y]
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
  have hS1 :
      (∑ w : Fin n → Bool, ∑ k : Fin n,
        if w k = true then
          ‖V1_gen F ((List.ofFn w).take k.1)‖ * ‖U0_gen F (false :: (List.ofFn w).drop (k.1 + 1))‖
        else 0) =
      ∑ k : Fin n,
        (∑ x : Fin k.1 → Bool, ‖V1_gen F (List.ofFn x)‖) *
        (∑ r : Fin (n - 1 - k.1) → Bool, ‖U0_gen F (false :: List.ofFn r)‖) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    let e := splitFinFunAt k
    rw [← e.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ x : Fin k.1 → Bool, ∀ b : Bool, ∀ r : Fin (n - 1 - k.1) → Bool,
        (if (e.symm (x, b, r)) k = true then
          ‖V1_gen F ((List.ofFn (e.symm (x, b, r))).take k.1)‖ *
            ‖U0_gen F (false :: (List.ofFn (e.symm (x, b, r))).drop (k.1 + 1))‖
        else 0) =
        (if b = true then ‖V1_gen F (List.ofFn x)‖ * ‖U0_gen F (false :: List.ofFn r)‖ else 0) := by
      intro x b r
      have hk_eq : (e.symm (x, b, r)) k = b := by simp [e, splitFinFunAt]
      rw [hk_eq, ofFn_splitFinFunAt_take k x b r, ofFn_splitFinFunAt_drop k x b r]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun r _ => hpt x b r]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (Finset.sum_mul _ _ _).symm
    rw [Finset.sum_comm]
    calc ∑ r : Fin (n - 1 - k.1) → Bool, ∑ b : Bool,
          (if b = true then ‖V1_gen F (List.ofFn x)‖ * ‖U0_gen F (false :: List.ofFn r)‖ else 0)
        = ∑ r : Fin (n - 1 - k.1) → Bool,
            ‖V1_gen F (List.ofFn x)‖ * ‖U0_gen F (false :: List.ofFn r)‖ :=
          Finset.sum_congr rfl fun r _ => by simp
      _ = ‖V1_gen F (List.ofFn x)‖ * ∑ r : Fin (n - 1 - k.1) → Bool, ‖U0_gen F (false :: List.ofFn r)‖ :=
          (Finset.mul_sum _ _ _).symm
  rw [hS0, hS1] at havg
  have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
  have hlhs : (2 : ℝ)⁻¹ ^ n * ((2 ^ n : ℕ) : ℝ) = 1 := by
    push_cast
    rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  have hpow_split : ∀ k : ℕ, k ≤ n → (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ (n - k) := by
    intro k hk
    rw [← pow_add, show k + (n - k) = n by omega]
  have hrhs0 :
      (2 : ℝ)⁻¹ ^ n *
        ∑ k : Fin (n + 1),
          (∑ x : Fin k.1 → Bool, ‖V0_gen F (List.ofFn x)‖) *
          (∑ y : Fin (n - k.1) → Bool, ‖U0_gen F (List.ofFn y)‖) =
      ∑ k ∈ Finset.range (n + 1), meanV0_gen F k * meanU0_gen F (n - k) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => meanV0_gen F k * meanU0_gen F (n - k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow_split k.1 (Nat.lt_succ_iff.mp k.isLt)]
    simp only [meanV0_gen, meanU0_gen]
    ring
  have hrhs1 :
      (2 : ℝ)⁻¹ ^ n *
        ∑ k : Fin n,
          (∑ x : Fin k.1 → Bool, ‖V1_gen F (List.ofFn x)‖) *
          (∑ r : Fin (n - 1 - k.1) → Bool, ‖U0_gen F (false :: List.ofFn r)‖) ≤
      ∑ k ∈ Finset.range (n + 1), meanV1_gen F k * meanU0_gen F (n - k) := by
    rw [Finset.mul_sum]
    have hterm_le : ∀ k : Fin n,
        (2 : ℝ)⁻¹ ^ n *
          ((∑ x : Fin k.1 → Bool, ‖V1_gen F (List.ofFn x)‖) *
           (∑ r : Fin (n - 1 - k.1) → Bool, ‖U0_gen F (false :: List.ofFn r)‖)) ≤
        meanV1_gen F k.1 * meanU0_gen F (n - k.1) := by
      intro k
      have hk_lt := k.isLt
      have hdim : n - k.1 = (n - 1 - k.1) + 1 := by omega
      have hsub := sum_norm_cons_false_le (fun l => ‖U0_gen F l‖) (fun _ => norm_nonneg _) (n - 1 - k.1)
      have htail_mean :
          (2 : ℝ)⁻¹ ^ (n - k.1) * ∑ r : Fin (n - 1 - k.1) → Bool, ‖U0_gen F (false :: List.ofFn r)‖ ≤
          meanU0_gen F (n - k.1) := by
        rw [hdim]
        simp only [meanU0_gen]
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
      rw [hpow_split k.1 (Nat.le_of_lt hk_lt)]
      have hrew : (2 : ℝ)⁻¹ ^ k.1 * (2 : ℝ)⁻¹ ^ (n - k.1) *
          ((∑ x : Fin k.1 → Bool, ‖V1_gen F (List.ofFn x)‖) *
           (∑ r : Fin (n - 1 - k.1) → Bool, ‖U0_gen F (false :: List.ofFn r)‖)) =
          meanV1_gen F k.1 *
            ((2 : ℝ)⁻¹ ^ (n - k.1) * ∑ r : Fin (n - 1 - k.1) → Bool, ‖U0_gen F (false :: List.ofFn r)‖) := by
        simp only [meanV1_gen]
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left htail_mean (meanV1_gen_nonneg F k.1)
    calc ∑ k : Fin n, (2 : ℝ)⁻¹ ^ n *
            ((∑ x : Fin k.1 → Bool, ‖V1_gen F (List.ofFn x)‖) *
             (∑ r : Fin (n - 1 - k.1) → Bool, ‖U0_gen F (false :: List.ofFn r)‖))
        ≤ ∑ k : Fin n, meanV1_gen F k.1 * meanU0_gen F (n - k.1) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = ∑ k ∈ Finset.range n, meanV1_gen F k * meanU0_gen F (n - k) :=
          Fin.sum_univ_eq_sum_range (fun k => meanV1_gen F k * meanU0_gen F (n - k)) n
      _ ≤ (∑ k ∈ Finset.range n, meanV1_gen F k * meanU0_gen F (n - k)) +
            meanV1_gen F n * meanU0_gen F (n - n) :=
          le_add_of_nonneg_right (mul_nonneg (meanV1_gen_nonneg F n) (meanU0_gen_nonneg F _))
      _ = ∑ k ∈ Finset.range (n + 1), meanV1_gen F k * meanU0_gen F (n - k) :=
          (Finset.sum_range_succ (fun k => meanV1_gen F k * meanU0_gen F (n - k)) n).symm
  rw [hlhs, mul_add, hrhs0] at hmul
  have hsum_add :
      (∑ k ∈ Finset.range (n + 1), meanV0_gen F k * meanU0_gen F (n - k)) +
      (∑ k ∈ Finset.range (n + 1), meanV1_gen F k * meanU0_gen F (n - k)) =
      ∑ k ∈ Finset.range (n + 1), (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

private theorem horizon_product_bound_of_cuts
    {I J : Set (List Src8)}
    (hI_sub : I ⊆ taggedI) (hJ_sub : J ⊆ taggedJ)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (hW : IsCode (hMap '' taggedSourceCode I J))
    (N : ℕ)
    (hI_cliques : ∀ S : Finset (List Bool), IsRedSuffixClique S → (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ u ∈ S, liftSigma u ++ [Src8.d] ++ List.replicate (cliqueIndex S) Src8.c ∈ I)
    (hJ_cliques : ∀ T : Finset (List Bool), IsBluePrefixClique T → (∀ u ∈ T, u.length ≤ N + 1) →
      ∀ u ∈ T, List.replicate (cliqueIndex T) Src8.e ++ [Src8.f] ++ liftSigma u ∈ J)
    (F : BoundedThinComplexFactors (hMap '' taggedSourceCode I J))
    {s t : List Bin}
    (hs_eq : ∃ u_Q : List Src8, s = hMap ([Src8.a] ++ u_Q ++ [.b0, .a]))
    (ht_eq : ∃ u_P : List Src8, t = hMap ([Src8.a] ++ u_P ++ [.a]))
    (D_Q D_P : ℝ) (hDQ : 0 ≤ D_Q) (hDP : 0 ≤ D_P)
    (hcutQ : ∀ x : List Bin,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) * (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (x.drop i ++ s)‖ ≤ D_Q)
    (hcutP : ∀ y : List Bin,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (hMap '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P) :
    ((N + 1 : ℕ) : ℝ) ≤ (1 + 24 * D_Q) * (1 + 16 * D_P) := by
  have hleft := left_test_sum_bound_gen hI_sub hJ_sub hI0 hJ0 hI_cliques F hs_eq D_Q hDQ hcutQ
  have hright := right_test_sum_bound_gen hI_sub hJ_sub hI0 hJ0 hJ_cliques F ht_eq D_P hDP hcutP
  have hslice : ∀ n ∈ Finset.range (N + 1),
      (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k) :=
    fun n _ => slice_mean_inequality_gen hW hDict_a_factor_of_mem_taggedBinaryCode F n
  have htri : ∀ n ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.range (n + 1), (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k)) =
      ∑ k ∈ Finset.range (N + 1),
        if k ≤ n then (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k) else 0 := by
    intro n hn
    have hn_lt : n < N + 1 := Finset.mem_range.mp hn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have hk_term : ∀ k ∈ Finset.range (N + 1),
      (∑ n ∈ Finset.range (N + 1),
        if k ≤ n then (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k) else 0) ≤
      (meanV0_gen F k + meanV1_gen F k) * ∑ m ∈ Finset.range (N + 1), meanU0_gen F m := by
    intro k _
    have hsub :
        (∑ n ∈ (Finset.range (N + 1)).filter (fun n => k ≤ n), meanU0_gen F (n - k)) ≤
        ∑ m ∈ Finset.range (N + 1), meanU0_gen F m := by
      have himg : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => k ≤ n), meanU0_gen F (n - k)) =
          ∑ m ∈ ((Finset.range (N + 1)).filter (fun n => k ≤ n)).image (fun n => n - k),
            meanU0_gen F m := by
        symm
        refine Finset.sum_image ?_
        intro n₁ hn₁ n₂ hn₂ hsub_eq
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have hk1 : k ≤ n₁ := hn₁.2
        have hk2 : k ≤ n₂ := hn₂.2
        have heq : n₁ - k = n₂ - k := hsub_eq
        omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => meanU0_gen_nonneg F m
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      omega
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsub (add_nonneg (meanV0_gen_nonneg F k) (meanV1_gen_nonneg F k))
  calc ((N + 1 : ℕ) : ℝ) = ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (n + 1), (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k) :=
        Finset.sum_le_sum fun n hn => hslice n hn
    _ = ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (N + 1),
            if k ≤ n then (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k) else 0 :=
        Finset.sum_congr rfl fun n hn => htri n hn
    _ = ∑ k ∈ Finset.range (N + 1),
          ∑ n ∈ Finset.range (N + 1),
            if k ≤ n then (meanV0_gen F k + meanV1_gen F k) * meanU0_gen F (n - k) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          (meanV0_gen F k + meanV1_gen F k) * ∑ m ∈ Finset.range (N + 1), meanU0_gen F m :=
        Finset.sum_le_sum fun k hk => hk_term k hk
    _ = (∑ k ∈ Finset.range (N + 1), (meanV0_gen F k + meanV1_gen F k)) *
          (∑ m ∈ Finset.range (N + 1), meanU0_gen F m) := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + 24 * D_Q) * (1 + 16 * D_P) :=
        mul_le_mul hleft hright (Finset.sum_nonneg fun m _ => meanU0_gen_nonneg F m) (by linarith)

/-- **Endpoint slice inequality (Section 4–5, pp. 4–6)**:
For any normalized bounded thin complex factorization `F` of `endpointBinaryCode`, there exist
constants `D_Q, D_P ≥ 0` (explicitly `2 * ‖padErrorQ c₀ s F.Q_bound‖` and
`2 * ‖padErrorP c₀ t F.P_bound‖`) such that every slice horizon `N : ℕ` satisfies
`(N + 1 : ℝ) ≤ (1 + 24 * D_Q) * (1 + 16 * D_P)`. -/
theorem endpoint_slice_inequality
    (F : BoundedThinComplexFactors endpointBinaryCode) :
    ∃ (D_Q D_P : ℝ), 0 ≤ D_Q ∧ 0 ≤ D_P ∧
      ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) ≤ (1 + 24 * D_Q) * (1 + 16 * D_P) := by
  obtain ⟨s, t, c₀, _, hs_eq, ht_eq, _, _, _, _, hcutQ, hcutP⟩ :=
    forced_boundary_cut_bounds taggedI_subset_unmarked taggedJ_subset_unmarked
      (Or.inl rfl) (Or.inl rfl) endpointBinaryCode_isCode F
  refine ⟨padErrorQ c₀ s F.Q_bound, padErrorP c₀ t F.P_bound, ?_, ?_, fun N => ?_⟩
  · exact add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) F.Q_bound_nonneg)
  · exact add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) F.P_bound_nonneg)
  · exact horizon_product_bound_of_cuts Set.Subset.rfl Set.Subset.rfl
      (Or.inl rfl) (Or.inl rfl) endpointBinaryCode_isCode N
      (fun S hS _ u hu => Or.inr ⟨S, u, hS, hu, rfl⟩)
      (fun T hT _ u hu => Or.inr ⟨T, u, hT, hu, rfl⟩)
      F hs_eq ht_eq _ _
      (add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) F.Q_bound_nonneg))
      (add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) F.P_bound_nonneg))
      hcutQ hcutP

/-- **Truncation tradeoff (Section 5, p. 6)**:
For every horizon `N : ℕ`, the truncated regular maximal binary code `truncBinaryCode N`
admits rational thin bounded factors by Theorem 2, AND any normalized bounded thin complex
factorization of `truncBinaryCode N` satisfies the scale-invariant lower bound
`((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.P_bound * F.Q_bound ≥ c * (N + 1)`
for an absolute universal constant `c > 0` (independent of `N` and `F`). -/
theorem truncation_tradeoff :
    (∀ N : ℕ, IsMaximalCode (truncBinaryCode N) ∧ Language.IsRegular (truncBinaryCode N)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (F : BoundedThinComplexFactors (truncBinaryCode N)),
      c * ((N + 1 : ℕ) : ℝ) ≤
        ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
          F.P_bound * F.Q_bound := by
  refine ⟨fun N => ⟨truncBinaryCode_isMaximalCode N, truncBinaryCode_isRegular N⟩,
    (817 * 513 : ℝ)⁻¹, by positivity, fun N F => ?_⟩
  obtain ⟨s, t, c₀, _, hs_eq, ht_eq, hs_len, ht_len, hc0_norm, hc0inv_norm, hcutQ, hcutP⟩ :=
    forced_boundary_cut_bounds
      ((taggedITrunc_subset_taggedI N).trans taggedI_subset_unmarked)
      ((taggedJTrunc_subset_taggedJ N).trans taggedJ_subset_unmarked)
      (Or.inl rfl) (Or.inl rfl) (truncBinaryCode_isCode N) F
  have hDQ_nonneg : 0 ≤ padErrorQ c₀ s F.Q_bound :=
    add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) F.Q_bound_nonneg)
  have hDP_nonneg : 0 ≤ padErrorP c₀ t F.P_bound :=
    add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) F.P_bound_nonneg)
  have hprod := horizon_product_bound_of_cuts
    (taggedITrunc_subset_taggedI N) (taggedJTrunc_subset_taggedJ N)
    (Or.inl rfl) (Or.inl rfl) (truncBinaryCode_isCode N) N
    (fun S hS hlen u hu => Or.inr ⟨S, u, hS, hlen, hu, rfl⟩)
    (fun T hT hlen u hu => Or.inr ⟨T, u, hT, hlen, hu, rfl⟩)
    F hs_eq ht_eq _ _ hDQ_nonneg hDP_nonneg hcutQ hcutP
  have hQ_one : (1 : ℝ) ≤ F.Q_bound := by
    have h1 := F.Q_le []
    rw [F.Q_nil, ← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one] at h1
    exact h1
  have hP_one : (1 : ℝ) ≤ F.P_bound := by
    have h1 := F.P_le []
    rw [F.P_nil, ← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one] at h1
    exact h1
  have hLQ_ge1 : (1 : ℝ) ≤ ((F.Q_omitted.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hLP_ge1 : (1 : ℝ) ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h1Q : (1 : ℝ) ≤ ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound := by nlinarith
  have h1P : (1 : ℝ) ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound := by nlinarith
  have hs_le : ((s.length + 1 : ℕ) : ℝ) ≤ 17 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) := by
    rw [hs_len]
    push_cast
    linarith
  have ht_le : ((t.length + 1 : ℕ) : ℝ) ≤ 16 * ((F.P_omitted.length + 1 : ℕ) : ℝ) := by
    rw [ht_len]
    push_cast
    linarith
  have hDQ_le : padErrorQ c₀ s F.Q_bound ≤ 34 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound) := by
    unfold padErrorQ
    have hmul_s : ((s.length + 1 : ℕ) : ℝ) * F.Q_bound ≤ 17 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound :=
      mul_le_mul_of_nonneg_right hs_le F.Q_bound_nonneg
    linarith
  have hDP_le : padErrorP c₀ t F.P_bound ≤ 32 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound) := by
    unfold padErrorP
    have hmul_t : ((t.length + 1 : ℕ) : ℝ) * F.P_bound ≤ 16 * ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound :=
      mul_le_mul_of_nonneg_right ht_le F.P_bound_nonneg
    linarith
  have hleft_scale : 1 + 24 * padErrorQ c₀ s F.Q_bound ≤
      817 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound) := by linarith
  have hright_scale : 1 + 16 * padErrorP c₀ t F.P_bound ≤
      513 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound) := by linarith
  have hcombined :
      ((N + 1 : ℕ) : ℝ) ≤
        (817 * 513 : ℝ) *
          (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
            F.P_bound * F.Q_bound) := by
    calc ((N + 1 : ℕ) : ℝ) ≤ (1 + 24 * padErrorQ c₀ s F.Q_bound) * (1 + 16 * padErrorP c₀ t F.P_bound) :=
          hprod
      _ ≤ (817 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound)) *
            (513 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound)) :=
          mul_le_mul hleft_scale hright_scale (by linarith) (by positivity)
      _ = (817 * 513 : ℝ) *
            (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
              F.P_bound * F.Q_bound) := by ring
  have hmul_inv := mul_le_mul_of_nonneg_left hcombined (by positivity : (0 : ℝ) ≤ (817 * 513 : ℝ)⁻¹)
  calc (817 * 513 : ℝ)⁻¹ * ((N + 1 : ℕ) : ℝ)
      ≤ (817 * 513 : ℝ)⁻¹ *
          ((817 * 513 : ℝ) *
            (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
              F.P_bound * F.Q_bound)) := hmul_inv
    _ = ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
          F.P_bound * F.Q_bound := by
        rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

end ForcedBoundaryAndSlice

section Theorem1

/-- **Theorem 1 (The unrestricted question)**:
`endpointBinaryCode` is an infinite, nonregular, thin (nondense), maximal binary code
for which `W - 1 = P * (A - 1) * Q` has NO solution by bounded complex formal series
with both supports thin.
(*Scope note*: formal Turing-machine polynomial-time decidability and Appendix A's
unary-rotation construction are outside this module.) -/
theorem theorem_1_endpoint_counterexample :
    endpointBinaryCode.Infinite ∧
    ¬ Language.IsRegular endpointBinaryCode ∧
    IsThin endpointBinaryCode ∧
    IsMaximalCode endpointBinaryCode ∧
    ¬ ∃ P Q : WordSeries Bin ℂ,
      IsBoundedComplex P ∧
      IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧
      IsThin (wsSupport Q) ∧
      wsSub (wsChar endpointBinaryCode) wsOne =
        wsMul (wsMul P (wsSub (wsAlpha Bin) wsOne)) Q := by
  refine ⟨endpointBinaryCode_infinite, endpointBinaryCode_not_isRegular,
    endpointBinaryCode_isThin, endpointBinaryCode_isMaximalCode, ?_⟩
  intro hex
  obtain ⟨F⟩ := exists_normalized_factors_of_exists
    (fun _ hx => endpointBinaryCode_isCode.ne_nil hx) hex
  obtain ⟨D_Q, D_P, _, _, hbound⟩ := endpoint_slice_inequality F
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + 24 * D_Q) * (1 + 16 * D_P))
  have hle : ((N + 1 : ℕ) : ℝ) ≤ (1 + 24 * D_Q) * (1 + 16 * D_P) := hbound N
  have hN1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  linarith

end Theorem1

end BoundedCodeFactors
