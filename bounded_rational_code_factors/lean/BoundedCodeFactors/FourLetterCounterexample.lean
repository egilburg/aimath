import BoundedCodeFactors.FourLetterDefs
import BoundedCodeFactors.ForcedBoundary

/-!
# Four-Letter Counterexample to Bounded Nondense Factorization (§3.2–3.3)

This module completes the mathematical counterexample and truncation tradeoff over the
literal four-letter alphabet `A4 = TaggedLetter Bool` (`§3.2–3.3` of the combined report and
`§4` of the four-letter companion), staying strictly inside the `FourLetterEdition` closure:
- `wordMonoid_split_at_sep`: `MidSplit [.sep] [.sep] (taggedSourceCode I J)` whenever
  `I, J ⊆ UnmarkedWords Σ` and `[] ∈ I, [] ∈ J`.
- `fourLetter_left_test_cut_iff` and `fourLetter_right_test_cut_iff`: exact cut
  characterizations for left and right tests.
- `repeatCutSuffixes` and `changeCutPrefixes`: repeat (`b | b`, `d | d`) and change
  (`b | d`, `d | b`) cut sets with `IsLeftTest isRedBool` and `IsRightTest isRedBool`.
- Length-`k` means `meanQ4 F k`, `meanP4 F k`, and the averaged bounds
  `∑ k ∈ Finset.range (N + 1), meanQ4 F k ≤ ‖F.Q []‖ + 16 * D_Q` and
  `∑ k ∈ Finset.range (N + 1), meanP4 F k ≤ ‖F.P []‖ + 16 * D_P`.
- Empty-middle slice identity on `liftSigma w` and the horizon product bound
  `((N + 1 : ℕ) : ℝ) ≤ (‖F.Q []‖ + 16 * D_Q) * (‖F.P []‖ + 16 * D_P)`.
- Main theorems: `theorem_1_fourLetter_math`, `fourLetter_no_rat_factors`, and
  `fourLetter_truncation_tradeoff`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis Computability

section BoundaryAndTestCuts

/-- Any word in `(taggedSourceCode I J)*` containing `[.sep, .sep]` must have a codeword
boundary between the two `.sep`s, because no codeword contains `[.sep, .sep]` as a factor. -/
theorem wordMonoid_split_at_sep {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hI : I ⊆ UnmarkedWords α) (hJ : J ⊆ UnmarkedWords α)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J) :
    MidSplit [TaggedLetter.sep] [TaggedLetter.sep] (taggedSourceCode I J) := by
  intro u v huv
  rcases huv with ⟨ws, hws, hflat⟩
  have hsplit : ∀ (ws : List (List (TaggedLetter α))) (u : List (TaggedLetter α)),
      (∀ x ∈ ws, x ∈ taggedSourceCode I J) →
      ws.flatten = u ++ [TaggedLetter.sep] ++ [TaggedLetter.sep] ++ v →
      ∃ ws₁ ws₂ : List (List (TaggedLetter α)),
        ws = ws₁ ++ ws₂ ∧
        ws₁.flatten = u ++ [TaggedLetter.sep] ∧
        ws₂.flatten = [TaggedLetter.sep] ++ v := by
    intro ws
    induction ws with
    | nil =>
      intro u _ hnil
      have hlen := congrArg List.length hnil
      simp at hlen
    | cons x xs ih =>
      intro u hxws hcons
      have hxC : x ∈ taggedSourceCode I J := hxws x (by simp)
      have hcons' : x ++ xs.flatten = (u ++ [TaggedLetter.sep]) ++ ([TaggedLetter.sep] ++ v) := by
        simpa [List.flatten_cons, List.append_assoc] using hcons
      rcases lt_trichotomy x.length (u ++ [TaggedLetter.sep]).length with hlt | heq_len | hgt
      · have hle_u : x.length ≤ u.length := by
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        have hpref : x = u.take x.length := by
          have htake := congrArg (List.take x.length) hcons'
          rw [List.take_left, List.take_append_of_le_length (by
            simp only [List.length_append, List.length_singleton]
            omega)] at htake
          rwa [List.take_append_of_le_length hle_u] at htake
        have hu_split : u = x ++ u.drop x.length := by
          conv_lhs => rw [← List.take_append_drop x.length u, ← hpref]
        have htail : xs.flatten = u.drop x.length ++ [TaggedLetter.sep] ++ [TaggedLetter.sep] ++ v := by
          have h1 : x ++ xs.flatten = x ++ (u.drop x.length ++ [TaggedLetter.sep] ++ [TaggedLetter.sep] ++ v) := by
            calc
              x ++ xs.flatten = u ++ [TaggedLetter.sep] ++ [TaggedLetter.sep] ++ v := by
                simpa [List.flatten_cons, List.append_assoc] using hcons
              _ = (x ++ u.drop x.length) ++ [TaggedLetter.sep] ++ [TaggedLetter.sep] ++ v := by
                rw [← hu_split]
              _ = x ++ (u.drop x.length ++ [TaggedLetter.sep] ++ [TaggedLetter.sep] ++ v) := by
                simp [List.append_assoc]
          exact List.append_cancel_left h1
        obtain ⟨ws₁', ws₂, hxs_eq, hws₁', hws₂⟩ :=
          ih (u.drop x.length) (fun z hz => hxws z (by simp [hz])) htail
        refine ⟨x :: ws₁', ws₂, by simp [hxs_eq], ?_, hws₂⟩
        simp only [List.flatten_cons, hws₁']
        conv_rhs => rw [hu_split, List.append_assoc]
      · obtain ⟨hx_eq, hxs_eq⟩ := List.append_inj hcons' heq_len
        exact ⟨[x], xs, rfl, by simpa using hx_eq, hxs_eq⟩
      · exfalso
        have hlen_le : (u ++ [TaggedLetter.sep, TaggedLetter.sep]).length ≤ x.length := by
          simp only [List.length_append, List.length_cons,
            List.length_nil] at hgt ⊢
          omega
        have hcons'' : x ++ xs.flatten = (u ++ [TaggedLetter.sep, TaggedLetter.sep]) ++ v := by
          simpa [List.append_assoc] using hcons'
        have htake : (u ++ [TaggedLetter.sep, TaggedLetter.sep]) = x.take (u ++ [TaggedLetter.sep, TaggedLetter.sep]).length := by
          have h1 := congrArg (List.take (u ++ [TaggedLetter.sep, TaggedLetter.sep]).length) hcons''
          rw [List.take_append_of_le_length hlen_le, List.take_left] at h1
          exact h1.symm
        have hfac_x : IsFactor [TaggedLetter.sep, TaggedLetter.sep] x := by
          refine ⟨u, x.drop (u ++ [TaggedLetter.sep, TaggedLetter.sep]).length, ?_⟩
          have := List.take_append_drop (u ++ [TaggedLetter.sep, TaggedLetter.sep]).length x
          rw [← htake] at this
          simpa [List.append_assoc] using this
        exact taggedSourceCode_no_aa hI hJ hI0 hJ0 x hxC hfac_x
  obtain ⟨ws₁, ws₂, hws_eq, hws₁, hws₂⟩ := hsplit ws u hws hflat
  refine ⟨⟨ws₁, fun z hz => hws z (hws_eq ▸ List.mem_append_left _ hz), hws₁⟩,
    ⟨ws₂, fun z hz => hws z (hws_eq ▸ List.mem_append_right _ hz), hws₂⟩⟩

private lemma replicate_tag_append_eq {α : Type*} {m₁ m₂ : ℕ} {r₁ r₂ : List (TaggedLetter α)}
    (hr₁ : r₁.head? ≠ some .tag) (hr₂ : r₂.head? ≠ some .tag)
    (heq : List.replicate m₁ .tag ++ r₁ = List.replicate m₂ .tag ++ r₂) :
    m₁ = m₂ ∧ r₁ = r₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hidx := congrArg (fun l : List (TaggedLetter α) => l[m₁]?) heq
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at hidx
      have hrhs : (List.replicate m₂ .tag ++ r₂)[m₁]? = some .tag := by
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
        simp [hlt]
      rw [hrhs] at hidx
      cases r₁ with
      | nil => simp at hidx
      | cons a r₁' =>
        simp only [List.getElem?_cons_zero] at hidx
        exact hr₁ (by simp [hidx])
    · have hidx := congrArg (fun l : List (TaggedLetter α) => l[m₂]?) heq
      have hrhs : (List.replicate m₂ TaggedLetter.tag ++ r₂)[m₂]? = r₂[0]? := by
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      have hlhs : (List.replicate m₁ TaggedLetter.tag ++ r₁)[m₂]? = some TaggedLetter.tag := by
        rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_replicate]
        simp [hgt]
      rw [hlhs, hrhs] at hidx
      cases r₂ with
      | nil => simp at hidx
      | cons a r₂' =>
        simp only [List.getElem?_cons_zero] at hidx
        exact hr₂ (by simp [← hidx])
  subst hm
  exact ⟨rfl, List.append_cancel_left heq⟩

private lemma liftSigma_head_ne_tag {α : Type*} {w : List α} (hw : w ≠ [])
    (suf : List (TaggedLetter α)) :
    (liftSigma w ++ suf).head? ≠ some .tag := by
  cases w with
  | nil => exact absurd rfl hw
  | cons _ _ => simp [liftSigma]

private lemma liftSigma_reverse_head_ne_tag {α : Type*} {w : List α} (hw : w ≠ [])
    (pre : List (TaggedLetter α)) :
    ((liftSigma w).reverse ++ pre).head? ≠ some .tag := by
  obtain ⟨u, x, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  simp [liftSigma]

private lemma head?_liftSigma_append {α : Type*} {w : List α} (hw : w ≠ [])
    (suf : List (TaggedLetter α)) :
    ∃ a : α, (liftSigma w ++ suf).head? = some (TaggedLetter.test a) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a _ => exact ⟨a, rfl⟩

private lemma head?_reverse_liftSigma_pre {α : Type*} (pre : List (TaggedLetter α))
    {w : List α} (hw : w ≠ []) :
    ∃ a : α, (pre ++ liftSigma w).reverse.head? = some (TaggedLetter.test a) := by
  obtain ⟨u, a, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  refine ⟨a, ?_⟩
  simp [liftSigma]

private lemma list_replicate_tag_not_mem_taggedI {α : Type*} {red : List α → Bool}
    {index : List α → ℕ} {r : ℕ} (hr : 0 < r) :
    List.replicate r (TaggedLetter.tag : TaggedLetter α) ∉ taggedI red index := by
  rintro (hnil | ⟨S, i, hS, hi, heq⟩)
  · have := congrArg List.length hnil
    simp only [List.length_replicate, List.length_nil] at this
    omega
  · obtain ⟨a, ha⟩ := head?_liftSigma_append (hS.2.1 i hi)
      (List.replicate (cliqueIndexPos index S) TaggedLetter.tag)
    have hhead : (List.replicate r (TaggedLetter.tag : TaggedLetter α)).head? =
        some TaggedLetter.tag := by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rfl
    have h0 := congrArg List.head? heq
    rw [hhead, ha] at h0
    cases h0

private lemma list_replicate_tag_not_mem_taggedJ {α : Type*} {red : List α → Bool}
    {index : List α → ℕ} {r : ℕ} (hr : 0 < r) :
    List.replicate r (TaggedLetter.tag : TaggedLetter α) ∉ taggedJ red index := by
  rintro (hnil | ⟨T, j, hT, hj, heq⟩)
  · have := congrArg List.length hnil
    simp only [List.length_replicate, List.length_nil] at this
    omega
  · obtain ⟨a, ha⟩ := head?_reverse_liftSigma_pre
      (List.replicate (cliqueIndexPos index T) TaggedLetter.tag) (hT.2.1 j hj)
    have hhead : (List.replicate r (TaggedLetter.tag : TaggedLetter α)).reverse.head? =
        some TaggedLetter.tag := by
      rw [List.reverse_replicate]
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rfl
    have h0 := congrArg (fun l => l.reverse.head?) heq
    rw [hhead, ha] at h0
    cases h0

/-- Exact cut characterization for a left test word `x = liftSigma w ++ .tag^{m(S)}`
with separator context `s = [.sep] ++ u_Q ++ [.sep]`. -/
theorem fourLetter_left_test_cut_iff
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {s : List A4} (hs_eq : ∃ u_Q : List A4, s = [.sep] ++ u_Q ++ [.sep])
    {S : Finset (List Bool)} (hS : IsLeftTest isRedBool S)
    (hS_in_I : ∀ i ∈ S, liftSigma i ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (w : List Bool)
    (k : Fin (liftSigma w ++ List.replicate (cliqueIndexPos shortlexPosEncode S) TaggedLetter.tag).length) :
    (liftSigma w ++ List.replicate (cliqueIndexPos shortlexPosEncode S) TaggedLetter.tag).drop k.val ++ s ∈
        WordMonoid (taggedSourceCode I J) ↔
      k.val < w.length ∧ w.drop k.val ∈ S := by
  let m := cliqueIndexPos shortlexPosEncode S
  let x := liftSigma w ++ List.replicate m .tag
  change x.drop k.val ++ s ∈ WordMonoid (taggedSourceCode I J) ↔ k.val < w.length ∧ w.drop k.val ∈ S
  rcases hs_eq with ⟨u_Q, rfl⟩
  have hI_unm : I ⊆ UnmarkedWords Bool := hI_sub.trans (taggedI_subset_unmarked _ _)
  have hJ_unm : J ⊆ UnmarkedWords Bool := hJ_sub.trans (taggedJ_subset_unmarked _ _)
  have hx_unm : x ∈ UnmarkedWords Bool := by
    refine unmarkedWords_append (liftSigma_mem_unmarkedWords w) ?_
    intro z hz
    rcases List.mem_replicate.mp hz with ⟨_, rfl⟩
    rfl
  have hxdrop_unm : x.drop k.val ∈ UnmarkedWords Bool := by
    intro z hz
    exact hx_unm z (List.mem_of_mem_drop hz)
  have hstep : x.drop k.val ++ ([.sep] ++ u_Q ++ [.sep]) ∈ WordMonoid (taggedSourceCode I J) ↔
      x.drop k.val ∈ I := by
    have heq : x.drop k.val ++ ([.sep] ++ u_Q ++ [.sep]) =
        x.drop k.val ++ [TaggedLetter.sep] ++ u_Q ++ [TaggedLetter.sep] ++ [] := by
      simp [List.append_assoc]
    rw [heq, mem_wordMonoid_taggedSourceCode_iff_double_sep hI_unm hJ_unm hI0 hJ0 hxdrop_unm
      (fun _ hz => by simp at hz) u_Q]
    exact ⟨fun h => h.1, fun h => ⟨h, hJ0⟩⟩
  rw [hstep]
  by_cases hk : k.val < w.length
  · have hlen_lift : (liftSigma w).length = w.length := by simp [liftSigma]
    have hx_drop : x.drop k.val = liftSigma (w.drop k.val) ++ List.replicate m .tag := by
      dsimp [x]
      rw [List.drop_append_of_le_length (by rw [hlen_lift]; exact hk.le)]
      congr 1
      simp [liftSigma, List.map_drop]
    rw [hx_drop]
    constructor
    · intro hmem
      refine ⟨hk, ?_⟩
      have htag : liftSigma (w.drop k.val) ++ List.replicate m .tag ∈
          taggedI isRedBool shortlexPosEncode := hI_sub hmem
      rcases htag with hnil | ⟨S', i', hS', hi', heq⟩
      · exfalso
        have hlen := congrArg List.length hnil
        simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
        have hm_pos := cliqueIndexPos_pos shortlexPosEncode S
        omega
      · have hwdrop_ne : w.drop k.val ≠ [] := by
          intro h0
          have hlen := congrArg List.length h0
          simp only [List.length_drop, List.length_nil] at hlen
          omega
        have hi'_ne : i' ≠ [] := hS'.2.1 i' hi'
        have hrev : List.replicate m TaggedLetter.tag ++ (liftSigma (w.drop k.val)).reverse =
            List.replicate (cliqueIndexPos shortlexPosEncode S') TaggedLetter.tag ++
              (liftSigma i').reverse := by
          have := congrArg List.reverse heq
          simpa [List.reverse_append, List.reverse_replicate] using this
        obtain ⟨hm_eq, hrev_eq⟩ := replicate_tag_append_eq
          (by simpa using liftSigma_reverse_head_ne_tag hwdrop_ne [])
          (by simpa using liftSigma_reverse_head_ne_tag hi'_ne [])
          hrev
        have hS_eq : S = S' :=
          cliqueIndexPos_injOn shortlexPosEncode_injOn S S' hS.2.1 hS'.2.1 hm_eq
        have hi_eq : w.drop k.val = i' :=
          liftSigma_injective (List.reverse_injective hrev_eq)
        rw [hi_eq]
        exact hS_eq ▸ hi'
    · rintro ⟨_, hdrop⟩
      exact hS_in_I (w.drop k.val) hdrop
  · have hge : w.length ≤ k.val := Nat.le_of_not_lt hk
    have hx_len : x.length = w.length + m := by simp [x, liftSigma]
    have hk_lt : k.val < w.length + m := by
      have := k.isLt
      rwa [← hx_len]
    have hdrop_eq : x.drop k.val = List.replicate (m - (k.val - w.length)) .tag := by
      dsimp [x]
      rw [List.drop_append]
      have h1 : (liftSigma w).drop k.val = [] := by
        rw [List.drop_eq_nil_iff]
        simp [liftSigma, hge]
      rw [h1, List.nil_append]
      simp [liftSigma, List.drop_replicate]
    rw [hdrop_eq]
    constructor
    · intro hmem
      exfalso
      have hpos : 0 < m - (k.val - w.length) := by omega
      exact list_replicate_tag_not_mem_taggedI hpos (hI_sub hmem)
    · rintro ⟨hk', _⟩
      exact absurd hk' hk

/-- Exact cut characterization for a right test word `y = .tag^{m(T)} ++ liftSigma w`
with separator context `t = [.sep] ++ u_P ++ [.sep]`. -/
theorem fourLetter_right_test_cut_iff
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {t : List A4} (ht_eq : ∃ u_P : List A4, t = [.sep] ++ u_P ++ [.sep])
    {T : Finset (List Bool)} (hT : IsRightTest isRedBool T)
    (hT_in_J : ∀ j ∈ T, List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma j ∈ J)
    (w : List Bool)
    (k : Fin (List.replicate (cliqueIndexPos shortlexPosEncode T) TaggedLetter.tag ++ liftSigma w).length) :
    t ++ (List.replicate (cliqueIndexPos shortlexPosEncode T) TaggedLetter.tag ++ liftSigma w).take (k.val + 1) ∈
        WordMonoid (taggedSourceCode I J) ↔
      cliqueIndexPos shortlexPosEncode T ≤ k.val ∧
        w.take (k.val + 1 - cliqueIndexPos shortlexPosEncode T) ∈ T := by
  let m := cliqueIndexPos shortlexPosEncode T
  let y := List.replicate m .tag ++ liftSigma w
  change t ++ y.take (k.val + 1) ∈ WordMonoid (taggedSourceCode I J) ↔
    m ≤ k.val ∧ w.take (k.val + 1 - m) ∈ T
  rcases ht_eq with ⟨u_P, rfl⟩
  have hI_unm : I ⊆ UnmarkedWords Bool := hI_sub.trans (taggedI_subset_unmarked _ _)
  have hJ_unm : J ⊆ UnmarkedWords Bool := hJ_sub.trans (taggedJ_subset_unmarked _ _)
  have hy_unm : y ∈ UnmarkedWords Bool := by
    refine unmarkedWords_append ?_ (liftSigma_mem_unmarkedWords w)
    intro z hz
    rcases List.mem_replicate.mp hz with ⟨_, rfl⟩
    rfl
  have hytake_unm : y.take (k.val + 1) ∈ UnmarkedWords Bool := by
    intro z hz
    exact hy_unm z (List.mem_of_mem_take hz)
  have hstep : ([.sep] ++ u_P ++ [.sep]) ++ y.take (k.val + 1) ∈ WordMonoid (taggedSourceCode I J) ↔
      y.take (k.val + 1) ∈ J := by
    have heq : ([.sep] ++ u_P ++ [.sep]) ++ y.take (k.val + 1) =
        [] ++ [TaggedLetter.sep] ++ u_P ++ [TaggedLetter.sep] ++ y.take (k.val + 1) := by
      simp [List.append_assoc]
    rw [heq, mem_wordMonoid_taggedSourceCode_iff_double_sep hI_unm hJ_unm hI0 hJ0
      (fun _ hz => by simp at hz) hytake_unm u_P]
    exact ⟨fun h => h.2, fun h => ⟨hI0, h⟩⟩
  rw [hstep]
  by_cases hmk : m ≤ k.val
  · have hy_take : y.take (k.val + 1) =
        List.replicate m .tag ++ liftSigma (w.take (k.val + 1 - m)) := by
      dsimp [y]
      rw [List.take_append, List.length_replicate,
        List.take_of_length_le (by simp; omega)]
      congr 1
      simp [liftSigma, List.map_take]
    rw [hy_take]
    constructor
    · intro hmem
      refine ⟨hmk, ?_⟩
      have htag : List.replicate m .tag ++ liftSigma (w.take (k.val + 1 - m)) ∈
          taggedJ isRedBool shortlexPosEncode := hJ_sub hmem
      rcases htag with hnil | ⟨T', j', hT', hj', heq⟩
      · exfalso
        have hlen := congrArg List.length hnil
        simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
        have hm_pos := cliqueIndexPos_pos shortlexPosEncode T
        omega
      · have hy_len : y.length = m + w.length := by simp [y, liftSigma]
        have hk_lt : k.val < m + w.length := by
          have := k.isLt
          rwa [← hy_len]
        have hwtake_ne : w.take (k.val + 1 - m) ≠ [] := by
          intro h0
          have hlen := congrArg List.length h0
          simp only [List.length_take, List.length_nil] at hlen
          omega
        have hj'_ne : j' ≠ [] := hT'.2.1 j' hj'
        obtain ⟨hm_eq, hlift_eq⟩ := replicate_tag_append_eq
          (by simpa using liftSigma_head_ne_tag hwtake_ne [])
          (by simpa using liftSigma_head_ne_tag hj'_ne [])
          heq
        have hT_eq : T = T' :=
          cliqueIndexPos_injOn shortlexPosEncode_injOn T T' hT.2.1 hT'.2.1 hm_eq
        have hj_eq : w.take (k.val + 1 - m) = j' := liftSigma_injective hlift_eq
        rw [hj_eq]
        exact hT_eq ▸ hj'
    · rintro ⟨_, htake⟩
      exact hT_in_J (w.take (k.val + 1 - m)) htake
  · have hlt : k.val + 1 ≤ m := by omega
    have htake_eq : y.take (k.val + 1) = List.replicate (k.val + 1) .tag := by
      dsimp [y]
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        Nat.min_eq_left hlt]
    rw [htake_eq]
    constructor
    · intro hmem
      exfalso
      exact list_replicate_tag_not_mem_taggedJ (Nat.succ_pos k.val) (hJ_sub hmem)
    · rintro ⟨hm_le, _⟩
      exact absurd hm_le hmk

end BoundaryAndTestCuts

section RepeatAndChangeTests

/-- Repeat cut suffixes (`b | b`) on `w : List Bool`. -/
def repeatCutSuffixes (b : Bool) (w : List Bool) : Finset (List Bool) :=
  ((Finset.range (w.length - 1)).filter
    (fun k => w[k]? = some b ∧ w[k + 1]? = some b)).image
    (fun k => w.drop (k + 1))

/-- Change cut prefixes (`b₁ | b₂`) on `w : List Bool`. -/
def changeCutPrefixes (b₁ b₂ : Bool) (w : List Bool) : Finset (List Bool) :=
  ((Finset.range (w.length - 1)).filter
    (fun k => w[k]? = some b₁ ∧ w[k + 1]? = some b₂)).image
    (fun k => w.take (k + 1))

theorem IsLeftTest.subset {α : Type*} {red : List α → Bool} {S S₀ : Finset (List α)}
    (hS : S.Nonempty) (hsub : S ⊆ S₀) (hS₀ : IsLeftTest red S₀) :
    IsLeftTest red S :=
  ⟨hS, fun i hi => hS₀.2.1 i (hsub hi),
    fun i hi v hv hvi => hS₀.2.2 i (hsub hi) v hv (hsub hvi)⟩

theorem IsRightTest.subset {α : Type*} {red : List α → Bool} {T T₀ : Finset (List α)}
    (hT : T.Nonempty) (hsub : T ⊆ T₀) (hT₀ : IsRightTest red T₀) :
    IsRightTest red T :=
  ⟨hT, fun j hj => hT₀.2.1 j (hsub hj),
    fun j hj v hv hjv => hT₀.2.2 j (hsub hj) v hv (hsub hjv)⟩

theorem repeatCutSuffixes_isLeftTest (b : Bool) (w : List Bool)
    (hne : (repeatCutSuffixes b w).Nonempty) :
    IsLeftTest isRedBool (repeatCutSuffixes b w) := by
  refine ⟨hne, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    have hk_lt : k < w.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    intro h0
    have hlen := congrArg List.length h0
    simp only [List.length_drop, List.length_nil] at hlen
    omega
  · intro i hi v hv hvi
    rcases Finset.mem_image.mp hi with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hvi with ⟨k₂, hk₂, hk₂_eq⟩
    have hk₁_f := Finset.mem_filter.mp hk₁
    have hk₂_f := Finset.mem_filter.mp hk₂
    have hk₁_lt : k₁ < w.length - 1 := Finset.mem_range.mp hk₁_f.1
    have hk₂_lt : k₂ < w.length - 1 := Finset.mem_range.mp hk₂_f.1
    have hk₁_b : w[k₁]? = some b := hk₁_f.2.1
    have hk₂_b : w[k₂ + 1]? = some b := hk₂_f.2.2
    have hlen_lt : (w.drop (k₁ + 1)).length < (w.drop (k₂ + 1)).length := by
      have := congrArg List.length hk₂_eq
      rw [List.length_append] at this
      have hpos : 0 < v.length := List.length_pos_iff.mpr hv
      omega
    have hk_lt : k₂ < k₁ := by
      simp only [List.length_drop] at hlen_lt
      omega
    have hv_head : v.head? = some b := by
      have hh := congrArg List.head? hk₂_eq
      rw [List.head?_append_of_ne_nil _ hv] at hh
      have hdrop_head : (w.drop (k₂ + 1)).head? = some b := by
        rw [List.head?_drop]
        exact hk₂_b
      exact hh.symm.trans hdrop_head
    have hv_last : v.getLast? = some b := by
      have hsplit : w.take (k₂ + 1) ++ v ++ w.drop (k₁ + 1) =
          w.take (k₁ + 1) ++ w.drop (k₁ + 1) := by
        rw [List.append_assoc, ← hk₂_eq, List.take_append_drop, List.take_append_drop]
      have htake_eq : w.take (k₂ + 1) ++ v = w.take (k₁ + 1) :=
        List.append_cancel_right hsplit
      have hl := congrArg List.getLast? htake_eq
      rw [List.getLast?_append_of_ne_nil _ hv] at hl
      have hlast : (w.take (k₁ + 1)).getLast? = some b := by
        have hlt : k₁ < w.length := by omega
        rw [List.take_succ_eq_append_getElem hlt, List.getLast?_append_of_ne_nil _ (by simp)]
        have hget : w[k₁]? = some (w[k₁]'hlt) := List.getElem?_eq_getElem hlt
        rw [hk₁_b] at hget
        have heqb : w[k₁]'hlt = b := Option.some.inj hget.symm
        simp [heqb]
      exact hl.trans hlast
    rw [isRedBool, hv_head, hv_last]
    simp

theorem changeCutPrefixes_isRightTest (b₁ b₂ : Bool) (hab : b₁ ≠ b₂) (w : List Bool)
    (hne : (changeCutPrefixes b₁ b₂ w).Nonempty) :
    IsRightTest isRedBool (changeCutPrefixes b₁ b₂ w) := by
  refine ⟨hne, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    have hk_lt : k < w.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    intro h0
    have hlen := congrArg List.length h0
    simp only [List.length_take, List.length_nil] at hlen
    omega
  · intro j hj v hv hjv
    rcases Finset.mem_image.mp hj with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hjv with ⟨k₂, hk₂, hk₂_eq⟩
    have hk₁_f := Finset.mem_filter.mp hk₁
    have hk₂_f := Finset.mem_filter.mp hk₂
    have hk₁_lt : k₁ < w.length - 1 := Finset.mem_range.mp hk₁_f.1
    have hk₂_lt : k₂ < w.length - 1 := Finset.mem_range.mp hk₂_f.1
    have hk₁_b₂ : w[k₁ + 1]? = some b₂ := hk₁_f.2.2
    have hk₂_b₁ : w[k₂]? = some b₁ := hk₂_f.2.1
    have hlen_lt : (w.take (k₁ + 1)).length < (w.take (k₂ + 1)).length := by
      have := congrArg List.length hk₂_eq
      rw [List.length_append] at this
      have hpos : 0 < v.length := List.length_pos_iff.mpr hv
      omega
    have hk_lt : k₁ < k₂ := by
      simp only [List.length_take] at hlen_lt
      omega
    have hv_head : v.head? = some b₂ := by
      have hsplit : w.take (k₁ + 1) ++ (v ++ w.drop (k₂ + 1)) =
          w.take (k₁ + 1) ++ w.drop (k₁ + 1) := by
        rw [← List.append_assoc, ← hk₂_eq, List.take_append_drop, List.take_append_drop]
      have hdrop_eq : v ++ w.drop (k₂ + 1) = w.drop (k₁ + 1) :=
        List.append_cancel_left hsplit
      have hh := congrArg List.head? hdrop_eq
      rw [List.head?_append_of_ne_nil _ hv] at hh
      have hhead : (w.drop (k₁ + 1)).head? = some b₂ := by
        rw [List.head?_drop]
        exact hk₁_b₂
      exact hh.trans hhead
    have hv_last : v.getLast? = some b₁ := by
      have hl := congrArg List.getLast? hk₂_eq
      rw [List.getLast?_append_of_ne_nil _ hv] at hl
      have hlast : (w.take (k₂ + 1)).getLast? = some b₁ := by
        have hlt : k₂ < w.length := by omega
        rw [List.take_succ_eq_append_getElem hlt, List.getLast?_append_of_ne_nil _ (by simp)]
        have hget : w[k₂]? = some (w[k₂]'hlt) := List.getElem?_eq_getElem hlt
        rw [hk₂_b₁] at hget
        have heqb : w[k₂]'hlt = b₁ := Option.some.inj hget.symm
        simp [heqb]
      exact hl.symm.trans hlast
    rw [isRedBool, hv_head, hv_last]
    simp [hab.symm]

end RepeatAndChangeTests

section AveragingAndSlice

/-- Length-`k` normalized `ℓ¹` mean of `F.Q` on `liftSigma (Bool^k)`. -/
noncomputable def meanQ4 {C : Set (List A4)} (F : BoundedThinComplexFactors A4 C) (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ x : Fin k → Bool, ‖F.Q (liftSigma (List.ofFn x))‖

/-- Length-`k` normalized `ℓ¹` mean of `F.P` on `liftSigma (Bool^k)`. -/
noncomputable def meanP4 {C : Set (List A4)} (F : BoundedThinComplexFactors A4 C) (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ y : Fin k → Bool, ‖F.P (liftSigma (List.ofFn y))‖

theorem meanQ4_nonneg {C : Set (List A4)} (F : BoundedThinComplexFactors A4 C) (k : ℕ) :
    0 ≤ meanQ4 F k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem meanP4_nonneg {C : Set (List A4)} (F : BoundedThinComplexFactors A4 C) (k : ℕ) :
    0 ≤ meanP4 F k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

@[simp]
theorem meanQ4_zero {C : Set (List A4)} (F : BoundedThinComplexFactors A4 C) :
    meanQ4 F 0 = ‖F.Q []‖ := by
  have h0 : ∀ x : Fin 0 → Bool, ‖F.Q (liftSigma (List.ofFn x))‖ = ‖F.Q []‖ := by
    intro x
    have hx : List.ofFn x = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hx, liftSigma_nil]
  simp only [meanQ4, pow_zero, one_mul]
  calc ∑ x : Fin 0 → Bool, ‖F.Q (liftSigma (List.ofFn x))‖
      = ∑ _x : Fin 0 → Bool, ‖F.Q []‖ := Finset.sum_congr rfl fun x _ => h0 x
    _ = ‖F.Q []‖ := by simp

@[simp]
theorem meanP4_zero {C : Set (List A4)} (F : BoundedThinComplexFactors A4 C) :
    meanP4 F 0 = ‖F.P []‖ := by
  have h0 : ∀ y : Fin 0 → Bool, ‖F.P (liftSigma (List.ofFn y))‖ = ‖F.P []‖ := by
    intro y
    have hy : List.ofFn y = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hy, liftSigma_nil]
  simp only [meanP4, pow_zero, one_mul]
  calc ∑ y : Fin 0 → Bool, ‖F.P (liftSigma (List.ofFn y))‖
      = ∑ _y : Fin 0 → Bool, ‖F.P []‖ := Finset.sum_congr rfl fun y _ => h0 y
    _ = ‖F.P []‖ := by simp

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
  · simp
  · intro i hi1 hi2
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    simp [splitFinFunCut]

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
      · simp [h2]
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

private theorem left_repeat_cut_sum_le
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hI_tests : ∀ S : Finset (List Bool), IsLeftTest isRedBool S →
      (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ i ∈ S, liftSigma i ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (F : BoundedThinComplexFactors A4 (taggedSourceCode I J))
    {s : List A4} (hs_eq : ∃ u_Q : List A4, s = [.sep] ++ u_Q ++ [.sep])
    (D_Q : ℝ) (hDQ : 0 ≤ D_Q)
    (hcutQ : ∀ x : List A4,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) *
          (wsChar (WordMonoid (taggedSourceCode I J)) : WordSeries A4 ℂ) (x.drop i ++ s)‖ ≤ D_Q)
    (w : Fin (N + 1) → Bool) (b : Bool) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = b ∧ w m.succ = b),
      ‖F.Q (liftSigma ((List.ofFn w).take (m.1 + 1)))‖ ≤ 4 * D_Q := by
  let C := taggedSourceCode I J
  let wL : List Bool := List.ofFn w
  let T_b : Finset (Fin N) :=
    Finset.univ.filter (fun m : Fin N => w m.castSucc = b ∧ w m.succ = b)
  have hwL_len : wL.length = N + 1 := List.length_ofFn
  have hwL_get : ∀ (idx : ℕ) (hidx : idx < N + 1),
      wL[idx]'(by rw [hwL_len]; exact hidx) = w ⟨idx, hidx⟩ := by
    intro idx hidx
    exact List.getElem_ofFn (by rw [hwL_len]; exact hidx)
  refine sum_norm_le_four_mul_of_nonempty_subsum_le T_b
    (fun m => F.Q (liftSigma (wL.take (m.1 + 1)))) D_Q hDQ ?_
  intro A hA hAne
  let S' : Finset (List Bool) := A.image (fun m : Fin N => wL.drop (m.1 + 1))
  have hS'_ne : S'.Nonempty := hAne.image _
  have hS'_sub_rep : S' ⊆ repeatCutSuffixes b wL := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, hmA, rfl⟩
    have hmT := Finset.mem_filter.mp (hA hmA)
    refine Finset.mem_image.mpr ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩, rfl⟩
    · rw [hwL_len]; exact m.isLt
    · rw [List.getElem?_eq_getElem (by rw [hwL_len]; omega), hwL_get m.1 (by omega)]
      exact congrArg some hmT.2.1
    · rw [List.getElem?_eq_getElem (by rw [hwL_len]; omega), hwL_get (m.1 + 1) (by omega)]
      exact congrArg some hmT.2.2
  have hS'_left : IsLeftTest isRedBool S' :=
    IsLeftTest.subset hS'_ne hS'_sub_rep
      (repeatCutSuffixes_isLeftTest b wL (let ⟨u, hu⟩ := hS'_ne; ⟨u, hS'_sub_rep hu⟩))
  have hS'_len : ∀ u ∈ S', u.length ≤ N + 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
    rw [List.length_drop, hwL_len]
    omega
  have hS'_in_I : ∀ u ∈ S',
      liftSigma u ++ List.replicate (cliqueIndexPos shortlexPosEncode S') .tag ∈ I :=
    hI_tests S' hS'_left hS'_len
  let M := cliqueIndexPos shortlexPosEncode S'
  let x' : List A4 := liftSigma wL ++ List.replicate M .tag
  let toCut : Fin N → Fin x'.length := fun m =>
    ⟨m.1 + 1, by
      simp only [x', List.length_append, List.length_replicate, liftSigma, List.length_map, hwL_len]
      have hml := m.isLt
      have hM := cliqueIndexPos_pos shortlexPosEncode S'
      omega⟩
  have htoCut_inj : Function.Injective toCut := by
    intro m₁ m₂ h
    have hval := congrArg Fin.val h
    exact Fin.ext (by simpa [toCut] using hval)
  let gQ : Fin x'.length → ℂ := fun i =>
    F.Q (x'.take i) * (wsChar (WordMonoid C) : WordSeries A4 ℂ) (x'.drop i ++ s)
  have hsum_eq : ∑ m ∈ A, F.Q (liftSigma (wL.take (m.1 + 1))) = ∑ i : Fin x'.length, gQ i := by
    have hterm : ∀ m ∈ A, F.Q (liftSigma (wL.take (m.1 + 1))) = gQ (toCut m) := by
      intro m hm
      have htake_x : x'.take (toCut m) = liftSigma (wL.take (m.1 + 1)) := by
        dsimp [x', toCut]
        rw [List.take_append_of_le_length (by simp [liftSigma, hwL_len])]
        simp [liftSigma, List.map_take]
      have hmem_cut : x'.drop (toCut m).val ++ s ∈ WordMonoid C := by
        rw [fourLetter_left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs_eq hS'_left hS'_in_I wL (toCut m)]
        refine ⟨?_, Finset.mem_image_of_mem _ hm⟩
        rw [hwL_len]
        have := m.isLt
        dsimp [toCut]
        omega
      dsimp [gQ]
      rw [htake_x, wsChar_mem hmem_cut, mul_one]
    have hzero : ∀ i : Fin x'.length, i ∉ A.image toCut → gQ i = 0 := by
      intro i hi
      have hnot_mem : x'.drop i.val ++ s ∉ WordMonoid C := by
        intro hmem
        rw [fourLetter_left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs_eq hS'_left hS'_in_I wL i] at hmem
        rcases hmem with ⟨hi_lt, hi_S'⟩
        rcases Finset.mem_image.mp hi_S' with ⟨m, hmA, hm_eq⟩
        have hlen := congrArg List.length hm_eq
        simp only [List.length_drop, hwL_len] at hlen
        have hm_l := m.isLt
        have hi_le : i.val ≤ N + 1 := by rw [← hwL_len]; exact hi_lt.le
        have hm1_le : m.1 + 1 ≤ N + 1 := by omega
        have hi_eq : i.val = m.1 + 1 := by omega
        exact hi (Finset.mem_image.mpr ⟨m, hmA, Fin.ext hi_eq.symm⟩)
      dsimp [gQ]
      rw [wsChar_not_mem hnot_mem, mul_zero]
    calc ∑ m ∈ A, F.Q (liftSigma (wL.take (m.1 + 1)))
        = ∑ m ∈ A, gQ (toCut m) := Finset.sum_congr rfl hterm
      _ = ∑ i ∈ A.image toCut, gQ i :=
          (Finset.sum_image (fun x _ y _ => @htoCut_inj x y)).symm
      _ = ∑ i : Fin x'.length, gQ i :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
  rw [hsum_eq]
  exact hcutQ x'

private theorem right_change_cut_sum_le
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hJ_tests : ∀ T : Finset (List Bool), IsRightTest isRedBool T →
      (∀ v ∈ T, v.length ≤ N + 1) →
      ∀ j ∈ T, List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma j ∈ J)
    (F : BoundedThinComplexFactors A4 (taggedSourceCode I J))
    {t : List A4} (ht_eq : ∃ u_P : List A4, t = [.sep] ++ u_P ++ [.sep])
    (D_P : ℝ) (hDP : 0 ≤ D_P)
    (hcutP : ∀ y : List A4,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (taggedSourceCode I J)) : WordSeries A4 ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P)
    (w : Fin (N + 1) → Bool) (b₁ b₂ : Bool) (hab : b₁ ≠ b₂) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = b₁ ∧ w m.succ = b₂),
      ‖F.P (liftSigma ((List.ofFn w).drop (m.1 + 1)))‖ ≤ 4 * D_P := by
  let C := taggedSourceCode I J
  let wL : List Bool := List.ofFn w
  let S_ab : Finset (Fin N) :=
    Finset.univ.filter (fun m : Fin N => w m.castSucc = b₁ ∧ w m.succ = b₂)
  have hwL_len : wL.length = N + 1 := List.length_ofFn
  have hwL_get : ∀ (idx : ℕ) (hidx : idx < N + 1),
      wL[idx]'(by rw [hwL_len]; exact hidx) = w ⟨idx, hidx⟩ := by
    intro idx hidx
    exact List.getElem_ofFn (by rw [hwL_len]; exact hidx)
  refine sum_norm_le_four_mul_of_nonempty_subsum_le S_ab
    (fun m => F.P (liftSigma (wL.drop (m.1 + 1)))) D_P hDP ?_
  intro A hA hAne
  let T' : Finset (List Bool) := A.image (fun m : Fin N => wL.take (m.1 + 1))
  have hT'_ne : T'.Nonempty := hAne.image _
  have hT'_sub_chg : T' ⊆ changeCutPrefixes b₁ b₂ wL := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, hmA, rfl⟩
    have hmS := Finset.mem_filter.mp (hA hmA)
    refine Finset.mem_image.mpr ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩, rfl⟩
    · rw [hwL_len]; exact m.isLt
    · rw [List.getElem?_eq_getElem (by rw [hwL_len]; omega), hwL_get m.1 (by omega)]
      exact congrArg some hmS.2.1
    · rw [List.getElem?_eq_getElem (by rw [hwL_len]; omega), hwL_get (m.1 + 1) (by omega)]
      exact congrArg some hmS.2.2
  have hT'_right : IsRightTest isRedBool T' :=
    IsRightTest.subset hT'_ne hT'_sub_chg
      (changeCutPrefixes_isRightTest b₁ b₂ hab wL (let ⟨u, hu⟩ := hT'_ne; ⟨u, hT'_sub_chg hu⟩))
  have hT'_len : ∀ v ∈ T', v.length ≤ N + 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, _, rfl⟩
    rw [List.length_take, hwL_len]
    omega
  have hT'_in_J : ∀ v ∈ T',
      List.replicate (cliqueIndexPos shortlexPosEncode T') .tag ++ liftSigma v ∈ J :=
    hJ_tests T' hT'_right hT'_len
  let M := cliqueIndexPos shortlexPosEncode T'
  let y' : List A4 := List.replicate M .tag ++ liftSigma wL
  let toCut : Fin N → Fin y'.length := fun m =>
    ⟨M + m.1, by
      simp only [y', List.length_append, List.length_replicate, liftSigma, List.length_map, hwL_len]
      have := m.isLt
      omega⟩
  have htoCut_inj : Function.Injective toCut := by
    intro m₁ m₂ h
    have hval := congrArg Fin.val h
    exact Fin.ext (by dsimp [toCut] at hval; omega)
  let gP : Fin y'.length → ℂ := fun i =>
    (wsChar (WordMonoid C) : WordSeries A4 ℂ) (t ++ y'.take (i.val + 1)) * F.P (y'.drop (i.val + 1))
  have hsum_eq : ∑ m ∈ A, F.P (liftSigma (wL.drop (m.1 + 1))) = ∑ i : Fin y'.length, gP i := by
    have hterm : ∀ m ∈ A, F.P (liftSigma (wL.drop (m.1 + 1))) = gP (toCut m) := by
      intro m hm
      have hdrop_y : y'.drop ((toCut m).val + 1) = liftSigma (wL.drop (m.1 + 1)) := by
        dsimp [y', toCut]
        rw [List.drop_append, List.length_replicate,
          List.drop_of_length_le (by simp; omega), List.nil_append,
          show M + m.1 + 1 - M = m.1 + 1 by omega]
        simp [liftSigma, List.map_drop]
      have hmem_cut : t ++ y'.take ((toCut m).val + 1) ∈ WordMonoid C := by
        rw [fourLetter_right_test_cut_iff hI_sub hJ_sub hI0 hJ0 ht_eq hT'_right hT'_in_J wL (toCut m)]
        refine ⟨by dsimp [toCut]; omega, ?_⟩
        rw [show (toCut m).val + 1 - M = m.1 + 1 by dsimp [toCut]; omega]
        exact Finset.mem_image_of_mem _ hm
      dsimp [gP]
      rw [hdrop_y, wsChar_mem hmem_cut, one_mul]
    have hzero : ∀ i : Fin y'.length, i ∉ A.image toCut → gP i = 0 := by
      intro i hi
      have hnot_mem : t ++ y'.take (i.val + 1) ∉ WordMonoid C := by
        intro hmem
        rw [fourLetter_right_test_cut_iff hI_sub hJ_sub hI0 hJ0 ht_eq hT'_right hT'_in_J wL i] at hmem
        rcases hmem with ⟨hmi, hi_T'⟩
        rcases Finset.mem_image.mp hi_T' with ⟨m, hmA, hm_eq⟩
        have hlen := congrArg List.length hm_eq
        simp only [List.length_take, hwL_len] at hlen
        have hy_len : y'.length = M + (N + 1) := by
          simp [y', liftSigma, hwL_len]
        have hi_lt : i.val < M + (N + 1) := by
          have := i.isLt
          rwa [← hy_len]
        have hm_l := m.isLt
        have hm1_le : m.1 + 1 ≤ N + 1 := by omega
        have hi_le : i.val + 1 - M ≤ N + 1 := by omega
        have hi_eq : i.val = M + m.1 := by omega
        exact hi (Finset.mem_image.mpr ⟨m, hmA, Fin.ext hi_eq.symm⟩)
      dsimp [gP]
      rw [wsChar_not_mem hnot_mem, zero_mul]
    calc ∑ m ∈ A, F.P (liftSigma (wL.drop (m.1 + 1)))
        = ∑ m ∈ A, gP (toCut m) := Finset.sum_congr rfl hterm
      _ = ∑ i ∈ A.image toCut, gP i :=
          (Finset.sum_image (fun x _ y _ => @htoCut_inj x y)).symm
      _ = ∑ i : Fin y'.length, gP i :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
  rw [hsum_eq]
  exact hcutP y'

theorem left_test_sum_bound_4
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hI_tests : ∀ S : Finset (List Bool), IsLeftTest isRedBool S →
      (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ i ∈ S, liftSigma i ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (F : BoundedThinComplexFactors A4 (taggedSourceCode I J))
    {s : List A4} (hs_eq : ∃ u_Q : List A4, s = [.sep] ++ u_Q ++ [.sep])
    (D_Q : ℝ) (hDQ : 0 ≤ D_Q)
    (hcutQ : ∀ x : List A4,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) *
          (wsChar (WordMonoid (taggedSourceCode I J)) : WordSeries A4 ℂ) (x.drop i ++ s)‖ ≤ D_Q) :
    ∑ k ∈ Finset.range (N + 1), meanQ4 F k ≤ ‖F.Q []‖ + 16 * D_Q := by
  have hsum_pos : ∑ m : Fin N, meanQ4 F (m.1 + 1) ≤ 16 * D_Q := by
    have hw_bound : ∀ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ = w m.castSucc then
            ‖F.Q (liftSigma ((List.ofFn w).take (m.1 + 1)))‖
          else 0) ≤ 8 * D_Q := by
      intro w
      have hff := left_repeat_cut_sum_le hI_sub hJ_sub hI0 hJ0 hI_tests F hs_eq D_Q hDQ hcutQ w false
      have htt := left_repeat_cut_sum_le hI_sub hJ_sub hI0 hJ0 hI_tests F hs_eq D_Q hDQ hcutQ w true
      have hsplit : (∑ m : Fin N, if w m.succ = w m.castSucc then
            ‖F.Q (liftSigma ((List.ofFn w).take (m.1 + 1)))‖ else 0) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = false ∧ w m.succ = false),
            ‖F.Q (liftSigma ((List.ofFn w).take (m.1 + 1)))‖) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = true ∧ w m.succ = true),
            ‖F.Q (liftSigma ((List.ofFn w).take (m.1 + 1)))‖) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        cases w m.castSucc <;> cases w m.succ <;> simp
      linarith
    have havg : ∑ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ = w m.castSucc then
            ‖F.Q (liftSigma ((List.ofFn w).take (m.1 + 1)))‖
          else 0) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q) := by
      calc ∑ w : Fin (N + 1) → Bool, _
          ≤ ∑ _w : Fin (N + 1) → Bool, (8 * D_Q) := Finset.sum_le_sum fun w _ => hw_bound w
        _ = ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q) := by simp
    have hswap :
        ∑ w : Fin (N + 1) → Bool,
          ∑ m : Fin N,
            (if w m.succ = w m.castSucc then
              ‖F.Q (liftSigma ((List.ofFn w).take (m.1 + 1)))‖
            else 0) =
        ∑ m : Fin N, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
          ∑ x : Fin (m.1 + 1) → Bool, ‖F.Q (liftSigma (List.ofFn x))‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      let e := splitFinFunAt m.succ
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      have hpt : ∀ x : Fin (m.1 + 1) → Bool, ∀ b : Bool, ∀ r : Fin (N + 1 - 1 - (m.1 + 1)) → Bool,
          (if (e.symm (x, b, r)) m.succ = (e.symm (x, b, r)) m.castSucc then
            ‖F.Q (liftSigma ((List.ofFn (e.symm (x, b, r))).take (m.1 + 1)))‖ else 0) =
          (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then
            ‖F.Q (liftSigma (List.ofFn x))‖ else 0) := by
        intro x b r
        have htake : (List.ofFn (e.symm (x, b, r))).take (m.1 + 1) = List.ofFn x :=
          ofFn_splitFinFunAt_take m.succ x b r
        have hcast : (e.symm (x, b, r)) m.castSucc = x ⟨m.1, Nat.lt_succ_self m.1⟩ := by
          have hlt : (m.castSucc : Fin (N + 1)).1 < m.succ.1 := Nat.lt_succ_self m.1
          change (if h1 : (m.castSucc : Fin (N + 1)).1 < m.succ.1 then
            x ⟨(m.castSucc : Fin (N + 1)).1, h1⟩ else _) = _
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
              ‖F.Q (liftSigma ((List.ofFn (e.symm (x, b, r))).take (m.1 + 1)))‖ else 0)
          = ∑ b : Bool, ∑ _r : Fin (N + 1 - 1 - (m.1 + 1)) → Bool,
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then
                ‖F.Q (liftSigma (List.ofFn x))‖ else 0) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => hpt x b r
        _ = ∑ b : Bool, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then
                ‖F.Q (liftSigma (List.ofFn x))‖ else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, show N + 1 - 1 - (m.1 + 1) = N - 1 - m.1 by omega, nsmul_eq_mul]
        _ = ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) * ∑ b : Bool,
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then
                ‖F.Q (liftSigma (List.ofFn x))‖ else 0) := by
            rw [← Finset.mul_sum]
        _ = ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) * ‖F.Q (liftSigma (List.ofFn x))‖ := by
            congr 1
            cases x ⟨m.1, Nat.lt_succ_self m.1⟩ <;> simp
    rw [hswap] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N + 1))
    have hpow : ∀ m : Fin N,
        (2 : ℝ)⁻¹ ^ (N + 1) * ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) =
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m.1 + 1)) := by
      intro m
      have hml := m.isLt
      push_cast
      rw [inv_pow, inv_pow]
      field_simp
      rw [← pow_succ, ← pow_add, show N - 1 - m.1 + 1 + (m.1 + 1) = N + 1 by omega]
    have hlhs :
        (2 : ℝ)⁻¹ ^ (N + 1) *
          ∑ m : Fin N, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
            ∑ x : Fin (m.1 + 1) → Bool, ‖F.Q (liftSigma (List.ofFn x))‖ =
        (2 : ℝ)⁻¹ * ∑ m : Fin N, meanQ4 F (m.1 + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, hpow m, mul_assoc]
      rfl
    have hrhs : (2 : ℝ)⁻¹ ^ (N + 1) * (((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q)) = 8 * D_Q := by
      push_cast
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  rw [Finset.sum_range_succ', meanQ4_zero, ← Fin.sum_univ_eq_sum_range (fun m => meanQ4 F (m + 1))]
  linarith

theorem right_test_sum_bound_4
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hJ_tests : ∀ T : Finset (List Bool), IsRightTest isRedBool T →
      (∀ v ∈ T, v.length ≤ N + 1) →
      ∀ j ∈ T, List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma j ∈ J)
    (F : BoundedThinComplexFactors A4 (taggedSourceCode I J))
    {t : List A4} (ht_eq : ∃ u_P : List A4, t = [.sep] ++ u_P ++ [.sep])
    (D_P : ℝ) (hDP : 0 ≤ D_P)
    (hcutP : ∀ y : List A4,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (taggedSourceCode I J)) : WordSeries A4 ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P) :
    ∑ k ∈ Finset.range (N + 1), meanP4 F k ≤ ‖F.P []‖ + 16 * D_P := by
  have hsum_pos : ∑ m : Fin N, meanP4 F (N - m.1) ≤ 16 * D_P := by
    have hw_bound : ∀ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ ≠ w m.castSucc then
            ‖F.P (liftSigma ((List.ofFn w).drop (m.1 + 1)))‖
          else 0) ≤ 8 * D_P := by
      intro w
      have h01 := right_change_cut_sum_le hI_sub hJ_sub hI0 hJ0 hJ_tests F ht_eq D_P hDP hcutP
        w false true (by decide)
      have h10 := right_change_cut_sum_le hI_sub hJ_sub hI0 hJ0 hJ_tests F ht_eq D_P hDP hcutP
        w true false (by decide)
      have hsplit : (∑ m : Fin N, if w m.succ ≠ w m.castSucc then
            ‖F.P (liftSigma ((List.ofFn w).drop (m.1 + 1)))‖ else 0) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = false ∧ w m.succ = true),
            ‖F.P (liftSigma ((List.ofFn w).drop (m.1 + 1)))‖) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = true ∧ w m.succ = false),
            ‖F.P (liftSigma ((List.ofFn w).drop (m.1 + 1)))‖) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        cases w m.castSucc <;> cases w m.succ <;> simp
      linarith
    have havg : ∑ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ ≠ w m.castSucc then
            ‖F.P (liftSigma ((List.ofFn w).drop (m.1 + 1)))‖
          else 0) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P) := by
      calc ∑ w : Fin (N + 1) → Bool, _
          ≤ ∑ _w : Fin (N + 1) → Bool, (8 * D_P) := Finset.sum_le_sum fun w _ => hw_bound w
        _ = ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P) := by simp
    have hswap :
        ∑ w : Fin (N + 1) → Bool,
          ∑ m : Fin N,
            (if w m.succ ≠ w m.castSucc then
              ‖F.P (liftSigma ((List.ofFn w).drop (m.1 + 1)))‖
            else 0) =
        ∑ m : Fin N, ((2 ^ m.1 : ℕ) : ℝ) *
          ∑ y : Fin (N - m.1) → Bool, ‖F.P (liftSigma (List.ofFn y))‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      let e := splitFinFunAt m.castSucc
      rw [← e.symm.sum_comp]
      simp_rw [Fintype.sum_prod_type]
      have hpt : ∀ x : Fin m.castSucc.1 → Bool, ∀ b : Bool, ∀ r : Fin (N + 1 - 1 - m.castSucc.1) → Bool,
          (if (e.symm (x, b, r)) m.succ ≠ (e.symm (x, b, r)) m.castSucc then
            ‖F.P (liftSigma ((List.ofFn (e.symm (x, b, r))).drop (m.1 + 1)))‖ else 0) =
          (if r ⟨0, by have := m.isLt; simp only [Fin.val_castSucc]; omega⟩ ≠ b then
            ‖F.P (liftSigma (List.ofFn r))‖ else 0) := by
        intro x b r
        have hdrop : (List.ofFn (e.symm (x, b, r))).drop (m.1 + 1) = List.ofFn r :=
          ofFn_splitFinFunAt_drop m.castSucc x b r
        have hcast : (e.symm (x, b, r)) m.castSucc = b := by
          simp [e, splitFinFunAt]
        have hsucc : (e.symm (x, b, r)) m.succ =
            r ⟨0, by have := m.isLt; simp only [Fin.val_castSucc]; omega⟩ := by
          have h1 : ¬ m.1 + 1 < m.1 := by omega
          change (if h1 : m.1 + 1 < m.1 then x ⟨m.1 + 1, h1⟩
            else if h2 : m.1 + 1 = m.1 then b else r ⟨m.1 + 1 - (m.1 + 1), _⟩) = _
          simp [h1]
        rw [hdrop, hcast, hsucc]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun r _ => hpt x b r]
      simp only [Fin.val_castSucc]
      calc ∑ _x : Fin m.1 → Bool, ∑ b : Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool,
            (if r ⟨0, by have := m.isLt; omega⟩ ≠ b then
              ‖F.P (liftSigma (List.ofFn r))‖ else 0)
          = ∑ _x : Fin m.1 → Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool, ∑ b : Bool,
              (if r ⟨0, by have := m.isLt; omega⟩ ≠ b then
                ‖F.P (liftSigma (List.ofFn r))‖ else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ _x : Fin m.1 → Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool,
              ‖F.P (liftSigma (List.ofFn r))‖ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun r _ => ?_
            cases r ⟨0, by have := m.isLt; omega⟩ <;> simp
        _ = ((2 ^ m.1 : ℕ) : ℝ) * ∑ r : Fin (N - m.1) → Bool, ‖F.P (liftSigma (List.ofFn r))‖ := by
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
            ∑ y : Fin (N - m.1) → Bool, ‖F.P (liftSigma (List.ofFn y))‖ =
        (2 : ℝ)⁻¹ * ∑ m : Fin N, meanP4 F (N - m.1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, hpow m, mul_assoc]
      rfl
    have hrhs : (2 : ℝ)⁻¹ ^ (N + 1) * (((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P)) = 8 * D_P := by
      push_cast
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  have hrev : ∑ m : Fin N, meanP4 F (m.1 + 1) = ∑ m : Fin N, meanP4 F (N - m.1) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hml := m.isLt
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [Finset.sum_range_succ', meanP4_zero,
    ← Fin.sum_univ_eq_sum_range (fun n => meanP4 F (n + 1)), hrev]
  linarith

/-- Empty-middle slice identity on `liftSigma w` for any `I, J` tagged source code. -/
theorem fourLetter_slice_equation
    {I J : Set (List A4)} (hC : IsCode (taggedSourceCode I J))
    (F : BoundedThinComplexFactors A4 (taggedSourceCode I J))
    (w : List Bool) :
    ∑ k : Fin (w.length + 1),
      F.Q (liftSigma (w.take k)) * F.P (liftSigma (w.drop k)) = 1 := by
  let C := taggedSourceCode I J
  have huniv := congrFun (wsChar_univ_eq_Q_mul_Wstar_mul_P hC F) (liftSigma w)
  have h1 : wsMul (wsMul F.Q (wsChar (WordMonoid C))) F.P (liftSigma w) = 1 := by
    simpa [wsChar_mem (Set.mem_univ (liftSigma w))] using huniv.symm
  rw [wsMul_apply] at h1
  have hcollapse : ∀ j : Fin ((liftSigma w).length + 1),
      wsMul F.Q (wsChar (WordMonoid C)) ((liftSigma w).take j) =
        F.Q ((liftSigma w).take j) := by
    intro j
    rw [wsMul_apply]
    let ilast : Fin (((liftSigma w).take j).length + 1) := Fin.last ((liftSigma w).take j).length
    have hsum : (∑ i : Fin (((liftSigma w).take j).length + 1),
        F.Q (((liftSigma w).take j).take i) *
          (wsChar (WordMonoid C) : WordSeries A4 ℂ) (((liftSigma w).take j).drop i)) =
        F.Q (((liftSigma w).take j).take ilast) *
          (wsChar (WordMonoid C) : WordSeries A4 ℂ) (((liftSigma w).take j).drop ilast) := by
      refine Finset.sum_eq_single ilast (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hdrop_ne : ((liftSigma w).take j).drop i ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at hlen
        apply hi
        ext
        simp only [ilast, Fin.val_last]
        have hi_le := Nat.lt_succ_iff.mp i.isLt
        omega
      have hnot_mem : ((liftSigma w).take j).drop i ∉ WordMonoid C := by
        rintro ⟨ws, hws, hflat⟩
        cases ws with
        | nil => exact hdrop_ne hflat.symm
        | cons c cs =>
          have hsep : TaggedLetter.sep ∈ c := taggedSourceCode_mem_has_sep c (hws c (by simp))
          have hsep_drop : TaggedLetter.sep ∈ ((liftSigma w).take j).drop i := by
            rw [← hflat]
            simp [hsep]
          have hsep_lift : TaggedLetter.sep ∈ liftSigma w :=
            List.mem_of_mem_take (List.mem_of_mem_drop hsep_drop)
          exact liftSigma_sep_not_mem w hsep_lift
      rw [wsChar_not_mem hnot_mem, mul_zero]
    rw [hsum]
    have htake : ((liftSigma w).take j).take ilast = (liftSigma w).take j := by
      simp [ilast]
    have hdrop : ((liftSigma w).take j).drop ilast = [] := by
      simp [ilast]
    rw [htake, hdrop, wsChar_mem (nil_mem_wordMonoid C), mul_one]
  simp_rw [hcollapse] at h1
  have hlen_lift : (liftSigma w).length = w.length := by simp [liftSigma]
  let e : Fin ((liftSigma w).length + 1) ≃ Fin (w.length + 1) := finCongr (by rw [hlen_lift])
  rw [← e.symm.sum_comp] at h1
  have hcongr : (∑ k : Fin (w.length + 1),
      F.Q ((liftSigma w).take (e.symm k)) * F.P ((liftSigma w).drop (e.symm k))) =
      ∑ k : Fin (w.length + 1), F.Q (liftSigma (w.take k)) * F.P (liftSigma (w.drop k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    change F.Q ((liftSigma w).take k.1) * F.P ((liftSigma w).drop k.1) =
      F.Q (liftSigma (w.take k.1)) * F.P (liftSigma (w.drop k.1))
    simp [liftSigma, List.map_take, List.map_drop]
  rwa [← hcongr]

theorem slice_mean_inequality_4
    {I J : Set (List A4)} (hC : IsCode (taggedSourceCode I J))
    (F : BoundedThinComplexFactors A4 (taggedSourceCode I J)) (n : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (n + 1), meanQ4 F k * meanP4 F (n - k) := by
  have hw_bound : ∀ w : Fin n → Bool, (1 : ℝ) ≤
      ∑ k : Fin (n + 1),
        ‖F.Q (liftSigma ((List.ofFn w).take k.1))‖ *
          ‖F.P (liftSigma ((List.ofFn w).drop k.1))‖ := by
    intro w
    have hwL_len : (List.ofFn w).length = n := List.length_ofFn
    have hseq := fourLetter_slice_equation hC F (List.ofFn w)
    let e1 : Fin ((List.ofFn w).length + 1) ≃ Fin (n + 1) := finCongr (by rw [hwL_len])
    rw [← e1.symm.sum_comp] at hseq
    have h1c : (1 : ℝ) = ‖(1 : ℂ)‖ := by
      rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
    rw [h1c, ← hseq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Complex.norm_mul]
    rfl
  have havg : ((2 ^ n : ℕ) : ℝ) ≤
      ∑ w : Fin n → Bool, ∑ k : Fin (n + 1),
        ‖F.Q (liftSigma ((List.ofFn w).take k.1))‖ *
          ‖F.P (liftSigma ((List.ofFn w).drop k.1))‖ := by
    calc ((2 ^ n : ℕ) : ℝ) = ∑ _w : Fin n → Bool, (1 : ℝ) := by simp
      _ ≤ ∑ w : Fin n → Bool, _ := Finset.sum_le_sum fun w _ => hw_bound w
  have hS0 :
      (∑ w : Fin n → Bool, ∑ k : Fin (n + 1),
        ‖F.Q (liftSigma ((List.ofFn w).take k.1))‖ *
          ‖F.P (liftSigma ((List.ofFn w).drop k.1))‖) =
      ∑ k : Fin (n + 1),
        (∑ x : Fin k.1 → Bool, ‖F.Q (liftSigma (List.ofFn x))‖) *
        (∑ y : Fin (n - k.1) → Bool, ‖F.P (liftSigma (List.ofFn y))‖) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_le : k.1 ≤ n := Nat.lt_succ_iff.mp k.isLt
    let e := splitFinFunCut k.1 hk_le
    rw [← e.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ x : Fin k.1 → Bool, ∀ y : Fin (n - k.1) → Bool,
        ‖F.Q (liftSigma ((List.ofFn (e.symm (x, y))).take k.1))‖ *
          ‖F.P (liftSigma ((List.ofFn (e.symm (x, y))).drop k.1))‖ =
        ‖F.Q (liftSigma (List.ofFn x))‖ * ‖F.P (liftSigma (List.ofFn y))‖ := by
      intro x y
      rw [ofFn_splitFinFunCut_take hk_le x y, ofFn_splitFinFunCut_drop hk_le x y]
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hS0] at havg
  have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
  have hlhs : (2 : ℝ)⁻¹ ^ n * ((2 ^ n : ℕ) : ℝ) = 1 := by
    push_cast
    rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  have hpow_split : ∀ k : ℕ, k ≤ n → (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ (n - k) := by
    intro k hk
    rw [← pow_add, show k + (n - k) = n by omega]
  have hrhs :
      (2 : ℝ)⁻¹ ^ n *
        ∑ k : Fin (n + 1),
          (∑ x : Fin k.1 → Bool, ‖F.Q (liftSigma (List.ofFn x))‖) *
          (∑ y : Fin (n - k.1) → Bool, ‖F.P (liftSigma (List.ofFn y))‖) =
      ∑ k ∈ Finset.range (n + 1), meanQ4 F k * meanP4 F (n - k) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => meanQ4 F k * meanP4 F (n - k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow_split k.1 (Nat.lt_succ_iff.mp k.isLt)]
    simp only [meanQ4, meanP4]
    ring
  rw [hlhs, hrhs] at hmul
  exact hmul

theorem horizon_product_bound_4
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (hC : IsCode (taggedSourceCode I J))
    (N : ℕ)
    (hI_tests : ∀ S : Finset (List Bool), IsLeftTest isRedBool S →
      (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ i ∈ S, liftSigma i ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (hJ_tests : ∀ T : Finset (List Bool), IsRightTest isRedBool T →
      (∀ v ∈ T, v.length ≤ N + 1) →
      ∀ j ∈ T, List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma j ∈ J)
    (F : BoundedThinComplexFactors A4 (taggedSourceCode I J)) :
    let s := [.sep] ++ F.Q_omitted ++ [.sep]
    let t := [.sep] ++ F.P_omitted ++ [.sep]
    let D_Q := 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound
    let D_P := 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound
    ((N + 1 : ℕ) : ℝ) ≤ (‖F.Q []‖ + 16 * D_Q) * (‖F.P []‖ + 16 * D_P) := by
  intro s t D_Q D_P
  have hI_unm : I ⊆ UnmarkedWords Bool := hI_sub.trans (taggedI_subset_unmarked _ _)
  have hJ_unm : J ⊆ UnmarkedWords Bool := hJ_sub.trans (taggedJ_subset_unmarked _ _)
  have hsplit := wordMonoid_split_at_sep hI_unm hJ_unm hI0 hJ0
  have hQ_fac : IsFactor F.Q_omitted ([.sep] ++ F.Q_omitted) :=
    isFactor_append_right [.sep] F.Q_omitted
  have hP_fac : IsFactor F.P_omitted (F.P_omitted ++ [.sep]) :=
    isFactor_append_left F.P_omitted [.sep]
  obtain ⟨_, _, _, _, _, _, _, hcutQ, hcutP⟩ :=
    forced_boundary_const_and_cut_bounds hC F hQ_fac hP_fac hsplit
  have hs_len : (([TaggedLetter.sep] ++ F.Q_omitted) ++ [TaggedLetter.sep]).length = s.length := by
    simp [s, List.append_assoc]
  have ht_len : ([TaggedLetter.sep] ++ (F.P_omitted ++ [TaggedLetter.sep])).length = t.length := by
    simp [t, List.append_assoc]
  have hDQ : 0 ≤ D_Q := by
    dsimp [D_Q]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) F.Q_bound_nonneg
  have hDP : 0 ≤ D_P := by
    dsimp [D_P]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) F.P_bound_nonneg
  have hcutQ' : ∀ x : List A4,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) *
          (wsChar (WordMonoid (taggedSourceCode I J)) : WordSeries A4 ℂ) (x.drop i ++ s)‖ ≤ D_Q := by
    intro x
    simpa [s, List.append_assoc, hs_len, D_Q] using hcutQ x
  have hcutP' : ∀ y : List A4,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (taggedSourceCode I J)) : WordSeries A4 ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P := by
    intro y
    simpa [t, List.append_assoc, ht_len, D_P] using hcutP y
  have hleft := left_test_sum_bound_4 hI_sub hJ_sub hI0 hJ0 hI_tests F
    ⟨F.Q_omitted, rfl⟩ D_Q hDQ hcutQ'
  have hright := right_test_sum_bound_4 hI_sub hJ_sub hI0 hJ0 hJ_tests F
    ⟨F.P_omitted, rfl⟩ D_P hDP hcutP'
  have hslice : ∀ n ∈ Finset.range (N + 1),
      (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), meanQ4 F k * meanP4 F (n - k) :=
    fun n _ => slice_mean_inequality_4 hC F n
  have htri : ∀ n ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.range (n + 1), meanQ4 F k * meanP4 F (n - k)) =
      ∑ k ∈ Finset.range (N + 1),
        if k ≤ n then meanQ4 F k * meanP4 F (n - k) else 0 := by
    intro n hn
    have hn_lt : n < N + 1 := Finset.mem_range.mp hn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have hk_term : ∀ k ∈ Finset.range (N + 1),
      (∑ n ∈ Finset.range (N + 1),
        if k ≤ n then meanQ4 F k * meanP4 F (n - k) else 0) ≤
      meanQ4 F k * ∑ m ∈ Finset.range (N + 1), meanP4 F m := by
    intro k _
    have hsub :
        (∑ n ∈ (Finset.range (N + 1)).filter (fun n => k ≤ n), meanP4 F (n - k)) ≤
        ∑ m ∈ Finset.range (N + 1), meanP4 F m := by
      have himg : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => k ≤ n), meanP4 F (n - k)) =
          ∑ m ∈ ((Finset.range (N + 1)).filter (fun n => k ≤ n)).image (fun n => n - k),
            meanP4 F m := by
        symm
        refine Finset.sum_image ?_
        intro n₁ hn₁ n₂ hn₂ hsub_eq
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have hk1 : k ≤ n₁ := hn₁.2
        have hk2 : k ≤ n₂ := hn₂.2
        have heq : n₁ - k = n₂ - k := hsub_eq
        omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => meanP4_nonneg F m
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      omega
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsub (meanQ4_nonneg F k)
  calc ((N + 1 : ℕ) : ℝ) = ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (n + 1), meanQ4 F k * meanP4 F (n - k) :=
        Finset.sum_le_sum fun n hn => hslice n hn
    _ = ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (N + 1),
            if k ≤ n then meanQ4 F k * meanP4 F (n - k) else 0 :=
        Finset.sum_congr rfl fun n hn => htri n hn
    _ = ∑ k ∈ Finset.range (N + 1),
          ∑ n ∈ Finset.range (N + 1),
            if k ≤ n then meanQ4 F k * meanP4 F (n - k) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          meanQ4 F k * ∑ m ∈ Finset.range (N + 1), meanP4 F m :=
        Finset.sum_le_sum fun k hk => hk_term k hk
    _ = (∑ k ∈ Finset.range (N + 1), meanQ4 F k) *
          (∑ m ∈ Finset.range (N + 1), meanP4 F m) := (Finset.sum_mul _ _ _).symm
    _ ≤ (‖F.Q []‖ + 16 * D_Q) * (‖F.P []‖ + 16 * D_P) :=
        mul_le_mul hleft hright (Finset.sum_nonneg fun m _ => meanP4_nonneg F m)
          (add_nonneg (norm_nonneg _) (by linarith))

end AveragingAndSlice

section MainTheorems

/-- **Theorem 1 (4-letter mathematical counterexample, §3.2–3.3)**:
`fourLetterCode` is an infinite, nonregular, thin (nondense), maximal code over `A4`
for which `C - 1 = P * (A - 1) * Q` has NO solution by bounded complex formal series
with both supports thin. -/
theorem theorem_1_fourLetter_math :
    fourLetterCode.Infinite ∧
    ¬ Language.IsRegular fourLetterCode ∧
    IsThin fourLetterCode ∧
    IsMaximalCode fourLetterCode ∧
    ¬ ∃ P Q : WordSeries A4 ℂ,
      IsBoundedComplex P ∧ IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
      wsSub (wsChar fourLetterCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha A4) wsOne)) Q := by
  refine ⟨fourLetterCode_infinite, fourLetterCode_not_isRegular,
    fourLetterCode_isThin, fourLetterCode_isMaximalCode, ?_⟩
  intro hex
  obtain ⟨F⟩ := BoundedThinComplexFactors.of_exists hex
  let s : List A4 := [.sep] ++ F.Q_omitted ++ [.sep]
  let t : List A4 := [.sep] ++ F.P_omitted ++ [.sep]
  let D_Q : ℝ := 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound
  let D_P : ℝ := 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound
  have hbound : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) ≤ (‖F.Q []‖ + 16 * D_Q) * (‖F.P []‖ + 16 * D_P) :=
    fun N => horizon_product_bound_4 Set.Subset.rfl Set.Subset.rfl
      (Or.inl rfl) (Or.inl rfl) fourLetterCode_isCode N
      (fun S hS _ i hi => Or.inr ⟨S, i, hS, hi, rfl⟩)
      (fun T hT _ j hj => Or.inr ⟨T, j, hT, hj, rfl⟩)
      F
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖F.Q []‖ + 16 * D_Q) * (‖F.P []‖ + 16 * D_P))
  have hle := hbound N
  have hN1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  linarith

/-- Rational impossibility for `fourLetterCode` (`§1` remark). -/
theorem fourLetter_no_rat_factors :
    ¬ ∃ P Q : WordSeries A4 ℚ,
      IsBoundedRat P ∧ IsBoundedRat Q ∧
      IsThin (wsSupport P) ∧ IsThin (wsSupport Q) ∧
      wsSub (wsChar fourLetterCode) wsOne = wsMul (wsMul P (wsSub (wsAlpha A4) wsOne)) Q :=
  no_rat_factors_of_no_complex_factors theorem_1_fourLetter_math.2.2.2.2

/-- **Quantitative truncation tradeoff (`§3.3` / `§4`)**:
For every `N : ℕ`, `truncFourLetterCode N` is a regular maximal code over `A4`, and any
unnormalized bounded thin complex factorization `F` satisfies
`(L_P + 1)(L_Q + 1) ‖P‖_∞ ‖Q‖_∞ ≥ c (N + 1)` with `c = (97 * 97)⁻¹`. -/
theorem fourLetter_truncation_tradeoff :
    (∀ N : ℕ, IsMaximalCode (truncFourLetterCode N) ∧
      Language.IsRegular (truncFourLetterCode N)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (F : BoundedThinComplexFactors A4 (truncFourLetterCode N)),
      c * ((N + 1 : ℕ) : ℝ) ≤
        ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
          F.P_bound * F.Q_bound := by
  refine ⟨fun N => ⟨truncFourLetterCode_isMaximalCode N, truncFourLetterCode_isRegular N⟩,
    (97 * 97 : ℝ)⁻¹, by positivity, fun N F => ?_⟩
  let s : List A4 := [.sep] ++ F.Q_omitted ++ [.sep]
  let t : List A4 := [.sep] ++ F.P_omitted ++ [.sep]
  let D_Q : ℝ := 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound
  let D_P : ℝ := 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound
  have hprod : ((N + 1 : ℕ) : ℝ) ≤ (‖F.Q []‖ + 16 * D_Q) * (‖F.P []‖ + 16 * D_P) :=
    horizon_product_bound_4
      (taggedITrunc_subset_taggedI isRedBool shortlexPosEncode N)
      (taggedJTrunc_subset_taggedJ isRedBool shortlexPosEncode N)
      (Or.inl rfl) (Or.inl rfl) (truncFourLetterCode_isCode N) N
      (fun S hS hlen i hi => Or.inr ⟨S, i, hS, hlen, hi, rfl⟩)
      (fun T hT hlen j hj => Or.inr ⟨T, j, hT, hlen, hj, rfl⟩)
      F
  have hLQ_ge1 : (1 : ℝ) ≤ ((F.Q_omitted.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  have hLP_ge1 : (1 : ℝ) ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  have hQ0_le : ‖F.Q []‖ ≤ ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound := by
    calc ‖F.Q []‖ ≤ F.Q_bound := F.Q_le []
      _ = 1 * F.Q_bound := (one_mul _).symm
      _ ≤ ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound :=
        mul_le_mul_of_nonneg_right hLQ_ge1 F.Q_bound_nonneg
  have hP0_le : ‖F.P []‖ ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound := by
    calc ‖F.P []‖ ≤ F.P_bound := F.P_le []
      _ = 1 * F.P_bound := (one_mul _).symm
      _ ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound :=
        mul_le_mul_of_nonneg_right hLP_ge1 F.P_bound_nonneg
  have hs_len : s.length + 1 ≤ 3 * (F.Q_omitted.length + 1) := by
    dsimp [s]
    simp only [List.length_append, List.length_singleton]
    omega
  have ht_len : t.length + 1 ≤ 3 * (F.P_omitted.length + 1) := by
    dsimp [t]
    simp only [List.length_append, List.length_singleton]
    omega
  have hs_le : ((s.length + 1 : ℕ) : ℝ) ≤ 3 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast hs_len
  have ht_le : ((t.length + 1 : ℕ) : ℝ) ≤ 3 * ((F.P_omitted.length + 1 : ℕ) : ℝ) := by
    exact_mod_cast ht_len
  have hDQ_le : D_Q ≤ 6 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound) := by
    dsimp [D_Q]
    calc 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound
        ≤ 2 * (3 * ((F.Q_omitted.length + 1 : ℕ) : ℝ)) * F.Q_bound := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_le (by norm_num)) F.Q_bound_nonneg
      _ = 6 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound) := by ring
  have hDP_le : D_P ≤ 6 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound) := by
    dsimp [D_P]
    calc 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound
        ≤ 2 * (3 * ((F.P_omitted.length + 1 : ℕ) : ℝ)) * F.P_bound := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_le (by norm_num)) F.P_bound_nonneg
      _ = 6 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound) := by ring
  have hleft_scale : ‖F.Q []‖ + 16 * D_Q ≤
      97 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound) := by linarith
  have hright_scale : ‖F.P []‖ + 16 * D_P ≤
      97 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound) := by linarith
  have hDQ_nonneg : 0 ≤ D_Q := by
    dsimp [D_Q]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) F.Q_bound_nonneg
  have hDP_nonneg : 0 ≤ D_P := by
    dsimp [D_P]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) F.P_bound_nonneg
  have hcombined :
      ((N + 1 : ℕ) : ℝ) ≤
        (97 * 97 : ℝ) *
          (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
            F.P_bound * F.Q_bound) := by
    calc ((N + 1 : ℕ) : ℝ)
        ≤ (‖F.Q []‖ + 16 * D_Q) * (‖F.P []‖ + 16 * D_P) := hprod
      _ ≤ (97 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound)) *
            (97 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound)) :=
          mul_le_mul hleft_scale hright_scale
            (add_nonneg (norm_nonneg _) (by linarith))
            (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) F.Q_bound_nonneg))
      _ = (97 * 97 : ℝ) *
            (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
              F.P_bound * F.Q_bound) := by ring
  have hmul_inv := mul_le_mul_of_nonneg_left hcombined
    (by positivity : (0 : ℝ) ≤ (97 * 97 : ℝ)⁻¹)
  calc (97 * 97 : ℝ)⁻¹ * ((N + 1 : ℕ) : ℝ)
      ≤ (97 * 97 : ℝ)⁻¹ *
          ((97 * 97 : ℝ) *
            (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
              F.P_bound * F.Q_bound)) := hmul_inv
    _ = ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
          F.P_bound * F.Q_bound := by
        rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

end MainTheorems

end BoundedCodeFactors
