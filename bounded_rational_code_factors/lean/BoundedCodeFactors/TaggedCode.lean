import BoundedCodeFactors.WeightedMass
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Generic Tagged Code Construction (§2)

This module formalizes §2 of the combined report (*The tagged code*) over an arbitrary
test alphabet `Σ`:
- `TaggedLetter Σ`: `test x` (`x : Σ`), separator `sep` (`a`), and single tag letter `tag` (`c`).
- `UnmarkedWords Σ`: words over `B = TaggedLetter Σ \ {sep}`.
- `liftSigma`: embedding `List Σ → List (TaggedLetter Σ)` with `liftSigma_injective`.
- `IsLeftTest red S` and `IsRightTest red T` for nonempty finite subsets `S, T ⊆ Σ⁺`.
- `cliqueIndexPos index S = 1 + ∑ u ∈ S, 2 ^ index u` and `cliqueIndexPos_injOn`.
- `taggedI`, `taggedJ`, `taggedITrunc`, `taggedJTrunc`, `interiorGap`, `taggedSourceCode`,
  `taggedCode`, and `truncTaggedCode`.
- Uniqueness of `JI`-splits (`test_product_unambiguous`, `taggedJI_unambiguous`),
  code property (`taggedSourceCode_isCode`, `taggedCode_isCode`), thinness (`taggedSourceCode_no_aa`,
  `taggedCode_isThin`), sandwiched monoid membership (`taggedSourceCode_sandwiched_mem_wordMonoid`),
  weighted mass `= 1` for arbitrary strictly positive letter distributions
  (`taggedCode_weightedLangMass_eq_one`), maximality (`taggedCode_isMaximalCode`),
  infiniteness (`taggedCode_infinite`), nonregularity (`taggedCode_not_isRegular`),
  and regular maximal truncated codes (`truncTaggedCode_*`).
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis Computability
open scoped ENNReal

section AlphabetAndEmbedding

/-- Three-part alphabet `A = α ⊔ {sep, tag}`: test letters `.test x` (`x : α`),
separator `.sep` (`a`), and tag letter `.tag` (`c`). -/
inductive TaggedLetter (α : Type*) : Type _
  | test (x : α)
  | sep
  | tag
  deriving DecidableEq, Repr

instance instInhabitedTaggedLetter (α : Type*) : Inhabited (TaggedLetter α) := ⟨.sep⟩

instance instFintypeTaggedLetter (α : Type*) [Fintype α] : Fintype (TaggedLetter α) :=
  Fintype.ofEquiv (α ⊕ Bool)
    { toFun := Sum.elim TaggedLetter.test (fun b => if b then .sep else .tag)
      invFun := fun
        | .test x => .inl x
        | .sep => .inr true
        | .tag => .inr false
      left_inv := by rintro (x | b); rfl; cases b <;> rfl
      right_inv := by intro x; cases x <;> rfl }

/-- Predicate selecting unmarked letters (`B = A \ {sep}`). -/
def isUnmarkedLetter {α : Type*} : TaggedLetter α → Bool
  | .sep => false
  | _ => true

/-- `UnmarkedWords α`: words in `B*` (containing no `.sep`). -/
def UnmarkedWords (α : Type*) : Set (List (TaggedLetter α)) :=
  {w | ∀ x ∈ w, isUnmarkedLetter x = true}

theorem mem_unmarkedWords_iff_sep_not_mem {α : Type*} {w : List (TaggedLetter α)} :
    w ∈ UnmarkedWords α ↔ TaggedLetter.sep ∉ w := by
  constructor
  · intro hw hsep
    have := hw .sep hsep
    simp [isUnmarkedLetter] at this
  · intro hsep x hx
    cases x with
    | test _ => rfl
    | sep => exact absurd hx hsep
    | tag => rfl

theorem unmarkedWords_append {α : Type*} {u v : List (TaggedLetter α)}
    (hu : u ∈ UnmarkedWords α) (hv : v ∈ UnmarkedWords α) :
    u ++ v ∈ UnmarkedWords α := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hu x hx
  · exact hv x hx

/-- Embed a test word `w : List α` into `List (TaggedLetter α)`. -/
def liftSigma {α : Type*} (w : List α) : List (TaggedLetter α) :=
  w.map TaggedLetter.test

@[simp]
theorem liftSigma_nil {α : Type*} : liftSigma ([] : List α) = [] := rfl

@[simp]
theorem liftSigma_append {α : Type*} (u v : List α) :
    liftSigma (u ++ v) = liftSigma u ++ liftSigma v :=
  List.map_append

theorem liftSigma_injective {α : Type*} : Function.Injective (liftSigma (α := α)) := by
  intro u v h
  exact List.map_injective_iff.mpr (fun _ _ hxy => TaggedLetter.test.inj hxy) h

theorem liftSigma_tag_not_mem {α : Type*} (w : List α) :
    TaggedLetter.tag ∉ liftSigma w := by
  intro h
  rcases List.mem_map.mp h with ⟨_, _, hx⟩
  cases hx

theorem liftSigma_sep_not_mem {α : Type*} (w : List α) :
    TaggedLetter.sep ∉ liftSigma w := by
  intro h
  rcases List.mem_map.mp h with ⟨_, _, hx⟩
  cases hx

theorem liftSigma_mem_unmarkedWords {α : Type*} (w : List α) :
    liftSigma w ∈ UnmarkedWords α :=
  (mem_unmarkedWords_iff_sep_not_mem).mpr (liftSigma_sep_not_mem w)

end AlphabetAndEmbedding

section TestsAndTaggedCode

/-- Left test set: finite nonempty `S ⊆ α⁺` in which `i, v ++ i ∈ S` (`v ≠ []`) requires `red v = true`. -/
def IsLeftTest {α : Type*} (red : List α → Bool) (S : Finset (List α)) : Prop :=
  S.Nonempty ∧ (∀ i ∈ S, i ≠ []) ∧
    ∀ i ∈ S, ∀ v : List α, v ≠ [] → v ++ i ∈ S → red v = true

/-- Right test set: finite nonempty `T ⊆ α⁺` in which `j, j ++ v ∈ T` (`v ≠ []`) requires `red v = false`. -/
def IsRightTest {α : Type*} (red : List α → Bool) (T : Finset (List α)) : Prop :=
  T.Nonempty ∧ (∀ j ∈ T, j ≠ []) ∧
    ∀ j ∈ T, ∀ v : List α, v ≠ [] → j ++ v ∈ T → red v = false

/-- Positive binary-mask index `m(S) = 1 + ∑_{u ∈ S} 2^{index(u)}`. -/
def cliqueIndexPos {α : Type*} (index : List α → ℕ) (S : Finset (List α)) : ℕ :=
  1 + ∑ u ∈ S, 2 ^ index u

theorem cliqueIndexPos_pos {α : Type*} (index : List α → ℕ) (S : Finset (List α)) :
    0 < cliqueIndexPos index S := by
  unfold cliqueIndexPos
  omega

theorem cliqueIndexPos_injOn {α : Type*} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []}) :
    ∀ S₁ S₂ : Finset (List α),
      (∀ u ∈ S₁, u ≠ []) → (∀ u ∈ S₂, u ≠ []) →
      cliqueIndexPos index S₁ = cliqueIndexPos index S₂ → S₁ = S₂ := by
  intro S₁ S₂ hS₁ hS₂ h
  have hsum : ∑ u ∈ S₁, 2 ^ index u = ∑ u ∈ S₂, 2 ^ index u := by
    unfold cliqueIndexPos at h
    omega
  have himg : S₁.image index = S₂.image index → S₁ = S₂ := by
    intro him
    ext x
    constructor
    · intro hx
      have hmem : index x ∈ S₂.image index := him ▸ Finset.mem_image_of_mem index hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have hxy : y = x := hidx (hS₂ y hy) (hS₁ x hx) hyx
      exact hxy ▸ hy
    · intro hx
      have hmem : index x ∈ S₁.image index := him.symm ▸ Finset.mem_image_of_mem index hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have hxy : y = x := hidx (hS₁ y hy) (hS₂ x hx) hyx
      exact hxy ▸ hy
  apply himg
  let A₁ : Finset ℕ := S₁.image index
  let A₂ : Finset ℕ := S₂.image index
  have hA : ∑ k ∈ A₁, 2 ^ k = ∑ k ∈ A₂, 2 ^ k := by
    have h1 : ∑ k ∈ A₁, 2 ^ k = ∑ u ∈ S₁, 2 ^ index u :=
      Finset.sum_image (fun x hx y hy hxy => hidx (hS₁ x hx) (hS₁ y hy) hxy)
    have h2 : ∑ k ∈ A₂, 2 ^ k = ∑ u ∈ S₂, 2 ^ index u :=
      Finset.sum_image (fun x hx y hy hxy => hidx (hS₂ x hx) (hS₂ y hy) hxy)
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

/-- Left tagged set `I = {[]} ∪ {liftSigma i ++ .tag^{m(S)} | i ∈ S, IsLeftTest red S}`. -/
def taggedI {α : Type*} (red : List α → Bool) (index : List α → ℕ) :
    Set (List (TaggedLetter α)) :=
  {[]} ∪ {w | ∃ (S : Finset (List α)) (i : List α),
    IsLeftTest red S ∧ i ∈ S ∧
      w = liftSigma i ++ List.replicate (cliqueIndexPos index S) .tag}

/-- Right tagged set `J = {[]} ∪ {.tag^{m(T)} ++ liftSigma j | j ∈ T, IsRightTest red T}`. -/
def taggedJ {α : Type*} (red : List α → Bool) (index : List α → ℕ) :
    Set (List (TaggedLetter α)) :=
  {[]} ∪ {w | ∃ (T : Finset (List α)) (j : List α),
    IsRightTest red T ∧ j ∈ T ∧
      w = List.replicate (cliqueIndexPos index T) .tag ++ liftSigma j}

/-- Truncated left tagged set `I_N`: left tests `S` whose elements all have length `≤ N + 1`. -/
def taggedITrunc {α : Type*} (red : List α → Bool) (index : List α → ℕ) (N : ℕ) :
    Set (List (TaggedLetter α)) :=
  {[]} ∪ {w | ∃ (S : Finset (List α)) (i : List α),
    IsLeftTest red S ∧ (∀ u ∈ S, u.length ≤ N + 1) ∧ i ∈ S ∧
      w = liftSigma i ++ List.replicate (cliqueIndexPos index S) .tag}

/-- Truncated right tagged set `J_N`: right tests `T` whose elements all have length `≤ N + 1`. -/
def taggedJTrunc {α : Type*} (red : List α → Bool) (index : List α → ℕ) (N : ℕ) :
    Set (List (TaggedLetter α)) :=
  {[]} ∪ {w | ∃ (T : Finset (List α)) (j : List α),
    IsRightTest red T ∧ (∀ v ∈ T, v.length ≤ N + 1) ∧ j ∈ T ∧
      w = List.replicate (cliqueIndexPos index T) .tag ++ liftSigma j}

/-- Interior gap language `B* \ JI`. -/
def interiorGap {α : Type*} (I J : Set (List (TaggedLetter α))) :
    Set (List (TaggedLetter α)) :=
  UnmarkedWords α \ langMul J I

/-- Generic tagged source code `C = I a ((B* \ JI) a)* J`. -/
def taggedSourceCode {α : Type*} (I J : Set (List (TaggedLetter α))) :
    Set (List (TaggedLetter α)) :=
  langMul I (langMul {[TaggedLetter.sep]}
    (langMul (WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]})) J))

/-- Full tagged code over `TaggedLetter α`. -/
def taggedCode {α : Type*} (red : List α → Bool) (index : List α → ℕ) :
    Set (List (TaggedLetter α)) :=
  taggedSourceCode (taggedI red index) (taggedJ red index)

/-- Finite-horizon truncated tagged code `C_N` (`I_N, J_N`). -/
def truncTaggedCode {α : Type*} (red : List α → Bool) (index : List α → ℕ) (N : ℕ) :
    Set (List (TaggedLetter α)) :=
  taggedSourceCode (taggedITrunc red index N) (taggedJTrunc red index N)

end TestsAndTaggedCode

section CodeProperties

theorem taggedI_subset_unmarked {α : Type*} (red : List α → Bool) (index : List α → ℕ) :
    taggedI red index ⊆ UnmarkedWords α := by
  rintro w (rfl | ⟨S, i, _, _, rfl⟩)
  · intro x hx; simp at hx
  · refine unmarkedWords_append (liftSigma_mem_unmarkedWords i) ?_
    intro x hx
    rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
    rfl

theorem taggedJ_subset_unmarked {α : Type*} (red : List α → Bool) (index : List α → ℕ) :
    taggedJ red index ⊆ UnmarkedWords α := by
  rintro w (rfl | ⟨T, j, _, _, rfl⟩)
  · intro x hx; simp at hx
  · refine unmarkedWords_append ?_ (liftSigma_mem_unmarkedWords j)
    intro x hx
    rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
    rfl

theorem taggedITrunc_subset_taggedI {α : Type*} (red : List α → Bool) (index : List α → ℕ)
    (N : ℕ) :
    taggedITrunc red index N ⊆ taggedI red index := by
  rintro w (rfl | ⟨S, i, hS, _, hi, rfl⟩)
  · left; rfl
  · right; exact ⟨S, i, hS, hi, rfl⟩

theorem taggedJTrunc_subset_taggedJ {α : Type*} (red : List α → Bool) (index : List α → ℕ)
    (N : ℕ) :
    taggedJTrunc red index N ⊆ taggedJ red index := by
  rintro w (rfl | ⟨T, j, hT, _, hj, rfl⟩)
  · left; rfl
  · right; exact ⟨T, j, hT, hj, rfl⟩

/-- Unambiguity of `T × S → α⁺` under left/right test conditions. -/
theorem test_product_unambiguous {α : Type*} {red : List α → Bool}
    {S T : Finset (List α)} (hS : IsLeftTest red S) (hT : IsRightTest red T)
    {i i' j j' : List α} (hi : i ∈ S) (hi' : i' ∈ S) (hj : j ∈ T) (hj' : j' ∈ T)
    (heq : j ++ i = j' ++ i') :
    j = j' ∧ i = i' := by
  rcases lt_trichotomy j.length j'.length with hlt | hlen | hgt
  · exfalso
    let v := j'.drop j.length
    have hjv : j ++ v = j' := by
      have htake : j = j'.take j.length := by
        have := congrArg (List.take j.length) heq
        simpa [List.take_left, List.take_append_of_le_length hlt.le] using this
      conv_rhs => rw [← List.take_append_drop j.length j', ← htake]
    have hvne : v ≠ [] := by
      intro hv0
      have hlen_eq : j.length = j'.length := by
        have := congrArg List.length hjv
        simp [hv0] at this
        exact this
      omega
    have hvi' : v ++ i' = i := by
      have h1 : j ++ i = j ++ (v ++ i') := by
        calc j ++ i = j' ++ i' := heq
          _ = (j ++ v) ++ i' := by rw [hjv]
          _ = j ++ (v ++ i') := List.append_assoc _ _ _
      exact (List.append_cancel_left h1).symm
    have hblue : red v = false := hT.2.2 j hj v hvne (by rwa [hjv])
    have hred : red v = true := hS.2.2 i' hi' v hvne (by rwa [hvi'])
    simp_all
  · exact List.append_inj heq hlen
  · exfalso
    let v := j.drop j'.length
    have hjv : j' ++ v = j := by
      have htake : j' = j.take j'.length := by
        have := congrArg (List.take j'.length) heq.symm
        simpa [List.take_left, List.take_append_of_le_length hgt.le] using this
      conv_rhs => rw [← List.take_append_drop j'.length j, ← htake]
    have hvne : v ≠ [] := by
      intro hv0
      have hlen_eq : j'.length = j.length := by
        have := congrArg List.length hjv
        simp [hv0] at this
        exact this
      omega
    have hvi : v ++ i = i' := by
      have h1 : j' ++ i' = j' ++ (v ++ i) := by
        calc j' ++ i' = j ++ i := heq.symm
          _ = (j' ++ v) ++ i := by rw [hjv]
          _ = j' ++ (v ++ i) := List.append_assoc _ _ _
      exact (List.append_cancel_left h1).symm
    have hblue : red v = false := hT.2.2 j' hj' v hvne (by rwa [hjv])
    have hred : red v = true := hS.2.2 i hi v hvne (by rwa [hvi])
    simp_all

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
  | cons x xs => simp [liftSigma]

private lemma liftSigma_reverse_head_ne_tag {α : Type*} {w : List α} (hw : w ≠ [])
    (pre : List (TaggedLetter α)) :
    ((liftSigma w).reverse ++ pre).head? ≠ some .tag := by
  obtain ⟨u, x, rfl⟩ := List.eq_nil_or_concat w |>.resolve_left hw
  simp [liftSigma]

private lemma head?_replicate_tag_append {α : Type*} (m : ℕ) (hm : 0 < m)
    (suf : List (TaggedLetter α)) :
    (List.replicate m TaggedLetter.tag ++ suf).head? = some TaggedLetter.tag := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [List.replicate_succ]
  rfl

private lemma head?_liftSigma_append {α : Type*} {w : List α} (hw : w ≠ [])
    (suf : List (TaggedLetter α)) :
    ∃ a : α, (liftSigma w ++ suf).head? = some (TaggedLetter.test a) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a _ => exact ⟨a, rfl⟩

private lemma head?_reverse_liftSigma_pre {α : Type*} (pre : List (TaggedLetter α))
    {w : List α} (hw : w ≠ []) :
    ∃ a : α, (pre ++ liftSigma w).reverse.head? = some (TaggedLetter.test a) := by
  obtain ⟨u, a, rfl⟩ := List.eq_nil_or_concat w |>.resolve_left hw
  refine ⟨a, ?_⟩
  simp [liftSigma]

private lemma head?_reverse_append_replicate_tag {α : Type*} (pre : List (TaggedLetter α))
    (m : ℕ) (hm : 0 < m) :
    (pre ++ List.replicate m TaggedLetter.tag).reverse.head? = some TaggedLetter.tag := by
  rw [List.reverse_append, List.reverse_replicate]
  exact head?_replicate_tag_append m hm pre.reverse

/-- Uniqueness of the `JI` split when `index` is injective on `α⁺`. -/
theorem taggedJI_unambiguous {α : Type*} {red : List α → Bool} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []}) :
    ∀ u₁ ∈ taggedJ red index, ∀ v₁ ∈ taggedI red index,
    ∀ u₂ ∈ taggedJ red index, ∀ v₂ ∈ taggedI red index,
      u₁ ++ v₁ = u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq
  rcases hu₁ with rfl | ⟨T₁, j₁, hT₁, hj₁, rfl⟩
  · rcases hv₁ with rfl | ⟨S₁, i₁, hS₁, hi₁, rfl⟩
    · simp only [List.nil_append] at heq
      rcases List.append_eq_nil_iff.mp heq.symm with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases hu₂ with rfl | ⟨T₂, j₂, hT₂, hj₂, rfl⟩
      · rcases hv₂ with rfl | ⟨S₂, i₂, hS₂, hi₂, rfl⟩
        · exfalso
          have hlen := congrArg List.length heq
          simp [cliqueIndexPos] at hlen
        · have hrev : List.replicate (cliqueIndexPos index S₁) .tag ++ (liftSigma i₁).reverse =
              List.replicate (cliqueIndexPos index S₂) .tag ++ (liftSigma i₂).reverse := by
            have := congrArg List.reverse heq
            simpa using this
          obtain ⟨hm, hrev_eq⟩ := replicate_tag_append_eq
            (by simpa using liftSigma_reverse_head_ne_tag (hS₁.2.1 i₁ hi₁) [])
            (by simpa using liftSigma_reverse_head_ne_tag (hS₂.2.1 i₂ hi₂) [])
            hrev
          have hS : S₁ = S₂ := cliqueIndexPos_injOn hidx S₁ S₂ hS₁.2.1 hS₂.2.1 hm
          have hi : i₁ = i₂ := liftSigma_injective (List.reverse_injective hrev_eq)
          subst hS; subst hi
          exact ⟨rfl, rfl⟩
      · exfalso
        obtain ⟨a₁, ha₁⟩ := head?_liftSigma_append (hS₁.2.1 i₁ hi₁)
          (List.replicate (cliqueIndexPos index S₁) TaggedLetter.tag)
        have hhead : (List.replicate (cliqueIndexPos index T₂) TaggedLetter.tag ++
            (liftSigma j₂ ++ v₂)).head? = some TaggedLetter.tag :=
          head?_replicate_tag_append _ (cliqueIndexPos_pos index T₂) _
        have h0 := congrArg List.head? heq
        simp only [List.nil_append, List.append_assoc] at h0
        rw [ha₁, hhead] at h0
        cases h0
  · rcases hv₁ with rfl | ⟨S₁, i₁, hS₁, hi₁, rfl⟩
    · rcases hu₂ with rfl | ⟨T₂, j₂, hT₂, hj₂, rfl⟩
      · rcases hv₂ with rfl | ⟨S₂, i₂, hS₂, hi₂, rfl⟩
        · exfalso
          have hlen := congrArg List.length heq
          simp [cliqueIndexPos] at hlen
        · exfalso
          have hhead : (List.replicate (cliqueIndexPos index T₁) TaggedLetter.tag ++
              liftSigma j₁).head? = some TaggedLetter.tag :=
            head?_replicate_tag_append _ (cliqueIndexPos_pos index T₁) _
          obtain ⟨a₂, ha₂⟩ := head?_liftSigma_append (hS₂.2.1 i₂ hi₂)
            (List.replicate (cliqueIndexPos index S₂) TaggedLetter.tag)
          have h0 := congrArg List.head? heq
          simp only [List.append_nil, List.nil_append] at h0
          rw [hhead, ha₂] at h0
          cases h0
      · rcases hv₂ with rfl | ⟨S₂, i₂, hS₂, hi₂, rfl⟩
        · obtain ⟨hm, hlift⟩ := replicate_tag_append_eq
            (by simpa using liftSigma_head_ne_tag (hT₁.2.1 j₁ hj₁) [])
            (by simpa using liftSigma_head_ne_tag (hT₂.2.1 j₂ hj₂) [])
            (by simpa using heq)
          have hT : T₁ = T₂ := cliqueIndexPos_injOn hidx T₁ T₂ hT₁.2.1 hT₂.2.1 hm
          have hj : j₁ = j₂ := liftSigma_injective hlift
          subst hT; subst hj
          exact ⟨rfl, rfl⟩
        · exfalso
          obtain ⟨a₁, ha₁⟩ := head?_reverse_liftSigma_pre
            (List.replicate (cliqueIndexPos index T₁) TaggedLetter.tag) (hT₁.2.1 j₁ hj₁)
          have hrev_rhs : ((List.replicate (cliqueIndexPos index T₂) TaggedLetter.tag ++ liftSigma j₂ ++
              liftSigma i₂) ++ List.replicate (cliqueIndexPos index S₂) TaggedLetter.tag).reverse.head? =
              some TaggedLetter.tag :=
            head?_reverse_append_replicate_tag _ _ (cliqueIndexPos_pos index S₂)
          have h0 := congrArg (fun l => l.reverse.head?) heq
          simp only [List.append_nil] at h0
          rw [ha₁] at h0
          have hrev_rhs' : (List.replicate (cliqueIndexPos index T₂) TaggedLetter.tag ++ liftSigma j₂ ++
              (liftSigma i₂ ++ List.replicate (cliqueIndexPos index S₂) TaggedLetter.tag)).reverse.head? =
              some TaggedLetter.tag := by
            simpa [List.append_assoc] using hrev_rhs
          rw [hrev_rhs'] at h0
          cases h0
    · rcases hu₂ with rfl | ⟨T₂, j₂, hT₂, hj₂, rfl⟩
      · rcases hv₂ with rfl | ⟨S₂, i₂, hS₂, hi₂, rfl⟩
        · exfalso
          have hlen := congrArg List.length heq
          simp [cliqueIndexPos] at hlen
        · exfalso
          have hhead : (List.replicate (cliqueIndexPos index T₁) TaggedLetter.tag ++
              (liftSigma j₁ ++ (liftSigma i₁ ++
                List.replicate (cliqueIndexPos index S₁) TaggedLetter.tag))).head? =
              some TaggedLetter.tag :=
            head?_replicate_tag_append _ (cliqueIndexPos_pos index T₁) _
          obtain ⟨a₂, ha₂⟩ := head?_liftSigma_append (hS₂.2.1 i₂ hi₂)
            (List.replicate (cliqueIndexPos index S₂) TaggedLetter.tag)
          have h0 := congrArg List.head? heq
          simp only [List.nil_append, List.append_assoc] at h0 hhead
          rw [hhead, ha₂] at h0
          cases h0
      · rcases hv₂ with rfl | ⟨S₂, i₂, hS₂, hi₂, rfl⟩
        · exfalso
          have hrev_lhs : ((List.replicate (cliqueIndexPos index T₁) TaggedLetter.tag ++ liftSigma j₁ ++
              liftSigma i₁) ++ List.replicate (cliqueIndexPos index S₁) TaggedLetter.tag).reverse.head? =
              some TaggedLetter.tag :=
            head?_reverse_append_replicate_tag _ _ (cliqueIndexPos_pos index S₁)
          obtain ⟨a₂, ha₂⟩ := head?_reverse_liftSigma_pre
            (List.replicate (cliqueIndexPos index T₂) TaggedLetter.tag) (hT₂.2.1 j₂ hj₂)
          have h0 := congrArg (fun l => l.reverse.head?) heq
          simp only [List.append_nil] at h0
          have hrev_lhs' : (List.replicate (cliqueIndexPos index T₁) TaggedLetter.tag ++ liftSigma j₁ ++
              (liftSigma i₁ ++ List.replicate (cliqueIndexPos index S₁) TaggedLetter.tag)).reverse.head? =
              some TaggedLetter.tag := by
            simpa [List.append_assoc] using hrev_lhs
          rw [hrev_lhs', ha₂] at h0
          cases h0
        · have hj₁_ne : j₁ ≠ [] := hT₁.2.1 j₁ hj₁
          have hj₂_ne : j₂ ≠ [] := hT₂.2.1 j₂ hj₂
          have hi₁_ne : i₁ ≠ [] := hS₁.2.1 i₁ hi₁
          have hi₂_ne : i₂ ≠ [] := hS₂.2.1 i₂ hi₂
          have heq' : List.replicate (cliqueIndexPos index T₁) .tag ++
                (liftSigma (j₁ ++ i₁) ++ List.replicate (cliqueIndexPos index S₁) .tag) =
              List.replicate (cliqueIndexPos index T₂) .tag ++
                (liftSigma (j₂ ++ i₂) ++ List.replicate (cliqueIndexPos index S₂) .tag) := by
            simpa [liftSigma_append, List.append_assoc] using heq
          obtain ⟨hmT, hmid_eq⟩ := replicate_tag_append_eq
            (liftSigma_head_ne_tag (by simp [hj₁_ne]) _)
            (liftSigma_head_ne_tag (by simp [hj₂_ne]) _)
            heq'
          have hrev : List.replicate (cliqueIndexPos index S₁) .tag ++ (liftSigma (j₁ ++ i₁)).reverse =
              List.replicate (cliqueIndexPos index S₂) .tag ++ (liftSigma (j₂ ++ i₂)).reverse := by
            have := congrArg List.reverse hmid_eq
            simpa using this
          obtain ⟨hmS, hji_rev⟩ := replicate_tag_append_eq
            (by simpa using liftSigma_reverse_head_ne_tag (w := j₁ ++ i₁) (by simp [hi₁_ne]) [])
            (by simpa using liftSigma_reverse_head_ne_tag (w := j₂ ++ i₂) (by simp [hi₂_ne]) [])
            hrev
          have hT : T₁ = T₂ := cliqueIndexPos_injOn hidx T₁ T₂ hT₁.2.1 hT₂.2.1 hmT
          have hS : S₁ = S₂ := cliqueIndexPos_injOn hidx S₁ S₂ hS₁.2.1 hS₂.2.1 hmS
          subst hT; subst hS
          have hji : j₁ ++ i₁ = j₂ ++ i₂ :=
            liftSigma_injective (List.reverse_injective hji_rev)
          obtain ⟨rfl, rfl⟩ := test_product_unambiguous hS₁ hT₁ hi₁ hi₂ hj₁ hj₂ hji
          exact ⟨rfl, rfl⟩

private theorem unmarked_append_sep_inj {α : Type*} {u₁ v₁ u₂ v₂ : List (TaggedLetter α)}
    (hu₁ : u₁ ∈ UnmarkedWords α) (hu₂ : u₂ ∈ UnmarkedWords α)
    (heq : u₁ ++ [TaggedLetter.sep] ++ v₁ = u₂ ++ [TaggedLetter.sep] ++ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hlen : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep : TaggedLetter.sep ∈ u₂ := by
        have hidx : (u₁ ++ ([TaggedLetter.sep] ++ v₁))[u₁.length]? =
            (u₂ ++ ([TaggedLetter.sep] ++ v₂))[u₁.length]? := by
          simpa [List.append_assoc] using congrArg (fun l => l[u₁.length]?) heq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_append_left hlt] at hidx
        change some TaggedLetter.sep = u₂[u₁.length]? at hidx
        exact List.mem_of_getElem? hidx.symm
      exact (mem_unmarkedWords_iff_sep_not_mem.mp hu₂) hsep
    · have hsep : TaggedLetter.sep ∈ u₁ := by
        have hidx : (u₁ ++ ([TaggedLetter.sep] ++ v₁))[u₂.length]? =
            (u₂ ++ ([TaggedLetter.sep] ++ v₂))[u₂.length]? := by
          simpa [List.append_assoc] using congrArg (fun l => l[u₂.length]?) heq
        rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _),
            Nat.sub_self] at hidx
        change u₁[u₂.length]? = some TaggedLetter.sep at hidx
        exact List.mem_of_getElem? hidx
      exact (mem_unmarkedWords_iff_sep_not_mem.mp hu₁) hsep
  have h1 := List.append_inj (by simpa [List.append_assoc] using heq) hlen
  exact ⟨h1.1, (List.cons.inj h1.2).2⟩

theorem taggedSourceCode_isCode {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hI : I ⊆ UnmarkedWords α) (hJ : J ⊆ UnmarkedWords α)
    (hJI : ∀ u₁ ∈ J, ∀ v₁ ∈ I, ∀ u₂ ∈ J, ∀ v₂ ∈ I,
      u₁ ++ v₁ = u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    IsCode (taggedSourceCode I J) := by
  refine ⟨?_, ?_⟩
  · rintro w ⟨i, _, _, ⟨_, rfl, _, ⟨m, _, j, _, rfl⟩, rfl⟩, rfl⟩ hnil
    have := congrArg (fun l => TaggedLetter.sep ∈ l) hnil
    simp at this
  · have hsplit_head : ∀ {x : List (TaggedLetter α)}, x ∈ taggedSourceCode I J →
        ∃ i m j, i ∈ I ∧ m ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) ∧
          j ∈ J ∧ x = i ++ [TaggedLetter.sep] ++ m ++ j := by
      rintro x ⟨i, hi, _, ⟨_, rfl, _, ⟨m, hm, j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, m, j, hi, hm, hj, by simp [List.append_assoc]⟩
    have hrem : ∀ (n : ℕ) (m₁ m₂ j₁ j₂ : List (TaggedLetter α))
        (xs₁ xs₂ : List (List (TaggedLetter α))),
        (m₁ ++ j₁ ++ xs₁.flatten).length ≤ n →
        m₁ ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) →
        m₂ ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) →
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
        have hm₁0 : m₁ = [] := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil1).1).1
        have hj₁0 : j₁ = [] := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil1).1).2
        have hxs₁0 : xs₁.flatten = [] := (List.append_eq_nil_iff.mp hnil1).2
        have hnil2 : m₂ ++ j₂ ++ xs₂.flatten = [] := by rw [← hflat, hnil1]
        have hm₂0 : m₂ = [] := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil2).1).1
        have hj₂0 : j₂ = [] := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil2).1).2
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
                have hsep : TaggedLetter.sep ∈ j₁ := by
                  have h1 : TaggedLetter.sep ∈ j₁ ++ [].flatten := by rw [hflat]; simp
                  simpa using h1
                exact (mem_unmarkedWords_iff_sep_not_mem.mp (hJ hj₁)) hsep
            | cons x₁ xs₁' =>
              cases xs₂ with
              | nil =>
                exfalso
                obtain ⟨i₁, m₁', j₁', _, _, _, rfl⟩ := hsplit_head (hxs₁ x₁ (by simp))
                have hsep : TaggedLetter.sep ∈ j₂ := by
                  have h1 : TaggedLetter.sep ∈ j₂ ++ [].flatten := by rw [← hflat]; simp
                  simpa using h1
                exact (mem_unmarkedWords_iff_sep_not_mem.mp (hJ hj₂)) hsep
              | cons x₂ xs₂' =>
                obtain ⟨i₁, m₁', j₁', hi₁, hm₁', hj₁', rfl⟩ := hsplit_head (hxs₁ x₁ (by simp))
                obtain ⟨i₂, m₂', j₂', hi₂, hm₂', hj₂', rfl⟩ := hsplit_head (hxs₂ x₂ (by simp))
                have heq_a : (j₁ ++ i₁) ++ [TaggedLetter.sep] ++ (m₁' ++ j₁' ++ xs₁'.flatten) =
                    (j₂ ++ i₂) ++ [TaggedLetter.sep] ++ (m₂' ++ j₂' ++ xs₂'.flatten) := by
                  simpa [List.append_assoc] using hflat
                obtain ⟨hji_eq, htail_eq⟩ := unmarked_append_sep_inj
                  (unmarkedWords_append (hJ hj₁) (hI hi₁))
                  (unmarkedWords_append (hJ hj₂) (hI hi₂)) heq_a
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
              have hsep : TaggedLetter.sep ∈ j₁ := by
                have h1 : TaggedLetter.sep ∈ j₁ ++ [].flatten := by rw [hflat]; simp
                simpa using h1
              exact (mem_unmarkedWords_iff_sep_not_mem.mp (hJ hj₁)) hsep
            | cons x₁ xs₁' =>
              obtain ⟨i₁, m₁', j₁', hi₁, _, _, rfl⟩ := hsplit_head (hxs₁ x₁ (by simp))
              have heq_a : (j₁ ++ i₁) ++ [TaggedLetter.sep] ++ (m₁' ++ j₁' ++ xs₁'.flatten) =
                  u₂ ++ [TaggedLetter.sep] ++ (gs₂'.flatten ++ j₂ ++ xs₂.flatten) := by
                simpa [List.append_assoc] using hflat
              obtain ⟨hji_eq, _⟩ := unmarked_append_sep_inj
                (unmarkedWords_append (hJ hj₁) (hI hi₁)) hu₂.1 heq_a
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
              have hsep : TaggedLetter.sep ∈ j₂ := by
                have h1 : TaggedLetter.sep ∈ j₂ ++ [].flatten := by rw [← hflat]; simp
                simpa using h1
              exact (mem_unmarkedWords_iff_sep_not_mem.mp (hJ hj₂)) hsep
            | cons x₂ xs₂' =>
              obtain ⟨i₂, m₂', j₂', hi₂, _, _, rfl⟩ := hsplit_head (hxs₂ x₂ (by simp))
              have heq_a : u₁ ++ [TaggedLetter.sep] ++ (gs₁'.flatten ++ j₁ ++ xs₁.flatten) =
                  (j₂ ++ i₂) ++ [TaggedLetter.sep] ++ (m₂' ++ j₂' ++ xs₂'.flatten) := by
                simpa [List.append_assoc] using hflat
              obtain ⟨hji_eq, _⟩ := unmarked_append_sep_inj
                hu₁.1 (unmarkedWords_append (hJ hj₂) (hI hi₂)) heq_a
              exact hu₁.2 ⟨j₂, hj₂, i₂, hi₂, hji_eq.symm⟩
          | cons g₂ gs₂' =>
            rcases hgs₂ g₂ (by simp) with ⟨u₂, hu₂, y₂, hy₂, rfl⟩
            rw [Set.mem_singleton_iff] at hy₂; subst hy₂
            have heq_a : u₁ ++ [TaggedLetter.sep] ++ (gs₁'.flatten ++ j₁ ++ xs₁.flatten) =
                u₂ ++ [TaggedLetter.sep] ++ (gs₂'.flatten ++ j₂ ++ xs₂.flatten) := by
              simpa [List.append_assoc] using hflat
            obtain ⟨rfl, htail_eq⟩ := unmarked_append_sep_inj hu₁.1 hu₂.1 heq_a
            have hm₁' : gs₁'.flatten ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) :=
              ⟨gs₁', fun z hz => hgs₁ z (by simp [hz]), rfl⟩
            have hm₂' : gs₂'.flatten ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) :=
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
        have heq_a : i₁ ++ [TaggedLetter.sep] ++ (m₁ ++ j₁ ++ xs₁.flatten) =
            i₂ ++ [TaggedLetter.sep] ++ (m₂ ++ j₂ ++ xs₂.flatten) := by
          simpa [List.append_assoc] using heq
        obtain ⟨rfl, htail_eq⟩ := unmarked_append_sep_inj (hI hi₁) (hI hi₂) heq_a
        obtain ⟨rfl, rfl, rfl⟩ := hrem (m₁ ++ j₁ ++ xs₁.flatten).length m₁ m₂ j₁ j₂ xs₁ xs₂
          (le_refl _) hm₁ hm₂ hj₁ hj₂
          (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) htail_eq
        rfl

private theorem noAdjSep_append {α : Type*} {u v : List (TaggedLetter α)}
    (hu : ∀ k : ℕ, u[k]? = some .sep → u[k + 1]? ≠ some .sep)
    (hv : ∀ k : ℕ, v[k]? = some .sep → v[k + 1]? ≠ some .sep)
    (hboundary : u.length = 0 ∨ u[u.length - 1]? ≠ some .sep ∨ v[0]? ≠ some .sep) :
    ∀ k : ℕ, (u ++ v)[k]? = some .sep → (u ++ v)[k + 1]? ≠ some .sep := by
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

theorem taggedSourceCode_no_aa {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hI : I ⊆ UnmarkedWords α) (hJ : J ⊆ UnmarkedWords α)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J) :
    ∀ w ∈ taggedSourceCode I J, ¬ IsFactor [TaggedLetter.sep, TaggedLetter.sep] w := by
  have hunm_noSep : ∀ {u : List (TaggedLetter α)}, u ∈ UnmarkedWords α →
      ∀ k : ℕ, u[k]? ≠ some .sep := by
    intro u hu k hk
    exact (mem_unmarkedWords_iff_sep_not_mem.mp hu) (List.mem_of_getElem? hk)
  have hgap_ne : ∀ {g : List (TaggedLetter α)}, g ∈ interiorGap I J → g ≠ [] := by
    intro g hg hnil
    subst hnil
    exact hg.2 ⟨[], hJ0, [], hI0, rfl⟩
  have hm_prop : ∀ {m : List (TaggedLetter α)},
      m ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) →
      (∀ k : ℕ, m[k]? = some .sep → m[k + 1]? ≠ some .sep) ∧ m[0]? ≠ some .sep := by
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
      have hb_adj : ∀ k : ℕ, (g ++ [TaggedLetter.sep])[k]? = some .sep →
          (g ++ [TaggedLetter.sep])[k + 1]? ≠ some .sep := by
        intro k hk hkn
        by_cases hkg : k < g.length
        · rw [List.getElem?_append_left hkg] at hk
          exact hunm_noSep hg.1 k hk
        · have hk_eq : k = g.length := by
            by_contra hne
            have hnone : (g ++ [TaggedLetter.sep])[k]? = none :=
              List.getElem?_eq_none (by simp; omega)
            rw [hnone] at hk
            cases hk
          have hnone : (g ++ [TaggedLetter.sep])[k + 1]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [hnone] at hkn
          cases hkn
      have hb_head : (g ++ [TaggedLetter.sep])[0]? ≠ some .sep := by
        rw [List.getElem?_append_left hg_pos]
        exact hunm_noSep hg.1 0
      refine ⟨noAdjSep_append hb_adj hgs'_adj (Or.inr (Or.inr hgs'_head)), ?_⟩
      simp only [List.flatten_cons]
      rw [List.getElem?_append_left (by simp)]
      exact hb_head
  rintro w ⟨i, hi, _, ⟨_, rfl, _, ⟨m, hm, j, hj, rfl⟩, rfl⟩, hweq⟩ ⟨p, s, hps⟩
  dsimp only at hweq
  subst hweq
  have hi_adj : ∀ k : ℕ, (i ++ [TaggedLetter.sep])[k]? = some .sep →
      (i ++ [TaggedLetter.sep])[k + 1]? ≠ some .sep := by
    intro k hk hkn
    by_cases hki : k < i.length
    · rw [List.getElem?_append_left hki] at hk
      exact hunm_noSep (hI hi) k hk
    · have hk_eq : k = i.length := by
        by_contra hne
        have hnone : (i ++ [TaggedLetter.sep])[k]? = none :=
          List.getElem?_eq_none (by simp; omega)
        rw [hnone] at hk
        cases hk
      have hnone : (i ++ [TaggedLetter.sep])[k + 1]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [hnone] at hkn
      cases hkn
  obtain ⟨hm_adj, hm_head⟩ := hm_prop hm
  have hj_adj : ∀ k : ℕ, j[k]? = some .sep → j[k + 1]? ≠ some .sep :=
    fun k hk _ => hunm_noSep (hJ hj) k hk
  have hmj_adj : ∀ k : ℕ, (m ++ j)[k]? = some .sep → (m ++ j)[k + 1]? ≠ some .sep := by
    by_cases hm0 : m = []
    · subst hm0
      simpa using hj_adj
    · exact noAdjSep_append hm_adj hj_adj (Or.inr (Or.inr (fun hk => hunm_noSep (hJ hj) 0 hk)))
  have hmj_head : (m ++ j)[0]? ≠ some .sep := by
    by_cases hm0 : m = []
    · subst hm0
      simpa using hunm_noSep (hJ hj) 0
    · rw [List.getElem?_append_left (List.length_pos_iff.mpr hm0)]
      exact hm_head
  have hw_adj : ∀ k : ℕ, ((i ++ [TaggedLetter.sep]) ++ (m ++ j))[k]? = some .sep →
      ((i ++ [TaggedLetter.sep]) ++ (m ++ j))[k + 1]? ≠ some .sep :=
    noAdjSep_append hi_adj hmj_adj (Or.inr (Or.inr hmj_head))
  have hps' : (i ++ [TaggedLetter.sep]) ++ (m ++ j) =
      p ++ [TaggedLetter.sep, TaggedLetter.sep] ++ s := by
    simpa [List.append_assoc] using hps.symm
  have h1 : ((i ++ [TaggedLetter.sep]) ++ (m ++ j))[p.length]? = some .sep := by
    rw [hps', List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have h2 : ((i ++ [TaggedLetter.sep]) ++ (m ++ j))[p.length + 1]? = some .sep := by
    rw [hps', List.append_assoc, List.getElem?_append_right (by omega),
      show p.length + 1 - p.length = 1 by omega]
    rfl
  exact hw_adj p.length h1 h2

theorem taggedSourceCode_mem_has_sep {α : Type*} {I J : Set (List (TaggedLetter α))} :
    ∀ w ∈ taggedSourceCode I J, TaggedLetter.sep ∈ w := by
  rintro w ⟨i, _, _, ⟨_, rfl, _, ⟨m, _, j, _, rfl⟩, rfl⟩, rfl⟩
  simp

private theorem list_exists_first_mem {β : Type*} [DecidableEq β] (a : β) :
    ∀ u : List β, a ∈ u → ∃ u₁ u₂ : List β, u = u₁ ++ [a] ++ u₂ ∧ a ∉ u₁ := by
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

private theorem taggedSourceCode_sandwiched_aux {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J) :
    ∀ (n : ℕ) (u : List (TaggedLetter α)), u.length ≤ n →
      ∀ i₀ ∈ I, ∀ m₀ ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}),
      ∀ j₁ ∈ J,
        i₀ ++ [TaggedLetter.sep] ++ m₀ ++ u ++ [TaggedLetter.sep] ++ j₁ ∈
          WordMonoid (taggedSourceCode I J) := by
  intro n
  classical
  induction n with
  | zero =>
    intro u hu i₀ hi₀ m₀ hm₀ j₁ hj₁
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    have hleft : i₀ ++ [TaggedLetter.sep] ++ m₀ ∈ taggedSourceCode I J :=
      ⟨i₀, hi₀, [TaggedLetter.sep] ++ (m₀ ++ []),
        ⟨[TaggedLetter.sep], rfl, m₀ ++ [], ⟨m₀, hm₀, [], hJ0, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
    have hright : [TaggedLetter.sep] ++ j₁ ∈ taggedSourceCode I J :=
      ⟨[], hI0, [TaggedLetter.sep] ++ ([] ++ j₁),
        ⟨[TaggedLetter.sep], rfl, [] ++ j₁, ⟨[], nil_mem_wordMonoid _, j₁, hj₁, rfl⟩, rfl⟩,
        by simp⟩
    have heq : i₀ ++ [TaggedLetter.sep] ++ m₀ ++ [] ++ [TaggedLetter.sep] ++ j₁ =
        (i₀ ++ [TaggedLetter.sep] ++ m₀) ++ ([TaggedLetter.sep] ++ j₁) := by
      simp [List.append_assoc]
    rw [heq]
    exact append_mem_wordMonoid (mem_wordMonoid_of_mem hleft) (mem_wordMonoid_of_mem hright)
  | succ n ih =>
    intro u hu i₀ hi₀ m₀ hm₀ j₁ hj₁
    by_cases ha : TaggedLetter.sep ∈ u
    · obtain ⟨u₁, u₂, rfl, hna⟩ := list_exists_first_mem TaggedLetter.sep u ha
      have hu₁_unm : u₁ ∈ UnmarkedWords α := mem_unmarkedWords_iff_sep_not_mem.mpr hna
      have hu₂_len : u₂.length ≤ n := by
        simp only [List.length_append, List.length_singleton] at hu
        omega
      by_cases hji : u₁ ∈ langMul J I
      · rcases hji with ⟨j, hj, i, hi, rfl⟩
        have hleft : i₀ ++ [TaggedLetter.sep] ++ m₀ ++ j ∈ taggedSourceCode I J :=
          ⟨i₀, hi₀, [TaggedLetter.sep] ++ (m₀ ++ j),
            ⟨[TaggedLetter.sep], rfl, m₀ ++ j, ⟨m₀, hm₀, j, hj, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
        have hright : i ++ [TaggedLetter.sep] ++ [] ++ u₂ ++ [TaggedLetter.sep] ++ j₁ ∈
            WordMonoid (taggedSourceCode I J) :=
          ih u₂ hu₂_len i hi [] (nil_mem_wordMonoid _) j₁ hj₁
        have heq : i₀ ++ [TaggedLetter.sep] ++ m₀ ++ (j ++ i ++ [TaggedLetter.sep] ++ u₂) ++
              [TaggedLetter.sep] ++ j₁ =
            (i₀ ++ [TaggedLetter.sep] ++ m₀ ++ j) ++
              (i ++ [TaggedLetter.sep] ++ [] ++ u₂ ++ [TaggedLetter.sep] ++ j₁) := by
          simp [List.append_assoc]
        rw [heq]
        exact append_mem_wordMonoid (mem_wordMonoid_of_mem hleft) hright
      · have hu₁_gap : u₁ ∈ interiorGap I J := ⟨hu₁_unm, hji⟩
        have hm₀' : m₀ ++ (u₁ ++ [TaggedLetter.sep]) ∈
            WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) :=
          append_mem_wordMonoid hm₀ (mem_wordMonoid_of_mem ⟨u₁, hu₁_gap, [TaggedLetter.sep], rfl, rfl⟩)
        have heq : i₀ ++ [TaggedLetter.sep] ++ m₀ ++ (u₁ ++ [TaggedLetter.sep] ++ u₂) ++
              [TaggedLetter.sep] ++ j₁ =
            i₀ ++ [TaggedLetter.sep] ++ (m₀ ++ (u₁ ++ [TaggedLetter.sep])) ++ u₂ ++
              [TaggedLetter.sep] ++ j₁ := by
          simp [List.append_assoc]
        rw [heq]
        exact ih u₂ hu₂_len i₀ hi₀ (m₀ ++ (u₁ ++ [TaggedLetter.sep])) hm₀' j₁ hj₁
    · have hu_unm : u ∈ UnmarkedWords α := mem_unmarkedWords_iff_sep_not_mem.mpr ha
      by_cases hji : u ∈ langMul J I
      · rcases hji with ⟨j, hj, i, hi, rfl⟩
        have hleft : i₀ ++ [TaggedLetter.sep] ++ m₀ ++ j ∈ taggedSourceCode I J :=
          ⟨i₀, hi₀, [TaggedLetter.sep] ++ (m₀ ++ j),
            ⟨[TaggedLetter.sep], rfl, m₀ ++ j, ⟨m₀, hm₀, j, hj, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
        have hright : i ++ [TaggedLetter.sep] ++ j₁ ∈ taggedSourceCode I J :=
          ⟨i, hi, [TaggedLetter.sep] ++ ([] ++ j₁),
            ⟨[TaggedLetter.sep], rfl, [] ++ j₁, ⟨[], nil_mem_wordMonoid _, j₁, hj₁, rfl⟩, rfl⟩,
            by simp [List.append_assoc]⟩
        have heq : i₀ ++ [TaggedLetter.sep] ++ m₀ ++ (j ++ i) ++ [TaggedLetter.sep] ++ j₁ =
            (i₀ ++ [TaggedLetter.sep] ++ m₀ ++ j) ++ (i ++ [TaggedLetter.sep] ++ j₁) := by
          simp [List.append_assoc]
        rw [heq]
        exact append_mem_wordMonoid (mem_wordMonoid_of_mem hleft) (mem_wordMonoid_of_mem hright)
      · have hu_gap : u ∈ interiorGap I J := ⟨hu_unm, hji⟩
        have hm₀' : m₀ ++ (u ++ [TaggedLetter.sep]) ∈
            WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}) :=
          append_mem_wordMonoid hm₀ (mem_wordMonoid_of_mem ⟨u, hu_gap, [TaggedLetter.sep], rfl, rfl⟩)
        have hmem : i₀ ++ [TaggedLetter.sep] ++ (m₀ ++ (u ++ [TaggedLetter.sep])) ++ j₁ ∈
            taggedSourceCode I J :=
          ⟨i₀, hi₀, [TaggedLetter.sep] ++ ((m₀ ++ (u ++ [TaggedLetter.sep])) ++ j₁),
            ⟨[TaggedLetter.sep], rfl, (m₀ ++ (u ++ [TaggedLetter.sep])) ++ j₁,
              ⟨m₀ ++ (u ++ [TaggedLetter.sep]), hm₀', j₁, hj₁, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
        have heq : i₀ ++ [TaggedLetter.sep] ++ m₀ ++ u ++ [TaggedLetter.sep] ++ j₁ =
            i₀ ++ [TaggedLetter.sep] ++ (m₀ ++ (u ++ [TaggedLetter.sep])) ++ j₁ := by
          simp [List.append_assoc]
        rw [heq]
        exact mem_wordMonoid_of_mem hmem

theorem taggedSourceCode_sandwiched_mem_wordMonoid {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (i₀ : List (TaggedLetter α)) (hi₀ : i₀ ∈ I)
    (m₀ : List (TaggedLetter α))
    (hm₀ : m₀ ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]}))
    (j₁ : List (TaggedLetter α)) (hj₁ : j₁ ∈ J)
    (u : List (TaggedLetter α)) :
    i₀ ++ [TaggedLetter.sep] ++ m₀ ++ u ++ [TaggedLetter.sep] ++ j₁ ∈
      WordMonoid (taggedSourceCode I J) :=
  taggedSourceCode_sandwiched_aux hI0 hJ0 u.length u (le_refl _) i₀ hi₀ m₀ hm₀ j₁ hj₁

theorem taggedSourceCode_mem_of_mem_I {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hJ0 : [] ∈ J) {i : List (TaggedLetter α)} (hi : i ∈ I) :
    i ++ [TaggedLetter.sep] ∈ taggedSourceCode I J :=
  ⟨i, hi, [TaggedLetter.sep] ++ ([] ++ []),
    ⟨[TaggedLetter.sep], rfl, [], ⟨[], nil_mem_wordMonoid _, [], hJ0, rfl⟩, rfl⟩,
    by simp⟩

theorem taggedSourceCode_mem_wordMonoid_of_mem_I {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hJ0 : [] ∈ J) {i : List (TaggedLetter α)} (hi : i ∈ I) :
    i ++ [TaggedLetter.sep] ∈ WordMonoid (taggedSourceCode I J) :=
  mem_wordMonoid_of_mem (taggedSourceCode_mem_of_mem_I hJ0 hi)

theorem taggedSourceCode_mem_of_mem_J {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hI0 : [] ∈ I) {j : List (TaggedLetter α)} (hj : j ∈ J) :
    [TaggedLetter.sep] ++ j ∈ taggedSourceCode I J :=
  ⟨[], hI0, [TaggedLetter.sep] ++ ([] ++ j),
    ⟨[TaggedLetter.sep], rfl, j, ⟨[], nil_mem_wordMonoid _, j, hj, rfl⟩, rfl⟩,
    by simp⟩

theorem taggedSourceCode_mem_wordMonoid_of_mem_J {α : Type*} {I J : Set (List (TaggedLetter α))}
    (hI0 : [] ∈ I) {j : List (TaggedLetter α)} (hj : j ∈ J) :
    [TaggedLetter.sep] ++ j ∈ WordMonoid (taggedSourceCode I J) :=
  mem_wordMonoid_of_mem (taggedSourceCode_mem_of_mem_J hI0 hj)

private theorem wordMonoid_taggedSourceCode_head_mem_I {α : Type*}
    {I J : Set (List (TaggedLetter α))} (hI : I ⊆ UnmarkedWords α)
    {p v : List (TaggedLetter α)} (hp : p ∈ UnmarkedWords α)
    (hmem : p ++ [TaggedLetter.sep] ++ v ∈ WordMonoid (taggedSourceCode I J)) :
    p ∈ I := by
  rcases hmem with ⟨ws, hws, hflat⟩
  cases ws with
  | nil =>
    simp at hflat
  | cons x xs =>
    rcases hws x (by simp) with ⟨i, hi, _, ⟨_, rfl, _, ⟨m, _, j, _, rfl⟩, rfl⟩, rfl⟩
    have heq : p ++ [TaggedLetter.sep] ++ v =
        i ++ [TaggedLetter.sep] ++ (m ++ j ++ xs.flatten) := by
      simpa [List.append_assoc] using hflat.symm
    obtain ⟨rfl, _⟩ := unmarked_append_sep_inj hp (hI hi) heq
    exact hi

private theorem interiorGap_wordMonoid_end_unmarked {α : Type*} {I J : Set (List (TaggedLetter α))}
    {m : List (TaggedLetter α)}
    (hm : m ∈ WordMonoid (langMul (interiorGap I J) {[TaggedLetter.sep]})) :
    m = [] ∨ ∃ m' : List (TaggedLetter α), m = m' ++ [TaggedLetter.sep] := by
  rcases hm with ⟨gs, hgs, rfl⟩
  induction gs using List.reverseRecOn with
  | nil => left; rfl
  | append_singleton gs' g _ =>
    right
    rcases hgs g (by simp) with ⟨u, _, y, hy, rfl⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    refine ⟨gs'.flatten ++ u, ?_⟩
    simp [List.append_assoc]

private theorem wordMonoid_taggedSourceCode_tail_mem_J {α : Type*}
    {I J : Set (List (TaggedLetter α))} (hJ : J ⊆ UnmarkedWords α)
    {w q : List (TaggedLetter α)} (hq : q ∈ UnmarkedWords α)
    (hmem : w ++ [TaggedLetter.sep] ++ q ∈ WordMonoid (taggedSourceCode I J)) :
    q ∈ J := by
  rcases hmem with ⟨ws, hws, hflat⟩
  induction ws using List.reverseRecOn with
  | nil =>
    simp at hflat
  | append_singleton ws' x _ =>
    rcases hws x (by simp) with ⟨i, hi, _, ⟨_, rfl, _, ⟨m, hm, j, hj, rfl⟩, rfl⟩, rfl⟩
    have hsplit_eq : (w ++ [TaggedLetter.sep] ++ q).reverse =
        (ws'.flatten ++ (i ++ [TaggedLetter.sep] ++ m ++ j)).reverse := by
      rw [← hflat]
      simp [List.append_assoc]
    have hrev_unm : ∀ {u : List (TaggedLetter α)}, u ∈ UnmarkedWords α →
        u.reverse ∈ UnmarkedWords α := by
      intro u hu c hc
      exact hu c (List.mem_reverse.mp hc)
    rcases interiorGap_wordMonoid_end_unmarked hm with rfl | ⟨m', hm'⟩
    · have heq : q.reverse ++ [TaggedLetter.sep] ++ w.reverse =
          j.reverse ++ [TaggedLetter.sep] ++ (i.reverse ++ ws'.flatten.reverse) := by
        simpa [List.append_assoc] using hsplit_eq
      obtain ⟨hq_rev, _⟩ := unmarked_append_sep_inj (hrev_unm hq) (hrev_unm (hJ hj)) heq
      have hq_eq : q = j := List.reverse_injective hq_rev
      exact hq_eq ▸ hj
    · subst hm'
      have heq : q.reverse ++ [TaggedLetter.sep] ++ w.reverse =
          j.reverse ++ [TaggedLetter.sep] ++
            (m'.reverse ++ [TaggedLetter.sep] ++ i.reverse ++ ws'.flatten.reverse) := by
        simpa [List.append_assoc] using hsplit_eq
      obtain ⟨hq_rev, _⟩ := unmarked_append_sep_inj (hrev_unm hq) (hrev_unm (hJ hj)) heq
      have hq_eq : q = j := List.reverse_injective hq_rev
      exact hq_eq ▸ hj

theorem mem_wordMonoid_taggedSourceCode_iff_single_sep {α : Type*}
    {I J : Set (List (TaggedLetter α))}
    (hI : I ⊆ UnmarkedWords α) (hJ : J ⊆ UnmarkedWords α)
    {p q : List (TaggedLetter α)} (hp : p ∈ UnmarkedWords α) (hq : q ∈ UnmarkedWords α) :
    p ++ [TaggedLetter.sep] ++ q ∈ WordMonoid (taggedSourceCode I J) ↔ p ∈ I ∧ q ∈ J := by
  constructor
  · intro hmem
    exact ⟨wordMonoid_taggedSourceCode_head_mem_I hI hp (by simpa [List.append_assoc] using hmem),
      wordMonoid_taggedSourceCode_tail_mem_J hJ hq hmem⟩
  · rintro ⟨hpI, hqJ⟩
    refine mem_wordMonoid_of_mem ⟨p, hpI, [TaggedLetter.sep] ++ ([] ++ q),
      ⟨[TaggedLetter.sep], rfl, q, ⟨[], nil_mem_wordMonoid _, q, hqJ, rfl⟩, rfl⟩,
      by simp [List.append_assoc]⟩

theorem mem_wordMonoid_taggedSourceCode_iff_double_sep {α : Type*}
    {I J : Set (List (TaggedLetter α))}
    (hI : I ⊆ UnmarkedWords α) (hJ : J ⊆ UnmarkedWords α)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {p q : List (TaggedLetter α)} (hp : p ∈ UnmarkedWords α) (hq : q ∈ UnmarkedWords α)
    (mid : List (TaggedLetter α)) :
    p ++ [TaggedLetter.sep] ++ mid ++ [TaggedLetter.sep] ++ q ∈
      WordMonoid (taggedSourceCode I J) ↔ p ∈ I ∧ q ∈ J := by
  constructor
  · intro hmem
    exact ⟨wordMonoid_taggedSourceCode_head_mem_I hI hp (by simpa [List.append_assoc] using hmem),
      wordMonoid_taggedSourceCode_tail_mem_J hJ hq hmem⟩
  · rintro ⟨hpI, hqJ⟩
    simpa [List.append_assoc] using
      taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 p hpI [] (nil_mem_wordMonoid _)
        q hqJ mid

theorem mem_wordMonoid_taggedSourceCode_iff_has_sep {α : Type*}
    {I J : Set (List (TaggedLetter α))}
    (hI : I ⊆ UnmarkedWords α) (hJ : J ⊆ UnmarkedWords α)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {u : List (TaggedLetter α)} (hu : TaggedLetter.sep ∈ u) :
    u ∈ WordMonoid (taggedSourceCode I J) ↔
      (∃ p ∈ I, ∃ v, u = p ++ [TaggedLetter.sep] ++ v) ∧
      (∃ w, ∃ q ∈ J, u = w ++ [TaggedLetter.sep] ++ q) := by
  classical
  obtain ⟨p₀, v₀, hu_first, hp₀_no⟩ := list_exists_first_mem TaggedLetter.sep u hu
  have hp₀ : p₀ ∈ UnmarkedWords α := mem_unmarkedWords_iff_sep_not_mem.mpr hp₀_no
  have hu_rev : TaggedLetter.sep ∈ u.reverse := List.mem_reverse.mpr hu
  obtain ⟨q₀_rev, w₀_rev, hurev_first, hq₀_no⟩ := list_exists_first_mem TaggedLetter.sep u.reverse hu_rev
  have hu_last : u = w₀_rev.reverse ++ [TaggedLetter.sep] ++ q₀_rev.reverse := by
    have := congrArg List.reverse hurev_first
    simpa [List.append_assoc] using this
  have hq₀ : q₀_rev.reverse ∈ UnmarkedWords α :=
    mem_unmarkedWords_iff_sep_not_mem.mpr (fun h => hq₀_no (List.mem_reverse.mp h))
  constructor
  · intro hmem
    refine ⟨⟨p₀, wordMonoid_taggedSourceCode_head_mem_I hI hp₀ (by rw [← hu_first]; exact hmem),
        v₀, hu_first⟩,
      ⟨w₀_rev.reverse, q₀_rev.reverse,
        wordMonoid_taggedSourceCode_tail_mem_J hJ hq₀ (by rw [← hu_last]; exact hmem),
        hu_last⟩⟩
  · rintro ⟨⟨p, hpI, v, hpv⟩, ⟨w, q, hqJ, hwq⟩⟩
    have heq : p ++ [TaggedLetter.sep] ++ v = w ++ [TaggedLetter.sep] ++ q := by
      rw [← hpv, ← hwq]
    rcases lt_trichotomy p.length w.length with hlt | hlen | hgt
    · have hv_eq : v = w.drop (p.length + 1) ++ [TaggedLetter.sep] ++ q := by
        have hdrop := congrArg (List.drop (p.length + 1)) heq
        have hlhs : (p ++ [TaggedLetter.sep] ++ v).drop (p.length + 1) = v := by
          rw [show p.length + 1 = (p ++ [TaggedLetter.sep]).length by simp]
          exact List.drop_left
        have hrhs : (w ++ [TaggedLetter.sep] ++ q).drop (p.length + 1) =
            w.drop (p.length + 1) ++ [TaggedLetter.sep] ++ q := by
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), ← List.append_assoc]
        rw [hlhs, hrhs] at hdrop
        exact hdrop
      rw [hpv, hv_eq]
      simpa [List.append_assoc] using
        taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 p hpI [] (nil_mem_wordMonoid _)
          q hqJ (w.drop (p.length + 1))
    · have h1 := List.append_inj (by simpa [List.append_assoc] using heq) hlen
      have hq_eq : v = q := (List.cons.inj h1.2).2
      rw [hpv, hq_eq]
      exact (mem_wordMonoid_taggedSourceCode_iff_single_sep hI hJ (hI hpI) (hJ hqJ)).mpr ⟨hpI, hqJ⟩
    · exfalso
      have hsep_in_p : TaggedLetter.sep ∈ p := by
        have hidx := congrArg (fun l : List (TaggedLetter α) => l[w.length]?) heq
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hgt,
          List.getElem?_append_right (le_refl _), Nat.sub_self] at hidx
        change p[w.length]? = some TaggedLetter.sep at hidx
        exact List.mem_of_getElem? hidx
      exact (mem_unmarkedWords_iff_sep_not_mem.mp (hI hpI)) hsep_in_p

theorem taggedCode_isCode {α : Type*} {red : List α → Bool} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []}) :
    IsCode (taggedCode red index) :=
  taggedSourceCode_isCode (taggedI_subset_unmarked red index) (taggedJ_subset_unmarked red index)
    (taggedJI_unambiguous hidx)

theorem taggedCode_isThin {α : Type*} (red : List α → Bool) (index : List α → ℕ) :
    IsThin (taggedCode red index) :=
  ⟨[TaggedLetter.sep, TaggedLetter.sep], by simp,
    taggedSourceCode_no_aa (taggedI_subset_unmarked red index) (taggedJ_subset_unmarked red index)
      (Or.inl rfl) (Or.inl rfl)⟩

theorem taggedSourceCode_weightedLangMass_eq_one {α : Type*} [Fintype α]
    {I J : Set (List (TaggedLetter α))} (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (hCode : IsCode (taggedSourceCode I J))
    {μ : TaggedLetter α → ℝ≥0∞} (hμ : IsPosLetterDist μ) :
    weightedLangMass μ (taggedSourceCode I J) = 1 := by
  classical
  let C := taggedSourceCode I J
  have hsub : ∀ u : List (TaggedLetter α),
      [TaggedLetter.sep] ++ u ++ [TaggedLetter.sep] ∈ WordMonoid C := by
    intro u
    simpa [List.append_assoc] using
      taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 [] hI0 [] (nil_mem_wordMonoid _) [] hJ0 u
  let f : List (TaggedLetter α) → WordMonoid C := fun u =>
    ⟨[TaggedLetter.sep] ++ u ++ [TaggedLetter.sep], hsub u⟩
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    have heq : [TaggedLetter.sep] ++ (u₁ ++ [TaggedLetter.sep]) =
        [TaggedLetter.sep] ++ (u₂ ++ [TaggedLetter.sep]) := by
      simpa [f, List.append_assoc] using congrArg Subtype.val h
    exact List.append_cancel_right (List.append_cancel_left heq)
  have hsubW : weightedLangMass μ (WordMonoid C) =
      ∑' w : WordMonoid C, weightedWordMass μ w.1 := by
    rw [weightedLangMass]
    simp_rw [← Set.indicator_apply (s := WordMonoid C) (f := weightedWordMass μ)]
    exact (tsum_subtype _ (weightedWordMass μ)).symm
  have hle_W : (∑' u : List (TaggedLetter α), weightedWordMass μ (f u).1) ≤
      weightedLangMass μ (WordMonoid C) := by
    rw [hsubW]
    exact ENNReal.tsum_comp_le_tsum_of_injective hf_inj (fun w : WordMonoid C => weightedWordMass μ w.1)
  have htsum_univ : (∑' u : List (TaggedLetter α), weightedWordMass μ u) = ⊤ := by
    have huniv := weightedLangMass_univ hμ
    simpa [weightedLangMass] using huniv
  have hsum_f : (∑' u : List (TaggedLetter α), weightedWordMass μ (f u).1) = ⊤ := by
    have hpt : ∀ u : List (TaggedLetter α),
        weightedWordMass μ (f u).1 = (μ .sep * μ .sep) * weightedWordMass μ u := by
      intro u
      change weightedWordMass μ ([TaggedLetter.sep] ++ u ++ [TaggedLetter.sep]) = _
      rw [weightedWordMass_append, weightedWordMass_append]
      simp only [weightedWordMass_cons, weightedWordMass_nil, mul_one]
      ring
    simp_rw [hpt, ENNReal.tsum_mul_left, htsum_univ]
    have hpos : μ .sep * μ .sep ≠ 0 :=
      mul_ne_zero (hμ.pos .sep).ne' (hμ.pos .sep).ne'
    exact ENNReal.mul_top hpos
  have htop : weightedLangMass μ (WordMonoid C) = ⊤ := top_le_iff.mp (hsum_f ▸ hle_W)
  exact weightedLangMass_eq_one_of_isCode_wordMonoid_top hμ hCode htop

theorem taggedCode_weightedLangMass_eq_one {α : Type*} [Fintype α]
    {red : List α → Bool} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []})
    {μ : TaggedLetter α → ℝ≥0∞} (hμ : IsPosLetterDist μ) :
    weightedLangMass μ (taggedCode red index) = 1 :=
  taggedSourceCode_weightedLangMass_eq_one (Or.inl rfl) (Or.inl rfl) (taggedCode_isCode hidx) hμ

theorem taggedCode_isMaximalCode {α : Type*} [Fintype α]
    {red : List α → Bool} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []}) :
    IsMaximalCode (taggedCode red index) :=
  isMaximalCode_of_isCode_weightedLangMass_eq_one IsPosLetterDist.uniform
    (taggedCode_isCode hidx) (taggedCode_weightedLangMass_eq_one hidx IsPosLetterDist.uniform)

private lemma singleton_isLeftTest {α : Type*} {red : List α → Bool}
    {w : List α} (hw : w ≠ []) :
    IsLeftTest red {w} := by
  refine ⟨Finset.singleton_nonempty w, fun i hi => by simpa [Finset.mem_singleton.mp hi] using hw, ?_⟩
  intro i hi v hv hvi
  rw [Finset.mem_singleton] at hi hvi
  subst hi
  have hlen := congrArg List.length hvi
  simp only [List.length_append] at hlen
  have hv0 : v.length = 0 := by omega
  exact absurd (List.eq_nil_of_length_eq_zero hv0) hv

theorem taggedCode_infinite {α : Type*} [Nonempty α]
    (red : List α → Bool) (index : List α → ℕ) :
    (taggedCode red index).Infinite := by
  let a₀ : α := Classical.arbitrary α
  let w : ℕ → List α := fun n => List.replicate (n + 1) a₀
  let srcWord : ℕ → List (TaggedLetter α) := fun n =>
    liftSigma (w n) ++ List.replicate (cliqueIndexPos index {w n}) .tag ++ [TaggedLetter.sep]
  have hw_ne : ∀ n : ℕ, w n ≠ [] := fun n => by simp [w]
  have hmem_src : ∀ n : ℕ, srcWord n ∈ taggedCode red index := by
    intro n
    have hi : liftSigma (w n) ++ List.replicate (cliqueIndexPos index {w n}) .tag ∈
        taggedI red index :=
      Or.inr ⟨{w n}, w n, singleton_isLeftTest (hw_ne n), Finset.mem_singleton_self _, rfl⟩
    exact taggedSourceCode_mem_of_mem_I (Or.inl rfl) hi
  have hinj : Function.Injective srcWord := by
    intro n₁ n₂ heq
    have heq' : liftSigma (w n₁) ++ List.replicate (cliqueIndexPos index {w n₁}) .tag =
        liftSigma (w n₂) ++ List.replicate (cliqueIndexPos index {w n₂}) .tag :=
      List.append_cancel_right (by simpa [srcWord, List.append_assoc] using heq)
    have hrev : List.replicate (cliqueIndexPos index {w n₁}) .tag ++ (liftSigma (w n₁)).reverse =
        List.replicate (cliqueIndexPos index {w n₂}) .tag ++ (liftSigma (w n₂)).reverse := by
      have := congrArg List.reverse heq'
      simpa using this
    obtain ⟨_, hrev_eq⟩ := replicate_tag_append_eq
      (by simpa using liftSigma_reverse_head_ne_tag (hw_ne n₁) [])
      (by simpa using liftSigma_reverse_head_ne_tag (hw_ne n₂) [])
      hrev
    have hw_eq : w n₁ = w n₂ := liftSigma_injective (List.reverse_injective hrev_eq)
    have hlen := congrArg List.length hw_eq
    simp only [w, List.length_replicate] at hlen
    omega
  exact Set.infinite_of_injective_forall_mem hinj hmem_src

theorem taggedCode_not_isRegular {α : Type*} [Fintype α] [Nonempty α]
    {red : List α → Bool} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []}) :
    ¬ Language.IsRegular (taggedCode red index) := by
  intro hreg
  let L : Language (TaggedLetter α) := taggedCode red index
  have hfin_quot : Finite (Set.range L.leftQuotient) :=
    Language.isRegular_iff_finite_range_leftQuotient.mp hreg
  let p : {u : List α // u ≠ []} → List (TaggedLetter α) := fun u => liftSigma u.1
  let q : {u : List α // u ≠ []} → List (TaggedLetter α) := fun u =>
    List.replicate (cliqueIndexPos index {u.1}) .tag ++ [TaggedLetter.sep]
  have hpq_mem : ∀ u : {u : List α // u ≠ []}, p u ++ q u ∈ taggedCode red index := by
    intro u
    have hi : liftSigma u.1 ++ List.replicate (cliqueIndexPos index {u.1}) .tag ∈
        taggedI red index :=
      Or.inr ⟨{u.1}, u.1, singleton_isLeftTest u.2, Finset.mem_singleton_self _, rfl⟩
    change p u ++ q u ∈ taggedSourceCode (taggedI red index) (taggedJ red index)
    simpa [p, q, List.append_assoc] using taggedSourceCode_mem_of_mem_I (Or.inl rfl) hi
  have hpq_not_mem : ∀ {u u' : {u : List α // u ≠ []}}, u ≠ u' →
      p u' ++ q u ∉ taggedCode red index := by
    intro u u' hne ⟨i₀, hi₀, _, ⟨y₀, hy₀, _, ⟨m₀, _, j₀, _, rfl⟩, rfl⟩, hflat⟩
    rw [Set.mem_singleton_iff] at hy₀; subst hy₀
    have hunm_pq : liftSigma u'.1 ++ List.replicate (cliqueIndexPos index {u.1}) .tag ∈
        UnmarkedWords α := by
      refine unmarkedWords_append (liftSigma_mem_unmarkedWords u'.1) ?_
      intro x hx
      rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
      rfl
    have heq_a : (liftSigma u'.1 ++ List.replicate (cliqueIndexPos index {u.1}) .tag) ++
          [TaggedLetter.sep] ++ [] =
        i₀ ++ [TaggedLetter.sep] ++ (m₀ ++ j₀) := by
      simpa [p, q, List.append_assoc] using hflat.symm
    obtain ⟨hi₀_eq, _⟩ := unmarked_append_sep_inj hunm_pq
      (taggedI_subset_unmarked red index hi₀) heq_a
    rcases hi₀ with rfl | ⟨S, i'', hS, hi'', rfl⟩
    · have hlen := congrArg List.length hi₀_eq
      simp [cliqueIndexPos] at hlen
    · have hrev : List.replicate (cliqueIndexPos index {u.1}) .tag ++ (liftSigma u'.1).reverse =
          List.replicate (cliqueIndexPos index S) .tag ++ (liftSigma i'').reverse := by
        have := congrArg List.reverse hi₀_eq
        simpa using this
      obtain ⟨hm, hrev_eq⟩ := replicate_tag_append_eq
        (by simpa using liftSigma_reverse_head_ne_tag u'.2 [])
        (by simpa using liftSigma_reverse_head_ne_tag (hS.2.1 i'' hi'') [])
        hrev
      have hS_eq : ({u.1} : Finset (List α)) = S :=
        cliqueIndexPos_injOn hidx {u.1} S
          (fun x hx => by simpa [Finset.mem_singleton.mp hx] using u.2)
          hS.2.1 hm
      have hu'_eq : u'.1 = i'' := liftSigma_injective (List.reverse_injective hrev_eq)
      rw [← hS_eq, Finset.mem_singleton] at hi''
      exact hne (Subtype.ext (hu'_eq.trans hi'').symm)
  have hinj_quot : Function.Injective (fun u : {u : List α // u ≠ []} =>
      (⟨L.leftQuotient (p u), ⟨p u, rfl⟩⟩ : Set.range L.leftQuotient)) := by
    intro u₁ u₂ heq
    by_contra hne
    have hq_eq : L.leftQuotient (p u₁) = L.leftQuotient (p u₂) := congrArg Subtype.val heq
    have hmem1 : q u₁ ∈ L.leftQuotient (p u₁) := hpq_mem u₁
    rw [hq_eq] at hmem1
    exact hpq_not_mem hne hmem1
  have hfin_pos : Finite {u : List α // u ≠ []} := Finite.of_injective _ hinj_quot
  let a₀ : α := Classical.arbitrary α
  have hinj_nat : Function.Injective (fun n : ℕ =>
      (⟨List.replicate (n + 1) a₀, by simp⟩ : {u : List α // u ≠ []})) := by
    intro n₁ n₂ h
    have hlen := congrArg (fun x => x.1.length) h
    simp only [List.length_replicate] at hlen
    omega
  have hfin_nat : Finite ℕ := Finite.of_injective _ hinj_nat
  exact not_finite ℕ

theorem truncTaggedCode_isCode {α : Type*} {red : List α → Bool} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []}) (N : ℕ) :
    IsCode (truncTaggedCode red index N) :=
  taggedSourceCode_isCode
    ((taggedITrunc_subset_taggedI red index N).trans (taggedI_subset_unmarked red index))
    ((taggedJTrunc_subset_taggedJ red index N).trans (taggedJ_subset_unmarked red index))
    (fun _ hu₁ _ hv₁ _ hu₂ _ hv₂ =>
      taggedJI_unambiguous hidx
        _ (taggedJTrunc_subset_taggedJ red index N hu₁)
        _ (taggedITrunc_subset_taggedI red index N hv₁)
        _ (taggedJTrunc_subset_taggedJ red index N hu₂)
        _ (taggedITrunc_subset_taggedI red index N hv₂))

theorem truncTaggedCode_weightedLangMass_eq_one {α : Type*} [Fintype α]
    {red : List α → Bool} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []}) (N : ℕ)
    {μ : TaggedLetter α → ℝ≥0∞} (hμ : IsPosLetterDist μ) :
    weightedLangMass μ (truncTaggedCode red index N) = 1 :=
  taggedSourceCode_weightedLangMass_eq_one (Or.inl rfl) (Or.inl rfl)
    (truncTaggedCode_isCode hidx N) hμ

theorem truncTaggedCode_isMaximalCode {α : Type*} [Fintype α]
    {red : List α → Bool} {index : List α → ℕ}
    (hidx : Set.InjOn index {w : List α | w ≠ []}) (N : ℕ) :
    IsMaximalCode (truncTaggedCode red index N) :=
  isMaximalCode_of_isCode_weightedLangMass_eq_one IsPosLetterDist.uniform
    (truncTaggedCode_isCode hidx N)
    (truncTaggedCode_weightedLangMass_eq_one hidx N IsPosLetterDist.uniform)

theorem truncTaggedCode_isRegular {α : Type*} [Fintype α]
    (red : List α → Bool) (index : List α → ℕ) (N : ℕ) :
    Language.IsRegular (truncTaggedCode red index N) := by
  classical
  have hwords_fin : {x : List α | x.length ≤ N + 1}.Finite := by
    have hsub : {x : List α | x.length ≤ N + 1} ⊆
        (⋃ k ∈ Finset.range (N + 2), Set.range (List.ofFn : (Fin k → α) → List α)) := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_range, exists_prop]
      exact ⟨x.length, Nat.lt_succ_of_le hx, fun i => x[i.1], by simp [List.ofFn_getElem]⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
    exact Set.finite_range _
  let U : Finset (List α) := hwords_fin.toFinset
  have hI_fin : (taggedITrunc red index N).Finite := by
    have hsub : taggedITrunc red index N ⊆
        insert [] (⋃ S ∈ U.powerset, ⋃ i ∈ S,
          {liftSigma i ++ List.replicate (cliqueIndexPos index S) .tag}) := by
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
  have hJ_fin : (taggedJTrunc red index N).Finite := by
    have hsub : taggedJTrunc red index N ⊆
        insert [] (⋃ T ∈ U.powerset, ⋃ j ∈ T,
          {List.replicate (cliqueIndexPos index T) .tag ++ liftSigma j}) := by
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
  have hI_reg : Language.IsRegular (taggedITrunc red index N) := isRegular_finite hI_fin
  have hJ_reg : Language.IsRegular (taggedJTrunc red index N) := isRegular_finite hJ_fin
  have hUnm_reg : Language.IsRegular (UnmarkedWords α) := by
    refine ⟨Bool, inferInstance,
      ⟨fun s x => s && isUnmarkedLetter x, true, {true}⟩, ?_⟩
    ext w
    have hfold : ∀ s : Bool, ∀ l : List (TaggedLetter α),
        List.foldl (fun s x => s && isUnmarkedLetter x) s l = true ↔
          s = true ∧ ∀ x ∈ l, isUnmarkedLetter x = true := by
      intro s l
      induction l generalizing s with
      | nil => simp
      | cons ch l ih =>
        simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
        tauto
    change (List.foldl (fun s x => s && isUnmarkedLetter x) true w ∈ ({true} : Set Bool)) ↔
      w ∈ UnmarkedWords α
    simpa [UnmarkedWords] using hfold true w
  unfold truncTaggedCode taggedSourceCode interiorGap
  exact isRegular_langMul hI_reg
    (isRegular_langMul (isRegular_singleton [TaggedLetter.sep])
      (isRegular_langMul
        (isRegular_wordMonoid
          (isRegular_langMul (isRegular_sdiff hUnm_reg (isRegular_langMul hJ_reg hI_reg))
            (isRegular_singleton [TaggedLetter.sep])))
        hJ_reg))

end CodeProperties

end BoundedCodeFactors
