module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.CubicStructure
public import SharpCubicCodeCompletion.BalancedCharts

/-!
# Singleton Classification and Sharp `2H` Bounds (`thm:single`) (`SharpCubicCodeCompletion`)

This module formalizes Section 7 (`sec:singletons`, Theorem `thm:single`) of
`sharp_cubic_code_completion` together with the `cubic_replay.py` singleton and multiletter
controls:
1. `isExceptionalSingleton`: computable classification of words of the form
   `a^i β a^j δ a^i β a^j` with `β, δ ≠ a` and `1 ≤ i, 1 ≤ j`, with exact iff lemmas
   `isExceptionalSingleton_eq_some_iff` and `isExceptionalSingleton_eq_none_iff`.
2. `thm_single_nonexceptional`: every nonempty nonexceptional word with `nonACount a w ≤ 3`
   admits a cap-3 finite maximal code completion of pure order `1 ≤ n ≤ heightBound a {w} + 1`.
3. `thm_single_exceptional_eq_impossible` and `thm_single_exceptional_eq_cap4`: the symmetric
   exceptional singletons `a^i β a^i δ a^i β a^i` (`i ≥ 1`) admit no cap-3 finite maximal
   completion, while admitting a cap-4 finite maximal completion via the complete prefix tree.
4. `thm_single_exceptional_ne_bounds` and `thm_single_sharp_2H`: asymmetric exceptional
   singletons (`i ≠ j`, `1 ≤ i, 1 ≤ j`) admit a cap-3 completion of order `≤ 2 * max i j`,
   every cap-3 completion has order `≥ i + j + 1`, and `(H, H - 1)` (`H ≥ 1`) attains the
   exact minimum order `2 * H`.
5. `replay_singleton_controls`: kernel-verified `decide +kernel` controls from `cubic_replay.py`.
-/

set_option autoImplicit false
set_option Elab.async false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization Polynomial

section ExceptionalClassification

/-- Computable classifier returning `some (i, j)` iff `w` has the exceptional three-marker shape
`a^i β a^j δ a^i β a^j` with `β, δ ≠ a` and `1 ≤ i, 1 ≤ j`. -/
def isExceptionalSingleton {A : Type*} [DecidableEq A] (a : A) (w : List A) :
    Option (ℕ × ℕ) :=
  match wordRuns a w with
  | ([i, j, i', j'], [β, _, β']) =>
    if 1 ≤ i ∧ 1 ≤ j ∧ i = i' ∧ j = j' ∧ β = β' then some (i, j) else none
  | _ => none

theorem isExceptionalSingleton_eq_some_iff {A : Type*} [DecidableEq A] (a : A) (w : List A)
    (i j : ℕ) :
    isExceptionalSingleton a w = some (i, j) ↔
      ∃ (β δ : A), β ≠ a ∧ δ ≠ a ∧ 1 ≤ i ∧ 1 ≤ j ∧
        w = List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
            List.replicate i a ++ [β] ++ List.replicate j a := by
  constructor
  · intro h
    unfold isExceptionalSingleton at h
    rcases hwr : wordRuns a w with ⟨rs, bs⟩
    rw [hwr] at h
    rcases rs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;>
      rcases bs with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩
    all_goals
      try (dsimp only at h; cases h)
    dsimp only at h
    split_ifs at h with hc
    rcases hc with ⟨hi1, hj1, rfl, rfl, rfl⟩
    have heq := Option.some.inj h
    obtain ⟨rfl, rfl⟩ : r0 = i ∧ r1 = j := by simpa using heq
    have hb1 : b1 ≠ a := wordRuns_mem_snd_ne a w b1 (by rw [hwr]; simp)
    have hb2 : b2 ≠ a := wordRuns_mem_snd_ne a w b2 (by rw [hwr]; simp)
    have hbw := buildWordFromRuns_wordRuns a w
    rw [hwr] at hbw
    refine ⟨b1, b2, hb1, hb2, hi1, hj1, ?_⟩
    simpa [buildWordFromRuns, List.append_assoc] using hbw.symm
  · rintro ⟨β, δ, hβ, hδ, hi1, hj1, rfl⟩
    have hbuild : List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
        List.replicate i a ++ [β] ++ List.replicate j a =
        buildWordFromRuns a [i, j, i, j] [β, δ, β] := by
      simp [buildWordFromRuns, List.append_assoc]
    simp only [List.append_assoc] at hbuild ⊢
    rw [hbuild]
    have hwr := wordRuns_buildWordFromRuns a [i, j, i, j] [β, δ, β] rfl (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption)
    rw [isExceptionalSingleton, hwr]
    simp [hi1, hj1]

theorem isExceptionalSingleton_eq_none_iff {A : Type*} [DecidableEq A] (a : A) (w : List A) :
    isExceptionalSingleton a w = none ↔
      ¬ ∃ (i j : ℕ) (β δ : A), β ≠ a ∧ δ ≠ a ∧ 1 ≤ i ∧ 1 ≤ j ∧
        w = List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
            List.replicate i a ++ [β] ++ List.replicate j a := by
  constructor
  · intro h ⟨i, j, β, δ, hβ, hδ, hi, hj, hw⟩
    have hsome := (isExceptionalSingleton_eq_some_iff a w i j).mpr ⟨β, δ, hβ, hδ, hi, hj, hw⟩
    rw [h] at hsome
    cases hsome
  · intro hnot
    cases hopt : isExceptionalSingleton a w with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨β, δ, hβ, hδ, hi, hj, hw⟩ :=
        (isExceptionalSingleton_eq_some_iff a w p.1 p.2).mp hopt
      exact hnot ⟨p.1, p.2, β, δ, hβ, hδ, hi, hj, hw⟩

theorem isExceptionalSingleton_reverse {A : Type*} [DecidableEq A] {a : A} {w : List A}
    {i j : ℕ} (hex : isExceptionalSingleton a w = some (i, j)) :
    isExceptionalSingleton a w.reverse = some (j, i) := by
  obtain ⟨β, δ, hβ, hδ, hi, hj, rfl⟩ :=
    (isExceptionalSingleton_eq_some_iff a w i j).mp hex
  refine (isExceptionalSingleton_eq_some_iff a _ j i).mpr ⟨β, δ, hβ, hδ, hj, hi, ?_⟩
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

end ExceptionalClassification

section PrefixTreeCompletion

private theorem prefix_tree_completion {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (k n : ℕ) (w : List A)
    (P : Finset (List A))
    (hn : 1 ≤ n)
    (hP0 : [] ∈ P)
    (hP_pre : ∀ u c, u ++ [c] ∈ P → u ∈ P)
    (hP_pure : List.replicate (n - 1) a ∈ P)
    (hP_npure : List.replicate n a ∉ P)
    (hw_ne : w ≠ [])
    (hw_drop : w.dropLast ∈ P)
    (hw_not : w ∉ P)
    (hP_cap : ∀ u ∈ P, nonACount a u + 1 ≤ k) :
    HasCapCompletionOrder a k n {w} := by
  let Q : Finset (List A) := {[]}
  have hQ0 : [] ∈ Q := Finset.mem_singleton_self []
  have hQ_char : (FPS.char (Q : Set (List A)) : FPS A ℤ) = 1 := by
    ext z
    by_cases hz : z = []
    · subst hz; simp [Q]
    · simp [Q, hz]
  let P_fps : FPS A ℤ := FPS.char (P : Set (List A))
  let F : FPS A ℤ := 1 + P_fps * (FPS.alpha A - 1) * FPS.char (Q : Set (List A))
  have hF_simp : F = 1 + P_fps * FPS.alpha A - P_fps := by
    dsimp [F]
    rw [hQ_char, mul_one, mul_sub, mul_one]
    abel
  have hF_coeff : ∀ z : List A,
      F.coeff z = if z = [] then 0 else if z.dropLast ∈ P ∧ z ∉ P then 1 else 0 := by
    intro z
    rw [hF_simp]
    by_cases hz : z = []
    · subst hz
      rw [ite_eq_left rfl, sub_coeff, add_coeff, one_coeff_nil, mul_coeff_nil,
        FPS.alpha_coeff_nil, mul_zero, add_zero, FPS.char_coeff_mem (Finset.mem_coe.mpr hP0),
        sub_self]
    · rw [ite_eq_right hz, sub_coeff, add_coeff, one_coeff, ite_eq_right hz, zero_add,
        FPS.mul_alpha_coeff, ite_eq_right hz]
      dsimp [P_fps]
      rw [FPS.char_coeff, FPS.char_coeff]
      simp only [Finset.mem_coe]
      by_cases hzP : z ∈ P
      · have hdropP : z.dropLast ∈ P := by
          have hc := List.dropLast_append_getLast hz
          rw [← hc] at hzP
          exact hP_pre z.dropLast (z.getLast hz) hzP
        simp [hzP, hdropP]
      · by_cases hdropP : z.dropLast ∈ P <;> simp [hzP, hdropP]
  refine char_completion_of_factorization a k n {w} P Q hP0 hQ0 ?_ ?_ ?_ ?_
  · intro z
    rw [hF_coeff z]
    split_ifs <;> simp
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [hF_coeff x, ite_eq_right hw_ne, ite_eq_left ⟨hw_drop, hw_not⟩]
  · intro z hz1
    rw [hF_coeff z] at hz1
    by_cases hznil : z = []
    · simp [hznil] at hz1
    · rw [ite_eq_right hznil] at hz1
      split_ifs at hz1 with hc
      · have hcap_u := hP_cap z.dropLast hc.1
        have hlen_c : nonACount a z ≤ nonACount a z.dropLast + 1 := by
          conv_lhs => rw [← List.dropLast_append_getLast hznil]
          rw [nonACount_append]
          by_cases hca : z.getLast hznil = a <;> simp [hca]
        omega
      · simp at hz1
  · have hrep_ne : List.replicate n a ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hrep_drop : (List.replicate n a).dropLast = List.replicate (n - 1) a := by
      cases n with
      | zero => omega
      | succ n' =>
        simp [List.replicate_succ']
    rw [hF_coeff (List.replicate n a), ite_eq_right hrep_ne, hrep_drop,
      ite_eq_left ⟨hP_pure, hP_npure⟩]

private theorem prefix_tree_from_leading_run {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (k i : ℕ) {β : A} (hβ : β ≠ a) (rest w : List A)
    (hw : w = List.replicate i a ++ [β] ++ rest)
    (hcap_pref : ∀ m < w.length, nonACount a (w.take m) + 1 ≤ k) :
    HasCapCompletionOrder a k (i + 1) {w} := by
  classical
  let P : Finset (List A) :=
    ((Finset.range (i + 1)).image fun r => List.replicate r a) ∪
    ((Finset.range w.length).image fun m => w.take m)
  have hw_ne : w ≠ [] := by rw [hw]; simp
  have hP0 : [] ∈ P :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  have hP_pre : ∀ u c, u ++ [c] ∈ P → u ∈ P := by
    intro u c huc
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_range] at huc ⊢
    rcases huc with ⟨r, hr, hreq⟩ | ⟨m, hm, hmeq⟩
    · cases r with
      | zero =>
        exfalso
        simp at hreq
      | succ r' =>
        left
        refine ⟨r', by omega, ?_⟩
        rw [List.replicate_succ'] at hreq
        exact List.append_inj_left' hreq rfl
    · cases m with
      | zero =>
        exfalso
        simp at hmeq
      | succ m' =>
        right
        refine ⟨m', by omega, ?_⟩
        have hdrop := congrArg List.dropLast hmeq
        simp only [List.dropLast_concat] at hdrop
        have htake_drop : (w.take (m' + 1)).dropLast = w.take m' := by
          have hm'_lt : m' < w.length := by omega
          rw [List.take_succ_eq_append_getElem hm'_lt, List.dropLast_concat]
        rw [htake_drop] at hdrop
        exact hdrop
  have hP_pure : List.replicate (i + 1 - 1) a ∈ P := by
    simp only [Nat.add_sub_cancel, P, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨i, by omega, rfl⟩
  have hP_npure : List.replicate (i + 1) a ∉ P := by
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or]
    constructor
    · rintro ⟨r, hr, heq⟩
      have := congrArg List.length heq
      simp at this
      omega
    · rintro ⟨m, hm, heq⟩
      rcases le_or_gt m i with hmi | hmi
      · have hlen := congrArg List.length heq
        rw [List.length_take_of_le (by omega), List.length_replicate] at hlen
        omega
      · have hi_lt_m : i < m := by omega
        have hget := congrArg (fun l : List A => l[i]?) heq
        rw [List.getElem?_take_of_lt hi_lt_m] at hget
        have hw_i : w[i]? = some β := by
          rw [hw, List.append_assoc, List.getElem?_append_right (by simp),
            List.length_replicate, Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
        have hrep_i : (List.replicate (i + 1) a)[i]? = some a := by
          rw [List.getElem?_replicate, ite_eq_left (by omega)]
        rw [hw_i, hrep_i] at hget
        exact hβ (Option.some.inj hget)
  have hw_drop : w.dropLast ∈ P := by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.length - 1, ?_, ?_⟩)
    · rw [Finset.mem_range]
      have hpos : 0 < w.length := List.length_pos_iff.mpr hw_ne
      omega
    · exact List.dropLast_eq_take.symm
  have hw_not : w ∉ P := by
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or]
    constructor
    · rintro ⟨r, _, heq⟩
      have hmem : β ∈ List.replicate r a := by
        rw [heq, hw]; simp
      exact hβ (List.mem_replicate.mp hmem).2
    · rintro ⟨m, hm, heq⟩
      have hlen := congrArg List.length heq
      rw [List.length_take_of_le (by omega)] at hlen
      omega
  have hP_cap : ∀ u ∈ P, nonACount a u + 1 ≤ k := by
    intro u hu
    simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hu
    rcases hu with ⟨r, _, rfl⟩ | ⟨m, hm, rfl⟩
    · have hkpos : 1 ≤ k := by
        have := hcap_pref 0 (List.length_pos_iff.mpr hw_ne)
        omega
      simpa using hkpos
    · exact hcap_pref m hm
  exact prefix_tree_completion a k (i + 1) w P (by omega) hP0 hP_pre hP_pure hP_npure
    hw_ne hw_drop hw_not hP_cap

end PrefixTreeCompletion

section NonexceptionalSingletons

private theorem alpha_sub_one_mul_coeff_cons {A : Type*} [DecidableEq A]
    (G : FPS A ℤ) (c : A) (z : List A) :
    ((FPS.alpha A - 1) * G).coeff (c :: z) = G.coeff z - G.coeff (c :: z) := by
  rw [sub_mul, one_mul, sub_coeff, FPS.alpha_mul_coeff]
  simp

private theorem nonACount_take_lt_of_last_ne {A : Type*} [DecidableEq A]
    (a : A) {w : List A} (hne : w ≠ []) (hlast : w.getLast hne ≠ a)
    {m : ℕ} (hm : m < w.length) :
    nonACount a (w.take m) + 1 ≤ nonACount a w := by
  have hdrop : w.drop m ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at hlen
    omega
  have hlast_drop : (w.drop m).getLast hdrop = w.getLast hne := by
    have h := List.take_append_drop m w
    have hl1 : (w.take m ++ w.drop m).getLast (by rw [h]; exact hne) =
        (w.drop m).getLast hdrop := List.getLast_append_of_ne_nil _ hdrop
    rw [← hl1]
    congr 1
  have hmem : w.getLast hne ∈ w.drop m := by
    rw [← hlast_drop]
    exact List.getLast_mem hdrop
  have h1 : 1 ≤ nonACount a (w.drop m) := by
    rcases List.mem_iff_append.mp hmem with ⟨p, s, hps⟩
    rw [hps, nonACount_append, nonACount_cons_of_ne hlast]
    omega
  have hsum : nonACount a (w.take m) + nonACount a (w.drop m) = nonACount a w := by
    rw [← nonACount_append, List.take_append_drop]
  omega

private theorem nonexceptional_deg3_completion {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    (i g h j : ℕ) (β δ γ : A) (hβ : β ≠ a) (hδ : δ ≠ a) (hγ : γ ≠ a)
    (hneq : (β, g) ≠ (γ, j)) :
    let w := List.replicate i a ++ [β] ++ List.replicate g a ++ [δ] ++
      List.replicate h a ++ [γ] ++ List.replicate j a
    let n := heightBound a {w} + 1
    1 ≤ n ∧ n ≤ heightBound a {w} + 1 ∧ HasCapCompletionOrder a 3 n {w} := by
  classical
  intro w n
  refine ⟨by dsimp [n]; omega, le_rfl, ?_⟩
  have hH_ge1 : 1 ≤ heightBound a {w} := one_le_heightBound a {w}
  have hn_ge2 : 2 ≤ n := by dsimp [n]; omega
  have hmax_le : maxARun a w ≤ heightBound a {w} :=
    maxARun_le_heightBound (Set.finite_singleton w) (Set.mem_singleton w)
  have hi_le : i ≤ maxARun a w := le_maxARun_of_replicate_isInfix
    ⟨[], [β] ++ List.replicate g a ++ [δ] ++ List.replicate h a ++ [γ] ++ List.replicate j a,
      by simp [w, List.append_assoc]⟩
  have hg_le : g ≤ maxARun a w := le_maxARun_of_replicate_isInfix
    ⟨List.replicate i a ++ [β], [δ] ++ List.replicate h a ++ [γ] ++ List.replicate j a,
      by simp [w, List.append_assoc]⟩
  have hh_le : h ≤ maxARun a w := le_maxARun_of_replicate_isInfix
    ⟨List.replicate i a ++ [β] ++ List.replicate g a ++ [δ], [γ] ++ List.replicate j a,
      by simp [w, List.append_assoc]⟩
  have hj_le : j ≤ maxARun a w := le_maxARun_of_replicate_isInfix
    ⟨List.replicate i a ++ [β] ++ List.replicate g a ++ [δ] ++ List.replicate h a ++ [γ], [],
      by simp [w, List.append_assoc]⟩
  have hi_lt : i < n := by dsimp [n]; omega
  have hg_lt : g < n := by dsimp [n]; omega
  have hh_lt : h + 1 ≤ n := by dsimp [n]; omega
  have hj_lt : j < n := by dsimp [n]; omega
  let u : List A := List.replicate i a ++ [β] ++ List.replicate g a
  let v : List A := [δ] ++ List.replicate h a ++ [γ] ++ List.replicate j a
  have hw_uv : w = u ++ v := by simp [w, u, v, List.append_assoc]
  let P : Finset (List A) := {[], u}
  let Q0 : Finset (List A) := (Finset.range n).image (fun s => List.replicate s a)
  let Q1a : Finset (List A) := (Finset.range i).image (fun r => List.replicate r a ++ [β] ++ List.replicate g a)
  let Q1b : Finset (List A) := (Finset.range (h + 1)).image (fun s => List.replicate s a ++ [γ] ++ List.replicate j a)
  let Q : Finset (List A) := Q0 ∪ Q1a ∪ Q1b
  have hP0 : [] ∈ P := Finset.mem_insert_self _ _
  have hQ0 : [] ∈ Q :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩))
  have hmem_Q_iff : ∀ z : List A, z ∈ Q ↔
      (∃ s < n, z = List.replicate s a) ∨
      (∃ r < i, z = List.replicate r a ++ [β] ++ List.replicate g a) ∨
      (∃ s < h + 1, z = List.replicate s a ++ [γ] ++ List.replicate j a) := by
    intro z
    simp only [Q, Q0, Q1a, Q1b, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ((⟨s, hs, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩)
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr (Or.inl ⟨r, hr, rfl⟩)
      · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
    · rintro (⟨s, hs, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
      · exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
      · exact Or.inr ⟨s, hs, rfl⟩
  let Q_fps : FPS A ℤ := FPS.char (Q : Set (List A))
  let C0_fps : FPS A ℤ := 1 + (FPS.alpha A - 1) * Q_fps
  have hC0_nil : C0_fps.coeff [] = 0 := by
    change (1 + (FPS.alpha A - 1) * Q_fps).coeff [] = 0
    rw [add_coeff, one_coeff_nil, mul_coeff_nil, sub_coeff, FPS.alpha_coeff_nil,
      one_coeff_nil, zero_sub]
    dsimp [Q_fps]
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hQ0)]
    ring
  have hC0_cons : ∀ c : A, ∀ z : List A,
      C0_fps.coeff (c :: z) = Q_fps.coeff z - Q_fps.coeff (c :: z) := by
    intro c z
    change (1 + (FPS.alpha A - 1) * Q_fps).coeff (c :: z) = Q_fps.coeff z - Q_fps.coeff (c :: z)
    rw [add_coeff, one_coeff_cons, zero_add, alpha_sub_one_mul_coeff_cons]
  have hQ_rep : ∀ s : ℕ, List.replicate s a ∈ Q ↔ s < n := by
    intro s
    rw [hmem_Q_iff]
    constructor
    · rintro (⟨s', hs', heq⟩ | ⟨r, _, heq⟩ | ⟨s', _, heq⟩)
      · have hl := congrArg List.length heq; simp at hl; omega
      · exfalso; have hm : β ∈ List.replicate s a := by rw [heq]; simp
        exact hβ (List.mem_replicate.mp hm).2
      · exfalso; have hm : γ ∈ List.replicate s a := by rw [heq]; simp
        exact hγ (List.mem_replicate.mp hm).2
    · intro hs; exact Or.inl ⟨s, hs, rfl⟩
  have hQ_mixed1 : ∀ r : ℕ, List.replicate r a ++ [β] ++ List.replicate g a ∈ Q ↔ r < i := by
    intro r
    rw [hmem_Q_iff]
    constructor
    · rintro (⟨s, _, heq⟩ | ⟨r', hr', heq⟩ | ⟨s, _, heq⟩)
      · exfalso; have hm : β ∈ List.replicate s a := by rw [← heq]; simp
        exact hβ (List.mem_replicate.mp hm).2
      · obtain ⟨hr_eq, _, _⟩ := replicate_append_marker_inj hβ hβ heq
        omega
      · exfalso
        obtain ⟨_, hbg, htail⟩ := replicate_append_marker_inj hβ hγ heq
        have hlen := congrArg List.length htail
        simp only [List.length_replicate] at hlen
        exact hneq (Prod.ext hbg hlen)
    · intro hr; exact Or.inr (Or.inl ⟨r, hr, rfl⟩)
  have hQ_mixed2 : ∀ s : ℕ, List.replicate s a ++ [γ] ++ List.replicate j a ∈ Q ↔ s < h + 1 := by
    intro s
    rw [hmem_Q_iff]
    constructor
    · rintro (⟨s', _, heq⟩ | ⟨r, _, heq⟩ | ⟨s', hs', heq⟩)
      · exfalso; have hm : γ ∈ List.replicate s' a := by rw [← heq]; simp
        exact hγ (List.mem_replicate.mp hm).2
      · exfalso
        obtain ⟨_, hgb, htail⟩ := replicate_append_marker_inj hγ hβ heq
        have hlen := congrArg List.length htail
        simp only [List.length_replicate] at hlen
        exact hneq (Prod.ext hgb.symm hlen.symm)
      · obtain ⟨hs_eq, _, _⟩ := replicate_append_marker_inj hγ hγ heq
        omega
    · intro hs; exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
  have hQ_deg : nonADeg a Q_fps ≤ 1 := by
    refine nonADeg_le_of_forall_nonACount_gt a fun z hz => ?_
    dsimp [Q_fps]
    rw [FPS.char_coeff, ite_eq_right]
    intro hzQ
    rcases (hmem_Q_iff z).mp (Finset.mem_coe.mp hzQ) with ⟨s, _, rfl⟩ | ⟨r, _, rfl⟩ | ⟨s, _, rfl⟩
    · simp at hz
    · simp [hβ] at hz
    · simp [hγ] at hz
  have hQ_deg' : nonADeg a (FPS.char (Q : Set (List A))) ≤ 1 := hQ_deg
  have hC0_char : ∀ z : List A,
      (C0_fps.coeff z = 0 ∨ C0_fps.coeff z = 1) ∧
      (C0_fps.coeff z = 1 → nonACount a z ≤ 2 ∧ z ≠ []) := by
    intro z
    rcases lt_or_ge 2 (nonACount a z) with hgt | hle
    · have hne : z ≠ [] := by intro h0; subst h0; simp at hgt
      cases z with
      | nil => exact absurd rfl hne
      | cons c z' =>
        have hQz : Q_fps.coeff (c :: z') = 0 :=
          coeff_eq_zero_of_nonADeg_lt a (FPS.isPoly_char_of_finite Q.finite_toSet)
            (lt_of_le_of_lt hQ_deg' (by omega))
        have hQz' : Q_fps.coeff z' = 0 := by
          have : 1 < nonACount a z' := by
            by_cases hca : c = a <;> simp [hca] at hgt <;> omega
          exact coeff_eq_zero_of_nonADeg_lt a (FPS.isPoly_char_of_finite Q.finite_toSet)
            (lt_of_le_of_lt hQ_deg' this)
        rw [hC0_cons c z', hQz, hQz', sub_zero]
        exact ⟨Or.inl rfl, fun h1 => absurd h1 zero_ne_one⟩
    · by_cases hznil : z = []
      · subst hznil
        rw [hC0_nil]
        exact ⟨Or.inl rfl, fun h1 => absurd h1 zero_ne_one⟩
      · cases z with
        | nil => exact absurd rfl hznil
        | cons c z' =>
          have hsub : Q_fps.coeff z' = 0 ∨ Q_fps.coeff z' = 1 := by
            dsimp [Q_fps]; rw [FPS.char_coeff]; split_ifs <;> simp
          have hsub2 : Q_fps.coeff (c :: z') = 0 ∨ Q_fps.coeff (c :: z') = 1 := by
            dsimp [Q_fps]; rw [FPS.char_coeff]; split_ifs <;> simp
          rw [hC0_cons c z']
          have himp : Q_fps.coeff (c :: z') = 1 → Q_fps.coeff z' = 1 := by
            intro hmem
            have hmemQ : c :: z' ∈ Q := by
              dsimp [Q_fps] at hmem
              rw [FPS.char_coeff] at hmem
              split_ifs at hmem with hm
              · exact Finset.mem_coe.mp hm
              · simp at hmem
            have hz'Q : z' ∈ Q := by
              rcases (hmem_Q_iff (c :: z')).mp hmemQ with ⟨s, hs, hreq⟩ | ⟨r, hr, hreq⟩ | ⟨s, hs, hreq⟩
              · cases s with
                | zero => simp at hreq
                | succ s' =>
                  rw [List.replicate_succ, List.cons.injEq] at hreq
                  rcases hreq with ⟨_, rfl⟩
                  exact (hQ_rep s').mpr (by omega)
              · cases r with
                | zero =>
                  simp only [List.replicate_zero, List.nil_append, List.singleton_append,
                    List.cons.injEq] at hreq
                  rcases hreq with ⟨_, rfl⟩
                  exact (hQ_rep g).mpr hg_lt
                | succ r' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hreq
                  rcases hreq with ⟨_, rfl⟩
                  exact (hQ_mixed1 r').mpr (by omega)
              · cases s with
                | zero =>
                  simp only [List.replicate_zero, List.nil_append, List.singleton_append,
                    List.cons.injEq] at hreq
                  rcases hreq with ⟨_, rfl⟩
                  exact (hQ_rep j).mpr hj_lt
                | succ s' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hreq
                  rcases hreq with ⟨_, rfl⟩
                  exact (hQ_mixed2 s').mpr (by omega)
            dsimp [Q_fps]
            rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hz'Q)]
          constructor
          · rcases hsub with h0 | h1 <;> rcases hsub2 with h0' | h1'
            · left; omega
            · exfalso; have := himp h1'; omega
            · right; omega
            · left; omega
          · intro _
            exact ⟨hle, List.cons_ne_nil c z'⟩
  have hC0_u : C0_fps.coeff u = 1 := by
    cases i with
    | zero =>
      dsimp [u]
      rw [hC0_cons β (List.replicate g a)]
      have h1 : Q_fps.coeff (List.replicate g a) = 1 := by
        dsimp [Q_fps]; rw [FPS.char_coeff_mem (Finset.mem_coe.mpr ((hQ_rep g).mpr hg_lt))]
      have h2 : Q_fps.coeff (β :: List.replicate g a) = 0 := by
        dsimp [Q_fps]
        rw [FPS.char_coeff_not_mem]
        intro hmem
        have hmem' : List.replicate 0 a ++ [β] ++ List.replicate g a ∈ Q := by simpa using hmem
        rw [hQ_mixed1 0] at hmem'
        omega
      rw [h1, h2, sub_zero]
    | succ i' =>
      dsimp [u]
      rw [List.replicate_succ, List.cons_append, List.cons_append,
        hC0_cons a (List.replicate i' a ++ [β] ++ List.replicate g a)]
      have h1 : Q_fps.coeff (List.replicate i' a ++ [β] ++ List.replicate g a) = 1 := by
        dsimp [Q_fps]
        rw [FPS.char_coeff_mem (Finset.mem_coe.mpr ((hQ_mixed1 i').mpr (by omega)))]
      have h2 : Q_fps.coeff (a :: (List.replicate i' a ++ [β] ++ List.replicate g a)) = 0 := by
        dsimp [Q_fps]
        rw [FPS.char_coeff_not_mem]
        intro hmem
        have hmem' : List.replicate (i' + 1) a ++ [β] ++ List.replicate g a ∈ Q := by
          simpa [List.replicate_succ, List.append_assoc] using hmem
        rw [hQ_mixed1 (i' + 1)] at hmem'
        omega
      rw [h1, h2, sub_zero]
  have hC0_v : C0_fps.coeff v = 1 := by
    change C0_fps.coeff (δ :: (List.replicate h a ++ [γ] ++ List.replicate j a)) = 1
    rw [hC0_cons δ (List.replicate h a ++ [γ] ++ List.replicate j a)]
    have h1 : Q_fps.coeff (List.replicate h a ++ [γ] ++ List.replicate j a) = 1 := by
      dsimp [Q_fps]
      rw [FPS.char_coeff_mem (Finset.mem_coe.mpr ((hQ_mixed2 h).mpr (by omega)))]
    have h2 : Q_fps.coeff (δ :: (List.replicate h a ++ [γ] ++ List.replicate j a)) = 0 :=
      coeff_eq_zero_of_nonADeg_lt a (FPS.isPoly_char_of_finite Q.finite_toSet)
        (lt_of_le_of_lt hQ_deg' (by simp [hδ, hγ]))
    rw [h1, h2, sub_zero]
  have hC0_ux_zero : ∀ x : List A, x ≠ [] → C0_fps.coeff x = 1 → C0_fps.coeff (u ++ x) = 0 := by
    intro x hx_ne hx1
    by_contra hnz
    have hux1 : C0_fps.coeff (u ++ x) = 1 := (hC0_char (u ++ x)).1.resolve_left hnz
    have hux_le2 : nonACount a (u ++ x) ≤ 2 := ((hC0_char (u ++ x)).2 hux1).1
    have hbu : nonACount a u = 1 := by simp [u, hβ]
    have hbx_le1 : nonACount a x ≤ 1 := by
      rw [nonACount_append, hbu] at hux_le2
      omega
    have hux_eq : ∀ c' ux', u ++ x = c' :: ux' → Q_fps.coeff ux' = 1 := by
      intro c' ux' hcc
      rw [hcc, hC0_cons] at hux1
      have hq1 : Q_fps.coeff ux' = 0 ∨ Q_fps.coeff ux' = 1 := by
        dsimp [Q_fps]; rw [FPS.char_coeff]; split_ifs <;> simp
      have hq2 : Q_fps.coeff (c' :: ux') = 0 ∨ Q_fps.coeff (c' :: ux') = 1 := by
        dsimp [Q_fps]; rw [FPS.char_coeff]; split_ifs <;> simp
      omega
    cases hux_case : u ++ x with
    | nil => simp [u] at hux_case
    | cons c' ux' =>
      have hux'Q : ux' ∈ Q := by
        have hq := hux_eq c' ux' hux_case
        dsimp [Q_fps] at hq
        rw [FPS.char_coeff] at hq
        split_ifs at hq with hm
        · exact Finset.mem_coe.mp hm
        · simp at hq
      have hbx01 : nonACount a x = 0 ∨ nonACount a x = 1 := by omega
      rcases hbx01 with hx0 | hx1_cnt
      · obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a x).mp hx0
        cases k with
        | zero => exact hx_ne rfl
        | succ k' =>
          rw [List.replicate_succ, hC0_cons a (List.replicate k' a)] at hx1
          have hkn : k' + 1 = n := by
            have hq1 : Q_fps.coeff (List.replicate k' a) = if k' < n then 1 else 0 := by
              dsimp [Q_fps]; rw [FPS.char_coeff, Finset.mem_coe, hQ_rep]; split_ifs <;> simp
            have hq2 : Q_fps.coeff (a :: List.replicate k' a) = if k' + 1 < n then 1 else 0 := by
              dsimp [Q_fps]
              rw [show a :: List.replicate k' a = List.replicate (k' + 1) a from (List.replicate_succ).symm,
                FPS.char_coeff, Finset.mem_coe, hQ_rep]
              split_ifs <;> simp
            rw [hq1, hq2] at hx1
            split_ifs at hx1 <;> omega
          rcases (hmem_Q_iff ux').mp hux'Q with ⟨s, hs, hsq⟩ | ⟨r, hr, hrq⟩ | ⟨s, hs, hsq⟩
          · have h1 := congrArg List.length hux_case
            have h2 := congrArg List.length hsq
            simp only [List.length_cons, List.length_replicate, List.length_append] at h1 h2
            simp [u] at h1
            omega
          · have h1 := congrArg List.length hux_case
            have h2 := congrArg List.length hrq
            simp only [List.length_cons, List.length_append, List.length_replicate,
              List.length_nil] at h1 h2
            simp [u] at h1
            omega
          · have hux_rep : u ++ List.replicate (k' + 1) a =
                [c'] ++ List.replicate s a ++ [γ] ++ List.replicate j a := by
              rw [hux_case, hsq]; simp [List.append_assoc]
            have hca : c' = a ∨ c' ≠ a := em _
            rcases hca with hc'_eq | hca_ne
            · have hux_rep' : List.replicate i a ++ [β] ++ List.replicate (g + (k' + 1)) a =
                  List.replicate (s + 1) a ++ [γ] ++ List.replicate j a := by
                simpa [u, hc'_eq, List.replicate_add, List.replicate_succ, List.append_assoc] using hux_rep
              obtain ⟨_, hbg, htail⟩ := replicate_append_marker_inj hβ hγ hux_rep'
              have hlen := congrArg List.length htail
              simp only [List.length_replicate] at hlen
              omega
            · have hux_rep' : List.replicate i a ++ [β] ++ List.replicate (g + (k' + 1)) a =
                  List.replicate 0 a ++ [c'] ++ (List.replicate s a ++ [γ] ++ List.replicate j a) := by
                simpa [u, List.replicate_add, List.append_assoc] using hux_rep
              obtain ⟨_, _, htail⟩ := replicate_append_marker_inj hβ hca_ne hux_rep'
              have hmem : γ ∈ List.replicate (g + (k' + 1)) a := by rw [htail]; simp
              exact hγ (List.mem_replicate.mp hmem).2
      · obtain ⟨p, η, q, hη, rfl⟩ := (nonACount_eq_one_iff a x).mp hx1_cnt
        have hux_b : nonACount a (u ++ (List.replicate p a ++ [η] ++ List.replicate q a)) = 2 := by
          simp [u, hβ, hη]
        have hux'_le1 : nonACount a ux' ≤ 1 := by
          by_contra hgt
          have : Q_fps.coeff ux' = 0 :=
            coeff_eq_zero_of_nonADeg_lt a (FPS.isPoly_char_of_finite Q.finite_toSet)
              (lt_of_le_of_lt hQ_deg' (by omega))
          dsimp [Q_fps] at this
          rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hux'Q)] at this
          omega
        have hc'_ne : c' ≠ a := by
          intro hc_eq
          rw [hc_eq] at hux_case
          have := congrArg (nonACount a) hux_case
          simp only [hux_b] at this
          rw [nonACount_cons, ite_eq_left rfl] at this
          omega
        have hu_nil : i = 0 ∧ c' = β := by
          cases i with
          | zero =>
            simp only [u, List.replicate_zero, List.nil_append, List.append_assoc,
              List.singleton_append] at hux_case
            exact ⟨rfl, (List.cons.inj hux_case).1.symm⟩
          | succ i' =>
            simp only [u, List.replicate_succ, List.cons_append, List.cons.injEq] at hux_case
            exact absurd hux_case.1 hc'_ne.symm
        rcases hu_nil with ⟨hi0, hc'⟩
        subst hi0
        have hux'_eq : ux' = List.replicate (g + p) a ++ [η] ++ List.replicate q a := by
          have h1 : β :: (List.replicate g a ++ (List.replicate p a ++ [η] ++ List.replicate q a)) =
              β :: ux' := by
            simpa [u, List.append_assoc, hc'] using hux_case
          have h2 := (List.cons.inj h1).2
          rw [← List.append_assoc (List.replicate g a) (List.replicate p a ++ [η]) (List.replicate q a),
            ← List.append_assoc (List.replicate g a) (List.replicate p a) [η],
            ← List.replicate_add] at h2
          exact h2.symm
        rw [hux'_eq] at hux'Q
        rcases (hmem_Q_iff _).mp hux'Q with ⟨s, _, heq⟩ | ⟨r, hr, _⟩ | ⟨_, _, heq⟩
        · have hm : η ∈ List.replicate s a := by rw [← heq]; simp
          exact hη (List.mem_replicate.mp hm).2
        · omega
        · obtain ⟨_, hηγ, hq_eq⟩ := replicate_append_marker_inj hη hγ heq
          have hq_eq' : q = j := by
            have := congrArg List.length hq_eq
            simpa using this
          rw [hηγ, hq_eq'] at hx1
          cases p with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.singleton_append] at hx1
            rw [hC0_cons γ (List.replicate j a)] at hx1
            have h1 : Q_fps.coeff (List.replicate j a) = 1 := by
              dsimp [Q_fps]; rw [FPS.char_coeff_mem (Finset.mem_coe.mpr ((hQ_rep j).mpr hj_lt))]
            have h2 : Q_fps.coeff (γ :: List.replicate j a) = 1 := by
              dsimp [Q_fps]; rw [FPS.char_coeff_mem (Finset.mem_coe.mpr (by
                have : List.replicate 0 a ++ [γ] ++ List.replicate j a ∈ Q := (hQ_mixed2 0).mpr (by omega)
                simpa using this))]
            rw [h1, h2, sub_self] at hx1
            omega
          | succ p' =>
            rw [List.replicate_succ, List.cons_append, List.cons_append,
              hC0_cons a (List.replicate p' a ++ [γ] ++ List.replicate j a)] at hx1
            have h1 : Q_fps.coeff (List.replicate p' a ++ [γ] ++ List.replicate j a) = 1 := by
              dsimp [Q_fps]
              rw [FPS.char_coeff_mem (Finset.mem_coe.mpr ((hQ_mixed2 p').mpr (by omega)))]
            have h2 : Q_fps.coeff (a :: (List.replicate p' a ++ [γ] ++ List.replicate j a)) = 1 := by
              dsimp [Q_fps]
              rw [FPS.char_coeff_mem (Finset.mem_coe.mpr (by
                have hmem := (hQ_mixed2 (p' + 1)).mpr (by omega)
                simpa [List.replicate_succ, List.append_assoc] using hmem))]
            rw [h1, h2, sub_self] at hx1
            omega
  let P_fps : FPS A ℤ := FPS.char (P : Set (List A))
  let F : FPS A ℤ := 1 + P_fps * (FPS.alpha A - 1) * Q_fps
  have hP_split : P_fps = 1 + FPS.single u 1 := by
    ext z
    change (FPS.char (P : Set (List A))).coeff z = (1 + FPS.single u (1 : ℤ) : FPS A ℤ).coeff z
    dsimp [P]
    rw [FPS.char_coeff]
    have hu_ne : u ≠ [] := by simp [u]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hz0 : z = []
    · subst hz0; simp [hu_ne.symm]
    · by_cases hzu : z = u
      · subst hzu; simp [hz0]
      · simp [hz0, hzu]
  have hF_split : F = C0_fps + FPS.single u 1 * (C0_fps - 1) := by
    dsimp [F]
    rw [hP_split, add_mul, add_mul, one_mul, mul_assoc (FPS.single u 1)]
    have h1 : C0_fps - 1 = (FPS.alpha A - 1) * Q_fps := by
      dsimp [C0_fps]; exact add_sub_cancel_left _ _
    rw [← h1]
    dsimp [C0_fps]
    rw [add_sub_cancel_left, ← add_assoc]
  have hF_coeff : ∀ z : List A,
      F.coeff z =
        C0_fps.coeff z +
          (if u <+: z then (C0_fps.coeff (z.drop u.length) - (if z = u then 1 else 0)) else 0) := by
    intro z
    rw [hF_split, add_coeff, FPS.single_mul_coeff]
    by_cases hpre : u <+: z
    · rw [ite_eq_left hpre, ite_eq_left hpre, one_mul, sub_coeff, one_coeff]
      have hnil_iff : z.drop u.length = [] ↔ z = u := by
        constructor
        · intro hd
          have h1 := List.take_append_drop u.length z
          rw [hd, List.append_nil] at h1
          have htake : z.take u.length = u := by
            rcases hpre with ⟨s, rfl⟩
            simp
          exact h1.symm.trans htake
        · rintro rfl; simp
      by_cases hzu : z = u
      · rw [ite_eq_left (hnil_iff.mpr hzu), ite_eq_left hzu]
      · rw [ite_eq_right (mt hnil_iff.mp hzu), ite_eq_right hzu]
    · rw [ite_eq_right hpre, ite_eq_right hpre, add_zero]
  refine char_completion_of_factorization a 3 n {w} P Q hP0 hQ0 ?_ ?_ ?_ ?_
  · intro z
    rw [hF_coeff z]
    by_cases hpre : u <+: z
    · rw [ite_eq_left hpre]
      by_cases hzu : z = u
      · subst hzu
        rw [ite_eq_left rfl]
        simp [hC0_u, hC0_nil]
      · rw [ite_eq_right hzu]
        have hx_ne : z.drop u.length ≠ [] := by
          intro hd
          apply hzu
          have h1 := List.take_append_drop u.length z
          rw [hd, List.append_nil] at h1
          rcases hpre with ⟨s, rfl⟩
          simpa using h1.symm
        rcases (hC0_char (z.drop u.length)).1 with h0 | h1
        · rw [h0, sub_zero, add_zero]
          exact (hC0_char z).1
        · have hux_eq : z = u ++ z.drop u.length := by
            rcases hpre with ⟨s, rfl⟩
            simp
          have hz0 : C0_fps.coeff z = 0 := by
            rw [hux_eq]
            exact hC0_ux_zero (z.drop u.length) hx_ne h1
          rw [hz0, h1, sub_zero, zero_add]
          exact Or.inr rfl
    · rw [ite_eq_right hpre, add_zero]
      exact (hC0_char z).1
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [hF_coeff w, hw_uv, ite_eq_left (List.prefix_append u v)]
    have hwu_ne : u ++ v ≠ u := by
      intro h
      have := congrArg List.length h
      simp [v] at this
    rw [ite_eq_right hwu_ne, List.drop_left, sub_zero]
    have huv0 : C0_fps.coeff (u ++ v) = 0 := hC0_ux_zero v (by simp [v]) hC0_v
    rw [huv0, hC0_v, zero_add]
  · intro z hz1
    rw [hF_coeff z] at hz1
    by_cases hpre : u <+: z
    · rw [ite_eq_left hpre] at hz1
      by_cases hzu : z = u
      · subst hzu
        simp [hC0_u, hC0_nil] at hz1
      · rw [ite_eq_right hzu] at hz1
        rcases (hC0_char (z.drop u.length)).1 with h0 | h1
        · rw [h0, sub_zero, add_zero] at hz1
          have hle2 := ((hC0_char z).2 hz1).1
          omega
        · have hle2 := ((hC0_char (z.drop u.length)).2 h1).1
          have hlen_u : nonACount a u = 1 := by simp [u, hβ]
          have hsum : nonACount a z = nonACount a u + nonACount a (z.drop u.length) := by
            conv_lhs => rw [← List.take_append_drop u.length z]
            rcases hpre with ⟨s, rfl⟩
            simp
          omega
    · rw [ite_eq_right hpre, add_zero] at hz1
      change C0_fps.coeff z = 1 at hz1
      have hle2 := ((hC0_char z).2 hz1).1
      omega
  · have hnp_not : ¬ u <+: List.replicate n a := by
      rintro ⟨s, hs⟩
      have hm : β ∈ List.replicate n a := by rw [← hs]; simp [u]
      exact hβ (List.mem_replicate.mp hm).2
    have hrep_n : List.replicate n a = a :: List.replicate (n - 1) a := by
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hn', List.replicate_succ, Nat.succ_sub_one]
    rw [hF_coeff (List.replicate n a), ite_eq_right hnp_not, add_zero, hrep_n,
      hC0_cons a (List.replicate (n - 1) a)]
    have h1 : Q_fps.coeff (List.replicate (n - 1) a) = 1 := by
      dsimp [Q_fps]; rw [FPS.char_coeff_mem (Finset.mem_coe.mpr ((hQ_rep (n - 1)).mpr (by omega)))]
    have h2 : Q_fps.coeff (a :: List.replicate (n - 1) a) = 0 := by
      dsimp [Q_fps]
      rw [← hrep_n]
      rw [FPS.char_coeff_not_mem]
      rw [Finset.mem_coe, hQ_rep n]
      omega
    rw [h1, h2, sub_zero]

theorem thm_single_nonexceptional {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {w : List A} (hne : w ≠ []) (hcap : nonACount a w ≤ 3)
    (hnon : isExceptionalSingleton a w = none) :
    ∃ n, 1 ≤ n ∧ n ≤ heightBound a {w} + 1 ∧ HasCapCompletionOrder a 3 n {w} := by
  have hlt4 : nonACount a w < 4 := Nat.lt_succ_of_le hcap
  interval_cases hcnt : nonACount a w
  · -- `nonACount a w = 0`: `w = a^k` (`k ≥ 1`)
    obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a w).mp hcnt
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => exact absurd rfl hne
      | succ k' => omega
    have hk_le : k ≤ heightBound a {List.replicate k a} + 1 := by
      have hmax := maxARun_le_heightBound (a := a) (Set.finite_singleton (List.replicate k a))
        (Set.mem_singleton _)
      rw [maxARun_replicate_self] at hmax
      omega
    refine ⟨k, hk1, hk_le, ?_⟩
    let P : Finset (List A) := {[]}
    let Q : Finset (List A) := (Finset.range k).image fun s => List.replicate s a
    have hP0 : [] ∈ P := Finset.mem_singleton_self []
    have hQ0 : [] ∈ Q := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hP_char : (FPS.char (P : Set (List A)) : FPS A ℤ) = 1 := by
      ext z; by_cases hz : z = [] <;> simp [P, hz]
    let Q_fps : FPS A ℤ := FPS.char (Q : Set (List A))
    have hQ_mem : ∀ s : ℕ, List.replicate s a ∈ Q ↔ s < k := fun s => by
      simp only [Q, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨s', hs', heq⟩
        have hl := congrArg List.length heq; simp at hl; omega
      · intro hs; exact ⟨s, hs, rfl⟩
    have hF_coeff : ∀ z : List A,
        (1 + (FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) * Q_fps).coeff z =
          if z = List.replicate k a then 1
          else match z with
            | c :: z' => if c ≠ a ∧ ∃ s < k, z' = List.replicate s a then 1 else 0
            | [] => 0 := by
      intro z
      rw [hP_char, one_mul]
      cases z with
      | nil =>
        rw [add_coeff, one_coeff_nil, mul_coeff_nil, sub_coeff, FPS.alpha_coeff_nil,
          one_coeff_nil, zero_sub, FPS.char_coeff_mem (Finset.mem_coe.mpr hQ0)]
        have hk0 : ([] : List A) ≠ List.replicate k a := Ne.symm hne
        simp [hk0]
      | cons c z' =>
        rw [add_coeff, one_coeff_cons, zero_add, alpha_sub_one_mul_coeff_cons]
        by_cases hca : c = a
        · subst hca
          have hne_c : ¬ (c ≠ c ∧ ∃ s < k, z' = List.replicate s c) := fun h => h.1 rfl
          dsimp only
          rw [ite_eq_right hne_c]
          by_cases hz'0 : nonACount c z' = 0
          · obtain ⟨s, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate c z').mp hz'0
            have h1 : Q_fps.coeff (List.replicate s c) = if s < k then 1 else 0 := by
              dsimp [Q_fps]; rw [FPS.char_coeff, Finset.mem_coe, hQ_mem]; split_ifs <;> simp
            have h2 : Q_fps.coeff (c :: List.replicate s c) = if s + 1 < k then 1 else 0 := by
              dsimp [Q_fps]
              rw [show c :: List.replicate s c = List.replicate (s + 1) c from (List.replicate_succ).symm,
                FPS.char_coeff, Finset.mem_coe, hQ_mem]
              split_ifs <;> simp
            rw [h1, h2]
            have hrep_eq : c :: List.replicate s c = List.replicate k c ↔ s + 1 = k := by
              rw [← List.replicate_succ]
              constructor
              · intro heq; have := congrArg List.length heq; simp at this; exact this
              · intro heq; rw [heq]
            by_cases hsk : s + 1 = k
            · rw [ite_eq_left (hrep_eq.mpr hsk)]; split_ifs <;> omega
            · rw [ite_eq_right (mt hrep_eq.mp hsk)]; split_ifs <;> omega
          · have hq1 : Q_fps.coeff z' = 0 := by
              dsimp [Q_fps]; rw [FPS.char_coeff_not_mem]
              intro hm; rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨s, _, rfl⟩
              simp at hz'0
            have hq2 : Q_fps.coeff (c :: z') = 0 := by
              dsimp [Q_fps]; rw [FPS.char_coeff_not_mem]
              intro hm; rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨s, _, heq⟩
              have h0 : nonACount c (c :: z') = 0 := by rw [← heq]; simp
              simp at h0; exact hz'0 h0
            have hne_rep : c :: z' ≠ List.replicate k c := by
              intro heq
              have h0 : nonACount c (c :: z') = 0 := by rw [heq]; simp
              simp at h0; exact hz'0 h0
            rw [hq1, hq2, sub_self, ite_eq_right hne_rep]
        · have hne_rep : c :: z' ≠ List.replicate k a := by
            intro heq
            have hm : c ∈ List.replicate k a := by rw [← heq]; simp
            exact hca (List.mem_replicate.mp hm).2
          dsimp only
          rw [ite_eq_right hne_rep]
          have hq2 : Q_fps.coeff (c :: z') = 0 := by
            dsimp [Q_fps]; rw [FPS.char_coeff_not_mem]
            intro hm; rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨s, _, heq⟩
            have hm2 : c ∈ List.replicate s a := by rw [heq]; simp
            exact hca (List.mem_replicate.mp hm2).2
          rw [hq2, sub_zero]
          by_cases hz'0 : nonACount a z' = 0
          · obtain ⟨s, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a z').mp hz'0
            have h1 : Q_fps.coeff (List.replicate s a) = if s < k then 1 else 0 := by
              dsimp [Q_fps]; rw [FPS.char_coeff, Finset.mem_coe, hQ_mem]; split_ifs <;> simp
            rw [h1]
            by_cases hsk : s < k
            · simp [hca, hsk]
            · simp [hsk]
          · have hq1 : Q_fps.coeff z' = 0 := by
              dsimp [Q_fps]; rw [FPS.char_coeff_not_mem]
              intro hm; rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨s, _, rfl⟩
              simp at hz'0
            rw [hq1]
            have hnot : ¬ (c ≠ a ∧ ∃ s < k, z' = List.replicate s a) := by
              rintro ⟨_, s, _, rfl⟩; simp at hz'0
            rw [ite_eq_right hnot]
    refine char_completion_of_factorization a 3 k {List.replicate k a} P Q hP0 hQ0 ?_ ?_ ?_ ?_
    · intro z; rw [hF_coeff z]; cases z <;> dsimp only <;> split_ifs <;> simp
    · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; rw [hF_coeff, ite_eq_left rfl]
    · intro z hz1
      rw [hF_coeff z] at hz1
      by_cases hzr : z = List.replicate k a
      · subst hzr; simp
      · rw [ite_eq_right hzr] at hz1
        cases z with
        | nil => simp at hz1
        | cons c z' =>
          dsimp only at hz1
          split_ifs at hz1 with hc
          · rcases hc with ⟨hc_ne, s, _, rfl⟩
            simp [hc_ne]
          · simp at hz1
    · rw [hF_coeff, ite_eq_left rfl]
  · -- `nonACount a w = 1`: `w = a^i β a^j`
    obtain ⟨i, β, j, hβ, rfl⟩ := (nonACount_eq_one_iff a w).mp hcnt
    have hi_le : i ≤ maxARun a (List.replicate i a ++ [β] ++ List.replicate j a) :=
      le_maxARun_of_replicate_isInfix ⟨[], [β] ++ List.replicate j a, by simp [List.append_assoc]⟩
    have hmax := maxARun_le_heightBound (a := a)
      (Set.finite_singleton (List.replicate i a ++ [β] ++ List.replicate j a)) (Set.mem_singleton _)
    refine ⟨i + 1, by omega, by omega, ?_⟩
    refine prefix_tree_from_leading_run a 3 i hβ (List.replicate j a)
      (List.replicate i a ++ [β] ++ List.replicate j a) rfl ?_
    intro m hm
    have hm_le : nonACount a ((List.replicate i a ++ [β] ++ List.replicate j a).take m) ≤ 1 := by
      have h1 : nonACount a ((List.replicate i a ++ [β] ++ List.replicate j a).take m) +
          nonACount a ((List.replicate i a ++ [β] ++ List.replicate j a).drop m) =
          nonACount a (List.replicate i a ++ [β] ++ List.replicate j a) := by
        rw [← nonACount_append, List.take_append_drop]
      have h2 : nonACount a (List.replicate i a ++ [β] ++ List.replicate j a) = 1 := by simp [hβ]
      omega
    omega
  · -- `nonACount a w = 2`: `w = a^i β a^k γ a^j`
    obtain ⟨i, β, k, γ, j, hβ, hγ, rfl⟩ := (nonACount_eq_two_iff a w).mp hcnt
    have hi_le : i ≤ maxARun a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) :=
      le_maxARun_of_replicate_isInfix ⟨[], [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a, by simp [List.append_assoc]⟩
    have hmax := maxARun_le_heightBound (a := a)
      (Set.finite_singleton (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a))
      (Set.mem_singleton _)
    refine ⟨i + 1, by omega, by omega, ?_⟩
    refine prefix_tree_from_leading_run a 3 i hβ (List.replicate k a ++ [γ] ++ List.replicate j a)
      (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a)
      (by simp [List.append_assoc]) ?_
    intro m hm
    have hm_le : nonACount a ((List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a).take m) ≤ 2 := by
      have h1 : nonACount a ((List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a).take m) +
          nonACount a ((List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a).drop m) =
          nonACount a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) := by
        rw [← nonACount_append, List.take_append_drop]
      have h2 : nonACount a (List.replicate i a ++ [β] ++ List.replicate k a ++ [γ] ++ List.replicate j a) = 2 := by
        simp [hβ, hγ]
      omega
    omega
  · -- `nonACount a w = 3`: `w = a^i β a^g δ a^h γ a^j`
    obtain ⟨i, β, g, δ, h, γ, j, hβ, hδ, hγ, rfl⟩ := (nonACount_eq_three_iff a w).mp hcnt
    by_cases hbg : (β, g) ≠ (γ, j)
    · exact ⟨_, nonexceptional_deg3_completion a i g h j β δ γ hβ hδ hγ hbg⟩
    · push Not at hbg
      have hβγ : β = γ := congrArg Prod.fst hbg
      have hgj : g = j := congrArg Prod.snd hbg
      subst hβγ hgj
      by_cases hhi : h ≠ i
      · let w := List.replicate i a ++ [β] ++ List.replicate g a ++ [δ] ++
          List.replicate h a ++ [β] ++ List.replicate g a
        have hw_rev : w.reverse = List.replicate g a ++ [β] ++ List.replicate h a ++ [δ] ++
            List.replicate g a ++ [β] ++ List.replicate i a := by
          simp [w, List.reverse_append, List.reverse_replicate, List.append_assoc]
        have hres :=
          nonexceptional_deg3_completion a g h g i β δ β hβ hδ hβ (fun heq => hhi (congrArg Prod.snd heq))
        rcases hres with ⟨hn1, _, hord⟩
        have hw_rev_eq : List.replicate g a ++ [β] ++ List.replicate h a ++ [δ] ++
            List.replicate g a ++ [β] ++ List.replicate i a = w.reverse := hw_rev.symm
        have hH_rev : heightBound a {w.reverse} = heightBound a {w} := by
          have : ({w.reverse} : Set (List A)) = List.reverse '' {w} := by simp
          rw [this, heightBound_reverse]
        rw [hw_rev_eq, hH_rev] at hn1 hord
        refine ⟨heightBound a {w} + 1, hn1, le_rfl, ?_⟩
        have himg : ({w.reverse} : Set (List A)) = List.reverse '' {w} := by simp
        rw [himg, hasCapCompletionOrder_reverse] at hord
        exact hord
      · push Not at hhi
        subst h
        have hi0_or : i = 0 ∨ g = 0 := by
          by_contra hboth
          have hi1 : 1 ≤ i := by omega
          have hg1 : 1 ≤ g := by omega
          have hsome := (isExceptionalSingleton_eq_some_iff a _ i g).mpr ⟨β, δ, hβ, hδ, hi1, hg1, rfl⟩
          rw [hnon] at hsome
          cases hsome
        rcases hi0_or with rfl | rfl
        · let w := List.replicate 0 a ++ [β] ++ List.replicate g a ++ [δ] ++
            List.replicate 0 a ++ [β] ++ List.replicate g a
          have hw_rev : w.reverse =
              List.replicate g a ++ [β] ++ (List.replicate 0 a ++ [δ] ++ List.replicate g a ++ [β]) := by
            simp [w, List.reverse_append, List.reverse_replicate, List.append_assoc]
          have hw_rev_ne : w.reverse ≠ [] := by rw [hw_rev]; simp
          have hlast_rev : w.reverse.getLast hw_rev_ne ≠ a := by
            have : w.reverse =
                (List.replicate g a ++ [β] ++ List.replicate 0 a ++ [δ] ++ List.replicate g a) ++ [β] := by
              simpa [List.append_assoc] using hw_rev
            simp_rw [this, List.getLast_concat]
            exact hβ
          have hg_le : g ≤ maxARun a w.reverse :=
            le_maxARun_of_replicate_isInfix ⟨[], [β] ++ List.replicate 0 a ++ [δ] ++ List.replicate g a ++ [β],
              by simpa [List.append_assoc] using hw_rev.symm⟩
          have hmax := maxARun_le_heightBound (a := a) (Set.finite_singleton w.reverse) (Set.mem_singleton _)
          have hH_rev : heightBound a {w.reverse} = heightBound a {w} := by
            have : ({w.reverse} : Set (List A)) = List.reverse '' {w} := by simp
            rw [this, heightBound_reverse]
          have hord_rev : HasCapCompletionOrder a 3 (g + 1) {w.reverse} := by
            refine prefix_tree_from_leading_run a 3 g hβ _ w.reverse hw_rev ?_
            intro m hm
            have hle := nonACount_take_lt_of_last_ne a hw_rev_ne hlast_rev hm
            have hcnt_rev : nonACount a w.reverse = 3 := by
              rw [nonACount_reverse]; simp [w, hβ, hδ]
            omega
          have himg : ({w.reverse} : Set (List A)) = List.reverse '' {w} := by simp
          rw [himg, hasCapCompletionOrder_reverse] at hord_rev
          rw [hH_rev] at hmax
          dsimp only [w] at hg_le hmax
          exact ⟨g + 1, by omega, by omega, hord_rev⟩
        · let w := List.replicate i a ++ [β] ++ List.replicate 0 a ++ [δ] ++
            List.replicate i a ++ [β] ++ List.replicate 0 a
          have hw_split : w =
              List.replicate i a ++ [β] ++ (List.replicate 0 a ++ [δ] ++ List.replicate i a ++ [β]) := by
            simp [w, List.append_assoc]
          have hw_ne' : w ≠ [] := by rw [hw_split]; simp
          have hlast : w.getLast hw_ne' ≠ a := by
            have : w =
                (List.replicate i a ++ [β] ++ List.replicate 0 a ++ [δ] ++ List.replicate i a) ++ [β] := by
              simpa [List.append_assoc] using hw_split
            simp_rw [this, List.getLast_concat]
            exact hβ
          have hi_le : i ≤ maxARun a w :=
            le_maxARun_of_replicate_isInfix ⟨[], [β] ++ List.replicate 0 a ++ [δ] ++ List.replicate i a ++ [β],
              by simpa [List.append_assoc] using hw_split.symm⟩
          have hmax := maxARun_le_heightBound (a := a) (Set.finite_singleton w) (Set.mem_singleton _)
          dsimp only [w] at hi_le hmax
          refine ⟨i + 1, by omega, by omega, ?_⟩
          refine prefix_tree_from_leading_run a 3 i hβ _ w hw_split ?_
          intro m hm
          have hle := nonACount_take_lt_of_last_ne a hw_ne' hlast hm
          have hcnt_w : nonACount a w = 3 := by simp [w, hβ, hδ]
          omega

end NonexceptionalSingletons

section ExceptionalLowerBound

private theorem coeff_finset_sum_X_pow_sing (S : Finset ℕ) (t : ℕ) :
    (S.sum fun i => (X : ℤ[X]) ^ i).coeff t = if t ∈ S then 1 else 0 := by
  classical
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm (a := t)]
  rw [Finset.sum_ite_eq']

private theorem poly_coeff_mul_range_sing (p q : ℤ[X]) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) k

private theorem telescope_X_pow_sub_one_mul (n r : ℕ) (hr : r < n) (Q : ℤ[X]) (q : ℕ) :
    ∑ t ∈ Finset.range (q + 1), ((X ^ n - 1 : ℤ[X]) * Q).coeff (r + t * n) =
      -Q.coeff (r + q * n) := by
  induction q with
  | zero =>
    change ∑ t ∈ Finset.range 1, ((X ^ n - 1 : ℤ[X]) * Q).coeff (r + t * n) = -Q.coeff (r + 0 * n)
    rw [Finset.range_one, Finset.sum_singleton, zero_mul, add_zero, sub_mul, one_mul,
      Polynomial.coeff_sub]
    have h0 : ((X : ℤ[X]) ^ n * Q).coeff r = 0 := by
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [h0, zero_sub]
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, one_mul, Polynomial.coeff_sub]
    have hmul : ((X : ℤ[X]) ^ n * Q).coeff (r + (q + 1) * n) = Q.coeff (r + q * n) := by
      have hadd : r + (q + 1) * n = n + (r + q * n) := by ring
      rw [hadd, Polynomial.coeff_X_pow_mul']
      simp
    rw [hmul]
    ring

private theorem partial_res_sum_nonneg_force {n : ℕ} (hn : 1 ≤ n)
    {P₀ Q₀ : Finset ℕ} (hPQ : IsIntervalFact n P₀ Q₀)
    {Out Q_row : ℤ[X]} {c : ℤ}
    (hOut_nn : ∀ k, 0 ≤ Out.coeff k)
    (heq : Out = (P₀.sum fun p => (X : ℤ[X]) ^ p) * Polynomial.C c +
        (P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) * Q_row)
    (m : ℕ) :
    Q_row.coeff m ≤ c := by
  let Ip : ℤ[X] := P₀.sum fun p => X ^ p
  let Jp : ℤ[X] := Q₀.sum fun q => X ^ q
  have hNp : ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) * (X - 1) = X ^ n - 1 :=
    geom_sum_mul (X : ℤ[X]) n
  have hmul : Jp * Out = ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) * Polynomial.C c +
      (X ^ n - 1) * Q_row := by
    have h1 : Ip * Jp = (Finset.range n).sum fun t => (X : ℤ[X]) ^ t := hPQ
    calc Jp * Out
        = Jp * (Ip * Polynomial.C c + Ip * (X - 1) * Q_row) := by rw [heq]
      _ = (Ip * Jp) * Polynomial.C c + ((Ip * Jp) * (X - 1)) * Q_row := by ring
      _ = ((Finset.range n).sum fun t => (X : ℤ[X]) ^ t) * Polynomial.C c +
            (X ^ n - 1) * Q_row := by rw [h1, hNp]
  let r := m % n
  let q := m / n
  have hr : r < n := Nat.mod_lt m (by omega)
  have hm_eq : r + q * n = m := by
    dsimp [r, q]; rw [add_comm, mul_comm]; exact Nat.div_add_mod m n
  have hS_nn : 0 ≤ ∑ t ∈ Finset.range (q + 1), (Jp * Out).coeff (r + t * n) := by
    refine Finset.sum_nonneg fun t _ => ?_
    rw [poly_coeff_mul_range_sing]
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hOut_nn _)
    dsimp [Jp]; rw [coeff_finset_sum_X_pow_sing]; split_ifs <;> norm_num
  have hS_rhs : ∑ t ∈ Finset.range (q + 1),
      (((Finset.range n).sum fun s => (X : ℤ[X]) ^ s) * Polynomial.C c +
        (X ^ n - 1) * Q_row).coeff (r + t * n) = c - Q_row.coeff m := by
    simp only [Polynomial.coeff_add, Finset.sum_add_distrib]
    have h1 : ∑ t ∈ Finset.range (q + 1),
        (((Finset.range n).sum fun s => (X : ℤ[X]) ^ s) * Polynomial.C c).coeff (r + t * n) = c := by
      rw [Finset.sum_eq_single 0]
      · simp only [zero_mul, add_zero, Polynomial.coeff_mul_C, coeff_finset_sum_X_pow_sing,
          Finset.mem_range, hr, ↓reduceIte, one_mul]
      · intro t _ ht0
        simp only [Polynomial.coeff_mul_C, coeff_finset_sum_X_pow_sing, Finset.mem_range]
        rw [ite_eq_right]
        · simp
        · rcases t with _ | t'
          · exact absurd rfl ht0
          · nlinarith
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ q)) hnot
    have h2 : ∑ t ∈ Finset.range (q + 1), ((X ^ n - 1 : ℤ[X]) * Q_row).coeff (r + t * n) =
        -Q_row.coeff m := by
      rw [telescope_X_pow_sub_one_mul n r hr Q_row q, hm_eq]
    rw [h1, h2]
    ring
  rw [← hmul] at hS_rhs
  linarith

private theorem nonACount_eq_split_unique {A : Type*} [DecidableEq A] (a : A)
    {w : List A} {d e : ℕ} (hw : nonACount a w = d + e + 1) :
    ∃! p : List A × A × List A,
      w = p.1 ++ [p.2.1] ++ p.2.2 ∧ p.2.1 ≠ a ∧ nonACount a p.1 = d ∧ nonACount a p.2.2 = e := by
  induction w generalizing d with
  | nil => simp at hw
  | cons c w ih =>
    by_cases hca : c = a
    · subst hca
      simp only [nonACount_cons_self] at hw
      obtain ⟨⟨u', c', v'⟩, ⟨hw', hc', hu', hv'⟩, huniq⟩ := ih hw
      refine ⟨(c :: u', c', v'), ⟨by simp [hw'], hc', by simp [hu'], hv'⟩, ?_⟩
      rintro ⟨u, c₁, v⟩ ⟨huv, hc₁, hu, hv⟩
      cases u with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at huv
        exact absurd huv.1.symm hc₁
      | cons x u'' =>
        simp only [List.cons_append, List.cons.injEq] at huv
        rcases huv with ⟨rfl, htail⟩
        simp only [nonACount_cons_self] at hu
        have heq := huniq (u'', c₁, v) ⟨htail, hc₁, hu, hv⟩
        injection heq with h1 h2
        injection h2 with h21 h22
        subst h1 h21 h22
        rfl
    · simp only [nonACount_cons_of_ne hca] at hw
      cases d with
      | zero =>
        simp only [Nat.zero_add, Nat.add_right_cancel_iff] at hw
        refine ⟨([], c, w), ⟨by simp, hca, rfl, hw⟩, ?_⟩
        rintro ⟨u, c₁, v⟩ ⟨huv, hc₁, hu, hv⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, rfl⟩
          rfl
        | cons x u'' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, _⟩
          simp [hca] at hu
      | succ d' =>
        have hw' : nonACount a w = d' + e + 1 := by omega
        obtain ⟨⟨u', c', v'⟩, ⟨hw'', hc', hu', hv'⟩, huniq⟩ := ih hw'
        refine ⟨(c :: u', c', v'), ⟨by simp [hw''], hc', by simp [hu', hca], hv'⟩, ?_⟩
        rintro ⟨u, c₁, v⟩ ⟨huv, hc₁, hu, hv⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, _⟩
          simp at hu
        | cons x u'' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          rcases huv with ⟨rfl, htail⟩
          simp only [nonACount_cons_of_ne hca, Nat.add_right_cancel_iff] at hu
          have heq := huniq (u'', c₁, v) ⟨htail, hc₁, hu, hv⟩
          injection heq with h1 h2
          injection h2 with h21 h22
          subst h1 h21 h22
          rfl

private theorem nonALayer_alpha_sub_a_mul_coeff {A : Type*} [DecidableEq A] (a : A)
    (F G : FPS A ℤ) (d e : ℕ) {β : A} (hβ : β ≠ a) {u v : List A}
    (hu : nonACount a u = d) (hv : nonACount a v = e) :
    (nonALayer a F d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a G e).coeff (u ++ [β] ++ v) =
      F.coeff u * G.coeff v := by
  let w := u ++ [β] ++ v
  have hbw : nonACount a w = d + e + 1 := by simp [w, hu, hv, hβ]; omega
  have huniq := nonACount_eq_split_unique a hbw
  have hsplit : (nonALayer a F d * (FPS.alpha A - FPS.single [a] 1) * nonALayer a G e).coeff w =
      (nonALayer a F d * FPS.single [β] 1 * nonALayer a G e).coeff w +
      (nonALayer a F d * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [β] 1) *
        nonALayer a G e).coeff w := by
    rw [← add_coeff, ← add_mul, ← mul_add, add_sub_cancel]
  have htop : (nonALayer a F d * FPS.single [β] 1 * nonALayer a G e).coeff w =
      F.coeff u * G.coeff v := by
    rw [mul_coeff]
    let k : Fin (w.length + 1) := ⟨u.length + 1, by simp [w]⟩
    have hsum : (∑ i : Fin (w.length + 1),
        (nonALayer a F d * FPS.single [β] 1).coeff (w.take i) * (nonALayer a G e).coeff (w.drop i)) =
        (nonALayer a F d * FPS.single [β] 1).coeff (w.take k) * (nonALayer a G e).coeff (w.drop k) := by
      refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      rw [FPS.mul_single_coeff]
      split_ifs with hsuf
      · have htake : (w.take i).take ((w.take i).length - 1) ++ [β] = w.take i := by
          rcases hsuf with ⟨p, hp⟩
          rw [← hp]
          simp [List.length_append]
        let u' := (w.take i).take ((w.take i).length - 1)
        let v' := w.drop i
        have hw_split : w = u' ++ [β] ++ v' := by
          calc
            w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
            _ = (u' ++ [β]) ++ v' := by rw [htake]
        by_cases hbu' : nonACount a u' = d
        · by_cases hbv' : nonACount a v' = e
          · exfalso
            have hpair : (u', β, v') = (u, β, v) :=
              huniq.unique ⟨hw_split, hβ, hbu', hbv'⟩ ⟨rfl, hβ, hu, hv⟩
            have hlen_u : u'.length = u.length := congrArg (fun p => p.1.length) hpair
            have htake_len : (w.take i).length = u'.length + 1 := by
              have := congrArg List.length htake
              rw [List.length_append, List.length_singleton] at this
              exact this.symm
            have hi_le : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
            rw [List.length_take_of_le hi_le] at htake_len
            apply hi
            ext
            dsimp [k]
            omega
          · rw [nonALayer_coeff a G e (w.drop i), ite_eq_right hbv', mul_zero]
        · have hne_d : nonACount a ((w.take i).take ((w.take i).length - [β].length)) ≠ d := by
            simpa only [List.length_singleton] using hbu'
          rw [nonALayer_coeff, ite_eq_right hne_d, zero_mul, zero_mul]
      · simp
    rw [hsum]
    have hkval : (k : ℕ) = u.length + 1 := rfl
    have htake_k : w.take k = u ++ [β] := by
      dsimp [w]
      rw [hkval, List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    have hdrop_k : w.drop k = v := by
      dsimp [w]
      rw [hkval, List.drop_append_of_le_length (by simp)]
      simp
    rw [htake_k, hdrop_k, FPS.mul_single_append_coeff]
    simp [hu, hv]
  have hrest : (nonALayer a F d * ((FPS.alpha A - FPS.single [a] 1) - FPS.single [β] 1) *
      nonALayer a G e).coeff w = 0 := by
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_coeff]
    by_cases hG : (nonALayer a G e).coeff (w.drop i) = 0
    · rw [hG, mul_zero]
    · have hdrop_b : nonACount a (w.drop i) = e := by
        by_contra hne; apply hG; rw [nonALayer_coeff, ite_eq_right hne]
      have htake_b : nonACount a (w.take i) = d + 1 := by
        have hsp : nonACount a (w.take i) + nonACount a (w.drop i) = nonACount a w := by
          rw [← nonACount_append, List.take_append_drop]
        omega
      refine mul_eq_zero_of_left ?_ _
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hF : (nonALayer a F d).coeff ((w.take i).take j) = 0
      · rw [hF, zero_mul]
      · have htake_j_b : nonACount a ((w.take i).take j) = d := by
          by_contra hne; apply hF; rw [nonALayer_coeff, ite_eq_right hne]
        have hdrop_j_b : nonACount a ((w.take i).drop j) = 1 := by
          have hsp : nonACount a ((w.take i).take j) + nonACount a ((w.take i).drop j) =
              nonACount a (w.take i) := by
            rw [← nonACount_append, List.take_append_drop]
          omega
        refine mul_eq_zero_of_right _ ?_
        rcases em (((w.take i).drop j).length = 1) with hlen1 | hlen_ne1
        · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen1
          by_cases hcβ : c = β
          · subst hcβ; rw [hc]; simp [hβ]
          · by_cases hca : c = a
            · subst hca; rw [hc] at hdrop_j_b; simp at hdrop_j_b
            · exfalso
              have hw_eq' : w = (w.take i).take j ++ [c] ++ w.drop i := by
                rw [← hc, List.take_append_drop, List.take_append_drop]
              have hp1 := huniq.unique
                (y₁ := ((w.take i).take j, c, w.drop i)) (y₂ := (u, β, v))
                ⟨hw_eq', hca, htake_j_b, hdrop_b⟩
                ⟨rfl, hβ, hu, hv⟩
              exact hcβ (congrArg (fun x => x.2.1) hp1)
        · rw [sub_coeff, sub_coeff, FPS.alpha_coeff, ite_eq_right hlen_ne1]
          have hne_a : (w.take i).drop j ≠ [a] := fun h => hlen_ne1 (by rw [h]; simp)
          have hne_β : (w.take i).drop j ≠ [β] := fun h => hlen_ne1 (by rw [h]; simp)
          rw [FPS.single_coeff_of_ne hne_a, FPS.single_coeff_of_ne hne_β]
          norm_num
  rw [hsplit, htop, hrest, add_zero]

private theorem nonALayer0_mul_nonALayer_tail {A : Type*} [DecidableEq A] (a : A)
    (P_fps Q_fps : FPS A ℤ) (e : ℕ) {c : A} (hc : c ≠ a) {v_tail : List A}
    (hv_cnt : nonACount a v_tail = e) (k : ℕ) :
    (nonALayer a P_fps 0 * nonALayer a Q_fps (e + 1)).coeff (List.replicate k a ++ [c] ++ v_tail) =
      ∑ p ∈ Finset.range (k + 1),
        P_fps.coeff (List.replicate p a) * Q_fps.coeff (List.replicate (k - p) a ++ [c] ++ v_tail) := by
  let tail := [c] ++ v_tail
  let w := List.replicate k a ++ tail
  have hlen : w.length = k + tail.length := by simp [w]
  rw [List.append_assoc (List.replicate k a) [c] v_tail]
  change (nonALayer a P_fps 0 * nonALayer a Q_fps (e + 1)).coeff w = _
  rw [mul_coeff, Fin.sum_univ_eq_sum_range
    (fun p => (nonALayer a P_fps 0).coeff (w.take p) * (nonALayer a Q_fps (e + 1)).coeff (w.drop p)),
    hlen]
  have hsub : Finset.range (k + 1) ⊆ Finset.range (k + tail.length + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun p hp hnot => by
    rw [Finset.mem_range] at hp hnot
    have hgt : k + 1 ≤ p := by omega
    have hmem_c : c ∈ w.take p := by
      have hk_lt : k < p := by omega
      have hw_k : w[k]? = some c := by
        dsimp [w, tail]
        rw [List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self, List.getElem?_cons_zero]
      have htake_k : (w.take p)[k]? = some c := by
        rw [List.getElem?_take_of_lt hk_lt, hw_k]
      exact List.mem_of_getElem? htake_k
    have hnb : nonACount a (w.take p) ≠ 0 := by
      intro h0
      exact hc ((nonACount_eq_zero_iff_forall a _).mp h0 c hmem_c)
    rw [nonALayer_coeff, ite_eq_right hnb, zero_mul])]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  have hpk : p ≤ k := by omega
  have htake : w.take p = List.replicate p a := by
    dsimp [w]
    rw [List.take_append_of_le_length (by simp; omega), List.take_replicate, Nat.min_eq_left hpk]
  have hdrop : w.drop p = List.replicate (k - p) a ++ [c] ++ v_tail := by
    dsimp [w, tail]
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
    simp [List.append_assoc]
  have hcnt : nonACount a (List.replicate (k - p) a ++ [c] ++ v_tail) = e + 1 := by
    simp [hc, hv_cnt]
  rw [htake, hdrop, nonALayer_coeff, ite_eq_left (nonACount_replicate_self a p),
    nonALayer_coeff, ite_eq_left hcnt]

private theorem nonALayer0_mul_single_a_mul_nonALayer_tail {A : Type*} [DecidableEq A] (a : A)
    (P_fps Q_fps : FPS A ℤ) (e : ℕ) {c : A} (hc : c ≠ a) {v_tail : List A}
    (hv_cnt : nonACount a v_tail = e) (k : ℕ) :
    (nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps (e + 1)).coeff
        (List.replicate k a ++ [c] ++ v_tail) =
      ∑ p ∈ Finset.range k,
        P_fps.coeff (List.replicate p a) * Q_fps.coeff (List.replicate (k - 1 - p) a ++ [c] ++ v_tail) := by
  let tail := [c] ++ v_tail
  let w := List.replicate k a ++ tail
  have hlen : w.length = k + tail.length := by simp [w]
  rw [List.append_assoc (List.replicate k a) [c] v_tail]
  change (nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps (e + 1)).coeff w = _
  rw [mul_coeff]
  let f : ℕ → ℤ := fun p =>
    (nonALayer a P_fps 0 * FPS.single [a] (1 : ℤ)).coeff (w.take p) *
      (nonALayer a Q_fps (e + 1)).coeff (w.drop p)
  change ∑ i : Fin (w.length + 1), f i = _
  rw [Fin.sum_univ_eq_sum_range f, hlen]
  dsimp only [f]
  have hsub : Finset.range (k + 1) ⊆ Finset.range (k + tail.length + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun p hp hnot => by
    rw [Finset.mem_range] at hp hnot
    have hgt : k + 1 ≤ p := by omega
    have hdrop_ne : (nonALayer a P_fps 0 * FPS.single [a] (1 : ℤ)).coeff (w.take p) = 0 := by
      rw [FPS.mul_single_coeff]
      split_ifs with hsuf
      · have hk_lt : k < p := by omega
        have hmem_c : c ∈ (w.take p).take ((w.take p).length - 1) := by
          have hlen_p : p ≤ w.length := by omega
          have hlen_take : (w.take p).length = p := List.length_take_of_le hlen_p
          have hk_lt' : k < (w.take p).length - 1 := by
            by_contra hge
            have hpk1 : p = k + 1 := by omega
            subst hpk1
            have hlast : (w.take (k + 1)).getLast? = some c := by
              have ht : w.take (k + 1) = List.replicate k a ++ [c] := by
                dsimp [w, tail]
                rw [List.take_append, List.take_of_length_le (by simp)]
                simp
              rw [ht, List.getLast?_append_of_ne_nil _ (by simp)]
              simp
            rcases hsuf with ⟨pref, hpref⟩
            have hlast2 : (w.take (k + 1)).getLast? = some a := by
              rw [← hpref, List.getLast?_append_of_ne_nil _ (by simp)]
              simp
            rw [hlast] at hlast2
            exact hc (Option.some.inj hlast2)
          have hget : ((w.take p).take ((w.take p).length - 1))[k]? = some c := by
            rw [List.getElem?_take_of_lt hk_lt', List.getElem?_take_of_lt hk_lt]
            dsimp [w, tail]
            rw [List.getElem?_append_right (by simp),
              List.length_replicate, Nat.sub_self, List.getElem?_cons_zero]
          exact List.mem_of_getElem? hget
        have hnb : nonACount a ((w.take p).take ((w.take p).length - [a].length)) ≠ 0 := by
          intro h0
          simp only [List.length_singleton] at h0
          exact hc ((nonACount_eq_zero_iff_forall a _).mp h0 c hmem_c)
        rw [nonALayer_coeff, ite_eq_right hnb, zero_mul]
      · rfl
    rw [hdrop_ne, zero_mul])]
  cases k with
  | zero =>
    rw [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty]
    have htake0 : w.take 0 = [] := rfl
    rw [htake0, FPS.mul_single_coeff, ite_eq_right (by simp), zero_mul]
  | succ k' =>
    rw [Finset.sum_range_succ']
    have h0 : (nonALayer a P_fps 0 * FPS.single [a] (1 : ℤ)).coeff (w.take 0) *
        (nonALayer a Q_fps (e + 1)).coeff (w.drop 0) = 0 := by
      have htake0 : w.take 0 = [] := rfl
      rw [htake0, FPS.mul_single_coeff, ite_eq_right (by simp), zero_mul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    have hpk : p + 1 ≤ k' + 1 := by omega
    have htake : w.take (p + 1) = List.replicate p a ++ [a] := by
      dsimp [w]
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        Nat.min_eq_left hpk, List.replicate_succ']
    have hdrop : w.drop (p + 1) = List.replicate (k' - p) a ++ [c] ++ v_tail := by
      dsimp [w, tail]
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
      simp [List.append_assoc, show k' + 1 - (p + 1) = k' - p by omega]
    have hcnt : nonACount a (List.replicate (k' - p) a ++ [c] ++ v_tail) = e + 1 := by
      simp [hc, hv_cnt]
    rw [htake, hdrop, FPS.mul_single_append_coeff, mul_one, nonALayer_coeff,
      ite_eq_left (nonACount_replicate_self a p), nonALayer_coeff, ite_eq_left hcnt]
    simp

open Classical in
private theorem unary_left_shift_row_eq {A : Type*} [Fintype A] [DecidableEq A] {a : A}
    {C : Set (List A)} (cf : CubicFactorization A a C)
    (hd0 : nonADeg a (FPS.char (cf.P : Set (List A))) = 0)
    {e : ℕ} {c : A} (hc : c ≠ a) {v_tail : List A}
    (hv_cnt : nonACount a v_tail = e) :
    let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
    let tail := [c] ++ v_tail
    let Out : ℤ[X] := ∑ k ∈ Finset.range (FPS.deg (FPS.char C : FPS A ℤ) + 1),
      if List.replicate k a ++ tail ∈ C then (X : ℤ[X]) ^ k else 0
    let Q_row : ℤ[X] := ∑ m ∈ Finset.range (FPS.deg Q_fps + 1),
      if List.replicate m a ++ tail ∈ cf.Q then (X : ℤ[X]) ^ m else 0
    (∀ k : ℕ, 0 ≤ Out.coeff k) ∧
    (∀ m : ℕ, Q_row.coeff m = if List.replicate m a ++ tail ∈ cf.Q then 1 else 0) ∧
    Out = (cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * Polynomial.C (Q_fps.coeff v_tail) +
      (cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) * Q_row := by
  classical
  intro Q_fps tail Out Q_row
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  have hOut_coeff : ∀ k : ℕ,
      Out.coeff k = if List.replicate k a ++ tail ∈ C then 1 else 0 := fun k => by
    dsimp [Out]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < FPS.deg (FPS.char C : FPS A ℤ) + 1
    · rw [Finset.sum_eq_single k]
      · split_ifs <;> simp
      · intro m _ hm; split_ifs <;> simp [Ne.symm hm]
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    · have hnot_mem : List.replicate k a ++ tail ∉ C := by
        intro hm
        have hne : (FPS.char C : FPS A ℤ).coeff (List.replicate k a ++ tail) ≠ 0 := by
          rw [FPS.char_coeff_mem hm]; exact one_ne_zero
        have hdeg : FPS.deg (FPS.char C : FPS A ℤ) < (List.replicate k a ++ tail).length := by
          simp; omega
        exact hne (FPS.coeff_eq_zero_of_deg_lt (FPS.isPoly_char_of_finite cf.finite) hdeg)
      rw [ite_eq_right hnot_mem, Finset.sum_eq_zero]
      intro m hm; rw [Finset.mem_range] at hm; split_ifs <;> simp [show k ≠ m by omega]
  have hQ_row_coeff : ∀ m : ℕ,
      Q_row.coeff m = if List.replicate m a ++ tail ∈ cf.Q then 1 else 0 := fun m => by
    dsimp [Q_row]
    rw [Polynomial.finsetSum_coeff]
    by_cases hm : m < FPS.deg Q_fps + 1
    · rw [Finset.sum_eq_single m]
      · split_ifs <;> simp
      · intro r _ hr; split_ifs <;> simp [Ne.symm hr]
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    · have hnot_mem : List.replicate m a ++ tail ∉ cf.Q := by
        intro hmem
        have hne : Q_fps.coeff (List.replicate m a ++ tail) ≠ 0 := by
          dsimp [Q_fps]; rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hmem)]; exact one_ne_zero
        have hdeg : FPS.deg Q_fps < (List.replicate m a ++ tail).length := by simp; omega
        exact hne (FPS.coeff_eq_zero_of_deg_lt cf.isPoly_Q hdeg)
      rw [ite_eq_right hnot_mem, Finset.sum_eq_zero]
      intro r hr; rw [Finset.mem_range] at hr; split_ifs <;> simp [show m ≠ r by omega]
  refine ⟨fun k => by rw [hOut_coeff]; split_ifs <;> norm_num, hQ_row_coeff, ?_⟩
  have hC_lay : nonALayer a (FPS.char C : FPS A ℤ) (e + 1) =
      nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps e +
      nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps (e + 1) := by
    have hP_pos : ∀ r, 0 < r → nonALayer a P_fps r = 0 := fun r hr =>
      nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
    have hPA_eq : ∀ r, nonALayer a (P_fps * (FPS.alpha A - 1)) r =
        nonALayer a P_fps 0 * nonALayer a (FPS.alpha A - 1) r := fun r => by
      rw [nonALayer_mul, Finset.sum_range_succ', Finset.sum_eq_zero (fun i hi => by
        rw [Finset.mem_range] at hi; rw [hP_pos (i + 1) (by omega), zero_mul]),
        zero_add, Nat.sub_zero]
    have hsub : nonALayer a (FPS.char C : FPS A ℤ) (e + 1) =
        nonALayer a (FPS.char C - 1 : FPS A ℤ) (e + 1) := by
      rw [nonALayer_sub, nonALayer_one_pos a (by omega), sub_zero]
    rw [hsub, cf.factor_eq]
    change nonALayer a (P_fps * (FPS.alpha A - 1) * Q_fps) (e + 1) = _
    rw [nonALayer_mul, Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ i ∈ Finset.range e,
        nonALayer a (P_fps * (FPS.alpha A - 1)) (i + 2) * nonALayer a Q_fps (e + 1 - (i + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hPA_eq (i + 2), nonALayer_alpha_sub_one_gt_one a (by omega), mul_zero, zero_mul]
    rw [hrest, zero_add]
    have h0_eq : e + 1 - 0 = e + 1 := by omega
    have h1_eq : e + 1 - 1 = e := by omega
    rw [h0_eq, h1_eq, hPA_eq 0, hPA_eq 1, nonALayer_alpha_sub_one_zero,
      nonALayer_alpha_sub_one_one]
  ext k
  rw [hOut_coeff, Polynomial.coeff_add, Polynomial.coeff_mul_C, coeff_finset_sum_X_pow_sing]
  let w := List.replicate k a ++ tail
  have hw_eq : w = List.replicate k a ++ [c] ++ v_tail := by simp [w, tail, List.append_assoc]
  have hbw : nonACount a w = e + 1 := by rw [hw_eq]; simp [hc, hv_cnt]
  have hCw : (if w ∈ C then (1 : ℤ) else 0) = (nonALayer a (FPS.char C : FPS A ℤ) (e + 1)).coeff w := by
    rw [nonALayer_coeff, ite_eq_left hbw, FPS.char_coeff]
  rw [hCw, hC_lay, add_coeff]
  have ht1 : (nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps e).coeff w =
      (if k ∈ cf.P₀ then 1 else 0) * Q_fps.coeff v_tail := by
    rw [hw_eq, nonALayer_alpha_sub_a_mul_coeff a P_fps Q_fps 0 e hc
      (nonACount_replicate_self a k) hv_cnt]
    dsimp [P_fps]
    simp only [FPS.char_coeff, Finset.mem_coe, cf.hP₀_iff]
  have ht2 : (nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps (e + 1)).coeff w =
      ((cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) * Q_row).coeff k := by
    have hsplit : nonALayer a P_fps 0 * (FPS.single [a] 1 - 1) * nonALayer a Q_fps (e + 1) =
        nonALayer a P_fps 0 * FPS.single [a] 1 * nonALayer a Q_fps (e + 1) -
        nonALayer a P_fps 0 * nonALayer a Q_fps (e + 1) := by
      rw [mul_sub, mul_one, sub_mul]
    rw [hsplit, sub_coeff, hw_eq,
      nonALayer0_mul_single_a_mul_nonALayer_tail a P_fps Q_fps e hc hv_cnt k,
      nonALayer0_mul_nonALayer_tail a P_fps Q_fps e hc hv_cnt k]
    have hP0Q : ((cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * Q_row).coeff k =
        ∑ p ∈ Finset.range (k + 1),
          P_fps.coeff (List.replicate p a) * Q_fps.coeff (List.replicate (k - p) a ++ [c] ++ v_tail) := by
      rw [poly_coeff_mul_range_sing]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_finset_sum_X_pow_sing, hQ_row_coeff]
      dsimp [P_fps, Q_fps]
      simp only [FPS.char_coeff, Finset.mem_coe, cf.hP₀_iff, tail, List.append_assoc]
    have hP0XQ : ((cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * X * Q_row).coeff k =
        ∑ p ∈ Finset.range k,
          P_fps.coeff (List.replicate p a) * Q_fps.coeff (List.replicate (k - 1 - p) a ++ [c] ++ v_tail) := by
      cases k with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, mul_comm _ X, mul_assoc,
          Polynomial.coeff_X_mul_zero]
      | succ k' =>
        have hcomm : (cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * X * Q_row =
            X * ((cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * Q_row) := by ring
        rw [hcomm, Polynomial.coeff_X_mul, poly_coeff_mul_range_sing]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_range] at hp
        rw [coeff_finset_sum_X_pow_sing, hQ_row_coeff]
        dsimp [P_fps, Q_fps]
        simp only [FPS.char_coeff, Finset.mem_coe, cf.hP₀_iff, tail, List.append_assoc]
    have hsplit_p : (cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * (X - 1) * Q_row =
        (cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * X * Q_row -
        (cf.P₀.sum fun p => (X : ℤ[X]) ^ p) * Q_row := by ring
    rw [hsplit_p, Polynomial.coeff_sub, hP0XQ, hP0Q]
  rw [ht1, ht2]

private theorem exceptional_forces_opposite_factors_of_left_zero {A : Type*} [Fintype A] [DecidableEq A]
    {a : A} {C : Set (List A)} (cf : CubicFactorization A a C)
    (hd0 : nonADeg a (FPS.char (cf.P : Set (List A))) = 0)
    {i j : ℕ} {β δ : A} (hβ : β ≠ a) (hδ : δ ≠ a)
    (hwC : List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
      List.replicate i a ++ [β] ++ List.replicate j a ∈ C) :
    i ∈ cf.P₀ ∧ j ∈ cf.Q₀ := by
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  let v₁ := List.replicate i a ++ [β] ++ List.replicate j a
  let v₀ := List.replicate j a ++ [δ] ++ v₁
  have hw_eq : List.replicate i a ++ [β] ++ v₀ =
      List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
        List.replicate i a ++ [β] ++ List.replicate j a := by
    simp [v₀, v₁, List.append_assoc]
  have hP1 : nonALayer a P_fps 1 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
  have hP2 : nonALayer a P_fps 2 = 0 := nonALayer_eq_zero_of_gt a cf.isPoly_P (by omega)
  have hlay3 := cf.nonALayer_char_3
  change nonALayer a (FPS.char C : FPS A ℤ) 3 =
    nonALayer a P_fps 1 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 1 +
    nonALayer a P_fps 2 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 0 +
    nonALayer a P_fps 0 * (FPS.alpha A - FPS.single [a] 1) * nonALayer a Q_fps 2 at hlay3
  rw [hP1, hP2] at hlay3
  simp only [zero_mul, zero_add] at hlay3
  have hw_cnt : nonACount a (List.replicate i a ++ [β] ++ v₀) = 3 := by
    rw [hw_eq]; simp [hβ, hδ]
  have hc3 := congrArg (fun F : FPS A ℤ => F.coeff (List.replicate i a ++ [β] ++ v₀)) hlay3
  rw [nonALayer_coeff, ite_eq_left hw_cnt, FPS.char_coeff_mem (hw_eq ▸ hwC),
    nonALayer_alpha_sub_a_mul_coeff a P_fps Q_fps 0 2 hβ
      (nonACount_replicate_self a i) (by simp [v₀, v₁, hβ, hδ])] at hc3
  have hPi : i ∈ cf.P₀ := by
    rw [cf.hP₀_iff]
    by_contra hnot
    have h0 : P_fps.coeff (List.replicate i a) = 0 := by
      dsimp [P_fps]; exact FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)
    rw [h0, zero_mul] at hc3
    omega
  have hv0Q : v₀ ∈ cf.Q := by
    by_contra hnot
    have h0 : Q_fps.coeff v₀ = 0 := by
      dsimp [Q_fps]; exact FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)
    rw [h0, mul_zero] at hc3
    omega
  obtain ⟨hOut2_nn, hQ2_coeff, hOut2_eq⟩ :=
    unary_left_shift_row_eq cf hd0 (e := 1) hδ (v_tail := v₁) (by simp [v₁, hβ])
  have hQ2_j : Q_fps.coeff v₁ = 1 := by
    have hle := partial_res_sum_nonneg_force cf.horder_pos cf.interval_fact hOut2_nn hOut2_eq j
    have hQ2_at_j : (∑ m ∈ Finset.range (FPS.deg Q_fps + 1),
        if List.replicate m a ++ ([δ] ++ v₁) ∈ cf.Q then (X : ℤ[X]) ^ m else 0).coeff j = 1 := by
      rw [hQ2_coeff j, ite_eq_left (by simpa [v₀, List.append_assoc] using hv0Q)]
    rw [hQ2_at_j] at hle
    change 1 ≤ Q_fps.coeff v₁ at hle
    have hv1_01 : Q_fps.coeff v₁ = 0 ∨ Q_fps.coeff v₁ = 1 := by
      dsimp [Q_fps]; rw [FPS.char_coeff]; split_ifs <;> simp
    omega
  have hv1Q : v₁ ∈ cf.Q := by
    by_contra hnot
    dsimp [Q_fps] at hQ2_j
    rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at hQ2_j
    omega
  obtain ⟨hOut1_nn, hQ1_coeff, hOut1_eq⟩ :=
    unary_left_shift_row_eq cf hd0 (e := 0) hβ (v_tail := List.replicate j a)
      (nonACount_replicate_self a j)
  have hQ1_j : Q_fps.coeff (List.replicate j a) = 1 := by
    have hle := partial_res_sum_nonneg_force cf.horder_pos cf.interval_fact hOut1_nn hOut1_eq i
    have hQ1_at_i : (∑ m ∈ Finset.range (FPS.deg Q_fps + 1),
        if List.replicate m a ++ ([β] ++ List.replicate j a) ∈ cf.Q then (X : ℤ[X]) ^ m else 0).coeff i = 1 := by
      rw [hQ1_coeff i, ite_eq_left (by simpa [v₁, List.append_assoc] using hv1Q)]
    rw [hQ1_at_i] at hle
    change 1 ≤ Q_fps.coeff (List.replicate j a) at hle
    have haj_01 : Q_fps.coeff (List.replicate j a) = 0 ∨ Q_fps.coeff (List.replicate j a) = 1 := by
      dsimp [Q_fps]; rw [FPS.char_coeff]; split_ifs <;> simp
    omega
  have hQj : j ∈ cf.Q₀ := by
    rw [cf.hQ₀_iff]
    by_contra hnot
    dsimp [Q_fps] at hQ1_j
    rw [FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)] at hQ1_j
    omega
  exact ⟨hPi, hQj⟩

private theorem balancedChart_impossible_exceptional {A : Type*} [DecidableEq A] {a : A}
    (bc : BalancedChart A a) {i j : ℕ} {β δ : A} (hβ : β ≠ a) (hδ : δ ≠ a)
    (hmem : bc.memWord (List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
      List.replicate i a ++ [β] ++ List.replicate j a)) : False := by
  let w := List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
    List.replicate i a ++ [β] ++ List.replicate j a
  have hbw : nonACount a w = 3 := by simp [w, hβ, hδ]
  change bc.memWord w at hmem
  simp only [BalancedChart.memWord, hbw] at hmem
  rcases hmem with ⟨i', β', k', γ', m', δ', j', hβ', hγ', hδ', heq, hcell⟩
  have heq' : List.replicate i a ++ [β] ++ (List.replicate j a ++ [δ] ++
        (List.replicate i a ++ [β] ++ List.replicate j a)) =
      List.replicate i' a ++ [β'] ++ (List.replicate k' a ++ [γ'] ++
        (List.replicate m' a ++ [δ'] ++ List.replicate j' a)) := by
    simpa [w, List.append_assoc] using heq
  obtain ⟨hi, hβ_eq, htail1⟩ := replicate_append_marker_inj hβ hβ' heq'
  obtain ⟨hk, _, htail2⟩ := replicate_append_marker_inj hδ hγ' htail1
  obtain ⟨hm, hδ_eq, htail3⟩ := replicate_append_marker_inj hβ hδ' htail2
  have hj := congrArg List.length htail3
  simp only [List.length_replicate] at hj
  subst hi hβ_eq hk hm hδ_eq hj
  rcases hcell with ⟨hP1, hQ1⟩
  rw [bc.mem_Q₁_col_iff hβ i] at hQ1
  rcases hQ1 with ⟨hjQ, t, ht, j', hj', hmod, hlt⟩
  by_cases hiT : i ∈ bc.T β j
  · have h0Q := bc.interval_fact.zero_mem_right bc.horder_pos
    have heq_mod : (t + j') % bc.order = (i + 0) % bc.order := by simpa using hmod
    have huniq := (bc.T_comp hβ hjQ).2 t ht j' hj' i hiT 0 h0Q heq_mod
    omega
  · have hjV : j ∈ bc.V β i := bc.oneout_fixed hβ i hjQ hiT
    have h0P := bc.interval_fact.zero_mem_left bc.horder_pos
    rw [bc.mem_P₁_row_iff hβ j] at hP1
    rcases hP1 with ⟨v, hv, i', hi', hmodP, hltP⟩
    have heq_mod : (v + i') % bc.order = (j + 0) % bc.order := by simpa using hmodP
    have huniq := (bc.V_comp hβ i).2 v hv i' hi' j hjV 0 h0P heq_mod
    omega

private theorem exceptional_forces_opposite_factors {A : Type*} [Fintype A] [DecidableEq A]
    {a : A} {C : Set (List A)} (cf : CubicFactorization A a C)
    {i j : ℕ} {β δ : A} (hβ : β ≠ a) (hδ : δ ≠ a)
    (hwC : List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
      List.replicate i a ++ [β] ++ List.replicate j a ∈ C) :
    i ∈ cf.P₀ ∧ j ∈ cf.Q₀ := by
  let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
  by_cases hd0 : nonADeg a P_fps = 0
  · exact exceptional_forces_opposite_factors_of_left_zero cf hd0 hβ hδ hwC
  · by_cases he0 : nonADeg a Q_fps = 0
    · let cf_rev := cf.reverse
      have hd0_rev : nonADeg a (FPS.char (cf_rev.P : Set (List A))) = 0 := by
        rw [cf.nonADeg_reverse_P]; exact he0
      have hw_rev : List.replicate j a ++ [β] ++ List.replicate i a ++ [δ] ++
          List.replicate j a ++ [β] ++ List.replicate i a ∈ List.reverse '' C := by
        refine ⟨_, hwC, ?_⟩
        simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
      have hres := exceptional_forces_opposite_factors_of_left_zero cf_rev hd0_rev hβ hδ hw_rev
      exact ⟨hres.2, hres.1⟩
    · have hdeg : nonADeg a P_fps + nonADeg a Q_fps ≤ 2 := cf.deg_sum_le
      have hd1 : nonADeg a P_fps ≤ 1 := by omega
      have he1 : nonADeg a Q_fps ≤ 1 := by omega
      exfalso
      rcases lem_chart cf hd1 he1 with ⟨bc, _, _, _, hmem⟩ | ⟨bc, _, _, _, hmem⟩
      · exact balancedChart_impossible_exceptional bc hβ hδ ((hmem _).mp hwC)
      · have hw_rev : List.replicate j a ++ [β] ++ List.replicate i a ++ [δ] ++
            List.replicate j a ++ [β] ++ List.replicate i a ∈ List.reverse '' C := by
          refine ⟨_, hwC, ?_⟩
          simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
        exact balancedChart_impossible_exceptional bc hβ hδ ((hmem _).mp hw_rev)

theorem thm_single_exceptional_eq_impossible {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {w : List A} {i : ℕ} (hi : 1 ≤ i) (hex : isExceptionalSingleton a w = some (i, i)) :
    ¬ HasCapCompletion a 3 {w} := by
  rintro ⟨C, hCfin, hCmax, hsub, hcap⟩
  obtain ⟨β, δ, hβ, hδ, _, _, rfl⟩ := (isExceptionalSingleton_eq_some_iff a w i i).mp hex
  obtain ⟨cf⟩ := lem_structure a hCmax hCfin hcap
  have hwC : List.replicate i a ++ [β] ++ List.replicate i a ++ [δ] ++
      List.replicate i a ++ [β] ++ List.replicate i a ∈ C :=
    hsub (Set.mem_singleton _)
  obtain ⟨hiP, hiQ⟩ := exceptional_forces_opposite_factors cf hβ hδ hwC
  have h0P := cf.interval_fact.zero_mem_left cf.horder_pos
  have h0Q := cf.interval_fact.zero_mem_right cf.horder_pos
  have huniq := cf.interval_fact.unique_sum hiP h0Q h0P hiQ (by omega : i + 0 = 0 + i)
  omega

theorem thm_single_exceptional_eq_cap4 {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {w : List A} {i : ℕ} (hi : 1 ≤ i) (hex : isExceptionalSingleton a w = some (i, i)) :
    HasCapCompletion a 4 {w} := by
  obtain ⟨β, δ, hβ, hδ, _, _, rfl⟩ := (isExceptionalSingleton_eq_some_iff a w i i).mp hex
  rw [hasCapCompletion_iff_exists_order]
  refine ⟨i + 1, by omega, ?_⟩
  refine prefix_tree_from_leading_run a 4 i hβ
    (List.replicate i a ++ [δ] ++ List.replicate i a ++ [β] ++ List.replicate i a)
    (List.replicate i a ++ [β] ++ List.replicate i a ++ [δ] ++
      List.replicate i a ++ [β] ++ List.replicate i a)
    (by simp [List.append_assoc]) ?_
  intro m hm
  have hle : nonACount a ((List.replicate i a ++ [β] ++ List.replicate i a ++ [δ] ++
      List.replicate i a ++ [β] ++ List.replicate i a).take m) ≤ 3 := by
    have h1 : nonACount a ((List.replicate i a ++ [β] ++ List.replicate i a ++ [δ] ++
          List.replicate i a ++ [β] ++ List.replicate i a).take m) +
        nonACount a ((List.replicate i a ++ [β] ++ List.replicate i a ++ [δ] ++
          List.replicate i a ++ [β] ++ List.replicate i a).drop m) =
        nonACount a (List.replicate i a ++ [β] ++ List.replicate i a ++ [δ] ++
          List.replicate i a ++ [β] ++ List.replicate i a) := by
      rw [← nonACount_append, List.take_append_drop]
    have h2 : nonACount a (List.replicate i a ++ [β] ++ List.replicate i a ++ [δ] ++
        List.replicate i a ++ [β] ++ List.replicate i a) = 3 := by
      simp [hβ, hδ]
    omega
  omega

end ExceptionalLowerBound

section ExceptionalAsymmetricUpperBound

private theorem exceptional_ne_gt_completion {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) {β δ : A} (hβ : β ≠ a) (hδ : δ ≠ a) :
    let w := List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
      List.replicate i a ++ [β] ++ List.replicate j a
    HasCapCompletionOrder a 3 (2 * i) {w} := by
  classical
  intro w
  have hi1 : 1 ≤ i := by omega
  let u₁ : List A := List.replicate i a ++ [β]
  let u₂ : List A := List.replicate i a ++ [β] ++ List.replicate j a ++ [δ]
  let P : Finset (List A) :=
    {[], List.replicate i a} ∪
    ((Finset.range (2 * i)).image fun t => u₁ ++ List.replicate t a) ∪
    ((Finset.range (2 * i)).image fun t => u₂ ++ List.replicate t a)
  let Q : Finset (List A) := (Finset.range i).image fun r => List.replicate r a
  have hP0 : [] ∈ P :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hQ0 : [] ∈ Q :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hmem_P_iff : ∀ u : List A, u ∈ P ↔
      (u = [] ∨ u = List.replicate i a) ∨
      (∃ t < 2 * i, u = List.replicate i a ++ [β] ++ List.replicate t a) ∨
      (∃ t < 2 * i, u = List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++ List.replicate t a) := by
    intro u
    simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range, u₁, u₂]
    constructor
    · rintro (((rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, ht, by simp [List.append_assoc]⟩)
    · rintro ((rfl | rfl) | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
      · exact Or.inr ⟨t, ht, by simp [List.append_assoc]⟩
  have hmem_Q_iff : ∀ r : ℕ, List.replicate r a ∈ Q ↔ r < i := fun r => by
    simp only [Q, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r', hr', heq⟩
      have := congrArg List.length heq; simp at this; omega
    · intro hr; exact ⟨r, hr, rfl⟩
  let P_fps : FPS A ℤ := FPS.char (P : Set (List A))
  let Q_fps : FPS A ℤ := FPS.char (Q : Set (List A))
  let R_fps : FPS A ℤ := (FPS.alpha A - 1) * Q_fps
  have hR_nil : R_fps.coeff [] = -1 := by
    change ((FPS.alpha A - 1) * Q_fps).coeff [] = -1
    rw [mul_coeff_nil, sub_coeff, FPS.alpha_coeff_nil, one_coeff_nil, zero_sub]
    dsimp [Q_fps]
    rw [FPS.char_coeff_mem (Finset.mem_coe.mpr hQ0)]
    ring
  have hR_cons : ∀ c : A, ∀ v : List A,
      R_fps.coeff (c :: v) = Q_fps.coeff v - Q_fps.coeff (c :: v) := fun c v => by
    dsimp [R_fps]; exact alpha_sub_one_mul_coeff_cons Q_fps c v
  have hR_eval : ∀ v : List A,
      R_fps.coeff v =
        if v = [] then -1
        else if v = List.replicate i a then 1
        else match v with
          | η :: v' => if η ≠ a ∧ ∃ r < i, v' = List.replicate r a then 1 else 0
          | [] => 0 := by
    intro v
    cases v with
    | nil => simp [hR_nil]
    | cons c v' =>
      rw [hR_cons, ite_eq_right (List.cons_ne_nil c v')]
      by_cases hca : c = a
      · subst hca
        have hne_c : ¬ (c ≠ c ∧ ∃ r < i, v' = List.replicate r c) := fun h => h.1 rfl
        dsimp only
        rw [ite_eq_right hne_c]
        by_cases hv'0 : nonACount c v' = 0
        · obtain ⟨r, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate c v').mp hv'0
          have h1 : Q_fps.coeff (List.replicate r c) = if r < i then 1 else 0 := by
            dsimp [Q_fps]; rw [FPS.char_coeff, Finset.mem_coe, hmem_Q_iff]; split_ifs <;> simp
          have h2 : Q_fps.coeff (c :: List.replicate r c) = if r + 1 < i then 1 else 0 := by
            dsimp [Q_fps]
            rw [show c :: List.replicate r c = List.replicate (r + 1) c from (List.replicate_succ).symm,
              FPS.char_coeff, Finset.mem_coe, hmem_Q_iff]
            split_ifs <;> simp
          rw [h1, h2]
          have hrep_eq : c :: List.replicate r c = List.replicate i c ↔ r + 1 = i := by
            rw [← List.replicate_succ]
            constructor
            · intro heq; have := congrArg List.length heq; simp at this; exact this
            · intro heq; rw [heq]
          by_cases hri : r + 1 = i
          · rw [ite_eq_left (hrep_eq.mpr hri)]; split_ifs <;> omega
          · rw [ite_eq_right (mt hrep_eq.mp hri)]; split_ifs <;> omega
        · have hne_rep : c :: v' ≠ List.replicate i c := by
            intro heq; have h0 : nonACount c (c :: v') = 0 := by rw [heq]; simp
            simp at h0; exact hv'0 h0
          rw [ite_eq_right hne_rep]
          have hq1 : Q_fps.coeff v' = 0 := by
            dsimp [Q_fps]; rw [FPS.char_coeff_not_mem]
            intro hm; rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨r, _, rfl⟩
            simp at hv'0
          have hq2 : Q_fps.coeff (c :: v') = 0 := by
            dsimp [Q_fps]; rw [FPS.char_coeff_not_mem]
            intro hm; rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨r, _, heq⟩
            have h0 : nonACount c (c :: v') = 0 := by rw [← heq]; simp
            simp at h0; exact hv'0 h0
          rw [hq1, hq2, sub_self]
      · have hne_rep : c :: v' ≠ List.replicate i a := by
          intro heq
          have hm : c ∈ List.replicate i a := by rw [← heq]; simp
          exact hca (List.mem_replicate.mp hm).2
        dsimp only
        rw [ite_eq_right hne_rep]
        have hq2 : Q_fps.coeff (c :: v') = 0 := by
          dsimp [Q_fps]; rw [FPS.char_coeff_not_mem]
          intro hm; rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨r, _, heq⟩
          have hm2 : c ∈ List.replicate r a := by rw [heq]; simp
          exact hca (List.mem_replicate.mp hm2).2
        rw [hq2, sub_zero]
        by_cases hv'0 : nonACount a v' = 0
        · obtain ⟨r, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a v').mp hv'0
          have h1 : Q_fps.coeff (List.replicate r a) = if r < i then 1 else 0 := by
            dsimp [Q_fps]; rw [FPS.char_coeff, Finset.mem_coe, hmem_Q_iff]; split_ifs <;> simp
          rw [h1]
          by_cases hri : r < i
          · rw [ite_eq_left hri, ite_eq_left ⟨hca, r, hri, rfl⟩]
          · rw [ite_eq_right hri, ite_eq_right]
            rintro ⟨_, r', hr', heq⟩
            have hl := congrArg List.length heq; simp at hl; omega
        · have hq1 : Q_fps.coeff v' = 0 := by
            dsimp [Q_fps]; rw [FPS.char_coeff_not_mem]
            intro hm; rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨r, _, rfl⟩
            simp at hv'0
          rw [hq1, ite_eq_right]
          rintro ⟨_, r, _, rfl⟩
          simp at hv'0
  have hP_deg : nonADeg a P_fps ≤ 2 := by
    refine nonADeg_le_of_forall_nonACount_gt a fun u hu => ?_
    dsimp [P_fps]
    rw [FPS.char_coeff, ite_eq_right]
    intro huP
    rcases (hmem_P_iff u).mp (Finset.mem_coe.mp huP) with (rfl | rfl) | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · simp at hu
    · simp at hu
    · simp [hβ] at hu
    · simp [hβ, hδ] at hu
  have hR_deg : nonADeg a R_fps ≤ 1 := by
    refine nonADeg_le_of_forall_nonACount_gt a fun v hv => ?_
    rw [hR_eval v]
    cases v with
    | nil => simp at hv
    | cons c v' =>
      have hne_nil : c :: v' ≠ [] := List.cons_ne_nil c v'
      have hne_rep : c :: v' ≠ List.replicate i a := fun h => by rw [h] at hv; simp at hv
      dsimp only
      rw [ite_eq_right hne_nil, ite_eq_right hne_rep, ite_eq_right]
      rintro ⟨hc, r, _, rfl⟩
      simp [hc] at hv
  have hP_rep_iff : ∀ p : ℕ, P_fps.coeff (List.replicate p a) = if p = 0 ∨ p = i then 1 else 0 := by
    intro p
    dsimp [P_fps]
    rw [FPS.char_coeff, Finset.mem_coe, hmem_P_iff]
    by_cases hp : p = 0 ∨ p = i
    · rw [ite_eq_left hp, ite_eq_left]
      rcases hp with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
    · rw [ite_eq_right hp, ite_eq_right]
      rintro ((heq | heq) | ⟨t, _, heq⟩ | ⟨t, _, heq⟩)
      · exact hp (Or.inl (by simpa using congrArg List.length heq))
      · exact hp (Or.inr (by simpa using congrArg List.length heq))
      · have hm : β ∈ List.replicate p a := by rw [heq]; simp
        exact hβ (List.mem_replicate.mp hm).2
      · have hm : β ∈ List.replicate p a := by rw [heq]; simp
        exact hβ (List.mem_replicate.mp hm).2
  have hP_deg1_iff : ∀ (p : ℕ) (η : A) (q : ℕ), η ≠ a →
      P_fps.coeff (List.replicate p a ++ [η] ++ List.replicate q a) =
        if p = i ∧ η = β ∧ q < 2 * i then 1 else 0 := by
    intro p η q hη
    dsimp [P_fps]
    rw [FPS.char_coeff, Finset.mem_coe, hmem_P_iff]
    by_cases hcond : p = i ∧ η = β ∧ q < 2 * i
    · rw [ite_eq_left hcond, ite_eq_left]
      exact Or.inr (Or.inl ⟨q, hcond.2.2, by rw [hcond.1, hcond.2.1]⟩)
    · rw [ite_eq_right hcond, ite_eq_right]
      rintro ((heq | heq) | ⟨t, ht, heq⟩ | ⟨t, _, heq⟩)
      · simp at heq
      · have hm : η ∈ List.replicate i a := by rw [← heq]; simp
        exact hη (List.mem_replicate.mp hm).2
      · obtain ⟨hp_eq, hη_eq, htail⟩ := replicate_append_marker_inj hη hβ heq
        have hq_eq : q = t := by simpa using congrArg List.length htail
        exact hcond ⟨hp_eq, hη_eq, hq_eq ▸ ht⟩
      · have heq' : List.replicate p a ++ [η] ++ List.replicate q a =
            List.replicate i a ++ [β] ++ (List.replicate j a ++ [δ] ++ List.replicate t a) := by
          simpa [List.append_assoc] using heq
        obtain ⟨_, _, htail⟩ := replicate_append_marker_inj hη hβ heq'
        have hm : δ ∈ List.replicate q a := by rw [htail]; simp
        exact hδ (List.mem_replicate.mp hm).2
  have hP_deg2_iff : ∀ (p : ℕ) (η₁ : A) (q : ℕ) (η₂ : A) (s : ℕ), η₁ ≠ a → η₂ ≠ a →
      P_fps.coeff (List.replicate p a ++ [η₁] ++ List.replicate q a ++ [η₂] ++ List.replicate s a) =
        if p = i ∧ η₁ = β ∧ q = j ∧ η₂ = δ ∧ s < 2 * i then 1 else 0 := by
    intro p η₁ q η₂ s hη₁ hη₂
    dsimp [P_fps]
    rw [FPS.char_coeff, Finset.mem_coe, hmem_P_iff]
    by_cases hcond : p = i ∧ η₁ = β ∧ q = j ∧ η₂ = δ ∧ s < 2 * i
    · rw [ite_eq_left hcond, ite_eq_left]
      exact Or.inr (Or.inr ⟨s, hcond.2.2.2.2, by
        rw [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1]⟩)
    · rw [ite_eq_right hcond, ite_eq_right]
      rintro ((heq | heq) | ⟨t, _, heq⟩ | ⟨t, ht, heq⟩)
      · simp at heq
      · have hm : η₁ ∈ List.replicate i a := by rw [← heq]; simp
        exact hη₁ (List.mem_replicate.mp hm).2
      · have heq' : List.replicate p a ++ [η₁] ++ (List.replicate q a ++ [η₂] ++ List.replicate s a) =
            List.replicate i a ++ [β] ++ List.replicate t a := by
          simpa [List.append_assoc] using heq
        obtain ⟨_, _, htail⟩ := replicate_append_marker_inj hη₁ hβ heq'
        have hm : η₂ ∈ List.replicate t a := by rw [← htail]; simp
        exact hη₂ (List.mem_replicate.mp hm).2
      · have heq1 : List.replicate p a ++ [η₁] ++ (List.replicate q a ++ [η₂] ++ List.replicate s a) =
            List.replicate i a ++ [β] ++ (List.replicate j a ++ [δ] ++ List.replicate t a) := by
          simpa [List.append_assoc] using heq
        obtain ⟨hp_eq, hη₁_eq, htail1⟩ := replicate_append_marker_inj hη₁ hβ heq1
        obtain ⟨hq_eq, hη₂_eq, htail2⟩ := replicate_append_marker_inj hη₂ hδ htail1
        have hs_eq : s = t := by simpa using congrArg List.length htail2
        exact hcond ⟨hp_eq, hη₁_eq, hq_eq, hη₂_eq, hs_eq ▸ ht⟩
  let F : FPS A ℤ := 1 + P_fps * (FPS.alpha A - 1) * Q_fps
  have hF_eq : F = 1 + P_fps * R_fps := by
    dsimp [F, R_fps]; rw [mul_assoc]
  have hPR_tail : ∀ (u : List A) {η : A} (hη : η ≠ a) (s : ℕ),
      (P_fps * R_fps).coeff (u ++ [η] ++ List.replicate s a) =
        (if s < i then P_fps.coeff u else 0) +
        P_fps.coeff (u ++ [η] ++ List.replicate s a) * (-1) +
        (if i ≤ s then P_fps.coeff (u ++ [η] ++ List.replicate (s - i) a) else 0) := by
    intro u η hη s
    let z := u ++ [η] ++ List.replicate s a
    have hlen : z.length = u.length + 1 + s := by simp [z]; omega
    rw [mul_coeff, Fin.sum_univ_eq_sum_range
      (fun k => P_fps.coeff (z.take k) * R_fps.coeff (z.drop k)), hlen]
    have hterm : ∀ k ∈ Finset.range (u.length + 1 + s + 1),
        P_fps.coeff (z.take k) * R_fps.coeff (z.drop k) =
          (if k = u.length then (if s < i then P_fps.coeff u else 0) else 0) +
          (if k = u.length + 1 + s then P_fps.coeff z * (-1) else 0) +
          (if i ≤ s ∧ k = u.length + 1 + (s - i) then
            P_fps.coeff (u ++ [η] ++ List.replicate (s - i) a) else 0) := by
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hk_end : k = u.length + 1 + s
      · subst hk_end
        have htake : z.take (u.length + 1 + s) = z := List.take_of_length_le (by simp [hlen])
        have hdrop : z.drop (u.length + 1 + s) = [] := List.drop_of_length_le (by simp [hlen])
        rw [htake, hdrop, hR_nil, ite_eq_right (by omega), ite_eq_left rfl,
          ite_eq_right (by rintro ⟨_, h⟩; omega), zero_add, add_zero]
      · by_cases hk_u : k = u.length
        · subst hk_u
          have htake : z.take u.length = u := by
            dsimp [z]; rw [List.append_assoc, List.take_append_of_le_length le_rfl,
              List.take_of_length_le le_rfl]
          have hdrop : z.drop u.length = η :: List.replicate s a := by
            dsimp [z]; rw [List.append_assoc, List.drop_append_of_le_length le_rfl]
            simp
          have hnot_i : ¬ (i ≤ s ∧ u.length = u.length + 1 + (s - i)) := by
            rintro ⟨_, h⟩; omega
          rw [htake, hdrop, hR_eval, ite_eq_right (List.cons_ne_nil η _), ite_eq_right (fun heq => by
            have hm : η ∈ List.replicate i a := by rw [← heq]; simp
            exact hη (List.mem_replicate.mp hm).2)]
          dsimp only
          rw [ite_eq_left (rfl : u.length = u.length), ite_eq_right hk_end, ite_eq_right hnot_i, add_zero, add_zero]
          by_cases hsi : s < i
          · rw [ite_eq_left hsi, ite_eq_left ⟨hη, s, hsi, rfl⟩, mul_one]
          · rw [ite_eq_right hsi, ite_eq_right (by rintro ⟨_, r, hr, heq⟩; have := congrArg List.length heq; simp at this; omega),
              mul_zero]
        · by_cases hk_i : i ≤ s ∧ k = u.length + 1 + (s - i)
          · rcases hk_i with ⟨his, rfl⟩
            have htake : z.take (u.length + 1 + (s - i)) = u ++ [η] ++ List.replicate (s - i) a := by
              dsimp [z]
              have h1 : (u ++ [η]).length = u.length + 1 := by simp
              rw [List.take_append, List.take_of_length_le (by rw [h1]; omega), h1,
                Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left (by omega)]
            have hdrop : z.drop (u.length + 1 + (s - i)) = List.replicate i a := by
              dsimp [z]
              have h1 : (u ++ [η]).length = u.length + 1 := by simp
              rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega), List.nil_append,
                h1, Nat.add_sub_cancel_left, List.drop_replicate,
                show s - (s - i) = i by omega]
            have hne_nil : List.replicate i a ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [htake, hdrop, hR_eval, ite_eq_right hne_nil, ite_eq_left rfl, mul_one,
              ite_eq_right hk_u, ite_eq_right hk_end, ite_eq_left ⟨his, rfl⟩, zero_add, zero_add]
          · have hR0 : R_fps.coeff (z.drop k) = 0 := by
              rw [hR_eval]
              rcases lt_or_gt_of_ne hk_u with hlt | hgt
              · have hlen_uk : 1 ≤ (u.drop k).length := by rw [List.length_drop]; omega
                have hdrop_eq : z.drop k = u.drop k ++ [η] ++ List.replicate s a := by
                  dsimp [z]; rw [List.append_assoc, List.drop_append_of_le_length (by omega),
                    List.append_assoc]
                have hne_nil : z.drop k ≠ [] := by rw [hdrop_eq]; simp
                have hne_rep : z.drop k ≠ List.replicate i a := by
                  intro heq
                  have hm : η ∈ List.replicate i a := by rw [← heq, hdrop_eq]; simp
                  exact hη (List.mem_replicate.mp hm).2
                rw [ite_eq_right hne_nil, ite_eq_right hne_rep]
                cases hdk : z.drop k with
                | nil => exact absurd hdk hne_nil
                | cons c v' =>
                  dsimp only
                  by_cases hca : c = a
                  · rw [ite_eq_right (fun h => h.1 hca)]
                  · rw [ite_eq_right]
                    rintro ⟨_, r, _, hv'⟩
                    have hcnt_dk : nonACount a (z.drop k) = 1 := by
                      rw [hdk, hv']; simp [hca]
                    have hsub_ge : 1 ≤ nonACount a (u.drop k) := by
                      have hc_mem : c ∈ u.drop k := by
                        have hget : (z.drop k)[0]? = some c := by rw [hdk]; simp
                        rw [hdrop_eq, List.append_assoc,
                          List.getElem?_append_left hlen_uk] at hget
                        exact List.mem_of_getElem? hget
                      rcases List.mem_iff_append.mp hc_mem with ⟨p1, p2, hp⟩
                      rw [hp, nonACount_append, nonACount_cons_of_ne hca]
                      omega
                    have hcnt_ge2 : 2 ≤ nonACount a (z.drop k) := by
                      rw [hdrop_eq]; simp [hη]; omega
                    omega
              · have h1 : (u ++ [η]).length = u.length + 1 := by simp
                have hdrop_eq : z.drop k = List.replicate (u.length + 1 + s - k) a := by
                  dsimp [z]
                  rw [List.drop_append, List.drop_of_length_le (by rw [h1]; omega),
                    List.nil_append, h1, List.drop_replicate,
                    show s - (k - (u.length + 1)) = u.length + 1 + s - k by omega]
                have hsub_pos : 1 ≤ u.length + 1 + s - k := by omega
                have hne_nil : z.drop k ≠ [] := by
                  rw [hdrop_eq]; intro h; have := congrArg List.length h; simp at this; omega
                have hne_rep : z.drop k ≠ List.replicate i a := by
                  rw [hdrop_eq]
                  intro h; have := congrArg List.length h; simp at this
                  apply hk_i
                  exact ⟨by omega, by omega⟩
                rw [ite_eq_right hne_nil, ite_eq_right hne_rep, hdrop_eq]
                cases hm : u.length + 1 + s - k with
                | zero => omega
                | succ d' =>
                  rw [List.replicate_succ]
                  dsimp only
                  rw [ite_eq_right (fun h => h.1 rfl)]
            rw [hR0, mul_zero, ite_eq_right hk_u, ite_eq_right hk_end, ite_eq_right hk_i, add_zero, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ k ∈ Finset.range (u.length + 1 + s + 1),
        (if k = u.length then (if s < i then P_fps.coeff u else 0) else 0) =
        if s < i then P_fps.coeff u else 0 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hs2 : ∑ k ∈ Finset.range (u.length + 1 + s + 1),
        (if k = u.length + 1 + s then P_fps.coeff z * (-1) else 0) =
        P_fps.coeff z * (-1) := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hs3 : ∑ k ∈ Finset.range (u.length + 1 + s + 1),
        (if i ≤ s ∧ k = u.length + 1 + (s - i) then
          P_fps.coeff (u ++ [η] ++ List.replicate (s - i) a) else 0) =
        if i ≤ s then P_fps.coeff (u ++ [η] ++ List.replicate (s - i) a) else 0 := by
      by_cases his : i ≤ s
      · rw [ite_eq_left his, Finset.sum_eq_single (u.length + 1 + (s - i))]
        · rw [ite_eq_left ⟨his, rfl⟩]
        · intro k _ hk; rw [ite_eq_right (by rintro ⟨_, rfl⟩; exact hk rfl)]
        · intro hnot; rw [Finset.mem_range] at hnot; omega
      · rw [ite_eq_right his, Finset.sum_eq_zero]
        intro k _; rw [ite_eq_right (by rintro ⟨h1, _⟩; exact his h1)]
    rw [hs1, hs2, hs3]
  have hF_0 : ∀ m : ℕ, F.coeff (List.replicate m a) = if m = 2 * i then 1 else 0 := by
    intro m
    rw [hF_eq, add_coeff, one_coeff, mul_coeff]
    have hsum : (∑ k : Fin ((List.replicate m a).length + 1),
        P_fps.coeff ((List.replicate m a).take k) * R_fps.coeff ((List.replicate m a).drop k)) =
        P_fps.coeff (List.replicate m a) * (-1) +
        (if i ≤ m then P_fps.coeff (List.replicate (m - i) a) else 0) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => P_fps.coeff ((List.replicate m a).take k) * R_fps.coeff ((List.replicate m a).drop k)),
        List.length_replicate]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          P_fps.coeff ((List.replicate m a).take k) * R_fps.coeff ((List.replicate m a).drop k) =
          (if k = m then P_fps.coeff (List.replicate m a) * (-1) else 0) +
          (if k ≠ m ∧ i ≤ m ∧ k = m - i then P_fps.coeff (List.replicate (m - i) a) else 0) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hkm : k ≤ m := by omega
        rw [List.take_replicate, Nat.min_eq_left hkm, List.drop_replicate, hR_eval]
        by_cases hk_m : k = m
        · subst hk_m; simp
        · rw [ite_eq_right hk_m, zero_add]
          have hne_nil : List.replicate (m - k) a ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          rw [ite_eq_right hne_nil]
          by_cases hmi : m - k = i
          · have him : i ≤ m := by omega
            have hki : k = m - i := by omega
            subst hki
            rw [ite_eq_left (by rw [show m - (m - i) = i by omega]), mul_one, ite_eq_left ⟨hk_m, him, rfl⟩]
          · have hne_rep : List.replicate (m - k) a ≠ List.replicate i a := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [ite_eq_right hne_rep, ite_eq_right (by rintro ⟨_, _, rfl⟩; omega)]
            cases hm_sub : m - k with
            | zero => omega
            | succ d' =>
              rw [List.replicate_succ]
              dsimp only
              rw [ite_eq_right (fun h => h.1 rfl), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hs1 : ∑ k ∈ Finset.range (m + 1),
          (if k = m then P_fps.coeff (List.replicate m a) * (-1) else 0) =
          P_fps.coeff (List.replicate m a) * (-1) := by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
      have hs2 : ∑ k ∈ Finset.range (m + 1),
          (if k ≠ m ∧ i ≤ m ∧ k = m - i then P_fps.coeff (List.replicate (m - i) a) else 0) =
          if i ≤ m then P_fps.coeff (List.replicate (m - i) a) else 0 := by
        by_cases him : i ≤ m
        · rw [ite_eq_left him, Finset.sum_eq_single (m - i)]
          · rw [ite_eq_left ⟨by omega, him, rfl⟩]
          · intro k _ hk; rw [ite_eq_right (by rintro ⟨_, _, rfl⟩; exact hk rfl)]
          · intro hnot; rw [Finset.mem_range] at hnot; omega
        · rw [ite_eq_right him, Finset.sum_eq_zero]
          intro k _; rw [ite_eq_right (by rintro ⟨_, h1, _⟩; exact him h1)]
      rw [hs1, hs2]
    rw [hsum, hP_rep_iff m, hP_rep_iff (m - i)]
    by_cases hm0 : m = 0
    · subst hm0; simp [show (0 : ℕ) ≠ 2 * i by omega, show ¬ i ≤ 0 by omega]
    · have hnil : List.replicate m a ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; exact hm0 this
      rw [ite_eq_right hnil, zero_add]
      by_cases hmi : m = i
      · subst hmi; simp [show m ≠ 2 * m by omega, show m ≠ 0 by omega]
      · by_cases hm2i : m = 2 * i
        · subst hm2i
          have hsub_i : 2 * i - i = i := by omega
          simp [hsub_i, show i ≤ 2 * i by omega, show 2 * i ≠ 0 by omega, show 2 * i ≠ i by omega]
        · split_ifs <;> omega
  have hP_poly : P_fps.IsPoly := FPS.isPoly_char_of_finite P.finite_toSet
  have hR_poly : R_fps.IsPoly :=
    (FPS.isPoly_alpha.sub FPS.isPoly_one).mul (FPS.isPoly_char_of_finite Q.finite_toSet)
  have hPR_deg : nonADeg a (P_fps * R_fps) ≤ 3 := by
    have h1 := nonADeg_mul_le a hP_poly hR_poly
    omega
  have hF_01 : ∀ z : List A, F.coeff z = 0 ∨ F.coeff z = 1 := by
    intro z
    rcases lt_or_ge 3 (nonACount a z) with hgt | hle
    · have hzne : z ≠ [] := by intro h; subst h; simp at hgt
      rw [hF_eq, add_coeff, one_coeff, ite_eq_right hzne, zero_add,
        coeff_eq_zero_of_nonADeg_lt a (hP_poly.mul hR_poly) (lt_of_le_of_lt hPR_deg hgt)]
      exact Or.inl rfl
    · have hlt4 : nonACount a z < 4 := Nat.lt_succ_of_le hle
      interval_cases hcnt : nonACount a z
      · obtain ⟨m, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a z).mp hcnt
        rw [hF_0 m]; split_ifs <;> simp
      · obtain ⟨p, η, s, hη, rfl⟩ := (nonACount_eq_one_iff a z).mp hcnt
        have hne : List.replicate p a ++ [η] ++ List.replicate s a ≠ [] := by simp
        rw [hF_eq, add_coeff, one_coeff, ite_eq_right hne, zero_add,
          hPR_tail (List.replicate p a) hη s, hP_rep_iff p,
          hP_deg1_iff p η s hη, hP_deg1_iff p η (s - i) hη]
        by_cases hp0 : p = 0
        · subst hp0
          simp only [true_or, ↓reduceIte, show (0 : ℕ) ≠ i by omega, false_and, zero_mul, add_zero]
          split_ifs <;> simp
        · by_cases hpi : p = i
          · rw [hpi]
            simp only [or_true, ↓reduceIte, true_and]
            by_cases hηβ : η = β
            · rw [hηβ]
              simp only [true_and]
              split_ifs <;> omega
            · simp only [hηβ, false_and, ↓reduceIte, zero_mul, add_zero]
              split_ifs <;> simp
          · simp only [hp0, hpi, or_self, ↓reduceIte, false_and, zero_mul, add_zero]
            exact Or.inl (by simp)
      · obtain ⟨p, η₁, q, η₂, s, hη₁, hη₂, rfl⟩ := (nonACount_eq_two_iff a z).mp hcnt
        have hne : List.replicate p a ++ [η₁] ++ List.replicate q a ++ [η₂] ++ List.replicate s a ≠ [] := by
          simp
        rw [hF_eq, add_coeff, one_coeff, ite_eq_right hne, zero_add,
          hPR_tail (List.replicate p a ++ [η₁] ++ List.replicate q a) hη₂ s,
          hP_deg1_iff p η₁ q hη₁,
          hP_deg2_iff p η₁ q η₂ s hη₁ hη₂,
          hP_deg2_iff p η₁ q η₂ (s - i) hη₁ hη₂]
        by_cases hcond : p = i ∧ η₁ = β ∧ q = j ∧ η₂ = δ
        · rcases hcond with ⟨hp_eq, h1_eq, hq_eq, h2_eq⟩
          rw [hp_eq, h1_eq, hq_eq, h2_eq]
          have hj2i : j < 2 * i := by omega
          simp only [true_and, hj2i, ↓reduceIte]
          split_ifs <;> omega
        · have hc1 : ¬ (p = i ∧ η₁ = β ∧ q = j ∧ η₂ = δ ∧ s < 2 * i) := fun h => hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          have hc2 : ¬ (p = i ∧ η₁ = β ∧ q = j ∧ η₂ = δ ∧ s - i < 2 * i) := fun h => hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          rw [ite_eq_right hc1, ite_eq_right hc2]
          simp only [zero_mul, add_zero, ite_self]
          split_ifs <;> simp
      · obtain ⟨p, η₁, q, η₂, r, η₃, s, hη₁, hη₂, hη₃, rfl⟩ := (nonACount_eq_three_iff a z).mp hcnt
        have hne : List.replicate p a ++ [η₁] ++ List.replicate q a ++ [η₂] ++
            List.replicate r a ++ [η₃] ++ List.replicate s a ≠ [] := by simp
        have hP3_0 : P_fps.coeff (List.replicate p a ++ [η₁] ++ List.replicate q a ++ [η₂] ++
            List.replicate r a ++ [η₃] ++ List.replicate s a) = 0 :=
          coeff_eq_zero_of_nonADeg_lt a hP_poly
            (lt_of_le_of_lt hP_deg (by simp [hη₁, hη₂, hη₃]))
        have hP3_1 : P_fps.coeff (List.replicate p a ++ [η₁] ++ List.replicate q a ++ [η₂] ++
            List.replicate r a ++ [η₃] ++ List.replicate (s - i) a) = 0 :=
          coeff_eq_zero_of_nonADeg_lt a hP_poly
            (lt_of_le_of_lt hP_deg (by simp [hη₁, hη₂, hη₃]))
        rw [hF_eq, add_coeff, one_coeff, ite_eq_right hne, zero_add,
          hPR_tail (List.replicate p a ++ [η₁] ++ List.replicate q a ++ [η₂] ++ List.replicate r a) hη₃ s,
          hP3_0, hP3_1, zero_mul, add_zero, ite_self, add_zero, hP_deg2_iff p η₁ q η₂ r hη₁ hη₂]
        split_ifs <;> simp
  refine char_completion_of_factorization a 3 (2 * i) {w} P Q hP0 hQ0 hF_01 ?_ ?_ ?_
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hne : w ≠ [] := by simp [w]
    have hP3_0 : P_fps.coeff w = 0 :=
      coeff_eq_zero_of_nonADeg_lt a hP_poly
        (lt_of_le_of_lt hP_deg (by simp [w, hβ, hδ]))
    have hP3_1 : P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
        List.replicate i a ++ [β] ++ List.replicate (j - i) a) = 0 :=
      coeff_eq_zero_of_nonADeg_lt a hP_poly
        (lt_of_le_of_lt hP_deg (by simp [hβ, hδ]))
    change F.coeff w = 1
    rw [hF_eq, add_coeff, one_coeff, ite_eq_right hne, zero_add]
    change (P_fps * R_fps).coeff ((List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
      List.replicate i a) ++ [β] ++ List.replicate j a) = 1
    rw [hPR_tail _ hβ j, ite_eq_left hji, hP_deg2_iff i β j δ i hβ hδ, ite_eq_left ⟨rfl, rfl, rfl, rfl, by omega⟩]
    have hP3_0' : P_fps.coeff (List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
        List.replicate i a ++ [β] ++ List.replicate j a) = 0 := by simpa [w, List.append_assoc] using hP3_0
    rw [hP3_0', hP3_1]
    simp
  · intro z hz1
    by_contra hgt
    have hzne : z ≠ [] := by intro h; subst h; simp at hgt
    change F.coeff z = 1 at hz1
    rw [hF_eq, add_coeff, one_coeff, ite_eq_right hzne, zero_add,
      coeff_eq_zero_of_nonADeg_lt a (hP_poly.mul hR_poly) (lt_of_le_of_lt hPR_deg (by omega))] at hz1
    omega
  · rw [hF_0 (2 * i), ite_eq_left rfl]

theorem thm_single_exceptional_ne_bounds {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    {w : List A} {i j : ℕ} (hne : i ≠ j) (hex : isExceptionalSingleton a w = some (i, j)) :
    (∃ n, 1 ≤ n ∧ n ≤ 2 * max i j ∧ HasCapCompletionOrder a 3 n {w}) ∧
    (∀ n, HasCapCompletionOrder a 3 n {w} → i + j + 1 ≤ n) := by
  obtain ⟨β, δ, hβ, hδ, hi1, hj1, hw_eq⟩ := (isExceptionalSingleton_eq_some_iff a w i j).mp hex
  constructor
  · rcases lt_or_gt_of_ne hne with hij | hji
    · have hmax : max i j = j := max_eq_right (le_of_lt hij)
      have hord_rev := exceptional_ne_gt_completion a hi1 hij hβ hδ
      have hw_rev : w.reverse = List.replicate j a ++ [β] ++ List.replicate i a ++ [δ] ++
          List.replicate j a ++ [β] ++ List.replicate i a := by
        rw [hw_eq]; simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
      have himg : ({List.replicate j a ++ [β] ++ List.replicate i a ++ [δ] ++
          List.replicate j a ++ [β] ++ List.replicate i a} : Set (List A)) = List.reverse '' {w} := by
        rw [← hw_rev]; simp
      dsimp only at hord_rev
      rw [himg, hasCapCompletionOrder_reverse] at hord_rev
      exact ⟨2 * j, by omega, by omega, hord_rev⟩
    · have hmax : max i j = i := max_eq_left (le_of_lt hji)
      have hord := exceptional_ne_gt_completion a hj1 hji hβ hδ
      rw [← hw_eq] at hord
      exact ⟨2 * i, by omega, by omega, hord⟩
  · rintro n ⟨C, hCfin, hCmax, hsub, hcap, hnC⟩
    obtain ⟨cf⟩ := lem_structure a hCmax hCfin hcap
    have hwC : List.replicate i a ++ [β] ++ List.replicate j a ++ [δ] ++
        List.replicate i a ++ [β] ++ List.replicate j a ∈ C := by
      rw [← hw_eq]; exact hsub (Set.mem_singleton w)
    obtain ⟨hiP, hjQ⟩ := exceptional_forces_opposite_factors cf hβ hδ hwC
    have hlt := cf.interval_fact.sum_lt hiP hjQ
    have hneq_ord : cf.order = n := by
      rw [cf.pure_mem_iff n] at hnC
      exact hnC.symm
    omega

theorem thm_single_sharp_2H {A : Type*} [Fintype A] [DecidableEq A] (a : A)
    (β δ : A) (hβ : β ≠ a) (hδ : δ ≠ a) (H : ℕ) (hH : 1 ≤ H) :
    let w := List.replicate H a ++ [β] ++ List.replicate (H - 1) a ++ [δ] ++
             List.replicate H a ++ [β] ++ List.replicate (H - 1) a
    HasCapCompletionOrder a 3 (2 * H) {w} ∧
    (∀ n < 2 * H, ¬ HasCapCompletionOrder a 3 n {w}) := by
  intro w
  by_cases hH2 : 2 ≤ H
  · have hne : H ≠ H - 1 := by omega
    have hex : isExceptionalSingleton a w = some (H, H - 1) :=
      (isExceptionalSingleton_eq_some_iff a w H (H - 1)).mpr
        ⟨β, δ, hβ, hδ, by omega, by omega, rfl⟩
    obtain ⟨⟨n, _, hn_le, hord⟩, hlb⟩ := thm_single_exceptional_ne_bounds a hne hex
    have hlb_n := hlb n hord
    have hmax_eq : 2 * max H (H - 1) = 2 * H := by
      have : max H (H - 1) = H := max_eq_left (by omega)
      omega
    have hn_eq : n = 2 * H := by omega
    subst hn_eq
    refine ⟨hord, fun m hm hm_ord => ?_⟩
    have hlb_m := hlb m hm_ord
    omega
  · have hH1 : H = 1 := by omega
    subst hH1
    have hw_eq : w = [a, β, δ, a, β] := by simp [w]
    have hno : ∀ n < 2 * 1, ¬ HasCapCompletionOrder a 3 n {w} := by
      intro n hn ⟨C, hCfin, hCmax, hsub, hcap, hnC⟩
      have hn_cases : n = 0 ∨ n = 1 := by omega
      rcases hn_cases with rfl | rfl
      · exact hCmax.isCode.ne_nil hnC rfl
      · have hwC : [a, β, δ, a, β] ∈ C := by
          rw [← hw_eq]
          exact hsub (Set.mem_singleton w)
        obtain ⟨cf⟩ := lem_structure a hCmax hCfin hcap
        have hord1 : cf.order = 1 := ((cf.pure_mem_iff 1).mp hnC).symm
        have hIF : IsIntervalFact 1 cf.P₀ cf.Q₀ := hord1 ▸ cf.interval_fact
        obtain ⟨hP0_eq, hQ0_eq⟩ := IsIntervalFact.of_one hIF
        let P_fps : FPS A ℤ := FPS.char (cf.P : Set (List A))
        let Q_fps : FPS A ℤ := FPS.char (cf.Q : Set (List A))
        have hdeg_sum : nonADeg a P_fps + nonADeg a Q_fps ≤ 2 := cf.deg_sum_le
        by_cases hQ0 : nonADeg a Q_fps = 0
        · have hQ_deg0 : nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) = 0 := hQ0
          have hQ_eq1 : Q_fps = 1 := by
            ext v
            by_cases hv : v = []
            · subst hv
              simp [Q_fps, cf.hQ0]
            · rw [one_coeff, ite_eq_right hv]
              refine FPS.char_coeff_not_mem (fun hvQ => ?_)
              have hcnt0 : nonACount a v = 0 := by
                by_contra hne0
                have hzero : Q_fps.coeff v = 0 :=
                  coeff_eq_zero_of_nonADeg_lt a cf.isPoly_Q
                    (by change nonADeg a Q_fps < nonACount a v; omega)
                rw [FPS.char_coeff_mem hvQ] at hzero
                exact one_ne_zero hzero
              obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a v).mp hcnt0
              have hk0 : k ∈ cf.Q₀ := (cf.hQ₀_iff k).mpr (Finset.mem_coe.mp hvQ)
              rw [hQ0_eq, Finset.mem_singleton] at hk0
              subst hk0
              exact hv rfl
          have hC_step : ∀ u : List A, ∀ c : A,
              (FPS.char C : FPS A ℤ).coeff (u ++ [c]) = P_fps.coeff u - P_fps.coeff (u ++ [c]) := by
            intro u c
            have hne : u ++ [c] ≠ [] := by simp
            have hc := congrArg (fun F : FPS A ℤ => F.coeff (u ++ [c])) cf.factor_eq
            rw [sub_coeff, one_coeff, ite_eq_right hne, sub_zero] at hc
            change _ = (P_fps * (FPS.alpha A - 1) * Q_fps).coeff (u ++ [c]) at hc
            rw [hQ_eq1, mul_one, mul_sub, mul_one, sub_coeff, FPS.mul_alpha_coeff, ite_eq_right hne,
              List.dropLast_concat] at hc
            exact hc
          have hP_pref : ∀ u : List A, ∀ c : A, u ++ [c] ∈ cf.P → u ∈ cf.P := by
            intro u c huc
            have hnn : 0 ≤ (FPS.char C : FPS A ℤ).coeff (u ++ [c]) := by
              rw [FPS.char_coeff]; split_ifs <;> norm_num
            rw [hC_step u c] at hnn
            have h1 : P_fps.coeff (u ++ [c]) = 1 := by
              dsimp [P_fps]; exact FPS.char_coeff_mem (Finset.mem_coe.mpr huc)
            rw [h1] at hnn
            by_contra hu
            have h0 : P_fps.coeff u = 0 := by
              dsimp [P_fps]; exact FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hu)
            omega
          have h4 : [a, β, δ, a] ∈ cf.P := by
            have hCw : (FPS.char C : FPS A ℤ).coeff ([a, β, δ, a] ++ [β]) = 1 :=
              FPS.char_coeff_mem (by simpa using hwC)
            rw [hC_step [a, β, δ, a] β] at hCw
            simp only [List.cons_append, List.nil_append] at hCw
            have hP_le : 0 ≤ P_fps.coeff [a, β, δ, a, β] := by
              dsimp [P_fps]; rw [FPS.char_coeff]; split_ifs <;> norm_num
            by_contra hnot
            have h0 : P_fps.coeff [a, β, δ, a] = 0 := by
              dsimp [P_fps]; exact FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hnot)
            rw [h0] at hCw
            omega
          have h3 : [a, β, δ] ∈ cf.P := hP_pref [a, β, δ] a h4
          have h2 : [a, β] ∈ cf.P := hP_pref [a, β] δ h3
          have h1 : [a] ∈ cf.P := hP_pref [a] β h2
          have h1_mem : 1 ∈ cf.P₀ := (cf.hP₀_iff 1).mpr h1
          rw [hP0_eq, Finset.mem_singleton] at h1_mem
          omega
        · by_cases hP0 : nonADeg a P_fps = 0
          · have hP_deg0 : nonADeg a (FPS.char (cf.P : Set (List A)) : FPS A ℤ) = 0 := hP0
            have hP_eq1 : P_fps = 1 := by
              ext u
              by_cases hu : u = []
              · subst hu
                simp [P_fps, cf.hP0]
              · rw [one_coeff, ite_eq_right hu]
                refine FPS.char_coeff_not_mem (fun huP => ?_)
                have hcnt0 : nonACount a u = 0 := by
                  by_contra hne0
                  have hzero : P_fps.coeff u = 0 :=
                    coeff_eq_zero_of_nonADeg_lt a cf.isPoly_P
                      (by change nonADeg a P_fps < nonACount a u; omega)
                  rw [FPS.char_coeff_mem huP] at hzero
                  exact one_ne_zero hzero
                obtain ⟨k, rfl⟩ := (nonACount_eq_zero_iff_exists_replicate a u).mp hcnt0
                have hk0 : k ∈ cf.P₀ := (cf.hP₀_iff k).mpr (Finset.mem_coe.mp huP)
                rw [hP0_eq, Finset.mem_singleton] at hk0
                subst hk0
                exact hu rfl
            have hc := congrArg (fun F : FPS A ℤ => F.coeff (a :: [β, δ, a, β])) cf.factor_eq
            rw [sub_coeff, one_coeff, ite_eq_right (List.cons_ne_nil a _), sub_zero,
              FPS.char_coeff_mem hwC] at hc
            change 1 = (P_fps * (FPS.alpha A - 1) * Q_fps).coeff (a :: [β, δ, a, β]) at hc
            rw [hP_eq1, one_mul, alpha_sub_one_mul_coeff_cons] at hc
            have hQ_ge : 0 ≤ Q_fps.coeff [a, β, δ, a, β] := by
              dsimp [Q_fps]; rw [FPS.char_coeff]; split_ifs <;> norm_num
            have hQ_deg2 : nonADeg a (FPS.char (cf.Q : Set (List A)) : FPS A ℤ) ≤ 2 := by
              change nonADeg a Q_fps ≤ 2; omega
            have hQ_zero : Q_fps.coeff [β, δ, a, β] = 0 := by
              refine coeff_eq_zero_of_nonADeg_lt a cf.isPoly_Q ?_
              have hcnt3 : nonACount a [β, δ, a, β] = 3 := by simp [hβ, hδ]
              omega
            rw [hQ_zero] at hc
            omega
          · have hPd : nonADeg a P_fps = 1 := by omega
            have hQd : nonADeg a Q_fps = 1 := by omega
            have hwC' : List.replicate 1 a ++ [β] ++ List.replicate 0 a ++ [δ] ++
                List.replicate 1 a ++ [β] ++ List.replicate 0 a ∈ C := by
              simpa using hwC
            obtain ⟨hPab, hQab⟩ :=
              (cf.eq_C3_balanced_iff (le_of_eq hPd) (le_of_eq hQd) hβ hδ hβ 1 0 1 0).mp hwC'
            simp only [List.replicate_one, List.replicate_zero, List.append_nil,
              List.cons_append, List.nil_append] at hPab hQab
            have hPa_not : [a] ∉ cf.P := by
              intro hmem
              have h1 : 1 ∈ cf.P₀ := (cf.hP₀_iff 1).mpr hmem
              rw [hP0_eq, Finset.mem_singleton] at h1
              omega
            have hP_nil : P_fps.coeff [] = 1 :=
              FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hP0)
            have hP_a : P_fps.coeff [a] = 0 :=
              FPS.char_coeff_not_mem (Finset.mem_coe.not.mpr hPa_not)
            have hP_ab : P_fps.coeff [a, β] = 1 :=
              FPS.char_coeff_mem (Finset.mem_coe.mpr hPab)
            have hQ_nil : Q_fps.coeff [] = 1 :=
              FPS.char_coeff_mem (Finset.mem_coe.mpr cf.hQ0)
            have hQ_ab : Q_fps.coeff [a, β] = 1 :=
              FPS.char_coeff_mem (Finset.mem_coe.mpr hQab)
            have hQ_b_le : Q_fps.coeff [β] ≤ 1 := by
              dsimp [Q_fps]; rw [FPS.char_coeff]; split_ifs <;> norm_num
            have hC_nn : 0 ≤ (FPS.char C : FPS A ℤ).coeff [a, β] := by
              rw [FPS.char_coeff]; split_ifs <;> norm_num
            have hfac := congrArg (fun F : FPS A ℤ => F.coeff [a, β]) cf.factor_eq
            rw [sub_coeff, one_coeff, ite_eq_right (List.cons_ne_nil a _), sub_zero] at hfac
            change (FPS.char C : FPS A ℤ).coeff [a, β] =
              (P_fps * (FPS.alpha A - 1) * Q_fps).coeff [a, β] at hfac
            have hrhs : (P_fps * (FPS.alpha A - 1) * Q_fps).coeff [a, β] =
                Q_fps.coeff [β] - 2 := by
              rw [mul_coeff]
              simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
                Fin.sum_univ_three, Fin.isValue]
              have htake0 : ([a, β] : List A).take (0 : Fin 3) = [] := rfl
              have hdrop0 : ([a, β] : List A).drop (0 : Fin 3) = [a, β] := rfl
              have htake1 : ([a, β] : List A).take (1 : Fin 3) = [a] := rfl
              have hdrop1 : ([a, β] : List A).drop (1 : Fin 3) = [β] := rfl
              have htake2 : ([a, β] : List A).take (2 : Fin 3) = [a, β] := rfl
              have hdrop2 : ([a, β] : List A).drop (2 : Fin 3) = [] := rfl
              rw [htake0, hdrop0, htake1, hdrop1, htake2, hdrop2]
              have hc0 : (P_fps * (FPS.alpha A - 1)).coeff [] = -1 := by
                rw [mul_coeff_nil, sub_coeff, FPS.alpha_coeff_nil, one_coeff_nil, hP_nil]
                ring
              have hc1 : (P_fps * (FPS.alpha A - 1)).coeff [a] = 1 := by
                rw [mul_coeff]
                simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
                  Fin.sum_univ_two, Fin.isValue]
                have ht0 : ([a] : List A).take (0 : Fin 2) = [] := rfl
                have hd0 : ([a] : List A).drop (0 : Fin 2) = [a] := rfl
                have ht1 : ([a] : List A).take (1 : Fin 2) = [a] := rfl
                have hd1 : ([a] : List A).drop (1 : Fin 2) = [] := rfl
                rw [ht0, hd0, ht1, hd1, hP_nil, hP_a, sub_coeff, FPS.alpha_coeff,
                  ite_eq_left (by simp), one_coeff_cons, sub_coeff, FPS.alpha_coeff_nil, one_coeff_nil]
                ring
              have hc2 : (P_fps * (FPS.alpha A - 1)).coeff [a, β] = -1 := by
                rw [mul_coeff]
                simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
                  Fin.sum_univ_three, Fin.isValue]
                rw [htake0, hdrop0, htake1, hdrop1, htake2, hdrop2, hP_nil, hP_a, hP_ab,
                  sub_coeff, FPS.alpha_coeff, ite_eq_right (by simp), one_coeff, ite_eq_right (by simp),
                  sub_coeff, FPS.alpha_coeff, ite_eq_left (by simp), one_coeff_cons,
                  sub_coeff, FPS.alpha_coeff_nil, one_coeff_nil]
                ring
              rw [hc0, hc1, hc2, hQ_ab, hQ_nil]
              ring
            omega
    have hne_w : w ≠ [] := by rw [hw_eq]; simp
    have hcap_w : nonACount a w ≤ 3 := by rw [hw_eq]; simp [hβ, hδ]
    have hnon_w : isExceptionalSingleton a w = none := by
      rw [isExceptionalSingleton_eq_none_iff]
      rintro ⟨i, j, β', δ', _, _, _, hj1, heq⟩
      have hj_ne : List.replicate j a ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this; omega
      have hlast1 : w.getLast? = some β := by rw [hw_eq]; simp
      have hlast2 : w.getLast? = some a := by
        rw [heq, List.getLast?_append_of_ne_nil _ hj_ne, List.getLast?_replicate]
        simp [show j ≠ 0 by omega]
      rw [hlast1] at hlast2
      exact hβ (Option.some.inj hlast2)
    have hH_le : heightBound a {w} ≤ 1 := by
      have hset : ({w} : Set (List A)) = {x | x ∈ [w]} := by ext x; simp
      rw [hset, heightBound_eq_finHeightBound]
      have hrun : maxARun a w ≤ 1 := by
        rw [hw_eq]
        simp [maxARun, maxARunAux, hβ, hδ]
      dsimp [finHeightBound]
      omega
    obtain ⟨n, hn1, hn_le, hord⟩ := thm_single_nonexceptional a hne_w hcap_w hnon_w
    have hn_eq : n = 2 * 1 := by
      by_contra hne
      exact hno n (by omega) hord
    rw [← hn_eq]
    exact ⟨hord, by rw [hn_eq]; exact hno⟩

end ExceptionalAsymmetricUpperBound

section ReplayControls

/-- Kernel-verified singleton and multiletter controls from `cubic_replay.py`:
1. `abacaabaa` (`(1,1,2,2)`, `"bcb"` over `Fin 3`): nonexceptional, cap-3 completable at order `3 = H + 1`.
2. `aababaaba` (`(2,1,2,1)`, `"bbb"` over `AB`): sharp `2H = 4` witness & impossibility for `n < 4`.
3. `abababa` (`(1,1,1,1)`, `"bbb"` over `AB`): cap-3 impossible, cap-4 prefix tree at order `2`.
4. `abacada` (`(1,1,1,1)`, `"bcd"` over `Fin 4`): nonexceptional 4-letter control at order `2`.
5. `aabacaaba` (`(2,1,2,1)`, `"bcb"` over `Fin 3`): exceptional asymmetric 3-letter control at order `4`.
6. `abaacabaa` (`(1,2,1,2)`, `"bcb"` over `Fin 3`): reversed exceptional asymmetric 3-letter control at order `4`. -/
theorem replay_singleton_controls :
    HasCapCompletionOrder (0 : Fin 3) 3 3 {([0, 1, 0, 2, 0, 0, 1, 0, 0] : List (Fin 3))} ∧
    (HasCapCompletionOrder AB.a 3 4 {[AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.a, AB.b, AB.a]} ∧
      ∀ n < 4, ¬ HasCapCompletionOrder AB.a 3 n
        {[AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.a, AB.b, AB.a]}) ∧
    (¬ HasCapCompletion AB.a 3 {[AB.a, AB.b, AB.a, AB.b, AB.a, AB.b, AB.a]} ∧
      HasCapCompletionOrder AB.a 4 2 {[AB.a, AB.b, AB.a, AB.b, AB.a, AB.b, AB.a]}) ∧
    HasCapCompletionOrder (0 : Fin 4) 3 2 {([0, 1, 0, 2, 0, 3, 0] : List (Fin 4))} ∧
    HasCapCompletionOrder (0 : Fin 3) 3 4 {([0, 0, 1, 0, 2, 0, 0, 1, 0] : List (Fin 3))} ∧
    HasCapCompletionOrder (0 : Fin 3) 3 4 {([0, 1, 0, 0, 2, 0, 1, 0, 0] : List (Fin 3))} := by
  have h1 : HasCapCompletionOrder (0 : Fin 3) 3 3 {([0, 1, 0, 2, 0, 0, 1, 0, 0] : List (Fin 3))} := by
    have hset : ({([0, 1, 0, 2, 0, 0, 1, 0, 0] : List (Fin 3))} : Set (List (Fin 3))) =
        {w | w ∈ [([0, 1, 0, 2, 0, 0, 1, 0, 0] : List (Fin 3))]} := by
      ext w; simp
    rw [hset]
    refine verifyCapWitness_sound 3 0 3 3
      [[0, 1, 0, 2, 0, 0, 1, 0, 0]]
      [[], [0, 1, 0]]
      [[], [0], [0, 0], [1, 0], [1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0, 0]]
      (by decide +kernel)
  have h2 : HasCapCompletionOrder AB.a 3 4 {[AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.a, AB.b, AB.a]} ∧
      ∀ n < 4, ¬ HasCapCompletionOrder AB.a 3 n
        {[AB.a, AB.a, AB.b, AB.a, AB.b, AB.a, AB.a, AB.b, AB.a]} := by
    simpa using thm_single_sharp_2H AB.a AB.b AB.b (by decide) (by decide) 2 (by omega)
  have h3_neg : ¬ HasCapCompletion AB.a 3 {[AB.a, AB.b, AB.a, AB.b, AB.a, AB.b, AB.a]} := by
    refine thm_single_exceptional_eq_impossible AB.a (i := 1) le_rfl ?_
    exact (isExceptionalSingleton_eq_some_iff AB.a _ 1 1).mpr
      ⟨AB.b, AB.b, by decide, by decide, le_rfl, le_rfl, rfl⟩
  have h3_pos : HasCapCompletionOrder AB.a 4 2 {[AB.a, AB.b, AB.a, AB.b, AB.a, AB.b, AB.a]} := by
    have hset : ({[AB.a, AB.b, AB.a, AB.b, AB.a, AB.b, AB.a]} : Set (List AB)) =
        {w | w ∈ [[AB.a, AB.b, AB.a, AB.b, AB.a, AB.b, AB.a]]} := by
      ext w; simp
    rw [hset]
    refine verifyCapWitnessAB_sound AB.a 4 2
      [[AB.a, AB.b, AB.a, AB.b, AB.a, AB.b, AB.a]]
      [[], [AB.a], [AB.a, AB.b], [AB.a, AB.b, AB.a], [AB.a, AB.b, AB.a, AB.b],
       [AB.a, AB.b, AB.a, AB.b, AB.a], [AB.a, AB.b, AB.a, AB.b, AB.a, AB.b]]
      [[]]
      (by decide +kernel)
  have h4 : HasCapCompletionOrder (0 : Fin 4) 3 2 {([0, 1, 0, 2, 0, 3, 0] : List (Fin 4))} := by
    have hset : ({([0, 1, 0, 2, 0, 3, 0] : List (Fin 4))} : Set (List (Fin 4))) =
        {w | w ∈ [([0, 1, 0, 2, 0, 3, 0] : List (Fin 4))]} := by
      ext w; simp
    rw [hset]
    refine verifyCapWitness_sound 4 0 3 2
      [[0, 1, 0, 2, 0, 3, 0]]
      [[], [0, 1, 0]]
      [[], [0], [1, 0], [3, 0], [0, 3, 0]]
      (by decide +kernel)
  have h5 : HasCapCompletionOrder (0 : Fin 3) 3 4 {([0, 0, 1, 0, 2, 0, 0, 1, 0] : List (Fin 3))} := by
    have hset : ({([0, 0, 1, 0, 2, 0, 0, 1, 0] : List (Fin 3))} : Set (List (Fin 3))) =
        {w | w ∈ [([0, 0, 1, 0, 2, 0, 0, 1, 0] : List (Fin 3))]} := by
      ext w; simp
    rw [hset]
    refine verifyCapWitness_sound 3 0 3 4
      [[0, 0, 1, 0, 2, 0, 0, 1, 0]]
      [[], [0, 0],
       [0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0],
       [0, 0, 1, 0, 2], [0, 0, 1, 0, 2, 0], [0, 0, 1, 0, 2, 0, 0], [0, 0, 1, 0, 2, 0, 0, 0]]
      [[], [0]]
      (by decide +kernel)
  have h6 : HasCapCompletionOrder (0 : Fin 3) 3 4 {([0, 1, 0, 0, 2, 0, 1, 0, 0] : List (Fin 3))} := by
    have hset : ({([0, 1, 0, 0, 2, 0, 1, 0, 0] : List (Fin 3))} : Set (List (Fin 3))) =
        {w | w ∈ [([0, 1, 0, 0, 2, 0, 1, 0, 0] : List (Fin 3))]} := by
      ext w; simp
    rw [hset]
    refine verifyCapWitness_sound 3 0 3 4
      [[0, 1, 0, 0, 2, 0, 1, 0, 0]]
      [[], [0]]
      [[], [0, 0],
       [1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0],
       [2, 0, 1, 0, 0], [0, 2, 0, 1, 0, 0], [0, 0, 2, 0, 1, 0, 0], [0, 0, 0, 2, 0, 1, 0, 0]]
      (by decide +kernel)
  exact ⟨h1, h2, ⟨h3_neg, h3_pos⟩, h4, h5, h6⟩

end ReplayControls

end SharpCubicCodeCompletion
