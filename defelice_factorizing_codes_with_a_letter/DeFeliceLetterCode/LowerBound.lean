module

public import DeFeliceLetterCode.Defs
public import DeFeliceLetterCode.TwoTermFactor

@[expose] public section

/-!
# The Sharp Lower Bound (`DeFeliceLetterCode`)

This module formalizes Section 4 (*The sharp lower bound*) of the report for every
finite alphabet `A` of size `q ≥ 2`, without any single-letter codeword hypothesis:
1. `generatedPos_of_left_card_one` and `generatedPos_of_right_card_one`:
   positive factorizations with a 1-term left or right factor correspond to finite maximal
   suffix or prefix codes, respectively (`GeneratedPos C`).
2. `generatedPos_of_prefixClosed_left` and `generatedPos_of_suffixClosed_right`:
   whenever the support of `P` is prefix-closed (resp. the support of `S` is suffix-closed),
   `C` is a composition of a prefix code and a suffix code (`GeneratedPos C`).
3. `three_by_three_generatedPos`:
   if `C ⊆ A*` (`2 ≤ |A|`) is a finite maximal code with a `3 × 3` positive factorization
   `IsPosFactorization C P S`, then `GeneratedPos C`.
4. `general_lt_min_generatedPos`:
   every finite maximal code `C ⊆ A*` (`2 ≤ |A|`) with `< 1 + 12(|A| - 1)` words that
   positively factorizes belongs to `GeneratedPos`.
5. Backwards-compatible binary specializations `binary_three_by_three_generatedPos` and
   `binary_lt13_generatedPos`.
-/

set_option autoImplicit false

namespace DeFeliceLetterCode

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section CardinalityOneFactors

private theorem eq_one_of_ncard_eq_one {A : Type*} {F : FPS A ℤ}
    (hFp : F.IsPoly) (h0 : F.coeff [] = 1) (hcard : (wsSupport F.coeff).ncard = 1) :
    F = 1 := by
  classical
  have hfin_card : hFp.toFinset.card = 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hFp]
    exact hcard
  have hnil_mem : ([] : List A) ∈ hFp.toFinset := hFp.mem_toFinset.mpr (by simp [h0])
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hfin_card
  have hwnil : w = [] := by
    have hmem := hnil_mem
    rw [hw, Finset.mem_singleton] at hmem
    exact hmem.symm
  subst hwnil
  ext u
  rw [one_coeff]
  by_cases hu : u = []
  · subst hu; simp [h0]
  · simp only [ite_eq_right hu]
    by_contra hne
    have hmem : u ∈ hFp.toFinset := hFp.mem_toFinset.mpr hne
    rw [hw, Finset.mem_singleton] at hmem
    exact hu hmem

private theorem not_mem_nil_of_isPosFactorization {A : Type*} {C : Set (List A)} {P S : FPS A ℤ}
    (hPQ : IsPosFactorization C P S) : [] ∉ C := by
  intro hmem
  have h0 := congrArg (fun F : FPS A ℤ => F.coeff []) hPQ.eq
  simp only [sub_coeff, FPS.char_coeff_mem hmem, one_coeff_nil, mul_coeff_nil,
    FPS.alpha_coeff_nil, hPQ.nilP, hPQ.nilQ] at h0
  omega

theorem generatedPos_of_left_card_one {A : Type*} [Fintype A]
    {C : Set (List A)} {P S : FPS A ℤ}
    (hPQ : IsPosFactorization C P S) (hcard1 : (wsSupport P.coeff).ncard = 1) :
    GeneratedPos C := by
  have hC0 : [] ∉ C := not_mem_nil_of_isPosFactorization hPQ
  have hP1 : P = 1 := eq_one_of_ncard_eq_one hPQ.polyP hPQ.nilP hcard1
  rw [hP1] at hPQ
  obtain ⟨hCfin, hCmax, hCsuf⟩ := (suffix_iff_left_factor_one hC0).mpr ⟨S, hPQ⟩
  exact Generated.baseSuffix hCfin hCmax hCsuf

theorem generatedPos_of_right_card_one {A : Type*} [Fintype A]
    {C : Set (List A)} {P S : FPS A ℤ}
    (hPQ : IsPosFactorization C P S) (hcard1 : (wsSupport S.coeff).ncard = 1) :
    GeneratedPos C := by
  have hC0 : [] ∉ C := not_mem_nil_of_isPosFactorization hPQ
  have hS1 : S = 1 := eq_one_of_ncard_eq_one hPQ.polyQ hPQ.nilQ hcard1
  rw [hS1] at hPQ
  obtain ⟨hCfin, hCmax, hCpref⟩ := (prefix_iff_right_factor_one hC0).mpr ⟨P, hPQ⟩
  exact Generated.basePrefix hCfin hCmax hCpref

end CardinalityOneFactors

section PrefixAndSuffixClosed

private theorem eq_char_wsSupport_of_zeroOne {A : Type*} {F : FPS A ℤ}
    (h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1) :
    F = FPS.char (wsSupport F.coeff) := by
  ext w
  rw [FPS.char_coeff]
  rcases h01 w with h0 | h1
  · have hnot : w ∉ wsSupport F.coeff := fun hm => hm h0
    simp [hnot, h0]
  · have hmem : w ∈ wsSupport F.coeff := by simp [mem_wsSupport, h1]
    simp [hmem, h1]

private theorem unpack_char_mul_nonneg {A : Type*} (Y S_set : Set (List A)) {w : List A}
    (hpos : 1 ≤ (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff w) :
    ∃ y ∈ Y, ∃ s ∈ S_set, w = y ++ s := by
  classical
  rw [mul_coeff] at hpos
  by_contra hnot
  have hzero :
      ∑ i : Fin (w.length + 1),
        (FPS.char Y : FPS A ℤ).coeff (w.take i) * (FPS.char S_set : FPS A ℤ).coeff (w.drop i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hy : w.take i ∈ Y
    · by_cases hs : w.drop i ∈ S_set
      · exfalso
        exact hnot ⟨w.take i, hy, w.drop i, hs, (List.take_append_drop i w).symm⟩
      · simp [FPS.char_coeff_not_mem hs]
    · simp [FPS.char_coeff_not_mem hy]
  omega

theorem generatedPos_of_prefixClosed_left {A : Type*} [Fintype A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P S : FPS A ℤ} (hPS : IsPosFactorization C P S)
    (hclosed : ∀ p ∈ wsSupport P.coeff, ∀ u, u <+: p → u ∈ wsSupport P.coeff) :
    GeneratedPos C := by
  classical
  obtain ⟨hP01, hQ01⟩ := PosFactorizing.char_factors hCmax hPS
  let P_set := wsSupport P.coeff
  let S_set := wsSupport S.coeff
  have hP_char : P = FPS.char P_set := eq_char_wsSupport_of_zeroOne hP01
  have hS_char : S = FPS.char S_set := eq_char_wsSupport_of_zeroOne hQ01
  have hSfin : S_set.Finite := hPS.polyQ
  have hnilP : ([] : List A) ∈ P_set := by simp [P_set, mem_wsSupport, hPS.nilP]
  have hnilS : ([] : List A) ∈ S_set := by simp [S_set, mem_wsSupport, hPS.nilQ]
  have hP_pref : ∀ {p q : List A}, p ∈ P_set → q <+: p → q ∈ P_set :=
    fun {p q} hp hqp => hclosed p hp q hqp
  let Y' : Set (List A) := {y | y ∉ P_set ∧ ∃ p ∈ P_set, ∃ c : A, y = p ++ [c]}
  have hY'_nil : ([] : List A) ∉ Y' := by
    rintro ⟨_, p, _, c, heq⟩
    simp at heq
  have hY'_drop : ∀ {y : List A}, y ∈ Y' → y.dropLast ∈ P_set := by
    rintro y ⟨_, p, hp, c, rfl⟩
    simpa using hp
  have hY'_proper_pref : ∀ {y q : List A}, y ∈ Y' → q <+: y → q ≠ y → q ∈ P_set := by
    intro y q hy hqy hne
    rcases hqy with ⟨s, hs⟩
    have hs_ne : s ≠ [] := fun h => hne (by simpa [h] using hs)
    have hq_drop : q <+: y.dropLast := by
      refine ⟨s.dropLast, ?_⟩
      have h1 := congrArg List.dropLast hs
      rw [List.dropLast_append_of_ne_nil hs_ne] at h1
      exact h1
    exact hP_pref (hY'_drop hy) hq_drop
  have hY'_prefix : IsPrefixCode Y' := by
    refine ⟨fun y hy hnil => hY'_nil (hnil ▸ hy), fun y₁ hy₁ y₂ hy₂ hpref => ?_⟩
    by_contra hne
    exact hy₁.1 (hY'_proper_pref hy₂ hpref hne)
  have hY'_eq : (FPS.char Y' : FPS A ℤ) - 1 = P * (FPS.alpha A - 1) * 1 := by
    rw [hP_char, mul_one, mul_sub, mul_one, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
    ext x
    rw [add_coeff, add_coeff, one_coeff, FPS.mul_alpha_coeff]
    cases x with
    | nil =>
      simp [FPS.char_coeff_not_mem hY'_nil, FPS.char_coeff_mem hnilP]
    | cons c₀ t =>
      set x := c₀ :: t
      have hx_ne : x ≠ [] := List.cons_ne_nil c₀ t
      rw [ite_eq_right hx_ne, ite_eq_right hx_ne, add_zero]
      by_cases hxP : x ∈ P_set
      · have hxY' : x ∉ Y' := fun hy => hy.1 hxP
        have hdrop : x.dropLast ∈ P_set := hP_pref hxP (List.dropLast_prefix x)
        simp [FPS.char_coeff_not_mem hxY', FPS.char_coeff_mem hxP, FPS.char_coeff_mem hdrop]
      · by_cases hdrop : x.dropLast ∈ P_set
        · have hxY' : x ∈ Y' := ⟨hxP, x.dropLast, hdrop, x.getLast hx_ne,
            (List.dropLast_append_getLast hx_ne).symm⟩
          simp [FPS.char_coeff_mem hxY', FPS.char_coeff_not_mem hxP, FPS.char_coeff_mem hdrop]
        · have hxY' : x ∉ Y' := fun hy => hdrop (hY'_drop hy)
          simp [FPS.char_coeff_not_mem hxY', FPS.char_coeff_not_mem hxP,
            FPS.char_coeff_not_mem hdrop]
  have hY'_fin_max : Y'.Finite ∧ IsMaximalCode Y' := by
    obtain ⟨hf, hm, _⟩ := char_maximalCode_of_factorization hY'_nil
      (hP_char ▸ hPS.polyP) FPS.isPoly_one hY'_eq
    exact ⟨hf, hm⟩
  have hY'_fin : Y'.Finite := hY'_fin_max.1
  have hY'_max : IsMaximalCode Y' := hY'_fin_max.2
  have hY'_gen : GeneratedPos Y' := Generated.basePrefix hY'_fin hY'_max hY'_prefix
  have hCS_eq :
      (FPS.char C : FPS A ℤ) + FPS.char S_set = 1 + FPS.char Y' * FPS.char S_set := by
    have h1 := hPS.eq
    have hY'_eq' : P * (FPS.alpha A - 1) = FPS.char Y' - 1 := by
      simpa [mul_one] using hY'_eq.symm
    have h2 : FPS.char C - 1 = (FPS.char Y' - 1) * S := by
      calc FPS.char C - 1 = P * (FPS.alpha A - 1) * S := h1
        _ = (FPS.char Y' - 1) * S := by rw [hY'_eq']
    rw [hS_char, sub_mul, one_mul] at h2
    ext w
    have hw := congrArg (fun F : FPS A ℤ => F.coeff w) h2
    simp only [sub_coeff] at hw
    rw [add_coeff, add_coeff]
    linarith
  have h_nn_C : ∀ w, 0 ≤ (FPS.char C : FPS A ℤ).coeff w := fun w => by
    rw [FPS.char_coeff]; split_ifs <;> decide
  have h_nn_S : ∀ w, 0 ≤ (FPS.char S_set : FPS A ℤ).coeff w := fun w => by
    rw [FPS.char_coeff]; split_ifs <;> decide
  let T := ↥Y'
  have : Finite T := Set.Finite.to_subtype hY'_fin
  let : Fintype T := Fintype.ofFinite T
  let φ : T → List A := Subtype.val
  have hφ_inj : Function.Injective φ := Subtype.val_injective
  have hrangeY' : Set.range φ = Y' := Subtype.range_val
  have hS_in_range : S_set ⊆ Set.range (wordLift φ) := by
    have hS_aux : ∀ n : ℕ, ∀ s : List A, s.length = n → s ∈ S_set → s ∈ Set.range (wordLift φ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hlen hs
        by_cases hs0 : s = []
        · subst hs0; exact ⟨[], rfl⟩
        · have hs_eval := congrArg (fun F : FPS A ℤ => F.coeff s) hCS_eq
          simp only [add_coeff, one_coeff, ite_eq_right hs0, zero_add, FPS.char_coeff_mem hs] at hs_eval
          have hYS : 1 ≤ (FPS.char Y' * FPS.char S_set : FPS A ℤ).coeff s := by
            have := h_nn_C s; linarith
          obtain ⟨y, hy, s', hs', hs_eq⟩ := unpack_char_mul_nonneg Y' S_set hYS
          have hy_ne : y ≠ [] := fun h => hY'_nil (h ▸ hy)
          have hy_pos : 0 < y.length := List.length_pos_iff.mpr hy_ne
          have hs'_lt : s'.length < n := by
            have := congrArg List.length hs_eq
            rw [List.length_append, hlen] at this
            omega
          obtain ⟨ws, hws⟩ := ih s'.length hs'_lt s' rfl hs'
          refine ⟨⟨y, hy⟩ :: ws, ?_⟩
          rw [wordLift_cons, hws, ← hs_eq]
    intro s hs
    exact hS_aux s.length s rfl hs
  have hC_in_range : C ⊆ Set.range (wordLift φ) := by
    intro c hc
    have hc_ne : c ≠ [] := hCmax.isCode.ne_nil hc
    have hc_eval := congrArg (fun F : FPS A ℤ => F.coeff c) hCS_eq
    simp only [add_coeff, one_coeff, ite_eq_right hc_ne, zero_add, FPS.char_coeff_mem hc] at hc_eval
    have hYS : 1 ≤ (FPS.char Y' * FPS.char S_set : FPS A ℤ).coeff c := by
      have := h_nn_S c; linarith
    obtain ⟨y, hy, s, hs, hc_eq⟩ := unpack_char_mul_nonneg Y' S_set hYS
    obtain ⟨ws, hws⟩ := hS_in_range hs
    refine ⟨⟨y, hy⟩ :: ws, ?_⟩
    rw [wordLift_cons, hws, ← hc_eq]
  let X : Set (List T) := wordLift φ ⁻¹' C
  let S_tok : Set (List T) := wordLift φ ⁻¹' S_set
  have hwl_inj : Function.Injective (wordLift φ) :=
    wordLift_injective hφ_inj (hrangeY'.symm ▸ hY'_prefix.isCode)
  have hX_img : wordLift φ '' X = C := Set.image_preimage_eq_iff.mpr hC_in_range
  have hS_img : wordLift φ '' S_tok = S_set := Set.image_preimage_eq_iff.mpr hS_in_range
  have hXfin : X.Finite := hCfin.preimage hwl_inj.injOn
  have hStok_fin : S_tok.Finite := hSfin.preimage hwl_inj.injOn
  have hX0 : [] ∉ X := by
    intro hmem
    exact hCmax.isCode.ne_nil hmem rfl
  have hStok0 : [] ∈ S_tok := by
    change wordLift φ [] ∈ S_set
    simpa using hnilS
  have hlift_coeff : ∀ {F : FPS T ℤ}, F.IsPoly → ∀ ws : List T,
      (liftPoly φ F).coeff (wordLift φ ws) = F.coeff ws := by
    intro F hF ws
    rw [liftPoly_eq_sum_of_subset φ hF Finset.Subset.rfl, sum_coeff]
    by_cases hws : ws ∈ hF.toFinset
    · rw [Finset.sum_eq_single ws]
      · simp
      · intro u _ hu
        rw [FPS.single_coeff_of_ne (fun h => hu (hwl_inj h).symm)]
      · intro hnot; exact absurd hws hnot
    · have h0 : F.coeff ws = 0 := by
        by_contra hne
        exact hws (hF.mem_toFinset.mpr hne)
      rw [h0, Finset.sum_eq_zero]
      intro u hu
      have hne : u ≠ ws := fun h => hws (h ▸ hu)
      rw [FPS.single_coeff_of_ne (fun h => hne (hwl_inj h).symm)]
  have hlift_X :
      liftPoly φ ((FPS.char X : FPS T ℤ) - 1) =
        liftPoly φ ((FPS.alpha T - 1) * FPS.char S_tok) := by
    rw [liftPoly_sub φ (FPS.isPoly_char_of_finite hXfin) FPS.isPoly_one,
      liftPoly_char φ hXfin hwl_inj, liftPoly_one, hX_img,
      liftPoly_mul φ (FPS.isPoly_alpha.sub FPS.isPoly_one) (FPS.isPoly_char_of_finite hStok_fin),
      liftPoly_sub φ FPS.isPoly_alpha FPS.isPoly_one, liftPoly_alpha hφ_inj, liftPoly_one,
      hrangeY', liftPoly_char φ hStok_fin hwl_inj, hS_img]
    ext w
    have hw := congrArg (fun F : FPS A ℤ => F.coeff w) hCS_eq
    simp only [add_coeff, sub_coeff, sub_mul, one_mul] at hw ⊢
    linarith
  have hX_eq : (FPS.char X : FPS T ℤ) - 1 = 1 * (FPS.alpha T - 1) * FPS.char S_tok := by
    rw [one_mul]
    ext ws
    have hpolyL : ((FPS.char X : FPS T ℤ) - 1).IsPoly :=
      (FPS.isPoly_char_of_finite hXfin).sub FPS.isPoly_one
    have hpolyR : ((FPS.alpha T - 1) * FPS.char S_tok : FPS T ℤ).IsPoly :=
      (FPS.isPoly_alpha.sub FPS.isPoly_one).mul (FPS.isPoly_char_of_finite hStok_fin)
    rw [← hlift_coeff hpolyL ws, ← hlift_coeff hpolyR ws, hlift_X]
  have hX_fact : IsPosFactorization X 1 (FPS.char S_tok) :=
    ⟨⟨FPS.isPoly_one, FPS.isPoly_char_of_finite hStok_fin, one_coeff_nil,
      FPS.char_coeff_mem hStok0, hX_eq⟩,
      fun ws => by simp only [one_coeff]; split_ifs <;> decide,
      fun ws => by simp only [FPS.char_coeff]; split_ifs <;> decide⟩
  obtain ⟨hXfin', hXmax', hXsuf'⟩ := (suffix_iff_left_factor_one hX0).mpr ⟨FPS.char S_tok, hX_fact⟩
  have hX_gen : GeneratedPos X := Generated.baseSuffix hXfin' hXmax' hXsuf'
  rw [← hX_img]
  exact Generated.comp φ hφ_inj hX_gen (hrangeY'.symm ▸ hY'_gen)

theorem generatedPos_of_suffixClosed_right {A : Type*} [Fintype A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P S : FPS A ℤ} (hPS : IsPosFactorization C P S)
    (hclosed : ∀ s ∈ wsSupport S.coeff, ∀ u, u <:+ s → u ∈ wsSupport S.coeff) :
    GeneratedPos C := by
  have hC'_fin : (List.reverse '' C).Finite := hCfin.image List.reverse
  have hC'_max : IsMaximalCode (List.reverse '' C) := isMaximalCode_reverse hCmax
  have hPS' : IsPosFactorization (List.reverse '' C) (revFPS S) (revFPS P) :=
    isPosFactorization_reverse_iff.mpr hPS
  have hclosed' : ∀ p ∈ wsSupport (revFPS S).coeff, ∀ u, u <+: p →
      u ∈ wsSupport (revFPS S).coeff := by
    intro p hp u hup
    simp only [mem_wsSupport, revFPS_coeff] at hp ⊢
    have hrev_suf : u.reverse <:+ p.reverse := by
      rcases hup with ⟨t, ht⟩
      refine ⟨t.reverse, ?_⟩
      have := congrArg List.reverse ht
      simpa using this
    exact hclosed p.reverse hp u.reverse hrev_suf
  exact Generated.reverse_iff.mp
    (generatedPos_of_prefixClosed_left hC'_fin hC'_max hPS' hclosed')

end PrefixAndSuffixClosed

section ThreeByThreeCase

private theorem coeff_singleton_of_isPosFactorization {A : Type*} [Fintype A]
    {C : Set (List A)} {P S : FPS A ℤ} (hPQ : IsPosFactorization C P S) (x : A) :
    (FPS.char C : FPS A ℤ).coeff [x] = 1 - P.coeff [x] - S.coeff [x] := by
  classical
  have hx := congrArg (fun F : FPS A ℤ => F.coeff [x]) hPQ.eq
  rw [sub_coeff, one_coeff, ite_eq_right (List.cons_ne_nil x []), sub_zero] at hx
  rw [hx, mul_coeff, List.length_singleton, Fin.sum_univ_two]
  have hPA0 : (P * (FPS.alpha A - 1)).coeff [] = -1 := by
    rw [mul_coeff_nil, sub_coeff, FPS.alpha_coeff_nil, one_coeff_nil, hPQ.nilP]
    ring
  have hPAx : (P * (FPS.alpha A - 1)).coeff [x] = 1 - P.coeff [x] := by
    rw [mul_coeff, List.length_singleton, Fin.sum_univ_two]
    simp [sub_coeff, one_coeff, hPQ.nilP]
    ring
  simp [hPA0, hPAx, hPQ.nilQ]
  ring

private theorem code_of_all_letters_prefix {A : Type*}
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    (hletters : ∀ x : A, [x] ∈ C) :
    GeneratedPos C := by
  have hflat_map : ∀ w : List A, (w.map (fun c => [c])).flatten = w := by
    intro w
    induction w with
    | nil => rfl
    | cons c cs ih => simp [ih]
  have hpref : IsPrefixCode C := by
    refine ⟨fun x hx => hCmax.isCode.ne_nil hx, fun x hx y hy hxy => ?_⟩
    have hlen1 : ∀ w ∈ C, w.length = 1 := by
      intro w hw
      let ws : List (List A) := w.map (fun c => [c])
      have hws : ∀ z ∈ ws, z ∈ C := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
        exact hletters c
      have hflat : ws.flatten = ([w] : List (List A)).flatten := by
        simp only [ws, List.flatten_singleton, hflat_map]
      have heq := hCmax.isCode.unique hws (fun z hz => by
        rw [List.mem_singleton.mp hz]; exact hw) hflat
      have hlen := congrArg List.length heq
      simpa [ws] using hlen
    rcases hxy with ⟨s, hs⟩
    have hx1 := hlen1 x hx
    have hy1 := hlen1 y hy
    have hs0 : s.length = 0 := by
      have hlen := congrArg List.length hs
      rw [List.length_append] at hlen
      omega
    have hs_nil : s = [] := List.eq_nil_of_length_eq_zero hs0
    simpa [hs_nil] using hs
  exact Generated.basePrefix hCfin hCmax hpref

private theorem exists_three_elems_of_ncard_three {A : Type*} {S : Set (List A)}
    (hSfin : S.Finite) (hnil : [] ∈ S) (hcard3 : S.ncard = 3) :
    ∃ x y : List A, x ≠ y ∧ x ≠ [] ∧ y ≠ [] ∧ S = {[], x, y} := by
  classical
  have hfin_card : hSfin.toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card _ hSfin]
    exact hcard3
  have hnil_mem : ([] : List A) ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr hnil
  have herase_card : (hSfin.toFinset.erase []).card = 2 := by
    rw [Finset.card_erase_of_mem hnil_mem, hfin_card]
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp herase_card
  have hx_mem : x ∈ hSfin.toFinset.erase [] := by rw [heq]; simp
  have hy_mem : y ∈ hSfin.toFinset.erase [] := by rw [heq]; simp
  have hx_ne : x ≠ [] := (Finset.mem_erase.mp hx_mem).1
  have hy_ne : y ≠ [] := (Finset.mem_erase.mp hy_mem).1
  refine ⟨x, y, hxy, hx_ne, hy_ne, ?_⟩
  ext w
  rw [← hSfin.mem_toFinset]
  by_cases hw : w = []
  · subst hw; simp [hnil_mem]
  · have : w ∈ hSfin.toFinset ↔ w ∈ hSfin.toFinset.erase [] := by
      simp [Finset.mem_erase, hw]
    rw [this, heq]
    simp [hw]

private theorem exists_three_elems_with {A : Type*} {S : Set (List A)}
    (hfin : S.Finite) {x₀ : List A} (hnil : [] ∈ S) (hx₀ : x₀ ∈ S) (hx₀_ne : x₀ ≠ [])
    (hcard3 : S.ncard = 3) :
    ∃ u : List A, u ≠ [] ∧ u ≠ x₀ ∧ S = {[], x₀, u} := by
  classical
  have hfin_card : hfin.toFinset.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard3
  have hnil_mem : ([] : List A) ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnil
  have hx₀_mem : x₀ ∈ hfin.toFinset.erase [] :=
    Finset.mem_erase.mpr ⟨hx₀_ne, hfin.mem_toFinset.mpr hx₀⟩
  have herase1 : (hfin.toFinset.erase []).card = 2 := by
    rw [Finset.card_erase_of_mem hnil_mem, hfin_card]
  have herase2 : ((hfin.toFinset.erase []).erase x₀).card = 1 := by
    rw [Finset.card_erase_of_mem hx₀_mem, herase1]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp herase2
  have hu_mem : u ∈ (hfin.toFinset.erase []).erase x₀ := by
    rw [hu_eq]; exact Finset.mem_singleton_self u
  have hux₀ : u ≠ x₀ := (Finset.mem_erase.mp hu_mem).1
  have hunil : u ≠ [] := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_mem).2).1
  refine ⟨u, hunil, hux₀, ?_⟩
  ext w
  rw [← hfin.mem_toFinset]
  by_cases hw0 : w = []
  · subst hw0; simp [hnil_mem]
  · by_cases hwx : w = x₀
    · subst hwx; simp [hfin.mem_toFinset.mpr hx₀]
    · have : w ∈ hfin.toFinset ↔ w ∈ (hfin.toFinset.erase []).erase x₀ := by
        simp [Finset.mem_erase, hw0, hwx]
      rw [this, hu_eq]
      simp [hw0, hwx]

private theorem char_Y_sub_one_eq_gen {A : Type*} [Fintype A] (b : A) :
    let Y : Set (List A) := {w | (∃ x : A, x ≠ b ∧ w = [x]) ∨ (∃ x : A, w = [b, x])}
    (1 + FPS.single [b] (1 : ℤ)) * (FPS.alpha A - 1) = FPS.char Y - 1 := by
  classical
  intro Y
  ext w
  rw [mul_coeff, sub_coeff, one_coeff]
  rcases w with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, ts⟩⟩⟩
  · have hYnot : ([] : List A) ∉ Y := by simp [Y]
    simp [FPS.char_coeff_not_mem hYnot]
  · rw [show ([c₁] : List A).length + 1 = 2 from rfl, Fin.sum_univ_two]
    have hYmem : [c₁] ∈ Y ↔ c₁ ≠ b := by
      simp only [Y, Set.mem_ofPred_eq, List.cons.injEq, and_true]
      constructor
      · rintro (⟨x, hxb, rfl⟩ | ⟨x, _, h⟩)
        · exact hxb
        · simp at h
      · intro h
        exact Or.inl ⟨c₁, h, rfl⟩
    by_cases hc : c₁ = b
    · subst hc
      have hnot : [c₁] ∉ Y := by simp [hYmem]
      simp [FPS.single_coeff, one_coeff, FPS.char_coeff_not_mem hnot]
    · have hmem : [c₁] ∈ Y := hYmem.mpr hc
      simp [FPS.single_coeff, one_coeff, FPS.char_coeff_mem hmem, hc]
  · rw [show ([c₁, c₂] : List A).length + 1 = 3 from rfl, Fin.sum_univ_three]
    have hYmem : [c₁, c₂] ∈ Y ↔ c₁ = b := by
      simp only [Y, Set.mem_ofPred_eq, List.cons.injEq, and_true]
      constructor
      · rintro (⟨x, _, _, h⟩ | ⟨x, rfl, _⟩)
        · simp at h
        · rfl
      · rintro rfl
        exact Or.inr ⟨c₂, rfl, rfl⟩
    by_cases hc : c₁ = b
    · subst hc
      have hmem : [c₁, c₂] ∈ Y := hYmem.mpr rfl
      simp [FPS.alpha_coeff, FPS.single_coeff, one_coeff, FPS.char_coeff_mem hmem]
    · have hnot : [c₁, c₂] ∉ Y := by simp [hYmem, hc]
      simp [FPS.alpha_coeff, FPS.single_coeff, one_coeff, FPS.char_coeff_not_mem hnot, hc]
  · have hYnot : c₁ :: c₂ :: c₃ :: ts ∉ Y := by simp [Y]
    rw [FPS.char_coeff_not_mem hYnot, ite_eq_right (List.cons_ne_nil _ _), sub_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    set k := i.val
    have hk_le : k ≤ (c₁ :: c₂ :: c₃ :: ts).length := Nat.lt_succ_iff.mp i.isLt
    have htake : ((c₁ :: c₂ :: c₃ :: ts).take k).length = k := by
      rw [List.length_take, Nat.min_eq_left hk_le]
    have h1 : (1 + FPS.single [b] (1 : ℤ)).coeff ((c₁ :: c₂ :: c₃ :: ts).take k) = 0 ∨
        (FPS.alpha A - 1 : FPS A ℤ).coeff ((c₁ :: c₂ :: c₃ :: ts).drop k) = 0 := by
      by_cases hk0 : k = 0
      · right
        rw [sub_coeff, hk0, List.drop_zero, FPS.alpha_coeff, one_coeff]
        simp
      · by_cases hk1 : k = 1
        · right
          rw [sub_coeff, hk1, List.drop_succ_cons, List.drop_zero, FPS.alpha_coeff, one_coeff]
          simp
        · left
          rw [add_coeff, one_coeff, FPS.single_coeff]
          have hne0 : (c₁ :: c₂ :: c₃ :: ts).take k ≠ [] := by
            intro h
            have hl := congrArg List.length h
            rw [htake] at hl
            exact hk0 hl
          have hneb : (c₁ :: c₂ :: c₃ :: ts).take k ≠ [b] := by
            intro h
            have hl := congrArg List.length h
            rw [htake] at hl
            exact hk1 hl
          rw [ite_eq_right hne0, ite_eq_right hneb, add_zero]
    rcases h1 with h | h <;> simp [h]

private theorem unpack_single_alpha_char {A : Type*} [Fintype A] (u : List A) (S_set : Set (List A))
    {w : List A}
    (hpos : 1 ≤ (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff w) :
    ∃ c : A, ∃ s ∈ S_set, w = u ++ [c] ++ s := by
  classical
  rw [mul_assoc, FPS.single_mul_coeff] at hpos
  split_ifs at hpos with hu
  · rw [one_mul, mul_coeff] at hpos
    set t := w.drop u.length
    by_contra hnot
    have hzero :
        ∑ i : Fin (t.length + 1),
          (FPS.alpha A : FPS A ℤ).coeff (t.take i) *
            (FPS.char S_set : FPS A ℤ).coeff (t.drop i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : (t.take i).length = 1
      · rcases List.length_eq_one_iff.mp hi with ⟨c, hc⟩
        by_cases hs : t.drop i ∈ S_set
        · exfalso
          apply hnot
          refine ⟨c, t.drop i, hs, ?_⟩
          rcases hu with ⟨t', ht'⟩
          have ht_eq : t = t' := by
            dsimp [t]
            rw [← ht', List.drop_left]
          calc w = u ++ t := by rw [← ht', ht_eq]
            _ = u ++ (t.take i ++ t.drop i) := by rw [List.take_append_drop]
            _ = u ++ ([c] ++ t.drop i) := by rw [hc]
            _ = u ++ [c] ++ t.drop i := by rw [List.append_assoc]
        · simp [FPS.char_coeff_not_mem hs]
      · have hne1 : min (i : ℕ) t.length ≠ 1 := by
          intro h
          exact hi (by simpa [List.length_take] using h)
        simp [FPS.alpha_coeff, hne1]
    omega
  · omega

private theorem three_by_three_wlog {A : Type*} [Fintype A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P S : FPS A ℤ} (hPQ : IsPosFactorization C P S)
    (hS3 : (wsSupport S.coeff).ncard = 3)
    (b : A) (u : List A) (hu_len : 2 ≤ u.length)
    (hP_eq_set : wsSupport P.coeff = {[], [b], u}) :
    GeneratedPos C := by
  classical
  obtain ⟨hP01, hQ01⟩ := PosFactorizing.char_factors hCmax hPQ
  let P_set := wsSupport P.coeff
  let S_set := wsSupport S.coeff
  have hP_char : P = FPS.char P_set := eq_char_wsSupport_of_zeroOne hP01
  have hS_char : S = FPS.char S_set := eq_char_wsSupport_of_zeroOne hQ01
  have hSfin : S_set.Finite := hPQ.polyQ
  have hnilS : ([] : List A) ∈ S_set := by simp [S_set, mem_wsSupport, hPQ.nilQ]
  have hunil : u ≠ [] := fun h => by simp [h] at hu_len
  have hub : u ≠ [b] := fun h => by
    have hlen := congrArg List.length h
    simp at hlen
    omega
  have hP_split : P = 1 + FPS.single [b] 1 + FPS.single u 1 := by
    rw [hP_char]
    ext w
    rw [add_coeff, add_coeff, one_coeff, FPS.single_coeff, FPS.single_coeff, FPS.char_coeff]
    have hwP : w ∈ P_set ↔ w = [] ∨ w = [b] ∨ w = u := by
      change w ∈ wsSupport P.coeff ↔ _
      rw [hP_eq_set]
      simp [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hw0 : w = []
    · rw [ite_eq_left (hwP.mpr (Or.inl hw0)), ite_eq_left hw0,
        ite_eq_right (hw0 ▸ (List.cons_ne_nil b []).symm), ite_eq_right (hw0 ▸ hunil.symm)]
      ring
    · by_cases hwb : w = [b]
      · rw [ite_eq_left (hwP.mpr (Or.inr (Or.inl hwb))), ite_eq_right hw0, ite_eq_left hwb,
          ite_eq_right (hwb ▸ hub.symm)]
        ring
      · by_cases hwu : w = u
        · rw [ite_eq_left (hwP.mpr (Or.inr (Or.inr hwu))), ite_eq_right hw0, ite_eq_right hwb, ite_eq_left hwu]
          ring
        · have hwP' : w ∉ P_set := fun h => by
            rcases hwP.mp h with h1 | h1 | h1 <;> contradiction
          rw [ite_eq_right hwP', ite_eq_right hw0, ite_eq_right hwb, ite_eq_right hwu]
          ring
  let Y : Set (List A) := {w | (∃ x : A, x ≠ b ∧ w = [x]) ∨ (∃ x : A, w = [b, x])}
  have hY_len : ∀ y ∈ Y, 1 ≤ y.length ∧ y.length ≤ 2 := by
    rintro y (⟨x, _, rfl⟩ | ⟨x, rfl⟩) <;> simp
  have hY_eq : (1 + FPS.single [b] (1 : ℤ)) * (FPS.alpha A - 1) = FPS.char Y - 1 :=
    char_Y_sub_one_eq_gen b
  have hstar :
      (FPS.char C : FPS A ℤ) + FPS.char S_set + FPS.single u 1 * FPS.char S_set =
        1 + FPS.char Y * FPS.char S_set + FPS.single u 1 * FPS.alpha A * FPS.char S_set := by
    have h1 : (FPS.char C : FPS A ℤ) - 1 =
        (FPS.char Y - 1) * FPS.char S_set + FPS.single u 1 * (FPS.alpha A - 1) * FPS.char S_set := by
      calc (FPS.char C : FPS A ℤ) - 1
          = P * (FPS.alpha A - 1) * S := hPQ.eq
        _ = ((1 + FPS.single [b] 1) * (FPS.alpha A - 1) +
              FPS.single u 1 * (FPS.alpha A - 1)) * FPS.char S_set := by
            rw [hP_split, hS_char, add_mul]
        _ = (FPS.char Y - 1) * FPS.char S_set +
              FPS.single u 1 * (FPS.alpha A - 1) * FPS.char S_set := by
            rw [hY_eq, add_mul]
    rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul] at h1
    ext w
    have hw := congrArg (fun F : FPS A ℤ => F.coeff w) h1
    simp only [sub_coeff, add_coeff] at hw ⊢
    linarith
  have h_nn_C : ∀ w, 0 ≤ (FPS.char C : FPS A ℤ).coeff w := fun w => by
    rw [FPS.char_coeff]; split_ifs <;> decide
  have h_nn_S : ∀ w, 0 ≤ (FPS.char S_set : FPS A ℤ).coeff w := fun w => by
    rw [FPS.char_coeff]; split_ifs <;> decide
  have h_nn_uS : ∀ w, 0 ≤ (FPS.single u (1 : ℤ) * FPS.char S_set).coeff w :=
    fps_mul_nonneg (fps_single_nonneg u (by decide)) h_nn_S
  have h_nn_YS : ∀ w, 0 ≤ (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff w :=
    fps_mul_nonneg (fun w => by rw [FPS.char_coeff]; split_ifs <;> decide) h_nn_S
  have h_nn_uAS : ∀ w, 0 ≤ (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff w :=
    fps_mul_nonneg (fps_mul_nonneg (fps_single_nonneg u (by decide))
      (fun w => by rw [FPS.alpha_coeff]; split_ifs <;> decide)) h_nn_S
  have hprefix_of_u_bA : ∀ x : A, u = [b, x] → GeneratedPos C := by
    intro x hux
    refine generatedPos_of_prefixClosed_left hCfin hCmax hPQ ?_
    intro p hp q hqp
    rw [hP_eq_set] at hp ⊢
    rcases hp with rfl | rfl | rfl
    · have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by simpa using hqp.length_le)
      subst hq0; simp
    · rcases q with _ | ⟨c₁, _ | ⟨c₂, t⟩⟩
      · simp
      · rcases hqp with ⟨s, hs⟩
        rcases List.cons.inj hs with ⟨rfl, _⟩
        simp
      · have := hqp.length_le; simp at this
    · rw [hux] at hqp ⊢
      rcases q with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, t⟩⟩⟩
      · simp
      · rcases hqp with ⟨s, hs⟩
        rcases List.cons.inj hs with ⟨rfl, _⟩
        simp
      · rcases hqp with ⟨s, hs⟩
        rcases List.cons.inj hs with ⟨rfl, hs'⟩
        rcases List.cons.inj hs' with ⟨rfl, _⟩
        simp
      · have := hqp.length_le; simp at this
  have hsuffix_of_v_Ac : ∀ c a : A, S_set = {[], [c], [a, c]} → GeneratedPos C := by
    intro c a hS_eq
    refine generatedPos_of_suffixClosed_right hCfin hCmax hPQ ?_
    intro s hs q hqs
    change s ∈ S_set at hs
    change q ∈ S_set
    rw [hS_eq] at hs ⊢
    rcases hs with rfl | rfl | rfl
    · have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by simpa using hqs.length_le)
      subst hq0; simp
    · rcases hqs with ⟨p, hp⟩
      rcases p with _ | ⟨d, p'⟩
      · simp at hp; subst hp; simp
      · have hlen := congrArg List.length hp
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hq0; simp
    · rcases hqs with ⟨p, hp⟩
      rcases p with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, p'⟩⟩⟩
      · simp at hp; subst hp; simp
      · simp only [List.cons_append, List.nil_append] at hp
        rcases List.cons.inj hp with ⟨_, hq_eq⟩
        rw [← hq_eq]
        simp
      · have hlen := congrArg List.length hp
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hq0; simp
      · have hlen := congrArg List.length hp
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
  by_cases hS_let : ∃ c : A, [c] ∈ S_set
  · -- Subcase A: a letter in each factor (`S = 1 + c + v`)
    obtain ⟨c, hcS⟩ := hS_let
    obtain ⟨v, hvnil, hvc, hS_eq⟩ :=
      exists_three_elems_with hSfin hnilS hcS (List.cons_ne_nil c []) hS3
    by_cases hv_len2 : 2 ≤ v.length
    · have hv_mem : v ∈ S_set := by rw [hS_eq]; simp
      have huv_ne : u ++ v ≠ [] := fun h => hunil (List.append_eq_nil_iff.mp h).1
      have huv_eval := congrArg (fun F : FPS A ℤ => F.coeff (u ++ v)) hstar
      have huv_uS : (FPS.single u (1 : ℤ) * FPS.char S_set).coeff (u ++ v) = 1 := by
        rw [FPS.single_mul_coeff, ite_eq_left (List.prefix_append u v), one_mul, List.drop_left,
          FPS.char_coeff_mem hv_mem]
      simp only [add_coeff, one_coeff, ite_eq_right huv_ne, zero_add, huv_uS] at huv_eval
      have hsum_pos :
          1 ≤ (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff (u ++ v) +
            (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff (u ++ v) := by
        have := h_nn_C (u ++ v); have := h_nn_S (u ++ v); linarith
      have hsplit_pos :
          1 ≤ (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff (u ++ v) ∨
            1 ≤ (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff (u ++ v) := by
        have := h_nn_YS (u ++ v); have := h_nn_uAS (u ++ v); omega
      rcases hsplit_pos with hYS_uv | huAS_uv
      · obtain ⟨y, hy, s, hs, huv_eq⟩ := unpack_char_mul_nonneg Y S_set hYS_uv
        have hy_len := (hY_len y hy).2
        have hlen := congrArg List.length huv_eq
        rw [List.length_append, List.length_append] at hlen
        have hs_eq_v : s = v := by
          rw [hS_eq] at hs
          rcases hs with rfl | rfl | rfl
          · simp at hlen; omega
          · simp at hlen; omega
          · rfl
        rw [hs_eq_v] at huv_eq
        have hu_eq_y : u = y := List.append_cancel_right huv_eq
        rw [hu_eq_y] at hu_len
        rcases hy with ⟨x, _, rfl⟩ | ⟨x, rfl⟩
        · simp at hu_len
        · exact hprefix_of_u_bA x hu_eq_y
      · obtain ⟨a, s, hs, huv_eq⟩ := unpack_single_alpha_char u S_set huAS_uv
        rw [List.append_assoc] at huv_eq
        have hv_eq := List.append_cancel_left huv_eq
        have hlen := congrArg List.length hv_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hs_eq_c : s = [c] := by
          rw [hS_eq] at hs
          rcases hs with rfl | rfl | rfl
          · simp at hlen; omega
          · rfl
          · omega
        rw [hs_eq_c] at hv_eq
        have hS_eq' : S_set = {[], [c], [a, c]} := by
          rw [hS_eq, hv_eq]
          rfl
        exact hsuffix_of_v_Ac c a hS_eq'
    · have hv_len1 : v.length = 1 := by
        have hne0 : v.length ≠ 0 := fun h => hvnil (List.eq_nil_of_length_eq_zero h)
        omega
      refine generatedPos_of_suffixClosed_right hCfin hCmax hPQ ?_
      intro s hs q hqs
      change s ∈ S_set at hs
      change q ∈ S_set
      rw [hS_eq] at hs ⊢
      rcases hs with rfl | rfl | rfl
      · have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by simpa using hqs.length_le)
        subst hq0; simp
      · rcases hqs with ⟨p, hp⟩
        rcases p with _ | ⟨d, p'⟩
        · simp at hp; subst hp; simp
        · have hlen := congrArg List.length hp
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hq0; simp
      · rcases List.length_eq_one_iff.mp hv_len1 with ⟨d, rfl⟩
        rcases hqs with ⟨p, hp⟩
        rcases p with _ | ⟨e, p'⟩
        · simp at hp; subst hp; simp
        · have hlen := congrArg List.length hp
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hq0; simp
  · -- Subcase B: a letter in just the left factor (`S = 1 + v + z`, `2 ≤ |v| ≤ |z|`)
    obtain ⟨v₀, z₀, hvz₀, hv₀nil, hz₀nil, hS_eq_set⟩ :=
      exists_three_elems_of_ncard_three hSfin hnilS hS3
    obtain ⟨v, z, hvz, hvnil, hznil, hvz_len, hS_vz⟩ :
        ∃ v z : List A, v ≠ z ∧ v ≠ [] ∧ z ≠ [] ∧ v.length ≤ z.length ∧ S_set = {[], v, z} := by
      by_cases hle : v₀.length ≤ z₀.length
      · exact ⟨v₀, z₀, hvz₀, hv₀nil, hz₀nil, hle, hS_eq_set⟩
      · refine ⟨z₀, v₀, hvz₀.symm, hz₀nil, hv₀nil, by omega, ?_⟩
        rw [hS_eq_set]
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
    have hS_len_ge2 : ∀ s ∈ S_set, s ≠ [] → 2 ≤ s.length := by
      intro s hs hs_ne
      have hnot1 : s.length ≠ 1 := by
        intro h1
        rcases List.length_eq_one_iff.mp h1 with ⟨c, rfl⟩
        exact hS_let ⟨c, hs⟩
      have hne0 : s.length ≠ 0 := fun h => hs_ne (List.eq_nil_of_length_eq_zero h)
      omega
    have hv_mem : v ∈ S_set := by rw [hS_vz]; simp
    have hz_mem : z ∈ S_set := by rw [hS_vz]; simp
    have hv_len2 : 2 ≤ v.length := hS_len_ge2 v hv_mem hvnil
    have hz_len2 : 2 ≤ z.length := hS_len_ge2 z hz_mem hznil
    have hs_len_le_z : ∀ s ∈ S_set, s.length ≤ z.length := by
      intro s hs
      rw [hS_vz] at hs
      rcases hs with rfl | rfl | rfl
      · simp
      · exact hvz_len
      · exact le_rfl
    have h_u_in : ∃ x : A, u = [b, x] := by
      by_contra hu_not
      have hu_not_Y : u ∉ Y := by
        rintro (⟨x, _, h⟩ | ⟨x, h⟩)
        · have := congrArg List.length h; simp at this; omega
        · exact hu_not ⟨x, h⟩
      -- Step 1: evaluate hstar at u
      have hu_eval := congrArg (fun F : FPS A ℤ => F.coeff u) hstar
      have huS_one : (FPS.single u (1 : ℤ) * FPS.char S_set).coeff u = 1 := by
        rw [FPS.single_mul_coeff, ite_eq_left (List.prefix_refl u), one_mul, List.drop_length,
          FPS.char_coeff_mem hnilS]
      have huAS_zero : (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff u = 0 := by
        rw [mul_assoc, FPS.single_mul_coeff, ite_eq_left (List.prefix_refl u), one_mul, List.drop_length,
          mul_coeff_nil, FPS.alpha_coeff_nil, zero_mul]
      simp only [add_coeff, one_coeff, ite_eq_right hunil, zero_add, huS_one, huAS_zero, add_zero] at hu_eval
      have hYS_u : 1 ≤ (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff u := by
        have := h_nn_C u; have := h_nn_S u; linarith
      obtain ⟨y₁, hy₁, s₁, hs₁, hu_eq_y1s1⟩ := unpack_char_mul_nonneg Y S_set hYS_u
      have hs₁_ne : s₁ ≠ [] := by
        intro h
        subst h
        rw [List.append_nil] at hu_eq_y1s1
        exact hu_not_Y (hu_eq_y1s1 ▸ hy₁)
      have hy₁_len := hY_len y₁ hy₁
      have hs₁_len_v : v.length ≤ s₁.length := by
        rw [hS_vz] at hs₁
        rcases hs₁ with rfl | rfl | rfl
        · exact absurd rfl hs₁_ne
        · exact le_rfl
        · exact hvz_len
      have hu_gt_v : v.length < u.length := by
        have := congrArg List.length hu_eq_y1s1
        rw [List.length_append] at this
        omega
      have hu_ge_3 : 3 ≤ u.length := by
        have := congrArg List.length hu_eq_y1s1
        rw [List.length_append] at this
        omega
      -- Step 2: evaluate hstar at v
      have hv_eval := congrArg (fun F : FPS A ℤ => F.coeff v) hstar
      have hvAS_zero : (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff v = 0 := by
        rw [mul_assoc, FPS.single_mul_coeff, ite_eq_right (fun hp => by have := hp.length_le; omega)]
      simp only [add_coeff, one_coeff, ite_eq_right hvnil, zero_add, FPS.char_coeff_mem hv_mem,
        hvAS_zero, add_zero] at hv_eval
      have hYS_v : 1 ≤ (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff v := by
        have := h_nn_C v; have := h_nn_uS v; linarith
      obtain ⟨y_v, hy_v, s_v, hs_v, hv_eq_ys⟩ := unpack_char_mul_nonneg Y S_set hYS_v
      have hy_v_len := hY_len y_v hy_v
      have hs_v_nil : s_v = [] := by
        by_contra hne
        have hs_v_len : v.length ≤ s_v.length := by
          rw [hS_vz] at hs_v
          rcases hs_v with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact le_rfl
          · exact hvz_len
        have hlen := congrArg List.length hv_eq_ys
        rw [List.length_append] at hlen
        omega
      have hv_in_Y : v ∈ Y := by
        rw [hs_v_nil, List.append_nil] at hv_eq_ys
        exact hv_eq_ys ▸ hy_v
      have hv_len_eq2 : v.length = 2 := by
        rcases hv_in_Y with ⟨x, _, h⟩ | ⟨x, h⟩
        · rw [h] at hv_len2; simp at hv_len2
        · rw [h]; rfl
      -- Step 3: evaluate hstar at u ++ z
      have huz_ne : u ++ z ≠ [] := fun h => hunil (List.append_eq_nil_iff.mp h).1
      have huz_eval := congrArg (fun F : FPS A ℤ => F.coeff (u ++ z)) hstar
      have huz_uS : (FPS.single u (1 : ℤ) * FPS.char S_set).coeff (u ++ z) = 1 := by
        rw [FPS.single_mul_coeff, ite_eq_left (List.prefix_append u z), one_mul, List.drop_left,
          FPS.char_coeff_mem hz_mem]
      have huz_YS : (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff (u ++ z) = 0 := by
        by_contra hne
        have hpos : 1 ≤ (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff (u ++ z) := by
          have := h_nn_YS (u ++ z); omega
        obtain ⟨y', hy', s', hs', heq⟩ := unpack_char_mul_nonneg Y S_set hpos
        have hy'_len := (hY_len y' hy').2
        have hs'_len : s'.length ≤ z.length := hs_len_le_z s' hs'
        have hlen := congrArg List.length heq
        rw [List.length_append, List.length_append] at hlen
        omega
      simp only [add_coeff, one_coeff, ite_eq_right huz_ne, zero_add, huz_uS, huz_YS, add_zero] at huz_eval
      have huAS_uz : 1 ≤ (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff (u ++ z) := by
        have := h_nn_C (u ++ z); have := h_nn_S (u ++ z); linarith
      obtain ⟨d, s_z, hs_z, huz_eq⟩ := unpack_single_alpha_char u S_set huAS_uz
      have hz_eq_ds : z = [d] ++ s_z := by
        rw [List.append_assoc] at huz_eq
        exact List.append_cancel_left huz_eq
      have hs_z_eq_v : s_z = v := by
        rw [hS_vz] at hs_z
        rcases hs_z with rfl | rfl | rfl
        · have hlen := congrArg List.length hz_eq_ds
          simp at hlen
          omega
        · rfl
        · have hlen := congrArg List.length hz_eq_ds
          simp at hlen
      rw [hs_z_eq_v] at hz_eq_ds
      have hz_len_eq3 : z.length = 3 := by
        have hlen := congrArg List.length hz_eq_ds
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      -- Step 4: evaluate hstar at u ++ v
      have huv_ne : u ++ v ≠ [] := fun h => hunil (List.append_eq_nil_iff.mp h).1
      have huv_eval := congrArg (fun F : FPS A ℤ => F.coeff (u ++ v)) hstar
      have huv_uS : (FPS.single u (1 : ℤ) * FPS.char S_set).coeff (u ++ v) = 1 := by
        rw [FPS.single_mul_coeff, ite_eq_left (List.prefix_append u v), one_mul, List.drop_left,
          FPS.char_coeff_mem hv_mem]
      have huv_uAS : (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff (u ++ v) = 0 := by
        by_contra hne
        have hpos : 1 ≤ (FPS.single u (1 : ℤ) * FPS.alpha A * FPS.char S_set).coeff (u ++ v) := by
          have := h_nn_uAS (u ++ v); omega
        obtain ⟨d', s', hs', huv_eq⟩ := unpack_single_alpha_char u S_set hpos
        rw [List.append_assoc] at huv_eq
        have hv_eq := List.append_cancel_left huv_eq
        have hlen := congrArg List.length hv_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        rw [hS_vz] at hs'
        rcases hs' with rfl | rfl | rfl <;> simp at hlen <;> omega
      simp only [add_coeff, one_coeff, ite_eq_right huv_ne, zero_add, huv_uS, huv_uAS, add_zero] at huv_eval
      have hYS_uv : 1 ≤ (FPS.char Y * FPS.char S_set : FPS A ℤ).coeff (u ++ v) := by
        have := h_nn_C (u ++ v); have := h_nn_S (u ++ v); linarith
      obtain ⟨y₂, hy₂, s₂, hs₂, huv_eq_y2s2⟩ := unpack_char_mul_nonneg Y S_set hYS_uv
      have hy₂_len := (hY_len y₂ hy₂).2
      have hs₂_len : s₂.length ≤ 3 := by
        have := hs_len_le_z s₂ hs₂
        omega
      have hlen_uv := congrArg List.length huv_eq_y2s2
      rw [List.length_append, List.length_append] at hlen_uv
      have hu_len3 : u.length = 3 := by omega
      have hy₂_len2 : y₂.length = 2 := by omega
      have hs₂_len3 : s₂.length = 3 := by omega
      have hs₂_eq_z : s₂ = z := by
        rw [hS_vz] at hs₂
        rcases hs₂ with rfl | rfl | rfl
        · simp at hs₂_len3
        · omega
        · rfl
      have hu_eq_y2d : u = y₂ ++ [d] := by
        rw [hs₂_eq_z, hz_eq_ds, ← List.append_assoc] at huv_eq_y2s2
        exact List.append_cancel_right huv_eq_y2s2
      have hu_head_b : u.head? = some b := by
        rw [hu_eq_y2d]
        rcases hy₂ with ⟨x, _, rfl⟩ | ⟨x, rfl⟩
        · simp at hy₂_len2
        · rfl
      -- Step 5: compare with u = y₁ ++ s₁
      have hy₁_len1 : y₁.length = 1 := by
        have hlen1 := congrArg List.length hu_eq_y1s1
        rw [List.length_append] at hlen1
        omega
      rcases hy₁ with ⟨x₀, hx₀b, rfl⟩ | ⟨x₀, rfl⟩
      · have hu_head_x₀ : u.head? = some x₀ := by
          rw [hu_eq_y1s1]; rfl
        rw [hu_head_b] at hu_head_x₀
        exact hx₀b (Option.some.inj hu_head_x₀).symm
      · simp at hy₁_len1
    obtain ⟨x, hux⟩ := h_u_in
    exact hprefix_of_u_bA x hux

private theorem three_by_three_of_left_letter_and_long {A : Type*} [Fintype A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P S : FPS A ℤ} (hPQ : IsPosFactorization C P S)
    (hP3 : (wsSupport P.coeff).ncard = 3) (hS3 : (wsSupport S.coeff).ncard = 3)
    (b : A) (hbP : [b] ∈ wsSupport P.coeff)
    (hlong : ∃ u ∈ wsSupport P.coeff, 2 ≤ u.length) :
    GeneratedPos C := by
  have hPfin : (wsSupport P.coeff).Finite := hPQ.polyP
  have hnilP : ([] : List A) ∈ wsSupport P.coeff := by simp [mem_wsSupport, hPQ.nilP]
  obtain ⟨u, hunil, hub, hP_eq⟩ :=
    exists_three_elems_with hPfin hnilP hbP (List.cons_ne_nil b []) hP3
  have hu_len : 2 ≤ u.length := by
    rcases hlong with ⟨w, hw, hwlen⟩
    rw [hP_eq] at hw
    rcases hw with rfl | rfl | rfl
    · simp at hwlen
    · simp at hwlen
    · exact hwlen
  exact three_by_three_wlog hCfin hCmax hPQ hS3 b u hu_len hP_eq

theorem three_by_three_generatedPos {A : Type*} [Fintype A] (hq : 2 ≤ Fintype.card A)
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P S : FPS A ℤ} (hPQ : IsPosFactorization C P S)
    (hP3 : (wsSupport P.coeff).ncard = 3) (hS3 : (wsSupport S.coeff).ncard = 3) :
    GeneratedPos C := by
  let _ := hq
  by_cases hP_short : ∀ p ∈ wsSupport P.coeff, p.length ≤ 1
  · refine generatedPos_of_prefixClosed_left hCfin hCmax hPQ ?_
    intro p hp u hup
    have hu_le : u.length ≤ 1 := hup.length_le.trans (hP_short p hp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu_le with hu0 | hu1
    · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0
      subst hu_nil
      simp [mem_wsSupport, hPQ.nilP]
    · have hp1 : p.length = 1 := by
        have := hup.length_le
        have := hP_short p hp
        omega
      have hup_eq : u = p := hup.eq_of_length (hu1.trans hp1.symm)
      rwa [hup_eq]
  · by_cases hS_short : ∀ s ∈ wsSupport S.coeff, s.length ≤ 1
    · refine generatedPos_of_suffixClosed_right hCfin hCmax hPQ ?_
      intro s hs u hus
      have hu_le : u.length ≤ 1 := hus.length_le.trans (hS_short s hs)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu_le with hu0 | hu1
      · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0
        subst hu_nil
        simp [mem_wsSupport, hPQ.nilQ]
      · have hs1 : s.length = 1 := by
          have := hus.length_le
          have := hS_short s hs
          omega
        have hus_eq : u = s := hus.eq_of_length (hu1.trans hs1.symm)
        rwa [hus_eq]
    · push Not at hP_short hS_short
      by_cases hP_let : ∃ b : A, [b] ∈ wsSupport P.coeff
      · obtain ⟨b, hbP⟩ := hP_let
        exact three_by_three_of_left_letter_and_long hCfin hCmax hPQ hP3 hS3 b hbP hP_short
      · by_cases hS_let : ∃ b : A, [b] ∈ wsSupport S.coeff
        · obtain ⟨b, hbS⟩ := hS_let
          have hC'_fin : (List.reverse '' C).Finite := hCfin.image List.reverse
          have hC'_max : IsMaximalCode (List.reverse '' C) := isMaximalCode_reverse hCmax
          have hPQ' : IsPosFactorization (List.reverse '' C) (revFPS S) (revFPS P) :=
            isPosFactorization_reverse_iff.mpr hPQ
          have hsupp_rev : ∀ F : FPS A ℤ,
              wsSupport (revFPS F).coeff = List.reverse '' wsSupport F.coeff := by
            intro F
            ext w
            simp only [mem_wsSupport, revFPS_coeff, Set.mem_image]
            constructor
            · intro h; exact ⟨w.reverse, h, List.reverse_reverse w⟩
            · rintro ⟨x, hx, rfl⟩; simpa using hx
          have hP3' : (wsSupport (revFPS S).coeff).ncard = 3 := by
            rw [hsupp_rev, Set.ncard_image_of_injective _ List.reverse_injective]
            exact hS3
          have hS3' : (wsSupport (revFPS P).coeff).ncard = 3 := by
            rw [hsupp_rev, Set.ncard_image_of_injective _ List.reverse_injective]
            exact hP3
          have hbS' : [b] ∈ wsSupport (revFPS S).coeff := by
            simpa [mem_wsSupport] using hbS
          obtain ⟨w, hwS, hwlen⟩ := hS_short
          have hwS' : w.reverse ∈ wsSupport (revFPS S).coeff := by
            simpa [mem_wsSupport] using hwS
          have hwlen' : 2 ≤ w.reverse.length := by simp; omega
          exact Generated.reverse_iff.mp
            (three_by_three_of_left_letter_and_long hC'_fin hC'_max hPQ' hP3' hS3'
              b hbS' ⟨w.reverse, hwS', hwlen'⟩)
        · refine code_of_all_letters_prefix hCfin hCmax ?_
          intro x
          have hPx0 : P.coeff [x] = 0 := by
            by_contra hne
            exact hP_let ⟨x, hne⟩
          have hSx0 : S.coeff [x] = 0 := by
            by_contra hne
            exact hS_let ⟨x, hne⟩
          have hx_coeff : (FPS.char C : FPS A ℤ).coeff [x] = 1 := by
            rw [coeff_singleton_of_isPosFactorization hPQ x, hPx0, hSx0]
            norm_num
          classical
          by_contra hxC
          rw [FPS.char_coeff_not_mem hxC] at hx_coeff
          omega

theorem binary_three_by_three_generatedPos
    {C : Set (List BinLet)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    (haC : [BinLet.a] ∈ C) {P S : FPS BinLet ℤ} (hPQ : IsPosFactorization C P S)
    (hP3 : (wsSupport P.coeff).ncard = 3) (hS3 : (wsSupport S.coeff).ncard = 3) :
    GeneratedPos C := by
  let _ := haC
  exact three_by_three_generatedPos (by decide : 2 ≤ Fintype.card BinLet) hCfin hCmax hPQ hP3 hS3

end ThreeByThreeCase

section LowerBoundTheorem

private theorem nonempty_of_isMaximalCode {A : Type*} [Fintype A] (hq : 2 ≤ Fintype.card A)
    {C : Set (List A)} (hCmax : IsMaximalCode C) : C.Nonempty := by
  have hpos : 0 < Fintype.card A := by omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  have hcode : IsCode ({[a]} : Set (List A)) := by
    refine ⟨fun x hx => ?_, fun ws₁ ws₂ h₁ h₂ hflat => ?_⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact List.cons_ne_nil a []
    · induction ws₁ generalizing ws₂ with
      | nil =>
        cases ws₂ with
        | nil => rfl
        | cons y ys =>
          have hy := Set.mem_singleton_iff.mp (h₂ y (by simp))
          subst hy
          simp at hflat
      | cons x xs ih =>
        cases ws₂ with
        | nil =>
          have hx := Set.mem_singleton_iff.mp (h₁ x (by simp))
          subst hx
          simp at hflat
        | cons y ys =>
          have hx := Set.mem_singleton_iff.mp (h₁ x (by simp))
          have hy := Set.mem_singleton_iff.mp (h₂ y (by simp))
          subst hx hy
          simp only [List.flatten_cons, List.singleton_append, List.cons.injEq, true_and] at hflat
          rw [ih ys (fun z hz => h₁ z (by simp [hz])) (fun z hz => h₂ z (by simp [hz])) hflat]
  have heq := hCmax.2 {[a]} hcode (by rw [hnot]; exact Set.empty_subset _)
  have hmem : [a] ∈ C := heq ▸ Set.mem_singleton [a]
  rw [hnot] at hmem
  exact hmem

theorem general_lt_min_generatedPos {A : Type*} [Fintype A] (hq : 2 ≤ Fintype.card A)
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    (hCpos : PosFactorizing C) (hlt : C.ncard < 1 + 12 * (Fintype.card A - 1)) :
    GeneratedPos C := by
  rcases hCpos with ⟨P, S, hPQ⟩
  have hcard_eq := PosFactorizing.ncard_sub_one_eq hCfin hCmax hPQ
  have hC_ge1 : 1 ≤ C.ncard := (Set.ncard_pos hCfin).mpr (nonempty_of_isMaximalCode hq hCmax)
  have hsub_lt : (wsSupport P.coeff).ncard * (wsSupport S.coeff).ncard * (Fintype.card A - 1) <
      12 * (Fintype.card A - 1) := by
    have h1 : C.ncard - 1 < 12 * (Fintype.card A - 1) := by omega
    calc (wsSupport P.coeff).ncard * (wsSupport S.coeff).ncard * (Fintype.card A - 1)
        = (wsSupport P.coeff).ncard * (Fintype.card A - 1) * (wsSupport S.coeff).ncard := by ring
      _ = C.ncard - 1 := hcard_eq.symm
      _ < 12 * (Fintype.card A - 1) := h1
  have hmul_lt : (wsSupport P.coeff).ncard * (wsSupport S.coeff).ncard < 12 :=
    Nat.lt_of_mul_lt_mul_right hsub_lt
  have hP_pos : 1 ≤ (wsSupport P.coeff).ncard :=
    (Set.ncard_pos hPQ.polyP).mpr ⟨[], by simp [mem_wsSupport, hPQ.nilP]⟩
  have hS_pos : 1 ≤ (wsSupport S.coeff).ncard :=
    (Set.ncard_pos hPQ.polyQ).mpr ⟨[], by simp [mem_wsSupport, hPQ.nilQ]⟩
  by_cases hP1 : (wsSupport P.coeff).ncard = 1
  · exact generatedPos_of_left_card_one hPQ hP1
  · by_cases hS1 : (wsSupport S.coeff).ncard = 1
    · exact generatedPos_of_right_card_one hPQ hS1
    · by_cases h2 : (wsSupport P.coeff).ncard = 2 ∨ (wsSupport S.coeff).ncard = 2
      · exact generatedPos_of_factor_card_two hCfin hCmax hPQ h2
      · push Not at h2
        have hP3 : 3 ≤ (wsSupport P.coeff).ncard := by omega
        have hS3 : 3 ≤ (wsSupport S.coeff).ncard := by omega
        have hmul_le : (wsSupport P.coeff).ncard * (wsSupport S.coeff).ncard ≤ 11 := by omega
        have hP_eq3 : (wsSupport P.coeff).ncard = 3 := by nlinarith
        have hS_eq3 : (wsSupport S.coeff).ncard = 3 := by nlinarith
        exact three_by_three_generatedPos hq hCfin hCmax hPQ hP_eq3 hS_eq3

theorem binary_lt13_generatedPos {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    (hCpos : PosFactorizing C) (hlet : ∃ a : A, [a] ∈ C) (hlt : C.ncard < 13) :
    GeneratedPos C := by
  let _ := hlet
  exact general_lt_min_generatedPos (by omega) hCfin hCmax hCpos (by rw [hcard]; exact hlt)

end LowerBoundTheorem

end DeFeliceLetterCode
