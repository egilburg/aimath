module

public import DeFeliceLetterCode.Defs

@[expose] public section

/-!
# De Felice's Two-Term-Factor Theorem (`DeFeliceLetterCode`)

This module proves De Felice's Two-Term-Factor Theorem from first principles for every
finite alphabet `A`:
1. `generatedPos_of_right_factor_one_add_word`: if `C` is a finite maximal code with
   normalized positive factorization `FPS.char C - 1 = FPS.char P_set * (FPS.alpha A - 1) * (1 + FPS.single w 1)`
   (`w ≠ []`), then `GeneratedPos C`.
2. `generatedPos_of_left_factor_one_add_word`: symmetric version for `1 + FPS.single w 1` on the left,
   deduced via reversal (`Generated.reverse_iff`).
3. `generatedPos_of_factor_card_two`: any finite maximal code with a positive factorization
   `IsPosFactorization C P Q` where `P` or `Q` has support of cardinality `2` satisfies `GeneratedPos C`.
-/

set_option autoImplicit false

namespace DeFeliceLetterCode

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section Helpers

private theorem prefix_of_prefix_length_le {A : Type*} {u v x : List A}
    (hu : u <+: x) (hv : v <+: x) (hle : u.length ≤ v.length) : u <+: v := by
  rcases hu with ⟨su, hsu⟩
  rcases hv with ⟨sv, hsv⟩
  have hu_take : x.take u.length = u := by
    rw [← hsu, List.take_left]
  have hv_take : x.take v.length = v := by
    rw [← hsv, List.take_left]
  refine ⟨v.drop u.length, ?_⟩
  conv_rhs => rw [← List.take_append_drop u.length v]
  congr 1
  rw [← hv_take, List.take_take, Nat.min_eq_left hle, hu_take]

private theorem eq_of_prefix_length_eq {A : Type*} {u v x : List A}
    (hu : u <+: x) (hv : v <+: x) (heq : u.length = v.length) : u = v := by
  rcases prefix_of_prefix_length_le hu hv (le_of_eq heq) with ⟨s, hs⟩
  have hslen : s.length = 0 := by
    have hlen := congrArg List.length hs
    rw [List.length_append] at hlen
    omega
  have hs0 : s = [] := List.eq_nil_of_length_eq_zero hslen
  simpa [hs0] using hs

private theorem prefix_dropLast_of_prefix_ne {A : Type*} {u v : List A}
    (huv : u <+: v) (hne : u ≠ v) : u <+: v.dropLast := by
  rcases huv with ⟨s, rfl⟩
  have hs : s ≠ [] := fun h => hne (by simp [h])
  rw [List.dropLast_append_of_ne_nil hs]
  exact List.prefix_append u s.dropLast

private theorem char_coeff_bounds {A : Type*} (L : Set (List A)) (x : List A) :
    0 ≤ (FPS.char L : FPS A ℤ).coeff x ∧ (FPS.char L : FPS A ℤ).coeff x ≤ 1 := by
  classical
  rw [FPS.char_coeff]
  split_ifs <;> omega

private theorem char_coeff_eq_one_iff {A : Type*} (L : Set (List A)) (x : List A) :
    (FPS.char L : FPS A ℤ).coeff x = 1 ↔ x ∈ L := by
  classical
  rw [FPS.char_coeff]
  split_ifs with h <;> simp [h]

private theorem char_coeff_eq_zero_iff {A : Type*} (L : Set (List A)) (x : List A) :
    (FPS.char L : FPS A ℤ).coeff x = 0 ↔ x ∉ L := by
  classical
  rw [FPS.char_coeff]
  split_ifs with h <;> simp [h]

private theorem char_eq_char_iff {A : Type*} {L₁ L₂ : Set (List A)} :
    (FPS.char L₁ : FPS A ℤ) = FPS.char L₂ ↔ L₁ = L₂ := by
  constructor
  · intro h
    ext x
    have hx := congrArg (fun F : FPS A ℤ => F.coeff x) h
    rw [← char_coeff_eq_one_iff L₁ x, ← char_coeff_eq_one_iff L₂ x, hx]
  · rintro rfl; rfl

private theorem char_mul_single_bounds {A : Type*} (L : Set (List A)) (w x : List A) :
    0 ≤ (FPS.char L * FPS.single w (1 : ℤ)).coeff x ∧
      (FPS.char L * FPS.single w (1 : ℤ)).coeff x ≤ 1 := by
  classical
  rw [FPS.mul_single_coeff]
  split_ifs
  · have hb := char_coeff_bounds L (x.take (x.length - w.length))
    omega
  · exact ⟨le_rfl, by decide⟩

private theorem char_mul_alpha_mul_single_bounds {A : Type*} (L : Set (List A)) (w x : List A) :
    0 ≤ (FPS.char L * FPS.alpha A * FPS.single w (1 : ℤ)).coeff x ∧
      (FPS.char L * FPS.alpha A * FPS.single w (1 : ℤ)).coeff x ≤ 1 := by
  classical
  rw [FPS.mul_single_coeff]
  split_ifs
  · rw [mul_one, FPS.mul_alpha_coeff]
    split_ifs
    · exact ⟨le_rfl, by decide⟩
    · exact char_coeff_bounds L (x.take (x.length - w.length)).dropLast
  · exact ⟨le_rfl, by decide⟩

private theorem unpack_P_alpha_w_eq_one {A : Type*} {P_set : Set (List A)} {w q : List A}
    (h : (FPS.char P_set * FPS.alpha A * FPS.single w (1 : ℤ)).coeff q = 1) :
    ∃ p ∈ P_set, ∃ a : A, q = (p ++ [a]) ++ w := by
  classical
  rw [FPS.mul_single_coeff] at h
  split_ifs at h with hsuf
  · rcases hsuf with ⟨u, hq⟩
    have hu_eq : q.take (q.length - w.length) = u := by
      rw [← hq, List.length_append, Nat.add_sub_cancel]
      exact List.take_left
    rw [hu_eq, mul_one, FPS.mul_alpha_coeff] at h
    split_ifs at h with hu_nil
    · simp at h
    · have hu_mem : u.dropLast ∈ P_set := (char_coeff_eq_one_iff P_set u.dropLast).mp h
      refine ⟨u.dropLast, hu_mem, u.getLast hu_nil, ?_⟩
      rw [List.dropLast_append_getLast hu_nil, hq]
  · simp at h

end Helpers

section TwoTermFactorProof

private theorem generatedPos_of_right_factor_one_add_word_aux {A : Type*} [Fintype A]
    {w : List A} (hw : w ≠ []) :
    ∀ n : ℕ, ∀ {C P_set : Set (List A)}, C.Finite → IsMaximalCode C →
      ∀ (hPfin : P_set.Finite), hPfin.toFinset.card ≤ n →
      IsPosFactorization C (FPS.char P_set) (1 + FPS.single w 1) →
      GeneratedPos C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C P_set _ _ hPfin hcard hfact
    classical
    have hnilP : ([] : List A) ∈ P_set := by
      rw [← char_coeff_eq_one_iff P_set []]
      exact hfact.nilP
    -- Expanded factorization equation (★):
    -- char C + char P_set + char P_set * w = 1 + char P_set * α + char P_set * α * w
    have hstar :
        (FPS.char C : FPS A ℤ) + FPS.char P_set + FPS.char P_set * FPS.single w 1 =
          1 + FPS.char P_set * FPS.alpha A + FPS.char P_set * FPS.alpha A * FPS.single w 1 := by
      have h1 := hfact.eq
      simp only [mul_sub, sub_mul, mul_add, mul_one] at h1
      ext x
      have hx := congrArg (fun F : FPS A ℤ => F.coeff x) h1
      simp only [sub_coeff, add_coeff] at hx ⊢
      linarith
    -- Step 1: Root prefix-closed component P₀ and maximal prefix code Y₀
    let P₀ : Set (List A) := {p ∈ P_set | ∀ u, u <+: p → u ∈ P_set}
    let Q : Set (List A) := P_set \ P₀
    let Y₀ : Set (List A) := {y | y ∉ P₀ ∧ ∃ p ∈ P₀, ∃ a : A, y = p ++ [a]}
    have hnilP₀ : ([] : List A) ∈ P₀ := ⟨hnilP, fun u hu => by
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu.length_le)
      subst hu0; exact hnilP⟩
    have hP₀_sub : P₀ ⊆ P_set := fun _ hp => hp.1
    have hP₀_fin : P₀.Finite := hPfin.subset hP₀_sub
    have hP₀_pref : ∀ {p u : List A}, p ∈ P₀ → u <+: p → u ∈ P₀ := fun {p u} hp hup =>
      ⟨hp.2 u hup, fun v hvu => hp.2 v (hvu.trans hup)⟩
    have hY₀_nil : ([] : List A) ∉ Y₀ := by
      rintro ⟨_, p, _, a, heq⟩
      simp at heq
    have hY₀_drop : ∀ {y : List A}, y ∈ Y₀ → y.dropLast ∈ P₀ := by
      rintro y ⟨_, p, hp, a, rfl⟩
      simpa using hp
    have hY₀_proper_pref : ∀ {y u : List A}, y ∈ Y₀ → u <+: y → u ≠ y → u ∈ P₀ := by
      intro y u hy huy hne
      exact hP₀_pref (hY₀_drop hy) (prefix_dropLast_of_prefix_ne huy hne)
    have hY₀_prefix : IsPrefixCode Y₀ := by
      refine ⟨fun y hy hnil => hY₀_nil (hnil ▸ hy), fun y₁ hy₁ y₂ hy₂ hpref => ?_⟩
      by_contra hne
      exact hy₁.1 (hY₀_proper_pref hy₂ hpref hne)
    have hY₀_eq : (FPS.char Y₀ : FPS A ℤ) - 1 = FPS.char P₀ * (FPS.alpha A - 1) * 1 := by
      rw [mul_one, mul_sub, mul_one, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
      ext x
      rw [add_coeff, add_coeff, one_coeff, FPS.mul_alpha_coeff]
      cases x with
      | nil =>
        simp [FPS.char_coeff_not_mem hY₀_nil, FPS.char_coeff_mem hnilP₀]
      | cons a u =>
        set x := a :: u
        have hx_ne : x ≠ [] := List.cons_ne_nil a u
        rw [ite_eq_right hx_ne, ite_eq_right hx_ne, add_zero]
        by_cases hxP₀ : x ∈ P₀
        · have hxY₀ : x ∉ Y₀ := fun hy => hy.1 hxP₀
          have hdrop : x.dropLast ∈ P₀ := hP₀_pref hxP₀ (List.dropLast_prefix x)
          simp [FPS.char_coeff_not_mem hxY₀, FPS.char_coeff_mem hxP₀, FPS.char_coeff_mem hdrop]
        · by_cases hdrop : x.dropLast ∈ P₀
          · have hxY₀ : x ∈ Y₀ := ⟨hxP₀, x.dropLast, hdrop, x.getLast hx_ne,
              (List.dropLast_append_getLast hx_ne).symm⟩
            simp [FPS.char_coeff_mem hxY₀, FPS.char_coeff_not_mem hxP₀, FPS.char_coeff_mem hdrop]
          · have hxY₀ : x ∉ Y₀ := fun hy => hdrop (hY₀_drop hy)
            simp [FPS.char_coeff_not_mem hxY₀, FPS.char_coeff_not_mem hxP₀,
              FPS.char_coeff_not_mem hdrop]
    have hY₀_fin_max : Y₀.Finite ∧ IsMaximalCode Y₀ := by
      obtain ⟨hf, hm, _⟩ := char_maximalCode_of_factorization hY₀_nil
        (FPS.isPoly_char_of_finite hP₀_fin) FPS.isPoly_one hY₀_eq
      exact ⟨hf, hm⟩
    have hY₀_fin : Y₀.Finite := hY₀_fin_max.1
    have hY₀_max : IsMaximalCode Y₀ := hY₀_fin_max.2
    have hY₀_gen : GeneratedPos Y₀ := Generated.basePrefix hY₀_fin hY₀_max hY₀_prefix
    have hY₀_fact : Factorizes true Y₀ (FPS.char P₀) 1 := by
      refine ⟨⟨FPS.isPoly_char_of_finite hP₀_fin, FPS.isPoly_one,
        (char_coeff_eq_one_iff P₀ []).mpr hnilP₀, one_coeff_nil, hY₀_eq⟩, fun _ => ?_⟩
      exact ⟨fun x => (char_coeff_bounds P₀ x).1, fun x => by simp only [one_coeff]; split_ifs <;> decide⟩
    -- Step 2: Proof that w ∈ Y₀
    have hw_eval := congrArg (fun F : FPS A ℤ => F.coeff w) hstar
    simp only [add_coeff, one_coeff, ite_eq_right hw, zero_add, FPS.mul_alpha_coeff] at hw_eval
    have hPw_self : (FPS.char P_set * FPS.single w (1 : ℤ)).coeff w = 1 := by
      have := FPS.mul_single_append_coeff (FPS.char P_set : FPS A ℤ) [] w 1
      simpa [FPS.char_coeff_mem hnilP] using this
    have hPaw_self : (FPS.char P_set * FPS.alpha A * FPS.single w (1 : ℤ)).coeff w = 0 := by
      have := FPS.mul_single_append_coeff (FPS.char P_set * FPS.alpha A : FPS A ℤ) [] w 1
      simpa [FPS.mul_alpha_coeff] using this
    rw [hPw_self, hPaw_self, add_zero] at hw_eval
    have hw_not_P : w ∉ P_set := by
      have hbC := char_coeff_bounds C w
      have hbP := char_coeff_bounds P_set w
      have hbD := char_coeff_bounds P_set w.dropLast
      rw [← char_coeff_eq_zero_iff P_set w]
      omega
    have hw_drop_P : w.dropLast ∈ P_set := by
      have hbC := char_coeff_bounds C w
      have hbP := char_coeff_bounds P_set w
      have hbD := char_coeff_bounds P_set w.dropLast
      rw [← char_coeff_eq_one_iff P_set w.dropLast]
      omega
    have hv_drop : ∀ {v : List A}, v ≠ [] → v.length < w.length → v ∈ P_set → v.dropLast ∈ P_set := by
      intro v hv_ne hv_lt hvP
      have hv_eval := congrArg (fun F : FPS A ℤ => F.coeff v) hstar
      simp only [add_coeff, one_coeff, ite_eq_right hv_ne, zero_add, FPS.mul_alpha_coeff] at hv_eval
      have hnot_suf : ¬ (w <:+ v) := fun hs => by
        have := hs.length_le
        omega
      have hPv : (FPS.char P_set * FPS.single w (1 : ℤ)).coeff v = 0 := by
        classical rw [FPS.mul_single_coeff, ite_eq_right hnot_suf]
      have hPav : (FPS.char P_set * FPS.alpha A * FPS.single w (1 : ℤ)).coeff v = 0 := by
        classical rw [FPS.mul_single_coeff, ite_eq_right hnot_suf]
      rw [hPv, hPav, add_zero, add_zero, (char_coeff_eq_one_iff P_set v).mpr hvP] at hv_eval
      have hbC := char_coeff_bounds C v
      have hbD := char_coeff_bounds P_set v.dropLast
      rw [← char_coeff_eq_one_iff P_set v.dropLast]
      omega
    have hw_drop_take_P : ∀ k ≤ w.dropLast.length, w.dropLast.take (w.dropLast.length - k) ∈ P_set := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.sub_zero, List.take_length]
        exact hw_drop_P
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        set v := w.dropLast.take (w.dropLast.length - k)
        have hv_len : v.length = w.dropLast.length - k := by
          simp [v, List.length_take]
        have hv_ne : v ≠ [] := by
          intro h0
          have hv_len0 : v.length = 0 := by rw [h0]; rfl
          omega
        have hv_lt : v.length < w.length := by
          have hw_drop_lt : w.dropLast.length < w.length := by
            cases w with
            | nil => exact absurd rfl hw
            | cons _ _ => simp
          omega
        have hv_drop_mem := hv_drop hv_ne hv_lt hprev
        have hv_drop_eq : v.dropLast = w.dropLast.take (w.dropLast.length - (k + 1)) := by
          rw [List.dropLast_eq_take, hv_len]
          simp only [v, List.take_take]
          congr 1
          omega
        rwa [hv_drop_eq] at hv_drop_mem
    have hw_drop_P₀ : w.dropLast ∈ P₀ := by
      refine ⟨hw_drop_P, fun u hu => ?_⟩
      have hu_len : u.length ≤ w.dropLast.length := hu.length_le
      have hu_eq : u = w.dropLast.take (w.dropLast.length - (w.dropLast.length - u.length)) := by
        have hsub : w.dropLast.length - (w.dropLast.length - u.length) = u.length := by omega
        rw [hsub]
        rcases hu with ⟨s, hs⟩
        rw [← hs, List.take_left]
      rw [hu_eq]
      exact hw_drop_take_P (w.dropLast.length - u.length) (by omega)
    have hwY₀ : w ∈ Y₀ :=
      ⟨fun h => hw_not_P (hP₀_sub h), w.dropLast, hw_drop_P₀, w.getLast hw,
        (List.dropLast_append_getLast hw).symm⟩
    -- Step 3: Base layer C₀ = (Y₀ \ {w}) ∪ (· ++ w) '' Y₀ via Generated.substLeft
    let Yw : Set (List A) := (fun d => d ++ w) '' Y₀
    let C₀ : Set (List A) := (Y₀ \ {w}) ∪ Yw
    have hC₀_gen : GeneratedPos C₀ :=
      Generated.substLeft hwY₀ hY₀_gen hY₀_gen ⟨FPS.char P₀, 1, 1, hY₀_fact, hY₀_fact⟩
    have hC₀_prop := substLeft_disjoint_and_factorizes hwY₀ hY₀_max hY₀_max hY₀_fact hY₀_fact
    have hC₀_fact : Factorizes true C₀ (FPS.char P₀) (1 + FPS.single w 1) := by
      simpa [C₀, Yw] using hC₀_prop.2.2.2
    -- Step 4: Prefix-code decomposition of Q = P_set \ P₀
    -- Claim 4a: every x ∉ P₀ has a unique prefix in Y₀, and P_set ∩ Y₀ = ∅
    have h_exists_Y₀_pref : ∀ x : List A, x ∉ P₀ → ∃ y ∈ Y₀, y <+: x := by
      intro x
      induction hxlen : x.length using Nat.strong_induction_on generalizing x with
      | _ m ihm =>
        subst hxlen
        intro hx
        have hx_ne : x ≠ [] := fun h => hx (h ▸ hnilP₀)
        by_cases hdrop : x.dropLast ∈ P₀
        · exact ⟨x, ⟨hx, x.dropLast, hdrop, x.getLast hx_ne,
            (List.dropLast_append_getLast hx_ne).symm⟩, List.prefix_refl x⟩
        · have hlt : x.dropLast.length < x.length := by
            cases x with
            | nil => exact absurd rfl hx_ne
            | cons _ _ => simp
          obtain ⟨y, hy, hyp⟩ := ihm x.dropLast.length hlt x.dropLast rfl hdrop
          exact ⟨y, hy, hyp.trans (List.dropLast_prefix x)⟩
    have hPY₀_disj : ∀ y ∈ Y₀, y ∉ P_set := by
      intro y hy hyP
      apply hy.1
      refine ⟨hyP, fun u hu => ?_⟩
      by_cases huy : u = y
      · subst huy; exact hyP
      · exact hP₀_sub (hY₀_proper_pref hy hu huy)
    -- Claim 4b: every q ∈ Q with prefix y ∈ Y₀ satisfies y ++ w <+: q
    have hQ_pref_yw : ∀ q : List A, q ∈ Q → ∀ y ∈ Y₀, y <+: q → y ++ w <+: q := by
      intro q
      induction hqlen : q.length using Nat.strong_induction_on generalizing q with
      | _ m ihq =>
        subst hqlen
        intro hqQ y hy hyq
        by_contra hnot
        have hqy_ne : q ≠ y := fun h => hPY₀_disj y hy (h ▸ hqQ.1)
        rcases hyq with ⟨r, hr⟩
        have hr_ne : r ≠ [] := fun h => hqy_ne (by simpa [h] using hr.symm)
        have hq_ne : q ≠ [] := fun h => by
          have hq_nil : y ++ r = [] := hr.trans h
          exact hY₀_nil ((List.append_eq_nil_iff.mp hq_nil).1 ▸ hy)
        let q' := q.dropLast
        have hq'_eq : q' = y ++ r.dropLast := by
          dsimp [q']
          rw [← hr, List.dropLast_append_of_ne_nil hr_ne]
        have hyq' : y <+: q' := by rw [hq'_eq]; exact List.prefix_append y r.dropLast
        have hq'_not_P₀ : q' ∉ P₀ := fun h => hy.1 (hP₀_pref h hyq')
        have hq'_not_pref : ¬ (y ++ w <+: q') := fun h => hnot (h.trans (List.dropLast_prefix q))
        have hq'_lt : q'.length < q.length := by
          cases q with
          | nil => exact absurd rfl hq_ne
          | cons _ _ => simp [q']
        have hq'_not_Q : q' ∉ Q := fun h => hq'_not_pref (ihq q'.length hq'_lt q' rfl h y hy hyq')
        have hq'_not_P : q' ∉ P_set := fun h => hq'_not_Q ⟨h, hq'_not_P₀⟩
        have hq_eval := congrArg (fun F : FPS A ℤ => F.coeff q) hstar
        simp only [add_coeff, one_coeff, ite_eq_right hq_ne, zero_add, FPS.mul_alpha_coeff] at hq_eval
        rw [(char_coeff_eq_one_iff P_set q).mpr hqQ.1,
          (char_coeff_eq_zero_iff P_set q').mpr hq'_not_P, zero_add] at hq_eval
        have hbC := char_coeff_bounds C q
        have hbPw := char_mul_single_bounds P_set w q
        have hbPaw := char_mul_alpha_mul_single_bounds P_set w q
        have hPaw_eq : (FPS.char P_set * FPS.alpha A * FPS.single w (1 : ℤ)).coeff q = 1 := by omega
        have hPw_eq : (FPS.char P_set * FPS.single w (1 : ℤ)).coeff q = 0 := by omega
        obtain ⟨p, hpP, a, hq_pac⟩ := unpack_P_alpha_w_eq_one hPaw_eq
        let u := p ++ [a]
        have huq : u <+: q := by rw [hq_pac]; exact List.prefix_append u w
        have hyq'2 : y <+: q := by rw [← hr]; exact List.prefix_append y r
        rcases Nat.lt_trichotomy u.length y.length with hlt | heq | hgt
        · have huy : u <+: y := prefix_of_prefix_length_le huq hyq'2 (le_of_lt hlt)
          have huy_ne : u ≠ y := fun h => by subst h; omega
          have huP₀ : u ∈ P₀ := hY₀_proper_pref hy huy huy_ne
          have hPw1 : (FPS.char P_set * FPS.single w (1 : ℤ)).coeff q = 1 := by
            rw [hq_pac]
            simpa [u, FPS.char_coeff_mem (hP₀_sub huP₀)] using
              FPS.mul_single_append_coeff (FPS.char P_set : FPS A ℤ) u w 1
          omega
        · have huy_eq : u = y := eq_of_prefix_length_eq huq hyq'2 heq
          apply hnot
          have hq_eq' : q = y ++ w := by simpa [u, huy_eq] using hq_pac
          rw [hq_eq']
        · have hyu : y <+: u := prefix_of_prefix_length_le hyq'2 huq (le_of_lt hgt)
          have hyu_ne : y ≠ u := fun h => by subst h; omega
          have hyp : y <+: p := by
            have := prefix_dropLast_of_prefix_ne hyu hyu_ne
            simpa [u] using this
          have hp_not_P₀ : p ∉ P₀ := fun h => hy.1 (hP₀_pref h hyp)
          have hpQ : p ∈ Q := ⟨hpP, hp_not_P₀⟩
          have hp_lt : p.length < q.length := by
            rw [hq_pac]
            have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          have hywp := ihq p.length hp_lt p rfl hpQ y hy hyp
          refine hnot (hywp.trans ?_)
          rw [hq_pac, List.append_assoc]
          exact List.prefix_append p ([a] ++ w)
    -- Prefix-freeness of Yw = Y₀ · w
    have hYw_pref : IsPrefixCode Yw := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨y, _, rfl⟩ heq
        exact hw (List.append_eq_nil_iff.mp heq).2
      · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hpref
        have hlen : y₁.length ≤ y₂.length := by
          have := hpref.length_le
          simp only [List.length_append] at this
          omega
        have hy₁₂ : y₁ <+: y₂ := by
          have h1 : y₁ <+: y₂ ++ w := (List.prefix_append y₁ w).trans hpref
          rcases h1 with ⟨s, hs⟩
          refine ⟨y₂.drop y₁.length, ?_⟩
          have htake : (y₂ ++ w).take y₁.length = y₁ := by rw [← hs, List.take_left]
          have htake2 : (y₂ ++ w).take y₁.length = y₂.take y₁.length :=
            List.take_append_of_le_length hlen
          conv_rhs => rw [← List.take_append_drop y₁.length y₂, ← htake2, htake]
        rw [hY₀_prefix.2 y₁ hy₁ y₂ hy₂ hy₁₂]
    -- Partition Q = ⋃ u ∈ U, (u ++ ·) '' Qu u
    let Qu : List A → Set (List A) := fun u => {t | u ++ t ∈ Q}
    let U : Set (List A) := {u ∈ Yw | (Qu u).Nonempty}
    have hU_sub : U ⊆ Yw := fun _ hu => hu.1
    have hYw_fin : Yw.Finite := hY₀_fin.image (fun d => d ++ w)
    have hU_fin : U.Finite := hYw_fin.subset hU_sub
    have hQu_fin : ∀ u : List A, (Qu u).Finite := by
      intro u
      have hinj : Function.Injective (fun t : List A => u ++ t) :=
        fun _ _ h => List.append_cancel_left h
      have hQfin : Q.Finite := hPfin.subset (fun _ hx => hx.1)
      exact hQfin.preimage hinj.injOn
    have hQ_eq_u : ∀ q ∈ Q, ∃! u, u ∈ Yw ∧ u <+: q := by
      intro q hqQ
      obtain ⟨y, hy, hyq⟩ := h_exists_Y₀_pref q hqQ.2
      refine ⟨y ++ w, ⟨⟨y, hy, rfl⟩, hQ_pref_yw q hqQ y hy hyq⟩, ?_⟩
      rintro u ⟨huYw, huq⟩
      rcases le_total u.length (y ++ w).length with hle | hle
      · exact hYw_pref.2 u huYw (y ++ w) ⟨y, hy, rfl⟩
          (prefix_of_prefix_length_le huq (hQ_pref_yw q hqQ y hy hyq) hle)
      · exact (hYw_pref.2 (y ++ w) ⟨y, hy, rfl⟩ u huYw
          (prefix_of_prefix_length_le (hQ_pref_yw q hqQ y hy hyq) huq hle)).symm
    have hQ_char :
        (FPS.char Q : FPS A ℤ) = ∑ u ∈ hU_fin.toFinset, FPS.single u 1 * FPS.char (Qu u) := by
      classical
      ext x
      rw [sum_coeff, FPS.char_coeff]
      by_cases hxQ : x ∈ Q
      · rw [ite_eq_left hxQ]
        obtain ⟨u₀, ⟨hu₀Yw, hu₀x⟩, hu₀_uniq⟩ := hQ_eq_u x hxQ
        have hu₀_Qu : (Qu u₀).Nonempty := by
          rcases hu₀x with ⟨t, ht⟩
          exact ⟨t, by change u₀ ++ t ∈ Q; rwa [ht]⟩
        have hu₀U : u₀ ∈ hU_fin.toFinset := hU_fin.mem_toFinset.mpr ⟨hu₀Yw, hu₀_Qu⟩
        rw [Finset.sum_eq_single u₀]
        · rw [FPS.single_mul_coeff, ite_eq_left hu₀x, one_mul, FPS.char_coeff_mem]
          change u₀ ++ x.drop u₀.length ∈ Q
          rcases hu₀x with ⟨t, rfl⟩
          simpa using hxQ
        · intro u hu hne
          have huYw : u ∈ Yw := (hU_fin.mem_toFinset.mp hu).1
          rw [FPS.single_mul_coeff]
          split_ifs with hux
          · exact absurd (hu₀_uniq u ⟨huYw, hux⟩) hne
          · rfl
        · intro hnot
          exact absurd hu₀U hnot
      · rw [ite_eq_right hxQ, Finset.sum_eq_zero]
        intro u _
        rw [FPS.single_mul_coeff]
        split_ifs with hux
        · rw [one_mul, FPS.char_coeff_not_mem]
          intro hxQu
          change u ++ x.drop u.length ∈ Q at hxQu
          rcases hux with ⟨t, rfl⟩
          simp only [List.drop_left] at hxQu
          exact hxQ hxQu
        · rfl
    have hP_split : (FPS.char P_set : FPS A ℤ) = FPS.char P₀ + FPS.char Q := by
      classical
      ext x
      rw [add_coeff, FPS.char_coeff, FPS.char_coeff, FPS.char_coeff]
      by_cases hxP : x ∈ P_set
      · by_cases hxP₀ : x ∈ P₀
        · have hxQ : x ∉ Q := fun h => h.2 hxP₀
          simp [hxP, hxP₀, hxQ]
        · have hxQ : x ∈ Q := ⟨hxP, hxP₀⟩
          simp [hxP, hxP₀, hxQ]
      · have hxP₀ : x ∉ P₀ := fun h => hxP (hP₀_sub h)
        have hxQ : x ∉ Q := fun h => hxP h.1
        simp [hxP, hxP₀, hxQ]
    -- Claim 4c: [] ∈ Qu u for every u ∈ U
    have h_nil_Qu : ∀ u ∈ U, ([] : List A) ∈ Qu u := by
      intro u huU
      by_contra hnil_Qu
      rcases huU with ⟨⟨yu, hyu, rfl⟩, hne_Qu⟩
      have hfin_set : ((hQu_fin (yu ++ w)).toFinset).Nonempty := by
        rcases hne_Qu with ⟨t₀, ht₀⟩
        exact ⟨t₀, (hQu_fin (yu ++ w)).mem_toFinset.mpr ht₀⟩
      obtain ⟨t, ht_mem, ht_min⟩ := (hQu_fin (yu ++ w)).toFinset.exists_min_image List.length hfin_set
      have htQu : t ∈ Qu (yu ++ w) := (hQu_fin (yu ++ w)).mem_toFinset.mp ht_mem
      have ht_ne : t ≠ [] := fun h => hnil_Qu (h ▸ htQu)
      let q := (yu ++ w) ++ t
      have hqQ : q ∈ Q := htQu
      have hq_ne : q ≠ [] := by
        intro h
        exact hw (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).2
      let q' := q.dropLast
      have hq'_eq : q' = (yu ++ w) ++ t.dropLast := by
        dsimp [q', q]
        rw [List.dropLast_append_of_ne_nil ht_ne]
      have hyq' : yu <+: q' := by
        rw [hq'_eq, List.append_assoc]
        exact List.prefix_append yu (w ++ t.dropLast)
      have hq'_not_P₀ : q' ∉ P₀ := fun h => hyu.1 (hP₀_pref h hyq')
      have hq'_not_P : q' ∉ P_set := by
        intro hq'P
        have hq'Q : q' ∈ Q := ⟨hq'P, hq'_not_P₀⟩
        have hdrop_Qu : t.dropLast ∈ Qu (yu ++ w) := by
          change (yu ++ w) ++ t.dropLast ∈ Q
          rwa [← hq'_eq]
        have hle := ht_min t.dropLast ((hQu_fin (yu ++ w)).mem_toFinset.mpr hdrop_Qu)
        have hlt : t.dropLast.length < t.length := by
          cases t with
          | nil => exact absurd rfl ht_ne
          | cons _ _ => simp
        omega
      have hq_eval := congrArg (fun F : FPS A ℤ => F.coeff q) hstar
      simp only [add_coeff, one_coeff, ite_eq_right hq_ne, zero_add, FPS.mul_alpha_coeff] at hq_eval
      rw [(char_coeff_eq_one_iff P_set q).mpr hqQ.1,
        (char_coeff_eq_zero_iff P_set q').mpr hq'_not_P, zero_add] at hq_eval
      have hbC := char_coeff_bounds C q
      have hbPw := char_mul_single_bounds P_set w q
      have hbPaw := char_mul_alpha_mul_single_bounds P_set w q
      have hPaw_eq : (FPS.char P_set * FPS.alpha A * FPS.single w (1 : ℤ)).coeff q = 1 := by omega
      have hPw_eq : (FPS.char P_set * FPS.single w (1 : ℤ)).coeff q = 0 := by omega
      obtain ⟨p, hpP, a, hq_pac⟩ := unpack_P_alpha_w_eq_one hPaw_eq
      let v := p ++ [a]
      have hvq : v <+: q := by rw [hq_pac]; exact List.prefix_append v w
      have hyq : yu <+: q := by
        dsimp [q]
        rw [List.append_assoc]
        exact List.prefix_append yu (w ++ t)
      rcases Nat.lt_trichotomy v.length yu.length with hlt | heq | hgt
      · have hvy : v <+: yu := prefix_of_prefix_length_le hvq hyq (le_of_lt hlt)
        have hvy_ne : v ≠ yu := fun h => by subst h; omega
        have hvP₀ : v ∈ P₀ := hY₀_proper_pref hyu hvy hvy_ne
        have hPw1 : (FPS.char P_set * FPS.single w (1 : ℤ)).coeff q = 1 := by
          rw [hq_pac]
          simpa [v, FPS.char_coeff_mem (hP₀_sub hvP₀)] using
            FPS.mul_single_append_coeff (FPS.char P_set : FPS A ℤ) v w 1
        omega
      · have hvy_eq : v = yu := eq_of_prefix_length_eq hvq hyq heq
        have hq_eq2 : (yu ++ w) ++ t = (yu ++ w) ++ [] := by
          dsimp [q] at hq_pac ⊢
          rw [hq_pac, ← hvy_eq, List.append_nil]
        have ht0 : t = [] := List.append_cancel_left hq_eq2
        exact ht_ne ht0
      · have hyv : yu <+: v := prefix_of_prefix_length_le hyq hvq (le_of_lt hgt)
        have hyv_ne : yu ≠ v := fun h => by subst h; omega
        have hyp : yu <+: p := by
          have := prefix_dropLast_of_prefix_ne hyv hyv_ne
          simpa [v] using this
        have hp_not_P₀ : p ∉ P₀ := fun h => hyu.1 (hP₀_pref h hyp)
        have hpQ : p ∈ Q := ⟨hpP, hp_not_P₀⟩
        have hywp := hQ_pref_yw p hpQ yu hyu hyp
        rcases hywp with ⟨s, hs⟩
        have hsQu : s ∈ Qu (yu ++ w) := by
          change (yu ++ w) ++ s ∈ Q
          rwa [hs]
        have ht_eq : (yu ++ w) ++ t = (yu ++ w) ++ (s ++ [a] ++ w) := by
          dsimp [q] at hq_pac ⊢
          rw [hq_pac, ← hs]
          simp only [List.append_assoc]
        have ht_eq' : t = s ++ [a] ++ w := List.append_cancel_left ht_eq
        have hs_lt : s.length < t.length := by
          rw [ht_eq']
          have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have hle := ht_min s ((hQu_fin (yu ++ w)).mem_toFinset.mpr hsQu)
        omega
    -- Step 5: Child codes D_u and iterated right-shared substitutions
    let Du : List A → Set (List A) := fun u => {t | u ++ t ∈ C}
    have hC_decomp : (FPS.char C : FPS A ℤ) =
        FPS.char C₀ + ∑ u ∈ hU_fin.toFinset,
          FPS.single u 1 * (FPS.char (Qu u) * (FPS.alpha A - 1) * (1 + FPS.single w 1)) := by
      have hC_eq : (FPS.char C : FPS A ℤ) =
          1 + FPS.char P_set * (FPS.alpha A - 1) * (1 + FPS.single w 1) := by
        rw [← hfact.eq, add_sub_cancel]
      have hC₀_eq : (FPS.char C₀ : FPS A ℤ) =
          1 + FPS.char P₀ * (FPS.alpha A - 1) * (1 + FPS.single w 1) := by
        rw [← hC₀_fact.1.eq, add_sub_cancel]
      rw [hC_eq, hP_split, hQ_char, add_mul, add_mul, ← add_assoc, ← hC₀_eq, Finset.sum_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [mul_assoc]
    have hDu_props : ∀ u ∈ U,
        (Du u).Finite ∧ IsMaximalCode (Du u) ∧
          IsPosFactorization (Du u) (FPS.char (Qu u)) (1 + FPS.single w 1) ∧
          GeneratedPos (Du u) := by
      intro u huU
      have huYw : u ∈ Yw := huU.1
      have hDu_eq : (FPS.char (Du u) : FPS A ℤ) - 1 =
          FPS.char (Qu u) * (FPS.alpha A - 1) * (1 + FPS.single w 1) := by
        rw [sub_eq_iff_eq_add, add_comm]
        ext t
        have hc := congrArg (fun F : FPS A ℤ => F.coeff (u ++ t)) hC_decomp
        have hC_lhs : (FPS.char C : FPS A ℤ).coeff (u ++ t) = (FPS.char (Du u) : FPS A ℤ).coeff t := by
          classical
          rw [FPS.char_coeff, FPS.char_coeff]
          rfl
        have hC₀_rhs : (FPS.char C₀ : FPS A ℤ).coeff (u ++ t) = (1 : FPS A ℤ).coeff t := by
          classical
          rw [FPS.char_coeff, one_coeff]
          by_cases ht0 : t = []
          · subst ht0
            simp [C₀, huYw]
          · have hnotC₀ : u ++ t ∉ C₀ := by
              rintro (⟨hutY₀, _⟩ | hutYw)
              · rcases huYw with ⟨yu, hyu, rfl⟩
                have hyu_pref : yu <+: (yu ++ w) ++ t := by
                  rw [List.append_assoc]; exact List.prefix_append yu (w ++ t)
                have hy_eq := hY₀_prefix.2 yu hyu _ hutY₀ hyu_pref
                have hlen := congrArg List.length hy_eq
                simp only [List.length_append] at hlen
                have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
                omega
              · have hu_eq := hYw_pref.2 u huYw (u ++ t) hutYw (List.prefix_append u t)
                have hlen := congrArg List.length hu_eq
                simp only [List.length_append] at hlen
                have ht_pos : 0 < t.length := List.length_pos_iff.mpr ht0
                omega
            simp [ht0, hnotC₀]
        have hsum_rhs :
            (∑ v ∈ hU_fin.toFinset,
              FPS.single v (1 : ℤ) * (FPS.char (Qu v) * (FPS.alpha A - 1) * (1 + FPS.single w (1 : ℤ)))).coeff
                (u ++ t) =
              (FPS.char (Qu u) * (FPS.alpha A - 1) * (1 + FPS.single w (1 : ℤ)) : FPS A ℤ).coeff t := by
          rw [sum_coeff, Finset.sum_eq_single u]
          · rw [FPS.single_mul_append_coeff, one_mul]
          · intro v hv hvu
            have hvYw : v ∈ Yw := (hU_fin.mem_toFinset.mp hv).1
            rw [FPS.single_mul_coeff]
            split_ifs with hvut
            · exfalso
              apply hvu
              rcases le_total v.length u.length with hle | hle
              · have hvu_pref : v <+: u :=
                  prefix_of_prefix_length_le hvut (List.prefix_append u t) hle
                exact hYw_pref.2 v hvYw u huYw hvu_pref
              · have huv_pref : u <+: v :=
                  prefix_of_prefix_length_le (List.prefix_append u t) hvut hle
                exact (hYw_pref.2 u huYw v hvYw huv_pref).symm
            · rfl
          · intro hnot
            exact absurd (hU_fin.mem_toFinset.mpr huU) hnot
        rw [add_coeff, sum_coeff] at hc
        rw [← hC_lhs, hc, hC₀_rhs, ← sum_coeff, hsum_rhs, ← add_coeff]
      have hDu_nil : ([] : List A) ∉ Du u := by
        rw [← char_coeff_eq_zero_iff (Du u) []]
        have h0 := congrArg (fun F : FPS A ℤ => F.coeff []) hDu_eq
        simp only [sub_coeff, one_coeff_nil, mul_coeff_nil, FPS.alpha_coeff_nil,
          add_coeff, FPS.single_coeff_of_ne hw.symm, add_zero, zero_sub, mul_one, mul_neg] at h0
        rw [(char_coeff_eq_one_iff (Qu u) []).mpr (h_nil_Qu u huU)] at h0
        linarith
      have hQu_nil : (FPS.char (Qu u) : FPS A ℤ).coeff [] = 1 :=
        (char_coeff_eq_one_iff (Qu u) []).mpr (h_nil_Qu u huU)
      have h1w_poly : (1 + FPS.single w (1 : ℤ) : FPS A ℤ).IsPoly :=
        FPS.isPoly_one.add (FPS.isPoly_single w 1)
      have h1w_nil : (1 + FPS.single w (1 : ℤ) : FPS A ℤ).coeff [] = 1 := by
        rw [add_coeff, one_coeff_nil, FPS.single_coeff_of_ne hw.symm, add_zero]
      have hDu_fact : IsPosFactorization (Du u) (FPS.char (Qu u)) (1 + FPS.single w 1) :=
        ⟨⟨FPS.isPoly_char_of_finite (hQu_fin u), h1w_poly, hQu_nil, h1w_nil, hDu_eq⟩,
          fun x => (char_coeff_bounds (Qu u) x).1,
          fun x => add_nonneg (by simp only [one_coeff]; split_ifs <;> decide)
            (fps_single_nonneg w (by decide) x)⟩
      obtain ⟨hDufin, hDumax⟩ := char_maximalCode_of_posFactorization hDu_nil hDu_fact
      have hQu_card_lt : (hQu_fin u).toFinset.card < n := by
        have hinj : Function.Injective (fun t : List A => u ++ t) :=
          fun _ _ h => List.append_cancel_left h
        have himg_sub : (hQu_fin u).toFinset.image (fun t => u ++ t) ⊆ hPfin.toFinset.erase [] := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          have htQu : t ∈ Qu u := (hQu_fin u).mem_toFinset.mp ht
          have hu_ne : u ≠ [] := hYw_pref.1 u huYw
          have hut_ne : u ++ t ≠ [] := fun h => hu_ne (List.append_eq_nil_iff.mp h).1
          exact Finset.mem_erase.mpr ⟨hut_ne, hPfin.mem_toFinset.mpr htQu.1⟩
        have hlt_P : (hQu_fin u).toFinset.card < hPfin.toFinset.card := by
          calc (hQu_fin u).toFinset.card
              = ((hQu_fin u).toFinset.image (fun t => u ++ t)).card :=
            (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (hPfin.toFinset.erase []).card := Finset.card_le_card himg_sub
          _ < hPfin.toFinset.card := Finset.card_erase_lt_of_mem (hPfin.mem_toFinset.mpr hnilP)
        omega
      have hDu_gen : GeneratedPos (Du u) :=
        ih (hQu_fin u).toFinset.card hQu_card_lt hDufin hDumax (hQu_fin u) le_rfl hDu_fact
      exact ⟨hDufin, hDumax, hDu_fact, hDu_gen⟩
    -- Iterated Generated.substRight along a Nodup enumeration of hU_fin.toFinset
    have hiter : ∀ l : List (List A), l.Nodup → (∀ u ∈ l, u ∈ U) →
        let Cl : Set (List A) := (C₀ \ {u | u ∈ l}) ∪ ⋃ u ∈ l, (fun t => u ++ t) '' Du u
        let Pl : FPS A ℤ := FPS.char P₀ + (l.map (fun u => FPS.single u (1 : ℤ) * FPS.char (Qu u))).sum
        GeneratedPos Cl ∧ Factorizes true Cl Pl (1 + FPS.single w 1) := by
      intro l
      induction l with
      | nil =>
        intro _ _
        simp only [List.not_mem_nil, Set.ofPred_false, Set.sdiff_empty, Set.iUnion_of_empty,
          Set.iUnion_empty, Set.union_empty, List.map_nil, List.sum_nil, add_zero]
        exact ⟨hC₀_gen, hC₀_fact⟩
      | cons u l ihl =>
        intro hnodup hsub
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨hu_not_l, hl_nodup⟩
        have huU : u ∈ U := hsub u (by simp)
        have hlU : ∀ v ∈ l, v ∈ U := fun v hv => hsub v (by simp [hv])
        obtain ⟨hCl_gen, hCl_fact⟩ := ihl hl_nodup hlU
        set Cl := (C₀ \ {v | v ∈ l}) ∪ ⋃ v ∈ l, (fun t => v ++ t) '' Du v
        set Pl := FPS.char P₀ + (l.map (fun v => FPS.single v (1 : ℤ) * FPS.char (Qu v))).sum
        have hu_mem_Cl : u ∈ Cl :=
          Or.inl ⟨Or.inr huU.1, fun h => hu_not_l h⟩
        obtain ⟨_, hDu_max, hDu_fact, hDu_gen⟩ := hDu_props u huU
        have hDu_fact' : Factorizes true (Du u) (FPS.char (Qu u)) (1 + FPS.single w 1) :=
          isPosFactorization_iff_factorizes_true.mp hDu_fact
        have hsubst_gen : GeneratedPos ((Cl \ {u}) ∪ (fun t => u ++ t) '' Du u) :=
          Generated.substRight hu_mem_Cl hCl_gen hDu_gen
            ⟨Pl, FPS.char (Qu u), 1 + FPS.single w 1, hCl_fact, hDu_fact'⟩
        have hsubst_prop := substRight_disjoint_and_factorizes hu_mem_Cl
          hCl_gen.isMaximalCode hDu_max hCl_fact hDu_fact'
        have hu_not_union : u ∉ ⋃ v ∈ l, (fun t => v ++ t) '' Du v := by
          simp only [Set.mem_iUnion, Set.mem_image]
          rintro ⟨v, hv, t, _, hvt⟩
          have hvYw : v ∈ Yw := (hlU v hv).1
          have hvu : v = u := hYw_pref.2 v hvYw u huU.1 ⟨t, hvt⟩
          exact hu_not_l (hvu ▸ hv)
        have hCl_eq : (Cl \ {u}) ∪ (fun t => u ++ t) '' Du u =
            (C₀ \ {v | v ∈ u :: l}) ∪ ⋃ v ∈ u :: l, (fun t => v ++ t) '' Du v := by
          ext x
          simp only [Cl, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            Set.mem_iUnion, Set.mem_image, List.mem_cons]
          constructor
          · rintro (⟨hxCl, hxne⟩ | ⟨t, ht, rfl⟩)
            · rcases hxCl with ⟨hxC₀, hx_not_l⟩ | ⟨v, hv, t, ht, rfl⟩
              · exact Or.inl ⟨hxC₀, by rintro (rfl | h); exact hxne rfl; exact hx_not_l h⟩
              · exact Or.inr ⟨v, Or.inr hv, t, ht, rfl⟩
            · exact Or.inr ⟨u, Or.inl rfl, t, ht, rfl⟩
          · rintro (⟨hxC₀, hx_not_ul⟩ | ⟨v, (rfl | hv), t, ht, rfl⟩)
            · push Not at hx_not_ul
              exact Or.inl ⟨Or.inl ⟨hxC₀, hx_not_ul.2⟩, hx_not_ul.1⟩
            · exact Or.inr ⟨t, ht, rfl⟩
            · refine Or.inl ⟨Or.inr ⟨v, hv, t, ht, rfl⟩, ?_⟩
              intro heq
              apply hu_not_union
              rw [← heq]
              exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, t, ht, rfl⟩⟩
        have hPl_eq : Pl + FPS.single u (1 : ℤ) * FPS.char (Qu u) =
            FPS.char P₀ + ((u :: l).map (fun v => FPS.single v (1 : ℤ) * FPS.char (Qu v))).sum := by
          simp only [Pl, List.map_cons, List.sum_cons]
          abel
        rw [hCl_eq] at hsubst_gen
        have hsubst_fact := hsubst_prop.2.2.2
        rw [hCl_eq, hPl_eq] at hsubst_fact
        exact ⟨hsubst_gen, hsubst_fact⟩
    let l := hU_fin.toFinset.toList
    have hl_nodup : l.Nodup := Finset.nodup_toList _
    have hl_sub : ∀ u ∈ l, u ∈ U := fun u hu =>
      hU_fin.mem_toFinset.mp (Finset.mem_toList.mp hu)
    obtain ⟨hCl_gen, hCl_fact⟩ := hiter l hl_nodup hl_sub
    have hsum_list : (l.map (fun u => FPS.single u (1 : ℤ) * FPS.char (Qu u))).sum =
        ∑ u ∈ hU_fin.toFinset, FPS.single u (1 : ℤ) * FPS.char (Qu u) := by
      have h_perm : l.toFinset = hU_fin.toFinset := by
        ext u
        simp [l]
      rw [← h_perm]
      exact (List.sum_toFinset _ hl_nodup).symm
    have hPl_eq_P : FPS.char P₀ + (l.map (fun u => FPS.single u (1 : ℤ) * FPS.char (Qu u))).sum =
        FPS.char P_set := by
      rw [hsum_list, ← hQ_char, ← hP_split]
    have hC_eq_Cl : ((C₀ \ {u | u ∈ l}) ∪ ⋃ u ∈ l, (fun t => u ++ t) '' Du u) = C := by
      rw [← char_eq_char_iff]
      have h1 := hCl_fact.1.eq
      rw [hPl_eq_P, ← hfact.eq] at h1
      exact sub_left_inj.mp h1
    rwa [hC_eq_Cl] at hCl_gen

theorem generatedPos_of_right_factor_one_add_word {A : Type*} [Fintype A]
    {C P_set : Set (List A)} {w : List A}
    (hCfin : C.Finite) (hCmax : IsMaximalCode C) (hPfin : P_set.Finite) (hw : w ≠ [])
    (hfact : IsPosFactorization C (FPS.char P_set) (1 + FPS.single w 1)) :
    GeneratedPos C :=
  generatedPos_of_right_factor_one_add_word_aux hw hPfin.toFinset.card hCfin hCmax hPfin le_rfl hfact

theorem generatedPos_of_left_factor_one_add_word {A : Type*} [Fintype A]
    {C S_set : Set (List A)} {w : List A}
    (hCfin : C.Finite) (hCmax : IsMaximalCode C) (hSfin : S_set.Finite) (hw : w ≠ [])
    (hfact : IsPosFactorization C (1 + FPS.single w 1) (FPS.char S_set)) :
    GeneratedPos C := by
  have hw_rev : w.reverse ≠ [] := by simpa using hw
  have hrev_fact := isPosFactorization_reverse_iff.mpr hfact
  rw [revFPS_char, revFPS_add, revFPS_one, revFPS_single] at hrev_fact
  exact Generated.reverse_iff.mp
    (generatedPos_of_right_factor_one_add_word
      (hCfin.image List.reverse) (isMaximalCode_reverse hCmax)
      (hSfin.image List.reverse) hw_rev hrev_fact)

private theorem char_wsSupport_eq_of_zeroOne {A : Type*} {F : FPS A ℤ}
    (h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1) :
    FPS.char (wsSupport F.coeff) = F := by
  ext w
  rw [FPS.char_coeff]
  rcases h01 w with h0 | h1
  · have hnot : w ∉ wsSupport F.coeff := fun hm => hm h0
    simp [hnot, h0]
  · have hmem : w ∈ wsSupport F.coeff := by simp [mem_wsSupport, h1]
    simp [hmem, h1]

private theorem exists_word_of_ncard_eq_two {A : Type*} {F : FPS A ℤ}
    (hFp : F.IsPoly) (h0 : F.coeff [] = 1) (h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1)
    (hcard : (wsSupport F.coeff).ncard = 2) :
    ∃ w : List A, w ≠ [] ∧ F = 1 + FPS.single w 1 := by
  classical
  have hfin_card : hFp.toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hFp]
    exact hcard
  have hnil_mem : ([] : List A) ∈ hFp.toFinset :=
    hFp.mem_toFinset.mpr (by simp [h0])
  have herase_card : (hFp.toFinset.erase []).card = 1 := by
    rw [Finset.card_erase_of_mem hnil_mem, hfin_card]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase_card
  have hw_mem : w ∈ hFp.toFinset.erase [] := by rw [hw_eq]; exact Finset.mem_singleton_self w
  have hw_ne : w ≠ [] := (Finset.mem_erase.mp hw_mem).1
  refine ⟨w, hw_ne, ?_⟩
  ext u
  rw [add_coeff, one_coeff, FPS.single_coeff]
  by_cases hu_nil : u = []
  · subst hu_nil
    simp [h0, hw_ne.symm]
  · by_cases hu_w : u = w
    · subst hu_w
      have hu_supp : u ∈ hFp.toFinset := (Finset.mem_erase.mp hw_mem).2
      have hne0 : F.coeff u ≠ 0 := hFp.mem_toFinset.mp hu_supp
      have h1 : F.coeff u = 1 := (h01 u).resolve_left hne0
      simp [hu_nil, h1]
    · have hu_not_erase : u ∉ hFp.toFinset.erase [] := by
        rw [hw_eq, Finset.mem_singleton]
        exact hu_w
      have hu_not_supp : u ∉ hFp.toFinset := by
        intro hmem
        exact hu_not_erase (Finset.mem_erase.mpr ⟨hu_nil, hmem⟩)
      have h0u : F.coeff u = 0 := by
        by_contra hne0
        exact hu_not_supp (hFp.mem_toFinset.mpr hne0)
      simp [hu_nil, hu_w, h0u]

theorem generatedPos_of_factor_card_two {A : Type*} [Fintype A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P Q : FPS A ℤ} (hPQ : IsPosFactorization C P Q)
    (hcard2 : (wsSupport P.coeff).ncard = 2 ∨ (wsSupport Q.coeff).ncard = 2) :
    GeneratedPos C := by
  obtain ⟨hP01, hQ01⟩ := PosFactorizing.char_factors hCmax hPQ
  rcases hcard2 with hP2 | hQ2
  · obtain ⟨w, hw_ne, hP_eq⟩ := exists_word_of_ncard_eq_two hPQ.polyP hPQ.nilP hP01 hP2
    have hQfin : (wsSupport Q.coeff).Finite := hPQ.polyQ
    have hQ_eq := (char_wsSupport_eq_of_zeroOne hQ01).symm
    rw [hP_eq, hQ_eq] at hPQ
    exact generatedPos_of_left_factor_one_add_word hCfin hCmax hQfin hw_ne hPQ
  · obtain ⟨w, hw_ne, hQ_eq⟩ := exists_word_of_ncard_eq_two hPQ.polyQ hPQ.nilQ hQ01 hQ2
    have hPfin : (wsSupport P.coeff).Finite := hPQ.polyP
    have hP_eq := (char_wsSupport_eq_of_zeroOne hP01).symm
    rw [hP_eq, hQ_eq] at hPQ
    exact generatedPos_of_right_factor_one_add_word hCfin hCmax hPfin hw_ne hPQ

end TwoTermFactorProof

end DeFeliceLetterCode
