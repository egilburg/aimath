module

public import DeFeliceLetterCode.Defs
public import DeFeliceLetterCode.Witness

@[expose] public section

/-!
# Larger Alphabets and the Unary Case (`DeFeliceLetterCode.LargerAlphabets`)

This module formalizes Section 5 (*Larger alphabets* and the unary case) of the report:
1. Lifting the 13-word binary witness `C₁₃` to any finite alphabet `B` of cardinality `≥ 2`
   with distinguished letters `a₀ ≠ b₀` (`liftedWitness a₀ b₀`), decomposing
   `1 + liftPoly φ P₁₃ * (FPS.alpha B - 1) * liftPoly φ S₁₃` as the characteristic series of
   the disjoint union of `C₁₃` (embedded via `a₀, b₀`) and words `u ++ [x] ++ v` with a unique
   fresh letter `x ∉ {a₀, b₀}` separating a `P₁₃`-prefix and `S₁₃`-suffix.
2. Finiteness, positive factorization, maximality, membership `[a₀] ∈ C`, and exact word count
   `1 + 12 * (|B| - 1)` for `liftedWitness a₀ b₀`.
3. Restriction back to `BinLet` (`restrict_liftedWitness_eq`) and transfer of the signed
   non-generability obstruction (`liftedWitness_not_generatedSigned_of`, `thm_larger_alphabets_of`).
4. The unary alphabet theorem (`unary_letter_code_eq_singleton`): over a 1-letter alphabet, any
   code containing `[a₀]` equals `{[a₀]}` and is finite, maximal, positively factorizing, and in
   `GeneratedPos`.
-/

set_option autoImplicit false

namespace DeFeliceLetterCode

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section LiftedWitnessDefinition

/-- The 13-word binary witness lifted to an arbitrary alphabet `B` along `.a ↦ [a₀]`, `.b ↦ [b₀]`. -/
noncomputable def liftedWitness {B : Type*} (a₀ b₀ : B) : Set (List B) :=
  let φ : BinLet → List B := fun | .a => [a₀] | .b => [b₀]
  {w | (1 + liftPoly φ P₁₃ * (FPS.alpha B - 1) * liftPoly φ S₁₃).coeff w = 1}

end LiftedWitnessDefinition

section LiftedWitnessHelpers

private def binMap {B : Type*} (a₀ b₀ : B) : BinLet → B
  | .a => a₀
  | .b => b₀

private def binWord {B : Type*} (a₀ b₀ : B) : BinLet → List B
  | .a => [a₀]
  | .b => [b₀]

private theorem binMap_inj {B : Type*} {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    Function.Injective (binMap a₀ b₀) := by
  intro x y h
  cases x <;> cases y <;> simp_all [binMap]

private theorem binWord_inj {B : Type*} {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    Function.Injective (binWord a₀ b₀) := by
  intro x y h
  cases x <;> cases y <;> simp_all [binWord]

private theorem binWord_ne_nil {B : Type*} (a₀ b₀ : B) (t : BinLet) :
    binWord a₀ b₀ t ≠ [] := by
  cases t <;> simp [binWord]

private theorem wordLift_binWord {B : Type*} (a₀ b₀ : B) (ws : List BinLet) :
    wordLift (binWord a₀ b₀) ws = ws.map (binMap a₀ b₀) := by
  induction ws with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [wordLift_cons, binWord, binMap, ih]

private theorem wordLift_binWord_inj {B : Type*} {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    Function.Injective (wordLift (binWord a₀ b₀)) := by
  intro u v huv
  rw [wordLift_binWord, wordLift_binWord] at huv
  exact List.map_injective_iff.mpr (binMap_inj hab) huv

private theorem mem_binPair_of_mem_wordLift {B : Type*} (a₀ b₀ : B) (ws : List BinLet) {c : B}
    (hc : c ∈ wordLift (binWord a₀ b₀) ws) : c = a₀ ∨ c = b₀ := by
  rw [wordLift_binWord] at hc
  rcases List.mem_map.mp hc with ⟨t, _, rfl⟩
  cases t <;> simp [binMap]

private def freshAlphaSet {B : Type*} (a₀ b₀ : B) : Set (List B) :=
  {w | ∃ x : B, x ≠ a₀ ∧ x ≠ b₀ ∧ w = [x]}

private theorem alpha_eq_liftPoly_add_fresh {B : Type*} {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    (FPS.alpha B : FPS B ℤ) =
      liftPoly (binWord a₀ b₀) (FPS.alpha BinLet) + FPS.char (freshAlphaSet a₀ b₀) := by
  classical
  rw [liftPoly_alpha (binWord_inj hab)]
  ext w
  rw [add_coeff, FPS.alpha_coeff, FPS.char_coeff, FPS.char_coeff]
  rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · have h1 : ¬ ([] : List B) ∈ Set.range (binWord a₀ b₀) := by
      rintro ⟨t, ht⟩; exact binWord_ne_nil a₀ b₀ t ht
    have h2 : ¬ ([] : List B) ∈ freshAlphaSet a₀ b₀ := by
      rintro ⟨z, _, _, hz⟩; simp at hz
    rw [ite_eq_right (by simp), ite_eq_right h1, ite_eq_right h2, add_zero]
  · rw [ite_eq_left (by simp)]
    by_cases hxa : x = a₀
    · rw [hxa]
      have h1 : [a₀] ∈ Set.range (binWord a₀ b₀) := ⟨.a, rfl⟩
      have h2 : [a₀] ∉ freshAlphaSet a₀ b₀ := by
        rintro ⟨z, hza, _, hz⟩; exact hza (List.singleton_inj.mp hz).symm
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases hxb : x = b₀
      · rw [hxb]
        have h1 : [b₀] ∈ Set.range (binWord a₀ b₀) := ⟨.b, rfl⟩
        have h2 : [b₀] ∉ freshAlphaSet a₀ b₀ := by
          rintro ⟨z, _, hzb, hz⟩; exact hzb (List.singleton_inj.mp hz).symm
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · have h1 : [x] ∉ Set.range (binWord a₀ b₀) := by
          rintro ⟨t, ht⟩
          cases t <;> simp [binWord] at ht
          · exact hxa ht.symm
          · exact hxb ht.symm
        have h2 : [x] ∈ freshAlphaSet a₀ b₀ := ⟨x, hxa, hxb, rfl⟩
        rw [ite_eq_right h1, ite_eq_left h2, zero_add]
  · have h1 : ¬ (x :: y :: ys) ∈ Set.range (binWord a₀ b₀) := by
      rintro ⟨t, ht⟩; cases t <;> simp [binWord] at ht
    have h2 : ¬ (x :: y :: ys) ∈ freshAlphaSet a₀ b₀ := by
      rintro ⟨z, _, _, hz⟩; simp at hz
    rw [ite_eq_right (by simp), ite_eq_right h1, ite_eq_right h2, add_zero]

private theorem fps_eq_char_wsSupport {A : Type*} {F : FPS A ℤ}
    (h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1) :
    F = FPS.char (wsSupport F.coeff) := by
  ext w
  rw [FPS.char_coeff]
  rcases h01 w with h0 | h1
  · have hnot : w ∉ wsSupport F.coeff := fun hm => hm h0
    simp [h0, hnot]
  · have hmem : w ∈ wsSupport F.coeff := by simp [h1]
    simp [h1, hmem]

private def freshAppendLeft {B : Type*} (a₀ b₀ : B) (U : Set (List B)) : Set (List B) :=
  {t | ∃ u ∈ U, ∃ x : B, x ≠ a₀ ∧ x ≠ b₀ ∧ t = u ++ [x]}

private def freshMiddle {B : Type*} (a₀ b₀ : B) (U V : Set (List B)) : Set (List B) :=
  {w | ∃ u ∈ U, ∃ x : B, x ≠ a₀ ∧ x ≠ b₀ ∧ ∃ v ∈ V, w = u ++ [x] ++ v}

private theorem char_mul_freshAlpha {B : Type*} (a₀ b₀ : B) (U : Set (List B)) :
    (FPS.char U : FPS B ℤ) * FPS.char (freshAlphaSet a₀ b₀) =
      FPS.char (freshAppendLeft a₀ b₀ U) := by
  classical
  ext t
  rw [mul_coeff, FPS.char_coeff]
  rcases List.eq_nil_or_concat t with rfl | ⟨p, y, rfl⟩
  · have hnot : ([] : List B) ∉ freshAppendLeft a₀ b₀ U := by
      rintro ⟨u, _, x, _, _, h⟩
      simp at h
    rw [ite_eq_right hnot, Finset.sum_eq_zero]
    intro i _
    have hdrop_nil : ([] : List B).drop i = [] := by simp
    have hnot_fresh : ([] : List B) ∉ freshAlphaSet a₀ b₀ := by
      rintro ⟨z, _, _, hz⟩; simp at hz
    rw [hdrop_nil, FPS.char_coeff_not_mem hnot_fresh, mul_zero]
  · rw [List.concat_eq_append]
    let k : Fin ((p ++ [y]).length + 1) := ⟨p.length, by simp⟩
    have hsum : (∑ i : Fin ((p ++ [y]).length + 1),
        (FPS.char U : FPS B ℤ).coeff ((p ++ [y]).take i) *
          (FPS.char (freshAlphaSet a₀ b₀) : FPS B ℤ).coeff ((p ++ [y]).drop i)) =
        (FPS.char U : FPS B ℤ).coeff ((p ++ [y]).take k) *
          (FPS.char (freshAlphaSet a₀ b₀) : FPS B ℤ).coeff ((p ++ [y]).drop k) := by
      refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hne_len : i.val ≠ p.length := fun h => hi (Fin.ext h)
      have hi_le : i.val ≤ (p ++ [y]).length := Nat.lt_succ_iff.mp i.isLt
      have hnot_fresh : (p ++ [y]).drop i ∉ freshAlphaSet a₀ b₀ := by
        rintro ⟨z, _, _, hz⟩
        have hlen := congrArg List.length hz
        simp only [List.length_drop, List.length_append, List.length_singleton] at hi_le hlen
        omega
      rw [FPS.char_coeff_not_mem hnot_fresh, mul_zero]
    rw [hsum]
    have htake : (p ++ [y]).take k = p := by simp [k]
    have hdrop : (p ++ [y]).drop k = [y] := by simp [k]
    rw [htake, hdrop, FPS.char_coeff, FPS.char_coeff]
    have hmem_iff : p ++ [y] ∈ freshAppendLeft a₀ b₀ U ↔
        (p ∈ U ∧ [y] ∈ freshAlphaSet a₀ b₀) := by
      constructor
      · rintro ⟨u, hu, x, hxa, hxb, heq⟩
        have hlen : u.length = p.length := by
          have := congrArg List.length heq
          simp at this
          omega
        have hu_eq : u = p := by
          have h1 := congrArg (List.take p.length) heq
          rw [List.take_left, ← hlen, List.take_left] at h1
          exact h1.symm
        subst hu_eq
        have hx_eq : x = y := by
          have h1 := List.append_cancel_left heq
          exact (List.cons.inj h1).1.symm
        subst hx_eq
        exact ⟨hu, x, hxa, hxb, rfl⟩
      · rintro ⟨hp, x, hxa, hxb, hy⟩
        exact ⟨p, hp, x, hxa, hxb, by rw [hy]⟩
    by_cases hp : p ∈ U <;> by_cases hy : [y] ∈ freshAlphaSet a₀ b₀ <;> simp [hmem_iff, hp, hy]

private theorem fresh_split_unique {B : Type*} {a₀ b₀ : B}
    {u₁ u₂ v₁ v₂ : List B} {x₁ x₂ : B}
    (hu₁ : ∀ c ∈ u₁, c = a₀ ∨ c = b₀) (hu₂ : ∀ c ∈ u₂, c = a₀ ∨ c = b₀)
    (hx₁ : x₁ ≠ a₀ ∧ x₁ ≠ b₀) (hx₂ : x₂ ≠ a₀ ∧ x₂ ≠ b₀)
    (heq : u₁ ++ [x₁] ++ v₁ = u₂ ++ [x₂] ++ v₂) :
    u₁ = u₂ ∧ x₁ = x₂ ∧ v₁ = v₂ := by
  have hlen : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (u₁ ++ [x₁] ++ v₁)[u₁.length]? = some x₁ := by simp [List.append_assoc]
      have h2 : (u₂ ++ [x₂] ++ v₂)[u₁.length]? = some u₂[u₁.length] := by
        rw [List.append_assoc, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem hlt]
      rw [← heq, h1] at h2
      have hx_eq := Option.some.inj h2
      rcases hu₂ u₂[u₁.length] (List.getElem_mem hlt) with h | h
      · exact hx₁.1 (hx_eq ▸ h)
      · exact hx₁.2 (hx_eq ▸ h)
    · have h1 : (u₂ ++ [x₂] ++ v₂)[u₂.length]? = some x₂ := by simp [List.append_assoc]
      have h2 : (u₁ ++ [x₁] ++ v₁)[u₂.length]? = some u₁[u₂.length] := by
        rw [List.append_assoc, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem hgt]
      rw [heq, h1] at h2
      have hx_eq := Option.some.inj h2
      rcases hu₁ u₁[u₂.length] (List.getElem_mem hgt) with h | h
      · exact hx₂.1 (hx_eq ▸ h)
      · exact hx₂.2 (hx_eq ▸ h)
  have hu : u₁ = u₂ := by
    have htake := congrArg (List.take u₁.length) heq
    rw [List.append_assoc, List.take_left, hlen, List.append_assoc, List.take_left] at htake
    exact htake
  subst hu
  have hrest : [x₁] ++ v₁ = [x₂] ++ v₂ := by
    simpa [List.append_assoc] using heq
  rcases List.cons.inj hrest with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

private theorem char_freshAppendLeft_mul_char {B : Type*} {a₀ b₀ : B}
    {U V : Set (List B)} (hU : ∀ u ∈ U, ∀ c ∈ u, c = a₀ ∨ c = b₀) :
    (FPS.char (freshAppendLeft a₀ b₀ U) : FPS B ℤ) * FPS.char V =
      FPS.char (freshMiddle a₀ b₀ U V) := by
  classical
  ext w
  rw [mul_coeff, FPS.char_coeff]
  by_cases hw : w ∈ freshMiddle a₀ b₀ U V
  · rw [ite_eq_left hw]
    rcases hw with ⟨u, hu, x, hxa, hxb, v, hv, rfl⟩
    let k : Fin ((u ++ [x] ++ v).length + 1) := ⟨(u ++ [x]).length, by simp⟩
    have hsum : (∑ i : Fin ((u ++ [x] ++ v).length + 1),
        (FPS.char (freshAppendLeft a₀ b₀ U) : FPS B ℤ).coeff ((u ++ [x] ++ v).take i) *
          (FPS.char V : FPS B ℤ).coeff ((u ++ [x] ++ v).drop i)) =
        (FPS.char (freshAppendLeft a₀ b₀ U) : FPS B ℤ).coeff ((u ++ [x] ++ v).take k) *
          (FPS.char V : FPS B ℤ).coeff ((u ++ [x] ++ v).drop k) := by
      refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases h1 : (u ++ [x] ++ v).take i ∈ freshAppendLeft a₀ b₀ U
      · by_cases h2 : (u ++ [x] ++ v).drop i ∈ V
        · exfalso
          rcases h1 with ⟨u', hu', x', hxa', hxb', htake⟩
          have hcat : (u ++ [x] ++ v).take i ++ (u ++ [x] ++ v).drop i = u ++ [x] ++ v :=
            List.take_append_drop i.val (u ++ [x] ++ v)
          rw [htake] at hcat
          have hsplit := fresh_split_unique (hU u' hu') (hU u hu) ⟨hxa', hxb'⟩ ⟨hxa, hxb⟩ hcat
          apply hi
          ext
          have hi_le : i.val ≤ (u ++ [x] ++ v).length := Nat.lt_succ_iff.mp i.isLt
          have hlen_take : ((u ++ [x] ++ v).take i).length = i.val := List.length_take_of_le hi_le
          rw [← hlen_take, htake, hsplit.1]
          simp [k]
        · rw [FPS.char_coeff_not_mem h2, mul_zero]
      · rw [FPS.char_coeff_not_mem h1, zero_mul]
    rw [hsum]
    have htake : (u ++ [x] ++ v).take k = u ++ [x] := by
      dsimp [k]
      exact List.take_left
    have hdrop : (u ++ [x] ++ v).drop k = v := by
      dsimp [k]
      exact List.drop_left
    have hmem_L : u ++ [x] ∈ freshAppendLeft a₀ b₀ U := ⟨u, hu, x, hxa, hxb, rfl⟩
    rw [htake, hdrop, FPS.char_coeff_mem hmem_L, FPS.char_coeff_mem hv, mul_one]
  · rw [ite_eq_right hw, Finset.sum_eq_zero]
    intro i _
    by_cases h1 : w.take i ∈ freshAppendLeft a₀ b₀ U
    · by_cases h2 : w.drop i ∈ V
      · exfalso
        rcases h1 with ⟨u, hu, x, hxa, hxb, htake⟩
        apply hw
        have hcat := List.take_append_drop i.val w
        rw [htake] at hcat
        exact ⟨u, hu, x, hxa, hxb, w.drop i, h2, by simpa [List.append_assoc] using hcat.symm⟩
      · rw [FPS.char_coeff_not_mem h2, mul_zero]
    · rw [FPS.char_coeff_not_mem h1, zero_mul]

private theorem char_add_char_of_disjoint {A : Type*} {S₁ S₂ : Set (List A)}
    (hdisj : Disjoint S₁ S₂) :
    (FPS.char S₁ : FPS A ℤ) + FPS.char S₂ = FPS.char (S₁ ∪ S₂) := by
  classical
  ext w
  rw [add_coeff, FPS.char_coeff, FPS.char_coeff, FPS.char_coeff]
  by_cases h1 : w ∈ S₁ <;> by_cases h2 : w ∈ S₂
  · exact absurd h2 (Set.disjoint_left.mp hdisj h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private noncomputable def liftedWitnessSet {B : Type*} (a₀ b₀ : B) : Set (List B) :=
  wordLift (binWord a₀ b₀) '' C₁₃ ∪
    freshMiddle a₀ b₀
      (wordLift (binWord a₀ b₀) '' wsSupport P₁₃.coeff)
      (wordLift (binWord a₀ b₀) '' wsSupport S₁₃.coeff)

private theorem liftedWitness_char_eq {B : Type*} {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    1 + liftPoly (binWord a₀ b₀) P₁₃ * (FPS.alpha B - 1) * liftPoly (binWord a₀ b₀) S₁₃ =
      FPS.char (liftedWitnessSet a₀ b₀) := by
  let φ := binWord a₀ b₀
  have hwl_inj : Function.Injective (wordLift φ) := wordLift_binWord_inj hab
  have ⟨hP01, hS01⟩ := PosFactorizing.char_factors C₁₃_isMaximalCode C₁₃_isPosFactorization
  have hP_char : P₁₃ = FPS.char (wsSupport P₁₃.coeff) := fps_eq_char_wsSupport hP01
  have hS_char : S₁₃ = FPS.char (wsSupport S₁₃.coeff) := fps_eq_char_wsSupport hS01
  have hP_lift : liftPoly φ P₁₃ = FPS.char (wordLift φ '' wsSupport P₁₃.coeff) := by
    conv_lhs => rw [hP_char]
    exact liftPoly_char φ P₁₃_isPoly hwl_inj
  have hS_lift : liftPoly φ S₁₃ = FPS.char (wordLift φ '' wsSupport S₁₃.coeff) := by
    conv_lhs => rw [hS_char]
    exact liftPoly_char φ S₁₃_isPoly hwl_inj
  have hC13_char : 1 + P₁₃ * (FPS.alpha BinLet - 1) * S₁₃ = FPS.char C₁₃ := by
    rw [← C₁₃_isPosFactorization.eq]
    abel
  have hC13_lift :
      1 + liftPoly φ P₁₃ * liftPoly φ (FPS.alpha BinLet - 1) * liftPoly φ S₁₃ =
        FPS.char (wordLift φ '' C₁₃) := by
    have hPA_poly : (P₁₃ * (FPS.alpha BinLet - 1)).IsPoly :=
      P₁₃_isPoly.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)
    calc
      1 + liftPoly φ P₁₃ * liftPoly φ (FPS.alpha BinLet - 1) * liftPoly φ S₁₃
          = liftPoly φ 1 + liftPoly φ (P₁₃ * (FPS.alpha BinLet - 1) * S₁₃) := by
        rw [liftPoly_one, liftPoly_mul φ hPA_poly S₁₃_isPoly,
          liftPoly_mul φ P₁₃_isPoly (FPS.isPoly_alpha.sub FPS.isPoly_one)]
      _ = liftPoly φ (1 + P₁₃ * (FPS.alpha BinLet - 1) * S₁₃) :=
        (liftPoly_add φ FPS.isPoly_one (hPA_poly.mul S₁₃_isPoly)).symm
      _ = liftPoly φ (FPS.char C₁₃) := by rw [hC13_char]
      _ = FPS.char (wordLift φ '' C₁₃) := liftPoly_char φ C₁₃_finite hwl_inj
  have halpha_split :
      FPS.alpha B - 1 = liftPoly φ (FPS.alpha BinLet - 1) + FPS.char (freshAlphaSet a₀ b₀) := by
    rw [alpha_eq_liftPoly_add_fresh hab, liftPoly_sub φ FPS.isPoly_alpha FPS.isPoly_one, liftPoly_one]
    abel
  have hfresh_mul :
      liftPoly φ P₁₃ * FPS.char (freshAlphaSet a₀ b₀) * liftPoly φ S₁₃ =
        FPS.char (freshMiddle a₀ b₀ (wordLift φ '' wsSupport P₁₃.coeff)
          (wordLift φ '' wsSupport S₁₃.coeff)) := by
    rw [hP_lift, hS_lift, char_mul_freshAlpha]
    refine char_freshAppendLeft_mul_char ?_
    rintro u ⟨ws, _, rfl⟩ c hc
    exact mem_binPair_of_mem_wordLift a₀ b₀ ws hc
  have hdisj : Disjoint (wordLift φ '' C₁₃)
      (freshMiddle a₀ b₀ (wordLift φ '' wsSupport P₁₃.coeff)
        (wordLift φ '' wsSupport S₁₃.coeff)) := by
    rw [Set.disjoint_left]
    rintro w ⟨ws, _, rfl⟩ ⟨u, _, x, hxa, hxb, v, _, heq⟩
    have hx_mem : x ∈ wordLift φ ws := by
      rw [heq]
      simp
    rcases mem_binPair_of_mem_wordLift a₀ b₀ ws hx_mem with rfl | rfl
    · exact hxa rfl
    · exact hxb rfl
  calc
    1 + liftPoly φ P₁₃ * (FPS.alpha B - 1) * liftPoly φ S₁₃
        = 1 + liftPoly φ P₁₃ * (liftPoly φ (FPS.alpha BinLet - 1) +
            FPS.char (freshAlphaSet a₀ b₀)) * liftPoly φ S₁₃ := by rw [halpha_split]
    _ = (1 + liftPoly φ P₁₃ * liftPoly φ (FPS.alpha BinLet - 1) * liftPoly φ S₁₃) +
          liftPoly φ P₁₃ * FPS.char (freshAlphaSet a₀ b₀) * liftPoly φ S₁₃ := by
      simp only [mul_add, add_mul, add_assoc]
    _ = FPS.char (wordLift φ '' C₁₃) +
          FPS.char (freshMiddle a₀ b₀ (wordLift φ '' wsSupport P₁₃.coeff)
            (wordLift φ '' wsSupport S₁₃.coeff)) := by rw [hC13_lift, hfresh_mul]
    _ = FPS.char (liftedWitnessSet a₀ b₀) := char_add_char_of_disjoint hdisj

private theorem liftedWitness_eq_set {B : Type*} {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    liftedWitness a₀ b₀ = liftedWitnessSet a₀ b₀ := by
  ext w
  have heq : (1 + liftPoly (binWord a₀ b₀) P₁₃ * (FPS.alpha B - 1) *
      liftPoly (binWord a₀ b₀) S₁₃).coeff w =
      (FPS.char (liftedWitnessSet a₀ b₀) : FPS B ℤ).coeff w :=
    congrArg (fun F : FPS B ℤ => F.coeff w) (liftedWitness_char_eq hab)
  change (1 + liftPoly (binWord a₀ b₀) P₁₃ * (FPS.alpha B - 1) *
    liftPoly (binWord a₀ b₀) S₁₃).coeff w = 1 ↔ w ∈ liftedWitnessSet a₀ b₀
  rw [heq, FPS.char_coeff]
  split_ifs with hw <;> simp [hw]

private theorem liftedWitness_not_mem_nil {B : Type*} {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    ([] : List B) ∉ liftedWitness a₀ b₀ := by
  rw [liftedWitness_eq_set hab]
  rintro (⟨ws, hws, hnil⟩ | ⟨u, _, x, _, _, v, _, hnil⟩)
  · exact C₁₃_isMaximalCode.isCode.ne_nil hws ((wordLift_eq_nil_iff (binWord_ne_nil a₀ b₀)).mp hnil)
  · have := congrArg List.length hnil
    simp at this

end LiftedWitnessHelpers

section PublicLargerAlphabetsTheorems

theorem liftedWitness_isPosFactorization {B : Type*} [Fintype B] {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    IsPosFactorization (liftedWitness a₀ b₀)
      (liftPoly (fun | .a => [a₀] | .b => [b₀]) P₁₃)
      (liftPoly (fun | .a => [a₀] | .b => [b₀]) S₁₃) := by
  change IsPosFactorization (liftedWitness a₀ b₀)
    (liftPoly (binWord a₀ b₀) P₁₃) (liftPoly (binWord a₀ b₀) S₁₃)
  have hchar : FPS.char (liftedWitness a₀ b₀) =
      1 + liftPoly (binWord a₀ b₀) P₁₃ * (FPS.alpha B - 1) * liftPoly (binWord a₀ b₀) S₁₃ := by
    rw [liftedWitness_eq_set hab, ← liftedWitness_char_eq hab]
  refine ⟨⟨liftPoly_isPoly _ _, liftPoly_isPoly _ _, ?_, ?_, ?_⟩,
    liftPoly_nonneg _ P₁₃_nonneg, liftPoly_nonneg _ S₁₃_nonneg⟩
  · rw [liftPoly_nil (binWord_ne_nil a₀ b₀) P₁₃_isPoly, P₁₃_nil]
  · rw [liftPoly_nil (binWord_ne_nil a₀ b₀) S₁₃_isPoly, S₁₃_nil]
  · rw [hchar, add_sub_cancel_left]

theorem liftedWitness_finite {B : Type*} [Fintype B] {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    (liftedWitness a₀ b₀).Finite :=
  (char_maximalCode_of_posFactorization (liftedWitness_not_mem_nil hab)
    (liftedWitness_isPosFactorization hab)).1

theorem liftedWitness_isMaximalCode {B : Type*} [Fintype B] {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    IsMaximalCode (liftedWitness a₀ b₀) :=
  (char_maximalCode_of_posFactorization (liftedWitness_not_mem_nil hab)
    (liftedWitness_isPosFactorization hab)).2

theorem liftedWitness_posFactorizing {B : Type*} [Fintype B] {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    PosFactorizing (liftedWitness a₀ b₀) :=
  ⟨liftPoly (binWord a₀ b₀) P₁₃, liftPoly (binWord a₀ b₀) S₁₃,
    liftedWitness_isPosFactorization hab⟩

theorem liftedWitness_mem_letter {B : Type*} [Fintype B] {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    [a₀] ∈ liftedWitness a₀ b₀ := by
  rw [liftedWitness_eq_set hab]
  exact Or.inl ⟨[.a], C₁₃_mem_a, rfl⟩

theorem liftedWitness_ncard {B : Type*} [Fintype B] {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    (liftedWitness a₀ b₀).ncard = 1 + 12 * (Fintype.card B - 1) := by
  have hfin := liftedWitness_finite hab
  have hmax := liftedWitness_isMaximalCode hab
  have hpf := liftedWitness_isPosFactorization hab
  have hsub := PosFactorizing.ncard_sub_one_eq hfin hmax hpf
  have hwl_inj := wordLift_binWord_inj hab
  have ⟨hP01, hS01⟩ := PosFactorizing.char_factors C₁₃_isMaximalCode C₁₃_isPosFactorization
  have hP_supp : wsSupport (liftPoly (binWord a₀ b₀) P₁₃).coeff =
      wordLift (binWord a₀ b₀) '' wsSupport P₁₃.coeff := by
    have hP_lift : liftPoly (binWord a₀ b₀) P₁₃ =
        FPS.char (wordLift (binWord a₀ b₀) '' wsSupport P₁₃.coeff) := by
      conv_lhs => rw [fps_eq_char_wsSupport hP01]
      exact liftPoly_char (binWord a₀ b₀) P₁₃_isPoly hwl_inj
    rw [hP_lift]
    ext w
    simp [FPS.char_coeff]
  have hS_supp : wsSupport (liftPoly (binWord a₀ b₀) S₁₃).coeff =
      wordLift (binWord a₀ b₀) '' wsSupport S₁₃.coeff := by
    have hS_lift : liftPoly (binWord a₀ b₀) S₁₃ =
        FPS.char (wordLift (binWord a₀ b₀) '' wsSupport S₁₃.coeff) := by
      conv_lhs => rw [fps_eq_char_wsSupport hS01]
      exact liftPoly_char (binWord a₀ b₀) S₁₃_isPoly hwl_inj
    rw [hS_lift]
    ext w
    simp [FPS.char_coeff]
  have hP_card : (wsSupport (liftPoly (binWord a₀ b₀) P₁₃).coeff).ncard = 3 := by
    rw [hP_supp, Set.ncard_image_of_injective _ hwl_inj, P₁₃_supp_card]
  have hS_card : (wsSupport (liftPoly (binWord a₀ b₀) S₁₃).coeff).ncard = 4 := by
    rw [hS_supp, Set.ncard_image_of_injective _ hwl_inj, S₁₃_supp_card]
  change (liftedWitness a₀ b₀).ncard - 1 =
    (wsSupport (liftPoly (binWord a₀ b₀) P₁₃).coeff).ncard * (Fintype.card B - 1) *
      (wsSupport (liftPoly (binWord a₀ b₀) S₁₃).coeff).ncard at hsub
  rw [hP_card, hS_card] at hsub
  have hpos : 1 ≤ (liftedWitness a₀ b₀).ncard :=
    (Set.ncard_pos hfin).mpr ⟨[a₀], liftedWitness_mem_letter hab⟩
  omega

theorem restrict_liftedWitness_eq {B : Type*} [Fintype B] {a₀ b₀ : B} (hab : a₀ ≠ b₀) :
    List.map (fun | .a => a₀ | .b => b₀) ⁻¹' liftedWitness a₀ b₀ = C₁₃ := by
  ext ws
  change ws.map (binMap a₀ b₀) ∈ liftedWitness a₀ b₀ ↔ ws ∈ C₁₃
  rw [liftedWitness_eq_set hab, ← wordLift_binWord]
  constructor
  · rintro (⟨ws', hws', heq⟩ | ⟨u, _, x, hxa, hxb, v, _, heq⟩)
    · rw [← wordLift_binWord_inj hab heq]
      exact hws'
    · exfalso
      have hx_mem : x ∈ wordLift (binWord a₀ b₀) ws := by
        rw [heq]
        simp
      rcases mem_binPair_of_mem_wordLift a₀ b₀ ws hx_mem with rfl | rfl
      · exact hxa rfl
      · exact hxb rfl
  · intro hws
    exact Or.inl ⟨ws, hws, rfl⟩

theorem liftedWitness_not_generatedSigned_of {B : Type*} [Fintype B] {a₀ b₀ : B}
    (hab : a₀ ≠ b₀) (hnot : ¬ GeneratedSigned C₁₃) :
    ¬ GeneratedSigned (liftedWitness a₀ b₀) := by
  intro hgen
  have hres := Generated.restrict_inj (binMap_inj hab) hgen
  change GeneratedSigned
    (List.map ((fun | .a => a₀ | .b => b₀) : BinLet → B) ⁻¹' liftedWitness a₀ b₀) at hres
  rw [restrict_liftedWitness_eq hab] at hres
  exact hnot hres

theorem thm_larger_alphabets_of (hnot : ¬ GeneratedSigned C₁₃)
    {B : Type*} [Fintype B] (hq : 2 ≤ Fintype.card B) (a₀ : B) :
    ∃ C : Set (List B),
      C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ [a₀] ∈ C ∧
        C.ncard = 1 + 12 * (Fintype.card B - 1) ∧ ¬ GeneratedPos C ∧ ¬ GeneratedSigned C := by
  obtain ⟨b₀, hba⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card B) a₀
  have hab : a₀ ≠ b₀ := hba.symm
  have hns : ¬ GeneratedSigned (liftedWitness a₀ b₀) :=
    liftedWitness_not_generatedSigned_of hab hnot
  refine ⟨liftedWitness a₀ b₀, liftedWitness_finite hab, liftedWitness_isMaximalCode hab,
    liftedWitness_posFactorizing hab, liftedWitness_mem_letter hab, liftedWitness_ncard hab,
    fun hpos => hns (Generated.pos_to_signed hpos), hns⟩

end PublicLargerAlphabetsTheorems

section UnaryAlphabet

theorem unary_letter_code_eq_singleton {A : Type*} [Fintype A] (hcard : Fintype.card A = 1)
    (a₀ : A) {C : Set (List A)} (hC : IsCode C) (ha : [a₀] ∈ C) :
    C = {[a₀]} ∧ C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ GeneratedPos C := by
  have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hrep : ∀ w : List A, w = List.replicate w.length a₀ := by
    intro w
    induction w with
    | nil => rfl
    | cons x xs ih =>
      have hx : x = a₀ := Subsingleton.elim x a₀
      subst hx
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons x) ih
  have hflat_rep : ∀ n : ℕ, (List.replicate n ([a₀] : List A)).flatten = List.replicate n a₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  have hcode_eq_singleton : ∀ {D : Set (List A)}, IsCode D → [a₀] ∈ D → D = {[a₀]} := by
    intro D hD haD
    ext w
    constructor
    · intro hw
      have hw_ne : w ≠ [] := hD.ne_nil hw
      have h1 : ∀ z ∈ [w], z ∈ D := fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact hw
      have h2 : ∀ z ∈ List.replicate w.length ([a₀] : List A), z ∈ D := fun z hz => by
        rw [(List.mem_replicate.mp hz).2]
        exact haD
      have hflat : ([w] : List (List A)).flatten =
          (List.replicate w.length ([a₀] : List A)).flatten := by
        simp [hflat_rep, ← hrep w]
      have heq := hD.unique h1 h2 hflat
      have hlen := congrArg List.length heq
      simp only [List.length_singleton, List.length_replicate] at hlen
      rw [← hlen, List.replicate_one, List.cons.injEq] at heq
      exact heq.1
    · intro hw
      rw [Set.mem_singleton_iff.mp hw]
      exact haD
  have hCeq : C = {[a₀]} := hcode_eq_singleton hC ha
  have hfin : ({[a₀]} : Set (List A)).Finite := Set.finite_singleton [a₀]
  have hcode_sing : IsCode ({[a₀]} : Set (List A)) := hCeq ▸ hC
  have hmax : IsMaximalCode ({[a₀]} : Set (List A)) := by
    refine ⟨hcode_sing, fun D hD hsub => ?_⟩
    exact hcode_eq_singleton hD (hsub (Set.mem_singleton [a₀]))
  have hpref : IsPrefixCode ({[a₀]} : Set (List A)) := by
    refine ⟨fun x hx => ?_, fun x hx y hy _ => ?_⟩
    · rw [Set.mem_singleton_iff.mp hx]
      simp
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  have hchar : (FPS.char ({[a₀]} : Set (List A)) : FPS A ℤ) = FPS.alpha A := by
    ext w
    rw [FPS.char_coeff, FPS.alpha_coeff]
    rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp
    · have hx : x = a₀ := Subsingleton.elim x a₀
      subst hx
      simp
    · simp
  have hpos : PosFactorizing ({[a₀]} : Set (List A)) := by
    refine ⟨1, 1, ⟨⟨FPS.isPoly_one, FPS.isPoly_one, one_coeff_nil, one_coeff_nil, ?_⟩, ?_, ?_⟩⟩
    · rw [hchar, one_mul, mul_one]
    · intro w; simp only [one_coeff]; split_ifs <;> decide
    · intro w; simp only [one_coeff]; split_ifs <;> decide
  have hgen : GeneratedPos ({[a₀]} : Set (List A)) :=
    Generated.basePrefix hfin hmax hpref
  exact ⟨hCeq, hCeq ▸ hfin, hCeq ▸ hmax, hCeq ▸ hpos, hCeq ▸ hgen⟩

end UnaryAlphabet

end DeFeliceLetterCode
