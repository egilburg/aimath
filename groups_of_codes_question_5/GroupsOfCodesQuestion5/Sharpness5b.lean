module

public import GroupsOfCodesQuestion5.AutomatonBasics
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Question 5b Sharpness: Empty Code, Small Codes, and Explicit Family `X_d`

Formalizes Section 2 (empty-code failure `0 > -1` and `n = 1, 2` binary sharpness) and
Section 4 (the explicit `(d + 1)`-word binary code `X_d` for every `d ≥ 2`, neither prefix
nor suffix, attaining `|Fix(e)| = d` on its flower automaton with the exact idempotent
`e = φ(u^d)` and non-cyclic preimage `φ⁻¹(H_e)`).
-/

namespace GroupsOfCodesQuestion5

/-! ### Non-cyclic preimage helper -/

theorem isNonCyclicPreimage_of_not_comm {α Q : Type*} {A : LetterAutomaton α Q}
    {e : Q → Q → Prop} {w₁ w₂ : List α}
    (h₁ : InHClass A e (pathRel A w₁)) (h₂ : InHClass A e (pathRel A w₂))
    (hnc : w₁ ++ w₂ ≠ w₂ ++ w₁) : IsNonCyclicPreimage A e := by
  rintro ⟨t, ht⟩
  rcases ht w₁ h₁ with ⟨k₁, rfl⟩
  rcases ht w₂ h₂ with ⟨k₂, rfl⟩
  exact hnc (wordPow_comm_self t k₁ k₂)

/-! ### Empty code (`n = 0`) and small codes (`n = 1, 2`) -/

theorem empty_code_isCode {α : Type*} : IsCode (∅ : Set (List α)) := by
  refine ⟨by simp, ?_⟩
  intro l₁ l₂ hl₁ hl₂ _
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => exact (hl₂ y (by simp)).elim
  | cons x _ => exact (hl₁ x (by simp)).elim

theorem empty_code_sharpness :
    ∃ e : FlowerState (∅ : Set (List (Fin 2))) → FlowerState (∅ : Set (List (Fin 2))) → Prop,
      IsTrimUnambiguousFor (flowerAutomaton (∅ : Set (List (Fin 2)))) (∅ : Set (List (Fin 2))) ∧
      IsIdempotent (flowerAutomaton (∅ : Set (List (Fin 2)))) e ∧
      IsNonCyclicPreimage (flowerAutomaton (∅ : Set (List (Fin 2)))) e ∧
      (fixSet e).ncard = 0 ∧
      ((fixSet e).ncard : ℤ) > (0 : ℤ) - 1 := by
  let A := flowerAutomaton (∅ : Set (List (Fin 2)))
  have hno_edge : ∀ p a q, ¬ A.edge p a q := by
    intro p a q h
    cases p with
    | none =>
      cases q with
      | none => rcases h with ⟨⟨_, hx⟩, _⟩; exact hx
      | some y => exact y.1.2
    | some y => exact y.1.2
  have hrel_cons : ∀ a w, pathRel A (a :: w) = fun _ _ => False := by
    intro a w
    funext p q
    exact propext ⟨fun ⟨ps, r, ps', _, hedge, _⟩ => hno_edge p a r hedge, False.elim⟩
  let e : FlowerState (∅ : Set (List (Fin 2))) → FlowerState (∅ : Set (List (Fin 2))) → Prop :=
    fun _ _ => False
  have hid : relComp e e = e := by
    funext p q
    exact propext ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
  have he_inM : InTransitionMonoid A e := ⟨[0], hrel_cons 0 []⟩
  have he_idem : IsIdempotent A e := ⟨he_inM, hid⟩
  have he_inH : InHClass A e e := ⟨he_inM, hid, hid, e, he_inM, hid, hid, hid, hid⟩
  have h0_inH : InHClass A e (pathRel A [0]) := by rwa [hrel_cons 0 []]
  have h1_inH : InHClass A e (pathRel A [1]) := by rwa [hrel_cons 1 []]
  have hnc : IsNonCyclicPreimage A e :=
    isNonCyclicPreimage_of_not_comm h0_inH h1_inH (by decide)
  have hfix : fixSet e = ∅ := by ext x; simp [fixSet, e]
  refine ⟨e, flowerAutomaton_isTrimUnambiguousFor empty_code_isCode, he_idem, hnc, ?_, ?_⟩
  · simp [hfix]
  · simp [hfix]

theorem one_word_sharpness :
    ∃ X : Finset (List (Fin 2)),
      IsCode (X : Set (List (Fin 2))) ∧
      X.card = 1 ∧
      IsTrimUnambiguousFor (flowerAutomaton (X : Set (List (Fin 2)))) (X : Set (List (Fin 2))) ∧
      ∃ e, IsIdempotent (flowerAutomaton (X : Set (List (Fin 2)))) e ∧
        IsNonCyclicPreimage (flowerAutomaton (X : Set (List (Fin 2)))) e ∧
        ((fixSet e).ncard : ℤ) = 0 := by
  let X : Finset (List (Fin 2)) := {[0]}
  have hp : IsPrefixCode (X : Set (List (Fin 2))) := by
    refine ⟨?_, ?_⟩
    · intro w hw; simp [X] at hw; simp [hw]
    · intro u hu v hv _; simp [X] at hu hv; rw [hu, hv]
  have hcode : IsCode (X : Set (List (Fin 2))) := hp.isCode
  let A := flowerAutomaton (X : Set (List (Fin 2)))
  have hno_one : ∀ p q, ¬ A.edge p 1 q := by
    intro p q h
    cases p with
    | none =>
      cases q with
      | none =>
        rcases h with ⟨⟨w, hw⟩, hEq⟩
        simp [X] at hw
        change w = [1] at hEq
        rw [hw] at hEq
        exact (by decide : [0] ≠ ([1] : List (Fin 2))) hEq
      | some y =>
        rcases y with ⟨⟨w, hw⟩, k⟩
        simp [X] at hw
        have hk := k.2
        simp [hw] at hk
    | some y =>
      rcases y with ⟨⟨w, hw⟩, k⟩
      simp [X] at hw
      have hk := k.2
      simp [hw] at hk
  have hrel_one : ∀ w, pathRel A (1 :: w) = fun _ _ => False := by
    intro w
    funext p q
    exact propext ⟨fun ⟨ps, r, ps', _, hedge, _⟩ => hno_one p r hedge, False.elim⟩
  let e : FlowerState (X : Set (List (Fin 2))) → FlowerState (X : Set (List (Fin 2))) → Prop :=
    fun _ _ => False
  have hid : relComp e e = e := by
    funext p q
    exact propext ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
  have he_inM : InTransitionMonoid A e := ⟨[1], hrel_one []⟩
  have he_inH : InHClass A e e := ⟨he_inM, hid, hid, e, he_inM, hid, hid, hid, hid⟩
  have h1_inH : InHClass A e (pathRel A [1]) := by rwa [hrel_one []]
  have h10_inH : InHClass A e (pathRel A [1, 0]) := by rwa [hrel_one [0]]
  have hnc : IsNonCyclicPreimage A e :=
    isNonCyclicPreimage_of_not_comm h1_inH h10_inH (by decide)
  have hfix : fixSet e = ∅ := by ext x; simp [fixSet, e]
  refine ⟨X, hcode, by decide, flowerAutomaton_isTrimUnambiguousFor hcode, e,
    ⟨he_inM, hid⟩, hnc, by simp [hfix]⟩

theorem two_word_sharpness :
    ∃ X : Finset (List (Fin 2)),
      IsCode (X : Set (List (Fin 2))) ∧
      X.card = 2 ∧
      IsTrimUnambiguousFor (flowerAutomaton (X : Set (List (Fin 2)))) (X : Set (List (Fin 2))) ∧
      ∃ e, IsIdempotent (flowerAutomaton (X : Set (List (Fin 2)))) e ∧
        IsNonCyclicPreimage (flowerAutomaton (X : Set (List (Fin 2)))) e ∧
        ((fixSet e).ncard : ℤ) = 1 := by
  let X : Finset (List (Fin 2)) := {[0], [1]}
  have hp : IsPrefixCode (X : Set (List (Fin 2))) := by
    refine ⟨?_, ?_⟩
    · intro w hw; simp [X] at hw; rcases hw with rfl | rfl <;> simp
    · intro u hu v hv hpre
      simp [X] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · rcases hpre with ⟨t, ht⟩; simp at ht
      · rcases hpre with ⟨t, ht⟩; simp at ht
      · rfl
  have hcode : IsCode (X : Set (List (Fin 2))) := hp.isCode
  let A := flowerAutomaton (X : Set (List (Fin 2)))
  have honly_none : ∀ q : FlowerState (X : Set (List (Fin 2))), q = none := by
    intro q
    cases q with
    | none => rfl
    | some y =>
      rcases y with ⟨⟨w, hw⟩, k⟩
      simp [X] at hw
      rcases hw with rfl | rfl <;> exact (Nat.not_lt_zero _ k.2).elim
  have hedge_all : ∀ a : Fin 2, A.edge none a none := by
    rintro ⟨a, ha⟩
    match a with
    | 0 => exact ⟨⟨[0], by simp [X]⟩, rfl⟩
    | 1 => exact ⟨⟨[1], by simp [X]⟩, rfl⟩
  have hpath_all : ∀ w : List (Fin 2), pathRel A w = Eq := by
    intro w
    funext p q
    rw [honly_none p, honly_none q]
    simp only [eq_iff_iff, iff_true]
    induction w with
    | nil => exact HasPath.nil A none
    | cons a w ih =>
      rcases ih with ⟨ps, hps⟩
      exact ⟨none :: ps, none, ps, rfl, hedge_all a, hps⟩
  let e : FlowerState (X : Set (List (Fin 2))) → FlowerState (X : Set (List (Fin 2))) → Prop := Eq
  have hid : relComp e e = e := relComp_eq_left e
  have he_inM : InTransitionMonoid A e := ⟨[], pathRel_nil A⟩
  have he_inH : InHClass A e e := ⟨he_inM, hid, hid, e, he_inM, hid, hid, hid, hid⟩
  have h0_inH : InHClass A e (pathRel A [0]) := by rwa [hpath_all [0]]
  have h1_inH : InHClass A e (pathRel A [1]) := by rwa [hpath_all [1]]
  have hnc : IsNonCyclicPreimage A e :=
    isNonCyclicPreimage_of_not_comm h0_inH h1_inH (by decide)
  have hfix : fixSet e = {none} := by
    ext q
    simp [fixSet, e, honly_none q]
  refine ⟨X, hcode, by decide, flowerAutomaton_isTrimUnambiguousFor hcode, e,
    ⟨he_inM, hid⟩, hnc, by simp [hfix]⟩

/-! ### Explicit binary sharpness family `sharpCode d` (`d ≥ 2`) -/

/-- The long codeword `a b^d a` in `sharpCode d`. -/
def sharpLong (d : ℕ) : List (Fin 2) :=
  [0] ++ List.replicate d 1 ++ [0]

/-- The middle codeword `b^i a b^(d - i)` in `sharpCode d` for `1 ≤ i < d`. -/
def sharpMid (d i : ℕ) : List (Fin 2) :=
  List.replicate i 1 ++ [0] ++ List.replicate (d - i) 1

theorem mem_sharpCode_iff (d : ℕ) (w : List (Fin 2)) :
    w ∈ sharpCode d ↔
      w = [0] ∨ w = sharpLong d ∨ ∃ i, 1 ≤ i ∧ i < d ∧ w = sharpMid d i := by
  simp only [sharpCode, sharpLong, sharpMid, Finset.mem_insert, Finset.mem_image,
    Finset.mem_erase, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | ⟨i, ⟨hi0, hid⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨i, by omega, hid, rfl⟩)
  · rintro (rfl | rfl | ⟨i, hi1, hid, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨i, ⟨by omega, hid⟩, rfl⟩)

theorem sharpLong_length (d : ℕ) : (sharpLong d).length = d + 2 := by
  simp [sharpLong]

theorem sharpMid_length {d i : ℕ} (hi : i < d) : (sharpMid d i).length = d + 1 := by
  simp [sharpMid]; omega

theorem sharpMid_getElem_lt {d i k : ℕ} (hk : k < i) :
    (sharpMid d i)[k]? = some 1 := by
  simp only [sharpMid, List.append_assoc]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [hk]

theorem sharpMid_getElem_eq (d i : ℕ) :
    (sharpMid d i)[i]? = some 0 := by
  simp only [sharpMid, List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem sharpMid_getElem_gt {d i k : ℕ} (hk1 : i < k) (hk2 : k < d + 1) :
    (sharpMid d i)[k]? = some 1 := by
  simp only [sharpMid, List.append_assoc, List.singleton_append]
  rw [List.getElem?_append_right (by simp; omega)]
  have hsub : k - i = (k - i - 1) + 1 := by omega
  rw [List.length_replicate, hsub]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_replicate]
  have : k - i - 1 < d - i := by omega
  simp [this]

theorem sharpLong_getElem_zero (d : ℕ) : (sharpLong d)[0]? = some 0 := by
  simp [sharpLong]

theorem sharpLong_getElem_mid {d k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d) :
    (sharpLong d)[k]? = some 1 := by
  simp only [sharpLong, List.cons_append, List.nil_append]
  have hsub : k = (k - 1) + 1 := by omega
  rw [hsub]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_replicate]
  have : k - 1 < d := by omega
  simp [this]

theorem sharpLong_getElem_last (d : ℕ) : (sharpLong d)[d + 1]? = some 0 := by
  simp only [sharpLong, List.cons_append, List.nil_append]
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

theorem sharpMid_inj {d i j : ℕ} (_hi : i < d) (_hj : j < d) (h : sharpMid d i = sharpMid d j) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := sharpMid_getElem_eq d i
    have h2 := sharpMid_getElem_lt (d := d) hlt
    rw [h] at h1
    rw [h1] at h2
    exact (by decide : (some (0 : Fin 2)) ≠ some 1) h2
  · have h1 := sharpMid_getElem_eq d j
    have h2 := sharpMid_getElem_lt (d := d) hgt
    rw [← h] at h1
    rw [h1] at h2
    exact (by decide : (some (0 : Fin 2)) ≠ some 1) h2

theorem sharpCode_card {d : ℕ} (hd : 2 ≤ d) : (sharpCode d).card = d + 1 := by
  let S := ((Finset.range d).erase 0).image (sharpMid d)
  have hS_card : S.card = d - 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    · intro i hi j hj h
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hi hj
      exact sharpMid_inj hi.2 hj.2 h
  have hnot1 : sharpLong d ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
    simp only [Finset.mem_erase, Finset.mem_range] at hi
    have hlen := congrArg List.length heq
    rw [sharpMid_length hi.2, sharpLong_length] at hlen
    omega
  have hnot0 : [0] ∉ insert (sharpLong d) S := by
    simp only [Finset.mem_insert, not_or]
    constructor
    · intro h
      have hlen := congrArg List.length h
      rw [sharpLong_length] at hlen
      simp at hlen
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      have hlen := congrArg List.length heq
      rw [sharpMid_length hi.2] at hlen
      simp at hlen
      omega
  change (insert [0] (insert (sharpLong d) S)).card = d + 1
  rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1, hS_card]
  omega

theorem sharpCode_not_prefix {d : ℕ} (_hd : 2 ≤ d) :
    ¬ IsPrefixCode (sharpCode d : Set (List (Fin 2))) := by
  intro hp
  have h0 : [0] ∈ (sharpCode d : Set (List (Fin 2))) :=
    Finset.mem_coe.mpr ((mem_sharpCode_iff d [0]).mpr (Or.inl rfl))
  have hL : sharpLong d ∈ (sharpCode d : Set (List (Fin 2))) :=
    Finset.mem_coe.mpr ((mem_sharpCode_iff d (sharpLong d)).mpr (Or.inr (Or.inl rfl)))
  have hpre : [0] <+: sharpLong d := ⟨List.replicate d 1 ++ [0], by simp [sharpLong]⟩
  have heq := hp.2 [0] h0 (sharpLong d) hL hpre
  have hlen := congrArg List.length heq
  rw [sharpLong_length] at hlen
  simp at hlen

theorem sharpCode_not_suffix {d : ℕ} (_hd : 2 ≤ d) :
    ¬ IsSuffixCode (sharpCode d : Set (List (Fin 2))) := by
  intro hs
  have h0 : [0] ∈ (sharpCode d : Set (List (Fin 2))) :=
    Finset.mem_coe.mpr ((mem_sharpCode_iff d [0]).mpr (Or.inl rfl))
  have hL : sharpLong d ∈ (sharpCode d : Set (List (Fin 2))) :=
    Finset.mem_coe.mpr ((mem_sharpCode_iff d (sharpLong d)).mpr (Or.inr (Or.inl rfl)))
  have hsuf : [0] <:+ sharpLong d := ⟨[0] ++ List.replicate d 1, rfl⟩
  have heq := hs.2 [0] h0 (sharpLong d) hL hsuf
  have hlen := congrArg List.length heq
  rw [sharpLong_length] at hlen
  simp at hlen

theorem sharpCode_isCode {d : ℕ} (hd : 2 ≤ d) :
    IsCode (sharpCode d : Set (List (Fin 2))) := by
  have hne : ∀ w ∈ (sharpCode d : Set (List (Fin 2))), w ≠ [] := by
    intro w hw
    rcases (mem_sharpCode_iff d w).mp (Finset.mem_coe.mp hw) with rfl | rfl | ⟨i, _, hi, rfl⟩
    · simp
    · intro h; have := congrArg List.length h; rw [sharpLong_length] at this; simp at this
    · intro h; have := congrArg List.length h; rw [sharpMid_length hi] at this; simp at this
  refine ⟨hne, ?_⟩
  -- Key helper: no product of words in sharpCode d can start with d ones!
  have hno_d_ones : ∀ (l : List (List (Fin 2))) (t : List (Fin 2)),
      (∀ w ∈ l, w ∈ (sharpCode d : Set (List (Fin 2)))) →
      l.flatten ≠ List.replicate d 1 ++ t := by
    intro l t hl hflat
    cases l with
    | nil =>
      have := congrArg List.length hflat
      simp at this
      omega
    | cons z zs =>
      have hz := (mem_sharpCode_iff d z).mp (Finset.mem_coe.mp (hl z (by simp)))
      have h0_eq : (z ++ zs.flatten)[0]? = (List.replicate d 1 ++ t)[0]? := by
        simpa using congrArg (fun s => s[0]?) hflat
      have hr0 : (List.replicate d 1 ++ t)[0]? = some 1 := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        have : 0 < d := by omega
        simp [this]
      rcases hz with rfl | rfl | ⟨i, hi1, hid, rfl⟩
      · simp [hr0] at h0_eq
      · simp [sharpLong, hr0] at h0_eq
      · have hi_eq : (sharpMid d i ++ zs.flatten)[i]? = (List.replicate d 1 ++ t)[i]? := by
          simpa using congrArg (fun s => s[i]?) hflat
        rw [List.getElem?_append_left (by rw [sharpMid_length hid]; omega),
            sharpMid_getElem_eq,
            List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate] at hi_eq
        simp [hid] at hi_eq
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ hl₂ hflat
    cases l₂ with
    | nil => rfl
    | cons y _ =>
      have hlen := congrArg List.length hflat
      simp at hlen
      exact (hne y (hl₂ y (by simp)) (List.eq_nil_of_length_eq_zero (by omega))).elim
  | cons x xs ih =>
    intro l₂ hl₁ hl₂ hflat
    cases l₂ with
    | nil =>
      have hlen := congrArg List.length hflat
      simp at hlen
      exact (hne x (hl₁ x (by simp)) hlen.1).elim
    | cons y ys =>
      simp only [List.flatten_cons] at hflat
      have hx := (mem_sharpCode_iff d x).mp (Finset.mem_coe.mp (hl₁ x (by simp)))
      have hy := (mem_sharpCode_iff d y).mp (Finset.mem_coe.mp (hl₂ y (by simp)))
      have hxy : x = y := by
        rcases hx with rfl | rfl | ⟨i, hi1, hid, rfl⟩
        · rcases hy with rfl | rfl | ⟨j, hj1, hjd, rfl⟩
          · rfl
          · exfalso
            simp only [sharpLong, List.cons_append, List.cons.injEq, true_and] at hflat
            exact hno_d_ones xs ([0] ++ ys.flatten) (fun w hw => hl₁ w (by simp [hw]))
              (by simpa [List.append_assoc] using hflat)
          · exfalso
            have h0 := congrArg (fun s => s[0]?) hflat
            simp only [List.singleton_append, List.getElem?_cons_zero] at h0
            rw [List.getElem?_append_left (by rw [sharpMid_length hjd]; omega),
                sharpMid_getElem_lt (by omega)] at h0
            exact (by decide : some (0 : Fin 2) ≠ some 1) h0
        · rcases hy with rfl | rfl | ⟨j, hj1, hjd, rfl⟩
          · exfalso
            simp only [sharpLong, List.cons_append, List.cons.injEq, true_and] at hflat
            exact hno_d_ones ys ([0] ++ xs.flatten) (fun w hw => hl₂ w (by simp [hw]))
              (by simpa [List.append_assoc] using hflat.symm)
          · rfl
          · exfalso
            have h0 := congrArg (fun s => s[0]?) hflat
            simp only [sharpLong, List.cons_append,
              List.getElem?_cons_zero] at h0
            rw [List.getElem?_append_left (by rw [sharpMid_length hjd]; omega),
                sharpMid_getElem_lt (by omega)] at h0
            exact (by decide : some (0 : Fin 2) ≠ some 1) h0
        · rcases hy with rfl | rfl | ⟨j, hj1, hjd, rfl⟩
          · exfalso
            have h0 := congrArg (fun s => s[0]?) hflat
            rw [List.getElem?_append_left (by rw [sharpMid_length hid]; omega),
                sharpMid_getElem_lt (by omega)] at h0
            simp at h0
          · exfalso
            have h0 := congrArg (fun s => s[0]?) hflat
            rw [List.getElem?_append_left (by rw [sharpMid_length hid]; omega),
                sharpMid_getElem_lt (by omega)] at h0
            simp [sharpLong] at h0
          · congr 1
            by_contra hne_ij
            rcases lt_or_gt_of_ne hne_ij with hlt | hgt
            · have hi := congrArg (fun s => s[i]?) hflat
              rw [List.getElem?_append_left (by rw [sharpMid_length hid]; omega),
                  sharpMid_getElem_eq,
                  List.getElem?_append_left (by rw [sharpMid_length hjd]; omega),
                  sharpMid_getElem_lt hlt] at hi
              exact (by decide : some (0 : Fin 2) ≠ some 1) hi
            · have hj := congrArg (fun s => s[j]?) hflat
              rw [List.getElem?_append_left (by rw [sharpMid_length hid]; omega),
                  sharpMid_getElem_lt hgt,
                  List.getElem?_append_left (by rw [sharpMid_length hjd]; omega),
                  sharpMid_getElem_eq] at hj
              exact (by decide : some (1 : Fin 2) ≠ some 0) hj
      subst hxy
      congr 1
      exact ih ys (fun w hw => hl₁ w (by simp [hw])) (fun w hw => hl₂ w (by simp [hw]))
        (List.append_cancel_left hflat)

/-! ### Exact flower idempotent `e = φ(u^d)` for `sharpCode d` -/

/-- The word `u = a b^{d-1}`. -/
def sharpU (d : ℕ) : List (Fin 2) :=
  0 :: List.replicate (d - 1) 1

/-- The word `v = a b^d u`. -/
def sharpV (d : ℕ) : List (Fin 2) :=
  0 :: List.replicate d 1 ++ sharpU d

/-- Helper: reading `replicate m 1` along `sharpMid d j` from index `k` (with `k + m < j`)
to index `k + m` (or starting from `none` if `k = 0`). -/
theorem flower_replicate_ones_from_none {d : ℕ} (hd : 2 ≤ d) :
    ∀ (m : ℕ) (hm1 : 1 ≤ m) (r : FlowerState (sharpCode d : Set (List (Fin 2)))),
      HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) none (List.replicate m 1) r ↔
      ∃ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j < d) (hmj : m ≤ j),
        r = some ⟨⟨sharpMid d j,
          Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨j, hj1, hjd, rfl⟩)))⟩,
          ⟨m - 1, by rw [sharpMid_length hjd]; omega⟩⟩ := by
  intro m hm1
  induction m with
  | zero => omega
  | succ m ih =>
    intro r
    cases m with
    | zero =>
      -- m + 1 = 1: single step reading 1 from none
      constructor
      · rintro ⟨ps, q, ps', _, hedge, hrest⟩
        rcases hrest with ⟨rfl, _⟩
        cases q with
        | none =>
          rcases hedge with ⟨⟨w, hw⟩, hEq⟩
          rcases (mem_sharpCode_iff d w).mp (Finset.mem_coe.mp hw) with rfl | rfl | ⟨j, hj1, hjd, rfl⟩
          · exact ((by decide : [0] ≠ ([1] : List (Fin 2))) hEq).elim
          · have := congrArg List.length hEq; rw [sharpLong_length] at this; simp at this
          · have := congrArg List.length hEq; rw [sharpMid_length hjd] at this; simp at this; omega
        | some y =>
          rcases y with ⟨⟨w, hw⟩, k⟩
          rcases hedge with ⟨hk0, hget0⟩
          rcases (mem_sharpCode_iff d w).mp (Finset.mem_coe.mp hw) with rfl | rfl | ⟨j, hj1, hjd, rfl⟩
          · simp at hget0
          · simp [sharpLong] at hget0
          · refine ⟨j, hj1, hjd, hj1, ?_⟩
            congr 1
            refine Sigma.ext rfl (heq_of_eq (Fin.ext hk0))
      · rintro ⟨j, hj1, hjd, _, rfl⟩
        refine ⟨[_], _, [], rfl, ?_, ⟨rfl, rfl⟩⟩
        exact ⟨rfl, sharpMid_getElem_lt (by omega)⟩
    | succ m' =>
      have hrep : List.replicate (m' + 2) (1 : Fin 2) = List.replicate (m' + 1) 1 ++ [1] := by
        rw [List.replicate_succ']
      rw [hrep]
      constructor
      · intro hp
        rcases hp.split with ⟨mid, h1, h2⟩
        rcases (ih (by omega) mid).mp h1 with ⟨j, hj1, hjd, hmj, rfl⟩
        rcases h2 with ⟨ps, q, ps', _, hedge, hrest⟩
        rcases hrest with ⟨rfl, _⟩
        cases q with
        | none =>
          rcases hedge with ⟨hlast, _⟩
          have hlen := sharpMid_length hjd
          dsimp at hlast
          omega
        | some y =>
          rcases y with ⟨x', k'⟩
          rcases hedge with ⟨hx', hk', hget⟩
          subst hx'
          have hne_j : m' + 1 ≠ j := by
            intro heq
            dsimp at hget
            rw [heq, sharpMid_getElem_eq] at hget
            exact (by decide : some (0 : Fin 2) ≠ some 1) hget
          have hm2j : m' + 2 ≤ j := by omega
          refine ⟨j, hj1, hjd, hm2j, ?_⟩
          congr 1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hk'))
      · rintro ⟨j, hj1, hjd, hm2j, rfl⟩
        have h1 : HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) none
            (List.replicate (m' + 1) 1)
            (some ⟨⟨sharpMid d j,
              Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨j, hj1, hjd, rfl⟩)))⟩,
              ⟨m', by rw [sharpMid_length hjd]; omega⟩⟩) :=
          (ih (by omega) _).mpr ⟨j, hj1, hjd, by omega, rfl⟩
        apply h1.append
        refine ⟨[_], _, [], rfl, ?_, ⟨rfl, rfl⟩⟩
        exact ⟨rfl, rfl, by dsimp; exact sharpMid_getElem_lt (by omega)⟩

/-- Helper: reading `replicate m 1` along `sharpMid d i` from index `k` (`i ≤ k`, after the `0`)
reaches `none` in `d - k` steps. -/
theorem flower_mid_suffix_ones {d i : ℕ} (hi1 : 1 ≤ i) (hid : i < d) :
    ∀ (k : ℕ) (_hki : i ≤ k) (hkd : k < d) (r : FlowerState (sharpCode d : Set (List (Fin 2)))),
      HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
        (some ⟨⟨sharpMid d i,
          Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨i, hi1, hid, rfl⟩)))⟩,
          ⟨k, by rw [sharpMid_length hid]; omega⟩⟩)
        (List.replicate (d - k) 1) r ↔ r = none := by
  intro k
  induction hn : (d - k) generalizing k with
  | zero => intro _ hkd; omega
  | succ m ih =>
    intro hki hkd r
    cases m with
    | zero =>
      -- d - k = 1, so k + 2 = d + 1 = length
      have hkd1 : k + 1 = d := by omega
      constructor
      · rintro ⟨ps, q, ps', _, hedge, hrest⟩
        rcases hrest with ⟨rfl, _⟩
        cases q with
        | none => rfl
        | some y =>
          rcases y with ⟨x', k'⟩
          rcases hedge with ⟨hx', hk', _⟩
          subst hx'
          have hk'lt : k'.1 < (sharpMid d i).length - 1 := k'.2
          have hlen := sharpMid_length hid
          dsimp at hk'
          omega
      · rintro rfl
        refine ⟨[none], none, [], rfl, ?_, ⟨rfl, rfl⟩⟩
        have hlen := sharpMid_length hid
        exact ⟨by dsimp; omega, by dsimp; exact sharpMid_getElem_gt (by omega) (by omega)⟩
    | succ m' =>
      rw [List.replicate_succ]
      constructor
      · rintro ⟨ps, q, ps', _, hedge, hrest⟩
        cases q with
        | none =>
          rcases hedge with ⟨hlast, _⟩
          have hlen := sharpMid_length hid
          dsimp at hlast
          omega
        | some y =>
          rcases y with ⟨x', k'⟩
          rcases hedge with ⟨rfl, hk', _⟩
          have hk'eq : k' = ⟨k + 1, by rw [sharpMid_length hid]; omega⟩ := Fin.ext hk'
          rw [hk'eq] at hrest
          exact (ih (k + 1) (by omega) (by omega) (by omega) r).mp ⟨ps', hrest⟩
      · rintro rfl
        let nxt : FlowerState (sharpCode d : Set (List (Fin 2))) :=
          some ⟨⟨sharpMid d i,
            Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨i, hi1, hid, rfl⟩)))⟩,
            ⟨k + 1, by rw [sharpMid_length hid]; omega⟩⟩
        have htail : HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
            nxt (List.replicate (m' + 1) 1) none :=
          (ih (k + 1) (by omega) (by omega) (by omega) none).mpr rfl
        rcases htail with ⟨ps', hps'⟩
        refine ⟨nxt :: ps', nxt, ps', rfl, ?_, hps'⟩
        exact ⟨rfl, rfl, by dsimp; exact sharpMid_getElem_gt (by omega) (by omega)⟩

/-- Helper: reading `replicate m 1` along `sharpLong d` from index `k` (`k + m ≤ d`)
stays inside `sharpLong d` and lands at index `k + m`. -/
theorem flower_long_ones {d : ℕ} (hd : 2 ≤ d) :
    ∀ (m k : ℕ) (hkm : k + m ≤ d) (r : FlowerState (sharpCode d : Set (List (Fin 2)))),
      HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
        (some ⟨⟨sharpLong d,
          Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inl rfl)))⟩,
          ⟨k, by rw [sharpLong_length]; omega⟩⟩)
        (List.replicate m 1) r ↔
      r = some ⟨⟨sharpLong d,
          Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inl rfl)))⟩,
          ⟨k + m, by rw [sharpLong_length]; omega⟩⟩ := by
  intro m
  induction m with
  | zero =>
    intro k _ r
    simp [HasPath.nil_iff]
    exact eq_comm
  | succ m ih =>
    intro k hkm r
    rw [List.replicate_succ]
    constructor
    · rintro ⟨ps, q, ps', _, hedge, hrest⟩
      cases q with
      | none =>
        rcases hedge with ⟨hlast, _⟩
        have hlen := sharpLong_length d
        dsimp at hlast
        omega
      | some y =>
        rcases y with ⟨x', k'⟩
        rcases hedge with ⟨rfl, hk', _⟩
        have hk'eq : k' = ⟨k + 1, by rw [sharpLong_length]; omega⟩ := Fin.ext hk'
        rw [hk'eq] at hrest
        have hr := (ih (k + 1) (by omega) r).mp ⟨ps', hrest⟩
        rw [hr]
        congr 1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    · rintro rfl
      let nxt : FlowerState (sharpCode d : Set (List (Fin 2))) :=
        some ⟨⟨sharpLong d,
          Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inl rfl)))⟩,
          ⟨k + 1, by rw [sharpLong_length]; omega⟩⟩
      have htail : HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
          nxt
          (List.replicate m 1)
          (some ⟨⟨sharpLong d,
            Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inl rfl)))⟩,
            ⟨k + 1 + m, by rw [sharpLong_length]; omega⟩⟩) :=
        (ih (k + 1) (by omega) _).mpr rfl
      have hEq : (some ⟨⟨sharpLong d,
            Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inl rfl)))⟩,
            ⟨k + 1 + m, by rw [sharpLong_length]; omega⟩⟩ :
            FlowerState (sharpCode d : Set (List (Fin 2)))) =
          some ⟨⟨sharpLong d,
            Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inl rfl)))⟩,
            ⟨k + (m + 1), by rw [sharpLong_length]; omega⟩⟩ := by
        congr 1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
      rw [hEq] at htail
      rcases htail with ⟨ps', hps'⟩
      refine ⟨nxt :: ps', nxt, ps', rfl, ?_, hps'⟩
      exact ⟨rfl, rfl, by dsimp; exact sharpLong_getElem_mid (by omega) (by omega)⟩

/-- The `d` marked states `q_0, ..., q_{d-1}` on the flower automaton of `sharpCode d`. -/
def sharpMarked (d : ℕ) (i : Fin d) : FlowerState (sharpCode d : Set (List (Fin 2))) :=
  if h : i.1 = 0 then none
  else some ⟨⟨sharpMid d i.1,
    Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨i.1, by omega, i.2, rfl⟩)))⟩,
    ⟨i.1 - 1, by rw [sharpMid_length i.2]; omega⟩⟩

/-- The extra state `q_⋆` just before the final `a` on the long petal `a b^d a`. -/
def sharpStar (d : ℕ) : FlowerState (sharpCode d : Set (List (Fin 2))) :=
  some ⟨⟨sharpLong d,
    Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inl rfl)))⟩,
    ⟨d, by rw [sharpLong_length]; omega⟩⟩

theorem sharpMarked_inj (d : ℕ) : Function.Injective (sharpMarked d) := by
  intro i j h
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · exact Fin.ext (by omega)
  · simp [sharpMarked, hi, hj] at h
  · simp [sharpMarked, hi, hj] at h
  · simp only [sharpMarked, hi, hj, ↓reduceDIte, Option.some.injEq] at h
    have h1 : sharpMid d i.1 = sharpMid d j.1 := by
      have := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.1.1) h
      simpa using this
    exact Fin.ext (sharpMid_inj i.2 j.2 h1)

/-- Only the `d` marked states and `q_⋆` admit an outgoing `0`-edge. -/
theorem sharpCode_can_read_zero {d : ℕ} (hd : 2 ≤ d)
    (p q : FlowerState (sharpCode d : Set (List (Fin 2))))
    (h : flowerEdge (sharpCode d : Set (List (Fin 2))) p 0 q) :
    (∃ i : Fin d, p = sharpMarked d i) ∨ p = sharpStar d := by
  cases p with
  | none =>
    left
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [sharpMarked]
  | some y =>
    rcases y with ⟨⟨w, hw⟩, k⟩
    have hget : w[k.1 + 1]? = some 0 := by
      cases q with
      | none => exact h.2
      | some _ => exact h.2.2
    rcases (mem_sharpCode_iff d w).mp (Finset.mem_coe.mp hw) with rfl | rfl | ⟨i, hi1, hid, rfl⟩
    · have := k.2; simp at this
    · right
      have hk_eq : k.1 = d := by
        by_contra hne
        have hklt : k.1 < d := by
          have hk2 : k.1 < (sharpLong d).length - 1 := k.2
          have hlen := sharpLong_length d
          omega
        have h1 := sharpLong_getElem_mid (d := d) (k := k.1 + 1) (by omega) (by omega)
        rw [h1] at hget
        exact (by decide : some (1 : Fin 2) ≠ some 0) hget
      simp only [sharpStar]
      congr 1
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))
    · left
      have hk_eq : k.1 + 1 = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := sharpMid_getElem_lt (d := d) hlt
          rw [h1] at hget
          exact (by decide : some (1 : Fin 2) ≠ some 0) hget
        · have h1 := sharpMid_getElem_gt (d := d) hgt (by
            have hk2 : k.1 < (sharpMid d i).length - 1 := k.2
            have hlen := sharpMid_length hid
            omega)
          rw [h1] at hget
          exact (by decide : some (1 : Fin 2) ≠ some 0) hget
      refine ⟨⟨i, hid⟩, ?_⟩
      have hi0 : i ≠ 0 := by omega
      simp only [sharpMarked, hi0, ↓reduceDIte]
      congr 1
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))

/-- Step backwards modulo `d`: `predMod i = i - 1 mod d`. -/
def predMod {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : Fin d :=
  if h : i.1 = 0 then ⟨d - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩

theorem sharpU_step_marked {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
      (sharpMarked d i) (sharpU d) (sharpMarked d (predMod hd i)) ∧
    ∀ r, HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
      (sharpMarked d i) (sharpU d) r →
      (∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) r 0 s) →
      r = sharpMarked d (predMod hd i) := by
  let A := flowerAutomaton (sharpCode d : Set (List (Fin 2)))
  by_cases hi0 : i.1 = 0
  · -- i = 0, sharpMarked d i = none, predMod hd i = d - 1
    have hmi : sharpMarked d i = none := by simp [sharpMarked, hi0]
    have hpred : predMod hd i = ⟨d - 1, by omega⟩ := by simp [predMod, hi0]
    rw [hmi, hpred]
    have hd1 : d - 1 ≠ 0 := by omega
    have hmpred : sharpMarked d ⟨d - 1, by omega⟩ =
        some ⟨⟨sharpMid d (d - 1),
          Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨d - 1, by omega, by omega, rfl⟩)))⟩,
          ⟨d - 1 - 1, by rw [sharpMid_length (by omega)]; omega⟩⟩ := by
      simp [sharpMarked, hd1]
    constructor
    · -- Path: none --0--> none --b^{d-1}--> q_{d-1}
      have h0 : HasPath A none [0] none :=
        ⟨[none], none, [], rfl,
          ⟨⟨[0], Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inl rfl))⟩, rfl⟩,
          ⟨rfl, rfl⟩⟩
      have h1 : HasPath A none (List.replicate (d - 1) 1) (sharpMarked d ⟨d - 1, by omega⟩) := by
        rw [hmpred]
        exact (flower_replicate_ones_from_none hd (d - 1) (by omega) _).mpr
          ⟨d - 1, by omega, by omega, le_refl _, rfl⟩
      simpa [sharpU] using h0.append h1
    · intro r hr ⟨s, hs⟩
      rcases hr with ⟨ps, q, ps', _, hedge, hrest⟩
      cases q with
      | none =>
        rcases (flower_replicate_ones_from_none hd (d - 1) (by omega) r).mp ⟨ps', hrest⟩ with
          ⟨j, hj1, hjd, hmj, rfl⟩
        have hj_eq : j = d - 1 := by omega
        subst hj_eq
        rw [hmpred]
      | some y =>
        rcases y with ⟨⟨w, hw⟩, k⟩
        rcases hedge with ⟨hk0, hget0⟩
        rcases (mem_sharpCode_iff d w).mp (Finset.mem_coe.mp hw) with rfl | rfl | ⟨j, hj1, hjd, rfl⟩
        · have := k.2; simp at this
        · have hk_eq : k = ⟨0, by rw [sharpLong_length]; omega⟩ := Fin.ext hk0
          rw [hk_eq] at hrest
          have hr_eq := (flower_long_ones hd (d - 1) 0 (by omega) r).mp ⟨ps', hrest⟩
          rw [hr_eq] at hs
          rcases sharpCode_can_read_zero hd _ _ hs with ⟨m, hm⟩ | hst
          · by_cases hm0 : m.1 = 0
            · simp [sharpMarked, hm0] at hm
            · simp only [sharpMarked, hm0, ↓reduceDIte, Option.some.injEq] at hm
              have hlen := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.1.1.length) hm
              simp only [sharpLong_length, sharpMid_length m.2] at hlen
              omega
          · simp only [sharpStar, Option.some.injEq] at hst
            have hidx := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.2.1) hst
            dsimp at hidx
            omega
        · rw [sharpMid_getElem_lt (by omega)] at hget0
          exact ((by decide : some (1 : Fin 2) ≠ some 0) hget0).elim
  · -- 1 ≤ i < d
    have hi1 : 1 ≤ i.1 := by omega
    have hmi : sharpMarked d i = some ⟨⟨sharpMid d i.1,
        Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨i.1, hi1, i.2, rfl⟩)))⟩,
        ⟨i.1 - 1, by rw [sharpMid_length i.2]; omega⟩⟩ := by
      simp [sharpMarked, hi0]
    have hpred : predMod hd i = ⟨i.1 - 1, by omega⟩ := by simp [predMod, hi0]
    rw [hmi, hpred]
    -- Split sharpU d = ([0] ++ replicate (d - i) 1) ++ replicate (i - 1) 1
    have hu_split : sharpU d = (0 :: List.replicate (d - i.1) 1) ++ List.replicate (i.1 - 1) 1 := by
      simp only [sharpU, List.cons_append, ← List.replicate_add]
      congr 2
      omega
    -- First part: reading 0 ++ replicate (d - i) 1 from q_i goes UNIQUELY to none!
    have hfirst : ∀ mid,
        HasPath A (some ⟨⟨sharpMid d i.1,
          Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨i.1, hi1, i.2, rfl⟩)))⟩,
          ⟨i.1 - 1, by rw [sharpMid_length i.2]; omega⟩⟩)
          (0 :: List.replicate (d - i.1) 1) mid ↔ mid = none := by
      intro mid
      constructor
      · rintro ⟨ps, q, ps', _, hedge, hrest⟩
        cases q with
        | none =>
          rcases hedge with ⟨hlast, _⟩
          have hlen := sharpMid_length i.2
          dsimp at hlast
          omega
        | some y =>
          rcases y with ⟨x', k'⟩
          rcases hedge with ⟨rfl, hk', _⟩
          have hk'eq : k' = ⟨i.1, by rw [sharpMid_length i.2]; omega⟩ :=
            Fin.ext (by change k'.1 = i.1; change k'.1 = (i.1 - 1) + 1 at hk'; omega)
          rw [hk'eq] at hrest
          exact (flower_mid_suffix_ones hi1 i.2 i.1 (le_refl _) i.2 mid).mp ⟨ps', hrest⟩
      · rintro rfl
        let nxt : FlowerState (sharpCode d : Set (List (Fin 2))) :=
          some ⟨⟨sharpMid d i.1,
            Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨i.1, hi1, i.2, rfl⟩)))⟩,
            ⟨i.1, by rw [sharpMid_length i.2]; omega⟩⟩
        have htail : HasPath A nxt (List.replicate (d - i.1) 1) none :=
          (flower_mid_suffix_ones hi1 i.2 i.1 (le_refl _) i.2 none).mpr rfl
        rcases htail with ⟨ps', hps'⟩
        refine ⟨nxt :: ps', nxt, ps', rfl, ⟨rfl, by change i.1 = i.1 - 1 + 1; omega, ?_⟩, hps'⟩
        dsimp
        rw [show i.1 - 1 + 1 = i.1 by omega, sharpMid_getElem_eq]
    constructor
    · rw [hu_split]
      apply ((hfirst none).mpr rfl).append
      by_cases hi1_eq : i.1 = 1
      · have hzero : i.1 - 1 = 0 := by omega
        simp only [sharpMarked, hzero, ↓reduceDIte, List.replicate_zero]
        exact HasPath.nil A none
      · have hpos : 1 ≤ i.1 - 1 := by omega
        have hne0 : i.1 - 1 ≠ 0 := by omega
        simp only [sharpMarked, hne0, ↓reduceDIte]
        exact (flower_replicate_ones_from_none hd (i.1 - 1) hpos _).mpr
          ⟨i.1 - 1, hpos, by omega, le_refl _, rfl⟩
    · intro r hr ⟨s, hs⟩
      rw [hu_split] at hr
      rcases hr.split with ⟨mid, h1, h2⟩
      have hmid : mid = none := (hfirst mid).mp h1
      subst hmid
      by_cases hi1_eq : i.1 = 1
      · have hzero : i.1 - 1 = 0 := by omega
        rw [hzero, List.replicate_zero, HasPath.nil_iff] at h2
        subst h2
        simp [sharpMarked, hzero]
      · have hpos : 1 ≤ i.1 - 1 := by omega
        rcases (flower_replicate_ones_from_none hd (i.1 - 1) hpos r).mp h2 with
          ⟨j, hj1, hjd, hmj, rfl⟩
        rcases sharpCode_can_read_zero hd _ _ hs with ⟨m, hm⟩ | hst
        · by_cases hm0 : m.1 = 0
          · simp [sharpMarked, hm0] at hm
          · have hm_val := hm
            simp only [sharpMarked, hm0, ↓reduceDIte, Option.some.injEq] at hm_val
            have hidx := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.2.1) hm_val
            dsimp at hidx
            have hm_fin : m = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [← hm_fin]
            exact hm
        · simp only [sharpStar, Option.some.injEq] at hst
          have hlen := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.1.1.length) hst
          simp only [sharpMid_length hjd, sharpLong_length] at hlen
          omega

theorem sharpU_step_star {d : ℕ} (hd : 2 ≤ d) (r : FlowerState (sharpCode d : Set (List (Fin 2)))) :
    HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) (sharpStar d) (sharpU d) r ↔
      r = sharpMarked d ⟨d - 1, by omega⟩ := by
  let A := flowerAutomaton (sharpCode d : Set (List (Fin 2)))
  have hd1 : d - 1 ≠ 0 := by omega
  have hmpred : sharpMarked d ⟨d - 1, by omega⟩ =
      some ⟨⟨sharpMid d (d - 1),
        Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨d - 1, by omega, by omega, rfl⟩)))⟩,
        ⟨d - 1 - 1, by rw [sharpMid_length (by omega)]; omega⟩⟩ := by
    simp [sharpMarked, hd1]
  constructor
  · rintro ⟨ps, q, ps', _, hedge, hrest⟩
    cases q with
    | none =>
      rcases (flower_replicate_ones_from_none hd (d - 1) (by omega) r).mp ⟨ps', hrest⟩ with
        ⟨j, hj1, hjd, hmj, rfl⟩
      have hj_eq : j = d - 1 := by omega
      subst hj_eq
      rw [hmpred]
    | some y =>
      rcases y with ⟨x', k'⟩
      rcases hedge with ⟨hx', hk', _⟩
      subst hx'
      have hk'lt : k'.1 < (sharpLong d).length - 1 := k'.2
      have hlen := sharpLong_length d
      dsimp at hk'
      omega
  · rintro rfl
    have h0 : HasPath A (sharpStar d) [0] none :=
      ⟨[none], none, [], rfl,
        ⟨by have hlen := sharpLong_length d; dsimp; omega, sharpLong_getElem_last d⟩,
        ⟨rfl, rfl⟩⟩
    have h1 : HasPath A none (List.replicate (d - 1) 1) (sharpMarked d ⟨d - 1, by omega⟩) := by
      rw [hmpred]
      exact (flower_replicate_ones_from_none hd (d - 1) (by omega) _).mpr
        ⟨d - 1, by omega, by omega, le_refl _, rfl⟩
    simpa [sharpU] using h0.append h1

theorem sharpU_never_hits_star {d : ℕ} (hd : 2 ≤ d)
    (p : FlowerState (sharpCode d : Set (List (Fin 2)))) :
    ¬ HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) p (sharpU d) (sharpStar d) := by
  intro hp
  have hs : ∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) (sharpStar d) 0 s :=
    ⟨none, by have hlen := sharpLong_length d; dsimp; omega, sharpLong_getElem_last d⟩
  rcases hp with ⟨ps, q, ps', _, hedge, hrest⟩
  have hp_case := sharpCode_can_read_zero hd p q hedge
  have hp_full : HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) p (sharpU d) (sharpStar d) :=
    ⟨q :: ps', q, ps', rfl, hedge, hrest⟩
  rcases hp_case with ⟨i, rfl⟩ | rfl
  · have heq := (sharpU_step_marked hd i).2 (sharpStar d) hp_full hs
    by_cases h0 : (predMod hd i).1 = 0
    · simp [sharpStar, sharpMarked, h0] at heq
    · simp only [sharpStar, sharpMarked, h0, ↓reduceDIte, Option.some.injEq] at heq
      have hlen := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.1.1.length) heq
      simp only [sharpLong_length, sharpMid_length (predMod hd i).2] at hlen
      omega
  · have heq := (sharpU_step_star hd (sharpStar d)).mp hp_full
    have hd1 : d - 1 ≠ 0 := by omega
    simp only [sharpStar, sharpMarked, hd1, ↓reduceDIte, Option.some.injEq] at heq
    have hlen := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.1.1.length) heq
    simp only [sharpLong_length, sharpMid_length (by omega : d - 1 < d)] at hlen
    omega

theorem sharpU_pow_marked {d : ℕ} (hd : 2 ≤ d) :
    ∀ (k : ℕ) (_hk : 1 ≤ k) (i : Fin d) (r : FlowerState (sharpCode d : Set (List (Fin 2)))),
      HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
        (sharpMarked d i) (wordPow (sharpU d) k) r ↔
      HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
        (sharpMarked d ((predMod hd)^[k - 1] i)) (sharpU d) r := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ i r
    cases k with
    | zero =>
      simp [wordPow_one]
    | succ k' =>
      rw [wordPow_succ]
      constructor
      · intro hp
        rcases hp.split with ⟨mid, h1, h2⟩
        -- mid must be able to read 0 because wordPow (sharpU d) (k' + 1) starts with 0
        have hmid_zero : ∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) mid 0 s := by
          rw [wordPow_succ] at h2
          rcases h2 with ⟨ps, q, ps', _, hedge, _⟩
          exact ⟨q, hedge⟩
        have hmid_eq : mid = sharpMarked d (predMod hd i) :=
          (sharpU_step_marked hd i).2 mid h1 hmid_zero
        subst hmid_eq
        have hstep := (ih (by omega) (predMod hd i) r).mp h2
        simpa [Function.iterate_succ_apply] using hstep
      · intro hp
        have h1 := (sharpU_step_marked hd i).1
        have h2 : HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
            (sharpMarked d (predMod hd i)) (wordPow (sharpU d) (k' + 1)) r :=
          (ih (by omega) (predMod hd i) r).mpr (by simpa [Function.iterate_succ_apply] using hp)
        exact h1.append h2

theorem predMod_iterate_eq {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (i : Fin d) :
    ((predMod hd)^[k] i).1 = (i.1 + k * (d - 1)) % d := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hval : ∀ x : Fin d, (predMod hd x).1 = (x.1 + (d - 1)) % d := by
      intro x
      by_cases hx : x.1 = 0
      · simp [predMod, hx, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
      · simp only [predMod, hx, ↓reduceDIte]
        have h1 : x.1 + (d - 1) = (x.1 - 1) + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hval, ih, Nat.mod_add_mod]
    congr 1
    have : (k + 1) * (d - 1) = k * (d - 1) + (d - 1) := by ring
    omega

theorem predMod_iterate_d {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    (predMod hd)^[d] i = i := by
  apply Fin.ext
  rw [predMod_iterate_eq hd d i]
  have h1 : i.1 + d * (d - 1) = i.1 + (d - 1) * d := by ring
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

/-- Reading `v = a b^d u` from `q_i` reaches `q_{i - 1 mod d}` as its unique `0`-readable endpoint. -/
theorem sharpV_step_marked {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
      (sharpMarked d i) (sharpV d) (sharpMarked d (predMod hd i)) ∧
    ∀ r, HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
      (sharpMarked d i) (sharpV d) r →
      (∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) r 0 s) →
      r = sharpMarked d (predMod hd i) := by
  let A := flowerAutomaton (sharpCode d : Set (List (Fin 2)))
  -- First analyze the prefix 0 :: replicate d 1 ++ [0] from q_i!
  -- Actually even simpler: split sharpV d = (0 :: replicate d 1) ++ sharpU d!
  -- Wait: from q_0 = none, 0 :: replicate d 1 reaches qStar (via wLong), and then sharpU d from qStar reaches q_{d-1}!
  -- And from q_i (i ≥ 1), 0 :: replicate d 1 = (0 :: replicate (d - i) 1) ++ replicate i 1,
  -- which goes uniquely to none after (0 :: replicate (d-i) 1), then replicate i 1 reaches q_i as the unique 0-readable state!
  by_cases hi0 : i.1 = 0
  · have hmi : sharpMarked d i = none := by simp [sharpMarked, hi0]
    have hpred : predMod hd i = ⟨d - 1, by omega⟩ := by simp [predMod, hi0]
    rw [hmi, hpred]
    have hv_split : sharpV d = (0 :: List.replicate d 1) ++ sharpU d := rfl
    have hpre : ∀ mid, HasPath A none (0 :: List.replicate d 1) mid →
        (∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) mid 0 s) → mid = sharpStar d := by
      intro mid hmid _
      rcases hmid with ⟨ps, q, ps', _, hedge, hrest⟩
      cases q with
      | none =>
        rcases (flower_replicate_ones_from_none hd d (by omega) mid).mp ⟨ps', hrest⟩ with
          ⟨j, _, hjd, hdj, _⟩
        omega
      | some y =>
        rcases y with ⟨⟨w, hw⟩, k⟩
        rcases hedge with ⟨hk0, hget0⟩
        rcases (mem_sharpCode_iff d w).mp (Finset.mem_coe.mp hw) with rfl | rfl | ⟨j, _, hjd, rfl⟩
        · have := k.2; simp at this
        · have hk_eq : k = ⟨0, by rw [sharpLong_length]; omega⟩ := Fin.ext hk0
          rw [hk_eq] at hrest
          have hmid_eq := (flower_long_ones hd d 0 (by omega) mid).mp ⟨ps', hrest⟩
          simpa [sharpStar] using hmid_eq
        · rw [sharpMid_getElem_lt (by omega)] at hget0
          exact ((by decide : some (1 : Fin 2) ≠ some 0) hget0).elim
    have hpre_reach : HasPath A none (0 :: List.replicate d 1) (sharpStar d) := by
      let q0 : FlowerState (sharpCode d : Set (List (Fin 2))) :=
        some ⟨⟨sharpLong d,
          Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inl rfl)))⟩,
          ⟨0, by rw [sharpLong_length]; omega⟩⟩
      have h0 : HasPath A none [0] q0 :=
        ⟨[q0], q0, [], rfl, ⟨rfl, sharpLong_getElem_zero d⟩, ⟨rfl, rfl⟩⟩
      have h1 : HasPath A q0 (List.replicate d 1) (sharpStar d) :=
        (flower_long_ones hd d 0 (by omega) (sharpStar d)).mpr (by simp [sharpStar])
      simpa using h0.append h1
    constructor
    · rw [hv_split]
      exact hpre_reach.append ((sharpU_step_star hd _).mpr rfl)
    · intro r hr _
      rw [hv_split] at hr
      rcases hr.split with ⟨mid, h1, h2⟩
      have hmid_zero : ∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) mid 0 s := by
        rcases h2 with ⟨ps, q, ps', _, hedge, _⟩
        exact ⟨q, hedge⟩
      have hmid_eq := hpre mid h1 hmid_zero
      subst hmid_eq
      exact (sharpU_step_star hd r).mp h2
  · -- 1 ≤ i < d
    have hi1 : 1 ≤ i.1 := by omega
    have hmi : sharpMarked d i = some ⟨⟨sharpMid d i.1,
        Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨i.1, hi1, i.2, rfl⟩)))⟩,
        ⟨i.1 - 1, by rw [sharpMid_length i.2]; omega⟩⟩ := by
      simp [sharpMarked, hi0]
    have hv_split : sharpV d = ((0 :: List.replicate (d - i.1) 1) ++ List.replicate i.1 1) ++ sharpU d := by
      simp only [sharpV, List.cons_append, ← List.replicate_add]
      congr 3
      omega
    have hfirst : ∀ mid,
        HasPath A (sharpMarked d i) (0 :: List.replicate (d - i.1) 1) mid ↔ mid = none := by
      rw [hmi]
      intro mid
      constructor
      · rintro ⟨ps, q, ps', _, hedge, hrest⟩
        cases q with
        | none =>
          rcases hedge with ⟨hlast, _⟩
          have hlen := sharpMid_length i.2
          dsimp at hlast
          omega
        | some y =>
          rcases y with ⟨x', k'⟩
          rcases hedge with ⟨rfl, hk', _⟩
          have hk'eq : k' = ⟨i.1, by rw [sharpMid_length i.2]; omega⟩ :=
            Fin.ext (by change k'.1 = i.1; change k'.1 = (i.1 - 1) + 1 at hk'; omega)
          rw [hk'eq] at hrest
          exact (flower_mid_suffix_ones hi1 i.2 i.1 (le_refl _) i.2 mid).mp ⟨ps', hrest⟩
      · rintro rfl
        let nxt : FlowerState (sharpCode d : Set (List (Fin 2))) :=
          some ⟨⟨sharpMid d i.1,
            Finset.mem_coe.mpr ((mem_sharpCode_iff d _).mpr (Or.inr (Or.inr ⟨i.1, hi1, i.2, rfl⟩)))⟩,
            ⟨i.1, by rw [sharpMid_length i.2]; omega⟩⟩
        have htail : HasPath A nxt (List.replicate (d - i.1) 1) none :=
          (flower_mid_suffix_ones hi1 i.2 i.1 (le_refl _) i.2 none).mpr rfl
        rcases htail with ⟨ps', hps'⟩
        refine ⟨nxt :: ps', nxt, ps', rfl, ⟨rfl, by change i.1 = i.1 - 1 + 1; omega, ?_⟩, hps'⟩
        dsimp
        rw [show i.1 - 1 + 1 = i.1 by omega, sharpMid_getElem_eq]
    constructor
    · rw [hv_split]
      have h1 : HasPath A (sharpMarked d i) (0 :: List.replicate (d - i.1) 1) none :=
        (hfirst none).mpr rfl
      have h2 : HasPath A none (List.replicate i.1 1) (sharpMarked d i) := by
        rw [hmi]
        exact (flower_replicate_ones_from_none hd i.1 hi1 _).mpr ⟨i.1, hi1, i.2, le_refl _, rfl⟩
      exact (h1.append h2).append (sharpU_step_marked hd i).1
    · intro r hr hr0
      rw [hv_split] at hr
      rcases hr.split with ⟨mid2, h12, h3⟩
      rcases h12.split with ⟨mid1, h1, h2⟩
      have hmid1 : mid1 = none := (hfirst mid1).mp h1
      subst hmid1
      rcases (flower_replicate_ones_from_none hd i.1 hi1 mid2).mp h2 with ⟨j, hj1, hjd, hij, rfl⟩
      have h3_copy := h3
      rcases h3_copy with ⟨ps, s, ps', _, hs, _⟩
      rcases sharpCode_can_read_zero hd _ _ hs with ⟨m, hm⟩ | hst
      · by_cases hm0 : m.1 = 0
        · simp [sharpMarked, hm0] at hm
        · have hm_orig := hm
          simp only [sharpMarked, hm0, ↓reduceDIte, Option.some.injEq] at hm
          have hidx := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.2.1) hm
          dsimp at hidx
          have hm_eq : m = i := Fin.ext (by omega)
          subst hm_eq
          rw [hm_orig] at h3
          exact (sharpU_step_marked hd m).2 r h3 hr0
      · simp only [sharpStar, Option.some.injEq] at hst
        have hlen := congrArg (fun x : Σ w : (sharpCode d : Set (List (Fin 2))), Fin (w.1.length - 1) => x.1.1.length) hst
        simp only [sharpMid_length hjd, sharpLong_length] at hlen
        omega

theorem sharpV_pow_marked {d : ℕ} (hd : 2 ≤ d) :
    ∀ (k : ℕ) (i : Fin d),
      HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
        (sharpMarked d i) (wordPow (sharpV d) k) (sharpMarked d ((predMod hd)^[k] i)) ∧
      ∀ r, HasPath (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
        (sharpMarked d i) (wordPow (sharpV d) k) r →
        (∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) r 0 s) →
        r = sharpMarked d ((predMod hd)^[k] i) := by
  intro k
  induction k with
  | zero =>
    intro i
    refine ⟨HasPath.nil _ _, fun r hr _ => ((HasPath.nil_iff _ _ _).mp hr).symm⟩
  | succ k ih =>
    intro i
    rw [wordPow_succ]
    constructor
    · exact (sharpV_step_marked hd i).1.append (by simpa [Function.iterate_succ_apply] using (ih (predMod hd i)).1)
    · intro r hr hr0
      rcases hr.split with ⟨mid, h1, h2⟩
      have hmid_zero : ∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) mid 0 s := by
        cases k with
        | zero =>
          have hEq := (HasPath.nil_iff _ _ _).mp h2
          rwa [hEq]
        | succ k' =>
          rw [wordPow_succ] at h2
          rcases h2 with ⟨ps, q, ps', _, hedge, _⟩
          exact ⟨q, hedge⟩
      have hmid_eq := (sharpV_step_marked hd i).2 mid h1 hmid_zero
      subst hmid_eq
      simpa [Function.iterate_succ_apply] using (ih (predMod hd i)).2 r h2 hr0

/-- Every `d` consecutive entries of `(sharpU d)^m` contain at least one `0`, so `u^d` and
`u^d v^d u^d` cannot commute. -/
theorem sharpU_wordPow_getElem_zero {d : ℕ} (hd : 2 ≤ d) (m k : ℕ)
    (hk : k < (wordPow (sharpU d) m).length) (hdiv : d ∣ k) :
    (wordPow (sharpU d) m)[k]? = some 0 := by
  induction m generalizing k with
  | zero => simp [wordPow] at hk
  | succ m ih =>
    rw [wordPow_succ]
    have hulen : (sharpU d).length = d := by simp [sharpU]; omega
    by_cases hkd : k < d
    · have hk0 : k = 0 := by
        rcases hdiv with ⟨c, rfl⟩
        cases c with
        | zero => simp
        | succ c' => nlinarith
      subst hk0
      simp [sharpU]
    · rw [List.getElem?_append_right (by omega), hulen]
      rw [wordPow_succ, List.length_append, hulen] at hk
      exact ih (k - d) (by omega) (Nat.dvd_sub hdiv (dvd_refl d))

theorem sharp_words_not_comm {d : ℕ} (hd : 2 ≤ d) :
    wordPow (sharpU d) d ++ (wordPow (sharpU d) d ++ wordPow (sharpV d) d ++ wordPow (sharpU d) d) ≠
    (wordPow (sharpU d) d ++ wordPow (sharpV d) d ++ wordPow (sharpU d) d) ++ wordPow (sharpU d) d := by
  intro hcomm
  -- Even better: compare at the prefix after u^d + u^d! Wait: u^d ++ (u^d ++ v^d ++ u^d) = u^{2d} ++ v^d ++ u^d,
  -- whereas (u^d ++ v^d ++ u^d) ++ u^d = u^d ++ v^d ++ u^{2d}!
  -- Cancel left u^d and right u^d to get u^d ++ v^d = v^d ++ u^d!
  have h1 : wordPow (sharpU d) d ++ wordPow (sharpV d) d =
      wordPow (sharpV d) d ++ wordPow (sharpU d) d := by
    have hL : wordPow (sharpU d) d ++ (wordPow (sharpU d) d ++ wordPow (sharpV d) d ++ wordPow (sharpU d) d) =
        wordPow (sharpU d) d ++ (wordPow (sharpU d) d ++ wordPow (sharpV d) d) ++ wordPow (sharpU d) d := by
      simp [List.append_assoc]
    have hR : (wordPow (sharpU d) d ++ wordPow (sharpV d) d ++ wordPow (sharpU d) d) ++ wordPow (sharpU d) d =
        wordPow (sharpU d) d ++ (wordPow (sharpV d) d ++ wordPow (sharpU d) d) ++ wordPow (sharpU d) d := by
      simp [List.append_assoc]
    rw [hL, hR] at hcomm
    exact List.append_cancel_left (List.append_cancel_right hcomm)
  -- Check index d!
  -- LHS = u^d ++ v^d: since |u^d| = d * d ≥ d + 1 and d ∣ d, LHS[d]? = some 0!
  -- RHS = v^d ++ u^d: since v = 0 :: replicate d 1 ++ u, index d is inside replicate d 1 (indices 1..d),
  -- so RHS[d]? = some 1!
  have hulen : (sharpU d).length = d := by simp [sharpU]; omega
  have hL : (wordPow (sharpU d) d ++ wordPow (sharpV d) d)[d]? = some 0 := by
    rw [List.getElem?_append_left]
    · exact sharpU_wordPow_getElem_zero hd d d (by rw [wordPow_length, hulen]; nlinarith) (dvd_refl d)
    · rw [wordPow_length, hulen]; nlinarith
  have hR : (wordPow (sharpV d) d ++ wordPow (sharpU d) d)[d]? = some 1 := by
    have hv_eq : wordPow (sharpV d) d = sharpV d ++ wordPow (sharpV d) (d - 1) := by
      cases d with
      | zero => omega
      | succ m => rfl
    rw [hv_eq, List.append_assoc]
    simp only [sharpV, List.cons_append, List.append_assoc]
    have hd_succ : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_succ]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate]
    rw [ite_eq_left_iff]
    intro h; omega
  rw [h1, hR] at hL
  exact (by decide : some (1 : Fin 2) ≠ some 0) hL

/-- Exact idempotent theorem for `sharpCode d` (`d ≥ 2`): `e = φ(u^d)` is itself idempotent,
has `|Fix(e)| = d`, and satisfies `e φ(v^d) e = e`, yielding non-cyclic `φ⁻¹(H_e)`. -/
theorem sharpCode_flower_idempotent_explicit {d : ℕ} (hd : 2 ≤ d) :
    let A := flowerAutomaton (sharpCode d : Set (List (Fin 2)))
    let e := pathRel A (wordPow (sharpU d) d)
    IsIdempotent A e ∧
    IsNonCyclicPreimage A e ∧
    (fixSet e).ncard = d := by
  let A := flowerAutomaton (sharpCode d : Set (List (Fin 2)))
  let e := pathRel A (wordPow (sharpU d) d)
  -- Characterize e p r completely!
  have he_star_eq_zero : ∀ r, e (sharpStar d) r ↔ e (sharpMarked d ⟨0, by omega⟩) r := by
    intro r
    have hsplit : wordPow (sharpU d) d = sharpU d ++ wordPow (sharpU d) (d - 1) := by
      cases d with
      | zero => omega
      | succ m => rfl
    change HasPath A (sharpStar d) (wordPow (sharpU d) d) r ↔
      HasPath A (sharpMarked d ⟨0, by omega⟩) (wordPow (sharpU d) d) r
    rw [hsplit]
    constructor
    · intro hp
      rcases hp.split with ⟨mid, h1, h2⟩
      have hmid := (sharpU_step_star hd mid).mp h1
      subst hmid
      have hstep0 : HasPath A (sharpMarked d ⟨0, by omega⟩) (sharpU d)
          (sharpMarked d ⟨d - 1, by omega⟩) := by
        simpa [predMod] using (sharpU_step_marked hd ⟨0, by omega⟩).1
      exact hstep0.append h2
    · intro hp
      rcases hp.split with ⟨mid, h1, h2⟩
      have hmid_zero : ∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) mid 0 s := by
        have hd1 : d - 1 = (d - 2) + 1 := by omega
        rw [hd1, wordPow_succ] at h2
        rcases h2 with ⟨ps, q, ps', _, hedge, _⟩
        exact ⟨q, hedge⟩
      have hmid := (sharpU_step_marked hd ⟨0, by omega⟩).2 mid h1 hmid_zero
      simp only [predMod, ↓reduceDIte] at hmid
      subst hmid
      exact ((sharpU_step_star hd _).mpr rfl).append h2
  have he_domain : ∀ p r, e p r → (∃ i : Fin d, p = sharpMarked d i) ∨ p = sharpStar d := by
    intro p r hp
    have hsplit : wordPow (sharpU d) d = sharpU d ++ wordPow (sharpU d) (d - 1) := by
      cases d with
      | zero => omega
      | succ m => rfl
    change HasPath A p (wordPow (sharpU d) d) r at hp
    rw [hsplit] at hp
    rcases hp with ⟨ps, q, ps', _, hedge, _⟩
    exact sharpCode_can_read_zero hd p q hedge
  have he_marked_fix : ∀ i : Fin d, e (sharpMarked d i) (sharpMarked d i) := by
    intro i
    change HasPath A (sharpMarked d i) (wordPow (sharpU d) d) (sharpMarked d i)
    rw [sharpU_pow_marked hd d (by omega) i]
    have hback := (sharpU_step_marked hd ((predMod hd)^[d - 1] i)).1
    have hcyc : predMod hd ((predMod hd)^[d - 1] i) = i := by
      rw [← Function.iterate_succ_apply' (predMod hd) (d - 1) i]
      have : (d - 1).succ = d := by omega
      rw [this]
      exact predMod_iterate_d hd i
    rwa [hcyc] at hback
  have he_marked_unique_zero : ∀ (i : Fin d) r, e (sharpMarked d i) r →
      (∃ s, flowerEdge (sharpCode d : Set (List (Fin 2))) r 0 s) → r = sharpMarked d i := by
    intro i r hr hr0
    change HasPath A (sharpMarked d i) (wordPow (sharpU d) d) r at hr
    rw [sharpU_pow_marked hd d (by omega) i] at hr
    have hres := (sharpU_step_marked hd ((predMod hd)^[d - 1] i)).2 r hr hr0
    have hcyc : predMod hd ((predMod hd)^[d - 1] i) = i := by
      rw [← Function.iterate_succ_apply' (predMod hd) (d - 1) i]
      have : (d - 1).succ = d := by omega
      rw [this]
      exact predMod_iterate_d hd i
    rwa [hcyc] at hres
  have hid : relComp e e = e := by
    funext p r
    apply propext
    constructor
    · rintro ⟨s, hps, hsr⟩
      have hs0 : ∃ t, flowerEdge (sharpCode d : Set (List (Fin 2))) s 0 t := by
        have hsplit : wordPow (sharpU d) d = sharpU d ++ wordPow (sharpU d) (d - 1) := by
          cases d with
          | zero => omega
          | succ m => rfl
        change HasPath A s (wordPow (sharpU d) d) r at hsr
        rw [hsplit] at hsr
        rcases hsr with ⟨ps, q, ps', _, hedge, _⟩
        exact ⟨q, hedge⟩
      rcases he_domain p s hps with ⟨i, rfl⟩ | rfl
      · have hs_eq := he_marked_unique_zero i s hps hs0
        rwa [hs_eq] at hsr
      · have hps' := (he_star_eq_zero s).mp hps
        have hs_eq := he_marked_unique_zero ⟨0, by omega⟩ s hps' hs0
        rw [hs_eq] at hsr
        exact (he_star_eq_zero r).mpr hsr
    · intro hpr
      rcases he_domain p r hpr with ⟨i, rfl⟩ | rfl
      · exact ⟨sharpMarked d i, he_marked_fix i, hpr⟩
      · exact ⟨sharpMarked d ⟨0, by omega⟩,
          (he_star_eq_zero _).mpr (he_marked_fix ⟨0, by omega⟩),
          (he_star_eq_zero r).mp hpr⟩
  have he_v_e : relComp e (relComp (pathRel A (wordPow (sharpV d) d)) e) = e := by
    funext p r
    apply propext
    constructor
    · rintro ⟨s₁, hps₁, s₂, hs₁s₂, hs₂r⟩
      have hs₁0 : ∃ t, flowerEdge (sharpCode d : Set (List (Fin 2))) s₁ 0 t := by
        have hsplit : wordPow (sharpV d) d = sharpV d ++ wordPow (sharpV d) (d - 1) := by
          cases d with
          | zero => omega
          | succ m => rfl
        change HasPath A s₁ (wordPow (sharpV d) d) s₂ at hs₁s₂
        rw [hsplit] at hs₁s₂
        rcases hs₁s₂ with ⟨ps, q, ps', _, hedge, _⟩
        exact ⟨q, hedge⟩
      have hs₂0 : ∃ t, flowerEdge (sharpCode d : Set (List (Fin 2))) s₂ 0 t := by
        have hsplit : wordPow (sharpU d) d = sharpU d ++ wordPow (sharpU d) (d - 1) := by
          cases d with
          | zero => omega
          | succ m => rfl
        change HasPath A s₂ (wordPow (sharpU d) d) r at hs₂r
        rw [hsplit] at hs₂r
        rcases hs₂r with ⟨ps, q, ps', _, hedge, _⟩
        exact ⟨q, hedge⟩
      rcases he_domain p s₁ hps₁ with ⟨i, rfl⟩ | rfl
      · have hs₁_eq := he_marked_unique_zero i s₁ hps₁ hs₁0
        subst hs₁_eq
        have hs₂_eq := (sharpV_pow_marked hd d i).2 s₂ hs₁s₂ hs₂0
        rw [predMod_iterate_d hd i] at hs₂_eq
        rwa [hs₂_eq] at hs₂r
      · have hps₁' := (he_star_eq_zero s₁).mp hps₁
        have hs₁_eq := he_marked_unique_zero ⟨0, by omega⟩ s₁ hps₁' hs₁0
        subst hs₁_eq
        have hs₂_eq := (sharpV_pow_marked hd d ⟨0, by omega⟩).2 s₂ hs₁s₂ hs₂0
        rw [predMod_iterate_d hd ⟨0, by omega⟩] at hs₂_eq
        rw [hs₂_eq] at hs₂r
        exact (he_star_eq_zero r).mpr hs₂r
    · intro hpr
      rcases he_domain p r hpr with ⟨i, rfl⟩ | rfl
      · refine ⟨sharpMarked d i, he_marked_fix i, sharpMarked d i, ?_, hpr⟩
        change HasPath A (sharpMarked d i) (wordPow (sharpV d) d) (sharpMarked d i)
        simpa [predMod_iterate_d hd i] using (sharpV_pow_marked hd d i).1
      · refine ⟨sharpMarked d ⟨0, by omega⟩,
          (he_star_eq_zero _).mpr (he_marked_fix ⟨0, by omega⟩),
          sharpMarked d ⟨0, by omega⟩, ?_, (he_star_eq_zero r).mp hpr⟩
        change HasPath A (sharpMarked d ⟨0, by omega⟩) (wordPow (sharpV d) d) (sharpMarked d ⟨0, by omega⟩)
        simpa [predMod_iterate_d hd ⟨0, by omega⟩] using (sharpV_pow_marked hd d ⟨0, by omega⟩).1
  have he_inM : InTransitionMonoid A e := ⟨wordPow (sharpU d) d, rfl⟩
  have he_idem : IsIdempotent A e := ⟨he_inM, hid⟩
  have he_inH : InHClass A e e := ⟨he_inM, hid, hid, e, he_inM, hid, hid, hid, hid⟩
  have hrel_uvu : pathRel A (wordPow (sharpU d) d ++ wordPow (sharpV d) d ++ wordPow (sharpU d) d) = e := by
    rw [List.append_assoc, pathRel_append, pathRel_append]
    exact he_v_e
  have huvu_inH : InHClass A e
      (pathRel A (wordPow (sharpU d) d ++ wordPow (sharpV d) d ++ wordPow (sharpU d) d)) := by
    rwa [hrel_uvu]
  have hnc : IsNonCyclicPreimage A e :=
    isNonCyclicPreimage_of_not_comm he_inH huvu_inH (sharp_words_not_comm hd)
  have hfix : fixSet e = Set.range (sharpMarked d) := by
    ext p
    constructor
    · intro hp
      rcases he_domain p p hp with ⟨i, rfl⟩ | rfl
      · exact ⟨i, rfl⟩
      · exfalso
        have hsplit : wordPow (sharpU d) d = wordPow (sharpU d) (d - 1) ++ sharpU d := by
          rw [← wordPow_succ_right]
          congr 1; omega
        change HasPath A (sharpStar d) (wordPow (sharpU d) d) (sharpStar d) at hp
        rw [hsplit] at hp
        rcases hp.split with ⟨mid, _, hlast⟩
        exact sharpU_never_hits_star hd mid hlast
    · rintro ⟨i, rfl⟩
      exact he_marked_fix i
  have hcard : (fixSet e).ncard = d := by
    rw [hfix, Set.ncard_range_of_injective (sharpMarked_inj d)]
    simp
  exact ⟨he_idem, hnc, hcard⟩

theorem theorem_A_explicit_sharpness_family_thm (d : ℕ) (hd : 2 ≤ d) :
    IsCode (sharpCode d : Set (List (Fin 2))) ∧
    (sharpCode d).card = d + 1 ∧
    ¬ IsPrefixCode (sharpCode d : Set (List (Fin 2))) ∧
    ¬ IsSuffixCode (sharpCode d : Set (List (Fin 2))) ∧
    IsTrimUnambiguousFor
      (flowerAutomaton (sharpCode d : Set (List (Fin 2))))
      (sharpCode d : Set (List (Fin 2))) ∧
    ∃ e,
      IsIdempotent (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) e ∧
      IsNonCyclicPreimage (flowerAutomaton (sharpCode d : Set (List (Fin 2)))) e ∧
      (fixSet e).ncard = d := by
  have hcode := sharpCode_isCode hd
  rcases sharpCode_flower_idempotent_explicit hd with ⟨hid, hnc, hcard⟩
  exact ⟨hcode, sharpCode_card hd, sharpCode_not_prefix hd, sharpCode_not_suffix hd,
    flowerAutomaton_isTrimUnambiguousFor hcode, _, hid, hnc, hcard⟩

theorem theorem_A_empty_code_and_small_sharpness_thm :
    (∃ e : FlowerState (∅ : Set (List (Fin 2))) → FlowerState (∅ : Set (List (Fin 2))) → Prop,
      IsTrimUnambiguousFor (flowerAutomaton (∅ : Set (List (Fin 2)))) (∅ : Set (List (Fin 2))) ∧
      IsIdempotent (flowerAutomaton (∅ : Set (List (Fin 2)))) e ∧
      IsNonCyclicPreimage (flowerAutomaton (∅ : Set (List (Fin 2)))) e ∧
      (fixSet e).ncard = 0 ∧
      ((fixSet e).ncard : ℤ) > (0 : ℤ) - 1) ∧
    ∀ n : ℕ, ∃ X : Finset (List (Fin 2)),
      IsCode (X : Set (List (Fin 2))) ∧
      X.card = n ∧
      IsTrimUnambiguousFor (flowerAutomaton (X : Set (List (Fin 2)))) (X : Set (List (Fin 2))) ∧
      ∃ e : FlowerState (X : Set (List (Fin 2))) → FlowerState (X : Set (List (Fin 2))) → Prop,
        IsIdempotent (flowerAutomaton (X : Set (List (Fin 2)))) e ∧
        IsNonCyclicPreimage (flowerAutomaton (X : Set (List (Fin 2)))) e ∧
        ((fixSet e).ncard : ℤ) = max 0 ((n : ℤ) - 1) := by
  refine ⟨empty_code_sharpness, ?_⟩
  intro n
  match n with
  | 0 =>
    rcases empty_code_sharpness with ⟨e, htrim, hid, hnc, hcard, _⟩
    refine ⟨(∅ : Finset (List (Fin 2))), ?_⟩
    rw [Finset.coe_empty]
    exact ⟨empty_code_isCode, rfl, htrim, e, hid, hnc, by simp [hcard]⟩
  | 1 =>
    rcases one_word_sharpness with ⟨X, hcode, hcard, htrim, e, hid, hnc, hfix⟩
    exact ⟨X, hcode, hcard, htrim, e, hid, hnc, by simpa using hfix⟩
  | 2 =>
    rcases two_word_sharpness with ⟨X, hcode, hcard, htrim, e, hid, hnc, hfix⟩
    exact ⟨X, hcode, hcard, htrim, e, hid, hnc, by simpa using hfix⟩
  | k + 3 =>
    let d := k + 2
    have hd : 2 ≤ d := by omega
    rcases theorem_A_explicit_sharpness_family_thm d hd with
      ⟨hcode, hcard, _, _, htrim, e, hid, hnc, hfix⟩
    refine ⟨sharpCode d, hcode, by omega, htrim, e, hid, hnc, ?_⟩
    rw [hfix]
    omega

end GroupsOfCodesQuestion5
