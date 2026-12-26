module

public import GroupsOfCodesQuestion5.AutomatonBasics
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Floor
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Proper-Prefix Decoder, Kraft–McMillan Maximality, and Flower Identification

Formalizes:
- Section 6 (Kraft–McMillan inequality `∑ q^{-|x|} ≤ 1` and maximality when equal to `1`).
- Section 5 (complete proper-prefix decoder for finite maximal prefix codes, lines / minimum
  images, projections, global group `G(X)`).
- Section 5.1 (relation-rank monotonicity, Suschkewitsch isomorphism between minimum-rank
  idempotents, and permutation-group isomorphism between the flower local group `G_e` and
  the proper-prefix decoder group `G(X)`).
-/

namespace GroupsOfCodesQuestion5

/-! ### Section 6: Kraft–McMillan inequality and maximality criterion -/

/-- Elementary quadratic binomial lower bound over `ℚ`: for `ε ≥ 0`,
`2 * (1 + ε)^m ≥ 2 + 2 * m * ε + m * (m - 1) * ε^2`. -/
private theorem two_mul_one_add_pow_ge (ε : ℚ) (hε : 0 ≤ ε) :
    ∀ m : ℕ, 2 + 2 * (m : ℚ) * ε + (m : ℚ) * ((m : ℚ) - 1) * ε ^ 2 ≤ 2 * (1 + ε) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (1 + ε) m]
    have h1 : 2 * ((1 + ε) * (1 + ε) ^ m) = (1 + ε) * (2 * (1 + ε) ^ m) := by ring
    rw [h1]
    have h2 : (1 + ε) * (2 + 2 * (m : ℚ) * ε + (m : ℚ) * ((m : ℚ) - 1) * ε ^ 2) ≤
        (1 + ε) * (2 * (1 + ε) ^ m) := by
      have hpos : 0 ≤ 1 + ε := by linarith
      exact mul_le_mul_of_nonneg_left ih hpos
    have hnonneg : 0 ≤ (m : ℚ) * ((m : ℚ) - 1) * ε ^ 3 := by
      cases m with
      | zero => simp
      | succ k =>
        have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        have h1' : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
        have h2' : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) - 1 := by push_cast; linarith
        have h3' : 0 ≤ ε ^ 3 := pow_nonneg hε 3
        exact mul_nonneg (mul_nonneg h1' h2') h3'
    have hcast : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

/-- Sum over `m`-tuples equals `m`-th power of sum. -/
private theorem sum_pow_eq_sum_pi {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ) (m : ℕ) :
    (∑ x ∈ s, f x) ^ m = ∑ g : Fin m → s, ∏ i : Fin m, f (g i).1 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', ih]
    -- Reindex Fin (m + 1) → s as s × (Fin m → s) via Equiv.piFinSuccAbove
    let e : (Fin (m + 1) → s) ≃ s × (Fin m → s) :=
      { toFun := fun g => (g 0, fun i => g i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun p => by
          ext <;> simp }
    rw [Fintype.sum_equiv e _ (fun p => f p.1.1 * ∏ i : Fin m, f (p.2 i).1)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      congr 1
      exact (Finset.sum_coe_sort s f).symm
    · intro g
      simp [e, Fin.prod_univ_succ]

private theorem list_sum_ofFn {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- **Section 6 (Kraft–McMillan inequality and maximality criterion)**. -/
theorem section_6_kraft_mcmillan_maximality_thm {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α))) :
    (∑ x ∈ X, ((Fintype.card α : ℚ)⁻¹) ^ x.length) ≤ 1 ∧
    ((∑ x ∈ X, ((Fintype.card α : ℚ)⁻¹) ^ x.length) = 1 →
      IsMaximalCode (X : Set (List α))) := by
  let q := Fintype.card α
  have hq_pos : 0 < q := Fintype.card_pos
  have hqQ_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
  have hqQ_ne : (q : ℚ) ≠ 0 := ne_of_gt hqQ_pos
  -- Prove Kraft–McMillan for any finite code Y over α
  have hkraft : ∀ (Y : Finset (List α)), IsCode (Y : Set (List α)) →
      (∑ x ∈ Y, ((q : ℚ)⁻¹) ^ x.length) ≤ 1 := by
    intro Y hY
    let S : ℚ := ∑ x ∈ Y, ((q : ℚ)⁻¹) ^ x.length
    let M : ℕ := Y.sup List.length
    -- For every m : ℕ, S^m ≤ m * M + 1
    have hpow_le : ∀ m : ℕ, S ^ m ≤ (m * M + 1 : ℚ) := by
      intro m
      rw [sum_pow_eq_sum_pi Y (fun x => ((q : ℚ)⁻¹) ^ x.length) m]
      let flat : (Fin m → Y) → List α := fun g => (List.ofFn (fun i => (g i).1)).flatten
      have hflat_len : ∀ g : Fin m → Y, (flat g).length = ∑ i : Fin m, (g i).1.length := by
        intro g
        simp only [flat, List.length_flatten, List.map_ofFn]
        exact list_sum_ofFn (fun i => (g i).1.length)
      have hflat_le : ∀ g : Fin m → Y, (flat g).length ≤ m * M := by
        intro g
        rw [hflat_len]
        calc ∑ i : Fin m, (g i).1.length
            ≤ ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ => Finset.le_sup (f := List.length) (g i).2
          _ = m * M := by simp
      have hflat_inj : Function.Injective flat := by
        intro g₁ g₂ heq
        have hlist := hY.2 (List.ofFn (fun i => (g₁ i).1)) (List.ofFn (fun i => (g₂ i).1))
          (fun w hw => by
            rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
            exact Finset.mem_coe.mpr (g₁ i).2)
          (fun w hw => by
            rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
            exact Finset.mem_coe.mpr (g₂ i).2)
          heq
        funext i
        have hi := congrArg (fun l : List (List α) => l[i.1]?) hlist
        simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at hi
        exact Subtype.ext hi
      have hprod_eq : ∀ g : Fin m → Y,
          (∏ i : Fin m, ((q : ℚ)⁻¹) ^ (g i).1.length) = ((q : ℚ)⁻¹) ^ (flat g).length := by
        intro g
        rw [hflat_len, Finset.prod_pow_eq_pow_sum]
      simp_rw [hprod_eq]
      -- Group by length k ∈ Finset.range (m * M + 1)
      have hgroup : (∑ g : Fin m → Y, ((q : ℚ)⁻¹) ^ (flat g).length) =
          ∑ k ∈ Finset.range (m * M + 1),
            ∑ g ∈ (Finset.univ : Finset (Fin m → Y)).filter (fun g => (flat g).length = k),
              ((q : ℚ)⁻¹) ^ k := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun g : Fin m → Y => (flat g).length)
          (fun g _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hflat_le g)))]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro g hg
        rw [(Finset.mem_filter.mp hg).2]
      rw [hgroup]
      have hterm_le : ∀ k ∈ Finset.range (m * M + 1),
          (∑ g ∈ (Finset.univ : Finset (Fin m → Y)).filter (fun g => (flat g).length = k),
            ((q : ℚ)⁻¹) ^ k) ≤ 1 := by
        intro k _
        rw [Finset.sum_const, nsmul_eq_mul]
        -- Number of tuples g with (flat g).length = k is ≤ q^k (map injectively into Fin k → α)
        let fiber := (Finset.univ : Finset (Fin m → Y)).filter (fun g => (flat g).length = k)
        let toVec : fiber → (Fin k → α) := fun g i =>
          (flat g.1)[i.1]'(by rw [(Finset.mem_filter.mp g.2).2]; exact i.2)
        have htoVec_inj : Function.Injective toVec := by
          intro g₁ g₂ heq
          apply Subtype.ext
          apply hflat_inj
          apply List.ext_getElem
          · rw [(Finset.mem_filter.mp g₁.2).2, (Finset.mem_filter.mp g₂.2).2]
          · intro j hj₁ hj₂
            have hjk : j < k := by rw [← (Finset.mem_filter.mp g₁.2).2]; exact hj₁
            exact congrFun heq ⟨j, hjk⟩
        have hcard_le : fiber.card ≤ q ^ k := by
          have := Fintype.card_le_of_injective toVec htoVec_inj
          simpa [Fintype.card_coe, q] using this
        have hcardQ : (fiber.card : ℚ) ≤ (q : ℚ) ^ k := by exact_mod_cast hcard_le
        have hinv_nn : (0 : ℚ) ≤ ((q : ℚ)⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr (le_of_lt hqQ_pos)) k
        calc (fiber.card : ℚ) * ((q : ℚ)⁻¹) ^ k
            ≤ ((q : ℚ) ^ k) * ((q : ℚ)⁻¹) ^ k := mul_le_mul_of_nonneg_right hcardQ hinv_nn
          _ = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero k hqQ_ne)]
      calc ∑ k ∈ Finset.range (m * M + 1),
              ∑ g ∈ (Finset.univ : Finset (Fin m → Y)).filter (fun g => (flat g).length = k),
                ((q : ℚ)⁻¹) ^ k
          ≤ ∑ _k ∈ Finset.range (m * M + 1), (1 : ℚ) := Finset.sum_le_sum hterm_le
        _ = (m * M + 1 : ℚ) := by simp
    -- Deduce S ≤ 1 from S^m ≤ m * M + 1 for all m!
    by_contra hgt
    have hS_gt : 1 < S := lt_of_not_ge hgt
    let ε := S - 1
    have hε_pos : 0 < ε := sub_pos.mpr hS_gt
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
    let m : ℕ := Nat.ceil ((2 * (M : ℚ) + 4) / ε ^ 2) + 2
    have hm_ge2 : (2 : ℚ) ≤ (m : ℚ) := by
      have : 2 ≤ m := by omega
      exact_mod_cast this
    have hm1_gt : (2 * (M : ℚ) + 4) / ε ^ 2 < ((m : ℚ) - 1) := by
      have hc : (2 * (M : ℚ) + 4) / ε ^ 2 ≤ (Nat.ceil ((2 * (M : ℚ) + 4) / ε ^ 2) : ℚ) :=
        Nat.le_ceil _
      have hm_eq : (m : ℚ) = (Nat.ceil ((2 * (M : ℚ) + 4) / ε ^ 2) : ℚ) + 2 := by
        simp [m]
      linarith
    have hquad := two_mul_one_add_pow_ge ε (le_of_lt hε_pos) m
    have h1add : 1 + ε = S := by simp [ε]
    rw [h1add] at hquad
    have hbound := hpow_le m
    have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
    have hmul : (2 * (M : ℚ) + 4) < ((m : ℚ) - 1) * ε ^ 2 := (div_lt_iff₀ hε2_pos).mp hm1_gt
    have hmul2 : (m : ℚ) * (2 * (M : ℚ) + 4) < (m : ℚ) * (((m : ℚ) - 1) * ε ^ 2) :=
      mul_lt_mul_of_pos_left hmul hm_pos
    nlinarith
  refine ⟨hkraft X hcode, ?_⟩
  intro hsum1
  refine ⟨hcode, ?_⟩
  intro Y hY hXY
  ext y
  constructor
  · intro hyY
    by_contra hyX
    let X' : Finset (List α) := insert y X
    have hX'_sub : (X' : Set (List α)) ⊆ Y := by
      intro z hz
      simp only [X', Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hyY
      · exact hXY hz
    have hX'_code : IsCode (X' : Set (List α)) :=
      ⟨fun w hw => hY.1 w (hX'_sub hw),
       fun l₁ l₂ hl₁ hl₂ hf => hY.2 l₁ l₂ (fun w hw => hX'_sub (hl₁ w hw))
         (fun w hw => hX'_sub (hl₂ w hw)) hf⟩
    have hle := hkraft X' hX'_code
    have hy_notmem : y ∉ X := fun h => hyX (Finset.mem_coe.mpr h)
    rw [Finset.sum_insert hy_notmem, hsum1] at hle
    have hpos : (0 : ℚ) < ((q : ℚ)⁻¹) ^ y.length :=
      pow_pos (inv_pos.mpr hqQ_pos) y.length
    linarith
  · exact fun hy => hXY hy

/-! ### Section 5: Proper-prefix decoder of a finite maximal prefix code -/

theorem mem_properPrefixesFinset {α : Type*} [DecidableEq α] (X : Finset (List α)) (p : List α) :
    p ∈ properPrefixesFinset X ↔ ∃ x ∈ X, p <+: x ∧ p ≠ x := by
  simp only [properPrefixesFinset, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
    List.mem_range]
  constructor
  · rintro ⟨x, hx, k, hk, rfl⟩
    refine ⟨x, hx, List.take_prefix k x, ?_⟩
    intro heq
    have := congrArg List.length heq
    simp [le_of_lt hk] at this
    omega
  · rintro ⟨x, hx, ⟨t, rfl⟩, hne⟩
    have ht_pos : 0 < t.length := by
      cases t with
      | nil => simp at hne
      | cons _ _ => simp
    refine ⟨p ++ t, hx, p.length, by simp; omega, by simp⟩

theorem IsMaximalPrefixCode.nonempty {α : Type*} [Nonempty α] {X : Set (List α)}
    (hmax : IsMaximalPrefixCode X) : X.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨a⟩ := ‹Nonempty α›
  have hp : IsPrefixCode ({[a]} : Set (List α)) :=
    ⟨by simp, fun u hu v hv _ => by simp at hu hv; rw [hu, hv]⟩
  have heq := hmax.2 {[a]} hp (Set.empty_subset _)
  have : [a] ∈ (∅ : Set (List α)) := heq ▸ Set.mem_singleton [a]
  exact this

theorem nil_mem_properPrefixesFinset {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α))) :
    [] ∈ properPrefixesFinset X := by
  rcases hmax.nonempty with ⟨x, hx⟩
  rw [mem_properPrefixesFinset]
  exact ⟨x, Finset.mem_coe.mp hx, List.nil_prefix, (hmax.1.1 x hx).symm⟩

theorem decoderStep_mem_properPrefixes {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α)))
    {p : List α} (hp : p ∈ properPrefixesFinset X) (a : α) :
    decoderStep X p a ∈ properPrefixesFinset X := by
  simp only [decoderStep]
  split_ifs with hmem
  · exact nil_mem_properPrefixesFinset X hmax
  · rw [mem_properPrefixesFinset] at hp ⊢
    rcases hp with ⟨x, hx, hpx, hpne⟩
    by_contra hnot
    push Not at hnot
    -- Show insert (p ++ [a]) X is a strictly larger prefix code!
    let Y : Set (List α) := insert (p ++ [a]) (X : Set (List α))
    have hY_pref : IsPrefixCode Y := by
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases hw with rfl | hw
        · simp
        · exact hmax.1.1 w hw
      · intro u hu v hv huv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · rfl
        · exact hnot v (Finset.mem_coe.mp hv) huv
        · exfalso
          -- u ∈ X and u <+: p ++ [a]; since u ≠ p ++ [a], u <+: p <+: x, contradicting prefix code!
          have hu_ne : u ≠ p ++ [a] := fun h => hmem (h ▸ Finset.mem_coe.mp hu)
          have hu_pre_p : u <+: p := by
            rcases huv with ⟨t, ht⟩
            cases t using List.reverseRecOn with
            | nil => simp at ht; exact (hu_ne ht).elim
            | append_singleton t' b =>
              rw [← List.append_assoc] at ht
              have := List.append_inj_left' ht rfl
              exact ⟨t', this⟩
          have hu_eq_x : u = x := hmax.1.2 u hu x (Finset.mem_coe.mpr hx) (hu_pre_p.trans hpx)
          subst hu_eq_x
          have hlen1 := hu_pre_p.length_le
          rcases hpx with ⟨t, rfl⟩
          rw [List.length_append] at hlen1
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [ht0] at hpne
        · exact hmax.1.2 u hu v hv huv
    have hYX := hmax.2 Y hY_pref (Set.subset_insert _ _)
    have : p ++ [a] ∈ (X : Set (List α)) := hYX ▸ Set.mem_insert _ _
    exact hmem (Finset.mem_coe.mp this)

theorem decoderEval_nil {α : Type*} [DecidableEq α] (X : Finset (List α)) (p : List α) :
    decoderEval X p [] = p := rfl

theorem decoderEval_cons {α : Type*} [DecidableEq α] (X : Finset (List α)) (p : List α)
    (a : α) (w : List α) :
    decoderEval X p (a :: w) = decoderEval X (decoderStep X p a) w := rfl

theorem decoderEval_append {α : Type*} [DecidableEq α] (X : Finset (List α)) (p w₁ w₂ : List α) :
    decoderEval X p (w₁ ++ w₂) = decoderEval X (decoderEval X p w₁) w₂ :=
  List.foldl_append

theorem decoderEval_mem_properPrefixes {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α)))
    {p : List α} (hp : p ∈ properPrefixesFinset X) (w : List α) :
    decoderEval X p w ∈ properPrefixesFinset X := by
  induction w generalizing p with
  | nil => exact hp
  | cons a w ih =>
    exact ih (decoderStep_mem_properPrefixes X hmax hp a)

theorem decoderImage_subset {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α))) (w : List α) :
    decoderImage X w ⊆ properPrefixesFinset X := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  exact decoderEval_mem_properPrefixes X hmax hp w

theorem decoderImage_append {α : Type*} [DecidableEq α] (X : Finset (List α)) (w₁ w₂ : List α) :
    decoderImage X (w₁ ++ w₂) = (decoderImage X w₁).image (fun p => decoderEval X p w₂) := by
  ext q
  simp only [decoderImage, Finset.mem_image, decoderEval_append]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨decoderEval X p w₁, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

theorem decoderImage_card_le_left {α : Type*} [DecidableEq α] (X : Finset (List α)) (w₁ w₂ : List α) :
    (decoderImage X (w₁ ++ w₂)).card ≤ (decoderImage X w₁).card := by
  rw [decoderImage_append]
  exact Finset.card_image_le

theorem decoderImage_card_le_right {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α))) (w₁ w₂ : List α) :
    (decoderImage X (w₁ ++ w₂)).card ≤ (decoderImage X w₂).card := by
  rw [decoderImage_append]
  have hsub : (decoderImage X w₁).image (fun p => decoderEval X p w₂) ⊆ decoderImage X w₂ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    exact Finset.mem_image.mpr ⟨r, decoderImage_subset X hmax w₁ hr, rfl⟩
  exact Finset.card_le_card hsub

/-- Reading a proper prefix `p` of a codeword from `[]` lands at `p`. -/
theorem decoderEval_nil_properPrefix {α : Type*} [DecidableEq α]
    (X : Finset (List α)) (hpref : IsPrefixCode (X : Set (List α)))
    {x : List α} (hx : x ∈ X) :
    ∀ k < x.length, decoderEval X [] (x.take k) = x.take k := by
  intro k
  induction k with
  | zero => intro _; simp [decoderEval]
  | succ k ih =>
    intro hk
    have hk' : k < x.length := by omega
    rw [List.take_succ_eq_append_getElem hk', decoderEval_append, ih hk']
    simp only [decoderEval, List.foldl_cons, List.foldl_nil, decoderStep]
    have hnot : x.take k ++ [x[k]] ∉ X := by
      intro hmem
      have hpre : x.take k ++ [x[k]] <+: x := by
        rw [← List.take_succ_eq_append_getElem hk']
        exact List.take_prefix (k + 1) x
      have heq := hpref.2 _ (Finset.mem_coe.mpr hmem) x (Finset.mem_coe.mpr hx) hpre
      have hlen := congrArg List.length heq
      rw [← List.take_succ_eq_append_getElem hk', List.length_take_of_le (by omega)] at hlen
      omega
    simp only [hnot, ↓reduceIte]

/-- Reading a codeword `x ∈ X` from `[]` returns to `[]`. -/
theorem decoderEval_nil_codeword {α : Type*} [DecidableEq α]
    (X : Finset (List α)) (hpref : IsPrefixCode (X : Set (List α)))
    {x : List α} (hx : x ∈ X) :
    decoderEval X [] x = [] := by
  have hx_ne : x ≠ [] := hpref.1 x (Finset.mem_coe.mpr hx)
  have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx_ne
  have hsplit : x = x.take (x.length - 1) ++ [x[x.length - 1]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := x) (i := x.length - 1) (by omega)
    have hlen : x.length - 1 + 1 = x.length := by omega
    rw [hlen, List.take_length] at this
    exact this
  conv_lhs => rw [hsplit]
  rw [decoderEval_append, decoderEval_nil_properPrefix X hpref hx (x.length - 1) (by omega)]
  simp only [decoderEval, List.foldl_cons, List.foldl_nil, decoderStep, ← hsplit, hx, ↓reduceIte]

/-- For a prefix code `X`, `decoderEval X [] w = [] ↔ w ∈ starSet X`. -/
theorem decoderEval_nil_eq_nil_iff {α : Type*} [DecidableEq α]
    (X : Finset (List α)) (hpref : IsPrefixCode (X : Set (List α))) (w : List α) :
    decoderEval X [] w = [] ↔ w ∈ starSet (X : Set (List α)) := by
  constructor
  · -- Strong induction on |w|; track prefix p = [] and split at first return to []!
    have hgen : ∀ (n : ℕ) (p w : List α), w.length = n →
        decoderEval X p w = [] →
        (p = [] → w ∈ starSet (X : Set (List α))) ∧
        (p ≠ [] → ∃ u v, w = u ++ v ∧ p ++ u ∈ X ∧ v ∈ starSet (X : Set (List α))) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro p w hlen heval
        cases w with
        | nil =>
          simp only [decoderEval_nil] at heval
          exact ⟨fun _ => nil_mem_starSet _, fun hp => (hp heval).elim⟩
        | cons a w' =>
          simp only [decoderEval_cons, decoderStep] at heval
          split_ifs at heval with hmem
          · have hw'_star : w' ∈ starSet (X : Set (List α)) :=
              (ih w'.length (by simp [← hlen]) [] w' rfl heval).1 rfl
            constructor
            · rintro rfl
              simpa using append_mem_starSet (mem_starSet_of_mem (Finset.mem_coe.mpr hmem)) hw'_star
            · intro _
              exact ⟨[a], w', rfl, hmem, hw'_star⟩
          · have hrec := (ih w'.length (by simp [← hlen]) (p ++ [a]) w' rfl heval).2 (by simp)
            rcases hrec with ⟨u, v, rfl, hpu, hv⟩
            constructor
            · rintro rfl
              simp only [List.nil_append] at hpu
              have hcons : a :: (u ++ v) = (a :: u) ++ v := rfl
              rw [hcons]
              exact append_mem_starSet (mem_starSet_of_mem (Finset.mem_coe.mpr hpu)) hv
            · intro _
              exact ⟨a :: u, v, rfl, by simpa [List.append_assoc] using hpu, hv⟩
    exact fun h => (hgen w.length [] w rfl h).1 rfl
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatten_cons, decoderEval_append]
      rw [decoderEval_nil_codeword X hpref (Finset.mem_coe.mp (hl x (by simp)))]
      exact ih (fun u hu => hl u (by simp [hu]))

/-- Every proper prefix `p` has a suffix `s` returning to `[]` (`p ++ s ∈ X`). -/
theorem decoder_exists_return {α : Type*} [DecidableEq α]
    (X : Finset (List α)) (hpref : IsPrefixCode (X : Set (List α)))
    {p : List α} (hp : p ∈ properPrefixesFinset X) :
    ∃ s : List α, decoderEval X p s = [] := by
  rcases (mem_properPrefixesFinset X p).mp hp with ⟨x, hx, ⟨s, hs⟩, hne⟩
  have hlen : p.length < x.length := by
    rw [← hs, List.length_append]
    cases s with
    | nil => simp at hs; exact (hne hs).elim
    | cons _ _ => simp
  have htake : x.take p.length = p := by rw [← hs]; simp
  have h1 := decoderEval_nil_codeword X hpref hx
  rw [← hs, decoderEval_append] at h1
  have h2 := decoderEval_nil_properPrefix X hpref hx p.length hlen
  rw [htake] at h2
  exact ⟨s, by rwa [h2] at h1⟩

/-- Every decoder trajectory of length `> M = max_{x ∈ X} |x|` visits `[]` strictly before the end. -/
theorem decoder_hits_nil_le {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α)))
    {p : List α} (hp : p ∈ properPrefixesFinset X) {w : List α}
    (hw : X.sup List.length < w.length) :
    ∃ t < w.length, decoderEval X p (w.take t) = [] := by
  by_contra hno
  push Not at hno
  -- Induction for k < w.length: (decoderEval X p (w.take k)).length = p.length + k
  have hgrow : ∀ k < w.length, (decoderEval X p (w.take k)).length = p.length + k := by
    intro k
    induction k with
    | zero => intro _; simp [decoderEval]
    | succ k ih =>
      intro hk
      have hstep_ne : decoderEval X p (w.take (k + 1)) ≠ [] := hno (k + 1) hk
      rw [List.take_succ_eq_append_getElem (by omega : k < w.length), decoderEval_append] at hstep_ne ⊢
      simp only [decoderEval, List.foldl_cons, List.foldl_nil, decoderStep] at hstep_ne ⊢
      split_ifs at hstep_ne ⊢ with hmem
      · exact (hstep_ne rfl).elim
      · rw [List.length_append]
        have hih := ih (by omega)
        change (decoderEval X p (w.take k)).length + [w[k]].length = p.length + (k + 1)
        rw [hih]; simp; omega
  have hlast_lt : w.length - 1 < w.length := by omega
  have hmem := decoderEval_mem_properPrefixes X hmax hp (w.take (w.length - 1))
  rcases (mem_properPrefixesFinset X _).mp hmem with ⟨x, hx, hpre, hne⟩
  have hlt_x : (decoderEval X p (w.take (w.length - 1))).length < x.length := by
    rcases hpre with ⟨t, rfl⟩
    cases t with
    | nil => simp at hne
    | cons _ _ => simp
  have hx_le : x.length ≤ X.sup List.length := Finset.le_sup (f := List.length) hx
  have hlen := hgrow (w.length - 1) hlast_lt
  omega

/-- Minimum images exist for any finite maximal prefix code `X`. -/
theorem exists_isMinImage {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (_hmax : IsMaximalPrefixCode (X : Set (List α))) :
    ∃ I : Finset (List α), IsMinImage X I := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List α, (decoderImage X w).card = n := ⟨_, [], rfl⟩
  let d := Nat.find hex
  rcases Nat.find_spec hex with ⟨w, hw⟩
  refine ⟨decoderImage X w, ⟨w, rfl⟩, fun w' => ?_⟩
  rw [hw]
  exact Nat.find_min' hex ⟨w', rfl⟩

/-- Any two minimum images of the proper-prefix decoder have permutation-isomorphic groups `G(X)`. -/
theorem isPermIso_minImages {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α)))
    {I J : Finset (List α)} (hI : IsMinImage X I) (hJ : IsMinImage X J) :
    IsPermIso {σ : Equiv.Perm I | IsDecoderPerm X I σ}
              {σ : Equiv.Perm J | IsDecoderPerm X J σ} := by
  rcases hI.1 with ⟨wI, rfl⟩
  rcases hJ.1 with ⟨wJ, rfl⟩
  -- wJ maps decoderImage X wI bijectively onto decoderImage X wJ!
  have hcard_eq : (decoderImage X wI).card = (decoderImage X wJ).card :=
    le_antisymm (hI.2 wJ) (hJ.2 wI)
  have himg_IJ : (decoderImage X wI).image (fun p => decoderEval X p wJ) = decoderImage X wJ := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p, decoderImage_subset X hmax wI hp, rfl⟩
    · rw [← decoderImage_append]
      exact hJ.2 (wI ++ wJ)
  have himg_JI : (decoderImage X wJ).image (fun p => decoderEval X p wI) = decoderImage X wI := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p, decoderImage_subset X hmax wJ hp, rfl⟩
    · rw [← decoderImage_append]
      exact hI.2 (wJ ++ wI)
  have hf_inj : Set.InjOn (fun p => decoderEval X p wJ) (decoderImage X wI : Set (List α)) :=
    Finset.injOn_of_card_image_eq (by rw [himg_IJ, hcard_eq])
  have hg_inj : Set.InjOn (fun p => decoderEval X p wI) (decoderImage X wJ : Set (List α)) :=
    Finset.injOn_of_card_image_eq (by rw [himg_JI, hcard_eq])
  let f : decoderImage X wI → decoderImage X wJ := fun p =>
    ⟨decoderEval X p.1 wJ, by rw [← himg_IJ]; exact Finset.mem_image_of_mem _ p.2⟩
  let g : decoderImage X wJ → decoderImage X wI := fun q =>
    ⟨decoderEval X q.1 wI, by rw [← himg_JI]; exact Finset.mem_image_of_mem _ q.2⟩
  have hf_bi : Function.Bijective f := by
    have hinj : Function.Injective f := fun p₁ p₂ h =>
      Subtype.ext (hf_inj p₁.2 p₂.2 (congrArg Subtype.val h))
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard_eq]⟩
  have hg_bi : Function.Bijective g := by
    have hinj : Function.Injective g := fun p₁ p₂ h =>
      Subtype.ext (hg_inj p₁.2 p₂.2 (congrArg Subtype.val h))
    exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard_eq]⟩
  let ψ : decoderImage X wI ≃ decoderImage X wJ := Equiv.ofBijective f hf_bi
  -- Find a word wInv inducing ψ.symm on decoderImage X wJ:
  -- g ∘ f is a permutation of finite decoderImage X wI, so (g ∘ f)^m = id for some m ≥ 1!
  let gf : Equiv.Perm (decoderImage X wI) := (Equiv.ofBijective f hf_bi).trans (Equiv.ofBijective g hg_bi)
  have hord_pos : 0 < orderOf gf := orderOf_pos gf
  let m := orderOf gf
  let wInv := wI ++ wordPow (wJ ++ wI) (m - 1)
  have hwInv_act : ∀ q : decoderImage X wJ, decoderEval X q.1 wInv = (ψ.symm q).1 := by
    intro q
    have hgf_pow : ∀ k : ℕ, ∀ p : decoderImage X wI,
        decoderEval X p.1 (wordPow (wJ ++ wI) k) = ((gf ^ k) p).1 := by
      intro k
      induction k with
      | zero => intro p; simp [wordPow, decoderEval]
      | succ k ih =>
        intro p
        rw [wordPow_succ, decoderEval_append, decoderEval_append]
        have hstep : decoderEval X (decoderEval X p.1 wJ) wI = (gf p).1 := rfl
        rw [hstep, ih (gf p), pow_succ]
        rfl
    have hq_eval : decoderEval X q.1 wInv = ((gf ^ (m - 1)) (g q)).1 := by
      simp only [wInv, decoderEval_append]
      exact hgf_pow (m - 1) (g q)
    rw [hq_eval]
    have hpow_m : gf ^ m = 1 := pow_orderOf_eq_one gf
    have hgf_q : (gf ^ (m - 1)) (g q) = ψ.symm q := by
      apply ψ.injective
      apply g |> fun _ => (Equiv.ofBijective g hg_bi).injective
      change gf ((gf ^ (m - 1)) (g q)) = gf (ψ.symm q)
      have hL : gf ((gf ^ (m - 1)) (g q)) = (gf ^ m) (g q) := by
        have : m = (m - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ']
        rfl
      rw [hL, hpow_m]
      change g q = g (ψ (ψ.symm q))
      rw [Equiv.apply_symm_apply]
    rw [hgf_q]
  refine ⟨ψ, fun σ => ?_⟩
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨wInv ++ w ++ wJ, fun q => ?_⟩
    rw [decoderEval_append, decoderEval_append, hwInv_act q, hw (ψ.symm q)]
    rfl
  · rintro ⟨w, hw⟩
    refine ⟨wJ ++ w ++ wInv, fun p => ?_⟩
    rw [decoderEval_append X _ (wJ ++ w) wInv, decoderEval_append X _ wJ w]
    have hpJ : decoderEval X p.1 wJ = (ψ p).1 := rfl
    rw [hpJ, hw (ψ p), hwInv_act]
    simp [Equiv.permCongr_apply]

/-! ### Section 5.1: Relation-rank monotonicity, Suschkewitsch isomorphism, and flower-decoder match -/

theorem HasUnambigFactorization.extend {α Q : Type*} {A : LetterAutomaton α Q} {X : Set (List α)}
    (htrim : IsTrimUnambiguousFor A X) {w : List α} {r : ℕ}
    (hfac : HasUnambigFactorization (pathRel A w) r) (u v : List α) :
    HasUnambigFactorization (pathRel A (u ++ w ++ v)) r := by
  rcases hfac with ⟨P, S, hPS⟩
  refine ⟨fun p i => ∃ p', pathRel A u p p' ∧ P p' i,
          fun i q => ∃ q', S i q' ∧ pathRel A v q' q, ?_⟩
  intro p q
  constructor
  · constructor
    · intro hpq
      rcases hpq.split with ⟨q', h1, h3⟩
      rcases h1.split with ⟨p', h1', h2'⟩
      rcases (hPS p' q').1.mp h2' with ⟨i, hP, hS⟩
      exact ⟨i, ⟨p', h1', hP⟩, ⟨q', hS, h3⟩⟩
    · rintro ⟨i, ⟨p', h1, hP⟩, ⟨q', hS, h3⟩⟩
      exact (h1.append ((hPS p' q').1.mpr ⟨i, hP, hS⟩)).append h3
  · rintro i j ⟨p₁, hu₁, hP₁⟩ ⟨q₁, hS₁, hv₁⟩ ⟨p₂, hu₂, hP₂⟩ ⟨q₂, hS₂, hv₂⟩
    have hw₁ : HasPath A p₁ w q₁ := (hPS p₁ q₁).1.mpr ⟨i, hP₁, hS₁⟩
    have hw₂ : HasPath A p₂ w q₂ := (hPS p₂ q₂).1.mpr ⟨j, hP₂, hS₂⟩
    have hp_eq : p₁ = p₂ :=
      htrim.split_unique hu₁ (hw₁.append hv₁) hu₂ (hw₂.append hv₂)
    subst hp_eq
    have hq_eq : q₁ = q₂ :=
      htrim.split_unique (hu₁.append hw₁) hv₁ (hu₂.append hw₂) hv₂
    subst hq_eq
    exact (hPS p₁ q₁).2 i j hP₁ hS₁ hP₂ hS₂

/-- In any finite semigroup (monoid of endomorphisms / relations), every element has an
idempotent positive power. -/
theorem exists_idempotent_pow_finite {S : Type*} [Finite S] (mul : S → S → S)
    (hmul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (x : S) :
    let pow : ℕ → S := fun k => Nat.rec x (fun _ acc => mul acc x) k
    ∃ k : ℕ, mul (pow k) (pow k) = pow k := by
  intro pow
  have hpow_add : ∀ a b : ℕ, mul (pow a) (pow b) = pow (a + b + 1) := by
    intro a b
    induction b with
    | zero => rfl
    | succ b ih =>
      change mul (pow a) (mul (pow b) x) = mul (pow (a + b + 1)) x
      rw [← hmul_assoc, ih]
  rcases Finite.exists_ne_map_eq_of_infinite pow with ⟨i, j, hij_ne, hEq⟩
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  let d := j - i
  have hd_pos : 0 < d := by omega
  -- For all n ≥ i, pow (n + d) = pow n
  have hper : ∀ n ≥ i, pow (n + d) = pow n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero =>
      have : i + 0 + d = j := by omega
      rw [this, ← hEq]; simp
    | succ m ih =>
      have h1 : i + (m + 1) + d = (i + m + d) + 1 := by omega
      have h2 : i + (m + 1) = (i + m) + 1 := by omega
      rw [h1, h2]
      change mul (pow (i + m + d)) x = mul (pow (i + m)) x
      rw [ih (by omega)]
  have hper_mul : ∀ q n, i ≤ n → pow (n + q * d) = pow n := by
    intro q
    induction q with
    | zero => intro n _; simp
    | succ q ih =>
      intro n hn
      have : n + (q + 1) * d = (n + q * d) + d := by ring
      rw [this, hper _ (by omega), ih n hn]
  -- Pick m ≥ 1 with m * d ≥ i + 1; then k = m * d - 1 satisfies k + k + 1 = k + m * d, so pow k is idempotent!
  let m := i + 1
  have hmd : i + 1 ≤ m * d := Nat.le_mul_of_pos_right m hd_pos
  let k := m * d - 1
  refine ⟨k, ?_⟩
  rw [hpow_add]
  have hk_add : k + k + 1 = k + m * d := by omega
  rw [hk_add]
  exact hper_mul m k (by omega)

/-- Any two minimum-rank idempotents of a trim unambiguous automaton for `X*` have
permutation-isomorphic local groups `G_{e₁} ≅ G_{e₂}`. -/
theorem isPermIso_minRankIdempotents {α Q : Type*}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (A : LetterAutomaton α Q) (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    {e₁ e₂ : Q → Q → Prop} (h₁ : IsMinRankIdempotent A e₁) (h₂ : IsMinRankIdempotent A e₂) :
    IsPermIso {σ : Equiv.Perm (fixSet e₁) | IsLocalPerm A e₁ σ}
              {σ : Equiv.Perm (fixSet e₂) | IsLocalPerm A e₂ σ} := by
  classical
  have : Finite Q := htrim.finite_states X hcode
  let _ : Fintype Q := Fintype.ofFinite Q
  have : Finite (Q → Q → Prop) := Finite.of_fintype _
  have hfin₁ : (fixSet e₁).Finite := Set.toFinite _
  have hfin₂ : (fixSet e₂).Finite := Set.toFinite _
  -- Helper: any idempotent f in e M e with |Fix(e)| ≤ |Fix(f)| equals e!
  have hidem_eq_of_in_eMe : ∀ (e f : Q → Q → Prop),
      IsMinRankIdempotent A e → IsIdempotent A f →
      relComp e f = f → relComp f e = f → f = e := by
    intro e f he hf hef hfe
    have hsub : fixSet f ⊆ fixSet e := by
      intro q hqf
      have h1 : relComp e f q q := hef.symm ▸ hqf
      rcases h1 with ⟨r, hqr, hrq⟩
      rcases IsIdempotent.exists_fix_factor he.1.2 hqr with ⟨s, hs, hqs, hsr⟩
      have hfsq : f s q := hef ▸ ⟨r, hsr, hrq⟩
      have hfqs : f q s := hfe ▸ ⟨q, hqf, hqs⟩
      have hfss : f s s := hf.2 ▸ ⟨q, hfsq, hfqs⟩
      have hqs_eq : q = s := hf.fix_eq_of_rel htrim hqf hfss hfqs
      rwa [hqs_eq]
    rcases hf.1 with ⟨wf, hwf⟩
    have hge : (fixSet e).ncard ≤ (fixSet f).ncard :=
      he.2 wf (fixSet f).ncard
        (by rw [hwf]; exact (hf.unambig_factorization X hcode htrim).1)
    have hfix_eq : fixSet f = fixSet e :=
      Set.eq_of_subset_of_ncard_le hsub hge (Set.toFinite _)
    -- Now both f and e lie in e M e and agree on Fix(e) (both are Eq on Fix(e))!
    have hfactor : ∀ h : Q → Q → Prop, relComp e h = h → relComp h e = h →
        ∀ p q : Q, h p q ↔ ∃ s ∈ fixSet e, ∃ t ∈ fixSet e, e p s ∧ h s t ∧ e t q := by
      intro h heh hhe p q
      constructor
      · intro hpq
        rcases (heh.symm ▸ hpq : relComp e h p q) with ⟨r₁, hpr₁, hr₁q⟩
        rcases IsIdempotent.exists_fix_factor he.1.2 hpr₁ with ⟨s, hs, hps, hsr₁⟩
        have hsq : h s q := heh ▸ ⟨r₁, hsr₁, hr₁q⟩
        rcases (hhe.symm ▸ hsq : relComp h e s q) with ⟨r₂, hsr₂, hr₂q⟩
        rcases IsIdempotent.exists_fix_factor he.1.2 hr₂q with ⟨t, ht, hr₂t, htq⟩
        exact ⟨s, hs, t, ht, hps, hhe ▸ ⟨r₂, hsr₂, hr₂t⟩, htq⟩
      · rintro ⟨s, _, t, _, hps, hst, htq⟩
        exact hhe ▸ ⟨t, heh ▸ ⟨s, hps, hst⟩, htq⟩
    funext p q
    rw [hfactor f hef hfe p q, hfactor e he.1.2 he.1.2 p q]
    apply propext
    constructor
    · rintro ⟨s, hs, t, ht, hps, hst, htq⟩
      have hs' : s ∈ fixSet f := hfix_eq.symm ▸ hs
      have ht' : t ∈ fixSet f := hfix_eq.symm ▸ ht
      have hst_eq : s = t := hf.fix_eq_of_rel htrim hs' ht' hst
      subst hst_eq
      exact ⟨s, hs, s, hs, hps, hs, htq⟩
    · rintro ⟨s, hs, t, ht, hps, hst, htq⟩
      have hst_eq : s = t := he.1.fix_eq_of_rel htrim hs ht hst
      subst hst_eq
      have hs' : f s s := by change s ∈ fixSet f; rwa [hfix_eq]
      exact ⟨s, hs, s, hs, hps, hs', htq⟩
  -- Take an idempotent power f = (e₁ ∘ e₂ ∘ e₁)^(k + 1)
  let x := relComp (relComp e₁ e₂) e₁
  have hx_inM : InTransitionMonoid A x := (h₁.1.1.comp h₂.1.1).comp h₁.1.1
  have hx_left : relComp e₁ x = x := by
    simp only [x, ← relComp_assoc, h₁.1.2]
  have hx_right : relComp x e₁ = x := by
    simp only [x, relComp_assoc, h₁.1.2]
  let powx : ℕ → (Q → Q → Prop) := fun k => Nat.rec x (fun _ acc => relComp acc x) k
  have hpowx_inM : ∀ k, InTransitionMonoid A (powx k) := by
    intro k; induction k with
    | zero => exact hx_inM
    | succ k ih => exact ih.comp hx_inM
  have hpowx_left : ∀ k, relComp e₁ (powx k) = powx k := by
    intro k; induction k with
    | zero => exact hx_left
    | succ k ih => change relComp e₁ (relComp (powx k) x) = relComp (powx k) x; rw [← relComp_assoc, ih]
  have hpowx_right : ∀ k, relComp (powx k) e₁ = powx k := by
    intro k; induction k with
    | zero => exact hx_right
    | succ k _ => change relComp (relComp (powx k) x) e₁ = relComp (powx k) x; rw [relComp_assoc, hx_right]
  rcases exists_idempotent_pow_finite relComp relComp_assoc x with ⟨k, hk_idem⟩
  have hf_eq_e₁ : powx k = e₁ :=
    hidem_eq_of_in_eMe e₁ (powx k) h₁ ⟨hpowx_inM k, hk_idem⟩ (hpowx_left k) (hpowx_right k)
  -- Build mutual sandwich inverses a ∈ e₁ M e₂, b ∈ e₂ M e₁ with a ∘ b = e₁ and b ∘ a = e₂!
  let a := relComp e₁ e₂
  let b := match k with
    | 0 => relComp e₂ e₁
    | k' + 1 => relComp (relComp e₂ e₁) (powx k')
  have ha_inM : InTransitionMonoid A a := h₁.1.1.comp h₂.1.1
  have hb_inM : InTransitionMonoid A b := by
    cases k with
    | zero => exact h₂.1.1.comp h₁.1.1
    | succ k' => exact (h₂.1.1.comp h₁.1.1).comp (hpowx_inM k')
  have ha_left : relComp e₁ a = a := by simp only [a, ← relComp_assoc, h₁.1.2]
  have ha_right : relComp a e₂ = a := by simp only [a, relComp_assoc, h₂.1.2]
  have hb_left : relComp e₂ b = b := by
    cases k with
    | zero => simp only [b, ← relComp_assoc, h₂.1.2]
    | succ k' => simp only [b, ← relComp_assoc, h₂.1.2]
  have hb_right : relComp b e₁ = b := by
    cases k with
    | zero => simp only [b, relComp_assoc, h₁.1.2]
    | succ k' => simp only [b, relComp_assoc, hpowx_right k']
  have hab : relComp a b = e₁ := by
    cases k with
    | zero =>
      change relComp (relComp e₁ e₂) (relComp e₂ e₁) = e₁
      rw [relComp_assoc, ← relComp_assoc e₂ e₂ e₁, h₂.1.2, ← relComp_assoc]
      exact hf_eq_e₁
    | succ k' =>
      -- Note: powx (k' + 1) = relComp x (powx k')! Prove relComp x (powx m) = relComp (powx m) x
      have hcomm_x : ∀ m, relComp x (powx m) = relComp (powx m) x := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          change relComp x (relComp (powx m) x) = relComp (relComp (powx m) x) x
          rw [← relComp_assoc, ih]
      change relComp (relComp e₁ e₂) (relComp (relComp e₂ e₁) (powx k')) = e₁
      have h1221 : relComp (relComp e₁ e₂) (relComp e₂ e₁) = x := by
        rw [← relComp_assoc, relComp_assoc e₁ e₂ e₂, h₂.1.2]
      rw [← relComp_assoc, h1221, hcomm_x k']
      exact hf_eq_e₁
  have hba_idem : relComp (relComp b a) (relComp b a) = relComp b a := by
    rw [relComp_assoc, ← relComp_assoc a b a, hab, ha_left]
  have hba : relComp b a = e₂ :=
    hidem_eq_of_in_eMe e₂ (relComp b a) h₂ ⟨hb_inM.comp ha_inM, hba_idem⟩
      (by rw [← relComp_assoc, hb_left]) (by rw [relComp_assoc, ha_right])
  -- Construct bijection ψ : fixSet e₁ ≃ fixSet e₂ from a and b!
  have hex_a : ∀ p : fixSet e₁, ∃ q : fixSet e₂, a p.1 q.1 := by
    intro p
    rcases (relEq_apply hab).mpr p.2 with ⟨r, hpr, _⟩
    rcases (relEq_apply ha_right).mpr hpr with ⟨u, hpu, hur⟩
    rcases IsIdempotent.exists_fix_factor h₂.1.2 hur with ⟨q, hq, huq, _⟩
    exact ⟨⟨q, hq⟩, (relEq_apply ha_right).mp ⟨u, hpu, huq⟩⟩
  have hex_b : ∀ q : fixSet e₂, ∃ p : fixSet e₁, b q.1 p.1 := by
    intro q
    rcases (relEq_apply hba).mpr q.2 with ⟨r, hqr, _⟩
    rcases (relEq_apply hb_right).mpr hqr with ⟨u, hqu, hur⟩
    rcases IsIdempotent.exists_fix_factor h₁.1.2 hur with ⟨p, hp, hup, _⟩
    exact ⟨⟨p, hp⟩, (relEq_apply hb_right).mp ⟨u, hqu, hup⟩⟩
  choose f hf using hex_a
  choose g hg using hex_b
  have hgf : ∀ p : fixSet e₁, g (f p) = p := by
    intro p
    have hrel : e₁ p.1 (g (f p)).1 := (relEq_apply hab).mp ⟨(f p).1, hf p, hg (f p)⟩
    exact (Subtype.ext (h₁.1.fix_eq_of_rel htrim p.2 (g (f p)).2 hrel)).symm
  have hfg : ∀ q : fixSet e₂, f (g q) = q := by
    intro q
    have hrel : e₂ q.1 (f (g q)).1 := (relEq_apply hba).mp ⟨(g q).1, hg q, hf (g q)⟩
    exact (Subtype.ext (h₂.1.fix_eq_of_rel htrim q.2 (f (g q)).2 hrel)).symm
  let ψ : fixSet e₁ ≃ fixSet e₂ := ⟨f, g, hgf, hfg⟩
  have ha_iff : ∀ (p : fixSet e₁) (q : fixSet e₂), a p.1 q.1 ↔ q = ψ p := by
    intro p q
    constructor
    · intro hpq
      have hrel : e₂ (ψ p).1 q.1 := (relEq_apply hba).mp ⟨p.1, hg (ψ p) |> fun h => by
        have he1 : e₁ p.1 (g (ψ p)).1 := (relEq_apply hab).mp ⟨(ψ p).1, hf p, h⟩
        have hpeq := h₁.1.fix_eq_of_rel htrim p.2 (g (ψ p)).2 he1
        rwa [← hpeq] at h, hpq⟩
      exact (Subtype.ext (h₂.1.fix_eq_of_rel htrim (ψ p).2 q.2 hrel)).symm
    · rintro rfl; exact hf p
  have hb_iff : ∀ (q : fixSet e₂) (p : fixSet e₁), b q.1 p.1 ↔ p = ψ.symm q := by
    intro q p
    constructor
    · intro hqp
      have hrel : e₁ (ψ.symm q).1 p.1 := (relEq_apply hab).mp ⟨q.1, hf (ψ.symm q) |> fun h => by
        have he2 : e₂ q.1 (f (ψ.symm q)).1 := (relEq_apply hba).mp ⟨(ψ.symm q).1, hg q, h⟩
        have hqeq := h₂.1.fix_eq_of_rel htrim q.2 (f (ψ.symm q)).2 he2
        rwa [← hqeq] at h, hqp⟩
      exact (Subtype.ext (h₁.1.fix_eq_of_rel htrim (ψ.symm q).2 p.2 hrel)).symm
    · rintro rfl; exact hg q
  refine ⟨ψ, fun σ => ?_⟩
  constructor
  · rintro ⟨h, ⟨hm, heh, hhe, h', hm', heh', hhe', hhh', hh'h⟩, hσ⟩
    let k := relComp (relComp b h) a
    let k' := relComp (relComp b h') a
    have hk_inH : InHClass A e₂ k := by
      refine ⟨(hb_inM.comp hm).comp ha_inM, ?_, ?_, k', (hb_inM.comp hm').comp ha_inM, ?_, ?_, ?_, ?_⟩
      · simp only [k, ← relComp_assoc, hb_left]
      · simp only [k, relComp_assoc, ha_right]
      · simp only [k', ← relComp_assoc, hb_left]
      · simp only [k', relComp_assoc, ha_right]
      · simp only [k, k', relComp_assoc, ← relComp_assoc a b _, hab, ← relComp_assoc h e₁ _,
          hhe, ← relComp_assoc h h' _, hhh', ha_left, hba]
      · simp only [k, k', relComp_assoc, ← relComp_assoc a b _, hab, ← relComp_assoc h' e₁ _,
          hhe', ← relComp_assoc h' h _, hh'h, ha_left, hba]
    refine ⟨k, hk_inH, fun p q => ?_⟩
    constructor
    · rintro ⟨r, ⟨s, hps, hsr⟩, hrq⟩
      -- Factor through fixSet e₁ using h ∈ e₁ M e₁
      rcases (heh.symm ▸ hsr : relComp e₁ h s r) with ⟨u₁, hsu₁, hu₁r⟩
      rcases IsIdempotent.exists_fix_factor h₁.1.2 hsu₁ with ⟨s₁, hs₁, hss₁, hs₁u₁⟩
      have hbs₁ : b p.1 s₁ := hb_right ▸ ⟨s, hps, hss₁⟩
      have hs₁_eq : (⟨s₁, hs₁⟩ : fixSet e₁) = ψ.symm p := (hb_iff p ⟨s₁, hs₁⟩).mp hbs₁
      have hs₁r : h s₁ r := heh ▸ ⟨u₁, hs₁u₁, hu₁r⟩
      rcases (hhe.symm ▸ hs₁r : relComp h e₁ s₁ r) with ⟨u₂, hs₁u₂, hu₂r⟩
      rcases IsIdempotent.exists_fix_factor h₁.1.2 hu₂r with ⟨t₁, ht₁, hu₂t₁, ht₁r⟩
      have hs₁t₁ : h s₁ t₁ := hhe ▸ ⟨u₂, hs₁u₂, hu₂t₁⟩
      have ht₁q : a t₁ q.1 := ha_left ▸ ⟨r, ht₁r, hrq⟩
      have ht₁_eq : (⟨t₁, ht₁⟩ : fixSet e₁) = σ ⟨s₁, hs₁⟩ := (hσ ⟨s₁, hs₁⟩ ⟨t₁, ht₁⟩).mp hs₁t₁
      have hq_eq : q = ψ ⟨t₁, ht₁⟩ := (ha_iff ⟨t₁, ht₁⟩ q).mp ht₁q
      rw [hq_eq, ht₁_eq, hs₁_eq]
      rfl
    · rintro rfl
      refine ⟨(σ (ψ.symm p)).1, ⟨(ψ.symm p).1, (hb_iff p (ψ.symm p)).mpr rfl,
        (hσ (ψ.symm p) (σ (ψ.symm p))).mpr rfl⟩, ?_⟩
      exact (ha_iff (σ (ψ.symm p)) (ψ (σ (ψ.symm p)))).mpr rfl
  · rintro ⟨k, ⟨hm, hek, hke, k', hm', hek', hke', kkk', kk'k⟩, hτ⟩
    let h := relComp (relComp a k) b
    let h' := relComp (relComp a k') b
    have hh_inH : InHClass A e₁ h := by
      refine ⟨(ha_inM.comp hm).comp hb_inM, ?_, ?_, h', (ha_inM.comp hm').comp hb_inM, ?_, ?_, ?_, ?_⟩
      · simp only [h, ← relComp_assoc, ha_left]
      · simp only [h, relComp_assoc, hb_right]
      · simp only [h', ← relComp_assoc, ha_left]
      · simp only [h', relComp_assoc, hb_right]
      · simp only [h, h', relComp_assoc, ← relComp_assoc b a _, hba, ← relComp_assoc k e₂ _,
          hke, ← relComp_assoc k k' _, kkk', hb_left, hab]
      · simp only [h, h', relComp_assoc, ← relComp_assoc b a _, hba, ← relComp_assoc k' e₂ _,
          hke', ← relComp_assoc k' k _, kk'k, hb_left, hab]
    refine ⟨h, hh_inH, fun p q => ?_⟩
    constructor
    · rintro ⟨r, ⟨s, hps, hsr⟩, hrq⟩
      rcases (hek.symm ▸ hsr : relComp e₂ k s r) with ⟨u₁, hsu₁, hu₁r⟩
      rcases IsIdempotent.exists_fix_factor h₂.1.2 hsu₁ with ⟨s₂, hs₂, hss₂, hs₂u₁⟩
      have has₂ : a p.1 s₂ := ha_right ▸ ⟨s, hps, hss₂⟩
      have hs₂_eq : (⟨s₂, hs₂⟩ : fixSet e₂) = ψ p := (ha_iff p ⟨s₂, hs₂⟩).mp has₂
      have hs₂r : k s₂ r := hek ▸ ⟨u₁, hs₂u₁, hu₁r⟩
      rcases (hke.symm ▸ hs₂r : relComp k e₂ s₂ r) with ⟨u₂, hs₂u₂, hu₂r⟩
      rcases IsIdempotent.exists_fix_factor h₂.1.2 hu₂r with ⟨t₂, ht₂, hu₂t₂, ht₂r⟩
      have hs₂t₂ : k s₂ t₂ := hke ▸ ⟨u₂, hs₂u₂, hu₂t₂⟩
      have ht₂q : b t₂ q.1 := hb_left ▸ ⟨r, ht₂r, hrq⟩
      have ht₂_eq : (⟨t₂, ht₂⟩ : fixSet e₂) = (ψ.permCongr σ) ⟨s₂, hs₂⟩ :=
        (hτ ⟨s₂, hs₂⟩ ⟨t₂, ht₂⟩).mp hs₂t₂
      have hq_eq : q = ψ.symm ⟨t₂, ht₂⟩ := (hb_iff ⟨t₂, ht₂⟩ q).mp ht₂q
      rw [hq_eq, ht₂_eq, hs₂_eq]
      simp [Equiv.permCongr_apply]
    · rintro rfl
      refine ⟨(ψ (σ p)).1, ⟨(ψ p).1, (ha_iff p (ψ p)).mpr rfl, ?_⟩,
        (hb_iff (ψ (σ p)) (σ p)).mpr (by simp)⟩
      exact (hτ (ψ p) (ψ (σ p))).mpr (by simp [Equiv.permCongr_apply])

/-- Projection from flower automaton states to proper prefixes of `X`. -/
def flowerProj {α : Type*} {X : Set (List α)} : FlowerState X → List α
  | none => []
  | some ⟨x, k⟩ => x.1.take (k.1 + 1)

theorem flowerProj_mem_properPrefixes {α : Type*} [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α)))
    (q : FlowerState (X : Set (List α))) :
    flowerProj q ∈ properPrefixesFinset X := by
  cases q with
  | none => exact nil_mem_properPrefixesFinset X hmax
  | some y =>
    rcases y with ⟨⟨x, hx⟩, k⟩
    rw [mem_properPrefixesFinset]
    refine ⟨x, Finset.mem_coe.mp hx, List.take_prefix (k.1 + 1) x, ?_⟩
    intro heq
    have hlen := congrArg List.length heq
    simp only [flowerProj] at hlen
    have hk : k.1 < x.length - 1 := k.2
    rw [List.length_take_of_le (by omega)] at hlen
    omega

theorem flowerProj_eq_nil_iff {α : Type*} {X : Set (List α)} (q : FlowerState X) :
    flowerProj q = [] ↔ q = none := by
  cases q with
  | none => simp [flowerProj]
  | some y =>
    rcases y with ⟨⟨x, hx⟩, k⟩
    simp only [flowerProj, reduceCtorEq, iff_false]
    intro h0
    have hlen := congrArg List.length h0
    have hk : k.1 < x.length - 1 := k.2
    rw [List.length_take_of_le (by omega)] at hlen
    simp at hlen

theorem flowerProj_edge {α : Type*} [DecidableEq α]
    (X : Finset (List α)) (hpref : IsPrefixCode (X : Set (List α)))
    {p q : FlowerState (X : Set (List α))} {a : α}
    (hedge : flowerEdge (X : Set (List α)) p a q) :
    decoderStep X (flowerProj p) a = flowerProj q := by
  cases p with
  | none =>
    cases q with
    | none =>
      rcases hedge with ⟨⟨x, hx⟩, hx_eq⟩
      simp only [flowerProj, decoderStep, List.nil_append]
      rw [← hx_eq]
      simp [Finset.mem_coe.mp hx]
    | some y =>
      rcases y with ⟨⟨x, hx⟩, k⟩
      rcases hedge with ⟨hk0, hget0⟩
      simp only [flowerProj, decoderStep, List.nil_append]
      have hk : k.1 < x.length - 1 := k.2
      have h0 : 0 < x.length := by omega
      rw [List.getElem?_eq_getElem h0] at hget0
      injection hget0 with hget0
      have htake1 : x.take (k.1 + 1) = [a] := by
        rw [hk0, ← hget0]
        cases x with
        | nil => simp at h0
        | cons b t => simp
      have hnot : [a] ∉ X := by
        intro hmem
        have hpre : [a] <+: x := by rw [← htake1]; exact List.take_prefix _ x
        have heq := hpref.2 [a] (Finset.mem_coe.mpr hmem) x hx hpre
        have hlen := congrArg List.length heq
        simp at hlen
        omega
      simp [hnot, htake1]
  | some y =>
    rcases y with ⟨⟨x, hx⟩, k⟩
    cases q with
    | none =>
      rcases hedge with ⟨hk2, hget⟩
      have hk2' : k.1 + 2 = x.length := hk2
      have hk1 : k.1 + 1 < x.length := by omega
      rw [List.getElem?_eq_getElem hk1] at hget
      injection hget with hget
      have hcat : x.take (k.1 + 1) ++ [a] = x := by
        rw [← hget, ← List.take_succ_eq_append_getElem hk1, hk2', List.take_length]
      simp only [flowerProj, decoderStep, hcat, Finset.mem_coe.mp hx, ↓reduceIte]
    | some z =>
      rcases z with ⟨⟨x', hx'⟩, m⟩
      rcases hedge with ⟨hx_eq, hm_eq, hget⟩
      have hx_val : x = x' := congrArg Subtype.val hx_eq
      subst hx_val
      have hm : m.1 < x.length - 1 := m.2
      have hk1 : k.1 + 1 < x.length := by omega
      rw [List.getElem?_eq_getElem hk1] at hget
      injection hget with hget
      have hcat : x.take (k.1 + 1) ++ [a] = x.take (m.1 + 1) := by
        rw [hm_eq, ← hget, ← List.take_succ_eq_append_getElem hk1]
      have hnot : x.take (m.1 + 1) ∉ X := by
        intro hmem
        have heq := hpref.2 _ (Finset.mem_coe.mpr hmem) x hx (List.take_prefix _ x)
        have hlen := congrArg List.length heq
        rw [List.length_take_of_le (by omega)] at hlen
        omega
      simp only [flowerProj, decoderStep, hcat, hnot, ↓reduceIte]

theorem flowerProj_hasPath {α : Type*} [DecidableEq α]
    (X : Finset (List α)) (hpref : IsPrefixCode (X : Set (List α)))
    {p q : FlowerState (X : Set (List α))} {w : List α}
    (hp : HasPath (flowerAutomaton (X : Set (List α))) p w q) :
    decoderEval X (flowerProj p) w = flowerProj q := by
  rcases hp with ⟨ps, hpath⟩
  induction w generalizing p ps with
  | nil =>
    rcases hpath with ⟨rfl, _⟩
    rfl
  | cons a w ih =>
    rcases hpath with ⟨r, ps', rfl, hedge, hrest⟩
    rw [decoderEval_cons, flowerProj_edge X hpref hedge]
    exact ih ps' hrest

/-- **Section 5.1 (Flower vs. proper-prefix decoder identification)**. -/
theorem section_5_flower_decoder_identification_thm {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α))) :
    IsTrimUnambiguousFor (flowerAutomaton (X : Set (List α))) (X : Set (List α)) ∧
    (∀ w : List α, ∃ p q, pathRel (flowerAutomaton (X : Set (List α))) w p q) ∧
    (∀ e, IsIdempotent (flowerAutomaton (X : Set (List α))) e →
      HasUnambigFactorization e (fixSet e).ncard ∧
      ∀ r, HasUnambigFactorization e r → (fixSet e).ncard ≤ r) ∧
    (∃ e, IsMinRankIdempotent (flowerAutomaton (X : Set (List α))) e) ∧
    (∃ I, IsMinImage X I) ∧
    (∀ e I,
      IsMinRankIdempotent (flowerAutomaton (X : Set (List α))) e →
      IsMinImage X I →
      IsPermIso
        {σ : Equiv.Perm (fixSet e) | IsLocalPerm (flowerAutomaton (X : Set (List α))) e σ}
        {σ : Equiv.Perm I | IsDecoderPerm X I σ}) := by
  classical
  let A := flowerAutomaton (X : Set (List α))
  have hcode : IsCode (X : Set (List α)) := hmax.1.isCode
  have htrim : IsTrimUnambiguousFor A (X : Set (List α)) :=
    flowerAutomaton_isTrimUnambiguousFor hcode
  have : Finite (FlowerState (X : Set (List α))) := htrim.finite_states X hcode
  -- Part 2: No word induces the empty relation!
  have hnonempty_rel : ∀ w : List α, ∃ p q, pathRel A w p q := by
    intro w
    have hq_mem : decoderEval X [] w ∈ properPrefixesFinset X :=
      decoderEval_mem_properPrefixes X hmax (nil_mem_properPrefixesFinset X hmax) w
    rcases decoder_exists_return X hmax.1 hq_mem with ⟨s, hs⟩
    have hws_star : w ++ s ∈ starSet (X : Set (List α)) :=
      (decoderEval_nil_eq_nil_iff X hmax.1 (w ++ s)).mp (by rw [decoderEval_append, hs])
    have hpath : HasPath A none (w ++ s) none := (htrim.2.1 (w ++ s)).mpr hws_star
    rcases hpath.split with ⟨q, h1, _⟩
    exact ⟨none, q, h1⟩
  -- Part 3: Every idempotent has relation rank |Fix(e)|
  have hidem_rank : ∀ e, IsIdempotent A e →
      HasUnambigFactorization e (fixSet e).ncard ∧
      ∀ r, HasUnambigFactorization e r → (fixSet e).ncard ≤ r := fun e he =>
    he.unambig_factorization X hcode htrim
  -- Build a common minimum-rank idempotent word z of length > M in BOTH monoids!
  have hex_rmin : ∃ r : ℕ, ∃ w : List α, HasUnambigFactorization (pathRel A w) r := by
    have he0 : IsIdempotent A (pathRel A []) := ⟨⟨[], rfl⟩, by rw [pathRel_nil, relComp_eq_left]⟩
    exact ⟨(fixSet (pathRel A [])).ncard, [], (hidem_rank _ he0).1⟩
  let rMin := Nat.find hex_rmin
  rcases Nat.find_spec hex_rmin with ⟨wF, hwF⟩
  rcases exists_isMinImage X hmax with ⟨I₀, hI₀⟩
  rcases hI₀.1 with ⟨wD, hwD⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let w₀ := wF ++ [a₀] ++ wD
  have hw₀_ne : w₀ ≠ [] := by simp [w₀]
  -- Product monoid: (FlowerState → FlowerState → Prop) × (properPrefixesFinset X → properPrefixesFinset X)
  let Qdec := properPrefixesFinset X
  let ProdMon := (FlowerState (X : Set (List α)) → FlowerState (X : Set (List α)) → Prop) × (Qdec → Qdec)
  let pmul : ProdMon → ProdMon → ProdMon := fun x y => (relComp x.1 y.1, y.2 ∘ x.2)
  have hpmul_assoc : ∀ x y z : ProdMon, pmul (pmul x y) z = pmul x (pmul y z) := by
    intro x y z
    apply Prod.ext
    · exact relComp_assoc x.1 y.1 z.1
    · rfl
  let evalP : List α → ProdMon := fun w =>
    (pathRel A w, fun p => ⟨decoderEval X p.1 w, decoderEval_mem_properPrefixes X hmax p.2 w⟩)
  have hevalP_append : ∀ u v : List α, evalP (u ++ v) = pmul (evalP u) (evalP v) := by
    intro u v
    apply Prod.ext
    · exact pathRel_append A u v
    · funext p; apply Subtype.ext; exact decoderEval_append X p.1 u v
  let _ : Fintype (FlowerState (X : Set (List α))) := Fintype.ofFinite _
  have : Finite ProdMon := Finite.of_fintype _
  rcases exists_idempotent_pow_finite pmul hpmul_assoc (evalP w₀) with ⟨k, hk_idem⟩
  -- pow k corresponds to wordPow w₀ (k + 1)
  let powP : ℕ → ProdMon := fun m => Nat.rec (evalP w₀) (fun _ acc => pmul acc (evalP w₀)) m
  have hpow_eq : ∀ m : ℕ, powP m = evalP (wordPow w₀ (m + 1)) := by
    intro m
    induction m with
    | zero => simp [powP, wordPow_one]
    | succ m ih =>
      change pmul (powP m) (evalP w₀) = evalP (wordPow w₀ (m + 1 + 1))
      rw [ih, ← hevalP_append, ← wordPow_succ_right]
  change pmul (powP k) (powP k) = powP k at hk_idem
  rw [hpow_eq k] at hk_idem
  let z₀ := wordPow w₀ (k + 1)
  have hz₀_idem : pmul (evalP z₀) (evalP z₀) = evalP z₀ := hk_idem
  have hz₀_pos : 0 < z₀.length := by
    rw [wordPow_length]
    have : 0 < w₀.length := List.length_pos_of_ne_nil hw₀_ne
    nlinarith
  let M := X.sup List.length
  let z := wordPow z₀ (M + 1)
  have hz_len : M < z.length := by
    rw [wordPow_length]; nlinarith
  have hz_eval : evalP z = evalP z₀ := by
    have hpow_z₀ : ∀ m : ℕ, 1 ≤ m → evalP (wordPow z₀ m) = evalP z₀ := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ m ih =>
        intro _
        cases m with
        | zero => simp [wordPow_one]
        | succ m' =>
          rw [wordPow_succ, hevalP_append, ih (by omega), hz₀_idem]
    exact hpow_z₀ (M + 1) (by omega)
  have hz_idem : pmul (evalP z) (evalP z) = evalP z := by rw [hz_eval]; exact hz₀_idem
  let ez := pathRel A z
  let Iz := decoderImage X z
  have hez_idem : IsIdempotent A ez := ⟨⟨z, rfl⟩, congrArg Prod.fst hz_idem⟩
  have hz_dec_idem : ∀ p ∈ properPrefixesFinset X, decoderEval X (decoderEval X p z) z = decoderEval X p z := by
    intro p hp
    have := congrFun (congrArg Prod.snd hz_idem) ⟨p, hp⟩
    exact congrArg Subtype.val this
  have hz_fix_Iz : ∀ p ∈ Iz, decoderEval X p z = p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact hz_dec_idem q hq
  -- z has wF as a prefix and wD as a suffix!
  have hz_prefix_wF : ∃ rest, z = wF ++ rest := by
    refine ⟨[a₀] ++ wD ++ wordPow w₀ k ++ wordPow z₀ M, ?_⟩
    simp [z, z₀, w₀, wordPow_succ, List.append_assoc]
  have hz_suffix_wD : ∃ pre, z = pre ++ wD := by
    have hz_split : z = wordPow z₀ M ++ z₀ := wordPow_succ_right z₀ M
    have hz₀_split : z₀ = wordPow w₀ k ++ w₀ := wordPow_succ_right w₀ k
    refine ⟨wordPow z₀ M ++ wordPow w₀ k ++ (wF ++ [a₀]), ?_⟩
    rw [hz_split, hz₀_split]
    simp [w₀, List.append_assoc]
  have hez_min : IsMinRankIdempotent A ez := by
    refine ⟨hez_idem, ?_⟩
    rcases hz_prefix_wF with ⟨rest, hzr⟩
    have hfac_z : HasUnambigFactorization ez rMin := by
      have h1 := hwF.extend htrim [] rest
      simpa [ez, hzr] using h1
    have hle_rMin : (fixSet ez).ncard ≤ rMin := (hidem_rank ez hez_idem).2 rMin hfac_z
    intro w r hwr
    exact le_trans hle_rMin (Nat.find_min' hex_rmin ⟨w, hwr⟩)
  have hIz_min : IsMinImage X Iz := by
    refine ⟨⟨z, rfl⟩, fun w => ?_⟩
    rcases hz_suffix_wD with ⟨pre, hzp⟩
    have hle : Iz.card ≤ I₀.card := by
      rw [← hwD]
      dsimp [Iz]
      rw [hzp]
      exact decoderImage_card_le_right X hmax pre wD
    exact le_trans hle (hI₀.2 w)
  -- Identify G_{ez} and G(X) on Iz via ψ : fixSet ez ≃ Iz!
  have hproj_mem_Iz : ∀ s : fixSet ez, flowerProj s.1 ∈ Iz := by
    intro s
    have hstep := flowerProj_hasPath X hmax.1 s.2
    rw [← hstep]
    exact Finset.mem_image.mpr ⟨flowerProj s.1, flowerProj_mem_properPrefixes X hmax s.1, rfl⟩
  let ψFun : fixSet ez → Iz := fun s => ⟨flowerProj s.1, hproj_mem_Iz s⟩
  have hψ_inj : Function.Injective ψFun := by
    intro s₁ s₂ heq
    have hproj_eq : flowerProj s₁.1 = flowerProj s₂.1 := congrArg Subtype.val heq
    -- Along s₁ --z--> s₁, flowerProj traces the exact same decoder trajectory as s₂ --z--> s₂,
    -- which hits [] at some t < z.length (since z.length > M)!
    rcases decoder_hits_nil_le X hmax (flowerProj_mem_properPrefixes X hmax s₁.1) hz_len with
      ⟨t, ht_lt, ht_nil⟩
    have hz_split : z = z.take t ++ z.drop t := (List.take_append_drop t z).symm
    have hs₁ : HasPath A s₁.1 (z.take t ++ z.drop t) s₁.1 := hz_split ▸ s₁.2
    have hs₂ : HasPath A s₂.1 (z.take t ++ z.drop t) s₂.1 := hz_split ▸ s₂.2
    rcases hs₁.split with ⟨m₁, h₁a, _⟩
    rcases hs₂.split with ⟨m₂, h₂a, h₂b⟩
    have hm₁_none : m₁ = none := by
      rw [← flowerProj_eq_nil_iff, ← flowerProj_hasPath X hmax.1 h₁a, ht_nil]
    have hm₂_none : m₂ = none := by
      rw [← flowerProj_eq_nil_iff, ← flowerProj_hasPath X hmax.1 h₂a, ← hproj_eq, ht_nil]
    subst hm₁_none; subst hm₂_none
    have hcross : ez s₁.1 s₂.1 := by
      change HasPath A s₁.1 z s₂.1
      rw [hz_split]
      exact h₁a.append h₂b
    exact Subtype.ext (hez_idem.fix_eq_of_rel htrim s₁.2 s₂.2 hcross)
  have hψ_surj : Function.Surjective ψFun := by
    intro p
    have hp_mem : p.1 ∈ properPrefixesFinset X := decoderImage_subset X hmax z p.2
    have hp_fix : decoderEval X p.1 z = p.1 := hz_fix_Iz p.1 p.2
    rcases decoder_hits_nil_le X hmax hp_mem hz_len with ⟨t, ht_lt, ht_nil⟩
    have hz_split : z = z.take t ++ z.drop t := (List.take_append_drop t z).symm
    have hdrop_to_p : decoderEval X [] (z.drop t) = p.1 := by
      rw [← ht_nil, ← decoderEval_append, ← hz_split, hp_fix]
    have hrot_star : z.drop t ++ z.take t ∈ starSet (X : Set (List α)) := by
      rw [← decoderEval_nil_eq_nil_iff X hmax.1, decoderEval_append, hdrop_to_p, ht_nil]
    have hpath : HasPath A none (z.drop t ++ z.take t) none := (htrim.2.1 _).mpr hrot_star
    rcases hpath.split with ⟨s, h1, h2⟩
    have hs_fix : s ∈ fixSet ez := by
      change HasPath A s z s
      rw [hz_split]
      exact h2.append h1
    have hs_proj : flowerProj s = p.1 := by
      have := flowerProj_hasPath X hmax.1 h1
      simpa [flowerProj, hdrop_to_p] using this.symm
    exact ⟨⟨s, hs_fix⟩, Subtype.ext hs_proj⟩
  let ψ : fixSet ez ≃ Iz := Equiv.ofBijective ψFun ⟨hψ_inj, hψ_surj⟩
  have hψ_iso : IsPermIso
      {σ : Equiv.Perm (fixSet ez) | IsLocalPerm A ez σ}
      {σ : Equiv.Perm Iz | IsDecoderPerm X Iz σ} := by
    refine ⟨ψ, fun σ => ?_⟩
    constructor
    · rintro ⟨h, ⟨⟨w, rfl⟩, _, _, _⟩, hσ⟩
      refine ⟨w, fun p => ?_⟩
      let s := ψ.symm p
      have hs_proj : flowerProj s.1 = p.1 := congrArg Subtype.val (ψ.apply_symm_apply p)
      have hpath : HasPath A s.1 w (σ s).1 := (hσ s (σ s)).mpr rfl
      have hdec := flowerProj_hasPath X hmax.1 hpath
      rw [hs_proj] at hdec
      exact hdec
    · rintro ⟨w, hw⟩
      let w' := z ++ w ++ z
      let h := pathRel A w'
      have hhe : relComp h ez = h := by
        simp only [h, w', pathRel_append, relComp_assoc]
        have : relComp ez ez = ez := hez_idem.2
        rw [this]
      have heh : relComp ez h = h := by
        simp only [h, w', pathRel_append, ← relComp_assoc]
        have : relComp ez ez = ez := hez_idem.2
        rw [this]
      -- Show h acts on fixSet ez as σ!
      have hh_act : ∀ s : fixSet ez, h s.1 (σ s).1 := by
        intro s
        let s' := σ s
        rcases decoder_hits_nil_le X hmax (flowerProj_mem_properPrefixes X hmax s.1) hz_len with
          ⟨t₁, _, ht₁⟩
        rcases decoder_hits_nil_le X hmax (flowerProj_mem_properPrefixes X hmax s'.1) hz_len with
          ⟨t₂, _, ht₂⟩
        have hz₁ : z = z.take t₁ ++ z.drop t₁ := (List.take_append_drop t₁ z).symm
        have hz₂ : z = z.take t₂ ++ z.drop t₂ := (List.take_append_drop t₂ z).symm
        rcases (hz₁ ▸ s.2 : HasPath A s.1 (z.take t₁ ++ z.drop t₁) s.1).split with ⟨m₁, h₁a, _⟩
        rcases (hz₂ ▸ s'.2 : HasPath A s'.1 (z.take t₂ ++ z.drop t₂) s'.1).split with ⟨m₂, h₂a, h₂b⟩
        have hm₁ : m₁ = none := by rw [← flowerProj_eq_nil_iff, ← flowerProj_hasPath X hmax.1 h₁a, ht₁]
        have hm₂ : m₂ = none := by rw [← flowerProj_eq_nil_iff, ← flowerProj_hasPath X hmax.1 h₂a, ht₂]
        subst hm₁; subst hm₂
        have hdrop₁ : decoderEval X [] (z.drop t₁) = flowerProj s.1 := by
          rw [← ht₁, ← decoderEval_append, ← hz₁, hz_fix_Iz _ (hproj_mem_Iz s)]
        have hmid_star : z.drop t₁ ++ w ++ z.take t₂ ∈ starSet (X : Set (List α)) := by
          rw [← decoderEval_nil_eq_nil_iff X hmax.1, decoderEval_append, decoderEval_append, hdrop₁]
          have hw_s : decoderEval X (flowerProj s.1) w = flowerProj s'.1 := by
            have h1 := hw (ψ s)
            rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
            exact h1
          rw [hw_s, ht₂]
        have hmid_path : HasPath A none (z.drop t₁ ++ w ++ z.take t₂) none :=
          (htrim.2.1 _).mpr hmid_star
        have hfull : HasPath A s.1 (z.take t₁ ++ (z.drop t₁ ++ w ++ z.take t₂) ++ z.drop t₂) s'.1 :=
          (h₁a.append hmid_path).append h₂b
        have hword_eq : z.take t₁ ++ (z.drop t₁ ++ w ++ z.take t₂) ++ z.drop t₂ = w' := by
          simp only [w', List.append_assoc]
          rw [← List.append_assoc (z.take t₁), ← hz₁, ← hz₂]
        rwa [hword_eq] at hfull
      have hh_iff : ∀ p q : fixSet ez, h p.1 q.1 ↔ q = σ p := by
        intro p q
        constructor
        · intro hpq
          have hdec := flowerProj_hasPath X hmax.1 hpq
          have hdec' : decoderEval X (flowerProj p.1) w' = flowerProj (σ p).1 := by
            simp only [w', decoderEval_append, hz_fix_Iz _ (hproj_mem_Iz p)]
            have hw_p : decoderEval X (flowerProj p.1) w = flowerProj (σ p).1 := by
              have h1 := hw (ψ p)
              rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
              exact h1
            rw [hw_p, hz_fix_Iz _ (hproj_mem_Iz (σ p))]
          have hproj_eq : flowerProj q.1 = flowerProj (σ p).1 := hdec.symm.trans hdec'
          exact hψ_inj (Subtype.ext hproj_eq)
        · rintro rfl; exact hh_act p
      -- Prove h ∈ H_{ez} using finite order of σ!
      let _ : Fintype (fixSet ez) := (Set.toFinite _).fintype
      let ord := orderOf σ
      have hord_pos : 0 < ord := orderOf_pos σ
      -- Prove inductively that for k ≥ 1, (wordPow w' k) is in eMe and acts as σ^k on fixSet ez!
      have hpow_act : ∀ k : ℕ, 1 ≤ k →
          relComp ez (pathRel A (wordPow w' k)) = pathRel A (wordPow w' k) ∧
          relComp (pathRel A (wordPow w' k)) ez = pathRel A (wordPow w' k) ∧
          ∀ p q : fixSet ez, pathRel A (wordPow w' k) p.1 q.1 ↔ q = (σ ^ k) p := by
        intro k
        induction k with
        | zero => intro hk; omega
        | succ k ih =>
          intro _
          cases k with
          | zero =>
            rw [wordPow_one, pow_one]
            exact ⟨heh, hhe, hh_iff⟩
          | succ k' =>
            rcases ih (by omega) with ⟨hL, hR, hact⟩
            refine ⟨?_, ?_, ?_⟩
            · rw [wordPow_succ, pathRel_append, ← relComp_assoc, heh]
            · rw [wordPow_succ, pathRel_append, relComp_assoc, hR]
            · intro p q
              rw [wordPow_succ, pathRel_append]
              constructor
              · rintro ⟨r, hpr, hrq⟩
                rcases (hhe.symm ▸ hpr : relComp h ez p.1 r) with ⟨u, hpu, hur⟩
                rcases IsIdempotent.exists_fix_factor hez_idem.2 hur with ⟨s, hs, hus, hsr⟩
                have hps : h p.1 s := hhe ▸ ⟨u, hpu, hus⟩
                have hsq : pathRel A (wordPow w' (k' + 1)) s q.1 := hL ▸ ⟨r, hsr, hrq⟩
                have hs_eq : (⟨s, hs⟩ : fixSet ez) = σ p := (hh_iff p ⟨s, hs⟩).mp hps
                have hq_eq : q = (σ ^ (k' + 1)) ⟨s, hs⟩ := (hact ⟨s, hs⟩ q).mp hsq
                rw [hq_eq, hs_eq, pow_succ]
                rfl
              · rintro rfl
                refine ⟨(σ p).1, (hh_iff p (σ p)).mpr rfl, ?_⟩
                exact (hact (σ p) ((σ ^ (k' + 2)) p)).mpr (by rw [pow_succ]; rfl)
      -- Helper: any R in ez M ez acting as Eq on fixSet ez equals ez!
      have heq_ez : ∀ R : FlowerState (X : Set (List α)) → FlowerState (X : Set (List α)) → Prop,
          relComp ez R = R → relComp R ez = R →
          (∀ p q : fixSet ez, R p.1 q.1 ↔ p = q) → R = ez := by
        intro R heR hRe hact
        have hfactor : ∀ T : FlowerState (X : Set (List α)) → FlowerState (X : Set (List α)) → Prop,
            relComp ez T = T → relComp T ez = T →
            ∀ p q, T p q ↔ ∃ s ∈ fixSet ez, ∃ t ∈ fixSet ez, ez p s ∧ T s t ∧ ez t q := by
          intro T heT hTe p q
          constructor
          · intro hpq
            rcases (heT.symm ▸ hpq : relComp ez T p q) with ⟨r₁, hpr₁, hr₁q⟩
            rcases IsIdempotent.exists_fix_factor hez_idem.2 hpr₁ with ⟨s, hs, hps, hsr₁⟩
            have hsq : T s q := heT ▸ ⟨r₁, hsr₁, hr₁q⟩
            rcases (hTe.symm ▸ hsq : relComp T ez s q) with ⟨r₂, hsr₂, hr₂q⟩
            rcases IsIdempotent.exists_fix_factor hez_idem.2 hr₂q with ⟨t, ht, hr₂t, htq⟩
            exact ⟨s, hs, t, ht, hps, hTe ▸ ⟨r₂, hsr₂, hr₂t⟩, htq⟩
          · rintro ⟨s, _, t, _, hps, hst, htq⟩
            exact hTe ▸ ⟨t, heT ▸ ⟨s, hps, hst⟩, htq⟩
        funext p q
        rw [hfactor R heR hRe p q, hfactor ez hez_idem.2 hez_idem.2 p q]
        apply propext
        constructor
        · rintro ⟨s, hs, t, ht, hps, hst, htq⟩
          have hst_eq : (⟨s, hs⟩ : fixSet ez) = ⟨t, ht⟩ := (hact ⟨s, hs⟩ ⟨t, ht⟩).mp hst
          have : s = t := congrArg Subtype.val hst_eq
          subst this
          exact ⟨s, hs, s, hs, hps, hs, htq⟩
        · rintro ⟨s, hs, t, ht, hps, hst, htq⟩
          have : s = t := hez_idem.fix_eq_of_rel htrim hs ht hst
          subst this
          exact ⟨s, hs, s, hs, hps, (hact ⟨s, hs⟩ ⟨s, hs⟩).mpr rfl, htq⟩
      have hh_inH : InHClass A ez h := by
        by_cases hord1 : ord = 1
        · have hσ1 : σ = 1 := orderOf_eq_one_iff.mp hord1
          have h_eq_ez : h = ez := heq_ez h heh hhe (fun p q => by rw [hh_iff, hσ1]; simp [eq_comm])
          rw [h_eq_ez]
          exact ⟨hez_idem.1, hez_idem.2, hez_idem.2, ez, hez_idem.1, hez_idem.2, hez_idem.2, hez_idem.2, hez_idem.2⟩
        · have hord_ge2 : 2 ≤ ord := by omega
          rcases hpow_act (ord - 1) (by omega) with ⟨hL', hR', hact'⟩
          have hhh' : relComp h (pathRel A (wordPow w' (ord - 1))) = ez := by
            have heq_pow : relComp h (pathRel A (wordPow w' (ord - 1))) = pathRel A (wordPow w' ord) := by
              rw [← pathRel_append, ← wordPow_succ]
              congr 2; omega
            rw [heq_pow]
            rcases hpow_act ord (by omega) with ⟨hLo, hRo, hacto⟩
            exact heq_ez _ hLo hRo (fun p q => by rw [hacto, pow_orderOf_eq_one]; simp [eq_comm])
          have hh'h : relComp (pathRel A (wordPow w' (ord - 1))) h = ez := by
            have heq_pow : relComp (pathRel A (wordPow w' (ord - 1))) h = pathRel A (wordPow w' ord) := by
              rw [← pathRel_append, ← wordPow_succ_right]
              congr 2; omega
            rw [heq_pow]
            rcases hpow_act ord (by omega) with ⟨hLo, hRo, hacto⟩
            exact heq_ez _ hLo hRo (fun p q => by rw [hacto, pow_orderOf_eq_one]; simp [eq_comm])
          exact ⟨⟨w', rfl⟩, heh, hhe, pathRel A (wordPow w' (ord - 1)), ⟨wordPow w' (ord - 1), rfl⟩,
            hL', hR', hhh', hh'h⟩
      exact ⟨h, hh_inH, hh_iff⟩
  -- Assemble all 6 conjuncts!
  refine ⟨htrim, hnonempty_rel, hidem_rank, ⟨ez, hez_min⟩, ⟨Iz, hIz_min⟩, ?_⟩
  intro e I he_min hI_min
  have h1 := isPermIso_minRankIdempotents X hcode A htrim he_min hez_min
  have h2 := isPermIso_minImages X hmax hIz_min hI_min
  -- Compose IsPermIso: G_e ≃ G_{ez} ≃ G(Iz) ≃ G(I)
  rcases h1 with ⟨ψ₁, hψ₁⟩
  rcases hψ_iso with ⟨ψ₂, hψ₂⟩
  rcases h2 with ⟨ψ₃, hψ₃⟩
  refine ⟨(ψ₁.trans ψ₂).trans ψ₃, fun σ => ?_⟩
  rw [hψ₁ σ, hψ₂ (ψ₁.permCongr σ), hψ₃ (ψ₂.permCongr (ψ₁.permCongr σ))]
  have hcomp : ψ₃.permCongr (ψ₂.permCongr (ψ₁.permCongr σ)) =
      ((ψ₁.trans ψ₂).trans ψ₃).permCongr σ := by
    ext x
    simp [Equiv.permCongr_apply]
  rw [hcomp]

end GroupsOfCodesQuestion5
