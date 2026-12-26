module

public import SyntacticGroupPreimageRanks.DecoderBasics
public import SyntacticGroupPreimageRanks.FreeGroupGraph
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace SyntacticGroupPreimageRanks

/-! ## Elementary symmetric polynomial inequality -/

/-- For any `c : Q → ℕ` on a finite type `Q` and any `d : ℕ`,
`∑_{J ⊆ Q, |J| = d} ∏_{q ∈ J} c q ≤ Nat.choose (∑ q, c q) d`.
Proof: map each `(J, f : ∀ q ∈ J, Fin (c q))` injectively into the `d`-element
subsets of `Σ q : Q, Fin (c q)`. -/
theorem sum_powersetCard_prod_le_choose {Q : Type*} [Fintype Q] [DecidableEq Q]
    (c : Q → ℕ) (d : ℕ) :
    ∑ J ∈ (Finset.univ : Finset Q).powersetCard d, (∏ q ∈ J, c q) ≤
      Nat.choose (∑ q : Q, c q) d := by
  classical
  let Ω := Σ q : Q, Fin (c q)
  have hcard_Ω : Fintype.card Ω = ∑ q : Q, c q := by
    simp [Ω, Fintype.card_sigma]
  have htarget : ((Finset.univ : Finset Ω).powersetCard d).card = Nat.choose (∑ q : Q, c q) d := by
    rw [Finset.card_powersetCard, Finset.card_univ, hcard_Ω]
  rw [← htarget]
  -- Represent each choice as a finset `S : Finset Ω` whose first projection has card `d`
  -- and maps injectively to `J`.
  let choices := Σ J : {J : Finset Q // J.card = d}, (∀ q : J.1, Fin (c q.1))
  have hcard_choices : Fintype.card choices =
      ∑ J ∈ (Finset.univ : Finset Q).powersetCard d, (∏ q ∈ J, c q) := by
    rw [Fintype.card_sigma]
    have hsub : (∑ J : {J : Finset Q // J.card = d}, Fintype.card (∀ q : J.1, Fin (c q.1))) =
        ∑ J : {J : Finset Q // J.card = d}, ∏ q ∈ J.1, c q := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      exact Finset.prod_coe_sort J.1 c
    rw [hsub]
    refine Finset.sum_bij (fun J _ => J.1) ?_ ?_ ?_ ?_
    · intro J _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, J.2⟩
    · intro J₁ _ J₂ _ h; exact Subtype.ext h
    · intro J hJ; exact ⟨⟨J, (Finset.mem_powersetCard.mp hJ).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [← hcard_choices]
  let enc : choices → {S : Finset Ω // S.card = d} := fun ⟨⟨J, hJ⟩, f⟩ =>
    ⟨J.attach.image fun q => ⟨q.1, f q⟩, by
      rw [Finset.card_image_of_injective]
      · simpa [Finset.card_attach] using hJ
      · intro q₁ q₂ heq
        exact Subtype.ext (congrArg Sigma.fst heq)⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨⟨J₁, hJ₁⟩, f₁⟩ ⟨⟨J₂, hJ₂⟩, f₂⟩ heq
    have hset : J₁.attach.image (fun q => (⟨q.1, f₁ q⟩ : Ω)) =
        J₂.attach.image (fun q => (⟨q.1, f₂ q⟩ : Ω)) := congrArg Subtype.val heq
    have hJeq : J₁ = J₂ := by
      ext q
      constructor
      · intro hq
        have hmem : (⟨q, f₁ ⟨q, hq⟩⟩ : Ω) ∈ J₂.attach.image (fun q => (⟨q.1, f₂ q⟩ : Ω)) := by
          rw [← hset]; exact Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
        obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp hmem
        have : q₂.1 = q := congrArg Sigma.fst hq₂
        exact this ▸ q₂.2
      · intro hq
        have hmem : (⟨q, f₂ ⟨q, hq⟩⟩ : Ω) ∈ J₁.attach.image (fun q => (⟨q.1, f₁ q⟩ : Ω)) := by
          rw [hset]; exact Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
        obtain ⟨q₁, _, hq₁⟩ := Finset.mem_image.mp hmem
        have : q₁.1 = q := congrArg Sigma.fst hq₁
        exact this ▸ q₁.2
    subst hJeq
    congr 1
    funext q
    have hmem : (⟨q.1, f₁ q⟩ : Ω) ∈ J₁.attach.image (fun q' => (⟨q'.1, f₂ q'⟩ : Ω)) := by
      rw [← hset]; exact Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩
    obtain ⟨q', _, hq'⟩ := Finset.mem_image.mp hmem
    have hqeq : q' = q := Subtype.ext (congrArg Sigma.fst hq')
    subst hqeq
    exact (eq_of_heq (Sigma.mk.inj hq').2).symm
  calc Fintype.card choices
      ≤ Fintype.card {S : Finset Ω // S.card = d} :=
        Fintype.card_le_of_injective enc henc_inj
    _ = ((Finset.univ : Finset Ω).powersetCard d).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
            invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }

/-- For nonnegative integers `c : Q → ℕ` and a nonempty `J : Finset Q`,
`∀ q ∈ J, k ≤ c q` implies `k ≤ ∏ q ∈ J, c q`. -/
lemma le_prod_of_forall_le {Q : Type*} [DecidableEq Q] (J : Finset Q) (hJ : J.Nonempty) (c : Q → ℕ) (k : ℕ)
    (hk : ∀ q ∈ J, k ≤ c q) : k ≤ ∏ q ∈ J, c q := by
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  · obtain ⟨q₀, hq₀⟩ := hJ
    calc k ≤ c q₀ := hk q₀ hq₀
      _ ≤ ∏ q ∈ J, c q := by
        rw [← Finset.mul_prod_erase J c hq₀]
        refine Nat.le_mul_of_pos_right _ ?_
        refine Finset.prod_pos fun q hq => ?_
        have hmem := (Finset.mem_erase.mp hq).2
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) (hk q hmem)

/-! ## Passing to a subgroup: `[K_H : K_G] ≤ [H : G]` -/

theorem preimageSubgroup_relIndex_le' {α Q : Type*} {A : PartialDetAuto α Q}
    {e : Q → Option Q} (_he : IsIdempotent A e) (hfin : (pIm e).Finite)
    (H G : Subgroup (Equiv.Perm (pIm e)))
    (hH : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e)
    (hGH : G ≤ H) :
    preimageSubgroup A e (G : Set (Equiv.Perm (pIm e))) ≤ maxPreimageSubgroup A e ∧
    (preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))).relIndex (maxPreimageSubgroup A e) ≠ 0 ∧
    (preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))).relIndex (maxPreimageSubgroup A e) ≤
      G.relIndex H := by
  classical
  have : Fintype (pIm e) := hfin.fintype
  let KG := preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))
  let KH := maxPreimageSubgroup A e
  have hle : KG ≤ KH := Subgroup.closure_mono fun x hx => by
    obtain ⟨w, hw, σ, hσG, hh, hact⟩ := hx
    exact ⟨w, hw, σ, hH ▸ hGH hσG, hh, hact⟩
  let G' : Subgroup H := G.subgroupOf H
  have hcomp_word : ∀ (u v : List α) (hu hv : H),
      InMaxSubgroup A e (syntaxMorph A u) →
      (∀ q : pIm e, syntaxMorph A u q.1 = some (hu.1 q).1) →
      InMaxSubgroup A e (syntaxMorph A v) →
      (∀ q : pIm e, syntaxMorph A v q.1 = some (hv.1 q).1) →
      InMaxSubgroup A e (syntaxMorph A (u ++ v)) ∧
      ∀ q : pIm e, syntaxMorph A (u ++ v) q.1 = some ((hv.1 * hu.1) q).1 := by
    intro u v hu hv hmu hau hmv hav
    obtain ⟨_, hu1, hu2, hu', htu', hu'1, hu'2, hur, hul⟩ := hmu
    obtain ⟨_, hv1, hv2, hv', htv', hv'1, hv'2, hvr, hvl⟩ := hmv
    refine ⟨⟨⟨u ++ v, rfl⟩,
      by rw [syntaxMorph_append, ← pMul_assoc, hu1],
      by rw [syntaxMorph_append, pMul_assoc, hv2],
      pMul hv' hu', ?_,
      by rw [← pMul_assoc, hv'1],
      by rw [pMul_assoc, hu'2], ?_, ?_⟩, ?_⟩
    · obtain ⟨tu', htu'e⟩ := htu'
      obtain ⟨tv', htv'e⟩ := htv'
      exact ⟨tv' ++ tu', by rw [syntaxMorph_append, htv'e, htu'e]⟩
    · rw [syntaxMorph_append]
      calc pMul (pMul (syntaxMorph A u) (syntaxMorph A v)) (pMul hv' hu')
          = pMul (syntaxMorph A u) (pMul (pMul (syntaxMorph A v) hv') hu') := by simp [pMul_assoc]
        _ = pMul (syntaxMorph A u) (pMul e hu') := by rw [hvr]
        _ = pMul (syntaxMorph A u) hu' := by rw [hu'1]
        _ = e := hur
    · rw [syntaxMorph_append]
      calc pMul (pMul hv' hu') (pMul (syntaxMorph A u) (syntaxMorph A v))
          = pMul hv' (pMul (pMul hu' (syntaxMorph A u)) (syntaxMorph A v)) := by simp [pMul_assoc]
        _ = pMul hv' (pMul e (syntaxMorph A v)) := by rw [hul]
        _ = pMul hv' (syntaxMorph A v) := by rw [hv1]
        _ = e := hvl
    · intro q
      simp [syntaxMorph_append, pMul, hau q, hav (hu.1 q), Equiv.Perm.mul_apply]
  have hrep_ex : ∀ h : H, ∃ w : List α,
      InMaxSubgroup A e (syntaxMorph A w) ∧
      ∀ q : pIm e, syntaxMorph A w q.1 = some (h.1 q).1 := by
    intro h
    obtain ⟨f, hf, hfact⟩ := (hH ▸ h.2 : h.1 ∈ maxSubgroupPermSet A e)
    obtain ⟨w, hw⟩ := hf.1
    rw [← hw] at hf hfact
    exact ⟨w, hf, hfact⟩
  choose rep hrep_max hrep_act using hrep_ex
  have hsame : ∀ (w₁ w₂ : List α) (h₁ h₂ : H),
      InMaxSubgroup A e (syntaxMorph A w₁) →
      (∀ q : pIm e, syntaxMorph A w₁ q.1 = some (h₁.1 q).1) →
      InMaxSubgroup A e (syntaxMorph A w₂) →
      (∀ q : pIm e, syntaxMorph A w₂ q.1 = some (h₂.1 q).1) →
      h₁⁻¹ * h₂ ∈ G' →
      wordToFree w₁ * (wordToFree w₂)⁻¹ ∈ KG := by
    intro w₁ w₂ h₁ h₂ hw₁ ha₁ hw₂ ha₂ hmemG
    let x := rep h₂⁻¹
    have h1x := hcomp_word w₁ x h₁ h₂⁻¹ hw₁ ha₁ (hrep_max h₂⁻¹) (hrep_act h₂⁻¹)
    have h2x := hcomp_word w₂ x h₂ h₂⁻¹ hw₂ ha₂ (hrep_max h₂⁻¹) (hrep_act h₂⁻¹)
    have h1x_mem : wordToFree (w₁ ++ x) ∈ KG :=
      Subgroup.subset_closure ⟨w₁ ++ x, rfl, h₂⁻¹.1 * h₁.1, by
        have := G'.inv_mem hmemG
        simpa [G', Subgroup.mem_subgroupOf, mul_inv_rev] using this, h1x.1, h1x.2⟩
    have h2x_mem : wordToFree (w₂ ++ x) ∈ KG :=
      Subgroup.subset_closure ⟨w₂ ++ x, rfl, 1, G.one_mem, h2x.1, by
        intro q; simpa using h2x.2 q⟩
    have := KG.mul_mem h1x_mem (KG.inv_mem h2x_mem)
    simpa [wordToFree_append, mul_inv_rev, mul_assoc] using this
  let KG' : Subgroup KH := KG.subgroupOf KH
  let φ : H ⧸ G' → RightCoset KG' :=
    Quotient.lift (fun h =>
      Quotient.mk (rightCosetSetoid KG')
        ⟨wordToFree (rep h),
          Subgroup.subset_closure ⟨rep h, rfl, h.1, hH ▸ h.2, hrep_max h, hrep_act h⟩⟩)
      fun h₁ h₂ hrel => Quotient.sound <| by
        change wordToFree (rep h₁) * (wordToFree (rep h₂))⁻¹ ∈ KG
        exact hsame (rep h₁) (rep h₂) h₁ h₂ (hrep_max h₁) (hrep_act h₁)
          (hrep_max h₂) (hrep_act h₂) (QuotientGroup.leftRel_apply.mp hrel)
  have hright_pres : ∀ (g : H) (w : List α) (hw : InMaxSubgroup A e (syntaxMorph A w))
      (ha : ∀ q : pIm e, syntaxMorph A w q.1 = some (g.1 q).1)
      (c : RightCoset KG'),
      c ∈ Set.range φ →
      rightCosetMul KG' c ⟨wordToFree w,
        Subgroup.subset_closure ⟨w, rfl, g.1, hH ▸ g.2, hw, ha⟩⟩ ∈ Set.range φ := by
    rintro g w hw ha _ ⟨ch, rfl⟩
    refine Quotient.inductionOn ch fun h => ?_
    refine ⟨QuotientGroup.mk (g * h), Quotient.sound ?_⟩
    change wordToFree (rep (g * h)) * (wordToFree (rep h) * wordToFree w)⁻¹ ∈ KG
    have hhw := hcomp_word (rep h) w h g (hrep_max h) (hrep_act h) hw ha
    rw [← wordToFree_append]
    exact hsame (rep (g * h)) (rep h ++ w) (g * h) (g * h)
      (hrep_max (g * h)) (hrep_act (g * h)) hhw.1 hhw.2 (by simp [G'])
  have : Finite (H ⧸ G') := by
    have : Finite H := inferInstance
    infer_instance
  have hfin_range : (Set.range φ).Finite := Set.finite_range φ
  have h1_mem : rightCosetOne KG' ∈ Set.range φ := by
    refine ⟨QuotientGroup.mk 1, Quotient.sound ?_⟩
    change wordToFree (rep 1) * 1⁻¹ ∈ KG
    rw [inv_one, mul_one]
    exact Subgroup.subset_closure ⟨rep 1, rfl, 1, G.one_mem, hrep_max 1, hrep_act 1⟩
  have hall_mem : ∀ k : KH, ∀ c ∈ Set.range φ, rightCosetMul KG' c k ∈ Set.range φ := by
    let stab : Subgroup KH :=
      { carrier := {k | ∀ c ∈ Set.range φ, rightCosetMul KG' c k ∈ Set.range φ}
        one_mem' := fun c hc => by rwa [rightCosetMul_one]
        mul_mem' := fun {a b} ha hb c hc => by
          rw [← rightCosetMul_mul]; exact hb _ (ha c hc)
        inv_mem' := fun {a} ha c hc => by
          let f : Set.range φ → Set.range φ := fun x => ⟨rightCosetMul KG' x.1 a, ha x.1 x.2⟩
          have hfinj : Function.Injective f := fun x₁ x₂ heq => Subtype.ext <| by
            have := congrArg (fun z => rightCosetMul KG' z a⁻¹) (congrArg Subtype.val heq)
            simpa [f, rightCosetMul_mul, mul_inv_cancel, rightCosetMul_one] using this
          have : Finite (Set.range φ) := hfin_range.to_subtype
          obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hfinj) ⟨c, hc⟩
          have : rightCosetMul KG' c a⁻¹ = y.1 := by
            have hya : rightCosetMul KG' y.1 a = c := congrArg Subtype.val hy
            rw [← hya, rightCosetMul_mul, mul_inv_cancel, rightCosetMul_one]
          rw [this]; exact y.2 }
    have htop : stab = ⊤ := by
      rw [eq_top_iff]
      intro k _
      have : ∀ x ∈ maxPreimageSubgroup A e, ∀ hx : x ∈ KH, (⟨x, hx⟩ : KH) ∈ stab := by
        intro x hx
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨w, rfl, σ, hσ, hw, ha⟩ _ c hc
          exact hright_pres ⟨σ, by rw [← SetLike.mem_coe, hH]; exact hσ⟩ w hw ha c hc
        · intro _; exact stab.one_mem
        · intro a b ha hb iha ihb hab
          exact stab.mul_mem (iha ha) (ihb hb)
        · intro a ha iha hainv
          exact stab.inv_mem (iha ha)
      exact this k.1 k.2 k.2
    intro k c hc
    exact (htop ▸ Subgroup.mem_top k : k ∈ stab) c hc
  have hsurj : Function.Surjective φ := fun c =>
    Quotient.inductionOn c fun k => by
      have := hall_mem k (rightCosetOne KG') h1_mem
      simpa [rightCosetOne, rightCosetMul_mk] using this
  have : Finite (RightCoset KG') := Finite.of_surjective φ hsurj
  have hne : KG.relIndex KH ≠ 0 := by
    rw [Subgroup.relIndex, ← card_rightCoset_eq_index]
    have : Nonempty (RightCoset KG') := ⟨rightCosetOne KG'⟩
    exact Nat.pos_iff_ne_zero.mp Nat.card_pos
  refine ⟨hle, hne, ?_⟩
  rw [Subgroup.relIndex, ← card_rightCoset_eq_index, Subgroup.relIndex, Subgroup.index_eq_card]
  exact Nat.card_le_card_of_surjective φ hsurj

/-! ## Section 3 Main Theorem: sharp upper bound for finite prefix codes -/

theorem prefix_code_upper_bound {α Q : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α)))
    (e : Q → Option Q) (he : IsIdempotent A e) (hd : 0 < (pIm e).ncard)
    (H G : Subgroup (Equiv.Perm (pIm e)))
    (hH : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e)
    (hGH : G ≤ H) :
    ∃ rH rG : ℕ,
      HasFreeRank (maxPreimageSubgroup A e) rH ∧
      HasFreeRank (preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))) rG ∧
      (rG : ℤ) - 1 =
        ((preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))).relIndex
          (maxPreimageSubgroup A e) : ℤ) * ((rH : ℤ) - 1) ∧
      (preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))).relIndex
          (maxPreimageSubgroup A e) ≤ G.relIndex H ∧
      (rG : ℤ) - 1 ≤ (G.relIndex H : ℤ) * (Nat.choose (X.card - 1) (pIm e).ncard : ℤ) ∧
      (G.relIndex H : ℤ) * (Nat.choose (X.card - 1) (pIm e).ncard : ℤ) ≤
        (G.index : ℤ) * (Nat.choose (X.card - 1) (pIm e).ncard : ℤ) := by
  classical
  obtain ⟨_, _, _, hfinQ, hdeg_pos, hsum_le⟩ :=
    trimMinimal_of_prefixCode_props X hXne hcode A htrim
  have : Fintype Q := Fintype.ofFinite Q
  let Ifin : Finset Q := (pIm e).toFinite.toFinset
  have hIfin : (Ifin : Set Q) = pIm e := (pIm e).toFinite.coe_toFinset
  have hIcard : Ifin.card = (pIm e).ncard := by
    rw [← hIfin, Set.ncard_coe_finset]
  let d := (pIm e).ncard
  let C := subsetSCCGraph A Ifin
  let : Fintype (subsetSCCVerts A Ifin) := Subtype.fintype _
  let : Fintype (subsetSCCEdges A Ifin) := Subtype.fintype _
  have hsc : IsStronglyConnected C := subsetSCCGraph_isStronglyConnected A Ifin
  have hdir_eq : dirLoopSubgroup C = maxPreimageSubgroup A e :=
    subsetSCCGraph_dirLoopSubgroup_eq A e he Ifin hIfin
  obtain ⟨hdir_cw, rH, hrH_cw, hrH_le, _⟩ := finite_stronglyConnected_rank C hsc
  have hrH : HasFreeRank (maxPreimageSubgroup A e) rH := by
    rw [← hdir_eq, hdir_cw]; exact hrH_cw
  -- Bound `rH - 1 ≤ Nat.choose (X.card - 1) d` in `ℤ`
  let c : Q → ℕ := fun q => outDeg A q - 1
  have hVpos : 1 ≤ Fintype.card (subsetSCCVerts A Ifin) :=
    Fintype.card_pos_iff.mpr ⟨C.base⟩
  have hEV : (rH : ℤ) - 1 ≤
      (Fintype.card (subsetSCCEdges A Ifin) : ℤ) - (Fintype.card (subsetSCCVerts A Ifin) : ℤ) := by
    by_cases hE0 : Fintype.card (subsetSCCEdges A Ifin) = 0
    · have hV1 : Fintype.card (subsetSCCVerts A Ifin) = 1 := by
        -- Connected graph with 0 edges has 1 vertex
        have : ∀ v : subsetSCCVerts A Ifin, v = C.base := fun v => by
          obtain ⟨w, hw⟩ := hsc C.base v
          cases w with
          | nil => exact hw.1.symm
          | cons d _ => exact (Fintype.card_eq_zero_iff.mp hE0).false d.1 |>.elim
        exact Fintype.card_eq_one_iff.mpr ⟨C.base, this⟩
      have hr0 : rH = 0 := by omega
      simp [hr0, hE0, hV1]
    · have hge : Fintype.card (subsetSCCVerts A Ifin) ≤ Fintype.card (subsetSCCEdges A Ifin) := by
        -- In a strongly connected graph with ≥ 1 edge, every vertex has out-degree ≥ 1!
        by_cases hV1 : Fintype.card (subsetSCCVerts A Ifin) = 1
        · omega
        · have hout : ∀ v : subsetSCCVerts A Ifin, ∃ ed : subsetSCCEdges A Ifin, C.src ed = v := by
            intro v
            have hex : ∃ u : subsetSCCVerts A Ifin, u ≠ v := by
              by_contra hall; push Not at hall
              exact hV1 (Fintype.card_eq_one_iff.mpr ⟨v, hall⟩)
            obtain ⟨u, huv⟩ := hex
            obtain ⟨w, hw⟩ := hsc v u
            cases w with
            | nil => exact (huv hw.1.symm).elim
            | cons d _ =>
              have hd_true : d.2 = true := hw.2 d (List.mem_cons_self ..)
              exact ⟨d.1, by simpa [dirSrc, hd_true] using hw.1.1⟩
          choose out hout using hout
          exact Fintype.card_le_of_injective out (fun v₁ v₂ h => by
            have := congrArg C.src h; rwa [hout v₁, hout v₂] at this)
      omega
  have hsum_out : (Fintype.card (subsetSCCEdges A Ifin) : ℤ) -
      (Fintype.card (subsetSCCVerts A Ifin) : ℤ) =
      ∑ J : subsetSCCVerts A Ifin,
        (((Finset.univ.filter fun ed : subsetSCCEdges A Ifin => C.src ed = J).card : ℤ) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    congr 1
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := C.src)
      (s := (Finset.univ : Finset (subsetSCCEdges A Ifin)))
      (t := (Finset.univ : Finset (subsetSCCVerts A Ifin))) (fun _ _ => Finset.mem_univ _))
  have hJ_bound : ∀ J : subsetSCCVerts A Ifin,
      (((Finset.univ.filter fun ed : subsetSCCEdges A Ifin => C.src ed = J).card : ℤ) - 1) ≤
        (∏ q ∈ J.1, c q : ℕ) := by
    intro J
    have hJcard : J.1.card = d := by
      obtain ⟨w, hw⟩ := J.2.1
      exact (subsetReach_card A hw).symm.trans hIcard
    have hJne : J.1.Nonempty := Finset.card_pos.mp (hJcard ▸ hd)
    -- Every outgoing edge from `J` has a distinct label `a` enabled at every `q ∈ J`
    let degJ := (Finset.univ.filter fun ed : subsetSCCEdges A Ifin => C.src ed = J).card
    have hdeg_le : ∀ q ∈ J.1, degJ ≤ outDeg A q := by
      intro q hq
      have hsub : (Finset.univ.filter fun ed : subsetSCCEdges A Ifin => C.src ed = J).image C.label ⊆
          Finset.univ.filter (fun a : α => (A.step q a).isSome) := by
        intro a ha
        obtain ⟨ed, hed, rfl⟩ := Finset.mem_image.mp ha
        have hsrc : ed.1.1 = J := (Finset.mem_filter.mp hed).2
        obtain ⟨K, hK⟩ := ed.2
        rw [hsrc] at hK
        obtain ⟨hdef, _, _⟩ := (stepSet_some_iff A J.1 K.1 ed.1.2).mp hK
        obtain ⟨r, _, hr⟩ := hdef q hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (A.step q ed.1.2).isSome = true; rw [hr]; rfl⟩
      have hinj : Set.InjOn C.label
          ((Finset.univ.filter fun ed : subsetSCCEdges A Ifin => C.src ed = J) : Set _) := by
        intro e₁ he₁ e₂ he₂ hl
        have hs₁ : e₁.1.1 = J := (Finset.mem_filter.mp he₁).2
        have hs₂ : e₂.1.1 = J := (Finset.mem_filter.mp he₂).2
        exact Subtype.ext (Prod.ext (hs₁.trans hs₂.symm) hl)
      have hcard_img : degJ =
          ((Finset.univ.filter fun ed : subsetSCCEdges A Ifin => C.src ed = J).image C.label).card :=
        (Finset.card_image_of_injOn hinj).symm
      rw [hcard_img]
      unfold outDeg
      convert Finset.card_le_card hsub
    have hprod_le : degJ - 1 ≤ ∏ q ∈ J.1, c q :=
      le_prod_of_forall_le J.1 hJne c (degJ - 1) fun q hq =>
        Nat.sub_le_sub_right (hdeg_le q hq) 1
    omega
  have hJ_sum_le : ∑ J : subsetSCCVerts A Ifin, (∏ q ∈ J.1, c q) ≤ Nat.choose (X.card - 1) d := by
    calc ∑ J : subsetSCCVerts A Ifin, (∏ q ∈ J.1, c q)
        = ∑ J ∈ (Finset.univ : Finset (subsetSCCVerts A Ifin)).image Subtype.val, ∏ q ∈ J, c q := by
          refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
          · intro J _; exact Finset.mem_image.mpr ⟨J, Finset.mem_univ _, rfl⟩
          · intro J₁ _ J₂ _ h; exact Subtype.ext h
          · intro J hJ; obtain ⟨Jv, _, rfl⟩ := Finset.mem_image.mp hJ; exact ⟨Jv, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro _ _; rfl
      _ ≤ ∑ J ∈ (Finset.univ : Finset Q).powersetCard d, ∏ q ∈ J, c q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro J hJ
          obtain ⟨Jv, _, rfl⟩ := Finset.mem_image.mp hJ
          obtain ⟨w, hw⟩ := Jv.2.1
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (subsetReach_card A hw).symm.trans hIcard⟩
      _ ≤ Nat.choose (∑ q : Q, c q) d := sum_powersetCard_prod_le_choose c d
      _ ≤ Nat.choose (X.card - 1) d := Nat.choose_le_choose d (hsum_le)
  have hrH_bound : (rH : ℤ) - 1 ≤ (Nat.choose (X.card - 1) d : ℤ) := by
    calc (rH : ℤ) - 1
        ≤ ∑ J : subsetSCCVerts A Ifin,
            (((Finset.univ.filter fun ed : subsetSCCEdges A Ifin => C.src ed = J).card : ℤ) - 1) :=
          hEV.trans_eq hsum_out
      _ ≤ ∑ J : subsetSCCVerts A Ifin, ((∏ q ∈ J.1, c q : ℕ) : ℤ) :=
          Finset.sum_le_sum fun J _ => hJ_bound J
      _ = ((∑ J : subsetSCCVerts A Ifin, ∏ q ∈ J.1, c q : ℕ) : ℤ) := by push_cast; rfl
      _ ≤ (Nat.choose (X.card - 1) d : ℤ) := by exact_mod_cast hJ_sum_le
  -- Pass to subgroup `G ≤ H`
  obtain ⟨hKG_le, hKG_ne, hidx_le⟩ := preimageSubgroup_relIndex_le' he (pIm e).toFinite H G hH hGH
  obtain ⟨rG, hrG, hsch⟩ := schreier_index_rank _ _ rH hKG_le hrH hKG_ne
  have hrG_bound : (rG : ℤ) - 1 ≤ (G.relIndex H : ℤ) * (Nat.choose (X.card - 1) d : ℤ) := by
    rw [hsch]
    by_cases hrH0 : rH = 0
    · subst hrH0
      have hKG1 : (preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))).relIndex
          (maxPreimageSubgroup A e) = 1 := by
        obtain ⟨eH⟩ := hrH
        have hKH1 : maxPreimageSubgroup A e = ⊥ := by
          ext x; simp only [Subgroup.mem_bot]
          constructor
          · intro hx
            have h0 : eH ⟨x, hx⟩ = 1 := by
              have hsub : Subsingleton (FreeGroup (Fin 0)) :=
                { allEq := fun a b => by
                    obtain ⟨la, _, hla⟩ := exists_noBacktrack_mk a
                    obtain ⟨lb, _, hlb⟩ := exists_noBacktrack_mk b
                    cases la with
                    | cons p _ => exact Fin.elim0 p.1
                    | nil =>
                      cases lb with
                      | cons p _ => exact Fin.elim0 p.1
                      | nil => exact hla.symm.trans hlb }
              exact hsub.elim _ _
            have := congrArg eH.symm h0
            simp only [MulEquiv.symm_apply_apply, map_one] at this
            exact congrArg Subtype.val this
          · rintro rfl; exact (maxPreimageSubgroup A e).one_mem
        rw [hKH1, Subgroup.relIndex_bot_right]
      simp only [hKG1, Nat.cast_one, Nat.cast_zero, zero_sub, one_mul]
      have hnn : (0 : ℤ) ≤ (G.relIndex H : ℤ) * (Nat.choose (X.card - 1) d : ℤ) := by positivity
      linarith
    · have hnonneg : (0 : ℤ) ≤ (rH : ℤ) - 1 := by omega
      calc ((preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))).relIndex
              (maxPreimageSubgroup A e) : ℤ) * ((rH : ℤ) - 1)
          ≤ (G.relIndex H : ℤ) * ((rH : ℤ) - 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hidx_le) hnonneg
        _ ≤ (G.relIndex H : ℤ) * (Nat.choose (X.card - 1) d : ℤ) :=
            mul_le_mul_of_nonneg_left hrH_bound (by positivity)
  have hHG_le_SG : G.relIndex H ≤ G.index := by
    have hmul : G.relIndex H * H.index = G.index := Subgroup.relIndex_mul_index hGH
    have : Fintype (pIm e) := (pIm e).toFinite.fintype
    have hHpos : 1 ≤ H.index := Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite
    calc G.relIndex H = G.relIndex H * 1 := (mul_one _).symm
      _ ≤ G.relIndex H * H.index := Nat.mul_le_mul_left _ hHpos
      _ = G.index := hmul
  exact ⟨rH, rG, hrH, hrG, hsch, hidx_le, hrG_bound,
    mul_le_mul_of_nonneg_right (by exact_mod_cast hHG_le_SG) (by positivity)⟩

/-! ## Minimality corollary -/

theorem minimality_corollary {α Q : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α)))
    (e : Q → Option Q) (he : IsIdempotent A e) (hd : 0 < (pIm e).ncard)
    (H : Subgroup (Equiv.Perm (pIm e)))
    (hH : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e)
    (rH : ℕ) (hrH : HasFreeRank (maxPreimageSubgroup A e) rH) :
    (¬ IsCyclic H → 3 ≤ (pIm e).ncard) ∧
    ((pIm e).ncard = X.card - 1 →
      rH ≤ 2 ∧ (pIm e).ncard * ((rH : ℤ) - 1) ≤ (X.card - 1 : ℤ)) ∧
    (X.card - 1 < (pIm e).ncard →
      rH ≤ 1 ∧ (pIm e).ncard * ((rH : ℤ) - 1) ≤ (X.card - 1 : ℤ)) ∧
    (¬ IsCyclic H → (X.card - 1 : ℤ) < (pIm e).ncard * ((rH : ℤ) - 1) →
      3 ≤ (pIm e).ncard ∧ (pIm e).ncard < X.card - 1 ∧ 5 ≤ X.card) := by
  have hnc : ¬ IsCyclic H → 3 ≤ (pIm e).ncard := by
    intro hnotcyc
    by_contra hlt
    have hle2 : (pIm e).ncard ≤ 2 := by omega
    have hfinQ : Finite Q := (trimMinimal_of_prefixCode_props X hXne hcode A htrim).2.2.2.1
    have : Fintype (pIm e) := Fintype.ofFinite _
    classical
    have hcard_I : Fintype.card (pIm e) ≤ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hle2
    have hcard_S : Fintype.card (Equiv.Perm (pIm e)) ≤ 2 := by
      rw [Fintype.card_perm]
      have : ∀ n ≤ 2, Nat.factorial n ≤ 2 := by intro n hn; interval_cases n <;> decide
      exact this _ hcard_I
    have hcard_H : Nat.card H ≤ 2 := by
      have : Nat.card H ≤ Nat.card (Equiv.Perm (pIm e)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm (pIm e))] at this
      exact this.trans hcard_S
    have hcyc : IsCyclic H := by
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hcases : Nat.card H = 1 ∨ Nat.card H = 2 := by omega
      rcases hcases with h1 | h2
      · have : Subsingleton H := (Nat.card_eq_one_iff_exists.mp h1) |> fun ⟨x, hx⟩ =>
          ⟨fun a b => (hx a).trans (hx b).symm⟩
        exact isCyclic_of_subsingleton
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact isCyclic_of_prime_card h2
    exact hnotcyc hcyc
  obtain ⟨rH', rG', hrH', hrG', _, _, hbd, _⟩ :=
    prefix_code_upper_bound X hXne hcode A htrim e he hd H H hH le_rfl
  have hrH_eq_rG' : rH' = rG' := by
    have heq_sub : preimageSubgroup A e (H : Set (Equiv.Perm (pIm e))) = maxPreimageSubgroup A e := by
      rw [hH]; rfl
    rw [heq_sub] at hrG'
    exact hasFreeRank_unique hrH' hrG'
  have hr_eq : rH = rG' := (hasFreeRank_unique hrH hrH').trans hrH_eq_rG'
  subst hr_eq
  simp only [Subgroup.relIndex_self, Nat.cast_one, one_mul] at hbd
  have heq_case : (pIm e).ncard = X.card - 1 →
      rH ≤ 2 ∧ (pIm e).ncard * ((rH : ℤ) - 1) ≤ (X.card - 1 : ℤ) := by
    intro hdeq
    rw [hdeq, Nat.choose_self, Nat.cast_one] at hbd
    have hr2 : rH ≤ 2 := by omega
    refine ⟨hr2, ?_⟩
    rw [hdeq]
    have hrm1 : (rH : ℤ) - 1 ≤ 1 := by omega
    calc ((X.card - 1 : ℕ) : ℤ) * ((rH : ℤ) - 1)
        ≤ ((X.card - 1 : ℕ) : ℤ) * 1 := mul_le_mul_of_nonneg_left hrm1 (by positivity)
      _ = (X.card - 1 : ℤ) := by omega
  have hgt_case : X.card - 1 < (pIm e).ncard →
      rH ≤ 1 ∧ (pIm e).ncard * ((rH : ℤ) - 1) ≤ (X.card - 1 : ℤ) := by
    intro hdgt
    rw [Nat.choose_eq_zero_of_lt hdgt, Nat.cast_zero] at hbd
    have hr1 : rH ≤ 1 := by omega
    refine ⟨hr1, ?_⟩
    have hrm1 : (rH : ℤ) - 1 ≤ 0 := by omega
    have hnonpos : ((pIm e).ncard : ℤ) * ((rH : ℤ) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hrm1
    have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
    have hXnn : (0 : ℤ) ≤ (X.card : ℤ) - 1 := by omega
    linarith
  refine ⟨hnc, heq_case, hgt_case, ?_⟩
  intro hnotcyc hfail
  have hd3 : 3 ≤ (pIm e).ncard := hnc hnotcyc
  have hdlt : (pIm e).ncard < X.card - 1 := by
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
    · exact not_le_of_gt hfail (heq_case heq.symm).2
    · exact not_le_of_gt hfail (hgt_case hgt).2
  exact ⟨hd3, hdlt, by omega⟩

end SyntacticGroupPreimageRanks
