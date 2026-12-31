module

public import BifixTransformations.Inverse
public import BifixTransformations.SingleMove

@[expose] public section

set_option autoImplicit false

/-!
# Termination, quadratic bound, generation theorem, and target-only algorithm

Formalizes Section 1 (Generation Theorem) and Section 7 of *Generating bifix codes in
recurrent languages*:
* the `F = {[]}` edge case (`∅ = A^1 ∩ F`);
* potential `P(X) = ∑_{v ∈ Fac^+(T)} (d - f_X(v)) ≤ ∑_{x ∈ T} C(|x| - 1, 2)`;
* monotonicity along any valid move and the quadratic bound on *every* valid sequence;
* backward induction yielding the Generation Theorem;
* soundness and termination of the computable target-only algorithm `targetMoveSeqC`.
-/

namespace BifixTransformations

private lemma fin_sum_le_sum {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma fin_single_le_sum {α : Type*} {s : Finset α} (f : α → ℕ)
    {a : α} (ha : a ∈ s) : f a ≤ ∑ x ∈ s, f x := by
  classical
  rw [← Finset.add_sum_erase s f ha]
  exact Nat.le_add_right _ _

private lemma eq_of_isPrefix_len_eq {A : Type*} {u v : List A} (h : u <+: v)
    (hlen : u.length = v.length) : u = v := by
  obtain ⟨t, rfl⟩ := h
  have ht : t.length = 0 := by rw [List.length_append] at hlen; omega
  rw [List.eq_nil_of_length_eq_zero ht, List.append_nil]

private lemma eq_of_isSuffix_len_eq {A : Type*} {u v : List A} (h : u <:+ v)
    (hlen : u.length = v.length) : u = v := by
  obtain ⟨t, rfl⟩ := h
  have ht : t.length = 0 := by rw [List.length_append] at hlen; omega
  rw [List.eq_nil_of_length_eq_zero ht, List.nil_append]

/-! ### Edge case `F = {[]}` (§1) -/

lemma empty_maximal_of_not_hasLetter {A : Type*} {F : Set (List A)}
    (hF : IsRecurrentFactorial F) (hno : ¬ HasLetter F) :
    F = {[]} ∧
    (∅ : Set (List A)).Finite ∧
    IsMaximalBifixIn F ∅ ∧
    HasDegree F ∅ 1 ∧
    uniformLayer F 1 = ∅ := by
  have hFeq : F = {[]} := by
    ext v
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hv
      cases v with
      | nil => rfl
      | cons a rest =>
        exfalso
        apply hno
        exact ⟨a, hF.2.1 hv ⟨[], rest, by simp⟩⟩
    · rintro rfl
      obtain ⟨u, hu⟩ := hF.1
      exact hF.2.1 hu (by simp)
  have hmax : IsMaximalBifixIn F ∅ := by
    refine ⟨⟨Set.empty_subset _, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩, ?_⟩
    intro w hwF hwne _
    rw [hFeq, Set.mem_singleton_iff] at hwF
    exact absurd hwF hwne
  have hdeg : HasDegree F ∅ 1 := by
    constructor
    · intro v hv
      rw [hFeq, Set.mem_singleton_iff] at hv
      subst hv
      rw [parseCount_nil ⟨by simp, by simp⟩]
    · exact ⟨[], by rw [hFeq]; rfl, parseCount_nil ⟨by simp, by simp⟩⟩
  have hlayer : uniformLayer F 1 = ∅ := by
    ext v
    simp only [uniformLayer, hFeq, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hlen⟩
    simp at hlen
  exact ⟨hFeq, Set.finite_empty, hmax, hdeg, hlayer⟩

/-! ### `Fintype` finiteness of bounded-length word sets -/

private lemma fin_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hf : ∀ a ∈ s, (f a).Finite) : (⋃ a ∈ s, f a).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (f a).Finite := hf a (Finset.mem_insert_self _ _)
    have h2 : (⋃ x ∈ s, f x).Finite := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    refine (h1.union h2).subset ?_
    intro y hy
    simp only [Set.mem_iUnion, Finset.mem_insert] at hy
    rcases hy with ⟨x, rfl | hx, hyx⟩
    · exact Or.inl hyx
    · exact Or.inr (Set.mem_biUnion hx hyx)

lemma finite_words_of_length_le {A : Type*} [Fintype A] (L : ℕ) :
    {p : List A | p.length ≤ L}.Finite := by
  have hsub : {p : List A | p.length ≤ L} ⊆
      ⋃ k ∈ Finset.range (L + 1), {p : List A | p.length = k} := by
    intro p hp
    exact Set.mem_biUnion (Finset.mem_range.mpr (by change p.length ≤ L at hp; omega)) rfl
  refine (fin_biUnion_finset (Finset.range (L + 1)) _ fun k _ => ?_).subset hsub
  have : Finite {p : List A | p.length = k} :=
    Finite.of_equiv (Fin k → A)
      { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        invFun := fun p i => p.1[i.1]'(by rw [p.2]; exact i.2)
        left_inv := fun f => funext fun i => by simp
        right_inv := fun p => Subtype.ext (List.ext_getElem (by rw [List.length_ofFn]; exact p.2.symm) fun i h1 h2 => by simp) }
  exact Set.toFinite _

lemma facPlus_finite {A : Type*} {T : Set (List A)} (hT : T.Finite) :
    (facPlus T).Finite := by
  classical
  have hsub : facPlus T ⊆
      ⋃ x ∈ hT.toFinset, {v : List A | v <:+: x} := by
    rintro v ⟨_, x, hxT, hinf⟩
    exact Set.mem_biUnion (hT.mem_toFinset.mpr hxT) hinf
  refine (fin_biUnion_finset hT.toFinset _ fun x _ => ?_).subset hsub
  have hfin_sp : {p : ℕ × ℕ | p.1 ≤ x.length ∧ p.2 ≤ x.length}.Finite :=
    (Finset.finite_toSet (Finset.Iic x.length ×ˢ Finset.Iic x.length)).subset
      (fun ⟨i, j⟩ ⟨h1, h2⟩ => by simp [h1, h2])
  refine (hfin_sp.image (fun p => slice x p.1 p.2)).subset ?_
  intro v hv
  obtain ⟨i, j, hij, hj, rfl⟩ := isInfix_iff_exists_slice.mp hv
  exact ⟨(i, j), ⟨le_trans hij hj, hj⟩, rfl⟩

/-! ### Helper: `choose (n - 1) 2` counts strict internal subintervals -/

lemma strict_subintervals_card (n : ℕ) :
    ((Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter (fun p => p.1 < p.2)).card =
      Nat.choose (n - 1) 2 := by
  cases n with
  | zero => simp
  | succ m =>
    change ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => p.1 < p.2)).card =
      Nat.choose m 2
    induction m with
    | zero => simp
    | succ k ih =>
      have hsplit : (Finset.Icc 1 (k + 1) ×ˢ Finset.Icc 1 (k + 1)).filter (fun p => p.1 < p.2) =
          ((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p => p.1 < p.2)) ∪
          ((Finset.Icc 1 k).image (fun i => (i, k + 1))) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hi1, hik⟩, ⟨hj1, hjk⟩⟩, hij⟩
          by_cases hjeq : j = k + 1
          · right; exact ⟨i, ⟨hi1, by omega⟩, rfl, hjeq.symm⟩
          · left; exact ⟨⟨⟨hi1, by omega⟩, ⟨hj1, by omega⟩⟩, hij⟩
        · rintro (⟨⟨⟨hi1, hik⟩, ⟨hj1, hjk⟩⟩, hij⟩ | ⟨a, ⟨ha1, hak⟩, rfl, rfl⟩)
          · exact ⟨⟨⟨hi1, by omega⟩, ⟨hj1, by omega⟩⟩, hij⟩
          · exact ⟨⟨⟨ha1, by omega⟩, ⟨by omega, le_rfl⟩⟩, by omega⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p => p.1 < p.2))
          ((Finset.Icc 1 k).image (fun i => (i, k + 1))) := by
        rw [Finset.disjoint_left]
        rintro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1
        simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at h2
        obtain ⟨_, _, _, rfl⟩ := h2
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Nat.card_Icc]
      have hch : Nat.choose (k + 1) 2 = Nat.choose k 1 + Nat.choose k 2 :=
        Nat.choose_succ_succ k 1
      simp only [Nat.choose_one_right] at hch
      omega

/-! ### Potential bound `P(T) ≤ ∑_{x ∈ T} C(|x| - 1, 2)` (§7) -/

lemma potential_target_le_quadBound {A : Type*} [Fintype A] {F : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    {T : Set (List A)} (hTfin : T.Finite) (hTmax : IsMaximalBifixIn F T)
    {d : ℕ} (hdeg : HasDegree F T d) (S : Finset (List A))
    (hS : (S : Set (List A)) ⊆ facPlus T) :
    potential S d T ≤ quadBound hTfin.toFinset := by
  classical
  obtain ⟨L, hLpos, hL⟩ := maxLen_pos_of_maximal_hasLetter hlet hTfin hTmax
  have hcov : HasCoverageAt F T L := hasCoverage_of_maximal hF hTmax hL hLpos
  obtain ⟨α, hα⟩ := exists_biInfFor hF hlet
  have hocc : ∀ v : List A, v ∈ S → ∃ a b : ℤ, a < b ∧ biSlice α a b = v := by
    intro v hv
    have ⟨hvne, x, hxT, hinf⟩ := hS hv
    have hvF : v ∈ F := hF.2.1 (hTmax.1.1 hxT) hinf
    obtain ⟨a, b, hab, hbv⟩ := exists_biSlice_of_mem hα hvF
    have hlt : a < b := by
      have := List.length_pos_iff.mpr hvne
      have := congrArg List.length hbv; rw [biSlice_length] at this; omega
    exact ⟨a, b, hlt, hbv⟩
  let aOf : ∀ v ∈ S, ℤ := fun v hv => Classical.choose (hocc v hv)
  let bOf : ∀ v ∈ S, ℤ := fun v hv => Classical.choose (Classical.choose_spec (hocc v hv))
  have habOf : ∀ v hv, aOf v hv < bOf v hv ∧ biSlice α (aOf v hv) (bOf v hv) = v :=
    fun v hv => Classical.choose_spec (Classical.choose_spec (hocc v hv))
  let target : Finset (List A × (ℕ × ℕ)) :=
    hTfin.toFinset.biUnion (fun x =>
      ((Finset.Icc 1 (x.length - 1) ×ˢ Finset.Icc 1 (x.length - 1)).filter
        (fun p => p.1 < p.2)).image (fun p => (x, p)))
  have htarget_card : target.card ≤ quadBound hTfin.toFinset := by
    rw [quadBound]
    calc target.card
        ≤ ∑ x ∈ hTfin.toFinset,
            (((Finset.Icc 1 (x.length - 1) ×ˢ Finset.Icc 1 (x.length - 1)).filter
              (fun p => p.1 < p.2)).image (fun p => (x, p))).card := Finset.card_biUnion_le
      _ = ∑ x ∈ hTfin.toFinset, Nat.choose (x.length - 1) 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
              strict_subintervals_card]
  let src : Finset (List A × (ℤ × ℤ)) :=
    S.biUnion (fun v =>
      if hv : v ∈ S then
        ((enclosures_finite_of_le (α := α) hL (habOf v hv).1.le).toFinset).image (fun p => (v, p))
      else ∅)
  have hsrc_card : src.card = potential S d T := by
    rw [potential]
    have hdisj : (S : Set (List A)).PairwiseDisjoint (fun v =>
        if hv : v ∈ S then
          ((enclosures_finite_of_le (α := α) hL (habOf v hv).1.le).toFinset).image (fun p => (v, p))
        else ∅) := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      dsimp only at hp1 hp2
      split_ifs at hp1 hp2 with h1 h2
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
      · simp at hp2
      · simp at hp1
      · simp at hp1
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [dite_eq_left hv, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← enclCount,
      enclCount_eq_sub_parseCount hTmax.1.2 hα hL hcov hdeg (habOf v hv).1.le,
      (habOf v hv).2]
  let φ : List A × (ℤ × ℤ) → List A × (ℕ × ℕ) := fun ⟨v, h, l⟩ =>
    if hv : v ∈ S then
      (biSlice α h l, ((aOf v hv - h).toNat, (bOf v hv - h).toNat))
    else (v, (0, 0))
  have hmaps : Set.MapsTo φ (src : Set _) (target : Set _) := by
    rintro ⟨v, h, l⟩ hp
    simp only [Finset.mem_coe, src, Finset.mem_biUnion] at hp
    obtain ⟨v', hv', hmem⟩ := hp
    rw [dite_eq_left hv'] at hmem
    obtain ⟨⟨h', l'⟩, hmem', heq⟩ := Finset.mem_image.mp hmem
    cases heq
    have ⟨hh, hl, hi⟩ := (enclosures_finite_of_le (α := α) hL (habOf v hv').1.le).mem_toFinset.mp hmem'
    have hlen_x : (biSlice α h l).length = (l - h).toNat := biSlice_length α
    simp only [Finset.mem_coe, target, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc, φ, dite_eq_left hv']
    refine ⟨biSlice α h l, hTfin.mem_toFinset.mpr hi.2,
      ((aOf v hv' - h).toNat, (bOf v hv' - h).toNat),
      ⟨⟨⟨by omega, by have := (habOf v hv').1; omega⟩,
        ⟨by have := (habOf v hv').1; omega, by omega⟩⟩,
        by have := (habOf v hv').1; omega⟩, rfl⟩
  have hinj : Set.InjOn φ (src : Set _) := by
    rintro ⟨v₁, h₁, l₁⟩ hp₁ ⟨v₂, h₂, l₂⟩ hp₂ hfeq
    simp only [Finset.mem_coe, src, Finset.mem_biUnion] at hp₁ hp₂
    obtain ⟨v₁', hv₁', hm₁⟩ := hp₁
    obtain ⟨v₂', hv₂', hm₂⟩ := hp₂
    rw [dite_eq_left hv₁'] at hm₁
    rw [dite_eq_left hv₂'] at hm₂
    obtain ⟨⟨h₁', l₁'⟩, hme₁, heq₁⟩ := Finset.mem_image.mp hm₁
    obtain ⟨⟨h₂', l₂'⟩, hme₂, heq₂⟩ := Finset.mem_image.mp hm₂
    cases heq₁; cases heq₂
    have ⟨hh₁, hl₁, hi₁⟩ := (enclosures_finite_of_le (α := α) hL (habOf v₁ hv₁').1.le).mem_toFinset.mp hme₁
    have ⟨hh₂, hl₂, hi₂⟩ := (enclosures_finite_of_le (α := α) hL (habOf v₂ hv₂').1.le).mem_toFinset.mp hme₂
    dsimp only [φ] at hfeq
    rw [dite_eq_left hv₁', dite_eq_left hv₂'] at hfeq
    have hx_eq : biSlice α h₁ l₁ = biSlice α h₂ l₂ := (Prod.mk.inj hfeq).1
    have h1_eq : (aOf v₁ hv₁' - h₁).toNat = (aOf v₂ hv₂' - h₂).toNat :=
      (Prod.mk.inj (Prod.mk.inj hfeq).2).1
    have h2_eq : (bOf v₁ hv₁' - h₁).toNat = (bOf v₂ hv₂' - h₂).toNat :=
      (Prod.mk.inj (Prod.mk.inj hfeq).2).2
    have hv_eq : v₁ = v₂ := by
      have hs1 : slice (biSlice α h₁ l₁) (aOf v₁ hv₁' - h₁).toNat (bOf v₁ hv₁' - h₁).toNat = v₁ := by
        have hab₁ := (habOf v₁ hv₁').1
        rw [biSlice_slice α (by omega)]
        have ha1 : h₁ + ↑(aOf v₁ hv₁' - h₁).toNat = aOf v₁ hv₁' := by omega
        have hb1 : h₁ + ↑(bOf v₁ hv₁' - h₁).toNat = bOf v₁ hv₁' := by omega
        rw [ha1, hb1]; exact (habOf v₁ hv₁').2
      have hs2 : slice (biSlice α h₂ l₂) (aOf v₂ hv₂' - h₂).toNat (bOf v₂ hv₂' - h₂).toNat = v₂ := by
        have hab₂ := (habOf v₂ hv₂').1
        rw [biSlice_slice α (by omega)]
        have ha2 : h₂ + ↑(aOf v₂ hv₂' - h₂).toNat = aOf v₂ hv₂' := by omega
        have hb2 : h₂ + ↑(bOf v₂ hv₂' - h₂).toNat = bOf v₂ hv₂' := by omega
        rw [ha2, hb2]; exact (habOf v₂ hv₂').2
      rw [← hs1, hx_eq, h1_eq, h2_eq, hs2]
    subst hv_eq
    have hh_eq : h₁ = h₂ := by omega
    subst hh_eq
    have hl_eq : l₁ = l₂ := isInterval_unique_end hTmax.1.2.1 hi₁ hi₂
    subst hl_eq
    rfl
  calc potential S d T = src.card := hsrc_card.symm
    _ ≤ target.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ ≤ quadBound hTfin.toFinset := htarget_card

/-! ### Uniform layer properties -/

lemma uniformLayer_props {A : Type*} [Fintype A] {F : Set (List A)}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F) {d : ℕ} (hd : 1 ≤ d) :
    (uniformLayer F d).Finite ∧
    IsMaximalBifixIn F (uniformLayer F d) ∧
    HasDegree F (uniformLayer F d) d := by
  have hfin : (uniformLayer F d).Finite :=
    (finite_words_of_length_le d).subset fun _ hv => hv.2.le
  have hne : ∀ x ∈ uniformLayer F d, x ≠ [] := fun x hx heq => by
    have := hx.2; rw [heq] at this; simp at this; omega
  have hbifix : IsBifixCode (uniformLayer F d) := by
    refine ⟨⟨hne, ?_⟩, ⟨hne, ?_⟩⟩
    · intro x hx y hy hpref
      exact eq_of_isPrefix_len_eq hpref (by rw [hx.2, hy.2])
    · intro x hx y hy hsuf
      exact eq_of_isSuffix_len_eq hsuf (by rw [hx.2, hy.2])
  have hcov : HasCoverageAt F (uniformLayer F d) d := by
    intro v hvF hvlen
    exact ⟨⟨v, ⟨hvF, hvlen⟩, List.prefix_refl v⟩, ⟨v, ⟨hvF, hvlen⟩, List.suffix_refl v⟩⟩
  have hmax : IsMaximalBifixIn F (uniformLayer F d) :=
    maximal_of_hasCoverage hF ⟨fun _ hv => hv.1, hbifix⟩ hcov
  have hdeg : HasDegree F (uniformLayer F d) d := by
    constructor
    · intro v hvF
      exact parseCount_le_of_prefix_coverage hF hbifix (fun u hu hL => (hcov u hu hL).1) hvF
    · obtain ⟨a, haF⟩ := hlet
      have hlong : ∀ n : ℕ, ∃ z ∈ F, n ≤ z.length := by
        intro n
        induction n with
        | zero => exact ⟨[], hF.2.1 haF (by simp), Nat.zero_le _⟩
        | succ k ih =>
          obtain ⟨z, hzF, hzk⟩ := ih
          obtain ⟨t, htF⟩ := hF.2.2 hzF haF
          exact ⟨z ++ t ++ [a], htF, by simp; omega⟩
      obtain ⟨z, hzF, hzd⟩ := hlong d
      refine ⟨z.take d, hF.2.1 hzF (List.take_prefix d z).isInfix, ?_⟩
      have hlen : (z.take d).length = d := by rw [List.length_take, Nat.min_eq_left hzd]
      have hmem : z.take d ∈ uniformLayer F d := ⟨hF.2.1 hzF (List.take_prefix d z).isInfix, hlen⟩
      rw [parseCount_of_min_codeword hbifix hmem (fun y hy => by rw [hlen, hy.2]), hlen]
  exact ⟨hfin, hmax, hdeg⟩


/-! ### Monotonicity, containment, and quadratic bound on every valid sequence (§1 & §7) -/

lemma validMoveChain_props {A : Type*} {F : Set (List A)} {d : ℕ}
    {ws : List (List A)} {B Z : Set (List A)}
    (h : ValidMoveChain F d ws B Z) :
    Z.Finite ∧ IsMaximalBifixIn F Z ∧ HasDegree F Z d := by
  induction h with
  | nil hfin hmax hdeg => exact ⟨hfin, hmax, hdeg⟩
  | cons _ _ _ _ _ _ ih => exact ih

lemma validMoveChain_parseCount_le {A : Type*} {F : Set (List A)} {d : ℕ}
    (hF : IsFactorial F) {ws : List (List A)} {B Z : Set (List A)}
    (h : ValidMoveChain F d ws B Z) {v : List A} (hvF : v ∈ F) :
    parseCount Z v ≤ parseCount B v := by
  induction h with
  | nil _ _ _ => exact le_rfl
  | cons _ hmax _ hw hY _ ih =>
    have hstep := parseCount_modifiedMove_add_flankless hF hmax.1.2 hw hvF
    rw [← hY] at hstep
    exact le_trans ih (by omega)

lemma validMoveChain_intermediate_facPlus {A : Type*} [Fintype A] {F : Set (List A)} {d : ℕ}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    {ws : List (List A)} {B Z : Set (List A)}
    (h : ValidMoveChain F d ws B Z) :
    IntermediateWordsIn F (facPlus Z) ws B := by
  induction h with
  | @nil B _ hmax _ =>
    exact IntermediateWordsIn.nil fun x hx => ⟨hmax.1.2.1.1 x hx, x, hx, List.infix_refl x⟩
  | @cons w ws B Y Z hfin hmax hdeg hw hY hrest ih =>
    refine IntermediateWordsIn.cons ?_ (hY ▸ ih)
    intro x hxB
    have hYprops : Y.Finite ∧ IsMaximalBifixIn F Y ∧ HasDegree F Y d := by
      cases hrest with
      | nil hf hm hd => exact ⟨hf, hm, hd⟩
      | cons hf hm hd _ _ _ => exact ⟨hf, hm, hd⟩
    obtain ⟨y, hyY, hxy⟩ := containment_of_validMove hF hlet hfin hmax hdeg hw (by rw [← hY]; exact hYprops) x hxB
    have hyS : y ∈ facPlus Z := by
      rw [← hY] at hyY
      cases ih with
      | nil hs => exact hs hyY
      | cons hs _ => exact hs hyY
    obtain ⟨_, z, hzZ, hyz⟩ := hyS
    exact ⟨hmax.1.2.1.1 x hxB, z, hzZ, hxy.trans hyz⟩

lemma validMoveChain_length_le_potential_diff {A : Type*} [Fintype A] {F : Set (List A)} {d : ℕ}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    {ws : List (List A)} {B Z : Set (List A)}
    (h : ValidMoveChain F d ws B Z) (S : Finset (List A))
    (hS_sub : (S : Set (List A)) ⊆ F) (hfac_sub : facPlus Z ⊆ (S : Set (List A))) :
    ws.length + potential S d B ≤ potential S d Z := by
  induction h with
  | nil _ _ _ => simp
  | @cons w ws B Y Z hfin hmax hdeg hw hY hrest ih =>
    have hYprops : Y.Finite ∧ IsMaximalBifixIn F Y ∧ HasDegree F Y d := by
      cases hrest with
      | nil hf hm hd => exact ⟨hf, hm, hd⟩
      | cons hf hm hd _ _ _ => exact ⟨hf, hm, hd⟩
    have hw_in_Y : w ∈ Y := by
      rw [hY]
      refine ⟨Or.inl (Or.inr rfl), ?_⟩
      rintro (⟨g, hg, heq⟩ | ⟨u, hu, heq⟩)
      · have h1 := List.length_pos_iff.mpr (leftQ_ne_nil hmax.1.2 hw hg)
        have h2 := congrArg List.length heq; rw [List.length_append] at h2; omega
      · have h1 := List.length_pos_iff.mpr (rightQ_ne_nil hmax.1.2 hw hu)
        have h2 := congrArg List.length heq; rw [List.length_append] at h2; omega
    have hw_in_S : w ∈ S := by
      have hinter := validMoveChain_intermediate_facPlus hF hlet hrest
      have hwZ : w ∈ facPlus Z := by
        cases hinter with
        | nil hs => exact hs hw_in_Y
        | cons hs _ => exact hs hw_in_Y
      exact hfac_sub hwZ
    have hmono : ∀ v ∈ S, d - parseCount B v ≤ d - parseCount Y v := by
      intro v hv
      have hstep := parseCount_modifiedMove_add_flankless hF.2.1 hmax.1.2 hw (hS_sub hv)
      rw [← hY] at hstep
      omega
    have hw_strict : d - parseCount B w + 1 ≤ d - parseCount Y w := by
      have hstep := parseCount_modifiedMove_add_flankless hF.2.1 hmax.1.2 hw (hS_sub hw_in_S)
      rw [← hY, flanklessCount_w_eq_one hmax.1.2 hw] at hstep
      have hle_d := hdeg.1 w (hS_sub hw_in_S)
      omega
    have hpot_step : potential S d B + 1 ≤ potential S d Y := by
      classical
      simp only [potential]
      rw [← Finset.add_sum_erase S (fun v => d - parseCount B v) hw_in_S,
        ← Finset.add_sum_erase S (fun v => d - parseCount Y v) hw_in_S]
      have hsum_le : ∑ v ∈ S.erase w, (d - parseCount B v) ≤ ∑ v ∈ S.erase w, (d - parseCount Y v) :=
        fin_sum_le_sum _ _ _ fun v hv => hmono v (Finset.mem_of_mem_erase hv)
      omega
    have hrest_bd := ih hfac_sub
    simp only [List.length_cons]
    omega

theorem any_validMoveChain_length_le {A : Type*} [Fintype A] {F T : Set (List A)} {d : ℕ}
    (hF : IsRecurrentFactorial F) (hlet : HasLetter F)
    (hTfin : T.Finite) (hTmax : IsMaximalBifixIn F T) (hTdeg : HasDegree F T d)
    {ws : List (List A)} (h : ValidMoveChain F d ws (uniformLayer F d) T) :
    ws.length ≤ quadBound hTfin.toFinset ∧
    IntermediateWordsIn F (facPlus T) ws (uniformLayer F d) := by
  have hSfin : (facPlus T).Finite := facPlus_finite hTfin
  have hS_sub : (hSfin.toFinset : Set (List A)) ⊆ F := by
    intro v hv
    obtain ⟨_, x, hxT, hinf⟩ := hSfin.mem_toFinset.mp hv
    exact hF.2.1 (hTmax.1.1 hxT) hinf
  have hdiff := validMoveChain_length_le_potential_diff hF hlet h hSfin.toFinset hS_sub
    (by rw [hSfin.coe_toFinset])
  have hpot := potential_target_le_quadBound hF hlet hTfin hTmax hTdeg hSfin.toFinset
    (by rw [hSfin.coe_toFinset])
  exact ⟨by omega, validMoveChain_intermediate_facPlus hF hlet h⟩

/-! ### Helper: append valid chains and intermediate-word witnesses -/

lemma validMoveChain_append {A : Type*} {F : Set (List A)} {d : ℕ}
    {ws₁ ws₂ : List (List A)} {B Y Z : Set (List A)}
    (h1 : ValidMoveChain F d ws₁ B Y) (h2 : ValidMoveChain F d ws₂ Y Z) :
    ValidMoveChain F d (ws₁ ++ ws₂) B Z := by
  induction h1 with
  | nil _ _ _ => simpa using h2
  | cons hf hm hd hw hY _ ih => exact ValidMoveChain.cons hf hm hd hw hY (ih h2)

lemma intermediateWordsIn_append {A : Type*} {F S : Set (List A)} {d : ℕ}
    {ws₁ ws₂ : List (List A)} {B Y : Set (List A)}
    (h1 : ValidMoveChain F d ws₁ B Y)
    (hi1 : IntermediateWordsIn F S ws₁ B)
    (hi2 : IntermediateWordsIn F S ws₂ Y) :
    IntermediateWordsIn F S (ws₁ ++ ws₂) B := by
  induction h1 with
  | nil _ _ _ => simpa using hi2
  | cons _ _ _ _ hY _ ih =>
    cases hi1 with
    | cons hsub hrest =>
      rw [← hY] at hrest; exact IntermediateWordsIn.cons hsub (by rw [← hY]; exact ih hrest hi2)

/-! ### Generation Theorem (§1) -/

theorem generation_theorem_proved {A : Type*} [Fintype A] {F T : Set (List A)} {d : ℕ}
    (hF : IsRecurrentFactorial F)
    (hTfin : T.Finite) (hTmax : IsMaximalBifixIn F T) (hTdeg : HasDegree F T d) :
    (¬ HasLetter F → F = {[]} ∧ d = 1 ∧ T = uniformLayer F 1) ∧
    (HasLetter F → 1 ≤ d ∧
      ∃ ws : List (List A),
        ValidMoveChain F d ws (uniformLayer F d) T ∧
        IntermediateWordsIn F (facPlus T) ws (uniformLayer F d) ∧
        ws.length ≤ quadBound hTfin.toFinset) := by
  constructor
  · intro hno
    obtain ⟨hFeq, _, _, hdeg0, hlayer⟩ := empty_maximal_of_not_hasLetter hF hno
    have hd1 : d = 1 := by
      obtain ⟨v₁, hv₁, hf₁⟩ := hTdeg.2
      rw [hFeq, Set.mem_singleton_iff] at hv₁; subst hv₁
      rw [parseCount_nil hTmax.1.2.1] at hf₁; exact hf₁.symm
    have hTeq : T = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hxT
      have hxF := hTmax.1.1 hxT
      rw [hFeq, Set.mem_singleton_iff] at hxF
      exact hTmax.1.2.1.1 x hxT hxF
    exact ⟨hFeq, hd1, by rw [hTeq, hlayer]⟩
  · intro hlet
    have hd_pos : 1 ≤ d := by
      obtain ⟨v, _, hv⟩ := hTdeg.2
      have := parseCount_pos hTmax.1.2.1 v
      omega
    have hSfin : (facPlus T).Finite := facPlus_finite hTfin
    have hS_sub : (hSfin.toFinset : Set (List A)) ⊆ F := by
      intro v hv
      obtain ⟨_, x, hxT, hinf⟩ := hSfin.mem_toFinset.mp hv
      exact hF.2.1 (hTmax.1.1 hxT) hinf
    have hback : ∀ (n : ℕ) (X : Set (List A)),
        X.Finite → IsMaximalBifixIn F X → HasDegree F X d →
        X ⊆ facPlus T → potential hSfin.toFinset d X ≤ n →
        ∃ ws : List (List A),
          ValidMoveChain F d ws (uniformLayer F d) X ∧
          IntermediateWordsIn F (facPlus T) ws (uniformLayer F d) ∧
          ws.length ≤ potential hSfin.toFinset d X := by
      intro n
      induction n with
      | zero =>
        intro X hXfin hXmax hXdeg hXsub hpot0
        by_cases hlayer : X = uniformLayer F d
        · subst hlayer
          exact ⟨[], ValidMoveChain.nil hXfin hXmax hXdeg, IntermediateWordsIn.nil hXsub, by simp⟩
        · exfalso
          have hne := exists_internal_of_ne_uniformLayer hF hlet hXfin hXmax hXdeg hlayer
          obtain ⟨w, hw⟩ := exists_longestInternal hXfin hne
          obtain ⟨hBfin, hBfac, hBmax, hBdeg, hproper, hinv⟩ :=
            predecessor_props hF hlet hXfin hXmax hXdeg hw
          have hwS : w ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr (hXsub hw.1.1)
          have hstep := parseCount_modifiedMove_add_flankless hF.2.1 hBmax.1.2 hproper (hS_sub hwS)
          rw [hinv, flanklessCount_w_eq_one hBmax.1.2 hproper] at hstep
          have hBle := hBdeg.1 w (hS_sub hwS)
          have hpos : 0 < potential hSfin.toFinset d X :=
            lt_of_lt_of_le (by omega : 0 < d - parseCount X w)
              (fin_single_le_sum (fun v => d - parseCount X v) hwS)
          omega
      | succ k ih =>
        intro X hXfin hXmax hXdeg hXsub hpot_le
        by_cases hlayer : X = uniformLayer F d
        · subst hlayer
          exact ⟨[], ValidMoveChain.nil hXfin hXmax hXdeg, IntermediateWordsIn.nil hXsub, by simp⟩
        · have hne := exists_internal_of_ne_uniformLayer hF hlet hXfin hXmax hXdeg hlayer
          obtain ⟨w, hw⟩ := exists_longestInternal hXfin hne
          obtain ⟨hBfin, hBfac, hBmax, hBdeg, hproper, hinv⟩ :=
            predecessor_props hF hlet hXfin hXmax hXdeg hw
          have hBsub : predecessorSet X d w ⊆ facPlus T := fun p hp => by
            obtain ⟨x, hxX, hinf⟩ := hBfac p hp
            obtain ⟨_, t, htT, hxt⟩ := hXsub hxX
            exact ⟨hBmax.1.2.1.1 p hp, t, htT, hinf.trans hxt⟩
          have hwS : w ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr (hXsub hw.1.1)
          have hpot_drop : potential hSfin.toFinset d (predecessorSet X d w) + 1 ≤
              potential hSfin.toFinset d X := by
            classical
            simp only [potential]
            rw [← Finset.add_sum_erase hSfin.toFinset (fun v => d - parseCount (predecessorSet X d w) v) hwS,
              ← Finset.add_sum_erase hSfin.toFinset (fun v => d - parseCount X v) hwS]
            have hstep_w := parseCount_modifiedMove_add_flankless hF.2.1 hBmax.1.2 hproper (hS_sub hwS)
            rw [hinv, flanklessCount_w_eq_one hBmax.1.2 hproper] at hstep_w
            have hBle := hBdeg.1 w (hS_sub hwS)
            have hsum_le : ∑ v ∈ hSfin.toFinset.erase w, (d - parseCount (predecessorSet X d w) v) ≤
                ∑ v ∈ hSfin.toFinset.erase w, (d - parseCount X v) :=
              fin_sum_le_sum _ _ _ fun v hv => by
                have hst := parseCount_modifiedMove_add_flankless hF.2.1 hBmax.1.2 hproper
                  (hS_sub (Finset.mem_of_mem_erase hv))
                rw [hinv] at hst; omega
            omega
          obtain ⟨ws, hchain, hinter, hlen⟩ := ih _ hBfin hBmax hBdeg hBsub (by omega)
          have hlast_chain : ValidMoveChain F d [w] (predecessorSet X d w) X :=
            ValidMoveChain.cons hBfin hBmax hBdeg hproper hinv.symm
              (ValidMoveChain.nil hXfin hXmax hXdeg)
          have hlast_inter : IntermediateWordsIn F (facPlus T) [w] (predecessorSet X d w) :=
            IntermediateWordsIn.cons hBsub (IntermediateWordsIn.nil (hinv.symm ▸ hXsub))
          refine ⟨ws ++ [w], validMoveChain_append hchain hlast_chain,
            intermediateWordsIn_append hchain hinter hlast_inter, by simp [List.length_append]; omega⟩
    have hTsub : T ⊆ facPlus T := fun x hxT => ⟨hTmax.1.2.1.1 x hxT, x, hxT, List.infix_refl x⟩
    have hpot_bd := potential_target_le_quadBound hF hlet hTfin hTmax hTdeg hSfin.toFinset
      (by rw [hSfin.coe_toFinset])
    obtain ⟨ws, hchain, hinter, hlen⟩ := hback (potential hSfin.toFinset d T) T hTfin hTmax hTdeg hTsub le_rfl
    exact ⟨hd_pos, ws, hchain, hinter, le_trans hlen hpot_bd⟩

/-! ### Soundness & termination of the computable target-only algorithm (§7) -/

lemma maxByLen_spec {A : Type*} (L : List (List A)) :
    (maxByLen L = none ↔ L = []) ∧
    ∀ x, maxByLen L = some x → x ∈ L ∧ ∀ y ∈ L, y.length ≤ x.length := by
  induction L with
  | nil => simp [maxByLen]
  | cons a as ih =>
    simp only [maxByLen]
    cases h : maxByLen as with
    | none =>
      have has : as = [] := ih.1.mp h
      subst has; simp
    | some y =>
      obtain ⟨hy, hymax⟩ := ih.2 y h
      by_cases hle : y.length ≤ a.length
      · simp only [hle, ↓reduceIte]
        refine ⟨by simp, fun x hx => ?_⟩
        cases hx
        exact ⟨List.mem_cons_self, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact le_rfl
          · exact le_trans (hymax z hz') hle⟩
      · simp only [hle, ↓reduceIte]
        refine ⟨by simp, fun x hx => ?_⟩
        cases hx
        exact ⟨List.mem_cons_of_mem _ hy, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · omega
          · exact hymax z hz'⟩

lemma parseCountC_eq_parseCount {A : Type*} [DecidableEq A] {X : List (List A)}
    (hpref : IsPrefixCode {x | x ∈ X}) (v : List A) :
    parseCountC X v = parseCount {x | x ∈ X} v := by
  rw [parseCount_eq_prefixNoCodeSuffix hpref v, parseCountC]
  let p : ℕ → Bool := fun k => X.all (fun x => !isSuffixB x (v.take k))
  have hnodup : ((List.range (v.length + 1)).filter p).Nodup :=
    List.nodup_range.filter p
  have hset : (((List.range (v.length + 1)).filter p).toFinset : Set ℕ) =
      prefixNoCodeSuffix {x | x ∈ X} v := by
    ext k
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range, p,
      List.all_eq_true, Bool.not_eq_true', isSuffixB, decide_eq_false_iff_not,
      prefixNoCodeSuffix, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hk, hall⟩; exact ⟨by omega, fun x hx => hall x hx⟩
    · rintro ⟨hk, hall⟩; exact ⟨by omega, fun x hx => hall x hx⟩
  rw [← hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]

lemma internalOffsetsC_mem {A : Type*} [DecidableEq A] (x w : List A) (i : ℕ) :
    i ∈ internalOffsetsC x w ↔ isInternalOffset x w i := by
  simp only [internalOffsetsC, List.mem_filter, List.mem_range, decide_eq_true_eq, isInternalOffset]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by have := h.2.1; omega, h⟩⟩

lemma isInternalC_spec {A : Type*} [DecidableEq A] (X : List (List A)) (w : List A) :
    isInternalC X w = true ↔ ∃ x ∈ X, IsStrictFactor w x := by
  simp only [isInternalC, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨x, hxX, hne⟩
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    have ⟨h1, h2, h3⟩ := (internalOffsetsC_mem x w i).mp hi
    exact ⟨x, hxX, isStrictFactor_iff_exists_offset.mpr ⟨i, h1, h2, h3⟩⟩
  · rintro ⟨x, hxX, hst⟩
    obtain ⟨i, h1, h2, h3⟩ := isStrictFactor_iff_exists_offset.mp hst
    refine ⟨x, hxX, List.ne_nil_of_mem ((internalOffsetsC_mem x w i).mpr ⟨h1, h2, h3⟩)⟩

lemma longestInternalC_spec {A : Type*} [DecidableEq A] (X : List (List A)) :
    (longestInternalC X = none ↔ internalCodewords {x | x ∈ X} = ∅) ∧
    ∀ w, longestInternalC X = some w → IsLongestInternal {x | x ∈ X} w := by
  have hf := maxByLen_spec (X.filter (fun w => isInternalC X w))
  constructor
  · rw [longestInternalC, hf.1, Set.eq_empty_iff_forall_notMem]
    simp only [internalCodewords, Set.mem_ofPred_eq, List.filter_eq_nil_iff]
    constructor
    · rintro hall w ⟨hwX, hst⟩
      exact absurd ((isInternalC_spec X w).mpr hst) (hall w hwX)
    · intro hno w hwX hb
      exact hno w ⟨hwX, (isInternalC_spec X w).mp hb⟩
  · intro w hw
    obtain ⟨hwm, hmax⟩ := hf.2 w hw
    have ⟨hwX, hwint⟩ := List.mem_filter.mp hwm
    refine ⟨⟨hwX, (isInternalC_spec X w).mp hwint⟩, fun u ⟨huX, hust⟩ => ?_⟩
    exact hmax u (List.mem_filter.mpr ⟨huX, (isInternalC_spec X u).mpr hust⟩)

private lemma zip_marks_aux {w L : ℕ} (hw : 0 < w) :
    ∀ (ms : List ℕ) (a : ℕ),
      (a :: ms).Pairwise (· < ·) →
      (∀ i ∈ ms, i + w < L) → a + w < L →
      ∀ s e : ℕ,
        (s, e) ∈ (a :: ms).zip (ms.map (· + w) ++ [L]) ↔
          s < e ∧ e ≤ L ∧ (s = a ∨ e = L ∨ s + w < e) ∧
          (s = a ∨ s ∈ ms) ∧ (e = L ∨ w ≤ e ∧ e - w ∈ ms) ∧
          ∀ i ∈ ms, ¬ (s < i ∧ i + w < e) := by
  intro ms
  induction ms with
  | nil =>
    intro a _ _ haL s e
    simp only [List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false, IsEmpty.forall_iff,
      implies_true, and_true]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨by omega, le_rfl, Or.inl rfl, rfl, Or.inl rfl⟩
    · rintro ⟨_, _, _, rfl, rfl | ⟨_, h⟩⟩
      · exact ⟨rfl, rfl⟩
      · simp at h
  | cons m rest ih =>
    intro a hpw hbnd haL s e
    have ⟨ha_lt, hrest_pw⟩ := List.pairwise_cons.mp hpw
    have ham : a < m := ha_lt m (by simp)
    have hmL : m + w < L := hbnd m (by simp)
    have hrest_b : ∀ i ∈ rest, i + w < L := fun i hi => hbnd i (by simp [hi])
    have hih := ih m hrest_pw hrest_b hmL s e
    simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | hmem)
      · refine ⟨by omega, by omega, Or.inl rfl, Or.inl rfl,
          Or.inr ⟨by omega, by simp⟩, ?_⟩
        intro i hi
        rcases hi with rfl | hi'
        · omega
        · have := (List.pairwise_cons.mp hrest_pw).1 i hi'; omega
      · obtain ⟨hse, heL, hmid, hs, he, hno⟩ := hih.mp hmem
        refine ⟨hse, heL, ?_, ?_, ?_, ?_⟩
        · rcases hmid with rfl | rfl | hlt
          · exact Or.inr (Or.inr (by
              rcases he with rfl | ⟨hwle, hew⟩
              · omega
              · have := (List.pairwise_cons.mp hrest_pw).1 (e - w) hew; omega))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hlt)
        · rcases hs with rfl | hs'
          · exact Or.inr (by simp)
          · exact Or.inr (Or.inr hs')
        · rcases he with rfl | ⟨hwle, hew⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hwle, by simp [hew]⟩
        · intro i hi
          rcases hi with rfl | hi'
          · rcases hs with rfl | hs'
            · omega
            · have := (List.pairwise_cons.mp hrest_pw).1 s hs'; omega
          · exact hno i hi'
    · rintro ⟨hse, heL, hmid, hs, he, hno⟩
      rcases hs with rfl | hs'
      · left
        rcases he with rfl | ⟨hwle, hew⟩
        · exfalso; exact hno m (by simp) ⟨ham, hmL⟩
        · rcases hew with heq | hmem'
          · exact ⟨rfl, by omega⟩
          · exfalso
            have := (List.pairwise_cons.mp hrest_pw).1 (e - w) hmem'
            exact hno m (by simp) ⟨ham, by omega⟩
      · right
        apply hih.mpr
        refine ⟨hse, heL, ?_, ?_, ?_, fun i hi => hno i (by simp [hi])⟩
        · rcases hs' with rfl | hs''
          · exact Or.inl rfl
          · rcases hmid with h0 | hL' | hlt
            · exfalso; have := ha_lt s (by simp [hs'']); omega
            · exact Or.inr (Or.inl hL')
            · exact Or.inr (Or.inr hlt)
        · rcases hs' with rfl | hs''
          · exact Or.inl rfl
          · exact Or.inr hs''
        · rcases he with rfl | ⟨hwle, hew⟩
          · exact Or.inl rfl
          · rcases hew with heq | hmem'
            · exfalso
              rcases hs' with rfl | hs''
              · rcases hmid with h0 | hL' | hlt <;> omega
              · have := (List.pairwise_cons.mp hrest_pw).1 s hs''; omega
            · exact Or.inr ⟨hwle, hmem'⟩

lemma predecessorC_eq_predecessorSet {A : Type*} [DecidableEq A]
    (XL : List (List A)) (hnd : XL.Nodup) (hpref : IsPrefixCode {x | x ∈ XL})
    (d : ℕ) (w : List A) (hw_pos : 0 < w.length) :
    {p | p ∈ predecessorC XL d w} = predecessorSet {x | x ∈ XL} d w := by
  ext p
  simp only [predecessorC, List.mem_eraseDups, List.mem_flatMap, List.mem_map,
    predecessorSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx_er, ⟨s, e⟩, hmem_zip, rfl⟩
    have hxXL : x ∈ XL := List.mem_of_mem_erase hx_er
    have hxne : x ≠ w := by
      rintro rfl; exact absurd hx_er (hnd.not_mem_erase)
    have hL : 0 < x.length := List.length_pos_iff.mpr (hpref.1 x hxXL)
    set ms := (internalOffsetsC x w).filter (fun i => parseCountC XL (x.take (i + w.length)) == d)
    have hpw : (0 :: ms).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨fun i hi => ?_, (List.pairwise_lt_range.filter _).filter _⟩
      exact (internalOffsetsC_mem x w i).mp (List.mem_of_mem_filter hi) |>.1
    have hbnd : ∀ i ∈ ms, i + w.length < x.length := fun i hi =>
      ((internalOffsetsC_mem x w i).mp (List.mem_of_mem_filter hi)).2.1
    have hms_spec : ∀ i, i ∈ ms ↔ isInternalOffset x w i ∧ parseCount {y | y ∈ XL} (x.take (i + w.length)) = d := by
      intro i; simp [ms, internalOffsetsC_mem, parseCountC_eq_parseCount hpref]
    cases hms : ms with
    | nil =>
      simp only [hms, List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton, Prod.mk.injEq] at hmem_zip
      obtain ⟨rfl, rfl⟩ := hmem_zip
      refine ⟨x, hxXL, hxne, 0, x.length, hL, le_rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
      intro i _ _ hi_off hpc
      have : i ∈ ms := (hms_spec i).mpr ⟨hi_off, hpc⟩
      rw [hms] at this; exact absurd this List.not_mem_nil
    | cons m rest =>
      have hwL : 0 + w.length < x.length := by
        have := hbnd m (by rw [hms]; simp); omega
      rw [hms] at hpw hbnd
      rw [hms] at hmem_zip
      obtain ⟨hse, heL, hmid, hs, he, hno⟩ :=
        (zip_marks_aux hw_pos (m :: rest) 0 hpw hbnd hwL s e).mp hmem_zip
      refine ⟨x, hxXL, hxne, s, e, hse, heL, rfl, hmid, ?_, ?_, ?_⟩
      · rcases hs with rfl | hs'
        · exact Or.inl rfl
        · exact Or.inr ((hms_spec s).mp (by rwa [hms]))
      · rcases he with rfl | ⟨hwle, he'⟩
        · exact Or.inl rfl
        · have ⟨h1, h2⟩ := (hms_spec (e - w.length)).mp (by rwa [hms])
          rw [Nat.sub_add_cancel hwle] at h2
          exact Or.inr ⟨hwle, h1, h2⟩
      · intro i hsi hie hi_off hpc
        exact hno i (by rw [← hms]; exact (hms_spec i).mpr ⟨hi_off, hpc⟩) ⟨hsi, hie⟩
  · rintro ⟨x, hxXL, hxne, s, e, hse, heL, rfl, hmid, hs, he, hno⟩
    have hL : 0 < x.length := List.length_pos_iff.mpr (hpref.1 x hxXL)
    set ms := (internalOffsetsC x w).filter (fun i => parseCountC XL (x.take (i + w.length)) == d)
    have hpw : (0 :: ms).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨fun i hi => ?_, (List.pairwise_lt_range.filter _).filter _⟩
      exact (internalOffsetsC_mem x w i).mp (List.mem_of_mem_filter hi) |>.1
    have hbnd : ∀ i ∈ ms, i + w.length < x.length := fun i hi =>
      ((internalOffsetsC_mem x w i).mp (List.mem_of_mem_filter hi)).2.1
    have hms_spec : ∀ i, i ∈ ms ↔ isInternalOffset x w i ∧ parseCount {y | y ∈ XL} (x.take (i + w.length)) = d := by
      intro i; simp [ms, internalOffsetsC_mem, parseCountC_eq_parseCount hpref]
    refine ⟨x, (List.mem_erase_of_ne hxne).mpr hxXL, (s, e), ?_, rfl⟩
    cases hms : ms with
    | nil =>
      change (s, e) ∈ (0 :: ms).zip (ms.map (· + w.length) ++ [x.length])
      rw [hms]
      simp only [List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton, Prod.mk.injEq]
      have hs0 : s = 0 := by
        rcases hs with rfl | hs'
        · rfl
        · have := (hms_spec s).mpr hs'; rw [hms] at this; exact absurd this List.not_mem_nil
      have he0 : e = x.length := by
        rcases he with rfl | ⟨hwle, he', hepc⟩
        · rfl
        · rw [← Nat.sub_add_cancel hwle] at hepc
          have := (hms_spec (e - w.length)).mpr ⟨he', hepc⟩; rw [hms] at this; exact absurd this List.not_mem_nil
      exact ⟨hs0, he0⟩
    | cons m rest =>
      have hwL : 0 + w.length < x.length := by
        have := hbnd m (by rw [hms]; simp); omega
      change (s, e) ∈ (0 :: ms).zip (ms.map (· + w.length) ++ [x.length])
      rw [hms] at hpw hbnd ⊢
      refine (zip_marks_aux hw_pos (m :: rest) 0 hpw hbnd hwL s e).mpr ⟨hse, heL, hmid, ?_, ?_, ?_⟩
      · rcases hs with rfl | hs'
        · exact Or.inl rfl
        · exact Or.inr (by rw [← hms]; exact (hms_spec s).mpr hs')
      · rcases he with rfl | ⟨hwle, he', hepc⟩
        · exact Or.inl rfl
        · rw [← Nat.sub_add_cancel hwle] at hepc
          exact Or.inr ⟨hwle, by rw [← hms]; exact (hms_spec (e - w.length)).mpr ⟨he', hepc⟩⟩
      · intro i hi ⟨hsi, hie⟩
        have ⟨hi_off, hipc⟩ := (hms_spec i).mp (by rwa [hms])
        exact hno i hsi hie hi_off hipc

lemma degreeC_eq_degree {A : Type*} [Fintype A] [DecidableEq A]
    {F : Set (List A)} (hF : IsRecurrentFactorial F)
    (TL : List (List A)) (hTmax : IsMaximalBifixIn F {x | x ∈ TL})
    {d : ℕ} (hTdeg : HasDegree F {x | x ∈ TL} d) :
    degreeC TL = d := by
  rw [degreeC]
  cases h : maxByLen TL with
  | none =>
    have hTL : TL = [] := (maxByLen_spec TL).1.mp h
    subst hTL
    have hno : ¬ HasLetter F := by
      rintro ⟨a, haF⟩
      have := hTmax.2 [a] haF (by simp) ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
      simp at this
    obtain ⟨hFeq, _, _, _, _⟩ := empty_maximal_of_not_hasLetter hF hno
    obtain ⟨v, hvF, hv⟩ := hTdeg.2
    rw [hFeq, Set.mem_singleton_iff] at hvF; subst hvF
    rw [parseCount_nil hTmax.1.2.1] at hv; exact hv
  | some x =>
    obtain ⟨hxTL, hxmax⟩ := (maxByLen_spec TL).2 x h
    have hL : ∀ y ∈ ({x | x ∈ TL} : Set (List A)), y.length ≤ x.length := fun y hy => hxmax y hy
    have hLpos : 0 < x.length := List.length_pos_iff.mpr (hTmax.1.2.1.1 x hxTL)
    have hcov : HasCoverageAt F {x | x ∈ TL} x.length := hasCoverage_of_maximal hF hTmax hL hLpos
    have hlet : HasLetter F := by
      match x, hxTL, hLpos with
      | a :: as, hxTL', _ => exact ⟨a, hF.2.1 (hTmax.1.1 hxTL') ⟨[], as, by simp⟩⟩
    obtain ⟨α, hα⟩ := exists_biInfFor hF hlet
    obtain ⟨a, b, hab, hbv⟩ := exists_biSlice_of_mem hα (hTmax.1.1 hxTL)
    have hlen_ab : (x.length : ℤ) ≤ b - a := by
      have := congrArg List.length hbv; rw [biSlice_length] at this; omega
    have h1 := enclCount_add_parseCount_eq_degree hTmax.1.2 hα hL hcov hTdeg hab
    have h2 := enclCount_eq_zero_of_long (α := α) hL hlen_ab
    dsimp only
    rw [parseCountC_eq_parseCount hTmax.1.2.1 x, ← hbv]
    omega

lemma quadBoundC_eq_quadBound {A : Type*} [DecidableEq A] (TL : List (List A))
    (hfin : ({x | x ∈ TL} : Set (List A)).Finite) :
    quadBoundC TL = quadBound hfin.toFinset := by
  rw [quadBoundC, quadBound]
  have hnd : TL.eraseDups.Nodup := List.nodup_eraseDups
  have heq_f : TL.eraseDups.toFinset = hfin.toFinset := by
    ext x; simp [List.mem_eraseDups, hfin.mem_toFinset]
  rw [← heq_f, ← List.sum_toFinset (fun x => Nat.choose (x.length - 1) 2) hnd]

theorem targetMoveSeqC_sound {A : Type*} [Fintype A] [DecidableEq A]
    {F : Set (List A)} (hF : IsRecurrentFactorial F)
    (TL : List (List A)) (hTmax : IsMaximalBifixIn F {x | x ∈ TL})
    {d : ℕ} (hTdeg : HasDegree F {x | x ∈ TL} d) :
    let T := {x | x ∈ TL}
    let ws := targetMoveSeqC TL
    degreeC TL = d ∧
    ValidMoveChain F d ws (uniformLayer F d) T ∧
    IntermediateWordsIn F (facPlus T) ws (uniformLayer F d) ∧
    ws.length ≤ quadBoundC TL := by
  intro T ws
  have hTfin : T.Finite := Set.toFinite (TL.toFinset : Set (List A)) |>.subset fun x hx => by
    simp [T] at hx ⊢; exact hx
  have hdegC : degreeC TL = d := degreeC_eq_degree hF TL hTmax hTdeg
  have hqb : quadBoundC TL = quadBound hTfin.toFinset := quadBoundC_eq_quadBound TL hTfin
  by_cases hlet : HasLetter F
  · have hSfin : (facPlus T).Finite := facPlus_finite hTfin
    have hS_sub : (hSfin.toFinset : Set (List A)) ⊆ F := by
      intro v hv; obtain ⟨_, x, hxT, hinf⟩ := hSfin.mem_toFinset.mp hv
      exact hF.2.1 (hTmax.1.1 hxT) hinf
    have hbuild_ok : ∀ (fuel : ℕ) (XL : List (List A)),
        let X := {x | x ∈ XL}
        XL.Nodup →
        IsMaximalBifixIn F X → HasDegree F X d → X ⊆ facPlus T →
        potential hSfin.toFinset d X ≤ fuel →
        ValidMoveChain F d (buildBackwardC d fuel XL).reverse (uniformLayer F d) X ∧
        IntermediateWordsIn F (facPlus T) (buildBackwardC d fuel XL).reverse (uniformLayer F d) ∧
        (buildBackwardC d fuel XL).reverse.length ≤ potential hSfin.toFinset d X := by
      intro fuel
      induction fuel with
      | zero =>
        intro XL X _ hXmax hXdeg hXsub hpot0
        have hXfin : X.Finite := (Set.toFinite (XL.toFinset : Set (List A))).subset fun x hx => by
          change x ∈ XL at hx; simpa using hx
        by_cases hlayer : X = uniformLayer F d
        · rw [hlayer] at hXfin hXmax hXdeg hXsub ⊢
          simp only [buildBackwardC, List.reverse_nil, List.length_nil]
          exact ⟨ValidMoveChain.nil hXfin hXmax hXdeg, IntermediateWordsIn.nil hXsub, Nat.zero_le _⟩
        · exfalso
          have hne := exists_internal_of_ne_uniformLayer hF hlet hXfin hXmax hXdeg hlayer
          obtain ⟨w, hw⟩ := exists_longestInternal hXfin hne
          obtain ⟨hBfin, _, hBmax, hBdeg, hproper, hinv⟩ :=
            predecessor_props hF hlet hXfin hXmax hXdeg hw
          have hwS : w ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr (hXsub hw.1.1)
          have hst := parseCount_modifiedMove_add_flankless hF.2.1 hBmax.1.2 hproper (hS_sub hwS)
          rw [hinv, flanklessCount_w_eq_one hBmax.1.2 hproper] at hst
          have hBle := hBdeg.1 w (hS_sub hwS)
          have hpos : 0 < potential hSfin.toFinset d X :=
            lt_of_lt_of_le (by omega : 0 < d - parseCount X w)
              (fin_single_le_sum (fun v => d - parseCount X v) hwS)
          omega
      | succ k ih =>
        intro XL X hnd hXmax hXdeg hXsub hpot_le
        have hXfin : X.Finite := (Set.toFinite (XL.toFinset : Set (List A))).subset fun x hx => by
          change x ∈ XL at hx; simpa using hx
        simp only [buildBackwardC]
        cases hli : longestInternalC XL with
        | none =>
          have hemp : internalCodewords X = ∅ := (longestInternalC_spec XL).1.mp hli
          have hlayer : X = uniformLayer F d := by
            by_contra hne
            obtain ⟨w, hw⟩ := exists_internal_of_ne_uniformLayer hF hlet hXfin hXmax hXdeg hne
            rw [hemp] at hw; exact hw
          rw [hlayer] at hXfin hXmax hXdeg hXsub ⊢
          simp only [List.reverse_nil, List.length_nil]
          exact ⟨ValidMoveChain.nil hXfin hXmax hXdeg, IntermediateWordsIn.nil hXsub, Nat.zero_le _⟩
        | some w =>
          have hw : IsLongestInternal X w := (longestInternalC_spec XL).2 w hli
          have hw_pos : 0 < w.length := List.length_pos_iff.mpr (hXmax.1.2.1.1 w hw.1.1)
          obtain ⟨hBfin, hBfac, hBmax, hBdeg, hproper, hinv⟩ :=
            predecessor_props hF hlet hXfin hXmax hXdeg hw
          have hpred_eq : {p | p ∈ predecessorC XL d w} = predecessorSet X d w :=
            predecessorC_eq_predecessorSet XL hnd hXmax.1.2.1 d w hw_pos
          have hBsub : predecessorSet X d w ⊆ facPlus T := fun p hp => by
            obtain ⟨x, hxX, hinf⟩ := hBfac p hp
            obtain ⟨_, t, htT, hxt⟩ := hXsub hxX
            exact ⟨hBmax.1.2.1.1 p hp, t, htT, hinf.trans hxt⟩
          have hwS : w ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr (hXsub hw.1.1)
          have hpot_drop : potential hSfin.toFinset d (predecessorSet X d w) + 1 ≤
              potential hSfin.toFinset d X := by
            classical
            simp only [potential]
            rw [← Finset.add_sum_erase hSfin.toFinset (fun v => d - parseCount (predecessorSet X d w) v) hwS,
              ← Finset.add_sum_erase hSfin.toFinset (fun v => d - parseCount X v) hwS]
            have hstep_w := parseCount_modifiedMove_add_flankless hF.2.1 hBmax.1.2 hproper (hS_sub hwS)
            rw [hinv, flanklessCount_w_eq_one hBmax.1.2 hproper] at hstep_w
            have hBle := hBdeg.1 w (hS_sub hwS)
            have hsum_le : ∑ v ∈ hSfin.toFinset.erase w, (d - parseCount (predecessorSet X d w) v) ≤
                ∑ v ∈ hSfin.toFinset.erase w, (d - parseCount X v) :=
              fin_sum_le_sum _ _ _ fun v hv => by
                have hst := parseCount_modifiedMove_add_flankless hF.2.1 hBmax.1.2 hproper
                  (hS_sub (Finset.mem_of_mem_erase hv))
                rw [hinv] at hst; omega
            omega
          have hpred_nd : (predecessorC XL d w).Nodup := List.nodup_eraseDups
          obtain ⟨hch, hin, hln⟩ := ih (predecessorC XL d w) hpred_nd
            (hpred_eq.symm ▸ hBmax) (hpred_eq.symm ▸ hBdeg) (hpred_eq.symm ▸ hBsub) (by rw [hpred_eq]; omega)
          rw [hpred_eq] at hch
          have hlast_c : ValidMoveChain F d [w] (predecessorSet X d w) X :=
            ValidMoveChain.cons hBfin hBmax hBdeg hproper hinv.symm
              (ValidMoveChain.nil hXfin hXmax hXdeg)
          have hlast_i : IntermediateWordsIn F (facPlus T) [w] (predecessorSet X d w) :=
            IntermediateWordsIn.cons hBsub (IntermediateWordsIn.nil (hinv.symm ▸ hXsub))
          simp only [List.reverse_cons, List.length_append, List.length_singleton]
          exact ⟨validMoveChain_append hch hlast_c, intermediateWordsIn_append hch hin hlast_i, by rw [hpred_eq] at hln; omega⟩
    have heq_er : {x | x ∈ TL.eraseDups} = T := by ext x; simp [T, List.mem_eraseDups]
    have hTsub : T ⊆ facPlus T := fun x hxT => ⟨hTmax.1.2.1.1 x hxT, x, hxT, List.infix_refl x⟩
    have hpot_bd := potential_target_le_quadBound hF hlet hTfin hTmax hTdeg hSfin.toFinset
      (by rw [hSfin.coe_toFinset])
    have ⟨hch, hin, hln⟩ := hbuild_ok (quadBound hTfin.toFinset) TL.eraseDups
      List.nodup_eraseDups
      (heq_er.symm ▸ hTmax) (heq_er.symm ▸ hTdeg) (heq_er.symm ▸ hTsub) (by rw [heq_er]; exact hpot_bd)
    rw [heq_er] at hch
    refine ⟨hdegC, ?_, ?_, ?_⟩
    · simpa [ws, targetMoveSeqC, hdegC, hqb] using hch
    · simpa [ws, targetMoveSeqC, hdegC, hqb] using hin
    · rw [heq_er] at hln; simpa [ws, targetMoveSeqC, hdegC, hqb] using le_trans hln hpot_bd
  · obtain ⟨hFeq, hd1, hTeq⟩ := (generation_theorem_proved hF hTfin hTmax hTdeg).1 hlet
    have hTL : TL = [] := by
      cases TL with
      | nil => rfl
      | cons a as =>
        exfalso
        have : a ∈ T := by simp [T]
        rw [hTeq, (empty_maximal_of_not_hasLetter hF hlet).2.2.2.2] at this; exact this
    subst hTL
    have hws : ws = [] := by simp [ws, targetMoveSeqC, quadBoundC, buildBackwardC]
    refine ⟨hdegC, ?_, ?_, ?_⟩
    · rw [hws, hTeq, hd1]
      have ⟨_, hfin0, hmax0, hdeg0, hlay0⟩ := empty_maximal_of_not_hasLetter hF hlet
      rw [hlay0]
      exact ValidMoveChain.nil hfin0 hmax0 hdeg0
    · rw [hws, hTeq, hd1, (empty_maximal_of_not_hasLetter hF hlet).2.2.2.2]
      exact IntermediateWordsIn.nil (Set.empty_subset _)
    · simp [hws]

/-! ### Factor-count bound and polynomial running time (§7, Effective form) -/

private lemma wordPairs_card (L : ℕ) :
    ((Finset.range L ×ˢ Finset.range (L + 1)).filter (fun p => p.1 < p.2)).card =
      L * (L + 1) / 2 := by
  induction L with
  | zero => decide
  | succ L ih =>
    let S₀ := (Finset.range L ×ˢ Finset.range (L + 1)).filter (fun p => p.1 < p.2)
    let S₁ := (Finset.range (L + 1) ×ˢ Finset.range (L + 2)).filter (fun p => p.1 < p.2)
    let top := (Finset.range (L + 1)).image (fun i => (i, L + 1))
    have hsplit : S₁ = S₀ ∪ top := by
      ext ⟨i, j⟩
      simp only [S₀, S₁, top, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        by_cases hjeq : j = L + 1
        · exact Or.inr ⟨i, by omega, rfl, hjeq.symm⟩
        · exact Or.inl ⟨⟨by omega, by omega⟩, hij⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨i', hi', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hij⟩
        · exact ⟨⟨hi', by omega⟩, hi'⟩
    have hdisj : Disjoint S₀ top := by
      refine Finset.disjoint_left.mpr ?_
      rintro ⟨i, j⟩ h0 h1
      simp only [S₀, top, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq] at h0 h1
      obtain ⟨_, _, heq⟩ := h1
      have hji : j = L + 1 := heq.2.symm
      omega
    have htop_card : top.card = L + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    change S₁.card = _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, htop_card]
    have hmul : (L + 1) * (L + 2) = L * (L + 1) + 2 * (L + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul, Nat.mul_comm L 2]
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma sum_tri_le_tri_sum (xs : List ℕ) :
    (xs.map (fun l => l * (l + 1) / 2)).sum ≤ xs.sum * (xs.sum + 1) / 2 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hstep : a * (a + 1) / 2 + rest.sum * (rest.sum + 1) / 2 ≤
        (a + rest.sum) * (a + rest.sum + 1) / 2 := by
      have h1 : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
      have h2 : 2 * (rest.sum * (rest.sum + 1) / 2) = rest.sum * (rest.sum + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self rest.sum).two_dvd
      have h3 : 2 * ((a + rest.sum) * (a + rest.sum + 1) / 2) =
          (a + rest.sum) * (a + rest.sum + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (a + rest.sum)).two_dvd
      have hpoly : a * (a + 1) + rest.sum * (rest.sum + 1) ≤
          (a + rest.sum) * (a + rest.sum + 1) := by
        calc a * (a + 1) + rest.sum * (rest.sum + 1)
            = a * a + a + (rest.sum * rest.sum + rest.sum) := by
              rw [Nat.mul_add, Nat.mul_add]; simp
          _ ≤ a * a + a * rest.sum + (rest.sum * a + rest.sum * rest.sum) + (a + rest.sum) := by
              omega
          _ = (a + rest.sum) * (a + rest.sum + 1) := by
              simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm rest.sum a]
      omega
    omega

private lemma nonempty_factor_mem_wordFactors {A : Type*} [DecidableEq A]
    {x v : List A} (hvne : v ≠ []) (hinf : v <:+: x) :
    v ∈ ((Finset.range x.length ×ˢ Finset.range (x.length + 1)).filter
      (fun p => p.1 < p.2)).image (fun p => slice x p.1 p.2) := by
  obtain ⟨p, s, rfl⟩ := hinf
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hvne
  refine Finset.mem_image.mpr ⟨(p.length, p.length + v.length), ?_, slice_of_append p v s⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by rw [List.length_append, List.length_append]; omega),
     Finset.mem_range.mpr (by rw [List.length_append, List.length_append]; omega)⟩, by omega⟩

theorem nonempty_factors_card_le {A : Type*} (TL : List (List A))
    (S : Finset (List A)) (hS : (S : Set (List A)) ⊆ facPlus {x | x ∈ TL}) :
    S.card ≤ totalLen TL * (totalLen TL + 1) / 2 := by
  classical
  let wf : List A → Finset (List A) := fun x =>
    ((Finset.range x.length ×ˢ Finset.range (x.length + 1)).filter
      (fun p => p.1 < p.2)).image (fun p => slice x p.1 p.2)
  let allF : List (List A) → Finset (List A) := fun L =>
    L.foldr (fun x acc => wf x ∪ acc) ∅
  have hsub : S ⊆ allF TL := by
    intro v hv
    obtain ⟨hvne, x, hxTL, hinf⟩ := hS (Finset.mem_coe.mpr hv)
    have hmem : ∀ L : List (List A), x ∈ L → v ∈ allF L := by
      intro L
      induction L with
      | nil => intro h; cases h
      | cons y ys ih =>
        intro h
        change v ∈ wf y ∪ allF ys
        rcases List.mem_cons.mp h with rfl | hys
        · exact Finset.mem_union_left _ (nonempty_factor_mem_wordFactors hvne hinf)
        · exact Finset.mem_union_right _ (ih hys)
    exact hmem TL hxTL
  have hcard_all : ∀ L : List (List A),
      (allF L).card ≤ (L.map (fun x => x.length * (x.length + 1) / 2)).sum := by
    intro L
    induction L with
    | nil => simp [allF]
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      have hwf : (wf y).card ≤ y.length * (y.length + 1) / 2 :=
        le_trans Finset.card_image_le (by rw [wordPairs_card])
      change (wf y ∪ allF ys).card ≤ _
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hwf ih)
  calc S.card
      ≤ (allF TL).card := Finset.card_le_card hsub
    _ ≤ (TL.map (fun x => x.length * (x.length + 1) / 2)).sum := hcard_all TL
    _ ≤ (TL.map List.length).sum * ((TL.map List.length).sum + 1) / 2 := by
        have := sum_tri_le_tri_sum (TL.map List.length)
        simpa [List.map_map, Function.comp_def] using this
    _ = totalLen TL * (totalLen TL + 1) / 2 := rfl

/-! ### Exact equivalence of `targetMoveSeqWithCost` and `targetMoveSeqC` -/

private lemma listEqWithCost_fst {A : Type*} [DecidableEq A] (u v : List A) :
    (listEqWithCost u v).1 = decide (u = v) := by
  induction u generalizing v with
  | nil => cases v <;> simp [listEqWithCost]
  | cons a as ih =>
    cases v with
    | nil => simp [listEqWithCost]
    | cons b bs =>
      unfold listEqWithCost
      by_cases hab : a = b
      · subst hab; simp [ih bs]
      · simp [hab]

private lemma listEqWithCost_snd {A : Type*} [DecidableEq A] (u v : List A) :
    (listEqWithCost u v).2 ≤ u.length + 1 := by
  induction u generalizing v with
  | nil => cases v <;> simp [listEqWithCost]
  | cons a as ih =>
    cases v with
    | nil => simp [listEqWithCost]
    | cons b bs =>
      unfold listEqWithCost
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, List.length_cons]
        have := ih bs; omega
      · simp [hab]

private lemma eraseAllWithCost_fst {A : Type*} [DecidableEq A] (w : List A) (xs : List (List A)) :
    (eraseAllWithCost w xs).1 = xs.filter (fun y => !(y == w)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold eraseAllWithCost; dsimp only
    rw [listEqWithCost_fst, ih]
    by_cases hxw : x = w <;> simp [hxw]

private lemma eraseOneWithCost_fst {A : Type*} [DecidableEq A] (w : List A) (xs : List (List A)) :
    (eraseOneWithCost w xs).1 = xs.erase w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold eraseOneWithCost; dsimp only
    rw [listEqWithCost_fst]
    by_cases hxw : x = w
    · subst hxw; simp
    · simp [hxw, ih]

private lemma eraseDupsWithCostAux_fst {A : Type*} [DecidableEq A] :
    ∀ (fuel : ℕ) (xs : List (List A)), xs.length ≤ fuel →
      (eraseDupsWithCostAux fuel xs).1 = xs.eraseDups
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | fuel + 1, x :: xs, h => by
    unfold eraseDupsWithCostAux; dsimp only
    rw [eraseAllWithCost_fst]
    have hlen : (xs.filter (fun y => !(y == x))).length ≤ fuel := by
      have := List.length_filter_le (fun y => !(y == x)) xs
      simp at h; omega
    rw [eraseDupsWithCostAux_fst fuel _ hlen]
    change x :: (xs.filter (fun y => !(y == x))).eraseDupsBy (· == ·) =
      (x :: xs).eraseDupsBy (· == ·)
    rw [List.eraseDupsBy_cons]
    congr 2

private lemma eraseDupsWithCost_fst {A : Type*} [DecidableEq A] (xs : List (List A)) :
    (eraseDupsWithCost xs).1 = xs.eraseDups :=
  eraseDupsWithCostAux_fst xs.length xs le_rfl

private lemma isPrefixWithCost_fst {A : Type*} [DecidableEq A] (u v : List A) :
    (isPrefixWithCost u v).1 = decide (u <+: v) := by
  induction u generalizing v with
  | nil => simp [isPrefixWithCost]
  | cons a as ih =>
    cases v with
    | nil => simp [isPrefixWithCost]
    | cons b bs =>
      unfold isPrefixWithCost
      by_cases hab : a = b
      · subst hab; simp [ih bs]
      · simp [hab]

private lemma isPrefixWithCost_snd {A : Type*} [DecidableEq A] (u v : List A) :
    (isPrefixWithCost u v).2 ≤ u.length + 1 := by
  induction u generalizing v with
  | nil => cases v <;> simp [isPrefixWithCost]
  | cons a as ih =>
    cases v with
    | nil => simp [isPrefixWithCost]
    | cons b bs =>
      unfold isPrefixWithCost
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, List.length_cons]
        have := ih bs; omega
      · simp [hab]

private lemma reverseAuxWithCost_fst {A : Type*} (xs acc : List A) (c : ℕ) :
    (reverseAuxWithCost xs acc c).1 = xs.reverse ++ acc := by
  induction xs generalizing acc c with
  | nil => simp [reverseAuxWithCost]
  | cons a as ih => simp [reverseAuxWithCost, ih, List.append_assoc]

private lemma reverseAuxWithCost_snd {A : Type*} (xs acc : List A) (c : ℕ) :
    (reverseAuxWithCost xs acc c).2 = c + xs.length + 1 := by
  induction xs generalizing acc c with
  | nil => simp [reverseAuxWithCost]
  | cons a as ih => simp [reverseAuxWithCost, ih]; omega

private lemma reverseWithCost_fst {A : Type*} (xs : List A) :
    (reverseWithCost xs).1 = xs.reverse := by
  simp [reverseWithCost, reverseAuxWithCost_fst]

private lemma reverseWithCost_snd {A : Type*} (xs : List A) :
    (reverseWithCost xs).2 = xs.length + 1 := by
  simp [reverseWithCost, reverseAuxWithCost_snd]

private lemma isSuffixWithCost_fst {A : Type*} [DecidableEq A] (u v : List A) :
    (isSuffixWithCost u v).1 = isSuffixB u v := by
  unfold isSuffixWithCost isSuffixB; dsimp only
  rw [reverseWithCost_fst, reverseWithCost_fst, isPrefixWithCost_fst]
  simp [List.reverse_prefix]

private lemma noCodeSuffixWithCost_fst {A : Type*} [DecidableEq A]
    (X : List (List A)) (p : List A) :
    (noCodeSuffixWithCost X p).1 = X.all (fun x => !isSuffixB x p) := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    unfold noCodeSuffixWithCost; dsimp only
    rw [isSuffixWithCost_fst]
    cases h : isSuffixB x p <;> simp [h, ih]

private lemma parseCountLoopWithCost_fst {A : Type*} [DecidableEq A]
    (X : List (List A)) (v : List A) (ks : List ℕ) :
    (parseCountLoopWithCost X v ks).1 =
      (ks.filter (fun k => X.all (fun x => !isSuffixB x (v.take k)))).length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    unfold parseCountLoopWithCost
    simp only [takeWithCost, noCodeSuffixWithCost_fst, ih, List.filter_cons]
    cases X.all (fun x => !isSuffixB x (v.take k)) <;> simp [Nat.add_comm]

private lemma parseCountWithCost_fst {A : Type*} [DecidableEq A]
    (X : List (List A)) (v : List A) :
    (parseCountWithCost X v).1 = parseCountC X v :=
  parseCountLoopWithCost_fst X v (List.range (v.length + 1))

private lemma internalOffsetsLoopWithCost_fst {A : Type*} [DecidableEq A]
    (x w : List A) (is : List ℕ) :
    (internalOffsetsLoopWithCost x w is).1 =
      is.filter (fun i => decide (1 ≤ i ∧ i + w.length < x.length ∧ slice x i (i + w.length) = w)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold internalOffsetsLoopWithCost
    simp only [sliceWithCost, listEqWithCost_fst, ih, List.filter_cons]
    by_cases h1 : 1 ≤ i ∧ i + w.length < x.length
    · by_cases h2 : slice x i (i + w.length) = w <;> simp [h1, h2]
    · simp only [h1, ↓reduceIte]
      have : ¬ (1 ≤ i ∧ i + w.length < x.length ∧ slice x i (i + w.length) = w) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp [this]

private lemma internalOffsetsWithCost_fst {A : Type*} [DecidableEq A] (x w : List A) :
    (internalOffsetsWithCost x w).1 = internalOffsetsC x w :=
  internalOffsetsLoopWithCost_fst x w (List.range x.length)

private lemma isInternalWithCost_fst {A : Type*} [DecidableEq A]
    (X : List (List A)) (w : List A) :
    (isInternalWithCost X w).1 = isInternalC X w := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    unfold isInternalWithCost isInternalC; dsimp only
    rw [internalOffsetsWithCost_fst, ih]
    simp [isInternalC]

private lemma filterInternalWithCost_fst {A : Type*} [DecidableEq A]
    (X cand : List (List A)) :
    (filterInternalWithCost X cand).1 = cand.filter (fun w => isInternalC X w) := by
  induction cand with
  | nil => rfl
  | cons w ws ih =>
    unfold filterInternalWithCost; dsimp only
    rw [isInternalWithCost_fst, ih, List.filter_cons]

private lemma maxByLenWithCost_fst {A : Type*} (xs : List (List A)) :
    (maxByLenWithCost xs).1 = maxByLen xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold maxByLenWithCost maxByLen; dsimp only
    rw [ih]
    cases maxByLen xs with
    | none => rfl
    | some y => by_cases h : y.length ≤ x.length <;> simp [h]

private lemma longestInternalWithCost_fst {A : Type*} [DecidableEq A] (X : List (List A)) :
    (longestInternalWithCost X).1 = longestInternalC X := by
  unfold longestInternalWithCost longestInternalC; dsimp only
  rw [filterInternalWithCost_fst, maxByLenWithCost_fst]

private lemma filterMarksWithCost_fst {A : Type*} [DecidableEq A]
    (X : List (List A)) (d : ℕ) (x w : List A) (is : List ℕ) :
    (filterMarksWithCost X d x w is).1 =
      is.filter (fun i => parseCountC X (x.take (i + w.length)) == d) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold filterMarksWithCost; dsimp only
    simp only [takeWithCost, parseCountWithCost_fst, ih, List.filter_cons]

private lemma sliceSpansWithCost_fst {A : Type*} (x : List A) (spans : List (ℕ × ℕ)) :
    (sliceSpansWithCost x spans).1 = spans.map (fun p => slice x p.1 p.2) := by
  induction spans with
  | nil => rfl
  | cons p ps ih => simp [sliceSpansWithCost, sliceWithCost, ih]

private lemma splitWordsWithCost_fst {A : Type*} [DecidableEq A]
    (X : List (List A)) (d : ℕ) (w : List A) (ys : List (List A)) :
    (splitWordsWithCost X d w ys).1 = ys.flatMap (fun x =>
      let marks := (internalOffsetsC x w).filter (fun i => parseCountC X (x.take (i + w.length)) == d)
      let starts := 0 :: marks
      let ends := marks.map (· + w.length) ++ [x.length]
      (starts.zip ends).map (fun p => slice x p.1 p.2)) := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    unfold splitWordsWithCost
    simp only [internalOffsetsWithCost_fst, filterMarksWithCost_fst, sliceSpansWithCost_fst, ih,
      List.flatMap_cons]

private lemma predecessorWithCost_fst {A : Type*} [DecidableEq A]
    (X : List (List A)) (d : ℕ) (w : List A) :
    (predecessorWithCost X d w).1 = predecessorC X d w := by
  unfold predecessorWithCost predecessorC; dsimp only
  rw [eraseOneWithCost_fst, splitWordsWithCost_fst, eraseDupsWithCost_fst]

private lemma degreeWithCost_fst {A : Type*} [DecidableEq A] (T : List (List A)) :
    (degreeWithCost T).1 = degreeC T := by
  unfold degreeWithCost degreeC; dsimp only
  rw [maxByLenWithCost_fst]
  cases maxByLen T with
  | none => rfl
  | some x => rw [parseCountWithCost_fst]

private lemma quadBoundLoopWithCost_fst {A : Type*} (xs : List (List A)) :
    (quadBoundLoopWithCost xs).1 = (xs.map (fun x => Nat.choose (x.length - 1) 2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [quadBoundLoopWithCost, ih]

private lemma quadBoundWithCost_fst {A : Type*} [DecidableEq A] (T : List (List A)) :
    (quadBoundWithCost T).1 = quadBoundC T := by
  unfold quadBoundWithCost quadBoundC; dsimp only
  rw [eraseDupsWithCost_fst, quadBoundLoopWithCost_fst]

private lemma buildBackwardWithCost_fst {A : Type*} [DecidableEq A] (d : ℕ) :
    ∀ (fuel : ℕ) (X : List (List A)),
      (buildBackwardWithCost d fuel X).1 = buildBackwardC d fuel X
  | 0, _ => rfl
  | fuel + 1, X => by
    unfold buildBackwardWithCost buildBackwardC; dsimp only
    rw [longestInternalWithCost_fst]
    cases hlc : longestInternalC X with
    | none => rfl
    | some w =>
      dsimp only; rw [predecessorWithCost_fst, buildBackwardWithCost_fst d fuel]

/-! ### Explicit polynomial cost upper bound for `targetMoveSeqWithCost` -/

private lemma eraseAllWithCost_len_le {A : Type*} [DecidableEq A] (w : List A) (xs : List (List A)) :
    (eraseAllWithCost w xs).1.length ≤ xs.length := by
  rw [eraseAllWithCost_fst]; exact List.length_filter_le _ _

private lemma eraseAllWithCost_mem {A : Type*} [DecidableEq A] (w : List A) (xs : List (List A))
    {y : List A} (hy : y ∈ (eraseAllWithCost w xs).1) : y ∈ xs := by
  rw [eraseAllWithCost_fst] at hy; exact List.mem_of_mem_filter hy

private lemma eraseAllWithCost_snd {A : Type*} [DecidableEq A] (w : List A)
    (xs : List (List A)) {L : ℕ} (hxs : ∀ x ∈ xs, x.length < L) :
    (eraseAllWithCost w xs).2 ≤ 1 + xs.length * (L + 2) := by
  induction xs with
  | nil => simp [eraseAllWithCost]
  | cons x xs ih =>
    unfold eraseAllWithCost; dsimp only
    have hx := hxs x (by simp)
    have hrest := ih (fun y hy => hxs y (by simp [hy]))
    have heq := listEqWithCost_snd x w
    split_ifs <;> (simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

private lemma eraseOneWithCost_snd {A : Type*} [DecidableEq A] (w : List A)
    (xs : List (List A)) {L : ℕ} (hxs : ∀ x ∈ xs, x.length < L) :
    (eraseOneWithCost w xs).2 ≤ 1 + xs.length * (L + 2) := by
  induction xs with
  | nil => simp [eraseOneWithCost]
  | cons x xs ih =>
    unfold eraseOneWithCost; dsimp only
    have hx := hxs x (by simp)
    have hrest := ih (fun y hy => hxs y (by simp [hy]))
    have heq := listEqWithCost_snd x w
    split_ifs <;> (simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

private lemma eraseDupsWithCostAux_snd {A : Type*} [DecidableEq A] :
    ∀ (fuel : ℕ) (xs : List (List A)) {M L : ℕ},
      xs.length ≤ M → (∀ x ∈ xs, x.length < L) →
      (eraseDupsWithCostAux fuel xs).2 ≤ 1 + fuel * (M * (L + 2) + 2)
  | 0, _, _, _, _, _ => by simp [eraseDupsWithCostAux]
  | _ + 1, [], _, _, _, _ => by simp [eraseDupsWithCostAux]
  | fuel + 1, x :: xs, M, L, hM, hxs => by
    unfold eraseDupsWithCostAux
    have hxs' : ∀ y ∈ xs, y.length < L := fun y hy => hxs y (by simp [hy])
    have hfa := eraseAllWithCost_snd x xs hxs'
    have hfm : ∀ y ∈ (eraseAllWithCost x xs).1, y.length < L :=
      fun y hy => hxs' y (eraseAllWithCost_mem x xs hy)
    have hfl : (eraseAllWithCost x xs).1.length ≤ M :=
      le_trans (eraseAllWithCost_len_le x xs) (by simp at hM; omega)
    have hr := eraseDupsWithCostAux_snd fuel (eraseAllWithCost x xs).1 hfl hfm
    have h1 : xs.length * (L + 2) ≤ M * (L + 2) := Nat.mul_le_mul_right _ (by simp at hM; omega)
    simp only [Nat.add_mul, Nat.one_mul] at hr ⊢
    omega

private lemma eraseDupsWithCost_snd {A : Type*} [DecidableEq A]
    (xs : List (List A)) {M L : ℕ} (hM : xs.length ≤ M) (_hL : 1 ≤ L)
    (hxs : ∀ x ∈ xs, x.length < L) :
    (eraseDupsWithCost xs).2 ≤ 1 + M * (M * (L + 2) + 2) := by
  have h := eraseDupsWithCostAux_snd xs.length xs hM hxs
  have hm := Nat.mul_le_mul_right (M * (L + 2) + 2) hM
  exact le_trans h (Nat.add_le_add_left hm 1)

private lemma isSuffixWithCost_snd {A : Type*} [DecidableEq A] (u v : List A)
    {L : ℕ} (hu : u.length < L) (hv : v.length < L) :
    (isSuffixWithCost u v).2 ≤ 4 * L := by
  unfold isSuffixWithCost; dsimp only
  rw [reverseWithCost_snd, reverseWithCost_snd]
  have hp := isPrefixWithCost_snd u.reverse v.reverse
  rw [reverseWithCost_fst, reverseWithCost_fst]
  rw [List.length_reverse] at hp
  omega

private lemma noCodeSuffixWithCost_snd {A : Type*} [DecidableEq A]
    (X : List (List A)) (p : List A) {N L : ℕ}
    (hN : X.length ≤ N) (hX : ∀ x ∈ X, x.length < L) (hp : p.length < L) :
    (noCodeSuffixWithCost X p).2 ≤ 1 + N * (4 * L + 1) := by
  induction X generalizing N with
  | nil => simp [noCodeSuffixWithCost]
  | cons x xs ih =>
    unfold noCodeSuffixWithCost; dsimp only
    have hs := isSuffixWithCost_snd x p (hX x (by simp)) hp
    have hr := ih (N := xs.length) le_rfl (fun y hy => hX y (by simp [hy]))
    have hle : xs.length + 1 ≤ N := by simp at hN; omega
    have hm : (xs.length + 1) * (4 * L + 1) ≤ N * (4 * L + 1) := Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul] at hm
    split_ifs <;> omega

private lemma parseCountLoopWithCost_snd {A : Type*} [DecidableEq A]
    (X : List (List A)) (v : List A) (ks : List ℕ) {N L : ℕ}
    (hN : X.length ≤ N) (hX : ∀ x ∈ X, x.length < L) (hv : v.length < L) :
    (parseCountLoopWithCost X v ks).2 ≤ 1 + ks.length * (L + 2 + N * (4 * L + 1)) := by
  induction ks with
  | nil => simp [parseCountLoopWithCost]
  | cons k ks ih =>
    unfold parseCountLoopWithCost; dsimp only
    simp only [takeWithCost, List.length_cons, Nat.add_mul, Nat.one_mul]
    have htk : (v.take k).length < L := lt_of_le_of_lt (List.length_take_le' k v) hv
    have hnc := noCodeSuffixWithCost_snd X (v.take k) hN hX htk
    have hm : min k v.length + 1 ≤ L := by omega
    omega

private lemma parseCountWithCost_snd {A : Type*} [DecidableEq A]
    (X : List (List A)) (v : List A) {N L : ℕ}
    (hN : X.length ≤ N) (hX : ∀ x ∈ X, x.length < L) (hv : v.length < L)
    (hL : 1 ≤ L) (hNL : L ≤ N) :
    (parseCountWithCost X v).2 ≤ 9 * N * L ^ 2 := by
  have h := parseCountLoopWithCost_snd X v (List.range (v.length + 1)) hN hX hv
  rw [List.length_range] at h
  have hk : v.length + 1 ≤ L := by omega
  have hstep : L + 2 + N * (4 * L + 1) ≤ 8 * N * L := by
    have h1 : L + 2 ≤ 3 * N * L := by
      have hNL1 : 1 ≤ N * L := Nat.mul_pos (lt_of_lt_of_le hL hNL) hL
      have hLNL : L ≤ N * L := Nat.le_mul_of_pos_left L (lt_of_lt_of_le hL hNL)
      have h3 : 3 * N * L = N * L + N * L + N * L := by
        rw [show (3 : ℕ) * N = N + N + N by rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul], Nat.add_mul, Nat.add_mul]
      rw [h3]
      omega
    have h2 : N * (4 * L + 1) ≤ 5 * N * L := by
      rw [Nat.mul_add, Nat.mul_one]
      have hNNL : N ≤ N * L := Nat.le_mul_of_pos_right N hL
      have h4 : N * (4 * L) = 4 * N * L := by rw [← Nat.mul_assoc, Nat.mul_comm N 4, Nat.mul_assoc]
      rw [h4, show 5 * N * L = 4 * N * L + N * L by rw [show (5 : ℕ) * N = 4 * N + N by rw [Nat.succ_mul], Nat.add_mul]]; omega
    have h8 : 8 * N * L = 3 * N * L + 5 * N * L := by rw [show (8 : ℕ) * N = 3 * N + 5 * N by omega, Nat.add_mul]
    omega
  have hprod : (v.length + 1) * (L + 2 + N * (4 * L + 1)) ≤ 8 * N * L ^ 2 := by
    calc (v.length + 1) * (L + 2 + N * (4 * L + 1))
        ≤ L * (8 * N * L) := Nat.mul_le_mul hk hstep
      _ = 8 * N * L ^ 2 := by rw [pow_two]; ac_rfl
  have h1le : 1 ≤ N * L ^ 2 := Nat.mul_pos (lt_of_lt_of_le hL hNL) (Nat.pow_pos hL)
  unfold parseCountWithCost
  rw [show 9 * N * L ^ 2 = N * L ^ 2 + 8 * N * L ^ 2 by rw [show (9 : ℕ) * N = N + 8 * N by omega, Nat.add_mul]]
  omega

private lemma internalOffsetsLoopWithCost_snd {A : Type*} [DecidableEq A]
    (x w : List A) (is : List ℕ) {L : ℕ} (hx : x.length < L) :
    (internalOffsetsLoopWithCost x w is).2 ≤ 1 + is.length * (2 * L + 1) := by
  induction is with
  | nil => simp [internalOffsetsLoopWithCost]
  | cons i is ih =>
    unfold internalOffsetsLoopWithCost; dsimp only
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    have hlen_sl : (slice x i (i + w.length)).length ≤ x.length := by
      unfold slice; exact le_trans (List.length_take_le' _ _) (by rw [List.length_drop]; omega)
    have heq := listEqWithCost_snd (slice x i (i + w.length)) w
    split_ifs <;> simp only [sliceWithCost] <;> omega

private lemma internalOffsetsWithCost_snd {A : Type*} [DecidableEq A]
    (x w : List A) {L : ℕ} (hx : x.length < L) (hL : 1 ≤ L) :
    (internalOffsetsWithCost x w).2 ≤ 4 * L ^ 2 := by
  have h := internalOffsetsLoopWithCost_snd x w (List.range x.length) hx
  rw [List.length_range] at h
  have hprod : x.length * (2 * L + 1) ≤ L * (3 * L) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1 : 1 ≤ L ^ 2 := Nat.pow_pos hL
  have h3 : L * (3 * L) = 3 * L ^ 2 := by
    rw [pow_two, ← Nat.mul_assoc, Nat.mul_comm L 3, Nat.mul_assoc]
  unfold internalOffsetsWithCost
  rw [show 4 * L ^ 2 = L ^ 2 + 3 * L ^ 2 by rw [Nat.succ_mul, Nat.add_comm]]
  omega

private lemma isInternalWithCost_snd {A : Type*} [DecidableEq A]
    (X : List (List A)) (w : List A) {N L : ℕ}
    (hN : X.length ≤ N) (hX : ∀ x ∈ X, x.length < L) (hL : 1 ≤ L) :
    (isInternalWithCost X w).2 ≤ 1 + N * (4 * L ^ 2 + 1) := by
  induction X generalizing N with
  | nil => simp [isInternalWithCost]
  | cons x xs ih =>
    unfold isInternalWithCost; dsimp only
    have ho := internalOffsetsWithCost_snd x w (hX x (by simp)) hL
    have hr := ih (N := xs.length) le_rfl (fun y hy => hX y (by simp [hy]))
    have hle : xs.length + 1 ≤ N := by simp at hN; omega
    have hm : (xs.length + 1) * (4 * L ^ 2 + 1) ≤ N * (4 * L ^ 2 + 1) := Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

private lemma filterInternalWithCost_snd {A : Type*} [DecidableEq A]
    (X cand : List (List A)) {N L : ℕ}
    (hN : X.length ≤ N) (hC : cand.length ≤ N) (hX : ∀ x ∈ X, x.length < L) (hL : 1 ≤ L) :
    (filterInternalWithCost X cand).2 ≤ 1 + N * (2 + N * (4 * L ^ 2 + 1)) := by
  induction cand generalizing N with
  | nil => simp [filterInternalWithCost]
  | cons w ws ih =>
    unfold filterInternalWithCost; dsimp only
    have hb := isInternalWithCost_snd X w hN hX hL
    have hr_all : ∀ ys : List (List A),
        (filterInternalWithCost X ys).2 ≤ 1 + ys.length * (2 + N * (4 * L ^ 2 + 1)) := by
      intro ys
      induction ys with
      | nil => simp [filterInternalWithCost]
      | cons w' ws' ih' =>
        unfold filterInternalWithCost; dsimp only
        have hb' := isInternalWithCost_snd X w' hN hX hL
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have hsum := Nat.add_le_add hb' ih'
        omega
    have hr := hr_all ws
    have hle : ws.length + 1 ≤ N := by simp at hC; omega
    have hm := Nat.mul_le_mul_right (2 + N * (4 * L ^ 2 + 1)) hle
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

private lemma maxByLenWithCost_snd {A : Type*} (xs : List (List A)) {N L : ℕ}
    (hN : xs.length ≤ N) (hxs : ∀ x ∈ xs, x.length < L) :
    (maxByLenWithCost xs).2 ≤ 1 + N * (2 * L + 1) := by
  have hmem : ∀ ys : List (List A), ∀ y, (maxByLenWithCost ys).1 = some y → y ∈ ys := by
    intro ys
    induction ys with
    | nil => intro y h; cases h
    | cons a as ih =>
      intro y h
      unfold maxByLenWithCost at h
      cases hm : maxByLenWithCost as with
      | mk o c =>
        rw [hm] at h
        cases o with
        | none => simp at h; subst h; simp
        | some z =>
          simp at h
          by_cases hle : z.length ≤ a.length
          · simp [hle] at h; subst h; simp
          · simp [hle] at h; subst h; exact List.mem_cons_of_mem _ (ih z (by rw [hm]))
  have hgo : ∀ ys : List (List A), (∀ x ∈ ys, x.length < L) →
      (maxByLenWithCost ys).2 ≤ 1 + ys.length * (2 * L + 1) := by
    intro ys
    induction ys with
    | nil => intro _; simp [maxByLenWithCost]
    | cons a as ih =>
      intro hys
      unfold maxByLenWithCost; dsimp only
      have ha := hys a (by simp)
      have hr := ih (fun x hx => hys x (by simp [hx]))
      cases hm : (maxByLenWithCost as).1 with
      | none => simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      | some z =>
        have hz := hys z (List.mem_cons_of_mem _ (hmem as z hm))
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  exact le_trans (hgo xs hxs) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) 1)

private lemma filterMarksWithCost_snd {A : Type*} [DecidableEq A]
    (X : List (List A)) (d : ℕ) (x w : List A) (is : List ℕ) {N L : ℕ}
    (hN : X.length ≤ N) (hX : ∀ y ∈ X, y.length < L) (hx : x.length < L)
    (hL : 1 ≤ L) (hNL : L ≤ N) :
    (filterMarksWithCost X d x w is).2 ≤ 1 + is.length * (L + 1 + 9 * N * L ^ 2) := by
  induction is with
  | nil => simp [filterMarksWithCost]
  | cons i is ih =>
    unfold filterMarksWithCost; dsimp only
    simp only [takeWithCost, List.length_cons, Nat.add_mul, Nat.one_mul]
    have htk : (x.take (i + w.length)).length < L :=
      lt_of_le_of_lt (List.length_take_le' _ _) hx
    have hpc := parseCountWithCost_snd X (x.take (i + w.length)) hN hX htk hL hNL
    have hmin : min (i + w.length) x.length + 1 ≤ L := by omega
    omega

private lemma sliceSpansWithCost_snd {A : Type*} (x : List A) (spans : List (ℕ × ℕ))
    {L : ℕ} (hx : x.length < L) :
    (sliceSpansWithCost x spans).2 ≤ 1 + spans.length * (L + 1) := by
  induction spans with
  | nil => simp [sliceSpansWithCost]
  | cons p ps ih =>
    unfold sliceSpansWithCost; dsimp only
    simp only [sliceWithCost, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private lemma splitWordsWithCost_snd_and_len {A : Type*} [DecidableEq A]
    (X : List (List A)) (d : ℕ) (w : List A) (ys : List (List A)) {N L : ℕ}
    (hN : X.length ≤ N) (hX : ∀ y ∈ X, y.length < L)
    (hys : ∀ x ∈ ys, x.length < L) (hL : 1 ≤ L) (hNL : L ≤ N) :
    (splitWordsWithCost X d w ys).1.length ≤ ys.length * L ∧
    (splitWordsWithCost X d w ys).2 ≤ 1 + ys.length * (22 * N * L ^ 3) := by
  induction ys with
  | nil => simp [splitWordsWithCost]
  | cons x xs ih =>
    unfold splitWordsWithCost; dsimp only
    have hx := hys x (by simp)
    have ⟨hxs_len, hxs_snd⟩ := ih (fun y hy => hys y (by simp [hy]))
    have hoff_len : (internalOffsetsWithCost x w).1.length ≤ x.length := by
      rw [internalOffsetsWithCost_fst, internalOffsetsC]
      exact le_trans (List.length_filter_le _ _) (by simp)
    have hmk_len : (filterMarksWithCost X d x w (internalOffsetsWithCost x w).1).1.length ≤ x.length := by
      rw [filterMarksWithCost_fst]
      exact le_trans (List.length_filter_le _ _) hoff_len
    set spans := (0 :: (filterMarksWithCost X d x w (internalOffsetsWithCost x w).1).1).zip
      ((filterMarksWithCost X d x w (internalOffsetsWithCost x w).1).1.map (· + w.length) ++ [x.length])
    have hsp_len : spans.length ≤ L := by
      simp only [spans, List.length_zip, List.length_cons, List.length_append, List.length_map]
      omega
    have hpc_len : (sliceSpansWithCost x spans).1.length = spans.length := by
      rw [sliceSpansWithCost_fst, List.length_map]
    have hoff_s := internalOffsetsWithCost_snd x w hx hL
    have hmk_s := filterMarksWithCost_snd X d x w (internalOffsetsWithCost x w).1 hN hX hx hL hNL
    have hpc_s := sliceSpansWithCost_snd x spans hx
    have hmk_bd : (filterMarksWithCost X d x w (internalOffsetsWithCost x w).1).2 ≤ 12 * N * L ^ 3 := by
      have h1 : L + 1 + 9 * N * L ^ 2 ≤ 11 * N * L ^ 2 := by
        have hLNL2 : L ≤ N * L ^ 2 := le_trans (by omega : L ≤ N) (Nat.le_mul_of_pos_right N (Nat.pow_pos hL))
        have h1NL2 : 1 ≤ N * L ^ 2 := Nat.mul_pos (lt_of_lt_of_le hL hNL) (Nat.pow_pos hL)
        rw [show 11 * N * L ^ 2 = N * L ^ 2 + N * L ^ 2 + 9 * N * L ^ 2 by
          rw [show (11 : ℕ) * N = N + N + 9 * N by omega, Nat.add_mul, Nat.add_mul]]
        omega
      have h2 : (internalOffsetsWithCost x w).1.length * (L + 1 + 9 * N * L ^ 2) ≤ 11 * N * L ^ 3 := by
        calc (internalOffsetsWithCost x w).1.length * (L + 1 + 9 * N * L ^ 2)
            ≤ L * (11 * N * L ^ 2) := Nat.mul_le_mul (by omega) h1
          _ = 11 * N * L ^ 3 := by rw [show L ^ 3 = L ^ 2 * L by rw [Nat.pow_succ]]; ac_rfl
      have h1NL3 : 1 ≤ N * L ^ 3 := Nat.mul_pos (lt_of_lt_of_le hL hNL) (Nat.pow_pos hL)
      rw [show 12 * N * L ^ 3 = N * L ^ 3 + 11 * N * L ^ 3 by
        rw [show (12 : ℕ) * N = N + 11 * N by omega, Nat.add_mul]]
      omega
    have hNpos : 1 ≤ N := lt_of_lt_of_le hL hNL
    have hL2_le : L ^ 2 ≤ N * L ^ 3 := by
      calc L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL (by omega)
        _ ≤ N * L ^ 3 := Nat.le_mul_of_pos_left _ hNpos
    have hL_le : L ≤ N * L ^ 3 := le_trans (by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 2 := Nat.pow_le_pow_right hL (by omega)) hL2_le
    have hpc_bd : (sliceSpansWithCost x spans).2 ≤ 3 * N * L ^ 3 := by
      have : spans.length * (L + 1) ≤ 2 * L ^ 2 := by
        calc spans.length * (L + 1) ≤ L * (2 * L) := Nat.mul_le_mul hsp_len (by omega)
          _ = 2 * L ^ 2 := by rw [pow_two]; ac_rfl
      have h1NL3 : 1 ≤ N * L ^ 3 := Nat.mul_pos hNpos (Nat.pow_pos hL)
      rw [show 3 * N * L ^ 3 = N * L ^ 3 + 2 * N * L ^ 3 by
        rw [show (3 : ℕ) * N = N + 2 * N by omega, Nat.add_mul]]
      have h2L2 : 2 * L ^ 2 ≤ 2 * N * L ^ 3 := by
        calc 2 * L ^ 2 ≤ 2 * (N * L ^ 3) := Nat.mul_le_mul_left 2 hL2_le
          _ = 2 * N * L ^ 3 := by ac_rfl
      omega
    have hper : (internalOffsetsWithCost x w).2 +
        (filterMarksWithCost X d x w (internalOffsetsWithCost x w).1).2 +
        spans.length + (sliceSpansWithCost x spans).2 + 1 ≤ 22 * N * L ^ 3 := by
      have h1NL3 : 1 ≤ N * L ^ 3 := Nat.mul_pos hNpos (Nat.pow_pos hL)
      have h4L2 : 4 * L ^ 2 ≤ 4 * N * L ^ 3 := by
        calc 4 * L ^ 2 ≤ 4 * (N * L ^ 3) := Nat.mul_le_mul_left 4 hL2_le
          _ = 4 * N * L ^ 3 := by ac_rfl
      have h22 : 4 * N * L ^ 3 + 12 * N * L ^ 3 + N * L ^ 3 + 3 * N * L ^ 3 + N * L ^ 3 + N * L ^ 3 = 22 * N * L ^ 3 := by
        rw [show (22 : ℕ) * N = 4 * N + 12 * N + N + 3 * N + N + N by omega]
        simp only [Nat.add_mul]
      omega
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, hpc_len, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private lemma predecessorC_preserves_inv {A : Type*} [DecidableEq A]
    (TL X : List (List A)) (d : ℕ) (w : List A)
    (hXfac : ∀ x ∈ X, x ∈ facPlus {y | y ∈ TL}) (hwne : w ≠ []) :
    (predecessorC X d w).Nodup ∧ ∀ p ∈ predecessorC X d w, p ∈ facPlus {y | y ∈ TL} := by
  refine ⟨List.nodup_eraseDups, ?_⟩
  intro p hp
  rw [predecessorC, List.mem_eraseDups] at hp
  obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
  have hxX : x ∈ X := List.mem_of_mem_erase hx
  obtain ⟨_, t, htTL, hxt⟩ := hXfac x hxX
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hp'
  set marks := (internalOffsetsC x w).filter (fun i => parseCountC X (x.take (i + w.length)) == d)
  have hmk_sub : ∀ i ∈ marks, 1 ≤ i ∧ i + w.length < x.length := fun i hi => by
    have := (internalOffsetsC_mem x w i).mp (List.mem_of_mem_filter hi)
    exact ⟨this.1, this.2.1⟩
  have hpw : marks.Pairwise (· < ·) := (List.pairwise_lt_range.filter _).filter _
  have hsp_bounds : sp.1 < sp.2 ∧ sp.2 ≤ x.length := by
    have hgo : ∀ (ms : List ℕ) (prev : ℕ), (prev :: ms).Pairwise (· < ·) →
        (∀ i ∈ ms, i + w.length < x.length) → prev + w.length ≤ x.length →
        ∀ q ∈ (prev :: ms).zip (ms.map (· + w.length) ++ [x.length]),
          q.1 < q.2 ∧ q.2 ≤ x.length := by
      intro ms
      induction ms with
      | nil =>
        intro prev _ _ hpl q hq
        simp only [List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton] at hq
        subst hq
        have hwpos := List.length_pos_iff.mpr hwne
        exact ⟨by omega, le_rfl⟩
      | cons m rest ih =>
        intro prev hp' hb' hpl q hq
        simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at hq
        have hpm := (List.pairwise_cons.mp hp').1 m (by simp)
        have hmb := hb' m (by simp)
        rcases hq with rfl | hrest
        · have hwpos := List.length_pos_iff.mpr hwne
          exact ⟨by omega, by omega⟩
        · exact ih m (List.pairwise_cons.mp hp').2 (fun i hi => hb' i (by simp [hi])) (by omega) q hrest
    have hpw0 : (0 :: marks).Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun i hi => (hmk_sub i hi).1, hpw⟩
    cases hms : marks with
    | nil =>
      simp only [hms, List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton] at hsp
      subst hsp
      exact ⟨List.length_pos_iff.mpr (hXfac x hxX).1, le_rfl⟩
    | cons m rest =>
      have h0le : 0 + w.length ≤ x.length := by
        have := hmk_sub m (by rw [hms]; simp)
        omega
      rw [hms] at hsp hpw0
      exact hgo (m :: rest) 0 hpw0 (fun i hi => (hmk_sub i (by rw [hms]; exact hi)).2) h0le sp hsp
  have hsl_ne : slice x sp.1 sp.2 ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [slice_length _ hsp_bounds.2, List.length_nil] at this; have := hsp_bounds.1; omega
  exact ⟨hsl_ne, t, htTL, (slice_isInfix x hsp_bounds.1.le hsp_bounds.2).trans hxt⟩

theorem targetMoveSeqWithCost_eq_and_poly {A : Type*} [DecidableEq A]
    (TL : List (List A)) (hne : ∀ x ∈ TL, x ≠ []) :
    (targetMoveSeqWithCost TL).1 = targetMoveSeqC TL ∧
    (targetMoveSeqWithCost TL).2 ≤ 128 * (totalLen TL + 1) ^ 9 := by
  refine ⟨?_, ?_⟩
  · unfold targetMoveSeqWithCost targetMoveSeqC; dsimp only
    rw [degreeWithCost_fst, quadBoundWithCost_fst, eraseDupsWithCost_fst,
      buildBackwardWithCost_fst, reverseWithCost_fst]
  · set n := totalLen TL
    set L := n + 1
    set N := L ^ 2
    have hL : 1 ≤ L := Nat.succ_pos n
    have hNL : L ≤ N := by
      calc L = L * 1 := (Nat.mul_one L).symm
        _ ≤ L * L := Nat.mul_le_mul_left L hL
        _ = N := (pow_two L).symm
    have hNpos : 1 ≤ N := lt_of_lt_of_le hL hNL
    have hTL_len : TL.length ≤ n := by
      have hgo : ∀ ys : List (List A), (∀ x ∈ ys, x ≠ []) → ys.length ≤ totalLen ys := by
        intro ys
        induction ys with
        | nil => intro _; simp [totalLen]
        | cons x xs ih =>
          intro h
          have hx := List.length_pos_iff.mpr (h x (by simp))
          have hr := ih (fun y hy => h y (by simp [hy]))
          simp [totalLen] at hr ⊢; omega
      exact hgo TL hne
    have hTL_words : ∀ x ∈ TL, x.length < L := by
      have hgo : ∀ ys : List (List A), ∀ x ∈ ys, x.length ≤ totalLen ys := by
        intro ys
        induction ys with
        | nil => intro x h; cases h
        | cons y ys ih =>
          intro x h
          simp only [totalLen, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp h with rfl | hys
          · omega
          · have := ih x hys; unfold totalLen at this; omega
      intro x hx; have := hgo TL x hx; omega
    have hinv_len : ∀ X : List (List A), X.Nodup → (∀ x ∈ X, x ∈ facPlus {y | y ∈ TL}) →
        X.length ≤ N := by
      intro X hnd hfac
      have hcard := nonempty_factors_card_le TL X.toFinset (by
        intro x hx; exact hfac x (by simpa using hx))
      have hlen_eq : X.length = X.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      rw [hlen_eq]
      have htri : n * (n + 1) / 2 ≤ L ^ 2 := by
        have h1 : n * (n + 1) / 2 ≤ n * (n + 1) := Nat.div_le_self _ _
        have h2 : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ n)
        rw [pow_two]; exact le_trans h1 h2
      exact le_trans hcard htri
    have hpow_mono : ∀ {i j : ℕ}, i ≤ j → L ^ i ≤ L ^ j := fun h => Nat.pow_le_pow_right hL h
    have hL2 : L ^ 2 = N := rfl
    have hstep_bb : ∀ (d fuel : ℕ) (X : List (List A)),
        X.Nodup → (∀ x ∈ X, x ∈ facPlus {y | y ∈ TL}) →
        (buildBackwardWithCost d fuel X).2 ≤ 1 + fuel * (52 * L ^ 7) := by
      intro d fuel
      induction fuel with
      | zero => intro X _ _; simp [buildBackwardWithCost]
      | succ k ih =>
        intro X hnd hfac
        unfold buildBackwardWithCost; dsimp only
        have hXN : X.length ≤ N := hinv_len X hnd hfac
        have hXlt : ∀ x ∈ X, x.length < L := fun x hx => by
          obtain ⟨_, t, htTL, hinf⟩ := hfac x hx
          exact lt_of_le_of_lt hinf.length_le (hTL_words t htTL)
        have hfi := filterInternalWithCost_snd X X hXN hXN hXlt hL
        have hfi_len : (filterInternalWithCost X X).1.length ≤ N := by
          rw [filterInternalWithCost_fst]; exact le_trans (List.length_filter_le _ _) hXN
        have hfi_lt : ∀ x ∈ (filterInternalWithCost X X).1, x.length < L := by
          intro x hx; rw [filterInternalWithCost_fst] at hx; exact hXlt x (List.mem_of_mem_filter hx)
        have hmx := maxByLenWithCost_snd (filterInternalWithCost X X).1 hfi_len hfi_lt
        have hli_bd : (longestInternalWithCost X).2 ≤ 13 * L ^ 6 := by
          unfold longestInternalWithCost; dsimp only
          have h1 : 4 * L ^ 2 + 1 ≤ 5 * L ^ 2 := by have := Nat.pow_pos hL (n := 2); omega
          have h2 : N * (4 * L ^ 2 + 1) ≤ 5 * L ^ 4 := by
            calc N * (4 * L ^ 2 + 1) ≤ L ^ 2 * (5 * L ^ 2) := Nat.mul_le_mul_left _ h1
              _ = 5 * L ^ 4 := by rw [show L ^ 4 = L ^ 2 * L ^ 2 by rw [← Nat.pow_add]]; ac_rfl
          have h3 : 2 + N * (4 * L ^ 2 + 1) ≤ 7 * L ^ 4 := by have := Nat.pow_pos hL (n := 4); omega
          have h4 : N * (2 + N * (4 * L ^ 2 + 1)) ≤ 7 * L ^ 6 := by
            calc N * (2 + N * (4 * L ^ 2 + 1)) ≤ L ^ 2 * (7 * L ^ 4) := Nat.mul_le_mul_left _ h3
              _ = 7 * L ^ 6 := by rw [show L ^ 6 = L ^ 2 * L ^ 4 by rw [← Nat.pow_add]]; ac_rfl
          have h5 : N * (2 * L + 1) ≤ 3 * L ^ 3 := by
            calc N * (2 * L + 1) ≤ L ^ 2 * (3 * L) := Nat.mul_le_mul_left _ (by omega)
              _ = 3 * L ^ 3 := by rw [show L ^ 3 = L ^ 2 * L by rw [Nat.pow_succ]]; ac_rfl
          have hL36 := hpow_mono (i := 3) (j := 6) (by omega)
          have hL6p : 1 ≤ L ^ 6 := Nat.pow_pos hL
          omega
        cases hlw : (longestInternalWithCost X).1 with
        | none =>
          have hL67 := hpow_mono (i := 6) (j := 7) (by omega)
          have hL7p : 1 ≤ L ^ 7 := Nat.pow_pos hL
          simp only [Nat.add_mul, Nat.one_mul]; omega
        | some w =>
          have hwX : w ∈ X := by
            rw [longestInternalWithCost_fst] at hlw
            have := (maxByLen_spec _).2 w hlw |>.1
            exact List.mem_of_mem_filter this
          have hwne : w ≠ [] := (hfac w hwX).1
          have hpr_eq : (predecessorWithCost X d w).1 = predecessorC X d w :=
            predecessorWithCost_fst X d w
          have ⟨hpnd, hpfac⟩ := predecessorC_preserves_inv TL X d w hfac hwne
          have hrest := ih (predecessorWithCost X d w).1 (hpr_eq.symm ▸ hpnd) (hpr_eq.symm ▸ hpfac)
          have hpr_bd : (predecessorWithCost X d w).2 ≤ 38 * L ^ 7 := by
            unfold predecessorWithCost; dsimp only
            have her := eraseOneWithCost_snd w X hXlt
            have her_len : (eraseOneWithCost w X).1.length ≤ N := by
              rw [eraseOneWithCost_fst]; exact le_trans (List.length_erase_le) hXN
            have her_lt : ∀ y ∈ (eraseOneWithCost w X).1, y.length < L := by
              intro y hy; rw [eraseOneWithCost_fst] at hy; exact hXlt y (List.mem_of_mem_erase hy)
            have ⟨hsp_len, hsp_snd⟩ := splitWordsWithCost_snd_and_len X d w (eraseOneWithCost w X).1 hXN hXlt her_lt hL hNL
            have hsp_lt : ∀ p ∈ (splitWordsWithCost X d w (eraseOneWithCost w X).1).1, p.length < L := by
              intro p hp
              rw [splitWordsWithCost_fst] at hp
              obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
              obtain ⟨sp, _, rfl⟩ := List.mem_map.mp hp'
              have hlen_sl : (slice x sp.1 sp.2).length ≤ x.length := by
                unfold slice; exact le_trans (List.length_take_le' _ _) (by rw [List.length_drop]; omega)
              exact lt_of_le_of_lt hlen_sl (her_lt x hx)
            have hM : (splitWordsWithCost X d w (eraseOneWithCost w X).1).1.length ≤ L ^ 3 := by
              calc (splitWordsWithCost X d w (eraseOneWithCost w X).1).1.length
                  ≤ (eraseOneWithCost w X).1.length * L := hsp_len
                _ ≤ N * L := Nat.mul_le_mul_right _ her_len
                _ = L ^ 3 := by rw [← Nat.pow_succ]
            have hdd := eraseDupsWithCost_snd _ hM hL hsp_lt
            have hdd_bd : (eraseDupsWithCost (splitWordsWithCost X d w (eraseOneWithCost w X).1).1).2 ≤ 6 * L ^ 7 := by
              have h1 : L ^ 3 * (L + 2) ≤ 3 * L ^ 4 := by
                calc L ^ 3 * (L + 2) ≤ L ^ 3 * (3 * L) := Nat.mul_le_mul_left _ (by omega)
                  _ = 3 * L ^ 4 := by rw [show L ^ 4 = L ^ 3 * L by rw [Nat.pow_succ]]; ac_rfl
              have h2 : L ^ 3 * (L + 2) + 2 ≤ 5 * L ^ 4 := by have := Nat.pow_pos hL (n := 4); omega
              have h3 : L ^ 3 * (L ^ 3 * (L + 2) + 2) ≤ 5 * L ^ 7 := by
                calc L ^ 3 * (L ^ 3 * (L + 2) + 2) ≤ L ^ 3 * (5 * L ^ 4) := Nat.mul_le_mul_left _ h2
                  _ = 5 * L ^ 7 := by rw [show L ^ 7 = L ^ 3 * L ^ 4 by rw [← Nat.pow_add]]; ac_rfl
              have : 1 ≤ L ^ 7 := Nat.pow_pos hL
              omega
            have hsp_bd : (splitWordsWithCost X d w (eraseOneWithCost w X).1).2 ≤ 23 * L ^ 7 := by
              have h1 : (eraseOneWithCost w X).1.length * (22 * N * L ^ 3) ≤ 22 * L ^ 7 := by
                calc (eraseOneWithCost w X).1.length * (22 * N * L ^ 3)
                    ≤ N * (22 * N * L ^ 3) := Nat.mul_le_mul_right _ her_len
                  _ = 22 * L ^ 7 := by dsimp only [N]; rw [show L ^ 7 = L ^ 2 * (L ^ 2 * L ^ 3) by rw [← Nat.pow_add, ← Nat.pow_add]]; ac_rfl
              have : 1 ≤ L ^ 7 := Nat.pow_pos hL
              omega
            have her_bd : (eraseOneWithCost w X).2 ≤ 4 * L ^ 7 := by
              have h2 : X.length * (L + 2) ≤ 3 * L ^ 3 := by
                calc X.length * (L + 2) ≤ N * (3 * L) := Nat.mul_le_mul hXN (by omega)
                  _ = 3 * L ^ 3 := by dsimp only [N]; rw [show L ^ 3 = L ^ 2 * L by rw [Nat.pow_succ]]; ac_rfl
              have := hpow_mono (i := 3) (j := 7) (by omega)
              have : 1 ≤ L ^ 7 := Nat.pow_pos hL
              omega
            have : 1 ≤ L ^ 7 := Nat.pow_pos hL
            omega
          have hL67 := hpow_mono (i := 6) (j := 7) (by omega)
          have hL7p : 1 ≤ L ^ 7 := Nat.pow_pos hL
          simp only [Nat.add_mul, Nat.one_mul]; omega
    -- Bound fuel = quadBoundC TL ≤ L^2
    have hfuel_bd : (quadBoundWithCost TL).1 ≤ L ^ 2 := by
      rw [quadBoundWithCost_fst, quadBoundC]
      have hsq : ∀ ys : List (List A),
          (ys.map (fun x => Nat.choose (x.length - 1) 2)).sum ≤ (totalLen ys) ^ 2 := by
        intro ys
        induction ys with
        | nil => simp [totalLen]
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, totalLen] at ih ⊢
          have hc : Nat.choose (x.length - 1) 2 ≤ x.length ^ 2 := by
            have h1 : Nat.choose (x.length - 1) 2 = (x.length - 1) * (x.length - 2) / 2 :=
              Nat.choose_two_right (x.length - 1)
            rw [h1]
            calc (x.length - 1) * (x.length - 2) / 2
                ≤ (x.length - 1) * (x.length - 2) := Nat.div_le_self _ _
              _ ≤ x.length * x.length := Nat.mul_le_mul (by omega) (by omega)
              _ = x.length ^ 2 := (pow_two _).symm
          have hadd : x.length ^ 2 + (xs.map List.length).sum ^ 2 ≤
              (x.length + (xs.map List.length).sum) ^ 2 := by
            rw [pow_two, pow_two, pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
      have hsub_sum : ((TL.eraseDups.map (fun x => Nat.choose (x.length - 1) 2)).sum) ≤
          (TL.map (fun x => Nat.choose (x.length - 1) 2)).sum := by
        have hgo : ∀ (ys zs : List (List A)), ys.Sublist zs →
            (ys.map (fun x => Nat.choose (x.length - 1) 2)).sum ≤
            (zs.map (fun x => Nat.choose (x.length - 1) 2)).sum := by
          intro ys zs h
          induction h with
          | slnil => simp
          | cons _ _ ih => simp; omega
          | cons_cons _ _ ih => simp; omega
        exact hgo TL.eraseDups TL List.eraseDups_sublist
      calc (TL.eraseDups.map (fun x => Nat.choose (x.length - 1) 2)).sum
          ≤ (TL.map (fun x => Nat.choose (x.length - 1) 2)).sum := hsub_sum
        _ ≤ n ^ 2 := hsq TL
        _ ≤ L ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
    -- Combine top-level costs
    unfold targetMoveSeqWithCost; dsimp only
    have hdg_bd : (degreeWithCost TL).2 ≤ 14 * L ^ 4 := by
      unfold degreeWithCost; dsimp only
      have hmx := maxByLenWithCost_snd TL (le_trans hTL_len (by omega : n ≤ N)) hTL_words
      have h1 : N * (2 * L + 1) ≤ 3 * L ^ 3 := by
        calc N * (2 * L + 1) ≤ L ^ 2 * (3 * L) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * L ^ 3 := by rw [show L ^ 3 = L ^ 2 * L by rw [Nat.pow_succ]]; ac_rfl
      have hL34 := hpow_mono (i := 3) (j := 4) (by omega)
      have hL4p : 1 ≤ L ^ 4 := Nat.pow_pos hL
      cases hmv : (maxByLenWithCost TL).1 with
      | none => dsimp only; omega
      | some x =>
        dsimp only
        have hxTL : x ∈ TL := by
          rw [maxByLenWithCost_fst] at hmv; exact ((maxByLen_spec TL).2 x hmv).1
        have hpc := parseCountWithCost_snd TL x (le_trans hTL_len (by omega : n ≤ N))
          hTL_words (hTL_words x hxTL) hL hNL
        have : 9 * N * L ^ 2 = 9 * L ^ 4 := by dsimp only [N]; rw [show L ^ 4 = L ^ 2 * L ^ 2 by rw [← Nat.pow_add]]; ac_rfl
        omega
    have hdd_bd : (eraseDupsWithCost TL).2 ≤ 6 * L ^ 3 := by
      have h := eraseDupsWithCost_snd TL (M := L) (by omega) hL hTL_words
      have h1 : L * (L + 2) ≤ 3 * L ^ 2 := by
        calc L * (L + 2) ≤ L * (3 * L) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * L ^ 2 := by rw [pow_two]; ac_rfl
      have h2 : L * (L + 2) + 2 ≤ 5 * L ^ 2 := by have := Nat.pow_pos hL (n := 2); omega
      have h3 : L * (L * (L + 2) + 2) ≤ 5 * L ^ 3 := by
        calc L * (L * (L + 2) + 2) ≤ L * (5 * L ^ 2) := Nat.mul_le_mul_left _ h2
          _ = 5 * L ^ 3 := by rw [show L ^ 3 = L * L ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]; ac_rfl
      have : 1 ≤ L ^ 3 := Nat.pow_pos hL
      omega
    have hqb_bd : (quadBoundWithCost TL).2 ≤ 9 * L ^ 3 := by
      unfold quadBoundWithCost; dsimp only
      have hgo : ∀ ys : List (List A), (∀ y ∈ ys, y.length < L) →
          (quadBoundLoopWithCost ys).2 ≤ 1 + ys.length * L := by
        intro ys
        induction ys with
        | nil => intro _; simp [quadBoundLoopWithCost]
        | cons y ys ih =>
          intro hys
          unfold quadBoundLoopWithCost; dsimp only
          have hy := hys y (by simp)
          have hr := ih (fun z hz => hys z (by simp [hz]))
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      have hdl : (eraseDupsWithCost TL).1.length ≤ L := by
        rw [eraseDupsWithCost_fst]
        exact le_trans List.eraseDups_sublist.length_le (by omega)
      have hdt : ∀ y ∈ (eraseDupsWithCost TL).1, y.length < L := by
        intro y hy; rw [eraseDupsWithCost_fst, List.mem_eraseDups] at hy
        exact hTL_words y hy
      have hlp := hgo (eraseDupsWithCost TL).1 hdt
      have hmul : (eraseDupsWithCost TL).1.length * L ≤ L ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul_right L hdl
      have hL23 := hpow_mono (i := 2) (j := 3) (by omega)
      have : 1 ≤ L ^ 3 := Nat.pow_pos hL
      omega
    have hdd_fac : ∀ x ∈ (eraseDupsWithCost TL).1, x ∈ facPlus {y | y ∈ TL} := by
      intro x hx; rw [eraseDupsWithCost_fst, List.mem_eraseDups] at hx
      exact ⟨hne x hx, x, hx, List.infix_refl x⟩
    have hdd_nd : (eraseDupsWithCost TL).1.Nodup := by
      rw [eraseDupsWithCost_fst]; exact List.nodup_eraseDups
    set d₀ := (degreeWithCost TL).1
    set fuel₀ := (quadBoundWithCost TL).1
    set init₀ := (eraseDupsWithCost TL).1
    set seq₀ := (buildBackwardWithCost d₀ fuel₀ init₀).1
    have hbb_bd : (buildBackwardWithCost d₀ fuel₀ init₀).2 ≤ 53 * L ^ 9 := by
      have h := hstep_bb d₀ fuel₀ init₀ hdd_nd hdd_fac
      have hprod : fuel₀ * (52 * L ^ 7) ≤ 52 * L ^ 9 := by
        calc fuel₀ * (52 * L ^ 7)
            ≤ L ^ 2 * (52 * L ^ 7) := Nat.mul_le_mul_right _ hfuel_bd
          _ = 52 * L ^ 9 := by rw [show L ^ 9 = L ^ 2 * L ^ 7 by rw [← Nat.pow_add]]; ac_rfl
      have h1L9 : 1 ≤ L ^ 9 := Nat.pow_pos hL
      exact le_trans h (le_trans (Nat.add_le_add h1L9 hprod) (by rw [Nat.add_comm, ← Nat.succ_mul]))
    have hrv_bd : (reverseWithCost seq₀).2 ≤ 2 * L ^ 2 := by
      rw [reverseWithCost_snd]
      have hblen : ∀ (d fuel : ℕ) (X : List (List A)),
          (buildBackwardWithCost d fuel X).1.length ≤ fuel := by
        intro d fuel
        induction fuel with
        | zero => intro X; simp [buildBackwardWithCost]
        | succ k ih =>
          intro X; unfold buildBackwardWithCost; dsimp only
          cases (longestInternalWithCost X).1 with
          | none => simp
          | some w => dsimp only; rw [List.length_cons]; have := ih (predecessorWithCost X d w).1; omega
      have hlen : seq₀.length ≤ L ^ 2 := le_trans (hblen d₀ fuel₀ init₀) hfuel_bd
      have h1L2 : 1 ≤ L ^ 2 := Nat.pow_pos hL
      exact le_trans (Nat.add_le_add hlen h1L2) (by rw [Nat.two_mul])
    have hL29 := hpow_mono (i := 2) (j := 9) (by omega)
    have hL39 := hpow_mono (i := 3) (j := 9) (by omega)
    have hL49 := hpow_mono (i := 4) (j := 9) (by omega)
    have h1L9 : 1 ≤ L ^ 9 := Nat.pow_pos hL
    have hc1 : (degreeWithCost TL).2 ≤ 14 * L ^ 9 := le_trans hdg_bd (Nat.mul_le_mul_left 14 hL49)
    have hc2 : (eraseDupsWithCost TL).2 ≤ 6 * L ^ 9 := le_trans hdd_bd (Nat.mul_le_mul_left 6 hL39)
    have hc3 : (quadBoundWithCost TL).2 ≤ 9 * L ^ 9 := le_trans hqb_bd (Nat.mul_le_mul_left 9 hL39)
    have hc5 : (reverseWithCost seq₀).2 ≤ 2 * L ^ 9 := le_trans hrv_bd (Nat.mul_le_mul_left 2 hL29)
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc1 hc3) hc2) hbb_bd) hc5
    have hsum2 := Nat.add_le_add hsum h1L9
    refine le_trans hsum2 ?_
    have hcoef : 14 * L ^ 9 + 9 * L ^ 9 + 6 * L ^ 9 + 53 * L ^ 9 + 2 * L ^ 9 + L ^ 9 = 85 * L ^ 9 := by
      rw [show (85 : ℕ) = 14 + 9 + 6 + 53 + 2 + 1 by rfl]
      simp only [Nat.add_mul, Nat.one_mul]
    rw [hcoef]
    exact Nat.mul_le_mul_right (L ^ 9) (by omega)

end BifixTransformations
