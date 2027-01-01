module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.CodeFoundations
public import FullCyclesInPrefixCodes.FlowerAutomaton
public import FullCyclesInPrefixCodes.BaseConstruction
public import FullCyclesInPrefixCodes.BaseGroup
public import FullCyclesInPrefixCodes.Indecomposability
public import FullCyclesInPrefixCodes.BaseIndecomp
public import FullCyclesInPrefixCodes.DegreeMultiply
public import FullCyclesInPrefixCodes.MainCorollaries

@[expose] public section

set_option autoImplicit false

/-!
# Accessible restriction, `IsCodeGroupOf`, and §13 indecomposability for `expandedDFA`

Restricts any complete DFA `M` to its reachable states `accDFA M`, preserving `firstReturns`,
`EventuallyReturns`, minimal images (when `dfaGroup` is transitive), and `dfaGroup`.
Applies this to `expandedDFA hk hq` (`k ≥ 3` odd, `q ≥ 2`, `2 ∣ q`) to prove:
- `expanded_isCodeGroupOf`: `IsCodeGroupOf (firstReturns (expandedDFA hk hq)) (expandedConjGroup hk hodd hq)`
- `expanded_indecomposable` (§13): `IsIndecomposablePrefixCode (firstReturns (expandedDFA hk hq))`
- `even_non_pow_two_alternating_indecomposable` (§§12–13): every even `d ≥ 6` not a power of two
  is realized by an indecomposable finite maximal binary prefix code with Suschkewitch group
  `Alt_d` (primitive, simple, order `d!/2`, `(d - 2)`-transitive, no `d`-cycle).
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-- States reachable from `M.root`. -/
def AccState {α Q : Type*} (M : CompleteDFA α Q) : Type _ :=
  {q : Q // ∃ w : List α, M.run M.root w = q}

/-- Restriction of a complete DFA `M` to its accessible states. -/
def accDFA {α Q : Type*} (M : CompleteDFA α Q) : CompleteDFA α (AccState M) where
  root := ⟨M.root, [], rfl⟩
  step s c := ⟨M.step s.1 c, let ⟨w, hw⟩ := s.2; ⟨w ++ [c], by rw [M.run_append, hw]; rfl⟩⟩

theorem accDFA_run_val {α Q : Type*} (M : CompleteDFA α Q) (s : AccState M) (w : List α) :
    ((accDFA M).run s w).1 = M.run s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih ((accDFA M).step s c)

theorem accDFA_isAccessible {α Q : Type*} (M : CompleteDFA α Q) : IsAccessible (accDFA M) :=
  fun s => let ⟨w, hw⟩ := s.2; ⟨w, Subtype.ext ((accDFA_run_val M (accDFA M).root w).trans hw)⟩

theorem accDFA_eventuallyReturns {α Q : Type*} (M : CompleteDFA α Q)
    (hret : EventuallyReturns M) : EventuallyReturns (accDFA M) := by
  obtain ⟨N, hN⟩ := hret
  refine ⟨N, fun s w hw => ?_⟩
  obtain ⟨v, hne, hpre, hv⟩ := hN s.1 w hw
  exact ⟨v, hne, hpre, Subtype.ext ((accDFA_run_val M s v).trans hv)⟩

theorem accDFA_firstReturns {α Q : Type*} (M : CompleteDFA α Q) :
    firstReturns (accDFA M) = firstReturns M := by
  ext w
  change (w ≠ [] ∧ (accDFA M).run (accDFA M).root w = (accDFA M).root ∧
      ∀ v, v ≠ [] → v <+: w → v ≠ w → (accDFA M).run (accDFA M).root v ≠ (accDFA M).root) ↔
    (w ≠ [] ∧ M.run M.root w = M.root ∧
      ∀ v, v ≠ [] → v <+: w → v ≠ w → M.run M.root v ≠ M.root)
  have heq : ∀ u : List α, (accDFA M).run (accDFA M).root u = (accDFA M).root ↔ M.run M.root u = M.root :=
    fun u => by
      constructor
      · intro h; exact (accDFA_run_val M (accDFA M).root u).symm.trans (congrArg Subtype.val h)
      · intro h; exact Subtype.ext ((accDFA_run_val M (accDFA M).root u).trans h)
  exact and_congr_right fun _ => and_congr (heq w)
    (forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
      not_congr (heq _))

/-- If `D` is a minimal image of `M` whose group acts transitively on `D`, then every state
of `D` is accessible, and the lift `D_acc` is a minimal image of `accDFA M` with isomorphic
`dfaGroup`. -/
theorem accDFA_minImage_of_transitive {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) [Fintype (AccState M)] [DecidableEq (AccState M)]
    {D : Finset Q} (hD : IsMinImage M D)
    (htrans : IsTransitivePerm (dfaGroup M D hD)) :
    ∃ (D_acc : Finset (AccState M)) (hD_acc : IsMinImage (accDFA M) D_acc)
      (e : {q // q ∈ D} ≃ {s // s ∈ D_acc}),
      D_acc.card = D.card ∧
      (∀ q : {q // q ∈ D}, (e q).1.1 = q.1) ∧
      (∀ g : Equiv.Perm {q // q ∈ D}, e.permCongr g ∈ dfaGroup (accDFA M) D_acc hD_acc ↔ g ∈ dfaGroup M D hD) := by
  obtain ⟨w_D, hw_D⟩ := hD.1
  have hmem_acc : ∀ q ∈ D, ∃ w : List α, M.run M.root w = q := fun q hq => by
    let p0 : Q := M.run M.root w_D
    have hp0 : p0 ∈ D := hw_D ▸ Finset.mem_image.mpr ⟨M.root, Finset.mem_univ _, rfl⟩
    obtain ⟨g, ⟨u, hu⟩, hgu⟩ := htrans ⟨p0, hp0⟩ ⟨q, hq⟩
    refine ⟨w_D ++ u, ?_⟩
    rw [M.run_append]
    exact (hu ⟨p0, hp0⟩).trans (congrArg Subtype.val hgu)
  let D_acc : Finset (AccState M) := Finset.univ.filter (fun s : AccState M => s.1 ∈ D)
  have hcard : D_acc.card = D.card := by
    refine Finset.card_bij (fun s _ => s.1) (fun s hs => (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun q hq => ?_)
    exact ⟨⟨q, hmem_acc q hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have hsub_img : dfaImage (accDFA M) Finset.univ w_D ⊆ D_acc := fun s hs => by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [accDFA_run_val]
    exact hw_D ▸ Finset.mem_image.mpr ⟨t.1, Finset.mem_univ _, rfl⟩
  have hle_img : ∀ u : List α, D_acc.card ≤ (dfaImage (accDFA M) Finset.univ u).card := fun u => by
    have hinj : Set.InjOn (fun q => M.run q u) (D : Set Q) :=
      (isMinImage_image_and_injOn M hD u).2
    exact Finset.card_le_card_of_injOn (fun s => (accDFA M).run s u)
      (fun s _ => Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
      (fun s₁ hs₁ s₂ hs₂ heq => Subtype.ext (hinj (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2
        ((accDFA_run_val M s₁ u).symm.trans ((congrArg Subtype.val heq).trans (accDFA_run_val M s₂ u)))))
  have heq_img : dfaImage (accDFA M) Finset.univ w_D = D_acc :=
    Finset.eq_of_subset_of_card_le hsub_img (hle_img w_D)
  have hD_acc : IsMinImage (accDFA M) D_acc := ⟨⟨w_D, heq_img⟩, hle_img⟩
  let e : {q // q ∈ D} ≃ {s // s ∈ D_acc} :=
    Equiv.ofBijective
      (fun q => ⟨⟨q.1, hmem_acc q.1 q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => Subtype.ext (congrArg (fun x => x.1.1) h),
         by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard.symm⟩)
  refine ⟨D_acc, hD_acc, e, hcard, fun _ => rfl, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun q => ?_⟩
    have h := hw (e q)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h
    exact (accDFA_run_val M (e q).1 w).symm.trans (congrArg Subtype.val h)
  · rintro ⟨w, hw⟩
    refine ⟨w, fun s => Subtype.ext ?_⟩
    rw [accDFA_run_val]
    have h := hw (e.symm s)
    have hval : (e.symm s).1 = s.1.1 := congrArg (fun x => x.1.1) (e.apply_symm_apply s)
    rw [Equiv.permCongr_apply]
    change M.run s.1.1 w = (g (e.symm s)).1
    rw [← hval]
    exact h

theorem expandedDFA_wf_of_reachable {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (st : ExpandedState k q)
    (hreach : ∃ w : List (Fin 2), (expandedDFA hk hq).run (expandedRoot hk hq) w = st) :
    st.1 = baseRoot hk → st.2.1.val = 0 → st = expandedRoot hk hq := by
  obtain ⟨w, hw⟩ := hreach
  induction w using List.reverseRecOn generalizing st with
  | nil =>
    intro _ _; exact hw.symm
  | append_singleton u c _ =>
    rw [CompleteDFA.run_append] at hw
    intro h1 h2
    let prev := (expandedDFA hk hq).run (expandedRoot hk hq) u
    have hstep : st = (expandedDFA hk hq).step prev c := hw.symm
    let p := if decide (prev.2.2.val = 11 * q - 1 ∧ c = 1) then
        extraRho hk hq (phaseStep hk hq (prev.1, prev.2.1) c).1 (phaseStep hk hq (prev.1, prev.2.1) c).2
      else phaseStep hk hq (prev.1, prev.2.1) c
    have hs1 : p.1 = baseRoot hk := by
      have := congrArg Prod.fst hstep; dsimp [expandedDFA] at this; exact this.symm.trans h1
    have hs2 : p.2.val = 0 := by
      have := congrArg (fun x => x.2.1.val) hstep; dsimp [expandedDFA] at this; exact this.symm.trans h2
    have ht : st.2.2 = ⟨0, by omega⟩ := by
      have := congrArg (fun x => x.2.2) hstep
      dsimp only [expandedDFA] at this
      rw [this]
      exact ite_eq_left ⟨hs1, hs2⟩
    exact Prod.ext h1 (Prod.ext (Fin.ext h2) ht)

private theorem expanded_transitive_E {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q) :
    IsTransitivePerm (dfaGroup (expandedDFA hk hq) (expandedE hk hq) (expandedDFA_minImage_E hk hodd hq)) := by
  have hspec := expanded_group_eq_alternating hk hodd hq
  have hprim := hspec.2.2.2.1
  let e0 := expandedEEquiv hk hq
  intro x y
  obtain ⟨g, hg, hxy⟩ := hprim.1 (finProdFinEquiv (e0.symm x)) (finProdFinEquiv (e0.symm y))
  obtain ⟨σ, hσ, hσ_eq⟩ := Subgroup.mem_map.mp hg
  obtain ⟨τ, hτ, hτ_eq⟩ := hσ
  refine ⟨τ, hτ, ?_⟩
  apply e0.symm.injective; apply finProdFinEquiv.injective
  have h1 : finProdFinEquiv.permCongr σ (finProdFinEquiv (e0.symm x)) =
      finProdFinEquiv (e0.symm y) := by
    have : finProdFinEquiv.permCongr σ = g := hσ_eq
    rwa [this]
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
  have h2 : e0.symm.permCongr τ = σ := hτ_eq
  rw [← h2, Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
  exact h1

/-- `expandedConjGroup` is a realization of the Suschkewitch group of
`firstReturns (expandedDFA hk hq)`. -/
theorem expanded_isCodeGroupOf {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q) :
    IsCodeGroupOf (firstReturns (expandedDFA hk hq)) (expandedConjGroup hk hodd hq) := by
  classical
  have : Fintype (AccState (expandedDFA hk hq)) := Subtype.fintype _
  have htrans := expanded_transitive_E hk hodd hq
  obtain ⟨D_acc, hD_acc, e, _, _, he⟩ := accDFA_minImage_of_transitive
    (expandedDFA hk hq) (expandedDFA_minImage_E hk hodd hq) htrans
  have hG_acc : IsCodeGroupOf (firstReturns (accDFA (expandedDFA hk hq)))
      (dfaGroup (accDFA (expandedDFA hk hq)) D_acc hD_acc) :=
    isCodeGroupOf_firstReturns (accDFA (expandedDFA hk hq))
      (accDFA_isAccessible _) (accDFA_eventuallyReturns _ (expandedDFA_eventuallyReturns hk hq)) hD_acc
  rw [accDFA_firstReturns] at hG_acc
  have hG_E : IsCodeGroupOf (firstReturns (expandedDFA hk hq))
      (dfaGroup (expandedDFA hk hq) (expandedE hk hq) (expandedDFA_minImage_E hk hodd hq)) := by
    have hmap := isCodeGroupOf_map_permCongr hG_acc e.symm
    have hEq : (dfaGroup (accDFA (expandedDFA hk hq)) D_acc hD_acc).map
        (Equiv.permCongrHom e.symm).toMonoidHom =
        dfaGroup (expandedDFA hk hq) (expandedE hk hq) (expandedDFA_minImage_E hk hodd hq) := by
      ext g; constructor
      · rintro ⟨h, hh, rfl⟩
        refine (he (e.symm.permCongr h)).mp ?_
        have hcomp : e.permCongr (e.symm.permCongr h) = h := by ext z; simp [Equiv.permCongr_apply]
        rwa [hcomp]
      · intro hg
        refine ⟨e.permCongr g, (he g).mpr hg, ?_⟩
        apply Equiv.ext; intro z; simp [Equiv.permCongr_apply]
    rwa [hEq] at hmap
  let e_fin := (expandedEEquiv hk hq).symm.trans finProdFinEquiv
  have hmap_fin := isCodeGroupOf_map_permCongr hG_E e_fin
  have hEq_fin : (dfaGroup (expandedDFA hk hq) (expandedE hk hq) (expandedDFA_minImage_E hk hodd hq)).map
      (Equiv.permCongrHom e_fin).toMonoidHom = expandedConjGroup hk hodd hq := by
    ext g; simp only [expandedConjGroup, Subgroup.mem_map]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨(expandedEEquiv hk hq).symm.permCongr τ, ⟨τ, hτ, rfl⟩, by
        ext x; change (finProdFinEquiv ((expandedEEquiv hk hq).symm (τ ((expandedEEquiv hk hq) (finProdFinEquiv.symm x))))).val = _
        rfl⟩
    · rintro ⟨σ, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨τ, hτ, by
        ext x; change (finProdFinEquiv ((expandedEEquiv hk hq).symm (τ ((expandedEEquiv hk hq) (finProdFinEquiv.symm x))))).val = _
        rfl⟩
  rwa [hEq_fin] at hmap_fin

/-- **§13 (Extended `Alt_{2kq}` indecomposability)**: For every odd `k ≥ 3` and every even `q ≥ 2`
(in particular every `q = 2^s ≥ 2`), the binary prefix code `firstReturns (expandedDFA hk hq)`
is indecomposable. -/
theorem expanded_indecomposable {k q : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hq : 2 ≤ q)
    (heven : 2 ∣ q) :
    IsIndecomposablePrefixCode (firstReturns (expandedDFA hk hq)) := by
  classical
  have : Fintype (AccState (expandedDFA hk hq)) := Subtype.fintype _
  have hspec := expanded_group_eq_alternating hk hodd hq
  have hprim_fin : IsPrimitivePerm (expandedConjGroup hk hodd hq) := hspec.2.2.2.1
  let e0 := expandedEEquiv hk hq
  have htrans := expanded_transitive_E hk hodd hq
  obtain ⟨D_acc, hD_acc, e, hcard_acc, _, he⟩ := accDFA_minImage_of_transitive
    (expandedDFA hk hq) (expandedDFA_minImage_E hk hodd hq) htrans
  have hcard : D_acc.card = 2 * k * q := hcard_acc.trans (expandedE_card hk hq)
  let e_all : {s // s ∈ D_acc} ≃ Fin (2 * k * q) := (e.symm.trans e0.symm).trans finProdFinEquiv
  have hprim_acc : IsPrimitivePerm (dfaGroup (accDFA (expandedDFA hk hq)) D_acc hD_acc) := by
    have hG_map : (dfaGroup (accDFA (expandedDFA hk hq)) D_acc hD_acc).map
        (Equiv.permCongrHom e_all).toMonoidHom = expandedConjGroup hk hodd hq := by
      ext g; simp only [expandedConjGroup, Subgroup.mem_map]
      constructor
      · rintro ⟨h, hh, rfl⟩
        have hτ : e.symm.permCongr h ∈ dfaGroup (expandedDFA hk hq) (expandedE hk hq) (expandedDFA_minImage_E hk hodd hq) := by
          refine (he _).mp ?_
          have hcomp : e.permCongr (e.symm.permCongr h) = h := by ext z; simp [Equiv.permCongr_apply]
          exact hcomp.symm ▸ hh
        exact ⟨e0.symm.permCongr (e.symm.permCongr h), ⟨e.symm.permCongr h, hτ, rfl⟩, by
          ext x
          change (finProdFinEquiv (e0.symm (e.symm (h (e (e0 (finProdFinEquiv.symm x))))))).val =
            (finProdFinEquiv (e0.symm (e.symm (h (e (e0 (finProdFinEquiv.symm x))))))).val
          rfl⟩
      · rintro ⟨σ, ⟨τ, hτ, rfl⟩, rfl⟩
        exact ⟨e.permCongr τ, (he τ).mpr hτ, by
          ext x
          change (finProdFinEquiv (e0.symm (e.symm (e (τ (e.symm (e (e0 (finProdFinEquiv.symm x))))))))).val =
            (finProdFinEquiv (e0.symm (τ (e0 (finProdFinEquiv.symm x))))).val
          simp only [Equiv.symm_apply_apply]⟩
    have hprim_m := hG_map ▸ hprim_fin
    refine ⟨fun x y => ?_, fun B hBnt hBne => ?_⟩
    · obtain ⟨_, ⟨g, hg, rfl⟩, hgx⟩ := hprim_m.1 (e_all x) (e_all y)
      exact ⟨g, hg, e_all.injective (by simpa [Equiv.permCongr_apply] using hgx)⟩
    · have hB'nt : (e_all '' B).Nontrivial := hBnt.image e_all.injective
      have hB'ne : e_all '' B ≠ Set.univ := fun hu => hBne (by
        ext y; simp; obtain ⟨x, hx, hxe⟩ := hu ▸ Set.mem_univ (e_all y)
        rwa [e_all.injective hxe] at hx)
      obtain ⟨_, ⟨g, hg, rfl⟩, hnot⟩ := hprim_m.2 (e_all '' B) hB'nt hB'ne
      refine ⟨g, hg, fun hdisj => hnot ?_⟩
      rcases hdisj with hfix | hdis
      · left; ext z; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨g x, hfix ▸ ⟨x, hx, rfl⟩, by simp [Equiv.permCongr_apply]⟩
        · rintro ⟨x, hx, rfl⟩
          have hinv : g⁻¹ x ∈ B := by
            obtain ⟨y, hy, hyx⟩ := hfix.symm ▸ hx
            rwa [← hyx, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          exact ⟨e_all (g⁻¹ x), ⟨g⁻¹ x, hinv, rfl⟩, by simp [Equiv.permCongr_apply]⟩
      · right; rw [Set.disjoint_left] at hdis ⊢
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hye⟩
        exact hdis ⟨x, hx, e_all.injective (by simpa [Equiv.permCongr_apply] using hye.symm)⟩ hy
  have ⟨ha, hb⟩ := expandedDFA_letter_orders hk hq
  have ha_min : ∀ i, 0 < i → i < 8 * k * q →
      (expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate i 0) ≠ expandedRoot hk hq :=
    fun i hi0 hilt hri => ha.2.2.2 (List.replicate i 0)
      (by intro h; have := congrArg List.length h; simp at this; omega)
      ⟨List.replicate (8 * k * q - i) 0, by rw [← List.replicate_add, show i + (8 * k * q - i) = 8 * k * q by omega]⟩
      (by intro h; have := congrArg List.length h; simp at this; omega) hri
  have hb_min : ∀ i, 0 < i → i < 4 * k * q →
      (expandedDFA hk hq).run (expandedRoot hk hq) (List.replicate i 1) ≠ expandedRoot hk hq :=
    fun i hi0 hilt hri => hb.2.2.2 (List.replicate i 1)
      (by intro h; have := congrArg List.length h; simp at this; omega)
      ⟨List.replicate (4 * k * q - i) 1, by rw [← List.replicate_add, show i + (4 * k * q - i) = 4 * k * q by omega]⟩
      (by intro h; have := congrArg List.length h; simp at this; omega) hri
  have hret := expandedDFA_eventuallyReturns hk hq
  have h_ind := indecomposable_of_witness_nonmin (accDFA (expandedDFA hk hq))
    (accDFA_isAccessible _) (accDFA_eventuallyReturns _ hret) hD_acc hprim_acc (q := q)
    (by omega) (by rw [hcard]; nlinarith)
    ⟨Subtype.ext ((accDFA_run_val _ _ _).trans (by rw [hcard, show 4 * (2 * k * q) = 8 * k * q by ring]; exact ha.2.2.1)),
     fun i hi0 hilt hri => ha_min i hi0 (by rw [hcard] at hilt; linarith)
       ((accDFA_run_val _ _ _).symm.trans (congrArg Subtype.val hri))⟩
    ⟨Subtype.ext ((accDFA_run_val _ _ _).trans (by rw [hcard, show 2 * (2 * k * q) = 4 * k * q by ring]; exact hb.2.2.1)),
     fun i hi0 hilt hri => hb_min i hi0 (by rw [hcard] at hilt; linarith)
       ((accDFA_run_val _ _ _).symm.trans (congrArg Subtype.val hri))⟩
    (by
      obtain ⟨v, hv1, hv2⟩ := expandedDFA_v_witness hk hq
      exact ⟨v, Subtype.ext ((accDFA_run_val _ _ _).trans hv1),
        Subtype.ext ((accDFA_run_val _ _ _).trans hv2)⟩)
    (fun s hs => by
      have hsne : s.1 ≠ expandedRoot hk hq := fun h0 => hs (Subtype.ext h0)
      have hwf : s.1.1 = baseRoot hk → s.1.2.1.val ≠ 0 := fun h1 h2 =>
        hsne (expandedDFA_wf_of_reachable hk hq s.1 s.2 h1 h2)
      obtain ⟨t, ht0, htlt, htret⟩ := expandedDFA_no_2d_ret hk hq s.1 hsne hwf
      exact ⟨t, ht0, by rw [hcard]; linarith, Subtype.ext ((accDFA_run_val _ _ _).trans htret)⟩)
    (fun s h1 t ht0 htret hfirst =>
      expandedDFA_a_ret_odd_of_even hk hq heven s.1 (congrArg Subtype.val h1) t ht0
        ((accDFA_run_val _ _ _).symm.trans (congrArg Subtype.val htret))
        (fun j hj0 hjt hretj => hfirst j hj0 hjt (Subtype.ext ((accDFA_run_val _ _ _).trans hretj))))
  rwa [accDFA_firstReturns] at h_ind

/-- **§§12–13 Main Theorem**: Every even integer `d ≥ 6` that is NOT a power of `2` is the degree
of an **indecomposable** finite maximal binary prefix code `X` whose Suschkewitch group
`G(X)` is `Alt_d` — primitive, simple, of order `d! / 2`, `(d - 2)`-transitive, and containing
no full `d`-cycle. -/
theorem even_non_pow_two_alternating_indecomposable (d : ℕ) (hd : 6 ≤ d)
    (heven : Even d) (hnpow : ¬ ∃ t : ℕ, d = 2 ^ t) :
    ∃ (X : Set (List (Fin 2))) (G : Subgroup (Perm (Fin d))),
      IsFiniteMaximalPrefixCode X ∧
      IsIndecomposablePrefixCode X ∧
      IsCodeGroupOf X G ∧
      G = alternatingGroup (Fin d) ∧
      Nat.card G = Nat.factorial d / 2 ∧
      IsKTransitivePerm G (d - 2) ∧
      IsPrimitivePerm G ∧
      IsSimpleGroup G ∧
      ¬ HasFullCycle G := by
  have hd_pos : d ≠ 0 := by omega
  obtain ⟨a, m, hm_odd, hd_eq⟩ := Nat.exists_eq_two_pow_mul_odd hd_pos
  have ha_ge1 : 1 ≤ a := by
    by_contra h0; push Not at h0
    have ha0 : a = 0 := by omega
    subst ha0; simp at hd_eq
    obtain ⟨r, hr⟩ := heven; obtain ⟨s, hs⟩ := hm_odd; omega
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm1 : m = 1 := by obtain ⟨s, hs⟩ := hm_odd; omega
    subst hm1; simp at hd_eq; exact hnpow ⟨a, hd_eq⟩
  by_cases ha1 : a = 1
  · subst ha1
    have hd_2m : d = 2 * m := by simpa using hd_eq
    subst hd_2m
    have hspec := simple_group_eq_alternating hm_ge3 hm_odd
    have hG : IsCodeGroupOf (firstReturns (baseDFA hm_ge3 .simple)) (baseConjGroup hm_ge3 hm_odd .simple) :=
      isCodeGroupOf_map_permCongr
        (isCodeGroupOf_firstReturns (baseDFA hm_ge3 .simple) (baseDFA_accessible hm_ge3 .simple)
          (baseDFA_eventuallyReturns hm_ge3 .simple) (baseDFA_minImage_F hm_ge3 hm_odd .simple))
        (baseFEquiv hm_ge3).symm
    exact ⟨firstReturns (baseDFA hm_ge3 .simple), baseConjGroup hm_ge3 hm_odd .simple,
      (firstReturns_isFiniteMaximalPrefixCode _ (baseDFA_eventuallyReturns hm_ge3 .simple)).1,
      base_simple_indecomposable hm_ge3 hm_odd, hG,
      hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
  · let q := 2 ^ (a - 1)
    have hq_ge2 : 2 ≤ q := by
      have : 1 ≤ a - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) this
    have hq_even : 2 ∣ q := by
      dsimp only [q]
      exact ⟨2 ^ (a - 2), by conv_lhs => rw [show a - 1 = (a - 2) + 1 by omega, pow_succ']⟩
    have hd_eq' : d = 2 * m * q := by
      rw [hd_eq]; dsimp only [q]
      have : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      rw [this]; ring
    subst hd_eq'
    have hspec := expanded_group_eq_alternating hm_ge3 hm_odd hq_ge2
    exact ⟨firstReturns (expandedDFA hm_ge3 hq_ge2), expandedConjGroup hm_ge3 hm_odd hq_ge2,
      (firstReturns_isFiniteMaximalPrefixCode _ (expandedDFA_eventuallyReturns hm_ge3 hq_ge2)).1,
      expanded_indecomposable hm_ge3 hm_odd hq_ge2 hq_even,
      expanded_isCodeGroupOf hm_ge3 hm_odd hq_ge2,
      hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

end FullCyclesInPrefixCodes
