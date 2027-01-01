module

public import FullCyclesInPrefixCodes.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

set_option autoImplicit false

/-!
# Three-cycle generation, general full-cycle bounds, and prime degrees

Formalizes:
- §7.1: A family of 3-cycles whose supports are connected generates `alternatingGroup Ω`.
- §7: For any subgroup `G ≤ Equiv.Perm Ω` without a full cycle,
  `2 * |G| ≤ |Ω|!` (for `|Ω| ≥ 2`) and `G` is not `(|Ω| - 1)`-transitive (for `|Ω| ≥ 2`).
- §7: `alternatingGroup Ω` for even `|Ω| ≥ 2` contains no full cycle.
- §8: Every transitive subgroup of `Equiv.Perm Ω` with `|Ω| = 1` or `|Ω|` prime contains
  a full cycle.
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### Full-cycle characterizations -/

theorem zpow_mod_orderOf_eq {G : Type*} [Group G] (g : G) (k : ℤ)
    (hpos : 0 < orderOf g) :
    g ^ (k % (orderOf g : ℤ)).toNat = g ^ k := by
  have hmod : ((k % (orderOf g : ℤ)).toNat : ℤ) = k % (orderOf g : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hpos.ne'))
  rw [← zpow_natCast, hmod]
  conv_rhs => rw [← Int.mul_ediv_add_emod k (orderOf g : ℤ)]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

/-- For a permutation `g` of a finite type `Ω` with `|Ω| ≥ 2`, powers of `g` act transitively
on `Ω` iff `g` is a single cycle covering all of `Ω`. -/
theorem hasFullCycle_iff_isCycle_of_two_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (h2 : 2 ≤ Fintype.card Ω) (G : Subgroup (Perm Ω)) :
    HasFullCycle G ↔ ∃ g ∈ G, g.IsCycle ∧ g.supportFinset = Finset.univ := by
  constructor
  · rintro ⟨g, hg, htrans⟩
    have hno_fix : ∀ y : Ω, g y ≠ y := by
      intro y hfix
      have hne : ∃ z : Ω, z ≠ y := by
        by_contra h
        push Not at h
        have : Fintype.card Ω ≤ 1 :=
          Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
        omega
      obtain ⟨z, hzy⟩ := hne
      obtain ⟨n, hn⟩ := htrans y z
      have hpow : ∀ m : ℕ, (g ^ m) y = y := fun m => by
        induction m with
        | zero => rfl
        | succ k ih => rw [pow_succ, Perm.mul_apply, hfix, ih]
      exact hzy (hn.symm.trans (hpow n))
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Ω)
    refine ⟨g, hg, ⟨x₀, hno_fix x₀, fun {y} _ => ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ := htrans x₀ y
      exact ⟨(n : ℤ), by simpa using hn⟩
    · ext y
      simp only [mem_supportFinset_iff, Finset.mem_univ, iff_true]
      exact hno_fix y
  · rintro ⟨g, hg, hcyc, hsupp⟩
    refine ⟨g, hg, fun x y => ?_⟩
    have hx : g x ≠ x := mem_supportFinset_iff.mp (hsupp ▸ Finset.mem_univ x)
    have hy : g y ≠ y := mem_supportFinset_iff.mp (hsupp ▸ Finset.mem_univ y)
    obtain ⟨k, hk⟩ := hcyc.sameCycle hx hy
    have hpos : 0 < orderOf g := orderOf_pos g
    refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
    rw [zpow_mod_orderOf_eq g k hpos]
    exact hk

/-- A full cycle on an even number of points `|Ω| ≥ 2` is an odd permutation. -/
theorem sign_eq_neg_one_of_full_cycle_even {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (heven : Even (Fintype.card Ω)) (_h2 : 2 ≤ Fintype.card Ω)
    {g : Perm Ω} (hcyc : g.IsCycle) (hsupp : g.supportFinset = Finset.univ) :
    Perm.sign g = -1 := by
  rw [hcyc.sign, hsupp, Finset.card_univ]
  rcases heven with ⟨k, hk⟩
  rw [hk, show k + k = 2 * k by omega, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow]

/-- The alternating group on an even finite set of size `≥ 2` has no full cycle. -/
theorem not_hasFullCycle_alternating_even {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (heven : Even (Fintype.card Ω)) (h2 : 2 ≤ Fintype.card Ω) :
    ¬ HasFullCycle (alternatingGroup Ω) := by
  rw [hasFullCycle_iff_isCycle_of_two_le h2]
  rintro ⟨g, hg, hcyc, hsupp⟩
  have h1 : Perm.sign g = 1 := mem_alternatingGroup.mp hg
  have h2' : Perm.sign g = -1 := sign_eq_neg_one_of_full_cycle_even heven h2 hcyc hsupp
  rw [h1] at h2'
  exact absurd h2' (by decide)

/-! ### Prime degrees and degree 1 (§8) -/

/-- Every transitive subgroup of `Perm Ω` has a full cycle when `|Ω| = 1` or `|Ω|` is prime. -/
theorem hasFullCycle_of_card_eq_one_or_prime {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hcard : Fintype.card Ω = 1 ∨ (Fintype.card Ω).Prime)
    {G : Subgroup (Perm Ω)} (htrans : IsTransitivePerm G) :
    HasFullCycle G := by
  rcases hcard with h1 | hp
  · exact ⟨1, G.one_mem, fun x y => ⟨0, Fintype.card_le_one_iff.mp h1.le x y⟩⟩
  · classical
    have : Fact (Fintype.card Ω).Prime := ⟨hp⟩
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hp.pos
    have horb : MulAction.orbit G x₀ = Set.univ := by
      ext y
      simp only [MulAction.mem_orbit_iff, Set.mem_univ, iff_true]
      obtain ⟨g, hg, hgx⟩ := htrans x₀ y
      exact ⟨⟨g, hg⟩, hgx⟩
    have hdvd : Fintype.card Ω ∣ Fintype.card G := by
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x₀
      have hcard_orb : Fintype.card (MulAction.orbit G x₀) = Fintype.card Ω := by
        rw [horb]; simp
      rw [hcard_orb] at hmul
      exact ⟨_, hmul.symm⟩
    obtain ⟨⟨g, hg⟩, hord⟩ := exists_prime_orderOf_dvd_card (Fintype.card Ω) hdvd
    have hord_g : orderOf g = Fintype.card Ω := by
      simpa [Subgroup.orderOf_mk] using hord
    have hne1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hord_g; exact hp.ne_one hord_g.symm
    have hmoved : ∃ x : Ω, g x ≠ x := by
      by_contra h
      push Not at h
      exact hne1 (Equiv.ext h)
    obtain ⟨x, hx⟩ := hmoved
    have horb_g : ∀ y : Ω, ∃ n : ℕ, (g ^ n) x = y := by
      let H := Subgroup.zpowers g
      have : Fintype H := Fintype.ofFinite H
      have hcardH : Fintype.card H = Fintype.card Ω := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord_g]
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x
      have hstab_lt : Fintype.card (MulAction.stabilizer H x) < Fintype.card H := by
        have hmem_not : (⟨g, Subgroup.mem_zpowers g⟩ : H) ∉ MulAction.stabilizer H x := by
          simp [MulAction.mem_stabilizer_iff, hx]
        have hss : (Finset.univ.filter (fun a : H => a ∈ MulAction.stabilizer H x)) ⊂ Finset.univ := by
          rw [Finset.ssubset_univ_iff]
          intro heq
          have : (⟨g, Subgroup.mem_zpowers g⟩ : H) ∈
              Finset.univ.filter (fun a : H => a ∈ MulAction.stabilizer H x) := by
            rw [heq]; exact Finset.mem_univ _
          exact hmem_not (Finset.mem_filter.mp this).2
        have hlt := Finset.card_lt_card hss
        simpa [Fintype.card_subtype] using hlt
      have hdvd_orb : Fintype.card (MulAction.orbit H x) ∣ Fintype.card Ω :=
        hcardH ▸ ⟨_, hmul.symm⟩
      have hgt1 : 1 < Fintype.card (MulAction.orbit H x) := by
        by_contra hle
        push Not at hle
        have hpos : 0 < Fintype.card (MulAction.orbit H x) :=
          Fintype.card_pos_iff.mpr ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
        have heq1 : Fintype.card (MulAction.orbit H x) = 1 := by omega
        rw [heq1, one_mul] at hmul
        omega
      have horb_eq : Fintype.card (MulAction.orbit H x) = Fintype.card Ω := by
        rcases hp.eq_one_or_self_of_dvd _ hdvd_orb with h1 | hs
        · omega
        · exact hs
      have huniv : MulAction.orbit H x = Set.univ := by
        have hfin : (MulAction.orbit H x).toFinset.card = (Finset.univ : Finset Ω).card := by
          simpa [Set.toFinset_card] using horb_eq
        have heq := Finset.eq_univ_of_card _ hfin
        ext y
        simpa using (Finset.ext_iff.mp heq y)
      intro y
      have hy : y ∈ MulAction.orbit H x := huniv ▸ Set.mem_univ y
      obtain ⟨⟨h, hh⟩, hhy⟩ := hy
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
      rw [zpow_mod_orderOf_eq g k (orderOf_pos g)]
      exact hhy
    refine ⟨g, hg, fun y z => ?_⟩
    obtain ⟨n₁, hn₁⟩ := horb_g y
    obtain ⟨n₂, hn₂⟩ := horb_g z
    refine ⟨n₂ + (Fintype.card Ω - n₁ % Fintype.card Ω), ?_⟩
    rw [← hn₁, ← Perm.mul_apply, ← pow_add]
    have hmod : n₂ + (Fintype.card Ω - n₁ % Fintype.card Ω) + n₁ =
        n₂ + Fintype.card Ω * (n₁ / Fintype.card Ω + 1) := by
      have hdiv := Nat.div_add_mod n₁ (Fintype.card Ω)
      have hlt : n₁ % Fintype.card Ω < Fintype.card Ω := Nat.mod_lt n₁ hp.pos
      calc n₂ + (Fintype.card Ω - n₁ % Fintype.card Ω) + n₁
          = n₂ + (Fintype.card Ω - n₁ % Fintype.card Ω) +
              (Fintype.card Ω * (n₁ / Fintype.card Ω) + n₁ % Fintype.card Ω) := by rw [hdiv]
        _ = n₂ + Fintype.card Ω * (n₁ / Fintype.card Ω + 1) := by ring_nf; omega
    rw [hmod, pow_add, pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow, mul_one, hn₂]

/-! ### General bounds without a full cycle (§7) -/

/-- `⊤ : Subgroup (Perm Ω)` always has a full cycle when `|Ω| ≥ 2`. -/
theorem hasFullCycle_top_of_two_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (h2 : 2 ≤ Fintype.card Ω) : HasFullCycle (⊤ : Subgroup (Perm Ω)) := by
  rw [hasFullCycle_iff_isCycle_of_two_le h2]
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let c : Perm (Fin (Fintype.card Ω)) := finRotate (Fintype.card Ω)
  have hcyc_c : c.IsCycle := isCycle_finRotate_of_le h2
  have hne_c : ∀ i : Fin (Fintype.card Ω), c i ≠ i := by
    intro i
    have hmod : (c i).val = (i.val + 1) % Fintype.card Ω := by
      have happly : ∀ (n : ℕ) (_ : 2 ≤ n) (j : Fin n),
          (finRotate n j).val = (j.val + 1) % n := by
        intro n hn j
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k =>
            by_cases hlast : j.val < k + 1
            · rw [finRotate_of_lt hlast, Nat.mod_eq_of_lt (by omega)]
            · have hj : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
              rw [hj, finRotate_last]
              simp [Fin.last]
      exact happly (Fintype.card Ω) h2 i
    intro h
    have hval := congrArg Fin.val h
    rw [hmod] at hval
    have hi := i.isLt
    by_cases hlast : i.val + 1 < Fintype.card Ω
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · rw [show i.val + 1 = Fintype.card Ω by omega, Nat.mod_self] at hval; omega
  refine ⟨e.permCongr c, Subgroup.mem_top _, ?_, ?_⟩
  · refine ⟨e ⟨0, by omega⟩, ?_, fun {y} _ => ?_⟩
    · simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      intro h; exact hne_c _ (e.injective h)
    · obtain ⟨k, hk⟩ := hcyc_c.sameCycle (hne_c ⟨0, by omega⟩) (hne_c (e.symm y))
      refine ⟨k, ?_⟩
      have hpow_conj : (e.permCongr c) ^ k = e.permCongr (c ^ k) :=
        (map_zpow e.permCongrHom c k).symm
      rw [hpow_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk, Equiv.apply_symm_apply]
  · ext x
    simp only [mem_supportFinset_iff, Finset.mem_univ, iff_true, Equiv.permCongr_apply]
    intro hfix
    exact hne_c (e.symm x) (e.injective (by simpa using hfix))

/-- Any subgroup of `Perm Ω` (`|Ω| ≥ 2`) without a full cycle has order at most `|Ω|! / 2`. -/
theorem card_le_half_factorial_of_no_full_cycle {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (h2 : 2 ≤ Fintype.card Ω) {G : Subgroup (Perm Ω)} [Fintype G] (hno : ¬ HasFullCycle G) :
    2 * Fintype.card G ≤ (Fintype.card Ω).factorial := by
  have hne : G ≠ ⊤ := fun htop => hno (htop ▸ hasFullCycle_top_of_two_le h2)
  have hindex_ge2 : 2 ≤ G.index := by
    have hpos : 0 < G.index := Subgroup.index_pos
    have hne1 : G.index ≠ 1 := mt Subgroup.index_eq_one.mp hne
    omega
  have hmul : Fintype.card G * G.index = Fintype.card (Perm Ω) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Subgroup.card_mul_index]
  rw [Fintype.card_perm] at hmul
  calc 2 * Fintype.card G ≤ G.index * Fintype.card G := Nat.mul_le_mul_right _ hindex_ge2
    _ = Fintype.card G * G.index := Nat.mul_comm _ _
    _ = (Fintype.card Ω).factorial := hmul

/-- Any subgroup of `Perm Ω` (`|Ω| ≥ 2`) without a full cycle is not `(|Ω| - 1)`-transitive. -/
theorem not_kTransitive_pred_of_no_full_cycle {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (h2 : 2 ≤ Fintype.card Ω) {G : Subgroup (Perm Ω)} (hno : ¬ HasFullCycle G) :
    ¬ IsKTransitivePerm G (Fintype.card Ω - 1) := by
  intro ht
  apply hno
  have htop : G = ⊤ := by
    ext g
    simp only [Subgroup.mem_top, iff_true]
    let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
    let f₁ : Fin (Fintype.card Ω - 1) ↪ Ω :=
      ⟨fun i => e ⟨i.val, by omega⟩, fun i j h => Fin.ext (by
        have := congrArg Fin.val (e.injective h)
        exact this)⟩
    let f₂ : Fin (Fintype.card Ω - 1) ↪ Ω :=
      ⟨fun i => g (f₁ i), fun i j h => f₁.injective (g.injective h)⟩
    obtain ⟨h, hh, hagree⟩ := ht f₁ f₂
    have heq : h = g := by
      ext x
      by_cases hx : (e.symm x).val < Fintype.card Ω - 1
      · have h0 := hagree ⟨(e.symm x).val, hx⟩
        change h (e (e.symm x)) = g (e (e.symm x)) at h0
        simpa using h0
      · by_contra hne
        let y := h⁻¹ (g x)
        have hyx : y ≠ x := fun hy => hne (by simpa [y] using (congrArg h hy).symm)
        have hylt : (e.symm y).val < Fintype.card Ω - 1 := by
          have hval_ne : (e.symm y).val ≠ (e.symm x).val :=
            fun h' => hyx (e.symm.injective (Fin.ext h'))
          have h1 := (e.symm x).isLt
          have h2' := (e.symm y).isLt
          omega
        have hagree_y : h y = g y := by
          have h0 := hagree ⟨(e.symm y).val, hylt⟩
          change h (e (e.symm y)) = g (e (e.symm y)) at h0
          simpa using h0
        have : g y = g x := by simpa [y] using hagree_y.symm
        exact hyx (g.injective this)
    exact heq ▸ hh
  exact htop ▸ hasFullCycle_top_of_two_le h2

/-! ### Three-cycle generation lemma (§7.1) -/

/-- A 3-cycle `c3 x y z` sending `x ↦ y ↦ z ↦ x` (for distinct `x, y, z`). -/
def c3 {Ω : Type*} [DecidableEq Ω] (x y z : Ω) : Perm Ω :=
  Equiv.swap x y * Equiv.swap y z

theorem c3_apply_first {Ω : Type*} [DecidableEq Ω] {x y z : Ω}
    (hxy : x ≠ y) (hxz : x ≠ z) (_hyz : y ≠ z) : c3 x y z x = y := by
  simp [c3, Equiv.swap_apply_of_ne_of_ne hxy hxz]

theorem c3_apply_second {Ω : Type*} [DecidableEq Ω] {x y z : Ω}
    (_hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : c3 x y z y = z := by
  simp [c3, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]

theorem c3_apply_third {Ω : Type*} [DecidableEq Ω] {x y z : Ω}
    (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z) : c3 x y z z = x := by
  simp [c3]

theorem c3_apply_of_ne {Ω : Type*} [DecidableEq Ω] {x y z w : Ω}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) : c3 x y z w = w := by
  simp [c3, Equiv.swap_apply_of_ne_of_ne hwy hwz, Equiv.swap_apply_of_ne_of_ne hwx hwy]

theorem c3_rot {Ω : Type*} [DecidableEq Ω] {x y z : Ω}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : c3 x y z = c3 y z x := by
  ext p
  by_cases hpx : p = x
  · subst hpx; rw [c3_apply_first hxy hxz hyz, c3_apply_third hyz hxy.symm hxz.symm]
  by_cases hpy : p = y
  · subst hpy; rw [c3_apply_second hxy hxz hyz, c3_apply_first hyz hxy.symm hxz.symm]
  by_cases hpz : p = z
  · subst hpz; rw [c3_apply_third hxy hxz hyz, c3_apply_second hyz hxy.symm hxz.symm]
  · rw [c3_apply_of_ne hpx hpy hpz, c3_apply_of_ne hpy hpz hpx]

theorem c3_inv {Ω : Type*} [DecidableEq Ω] {x y z : Ω}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : (c3 x y z)⁻¹ = c3 x z y := by
  apply inv_eq_of_mul_eq_one_right
  ext p
  by_cases hpx : p = x
  · subst hpx
    simp only [Perm.mul_apply, Perm.one_apply, c3_apply_first hxz hxy hyz.symm,
      c3_apply_third hxy hxz hyz]
  by_cases hpy : p = y
  · subst hpy
    simp only [Perm.mul_apply, Perm.one_apply, c3_apply_third hxz hxy hyz.symm,
      c3_apply_first hxy hxz hyz]
  by_cases hpz : p = z
  · subst hpz
    simp only [Perm.mul_apply, Perm.one_apply, c3_apply_second hxz hxy hyz.symm,
      c3_apply_second hxy hxz hyz]
  · simp only [Perm.mul_apply, Perm.one_apply, c3_apply_of_ne hpx hpz hpy,
      c3_apply_of_ne hpx hpy hpz]

theorem c3_conj {Ω : Type*} [DecidableEq Ω] (g : Perm Ω) {x y z : Ω}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    g * c3 x y z * g⁻¹ = c3 (g x) (g y) (g z) := by
  have h1 : g x ≠ g y := fun h => hxy (g.injective h)
  have h2 : g x ≠ g z := fun h => hxz (g.injective h)
  have h3 : g y ≠ g z := fun h => hyz (g.injective h)
  ext w
  by_cases hw1 : w = g x
  · subst hw1
    simp [c3_apply_first hxy hxz hyz, c3_apply_first h1 h2 h3]
  by_cases hw2 : w = g y
  · subst hw2
    simp [c3_apply_second hxy hxz hyz, c3_apply_second h1 h2 h3]
  by_cases hw3 : w = g z
  · subst hw3
    simp [c3_apply_third hxy hxz hyz, c3_apply_third h1 h2 h3]
  · have hnx : g⁻¹ w ≠ x := fun h => hw1 (by simpa using congrArg g h)
    have hny : g⁻¹ w ≠ y := fun h => hw2 (by simpa using congrArg g h)
    have hnz : g⁻¹ w ≠ z := fun h => hw3 (by simpa using congrArg g h)
    change g (c3 x y z (g⁻¹ w)) = c3 (g x) (g y) (g z) w
    rw [c3_apply_of_ne hnx hny hnz, c3_apply_of_ne hw1 hw2 hw3]
    exact g.apply_symm_apply w

/-- Any subgroup `G ≤ Perm Ω` containing all 3-cycles `c3 a b c` (for distinct `a, b, c`)
contains `alternatingGroup Ω`. -/
theorem alternating_le_of_all_c3 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)}
    (hc3 : ∀ a b c : Ω, a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ G) :
    alternatingGroup Ω ≤ G := by
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating]
  apply (Subgroup.closure_le G).mpr
  intro g hg
  have hcard : g.supportFinset.card = 3 := hg.card_supportFinset
  have hne_s : g.supportFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx_mem⟩ := hne_s
  have hx : g x ≠ x := mem_supportFinset_iff.mp hx_mem
  let y := g x
  let z := g y
  have hxy : x ≠ y := hx.symm
  have hyz : y ≠ z := fun h => hxy (g.injective h)
  have hord : orderOf g = 3 := hg.orderOf
  have hxz : x ≠ z := by
    intro h
    have hg2 : g (g x) = x := h.symm
    have hsub : g.supportFinset ⊆ {x, y} := by
      intro w hw
      obtain ⟨k, hk⟩ := hg.isCycle.sameCycle hx (mem_supportFinset_iff.mp hw)
      have h2fix : (g ^ (2 : ℕ)) x = x := by rw [pow_succ, pow_one, Perm.mul_apply, hg2]
      have h2z : ∀ r : ℤ, ((g ^ (2 : ℕ)) ^ r) x = x := by
        intro r
        induction r using Int.induction_on with
        | zero => rfl
        | succ m ih => rw [zpow_add_one, Perm.mul_apply, h2fix, ih]
        | pred m ih =>
          rw [zpow_sub_one, Perm.mul_apply]
          have : (g ^ (2 : ℕ))⁻¹ x = x := (g ^ (2 : ℕ)).injective (by simpa using h2fix.symm)
          rw [this, ih]
      rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hgx : (g ^ (r + r)) x = x := by
          rw [show r + r = (2 : ℕ) * r by ring, zpow_mul, zpow_natCast]; exact h2z r
        rw [← hk, hgx]; simp
      · have hgy : (g ^ (2 * r + 1)) x = y := by
          rw [add_comm, zpow_one_add, Perm.mul_apply, show (2 : ℤ) * r = (2 : ℕ) * r by rfl,
            zpow_mul, zpow_natCast, h2z r]
        rw [← hk, hgy]; simp
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_two (a := x) (b := y)
    omega
  have hsupp_eq : g.supportFinset = {x, y, z} := by
    have hsub : {x, y, z} ⊆ g.supportFinset := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [mem_supportFinset_iff]
      rcases hu with rfl | rfl | rfl
      · exact hxy.symm
      · exact hyz.symm
      · intro hfix; exact hyz (g.injective hfix.symm)
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard, show ({x, y, z} : Finset Ω).card = 3 by simp [hxy, hxz, hyz]])).symm
  have heq : g = c3 x y z := by
    ext w
    by_cases hwx : w = x
    · subst hwx; exact (c3_apply_first hxy hxz hyz).symm
    by_cases hwy : w = y
    · subst hwy; exact (c3_apply_second hxy hxz hyz).symm
    by_cases hwz : w = z
    · subst hwz
      have hgz_mem : g z ∈ g.supportFinset := by
        rw [mem_supportFinset_iff]
        intro hfix
        have : z ∈ g.supportFinset := by rw [hsupp_eq]; simp
        exact mem_supportFinset_iff.mp this (g.injective hfix)
      rw [hsupp_eq] at hgz_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgz_mem
      rcases hgz_mem with h1 | h2 | h3
      · rw [h1, c3_apply_third hxy hxz hyz]
      · exact absurd (g.injective h2) hxz.symm
      · exact absurd (g.injective h3) hyz.symm
    · have hw_not : w ∉ g.supportFinset := by rw [hsupp_eq]; simp [hwx, hwy, hwz]
      have hfix : g w = w := not_not.mp (mt mem_supportFinset_iff.mpr hw_not)
      rw [hfix, c3_apply_of_ne hwx hwy hwz]
  exact heq ▸ hc3 x y z hxy hxz hyz

/-- If `G` contains all 3-cycles on `S` (`|S| ≥ 3`) and `c3 x y z ∈ G` with `x, y ∈ S`
distinct and `z ∉ S`, then `G` contains all 3-cycles on `insert z S`. -/
private theorem adjoin_one_c3 {Ω : Type*} [DecidableEq Ω] {G : Subgroup (Perm Ω)} {S : Finset Ω}
    (hS : ∀ a b c : Ω, a ∈ S → b ∈ S → c ∈ S → a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ G)
    {x y z : Ω} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hz : z ∉ S)
    (hxyz : c3 x y z ∈ G) :
    ∀ a b c : Ω, a ∈ insert z S → b ∈ insert z S → c ∈ insert z S →
      a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ G := by
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  have hstep : ∀ a b : Ω, a ∈ S → b ∈ S → a ≠ b → c3 a b z ∈ G →
      ∀ c ∈ S, c ≠ a → c ≠ b → c3 a c z ∈ G ∧ c3 c b z ∈ G := by
    intro a b ha hb hab habz c hc hca hcb
    have haz : a ≠ z := fun h => hz (h ▸ ha)
    have hbz : b ≠ z := fun h => hz (h ▸ hb)
    have hcz : c ≠ z := fun h => hz (h ▸ hc)
    have hcab : c3 c a b ∈ G := hS c a b hc ha hb hca hcb hab
    have hconj := G.mul_mem (G.mul_mem hcab habz) (G.inv_mem hcab)
    rw [c3_conj (c3 c a b) hab haz hbz,
      c3_apply_second hca hcb hab, c3_apply_third hca hcb hab,
      c3_apply_of_ne hcz.symm haz.symm hbz.symm] at hconj
    have hcbz : c3 c b z ∈ G := by
      have := G.inv_mem hconj
      rw [c3_inv hcb.symm hbz hcz, c3_rot hbz hcb.symm hcz.symm, c3_rot hcz.symm hbz.symm hcb] at this
      exact this
    have hconj2 := G.mul_mem (G.mul_mem hcab hcbz) (G.inv_mem hcab)
    rw [c3_conj (c3 c a b) hcb hcz hbz,
      c3_apply_first hca hcb hab, c3_apply_third hca hcb hab,
      c3_apply_of_ne hcz.symm haz.symm hbz.symm] at hconj2
    exact ⟨hconj2, hcbz⟩
  have hpairs : ∀ u v : Ω, u ∈ S → v ∈ S → u ≠ v → c3 u v z ∈ G := by
    intro u v hu hv huv
    have hyxz : c3 y x z ∈ G := by
      have h1 := G.inv_mem hxyz
      rw [c3_inv hxy hxz hyz, c3_rot hxz hxy hyz.symm, c3_rot hyz.symm hxz.symm hxy.symm] at h1
      exact h1
    by_cases hux : u = x
    · subst hux
      by_cases hvy : v = y
      · subst hvy; exact hxyz
      · exact (hstep u y hx hy hxy hxyz v hv (Ne.symm huv) hvy).1
    · by_cases huy : u = y
      · subst huy
        by_cases hvx : v = x
        · subst hvx; exact hyxz
        · exact (hstep u x hy hx hxy.symm hyxz v hv (Ne.symm huv) hvx).1
      · have huxz : c3 u y z ∈ G := (hstep x y hx hy hxy hxyz u hu hux huy).2
        by_cases hvy : v = y
        · subst hvy; exact huxz
        · exact (hstep u y hu hy huy huxz v hv (Ne.symm huv) hvy).1
  intro a b c ha hb hc hab hac hbc
  simp only [Finset.mem_insert] at ha hb hc
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with rfl | hc
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hac
  · rw [c3_rot hab hac hbc]; exact hpairs b c hb hc hbc
  · exact absurd rfl hbc
  · rw [c3_rot hab hac hbc, c3_rot hbc hab.symm hac.symm]
    exact hpairs c a hc ha hac.symm
  · exact hpairs a b ha hb hab
  · exact hS a b c ha hb hc hab hac hbc

/-- **§7.1 Three-cycle connectivity lemma**: If a subgroup `G` contains a family of 3-cycles
whose triples connect all points of `Ω`, then `alternatingGroup Ω ≤ G`. -/
theorem alternating_le_of_connected_c3 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)}
    (T : Set (Finset Ω))
    (h3 : ∀ t ∈ T, t.card = 3)
    (hgen : ∀ t ∈ T, ∀ a b c : Ω, t = {a, b, c} → c3 a b c ∈ G)
    (hconn : ∀ x y : Ω, Relation.ReflTransGen
      (fun u v => ∃ t ∈ T, u ∈ t ∧ v ∈ t) x y) :
    alternatingGroup Ω ≤ G := by
  by_cases hcard3 : Fintype.card Ω < 3
  · intro g hg
    have heq1 : g = 1 := by
      have hsign : Perm.sign g = 1 := mem_alternatingGroup.mp hg
      by_cases h1 : Fintype.card Ω ≤ 1
      · ext x; exact Fintype.card_le_one_iff.mp h1 (g x) x
      · have h2 : Fintype.card Ω = 2 := by omega
        let e : Fin 2 ≃ Ω := (Fintype.equivFinOfCardEq h2).symm
        let g' : Perm (Fin 2) := e.symm.permCongr g
        have hsign' : Perm.sign g' = 1 := by simpa [g'] using hsign
        have hg' : g' = 1 := by
          by_cases h0 : g' 0 = 0
          · ext i; fin_cases i
            · simp [h0]
            · have hne : g' 1 ≠ 0 := fun h =>
                (by decide : (1 : Fin 2) ≠ 0) (g'.injective (h.trans h0.symm))
              have hlt := (g' 1).isLt
              have hne0 : (g' 1).val ≠ 0 := fun h => hne (Fin.ext h)
              change (g' 1).val = 1
              omega
          · have h01 : g' 0 = 1 := by
              generalize g' 0 = x at h0 ⊢; fin_cases x <;> simp_all
            have h10 : g' 1 = 0 := by
              have hne : g' 1 ≠ 1 := fun h =>
                (by decide : (1 : Fin 2) ≠ 0) (g'.injective (h.trans h01.symm))
              generalize g' 1 = x at hne ⊢; fin_cases x <;> simp_all
            have hsw : g' = Equiv.swap 0 1 := by ext i; fin_cases i <;> simp [h01, h10]
            rw [hsw, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hsign'
            exact absurd hsign' (by decide)
        ext x
        have := congrArg (fun p : Perm (Fin 2) => e (p (e.symm x))) hg'
        simpa [g'] using this
    exact heq1 ▸ G.one_mem
  · push Not at hcard3
    have hT_ne : T.Nonempty := by
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Ω)
      have hrt := hconn x y
      induction hrt with
      | refl => exact absurd rfl hxy
      | tail _ hstep _ => obtain ⟨t, ht, _, _⟩ := hstep; exact ⟨t, ht⟩
    obtain ⟨t₀, ht₀⟩ := hT_ne
    obtain ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, ht₀_eq⟩ := Finset.card_eq_three.mp (h3 t₀ ht₀)
    have hbase_all : ∀ a b c : Ω, a ∈ ({a₀, b₀, c₀} : Finset Ω) →
        b ∈ ({a₀, b₀, c₀} : Finset Ω) → c ∈ ({a₀, b₀, c₀} : Finset Ω) →
        a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ G := by
      have habc : c3 a₀ b₀ c₀ ∈ G := hgen t₀ ht₀ a₀ b₀ c₀ ht₀_eq
      have hacb : c3 a₀ c₀ b₀ ∈ G := (c3_inv hab₀ hac₀ hbc₀) ▸ G.inv_mem habc
      intro u v w hu hv hw huv huw hvw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals try exact absurd rfl huw
      all_goals try exact absurd rfl hvw
      all_goals
        first
        | exact habc
        | exact hacb
        | (have h1 := habc; rw [c3_rot hab₀ hac₀ hbc₀] at h1; exact h1)
        | (have h1 := habc; rw [c3_rot hab₀ hac₀ hbc₀, c3_rot hbc₀ hab₀.symm hac₀.symm] at h1; exact h1)
        | (have h1 := hacb; rw [c3_rot hac₀ hab₀ hbc₀.symm] at h1; exact h1)
        | (have h1 := hacb; rw [c3_rot hac₀ hab₀ hbc₀.symm, c3_rot hbc₀.symm hac₀.symm hab₀.symm] at h1; exact h1)
    have hgrow : ∀ (n : ℕ) (S : Finset Ω),
        Fintype.card Ω - S.card ≤ n →
        3 ≤ S.card →
        (∀ a b c : Ω, a ∈ S → b ∈ S → c ∈ S → a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ G) →
        ∀ a b c : Ω, a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ G := by
      intro n
      induction n with
      | zero =>
        intro S hsub _ hS
        have heq : S = Finset.univ :=
          Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
        intro a b c hab hac hbc
        exact hS a b c (heq ▸ Finset.mem_univ a) (heq ▸ Finset.mem_univ b)
          (heq ▸ Finset.mem_univ c) hab hac hbc
      | succ n ih =>
        intro S hsub hS3 hS
        by_cases huniv : S = Finset.univ
        · intro a b c hab hac hbc
          exact hS a b c (huniv ▸ Finset.mem_univ a) (huniv ▸ Finset.mem_univ b)
            (huniv ▸ Finset.mem_univ c) hab hac hbc
        · have hcross : ∃ t ∈ T, (∃ u ∈ S, u ∈ t) ∧ (∃ v ∉ S, v ∈ t) := by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have hSc_ne : ∃ y : Ω, y ∉ S := by
              by_contra h; push Not at h
              exact huniv (Finset.eq_univ_iff_forall.mpr h)
            obtain ⟨y, hy⟩ := hSc_ne
            have hrt := hconn x y
            have : ∀ w : Ω, Relation.ReflTransGen (fun u v => ∃ t ∈ T, u ∈ t ∧ v ∈ t) x w →
                w ∉ S → ∃ t ∈ T, (∃ u ∈ S, u ∈ t) ∧ (∃ v ∉ S, v ∈ t) := by
              intro w hxw
              induction hxw with
              | refl => intro h; exact absurd hx h
              | @tail u v _ hstep ih' =>
                intro hw
                by_cases hu : u ∈ S
                · obtain ⟨t, ht, hut, hvt⟩ := hstep
                  exact ⟨t, ht, ⟨u, hu, hut⟩, ⟨v, hw, hvt⟩⟩
                · exact ih' hu
            exact this y hrt hy
          obtain ⟨t, ht, ⟨u, huS, hut⟩, ⟨v, hvS, hvt⟩⟩ := hcross
          obtain ⟨p, q, r, hpq, hpr, hqr, ht_eq⟩ := Finset.card_eq_three.mp (h3 t ht)
          rw [ht_eq] at hut hvt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hut hvt
          have hpair_or_one :
              (∃ x y z : Ω, x ∈ S ∧ y ∈ S ∧ z ∉ S ∧ x ≠ y ∧ c3 x y z ∈ G) ∨
              (∃ x y z : Ω, x ∈ S ∧ y ∉ S ∧ z ∉ S ∧ y ≠ z ∧ c3 x y z ∈ G) := by
            have hpqr : c3 p q r ∈ G := hgen t ht p q r ht_eq
            have hprq : c3 p r q ∈ G := (c3_inv hpq hpr hqr) ▸ G.inv_mem hpqr
            by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> by_cases hr : r ∈ S
            · exfalso; rcases hvt with rfl | rfl | rfl <;> first | exact hvS hp | exact hvS hq | exact hvS hr
            · left; exact ⟨p, q, r, hp, hq, hr, hpq, hpqr⟩
            · left; exact ⟨p, r, q, hp, hr, hq, hpr, hprq⟩
            · right; exact ⟨p, q, r, hp, hq, hr, hqr, hpqr⟩
            · left; exact ⟨q, r, p, hq, hr, hp, hqr, by rwa [← c3_rot hpq hpr hqr]⟩
            · right; exact ⟨q, r, p, hq, hr, hp, hpr.symm, by rwa [← c3_rot hpq hpr hqr]⟩
            · right; exact ⟨r, p, q, hr, hp, hq, hpq, by
                rw [c3_rot hpr.symm hqr.symm hpq]; exact hpqr⟩
            · exfalso; rcases hut with rfl | rfl | rfl <;> first | exact hp huS | exact hq huS | exact hr huS
          rcases hpair_or_one with ⟨x, y, z, hx, hy, hz, hxy, hxyz⟩ | ⟨x, y, z, hx, hy, hz, hyz, hxyz⟩
          · have hS' := adjoin_one_c3 hS hx hy hxy hz hxyz
            have hcard' : (insert z S).card = S.card + 1 := Finset.card_insert_of_notMem hz
            exact ih (insert z S) (by omega) (by omega) hS'
          · have hdiff : 2 ≤ (S.erase x).card := by
              rw [Finset.card_erase_of_mem hx]; omega
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase x).card)
            have haS : a ∈ S := Finset.mem_of_mem_erase ha
            have hbS : b ∈ S := Finset.mem_of_mem_erase hb
            have hax : a ≠ x := Finset.ne_of_mem_erase ha
            have hbx : b ≠ x := Finset.ne_of_mem_erase hb
            have hxy : x ≠ y := fun h => hy (h ▸ hx)
            have hxz : x ≠ z := fun h => hz (h ▸ hx)
            have hay : a ≠ y := fun h => hy (h ▸ haS)
            have haz : a ≠ z := fun h => hz (h ▸ haS)
            have hby : b ≠ y := fun h => hy (h ▸ hbS)
            have hbz : b ≠ z := fun h => hz (h ▸ hbS)
            have habx : c3 a b x ∈ G := hS a b x haS hbS hx hab hax hbx
            have haby : c3 a b y ∈ G := by
              have hconj := G.mul_mem (G.mul_mem hxyz habx) (G.inv_mem hxyz)
              rw [c3_conj (c3 x y z) hab hax hbx,
                c3_apply_of_ne hax hay haz,
                c3_apply_of_ne hbx hby hbz,
                c3_apply_first hxy hxz hyz] at hconj
              exact hconj
            have hSy := adjoin_one_c3 hS haS hbS hab hy haby
            have hcardy : (insert y S).card = S.card + 1 := Finset.card_insert_of_notMem hy
            have hz' : z ∉ insert y S := by simp [hyz.symm, hz]
            have hSyz := adjoin_one_c3 hSy (Finset.mem_insert_of_mem hx)
              (Finset.mem_insert_self y S) hxy hz' hxyz
            have hcardyz : (insert z (insert y S)).card = S.card + 2 := by
              rw [Finset.card_insert_of_notMem hz', hcardy]
            exact ih (insert z (insert y S)) (by omega) (by omega) hSyz
    exact alternating_le_of_all_c3 (hgrow (Fintype.card Ω) {a₀, b₀, c₀} (Nat.sub_le _ _)
      (by simp [hab₀, hac₀, hbc₀]) hbase_all)

end FullCyclesInPrefixCodes
