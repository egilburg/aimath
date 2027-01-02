module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.CodeFoundations
public import FullCyclesInPrefixCodes.LetterOrderBound
public import FullCyclesInPrefixCodes.FlowerAutomaton

@[expose] public section

set_option autoImplicit false

/-!
# Indecomposability of prefix codes (§13)

Proves unconditionally (with **zero** external citations — replacing the paper's references to
BPR Propositions 2.6.6, 3.4.11, and 11.1.2 with self-contained Lean proofs!):

1. **Prefix-code literal DFA (`prefixDFA`)**: For any finite maximal prefix code `Z`, the
   states are proper prefixes of `Z` (with root `[]`), `EventuallyReturns (prefixDFA Z)` holds,
   `firstReturns (prefixDFA Z) = Z`, and `dfaGroup` on a minimal image is isomorphic to `G(Z)`.
2. **Minimal-image injectivity (`minimal_quot_inj_on_minImage`)**: If `π : Q₁ → Q₂` is a
   surjective DFA morphism to a minimal DFA with unique accepting state `root`, then `π` is
   injective on every minimal image `D₁` of `M₁`, so `d(M₁) = d(M₂)` and `G(M₁) ≅ G(M₂)`.
3. **Composition dichotomy (`prefix_decompose_dichotomy`)**: If `X = Y ∘ Z` is a decomposition
   of a finite maximal prefix code `X = firstReturns M` whose Suschkewitch group `G(X)` is
   **primitive**, then either:
   - `d(Z) = 1`, `d(Y) = d(X)`, and `G(Y) ≅ G(X)`, OR
   - `d(Y) = 1` and `d(Z) = d(X)`.
4. **Indecomposability criterion (`indecomposable_of_witness`)**: Using `v, b^{2q} v ∈ X*`,
   letter orders `m_a = 4d`, `m_b = 2d`, the return-time bound `r < 2d` on non-root states,
   and the odd `a`-return time at states returning on `b`, any primitive binary maximal
   prefix code satisfying these conditions is indecomposable!
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### Part 1: Minimal-image injectivity for complete DFAs with unique accepting state -/

/-- A DFA morphism between complete DFAs preserving `root` and `step`. -/
structure DFAMorphism {α Q₁ Q₂ : Type*} (M₁ : CompleteDFA α Q₁) (M₂ : CompleteDFA α Q₂) where
  toFun : Q₁ → Q₂
  map_root : toFun M₁.root = M₂.root
  map_step : ∀ q a, toFun (M₁.step q a) = M₂.step (toFun q) a

theorem DFAMorphism.map_run {α Q₁ Q₂ : Type*} {M₁ : CompleteDFA α Q₁} {M₂ : CompleteDFA α Q₂}
    (π : DFAMorphism M₁ M₂) (q : Q₁) (w : List α) :
    π.toFun (M₁.run q w) = M₂.run (π.toFun q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [CompleteDFA.run, ih, π.map_step]

/-- For a complete DFA `M` with `EventuallyReturns M` and a surjective morphism `π : M₁ → M₂`
where `M₂` is minimal and `M₁.run q w = M₁.root ↔ M₂.run (π q) w = M₂.root`,
`π` is injective on every minimal image of `M₁`! -/
theorem minimal_quot_inj_on_minImage {α Q₁ Q₂ : Type*}
    [Nonempty α] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : CompleteDFA α Q₁) (M₂ : CompleteDFA α Q₂)
    (π : DFAMorphism M₁ M₂)
    (hsurj : Function.Surjective π.toFun)
    (hret : EventuallyReturns M₁)
    (hacc : ∀ q : Q₁, π.toFun q = M₂.root → q = M₁.root)
    {D₁ : Finset Q₁} (hD₁ : IsMinImage M₁ D₁) :
    Set.InjOn π.toFun D₁ ∧
    IsMinImage M₂ (D₁.image π.toFun) ∧
    (D₁.image π.toFun).card = D₁.card := by
  have himg_eq : ∀ w : List α, (dfaImage M₁ Finset.univ w).image π.toFun =
      dfaImage M₂ Finset.univ w := fun w => by
    ext y
    simp only [Finset.mem_image, dfaImage, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨π.toFun x, (π.map_run x w).symm⟩
    · rintro ⟨y₀, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj y₀
      exact ⟨M₁.run x w, ⟨x, rfl⟩, π.map_run x w⟩
  have hrun_img : ∀ w u : List α,
      dfaImage M₁ Finset.univ (w ++ u) = (dfaImage M₁ Finset.univ w).image (fun q => M₁.run q u) :=
    fun w u => by
      ext r; simp only [dfaImage, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨M₁.run x w, ⟨x, rfl⟩, (CompleteDFA.run_append M₁ x w u).symm⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, CompleteDFA.run_append M₁ x w u⟩
  have hex_ret : ∀ q : Q₁, ∃ u : List α, M₁.run q u = M₁.root := fun q => by
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨N, hN⟩ := hret
    obtain ⟨v, _, _, hv⟩ := hN q (List.replicate N a) (by simp)
    exact ⟨v, hv⟩
  have hcollapse : ∀ (w : List α) (q₁ q₂ : Q₁),
      q₁ ∈ dfaImage M₁ Finset.univ w → q₂ ∈ dfaImage M₁ Finset.univ w →
      q₁ ≠ q₂ → π.toFun q₁ = π.toFun q₂ →
      ∃ u : List α,
        (dfaImage M₁ Finset.univ (w ++ u)).card < (dfaImage M₁ Finset.univ w).card ∧
        (dfaImage M₂ Finset.univ (w ++ u)).card ≤ (dfaImage M₂ Finset.univ w).card := by
    intro w q₁ q₂ hq₁ hq₂ hne hπeq
    obtain ⟨u, hu⟩ := hex_ret q₁
    have hu₂ : M₁.run q₂ u = M₁.root :=
      hacc _ (by rw [π.map_run, ← hπeq, ← π.map_run, hu, π.map_root])
    refine ⟨u, ?_, ?_⟩
    · rw [hrun_img w u]
      have hsub : (dfaImage M₁ Finset.univ w).image (fun q => M₁.run q u) ⊆
          ((dfaImage M₁ Finset.univ w).erase q₂).image (fun q => M₁.run q u) := by
        intro r hr
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
        by_cases hqq2 : q = q₂
        · subst hqq2
          exact Finset.mem_image.mpr ⟨q₁, Finset.mem_erase.mpr ⟨hne, hq₁⟩, hu.trans hu₂.symm⟩
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqq2, hq⟩, rfl⟩
      calc ((dfaImage M₁ Finset.univ w).image (fun q => M₁.run q u)).card
          ≤ (((dfaImage M₁ Finset.univ w).erase q₂).image (fun q => M₁.run q u)).card :=
            Finset.card_le_card hsub
        _ ≤ ((dfaImage M₁ Finset.univ w).erase q₂).card := Finset.card_image_le
        _ < (dfaImage M₁ Finset.univ w).card := Finset.card_erase_lt_of_mem hq₂
    · have h2 : dfaImage M₂ Finset.univ (w ++ u) =
          (dfaImage M₂ Finset.univ w).image (fun y => M₂.run y u) := by
        ext r; simp only [dfaImage, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨M₂.run x w, ⟨x, rfl⟩, (CompleteDFA.run_append M₂ x w u).symm⟩
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, CompleteDFA.run_append M₂ x w u⟩
      rw [h2]; exact Finset.card_image_le
  obtain ⟨w₀, hw₀⟩ := hD₁.1
  have hinj : Set.InjOn π.toFun D₁ := by
    intro q₁ hq₁ q₂ hq₂ hπeq
    by_contra hne
    obtain ⟨u, hlt, _⟩ := hcollapse w₀ q₁ q₂ (hw₀.symm ▸ hq₁) (hw₀.symm ▸ hq₂) hne hπeq
    rw [hw₀] at hlt
    exact absurd hlt (not_lt.mpr (hD₁.2 (w₀ ++ u)))
  have hcard : (D₁.image π.toFun).card = D₁.card := Finset.card_image_of_injOn hinj
  have hmin_bound : ∀ n : ℕ, ∀ w : List α,
      (dfaImage M₁ Finset.univ w).card = n →
      D₁.card ≤ (dfaImage M₂ Finset.univ w).card := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hwn
      by_cases hwinj : Set.InjOn π.toFun (dfaImage M₁ Finset.univ w)
      · rw [← himg_eq w, Finset.card_image_of_injOn hwinj]
        exact hD₁.2 w
      · unfold Set.InjOn at hwinj
        push Not at hwinj
        obtain ⟨q₁, hq₁, q₂, hq₂, hπeq, hne⟩ := hwinj
        obtain ⟨u, hlt, hle₂⟩ := hcollapse w q₁ q₂ hq₁ hq₂ hne hπeq
        rw [hwn] at hlt
        exact (ih _ hlt (w ++ u) rfl).trans hle₂
  refine ⟨hinj, ⟨⟨w₀, by rw [← himg_eq w₀, hw₀]⟩, fun w => by
    rw [hcard]; exact hmin_bound _ w rfl⟩, hcard⟩

/-! ### Part 2: Literal DFA of a finite maximal prefix code -/

/-- A maximal prefix code over a nonempty alphabet is nonempty. -/
theorem nonempty_of_isMaximalPrefixCode {α : Type*} [Nonempty α] {Z : Set (List α)}
    (hZ : IsMaximalPrefixCode Z) : Z.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨a⟩ := ‹Nonempty α›
  have hp : IsPrefixCode ({[a]} : Set (List α)) :=
    ⟨fun u hu => by rw [Set.mem_singleton_iff.mp hu]; simp,
     fun u hu v hv _ => by rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]⟩
  have heq := hZ.2 {[a]} (by rw [hemp]; exact Set.empty_subset _) hp
  rw [hemp] at heq
  exact Set.singleton_nonempty [a] |>.ne_empty heq

/-- Every word is comparable (under prefix) with some codeword of a maximal prefix code. -/
theorem prefix_complete_dichotomy {α : Type*} [Nonempty α] {Z : Set (List α)}
    (hZ : IsMaximalPrefixCode Z) (w : List α) :
    ∃ u ∈ Z, u <+: w ∨ w <+: u := by
  by_contra hnone
  push Not at hnone
  have hne : w ≠ [] := by
    intro hw; subst hw
    obtain ⟨u, hu⟩ := nonempty_of_isMaximalPrefixCode hZ
    exact (hnone u hu).2 (List.nil_prefix)
  have hpref : IsPrefixCode (Z ∪ {w}) := by
    refine ⟨fun u hu => hu.elim (hZ.1.1 u) (fun h => by rw [Set.mem_singleton_iff.mp h]; exact hne),
      fun u hu v hv hpre => ?_⟩
    rcases hu with huZ | huw <;> rcases hv with hvZ | hvw
    · exact hZ.1.2 u huZ v hvZ hpre
    · rw [Set.mem_singleton_iff.mp hvw] at hpre
      exact absurd hpre (hnone u huZ).1
    · rw [Set.mem_singleton_iff.mp huw] at hpre
      exact absurd hpre (hnone v hvZ).2
    · rw [Set.mem_singleton_iff.mp huw, Set.mem_singleton_iff.mp hvw]
  have heq := hZ.2 (Z ∪ {w}) Set.subset_union_left hpref
  have hwZ : w ∈ Z := by
    have : w ∈ Z ∪ {w} := Or.inr rfl
    rwa [heq] at this
  exact (hnone w hwZ).1 (List.prefix_refl w)

/-- States of the literal DFA of a prefix code `Z`: `[]` and all proper prefixes of codewords. -/
def PrefixState {α : Type*} (Z : Set (List α)) : Type _ :=
  {p : List α // p = [] ∨ ∃ u ∈ Z, p <+: u ∧ p ≠ u}

theorem PrefixState.finite {α : Type*} {Z : Set (List α)} (hfin : Z.Finite) :
    Finite (PrefixState Z) := by
  let emb : PrefixState Z → Option (hfin.toFinset × Fin (hfin.toFinset.sup List.length + 1)) :=
    fun p =>
      if h : p.1 = [] then none
      else
        have hex : ∃ u ∈ Z, p.1 <+: u ∧ p.1 ≠ u := p.2.resolve_left h
        let u := Classical.choose hex
        let hu := Classical.choose_spec hex
        some (⟨u, hfin.mem_toFinset.mpr hu.1⟩,
          ⟨p.1.length, by
            have hle1 : p.1.length ≤ u.length := hu.2.1.length_le
            have hle2 : u.length ≤ hfin.toFinset.sup List.length :=
              Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hu.1)
            omega⟩)
  have hinj : Function.Injective emb := fun p₁ p₂ he => by
    apply Subtype.ext
    dsimp only [emb] at he
    by_cases h1 : p₁.1 = [] <;> by_cases h2 : p₂.1 = []
    · rw [h1, h2]
    · simp only [dite_eq_left h1, dite_eq_right h2] at he; cases he
    · simp only [dite_eq_right h1, dite_eq_left h2] at he; cases he
    · simp only [dite_eq_right h1, dite_eq_right h2] at he
      injection he with hprod
      have hu_eq : Classical.choose (p₁.2.resolve_left h1) =
          Classical.choose (p₂.2.resolve_left h2) := congrArg (fun x => x.1.1) hprod
      have hlen_eq : p₁.1.length = p₂.1.length := congrArg (fun x => x.2.1) hprod
      have hp1 : p₁.1 <+: Classical.choose (p₁.2.resolve_left h1) :=
        (Classical.choose_spec (p₁.2.resolve_left h1)).2.1
      have hp2 : p₂.1 <+: Classical.choose (p₁.2.resolve_left h1) :=
        hu_eq ▸ (Classical.choose_spec (p₂.2.resolve_left h2)).2.1
      obtain ⟨t₁, ht₁⟩ := hp1
      obtain ⟨t₂, ht₂⟩ := hp2
      have hboth : p₁.1 ++ t₁ = p₂.1 ++ t₂ := ht₁.trans ht₂.symm
      exact (List.append_eq_append_iff.mp hboth).elim
        (fun ⟨a, ha, _⟩ => by
          have : a.length = 0 := by have := congrArg List.length ha; simp at this; omega
          rw [List.eq_nil_of_length_eq_zero this, List.append_nil] at ha; exact ha.symm)
        (fun ⟨a, ha, _⟩ => by
          have : a.length = 0 := by have := congrArg List.length ha; simp at this; omega
          rw [List.eq_nil_of_length_eq_zero this, List.append_nil] at ha; exact ha)
  exact Finite.of_injective emb hinj

/-- Appending one letter to a proper prefix either gives a codeword or another proper prefix. -/
theorem prefix_step_proper {α : Type*} [Nonempty α] {Z : Set (List α)}
    (hZ : IsMaximalPrefixCode Z) (p : PrefixState Z) (a : α) (hnot : p.1 ++ [a] ∉ Z) :
    ∃ u ∈ Z, p.1 ++ [a] <+: u ∧ p.1 ++ [a] ≠ u := by
  obtain ⟨u, huZ, hdir⟩ := prefix_complete_dichotomy hZ (p.1 ++ [a])
  rcases hdir with hpre | hpre
  · exfalso
    have hne : u ≠ p.1 ++ [a] := fun he => hnot (he ▸ huZ)
    have hup : u <+: p.1 := by
      obtain ⟨t, ht⟩ := hpre
      have ht_ne : t ≠ [] := fun h0 => hne (by simpa [h0] using ht)
      have hlen : u.length ≤ p.1.length := by
        have := congrArg List.length ht; simp only [List.length_append, List.length_singleton] at this
        have := List.length_pos_of_ne_nil ht_ne; omega
      obtain ⟨s, hs⟩ := show ∃ s, p.1 = u ++ s from by
        refine ⟨p.1.drop u.length, List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_⟩
        by_cases hiu : i < u.length
        · rw [List.getElem_append_left hiu]
          have := congrArg (fun v : List α => v[i]?) ht
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at this
          have h2 := Option.some.inj this
          rw [List.getElem_append_left hiu, List.getElem_append_left hi1] at h2
          exact h2.symm
        · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
      exact ⟨s, hs.symm⟩
    rcases p.2 with hnil | ⟨v, hvZ, hpv, hpv_ne⟩
    · rw [hnil] at hup
      have : u = [] := List.eq_nil_of_length_eq_zero (by have := hup.length_le; simpa using this)
      exact hZ.1.1 u huZ this
    · have huv : u <+: v := hup.trans hpv
      have heq := hZ.1.2 u huZ v hvZ huv
      subst heq
      have hlen1 : p.1.length ≤ u.length := hpv.length_le
      have hlen2 : u.length ≤ p.1.length := hup.length_le
      exact hpv_ne (by
        obtain ⟨t, ht⟩ := hpv
        have : t.length = 0 := by have := congrArg List.length ht; simp at this; omega
        rw [List.eq_nil_of_length_eq_zero this, List.append_nil] at ht; exact ht)
  · exact ⟨u, huZ, hpre, fun he => hnot (he.symm ▸ huZ)⟩

/-- The literal complete DFA of a finite maximal prefix code `Z`. -/
noncomputable def prefixDFA {α : Type*} [Nonempty α] (Z : Set (List α))
    (hZ : IsMaximalPrefixCode Z) : CompleteDFA α (PrefixState Z) where
  root := ⟨[], Or.inl rfl⟩
  step p a :=
    letI := Classical.propDecidable (p.1 ++ [a] ∈ Z)
    if h : p.1 ++ [a] ∈ Z then ⟨[], Or.inl rfl⟩
    else ⟨p.1 ++ [a], Or.inr (prefix_step_proper hZ p a h)⟩

theorem prefixDFA_step_mem {α : Type*} [Nonempty α] {Z : Set (List α)}
    (hZ : IsMaximalPrefixCode Z) (p : PrefixState Z) (a : α) :
    (p.1 ++ [a] ∈ Z ∧ (prefixDFA Z hZ).step p a = (prefixDFA Z hZ).root) ∨
    (p.1 ++ [a] ∉ Z ∧ ((prefixDFA Z hZ).step p a).1 = p.1 ++ [a]) := by
  dsimp only [prefixDFA]
  by_cases h : p.1 ++ [a] ∈ Z
  · left; exact ⟨h, by simp [h]; rfl⟩
  · right; exact ⟨h, by simp [h]⟩

theorem prefixDFA_run_not_hit {α : Type*} [Nonempty α] {Z : Set (List α)}
    (hZ : IsMaximalPrefixCode Z) (p : PrefixState Z) (w : List α)
    (hno : ∀ v : List α, v ≠ [] → v <+: w → p.1 ++ v ∉ Z) :
    ((prefixDFA Z hZ).run p w).1 = p.1 ++ w := by
  induction w generalizing p with
  | nil => simp [CompleteDFA.run]
  | cons a w ih =>
    have ha_not : p.1 ++ [a] ∉ Z := hno [a] (by simp) ⟨w, rfl⟩
    have hstep : ((prefixDFA Z hZ).step p a).1 = p.1 ++ [a] :=
      (prefixDFA_step_mem hZ p a).elim (fun h => absurd h.1 ha_not) (fun h => h.2)
    change ((prefixDFA Z hZ).run ((prefixDFA Z hZ).step p a) w).1 = p.1 ++ (a :: w)
    rw [ih _ (fun v hv hvw => by
      rw [hstep, List.append_assoc]
      exact hno (a :: v) (by simp) (by
        obtain ⟨t, ht⟩ := hvw; exact ⟨t, by simpa [List.cons_append] using congrArg (a :: ·) ht⟩)),
      hstep, List.append_assoc]; rfl

theorem prefixDFA_isAccessible {α : Type*} [Nonempty α] {Z : Set (List α)}
    (hZ : IsMaximalPrefixCode Z) : IsAccessible (prefixDFA Z hZ) := by
  intro p
  refine ⟨p.1, Subtype.ext ?_⟩
  have h := prefixDFA_run_not_hit hZ (prefixDFA Z hZ).root p.1 (fun v hv hvp hvZ => by
    simp only [prefixDFA, List.nil_append] at hvZ
    rcases p.2 with hnil | ⟨u, huZ, hpu, hpne⟩
    · rw [hnil] at hvp
      have : v = [] := List.eq_nil_of_length_eq_zero (by have := hvp.length_le; simpa using this)
      exact hv this
    · have heq := hZ.1.2 v hvZ u huZ (hvp.trans hpu)
      subst heq
      have h1 : v.length ≤ p.1.length := hvp.length_le
      have h2 : p.1.length ≤ v.length := hpu.length_le
      obtain ⟨t, ht⟩ := hpu
      have ht0 : t.length = 0 := by have := congrArg List.length ht; simp at this; omega
      rw [List.eq_nil_of_length_eq_zero ht0, List.append_nil] at ht
      exact hpne ht)
  simpa [prefixDFA] using h

theorem prefixDFA_eventuallyReturns {α : Type*} [Nonempty α] {Z : Set (List α)}
    (hZ : IsFiniteMaximalPrefixCode Z) : EventuallyReturns (prefixDFA Z hZ.2) := by
  let N := hZ.1.toFinset.sup List.length + 1
  refine ⟨N, fun p w hw => ?_⟩
  obtain ⟨u, huZ, hdir⟩ := prefix_complete_dichotomy hZ.2 (p.1 ++ w)
  have hu_lt : u.length < N := by
    have := Finset.le_sup (f := List.length) (hZ.1.mem_toFinset.mpr huZ)
    omega
  have hu_pre : u <+: p.1 ++ w := hdir.elim id (fun h => by
    have hle := h.length_le; simp only [List.length_append] at hle; omega)
  have hp_lt_u : p.1.length < u.length := by
    rcases p.2 with hnil | ⟨v, hvZ, hpv, hpne⟩
    · rw [hnil]; exact List.length_pos_of_ne_nil (hZ.2.1.1 u huZ)
    · by_contra hge; push Not at hge
      obtain ⟨t, ht⟩ := hu_pre
      have hup : u <+: p.1 := by
        refine ⟨p.1.drop u.length, List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_⟩
        by_cases hiu : i < u.length
        · rw [List.getElem_append_left hiu]
          have := congrArg (fun z : List α => z[i]?) ht
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at this
          have h2 := Option.some.inj this
          rw [List.getElem_append_left hiu, List.getElem_append_left hi2] at h2
          exact h2
        · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
      have heq := hZ.2.1.2 u huZ v hvZ (hup.trans hpv)
      subst heq
      obtain ⟨s, hs⟩ := hpv
      have hs0 : s.length = 0 := by have := congrArg List.length hs; simp at this; omega
      rw [List.eq_nil_of_length_eq_zero hs0, List.append_nil] at hs
      exact hpne hs
  -- Extract the exact nonempty prefix `v = u.drop p.1.length` of `w` such that `p.1 ++ v = u ∈ Z`!
  let v := u.drop p.1.length
  have hv_ne : v ≠ [] := by
    intro h0; have := congrArg List.length h0; simp [v] at this; omega
  have hpv_eq : p.1 ++ v = u := by
    obtain ⟨t, ht⟩ := hu_pre
    apply List.ext_getElem (by simp [v]; omega)
    intro i hi1 hi2
    by_cases hip : i < p.1.length
    · rw [List.getElem_append_left hip]
      have := congrArg (fun z : List α => z[i]?) ht
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at this
      have h2 := Option.some.inj this
      rw [List.getElem_append_left (by omega), List.getElem_append_left hip] at h2
      exact h2.symm
    · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
  have hv_pre : v <+: w := by
    obtain ⟨t, ht⟩ := hu_pre
    refine ⟨t, ?_⟩
    have h1 : p.1 ++ (v ++ t) = p.1 ++ w := by rw [← List.append_assoc, hpv_eq, ht]
    exact List.append_cancel_left h1
  -- Show `run p v = root`!
  have hv_last : v = v.dropLast ++ [v.getLast hv_ne] := (List.dropLast_append_getLast hv_ne).symm
  have hdl_not : ∀ r : List α, r ≠ [] → r <+: v.dropLast → p.1 ++ r ∉ Z := fun r _ hr hrZ => by
    have hrv : p.1 ++ r <+: u := by
      rw [← hpv_eq]
      obtain ⟨t, ht⟩ := hr
      exact ⟨t ++ [v.getLast hv_ne], by rw [List.append_assoc, ← List.append_assoc r, ht, ← hv_last]⟩
    have heq := hZ.2.1.2 (p.1 ++ r) hrZ u huZ hrv
    have hlen := congrArg List.length heq
    have : r.length ≤ v.dropLast.length := hr.length_le
    have : v.dropLast.length < v.length := by rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hv_ne; omega
    have hulen := congrArg List.length hpv_eq
    simp only [List.length_append] at hlen hulen; omega
  refine ⟨v, hv_ne, hv_pre, ?_⟩
  conv_lhs => rw [hv_last]
  rw [CompleteDFA.run_append, CompleteDFA.run, CompleteDFA.run]
  have hdl_state : ((prefixDFA Z hZ.2).run p v.dropLast).1 = p.1 ++ v.dropLast :=
    prefixDFA_run_not_hit hZ.2 p v.dropLast hdl_not
  have hhit : ((prefixDFA Z hZ.2).run p v.dropLast).1 ++ [v.getLast hv_ne] ∈ Z := by
    rw [hdl_state, List.append_assoc, ← hv_last, hpv_eq]; exact huZ
  exact (prefixDFA_step_mem hZ.2 _ _).elim (fun h => h.2) (fun h => absurd hhit h.1)

theorem prefixDFA_firstReturns {α : Type*} [Nonempty α] {Z : Set (List α)}
    (hZ : IsMaximalPrefixCode Z) : firstReturns (prefixDFA Z hZ) = Z := by
  ext w; constructor
  · rintro ⟨hne, hret, hmin⟩
    have hlast : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hdl_not : ∀ v : List α, v ≠ [] → v <+: w.dropLast → (prefixDFA Z hZ).root.1 ++ v ∉ Z :=
      fun v hv hvw hvZ => by
        have hv_ne_w : v ≠ w := fun he => by
          have : v.length ≤ w.dropLast.length := hvw.length_le
          have : w.dropLast.length < w.length := by rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hne; omega
          subst he; omega
        have hv_pre_w : v <+: w := hvw.trans ⟨[w.getLast hne], hlast.symm⟩
        have hv_last := (List.dropLast_append_getLast hv).symm
        have hrun_dl : ((prefixDFA Z hZ).run (prefixDFA Z hZ).root v.dropLast).1 = v.dropLast := by
          have := prefixDFA_run_not_hit hZ (prefixDFA Z hZ).root v.dropLast (fun r _ hr hrZ => by
            simp only [prefixDFA, List.nil_append] at hrZ
            have heq := hZ.1.2 r hrZ v (by simpa [prefixDFA] using hvZ)
              (hr.trans ⟨[v.getLast hv], hv_last.symm⟩)
            have h1 : r.length ≤ v.dropLast.length := hr.length_le
            have h2 : v.dropLast.length < v.length := by rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hv; omega
            rw [heq] at h1; omega)
          simpa [prefixDFA] using this
        have hhit : ((prefixDFA Z hZ).run (prefixDFA Z hZ).root v.dropLast).1 ++ [v.getLast hv] ∈ Z := by
          rw [hrun_dl, ← hv_last]; simpa [prefixDFA] using hvZ
        have hrun_v : (prefixDFA Z hZ).run (prefixDFA Z hZ).root v = (prefixDFA Z hZ).root := by
          conv_lhs => rw [hv_last]
          rw [CompleteDFA.run_append, CompleteDFA.run, CompleteDFA.run]
          exact (prefixDFA_step_mem hZ _ _).elim (fun h => h.2) (fun h => absurd hhit h.1)
        exact hmin v hv hv_pre_w hv_ne_w hrun_v
    have hrun_dl : ((prefixDFA Z hZ).run (prefixDFA Z hZ).root w.dropLast).1 = w.dropLast := by
      simpa [prefixDFA] using prefixDFA_run_not_hit hZ (prefixDFA Z hZ).root w.dropLast hdl_not
    by_contra hnotZ
    have hstep := (prefixDFA_step_mem hZ ((prefixDFA Z hZ).run (prefixDFA Z hZ).root w.dropLast) (w.getLast hne))
    rcases hstep with ⟨hm, _⟩ | ⟨_, hval⟩
    · rw [hrun_dl, ← hlast] at hm; exact hnotZ hm
    · conv_lhs at hret => rw [hlast]
      rw [CompleteDFA.run_append, CompleteDFA.run, CompleteDFA.run] at hret
      have := congrArg Subtype.val hret
      rw [hval, hrun_dl, ← hlast] at this
      exact hne this
  · intro hwZ
    have hne : w ≠ [] := hZ.1.1 w hwZ
    have hlast : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hno_prop : ∀ v : List α, v ≠ [] → v <+: w → v ≠ w → v ∉ Z := fun v _ hvw hne_w hvZ =>
      hne_w (hZ.1.2 v hvZ w hwZ hvw)
    have hrun_pref : ∀ v : List α, v <+: w.dropLast →
        ((prefixDFA Z hZ).run (prefixDFA Z hZ).root v).1 = v := fun v hv => by
      simpa [prefixDFA] using prefixDFA_run_not_hit hZ (prefixDFA Z hZ).root v (fun r hr hr_v hrZ => by
        simp only [prefixDFA, List.nil_append] at hrZ
        have hr_w : r <+: w := hr_v.trans (hv.trans ⟨[w.getLast hne], hlast.symm⟩)
        have hlen : r.length ≤ w.dropLast.length := hr_v.length_le.trans hv.length_le
        have hlt : w.dropLast.length < w.length := by rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hne; omega
        exact hno_prop r hr hr_w (fun he => by rw [he] at hlen; omega) hrZ)
    refine ⟨hne, ?_, ?_⟩
    · conv_lhs => rw [hlast]
      rw [CompleteDFA.run_append, CompleteDFA.run, CompleteDFA.run]
      have hhit : ((prefixDFA Z hZ).run (prefixDFA Z hZ).root w.dropLast).1 ++ [w.getLast hne] ∈ Z := by
        rw [hrun_pref w.dropLast (List.prefix_refl _), ← hlast]; exact hwZ
      exact (prefixDFA_step_mem hZ _ _).elim (fun h => h.2) (fun h => absurd hhit h.1)
    · intro v hv hvw hne_w hret
      have hvl : v <+: w.dropLast := by
        obtain ⟨t, ht⟩ := hvw
        have ht_ne : t ≠ [] := fun h0 => hne_w (by simpa [h0] using ht)
        have hdl_len : w.dropLast.length = w.length - 1 := List.length_dropLast
        have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hne
        have hlen : v.length ≤ w.dropLast.length := by
          rw [hdl_len]
          have := congrArg List.length ht; simp only [List.length_append] at this
          have := List.length_pos_of_ne_nil ht_ne; omega
        refine ⟨w.dropLast.drop v.length, List.ext_getElem (by rw [List.length_append, List.length_drop]; omega) fun i hi1 hi2 => ?_⟩
        by_cases hiv : i < v.length
        · rw [List.getElem_append_left hiv]
          have := congrArg (fun z : List α => z[i]?) ht
          rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by omega)] at this
          have h2 := Option.some.inj this
          rw [List.getElem_append_left hiv] at h2
          rw [h2]
          have hdl := congrArg (fun z : List α => z[i]?) hlast
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [List.length_append]; omega)] at hdl
          rw [List.getElem_append_left hi2] at hdl
          exact (Option.some.inj hdl)
        · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
      have := congrArg Subtype.val hret
      rw [hrun_pref v hvl] at this
      exact hv this

/-! ### Part 3: Parsed product DFA and the composition dichotomy (§13) -/

/-- The parsed product DFA for `X = Y ∘ Z` (`Z = Set.range φ`, `φ : β → List α` injective). -/
noncomputable def parsedDFA {α β : Type*} [Nonempty α] [Nonempty β]
    {Y : Set (List β)} (hY : IsMaximalPrefixCode Y)
    {φ : β → List α} (_hφ : Function.Injective φ)
    (hZ : IsMaximalPrefixCode (Set.range φ)) :
    CompleteDFA α (PrefixState Y × PrefixState (Set.range φ)) where
  root := ((prefixDFA Y hY).root, (prefixDFA (Set.range φ) hZ).root)
  step st a :=
    letI := Classical.propDecidable (st.2.1 ++ [a] ∈ Set.range φ)
    if h : st.2.1 ++ [a] ∈ Set.range φ then
      ((prefixDFA Y hY).step st.1 (Classical.choose h), (prefixDFA (Set.range φ) hZ).root)
    else
      (st.1, (prefixDFA (Set.range φ) hZ).step st.2 a)

/-- The projection `(py, pz) ↦ pz` is a surjective DFA morphism `parsedDFA → prefixDFA Z`. -/
def parsedDFA_proj₂ {α β : Type*} [Nonempty α] [Nonempty β]
    {Y : Set (List β)} (hY : IsMaximalPrefixCode Y)
    {φ : β → List α} (hφ : Function.Injective φ)
    (hZ : IsMaximalPrefixCode (Set.range φ)) :
    DFAMorphism (parsedDFA hY hφ hZ) (prefixDFA (Set.range φ) hZ) where
  toFun st := st.2
  map_root := rfl
  map_step st a := by
    dsimp only [parsedDFA]
    by_cases h : st.2.1 ++ [a] ∈ Set.range φ
    · simp only [dite_eq_left h]
      exact (prefixDFA_step_mem hZ st.2 a).elim (fun hm => hm.2.symm) (fun hm => absurd h hm.1)
    · simp only [dite_eq_right h]

theorem parsedDFA_run_proper {α β : Type*} [Nonempty α] [Nonempty β]
    {Y : Set (List β)} (hY : IsMaximalPrefixCode Y)
    {φ : β → List α} (hφ : Function.Injective φ)
    (hZ : IsMaximalPrefixCode (Set.range φ))
    (py : PrefixState Y) (pz : PrefixState (Set.range φ)) (w : List α)
    (hno : ∀ v : List α, v ≠ [] → v <+: w → pz.1 ++ v ∉ Set.range φ) :
    (parsedDFA hY hφ hZ).run (py, pz) w = (py, (prefixDFA (Set.range φ) hZ).run pz w) := by
  induction w generalizing pz with
  | nil => rfl
  | cons a w ih =>
    have ha : pz.1 ++ [a] ∉ Set.range φ := hno [a] (by simp) ⟨w, rfl⟩
    have hstep : (parsedDFA hY hφ hZ).step (py, pz) a = (py, (prefixDFA (Set.range φ) hZ).step pz a) := by
      dsimp only [parsedDFA]
      simp [ha]
    have hval : ((prefixDFA (Set.range φ) hZ).step pz a).1 = pz.1 ++ [a] :=
      (prefixDFA_step_mem hZ pz a).elim (fun hm => absurd hm.1 ha) (fun hm => hm.2)
    change (parsedDFA hY hφ hZ).run ((parsedDFA hY hφ hZ).step (py, pz) a) w =
      (py, (prefixDFA (Set.range φ) hZ).run ((prefixDFA (Set.range φ) hZ).step pz a) w)
    rw [hstep]
    exact ih _ (fun v hv hvw => by
      rw [hval, List.append_assoc]
      exact hno (a :: v) (by simp) (by
        obtain ⟨t, ht⟩ := hvw; exact ⟨t, by simpa [List.cons_append] using congrArg (a :: ·) ht⟩))

theorem parsedDFA_run_codeword {α β : Type*} [Nonempty α] [Nonempty β]
    {Y : Set (List β)} (hY : IsMaximalPrefixCode Y)
    {φ : β → List α} (hφ : Function.Injective φ)
    (hZ : IsMaximalPrefixCode (Set.range φ))
    (py : PrefixState Y) (b : β) :
    (parsedDFA hY hφ hZ).run (py, (prefixDFA (Set.range φ) hZ).root) (φ b) =
      ((prefixDFA Y hY).step py b, (prefixDFA (Set.range φ) hZ).root) := by
  have hbZ : φ b ∈ Set.range φ := ⟨b, rfl⟩
  have hne : φ b ≠ [] := hZ.1.1 (φ b) hbZ
  have hlast : φ b = (φ b).dropLast ++ [(φ b).getLast hne] := (List.dropLast_append_getLast hne).symm
  have hno : ∀ v : List α, v ≠ [] → v <+: (φ b).dropLast →
      (prefixDFA (Set.range φ) hZ).root.1 ++ v ∉ Set.range φ := fun v _ hv hvZ => by
    simp only [prefixDFA, List.nil_append] at hvZ
    have hvw : v <+: φ b := hv.trans ⟨[(φ b).getLast hne], hlast.symm⟩
    have heq := hZ.1.2 v hvZ (φ b) hbZ hvw
    have h1 : v.length ≤ (φ b).dropLast.length := hv.length_le
    have h2 : (φ b).dropLast.length < (φ b).length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hne; omega
    rw [heq] at h1; omega
  conv_lhs => rw [hlast]
  rw [CompleteDFA.run_append, parsedDFA_run_proper hY hφ hZ py _ _ hno, CompleteDFA.run, CompleteDFA.run]
  have hdl : ((prefixDFA (Set.range φ) hZ).run (prefixDFA (Set.range φ) hZ).root (φ b).dropLast).1 =
      (φ b).dropLast := by
    simpa [prefixDFA] using prefixDFA_run_not_hit hZ _ _ hno
  dsimp only [parsedDFA]
  have hmem : ((prefixDFA (Set.range φ) hZ).run (prefixDFA (Set.range φ) hZ).root (φ b).dropLast).1 ++
      [(φ b).getLast hne] ∈ Set.range φ := by
    rw [hdl, ← hlast]; exact hbZ
  have hch : Classical.choose hmem = b :=
    hφ ((Classical.choose_spec hmem).trans (by rw [hdl, ← hlast]))
  simp [hmem, hch]

theorem parsedDFA_run_expand {α β : Type*} [Nonempty α] [Nonempty β]
    {Y : Set (List β)} (hY : IsMaximalPrefixCode Y)
    {φ : β → List α} (hφ : Function.Injective φ)
    (hZ : IsMaximalPrefixCode (Set.range φ))
    (py : PrefixState Y) (y : List β) :
    (parsedDFA hY hφ hZ).run (py, (prefixDFA (Set.range φ) hZ).root) ((y.map φ).flatten) =
      ((prefixDFA Y hY).run py y, (prefixDFA (Set.range φ) hZ).root) := by
  induction y generalizing py with
  | nil => rfl
  | cons b y ih =>
    simp only [List.map_cons, List.flatten_cons, CompleteDFA.run_append,
      parsedDFA_run_codeword hY hφ hZ py b, ih]
    rfl

theorem parsedDFA_parse_of_rootZ {α β : Type*} [Nonempty α] [Nonempty β]
    {Y : Set (List β)} (_hY : IsMaximalPrefixCode Y)
    {φ : β → List α} (_hφ : Function.Injective φ)
    (hZ : IsMaximalPrefixCode (Set.range φ))
    (w : List α)
    (hw : (prefixDFA (Set.range φ) hZ).run (prefixDFA (Set.range φ) hZ).root w =
      (prefixDFA (Set.range φ) hZ).root) :
    ∃ y : List β, w = (y.map φ).flatten := by
  classical
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases w with
    | nil => exact ⟨[], rfl⟩
    | cons a rest =>
      -- Find the shortest nonempty prefix `v <+: a :: rest` returning to `rootZ`.
      have hex_hit : ∃ k : ℕ, 0 < k ∧ k ≤ (a :: rest).length ∧
          (prefixDFA (Set.range φ) hZ).run (prefixDFA (Set.range φ) hZ).root ((a :: rest).take k) =
            (prefixDFA (Set.range φ) hZ).root :=
        ⟨(a :: rest).length, by simp, le_rfl, by simpa using hw⟩
      set k := Nat.find hex_hit with hk_def
      have hk : 0 < k ∧ k ≤ (a :: rest).length ∧
          (prefixDFA (Set.range φ) hZ).run (prefixDFA (Set.range φ) hZ).root ((a :: rest).take k) =
            (prefixDFA (Set.range φ) hZ).root := Nat.find_spec hex_hit
      have hk_le : k ≤ rest.length + 1 := by simpa [List.length_cons] using hk.2.1
      have hk_min : ∀ j : ℕ, 0 < j → j < k →
          (prefixDFA (Set.range φ) hZ).run (prefixDFA (Set.range φ) hZ).root ((a :: rest).take j) ≠
            (prefixDFA (Set.range φ) hZ).root := fun j hj0 hjl he =>
        Nat.find_min hex_hit hjl ⟨hj0, by omega, he⟩
      let v := (a :: rest).take k
      let t := (a :: rest).drop k
      have hv_len : v.length = k := by simp [v, List.length_cons, Nat.min_eq_left hk_le]
      have hv_ret : v ∈ firstReturns (prefixDFA (Set.range φ) hZ) := by
        refine ⟨fun h0 => by
          have hl : v.length = 0 := congrArg List.length h0
          rw [hv_len] at hl; exact absurd hl (Nat.ne_of_gt hk.1), hk.2.2, ?_⟩
        intro u hu huv hne_v hru
        have hu_lt : u.length < k := by
          have h1 : u.length ≤ v.length := huv.length_le
          have h3 : u.length ≠ v.length := fun he => by
            obtain ⟨s, hs⟩ := huv
            have hs0 : s.length = 0 := by have := congrArg List.length hs; simp at this; omega
            rw [List.eq_nil_of_length_eq_zero hs0, List.append_nil] at hs; exact hne_v hs
          omega
        have hu_eq : u = (a :: rest).take u.length := by
          obtain ⟨s, hs⟩ := huv
          apply List.ext_getElem (by simp [List.length_cons]; omega)
          intro i hi1 hi2
          rw [List.getElem_take]
          have := congrArg (fun z : List α => z[i]?) hs
          rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by rw [hv_len]; omega)] at this
          have h2 := Option.some.inj this
          rw [List.getElem_append_left hi1, List.getElem_take] at h2
          exact h2
        rw [hu_eq] at hru
        exact hk_min u.length (List.length_pos_of_ne_nil hu) hu_lt hru
      rw [prefixDFA_firstReturns hZ] at hv_ret
      obtain ⟨b, hb⟩ := hv_ret
      have ht_ret : (prefixDFA (Set.range φ) hZ).run (prefixDFA (Set.range φ) hZ).root t =
          (prefixDFA (Set.range φ) hZ).root := by
        have hsp : v ++ t = a :: rest := List.take_append_drop k (a :: rest)
        rw [← hsp, CompleteDFA.run_append, hk.2.2] at hw
        exact hw
      have ht_lt : t.length < n := by
        rw [← hn]; simp [t]; omega
      obtain ⟨y', hy'⟩ := ih t.length ht_lt t ht_ret rfl
      refine ⟨b :: y', ?_⟩
      simp only [List.map_cons, List.flatten_cons, hb, ← hy']
      exact (List.take_append_drop k (a :: rest)).symm

private theorem prefix_no_proper_codeword {γ : Type*} {W : Set (List γ)} (hW : IsMaximalPrefixCode W)
    (p : PrefixState W) (v : List γ) (hv : v ≠ []) (hvp : v <+: p.1) : v ∉ W := fun hvW => by
  rcases p.2 with hnil | ⟨u, huW, hpu, hpne⟩
  · rw [hnil] at hvp
    exact hv (List.eq_nil_of_length_eq_zero (by have := hvp.length_le; simpa using this))
  · have heq := hW.1.2 v hvW u huW (hvp.trans hpu)
    subst heq
    obtain ⟨t, ht⟩ := hpu
    have h1 : v.length ≤ p.1.length := hvp.length_le
    have h2 : p.1.length + t.length = v.length := by
      have := congrArg List.length ht; simpa only [List.length_append] using this
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [ht0, List.append_nil] at ht
    exact hpne ht

theorem parsedDFA_isAccessible {α β : Type*} [Nonempty α] [Nonempty β]
    {Y : Set (List β)} (hY : IsMaximalPrefixCode Y)
    {φ : β → List α} (hφ : Function.Injective φ)
    (hZ : IsMaximalPrefixCode (Set.range φ)) :
    IsAccessible (parsedDFA hY hφ hZ) := by
  rintro ⟨py, pz⟩
  have h1 : (parsedDFA hY hφ hZ).run (parsedDFA hY hφ hZ).root ((py.1.map φ).flatten) =
      (py, (prefixDFA (Set.range φ) hZ).root) := by
    rw [show (parsedDFA hY hφ hZ).root = ((prefixDFA Y hY).root, (prefixDFA (Set.range φ) hZ).root) from rfl,
      parsedDFA_run_expand hY hφ hZ]
    have hpy : (prefixDFA Y hY).run (prefixDFA Y hY).root py.1 = py := by
      apply Subtype.ext
      simpa [prefixDFA] using prefixDFA_run_not_hit hY (prefixDFA Y hY).root py.1
        (fun v hv hvp hvY => prefix_no_proper_codeword hY py v hv hvp (by simpa [prefixDFA] using hvY))
    rw [hpy]
  have h2 : (parsedDFA hY hφ hZ).run (py, (prefixDFA (Set.range φ) hZ).root) pz.1 = (py, pz) := by
    rw [parsedDFA_run_proper hY hφ hZ py _ pz.1
      (fun v hv hvp hvZ => prefix_no_proper_codeword hZ pz v hv hvp (by simpa [prefixDFA] using hvZ))]
    congr 1; apply Subtype.ext
    simpa [prefixDFA] using prefixDFA_run_not_hit hZ (prefixDFA (Set.range φ) hZ).root pz.1
      (fun v hv hvp hvZ => prefix_no_proper_codeword hZ pz v hv hvp (by simpa [prefixDFA] using hvZ))
  exact ⟨(py.1.map φ).flatten ++ pz.1, by rw [CompleteDFA.run_append, h1, h2]⟩

/-- The composition dichotomy (replacing BPR Propositions 2.6.6, 3.4.11, and 11.1.2):
for a primitive minimal-image group `G` of `parsedDFA hY hφ hZ`, either
- `d(Z) = 1`, `d(Y) = d(X)`, and `G(Y) ≅ G(X)`, OR
- `d(Y) = 1` and `d(Z) = d(X)`. -/
theorem prefix_decompose_dichotomy {α β : Type*} [Nonempty α] [Nonempty β]
    {Y : Set (List β)} (hY : IsFiniteMaximalPrefixCode Y)
    {φ : β → List α} (hφ : Function.Injective φ)
    (hZ : IsFiniteMaximalPrefixCode (Set.range φ))
    [Fintype (PrefixState Y)] [DecidableEq (PrefixState Y)]
    [Fintype (PrefixState (Set.range φ))] [DecidableEq (PrefixState (Set.range φ))]
    {D : Finset (PrefixState Y × PrefixState (Set.range φ))}
    (hD : IsMinImage (parsedDFA hY.2 hφ hZ.2) D)
    (hprim : IsPrimitivePerm (dfaGroup (parsedDFA hY.2 hφ hZ.2) D hD))
    {D_Y : Finset (PrefixState Y)} (hDY : IsMinImage (prefixDFA Y hY.2) D_Y)
    {D_Z : Finset (PrefixState (Set.range φ))} (hDZ : IsMinImage (prefixDFA (Set.range φ) hZ.2) D_Z) :
    (D_Z.card = 1 ∧ D_Y.card = D.card ∧
      PermGroupIso (dfaGroup (prefixDFA Y hY.2) D_Y hDY) (dfaGroup (parsedDFA hY.2 hφ hZ.2) D hD)) ∨
    (D_Y.card = 1 ∧ D_Z.card = D.card) := by
  let M := parsedDFA hY.2 hφ hZ.2
  let M_Y := prefixDFA Y hY.2
  let M_Z := prefixDFA (Set.range φ) hZ.2
  let π₂ := parsedDFA_proj₂ hY.2 hφ hZ.2
  have hretZ := prefixDFA_eventuallyReturns hZ
  have hretY := prefixDFA_eventuallyReturns hY
  have hM_snd : ∀ st u, (M.run st u).2 = M_Z.run st.2 u := fun st u => π₂.map_run st u
  have hM_img_snd : ∀ w, (dfaImage M Finset.univ w).image Prod.snd = dfaImage M_Z Finset.univ w :=
    fun w => by
      ext z; simp only [Finset.mem_image, dfaImage, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨st, rfl⟩, rfl⟩; exact ⟨st.2, (hM_snd st w).symm⟩
      · rintro ⟨z₀, rfl⟩; exact ⟨M.run (M_Y.root, z₀) w, ⟨(M_Y.root, z₀), rfl⟩, hM_snd _ w⟩
  -- Shift `D` by `w_Z` (attaining `D_Z`) and then a word taking some element of `D_Z` to `rootZ`.
  obtain ⟨w_D, hw_D⟩ := hD.1
  obtain ⟨w_Z, hw_Z⟩ := hDZ.1
  let D₁ := dfaImage M D w_Z
  have hD₁_eq : D₁ = dfaImage M Finset.univ (w_D ++ w_Z) := by
    rw [dfaImage_append, hw_D]
  have hD₁_min : IsMinImage M D₁ := by
    refine ⟨⟨w_D ++ w_Z, hD₁_eq.symm⟩, fun w => ?_⟩
    have hle1 : D₁.card ≤ D.card := dfaImage_card_le M D w_Z
    exact hle1.trans (hD.2 w)
  have hD₁_card : D₁.card = D.card :=
    le_antisymm (dfaImage_card_le M D w_Z) (by rw [hD₁_eq]; exact hD.2 (w_D ++ w_Z))
  have hD₁_snd : D₁.image Prod.snd = D_Z := by
    have hsub : D₁.image Prod.snd ⊆ D_Z := by
      intro z hz
      obtain ⟨_, hst, rfl⟩ := Finset.mem_image.mp hz
      rw [hD₁_eq] at hst
      obtain ⟨st₀, _, rfl⟩ := Finset.mem_image.mp hst
      rw [hM_snd, CompleteDFA.run_append, ← hw_Z]
      exact Finset.mem_image.mpr ⟨M_Z.run st₀.2 w_D, Finset.mem_univ _, rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hD₁_eq, hM_img_snd]; exact hDZ.2 (w_D ++ w_Z))
  -- Build a bijection `D ≃ D₁` conjugating `dfaGroup M D hD` to `dfaGroup M D₁ hD₁_min`!
  have hinj_wz : Set.InjOn (fun st => M.run st w_Z) D :=
    (isMinImage_image_and_injOn M hD w_Z).2
  -- Better: find `v_r` sending some `z₀ ∈ D_Z` to `rootZ`, and shift both `D₁` and `D_Z`!
  have hD₁_ne : D₁.Nonempty :=
    ⟨M.run M.root (w_D ++ w_Z), by rw [hD₁_eq]; exact Finset.mem_image.mpr ⟨M.root, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨st₁, hst₁⟩ := hD₁_ne
  obtain ⟨N_Z, hNZ⟩ := hretZ
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨v_r, _, _, hvr⟩ := hNZ st₁.2 (List.replicate N_Z a₀) (by simp)
  let w₁ := (w_D ++ w_Z) ++ v_r
  let D₂ := dfaImage M D₁ v_r
  have hD₂_eq : D₂ = dfaImage M Finset.univ w₁ := by
    rw [dfaImage_append, ← hD₁_eq]
  have hD₂_card : D₂.card = D.card := by
    have h1 : D₂.card ≤ D₁.card := dfaImage_card_le M D₁ v_r
    have h2 : D.card ≤ D₂.card := by rw [hD₂_eq]; exact hD.2 w₁
    omega
  have hD₂_min : IsMinImage M D₂ := ⟨⟨w₁, hD₂_eq.symm⟩, fun w => by rw [hD₂_card]; exact hD.2 w⟩
  let D_Z₂ := dfaImage M_Z D_Z v_r
  have hDZ₂_card : D_Z₂.card = D_Z.card := by
    have h1 : D_Z₂.card ≤ D_Z.card := dfaImage_card_le M_Z D_Z v_r
    have h2 : D_Z.card ≤ D_Z₂.card := by
      have : D_Z₂ = dfaImage M_Z Finset.univ (w_Z ++ v_r) := by rw [dfaImage_append, hw_Z]
      rw [this]; exact hDZ.2 (w_Z ++ v_r)
    omega
  have hD₂_snd : D₂.image Prod.snd = D_Z₂ := by
    ext z; constructor
    · intro hz
      obtain ⟨st, hst, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨st', hst', rfl⟩ := Finset.mem_image.mp hst
      rw [hM_snd]
      exact Finset.mem_image.mpr ⟨st'.2, hD₁_snd ▸ Finset.mem_image.mpr ⟨st', hst', rfl⟩, rfl⟩
    · intro hz
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
      rw [← hD₁_snd] at hz'
      obtain ⟨st', hst', rfl⟩ := Finset.mem_image.mp hz'
      exact Finset.mem_image.mpr ⟨M.run st' v_r, Finset.mem_image.mpr ⟨st', hst', rfl⟩, hM_snd st' v_r⟩
  have hrootZ_mem : M_Z.root ∈ D_Z₂ :=
    Finset.mem_image.mpr ⟨st₁.2, hD₁_snd ▸ Finset.mem_image.mpr ⟨st₁, hst₁, rfl⟩, hvr⟩
  -- `dfaGroup M D₂ hD₂_min` is primitive (conjugate to `dfaGroup M D hD` via `w_Z ++ v_r`)!
  have hD_to_D₂_inj : Set.InjOn (fun st => M.run st (w_Z ++ v_r)) D :=
    (isMinImage_image_and_injOn M hD (w_Z ++ v_r)).2
  have hD_to_D₂_eq : dfaImage M D (w_Z ++ v_r) = D₂ := by
    rw [dfaImage_append]
  have hiso_DD₂ : PermGroupIso (dfaGroup M D hD) (dfaGroup M D₂ hD₂_min) := by
    have hbij : ∀ x : {q // q ∈ D}, M.run x.1 (w_Z ++ v_r) ∈ D₂ := fun x => by
      rw [← hD_to_D₂_eq]; exact Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩
    let φe : {q // q ∈ D} ≃ {q // q ∈ D₂} :=
      Equiv.ofBijective (fun x => ⟨M.run x.1 (w_Z ++ v_r), hbij x⟩)
        ⟨fun x₁ x₂ he => Subtype.ext (hD_to_D₂_inj x₁.2 x₂.2 (congrArg Subtype.val he)),
         fun y => by
           have hy : y.1 ∈ dfaImage M D (w_Z ++ v_r) := hD_to_D₂_eq.symm ▸ y.2
           obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
           exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    have hD₂_to_D_inj : Set.InjOn (fun st => M.run st w_D) D₂ :=
      (isMinImage_image_and_injOn M hD₂_min w_D).2
    have hD₂_to_D_sub : dfaImage M D₂ w_D ⊆ D := fun q hq => by
      obtain ⟨st, _, rfl⟩ := Finset.mem_image.mp hq
      rw [← hw_D]; exact Finset.mem_image.mpr ⟨st, Finset.mem_univ _, rfl⟩
    have hD₂_to_D_eq : dfaImage M D₂ w_D = D :=
      Finset.eq_of_subset_of_card_le hD₂_to_D_sub (by
        rw [dfaImage, Finset.card_image_of_injOn hD₂_to_D_inj, hD₂_card])
    -- Let `σ_D ∈ dfaGroup M D hD` be the permutation induced by `(w_Z ++ v_r) ++ w_D` on `D`!
    let σ_D : Perm {q // q ∈ D} :=
      Equiv.ofBijective (fun x => ⟨M.run x.1 ((w_Z ++ v_r) ++ w_D), by
        have hmem : M.run (M.run x.1 (w_Z ++ v_r)) w_D ∈ dfaImage M D₂ w_D :=
          Finset.mem_image.mpr ⟨M.run x.1 (w_Z ++ v_r), hbij x, rfl⟩
        rw [CompleteDFA.run_append]
        exact hD₂_to_D_sub hmem⟩)
        (Finite.injective_iff_bijective.mp fun x₁ x₂ he => by
          have h : M.run x₁.1 ((w_Z ++ v_r) ++ w_D) = M.run x₂.1 ((w_Z ++ v_r) ++ w_D) :=
            congrArg Subtype.val he
          rw [CompleteDFA.run_append M x₁.1 (w_Z ++ v_r) w_D,
              CompleteDFA.run_append M x₂.1 (w_Z ++ v_r) w_D] at h
          exact Subtype.ext (hD_to_D₂_inj x₁.2 x₂.2 (hD₂_to_D_inj (hbij x₁) (hbij x₂) h)))
    have hσ_mem : σ_D ∈ dfaGroup M D hD := ⟨(w_Z ++ v_r) ++ w_D, fun _ => rfl⟩
    obtain ⟨w_inv, hw_inv⟩ := (dfaGroup M D hD).inv_mem hσ_mem
    let w_back := w_D ++ w_inv
    have hback_id : ∀ x : {q // q ∈ D}, M.run (M.run x.1 (w_Z ++ v_r)) w_back = x.1 := fun x => by
      dsimp only [w_back]
      rw [CompleteDFA.run_append]
      have h1 : M.run (M.run x.1 (w_Z ++ v_r)) w_D = (σ_D x).1 :=
        (CompleteDFA.run_append M x.1 (w_Z ++ v_r) w_D).symm
      rw [h1]
      exact (hw_inv (σ_D x)).trans (congrArg Subtype.val (Equiv.symm_apply_apply σ_D x))
    refine ⟨φe, fun g => ⟨?_, ?_⟩⟩
    · rintro ⟨wg, hwg⟩
      refine ⟨(w_Z ++ v_r) ++ wg ++ w_back, fun x => ?_⟩
      rw [CompleteDFA.run_append M x.1 ((w_Z ++ v_r) ++ wg) w_back,
          CompleteDFA.run_append M x.1 (w_Z ++ v_r) wg]
      have h1 : M.run (φe x).1 wg = (φe.permCongr g (φe x)).1 := hwg (φe x)
      have h2 : M.run (M.run x.1 (w_Z ++ v_r)) wg = M.run (g x).1 (w_Z ++ v_r) := by
        change M.run (φe x).1 wg = (φe (g x)).1
        rw [h1]; congr 1; simp [Equiv.permCongr_apply]
      rw [h2]
      exact hback_id (g x)
    · rintro ⟨wg, hwg⟩
      refine ⟨w_back ++ wg ++ (w_Z ++ v_r), fun y => ?_⟩
      rw [CompleteDFA.run_append M y.1 (w_back ++ wg) (w_Z ++ v_r),
          CompleteDFA.run_append M y.1 w_back wg]
      have h2 : M.run y.1 w_back = (φe.symm y).1 := by
        have := hback_id (φe.symm y)
        have happly : M.run (φe.symm y).1 (w_Z ++ v_r) = y.1 :=
          congrArg Subtype.val (φe.apply_symm_apply y)
        rwa [happly] at this
      rw [h2, hwg (φe.symm y)]
      have h3 : M.run (g (φe.symm y)).1 (w_Z ++ v_r) = (φe (g (φe.symm y))).1 := rfl
      rw [h3]; simp [Equiv.permCongr_apply]
  have hprim₂ : IsPrimitivePerm (dfaGroup M D₂ hD₂_min) := by
    obtain ⟨e, he⟩ := hiso_DD₂
    refine ⟨fun x y => ?_, fun B hBnt hBne => ?_⟩
    · obtain ⟨g, hg, hgx⟩ := hprim.1 (e.symm x) (e.symm y)
      exact ⟨e.permCongr g, (he g).mpr hg, by simp [Equiv.permCongr_apply, hgx]⟩
    · have hB'nt : (e.symm '' B).Nontrivial := hBnt.image e.symm.injective
      have hB'ne : e.symm '' B ≠ Set.univ := fun hu => hBne (by
        ext y; simp; have : e.symm y ∈ e.symm '' B := hu ▸ Set.mem_univ _
        obtain ⟨x, hx, hxe⟩ := this; rwa [e.symm.injective hxe] at hx)
      obtain ⟨g, hg, hnot⟩ := hprim.2 (e.symm '' B) hB'nt hB'ne
      refine ⟨e.permCongr g, (he g).mpr hg, fun hdisj => hnot ?_⟩
      rcases hdisj with heq | hdisj
      · left; ext x; constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          have : e.permCongr g z ∈ B := heq ▸ ⟨z, hz, rfl⟩
          exact ⟨e.permCongr g z, this, by simp [Equiv.permCongr_apply]⟩
        · rintro ⟨z, hz, rfl⟩
          have : z ∈ e.permCongr g '' B := heq.symm ▸ hz
          obtain ⟨y, hy, rfl⟩ := this
          exact ⟨e.symm y, ⟨y, hy, rfl⟩, by simp [Equiv.permCongr_apply]⟩
      · right; rw [Set.disjoint_left] at hdisj ⊢
        rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩ ⟨w, hw, hwe⟩
        have h1 : e.permCongr g z ∈ e.permCongr g '' B := ⟨z, hz, rfl⟩
        have h2 : e.permCongr g z = w := by
          have := congrArg e hwe
          rw [e.apply_symm_apply] at this
          simpa [Equiv.permCongr_apply] using this.symm
        exact hdisj h1 (h2 ▸ hw)
  -- Look at the block `B₀ = {st ∈ D₂ | st.2 = rootZ}`!
  let B₀ : Set {q // q ∈ D₂} := {st | st.1.2 = M_Z.root}
  have hB₀_block : ∀ g ∈ dfaGroup M D₂ hD₂_min, g '' B₀ = B₀ ∨ Disjoint (g '' B₀) B₀ := by
    rintro g ⟨wg, hwg⟩
    by_cases hhit : ∃ st ∈ B₀, g st ∈ B₀
    · left
      obtain ⟨st₀, hst₀, hgst₀⟩ := hhit
      have hfix_r : M_Z.run M_Z.root wg = M_Z.root := by
        have h1 := congrArg Prod.snd (hwg st₀)
        rw [hM_snd, show st₀.1.2 = M_Z.root from hst₀] at h1
        exact h1.trans hgst₀
      have hpres : ∀ st : {q // q ∈ D₂}, st ∈ B₀ → g st ∈ B₀ := fun st hst => by
        have h1 := congrArg Prod.snd (hwg st)
        rw [hM_snd, show st.1.2 = M_Z.root from hst, hfix_r] at h1
        exact h1.symm
      classical
      let B₀f : Finset {q // q ∈ D₂} := Finset.univ.filter fun st => st.1.2 = M_Z.root
      have hsub : B₀f.image g ⊆ B₀f := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpres x (Finset.mem_filter.mp hx).2⟩
      have heqf : B₀f.image g = B₀f :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ g.injective])
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact hpres x hx
      · intro hy
        have hyf : y ∈ B₀f.image g := heqf.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyf
        exact ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩
    · right
      rw [Set.disjoint_left]
      rintro _ ⟨st, hst, rfl⟩ hg
      exact hhit ⟨st, hst, hg⟩
  have hB₀_ne : B₀.Nonempty := by
    rw [← hD₂_snd] at hrootZ_mem
    obtain ⟨st, hst, hz⟩ := Finset.mem_image.mp hrootZ_mem
    exact ⟨⟨st, hst⟩, hz⟩
  -- Apply primitivity to `B₀`: either `B₀ = univ` (`|D_Z| = 1`) or `B₀` is a singleton (`|D_Y| = 1`)!
  by_cases hB₀_univ : B₀ = Set.univ
  · -- Case 1: `D_Z.card = 1`, `D_Y.card = D.card`, and `G(Y) ≅ G(X)`!
    left
    have hB₀_mem : ∀ st : {q // q ∈ D₂}, st.1.2 = M_Z.root := fun st => by
      have : st ∈ B₀ := by rw [hB₀_univ]; trivial
      exact this
    have hDZ_card1 : D_Z.card = 1 := by
      rw [← hDZ₂_card, ← hD₂_snd]
      have : D₂.image Prod.snd = {M_Z.root} := by
        ext z; constructor
        · intro hz; obtain ⟨st, hst, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_singleton.mpr (hB₀_mem ⟨st, hst⟩)
        · intro hz; rw [Finset.mem_singleton.mp hz]; exact hD₂_snd.symm ▸ hrootZ_mem
      rw [this, Finset.card_singleton]
    let F : Finset (PrefixState Y) := D₂.image Prod.fst
    have hF_eq : D₂ = F.image (fun py => (py, M_Z.root)) := by
      ext ⟨py, pz⟩; simp only [Finset.mem_image, F]
      constructor
      · intro h
        exact ⟨py, ⟨(py, pz), h, rfl⟩, Prod.ext rfl (hB₀_mem ⟨(py, pz), h⟩).symm⟩
      · rintro ⟨py', ⟨⟨py'', pz'⟩, h, rfl⟩, he⟩
        have hpz' : pz' = M_Z.root := hB₀_mem ⟨(py'', pz'), h⟩
        have : (py'', pz') = (py, pz) := by rw [hpz']; exact he
        rwa [← this]
    have hF_card : F.card = D.card := by
      rw [← hD₂_card, hF_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    have hF_min : IsMinImage M_Y F := by
      have hw₁_root : M_Z.run M_Z.root w₁ = M_Z.root := by
        have hmem : M.run M.root w₁ ∈ D₂ := by
          rw [hD₂_eq]; exact Finset.mem_image.mpr ⟨M.root, Finset.mem_univ _, rfl⟩
        have h := hB₀_mem ⟨M.run M.root w₁, hmem⟩
        rw [hM_snd] at h
        exact h
      obtain ⟨y₁, hy₁⟩ := parsedDFA_parse_of_rootZ hY.2 hφ hZ.2 w₁ hw₁_root
      refine ⟨⟨y₁, ?_⟩, fun y => ?_⟩
      · obtain ⟨w_Y, hw_Y⟩ := hDY.1
        have hle1 : D_Y.card ≤ F.card := by
          have : dfaImage M_Y Finset.univ y₁ ⊆ F := by
            intro py hpy; obtain ⟨py₀, _, rfl⟩ := Finset.mem_image.mp hpy
            refine Finset.mem_image.mpr ⟨M.run (py₀, M_Z.root) w₁,
              by rw [hD₂_eq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
            rw [hy₁, parsedDFA_run_expand hY.2 hφ hZ.2]
          exact (hDY.2 y₁).trans (Finset.card_le_card this)
        have hle2 : F.card ≤ D_Y.card := by
          have himg : dfaImage M D₂ ((w_Y.map φ).flatten) ⊆ D_Y.image (fun py => (py, M_Z.root)) := by
            intro st hst
            obtain ⟨⟨py, pz⟩, hpyz, rfl⟩ := Finset.mem_image.mp hst
            have hpz : pz = M_Z.root := hB₀_mem ⟨(py, pz), hpyz⟩
            rw [hpz, parsedDFA_run_expand hY.2 hφ hZ.2]
            exact Finset.mem_image.mpr ⟨M_Y.run py w_Y, hw_Y ▸ Finset.mem_image.mpr ⟨py, Finset.mem_univ _, rfl⟩, rfl⟩
          calc F.card = D₂.card := by rw [hF_card, hD₂_card]
            _ ≤ (dfaImage M D₂ ((w_Y.map φ).flatten)).card := by
                have := (isMinImage_image_and_injOn M hD₂_min ((w_Y.map φ).flatten)).2
                rw [dfaImage, Finset.card_image_of_injOn this]
            _ ≤ (D_Y.image (fun py => (py, M_Z.root))).card := Finset.card_le_card himg
            _ ≤ D_Y.card := Finset.card_image_le
        have hsub : dfaImage M_Y Finset.univ y₁ ⊆ F := by
          intro py hpy; obtain ⟨py₀, _, rfl⟩ := Finset.mem_image.mp hpy
          refine Finset.mem_image.mpr ⟨M.run (py₀, M_Z.root) w₁,
            by rw [hD₂_eq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
          rw [hy₁, parsedDFA_run_expand hY.2 hφ hZ.2]
        exact Finset.eq_of_subset_of_card_le hsub (by rw [le_antisymm hle2 hle1]; exact hDY.2 y₁)
      · have himg : dfaImage M D₂ ((y.map φ).flatten) ⊆ (dfaImage M_Y Finset.univ y).image (fun py => (py, M_Z.root)) := by
          intro st hst
          obtain ⟨⟨py, pz⟩, hpyz, rfl⟩ := Finset.mem_image.mp hst
          have hpz : pz = M_Z.root := hB₀_mem ⟨(py, pz), hpyz⟩
          rw [hpz, parsedDFA_run_expand hY.2 hφ hZ.2]
          exact Finset.mem_image.mpr ⟨M_Y.run py y, Finset.mem_image.mpr ⟨py, Finset.mem_univ _, rfl⟩, rfl⟩
        calc F.card = D₂.card := by rw [hF_card, hD₂_card]
          _ ≤ (dfaImage M D₂ ((y.map φ).flatten)).card := by
              have := (isMinImage_image_and_injOn M hD₂_min ((y.map φ).flatten)).2
              rw [dfaImage, Finset.card_image_of_injOn this]
          _ ≤ ((dfaImage M_Y Finset.univ y).image (fun py => (py, M_Z.root))).card := Finset.card_le_card himg
          _ ≤ (dfaImage M_Y Finset.univ y).card := Finset.card_image_le
    have hDY_card : D_Y.card = D.card := by
      obtain ⟨y₁, hy₁⟩ := hF_min.1
      obtain ⟨y_D, hy_D⟩ := hDY.1
      rw [← hF_card]
      exact le_antisymm (by rw [← hy₁]; exact hDY.2 y₁) (by rw [← hy_D]; exact hF_min.2 y_D)
    -- `dfaGroup M_Y F hF_min ≅ dfaGroup M D₂ hD₂_min`!
    have hiso_FD₂ : PermGroupIso (dfaGroup M_Y F hF_min) (dfaGroup M D₂ hD₂_min) := by
      let ψ : {py // py ∈ F} ≃ {st // st ∈ D₂} :=
        { toFun := fun py => ⟨(py.1, M_Z.root), by
            rw [hF_eq]; exact Finset.mem_image.mpr ⟨py.1, py.2, rfl⟩⟩
          invFun := fun st => ⟨st.1.1, Finset.mem_image.mpr ⟨st.1, st.2, rfl⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun st => Subtype.ext (Prod.ext rfl (hB₀_mem st).symm) }
      refine ⟨ψ, fun g => ⟨?_, ?_⟩⟩
      · rintro ⟨w, hw⟩
        obtain ⟨py₀, hpy₀⟩ : F.Nonempty := by
          obtain ⟨st, _⟩ := hB₀_ne; exact ⟨st.1.1, Finset.mem_image.mpr ⟨st.1, st.2, rfl⟩⟩
        have hret_w : M_Z.run M_Z.root w = M_Z.root := by
          have h1 := congrArg Prod.snd (hw (ψ ⟨py₀, hpy₀⟩))
          rw [hM_snd] at h1
          exact h1.trans (hB₀_mem (ψ.permCongr g (ψ ⟨py₀, hpy₀⟩)))
        obtain ⟨y, hy⟩ := parsedDFA_parse_of_rootZ hY.2 hφ hZ.2 w hret_w
        refine ⟨y, fun py => ?_⟩
        have h1 := hw (ψ py)
        rw [show (ψ py).1 = (py.1, M_Z.root) from rfl, hy, parsedDFA_run_expand hY.2 hφ hZ.2] at h1
        have h2 := congrArg Prod.fst h1
        simpa [ψ, Equiv.permCongr_apply] using h2
      · rintro ⟨y, hy⟩
        refine ⟨(y.map φ).flatten, fun st => ?_⟩
        rw [show st.1 = (st.1.1, M_Z.root) from Prod.ext rfl (hB₀_mem st),
          parsedDFA_run_expand hY.2 hφ hZ.2]
        have h1 : M_Y.run st.1.1 y = (g (ψ.symm st)).1 := hy (ψ.symm st)
        rw [h1]
        have h2 : (ψ.permCongr g st).1 = ((g (ψ.symm st)).1, M_Z.root) := by
          simp [ψ, Equiv.permCongr_apply]
        exact h2.symm
    -- Also `dfaGroup M_Y D_Y hDY ≅ dfaGroup M_Y F hF_min` via `hF_min` and `hDY`!
    have hiso_YF : PermGroupIso (dfaGroup M_Y D_Y hDY) (dfaGroup M_Y F hF_min) := by
      obtain ⟨yF, hyF⟩ := hF_min.1
      obtain ⟨yD, hyD⟩ := hDY.1
      have hcard_eq : F.card = D_Y.card := by rw [hF_card, hDY_card]
      have hinj1 : Set.InjOn (fun p => M_Y.run p yF) D_Y := (isMinImage_image_and_injOn M_Y hDY yF).2
      have hinj2 : Set.InjOn (fun p => M_Y.run p yD) F := (isMinImage_image_and_injOn M_Y hF_min yD).2
      have heq1 : dfaImage M_Y D_Y yF = F := Finset.eq_of_subset_of_card_le
        (fun p hp => by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp; rw [← hyF]; exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
        (by rw [dfaImage, Finset.card_image_of_injOn hinj1, hcard_eq])
      have heq2 : dfaImage M_Y F yD = D_Y := Finset.eq_of_subset_of_card_le
        (fun p hp => by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp; rw [← hyD]; exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
        (by rw [dfaImage, Finset.card_image_of_injOn hinj2, hcard_eq])
      let σ : Perm {p // p ∈ D_Y} :=
        Equiv.ofBijective (fun x => ⟨M_Y.run x.1 (yF ++ yD), by
          have hmem : M_Y.run (M_Y.run x.1 yF) yD ∈ dfaImage M_Y F yD :=
            Finset.mem_image.mpr ⟨M_Y.run x.1 yF, heq1 ▸ Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩, rfl⟩
          rw [CompleteDFA.run_append]
          exact heq2 ▸ hmem⟩)
          (Finite.injective_iff_bijective.mp fun x₁ x₂ he => by
            have h : M_Y.run x₁.1 (yF ++ yD) = M_Y.run x₂.1 (yF ++ yD) := congrArg Subtype.val he
            rw [CompleteDFA.run_append, CompleteDFA.run_append] at h
            exact Subtype.ext (hinj1 x₁.2 x₂.2 (hinj2 (heq1 ▸ Finset.mem_image.mpr ⟨x₁.1, x₁.2, rfl⟩)
              (heq1 ▸ Finset.mem_image.mpr ⟨x₂.1, x₂.2, rfl⟩) h)))
      obtain ⟨y_inv, hy_inv⟩ := (dfaGroup M_Y D_Y hDY).inv_mem (show σ ∈ dfaGroup M_Y D_Y hDY from ⟨yF ++ yD, fun _ => rfl⟩)
      let y_back := yD ++ y_inv
      have hback : ∀ x : {p // p ∈ D_Y}, M_Y.run (M_Y.run x.1 yF) y_back = x.1 := fun x => by
        dsimp only [y_back]
        rw [CompleteDFA.run_append]
        have h1 : M_Y.run (M_Y.run x.1 yF) yD = (σ x).1 :=
          (CompleteDFA.run_append M_Y x.1 yF yD).symm
        rw [h1]
        exact (hy_inv (σ x)).trans (congrArg Subtype.val (Equiv.symm_apply_apply σ x))
      let φe : {p // p ∈ D_Y} ≃ {p // p ∈ F} :=
        Equiv.ofBijective (fun x => ⟨M_Y.run x.1 yF, heq1 ▸ Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩)
          ⟨fun x₁ x₂ he => Subtype.ext (hinj1 x₁.2 x₂.2 (congrArg Subtype.val he)),
           fun y => by
             have hy : y.1 ∈ dfaImage M_Y D_Y yF := heq1.symm ▸ y.2
             obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
             exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
      refine ⟨φe, fun g => ⟨?_, ?_⟩⟩
      · rintro ⟨w, hw⟩
        refine ⟨yF ++ w ++ y_back, fun x => ?_⟩
        simp only [CompleteDFA.run_append]
        have h1 : M_Y.run (φe x).1 w = (φe.permCongr g (φe x)).1 := hw (φe x)
        have h2 : M_Y.run (M_Y.run x.1 yF) w = M_Y.run (g x).1 yF := by
          change M_Y.run (φe x).1 w = (φe (g x)).1
          rw [h1]; congr 1; simp [Equiv.permCongr_apply]
        rw [h2]; exact hback (g x)
      · rintro ⟨w, hw⟩
        refine ⟨y_back ++ w ++ yF, fun y => ?_⟩
        simp only [CompleteDFA.run_append]
        have h2 : M_Y.run y.1 y_back = (φe.symm y).1 := by
          have := hback (φe.symm y)
          have happly : M_Y.run (φe.symm y).1 yF = y.1 :=
            congrArg Subtype.val (φe.apply_symm_apply y)
          rwa [happly] at this
        rw [h2, hw (φe.symm y)]
        have h3 : M_Y.run (g (φe.symm y)).1 yF = (φe (g (φe.symm y))).1 := rfl
        rw [h3]; simp [Equiv.permCongr_apply]
    -- Compose `hiso_YF`, `hiso_FD₂`, and `hiso_DD₂.symm`!
    obtain ⟨e1, he1⟩ := hiso_YF
    obtain ⟨e2, he2⟩ := hiso_FD₂
    obtain ⟨e3, he3⟩ := hiso_DD₂
    refine ⟨hDZ_card1, hDY_card, (e1.trans e2).trans e3.symm, fun g => ?_⟩
    have hcomp : ((e1.trans e2).trans e3.symm).permCongr g =
        e3.symm.permCongr (e2.permCongr (e1.permCongr g)) := by
      apply Equiv.Perm.ext; intro x; simp [Equiv.permCongr_apply]
    have hcancel : e3.permCongr (e3.symm.permCongr (e2.permCongr (e1.permCongr g))) =
        e2.permCongr (e1.permCongr g) := by
      apply Equiv.Perm.ext; intro x; simp [Equiv.permCongr_apply]
    rw [hcomp, ← he3 (e3.symm.permCongr (e2.permCongr (e1.permCongr g))), hcancel, he2, he1]
  · -- Case 2: `B₀` is a singleton, so `d(Z) = d(X)` and `d(Y) = 1`!
    right
    have hB₀_not_nt : ¬ B₀.Nontrivial := fun hnt => by
      obtain ⟨g, hg, hnot⟩ := hprim₂.2 B₀ hnt hB₀_univ
      exact hnot (hB₀_block g hg)
    obtain ⟨st₀, hst₀⟩ := hB₀_ne
    have hB₀_sing : B₀ = {st₀} := by
      ext st; simp only [Set.mem_singleton_iff]
      exact ⟨fun h => by_contra fun hne => hB₀_not_nt ⟨st, h, st₀, hst₀, hne⟩, fun h => h ▸ hst₀⟩
    -- Every fiber of `Prod.snd` on `D₂` has size 1 (by transitivity of `dfaGroup M D₂`!).
    have hinj_snd : Set.InjOn (Prod.snd : PrefixState Y × PrefixState (Set.range φ) → PrefixState (Set.range φ)) (D₂ : Set _) := by
      intro a ha b hb hab
      obtain ⟨g, hg, hga⟩ := hprim₂.1 ⟨a, ha⟩ st₀
      obtain ⟨wg, hwg⟩ := hg
      have hgb : g ⟨b, hb⟩ ∈ B₀ := by
        have h1 := congrArg Prod.snd (hwg ⟨b, hb⟩)
        have h2 := congrArg Prod.snd (hwg ⟨a, ha⟩)
        rw [hga] at h2
        rw [hM_snd, ← hab, ← hM_snd] at h1
        exact h1.symm.trans (h2.trans hst₀)
      have hgb_eq : g ⟨b, hb⟩ = st₀ := Set.mem_singleton_iff.mp (hB₀_sing ▸ hgb)
      exact congrArg Subtype.val (g.injective (hga.trans hgb_eq.symm))
    have hDZ_card : D_Z.card = D.card := by
      rw [← hDZ₂_card, ← hD₂_snd, Finset.card_image_of_injOn hinj_snd, hD₂_card]
    -- Show `d(Y) = 1`: run `w_Y` (expanded) then `w₁` then a word returning `M_Z.run rootZ w₁` to `rootZ`!
    obtain ⟨w_Y, hw_Y⟩ := hDY.1
    obtain ⟨N_Z, hNZ⟩ := prefixDFA_eventuallyReturns hZ
    obtain ⟨a₀⟩ := ‹Nonempty α›
    obtain ⟨t_ret, _, _, ht_ret⟩ := hNZ (M_Z.run M_Z.root w₁) (List.replicate N_Z a₀) (by simp)
    have hret_full : M_Z.run M_Z.root (w₁ ++ t_ret) = M_Z.root := by
      rw [CompleteDFA.run_append, ht_ret]
    obtain ⟨y_eq, hy_eq⟩ := parsedDFA_parse_of_rootZ hY.2 hφ hZ.2 (w₁ ++ t_ret) hret_full
    have hDY_card1 : D_Y.card = 1 := by
      have hcoll : ∀ p₁ p₂ : PrefixState Y, M_Y.run p₁ (w_Y ++ y_eq) = M_Y.run p₂ (w_Y ++ y_eq) :=
        fun p₁ p₂ => by
          have hpair : ∀ p : PrefixState Y,
              M.run (p, M_Z.root) ((w_Y.map φ).flatten ++ w₁) ∈ D₂ ∧
              (M.run (p, M_Z.root) ((w_Y.map φ).flatten ++ w₁)).2 = M_Z.run M_Z.root w₁ :=
            fun p => ⟨by rw [CompleteDFA.run_append, hD₂_eq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
              by rw [CompleteDFA.run_append, parsedDFA_run_expand hY.2 hφ hZ.2, hM_snd]⟩
          have h1 := hpair p₁
          have h2 := hpair p₂
          have heq_st := hinj_snd h1.1 h2.1 (h1.2.trans h2.2.symm)
          have h3 := congrArg (fun st => (M.run st t_ret).1) heq_st
          rw [← CompleteDFA.run_append, ← CompleteDFA.run_append,
            show (w_Y.map φ).flatten ++ w₁ ++ t_ret = (w_Y.map φ).flatten ++ (w₁ ++ t_ret) from List.append_assoc _ _ _,
            hy_eq, ← List.flatten_append, ← List.map_append,
            parsedDFA_run_expand hY.2 hφ hZ.2, parsedDFA_run_expand hY.2 hφ hZ.2] at h3
          exact h3
      have hle1 : (dfaImage M_Y Finset.univ (w_Y ++ y_eq)).card ≤ 1 :=
        Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => by
          obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hq₁
          obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hq₂
          exact hcoll p₁ p₂
      have hpos : 0 < D_Y.card := Finset.card_pos.mpr ⟨M_Y.run M_Y.root w_Y,
        hw_Y ▸ Finset.mem_image.mpr ⟨M_Y.root, Finset.mem_univ _, rfl⟩⟩
      exact le_antisymm ((hDY.2 (w_Y ++ y_eq)).trans hle1) hpos
    exact ⟨hDY_card1, hDZ_card⟩

/-! ### Part 4: Quotient to minimal DFA and general indecomposability criterion (§13) -/

/-- If `M₁` is accessible and eventually returning, `M₂` is accessible and minimal, and they
recognize the exact same root language, then there is a surjective DFA morphism `ψ : M₁ → M₂`
preserving residual root languages, `d(M₁) = d(M₂)`, and `dfaGroup M₁ ≅ dfaGroup M₂`. -/
theorem minimal_dfa_quot_of_same_lang {α Q₁ Q₂ : Type*}
    [Nonempty α] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : CompleteDFA α Q₁) (M₂ : CompleteDFA α Q₂)
    (hacc₁ : IsAccessible M₁) (hret₁ : EventuallyReturns M₁)
    (hmin₂ : IsMinimalDFA M₂)
    (hsame : ∀ w : List α, M₁.run M₁.root w = M₁.root ↔ M₂.run M₂.root w = M₂.root)
    {D₁ : Finset Q₁} (hD₁ : IsMinImage M₁ D₁) :
    ∃ (ψ : DFAMorphism M₁ M₂),
      Function.Surjective ψ.toFun ∧
      (∀ q u, M₁.run q u = M₁.root ↔ M₂.run (ψ.toFun q) u = M₂.root) ∧
      Set.InjOn ψ.toFun D₁ ∧
      ∃ (hD₂ : IsMinImage M₂ (D₁.image ψ.toFun)),
        PermGroupIso (dfaGroup M₁ D₁ hD₁) (dfaGroup M₂ (D₁.image ψ.toFun) hD₂) := by
  let ψfun : Q₁ → Q₂ := fun q => M₂.run M₂.root (Classical.choose (hacc₁ q))
  have hres : ∀ q u, M₁.run q u = M₁.root ↔ M₂.run (ψfun q) u = M₂.root := fun q u => by
    have hq := Classical.choose_spec (hacc₁ q)
    conv_lhs => rw [← hq, ← CompleteDFA.run_append, hsame, CompleteDFA.run_append]
  let ψ : DFAMorphism M₁ M₂ :=
    { toFun := ψfun
      map_root := hmin₂.2 _ _ fun u => by rw [← hres M₁.root u, hsame]
      map_step := fun q a => hmin₂.2 _ _ fun u => by
        rw [← hres (M₁.step q a) u]
        change M₁.run q (a :: u) = M₁.root ↔ M₂.run (ψfun q) (a :: u) = M₂.root
        exact hres q (a :: u) }
  have hsurj : Function.Surjective ψ.toFun := fun y => by
    obtain ⟨w, hw⟩ := hmin₂.1 y
    refine ⟨M₁.run M₁.root w, ?_⟩
    rw [ψ.map_run, ψ.map_root, hw]
  have himg_eq : ∀ w : List α, (dfaImage M₁ Finset.univ w).image ψ.toFun =
      dfaImage M₂ Finset.univ w := fun w => by
    ext y; simp only [Finset.mem_image, dfaImage, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨ψ.toFun x, (ψ.map_run x w).symm⟩
    · rintro ⟨y₀, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj y₀
      exact ⟨M₁.run x w, ⟨x, rfl⟩, ψ.map_run x w⟩
  have hex_ret : ∀ q : Q₁, ∃ u : List α, M₁.run q u = M₁.root := fun q => by
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨N, hN⟩ := hret₁
    obtain ⟨v, _, _, hv⟩ := hN q (List.replicate N a) (by simp)
    exact ⟨v, hv⟩
  have hcollapse : ∀ (w : List α) (q₁ q₂ : Q₁),
      q₁ ∈ dfaImage M₁ Finset.univ w → q₂ ∈ dfaImage M₁ Finset.univ w →
      q₁ ≠ q₂ → ψ.toFun q₁ = ψ.toFun q₂ →
      ∃ u : List α,
        (dfaImage M₁ Finset.univ (w ++ u)).card < (dfaImage M₁ Finset.univ w).card ∧
        (dfaImage M₂ Finset.univ (w ++ u)).card ≤ (dfaImage M₂ Finset.univ w).card := by
    intro w q₁ q₂ hq₁ hq₂ hne hψeq
    obtain ⟨u, hu⟩ := hex_ret q₁
    have hu₂ : M₁.run q₂ u = M₁.root := by
      rw [hres q₂ u, show ψfun q₂ = ψfun q₁ from hψeq.symm, ← hres q₁ u, hu]
    refine ⟨u, ?_, ?_⟩
    · rw [dfaImage_append]
      have hsub : (dfaImage M₁ Finset.univ w).image (fun q => M₁.run q u) ⊆
          ((dfaImage M₁ Finset.univ w).erase q₂).image (fun q => M₁.run q u) := by
        intro r hr
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
        by_cases hqq2 : q = q₂
        · subst hqq2
          exact Finset.mem_image.mpr ⟨q₁, Finset.mem_erase.mpr ⟨hne, hq₁⟩, hu.trans hu₂.symm⟩
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqq2, hq⟩, rfl⟩
      calc (dfaImage M₁ (dfaImage M₁ Finset.univ w) u).card
          ≤ (((dfaImage M₁ Finset.univ w).erase q₂).image (fun q => M₁.run q u)).card :=
            Finset.card_le_card hsub
        _ ≤ ((dfaImage M₁ Finset.univ w).erase q₂).card := Finset.card_image_le
        _ < (dfaImage M₁ Finset.univ w).card := Finset.card_erase_lt_of_mem hq₂
    · rw [dfaImage_append]; exact dfaImage_card_le M₂ _ u
  obtain ⟨w₀, hw₀⟩ := hD₁.1
  have hinj : Set.InjOn ψ.toFun D₁ := by
    intro q₁ hq₁ q₂ hq₂ hψeq
    by_contra hne
    obtain ⟨u, hlt, _⟩ := hcollapse w₀ q₁ q₂ (hw₀.symm ▸ hq₁) (hw₀.symm ▸ hq₂) hne hψeq
    rw [hw₀] at hlt
    exact absurd hlt (not_lt.mpr (hD₁.2 (w₀ ++ u)))
  have hcard : (D₁.image ψ.toFun).card = D₁.card := Finset.card_image_of_injOn hinj
  have hmin_bound : ∀ n : ℕ, ∀ w : List α,
      (dfaImage M₁ Finset.univ w).card = n →
      D₁.card ≤ (dfaImage M₂ Finset.univ w).card := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hwn
      by_cases hwinj : Set.InjOn ψ.toFun (dfaImage M₁ Finset.univ w)
      · rw [← himg_eq w, Finset.card_image_of_injOn hwinj]
        exact hD₁.2 w
      · unfold Set.InjOn at hwinj; push Not at hwinj
        obtain ⟨q₁, hq₁, q₂, hq₂, hψeq, hne⟩ := hwinj
        obtain ⟨u, hlt, hle₂⟩ := hcollapse w q₁ q₂ hq₁ hq₂ hne hψeq
        rw [hwn] at hlt
        exact (ih _ hlt (w ++ u) rfl).trans hle₂
  have hD₂ : IsMinImage M₂ (D₁.image ψ.toFun) :=
    ⟨⟨w₀, by rw [← himg_eq w₀, hw₀]⟩, fun w => by rw [hcard]; exact hmin_bound _ w rfl⟩
  let D₂ := D₁.image ψ.toFun
  let e : {q // q ∈ D₁} ≃ {y // y ∈ D₂} :=
    Equiv.ofBijective (fun x => ⟨ψ.toFun x.1, Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun x₁ x₂ he => Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val he)),
       fun y => by
         obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  refine ⟨ψ, hsurj, hres, hinj, hD₂, e, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    have hw₀_mem : ∀ z : Q₁, M₁.run z w₀ ∈ D₁ := fun z =>
      hw₀ ▸ Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
    let f₀ : {q // q ∈ D₁} → {q // q ∈ D₁} := fun x => ⟨M₁.run x.1 w₀, hw₀_mem x.1⟩
    have hf₀_inj : Function.Injective f₀ := by
      have hcard_eq : (dfaImage M₁ D₁ w₀).card = D₁.card :=
        le_antisymm (dfaImage_card_le M₁ D₁ w₀) (by
          have h := hD₁.2 (w₀ ++ w₀)
          rwa [dfaImage_append, hw₀] at h)
      have hinj₀ : Set.InjOn (fun q => M₁.run q w₀) (D₁ : Set Q₁) :=
        Finset.injOn_of_card_image_eq hcard_eq
      intro x₁ x₂ he
      exact Subtype.ext (hinj₀ x₁.2 x₂.2 (congrArg Subtype.val he))
    let σ₀ : Equiv.Perm {q // q ∈ D₁} := Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀_inj)
    have hσ₀_mem : σ₀ ∈ dfaGroup M₁ D₁ hD₁ := ⟨w₀, fun _ => rfl⟩
    obtain ⟨w_inv, hw_inv⟩ := (dfaGroup M₁ D₁ hD₁).inv_mem hσ₀_mem
    refine ⟨w ++ w₀ ++ w_inv, fun x => ?_⟩
    have hmem_D₁ : M₁.run x.1 (w ++ w₀) ∈ D₁ := by
      rw [CompleteDFA.run_append]; exact hw₀_mem _
    have hmem_fin : M₁.run x.1 (w ++ w₀ ++ w_inv) ∈ D₁ := by
      rw [CompleteDFA.run_append]
      exact (hw_inv ⟨M₁.run x.1 (w ++ w₀), hmem_D₁⟩).symm ▸ (σ₀⁻¹ ⟨M₁.run x.1 (w ++ w₀), hmem_D₁⟩).2
    apply hinj hmem_fin (g x).2
    have hψ_w₀ : ∀ y : {q // q ∈ D₁}, M₂.run (ψ.toFun y.1) w₀ = ψ.toFun (σ₀ y).1 := fun y =>
      (ψ.map_run y.1 w₀).symm
    have hψ_inv : ∀ y : {q // q ∈ D₁}, M₂.run (ψ.toFun y.1) w_inv = ψ.toFun (σ₀⁻¹ y).1 := fun y => by
      rw [← ψ.map_run y.1 w_inv, hw_inv y]
    rw [ψ.map_run, CompleteDFA.run_append, CompleteDFA.run_append]
    have h1 : M₂.run (ψ.toFun x.1) w = ψ.toFun (g x).1 := (hw (e x)).trans (by
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl)
    rw [h1, hψ_w₀ (g x), hψ_inv (σ₀ (g x)), Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · rintro ⟨w, hw⟩
    refine ⟨w, fun y => ?_⟩
    have := congrArg ψ.toFun (hw (e.symm y))
    rw [ψ.map_run] at this
    have h1 : ψ.toFun (e.symm y).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    rw [h1] at this
    exact this

/-- In any finite maximal prefix code `Y` containing a codeword of length `≥ 2`, there is a
proper prefix `p` of maximum length (an internal vertex of greatest depth), and for every
letter `c : β`, `p ++ [c] ∈ Y`. -/
theorem exists_max_depth_internal {β : Type*} [Nonempty β] {Y : Set (List β)}
    (hY : IsFiniteMaximalPrefixCode Y) (hnt : ∃ w ∈ Y, 2 ≤ w.length) :
    ∃ p : PrefixState Y, p.1 ≠ [] ∧ ∀ c : β, p.1 ++ [c] ∈ Y := by
  classical
  let S : Finset (List β) :=
    hY.1.toFinset.biUnion fun w => (Finset.range w.length).image fun i => w.take i
  have hS_ne : S.Nonempty := by
    obtain ⟨w, hwY, hlen⟩ := hnt
    refine ⟨w.take 1, Finset.mem_biUnion.mpr ⟨w, hY.1.mem_toFinset.mpr hwY,
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩
  obtain ⟨p, hpS, hp_max⟩ := S.exists_max_image List.length hS_ne
  obtain ⟨w, hwY, hw_img⟩ := Finset.mem_biUnion.mp hpS
  rw [hY.1.mem_toFinset] at hwY
  obtain ⟨i, hi_lt, rfl⟩ := Finset.mem_image.mp hw_img
  rw [Finset.mem_range] at hi_lt
  have hp_len_ge : 1 ≤ (w.take i).length := by
    obtain ⟨w₀, hw₀Y, hw₀_len⟩ := hnt
    have hmem1 : w₀.take 1 ∈ S := Finset.mem_biUnion.mpr ⟨w₀, hY.1.mem_toFinset.mpr hw₀Y,
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩⟩
    have := hp_max _ hmem1
    rw [List.length_take_of_le (by omega : 1 ≤ w₀.length)] at this
    exact this
  have hp_ne : w.take i ≠ [] := fun h0 => by
    have := congrArg List.length h0; simp only [List.length_nil] at this; omega
  have hp_proper : w.take i ≠ w := fun he => by
    have := congrArg List.length he; rw [List.length_take_of_le hi_lt.le] at this; omega
  refine ⟨⟨w.take i, Or.inr ⟨w, hwY, List.take_prefix i w, hp_proper⟩⟩, hp_ne, fun c => ?_⟩
  obtain ⟨u, huY, hdir⟩ := prefix_complete_dichotomy hY.2 (w.take i ++ [c])
  rcases hdir with hup | hpu
  · rcases eq_or_lt_of_le hup.length_le with hlen_eq | hlen_lt
    · obtain ⟨t, ht⟩ := hup
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht; rw [List.length_append] at this; omega)
      rw [ht0, List.append_nil] at ht; rwa [← ht]
    · exfalso
      have hlen_le : u.length ≤ (w.take i).length := by rw [List.length_append, List.length_singleton] at hlen_lt; omega
      have hup_pref : u <+: w.take i := by
        obtain ⟨t, ht⟩ := hup
        refine ⟨(w.take i).drop u.length, List.ext_getElem (by rw [List.length_append, List.length_drop]; omega) fun j hj1 hj2 => ?_⟩
        by_cases hju : j < u.length
        · rw [List.getElem_append_left hju]
          have := congrArg (fun z : List β => z[j]?) ht
          rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
              List.getElem?_eq_getElem (by rw [List.length_append]; omega)] at this
          have h2 := Option.some.inj this
          rw [List.getElem_append_left hju, List.getElem_append_left hj2] at h2; exact h2
        · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
      have heq := hY.2.1.2 u huY w hwY (hup_pref.trans (List.take_prefix i w))
      have hlen_uw := congrArg List.length heq
      have hle_i := hup_pref.length_le
      rw [List.length_take_of_le hi_lt.le] at hle_i; omega
  · rcases eq_or_lt_of_le hpu.length_le with hlen_eq | hlen_lt
    · obtain ⟨t, ht⟩ := hpu
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht; rw [List.length_append] at this; omega)
      rw [ht0, List.append_nil] at ht; rwa [ht]
    · exfalso
      have hmem : w.take i ++ [c] ∈ S := Finset.mem_biUnion.mpr ⟨u, hY.1.mem_toFinset.mpr huY,
        Finset.mem_image.mpr ⟨(w.take i ++ [c]).length, Finset.mem_range.mpr hlen_lt, by
          obtain ⟨t, ht⟩ := hpu; rw [← ht, List.take_left]⟩⟩
      have hle := hp_max _ hmem
      rw [List.length_append, List.length_singleton] at hle; omega

/-- General indecomposability criterion (§13) for a binary complete minimal DFA `M` whose
minimal-image group is primitive, using the exact invariants verified for `simple`, `symm`,
and all `expandedDFA hk hq` (`k ≥ 3` odd, `q = 2^s ≥ 2`). -/
theorem indecomposable_of_witness {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA (Fin 2) Q)
    (hmin : IsMinimalDFA M) (hret : EventuallyReturns M)
    {D : Finset Q} (hD : IsMinImage M D)
    (hprim : IsPrimitivePerm (dfaGroup M D hD))
    {q : ℕ} (hq : 1 ≤ q) (h2q_lt : 2 * q < D.card)
    (ha_ord : M.run M.root (List.replicate (4 * D.card) 0) = M.root ∧
      ∀ i, 0 < i → i < 4 * D.card → M.run M.root (List.replicate i 0) ≠ M.root)
    (hb_ord : M.run M.root (List.replicate (2 * D.card) 1) = M.root ∧
      ∀ i, 0 < i → i < 2 * D.card → M.run M.root (List.replicate i 1) ≠ M.root)
    (h_v : ∃ v : List (Fin 2), M.run M.root v = M.root ∧
      M.run M.root (List.replicate (2 * q) 1 ++ v) = M.root)
    (h_no_2d_ret : ∀ st : Q, st ≠ M.root →
      ∃ t : ℕ, 0 < t ∧ t < 2 * D.card ∧ M.run st (List.replicate t 1) = M.root)
    (h_a_ret : ∀ st : Q, M.step st 1 = M.root →
      ∀ t : ℕ, 0 < t → M.run st (List.replicate t 0) = M.root →
      (∀ j, 0 < j → j < t → M.run st (List.replicate j 0) ≠ M.root) → Odd t) :
    IsIndecomposablePrefixCode (firstReturns M) := by
  classical
  let X : Set (List (Fin 2)) := firstReturns M
  have hX_prop := firstReturns_isFiniteMaximalPrefixCode M hret
  refine ⟨hX_prop.1, ?_⟩
  rintro ⟨β, hβ_fin, Y, φ, hφ_inj, hY_fmp, hY_use, hZ_fmp, hX_eq, hY_nt, hZ_nt⟩
  -- `β` is nonempty (since `Y` has a codeword of length ≥ 2).
  have hβ_ne : Nonempty β := by
    obtain ⟨w, _, hw_len⟩ := hY_nt
    cases w with
    | nil => simp at hw_len
    | cons c _ => exact ⟨c⟩
  have : Finite (PrefixState Y) := PrefixState.finite hY_fmp.1
  have : Finite (PrefixState (Set.range φ)) := PrefixState.finite hZ_fmp.1
  let _ : Fintype (PrefixState Y) := Fintype.ofFinite (PrefixState Y)
  let _ : Fintype (PrefixState (Set.range φ)) := Fintype.ofFinite (PrefixState (Set.range φ))
  let M_Y := prefixDFA Y hY_fmp.2
  let M_Z := prefixDFA (Set.range φ) hZ_fmp.2
  let M_p := parsedDFA hY_fmp.2 hφ_inj hZ_fmp.2
  have hretY := prefixDFA_eventuallyReturns hY_fmp
  have hretZ := prefixDFA_eventuallyReturns hZ_fmp
  have hacc_p := parsedDFA_isAccessible hY_fmp.2 hφ_inj hZ_fmp.2
  -- Helper: `M_p` recognizes `X*` and satisfies `EventuallyReturns M_p`.
  have hparse_star : ∀ w : List (Fin 2), M_p.run M_p.root w = M_p.root ↔ InStar X w := by
    intro w; constructor
    · intro hw
      have h2 : M_Z.run M_Z.root w = M_Z.root := by
        have := (parsedDFA_proj₂ hY_fmp.2 hφ_inj hZ_fmp.2).map_run M_p.root w
        rw [hw] at this; exact this.symm
      obtain ⟨y, hy⟩ := parsedDFA_parse_of_rootZ hY_fmp.2 hφ_inj hZ_fmp.2 w h2
      rw [hy, show M_p.root = (M_Y.root, M_Z.root) from rfl,
        parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2] at hw
      have h1 : M_Y.run M_Y.root y = M_Y.root := congrArg Prod.fst hw
      have hy_star : InStar Y y := by
        have hrec := (firstReturns_isFiniteMaximalPrefixCode M_Y hretY).2.2 y
        rw [prefixDFA_firstReturns hY_fmp.2] at hrec
        exact hrec.mp h1
      obtain ⟨Ly, hLy, rfl⟩ := hy_star
      refine ⟨Ly.map (fun u => (u.map φ).flatten), fun u hu => ?_, ?_⟩
      · obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
        change (u₀.map φ).flatten ∈ firstReturns M
        rw [hX_eq]; exact ⟨u₀, hLy u₀ hu₀, rfl⟩
      · rw [hy]
        clear hy hw h1 h2 hLy
        induction Ly with
        | nil => simp
        | cons u us ih =>
          rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append,
            List.flatten_append, ih]
    · rintro ⟨Lx, hLx, rfl⟩
      change ∀ u ∈ Lx, u ∈ firstReturns M at hLx
      rw [hX_eq] at hLx
      induction Lx with
      | nil => rfl
      | cons u us ih =>
        obtain ⟨u₀, hu₀, rfl⟩ := hLx u List.mem_cons_self
        rw [List.flatten_cons, CompleteDFA.run_append,
          show M_p.root = (M_Y.root, M_Z.root) from rfl,
          parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2]
        have hu₀_ret : M_Y.run M_Y.root u₀ = M_Y.root := by
          have hrec := (firstReturns_isFiniteMaximalPrefixCode M_Y hretY).2.2 u₀
          rw [prefixDFA_firstReturns hY_fmp.2] at hrec
          exact hrec.mpr ⟨[u₀], by simpa using hu₀, by simp⟩
        rw [hu₀_ret]
        exact ih (fun x hx => hLx x (List.mem_cons_of_mem _ hx))
  have hsame : ∀ w : List (Fin 2), M_p.run M_p.root w = M_p.root ↔ M.run M.root w = M.root :=
    fun w => (hparse_star w).trans (hX_prop.2.2 w).symm
  have hret_p : EventuallyReturns M_p := by
    obtain ⟨N_Y, hNY⟩ := hretY
    obtain ⟨N_Z, hNZ⟩ := hretZ
    -- Helper: shortest nonempty prefix of length `≤ N_Z` hitting `M_Z.root` from any `pz`.
    have hfirst_Z : ∀ (pz : PrefixState (Set.range φ)) (u : List (Fin 2)),
        N_Z ≤ u.length → ∃ v : List (Fin 2), v ≠ [] ∧ v <+: u ∧ v.length ≤ N_Z ∧
          M_Z.run pz v = M_Z.root ∧
          ∀ p : List (Fin 2), p ≠ [] → p <+: v → p ≠ v → M_Z.run pz p ≠ M_Z.root := by
      intro pz u hu
      obtain ⟨v₀, hv₀_ne, hv₀_pre, hv₀_ret⟩ := hNZ pz (u.take N_Z) (by rw [List.length_take_of_le hu])
      have hex : ∃ k : ℕ, 0 < k ∧ k ≤ v₀.length ∧ M_Z.run pz (v₀.take k) = M_Z.root :=
        ⟨v₀.length, List.length_pos_of_ne_nil hv₀_ne, le_rfl, by simpa using hv₀_ret⟩
      set k := Nat.find hex with hk_def
      have hk : 0 < k ∧ k ≤ v₀.length ∧ M_Z.run pz (v₀.take k) = M_Z.root := Nat.find_spec hex
      let v := v₀.take k
      have hv_len : v.length = k := List.length_take_of_le hk.2.1
      have hv_pre_u : v <+: u := (List.take_prefix k v₀).trans (hv₀_pre.trans (List.take_prefix N_Z u))
      have hv_le : v.length ≤ N_Z := by
        have h1 : v₀.length ≤ (u.take N_Z).length := hv₀_pre.length_le
        rw [List.length_take_of_le hu] at h1; omega
      refine ⟨v, fun h0 => by have := congrArg List.length h0; rw [hv_len] at this; exact absurd this (Nat.ne_of_gt hk.1),
        hv_pre_u, hv_le, hk.2.2, fun p hp hpv hne_v hretp => ?_⟩
      have hp_lt : p.length < k := by
        have h1 := hpv.length_le
        have h2 : p.length ≠ v.length := fun he => by
          obtain ⟨s, hs⟩ := hpv
          have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hs; rw [List.length_append] at this; omega)
          rw [hs0, List.append_nil] at hs; exact hne_v hs
        omega
      have hp_eq : p = v₀.take p.length := by
        obtain ⟨s, hs⟩ := hpv
        apply List.ext_getElem (by rw [List.length_take_of_le (by omega)])
        intro i hi1 hi2
        rw [List.getElem_take]
        have := congrArg (fun z : List (Fin 2) => z[i]?) hs
        rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by rw [hv_len]; omega)] at this
        have h2 := Option.some.inj this
        rw [List.getElem_append_left hi1, List.getElem_take] at h2; exact h2
      rw [hp_eq] at hretp
      exact Nat.find_min hex hp_lt ⟨List.length_pos_of_ne_nil hp, by omega, hretp⟩
    -- From `(py, M_Z.root)` reading `n * N_Z` letters gives a prefix parsing to `n` letters of `β`.
    have hstep_n : ∀ (n : ℕ) (py : PrefixState Y) (u : List (Fin 2)),
        n * N_Z ≤ u.length →
        ∃ y_w : List β, y_w.length = n ∧ (y_w.map φ).flatten <+: u := by
      intro n
      induction n with
      | zero => intro _ _ _; exact ⟨[], rfl, List.nil_prefix⟩
      | succ n ih =>
        intro py u hu
        obtain ⟨v, hv_ne, hv_pre, hv_le, hv_ret, hv_min⟩ := hfirst_Z M_Z.root u (by nlinarith)
        have hv_Z : v ∈ Set.range φ := by
          rw [← prefixDFA_firstReturns hZ_fmp.2]; exact ⟨hv_ne, hv_ret, hv_min⟩
        obtain ⟨c, hc⟩ := hv_Z
        obtain ⟨s, hs⟩ := hv_pre
        have hs_len : n * N_Z ≤ s.length := by
          have := congrArg List.length hs; rw [List.length_append] at this; nlinarith
        obtain ⟨y_rest, hlen_r, hpre_r⟩ := ih (M_Y.step py c) s hs_len
        refine ⟨c :: y_rest, by simp [hlen_r], ?_⟩
        obtain ⟨t, ht⟩ := hpre_r
        exact ⟨t, by simp only [List.map_cons, List.flatten_cons, hc, List.append_assoc, ht, hs]⟩
    refine ⟨(N_Y + 1) * N_Z, fun ⟨py, pz⟩ w hw => ?_⟩
    obtain ⟨v₁, hv₁_ne, hv₁_pre, hv₁_le, hv₁_ret, hv₁_min⟩ := hfirst_Z pz w (by nlinarith)
    -- Reading `v₁` lands at `(py₁, M_Z.root)` (since `M_Z` hits `M_Z.root` only at the end of `v₁`).
    have hmid_root : (M_p.run (py, pz) v₁).2 = M_Z.root :=
      ((parsedDFA_proj₂ hY_fmp.2 hφ_inj hZ_fmp.2).map_run (py, pz) v₁).trans hv₁_ret
    set py₁ := (M_p.run (py, pz) v₁).1
    have hv₁_land : M_p.run (py, pz) v₁ = (py₁, M_Z.root) := Prod.ext rfl hmid_root
    obtain ⟨s, hs⟩ := hv₁_pre
    have hs_len : N_Y * N_Z ≤ s.length := by
      have := congrArg List.length hs; rw [List.length_append] at this; nlinarith
    obtain ⟨y_w, hy_len, hy_pre⟩ := hstep_n N_Y py₁ s hs_len
    obtain ⟨y_p, hyp_ne, hyp_pre, hyp_ret⟩ := hNY py₁ y_w (by omega)
    let v_fin := v₁ ++ (y_p.map φ).flatten
    refine ⟨v_fin, fun h0 => hv₁_ne (List.append_eq_nil_iff.mp h0).1, ?_, ?_⟩
    · obtain ⟨y_t, hyt⟩ := hyp_pre
      obtain ⟨s_t, hst⟩ := hy_pre
      refine ⟨(y_t.map φ).flatten ++ s_t, ?_⟩
      change v₁ ++ (y_p.map φ).flatten ++ ((y_t.map φ).flatten ++ s_t) = w
      rw [List.append_assoc, ← List.append_assoc (y_p.map φ).flatten, ← List.flatten_append,
        ← List.map_append, hyt, hst, hs]
    · change M_p.run (py, pz) (v₁ ++ (y_p.map φ).flatten) = (M_Y.root, M_Z.root)
      rw [CompleteDFA.run_append, hv₁_land, parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2, hyp_ret]
  -- Extract minimal images of `M_p`, `M_Y`, `M_Z` and apply `minimal_dfa_quot_of_same_lang`!
  have hexMin : ∀ {γ R : Type} [Fintype R] [DecidableEq R] (N : CompleteDFA γ R),
      ∃ D₀ : Finset R, IsMinImage N D₀ := fun N => by
    have hex : ∃ n : ℕ, ∃ w, (dfaImage N Finset.univ w).card = n := ⟨_, [], rfl⟩
    obtain ⟨w, hw⟩ := Nat.find_spec hex
    exact ⟨dfaImage N Finset.univ w, ⟨w, rfl⟩, fun u => by rw [hw]; exact Nat.find_min' hex ⟨u, rfl⟩⟩
  obtain ⟨D_p, hDp⟩ := hexMin M_p
  obtain ⟨D_Y, hDY⟩ := hexMin M_Y
  obtain ⟨D_Z, hDZ⟩ := hexMin M_Z
  obtain ⟨ψ, hψ_surj, hψ_res, hψ_inj, hD_ψ, hiso_pM⟩ :=
    minimal_dfa_quot_of_same_lang M_p M hacc_p hret_p hmin hsame hDp
  -- `D_p.card = D.card` and `dfaGroup M_p D_p ≅ dfaGroup M D`, so `dfaGroup M_p D_p` is primitive!
  have hmin_card : ∀ {D₁ D₂ : Finset Q}, IsMinImage M D₁ → IsMinImage M D₂ → D₁.card = D₂.card :=
    fun h1 h2 => by
      obtain ⟨w₁, hw₁⟩ := h1.1
      obtain ⟨w₂, hw₂⟩ := h2.1
      exact le_antisymm (hw₂ ▸ h1.2 w₂) (hw₁ ▸ h2.2 w₁)
  have hDp_card : D_p.card = D.card :=
    (Finset.card_image_of_injOn hψ_inj).symm.trans (hmin_card hD_ψ hD)
  have hprim_p : IsPrimitivePerm (dfaGroup M_p D_p hDp) := by
    have hiso_ψD : PermGroupIso (dfaGroup M (D_p.image ψ.toFun) hD_ψ) (dfaGroup M D hD) := by
      let D₁ := D_p.image ψ.toFun
      obtain ⟨w₁, hw₁⟩ := hD_ψ.1
      obtain ⟨w₂, hw₂⟩ := hD.1
      have hcard_eq : D₁.card = D.card := hmin_card hD_ψ hD
      have hmaps12 : ∀ x : {q // q ∈ D₁}, M.run x.1 w₂ ∈ D := fun x =>
        hw₂ ▸ Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩
      have hmaps21 : ∀ y : {q // q ∈ D}, M.run y.1 w₁ ∈ D₁ := fun y => by
        show M.run y.1 w₁ ∈ D_p.image ψ.toFun
        rw [← hw₁]; exact Finset.mem_image.mpr ⟨y.1, Finset.mem_univ _, rfl⟩
      have hinj12 : Set.InjOn (fun q => M.run q w₂) (D₁ : Set Q) :=
        (isMinImage_image_and_injOn M hD_ψ w₂).2
      have hinj21 : Set.InjOn (fun q => M.run q w₁) (D : Set Q) :=
        (isMinImage_image_and_injOn M hD w₁).2
      let φ12 : {q // q ∈ D₁} ≃ {y // y ∈ D} :=
        Equiv.ofBijective (fun x => ⟨M.run x.1 w₂, hmaps12 x⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun x₁ x₂ he => Subtype.ext (hinj12 x₁.2 x₂.2 (congrArg Subtype.val he)),
             by simp [hcard_eq]⟩)
      let σ₁ : Equiv.Perm {q // q ∈ D₁} :=
        Equiv.ofBijective (fun x => ⟨M.run (M.run x.1 w₂) w₁, hmaps21 ⟨_, hmaps12 x⟩⟩)
          ((Finite.injective_iff_bijective).mp fun x₁ x₂ he =>
            Subtype.ext (hinj12 x₁.2 x₂.2 (hinj21 (hmaps12 x₁) (hmaps12 x₂) (congrArg Subtype.val he))))
      have hσ₁_mem : σ₁ ∈ dfaGroup M D₁ hD_ψ := ⟨w₂ ++ w₁, fun x => CompleteDFA.run_append M x.1 w₂ w₁⟩
      obtain ⟨w_inv, hw_inv⟩ := (dfaGroup M D₁ hD_ψ).inv_mem hσ₁_mem
      let w_back := w₁ ++ w_inv
      have hback : ∀ x : {q // q ∈ D₁}, M.run (M.run x.1 w₂) w_back = x.1 := fun x => by
        dsimp only [w_back]; rw [CompleteDFA.run_append]
        exact (hw_inv (σ₁ x)).trans (congrArg Subtype.val (Equiv.symm_apply_apply σ₁ x))
      refine ⟨φ12, fun g => ⟨?_, ?_⟩⟩
      · rintro ⟨w, hw⟩
        refine ⟨w₂ ++ w ++ w_back, fun x => ?_⟩
        rw [List.append_assoc, CompleteDFA.run_append, CompleteDFA.run_append]
        have h1 : M.run (φ12 x).1 w = (φ12 (g x)).1 := (hw (φ12 x)).trans (by simp [Equiv.permCongr_apply])
        have h2 : M.run x.1 w₂ = (φ12 x).1 := rfl
        rw [h2, h1]; exact hback (g x)
      · rintro ⟨w, hw⟩
        refine ⟨w_back ++ w ++ w₂, fun y => ?_⟩
        rw [CompleteDFA.run_append, CompleteDFA.run_append]
        have h2 : M.run y.1 w_back = (φ12.symm y).1 := by
          have := hback (φ12.symm y)
          have ha : M.run (φ12.symm y).1 w₂ = y.1 := congrArg Subtype.val (φ12.apply_symm_apply y)
          rwa [ha] at this
        rw [h2, hw (φ12.symm y)]; rfl
    obtain ⟨e₁, he₁⟩ := hiso_pM
    obtain ⟨e₂, he₂⟩ := hiso_ψD
    let e := e₁.trans e₂
    have he : ∀ g : Equiv.Perm {q // q ∈ D_p}, e.permCongr g ∈ dfaGroup M D hD ↔ g ∈ dfaGroup M_p D_p hDp :=
      fun g => by
        rw [show e.permCongr g = e₂.permCongr (e₁.permCongr g) by ext x; simp [e, Equiv.permCongr_apply]]
        rw [he₂, he₁]
    refine ⟨fun x y => ?_, fun B hBnt hBne => ?_⟩
    · obtain ⟨g, hg, hgx⟩ := hprim.1 (e x) (e y)
      refine ⟨e.symm.permCongr g, (he _).mp (by
        have : e.permCongr (e.symm.permCongr g) = g := by ext z; simp [Equiv.permCongr_apply]
        rwa [this]), by simp [Equiv.permCongr_apply, hgx]⟩
    · have hB'nt : (e '' B).Nontrivial := hBnt.image e.injective
      have hB'ne : e '' B ≠ Set.univ := fun hu => hBne (by
        ext y; simp; obtain ⟨x, hx, hxe⟩ := hu ▸ Set.mem_univ (e y)
        rwa [e.injective hxe] at hx)
      obtain ⟨g, hg, hnot⟩ := hprim.2 (e '' B) hB'nt hB'ne
      refine ⟨e.symm.permCongr g, (he _).mp (by
        have : e.permCongr (e.symm.permCongr g) = g := by ext z; simp [Equiv.permCongr_apply]
        rwa [this]), fun hdisj => hnot ?_⟩
      rcases hdisj with hfix | hdis
      · left; ext z; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          have : (e.symm.permCongr g) x ∈ B := hfix ▸ ⟨x, hx, rfl⟩
          exact ⟨_, this, by simp [Equiv.permCongr_apply]⟩
        · rintro ⟨x, hx, rfl⟩
          have : (e.symm.permCongr g)⁻¹ x ∈ B := by
            have := hfix.symm ▸ hx
            obtain ⟨y, hy, hyx⟩ := this
            rwa [← hyx, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          exact ⟨e ((e.symm.permCongr g)⁻¹ x), ⟨_, this, rfl⟩, by
            have hinv : (e.symm.permCongr g)⁻¹ = e.symm.permCongr g⁻¹ :=
              (map_inv e.symm.permCongrHom g).symm
            rw [hinv, Equiv.permCongr_apply, Equiv.apply_symm_apply, Equiv.symm_symm]
            exact by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
      · right; rw [Set.disjoint_left] at hdis ⊢
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hye⟩
        have heq : (e.symm.permCongr g) x = y := e.injective (by simpa [Equiv.permCongr_apply] using hye.symm)
        exact hdis ⟨x, hx, heq⟩ hy
  have hM_root_p : M_p.root = (M_Y.root, M_Z.root) := rfl
  -- Helper: order of a letter `a` in any finite maximal prefix code `W`.
  have hletter_ord : ∀ {γ : Type} [Nonempty γ] {W : Set (List γ)}
      [Fintype (PrefixState W)] [DecidableEq (PrefixState W)]
      (hW : IsFiniteMaximalPrefixCode W) (c : γ),
      ∃ m : ℕ, 0 < m ∧ List.replicate m c ∈ W ∧
      (∀ j, 0 < j → j < m → (prefixDFA W hW.2).run (prefixDFA W hW.2).root (List.replicate j c) ≠
        (prefixDFA W hW.2).root) ∧
      (∀ {DW : Finset (PrefixState W)}, IsMinImage (prefixDFA W hW.2) DW → DW.card ≤ m) := by
    intro γ _ W _ _ hW c
    obtain ⟨NW, hNW⟩ := prefixDFA_eventuallyReturns hW
    obtain ⟨v, hv_ne, hv_pre, hv_ret⟩ := hNW (prefixDFA W hW.2).root (List.replicate NW c) (by simp)
    have hv_le : v.length ≤ NW := by have h := hv_pre.length_le; simpa using h
    have hv_rep : v = List.replicate v.length c := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      obtain ⟨s, hs⟩ := hv_pre
      have h := congrArg (fun z : List γ => z[i]?) hs
      rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
          List.getElem?_eq_getElem (by simp; omega)] at h
      have := Option.some.inj h
      rw [List.getElem_append_left hi1, List.getElem_replicate] at this
      simpa [List.getElem_replicate] using this
    have hex : ∃ m : ℕ, 0 < m ∧ (prefixDFA W hW.2).run (prefixDFA W hW.2).root (List.replicate m c) =
        (prefixDFA W hW.2).root :=
      ⟨v.length, List.length_pos_of_ne_nil hv_ne, hv_rep ▸ hv_ret⟩
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    have hm_min : ∀ j, 0 < j → j < m →
        (prefixDFA W hW.2).run (prefixDFA W hW.2).root (List.replicate j c) ≠
          (prefixDFA W hW.2).root := fun j hj0 hjm hret_j =>
      Nat.find_min hex hjm ⟨hj0, hret_j⟩
    have hm_W : List.replicate m c ∈ W := by
      rw [← prefixDFA_firstReturns hW.2]
      refine ⟨by intro h0; have := congrArg List.length h0; simp at this; omega, hm.2, ?_⟩
      intro u hu huv hne_u hru
      have hu_len : u.length < m := by
        have h1 := huv.length_le
        have h2 : u.length ≠ m := fun he => by
          obtain ⟨s, hs⟩ := huv
          have hs0 : s.length = 0 := by have := congrArg List.length hs; simp at this; omega
          rw [List.eq_nil_of_length_eq_zero hs0, List.append_nil] at hs; exact hne_u hs
        simp at h1; omega
      have hu_rep : u = List.replicate u.length c := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        obtain ⟨s, hs⟩ := huv
        have h := congrArg (fun z : List γ => z[i]?) hs
        rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by simp; omega)] at h
        have := Option.some.inj h
        rw [List.getElem_append_left hi1, List.getElem_replicate] at this
        simpa [List.getElem_replicate] using this
      rw [hu_rep] at hru
      exact hm_min u.length (List.length_pos_of_ne_nil hu) hu_len hru
    refine ⟨m, hm.1, hm_W, hm_min, fun hDW => ?_⟩
    let cycSet := (Finset.range m).image fun j =>
      (prefixDFA W hW.2).run (prefixDFA W hW.2).root (List.replicate j c)
    have himg_sub : dfaImage (prefixDFA W hW.2) Finset.univ (List.replicate NW c) ⊆ cycSet := by
      intro st hst
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hst
      obtain ⟨vp, hvp_ne, hvp_pre, hvp_ret⟩ := hNW p (List.replicate NW c) (by simp)
      obtain ⟨sp, hsp⟩ := hvp_pre
      have hsp_len : sp.length = NW - vp.length := by
        have := congrArg List.length hsp; simp at this; omega
      have hsp_rep : sp = List.replicate sp.length c := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have h := congrArg (fun z : List γ => z[vp.length + i]?) hsp
        rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)] at h
        have hval := Option.some.inj h
        rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_replicate] at hval
        simpa [List.getElem_replicate, Nat.add_sub_cancel_left] using hval
      have hstep_sp : (prefixDFA W hW.2).run p (List.replicate NW c) =
          (prefixDFA W hW.2).run (prefixDFA W hW.2).root sp := by
        rw [← hsp, CompleteDFA.run_append, hvp_ret]
      rw [hstep_sp, hsp_rep]
      have hmod : ∀ q' r', (prefixDFA W hW.2).run (prefixDFA W hW.2).root
          (List.replicate (m * q' + r') c) =
          (prefixDFA W hW.2).run (prefixDFA W hW.2).root (List.replicate r' c) := fun q' r' => by
        induction q' with
        | zero => simp
        | succ q' ih =>
          rw [show m * (q' + 1) + r' = m + (m * q' + r') by ring, List.replicate_add,
            CompleteDFA.run_append, hm.2, ih]
      have hrun_mod : (prefixDFA W hW.2).run (prefixDFA W hW.2).root (List.replicate sp.length c) =
          (prefixDFA W hW.2).run (prefixDFA W hW.2).root (List.replicate (sp.length % m) c) := by
        conv_lhs => rw [← Nat.div_add_mod sp.length m]
        exact hmod (sp.length / m) (sp.length % m)
      rw [hrun_mod]
      exact Finset.mem_image.mpr ⟨sp.length % m, Finset.mem_range.mpr (Nat.mod_lt _ hm.1), rfl⟩
    calc _ ≤ (dfaImage (prefixDFA W hW.2) Finset.univ (List.replicate NW c)).card := hDW.2 _
      _ ≤ cycSet.card := Finset.card_le_card himg_sub
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m
  -- Find orders `r, s` of `1, 0` in `Z`, and their letters `cb, ca : β`.
  obtain ⟨r, hr_pos, hr_Z, hr_min, hDZ_le_r⟩ := hletter_ord hZ_fmp 1
  obtain ⟨s, hs_pos, hs_Z, hs_min, _⟩ := hletter_ord hZ_fmp 0
  obtain ⟨cb, hcb⟩ := hr_Z
  obtain ⟨ca, hca⟩ := hs_Z
  obtain ⟨r_Y, hrY_pos, hrY_Y, hrY_min, hDY_le_rY⟩ := hletter_ord hY_fmp cb
  obtain ⟨s_Y, hsY_pos, hsY_Y, hsY_min, hDY_le_sY⟩ := hletter_ord hY_fmp ca
  have hrep_flat : ∀ (c : β) (m n : ℕ), φ c = List.replicate m 1 →
      ((List.replicate n c).map φ).flatten = List.replicate (n * m) 1 := fun c m n hφc => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.map_cons, List.flatten_cons, hφc, ih, Nat.succ_mul,
        Nat.add_comm (k * m) m, List.replicate_add]
  have hrep_flat0 : ∀ (c : β) (m n : ℕ), φ c = List.replicate m 0 →
      ((List.replicate n c).map φ).flatten = List.replicate (n * m) 0 := fun c m n hφc => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.map_cons, List.flatten_cons, hφc, ih, Nat.succ_mul,
        Nat.add_comm (k * m) m, List.replicate_add]
  -- Show `r_Y * r = 2 * D.card` and `s_Y * s = 4 * D.card`!
  have hmul_b : r_Y * r = 2 * D.card := by
    have hrep_map := hrep_flat cb r r_Y hcb
    have hret_prod : M.run M.root (List.replicate (r_Y * r) 1) = M.root := by
      rw [← hsame, ← hrep_map, hM_root_p, parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2]
      have : M_Y.run M_Y.root (List.replicate r_Y cb) = M_Y.root := by
        have := (prefixDFA_firstReturns hY_fmp.2).symm ▸ hrY_Y; exact this.2.1
      rw [this]
    have hmin_prod : ∀ i, 0 < i → i < r_Y * r → M.run M.root (List.replicate i 1) ≠ M.root := by
      intro i hi0 hilt hreti
      rw [← hsame] at hreti
      have hz_ret : M_Z.run M_Z.root (List.replicate i 1) = M_Z.root := by
        have := (parsedDFA_proj₂ hY_fmp.2 hφ_inj hZ_fmp.2).map_run M_p.root (List.replicate i 1)
        rw [hreti] at this; exact this.symm
      have hdvd : r ∣ i := by
        have hmod_ret : ∀ q' r', M_Z.run M_Z.root (List.replicate (r * q' + r') 1) =
            M_Z.run M_Z.root (List.replicate r' 1) := fun q' r' => by
          induction q' with
          | zero => simp
          | succ q' ih =>
            rw [show r * (q' + 1) + r' = r + (r * q' + r') by ring, List.replicate_add,
              CompleteDFA.run_append, (show M_Z.run M_Z.root (List.replicate r 1) = M_Z.root from
                ((prefixDFA_firstReturns hZ_fmp.2).symm ▸ (show List.replicate r 1 ∈ Set.range φ from ⟨cb, hcb⟩)).2.1), ih]
        have h0 : M_Z.run M_Z.root (List.replicate (i % r) 1) = M_Z.root := by
          rw [← hmod_ret (i / r) (i % r), Nat.div_add_mod]; exact hz_ret
        by_contra hnd
        have hpos_m : 0 < i % r := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
        exact hr_min (i % r) hpos_m (Nat.mod_lt _ hr_pos) h0
      obtain ⟨k, rfl⟩ := hdvd
      have hk_pos : 0 < k := by nlinarith
      have hk_lt : k < r_Y := by nlinarith
      have hmap_k : ((List.replicate k cb).map φ).flatten = List.replicate (r * k) 1 := by
        rw [hrep_flat cb r k hcb, Nat.mul_comm]
      rw [← hmap_k, hM_root_p, parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2] at hreti
      exact hrY_min k hk_pos hk_lt (congrArg Prod.fst hreti)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hb_ord.2 (r_Y * r) (Nat.mul_pos hrY_pos hr_pos) hlt hret_prod
    · exact hmin_prod (2 * D.card) (by omega) hgt hb_ord.1
  have hmul_a : s_Y * s = 4 * D.card := by
    have hrep_map := hrep_flat0 ca s s_Y hca
    have hret_prod : M.run M.root (List.replicate (s_Y * s) 0) = M.root := by
      rw [← hsame, ← hrep_map, hM_root_p, parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2]
      have : M_Y.run M_Y.root (List.replicate s_Y ca) = M_Y.root := by
        have := (prefixDFA_firstReturns hY_fmp.2).symm ▸ hsY_Y; exact this.2.1
      rw [this]
    have hmin_prod : ∀ i, 0 < i → i < s_Y * s → M.run M.root (List.replicate i 0) ≠ M.root := by
      intro i hi0 hilt hreti
      rw [← hsame] at hreti
      have hz_ret : M_Z.run M_Z.root (List.replicate i 0) = M_Z.root := by
        have := (parsedDFA_proj₂ hY_fmp.2 hφ_inj hZ_fmp.2).map_run M_p.root (List.replicate i 0)
        rw [hreti] at this; exact this.symm
      have hdvd : s ∣ i := by
        have hmod_ret : ∀ q' r', M_Z.run M_Z.root (List.replicate (s * q' + r') 0) =
            M_Z.run M_Z.root (List.replicate r' 0) := fun q' r' => by
          induction q' with
          | zero => simp
          | succ q' ih =>
            rw [show s * (q' + 1) + r' = s + (s * q' + r') by ring, List.replicate_add,
              CompleteDFA.run_append, (show M_Z.run M_Z.root (List.replicate s 0) = M_Z.root from
                ((prefixDFA_firstReturns hZ_fmp.2).symm ▸ (show List.replicate s 0 ∈ Set.range φ from ⟨ca, hca⟩)).2.1), ih]
        have h0 : M_Z.run M_Z.root (List.replicate (i % s) 0) = M_Z.root := by
          rw [← hmod_ret (i / s) (i % s), Nat.div_add_mod]; exact hz_ret
        by_contra hnd
        have hpos_m : 0 < i % s := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
        exact hs_min (i % s) hpos_m (Nat.mod_lt _ hs_pos) h0
      obtain ⟨k, rfl⟩ := hdvd
      have hk_pos : 0 < k := by nlinarith
      have hk_lt : k < s_Y := by nlinarith
      have hmap_k : ((List.replicate k ca).map φ).flatten = List.replicate (s * k) 0 := by
        rw [hrep_flat0 ca s k hca, Nat.mul_comm]
      rw [← hmap_k, hM_root_p, parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2] at hreti
      exact hsY_min k hk_pos hk_lt (congrArg Prod.fst hreti)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ha_ord.2 (s_Y * s) (Nat.mul_pos hsY_pos hs_pos) hlt hret_prod
    · exact hmin_prod (4 * D.card) (by omega) hgt ha_ord.1
  -- Internal vertex of greatest depth in `Y`, whose image in `M` is NOT `M.root`.
  obtain ⟨p_int, hp_int_ne, hp_int_all⟩ := exists_max_depth_internal hY_fmp hY_nt
  have hψ_pint_ne : ψ.toFun (p_int, M_Z.root) ≠ M.root := by
    intro heq
    have hY_len1 : ∀ u ∈ Y, u.length = 1 := by
      intro u huY
      cases u with
      | nil => exact absurd rfl (hY_fmp.2.1.1 [] huY)
      | cons c cs =>
        have hc_ret : M_p.run (p_int, M_Z.root) (φ c) = M_p.root := by
          rw [parsedDFA_run_codeword hY_fmp.2 hφ_inj hZ_fmp.2 p_int c]
          have : M_Y.step p_int c = M_Y.root := by
            have := hp_int_all c
            exact (prefixDFA_step_mem hY_fmp.2 p_int c).elim (fun h => h.2) (fun h => absurd this h.1)
          rw [this]; rfl
        have hc_root : M_p.run M_p.root (φ c) = M_p.root := by
          rw [hsame]
          conv_lhs => rw [← heq]
          rw [← ψ.map_run, hc_ret, ψ.map_root]
        have hc_mem : [c] ∈ Y := by
          rw [show M_p.root = (M_Y.root, M_Z.root) from rfl,
            show φ c = ([c].map φ).flatten by simp,
            parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2] at hc_root
          have h1 : M_Y.step M_Y.root c = M_Y.root := congrArg Prod.fst hc_root
          exact (prefixDFA_step_mem hY_fmp.2 M_Y.root c).elim (fun h => by simpa [M_Y, prefixDFA] using h.1)
            (fun h => by
              have : ((M_Y.step M_Y.root c).1) = [c] := by simpa [M_Y, prefixDFA] using h.2
              rw [h1] at this; exact absurd this (by simp [M_Y, prefixDFA]))
        have := hY_fmp.2.1.2 [c] hc_mem (c :: cs) huY ⟨cs, rfl⟩
        rw [← this]; rfl
    obtain ⟨w, hwY, hw_len⟩ := hY_nt
    have := hY_len1 w hwY; omega
  -- Apply the composition dichotomy!
  rcases prefix_decompose_dichotomy hY_fmp hφ_inj hZ_fmp hDp hprim_p hDY hDZ with
    ⟨_, hDY_card, _⟩ | ⟨_, hDZ_card⟩
  · -- Case 1: `d(Z) = 1`, `d(Y) = d(X)`. Then `r ∈ {1, 2}`.
    rw [hDp_card] at hDY_card
    have hle_rY : D.card ≤ r_Y := hDY_card ▸ hDY_le_rY hDY
    have hr_12 : r = 1 ∨ r = 2 := by
      have : r ≤ 2 := by nlinarith
      omega
    rcases hr_12 with hr1 | hr2
    · -- `r = 1`: `[1] ∈ Z`, so `s` is odd and `s ∣ 4`, hence `s = 1`, contradicting `hZ_nt`!
      have hcb1 : φ cb = [1] := by simpa [hr1] using hcb
      have hstep_b : M.step (ψ.toFun (p_int, M_Z.root)) 1 = M.root := by
        change M.run (ψ.toFun (p_int, M_Z.root)) [1] = M.root
        rw [← ψ.map_run, ← hcb1, parsedDFA_run_codeword hY_fmp.2 hφ_inj hZ_fmp.2 p_int cb]
        have : M_Y.step p_int cb = M_Y.root :=
          (prefixDFA_step_mem hY_fmp.2 p_int cb).elim (fun h => h.2) (fun h => absurd (hp_int_all cb) h.1)
        rw [this]; exact ψ.map_root
      have hrun_as : M.run (ψ.toFun (p_int, M_Z.root)) (List.replicate s 0) = M.root := by
        rw [← ψ.map_run, ← hca, parsedDFA_run_codeword hY_fmp.2 hφ_inj hZ_fmp.2 p_int ca]
        have : M_Y.step p_int ca = M_Y.root :=
          (prefixDFA_step_mem hY_fmp.2 p_int ca).elim (fun h => h.2) (fun h => absurd (hp_int_all ca) h.1)
        rw [this]; exact ψ.map_root
      have hex_t : ∃ t, 0 < t ∧ M.run (ψ.toFun (p_int, M_Z.root)) (List.replicate t 0) = M.root :=
        ⟨s, hs_pos, hrun_as⟩
      let t := Nat.find hex_t
      have ht := Nat.find_spec hex_t
      have ht_le_s : t ≤ s := Nat.find_min' hex_t ⟨hs_pos, hrun_as⟩
      have hle_sY : D.card ≤ s_Y := hDY_card ▸ hDY_le_sY hDY
      have hs_le4 : s ≤ 4 := by nlinarith
      have hst_eq : t = s := by
        by_contra hne
        have hdiff_ret : M.run M.root (List.replicate (s - t) 0) = M.root := by
          have h := hrun_as
          have hsplit : List.replicate s (0 : Fin 2) = List.replicate t 0 ++ List.replicate (s - t) 0 := by
            rw [← List.replicate_add, show t + (s - t) = s by omega]
          rw [hsplit, CompleteDFA.run_append, ht.2] at h
          exact h
        exact ha_ord.2 (s - t) (by omega) (by omega) hdiff_ret
      have hs_odd : Odd s := hst_eq ▸ h_a_ret _ hstep_b t ht.1 ht.2
        (fun j hj0 hjt hretj => Nat.find_min hex_t hjt ⟨hj0, hretj⟩)
      have hDY_dvd_sY : D_Y.card ∣ s_Y := by
        let _ : Fintype β := Fintype.ofFinite β
        let _ : Nonempty β := hβ_ne
        let _ : DecidableEq β := Classical.decEq β
        let _ : DecidableEq (PrefixState Y) := Classical.decEq _
        have hY_fmp_ret := firstReturns_isFiniteMaximalPrefixCode M_Y hretY
        have hY_max : IsMaximalCode Y := by
          have := hY_fmp_ret.2.1.2
          rwa [prefixDFA_firstReturns hY_fmp.2] at this
        have hG_Y : IsCodeGroupOf Y (dfaGroup M_Y D_Y hDY) := by
          have := isCodeGroupOf_firstReturns M_Y (prefixDFA_isAccessible hY_fmp.2) hretY hDY
          rwa [prefixDFA_firstReturns hY_fmp.2] at this
        have : NeZero s_Y := ⟨hsY_pos.ne'⟩
        have : Nonempty {q // q ∈ D_Y} := (Finset.card_pos.mp (by rw [hDY_card]; omega)).to_subtype
        obtain ⟨F⟩ := flower_doubleCyclicFactorization hY_fmp.1 hY_max ⟨hsY_pos, hsY_Y⟩ hG_Y
        obtain ⟨r', c', _, _, _, _, heq⟩ := F.sizes
        have hcard_DY : Fintype.card {q // q ∈ D_Y} = D_Y.card := Fintype.card_coe D_Y
        rw [hcard_DY] at heq
        exact ⟨r' * c', by rw [heq, mul_assoc]⟩
      have hs_dvd4 : s ∣ 4 := by
        obtain ⟨kY, hkY⟩ := hDY_dvd_sY
        rw [hDY_card] at hkY
        have h4 : D.card * (kY * s) = D.card * 4 := by
          calc D.card * (kY * s) = (D.card * kY) * s := by ring
            _ = s_Y * s := by rw [← hkY]
            _ = 4 * D.card := hmul_a
            _ = D.card * 4 := by ring
        have hpos_d : 0 < D.card := by omega
        have hkYs : kY * s = 4 := Nat.eq_of_mul_eq_mul_left hpos_d h4
        exact ⟨kY, by rw [← hkYs, mul_comm]⟩
      have hs1 : s = 1 := by
        have hle : s ≤ 4 := Nat.le_of_dvd (by decide) hs_dvd4
        rcases hs_odd with ⟨m, hm⟩
        have : s = 1 ∨ s = 3 := by omega
        rcases this with rfl | rfl
        · rfl
        · norm_num at hs_dvd4
      have h0Z : [0] ∈ Set.range φ := ⟨ca, by simpa [hs1] using hca⟩
      have h1Z : [1] ∈ Set.range φ := ⟨cb, by simpa [hr1] using hcb⟩
      obtain ⟨c_long, hc_long⟩ := hZ_nt
      cases hfc : φ c_long with
      | nil => exact absurd hfc (hZ_fmp.2.1.1 _ ⟨c_long, rfl⟩)
      | cons a rest =>
        have hmem_a : [a] ∈ Set.range φ := by fin_cases a; exact h0Z; exact h1Z
        have := hZ_fmp.2.1.2 [a] hmem_a (φ c_long) ⟨c_long, rfl⟩ (by rw [hfc]; exact ⟨rest, rfl⟩)
        rw [← this] at hc_long; simp at hc_long
    · -- `r = 2`: contradicts eq. (1) in `Y*`!
      obtain ⟨v, hv, hbv⟩ := h_v
      have hv_Z : M_Z.run M_Z.root v = M_Z.root := by
        have := (parsedDFA_proj₂ hY_fmp.2 hφ_inj hZ_fmp.2).map_run M_p.root v
        rw [(hsame v).mpr hv] at this; exact this.symm
      obtain ⟨yv, hyv⟩ := parsedDFA_parse_of_rootZ hY_fmp.2 hφ_inj hZ_fmp.2 v hv_Z
      have hyv_star : InStar Y yv := by
        have hret_y : M_Y.run M_Y.root yv = M_Y.root := by
          have := (hsame v).mpr hv
          rw [hyv, hM_root_p, parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2] at this
          exact congrArg Prod.fst this
        have hrec := (firstReturns_isFiniteMaximalPrefixCode M_Y hretY).2.2 yv
        rw [prefixDFA_firstReturns hY_fmp.2] at hrec; exact hrec.mp hret_y
      have hrep_q : ((List.replicate q cb).map φ).flatten = List.replicate (2 * q) 1 := by
        rw [hrep_flat cb r q hcb, hr2, Nat.mul_comm]
      have hbyv_star : InStar Y (List.replicate q cb ++ yv) := by
        have hret_y : M_Y.run M_Y.root (List.replicate q cb ++ yv) = M_Y.root := by
          have := (hsame (List.replicate (2 * q) 1 ++ v)).mpr hbv
          rw [← hrep_q, hyv, ← List.flatten_append, ← List.map_append,
            hM_root_p, parsedDFA_run_expand hY_fmp.2 hφ_inj hZ_fmp.2] at this
          exact congrArg Prod.fst this
        have hrec := (firstReturns_isFiniteMaximalPrefixCode M_Y hretY).2.2 (List.replicate q cb ++ yv)
        rw [prefixDFA_firstReturns hY_fmp.2] at hrec; exact hrec.mp hret_y
      have hrecY : ∀ w, M_Y.run M_Y.root w = M_Y.root ↔ InStar Y w := fun w => by
        have h := (firstReturns_isFiniteMaximalPrefixCode M_Y hretY).2.2 w
        rwa [prefixDFA_firstReturns hY_fmp.2] at h
      have hlt_Y : D_Y.card < r_Y := (eq_one_suffix_cond M_Y Y hrecY cb r_Y hrY_pos
        ((prefixDFA_firstReturns hY_fmp.2).symm ▸ hrY_Y).2.1 hrY_min
        (by
          obtain ⟨NY, hNY⟩ := hretY
          exact ⟨NY, fun st => by
            obtain ⟨u, _, hpre, hru⟩ := hNY st (List.replicate NY cb) (by simp)
            have hu_le : u.length ≤ NY := by have h := hpre.length_le; simpa using h
            have hurep : u = List.replicate u.length cb := by
              apply List.ext_getElem (by simp)
              intro i hi1 hi2; obtain ⟨t, ht⟩ := hpre
              have := congrArg (fun z : List β => z[i]?) ht
              rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
                  List.getElem?_eq_getElem (by simp; omega)] at this
              have h2 := Option.some.inj this
              rw [List.getElem_append_left hi1, List.getElem_replicate] at h2
              simpa [List.getElem_replicate] using h2
            exact ⟨u.length, hu_le, hurep ▸ hru⟩⟩)
        (fun st => by
          obtain ⟨NY, hNY⟩ := hretY
          obtain ⟨u, _, _, hru⟩ := hNY st (List.replicate NY cb) (by simp)
          exact ⟨u, hru⟩)
        hDY).mpr ⟨yv, q, by omega, by nlinarith, hyv_star, hbyv_star⟩
      have hrY_eq : r_Y = D.card := by nlinarith
      omega
  · -- Case 2: `d(Y) = 1`, `d(Z) = d(X)`. Then `r = D.card` or `r = 2 * D.card`.
    rw [hDp_card] at hDZ_card
    have hle_r : D.card ≤ r := hDZ_card ▸ hDZ_le_r hDZ
    have hr_cases : r = D.card ∨ r = 2 * D.card := by
      have hrY_12 : r_Y = 1 ∨ r_Y = 2 := by
        have : r_Y ≤ 2 := by nlinarith
        omega
      rcases hrY_12 with h1 | h2
      · right; rw [h1, one_mul] at hmul_b; exact hmul_b
      · left; rw [h2] at hmul_b; omega
    rcases hr_cases with hr_d | hr_2d
    · -- `r = D.card`: contradicts eq. (1) in `Z*`!
      obtain ⟨v, hv, hbv⟩ := h_v
      have hv_Z : InStar (Set.range φ) v := by
        have hret_z : M_Z.run M_Z.root v = M_Z.root := by
          have := (parsedDFA_proj₂ hY_fmp.2 hφ_inj hZ_fmp.2).map_run M_p.root v
          rw [(hsame v).mpr hv] at this; exact this.symm
        have hrec := (firstReturns_isFiniteMaximalPrefixCode M_Z hretZ).2.2 v
        rw [prefixDFA_firstReturns hZ_fmp.2] at hrec; exact hrec.mp hret_z
      have hbv_Z : InStar (Set.range φ) (List.replicate (2 * q) 1 ++ v) := by
        have hret_z : M_Z.run M_Z.root (List.replicate (2 * q) 1 ++ v) = M_Z.root := by
          have := (parsedDFA_proj₂ hY_fmp.2 hφ_inj hZ_fmp.2).map_run M_p.root (List.replicate (2 * q) 1 ++ v)
          rw [(hsame _).mpr hbv] at this; exact this.symm
        have hrec := (firstReturns_isFiniteMaximalPrefixCode M_Z hretZ).2.2 (List.replicate (2 * q) 1 ++ v)
        rw [prefixDFA_firstReturns hZ_fmp.2] at hrec; exact hrec.mp hret_z
      have hrecZ : ∀ w, M_Z.run M_Z.root w = M_Z.root ↔ InStar (Set.range φ) w := fun w => by
        have h := (firstReturns_isFiniteMaximalPrefixCode M_Z hretZ).2.2 w
        rwa [prefixDFA_firstReturns hZ_fmp.2] at h
      have hlt_Z : D_Z.card < r := (eq_one_suffix_cond M_Z (Set.range φ) hrecZ 1 r hr_pos
        ((prefixDFA_firstReturns hZ_fmp.2).symm ▸ (show List.replicate r 1 ∈ Set.range φ from ⟨cb, hcb⟩)).2.1 hr_min
        (by
          obtain ⟨NZ, hNZ⟩ := hretZ
          exact ⟨NZ, fun st => by
            obtain ⟨u, _, hpre, hru⟩ := hNZ st (List.replicate NZ 1) (by simp)
            have hu_le : u.length ≤ NZ := by have h := hpre.length_le; simpa using h
            have hurep : u = List.replicate u.length 1 := by
              apply List.ext_getElem (by simp)
              intro i hi1 hi2; obtain ⟨t, ht⟩ := hpre
              have := congrArg (fun z : List (Fin 2) => z[i]?) ht
              rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
                  List.getElem?_eq_getElem (by simp; omega)] at this
              have h2 := Option.some.inj this
              rw [List.getElem_append_left hi1, List.getElem_replicate] at h2
              simpa [List.getElem_replicate] using h2
            exact ⟨u.length, hu_le, hurep ▸ hru⟩⟩)
        (fun st => by
          obtain ⟨NZ, hNZ⟩ := hretZ
          obtain ⟨u, _, _, hru⟩ := hNZ st (List.replicate NZ 1) (by simp)
          exact ⟨u, hru⟩)
        hDZ).mpr ⟨v, 2 * q, by omega, by omega, hv_Z, hbv_Z⟩
      omega
    · -- `r = 2 * D.card`: contradicts `h_no_2d_ret` at `ψ (p_int, M_Z.root)`!
      have hret_2d : M.run (ψ.toFun (p_int, M_Z.root)) (List.replicate (2 * D.card) 1) = M.root := by
        rw [← ψ.map_run, ← hr_2d, ← hcb, parsedDFA_run_codeword hY_fmp.2 hφ_inj hZ_fmp.2 p_int cb]
        have : M_Y.step p_int cb = M_Y.root :=
          (prefixDFA_step_mem hY_fmp.2 p_int cb).elim (fun h => h.2) (fun h => absurd (hp_int_all cb) h.1)
        rw [this]; exact ψ.map_root
      obtain ⟨t, ht0, ht_lt, ht_ret⟩ := h_no_2d_ret _ hψ_pint_ne
      have hdiff_ret : M.run M.root (List.replicate (2 * D.card - t) 1) = M.root := by
        have h := hret_2d
        have hsplit : List.replicate (2 * D.card) (1 : Fin 2) =
            List.replicate t 1 ++ List.replicate (2 * D.card - t) 1 := by
          rw [← List.replicate_add, show t + (2 * D.card - t) = 2 * D.card by omega]
        rw [hsplit, CompleteDFA.run_append, ht_ret] at h
        exact h
      exact hb_ord.2 (2 * D.card - t) (by omega) (by omega) hdiff_ret

/-- Myhill–Nerode congruence of a complete DFA `M` with unique accepting state `M.root`. -/
def minSetoid {α Q : Type*} (M : CompleteDFA α Q) : Setoid Q where
  r s₁ s₂ := ∀ w : List α, M.run s₁ w = M.root ↔ M.run s₂ w = M.root
  iseqv := ⟨fun _ _ => Iff.rfl, fun h w => (h w).symm, fun h1 h2 w => (h1 w).trans (h2 w)⟩

/-- Myhill–Nerode quotient DFA of `M`. -/
def minDFA {α Q : Type*} (M : CompleteDFA α Q) : CompleteDFA α (Quotient (minSetoid M)) where
  root := Quotient.mk (minSetoid M) M.root
  step q c := Quotient.liftOn q (fun s => Quotient.mk (minSetoid M) (M.step s c)) fun _ _ h =>
    Quotient.sound fun w => h (c :: w)

theorem minDFA_run {α Q : Type*} (M : CompleteDFA α Q) (s : Q) (w : List α) :
    (minDFA M).run (Quotient.mk (minSetoid M) s) w = Quotient.mk (minSetoid M) (M.run s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (M.step s c)

theorem minDFA_root_iff {α Q : Type*} (M : CompleteDFA α Q) (s : Q) :
    Quotient.mk (minSetoid M) s = (minDFA M).root ↔ s = M.root :=
  ⟨fun h => (Quotient.exact h []).mpr rfl, fun h => h ▸ rfl⟩

theorem minDFA_firstReturns {α Q : Type*} (M : CompleteDFA α Q) :
    firstReturns (minDFA M) = firstReturns M := by
  ext w
  change (w ≠ [] ∧ (minDFA M).run (minDFA M).root w = (minDFA M).root ∧
      ∀ v, v ≠ [] → v <+: w → v ≠ w → (minDFA M).run (minDFA M).root v ≠ (minDFA M).root) ↔
    (w ≠ [] ∧ M.run M.root w = M.root ∧
      ∀ v, v ≠ [] → v <+: w → v ≠ w → M.run M.root v ≠ M.root)
  simp only [show (minDFA M).root = Quotient.mk (minSetoid M) M.root from rfl, minDFA_run]
  refine and_congr_right fun _ => and_congr (minDFA_root_iff M _) ?_
  refine forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact not_congr (minDFA_root_iff M _)

theorem minDFA_eventuallyReturns {α Q : Type*} (M : CompleteDFA α Q)
    (hret : EventuallyReturns M) : EventuallyReturns (minDFA M) := by
  obtain ⟨N, hN⟩ := hret
  refine ⟨N, fun q w hw => Quotient.inductionOn q fun s => ?_⟩
  obtain ⟨v, hne, hpre, hv⟩ := hN s w hw
  exact ⟨v, hne, hpre, (minDFA_run M s v).trans ((minDFA_root_iff M _).mpr hv)⟩

theorem minDFA_isMinimal {α Q : Type*} (M : CompleteDFA α Q) (hacc : IsAccessible M) :
    IsMinimalDFA (minDFA M) := by
  constructor
  · intro q
    refine Quotient.inductionOn q fun s => ?_
    obtain ⟨w, hw⟩ := hacc s
    exact ⟨w, (minDFA_run M M.root w).trans (congrArg _ hw)⟩
  · intro q₁ q₂ h
    refine Quotient.inductionOn₂ q₁ q₂ (fun s₁ s₂ h => Quotient.sound fun w => ?_) h
    have hw := h w
    change (minDFA M).run (Quotient.mk (minSetoid M) s₁) w = (minDFA M).root ↔
      (minDFA M).run (Quotient.mk (minSetoid M) s₂) w = (minDFA M).root at hw
    rwa [minDFA_run, minDFA_run, minDFA_root_iff, minDFA_root_iff] at hw

/-- Variant of `indecomposable_of_witness` that requires only accessibility (not minimality)
of `M`, passing automatically to the Myhill–Nerode quotient `minDFA M`. -/
theorem indecomposable_of_witness_nonmin {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA (Fin 2) Q)
    (hacc : IsAccessible M) (hret : EventuallyReturns M)
    {D : Finset Q} (hD : IsMinImage M D)
    (hprim : IsPrimitivePerm (dfaGroup M D hD))
    {q : ℕ} (hq : 1 ≤ q) (h2q_lt : 2 * q < D.card)
    (ha_ord : M.run M.root (List.replicate (4 * D.card) 0) = M.root ∧
      ∀ i, 0 < i → i < 4 * D.card → M.run M.root (List.replicate i 0) ≠ M.root)
    (hb_ord : M.run M.root (List.replicate (2 * D.card) 1) = M.root ∧
      ∀ i, 0 < i → i < 2 * D.card → M.run M.root (List.replicate i 1) ≠ M.root)
    (h_v : ∃ v : List (Fin 2), M.run M.root v = M.root ∧
      M.run M.root (List.replicate (2 * q) 1 ++ v) = M.root)
    (h_no_2d_ret : ∀ st : Q, st ≠ M.root →
      ∃ t : ℕ, 0 < t ∧ t < 2 * D.card ∧ M.run st (List.replicate t 1) = M.root)
    (h_a_ret : ∀ st : Q, M.step st 1 = M.root →
      ∀ t : ℕ, 0 < t → M.run st (List.replicate t 0) = M.root →
      (∀ j, 0 < j → j < t → M.run st (List.replicate j 0) ≠ M.root) → Odd t) :
    IsIndecomposablePrefixCode (firstReturns M) := by
  classical
  let M' := minDFA M
  have : Fintype (Quotient (minSetoid M)) := Fintype.ofSurjective _ Quotient.mk_surjective
  let π : DFAMorphism M M' :=
    { toFun := Quotient.mk (minSetoid M)
      map_root := rfl
      map_step := fun _ _ => rfl }
  obtain ⟨hinj, hD', hcard⟩ := minimal_quot_inj_on_minImage M M' π Quotient.mk_surjective hret
    (fun s hs => (minDFA_root_iff M s).mp hs) hD
  let D' := D.image π.toFun
  let e : {x // x ∈ D} ≃ {y // y ∈ D'} :=
    Equiv.ofBijective (fun x => ⟨π.toFun x.1, Finset.mem_image_of_mem _ x.2⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun x₁ x₂ he => Subtype.ext (hinj x₁.2 x₂.2 (congrArg Subtype.val he)),
         by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard.symm⟩)
  have hle_G : ∀ g ∈ dfaGroup M D hD, e.permCongr g ∈ dfaGroup M' D' hD' := by
    rintro g ⟨w, hw⟩
    refine ⟨w, fun y => ?_⟩
    have hy : (e (e.symm y)).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    have hrun : M'.run y.1 w = (e (g (e.symm y))).1 := by
      rw [← hy]
      exact (minDFA_run M (e.symm y).1 w).trans (congrArg π.toFun (hw (e.symm y)))
    simpa [Equiv.permCongr_apply] using hrun
  have hprim' : IsPrimitivePerm (dfaGroup M' D' hD') := by
    refine ⟨fun x y => ?_, fun B hBnt hBne => ?_⟩
    · obtain ⟨g, hg, hgx⟩ := hprim.1 (e.symm x) (e.symm y)
      exact ⟨e.permCongr g, hle_G g hg, by simp [Equiv.permCongr_apply, hgx]⟩
    · have hB'nt : (e.symm '' B).Nontrivial := hBnt.image e.symm.injective
      have hB'ne : e.symm '' B ≠ Set.univ := fun hu => hBne (by
        ext y; simp; obtain ⟨x, hx, hxe⟩ := hu ▸ Set.mem_univ (e.symm y)
        rwa [e.symm.injective hxe] at hx)
      obtain ⟨g, hg, hnot⟩ := hprim.2 (e.symm '' B) hB'nt hB'ne
      refine ⟨e.permCongr g, hle_G g hg, fun hdisj => hnot ?_⟩
      rcases hdisj with hfix | hdis
      · left; ext z; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          have : (e.permCongr g) x ∈ B := hfix ▸ ⟨x, hx, rfl⟩
          exact ⟨_, this, by simp [Equiv.permCongr_apply]⟩
        · rintro ⟨x, hx, rfl⟩
          have : (e.permCongr g)⁻¹ x ∈ B := by
            obtain ⟨y, hy, hyx⟩ := hfix.symm ▸ hx
            rwa [← hyx, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          exact ⟨e.symm ((e.permCongr g)⁻¹ x), ⟨_, this, rfl⟩, by
            have hinv : (e.permCongr g)⁻¹ = e.permCongr g⁻¹ :=
              (map_inv e.permCongrHom g).symm
            rw [hinv, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
      · right; rw [Set.disjoint_left] at hdis ⊢
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hye⟩
        exact hdis ⟨x, hx, e.symm.injective (by simpa [Equiv.permCongr_apply] using hye.symm)⟩ hy
  have h := indecomposable_of_witness M' (minDFA_isMinimal M hacc) (minDFA_eventuallyReturns M hret)
    hD' hprim' hq (by simpa [D', hcard] using h2q_lt)
    ⟨by rw [hcard]; exact (minDFA_run M M.root _).trans ((minDFA_root_iff M _).mpr ha_ord.1),
     fun i hi0 hilt hret' => by
       rw [hcard] at hilt
       exact ha_ord.2 i hi0 hilt ((minDFA_root_iff M _).mp ((minDFA_run M M.root _).symm.trans hret'))⟩
    ⟨by rw [hcard]; exact (minDFA_run M M.root _).trans ((minDFA_root_iff M _).mpr hb_ord.1),
     fun i hi0 hilt hret' => by
       rw [hcard] at hilt
       exact hb_ord.2 i hi0 hilt ((minDFA_root_iff M _).mp ((minDFA_run M M.root _).symm.trans hret'))⟩
    (by
      obtain ⟨v, hv1, hv2⟩ := h_v
      exact ⟨v, (minDFA_run M M.root v).trans ((minDFA_root_iff M _).mpr hv1),
        (minDFA_run M M.root _).trans ((minDFA_root_iff M _).mpr hv2)⟩)
    (fun q' hq' => Quotient.inductionOn q' (fun s hs => by
      have hsne : s ≠ M.root := fun h0 => hs (h0 ▸ rfl)
      obtain ⟨t, ht0, htlt, htret⟩ := h_no_2d_ret s hsne
      exact ⟨t, ht0, by rwa [hcard], (minDFA_run M s _).trans ((minDFA_root_iff M _).mpr htret)⟩) hq')
    (fun q' hstep t ht0 htret hmin' => Quotient.inductionOn q' (fun s hstep htret hmin' => by
      have hsb : M.step s 1 = M.root := (minDFA_root_iff M _).mp hstep
      have hsr : M.run s (List.replicate t 0) = M.root :=
        (minDFA_root_iff M _).mp ((minDFA_run M s _).symm.trans htret)
      exact h_a_ret s hsb t ht0 hsr fun j hj0 hjt hjret =>
        hmin' j hj0 hjt ((minDFA_run M s _).trans ((minDFA_root_iff M _).mpr hjret))) hstep htret hmin')
  rwa [minDFA_firstReturns] at h

end FullCyclesInPrefixCodes
