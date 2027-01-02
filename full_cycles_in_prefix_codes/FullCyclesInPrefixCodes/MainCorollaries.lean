module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.CodeFoundations
public import FullCyclesInPrefixCodes.ThreeCycleGen
public import FullCyclesInPrefixCodes.LetterOrderBound
public import FullCyclesInPrefixCodes.FlowerAutomaton
public import FullCyclesInPrefixCodes.DegreeFour
public import FullCyclesInPrefixCodes.AffineCondition
public import FullCyclesInPrefixCodes.BaseConstruction
public import FullCyclesInPrefixCodes.BaseGroup
public import FullCyclesInPrefixCodes.BaseIndecomp
public import FullCyclesInPrefixCodes.Alternating10
public import FullCyclesInPrefixCodes.DegreeSixClass

@[expose] public section

set_option autoImplicit false

/-!
# Top-level unconditional corollaries

Assembles the core theorems from the preceding modules:
- `exists_letter_order_of_isMaximalCode`: every letter of a finite maximal code has finite order.
- `isCodeGroupOf_map_permCongr` and `hasFullCycle_map_permCongr_iff`.
- `degree_four_hasFullCycle` (§8): every finite maximal code of degree 4 has a 4-cycle.
- `least_degree_six` (§§4–8): every finite maximal code of degree < 6 has a full cycle,
  and explicit binary maximal prefix codes of degree 6 realize the solvable order-36
  even stabilizer of two triples and `Alt_6` (neither having a 6-cycle).
- `primitive_solvable_normal_code_hasFullCycle` (§§8, 10): under Condition (4) (and in
  particular for all finite maximal prefix codes), any finite maximal code whose group is
  primitive and has a nontrivial solvable normal subgroup has a full cycle.
- `alt10_accessible`, `alt10_simultaneous_equality` (§14): explicit 74-state binary
  maximal prefix code of degree 10 with 22 minimal images, group `Alt_10` (no 10-cycle),
  and both letter orders equal to `20 = 2d`.
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-- Every letter `a` of a finite maximal code `X` has a positive power `a^m ∈ X`. -/
theorem exists_letter_order_of_isMaximalCode {α : Type*} [DecidableEq α]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X) (a : α) :
    ∃ m : ℕ, IsLetterOrder X a m := by
  let L := hfin.toFinset.sup List.length
  let N := 2 * L + 1
  obtain ⟨p, q, hmem⟩ := isComplete_of_isMaximalCode hmax (List.replicate N a)
  obtain ⟨W, hW_sub, hW_flat⟩ := hmem
  have hlen_bound : ∀ u ∈ W, u.length ≤ L := fun u hu =>
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr (hW_sub u hu))
  have hne_W : ∀ u ∈ W, u ≠ [] := fun u hu => hmax.1.1 u (hW_sub u hu)
  -- Walk `W` tracking cumulative prefix length `pos` until finding a word completely inside
  -- `[p.length, p.length + N)`.
  have hwalk : ∀ (pref rest : List (List α)),
      pref.flatten.length ≤ p.length →
      p.length + N ≤ (pref ++ rest).flatten.length →
      (∀ u ∈ rest, u ∈ X) →
      (∀ u ∈ rest, u.length ≤ L) →
      (∀ u ∈ rest, u ≠ []) →
      (∀ i (hi : i < (pref ++ rest).flatten.length),
        p.length ≤ i → i < p.length + N → (pref ++ rest).flatten[i] = a) →
      ∃ u ∈ X, u ≠ [] ∧ u = List.replicate u.length a := by
    intro pref rest
    induction rest generalizing pref with
    | nil =>
      intro h1 h2
      simp only [List.append_nil] at h2
      omega
    | cons x xs ih =>
      intro hpos htot hX hL hne hchr
      have hxX : x ∈ X := hX x List.mem_cons_self
      have hxL : x.length ≤ L := hL x List.mem_cons_self
      have hxne : x ≠ [] := hne x List.mem_cons_self
      by_cases hafter : pref.flatten.length + x.length ≤ p.length
      · have hpos' : (pref ++ [x]).flatten.length ≤ p.length := by
          simpa [List.flatten_append, List.flatten_singleton, List.length_append] using hafter
        have hassoc : (pref ++ [x]) ++ xs = pref ++ x :: xs := by simp
        exact ih (pref ++ [x]) hpos' (by rwa [hassoc])
          (fun u hu => hX u (List.mem_cons_of_mem _ hu))
          (fun u hu => hL u (List.mem_cons_of_mem _ hu))
          (fun u hu => hne u (List.mem_cons_of_mem _ hu))
          (fun i hi hlo hhi => by
            have := hchr i (by rwa [← hassoc]) hlo hhi
            simpa [hassoc] using this)
      · -- `x` straddles `p.length`; its end is `≤ p.length + L`.
        -- If `x` starts at or after `p.length`, `x` itself is inside `[p.length, p.length + N)`.
        by_cases hstart : p.length ≤ pref.flatten.length
        · refine ⟨x, hxX, hxne, List.ext_getElem (by simp) fun j hj1 _ => ?_⟩
          have hidx_lt : pref.flatten.length + j < (pref ++ x :: xs).flatten.length := by
            simp only [List.flatten_append, List.flatten_cons, List.length_append]; omega
          have hchar := hchr (pref.flatten.length + j) hidx_lt (by omega) (by omega)
          have hget : (pref ++ x :: xs).flatten[pref.flatten.length + j]'hidx_lt = x[j]'hj1 := by
            have hfl : (pref ++ x :: xs).flatten = pref.flatten ++ (x ++ xs.flatten) := by
              simp [List.flatten_append, List.flatten_cons]
            simp only [hfl, List.getElem_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem_append_left hj1]
          simpa [List.getElem_replicate] using hget.symm.trans hchar
        · -- Otherwise `x` ends in `(p.length, p.length + L]`, so the next word `y` in `xs`
          -- lies strictly inside `[p.length, p.length + N)`.
          cases xs with
          | nil =>
            simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil, List.length_append] at htot
            omega
          | cons y ys =>
            have hyX : y ∈ X := hX y (List.mem_cons_of_mem _ List.mem_cons_self)
            have hyL : y.length ≤ L := hL y (List.mem_cons_of_mem _ List.mem_cons_self)
            have hyne : y ≠ [] := hne y (List.mem_cons_of_mem _ List.mem_cons_self)
            refine ⟨y, hyX, hyne, List.ext_getElem (by simp) fun j hj1 _ => ?_⟩
            have hidx_lt : (pref.flatten.length + x.length) + j <
                (pref ++ x :: y :: ys).flatten.length := by
              simp only [List.flatten_append, List.flatten_cons, List.length_append]; omega
            have hchar := hchr ((pref.flatten.length + x.length) + j) hidx_lt (by omega) (by omega)
            have hget : (pref ++ x :: y :: ys).flatten[(pref.flatten.length + x.length) + j]'hidx_lt =
                y[j]'hj1 := by
              have hfl : (pref ++ x :: y :: ys).flatten =
                  (pref.flatten ++ x) ++ (y ++ ys.flatten) := by
                simp [List.flatten_append, List.flatten_cons, List.append_assoc]
              have hlen : (pref.flatten ++ x).length = pref.flatten.length + x.length :=
                List.length_append
              simp only [hfl]
              rw [List.getElem_append_right (by rw [hlen]; exact Nat.le_add_right _ _)]
              simp only [hlen, Nat.add_sub_cancel_left, List.getElem_append_left hj1]
            simpa [List.getElem_replicate] using hget.symm.trans hchar
  have htot : p.length + N ≤ W.flatten.length := by
    rw [hW_flat]; simp only [List.length_append, List.length_replicate]; omega
  have hchr : ∀ i (hi : i < W.flatten.length),
      p.length ≤ i → i < p.length + N → W.flatten[i] = a := by
    intro i hi hlo hhi
    have hi' : i < (p ++ List.replicate N a ++ q).length := by rwa [← hW_flat]
    have heq : W.flatten[i]'hi = (p ++ List.replicate N a ++ q)[i]'hi' := by
      congr 1
    rw [heq, List.getElem_append_left (by simp only [List.length_append, List.length_replicate]; omega),
      List.getElem_append_right hlo, List.getElem_replicate]
  obtain ⟨u, huX, hune, hurep⟩ := hwalk [] W (by simp) (by simpa using htot)
    hW_sub hlen_bound hne_W (by simpa using hchr)
  exact ⟨u.length, List.length_pos_of_ne_nil hune, hurep ▸ huX⟩

theorem isCodeGroupOf_map_permCongr {α Ω Ω' : Type*} {X : Set (List α)}
    {G : Subgroup (Perm Ω)} (hG : IsCodeGroupOf X G) (e : Ω ≃ Ω') :
    IsCodeGroupOf X (G.map (Equiv.permCongrHom e).toMonoidHom) := by
  obtain ⟨f, e₀, hfm, he₀⟩ := hG
  refine ⟨f, e₀.trans e, hfm, fun g => ?_⟩
  have hconv : (e₀.trans e).permCongr g = e.permCongr (e₀.permCongr g) := by
    ext x; simp [Equiv.permCongr_apply]
  rw [hconv]
  constructor
  · rintro ⟨h, hh, hheq⟩
    have : h = e₀.permCongr g := e.permCongr.injective hheq
    exact (he₀ g).mp (this ▸ hh)
  · intro hg
    exact ⟨e₀.permCongr g, (he₀ g).mpr hg, rfl⟩

theorem hasFullCycle_map_permCongr_iff {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    {G : Subgroup (Perm Ω)} (e : Ω ≃ Ω') :
    HasFullCycle (G.map (Equiv.permCongrHom e).toMonoidHom) ↔ HasFullCycle G := by
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hcyc⟩
    refine ⟨g, hg, fun x y => ?_⟩
    obtain ⟨n, hn⟩ := hcyc (e x) (e y)
    refine ⟨n, e.injective ?_⟩
    have hpow : (e.permCongr g) ^ n = e.permCongr (g ^ n) :=
      (map_pow e.permCongrHom g n).symm
    change (e.permCongr g ^ n) (e x) = e y at hn
    rw [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hn
    exact hn
  · rintro ⟨g, hg, hcyc⟩
    refine ⟨e.permCongr g, ⟨g, hg, rfl⟩, fun x y => ?_⟩
    obtain ⟨n, hn⟩ := hcyc (e.symm x) (e.symm y)
    refine ⟨n, ?_⟩
    have hpow : (e.permCongr g) ^ n = e.permCongr (g ^ n) :=
      (map_pow e.permCongrHom g n).symm
    rw [hpow, Equiv.permCongr_apply, hn, Equiv.apply_symm_apply]

/-- **§8 (Degree 4 Theorem)**: Every finite maximal code (arbitrary, not just prefix) over a
nonempty alphabet of degree `4` has a full `4`-cycle in its Suschkewitch group. -/
theorem degree_four_hasFullCycle {α Ω : Type*} [DecidableEq α] [Nonempty α]
    [Fintype Ω] [DecidableEq Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {G : Subgroup (Perm Ω)} (hG : IsCodeGroupOf X G)
    (hcard : Fintype.card Ω = 4) :
    HasFullCycle G := by
  classical
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨m, hm⟩ := exists_letter_order_of_isMaximalCode hfin hmax a
  have : NeZero m := ⟨hm.1.ne'⟩
  obtain ⟨F⟩ := flower_doubleCyclicFactorization hfin hmax hm hG
  by_contra hno
  exact degree_four_no_doubleCyclicFactorization hcard F hno

/-- **§§4–8 (Least degree 6 theorem)**:
1. Every finite maximal code (arbitrary) over a nonempty alphabet of degree `d < 6` has a
   full `d`-cycle in its Suschkewitch group.
2. There exist finite maximal binary prefix codes of degree `6` whose Suschkewitch group
   contains no `6`-cycle: one imprimitive solvable group of order `36` (the even stabilizer
   of two triples), and one primitive simple group `Alt_6` of order `360`. -/
theorem least_degree_six :
    (∀ {α Ω : Type*} [DecidableEq α] [Nonempty α] [Fintype Ω] [DecidableEq Ω]
      {X : Set (List α)}, X.Finite → IsMaximalCode X →
      ∀ {G : Subgroup (Perm Ω)}, IsCodeGroupOf X G →
      Fintype.card Ω < 6 → HasFullCycle G) ∧
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      ∃ G : Subgroup (Perm (Fin 6)), IsCodeGroupOf X G ∧
        G = evenStabTwoTriples ∧ Nat.card G = 36 ∧ Group.IsSolvable G ∧
        ¬ HasFullCycle G) ∧
    (∃ X : Set (List (Fin 2)), IsFiniteMaximalPrefixCode X ∧
      ∃ G : Subgroup (Perm (Fin 6)), IsCodeGroupOf X G ∧
        G = alternatingGroup (Fin 6) ∧ Nat.card G = 360 ∧
        IsPrimitivePerm G ∧ IsSimpleGroup G ∧ ¬ HasFullCycle G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α Ω _ _ _ _ X hfin hmax G hG hlt
    have hcases : Fintype.card Ω = 0 ∨ Fintype.card Ω = 1 ∨ Fintype.card Ω = 2 ∨
        Fintype.card Ω = 3 ∨ Fintype.card Ω = 4 ∨ Fintype.card Ω = 5 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
    · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h0
      exact ⟨1, G.one_mem, fun x => isEmptyElim x⟩
    · have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
      have htrans : IsTransitivePerm G := by
        obtain ⟨a⟩ := ‹Nonempty α›
        obtain ⟨m, hm⟩ := exists_letter_order_of_isMaximalCode hfin hmax a
        have : NeZero m := ⟨hm.1.ne'⟩
        obtain ⟨F⟩ := flower_doubleCyclicFactorization hfin hmax hm hG
        intro x y
        exact ⟨F.g (F.pos y - F.pos x), F.g_mem _,
          (F.g_spec _ _ _).mpr ⟨-F.pos x, F.pos_R x, F.pos y, F.pos_C y, by ring⟩⟩
      exact hasFullCycle_of_card_eq_one_or_prime (Or.inl h1) htrans
    · have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
      have htrans : IsTransitivePerm G := by
        obtain ⟨a⟩ := ‹Nonempty α›
        obtain ⟨m, hm⟩ := exists_letter_order_of_isMaximalCode hfin hmax a
        have : NeZero m := ⟨hm.1.ne'⟩
        obtain ⟨F⟩ := flower_doubleCyclicFactorization hfin hmax hm hG
        intro x y
        exact ⟨F.g (F.pos y - F.pos x), F.g_mem _,
          (F.g_spec _ _ _).mpr ⟨-F.pos x, F.pos_R x, F.pos y, F.pos_C y, by ring⟩⟩
      exact hasFullCycle_of_card_eq_one_or_prime (Or.inr (by rw [h2]; decide)) htrans
    · have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
      have htrans : IsTransitivePerm G := by
        obtain ⟨a⟩ := ‹Nonempty α›
        obtain ⟨m, hm⟩ := exists_letter_order_of_isMaximalCode hfin hmax a
        have : NeZero m := ⟨hm.1.ne'⟩
        obtain ⟨F⟩ := flower_doubleCyclicFactorization hfin hmax hm hG
        intro x y
        exact ⟨F.g (F.pos y - F.pos x), F.g_mem _,
          (F.g_spec _ _ _).mpr ⟨-F.pos x, F.pos_R x, F.pos y, F.pos_C y, by ring⟩⟩
      exact hasFullCycle_of_card_eq_one_or_prime (Or.inr (by rw [h3]; decide)) htrans
    · exact degree_four_hasFullCycle hfin hmax hG h4
    · have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
      have htrans : IsTransitivePerm G := by
        obtain ⟨a⟩ := ‹Nonempty α›
        obtain ⟨m, hm⟩ := exists_letter_order_of_isMaximalCode hfin hmax a
        have : NeZero m := ⟨hm.1.ne'⟩
        obtain ⟨F⟩ := flower_doubleCyclicFactorization hfin hmax hm hG
        intro x y
        exact ⟨F.g (F.pos y - F.pos x), F.g_mem _,
          (F.g_spec _ _ _).mpr ⟨-F.pos x, F.pos_R x, F.pos y, F.pos_C y, by ring⟩⟩
      exact hasFullCycle_of_card_eq_one_or_prime (Or.inr (by rw [h5]; decide)) htrans
  · have hk : 3 ≤ 3 := le_rfl
    have hodd : Odd 3 := by decide
    refine ⟨firstReturns (baseDFA hk .base), (baseDFA_isFiniteMaximalPrefixCode hk .base).1,
      baseConjGroup hk hodd .base, ?_, base_k3_group_solvable_order_36⟩
    exact isCodeGroupOf_map_permCongr
      (isCodeGroupOf_firstReturns (baseDFA hk .base) (baseDFA_accessible hk .base)
        (baseDFA_eventuallyReturns hk .base) (baseDFA_minImage_F hk hodd .base))
      (baseFEquiv hk).symm
  · have hk : 3 ≤ 3 := le_rfl
    have hodd : Odd 3 := by decide
    have hsim := simple_group_eq_alternating hk hodd
    refine ⟨firstReturns (baseDFA hk .simple), (baseDFA_isFiniteMaximalPrefixCode hk .simple).1,
      baseConjGroup hk hodd .simple, ?_, hsim.1, hsim.2.1.trans (by decide),
      hsim.2.2.2.1, hsim.2.2.2.2.1, hsim.2.2.2.2.2⟩
    exact isCodeGroupOf_map_permCongr
      (isCodeGroupOf_firstReturns (baseDFA hk .simple) (baseDFA_accessible hk .simple)
        (baseDFA_eventuallyReturns hk .simple) (baseDFA_minImage_F hk hodd .simple))
      (baseFEquiv hk).symm

/-- **§§8, 10**: For every finite maximal code `X` over a nonempty alphabet satisfying Condition (4)
(in particular, every finite maximal prefix code), if `G(X)` is primitive and contains a
nontrivial solvable normal subgroup, then `G(X)` contains a full cycle (for all degrees,
including `d = 4`). -/
theorem primitive_solvable_normal_code_hasFullCycle {α Ω : Type*} [DecidableEq α] [Nonempty α]
    [Fintype Ω] [DecidableEq Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {G : Subgroup (Perm Ω)} (hG : IsCodeGroupOf X G)
    (hprim : IsPrimitivePerm G)
    (hsolv : ∃ N : Subgroup G, N ≠ ⊥ ∧ N.Normal ∧ Group.IsSolvable N)
    (hcond : SatisfiesCond4 G) :
    HasFullCycle G := by
  by_cases h4 : Fintype.card Ω = 4
  · exact degree_four_hasFullCycle hfin hmax hG h4
  · exact primitive_solvable_normal_hasFullCycle hprim hsolv hcond h4

/-- Shortest BFS path from state `0` to each state `0..73` in `alt10DFA`. -/
private def alt10WitnessPath : ℕ → List (Fin 2)
  | 0 => [] | 1 => [0] | 2 => [1] | 3 => [0, 0] | 4 => [0, 1]
  | 5 => [1, 0] | 6 => [1, 1] | 7 => [0, 0, 0] | 8 => [0, 0, 1] | 9 => [0, 1, 0]
  | 10 => [0, 1, 1] | 11 => [1, 0, 1] | 12 => [1, 1, 0] | 13 => [1, 1, 1]
  | 14 => [0, 0, 0, 0] | 15 => [0, 0, 1, 0] | 16 => [0, 0, 1, 1] | 17 => [0, 1, 0, 0]
  | 18 => [0, 1, 0, 1] | 19 => [0, 1, 1, 0] | 20 => [0, 1, 1, 1] | 21 => [1, 0, 1, 0]
  | 22 => [1, 1, 0, 1] | 23 => [1, 1, 1, 1] | 24 => [0, 0, 0, 0, 0] | 25 => [0, 0, 0, 0, 1]
  | 26 => [0, 0, 1, 1, 0] | 27 => [0, 0, 1, 1, 1] | 28 => [0, 1, 0, 0, 0] | 29 => [0, 1, 0, 0, 1]
  | 30 => [0, 1, 0, 1, 0] | 31 => [0, 1, 1, 0, 0] | 32 => [0, 1, 1, 0, 1] | 33 => [0, 1, 1, 1, 0]
  | 34 => [0, 1, 1, 1, 1] | 35 => [1, 0, 1, 0, 0] | 36 => [1, 1, 0, 1, 1]
  | 37 => [0, 0, 0, 0, 0, 1] | 38 => [0, 0, 0, 0, 1, 1] | 39 => [0, 0, 1, 1, 0, 1]
  | 40 => [0, 0, 1, 1, 1, 0] | 41 => [0, 1, 0, 0, 0, 0] | 42 => [0, 1, 0, 0, 1, 0]
  | 43 => [0, 1, 0, 0, 1, 1] | 44 => [0, 1, 0, 1, 0, 0] | 45 => [0, 1, 1, 0, 0, 0]
  | 46 => [0, 1, 1, 0, 1, 0] | 47 => [0, 1, 1, 1, 0, 0] | 48 => [0, 1, 1, 1, 0, 1]
  | 49 => [0, 1, 1, 1, 1, 1] | 50 => [0, 0, 0, 0, 0, 1, 0] | 51 => [0, 0, 0, 0, 1, 1, 0]
  | 52 => [0, 0, 0, 0, 1, 1, 1] | 53 => [0, 0, 1, 1, 0, 1, 0] | 54 => [0, 0, 1, 1, 1, 0, 1]
  | 55 => [0, 1, 0, 0, 0, 0, 0] | 56 => [0, 1, 0, 0, 1, 1, 0] | 57 => [0, 1, 0, 1, 0, 0, 0]
  | 58 => [0, 1, 1, 0, 0, 0, 0] | 59 => [0, 1, 1, 0, 1, 0, 0] | 60 => [0, 1, 1, 0, 1, 0, 1]
  | 61 => [0, 1, 1, 1, 0, 1, 1] | 62 => [0, 0, 0, 0, 1, 1, 0, 0] | 63 => [0, 0, 0, 0, 1, 1, 0, 1]
  | 64 => [0, 0, 0, 0, 1, 1, 1, 1] | 65 => [0, 0, 1, 1, 0, 1, 0, 1] | 66 => [0, 0, 1, 1, 1, 0, 1, 0]
  | 67 => [0, 1, 0, 0, 1, 1, 0, 1] | 68 => [0, 1, 1, 0, 1, 0, 0, 0]
  | 69 => [0, 0, 0, 0, 1, 1, 0, 1, 0] | 70 => [0, 0, 0, 0, 1, 1, 0, 1, 1]
  | 71 => [0, 0, 1, 1, 1, 0, 1, 0, 1] | 72 => [0, 1, 1, 0, 1, 0, 0, 0, 0]
  | 73 => [0, 0, 0, 0, 1, 1, 0, 1, 0, 1]
  | _ => []

theorem alt10_accessible : IsAccessible alt10DFA := fun q => by
  refine ⟨alt10WitnessPath q.val, Fin.ext ?_⟩
  rw [alt10DFA_run_val]
  have hall : ∀ q : Fin 74, alt10RunVal 0 (alt10WitnessPath q.val) = q.val := by decide
  exact hall q

/-- **§14 (Simultaneous equality `m_a = m_b = 20 = 2d` at degree 10)**:
The explicit 74-state binary prefix code `firstReturns alt10DFA` is a finite maximal prefix code
of degree `10` with Suschkewitch group `Alt_10` (no 10-cycle), and both letter orders equal `20`. -/
theorem alt10_simultaneous_equality :
    IsFiniteMaximalPrefixCode (firstReturns alt10DFA) ∧
    IsLetterOrder (firstReturns alt10DFA) 0 20 ∧
    IsLetterOrder (firstReturns alt10DFA) 1 20 ∧
    ∃ G : Subgroup (Perm (Fin 10)),
      IsCodeGroupOf (firstReturns alt10DFA) G ∧
      G = alternatingGroup (Fin 10) ∧
      ¬ HasFullCycle G := by
  have hcode := (firstReturns_isFiniteMaximalPrefixCode alt10DFA alt10DFA_eventuallyReturns).1
  have ⟨ha_ret, ha_min, hb_ret, hb_min⟩ := alt10_letter_orders
  have hmk_ord : ∀ (c : Fin 2),
      alt10DFA.run 0 (List.replicate 20 c) = 0 →
      (∀ i : ℕ, 0 < i → i < 20 → alt10DFA.run 0 (List.replicate i c) ≠ 0) →
      IsLetterOrder (firstReturns alt10DFA) c 20 := fun c hret hmin =>
    ⟨by omega, by
      intro h; have := congrArg List.length h; simp at this,
     hret, fun u hune hupre huneq => by
      obtain ⟨t, ht⟩ := hupre
      have hlen_lt : u.length < 20 := by
        have h1 := congrArg List.length ht; simp only [List.length_append, List.length_replicate] at h1
        have htn : t ≠ [] := fun h0 => huneq (by rw [h0, List.append_nil] at ht; exact ht)
        have := List.length_pos_of_ne_nil htn; omega
      have hu_eq : u = List.replicate u.length c := by
        have := congrArg (List.take u.length) ht
        rw [List.take_left, List.take_replicate] at this
        simpa [Nat.min_eq_left hlen_lt.le] using this
      rw [hu_eq]
      exact hmin u.length (List.length_pos_of_ne_nil hune) hlen_lt⟩
  have hcard10 : (alt10ImgSet 0).card = 10 := alt10ImgSet_card 0
  let e10 : {q : Fin 74 // q ∈ alt10ImgSet 0} ≃ Fin 10 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard10)
  have hG0 : IsCodeGroupOf (firstReturns alt10DFA)
      (dfaGroup alt10DFA (alt10ImgSet 0) alt10_isMinImage) :=
    isCodeGroupOf_firstReturns alt10DFA alt10_accessible alt10DFA_eventuallyReturns alt10_isMinImage
  have hG_map : (dfaGroup alt10DFA (alt10ImgSet 0) alt10_isMinImage).map
      (Equiv.permCongrHom e10).toMonoidHom = alternatingGroup (Fin 10) := by
    rw [alt10_group_eq_alternating]
    ext σ; constructor
    · rintro ⟨τ, hτ, rfl⟩
      rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hτ
      rw [Equiv.Perm.mem_alternatingGroup]
      change Equiv.Perm.sign (e10.permCongr τ) = 1
      rwa [Equiv.Perm.sign_permCongr e10 τ]
    · intro hσ
      refine ⟨e10.symm.permCongr σ, ?_, by ext x; simp [Equiv.permCongr_apply]⟩
      rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
      rw [Equiv.Perm.mem_alternatingGroup] at hσ
      rwa [Equiv.Perm.sign_permCongr e10.symm σ]
  refine ⟨hcode, hmk_ord 0 ha_ret ha_min, hmk_ord 1 hb_ret hb_min,
    alternatingGroup (Fin 10),
    hG_map ▸ isCodeGroupOf_map_permCongr hG0 e10, rfl,
    not_hasFullCycle_alternating_even (by simp; decide) (by simp)⟩

theorem satisfiesCond4_map_permCongr {Ω Ω' : Type*}
    {G : Subgroup (Perm Ω)} (hcond : SatisfiesCond4 G) (e : Ω ≃ Ω') :
    SatisfiesCond4 (G.map (Equiv.permCongrHom e).toMonoidHom) := by
  obtain ⟨m, hm, F, s, hFs, htrans⟩ := hcond
  refine ⟨m, hm, fun t => e (F t), fun y => s (e.symm y),
    fun y => by simp [hFs], fun t => ?_⟩
  obtain ⟨g, hg, hgt⟩ := htrans t
  refine ⟨e.permCongr g, ⟨g, hg, rfl⟩, fun y => ?_⟩
  change e (g (e.symm y)) = e (F (t + s (e.symm y)))
  exact congrArg e (hgt (e.symm y))

/-- **§9 (Prefix codes satisfy Condition (4))**: Every finite maximal prefix code represented
by a complete DFA `M` with `EventuallyReturns M` satisfies Condition (4) on any minimal image. -/
theorem prefix_code_satisfiesCond4 {α Q : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype Q] [DecidableEq Q] (M : CompleteDFA α Q) (hret : EventuallyReturns M)
    {D : Finset Q} (hD : IsMinImage M D) :
    SatisfiesCond4 (dfaGroup M D hD) := by
  obtain ⟨b⟩ := ‹Nonempty α›
  obtain ⟨N, hN⟩ := hret
  have hrep_pre : ∀ q : Q, ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ M.run q (List.replicate k b) = M.root := fun q => by
    obtain ⟨v, hne, hpre, hv⟩ := hN q (List.replicate N b) (by simp)
    have hle : v.length ≤ N := by have h := hpre.length_le; simpa using h
    have hv_rep : v = List.replicate v.length b := by
      apply List.ext_getElem (by simp)
      intro i hi1 _
      obtain ⟨t, ht⟩ := hpre
      have h := congrArg (fun z : List α => z[i]?) ht
      rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
          List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)] at h
      have h2 := Option.some.inj h
      rw [List.getElem_append_left hi1, List.getElem_replicate] at h2
      simpa [List.getElem_replicate] using h2
    exact ⟨v.length, List.length_pos_of_ne_nil hne, hle, hv_rep ▸ hv⟩
  obtain ⟨m, hm0, _, hm_ret⟩ := hrep_pre M.root
  have : NeZero m := ⟨hm0.ne'⟩
  have hb_absorb : ∃ N' : ℕ, ∀ q : Q, ∃ k : ℕ, k ≤ N' ∧ M.run q (List.replicate k b) = M.root :=
    ⟨N, fun q => let ⟨k, _, hle, hk⟩ := hrep_pre q; ⟨k, hle, hk⟩⟩
  exact dfaGroup_satisfiesCond4 M b m hm_ret hb_absorb hD

/-- **§11 (Unconditional degree-6 classification for all finite maximal prefix codes)**:
For any finite maximal prefix code `firstReturns M` of degree `6` whose Suschkewitch group
contains no `6`-cycle, the group is permutationally isomorphic to either the 36-element
even stabilizer of two triples or `Alt_6`. -/
theorem degree_six_prefix_code_classification {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hacc : IsAccessible M) (hret : EventuallyReturns M)
    {D : Finset Q} (hD : IsMinImage M D) (hcard : D.card = 6)
    (hno : ¬ HasFullCycle (dfaGroup M D hD)) :
    PermGroupIso (dfaGroup M D hD) evenStabTwoTriples ∨
    PermGroupIso (dfaGroup M D hD) (alternatingGroup (Fin 6)) := by
  let e6 : {q : Q // q ∈ D} ≃ Fin 6 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)
  let G6 : Subgroup (Perm (Fin 6)) := (dfaGroup M D hD).map (Equiv.permCongrHom e6).toMonoidHom
  have hcond : SatisfiesCond4 G6 :=
    satisfiesCond4_map_permCongr (prefix_code_satisfiesCond4 M hret hD) e6
  have hno6 : ¬ HasFullCycle G6 := mt (hasFullCycle_map_permCongr_iff e6).mp hno
  have htrans6 : IsTransitivePerm G6 := by
    have hG0 : IsCodeGroupOf (firstReturns M) (dfaGroup M D hD) :=
      isCodeGroupOf_firstReturns M hacc hret hD
    have hG6 : IsCodeGroupOf (firstReturns M) G6 := isCodeGroupOf_map_permCongr hG0 e6
    have hfmp := firstReturns_isFiniteMaximalPrefixCode M hret
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨m, hm⟩ := exists_letter_order_of_isMaximalCode hfmp.2.1.1 hfmp.2.1.2 a
    have : NeZero m := ⟨hm.1.ne'⟩
    obtain ⟨F⟩ := flower_doubleCyclicFactorization hfmp.2.1.1 hfmp.2.1.2 hm hG6
    intro x y
    exact ⟨F.g (F.pos y - F.pos x), F.g_mem _,
      (F.g_spec _ _ _).mpr ⟨-F.pos x, F.pos_R x, F.pos y, F.pos_C y, by ring⟩⟩
  have hlift : ∀ {H : Subgroup (Perm (Fin 6))}, PermGroupIso G6 H →
      PermGroupIso (dfaGroup M D hD) H := fun {H} ⟨φ, hφ⟩ =>
    ⟨e6.trans φ, fun g => by
      have hconv : (e6.trans φ).permCongr g = φ.permCongr (e6.permCongr g) := by
        ext x; simp [Equiv.permCongr_apply]
      rw [hconv, hφ]
      exact ⟨fun ⟨h, hh, hheq⟩ => (e6.permCongr.injective hheq) ▸ hh, fun hg => ⟨g, hg, rfl⟩⟩⟩
  exact (degree_six_classification htrans6 hcond hno6).imp hlift hlift

end FullCyclesInPrefixCodes
