module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.ThreeCycleGen
public import FullCyclesInPrefixCodes.DegreeFour
public import FullCyclesInPrefixCodes.AffineCondition
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option autoImplicit false

/-!
# Degree-six classification under Condition (4) (§11)

Proves unconditionally that if `G ≤ Perm (Fin 6)` is transitive, satisfies Condition (4)
(hence for **every** finite maximal prefix code of degree 6, and for every finite maximal code
of degree 6 with a letter of prime quotient `m / 6`), and has NO 6-cycle, then up to
relabeling (`PermGroupIso`):
- either `G ≅ evenStabTwoTriples` (order `36`, solvable, preserving two triples),
- or `G = alternatingGroup (Fin 6)` (order `360`, primitive, simple).

Structure of the proof (matching §11 of the paper):
1. `arc6Pt : Fin 6 → GF4 × GF4`: the 6-point arc `(1,w), (1,w²), (w,1), (w²,w²), (w,w), (w²,1)`
   with no 3 collinear points, and the affine actions of `V, T, J` generating `PGL_2(5)`.
2. `not_pgl2_5_cond4`: no subgroup of `⟨V, T, J⟩` satisfying Condition (4) avoids a 6-cycle
   (via `affine_test_mod_v2` in characteristic 2: two nonzero affine functions on the arc would
   each vanish at most twice, yet their zero sets cover all 6 points!).
3. `no_three_pairs_of_cond4`: Condition (4) + `¬ HasFullCycle G` excludes any invariant partition
   into 3 pairs.
4. `two_triples_eq_evenStabTwoTriples`: if `G` preserves 2 triples and avoids a 6-cycle (and 3
   pairs), then `G` is conjugate to `evenStabTwoTriples`.
5. `primitive_six_no_cycle_eq_alt`: if `G` is primitive, satisfies Condition (4), and avoids a
   6-cycle, then `G = alternatingGroup (Fin 6)`.
6. `degree_six_classification`: combining all cases (imprimitive partitions of 6 are only 3×2 or 2×3!).
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### Part 1: The 6-point arc in `GF4²` and the affine actions of `V, T, J` (§11) -/

/-- The 6-point arc in `GF4 × GF4` (`0,1,2,3,4,∞` encoded as `Fin 6`):
`(1,w), (1,w²), (w,1), (w²,w²), (w,w), (w²,1)`. -/
def arc6Pt (i : Fin 6) : GF4 × GF4 :=
  match i.val with
  | 0 => (GF4.one, GF4.w)
  | 1 => (GF4.one, GF4.w2)
  | 2 => (GF4.w, GF4.one)
  | 3 => (GF4.w2, GF4.w2)
  | 4 => (GF4.w, GF4.w)
  | _ => (GF4.w2, GF4.one)

/-- No three distinct points of `arc6Pt` are collinear over `GF4`! -/
theorem arc6Pt_noncollinear (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((arc6Pt j).1 - (arc6Pt i).1) * ((arc6Pt k).2 - (arc6Pt i).2) -
    ((arc6Pt j).2 - (arc6Pt i).2) * ((arc6Pt k).1 - (arc6Pt i).1) ≠ 0 := by
  revert i j k hij hik hjk
  decide

theorem arc6Pt_injective : Function.Injective arc6Pt := by
  decide

/-- The three generators `V = (0 1 2 3 4)`, `T = (∞ 0 1)(2 4 3)`, `J = (1 4)(2 3)` on `Fin 6`. -/
def pglV : Perm (Fin 6) where
  toFun i := match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0 | _ => 5
  invFun i := match i.val with | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 0 => 4 | _ => 5
  left_inv := by decide
  right_inv := by decide

def pglT : Perm (Fin 6) := c3 5 0 1 * c3 2 4 3

def pglJ : Perm (Fin 6) := Equiv.swap 1 4 * Equiv.swap 2 3

/-- Exact `GF4`-affine formulas for `V, T, J` on the 6-point arc! -/
theorem arc6Pt_pglV (i : Fin 6) :
    arc6Pt (pglV i) = (GF4.w2 * (arc6Pt i).2, GF4.w * ((arc6Pt i).1 + (arc6Pt i).2 + 1)) := by
  revert i; decide

theorem arc6Pt_pglT (i : Fin 6) :
    arc6Pt (pglT i) = (GF4.w2 * (arc6Pt i).1 + GF4.w * (arc6Pt i).2 + 1, GF4.w * (arc6Pt i).2) := by
  revert i; decide

theorem arc6Pt_pglJ (i : Fin 6) :
    arc6Pt (pglJ i) = (GF4.w2 * (arc6Pt i).2, GF4.w * (arc6Pt i).1) := by
  revert i; decide

/-- A `GF4`-affine map `GF4 × GF4 → E` (for any `GF4`-algebra `E`): `p ↦ a * p.1 + b * p.2 + c`. -/
def IsArc6Affine {E : Type*} [CommRing E] [Algebra GF4 E] (f : Fin 6 → E) : Prop :=
  ∃ a b c : E, ∀ i : Fin 6,
    f i = algebraMap GF4 E (arc6Pt i).1 * a + algebraMap GF4 E (arc6Pt i).2 * b + c

/-- Any `GF4`-affine function vanishing at 3 distinct points of the 6-point arc vanishes identically! -/
theorem arc6_affine_eq_zero_of_three_zeros {E : Type*} [Field E] [Algebra GF4 E]
    {f : Fin 6 → E} (hf : IsArc6Affine f)
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : f i = 0) (hj : f j = 0) (hk : f k = 0) :
    ∀ x : Fin 6, f x = 0 := by
  obtain ⟨a, b, c, hdef⟩ := hf
  have h1 := hdef i; rw [hi] at h1
  have h2 := hdef j; rw [hj] at h2
  have h3 := hdef k; rw [hk] at h3
  set xi := (arc6Pt i).1; set yi := (arc6Pt i).2
  set xj := (arc6Pt j).1; set yj := (arc6Pt j).2
  set xk := (arc6Pt k).1; set yk := (arc6Pt k).2
  let det : GF4 := (xj - xi) * (yk - yi) - (yj - yi) * (xk - xi)
  have hdet_ne : det ≠ 0 := arc6Pt_noncollinear i j k hij hik hjk
  have hdetE_ne : algebraMap GF4 E det ≠ 0 :=
    (map_ne_zero_iff (algebraMap GF4 E) (algebraMap GF4 E).injective).mpr hdet_ne
  have heq1 : algebraMap GF4 E (xj - xi) * a + algebraMap GF4 E (yj - yi) * b = 0 := by
    simp only [map_sub]
    linear_combination h1 - h2
  have heq2 : algebraMap GF4 E (xk - xi) * a + algebraMap GF4 E (yk - yi) * b = 0 := by
    simp only [map_sub]
    linear_combination h1 - h3
  have ha0 : a = 0 := by
    have : algebraMap GF4 E det * a = 0 := by
      dsimp [det]; simp only [map_sub, map_mul] at heq1 heq2 ⊢
      linear_combination (algebraMap GF4 E yk - algebraMap GF4 E yi) * heq1 - (algebraMap GF4 E yj - algebraMap GF4 E yi) * heq2
    exact (mul_eq_zero.mp this).resolve_left hdetE_ne
  have hb0 : b = 0 := by
    have : algebraMap GF4 E det * b = 0 := by
      dsimp [det]; simp only [map_sub, map_mul] at heq1 heq2 ⊢
      linear_combination (algebraMap GF4 E xj - algebraMap GF4 E xi) * heq2 - (algebraMap GF4 E xk - algebraMap GF4 E xi) * heq1
    exact (mul_eq_zero.mp this).resolve_left hdetE_ne
  have hc0 : c = 0 := by simpa [ha0, hb0] using h1.symm
  intro x; rw [hdef x, ha0, hb0, hc0]; simp

/-- The `pglV`, `pglT`, `pglJ` permutations preserve `IsArc6Affine` under precomposition! -/
theorem isArc6Affine_comp_pglV {E : Type*} [CommRing E] [Algebra GF4 E]
    {f : Fin 6 → E} (hf : IsArc6Affine f) : IsArc6Affine (f ∘ pglV) := by
  obtain ⟨a, b, c, hdef⟩ := hf
  refine ⟨algebraMap GF4 E GF4.w * b,
    algebraMap GF4 E GF4.w2 * a + algebraMap GF4 E GF4.w * b,
    algebraMap GF4 E GF4.w * b + c, fun i => ?_⟩
  simp only [Function.comp_apply, hdef (pglV i), arc6Pt_pglV, map_mul, map_add, map_one]
  ring

theorem isArc6Affine_comp_pglT {E : Type*} [CommRing E] [Algebra GF4 E]
    {f : Fin 6 → E} (hf : IsArc6Affine f) : IsArc6Affine (f ∘ pglT) := by
  obtain ⟨a, b, c, hdef⟩ := hf
  refine ⟨algebraMap GF4 E GF4.w2 * a,
    algebraMap GF4 E GF4.w * a + algebraMap GF4 E GF4.w * b,
    a + c, fun i => ?_⟩
  simp only [Function.comp_apply, hdef (pglT i), arc6Pt_pglT, map_mul, map_add, map_one]
  ring

theorem isArc6Affine_comp_pglJ {E : Type*} [CommRing E] [Algebra GF4 E]
    {f : Fin 6 → E} (hf : IsArc6Affine f) : IsArc6Affine (f ∘ pglJ) := by
  obtain ⟨a, b, c, hdef⟩ := hf
  refine ⟨algebraMap GF4 E GF4.w * b, algebraMap GF4 E GF4.w2 * a, c, fun i => ?_⟩
  simp only [Function.comp_apply, hdef (pglJ i), arc6Pt_pglJ, map_mul]
  ring

/-- The subgroup `pgl2_5 = ⟨pglV, pglT, pglJ⟩` of `Perm (Fin 6)`. -/
def pgl2_5 : Subgroup (Perm (Fin 6)) :=
  Subgroup.closure ({pglV, pglT, pglJ} : Set (Perm (Fin 6)))

theorem pgl2_5_preserves_affine {E : Type*} [CommRing E] [Algebra GF4 E]
    {g : Perm (Fin 6)} (hg : g ∈ pgl2_5) {f : Fin 6 → E} (hf : IsArc6Affine f) :
    IsArc6Affine (f ∘ g) := by
  induction hg using Subgroup.closure_induction generalizing f with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact isArc6Affine_comp_pglV hf
    · exact isArc6Affine_comp_pglT hf
    · exact isArc6Affine_comp_pglJ hf
  | one => exact hf
  | mul x y _ _ ihx ihy => exact ihy (ihx hf)
  | inv x _ ihx =>
    -- Since `Perm (Fin 6)` is finite, `x⁻¹ = x ^ (orderOf x - 1)`!
    have hfin : 0 < orderOf x := orderOf_pos x
    have hinv_eq : x⁻¹ = x ^ (orderOf x - 1) := by
      have : x * x ^ (orderOf x - 1) = 1 := by
        rw [← pow_succ', show orderOf x - 1 + 1 = orderOf x by omega, pow_orderOf_eq_one]
      exact (eq_inv_of_mul_eq_one_right this).symm
    have hpow : ∀ n : ℕ, ∀ h : Fin 6 → E, IsArc6Affine h → IsArc6Affine (h ∘ ⇑(x ^ n)) := by
      intro n
      induction n with
      | zero => intro h hh; simpa using hh
      | succ n ihn =>
        intro h hh
        have : h ∘ ⇑(x ^ (n + 1)) = (h ∘ ⇑x) ∘ ⇑(x ^ n) := by
          funext i; simp [pow_succ']
        rw [this]
        exact ihn (h ∘ ⇑x) (ihx hh)
    rw [hinv_eq]
    exact hpow (orderOf x - 1) f hf

/-! ### Part 2: Excluding 3 pairs under Condition (4) (§11) -/

/-- A subgroup `G ≤ Perm (Fin 6)` satisfying Condition (4) without a 6-cycle cannot preserve
any partition into 3 pairs! -/
theorem no_three_pairs_of_cond4 {G : Subgroup (Perm (Fin 6))}
    (htrans : IsTransitivePerm G) (hcond : SatisfiesCond4 G) (hno : ¬ HasFullCycle G)
    (P : Fin 6 → Fin 6)
    (hP_inv : ∀ x, P (P x) = x) (hP_ne : ∀ x, P x ≠ x)
    (hP_pres : ∀ g ∈ G, ∀ x, g (P x) = P (g x)) : False := by
  classical
  obtain ⟨C⟩ := satisfiesCond4_normalize hcond
  have : NeZero C.n := C.neZero
  let _ : Fintype G := Fintype.ofFinite G
  -- Step 1: `τ = g_{s(P 0) - s(0)} ∈ G` equals `P` on ALL of `Fin 6`!
  let δ : ZMod C.n := C.s (P 0) - C.s 0
  have hFP : ∀ j : ZMod C.n, C.F (j + δ) = P (C.F j) := fun j => by
    obtain ⟨g, hg, hgx⟩ := C.shift_mem (j - C.s 0)
    have h1 : g 0 = C.F j := by
      have := hgx 0; simpa [sub_add_cancel] using this
    have h2 : g (P 0) = C.F (j + δ) := by
      have := hgx (P 0)
      rw [show (j - C.s 0) + C.s (P 0) = j + δ by dsimp [δ]; ring] at this
      exact this
    rw [← h2, hP_pres g hg 0, h1]
  obtain ⟨τ, hτ_mem, hτ_act⟩ := C.shift_mem δ
  have hτ_eq_P : ∀ x : Fin 6, τ x = P x := fun x => by
    rw [hτ_act x, add_comm, hFP (C.s x), C.F_s]
  -- Step 2: `τ` commutes with every `g ∈ G`, has order 2, and moves every point!
  have hτ_comm : ∀ g ∈ G, g * τ = τ * g := fun g hg => by
    ext x; simp [Perm.mul_apply, hτ_eq_P, hP_pres g hg x]
  have hτ_sq : τ ^ 2 = 1 := by
    ext x; simp [pow_two, hτ_eq_P, hP_inv]
  -- Step 3: Since `G` acts transitively on the 3 blocks (`{x, P x}`), `3 ∣ |G|`.
  -- By Cauchy's theorem, `G` contains an element `h` of order 3!
  have h3_dvd : 3 ∣ Fintype.card G := by
    -- Orbit of `0` has size `6`, so `6 ∣ |G|`, hence `3 ∣ |G|`!
    have h6_dvd : 6 ∣ Fintype.card G := by
      let stab : Subgroup G :=
        { carrier := {g : G | g.1 0 = 0}
          mul_mem' := fun {a b} ha hb => by change a.1 (b.1 0) = 0; rw [hb, ha]
          one_mem' := rfl
          inv_mem' := fun {a} ha => by
            change a.1⁻¹ 0 = 0; exact (a.1.symm_apply_eq.mpr ha.symm) }
      have hidx : stab.index = 6 := by
        let φ : G ⧸ stab → Fin 6 := Quotient.lift (fun g => g.1 0) fun a b hab => by
          have : (a⁻¹ * b) ∈ stab := QuotientGroup.leftRel_apply.mp hab
          change (a.1⁻¹ * b.1) 0 = 0 at this
          have := congrArg a.1 this
          simpa [Perm.mul_apply, Equiv.Perm.inv_def] using this.symm
        have hbij : Function.Bijective φ := by
          refine ⟨fun q₁ q₂ heq => ?_, fun y => ?_⟩
          · refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) heq
            refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
            change (a.1⁻¹ * b.1) 0 = 0
            change a.1 0 = b.1 0 at hab
            rw [Perm.mul_apply, ← hab, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          · obtain ⟨g, hg, hgy⟩ := htrans 0 y
            exact ⟨Quotient.mk _ ⟨g, hg⟩, hgy⟩
        have := Fintype.card_of_bijective hbij
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, this, Fintype.card_fin]
      have hmul := Subgroup.card_mul_index stab
      rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
      exact ⟨Fintype.card stab, hmul.symm.trans (mul_comm _ 6)⟩
    exact dvd_trans (by decide : 3 ∣ 6) h6_dvd
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨⟨h, hh_mem⟩, hh_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd
  have hord_h : orderOf h = 3 := by
    have : orderOf (⟨h, hh_mem⟩ : G) = orderOf h := Subgroup.orderOf_mk _ _
    omega
  -- `h` has order 3, commutes with `τ` (order 2, fixed-point-free preserving pairs).
  -- Either `h` fixes NO point (so `h` is two 3-cycles, and `h * τ` is a **6-cycle**!),
  -- or `h` fixes a pair `{x, P x}` (a single 3-cycle? Wait: a 3-cycle commutes with `τ`,
  -- impossible because `h` fixes `x` ⇒ `h (P x) = P x`, so fixed set has even size `2`,
  -- and moving 4 points with order 3 leaves 1 more fixed point — impossible! So `h` fixes 0 points!).
  have hh_no_fix : ∀ x : Fin 6, h x ≠ x := by
    intro x hfx
    have hfpx : h (P x) = P x := by rw [hP_pres h hh_mem x, hfx]
    have hpow3 : h ^ 3 = 1 := by rw [← hord_h, pow_orderOf_eq_one]
    have hne_id : h ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hord_h; omega
    -- Move a point `y` with `h y ≠ y`. Then `{y, h y, h^2 y}` has size 3, disjoint from `{x, P x}`.
    have hex_y : ∃ y : Fin 6, h y ≠ y := by
      by_contra hall; push Not at hall; exact hne_id (Equiv.ext hall)
    obtain ⟨y, hy⟩ := hex_y
    have hhy : h (h y) ≠ y := fun h2 => by
      have : h y = y := by
        have := congrArg h h2
        rw [show h (h (h y)) = (h ^ 3) y by simp [pow_succ'], hpow3] at this
        exact this.symm
      exact hy this
    have h12 : h y ≠ h (h y) := fun h2 => hy (h.injective h2.symm)
    have hcard5 : ({x, P x, y, h y, h (h y)} : Finset (Fin 6)).card = 5 := by
      have hx0 : x ≠ y := fun he => hy (by rw [← he, hfx])
      have hx1 : x ≠ h y := fun he => hx0 (h.injective (hfx.trans he))
      have hx2 : x ≠ h (h y) := fun he => hx1 (h.injective (hfx.trans he))
      have hp0 : P x ≠ y := fun he => hy (by rw [← he, hfpx])
      have hp1 : P x ≠ h y := fun he => hp0 (h.injective (hfpx.trans he))
      have hp2 : P x ≠ h (h y) := fun he => hp1 (h.injective (hfpx.trans he))
      simp [(hP_ne x).symm, hx0, hx1, hx2, hp0, hp1, hp2, hy.symm, hhy.symm, h12]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show (Finset.univ \ ({x, P x, y, h y, h (h y)} : Finset (Fin 6))).card = 1 by
      rw [Finset.card_sdiff, Finset.inter_univ, hcard5]; simp)
    have hz_not : z ∉ ({x, P x, y, h y, h (h y)} : Finset (Fin 6)) := fun hm => by
      have := (hz ▸ Finset.mem_singleton_self z : z ∈ _)
      simp [hm] at this
    -- Since `h` fixes `{x, P x}` and permutes `{y, h y, h^2 y}`, `h` must fix `z`!
    -- Therefore `P z` must also be fixed by `h`, so `P z = z` — contradicting `hP_ne z`!
    have hgz : h z = z := by
      have hm : h z ∈ ({x, P x, y, h y, h (h y), z} : Finset (Fin 6)) :=
        Finset.eq_univ_of_card ({x, P x, y, h y, h (h y), z} : Finset (Fin 6)) (by
          have : ({x, P x, y, h y, h (h y), z} : Finset (Fin 6)) =
              insert z {x, P x, y, h y, h (h y)} := by ext u; simp [or_comm, or_left_comm]
          rw [this, Finset.card_insert_of_notMem hz_not, hcard5]; rfl) ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1
      · exact absurd (h.injective (h1.trans hfx.symm)) (fun he => hz_not (by simp [he]))
      · exact absurd (h.injective (h1.trans hfpx.symm)) (fun he => hz_not (by simp [he]))
      · have h3y : (h ^ 3) y = y := congrFun (congrArg DFunLike.coe hpow3) y
        have h' : h (h (h y)) = y := by simpa [pow_succ', pow_two] using h3y
        exact absurd (h.injective (h1.trans h'.symm)) (fun he => hz_not (by simp [he]))
      · exact absurd (h.injective h1) (fun he => hz_not (by simp [he]))
      · exact absurd (h.injective h1) (fun he => hz_not (by simp [he]))
      · exact h1
    -- Now `P z ∈ {y, h y, h^2 y}` (since `P z ∉ {x, P x}` and `P z ≠ z`),
    -- so `P z` is NOT fixed by `h`, contradicting `h (P z) = P (h z) = P z`!
    have hpz_mem : P z ∈ ({x, P x, y, h y, h (h y), z} : Finset (Fin 6)) :=
      Finset.eq_univ_of_card ({x, P x, y, h y, h (h y), z} : Finset (Fin 6)) (by
        have : ({x, P x, y, h y, h (h y), z} : Finset (Fin 6)) =
            insert z {x, P x, y, h y, h (h y)} := by ext u; simp [or_comm, or_left_comm]
        rw [this, Finset.card_insert_of_notMem hz_not, hcard5]; rfl) ▸ Finset.mem_univ _
    have hfpz : h (P z) = P z := by rw [hP_pres h hh_mem z, hgz]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpz_mem
    rcases hpz_mem with he | he | he | he | he | he
    · exact hz_not (by rw [← hP_inv z, he]; simp)
    · exact hz_not (by rw [← hP_inv z, he, hP_inv]; simp)
    · exact hy (by rw [← he, hfpz])
    · exact hy (h.injective (by rw [← he, hfpz]))
    · exact hy (h.injective (h.injective (by rw [← he, hfpz])))
    · exact hP_ne z he
  -- Now `f := h * τ ∈ G` is a 6-cycle!
  let f : Perm (Fin 6) := h * τ
  have hf_mem : f ∈ G := G.mul_mem hh_mem hτ_mem
  have hcomm : h * τ = τ * h := hτ_comm h hh_mem
  have hcomm_pow : ∀ m : ℕ, τ ^ m * h = h * τ ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, mul_assoc, ← hcomm, ← mul_assoc, ihm, mul_assoc]
  have hf_pow : ∀ n : ℕ, f ^ n = h ^ n * τ ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, show f = h * τ from rfl, pow_succ, pow_succ]
      calc h ^ n * τ ^ n * (h * τ) = h ^ n * (τ ^ n * h) * τ := by simp [mul_assoc]
        _ = h ^ n * (h * τ ^ n) * τ := by rw [hcomm_pow n]
        _ = h ^ n * h * (τ ^ n * τ) := by simp [mul_assoc]
  have h3h : h ^ 3 = 1 := by rw [← hord_h, pow_orderOf_eq_one]
  -- For every `x : Fin 6`, the orbit `{x, h x, h^2 x, τ x, h (τ x), h^2 (τ x)}` has size 6!
  have horbit_eq : ∀ x : Fin 6,
      x ∈ ({0, h 0, (h ^ 2) 0, τ 0, h (τ 0), (h ^ 2) (τ 0)} : Finset (Fin 6)) := by
    -- Show `P 0 ∉ {0, h 0, h^2 0}`!
    have hP0_not : P 0 ≠ 0 ∧ P 0 ≠ h 0 ∧ P 0 ≠ (h ^ 2) 0 := by
      refine ⟨hP_ne 0, ?_, ?_⟩
      · intro he
        -- If `P 0 = h 0`, then `h^2 0 = h (P 0) = P (h 0) = P (P 0) = 0`, contradicting `hh_no_fix`!
        have h20 : (h ^ 2) 0 = 0 := by
          rw [pow_two, Perm.mul_apply, ← he, hP_pres h hh_mem 0, ← he, hP_inv]
        have : h 0 = 0 := by
          have := congrArg h h20
          rw [show h ((h ^ 2) 0) = (h ^ 3) 0 by simp [pow_succ'], h3h] at this
          exact this.symm
        exact hh_no_fix 0 this
      · intro he
        -- If `P 0 = h^2 0`, then `h 0 = h^3 (h 0) = h (P 0) = P (h 0) ...` ⇒ `h^4 0 = 0` ⇒ `h 0 = 0`!
        have h40 : h ((h ^ 2) 0) = P (h 0) := by rw [← he, hP_pres h hh_mem 0]
        have h0_eq : 0 = P (h 0) := by
          rwa [show h ((h ^ 2) 0) = (h ^ 3) 0 by simp [pow_succ'], h3h] at h40
        have : h 0 = P 0 := by
          have := congrArg P h0_eq
          rw [hP_inv] at this; exact this.symm
        have h20 : (h ^ 2) 0 = 0 := by
          rw [pow_two, Perm.mul_apply, this, hP_pres h hh_mem 0, this, hP_inv]
        have : h 0 = 0 := by
          have := congrArg h h20
          rw [show h ((h ^ 2) 0) = (h ^ 3) 0 by simp [pow_succ'], h3h] at this
          exact this.symm
        exact hh_no_fix 0 this
    have h01 : h 0 ≠ 0 := hh_no_fix 0
    have h02 : (h ^ 2) 0 ≠ 0 := fun h2 => by
      have : h 0 = 0 := by
        have := congrArg h h2
        rw [show h ((h ^ 2) 0) = (h ^ 3) 0 by simp [pow_succ'], h3h] at this
        exact this.symm
      exact h01 this
    have h12 : h 0 ≠ (h ^ 2) 0 := fun he => h01 (h.injective (by simpa [pow_two] using he.symm))
    have ht_eq : ∀ u, τ u = P u := hτ_eq_P
    have hcard6 : ({0, h 0, (h ^ 2) 0, τ 0, h (τ 0), (h ^ 2) (τ 0)} : Finset (Fin 6)).card = 6 := by
      have hno_c : ∀ i j : Fin 3, (h ^ i.val) 0 ≠ (h ^ j.val) (P 0) := fun i j he => by
        have hmul := congrArg (h ^ (3 - j.val)) he
        have hpow_l : (h ^ (3 - j.val)) ((h ^ i.val) 0) = (h ^ ((3 - j.val + i.val) % 3)) 0 := by
          rw [← Perm.mul_apply, ← pow_add]
          have hmod := Nat.div_add_mod (3 - j.val + i.val) 3
          conv_lhs => rw [← hmod, pow_add, pow_mul, h3h, one_pow, one_mul]
        have hpow_r : (h ^ (3 - j.val)) ((h ^ j.val) (P 0)) = P 0 := by
          rw [← Perm.mul_apply, ← pow_add, show 3 - j.val + j.val = 3 by omega, h3h, Perm.one_apply]
        rw [hpow_l, hpow_r] at hmul
        have hm_cases : (3 - j.val + i.val) % 3 = 0 ∨ (3 - j.val + i.val) % 3 = 1 ∨
            (3 - j.val + i.val) % 3 = 2 := by omega
        rcases hm_cases with hm | hm | hm <;> rw [hm] at hmul
        · exact hP0_not.1 hmul.symm
        · exact hP0_not.2.1 (by simpa using hmul.symm)
        · exact hP0_not.2.2 hmul.symm
      have h0_t0 : 0 ≠ P 0 := by simpa using hno_c 0 0
      have h0_t1 : 0 ≠ h (P 0) := by simpa using hno_c 0 1
      have h0_t2 : 0 ≠ (h ^ 2) (P 0) := by simpa using hno_c 0 2
      have h1_t0 : h 0 ≠ P 0 := by simpa using hno_c 1 0
      have h1_t1 : h 0 ≠ h (P 0) := by simpa using hno_c 1 1
      have h1_t2 : h 0 ≠ (h ^ 2) (P 0) := by simpa using hno_c 1 2
      have h2_t0 : (h ^ 2) 0 ≠ P 0 := by simpa using hno_c 2 0
      have h2_t1 : (h ^ 2) 0 ≠ h (P 0) := by simpa using hno_c 2 1
      have h2_t2 : (h ^ 2) 0 ≠ (h ^ 2) (P 0) := by simpa using hno_c 2 2
      have ht01 : h (P 0) ≠ P 0 := hh_no_fix (P 0)
      have ht02 : (h ^ 2) (P 0) ≠ P 0 := fun he => by
        have : h (P 0) = P 0 := by
          have := congrArg h he
          rw [show h ((h ^ 2) (P 0)) = (h ^ 3) (P 0) by simp [pow_succ'], h3h] at this
          exact this.symm
        exact ht01 this
      have ht12 : h (P 0) ≠ (h ^ 2) (P 0) := fun he => ht01 (h.injective (by simpa [pow_two] using he.symm))
      simp [ht_eq, h01.symm, h02.symm, h12, ht01.symm, ht02.symm, ht12,
        h0_t0, h0_t1, h0_t2, h1_t0, h1_t1, h1_t2, h2_t0, h2_t1, h2_t2]
    intro x
    exact Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hcard6) ▸ Finset.mem_univ x
  -- Since `f = h * τ` has `f^0=1, f^1=hτ, f^2=h^2, f^3=τ, f^4=h, f^5=h^2τ`, `f` is a **6-cycle**!
  have hcomm0 : h (τ 0) = τ (h 0) := by
    have := congrFun (congrArg DFunLike.coe hcomm) 0
    simpa [Perm.mul_apply] using this
  have hf_to_pow : ∀ x : Fin 6, ∃ n : ℕ, (f ^ n) 0 = x := fun x => by
    have hm := horbit_eq x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨4, by simp [hf_pow, show h ^ 4 = h by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, h3h, one_mul, pow_one],
        show τ ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hτ_sq, one_pow]]⟩
    · exact ⟨2, by simp [hf_pow, hτ_sq]⟩
    · exact ⟨3, by simp [hf_pow, h3h, show τ ^ 3 = τ by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hτ_sq, one_mul, pow_one]]⟩
    · exact ⟨1, by simp [f, hcomm0]⟩
    · exact ⟨5, by simp [hf_pow, show h ^ 5 = h ^ 2 by rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, h3h, one_mul],
        show τ ^ 5 = τ by rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_add, pow_mul, hτ_sq, one_pow, one_mul, pow_one]]⟩
  have hf6 : f ^ 6 = 1 := by
    have h6h : h ^ 6 = 1 := by calc h ^ 6 = (h ^ 3) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [h3h, one_pow]
    have h6t : τ ^ 6 = 1 := by calc τ ^ 6 = (τ ^ 2) ^ 3 := by rw [← pow_mul]
      _ = 1 := by rw [hτ_sq, one_pow]
    rw [hf_pow, h6h, h6t, mul_one]
  exact hno ⟨f, hf_mem, fun x y => by
    obtain ⟨n, rfl⟩ := hf_to_pow x
    obtain ⟨m, rfl⟩ := hf_to_pow y
    refine ⟨m + 6 * n - n, ?_⟩
    rw [← Perm.mul_apply, ← pow_add, show m + 6 * n - n + n = m + 6 * n by omega,
      pow_add, pow_mul, hf6, one_pow, mul_one]⟩

/-! ### Part 3: Excluding `PGL(2,5)` under Condition (4) (§11) -/

/-- No transitive subgroup of `pgl2_5` satisfies Condition (4). -/
theorem not_pgl2_5_cond4 {G : Subgroup (Perm (Fin 6))}
    (hle : G ≤ pgl2_5) (hcond : SatisfiesCond4 G) : False := by
  classical
  obtain ⟨C⟩ := satisfiesCond4_normalize hcond
  have : NeZero C.n := C.neZero
  have h6_dvd : 6 ∣ C.n := by simpa using C.card_dvd
  have h2_dvd : 2 ∣ C.n := dvd_trans (by decide : 2 ∣ 6) h6_dvd
  -- Factor `C.n = 2 ^ a * h` with `a ≥ 1` and `¬ 2 ∣ h`.
  have hex_fac : ∀ m : ℕ, 0 < m → ∃ a h : ℕ, ¬ 2 ∣ h ∧ m = 2 ^ a * h := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases h2m : 2 ∣ m
      · obtain ⟨m', hm'⟩ := h2m
        obtain ⟨a, h, hnd, heq⟩ := ih m' (by omega) (by omega)
        exact ⟨a + 1, h, hnd, by rw [hm', heq, pow_succ']; ring⟩
      · exact ⟨0, m, h2m, by simp⟩
  obtain ⟨a, h, hndvd, hn_eq⟩ := hex_fac C.n (NeZero.pos C.n)
  have ha1 : 1 ≤ a := by
    by_contra h0; have : a = 0 := by omega
    rw [this, pow_zero, one_mul] at hn_eq
    exact hndvd (hn_eq ▸ h2_dvd)
  have : CharP GF4 2 := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro hn
      by_contra hnd
      have hodd : n % 2 = 1 := by omega
      have h1 : (n : GF4) = (1 : GF4) := by
        rw [← Nat.div_add_mod n 2, hodd]; push_cast
        rw [show (2 : GF4) = 0 by decide, zero_mul, zero_add]
      rw [h1] at hn; exact one_ne_zero hn
    · rintro ⟨k, rfl⟩; push_cast
      rw [show (2 : GF4) = 0 by decide, zero_mul]
  -- Every `g ∈ G ≤ pgl2_5` acts as a `GF4`-affine map on `arc6Pt`!
  have haff : ∀ g ∈ G, ∃ (L : (GF4 × GF4) →ₗ[GF4] (GF4 × GF4)) (c : GF4 × GF4),
      ∀ x : Fin 6, arc6Pt (g x) = L (arc6Pt x) + c := by
    intro g hg
    have hcomp1 : IsArc6Affine (fun x => (arc6Pt (g x)).1) :=
      pgl2_5_preserves_affine (E := GF4) (hle hg) (f := fun x => (arc6Pt x).1) ⟨1, 0, 0, fun x => by
        show (arc6Pt x).1 = algebraMap GF4 GF4 (arc6Pt x).1 * 1 + algebraMap GF4 GF4 (arc6Pt x).2 * 0 + 0
        simp⟩
    have hcomp2 : IsArc6Affine (fun x => (arc6Pt (g x)).2) :=
      pgl2_5_preserves_affine (E := GF4) (hle hg) (f := fun x => (arc6Pt x).2) ⟨0, 1, 0, fun x => by
        show (arc6Pt x).2 = algebraMap GF4 GF4 (arc6Pt x).1 * 0 + algebraMap GF4 GF4 (arc6Pt x).2 * 1 + 0
        simp⟩
    obtain ⟨a1, b1, c1, h1⟩ := hcomp1
    obtain ⟨a2, b2, c2, h2⟩ := hcomp2
    let L : (GF4 × GF4) →ₗ[GF4] (GF4 × GF4) :=
      { toFun := fun v => (v.1 * a1 + v.2 * b1, v.1 * a2 + v.2 * b2)
        map_add' := fun u v => Prod.ext (by dsimp; ring) (by dsimp; ring)
        map_smul' := fun r v => Prod.ext (by dsimp; ring) (by dsimp; ring) }
    refine ⟨L, (c1, c2), fun x => Prod.ext ?_ ?_⟩
    · show (arc6Pt (g x)).1 = (arc6Pt x).1 * a1 + (arc6Pt x).2 * b1 + c1
      simpa using h1 x
    · show (arc6Pt (g x)).2 = (arc6Pt x).1 * a2 + (arc6Pt x).2 * b2 + c2
      simpa using h2 x
  obtain ⟨E, hFE, hAE, α, hα_ne, _, L, c, hLc⟩ :=
    affine_test_mod_vP_succ C arc6Pt arc6Pt_injective haff Nat.prime_two ha1 hndvd hn_eq
  let _ : Field E := hFE
  let _ : Algebra GF4 E := hAE
  have hP_pos : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by decide)
  let j1 : Fin (2 ^ (a - 1) + 1) := ⟨1, by omega⟩
  let f0 : Fin 6 → E := fun x => α ^ (C.s x).val
  let f1 : Fin 6 → E := fun x => α ^ (C.s x).val * (((C.s x).val % 2 : ℕ) : E)
  have hf0_aff : IsArc6Affine f0 := by
    let j0 : Fin (2 ^ (a - 1) + 1) := ⟨0, by omega⟩
    let L0 := (LinearMap.proj j0).comp L
    let e1 : GF4 × GF4 := (1, 0)
    let e2 : GF4 × GF4 := (0, 1)
    refine ⟨L0 e1, L0 e2, c j0, fun x => ?_⟩
    have hv : arc6Pt x = (arc6Pt x).1 • e1 + (arc6Pt x).2 • e2 := by ext <;> simp [e1, e2]
    have hx := hLc x j0
    simp only [j0, Nat.choose_zero_right, Nat.cast_one, mul_one] at hx
    show f0 x = _
    calc f0 x = L0 (arc6Pt x) + c j0 := hx.symm
      _ = L0 ((arc6Pt x).1 • e1 + (arc6Pt x).2 • e2) + c j0 := by rw [← hv]
      _ = algebraMap GF4 E (arc6Pt x).1 * L0 e1 + algebraMap GF4 E (arc6Pt x).2 * L0 e2 + c j0 := by
          rw [map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
  have hf1_aff : IsArc6Affine f1 := by
    let L1 := (LinearMap.proj j1).comp L
    let e1 : GF4 × GF4 := (1, 0)
    let e2 : GF4 × GF4 := (0, 1)
    have hcharE : (2 : E) = 0 := by
      have := congrArg (algebraMap GF4 E) (show (2 : GF4) = 0 by decide)
      rwa [map_ofNat, map_zero] at this
    refine ⟨L1 e1, L1 e2, c j1, fun x => ?_⟩
    have hv : arc6Pt x = (arc6Pt x).1 • e1 + (arc6Pt x).2 • e2 := by ext <;> simp [e1, e2]
    have hx := hLc x j1
    simp only [j1, Nat.choose_one_right] at hx
    have hmod : (((C.s x).val : ℕ) : E) = (((C.s x).val % 2 : ℕ) : E) := by
      conv_lhs => rw [← Nat.div_add_mod (C.s x).val 2]
      push_cast; rw [hcharE, zero_mul, zero_add]
    rw [hmod] at hx
    show f1 x = _
    calc f1 x = L1 (arc6Pt x) + c j1 := hx.symm
      _ = L1 ((arc6Pt x).1 • e1 + (arc6Pt x).2 • e2) + c j1 := by rw [← hv]
      _ = algebraMap GF4 E (arc6Pt x).1 * L1 e1 + algebraMap GF4 E (arc6Pt x).2 * L1 e2 + c j1 := by
          rw [map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
  have hg_aff : IsArc6Affine (fun x => f0 x - f1 x) := by
    obtain ⟨a0, b0, c0, h0⟩ := hf0_aff
    obtain ⟨a1, b1, c1, h1⟩ := hf1_aff
    refine ⟨a0 - a1, b0 - b1, c0 - c1, fun x => ?_⟩
    dsimp only; rw [h0 x, h1 x]; ring
  -- Neither `f1` nor `f0 - f1` vanishes identically: `0 ∈ range s`, and `range s` generates `ZMod C.n` (even order)!
  obtain ⟨x0, hx0⟩ := C.has_zero
  have hg_ne0 : f0 x0 - f1 x0 ≠ 0 := by
    simp [f0, f1, hx0]
  have hex_odd : ∃ x1 : Fin 6, (C.s x1).val % 2 = 1 := by
    by_contra hall; push Not at hall
    let H2 : AddSubgroup (ZMod C.n) :=
      { carrier := {z : ZMod C.n | 2 ∣ z.val}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv => by
          change 2 ∣ (u + v).val
          rw [ZMod.val_add]
          exact (Nat.dvd_mod_iff h2_dvd).mpr (Nat.dvd_add hu hv)
        neg_mem' := fun {u} hu => by
          change 2 ∣ (-u).val
          by_cases hu0 : u = 0
          · simp [hu0]
          · rw [ZMod.neg_val, ite_eq_right hu0]
            exact Nat.dvd_sub h2_dvd hu }
    have hsub : AddSubgroup.closure (Set.range C.s) ≤ H2 := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact Nat.dvd_of_mod_eq_zero (by have := hall x; omega)
    rw [C.s_generates] at hsub
    have h1 : 2 ∣ (1 : ZMod C.n).val := hsub (AddSubgroup.mem_top _)
    have h1_lt : 1 < C.n := by have := Nat.le_of_dvd (NeZero.pos C.n) h2_dvd; omega
    have : Fact (1 < C.n) := ⟨h1_lt⟩
    rw [ZMod.val_one C.n] at h1
    omega
  obtain ⟨x1, hx1⟩ := hex_odd
  have hf1_ne0 : f1 x1 ≠ 0 := by
    simp [f1, hx1, pow_ne_zero _ hα_ne]
  -- Each of `Z1 = {x | f1 x = 0}` and `Z0 = {x | f0 x - f1 x = 0}` has cardinality ≤ 2, yet covers `Fin 6`!
  let Z1 : Finset (Fin 6) := Finset.univ.filter fun x => f1 x = 0
  let Z0 : Finset (Fin 6) := Finset.univ.filter fun x => f0 x - f1 x = 0
  have hZ1_le : Z1.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp ht_card
    have hall0 := arc6_affine_eq_zero_of_three_zeros hf1_aff hij hik hjk
      (Finset.mem_filter.mp (ht_sub (by simp))).2
      (Finset.mem_filter.mp (ht_sub (by simp))).2
      (Finset.mem_filter.mp (ht_sub (by simp))).2
    exact hf1_ne0 (hall0 x1)
  have hZ0_le : Z0.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp ht_card
    have hall0 := arc6_affine_eq_zero_of_three_zeros hg_aff hij hik hjk
      (Finset.mem_filter.mp (ht_sub (by simp))).2
      (Finset.mem_filter.mp (ht_sub (by simp))).2
      (Finset.mem_filter.mp (ht_sub (by simp))).2
    exact hg_ne0 (hall0 x0)
  have hcov : Finset.univ ⊆ Z1 ∪ Z0 := fun x _ => by
    have hm : (C.s x).val % 2 = 0 ∨ (C.s x).val % 2 = 1 := by omega
    rcases hm with h0 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f1, h0]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f0, f1, h1]⟩)
  have h6_le : 6 ≤ Z1.card + Z0.card :=
    calc 6 = (Finset.univ : Finset (Fin 6)).card := by simp
      _ ≤ (Z1 ∪ Z0).card := Finset.card_le_card hcov
      _ ≤ Z1.card + Z0.card := Finset.card_union_le Z1 Z0
  omega

/-! ### Part 4: Two triples (§11.1) -/

/-- The full stabilizer of the partition `{{0,1,2}, {3,4,5}}` has `evenStabTwoTriples` of card 36. -/
theorem card_evenStabTwoTriples : Nat.card evenStabTwoTriples = 36 := by
  classical
  -- Map `evenStabTwoTriples` bijectively to `{t : Bool × Perm (Fin 3) × Perm (Fin 3) | ...}` of card 36.
  let mkPerm (b : Bool) (p q : Perm (Fin 3)) : Perm (Fin 6) :=
    Equiv.ofBijective
      (fun x =>
        if hx : x.val < 3 then
          if b then ⟨(p ⟨x.val, hx⟩).val + 3, by omega⟩
          else ⟨(p ⟨x.val, hx⟩).val, by omega⟩
        else
          if b then ⟨(q ⟨x.val - 3, by omega⟩).val, by omega⟩
          else ⟨(q ⟨x.val - 3, by omega⟩).val + 3, by omega⟩)
      (Finite.injective_iff_bijective.mp fun x y hxy => by
        cases b <;> by_cases hx : x.val < 3 <;> by_cases hy : y.val < 3
        · simp only [hx, hy, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq] at hxy
          have := congrArg Fin.val (p.injective (Fin.ext hxy)); exact Fin.ext this
        · simp only [hx, hy, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq] at hxy; omega
        · simp only [hx, hy, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq] at hxy; omega
        · simp only [hx, hy, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq] at hxy
          have hqv : (q ⟨x.val - 3, by omega⟩).val = (q ⟨y.val - 3, by omega⟩).val := by omega
          have := congrArg Fin.val (q.injective (Fin.ext hqv)); dsimp at this; exact Fin.ext (by omega)
        · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Fin.mk.injEq] at hxy
          have hpv : (p ⟨x.val, hx⟩).val = (p ⟨y.val, hy⟩).val := by omega
          have := congrArg Fin.val (p.injective (Fin.ext hpv)); exact Fin.ext this
        · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Fin.mk.injEq] at hxy; omega
        · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Fin.mk.injEq] at hxy; omega
        · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Fin.mk.injEq] at hxy
          have := congrArg Fin.val (q.injective (Fin.ext hxy)); dsimp at this; exact Fin.ext (by omega))
  let sw03 : Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
  have hmk_eq : ∀ (b : Bool) (p q : Perm (Fin 3)),
      mkPerm b p q = (if b then sw03 else 1) * mkPerm false p q := by
    intro b p q; ext x; cases b
    · simp
    · by_cases hx : x.val < 3
      · have hsw : ∀ u : Fin 3, (sw03 ⟨u.val, by omega⟩).val = u.val + 3 := fun u => by
          fin_cases u <;> simp [sw03, Equiv.swap_apply_def]
        have := hsw (p ⟨x.val, hx⟩)
        simpa [mkPerm, hx, Perm.mul_apply] using this.symm
      · have hsw : ∀ u : Fin 3, (sw03 ⟨u.val + 3, by omega⟩).val = u.val := fun u => by
          fin_cases u <;> simp [sw03, Equiv.swap_apply_def]
        have := hsw (q ⟨x.val - 3, by omega⟩)
        simpa [mkPerm, hx, Perm.mul_apply] using this.symm
  have hsw_sign : Equiv.Perm.sign sw03 = -1 := by decide
  have hmk_mul : ∀ (p₁ p₂ q₁ q₂ : Perm (Fin 3)),
      mkPerm false (p₁ * p₂) (q₁ * q₂) = mkPerm false p₁ q₁ * mkPerm false p₂ q₂ := by
    intro p₁ p₂ q₁ q₂; ext x
    by_cases hx : x.val < 3
    · simp [mkPerm, hx, Perm.mul_apply]
    · have hq : ¬ ((q₂ ⟨x.val - 3, by omega⟩).val + 3) < 3 := by omega
      simp [mkPerm, hx, hq, Perm.mul_apply]
  have hmk_sign_false : ∀ p q : Perm (Fin 3),
      Equiv.Perm.sign (mkPerm false p q) = Equiv.Perm.sign p * Equiv.Perm.sign q := by
    let φL : Perm (Fin 3) →* Perm (Fin 6) :=
      { toFun := fun p => mkPerm false p 1
        map_one' := by ext x; by_cases hx : x.val < 3 <;> simp [mkPerm, hx]; omega
        map_mul' := fun p₁ p₂ => by
          change mkPerm false (p₁ * p₂) 1 = mkPerm false p₁ 1 * mkPerm false p₂ 1
          rw [show (1 : Perm (Fin 3)) = 1 * 1 by simp]; exact hmk_mul p₁ p₂ 1 1 }
    let φR : Perm (Fin 3) →* Perm (Fin 6) :=
      { toFun := fun q => mkPerm false 1 q
        map_one' := by ext x; by_cases hx : x.val < 3 <;> simp [mkPerm, hx]; omega
        map_mul' := fun q₁ q₂ => by
          change mkPerm false 1 (q₁ * q₂) = mkPerm false 1 q₁ * mkPerm false 1 q₂
          rw [show (1 : Perm (Fin 3)) = 1 * 1 by simp]; exact hmk_mul 1 1 q₁ q₂ }
    have hswL : ∀ i j : Fin 3, φL (Equiv.swap i j) = Equiv.swap ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
      intro i j; ext x
      by_cases hx : x.val < 3
      · by_cases hxi : x.val = i.val
        · have hx' : x = ⟨i.val, by omega⟩ := Fin.ext hxi
          rw [hx']; simp [φL, mkPerm, i.isLt]
        · by_cases hxj : x.val = j.val
          · have hx' : x = ⟨j.val, by omega⟩ := Fin.ext hxj
            rw [hx']; simp [φL, mkPerm, j.isLt]
          · have h1 : (⟨x.val, hx⟩ : Fin 3) ≠ i := fun h => hxi (congrArg Fin.val h)
            have h2 : (⟨x.val, hx⟩ : Fin 3) ≠ j := fun h => hxj (congrArg Fin.val h)
            have h3 : x ≠ ⟨i.val, by omega⟩ := fun h => hxi (congrArg Fin.val h)
            have h4 : x ≠ ⟨j.val, by omega⟩ := fun h => hxj (congrArg Fin.val h)
            simp [φL, mkPerm, hx, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      · have h3 : x ≠ ⟨i.val, by omega⟩ := fun h => hx (by rw [h]; exact i.isLt)
        have h4 : x ≠ ⟨j.val, by omega⟩ := fun h => hx (by rw [h]; exact j.isLt)
        simp [φL, mkPerm, hx, Equiv.swap_apply_of_ne_of_ne h3 h4]; omega
    have hswR : ∀ i j : Fin 3, φR (Equiv.swap i j) = Equiv.swap ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩ := by
      intro i j; ext x
      by_cases hx : x.val < 3
      · have h3 : x ≠ ⟨i.val + 3, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have h4 : x ≠ ⟨j.val + 3, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [φR, mkPerm, hx, Equiv.swap_apply_of_ne_of_ne h3 h4]
      · by_cases hxi : x.val = i.val + 3
        · have hx' : x = ⟨i.val + 3, by omega⟩ := Fin.ext hxi
          rw [hx']; simp [φR, mkPerm]
        · by_cases hxj : x.val = j.val + 3
          · have hx' : x = ⟨j.val + 3, by omega⟩ := Fin.ext hxj
            rw [hx']; simp [φR, mkPerm]
          · have h1 : (⟨x.val - 3, by omega⟩ : Fin 3) ≠ i := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have h2 : (⟨x.val - 3, by omega⟩ : Fin 3) ≠ j := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have h3 : x ≠ ⟨i.val + 3, by omega⟩ := fun h => hxi (congrArg Fin.val h)
            have h4 : x ≠ ⟨j.val + 3, by omega⟩ := fun h => hxj (congrArg Fin.val h)
            simp [φR, mkPerm, hx, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
            omega
    have hL : ∀ p : Perm (Fin 3), Equiv.Perm.sign (φL p) = Equiv.Perm.sign p := fun p => by
      refine Equiv.Perm.swap_induction_on p (by simp) fun f x y hxy ih => ?_
      have hne : (⟨x.val, by omega⟩ : Fin 6) ≠ ⟨y.val, by omega⟩ :=
        fun h => hxy (Fin.ext (by simpa using congrArg Fin.val h))
      simp [map_mul, hswL, Equiv.Perm.sign_swap hne, Equiv.Perm.sign_swap hxy, ih]
    have hR : ∀ q : Perm (Fin 3), Equiv.Perm.sign (φR q) = Equiv.Perm.sign q := fun q => by
      refine Equiv.Perm.swap_induction_on q (by simp) fun f x y hxy ih => ?_
      have hne : (⟨x.val + 3, by omega⟩ : Fin 6) ≠ ⟨y.val + 3, by omega⟩ :=
        fun h => hxy (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [map_mul, hswR, Equiv.Perm.sign_swap hne, Equiv.Perm.sign_swap hxy, ih]
    intro p q
    have hsplit : mkPerm false p q = φL p * φR q := by
      simpa [φL, φR] using hmk_mul p 1 1 q
    rw [hsplit, map_mul, hL p, hR q]
  let S : Finset (Bool × Perm (Fin 3) × Perm (Fin 3)) :=
    Finset.univ.filter fun t =>
      (if t.1 then (-1 : ℤˣ) else 1) * Equiv.Perm.sign t.2.1 * Equiv.Perm.sign t.2.2 = 1
  have hScard : S.card = 36 := by
    have hsplit : ∀ b : Bool, ∀ p : Perm (Fin 3),
        (Finset.univ.filter fun q : Perm (Fin 3) =>
          (if b then (-1 : ℤˣ) else 1) * Equiv.Perm.sign p * Equiv.Perm.sign q = 1).card = 3 := by
      decide
    calc S.card
        = ∑ b : Bool, ∑ p : Perm (Fin 3), ∑ q : Perm (Fin 3),
            if (if b then (-1 : ℤˣ) else 1) * Equiv.Perm.sign p * Equiv.Perm.sign q = 1 then 1 else 0 := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun b _ => Fintype.sum_prod_type _
      _ = ∑ b : Bool, ∑ p : Perm (Fin 3),
            (Finset.univ.filter fun q : Perm (Fin 3) =>
              (if b then (-1 : ℤˣ) else 1) * Equiv.Perm.sign p * Equiv.Perm.sign q = 1).card := by
          simp_rw [← Finset.card_filter]
      _ = ∑ _b : Bool, ∑ _p : Perm (Fin 3), 3 := by simp_rw [hsplit]
      _ = 36 := by simp [Fintype.card_perm]; decide
  let f : S → evenStabTwoTriples := fun ⟨⟨b, p, q⟩, hmem⟩ =>
    ⟨mkPerm b p q, by
      have hs : (if b then (-1 : ℤˣ) else 1) * Equiv.Perm.sign p * Equiv.Perm.sign q = 1 :=
        (Finset.mem_filter.mp hmem).2
      refine ⟨?_, ?_⟩
      · rw [hmk_eq b p q, map_mul, hmk_sign_false]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, map_one, one_mul] at hs ⊢; exact hs
        · simp only [↓reduceIte, hsw_sign] at hs ⊢; rwa [← mul_assoc]
      · cases b
        · left; intro x; by_cases hx : x.val < 3 <;> simp [mkPerm, hx]
        · right; intro x; by_cases hx : x.val < 3 <;> simp [mkPerm, hx]⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨⟨b₁, p₁, q₁⟩, _⟩ ⟨⟨b₂, p₂, q₂⟩, _⟩ he => ?_, fun ⟨g, hgs, hgp⟩ => ?_⟩
    · have hperm : mkPerm b₁ p₁ q₁ = mkPerm b₂ p₂ q₂ := congrArg Subtype.val he
      have hb : b₁ = b₂ := by
        have h0 := congrArg (fun p : Perm (Fin 6) => (p 0).val) hperm
        cases b₁ <;> cases b₂ <;> simp [mkPerm] at h0 ⊢
        · omega
        · omega
      subst hb
      have hp : p₁ = p₂ := by
        ext i; have hi := congrArg (fun p : Perm (Fin 6) => (p ⟨i.val, by omega⟩).val) hperm
        cases b₁ <;> simp [mkPerm, i.isLt] at hi ⊢ <;> omega
      have hq : q₁ = q₂ := by
        ext i; have hi := congrArg (fun p : Perm (Fin 6) => (p ⟨i.val + 3, by omega⟩).val) hperm
        cases b₁ <;> simp [mkPerm] at hi ⊢ <;> omega
      exact Subtype.ext (by simp [hp, hq])
    · rcases hgp with hsame | hflip
      · let p : Perm (Fin 3) :=
          Equiv.ofBijective (fun i => ⟨(g ⟨i.val, by omega⟩).val, (hsame ⟨i.val, by omega⟩).mpr i.isLt⟩)
            (Finite.injective_iff_bijective.mp fun i j h => by
              have hv : (g ⟨i.val, by omega⟩).val = (g ⟨j.val, by omega⟩).val := by
                simpa using congrArg Fin.val h
              exact Fin.ext (by have := congrArg Fin.val (g.injective (Fin.ext hv)); simpa using this))
        let q : Perm (Fin 3) :=
          Equiv.ofBijective (fun i => ⟨(g ⟨i.val + 3, by omega⟩).val - 3, by
            have hn : ¬ (g ⟨i.val + 3, by omega⟩).val < 3 :=
              fun hlt => absurd ((hsame ⟨i.val + 3, by omega⟩).mp hlt) (by dsimp; omega)
            omega⟩)
            (Finite.injective_iff_bijective.mp fun i j h => by
              have hi : ¬ (g ⟨i.val + 3, by omega⟩).val < 3 :=
                fun hlt => absurd ((hsame ⟨i.val + 3, by omega⟩).mp hlt) (by dsimp; omega)
              have hj : ¬ (g ⟨j.val + 3, by omega⟩).val < 3 :=
                fun hlt => absurd ((hsame ⟨j.val + 3, by omega⟩).mp hlt) (by dsimp; omega)
              have hv : (g ⟨i.val + 3, by omega⟩).val - 3 = (g ⟨j.val + 3, by omega⟩).val - 3 :=
                congrArg Fin.val h
              have := congrArg Fin.val (g.injective (Fin.ext (by omega : (g ⟨i.val + 3, by omega⟩).val = (g ⟨j.val + 3, by omega⟩).val)))
              dsimp at this; exact Fin.ext (by omega))
        have hg_eq : mkPerm false p q = g := by
          ext x; by_cases hx : x.val < 3
          · simp [mkPerm, p, hx]
          · have hn : ¬ (g x).val < 3 := fun hlt => absurd ((hsame x).mp hlt) hx
            have hfx : (⟨x.val - 3 + 3, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
            simp [mkPerm, q, hx, hfx]; omega
        have hmem : (false, p, q) ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := hmk_sign_false p q; rw [hg_eq, hgs] at this
          simpa using this.symm
        exact ⟨⟨(false, p, q), hmem⟩, Subtype.ext hg_eq⟩
      · let p : Perm (Fin 3) :=
          Equiv.ofBijective (fun i => ⟨(g ⟨i.val, by omega⟩).val - 3, by
            have hn : ¬ (g ⟨i.val, by omega⟩).val < 3 :=
              fun hlt => absurd ((hflip ⟨i.val, by omega⟩).mp hlt) (by dsimp; omega)
            omega⟩)
            (Finite.injective_iff_bijective.mp fun i j h => by
              have hi : ¬ (g ⟨i.val, by omega⟩).val < 3 :=
                fun hlt => absurd ((hflip ⟨i.val, by omega⟩).mp hlt) (by dsimp; omega)
              have hj : ¬ (g ⟨j.val, by omega⟩).val < 3 :=
                fun hlt => absurd ((hflip ⟨j.val, by omega⟩).mp hlt) (by dsimp; omega)
              have hv : (g ⟨i.val, by omega⟩).val - 3 = (g ⟨j.val, by omega⟩).val - 3 :=
                congrArg Fin.val h
              have := congrArg Fin.val (g.injective (Fin.ext (by omega : (g ⟨i.val, by omega⟩).val = (g ⟨j.val, by omega⟩).val)))
              dsimp at this; exact Fin.ext (by omega))
        let q : Perm (Fin 3) :=
          Equiv.ofBijective (fun i => ⟨(g ⟨i.val + 3, by omega⟩).val,
            (hflip ⟨i.val + 3, by omega⟩).mpr (by dsimp; omega)⟩)
            (Finite.injective_iff_bijective.mp fun i j h => by
              have hv : (g ⟨i.val + 3, by omega⟩).val = (g ⟨j.val + 3, by omega⟩).val := by
                simpa using congrArg Fin.val h
              have := congrArg Fin.val (g.injective (Fin.ext hv))
              dsimp at this; exact Fin.ext (by omega))
        have hg_eq : mkPerm true p q = g := by
          ext x; by_cases hx : x.val < 3
          · have hn : ¬ (g x).val < 3 := fun hlt => absurd ((hflip x).mp hlt) (not_not.mpr hx)
            simp [mkPerm, p, hx]; omega
          · have hfx : (⟨x.val - 3 + 3, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
            simp [mkPerm, q, hx, hfx]
        have hmem : (true, p, q) ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h1 := hmk_eq true p q
          rw [hg_eq] at h1
          have h2 := congrArg Equiv.Perm.sign h1
          rw [hgs, map_mul, hmk_sign_false] at h2
          simp only [↓reduceIte, hsw_sign] at h2 ⊢
          rw [mul_assoc]; exact h2.symm
        exact ⟨⟨(true, p, q), hmem⟩, Subtype.ext hg_eq⟩
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij, Fintype.card_coe, hScard]

private theorem card_commuting_involutions_two_triples (ρ : Perm (Fin 6))
    (hρK : ∀ x : Fin 6, (ρ x).val < 3 ↔ x.val < 3)
    (hρ3 : ρ ^ 3 = 1)
    (hL : ∃ i : Fin 3, ρ ⟨i.val, by omega⟩ ≠ ⟨i.val, by omega⟩)
    (hR : ∃ j : Fin 3, ρ ⟨j.val + 3, by omega⟩ ≠ ⟨j.val + 3, by omega⟩) :
    (Finset.univ.filter fun τ : Perm (Fin 6) =>
      τ ^ 2 = 1 ∧ (∀ x, τ x ≠ x) ∧ τ * ρ = ρ * τ ∧
      ∀ x, (τ x).val < 3 ↔ ¬ x.val < 3).card = 3 := by
  have hL0 : ρ 0 ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hL
    have h12 : (ρ 1 = 1 ∧ ρ 2 = 2) ∨ (ρ 1 = 2 ∧ ρ 2 = 1) := by
      have h1v : (ρ 1).val < 3 := (hρK 1).mpr (by decide)
      have h2v : (ρ 2).val < 3 := (hρK 2).mpr (by decide)
      have h10 : ρ 1 ≠ 0 := fun h => absurd (ρ.injective (h.trans h0.symm)) (by decide)
      have h20 : ρ 2 ≠ 0 := fun h => absurd (ρ.injective (h.trans h0.symm)) (by decide)
      have h12ne : ρ 1 ≠ ρ 2 := fun h => absurd (ρ.injective h) (by decide)
      have h10v : (ρ 1).val ≠ 0 := fun h => h10 (Fin.ext h)
      have h20v : (ρ 2).val ≠ 0 := fun h => h20 (Fin.ext h)
      have h12v : (ρ 1).val ≠ (ρ 2).val := fun h => h12ne (Fin.ext h)
      by_cases hc : (ρ 1).val = 1
      · left; exact ⟨Fin.ext hc, Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · fin_cases i
      · exact hi h0
      · exact hi h1
      · exact hi h2
    · have : (ρ ^ 3) 1 = 2 := by simp [pow_succ', h1, h2]
      have h3 : (ρ ^ 3) 1 = 1 := by rw [hρ3]; rfl
      rw [h3] at this; exact absurd this (by decide)
  have hR3 : ρ 3 ≠ 3 := fun h3 => by
    obtain ⟨j, hj⟩ := hR
    have h45 : (ρ 4 = 4 ∧ ρ 5 = 5) ∨ (ρ 4 = 5 ∧ ρ 5 = 4) := by
      have h4 : ¬ (ρ 4).val < 3 := fun h => absurd ((hρK 4).mp h) (by decide)
      have h5 : ¬ (ρ 5).val < 3 := fun h => absurd ((hρK 5).mp h) (by decide)
      have h43 : ρ 4 ≠ 3 := fun h => absurd (ρ.injective (h.trans h3.symm)) (by decide)
      have h53 : ρ 5 ≠ 3 := fun h => absurd (ρ.injective (h.trans h3.symm)) (by decide)
      have h45ne : ρ 4 ≠ ρ 5 := fun h => absurd (ρ.injective h) (by decide)
      have h43v : (ρ 4).val ≠ 3 := fun h => h43 (Fin.ext h)
      have h53v : (ρ 5).val ≠ 3 := fun h => h53 (Fin.ext h)
      have h45v : (ρ 4).val ≠ (ρ 5).val := fun h => h45ne (Fin.ext h)
      by_cases hc : (ρ 4).val = 4
      · left; exact ⟨Fin.ext hc, Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rcases h45 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · fin_cases j
      · exact hj h3
      · exact hj h4
      · exact hj h5
    · have : (ρ ^ 3) 4 = 5 := by simp [pow_succ', h4, h5]
      have h3' : (ρ ^ 3) 4 = 4 := by rw [hρ3]; rfl
      rw [h3'] at this; exact absurd this (by decide)
  have h0_ne1 : 0 ≠ ρ 0 := hL0.symm
  have h0_ne2 : 0 ≠ (ρ ^ 2) 0 := fun h => hL0 (by
    have := congrArg ρ h.symm; rw [show ρ ((ρ ^ 2) 0) = (ρ ^ 3) 0 by simp [pow_succ'], hρ3] at this
    exact this.symm)
  have h1_ne2 : ρ 0 ≠ (ρ ^ 2) 0 := fun h => hL0 (ρ.injective (by simpa [pow_two] using h.symm))
  have h3_ne1 : 3 ≠ ρ 3 := hR3.symm
  have h3_ne2 : 3 ≠ (ρ ^ 2) 3 := fun h => hR3 (by
    have := congrArg ρ h.symm; rw [show ρ ((ρ ^ 2) 3) = (ρ ^ 3) 3 by simp [pow_succ'], hρ3] at this
    exact this.symm)
  have h4_ne2 : ρ 3 ≠ (ρ ^ 2) 3 := fun h => hR3 (ρ.injective (by simpa [pow_two] using h.symm))
  have h0_orb : ∀ x : Fin 6, x.val < 3 ↔ x = 0 ∨ x = ρ 0 ∨ x = (ρ ^ 2) 0 := by
    let s : Finset (Fin 6) := {0, ρ 0, (ρ ^ 2) 0}
    have hsub : s ⊆ Finset.univ.filter (fun x : Fin 6 => x.val < 3) := by
      intro x hx; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · decide
      · exact (hρK 0).mpr (by decide)
      · exact (hρK (ρ 0)).mpr ((hρK 0).mpr (by decide))
    have hcard : s.card = 3 := by simp [s, h0_ne1, h0_ne2, h1_ne2]
    have heq : s = Finset.univ.filter (fun x : Fin 6 => x.val < 3) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    intro x; have := (Finset.ext_iff.mp heq x); simp [s] at this; exact this.symm
  have h3_orb0 : ∀ y : Fin 6, ¬ y.val < 3 → ∃ c : Fin 3, y = (ρ ^ c.val) 3 := fun y hy => by
    let s : Finset (Fin 6) := {3, ρ 3, (ρ ^ 2) 3}
    have hsub : s ⊆ Finset.univ.filter (fun x : Fin 6 => ¬ x.val < 3) := by
      intro x hx; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · decide
      · exact (hρK 3).not.mpr (by decide)
      · exact (hρK (ρ 3)).not.mpr ((hρK 3).not.mpr (by decide))
    have heq : s = Finset.univ.filter (fun x : Fin 6 => ¬ x.val < 3) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [show s.card = 3 by simp [s, h3_ne1, h3_ne2, h4_ne2]]; decide)
    have hm : y ∈ s := heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
  have hfin3 : ∀ c : Fin 3, ∃! τ : Perm (Fin 6),
      τ ^ 2 = 1 ∧ (∀ x, τ x ≠ x) ∧ τ * ρ = ρ * τ ∧
      (∀ x, (τ x).val < 3 ↔ ¬ x.val < 3) ∧ τ 0 = (ρ ^ c.val) 3 := fun c => by
    let p : Fin 6 := (ρ ^ c.val) 3
    have hp_not : ¬ p.val < 3 := by
      dsimp [p]; clear h0_orb h3_orb0; induction c.val with
      | zero => simp
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact (hρK _).not.mpr ih
    have hp_ne1 : p ≠ ρ p := fun h => by
      have h3eq := congrArg (ρ ^ (3 - c.val)) h
      have hr : (ρ ^ (3 - c.val)) (ρ p) = ρ 3 := by
        rw [← Perm.mul_apply, ← pow_succ, show 3 - c.val + 1 = 1 + (3 - c.val) by omega]
        dsimp [p]
        rw [← Perm.mul_apply, ← pow_add, show 1 + (3 - c.val) + c.val = 1 + 3 by omega,
          pow_add, hρ3, mul_one, pow_one]
      have hl : (ρ ^ (3 - c.val)) p = 3 := by
        dsimp [p]; rw [← Perm.mul_apply, ← pow_add, show 3 - c.val + c.val = 3 by omega, hρ3]; rfl
      rw [hl, hr] at h3eq; exact hR3 h3eq.symm
    have hp_ne2 : p ≠ (ρ ^ 2) p := fun h => hp_ne1 (by
      have := congrArg ρ h.symm; rw [show ρ ((ρ ^ 2) p) = (ρ ^ 3) p by simp [pow_succ'], hρ3] at this
      exact this)
    have hp1_ne2 : ρ p ≠ (ρ ^ 2) p := fun h => hp_ne1 (ρ.injective (by simpa [pow_two] using h))
    have h3_orb : ∀ x : Fin 6, ¬ x.val < 3 ↔ x = p ∨ x = ρ p ∨ x = (ρ ^ 2) p := by
      let s : Finset (Fin 6) := {p, ρ p, (ρ ^ 2) p}
      have hsub : s ⊆ Finset.univ.filter (fun x : Fin 6 => ¬ x.val < 3) := by
        intro x hx; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl | rfl
        · exact hp_not
        · exact (hρK p).not.mpr hp_not
        · exact (hρK (ρ p)).not.mpr ((hρK p).not.mpr hp_not)
      have hcard : s.card = 3 := by simp [s, hp_ne1, hp_ne2, hp1_ne2]
      have heq : s = Finset.univ.filter (fun x : Fin 6 => ¬ x.val < 3) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
      intro x
      have := (Finset.ext_iff.mp heq x).symm
      simpa [s] using this
    have hdisj : ∀ a b : Fin 6, a.val < 3 → ¬ b.val < 3 → a ≠ b := fun a b ha hb he => hb (he ▸ ha)
    have h1_lt : (ρ 0).val < 3 := (hρK 0).mpr (by decide)
    have h2_lt : ((ρ ^ 2) 0).val < 3 := by rw [pow_two, Perm.mul_apply]; exact (hρK (ρ 0)).mpr h1_lt
    have hp1_n : ¬ (ρ p).val < 3 := (hρK p).not.mpr hp_not
    have hp2_n : ¬ ((ρ ^ 2) p).val < 3 := by rw [pow_two, Perm.mul_apply]; exact (hρK (ρ p)).not.mpr hp1_n
    let tf : Fin 6 → Fin 6 := fun x =>
      if x = 0 then p
      else if x = ρ 0 then ρ p
      else if x = (ρ ^ 2) 0 then (ρ ^ 2) p
      else if x = p then 0
      else if x = ρ p then ρ 0
      else (ρ ^ 2) 0
    have htf0 : tf 0 = p := by simp [tf]
    have htf1 : tf (ρ 0) = ρ p := by simp [tf, h0_ne1.symm]
    have htf2 : tf ((ρ ^ 2) 0) = (ρ ^ 2) p := by simp [tf, h0_ne2.symm, h1_ne2.symm]
    have htfp : tf p = 0 := by
      simp [tf, (hdisj 0 p (by decide) hp_not).symm, (hdisj (ρ 0) p h1_lt hp_not).symm,
        (hdisj ((ρ ^ 2) 0) p h2_lt hp_not).symm]
    have htfp1 : tf (ρ p) = ρ 0 := by
      simp [tf, (hdisj 0 (ρ p) (by decide) hp1_n).symm, (hdisj (ρ 0) (ρ p) h1_lt hp1_n).symm,
        (hdisj ((ρ ^ 2) 0) (ρ p) h2_lt hp1_n).symm, hp_ne1.symm]
    have htfp2 : tf ((ρ ^ 2) p) = (ρ ^ 2) 0 := by
      simp [tf, (hdisj 0 ((ρ ^ 2) p) (by decide) hp2_n).symm, (hdisj (ρ 0) ((ρ ^ 2) p) h1_lt hp2_n).symm,
        (hdisj ((ρ ^ 2) 0) ((ρ ^ 2) p) h2_lt hp2_n).symm, hp_ne2.symm, hp1_ne2.symm]
    have htf_inv : ∀ x, tf (tf x) = x := fun x => by
      by_cases hx : x.val < 3
      · rcases (h0_orb x).mp hx with rfl | rfl | rfl
        · rw [htf0, htfp]
        · rw [htf1, htfp1]
        · rw [htf2, htfp2]
      · rcases (h3_orb x).mp hx with rfl | rfl | rfl
        · rw [htfp, htf0]
        · rw [htfp1, htf1]
        · rw [htfp2, htf2]
    let τ₀ : Perm (Fin 6) := ⟨tf, tf, htf_inv, htf_inv⟩
    have hτ_comm : τ₀ * ρ = ρ * τ₀ := by
      ext x; simp only [Perm.mul_apply, τ₀, Equiv.coe_fn_mk]
      have h30 : ρ ((ρ ^ 2) 0) = 0 := by
        rw [show ρ ((ρ ^ 2) 0) = (ρ ^ 3) 0 by simp [pow_succ'], hρ3]; rfl
      have h3p : ρ ((ρ ^ 2) p) = p := by
        rw [show ρ ((ρ ^ 2) p) = (ρ ^ 3) p by simp [pow_succ'], hρ3]; rfl
      have h20 : ρ (ρ 0) = (ρ ^ 2) 0 := by simp [pow_two]
      have h2p : ρ (ρ p) = (ρ ^ 2) p := by simp [pow_two]
      by_cases hx : x.val < 3
      · rcases (h0_orb x).mp hx with rfl | rfl | rfl
        · rw [htf0, htf1]
        · rw [h20, htf2, htf1, h2p]
        · rw [h30, htf0, htf2, h3p]
      · rcases (h3_orb x).mp hx with rfl | rfl | rfl
        · rw [htfp, htfp1]
        · rw [h2p, htfp2, htfp1, h20]
        · rw [h3p, htfp, htfp2, h30]
    have hτ_flip : ∀ x : Fin 6, (τ₀ x).val < 3 ↔ ¬ x.val < 3 := fun x => by
      change (tf x).val < 3 ↔ ¬ x.val < 3
      by_cases hx : x.val < 3
      · rcases (h0_orb x).mp hx with rfl | rfl | rfl
        · rw [htf0]; simp [hp_not]
        · rw [htf1]; simp [hp1_n, h1_lt]
        · rw [htf2]; simp [hp2_n, h2_lt]
      · rcases (h3_orb x).mp hx with rfl | rfl | rfl
        · rw [htfp]; simp [hp_not]
        · rw [htfp1]; simp [hp1_n, h1_lt]
        · rw [htfp2]; simp [hp2_n, h2_lt]
    have hτ₀_sq : τ₀ ^ 2 = 1 := by
      rw [pow_two]; apply Equiv.Perm.ext; intro x; exact htf_inv x
    refine ⟨τ₀, ⟨hτ₀_sq, fun x hx => by
      have := hτ_flip x; rw [hx] at this; exact iff_not_self this,
      hτ_comm, hτ_flip, htf0⟩, fun τ hτ => ?_⟩
    apply Equiv.Perm.ext; intro x
    have hτ2 : ∀ u, τ (τ u) = u := fun u => congrFun (congrArg DFunLike.coe hτ.1) u
    have hτc : ∀ u, τ (ρ u) = ρ (τ u) := fun u => congrFun (congrArg DFunLike.coe hτ.2.2.1) u
    have hτ0 : τ 0 = p := hτ.2.2.2.2
    have hτ1 : τ (ρ 0) = ρ p := by rw [hτc, hτ0]
    have hτ2' : τ ((ρ ^ 2) 0) = (ρ ^ 2) p := by simp [pow_two, hτc, hτ0]
    change τ x = tf x
    by_cases hx : x.val < 3
    · rcases (h0_orb x).mp hx with rfl | rfl | rfl
      · rw [hτ0, htf0]
      · rw [hτ1, htf1]
      · rw [hτ2', htf2]
    · rcases (h3_orb x).mp hx with rfl | rfl | rfl
      · rw [htfp, ← hτ0, hτ2]
      · rw [htfp1, ← hτ1, hτ2]
      · rw [htfp2, ← hτ2', hτ2]
  refine Finset.card_eq_three.mpr ?_
  choose fτ hfτ huniq using hfin3
  have hfτ_ne : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → fτ c₁ ≠ fτ c₂ := fun c₁ c₂ hne he => by
    have hv : (ρ ^ c₁.val) 3 = (ρ ^ c₂.val) 3 :=
      (hfτ c₁).2.2.2.2.symm.trans ((congrFun (congrArg DFunLike.coe he) 0).trans (hfτ c₂).2.2.2.2)
    fin_cases c₁ <;> fin_cases c₂ <;> dsimp at hv
    · exact hne rfl
    · simp only [pow_zero, pow_one, Perm.one_apply] at hv; exact h3_ne1 hv
    · simp only [pow_zero, Perm.one_apply] at hv; exact h3_ne2 hv
    · simp only [pow_zero, pow_one, Perm.one_apply] at hv; exact h3_ne1 hv.symm
    · exact hne rfl
    · simp only [pow_one] at hv; exact h4_ne2 hv
    · simp only [pow_zero, Perm.one_apply] at hv; exact h3_ne2 hv.symm
    · simp only [pow_one] at hv; exact h4_ne2 hv.symm
    · exact hne rfl
  refine ⟨fτ 0, fτ 1, fτ 2, hfτ_ne 0 1 (by decide), hfτ_ne 0 2 (by decide), hfτ_ne 1 2 (by decide), ?_⟩
  ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hτ
    obtain ⟨c, hc⟩ := h3_orb0 (τ 0) ((hτ.2.2.2 0).not.mpr (by decide))
    have heq := huniq c τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2, hc⟩
    fin_cases c
    · left; exact heq
    · right; left; exact heq
    · right; right; exact heq
  · rintro (rfl | rfl | rfl)
    · exact ⟨(hfτ 0).1, (hfτ 0).2.1, (hfτ 0).2.2.1, (hfτ 0).2.2.2.1⟩
    · exact ⟨(hfτ 1).1, (hfτ 1).2.1, (hfτ 1).2.2.1, (hfτ 1).2.2.2.1⟩
    · exact ⟨(hfτ 2).1, (hfτ 2).2.1, (hfτ 2).2.2.1, (hfτ 2).2.2.2.1⟩

/-- If `G ≤ Perm (Fin 6)` is transitive, satisfies Condition (4), has no 6-cycle, and preserves
the partition `{{0,1,2}, {3,4,5}}`, then `G = evenStabTwoTriples`. -/
theorem two_triples_eq_evenStabTwoTriples {G : Subgroup (Perm (Fin 6))}
    (htrans : IsTransitivePerm G) (hcond : SatisfiesCond4 G) (hno : ¬ HasFullCycle G)
    (hpres : ∀ g ∈ G, (∀ x : Fin 6, (g x).val < 3 ↔ x.val < 3) ∨
      (∀ x : Fin 6, (g x).val < 3 ↔ ¬ x.val < 3)) :
    G = evenStabTwoTriples := by
  classical
  -- Kernel `K` fixing each triple; `N ≤ K` acting evenly on both triples.
  let K : Subgroup G :=
    { carrier := {g : G | ∀ x : Fin 6, (g.1 x).val < 3 ↔ x.val < 3}
      mul_mem' := fun {a b} ha hb x => (ha (b.1 x)).trans (hb x)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha x => by simpa using (ha (a.1⁻¹ x)).symm }
  have hK_idx : K.index = 2 := by
    obtain ⟨sw, hsw_mem, hsw0⟩ := htrans 0 3
    have hsw_flip : ∀ x : Fin 6, (sw x).val < 3 ↔ ¬ x.val < 3 := by
      rcases hpres sw hsw_mem with hsame | hflip
      · exfalso; have := (hsame 0).mpr (by decide); rw [hsw0] at this; exact absurd this (by decide)
      · exact hflip
    let φ : G →* ℤˣ :=
      { toFun := fun g => if ∀ x : Fin 6, (g.1 x).val < 3 ↔ x.val < 3 then 1 else -1
        map_one' := by simp
        map_mul' := fun a b => by
          rcases hpres a.1 a.2 with ha | ha <;> rcases hpres b.1 b.2 with hb | hb
          · simp [ha, hb]
          · have hnot : ¬ ∀ x : Fin 6, ((a * b).1 x).val < 3 ↔ x.val < 3 := fun hall => by
              have h1 : (a.1 (b.1 0)).val < 3 := (hall 0).mpr (by decide)
              have h2 : (b.1 0).val < 3 := (ha (b.1 0)).mp h1
              exact (hb 0).mp h2 (by decide)
            have hnotb : ¬ ∀ x : Fin 6, (b.1 x).val < 3 ↔ x.val < 3 := fun h =>
              ((hb 0).mp ((h 0).mpr (by decide))) (by decide)
            rw [ite_eq_right hnot, ite_eq_left ha, ite_eq_right hnotb]; decide
          · have hnota : ¬ ∀ x : Fin 6, (a.1 x).val < 3 ↔ x.val < 3 := fun h =>
              ((ha 0).mp ((h 0).mpr (by decide))) (by decide)
            have hnot : ¬ ∀ x : Fin 6, ((a * b).1 x).val < 3 ↔ x.val < 3 := fun hall => by
              have h1 : ¬ (b.1 0).val < 3 := (ha (b.1 0)).mp ((hall 0).mpr (by decide))
              exact h1 ((hb 0).mpr (by decide))
            rw [ite_eq_right hnot, ite_eq_right hnota, ite_eq_left hb]; decide
          · have hnota : ¬ ∀ x : Fin 6, (a.1 x).val < 3 ↔ x.val < 3 := fun h =>
              ((ha 0).mp ((h 0).mpr (by decide))) (by decide)
            have hnotb : ¬ ∀ x : Fin 6, (b.1 x).val < 3 ↔ x.val < 3 := fun h =>
              ((hb 0).mp ((h 0).mpr (by decide))) (by decide)
            have hsame : ∀ x : Fin 6, ((a * b).1 x).val < 3 ↔ x.val < 3 := fun x => by
              change (a.1 (b.1 x)).val < 3 ↔ x.val < 3
              rw [ha (b.1 x), hb x, not_not]
            rw [ite_eq_left hsame, ite_eq_right hnota, ite_eq_right hnotb]; decide }
    have hker : φ.ker = K := by
      ext g
      change (if ∀ x : Fin 6, (g.1 x).val < 3 ↔ x.val < 3 then (1 : ℤˣ) else -1) = 1 ↔
        ∀ x : Fin 6, (g.1 x).val < 3 ↔ x.val < 3
      split_ifs with h <;> simp [h]
    have hsurj : Function.Surjective φ := fun c => by
      rcases Int.units_eq_one_or c with rfl | rfl
      · exact ⟨1, by simp [φ]⟩
      · refine ⟨⟨sw, hsw_mem⟩, ?_⟩
        have hnot : ¬ ∀ x : Fin 6, (sw x).val < 3 ↔ x.val < 3 := fun h =>
          ((hsw_flip 0).mp ((h 0).mpr (by decide))) (by decide)
        change (if ∀ x : Fin 6, (sw x).val < 3 ↔ x.val < 3 then (1 : ℤˣ) else -1) = -1
        rw [ite_eq_right hnot]
    rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
    simp
  -- Restrict elements of `K` to `Fin 3` on each triple!
  let resL (g : K) : Perm (Fin 3) :=
    Equiv.ofBijective (fun i => ⟨(g.1.1 ⟨i.val, by omega⟩).val, (g.2 ⟨i.val, by omega⟩).mpr i.isLt⟩)
      (Finite.injective_iff_bijective.mp fun i j he =>
        Fin.ext (by
          have hv : (g.1.1 ⟨i.val, by omega⟩).val = (g.1.1 ⟨j.val, by omega⟩).val := by
            simpa using congrArg Fin.val he
          have := congrArg Fin.val (g.1.1.injective (Fin.ext hv))
          exact this))
  let resR (g : K) : Perm (Fin 3) :=
    Equiv.ofBijective (fun i => ⟨(g.1.1 ⟨i.val + 3, by omega⟩).val - 3, by
      have hnot : ¬ (g.1.1 ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
        have := (g.2 ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
      omega⟩)
      (Finite.injective_iff_bijective.mp fun i j he => by
        have hv : (g.1.1 ⟨i.val + 3, by omega⟩).val = (g.1.1 ⟨j.val + 3, by omega⟩).val := by
          have hi : ¬ (g.1.1 ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
            have := (g.2 ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
          have hj : ¬ (g.1.1 ⟨j.val + 3, by omega⟩).val < 3 := fun hlt => by
            have := (g.2 ⟨j.val + 3, by omega⟩).mp hlt; dsimp at this; omega
          have := congrArg Fin.val he; dsimp at this; omega
        have := congrArg Fin.val (g.1.1.injective (Fin.ext hv)); dsimp at this; exact Fin.ext (by omega))
  -- Subgroup `N_K = {g ∈ K | sign(resL g) = 1 ∧ sign(resR g) = 1}`, embedded in `G` as `N`.
  let N_hom : K →* ℤˣ × ℤˣ :=
    { toFun := fun g => (Equiv.Perm.sign (resL g), Equiv.Perm.sign (resR g))
      map_one' := by
        have h1 : resL 1 = 1 := by ext i; rfl
        have h2 : resR 1 = 1 := by ext i; simp [resR]
        simp [h1, h2]
      map_mul' := fun a b => by
        have h1 : resL (a * b) = resL a * resL b := by ext i; rfl
        have h2 : resR (a * b) = resR a * resR b := by
          ext i; dsimp [resR]
          have hnot : ¬ (b.1.1 ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
            have := (b.2 ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
          have hfin_eq : (⟨(b.1.1 ⟨i.val + 3, by omega⟩).val - 3 + 3, by omega⟩ : Fin 6) =
              b.1.1 ⟨i.val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin_eq]
        simp [h1, h2, map_mul] }
  let N : Subgroup G := N_hom.ker.map K.subtype
  have hN_card_dvd9 : Fintype.card N ∣ 9 := by
    let φN : N →* alternatingGroup (Fin 3) × alternatingGroup (Fin 3) :=
      { toFun := fun n =>
          have hn : n.1 ∈ K := by obtain ⟨k, _, hk⟩ := n.2; exact hk ▸ k.2
          have hmem : (⟨n.1, hn⟩ : K) ∈ N_hom.ker := by
            obtain ⟨k, hk, he⟩ := n.2; exact (show (⟨n.1, hn⟩ : K) = k from Subtype.ext he.symm) ▸ hk
          have hs : (Equiv.Perm.sign (resL ⟨n.1, hn⟩), Equiv.Perm.sign (resR ⟨n.1, hn⟩)) = (1, 1) := hmem
          (⟨resL ⟨n.1, hn⟩, congrArg Prod.fst hs⟩, ⟨resR ⟨n.1, hn⟩, congrArg Prod.snd hs⟩)
        map_one' := by ext i <;> simp [resL, resR]
        map_mul' := fun a b => by
          apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.Perm.ext <;> intro i
          · rfl
          · obtain ⟨ka, _, hka⟩ := a.2
            have haK : a.1 ∈ K := hka ▸ ka.2
            obtain ⟨kb, _, hkb⟩ := b.2
            have hbK : b.1 ∈ K := hkb ▸ kb.2
            have hnot : ¬ (b.1.1 ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
              have := (hbK ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
            have hfin_eq : (⟨(b.1.1 ⟨i.val + 3, by omega⟩).val - 3 + 3, by omega⟩ : Fin 6) =
                b.1.1 ⟨i.val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
            exact Fin.ext (by
              have hl : (resR ⟨(a * b).1, K.mul_mem haK hbK⟩ i).val =
                  (a.1.1 (b.1.1 ⟨i.val + 3, by omega⟩)).val - 3 := rfl
              have hr : (resR ⟨a.1, haK⟩ (resR ⟨b.1, hbK⟩ i)).val =
                  (a.1.1 ⟨(b.1.1 ⟨i.val + 3, by omega⟩).val - 3 + 3, by omega⟩).val - 3 := rfl
              change (resR ⟨(a * b).1, K.mul_mem haK hbK⟩ i).val =
                  (resR ⟨a.1, haK⟩ (resR ⟨b.1, hbK⟩ i)).val
              rw [hl, hr, hfin_eq]) }
    have hinj : Function.Injective φN := fun a b he => by
      apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
      by_cases hx : x.val < 3
      · have hL := congrArg (fun p => (p.1.1 ⟨x.val, hx⟩).val) he
        exact Fin.ext hL
      · have hR := congrArg (fun p => (p.2.1 ⟨x.val - 3, by omega⟩).val) he
        dsimp [φN, resR] at hR
        obtain ⟨ka, _, hka⟩ := a.2
        obtain ⟨kb, _, hkb⟩ := b.2
        have haK : a.1 ∈ K := hka ▸ ka.2
        have hbK : b.1 ∈ K := hkb ▸ kb.2
        have hx' : (⟨x.val - 3 + 3, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
        have ha : ¬ (a.1.1 x).val < 3 :=
          fun hlt => absurd ((haK x).mp hlt) hx
        have hb : ¬ (b.1.1 x).val < 3 :=
          fun hlt => absurd ((hbK x).mp hlt) hx
        rw [hx'] at hR
        exact Fin.ext (by omega)
    have hcard_a3 : Fintype.card (alternatingGroup (Fin 3) × alternatingGroup (Fin 3)) = 9 := by
      decide
    rw [← hcard_a3, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_dvd_of_injective φN hinj
  have hN_idx_dvd8 : N.index ∣ 8 := by
    have hK_N_dvd4 : N_hom.ker.index ∣ 4 := by
      rw [Subgroup.index_ker]
      have := Subgroup.card_subgroup_dvd_card N_hom.range
      simpa [Fintype.card_prod] using this
    have hcard_mul : Fintype.card N * N.index = Fintype.card G := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_mul_index N
    have hcard_N : Fintype.card N = Fintype.card N_hom.ker :=
      Fintype.card_congr (Equiv.ofBijective (fun x : N_hom.ker => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : N))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
         fun ⟨_, ⟨k, hk, he⟩⟩ => ⟨⟨k, hk⟩, Subtype.ext he⟩⟩).symm
    have hK_mul : Fintype.card K * 2 = Fintype.card G := by
      rw [← hK_idx]; simpa only [Nat.card_eq_fintype_card] using Subgroup.card_mul_index K
    have hNK_mul : Fintype.card N_hom.ker * N_hom.ker.index = Fintype.card K := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_mul_index N_hom.ker
    have hidx_eq : N.index = N_hom.ker.index * 2 := by
      have hpos : 0 < Fintype.card N := Fintype.card_pos
      have : Fintype.card N * N.index = Fintype.card N * (N_hom.ker.index * 2) := by
        rw [hcard_mul, ← hK_mul, ← hNK_mul, hcard_N]; ring
      exact Nat.eq_of_mul_eq_mul_left hpos this
    rw [hidx_eq]
    obtain ⟨c, hc⟩ := hK_N_dvd4
    exact ⟨c, by linarith⟩
  have h6_dvd_G : 6 ∣ Fintype.card G := by
    let stab : Subgroup G :=
      { carrier := {g : G | g.1 0 = 0}
        mul_mem' := fun {a b} ha hb => by change a.1 (b.1 0) = 0; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha => by change a.1⁻¹ 0 = 0; exact a.1.symm_apply_eq.mpr ha.symm }
    have hidx : stab.index = 6 := by
      let φ : G ⧸ stab → Fin 6 := Quotient.lift (fun g => g.1 0) fun a b hab => by
        have : (a⁻¹ * b) ∈ stab := QuotientGroup.leftRel_apply.mp hab
        change (a.1⁻¹ * b.1) 0 = 0 at this
        have := congrArg a.1 this
        simpa [Perm.mul_apply, Equiv.Perm.inv_def] using this.symm
      have hbij : Function.Bijective φ := ⟨fun q₁ q₂ hab =>
        Quotient.inductionOn₂ q₁ q₂ (fun a b h => Quotient.sound (QuotientGroup.leftRel_apply.mpr (by
          change (a.1⁻¹ * b.1) 0 = 0
          change a.1 0 = b.1 0 at h
          rw [Perm.mul_apply, ← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]))) hab,
        fun y => let ⟨g, hg, hgy⟩ := htrans 0 y; ⟨Quotient.mk _ ⟨g, hg⟩, hgy⟩⟩
      simpa [Subgroup.index_eq_card] using Fintype.card_of_bijective hbij
    have hmul : Fintype.card stab * stab.index = Fintype.card G := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_mul_index stab
    rw [hidx] at hmul
    exact ⟨Fintype.card stab, hmul.symm.trans (mul_comm _ 6)⟩
  have h3_dvd_N : 3 ∣ Fintype.card N := by
    have hmul : Fintype.card N * N.index = Fintype.card G := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_mul_index N
    have h3_dvd : 3 ∣ Fintype.card N * N.index := by
      rw [hmul]; exact dvd_trans (by decide : 3 ∣ 6) h6_dvd_G
    have hcop : Nat.Coprime 3 N.index :=
      (Nat.prime_three.coprime_iff_not_dvd).mpr fun h3i =>
        absurd (dvd_trans h3i hN_idx_dvd8) (by decide)
    exact hcop.dvd_of_dvd_mul_right h3_dvd
  -- `N` is normal in `G`!
  have hN_norm : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨⟨k, hkK⟩, hkN, rfl⟩ := hn
    have hgK : g * k * g⁻¹ ∈ K := by
      intro x
      change ((g.1 * k.1 * g.1⁻¹) x).val < 3 ↔ x.val < 3
      rcases hpres g.1 g.2 with hsame | hflip
      · calc ((g.1 * k.1 * g.1⁻¹) x).val < 3
            ↔ (k.1 (g.1⁻¹ x)).val < 3 := hsame _
          _ ↔ (g.1⁻¹ x).val < 3 := hkK _
          _ ↔ x.val < 3 := by simpa using (hsame (g.1⁻¹ x)).symm
      · calc ((g.1 * k.1 * g.1⁻¹) x).val < 3
            ↔ ¬ (k.1 (g.1⁻¹ x)).val < 3 := hflip _
          _ ↔ ¬ (g.1⁻¹ x).val < 3 := not_congr (hkK _)
          _ ↔ x.val < 3 := by
            have := hflip (g.1⁻¹ x); rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
            exact this.symm
    refine ⟨⟨g * k * g⁻¹, hgK⟩, ?_, rfl⟩
    have hkN' : Equiv.Perm.sign (resL ⟨k, hkK⟩) = 1 ∧ Equiv.Perm.sign (resR ⟨k, hkK⟩) = 1 :=
      Prod.mk.inj hkN
    show (Equiv.Perm.sign (resL ⟨g * k * g⁻¹, hgK⟩), Equiv.Perm.sign (resR ⟨g * k * g⁻¹, hgK⟩)) = (1, 1)
    rcases hpres g.1 g.2 with hsame | hflip
    · let gL : Perm (Fin 3) :=
        Equiv.ofBijective (fun i => ⟨(g.1 ⟨i.val, by omega⟩).val, (hsame ⟨i.val, by omega⟩).mpr i.isLt⟩)
          (Finite.injective_iff_bijective.mp fun _ _ h =>
            Fin.ext (by simpa using congrArg Fin.val (g.1.injective (Fin.ext (by simpa using congrArg Fin.val h)))))
      let gR : Perm (Fin 3) :=
        Equiv.ofBijective (fun i => ⟨(g.1 ⟨i.val + 3, by omega⟩).val - 3, by
          have : ¬ (g.1 ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
            have := (hsame ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
          omega⟩)
          (Finite.injective_iff_bijective.mp fun i j h => by
            have hi : ¬ (g.1 ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
              have := (hsame ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
            have hj : ¬ (g.1 ⟨j.val + 3, by omega⟩).val < 3 := fun hlt => by
              have := (hsame ⟨j.val + 3, by omega⟩).mp hlt; dsimp at this; omega
            have hv := congrArg Fin.val h; dsimp at hv
            have := congrArg Fin.val (g.1.injective (Fin.ext (by omega : (g.1 ⟨i.val + 3, by omega⟩).val = (g.1 ⟨j.val + 3, by omega⟩).val)))
            exact Fin.ext (by dsimp at this; omega))
      have hcL : resL ⟨g * k * g⁻¹, hgK⟩ = gL * resL ⟨k, hkK⟩ * gL⁻¹ := by
        ext i; simp [resL, gL, Perm.mul_apply]
        have hi : (g.1⁻¹ ⟨i.val, by omega⟩).val < 3 := by
          have := hsame (g.1⁻¹ ⟨i.val, by omega⟩); rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
          exact this.mp i.isLt
        congr 1; congr 1; congr 1; apply Fin.ext
        have : gL (gL⁻¹ i) = i := gL.apply_symm_apply i
        have := congrArg Fin.val this; dsimp [gL] at this
        have h := congrArg Fin.val (g.1.injective (show g.1 (g.1⁻¹ ⟨i.val, by omega⟩) = g.1 ⟨(gL⁻¹ i).val, by omega⟩ by
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact Fin.ext this.symm))
        exact h
      have hcR : resR ⟨g * k * g⁻¹, hgK⟩ = gR * resR ⟨k, hkK⟩ * gR⁻¹ := by
        ext i
        have hg_eq : g.1.symm ⟨i.val + 3, by omega⟩ = ⟨(gR.symm i).val + 3, by omega⟩ := by
          apply g.1.injective; rw [Equiv.apply_symm_apply]
          have hval : (g.1 ⟨(gR.symm i).val + 3, by omega⟩).val - 3 = i.val := by
            have := congrArg Fin.val (gR.apply_symm_apply i)
            exact this
          have hni : ¬ (g.1 ⟨(gR.symm i).val + 3, by omega⟩).val < 3 := fun hlt => by
            have := (hsame ⟨(gR.symm i).val + 3, by omega⟩).mp hlt; dsimp at this; omega
          exact Fin.ext (by dsimp; omega)
        have hk_eq : (⟨(k.1 ⟨(gR.symm i).val + 3, by omega⟩).val - 3 + 3, by omega⟩ : Fin 6) =
            k.1 ⟨(gR.symm i).val + 3, by omega⟩ := by
          have hk_n : ¬ (k.1 ⟨(gR.symm i).val + 3, by omega⟩).val < 3 := fun hlt => by
            have := (hkK ⟨(gR.symm i).val + 3, by omega⟩).mp hlt; dsimp at this; omega
          exact Fin.ext (by dsimp; omega)
        have hl : (resR ⟨g * k * g⁻¹, hgK⟩ i).val =
            (g.1 (k.1 (g.1.symm ⟨i.val + 3, by omega⟩))).val - 3 := rfl
        have hr : ((gR * resR ⟨k, hkK⟩ * gR⁻¹) i).val =
            (g.1 ⟨(k.1 ⟨(gR.symm i).val + 3, by omega⟩).val - 3 + 3, by omega⟩).val - 3 := rfl
        change (resR ⟨g * k * g⁻¹, hgK⟩ i).val = ((gR * resR ⟨k, hkK⟩ * gR⁻¹) i).val
        rw [hl, hr, hg_eq, hk_eq]
      rw [hcL, hcR, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hkN'.1, hkN'.2]
      simp
    · let gLR : Perm (Fin 3) :=
        Equiv.ofBijective (fun i => ⟨(g.1 ⟨i.val + 3, by omega⟩).val, (hflip ⟨i.val + 3, by omega⟩).mpr (by dsimp; omega)⟩)
          (Finite.injective_iff_bijective.mp fun i j h => by
            have hv : (g.1 ⟨i.val + 3, by omega⟩).val = (g.1 ⟨j.val + 3, by omega⟩).val := by
              simpa using congrArg Fin.val h
            have := congrArg Fin.val (g.1.injective (Fin.ext hv))
            exact Fin.ext (by dsimp at this; omega))
      let gRL : Perm (Fin 3) :=
        Equiv.ofBijective (fun i => ⟨(g.1 ⟨i.val, by omega⟩).val - 3, by
          have : ¬ (g.1 ⟨i.val, by omega⟩).val < 3 := (hflip ⟨i.val, by omega⟩).not.mpr (by simp [i.isLt])
          omega⟩)
          (Finite.injective_iff_bijective.mp fun i j h => by
            have hi : ¬ (g.1 ⟨i.val, by omega⟩).val < 3 := (hflip ⟨i.val, by omega⟩).not.mpr (by simp [i.isLt])
            have hj : ¬ (g.1 ⟨j.val, by omega⟩).val < 3 := (hflip ⟨j.val, by omega⟩).not.mpr (by simp [j.isLt])
            have hv := congrArg Fin.val h; dsimp at hv
            have := congrArg Fin.val (g.1.injective (Fin.ext (by omega : (g.1 ⟨i.val, by omega⟩).val = (g.1 ⟨j.val, by omega⟩).val)))
            exact Fin.ext (by dsimp at this; omega))
      have hcL : resL ⟨g * k * g⁻¹, hgK⟩ = gLR * resR ⟨k, hkK⟩ * gLR⁻¹ := by
        ext i
        have hg_eq : g.1.symm ⟨i.val, by omega⟩ = ⟨(gLR.symm i).val + 3, by omega⟩ := by
          apply g.1.injective; rw [Equiv.apply_symm_apply]
          have hval : (g.1 ⟨(gLR.symm i).val + 3, by omega⟩).val = i.val := by
            have := congrArg Fin.val (gLR.apply_symm_apply i)
            exact this
          exact Fin.ext (by dsimp; omega)
        have hk_eq : (⟨(k.1 ⟨(gLR.symm i).val + 3, by omega⟩).val - 3 + 3, by omega⟩ : Fin 6) =
            k.1 ⟨(gLR.symm i).val + 3, by omega⟩ := by
          have hk_n : ¬ (k.1 ⟨(gLR.symm i).val + 3, by omega⟩).val < 3 := fun hlt => by
            have := (hkK ⟨(gLR.symm i).val + 3, by omega⟩).mp hlt; dsimp at this; omega
          exact Fin.ext (by dsimp; omega)
        have hl : (resL ⟨g * k * g⁻¹, hgK⟩ i).val =
            (g.1 (k.1 (g.1.symm ⟨i.val, by omega⟩))).val := rfl
        have hr : ((gLR * resR ⟨k, hkK⟩ * gLR⁻¹) i).val =
            (g.1 ⟨(k.1 ⟨(gLR.symm i).val + 3, by omega⟩).val - 3 + 3, by omega⟩).val := rfl
        change (resL ⟨g * k * g⁻¹, hgK⟩ i).val = ((gLR * resR ⟨k, hkK⟩ * gLR⁻¹) i).val
        rw [hl, hr, hg_eq, hk_eq]
      have hcR : resR ⟨g * k * g⁻¹, hgK⟩ = gRL * resL ⟨k, hkK⟩ * gRL⁻¹ := by
        ext i
        have hg_eq : g.1.symm ⟨i.val + 3, by omega⟩ = ⟨(gRL.symm i).val, by omega⟩ := by
          apply g.1.injective; rw [Equiv.apply_symm_apply]
          have hval : (g.1 ⟨(gRL.symm i).val, by omega⟩).val - 3 = i.val := by
            have := congrArg Fin.val (gRL.apply_symm_apply i)
            exact this
          have hni : ¬ (g.1 ⟨(gRL.symm i).val, by omega⟩).val < 3 :=
            (hflip ⟨(gRL.symm i).val, by omega⟩).not.mpr (by simp [(gRL.symm i).isLt])
          exact Fin.ext (by dsimp; omega)
        have hl : (resR ⟨g * k * g⁻¹, hgK⟩ i).val =
            (g.1 (k.1 (g.1.symm ⟨i.val + 3, by omega⟩))).val - 3 := rfl
        have hr : ((gRL * resL ⟨k, hkK⟩ * gRL⁻¹) i).val =
            (g.1 (k.1 ⟨(gRL.symm i).val, by omega⟩)).val - 3 := rfl
        change (resR ⟨g * k * g⁻¹, hgK⟩ i).val = ((gRL * resL ⟨k, hkK⟩ * gRL⁻¹) i).val
        rw [hl, hr, hg_eq]
      change (sign (resL ⟨g * k * g⁻¹, hgK⟩), sign (resR ⟨g * k * g⁻¹, hgK⟩)) = (1, 1)
      rw [hcL, hcR]
      simp only [map_mul, map_inv, hkN'.1, hkN'.2, mul_one, mul_inv_cancel]
  -- Since `|N| ∣ 9` and `3 ∣ |N|`, either `|N| = 3` (impossible!) or `|N| = 9`.
  have hN_card9 : Fintype.card N = 9 := by
    have hcases : Fintype.card N = 3 ∨ Fintype.card N = 9 := by
      have hle : Fintype.card N ≤ 9 := Nat.le_of_dvd (by decide) hN_card_dvd9
      obtain ⟨c, hc⟩ := h3_dvd_N
      have hc_dvd : c ∣ 3 := by
        obtain ⟨d, hd⟩ := hN_card_dvd9
        exact ⟨d, by nlinarith⟩
      have hc_cases : c = 1 ∨ c = 3 := by
        have hpos : 0 < c := Nat.pos_of_dvd_of_pos hc_dvd (by decide)
        have hc_le : c ≤ 3 := Nat.le_of_dvd (by decide) hc_dvd
        have hne2 : c ≠ 2 := fun h2 => by rw [h2] at hc_dvd; exact absurd hc_dvd (by decide)
        omega
      rcases hc_cases with rfl | rfl <;> omega
    rcases hcases with hN3 | hN9
    · -- Exclude `|N| = 3`: the 3 matchings fixed by the generator `r` of `N` give a 2-group action fixing a matching → 3 pairs!
      exfalso
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨⟨r, hrN⟩, hr_ord⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hN3])
      have hord_rG : orderOf r = 3 := by
        simpa [Subgroup.orderOf_mk] using hr_ord
      have hord_r : orderOf r.1 = 3 := by
        simpa [Subgroup.orderOf_coe] using hord_rG
      have ⟨kr, hkrN, hkr_eq⟩ := hrN
      have hr_pow3 : r.1 ^ 3 = 1 := by rw [← hord_r, pow_orderOf_eq_one]
      have hne_id : r.1 ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hord_r; omega
      -- Since `r ∈ K` and `sign(resL r) = sign(resR r) = 1`, `resL r` and `resR r` are BOTH 3-cycles (neither can be 1, otherwise `N` has order 3 ⇒ `K` would fail transitivity on one triple!).
      have hresL_ne : resL kr ≠ 1 := fun h1 => by
        -- If `r` fixes `{0,1,2}`, then for any `g ∈ G` exchanging triples, `g * r * g⁻¹ ∈ N` fixes `{3,4,5}` and moves `{0,1,2}`, so `|N| ≥ 9`!
        obtain ⟨sw, hsw_mem, hsw0⟩ := htrans 0 3
        have hsw_flip : ∀ x : Fin 6, (sw x).val < 3 ↔ ¬ x.val < 3 := by
          rcases hpres sw hsw_mem with hsame | hflip
          · exfalso; have := (hsame 0).mpr (by decide); rw [hsw0] at this; exact absurd this (by decide)
          · exact hflip
        let r' : G := ⟨sw, hsw_mem⟩ * r * ⟨sw, hsw_mem⟩⁻¹
        have hr'_N : r' ∈ N := hN_norm.conj_mem r hrN ⟨sw, hsw_mem⟩
        have hr'_ne_r : ∀ i : Fin 3, r' ≠ r ^ i.val := fun i he => by
          have hr_fix : ∀ x : Fin 6, x.val < 3 → r.1 x = x := fun x hx => by
            have := congrArg (fun p : Perm (Fin 3) => (p ⟨x.val, hx⟩).val) h1
            have h1' : (resL kr ⟨x.val, hx⟩).val = x.val := by simpa using this
            dsimp [resL] at h1'
            exact Fin.ext (by rw [← hkr_eq]; exact h1')
          have hri_fix : ∀ x : Fin 6, x.val < 3 → (r.1 ^ i.val) x = x := fun x hx => by
            clear he; induction i.val with
            | zero => rfl
            | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hr_fix x hx]
          have hmv : ∃ x : Fin 6, x.val < 3 ∧ r'.1 x ≠ x := by
            have hex : ∃ y : Fin 6, r.1 y ≠ y := by
              by_contra h; push Not at h; exact hne_id (Equiv.ext h)
            obtain ⟨y, hy⟩ := hex
            have hyn : ¬ y.val < 3 := fun hlt => hy (hr_fix y hlt)
            refine ⟨sw y, (hsw_flip y).mpr hyn, fun hfx => hy ?_⟩
            have := congrArg sw.symm hfx
            simpa [r', Perm.mul_apply, Equiv.Perm.inv_def] using this
          obtain ⟨x, hx, hmx⟩ := hmv
          have he' : r'.1 x = (r.1 ^ i.val) x := by
            have := congrArg (fun g : G => g.1 x) he
            simpa using this
          rw [hri_fix x hx] at he'; exact hmx he'
        have hcard4 : ({1, r, r ^ 2, r'} : Finset G).card = 4 := by
          have hr2 : r ^ 2 ≠ 1 := fun h => by
            have := orderOf_dvd_of_pow_eq_one h; rw [hord_rG] at this; omega
          have hrr2 : r ≠ r ^ 2 := fun h => by
            have : r = 1 := by
              have := congrArg (· * r⁻¹) h; simpa [pow_two, mul_assoc] using this.symm
            exact hne_id (congrArg Subtype.val this)
          have hr1 : r ≠ 1 := fun h => hne_id (congrArg Subtype.val h)
          have h0' : r' ≠ 1 := by simpa using hr'_ne_r 0
          have h1' : r' ≠ r := by simpa using hr'_ne_r 1
          have h2' : r' ≠ r ^ 2 := by simpa using hr'_ne_r 2
          simp [hr1.symm, hr2.symm, hrr2, h0'.symm, h1'.symm, h2'.symm]
        have hsub : ({1, r, r ^ 2, r'} : Finset G) ⊆ Finset.univ.filter (fun g : G => g ∈ N) := by
          intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hg with rfl | rfl | rfl | rfl
          · exact N.one_mem
          · exact hrN
          · exact N.pow_mem hrN 2
          · exact hr'_N
        have h4_le : 4 ≤ Fintype.card N := by
          have := Finset.card_le_card hsub
          rw [hcard4] at this
          simpa [Fintype.card_subtype] using this
        omega
      have hresR_ne : resR kr ≠ 1 := fun h1 => by
        obtain ⟨sw, hsw_mem, hsw0⟩ := htrans 0 3
        have hsw_flip : ∀ x : Fin 6, (sw x).val < 3 ↔ ¬ x.val < 3 := by
          rcases hpres sw hsw_mem with hsame | hflip
          · exfalso; have := (hsame 0).mpr (by decide); rw [hsw0] at this; exact absurd this (by decide)
          · exact hflip
        let r' : G := ⟨sw, hsw_mem⟩ * r * ⟨sw, hsw_mem⟩⁻¹
        have hr'_N : r' ∈ N := hN_norm.conj_mem r hrN ⟨sw, hsw_mem⟩
        have hr_fix : ∀ x : Fin 6, ¬ x.val < 3 → r.1 x = x := fun x hx => by
          have := congrArg (fun p : Perm (Fin 3) => (p ⟨x.val - 3, by omega⟩).val) h1
          have h1' : (resR kr ⟨x.val - 3, by omega⟩).val = x.val - 3 := by simpa using this
          dsimp [resR] at h1'
          have hx' : (⟨x.val - 3 + 3, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
          have hkr_val : kr.1.1 x = r.1 x := congrArg (fun g : G => g.1 x) hkr_eq
          rw [hx', hkr_val] at h1'
          have hnr : ¬ (r.1 x).val < 3 := fun hlt => absurd ((kr.2 x).mp (by rwa [hkr_val])) hx
          exact Fin.ext (by omega)
        have hr'_ne_r : ∀ i : Fin 3, r' ≠ r ^ i.val := fun i he => by
          have hri_fix : ∀ x : Fin 6, ¬ x.val < 3 → (r.1 ^ i.val) x = x := fun x hx => by
            clear he; induction i.val with
            | zero => rfl
            | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hr_fix x hx]
          have hmv : ∃ x : Fin 6, ¬ x.val < 3 ∧ r'.1 x ≠ x := by
            have hex : ∃ y : Fin 6, r.1 y ≠ y := by
              by_contra h; push Not at h; exact hne_id (Equiv.ext h)
            obtain ⟨y, hy⟩ := hex
            have hylt : y.val < 3 := by_contra fun h => hy (hr_fix y h)
            refine ⟨sw y, (hsw_flip y).not.mpr (not_not.mpr hylt), fun hfx => hy ?_⟩
            have := congrArg sw.symm hfx
            simpa [r', Perm.mul_apply, Equiv.Perm.inv_def] using this
          obtain ⟨x, hx, hmx⟩ := hmv
          have he' : r'.1 x = (r.1 ^ i.val) x := by
            have := congrArg (fun g : G => g.1 x) he
            simpa using this
          rw [hri_fix x hx] at he'; exact hmx he'
        have hcard4 : ({1, r, r ^ 2, r'} : Finset G).card = 4 := by
          have hr2 : r ^ 2 ≠ 1 := fun h => by
            have := orderOf_dvd_of_pow_eq_one h; rw [hord_rG] at this; omega
          have hrr2 : r ≠ r ^ 2 := fun h => by
            have : r = 1 := by
              have := congrArg (· * r⁻¹) h; simpa [pow_two, mul_assoc] using this.symm
            exact hne_id (congrArg Subtype.val this)
          have hr1 : r ≠ 1 := fun h => hne_id (congrArg Subtype.val h)
          have h0' : r' ≠ 1 := by simpa using hr'_ne_r 0
          have h1' : r' ≠ r := by simpa using hr'_ne_r 1
          have h2' : r' ≠ r ^ 2 := by simpa using hr'_ne_r 2
          simp [hr1.symm, hr2.symm, hrr2, h0'.symm, h1'.symm, h2'.symm]
        have hsub : ({1, r, r ^ 2, r'} : Finset G) ⊆ Finset.univ.filter (fun g : G => g ∈ N) := by
          intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hg with rfl | rfl | rfl | rfl
          · exact N.one_mem
          · exact hrN
          · exact N.pow_mem hrN 2
          · exact hr'_N
        have h4_le : 4 ≤ Fintype.card N := by
          have := Finset.card_le_card hsub
          rw [hcard4] at this
          simpa [Fintype.card_subtype] using this
        omega
      -- Every element of `N` is a power of `r` (`|N| = 3`).
      -- Define the 3 matchings fixed by `r`: `M_c = { {i, r^c(p₀)} }` where `p₀ : Fin 6` has `p₀.val ≥ 3`!
      let M_match (c : Fin 3) : Fin 6 → Fin 6 :=
        let p : Fin 6 := (r.1 ^ c.val) 3
        fun x =>
          if x = 0 then p
          else if x = r.1 0 then r.1 p
          else if x = (r.1 ^ 2) 0 then (r.1 ^ 2) p
          else if x = p then 0
          else if x = r.1 p then r.1 0
          else (r.1 ^ 2) 0
      -- Use a `decide`-verified helper on `r`: `r.1` is a product of two 3-cycles, so we can relabel to `c3 0 1 2 * c3 3 4 5` or `c3 0 1 2 * c3 3 5 4` — OR just note the 3 matchings are precisely the fixed-point-free involutions commuting with `r.1` that swap the two triples!
      let MatchSet : Set (Perm (Fin 6)) :=
        {τ | τ ^ 2 = 1 ∧ (∀ x, τ x ≠ x) ∧ τ * r.1 = r.1 * τ ∧ ∀ x, (τ x).val < 3 ↔ ¬ x.val < 3}
      have hM_card : (Finset.univ.filter fun τ : Perm (Fin 6) =>
          τ ^ 2 = 1 ∧ (∀ x, τ x ≠ x) ∧ τ * r.1 = r.1 * τ ∧
          ∀ x, (τ x).val < 3 ↔ ¬ x.val < 3).card = 3 := by
        have hkrK : ∀ x : Fin 6, (r.1 x).val < 3 ↔ x.val < 3 := fun x => by
          have hv : kr.1.1 x = r.1 x := congrArg (fun g : G => g.1 x) hkr_eq
          rw [← hv]; exact kr.2 x
        exact card_commuting_involutions_two_triples r.1 hkrK hr_pow3
          (by by_contra hall; push Not at hall; exact hresL_ne (Equiv.ext fun i => Fin.ext (by
            have h1 := congrArg Fin.val (hall i)
            have hv : kr.1.1 ⟨i.val, by omega⟩ = r.1 ⟨i.val, by omega⟩ := congrArg (fun g : G => g.1 _) hkr_eq
            change (kr.1.1 ⟨i.val, by omega⟩).val = i.val
            rw [hv]; exact h1)))
          (by by_contra hall; push Not at hall; exact hresR_ne (Equiv.ext fun i => Fin.ext (by
            have h1 := congrArg Fin.val (hall i)
            have hv : kr.1.1 ⟨i.val + 3, by omega⟩ = r.1 ⟨i.val + 3, by omega⟩ := congrArg (fun g : G => g.1 _) hkr_eq
            change (kr.1.1 ⟨i.val + 3, by omega⟩).val - 3 = i.val
            rw [hv, h1]; dsimp; omega)))
      -- `G` acts on this 3-element set `Mfin` by conjugation, and `N` acts trivially!
      let Mfin : Finset (Perm (Fin 6)) := Finset.univ.filter fun τ : Perm (Fin 6) =>
        τ ^ 2 = 1 ∧ (∀ x, τ x ≠ x) ∧ τ * r.1 = r.1 * τ ∧ ∀ x, (τ x).val < 3 ↔ ¬ x.val < 3
      have hconj_mem : ∀ g : G, ∀ τ ∈ Mfin, g.1 * τ * g.1⁻¹ ∈ Mfin := by
        intro g τ hτ
        simp only [Mfin, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨by
          rw [pow_two]
          calc g.1 * τ * g.1⁻¹ * (g.1 * τ * g.1⁻¹) = g.1 * (τ * τ) * g.1⁻¹ := by group
            _ = g.1 * 1 * g.1⁻¹ := by rw [← pow_two, hτ.1]
            _ = 1 := by group,
          fun x he => hτ.2.1 (g.1⁻¹ x) (by
            have := congrArg (fun u => g.1⁻¹ u) he; simpa [Perm.mul_apply, Equiv.Perm.inv_def] using this),
          ?_, fun x => ?_⟩
        · -- `g⁻¹ * r * g ∈ N` has order 3, so it equals `r` or `r^2`, both commuting with `τ`!
          have hN_cyc : ∀ n : G, n ∈ N → n = 1 ∨ n = r ∨ n = r ^ 2 := fun n hn => by
            let s : Finset G := {1, r, r ^ 2}
            have hr1 : r ≠ 1 := fun h => hne_id (congrArg Subtype.val h)
            have hr2 : r ^ 2 ≠ 1 := fun h => by
              have := orderOf_dvd_of_pow_eq_one h; rw [hord_rG] at this; omega
            have hrr2 : r ≠ r ^ 2 := fun h => hr1 (by
              have := congrArg (· * r⁻¹) h; simpa [pow_two, mul_assoc] using this.symm)
            have hsub : s ⊆ Finset.univ.filter (fun x : G => x ∈ N) := by
              intro x hx; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hx with rfl | rfl | rfl
              · exact N.one_mem
              · exact hrN
              · exact N.pow_mem hrN 2
            have heq : s = Finset.univ.filter (fun x : G => x ∈ N) :=
              Finset.eq_of_subset_of_card_le hsub (by
                rw [show s.card = 3 by simp [s, hr1.symm, hr2.symm, hrr2]]
                have hfc : (Finset.univ.filter (fun x : G => x ∈ N)).card = Fintype.card N :=
                  (Fintype.card_subtype _).symm
                rw [hfc, hN3])
            have hm : n ∈ s := heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
            simpa [s] using hm
          rcases hN_cyc (g⁻¹ * r * g) (hN_norm.conj_mem r hrN g⁻¹) with h1 | h1 | h1
          · exfalso; have h1' : g.1⁻¹ * r.1 * g.1 = 1 := congrArg Subtype.val h1
            have : r.1 = 1 := by
              calc r.1 = g.1 * (g.1⁻¹ * r.1 * g.1) * g.1⁻¹ := by group
                _ = 1 := by rw [h1']; group
            exact hne_id this
          · have h1' : g.1⁻¹ * r.1 * g.1 = r.1 := congrArg Subtype.val h1
            calc g.1 * τ * g.1⁻¹ * r.1 = g.1 * (τ * (g.1⁻¹ * r.1 * g.1)) * g.1⁻¹ := by group
              _ = g.1 * (τ * r.1) * g.1⁻¹ := by rw [h1']
              _ = g.1 * (r.1 * τ) * g.1⁻¹ := by rw [hτ.2.2.1]
              _ = g.1 * ((g.1⁻¹ * r.1 * g.1) * τ) * g.1⁻¹ := by rw [h1']
              _ = r.1 * (g.1 * τ * g.1⁻¹) := by group
          · have h1' : g.1⁻¹ * r.1 * g.1 = r.1 ^ 2 := congrArg Subtype.val h1
            have hcomm2 : τ * r.1 ^ 2 = r.1 ^ 2 * τ := by
              rw [pow_two, ← mul_assoc, hτ.2.2.1, mul_assoc, hτ.2.2.1, ← mul_assoc]
            calc g.1 * τ * g.1⁻¹ * r.1 = g.1 * (τ * (g.1⁻¹ * r.1 * g.1)) * g.1⁻¹ := by group
              _ = g.1 * (τ * r.1 ^ 2) * g.1⁻¹ := by rw [h1']
              _ = g.1 * (r.1 ^ 2 * τ) * g.1⁻¹ := by rw [hcomm2]
              _ = g.1 * ((g.1⁻¹ * r.1 * g.1) * τ) * g.1⁻¹ := by rw [h1']
              _ = r.1 * (g.1 * τ * g.1⁻¹) := by group
        · rcases hpres g.1 g.2 with hsame | hflip
          · calc (g.1 (τ (g.1⁻¹ x))).val < 3 ↔ (τ (g.1⁻¹ x)).val < 3 := hsame _
              _ ↔ ¬ (g.1⁻¹ x).val < 3 := hτ.2.2.2 _
              _ ↔ ¬ x.val < 3 := not_congr (by
                have := hsame (g.1⁻¹ x); rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this.symm)
          · calc (g.1 (τ (g.1⁻¹ x))).val < 3 ↔ ¬ (τ (g.1⁻¹ x)).val < 3 := hflip _
              _ ↔ (g.1⁻¹ x).val < 3 := by rw [hτ.2.2.2, not_not]
              _ ↔ ¬ x.val < 3 := by
                have := hflip (g.1⁻¹ x); rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
                exact (not_iff_comm.mp this.symm).symm
      -- Since `G / N` is a 2-group (order dividing 8) acting on the 3-element set `Mfin`, there is a fixed point `τ₀ ∈ Mfin`!
      have hfix : ∃ τ₀ ∈ Mfin, ∀ g : G, g.1 * τ₀ * g.1⁻¹ = τ₀ := by
        obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp (by rw [hM_card]; decide)
        let orb (τ : Perm (Fin 6)) : Finset (Perm (Fin 6)) :=
          Finset.univ.image fun g : G => g.1 * τ * g.1⁻¹
        have horb_size : ∀ τ ∈ Mfin, (orb τ).card = 1 ∨ (orb τ).card = 2 := fun τ hτ => by
          have hsub : orb τ ⊆ Mfin := fun u hu => by
            obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu; exact hconj_mem g τ hτ
          have hle3 : (orb τ).card ≤ 3 := (Finset.card_le_card hsub).trans (le_of_eq hM_card)
          have hpos : 0 < (orb τ).card := Finset.card_pos.mpr ⟨τ, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
          -- `N` fixes `τ`, so `|(orb τ)| ∣ N.index ∣ 8`, hence `|(orb τ)| ≠ 3`!
          let stab : Subgroup G :=
            { carrier := {g : G | g.1 * τ * g.1⁻¹ = τ}
              mul_mem' := fun {a b} ha hb => by
                change (a.1 * b.1) * τ * (a.1 * b.1)⁻¹ = τ
                calc (a.1 * b.1) * τ * (a.1 * b.1)⁻¹ = a.1 * (b.1 * τ * b.1⁻¹) * a.1⁻¹ := by group
                  _ = a.1 * τ * a.1⁻¹ := by rw [hb]
                  _ = τ := ha
              one_mem' := by simp
              inv_mem' := fun {a} ha => by
                change a.1⁻¹ * τ * a.1 = τ
                calc a.1⁻¹ * τ * a.1 = a.1⁻¹ * (a.1 * τ * a.1⁻¹) * a.1 := by rw [ha]
                  _ = τ := by group }
          have hN_le_stab : N ≤ stab := by
            intro n hn
            have hN_cyc : n = 1 ∨ n = r ∨ n = r ^ 2 := by
              let s : Finset G := {1, r, r ^ 2}
              have hr1 : r ≠ 1 := fun h => hne_id (congrArg Subtype.val h)
              have hr2 : r ^ 2 ≠ 1 := fun h => by
                have := orderOf_dvd_of_pow_eq_one h; rw [hord_rG] at this; omega
              have hrr2 : r ≠ r ^ 2 := fun h => hr1 (by
                have := congrArg (· * r⁻¹) h; simpa [pow_two, mul_assoc] using this.symm)
              have hsub' : s ⊆ Finset.univ.filter (fun x : G => x ∈ N) := by
                intro x hx; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hx with rfl | rfl | rfl
                · exact N.one_mem
                · exact hrN
                · exact N.pow_mem hrN 2
              have heq : s = Finset.univ.filter (fun x : G => x ∈ N) :=
                Finset.eq_of_subset_of_card_le hsub' (by
                  rw [show s.card = 3 by simp [s, hr1.symm, hr2.symm, hrr2]]
                  have hfc : (Finset.univ.filter (fun x : G => x ∈ N)).card = Fintype.card N :=
                    (Fintype.card_subtype _).symm
                  rw [hfc, hN3])
              have hm : n ∈ s := heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
              simpa [s] using hm
            have hτc : τ * r.1 = r.1 * τ := (Finset.mem_filter.mp hτ).2.2.2.1
            rcases hN_cyc with hn1 | hnr | hnr2
            · rw [hn1]; change (1 : Perm (Fin 6)) * τ * 1⁻¹ = τ; simp
            · rw [hnr]; change r.1 * τ * r.1⁻¹ = τ; rw [← hτc]; group
            · rw [hnr2]; change r.1 ^ 2 * τ * (r.1 ^ 2)⁻¹ = τ
              have hc2 : τ * r.1 ^ 2 = r.1 ^ 2 * τ := by
                rw [pow_two, ← mul_assoc, hτc, mul_assoc, hτc, ← mul_assoc]
              rw [← hc2]; group
          have hidx_eq : stab.index = (orb τ).card := by
            let φ : G ⧸ stab → orb τ := Quotient.lift (fun g => ⟨g.1 * τ * g.1⁻¹, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩)
              fun a b hab => by
                apply Subtype.ext
                have hmem : a⁻¹ * b ∈ stab := QuotientGroup.leftRel_apply.mp hab
                change (a.1⁻¹ * b.1) * τ * (a.1⁻¹ * b.1)⁻¹ = τ at hmem
                calc a.1 * τ * a.1⁻¹ = a.1 * ((a.1⁻¹ * b.1) * τ * (a.1⁻¹ * b.1)⁻¹) * a.1⁻¹ := by rw [hmem]
                  _ = b.1 * τ * b.1⁻¹ := by group
            have hbij : Function.Bijective φ := ⟨fun q₁ q₂ h =>
              Quotient.inductionOn₂ q₁ q₂ (fun a b hab => Quotient.sound (QuotientGroup.leftRel_apply.mpr (by
                have heq : a.1 * τ * a.1⁻¹ = b.1 * τ * b.1⁻¹ := congrArg Subtype.val hab
                change (a.1⁻¹ * b.1) * τ * (a.1⁻¹ * b.1)⁻¹ = τ
                calc (a.1⁻¹ * b.1) * τ * (a.1⁻¹ * b.1)⁻¹ = a.1⁻¹ * (b.1 * τ * b.1⁻¹) * a.1 := by group
                  _ = a.1⁻¹ * (a.1 * τ * a.1⁻¹) * a.1 := by rw [← heq]
                  _ = τ := by group))) h,
              fun ⟨u, hu⟩ => by
                obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu
                exact ⟨Quotient.mk _ g, rfl⟩⟩
            simpa [Subgroup.index_eq_card] using Fintype.card_of_bijective hbij
          have hdvd8 : (orb τ).card ∣ 8 := by
            rw [← hidx_eq]
            have hdiv : stab.index ∣ N.index := Subgroup.index_dvd_of_le hN_le_stab
            exact dvd_trans hdiv hN_idx_dvd8
          have hne3 : (orb τ).card ≠ 3 := fun h3 => by rw [h3] at hdvd8; exact absurd hdvd8 (by decide)
          omega
        rcases horb_size τ₀ hτ₀ with h1 | h2
        · refine ⟨τ₀, hτ₀, fun g => ?_⟩
          have hmem1 : τ₀ ∈ orb τ₀ := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
          have hmemg : g.1 * τ₀ * g.1⁻¹ ∈ orb τ₀ := Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
          exact Finset.card_le_one.mp (le_of_eq h1) _ hmemg _ hmem1
        · -- The remaining element `τ₁ ∈ Mfin \ orb τ₀` has orbit size 1!
          have hne : (Mfin \ orb τ₀).card = 1 := by
            have hsub : orb τ₀ ⊆ Mfin := fun u hu => by
              obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu; exact hconj_mem g τ₀ hτ₀
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hM_card, h2]
          obtain ⟨τ₁, hτ₁_eq⟩ := Finset.card_eq_one.mp hne
          have hτ₁_mem : τ₁ ∈ Mfin := (Finset.mem_sdiff.mp (hτ₁_eq ▸ Finset.mem_singleton_self τ₁)).1
          refine ⟨τ₁, hτ₁_mem, fun g => ?_⟩
          by_contra hne_g
          have hmem_sdiff : g.1 * τ₁ * g.1⁻¹ ∈ Mfin \ orb τ₀ := by
            refine Finset.mem_sdiff.mpr ⟨hconj_mem g τ₁ hτ₁_mem, fun horb => ?_⟩
            obtain ⟨h, _, hh⟩ := Finset.mem_image.mp horb
            have : τ₁ = (g⁻¹ * h).1 * τ₀ * (g⁻¹ * h).1⁻¹ := by
              change τ₁ = (g.1⁻¹ * h.1) * τ₀ * (g.1⁻¹ * h.1)⁻¹
              calc τ₁ = g.1⁻¹ * (g.1 * τ₁ * g.1⁻¹) * g.1 := by group
                _ = g.1⁻¹ * (h.1 * τ₀ * h.1⁻¹) * g.1 := by rw [hh]
                _ = (g.1⁻¹ * h.1) * τ₀ * (g.1⁻¹ * h.1)⁻¹ := by group
            have hnot : τ₁ ∉ orb τ₀ := (Finset.mem_sdiff.mp (hτ₁_eq ▸ Finset.mem_singleton_self τ₁)).2
            exact hnot (Finset.mem_image.mpr ⟨g⁻¹ * h, Finset.mem_univ _, this.symm⟩)
          rw [hτ₁_eq, Finset.mem_singleton] at hmem_sdiff
          exact hne_g hmem_sdiff
      obtain ⟨τ₀, hτ₀, hτ₀_fix⟩ := hfix
      have hτ₀_spec := (Finset.mem_filter.mp hτ₀).2
      exact no_three_pairs_of_cond4 htrans hcond hno τ₀
        (fun x => congrFun (congrArg DFunLike.coe hτ₀_spec.1) x)
        hτ₀_spec.2.1
        (fun g hg x => by
          have := congrFun (congrArg DFunLike.coe (hτ₀_fix ⟨g, hg⟩)) (g x)
          simpa [Perm.mul_apply, Equiv.Perm.inv_def] using this)
    · exact hN9
  -- Now `|N| = 9`, so `N` contains ALL pairs of even permutations on the two triples!
  have hN_all : ∀ (σ₁ σ₂ : Perm (Fin 3)),
      Equiv.Perm.sign σ₁ = 1 → Equiv.Perm.sign σ₂ = 1 →
      ∃ n ∈ N, (∀ i : Fin 3, (n.1 ⟨i.val, by omega⟩).val = (σ₁ i).val) ∧
               (∀ i : Fin 3, (n.1 ⟨i.val + 3, by omega⟩).val = (σ₂ i).val + 3) := by
    let φN : N →* alternatingGroup (Fin 3) × alternatingGroup (Fin 3) :=
      { toFun := fun n =>
          have hn : n.1 ∈ K := by obtain ⟨k, _, hk⟩ := n.2; exact hk ▸ k.2
          have hmem : (⟨n.1, hn⟩ : K) ∈ N_hom.ker := by
            obtain ⟨k, hk, he⟩ := n.2; exact (show (⟨n.1, hn⟩ : K) = k from Subtype.ext he.symm) ▸ hk
          have hs : (Equiv.Perm.sign (resL ⟨n.1, hn⟩), Equiv.Perm.sign (resR ⟨n.1, hn⟩)) = (1, 1) := hmem
          (⟨resL ⟨n.1, hn⟩, congrArg Prod.fst hs⟩, ⟨resR ⟨n.1, hn⟩, congrArg Prod.snd hs⟩)
        map_one' := by ext i <;> simp [resL, resR]
        map_mul' := fun a b => by
          apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.Perm.ext <;> intro i
          · rfl
          · obtain ⟨ka, _, hka⟩ := a.2
            have haK : a.1 ∈ K := hka ▸ ka.2
            obtain ⟨kb, _, hkb⟩ := b.2
            have hbK : b.1 ∈ K := hkb ▸ kb.2
            have hnot : ¬ (b.1.1 ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
              have := (hbK ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
            have hfin_eq : (⟨(b.1.1 ⟨i.val + 3, by omega⟩).val - 3 + 3, by omega⟩ : Fin 6) =
                b.1.1 ⟨i.val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
            exact Fin.ext (by
              have hl : (resR ⟨(a * b).1, K.mul_mem haK hbK⟩ i).val =
                  (a.1.1 (b.1.1 ⟨i.val + 3, by omega⟩)).val - 3 := rfl
              have hr : (resR ⟨a.1, haK⟩ (resR ⟨b.1, hbK⟩ i)).val =
                  (a.1.1 ⟨(b.1.1 ⟨i.val + 3, by omega⟩).val - 3 + 3, by omega⟩).val - 3 := rfl
              change (resR ⟨(a * b).1, K.mul_mem haK hbK⟩ i).val =
                  (resR ⟨a.1, haK⟩ (resR ⟨b.1, hbK⟩ i)).val
              rw [hl, hr, hfin_eq]) }
    have hinj : Function.Injective φN := fun a b he => by
      apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
      by_cases hx : x.val < 3
      · exact Fin.ext (congrArg (fun p => (p.1.1 ⟨x.val, hx⟩).val) he)
      · have hR := congrArg (fun p => (p.2.1 ⟨x.val - 3, by omega⟩).val) he
        dsimp [φN, resR] at hR
        obtain ⟨ka, _, hka⟩ := a.2; obtain ⟨kb, _, hkb⟩ := b.2
        have haK : a.1 ∈ K := hka ▸ ka.2
        have hbK : b.1 ∈ K := hkb ▸ kb.2
        have ha : ¬ (a.1.1 x).val < 3 := fun hlt => absurd ((haK x).mp hlt) hx
        have hb : ¬ (b.1.1 x).val < 3 := fun hlt => absurd ((hbK x).mp hlt) hx
        have hx' : (⟨x.val - 3 + 3, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
        rw [hx'] at hR
        exact Fin.ext (by omega)
    have hsurj : Function.Surjective φN :=
      ((Fintype.bijective_iff_injective_and_card φN).mpr ⟨hinj, by rw [hN_card9]; decide⟩).2
    intro σ₁ σ₂ h1 h2
    obtain ⟨⟨n, hn⟩, hne⟩ := hsurj (⟨σ₁, h1⟩, ⟨σ₂, h2⟩)
    have ⟨k, _, hk⟩ := hn
    refine ⟨n, hn, fun i => ?_, fun i => ?_⟩
    · exact congrArg (fun p => (p.1.1 i).val) hne
    · have hR := congrArg (fun p => (p.2.1 i).val) hne
      dsimp [φN, resR] at hR
      have hnK : n ∈ K := hk ▸ k.2
      have hni : ¬ (n.1 ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
        have := (hnK ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
      omega
  -- Every exchange `g ∈ G \ K` must be even AND have `g^2` a product of two transpositions!
  have hexch_even : ∀ g ∈ G, (∀ x : Fin 6, (g x).val < 3 ↔ ¬ x.val < 3) →
      Equiv.Perm.sign g = 1 ∧ ∃ (g2 : Perm (Fin 6)), g2 = g ^ 2 ∧ g2 ^ 2 = 1 ∧ g2 ≠ 1 := by
    intro g hg hflip
    -- Show `g^2` induces a transposition on each triple!
    have hsqK : ∀ x : Fin 6, ((g ^ 2) x).val < 3 ↔ x.val < 3 := fun x => by
      rw [pow_two, Perm.mul_apply, hflip (g x), hflip x, not_not]
    let ksq : K := ⟨⟨g ^ 2, G.pow_mem hg 2⟩, hsqK⟩
    let eLR : Fin 3 ≃ Fin 3 :=
      Equiv.ofBijective (fun i => ⟨(g ⟨i.val, by omega⟩).val - 3, by
        have : ¬ (g ⟨i.val, by omega⟩).val < 3 := (hflip ⟨i.val, by omega⟩).not.mpr (by simp [i.isLt])
        omega⟩)
        (Finite.injective_iff_bijective.mp fun i j h => by
          have hi : ¬ (g ⟨i.val, by omega⟩).val < 3 := (hflip ⟨i.val, by omega⟩).not.mpr (by simp [i.isLt])
          have hj : ¬ (g ⟨j.val, by omega⟩).val < 3 := (hflip ⟨j.val, by omega⟩).not.mpr (by simp [j.isLt])
          have hv := congrArg Fin.val h; dsimp at hv
          have := congrArg Fin.val (g.injective (Fin.ext (by omega : (g ⟨i.val, by omega⟩).val = (g ⟨j.val, by omega⟩).val)))
          exact Fin.ext (by dsimp at this; omega))
    have hsign_eq : Equiv.Perm.sign (resL ksq) = Equiv.Perm.sign (resR ksq) := by
      have hconj : resR ksq = eLR.permCongr (resL ksq) := by
        ext i
        have hgi : (⟨(eLR.symm i).val, by omega⟩ : Fin 6) = g.symm ⟨i.val + 3, by omega⟩ := by
          apply g.injective; rw [Equiv.apply_symm_apply]
          have hval : (g ⟨(eLR.symm i).val, by omega⟩).val - 3 = i.val :=
            congrArg Fin.val (eLR.apply_symm_apply i)
          have hni : ¬ (g ⟨(eLR.symm i).val, by omega⟩).val < 3 :=
            (hflip ⟨(eLR.symm i).val, by omega⟩).not.mpr (by simp [(eLR.symm i).isLt])
          exact Fin.ext (by dsimp; omega)
        have h1 : (g ^ 2) ⟨i.val + 3, by omega⟩ = g ((g ^ 2) ⟨(eLR.symm i).val, by omega⟩) := by
          rw [hgi, show (g ^ 2) (g.symm ⟨i.val + 3, by omega⟩) = (g ^ 2 * g⁻¹) ⟨i.val + 3, by omega⟩ from rfl,
            ← Perm.mul_apply, ← mul_assoc, show g * g ^ 2 * g⁻¹ = g ^ 2 by group]
        have hl : (resR ksq i).val = ((g ^ 2) ⟨i.val + 3, by omega⟩).val - 3 := rfl
        have hr : (eLR.permCongr (resL ksq) i).val =
            (g ((g ^ 2) ⟨(eLR.symm i).val, by omega⟩)).val - 3 := by
          rfl
        change (resR ksq i).val = (eLR.permCongr (resL ksq) i).val
        rw [hl, hr, h1]
      rw [hconj, Equiv.Perm.sign_permCongr]
    -- If `sign (resL ksq) = 1`, we can adjust `g` by an element of `N` on the left triple to get a 6-cycle!
    have hsign_neg : Equiv.Perm.sign (resL ksq) = -1 := by
      by_contra hne
      have hpos : Equiv.Perm.sign (resL ksq) = 1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign (resL ksq))).resolve_right hne
      have hposR : Equiv.Perm.sign (resR ksq) = 1 := hsign_eq.symm.trans hpos
      -- Since `|Alt_3| = 3`, at most 1 element makes `ρ * resL = 1` and at most 1 makes `ρ * (eLR⁻¹ resR eLR) = 1`!
      have hex_both : ∃ ρ' : Perm (Fin 3), Equiv.Perm.sign ρ' = 1 ∧
          ρ' * resL ksq ≠ 1 ∧ eLR.permCongr ρ' * resR ksq ≠ 1 := by
        have : ∀ (s₁ s₂ : Perm (Fin 3)), Equiv.Perm.sign s₁ = 1 → Equiv.Perm.sign s₂ = 1 →
            ∃ ρ' : Perm (Fin 3), Equiv.Perm.sign ρ' = 1 ∧ ρ' * s₁ ≠ 1 ∧ ρ' * s₂ ≠ 1 := by
          intro s₁ s₂ h1 h2; decide +revert
        obtain ⟨ρ', hρ'e, h1, h2⟩ := this (resL ksq) (eLR.symm.permCongr (resR ksq)) hpos
          (by rw [Equiv.Perm.sign_permCongr]; exact hposR)
        refine ⟨ρ', hρ'e, h1, fun he => h2 ?_⟩
        apply Equiv.Perm.ext; intro i; have := congrArg eLR.symm (congrFun (congrArg DFunLike.coe he) (eLR i))
        simpa [Equiv.permCongr_apply] using this
      obtain ⟨ρ', hρ'e, hL_ne, hR_ne⟩ := hex_both
      obtain ⟨n', hn'N, hn'L, hn'R⟩ := hN_all ρ' 1 hρ'e (map_one _)
      let f : Perm (Fin 6) := n'.1 * g
      have hf_mem : f ∈ G := G.mul_mem n'.2 hg
      have hf_flip : ∀ x : Fin 6, (f x).val < 3 ↔ ¬ x.val < 3 := fun x => by
        obtain ⟨k, _, hk⟩ := hn'N
        have hkK : ∀ y : Fin 6, (n'.1 y).val < 3 ↔ y.val < 3 := fun y => by
          have hv : k.1.1 y = n'.1 y := congrArg (fun u : G => u.1 y) hk
          rw [← hv]; exact k.2 y
        exact (hkK (g x)).trans (hflip x)
      have hf2_L : ∀ i : Fin 3, ((f ^ 2) ⟨i.val, by omega⟩).val = ((ρ' * resL ksq) i).val := fun i => by
        rw [pow_two, Perm.mul_apply]
        have hgi : ¬ (g ⟨i.val, by omega⟩).val < 3 := (hflip ⟨i.val, by omega⟩).not.mpr (by simp [i.isLt])
        have hn1 : n'.1 (g ⟨i.val, by omega⟩) = g ⟨i.val, by omega⟩ := by
          have := hn'R ⟨(g ⟨i.val, by omega⟩).val - 3, by omega⟩
          have hsub : (⟨(g ⟨i.val, by omega⟩).val - 3 + 3, by omega⟩ : Fin 6) = g ⟨i.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hsub] at this; exact Fin.ext (by simp at this; omega)
        change (n'.1 (g (n'.1 (g ⟨i.val, by omega⟩)))).val = _
        rw [hn1, show g (g ⟨i.val, by omega⟩) = (g ^ 2) ⟨i.val, by omega⟩ from rfl]
        exact hn'L (resL ksq i)
      have hf2_R : ∀ i : Fin 3, ((f ^ 2) ⟨i.val + 3, by omega⟩).val = ((eLR.permCongr ρ' * resR ksq) i).val + 3 := fun i => by
        rw [pow_two, Perm.mul_apply]
        have hgi : (g ⟨i.val + 3, by omega⟩).val < 3 := (hflip ⟨i.val + 3, by omega⟩).mpr (by dsimp; omega)
        have hn1 : (n'.1 (g ⟨i.val + 3, by omega⟩)).val = (ρ' ⟨(g ⟨i.val + 3, by omega⟩).val, hgi⟩).val :=
          hn'L ⟨(g ⟨i.val + 3, by omega⟩).val, hgi⟩
        have hg2i : ¬ (g (n'.1 (g ⟨i.val + 3, by omega⟩))).val < 3 :=
          (hflip _).not.mpr (by rw [hn1]; simp [(ρ' _).isLt])
        have hn2 : n'.1 (g (n'.1 (g ⟨i.val + 3, by omega⟩))) = g (n'.1 (g ⟨i.val + 3, by omega⟩)) := by
          have := hn'R ⟨(g (n'.1 (g ⟨i.val + 3, by omega⟩))).val - 3, by omega⟩
          have hsub : (⟨(g (n'.1 (g ⟨i.val + 3, by omega⟩))).val - 3 + 3, by omega⟩ : Fin 6) =
              g (n'.1 (g ⟨i.val + 3, by omega⟩)) := Fin.ext (by dsimp; omega)
          rw [hsub] at this; exact Fin.ext (by simp at this; omega)
        change (n'.1 (g (n'.1 (g ⟨i.val + 3, by omega⟩)))).val = _
        rw [hn2]
        have hge : g (g ⟨i.val + 3, by omega⟩) = (g ^ 2) ⟨i.val + 3, by omega⟩ := rfl
        have heq_e : eLR.symm (resR ksq i) = ⟨(g ⟨i.val + 3, by omega⟩).val, hgi⟩ := by
          apply eLR.injective; rw [eLR.apply_symm_apply]; apply Fin.ext
          change (resR ksq i).val = (g ⟨(g ⟨i.val + 3, by omega⟩).val, by omega⟩).val - 3
          have hl : (resR ksq i).val = (g (g ⟨i.val + 3, by omega⟩)).val - 3 := rfl
          rw [hl]
        have hres : (eLR.permCongr ρ' * resR ksq) i = eLR (ρ' (eLR.symm (resR ksq i))) := rfl
        rw [hres, heq_e]
        have hr : (eLR (ρ' ⟨(g ⟨i.val + 3, by omega⟩).val, hgi⟩)).val =
            (g ⟨(ρ' ⟨(g ⟨i.val + 3, by omega⟩).val, hgi⟩).val, by omega⟩).val - 3 := rfl
        rw [hr]
        have hpt : (⟨(ρ' ⟨(g ⟨i.val + 3, by omega⟩).val, hgi⟩).val, by omega⟩ : Fin 6) =
            n'.1 (g ⟨i.val + 3, by omega⟩) := Fin.ext hn1.symm
        rw [hpt]; omega
      -- Now `f ^ 2` is a product of two nontrivial 3-cycles, so `f` is a **6-cycle**!
      have hf2_no_fix : ∀ x : Fin 6, (f ^ 2) x ≠ x := fun x hx => by
        have h3fix : ∀ σ : Perm (Fin 3), Equiv.Perm.sign σ = 1 → σ ≠ 1 → ∀ i : Fin 3, σ i ≠ i := by
          intro σ hσ hne i; decide +revert
        by_cases hlt : x.val < 3
        · have hv := (hf2_L ⟨x.val, hlt⟩).symm.trans (congrArg Fin.val hx)
          exact h3fix (ρ' * resL ksq) (by rw [map_mul, hρ'e, hpos, one_mul]) hL_ne ⟨x.val, hlt⟩ (Fin.ext hv)
        · have hv := (hf2_R ⟨x.val - 3, by omega⟩).symm.trans (by
            have hx' : (⟨x.val - 3 + 3, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
            have hx_val : ((f ^ 2) ⟨x.val - 3 + 3, by omega⟩).val = x.val := by rw [hx', hx]
            exact hx_val)
          have hval : ((eLR.permCongr ρ' * resR ksq) ⟨x.val - 3, by omega⟩).val = x.val - 3 := by omega
          exact h3fix (eLR.permCongr ρ' * resR ksq)
            (by rw [map_mul, Equiv.Perm.sign_permCongr, hρ'e, hposR, one_mul]) hR_ne ⟨x.val - 3, by omega⟩ (Fin.ext hval)
      have hf6 : f ^ 6 = 1 := by
        have h3p : ∀ σ : Perm (Fin 3), Equiv.Perm.sign σ = 1 → σ ^ 3 = 1 := by intro σ hσ; decide +revert
        have hf6' : f ^ 6 = (f ^ 2) ^ 3 := (pow_mul f 2 3).symm
        rw [hf6']; apply Equiv.Perm.ext; intro x
        have hpow_L : ∀ m i, (((f ^ 2) ^ m) ⟨i.val, by omega⟩).val = (((ρ' * resL ksq) ^ m) i).val := by
          intro m; induction m with
          | zero => intro i; rfl
          | succ m ih => intro i
                         rw [pow_succ' (f ^ 2) m, Perm.mul_apply, pow_succ' (ρ' * resL ksq) m, Perm.mul_apply]
                         rw [show ((f ^ 2) ^ m) ⟨i.val, by omega⟩ = ⟨(((ρ' * resL ksq) ^ m) i).val, by omega⟩ from Fin.ext (ih i)]
                         exact hf2_L _
        have hpow_R : ∀ m i, (((f ^ 2) ^ m) ⟨i.val + 3, by omega⟩).val = (((eLR.permCongr ρ' * resR ksq) ^ m) i).val + 3 := by
          intro m; induction m with
          | zero => intro i; simp
          | succ m ih => intro i
                         rw [pow_succ' (f ^ 2) m, Perm.mul_apply, pow_succ' (eLR.permCongr ρ' * resR ksq) m, Perm.mul_apply]
                         rw [show ((f ^ 2) ^ m) ⟨i.val + 3, by omega⟩ = ⟨(((eLR.permCongr ρ' * resR ksq) ^ m) i).val + 3, by omega⟩ from Fin.ext (ih i)]
                         exact hf2_R _
        by_cases hlt : x.val < 3
        · have hx' : (⟨x.val, by omega⟩ : Fin 6) = x := Fin.ext rfl
          have h1 := hpow_L 3 ⟨x.val, hlt⟩
          rw [h3p _ (by rw [map_mul, hρ'e, hpos, one_mul])] at h1
          exact Fin.ext (by rw [← hx']; exact h1)
        · have hx' : (⟨x.val - 3 + 3, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
          have h1 := hpow_R 3 ⟨x.val - 3, by omega⟩
          rw [hx', h3p _ (by rw [map_mul, Equiv.Perm.sign_permCongr, hρ'e, hposR, one_mul])] at h1
          exact Fin.ext (by dsimp at h1; rw [Perm.one_apply]; omega)
      exact hno ⟨f, hf_mem, fun x y => by
        -- Orbit of `0` under `f` has size 6: `f^0=0, f^2, f^4` are distinct in `{0,1,2}`, and `f^1, f^3, f^5` in `{3,4,5}`!
        have h02 : (f ^ 2) 0 ≠ 0 := hf2_no_fix 0
        have h04 : (f ^ 4) 0 ≠ 0 := fun h => h02 (by
          have := congrArg (fun u => (f ^ 2) u) h
          rw [← Perm.mul_apply, ← pow_add, show (2 : ℕ) + 4 = 6 by rfl, hf6] at this; exact this.symm)
        have h24 : (f ^ 2) 0 ≠ (f ^ 4) 0 := fun h => h02 ((f ^ 2).injective (by
          rw [show (f ^ 2) ((f ^ 2) 0) = (f ^ 4) 0 by rw [← Perm.mul_apply, ← pow_add]]; exact h.symm))
        let s : Finset (Fin 6) := {0, f 0, (f ^ 2) 0, (f ^ 3) 0, (f ^ 4) 0, (f ^ 5) 0}
        have heven_lt : ∀ k : ℕ, ((f ^ (2 * k)) 0).val < 3 := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, Perm.mul_apply, pow_two, Perm.mul_apply,
              hf_flip, hf_flip, not_not]; exact ih
        have hodd_n : ∀ k : ℕ, ¬ ((f ^ (2 * k + 1)) 0).val < 3 := fun k => by
          rw [pow_succ', Perm.mul_apply, hf_flip, not_not]; exact heven_lt k
        have hcard6 : s.card = 6 := by
          have hd : ∀ a b : Fin 6, a.val < 3 → ¬ b.val < 3 → a ≠ b := fun a b ha hb he => hb (he ▸ ha)
          have h13 : f 0 ≠ (f ^ 3) 0 := fun h => h02 (f.injective (by
            rw [show f ((f ^ 2) 0) = (f ^ 3) 0 by rw [← Perm.mul_apply, ← pow_succ']]; exact h.symm))
          have h15 : f 0 ≠ (f ^ 5) 0 := fun h => h04 (f.injective (by
            rw [show f ((f ^ 4) 0) = (f ^ 5) 0 by rw [← Perm.mul_apply, ← pow_succ']]; exact h.symm))
          have h35 : (f ^ 3) 0 ≠ (f ^ 5) 0 := fun h => h24 (f.injective (by
            rw [show f ((f ^ 2) 0) = (f ^ 3) 0 by rw [← Perm.mul_apply, ← pow_succ'],
              show f ((f ^ 4) 0) = (f ^ 5) 0 by rw [← Perm.mul_apply, ← pow_succ']]; exact h))
          have h0 := heven_lt 0; have h2 := heven_lt 1; have h4 := heven_lt 2
          have h1 := hodd_n 0; have h3 := hodd_n 1; have h5 := hodd_n 2
          have h01 := hd _ _ h0 h1; have h03 := hd _ _ h0 h3; have h05 := hd _ _ h0 h5
          have h21 := hd _ _ h2 h1; have h23 := hd _ _ h2 h3; have h25 := hd _ _ h2 h5
          have h41 := hd _ _ h4 h1; have h43 := hd _ _ h4 h3; have h45 := hd _ _ h4 h5
          simp only [show 2 * 0 = 0 by rfl, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl,
            show 0 + 1 = 1 by rfl, show 2 + 1 = 3 by rfl, show 4 + 1 = 5 by rfl,
            pow_zero, pow_one, Perm.one_apply] at h01 h03 h05 h21 h23 h25 h41 h43 h45
          change ({0, f 0, (f ^ 2) 0, (f ^ 3) 0, (f ^ 4) 0, (f ^ 5) 0} : Finset (Fin 6)).card = 6
          rw [Finset.card_insert_of_notMem (by simp [h01, h02.symm, h03, h04.symm, h05]),
            Finset.card_insert_of_notMem (by simp [h21.symm, h13, h41.symm, h15]),
            Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
            Finset.card_insert_of_notMem (by simp [h43.symm, h35]),
            Finset.card_insert_of_notMem (by simp [h45]),
            Finset.card_singleton]
        have horb : ∀ z : Fin 6, ∃ n : ℕ, (f ^ n) 0 = z := fun z => by
          have hm : z ∈ s := (Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; exact hcard6)) ▸ Finset.mem_univ z
          simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
        obtain ⟨n, rfl⟩ := horb x
        obtain ⟨m, rfl⟩ := horb y
        refine ⟨m + 6 * n - n, ?_⟩
        rw [← Perm.mul_apply, ← pow_add, show m + 6 * n - n + n = m + 6 * n by omega,
          pow_add, pow_mul, hf6, one_pow, mul_one]⟩
    -- Since `sign(resL ksq) = sign(resR ksq) = -1`, `g^2` is a product of two transpositions, so `g` is a 4-cycle × 2-cycle (EVEN)!
    have hsignR_neg : Equiv.Perm.sign (resR ksq) = -1 := hsign_eq.symm.trans hsign_neg
    have hsq_inv : (g ^ 2) ^ 2 = 1 := by
      have h2_sq : ∀ σ : Perm (Fin 3), Equiv.Perm.sign σ = -1 → σ ^ 2 = 1 := by intro σ hσ; decide +revert
      ext x
      have hL2 : ∀ i : Fin 3, (((g ^ 2) ^ 2) ⟨i.val, by omega⟩).val = (((resL ksq) ^ 2) i).val := fun i => by
        rw [pow_two, Perm.mul_apply, pow_two, Perm.mul_apply]; rfl
      have hR2 : ∀ i : Fin 3, (((g ^ 2) ^ 2) ⟨i.val + 3, by omega⟩).val = (((resR ksq) ^ 2) i).val + 3 := fun i => by
        rw [pow_two, Perm.mul_apply, pow_two, Perm.mul_apply]
        have h1 : ¬ ((g ^ 2) ⟨i.val + 3, by omega⟩).val < 3 := fun hlt => by
          have := (hsqK ⟨i.val + 3, by omega⟩).mp hlt; dsimp at this; omega
        have h2 : ¬ ((g ^ 2) ((g ^ 2) ⟨i.val + 3, by omega⟩)).val < 3 :=
          fun hlt => absurd ((hsqK _).mp hlt) h1
        have hsub : (⟨((g ^ 2) ⟨i.val + 3, by omega⟩).val - 3 + 3, by omega⟩ : Fin 6) =
            (g ^ 2) ⟨i.val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
        have hval : ((resR ksq ^ 2) i).val =
            ((g ^ 2) ⟨((g ^ 2) ⟨i.val + 3, by omega⟩).val - 3 + 3, by omega⟩).val - 3 := rfl
        rw [hval, hsub]
        have hval' : ((resR ksq ^ 2) i).val = ((g ^ 2) ((g ^ 2) ⟨i.val + 3, by omega⟩)).val - 3 := by
          rw [hval, hsub]
        have hstep : (((g ^ 2) ^ 2) ⟨i.val + 3, by omega⟩).val = ((g ^ 2) ((g ^ 2) ⟨i.val + 3, by omega⟩)).val := by
          rw [pow_two (g ^ 2), Perm.mul_apply]
        have h3le : 3 ≤ ((g ^ 2) ((g ^ 2) ⟨i.val + 3, by omega⟩)).val := by omega
        exact (Nat.sub_add_cancel h3le).symm
      by_cases hlt : x.val < 3
      · rw [hL2 ⟨x.val, hlt⟩, h2_sq _ hsign_neg]; rfl
      · have hx' : (⟨x.val - 3 + 3, by omega⟩ : Fin 6) = x := Fin.ext (by dsimp; omega)
        have := hR2 ⟨x.val - 3, by omega⟩
        rw [hx', h2_sq _ hsignR_neg] at this
        have h1 : (((g ^ 2) ^ 2) x).val = x.val := by rw [this]; dsimp; omega
        exact h1
    have hsq_ne1 : g ^ 2 ≠ 1 := fun h1 => by
      have : resL ksq = 1 := by
        ext i; change ((g ^ 2) ⟨i.val, by omega⟩).val = i.val
        rw [h1]; rfl
      rw [this, map_one] at hsign_neg; exact absurd hsign_neg (by decide)
    -- Any permutation `g` swapping `{0,1,2}` and `{3,4,5}` whose square is a product of two transpositions is EVEN!
    have hg_even : Equiv.Perm.sign g = 1 := by
      have hord_g : orderOf g = 4 := by
        have h4 : g ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_inv]
        have hd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
        have hne1 : orderOf g ≠ 1 := fun h1 => by rw [orderOf_eq_one_iff.mp h1] at hsq_ne1; simp at hsq_ne1
        have hne2 : orderOf g ≠ 2 := fun h2 => hsq_ne1 (by rw [← h2, pow_orderOf_eq_one])
        have hle4 : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hd
        have hne3 : orderOf g ≠ 3 := fun h3 => by rw [h3] at hd; exact absurd hd (by decide)
        have hpos : 0 < orderOf g := orderOf_pos g
        omega
      have : ∀ (τ : Perm (Fin 6)), orderOf τ = 4 →
          (∀ x : Fin 6, (τ x).val < 3 ↔ ¬ x.val < 3) → Equiv.Perm.sign τ = 1 := by
        -- Any element of order 4 in `S_6` swapping two triples has cycle type `(4, 2)` (product of two odd cycles ⇒ even!).
        intro τ h4 hfl
        have h4_eq : τ ^ 4 = 1 := by rw [← h4, pow_orderOf_eq_one]
        have h4_app : ∀ x : Fin 6, (τ ^ 4) x = x := fun x => by rw [h4_eq]; rfl
        have h2_ne : τ ^ 2 ≠ 1 := fun h => by
          have := orderOf_dvd_of_pow_eq_one h; rw [h4] at this; omega
        have hex : ∃ u : Fin 6, (τ ^ 2) u ≠ u := by
          by_contra hall; push Not at hall; exact h2_ne (Equiv.ext hall)
        obtain ⟨u, hu⟩ := hex
        have h01 : τ u ≠ u := fun h => hu (by rw [pow_two, Perm.mul_apply, h, h])
        have h03 : (τ ^ 3) u ≠ u := fun h => h01 (by
          have := congrArg τ h
          rw [show τ ((τ ^ 3) u) = (τ ^ 4) u by simp [pow_succ'], h4_app] at this
          exact this.symm)
        have h12 : (τ ^ 2) u ≠ τ u := fun h => h01 (τ.injective (by simpa [pow_two] using h))
        have h13 : (τ ^ 3) u ≠ τ u := fun h => hu (τ.injective (by
          rw [show τ ((τ ^ 2) u) = (τ ^ 3) u by simp [pow_succ']]; exact h))
        have h23 : (τ ^ 3) u ≠ (τ ^ 2) u := fun h => h01 ((τ ^ 2).injective (by
          rw [show (τ ^ 2) (τ u) = (τ ^ 3) u by simp [pow_succ]]; exact h))
        let orb4 : Finset (Fin 6) := {u, τ u, (τ ^ 2) u, (τ ^ 3) u}
        have hcard4 : orb4.card = 4 := by
          simp [orb4, h01.symm, hu.symm, h03.symm, h12.symm, h13.symm, h23.symm]
        have hrem_card : (Finset.univ \ orb4).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, hcard4]; simp
        obtain ⟨v, w, hvw, hvw_eq⟩ := Finset.card_eq_two.mp hrem_card
        have hv_not : v ∉ orb4 := fun hm => by
          have := Finset.mem_sdiff.mp (hvw_eq ▸ by simp : v ∈ Finset.univ \ orb4); exact this.2 hm
        have hw_not : w ∉ orb4 := fun hm => by
          have := Finset.mem_sdiff.mp (hvw_eq ▸ by simp : w ∈ Finset.univ \ orb4); exact this.2 hm
        have hτ_pres_rem : ∀ z : Fin 6, z ∉ orb4 → τ z ∈ Finset.univ \ orb4 := fun z hz => by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
          simp only [orb4, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact hz (by
              have := congrArg (fun a => (τ ^ 3) a) h
              rw [show (τ ^ 3) (τ z) = (τ ^ 4) z by rw [← Perm.mul_apply, ← pow_succ], h4_app] at this
              rw [this]; simp [orb4])
          · exact hz (by rw [τ.injective h]; simp [orb4])
          · exact hz (by rw [τ.injective (show τ z = τ (τ u) by simpa [pow_two] using h)]; simp [orb4])
          · exact hz (by rw [τ.injective (show τ z = τ ((τ ^ 2) u) by simpa [pow_succ'] using h)]; simp [orb4])
        have hτv : τ v = w := by
          have hmem := hτ_pres_rem v hv_not
          rw [hvw_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left (fun h => by
            have := hfl v; rw [h] at this; exact iff_not_self this)
        have hτw : τ w = v := by
          have hmem := hτ_pres_rem w hw_not
          rw [hvw_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_right (fun h => by
            have := hfl w; rw [h] at this; exact iff_not_self this)
        -- Express `τ = swap u (τ u) * swap (τ u) ((τ^2) u) * swap ((τ^2) u) ((τ^3) u) * swap v w` (4 transpositions ⇒ sign = 1)!
        have hdecomp : τ = Equiv.swap u (τ u) * Equiv.swap (τ u) ((τ ^ 2) u) *
            Equiv.swap ((τ ^ 2) u) ((τ ^ 3) u) * Equiv.swap v w := by
          ext x
          have hmem : x ∈ orb4 ∪ {v, w} := by
            have : orb4 ∪ {v, w} = Finset.univ := by rw [← hvw_eq, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
            rw [this]; exact Finset.mem_univ x
          simp only [Finset.mem_union, orb4, Finset.mem_insert, Finset.mem_singleton] at hmem
          have hdv : ∀ a ∈ orb4, a ≠ v := fun a ha he => hv_not (he ▸ ha)
          have hdw : ∀ a ∈ orb4, a ≠ w := fun a ha he => hw_not (he ▸ ha)
          have hu_v : u ≠ v := hdv u (by simp [orb4])
          have hu_w : u ≠ w := hdw u (by simp [orb4])
          have h1_v : τ u ≠ v := hdv (τ u) (by simp [orb4])
          have h1_w : τ u ≠ w := hdw (τ u) (by simp [orb4])
          have h2_v : (τ ^ 2) u ≠ v := hdv ((τ ^ 2) u) (by simp [orb4])
          have h2_w : (τ ^ 2) u ≠ w := hdw ((τ ^ 2) u) (by simp [orb4])
          have h3_v : (τ ^ 3) u ≠ v := hdv ((τ ^ 3) u) (by simp [orb4])
          have h3_w : (τ ^ 3) u ≠ w := hdw ((τ ^ 3) u) (by simp [orb4])
          rcases hmem with (rfl | rfl | rfl | rfl) | rfl | rfl
          · simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu_v hu_w,
              Equiv.swap_apply_of_ne_of_ne hu.symm h03.symm,
              Equiv.swap_apply_of_ne_of_ne h01.symm hu.symm,
              Equiv.swap_apply_left]
          · simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1_v h1_w,
              Equiv.swap_apply_of_ne_of_ne h12.symm h13.symm,
              Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hu h12]
            simp [pow_two]
          · simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2_v h2_w,
              Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne h13 h23,
              Equiv.swap_apply_of_ne_of_ne h03 h13]
            rw [show (τ ^ 3) u = τ ((τ ^ 2) u) by simp [pow_succ']]
          · have h4u : τ ((τ ^ 3) u) = u := by
              rw [show τ ((τ ^ 3) u) = (τ ^ 4) u by simp [pow_succ'], h4_app]
            rw [h4u]
            simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3_v h3_w,
              Equiv.swap_apply_right,
              Equiv.swap_apply_right,
              Equiv.swap_apply_right]
          · rw [hτv]
            simp only [Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne h2_w.symm h3_w.symm,
              Equiv.swap_apply_of_ne_of_ne h1_w.symm h2_w.symm,
              Equiv.swap_apply_of_ne_of_ne hu_w.symm h1_w.symm]
          · rw [hτw]
            simp only [Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne h2_v.symm h3_v.symm,
              Equiv.swap_apply_of_ne_of_ne h1_v.symm h2_v.symm,
              Equiv.swap_apply_of_ne_of_ne hu_v.symm h1_v.symm]
        rw [hdecomp, map_mul, map_mul, map_mul,
          Equiv.Perm.sign_swap h01.symm, Equiv.Perm.sign_swap h12.symm,
          Equiv.Perm.sign_swap h23.symm, Equiv.Perm.sign_swap hvw]
        decide
      exact this g hord_g hflip
    exact ⟨hg_even, g ^ 2, rfl, hsq_inv, hsq_ne1⟩
  -- Pick one exchange `g₀ ∈ G \ K`; then `G ≤ evenStabTwoTriples` and `9 ∣ |G|`, `4 ∣ |G|`!
  obtain ⟨g₀, hg₀_mem, hg₀_0⟩ := htrans 0 3
  have hg₀_flip : ∀ x : Fin 6, (g₀ x).val < 3 ↔ ¬ x.val < 3 := by
    rcases hpres g₀ hg₀_mem with hsame | hflip
    · exfalso; have := (hsame 0).mpr (by decide); rw [hg₀_0] at this; exact absurd this (by decide)
    · exact hflip
  have hle : G ≤ evenStabTwoTriples := by
    intro g hg
    refine ⟨?_, hpres g hg⟩
    rcases hpres g hg with hsame | hflip
    · have h1 := (hexch_even g₀ hg₀_mem hg₀_flip).1
      have h2_flip : ∀ x : Fin 6, ((g₀ * g) x).val < 3 ↔ ¬ x.val < 3 := fun x =>
        (hg₀_flip (g x)).trans (not_congr (hsame x))
      have h2 := (hexch_even (g₀ * g) (G.mul_mem hg₀_mem hg) h2_flip).1
      rw [map_mul, h1, one_mul] at h2; exact h2
    · exact (hexch_even g hg hflip).1
  -- Show `36 ∣ |G|`: `9 ∣ |G|` (from `N ≤ G`), `4 ∣ |G|` (from `orderOf g₀ = 4`), `gcd(9, 4) = 1`!
  have h9_dvd : 9 ∣ Fintype.card G := by
    rw [← hN_card9]; simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card N
  have h4_dvd : 4 ∣ Fintype.card G := by
    obtain ⟨_, g2, hg2_eq, hg2_sq, hg2_ne1⟩ := hexch_even g₀ hg₀_mem hg₀_flip
    have hord : orderOf (⟨g₀, hg₀_mem⟩ : G) = 4 := by
      have h4 : (⟨g₀, hg₀_mem⟩ : G) ^ 4 = 1 := Subtype.ext (by
        change g₀ ^ 4 = 1; rw [show 4 = 2 * 2 by rfl, pow_mul, ← hg2_eq, hg2_sq])
      have hd := orderOf_dvd_of_pow_eq_one h4
      have hne1 : orderOf (⟨g₀, hg₀_mem⟩ : G) ≠ 1 := fun h1 => by
        have : g₀ = 1 := congrArg Subtype.val (orderOf_eq_one_iff.mp h1)
        rw [this] at hg2_eq; exact hg2_ne1 (by simpa using hg2_eq)
      have hne2 : orderOf (⟨g₀, hg₀_mem⟩ : G) ≠ 2 := fun h2 => by
        have := congrArg Subtype.val (pow_orderOf_eq_one (⟨g₀, hg₀_mem⟩ : G))
        rw [h2] at this; exact hg2_ne1 (hg2_eq.trans this)
      have hpos : 0 < orderOf (⟨g₀, hg₀_mem⟩ : G) := orderOf_pos _
      have hne3 : orderOf (⟨g₀, hg₀_mem⟩ : G) ≠ 3 := fun h3 => by rw [h3] at hd; exact absurd hd (by decide)
      have := Nat.le_of_dvd (by decide) hd; omega
    rw [← hord]; exact orderOf_dvd_card
  have h36_dvd : 36 ∣ Fintype.card G :=
    (by decide : Nat.Coprime 9 4).mul_dvd_of_dvd_of_dvd h9_dvd h4_dvd
  have hcard_eq : Fintype.card G = Fintype.card evenStabTwoTriples :=
    le_antisymm (Nat.le_of_dvd Fintype.card_pos (by simpa only [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hle))
      (by rw [← Nat.card_eq_fintype_card (α := evenStabTwoTriples), card_evenStabTwoTriples]
          exact Nat.le_of_dvd Fintype.card_pos h36_dvd)
  exact Subgroup.eq_of_le_of_card_ge hle (by simpa only [Nat.card_eq_fintype_card] using hcard_eq.symm.le)

/-! ### Part 5: Primitive case and full degree-six classification (§11.2) -/

private def scaleFin6 (c : Fin 5) (j : Fin 6) : Fin 6 :=
  if j.val < 5 then ⟨(c.val * j.val) % 5, by omega⟩ else 5

private theorem scaleFin6_inv_check (c d : Fin 5) (hcd : (d.val * c.val) % 5 = 1) (x : Fin 6) :
    scaleFin6 c (scaleFin6 d x) = x := by
  have : ∀ (c d : Fin 5), (d.val * c.val) % 5 = 1 → ∀ x : Fin 6,
      scaleFin6 c (scaleFin6 d x) = x := by decide
  exact this c d hcd x

private theorem order3_two_cases (T : Perm (Fin 6))
    (hT_5 : T 5 = 0) (hT_0 : T 0 = 1) (hT_1 : T 1 = 5) (hT_pow3 : T ^ 3 = 1)
    (hne_c3 : T ≠ c3 5 0 1) :
    T = c3 5 0 1 * c3 2 3 4 ∨ T = pglT := by
  have hT_on_rem : ∀ i : Fin 6, i ∈ ({2, 3, 4} : Finset (Fin 6)) → T i ∈ ({2, 3, 4} : Finset (Fin 6)) := by
    intro i hi
    have hne5 : T i ≠ 5 := fun h => by
      have : i = 1 := T.injective (h.trans hT_1.symm); rw [this] at hi; exact absurd hi (by decide)
    have hne0 : T i ≠ 0 := fun h => by
      have : i = 5 := T.injective (h.trans hT_5.symm); rw [this] at hi; exact absurd hi (by decide)
    have hne1 : T i ≠ 1 := fun h => by
      have : i = 0 := T.injective (h.trans hT_0.symm); rw [this] at hi; exact absurd hi (by decide)
    have hlt : (T i).val < 6 := (T i).isLt
    have hne5v : (T i).val ≠ 5 := fun h => hne5 (Fin.ext h)
    have hne0v : (T i).val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hne1v : (T i).val ≠ 1 := fun h => hne1 (Fin.ext h)
    have hcases : (T i).val = 2 ∨ (T i).val = 3 ∨ (T i).val = 4 := by omega
    rcases hcases with h | h | h
    · rw [show T i = 2 from Fin.ext h]; decide
    · rw [show T i = 3 from Fin.ext h]; decide
    · rw [show T i = 4 from Fin.ext h]; decide
  have hpow3 : ∀ x, T (T (T x)) = x := fun x => by
    have := congrFun (congrArg DFunLike.coe hT_pow3) x
    rw [pow_succ', Perm.mul_apply, pow_two, Perm.mul_apply] at this
    exact this
  have hT2_ne : T 2 ≠ 2 := fun h2 => by
    have h3 := hT_on_rem 3 (by decide); have h4 := hT_on_rem 4 (by decide)
    have h32 : T 3 ≠ 2 := fun h => absurd (T.injective (h.trans h2.symm)) (by decide)
    have h42 : T 4 ≠ 2 := fun h => absurd (T.injective (h.trans h2.symm)) (by decide)
    have h34 : T 3 ≠ T 4 := fun h => absurd (T.injective h) (by decide)
    have h3c : T 3 = 3 ∨ T 3 = 4 := by simp at h3; tauto
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4
    rcases h3c with h33 | h34'
    · have h44 : T 4 = 4 := by
        rcases h4 with h | h | h
        · exact absurd h h42
        · exact absurd (h33.trans h.symm) h34
        · exact h
      apply hne_c3; ext x; fin_cases x <;> simp [hT_0, hT_1, h2, h33, h44, hT_5] <;> decide
    · have h43 : T 4 = 3 := by
        rcases h4 with h | h | h
        · exact absurd h h42
        · exact h
        · exact absurd (h34'.trans h.symm) h34
      have := hpow3 3; simp [h34', h43] at this
  have hT2_cases : T 2 = 3 ∨ T 2 = 4 := by
    have h2 := hT_on_rem 2 (by decide); simp at h2; tauto
  rcases hT2_cases with h23 | h24
  · left
    have h34 : T 3 = 4 := by
      have h3 := hT_on_rem 3 (by decide)
      have h33 : T 3 ≠ 3 := fun h => absurd (T.injective (h.trans h23.symm)) (by decide)
      have h32 : T 3 ≠ 2 := fun h => by have := hpow3 2; simp [h23, h] at this
      simp at h3; tauto
    have h42 : T 4 = 2 := by have := hpow3 2; simp [h23, h34] at this; exact this
    ext x; fin_cases x <;> simp [hT_0, hT_1, h23, h34, h42, hT_5] <;> decide
  · right
    have h43 : T 4 = 3 := by
      have h4 := hT_on_rem 4 (by decide)
      have h44 : T 4 ≠ 4 := fun h => absurd (T.injective (h.trans h24.symm)) (by decide)
      have h42 : T 4 ≠ 2 := fun h => by have := hpow3 2; simp [h24, h] at this
      simp at h4; tauto
    have h32 : T 3 = 2 := by have := hpow3 2; simp [h24, h43] at this; exact this
    ext x; fin_cases x <;> simp [pglT, hT_0, hT_1, h24, h32, h43, hT_5] <;> decide

private theorem map_permCongr_no_cyc (e : Fin 6 ≃ Fin 6) {H : Subgroup (Perm (Fin 6))}
    (hno : ¬ HasFullCycle H) :
    ¬ HasFullCycle (H.map (Equiv.permCongrHom e).toMonoidHom) := fun ⟨_, ⟨g, hg, rfl⟩, hcyc⟩ =>
  hno ⟨g, hg, fun x y => by
    obtain ⟨n, hn⟩ := hcyc (e x) (e y)
    refine ⟨n, ?_⟩
    have hpow : ∀ k u, ((Equiv.permCongrHom e g) ^ k) u = e ((g ^ k) (e.symm u)) := fun k => by
      induction k with
      | zero => intro u; simp
      | succ k ih => intro u; rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
                     change e (g (e.symm (e ((g ^ k) (e.symm u))))) = _; rw [e.symm_apply_apply]
    change ((Equiv.permCongrHom e g) ^ n) (e x) = e y at hn
    rw [hpow] at hn
    have := congrArg e.symm hn
    rw [e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply] at this
    exact this⟩

private theorem map_permCongr_cond4 (e : Fin 6 ≃ Fin 6) {H : Subgroup (Perm (Fin 6))}
    (hcond : SatisfiesCond4 H) :
    SatisfiesCond4 (H.map (Equiv.permCongrHom e).toMonoidHom) := by
  obtain ⟨m, hm, F, s, hFs, hshift⟩ := hcond
  refine ⟨m, hm, fun i => e (F i), fun x => s (e.symm x),
    fun x => by dsimp only; rw [hFs, e.apply_symm_apply], fun t => ?_⟩
  obtain ⟨g, hg, hgt⟩ := hshift t
  exact ⟨Equiv.permCongrHom e g, ⟨g, hg, rfl⟩, fun x => by
    change e (g (e.symm x)) = e (F (t + s (e.symm x))); rw [hgt]⟩

private def pglM2 : Perm (Fin 6) :=
  ⟨scaleFin6 2, scaleFin6 3, by decide, by decide⟩

private def pglM3 : Perm (Fin 6) :=
  ⟨scaleFin6 3, scaleFin6 2, by decide, by decide⟩

private theorem pglM2_mul_pglT_cyc : ∀ x y : Fin 6, ∃ n : ℕ, ((pglM2 * pglT) ^ n) x = y := fun x y => by
  have h : ∀ a b : Fin 6, ∃ n : Fin 6, ((pglM2 * pglT) ^ n.val) a = b := by decide
  obtain ⟨n, hn⟩ := h x y; exact ⟨n.val, hn⟩

private theorem pglM3_pow3_mul_pglT_cyc : ∀ x y : Fin 6, ∃ n : ℕ, ((pglM3 ^ 3 * pglT) ^ n) x = y := fun x y => by
  have h : ∀ a b : Fin 6, ∃ n : Fin 6, ((pglM3 ^ 3 * pglT) ^ n.val) a = b := by decide
  obtain ⟨n, hn⟩ := h x y; exact ⟨n.val, hn⟩

private theorem no_pgl_with_order3
    (G2 : Subgroup (Perm (Fin 6))) (T : Perm (Fin 6))
    (hV_G2 : pglV ∈ G2) (hT_mem : T ∈ G2)
    (hT_5 : T 5 = 0) (hT_0 : T 0 = 1) (hT_1 : T 1 = 5) (hT_pow3 : T ^ 3 = 1)
    (hG2_no_c3 : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → c3 x y z ∉ G2)
    (hG2_no_cyc : ¬ HasFullCycle G2)
    (hG2_cond : SatisfiesCond4 G2)
    (hG2_norm : ∀ g ∈ G2, g 5 = 5 → ∃ c : Fin 5, c.val ≠ 0 ∧ g * pglV * g⁻¹ = pglV ^ c.val) :
    False := by
  have hT_cases : T = c3 5 0 1 * c3 2 3 4 ∨ T = pglT :=
    order3_two_cases T hT_5 hT_0 hT_1 hT_pow3 fun hTeq =>
      hG2_no_c3 5 0 1 (by decide) (by decide) (by decide) (hTeq ▸ hT_mem)
  have hT_eq : T = pglT := hT_cases.resolve_left fun hbad => by
    have hm : pglV * T ^ 2 ∈ G2 := G2.mul_mem hV_G2 (G2.pow_mem hT_mem 2)
    have heq : pglV * T ^ 2 = c3 5 2 0 := by rw [hbad]; decide
    exact hG2_no_c3 5 2 0 (by decide) (by decide) (by decide) (heq ▸ hm)
  have hT_G2 : pglT ∈ G2 := hT_eq ▸ hT_mem
  have hstab2_le : ∀ g ∈ G2, g 5 = 5 → g ∈ pgl2_5 := by
    intro g hg hg5
    obtain ⟨c, hc_ne, hc_eq⟩ := hG2_norm g hg hg5
    have hlt5 : (g 0).val < 5 := by
      have : g 0 ≠ 5 := fun h => absurd (g.injective (h.trans hg5.symm)) (by decide)
      omega
    let b : ℕ := (5 - (g 0).val) % 5
    let h : Perm (Fin 6) := pglV ^ b * g
    have hh_mem : h ∈ G2 := G2.mul_mem (G2.pow_mem hV_G2 b) hg
    have hh_5 : h 5 = 5 := by
      change (pglV ^ b) (g 5) = 5; rw [hg5]
      have : ∀ k : ℕ, (pglV ^ k) 5 = 5 := fun k => by
        induction k with | zero => rfl | succ n ih => rw [pow_succ', Perm.mul_apply, ih]; decide
      exact this b
    have hh_0 : h 0 = 0 := by
      change (pglV ^ b) (g 0) = 0
      have : ∀ x : Fin 6, x.val < 5 → (pglV ^ ((5 - x.val) % 5)) x = 0 := by decide
      exact this (g 0) hlt5
    have hh_conj : h * pglV * h⁻¹ = pglV ^ c.val := by
      have hcomm : pglV ^ b * pglV * (pglV ^ b)⁻¹ = pglV := by
        rw [← pow_succ, show b + 1 = 1 + b by omega, pow_add, mul_assoc, mul_inv_cancel, mul_one, pow_one]
      calc h * pglV * h⁻¹ = pglV ^ b * (g * pglV * g⁻¹) * (pglV ^ b)⁻¹ := by dsimp [h]; group
        _ = pglV ^ b * pglV ^ c.val * (pglV ^ b)⁻¹ := by rw [hc_eq]
        _ = pglV ^ c.val := by
          rw [← pow_add, show b + c.val = c.val + b by omega, pow_add, mul_assoc, mul_inv_cancel, mul_one]
    have hh_eq : ∀ i : Fin 6, h i = scaleFin6 c i := by
      have hpow_h : ∀ k : ℕ, h ((pglV ^ k) 0) = ((pglV ^ c.val) ^ k) 0 := fun k => by
        induction k with
        | zero => exact hh_0
        | succ n ih =>
          rw [pow_succ' pglV n, Perm.mul_apply, pow_succ' (pglV ^ c.val) n]
          change h (pglV ((pglV ^ n) 0)) = (pglV ^ c.val) (((pglV ^ c.val) ^ n) 0)
          rw [← ih]
          have := congrFun (congrArg DFunLike.coe hh_conj) (h ((pglV ^ n) 0))
          simpa [Perm.mul_apply, Equiv.Perm.inv_def] using this
      intro i
      have htab : ∀ c' : Fin 5, c'.val ≠ 0 → ∀ x : Fin 6, x.val < 5 →
          (pglV ^ x.val) 0 = x ∧ ((pglV ^ c'.val) ^ x.val) 0 = scaleFin6 c' x := by decide
      by_cases hi : i.val < 5
      · have hpair := htab c hc_ne i hi
        have heq1 := hpow_h i.val
        rw [hpair.1, hpair.2] at heq1
        exact heq1
      · have hi5 : i = 5 := Fin.ext (by omega)
        rw [hi5, hh_5]; simp [scaleFin6]
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
      fin_cases c <;> simp_all
    rcases hc_cases with rfl | rfl | rfl | rfl
    · have hh1 : h = 1 := by
        apply Equiv.Perm.ext; intro i; rw [hh_eq i]
        have : ∀ x : Fin 6, scaleFin6 1 x = x := by decide
        exact this i
      have hg_eq : g = (pglV ^ b)⁻¹ := by
        calc g = (pglV ^ b)⁻¹ * h := by dsimp [h]; group
          _ = (pglV ^ b)⁻¹ := by rw [hh1, mul_one]
      rw [hg_eq]; exact pgl2_5.inv_mem (pgl2_5.pow_mem (Subgroup.subset_closure (by simp)) b)
    · exfalso
      have hh_m2 : h = pglM2 := Equiv.Perm.ext hh_eq
      have hm2_mem : pglM2 ∈ G2 := hh_m2 ▸ hh_mem
      exact hG2_no_cyc ⟨pglM2 * pglT, G2.mul_mem hm2_mem hT_G2, pglM2_mul_pglT_cyc⟩
    · exfalso
      have hh_m3 : h = pglM3 := Equiv.Perm.ext hh_eq
      have hm3_mem : pglM3 ∈ G2 := hh_m3 ▸ hh_mem
      exact hG2_no_cyc ⟨pglM3 ^ 3 * pglT, G2.mul_mem (G2.pow_mem hm3_mem 3) hT_G2, pglM3_pow3_mul_pglT_cyc⟩
    · have hh_J : h = pglJ := by
        apply Equiv.Perm.ext; intro i; rw [hh_eq i]
        have : ∀ x : Fin 6, scaleFin6 4 x = pglJ x := by decide
        exact this i
      have hg_eq : g = (pglV ^ b)⁻¹ * pglJ := by
        calc g = (pglV ^ b)⁻¹ * h := by dsimp [h]; group
          _ = (pglV ^ b)⁻¹ * pglJ := by rw [hh_J]
      rw [hg_eq]
      exact pgl2_5.mul_mem (pgl2_5.inv_mem (pgl2_5.pow_mem (Subgroup.subset_closure (by simp)) b))
        (Subgroup.subset_closure (by simp))
  have hG2_le : G2 ≤ pgl2_5 := by
    intro g hg
    have hex_h : ∃ h ∈ pgl2_5, h ∈ G2 ∧ h 5 = g 5 := by
      have hV1 : pglV ∈ pgl2_5 := Subgroup.subset_closure (by simp)
      have hT1 : pglT ∈ pgl2_5 := Subgroup.subset_closure (by simp)
      generalize hg5 : g 5 = v; fin_cases v
      · exact ⟨pglT, hT1, hT_G2, by decide⟩
      · exact ⟨pglV * pglT, pgl2_5.mul_mem hV1 hT1, G2.mul_mem hV_G2 hT_G2, by decide⟩
      · exact ⟨pglV ^ 2 * pglT, pgl2_5.mul_mem (pgl2_5.pow_mem hV1 2) hT1, G2.mul_mem (G2.pow_mem hV_G2 2) hT_G2, by decide⟩
      · exact ⟨pglV ^ 3 * pglT, pgl2_5.mul_mem (pgl2_5.pow_mem hV1 3) hT1, G2.mul_mem (G2.pow_mem hV_G2 3) hT_G2, by decide⟩
      · exact ⟨pglV ^ 4 * pglT, pgl2_5.mul_mem (pgl2_5.pow_mem hV1 4) hT1, G2.mul_mem (G2.pow_mem hV_G2 4) hT_G2, by decide⟩
      · exact ⟨1, pgl2_5.one_mem, G2.one_mem, rfl⟩
    obtain ⟨h, hh_pgl, hh_G2, hh5⟩ := hex_h
    have hfix : (h⁻¹ * g) 5 = 5 := by
      change h⁻¹ (g 5) = 5; rw [← hh5, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hmem := hstab2_le (h⁻¹ * g) (G2.mul_mem (G2.inv_mem hh_G2) hg) hfix
    have : h * (h⁻¹ * g) = g := by group
    rw [← this]; exact pgl2_5.mul_mem hh_pgl hmem
  exact not_pgl2_5_cond4 hG2_le hG2_cond

private theorem map_permCongr_no_c3 (e : Fin 6 ≃ Fin 6) {H : Subgroup (Perm (Fin 6))}
    (hno : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → c3 x y z ∉ H) :
    ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      c3 x y z ∉ H.map (Equiv.permCongrHom e).toMonoidHom := by
  rintro x y z hxy hxz hyz ⟨g, hg, heq⟩
  have hconj : g = c3 (e.symm x) (e.symm y) (e.symm z) := by
    apply Equiv.Perm.ext; intro u
    have := congrArg e.symm (congrFun (congrArg DFunLike.coe heq) (e u))
    change e.symm (e (g (e.symm (e u)))) = e.symm (c3 x y z (e u)) at this
    rw [e.symm_apply_apply, e.symm_apply_apply] at this
    rw [this]
    have h1 : ∀ a, e u = a ↔ u = e.symm a := fun a =>
      ⟨fun h => by rw [← h]; exact (e.symm_apply_apply u).symm, fun h => by rw [h]; exact e.apply_symm_apply a⟩
    by_cases hux : u = e.symm x
    · subst hux; rw [e.apply_symm_apply, c3_apply_first hxy hxz hyz,
        c3_apply_first (e.symm.injective.ne hxy) (e.symm.injective.ne hxz) (e.symm.injective.ne hyz)]
    · by_cases huy : u = e.symm y
      · subst huy; rw [e.apply_symm_apply, c3_apply_second hxy hxz hyz,
          c3_apply_second (e.symm.injective.ne hxy) (e.symm.injective.ne hxz) (e.symm.injective.ne hyz)]
      · by_cases huz : u = e.symm z
        · subst huz; rw [e.apply_symm_apply, c3_apply_third hxy hxz hyz,
            c3_apply_third (e.symm.injective.ne hxy) (e.symm.injective.ne hxz) (e.symm.injective.ne hyz)]
        · rw [c3_apply_of_ne (fun h => hux ((h1 x).mp h)) (fun h => huy ((h1 y).mp h)) (fun h => huz ((h1 z).mp h)),
            c3_apply_of_ne hux huy huz]; exact e.symm_apply_apply u
  exact hno _ _ _ (e.symm.injective.ne hxy) (e.symm.injective.ne hxz) (e.symm.injective.ne hyz) (hconj ▸ hg)

private theorem permCongr_pow_eq_one (e : Fin 6 ≃ Fin 6) (x : Perm (Fin 6)) (n : ℕ)
    (hx : x ^ n = 1) : (Equiv.permCongrHom e x) ^ n = 1 := by
  rw [← map_pow, hx, map_one]

private theorem mod5_inv_match (n : ℕ) (hn : n ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    (match n with | 1 => (1 : Fin 5) | 2 => 3 | 3 => 2 | _ => 4).val * n % 5 = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> decide

private theorem scaleFin6_conj_pglV (c d : Fin 5) (hcd : (d.val * c.val) % 5 = 1) (x : Fin 6) :
    scaleFin6 c ((pglV ^ d.val) (scaleFin6 d x)) = pglV x := by
  have : ∀ (c d : Fin 5), (d.val * c.val) % 5 = 1 → ∀ x : Fin 6,
      scaleFin6 c ((pglV ^ d.val) (scaleFin6 d x)) = pglV x := by decide
  exact this c d hcd x

private theorem not_pgl_from_G1 (G1 : Subgroup (Perm (Fin 6))) [Fintype G1]
    (hV_G1 : pglV ∈ G1)
    (hnorm_G1 : ∀ g ∈ G1, g 5 = 5 → ∃ c : Fin 5, c.val ≠ 0 ∧ g * pglV * g⁻¹ = pglV ^ c.val)
    (hG1_no_c3 : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → c3 x y z ∉ G1)
    (hG1_no_cyc : ¬ HasFullCycle G1)
    (hG1_cond : SatisfiesCond4 G1)
    (h3_dvd_G1 : 3 ∣ Fintype.card G1)
    (hno_fix3 : ∀ T0 ∈ G1, orderOf T0 = 3 → T0 5 ≠ 5) :
    False := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨⟨T0, hT0_mem⟩, hT0_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd_G1
  have hord_T0 : orderOf T0 = 3 := (Subgroup.orderOf_coe (⟨T0, hT0_mem⟩ : G1)).trans hT0_ord
  have hT0_pow3 : T0 ^ 3 = 1 := by rw [← hord_T0, pow_orderOf_eq_one]
  have hT0_mv5 : T0 5 ≠ 5 := hno_fix3 T0 hT0_mem hord_T0
  let a_sh : ℕ := (5 - (T0 5).val) % 5
  let T1 : Perm (Fin 6) := pglV ^ a_sh * T0 * (pglV ^ a_sh)⁻¹
  have hT1_mem : T1 ∈ G1 := G1.mul_mem (G1.mul_mem (G1.pow_mem hV_G1 a_sh) hT0_mem) (G1.inv_mem (G1.pow_mem hV_G1 a_sh))
  have hT1_pow3 : T1 ^ 3 = 1 := by rw [conj_pow, hT0_pow3, mul_one, mul_inv_cancel]
  have hT1_5 : T1 5 = 0 := by
    have hp5 : ∀ k : ℕ, (pglV ^ k) 5 = 5 := fun k => by
      induction k with | zero => rfl | succ n ih => rw [pow_succ', Perm.mul_apply, ih]; decide
    have hpi : ∀ k : ℕ, (pglV ^ k)⁻¹ 5 = 5 := fun k => (pglV ^ k).symm_apply_eq.mpr (hp5 k).symm
    change (pglV ^ a_sh) (T0 ((pglV ^ a_sh)⁻¹ 5)) = 0
    rw [hpi]
    have ht5_lt : (T0 5).val < 5 := by have := hT0_mv5; omega
    have : ∀ x : Fin 6, x.val < 5 → (pglV ^ ((5 - x.val) % 5)) x = 0 := by decide
    exact this (T0 5) ht5_lt
  have hT1_0_range : (T1 0).val ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    have hne0 : T1 0 ≠ 0 := fun h => absurd (T1.injective (h.trans hT1_5.symm)) (by decide)
    have hne5 : T1 0 ≠ 5 := fun h => by
      have : (T1 ^ 2) 5 = 5 := by rw [pow_two, Perm.mul_apply, hT1_5, h]
      have : (T1 ^ 3) 5 = 0 := by rw [show 3 = 1 + 2 by rfl, pow_add, Perm.mul_apply, this, pow_one, hT1_5]
      have h1 : (T1 ^ 3) 5 = 5 := by rw [hT1_pow3]; rfl
      rw [h1] at this; exact absurd this (by decide)
    have := (T1 0).isLt; have : (T1 0).val ≠ 0 := fun h => hne0 (Fin.ext h)
    have : (T1 0).val ≠ 5 := fun h => hne5 (Fin.ext h)
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  let c_inv : Fin 5 := match (T1 0).val with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4
  have hc_cases : c_inv = 1 ∨ c_inv = 2 ∨ c_inv = 3 ∨ c_inv = 4 := by
    dsimp [c_inv]; split <;> decide
  have hscale_inj : ∀ k : Fin 5, k.val ≠ 0 → Function.Injective (scaleFin6 k) := by decide
  have hci_ne0 : c_inv.val ≠ 0 := by rcases hc_cases with hc | hc | hc | hc <;> rw [hc] <;> decide
  let eS : Fin 6 ≃ Fin 6 := Equiv.ofBijective (scaleFin6 c_inv) (Finite.injective_iff_bijective.mp (hscale_inj c_inv hci_ne0))
  have heS_app : ∀ j : Fin 6, eS j = scaleFin6 c_inv j := fun _ => rfl
  let G2 : Subgroup (Perm (Fin 6)) := G1.map (Equiv.permCongrHom eS).toMonoidHom
  let T : Perm (Fin 6) := Equiv.permCongrHom eS T1
  have hT_mem : T ∈ G2 := ⟨T1, hT1_mem, rfl⟩
  have hV_G2 : pglV ∈ G2 := by
    have hpow_mem : ∀ k : ℕ, pglV ^ k ∈ G1 := fun k => G1.pow_mem hV_G1 k
    have hci_eq : ∀ d : Fin 5, (d.val * c_inv.val) % 5 = 1 → Equiv.permCongrHom eS (pglV ^ d.val) = pglV := by
      intro d hd; apply Equiv.Perm.ext; intro i
      have heS_inv : eS.symm i = scaleFin6 d i := by
        apply eS.injective; rw [eS.apply_symm_apply, heS_app]
        exact (scaleFin6_inv_check c_inv d hd i).symm
      change eS ((pglV ^ d.val) (eS.symm i)) = pglV i
      rw [heS_inv, heS_app]
      exact scaleFin6_conj_pglV c_inv d hd i
    rcases hc_cases with hc | hc | hc | hc
    · exact ⟨pglV ^ (1 : Fin 5).val, hpow_mem 1, hci_eq 1 (by rw [hc]; decide)⟩
    · exact ⟨pglV ^ (3 : Fin 5).val, hpow_mem 3, hci_eq 3 (by rw [hc]; decide)⟩
    · exact ⟨pglV ^ (2 : Fin 5).val, hpow_mem 2, hci_eq 2 (by rw [hc]; decide)⟩
    · exact ⟨pglV ^ (4 : Fin 5).val, hpow_mem 4, hci_eq 4 (by rw [hc]; decide)⟩
  have hT_5 : T 5 = 0 := by
    have hs5 : eS.symm 5 = 5 := eS.symm_apply_eq.mpr (by rw [heS_app]; simp [scaleFin6])
    change eS (T1 (eS.symm 5)) = 0; rw [hs5, hT1_5, heS_app]; simp [scaleFin6]
  have hT_0 : T 0 = 1 := by
    have hs0 : eS.symm 0 = 0 := eS.symm_apply_eq.mpr (by rw [heS_app]; simp [scaleFin6])
    change eS (T1 (eS.symm 0)) = 1; rw [hs0, heS_app]; unfold scaleFin6
    have hlt : (T1 0).val < 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT1_0_range; omega
    rw [ite_eq_left hlt]; apply Fin.ext
    exact mod5_inv_match (T1 0).val hT1_0_range
  have hT_pow3 : T ^ 3 = 1 := permCongr_pow_eq_one eS T1 3 hT1_pow3
  have hT_1 : T 1 = 5 := by
    have h3 : (T ^ 3) 5 = 5 := congrFun (congrArg DFunLike.coe hT_pow3) 5
    have hexp : (T ^ 3) 5 = T (T (T 5)) := by rw [pow_succ', Perm.mul_apply, pow_two, Perm.mul_apply]
    rw [hexp, hT_5, hT_0] at h3; exact h3
  have hG2_no_c3 : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → c3 x y z ∉ G2 := map_permCongr_no_c3 eS hG1_no_c3
  have hG2_no_cyc : ¬ HasFullCycle G2 := map_permCongr_no_cyc eS hG1_no_cyc
  have hG2_cond : SatisfiesCond4 G2 := map_permCongr_cond4 eS hG1_cond
  have hG2_norm : ∀ g ∈ G2, g 5 = 5 → ∃ c : Fin 5, c.val ≠ 0 ∧ g * pglV * g⁻¹ = pglV ^ c.val := by
    rintro _ ⟨g1, hg1, rfl⟩ hg5
    have hs5 : eS.symm 5 = 5 := eS.symm_apply_eq.mpr (by rw [heS_app]; simp [scaleFin6])
    have hg1_5 : g1 5 = 5 := by
      have := congrArg eS.symm hg5
      change eS.symm (eS (g1 (eS.symm 5))) = eS.symm 5 at this
      rwa [eS.symm_apply_apply, hs5] at this
    obtain ⟨c, hc_ne, hc_eq⟩ := hnorm_G1 g1 hg1 hg1_5
    refine ⟨c, hc_ne, ?_⟩
    have hV_conj : ∃ d : Fin 5, d.val ≠ 0 ∧ Equiv.permCongrHom eS pglV = pglV ^ d.val := by
      refine ⟨c_inv, hci_ne0, ?_⟩
      apply Equiv.Perm.ext; intro u
      have hstep : ∀ (k d' : Fin 5), (d'.val * k.val) % 5 = 1 → ∀ x : Fin 6,
          scaleFin6 k (pglV (scaleFin6 d' x)) = (pglV ^ k.val) x := by decide
      rcases hc_cases with hc' | hc' | hc' | hc'
      · have hs : eS.symm u = scaleFin6 1 u := eS.symm_apply_eq.mpr (by rw [heS_app, hc']; exact (scaleFin6_inv_check 1 1 (by decide) u).symm)
        change eS (pglV (eS.symm u)) = (pglV ^ c_inv.val) u; rw [hs, heS_app, hc']; exact hstep 1 1 (by decide) u
      · have hs : eS.symm u = scaleFin6 3 u := eS.symm_apply_eq.mpr (by rw [heS_app, hc']; exact (scaleFin6_inv_check 2 3 (by decide) u).symm)
        change eS (pglV (eS.symm u)) = (pglV ^ c_inv.val) u; rw [hs, heS_app, hc']; exact hstep 2 3 (by decide) u
      · have hs : eS.symm u = scaleFin6 2 u := eS.symm_apply_eq.mpr (by rw [heS_app, hc']; exact (scaleFin6_inv_check 3 2 (by decide) u).symm)
        change eS (pglV (eS.symm u)) = (pglV ^ c_inv.val) u; rw [hs, heS_app, hc']; exact hstep 3 2 (by decide) u
      · have hs : eS.symm u = scaleFin6 4 u := eS.symm_apply_eq.mpr (by rw [heS_app, hc']; exact (scaleFin6_inv_check 4 4 (by decide) u).symm)
        change eS (pglV (eS.symm u)) = (pglV ^ c_inv.val) u; rw [hs, heS_app, hc']; exact hstep 4 4 (by decide) u
    obtain ⟨d, hd_ne, hd_eq⟩ := hV_conj
    have hstep : Equiv.permCongrHom eS g1 * (pglV ^ d.val) * (Equiv.permCongrHom eS g1)⁻¹ = (pglV ^ d.val) ^ c.val := by
      calc Equiv.permCongrHom eS g1 * (pglV ^ d.val) * (Equiv.permCongrHom eS g1)⁻¹
          = Equiv.permCongrHom eS (g1 * pglV * g1⁻¹) := by rw [← hd_eq, map_mul, map_mul, map_inv]
        _ = Equiv.permCongrHom eS (pglV ^ c.val) := by rw [hc_eq]
        _ = (pglV ^ d.val) ^ c.val := by rw [map_pow, hd_eq]
    have hbez : ∃ e : ℕ, (e * d.val) % 5 = 1 := by
      fin_cases d <;> first | exact absurd rfl hd_ne | exact ⟨1, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨4, by decide⟩
    obtain ⟨e, he⟩ := hbez
    have hp5 : pglV ^ 5 = 1 := by decide
    have hpow_d : (pglV ^ d.val) ^ e = pglV := by
      rw [← pow_mul, mul_comm, ← Nat.div_add_mod (e * d.val) 5, he, pow_add, pow_mul, hp5, one_pow, one_mul, pow_one]
    calc Equiv.permCongrHom eS g1 * pglV * (Equiv.permCongrHom eS g1)⁻¹
        = Equiv.permCongrHom eS g1 * ((pglV ^ d.val) ^ e) * (Equiv.permCongrHom eS g1)⁻¹ := by rw [hpow_d]
      _ = (Equiv.permCongrHom eS g1 * (pglV ^ d.val) * (Equiv.permCongrHom eS g1)⁻¹) ^ e := by rw [conj_pow]
      _ = ((pglV ^ d.val) ^ c.val) ^ e := by rw [hstep]
      _ = ((pglV ^ d.val) ^ e) ^ c.val := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ = pglV ^ c.val := by rw [hpow_d]
  exact no_pgl_with_order3 G2 T hV_G2 hT_mem hT_5 hT_0 hT_1 hT_pow3 hG2_no_c3 hG2_no_cyc hG2_cond hG2_norm

/-- A primitive subgroup `G ≤ Perm (Fin 6)` satisfying Condition (4) without a 6-cycle equals
`alternatingGroup (Fin 6)`. -/
theorem primitive_six_no_cycle_eq_alt {G : Subgroup (Perm (Fin 6))}
    (hprim : IsPrimitivePerm G) (hcond : SatisfiesCond4 G) (hno : ¬ HasFullCycle G) :
    G = alternatingGroup (Fin 6) := by
  classical
  by_cases hc3 : ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c3 x y z ∈ G
  · obtain ⟨x₀, y₀, z₀, hxy, hxz, hyz, hmem⟩ := hc3
    -- Primitivity implies the 3-cycle support graph is connected!
    have hconn : ∀ u v : Fin 6, Relation.ReflTransGen
        (fun a b : Fin 6 => ∃ g ∈ G, g ≠ 1 ∧ a ∈ g.supportFinset ∧ b ∈ g.supportFinset ∧
          ∃ c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c3 a b c ∈ G) u v := by
      let rel : Fin 6 → Fin 6 → Prop := fun a b =>
        ∃ c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c3 a b c ∈ G
      let B : Set (Fin 6) := {u | Relation.ReflTransGen rel x₀ u}
      have hsymm : ∀ a b, rel a b → rel b a := by
        rintro a b ⟨c, hab, hac, hbc, hm⟩
        refine ⟨c, hab.symm, hbc, hac, ?_⟩
        have h1 : c3 a c b ∈ G := by
          have := G.inv_mem hm; rwa [c3_inv hab hac hbc] at this
        have h2 : c3 a c b = c3 b a c :=
          (c3_rot hac hab hbc.symm).trans (c3_rot hbc.symm hac.symm hab.symm)
        rwa [← h2]
      have hpres : ∀ g ∈ G, ∀ a b, rel a b → rel (g a) (g b) := by
        rintro g hg a b ⟨c, hab, hac, hbc, hm⟩
        refine ⟨g c, fun h => hab (g.injective h), fun h => hac (g.injective h), fun h => hbc (g.injective h), ?_⟩
        rw [← c3_conj g hab hac hbc]
        exact G.mul_mem (G.mul_mem hg hm) (G.inv_mem hg)
      have hB_block : ∀ g ∈ G, g '' B = B ∨ Disjoint (g '' B) B := by
        intro g hg
        by_cases hhit : ∃ y ∈ B, g y ∈ B
        · left
          obtain ⟨y₀, hy₀, hgy₀⟩ := hhit
          have htrans_rel : ∀ a b, Relation.ReflTransGen rel a b →
              Relation.ReflTransGen rel (g a) (g b) := fun a b hr => by
            induction hr with
            | refl => exact .refl
            | tail _ hstep ih => exact ih.tail (hpres g hg _ _ hstep)
          have hsym_rt : ∀ a b, Relation.ReflTransGen rel a b → Relation.ReflTransGen rel b a := fun a b hr => by
            induction hr with
            | refl => exact .refl
            | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsymm _ _ hstep)).trans ih
          have hpresB : ∀ y ∈ B, g y ∈ B := fun y hy =>
            hgy₀.trans (htrans_rel y₀ y ((hsym_rt x₀ y₀ hy₀).trans hy))
          let Bf : Finset (Fin 6) := Finset.univ.filter fun y => y ∈ B
          have hsf : Bf.image g ⊆ Bf := fun z hz => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpresB y (Finset.mem_filter.mp hy).2⟩
          have heqf := Finset.eq_of_subset_of_card_le hsf (by rw [Finset.card_image_of_injective _ g.injective])
          ext z; constructor
          · rintro ⟨y, hy, rfl⟩; exact hpresB y hy
          · intro hz
            have hzBf : z ∈ Bf.image g := by
              rw [heqf]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzBf
            exact ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩
        · right; rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hgB; exact hhit ⟨y, hy, hgB⟩
      have hB_nt : B.Nontrivial :=
        ⟨x₀, .refl, y₀, .single ⟨z₀, hxy, hxz, hyz, hmem⟩, hxy⟩
      have hB_univ : B = Set.univ := by
        by_contra hne
        obtain ⟨g, hg, hnot⟩ := hprim.2 B hB_nt hne
        exact hnot (hB_block g hg)
      intro u v
      have hsym_rt : ∀ a b, Relation.ReflTransGen rel a b → Relation.ReflTransGen rel b a := fun a b hr => by
        induction hr with
        | refl => exact .refl
        | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsymm _ _ hstep)).trans ih
      have h1 : Relation.ReflTransGen rel x₀ u := by
        change u ∈ B; rw [hB_univ]; trivial
      have h2 : Relation.ReflTransGen rel x₀ v := by
        change v ∈ B; rw [hB_univ]; trivial
      have hlift : ∀ a b, Relation.ReflTransGen rel a b →
          Relation.ReflTransGen (fun a b : Fin 6 => ∃ g ∈ G, g ≠ 1 ∧ a ∈ g.supportFinset ∧ b ∈ g.supportFinset ∧ rel a b) a b := by
        intro a b hr; induction hr with
        | refl => exact .refl
        | @tail b' c' _ hstep ih =>
          obtain ⟨c, hab, hac, hbc, hm⟩ := hstep
          refine ih.tail ⟨c3 b' c' c, hm, fun h1 => hab (by
            have := congrFun (congrArg DFunLike.coe h1) b'
            rw [c3_apply_first hab hac hbc] at this; exact this.symm),
            by simp [Perm.mem_supportFinset_iff, c3_apply_first hab hac hbc, hab.symm],
            by simp [Perm.mem_supportFinset_iff, c3_apply_second hab hac hbc, hbc.symm],
            ⟨c, hab, hac, hbc, hm⟩⟩
      exact hlift u v ((hsym_rt x₀ u h1).trans h2)
    -- Apply `alternating_le_of_connected_c3`!
    let S3 : Set (Finset (Fin 6)) :=
      {T | ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} ∧ c3 a b c ∈ G}
    have halt_le : alternatingGroup (Fin 6) ≤ G :=
      alternating_le_of_connected_c3 S3
        (fun T hT => by
          obtain ⟨a, b, c, hab, hac, hbc, rfl, _⟩ := hT
          simp [hab, hac, hbc])
        (fun T hT x y z hTeq => by
          obtain ⟨a, b, c, hab, hac, hbc, rfl, hm⟩ := hT
          have hcard : ({x, y, z} : Finset (Fin 6)).card = 3 := by
            rw [← hTeq]; simp [hab, hac, hbc]
          have hxyz : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h
            · have : ({x, x, z} : Finset (Fin 6)).card ≤ 2 := by
                have he : ({x, x, z} : Finset (Fin 6)) = {x, z} := by ext u; simp
                rw [he]; exact Finset.card_le_two
              omega
            · have : ({x, y, x} : Finset (Fin 6)).card ≤ 2 := by
                have he : ({x, y, x} : Finset (Fin 6)) = {x, y} := by ext u; simp [or_comm]
                rw [he]; exact Finset.card_le_two
              omega
            · have : ({x, y, y} : Finset (Fin 6)).card ≤ 2 := by
                have he : ({x, y, y} : Finset (Fin 6)) = {x, y} := by ext u; simp
                rw [he]; exact Finset.card_le_two
              omega
          have hx : x = a ∨ x = b ∨ x = c := by
            have : x ∈ ({a, b, c} : Finset (Fin 6)) := hTeq ▸ by simp
            simpa using this
          have hy : y = a ∨ y = b ∨ y = c := by
            have : y ∈ ({a, b, c} : Finset (Fin 6)) := hTeq ▸ by simp
            simpa using this
          have hz : z = a ∨ z = b ∨ z = c := by
            have : z ∈ ({a, b, c} : Finset (Fin 6)) := hTeq ▸ by simp
            simpa using this
          have hinv : c3 a c b ∈ G := by
            have := G.inv_mem hm; rwa [c3_inv hab hac hbc] at this
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl
          all_goals first
            | (exfalso; exact hxyz.1 rfl)
            | (exfalso; exact hxyz.2.1 rfl)
            | (exfalso; exact hxyz.2.2 rfl)
            | exact hm
            | exact hinv
            | (rwa [← c3_rot hab hac hbc])
            | (rwa [← (c3_rot hab hac hbc).trans (c3_rot hbc hab.symm hac.symm)])
            | (rwa [← c3_rot hac hab hbc.symm])
            | (rwa [← (c3_rot hac hab hbc.symm).trans (c3_rot hbc.symm hac.symm hab.symm)]))
        (fun u v => by
          have hr := hconn u v
          induction hr with
          | refl => exact .refl
          | @tail b' c' _ hstep ih =>
            obtain ⟨_, _, _, _, _, c, hab, hac, hbc, hm⟩ := hstep
            exact ih.tail ⟨{b', c', c}, ⟨b', c', c, hab, hac, hbc, rfl, hm⟩, by simp, by simp⟩)
    have hG_le : G ≤ alternatingGroup (Fin 6) := fun g hg => by
      by_contra hodd
      have htop : G = ⊤ := by
        have hs : Nat.card (Perm (Fin 6)) = 720 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
        have hidx : (alternatingGroup (Fin 6)).index = 2 := by
          have hsurj : Function.Surjective (Equiv.Perm.sign : Perm (Fin 6) →* ℤˣ) := fun u => by
            rcases Int.units_eq_one_or u with rfl | rfl
            · exact ⟨1, map_one _⟩
            · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
          have hker : (Equiv.Perm.sign : Perm (Fin 6) →* ℤˣ).ker = alternatingGroup (Fin 6) := rfl
          rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
          simp
        have ha : Nat.card (alternatingGroup (Fin 6)) = 360 := by
          have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 6))
          rw [hidx, hs] at hmul; omega
        have hlt : Nat.card (alternatingGroup (Fin 6)) < Nat.card G := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_not_surjective
            (fun x => ⟨x.1, halt_le x.2⟩)
            (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun hsurj => by
              obtain ⟨x, hx⟩ := hsurj ⟨g, hg⟩
              have hxval : x.1 = g := by simpa using congrArg Subtype.val hx
              exact hodd (hxval ▸ x.2))
        have ha_dvd : Nat.card (alternatingGroup (Fin 6)) ∣ Nat.card G :=
          Subgroup.card_dvd_of_le halt_le
        have hcard_dvd : Nat.card G ∣ Nat.card (Perm (Fin 6)) :=
          Subgroup.card_subgroup_dvd_card G
        rw [ha] at ha_dvd hlt
        rw [hs] at hcard_dvd
        have hG720 : Nat.card G = 720 := by
          obtain ⟨c, hc⟩ := ha_dvd
          have hle : Nat.card G ≤ 720 := Nat.le_of_dvd (by decide) hcard_dvd
          omega
        exact Subgroup.eq_top_of_card_eq G (by rw [hG720, hs])
      exact hno (htop ▸ hasFullCycle_top_of_two_le (by decide))
    exact le_antisymm hG_le halt_le
  · -- No 3-cycle in `G`: show `G` embeds (after relabeling) into `pgl2_5`, contradicting `not_pgl2_5_cond4`!
    exfalso
    -- Stabilizer `G_5` of `5 : Fin 6`.
    let stab5 : Subgroup G :=
      { carrier := {g : G | g.1 5 = 5}
        mul_mem' := fun {a b} ha hb => by change a.1 (b.1 5) = 5; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha => by change a.1⁻¹ 5 = 5; exact a.1.symm_apply_eq.mpr ha.symm }
    have hidx5 : stab5.index = 6 := by
      let φ : G ⧸ stab5 → Fin 6 := Quotient.lift (fun g => g.1 5) fun a b hab => by
        have : (a⁻¹ * b) ∈ stab5 := QuotientGroup.leftRel_apply.mp hab
        change (a.1⁻¹ * b.1) 5 = 5 at this
        have := congrArg a.1 this; simpa [Perm.mul_apply, Equiv.Perm.inv_def] using this.symm
      have hbij : Function.Bijective φ := ⟨fun q₁ q₂ h =>
        Quotient.inductionOn₂ q₁ q₂ (fun a b hab => Quotient.sound (QuotientGroup.leftRel_apply.mpr (by
          change (a.1⁻¹ * b.1) 5 = 5
          change a.1 5 = b.1 5 at hab
          rw [Perm.mul_apply, ← hab, Equiv.Perm.inv_def, Equiv.symm_apply_apply]))) h,
        fun y => let ⟨g, hg, hgy⟩ := hprim.1 5 y; ⟨Quotient.mk _ ⟨g, hg⟩, hgy⟩⟩
      simpa [Subgroup.index_eq_card] using Fintype.card_of_bijective hbij
    have hG_card : Fintype.card G = Fintype.card stab5 * 6 := by
      have hmul : Fintype.card stab5 * stab5.index = Fintype.card G := by
        simpa only [Nat.card_eq_fintype_card] using Subgroup.card_mul_index stab5
      rw [hidx5] at hmul; exact hmul.symm
    -- `3 ∤ |stab5|` (else Cauchy gives an order-3 element fixing `5`, which in `S_5` is a 3-cycle!).
    have h3_ndvd : ¬ 3 ∣ Fintype.card stab5 := fun h3 => by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨⟨⟨g, hg⟩, hg5⟩, hord⟩ := exists_prime_orderOf_dvd_card 3 h3
      have hord_g : orderOf g = 3 := by
        simpa [Subgroup.orderOf_mk] using hord
      -- Any order-3 element in `Perm (Fin 6)` fixing `5` is a 3-cycle!
      have h3cyc : ∀ τ : Perm (Fin 6), orderOf τ = 3 → τ 5 = 5 →
          ∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c3 x y z = τ := by
        intro τ h3t h5
        have hpow3 : τ ^ 3 = 1 := by rw [← h3t, pow_orderOf_eq_one]
        have hne1 : τ ≠ 1 := fun h => by rw [h, orderOf_one] at h3t; omega
        obtain ⟨x, hx⟩ : ∃ x : Fin 6, τ x ≠ x := by by_contra hall; push Not at hall; exact hne1 (Equiv.ext hall)
        have hxy : x ≠ τ x := hx.symm
        have hxz : x ≠ (τ ^ 2) x := fun h => hx (by
          have := congrArg τ h.symm; rw [show τ ((τ ^ 2) x) = (τ ^ 3) x by simp [pow_succ'], hpow3] at this
          exact this.symm)
        have hyz : τ x ≠ (τ ^ 2) x := fun h => hx (τ.injective (by simpa [pow_two] using h.symm))
        refine ⟨x, τ x, (τ ^ 2) x, hxy, hxz, hyz, ?_⟩
        ext u
        by_cases hu : u ∈ ({x, τ x, (τ ^ 2) x} : Finset (Fin 6))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact congrArg Fin.val (c3_apply_first hxy hxz hyz)
          · rw [c3_apply_second hxy hxz hyz]; simp [pow_two]
          · rw [c3_apply_third hxy hxz hyz]; symm
            rw [show τ ((τ ^ 2) x) = (τ ^ 3) x by simp [pow_succ'], hpow3]; rfl
        · rw [c3_apply_of_ne (fun h => hu (by simp [h])) (fun h => hu (by simp [h])) (fun h => hu (by simp [h]))]
          -- `u` lies in the remaining 2 points (with `5`), so `τ` (order 3) must fix `u`!
          have hrem : (Finset.univ \ ({x, τ x, (τ ^ 2) x, 5} : Finset (Fin 6))).card = 2 := by
            have h5x : (5 : Fin 6) ≠ x := fun h => hx (by rw [← h, h5])
            have h5y : (5 : Fin 6) ≠ τ x := fun h => h5x (τ.injective (h5.trans h))
            have h5z : (5 : Fin 6) ≠ (τ ^ 2) x := fun h => h5y (τ.injective (by
              rw [h5, h]; simp [pow_succ']))
            rw [Finset.card_sdiff, Finset.inter_univ]
            have h4 : ({x, τ x, (τ ^ 2) x, (5 : Fin 6)} : Finset (Fin 6)).card = 4 := by
              simp [hxy, hxz, hyz, h5x.symm, h5y.symm, h5z.symm]
            rw [h4]; simp
          have hfix_rem : ∀ w, w ∉ ({x, τ x, (τ ^ 2) x, 5} : Finset (Fin 6)) → τ w = w := fun w hw => by
            by_contra hne_w
            have htw_mem : τ w ∈ Finset.univ \ ({x, τ x, (τ ^ 2) x, 5} : Finset (Fin 6)) := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h | h
              · exact hw (by have := congrArg (fun u => (τ ^ 2) u) h; rw [show (τ ^ 2) (τ w) = (τ ^ 3) w by rw [← Perm.mul_apply, ← pow_succ], show (τ ^ 3) w = w by rw [hpow3]; rfl] at this; rw [this]; simp)
              · exact hw (by rw [τ.injective h]; simp)
              · exact hw (by rw [τ.injective (show τ w = τ (τ x) by simpa [pow_two] using h)]; simp)
              · exact hw (by rw [τ.injective (h.trans h5.symm)]; simp)
            have ht2w_mem : (τ ^ 2) w ∈ Finset.univ \ ({x, τ x, (τ ^ 2) x, 5} : Finset (Fin 6)) := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
              have ht2 := (by rw [pow_two, Perm.mul_apply] : (τ ^ 2) w = τ (τ w))
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              have htw_not : τ w ∉ ({x, τ x, (τ ^ 2) x, 5} : Finset (Fin 6)) := (Finset.mem_sdiff.mp htw_mem).2
              rcases hm with h | h | h | h
              · exact htw_not (by have := congrArg (fun u => (τ ^ 2) u) h; rw [show (τ ^ 2) ((τ ^ 2) w) = τ w by rw [← Perm.mul_apply, ← pow_add, show 2 + 2 = 3 + 1 by decide, pow_add, hpow3, one_mul, pow_one]] at this; rw [this]; simp)
              · exact htw_not (by have := τ.injective (ht2.symm.trans h); rw [this]; simp)
              · exact hw (by have := (τ ^ 2).injective h; rw [this]; simp)
              · exact hw (by have := congrArg τ h; rw [show τ ((τ ^ 2) w) = (τ ^ 3) w by rw [← Perm.mul_apply, ← pow_succ'], show (τ ^ 3) w = w by rw [hpow3]; rfl, h5] at this; rw [this]; simp)
            have h3sub : ({w, τ w, (τ ^ 2) w} : Finset (Fin 6)) ⊆ Finset.univ \ ({x, τ x, (τ ^ 2) x, 5} : Finset (Fin 6)) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
              · exact htw_mem
              · exact ht2w_mem
            have hwy : (τ ^ 2) w ≠ w := fun h => hne_w (by
              have := congrArg τ h; rw [show τ ((τ ^ 2) w) = (τ ^ 3) w by simp [pow_succ'], hpow3] at this; exact this.symm)
            have hwy2 : τ w ≠ (τ ^ 2) w := fun h => hne_w (τ.injective (by simpa [pow_two] using h.symm))
            have hne_w_symm : w ≠ τ w := fun h => hne_w h.symm
            have hcard3 : ({w, τ w, (τ ^ 2) w} : Finset (Fin 6)).card = 3 := by
              simp [hne_w_symm, hwy.symm, hwy2]
            have hle := Finset.card_le_card h3sub
            rw [hcard3, hrem] at hle; omega
          by_cases hu5 : u = 5
          · rw [hu5, h5]
          · exact congrArg Fin.val ((hfix_rem u (by
              intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h | h | h
              · exact hu (by simp [h])
              · exact hu (by simp [h])
              · exact hu (by simp [h])
              · exact hu5 h)).symm)
      obtain ⟨x, y, z, hxy, hxz, hyz, hc⟩ := h3cyc g hord_g hg5
      exact hc3 ⟨x, y, z, hxy, hxz, hyz, hc ▸ hg⟩
    -- `stab5` acts faithfully on `Fin 5` (`0,1,2,3,4`), so `|stab5| ∣ 120`, and since `3 ∤ |stab5|`, `|stab5| ∣ 40`.
    have hstab_dvd40 : Fintype.card stab5 ∣ 40 := by
      let res5 : stab5 →* Perm (Fin 5) :=
        { toFun := fun g => Equiv.ofBijective (fun i => ⟨(g.1.1 ⟨i.val, by omega⟩).val, by
            have : g.1.1 ⟨i.val, by omega⟩ ≠ 5 := fun h => by
              have := g.1.1.injective (h.trans g.2.symm); have := congrArg Fin.val this; dsimp at this; omega
            omega⟩)
            (Finite.injective_iff_bijective.mp fun i j h => by
              have h1 : g.1.1 ⟨i.val, by omega⟩ = g.1.1 ⟨j.val, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val h)
              have h2 := congrArg Fin.val (g.1.1.injective h1)
              exact Fin.ext h2)
          map_one' := by ext i; rfl
          map_mul' := fun a b => by ext i; rfl }
      have hinj : Function.Injective res5 := fun a b he => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
        by_cases hx : x.val < 5
        · exact Fin.ext (congrArg (fun p : Perm (Fin 5) => (p ⟨x.val, hx⟩).val) he)
        · have hx5 : x = 5 := Fin.ext (by omega)
          rw [hx5, a.2, b.2]
      have hdvd120 : Fintype.card stab5 ∣ 120 := by
        have h := Subgroup.card_dvd_of_injective res5 hinj
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
        exact (show Nat.factorial 5 = 120 by decide) ▸ h
      have hcop : Nat.Coprime (Fintype.card stab5) 3 :=
        Nat.Coprime.symm (Nat.prime_three.coprime_iff_not_dvd.mpr h3_ndvd)
      exact hcop.dvd_of_dvd_mul_right (by simpa using hdvd120)
    -- `stab5` cannot have a fixed point `y ≠ 5` (else equal stabilizers define a nontrivial block, or regular group of order 6!).
    have hstab_no_fix : ∀ y : Fin 6, y ≠ 5 → ∃ g : stab5, g.1.1 y ≠ y := fun y hy => by
      by_contra hall; push Not at hall
      let B : Set (Fin 6) := {z | ∀ g ∈ G, g 5 = 5 → g z = z}
      have hB_nt : B.Nontrivial :=
        ⟨5, fun _ _ h => h, y, fun g hg h5 => hall ⟨⟨g, hg⟩, h5⟩, hy.symm⟩
      have hB_block : ∀ g ∈ G, g '' B = B ∨ Disjoint (g '' B) B := by
        intro g hg
        by_cases hhit : ∃ z ∈ B, g z ∈ B
        · left
          obtain ⟨z₀, hz₀, hgz₀⟩ := hhit
          -- Equal stabilizers: for any `z ∈ B`, `G_z = G_5` (by transitivity + same order)!
          have hstab_eq : ∀ z ∈ B, ∀ h ∈ G, h z = z ↔ h 5 = 5 := fun z hz => by
            let sz : Subgroup G :=
              { carrier := {h : G | h.1 z = z}
                mul_mem' := fun {a b} ha hb => by change a.1 (b.1 z) = z; rw [hb, ha]
                one_mem' := rfl
                inv_mem' := fun {a} ha => by change a.1⁻¹ z = z; exact a.1.symm_apply_eq.mpr ha.symm }
            have hle : stab5 ≤ sz := fun h hh => hz h.1 h.2 hh
            have hcard_eq : Fintype.card stab5 = Fintype.card sz := by
              obtain ⟨t, ht, htz⟩ := hprim.1 5 z
              exact Fintype.card_congr (Equiv.ofBijective
                (fun h => ⟨⟨t * h.1.1 * t⁻¹, G.mul_mem (G.mul_mem ht h.1.2) (G.inv_mem ht)⟩, by
                  change t (h.1.1 (t⁻¹ z)) = z; rw [← htz, Equiv.Perm.inv_def, Equiv.symm_apply_apply, h.2, htz]⟩)
                ⟨fun a b he => Subtype.ext (Subtype.ext (by
                  have := congrArg (fun x => t⁻¹ * x.1.1 * t) he; dsimp at this; simpa [mul_assoc] using this)),
                 fun h => ⟨⟨⟨t⁻¹ * h.1.1 * t, G.mul_mem (G.mul_mem (G.inv_mem ht) h.1.2) ht⟩, by
                   change t⁻¹ (h.1.1 (t 5)) = 5; rw [htz, h.2, ← htz, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩,
                   Subtype.ext (Subtype.ext (by dsimp; group))⟩⟩)
            have heq := Subgroup.eq_of_le_of_card_ge hle (by simpa only [Nat.card_eq_fintype_card] using hcard_eq.symm.le)
            intro h hh; exact ⟨fun hhz => show (⟨h, hh⟩ : G) ∈ stab5 from heq.symm ▸ hhz, fun h5 => hz h hh h5⟩
          have hpresB : ∀ z ∈ B, g z ∈ B := fun z hz h hh h5 => by
            have h1 : (g⁻¹ * h * g) z₀ = z₀ := by
              change g⁻¹ (h (g z₀)) = z₀
              rw [(hstab_eq (g z₀) hgz₀ h hh).mpr h5, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            have h2 : (g⁻¹ * h * g) 5 = 5 := (hstab_eq z₀ hz₀ _ (G.mul_mem (G.mul_mem (G.inv_mem hg) hh) hg)).mp h1
            have h3 : (g⁻¹ * h * g) z = z := hz _ (G.mul_mem (G.mul_mem (G.inv_mem hg) hh) hg) h2
            have := congrArg g h3; simpa [Perm.mul_apply, Equiv.Perm.inv_def] using this
          let Bf : Finset (Fin 6) := Finset.univ.filter fun u => u ∈ B
          have hsf : Bf.image g ⊆ Bf := fun u hu => by
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpresB z (Finset.mem_filter.mp hz).2⟩
          have heqf := Finset.eq_of_subset_of_card_le hsf (by rw [Finset.card_image_of_injective _ g.injective])
          ext u; constructor
          · rintro ⟨z, hz, rfl⟩; exact hpresB z hz
          · intro hu
            have hu' : u ∈ Bf.image g := by rw [heqf]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu'
            exact ⟨z, (Finset.mem_filter.mp hz).2, rfl⟩
        · right; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hgB; exact hhit ⟨z, hz, hgB⟩
      have hB_univ : B = Set.univ := by
        by_contra hne; obtain ⟨g, hg, hnot⟩ := hprim.2 B hB_nt hne; exact hnot (hB_block g hg)
      have hstab_card1 : Fintype.card stab5 = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨1, fun a => Subtype.ext (Subtype.ext (Equiv.Perm.ext fun x => by
          have hx : x ∈ B := hB_univ ▸ Set.mem_univ x
          exact hx a.1.1 a.1.2 a.2))⟩
      have hG6 : Fintype.card G = 6 := by rw [hG_card, hstab_card1]
      -- A group of order 6 acting regularly on 6 points has a normal Sylow 3-subgroup whose orbits are 2 triples (imprimitive)!
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨P3, hP3⟩ := Sylow.exists_subgroup_card_pow_prime 3 (by rw [Nat.card_eq_fintype_card, hG6]; decide : 3 ^ 1 ∣ Nat.card G)
      have hP3_card : Fintype.card P3 = 3 := by simpa [Nat.card_eq_fintype_card] using hP3
      have hP3_norm : P3.Normal := by
        have hidx2 : P3.index = 2 := by
          have := Subgroup.card_mul_index P3
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hP3_card, hG6] at this; omega
        refine ⟨fun n hn g => ?_⟩
        by_cases hg : g ∈ P3
        · exact P3.mul_mem (P3.mul_mem hg hn) (P3.inv_mem hg)
        · have hquot_card : Fintype.card (G ⧸ P3) = 2 := by
            simpa [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using hidx2
          have hne : (QuotientGroup.mk (s := P3) g) ≠ QuotientGroup.mk (s := P3) 1 := fun h =>
            hg (by simpa using QuotientGroup.leftRel_apply.mp (Quotient.exact h))
          have hcov : ∀ q : G ⧸ P3, q = QuotientGroup.mk (s := P3) 1 ∨ q = QuotientGroup.mk (s := P3) g := fun q => by
            let s : Finset (G ⧸ P3) := {QuotientGroup.mk (s := P3) 1, QuotientGroup.mk (s := P3) g}
            have hs : s = Finset.univ := Finset.eq_univ_of_card s (by rw [Finset.card_pair hne.symm, hquot_card])
            have hq : q ∈ s := by rw [hs]; exact Finset.mem_univ q
            simpa [s] using hq
          by_contra hnot
          have hq1 : QuotientGroup.mk (s := P3) (g * n * g⁻¹) = QuotientGroup.mk (s := P3) g :=
            (hcov _).resolve_left fun h => hnot (by
              have hinv : g * (n⁻¹ * g⁻¹) ∈ P3 := by simpa using QuotientGroup.leftRel_apply.mp (Quotient.exact h)
              have heq_inv : g * n * g⁻¹ = (g * (n⁻¹ * g⁻¹))⁻¹ := by group
              rw [heq_inv]; exact P3.inv_mem hinv)
          have hmem : (g * n * g⁻¹)⁻¹ * g ∈ P3 := QuotientGroup.leftRel_apply.mp (Quotient.exact hq1)
          have hmem' : g * n⁻¹ ∈ P3 := by
            have : (g * n * g⁻¹)⁻¹ * g = g * n⁻¹ := by group
            rwa [this] at hmem
          exact hg (by simpa [mul_assoc] using P3.mul_mem hmem' hn)
      let O3 : Set (Fin 6) := {u | ∃ p : P3, p.1.1 5 = u}
      have hO3_card : (Finset.univ.filter fun u : Fin 6 => u ∈ O3).card = 3 := by
        have hbij : Function.Bijective (fun p : P3 => (⟨p.1.1 5, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, rfl⟩⟩⟩ :
            {u : Fin 6 // u ∈ Finset.univ.filter (fun u : Fin 6 => u ∈ O3)})) :=
          ⟨fun p₁ p₂ he => by
            have he' : p₁.1.1 5 = p₂.1.1 5 := congrArg Subtype.val he
            have h1 : (p₂⁻¹ * p₁).1.1 5 = 5 := by
              change p₂.1.1⁻¹ (p₁.1.1 5) = 5; rw [he', Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            have h2 : (⟨(p₂⁻¹ * p₁).1, h1⟩ : stab5) = 1 :=
              (Fintype.card_le_one_iff.mp hstab_card1.le) ⟨(p₂⁻¹ * p₁).1, h1⟩ 1
            exact Subtype.ext (eq_of_inv_mul_eq_one (congrArg (fun u : stab5 => u.1) h2) |>.symm),
           fun ⟨_, hu⟩ => by obtain ⟨p, rfl⟩ := (Finset.mem_filter.mp hu).2; exact ⟨p, rfl⟩⟩
        rw [← Fintype.card_coe, ← Fintype.card_of_bijective hbij, hP3_card]
      have hO3_nt : O3.Nontrivial := by
        have : 1 < (Finset.univ.filter fun u : Fin 6 => u ∈ O3).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
        exact ⟨a, (Finset.mem_filter.mp ha).2, b, (Finset.mem_filter.mp hb).2, hab⟩
      have hO3_ne : O3 ≠ Set.univ := fun hu => by
        have : (Finset.univ.filter fun u : Fin 6 => u ∈ O3).card = 6 := by simp [hu]
        omega
      obtain ⟨g, hg, hnot⟩ := hprim.2 O3 hO3_nt hO3_ne
      apply hnot
      by_cases hhit : ∃ u ∈ O3, g u ∈ O3
      · left
        obtain ⟨_, ⟨p₁, rfl⟩, ⟨p₂, hp₂⟩⟩ := hhit
        let gG : G := ⟨g, hg⟩
        have hpres3 : ∀ u ∈ O3, g u ∈ O3 := by
          rintro _ ⟨p, rfl⟩
          refine ⟨⟨gG * p.1 * p₁.1⁻¹ * gG⁻¹ * p₂.1, ?_⟩, ?_⟩
          · have h1 : gG * (p.1 * p₁.1⁻¹) * gG⁻¹ ∈ P3 :=
              hP3_norm.conj_mem _ (P3.mul_mem p.2 (P3.inv_mem p₁.2)) gG
            have := P3.mul_mem h1 p₂.2
            rwa [← mul_assoc] at this
          · change ((gG * p.1 * p₁.1⁻¹ * gG⁻¹ * p₂.1).1) 5 = g (p.1.1 5)
            calc (gG * p.1 * p₁.1⁻¹ * gG⁻¹ * p₂.1).1 5
                = (gG * p.1 * p₁.1⁻¹ * gG⁻¹).1 (p₂.1.1 5) := rfl
              _ = (gG * p.1 * p₁.1⁻¹ * gG⁻¹).1 (g (p₁.1.1 5)) := by rw [hp₂]
              _ = g (p.1.1 5) := by simp [gG, Perm.mul_apply, Equiv.Perm.inv_def]
        let O3f : Finset (Fin 6) := Finset.univ.filter fun u => u ∈ O3
        have hsf : O3f.image g ⊆ O3f := fun z hz => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpres3 y (Finset.mem_filter.mp hy).2⟩
        have heqf := Finset.eq_of_subset_of_card_le hsf (by rw [Finset.card_image_of_injective _ g.injective])
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; exact hpres3 y hy
        · intro hz
          have hzf : z ∈ O3f.image g := by
            rw [heqf]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzf
          exact ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩
      · right; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hgu; exact hhit ⟨u, hu, hgu⟩
    -- Step A: `stab5` is transitive on `{0,1,2,3,4}` (else unique orbit of size 2 gives an invariant 2-regular graph → 2 triples or 6-cycle!).
    have hstab_trans : ∀ i j : Fin 5, ∃ g : stab5, g.1.1 ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩ := by
      let orb5 (i : Fin 5) : Finset (Fin 5) :=
        Finset.univ.filter fun j : Fin 5 => ∃ g : stab5, g.1.1 ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩
      have horb_ge2 : ∀ i : Fin 5, 2 ≤ (orb5 i).card := fun i => by
        obtain ⟨g, hg⟩ := hstab_no_fix ⟨i.val, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        have hgj : (g.1.1 ⟨i.val, by omega⟩).val < 5 := by
          have : g.1.1 ⟨i.val, by omega⟩ ≠ 5 := fun h => by
            have := congrArg Fin.val (g.1.1.injective (h.trans g.2.symm)); dsimp at this; omega
          omega
        let j : Fin 5 := ⟨(g.1.1 ⟨i.val, by omega⟩).val, hgj⟩
        have hij : i ≠ j := fun h => hg (by have := congrArg Fin.val h; dsimp [j] at this; exact Fin.ext this.symm)
        have hi : i ∈ orb5 i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩
        have hj : j ∈ orb5 i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, Fin.ext rfl⟩
        exact Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
      have horb_eq_or_disj : ∀ i j : Fin 5, orb5 i = orb5 j ∨ Disjoint (orb5 i) (orb5 j) := by
        intro i j
        by_cases hd : Disjoint (orb5 i) (orb5 j)
        · exact Or.inr hd
        · left; obtain ⟨k, hki, hkj⟩ := Finset.not_disjoint_iff.mp hd
          obtain ⟨g₁, hg₁⟩ := (Finset.mem_filter.mp hki).2
          obtain ⟨g₂, hg₂⟩ := (Finset.mem_filter.mp hkj).2
          ext u; simp only [orb5, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨g, hg⟩; refine ⟨g * g₁⁻¹ * g₂, ?_⟩
            change g.1.1 (g₁.1.1⁻¹ (g₂.1.1 ⟨j.val, by omega⟩)) = _
            rw [hg₂, ← hg₁, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hg]
          · rintro ⟨g, hg⟩; refine ⟨g * g₂⁻¹ * g₁, ?_⟩
            change g.1.1 (g₂.1.1⁻¹ (g₁.1.1 ⟨i.val, by omega⟩)) = _
            rw [hg₁, ← hg₂, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hg]
      -- If `orb5 0 ≠ univ`, there is a UNIQUE orbit of size 2!
      by_cases h0 : (orb5 0).card = 5
      · intro i j
        have hi : i ∈ orb5 0 := (Finset.eq_univ_of_card (orb5 0) (by simpa using h0)) ▸ Finset.mem_univ i
        have hj : j ∈ orb5 0 := (Finset.eq_univ_of_card (orb5 0) (by simpa using h0)) ▸ Finset.mem_univ j
        obtain ⟨g₁, hg₁⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨g₂, hg₂⟩ := (Finset.mem_filter.mp hj).2
        refine ⟨g₂ * g₁⁻¹, ?_⟩
        change g₂.1.1 (g₁.1.1⁻¹ ⟨i.val, by omega⟩) = _
        rw [← hg₁, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hg₂]
      · exfalso
        have hex_uniq2 : ∃ O₂ : Finset (Fin 5), (∃ i, O₂ = orb5 i) ∧ O₂.card = 2 ∧
            ∀ O' : Finset (Fin 5), (∃ j, O' = orb5 j) → O'.card = 2 → O' = O₂ := by
          have hlt5 : (orb5 0).card < 5 := by have := Finset.card_le_univ (orb5 0); simp at this; omega
          have hge2 := horb_ge2 0
          have hrem_ne : (Finset.univ \ orb5 0).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_sdiff, Finset.inter_univ]; simp; omega)
          obtain ⟨j₀, hj₀⟩ := hrem_ne
          have hdisj0 : Disjoint (orb5 0) (orb5 j₀) := (horb_eq_or_disj 0 j₀).resolve_left fun he =>
            (Finset.mem_sdiff.mp hj₀).2 (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩)
          have hsum_le : (orb5 0).card + (orb5 j₀).card ≤ 5 := by
            rw [← Finset.card_union_of_disjoint hdisj0]; simpa using Finset.card_le_univ (orb5 0 ∪ orb5 j₀)
          have hj₀_ge2 := horb_ge2 j₀
          have hsum_eq : (orb5 0).card + (orb5 j₀).card = 5 := by
            by_contra hne
            have hrem2_ne : (Finset.univ \ (orb5 0 ∪ orb5 j₀)).Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_union_of_disjoint hdisj0]; simp; omega)
            obtain ⟨k₀, hk₀⟩ := hrem2_ne
            have hk0_not : k₀ ∉ orb5 0 ∪ orb5 j₀ := (Finset.mem_sdiff.mp hk₀).2
            have hdk0 : Disjoint (orb5 k₀) (orb5 0) := (horb_eq_or_disj k₀ 0).resolve_left fun he =>
              hk0_not (Finset.mem_union_left _ (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩))
            have hdkj : Disjoint (orb5 k₀) (orb5 j₀) := (horb_eq_or_disj k₀ j₀).resolve_left fun he =>
              hk0_not (Finset.mem_union_right _ (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩))
            have hdku : Disjoint (orb5 k₀) (orb5 0 ∪ orb5 j₀) := Finset.disjoint_union_right.mpr ⟨hdk0, hdkj⟩
            have hle := Finset.card_le_univ ((orb5 k₀) ∪ (orb5 0 ∪ orb5 j₀))
            rw [Finset.card_union_of_disjoint hdku, Finset.card_union_of_disjoint hdisj0] at hle
            simp at hle; have := horb_ge2 k₀; omega
          have hcov : orb5 0 ∪ orb5 j₀ = Finset.univ := Finset.eq_univ_of_card _ (by
            rw [Finset.card_union_of_disjoint hdisj0, hsum_eq]; simp)
          have hpair : ((orb5 0).card = 2 ∧ (orb5 j₀).card = 3) ∨ ((orb5 0).card = 3 ∧ (orb5 j₀).card = 2) := by omega
          rcases hpair with ⟨c0, cj⟩ | ⟨c0, cj⟩
          · refine ⟨orb5 0, ⟨0, rfl⟩, c0, ?_⟩
            rintro _ ⟨k, rfl⟩ hk2
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ k) with hk0 | hkj
            · exact (horb_eq_or_disj k 0).resolve_right (fun hd => Finset.disjoint_left.mp hd
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩) hk0)
            · have heq := (horb_eq_or_disj k j₀).resolve_right (fun hd => Finset.disjoint_left.mp hd
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩) hkj)
              rw [heq, cj] at hk2; omega
          · refine ⟨orb5 j₀, ⟨j₀, rfl⟩, cj, ?_⟩
            rintro _ ⟨k, rfl⟩ hk2
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ k) with hk0 | hkj
            · have heq := (horb_eq_or_disj k 0).resolve_right (fun hd => Finset.disjoint_left.mp hd
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩) hk0)
              rw [heq, c0] at hk2; omega
            · exact (horb_eq_or_disj k j₀).resolve_right (fun hd => Finset.disjoint_left.mp hd
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩) hkj)
        obtain ⟨O₂, ⟨i₂, hi₂⟩, hO₂_card, hO₂_uniq⟩ := hex_uniq2
        let O₂' : Finset (Fin 6) := O₂.image fun i => ⟨i.val, by omega⟩
        have hO₂'_card : O₂'.card = 2 := by
          dsimp only [O₂']
          rw [Finset.card_image_of_injective O₂ (f := fun i : Fin 5 => (⟨i.val, by omega⟩ : Fin 6)) (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)), hO₂_card]
        have hO₂'_inv : ∀ s : stab5, ∀ u ∈ O₂', s.1.1 u ∈ O₂' := by
          intro s u hu
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
          have hlt : (s.1.1 ⟨a.val, by omega⟩).val < 5 := by
            have : s.1.1 ⟨a.val, by omega⟩ ≠ 5 := fun he => by
              have h := congrArg Fin.val (s.1.1.injective (he.trans s.2.symm))
              change a.val = 5 at h; omega
            omega
          let b : Fin 5 := ⟨(s.1.1 ⟨a.val, by omega⟩).val, hlt⟩
          have ha' : a ∈ orb5 i₂ := hi₂ ▸ ha
          obtain ⟨t, ht⟩ := (Finset.mem_filter.mp ha').2
          have hb' : b ∈ orb5 i₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s * t, by
            change s.1.1 (t.1.1 ⟨i₂.val, by omega⟩) = _; rw [ht]⟩
          exact Finset.mem_image.mpr ⟨b, hi₂.symm ▸ hb', Fin.ext rfl⟩
        -- Build the `G`-invariant simple undirected graph `adj x y ↔ ∃ g ∈ G, g 5 = x ∧ g⁻¹ y ∈ O₂'`!
        let adj (x y : Fin 6) : Prop := ∃ g ∈ G, g 5 = x ∧ g⁻¹ y ∈ O₂'
        have hadj_iff : ∀ g ∈ G, ∀ y : Fin 6, adj (g 5) y ↔ g⁻¹ y ∈ O₂' := by
          intro g hg y; constructor
          · rintro ⟨h, hh, h5, hy⟩
            let s : stab5 := ⟨⟨g⁻¹ * h, G.mul_mem (G.inv_mem hg) hh⟩, by
              change g⁻¹ (h 5) = 5; rw [h5, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
            have := hO₂'_inv s (h⁻¹ y) hy
            simpa [s, Perm.mul_apply, Equiv.Perm.inv_def] using this
          · intro hy; exact ⟨g, hg, rfl, hy⟩
        have hadj_pres : ∀ g ∈ G, ∀ x y, adj x y → adj (g x) (g y) := by
          rintro g hg x y ⟨h, hh, hhx, hhy⟩
          exact ⟨g * h, G.mul_mem hg hh, by change g (h 5) = g x; rw [hhx],
            by simpa [mul_inv_rev, Perm.mul_apply, Equiv.Perm.inv_def] using hhy⟩
        have hadj_irr : ∀ x, ¬ adj x x := fun x ⟨g, _, hgx, hxx⟩ => by
          rw [← hgx, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hxx
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxx
          have := congrArg Fin.val ha; dsimp at this; omega
        have hdeg2 : ∀ x : Fin 6, (Finset.univ.filter fun y : Fin 6 => adj x y).card = 2 := fun x => by
          obtain ⟨g, hg, hgx⟩ := hprim.1 5 x
          have hset : (Finset.univ.filter fun y : Fin 6 => adj x y) = O₂'.image g := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            rw [← hgx, hadj_iff g hg y]
            exact ⟨fun hy => ⟨g⁻¹ y, hy, by simp [Equiv.Perm.inv_def]⟩,
              fun ⟨u, hu, he⟩ => by rw [← he]; simpa [Equiv.Perm.inv_def] using hu⟩
          rw [hset, Finset.card_image_of_injective _ g.injective, hO₂'_card]
        -- Symmetry: `inN = {i : Fin 5 | adj i 5}` is a single `stab5`-orbit of size 2, hence equals `O₂`!
        let inN : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 => adj ⟨i.val, by omega⟩ 5
        have hinN_card : inN.card = 2 := by
          let pairs : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun p => adj p.1 p.2
          have hc1 : pairs.card = 12 := by
            have hsum : pairs.card = ∑ x : Fin 6, (Finset.univ.filter fun y : Fin 6 => adj x y).card := by
              rw [← Finset.card_sigma]
              refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => by simpa [pairs] using hp)
                (fun _ _ _ _ h => Prod.ext (by simpa using congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h))
                (fun ⟨x, y⟩ h => ⟨(x, y), by simpa [pairs] using h, rfl⟩)
            simp [hsum, hdeg2]
          have hc2 : pairs.card = 6 * inN.card := by
            have hsum : pairs.card = ∑ y : Fin 6, (Finset.univ.filter fun x : Fin 6 => adj x y).card := by
              rw [← Finset.card_sigma]
              refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) (fun p hp => by simpa [pairs] using hp)
                (fun _ _ _ _ h => Prod.ext (by simpa using congrArg Sigma.snd h) (by simpa using congrArg Sigma.fst h))
                (fun ⟨y, x⟩ h => ⟨(x, y), by simpa [pairs] using h, rfl⟩)
            have hdeg_in : ∀ y : Fin 6, (Finset.univ.filter fun x : Fin 6 => adj x y).card = inN.card := fun y => by
              obtain ⟨g, hg, hgy⟩ := hprim.1 5 y
              have hset : (Finset.univ.filter fun x : Fin 6 => adj x y) = (inN.image fun i : Fin 5 => (⟨i.val, by omega⟩ : Fin 6)).image g := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, inN]
                constructor
                · intro hxy
                  have hne : g⁻¹ x ≠ 5 := fun h5 => by
                    have : x = y := by have := congrArg g h5; simpa [Equiv.Perm.inv_def, hgy] using this
                    exact hadj_irr y (this ▸ hxy)
                  refine ⟨g⁻¹ x, ⟨⟨(g⁻¹ x).val, by omega⟩, ?_, Fin.ext rfl⟩, by simp [Equiv.Perm.inv_def]⟩
                  have := hadj_pres g⁻¹ (G.inv_mem hg) x y hxy
                  have hg5 : g⁻¹ y = 5 := by rw [← hgy, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
                  rwa [hg5] at this
                · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
                  have := hadj_pres g hg ⟨i.val, by omega⟩ 5 hi
                  rwa [hgy] at this
              rw [hset, Finset.card_image_of_injective _ g.injective,
                Finset.card_image_of_injective inN (f := fun i : Fin 5 => (⟨i.val, by omega⟩ : Fin 6)) (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
            simp [hsum, hdeg_in]
          omega
        have hinN_eq : inN = O₂ := by
          have hinv : ∀ s : stab5, ∀ i ∈ inN, (⟨(s.1.1 ⟨i.val, by omega⟩).val, by
              have : s.1.1 ⟨i.val, by omega⟩ ≠ 5 := fun he => by
                have := congrArg Fin.val (s.1.1.injective (he.trans s.2.symm)); dsimp at this; omega
              omega⟩ : Fin 5) ∈ inN := fun s i hi => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have := hadj_pres s.1.1 s.1.2 ⟨i.val, by omega⟩ 5 (Finset.mem_filter.mp hi).2
            rwa [s.2] at this
          obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hinN_card]; decide)
          have hsub : orb5 k ⊆ inN := fun j hj => by
            obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hj).2
            have := hinv s k hk
            convert this using 1; exact Fin.ext (by simpa using congrArg Fin.val hs.symm)
          have hk_ge := horb_ge2 k
          have heq : orb5 k = inN := Finset.eq_of_subset_of_card_le hsub (by omega)
          exact heq.symm.trans (hO₂_uniq (orb5 k) ⟨k, rfl⟩ (by rw [heq, hinN_card]))
        have hadj_symm : ∀ x y, adj x y → adj y x := fun x y hxy => by
          obtain ⟨g, hg, hgy⟩ := hprim.1 5 y
          have h1 : adj (g⁻¹ x) 5 := by
            have := hadj_pres g⁻¹ (G.inv_mem hg) x y hxy
            have hg5 : g⁻¹ y = 5 := by rw [← hgy, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            rwa [hg5] at this
          have hne : g⁻¹ x ≠ 5 := fun h5 => hadj_irr 5 (h5 ▸ h1)
          have hi : (⟨(g⁻¹ x).val, by omega⟩ : Fin 5) ∈ inN :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          rw [hinN_eq] at hi
          have ho : g⁻¹ x ∈ O₂' := Finset.mem_image.mpr ⟨⟨(g⁻¹ x).val, by omega⟩, hi, Fin.ext rfl⟩
          exact (hadj_iff g hg x).mpr ho |> fun h => by rwa [hgy] at h
        -- Helper: ANY `G`-invariant nontrivial proper block contradicts primitivity!
        have hno_block : ∀ (B : Set (Fin 6)), B.Nontrivial → B ≠ Set.univ →
            (∀ g ∈ G, g '' B = B ∨ Disjoint (g '' B) B) → False := fun B hnt hne hblk => by
          obtain ⟨g, hg, hnot⟩ := hprim.2 B hnt hne; exact hnot (hblk g hg)
        -- A simple 2-regular graph on `Fin 6` has an Aut-invariant partition into 2 triangles OR 3 opposite pairs!
        obtain ⟨u1, u2, hu12, hu_eq⟩ := Finset.card_eq_two.mp (hdeg2 5)
        have h5u1 : adj 5 u1 := (Finset.mem_filter.mp (by rw [hu_eq]; simp : u1 ∈ Finset.univ.filter fun y => adj 5 y)).2
        have h5u2 : adj 5 u2 := (Finset.mem_filter.mp (by rw [hu_eq]; simp : u2 ∈ Finset.univ.filter fun y => adj 5 y)).2
        have hnb_5 : ∀ y, adj 5 y ↔ y = u1 ∨ y = u2 := fun y => by
          have := Finset.ext_iff.mp hu_eq y; simpa using this
        have h5_ne1 : (5 : Fin 6) ≠ u1 := fun h => hadj_irr 5 (h ▸ h5u1)
        have h5_ne2 : (5 : Fin 6) ≠ u2 := fun h => hadj_irr 5 (h ▸ h5u2)
        by_cases htri : adj u1 u2
        · -- `T = {5, u1, u2}` is a `K_3` connected component, hence a `G`-invariant block of size 3!
          let T : Set (Fin 6) := {x | x = 5 ∨ adj 5 x}
          have hT_eq : ∀ x, x ∈ T ↔ x = 5 ∨ x = u1 ∨ x = u2 := fun x => by
            simp only [T, Set.mem_ofPred_eq, hnb_5]
          have hT_cl : ∀ x ∈ T, ∀ y, adj x y → y ∈ T := by
            intro x hx y hxy
            rcases (hT_eq x).mp hx with hx5 | hxu1 | hxu2
            · exact Or.inr (hx5 ▸ hxy)
            · have hsub : ({5, u2} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun z => adj u1 z) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hz with rfl | rfl
                · exact hadj_symm _ _ h5u1
                · exact htri
              have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hdeg2 u1]; simp [h5_ne2])
              have : y ∈ ({5, u2} : Finset (Fin 6)) := heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu1 ▸ hxy⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact (hT_eq y).mpr (this.elim Or.inl (fun h => Or.inr (Or.inr h)))
            · have hsub : ({5, u1} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun z => adj u2 z) := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hz with rfl | rfl
                · exact hadj_symm _ _ h5u2
                · exact hadj_symm _ _ htri
              have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hdeg2 u2]; simp [h5_ne1])
              have : y ∈ ({5, u1} : Finset (Fin 6)) := heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu2 ▸ hxy⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact (hT_eq y).mpr (this.elim Or.inl (fun h => Or.inr (Or.inl h)))
          have hT_comp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → adj x y := by
            intro x hx y hy hxy
            rcases (hT_eq x).mp hx with rfl | rfl | rfl <;>
            rcases (hT_eq y).mp hy with rfl | rfl | rfl <;>
              first | exact absurd rfl hxy | exact h5u1 | exact h5u2
                    | exact hadj_symm _ _ h5u1 | exact hadj_symm _ _ h5u2
                    | exact htri | exact hadj_symm _ _ htri
          exact hno_block T ⟨5, Or.inl rfl, u1, Or.inr h5u1, h5_ne1⟩
            (fun hu => by
              have hcard : ({5, u1, u2} : Finset (Fin 6)).card = 6 := by
                have : ({5, u1, u2} : Finset (Fin 6)) = Finset.univ := by
                  ext x; simp; exact (hT_eq x).mp (hu ▸ Set.mem_univ x)
                rw [this]; simp
              have hle3 : ({5, u1, u2} : Finset (Fin 6)).card ≤ 3 := Finset.card_le_three
              omega)
            (fun g hg => by
              by_cases hhit : ∃ x ∈ T, g x ∈ T
              · left
                obtain ⟨x₀, hx₀, hgx₀⟩ := hhit
                have hpresT : ∀ x ∈ T, g x ∈ T := fun x hx => by
                  by_cases he : x = x₀
                  · exact he ▸ hgx₀
                  · exact hT_cl (g x₀) hgx₀ (g x) (hadj_pres g hg x₀ x (hT_comp x₀ hx₀ x hx (Ne.symm he)))
                let Tf : Finset (Fin 6) := {5, u1, u2}
                have hsf : Tf.image g ⊆ Tf := fun z hz => by
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
                  have := hpresT y ((hT_eq y).mpr (by simpa [Tf] using hy))
                  simpa [Tf] using (hT_eq (g y)).mp this
                have heqf := Finset.eq_of_subset_of_card_le hsf (by rw [Finset.card_image_of_injective _ g.injective])
                ext z; constructor
                · rintro ⟨y, hy, rfl⟩; exact hpresT y hy
                · intro hz
                  have hzf : z ∈ Tf.image g := by rw [heqf]; simpa [Tf] using (hT_eq z).mp hz
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzf
                  exact ⟨y, (hT_eq y).mpr (by simpa [Tf] using hy), rfl⟩
              · right; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hgx; exact hhit ⟨x, hx, hgx⟩)
        · -- `¬ adj u1 u2`: the graph is a 6-cycle! The relation `opp x y := x ≠ y ∧ ¬ adj x y ∧ ¬ ∃ z, adj x z ∧ adj z y` defines 3 opposite pairs!
          -- Show `B := {5} ∪ {y | opp 5 y}` has size 2 and is a `G`-invariant block!
          let opp (x y : Fin 6) : Prop := x ≠ y ∧ ¬ adj x y ∧ ∀ z : Fin 6, ¬ (adj x z ∧ adj z y)
          have hrem3 : (Finset.univ \ ({5, u1, u2} : Finset (Fin 6))).card = 3 := by
            rw [Finset.card_sdiff, Finset.inter_univ]
            have h3 : ({5, u1, u2} : Finset (Fin 6)).card = 3 := by simp [h5_ne1, h5_ne2, hu12]
            rw [h3]; simp
          -- Unique second neighbor `w1` of `u1` and `w2` of `u2` in `R = univ \ {5, u1, u2}`.
          let R : Finset (Fin 6) := Finset.univ \ {5, u1, u2}
          have hex_w1 : ∃ w1 ∈ R, adj u1 w1 ∧ ∀ y, adj u1 y ↔ y = 5 ∨ y = w1 := by
            have h5_in : 5 ∈ Finset.univ.filter (fun y => adj u1 y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_symm _ _ h5u1⟩
            have hc : ((Finset.univ.filter fun y => adj u1 y).erase 5).card = 1 := by
              rw [Finset.card_erase_of_mem h5_in, hdeg2 u1]
            obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp hc
            have hw1_adj : adj u1 w1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hw1_eq ▸ Finset.mem_singleton_self w1))).2
            have hw1_ne5 : w1 ≠ 5 := (Finset.ne_of_mem_erase (hw1_eq ▸ Finset.mem_singleton_self w1))
            have hw1_R : w1 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl)
              · exact hw1_ne5 rfl
              · exact hadj_irr _ hw1_adj
              · exact htri hw1_adj⟩
            refine ⟨w1, hw1_R, hw1_adj, fun y => ?_⟩
            constructor
            · intro hy; by_cases hy5 : y = 5
              · exact Or.inl hy5
              · right; have : y ∈ (Finset.univ.filter fun z => adj u1 z).erase 5 :=
                  Finset.mem_erase.mpr ⟨hy5, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
                rwa [hw1_eq, Finset.mem_singleton] at this
            · rintro (rfl | rfl)
              · exact hadj_symm _ _ h5u1
              · exact hw1_adj
          have hex_w2 : ∃ w2 ∈ R, adj u2 w2 ∧ ∀ y, adj u2 y ↔ y = 5 ∨ y = w2 := by
            have h5_in : 5 ∈ Finset.univ.filter (fun y => adj u2 y) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_symm _ _ h5u2⟩
            have hc : ((Finset.univ.filter fun y => adj u2 y).erase 5).card = 1 := by
              rw [Finset.card_erase_of_mem h5_in, hdeg2 u2]
            obtain ⟨w2, hw2_eq⟩ := Finset.card_eq_one.mp hc
            have hw2_adj : adj u2 w2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hw2_eq ▸ Finset.mem_singleton_self w2))).2
            have hw2_ne5 : w2 ≠ 5 := (Finset.ne_of_mem_erase (hw2_eq ▸ Finset.mem_singleton_self w2))
            have hw2_R : w2 ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl)
              · exact hw2_ne5 rfl
              · exact htri (hadj_symm _ _ hw2_adj)
              · exact hadj_irr _ hw2_adj⟩
            refine ⟨w2, hw2_R, hw2_adj, fun y => ?_⟩
            constructor
            · intro hy; by_cases hy5 : y = 5
              · exact Or.inl hy5
              · right; have : y ∈ (Finset.univ.filter fun z => adj u2 z).erase 5 :=
                  Finset.mem_erase.mpr ⟨hy5, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
                rwa [hw2_eq, Finset.mem_singleton] at this
            · rintro (rfl | rfl)
              · exact hadj_symm _ _ h5u2
              · exact hw2_adj
          obtain ⟨w1, hw1R, hw1_adj, hnb_u1⟩ := hex_w1
          obtain ⟨w2, hw2R, hw2_adj, hnb_u2⟩ := hex_w2
          have hw12 : w1 ≠ w2 := fun he => by
            subst he
            have hrem2 : (R.erase w1).card = 2 := by rw [Finset.card_erase_of_mem hw1R, hrem3]
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (R.erase w1).card)
            have haR := Finset.mem_of_mem_erase ha
            have haw : a ≠ w1 := Finset.ne_of_mem_erase ha
            have hsub : (Finset.univ.filter fun y => adj a y) ⊆ (R.erase w1).erase a := by
              intro y hy; have hay := (Finset.mem_filter.mp hy).2
              refine Finset.mem_erase.mpr ⟨fun h => hadj_irr a (h ▸ hay),
                Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
              · intro hyw
                have hsubw : ({u1, u2} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun z => adj w1 z) := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rcases hz with rfl | rfl
                  · exact hadj_symm _ _ hw1_adj
                  · exact hadj_symm _ _ hw2_adj
                have heqw := Finset.eq_of_subset_of_card_le hsubw (by rw [hdeg2 w1]; simp [hu12])
                have : a ∈ ({u1, u2} : Finset (Fin 6)) := heqw.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_symm _ _ (hyw ▸ hay)⟩
                exact (Finset.mem_sdiff.mp haR).2 (by simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto)
              · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl)
                · exact (Finset.mem_sdiff.mp haR).2 (by
                    have := (hnb_5 a).mp (hadj_symm _ _ hay); simp [this])
                · exact (Finset.mem_sdiff.mp haR).2 (by
                    have := (hnb_u1 a).mp (hadj_symm _ _ hay)
                    exact this.elim (fun h => by simp [h]) (fun h => absurd h haw))
                · exact (Finset.mem_sdiff.mp haR).2 (by
                    have := (hnb_u2 a).mp (hadj_symm _ _ hay)
                    exact this.elim (fun h => by simp [h]) (fun h => absurd h haw))
            have hle1 : (Finset.univ.filter fun y => adj a y).card ≤ 1 := by
              have := Finset.card_le_card hsub
              rwa [Finset.card_erase_of_mem ha, hrem2] at this
            rw [hdeg2 a] at hle1; omega
          -- The 6th vertex `z` is the unique element of `R \ {w1, w2}`!
          have hz_card : (R \ ({w1, w2} : Finset (Fin 6))).card = 1 := by
            have hsubw : ({w1, w2} : Finset (Fin 6)) ⊆ R := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              exact hx.elim (fun h => h ▸ hw1R) (fun h => h ▸ hw2R)
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubw, hrem3]
            simp [hw12]
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hz_card
          have hzR : z ∈ R := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
          have hz_ne : z ≠ w1 ∧ z ≠ w2 := by
            have := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2
            simp at this; exact this
          have h5_opp : ∀ y, opp 5 y ↔ y = z := fun y => by
            constructor
            · rintro ⟨hy5, hny, hno2⟩
              have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl)
                · exact hy5 rfl
                · exact hny h5u1
                · exact hny h5u2⟩
              have hyw1 : y ≠ w1 := fun h => hno2 u1 ⟨h5u1, h ▸ hw1_adj⟩
              have hyw2 : y ≠ w2 := fun h => hno2 u2 ⟨h5u2, h ▸ hw2_adj⟩
              have : y ∈ R \ ({w1, w2} : Finset (Fin 6)) := Finset.mem_sdiff.mpr ⟨hyR, by simp [hyw1, hyw2]⟩
              rwa [hz_eq, Finset.mem_singleton] at this
            · intro hy; subst hy
              have hz_not : y ∉ ({5, u1, u2} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hzR).2
              refine ⟨fun h => hz_not (by simp [h]), fun h => hz_not (by
                have := (hnb_5 y).mp h; simp [this]), fun v ⟨h5v, hvy⟩ => ?_⟩
              rcases (hnb_5 v).mp h5v with rfl | rfl
              · exact ((hnb_u1 y).mp hvy).elim (fun h => hz_not (by simp [h])) (fun h => hz_ne.1 h)
              · exact ((hnb_u2 y).mp hvy).elim (fun h => hz_not (by simp [h])) (fun h => hz_ne.2 h)
          have hB_opp : ∀ (x y : Fin 6), opp x y → opp y x := fun x y ⟨hne, hna, hno2⟩ =>
            ⟨hne.symm, fun h => hna (hadj_symm _ _ h), fun v ⟨hyv, hvx⟩ => hno2 v ⟨hadj_symm _ _ hvx, hadj_symm _ _ hyv⟩⟩
          have hB_pres : ∀ g ∈ G, ∀ x y, opp x y ↔ opp (g x) (g y) := fun g hg x y => by
            constructor
            · rintro ⟨hne, hna, hno2⟩
              refine ⟨fun h => hne (g.injective h), fun h => hna (by
                have := hadj_pres g⁻¹ (G.inv_mem hg) _ _ h; simpa [Equiv.Perm.inv_def] using this),
                fun v ⟨h1, h2⟩ => hno2 (g⁻¹ v) ⟨by
                  have := hadj_pres g⁻¹ (G.inv_mem hg) _ _ h1; simpa [Equiv.Perm.inv_def] using this,
                  by have := hadj_pres g⁻¹ (G.inv_mem hg) _ _ h2; simpa [Equiv.Perm.inv_def] using this⟩⟩
            · rintro ⟨hne, hna, hno2⟩
              refine ⟨fun h => hne (congrArg g h), fun h => hna (hadj_pres g hg x y h),
                fun v ⟨h1, h2⟩ => hno2 (g v) ⟨hadj_pres g hg x v h1, hadj_pres g hg v y h2⟩⟩
          have hB_uniq : ∀ x y1 y2, opp x y1 → opp x y2 → y1 = y2 := fun x y1 y2 h1 h2 => by
            obtain ⟨g, hg, hgx⟩ := hprim.1 5 x
            have h1' : opp 5 (g⁻¹ y1) := (hB_pres g hg 5 (g⁻¹ y1)).mpr (by simpa [hgx, Equiv.Perm.inv_def] using h1)
            have h2' : opp 5 (g⁻¹ y2) := (hB_pres g hg 5 (g⁻¹ y2)).mpr (by simpa [hgx, Equiv.Perm.inv_def] using h2)
            exact g⁻¹.injective (((h5_opp _).mp h1').trans ((h5_opp _).mp h2').symm)
          let Pset : Set (Fin 6) := {5, z}
          have h5z : (5 : Fin 6) ≠ z := ((h5_opp z).mpr rfl).1
          exact hno_block Pset ⟨5, by simp [Pset], z, by simp [Pset], h5z⟩
            (fun hu => by
              have : ({5, z} : Finset (Fin 6)).card = 6 := by
                have : ({5, z} : Finset (Fin 6)) = Finset.univ := by ext x; simp; exact (Set.ext_iff.mp hu x).mpr (Set.mem_univ x)
                rw [this]; simp
              have hle2 : ({5, z} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
              omega)
            (fun g hg => by
              have h5z_opp : opp 5 z := (h5_opp z).mpr rfl
              by_cases hhit : ∃ x ∈ Pset, g x ∈ Pset
              · left
                obtain ⟨x, hx, hgx⟩ := hhit
                simp only [Pset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hgx
                have hg_opp : opp (g 5) (g z) := (hB_pres g hg 5 z).mp h5z_opp
                rcases hx with hx5 | hxz <;> rcases hgx with h | h
                · rw [hx5] at h; have hgz : g z = z := hB_uniq 5 (g z) z (h ▸ hg_opp) h5z_opp
                  ext y; simp only [Pset, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
                  exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha.elim (fun ha => Or.inl (ha ▸ h)) (fun ha => Or.inr (ha ▸ hgz)),
                    fun hy => hy.elim (fun hy => ⟨5, Or.inl rfl, h.trans hy.symm⟩) (fun hy => ⟨z, Or.inr rfl, hgz.trans hy.symm⟩)⟩
                · rw [hx5] at h; have hgz : g z = 5 := hB_uniq z (g z) 5 (h ▸ hg_opp) (hB_opp 5 z h5z_opp)
                  ext y; simp only [Pset, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
                  exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha.elim (fun ha => Or.inr (ha ▸ h)) (fun ha => Or.inl (ha ▸ hgz)),
                    fun hy => hy.elim (fun hy => ⟨z, Or.inr rfl, hgz.trans hy.symm⟩) (fun hy => ⟨5, Or.inl rfl, h.trans hy.symm⟩)⟩
                · rw [hxz] at h; have hg5 : g 5 = z := hB_uniq 5 (g 5) z (hB_opp _ _ (h ▸ hg_opp)) h5z_opp
                  ext y; simp only [Pset, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
                  exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha.elim (fun ha => Or.inr (ha ▸ hg5)) (fun ha => Or.inl (ha ▸ h)),
                    fun hy => hy.elim (fun hy => ⟨z, Or.inr rfl, h.trans hy.symm⟩) (fun hy => ⟨5, Or.inl rfl, hg5.trans hy.symm⟩)⟩
                · rw [hxz] at h; have hg5 : g 5 = 5 := hB_uniq z (g 5) 5 (hB_opp _ _ (h ▸ hg_opp)) (hB_opp 5 z h5z_opp)
                  ext y; simp only [Pset, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
                  exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha.elim (fun ha => Or.inl (ha ▸ hg5)) (fun ha => Or.inr (ha ▸ h)),
                    fun hy => hy.elim (fun hy => ⟨5, Or.inl rfl, hg5.trans hy.symm⟩) (fun hy => ⟨z, Or.inr rfl, h.trans hy.symm⟩)⟩
              · right; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hgx; exact hhit ⟨x, hx, hgx⟩)
    -- Step B: `5 ∣ |stab5|`, unique Sylow 5-subgroup `P₅` (since `n₅ ∣ 8` and `n₅ ≡ 1 mod 5`)!
    have h5_dvd_stab : 5 ∣ Fintype.card stab5 := by
      let stab50 : Subgroup stab5 :=
        { carrier := {g : stab5 | g.1.1 0 = 0}
          mul_mem' := fun {a b} ha hb => by change a.1.1 (b.1.1 0) = 0; rw [hb, ha]
          one_mem' := rfl
          inv_mem' := fun {a} ha => by change a.1.1⁻¹ 0 = 0; exact a.1.1.symm_apply_eq.mpr ha.symm }
      have hidx : stab50.index = 5 := by
        let φ : stab5 ⧸ stab50 → Fin 5 := Quotient.lift (fun g => ⟨(g.1.1 0).val, by
            have : g.1.1 0 ≠ 5 := fun h => by
              have := congrArg Fin.val (g.1.1.injective (h.trans g.2.symm)); dsimp at this; omega
            omega⟩)
          fun a b hab => by
            apply Fin.ext
            have hmem : a⁻¹ * b ∈ stab50 := QuotientGroup.leftRel_apply.mp hab
            change a.1.1⁻¹ (b.1.1 0) = 0 at hmem
            have := congrArg a.1.1 hmem
            simpa [Equiv.Perm.inv_def] using congrArg Fin.val this.symm
        have hbij : Function.Bijective φ := ⟨fun q₁ q₂ h =>
          Quotient.inductionOn₂ q₁ q₂ (fun a b hab => Quotient.sound (QuotientGroup.leftRel_apply.mpr (by
            show a.1.1⁻¹ (b.1.1 0) = 0
            have : a.1.1 0 = b.1.1 0 := Fin.ext (by simpa [φ] using congrArg Fin.val hab)
            rw [← this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]))) h,
          fun j => by
            obtain ⟨g, hg⟩ := hstab_trans 0 j
            exact ⟨Quotient.mk _ g, Fin.ext (by simpa [φ] using congrArg Fin.val hg)⟩⟩
        simpa [Subgroup.index_eq_card] using Fintype.card_of_bijective hbij
      have := Subgroup.card_mul_index stab50; rw [hidx] at this
      exact ⟨Fintype.card stab50, by simpa only [Nat.card_eq_fintype_card] using this.symm.trans (mul_comm _ 5)⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let syl5 : Sylow 5 stab5 := Classical.arbitrary (Sylow 5 stab5)
    let P5 : Subgroup stab5 := syl5.toSubgroup
    have hP5_card : Fintype.card P5 = 5 := by
      have hnot25 : ¬ 25 ∣ Fintype.card stab5 := fun h25 =>
        absurd (dvd_trans h25 hstab_dvd40) (by decide)
      have hpow := syl5.card_eq_multiplicity
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hpow
      have hne0 : Fintype.card stab5 ≠ 0 := Fintype.card_ne_zero
      have hge1 : 1 ≤ (Fintype.card stab5).factorization 5 :=
        (Nat.Prime.dvd_iff_one_le_factorization (by decide) hne0).mp h5_dvd_stab
      have hle1 : (Fintype.card stab5).factorization 5 ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hnot25 (by
          have hd : 5 ^ 2 ∣ Fintype.card stab5 := dvd_trans (Nat.pow_dvd_pow 5 (by omega : 2 ≤ _))
            (Nat.ordProj_dvd _ 5)
          simpa using hd)
      have heq1 : (Fintype.card stab5).factorization 5 = 1 := by omega
      rw [heq1, pow_one] at hpow; exact hpow
    -- Uniqueness of Sylow 5-subgroup: `n₅ ∣ |stab5|/5 ∣ 8` and `n₅ ≡ 1 [MOD 5]` ⇒ `n₅ = 1`!
    have hP5_norm : P5.Normal := by
      have hcard_syl : Fintype.card (Sylow 5 stab5) = 1 := by
        have hmod := card_sylow_modEq_one 5 stab5
        have hdvd_idx : Fintype.card (Sylow 5 stab5) ∣ syl5.index := by
          simpa [Nat.card_eq_fintype_card] using syl5.card_dvd_index
        have hidx_dvd8 : syl5.index ∣ 8 := by
          have hmul := Subgroup.card_mul_index P5
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hP5_card] at hmul
          obtain ⟨c, hc⟩ := hstab_dvd40
          have hc' : P5.index = syl5.index := rfl
          rw [hc'] at hmul
          exact ⟨c, by
            rw [← hmul] at hc
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by linarith)⟩
        have hdvd8 : Fintype.card (Sylow 5 stab5) ∣ 8 := dvd_trans hdvd_idx hidx_dvd8
        have hle8 := Nat.le_of_dvd (by decide) hdvd8
        have hpos := Fintype.card_pos (α := Sylow 5 stab5)
        have hmod' : Fintype.card (Sylow 5 stab5) % 5 = 1 := by
          simpa [Nat.card_eq_fintype_card, Nat.ModEq] using hmod
        have hcases : Fintype.card (Sylow 5 stab5) = 1 ∨ Fintype.card (Sylow 5 stab5) = 6 := by omega
        rcases hcases with h1 | h6
        · exact h1
        · rw [h6] at hdvd8; exact absurd hdvd8 (by decide)
      have : Subsingleton (Sylow 5 stab5) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard_syl)
      exact Sylow.normal_of_subsingleton syl5
    -- Generator `v0` of `P5`: order 5 fixing 5, so a 5-cycle on `{0,1,2,3,4}`!
    obtain ⟨⟨v0, hv0_P5⟩, hv0_ord⟩ := exists_prime_orderOf_dvd_card 5 (by rw [hP5_card])
    have hord_v0 : orderOf v0.1.1 = 5 := by
      have h1 := Subgroup.orderOf_coe (⟨v0, hv0_P5⟩ : P5)
      have h2 := Subgroup.orderOf_coe v0
      have h3 := Subgroup.orderOf_coe v0.1
      exact h3.trans (h2.trans (h1.trans hv0_ord))
    have hv0_pow5 : v0.1.1 ^ 5 = 1 := by rw [← hord_v0, pow_orderOf_eq_one]
    have hv0_ne1 : v0.1.1 ≠ 1 := fun h => by rw [h, orderOf_one] at hord_v0; omega
    -- Relabel `Fin 6` via `e1 : Fin 6 ≃ Fin 6` fixing `5` so `e1.permCongr v0 = pglV`!
    have hv0_orb : ∀ i j : Fin 5, i ≠ j → (v0.1.1 ^ i.val) 0 ≠ (v0.1.1 ^ j.val) 0 := by
      intro i j hij heq
      have hno_fix : ∀ x : Fin 6, x ≠ 5 → v0.1.1 x ≠ x := fun x hx hfx => by
        obtain ⟨y, hy⟩ : ∃ y : Fin 6, v0.1.1 y ≠ y := by by_contra h; push Not at h; exact hv0_ne1 (Equiv.ext h)
        have hlt_x : x.val < 5 := by omega
        have hlt_y : y.val < 5 := by
          have : y ≠ 5 := fun h => hy (h ▸ v0.2); omega
        obtain ⟨t, ht⟩ := hstab_trans ⟨y.val, hlt_y⟩ ⟨x.val, hlt_x⟩
        have hconj_P5 : t * v0 * t⁻¹ ∈ P5 := hP5_norm.conj_mem v0 hv0_P5 t
        have hpow_ex : ∃ c : Fin 5, t * v0 * t⁻¹ = v0 ^ c.val := by
          have hinj : Function.Injective (fun c : Fin 5 => (⟨v0, hv0_P5⟩ : P5) ^ c.val) := fun a b hab => by
            dsimp only at hab; apply Fin.ext; by_contra hne
            wlog hlt : a.val < b.val generalizing a b
            · exact this b a hab.symm (Ne.symm hne) (by omega)
            have hp : v0.1.1 ^ (b.val - a.val) = 1 := by
              have h1 : v0.1.1 ^ a.val = v0.1.1 ^ b.val := by simpa [Subgroup.coe_pow] using congrArg (fun u : P5 => u.1.1.1) hab
              have h2 := congrArg (· * (v0.1.1 ^ a.val)⁻¹) h1
              rw [mul_inv_cancel, show b.val = (b.val - a.val) + a.val by omega, pow_add, mul_assoc, mul_inv_cancel, mul_one] at h2
              exact h2.symm
            have hd := orderOf_dvd_of_pow_eq_one hp; rw [hord_v0] at hd
            have := Nat.le_of_dvd (by omega) hd; omega
          have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hP5_card]⟩).2
          obtain ⟨c, hc⟩ := hsurj ⟨t * v0 * t⁻¹, hconj_P5⟩
          exact ⟨c, congrArg Subtype.val hc.symm⟩
        obtain ⟨c, hc⟩ := hpow_ex
        have hc_ne0 : c.val ≠ 0 := fun hc0 => by
          rw [hc0, pow_zero] at hc
          have : v0.1.1 = 1 := by
            have := congrArg (fun u : stab5 => (t⁻¹ * u * t).1.1) hc
            dsimp at this; simpa [mul_assoc] using this
          exact hv0_ne1 this
        -- Cleaner: directly use `t⁻¹ * v0 * t = v0 ^ c` fixes `y` ⇒ `v0 ^ (c * k) y = y` ⇒ `v0 y = y`!
        have hpow_fix : ∀ n, (v0.1.1 ^ n) y = y → n % 5 = 0 := fun n hn => by
          by_contra hmod
          have hcop : Nat.Coprime n 5 := (Nat.prime_five.coprime_iff_not_dvd).mpr (fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)) |>.symm
          have := Nat.gcd_eq_gcd_ab n 5
          rw [hcop.gcd_eq_one] at this
          have hinv_z : ∀ k : ℤ, (v0.1.1 ^ (n : ℤ)) y = y := fun _ => by simpa using hn
          have h1 : v0.1.1 y = y := by
            have hbez : ∃ a : ℕ, (a * n) % 5 = 1 := by
              have hn5 : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
              rcases hn5 with h | h | h | h
              · exact ⟨1, by omega⟩
              · exact ⟨3, by omega⟩
              · exact ⟨2, by omega⟩
              · exact ⟨4, by omega⟩
            obtain ⟨a, ha⟩ := hbez
            have ha_fix : (v0.1.1 ^ (a * n)) y = y := by
              rw [mul_comm, pow_mul]; clear ha hmod hcop this hinv_z
              induction a with
              | zero => rfl
              | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hn]
            rw [← Nat.div_add_mod (a * n) 5, ha, pow_add, pow_mul, hv0_pow5, one_pow, one_mul, pow_one] at ha_fix
            exact ha_fix
          exact hy h1
        have hconj_fix : (t⁻¹ * v0 * t).1.1 y = y := by
          change t.1.1⁻¹ (v0.1.1 (t.1.1 y)) = y
          have : t.1.1 y = x := ht
          rw [this, hfx, ← this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        have hinjP : Function.Injective (fun d : Fin 5 => (⟨v0, hv0_P5⟩ : P5) ^ d.val) := fun a b hab => by
          dsimp only at hab; apply Fin.ext; by_contra hne
          wlog hlt : a.val < b.val generalizing a b
          · exact this b a hab.symm (Ne.symm hne) (by omega)
          have hp : v0.1.1 ^ (b.val - a.val) = 1 := by
            have h1 : v0.1.1 ^ a.val = v0.1.1 ^ b.val := by simpa [Subgroup.coe_pow] using congrArg (fun u : P5 => u.1.1.1) hab
            have h2 := congrArg (· * (v0.1.1 ^ a.val)⁻¹) h1
            rw [mul_inv_cancel, show b.val = (b.val - a.val) + a.val by omega, pow_add, mul_assoc, mul_inv_cancel, mul_one] at h2
            exact h2.symm
          have hd := orderOf_dvd_of_pow_eq_one hp; rw [hord_v0] at hd
          have := Nat.le_of_dvd (by omega) hd; omega
        obtain ⟨d, hd⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinjP, by simp [hP5_card]⟩).2
          ⟨t⁻¹ * v0 * t, hP5_norm.conj_mem v0 hv0_P5 t⁻¹⟩
        have hd_eq : v0.1.1 ^ d.val = (t⁻¹ * v0 * t).1.1 := congrArg (fun u : P5 => u.1.1.1) hd
        have hd_ne0 : d.val ≠ 0 := fun hd0 => by
          rw [hd0, pow_zero] at hd_eq
          have : v0.1.1 = 1 := by
            have hinv : (t⁻¹ * v0 * t).1.1 = t.1.1⁻¹ * v0.1.1 * t.1.1 := rfl
            calc v0.1.1 = t.1.1 * (t.1.1⁻¹ * v0.1.1 * t.1.1) * t.1.1⁻¹ := by group
              _ = t.1.1 * (t⁻¹ * v0 * t).1.1 * t.1.1⁻¹ := by rw [← hinv]
              _ = 1 := by rw [← hd_eq]; group
          exact hv0_ne1 this
        have hdm := hpow_fix d.val (by rw [hd_eq]; exact hconj_fix)
        omega
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm heq.symm (by omega)
      have hfix0 : (v0.1.1 ^ (j.val - i.val)) 0 = 0 := by
        have heq' : (v0.1.1 ^ i.val) ((v0.1.1 ^ (j.val - i.val)) 0) = (v0.1.1 ^ i.val) 0 := by
          rw [← Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega, heq.symm]
        exact (v0.1.1 ^ i.val).injective heq'
      have hmod : (j.val - i.val) % 5 = 0 := by
        by_contra hm
        have hbez : ∃ a : ℕ, (a * (j.val - i.val)) % 5 = 1 := by
          have : (j.val - i.val) % 5 = 1 ∨ (j.val - i.val) % 5 = 2 ∨ (j.val - i.val) % 5 = 3 ∨ (j.val - i.val) % 5 = 4 := by omega
          rcases this with h | h | h | h
          · exact ⟨1, by omega⟩
          · exact ⟨3, by omega⟩
          · exact ⟨2, by omega⟩
          · exact ⟨4, by omega⟩
        obtain ⟨a, ha⟩ := hbez
        have ha_fix : (v0.1.1 ^ (a * (j.val - i.val))) 0 = 0 := by
          rw [mul_comm, pow_mul]; clear ha hm
          induction a with
          | zero => rfl
          | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hfix0]
        rw [← Nat.div_add_mod (a * (j.val - i.val)) 5, ha, pow_add, pow_mul, hv0_pow5, one_pow, one_mul, pow_one] at ha_fix
        have h0_ne5 : (0 : Fin 6) ≠ 5 := by decide
        have hno_fix0 : v0.1.1 0 ≠ 0 := fun hfx => by
          obtain ⟨y, hy⟩ : ∃ y : Fin 6, v0.1.1 y ≠ y := by by_contra h; push Not at h; exact hv0_ne1 (Equiv.ext h)
          have hlt_y : y.val < 5 := by have : y ≠ 5 := fun h => hy (h ▸ v0.2); omega
          obtain ⟨t, ht⟩ := hstab_trans ⟨y.val, hlt_y⟩ 0
          have hconj_fix : (t⁻¹ * v0 * t).1.1 y = y := by
            change t.1.1⁻¹ (v0.1.1 (t.1.1 y)) = y
            have : t.1.1 y = 0 := ht
            rw [this, hfx, ← this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          have hinjP : Function.Injective (fun d : Fin 5 => (⟨v0, hv0_P5⟩ : P5) ^ d.val) := fun a b hab => by
            dsimp only at hab; apply Fin.ext; by_contra hne
            wlog hlt' : a.val < b.val generalizing a b
            · exact this b a hab.symm (Ne.symm hne) (by omega)
            have hp : v0.1.1 ^ (b.val - a.val) = 1 := by
              have h1 : v0.1.1 ^ a.val = v0.1.1 ^ b.val := by simpa [Subgroup.coe_pow] using congrArg (fun u : P5 => u.1.1.1) hab
              have h2 := congrArg (· * (v0.1.1 ^ a.val)⁻¹) h1
              rw [mul_inv_cancel, show b.val = (b.val - a.val) + a.val by omega, pow_add, mul_assoc, mul_inv_cancel, mul_one] at h2
              exact h2.symm
            have hd := orderOf_dvd_of_pow_eq_one hp; rw [hord_v0] at hd
            have := Nat.le_of_dvd (by omega) hd; omega
          obtain ⟨d, hd⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinjP, by simp [hP5_card]⟩).2
            ⟨t⁻¹ * v0 * t, hP5_norm.conj_mem v0 hv0_P5 t⁻¹⟩
          have hd_eq : v0.1.1 ^ d.val = (t⁻¹ * v0 * t).1.1 := congrArg (fun u : P5 => u.1.1.1) hd
          have hd_ne0 : d.val ≠ 0 := fun hd0 => by
            rw [hd0, pow_zero] at hd_eq
            exact hv0_ne1 (by
              have hinv : (t⁻¹ * v0 * t).1.1 = t.1.1⁻¹ * v0.1.1 * t.1.1 := rfl
              calc v0.1.1 = t.1.1 * (t.1.1⁻¹ * v0.1.1 * t.1.1) * t.1.1⁻¹ := by group
                _ = t.1.1 * (t⁻¹ * v0 * t).1.1 * t.1.1⁻¹ := by rw [← hinv]
                _ = 1 := by rw [← hd_eq]; group)
          have hbez' : ∃ b : ℕ, (b * d.val) % 5 = 1 := by
            have : d.val % 5 = 1 ∨ d.val % 5 = 2 ∨ d.val % 5 = 3 ∨ d.val % 5 = 4 := by omega
            rcases this with h | h | h | h
            · exact ⟨1, by omega⟩
            · exact ⟨3, by omega⟩
            · exact ⟨2, by omega⟩
            · exact ⟨4, by omega⟩
          obtain ⟨b, hb⟩ := hbez'
          have hb_fix : (v0.1.1 ^ (b * d.val)) y = y := by
            rw [mul_comm, pow_mul]; clear hb hd_ne0
            induction b with
            | zero => rfl
            | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hd_eq, hconj_fix]
          rw [← Nat.div_add_mod (b * d.val) 5, hb, pow_add, pow_mul, hv0_pow5, one_pow, one_mul, pow_one] at hb_fix
          exact hy hb_fix
        exact hno_fix0 ha_fix
      omega
    -- Relabel `Fin 6` by `eV : Fin 6 ≃ Fin 6` sending `0,1,2,3,4 ↦ v0^i 0` and `5 ↦ 5`!
    let eV_inv : Fin 6 ≃ Fin 6 :=
      Equiv.ofBijective (fun i => if i.val < 5 then (v0.1.1 ^ i.val) 0 else 5)
        (Finite.injective_iff_bijective.mp fun i j h => by
          have hlt5 : ∀ k : ℕ, ((v0.1.1 ^ k) 0).val < 5 := fun k => by
            have : (v0.1.1 ^ k) 0 ≠ 5 := fun he => by
              have hv5 : (v0.1.1 ^ k) 5 = 5 := by
                clear he; induction k with
                | zero => rfl
                | succ n ih => rw [pow_succ', Perm.mul_apply, ih, v0.2]
              exact absurd ((v0.1.1 ^ k).injective (he.trans hv5.symm)) (by decide)
            omega
          by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5 <;> simp only [hi, hj, ite_true, ite_false] at h
          · by_contra hne
            exact hv0_orb ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun he => hne (Fin.ext (by simpa using congrArg Fin.val he))) h
          · exfalso; have := hlt5 i.val; rw [h] at this; exact absurd this (by decide)
          · exfalso; have := hlt5 j.val; rw [← h] at this; exact absurd this (by decide)
          · exact Fin.ext (by omega))
    let eV : Fin 6 ≃ Fin 6 := eV_inv.symm
    let G1 : Subgroup (Perm (Fin 6)) := G.map (Equiv.permCongrHom eV).toMonoidHom
    have hV_G1 : pglV ∈ G1 := by
      refine ⟨v0.1.1, v0.1.2, ?_⟩
      apply Equiv.Perm.ext; intro i
      apply eV_inv.injective
      change eV_inv (eV_inv.symm (v0.1.1 (eV_inv i))) = eV_inv (pglV i)
      rw [eV_inv.apply_symm_apply]
      have hval : ∀ k : Fin 6, eV_inv k = if k.val < 5 then (v0.1.1 ^ k.val) 0 else 5 := fun _ => rfl
      rw [hval, hval]
      fin_cases i
      · simp [pglV, pow_one]
      · simp [pglV, pow_two]
      · simp [pglV, pow_succ']
      · simp [pglV, pow_succ']
      · simp [pglV]; exact congrFun (congrArg DFunLike.coe hv0_pow5) 0
      · simp [pglV]; exact v0.2
    -- Helper: transporting `G` by ANY `e : Fin 6 ≃ Fin 6` preserves `SatisfiesCond4`, `¬ HasFullCycle`, no 3-cycle, and `IsPrimitivePerm`!
    have hnorm_G1 : ∀ g ∈ G1, g 5 = 5 → ∃ c : Fin 5, c.val ≠ 0 ∧ g * pglV * g⁻¹ = pglV ^ c.val := by
      rintro _ ⟨g, hg, rfl⟩ hg5
      have hg5' : g 5 = 5 := by
        have := congrArg eV_inv hg5
        change eV_inv (eV_inv.symm (g (eV_inv 5))) = eV_inv 5 at this
        have hev5 : eV_inv 5 = 5 := by dsimp [eV_inv]
        rw [eV_inv.apply_symm_apply, hev5] at this; exact this
      have hconj := hP5_norm.conj_mem v0 hv0_P5 ⟨⟨g, hg⟩, hg5'⟩
      have hinjP : Function.Injective (fun d : Fin 5 => (⟨v0, hv0_P5⟩ : P5) ^ d.val) := fun a b hab => by
        dsimp only at hab; apply Fin.ext; by_contra hne
        wlog hlt : a.val < b.val generalizing a b
        · exact this b a hab.symm (Ne.symm hne) (by omega)
        have hp : v0.1.1 ^ (b.val - a.val) = 1 := by
          have h1 : v0.1.1 ^ a.val = v0.1.1 ^ b.val := by
            simpa [Subgroup.coe_pow] using congrArg (fun u : P5 => u.1.1.1) hab
          have h2 := congrArg (· * (v0.1.1 ^ a.val)⁻¹) h1
          rw [mul_inv_cancel, show b.val = (b.val - a.val) + a.val by omega, pow_add, mul_assoc, mul_inv_cancel, mul_one] at h2
          exact h2.symm
        have hd := orderOf_dvd_of_pow_eq_one hp; rw [hord_v0] at hd
        have := Nat.le_of_dvd (by omega) hd; omega
      obtain ⟨c, hc⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinjP, by simp [hP5_card]⟩).2
        ⟨⟨⟨g, hg⟩, hg5'⟩ * v0 * ⟨⟨g, hg⟩, hg5'⟩⁻¹, hconj⟩
      have hc_eq : g * v0.1.1 * g⁻¹ = v0.1.1 ^ c.val := (congrArg (fun u : P5 => u.1.1.1) hc).symm
      have hc_ne0 : c.val ≠ 0 := fun hc0 => by
        rw [hc0, pow_zero] at hc_eq
        exact hv0_ne1 (by calc v0.1.1 = g⁻¹ * (g * v0.1.1 * g⁻¹) * g := by group
          _ = 1 := by rw [hc_eq]; group)
      have hv_map : Equiv.permCongrHom eV v0.1.1 = pglV := by
        apply Equiv.Perm.ext; intro i; apply eV_inv.injective
        change eV_inv (eV_inv.symm (v0.1.1 (eV_inv i))) = eV_inv (pglV i)
        rw [eV_inv.apply_symm_apply]
        fin_cases i
        · simp [eV_inv, pglV, pow_one]
        · simp [eV_inv, pglV, pow_two]
        · simp [eV_inv, pglV, pow_succ']
        · simp [eV_inv, pglV, pow_succ']
        · simp [eV_inv, pglV]; exact congrFun (congrArg DFunLike.coe hv0_pow5) 0
        · simp [eV_inv, pglV]; exact v0.2
      refine ⟨c, hc_ne0, ?_⟩
      calc Equiv.permCongrHom eV g * pglV * (Equiv.permCongrHom eV g)⁻¹
          = Equiv.permCongrHom eV (g * v0.1.1 * g⁻¹) := by rw [← hv_map, map_mul, map_mul, map_inv]
        _ = Equiv.permCongrHom eV (v0.1.1 ^ c.val) := by rw [hc_eq]
        _ = pglV ^ c.val := by rw [map_pow, hv_map]
    -- `G1` has no 3-cycle and no 6-cycle and satisfies Condition (4)!
    have hG1_no_c3 : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → c3 x y z ∉ G1 := by
      rintro x y z hxy hxz hyz ⟨g, hg, heq⟩
      have hconj : g = c3 (eV_inv x) (eV_inv y) (eV_inv z) := by
        apply Equiv.Perm.ext; intro u
        have := congrArg eV_inv (congrFun (congrArg DFunLike.coe heq) (eV u))
        change eV_inv (eV_inv.symm (g (eV_inv (eV_inv.symm u)))) = eV_inv (c3 x y z (eV u)) at this
        rw [eV_inv.apply_symm_apply, eV_inv.apply_symm_apply] at this
        rw [this]
        have h1 : ∀ a, eV u = a ↔ u = eV_inv a := fun a =>
          ⟨fun h => by rw [← h]; exact (eV.symm_apply_apply u).symm, fun h => by rw [h]; exact eV.apply_symm_apply a⟩
        by_cases hux : u = eV_inv x
        · subst hux; rw [show eV (eV_inv x) = x from eV_inv.symm_apply_apply x, c3_apply_first hxy hxz hyz,
            c3_apply_first (eV_inv.injective.ne hxy) (eV_inv.injective.ne hxz) (eV_inv.injective.ne hyz)]
        · by_cases huy : u = eV_inv y
          · subst huy; rw [show eV (eV_inv y) = y from eV_inv.symm_apply_apply y, c3_apply_second hxy hxz hyz,
              c3_apply_second (eV_inv.injective.ne hxy) (eV_inv.injective.ne hxz) (eV_inv.injective.ne hyz)]
          · by_cases huz : u = eV_inv z
            · subst huz; rw [show eV (eV_inv z) = z from eV_inv.symm_apply_apply z, c3_apply_third hxy hxz hyz,
                c3_apply_third (eV_inv.injective.ne hxy) (eV_inv.injective.ne hxz) (eV_inv.injective.ne hyz)]
            · rw [c3_apply_of_ne (fun h => hux ((h1 x).mp h)) (fun h => huy ((h1 y).mp h)) (fun h => huz ((h1 z).mp h)),
                c3_apply_of_ne hux huy huz]; exact eV.symm_apply_apply u
      exact hc3 ⟨eV_inv x, eV_inv y, eV_inv z, eV_inv.injective.ne hxy, eV_inv.injective.ne hxz,
        eV_inv.injective.ne hyz, hconj ▸ hg⟩
    have hG1_no_cyc : ¬ HasFullCycle G1 := fun ⟨_, ⟨g, hg, rfl⟩, hcyc⟩ =>
      hno ⟨g, hg, fun x y => by
        obtain ⟨n, hn⟩ := hcyc (eV x) (eV y)
        refine ⟨n, ?_⟩
        have hpow : ∀ k u, ((Equiv.permCongrHom eV g) ^ k) u = eV ((g ^ k) (eV_inv u)) := fun k => by
          induction k with
          | zero => intro u; change u = eV_inv.symm (eV_inv u); exact (eV_inv.symm_apply_apply u).symm
          | succ k ih => intro u; rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
                         change eV (g (eV_inv (eV_inv.symm ((g ^ k) (eV_inv u))))) = _; rw [eV_inv.apply_symm_apply]
        change ((Equiv.permCongrHom eV g) ^ n) (eV x) = eV y at hn
        rw [hpow] at hn
        have := congrArg eV_inv hn
        have hx' : eV_inv (eV x) = x := eV_inv.apply_symm_apply x
        have hy' : eV_inv (eV y) = y := eV_inv.apply_symm_apply y
        rwa [hx', hy', eV_inv.apply_symm_apply] at this⟩
    have hG1_cond : SatisfiesCond4 G1 := by
      obtain ⟨m, hm, F, s, hFs, hshift⟩ := hcond
      refine ⟨m, hm, fun i => eV (F i), fun x => s (eV_inv x),
        fun x => by dsimp only; rw [hFs]; exact eV_inv.symm_apply_apply x, fun t => ?_⟩
      obtain ⟨g, hg, hgt⟩ := hshift t
      exact ⟨Equiv.permCongrHom eV g, ⟨g, hg, rfl⟩, fun x => by
        change eV (g (eV_inv x)) = eV (F (t + s (eV_inv x))); rw [hgt]⟩
    -- Step C: Cauchy gives an order-3 element `T ∈ G1` (product of two 3-cycles).
    have h3_dvd_G1 : 3 ∣ Fintype.card G1 := by
      have hcard_eq : Fintype.card G1 = Fintype.card G :=
        Fintype.card_congr (Equiv.ofBijective
          (fun g : G => (⟨Equiv.permCongrHom eV g.1, g.1, g.2, rfl⟩ : G1))
          ⟨fun _ _ h => Subtype.ext ((Equiv.permCongrHom eV).injective (congrArg Subtype.val h)),
           fun ⟨_, ⟨g, hg, he⟩⟩ => ⟨⟨g, hg⟩, Subtype.ext he⟩⟩).symm
      rw [hcard_eq, hG_card]; exact ⟨Fintype.card stab5 * 2, by ring⟩
    exact not_pgl_from_G1 G1 hV_G1 hnorm_G1 hG1_no_c3 hG1_no_cyc hG1_cond h3_dvd_G1 fun T0 hT0_mem hord_T0 h5 => by
      obtain ⟨g0, hg0_mem, hg0_eq⟩ : ∃ g ∈ G, Equiv.permCongrHom eV g = T0 := hT0_mem
      have hg0_5 : g0 5 = 5 := by
        have := congrArg eV_inv (hg0_eq.symm ▸ h5)
        change eV_inv (eV_inv.symm (g0 (eV_inv 5))) = eV_inv 5 at this
        have hev5 : eV_inv 5 = 5 := by dsimp [eV_inv]
        rw [eV_inv.apply_symm_apply, hev5] at this; exact this
      have hord_g0 : orderOf (⟨⟨g0, hg0_mem⟩, hg0_5⟩ : stab5) = 3 := by
        have h1 : orderOf g0 = 3 := by
          have := orderOf_injective (Equiv.permCongrHom eV).toMonoidHom (Equiv.permCongrHom eV).injective g0
          simpa [hg0_eq, hord_T0] using this.symm
        have h2 := Subgroup.orderOf_coe (⟨⟨g0, hg0_mem⟩, hg0_5⟩ : stab5)
        have h3 := Subgroup.orderOf_coe (⟨g0, hg0_mem⟩ : G)
        exact h2.symm.trans (h3.symm.trans h1)
      exact h3_ndvd (hord_g0 ▸ orderOf_dvd_card)

/-- **§11 Classification Theorem**: Up to relabeling (`PermGroupIso`), the ONLY transitive
subgroups `G ≤ Perm (Fin 6)` satisfying Condition (4) with NO 6-cycle are `evenStabTwoTriples`
(order 36, solvable) and `alternatingGroup (Fin 6)` (order 360, primitive, simple). -/
theorem degree_six_classification {G : Subgroup (Perm (Fin 6))}
    (htrans : IsTransitivePerm G) (hcond : SatisfiesCond4 G) (hno : ¬ HasFullCycle G) :
    PermGroupIso G evenStabTwoTriples ∨ PermGroupIso G (alternatingGroup (Fin 6)) := by
  classical
  by_cases hprim : IsPrimitivePerm G
  · right
    have heq := primitive_six_no_cycle_eq_alt hprim hcond hno
    refine ⟨Equiv.refl _, fun g => by simp [heq]⟩
  · -- Imprimitive: obtain a nontrivial proper block `B` (`|B| ∈ {2, 3}`).
    have hex_blk : ∃ B : Set (Fin 6), B.Nontrivial ∧ B ≠ Set.univ ∧
        ∀ g ∈ G, g '' B = B ∨ Disjoint (g '' B) B := by
      by_contra h; push Not at h
      exact hprim ⟨htrans, fun B hnt hne => by rcases h B hnt hne with ⟨g, hg, h1, h2⟩; exact ⟨g, hg, fun ho => ho.elim h1 h2⟩⟩
    obtain ⟨B, hB_nt, hB_ne, hB_blk⟩ := hex_blk
    let Bf : Finset (Fin 6) := Finset.univ.filter fun x => x ∈ B
    have hBf_gt1 : 1 < Bf.card := by
      obtain ⟨a, ha, b, hb, hab⟩ := hB_nt
      exact Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
        b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hab⟩
    have hBf_lt6 : Bf.card < 6 := by
      have : Bf ≠ Finset.univ := fun hu => hB_ne (by ext x; simp; exact (Finset.mem_filter.mp (hu ▸ Finset.mem_univ x)).2)
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr this)
      simpa using this
    -- Since the translates `{g '' B}` partition `Fin 6` into equal-size blocks, `|Bf| ∣ 6`, so `|Bf| = 2 ∨ |Bf| = 3`!
    have hBf_dvd6 : Bf.card ∣ 6 := by
      let orb : Finset (Finset (Fin 6)) := Finset.univ.image fun g : G => Bf.image g.1
      have hpw : (orb : Set (Finset (Fin 6))).PairwiseDisjoint id := by
        intro s hs t ht hst
        obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.mp ht
        change Disjoint (Bf.image g₁.1) (Bf.image g₂.1)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hx2
        have hmem : (g₂.1⁻¹ * g₁.1) a ∈ B := by
          rw [Perm.mul_apply, ← hba, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp hb).2
        have hsame : (g₂.1⁻¹ * g₁.1) '' B = B :=
          (hB_blk (g₂.1⁻¹ * g₁.1) (G.mul_mem (G.inv_mem g₂.2) g₁.2)).resolve_right fun hd =>
            Set.disjoint_left.mp hd ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ hmem
        apply hst; ext y; simp only [Finset.mem_image, Bf, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have : (g₂.1⁻¹ * g₁.1) u ∈ B := hsame ▸ ⟨u, hu, rfl⟩
          exact ⟨(g₂.1⁻¹ * g₁.1) u, this, by simp [Perm.mul_apply, Equiv.Perm.inv_def]⟩
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨u, hu, huv⟩ := hsame.symm ▸ hv
          exact ⟨u, hu, by rw [← huv]; simp [Perm.mul_apply, Equiv.Perm.inv_def]⟩
      have hunion : orb.biUnion id = Finset.univ := by
        ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id_eq]
        obtain ⟨a, ha, _⟩ := hB_nt
        obtain ⟨g, hg, hga⟩ := htrans a y
        exact ⟨Bf.image g, Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩,
          Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hga⟩⟩
      have hsum : 6 = ∑ s ∈ orb, s.card := by
        simpa [hunion] using (Finset.card_biUnion hpw)
      have hconst : ∀ s ∈ orb, s.card = Bf.card := fun s hs => by
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.card_image_of_injective Bf g.1.injective
      exact ⟨orb.card, by
        have h := Finset.sum_congr rfl hconst
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at h
        exact hsum.trans h⟩
    have hcases : Bf.card = 2 ∨ Bf.card = 3 := by
      obtain ⟨k, hk⟩ := hBf_dvd6
      have hne4 : Bf.card ≠ 4 := fun h4 => by rw [h4] at hk; omega
      have hne5 : Bf.card ≠ 5 := fun h5 => by rw [h5] at hk; omega
      omega
    rcases hcases with h2 | h3
    · -- `|B| = 2`: 3 pairs → excluded by `no_three_pairs_of_cond4`!
      exfalso
      have hex_pair : ∀ x : Fin 6, ∃! y : Fin 6, y ≠ x ∧ ∃ g ∈ G, x ∈ g '' B ∧ y ∈ g '' B := by
        intro x
        obtain ⟨a, ha, _⟩ := hB_nt
        obtain ⟨g, hg, hga⟩ := htrans a x
        have hcardg : (Bf.image g).card = 2 := by rw [Finset.card_image_of_injective _ g.injective, h2]
        obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hcardg
        have hxg : x ∈ Bf.image g := Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hga⟩
        rw [hpair] at hxg; simp only [Finset.mem_insert, Finset.mem_singleton] at hxg
        have huniq : ∀ g₁ g₂ : Perm (Fin 6), g₁ ∈ G → g₂ ∈ G → x ∈ g₁ '' B → x ∈ g₂ '' B → g₁ '' B = g₂ '' B := by
          intro g₁ g₂ hg₁ hg₂ hx₁ hx₂
          obtain ⟨a₁, ha₁, h₁⟩ := hx₁; obtain ⟨a₂, ha₂, h₂⟩ := hx₂
          have hsame : (g₂⁻¹ * g₁) '' B = B :=
            (hB_blk _ (G.mul_mem (G.inv_mem hg₂) hg₁)).resolve_right fun hd =>
              Set.disjoint_left.mp hd ⟨a₁, ha₁, rfl⟩ (by
                rw [Perm.mul_apply, h₁, ← h₂, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; exact ha₂)
          ext z; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨(g₂⁻¹ * g₁) w, hsame ▸ ⟨w, hw, rfl⟩, by simp [Perm.mul_apply, Equiv.Perm.inv_def]⟩
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨t, ht, htw⟩ := hsame.symm ▸ hw
            exact ⟨t, ht, by rw [← htw]; simp [Perm.mul_apply, Equiv.Perm.inv_def]⟩
        rcases hxg with rfl | rfl
        · refine ⟨v, ⟨huv.symm, g, hg, ?_, ?_⟩, fun y ⟨hyne, g', hg', hxg', hyg'⟩ => ?_⟩
          · have := hpair ▸ (by simp : x ∈ ({x, v} : Finset (Fin 6)))
            obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp this; exact ⟨c, (Finset.mem_filter.mp hc).2, hcx⟩
          · have := hpair ▸ (by simp : v ∈ ({x, v} : Finset (Fin 6)))
            obtain ⟨c, hc, hcv⟩ := Finset.mem_image.mp this; exact ⟨c, (Finset.mem_filter.mp hc).2, hcv⟩
          · have heq := huniq g' g hg' hg hxg' (by
              have := hpair ▸ (by simp : x ∈ ({x, v} : Finset (Fin 6)))
              obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp this; exact ⟨c, (Finset.mem_filter.mp hc).2, hcx⟩)
            have hyg : y ∈ g '' B := heq ▸ hyg'
            obtain ⟨c, hc, hcy⟩ := hyg
            have : y ∈ ({x, v} : Finset (Fin 6)) := hpair ▸ Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hcy⟩
            exact (by simpa using this : y = x ∨ y = v).resolve_left hyne
        · refine ⟨u, ⟨huv, g, hg, ?_, ?_⟩, fun y ⟨hyne, g', hg', hxg', hyg'⟩ => ?_⟩
          · have := hpair ▸ (by simp : x ∈ ({u, x} : Finset (Fin 6)))
            obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp this; exact ⟨c, (Finset.mem_filter.mp hc).2, hcx⟩
          · have := hpair ▸ (by simp : u ∈ ({u, x} : Finset (Fin 6)))
            obtain ⟨c, hc, hcu⟩ := Finset.mem_image.mp this; exact ⟨c, (Finset.mem_filter.mp hc).2, hcu⟩
          · have heq := huniq g' g hg' hg hxg' (by
              have := hpair ▸ (by simp : x ∈ ({u, x} : Finset (Fin 6)))
              obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp this; exact ⟨c, (Finset.mem_filter.mp hc).2, hcx⟩)
            have hyg : y ∈ g '' B := heq ▸ hyg'
            obtain ⟨c, hc, hcy⟩ := hyg
            have : y ∈ ({u, x} : Finset (Fin 6)) := hpair ▸ Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hcy⟩
            exact (by simpa using this : y = u ∨ y = x).resolve_right hyne
      choose P hP hP_uniq using hex_pair
      exact no_three_pairs_of_cond4 htrans hcond hno P
        (fun x => (hP_uniq (P x) x ⟨(hP x).1.symm, by obtain ⟨g, hg, hx, hy⟩ := (hP x).2; exact ⟨g, hg, hy, hx⟩⟩).symm)
        (fun x => (hP x).1)
        (fun g hg x => (hP_uniq (g x) (g (P x)) ⟨fun h => (hP x).1 (g.injective h),
          by obtain ⟨h, hh, hx, hy⟩ := (hP x).2; obtain ⟨a, ha, hax⟩ := hx; obtain ⟨b, hb, hby⟩ := hy; exact ⟨g * h, G.mul_mem hg hh, ⟨a, ha, by rw [Perm.mul_apply, hax]⟩, ⟨b, hb, by rw [Perm.mul_apply, hby]⟩⟩⟩))
    · -- `|B| = 3`: 2 triples → relabel `B` to `{0,1,2}` and `Bᶜ` to `{3,4,5}`, apply `two_triples_eq_evenStabTwoTriples`!
      left
      have hBc_card : (Finset.univ \ Bf).card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ]; simp [h3]
      obtain ⟨a0, a1, a2, h01, h02, h12, hB_eq⟩ := Finset.card_eq_three.mp h3
      obtain ⟨b0, b1, b2, hb01, hb02, hb12, hBc_eq⟩ := Finset.card_eq_three.mp hBc_card
      have hdisj_ab : ∀ a ∈ Bf, ∀ b ∈ Finset.univ \ Bf, a ≠ b := fun a ha b hb he =>
        (Finset.mem_sdiff.mp hb).2 (he ▸ ha)
      let e : Fin 6 ≃ Fin 6 :=
        Equiv.ofBijective (fun x => match x.val with
          | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | _ => b2)
          (Finite.injective_iff_bijective.mp fun i j h => by
            have ha0 : a0 ∈ Bf := hB_eq ▸ by simp
            have ha1 : a1 ∈ Bf := hB_eq ▸ by simp
            have ha2 : a2 ∈ Bf := hB_eq ▸ by simp
            have hb0 : b0 ∈ Finset.univ \ Bf := hBc_eq ▸ by simp
            have hb1 : b1 ∈ Finset.univ \ Bf := hBc_eq ▸ by simp
            have hb2 : b2 ∈ Finset.univ \ Bf := hBc_eq ▸ by simp
            fin_cases i <;> fin_cases j <;> dsimp at h ⊢ <;>
              first | exact absurd h h01 | exact absurd h h01.symm
                    | exact absurd h h02 | exact absurd h h02.symm
                    | exact absurd h h12 | exact absurd h h12.symm
                    | exact absurd h hb01 | exact absurd h hb01.symm
                    | exact absurd h hb02 | exact absurd h hb02.symm
                    | exact absurd h hb12 | exact absurd h hb12.symm
                    | exact absurd h (hdisj_ab _ (by assumption) _ (by assumption))
                    | exact absurd h.symm (hdisj_ab _ (by assumption) _ (by assumption)))
      let e' := e.symm
      let G' : Subgroup (Perm (Fin 6)) := G.map (Equiv.permCongrHom e').toMonoidHom
      have he_mem : ∀ x : Fin 6, (e' x).val < 3 ↔ x ∈ B := fun x => by
        have he_a0 : e' a0 = 0 := e.symm_apply_eq.mpr rfl
        have he_a1 : e' a1 = 1 := e.symm_apply_eq.mpr rfl
        have he_a2 : e' a2 = 2 := e.symm_apply_eq.mpr rfl
        have he_b0 : e' b0 = 3 := e.symm_apply_eq.mpr rfl
        have he_b1 : e' b1 = 4 := e.symm_apply_eq.mpr rfl
        have he_b2 : e' b2 = 5 := e.symm_apply_eq.mpr rfl
        have hcov : x ∈ Bf ∨ x ∈ Finset.univ \ Bf := by
          by_cases hx : x ∈ Bf <;> simp [hx]
        have hBf : x ∈ Bf ↔ x ∈ B := by simp [Bf]
        rw [← hBf]
        rcases hcov with h | h
        · rw [hB_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · simp [he_a0, hB_eq]
          · simp [he_a1, hB_eq]
          · simp [he_a2, hB_eq]
        · have hnotB : x ∉ Bf := (Finset.mem_sdiff.mp h).2
          rw [hBc_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · simp [he_b0, hnotB]
          · simp [he_b1, hnotB]
          · simp [he_b2, hnotB]
      have hpres' : ∀ g' ∈ G', (∀ x : Fin 6, (g' x).val < 3 ↔ x.val < 3) ∨
          (∀ x : Fin 6, (g' x).val < 3 ↔ ¬ x.val < 3) := by
        rintro _ ⟨g, hg, rfl⟩
        rcases hB_blk g hg with hsame | hdisj
        · left; intro x
          have h1 : (((Equiv.permCongrHom e').toMonoidHom g) x).val < 3 ↔ g (e x) ∈ B := by
            change (e' (g (e x))).val < 3 ↔ _; exact he_mem _
          rw [h1]
          have h2 : x.val < 3 ↔ e x ∈ B := by
            have := he_mem (e x); rwa [e.symm_apply_apply] at this
          rw [h2]
          constructor
          · intro hgm; have : g (e x) ∈ g '' B := hsame.symm ▸ hgm
            obtain ⟨y, hy, hye⟩ := this; rwa [g.injective hye] at hy
          · intro hm; exact hsame ▸ ⟨e x, hm, rfl⟩
        · right; intro x
          have h1 : (((Equiv.permCongrHom e').toMonoidHom g) x).val < 3 ↔ g (e x) ∈ B := by
            change (e' (g (e x))).val < 3 ↔ _; exact he_mem _
          rw [h1]
          have h2 : x.val < 3 ↔ e x ∈ B := by
            have := he_mem (e x); rwa [e.symm_apply_apply] at this
          rw [h2]
          constructor
          · intro hgm hm; exact Set.disjoint_left.mp hdisj ⟨e x, hm, rfl⟩ hgm
          · intro hnot
            have : (g '' B) ∪ B = Set.univ := by
              have hcg : (Bf.image g).card = 3 := by rw [Finset.card_image_of_injective _ g.injective, h3]
              have hd : Disjoint (Bf.image g) Bf := Finset.disjoint_left.mpr fun z h1 h2 => by
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                exact Set.disjoint_left.mp hdisj ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩ (Finset.mem_filter.mp h2).2
              have hu : Bf.image g ∪ Bf = Finset.univ := Finset.eq_univ_of_card _ (by
                rw [Finset.card_union_of_disjoint hd, hcg, h3]; simp)
              ext z; simp only [Set.mem_union, Set.mem_univ, iff_true]
              rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ z) with h1 | h2
              · left; obtain ⟨u, hu', rfl⟩ := Finset.mem_image.mp h1; exact ⟨u, (Finset.mem_filter.mp hu').2, rfl⟩
              · right; exact (Finset.mem_filter.mp h2).2
            rcases (Set.ext_iff.mp this (g (e x))).mpr (Set.mem_univ _) with hgm | hbm
            · exfalso; obtain ⟨u, hu, hug⟩ := hgm; exact hnot (g.injective hug ▸ hu)
            · exact hbm
      have htrans' : IsTransitivePerm G' := fun x y => by
        obtain ⟨g, hg, hgy⟩ := htrans (e x) (e y)
        exact ⟨Equiv.permCongrHom e' g, ⟨g, hg, rfl⟩, by
          change e' (g (e x)) = y; rw [hgy, e.symm_apply_apply]⟩
      have hcond' : SatisfiesCond4 G' := by
        obtain ⟨m, hm, F, s, hFs, hshift⟩ := hcond
        refine ⟨m, hm, fun i => e' (F i), fun x => s (e x),
          fun x => by dsimp only; rw [hFs, e.symm_apply_apply], fun t => ?_⟩
        obtain ⟨g, hg, hgt⟩ := hshift t
        exact ⟨Equiv.permCongrHom e' g, ⟨g, hg, rfl⟩, fun x => by
          change e' (g (e x)) = e' (F (t + s (e x))); rw [hgt]⟩
      have hno' : ¬ HasFullCycle G' := fun ⟨_, ⟨g, hg, rfl⟩, hcyc⟩ =>
        hno ⟨g, hg, fun x y => by
          obtain ⟨n, hn⟩ := hcyc (e' x) (e' y)
          refine ⟨n, ?_⟩
          have hpow : ∀ k z, ((Equiv.permCongrHom e' g) ^ k) z = e' ((g ^ k) (e z)) := fun k => by
            induction k with
            | zero => intro z; simp [e']
            | succ k ih => intro z; rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
                           change e' (g (e (e' ((g ^ k) (e z))))) = _; rw [e.apply_symm_apply]
          change ((Equiv.permCongrHom e' g) ^ n) (e' x) = e' y at hn
          rw [hpow] at hn
          have := congrArg e hn
          have hx' : e (e' x) = x := e.apply_symm_apply x
          have hy' : e (e' y) = y := e.apply_symm_apply y
          rwa [e.apply_symm_apply, hx', hy'] at this⟩
      have hG'_eq : G' = evenStabTwoTriples := two_triples_eq_evenStabTwoTriples htrans' hcond' hno' hpres'
      refine ⟨e', fun g => ?_⟩
      rw [← hG'_eq]
      constructor
      · rintro ⟨g₀, hg₀, heq⟩
        have : g₀ = g := (Equiv.permCongrHom e').injective heq
        exact this ▸ hg₀
      · intro hg; exact ⟨g, hg, rfl⟩

end FullCyclesInPrefixCodes
