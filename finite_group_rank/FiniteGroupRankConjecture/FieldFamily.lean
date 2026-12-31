module

public import FiniteGroupRankConjecture.BinaryTemplate
public import FiniteGroupRankConjecture.MonomialRank
public import FiniteGroupRankConjecture.ProjectiveLine
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Sections 5.2 & 6.1: The infinite binary bifix family over two copies of a finite field

For every fixed `k ≥ 3` and every `m ≥ 1` with `t = 2^m ≥ 4 * (2k - 2)`, setting
`h = 2k - 2` and `q = t^h`, constructs an explicit binary bifix code `X` with:
- `X.card = 2 * q + 2`
- `IsBifixCode (X : Set (List (Fin 2)))`
- full transitive syntactic group `H` of degree `d = 2 * q`, isomorphic to
  `targetGroup K` (`(K* ≀ C_2) ⋉ F^2` on `Fin 2 × F`) and to `monomialAffineGroup K`
  (on `F × F`)
- exact minimum generator count `k` (via `MonomialRank.lean`).
-/

namespace FiniteGroupRankConjecture

/-! ### Helper: transferring `HasMinGenCount` across a group isomorphism -/

private lemma map_gen_of_subgroupMulEquiv {A B : Type*} [Group A] [Group B]
    (HA : Subgroup A) (HB : Subgroup B) (f : HA ≃* HB)
    (S : Finset A) (hS : Subgroup.closure (S : Set A) = HA) :
    ∃ S' : Finset B, S'.card = S.card ∧ Subgroup.closure (S' : Set B) = HB := by
  classical
  let Sf : Finset {x // x ∈ S} := S.attach.filter fun g => g.1 ∈ HA
  have hmem_all : ∀ g ∈ S, g ∈ HA := fun g hg => by rw [← hS]; exact Subgroup.subset_closure hg
  have hcf : Sf.card = S.card := by
    rw [show Sf = S.attach.filter fun g => g.1 ∈ HA from rfl,
      Finset.filter_true_of_mem (fun g _ => hmem_all g.1 g.2), Finset.card_attach]
  let emb : {x // x ∈ Sf} → B :=
    fun g => (f ⟨g.1.1, (Finset.mem_filter.mp (show g.1 ∈ S.attach.filter (fun z => z.1 ∈ HA) from g.2)).2⟩).1
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : HA => z.1) (f.injective (Subtype.ext h))))
  let S' : Finset B := Sf.attach.image emb
  have hcard : S'.card = S.card :=
    (Finset.card_image_of_injective Sf.attach hemb_inj).trans (by rw [Finset.card_attach, hcf])
  refine ⟨S', hcard, ?_⟩
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro y hy; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy; exact (f _).2
  · intro y hy
    have hcl : (f.symm ⟨y, hy⟩).1 ∈ Subgroup.closure (S : Set A) := by
      rw [hS]; exact (f.symm ⟨y, hy⟩).2
    have hmap : ∀ z ∈ Subgroup.closure (S : Set A),
        ∀ hz : z ∈ HA, (f ⟨z, hz⟩).1 ∈ Subgroup.closure (S' : Set B) := by
      intro z hz; refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
      · intro a ha haz; apply Subgroup.subset_closure
        exact Finset.mem_image.mpr
          ⟨⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, haz⟩⟩, Finset.mem_attach _ _, rfl⟩
      · intro _; change (f 1).1 ∈ _; rw [map_one]; exact one_mem _
      · intro a b ha hb iha ihb hab
        have ha' : a ∈ HA := hS ▸ ha
        have hb' : b ∈ HA := hS ▸ hb
        rw [show f ⟨a * b, hab⟩ = f ⟨a, ha'⟩ * f ⟨b, hb'⟩ from map_mul f ⟨a, ha'⟩ ⟨b, hb'⟩]
        exact Subgroup.mul_mem _ (iha ha') (ihb hb')
      · intro a ha iha hainv
        have ha' : a ∈ HA := hS ▸ ha
        rw [show f ⟨a⁻¹, hainv⟩ = (f ⟨a, ha'⟩)⁻¹ from map_inv f ⟨a, ha'⟩]
        exact Subgroup.inv_mem _ (iha ha')
    simpa using hmap (f.symm ⟨y, hy⟩).1 hcl (f.symm ⟨y, hy⟩).2

private lemma hasMinGenCount_of_subgroupMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) (e : H₁ ≃* H₂) {k : ℕ}
    (hk : HasMinGenCount H₁ k) : HasMinGenCount H₂ k := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hScard, hScl⟩ := hk.1
    obtain ⟨S', hceq, hS'cl⟩ := map_gen_of_subgroupMulEquiv H₁ H₂ e S hScl
    exact ⟨S', hceq.trans hScard, hS'cl⟩
  · intro S hS
    obtain ⟨S', hceq, hS'cl⟩ := map_gen_of_subgroupMulEquiv H₂ H₁ e.symm S hS
    exact (hk.2 S' hS'cl).trans (le_of_eq hceq)

/-! ### Helper: `λ^2` generates `Kˣ` when `|K|` is even -/

lemma sq_generates_units_of_char2 {K : Type*} [Field K] [CharP K 2] [Fintype K]
    (lam : Kˣ) (hgen : ∀ x : Kˣ, x ∈ Subgroup.zpowers lam) :
    ∀ x : Kˣ, x ∈ Subgroup.zpowers (lam ^ 2) := by
  classical
  have hodd : Odd (Fintype.card Kˣ) := by
    rw [Fintype.card_units]
    obtain ⟨n, hn⟩ := FiniteField.card K 2
    have hpos : 0 < n.val := n.2
    have h1 : 2 ^ n.val = 2 * 2 ^ (n.val - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    have hcard : Fintype.card K = 2 ^ n.val := hn.2
    exact ⟨2 ^ (n.val - 1) - 1, by have : 2 ≤ Fintype.card K := Fintype.one_lt_card; omega⟩
  have hpow : lam ^ (Fintype.card Kˣ) = 1 := pow_card_eq_one
  intro x
  obtain ⟨n, rfl⟩ := hgen x
  have : ∃ r : ℤ, lam ^ n = (lam ^ 2) ^ r := by
    obtain ⟨s, hs⟩ := hodd
    have hlam_eq : lam = (lam ^ 2) ^ (s + 1) := by
      rw [← pow_mul, show 2 * (s + 1) = Fintype.card Kˣ + 1 by omega, pow_succ, hpow, one_mul]
    refine ⟨(s + 1 : ℤ) * n, ?_⟩
    conv_lhs => rw [hlam_eq]
    rw [← zpow_natCast, ← zpow_mul]
    push_cast; rfl
  obtain ⟨r, hr⟩ := this
  exact ⟨r, hr.symm⟩

/-! ### Helper: `AGL(1, F)` conjugation preserves `targetGroup K` -/

/-- A general `F`-affine permutation `x ↦ a * x + b` (`a ≠ 0`) on `F`. -/
def mkAffineF {F : Type*} [Field F] (a : F) (ha : a ≠ 0) (b : F) : Equiv.Perm F where
  toFun x := a * x + b
  invFun x := a⁻¹ * (x - b)
  left_inv x := by field_simp; ring
  right_inv x := by field_simp; ring

/-- Predicate for `Equiv.Perm (Fin 2 × F)` belonging to `(AGL(1, F) × AGL(1, F)) ⋉ C_2`. -/
def IsFullAffinePair {F : Type*} [Field F] (g : Equiv.Perm (Fin 2 × F)) : Prop :=
  ∃ (swap : Bool) (a₀ a₁ b₀ b₁ : F), a₀ ≠ 0 ∧ a₁ ≠ 0 ∧
    ∀ p : Fin 2 × F,
      g p =
        match p.1 with
        | ⟨0, _⟩ => (if swap then 1 else 0, a₀ * p.2 + b₀)
        | ⟨1, _⟩ => (if swap then 0 else 1, a₁ * p.2 + b₁)

/-- Every non-swapping element of `targetGroup K` stays in `targetGroup K` under conjugation
by any element of `(AGL(1, F) × AGL(1, F)) ⋉ C_2`. -/
lemma targetGroup_normal_in_fullAffine {F : Type*} [Field F] (K : Subfield F)
    {g t : Equiv.Perm (Fin 2 × F)}
    (hg : g ∈ targetGroup K) (hns : ∀ p : Fin 2 × F, (g p).1 = p.1)
    (ht : IsFullAffinePair t) :
    t⁻¹ * g * t ∈ targetGroup K := by
  obtain ⟨swg, a₀, a₁, b₀, b₁, ha₀, ha₁, hgp⟩ := hg
  have hswg : swg = false := by
    have h0 := hns (0, 0)
    rw [hgp (0, 0)] at h0
    cases swg <;> simp at h0 ⊢
  subst hswg
  obtain ⟨swt, c₀, c₁, d₀, d₁, hc₀, hc₁, htp⟩ := ht
  have htin : ∀ p : Fin 2 × F,
      t⁻¹ p =
        match p.1 with
        | ⟨0, _⟩ =>
          if swt then (1, c₁⁻¹ * (p.2 - d₁)) else (0, c₀⁻¹ * (p.2 - d₀))
        | ⟨1, _⟩ =>
          if swt then (0, c₀⁻¹ * (p.2 - d₀)) else (1, c₁⁻¹ * (p.2 - d₁)) := fun p => by
    apply t.injective
    have hL : t (t⁻¹ p) = p := Equiv.apply_symm_apply t p
    rw [hL]
    rcases p with ⟨i, x⟩
    fin_cases i <;> cases swt <;> simp [htp] <;> field_simp [hc₀, hc₁] <;> ring
  cases swt
  · refine ⟨false, a₀, a₁, c₀⁻¹ * ((a₀ : F) * d₀ + b₀ - d₀), c₁⁻¹ * ((a₁ : F) * d₁ + b₁ - d₁),
      ha₀, ha₁, fun ⟨i, x⟩ => ?_⟩
    fin_cases i <;> simp [Equiv.Perm.mul_apply, htp, hgp, htin] <;> field_simp [hc₀, hc₁] <;> ring
  · refine ⟨false, a₁, a₀, c₀⁻¹ * ((a₁ : F) * d₀ + b₁ - d₀), c₁⁻¹ * ((a₀ : F) * d₁ + b₀ - d₁),
      ha₁, ha₀, fun ⟨i, x⟩ => ?_⟩
    fin_cases i <;> simp [Equiv.Perm.mul_apply, htp, hgp, htin] <;> field_simp [hc₀, hc₁] <;> ring

lemma fullAffine_one {F : Type*} [Field F] : IsFullAffinePair (1 : Equiv.Perm (Fin 2 × F)) :=
  ⟨false, 1, 1, 0, 0, one_ne_zero, one_ne_zero, fun ⟨i, x⟩ => by fin_cases i <;> simp⟩

lemma fullAffine_mul {F : Type*} [Field F] {g h : Equiv.Perm (Fin 2 × F)}
    (hg : IsFullAffinePair g) (hh : IsFullAffinePair h) : IsFullAffinePair (g * h) := by
  obtain ⟨sw₁, a₀, a₁, b₀, b₁, ha₀, ha₁, h₁⟩ := hg
  obtain ⟨sw₂, c₀, c₁, d₀, d₁, hc₀, hc₁, h₂⟩ := hh
  cases sw₁ <;> cases sw₂
  · exact ⟨false, a₀ * c₀, a₁ * c₁, a₀ * d₀ + b₀, a₁ * d₁ + b₁,
      mul_ne_zero ha₀ hc₀, mul_ne_zero ha₁ hc₁,
      fun ⟨i, x⟩ => by fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂] <;> ring⟩
  · exact ⟨true, a₁ * c₀, a₀ * c₁, a₁ * d₀ + b₁, a₀ * d₁ + b₀,
      mul_ne_zero ha₁ hc₀, mul_ne_zero ha₀ hc₁,
      fun ⟨i, x⟩ => by fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂] <;> ring⟩
  · exact ⟨true, a₀ * c₀, a₁ * c₁, a₀ * d₀ + b₀, a₁ * d₁ + b₁,
      mul_ne_zero ha₀ hc₀, mul_ne_zero ha₁ hc₁,
      fun ⟨i, x⟩ => by fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂] <;> ring⟩
  · exact ⟨false, a₁ * c₀, a₀ * c₁, a₁ * d₀ + b₁, a₀ * d₁ + b₀,
      mul_ne_zero ha₁ hc₀, mul_ne_zero ha₀ hc₁,
      fun ⟨i, x⟩ => by fin_cases i <;> simp [Equiv.Perm.mul_apply, h₁, h₂] <;> ring⟩

lemma fullAffine_inv {F : Type*} [Field F] {g : Equiv.Perm (Fin 2 × F)}
    (hg : IsFullAffinePair g) : IsFullAffinePair g⁻¹ := by
  obtain ⟨sw, a₀, a₁, b₀, b₁, ha₀, ha₁, h⟩ := hg
  cases sw
  · refine ⟨false, a₀⁻¹, a₁⁻¹, -a₀⁻¹ * b₀, -a₁⁻¹ * b₁,
      inv_ne_zero ha₀, inv_ne_zero ha₁, fun ⟨i, x⟩ => ?_⟩
    apply g.injective
    have hL : g (g⁻¹ (i, x)) = (i, x) := Equiv.apply_symm_apply g (i, x)
    rw [hL]; fin_cases i <;> simp [h] <;> field_simp [ha₀, ha₁] <;> ring
  · refine ⟨true, a₁⁻¹, a₀⁻¹, -a₁⁻¹ * b₁, -a₀⁻¹ * b₀,
      inv_ne_zero ha₁, inv_ne_zero ha₀, fun ⟨i, x⟩ => ?_⟩
    apply g.injective
    have hL : g (g⁻¹ (i, x)) = (i, x) := Equiv.apply_symm_apply g (i, x)
    rw [hL]; fin_cases i <;> simp [h] <;> field_simp [ha₀, ha₁] <;> ring

/-! ### Helper: Chinese Remainder Theorem isomorphism `ZMod (2 * L) ≃+* ZMod 2 × ZMod L` for odd `L` -/

def crtEvenOdd (L : ℕ) [NeZero L] (hodd : Odd L) : ZMod (2 * L) ≃+* ZMod 2 × ZMod L :=
  have hcop : Nat.Coprime 2 L := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdvd; obtain ⟨r, hr⟩ := hodd; obtain ⟨s, hs⟩ := hdvd; omega
  ZMod.chineseRemainder hcop

lemma crtEvenOdd_zero (L : ℕ) [NeZero L] (hodd : Odd L) :
    crtEvenOdd L hodd 0 = (0, 0) := map_zero _

lemma crtEvenOdd_L (L : ℕ) [NeZero L] (hodd : Odd L) :
    crtEvenOdd L hodd (L : ZMod (2 * L)) = (1, 0) := by
  have hcast : crtEvenOdd L hodd (L : ZMod (2 * L)) = ((L : ZMod 2), (L : ZMod L)) := by
    rw [map_natCast]; rfl
  rw [hcast]
  apply Prod.ext
  · obtain ⟨r, hr⟩ := hodd; rw [hr]; push_cast
    simp [show (2 : ZMod 2) = 0 by decide]
  · simp

/-! ### Main Theorem of Sections 5–7: Infinite binary bifix family with `n = 2q + 2, d = 2q, rank = k` -/

set_option maxHeartbeats 1200000 in
/-- For every fixed `k ≥ 3` and every `m ≥ 1` with `t = 2^m ≥ 4 * (2k - 2)`, setting
`h = 2k - 2` and `q = t^h`, there exists a binary bifix code `X` of size `2q + 2` and
degree `2q` whose full transitive syntactic group is isomorphic to `targetGroup K`
(and `monomialAffineGroup K`) and has exact minimum generator count `k`. -/
theorem projective_line_field_family_thm (k m : ℕ) (hk : 3 ≤ k)
    (hm : 1 ≤ m) (ht_ge : 4 * (2 * k - 2) ≤ 2 ^ m) :
    let h := 2 * k - 2
    let t := 2 ^ m
    let q := t ^ h
    ∃ (X : Finset (List (Fin 2))) (F : Type) (_ : Field F) (_ : Fintype F)
      (K : Subfield F) (_ : Fintype K),
      X.card = 2 * q + 2 ∧
      IsBifixCode (X : Set (List (Fin 2))) ∧
      Fintype.card K = t ∧
      Fintype.card F = q ∧
      Module.finrank K F = h ∧
      (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto (Fin 2) Q) (e : Q → Option Q)
        (H : Subgroup (Equiv.Perm (pIm e))),
          IsTrimMinimalFor A (X : Set (List (Fin 2))) ∧
          IsIdempotent A e ∧
          (pIm e).ncard = 2 * q ∧
          (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
          IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
          Nonempty (H ≃* targetGroup K) ∧
          Nonempty (H ≃* monomialAffineGroup K) ∧
          HasMinGenCount H k) := by
  classical
  intro h t q
  have hh_ge : 4 ≤ h := by omega
  have hmh_pos : 1 ≤ m * h := Nat.mul_pos (by omega) (by omega)
  let F := GaloisField 2 (m * h)
  let K : Subfield F := fixedSubfieldPow2 (F := F) m
  have ⟨hcardF', hcardK', hdim⟩ := fixedSubfieldPow2_card_and_finrank m h hm (by omega)
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hcardF']; positivity)
  let : Fintype F := Fintype.ofFinite F
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hcardK']; positivity)
  let : Fintype K := Fintype.ofFinite K
  have hcardF : Fintype.card F = (2 ^ m) ^ h := by rwa [← Nat.card_eq_fintype_card]
  have hcardK : Fintype.card K = 2 ^ m := by rwa [← Nat.card_eq_fintype_card]
  have hcardF_pow2 : Fintype.card F = 2 ^ (m * h) := by rw [hcardF, pow_mul]
  have hcardF_K : Fintype.card F = (Fintype.card K) ^ h := by rw [hcardF, hcardK]
  let L := q + 1
  have hq_even : Even q := by
    obtain ⟨r, hr⟩ : 2 ∣ q := by
      change 2 ∣ (2 ^ m) ^ h; rw [← pow_mul]; exact dvd_pow_self 2 (by omega)
    exact ⟨r, by omega⟩
  have hL_odd : Odd L := by obtain ⟨r, hr⟩ := hq_even; exact ⟨r, by omega⟩
  have : NeZero L := ⟨by omega⟩
  have hL_eq : L = Fintype.card F + 1 := by simp [L, hcardF, t, q]
  have h4h_lt_L : 4 * h < L := by
    have ht_lt_q : t < q := by
      calc t = t ^ 1 := (pow_one t).symm
        _ < t ^ h := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  -- Choose primitive element `λ ∈ Kˣ`
  obtain ⟨uK, huK⟩ := IsCyclic.exists_generator (α := Kˣ)
  let lam : K := uK.1
  have hlam0 : lam ≠ 0 := uK.ne_zero
  have hlam_sq_gen : ∀ x : Kˣ, x ∈ Subgroup.zpowers (uK ^ 2) :=
    sq_generates_units_of_char2 uK huK
  have hlam_sq_ne_one : lam ^ 2 ≠ 1 := by
    intro h1
    have hu1 : uK ^ 2 = 1 := Units.ext h1
    have hcard_le : Fintype.card Kˣ ≤ 2 := by
      have : ∀ x : Kˣ, x = 1 ∨ x = uK := fun x => by
        obtain ⟨n, rfl⟩ := huK x
        have : (uK ^ 2) ^ (n / 2) = 1 := by rw [hu1, one_zpow]
        have hdecomp : n = 2 * (n / 2) + n % 2 := by omega
        dsimp only
        rw [hdecomp, zpow_add, zpow_mul, show uK ^ (2 : ℤ) = 1 from by exact_mod_cast hu1,
          one_zpow, one_mul]
        have hm := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 2)
        have hnn := Int.emod_nonneg n (by omega : (2 : ℤ) ≠ 0)
        interval_cases (n % 2) <;> simp
      have hsub : (Finset.univ : Finset Kˣ) ⊆ {1, uK} := fun x _ => by
        simp [this x]
      calc Fintype.card Kˣ ≤ ({1, uK} : Finset Kˣ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have : Fintype.card Kˣ = t - 1 := by rw [Fintype.card_units, hcardK]
    omega
  have hlam_ne_one : lam ≠ 1 := fun h1 => hlam_sq_ne_one (by rw [h1, one_pow])
  -- Choose `c'` with `absTrace (m * h) c' = 1` and its norm-one cycle `S`
  obtain ⟨c', hc'⟩ := exists_absTrace_one (m * h) hmh_pos hcardF_pow2
  obtain ⟨uS, vS, hSdet, hSnorm, hSpowL, hSc0, hSproj, hSy_eq⟩ :=
    exists_norm_one_cycle (m * h) hcardF_pow2 hc'
  let S : Mat2 F := Mat2.matNorm c' uS vS
  let xS : ℕ → F := fun l => (Mat2.actVec (Mat2.pow S l) (1, 0)).1
  let yS : ℕ → F := fun l => (Mat2.actVec (Mat2.pow S l) (1, 0)).2
  have hS_norm_l : ∀ l : ℕ, normForm c' (xS l) (yS l) = 1 := by
    intro l; induction l with
    | zero => simp [xS, yS, Mat2.pow, Mat2.actVec_one, normForm]
    | succ l ih =>
      have : Mat2.actVec (Mat2.pow S (l + 1)) (1, 0) =
          Mat2.actVec S (xS l, yS l) := by
        simp [xS, yS, Mat2.pow, Mat2.actVec_mul]
      simp only [xS, yS, this]
      rw [Mat2.matNorm_preserves_normForm c' uS vS hSnorm]
      exact ih
  have hyS_ne : ∀ l : ℕ, 1 ≤ l → l ≤ 2 * h → yS l ≠ 0 := by
    intro l h1 h2 h0
    have hc0 : (Mat2.pow S l).c = 0 := by simpa [yS, Mat2.actVec] using h0
    have hdvd : Fintype.card F + 1 ∣ l := (hSc0 l).mp hc0
    rw [← hL_eq] at hdvd
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hyS_dist : ∀ l₁ l₂ : ℕ, 1 ≤ l₁ → l₁ ≤ 2 * h → 1 ≤ l₂ → l₂ ≤ 2 * h →
      yS l₁ = yS l₂ → l₁ = l₂ := by
    intro l₁ l₂ h1l h1u h2l h2u heq
    rcases le_total l₁ l₂ with hle | hle
    · rcases hSy_eq l₁ l₂ h1l hle (by rw [← hL_eq]; omega) heq with h | h
      · exact h
      · rw [← hL_eq] at h; omega
    · rcases hSy_eq l₂ l₁ h2l hle (by rw [← hL_eq]; omega) heq.symm with h | h
      · exact h.symm
      · rw [← hL_eq] at h; omega
  -- Choose good `η` and set `c = c' + η` and its norm-one cycle `R`!
  obtain ⟨η, htrη, hF_nz, hslope_indep⟩ :=
    choose_good_eta K m h hh_ge hcardK (by rw [hcardK]; exact ht_ge) hcardF_K
      lam hlam0 c' hc' xS yS (fun l _ _ => hS_norm_l l) hyS_ne hyS_dist
  let c : F := c' + η
  have hc : absTrace (m * h) c = 1 := by rw [absTrace_add, hc', htrη, add_zero]
  obtain ⟨uR, vR, hRdet, hRnorm, hRpowL, hRc0, hRproj, _⟩ :=
    exists_norm_one_cycle (m * h) hcardF_pow2 hc
  let R : Mat2 F := Mat2.matNorm c uR vR
  let pR : Equiv.Perm (Option F) := Mat2.permOf R hRdet
  let pS : Equiv.Perm (Option F) := Mat2.permOf S hSdet
  let pJ : Equiv.Perm (Option F) := Mat2.permOf Mat2.matJ Mat2.det_matJ
  let pP : Equiv.Perm (Option F) := pJ * pS
  have hJ2 : pJ * pJ = 1 := by
    apply Equiv.ext; intro x
    have h := congrArg (fun M => Mat2.actProj M x) (Mat2.matJ_mul_self (F := F))
    rw [Mat2.actProj_mul Mat2.det_matJ, Mat2.actProj_one] at h
    simpa [pJ, Mat2.permOf, Equiv.Perm.mul_apply] using h
  -- Bijection `idx : ZMod L ≃ Option F`, `i ↦ R^i none`
  have hpR_pow : ∀ l : ℕ, (pR ^ l) none = Mat2.actProj (Mat2.pow R l) none :=
    fun l => (Mat2.actProj_pow hRdet none l).symm
  have hpR_L : pR ^ L = 1 := by
    apply Equiv.ext; intro x
    have := Mat2.actProj_pow hRdet x L
    rw [hL_eq, hRpowL, Mat2.actProj_one] at this
    change (pR ^ L) x = x
    rw [hL_eq]; exact this.symm
  have hidx_inj : Function.Injective (fun i : ZMod L => (pR ^ i.val) none) := by
    intro i j heq
    have hlt_i : i.val < L := ZMod.val_lt i
    have hlt_j : j.val < L := ZMod.val_lt j
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this heq.symm hlt_j hlt_i (le_of_not_ge hle)).symm
    have hdiff : (pR ^ (j.val - i.val)) none = none := by
      apply (pR ^ i.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
      exact heq.symm
    rw [hpR_pow, hRproj] at hdiff
    rw [← hL_eq] at hdiff
    have := Nat.eq_zero_of_dvd_of_lt hdiff (by omega)
    exact ZMod.val_injective L (by omega)
  have hidx_bij : Function.Bijective (fun i : ZMod L => (pR ^ i.val) none) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hidx_inj, by
      rw [ZMod.card, Fintype.card_option, hL_eq]⟩
  let idx : ZMod L ≃ Option F := Equiv.ofBijective _ hidx_bij
  have hidx_add : ∀ i k : ZMod L, idx (i + k) = (pR ^ k.val) (idx i) := by
    intro i k
    change (pR ^ (i + k).val) none = (pR ^ k.val) ((pR ^ i.val) none)
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hmod : (i + k).val = (k.val + i.val) % L := by
      rw [ZMod.val_add, add_comm]
    rw [hmod]
    have hpow_mod : ∀ n : ℕ, pR ^ (n % L) = pR ^ n := fun n => by
      conv_rhs => rw [← Nat.div_add_mod n L]
      rw [pow_add, pow_mul, hpR_L, one_pow, one_mul]
    rw [hpow_mod]
  have hidx_zero : idx 0 = none := by simp [idx]
  have hidx_neg : ∀ i : ZMod L, idx (-i) = pJ (idx i) := by
    intro i
    have hJ_R : pJ * pR * pJ = pR⁻¹ := by
      apply Equiv.ext; intro x
      have h1 := Mat2.matJ_conj_matNorm c uR vR hRnorm
      have hact := congrArg (fun M => Mat2.actProj M x) h1
      rw [Mat2.actProj_mul (by rw [Mat2.det_mul, hRdet, Mat2.det_matJ, mul_one]),
        Mat2.actProj_mul Mat2.det_matJ] at hact
      simpa [pJ, pR, Mat2.permOf, Equiv.Perm.mul_apply] using hact
    have hJ_pow : ∀ l : ℕ, pJ * pR ^ l = pR⁻¹ ^ l * pJ := by
      intro l; induction l with
      | zero => simp
      | succ l ih =>
        calc pJ * pR ^ (l + 1)
            = (pJ * pR * pJ) * (pJ * pR ^ l) := by
              rw [pow_succ']; simp only [mul_assoc]
              congr 1; rw [← mul_assoc pJ pJ, hJ2, one_mul]
          _ = pR⁻¹ * (pR⁻¹ ^ l * pJ) := by rw [hJ_R, ih]
          _ = pR⁻¹ ^ (l + 1) * pJ := by rw [pow_succ', mul_assoc]
    change (pR ^ (-i).val) none = pJ ((pR ^ i.val) none)
    rw [← Equiv.Perm.mul_apply, hJ_pow, Equiv.Perm.mul_apply,
      show pJ none = none from Mat2.actProj_matJ_none]
    have hpow_neg : pR ^ (-i).val = pR⁻¹ ^ i.val := by
      apply mul_right_cancel (b := pR ^ i.val)
      rw [← pow_add, inv_pow, inv_mul_cancel]
      have h0 : (-i).val + i.val = 0 ∨ (-i).val + i.val = L := by
        have hadd := ZMod.val_add (-i) i; rw [neg_add_cancel, ZMod.val_zero] at hadd
        have h1 : (-i).val < L := ZMod.val_lt _
        have h2 : i.val < L := ZMod.val_lt _
        have hdvd : L ∣ (-i).val + i.val := Nat.dvd_of_mod_eq_zero hadd.symm
        obtain ⟨r, hr⟩ := hdvd
        rcases r with _ | _ | r
        · left; omega
        · right; omega
        · exfalso; nlinarith
      rcases h0 with h | h <;> simp [h, hpR_L]
    rw [hpow_neg]
  -- `S`-cycle coordinates `sIdx : ZMod L ≃ ZMod L` (`sIdx r = idx⁻¹ (S^r none)`)
  have hpS_L : pS ^ L = 1 := by
    apply Equiv.ext; intro x
    have := Mat2.actProj_pow hSdet x L
    rw [hL_eq, hSpowL, Mat2.actProj_one] at this
    change (pS ^ L) x = x
    rw [hL_eq]; exact this.symm
  have hsIdx_inj : Function.Injective (fun r : ZMod L => (pS ^ r.val) none) := by
    intro r₁ r₂ heq
    have h1 : r₁.val < L := ZMod.val_lt r₁
    have h2 : r₂.val < L := ZMod.val_lt r₂
    wlog hle : r₁.val ≤ r₂.val generalizing r₁ r₂
    · exact (this heq.symm h2 h1 (le_of_not_ge hle)).symm
    have hdiff : (pS ^ (r₂.val - r₁.val)) none = none := by
      apply (pS ^ r₁.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
      exact heq.symm
    rw [(Mat2.actProj_pow hSdet none _).symm, hSproj, ← hL_eq] at hdiff
    have := Nat.eq_zero_of_dvd_of_lt hdiff (by omega)
    exact ZMod.val_injective L (by omega)
  let sIdx : ZMod L ≃ ZMod L :=
    (Equiv.ofBijective (fun r : ZMod L => (pS ^ r.val) none)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hsIdx_inj, by
        rw [ZMod.card, Fintype.card_option, hL_eq]⟩)).trans idx.symm
  -- `pP` acts as `j ↦ -1 - j` in `sIdx`-coordinates, and `- ·` acts as `j ↦ -j`!
  let pPerm : Equiv.Perm (ZMod L) := idx.symm.permCongr pP
  let σPerm : Equiv.Perm (ZMod L) := idx.symm.permCongr pS
  have hJ_S : pJ * pS * pJ = pS⁻¹ := by
    apply Equiv.ext; intro x
    have h1 := Mat2.matJ_conj_matNorm c' uS vS hSnorm
    have hact := congrArg (fun M => Mat2.actProj M x) h1
    rw [Mat2.actProj_mul (by rw [Mat2.det_mul, hSdet, Mat2.det_matJ, mul_one]),
      Mat2.actProj_mul Mat2.det_matJ] at hact
    simpa [pJ, pS, Mat2.permOf, Equiv.Perm.mul_apply] using hact
  have hP_sq : pP * pP = 1 := by
    calc pP * pP = (pJ * pS * pJ) * pS := by simp [pP, mul_assoc]
      _ = pS⁻¹ * pS := by rw [hJ_S]
      _ = 1 := inv_mul_cancel _
  have hpPerm_sq : pPerm * pPerm = 1 := by
    apply Equiv.ext; intro i
    change idx.symm (pP (idx (idx.symm (pP (idx i))))) = i
    rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, hP_sq, Equiv.Perm.coe_one, id_eq,
      Equiv.symm_apply_apply]
  have hσ_eq : ∀ i : ZMod L, σPerm i = -pPerm i := by
    intro i
    apply idx.injective
    rw [hidx_neg]
    change idx (idx.symm (pS (idx i))) = pJ (idx (idx.symm (pP (idx i))))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change pS (idx i) = (pJ * (pJ * pS)) (idx i)
    rw [← mul_assoc, hJ2, one_mul]
  have hneg_sIdx : ∀ r : ZMod L, -sIdx r = sIdx (-r) := by
    intro r
    apply idx.injective
    rw [hidx_neg]
    have hJ_pow : ∀ l : ℕ, pJ * pS ^ l = pS⁻¹ ^ l * pJ := by
      intro l; induction l with
      | zero => simp
      | succ l ih =>
        calc pJ * pS ^ (l + 1)
            = (pJ * pS * pJ) * (pJ * pS ^ l) := by
              rw [pow_succ']; simp only [mul_assoc]
              congr 1; rw [← mul_assoc pJ pJ, hJ2, one_mul]
          _ = pS⁻¹ * (pS⁻¹ ^ l * pJ) := by rw [hJ_S, ih]
          _ = pS⁻¹ ^ (l + 1) * pJ := by rw [pow_succ', mul_assoc]
    simp only [sIdx, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
    rw [← Equiv.Perm.mul_apply, hJ_pow, Equiv.Perm.mul_apply,
      show pJ none = none from Mat2.actProj_matJ_none]
    have hpow_neg : pS ^ (-r).val = pS⁻¹ ^ r.val := by
      apply mul_right_cancel (b := pS ^ r.val)
      rw [← pow_add, inv_pow, inv_mul_cancel]
      have h0 : (-r).val + r.val = 0 ∨ (-r).val + r.val = L := by
        have hadd := ZMod.val_add (-r) r; rw [neg_add_cancel, ZMod.val_zero] at hadd
        have h1 : (-r).val < L := ZMod.val_lt _
        have h2 : r.val < L := ZMod.val_lt _
        have hdvd : L ∣ (-r).val + r.val := Nat.dvd_of_mod_eq_zero hadd.symm
        obtain ⟨k0, hk0⟩ := hdvd
        rcases k0 with _ | _ | k0
        · left; omega
        · right; omega
        · exfalso; nlinarith
      rcases h0 with h | h <;> simp [h, hpS_L]
    rw [hpow_neg]
  have hp_sIdx : ∀ r : ZMod L, pPerm (sIdx r) = sIdx (-r - 1) := by
    intro r
    have h1 : σPerm (sIdx r) = sIdx (r + 1) := by
      apply idx.injective
      simp only [σPerm, sIdx, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.symm_symm, Equiv.ofBijective_apply]
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      have hmod : (r + 1).val = (r.val + 1) % L := by
        rw [ZMod.val_add, show (1 : ZMod L).val = 1 by
          rw [show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by norm_num, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega)]]
      have hpow_mod : ∀ n : ℕ, pS ^ (n % L) = pS ^ n := fun n => by
        conv_rhs => rw [← Nat.div_add_mod n L]
        rw [pow_add, pow_mul, hpS_L, one_pow, one_mul]
      rw [hmod, hpow_mod]
    have h2 : -pPerm (sIdx r) = sIdx (r + 1) := by rw [← hσ_eq (sIdx r), h1]
    calc pPerm (sIdx r) = -(-pPerm (sIdx r)) := (neg_neg _).symm
      _ = -sIdx (r + 1) := by rw [h2]
      _ = sIdx (-(r + 1)) := hneg_sIdx (r + 1)
      _ = sIdx (-r - 1) := by congr 1; ring
  -- `W_i = R^{-p(i)} * P * R^i` fixes `none = ∞`, so it is affine `x ↦ u_i * x + v_i`!
  let Wmat : ZMod L → Mat2 F := fun i =>
    Mat2.mul (Mat2.pow R (-pPerm i).val)
      (Mat2.mul (Mat2.mul Mat2.matJ S) (Mat2.pow R i.val))
  have hW_det : ∀ i : ZMod L, (Wmat i).det = 1 := fun i => by
    simp only [Wmat, Mat2.det_mul, Mat2.det_matJ, one_mul]
    rw [Mat2.det_pow hRdet, Mat2.det_pow hRdet, hSdet, mul_one, mul_one]
  have hW_c0 : ∀ i : ZMod L, (Wmat i).c = 0 := by
    intro i
    have hnone : Mat2.actProj (Wmat i) none = none := by
      simp only [Wmat]
      rw [Mat2.actProj_mul (by rw [Mat2.det_mul, Mat2.det_mul, Mat2.det_matJ, hSdet,
            Mat2.det_pow hRdet, mul_one, mul_one]),
        Mat2.actProj_mul (Mat2.det_pow hRdet i.val),
        Mat2.actProj_mul hSdet,
        Mat2.actProj_pow hRdet, Mat2.actProj_pow hRdet]
      change (pR ^ (-pPerm i).val) (pJ (pS ((pR ^ i.val) none))) = none
      have h1 : pJ (pS ((pR ^ i.val) none)) = idx (pPerm i) := by
        change pP (idx i) = idx (idx.symm (pP (idx i)))
        rw [Equiv.apply_symm_apply]
      rw [h1, ← hidx_add, add_neg_cancel, hidx_zero]
    by_contra hc
    simp [Mat2.actProj, hc] at hnone
  let uW : ZMod L → F := fun i => (Wmat i).a ^ 2
  let vW : ZMod L → F := fun i => (Wmat i).a * (Wmat i).b
  have huW_ne : ∀ i : ZMod L, uW i ≠ 0 := fun i => by
    apply pow_ne_zero 2
    intro h0; have hd := hW_det i; simp [Mat2.det, h0, hW_c0 i] at hd
  have hW_act : ∀ (i : ZMod L) (x : F),
      Mat2.actProj (Wmat i) (some x) = some (uW i * x + vW i) := by
    intro i x
    have had : (Wmat i).a * (Wmat i).d = 1 := by
      have := hW_det i; simp [Mat2.det, hW_c0 i] at this; exact this
    have hd_ne : (Wmat i).d ≠ 0 := right_ne_zero_of_mul_eq_one had
    have hd_inv : (Wmat i).d⁻¹ = (Wmat i).a := inv_eq_of_mul_eq_one_left had
    simp only [Mat2.actProj, hW_c0 i, zero_mul, zero_add, hd_ne, ↓reduceIte]
    congr 1; simp only [uW, vW]
    rw [div_eq_mul_inv, hd_inv]; ring
  -- Key multiplier formula: `uW (sIdx l) = F_{l+1} / F_l` where `F_l = 1 + η * yS(l)^2`!
  have hF_eq_norm : ∀ l : ℕ, normForm c (xS l) (yS l) = 1 + η * (yS l) ^ 2 := by
    intro l
    have hn := hS_norm_l l
    simp only [normForm, c] at hn ⊢; linear_combination hn
  have huW_formula : ∀ l : ℕ, l ≤ 2 * h →
      uW (sIdx (l : ZMod L)) = (1 + η * (yS (l + 1)) ^ 2) / (1 + η * (yS l) ^ 2) := by
    intro l hl
    set i : ZMod L := sIdx (l : ZMod L)
    -- `R^i (1, 0)` is proportional to `S^l (1, 0)`!
    have hprop : ∃ γ : F, γ ≠ 0 ∧
        Mat2.actVec (Mat2.pow R i.val) (1, 0) = (γ * xS l, γ * yS l) := by
      have hproj_eq : Mat2.projOfVec (Mat2.actVec (Mat2.pow R i.val) (1, 0)) =
          Mat2.projOfVec (xS l, yS l) := by
        rw [← Mat2.actProj_projOfVec _ (Or.inl one_ne_zero),
          ← Mat2.actProj_projOfVec _ (Or.inl one_ne_zero)]
        have hp1 : Mat2.projOfVec (1, (0 : F)) = none := by simp [Mat2.projOfVec]
        rw [hp1, Mat2.actProj_pow hRdet, Mat2.actProj_pow hSdet]
        have hidx_i : idx i = (pS ^ l) none := by
          simp only [i, sIdx, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
          have hmod : ((l : ZMod L).val) = l % L := by rw [ZMod.val_natCast]
          rw [hmod]
          conv_rhs => rw [← Nat.div_add_mod l L]
          rw [pow_add, pow_mul, hpS_L, one_pow, one_mul]
        exact hidx_i
      set v₁ := Mat2.actVec (Mat2.pow R i.val) (1, 0)
      have hv₁_ne : v₁.1 ≠ 0 ∨ v₁.2 ≠ 0 := by
        by_contra h0; push Not at h0
        have hpres : ∀ r : ℕ, normForm c (Mat2.actVec (Mat2.pow R r) (1, 0)).1
            (Mat2.actVec (Mat2.pow R r) (1, 0)).2 = 1 := by
          intro r; induction r with
          | zero => simp [Mat2.pow, Mat2.actVec_one, normForm]
          | succ r ihr =>
            rw [Mat2.pow, Mat2.actVec_mul, Mat2.matNorm_preserves_normForm c uR vR hRnorm, ihr]
        have h1 := hpres i.val; rw [h0.1, h0.2] at h1; simp [normForm] at h1
      have hv₂_ne : xS l ≠ 0 ∨ yS l ≠ 0 := by
        by_contra h0; push Not at h0
        have h1 := hS_norm_l l; rw [h0.1, h0.2] at h1; simp [normForm] at h1
      simp only [Mat2.projOfVec] at hproj_eq
      by_cases hy2 : yS l = 0
      · have hy1 : v₁.2 = 0 := by
          by_contra hne; simp [hy2, hne] at hproj_eq
        have hx1 : v₁.1 ≠ 0 := hv₁_ne.resolve_right (not_not.mpr hy1)
        have hx2 : xS l ≠ 0 := hv₂_ne.resolve_right (not_not.mpr hy2)
        exact ⟨v₁.1 / xS l, div_ne_zero hx1 hx2, Prod.ext (by field_simp) (by simp [hy1, hy2])⟩
      · have hy1 : v₁.2 ≠ 0 := by
          intro h0; simp [h0, hy2] at hproj_eq
        simp only [hy1, hy2, ↓reduceIte, Option.some.injEq] at hproj_eq
        exact ⟨v₁.2 / yS l, div_ne_zero hy1 hy2, Prod.ext (by
          calc v₁.1 = (v₁.1 / v₁.2) * v₁.2 := by field_simp
            _ = (xS l / yS l) * v₁.2 := by rw [hproj_eq]
            _ = v₁.2 / yS l * xS l := by field_simp) (by field_simp)⟩
    obtain ⟨γ, hγ0, hγ⟩ := hprop
    have hR_pres : ∀ (r : ℕ) (w : F × F),
        normForm c (Mat2.actVec (Mat2.pow R r) w).1 (Mat2.actVec (Mat2.pow R r) w).2 =
          normForm c w.1 w.2 := by
      intro r; induction r with
      | zero => intro w; simp [Mat2.pow, Mat2.actVec_one]
      | succ r ih =>
        intro w; rw [Mat2.pow, Mat2.actVec_mul, Mat2.matNorm_preserves_normForm c uR vR hRnorm, ih]
    -- `D_c(W_i (1, 0)) = uW i`!
    have hlhs : normForm c (Mat2.actVec (Wmat i) (1, 0)).1 (Mat2.actVec (Wmat i) (1, 0)).2 = uW i := by
      simp [Mat2.actVec, hW_c0 i, normForm, uW]
    -- Also `D_c(W_i (1, 0)) = D_c(P R^i (1, 0)) = γ^2 * D_c(S^{l+1} (1, 0))`!
    have hrhs : normForm c (Mat2.actVec (Wmat i) (1, 0)).1 (Mat2.actVec (Wmat i) (1, 0)).2 =
        γ ^ 2 * (1 + η * (yS (l + 1)) ^ 2) := by
      simp only [Wmat, Mat2.actVec_mul, hR_pres, Mat2.matJ_preserves_normForm]
      rw [hγ]
      have hlin : Mat2.actVec S (γ * xS l, γ * yS l) = (γ * xS (l + 1), γ * yS (l + 1)) := by
        have hstep : Mat2.actVec S (xS l, yS l) = (xS (l + 1), yS (l + 1)) := by
          simp [xS, yS, Mat2.pow, Mat2.actVec_mul]
        have hscale : Mat2.actVec S (γ * xS l, γ * yS l) =
            (γ * (Mat2.actVec S (xS l, yS l)).1, γ * (Mat2.actVec S (xS l, yS l)).2) := by
          ext <;> simp [Mat2.actVec] <;> ring
        rw [hscale, hstep]
      rw [hlin]
      have hhom : normForm c (γ * xS (l + 1)) (γ * yS (l + 1)) =
          γ ^ 2 * normForm c (xS (l + 1)) (yS (l + 1)) := by simp [normForm]; ring
      rw [hhom, hF_eq_norm]
    have hnorm1 : 1 = γ ^ 2 * (1 + η * (yS l) ^ 2) := by
      have h1 : normForm c (Mat2.actVec (Mat2.pow R i.val) (1, 0)).1
          (Mat2.actVec (Mat2.pow R i.val) (1, 0)).2 = 1 := by
        rw [hR_pres]; simp [normForm]
      rw [hγ] at h1
      have hhom : normForm c (γ * xS l) (γ * yS l) = γ ^ 2 * normForm c (xS l) (yS l) := by
        simp [normForm]; ring
      rw [hhom, hF_eq_norm] at h1
      exact h1.symm
    have hFl_ne : 1 + η * (yS l) ^ 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hnorm1; exact one_ne_zero hnorm1
    rw [← hlhs, hrhs]
    field_simp [hFl_ne]
    calc γ ^ 2 * (1 + η * yS (l + 1) ^ 2) * (1 + η * yS l ^ 2)
        = (γ ^ 2 * (1 + η * yS l ^ 2)) * (1 + η * yS (l + 1) ^ 2) := by ring
      _ = 1 * (1 + η * yS (l + 1) ^ 2) := by rw [← hnorm1]
      _ = 1 + η * yS (l + 1) ^ 2 := one_mul _
  -- Define `d_j = λ^{-j-1}(Z_{j+1} - Z_j)` and `e_j` (independent of `w`!) and pick good `w`!
  let αSeq : ℕ → F := fun j => ∏ a ∈ Finset.range j, uW (sIdx ((2 * a + 1 : ℕ) : ZMod L))
  have hα_inv : ∀ j ≤ h, (αSeq j)⁻¹ =
      ∏ a ∈ Finset.range j, (1 + η * (yS (2 * a + 1)) ^ 2) / (1 + η * (yS (2 * a + 2)) ^ 2) := by
    intro j hj
    simp only [αSeq, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    rw [huW_formula (2 * a + 1) (by omega), inv_div]
  let dVec : Fin h → F := fun j =>
    ((lam : F)⁻¹) ^ (j.val + 1) * ((αSeq (j.val + 1))⁻¹ - (αSeq j.val)⁻¹)
  let eVec : Fin h → F := fun j =>
    -(vW (sIdx ((2 * j.val + 1 : ℕ) : ZMod L)) / uW (sIdx ((2 * j.val + 1 : ℕ) : ZMod L))) /
      ((lam : F) ^ (j.val + 1) * αSeq j.val)
  have hdVec_indep : LinearIndependent K dVec := by
    have heq : dVec = fun j : Fin h =>
        ((lam : F)⁻¹) ^ (j.val + 1) *
          ((∏ a ∈ Finset.range (j.val + 1), (1 + η * (yS (2 * a + 1)) ^ 2) / (1 + η * (yS (2 * a + 2)) ^ 2)) -
           (∏ a ∈ Finset.range j.val, (1 + η * (yS (2 * a + 1)) ^ 2) / (1 + η * (yS (2 * a + 2)) ^ 2))) := by
      funext j; simp only [dVec, hα_inv (j.val + 1) (by omega), hα_inv j.val (by omega)]
    rw [heq]; exact hslope_indep
  obtain ⟨w, hdiff_indep⟩ :=
    choose_good_w K h (by rw [hcardK]; omega) hcardF_K dVec eVec hdVec_indep
  -- Build the binary code `X = binaryCode (2 * L) (nonzeroMarks (2 * L)) A`!
  let crt := crtEvenOdd L hL_odd
  let Vperm : Equiv.Perm F := mkAffineF (lam : F) (by exact_mod_cast hlam0) (w - (lam : F) * w)
  have hV_apply : ∀ x : F, Vperm x = w + (lam : F) * (x - w) := fun x => by
    simp [Vperm, mkAffineF]; ring
  let Vopt : Equiv.Perm (Option F) :=
    { toFun := fun o => o.map Vperm
      invFun := fun o => o.map Vperm.symm
      left_inv := fun o => by cases o with | none => rfl | some x => exact congrArg some (Vperm.symm_apply_apply x)
      right_inv := fun o => by cases o with | none => rfl | some x => exact congrArg some (Vperm.apply_symm_apply x) }
  let Vidx : Equiv.Perm (ZMod L) := idx.symm.permCongr Vopt
  have hVidx_zero : Vidx 0 = 0 := by
    change idx.symm (Vopt (idx 0)) = 0
    rw [hidx_zero]
    change idx.symm none = 0
    rw [← hidx_zero, Equiv.symm_apply_apply]
  have hz2_10 : (1 : ZMod 2) ≠ 0 := by decide
  let Aprod : Equiv.Perm (ZMod 2 × ZMod L) :=
    { toFun := fun p => if p.1 = 0 then (0, Vidx p.2) else (1, pPerm p.2)
      invFun := fun p => if p.1 = 0 then (0, Vidx⁻¹ p.2) else (1, pPerm⁻¹ p.2)
      left_inv := fun ⟨b, i⟩ => by
        have hz2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hz2_cases b with rfl | rfl
        · dsimp only; rw [ite_eq_left rfl]; dsimp only; rw [ite_eq_left rfl]; simp
        · dsimp only; rw [ite_eq_right hz2_10]; dsimp only; rw [ite_eq_right hz2_10]; simp
      right_inv := fun ⟨b, i⟩ => by
        have hz2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hz2_cases b with rfl | rfl
        · dsimp only; rw [ite_eq_left rfl]; dsimp only; rw [ite_eq_left rfl]; simp
        · dsimp only; rw [ite_eq_right hz2_10]; dsimp only; rw [ite_eq_right hz2_10]; simp }
  let A : Equiv.Perm (ZMod (2 * L)) := crt.symm.toEquiv.permCongr Aprod
  have hAprod_0 : ∀ i : ZMod L, Aprod (0, i) = (0, Vidx i) := fun i => by
    change (if (0 : ZMod 2) = 0 then (0, Vidx i) else (1, pPerm i)) = _
    rw [ite_eq_left rfl]
  have hAprod_1 : ∀ i : ZMod L, Aprod (1, i) = (1, pPerm i) := fun i => by
    change (if (1 : ZMod 2) = 0 then (0, Vidx i) else (1, pPerm i)) = _
    rw [ite_eq_right hz2_10]
  have hcrt_A : ∀ p : ZMod 2 × ZMod L, crt (A (crt.symm p)) = Aprod p := fun p => by
    change crt (crt.symm (Aprod (crt (crt.symm p)))) = Aprod p
    rw [crt.apply_symm_apply, crt.apply_symm_apply]
  have hA0 : A 0 = 0 := by
    apply crt.injective; rw [crtEvenOdd_zero, show (0 : ZMod (2 * L)) = crt.symm (0, 0) by rw [← crtEvenOdd_zero]; exact (crt.symm_apply_apply 0).symm]
    rw [hcrt_A, hAprod_0, hVidx_zero]
  let ord : ℕ := 2 * (t - 1)
  have hord_pos : 0 < ord := by omega
  have hAord : A ^ ord = 1 := by
    have hVpow : Vidx ^ (t - 1) = 1 := by
      have hlam_t1 : lam ^ (t - 1) = 1 := by
        have : uK ^ (t - 1) = 1 := by
          have := pow_card_eq_one (G := Kˣ) (x := uK)
          rwa [Fintype.card_units, hcardK] at this
        exact congrArg Units.val this
      have hVp : ∀ n : ℕ, ∀ x : F, (Vperm ^ n) x = w + (lam : F) ^ n * (x - w) := by
        intro n; induction n with
        | zero => intro x; simp
        | succ n ih =>
          intro x; rw [pow_succ', Equiv.Perm.mul_apply, ih, hV_apply, pow_succ']; ring
      have hV1 : Vperm ^ (t - 1) = 1 := by
        apply Equiv.ext; intro x
        rw [hVp, show (lam : F) ^ (t - 1) = 1 by exact_mod_cast hlam_t1]
        change w + 1 * (x - w) = x; ring
      have hVop1 : Vopt ^ (t - 1) = 1 := by
        have : ∀ n : ℕ, ∀ o : Option F, (Vopt ^ n) o = o.map (Vperm ^ n) := by
          intro n; induction n with
          | zero => intro o; cases o <;> simp
          | succ n ih =>
            intro o; rw [pow_succ', Equiv.Perm.mul_apply, ih]
            cases o with
            | none => rfl
            | some x =>
              change Option.map (⇑Vperm) (some ((Vperm ^ n) x)) = some ((Vperm ^ (n + 1)) x)
              rw [Option.map_some, pow_succ', Equiv.Perm.mul_apply]
        apply Equiv.ext; intro o; rw [this, hV1]; cases o <;> rfl
      have : ∀ n : ℕ, Vidx ^ n = idx.symm.permCongr (Vopt ^ n) := by
        intro n; induction n with
        | zero => apply Equiv.ext; intro i; simp [Vidx]
        | succ n ih =>
          apply Equiv.ext; intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih]
          simp [Vidx, Equiv.permCongr_apply, pow_succ', Equiv.Perm.mul_apply]
      rw [this, hVop1]; apply Equiv.ext; intro i; simp
    have hApow : ∀ n : ℕ, ∀ p : ZMod 2 × ZMod L, (Aprod ^ n) p =
        if p.1 = 0 then (0, (Vidx ^ n) p.2) else (1, (pPerm ^ n) p.2) := by
      have hz2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      intro n; induction n with
      | zero =>
        intro ⟨b, i⟩; rcases hz2_cases b with rfl | rfl
        · simp
        · dsimp only; rw [ite_eq_right hz2_10]; rfl
      | succ n ih =>
        intro ⟨b, i⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        rcases hz2_cases b with rfl | rfl
        · dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl]
          change (if (0 : ZMod 2) = 0 then (0, Vidx ((Vidx ^ n) i)) else (1, pPerm ((Vidx ^ n) i))) = _
          rw [ite_eq_left rfl, ← Equiv.Perm.mul_apply, ← pow_succ']
        · dsimp only; rw [ite_eq_right hz2_10, ite_eq_right hz2_10]
          change (if (1 : ZMod 2) = 0 then (0, Vidx ((pPerm ^ n) i)) else (1, pPerm ((pPerm ^ n) i))) = _
          rw [ite_eq_right hz2_10, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hP_ord : pPerm ^ ord = 1 := by
      change pPerm ^ (2 * (t - 1)) = 1
      rw [pow_mul, sq, hpPerm_sq, one_pow]
    have hV_ord : Vidx ^ ord = 1 := by
      change Vidx ^ (2 * (t - 1)) = 1
      rw [mul_comm, pow_mul, hVpow, one_pow]
    have hAprod_ord : Aprod ^ ord = 1 := by
      have hz2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      apply Equiv.ext; rintro ⟨b, i⟩
      rcases hz2_cases b with rfl | rfl
      · rw [hApow]; dsimp only; rw [ite_eq_left rfl, hV_ord]; rfl
      · rw [hApow]; dsimp only; rw [ite_eq_right hz2_10, hP_ord]; rfl
    have hA_pow : ∀ n : ℕ, ∀ z : ZMod (2 * L), crt ((A ^ n) z) = (Aprod ^ n) (crt z) := by
      intro n; induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
        simp [A, Equiv.permCongr_apply]
    apply Equiv.ext; intro z; apply crt.injective; simp [hA_pow, hAprod_ord]
  let N := 2 * L
  let D := nonzeroMarks N
  let X := binaryCode N D A
  have hX_card : X.card = 2 * q + 2 := by
    change (binaryCode N D A).card = 2 * q + 2
    rw [binaryCode_card, show D = nonzeroMarks N from rfl, nonzeroMarks,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hX_bifix : IsBifixCode (X : Set (List (Fin 2))) := binaryCode_isBifixCode N D A
  -- Decoder and idempotent `f b^L f b^L`
  let B := binaryDecoder N (N - 2) D A
  let ew := wordPow (binaryMoveWord N) ord ++ List.replicate L 1 ++
            wordPow (binaryMoveWord N) ord ++ List.replicate L 1
  let e := syntaxMorph B ew
  obtain ⟨htrim, he, he_eval, hpIm, hdeg_eq⟩ := even_idempotent_props L (by omega) A hA0 ord hord_pos hAord
  have hdeg_2q : (pIm e).ncard = 2 * q := by rw [hdeg_eq]; omega
  have hfinI : (pIm e).Finite := Set.toFinite _
  -- Bijection `coord0 : Fin 2 × F ≃ evenActiveSet L` sending `(b, x) ↦ crt⁻¹ (b, idx⁻¹ (some x))`
  let coord0 : Fin 2 × F ≃ evenActiveSet L :=
    { toFun := fun ⟨b, x⟩ =>
        ⟨crt.symm (b, idx.symm (some x)), by
          have hne0 : idx.symm (some x) ≠ 0 := by
            intro h0; have := congrArg idx h0; simp [hidx_zero] at this
          constructor
          · intro h0
            have h := congrArg (fun p : ZMod 2 × ZMod L => p.2) (congrArg crt h0)
            rw [RingEquiv.apply_symm_apply, crtEvenOdd_zero] at h
            exact hne0 h
          · intro hL
            have h := congrArg (fun p : ZMod 2 × ZMod L => p.2) (congrArg crt hL)
            rw [RingEquiv.apply_symm_apply, crtEvenOdd_L] at h
            exact hne0 h⟩
      invFun := fun ⟨z, hz0, hzL⟩ =>
        let p := crt z
        have hp2 : p.2 ≠ 0 := by
          intro h0
          have h1 : p.1 = 0 ∨ p.1 = 1 := by
            have hb : p.1.val < 2 := p.1.val_lt
            have h01 : p.1.val = 0 ∨ p.1.val = 1 := by omega
            rcases h01 with h | h
            · left; exact ZMod.val_injective 2 (by simpa using h)
            · right; exact ZMod.val_injective 2 (by rw [show (1 : ZMod 2).val = 1 by decide]; exact h)
          rcases h1 with hb | hb
          · exact hz0 (crt.injective (by rw [crtEvenOdd_zero]; exact Prod.ext hb h0))
          · exact hzL (crt.injective (by rw [crtEvenOdd_L]; exact Prod.ext hb h0))
        have hopt : idx p.2 ≠ none := fun hn => hp2 (idx.injective (hn.trans hidx_zero.symm))
        (p.1, (idx p.2).get (Option.isSome_iff_ne_none.mpr hopt))
      left_inv := fun ⟨b, x⟩ => by simp
      right_inv := fun ⟨z, hz0, hzL⟩ => by
        apply Subtype.ext
        change crt.symm ((crt z).1, idx.symm (some ((idx (crt z).2).get _))) = z
        simp }
  let eqI : Fin 2 × F ≃ pIm e :=
    coord0.trans
      { toFun := fun x => ⟨Sum.inl x.1, hpIm ▸ ⟨x.1, x.2, rfl⟩⟩
        invFun := fun q => match q with
          | ⟨Sum.inl x, hq⟩ => ⟨x, by rw [hpIm] at hq; obtain ⟨y, hy, heq⟩ := hq; exact Sum.inl.inj heq ▸ hy⟩
          | ⟨Sum.inr _, hq⟩ => by rw [hpIm] at hq; simp at hq
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨q, hq⟩; rw [hpIm] at hq; obtain ⟨x, _, rfl⟩ := hq; rfl }
  let hlift : Equiv.Perm (Fin 2 × F) ≃* Equiv.Perm (pIm e) :=
    { toEquiv := Equiv.permCongr eqI
      map_mul' := fun σ τ => by ext q; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }
  let H : Subgroup (Equiv.Perm (pIm e)) := (targetGroup K).map hlift.toMonoidHom
  -- Part A: `H ≤ maxSubgroup` (exchange, `D_0`, and all translations on copy 0!)
  have hAD : ∀ j, j ∈ D ↔ A j ∈ D := fun j => by
    simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hj h => hj (A.injective (h.trans hA0.symm)), fun hAj h => hAj (h ▸ hA0)⟩
  have hrem : ∀ j ∈ D, N - 1 - (A j).val ≤ N - 2 := fun j hj => by
    have hAj_ne : A j ≠ 0 := (Finset.mem_erase.mp ((hAD j).mp hj)).1
    have hpos : 0 < (A j).val := Nat.pos_of_ne_zero fun h => hAj_ne (ZMod.val_injective N (by simp [h]))
    omega
  have hW_idx : ∀ (i : ZMod L) (x : F),
      idx (pPerm (idx.symm (some x) + i) - pPerm i) = some (uW i * x + vW i) := fun i x => by
    rw [← hW_act i x]
    simp only [Wmat]
    rw [Mat2.actProj_mul (by rw [Mat2.det_mul, Mat2.det_mul, Mat2.det_matJ, hSdet,
          Mat2.det_pow hRdet, mul_one, mul_one]),
      Mat2.actProj_mul (Mat2.det_pow hRdet i.val),
      Mat2.actProj_mul hSdet,
      Mat2.actProj_pow hRdet, Mat2.actProj_pow hRdet]
    have h1 : (pR ^ i.val) (some x) = idx (idx.symm (some x) + i) := by
      rw [hidx_add]; simp
    rw [h1]
    have h2 : Mat2.actProj Mat2.matJ (Mat2.actProj S (idx (idx.symm (some x) + i))) =
        idx (pPerm (idx.symm (some x) + i)) := by
      change pP (idx (idx.symm (some x) + i)) =
        idx (idx.symm (pP (idx (idx.symm (some x) + i))))
      rw [Equiv.apply_symm_apply]
    rw [h2, ← hidx_add]
    congr 1; ring
  have hH_le : (H : Set (Equiv.Perm (pIm e))) ⊆ maxSubgroupPermSet B e := by
    let Gmax : Subgroup (Equiv.Perm (Fin 2 × F)) :=
      (maxSubgroup B e he hfinI).comap hlift.toMonoidHom
    suffices hsub : targetGroup K ≤ Gmax from fun σ ⟨τ, hτ, hEq⟩ => hEq ▸ hsub hτ
    -- Helper: prove an element of `Perm (Fin 2 × F)` belongs to `Gmax` via an explicit word
    have hmem_word : ∀ (τ : Equiv.Perm (Fin 2 × F)) (word : List (Fin 2)),
        (∀ p : Fin 2 × F, evalWord B (Sum.inl (coord0 p).1) word =
          some (Sum.inl (coord0 (τ p)).1)) → τ ∈ Gmax := by
      intro τ word hw
      change hlift τ ∈ maxSubgroupPermSet B e
      rw [maxSubgroupPermSet_iff_words he hfinI]
      exact ⟨word, fun q => by
        obtain ⟨p, rfl⟩ := eqI.surjective q
        simpa [hlift, eqI, syntaxMorph] using hw p⟩
    -- 1. Pure exchange `swap = (b, x) ↦ (1 - b, x)` is realized by `b^L`!
    let swapG : Equiv.Perm (Fin 2 × F) := mkTargetPerm K true 1 1 one_ne_zero one_ne_zero 0 0
    have hswap_mem : swapG ∈ Gmax := by
      refine hmem_word swapG (List.replicate L 1) fun ⟨b, x⟩ => ?_
      rw [evalWord_binary_inl_rep_one]
      congr 2
      apply crt.injective
      have hcrtL : crt (L : ZMod N) = (1, 0) := crtEvenOdd_L L hL_odd
      rw [map_add]
      fin_cases b
      · simp only [coord0, swapG, mkTargetPerm, Equiv.coe_fn_mk, ↓reduceIte, add_zero,
          RingEquiv.apply_symm_apply, hcrtL]
        exact Prod.ext (by change (0 : ZMod 2) + 1 = 1; decide) (by simp)
      · simp only [coord0, swapG, mkTargetPerm, Equiv.coe_fn_mk, ↓reduceIte, add_zero,
          RingEquiv.apply_symm_apply, hcrtL]
        exact Prod.ext (by change (1 : ZMod 2) + 1 = 0; decide) (by simp)
    -- 2. For any `r : ℕ`, define the `2r`-step word `(A · B_{i}) ...` tracking `H_r` on copy 0!
    -- Even cleaner: define `rotWord (i : ZMod L) := List.replicate ((-crt.symm (1, i)).val) 1`!
    let rotWord : ZMod L → List (Fin 2) := fun i => List.replicate ((-crt.symm (1, i)).val) 1
    let stepWord : ZMod L → List (Fin 2) := fun i => binaryMoveWord N ++ rotWord (pPerm i)
    have hstep_eval : ∀ (i : ZMod L) (b : Fin 2) (x : F),
        evalWord B (Sum.inl (crt.symm (b, if b = 0 then idx.symm (some x)
          else idx.symm (some x) + i))) (stepWord i) =
        some (Sum.inl (crt.symm (if b = 0 then (1 : ZMod 2) else 0,
          if b = 0 then idx.symm (some (Vperm x)) + σPerm i
          else idx.symm (some (uW i * x + vW i))))) := by
      intro i b x
      dsimp only [stepWord]
      rw [evalWord_append, binaryMoveWord_eval N (N - 2) D A hrem]
      have hne0 : (crt.symm (b, if b = 0 then idx.symm (some x)
          else idx.symm (some x) + i)) ∈ D := by
        simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0; have hcrt := congrArg crt h0; rw [crtEvenOdd_zero] at hcrt
        simp only [RingEquiv.apply_symm_apply] at hcrt
        fin_cases b
        · have h2 := congrArg Prod.snd hcrt; simp at h2
          have := congrArg idx h2; simp [hidx_zero] at this
        · have h1 := congrArg Prod.fst hcrt; exact hz2_10 h1
      dsimp only
      rw [ite_eq_left hne0, Option.bind_some, evalWord_binary_inl_rep_one]
      congr 2; apply crt.injective
      simp only [map_add, ZMod.natCast_zmod_val, map_neg, RingEquiv.apply_symm_apply, hcrt_A]
      rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
      · change (Aprod (0, idx.symm (some x)) + -(1, pPerm i)) = (1, idx.symm (some (Vperm x)) + σPerm i)
        rw [hAprod_0]
        apply Prod.ext
        · change (0 : ZMod 2) + -1 = 1; decide
        · change Vidx (idx.symm (some x)) + -pPerm i = idx.symm (some (Vperm x)) + σPerm i
          rw [hσ_eq i]
          simp [Vidx, Equiv.permCongr_apply, Vopt]
      · change (Aprod (1, idx.symm (some x) + i) + -(1, pPerm i)) = (0, idx.symm (some (uW i * x + vW i)))
        rw [hAprod_1]
        apply Prod.ext
        · change (1 : ZMod 2) + -1 = 0; decide
        · change pPerm (idx.symm (some x) + i) + -pPerm i = idx.symm (some (uW i * x + vW i))
          have := congrArg idx.symm (hW_idx i x)
          simp only [Equiv.symm_apply_apply] at this
          rw [← this]; ring
    -- Inverse of `stepWord i`: `b^{crt⁻¹(1, p(i))} ++ A^{ord - 1}`
    let invStepWord : ZMod L → List (Fin 2) := fun i =>
      List.replicate (crt.symm (1, pPerm i)).val 1 ++ wordPow (binaryMoveWord N) (ord - 1)
    have hinvStep_eval : ∀ (i : ZMod L) (b : Fin 2) (x : F),
        evalWord B (Sum.inl (crt.symm (if b = 0 then (1 : ZMod 2) else 0,
          if b = 0 then idx.symm (some (Vperm x)) + σPerm i
          else idx.symm (some (uW i * x + vW i))))) (invStepWord i) =
        some (Sum.inl (crt.symm (b, if b = 0 then idx.symm (some x)
          else idx.symm (some x) + i))) := by
      intro i b x
      dsimp only [invStepWord]
      rw [evalWord_append, evalWord_binary_inl_rep_one, Option.bind_some]
      rw [binaryMoveWord_pow_eval N (N - 2) D A hrem hAD (ord - 1)]
      have hmid_eq : crt.symm (if b = 0 then (1 : ZMod 2) else 0,
            if b = 0 then idx.symm (some (Vperm x)) + σPerm i
            else idx.symm (some (uW i * x + vW i))) + ((crt.symm (1, pPerm i)).val : ZMod N) =
          A (crt.symm (b, if b = 0 then idx.symm (some x)
            else idx.symm (some x) + i)) := by
        apply crt.injective
        simp only [map_add, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply, hcrt_A]
        rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
        · change ((1 : ZMod 2), idx.symm (some (Vperm x)) + σPerm i) + (1, pPerm i) =
            Aprod (0, idx.symm (some x))
          rw [hAprod_0]
          apply Prod.ext
          · change (1 : ZMod 2) + 1 = 0; decide
          · change idx.symm (some (Vperm x)) + σPerm i + pPerm i = Vidx (idx.symm (some x))
            rw [hσ_eq i, add_assoc, neg_add_cancel, add_zero]
            simp [Vidx, Equiv.permCongr_apply, Vopt]
        · change ((0 : ZMod 2), idx.symm (some (uW i * x + vW i))) + (1, pPerm i) =
            Aprod (1, idx.symm (some x) + i)
          rw [hAprod_1]
          apply Prod.ext
          · change (0 : ZMod 2) + 1 = 1; decide
          · change idx.symm (some (uW i * x + vW i)) + pPerm i = pPerm (idx.symm (some x) + i)
            have := congrArg idx.symm (hW_idx i x)
            simp only [Equiv.symm_apply_apply] at this
            rw [← this]; ring
      rw [hmid_eq]
      have hne0 : (crt.symm (b, if b = 0 then idx.symm (some x)
            else idx.symm (some x) + i)) ∈ D := by
        simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0; have hcrt := congrArg crt h0; rw [crtEvenOdd_zero] at hcrt
        simp only [RingEquiv.apply_symm_apply] at hcrt
        fin_cases b
        · have h2 := congrArg Prod.snd hcrt; simp at h2
          have := congrArg idx h2; simp [hidx_zero] at this
        · have h1 := congrArg Prod.fst hcrt; exact hz2_10 h1
      have hAne0 : A (crt.symm (b, if b = 0 then idx.symm (some x)
            else idx.symm (some x) + i)) ∈ D := (hAD _).mp hne0
      dsimp only
      rw [ite_eq_left (Or.inr hAne0)]
      congr 2
      change (A ^ (ord - 1)) (A _) = _
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hord_pos, hAord]; rfl
    -- Affine maps `H_j` on copy 0 (`H_0 = 1`, `H_{j+1} = W_{σ^{2j+1}(0)} ∘ V ∘ H_j`)
    -- and companion maps `G_j` on copy 1 (`G_0 = 1`, `G_{j+1} = V ∘ W_{σ^{2j}(0)} ∘ G_j`)!
    let Haff : ℕ → Equiv.Perm F :=
      Nat.rec 1 fun j prev =>
        let i := sIdx ((2 * j + 1 : ℕ) : ZMod L)
        mkAffineF (uW i) (huW_ne i) (vW i) * Vperm * prev
    let Gaff : ℕ → Equiv.Perm F :=
      Nat.rec 1 fun j prev =>
        let i := sIdx ((2 * j : ℕ) : ZMod L)
        Vperm * mkAffineF (uW i) (huW_ne i) (vW i) * prev
    have hHaff_zero : Haff 0 = 1 := rfl
    have hGaff_zero : Gaff 0 = 1 := rfl
    have hHaff_succ : ∀ j : ℕ, Haff (j + 1) =
        mkAffineF (uW (sIdx ((2 * j + 1 : ℕ) : ZMod L))) (huW_ne _)
          (vW (sIdx ((2 * j + 1 : ℕ) : ZMod L))) * Vperm * Haff j := fun _ => rfl
    have hGaff_succ : ∀ j : ℕ, Gaff (j + 1) =
        Vperm * mkAffineF (uW (sIdx ((2 * j : ℕ) : ZMod L))) (huW_ne _)
          (vW (sIdx ((2 * j : ℕ) : ZMod L))) * Gaff j := fun _ => rfl
    let cj : ℕ → F := fun j => (Haff j)⁻¹ w
    have hacc_word : ∀ j : ℕ, ∃ (u v : List (Fin 2)),
        (∀ b : Fin 2, ∀ x : F,
          evalWord B (Sum.inl (coord0 (b, x)).1) u =
            some (Sum.inl (crt.symm (b, if b = 0 then idx.symm (some (Haff j x))
              else idx.symm (some (Gaff j x)) + sIdx ((2 * j : ℕ) : ZMod L))))) ∧
        (∀ b : Fin 2, ∀ x : F,
          evalWord B (Sum.inl (crt.symm (b, if b = 0 then idx.symm (some (Haff j x))
              else idx.symm (some (Gaff j x)) + sIdx ((2 * j : ℕ) : ZMod L)))) v =
            some (Sum.inl (coord0 (b, x)).1)) := by
      intro j; induction j with
      | zero =>
        have hs0 : sIdx (0 : ZMod L) = 0 := by
          apply idx.injective; simp [sIdx, hidx_zero]
        refine ⟨[], [], ?_, ?_⟩
        · intro b x; rw [evalWord_nil]
          fin_cases b
          · simp [coord0, hHaff_zero]
          · simp [coord0, hGaff_zero, hs0, show (1 : Fin 2) ≠ 0 by decide]
        · intro b x; rw [evalWord_nil]
          fin_cases b
          · simp [coord0, hHaff_zero]
          · simp [coord0, hGaff_zero, hs0, show (1 : Fin 2) ≠ 0 by decide]
      | succ j ih =>
        obtain ⟨u, v, hu, hv⟩ := ih
        let i₀ : ZMod L := sIdx ((2 * j : ℕ) : ZMod L)
        let i₁ : ZMod L := sIdx ((2 * j + 1 : ℕ) : ZMod L)
        have h1L_val : (1 : ZMod L).val = 1 := by
          rw [show (1 : ZMod L) = ((1 : ℕ) : ZMod L) by norm_num, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega)]
        have hpow_mod_S : ∀ n : ℕ, pS ^ (n % L) = pS ^ n := fun n => by
          conv_rhs => rw [← Nat.div_add_mod n L]
          rw [pow_add, pow_mul, hpS_L, one_pow, one_mul]
        have hσ0 : σPerm i₀ = i₁ := by
          apply idx.injective
          simp only [σPerm, i₀, i₁, sIdx, Equiv.permCongr_apply, Equiv.trans_apply,
            Equiv.apply_symm_apply, Equiv.symm_symm, Equiv.ofBijective_apply]
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          have hmod : ((2 * j + 1 : ℕ) : ZMod L).val = (((2 * j : ℕ) : ZMod L).val + 1) % L := by
            rw [show ((2 * j + 1 : ℕ) : ZMod L) = ((2 * j : ℕ) : ZMod L) + 1 by push_cast; ring,
              ZMod.val_add, h1L_val]
          rw [hmod, hpow_mod_S]
        have hσ1 : σPerm i₁ = sIdx ((2 * (j + 1) : ℕ) : ZMod L) := by
          apply idx.injective
          simp only [σPerm, i₁, sIdx, Equiv.permCongr_apply, Equiv.trans_apply,
            Equiv.apply_symm_apply, Equiv.symm_symm, Equiv.ofBijective_apply]
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          have hmod : ((2 * (j + 1) : ℕ) : ZMod L).val = (((2 * j + 1 : ℕ) : ZMod L).val + 1) % L := by
            rw [show ((2 * (j + 1) : ℕ) : ZMod L) = ((2 * j + 1 : ℕ) : ZMod L) + 1 by push_cast; ring,
              ZMod.val_add, h1L_val]
          rw [hmod, hpow_mod_S]
        have hH1 : ∀ x : F, Haff (j + 1) x = uW i₁ * Vperm (Haff j x) + vW i₁ := fun x => by
          rw [hHaff_succ]; rfl
        have hG1 : ∀ x : F, Gaff (j + 1) x = Vperm (uW i₀ * Gaff j x + vW i₀) := fun x => by
          rw [hGaff_succ]; rfl
        refine ⟨u ++ stepWord i₀ ++ stepWord i₁, invStepWord i₁ ++ invStepWord i₀ ++ v, ?_, ?_⟩
        · intro b x
          rw [evalWord_append, evalWord_append, hu b x, Option.bind_some]
          fin_cases b
          · have h0 := hstep_eval i₀ 0 (Haff j x)
            simp only [↓reduceIte] at h0
            have h0' : evalWord B (Sum.inl (crt.symm (0, idx.symm (some (Haff j x))))) (stepWord i₀) =
                some (Sum.inl (crt.symm (1, idx.symm (some (Vperm (Haff j x))) + σPerm i₀))) := h0
            have h1 := hstep_eval i₁ 1 (Vperm (Haff j x))
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
            have h1' : evalWord B (Sum.inl (crt.symm (1, idx.symm (some (Vperm (Haff j x))) + i₁))) (stepWord i₁) =
                some (Sum.inl (crt.symm (0, idx.symm (some (uW i₁ * Vperm (Haff j x) + vW i₁))))) := h1
            change (evalWord B (Sum.inl (crt.symm (0, idx.symm (some (Haff j x)))))
              (stepWord i₀)).bind (fun q => evalWord B q (stepWord i₁)) = _
            rw [h0', Option.bind_some, hσ0, h1', hH1 x]; rfl
          · have h0 := hstep_eval i₀ 1 (Gaff j x)
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0
            have h0' : evalWord B (Sum.inl (crt.symm (1, idx.symm (some (Gaff j x)) + i₀))) (stepWord i₀) =
                some (Sum.inl (crt.symm (0, idx.symm (some (uW i₀ * Gaff j x + vW i₀))))) := h0
            have h1 := hstep_eval i₁ 0 (uW i₀ * Gaff j x + vW i₀)
            simp only [↓reduceIte] at h1
            have h1' : evalWord B (Sum.inl (crt.symm (0, idx.symm (some (uW i₀ * Gaff j x + vW i₀))))) (stepWord i₁) =
                some (Sum.inl (crt.symm (1, idx.symm (some (Vperm (uW i₀ * Gaff j x + vW i₀))) + σPerm i₁))) := h1
            change (evalWord B (Sum.inl (crt.symm (1, idx.symm (some (Gaff j x)) + i₀)))
              (stepWord i₀)).bind (fun q => evalWord B q (stepWord i₁)) = _
            rw [h0', Option.bind_some, h1', hσ1, hG1 x]; rfl
        · intro b x
          rw [evalWord_append, evalWord_append]
          rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
          · have h1 := hinvStep_eval i₁ 1 (Vperm (Haff j x))
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h1
            have h1' : evalWord B (Sum.inl (crt.symm (0, idx.symm (some (uW i₁ * Vperm (Haff j x) + vW i₁))))) (invStepWord i₁) =
                some (Sum.inl (crt.symm (1, idx.symm (some (Vperm (Haff j x))) + i₁))) := h1
            have h0 := hinvStep_eval i₀ 0 (Haff j x)
            simp only [↓reduceIte] at h0
            have h0' : evalWord B (Sum.inl (crt.symm (1, idx.symm (some (Vperm (Haff j x))) + σPerm i₀))) (invStepWord i₀) =
                some (Sum.inl (crt.symm (0, idx.symm (some (Haff j x))))) := h0
            change ((evalWord B (Sum.inl (crt.symm (0, idx.symm (some (Haff (j + 1) x)))))
              (invStepWord i₁)).bind (fun q => evalWord B q (invStepWord i₀))).bind
              (fun q => evalWord B q v) = _
            rw [hH1 x, h1', Option.bind_some, ← hσ0, h0', Option.bind_some]
            have hres := hv 0 x
            rw [ite_eq_left rfl] at hres
            exact hres
          · have h1 := hinvStep_eval i₁ 0 (uW i₀ * Gaff j x + vW i₀)
            simp only [↓reduceIte] at h1
            have h1' : evalWord B (Sum.inl (crt.symm (1, idx.symm (some (Vperm (uW i₀ * Gaff j x + vW i₀))) + σPerm i₁))) (invStepWord i₁) =
                some (Sum.inl (crt.symm (0, idx.symm (some (uW i₀ * Gaff j x + vW i₀))))) := h1
            have h0 := hinvStep_eval i₀ 1 (Gaff j x)
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0
            have h0' : evalWord B (Sum.inl (crt.symm (0, idx.symm (some (uW i₀ * Gaff j x + vW i₀))))) (invStepWord i₀) =
                some (Sum.inl (crt.symm (1, idx.symm (some (Gaff j x)) + i₀))) := h0
            change ((evalWord B (Sum.inl (crt.symm (1, idx.symm (some (Gaff (j + 1) x)) +
              sIdx ((2 * (j + 1) : ℕ) : ZMod L)))) (invStepWord i₁)).bind
              (fun q => evalWord B q (invStepWord i₀))).bind (fun q => evalWord B q v) = _
            rw [hG1 x, ← hσ1, h1', Option.bind_some, h0', Option.bind_some]
            have hres := hv 1 x
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            rw [ite_eq_right h10] at hres
            exact hres
    -- Multiplier of `Haff j` is `(lam : F) ^ j * αSeq j`!
    have hHaff_mul : ∀ j : ℕ, ∃ β : F, ∀ x : F,
        Haff j x = ((lam : F) ^ j * αSeq j) * x + β := by
      intro j; induction j with
      | zero => exact ⟨0, fun x => by simp [hHaff_zero, αSeq]⟩
      | succ j ih =>
        obtain ⟨β, hβ⟩ := ih
        refine ⟨uW (sIdx ((2 * j + 1 : ℕ) : ZMod L)) * (w + (lam : F) * (β - w)) +
                vW (sIdx ((2 * j + 1 : ℕ) : ZMod L)), fun x => ?_⟩
        rw [hHaff_succ]
        change uW (sIdx ((2 * j + 1 : ℕ) : ZMod L)) * Vperm (Haff j x) +
          vW (sIdx ((2 * j + 1 : ℕ) : ZMod L)) = _
        rw [hV_apply, hβ]
        simp only [αSeq, Finset.prod_range_succ, pow_succ]
        ring
    -- Exact center difference formula (eq. (3)):
    have hc_diff : ∀ j : Fin h, cj (j.val + 1) - cj j.val = dVec j * w + eVec j := by
      intro j
      obtain ⟨β, hβ⟩ := hHaff_mul j.val
      set i := sIdx ((2 * j.val + 1 : ℕ) : ZMod L)
      have hu_ne : uW i ≠ 0 := huW_ne i
      have hα_ne : αSeq j.val ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => huW_ne _
      have hlam_ne : (lam : F) ≠ 0 := by exact_mod_cast hlam0
      have hmult_ne : (lam : F) ^ j.val * αSeq j.val ≠ 0 := mul_ne_zero (pow_ne_zero _ hlam_ne) hα_ne
      have h1 : Haff j.val (cj j.val) = w := by simp [cj]
      have h2 : Haff j.val (cj (j.val + 1)) = Vperm⁻¹ ((mkAffineF (uW i) hu_ne (vW i))⁻¹ w) := by
        apply (mkAffineF (uW i) hu_ne (vW i) * Vperm).injective
        change Haff (j.val + 1) (cj (j.val + 1)) = _
        simp [cj]
      have h3 : (lam : F) ^ j.val * αSeq j.val * (cj (j.val + 1) - cj j.val) =
          Vperm⁻¹ ((mkAffineF (uW i) hu_ne (vW i))⁻¹ w) - w := by
        rw [hβ] at h1 h2; linear_combination h2 - h1
      have hVinv : ∀ z : F, Vperm⁻¹ z - w = (lam : F)⁻¹ * (z - w) := fun z => by
        have hz : Vperm (w + (lam : F)⁻¹ * (z - w)) = z := by
          rw [hV_apply]; field_simp [hlam_ne]; ring
        have h := congrArg Vperm.symm hz
        rw [Vperm.symm_apply_apply] at h
        change Vperm.symm z - w = _
        rw [← h]; ring
      rw [hVinv] at h3
      have hWinv : (mkAffineF (uW i) hu_ne (vW i))⁻¹ w - w =
          (uW i)⁻¹ * w - (vW i) / (uW i) - w := by
        change (uW i)⁻¹ * (w - vW i) - w = _
        rw [mul_sub, div_eq_mul_inv, mul_comm (vW i)]
      rw [hWinv] at h3
      have hα_succ : αSeq (j.val + 1) = αSeq j.val * uW i := Finset.prod_range_succ _ j.val
      have hstep : cj (j.val + 1) - cj j.val =
          ((lam : F)⁻¹ * ((uW i)⁻¹ * w - vW i / uW i - w)) / ((lam : F) ^ j.val * αSeq j.val) := by
        rw [eq_div_iff hmult_ne, mul_comm]; exact h3
      rw [hstep]
      simp only [dVec, eVec, hα_succ]
      rw [mul_inv, inv_pow, pow_succ]
      change ((lam : F)⁻¹ * ((uW i)⁻¹ * w - vW i / uW i - w)) / ((lam : F) ^ j.val * αSeq j.val) =
        (((lam : F) ^ j.val * (lam : F))⁻¹ * ((αSeq j.val)⁻¹ * (uW i)⁻¹ - (αSeq j.val)⁻¹) * w +
          -(vW i / uW i) / ((lam : F) ^ j.val * (lam : F) * αSeq j.val))
      field_simp [hlam_ne, hα_ne, hu_ne]
      ring
    -- Now prove every translation on copy 0 is in `Gmax` (assuming `D_j ∈ Gmax` for `j ≤ h`!)
    have hD_all : ∀ j ≤ h,
        mkTargetPerm K false (lam ^ 2) 1 (pow_ne_zero 2 hlam0) one_ne_zero
          (cj j - (lam : F) ^ 2 * cj j) 0 ∈ Gmax := by
      intro j _
      obtain ⟨u, v, hu, hv⟩ := hacc_word j
      refine hmem_word _ (u ++ wordPow (binaryMoveWord N) 2 ++ v) fun ⟨b, x⟩ => ?_
      rw [evalWord_append, evalWord_append, hu b x, Option.bind_some]
      rw [binaryMoveWord_pow_eval N (N - 2) D A hrem hAD 2]
      have hne0 : (crt.symm (b, if b = 0 then idx.symm (some (Haff j x))
            else idx.symm (some (Gaff j x)) + sIdx ((2 * j : ℕ) : ZMod L))) ∈ D := by
        simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0; have hcrt := congrArg crt h0; rw [crtEvenOdd_zero] at hcrt
        simp only [RingEquiv.apply_symm_apply] at hcrt
        rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
        · have h2 := congrArg Prod.snd hcrt; simp at h2
          have := congrArg idx h2; simp [hidx_zero] at this
        · exact hz2_10 (congrArg Prod.fst hcrt)
      dsimp only
      rw [ite_eq_left (Or.inr hne0), Option.bind_some]
      have hA2_crt : ∀ p : ZMod 2 × ZMod L, crt ((A ^ 2) (crt.symm p)) = Aprod (Aprod p) := fun p => by
        rw [sq, Equiv.Perm.mul_apply, ← crt.symm_apply_apply (A (crt.symm p)), hcrt_A, hcrt_A]
      have hA2_eq : (A ^ 2) (crt.symm (b, if b = 0 then idx.symm (some (Haff j x))
            else idx.symm (some (Gaff j x)) + sIdx ((2 * j : ℕ) : ZMod L))) =
          crt.symm (b, if b = 0 then idx.symm (some (Haff j (cj j + (lam : F) ^ 2 * (x - cj j))))
            else idx.symm (some (Gaff j x)) + sIdx ((2 * j : ℕ) : ZMod L)) := by
        apply crt.injective
        rw [hA2_crt, RingEquiv.apply_symm_apply]
        rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
        · change Aprod (Aprod (0, idx.symm (some (Haff j x)))) =
            (0, idx.symm (some (Haff j (cj j + (lam : F) ^ 2 * (x - cj j)))))
          rw [hAprod_0, hAprod_0]
          apply Prod.ext
          · rfl
          · have hV2 : Vidx (Vidx (idx.symm (some (Haff j x)))) =
                idx.symm (some (Vperm (Vperm (Haff j x)))) := by
              change idx.symm (Vopt (idx (idx.symm (Vopt (idx (idx.symm (some (Haff j x)))))))) = _
              rw [idx.apply_symm_apply, idx.apply_symm_apply]; rfl
            rw [hV2]
            apply congrArg (fun z : F => idx.symm (some z))
            obtain ⟨β, hβ⟩ := hHaff_mul j
            have hc0 : ((lam : F) ^ j * αSeq j) * cj j + β = w := by
              rw [← hβ]; simp [cj]
            rw [hβ, hβ, hV_apply, hV_apply]
            linear_combination ((lam : F) ^ 2 - 1) * hc0
        · change Aprod (Aprod (1, idx.symm (some (Gaff j x)) + sIdx ((2 * j : ℕ) : ZMod L))) =
            (1, idx.symm (some (Gaff j x)) + sIdx ((2 * j : ℕ) : ZMod L))
          rw [hAprod_1, hAprod_1]
          apply Prod.ext
          · rfl
          · exact congrArg (fun p : Equiv.Perm (ZMod L) => p _) hpPerm_sq
      rw [hA2_eq]
      rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
      · have hres := hv 0 (cj j + (lam : F) ^ 2 * (x - cj j))
        have hGoalEq : (mkTargetPerm K false (lam ^ 2) 1 (pow_ne_zero 2 hlam0) one_ne_zero
            (cj j - (lam : F) ^ 2 * cj j) 0) (0, x) = (0, cj j + (lam : F) ^ 2 * (x - cj j)) := by
          simp [mkTargetPerm]; ring
        rw [hGoalEq]
        simpa only [↓reduceIte] using hres
      · simpa [mkTargetPerm] using hv 1 x
    have hT0 : ∀ b : F, mkTargetPerm K false 1 1 one_ne_zero one_ne_zero b 0 ∈ Gmax := by
      let D0 := mkTargetPerm K false (lam ^ 2) 1 (pow_ne_zero 2 hlam0) one_ne_zero
        (cj 0 - (lam : F) ^ 2 * cj 0) 0
      have hD0 : D0 ∈ Gmax := hD_all 0 (Nat.zero_le _)
      have hD0_pow : ∀ (n : ℕ) (p : Fin 2 × F),
          (D0 ^ n) p = match p.1 with
            | ⟨0, _⟩ => (0, cj 0 + (lam : F) ^ (2 * n) * (p.2 - cj 0))
            | ⟨1, _⟩ => (1, p.2) := by
        intro n; induction n with
        | zero => intro ⟨b, x⟩; fin_cases b <;> simp
        | succ n ih =>
          intro ⟨b, x⟩
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          fin_cases b
          · simp [D0, mkTargetPerm, pow_mul]; ring
          · simp [D0, mkTargetPerm]
      have hlam_ne' : (lam : F) ≠ 0 := by exact_mod_cast hlam0
      have hT_diff : ∀ j : Fin h,
          mkTargetPerm K false 1 1 one_ne_zero one_ne_zero
            ((1 - (lam : F) ^ 2) * (cj (j.val + 1) - cj j.val)) 0 ∈ Gmax := by
        intro j
        let Dj := mkTargetPerm K false (lam ^ 2) 1 (pow_ne_zero 2 hlam0) one_ne_zero
          (cj j.val - (lam : F) ^ 2 * cj j.val) 0
        let Dj1 := mkTargetPerm K false (lam ^ 2) 1 (pow_ne_zero 2 hlam0) one_ne_zero
          (cj (j.val + 1) - (lam : F) ^ 2 * cj (j.val + 1)) 0
        have heq : Dj1 * Dj⁻¹ = mkTargetPerm K false 1 1 one_ne_zero one_ne_zero
            ((1 - (lam : F) ^ 2) * (cj (j.val + 1) - cj j.val)) 0 := by
          have hinv : ∀ p : Fin 2 × F, Dj⁻¹ p = match p.1 with
              | ⟨0, _⟩ => (0, cj j.val + ((lam : F) ^ 2)⁻¹ * (p.2 - cj j.val))
              | ⟨1, _⟩ => (1, p.2) := fun ⟨b, x⟩ => by
            apply Dj.injective
            change Dj (Dj.symm (b, x)) = _
            rw [Dj.apply_symm_apply]
            rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
            · simp [Dj, mkTargetPerm]; field_simp [hlam_ne']; ring
            · simp [Dj, mkTargetPerm]
          apply Equiv.ext; rintro ⟨b, x⟩
          rw [Equiv.Perm.mul_apply, hinv]
          rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
          · simp [Dj1, mkTargetPerm]; field_simp [hlam_ne']; ring
          · simp [Dj1, mkTargetPerm]
        rw [← heq]; exact Gmax.mul_mem (hD_all (j.val + 1) (by omega)) (Gmax.inv_mem (hD_all j.val (by omega)))
      have hT_scale : ∀ (v : F), mkTargetPerm K false 1 1 one_ne_zero one_ne_zero v 0 ∈ Gmax →
          ∀ a : K, mkTargetPerm K false 1 1 one_ne_zero one_ne_zero ((a : F) * v) 0 ∈ Gmax := by
        intro v hv a
        by_cases ha : a = 0
        · subst ha
          have h1 : mkTargetPerm K false 1 1 one_ne_zero one_ne_zero ((0 : F) * v) 0 = 1 := by
            ext ⟨b, x⟩ <;> (fin_cases b <;> simp [mkTargetPerm])
          change mkTargetPerm K false 1 1 one_ne_zero one_ne_zero ((0 : F) * v) 0 ∈ Gmax
          rw [h1]; exact Gmax.one_mem
        · obtain ⟨n, hn⟩ := hlam_sq_gen (Units.mk0 a ha)
          have hpos : orderOf (uK ^ 2) > 0 := orderOf_pos _
          have hnn : 0 ≤ n % (orderOf (uK ^ 2) : ℤ) := Int.emod_nonneg n (by omega)
          let r := (n % (orderOf (uK ^ 2) : ℤ)).toNat
          have hr : ((lam : F) ^ (2 * r)) = (a : F) := by
            have h2 : (uK ^ 2) ^ r = Units.mk0 a ha := by
              rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
              exact (zpow_mod_orderOf (uK ^ 2) n).trans hn
            have h3 := congrArg (fun u : Kˣ => (u.1 : F)) h2
            simpa [← pow_mul] using h3
          have hlam2r_ne : (lam : F) ^ (2 * r) ≠ 0 := by exact_mod_cast pow_ne_zero _ hlam0
          have hconj : D0 ^ r * mkTargetPerm K false 1 1 one_ne_zero one_ne_zero v 0 * (D0 ^ r)⁻¹ =
              mkTargetPerm K false 1 1 one_ne_zero one_ne_zero ((a : F) * v) 0 := by
            have hinv : ∀ p : Fin 2 × F, (D0 ^ r)⁻¹ p = match p.1 with
                | ⟨0, _⟩ => (0, cj 0 + ((lam : F) ^ (2 * r))⁻¹ * (p.2 - cj 0))
                | ⟨1, _⟩ => (1, p.2) := fun ⟨b, x⟩ => by
              apply (D0 ^ r).injective
              change (D0 ^ r) ((D0 ^ r).symm (b, x)) = _
              rw [(D0 ^ r).apply_symm_apply]
              rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
              · rw [hD0_pow]; dsimp only
                exact Prod.ext rfl (by field_simp [hlam2r_ne]; ring)
              · rw [hD0_pow]
            apply Equiv.ext; rintro ⟨b, x⟩
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv]
            rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
            · rw [hD0_pow]; simp [mkTargetPerm, hr]; field_simp [show (a : F) ≠ 0 by exact_mod_cast ha]; ring
            · rw [hD0_pow]; rfl
          rw [← hconj]; exact Gmax.mul_mem (Gmax.mul_mem (Gmax.pow_mem hD0 r) hv) (Gmax.inv_mem (Gmax.pow_mem hD0 r))
      -- `j ↦ cj (j+1) - cj j` is a `K`-basis of `F`!
      let diffB : Fin h → F := fun j => cj (j.val + 1) - cj j.val
      have hdiffB_li : LinearIndependent K diffB := by
        simpa [diffB, hc_diff] using hdiff_indep
      have : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
      let bas := basisOfLinearIndependentOfCardEqFinrank hdiffB_li (by rw [Fintype.card_fin]; exact hdim.symm)
      have h1ml_ne : (1 : F) - (lam : F) ^ 2 ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (by exact_mod_cast hlam_sq_ne_one))
      intro b
      have hsum : ∀ s : Finset (Fin h),
          mkTargetPerm K false 1 1 one_ne_zero one_ne_zero
            ((1 - (lam : F) ^ 2) * ∑ j ∈ s, bas.repr ((1 - (lam : F) ^ 2)⁻¹ * b) j • bas j) 0 ∈ Gmax := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          have h1 : mkTargetPerm K false 1 1 one_ne_zero one_ne_zero ((1 - (lam : F) ^ 2) * 0) 0 = 1 := by
            ext ⟨i, x⟩ <;> (fin_cases i <;> simp [mkTargetPerm])
          rw [Finset.sum_empty, h1]; exact Gmax.one_mem
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, mul_add]
          have heq : mkTargetPerm K false 1 1 one_ne_zero one_ne_zero
              ((1 - (lam : F) ^ 2) * (bas.repr ((1 - (lam : F) ^ 2)⁻¹ * b) j • bas j) +
               (1 - (lam : F) ^ 2) * ∑ i ∈ s, bas.repr ((1 - (lam : F) ^ 2)⁻¹ * b) i • bas i) 0 =
              mkTargetPerm K false 1 1 one_ne_zero one_ne_zero
                ((bas.repr ((1 - (lam : F) ^ 2)⁻¹ * b) j : F) * ((1 - (lam : F) ^ 2) * diffB j)) 0 *
              mkTargetPerm K false 1 1 one_ne_zero one_ne_zero
                ((1 - (lam : F) ^ 2) * ∑ i ∈ s, bas.repr ((1 - (lam : F) ^ 2)⁻¹ * b) i • bas i) 0 := by
            apply Equiv.ext; rintro ⟨i, x⟩
            have hbj : bas j = diffB j := by simp [bas]
            fin_cases i
            · simp only [Equiv.Perm.mul_apply, mkTargetPerm, Equiv.coe_fn_mk, Bool.false_eq_true,
                ↓reduceIte, OneMemClass.coe_one, one_mul, add_zero, hbj, Algebra.smul_def,
                show ∀ c : K, algebraMap (↥K) F c = (c : F) from fun _ => rfl]
              exact Prod.ext rfl (by ring)
            · simp only [Equiv.Perm.mul_apply, mkTargetPerm, Equiv.coe_fn_mk, Bool.false_eq_true,
                ↓reduceIte, OneMemClass.coe_one, one_mul, add_zero]
          rw [heq]; exact Gmax.mul_mem (hT_scale _ (hT_diff j) _) ih
      have hres := hsum Finset.univ
      have hcancel : (1 - (lam : F) ^ 2) * ∑ j : Fin h, bas.repr ((1 - (lam : F) ^ 2)⁻¹ * b) j • bas j = b := by
        rw [bas.sum_repr ((1 - (lam : F) ^ 2)⁻¹ * b)]
        field_simp [h1ml_ne]
      rwa [hcancel] at hres
    -- Now generate ALL of `targetGroup K` from `hswap_mem`, `hD_all 0`, and `hT0`!
    have hdiag0 : ∀ (a : K) (ha : a ≠ 0), mkTargetPerm K false a 1 ha one_ne_zero 0 0 ∈ Gmax := by
      intro a ha
      obtain ⟨n, hn⟩ := hlam_sq_gen (Units.mk0 a ha)
      have hpos : orderOf (uK ^ 2) > 0 := orderOf_pos _
      have hnn : 0 ≤ n % (orderOf (uK ^ 2) : ℤ) := Int.emod_nonneg n (by omega)
      let r := (n % (orderOf (uK ^ 2) : ℤ)).toNat
      have hr : (lam : F) ^ (2 * r) = (a : F) := by
        have h2 : (uK ^ 2) ^ r = Units.mk0 a ha := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
          exact (zpow_mod_orderOf (uK ^ 2) n).trans hn
        simpa [← pow_mul] using congrArg (fun u : Kˣ => (u.1 : F)) h2
      let D0 := mkTargetPerm K false (lam ^ 2) 1 (pow_ne_zero 2 hlam0) one_ne_zero
        (cj 0 - (lam : F) ^ 2 * cj 0) 0
      let D00 := mkTargetPerm K false 1 1 one_ne_zero one_ne_zero (-cj 0) 0 * D0 *
                 mkTargetPerm K false 1 1 one_ne_zero one_ne_zero (cj 0) 0
      have hD00 : D00 ∈ Gmax :=
        Gmax.mul_mem (Gmax.mul_mem (hT0 (-cj 0)) (hD_all 0 (Nat.zero_le _))) (hT0 (cj 0))
      have heq : D00 ^ r = mkTargetPerm K false a 1 ha one_ne_zero 0 0 := by
        have hD00_eq : ∀ p : Fin 2 × F, D00 p = match p.1 with
            | ⟨0, _⟩ => (0, (lam : F) ^ 2 * p.2)
            | ⟨1, _⟩ => (1, p.2) := fun ⟨b, x⟩ => by
          fin_cases b
          · simp [D00, D0, mkTargetPerm]; ring
          · simp [D00, D0, mkTargetPerm]
        have hpow : ∀ n : ℕ, ∀ p : Fin 2 × F, (D00 ^ n) p =
            match p.1 with | ⟨0, _⟩ => (0, (lam : F) ^ (2 * n) * p.2) | ⟨1, _⟩ => (1, p.2) := by
          intro n; induction n with
          | zero => intro ⟨b, x⟩; fin_cases b <;> simp
          | succ n ih =>
            intro ⟨b, x⟩; rw [pow_succ', Equiv.Perm.mul_apply, ih, hD00_eq]
            fin_cases b
            · simp [pow_mul]; ring
            · simp
        ext ⟨b, x⟩ <;> (rw [hpow]; fin_cases b <;> simp [mkTargetPerm, hr])
      rw [← heq]; exact Gmax.pow_mem hD00 r
    rintro g ⟨sw, a₀, a₁, b₀, b₁, ha₀, ha₁, hg⟩
    let mk0 := fun (a : K) (ha : a ≠ 0) (b : F) =>
      mkTargetPerm K false 1 1 one_ne_zero one_ne_zero b 0 *
      mkTargetPerm K false a 1 ha one_ne_zero 0 0
    have hmk0 : ∀ (a : K) (ha : a ≠ 0) (b : F), mk0 a ha b ∈ Gmax := fun a ha b =>
      Gmax.mul_mem (hT0 b) (hdiag0 a ha)
    have hfac : g =
        (if sw then swapG else 1) *
        mk0 a₀ ha₀ b₀ *
        (swapG * mk0 a₁ ha₁ b₁ * swapG) := by
      apply Equiv.ext; rintro ⟨i, x⟩
      cases sw <;> fin_cases i <;> simp [hg, mk0, swapG, mkTargetPerm]
    rw [hfac]
    refine Gmax.mul_mem (Gmax.mul_mem ?_ (hmk0 a₀ ha₀ b₀)) (Gmax.mul_mem (Gmax.mul_mem hswap_mem (hmk0 a₁ ha₁ b₁)) hswap_mem)
    cases sw <;> simp [hswap_mem]
  -- Part B: `maxSubgroup ≤ H` (via `even_omission_tree_gen` along the path in `S`-cycle coordinates!)
  have hH_ge : maxSubgroupPermSet B e ⊆ (H : Set (Equiv.Perm (pIm e))) := by
    obtain ⟨M, hM_eq⟩ := hL_odd -- `L = 2 * M + 1`
    let swapG : Equiv.Perm (Fin 2 × F) := mkTargetPerm K true 1 1 one_ne_zero one_ne_zero 0 0
    let edgeA : ZMod L → Equiv.Perm (Fin 2 × F) := fun i =>
      { toFun := fun p => match p.1 with
          | ⟨0, _⟩ => (0, Vperm p.2)
          | ⟨1, _⟩ => (1, uW i * p.2 + vW i)
        invFun := fun p => match p.1 with
          | ⟨0, _⟩ => (0, Vperm⁻¹ p.2)
          | ⟨1, _⟩ => (1, (uW i)⁻¹ * (p.2 - vW i))
        left_inv := fun ⟨b, x⟩ => by fin_cases b <;> simp [huW_ne i]
        right_inv := fun ⟨b, x⟩ => by fin_cases b <;> simp [huW_ne i] }
    have hedgeA_full : ∀ i : ZMod L, IsFullAffinePair (edgeA i) := fun i =>
      ⟨false, (lam : F), uW i, w - (lam : F) * w, vW i,
        by exact_mod_cast hlam0, huW_ne i, fun ⟨b, x⟩ => by
        fin_cases b
        · simp [edgeA, hV_apply]; ring
        · simp [edgeA, hV_apply]⟩
    have hswapG_full : IsFullAffinePair swapG :=
      ⟨true, 1, 1, 0, 0, one_ne_zero, one_ne_zero, fun ⟨b, x⟩ => by fin_cases b <;> simp [swapG, mkTargetPerm]⟩
    -- Composition of `W_{p(i)}` and `W_i` is `1`!
    have hW_comp : ∀ (i : ZMod L) (x : F),
        uW (pPerm i) * (uW i * x + vW i) + vW (pPerm i) = x := by
      intro i x
      have h1 := hW_idx i x
      have h2 := hW_idx (pPerm i) (uW i * x + vW i)
      have hpp : pPerm (pPerm i) = i := by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun p => p i) hpPerm_sq
      have h1' : idx.symm (some (uW i * x + vW i)) = pPerm (idx.symm (some x) + i) - pPerm i := by
        rw [← h1, Equiv.symm_apply_apply]
      rw [h1', sub_add_cancel,
        show pPerm (pPerm (idx.symm (some x) + i)) = idx.symm (some x) + i by
          simpa [Equiv.Perm.mul_apply] using congrArg (fun p => p (idx.symm (some x) + i)) hpPerm_sq,
        hpp, add_sub_cancel_right, Equiv.apply_symm_apply] at h2
      exact Option.some.inj h2.symm
    -- At `i`, `edgeA (pPerm i) * edgeA i = (V^2, 1) ∈ targetGroup K`!
    have hedgeA_pair_mem : ∀ i : ZMod L, edgeA (pPerm i) * edgeA i ∈ targetGroup K := fun i =>
      ⟨false, lam ^ 2, 1, w - (lam : F) ^ 2 * w, 0, pow_ne_zero 2 hlam0, one_ne_zero, fun ⟨b, x⟩ => by
        fin_cases b
        · simp [Equiv.Perm.mul_apply, edgeA, hV_apply]; ring
        · simp [Equiv.Perm.mul_apply, edgeA, hW_comp i x]⟩
    -- At the fixed point `pPerm i = i`, `uW i ^ 2 = 1`, so `uW i = 1 ∈ Kˣ` in char 2!
    have hedgeA_fix_mem : ∀ i : ZMod L, pPerm i = i → edgeA i ∈ targetGroup K := fun i hfix => by
      have hu2 : (uW i) ^ 2 = 1 := by
        have h0 := hW_comp i 0
        have h1 := hW_comp i 1
        rw [hfix] at h0 h1
        linear_combination h1 - h0
      have hu1 : uW i = 1 := by
        have : (uW i - 1) ^ 2 = 0 := by
          have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
          linear_combination hu2 - uW i * h2 + h2
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      exact ⟨false, lam, 1, w - (lam : F) * w, vW i, hlam0, one_ne_zero, fun ⟨b, x⟩ => by
        fin_cases b
        · simp [edgeA, hV_apply]; ring
        · simp [edgeA, hu1]⟩
    -- Path enumeration `cIdx : ℕ → ZMod L` and inverse `posOf : ZMod L → ℕ`
    let cIdx : ℕ → ZMod L := fun n =>
      if n % 2 = 0 then sIdx ((n / 2 : ℕ) : ZMod L)
      else sIdx (-((n / 2 : ℕ) : ZMod L) - 1)
    let posOf : ZMod L → ℕ := fun i =>
      let r := sIdx.symm i
      if r.val ≤ M then 2 * r.val else 2 * (L - 1 - r.val) + 1
    have hcIdx_posOf : ∀ i : ZMod L, cIdx (posOf i) = i := by
      intro i
      set r := sIdx.symm i
      have hi : i = sIdx r := (sIdx.apply_symm_apply i).symm
      rw [hi]; simp only [posOf, Equiv.symm_apply_apply, cIdx]
      by_cases hr : r.val ≤ M
      · rw [ite_eq_left hr, ite_eq_left (by omega : (2 * r.val) % 2 = 0)]
        have : 2 * r.val / 2 = r.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      · rw [ite_eq_right hr, ite_eq_right (by omega : (2 * (L - 1 - r.val) + 1) % 2 ≠ 0)]
        have : (2 * (L - 1 - r.val) + 1) / 2 = L - 1 - r.val := by omega
        rw [this]; congr 1
        have hlt : r.val < L := ZMod.val_lt r
        have hcast : ((L - 1 - r.val : ℕ) : ZMod L) = -(r : ZMod L) - 1 := by
          have : (L - 1 - r.val : ℕ) + r.val + 1 = L := by omega
          have := congrArg (fun n : ℕ => (n : ZMod L)) this
          push_cast at this; rw [ZMod.natCast_zmod_val] at this
          have hL0 : (L : ZMod L) = 0 := by simp
          rw [hL0] at this; linear_combination this
        rw [hcast]; ring
    have hposOf_0 : posOf (sIdx 0) = 0 := by simp [posOf]
    have hposOf_p : ∀ i : ZMod L,
        let n := posOf i
        (n = 2 * M ∧ pPerm i = i) ∨
        (n % 2 = 0 ∧ n < 2 * M ∧ posOf (pPerm i) = n + 1) ∨
        (n % 2 = 1 ∧ posOf (pPerm i) = n - 1) := by
      intro i
      set r := sIdx.symm i
      have hi : i = sIdx r := (sIdx.apply_symm_apply i).symm
      have hp_val : sIdx.symm (pPerm i) = -r - 1 := by
        rw [hi, hp_sIdx r, Equiv.symm_apply_apply]
      have hlt : r.val < L := ZMod.val_lt r
      by_cases hr : r.val ≤ M
      · by_cases hM_eq_r : r.val = M
        · left
          refine ⟨by simp [posOf, r, hM_eq_r], ?_⟩
          apply sIdx.symm.injective
          rw [hp_val]; apply ZMod.val_injective L
          have hsum : (-r - 1) = r := by
            have h1 : (r : ZMod L) + (r : ZMod L) + 1 = 0 := by
              rw [← ZMod.natCast_zmod_val r, hM_eq_r]
              have : (M + M + 1 : ℕ) = L := by omega
              have := congrArg (fun n : ℕ => (n : ZMod L)) this
              push_cast at this; simpa using this
            linear_combination -h1
          rw [hsum]
        · right; left
          have hr_lt : r.val < M := by omega
          have hneg_val : (-r - 1).val = L - 1 - r.val := by
            have hsum : ((-r - 1) : ZMod L) = ((L - 1 - r.val : ℕ) : ZMod L) := by
              have : (L - 1 - r.val : ℕ) + r.val + 1 = L := by omega
              have := congrArg (fun n : ℕ => (n : ZMod L)) this
              push_cast at this; rw [ZMod.natCast_zmod_val] at this
              have hL0 : (L : ZMod L) = 0 := by simp
              rw [hL0] at this; linear_combination -this
            rw [hsum, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hgt_M : ¬ ((-r - 1).val ≤ M) := by omega
          have hn1 : posOf i = 2 * r.val := by simp [posOf, r, hr]
          have hn2 : posOf (pPerm i) = 2 * (L - 1 - (L - 1 - r.val)) + 1 := by
            dsimp only [posOf]; rw [hp_val, ite_eq_right hgt_M, hneg_val]
          exact ⟨by omega, by omega, by omega⟩
      · right; right
        have hneg_val : (-r - 1).val = L - 1 - r.val := by
          have hsum : ((-r - 1) : ZMod L) = ((L - 1 - r.val : ℕ) : ZMod L) := by
            have : (L - 1 - r.val : ℕ) + r.val + 1 = L := by omega
            have := congrArg (fun n : ℕ => (n : ZMod L)) this
            push_cast at this; rw [ZMod.natCast_zmod_val] at this
            have hL0 : (L : ZMod L) = 0 := by simp
            rw [hL0] at this; linear_combination -this
          rw [hsum, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hle_M : (-r - 1).val ≤ M := by omega
        have hn1 : posOf i = 2 * (L - 1 - r.val) + 1 := by simp [posOf, r, hr]
        have hn2 : posOf (pPerm i) = 2 * (L - 1 - r.val) := by
          dsimp only [posOf]; rw [hp_val, ite_eq_left hle_M, hneg_val]
        exact ⟨by omega, by omega⟩
    have hposOf_neg : ∀ i : ZMod L,
        let n := posOf i
        (n = 0 ∧ -i = i) ∨
        (n % 2 = 1 ∧ posOf (-i) = n + 1) ∨
        (n % 2 = 0 ∧ 0 < n ∧ posOf (-i) = n - 1) := by
      intro i
      set r := sIdx.symm i
      have hi : i = sIdx r := (sIdx.apply_symm_apply i).symm
      have hn_val : sIdx.symm (-i) = -r := by
        rw [hi, hneg_sIdx r, Equiv.symm_apply_apply]
      have hlt : r.val < L := ZMod.val_lt r
      by_cases hr0 : r.val = 0
      · left
        have hr_eq0 : r = 0 := ZMod.val_injective L (by simp [hr0])
        exact ⟨by simp [posOf, r, hr0], by rw [hi, hr_eq0, hneg_sIdx, neg_zero]⟩
      · by_cases hr : r.val ≤ M
        · right; right
          have hneg_val : (-r).val = L - r.val := by
            rw [ZMod.neg_val, ite_eq_right (by intro h; exact hr0 (by simp [h]))]
          have hgt_M : ¬ ((-r).val ≤ M) := by omega
          have hn1 : posOf i = 2 * r.val := by simp [posOf, r, hr]
          have hn2 : posOf (-i) = 2 * (L - 1 - (L - r.val)) + 1 := by
            dsimp only [posOf]; rw [hn_val, ite_eq_right hgt_M, hneg_val]
          exact ⟨by omega, by omega, by omega⟩
        · right; left
          have hneg_val : (-r).val = L - r.val := by
            rw [ZMod.neg_val, ite_eq_right (by intro h; exact hr0 (by simp [h]))]
          have hle_M : (-r).val ≤ M := by omega
          have hn1 : posOf i = 2 * (L - 1 - r.val) + 1 := by simp [posOf, r, hr]
          have hn2 : posOf (-i) = 2 * (L - r.val) := by
            dsimp only [posOf]; rw [hn_val, ite_eq_left hle_M, hneg_val]
          exact ⟨by omega, by omega⟩
    -- Build `Tpath : ℕ → Equiv.Perm (Fin 2 × F)` along the path tree!
    let Tpath : ℕ → Equiv.Perm (Fin 2 × F) :=
      Nat.rec 1 fun n prev => (if n % 2 = 0 then edgeA (cIdx n) else swapG) * prev
    have hTpath_full : ∀ n : ℕ, IsFullAffinePair (Tpath n) := by
      intro n; induction n with
      | zero => exact fullAffine_one
      | succ n ih =>
        dsimp only [Tpath]
        by_cases hev : n % 2 = 0
        · rw [ite_eq_left hev]; exact fullAffine_mul (hedgeA_full _) ih
        · rw [ite_eq_right hev]; exact fullAffine_mul hswapG_full ih
    -- Raw shift `tRaw i` on `ZMod (2 * L)`: `(0, k) ↦ (0, k)`, `(1, k) ↦ (1, k + i)`
    let tRawProd : ZMod L → Equiv.Perm (ZMod 2 × ZMod L) := fun i =>
      { toFun := fun p => if p.1 = 0 then (0, p.2) else (1, p.2 + i)
        invFun := fun p => if p.1 = 0 then (0, p.2) else (1, p.2 - i)
        left_inv := fun ⟨b, k⟩ => by
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl
          · dsimp only; rw [ite_eq_left rfl]; dsimp only; rw [ite_eq_left rfl]
          · dsimp only; rw [ite_eq_right hz2_10]; dsimp only; rw [ite_eq_right hz2_10]; simp
        right_inv := fun ⟨b, k⟩ => by
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl
          · dsimp only; rw [ite_eq_left rfl]; dsimp only; rw [ite_eq_left rfl]
          · dsimp only; rw [ite_eq_right hz2_10]; dsimp only; rw [ite_eq_right hz2_10]; simp }
    let tRaw : ZMod L → Equiv.Perm (ZMod (2 * L)) := fun i =>
      crt.symm.toEquiv.permCongr (tRawProd i)
    have htRaw_crt : ∀ (i : ZMod L) (p : ZMod 2 × ZMod L),
        crt (tRaw i (crt.symm p)) = tRawProd i p := fun i p => by
      change crt (crt.symm (tRawProd i (crt (crt.symm p)))) = tRawProd i p
      rw [crt.apply_symm_apply, crt.apply_symm_apply]
    have htRaw_inv_crt : ∀ (i : ZMod L) (p : ZMod 2 × ZMod L),
        crt ((tRaw i)⁻¹ (crt.symm p)) = (tRawProd i)⁻¹ p := fun i p => by
      change crt (crt.symm ((tRawProd i)⁻¹ (crt (crt.symm p)))) = (tRawProd i)⁻¹ p
      rw [crt.apply_symm_apply, crt.apply_symm_apply]
    have htRawProd_0 : ∀ (i k : ZMod L), tRawProd i (0, k) = (0, k) := fun i k => by
      change (if (0 : ZMod 2) = 0 then (0, k) else (1, k + i)) = (0, k); rw [ite_eq_left rfl]
    have htRawProd_1 : ∀ (i k : ZMod L), tRawProd i (1, k) = (1, k + i) := fun i k => by
      change (if (1 : ZMod 2) = 0 then (0, k) else (1, k + i)) = (1, k + i); rw [ite_eq_right hz2_10]
    have htRawProd_inv_0 : ∀ (i k : ZMod L), (tRawProd i)⁻¹ (0, k) = (0, k) := fun i k => by
      change (if (0 : ZMod 2) = 0 then (0, k) else (1, k - i)) = (0, k); rw [ite_eq_left rfl]
    have htRawProd_inv_1 : ∀ (i k : ZMod L), (tRawProd i)⁻¹ (1, k) = (1, k - i) := fun i k => by
      change (if (1 : ZMod 2) = 0 then (0, k) else (1, k - i)) = (1, k - i); rw [ite_eq_right hz2_10]
    -- Extend `Equiv.Perm (Fin 2 × F)` to `Equiv.Perm (ZMod (2 * L))` fixing `0, L`
    let liftCoord : Equiv.Perm (Fin 2 × F) → Equiv.Perm (ZMod (2 * L)) := fun g =>
      { toFun := fun z => if hz : z ∈ evenActiveSet L then (coord0 (g (coord0.symm ⟨z, hz⟩))).1 else z
        invFun := fun z => if hz : z ∈ evenActiveSet L then (coord0 (g⁻¹ (coord0.symm ⟨z, hz⟩))).1 else z
        left_inv := fun z => by
          by_cases hz : z ∈ evenActiveSet L
          · simp [hz, (coord0 _).2]
          · simp [hz]
        right_inv := fun z => by
          by_cases hz : z ∈ evenActiveSet L
          · simp [hz, (coord0 _).2]
          · simp [hz] }
    have hliftCoord_one : liftCoord 1 = 1 := by
      ext z; by_cases hz : z ∈ evenActiveSet L <;> simp [liftCoord]
    have hcrt_0 : crt 0 = (0, 0) := crtEvenOdd_zero L ⟨M, hM_eq⟩
    have hcrt_L : crt (L : ZMod (2 * L)) = (1, 0) := crtEvenOdd_L L ⟨M, hM_eq⟩
    let tTree : ZMod (2 * L) → Equiv.Perm (ZMod (2 * L)) := fun j =>
      let p := crt j
      if p.1 = 1 then tRaw p.2 * liftCoord (Tpath (posOf p.2)) else 1
    have htTree_base : tTree (L : ZMod (2 * L)) = 1 := by
      have hs0 : sIdx 0 = 0 := by apply idx.injective; simp [sIdx, hidx_zero]
      have hL_fst : (crt (L : ZMod (2 * L))).1 = 1 := congrArg Prod.fst hcrt_L
      have hL_snd : (crt (L : ZMod (2 * L))).2 = 0 := congrArg Prod.snd hcrt_L
      change (if (crt (L : ZMod (2 * L))).1 = 1 then
        tRaw (crt (L : ZMod (2 * L))).2 * liftCoord (Tpath (posOf (crt (L : ZMod (2 * L))).2)) else 1) = 1
      rw [ite_eq_left hL_fst, hL_snd, ← hs0, hposOf_0, show Tpath 0 = 1 from rfl, hliftCoord_one, mul_one]
      apply Equiv.ext; intro z; apply crt.injective
      conv_lhs => rw [← crt.symm_apply_apply z]
      rw [htRaw_crt, Equiv.Perm.one_apply]
      rcases crt z with ⟨b, k⟩
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl
      · exact htRawProd_0 0 k
      · simp [htRawProd_1, hs0]
    let Pcrit : ZMod (2 * L) → Prop := fun j => (crt j).1 = 1
    have hP_base : Pcrit (L : ZMod (2 * L)) := congrArg Prod.fst hcrt_L
    have hP_A : ∀ j ∈ nonzeroMarks (2 * L), Pcrit j → Pcrit (A j) := by
      intro j _ hPj
      change (crt (A j)).1 = 1
      rw [← crt.symm_apply_apply j, hcrt_A]
      rcases hcj : crt j with ⟨b, k⟩
      have hb : b = 1 := by
        have := hPj; change (crt j).1 = 1 at this; rw [hcj] at this; exact this
      subst hb; rw [hAprod_1]
    have hP_B : ∀ j ∈ nonzeroMarks (2 * L), Pcrit j → Pcrit (-j) := by
      intro j _ hPj
      change (crt (-j)).1 = 1
      rw [map_neg, Prod.fst_neg]
      have : (crt j).1 = 1 := hPj
      rw [this]; decide
    have htTree_map : ∀ j ∈ D, Pcrit j → ∀ x : ZMod (2 * L),
        x ∈ evenActiveSet L ↔ tTree j x ≠ 0 ∧ tTree j x ≠ j := by
      intro j _ hPj x
      have hb : (crt j).1 = 1 := hPj
      simp only [tTree, ite_eq_left hb, Equiv.Perm.mul_apply]
      have htRaw_map : ∀ y : ZMod (2 * L),
          y ∈ evenActiveSet L ↔ tRaw (crt j).2 y ≠ 0 ∧ tRaw (crt j).2 y ≠ j := by
        intro y
        have h1 : tRaw (crt j).2 y = 0 ↔ y = 0 := by
          constructor
          · intro h; apply crt.injective
            rw [hcrt_0]
            have hc := congrArg crt h
            rw [hcrt_0, ← crt.symm_apply_apply y, htRaw_crt] at hc
            rcases hy : crt y with ⟨b, k⟩
            rw [hy] at hc
            rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl
            · rw [htRawProd_0] at hc; exact hc
            · rw [htRawProd_1] at hc; exact absurd (congrArg Prod.fst hc) hz2_10
          · rintro rfl; apply crt.injective
            rw [hcrt_0, ← crt.symm_apply_apply (0 : ZMod (2 * L)), htRaw_crt,
              hcrt_0, htRawProd_0]
        have h2 : tRaw (crt j).2 y = j ↔ y = (L : ZMod (2 * L)) := by
          constructor
          · intro h; apply crt.injective
            rw [hcrt_L]
            have hc := congrArg crt h
            rw [← crt.symm_apply_apply y, htRaw_crt] at hc
            rcases hy : crt y with ⟨b, k⟩
            rw [hy] at hc
            rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl
            · rw [htRawProd_0] at hc
              exact absurd ((congrArg Prod.fst hc).trans hb) hz2_10.symm
            · rw [htRawProd_1] at hc
              have hk : k + (crt j).2 = (crt j).2 := congrArg Prod.snd hc
              exact Prod.ext rfl (by linear_combination hk)
          · rintro rfl; apply crt.injective
            rw [← crt.symm_apply_apply (L : ZMod (2 * L)), htRaw_crt, hcrt_L, htRawProd_1, zero_add]
            exact Prod.ext hb.symm rfl
        exact ⟨fun ⟨h0, hL⟩ => ⟨mt h1.mp h0, mt h2.mp hL⟩, fun ⟨h0, hL⟩ => ⟨mt h1.mpr h0, mt h2.mpr hL⟩⟩
      rw [← htRaw_map]
      by_cases hx : x ∈ evenActiveSet L
      · simp [hx, liftCoord, (coord0 _).2]
      · simp [hx, liftCoord]
    -- Helper: `liftCoord` respects multiplication and inverses on `evenActiveSet L`
    have hlift_coord : ∀ (g : Equiv.Perm (Fin 2 × F)) (p : Fin 2 × F),
        liftCoord g (coord0 p).1 = (coord0 (g p)).1 := by
      intro g p; simp [liftCoord, (coord0 p).2]
    have hlift_inv_coord : ∀ (g : Equiv.Perm (Fin 2 × F)) (p : Fin 2 × F),
        (liftCoord g)⁻¹ (coord0 p).1 = (coord0 (g⁻¹ p)).1 := by
      intro g p
      apply (liftCoord g).injective
      change (liftCoord g) ((liftCoord g).symm (coord0 p).1) = (liftCoord g) (coord0 (g⁻¹ p)).1
      rw [(liftCoord g).apply_symm_apply, hlift_coord]
      exact congrArg (fun q => (coord0 q).1) (g.apply_symm_apply p).symm
    have hswapG_sq : swapG * swapG = 1 := by
      ext ⟨b, x⟩ <;> (fin_cases b <;> simp [swapG, mkTargetPerm])
    have hswapG_mem : swapG ∈ targetGroup K :=
      ⟨true, 1, 1, 0, 0, one_ne_zero, one_ne_zero, fun _ => rfl⟩
    let coordEquiv : Equiv.Perm (Fin 2 × F) ≃* Equiv.Perm (evenActiveSet L) :=
      { toEquiv := coord0.permCongr
        map_mul' := fun σ τ => by ext q; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }
    have hmem_map : ∀ (g : Equiv.Perm (Fin 2 × F)), g ∈ targetGroup K →
        ∀ (π : Equiv.Perm (ZMod N)) (hπ : ∀ x, x ∈ evenActiveSet L ↔ π x ∈ evenActiveSet L),
        (∀ p : Fin 2 × F, π (coord0 p).1 = (coord0 (g p)).1) →
        restrictActive π hπ ∈ (targetGroup K).map coordEquiv.toMonoidHom := by
      intro g hg π hπ heq
      refine ⟨g, hg, ?_⟩
      ext ⟨x, hx⟩
      obtain ⟨p, hp⟩ := coord0.surjective ⟨x, hx⟩
      have hx' : x = (coord0 p).1 := congrArg Subtype.val hp.symm
      subst hx'
      simpa [restrictActive, coordEquiv, Equiv.permCongr_apply] using (heq p).symm
    -- Apply `even_omission_tree_gen`!
    intro σ hσ
    obtain ⟨word, hword⟩ := (maxSubgroupPermSet_iff_words he hfinI σ).mp hσ
    let τ : Equiv.Perm (Fin 2 × F) := hlift.symm σ
    let π : Equiv.Perm (ZMod N) := liftCoord τ
    have hπ_pres : ∀ x, x ∈ evenActiveSet L ↔ π x ∈ evenActiveSet L := fun x => by
      by_cases hx : x ∈ evenActiveSet L <;> simp [π, liftCoord, hx, (coord0 _).2]
    have hπ_word : ∀ x ∈ evenActiveSet L, evalWord B (Sum.inl x) word = some (Sum.inl (π x)) := by
      intro x hx
      have h1 := hword (eqI (coord0.symm ⟨x, hx⟩))
      have hσeq : eqI (τ (coord0.symm ⟨x, hx⟩)) = σ (eqI (coord0.symm ⟨x, hx⟩)) := by
        simp [τ, hlift, Equiv.permCongr_apply]
      have hx_eq : (eqI (coord0.symm ⟨x, hx⟩)).1 = Sum.inl x := by simp [eqI]
      have hπ_eq : (σ (eqI (coord0.symm ⟨x, hx⟩))).1 = Sum.inl (π x) := by
        rw [← hσeq]; simp [eqI, π, liftCoord, hx]
      rw [← hx_eq, ← hπ_eq]; exact h1
    have hmem_G : restrictActive π hπ_pres ∈
        (targetGroup K).map coordEquiv.toMonoidHom := by
      refine even_omission_tree_gen L (by omega) A hA0 ord hord_pos hAord
        Pcrit hP_base hP_A hP_B tTree htTree_base htTree_map
        ((targetGroup K).map coordEquiv.toMonoidHom) ?_ ?_ π hπ_pres ⟨word, hπ_word⟩
      · -- `A`-return at `j` with `(crt j).1 = 1`
        intro j _ hPj hpres
        set i : ZMod L := (crt j).2
        have hAj_fst : (crt (A j)).1 = 1 := by
          rw [← crt.symm_apply_apply j, hcrt_A]
          rcases hcj : crt j with ⟨b, k⟩
          have hb : b = 1 := by
            have := hPj; change (crt j).1 = 1 at this; rw [hcj] at this; exact this
          subst hb; rw [hAprod_1]
        have hAj_snd : (crt (A j)).2 = pPerm i := by
          rw [← crt.symm_apply_apply j, hcrt_A]
          rcases hcj : crt j with ⟨b, k⟩
          have hb : b = 1 := by
            have := hPj; change (crt j).1 = 1 at this; rw [hcj] at this; exact this
          have hk : k = i := by
            have : (crt j).2 = i := rfl; rw [hcj] at this; exact this
          subst hb; rw [hAprod_1, hk]
        have hrawA : ∀ p : Fin 2 × F,
            ((tRaw (pPerm i))⁻¹ * A * tRaw i) (coord0 p).1 = (coord0 (edgeA i p)).1 := by
          intro ⟨b, x⟩
          apply crt.injective
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          change crt ((tRaw (pPerm i))⁻¹ (A (tRaw i (crt.symm (b, idx.symm (some x)))))) =
            crt (coord0 (edgeA i (b, x))).1
          rw [← crt.symm_apply_apply (A _), htRaw_inv_crt, ← crt.symm_apply_apply (tRaw i _),
            hcrt_A, htRaw_crt]
          rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
          · have hrhs : crt (coord0 (edgeA i (0, x))).1 = (0, idx.symm (some (Vperm x))) := by
              change crt (crt.symm (0, idx.symm (some (Vperm x)))) = _; exact crt.apply_symm_apply _
            rw [hrhs]; change (tRawProd (pPerm i))⁻¹ (Aprod (tRawProd i (0, idx.symm (some x)))) = _
            rw [htRawProd_0, hAprod_0, htRawProd_inv_0]
            refine Prod.ext rfl ?_
            change idx.symm (Vopt (idx (idx.symm (some x)))) = idx.symm (some (Vperm x))
            rw [idx.apply_symm_apply]; rfl
          · have hrhs : crt (coord0 (edgeA i (1, x))).1 = (1, idx.symm (some (uW i * x + vW i))) := by
              change crt (crt.symm (1, idx.symm (some (uW i * x + vW i)))) = _; exact crt.apply_symm_apply _
            rw [hrhs]; change (tRawProd (pPerm i))⁻¹ (Aprod (tRawProd i (1, idx.symm (some x)))) = _
            rw [htRawProd_1, hAprod_1, htRawProd_inv_1]
            refine Prod.ext rfl ?_
            have := congrArg idx.symm (hW_idx i x)
            simp only [Equiv.symm_apply_apply] at this
            rw [← this]
        have hconjA : ∀ p : Fin 2 × F,
            ((tTree (A j))⁻¹ * A * tTree j) (coord0 p).1 =
              (coord0 (((Tpath (posOf (pPerm i)))⁻¹ * edgeA i * Tpath (posOf i)) p)).1 := by
          intro p
          change ((if (crt (A j)).1 = 1 then tRaw (crt (A j)).2 * liftCoord (Tpath (posOf (crt (A j)).2)) else 1)⁻¹ *
            A * (if (crt j).1 = 1 then tRaw (crt j).2 * liftCoord (Tpath (posOf (crt j).2)) else 1)) (coord0 p).1 = _
          have hi_eq : (crt j).2 = i := rfl
          rw [ite_eq_left hPj, ite_eq_left hAj_fst, hAj_snd, hi_eq, mul_inv_rev,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            hlift_coord]
          have hstep := hrawA (Tpath (posOf i) p)
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hstep
          rw [hstep, hlift_inv_coord]
          rfl
        refine hmem_map _ ?_ _ hpres hconjA
        rcases hposOf_p i with ⟨_, hfix⟩ | ⟨hev, _, hnext⟩ | ⟨hodd1, hprev⟩
        · rw [hfix]
          exact targetGroup_normal_in_fullAffine K (hedgeA_fix_mem i hfix)
            (fun ⟨b, _⟩ => by fin_cases b <;> rfl) (hTpath_full (posOf i))
        · rw [hnext]
          have hTstep : Tpath (posOf i + 1) = edgeA i * Tpath (posOf i) := by
            dsimp only [Tpath]; simp [hev, hcIdx_posOf i]
          rw [hTstep]
          have : (edgeA i * Tpath (posOf i))⁻¹ * edgeA i * Tpath (posOf i) = 1 := by group
          rw [this]; exact (targetGroup K).one_mem
        · set n0 := posOf i - 1
          have hn_eq : posOf i = n0 + 1 := by omega
          have hn0_even : n0 % 2 = 0 := by omega
          have hc_eq : cIdx n0 = pPerm i := by rw [← hprev, hcIdx_posOf]
          have hTstep : Tpath (posOf i) = edgeA (pPerm i) * Tpath n0 := by
            rw [hn_eq]; dsimp only [Tpath]; simp [hn0_even, hc_eq]
          rw [hprev, hTstep]
          have hre : (Tpath n0)⁻¹ * edgeA i * (edgeA (pPerm i) * Tpath n0) =
              (Tpath n0)⁻¹ * (edgeA i * edgeA (pPerm i)) * Tpath n0 := by group
          rw [hre]
          have hpair : edgeA i * edgeA (pPerm i) ∈ targetGroup K := by
            have := hedgeA_pair_mem (pPerm i)
            have hpp : pPerm (pPerm i) = i := by
              simpa [Equiv.Perm.mul_apply] using congrArg (fun p => p i) hpPerm_sq
            rwa [hpp] at this
          exact targetGroup_normal_in_fullAffine K hpair
            (fun ⟨b, _⟩ => by fin_cases b <;> rfl) (hTpath_full n0)
      · -- `B`-return at `j` with `(crt j).1 = 1`
        intro j _ hPj hpres
        set i : ZMod L := (crt j).2
        have hnj_fst : (crt (-j)).1 = 1 := by
          rw [map_neg, Prod.fst_neg]; have : (crt j).1 = 1 := hPj; rw [this]; decide
        have hnj_snd : (crt (-j)).2 = -i := by rw [map_neg]; rfl
        have hrawB : ∀ p : Fin 2 × F,
            ((tRaw (-i))⁻¹ * Equiv.addRight (-j) * tRaw i) (coord0 p).1 = (coord0 (swapG p)).1 := by
          intro ⟨b, x⟩
          apply crt.injective
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
          change crt ((tRaw (-i))⁻¹ (tRaw i (crt.symm (b, idx.symm (some x))) + -j)) =
            crt (coord0 (swapG (b, x))).1
          rw [← crt.symm_apply_apply (tRaw i _ + -j), htRaw_inv_crt, map_add, map_neg,
            ← crt.symm_apply_apply (tRaw i _), htRaw_crt]
          have hcj : crt j = (1, i) := Prod.ext hPj rfl
          rw [hcj]
          rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) b with rfl | rfl
          · have hrhs : crt (coord0 (swapG (0, x))).1 = (1, idx.symm (some x)) := by
              have hsw : swapG (0, x) = (1, x) := by simp [swapG, mkTargetPerm]
              rw [hsw]; exact crt.apply_symm_apply _
            rw [hrhs, crt.apply_symm_apply]
            change (tRawProd (-i))⁻¹ (tRawProd i (0, idx.symm (some x)) + -(1, i)) = _
            rw [htRawProd_0]
            have hadd : ((0 : ZMod 2), idx.symm (some x)) + -(1, i) = (1, idx.symm (some x) - i) := by
              apply Prod.ext
              · change (0 : ZMod 2) + -1 = 1; decide
              · change idx.symm (some x) + -i = idx.symm (some x) - i; ring
            rw [hadd, htRawProd_inv_1]; exact Prod.ext rfl (by ring)
          · have hrhs : crt (coord0 (swapG (1, x))).1 = (0, idx.symm (some x)) := by
              have hsw : swapG (1, x) = (0, x) := by simp [swapG, mkTargetPerm]
              rw [hsw]; exact crt.apply_symm_apply _
            rw [hrhs, crt.apply_symm_apply]
            change (tRawProd (-i))⁻¹ (tRawProd i (1, idx.symm (some x)) + -(1, i)) = _
            rw [htRawProd_1]
            have hadd : ((1 : ZMod 2), idx.symm (some x) + i) + -(1, i) = (0, idx.symm (some x)) := by
              apply Prod.ext
              · change (1 : ZMod 2) + -1 = 0; decide
              · change idx.symm (some x) + i + -i = idx.symm (some x); ring
            rw [hadd, htRawProd_inv_0]
        have hconjB : ∀ p : Fin 2 × F,
            ((tTree (-j))⁻¹ * Equiv.addRight (-j) * tTree j) (coord0 p).1 =
              (coord0 (((Tpath (posOf (-i)))⁻¹ * swapG * Tpath (posOf i)) p)).1 := by
          intro p
          change ((if (crt (-j)).1 = 1 then tRaw (crt (-j)).2 * liftCoord (Tpath (posOf (crt (-j)).2)) else 1)⁻¹ *
            Equiv.addRight (-j) * (if (crt j).1 = 1 then tRaw (crt j).2 * liftCoord (Tpath (posOf (crt j).2)) else 1)) (coord0 p).1 = _
          have hi_eq : (crt j).2 = i := rfl
          rw [ite_eq_left hPj, ite_eq_left hnj_fst, hnj_snd, hi_eq, mul_inv_rev,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            hlift_coord]
          have hstep := hrawB (Tpath (posOf i) p)
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hstep
          rw [hstep, hlift_inv_coord]
          rfl
        refine hmem_map _ ?_ _ hpres hconjB
        rcases hposOf_neg i with ⟨h0, hfix⟩ | ⟨hodd1, hnext⟩ | ⟨hev, hpos, hprev⟩
        · rw [hfix, h0]
          simpa [Tpath] using hswapG_mem
        · rw [hnext]
          have hTstep : Tpath (posOf i + 1) = swapG * Tpath (posOf i) := by
            dsimp only [Tpath]; simp [hodd1]
          rw [hTstep]
          have : (swapG * Tpath (posOf i))⁻¹ * swapG * Tpath (posOf i) = 1 := by group
          rw [this]; exact (targetGroup K).one_mem
        · set n0 := posOf i - 1
          have hn_eq : posOf i = n0 + 1 := by omega
          have hn0_odd : n0 % 2 ≠ 0 := by omega
          have hTstep : Tpath (posOf i) = swapG * Tpath n0 := by
            rw [hn_eq]; dsimp only [Tpath]; simp [hn0_odd]
          rw [hprev, hTstep]
          have hre : (Tpath n0)⁻¹ * swapG * (swapG * Tpath n0) =
              (Tpath n0)⁻¹ * (swapG * swapG) * Tpath n0 := by group
          rw [hre, hswapG_sq, mul_one, inv_mul_cancel]
          exact (targetGroup K).one_mem
    obtain ⟨g, hg, hgeq⟩ := hmem_G
    refine ⟨g, hg, ?_⟩
    ext q
    obtain ⟨p, rfl⟩ := eqI.surjective q
    have h1 := congrArg (fun f : Equiv.Perm (evenActiveSet L) => (f (coord0 p)).1) hgeq
    have h2 : (hlift g (eqI p)).1 = Sum.inl (coord0 (g p)).1 := by
      simp [hlift, eqI, Equiv.permCongr_apply]
    have h3 : (σ (eqI p)).1 = Sum.inl (π (coord0 p).1) := by
      have : eqI (τ p) = σ (eqI p) := by simp [τ, hlift, Equiv.permCongr_apply]
      rw [← this]; simp [eqI, π, liftCoord, (coord0 p).2]
    rw [h2, h3] at *
    exact congrArg Sum.inl (by simpa [restrictActive, coordEquiv, Equiv.permCongr_apply] using h1)
  have hH_eq : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet B e :=
    Set.Subset.antisymm hH_le hH_ge
  have htrans : IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) := by
    intro x y
    obtain ⟨⟨bx, fx⟩, rfl⟩ := eqI.surjective x
    obtain ⟨⟨by_, fy⟩, rfl⟩ := eqI.surjective y
    let sw : Bool := bx != by_
    let g := mkTargetPerm K sw 1 1 one_ne_zero one_ne_zero (fy - fx) (fy - fx)
    refine ⟨hlift g, ⟨g, ⟨sw, 1, 1, fy - fx, fy - fx, one_ne_zero, one_ne_zero, fun _ => rfl⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    have heq : (hlift g) (eqI (bx, fx)) = eqI (g (bx, fx)) := by
      simp [hlift, Equiv.permCongr_apply]
    rw [heq]; congr 1; fin_cases bx <;> fin_cases by_ <;> simp [g, sw, mkTargetPerm]
  -- Exact group isomorphisms and minimum generator count `k`!
  let isoTarget : H ≃* targetGroup K := (hlift.subgroupMap (targetGroup K)).symm
  let isoMon : H ≃* monomialAffineGroup K := isoTarget.trans (targetToMonomialEquiv K)
  have hrank_mon : HasMinGenCount (monomialAffineGroup K) k :=
    monomialAffineGroup_minGenCount K k hk hdim (by rw [hcardK]; omega)
  have hrank_H : HasMinGenCount H k :=
    hasMinGenCount_of_subgroupMulEquiv (monomialAffineGroup K) H isoMon.symm hrank_mon
  exact ⟨X, F, inferInstance, inferInstance, K, inferInstance,
    hX_card, hX_bifix, hcardK, hcardF, hdim,
    ZMod N ⊕ Fin (N - 2), inferInstance, B, e, H,
    htrim, he, hdeg_2q, hH_eq, htrans, ⟨isoTarget⟩, ⟨isoMon⟩, hrank_H⟩

end FiniteGroupRankConjecture
