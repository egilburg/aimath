module

public import Mathlib.Tactic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Cyclic Tilings of `ZMod n`

Basic theory of direct-sum tilings `U ⊕ V = ZMod n`, including:
- Equivalence with cardinality + surjectivity / injectivity (`zmodTiling_iff_card_and_surj`,
  `zmodTiling_iff_card_and_inj`),
- Translation, unit dilation (`ZModTiling.mul_unit`), and difference-set disjointness
  (`ZModTiling.diff_disjoint`),
- **Sands' Multiplier Lemma** (`ZModTiling.mul_prime_left`, `ZModTiling.mul_coprime_left`,
  `ZModTiling.mul_coprime_right`), proved via Frobenius in `(ZMod p)[ZMod n]`,
- Polynomial characterization modulo `X ^ n - 1` (`ZModTiling.poly_sub_geom_dvd`).
-/

@[expose] public section

namespace ShorAndStrongTriangle

/-- Direct sum tiling `U ⊕ V = ZMod n`: every residue in `ZMod n` has a unique representation
    `u + v` with `u ∈ U` and `v ∈ V` (and equivalently `U.card * V.card = n` with injective addition). -/
def ZModTiling (n : ℕ) (U V : Finset (ZMod n)) : Prop :=
  ∀ g : ZMod n, ∃! p : ZMod n × ZMod n, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 + p.2 = g

theorem ZModTiling.comm {n : ℕ} {U V : Finset (ZMod n)} (h : ZModTiling n U V) :
    ZModTiling n V U := by
  intro g
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, huniq⟩ := h g
  refine ⟨(v, u), ⟨hv, hu, by rw [add_comm, huv]⟩, ?_⟩
  rintro ⟨v', u'⟩ ⟨hv', hu', hvu'⟩
  have hpair := huniq (u', v') ⟨hu', hv', by rw [add_comm, hvu']⟩
  exact Prod.ext (congrArg Prod.snd hpair) (congrArg Prod.fst hpair)

theorem ZModTiling.inj {n : ℕ} {U V : Finset (ZMod n)} (h : ZModTiling n U V)
    {u₁ u₂ v₁ v₂ : ZMod n} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (heq : u₁ + v₁ = u₂ + v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨p, _, huniq⟩ := h (u₂ + v₂)
  have h1 : (u₁, v₁) = p := huniq (u₁, v₁) ⟨hu₁, hv₁, heq⟩
  have h2 : (u₂, v₂) = p := huniq (u₂, v₂) ⟨hu₂, hv₂, rfl⟩
  have h12 : (u₁, v₁) = (u₂, v₂) := h1.trans h2.symm
  exact ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩

theorem ZModTiling.card_mul {n : ℕ} [NeZero n] {U V : Finset (ZMod n)} (h : ZModTiling n U V) :
    U.card * V.card = n := by
  have hinj : Set.InjOn (fun p : ZMod n × ZMod n => p.1 + p.2) (U ×ˢ V : Finset (ZMod n × ZMod n)) := by
    rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    obtain ⟨hu, hv⟩ := h.inj h1.1 h2.1 h1.2 h2.2 heq
    exact Prod.ext hu hv
  have himg : (U ×ˢ V).image (fun p : ZMod n × ZMod n => p.1 + p.2) = Finset.univ := by
    ext g
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, iff_true]
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, _⟩ := h g
    exact ⟨(u, v), ⟨hu, hv⟩, huv⟩
  calc
    U.card * V.card = (U ×ˢ V).card := (Finset.card_product U V).symm
    _ = ((U ×ˢ V).image (fun p : ZMod n × ZMod n => p.1 + p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (Finset.univ : Finset (ZMod n)).card := by rw [himg]
    _ = n := ZMod.card n

theorem ZModTiling.card_pos_left {n : ℕ} [NeZero n] {U V : Finset (ZMod n)} (h : ZModTiling n U V) :
    0 < U.card := by
  have hpos : 0 < U.card * V.card := h.card_mul.symm ▸ NeZero.pos n
  exact Nat.pos_of_mul_pos_right hpos

theorem ZModTiling.card_pos_right {n : ℕ} [NeZero n] {U V : Finset (ZMod n)} (h : ZModTiling n U V) :
    0 < V.card :=
  h.comm.card_pos_left

theorem zmodTiling_iff_card_and_surj {n : ℕ} [NeZero n] {U V : Finset (ZMod n)} :
    ZModTiling n U V ↔ U.card * V.card = n ∧ ∀ g : ZMod n, ∃ u ∈ U, ∃ v ∈ V, u + v = g := by
  constructor
  · intro h
    refine ⟨h.card_mul, fun g => ?_⟩
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, _⟩ := h g
    exact ⟨u, hu, v, hv, huv⟩
  · rintro ⟨hcard, hsurj⟩
    have himg : (U ×ˢ V).image (fun p : ZMod n × ZMod n => p.1 + p.2) = Finset.univ := by
      ext g
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, iff_true]
      obtain ⟨u, hu, v, hv, huv⟩ := hsurj g
      exact ⟨(u, v), ⟨hu, hv⟩, huv⟩
    have hcard_eq : ((U ×ˢ V).image (fun p : ZMod n × ZMod n => p.1 + p.2)).card = (U ×ˢ V).card := by
      rw [himg, Finset.card_univ, ZMod.card, Finset.card_product, hcard]
    have hinj := Finset.card_image_iff.mp hcard_eq
    intro g
    obtain ⟨u, hu, v, hv, huv⟩ := hsurj g
    refine ⟨(u, v), ⟨hu, hv, huv⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
    exact hinj (Finset.mem_product.mpr ⟨hu', hv'⟩) (Finset.mem_product.mpr ⟨hu, hv⟩) (huv'.trans huv.symm)

theorem zmodTiling_iff_card_and_inj {n : ℕ} [NeZero n] {U V : Finset (ZMod n)} :
    ZModTiling n U V ↔ U.card * V.card = n ∧
      ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ v₁ ∈ V, ∀ v₂ ∈ V, u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    exact ⟨h.card_mul, fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ heq => h.inj hu₁ hu₂ hv₁ hv₂ heq⟩
  · rintro ⟨hcard, hinj⟩
    have hinjOn : Set.InjOn (fun p : ZMod n × ZMod n => p.1 + p.2) (U ×ˢ V : Finset (ZMod n × ZMod n)) := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      obtain ⟨hu, hv⟩ := hinj u₁ h1.1 u₂ h2.1 v₁ h1.2 v₂ h2.2 heq
      exact Prod.ext hu hv
    have himg : (U ×ˢ V).image (fun p : ZMod n × ZMod n => p.1 + p.2) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinjOn, Finset.card_product, hcard, ZMod.card]
    rw [zmodTiling_iff_card_and_surj]
    refine ⟨hcard, fun g => ?_⟩
    have hg : g ∈ (U ×ˢ V).image (fun p : ZMod n × ZMod n => p.1 + p.2) := himg ▸ Finset.mem_univ g
    rw [Finset.mem_image] at hg
    obtain ⟨⟨u, v⟩, huv_mem, huv⟩ := hg
    rw [Finset.mem_product] at huv_mem
    exact ⟨u, huv_mem.1, v, huv_mem.2, huv⟩

/-- Translation preserves tiling. -/
theorem ZModTiling.translate_left {n : ℕ} {U V : Finset (ZMod n)} (h : ZModTiling n U V) (c : ZMod n) :
    ZModTiling n (U.image (· + c)) V := by
  intro g
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, huniq⟩ := h (g - c)
  refine ⟨(u + c, v), ⟨Finset.mem_image_of_mem _ hu, hv, ?_⟩, ?_⟩
  · rw [add_right_comm, huv, sub_add_cancel]
  · rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
    rw [Finset.mem_image] at hu'
    obtain ⟨u₀, hu₀, rfl⟩ := hu'
    have hpair := huniq (u₀, v') ⟨hu₀, hv', by
      rw [← huv', add_right_comm, add_sub_cancel_right]⟩
    rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    rfl

theorem ZModTiling.translate_right {n : ℕ} {U V : Finset (ZMod n)} (h : ZModTiling n U V) (c : ZMod n) :
    ZModTiling n U (V.image (· + c)) :=
  (h.comm.translate_left c).comm

/-- Unit dilation (multiplying both factors by `r` coprime to `n`) preserves tiling. -/
theorem ZModTiling.mul_unit {n : ℕ} [NeZero n] {U V : Finset (ZMod n)} (h : ZModTiling n U V)
    {r : ℕ} (hr : Nat.Coprime r n) :
    ZModTiling n (U.image (fun x => (r : ZMod n) * x)) (V.image (fun x => (r : ZMod n) * x)) := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime r hr
  have hu_coe : (u : ZMod n) = (r : ZMod n) := ZMod.coe_unitOfCoprime r hr
  have hu_inv : (u : ZMod n) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv_u : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (u : ZMod n) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  intro g
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := h (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * g)
  refine ⟨((r : ZMod n) * a, (r : ZMod n) * b),
    ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, ?_⟩, ?_⟩
  · rw [← mul_add, hab, ← hu_coe, ← mul_assoc, hu_inv, one_mul]
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rw [Finset.mem_image] at hx hy
    obtain ⟨a', ha', rfl⟩ := hx
    obtain ⟨b', hb', rfl⟩ := hy
    have hab' : a' + b' = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * g := by
      calc
        a' + b' = (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (u : ZMod n)) * (a' + b') := by
          rw [hinv_u, one_mul]
        _ = ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * g := by
          rw [mul_assoc, hu_coe, mul_add, hxy]
    have hpair := huniq (a', b') ⟨ha', hb', hab'⟩
    rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    rfl

/-- Difference sets `(U - U) \ {0}` and `(V - V) \ {0}` are disjoint. -/
theorem ZModTiling.diff_disjoint {n : ℕ} {U V : Finset (ZMod n)} (h : ZModTiling n U V)
    {u₁ u₂ v₁ v₂ : ZMod n} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (hdiff : u₁ - u₂ = v₁ - v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have heq : u₁ + v₂ = u₂ + v₁ := by
    rw [sub_eq_sub_iff_add_eq_add] at hdiff
    rw [add_comm u₂ v₁]
    exact hdiff
  obtain ⟨hu, hv⟩ := h.inj hu₁ hu₂ hv₂ hv₁ heq
  exact ⟨hu, hv.symm⟩

section SandsHelper

private noncomputable def indAlg (R : Type*) [Semiring R] {n : ℕ} (U : Finset (ZMod n)) :
    AddMonoidAlgebra R (ZMod n) :=
  ∑ u ∈ U, AddMonoidAlgebra.single u (1 : R)

private noncomputable def univAlg (R : Type*) [Semiring R] (n : ℕ) [NeZero n] :
    AddMonoidAlgebra R (ZMod n) :=
  indAlg R (Finset.univ : Finset (ZMod n))

private lemma coeff_indAlg {R : Type*} [Semiring R] {n : ℕ} (U : Finset (ZMod n)) (g : ZMod n) :
    (indAlg R U).coeff g = if g ∈ U then 1 else 0 := by
  classical
  simp only [indAlg, AddMonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq]

private lemma coeff_univAlg {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (g : ZMod n) :
    (univAlg R n).coeff g = 1 := by
  simp [univAlg, coeff_indAlg]

private lemma single_mul_univAlg {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (u : ZMod n) :
    AddMonoidAlgebra.single u (1 : R) * univAlg R n = univAlg R n := by
  ext g
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_univAlg, coeff_univAlg]

private lemma indAlg_mul_univAlg {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (U : Finset (ZMod n)) :
    indAlg R U * univAlg R n = (U.card : R) • univAlg R n := by
  rw [indAlg, Finset.sum_mul]
  simp only [single_mul_univAlg, Finset.sum_const]
  ext g
  rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_univAlg,
    nsmul_eq_mul, smul_eq_mul, mul_one]

private lemma indAlg_pow_mul_univAlg {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    (U : Finset (ZMod n)) :
    ∀ k : ℕ, (indAlg R U) ^ k * univAlg R n = ((U.card : R) ^ k) • univAlg R n
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_assoc, indAlg_pow_mul_univAlg U k, mul_smul_comm, indAlg_mul_univAlg,
      smul_smul, pow_succ]

private lemma indAlg_mul_indAlg_eq_univAlg {n : ℕ} [NeZero n] {U V : Finset (ZMod n)}
    (hUV : ZModTiling n U V) :
    indAlg ℕ U * indAlg ℕ V = univAlg ℕ n := by
  classical
  ext g
  rw [coeff_univAlg, indAlg, indAlg, Finset.sum_mul]
  simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul,
    AddMonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [eq_comm (a := g)]
  have hsum : (∑ x ∈ U, ∑ x_1 ∈ V, if x + x_1 = g then (1 : ℕ) else 0) =
      ((U ×ˢ V).filter (fun p : ZMod n × ZMod n => p.1 + p.2 = g)).card := by
    rw [Finset.card_filter, Finset.sum_product]
  rw [hsum, Finset.card_eq_one]
  obtain ⟨p, hp, huniq⟩ := hUV g
  refine ⟨p, ?_⟩
  ext q
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hq1, hq2⟩, hq3⟩
    exact huniq q ⟨hq1, hq2, hq3⟩
  · rintro rfl
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩

private lemma charP_addMonoidAlgebra {R M : Type*} [Semiring R] [AddMonoid M] (p : ℕ)
    [CharP R p] : CharP (AddMonoidAlgebra R M) p := by
  refine ⟨fun k => ?_⟩
  rw [← CharP.cast_eq_zero_iff R p k]
  constructor
  · intro hk
    have h0 := congrArg (fun f : AddMonoidAlgebra R M => f.coeff 0) hk
    simpa [AddMonoidAlgebra.coeff_natCast] using h0
  · intro hk
    ext m
    simp [AddMonoidAlgebra.coeff_natCast, hk]

end SandsHelper

/-- **Sands' Prime Multiplier Lemma**: if `U ⊕ V = ZMod n` and prime `p ∤ U.card`, then
    `(p * U) ⊕ V = ZMod n` and `x ↦ p * x` is injective on `U`. -/
theorem ZModTiling.mul_prime_left {n p : ℕ} [NeZero n] (hp : Nat.Prime p)
    {U V : Finset (ZMod n)} (hUV : ZModTiling n U V) (hcop : ¬ p ∣ U.card) :
    ZModTiling n (U.image (fun x => (p : ZMod n) * x)) V ∧
      (U.image (fun x => (p : ZMod n) * x)).card = U.card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (AddMonoidAlgebra (ZMod p) (ZMod n)) p := charP_addMonoidAlgebra p
  let P : AddMonoidAlgebra ℕ (ZMod n) :=
    ∑ u ∈ U, AddMonoidAlgebra.single ((p : ZMod n) * u) (1 : ℕ)
  let c : ZMod n → ℕ := fun g => (P * indAlg ℕ V).coeff g
  have hc_def : ∀ g : ZMod n,
      c g = ∑ u ∈ U, ∑ v ∈ V, if (p : ZMod n) * u + v = g then (1 : ℕ) else 0 := by
    intro g
    dsimp [c, P, indAlg]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul,
      AddMonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
  have hc_sum : ∑ g : ZMod n, c g = n := by
    simp_rw [hc_def]
    rw [Finset.sum_comm]
    have h1 : ∀ u ∈ U, ∑ g : ZMod n, ∑ v ∈ V, (if (p : ZMod n) * u + v = g then (1 : ℕ) else 0) =
        V.card := by
      intro u _
      rw [Finset.sum_comm]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hUV.card_mul]
  let φ : AddMonoidAlgebra ℕ (ZMod n) →+* AddMonoidAlgebra (ZMod p) (ZMod n) :=
    AddMonoidAlgebra.mapRingHom (ZMod n) (Nat.castRingHom (ZMod p))
  have hφ_indU : φ (indAlg ℕ U) = indAlg (ZMod p) U := by
    simp [φ, indAlg, map_sum, AddMonoidAlgebra.mapRingHom_single]
  have hφ_indV : φ (indAlg ℕ V) = indAlg (ZMod p) V := by
    simp [φ, indAlg, map_sum, AddMonoidAlgebra.mapRingHom_single]
  have hφ_univ : φ (univAlg ℕ n) = univAlg (ZMod p) n := by
    simp [φ, univAlg, indAlg, map_sum, AddMonoidAlgebra.mapRingHom_single]
  have hφ_P : φ P = (indAlg (ZMod p) U) ^ p := by
    rw [indAlg, sum_pow_char]
    simp only [φ, P, map_sum, AddMonoidAlgebra.mapRingHom_single, map_one,
      AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul]
  have hφ_prod : φ (P * indAlg ℕ V) = univAlg (ZMod p) n := by
    have hpow : (indAlg (ZMod p) U) ^ p = (indAlg (ZMod p) U) ^ (p - 1) * indAlg (ZMod p) U := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    rw [map_mul, hφ_P, hpow, hφ_indV, mul_assoc, ← hφ_indU, ← hφ_indV, ← map_mul,
      indAlg_mul_indAlg_eq_univAlg hUV, hφ_univ, hφ_indU, indAlg_pow_mul_univAlg]
    have hne : (U.card : ZMod p) ≠ 0 := by
      intro h0
      exact hcop ((ZMod.natCast_eq_zero_iff U.card p).mp h0)
    rw [ZMod.pow_card_sub_one_eq_one hne, one_smul]
  have hc_mod : ∀ g : ZMod n, (c g : ZMod p) = 1 := by
    intro g
    have hg := congrArg (fun f : AddMonoidAlgebra (ZMod p) (ZMod n) => f.coeff g) hφ_prod
    dsimp [c]
    rw [AddMonoidAlgebra.coeff_mapRingHom, coeff_univAlg] at hg
    simpa using hg
  have hc_pos : ∀ g : ZMod n, 1 ≤ c g := by
    intro g
    have hcne : c g ≠ 0 := by
      intro h0
      have h1 := hc_mod g
      rw [h0, Nat.cast_zero] at h1
      exact zero_ne_one h1
    exact Nat.pos_of_ne_zero hcne
  have hc_eq_one : ∀ g : ZMod n, c g = 1 := by
    have hsum_eq : ∑ g ∈ (Finset.univ : Finset (ZMod n)), 1 =
        ∑ g ∈ (Finset.univ : Finset (ZMod n)), c g := by
      rw [hc_sum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    have hle : ∀ g ∈ (Finset.univ : Finset (ZMod n)), 1 ≤ c g := fun g _ => hc_pos g
    exact fun g => ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq g (Finset.mem_univ g)).symm
  have hinj : Set.InjOn (fun x : ZMod n => (p : ZMod n) * x) U := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    obtain ⟨v₀, hv₀⟩ : V.Nonempty := Finset.card_pos.mp hUV.card_pos_right
    let g := (p : ZMod n) * u₁ + v₀
    let f : ZMod n → ZMod n → ℕ := fun u v => if (p : ZMod n) * u + v = g then 1 else 0
    have h2 : 2 ≤ c g := by
      rw [hc_def g]
      have h1u : 1 ≤ ∑ v ∈ V, f u₁ v := by
        calc
          1 = f u₁ v₀ := by simp [f, g]
          _ ≤ ∑ v ∈ V, f u₁ v := Finset.single_le_sum (f := f u₁) (fun _ _ => Nat.zero_le _) hv₀
      have h2u : 1 ≤ ∑ v ∈ V, f u₂ v := by
        calc
          1 = f u₂ v₀ := by simp [f, g, heq]
          _ ≤ ∑ v ∈ V, f u₂ v := Finset.single_le_sum (f := f u₂) (fun _ _ => Nat.zero_le _) hv₀
      have hpair : (∑ v ∈ V, f u₁ v) + (∑ v ∈ V, f u₂ v) =
          ∑ u ∈ ({u₁, u₂} : Finset (ZMod n)), ∑ v ∈ V, f u v :=
        (Finset.sum_pair (f := fun u => ∑ v ∈ V, f u v) hne).symm
      have hsum2 : (∑ v ∈ V, f u₁ v) + (∑ v ∈ V, f u₂ v) ≤ ∑ u ∈ U, ∑ v ∈ V, f u v := by
        rw [hpair]
        exact Finset.sum_le_sum_of_subset
          (Finset.insert_subset hu₁ (Finset.singleton_subset_iff.mpr hu₂))
      dsimp only [f] at h1u h2u hsum2
      omega
    have h1 := hc_eq_one g
    omega
  have hcard : (U.image (fun x => (p : ZMod n) * x)).card = U.card :=
    Finset.card_image_of_injOn hinj
  refine ⟨?_, hcard⟩
  rw [zmodTiling_iff_card_and_surj]
  refine ⟨by rw [hcard, hUV.card_mul], fun g => ?_⟩
  have hpos : 0 < ∑ u ∈ U, ∑ v ∈ V, if (p : ZMod n) * u + v = g then (1 : ℕ) else 0 := by
    rw [← hc_def, hc_eq_one g]; decide
  obtain ⟨u, hu, hpos_v⟩ := Finset.sum_pos_iff.mp hpos
  obtain ⟨v, hv, hpos_ite⟩ := Finset.sum_pos_iff.mp hpos_v
  split_ifs at hpos_ite with huv
  · exact ⟨(p : ZMod n) * u, Finset.mem_image_of_mem _ hu, v, hv, huv⟩
  · simp at hpos_ite

/-- **Sands' General Multiplier Lemma**: if `U ⊕ V = ZMod n` and `Nat.Coprime m U.card`, then
    `(m * U) ⊕ V = ZMod n` and `(m * U).card = U.card`. -/
theorem ZModTiling.mul_coprime_left {n m : ℕ} [NeZero n]
    {U V : Finset (ZMod n)} (hUV : ZModTiling n U V) (hcop : Nat.Coprime m U.card) :
    ZModTiling n (U.image (fun x => (m : ZMod n) * x)) V ∧
      (U.image (fun x => (m : ZMod n) * x)).card = U.card := by
  induction m using Nat.strongRecOn generalizing U with
  | ind m ih =>
    rcases m with _ | _ | m'
    · have hU1 : U.card = 1 := by simpa using hcop
      obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp hU1
      have himg : ({u₀} : Finset (ZMod n)).image (fun x => ((0 : ℕ) : ZMod n) * x) = {0} := by
        ext x; simp
      rw [himg]
      have hVn : V = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := hUV.card_mul
        simp only [Finset.card_singleton, one_mul] at this
        rw [this, ZMod.card]
      refine ⟨?_, by simp⟩
      rw [zmodTiling_iff_card_and_surj]
      refine ⟨by rw [Finset.card_singleton, one_mul, hVn, Finset.card_univ, ZMod.card], ?_⟩
      intro g
      exact ⟨0, Finset.mem_singleton_self 0, g, hVn ▸ Finset.mem_univ g, zero_add g⟩
    · have himg : U.image (fun x => ((1 : ℕ) : ZMod n) * x) = U := by
        ext x; simp
      rw [himg]
      exact ⟨hUV, rfl⟩
    · set m := m' + 2
      set p := m.minFac
      have hm_gt : 1 < m := by omega
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hnotdvd : ¬ p ∣ U.card := by
        intro hdvd
        have h1 : p ∣ Nat.gcd m U.card := Nat.dvd_gcd hp_dvd hdvd
        rw [hcop.gcd_eq_one] at h1
        exact hp.ne_one (Nat.dvd_one.mp h1)
      obtain ⟨hUV1, hcard1⟩ := hUV.mul_prime_left hp hnotdvd
      set U' := U.image (fun x => (p : ZMod n) * x)
      have hq_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
      have hq_dvd : m / p ∣ m := Nat.div_dvd_of_dvd hp_dvd
      have hq_cop : Nat.Coprime (m / p) U'.card := by
        rw [hcard1]
        exact hcop.coprime_dvd_left hq_dvd
      obtain ⟨hUV2, hcard2⟩ := ih (m / p) hq_lt hUV1 hq_cop
      have himg_eq : U'.image (fun x => ((m / p : ℕ) : ZMod n) * x) =
          U.image (fun x => (m : ZMod n) * x) := by
        rw [Finset.image_image]
        congr 1
        ext x
        simp only [Function.comp_apply, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hp_dvd]
      rw [himg_eq] at hUV2 hcard2
      exact ⟨hUV2, hcard2.trans hcard1⟩

theorem ZModTiling.mul_coprime_right {n m : ℕ} [NeZero n]
    {U V : Finset (ZMod n)} (hUV : ZModTiling n U V) (hcop : Nat.Coprime m V.card) :
    ZModTiling n U (V.image (fun x => (m : ZMod n) * x)) ∧
      (V.image (fun x => (m : ZMod n) * x)).card = V.card := by
  obtain ⟨h1, h2⟩ := hUV.comm.mul_coprime_left hcop
  exact ⟨h1.comm, h2⟩

/-- Polynomial characterization of `ZModTiling` in `Polynomial ℤ`. -/
noncomputable def zmodPoly {n : ℕ} {R : Type*} [Semiring R] (U : Finset (ZMod n)) : Polynomial R :=
  ∑ u ∈ U, Polynomial.X ^ u.val

private lemma poly_X_pow_sub_mod_dvd {n : ℕ} [NeZero n] (m : ℕ) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ Polynomial.X ^ m - Polynomial.X ^ (m % n) := by
  have hm : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  have hpow : (Polynomial.X : Polynomial ℤ) ^ m - Polynomial.X ^ (m % n) =
      Polynomial.X ^ (m % n) * ((Polynomial.X ^ n) ^ (m / n) - 1) := by
    conv_lhs => lhs; rw [hm, pow_add, pow_mul]
    ring
  rw [hpow]
  have hdvd : (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣ (Polynomial.X ^ n) ^ (m / n) - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow (Polynomial.X ^ n : Polynomial ℤ) 1 (m / n)
  exact hdvd.mul_left _

theorem ZModTiling.poly_sub_geom_dvd {n : ℕ} [NeZero n] {U V : Finset (ZMod n)}
    (hUV : ZModTiling n U V) :
    (Polynomial.X ^ n - 1 : Polynomial ℤ) ∣
      zmodPoly (R := ℤ) U * zmodPoly (R := ℤ) V - ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
  have hprod : zmodPoly (R := ℤ) U * zmodPoly (R := ℤ) V =
      ∑ u ∈ U, ∑ v ∈ V, (Polynomial.X : Polynomial ℤ) ^ (u.val + v.val) := by
    rw [zmodPoly, zmodPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_add]
  have hsum_bij : (∑ u ∈ U, ∑ v ∈ V, (Polynomial.X : Polynomial ℤ) ^ (u + v).val) =
      ∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ k := by
    have h1 : (∑ u ∈ U, ∑ v ∈ V, (Polynomial.X : Polynomial ℤ) ^ (u + v).val) =
        ∑ g : ZMod n, (Polynomial.X : Polynomial ℤ) ^ g.val := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => p.1 + p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_product] at hp₁ hp₂
        obtain ⟨h1, h2⟩ := hUV.inj hp₁.1 hp₂.1 hp₁.2 hp₂.2 heq
        exact Prod.ext h1 h2
      · intro g _
        obtain ⟨p, hp, _⟩ := hUV g
        exact ⟨p, Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩, hp.2.2⟩
      · intro _ _; rfl
    rw [h1]
    refine Finset.sum_bij (fun g _ => g.val) ?_ ?_ ?_ ?_
    · intro g _; exact Finset.mem_range.mpr (ZMod.val_lt g)
    · intro g₁ _ g₂ _ heq; exact ZMod.val_injective n heq
    · intro k hk
      refine ⟨(k : ZMod n), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · intro _ _; rfl
  rw [hprod, ← hsum_bij]
  have hdiff : (∑ u ∈ U, ∑ v ∈ V, (Polynomial.X : Polynomial ℤ) ^ (u.val + v.val)) -
      (∑ u ∈ U, ∑ v ∈ V, (Polynomial.X : Polynomial ℤ) ^ (u + v).val) =
      ∑ u ∈ U, ∑ v ∈ V, ((Polynomial.X : Polynomial ℤ) ^ (u.val + v.val) -
        (Polynomial.X : Polynomial ℤ) ^ (u + v).val) := by
    simp only [Finset.sum_sub_distrib]
  rw [hdiff]
  refine Finset.dvd_sum fun u _ => Finset.dvd_sum fun v _ => ?_
  rw [ZMod.val_add]
  exact poly_X_pow_sub_mod_dvd (u.val + v.val)

end ShorAndStrongTriangle
