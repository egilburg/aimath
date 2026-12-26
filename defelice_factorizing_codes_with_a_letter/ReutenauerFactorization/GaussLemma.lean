module

public import ReutenauerFactorization.FPS
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-!
# Content and Noncommutative Gauss's Lemma for `FPS A ℤ`

This module defines the content `FPS.content` of an integral polynomial in `FPS A ℤ`,
proves noncommutative Gauss's Lemma (`FPS.content_mul`), and proves the integrality lift
`FPS.lift_factorization_int_of_rat` for factorizations of `1 - char C` over `ℚ` to `ℤ`.
-/

set_option autoImplicit false

namespace ReutenauerFactorization

namespace FPS

section Content

/-- Content of a polynomial in `FPS A ℤ`: the gcd of the absolute values of its coefficients. -/
noncomputable def content {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) : ℕ :=
  (suppFinset hF).gcd (fun w => (F.coeff w).natAbs)

theorem content_congr {A : Type*} {F G : FPS A ℤ} (hF : F.IsPoly) (hG : G.IsPoly)
    (h : F = G) : content hF = content hG := by
  subst h
  rfl

theorem content_dvd_natAbs {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) (w : List A) :
    content hF ∣ (F.coeff w).natAbs := by
  by_cases hw : w ∈ suppFinset hF
  · exact Finset.gcd_dvd hw
  · have hcoeff : F.coeff w = 0 := by
      rw [mem_suppFinset] at hw
      exact not_not.mp hw
    simp [hcoeff]

theorem content_dvd_coeff {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) (w : List A) :
    (content hF : ℤ) ∣ F.coeff w :=
  Int.natCast_dvd.mpr (content_dvd_natAbs hF w)

theorem dvd_content {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) {d : ℕ}
    (hd : ∀ w : List A, d ∣ (F.coeff w).natAbs) : d ∣ content hF :=
  Finset.dvd_gcd fun w _ => hd w

theorem content_eq_zero_iff {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) :
    content hF = 0 ↔ F = 0 := by
  rw [content, Finset.gcd_eq_zero_iff]
  constructor
  · intro h
    ext w
    rw [zero_coeff]
    by_cases hw : w ∈ suppFinset hF
    · exact Int.natAbs_eq_zero.mp (h w hw)
    · rw [mem_suppFinset] at hw
      exact not_not.mp hw
  · intro h w _
    subst h
    simp

theorem content_smul_nat {A : Type*} (n : ℕ) {F : FPS A ℤ} (hF : F.IsPoly) :
    content (hF.smul (n : ℤ)) = n * content hF := by
  by_cases hn : n = 0
  · subst hn
    have h0 : ((0 : ℕ) : ℤ) • F = 0 := by
      ext w
      simp
    rw [content_congr (hF.smul ((0 : ℕ) : ℤ)) isPoly_zero h0]
    simp [content_eq_zero_iff]
  · have hdvd1 : n * content hF ∣ content (hF.smul (n : ℤ)) := by
      refine dvd_content (hF.smul (n : ℤ)) fun w => ?_
      rw [smul_coeff, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_dvd_mul_left n (content_dvd_natAbs hF w)
    have hn_dvd : n ∣ content (hF.smul (n : ℤ)) :=
      dvd_trans (dvd_mul_right n (content hF)) hdvd1
    obtain ⟨k, hk⟩ := exists_eq_mul_right_of_dvd hn_dvd
    have hk_dvd : k ∣ content hF := by
      refine dvd_content hF fun w => ?_
      have hw := content_dvd_natAbs (hF.smul (n : ℤ)) w
      rw [smul_coeff, Int.natAbs_mul, Int.natAbs_natCast, hk] at hw
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hn) hw
    have hdvd2 : content (hF.smul (n : ℤ)) ∣ n * content hF := by
      rw [hk]
      exact Nat.mul_dvd_mul_left n hk_dvd
    exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Divide an integral polynomial by its content. -/
noncomputable def divContent {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) : FPS A ℤ :=
  ⟨fun w => F.coeff w / (content hF : ℤ)⟩

theorem isPoly_divContent {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) :
    (divContent hF).IsPoly := by
  refine hF.subset ?_
  intro w hw h0
  apply hw
  change F.coeff w / (content hF : ℤ) = 0
  simp [h0]

theorem smul_divContent {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) :
    (content hF : ℤ) • divContent hF = F := by
  ext w
  rw [smul_coeff]
  exact Int.mul_ediv_cancel' (content_dvd_coeff hF w)

theorem content_divContent {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) (hF0 : F ≠ 0) :
    content (isPoly_divContent hF) = 1 := by
  have hc0 : content hF ≠ 0 := by
    intro h
    exact hF0 ((content_eq_zero_iff hF).mp h)
  have hmul : content hF * content (isPoly_divContent hF) = content hF * 1 := by
    rw [← content_smul_nat (content hF) (isPoly_divContent hF), mul_one]
    exact content_congr _ hF (smul_divContent hF)
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc0) hmul

private theorem content_mul_eq_one {A : Type*} {F G : FPS A ℤ}
    (hF : F.IsPoly) (hG : G.IsPoly)
    (hcF : content hF = 1) (hcG : content hG = 1) :
    content (hF.mul hG) = 1 := by
  have hF0 : F ≠ 0 := by
    intro h
    have : content hF = 0 := (content_eq_zero_iff hF).mpr h
    omega
  have hG0 : G ≠ 0 := by
    intro h
    have : content hG = 0 := (content_eq_zero_iff hG).mpr h
    omega
  have hFG0 : F * G ≠ 0 := mul_ne_zero hF hG hF0 hG0
  have hc0 : content (hF.mul hG) ≠ 0 := by
    intro h
    exact hFG0 ((content_eq_zero_iff (hF.mul hG)).mp h)
  by_contra hc1
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hc1
  have : Fact p.Prime := ⟨hp⟩
  let φ : FPS A ℤ →+* FPS A (ZMod p) := mapRingHom (Int.castRingHom (ZMod p))
  have hφF : φ F ≠ 0 := by
    intro h0
    have hp_content : p ∣ content hF := by
      refine dvd_content hF fun w => ?_
      have hw : ((F.coeff w : ℤ) : ZMod p) = 0 := by
        simpa [φ] using congrArg (fun H : FPS A (ZMod p) => H.coeff w) h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
      exact Int.natCast_dvd.mp hw
    rw [hcF] at hp_content
    exact hp.not_dvd_one hp_content
  have hφG : φ G ≠ 0 := by
    intro h0
    have hp_content : p ∣ content hG := by
      refine dvd_content hG fun w => ?_
      have hw : ((G.coeff w : ℤ) : ZMod p) = 0 := by
        simpa [φ] using congrArg (fun H : FPS A (ZMod p) => H.coeff w) h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
      exact Int.natCast_dvd.mp hw
    rw [hcG] at hp_content
    exact hp.not_dvd_one hp_content
  have hφFG_ne : φ (F * G) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hF.mapRingHom _) (hG.mapRingHom _) hφF hφG
  have hφFG_eq : φ (F * G) = 0 := by
    ext w
    rw [zero_coeff, mapRingHom_coeff, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr (dvd_trans hp_dvd (content_dvd_natAbs (hF.mul hG) w))
  exact hφFG_ne hφFG_eq

/-- Noncommutative Gauss's Lemma: content is multiplicative on integral polynomials. -/
theorem content_mul {A : Type*} {F G : FPS A ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    content (hF.mul hG) = content hF * content hG := by
  by_cases hF0 : F = 0
  · subst hF0
    have hmul : (0 : FPS A ℤ) * G = 0 := zero_mul G
    rw [content_congr (hF.mul hG) isPoly_zero hmul,
      (content_eq_zero_iff isPoly_zero).mpr rfl, zero_mul]
  · by_cases hG0 : G = 0
    · subst hG0
      have hmul : F * (0 : FPS A ℤ) = 0 := mul_zero F
      rw [content_congr (hF.mul hG) isPoly_zero hmul,
        (content_eq_zero_iff isPoly_zero).mpr rfl, mul_zero]
    · let F₀ := divContent hF
      let G₀ := divContent hG
      have hF₀ : F₀.IsPoly := isPoly_divContent hF
      have hG₀ : G₀.IsPoly := isPoly_divContent hG
      have hcF₀ : content hF₀ = 1 := content_divContent hF hF0
      have hcG₀ : content hG₀ = 1 := content_divContent hG hG0
      have hFG : F * G = ((content hF * content hG : ℕ) : ℤ) • (F₀ * G₀) := by
        calc
          F * G = ((content hF : ℤ) • F₀) * ((content hG : ℤ) • G₀) := by
            rw [smul_divContent hF, smul_divContent hG]
          _ = ((content hF : ℤ) * (content hG : ℤ)) • (F₀ * G₀) := by
            rw [smul_mul_assoc, mul_smul_comm, mul_smul]
          _ = ((content hF * content hG : ℕ) : ℤ) • (F₀ * G₀) := by
            rw [Nat.cast_mul]
      rw [content_congr (hF.mul hG) ((hF₀.mul hG₀).smul _) hFG,
        content_smul_nat (content hF * content hG) (hF₀.mul hG₀),
        content_mul_eq_one hF₀ hG₀ hcF₀ hcG₀, mul_one]

end Content

section IntegralityLift

/-- Product of denominators of all nonzero coefficients of a rational polynomial. -/
noncomputable def commonDen {A : Type*} {F : FPS A ℚ} (hF : F.IsPoly) : ℕ :=
  ∏ w ∈ suppFinset hF, (F.coeff w).den

theorem commonDen_pos {A : Type*} {F : FPS A ℚ} (hF : F.IsPoly) : 0 < commonDen hF :=
  Finset.prod_pos fun w _ => (F.coeff w).pos

/-- Integral scaling of a rational polynomial by `commonDen hF`. -/
noncomputable def scaleCommonDen {A : Type*} {F : FPS A ℚ} (hF : F.IsPoly) : FPS A ℤ :=
  open Classical in
  ⟨fun w => if w ∈ suppFinset hF then (F.coeff w).num * ((commonDen hF / (F.coeff w).den : ℕ) : ℤ) else 0⟩

theorem isPoly_scaleCommonDen {A : Type*} {F : FPS A ℚ} (hF : F.IsPoly) :
    (scaleCommonDen hF).IsPoly := by
  classical
  refine hF.subset ?_
  intro w hw h0
  apply hw
  have hmem : w ∉ suppFinset hF := by
    rw [mem_suppFinset]
    exact not_not.mpr h0
  change (if w ∈ suppFinset hF then (F.coeff w).num * ((commonDen hF / (F.coeff w).den : ℕ) : ℤ) else 0) = 0
  rw [ite_eq_right hmem]

theorem map_scaleCommonDen {A : Type*} {F : FPS A ℚ} (hF : F.IsPoly) :
    mapRingHom (Int.castRingHom ℚ) (scaleCommonDen hF) = (commonDen hF : ℚ) • F := by
  classical
  ext w
  rw [mapRingHom_coeff, Int.coe_castRingHom, smul_coeff]
  change ((if w ∈ suppFinset hF then (F.coeff w).num * ((commonDen hF / (F.coeff w).den : ℕ) : ℤ) else 0 : ℤ) : ℚ) =
    (commonDen hF : ℚ) * F.coeff w
  by_cases hw : w ∈ suppFinset hF
  · rw [ite_eq_left hw]
    have hdvd : (F.coeff w).den ∣ commonDen hF :=
      Finset.dvd_prod_of_mem (fun u => (F.coeff u).den) hw
    have hden_pos : (0 : ℚ) < ((F.coeff w).den : ℚ) := Nat.cast_pos.mpr (F.coeff w).pos
    have hmul_den : ((commonDen hF / (F.coeff w).den : ℕ) : ℚ) * ((F.coeff w).den : ℚ) = (commonDen hF : ℚ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    calc
      (((F.coeff w).num * ((commonDen hF / (F.coeff w).den : ℕ) : ℤ) : ℤ) : ℚ)
          = ((F.coeff w).num : ℚ) * ((commonDen hF / (F.coeff w).den : ℕ) : ℚ) := by
              rw [Int.cast_mul, Int.cast_natCast]
      _ = (((F.coeff w).num : ℚ) / ((F.coeff w).den : ℚ)) *
            (((commonDen hF / (F.coeff w).den : ℕ) : ℚ) * ((F.coeff w).den : ℚ)) := by
              field_simp [hden_pos.ne']
      _ = F.coeff w * (commonDen hF : ℚ) := by
              rw [Rat.num_div_den, hmul_den]
      _ = (commonDen hF : ℚ) * F.coeff w := mul_comm _ _
  · have hcoeff : F.coeff w = 0 := by
      rw [mem_suppFinset] at hw
      exact not_not.mp hw
    simp [hw, hcoeff]

private theorem mapRingHom_int_cast_rat_injective {A : Type*} :
    Function.Injective (mapRingHom (Int.castRingHom ℚ) : FPS A ℤ →+* FPS A ℚ) := by
  intro F G h
  ext w
  have hw := congrArg (fun H : FPS A ℚ => H.coeff w) h
  simpa using hw

private theorem mapRingHom_smul {A R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : R) (F : FPS A R) :
    mapRingHom φ (r • F) = φ r • mapRingHom φ F := by
  ext w
  simp [map_mul]

private theorem mapRingHom_alpha {A R S : Type*} [Ring R] [Ring S] (φ : R →+* S) :
    mapRingHom φ (alpha A : FPS A R) = (alpha A : FPS A S) := by
  ext w
  by_cases hw : w.length = 1 <;> simp [hw]

private theorem mapRingHom_char {A R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (L : Set (List A)) :
    mapRingHom φ (char L : FPS A R) = (char L : FPS A S) := by
  ext w
  by_cases hw : w ∈ L <;> simp [hw]

theorem lift_factorization_int_of_rat
    {A : Type*} [Fintype A] {C : Set (List A)} (hCfin : C.Finite) (hC0 : [] ∉ C)
    {P Q : FPS A ℚ} (hPp : P.IsPoly) (hQp : Q.IsPoly) (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : (1 - char C : FPS A ℚ) = P * (1 - alpha A) * Q) :
    ∃ Pz Qz : FPS A ℤ, Pz.IsPoly ∧ Qz.IsPoly ∧ Pz.coeff [] = 1 ∧ Qz.coeff [] = 1 ∧
      (char C - 1 : FPS A ℤ) = Pz * (alpha A - 1) * Qz := by
  let dP := commonDen hPp
  let dQ := commonDen hQp
  have hdP_pos : 0 < dP := commonDen_pos hPp
  have hdQ_pos : 0 < dQ := commonDen_pos hQp
  let Ptilde := scaleCommonDen hPp
  let Qtilde := scaleCommonDen hQp
  have hPtilde_poly : Ptilde.IsPoly := isPoly_scaleCommonDen hPp
  have hQtilde_poly : Qtilde.IsPoly := isPoly_scaleCommonDen hQp
  have hPtilde_map : mapRingHom (Int.castRingHom ℚ) Ptilde = (dP : ℚ) • P :=
    map_scaleCommonDen hPp
  have hQtilde_map : mapRingHom (Int.castRingHom ℚ) Qtilde = (dQ : ℚ) • Q :=
    map_scaleCommonDen hQp
  have hPtilde_nil : Ptilde.coeff [] = (dP : ℤ) := by
    have h := congrArg (fun H : FPS A ℚ => H.coeff []) hPtilde_map
    simp only [mapRingHom_coeff, Int.coe_castRingHom, smul_coeff, hP0, mul_one] at h
    exact Int.cast_injective h
  have hQtilde_nil : Qtilde.coeff [] = (dQ : ℤ) := by
    have h := congrArg (fun H : FPS A ℚ => H.coeff []) hQtilde_map
    simp only [mapRingHom_coeff, Int.coe_castRingHom, smul_coeff, hQ0, mul_one] at h
    exact Int.cast_injective h
  have hmap_eq :
      mapRingHom (Int.castRingHom ℚ) (Ptilde * (1 - alpha A) * Qtilde) =
        mapRingHom (Int.castRingHom ℚ) (((dP * dQ : ℕ) : ℤ) • (1 - char C : FPS A ℤ)) := by
    rw [map_mul, map_mul, map_sub, map_one, mapRingHom_alpha,
      hPtilde_map, hQtilde_map,
      mapRingHom_smul, map_sub, map_one, mapRingHom_char]
    simp only [Int.coe_castRingHom]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← mul_smul, mul_comm (dQ : ℚ) (dP : ℚ), heq]
    push_cast
    rfl
  have heq_int :
      Ptilde * (1 - alpha A : FPS A ℤ) * Qtilde =
        ((dP * dQ : ℕ) : ℤ) • (1 - char C : FPS A ℤ) :=
    mapRingHom_int_cast_rat_injective hmap_eq
  have hAlphaPoly : (1 - alpha A : FPS A ℤ).IsPoly := isPoly_one.sub isPoly_alpha
  have hCharPoly : (1 - char C : FPS A ℤ).IsPoly := isPoly_one.sub (isPoly_char_of_finite hCfin)
  have hcAlpha : content hAlphaPoly = 1 := by
    have hdvd : content hAlphaPoly ∣ ((1 - alpha A : FPS A ℤ).coeff []).natAbs :=
      content_dvd_natAbs hAlphaPoly []
    simp only [sub_coeff, one_coeff_nil, alpha_coeff_nil, sub_zero, Int.natAbs_one] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hcChar : content hCharPoly = 1 := by
    have hdvd : content hCharPoly ∣ ((1 - char C : FPS A ℤ).coeff []).natAbs :=
      content_dvd_natAbs hCharPoly []
    simp only [sub_coeff, one_coeff_nil, char_coeff_not_mem hC0, sub_zero, Int.natAbs_one] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hcProd : content hPtilde_poly * content hQtilde_poly = dP * dQ := by
    have hL : content ((hPtilde_poly.mul hAlphaPoly).mul hQtilde_poly) =
        content hPtilde_poly * content hQtilde_poly := by
      rw [content_mul (hPtilde_poly.mul hAlphaPoly) hQtilde_poly,
        content_mul hPtilde_poly hAlphaPoly, hcAlpha, mul_one]
    have hR : content (hCharPoly.smul ((dP * dQ : ℕ) : ℤ)) = dP * dQ := by
      rw [content_smul_nat (dP * dQ) hCharPoly, hcChar, mul_one]
    rw [← hL, ← hR]
    exact content_congr _ _ heq_int
  have hcP_dvd : content hPtilde_poly ∣ dP := by
    have h := content_dvd_natAbs hPtilde_poly []
    simpa [hPtilde_nil] using h
  have hcQ_dvd : content hQtilde_poly ∣ dQ := by
    have h := content_dvd_natAbs hQtilde_poly []
    simpa [hQtilde_nil] using h
  have hcP_le : content hPtilde_poly ≤ dP := Nat.le_of_dvd hdP_pos hcP_dvd
  have hcQ_le : content hQtilde_poly ≤ dQ := Nat.le_of_dvd hdQ_pos hcQ_dvd
  have hcP_eq : content hPtilde_poly = dP := by nlinarith
  have hcQ_eq : content hQtilde_poly = dQ := by nlinarith
  let Pz : FPS A ℤ := ⟨fun w => Ptilde.coeff w / (dP : ℤ)⟩
  let Qz : FPS A ℤ := ⟨fun w => Qtilde.coeff w / (dQ : ℤ)⟩
  have hPz_poly : Pz.IsPoly := by
    refine hPtilde_poly.subset ?_
    intro w hw h0
    apply hw
    change Ptilde.coeff w / (dP : ℤ) = 0
    simp [h0]
  have hQz_poly : Qz.IsPoly := by
    refine hQtilde_poly.subset ?_
    intro w hw h0
    apply hw
    change Qtilde.coeff w / (dQ : ℤ) = 0
    simp [h0]
  have hPz_nil : Pz.coeff [] = 1 := by
    change Ptilde.coeff [] / (dP : ℤ) = 1
    rw [hPtilde_nil]
    exact Int.ediv_self (by positivity)
  have hQz_nil : Qz.coeff [] = 1 := by
    change Qtilde.coeff [] / (dQ : ℤ) = 1
    rw [hQtilde_nil]
    exact Int.ediv_self (by positivity)
  have hPz_smul : (dP : ℤ) • Pz = Ptilde := by
    ext w
    rw [smul_coeff]
    have hdvd : (dP : ℤ) ∣ Ptilde.coeff w := by
      rw [← hcP_eq]
      exact content_dvd_coeff hPtilde_poly w
    exact Int.mul_ediv_cancel' hdvd
  have hQz_smul : (dQ : ℤ) • Qz = Qtilde := by
    ext w
    rw [smul_coeff]
    have hdvd : (dQ : ℤ) ∣ Qtilde.coeff w := by
      rw [← hcQ_eq]
      exact content_dvd_coeff hQtilde_poly w
    exact Int.mul_ediv_cancel' hdvd
  have hsmul_eq :
      ((dP * dQ : ℕ) : ℤ) • (Pz * (1 - alpha A : FPS A ℤ) * Qz) =
        ((dP * dQ : ℕ) : ℤ) • (1 - char C : FPS A ℤ) := by
    calc
      ((dP * dQ : ℕ) : ℤ) • (Pz * (1 - alpha A : FPS A ℤ) * Qz)
          = ((dQ : ℤ) * (dP : ℤ)) • (Pz * (1 - alpha A : FPS A ℤ) * Qz) := by
              rw [Nat.cast_mul, mul_comm]
      _ = ((dP : ℤ) • Pz) * (1 - alpha A : FPS A ℤ) * ((dQ : ℤ) • Qz) := by
              rw [mul_smul, ← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc]
      _ = Ptilde * (1 - alpha A : FPS A ℤ) * Qtilde := by
              rw [hPz_smul, hQz_smul]
      _ = ((dP * dQ : ℕ) : ℤ) • (1 - char C : FPS A ℤ) := heq_int
  have h1_sub : (1 - char C : FPS A ℤ) = Pz * (1 - alpha A) * Qz := by
    ext w
    have hw := congrArg (fun H : FPS A ℤ => H.coeff w) hsmul_eq
    simp only [smul_coeff] at hw
    have hne : ((dP * dQ : ℕ) : ℤ) ≠ 0 := by positivity
    exact (mul_left_cancel₀ hne hw).symm
  refine ⟨Pz, Qz, hPz_poly, hQz_poly, hPz_nil, hQz_nil, ?_⟩
  calc
    (char C - 1 : FPS A ℤ) = -(1 - char C : FPS A ℤ) := (neg_sub _ _).symm
    _ = -(Pz * (1 - alpha A : FPS A ℤ) * Qz) := congrArg Neg.neg h1_sub
    _ = (-(Pz * (1 - alpha A : FPS A ℤ))) * Qz := (neg_mul _ _).symm
    _ = (Pz * -(1 - alpha A : FPS A ℤ)) * Qz := by rw [← mul_neg]
    _ = Pz * (alpha A - 1 : FPS A ℤ) * Qz := by rw [neg_sub]

end IntegralityLift

end FPS

end ReutenauerFactorization
