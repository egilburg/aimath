module

public import ShorAndStrongTriangle.CyclicTiling
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Parity Obstruction Engine for Cyclic Tilings (`ParityCore`)

Formalizes Lemma 3 (`l:parity`) and the §3 parity lemmas from `shor_and_strong_triangle.tex`:
- `evenPart`, `oddPart`, `IsParityBalanced`,
- `zmodTiling_xor_parityBalanced`: for even `n`, in any `ZModTiling n U V`, **exactly one** of
  `U` and `V` is parity-balanced (via cyclotomic divisibility `Φ_{2^h}` in `ℤ[X]`),
- `lemma_3_parity`: CRT descent `ZMod (2^(q+1) * r) → ZMod r × ZMod (2^q)` with parity splitting
  and halving, proving the shiftable/balanced dichotomy via cyclotomic field degree (`finrank ℚ`),
  Fourier inversion, and Frobenius in `(ZMod 2)[ZMod r]`,
- `parity_witness_forces_balanced`: if `U` has an odd difference `δ` and `V` has a nonzero even
  difference `ε` with `oddPartNat δ = oddPartNat ε`, then `U` is parity-balanced.
-/


@[expose] public section

namespace ShorAndStrongTriangle

open scoped Polynomial

section ParityBalance

def evenPart {n : ℕ} (U : Finset (ZMod n)) : Finset (ZMod n) :=
  U.filter (fun x => Even x.val)

def oddPart {n : ℕ} (U : Finset (ZMod n)) : Finset (ZMod n) :=
  U.filter (fun x => Odd x.val)

def IsParityBalanced {n : ℕ} (U : Finset (ZMod n)) : Prop :=
  (evenPart U).card = (oddPart U).card

lemma evenPart_disjoint_oddPart {n : ℕ} (U : Finset (ZMod n)) :
    Disjoint (evenPart U) (oddPart U) := by
  rw [evenPart, oddPart, Finset.disjoint_filter]
  intro x _ he ho
  exact (Nat.not_odd_iff_even.mpr he) ho

lemma evenPart_union_oddPart {n : ℕ} (U : Finset (ZMod n)) :
    evenPart U ∪ oddPart U = U := by
  ext x
  simp only [Finset.mem_union, evenPart, oddPart, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases Nat.even_or_odd x.val with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

lemma card_evenPart_add_oddPart {n : ℕ} (U : Finset (ZMod n)) :
    (evenPart U).card + (oddPart U).card = U.card := by
  rw [← Finset.card_union_of_disjoint (evenPart_disjoint_oddPart U), evenPart_union_oddPart]

lemma eval_neg_one_zmodPoly {n : ℕ} (U : Finset (ZMod n)) :
    (zmodPoly (R := ℤ) U).eval (-1) = ((evenPart U).card : ℤ) - ((oddPart U).card : ℤ) := by
  classical
  rw [zmodPoly, Polynomial.eval_finsetSum]
  have hterm : ∀ u ∈ U, (Polynomial.X ^ u.val : Polynomial ℤ).eval (-1) =
      if Even u.val then (1 : ℤ) else (-1 : ℤ) := by
    intro u _
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    split_ifs with h
    · exact h.neg_one_pow
    · exact (Nat.not_even_iff_odd.mp h).neg_one_pow
  rw [Finset.sum_congr rfl hterm]
  have hsplit : (∑ u ∈ U, if Even u.val then (1 : ℤ) else (-1 : ℤ)) =
      (∑ u ∈ evenPart U, (1 : ℤ)) + (∑ u ∈ oddPart U, (-1 : ℤ)) := by
    conv_lhs => rw [← evenPart_union_oddPart U]
    rw [Finset.sum_union (evenPart_disjoint_oddPart U)]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      have he : Even u.val := (Finset.mem_filter.mp hu).2
      simp [he]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have ho : Odd u.val := (Finset.mem_filter.mp hu).2
      have hne : ¬ Even u.val := Nat.not_even_iff_odd.mpr ho
      simp [hne]
  rw [hsplit]
  simp [sub_eq_add_neg]

lemma isParityBalanced_iff_eval_neg_one {n : ℕ} (U : Finset (ZMod n)) :
    IsParityBalanced U ↔ (zmodPoly (R := ℤ) U).eval (-1) = 0 := by
  rw [IsParityBalanced, eval_neg_one_zmodPoly]
  omega

lemma isParityBalanced_iff_cyclotomic_two_dvd {n : ℕ} (U : Finset (ZMod n)) :
    IsParityBalanced U ↔ Polynomial.cyclotomic 2 ℤ ∣ zmodPoly (R := ℤ) U := by
  rw [isParityBalanced_iff_eval_neg_one, Polynomial.cyclotomic_two]
  have hsub : (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X - Polynomial.C (-1) := by
    simp [sub_neg_eq_add]
  rw [hsub, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

private lemma cyclotomic_two_pow_dvd_geom_sum {n h : ℕ} [NeZero n]
    (hh_pos : 1 ≤ h) (hh_dvd : 2 ^ h ∣ n) :
    Polynomial.cyclotomic (2 ^ h) ℤ ∣ ∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ k := by
  have hpow_ne : 2 ^ h ≠ 1 := by
    have : 2 ≤ 2 ^ h := Nat.le_self_pow (by omega) 2
    omega
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (NeZero.ne n)
  have hmem : 2 ^ h ∈ n.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨hpow_ne, Nat.mem_divisors.mpr ⟨hh_dvd, NeZero.ne n⟩⟩
  have hprod : (Polynomial.X - 1 : Polynomial ℤ) *
      (∏ d ∈ n.divisors.erase 1, Polynomial.cyclotomic d ℤ) =
      (Polynomial.X : Polynomial ℤ) ^ n - 1 := by
    rw [← Polynomial.cyclotomic_one ℤ,
      Finset.mul_prod_erase n.divisors (fun d => Polynomial.cyclotomic d ℤ) h1mem]
    exact Polynomial.prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos n) ℤ
  have hmul : (Polynomial.X - 1 : Polynomial ℤ) * (∑ k ∈ Finset.range n, Polynomial.X ^ k) =
      Polynomial.X ^ n - 1 :=
    mul_geom_sum (Polynomial.X : Polynomial ℤ) n
  have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℤ => p.eval 0) h0
    simp at this
  have hgeom : (∑ k ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ k) =
      ∏ d ∈ n.divisors.erase 1, Polynomial.cyclotomic d ℤ :=
    mul_left_cancel₀ hX1_ne (hmul.trans hprod.symm)
  rw [hgeom]
  exact Finset.dvd_prod_of_mem _ hmem

private lemma prod_cyclotomic_two_pow_dvd_of_forall_dvd {S : Finset ℕ}
    {F : Polynomial ℤ}
    (hF : ∀ h ∈ S, Polynomial.cyclotomic (2 ^ h) ℤ ∣ F) :
    (∏ h ∈ S, Polynomial.cyclotomic (2 ^ h) ℤ) ∣ F := by
  have hprim : (∏ h ∈ S, Polynomial.cyclotomic (2 ^ h) ℤ).IsPrimitive := by
    apply Polynomial.Monic.isPrimitive
    exact Polynomial.monic_prod_of_monic _ _ fun h _ => Polynomial.cyclotomic.monic (2 ^ h) ℤ
  rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim]
  rw [Polynomial.map_prod]
  have hmap : ∀ h : ℕ, Polynomial.map (Int.castRingHom ℚ) (Polynomial.cyclotomic (2 ^ h) ℤ) =
      Polynomial.cyclotomic (2 ^ h) ℚ := fun h => Polynomial.map_cyclotomic_int (2 ^ h) ℚ
  simp_rw [hmap]
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    apply Polynomial.cyclotomic.isCoprime_rat
    intro heq
    exact hab (Nat.pow_right_injective (by decide : 1 < 2) heq)
  · intro h hh
    rw [← hmap h]
    exact Polynomial.map_dvd (Int.castRingHom ℚ) (hF h hh)

/-- For `n` even (`0 < n`) and `ZModTiling n U V`, **exactly one** of `U` and `V` is parity-balanced. -/
theorem zmodTiling_xor_parityBalanced {n : ℕ} [NeZero n] (hn : Even n)
    {U V : Finset (ZMod n)} (hUV : ZModTiling n U V) :
    (IsParityBalanced U ∧ ¬ IsParityBalanced V) ∨ (¬ IsParityBalanced U ∧ IsParityBalanced V) := by
  classical
  set v : ℕ := n.factorization 2
  have hv_pos : 1 ≤ v := by
    rw [Nat.one_le_iff_ne_zero]
    intro hv0
    have h2 : ¬ 2 ∣ n := by
      intro hd
      have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (NeZero.ne n)).mp hd
      omega
    exact h2 hn.two_dvd
  let I : Finset ℕ := Finset.Icc 1 v
  let SU : Finset ℕ := I.filter (fun h => Polynomial.cyclotomic (2 ^ h) ℤ ∣ zmodPoly (R := ℤ) U)
  let SV : Finset ℕ := I.filter (fun h => Polynomial.cyclotomic (2 ^ h) ℤ ∣ zmodPoly (R := ℤ) V)
  have hpow_dvd_n : ∀ h ∈ I, 2 ^ h ∣ n := by
    intro h hh
    have hh_le : h ≤ v := (Finset.mem_Icc.mp hh).2
    exact (Nat.pow_dvd_pow 2 hh_le).trans (Nat.ordProj_dvd n 2)
  have hSU_union_SV : SU ∪ SV = I := by
    ext h
    simp only [Finset.mem_union, SU, SV, Finset.mem_filter]
    constructor
    · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
    · intro hh
      have hh_pos : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hpow_pos : 0 < 2 ^ h := pow_pos (by decide) h
      have hmem : 2 ^ h ∈ n.divisors := Nat.mem_divisors.mpr ⟨hpow_dvd_n h hh, NeZero.ne n⟩
      have hdvd_Xn : Polynomial.cyclotomic (2 ^ h) ℤ ∣ (Polynomial.X : Polynomial ℤ) ^ n - 1 := by
        rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos n) ℤ]
        exact Finset.dvd_prod_of_mem _ hmem
      have hdvd_sub := hdvd_Xn.trans (ZModTiling.poly_sub_geom_dvd hUV)
      have hdvd_geom := cyclotomic_two_pow_dvd_geom_sum hh_pos (hpow_dvd_n h hh)
      have hdvd_prod : Polynomial.cyclotomic (2 ^ h) ℤ ∣
          zmodPoly (R := ℤ) U * zmodPoly (R := ℤ) V := by
        have := dvd_add hdvd_sub hdvd_geom
        simpa using this
      have hprime : Prime (Polynomial.cyclotomic (2 ^ h) ℤ) :=
        (Polynomial.cyclotomic.irreducible hpow_pos).prime
      rcases hprime.dvd_or_dvd hdvd_prod with hU | hV
      · exact Or.inl ⟨hh, hU⟩
      · exact Or.inr ⟨hh, hV⟩
  have hcard_bound : ∀ {W : Finset (ZMod n)} (hW_pos : 0 < W.card) (SW : Finset ℕ)
      (hSW_sub : SW ⊆ I) (hSW_dvd : ∀ h ∈ SW, Polynomial.cyclotomic (2 ^ h) ℤ ∣ zmodPoly (R := ℤ) W),
      SW.card ≤ W.card.factorization 2 := by
    intro W hW_pos SW hSW_sub hSW_dvd
    have hprod_dvd : (∏ h ∈ SW, Polynomial.cyclotomic (2 ^ h) ℤ) ∣ zmodPoly (R := ℤ) W :=
      prod_cyclotomic_two_pow_dvd_of_forall_dvd hSW_dvd
    have hev_dvd : (∏ h ∈ SW, Polynomial.cyclotomic (2 ^ h) ℤ).eval 1 ∣
        (zmodPoly (R := ℤ) W).eval 1 := Polynomial.eval_dvd hprod_dvd
    have hlhs : (∏ h ∈ SW, Polynomial.cyclotomic (2 ^ h) ℤ).eval 1 = (2 : ℤ) ^ SW.card := by
      rw [Polynomial.eval_prod]
      have hterm : ∀ h ∈ SW, (Polynomial.cyclotomic (2 ^ h) ℤ).eval 1 = 2 := by
        intro h hh
        have hk : h = (h - 1) + 1 := by
          have := (Finset.mem_Icc.mp (hSW_sub hh)).1
          omega
        rw [hk]
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Polynomial.eval_one_cyclotomic_prime_pow]
        norm_num
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hrhs : (zmodPoly (R := ℤ) W).eval 1 = (W.card : ℤ) := by
      simp [zmodPoly, Polynomial.eval_finsetSum]
    rw [hlhs, hrhs] at hev_dvd
    have hdvd_nat : 2 ^ SW.card ∣ W.card := Int.natCast_dvd_natCast.mp hev_dvd
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hW_pos.ne').mp hdvd_nat
  have hSU_le : SU.card ≤ U.card.factorization 2 :=
    hcard_bound hUV.card_pos_left SU (Finset.filter_subset _ _) fun h hh => (Finset.mem_filter.mp hh).2
  have hSV_le : SV.card ≤ V.card.factorization 2 :=
    hcard_bound hUV.card_pos_right SV (Finset.filter_subset _ _) fun h hh => (Finset.mem_filter.mp hh).2
  have hsum_le : SU.card + SV.card ≤ v := by
    calc SU.card + SV.card
        ≤ U.card.factorization 2 + V.card.factorization 2 := Nat.add_le_add hSU_le hSV_le
      _ = (U.card * V.card).factorization 2 := by
          rw [Nat.factorization_mul hUV.card_pos_left.ne' hUV.card_pos_right.ne', add_apply]
      _ = v := by rw [hUV.card_mul]
  have hI_card : I.card = v := by simp [I]
  have hinter : (SU ∩ SV).card = 0 := by
    have h := Finset.card_union_add_card_inter SU SV
    rw [hSU_union_SV, hI_card] at h
    omega
  have hdisj : Disjoint SU SV := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
  have h1_mem : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hv_pos⟩
  rw [← hSU_union_SV, Finset.mem_union] at h1_mem
  have h1_SU : 1 ∈ SU ↔ IsParityBalanced U := by
    simp [SU, I, hv_pos, isParityBalanced_iff_cyclotomic_two_dvd]
  have h1_SV : 1 ∈ SV ↔ IsParityBalanced V := by
    simp [SV, I, hv_pos, isParityBalanced_iff_cyclotomic_two_dvd]
  rcases h1_mem with h1U | h1V
  · left
    refine ⟨h1_SU.mp h1U, ?_⟩
    intro hbalV
    exact Finset.disjoint_left.mp hdisj h1U (h1_SV.mpr hbalV)
  · right
    refine ⟨?_, h1_SV.mp h1V⟩
    intro hbalU
    exact Finset.disjoint_right.mp hdisj h1V (h1_SU.mpr hbalU)

end ParityBalance

section OddPartNat

/-- The odd part of a natural number `m`: `m = 2^(m.factorization 2) * oddPartNat m`. -/
def oddPartNat (m : ℕ) : ℕ := m / 2 ^ (m.factorization 2)

lemma two_pow_mul_oddPartNat (m : ℕ) : 2 ^ (m.factorization 2) * oddPartNat m = m :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)

lemma odd_oddPartNat {m : ℕ} (hm : m ≠ 0) : Odd (oddPartNat m) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hm

lemma oddPartNat_of_odd {m : ℕ} (hm : Odd m) : oddPartNat m = m := by
  have hfac : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.not_even_iff_odd.mpr hm ∘ even_iff_two_dvd.mpr)
  simp [oddPartNat, hfac]

lemma oddPartNat_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddPartNat (a * b) = oddPartNat a * oddPartNat b := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  have h1 : 2 ^ ((a * b).factorization 2) * oddPartNat (a * b) =
      2 ^ ((a * b).factorization 2) * (oddPartNat a * oddPartNat b) := by
    rw [two_pow_mul_oddPartNat]
    rw [Nat.factorization_mul ha hb, add_apply, pow_add]
    calc a * b
        = (2 ^ (a.factorization 2) * oddPartNat a) * (2 ^ (b.factorization 2) * oddPartNat b) := by
            rw [two_pow_mul_oddPartNat, two_pow_mul_oddPartNat]
      _ = 2 ^ a.factorization 2 * 2 ^ b.factorization 2 * (oddPartNat a * oddPartNat b) := by ring
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) h1

end OddPartNat

section AddTilingHelpers

/-- Direct-sum tiling `A ⊕ B = G` in any finite additive commutative group `G`. -/
def AddTiling {G : Type*} [AddCommGroup G] (A B : Finset G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = g

lemma zmodTiling_iff_addTiling {n : ℕ} {U V : Finset (ZMod n)} :
    ZModTiling n U V ↔ AddTiling U V :=
  Iff.rfl

lemma AddTiling.comm {G : Type*} [AddCommGroup G] {A B : Finset G} (h : AddTiling A B) :
    AddTiling B A := by
  intro g
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := h g
  refine ⟨(b, a), ⟨hb, ha, by rw [add_comm, hab]⟩, ?_⟩
  rintro ⟨b', a'⟩ ⟨hb', ha', hba'⟩
  have hp := huniq (a', b') ⟨ha', hb', by rw [add_comm, hba']⟩
  exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)

lemma AddTiling.inj {G : Type*} [AddCommGroup G] {A B : Finset G} (h : AddTiling A B)
    {a₁ a₂ b₁ b₂ : G} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (heq : a₁ + b₁ = a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨p, _, huniq⟩ := h (a₂ + b₂)
  have h1 := huniq (a₁, b₁) ⟨ha₁, hb₁, heq⟩
  have h2 := huniq (a₂, b₂) ⟨ha₂, hb₂, rfl⟩
  have h12 := h1.trans h2.symm
  exact ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩

lemma AddTiling.map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (e : G ≃+ H) {A B : Finset G} (h : AddTiling A B) :
    AddTiling (A.image e) (B.image e) := by
  intro g
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := h (e.symm g)
  refine ⟨(e a, e b), ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, ?_⟩, ?_⟩
  · rw [← map_add, hab, e.apply_symm_apply]
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rw [Finset.mem_image] at hx hy
    obtain ⟨a', ha', rfl⟩ := hx
    obtain ⟨b', hb', rfl⟩ := hy
    have hab' : a' + b' = e.symm g := e.injective (by rw [map_add, hxy, e.apply_symm_apply])
    have hp := huniq (a', b') ⟨ha', hb', hab'⟩
    rcases Prod.ext_iff.mp hp with ⟨rfl, rfl⟩
    rfl

private noncomputable def indG (R : Type*) [Semiring R] {G : Type*} [DecidableEq G]
    (A : Finset G) : AddMonoidAlgebra R G :=
  ∑ a ∈ A, AddMonoidAlgebra.single a (1 : R)

private noncomputable def univG (R : Type*) [Semiring R] (G : Type*) [Fintype G] [DecidableEq G] :
    AddMonoidAlgebra R G :=
  indG R (Finset.univ : Finset G)

private lemma coeff_indG {R : Type*} [Semiring R] {G : Type*} [DecidableEq G]
    (A : Finset G) (g : G) :
    (indG R A).coeff g = if g ∈ A then 1 else 0 := by
  classical
  simp only [indG, AddMonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq]

private lemma coeff_univG {R : Type*} [Semiring R] {G : Type*} [Fintype G] [DecidableEq G]
    (g : G) :
    (univG R G).coeff g = 1 := by
  simp [univG, coeff_indG]

private lemma coeff_indG_mul {R : Type*} [Semiring R] {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) (g : G) :
    (indG R A * indG R B).coeff g =
      ∑ a ∈ A, ∑ b ∈ B, if a + b = g then (1 : R) else 0 := by
  classical
  dsimp [indG]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul,
    AddMonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [eq_comm (a := g)]

private lemma addTiling_of_indG_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hmul : indG ℤ A * indG ℤ B = univG ℤ G) :
    AddTiling A B := by
  intro g
  have hg := congrArg (fun f : AddMonoidAlgebra ℤ G => f.coeff g) hmul
  rw [coeff_indG_mul, coeff_univG] at hg
  have hsum : (∑ a ∈ A, ∑ b ∈ B, if a + b = g then (1 : ℕ) else 0) = 1 := by
    have hcast : ((∑ a ∈ A, ∑ b ∈ B, if a + b = g then (1 : ℕ) else 0 : ℕ) : ℤ) = 1 := by
      push_cast
      exact hg
    exact Int.ofNat.inj hcast
  have hcard : ((A ×ˢ B).filter (fun p : G × G => p.1 + p.2 = g)).card = 1 := by
    rw [Finset.card_filter, Finset.sum_product]
    exact hsum
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hmem : p ∈ (A ×ˢ B).filter (fun q : G × G => q.1 + q.2 = g) := by
    rw [hp]; exact Finset.mem_singleton_self p
  rw [Finset.mem_filter, Finset.mem_product] at hmem
  refine ⟨p, ⟨hmem.1.1, hmem.1.2, hmem.2⟩, ?_⟩
  rintro q ⟨hq1, hq2, hq3⟩
  have hqmem : q ∈ (A ×ˢ B).filter (fun q : G × G => q.1 + q.2 = g) := by
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hq1, hq2⟩, hq3⟩
  rw [hp, Finset.mem_singleton] at hqmem
  exact hqmem

end AddTilingHelpers

section Lemma3Parity

private def zmodRingEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by
  subst h; exact RingEquiv.refl _

/-- CRT isomorphism `ZMod (2^k * r) ≃+* ZMod r × ZMod (2^k)` for odd `r`. -/
noncomputable def crtProdEquiv (k r : ℕ) (hr : Odd r) :
    ZMod (2 ^ k * r) ≃+* ZMod r × ZMod (2 ^ k) :=
  letI : NeZero r := ⟨hr.pos.ne'⟩
  let hcomm : 2 ^ k * r = r * 2 ^ k := mul_comm _ _
  let e1 : ZMod (2 ^ k * r) ≃+* ZMod (r * 2 ^ k) := ZMod.ringEquivCongr hcomm
  have hcop : Nat.Coprime r (2 ^ k) := (Nat.coprime_two_right.mpr hr).pow_right k
  e1.trans (ZMod.chineseRemainder hcop)

lemma crtProdEquiv_natCast (k r : ℕ) (hr : Odd r) (m : ℕ) :
    crtProdEquiv k r hr (m : ZMod (2 ^ k * r)) = ((m : ZMod r), (m : ZMod (2 ^ k))) := by
  simp only [map_natCast]
  rfl

lemma crtProdEquiv_val_mod_two {q r : ℕ} (hr : Odd r) (x : ZMod (2 ^ (q + 1) * r)) :
    (crtProdEquiv (q + 1) r hr x).2.val % 2 = x.val % 2 := by
  have : NeZero r := ⟨hr.pos.ne'⟩
  have : NeZero (2 ^ (q + 1) * r) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) hr.pos.ne'⟩
  have hx : x = (x.val : ZMod (2 ^ (q + 1) * r)) := (ZMod.natCast_zmod_val x).symm
  conv_lhs => rw [hx, crtProdEquiv_natCast]
  dsimp only
  rw [ZMod.val_natCast]
  have h2dvd : 2 ∣ 2 ^ (q + 1) := dvd_pow_self 2 (Nat.succ_ne_zero q)
  exact Nat.mod_mod_of_dvd x.val h2dvd

/-- Parity-splitting and halving map in `ZMod r × ZMod (2^(q+1)) → ZMod r × ZMod (2^q)`. -/
def halfSlice {r q : ℕ} (b : ℕ) (A : Finset (ZMod r × ZMod (2 ^ (q + 1)))) :
    Finset (ZMod r × ZMod (2 ^ q)) :=
  (A.filter (fun x => x.2.val % 2 = b)).image
    (fun x => (x.1, ((x.2.val / 2 : ℕ) : ZMod (2 ^ q))))

lemma mem_halfSlice {r q b : ℕ} {A : Finset (ZMod r × ZMod (2 ^ (q + 1)))}
    {y : ZMod r × ZMod (2 ^ q)} :
    y ∈ halfSlice b A ↔
      ∃ x ∈ A, x.2.val % 2 = b ∧ x.1 = y.1 ∧ ((x.2.val / 2 : ℕ) : ZMod (2 ^ q)) = y.2 := by
  simp only [halfSlice, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxA, hxb⟩, hxy⟩
    exact ⟨x, hxA, hxb, congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩
  · rintro ⟨x, hxA, hxb, h1, h2⟩
    exact ⟨x, ⟨hxA, hxb⟩, Prod.ext h1 h2⟩

lemma halfSlice_injOn {r q b : ℕ} (A : Finset (ZMod r × ZMod (2 ^ (q + 1)))) :
    Set.InjOn (fun x : ZMod r × ZMod (2 ^ (q + 1)) => (x.1, ((x.2.val / 2 : ℕ) : ZMod (2 ^ q))))
      (A.filter (fun x => x.2.val % 2 = b)) := by
  intro x hx y hy heq
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
  have hxlt : x.2.val < 2 ^ (q + 1) := ZMod.val_lt x.2
  have hylt : y.2.val < 2 ^ (q + 1) := ZMod.val_lt y.2
  have hqpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
  have hdx : x.2.val / 2 < 2 ^ q := by omega
  have hdy : y.2.val / 2 < 2 ^ q := by omega
  have hdiv : x.2.val / 2 = y.2.val / 2 := by
    have hval := congrArg ZMod.val h2
    rwa [ZMod.val_natCast_of_lt hdx, ZMod.val_natCast_of_lt hdy] at hval
  have hmod : x.2.val % 2 = y.2.val % 2 := hx.2.trans hy.2.symm
  have hval2 : x.2.val = y.2.val := by omega
  exact Prod.ext h1 (ZMod.val_injective (2 ^ (q + 1)) hval2)

lemma card_halfSlice {r q b : ℕ} (A : Finset (ZMod r × ZMod (2 ^ (q + 1)))) :
    (halfSlice b A).card = (A.filter (fun x => x.2.val % 2 = b)).card :=
  Finset.card_image_of_injOn (halfSlice_injOn A)

lemma card_evenPart_eq_halfSlice {q r : ℕ} (hr : Odd r) (U : Finset (ZMod (2 ^ (q + 1) * r))) :
    (evenPart U).card = (halfSlice 0 (U.image (crtProdEquiv (q + 1) r hr))).card := by
  rw [card_halfSlice]
  have hfilter : ((U.image (crtProdEquiv (q + 1) r hr)).filter (fun x => x.2.val % 2 = 0)) =
      (evenPart U).image (crtProdEquiv (q + 1) r hr) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, evenPart]
    constructor
    · rintro ⟨⟨x, hxU, rfl⟩, hy0⟩
      refine ⟨x, ⟨hxU, ?_⟩, rfl⟩
      rw [Nat.even_iff, ← crtProdEquiv_val_mod_two hr x]
      exact hy0
    · rintro ⟨x, ⟨hxU, hxe⟩, rfl⟩
      refine ⟨⟨x, hxU, rfl⟩, ?_⟩
      rw [crtProdEquiv_val_mod_two hr x]
      exact Nat.even_iff.mp hxe
  rw [hfilter, Finset.card_image_of_injective _ (crtProdEquiv (q + 1) r hr).injective]

lemma card_oddPart_eq_halfSlice {q r : ℕ} (hr : Odd r) (U : Finset (ZMod (2 ^ (q + 1) * r))) :
    (oddPart U).card = (halfSlice 1 (U.image (crtProdEquiv (q + 1) r hr))).card := by
  rw [card_halfSlice]
  have hfilter : ((U.image (crtProdEquiv (q + 1) r hr)).filter (fun x => x.2.val % 2 = 1)) =
      (oddPart U).image (crtProdEquiv (q + 1) r hr) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, oddPart]
    constructor
    · rintro ⟨⟨x, hxU, rfl⟩, hy1⟩
      refine ⟨x, ⟨hxU, ?_⟩, rfl⟩
      rw [Nat.odd_iff, ← crtProdEquiv_val_mod_two hr x]
      exact hy1
    · rintro ⟨x, ⟨hxU, hxo⟩, rfl⟩
      refine ⟨⟨x, hxU, rfl⟩, ?_⟩
      rw [crtProdEquiv_val_mod_two hr x]
      exact Nat.odd_iff.mp hxo
  rw [hfilter, Finset.card_image_of_injective _ (crtProdEquiv (q + 1) r hr).injective]

private lemma halfSlice_pair_iff_even_add {r q i j : ℕ} (_hi : i < 2) (_hj : j < 2)
    (u v : ZMod r × ZMod (2 ^ (q + 1))) (hu : u.2.val % 2 = i) (hv : v.2.val % 2 = j)
    (g : ZMod r × ZMod (2 ^ q)) :
    (u.1 + v.1 = g.1 ∧
      (((u.2.val / 2 : ℕ) : ZMod (2 ^ q)) + ((v.2.val / 2 : ℕ) : ZMod (2 ^ q)) = g.2)) ↔
    (u + v = (g.1, ((2 * g.2.val + (i + j) : ℕ) : ZMod (2 ^ (q + 1))))) := by
  have hu_eq : u.2.val = 2 * (u.2.val / 2) + i := by omega
  have hv_eq : v.2.val = 2 * (v.2.val / 2) + j := by omega
  have huv_eq : u.2 + v.2 = ((u.2.val + v.2.val : ℕ) : ZMod (2 ^ (q + 1))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2_eq : ((u.2.val / 2 : ℕ) : ZMod (2 ^ q)) + ((v.2.val / 2 : ℕ) : ZMod (2 ^ q)) =
      (((u.2.val / 2 + v.2.val / 2 : ℕ)) : ZMod (2 ^ q)) := by
    rw [Nat.cast_add]
  have hqpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
  constructor
  · rintro ⟨h1, h2⟩
    apply Prod.ext h1
    change u.2 + v.2 = ((2 * g.2.val + (i + j) : ℕ) : ZMod (2 ^ (q + 1)))
    rw [huv_eq, hu_eq, hv_eq]
    rw [h2_eq, ← ZMod.natCast_zmod_val g.2, ZMod.natCast_eq_natCast_iff] at h2
    rw [ZMod.natCast_eq_natCast_iff]
    have hmul : 2 * (u.2.val / 2 + v.2.val / 2) ≡ 2 * g.2.val [MOD 2 * 2 ^ q] := by
      rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congrArg (2 * ·) h2
    have hmul' : 2 * (u.2.val / 2 + v.2.val / 2) ≡ 2 * g.2.val [MOD 2 ^ (q + 1)] := by
      simpa [Nat.ModEq, hqpow] using hmul
    have hadd : 2 * (u.2.val / 2) + i + (2 * (v.2.val / 2) + j) =
        2 * (u.2.val / 2 + v.2.val / 2) + (i + j) := by ring
    rw [hadd]
    exact hmul'.add_right (i + j)
  · intro heq
    have h1 : u.1 + v.1 = g.1 := congrArg Prod.fst heq
    have h2' : u.2 + v.2 = ((2 * g.2.val + (i + j) : ℕ) : ZMod (2 ^ (q + 1))) :=
      congrArg Prod.snd heq
    refine ⟨h1, ?_⟩
    rw [h2_eq, ← ZMod.natCast_zmod_val g.2, ZMod.natCast_eq_natCast_iff]
    rw [huv_eq, hu_eq, hv_eq, ZMod.natCast_eq_natCast_iff] at h2'
    have hadd : 2 * (u.2.val / 2) + i + (2 * (v.2.val / 2) + j) =
        2 * (u.2.val / 2 + v.2.val / 2) + (i + j) := by ring
    rw [hadd] at h2'
    have hcancel : 2 * (u.2.val / 2 + v.2.val / 2) ≡ 2 * g.2.val [MOD 2 ^ (q + 1)] :=
      Nat.ModEq.add_right_cancel' (i + j) h2'
    have hcancel' : 2 * (u.2.val / 2 + v.2.val / 2) ≡ 2 * g.2.val [MOD 2 * 2 ^ q] := by
      simpa [Nat.ModEq, hqpow] using hcancel
    exact Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hcancel'

private lemma coeff_add_apply {R : Type*} [Semiring R] {G : Type*}
    (f g : AddMonoidAlgebra R G) (x : G) :
    (f + g).coeff x = f.coeff x + g.coeff x :=
  rfl

private lemma coeff_F_eq_card {r q i j : ℕ} (hi : i < 2) (hj : j < 2)
    (U' V' : Finset (ZMod r × ZMod (2 ^ (q + 1))))
    (g : ZMod r × ZMod (2 ^ q)) :
    (indG ℤ (halfSlice i U') * indG ℤ (halfSlice j V')).coeff g =
      (((U' ×ˢ V').filter (fun p =>
        p.1.2.val % 2 = i ∧ p.2.2.val % 2 = j ∧
        p.1 + p.2 = (g.1, ((2 * g.2.val + (i + j) : ℕ) : ZMod (2 ^ (q + 1)))))).card : ℤ) := by
  classical
  rw [coeff_indG_mul]
  have hnat : ((∑ a ∈ halfSlice i U', ∑ b ∈ halfSlice j V',
      if a + b = g then (1 : ℕ) else 0 : ℕ) : ℤ) =
      ∑ a ∈ halfSlice i U', ∑ b ∈ halfSlice j V', if a + b = g then (1 : ℤ) else 0 := by
    push_cast; rfl
  rw [← hnat]
  congr 1
  have h1 : (∑ a ∈ halfSlice i U', ∑ b ∈ halfSlice j V', if a + b = g then (1 : ℕ) else 0) =
      ((halfSlice i U' ×ˢ halfSlice j V').filter (fun p => p.1 + p.2 = g)).card := by
    rw [Finset.card_filter, Finset.sum_product]
  rw [h1]
  refine (Finset.card_bij
    (fun p _ => ((p.1.1, ((p.1.2.val / 2 : ℕ) : ZMod (2 ^ q))),
      (p.2.1, ((p.2.2.val / 2 : ℕ) : ZMod (2 ^ q)))))
    ?_ ?_ ?_).symm
  · rintro ⟨u, v⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hu, hv⟩, hui, hvj, huv⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hui⟩),
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, hvj⟩)⟩, ?_⟩
    have hiff := (halfSlice_pair_iff_even_add hi hj u v hui hvj g).mpr huv
    exact Prod.ext hiff.1 hiff.2
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hu := halfSlice_injOn U' (Finset.mem_filter.mpr ⟨hp₁.1.1, hp₁.2.1⟩)
      (Finset.mem_filter.mpr ⟨hp₂.1.1, hp₂.2.1⟩) (congrArg Prod.fst heq)
    have hv := halfSlice_injOn V' (Finset.mem_filter.mpr ⟨hp₁.1.2, hp₁.2.2.1⟩)
      (Finset.mem_filter.mpr ⟨hp₂.1.2, hp₂.2.2.1⟩) (congrArg Prod.snd heq)
    exact Prod.ext hu hv
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha, hb⟩, habg⟩
    rcases mem_halfSlice.mp ha with ⟨u, hu, hui, hu1, hu2⟩
    rcases mem_halfSlice.mp hb with ⟨v, hv, hvj, hv1, hv2⟩
    refine ⟨(u, v), ?_, Prod.ext (Prod.ext hu1 hu2) (Prod.ext hv1 hv2)⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hu, hv⟩, hui, hvj, ?_⟩
    rw [← halfSlice_pair_iff_even_add hi hj u v hui hvj g]
    have h1 : u.1 + v.1 = g.1 := by rw [hu1, hv1]; exact congrArg Prod.fst habg
    have h2 : ((u.2.val / 2 : ℕ) : ZMod (2 ^ q)) + ((v.2.val / 2 : ℕ) : ZMod (2 ^ q)) = g.2 := by
      rw [hu2, hv2]; exact congrArg Prod.snd habg
    exact ⟨h1, h2⟩

private lemma coeff_F_boolean {r q i j : ℕ} (hi : i < 2) (hj : j < 2)
    {U' V' : Finset (ZMod r × ZMod (2 ^ (q + 1)))} (hUV : AddTiling U' V')
    (g : ZMod r × ZMod (2 ^ q)) :
    (indG ℤ (halfSlice i U') * indG ℤ (halfSlice j V')).coeff g = 0 ∨
      (indG ℤ (halfSlice i U') * indG ℤ (halfSlice j V')).coeff g = 1 := by
  rw [coeff_F_eq_card hi hj U' V' g]
  set S := (U' ×ˢ V').filter (fun p =>
    p.1.2.val % 2 = i ∧ p.2.2.val % 2 = j ∧
    p.1 + p.2 = (g.1, ((2 * g.2.val + (i + j) : ℕ) : ZMod (2 ^ (q + 1)))))
  have hle : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    obtain ⟨h1, h2⟩ := hUV.inj hp₁.1.1 hp₂.1.1 hp₁.1.2 hp₂.1.2 (hp₁.2.2.2.trans hp₂.2.2.2.symm)
    exact Prod.ext h1 h2
  omega

private lemma halfSlice_eq_even {r q : ℕ} [NeZero r]
    {U' V' : Finset (ZMod r × ZMod (2 ^ (q + 1)))} (hUV : AddTiling U' V') :
    indG ℤ (halfSlice 0 U') * indG ℤ (halfSlice 0 V') +
      AddMonoidAlgebra.single ((0 : ZMod r), (1 : ZMod (2 ^ q))) 1 *
        (indG ℤ (halfSlice 1 U') * indG ℤ (halfSlice 1 V')) =
      univG ℤ (ZMod r × ZMod (2 ^ q)) := by
  ext g
  rw [coeff_add_apply, coeff_univG]
  have hshift : (AddMonoidAlgebra.single ((0 : ZMod r), (1 : ZMod (2 ^ q))) (1 : ℤ) *
      (indG ℤ (halfSlice 1 U') * indG ℤ (halfSlice 1 V'))).coeff g =
      (indG ℤ (halfSlice 1 U') * indG ℤ (halfSlice 1 V')).coeff (g.1, g.2 - 1) := by
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    congr 1
    ext <;> simp [sub_eq_add_neg, add_comm]
  rw [hshift, coeff_F_eq_card (by decide) (by decide) U' V' g,
    coeff_F_eq_card (by decide) (by decide) U' V' (g.1, g.2 - 1)]
  have h2eq : ((2 * (g.2 - 1).val + (1 + 1) : ℕ) : ZMod (2 ^ (q + 1))) =
      ((2 * g.2.val : ℕ) : ZMod (2 ^ (q + 1))) := by
    have hqpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    have hmod : (g.2 - 1 + 1 : ZMod (2 ^ q)) = g.2 := sub_add_cancel g.2 1
    rw [← ZMod.natCast_zmod_val (g.2 - 1), ← ZMod.natCast_zmod_val g.2] at hmod
    have h1 : ((g.2 - 1).val + 1 : ℕ) ≡ g.2.val [MOD 2 ^ q] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [Nat.cast_add]
    rw [ZMod.natCast_eq_natCast_iff, hqpow]
    have h2 : 2 * ((g.2 - 1).val + 1) ≡ 2 * g.2.val [MOD 2 * 2 ^ q] := by
      rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congrArg (2 * ·) h1
    simpa [mul_add] using h2
  rw [h2eq]
  set target : ZMod r × ZMod (2 ^ (q + 1)) := (g.1, ((2 * g.2.val : ℕ) : ZMod (2 ^ (q + 1))))
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, huniq⟩ := hUV target
  have hmod_sum : (u.2.val + v.2.val) % 2 = 0 := by
    have hsnd : u.2 + v.2 = ((2 * g.2.val : ℕ) : ZMod (2 ^ (q + 1))) := congrArg Prod.snd huv
    have hval := congrArg ZMod.val hsnd
    rw [ZMod.val_add, ZMod.val_natCast] at hval
    have h2dvd : 2 ∣ 2 ^ (q + 1) := dvd_pow_self 2 (Nat.succ_ne_zero q)
    have h1 := congrArg (· % 2) hval
    rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mod_mod_of_dvd _ h2dvd] at h1
    simpa [Nat.mul_mod_right] using h1
  have h00_or_11 : (u.2.val % 2 = 0 ∧ v.2.val % 2 = 0) ∨
      (u.2.val % 2 = 1 ∧ v.2.val % 2 = 1) := by
    omega
  have hcard_one : ∀ {S : Finset ((ZMod r × ZMod (2 ^ (q + 1))) × (ZMod r × ZMod (2 ^ (q + 1))))},
      (∀ p ∈ S, p.1 ∈ U' ∧ p.2 ∈ V' ∧ p.1 + p.2 = target) → (u, v) ∈ S → S.card = 1 := by
    intro S hS huvS
    rw [Finset.card_eq_one]
    refine ⟨(u, v), ?_⟩
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro hp; exact huniq p (hS p hp)
    · rintro rfl; exact huvS
  have hcard_empty : ∀ {S : Finset ((ZMod r × ZMod (2 ^ (q + 1))) × (ZMod r × ZMod (2 ^ (q + 1))))},
      (∀ p ∈ S, p.1 ∈ U' ∧ p.2 ∈ V' ∧ p.1 + p.2 = target) → (u, v) ∉ S → S.card = 0 := by
    intro S hS hnot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have heq := huniq p (hS p hp)
    subst heq
    exact hnot hp
  rcases h00_or_11 with ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩
  · have hc0 : ((U' ×ˢ V').filter (fun p => p.1.2.val % 2 = 0 ∧ p.2.2.val % 2 = 0 ∧
        p.1 + p.2 = (g.1, ((2 * g.2.val + (0 + 0) : ℕ) : ZMod (2 ^ (q + 1)))))).card = 1 := by
      apply hcard_one
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, by simpa [target] using hp.2.2.2⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hu, hv⟩, hu0, hv0, by simpa [target] using huv⟩
    have hc1 : ((U' ×ˢ V').filter (fun p => p.1.2.val % 2 = 1 ∧ p.2.2.val % 2 = 1 ∧
        p.1 + p.2 = target)).card = 0 := by
      apply hcard_empty
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, hp.2.2.2⟩
      · intro hmem
        rw [Finset.mem_filter] at hmem
        dsimp only at hmem
        omega
    rw [hc0, hc1]; norm_num
  · have hc0 : ((U' ×ˢ V').filter (fun p => p.1.2.val % 2 = 0 ∧ p.2.2.val % 2 = 0 ∧
        p.1 + p.2 = (g.1, ((2 * g.2.val + (0 + 0) : ℕ) : ZMod (2 ^ (q + 1)))))).card = 0 := by
      apply hcard_empty
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, by simpa [target] using hp.2.2.2⟩
      · intro hmem
        rw [Finset.mem_filter] at hmem
        dsimp only at hmem
        omega
    have hc1 : ((U' ×ˢ V').filter (fun p => p.1.2.val % 2 = 1 ∧ p.2.2.val % 2 = 1 ∧
        p.1 + p.2 = target)).card = 1 := by
      apply hcard_one
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, hp.2.2.2⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hu, hv⟩, hu1, hv1, huv⟩
    rw [hc0, hc1]; norm_num

private lemma halfSlice_eq_odd {r q : ℕ} [NeZero r]
    {U' V' : Finset (ZMod r × ZMod (2 ^ (q + 1)))} (hUV : AddTiling U' V') :
    indG ℤ (halfSlice 0 U') * indG ℤ (halfSlice 1 V') +
      indG ℤ (halfSlice 1 U') * indG ℤ (halfSlice 0 V') =
      univG ℤ (ZMod r × ZMod (2 ^ q)) := by
  ext g
  rw [coeff_add_apply, coeff_univG,
    coeff_F_eq_card (by decide) (by decide) U' V' g,
    coeff_F_eq_card (by decide) (by decide) U' V' g]
  set target : ZMod r × ZMod (2 ^ (q + 1)) :=
    (g.1, ((2 * g.2.val + 1 : ℕ) : ZMod (2 ^ (q + 1))))
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, huniq⟩ := hUV target
  have hmod_sum : (u.2.val + v.2.val) % 2 = 1 := by
    have hsnd : u.2 + v.2 = ((2 * g.2.val + 1 : ℕ) : ZMod (2 ^ (q + 1))) := congrArg Prod.snd huv
    have hval := congrArg ZMod.val hsnd
    rw [ZMod.val_add, ZMod.val_natCast] at hval
    have h2dvd : 2 ∣ 2 ^ (q + 1) := dvd_pow_self 2 (Nat.succ_ne_zero q)
    have h1 := congrArg (· % 2) hval
    rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mod_mod_of_dvd _ h2dvd] at h1
    simpa [Nat.add_mod, Nat.mul_mod_right] using h1
  have h01_or_10 : (u.2.val % 2 = 0 ∧ v.2.val % 2 = 1) ∨
      (u.2.val % 2 = 1 ∧ v.2.val % 2 = 0) := by
    omega
  have hcard_one : ∀ {S : Finset ((ZMod r × ZMod (2 ^ (q + 1))) × (ZMod r × ZMod (2 ^ (q + 1))))},
      (∀ p ∈ S, p.1 ∈ U' ∧ p.2 ∈ V' ∧ p.1 + p.2 = target) → (u, v) ∈ S → S.card = 1 := by
    intro S hS huvS
    rw [Finset.card_eq_one]
    refine ⟨(u, v), ?_⟩
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro hp; exact huniq p (hS p hp)
    · rintro rfl; exact huvS
  have hcard_empty : ∀ {S : Finset ((ZMod r × ZMod (2 ^ (q + 1))) × (ZMod r × ZMod (2 ^ (q + 1))))},
      (∀ p ∈ S, p.1 ∈ U' ∧ p.2 ∈ V' ∧ p.1 + p.2 = target) → (u, v) ∉ S → S.card = 0 := by
    intro S hS hnot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have heq := huniq p (hS p hp)
    subst heq
    exact hnot hp
  rcases h01_or_10 with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
  · have hc01 : ((U' ×ˢ V').filter (fun p => p.1.2.val % 2 = 0 ∧ p.2.2.val % 2 = 1 ∧
        p.1 + p.2 = (g.1, ((2 * g.2.val + (0 + 1) : ℕ) : ZMod (2 ^ (q + 1)))))).card = 1 := by
      apply hcard_one
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, by simpa [target] using hp.2.2.2⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hu, hv⟩, hu0, hv1, by simpa [target] using huv⟩
    have hc10 : ((U' ×ˢ V').filter (fun p => p.1.2.val % 2 = 1 ∧ p.2.2.val % 2 = 0 ∧
        p.1 + p.2 = (g.1, ((2 * g.2.val + (1 + 0) : ℕ) : ZMod (2 ^ (q + 1)))))).card = 0 := by
      apply hcard_empty
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, by simpa [target] using hp.2.2.2⟩
      · intro hmem
        rw [Finset.mem_filter] at hmem
        dsimp only at hmem
        omega
    rw [hc01, hc10]; norm_num
  · have hc01 : ((U' ×ˢ V').filter (fun p => p.1.2.val % 2 = 0 ∧ p.2.2.val % 2 = 1 ∧
        p.1 + p.2 = (g.1, ((2 * g.2.val + (0 + 1) : ℕ) : ZMod (2 ^ (q + 1)))))).card = 0 := by
      apply hcard_empty
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, by simpa [target] using hp.2.2.2⟩
      · intro hmem
        rw [Finset.mem_filter] at hmem
        dsimp only at hmem
        omega
    have hc10 : ((U' ×ˢ V').filter (fun p => p.1.2.val % 2 = 1 ∧ p.2.2.val % 2 = 0 ∧
        p.1 + p.2 = (g.1, ((2 * g.2.val + (1 + 0) : ℕ) : ZMod (2 ^ (q + 1)))))).card = 1 := by
      apply hcard_one
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.1, hp.1.2, by simpa [target] using hp.2.2.2⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hu, hv⟩, hu1, hv0, by simpa [target] using huv⟩
    rw [hc01, hc10]; norm_num

private lemma isPrimitiveRoot_sqrt_two_pow {m : ℕ} (hm : 1 ≤ m) {θ w : ℂ}
    (hθ : IsPrimitiveRoot θ (2 ^ m)) (hw : w ^ 2 = θ) :
    IsPrimitiveRoot w (2 ^ (m + 1)) := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [pow_succ', pow_mul, hw, hθ.pow_eq_one]
  · intro l hl
    have hθl : θ ^ l = 1 := by rw [← hw, ← pow_mul, mul_comm 2 l, pow_mul, hl, one_pow]
    have hdvd : 2 ^ m ∣ l := (hθ.pow_eq_one_iff_dvd l).mp hθl
    rcases hdvd with ⟨k, rfl⟩
    have hm1 : w ^ (2 ^ m) = -1 := by
      have hsq : (w ^ (2 ^ m)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hw, hθ.pow_eq_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exfalso
        have hk : m = (m - 1) + 1 := by omega
        have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
        have hpos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
        have hpow : θ ^ (2 ^ (m - 1)) = 1 := by
          rw [← hw, ← pow_mul, show 2 * 2 ^ (m - 1) = 2 ^ m by conv_rhs => rw [hk, pow_succ']]
          exact h1
        have hd : 2 ^ m ∣ 2 ^ (m - 1) := (hθ.pow_eq_one_iff_dvd _).mp hpow
        exact Nat.not_dvd_of_pos_of_lt hpos hlt hd
      · exact hm1
    have hneg1 : (-1 : ℂ) ^ k = 1 := by rw [← hm1, ← pow_mul, hl]
    have heven : Even k := (neg_one_pow_eq_one_iff_even (by norm_num)).mp hneg1
    rcases heven with ⟨k', rfl⟩
    refine ⟨k', ?_⟩
    rw [pow_succ]
    ring

private lemma no_sqrt_of_primitive_two_pow_in_cyclotomic
    {d₁ m : ℕ} (hd₁_odd : Odd d₁) (hm : 1 ≤ m)
    {ξ θ u₀ u₁ : ℂ} (hξ : IsPrimitiveRoot ξ d₁) (hθ : IsPrimitiveRoot θ (2 ^ m))
    (hu₀_mem : u₀ ∈ IntermediateField.adjoin ℚ ({ξ, θ} : Set ℂ))
    (hu₁_mem : u₁ ∈ IntermediateField.adjoin ℚ ({ξ, θ} : Set ℂ))
    (hu₁_ne : u₁ ≠ 0)
    (hsq : u₀ ^ 2 = θ * u₁ ^ 2) : False := by
  have hd₁_pos : 0 < d₁ := hd₁_odd.pos
  have h2m_pos : 0 < 2 ^ m := pow_pos (by decide) m
  have hcop1 : Nat.Coprime d₁ (2 ^ m) := (Nat.coprime_two_right.mpr hd₁_odd).pow_right m
  have hcop2 : Nat.Coprime d₁ (2 ^ (m + 1)) := (Nat.coprime_two_right.mpr hd₁_odd).pow_right (m + 1)
  set w : ℂ := u₀ / u₁
  have hw_sq : w ^ 2 = θ := by
    rw [div_pow, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hu₁_ne)]
  have hw_prim : IsPrimitiveRoot w (2 ^ (m + 1)) := isPrimitiveRoot_sqrt_two_pow hm hθ hw_sq
  set d : ℕ := d₁ * 2 ^ m
  have hd_pos : 0 < d := Nat.mul_pos hd₁_pos h2m_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  set ζ : ℂ := ξ * θ
  have hζ_ord : orderOf ζ = d := by
    have h := (Commute.all ξ θ).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hξ.eq_orderOf, ← hθ.eq_orderOf]; exact hcop1)
    rw [← hξ.eq_orderOf, ← hθ.eq_orderOf] at h
    exact h
  have hζ_prim : IsPrimitiveRoot ζ d := hζ_ord ▸ IsPrimitiveRoot.orderOf ζ
  set η : ℂ := ξ * w
  have hη_ord : orderOf η = 2 * d := by
    have h := (Commute.all ξ w).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hξ.eq_orderOf, ← hw_prim.eq_orderOf]; exact hcop2)
    rw [← hξ.eq_orderOf, ← hw_prim.eq_orderOf] at h
    calc orderOf η = d₁ * 2 ^ (m + 1) := h
      _ = 2 * d := by dsimp [d]; rw [pow_succ]; ring
  have hη_prim : IsPrimitiveRoot η (2 * d) := hη_ord ▸ IsPrimitiveRoot.orderOf η
  have hξ_mem : ξ ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
    have hpow : ξ ^ d = 1 := by
      dsimp [d]; rw [pow_mul, hξ.pow_eq_one, one_pow]
    obtain ⟨i, _, hi⟩ := hζ_prim.eq_pow_of_pow_eq_one hpow
    rw [← hi]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
  have hθ_mem : θ ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
    have hpow : θ ^ d = 1 := by
      dsimp [d]; rw [mul_comm, pow_mul, hθ.pow_eq_one, one_pow]
    obtain ⟨i, _, hi⟩ := hζ_prim.eq_pow_of_pow_eq_one hpow
    rw [← hi]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
  have hsub1 : IntermediateField.adjoin ℚ ({ξ, θ} : Set ℂ) ≤
      IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl
    · exact hξ_mem
    · exact hθ_mem
  have hw_mem : w ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ) :=
    div_mem (hsub1 hu₀_mem) (hsub1 hu₁_mem)
  have hη_mem : η ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ) :=
    mul_mem hξ_mem hw_mem
  have hsub2 : IntermediateField.adjoin ℚ ({η} : Set ℂ) ≤
      IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hη_mem
  have hζ_int : IsIntegral ℚ ζ :=
    ⟨Polynomial.X ^ d - 1, Polynomial.monic_X_pow_sub_C _ hd_pos.ne', by
      simp [hζ_prim.pow_eq_one]⟩
  have hη_int : IsIntegral ℚ η :=
    ⟨Polynomial.X ^ (2 * d) - 1, Polynomial.monic_X_pow_sub_C _ (by omega), by
      simp [hη_prim.pow_eq_one]⟩
  have hfin_ζ : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) = d.totient := by
    rw [IntermediateField.adjoin.finrank hζ_int,
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ_prim hd_pos, Polynomial.natDegree_cyclotomic]
  have hfin_η : Module.finrank ℚ (IntermediateField.adjoin ℚ ({η} : Set ℂ)) = (2 * d).totient := by
    rw [IntermediateField.adjoin.finrank hη_int,
      ← Polynomial.cyclotomic_eq_minpoly_rat hη_prim (by omega), Polynomial.natDegree_cyclotomic]
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hζ_int
  have hle : (2 * d).totient ≤ d.totient := by
    rw [← hfin_η, ← hfin_ζ]
    let f : IntermediateField.adjoin ℚ ({η} : Set ℂ) →ₗ[ℚ]
        IntermediateField.adjoin ℚ ({ζ} : Set ℂ) :=
      { toFun := fun x => ⟨x.1, hsub2 x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective f := fun x y h =>
      Subtype.ext (congrArg (fun z : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) => (z : ℂ)) h)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hd_even : Even d := by
    have hm_eq : m = (m - 1) + 1 := by omega
    refine ⟨d₁ * 2 ^ (m - 1), ?_⟩
    have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := by conv_lhs => rw [hm_eq, pow_succ]
    dsimp [d]; rw [h2m]; ring
  rw [Nat.totient_two_mul_of_even hd_even] at hle
  have hpos_tot : 0 < d.totient := Nat.totient_pos.mpr hd_pos
  omega

private noncomputable def evalChar {r q : ℕ} [NeZero r] (ξ θ : ℂ)
    (f : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q))) : ℂ :=
  ∑ g : ZMod r × ZMod (2 ^ q), (f.coeff g : ℂ) * ξ ^ g.1.val * θ ^ g.2.val

private lemma evalChar_add {r q : ℕ} [NeZero r] (ξ θ : ℂ)
    (f₁ f₂ : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q))) :
    evalChar ξ θ (f₁ + f₂) = evalChar ξ θ f₁ + evalChar ξ θ f₂ := by
  simp only [evalChar, coeff_add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

private lemma evalChar_single {r q : ℕ} [NeZero r] (ξ θ : ℂ)
    (a : ZMod r × ZMod (2 ^ q)) (c : ℤ) :
    evalChar ξ θ (AddMonoidAlgebra.single a c) = (c : ℂ) * ξ ^ a.1.val * θ ^ a.2.val := by
  classical
  simp only [evalChar, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hterm : ∀ g : ZMod r × ZMod (2 ^ q),
      (((if g = a then c else 0 : ℤ) : ℂ) * ξ ^ g.1.val * θ ^ g.2.val) =
      if g = a then (c : ℂ) * ξ ^ g.1.val * θ ^ g.2.val else 0 := by
    intro g
    by_cases hga : g = a
    · subst hga; simp
    · simp [hga]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]

private lemma pow_zmod_add_val {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) (a b : ZMod m) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  have hdiv : ζ ^ (a.val + b.val) = ζ ^ ((a.val + b.val) % m) := by
    conv_lhs => rw [← Nat.div_add_mod (a.val + b.val) m, pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [ZMod.val_add, ← hdiv, pow_add]

private lemma evalChar_mul {r q : ℕ} [NeZero r] (ξ θ : ℂ)
    (hξ : ξ ^ r = 1) (hθ : θ ^ (2 ^ q) = 1)
    (f₁ f₂ : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q))) :
    evalChar ξ θ (f₁ * f₂) = evalChar ξ θ f₁ * evalChar ξ θ f₂ := by
  classical
  have hf₁ : f₁ = ∑ a : ZMod r × ZMod (2 ^ q), AddMonoidAlgebra.single a (f₁.coeff a) := by
    ext g
    simp only [AddMonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hf₂ : f₂ = ∑ b : ZMod r × ZMod (2 ^ q), AddMonoidAlgebra.single b (f₂.coeff b) := by
    ext g
    simp only [AddMonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  conv_lhs => rw [hf₁, hf₂]
  rw [Finset.sum_mul]
  have hsum1 : ∀ a : ZMod r × ZMod (2 ^ q),
      evalChar ξ θ (AddMonoidAlgebra.single a (f₁.coeff a) *
        ∑ b : ZMod r × ZMod (2 ^ q), AddMonoidAlgebra.single b (f₂.coeff b)) =
      ∑ b : ZMod r × ZMod (2 ^ q),
        evalChar ξ θ (AddMonoidAlgebra.single a (f₁.coeff a) *
          AddMonoidAlgebra.single b (f₂.coeff b)) := by
    intro a
    rw [Finset.mul_sum]
    clear hf₁ hf₂
    induction (Finset.univ : Finset (ZMod r × ZMod (2 ^ q))) using Finset.induction_on with
    | empty => simp [evalChar]
    | @insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, evalChar_add, ih]
  have hsum0 : ∀ s : Finset (ZMod r × ZMod (2 ^ q)),
      ∀ F : ZMod r × ZMod (2 ^ q) → AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q)),
      evalChar ξ θ (∑ a ∈ s, F a) = ∑ a ∈ s, evalChar ξ θ (F a) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [evalChar]
    | @insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalChar_add, ih]
  rw [hsum0]
  simp_rw [hsum1]
  have hterm : ∀ a b : ZMod r × ZMod (2 ^ q),
      evalChar ξ θ (AddMonoidAlgebra.single a (f₁.coeff a) *
        AddMonoidAlgebra.single b (f₂.coeff b)) =
      ((f₁.coeff a : ℂ) * ξ ^ a.1.val * θ ^ a.2.val) *
        ((f₂.coeff b : ℂ) * ξ ^ b.1.val * θ ^ b.2.val) := by
    intro a b
    rw [AddMonoidAlgebra.single_mul_single, evalChar_single]
    change ((f₁.coeff a * f₂.coeff b : ℤ) : ℂ) * ξ ^ (a.1 + b.1).val * θ ^ (a.2 + b.2).val = _
    rw [Int.cast_mul, pow_zmod_add_val hξ a.1 b.1, pow_zmod_add_val hθ a.2 b.2]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private lemma evalChar_univG_eq_zero {r q : ℕ} [NeZero r] (ξ θ : ℂ)
    (hθ_pow : θ ^ (2 ^ q) = 1) (hθ_ne : θ ≠ 1) :
    evalChar ξ θ (univG ℤ (ZMod r × ZMod (2 ^ q))) = 0 := by
  have hsum : ∑ x : ZMod (2 ^ q), θ ^ x.val = 0 := by
    have hbij : (∑ x : ZMod (2 ^ q), θ ^ x.val) = ∑ i ∈ Finset.range (2 ^ q), θ ^ i := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective (2 ^ q) h
      · intro i hi; exact ⟨(i : ZMod (2 ^ q)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
      · intro _ _; rfl
    rw [hbij, geom_sum_eq hθ_ne, hθ_pow, sub_self, zero_div]
  have hprod : evalChar ξ θ (univG ℤ (ZMod r × ZMod (2 ^ q))) =
      (∑ x₁ : ZMod r, ξ ^ x₁.val) * (∑ x₂ : ZMod (2 ^ q), θ ^ x₂.val) := by
    simp only [evalChar, coeff_univG, Int.cast_one, one_mul]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hprod, hsum, mul_zero]

private lemma evalChar_mem_adjoin {r q : ℕ} [NeZero r] (ξ θ : ℂ)
    (f : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q))) :
    evalChar ξ θ f ∈ IntermediateField.adjoin ℚ ({ξ, θ} : Set ℂ) := by
  apply sum_mem
  intro g _
  apply mul_mem
  · apply mul_mem
    · exact_mod_cast IntermediateField.intCast_mem _ (f.coeff g)
    · exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) _
  · exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _

private lemma char_sum_orthog {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (x a : ZMod m) :
    (∑ k : ZMod m, (ζ ^ k.val) ^ x.val * (ζ ^ k.val)⁻¹ ^ a.val) =
      if x = a then (m : ℂ) else 0 := by
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
  have hterm : ∀ k : ZMod m,
      (ζ ^ k.val) ^ x.val * (ζ ^ k.val)⁻¹ ^ a.val = (ζ ^ (x - a).val) ^ k.val := by
    intro k
    rw [← pow_mul, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ hζ_ne]
    have hpow : (ζ ^ (x - a).val) ^ k.val = ζ ^ ((x - a).val * k.val : ℤ) := by
      rw [← pow_mul, ← zpow_natCast, Nat.cast_mul]
    rw [hpow]
    have hmod : ((k.val * x.val : ℕ) : ℤ) + -((k.val * a.val : ℕ) : ℤ) ≡
        ↑((x - a).val * k.val) [ZMOD m] := by
      have hdiv : ((x - a).val + a.val : ℤ) ≡ (x.val : ℤ) [ZMOD m] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
      have hsub := hdiv.sub_right (a.val : ℤ)
      have h1 : (x.val - a.val : ℤ) ≡ ((x - a).val : ℤ) [ZMOD m] := by
        simpa using hsub.symm
      have h2 := h1.mul_left (k.val : ℤ)
      have hl : ((k.val * x.val : ℕ) : ℤ) + -((k.val * a.val : ℕ) : ℤ) =
          (k.val : ℤ) * ((x.val : ℤ) - (a.val : ℤ)) := by push_cast; ring
      have hr' : (↑((x - a).val * k.val) : ℤ) = (k.val : ℤ) * ((x - a).val : ℤ) := by
        push_cast; ring
      rw [hl, hr']
      exact h2
    obtain ⟨t, ht⟩ := hmod.symm.dvd
    have hdiff : ((k.val * x.val : ℕ) : ℤ) + -((k.val * a.val : ℕ) : ℤ) =
        ((x - a).val : ℤ) * (k.val : ℤ) + (m : ℤ) * t := by
      push_cast at ht ⊢; omega
    have hm_pow : ζ ^ (m : ℤ) = 1 := by rw [zpow_natCast, hζ.pow_eq_one]
    have hmt : ζ ^ ((m : ℤ) * t) = 1 := by rw [zpow_mul, hm_pow, one_zpow]
    rw [hdiff, zpow_add₀ hζ_ne, hmt, mul_one]
  simp_rw [hterm]
  have hbij : (∑ k : ZMod m, (ζ ^ (x - a).val) ^ k.val) =
      ∑ i ∈ Finset.range m, (ζ ^ (x - a).val) ^ i := by
    refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
    · intro k₁ _ k₂ _ h; exact ZMod.val_injective m h
    · intro i hi; exact ⟨(i : ZMod m), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
    · intro _ _; rfl
  rw [hbij]
  split_ifs with hxa
  · subst hxa
    simp [Finset.sum_const]
  · have hsub_ne : (x - a).val ≠ 0 := by
      intro h0
      exact hxa (sub_eq_zero.mp (ZMod.val_injective m (by simpa using h0)))
    have hne1 : ζ ^ (x - a).val ≠ 1 := by
      intro h1
      have hdvd := (hζ.pow_eq_one_iff_dvd _).mp h1
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hsub_ne) (ZMod.val_lt _) hdvd
    rw [geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

private lemma fourier_invariant_second {r q : ℕ} [NeZero r]
    (f : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q)))
    (hvanish : ∀ (j : ZMod r) (k : ZMod (2 ^ q)), k ≠ 0 →
      evalChar (Complex.exp (2 * Real.pi * Complex.I / r) ^ j.val)
        (Complex.exp (2 * Real.pi * Complex.I / (2 ^ q : ℕ)) ^ k.val) f = 0)
    (a₁ : ZMod r) (a₂ : ZMod (2 ^ q)) :
    f.coeff (a₁, a₂) = f.coeff (a₁, 0) := by
  set ξ₀ := Complex.exp (2 * Real.pi * Complex.I / r)
  set θ₀ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ q : ℕ))
  have hξ₀ : IsPrimitiveRoot ξ₀ r := Complex.isPrimitiveRoot_exp r (NeZero.ne r)
  have hθ₀ : IsPrimitiveRoot θ₀ (2 ^ q) :=
    Complex.isPrimitiveRoot_exp (2 ^ q) (pow_pos (by decide) q).ne'
  set S : ℂ := ∑ j : ZMod r, ∑ k : ZMod (2 ^ q),
    evalChar (ξ₀ ^ j.val) (θ₀ ^ k.val) f *
      ((ξ₀ ^ j.val)⁻¹ ^ a₁.val * ((θ₀ ^ k.val)⁻¹ ^ a₂.val - 1))
  have hS0 : S = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = 0
    · subst hk; simp
    · rw [hvanish j k hk, zero_mul]
  have hS1 : S = (r : ℂ) * (2 ^ q : ℂ) * ((f.coeff (a₁, a₂) : ℂ) - (f.coeff (a₁, 0) : ℂ)) := by
    dsimp only [S, evalChar]
    have hexpand : ∀ j : ZMod r, ∀ k : ZMod (2 ^ q),
        (∑ g : ZMod r × ZMod (2 ^ q), (f.coeff g : ℂ) * (ξ₀ ^ j.val) ^ g.1.val *
            (θ₀ ^ k.val) ^ g.2.val) *
          ((ξ₀ ^ j.val)⁻¹ ^ a₁.val * ((θ₀ ^ k.val)⁻¹ ^ a₂.val - 1)) =
        ∑ g : ZMod r × ZMod (2 ^ q), (f.coeff g : ℂ) *
          ((ξ₀ ^ j.val) ^ g.1.val * (ξ₀ ^ j.val)⁻¹ ^ a₁.val) *
          ((θ₀ ^ k.val) ^ g.2.val * (θ₀ ^ k.val)⁻¹ ^ a₂.val -
            (θ₀ ^ k.val) ^ g.2.val * (θ₀ ^ k.val)⁻¹ ^ (0 : ZMod (2 ^ q)).val) := by
      intro j k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [ZMod.val_zero, pow_zero, mul_one]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hsum_k : ∀ k : ZMod (2 ^ q),
        (∑ j : ZMod r, ∑ g : ZMod r × ZMod (2 ^ q), (f.coeff g : ℂ) *
          ((ξ₀ ^ j.val) ^ g.1.val * (ξ₀ ^ j.val)⁻¹ ^ a₁.val) *
          ((θ₀ ^ k.val) ^ g.2.val * (θ₀ ^ k.val)⁻¹ ^ a₂.val -
            (θ₀ ^ k.val) ^ g.2.val * (θ₀ ^ k.val)⁻¹ ^ (0 : ZMod (2 ^ q)).val)) =
        ∑ g : ZMod r × ZMod (2 ^ q), (f.coeff g : ℂ) *
          (∑ j : ZMod r, (ξ₀ ^ j.val) ^ g.1.val * (ξ₀ ^ j.val)⁻¹ ^ a₁.val) *
          ((θ₀ ^ k.val) ^ g.2.val * (θ₀ ^ k.val)⁻¹ ^ a₂.val -
            (θ₀ ^ k.val) ^ g.2.val * (θ₀ ^ k.val)⁻¹ ^ (0 : ZMod (2 ^ q)).val) := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hsum_k]
    rw [Finset.sum_comm]
    have hsum_g : ∀ g : ZMod r × ZMod (2 ^ q),
        (∑ k : ZMod (2 ^ q), (f.coeff g : ℂ) *
          (∑ j : ZMod r, (ξ₀ ^ j.val) ^ g.1.val * (ξ₀ ^ j.val)⁻¹ ^ a₁.val) *
          ((θ₀ ^ k.val) ^ g.2.val * (θ₀ ^ k.val)⁻¹ ^ a₂.val -
            (θ₀ ^ k.val) ^ g.2.val * (θ₀ ^ k.val)⁻¹ ^ (0 : ZMod (2 ^ q)).val)) =
        (f.coeff g : ℂ) * (if g.1 = a₁ then (r : ℂ) else 0) *
          ((if g.2 = a₂ then ((2 ^ q : ℕ) : ℂ) else 0) -
            (if g.2 = 0 then ((2 ^ q : ℕ) : ℂ) else 0)) := by
      intro g
      rw [← Finset.mul_sum, char_sum_orthog hξ₀ g.1 a₁, Finset.sum_sub_distrib,
        char_sum_orthog hθ₀ g.2 a₂, char_sum_orthog hθ₀ g.2 0]
    simp_rw [hsum_g]
    have hprod_sum : (∑ g : ZMod r × ZMod (2 ^ q), (f.coeff g : ℂ) *
          (if g.1 = a₁ then (r : ℂ) else 0) *
          ((if g.2 = a₂ then ((2 ^ q : ℕ) : ℂ) else 0) -
            (if g.2 = 0 then ((2 ^ q : ℕ) : ℂ) else 0))) =
        ∑ g₁ : ZMod r, ∑ g₂ : ZMod (2 ^ q), (f.coeff (g₁, g₂) : ℂ) *
          (if g₁ = a₁ then (r : ℂ) else 0) *
          ((if g₂ = a₂ then ((2 ^ q : ℕ) : ℂ) else 0) -
            (if g₂ = 0 then ((2 ^ q : ℕ) : ℂ) else 0)) := by
      rw [← Fintype.sum_prod_type']
    rw [hprod_sum]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_sub, Finset.sum_sub_distrib]
    push_cast
    ring
  rw [hS0] at hS1
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have h2q_ne : (2 ^ q : ℂ) ≠ 0 := pow_ne_zero q (by norm_num)
  have hdiff : (f.coeff (a₁, a₂) : ℂ) - (f.coeff (a₁, 0) : ℂ) = 0 := by
    rcases mul_eq_zero.mp hS1.symm with h | h
    · exact absurd h (mul_ne_zero hr_ne h2q_ne)
    · exact h
  have heq : (f.coeff (a₁, a₂) : ℂ) = (f.coeff (a₁, 0) : ℂ) := sub_eq_zero.mp hdiff
  exact Int.cast_injective heq

private lemma halfSlice_F_invariant {q r : ℕ} (hr : Odd r)
    {U' V' : Finset (ZMod r × ZMod (2 ^ (q + 1)))} (hUV : AddTiling U' V')
    (i j : ℕ) (hi : i < 2) (hj : j < 2) (a₁ : ZMod r) (a₂ : ZMod (2 ^ q)) :
    (indG ℤ (halfSlice i U') * indG ℤ (halfSlice j V')).coeff (a₁, a₂) =
      (indG ℤ (halfSlice i U') * indG ℤ (halfSlice j V')).coeff (a₁, 0) := by
  have : NeZero r := ⟨hr.pos.ne'⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · have ha₂ : a₂ = 0 := by
      have hlt : a₂.val < 2 ^ 0 := ZMod.val_lt a₂
      have hz : a₂.val = 0 := by simpa using hlt
      exact ZMod.val_injective (2 ^ 0) (by simp [hz])
    rw [ha₂]
  · apply fourier_invariant_second
    intro j0 k0 hk0
    set ξ₀ := Complex.exp (2 * Real.pi * Complex.I / r)
    set θ₀ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ q : ℕ))
    have hξ₀ : IsPrimitiveRoot ξ₀ r := Complex.isPrimitiveRoot_exp r (NeZero.ne r)
    have hθ₀ : IsPrimitiveRoot θ₀ (2 ^ q) :=
      Complex.isPrimitiveRoot_exp (2 ^ q) (pow_pos (by decide) q).ne'
    set ξ := ξ₀ ^ j0.val
    set θ := θ₀ ^ k0.val
    have hξ_pow : ξ ^ r = 1 := by
      dsimp [ξ]; rw [← pow_mul, mul_comm, pow_mul, hξ₀.pow_eq_one, one_pow]
    have hθ_pow : θ ^ (2 ^ q) = 1 := by
      dsimp [θ]; rw [← pow_mul, mul_comm, pow_mul, hθ₀.pow_eq_one, one_pow]
    have hθ_ne1 : θ ≠ 1 := by
      intro h1
      have hdvd := (hθ₀.pow_eq_one_iff_dvd k0.val).mp h1
      have hk_pos : 0 < k0.val := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        exact hk0 (ZMod.val_injective (2 ^ q) (by simpa using h0))
      exact Nat.not_dvd_of_pos_of_lt hk_pos (ZMod.val_lt k0) hdvd
    have hθ_ne0 : θ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_pos (by decide) q).ne'] at hθ_pow
      exact zero_ne_one hθ_pow
    have he1 := congrArg (evalChar ξ θ) (halfSlice_eq_even hUV)
    have he2 := congrArg (evalChar ξ θ) (halfSlice_eq_odd hUV)
    rw [evalChar_add, evalChar_mul ξ θ hξ_pow hθ_pow, evalChar_mul ξ θ hξ_pow hθ_pow,
      evalChar_mul ξ θ hξ_pow hθ_pow, evalChar_single, evalChar_univG_eq_zero ξ θ hθ_pow hθ_ne1] at he1
    rw [evalChar_add, evalChar_mul ξ θ hξ_pow hθ_pow, evalChar_mul ξ θ hξ_pow hθ_pow,
      evalChar_univG_eq_zero ξ θ hθ_pow hθ_ne1] at he2
    have hv1_zmod : (1 : ZMod (2 ^ q)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (Nat.one_lt_pow hq_pos.ne' (by decide))]
    simp only [ZMod.val_zero, pow_zero, Int.cast_one, one_mul, mul_one, hv1_zmod, pow_one] at he1
    set u₀ := evalChar ξ θ (indG ℤ (halfSlice 0 U'))
    set u₁ := evalChar ξ θ (indG ℤ (halfSlice 1 U'))
    set v₀ := evalChar ξ θ (indG ℤ (halfSlice 0 V'))
    set v₁ := evalChar ξ θ (indG ℤ (halfSlice 1 V'))
    have hmul_zero : ∀ a b : ℕ, a < 2 → b < 2 →
        evalChar ξ θ (indG ℤ (halfSlice a U')) * evalChar ξ θ (indG ℤ (halfSlice b V')) = 0 := by
      have hall0 : u₀ * v₀ = 0 ∧ u₀ * v₁ = 0 ∧ u₁ * v₀ = 0 ∧ u₁ * v₁ = 0 := by
        by_cases hu0 : u₀ = 0
        · have h1 : u₁ * v₁ = 0 := by
            have := he1; rw [hu0, zero_mul, zero_add] at this
            exact (mul_eq_zero.mp this).resolve_left hθ_ne0
          have h2 : u₁ * v₀ = 0 := by simpa [hu0] using he2
          simp [hu0, h1, h2]
        · by_cases hu1 : u₁ = 0
          · have h1 : u₀ * v₀ = 0 := by simpa [hu1] using he1
            have h2 : u₀ * v₁ = 0 := by simpa [hu1] using he2
            simp [hu1, h1, h2]
          · by_cases hv0 : v₀ = 0
            · have h1 : u₁ * v₁ = 0 := by
                have := he1; rw [hv0, mul_zero, zero_add] at this
                exact (mul_eq_zero.mp this).resolve_left hθ_ne0
              have h2 : u₀ * v₁ = 0 := by simpa [hv0] using he2
              simp [hv0, h1, h2]
            · by_cases hv1 : v₁ = 0
              · have h1 : u₀ * v₀ = 0 := by simpa [hv1] using he1
                have h2 : u₁ * v₀ = 0 := by simpa [hv1] using he2
                simp [hv1, h1, h2]
              · exfalso
                have hsq : (u₀ * v₀) * (u₀ * v₁) = (- (θ * (u₁ * v₁))) * (- (u₁ * v₀)) := by
                  rw [eq_neg_of_add_eq_zero_left he1, eq_neg_of_add_eq_zero_left he2]
                have hsq' : (u₀ ^ 2) * (v₀ * v₁) = (θ * u₁ ^ 2) * (v₀ * v₁) := by
                  calc (u₀ ^ 2) * (v₀ * v₁) = (u₀ * v₀) * (u₀ * v₁) := by ring
                    _ = (- (θ * (u₁ * v₁))) * (- (u₁ * v₀)) := hsq
                    _ = (θ * u₁ ^ 2) * (v₀ * v₁) := by ring
                have hsq_u : u₀ ^ 2 = θ * u₁ ^ 2 := mul_right_cancel₀ (mul_ne_zero hv0 hv1) hsq'
                have hd₁_dvd : orderOf ξ ∣ r := orderOf_dvd_of_pow_eq_one hξ_pow
                have hd₁_odd : Odd (orderOf ξ) := hr.of_dvd_nat hd₁_dvd
                have hd₂_dvd : orderOf θ ∣ 2 ^ q := orderOf_dvd_of_pow_eq_one hθ_pow
                obtain ⟨m, _, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₂_dvd
                have hm_pos : 1 ≤ m := by
                  by_contra hm0
                  have hm_zero : m = 0 := by omega
                  rw [hm_zero, pow_zero] at hm_eq
                  exact hθ_ne1 (orderOf_eq_one_iff.mp hm_eq)
                have hξ_prim : IsPrimitiveRoot ξ (orderOf ξ) := IsPrimitiveRoot.orderOf ξ
                have hθ_prim : IsPrimitiveRoot θ (2 ^ m) := hm_eq ▸ IsPrimitiveRoot.orderOf θ
                exact no_sqrt_of_primitive_two_pow_in_cyclotomic hd₁_odd hm_pos hξ_prim hθ_prim
                  (evalChar_mem_adjoin ξ θ _) (evalChar_mem_adjoin ξ θ _) hu1 hsq_u
      intro a b ha hb
      interval_cases a <;> interval_cases b
      · exact hall0.1
      · exact hall0.2.1
      · exact hall0.2.2.1
      · exact hall0.2.2.2
    rw [evalChar_mul ξ θ hξ_pow hθ_pow]
    exact hmul_zero i j hi hj

private lemma halfSlice_row_or_col {q r : ℕ} (hr : Odd r)
    {U' V' : Finset (ZMod r × ZMod (2 ^ (q + 1)))} (hUV : AddTiling U' V') :
    let f : ℕ → ℕ → ZMod r → ℤ := fun i j x =>
      (indG ℤ (halfSlice i U') * indG ℤ (halfSlice j V')).coeff (x, 0)
    (∀ x : ZMod r, f 0 0 x = f 0 1 x ∧ f 1 0 x = f 1 1 x ∧ f 0 0 x + f 1 0 x = 1) ∨
    (∀ x : ZMod r, f 0 0 x = f 1 0 x ∧ f 0 1 x = f 1 1 x ∧ f 0 0 x + f 0 1 x = 1) := by
  classical
  have : NeZero r := ⟨hr.pos.ne'⟩
  intro f
  have hF_const : ∀ i < 2, ∀ j < 2, ∀ g : ZMod r × ZMod (2 ^ q),
      (indG ℤ (halfSlice i U') * indG ℤ (halfSlice j V')).coeff g = f i j g.1 := by
    intro i hi j hj ⟨x₁, x₂⟩
    exact halfSlice_F_invariant hr hUV i j hi hj x₁ x₂
  have hbool : ∀ i < 2, ∀ j < 2, ∀ x : ZMod r, f i j x = 0 ∨ f i j x = 1 :=
    fun i hi j hj x => coeff_F_boolean hi hj hUV (x, 0)
  have hdiag1 : ∀ x : ZMod r, f 0 0 x + f 1 1 x = 1 := by
    intro x
    have h := congrArg (fun p : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q)) => p.coeff (x, 0))
      (halfSlice_eq_even hUV)
    rw [coeff_add_apply, coeff_univG] at h
    have hshift : (AddMonoidAlgebra.single ((0 : ZMod r), (1 : ZMod (2 ^ q))) (1 : ℤ) *
        (indG ℤ (halfSlice 1 U') * indG ℤ (halfSlice 1 V'))).coeff (x, 0) =
        f 1 1 x := by
      rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
      have h1 := hF_const 1 (by decide) 1 (by decide) ((x, 0) - (0, 1))
      simpa using h1
    rw [hshift] at h
    exact h
  have hdiag2 : ∀ x : ZMod r, f 0 1 x + f 1 0 x = 1 := by
    intro x
    have h := congrArg (fun p : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q)) => p.coeff (x, 0))
      (halfSlice_eq_odd hUV)
    rw [coeff_add_apply, coeff_univG] at h
    exact h
  have hconv : ∀ x : ZMod r,
      ∑ y : ZMod r, f 0 0 y * f 1 1 (x - y) = ∑ y : ZMod r, f 0 1 y * f 1 0 (x - y) := by
    intro x
    have hmul_eq : (indG ℤ (halfSlice 0 U') * indG ℤ (halfSlice 0 V')) *
        (indG ℤ (halfSlice 1 U') * indG ℤ (halfSlice 1 V')) =
        (indG ℤ (halfSlice 0 U') * indG ℤ (halfSlice 1 V')) *
        (indG ℤ (halfSlice 1 U') * indG ℤ (halfSlice 0 V')) := by
      ring
    have hcoeff := congrArg (fun p : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q)) => p.coeff (x, 0)) hmul_eq
    have hconv_coeff : ∀ i₁ j₁ i₂ j₂ : ℕ, i₁ < 2 → j₁ < 2 → i₂ < 2 → j₂ < 2 →
        ((indG ℤ (halfSlice i₁ U') * indG ℤ (halfSlice j₁ V')) *
          (indG ℤ (halfSlice i₂ U') * indG ℤ (halfSlice j₂ V'))).coeff (x, 0) =
        (2 ^ q : ℤ) * ∑ y : ZMod r, f i₁ j₁ y * f i₂ j₂ (x - y) := by
      intro i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂
      set A := indG ℤ (halfSlice i₁ U') * indG ℤ (halfSlice j₁ V')
      set B := indG ℤ (halfSlice i₂ U') * indG ℤ (halfSlice j₂ V')
      have hA : A = ∑ a : ZMod r × ZMod (2 ^ q), AddMonoidAlgebra.single a (A.coeff a) := by
        ext g; simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
      have hB : B = ∑ b : ZMod r × ZMod (2 ^ q), AddMonoidAlgebra.single b (B.coeff b) := by
        ext g; simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
      conv_lhs => rw [hA, hB, Finset.sum_mul]
      simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp_rw [eq_comm (a := (x, (0 : ZMod (2 ^ q))))]
      have hsplit : (∑ a : ZMod r × ZMod (2 ^ q), ∑ b : ZMod r × ZMod (2 ^ q),
          if a + b = (x, 0) then A.coeff a * B.coeff b else 0) =
          ∑ a₁ : ZMod r, ∑ a₂ : ZMod (2 ^ q), ∑ b₁ : ZMod r, ∑ b₂ : ZMod (2 ^ q),
            if (a₁, a₂) + (b₁, b₂) = (x, 0) then f i₁ j₁ a₁ * f i₂ j₂ b₁ else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [hF_const i₁ hi₁ j₁ hj₁ (a₁, a₂), hF_const i₂ hi₂ j₂ hj₂ (b₁, b₂)]
      rw [hsplit]
      have hinner : ∀ a₁ : ZMod r, ∀ a₂ : ZMod (2 ^ q),
          (∑ b₁ : ZMod r, ∑ b₂ : ZMod (2 ^ q),
            if (a₁, a₂) + (b₁, b₂) = (x, 0) then f i₁ j₁ a₁ * f i₂ j₂ b₁ else 0) =
          f i₁ j₁ a₁ * f i₂ j₂ (x - a₁) := by
        intro a₁ a₂
        have hiff : ∀ b₁ : ZMod r, ∀ b₂ : ZMod (2 ^ q),
            ((a₁, a₂) + (b₁, b₂) = (x, 0) ↔ b₁ = x - a₁ ∧ b₂ = -a₂) := by
          intro b₁ b₂
          constructor
          · intro h
            obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
            exact ⟨eq_sub_of_add_eq' h1, eq_neg_of_add_eq_zero_right h2⟩
          · rintro ⟨rfl, rfl⟩
            simp
        have hterm : ∀ b₁ : ZMod r, ∀ b₂ : ZMod (2 ^ q),
            (if (a₁, a₂) + (b₁, b₂) = (x, 0) then f i₁ j₁ a₁ * f i₂ j₂ b₁ else 0) =
            if b₁ = x - a₁ then (if b₂ = -a₂ then f i₁ j₁ a₁ * f i₂ j₂ b₁ else 0) else 0 := by
          intro b₁ b₂
          simp only [hiff b₁ b₂]
          by_cases h1 : b₁ = x - a₁ <;> by_cases h2 : b₂ = -a₂ <;> simp [h1, h2]
        simp only [hterm]
        simp
      simp_rw [hinner]
      have hconst : ∀ a₁ : ZMod r,
          (∑ _a₂ : ZMod (2 ^ q), f i₁ j₁ a₁ * f i₂ j₂ (x - a₁)) =
          (2 ^ q : ℤ) * (f i₁ j₁ a₁ * f i₂ j₂ (x - a₁)) := by
        intro a₁
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast; rfl
      simp_rw [hconst]
    rw [hconv_coeff 0 0 1 1 (by decide) (by decide) (by decide) (by decide),
      hconv_coeff 0 1 1 0 (by decide) (by decide) (by decide) (by decide)] at hcoeff
    exact mul_left_cancel₀ (pow_ne_zero q (by norm_num)) hcoeff
  -- Partition ZMod r into X₀, X₁, Y₀, Y₁
  let X₀ : Finset (ZMod r) := Finset.univ.filter (fun x => f 0 0 x = 1 ∧ f 0 1 x = 1)
  let X₁ : Finset (ZMod r) := Finset.univ.filter (fun x => f 1 0 x = 1 ∧ f 1 1 x = 1)
  let Y₀ : Finset (ZMod r) := Finset.univ.filter (fun x => f 0 0 x = 1 ∧ f 1 0 x = 1)
  let Y₁ : Finset (ZMod r) := Finset.univ.filter (fun x => f 0 1 x = 1 ∧ f 1 1 x = 1)
  have hf_decomp : ∀ i < 2, ∀ j < 2, ∀ x : ZMod r,
      (f i j x : ZMod 2) =
        (if i = 0 then (if x ∈ X₀ then 1 else 0) else (if x ∈ X₁ then 1 else 0)) +
        (if j = 0 then (if x ∈ Y₀ then 1 else 0) else (if x ∈ Y₁ then 1 else 0)) := by
    intro i hi j hj x
    have h00 := hbool 0 (by decide) 0 (by decide) x
    have h01 := hbool 0 (by decide) 1 (by decide) x
    have h10 := hbool 1 (by decide) 0 (by decide) x
    have h11 := hbool 1 (by decide) 1 (by decide) x
    have hd1 := hdiag1 x
    have hd2 := hdiag2 x
    simp only [X₀, X₁, Y₀, Y₁, Finset.mem_filter, Finset.mem_univ, true_and]
    interval_cases i <;> interval_cases j <;>
      rcases h00 with h00 | h00 <;> rcases h01 with h01 | h01 <;>
      rcases h10 with h10 | h10 <;> rcases h11 with h11 | h11 <;>
      simp_all
  let x₀ := indG (ZMod 2) X₀
  let x₁ := indG (ZMod 2) X₁
  let y₀ := indG (ZMod 2) Y₀
  let y₁ := indG (ZMod 2) Y₁
  have hind_eq : ∀ i < 2, ∀ j < 2,
      (∑ x : ZMod r, AddMonoidAlgebra.single x (f i j x : ZMod 2)) =
        (if i = 0 then x₀ else x₁) + (if j = 0 then y₀ else y₁) := by
    intro i hi j hj
    ext x
    simp only [coeff_add_apply, AddMonoidAlgebra.coeff_sum, FunLike.coe_sum,
      Finset.sum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hx := hf_decomp i hi j hj x
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · simpa [hi0, hj0, x₀, y₀, coeff_indG] using hx
    · simpa [hi0, hj0, x₀, y₁, coeff_indG] using hx
    · simpa [hi0, hj0, x₁, y₀, coeff_indG] using hx
    · simpa [hi0, hj0, x₁, y₁, coeff_indG] using hx
  have hconv_mod2 : (x₀ + y₀) * (x₁ + y₁) = (x₀ + y₁) * (x₁ + y₀) := by
    have h1 : ∀ i₁ j₁ i₂ j₂ : ℕ, i₁ < 2 → j₁ < 2 → i₂ < 2 → j₂ < 2 →
        ((∑ x : ZMod r, AddMonoidAlgebra.single x (f i₁ j₁ x : ZMod 2)) *
          (∑ x : ZMod r, AddMonoidAlgebra.single x (f i₂ j₂ x : ZMod 2))) =
        ∑ z : ZMod r, AddMonoidAlgebra.single z ((∑ y : ZMod r, f i₁ j₁ y * f i₂ j₂ (z - y) : ℤ) : ZMod 2) := by
      intro i₁ j₁ i₂ j₂ _ _ _ _
      ext z
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_sum,
        FunLike.coe_sum, Finset.sum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp_rw [eq_comm (a := z)]
      have hl : (∑ y : ZMod r, ∑ b : ZMod r,
          if y + b = z then (f i₁ j₁ y : ZMod 2) * (f i₂ j₂ b : ZMod 2) else 0) =
          ∑ y : ZMod r, (f i₁ j₁ y : ZMod 2) * (f i₂ j₂ (z - y) : ZMod 2) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : ∀ b : ZMod r, (y + b = z ↔ b = z - y) := fun b =>
          ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
        simp_rw [hiff]
        simp
      have hr' : (∑ y : ZMod r, (f i₁ j₁ y : ZMod 2) * (f i₂ j₂ (z - y) : ZMod 2)) =
          (((∑ y : ZMod r, f i₁ j₁ y * f i₂ j₂ (z - y) : ℤ)) : ZMod 2) := by
        push_cast; rfl
      rw [hl, hr']
      simp
    have heq2 : (∑ x : ZMod r, AddMonoidAlgebra.single x (f 0 0 x : ZMod 2)) *
        (∑ x : ZMod r, AddMonoidAlgebra.single x (f 1 1 x : ZMod 2)) =
        (∑ x : ZMod r, AddMonoidAlgebra.single x (f 0 1 x : ZMod 2)) *
        (∑ x : ZMod r, AddMonoidAlgebra.single x (f 1 0 x : ZMod 2)) := by
      rw [h1 0 0 1 1 (by decide) (by decide) (by decide) (by decide),
        h1 0 1 1 0 (by decide) (by decide) (by decide) (by decide)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hconv z]
    rw [hind_eq 0 (by decide) 0 (by decide), hind_eq 1 (by decide) 1 (by decide),
      hind_eq 0 (by decide) 1 (by decide), hind_eq 1 (by decide) 0 (by decide)] at heq2
    simpa using heq2
  have hXY_zero : (x₀ + x₁) * (y₀ + y₁) = 0 := by
    have hsub : (x₀ + y₀) * (x₁ + y₁) - (x₀ + y₁) * (x₁ + y₀) = 0 := sub_eq_zero.mpr hconv_mod2
    have hchar : ∀ a : AddMonoidAlgebra (ZMod 2) (ZMod r), a + a = 0 := by
      intro a; ext g; simp [CharTwo.add_self_eq_zero]
    have hid : (x₀ + x₁) * (y₀ + y₁) =
        ((x₀ + y₀) * (x₁ + y₁) - (x₀ + y₁) * (x₁ + y₀)) +
        (x₀ * y₀ + x₀ * y₀) + (x₁ * y₁ + x₁ * y₁) := by
      ring
    rw [hid, hsub, hchar (x₀ * y₀), hchar (x₁ * y₁), zero_add, add_zero]
  have hpart : x₀ + x₁ + (y₀ + y₁) = univG (ZMod 2) (ZMod r) := by
    ext x
    simp only [coeff_add_apply, coeff_univG, x₀, x₁, y₀, y₁, coeff_indG]
    have h00 := hbool 0 (by decide) 0 (by decide) x
    have h01 := hbool 0 (by decide) 1 (by decide) x
    have h10 := hbool 1 (by decide) 0 (by decide) x
    have h11 := hbool 1 (by decide) 1 (by decide) x
    have hd1 := hdiag1 x
    have hd2 := hdiag2 x
    simp only [X₀, X₁, Y₀, Y₁, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h00 with h00 | h00 <;> rcases h01 with h01 | h01 <;>
      rcases h10 with h10 | h10 <;> rcases h11 with h11 | h11 <;>
      simp only [h00, h01, h10, h11] at hd1 hd2 ⊢ <;>
      first | omega | decide
  let X_set : Finset (ZMod r) := X₀ ∪ X₁
  have hX_disj : Disjoint X₀ X₁ := by
    rw [Finset.disjoint_filter]
    intro x _ h0 h1
    have := hdiag1 x
    omega
  have hX_ind : x₀ + x₁ = indG (ZMod 2) X_set := by
    ext x
    simp only [coeff_add_apply, x₀, x₁, coeff_indG, X_set, Finset.mem_union]
    by_cases h0 : x ∈ X₀ <;> by_cases h1 : x ∈ X₁
    · exact absurd h1 (Finset.disjoint_left.mp hX_disj h0)
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
  have hsq : (indG (ZMod 2) X_set) ^ 2 = indG (ZMod 2) X_set * univG (ZMod 2) (ZMod r) := by
    have hy : y₀ + y₁ = univG (ZMod 2) (ZMod r) - (x₀ + x₁) := eq_sub_of_add_eq' hpart
    rw [hy, mul_sub, sub_eq_zero] at hXY_zero
    rw [← hX_ind, pow_two, hXY_zero]
  have hchar2 : CharP (AddMonoidAlgebra (ZMod 2) (ZMod r)) 2 := by
    refine ⟨fun k => ?_⟩
    rw [← CharP.cast_eq_zero_iff (ZMod 2) 2 k]
    constructor
    · intro hk
      have h0 := congrArg (fun f : AddMonoidAlgebra (ZMod 2) (ZMod r) => f.coeff 0) hk
      simpa [AddMonoidAlgebra.coeff_natCast] using h0
    · intro hk
      ext m
      simp [AddMonoidAlgebra.coeff_natCast, hk]
  have hX_sq : (indG (ZMod 2) X_set) ^ 2 =
      indG (ZMod 2) (X_set.image (fun x => (2 : ZMod r) * x)) := by
    have hfrob : (indG (ZMod 2) X_set) ^ 2 =
        ∑ x ∈ X_set, AddMonoidAlgebra.single ((2 : ℕ) • x) (1 : ZMod 2) := by
      rw [indG, sum_pow_char]
      simp [AddMonoidAlgebra.single_pow]
    rw [hfrob]
    have hinj : Function.Injective (fun x : ZMod r => (2 : ZMod r) * x) := by
      have hu : IsUnit (2 : ZMod r) := (ZMod.isUnit_iff_coprime 2 r).mpr (Nat.coprime_two_left.mpr hr)
      intro a b hab
      exact hu.mul_left_cancel hab
    ext g
    simp only [nsmul_eq_mul, Nat.cast_ofNat, coeff_indG, AddMonoidAlgebra.coeff_sum,
      FunLike.coe_sum, Finset.sum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp_rw [eq_comm (a := g)]
    by_cases hg : g ∈ X_set.image (fun x : ZMod r => (2 : ZMod r) * x)
    · rw [ite_eq_left hg]
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
      have hsum : (∑ a ∈ X_set, if (2 : ZMod r) * a = (2 : ZMod r) * x then (1 : ZMod 2) else 0) =
          ∑ a ∈ X_set, if a = x then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [hinj.eq_iff]
      rw [hsum, Finset.sum_ite_eq', ite_eq_left hx]
    · rw [ite_eq_right hg]
      apply Finset.sum_eq_zero
      intro a ha
      have hne : (2 : ZMod r) * a ≠ g := by
        intro heq; subst heq; exact hg (Finset.mem_image_of_mem _ ha)
      simp [hne]
  have hX_univ : ∀ g : ZMod r, (indG (ZMod 2) X_set * univG (ZMod 2) (ZMod r)).coeff g =
      (X_set.card : ZMod 2) := by
    intro g
    rw [univG, coeff_indG_mul]
    have h1 : ∀ a ∈ X_set, (∑ b : ZMod r, if a + b = g then (1 : ZMod 2) else 0) = 1 := by
      intro a _
      have hiff : ∀ b : ZMod r, (a + b = g ↔ b = g - a) := fun b =>
        ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
      simp_rw [hiff]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hX_sq] at hsq
  have hinj2 : Function.Injective (fun x : ZMod r => (2 : ZMod r) * x) := by
    have hu : IsUnit (2 : ZMod r) := (ZMod.isUnit_iff_coprime 2 r).mpr (Nat.coprime_two_left.mpr hr)
    intro a b hab
    exact hu.mul_left_cancel hab
  have hsurj2 : Function.Surjective (fun x : ZMod r => (2 : ZMod r) * x) :=
    Finite.surjective_of_injective hinj2
  have hc2 : (X_set.card : ZMod 2) = 0 ∨ (X_set.card : ZMod 2) = 1 := by
    have hlt := ZMod.val_lt (X_set.card : ZMod 2)
    have hcast : ((X_set.card : ZMod 2).val : ZMod 2) = (X_set.card : ZMod 2) :=
      ZMod.natCast_zmod_val _
    interval_cases h : (X_set.card : ZMod 2).val <;> [left; right] <;>
      simpa [h] using hcast.symm
  rcases hc2 with h0 | h1
  · -- Column case: X_set = ∅
    right
    have hX_empty : X_set = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hc := congrArg (fun f : AddMonoidAlgebra (ZMod 2) (ZMod r) => f.coeff ((2 : ZMod r) * x)) hsq
      rw [coeff_indG, hX_univ, h0, ite_eq_left (Finset.mem_image_of_mem _ hx)] at hc
      exact one_ne_zero hc
    have hX₀ : X₀ = ∅ := Finset.subset_empty.mp (hX_empty ▸ Finset.subset_union_left)
    have hX₁ : X₁ = ∅ := Finset.subset_empty.mp (hX_empty ▸ Finset.subset_union_right)
    intro x
    have hnx0 : x ∉ X₀ := by rw [hX₀]; simp
    have hnx1 : x ∉ X₁ := by rw [hX₁]; simp
    have hy01 : x ∈ Y₀ ∨ x ∈ Y₁ := by
      have h00 := hbool 0 (by decide) 0 (by decide) x
      have h01 := hbool 0 (by decide) 1 (by decide) x
      have h10 := hbool 1 (by decide) 0 (by decide) x
      have h11 := hbool 1 (by decide) 1 (by decide) x
      have hd1 := hdiag1 x
      have hd2 := hdiag2 x
      simp only [X₀, X₁, Y₀, Y₁, Finset.mem_filter, Finset.mem_univ, true_and] at hnx0 hnx1 ⊢
      omega
    have hd2 := hdiag2 x
    have hd1 := hdiag1 x
    rcases hy01 with hy0 | hy1
    · have hf := (Finset.mem_filter.mp hy0).2
      omega
    · have hf := (Finset.mem_filter.mp hy1).2
      omega
  · -- Row case: X_set = univ
    left
    have hX_univ_set : X_set = Finset.univ := by
      have himg_univ : X_set.image (fun z : ZMod r => (2 : ZMod r) * z) = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro y
        have hc := congrArg (fun f : AddMonoidAlgebra (ZMod 2) (ZMod r) => f.coeff y) hsq
        rw [coeff_indG, hX_univ, h1] at hc
        by_contra hnot
        rw [ite_eq_right hnot] at hc
        exact zero_ne_one hc
      have hcard : X_set.card = Fintype.card (ZMod r) := by
        rw [← Finset.card_image_of_injective X_set hinj2, himg_univ, Finset.card_univ]
      exact Finset.eq_univ_of_card X_set hcard
    have hY_disj_X : ∀ x, (x ∈ X₀ ∨ x ∈ X₁) ∧ ¬ (x ∈ Y₀) ∧ ¬ (x ∈ Y₁) := by
      intro x
      have hx_mem : x ∈ X_set := by rw [hX_univ_set]; exact Finset.mem_univ x
      have hx : x ∈ X₀ ∨ x ∈ X₁ := Finset.mem_union.mp hx_mem
      refine ⟨hx, ?_, ?_⟩ <;> intro hy
      · rcases hx with h0 | h1
        · have := (Finset.mem_filter.mp h0).2
          have := (Finset.mem_filter.mp hy).2
          have := hdiag2 x; omega
        · have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp hy).2
          have := hdiag1 x; omega
      · rcases hx with h0 | h1
        · have := (Finset.mem_filter.mp h0).2
          have := (Finset.mem_filter.mp hy).2
          have := hdiag1 x; omega
        · have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp hy).2
          have := hdiag2 x; omega
    intro x
    obtain ⟨hx, hny0, hny1⟩ := hY_disj_X x
    have hd1 := hdiag1 x
    have hd2 := hdiag2 x
    rcases hx with hx0 | hx1
    · have hf := (Finset.mem_filter.mp hx0).2
      omega
    · have hf := (Finset.mem_filter.mp hx1).2
      omega

private lemma lemma_3_parity_row_case {q r : ℕ} (hr : Odd r)
    {U V : Finset (ZMod (2 ^ (q + 1) * r))} (hUV : ZModTiling (2 ^ (q + 1) * r) U V)
    (hrow : ∀ x : ZMod r,
      (indG ℤ (halfSlice 0 (U.image (crtProdEquiv (q + 1) r hr))) *
        indG ℤ (halfSlice 0 (V.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) =
      (indG ℤ (halfSlice 0 (U.image (crtProdEquiv (q + 1) r hr))) *
        indG ℤ (halfSlice 1 (V.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) ∧
      (indG ℤ (halfSlice 1 (U.image (crtProdEquiv (q + 1) r hr))) *
        indG ℤ (halfSlice 0 (V.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) =
      (indG ℤ (halfSlice 1 (U.image (crtProdEquiv (q + 1) r hr))) *
        indG ℤ (halfSlice 1 (V.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) ∧
      (indG ℤ (halfSlice 0 (U.image (crtProdEquiv (q + 1) r hr))) *
        indG ℤ (halfSlice 0 (V.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) +
      (indG ℤ (halfSlice 1 (U.image (crtProdEquiv (q + 1) r hr))) *
        indG ℤ (halfSlice 0 (V.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) = 1) :
    let U' := U.image (crtProdEquiv (q + 1) r hr)
    let V' := V.image (crtProdEquiv (q + 1) r hr)
    let U₀ := halfSlice 0 U'
    let U₁ := halfSlice 1 U'
    let V₀ := halfSlice 0 V'
    let V₁ := halfSlice 1 V'
    IsParityBalanced V ∧ ¬ IsParityBalanced U ∧
      ∀ h₀ h₁ : ZMod (2 ^ q),
        Disjoint (U₀.image (fun x => (x.1, x.2 + h₀)))
          (U₁.image (fun x => (x.1, x.2 + h₁))) ∧
        AddTiling (U₀.image (fun x => (x.1, x.2 + h₀)) ∪
          U₁.image (fun x => (x.1, x.2 + h₁))) V₀ ∧
        AddTiling (U₀.image (fun x => (x.1, x.2 + h₀)) ∪
          U₁.image (fun x => (x.1, x.2 + h₁))) V₁ := by
  have : NeZero r := ⟨hr.pos.ne'⟩
  have : NeZero (2 ^ (q + 1) * r) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) hr.pos.ne'⟩
  have heven_n : Even (2 ^ (q + 1) * r) :=
    Even.mul_right (even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero q))) r
  set U' := U.image (crtProdEquiv (q + 1) r hr)
  set V' := V.image (crtProdEquiv (q + 1) r hr)
  set U₀ := halfSlice 0 U'
  set U₁ := halfSlice 1 U'
  set V₀ := halfSlice 0 V'
  set V₁ := halfSlice 1 V'
  have hUV' : AddTiling U' V' :=
    (zmodTiling_iff_addTiling.mp hUV).map_addEquiv (crtProdEquiv (q + 1) r hr).toAddEquiv
  have hshift_eq : ∀ h₀ h₁ : ZMod (2 ^ q), ∀ j : ℕ, j < 2 →
      (indG ℤ (U₀.image (fun x => (x.1, x.2 + h₀))) +
        indG ℤ (U₁.image (fun x => (x.1, x.2 + h₁)))) * indG ℤ (halfSlice j V') =
      univG ℤ (ZMod r × ZMod (2 ^ q)) := by
    intro h₀ h₁ j hj
    have himg : ∀ (A : Finset (ZMod r × ZMod (2 ^ q))) (h : ZMod (2 ^ q)),
        indG ℤ (A.image (fun x => (x.1, x.2 + h))) =
        AddMonoidAlgebra.single ((0 : ZMod r), h) (1 : ℤ) * indG ℤ A := by
      intro A h
      ext g
      rw [coeff_indG, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_indG]
      have hiff : g ∈ A.image (fun x => (x.1, x.2 + h)) ↔ (g.1, g.2 - h) ∈ A := by
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro hg; exact ⟨(g.1, g.2 - h), hg, Prod.ext rfl (sub_add_cancel g.2 h)⟩
      have hsub : -(0, h) + g = (g.1, g.2 - h) := by
        rw [add_comm, ← sub_eq_add_neg]; ext <;> simp
      rw [hsub]
      simp [hiff]
    rw [himg U₀ h₀, himg U₁ h₁, add_mul, mul_assoc, mul_assoc]
    ext g
    rw [coeff_add_apply, coeff_univG,
      AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_single_mul_apply,
      one_mul, one_mul]
    have hg0 : -(0, h₀) + g = (g.1, g.2 - h₀) := by
      rw [add_comm, ← sub_eq_add_neg]; ext <;> simp
    have hg1 : -(0, h₁) + g = (g.1, g.2 - h₁) := by
      rw [add_comm, ← sub_eq_add_neg]; ext <;> simp
    rw [hg0, hg1,
      halfSlice_F_invariant hr hUV' 0 j (by decide) hj g.1 (g.2 - h₀),
      halfSlice_F_invariant hr hUV' 1 j (by decide) hj g.1 (g.2 - h₁)]
    rcases hrow g.1 with ⟨hr0, hr1, hrsum⟩
    interval_cases j
    · exact hrsum
    · rw [← hr0, ← hr1]; exact hrsum
  have hmain : ∀ h₀ h₁ : ZMod (2 ^ q),
      Disjoint (U₀.image (fun x => (x.1, x.2 + h₀)))
        (U₁.image (fun x => (x.1, x.2 + h₁))) ∧
      AddTiling (U₀.image (fun x => (x.1, x.2 + h₀)) ∪
        U₁.image (fun x => (x.1, x.2 + h₁))) V₀ ∧
      AddTiling (U₀.image (fun x => (x.1, x.2 + h₀)) ∪
        U₁.image (fun x => (x.1, x.2 + h₁))) V₁ := by
    intro h₀ h₁
    have hne_V : ∀ j < 2, (halfSlice j V').Nonempty := by
      intro j hj
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have heq := hshift_eq h₀ h₁ j hj
      have h0 : indG ℤ (halfSlice j V') = 0 := by simp [indG, hempty]
      rw [h0, mul_zero] at heq
      have h00 := congrArg (fun f : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q)) => f.coeff (0, 0)) heq
      rw [AddMonoidAlgebra.coeff_zero, coeff_univG] at h00
      exact zero_ne_one h00
    have hdisj : Disjoint (U₀.image (fun x => (x.1, x.2 + h₀)))
        (U₁.image (fun x => (x.1, x.2 + h₁))) := by
      rw [Finset.disjoint_left]
      intro a ha0 ha1
      obtain ⟨v, hv⟩ := hne_V 0 (by decide)
      have heq := hshift_eq h₀ h₁ 0 (by decide)
      have hc := congrArg (fun f : AddMonoidAlgebra ℤ (ZMod r × ZMod (2 ^ q)) => f.coeff (a + v)) heq
      rw [coeff_univG] at hc
      set A := U₀.image (fun x => (x.1, x.2 + h₀))
      set B := U₁.image (fun x => (x.1, x.2 + h₁))
      have hprod : ((indG ℤ A + indG ℤ B) * indG ℤ V₀).coeff (a + v) =
          (indG ℤ A * indG ℤ V₀).coeff (a + v) + (indG ℤ B * indG ℤ V₀).coeff (a + v) := by
        rw [add_mul, coeff_add_apply]
      have h1 : 1 ≤ (indG ℤ A * indG ℤ V₀).coeff (a + v) := by
        rw [coeff_indG_mul]
        have hle1 : (1 : ℤ) ≤ ∑ b ∈ V₀, if a + b = a + v then (1 : ℤ) else 0 := by
          calc (1 : ℤ) = if a + v = a + v then 1 else 0 := by simp
            _ ≤ ∑ b ∈ V₀, if a + b = a + v then (1 : ℤ) else 0 :=
              Finset.single_le_sum (f := fun b => if a + b = a + v then (1 : ℤ) else 0)
                (fun _ _ => by split_ifs <;> decide) hv
        exact hle1.trans (Finset.single_le_sum (f := fun x => ∑ b ∈ V₀, if x + b = a + v then (1 : ℤ) else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> decide) ha0)
      have h2 : 1 ≤ (indG ℤ B * indG ℤ V₀).coeff (a + v) := by
        rw [coeff_indG_mul]
        have hle1 : (1 : ℤ) ≤ ∑ b ∈ V₀, if a + b = a + v then (1 : ℤ) else 0 := by
          calc (1 : ℤ) = if a + v = a + v then 1 else 0 := by simp
            _ ≤ ∑ b ∈ V₀, if a + b = a + v then (1 : ℤ) else 0 :=
              Finset.single_le_sum (f := fun b => if a + b = a + v then (1 : ℤ) else 0)
                (fun _ _ => by split_ifs <;> decide) hv
        exact hle1.trans (Finset.single_le_sum (f := fun x => ∑ b ∈ V₀, if x + b = a + v then (1 : ℤ) else 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> decide) ha1)
      rw [hprod] at hc
      omega
    have hind_union : indG ℤ (U₀.image (fun x => (x.1, x.2 + h₀)) ∪
          U₁.image (fun x => (x.1, x.2 + h₁))) =
        indG ℤ (U₀.image (fun x => (x.1, x.2 + h₀))) +
          indG ℤ (U₁.image (fun x => (x.1, x.2 + h₁))) := by
      ext g
      simp only [coeff_add_apply, coeff_indG, Finset.mem_union]
      by_cases h0 : g ∈ U₀.image (fun x => (x.1, x.2 + h₀)) <;>
        by_cases h1 : g ∈ U₁.image (fun x => (x.1, x.2 + h₁))
      · exact absurd h1 (Finset.disjoint_left.mp hdisj h0)
      · simp [h0, h1]
      · simp [h0, h1]
      · simp [h0, h1]
    refine ⟨hdisj, ?_, ?_⟩
    · apply addTiling_of_indG_mul
      rw [hind_union]
      exact hshift_eq h₀ h₁ 0 (by decide)
    · apply addTiling_of_indG_mul
      rw [hind_union]
      exact hshift_eq h₀ h₁ 1 (by decide)
  have hbalV : IsParityBalanced V := by
    obtain ⟨hdisj0, ht0, ht1⟩ := hmain 0 0
    have hcard_mul : ∀ {A B : Finset (ZMod r × ZMod (2 ^ q))}, AddTiling A B →
        A.card * B.card = r * 2 ^ q := by
      intro A B ht
      have h1 : (A ×ˢ B).card = ((A ×ˢ B).image (fun p => p.1 + p.2)).card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        obtain ⟨ha, hb⟩ := ht.inj hp₁.1 hp₂.1 hp₁.2 hp₂.2 heq
        exact Prod.ext ha hb
      have himg : (A ×ˢ B).image (fun p : (ZMod r × ZMod (2 ^ q)) × (ZMod r × ZMod (2 ^ q)) => p.1 + p.2) =
          Finset.univ := by
        ext g
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, iff_true]
        obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := ht g
        exact ⟨(a, b), ⟨ha, hb⟩, hab⟩
      rw [Finset.card_product] at h1
      rw [h1, himg, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
    have hc0 := hcard_mul ht0
    have hc1 := hcard_mul ht1
    have hUpos : 0 < (U₀.image (fun x => (x.1, x.2 + (0 : ZMod (2 ^ q)))) ∪
        U₁.image (fun x => (x.1, x.2 + (0 : ZMod (2 ^ q))))).card := by
      by_contra h0
      have heq0 : (U₀.image (fun x => (x.1, x.2 + (0 : ZMod (2 ^ q)))) ∪
          U₁.image (fun x => (x.1, x.2 + (0 : ZMod (2 ^ q))))).card = 0 := by omega
      rw [heq0, zero_mul] at hc0
      have hr0 : r * 2 ^ q ≠ 0 := mul_ne_zero (NeZero.ne r) (pow_ne_zero q (by decide))
      exact hr0 hc0.symm
    have hV_eq : V₀.card = V₁.card := Nat.eq_of_mul_eq_mul_left hUpos (hc0.trans hc1.symm)
    rw [IsParityBalanced, card_evenPart_eq_halfSlice hr V, card_oddPart_eq_halfSlice hr V]
    exact hV_eq
  have hnbalU : ¬ IsParityBalanced U := by
    rcases zmodTiling_xor_parityBalanced heven_n hUV with ⟨_, hnbalV⟩ | ⟨hnbalU, _⟩
    · exact absurd hbalV hnbalV
    · exact hnbalU
  exact ⟨hbalV, hnbalU, hmain⟩

/-- **Lemma 3 (`l:parity`)**: For `n = 2^(q+1) * r` (`r` odd) and `ZModTiling n U V`,
    splitting along CRT coordinates `ZMod r × ZMod (2^(q+1))` and halving the second coordinate
    yields `U₀, U₁, V₀, V₁ ⊆ ZMod r × ZMod (2^q)`. After possibly interchanging `U, V`,
    `V` is the unique parity-balanced factor and each `V_j` tiles `ZMod r × ZMod (2^q)`
    with `(U₀ + (0, h₀)) ⊔ (U₁ + (0, h₁))` for all `h₀, h₁`. -/
theorem lemma_3_parity {q r : ℕ} (hr : Odd r)
    {U V : Finset (ZMod (2 ^ (q + 1) * r))} (hUV : ZModTiling (2 ^ (q + 1) * r) U V) :
    let U' := U.image (crtProdEquiv (q + 1) r hr)
    let V' := V.image (crtProdEquiv (q + 1) r hr)
    let U₀ := halfSlice 0 U'
    let U₁ := halfSlice 1 U'
    let V₀ := halfSlice 0 V'
    let V₁ := halfSlice 1 V'
    (IsParityBalanced V ∧ ¬ IsParityBalanced U ∧
      ∀ h₀ h₁ : ZMod (2 ^ q),
        Disjoint (U₀.image (fun x => (x.1, x.2 + h₀)))
          (U₁.image (fun x => (x.1, x.2 + h₁))) ∧
        AddTiling (U₀.image (fun x => (x.1, x.2 + h₀)) ∪
          U₁.image (fun x => (x.1, x.2 + h₁))) V₀ ∧
        AddTiling (U₀.image (fun x => (x.1, x.2 + h₀)) ∪
          U₁.image (fun x => (x.1, x.2 + h₁))) V₁) ∨
    (IsParityBalanced U ∧ ¬ IsParityBalanced V ∧
      ∀ h₀ h₁ : ZMod (2 ^ q),
        Disjoint (V₀.image (fun x => (x.1, x.2 + h₀)))
          (V₁.image (fun x => (x.1, x.2 + h₁))) ∧
        AddTiling (V₀.image (fun x => (x.1, x.2 + h₀)) ∪
          V₁.image (fun x => (x.1, x.2 + h₁))) U₀ ∧
        AddTiling (V₀.image (fun x => (x.1, x.2 + h₀)) ∪
          V₁.image (fun x => (x.1, x.2 + h₁))) U₁) := by
  have : NeZero r := ⟨hr.pos.ne'⟩
  have hUV' : AddTiling (U.image (crtProdEquiv (q + 1) r hr))
      (V.image (crtProdEquiv (q + 1) r hr)) :=
    (zmodTiling_iff_addTiling.mp hUV).map_addEquiv (crtProdEquiv (q + 1) r hr).toAddEquiv
  rcases halfSlice_row_or_col hr hUV' with hrow | hcol
  · exact Or.inl (lemma_3_parity_row_case hr hUV hrow)
  · have hrow_comm : ∀ x : ZMod r,
        (indG ℤ (halfSlice 0 (V.image (crtProdEquiv (q + 1) r hr))) *
          indG ℤ (halfSlice 0 (U.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) =
        (indG ℤ (halfSlice 0 (V.image (crtProdEquiv (q + 1) r hr))) *
          indG ℤ (halfSlice 1 (U.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) ∧
        (indG ℤ (halfSlice 1 (V.image (crtProdEquiv (q + 1) r hr))) *
          indG ℤ (halfSlice 0 (U.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) =
        (indG ℤ (halfSlice 1 (V.image (crtProdEquiv (q + 1) r hr))) *
          indG ℤ (halfSlice 1 (U.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) ∧
        (indG ℤ (halfSlice 0 (V.image (crtProdEquiv (q + 1) r hr))) *
          indG ℤ (halfSlice 0 (U.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) +
        (indG ℤ (halfSlice 1 (V.image (crtProdEquiv (q + 1) r hr))) *
          indG ℤ (halfSlice 0 (U.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) = 1 := by
      intro x
      rcases hcol x with ⟨hc1, hc2, hc3⟩
      have hcomm : ∀ i j,
          (indG ℤ (halfSlice i (V.image (crtProdEquiv (q + 1) r hr))) *
            indG ℤ (halfSlice j (U.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) =
          (indG ℤ (halfSlice j (U.image (crtProdEquiv (q + 1) r hr))) *
            indG ℤ (halfSlice i (V.image (crtProdEquiv (q + 1) r hr)))).coeff (x, 0) :=
        fun i j => by rw [mul_comm]
      rw [hcomm 0 0, hcomm 0 1, hcomm 1 0, hcomm 1 1]
      exact ⟨hc1, hc2, hc3⟩
    exact Or.inr (lemma_3_parity_row_case hr hUV.comm hrow_comm)

end Lemma3Parity

section ParityWitness

private lemma parity_witness_core {q r : ℕ} (hr : Odd r)
    {U V : Finset (ZMod (2 ^ (q + 1) * r))} (hUV : ZModTiling (2 ^ (q + 1) * r) U V)
    {δ ε : ℕ} (hδ_odd : Odd δ) (hε_even : Even ε) (_hε_pos : 0 < ε)
    (hodd_eq : oddPartNat δ = oddPartNat ε)
    (hδ_diff : ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ - u₂ = (δ : ZMod (2 ^ (q + 1) * r)))
    (hε_diff : ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ - v₂ = (ε : ZMod (2 ^ (q + 1) * r))) :
    IsParityBalanced U := by
  have : NeZero r := ⟨hr.pos.ne'⟩
  have : NeZero (2 ^ (q + 1) * r) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) hr.pos.ne'⟩
  have : NeZero (2 ^ q * r) := ⟨mul_ne_zero (pow_ne_zero _ (by decide)) hr.pos.ne'⟩
  by_contra hnbalU
  rcases lemma_3_parity hr hUV with hbranch1 | hbranch2
  · obtain ⟨_, _, hshift⟩ := hbranch1
    obtain ⟨u₁, hu₁, u₂, hu₂, hdu⟩ := hδ_diff
    obtain ⟨v₁, hv₁, v₂, hv₂, hdv⟩ := hε_diff
    set e := crtProdEquiv (q + 1) r hr
    set U' := U.image e
    set V' := V.image e
    set U₀ := halfSlice 0 U'
    set U₁ := halfSlice 1 U'
    set V₀ := halfSlice 0 V'
    set V₁ := halfSlice 1 V'
    have hu₁' : e u₁ ∈ U' := Finset.mem_image_of_mem _ hu₁
    have hu₂' : e u₂ ∈ U' := Finset.mem_image_of_mem _ hu₂
    have hv₁' : e v₁ ∈ V' := Finset.mem_image_of_mem _ hv₁
    have hv₂' : e v₂ ∈ V' := Finset.mem_image_of_mem _ hv₂
    have hdu_crt : e u₁ - e u₂ = ((δ : ZMod r), (δ : ZMod (2 ^ (q + 1)))) := by
      rw [← map_sub, hdu, crtProdEquiv_natCast]
    have hdv_crt : e v₁ - e v₂ = ((ε : ZMod r), (ε : ZMod (2 ^ (q + 1)))) := by
      rw [← map_sub, hdv, crtProdEquiv_natCast]
    have hu_par : (e u₁).2.val % 2 ≠ (e u₂).2.val % 2 := by
      have h2sub : (e u₁).2 - (e u₂).2 = (δ : ZMod (2 ^ (q + 1))) := congrArg Prod.snd hdu_crt
      have h2 : (e u₁).2 = (e u₂).2 + (δ : ZMod (2 ^ (q + 1))) := by rw [← h2sub]; ring
      have hval := congrArg ZMod.val h2
      rw [ZMod.val_add, ZMod.val_natCast] at hval
      have h2dvd : 2 ∣ 2 ^ (q + 1) := dvd_pow_self 2 (Nat.succ_ne_zero q)
      have hm := congrArg (· % 2) hval
      rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mod, Nat.mod_mod_of_dvd _ h2dvd] at hm
      have hδ1 : δ % 2 = 1 := Nat.odd_iff.mp hδ_odd
      rw [hδ1] at hm
      omega
    have hv_par : (e v₁).2.val % 2 = (e v₂).2.val % 2 := by
      have h2sub : (e v₁).2 - (e v₂).2 = (ε : ZMod (2 ^ (q + 1))) := congrArg Prod.snd hdv_crt
      have h2 : (e v₁).2 = (e v₂).2 + (ε : ZMod (2 ^ (q + 1))) := by rw [← h2sub]; ring
      have hval := congrArg ZMod.val h2
      rw [ZMod.val_add, ZMod.val_natCast] at hval
      have h2dvd : 2 ∣ 2 ^ (q + 1) := dvd_pow_self 2 (Nat.succ_ne_zero q)
      have hm := congrArg (· % 2) hval
      rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mod, Nat.mod_mod_of_dvd _ h2dvd] at hm
      have hε0 : ε % 2 = 0 := Nat.even_iff.mp hε_even
      rw [hε0] at hm
      omega
    let a₁ : ZMod r × ZMod (2 ^ q) := ((e u₁).1, (((e u₁).2.val / 2 : ℕ) : ZMod (2 ^ q)))
    let a₂ : ZMod r × ZMod (2 ^ q) := ((e u₂).1, (((e u₂).2.val / 2 : ℕ) : ZMod (2 ^ q)))
    let b₁ : ZMod r × ZMod (2 ^ q) := ((e v₁).1, (((e v₁).2.val / 2 : ℕ) : ZMod (2 ^ q)))
    let b₂ : ZMod r × ZMod (2 ^ q) := ((e v₂).1, (((e v₂).2.val / 2 : ℕ) : ZMod (2 ^ q)))
    have ha_diff1 : a₁.1 - a₂.1 = (δ : ZMod r) := congrArg Prod.fst hdu_crt
    have hb_diff1 : b₁.1 - b₂.1 = (ε : ZMod r) := congrArg Prod.fst hdv_crt
    by_cases hε_zero : (ε : ZMod (2 ^ (q + 1) * r)) = 0
    · have hdvd_n : 2 ^ (q + 1) * r ∣ ε := (ZMod.natCast_eq_zero_iff ε _).mp hε_zero
      have hr_dvd_ε : r ∣ ε := dvd_trans (dvd_mul_left r (2 ^ (q + 1))) hdvd_n
      have hr_dvd_odd : r ∣ oddPartNat ε := by
        have hcop : Nat.Coprime r (2 ^ (ε.factorization 2)) :=
          (Nat.coprime_two_right.mpr hr).pow_right _
        have hmul : r ∣ 2 ^ (ε.factorization 2) * oddPartNat ε := by
          rw [two_pow_mul_oddPartNat]; exact hr_dvd_ε
        exact hcop.dvd_of_dvd_mul_left hmul
      have hr_dvd_δ : r ∣ δ := by
        rwa [← oddPartNat_of_odd hδ_odd, hodd_eq]
      have hδ_r0 : (δ : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff δ r).mpr hr_dvd_δ
      have ha_fst : a₁.1 = a₂.1 := sub_eq_zero.mp (ha_diff1.trans hδ_r0)
      rcases Nat.mod_two_eq_zero_or_one (e u₁).2.val with hu10 | hu11
      · have hu21 : (e u₂).2.val % 2 = 1 := by omega
        have ha₁_mem : a₁ ∈ U₀ := mem_halfSlice.mpr ⟨e u₁, hu₁', hu10, rfl, rfl⟩
        have ha₂_mem : a₂ ∈ U₁ := mem_halfSlice.mpr ⟨e u₂, hu₂', hu21, rfl, rfl⟩
        obtain ⟨hdisj, _, _⟩ := hshift (a₂.2 - a₁.2) 0
        have hmem0 : (a₁.1, a₂.2) ∈ U₀.image (fun x => (x.1, x.2 + (a₂.2 - a₁.2))) :=
          Finset.mem_image.mpr ⟨a₁, ha₁_mem, Prod.ext rfl (add_sub_cancel a₁.2 a₂.2)⟩
        have hmem1 : (a₁.1, a₂.2) ∈ U₁.image (fun x => (x.1, x.2 + (0 : ZMod (2 ^ q)))) :=
          Finset.mem_image.mpr ⟨a₂, ha₂_mem, Prod.ext ha_fst.symm (add_zero a₂.2)⟩
        exact Finset.disjoint_left.mp hdisj hmem0 hmem1
      · have hu20 : (e u₂).2.val % 2 = 0 := by omega
        have ha₁_mem : a₁ ∈ U₁ := mem_halfSlice.mpr ⟨e u₁, hu₁', hu11, rfl, rfl⟩
        have ha₂_mem : a₂ ∈ U₀ := mem_halfSlice.mpr ⟨e u₂, hu₂', hu20, rfl, rfl⟩
        obtain ⟨hdisj, _, _⟩ := hshift 0 (a₂.2 - a₁.2)
        have hmem0 : (a₁.1, a₂.2) ∈ U₀.image (fun x => (x.1, x.2 + (0 : ZMod (2 ^ q)))) :=
          Finset.mem_image.mpr ⟨a₂, ha₂_mem, Prod.ext ha_fst.symm (add_zero a₂.2)⟩
        have hmem1 : (a₁.1, a₂.2) ∈ U₁.image (fun x => (x.1, x.2 + (a₂.2 - a₁.2))) :=
          Finset.mem_image.mpr ⟨a₁, ha₁_mem, Prod.ext rfl (add_sub_cancel a₁.2 a₂.2)⟩
        exact Finset.disjoint_left.mp hdisj hmem0 hmem1
    · have hdv_ne : v₁ ≠ v₂ := by
        intro heq; subst heq; rw [sub_self] at hdv; exact hε_zero hdv.symm
      have hb_ne : b₁ ≠ b₂ := by
        intro hbeq
        obtain ⟨hf1, hf2⟩ := Prod.ext_iff.mp hbeq
        have hv1_lt : (e v₁).2.val < 2 ^ (q + 1) := ZMod.val_lt _
        have hv2_lt : (e v₂).2.val < 2 ^ (q + 1) := ZMod.val_lt _
        have hqpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
        have hd1 : (e v₁).2.val / 2 < 2 ^ q := by omega
        have hd2 : (e v₂).2.val / 2 < 2 ^ q := by omega
        have hdiv : (e v₁).2.val / 2 = (e v₂).2.val / 2 := by
          have hv := congrArg ZMod.val hf2
          rwa [ZMod.val_natCast_of_lt hd1, ZMod.val_natCast_of_lt hd2] at hv
        have hval2 : (e v₁).2.val = (e v₂).2.val := by omega
        have heq_e : e v₁ = e v₂ := Prod.ext hf1 (ZMod.val_injective (2 ^ (q + 1)) hval2)
        exact hdv_ne (e.injective heq_e)
      let k : ℕ := ε.factorization 2
      have hε_fac : ε = 2 ^ k * δ := by
        rw [← oddPartNat_of_odd hδ_odd, hodd_eq, two_pow_mul_oddPartNat]
      let e_down := crtProdEquiv q r hr
      let m_elt : ZMod (2 ^ q * r) := e_down.symm ((2 ^ k : ZMod r), (1 : ZMod (2 ^ q)))
      let m : ℕ := m_elt.val
      have hm_crt : e_down (m : ZMod (2 ^ q * r)) = ((2 ^ k : ZMod r), (1 : ZMod (2 ^ q))) := by
        change e_down (m_elt.val : ZMod (2 ^ q * r)) = _
        rw [ZMod.natCast_zmod_val, e_down.apply_symm_apply]
      have hm_cop : Nat.Coprime m (2 ^ q * r) := by
        rw [← ZMod.isUnit_iff_coprime]
        have hu1 : IsUnit ((2 ^ k : ℕ) : ZMod r) :=
          (ZMod.isUnit_iff_coprime (2 ^ k) r).mpr ((Nat.coprime_two_left.mpr hr).pow_left k)
        have hu2 : IsUnit (1 : ZMod (2 ^ q)) := isUnit_one
        have hu_prod : IsUnit (((2 ^ k : ℕ) : ZMod r), (1 : ZMod (2 ^ q))) :=
          Prod.isUnit_iff.mpr ⟨hu1, hu2⟩
        have hm_crt' : e_down (m : ZMod (2 ^ q * r)) =
            (((2 ^ k : ℕ) : ZMod r), (1 : ZMod (2 ^ q))) := by
          simpa using hm_crt
        rw [← hm_crt'] at hu_prod
        have hu_symm := hu_prod.map (e_down.symm : ZMod r × ZMod (2 ^ q) →* ZMod (2 ^ q * r))
        simpa using hu_symm
      have h_contra : ∀ (j : ℕ), b₁ ∈ halfSlice j V' → b₂ ∈ halfSlice j V' →
          (j = 0 ∨ j = 1) → False := by
        intro j hb₁ hb₂ hj01
        let h₀ : ZMod (2 ^ q) :=
          if (e u₁).2.val % 2 = 0 then (b₁.2 - b₂.2) + a₂.2 - a₁.2 else 0
        let h₁ : ZMod (2 ^ q) :=
          if (e u₁).2.val % 2 = 0 then 0 else (b₁.2 - b₂.2) + a₂.2 - a₁.2
        obtain ⟨_, ht0, ht1⟩ := hshift h₀ h₁
        set W := U₀.image (fun x => (x.1, x.2 + h₀)) ∪ U₁.image (fun x => (x.1, x.2 + h₁))
        have hW_tiling : AddTiling W (halfSlice j V') := by
          rcases hj01 with rfl | rfl
          · exact ht0
          · exact ht1
        have hWz_tiling : ZModTiling (2 ^ q * r) (W.image e_down.symm)
            ((halfSlice j V').image e_down.symm) :=
          hW_tiling.map_addEquiv e_down.symm.toAddEquiv
        have hm_cop_W : Nat.Coprime m (W.image e_down.symm).card := by
          have hcard_mul := hWz_tiling.card_mul
          have hdvd : (W.image e_down.symm).card ∣ 2 ^ q * r := ⟨_, hcard_mul.symm⟩
          exact hm_cop.coprime_dvd_right hdvd
        obtain ⟨hWm_tiling, _⟩ := hWz_tiling.mul_coprime_left hm_cop_W
        have hw12 : ∃ w₁ ∈ W, ∃ w₂ ∈ W, w₁.1 - w₂.1 = (δ : ZMod r) ∧ w₁.2 - w₂.2 = b₁.2 - b₂.2 := by
          rcases Nat.mod_two_eq_zero_or_one (e u₁).2.val with hu10 | hu11
          · have hu21 : (e u₂).2.val % 2 = 1 := by omega
            have ha₁_mem : a₁ ∈ U₀ := mem_halfSlice.mpr ⟨e u₁, hu₁', hu10, rfl, rfl⟩
            have ha₂_mem : a₂ ∈ U₁ := mem_halfSlice.mpr ⟨e u₂, hu₂', hu21, rfl, rfl⟩
            refine ⟨(a₁.1, a₁.2 + h₀),
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁_mem),
              (a₂.1, a₂.2 + h₁),
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₂_mem),
              ha_diff1, ?_⟩
            dsimp [h₀, h₁]; rw [ite_eq_left hu10, ite_eq_left hu10]; ring
          · have hu20 : (e u₂).2.val % 2 = 0 := by omega
            have ha₁_mem : a₁ ∈ U₁ := mem_halfSlice.mpr ⟨e u₁, hu₁', hu11, rfl, rfl⟩
            have ha₂_mem : a₂ ∈ U₀ := mem_halfSlice.mpr ⟨e u₂, hu₂', hu20, rfl, rfl⟩
            refine ⟨(a₁.1, a₁.2 + h₁),
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₁_mem),
              (a₂.1, a₂.2 + h₀),
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂_mem),
              ha_diff1, ?_⟩
            have hne0 : (e u₁).2.val % 2 ≠ 0 := by omega
            dsimp [h₀, h₁]; rw [ite_eq_right hne0, ite_eq_right hne0]; ring
        obtain ⟨w₁, hw₁, w₂, hw₂, hw_d1, hw_d2⟩ := hw12
        have hm_mul : ∀ x : ZMod r × ZMod (2 ^ q),
            e_down ((m : ZMod (2 ^ q * r)) * e_down.symm x) =
              ((2 ^ k : ZMod r) * x.1, x.2) := by
          intro x
          rw [map_mul, hm_crt, e_down.apply_symm_apply]
          ext <;> simp
        have hdiff_eq : (m : ZMod (2 ^ q * r)) * e_down.symm w₁ -
            (m : ZMod (2 ^ q * r)) * e_down.symm w₂ =
            e_down.symm b₁ - e_down.symm b₂ := by
          apply e_down.injective
          rw [map_sub, map_sub, hm_mul, hm_mul, e_down.apply_symm_apply, e_down.apply_symm_apply]
          ext
          · change (2 ^ k : ZMod r) * w₁.1 - (2 ^ k : ZMod r) * w₂.1 = b₁.1 - b₂.1
            rw [← mul_sub, hw_d1, hb_diff1, hε_fac]
            push_cast; rfl
          · change w₁.2 - w₂.2 = b₁.2 - b₂.2
            exact hw_d2
        have hmem_mw1 : (m : ZMod (2 ^ q * r)) * e_down.symm w₁ ∈
            (W.image e_down.symm).image (fun x => (m : ZMod (2 ^ q * r)) * x) :=
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hw₁)
        have hmem_mw2 : (m : ZMod (2 ^ q * r)) * e_down.symm w₂ ∈
            (W.image e_down.symm).image (fun x => (m : ZMod (2 ^ q * r)) * x) :=
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hw₂)
        have hmem_b1 : e_down.symm b₁ ∈ (halfSlice j V').image e_down.symm :=
          Finset.mem_image_of_mem _ hb₁
        have hmem_b2 : e_down.symm b₂ ∈ (halfSlice j V').image e_down.symm :=
          Finset.mem_image_of_mem _ hb₂
        obtain ⟨_, hb_eq⟩ := hWm_tiling.diff_disjoint hmem_mw1 hmem_mw2 hmem_b1 hmem_b2 hdiff_eq
        exact hb_ne (e_down.symm.injective hb_eq)
      rcases Nat.mod_two_eq_zero_or_one (e v₁).2.val with hv10 | hv11
      · have hv20 : (e v₂).2.val % 2 = 0 := by omega
        exact h_contra 0 (mem_halfSlice.mpr ⟨e v₁, hv₁', hv10, rfl, rfl⟩)
          (mem_halfSlice.mpr ⟨e v₂, hv₂', hv20, rfl, rfl⟩) (Or.inl rfl)
      · have hv21 : (e v₂).2.val % 2 = 1 := by omega
        exact h_contra 1 (mem_halfSlice.mpr ⟨e v₁, hv₁', hv11, rfl, rfl⟩)
          (mem_halfSlice.mpr ⟨e v₂, hv₂', hv21, rfl, rfl⟩) (Or.inr rfl)
  · obtain ⟨hbalU, _, _⟩ := hbranch2
    exact hnbalU hbalU

/-- **Even-Order Parity Witness Lemma**:
    Suppose `n` is even (`0 < n`), `ZModTiling n U V`, and there exist:
    - `u₁, u₂ ∈ U` with `u₁ - u₂ = (δ : ZMod n)` where `Odd δ`,
    - `v₁, v₂ ∈ V` with `v₁ - v₂ = (ε : ZMod n)` where `Even ε`, `0 < ε`, and
      `oddPartNat δ = oddPartNat ε`.
    Then `IsParityBalanced U` (and hence `¬ IsParityBalanced V`). -/
theorem parity_witness_forces_balanced {n : ℕ} [NeZero n] (hn : Even n)
    {U V : Finset (ZMod n)} (hUV : ZModTiling n U V)
    {δ ε : ℕ} (hδ_odd : Odd δ) (hε_even : Even ε) (hε_pos : 0 < ε)
    (hodd_eq : oddPartNat δ = oddPartNat ε)
    (hδ_diff : ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ - u₂ = (δ : ZMod n))
    (hε_diff : ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ - v₂ = (ε : ZMod n)) :
    IsParityBalanced U := by
  set v : ℕ := n.factorization 2
  have hv_pos : 1 ≤ v := by
    rw [Nat.one_le_iff_ne_zero]
    intro hv0
    have h2 : ¬ 2 ∣ n := by
      intro hd
      have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (NeZero.ne n)).mp hd
      omega
    exact h2 hn.two_dvd
  set q : ℕ := v - 1
  set r : ℕ := oddPartNat n
  have hr : Odd r := odd_oddPartNat (NeZero.ne n)
  have hn_eq : n = 2 ^ (q + 1) * r := by
    have hq1 : q + 1 = v := by omega
    rw [hq1]
    exact (two_pow_mul_oddPartNat n).symm
  have : NeZero (2 ^ (q + 1) * r) := ⟨hn_eq ▸ NeZero.ne n⟩
  let e : ZMod n ≃+* ZMod (2 ^ (q + 1) * r) :=
    zmodRingEquivOfEq hn_eq
  have he_val : ∀ x : ZMod n, (e x).val = x.val := by
    intro x
    have hx : x = (x.val : ZMod n) := (ZMod.natCast_zmod_val x).symm
    conv_lhs => rw [hx, map_natCast, ZMod.val_natCast]
    rw [← hn_eq, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  have hUV_eq : ZModTiling (2 ^ (q + 1) * r) (U.image e) (V.image e) :=
    (zmodTiling_iff_addTiling.mp hUV).map_addEquiv e.toAddEquiv
  have hδ_eq : ∃ u₁ ∈ U.image e, ∃ u₂ ∈ U.image e, u₁ - u₂ = (δ : ZMod (2 ^ (q + 1) * r)) := by
    obtain ⟨u₁, hu₁, u₂, hu₂, hdu⟩ := hδ_diff
    refine ⟨e u₁, Finset.mem_image_of_mem _ hu₁, e u₂, Finset.mem_image_of_mem _ hu₂, ?_⟩
    rw [← map_sub, hdu, map_natCast]
  have hε_eq : ∃ v₁ ∈ V.image e, ∃ v₂ ∈ V.image e, v₁ - v₂ = (ε : ZMod (2 ^ (q + 1) * r)) := by
    obtain ⟨v₁, hv₁, v₂, hv₂, hdv⟩ := hε_diff
    refine ⟨e v₁, Finset.mem_image_of_mem _ hv₁, e v₂, Finset.mem_image_of_mem _ hv₂, ?_⟩
    rw [← map_sub, hdv, map_natCast]
  have hbal := parity_witness_core hr hUV_eq hδ_odd hε_even hε_pos hodd_eq hδ_eq hε_eq
  have heven_card : (evenPart (U.image e)).card = (evenPart U).card := by
    have hfilter : evenPart (U.image e) = (evenPart U).image e := by
      ext y
      simp only [evenPart, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hye⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        rwa [← he_val x]
      · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rwa [he_val x]
    rw [hfilter, Finset.card_image_of_injective _ e.injective]
  have hodd_card : (oddPart (U.image e)).card = (oddPart U).card := by
    have hfilter : oddPart (U.image e) = (oddPart U).image e := by
      ext y
      simp only [oddPart, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hyo⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        rwa [← he_val x]
      · rintro ⟨x, ⟨hx, hxo⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rwa [he_val x]
    rw [hfilter, Finset.card_image_of_injective _ e.injective]
  rw [IsParityBalanced, ← heven_card, ← hodd_card]
  exact hbal

end ParityWitness

end ShorAndStrongTriangle
