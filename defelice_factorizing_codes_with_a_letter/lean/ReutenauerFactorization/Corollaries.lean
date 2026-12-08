import ReutenauerFactorization.MainTheorem
import BoundedCodeFactors.Converse
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Corollaries of Reutenauer's Factorization Theorem

This module derives the main structural corollaries of Reutenauer's factorization theorem
(`reutenauer_factorization`):
1. **Formal series inversion** (`star_identity_of_factorization`, `reutenauer_star_identity`):
   from `C - 1 = P * (A - 1) * Q` with `P [] * Q [] = 1` and `IsCode C`, we obtain
   `Q * C* * P = A*`.
2. **Converse characterization** (`reutenauer_converse_nonneg`, `reutenauer_converse_char`):
   any polynomial factorization `F - 1 = P * (A - 1) * Q` with `F ≥ 0` and `F [] = 0`
   forces `F` to be the characteristic series of a finite maximal code with `P [] * Q [] = 1`.
3. **Subalphabet restriction** (`reutenauer_subalphabet_inj`, `reutenauer_subalphabet_set`):
   restricting a finite maximal code along an injection `ι : B → A` (in particular, to a
   subset `B : Set A`) preserves finiteness and maximality, and restricts the factorization.
4. **Pure powers and univariate specialization** (`exists_unique_pure_power`,
   `wsEvalUnivariate`, `reutenauer_univariate_factorization`):
   every finite maximal code `C` contains a unique pure power `a^n` (`n ≥ 1`) for each
   letter `a : A`, and projecting the factorization onto `a` gives
   `P_a(X) * Q_a(X) = 1 + X + ⋯ + X^(n - 1)` in `ℤ[X]`.
-/

set_option autoImplicit false

namespace ReutenauerFactorization

open BoundedCodeFactors BinaryNonfreeFactorization

section StarIdentity

theorem star_identity_of_factorization
    {A : Type*} {C : Set (List A)} (hC : IsCode C) {P Q : WordSeries A ℤ}
    (hPQ0 : P [] * Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q)) :
    wsMul Q (wsMul (wsChar (WordMonoid C)) P) = wsChar (Set.univ : Set (List A)) := by
  have hF0 : (wsChar C : WordSeries A ℤ) [] = 0 :=
    wsChar_not_mem (fun h => hC.ne_nil h rfl)
  have heq' : wsSub (wsChar C) wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q := by
    rw [wsMul_assoc]
    exact heq
  have huniv := BoundedCodeFactors.wsChar_univ_eq_Q_mul_wsStar_mul_P hF0 hPQ0 heq'
  rw [wsStar_wsChar_of_isCode hC, wsMul_assoc] at huniv
  exact huniv.symm

theorem reutenauer_star_identity
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite) :
    ∃ P Q : WordSeries A ℤ,
      (wsSupport P).Finite ∧ (wsSupport Q).Finite ∧
      P [] = 1 ∧ Q [] = 1 ∧
      wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q) ∧
      wsMul Q (wsMul (wsChar (WordMonoid C)) P) = wsChar (Set.univ : Set (List A)) := by
  obtain ⟨P, Q, hPfin, hQfin, hP0, hQ0, heq⟩ := reutenauer_factorization hC hCfin
  have hPQ0 : P [] * Q [] = 1 := by rw [hP0, hQ0, mul_one]
  exact ⟨P, Q, hPfin, hQfin, hP0, hQ0, heq,
    star_identity_of_factorization hC.isCode hPQ0 heq⟩

end StarIdentity

section Converse

private theorem isBoundedInt_of_finite_support {A : Type*} {S : WordSeries A ℤ}
    (hS : (wsSupport S).Finite) : IsBoundedInt S := by
  refine ⟨hS.toFinset.sup (fun w => (S w).natAbs), fun w => ?_⟩
  by_cases hw : S w = 0
  · simp [hw]
  · have hmem : w ∈ hS.toFinset := hS.mem_toFinset.mpr hw
    exact Finset.le_sup (f := fun u => (S u).natAbs) hmem

private theorem isThin_of_finite {A : Type*} [Nonempty A] {L : Set (List A)}
    (hL : L.Finite) : IsThin L := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let N := hL.toFinset.sup List.length
  refine ⟨List.replicate (N + 1) a, by simp, fun w hw hfac => ?_⟩
  rcases hfac with ⟨p, s, rfl⟩
  have hmem : p ++ List.replicate (N + 1) a ++ s ∈ hL.toFinset := hL.mem_toFinset.mpr hw
  have hle : (p ++ List.replicate (N + 1) a ++ s).length ≤ N :=
    Finset.le_sup (f := List.length) hmem
  simp only [List.length_append, List.length_replicate] at hle
  omega

theorem reutenauer_converse_nonneg
    {A : Type*} [Fintype A] {F P Q : WordSeries A ℤ}
    (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hFnn : ∀ w, 0 ≤ F w) (hF0 : F [] = 0)
    (heq : wsSub F wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q)) :
    F = wsChar (wsSupport F) ∧ (wsSupport F).Finite ∧ IsMaximalCode (wsSupport F) ∧ P [] * Q [] = 1 := by
  have hPQ0 : P [] * Q [] = 1 := by
    have h0 := congrFun heq []
    simp only [wsSub_apply, wsOne_nil, wsMul_nil, wsAlpha_apply, List.length_nil,
      Nat.zero_ne_add_one, ↓reduceIte, zero_sub, hF0] at h0
    linarith
  have hF_fps : (⟨F⟩ : FPS A ℤ) =
      1 + (⟨P⟩ : FPS A ℤ) * (FPS.alpha A - 1) * (⟨Q⟩ : FPS A ℤ) := by
    ext w
    have hw := congrFun heq w
    simp only [wsSub_apply] at hw
    change F w = (1 : FPS A ℤ).coeff w +
      wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q w
    rw [wsMul_assoc, ← hw]
    change F w = (wsOne : WordSeries A ℤ) w + (F w - (wsOne : WordSeries A ℤ) w)
    ring
  have hF_poly : (⟨F⟩ : FPS A ℤ).IsPoly := by
    rw [hF_fps]
    exact FPS.isPoly_one.add
      ((FPS.IsPoly.mul hPfin (FPS.IsPoly.sub FPS.isPoly_alpha FPS.isPoly_one)).mul hQfin)
  have hFfin : (wsSupport F).Finite := hF_poly
  rcases isEmpty_or_nonempty A with hA_empty | hA_ne
  · have hF_zero : ∀ w : List A, F w = 0 := by
      intro w
      cases w with
      | nil => exact hF0
      | cons a _ => exact False.elim (hA_empty.false a)
    have hsupp : wsSupport F = ∅ := by
      ext w
      simp [hF_zero w]
    have hF_char : F = wsChar (wsSupport F) := by
      ext w
      rw [hsupp]
      simp [hF_zero w]
    have hmax_empty : IsMaximalCode (∅ : Set (List A)) := by
      refine ⟨⟨fun _ hx => False.elim hx, fun ws₁ ws₂ h₁ h₂ _ => ?_⟩, ?_⟩
      · cases ws₁ with
        | nil =>
          cases ws₂ with
          | nil => rfl
          | cons y _ => exact False.elim (h₂ y (by simp))
        | cons x _ => exact False.elim (h₁ x (by simp))
      · intro C' hC' _
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hne : x ≠ [] := hC'.ne_nil hx
        cases x with
        | nil => exact hne rfl
        | cons a _ => exact hA_empty.false a
    refine ⟨hF_char, hFfin, ?_, hPQ0⟩
    rw [hsupp]
    exact hmax_empty
  · have : Nonempty A := hA_ne
    have hPb : IsBoundedInt P := isBoundedInt_of_finite_support hPfin
    have hQb : IsBoundedInt Q := isBoundedInt_of_finite_support hQfin
    have hPt : IsThin (wsSupport P) := isThin_of_finite hPfin
    have hQt : IsThin (wsSupport Q) := isThin_of_finite hQfin
    have heq' : wsSub F wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q := by
      rw [wsMul_assoc]
      exact heq
    obtain ⟨hF_char, hF_max, _⟩ :=
      BoundedCodeFactors.converse_code_and_thin hFnn hF0 hPb hQb hPt hQt heq'
    exact ⟨hF_char, hFfin, hF_max, hPQ0⟩

theorem reutenauer_converse_char
    {A : Type*} [Fintype A] {C : Set (List A)} (hC0 : [] ∉ C) {P Q : WordSeries A ℤ}
    (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q)) :
    C.Finite ∧ IsMaximalCode C ∧ P [] * Q [] = 1 := by
  have hFnn : ∀ w : List A, 0 ≤ (wsChar C : WordSeries A ℤ) w := by
    classical
    intro w
    by_cases hw : w ∈ C <;> simp [hw]
  have hF0 : (wsChar C : WordSeries A ℤ) [] = 0 := wsChar_not_mem hC0
  obtain ⟨_, hfin, hmax, hPQ0⟩ :=
    reutenauer_converse_nonneg hPfin hQfin hFnn hF0 heq
  rw [wsSupport_wsChar] at hfin hmax
  exact ⟨hfin, hmax, hPQ0⟩

end Converse

section Subalphabet

private theorem restrictRingHom_char {A B R : Type*} [Semiring R] (ι : B → A)
    (C : Set (List A)) :
    FPS.restrictRingHom ι (FPS.char C : FPS A R) = FPS.char (List.map ι ⁻¹' C) := by
  classical
  ext w
  rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
  rfl

private theorem restrictRingHom_alpha {A B R : Type*} [Semiring R] (ι : B → A) :
    FPS.restrictRingHom ι (FPS.alpha A : FPS A R) = FPS.alpha B := by
  ext w
  simp [FPS.restrictRingHom_coeff, FPS.alpha_coeff]

theorem reutenauer_subalphabet_inj
    {A B : Type*} [Fintype A] [Fintype B] {ι : B → A} (hι : Function.Injective ι)
    {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite) :
    let CB : Set (List B) := List.map ι ⁻¹' C
    CB.Finite ∧ IsMaximalCode CB ∧
      ∃ PB QB : WordSeries B ℤ,
        (wsSupport PB).Finite ∧ (wsSupport QB).Finite ∧ PB [] = 1 ∧ QB [] = 1 ∧
        wsSub (wsChar CB) wsOne = wsMul PB (wsMul (wsSub (wsAlpha B) wsOne) QB) := by
  intro CB
  obtain ⟨P, Q, hPp, hQp, hP0, hQ0, heq⟩ := reutenauer_factorization_fps hC hCfin
  let PB_fps : FPS B ℤ := FPS.restrictRingHom ι P
  let QB_fps : FPS B ℤ := FPS.restrictRingHom ι Q
  have hPBp : PB_fps.IsPoly := hPp.restrictRingHom hι
  have hQBp : QB_fps.IsPoly := hQp.restrictRingHom hι
  have hPB0 : PB_fps.coeff [] = 1 := by
    simp only [PB_fps, FPS.restrictRingHom_coeff, List.map_nil]
    exact hP0
  have hQB0 : QB_fps.coeff [] = 1 := by
    simp only [QB_fps, FPS.restrictRingHom_coeff, List.map_nil]
    exact hQ0
  have hres := congrArg (FPS.restrictRingHom ι) heq
  rw [map_sub, map_one, map_mul, map_mul, map_sub, map_one,
    restrictRingHom_char, restrictRingHom_alpha] at hres
  have hCB_eq : wsSub (wsChar CB) wsOne =
      wsMul PB_fps.coeff (wsMul (wsSub (wsAlpha B) wsOne) QB_fps.coeff) := by
    have hcoeff := congrArg FPS.coeff hres
    change wsSub (wsChar CB) wsOne =
      wsMul (wsMul PB_fps.coeff (wsSub (wsAlpha B) wsOne)) QB_fps.coeff at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  have hCB0 : ([] : List B) ∉ CB := by
    intro h
    have hmem : ([] : List A) ∈ C := by simpa [CB] using h
    exact hC.isCode.ne_nil hmem rfl
  obtain ⟨hCBfin, hCBmax, _⟩ := reutenauer_converse_char hCB0 hPBp hQBp hCB_eq
  exact ⟨hCBfin, hCBmax, PB_fps.coeff, QB_fps.coeff, hPBp, hQBp, hPB0, hQB0, hCB_eq⟩

theorem reutenauer_subalphabet_set
    {A : Type*} [Fintype A] (B : Set A) [DecidablePred (· ∈ B)]
    {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite) :
    let CB : Set (List B) := List.map Subtype.val ⁻¹' C
    CB.Finite ∧ IsMaximalCode CB ∧
      ∃ PB QB : WordSeries B ℤ,
        (wsSupport PB).Finite ∧ (wsSupport QB).Finite ∧ PB [] = 1 ∧ QB [] = 1 ∧
        wsSub (wsChar CB) wsOne = wsMul PB (wsMul (wsSub (wsAlpha B) wsOne) QB) :=
  reutenauer_subalphabet_inj Subtype.val_injective hC hCfin

end Subalphabet

section PurePowerAndUnivariate

private theorem flatten_replicate_replicate {A : Type*} (n m : ℕ) (a : A) :
    (List.replicate n (List.replicate m a)).flatten = List.replicate (n * m) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, add_comm, List.replicate_add]

theorem exists_unique_pure_power
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite) (a : A) :
    ∃! n : ℕ, 1 ≤ n ∧ List.replicate n a ∈ C := by
  have hι : Function.Injective (fun _ : Unit => a) := fun x y _ => Subsingleton.elim x y
  obtain ⟨_, hCa_max, _⟩ := reutenauer_subalphabet_inj hι hC hCfin
  let Ca : Set (List Unit) := List.map (fun _ : Unit => a) ⁻¹' C
  have hCa_ne : Ca.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsingleton : IsCode ({[()]} : Set (List Unit)) := isCode_singleton (by simp)
    have hsub : Ca ⊆ {[()]} := by rw [hempty]; exact Set.empty_subset _
    have heq := hCa_max.2 {[()]} hsingleton hsub
    have hmem : ([()] : List Unit) ∈ Ca := by
      change ([()] : List Unit) ∈ List.map (fun _ : Unit => a) ⁻¹' C
      rw [← heq]
      exact Set.mem_singleton _
    rw [hempty] at hmem
    exact hmem
  rcases hCa_ne with ⟨u, hu⟩
  have hu_ne : u ≠ [] := hCa_max.isCode.ne_nil hu
  have hu_pos : 1 ≤ u.length := List.length_pos_iff.mpr hu_ne
  have hu_map : u.map (fun _ : Unit => a) = List.replicate u.length a := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx => ?_⟩
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rfl
  have hu_mem : List.replicate u.length a ∈ C := by
    rw [← hu_map]
    exact hu
  refine ⟨u.length, ⟨hu_pos, hu_mem⟩, fun m ⟨hm_pos, hm_mem⟩ => ?_⟩
  let L₁ : List (List A) := List.replicate u.length (List.replicate m a)
  let L₂ : List (List A) := List.replicate m (List.replicate u.length a)
  have hL₁ : ∀ x ∈ L₁, x ∈ C := fun x hx => by
    rw [(List.mem_replicate.mp hx).2]
    exact hm_mem
  have hL₂ : ∀ x ∈ L₂, x ∈ C := fun x hx => by
    rw [(List.mem_replicate.mp hx).2]
    exact hu_mem
  have hflat : L₁.flatten = L₂.flatten := by
    dsimp [L₁, L₂]
    rw [flatten_replicate_replicate, flatten_replicate_replicate, mul_comm]
  have hL_eq := hC.isCode.unique hL₁ hL₂ hflat
  have hlen := congrArg List.length hL_eq
  simp only [L₁, L₂, List.length_replicate] at hlen
  exact hlen.symm

noncomputable def wsEvalUnivariate {A : Type*} (a : A) {F : WordSeries A ℤ}
    (_hF : (wsSupport F).Finite) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (FPS.deg (⟨F⟩ : FPS A ℤ) + 1),
    Polynomial.C (F (List.replicate k a)) * Polynomial.X ^ k

theorem wsEvalUnivariate_coeff {A : Type*} (a : A) {F : WordSeries A ℤ}
    (hF : (wsSupport F).Finite) (k : ℕ) :
    (wsEvalUnivariate a hF).coeff k = F (List.replicate k a) := by
  rw [wsEvalUnivariate, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ∈ Finset.range (FPS.deg (⟨F⟩ : FPS A ℤ) + 1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      split_ifs with h
      · exact absurd h.symm hjk
      · rfl
    · intro hmem
      exact absurd hk hmem
  · have hdeg : FPS.deg (⟨F⟩ : FPS A ℤ) < (List.replicate k a).length := by
      rw [Finset.mem_range, not_lt] at hk
      simp only [List.length_replicate]
      omega
    have hzero : F (List.replicate k a) = 0 :=
      FPS.coeff_eq_zero_of_deg_lt (F := (⟨F⟩ : FPS A ℤ)) hF hdeg
    rw [hzero, Finset.sum_eq_zero]
    intro j hj
    have hne : j ≠ k := fun heq => hk (heq ▸ hj)
    split_ifs with h
    · exact absurd h.symm hne
    · rfl

private theorem wsEvalUnivariate_congr {A : Type*} (a : A) {F G : WordSeries A ℤ}
    (hF : (wsSupport F).Finite) (hG : (wsSupport G).Finite) (h : F = G) :
    wsEvalUnivariate a hF = wsEvalUnivariate a hG := by
  ext k
  rw [wsEvalUnivariate_coeff, wsEvalUnivariate_coeff, h]

theorem wsEvalUnivariate_one {A : Type*} (a : A) :
    wsEvalUnivariate a (FPS.isPoly_one (A := A) (R := ℤ)) = 1 := by
  ext k
  rw [wsEvalUnivariate_coeff]
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_one]

theorem wsEvalUnivariate_alpha {A : Type*} [Fintype A] (a : A) :
    wsEvalUnivariate a (FPS.isPoly_alpha (A := A) (R := ℤ)) = Polynomial.X := by
  ext k
  rw [wsEvalUnivariate_coeff, FPS.alpha_coeff, List.length_replicate, Polynomial.coeff_X]
  by_cases hk : k = 1 <;> simp [hk, eq_comm]

theorem wsEvalUnivariate_add {A : Type*} (a : A) {F G : WordSeries A ℤ}
    (hF : (wsSupport F).Finite) (hG : (wsSupport G).Finite) :
    wsEvalUnivariate a (FPS.IsPoly.add (F := ⟨F⟩) (G := ⟨G⟩) hF hG) =
      wsEvalUnivariate a hF + wsEvalUnivariate a hG := by
  ext k
  simp [wsEvalUnivariate_coeff, Polynomial.coeff_add]

theorem wsEvalUnivariate_sub {A : Type*} (a : A) {F G : WordSeries A ℤ}
    (hF : (wsSupport F).Finite) (hG : (wsSupport G).Finite) :
    wsEvalUnivariate a (FPS.IsPoly.sub (F := ⟨F⟩) (G := ⟨G⟩) hF hG) =
      wsEvalUnivariate a hF - wsEvalUnivariate a hG := by
  ext k
  simp [wsEvalUnivariate_coeff, Polynomial.coeff_sub]

theorem wsEvalUnivariate_mul {A : Type*} (a : A) {F G : WordSeries A ℤ}
    (hF : (wsSupport F).Finite) (hG : (wsSupport G).Finite) :
    wsEvalUnivariate a (FPS.IsPoly.mul (F := ⟨F⟩) (G := ⟨G⟩) hF hG) =
      wsEvalUnivariate a hF * wsEvalUnivariate a hG := by
  ext k
  rw [wsEvalUnivariate_coeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (wsEvalUnivariate a hF).coeff i * (wsEvalUnivariate a hG).coeff j)]
  change wsMul F G (List.replicate k a) = _
  rw [wsMul_apply,
    Fin.sum_univ_eq_sum_range (fun i => F ((List.replicate k a).take i) * G ((List.replicate k a).drop i))]
  simp only [List.length_replicate]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hik,
    wsEvalUnivariate_coeff, wsEvalUnivariate_coeff]

private theorem X_sub_one_mul_geom_sum (n : ℕ) :
    (Polynomial.X - 1 : Polynomial ℤ) * ∑ k ∈ Finset.range n, Polynomial.X ^ k =
      Polynomial.X ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem reutenauer_univariate_factorization
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite) :
    ∃ P Q : WordSeries A ℤ, ∃ (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite),
      P [] = 1 ∧ Q [] = 1 ∧
      wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q) ∧
      ∀ a : A, ∃ n : ℕ, 1 ≤ n ∧ List.replicate n a ∈ C ∧
        wsEvalUnivariate a hPfin * wsEvalUnivariate a hQfin = ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
  obtain ⟨P, Q, hPfin, hQfin, hP0, hQ0, heq⟩ := reutenauer_factorization hC hCfin
  refine ⟨P, Q, hPfin, hQfin, hP0, hQ0, heq, fun a => ?_⟩
  obtain ⟨n, ⟨hn1, hnC⟩, huniq⟩ := exists_unique_pure_power hC hCfin a
  refine ⟨n, hn1, hnC, ?_⟩
  have hC_poly : (wsSupport (wsChar C : WordSeries A ℤ)).Finite :=
    FPS.isPoly_char_of_finite hCfin
  have hchar_eval : wsEvalUnivariate a hC_poly = Polynomial.X ^ n := by
    ext k
    rw [wsEvalUnivariate_coeff, Polynomial.coeff_X_pow]
    by_cases hk : k = n
    · subst hk
      simp [wsChar_mem hnC]
    · have hnot : List.replicate k a ∉ C := by
        intro hmem
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hC.isCode.ne_nil hmem rfl
        · exact hk (huniq k ⟨hkpos, hmem⟩)
      simp [wsChar_not_mem hnot, hk]
  have hA_sub_one_poly : (wsSupport (wsSub (wsAlpha A) wsOne : WordSeries A ℤ)).Finite :=
    FPS.IsPoly.sub (F := FPS.alpha A) (G := 1) FPS.isPoly_alpha FPS.isPoly_one
  have hAQ_poly : (wsSupport (wsMul (wsSub (wsAlpha A) wsOne) Q)).Finite :=
    FPS.IsPoly.mul (F := ⟨wsSub (wsAlpha A) wsOne⟩) (G := ⟨Q⟩) hA_sub_one_poly hQfin
  have hlhs_poly : (wsSupport (wsSub (wsChar C) wsOne : WordSeries A ℤ)).Finite :=
    FPS.IsPoly.sub (F := FPS.char C) (G := 1) hC_poly FPS.isPoly_one
  have hrhs_poly : (wsSupport (wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))).Finite :=
    FPS.IsPoly.mul (F := ⟨P⟩) (G := ⟨wsMul (wsSub (wsAlpha A) wsOne) Q⟩) hPfin hAQ_poly
  have heval : Polynomial.X ^ n - 1 =
      wsEvalUnivariate a hPfin * ((Polynomial.X - 1) * wsEvalUnivariate a hQfin) := by
    calc
      Polynomial.X ^ n - 1
          = wsEvalUnivariate a hC_poly - wsEvalUnivariate a (FPS.isPoly_one (A := A) (R := ℤ)) := by
        rw [hchar_eval, wsEvalUnivariate_one]
      _ = wsEvalUnivariate a hlhs_poly := (wsEvalUnivariate_sub a hC_poly FPS.isPoly_one).symm
      _ = wsEvalUnivariate a hrhs_poly := wsEvalUnivariate_congr a hlhs_poly hrhs_poly heq
      _ = wsEvalUnivariate a hPfin * wsEvalUnivariate a hAQ_poly :=
        wsEvalUnivariate_mul a hPfin hAQ_poly
      _ = wsEvalUnivariate a hPfin *
            (wsEvalUnivariate a (FPS.IsPoly.sub (F := FPS.alpha A) (G := 1)
              FPS.isPoly_alpha FPS.isPoly_one) * wsEvalUnivariate a hQfin) := by
        rw [wsEvalUnivariate_mul a hA_sub_one_poly hQfin,
          wsEvalUnivariate_congr a hA_sub_one_poly
            (FPS.IsPoly.sub (F := FPS.alpha A) (G := 1) FPS.isPoly_alpha FPS.isPoly_one) rfl]
      _ = wsEvalUnivariate a hPfin *
            ((wsEvalUnivariate a (FPS.isPoly_alpha (A := A) (R := ℤ)) -
              wsEvalUnivariate a (FPS.isPoly_one (A := A) (R := ℤ))) *
              wsEvalUnivariate a hQfin) := by
        rw [wsEvalUnivariate_sub a (FPS.isPoly_alpha (A := A) (R := ℤ))
          (FPS.isPoly_one (A := A) (R := ℤ))]
      _ = wsEvalUnivariate a hPfin * ((Polynomial.X - 1) * wsEvalUnivariate a hQfin) := by
        rw [wsEvalUnivariate_alpha, wsEvalUnivariate_one]
  have hmul : (Polynomial.X - 1 : Polynomial ℤ) *
      (wsEvalUnivariate a hPfin * wsEvalUnivariate a hQfin) =
      (Polynomial.X - 1 : Polynomial ℤ) * ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
    rw [X_sub_one_mul_geom_sum]
    calc
      (Polynomial.X - 1 : Polynomial ℤ) * (wsEvalUnivariate a hPfin * wsEvalUnivariate a hQfin)
          = wsEvalUnivariate a hPfin * ((Polynomial.X - 1) * wsEvalUnivariate a hQfin) := by ring
      _ = Polynomial.X ^ n - 1 := heval.symm
  have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  exact mul_left_cancel₀ hX1_ne hmul

end PurePowerAndUnivariate

end ReutenauerFactorization
