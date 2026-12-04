import ReutenauerFactorization.MainTheorem
import CodeFoundations.Converse
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Consequences of polynomial factorization

Series inversion, the converse, subalphabet restriction and the unique pure codeword.
-/

set_option autoImplicit false

namespace ReutenauerFactorization

open CodeSeriesFoundations WordCodeFoundations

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
  have huniv := CodeSeriesFoundations.wsChar_univ_eq_Q_mul_wsStar_mul_P hF0 hPQ0 heq'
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
      CodeSeriesFoundations.converse_code_and_thin hFnn hF0 hPb hQb hPt hQt heq'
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

end PurePowerAndUnivariate

end ReutenauerFactorization
