module

public import FullCyclesInPrefixCodes.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

set_option autoImplicit false

/-!
# Foundations of codes, flower automata, DFAs, and Suschkewitch groups (§§2–3)

Complete, `sorry`-free proofs covering:
- `wordRel` homomorphism property and `relComp` associativity.
- Existence of a minimal-ideal idempotent for any finite automaton with no empty transition.
- Unambiguity ⇒ 0–1 matrix multiplication homomorphism ⇒ `fMf` is a group acting by
  permutations on `FixPts f` (for any minimal-ideal idempotent `f`), and `f` restricts to `Eq`
  on `FixPts f`.
- Complete DFA basics, minimal images, `dfaGroup`, and transitivity (`dfaGroup_transitive`).
- Equation (1) (`eq_one_suffix_cond`), suffix cancellation (`inStar_of_append_inStar_suffix`),
  and bifix letter-order equality `m = d`.
- Prefix code ⇒ code, Kraft–McMillan inequality (`kraft_le_one_of_finite_code`), Kraft = 1 ⇒
  maximal code, and converse first-return theorem (`firstReturns_isFiniteMaximalPrefixCode`).
- Flower automaton trimness, unambiguity (for any code), recognition of `X*`, and nonemptiness
  of transition relations (for any maximal code).
-/

namespace FullCyclesInPrefixCodes

/-! ### Relational composition and `wordRel` -/

theorem relComp_assoc {Q : Type*} (R S T : Q → Q → Prop) :
    relComp (relComp R S) T = relComp R (relComp S T) := by
  funext q r
  apply propext
  constructor
  · rintro ⟨t, ⟨s, h1, h2⟩, h3⟩; exact ⟨s, h1, t, h2, h3⟩
  · rintro ⟨s, h1, t, h2, h3⟩; exact ⟨t, ⟨s, h1, h2⟩, h3⟩

theorem relComp_eq_left {Q : Type*} (R : Q → Q → Prop) :
    relComp (· = ·) R = R := by
  funext q r; apply propext; simp [relComp]

theorem relComp_eq_right {Q : Type*} (R : Q → Q → Prop) :
    relComp R (· = ·) = R := by
  funext q r; apply propext; simp [relComp]

theorem wordRel_nil {α Q : Type*} (A : LetterAutomaton α Q) :
    wordRel A [] = (· = ·) := rfl

theorem wordRel_append {α Q : Type*} (A : LetterAutomaton α Q) (u v : List α) :
    wordRel A (u ++ v) = relComp (wordRel A u) (wordRel A v) := by
  induction u with
  | nil => simp [wordRel, relComp_eq_left]
  | cons a u ih =>
    funext q r
    apply propext
    simp only [List.cons_append, wordRel, ih, relComp]
    constructor
    · rintro ⟨s, hs, t, ht, hr⟩; exact ⟨t, ⟨s, hs, ht⟩, hr⟩
    · rintro ⟨t, ⟨s, hs, ht⟩, hr⟩; exact ⟨s, hs, t, ht, hr⟩

theorem transMonoid_one_mem {α Q : Type*} (A : LetterAutomaton α Q) :
    (· = ·) ∈ transMonoid A := ⟨[], rfl⟩

theorem transMonoid_mul_mem {α Q : Type*} (A : LetterAutomaton α Q)
    {R S : Q → Q → Prop} (hR : R ∈ transMonoid A) (hS : S ∈ transMonoid A) :
    relComp R S ∈ transMonoid A := by
  obtain ⟨u, rfl⟩ := hR
  obtain ⟨v, rfl⟩ := hS
  exact ⟨u ++ v, wordRel_append A u v⟩

theorem transMonoid_finite {α Q : Type*} [Finite Q] (A : LetterAutomaton α Q) :
    (transMonoid A).Finite := Set.toFinite _

/-! ### Minimal ideal and local group of an unambiguous finite automaton -/

/-- For any finite automaton `A`, the minimal ideal contains an idempotent. -/
theorem exists_minIdealIdempotent {α Q : Type*} [Finite Q] (A : LetterAutomaton α Q) :
    ∃ f : Q → Q → Prop, IsMinIdealIdempotent A f := by
  classical
  let M : Finset (Q → Q → Prop) := (transMonoid_finite A).toFinset
  have hM_iff : ∀ x, x ∈ M ↔ x ∈ transMonoid A := fun x => Set.Finite.mem_toFinset _
  let ideal (m : Q → Q → Prop) : Finset (Q → Q → Prop) :=
    M.filter (fun z => ∃ x, x ∈ transMonoid A ∧ ∃ y, y ∈ transMonoid A ∧ relComp x (relComp m y) = z)
  have hmem_ideal_self : ∀ m, m ∈ transMonoid A → m ∈ ideal m := fun m hm =>
    Finset.mem_filter.mpr ⟨(hM_iff m).mpr hm, _, transMonoid_one_mem A, _, transMonoid_one_mem A,
      by rw [relComp_eq_right, relComp_eq_left]⟩
  have hideal_sub : ∀ m n, n ∈ ideal m → ideal n ⊆ ideal m := by
    intro m n hnz z hz
    simp only [ideal, Finset.mem_filter] at hnz hz ⊢
    obtain ⟨_, x₁, hx₁, y₁, hy₁, rfl⟩ := hnz
    obtain ⟨hzM, x₂, hx₂, y₂, hy₂, rfl⟩ := hz
    refine ⟨hzM, relComp x₂ x₁, transMonoid_mul_mem A hx₂ hx₁,
      relComp y₁ y₂, transMonoid_mul_mem A hy₁ hy₂, ?_⟩
    simp only [relComp_assoc]
  have hM_ne : M.Nonempty := ⟨_, (hM_iff _).mpr (transMonoid_one_mem A)⟩
  obtain ⟨m, hmM, hm_min⟩ := M.exists_min_image (fun x => (ideal x).card) hM_ne
  have hm : m ∈ transMonoid A := (hM_iff m).mp hmM
  have hmin_m : InMinIdeal A m := by
    refine ⟨hm, fun n hn => ?_⟩
    have hmn : relComp m n ∈ transMonoid A := transMonoid_mul_mem A hm hn
    have hsub_m : ideal (relComp m n) ⊆ ideal m :=
      hideal_sub m (relComp m n) (Finset.mem_filter.mpr ⟨(hM_iff _).mpr hmn,
        _, transMonoid_one_mem A, n, hn, by rw [relComp_eq_left]⟩)
    have hcard_eq : (ideal (relComp m n)).card = (ideal m).card :=
      le_antisymm (Finset.card_le_card hsub_m) (hm_min _ ((hM_iff _).mpr hmn))
    have heq_m : ideal (relComp m n) = ideal m :=
      Finset.eq_of_subset_of_card_le hsub_m (le_of_eq hcard_eq.symm)
    have hmem_mn : m ∈ ideal (relComp m n) := heq_m ▸ hmem_ideal_self m hm
    simp only [ideal, Finset.mem_filter] at hmem_mn
    obtain ⟨_, x, hx, y, hy, hxy⟩ := hmem_mn
    exact ⟨relComp x m, transMonoid_mul_mem A hx hm, y, hy, by simpa [relComp_assoc] using hxy⟩
  let pow (k : ℕ) : Q → Q → Prop := Nat.rec (· = ·) (fun _ r => relComp r m) k
  have hpow_mem : ∀ k, pow k ∈ transMonoid A := fun k => by
    induction k with
    | zero => exact transMonoid_one_mem A
    | succ k ih => exact transMonoid_mul_mem A ih hm
  have hpow_add : ∀ a b, pow (a + b) = relComp (pow a) (pow b) := fun a b => by
    induction b with
    | zero => simp [pow, relComp_eq_right]
    | succ b ih =>
      show relComp (pow (a + b)) m = relComp (pow a) (relComp (pow b) m)
      rw [ih, relComp_assoc]
  have hpow_not_inj : ¬ Function.Injective (fun k : ℕ => pow (k + 1)) := fun hinj => by
    have : Fintype (transMonoid A) := (transMonoid_finite A).fintype
    exact not_injective_infinite_finite (fun k : ℕ => (⟨pow (k + 1), hpow_mem (k + 1)⟩ : transMonoid A))
      (fun a b h => hinj (congrArg Subtype.val h))
  unfold Function.Injective at hpow_not_inj
  push Not at hpow_not_inj
  obtain ⟨i, j, hij, hne_ij⟩ := hpow_not_inj
  have hex_rep : ∃ s p : ℕ, 0 < s ∧ 0 < p ∧ pow (s + p) = pow s := by
    rcases lt_or_gt_of_ne hne_ij with h | h
    · exact ⟨i + 1, j - i, by omega, by omega, by rw [show i + 1 + (j - i) = j + 1 by omega, hij]⟩
    · exact ⟨j + 1, i - j, by omega, by omega, by rw [show j + 1 + (i - j) = i + 1 by omega, hij.symm]⟩
  obtain ⟨s, p, hs, hp, hrep⟩ := hex_rep
  have hrep_ge : ∀ t ≥ s, pow (t + p) = pow t := fun t ht => by
    rw [show t + p = (s + p) + (t - s) by omega, hpow_add, hrep, ← hpow_add,
      show s + (t - s) = t by omega]
  have hrep_mul : ∀ t ≥ s, ∀ r : ℕ, pow (t + r * p) = pow t := fun t ht r => by
    induction r with
    | zero => simp
    | succ r ih => rw [show t + (r + 1) * p = (t + r * p) + p by ring, hrep_ge _ (by omega), ih]
  let e_exp := s * p
  have he_ge : s ≤ e_exp := Nat.le_mul_of_pos_right s hp
  have he_pos : 0 < e_exp := Nat.mul_pos hs hp
  let f := pow e_exp
  have hf_mem : f ∈ transMonoid A := hpow_mem e_exp
  have hf_idem : relComp f f = f := by
    show relComp (pow (s * p)) (pow (s * p)) = pow (s * p)
    rw [← hpow_add, hrep_mul (s * p) he_ge s]
  have hf_min : InMinIdeal A f := ⟨hf_mem, fun n hn => by
    obtain ⟨x, hx, y, hy, hxy⟩ := hmin_m.2 n hn
    refine ⟨relComp (pow (e_exp - 1)) x, transMonoid_mul_mem A (hpow_mem _) hx, y, hy, ?_⟩
    calc relComp (relComp (pow (e_exp - 1)) x) (relComp n y)
        = relComp (pow (e_exp - 1)) (relComp x (relComp n y)) := by rw [relComp_assoc]
      _ = relComp (pow (e_exp - 1)) m := by rw [hxy]
      _ = pow ((e_exp - 1) + 1) := rfl
      _ = f := by rw [show e_exp - 1 + 1 = e_exp by omega]⟩
  exact ⟨f, ⟨hf_mem, hf_idem⟩, hf_min⟩

/-- The 0–1 matrix of a binary relation on a finite type `Q` over `ℚ`. -/
private noncomputable def relMat {Q : Type*} (R : Q → Q → Prop) : Matrix Q Q ℚ := by
  classical
  exact fun q r => if R q r then 1 else 0

private theorem relMat_eq_one_iff {Q : Type*} (R : Q → Q → Prop) (q r : Q) :
    relMat R q r = 1 ↔ R q r := by
  classical
  simp [relMat]

private theorem relMat_eq_zero_iff {Q : Type*} (R : Q → Q → Prop) (q r : Q) :
    relMat R q r = 0 ↔ ¬ R q r := by
  classical
  simp [relMat]

private theorem relMat_inj {Q : Type*} {R S : Q → Q → Prop} (h : relMat R = relMat S) : R = S := by
  funext q r; apply propext
  have := congrFun (congrFun h q) r
  rw [← relMat_eq_one_iff R q r, ← relMat_eq_one_iff S q r, this]

private theorem relMat_mul_of_unamb {α Q : Type*} [Fintype Q] (A : LetterAutomaton α Q)
    (huniq : IsUnambiguous A) {R S : Q → Q → Prop}
    (hR : R ∈ transMonoid A) (hS : S ∈ transMonoid A) :
    relMat (relComp R S) = relMat R * relMat S := by
  classical
  obtain ⟨u, rfl⟩ := hR
  obtain ⟨v, rfl⟩ := hS
  ext q r
  simp only [relMat, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  by_cases h : relComp (wordRel A u) (wordRel A v) q r
  · obtain ⟨s₀, hs₀, ht₀⟩ := h
    have hrel : relComp (wordRel A u) (wordRel A v) q r := ⟨s₀, hs₀, ht₀⟩
    simp only [hrel, ite_true]
    rw [Finset.sum_eq_single s₀]
    · simp [hs₀, ht₀]
    · intro s _ hs_ne
      by_cases h1 : wordRel A u q s
      · by_cases h2 : wordRel A v s r
        · exact absurd (huniq u v q s s₀ r h1 h2 hs₀ ht₀) hs_ne
        · simp [h2]
      · simp [h1]
    · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro s _
    by_cases h1 : wordRel A u q s
    · by_cases h2 : wordRel A v s r
      · exact absurd ⟨s, h1, h2⟩ h
      · simp [h2]
    · simp [h1]

/-- For an unambiguous finite automaton and a minimal-ideal idempotent `f`, every `m ∈ M`
has a two-sided inverse in `fMf`, and `fMf` induces a permutation group on `FixPts f`. -/
theorem minIdealIdempotent_fMf_group {α Q : Type*} [Finite Q]
    (A : LetterAutomaton α Q) {f : Q → Q → Prop}
    (hf : IsMinIdealIdempotent A f)
    (huniq : IsUnambiguous A) :
    (∀ m ∈ transMonoid A,
      ∃ g : Equiv.Perm (FixPts f), InducesFixPerm f m g) ∧
    (∀ g ∈ localPermSet A f, g⁻¹ ∈ localPermSet A f) ∧
    (∀ g₁ ∈ localPermSet A f, ∀ g₂ ∈ localPermSet A f, g₁ * g₂ ∈ localPermSet A f) ∧
    ((1 : Equiv.Perm (FixPts f)) ∈ localPermSet A f) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hfM : f ∈ transMonoid A := hf.1.1
  have hff : relComp f f = f := hf.1.2
  have hMf_sq : relMat f * relMat f = relMat f := by
    rw [← relMat_mul_of_unamb A huniq hfM hfM, hff]
  -- On `FixPts f`, `f x y ↔ x = y`.
  have hf_diag : ∀ x y : Q, f x x → f y y → f x y → x = y := by
    intro x y hx hy hxy
    by_contra hne
    have hsum : (relMat f * relMat f) x y = 1 := by rw [hMf_sq, relMat_eq_one_iff]; exact hxy
    have hge2 : (2 : ℚ) ≤ (relMat f * relMat f) x y := by
      rw [Matrix.mul_apply]
      have hpair : ({x, y} : Finset Q) ⊆ Finset.univ := Finset.subset_univ _
      have hnn : ∀ s : Q, 0 ≤ relMat f x s * relMat f s y := fun s => by
        dsimp [relMat]; split_ifs <;> norm_num
      calc (2 : ℚ)
          = relMat f x x * relMat f x y + relMat f x y * relMat f y y := by
              rw [(relMat_eq_one_iff f x x).mpr hx, (relMat_eq_one_iff f x y).mpr hxy,
                (relMat_eq_one_iff f y y).mpr hy]; norm_num
        _ = ∑ s ∈ ({x, y} : Finset Q), relMat f x s * relMat f s y := by
              rw [Finset.sum_pair hne]
        _ ≤ ∑ s : Q, relMat f x s * relMat f s y :=
              Finset.sum_le_univ_sum_of_nonneg hnn
    linarith
  -- Every `z = f ∘ m ∘ f` has a two-sided inverse `w' = f ∘ w ∘ f` in `fMf`.
  have hinv_rel : ∀ m ∈ transMonoid A,
      let z := relComp f (relComp m f)
      ∃ w ∈ transMonoid A,
        relComp z (relComp f (relComp w f)) = f ∧
        relComp (relComp f (relComp w f)) z = f := by
    intro m hm z
    have hzM : z ∈ transMonoid A := transMonoid_mul_mem A hfM (transMonoid_mul_mem A hm hfM)
    have hfz : relComp f z = z := by
      show relComp f (relComp f (relComp m f)) = relComp f (relComp m f)
      rw [← relComp_assoc, hff]
    have hzf : relComp z f = z := by
      show relComp (relComp f (relComp m f)) f = relComp f (relComp m f)
      simp only [relComp_assoc, hff]
    let pow (k : ℕ) : Q → Q → Prop := Nat.rec f (fun _ r => relComp r z) k
    have hpow_mem : ∀ k, pow k ∈ transMonoid A := fun k => by
      induction k with
      | zero => exact hfM
      | succ k ih => exact transMonoid_mul_mem A ih hzM
    have hpow_f_left : ∀ k, relComp f (pow k) = pow k := fun k => by
      induction k with
      | zero => exact hff
      | succ k ih => show relComp f (relComp (pow k) z) = relComp (pow k) z; rw [← relComp_assoc, ih]
    have hpow_f_right : ∀ k, relComp (pow k) f = pow k := fun k => by
      induction k with
      | zero => exact hff
      | succ k _ => show relComp (relComp (pow k) z) f = relComp (pow k) z; rw [relComp_assoc, hzf]
    have hpow_add : ∀ a b, pow (a + b) = relComp (pow a) (pow b) := fun a b => by
      induction b with
      | zero => simp [pow, hpow_f_right]
      | succ b ih =>
        show relComp (pow (a + b)) z = relComp (pow a) (relComp (pow b) z)
        rw [ih, relComp_assoc]
    have hpow_comm : ∀ a, relComp (pow a) z = relComp z (pow a) := fun a => by
      induction a with
      | zero => show relComp f z = relComp z f; rw [hfz, hzf]
      | succ a ih =>
        show relComp (relComp (pow a) z) z = relComp z (relComp (pow a) z)
        rw [ih, relComp_assoc, ← ih]
    have hnot_inj : ¬ Function.Injective (fun k : ℕ => pow (k + 1)) := fun hinj => by
      have : Fintype (transMonoid A) := (transMonoid_finite A).fintype
      exact not_injective_infinite_finite (fun k : ℕ => (⟨pow (k + 1), hpow_mem (k + 1)⟩ : transMonoid A))
        (fun a b h => hinj (congrArg Subtype.val h))
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij, hne_ij⟩ := hnot_inj
    have hex_rep : ∃ s p : ℕ, 0 < s ∧ 0 < p ∧ pow (s + p) = pow s := by
      rcases lt_or_gt_of_ne hne_ij with h | h
      · exact ⟨i + 1, j - i, by omega, by omega, by rw [show i + 1 + (j - i) = j + 1 by omega, hij]⟩
      · exact ⟨j + 1, i - j, by omega, by omega, by rw [show j + 1 + (i - j) = i + 1 by omega, hij.symm]⟩
    obtain ⟨s, p, hs, hp, hrep⟩ := hex_rep
    have hrep_ge : ∀ t ≥ s, pow (t + p) = pow t := fun t ht => by
      rw [show t + p = (s + p) + (t - s) by omega, hpow_add, hrep, ← hpow_add,
        show s + (t - s) = t by omega]
    have hrep_mul : ∀ t ≥ s, ∀ r : ℕ, pow (t + r * p) = pow t := fun t ht r => by
      induction r with
      | zero => simp
      | succ r ih => rw [show t + (r + 1) * p = (t + r * p) + p by ring, hrep_ge _ (by omega), ih]
    let k := s * p
    have hk_pos : 0 < k := Nat.mul_pos hs hp
    have hk_ge : s ≤ k := Nat.le_mul_of_pos_right s hp
    let h := pow k
    have hhM : h ∈ transMonoid A := hpow_mem k
    have hh_idem : relComp h h = h := by
      show relComp (pow (s * p)) (pow (s * p)) = pow (s * p)
      rw [← hpow_add, hrep_mul (s * p) hk_ge s]
    have hfh : relComp f h = h := hpow_f_left k
    have hhf : relComp h f = h := hpow_f_right k
    -- Key linear-algebra step: `h = f`!
    obtain ⟨x, hx, y, hy, hxy⟩ := hf.2.2 h hhM
    have hrange_le : LinearMap.range (Matrix.mulVecLin (relMat h)) ≤
        LinearMap.range (Matrix.mulVecLin (relMat f)) := by
      rintro _ ⟨v, rfl⟩
      refine ⟨Matrix.mulVecLin (relMat h) v, ?_⟩
      change (Matrix.mulVecLin (relMat f) ∘ₗ Matrix.mulVecLin (relMat h)) v = Matrix.mulVecLin (relMat h) v
      rw [← Matrix.mulVecLin_mul, ← relMat_mul_of_unamb A huniq hfM hhM, hfh]
    have hfinrank_le : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (relMat f))) ≤
        Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (relMat h))) := by
      have hfac : Matrix.mulVecLin (relMat f) =
          Matrix.mulVecLin (relMat x) ∘ₗ (Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat y)) := by
        rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
          ← relMat_mul_of_unamb A huniq hhM hy,
          ← relMat_mul_of_unamb A huniq hx (transMonoid_mul_mem A hhM hy), hxy]
      rw [hfac]
      calc Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (relMat x) ∘ₗ (Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat y))))
          = Module.finrank ℚ (Submodule.map (Matrix.mulVecLin (relMat x)) (LinearMap.range (Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat y)))) := by
            rw [LinearMap.range_comp]
        _ ≤ Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat y))) :=
            Submodule.finrank_map_le _ _
        _ ≤ Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (relMat h))) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have hrange_eq : LinearMap.range (Matrix.mulVecLin (relMat h)) =
        LinearMap.range (Matrix.mulVecLin (relMat f)) :=
      Submodule.eq_of_le_of_finrank_le hrange_le hfinrank_le
    have hlin_eq : Matrix.mulVecLin (relMat f) = Matrix.mulVecLin (relMat h) := by
      have hcomp_fh : Matrix.mulVecLin (relMat f) ∘ₗ Matrix.mulVecLin (relMat f) =
          Matrix.mulVecLin (relMat f) := by
        rw [← Matrix.mulVecLin_mul, hMf_sq]
      have hcomp_hh : Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat h) =
          Matrix.mulVecLin (relMat h) := by
        rw [← Matrix.mulVecLin_mul, ← relMat_mul_of_unamb A huniq hhM hhM, hh_idem]
      have hcomp_hf : Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat f) =
          Matrix.mulVecLin (relMat h) := by
        rw [← Matrix.mulVecLin_mul, ← relMat_mul_of_unamb A huniq hhM hfM, hhf]
      have hidem_f : IsIdempotentElem (Matrix.mulVecLin (relMat f)) := hcomp_fh
      have hidem_h : IsIdempotentElem (Matrix.mulVecLin (relMat h)) := hcomp_hh
      have hker_le : LinearMap.ker (Matrix.mulVecLin (relMat f)) ≤
          LinearMap.ker (Matrix.mulVecLin (relMat h)) := by
        intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        calc Matrix.mulVecLin (relMat h) v
            = (Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat f)) v := by rw [hcomp_hf]
          _ = Matrix.mulVecLin (relMat h) (Matrix.mulVecLin (relMat f) v) := rfl
          _ = 0 := by rw [hv, map_zero]
      apply LinearMap.ext
      intro v
      have hsplit : Matrix.mulVecLin (relMat f) v ∈ LinearMap.range (Matrix.mulVecLin (relMat h)) :=
        hrange_eq ▸ ⟨v, rfl⟩
      have hdiff_ker : v - Matrix.mulVecLin (relMat f) v ∈ LinearMap.ker (Matrix.mulVecLin (relMat f)) := by
        rw [LinearMap.mem_ker, map_sub]
        have := congrArg (fun L : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) => L v) hcomp_fh
        exact sub_eq_zero.mpr this.symm
      have h1 : Matrix.mulVecLin (relMat h) (v - Matrix.mulVecLin (relMat f) v) = 0 := hker_le hdiff_ker
      rw [map_sub, sub_eq_zero] at h1
      obtain ⟨u, hu⟩ := hsplit
      have h2 : Matrix.mulVecLin (relMat h) (Matrix.mulVecLin (relMat f) v) =
          Matrix.mulVecLin (relMat f) v := by
        rw [← hu]
        have := congrArg (fun L : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) => L u) hcomp_hh
        exact this
      rw [← h2, ← h1]
    have hmat_eq : relMat f = relMat h := by
      ext i j
      have := congrFun (congrArg (fun L : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) => L (Pi.single j 1)) hlin_eq) i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hhf_eq : h = f := relMat_inj hmat_eq.symm
    let w := pow (k - 1)
    have hw_eq : relComp f (relComp w f) = w := by rw [hpow_f_right, hpow_f_left]
    refine ⟨w, hpow_mem (k - 1), ?_, ?_⟩
    · rw [hw_eq, ← hpow_comm (k - 1)]
      show pow ((k - 1) + 1) = f
      rw [show k - 1 + 1 = k by omega]; exact hhf_eq
    · rw [hw_eq]
      show pow ((k - 1) + 1) = f
      rw [show k - 1 + 1 = k by omega]; exact hhf_eq
  -- Now construct the permutation induced by any `m ∈ M` from `z w' = f = w' z`!
  have hperm_of_inv : ∀ (m : Q → Q → Prop) (hm : m ∈ transMonoid A),
      ∃ g : Equiv.Perm (FixPts f), InducesFixPerm f m g := by
    intro m hm
    obtain ⟨w, hw, hzw, hwz⟩ := hinv_rel m hm
    let z := relComp f (relComp m f)
    let w' := relComp f (relComp w f)
    have hzM' : z ∈ transMonoid A := transMonoid_mul_mem A hfM (transMonoid_mul_mem A hm hfM)
    have hw'M : w' ∈ transMonoid A := transMonoid_mul_mem A hfM (transMonoid_mul_mem A hw hfM)
    have hzw_iff : ∀ a b : Q, relComp z w' a b ↔ f a b := fun a b => by rw [hzw]
    have hwz_iff : ∀ a b : Q, relComp w' z a b ↔ f a b := fun a b => by rw [hwz]
    have hfun_ex : ∀ x : FixPts f, ∃ y : FixPts f, z x.1 y.1 ∧ w' y.1 x.1 := fun x => by
      obtain ⟨y, hyz, hyw⟩ := (hzw_iff x.1 x.1).mpr x.2
      exact ⟨⟨y, (hwz_iff y y).mp ⟨x.1, hyw, hyz⟩⟩, hyz, hyw⟩
    have hfun_uniq : ∀ (x y₁ y₂ : FixPts f), z x.1 y₁.1 → z x.1 y₂.1 → y₁ = y₂ := by
      intro x y₁ y₂ h1 h2
      obtain ⟨t, ht1, ht2⟩ := (hwz_iff y₂.1 y₂.1).mpr y₂.2
      have ht_fix : f t t := (hzw_iff t t).mp ⟨y₂.1, ht2, ht1⟩
      have hxt : f x.1 t := (hzw_iff x.1 t).mp ⟨y₂.1, h2, ht1⟩
      have htx : x.1 = t := hf_diag x.1 t x.2 ht_fix hxt
      have ht1' : w' y₂.1 x.1 := by rw [htx]; exact ht1
      obtain ⟨u, hu⟩ := hzM'
      obtain ⟨v, hv⟩ := hw'M
      have h1' : w' y₁.1 x.1 := by
        obtain ⟨t₁, hs1, hs2⟩ := (hwz_iff y₁.1 y₁.1).mpr y₁.2
        have ht₁_fix : f t₁ t₁ := (hzw_iff t₁ t₁).mp ⟨y₁.1, hs2, hs1⟩
        have hxt₁ : f x.1 t₁ := (hzw_iff x.1 t₁).mp ⟨y₁.1, h1, hs1⟩
        have htx₁ : x.1 = t₁ := hf_diag x.1 t₁ x.2 ht₁_fix hxt₁
        exact htx₁ ▸ hs1
      exact Subtype.ext (huniq u v x.1 y₁.1 y₂.1 x.1 (hu ▸ h1) (hv ▸ h1') (hu ▸ h2) (hv ▸ ht1'))
    let fwd : FixPts f → FixPts f := fun x => Classical.choose (hfun_ex x)
    have hfwd : ∀ x : FixPts f, z x.1 (fwd x).1 ∧ w' (fwd x).1 x.1 :=
      fun x => Classical.choose_spec (hfun_ex x)
    have hinv_ex : ∀ y : FixPts f, ∃ x : FixPts f, w' y.1 x.1 ∧ z x.1 y.1 := fun y => by
      obtain ⟨x, hxw, hxz⟩ := (hwz_iff y.1 y.1).mpr y.2
      exact ⟨⟨x, (hzw_iff x x).mp ⟨y.1, hxz, hxw⟩⟩, hxw, hxz⟩
    let bwd : FixPts f → FixPts f := fun y => Classical.choose (hinv_ex y)
    have hbwd : ∀ y : FixPts f, w' y.1 (bwd y).1 ∧ z (bwd y).1 y.1 :=
      fun y => Classical.choose_spec (hinv_ex y)
    refine ⟨⟨fwd, bwd, fun x => ?_, fun y => ?_⟩, fun x y => ?_⟩
    · have : f (bwd (fwd x)).1 x.1 := (hzw_iff _ _).mp ⟨(fwd x).1, (hbwd (fwd x)).2, (hfwd x).2⟩
      exact Subtype.ext (hf_diag _ _ (bwd (fwd x)).2 x.2 this)
    · exact hfun_uniq (bwd y) (fwd (bwd y)) y (hfwd (bwd y)).1 (hbwd y).2
    · constructor
      · intro hxy; exact (hfun_uniq x y (fwd x) hxy (hfwd x).1).symm
      · intro hxy; rw [← hxy]; exact (hfwd x).1
  refine ⟨hperm_of_inv, ?_, ?_, ?_⟩
  · rintro g ⟨m, hm, hg⟩
    obtain ⟨w, hw, hzw, hwz⟩ := hinv_rel m hm
    have hzw_iff : ∀ a b : Q, relComp (relComp f (relComp m f)) (relComp f (relComp w f)) a b ↔ f a b :=
      fun a b => by rw [hzw]
    have hwz_iff : ∀ a b : Q, relComp (relComp f (relComp w f)) (relComp f (relComp m f)) a b ↔ f a b :=
      fun a b => by rw [hwz]
    refine ⟨w, hw, fun x y => ?_⟩
    constructor
    · intro hxy
      apply g.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      have hgy : relComp f (relComp m f) y.1 (g y).1 := (hg y (g y)).mpr rfl
      have hfx : f x.1 (g y).1 := (hwz_iff x.1 (g y).1).mp ⟨y.1, hxy, hgy⟩
      exact Subtype.ext (hf_diag x.1 (g y).1 x.2 (g y).2 hfx)
    · intro hxy
      have hgx : g y = x := by rw [← hxy, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      obtain ⟨y', hy1, hy2⟩ := (hwz_iff x.1 x.1).mpr x.2
      have hy'_fix : f y' y' := (hzw_iff y' y').mp ⟨x.1, hy2, hy1⟩
      have heq : y' = y.1 := by
        have := (hg ⟨y', hy'_fix⟩ x).mp hy2
        exact congrArg Subtype.val (g.injective (this.trans hgx.symm))
      exact heq ▸ hy1
  · rintro g₁ ⟨m₁, hm₁, hg₁⟩ g₂ ⟨m₂, hm₂, hg₂⟩
    have hm12 : relComp m₂ (relComp f m₁) ∈ transMonoid A :=
      transMonoid_mul_mem A hm₂ (transMonoid_mul_mem A hfM hm₁)
    refine ⟨relComp m₂ (relComp f m₁), hm12, fun x y => ?_⟩
    obtain ⟨g, hg⟩ := hperm_of_inv (relComp m₂ (relComp f m₁)) hm12
    have hcomp_for : ∀ z : FixPts f,
        relComp f (relComp (relComp m₂ (relComp f m₁)) f) z.1 (g₁ (g₂ z)).1 := fun z => by
      obtain ⟨s₂, hs₂, t₂, ht₂, hf₂⟩ := (hg₂ z (g₂ z)).mpr rfl
      obtain ⟨s₁, hs₁, t₁, ht₁, hf₁⟩ := (hg₁ (g₂ z) (g₁ (g₂ z))).mpr rfl
      have hf_mid : f t₂ s₁ := by rw [← hff]; exact ⟨(g₂ z).1, hf₂, hs₁⟩
      exact ⟨s₂, hs₂, t₁, ⟨t₂, ht₂, s₁, hf_mid, ht₁⟩, hf₁⟩
    have heq : g = g₁ * g₂ := Equiv.ext fun z => (hg z (g₁ (g₂ z))).mp (hcomp_for z)
    exact heq ▸ hg x y
  · refine ⟨f, hfM, fun x y => ?_⟩
    rw [show relComp f (relComp f f) = f by rw [hff, hff]]
    constructor
    · intro hxy; exact Subtype.ext (hf_diag x.1 y.1 x.2 y.2 hxy)
    · intro hxy; rw [show x = y from hxy]; exact y.2

/-- In a finite unambiguous automaton, any two minimal-ideal idempotents yield
permutationally isomorphic local groups on their fixed points. -/
theorem permGroupIso_of_minIdealIdempotents {α Q : Type*} [Finite Q]
    (A : LetterAutomaton α Q) {f₁ f₂ : Q → Q → Prop}
    (hf₁ : IsMinIdealIdempotent A f₁) (hf₂ : IsMinIdealIdempotent A f₂)
    (huniq : IsUnambiguous A) :
    ∃ e : FixPts f₁ ≃ FixPts f₂,
      ∀ g : Equiv.Perm (FixPts f₁),
        e.permCongr g ∈ localPermSet A f₂ ↔ g ∈ localPermSet A f₁ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hf₁M := hf₁.1.1; have hf₁_idem := hf₁.1.2
  have hf₂M := hf₂.1.1; have hf₂_idem := hf₂.1.2
  have hf_diag : ∀ (f : Q → Q → Prop), f ∈ transMonoid A → relComp f f = f →
      ∀ x y : Q, f x x → f y y → f x y → x = y := fun f hfM hff x y hx hy hxy => by
    by_contra hne
    have hMf_sq : relMat f * relMat f = relMat f := by
      rw [← relMat_mul_of_unamb A huniq hfM hfM, hff]
    have hsum : (relMat f * relMat f) x y = 1 := by rw [hMf_sq, relMat_eq_one_iff]; exact hxy
    have hge2 : (2 : ℚ) ≤ (relMat f * relMat f) x y := by
      rw [Matrix.mul_apply]
      have hnn : ∀ s : Q, 0 ≤ relMat f x s * relMat f s y := fun s => by
        dsimp [relMat]; split_ifs <;> norm_num
      calc (2 : ℚ)
          = relMat f x x * relMat f x y + relMat f x y * relMat f y y := by
              rw [(relMat_eq_one_iff f x x).mpr hx, (relMat_eq_one_iff f x y).mpr hxy,
                (relMat_eq_one_iff f y y).mpr hy]; norm_num
        _ = ∑ s ∈ ({x, y} : Finset Q), relMat f x s * relMat f s y := by rw [Finset.sum_pair hne]
        _ ≤ ∑ s : Q, relMat f x s * relMat f s y := Finset.sum_le_univ_sum_of_nonneg hnn
    linarith
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hf₁.2.2 f₂ hf₂M
  let p : Q → Q → Prop := relComp f₁ (relComp x₀ f₂)
  let q : Q → Q → Prop := relComp f₂ (relComp y₀ f₁)
  have hpM : p ∈ transMonoid A := transMonoid_mul_mem A hf₁M (transMonoid_mul_mem A hx₀ hf₂M)
  have hqM : q ∈ transMonoid A := transMonoid_mul_mem A hf₂M (transMonoid_mul_mem A hy₀ hf₁M)
  have hpq : relComp p q = f₁ := by
    calc relComp p q
        = relComp f₁ (relComp x₀ (relComp (relComp f₂ f₂) (relComp y₀ f₁))) := by
            simp only [p, q, relComp_assoc]
      _ = relComp f₁ (relComp (relComp x₀ (relComp f₂ y₀)) f₁) := by
            rw [hf₂_idem]; simp only [relComp_assoc]
      _ = relComp f₁ (relComp f₁ f₁) := by rw [hxy₀]
      _ = f₁ := by rw [hf₁_idem, hf₁_idem]
  let h : Q → Q → Prop := relComp q p
  have hhM : h ∈ transMonoid A := transMonoid_mul_mem A hqM hpM
  have hh_idem : relComp h h = h := by
    calc relComp (relComp q p) (relComp q p)
        = relComp q (relComp (relComp p q) p) := by simp only [relComp_assoc]
      _ = relComp q (relComp f₁ p) := by rw [hpq]
      _ = relComp q p := by simp only [p, ← relComp_assoc, hf₁_idem]
  have hf₂h : relComp f₂ h = h := by
    simp only [h, q, relComp_assoc, ← relComp_assoc f₂ f₂, hf₂_idem]
  have hhf₂ : relComp h f₂ = h := by
    simp only [h, p, relComp_assoc, hf₂_idem]
  have hqp : h = f₂ := by
    have hf₂_sq : relMat f₂ * relMat f₂ = relMat f₂ := by
      rw [← relMat_mul_of_unamb A huniq hf₂M hf₂M, hf₂_idem]
    have hrange_le : LinearMap.range (Matrix.mulVecLin (relMat h)) ≤
        LinearMap.range (Matrix.mulVecLin (relMat f₂)) := by
      rintro _ ⟨v, rfl⟩
      refine ⟨Matrix.mulVecLin (relMat h) v, ?_⟩
      change (Matrix.mulVecLin (relMat f₂) ∘ₗ Matrix.mulVecLin (relMat h)) v = _
      rw [← Matrix.mulVecLin_mul, ← relMat_mul_of_unamb A huniq hf₂M hhM, hf₂h]
    obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := hf₂.2.2 f₁ hf₁M
    have hfac_h : relComp (relComp x₁ p) (relComp h (relComp q y₁)) = f₂ := by
      calc relComp (relComp x₁ p) (relComp (relComp q p) (relComp q y₁))
          = relComp x₁ (relComp (relComp p q) (relComp (relComp p q) y₁)) := by
              simp only [relComp_assoc]
        _ = relComp x₁ (relComp f₁ (relComp f₁ y₁)) := by rw [hpq]
        _ = relComp x₁ (relComp f₁ y₁) := by rw [← relComp_assoc f₁ f₁, hf₁_idem]
        _ = f₂ := hxy₁
    have hfinrank_le : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (relMat f₂))) ≤
        Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin (relMat h))) := by
      have hfac : Matrix.mulVecLin (relMat f₂) =
          Matrix.mulVecLin (relMat (relComp x₁ p)) ∘ₗ
          (Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat (relComp q y₁))) := by
        rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,
          ← relMat_mul_of_unamb A huniq hhM (transMonoid_mul_mem A hqM hy₁),
          ← relMat_mul_of_unamb A huniq (transMonoid_mul_mem A hx₁ hpM)
            (transMonoid_mul_mem A hhM (transMonoid_mul_mem A hqM hy₁)), hfac_h]
      rw [hfac, LinearMap.range_comp]
      exact (Submodule.finrank_map_le _ _).trans
        (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
    have hrange_eq := Submodule.eq_of_le_of_finrank_le hrange_le hfinrank_le
    have hcomp_hh : Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat h) =
        Matrix.mulVecLin (relMat h) := by
      rw [← Matrix.mulVecLin_mul, ← relMat_mul_of_unamb A huniq hhM hhM, hh_idem]
    have hcomp_hf : Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat f₂) =
        Matrix.mulVecLin (relMat h) := by
      rw [← Matrix.mulVecLin_mul, ← relMat_mul_of_unamb A huniq hhM hf₂M, hhf₂]
    have hcomp_ff : Matrix.mulVecLin (relMat f₂) ∘ₗ Matrix.mulVecLin (relMat f₂) =
        Matrix.mulVecLin (relMat f₂) := by
      rw [← Matrix.mulVecLin_mul, hf₂_sq]
    have hlin_eq : Matrix.mulVecLin (relMat f₂) = Matrix.mulVecLin (relMat h) := by
      apply LinearMap.ext; intro v
      have hdiff_ker : v - Matrix.mulVecLin (relMat f₂) v ∈ LinearMap.ker (Matrix.mulVecLin (relMat f₂)) := by
        rw [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr (congrArg (fun L : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) => L v) hcomp_ff).symm
      have h1 : Matrix.mulVecLin (relMat h) (v - Matrix.mulVecLin (relMat f₂) v) = 0 := by
        calc Matrix.mulVecLin (relMat h) (v - Matrix.mulVecLin (relMat f₂) v)
            = (Matrix.mulVecLin (relMat h) ∘ₗ Matrix.mulVecLin (relMat f₂))
                (v - Matrix.mulVecLin (relMat f₂) v) := by rw [hcomp_hf]
          _ = Matrix.mulVecLin (relMat h) (Matrix.mulVecLin (relMat f₂) (v - Matrix.mulVecLin (relMat f₂) v)) := rfl
          _ = 0 := by rw [LinearMap.mem_ker.mp hdiff_ker, map_zero]
      rw [map_sub, sub_eq_zero] at h1
      have hmem_h : Matrix.mulVecLin (relMat f₂) v ∈ LinearMap.range (Matrix.mulVecLin (relMat h)) := by
        rw [hrange_eq]; exact ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := hmem_h
      have h2 : Matrix.mulVecLin (relMat h) (Matrix.mulVecLin (relMat f₂) v) =
          Matrix.mulVecLin (relMat f₂) v := by
        rw [← hu]; exact congrArg (fun L : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) => L u) hcomp_hh
      rw [← h2, ← h1]
    have hmat_eq : relMat f₂ = relMat h := by
      ext i j
      have := congrFun (congrArg (fun L : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) => L (Pi.single j 1)) hlin_eq) i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
    exact relMat_inj hmat_eq.symm
  -- Now `p ∘ q = f₁` and `q ∘ p = f₂` give a bijection `e : FixPts f₁ ≃ FixPts f₂`!
  have hpq_iff : ∀ a b, relComp p q a b ↔ f₁ a b := fun a b => by rw [hpq]
  have hqp_iff : ∀ a b, relComp q p a b ↔ f₂ a b := fun a b => by rw [show relComp q p = h from rfl, hqp]
  have hfwd_ex : ∀ x : FixPts f₁, ∃ y : FixPts f₂, p x.1 y.1 ∧ q y.1 x.1 := fun x => by
    obtain ⟨y, hy1, hy2⟩ := (hpq_iff x.1 x.1).mpr x.2
    exact ⟨⟨y, (hqp_iff y y).mp ⟨x.1, hy2, hy1⟩⟩, hy1, hy2⟩
  have hbwd_ex : ∀ y : FixPts f₂, ∃ x : FixPts f₁, q y.1 x.1 ∧ p x.1 y.1 := fun y => by
    obtain ⟨x, hx1, hx2⟩ := (hqp_iff y.1 y.1).mpr y.2
    exact ⟨⟨x, (hpq_iff x x).mp ⟨y.1, hx2, hx1⟩⟩, hx1, hx2⟩
  let fwd : FixPts f₁ → FixPts f₂ := fun x => Classical.choose (hfwd_ex x)
  let bwd : FixPts f₂ → FixPts f₁ := fun y => Classical.choose (hbwd_ex y)
  have hfwd : ∀ x : FixPts f₁, p x.1 (fwd x).1 ∧ q (fwd x).1 x.1 := fun x => Classical.choose_spec (hfwd_ex x)
  have hbwd : ∀ y : FixPts f₂, q y.1 (bwd y).1 ∧ p (bwd y).1 y.1 := fun y => Classical.choose_spec (hbwd_ex y)
  have hf₁d := hf_diag f₁ hf₁M hf₁_idem
  have hf₂d := hf_diag f₂ hf₂M hf₂_idem
  let e : FixPts f₁ ≃ FixPts f₂ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => Subtype.ext (hf₁d _ _ (bwd (fwd x)).2 x.2
        ((hpq_iff _ _).mp ⟨(fwd x).1, (hbwd (fwd x)).2, (hfwd x).2⟩))
      right_inv := fun y => Subtype.ext (hf₂d _ _ (fwd (bwd y)).2 y.2
        ((hqp_iff _ _).mp ⟨(bwd y).1, (hfwd (bwd y)).2, (hbwd y).2⟩)) }
  have hp_iff : ∀ (x : FixPts f₁) (y : FixPts f₂), p x.1 y.1 ↔ e x = y := fun x y => by
    constructor
    · intro hxy
      have h2 : f₂ (e x).1 y.1 := (hqp_iff _ _).mp ⟨x.1, (hfwd x).2, hxy⟩
      exact Subtype.ext (hf₂d _ _ (e x).2 y.2 h2)
    · intro hxy; subst hxy; exact (hfwd x).1
  have hq_iff : ∀ (y : FixPts f₂) (x : FixPts f₁), q y.1 x.1 ↔ e.symm y = x := fun y x => by
    constructor
    · intro hyx
      have h1 : f₁ (e.symm y).1 x.1 := (hpq_iff _ _).mp ⟨y.1, (hbwd y).2, hyx⟩
      exact Subtype.ext (hf₁d _ _ (e.symm y).2 x.2 h1)
    · intro hyx; subst hyx; exact (hbwd y).1
  have hgroup₁ := (minIdealIdempotent_fMf_group A hf₁ huniq).1
  have hgroup₂ := (minIdealIdempotent_fMf_group A hf₂ huniq).1
  have hf₁p : relComp f₁ p = p := by simp only [p, ← relComp_assoc, hf₁_idem]
  have hqf₁ : relComp q f₁ = q := by simp only [q, relComp_assoc, hf₁_idem]
  have hf₂q : relComp f₂ q = q := by simp only [q, ← relComp_assoc, hf₂_idem]
  have hpf₂ : relComp p f₂ = p := by simp only [p, relComp_assoc, hf₂_idem]
  refine ⟨e, fun g => ?_⟩
  constructor
  · rintro ⟨m, hm, hm_spec⟩
    let m' := relComp p (relComp m q)
    have hm'M : m' ∈ transMonoid A := transMonoid_mul_mem A hpM (transMonoid_mul_mem A hm hqM)
    obtain ⟨g', hg'⟩ := hgroup₁ m' hm'M
    have hsimp : relComp f₁ (relComp m' f₁) = relComp p (relComp (relComp f₂ (relComp m f₂)) q) := by
      calc relComp f₁ (relComp (relComp p (relComp m q)) f₁)
          = relComp (relComp f₁ p) (relComp m (relComp q f₁)) := by simp only [relComp_assoc]
        _ = relComp p (relComp m q) := by rw [hf₁p, hqf₁]
        _ = relComp (relComp p f₂) (relComp m (relComp f₂ q)) := by rw [hpf₂, hf₂q]
        _ = relComp p (relComp (relComp f₂ (relComp m f₂)) q) := by simp only [relComp_assoc]
    have heq : g' = g := Equiv.ext fun x => (hg' x (g x)).mp <| by
      rw [hsimp]
      refine ⟨(e x).1, (hfwd x).1, (e (g x)).1, ?_, ?_⟩
      · exact (hm_spec (e x) (e (g x))).mpr (by simp [Equiv.permCongr_apply])
      · exact (hq_iff (e (g x)) (g x)).mpr (by simp)
    exact ⟨m', hm'M, heq ▸ hg'⟩
  · rintro ⟨m, hm, hm_spec⟩
    let m' := relComp q (relComp m p)
    have hm'M : m' ∈ transMonoid A := transMonoid_mul_mem A hqM (transMonoid_mul_mem A hm hpM)
    obtain ⟨g', hg'⟩ := hgroup₂ m' hm'M
    have hsimp : relComp f₂ (relComp m' f₂) = relComp q (relComp (relComp f₁ (relComp m f₁)) p) := by
      calc relComp f₂ (relComp (relComp q (relComp m p)) f₂)
          = relComp (relComp f₂ q) (relComp m (relComp p f₂)) := by simp only [relComp_assoc]
        _ = relComp q (relComp m p) := by rw [hf₂q, hpf₂]
        _ = relComp (relComp q f₁) (relComp m (relComp f₁ p)) := by rw [hqf₁, hf₁p]
        _ = relComp q (relComp (relComp f₁ (relComp m f₁)) p) := by simp only [relComp_assoc]
    have heq : g' = e.permCongr g := Equiv.ext fun y => (hg' y (e.permCongr g y)).mp <| by
      rw [hsimp]
      refine ⟨(e.symm y).1, (hbwd y).1, (g (e.symm y)).1, ?_, ?_⟩
      · exact (hm_spec (e.symm y) (g (e.symm y))).mpr rfl
      · exact (hp_iff (g (e.symm y)) (e.permCongr g y)).mpr (by simp [Equiv.permCongr_apply])
    exact ⟨m', hm'M, heq ▸ hg'⟩

/-! ### Complete DFAs and minimal images (§3.2) -/

theorem CompleteDFA.run_nil {α Q : Type*} (M : CompleteDFA α Q) (q : Q) :
    M.run q [] = q := rfl

theorem CompleteDFA.run_append {α Q : Type*} (M : CompleteDFA α Q) (q : Q) (u v : List α) :
    M.run q (u ++ v) = M.run (M.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

theorem CompleteDFA.run_snoc {α Q : Type*} (M : CompleteDFA α Q) (q : Q) (u : List α) (a : α) :
    M.run q (u ++ [a]) = M.step (M.run q u) a := by
  rw [M.run_append]; rfl

theorem CompleteDFA.wordRel_iff_run {α Q : Type*} (M : CompleteDFA α Q) (w : List α) (q r : Q) :
    wordRel M.toLetterAutomaton w q r ↔ M.run q w = r := by
  induction w generalizing q with
  | nil => simp [wordRel, CompleteDFA.run]
  | cons a w ih =>
    simp only [wordRel, CompleteDFA.toLetterAutomaton, CompleteDFA.run]
    constructor
    · rintro ⟨s, rfl, hs⟩; exact (ih (M.step q a)).mp hs
    · intro hr; exact ⟨M.step q a, rfl, (ih (M.step q a)).mpr hr⟩

theorem CompleteDFA.toLetterAutomaton_unambiguous {α Q : Type*} (M : CompleteDFA α Q) :
    IsUnambiguous M.toLetterAutomaton := fun u _ q _ _ _ h1 _ h3 _ => by
  rw [M.wordRel_iff_run] at h1 h3; exact h1.symm.trans h3

theorem dfaImage_append {α Q : Type*} [DecidableEq Q] (M : CompleteDFA α Q)
    (S : Finset Q) (u v : List α) :
    dfaImage M S (u ++ v) = dfaImage M (dfaImage M S u) v := by
  ext r
  simp only [dfaImage, Finset.mem_image, M.run_append]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨M.run q u, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨s, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩

theorem dfaImage_card_le {α Q : Type*} [DecidableEq Q] (M : CompleteDFA α Q)
    (S : Finset Q) (w : List α) :
    (dfaImage M S w).card ≤ S.card := Finset.card_image_le

theorem isMinImage_image_and_injOn {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) {D : Finset Q} (hD : IsMinImage M D) (w : List α) :
    IsMinImage M (dfaImage M D w) ∧ Set.InjOn (fun q => M.run q w) (D : Set Q) := by
  obtain ⟨⟨u, hu⟩, hmin⟩ := hD
  have heq_img : dfaImage M Finset.univ (u ++ w) = dfaImage M D w := by
    rw [dfaImage_append, hu]
  have hcard_eq : (dfaImage M D w).card = D.card :=
    le_antisymm (dfaImage_card_le M D w) (heq_img ▸ hmin (u ++ w))
  exact ⟨⟨⟨u ++ w, heq_img⟩, fun v => hcard_eq ▸ hmin v⟩,
    Finset.injOn_of_card_image_eq hcard_eq⟩

/-- For a minimal image `D` of a finite complete DFA, `dfaPermSet M D` is a subgroup of
`Equiv.Perm D`. -/
def dfaGroup {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (D : Finset Q) (_hD : IsMinImage M D) :
    Subgroup (Equiv.Perm {q : Q // q ∈ D}) where
  carrier := dfaPermSet M D
  one_mem' := ⟨[], fun _ => rfl⟩
  mul_mem' {g h} := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨v ++ u, fun x => by rw [M.run_append, hv x, hu (h x)]; rfl⟩
  inv_mem' {g} := by
    rintro ⟨u, hu⟩
    let n := orderOf g
    have hn : 0 < n := orderOf_pos g
    have hpow : ∀ k : ℕ, InducesDFAPerm M D (List.replicate k u).flatten (g ^ k) := fun k => by
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        simp only [List.replicate_succ, List.flatten_cons, M.run_append]
        rw [hu x, ih (g x), pow_succ, Equiv.Perm.mul_apply]
    refine ⟨(List.replicate (n - 1) u).flatten, fun x => ?_⟩
    rw [hpow (n - 1) x]
    have h1 : g * g ^ (n - 1) = 1 := by
      rw [← pow_succ', show n - 1 + 1 = n by omega, pow_orderOf_eq_one]
    rw [eq_inv_of_mul_eq_one_right h1]

/-- Transitivity of `dfaGroup M D hD` for any accessible, co-accessible finite complete DFA. -/
theorem dfaGroup_transitive {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hacc : IsAccessible M)
    (hcoacc : ∀ q : Q, ∃ v : List α, M.run q v = M.root)
    {D : Finset Q} (hD : IsMinImage M D) :
    IsTransitivePerm (dfaGroup M D hD) := by
  intro x y
  have ⟨⟨w, hw⟩, hmin⟩ := hD
  have hy_in : y.1 ∈ dfaImage M Finset.univ w := hw ▸ y.2
  simp only [dfaImage, Finset.mem_image, Finset.mem_univ, true_and] at hy_in
  obtain ⟨q, hq⟩ := hy_in
  obtain ⟨v, hv⟩ := hcoacc x.1
  obtain ⟨p, hp⟩ := hacc q
  let z := v ++ p ++ w
  have hxz : M.run x.1 z = y.1 := by
    simp only [z, M.run_append, hv, hp, hq]
  have himg_sub : dfaImage M D z ⊆ D := by
    intro r hr
    simp only [dfaImage, Finset.mem_image, z, M.run_append] at hr
    obtain ⟨a, _, rfl⟩ := hr
    rw [← hw]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hcard_eq : (dfaImage M D z).card = D.card := by
    have hge : D.card ≤ (dfaImage M D z).card := by
      obtain ⟨u, hu⟩ := (hD : IsMinImage M D).1
      calc D.card ≤ (dfaImage M Finset.univ (u ++ z)).card := hmin _
        _ = (dfaImage M D z).card := by rw [dfaImage_append, hu]
    exact le_antisymm (Finset.card_le_card himg_sub) hge
  have himg_eq : dfaImage M D z = D := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.symm.le
  have hmemD : ∀ a : {s : Q // s ∈ D}, M.run a.1 z ∈ D := fun a =>
    Finset.mem_of_subset himg_eq.le (Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩)
  let f : {s : Q // s ∈ D} → {s : Q // s ∈ D} := fun a => ⟨M.run a.1 z, hmemD a⟩
  have hinj : Function.Injective f := fun a b hab => by
    have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
    exact Subtype.ext (hinjOn a.2 b.2 (congrArg Subtype.val hab))
  let g : Equiv.Perm {s : Q // s ∈ D} := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  exact ⟨g, ⟨z, fun a => rfl⟩, Subtype.ext hxz⟩

/-! ### Prefix codes, Kraft–McMillan inequality, and first-return maximality (§3.3) -/

theorem isCode_of_isPrefixCode {α : Type*} {X : Set (List α)} (hp : IsPrefixCode X) :
    IsCode X := by
  refine ⟨hp.1, fun L₁ L₂ hL₁ hL₂ heq => ?_⟩
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys =>
      simp only [List.flatten_nil, List.flatten_cons] at heq
      exact absurd (List.append_eq_nil_iff.mp heq.symm).1 (hp.1 y (hL₂ y (List.mem_cons_self)))
  | cons x xs ih =>
    cases L₂ with
    | nil =>
      simp only [List.flatten_nil, List.flatten_cons] at heq
      exact absurd (List.append_eq_nil_iff.mp heq).1 (hp.1 x (hL₁ x (List.mem_cons_self)))
    | cons y ys =>
      simp only [List.flatten_cons] at heq
      have hxy : x = y := by
        rcases List.append_eq_append_iff.mp heq with ⟨c, h1, _⟩ | ⟨c, h1, _⟩
        · exact hp.2 x (hL₁ x (List.mem_cons_self)) y (hL₂ y (List.mem_cons_self)) ⟨c, h1.symm⟩
        · exact (hp.2 y (hL₂ y (List.mem_cons_self)) x (hL₁ x (List.mem_cons_self)) ⟨c, h1.symm⟩).symm
      subst hxy
      congr 1
      exact ih ys (fun u hu => hL₁ u (List.mem_cons_of_mem _ hu))
        (fun u hu => hL₂ u (List.mem_cons_of_mem _ hu)) (List.append_cancel_left heq)

/-- Kraft–McMillan inequality for any finite code over a finite alphabet `α`. -/
theorem kraft_le_one_of_finite_code {α : Type*} [Fintype α] [DecidableEq α]
    {X : Finset (List α)} (hcode : IsCode (X : Set (List α))) :
    ∑ u ∈ X, ((Fintype.card α : ℚ)⁻¹) ^ u.length ≤ 1 := by
  by_cases hX : X.Nonempty
  · have hpos : 0 < Fintype.card α := by
      obtain ⟨u, hu⟩ := hX
      cases u with
      | nil => exact absurd rfl (hcode.1 [] hu)
      | cons a _ => exact Fintype.card_pos_iff.mpr ⟨a⟩
    let r : ℚ := (Fintype.card α : ℚ)⁻¹
    let S : ℚ := ∑ u ∈ X, r ^ u.length
    let M : ℕ := X.sup List.length
    have hr_pos : 0 < r := inv_pos.mpr (by exact_mod_cast hpos)
    have hpow_le : ∀ n : ℕ, S ^ n ≤ (n * M + 1 : ℚ) := fun n => by
      have hexp : S ^ n = ∑ L : Fin n → X, r ^ ((List.ofFn (fun i => (L i).1)).flatten.length) := by
        calc S ^ n = ∏ _ : Fin n, ∑ u : X, r ^ u.1.length := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              dsimp [S]
              exact congrArg (· ^ n) (Finset.sum_coe_sort X (fun u => r ^ u.length)).symm
          _ = ∑ L : Fin n → X, ∏ i : Fin n, r ^ (L i).1.length := Fintype.prod_sum _
          _ = ∑ L : Fin n → X, r ^ (∑ i : Fin n, (L i).1.length) :=
              Finset.sum_congr rfl fun L _ => by rw [Finset.prod_pow_eq_pow_sum]
          _ = ∑ L : Fin n → X, r ^ ((List.ofFn (fun i => (L i).1)).flatten.length) := by
              refine Finset.sum_congr rfl fun L _ => ?_
              congr 1
              rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl
      rw [hexp]
      -- Group by word `w = flatten (ofFn L)`; by `IsCode`, each word appears at most once!
      let flat (L : Fin n → X) : List α := (List.ofFn (fun i => (L i).1)).flatten
      have hflat_inj : Function.Injective flat := fun L₁ L₂ h => by
        have hl := hcode.2 (List.ofFn (fun i => (L₁ i).1)) (List.ofFn (fun i => (L₂ i).1))
          (fun u hu => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu; exact (L₁ i).2)
          (fun u hu => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu; exact (L₂ i).2) h
        funext i
        have h := congrArg (fun l => l[i.val]?) hl
        simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] at h
        exact Subtype.ext h
      have hlen_le : ∀ L : Fin n → X, (flat L).length ≤ n * M := fun L => by
        rw [show (flat L).length = ∑ i : Fin n, (L i).1.length by
          dsimp [flat]; rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl]
        calc ∑ i : Fin n, (L i).1.length
            ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun i _ => Finset.le_sup (L i).2
          _ = n * M := by simp
      have hfiber : ∀ k : ℕ,
          (Finset.univ.filter (fun L : Fin n → X => (flat L).length = k)).card ≤
            (Fintype.card α) ^ k := fun k => by
        let words : Finset (List α) :=
          (Finset.univ.filter (fun L : Fin n → X => (flat L).length = k)).image flat
        have hc : words.card = (Finset.univ.filter (fun L : Fin n → X => (flat L).length = k)).card :=
          Finset.card_image_of_injective _ hflat_inj
        rw [← hc]
        let allWords : Finset (List α) :=
          Finset.univ.image (fun f : Fin k → α => List.ofFn f)
        have hsub : words ⊆ allWords := fun w hw => by
          obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hw
          have hlen : (flat L).length = k := (Finset.mem_filter.mp hL).2
          refine Finset.mem_image.mpr ⟨fun i => (flat L)[i.val]'(by omega), Finset.mem_univ _, ?_⟩
          apply List.ext_getElem
          · simp [hlen]
          · intro i h1 h2; simp
        calc words.card ≤ allWords.card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin k → α)).card := Finset.card_image_le
          _ = (Fintype.card α) ^ k := by simp
      calc ∑ L : Fin n → X, r ^ (flat L).length
          = ∑ k ∈ Finset.range (n * M + 1),
              ∑ L ∈ Finset.univ.filter (fun L : Fin n → X => (flat L).length = k),
                r ^ (flat L).length := by
            symm
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext L
              simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
                Finset.mem_univ, true_and, iff_true]
              exact ⟨(flat L).length, Nat.lt_succ_of_le (hlen_le L), rfl⟩
            · intro i _ j _ hij
              exact Finset.disjoint_left.mpr fun L h1 h2 =>
                hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = ∑ k ∈ Finset.range (n * M + 1),
              ((Finset.univ.filter (fun L : Fin n → X => (flat L).length = k)).card : ℚ) * r ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have : ∀ L ∈ Finset.univ.filter (fun L : Fin n → X => (flat L).length = k),
                r ^ (flat L).length = r ^ k := fun L hL => by rw [(Finset.mem_filter.mp hL).2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (n * M + 1), ((Fintype.card α : ℚ) ^ k) * r ^ k :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber k) (pow_nonneg hr_pos.le _)
        _ = ∑ _ ∈ Finset.range (n * M + 1), (1 : ℚ) :=
            Finset.sum_congr rfl fun k _ => by
              rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_pow]
        _ = (n * M + 1 : ℚ) := by simp
    by_contra hgt
    push Not at hgt
    set ε : ℚ := S - 1 with hε_def
    have hε_pos : 0 < ε := by linarith
    -- By binomial/quadratic lower bound: `(1 + ε)^n ≥ 1 + n * ε + n*(n-1)/2 * ε^2`.
    have hquad : ∀ n : ℕ, (1 : ℚ) + (n : ℚ) * ε + (n * (n - 1) / 2 : ℕ) * ε ^ 2 ≤ (1 + ε) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : (1 + ε) ^ (n + 1) = (1 + ε) ^ n * (1 + ε) := pow_succ _ _
        rw [hstep]
        have hcast : ((n + 1) * (n + 1 - 1) / 2 : ℕ) = n * (n - 1) / 2 + n := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        rw [hcast]
        push_cast
        have hnn : 0 ≤ (n * (n - 1) / 2 : ℕ) * ε ^ 3 :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε_pos.le 3)
        nlinarith
    have ⟨n, hn⟩ : ∃ n : ℕ, 2 * ((M : ℚ) + 1) / ε ^ 2 + 2 < (n : ℚ) := by
      let q0 : ℚ := 2 * ((M : ℚ) + 1) / ε ^ 2 + 2
      refine ⟨q0.num.toNat + 1, ?_⟩
      have hq : q0 ≤ (q0.num.toNat : ℚ) := by
        have hden : (1 : ℚ) ≤ (q0.den : ℚ) := by exact_mod_cast q0.pos
        have h1 : (q0.num : ℚ) ≤ (q0.num.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q0.num
        calc q0 = (q0.num : ℚ) / (q0.den : ℚ) := (Rat.num_div_den q0).symm
          _ ≤ (q0.num.toNat : ℚ) / (q0.den : ℚ) := div_le_div_of_nonneg_right h1 (by linarith)
          _ ≤ (q0.num.toNat : ℚ) / 1 := by
              by_cases h0 : (q0.num.toNat : ℚ) = 0
              · simp [h0]
              · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hden
          _ = (q0.num.toNat : ℚ) := div_one _
      push_cast; linarith
    have h1 := hpow_le n
    have h2 : (1 + ε) ^ n = S ^ n := by rw [hε_def]; ring
    rw [← h2] at h1
    have h3 := hquad n
    have htri : ((n * (n - 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
      have hdiv2 : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (n - 1), by rw [ht]; ring⟩
        · exact ⟨n * t, by rw [ht, Nat.add_sub_cancel]; ring⟩
      have hmul2 : ((n * (n - 1) / 2 : ℕ) : ℚ) * 2 = (n : ℚ) * ((n : ℚ) - 1) := by
        have hnat : n * (n - 1) / 2 * 2 = n * (n - 1) := Nat.div_mul_cancel hdiv2
        have hq : ((n * (n - 1) / 2 * 2 : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hq
        cases n with
        | zero => simp
        | succ m => push_cast at hq ⊢; linarith
      linarith
    rw [htri] at h3
    have hn_ge2 : (2 : ℚ) ≤ n := by
      have : 0 ≤ 2 * ((M : ℚ) + 1) / ε ^ 2 := by positivity
      linarith
    have hbig : (n : ℚ) * (M : ℚ) + 1 < (n : ℚ) * ((n : ℚ) - 1) / 2 * ε ^ 2 := by
      have hn_pos : (0 : ℚ) < n := by linarith
      have hmul : (n : ℚ) * ((n : ℚ) - 1) * ε ^ 2 > (n : ℚ) * (2 * ((M : ℚ) + 1)) := by
        have : 2 * ((M : ℚ) + 1) / ε ^ 2 < (n : ℚ) - 1 := by linarith
        have := mul_lt_mul_of_pos_right this (pow_pos hε_pos 2)
        rw [div_mul_cancel₀ _ (pow_pos hε_pos 2).ne'] at this
        simpa [mul_assoc] using mul_lt_mul_of_pos_left this hn_pos
      nlinarith
    have hne_pos : 0 ≤ (n : ℚ) * ε := mul_nonneg (Nat.cast_nonneg n) hε_pos.le
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hX]

/-- A finite code with Kraft sum `1` is a maximal code. -/
theorem isMaximalCode_of_kraft_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {X : Finset (List α)} (hcode : IsCode (X : Set (List α)))
    (hkraft : ∑ u ∈ X, ((Fintype.card α : ℚ)⁻¹) ^ u.length = 1) :
    IsMaximalCode (X : Set (List α)) := by
  refine ⟨hcode, fun Y hXY hYcode => ?_⟩
  ext w
  constructor
  · intro hw
    by_contra hwX
    let Y' : Finset (List α) := insert w X
    have hsub : (Y' : Set (List α)) ⊆ Y := fun u hu => by
      simp only [Finset.mem_coe, Y', Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact hw
      · exact hXY hu
    have hY'code : IsCode (Y' : Set (List α)) :=
      ⟨fun u hu => hYcode.1 u (hsub hu), fun L₁ L₂ h1 h2 heq =>
        hYcode.2 L₁ L₂ (fun u hu => hsub (h1 u hu)) (fun u hu => hsub (h2 u hu)) heq⟩
    have hle := kraft_le_one_of_finite_code hY'code
    rw [Finset.sum_insert (by simpa using hwX), hkraft] at hle
    have hpos : 0 < ((Fintype.card α : ℚ)⁻¹) ^ w.length := by
      have hwne : w ≠ [] := hYcode.1 w hw
      have hcard_pos : 0 < Fintype.card α := by
        cases w with
        | nil => exact absurd rfl hwne
        | cons a _ => exact Fintype.card_pos_iff.mpr ⟨a⟩
      exact pow_pos (inv_pos.mpr (by exact_mod_cast hcard_pos)) _
    linarith
  · exact fun hw => hXY hw

/-- For any finite maximal code with Kraft sum `1` that is prefix, it is also a maximal prefix
code. -/
theorem isMaximalPrefixCode_of_isMaximalCode {α : Type*} {X : Set (List α)}
    (hp : IsPrefixCode X) (hm : IsMaximalCode X) : IsMaximalPrefixCode X :=
  ⟨hp, fun Y hXY hYp => hm.2 Y hXY (isCode_of_isPrefixCode hYp)⟩

/-- **Converse first-return theorem (§3.3)**: If `M` is a finite complete DFA over a finite
alphabet `α` such that `EventuallyReturns M`, then `firstReturns M` is a finite maximal prefix
code (and a finite maximal code) with Kraft sum `1`, and `M` recognizes `(firstReturns M)*`. -/
theorem firstReturns_isFiniteMaximalPrefixCode {α Q : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : CompleteDFA α Q) (hev : EventuallyReturns M) :
    IsFiniteMaximalPrefixCode (firstReturns M) ∧
    IsFiniteMaximalCode (firstReturns M) ∧
    (∀ w : List α, M.run M.root w = M.root ↔ InStar (firstReturns M) w) := by
  obtain ⟨N, hN⟩ := hev
  -- Every first return has length `< N` (if `N ≤ w.length`, a proper nonempty prefix returns?
  -- Wait: `w` of length `N` returns at some prefix `v ≤ N`, so length `≤ N`!).
  have hlen_le : ∀ w ∈ firstReturns M, w.length ≤ N := fun w hw => by
    by_contra hgt
    push Not at hgt
    obtain ⟨v, hvne, hvpref, hvret⟩ := hN M.root (w.take N) (by rw [List.length_take]; omega)
    have hvw_pref : v <+: w := hvpref.trans (List.take_prefix N w)
    have hvw_ne : v ≠ w := fun heq => by
      have h1 : v.length ≤ N := by
        have := List.IsPrefix.length_le hvpref; rw [List.length_take] at this; omega
      rw [heq] at h1; omega
    exact hw.2.2 v hvne hvw_pref hvw_ne hvret
  have hfin : (firstReturns M).Finite := by
    let bound : Set (List α) := {w | w.length ≤ N}
    have hb_fin : bound.Finite := by
      have : bound = ⋃ k ∈ Finset.range (N + 1), {w : List α | w.length = k} := by
        ext w; simp [bound]
      rw [this]
      refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
      refine (Set.finite_range (fun f : Fin k → α => List.ofFn f)).subset ?_
      intro w hw
      have hlen : w.length = k := hw
      refine ⟨fun i => w[i.val]'(by omega), ?_⟩
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2; simp
    exact hb_fin.subset hlen_le
  have hpref : IsPrefixCode (firstReturns M) :=
    ⟨fun w hw => hw.1, fun u hu v hv huv => by
      by_contra hne
      exact hv.2.2 u hu.1 huv hne hu.2.1⟩
  have hcode : IsCode (firstReturns M) := isCode_of_isPrefixCode hpref
  -- Kraft sum = 1: count all words of length `N` and group by their unique first return prefix!
  let Xf : Finset (List α) := hfin.toFinset
  have hmem_Xf : ∀ u, u ∈ Xf ↔ u ∈ firstReturns M := fun u => Set.Finite.mem_toFinset _
  have hkraft : ∑ u ∈ Xf, ((Fintype.card α : ℚ)⁻¹) ^ u.length = 1 := by
    classical
    have hcard_pos : 0 < Fintype.card α := Fintype.card_pos
    ·
      have hcount : ∑ u ∈ Xf, (Fintype.card α) ^ (N - u.length) = (Fintype.card α) ^ N := by
        let allN : Finset (List α) := Finset.univ.image (fun f : Fin N → α => List.ofFn f)
        have hallN_card : allN.card = (Fintype.card α) ^ N := by
          rw [Finset.card_image_of_injective _ (fun f g h => by
            funext i; have := congrArg (fun l => l[i.val]?) h; simpa using this)]
          simp
        let extSet (u : List α) : Finset (List α) :=
          Finset.univ.image (fun f : Fin (N - u.length) → α => u ++ List.ofFn f)
        have hdisj : Set.PairwiseDisjoint (Xf : Set (List α)) extSet := fun u hu v hv huv => by
          refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
          obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp hw1
          obtain ⟨f₂, _, heq⟩ := Finset.mem_image.mp hw2
          rcases List.append_eq_append_iff.mp heq with ⟨c, h1, _⟩ | ⟨c, h1, _⟩
          · exact huv (hpref.2 v ((hmem_Xf v).mp hv) u ((hmem_Xf u).mp hu) ⟨c, h1.symm⟩).symm
          · exact huv (hpref.2 u ((hmem_Xf u).mp hu) v ((hmem_Xf v).mp hv) ⟨c, h1.symm⟩)
        have hbiu : Xf.biUnion extSet = allN := by
          ext w
          constructor
          · intro hw
            obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
            obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hwu
            have hule := hlen_le u ((hmem_Xf u).mp hu)
            have hlen : (u ++ List.ofFn f).length = N := by simp; omega
            exact Finset.mem_image.mpr ⟨fun i => (u ++ List.ofFn f)[i.val]'(by omega),
              Finset.mem_univ _, by apply List.ext_getElem <;> simp [hlen]⟩
          · intro hw
            obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
            have hlenN : (List.ofFn f).length = N := by simp
            obtain ⟨v, hvne, hvpref, hvret⟩ := hN M.root (List.ofFn f) hlenN.ge
            -- Take shortest nonempty prefix returning to `root`.
            have hex : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ M.run M.root ((List.ofFn f).take k) = M.root := by
              refine ⟨v.length, List.length_pos_of_ne_nil hvne, ?_, ?_⟩
              · have := hvpref.length_le; omega
              · have : (List.ofFn f).take v.length = v := by
                  obtain ⟨t, ht⟩ := hvpref
                  rw [← ht, List.take_left]
                rw [this, hvret]
            let k₀ := Nat.find hex
            have hk₀ := Nat.find_spec hex
            let u := (List.ofFn f).take k₀
            have hu_mem : u ∈ firstReturns M := by
              refine ⟨by intro h; have := congrArg List.length h; simp only [u, List.length_take, hlenN, List.length_nil] at this; omega,
                hk₀.2.2, fun p hpne hppref hpneq hpret => ?_⟩
              have hplen : p.length < k₀ := by
                have hle := hppref.length_le
                have hlt : p.length ≠ u.length := fun he => hpneq (by
                  obtain ⟨t, ht⟩ := hppref
                  have : t = [] := List.eq_nil_of_length_eq_zero (by
                    have hlt_eq := congrArg List.length ht; simp only [List.length_append] at hlt_eq; omega)
                  rw [this, List.append_nil] at ht; exact ht)
                have hulen : u.length = k₀ := by simp only [u, List.length_take, hlenN]; exact Nat.min_eq_left hk₀.2.1
                omega
              have hpeq : (List.ofFn f).take p.length = p := by
                have hpf : p <+: List.ofFn f := hppref.trans (List.take_prefix k₀ _)
                obtain ⟨t, ht⟩ := hpf
                rw [← ht, List.take_left]
              exact Nat.find_min hex hplen ⟨List.length_pos_of_ne_nil hpne, by omega, by rw [hpeq]; exact hpret⟩
            refine Finset.mem_biUnion.mpr ⟨u, (hmem_Xf u).mpr hu_mem, ?_⟩
            let rest := (List.ofFn f).drop k₀
            have hrest_len : rest.length = N - u.length := by
              simp [rest, u, hlenN]; omega
            exact Finset.mem_image.mpr ⟨fun i => rest[i.val]'(by omega), Finset.mem_univ _, by
              have hrest_eq : List.ofFn (fun i : Fin (N - u.length) => rest[i.val]'(by omega)) = rest := by
                apply List.ext_getElem <;> simp [hrest_len]
              rw [hrest_eq]; exact List.take_append_drop k₀ _⟩
        calc ∑ u ∈ Xf, (Fintype.card α) ^ (N - u.length)
            = ∑ u ∈ Xf, (extSet u).card := Finset.sum_congr rfl fun u _ => by
                rw [Finset.card_image_of_injective _ (fun f₁ f₂ h => by
                  have h' := List.append_cancel_left h
                  funext i; have := congrArg (fun l => l[i.val]?) h'; simpa using this)]
                simp
          _ = (Xf.biUnion extSet).card := (Finset.card_biUnion hdisj).symm
          _ = allN.card := by rw [hbiu]
          _ = (Fintype.card α) ^ N := hallN_card
      have hdiv := congrArg (fun t : ℕ => (t : ℚ) * ((Fintype.card α : ℚ)⁻¹) ^ N) hcount
      push_cast at hdiv
      rw [Finset.sum_mul] at hdiv
      have hleft : ∑ u ∈ Xf, (Fintype.card α : ℚ) ^ (N - u.length) * ((Fintype.card α : ℚ)⁻¹) ^ N =
          ∑ u ∈ Xf, ((Fintype.card α : ℚ)⁻¹) ^ u.length :=
        Finset.sum_congr rfl fun u hu => by
          have hule := hlen_le u ((hmem_Xf u).mp hu)
          have hne : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
          calc (Fintype.card α : ℚ) ^ (N - u.length) * ((Fintype.card α : ℚ)⁻¹) ^ N
              = (Fintype.card α : ℚ) ^ (N - u.length) *
                  (((Fintype.card α : ℚ)⁻¹) ^ (N - u.length) * ((Fintype.card α : ℚ)⁻¹) ^ u.length) := by
                rw [← pow_add, show N - u.length + u.length = N by omega]
            _ = ((Fintype.card α : ℚ) * (Fintype.card α : ℚ)⁻¹) ^ (N - u.length) *
                  ((Fintype.card α : ℚ)⁻¹) ^ u.length := by rw [← mul_assoc, mul_pow]
            _ = ((Fintype.card α : ℚ)⁻¹) ^ u.length := by rw [mul_inv_cancel₀ hne, one_pow, one_mul]
      have hright : (Fintype.card α : ℚ) ^ N * ((Fintype.card α : ℚ)⁻¹) ^ N = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hcard_pos.ne'), one_pow]
      rw [hleft, hright] at hdiv
      exact hdiv

  have hmax : IsMaximalCode (firstReturns M) := by
    have := isMaximalCode_of_kraft_eq_one (X := Xf) (by simpa [Xf] using hcode) hkraft
    simpa [Xf] using this
  have hmax_pref : IsMaximalPrefixCode (firstReturns M) :=
    isMaximalPrefixCode_of_isMaximalCode hpref hmax
  -- Recognition of `(firstReturns M)*`
  have hrec : ∀ w : List α, M.run M.root w = M.root ↔ InStar (firstReturns M) w := fun w => by
    classical
    constructor
    · induction hlen : w.length using Nat.strong_induction_on generalizing w with
      | ind n ih =>
        intro hw
        cases w with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons a rest =>
          have hex : ∃ k : ℕ, 0 < k ∧ k ≤ (a :: rest).length ∧
              M.run M.root ((a :: rest).take k) = M.root :=
            ⟨(a :: rest).length, by simp, le_rfl, by simpa using hw⟩
          let k₀ := Nat.find hex
          have hk₀ := Nat.find_spec hex
          let u := (a :: rest).take k₀
          let v := (a :: rest).drop k₀
          have hu_mem : u ∈ firstReturns M := by
            refine ⟨by intro h; have := congrArg List.length h; simp only [u, List.length_take, List.length_nil] at this; omega,
              hk₀.2.2, fun p hpne hppref hpneq hpret => ?_⟩
            have hulen : u.length = k₀ := by simp only [u, List.length_take]; exact Nat.min_eq_left hk₀.2.1
            have hplen : p.length < k₀ := by
              have hle := hppref.length_le
              have hne : p.length ≠ u.length := fun he => hpneq (by
                obtain ⟨t, ht⟩ := hppref
                have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
                  have hlt_eq := congrArg List.length ht; simp only [List.length_append] at hlt_eq; omega)
                rw [ht0, List.append_nil] at ht; exact ht)
              omega
            have hpeq : (a :: rest).take p.length = p := by
              obtain ⟨t, ht⟩ := hppref.trans (List.take_prefix k₀ _)
              rw [← ht, List.take_left]
            exact Nat.find_min hex hplen ⟨List.length_pos_of_ne_nil hpne, by omega, by rw [hpeq]; exact hpret⟩
          have hv_ret : M.run M.root v = M.root := by
            have hsp : u ++ v = a :: rest := List.take_append_drop k₀ _
            have hw' : M.run M.root (u ++ v) = M.root := by rw [hsp]; exact hw
            rw [M.run_append] at hw'
            have hu_eq : M.run M.root u = M.root := hk₀.2.2
            rwa [hu_eq] at hw'
          have hv_lt : v.length < n := by
            rw [← hlen]; simp [v]; omega
          obtain ⟨L, hL, hLeq⟩ := ih v.length hv_lt v rfl hv_ret
          exact ⟨u :: L, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hu_mem
            · exact hL x hx,
            by simp [hLeq, u, v]⟩
    · rintro ⟨L, hL, rfl⟩
      induction L with
      | nil => rfl
      | cons u us ih =>
        rw [List.flatten_cons, M.run_append, (hL u List.mem_cons_self).2.1]
        exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  exact ⟨⟨hfin, hmax_pref⟩, ⟨hfin, hmax⟩, hrec⟩

/-! ### Equation (1) and suffix condition (§3.3) -/

theorem eq_one_suffix_cond {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (X : Set (List α))
    (hrec : ∀ w : List α, M.run M.root w = M.root ↔ InStar X w)
    (b : α) (m : ℕ) (hm : 0 < m)
    (hb_ret : M.run M.root (List.replicate m b) = M.root)
    (hb_min : ∀ i : ℕ, 0 < i → i < m → M.run M.root (List.replicate i b) ≠ M.root)
    (hb_absorb : ∃ N : ℕ, ∀ q : Q, ∃ k : ℕ, k ≤ N ∧ M.run q (List.replicate k b) = M.root)
    (hcoacc : ∀ q : Q, ∃ v : List α, M.run q v = M.root)
    {D : Finset Q} (hD : IsMinImage M D) :
    D.card < m ↔
      ∃ (u : List α) (i : ℕ), 0 < i ∧ i < m ∧
        InStar X u ∧ InStar X (List.replicate i b ++ u) := by
  let cyc (j : ℕ) : Q := M.run M.root (List.replicate j b)
  have hcyc_inj : ∀ j l : ℕ, j < m → l < m → cyc j = cyc l → j = l := fun j l hj hl heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := congrArg (fun q => M.run q (List.replicate (m - l) b)) heq
      simp only [cyc, ← M.run_append, ← List.replicate_add] at h1
      rw [show l + (m - l) = m by omega, hb_ret] at h1
      exact hb_min (j + (m - l)) (by omega) (by omega) h1
    · have h1 := congrArg (fun q => M.run q (List.replicate (m - j) b)) heq.symm
      simp only [cyc, ← M.run_append, ← List.replicate_add] at h1
      rw [show j + (m - j) = m by omega, hb_ret] at h1
      exact hb_min (l + (m - j)) (by omega) (by omega) h1
  let cycSet : Finset Q := (Finset.range m).image cyc
  have hcyc_card : cycSet.card = m := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h =>
      hcyc_inj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h), Finset.card_range]
  constructor
  · intro hlt
    obtain ⟨⟨w, hw⟩, _⟩ := hD
    have hcard_img : (cycSet.image (fun q => M.run q w)).card < cycSet.card := by
      have hsub : cycSet.image (fun q => M.run q w) ⊆ D := by
        rw [← hw]; exact Finset.image_subset_image (Finset.subset_univ _)
      have := Finset.card_le_card hsub
      omega
    have hnot_inj : ¬ Set.InjOn (fun q => M.run q w) (cycSet : Set Q) := fun hinj => by
      rw [Finset.card_image_of_injOn hinj] at hcard_img; exact lt_irrefl _ hcard_img
    simp only [Set.InjOn, not_forall] at hnot_inj
    obtain ⟨q₁, hq₁, q₂, hq₂, heq, hne⟩ := hnot_inj
    simp only [Finset.mem_coe, cycSet, Finset.mem_image, Finset.mem_range] at hq₁ hq₂
    obtain ⟨j₁, hj₁, rfl⟩ := hq₁
    obtain ⟨j₂, hj₂, rfl⟩ := hq₂
    have hj_ne : j₁ ≠ j₂ := fun h => hne (by rw [h])
    obtain ⟨v, hv⟩ := hcoacc (M.run (cyc j₁) w)
    have hclose1 : M.run (cyc j₁) (w ++ v) = M.root := by rw [M.run_append, hv]
    have hclose2 : M.run (cyc j₂) (w ++ v) = M.root := by rw [M.run_append, ← heq, hv]
    rcases lt_or_gt_of_ne hj_ne with h | h
    · refine ⟨List.replicate j₁ b ++ (w ++ v), j₂ - j₁, by omega, by omega, ?_, ?_⟩
      · rw [← hrec, M.run_append]; exact hclose1
      · rw [← hrec, ← List.append_assoc, ← List.replicate_add,
          show j₂ - j₁ + j₁ = j₂ by omega, M.run_append]; exact hclose2
    · refine ⟨List.replicate j₂ b ++ (w ++ v), j₁ - j₂, by omega, by omega, ?_, ?_⟩
      · rw [← hrec, M.run_append]; exact hclose2
      · rw [← hrec, ← List.append_assoc, ← List.replicate_add,
          show j₁ - j₂ + j₂ = j₁ by omega, M.run_append]; exact hclose1
  · rintro ⟨u, i, hi0, him, hu, hbiu⟩
    have hu_ret : M.run M.root u = M.root := (hrec u).mpr hu
    have hbiu_ret : M.run (cyc i) u = M.root := by
      have := (hrec (List.replicate i b ++ u)).mpr hbiu; rwa [M.run_append] at this
    obtain ⟨N, hN⟩ := hb_absorb
    have himg_sub : dfaImage M Finset.univ (List.replicate N b) ⊆ cycSet := fun r hr => by
      simp only [dfaImage, Finset.mem_image, Finset.mem_univ, true_and] at hr
      obtain ⟨q, rfl⟩ := hr
      obtain ⟨k, hkN, hk⟩ := hN q
      rw [show List.replicate N b = List.replicate k b ++ List.replicate (N - k) b by
        rw [← List.replicate_add, show k + (N - k) = N by omega], M.run_append, hk]
      have hdiv : ∀ q' r' : ℕ, M.run M.root (List.replicate (m * q' + r') b) = cyc r' := fun q' r' => by
        induction q' with
        | zero => simp [cyc]
        | succ q' ih =>
          rw [show m * (q' + 1) + r' = m + (m * q' + r') by ring,
            List.replicate_add, M.run_append, hb_ret, ih]
      have hmod : M.run M.root (List.replicate (N - k) b) = cyc ((N - k) % m) := by
        conv_lhs => rw [← Nat.div_add_mod (N - k) m]
        exact hdiv ((N - k) / m) ((N - k) % m)
      rw [hmod]
      exact Finset.mem_image.mpr ⟨(N - k) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), rfl⟩
    have h0_mem : M.root ∈ cycSet := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩
    have hi_mem : cyc i ∈ cycSet := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr him, rfl⟩
    have hcyc_lt : (cycSet.image (fun q => M.run q u)).card < cycSet.card := by
      let S' := cycSet.erase (cyc i)
      have hsub : cycSet.image (fun q => M.run q u) ⊆ S'.image (fun q => M.run q u) := fun r hr => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
        by_cases hqi : q = cyc i
        · subst hqi
          exact Finset.mem_image.mpr ⟨M.root, Finset.mem_erase.mpr ⟨(hb_min i hi0 him).symm, h0_mem⟩,
            hu_ret.trans hbiu_ret.symm⟩
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqi, hq⟩, rfl⟩
      calc (cycSet.image (fun q => M.run q u)).card
          ≤ (S'.image (fun q => M.run q u)).card := Finset.card_le_card hsub
        _ ≤ S'.card := Finset.card_image_le
        _ < cycSet.card := Finset.card_erase_lt_of_mem hi_mem
    have hcard_le : D.card ≤ (cycSet.image (fun q => M.run q u)).card :=
      calc D.card ≤ (dfaImage M Finset.univ (List.replicate N b ++ u)).card := hD.2 _
        _ = (dfaImage M (dfaImage M Finset.univ (List.replicate N b)) u).card := congrArg Finset.card (dfaImage_append ..)
        _ ≤ (cycSet.image (fun q => M.run q u)).card := Finset.card_le_card (Finset.image_subset_image himg_sub)
    omega

/-- Right-cancellation in `X*` for a suffix code `X`. -/
theorem inStar_of_append_inStar_suffix {α : Type*} {X : Set (List α)}
    (hsuf : IsSuffixCode X) {u v : List α} (hu : InStar X u) (hvu : InStar X (v ++ u)) :
    InStar X v := by
  obtain ⟨Lu, hLu, hLu_eq⟩ := hu
  obtain ⟨Lv, hLv, hLv_eq⟩ := hvu
  suffices h : ∀ (R₁ R₂ : List (List α)),
      (∀ x ∈ R₁, x ∈ X) → (∀ x ∈ R₂, x ∈ X) →
      v ++ R₁.reverse.flatten = R₂.reverse.flatten → InStar X v by
    exact h Lu.reverse Lv.reverse
      (fun x hx => hLu x (List.mem_reverse.mp hx))
      (fun x hx => hLv x (List.mem_reverse.mp hx))
      (by simpa [List.reverse_reverse] using hLu_eq ▸ hLv_eq.symm)
  intro R₁
  induction R₁ with
  | nil =>
    intro R₂ _ hR₂ heq
    simp only [List.reverse_nil, List.flatten_nil, List.append_nil] at heq
    exact ⟨R₂.reverse, fun x hx => hR₂ x (List.mem_reverse.mp hx), heq.symm⟩
  | cons x xs ih =>
    intro R₂ hR₁ hR₂ heq
    cases R₂ with
    | nil =>
      simp only [List.reverse_cons, List.flatten_append, List.flatten_singleton,
        List.reverse_nil, List.flatten_nil] at heq
      have hxne : x ≠ [] := hsuf.1 x (hR₁ x List.mem_cons_self)
      have heq' : v ++ (xs.reverse.flatten ++ x) = [] := by simpa [List.append_assoc] using heq
      exact absurd (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp heq').2).2 hxne
    | cons y ys =>
      simp only [List.reverse_cons, List.flatten_append, List.flatten_singleton] at heq
      have hxy : x = y := by
        have h1 : x <:+ (v ++ xs.reverse.flatten) ++ x := List.suffix_append _ _
        have h2 : y <:+ ys.reverse.flatten ++ y := List.suffix_append _ _
        have hrev : (v ++ xs.reverse.flatten) ++ x = ys.reverse.flatten ++ y := by
          simpa [List.append_assoc] using heq
        have h1' : x <:+ ys.reverse.flatten ++ y := hrev ▸ h1
        have hlen := le_total x.length y.length
        have hsuf_app : ∀ {p q r : List α}, p <:+ q ++ r → p.length ≤ r.length → p <:+ r := by
          intro p q r hp hpr
          rw [← List.reverse_prefix] at hp ⊢
          rw [List.reverse_append] at hp
          obtain ⟨t, ht⟩ := hp
          refine ⟨t.take (r.length - p.length), ?_⟩
          have h1 := congrArg (List.take r.length) ht
          have h2 : (p.reverse ++ t).take r.length = p.reverse ++ t.take (r.length - p.length) := by
            rw [List.take_append, List.take_of_length_le (by simp [hpr])]; simp
          have h3 : (r.reverse ++ q.reverse).take r.length = r.reverse := by
            rw [List.take_left' (by simp)]
          rwa [h2, h3] at h1
        rcases hlen with hle | hle
        · exact hsuf.2 x (hR₁ x List.mem_cons_self) y (hR₂ y List.mem_cons_self) (hsuf_app h1' hle)
        · exact (hsuf.2 y (hR₂ y List.mem_cons_self) x (hR₁ x List.mem_cons_self) (hsuf_app (hrev.symm ▸ h2) hle)).symm
      subst hxy
      exact ih ys (fun z hz => hR₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz => hR₂ z (List.mem_cons_of_mem _ hz))
        (List.append_cancel_right (by simpa [List.append_assoc] using heq))

end FullCyclesInPrefixCodes
