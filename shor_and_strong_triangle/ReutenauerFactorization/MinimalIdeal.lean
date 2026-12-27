module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Minimal Two-Sided Ideal and Constant Row-Column Sum for 0-1 Matrix Monoids

This module proves `ReutenauerFactorization.exists_row_col_const_sum`:
given a monoid homomorphism `μ : List A → Matrix Q Q ℕ` from a free monoid into
nonzero `0`-`1` matrices over a finite state set `Q`, there exist `d ≥ 1` and
vectors `r, c : Q → ℕ` such that `∑ p, ∑ q, r p * μ w p q * c q = d` for all `w`.

The proof proceeds via:
1. Finiteness of the image monoid `S := Set.range μ`.
2. Existence of an idempotent power in any finite subsemigroup.
3. Minimal two-sided ideal `J` of `S` (chosen of minimal cardinality) and an idempotent `e ∈ J`.
4. The local subgroup `G := { x ∈ J | e * x = x ∧ x * e = x }` is a finite group with identity `e`
   (using rational rank equality `LinearMap.range F = LinearMap.range E` to show every
   idempotent `f ∈ G` equals `e`).
5. Block diagonalization of `e` over `D := { k | e k k = 1 }` via walk pigeonhole.
6. Constant `D × D` sum `D.card` for every `g ∈ G`, yielding `r p := ∑ k ∈ D, e k p` and
   `c q := ∑ l ∈ D, e q l`.
-/

set_option autoImplicit false

namespace ReutenauerFactorization

section FiniteMonoid

private lemma finite_zero_one_matrices (Q : Type*) [Fintype Q] :
    { M : Matrix Q Q ℕ | ∀ p q, M p q ≤ 1 }.Finite := by
  let f : (Q → Q → Fin 2) → Matrix Q Q ℕ := fun g => Matrix.of (fun p q => (g p q : ℕ))
  refine (Set.finite_range f).subset ?_
  intro M hM
  refine ⟨fun p q => ⟨M p q, Nat.lt_succ_of_le (hM p q)⟩, ?_⟩
  ext p q
  rfl

private lemma exists_idempotent_pow {α : Type*} [Monoid α]
    (T : Set α) (hT_fin : T.Finite) (hT_mul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (a : α) (ha : a ∈ T) :
    ∃ k : ℕ, 1 ≤ k ∧ a ^ k ∈ T ∧ a ^ k * a ^ k = a ^ k := by
  have hpow : ∀ n : ℕ, a ^ (n + 1) ∈ T := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ]
      exact hT_mul _ ih _ ha
  obtain ⟨i, j, hij_ne, hij_val⟩ : ∃ i j : ℕ, i ≠ j ∧ a ^ (i + 1) = a ^ (j + 1) := by
    let f : ℕ → T := fun n => ⟨a ^ (n + 1), hpow n⟩
    have : Finite T := hT_fin.to_subtype
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact ⟨i, j, hne, congrArg Subtype.val heq⟩
  wlog hij : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm
    exact this j i hij_ne.symm hij_val.symm hji
  set p := j - i
  have hp : 1 ≤ p := by omega
  have hstep : ∀ n, i + 1 ≤ n → a ^ (n + p) = a ^ n := by
    intro n hn
    have hsplit : n + p = (i + 1 + p) + (n - (i + 1)) := by omega
    have hsplit2 : n = (i + 1) + (n - (i + 1)) := by omega
    have hjp : i + 1 + p = j + 1 := by omega
    rw [hsplit, pow_add, hjp, ← hij_val, ← pow_add, ← hsplit2]
  have hmult : ∀ m n, i + 1 ≤ n → a ^ (n + m * p) = a ^ n := by
    intro m
    induction m with
    | zero =>
      intro n _
      simp
    | succ m ih =>
      intro n hn
      have h1 : n + (m + 1) * p = (n + m * p) + p := by ring
      rw [h1, hstep (n + m * p) (by omega), ih n hn]
  set k := (i + 1) * p
  have hk_pos : 1 ≤ k := Nat.mul_pos (by omega) hp
  have hk_ge : i + 1 ≤ k := Nat.le_mul_of_pos_right (i + 1) (by omega)
  refine ⟨k, hk_pos, ?_, ?_⟩
  · have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq]
    exact hpow (k - 1)
  · rw [← pow_add]
    exact hmult (i + 1) k hk_ge

end FiniteMonoid

section MinimalIdeal

private def IsTwoSidedIdeal {α : Type*} [Mul α] (S I : Set α) : Prop :=
  I ⊆ S ∧ I.Nonempty ∧ (∀ x ∈ S, ∀ y ∈ I, x * y ∈ I) ∧ (∀ x ∈ I, ∀ y ∈ S, x * y ∈ I)

private def principalIdeal {α : Type*} [Mul α] (S : Set α) (x : α) : Set α :=
  { z | ∃ u ∈ S, ∃ v ∈ S, z = u * x * v }

private lemma principalIdeal_isTwoSidedIdeal {α : Type*} [Monoid α]
    (S : Set α) (h1 : (1 : α) ∈ S) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {x : α} (hx : x ∈ S) : IsTwoSidedIdeal S (principalIdeal S x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro z ⟨u, hu, v, hv, rfl⟩
    exact hmul _ (hmul _ hu _ hx) _ hv
  · exact ⟨1 * x * 1, 1, h1, 1, h1, rfl⟩
  · rintro y hy z ⟨u, hu, v, hv, rfl⟩
    exact ⟨y * u, hmul _ hy _ hu, v, hv, by simp [mul_assoc]⟩
  · rintro z ⟨u, hu, v, hv, rfl⟩ y hy
    exact ⟨u, hu, v * y, hmul _ hv _ hy, by simp [mul_assoc]⟩

private lemma principalIdeal_subset_of_mem {α : Type*} [Monoid α]
    (S I : Set α) (hI : IsTwoSidedIdeal S I) {x : α} (hx : x ∈ I) :
    principalIdeal S x ⊆ I := by
  rintro z ⟨u, hu, v, hv, rfl⟩
  exact hI.2.2.2 _ (hI.2.2.1 u hu x hx) v hv

private lemma exists_minimal_twoSidedIdeal {α : Type*} [Monoid α]
    (S : Set α) (hS_fin : S.Finite) (h1 : (1 : α) ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) :
    ∃ J : Set α, IsTwoSidedIdeal S J ∧
      ∀ x ∈ J, principalIdeal S x = J := by
  classical
  have hS_ideal : IsTwoSidedIdeal S S :=
    ⟨Set.Subset.rfl, ⟨1, h1⟩, fun x hx y hy => hmul x hx y hy, fun x hx y hy => hmul x hx y hy⟩
  have hex : ∃ n : ℕ, ∃ I : Set α, IsTwoSidedIdeal S I ∧ I.ncard = n :=
    ⟨S.ncard, S, hS_ideal, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨J, hJ, hJ_card⟩ := Nat.find_spec hex
  refine ⟨J, hJ, fun x hx => ?_⟩
  have hP_sub : principalIdeal S x ⊆ J := principalIdeal_subset_of_mem S J hJ hx
  have hP_ideal : IsTwoSidedIdeal S (principalIdeal S x) :=
    principalIdeal_isTwoSidedIdeal S h1 hmul (hJ.1 hx)
  have hle : n₀ ≤ (principalIdeal S x).ncard :=
    Nat.find_min' hex ⟨principalIdeal S x, hP_ideal, rfl⟩
  have hJ_fin : J.Finite := hS_fin.subset hJ.1
  exact Set.eq_of_subset_of_ncard_le hP_sub (hJ_card ▸ hle) hJ_fin

end MinimalIdeal

section MatrixCastAndGroup

private def castMat {Q : Type*} (M : Matrix Q Q ℕ) : Matrix Q Q ℚ :=
  M.map ((↑) : ℕ → ℚ)

private lemma castMat_mul {Q : Type*} [Fintype Q] (A B : Matrix Q Q ℕ) :
    castMat (A * B) = castMat A * castMat B := by
  ext i j
  simp [castMat, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]

private lemma castMat_inj {Q : Type*} {A B : Matrix Q Q ℕ}
    (h : castMat A = castMat B) : A = B := by
  ext i j
  exact Nat.cast_injective (congr_fun (congr_fun h i) j)

private lemma idempotent_eq_of_principal {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e f u v : Matrix Q Q ℕ)
    (hef : e * f = f) (hfe_f : f * e = f) (hff : f * f = f)
    (he_uv : e = u * f * v) :
    f = e := by
  let eQ := castMat e
  let fQ := castMat f
  let uQ := castMat u
  let vQ := castMat v
  have hefQ : eQ * fQ = fQ := by
    dsimp only [eQ, fQ]
    rw [← castMat_mul, hef]
  have hffQ : fQ * fQ = fQ := by
    dsimp only [fQ]
    rw [← castMat_mul, hff]
  have heuvQ : eQ = uQ * fQ * vQ := by
    dsimp only [eQ, uQ, fQ, vQ]
    rw [he_uv, castMat_mul, castMat_mul]
  let E := Matrix.mulVecLin eQ
  let F := Matrix.mulVecLin fQ
  let U := Matrix.mulVecLin uQ
  let V := Matrix.mulVecLin vQ
  have hFE : E.comp F = F := by
    dsimp only [E, F]
    rw [← Matrix.mulVecLin_mul, hefQ]
  have hFF : F.comp F = F := by
    dsimp only [F]
    rw [← Matrix.mulVecLin_mul, hffQ]
  have hEUV : E = U.comp (F.comp V) := by
    dsimp only [E, U, F, V]
    rw [heuvQ, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_assoc]
  have hrange_le : LinearMap.range F ≤ LinearMap.range E := by
    rintro y ⟨x, rfl⟩
    rw [← hFE]
    exact ⟨F x, rfl⟩
  have hrange_map : LinearMap.range E ≤ Submodule.map U (LinearMap.range F) := by
    rintro y ⟨x, rfl⟩
    rw [hEUV]
    exact ⟨F (V x), ⟨V x, rfl⟩, rfl⟩
  have hfin_le : Module.finrank ℚ (LinearMap.range E) ≤ Module.finrank ℚ (LinearMap.range F) :=
    le_trans (Submodule.finrank_mono hrange_map) (Submodule.finrank_map_le U (LinearMap.range F))
  have hrange_eq : LinearMap.range F = LinearMap.range E :=
    Submodule.eq_of_le_of_finrank_le hrange_le hfin_le
  have hF_comp_E : F.comp E = E := by
    refine LinearMap.ext fun x => ?_
    have hx : E x ∈ LinearMap.range F := hrange_eq ▸ ⟨x, rfl⟩
    rcases hx with ⟨y, hy⟩
    change F (E x) = E x
    rw [← hy]
    change (F.comp F) y = F y
    rw [hFF]
  have hfeQ : fQ * eQ = eQ := by
    apply Matrix.toLin'.injective
    change (fQ * eQ).mulVecLin = eQ.mulVecLin
    rw [Matrix.mulVecLin_mul]
    exact hF_comp_E
  have hfe : f * e = e := castMat_inj (by rw [castMat_mul, hfeQ])
  rw [← hfe_f, hfe]

private lemma local_group_has_inv {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S J : Set (Matrix Q Q ℕ)) (hJ : IsTwoSidedIdeal S J) (hS_fin : S.Finite)
    (hJ_min : ∀ x ∈ J, principalIdeal S x = J)
    (e : Matrix Q Q ℕ) (heJ : e ∈ J) (hee : e * e = e) :
    let G := { x ∈ J | e * x = x ∧ x * e = x }
    ∀ x ∈ G, ∃ y ∈ G, x * y = e ∧ y * x = e := by
  intro G x hxG
  have hG_fin : G.Finite := (hS_fin.subset hJ.1).subset (fun _ hz => hz.1)
  have hG_mul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G := by
    rintro a ⟨haJ, hea, hae⟩ b ⟨hbJ, heb, hbe⟩
    refine ⟨hJ.2.2.1 a (hJ.1 haJ) b hbJ, ?_, ?_⟩
    · rw [← mul_assoc, hea]
    · rw [mul_assoc, hbe]
  obtain ⟨k, hk_pos, hxkG, hxk_idem⟩ := exists_idempotent_pow G hG_fin hG_mul x hxG
  have hxk_eq_e : x ^ k = e := by
    have hmem : e ∈ principalIdeal S (x ^ k) := by
      rw [hJ_min (x ^ k) hxkG.1]
      exact heJ
    rcases hmem with ⟨u, _, v, _, heuv⟩
    exact idempotent_eq_of_principal e (x ^ k) u v hxkG.2.1 hxkG.2.2 hxk_idem heuv
  by_cases hk1 : k = 1
  · subst hk1
    have hxe : x = e := by simpa using hxk_eq_e
    refine ⟨e, ⟨heJ, hee, hee⟩, ?_, ?_⟩ <;> simp [hxe, hee]
  · have hk2 : 2 ≤ k := by omega
    have hpowG : ∀ m, 1 ≤ m → x ^ m ∈ G := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hxG
        | succ m =>
          rw [pow_succ]
          exact hG_mul _ (ih (by omega)) _ hxG
    refine ⟨x ^ (k - 1), hpowG (k - 1) (by omega), ?_, ?_⟩
    · rw [← pow_succ', show k - 1 + 1 = k by omega, hxk_eq_e]
    · rw [← pow_succ, show k - 1 + 1 = k by omega, hxk_eq_e]

end MatrixCastAndGroup

section BlockDecomposition

private lemma pow_eq_self_of_idem {α : Type*} [Monoid α] {e : α} (hee : e * e = e) :
    ∀ m : ℕ, 1 ≤ m → e ^ m = e := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_succ, ih (by omega), hee]

private lemma entry_eq_one_of_walk {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : Matrix Q Q ℕ) (hee : e * e = e) (hle : ∀ p q, e p q ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (v : Fin (n + 1) → Q)
    (hv : ∀ t : Fin n, e (v t.castSucc) (v t.succ) = 1) :
    e (v 0) (v (Fin.last n)) = 1 := by
  suffices h : 1 ≤ (e ^ n) (v 0) (v (Fin.last n)) by
    rw [pow_eq_self_of_idem hee n hn] at h
    exact le_antisymm (hle _ _) h
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [pow_succ, pow_zero, one_mul]
      have h0 : e (v 0) (v (Fin.last (0 + 1))) = 1 := hv 0
      exact le_of_eq h0.symm
    | succ n =>
      rw [pow_succ, Matrix.mul_apply]
      let m : Q := v (Fin.last (n + 1)).castSucc
      have hterm : (e ^ (n + 1)) (v 0) m * e m (v (Fin.last (n + 2))) ≤
          ∑ k : Q, (e ^ (n + 1)) (v 0) k * e k (v (Fin.last (n + 2))) :=
        Finset.single_le_sum
          (f := fun k => (e ^ (n + 1)) (v 0) k * e k (v (Fin.last (n + 2))))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      have h1 : 1 ≤ (e ^ (n + 1)) (v 0) m :=
        ih (by omega) (fun i => v i.castSucc) (fun t => by
          have ht := hv t.castSucc
          simpa [Fin.castSucc_succ] using ht)
      have h2 : e m (v (Fin.last (n + 2))) = 1 := by
        have ht := hv (Fin.last (n + 1))
        simpa [m, Fin.succ_last] using ht
      have hprod : 1 ≤ (e ^ (n + 1)) (v 0) m * e m (v (Fin.last (n + 2))) := by
        rw [h2, mul_one]
        exact h1
      exact le_trans hprod hterm

private lemma exists_walk_of_pow_ge_one {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : Matrix Q Q ℕ) (hle : ∀ p q, e p q ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → ∀ i j : Q, 1 ≤ (e ^ n) i j →
      ∃ v : Fin (n + 1) → Q, v 0 = i ∧ v (Fin.last n) = j ∧
        ∀ t : Fin n, e (v t.castSucc) (v t.succ) = 1 := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ n ih =>
    intro hn i j hij
    cases n with
    | zero =>
      rw [pow_succ, pow_zero, one_mul] at hij
      refine ⟨fun t => if t = 0 then i else j, by simp, by simp, fun t => ?_⟩
      have ht : t = 0 := by ext; omega
      subst ht
      simp [le_antisymm (hle i j) hij]
    | succ n =>
      rw [pow_succ, Matrix.mul_apply] at hij
      have hne : (∑ k : Q, (e ^ (n + 1)) i k * e k j) ≠ 0 := by omega
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hk1 : 1 ≤ (e ^ (n + 1)) i k := by
        by_contra h
        have h0 : (e ^ (n + 1)) i k = 0 := by omega
        simp [h0] at hk
      have hk2 : e k j = 1 := by
        have hge : 1 ≤ e k j := by
          by_contra h
          have h0 : e k j = 0 := by omega
          simp [h0] at hk
        exact le_antisymm (hle k j) hge
      obtain ⟨v', hv'0, hv'last, hv'step⟩ := ih (by omega) i k hk1
      refine ⟨Fin.snoc v' j, ?_, ?_, ?_⟩
      · simpa using hv'0
      · simp
      · intro t
        induction t using Fin.lastCases with
        | last =>
          simpa [Fin.snoc_castSucc, Fin.succ_last, hv'last] using hk2
        | cast s =>
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hv'step s

private lemma exists_diag_mid_of_eq_one {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : Matrix Q Q ℕ) (hee : e * e = e) (hle : ∀ p q, e p q ≤ 1)
    {i j : Q} (hij : e i j = 1) :
    ∃ k : Q, e k k = 1 ∧ e i k = 1 ∧ e k j = 1 := by
  set N := Fintype.card Q + 1
  have hN : 1 ≤ N := by omega
  have hpow : 1 ≤ (e ^ N) i j := by
    rw [pow_eq_self_of_idem hee N hN, hij]
  obtain ⟨v, hv0, hvlast, hvstep⟩ := exists_walk_of_pow_ge_one e hle N hN i j hpow
  have hcard : Fintype.card Q < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt v hcard
  wlog hab : a < b generalizing a b
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab) hab_ne.symm
    exact this b a hab_ne.symm hab_eq.symm hba
  let k : Q := v a
  have hkk : e k k = 1 := by
    set m := b.1 - a.1
    have hm : 1 ≤ m := by omega
    let w : Fin (m + 1) → Q := fun t => v ⟨a.1 + t.1, by omega⟩
    have hw0 : w 0 = k := by simp [w, k]
    have hwlast : w (Fin.last m) = k := by
      have hb_eq : (⟨a.1 + m, by omega⟩ : Fin (N + 1)) = b := by
        ext; simp [m]; omega
      simp [w, hb_eq, ← hab_eq, k]
    have hwstep : ∀ t : Fin m, e (w t.castSucc) (w t.succ) = 1 := by
      intro t
      have ht := hvstep ⟨a.1 + t.1, by omega⟩
      simpa [w, Fin.castSucc, Fin.succ, Nat.add_assoc] using ht
    simpa [hw0, hwlast] using entry_eq_one_of_walk e hee hle hm w hwstep
  have hik : e i k = 1 := by
    by_cases ha0 : a.1 = 0
    · have ha' : a = 0 := Fin.ext ha0
      have hik_eq : i = k := by rw [← hv0, ← ha']
      rw [hik_eq, hkk]
    · set m := a.1
      have hm : 1 ≤ m := by omega
      let w : Fin (m + 1) → Q := fun t => v ⟨t.1, by omega⟩
      have hw0 : w 0 = i := by simp [w, hv0]
      have hwlast : w (Fin.last m) = k := by
        have ha_eq : (⟨m, by omega⟩ : Fin (N + 1)) = a := by ext; rfl
        simp [w, ha_eq, k]
      have hwstep : ∀ t : Fin m, e (w t.castSucc) (w t.succ) = 1 := by
        intro t
        have ht := hvstep ⟨t.1, by omega⟩
        simpa [w, Fin.castSucc, Fin.succ] using ht
      simpa [hw0, hwlast] using entry_eq_one_of_walk e hee hle hm w hwstep
  have hkj : e k j = 1 := by
    by_cases hbN : b.1 = N
    · have hb' : b = Fin.last N := Fin.ext hbN
      have hkj_eq : j = k := by rw [← hvlast, ← hb', ← hab_eq]
      rw [hkj_eq, hkk]
    · set m := N - b.1
      have hm : 1 ≤ m := by omega
      let w : Fin (m + 1) → Q := fun t => v ⟨b.1 + t.1, by omega⟩
      have hw0 : w 0 = k := by simp [w, ← hab_eq, k]
      have hwlast : w (Fin.last m) = j := by
        have hN_eq : (⟨b.1 + m, by omega⟩ : Fin (N + 1)) = Fin.last N := by
          ext; simp [m]; omega
        simp [w, hN_eq, hvlast]
      have hwstep : ∀ t : Fin m, e (w t.castSucc) (w t.succ) = 1 := by
        intro t
        have ht := hvstep ⟨b.1 + t.1, by omega⟩
        simpa [w, Fin.castSucc, Fin.succ, Nat.add_assoc] using ht
      simpa [hw0, hwlast] using entry_eq_one_of_walk e hee hle hm w hwstep
  exact ⟨k, hkk, hik, hkj⟩

private lemma idempotent_zero_one_diag_decomp {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : Matrix Q Q ℕ) (hee : e * e = e) (hle : ∀ p q, e p q ≤ 1) (hne : e ≠ 0) :
    let D : Finset Q := Finset.univ.filter (fun k => e k k = 1)
    D.Nonempty ∧
    (∀ i j, e i j = ∑ k ∈ D, e i k * e k j) ∧
    (∀ k ∈ D, ∀ l ∈ D, e k l = if k = l then 1 else 0) := by
  intro D
  have hD_nonempty : D.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hex : ∃ i j, e i j ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hne (Matrix.ext fun i j => hzero i j)
    rcases hex with ⟨i, j, hij⟩
    have hij1 : e i j = 1 := le_antisymm (hle i j) (Nat.pos_of_ne_zero hij)
    obtain ⟨k, hkk, _, _⟩ := exists_diag_mid_of_eq_one e hee hle hij1
    have hkD : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkk⟩
    rw [hEmpty] at hkD
    exact Finset.notMem_empty k hkD
  have hdecomp : ∀ i j, e i j = ∑ k ∈ D, e i k * e k j := by
    intro i j
    have hle_sum : ∑ k ∈ D, e i k * e k j ≤ e i j := by
      calc ∑ k ∈ D, e i k * e k j
          ≤ ∑ k : Q, e i k * e k j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) (fun _ _ _ => Nat.zero_le _)
        _ = (e * e) i j := by rw [Matrix.mul_apply]
        _ = e i j := by rw [hee]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle i j) with h0 | h1
    · omega
    · obtain ⟨k, hkk, hik, hkj⟩ := exists_diag_mid_of_eq_one e hee hle h1
      have hkD : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkk⟩
      have hge : 1 ≤ ∑ m ∈ D, e i m * e m j := by
        calc 1 = e i k * e k j := by rw [hik, hkj, mul_one]
          _ ≤ ∑ m ∈ D, e i m * e m j :=
            Finset.single_le_sum (f := fun m => e i m * e m j)
              (fun _ _ => Nat.zero_le _) hkD
      omega
  have hdiag : ∀ k ∈ D, ∀ l ∈ D, e k l = if k = l then 1 else 0 := by
    intro k hk l hl
    have hkk : e k k = 1 := (Finset.mem_filter.mp hk).2
    have hll : e l l = 1 := (Finset.mem_filter.mp hl).2
    split_ifs with hkl
    · subst hkl; exact hkk
    · have hsum : e k k * e k l + e k l * e l l ≤ ∑ m : Q, e k m * e m l := by
        have hsub : ({k, l} : Finset Q) ⊆ Finset.univ := Finset.subset_univ _
        have h1 : ∑ m ∈ ({k, l} : Finset Q), e k m * e m l ≤ ∑ m : Q, e k m * e m l :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hkl] at h1
        exact h1
      rw [← Matrix.mul_apply, hee, hkk, hll, one_mul, mul_one] at hsum
      omega
  exact ⟨hD_nonempty, hdecomp, hdiag⟩

end BlockDecomposition

section GroupDiagSum

private lemma mul_eq_sum_over_diag {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : Matrix Q Q ℕ) (D : Finset Q) (hdecomp : ∀ p q, e p q = ∑ m ∈ D, e p m * e m q)
    (A B : Matrix Q Q ℕ) (hAe : A * e = A) (heB : e * B = B) (i j : Q) :
    (A * B) i j = ∑ m ∈ D, A i m * B m j := by
  calc (A * B) i j
      = (A * (e * B)) i j := by rw [heB]
    _ = ∑ p : Q, A i p * (∑ q : Q, e p q * B q j) := by
        simp [Matrix.mul_apply]
    _ = ∑ p : Q, A i p * (∑ q : Q, (∑ m ∈ D, e p m * e m q) * B q j) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hdecomp p q]
    _ = ∑ p : Q, ∑ q : Q, ∑ m ∈ D, (A i p * e p m) * (e m q * B q j) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = ∑ m ∈ D, ∑ p : Q, ∑ q : Q, (A i p * e p m) * (e m q * B q j) := by
        calc ∑ p : Q, ∑ q : Q, ∑ m ∈ D, (A i p * e p m) * (e m q * B q j)
            = ∑ p : Q, ∑ m ∈ D, ∑ q : Q, (A i p * e p m) * (e m q * B q j) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ m ∈ D, ∑ p : Q, ∑ q : Q, (A i p * e p m) * (e m q * B q j) :=
              Finset.sum_comm
    _ = ∑ m ∈ D, (∑ p : Q, A i p * e p m) * (∑ q : Q, e m q * B q j) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        exact (Finset.sum_mul_sum Finset.univ Finset.univ
          (fun p => A i p * e p m) (fun q => e m q * B q j)).symm
    _ = ∑ m ∈ D, A i m * B m j := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Matrix.mul_apply, ← Matrix.mul_apply, hAe, heB]

private lemma group_elem_sum_diag_eq {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e g h : Matrix Q Q ℕ) (D : Finset Q)
    (hdecomp : ∀ p q, e p q = ∑ m ∈ D, e p m * e m q)
    (hdiag : ∀ k ∈ D, ∀ l ∈ D, e k l = if k = l then 1 else 0)
    (hge : g * e = g) (heg : e * g = g)
    (hhe : h * e = h) (heh : e * h = h)
    (hgh : g * h = e) (hhg : h * g = e) :
    ∑ k ∈ D, ∑ m ∈ D, g k m = D.card := by
  have hcol_ge : ∀ m ∈ D, 1 ≤ (∑ k ∈ D, g k m) * (∑ l ∈ D, h m l) := by
    intro m hm
    have h1 : ∑ k ∈ D, h m k * g k m = 1 := by
      calc ∑ k ∈ D, h m k * g k m
          = (h * g) m m := (mul_eq_sum_over_diag e D hdecomp h g hhe heg m m).symm
        _ = e m m := by rw [hhg]
        _ = 1 := by rw [hdiag m hm m hm, ite_eq_left rfl]
    have hne : (∑ k ∈ D, h m k * g k m) ≠ 0 := by omega
    obtain ⟨k₀, hk₀, hk₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hg_pos : 1 ≤ g k₀ m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hk₀_ne)
    have hh_pos : 1 ≤ h m k₀ := Nat.pos_of_ne_zero (left_ne_zero_of_mul hk₀_ne)
    have hsum_g : 1 ≤ ∑ k ∈ D, g k m :=
      le_trans hg_pos (Finset.single_le_sum (f := fun k => g k m)
        (fun _ _ => Nat.zero_le _) hk₀)
    have hsum_h : 1 ≤ ∑ l ∈ D, h m l :=
      le_trans hh_pos (Finset.single_le_sum (f := fun l => h m l)
        (fun _ _ => Nat.zero_le _) hk₀)
    exact Nat.mul_pos hsum_g hsum_h
  have hsum_eq : ∑ m ∈ D, (∑ k ∈ D, g k m) * (∑ l ∈ D, h m l) = ∑ _m ∈ D, 1 := by
    calc ∑ m ∈ D, (∑ k ∈ D, g k m) * (∑ l ∈ D, h m l)
        = ∑ m ∈ D, ∑ k ∈ D, ∑ l ∈ D, g k m * h m l := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul_sum]
      _ = ∑ k ∈ D, ∑ m ∈ D, ∑ l ∈ D, g k m * h m l := Finset.sum_comm
      _ = ∑ k ∈ D, ∑ l ∈ D, ∑ m ∈ D, g k m * h m l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k ∈ D, ∑ l ∈ D, e k l := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [← mul_eq_sum_over_diag e D hdecomp g h hge heh k l, hgh]
      _ = ∑ k ∈ D, ∑ l ∈ D, (if k = l then 1 else 0) := by
          refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
          exact hdiag k hk l hl
      _ = ∑ _k ∈ D, 1 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_ite_eq, ite_eq_left hk]
  have hall_one : ∀ m ∈ D, (∑ k ∈ D, g k m) * (∑ l ∈ D, h m l) = 1 := by
    have hiff := (Finset.sum_eq_sum_iff_of_le (s := D)
      (f := fun _ => (1 : ℕ))
      (g := fun m => (∑ k ∈ D, g k m) * (∑ l ∈ D, h m l)) hcol_ge).mp hsum_eq.symm
    intro m hm
    exact (hiff m hm).symm
  have hg_one : ∀ m ∈ D, ∑ k ∈ D, g k m = 1 := by
    intro m hm
    have h1 : ∑ k ∈ D, h m k * g k m = 1 := by
      calc ∑ k ∈ D, h m k * g k m
          = (h * g) m m := (mul_eq_sum_over_diag e D hdecomp h g hhe heg m m).symm
        _ = e m m := by rw [hhg]
        _ = 1 := by rw [hdiag m hm m hm, ite_eq_left rfl]
    have hne : (∑ k ∈ D, h m k * g k m) ≠ 0 := by omega
    obtain ⟨k₀, hk₀, hk₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hg_pos : 1 ≤ g k₀ m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hk₀_ne)
    have hh_pos : 1 ≤ h m k₀ := Nat.pos_of_ne_zero (left_ne_zero_of_mul hk₀_ne)
    have hsum_g : 1 ≤ ∑ k ∈ D, g k m :=
      le_trans hg_pos (Finset.single_le_sum (f := fun k => g k m)
        (fun _ _ => Nat.zero_le _) hk₀)
    have hsum_h : 1 ≤ ∑ l ∈ D, h m l :=
      le_trans hh_pos (Finset.single_le_sum (f := fun l => h m l)
        (fun _ _ => Nat.zero_le _) hk₀)
    have hle : ∑ k ∈ D, g k m ≤ 1 := by
      calc ∑ k ∈ D, g k m
          = (∑ k ∈ D, g k m) * 1 := (mul_one _).symm
        _ ≤ (∑ k ∈ D, g k m) * (∑ l ∈ D, h m l) := Nat.mul_le_mul_left _ hsum_h
        _ = 1 := hall_one m hm
    omega
  calc ∑ k ∈ D, ∑ m ∈ D, g k m
      = ∑ m ∈ D, ∑ k ∈ D, g k m := Finset.sum_comm
    _ = ∑ _m ∈ D, 1 := Finset.sum_congr rfl hg_one
    _ = D.card := by simp

end GroupDiagSum

theorem exists_row_col_const_sum
    {A Q : Type*} [Fintype Q] [DecidableEq Q]
    (μ : List A → Matrix Q Q ℕ)
    (hμ_nil : μ [] = 1)
    (hμ_append : ∀ u v : List A, μ (u ++ v) = μ u * μ v)
    (hμ_le_one : ∀ w p q, μ w p q ≤ 1)
    (hμ_ne_zero : ∀ w, μ w ≠ 0) :
    ∃ (d : ℕ) (r c : Q → ℕ), 1 ≤ d ∧
      ∀ w : List A, (∑ p : Q, ∑ q : Q, r p * μ w p q * c q) = d := by
  let S : Set (Matrix Q Q ℕ) := Set.range μ
  have hS_fin : S.Finite :=
    (finite_zero_one_matrices Q).subset (by rintro _ ⟨w, rfl⟩ p q; exact hμ_le_one w p q)
  have hS_one : (1 : Matrix Q Q ℕ) ∈ S := ⟨[], hμ_nil⟩
  have hS_mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨u ++ v, hμ_append u v⟩
  obtain ⟨J, hJ, hJ_min⟩ := exists_minimal_twoSidedIdeal S hS_fin hS_one hS_mul
  have hJ_fin : J.Finite := hS_fin.subset hJ.1
  have hJ_mul : ∀ a ∈ J, ∀ b ∈ J, a * b ∈ J := fun a ha b hb => hJ.2.2.1 a (hJ.1 ha) b hb
  obtain ⟨a₀, ha₀⟩ := hJ.2.1
  obtain ⟨k, _, heJ, hee⟩ := exists_idempotent_pow J hJ_fin hJ_mul a₀ ha₀
  set e := a₀ ^ k
  have heS : e ∈ S := hJ.1 heJ
  rcases heS with ⟨w₀, hw₀⟩
  have he_le : ∀ p q, e p q ≤ 1 := fun p q => hw₀ ▸ hμ_le_one w₀ p q
  have he_ne : e ≠ 0 := hw₀ ▸ hμ_ne_zero w₀
  obtain ⟨hD_nonempty, hdecomp, hdiag⟩ := idempotent_zero_one_diag_decomp e hee he_le he_ne
  let D : Finset Q := Finset.univ.filter (fun i => e i i = 1)
  have hinv := local_group_has_inv S J hJ hS_fin hJ_min e heJ hee
  refine ⟨D.card, (fun p => ∑ i ∈ D, e i p), (fun q => ∑ j ∈ D, e q j),
    Finset.one_le_card.mpr hD_nonempty, ?_⟩
  intro w
  let g := e * μ w * e
  have hμwS : μ w ∈ S := ⟨w, rfl⟩
  have hgJ : g ∈ J := hJ.2.2.2 _ (hJ.2.2.2 _ heJ _ hμwS) _ (hJ.1 heJ)
  have heg : e * g = g := by simp [g, ← mul_assoc, hee]
  have hge : g * e = g := by simp [g, mul_assoc, hee]
  obtain ⟨h, hhG, hgh, hhg⟩ := hinv g ⟨hgJ, heg, hge⟩
  have hconst : ∑ i ∈ D, ∑ j ∈ D, g i j = D.card :=
    group_elem_sum_diag_eq e g h D hdecomp hdiag hge heg hhG.2.2 hhG.2.1 hgh hhg
  calc ∑ p : Q, ∑ q : Q, (∑ i ∈ D, e i p) * μ w p q * (∑ j ∈ D, e q j)
      = ∑ p : Q, ∑ q : Q, ∑ i ∈ D, ∑ j ∈ D, e i p * μ w p q * e q j := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i ∈ D, ∑ j ∈ D, ∑ p : Q, ∑ q : Q, e i p * μ w p q * e q j := by
        calc ∑ p : Q, ∑ q : Q, ∑ i ∈ D, ∑ j ∈ D, e i p * μ w p q * e q j
            = ∑ p : Q, ∑ i ∈ D, ∑ q : Q, ∑ j ∈ D, e i p * μ w p q * e q j :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p : Q, ∑ i ∈ D, ∑ j ∈ D, ∑ q : Q, e i p * μ w p q * e q j :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ i ∈ D, ∑ p : Q, ∑ j ∈ D, ∑ q : Q, e i p * μ w p q * e q j :=
              Finset.sum_comm
          _ = ∑ i ∈ D, ∑ j ∈ D, ∑ p : Q, ∑ q : Q, e i p * μ w p q * e q j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i ∈ D, ∑ j ∈ D, g i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [g, Matrix.mul_apply]
        calc ∑ p : Q, ∑ q : Q, e i p * μ w p q * e q j
            = ∑ q : Q, ∑ p : Q, e i p * μ w p q * e q j := Finset.sum_comm
          _ = ∑ q : Q, (∑ p : Q, e i p * μ w p q) * e q j := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul]
    _ = D.card := hconst

end ReutenauerFactorization
