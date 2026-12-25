module

public import BinaryTransfer.Foundation.Defs

@[expose] public section

/-!
# Empty and unary alphabets

Every factor of an ordered factorization on a subsingleton alphabet is free.
-/

set_option autoImplicit false

namespace BinaryTransfer.Foundation

section AlphabetLowerBound

/-- On an empty or unary alphabet (`Subsingleton A`), any two words of the same length are equal. -/
theorem list_eq_of_length_eq_of_subsingleton {A : Type*} [Subsingleton A]
    {u v : List A} (h : u.length = v.length) : u = v := by
  apply List.ext_getElem h
  intro _ _ _
  exact Subsingleton.elim _ _

/-- On `Subsingleton A`, any two words commute (`u ++ v = v ++ u`). -/
theorem list_append_comm_of_subsingleton {A : Type*} [Subsingleton A] (u v : List A) :
    u ++ v = v ++ u :=
  list_eq_of_length_eq_of_subsingleton (by simp [Nat.add_comm])

private lemma flatten_ofFn_eq_of_eq_nil {A : Type*} {n : ℕ} (t : Fin n → List A) (i : Fin n)
    (hzero : ∀ j, j ≠ i → t j = []) : (List.ofFn t).flatten = t i := by
  have hmem : ∀ l : List (Fin n), i ∈ l → l.Nodup → (l.map t).flatten = t i := by
    intro l hl hnd
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.flatten_cons]
      rcases List.mem_cons.mp hl with rfl | hl'
      · have hnil : (l.map t).flatten = [] := by
          apply List.flatten_eq_nil_iff.mpr
          intro x hx
          rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
          exact hzero k (fun h => hnd.1 (h ▸ hk))
        rw [hnil, List.append_nil]
      · rw [hzero a (fun h => hnd.1 (h ▸ hl')), List.nil_append]
        exact ih hl' hnd.2
  simpa [List.ofFn_eq_map] using
    hmem (List.finRange n) (List.mem_finRange i) (List.nodup_finRange n)

/-- If `Subsingleton A` and two distinct indices `i ≠ j` of an `OrderedFactorization M` are both
nontrivial, we get a contradiction via a common nonzero length `r * s`. -/
theorem orderedFactorization_at_most_one_nontrivial_of_subsingleton
    {A : Type*} [Subsingleton A] {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) {i j : Fin n} (hij : i ≠ j)
    (hi : NontrivialSubmonoid (M i)) (hj : NontrivialSubmonoid (M j)) : False := by
  classical
  rcases hi with ⟨hiM, x, hxM, hx_ne⟩
  rcases hj with ⟨hjM, y, hyM, hy_ne⟩
  let u := wordPower x y.length
  let v := wordPower y x.length
  have huM : u ∈ M i := hiM.wordPower_mem hxM y.length
  have hvM : v ∈ M j := hjM.wordPower_mem hyM x.length
  have hu_ne : u ≠ [] := wordPower_ne_nil hx_ne (List.length_pos_iff.mpr hy_ne)
  have huv_len : u.length = v.length := by
    simp [u, v, Nat.mul_comm]
  have huv : u = v := list_eq_of_length_eq_of_subsingleton huv_len
  let t₁ : Fin n → List A := fun k => if k = i then u else []
  let t₂ : Fin n → List A := fun k => if k = j then v else []
  have ht₁M : ∀ k : Fin n, t₁ k ∈ M k := fun k => by
    dsimp [t₁]
    split_ifs with h
    · subst h; exact huM
    · exact (hM.isWordSubmonoid k).nil_mem
  have ht₂M : ∀ k : Fin n, t₂ k ∈ M k := fun k => by
    dsimp [t₂]
    split_ifs with h
    · subst h; exact hvM
    · exact (hM.isWordSubmonoid k).nil_mem
  have hflat₁ : (List.ofFn t₁).flatten = u := by
    simpa [t₁] using flatten_ofFn_eq_of_eq_nil t₁ i (fun k hk => ite_eq_right (fun h => absurd h hk))
  have hflat₂ : (List.ofFn t₂).flatten = v := by
    simpa [t₂] using flatten_ofFn_eq_of_eq_nil t₂ j (fun k hk => ite_eq_right (fun h => absurd h hk))
  have ht_eq : t₁ = t₂ := hM.unique ht₁M ht₂M (hflat₁.trans (huv.trans hflat₂.symm))
  have hi_eq := congrFun ht_eq i
  simp [t₁, t₂, hij] at hi_eq
  exact hu_ne hi_eq

/-- On any empty or unary alphabet (`Subsingleton A`), every nontrivial factor in an
ordered factorization equals `Set.univ`. -/
theorem orderedFactorization_nontrivial_eq_univ_of_subsingleton
    {A : Type*} [Subsingleton A] {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) {i : Fin n} (hi : NontrivialSubmonoid (M i)) :
    M i = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true]
  obtain ⟨t, ⟨htM, htflat⟩, _⟩ := hM.exists_unique w
  have ht_nil : ∀ j, j ≠ i → t j = [] := by
    intro j hj
    by_contra hne
    exact orderedFactorization_at_most_one_nontrivial_of_subsingleton hM hj
      ⟨hM.isWordSubmonoid j, t j, htM j, hne⟩ hi
  have hflat : (List.ofFn t).flatten = t i := by
    have hmem : ∀ l : List (Fin n), i ∈ l → l.Nodup →
        (∀ j, j ≠ i → t j = []) → (l.map t).flatten = t i := by
      intro l hl hnd hzero
      induction l with
      | nil => simp at hl
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.flatten_cons]
        rcases List.mem_cons.mp hl with rfl | hl'
        · have hnil : (l.map t).flatten = [] := by
            apply List.flatten_eq_nil_iff.mpr
            intro x hx
            rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
            exact hzero k (fun h => hnd.1 (h ▸ hk))
          rw [hnil, List.append_nil]
        · rw [hzero a (fun h => hnd.1 (h ▸ hl')), List.nil_append]
          exact ih hl' hnd.2
    simpa [List.ofFn_eq_map] using
      hmem (List.finRange n) (List.mem_finRange i) (List.nodup_finRange n) ht_nil
  rw [← htflat, hflat]
  exact htM i

/-- **Alphabet minimality (Section 5)**: on any empty or unary alphabet (`Subsingleton A`),
every ordered factorization has at most one nontrivial factor, and every factor is free. -/
theorem orderedFactorization_all_free_of_subsingleton
    {A : Type*} [Subsingleton A] {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) :
    (∀ i j : Fin n, NontrivialSubmonoid (M i) → NontrivialSubmonoid (M j) → i = j) ∧
      ∀ i : Fin n, IsFreeSubmonoid (M i) := by
  constructor
  · intro i j hi hj
    by_contra hij
    exact orderedFactorization_at_most_one_nontrivial_of_subsingleton hM hij hi hj
  · intro i
    by_cases hi : NontrivialSubmonoid (M i)
    · rw [orderedFactorization_nontrivial_eq_univ_of_subsingleton hM hi]
      exact isFreeSubmonoid_univ A
    · have htriv : M i = {[]} := by
        ext w
        refine ⟨fun hw => ?_, fun hw => ?_⟩
        · by_contra hne
          exact hi ⟨hM.isWordSubmonoid i, w, hw, hne⟩
        · rw [Set.mem_singleton_iff] at hw
          subst hw
          exact (hM.isWordSubmonoid i).nil_mem
      rw [htriv]
      exact isFreeSubmonoid_empty

end AlphabetLowerBound

end BinaryTransfer.Foundation
