import BinaryNonfreeFactorization.Binary

/-!
# Minimality and Extensions (Section 5 and Theorem 1)

This module formalizes Section 5 and Theorem 1 of the manuscript:
1. **Alphabet lower bound** (`orderedFactorization_all_free_of_subsingleton`):
   for any `Subsingleton A` (covering both empty and unary alphabets), every
   `OrderedFactorization M` has at most one nontrivial factor, and every factor `M i`
   is free (`IsFreeSubmonoid (M i)`).
2. **Factor-count lower bound** (`theorem_1_five_factors_necessary`):
   stability at the first two positions and reversal at the last two positions prove
   Krob's positional freeness results [3, Corollaries III.6, III.8, III.10, III.11].
   These positions exhaust any ordered product of at most four factors.
3. **Larger finite alphabets (`2 ≤ Fintype.card A`)**:
   picking two distinct letters `a ≠ b : A`, let `B = {a, b}`, `C = A \ B`, and `u = [a, b, a, a, b]`.
   We define the embedded 5-factor family `extFactor5`:
   - `N₁ = WordMonoid ({u} ∪ (B* \ uB*) C)` (equivalently `(B*C)* u*`),
   - `N₂, N₃, N₄, N₅` as images of `K₂, K₃, K₄, K₅` along the binary embedding `AB → A`.
   We prove that `{u} ∪ (B* \ uB*) C` is a regular prefix code (so `N₁` is free and regular),
   and that `extFactor5` is a 5-factor ordered factorization into nontrivial regular submonoids,
   four free and the middle (`N₃`) nonfree (`exists_five_factor_nonfree_of_two_le_card`).
4. **Arbitrary number of factors `n ≥ 5`**:
   given any regular code `X` with `d ∈ X` and `∃ d' ∈ X, d' ≠ d`, the split
   `X* = d* ((X \ {d}) d*)*` is unique (`wordMonoid_split_code_left`), and the right-hand
   generator set `X' = (X \ {d}) d*` is a regular code with at least two distinct generators
   `d'` and `d' ++ d`. Inducting on `n ≥ 5` with `OrderedFactorization.split_last` proves
   `exists_n_factor_nonfree_of_two_le_card`. The declaration `theorem_1_complete`
   packages the binary witness, both lower bounds and the general extension.
-/

set_option autoImplicit false

namespace BinaryNonfreeFactorization

open Computability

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
    simpa [t₁] using flatten_ofFn_eq_of_eq_nil t₁ i (fun k hk => if_neg hk)
  have hflat₂ : (List.ofFn t₂).flatten = v := by
    simpa [t₂] using flatten_ofFn_eq_of_eq_nil t₂ j (fun k hk => if_neg hk)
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

section LargerAlphabet

variable {A : Type*}

/-- Binary-to-`A` embedding sending `AB.a ↦ a₀` and `AB.b ↦ b₀`. -/
def embedAB (a₀ b₀ : A) : AB → A
  | .a => a₀
  | .b => b₀

theorem embedAB_injective {a₀ b₀ : A} (hab : a₀ ≠ b₀) :
    Function.Injective (embedAB a₀ b₀) := by
  rintro x y h
  cases x <;> cases y <;> simp [embedAB] at h ⊢
  · exact hab h
  · exact hab h.symm

/-- Binary subalphabet `B = {a₀, b₀}` words in `List A`: image of `Set.univ : Set (List AB)`
under `List.map (embedAB a₀ b₀)`. -/
def binWords (a₀ b₀ : A) : Set (List A) :=
  {w | ∀ c ∈ w, c = a₀ ∨ c = b₀}

/-- Complement letters `C = A \ {a₀, b₀}` as length-1 words. -/
def compLetters (a₀ b₀ : A) : Set (List A) :=
  {w | ∃ c : A, c ≠ a₀ ∧ c ≠ b₀ ∧ w = [c]}

/-- The first factor's prefix code `{u} ∪ (B* \ uB*) C`, where `u = [a₀, b₀, a₀, a₀, b₀]`. -/
def extPrefixCode (a₀ b₀ : A) : Set (List A) :=
  let u : List A := [a₀, b₀, a₀, a₀, b₀]
  {u} ∪ langMul (binWords a₀ b₀ \ langMul {u} (binWords a₀ b₀)) (compLetters a₀ b₀)

/-- Embedded five-factor family on `A` for distinct letters `a₀ ≠ b₀`. -/
def extFactor5 (a₀ b₀ : A) : Fin 5 → Set (List A)
  | 0 => WordMonoid (extPrefixCode a₀ b₀)
  | 1 => List.map (embedAB a₀ b₀) '' AB.K2
  | 2 => List.map (embedAB a₀ b₀) '' AB.K3
  | 3 => List.map (embedAB a₀ b₀) '' AB.K4
  | 4 => List.map (embedAB a₀ b₀) '' AB.K5

private lemma mem_binWords_of_map {a₀ b₀ : A} (w : List AB) :
    w.map (embedAB a₀ b₀) ∈ binWords a₀ b₀ := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
  cases x <;> simp [embedAB]

private lemma exists_map_of_mem_binWords {a₀ b₀ : A} {w : List A} (hw : w ∈ binWords a₀ b₀) :
    ∃ v : List AB, v.map (embedAB a₀ b₀) = w := by
  classical
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨v, hv⟩ := ih (fun x hx => hw x (by simp [hx]))
    rcases hw c (by simp) with rfl | rfl
    · exact ⟨AB.a :: v, by simp [embedAB, hv]⟩
    · exact ⟨AB.b :: v, by simp [embedAB, hv]⟩

private lemma not_mem_binWords_of_comp {a₀ b₀ : A} {v : List A} (hv : v ∈ compLetters a₀ b₀) :
    ∃ c, c ≠ a₀ ∧ c ≠ b₀ ∧ v = [c] := hv

private lemma binWords_append {a₀ b₀ : A} {u v : List A}
    (hu : u ∈ binWords a₀ b₀) (hv : v ∈ binWords a₀ b₀) : u ++ v ∈ binWords a₀ b₀ := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hu c hc
  · exact hv c hc

private lemma binWords_prefix {a₀ b₀ : A} {u v : List A} (huv : u <+: v) (hv : v ∈ binWords a₀ b₀) :
    u ∈ binWords a₀ b₀ := by
  rcases huv with ⟨s, rfl⟩
  exact fun c hc => hv c (by simp [hc])

private lemma binWords_comp_prefix_eq {a₀ b₀ : A}
    {p₁ p₂ : List A} (_hp₁ : p₁ ∈ binWords a₀ b₀) (hp₂ : p₂ ∈ binWords a₀ b₀)
    {c₁ c₂ : A} (hc₁a : c₁ ≠ a₀) (hc₁b : c₁ ≠ b₀) (_hc₂a : c₂ ≠ a₀) (_hc₂b : c₂ ≠ b₀)
    (hpref : p₁ ++ [c₁] <+: p₂ ++ [c₂]) :
    p₁ = p₂ ∧ c₁ = c₂ := by
  rcases hpref with ⟨s, hs⟩
  have hlen : p₁.length + 1 ≤ p₂.length + 1 := by
    have := congrArg List.length hs
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hp_len : p₁.length = p₂.length := by
    by_contra hne
    have hlt : p₁.length < p₂.length := by omega
    have hidx := congrArg (fun l : List A => l[p₁.length]?) hs
    have h1 : ((p₁ ++ [c₁]) ++ s)[p₁.length]? = some c₁ := by
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp
    have h2 : (p₂ ++ [c₂])[p₁.length]? = some (p₂[p₁.length]'hlt) := by
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    rw [h1, h2] at hidx
    have hc₁_eq : p₂[p₁.length]'hlt = c₁ := Option.some.inj hidx.symm
    rcases hp₂ _ (List.getElem_mem hlt) with h | h
    · exact hc₁a (hc₁_eq ▸ h)
    · exact hc₁b (hc₁_eq ▸ h)
  have h1 : p₁ ++ [c₁] = p₂ ++ [c₂] := by
    have hlen_s : s.length = 0 := by
      have := congrArg List.length hs
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero hlen_s
    simpa [hs0] using hs
  have hp_eq : p₁ = p₂ := List.append_inj_left h1 hp_len
  have hc_eq : [c₁] = [c₂] := List.append_inj_right h1 hp_len
  exact ⟨hp_eq, List.singleton_injective hc_eq⟩

theorem extPrefixCode_isPrefixCode {a₀ b₀ : A} (hab : a₀ ≠ b₀) :
    IsPrefixCode (extPrefixCode a₀ b₀) := by
  have _ := hab
  let u : List A := [a₀, b₀, a₀, a₀, b₀]
  have huB : u ∈ binWords a₀ b₀ := by
    intro c hc
    simp only [u, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨?_, ?_⟩
  · rintro x (rfl | ⟨p, _, v, hv, rfl⟩)
    · simp
    · rcases not_mem_binWords_of_comp hv with ⟨c, _, _, rfl⟩
      simp
  · rintro x hx y hy hpref
    rcases hx with rfl | ⟨p₁, ⟨hp₁B, hp₁u⟩, v₁, hv₁, rfl⟩
    · rcases hy with rfl | ⟨p₂, ⟨hp₂B, hp₂u⟩, v₂, hv₂, rfl⟩
      · rfl
      · exfalso
        rcases not_mem_binWords_of_comp hv₂ with ⟨c₂, hc₂a, hc₂b, rfl⟩
        rcases hpref with ⟨s, hs⟩
        have hs_ne : s ≠ [] := by
          intro hs0
          subst hs0
          rw [List.append_nil] at hs
          have hmem : c₂ ∈ u := by
            change c₂ ∈ [a₀, b₀, a₀, a₀, b₀]
            rw [hs]
            simp
          rcases huB c₂ hmem with h | h
          · exact hc₂a h
          · exact hc₂b h
        rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hs_ne) with ⟨d, dr, hdr⟩
        have hs_eq : s = dr.reverse ++ [d] := by
          have := congrArg List.reverse hdr
          simpa using this
        have hs_rev := congrArg List.reverse hs
        rw [hs_eq] at hs_rev
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.cons.injEq] at hs_rev
        have hp₂_eq : p₂ = u ++ dr.reverse := by
          have := congrArg List.reverse hs_rev.2
          simpa [u, List.reverse_append] using this.symm
        have hdrB : dr.reverse ∈ binWords a₀ b₀ := by
          intro c hc
          apply hp₂B
          rw [hp₂_eq]
          exact List.mem_append_right u hc
        exact hp₂u ⟨u, rfl, dr.reverse, hdrB, hp₂_eq.symm⟩
    · rcases hy with rfl | ⟨p₂, ⟨hp₂B, _⟩, v₂, hv₂, rfl⟩
      · exfalso
        rcases not_mem_binWords_of_comp hv₁ with ⟨c₁, hc₁a, hc₁b, rfl⟩
        rcases hpref with ⟨s, hs⟩
        have hc₁_mem : c₁ ∈ u := by
          change c₁ ∈ [a₀, b₀, a₀, a₀, b₀]
          rw [← hs]
          simp
        rcases huB c₁ hc₁_mem with h | h
        · exact hc₁a h
        · exact hc₁b h
      · rcases not_mem_binWords_of_comp hv₁ with ⟨c₁, hc₁a, hc₁b, rfl⟩
        rcases not_mem_binWords_of_comp hv₂ with ⟨c₂, hc₂a, hc₂b, rfl⟩
        obtain ⟨rfl, rfl⟩ := binWords_comp_prefix_eq hp₁B hp₂B hc₁a hc₁b hc₂a hc₂b hpref
        rfl

theorem extPrefixCode_isRegular [Fintype A] (a₀ b₀ : A) :
    Language.IsRegular (extPrefixCode a₀ b₀) := by
  classical
  have hB : Language.IsRegular (binWords a₀ b₀) := by
    have heq : binWords a₀ b₀ = WordMonoid ({[a₀], [b₀]} : Set (List A)) := by
      ext w
      constructor
      · intro hw
        induction w with
        | nil => exact nil_mem_wordMonoid _
        | cons c cs ih =>
          have hcs : cs ∈ WordMonoid ({[a₀], [b₀]} : Set (List A)) :=
            ih (fun x hx => hw x (by simp [hx]))
          rcases hw c (by simp) with rfl | rfl
          · exact append_mem_wordMonoid (mem_wordMonoid_of_mem (Set.mem_insert _ _)) hcs
          · exact append_mem_wordMonoid
              (mem_wordMonoid_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hcs
      · rintro ⟨ws, hws, rfl⟩ c hc
        rcases List.mem_flatten.mp hc with ⟨x, hx, hcx⟩
        rcases hws x hx with rfl | rfl <;> simp at hcx <;> simp [hcx]
    rw [heq]
    exact isRegular_wordMonoid (isRegular_finite (by simp : ({[a₀], [b₀]} : Set (List A)).Finite))
  have hC : Language.IsRegular (compLetters a₀ b₀) := by
    have hfin : (compLetters a₀ b₀).Finite := by
      refine ((Set.finite_univ : (Set.univ : Set A).Finite).image (fun c => [c])).subset ?_
      rintro w ⟨c, _, _, rfl⟩
      exact ⟨c, trivial, rfl⟩
    exact isRegular_finite hfin
  have hu : Language.IsRegular ({[a₀, b₀, a₀, a₀, b₀]} : Set (List A)) :=
    isRegular_singleton _
  exact isRegular_union hu (isRegular_langMul (isRegular_sdiff hB (isRegular_langMul hu hB)) hC)

private def splitLastC [DecidableEq A] (a₀ b₀ : A) (w : List A) : List A × List A :=
  match w with
  | [] => ([], [])
  | c :: rest =>
    let (p, q) := splitLastC a₀ b₀ rest
    if p = [] then
      if c = a₀ ∨ c = b₀ then ([], c :: rest) else ([c], rest)
    else (c :: p, q)

private lemma cons_mem_BCStar {a₀ b₀ : A} (c : A) {w : List A}
    (hw : w ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀))) (hw_ne : w ≠ []) :
    c :: w ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀)) := by
  classical
  by_cases hcb : c = a₀ ∨ c = b₀
  · obtain ⟨ws, hws, rfl⟩ := mem_wordMonoid_iff_nonempty.mp hw
    cases ws with
    | nil => exact absurd rfl hw_ne
    | cons x xs =>
      obtain ⟨p, hpB, v, hvC, rfl⟩ := (hws x (by simp)).1
      have hcpB : c :: p ∈ binWords a₀ b₀ := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hcb
        · exact hpB d hd
      have hcx : c :: (p ++ v) ∈ langMul (binWords a₀ b₀) (compLetters a₀ b₀) :=
        ⟨c :: p, hcpB, v, hvC, by simp⟩
      exact append_mem_wordMonoid (mem_wordMonoid_of_mem hcx)
        ⟨xs, fun z hz => (hws z (by simp [hz])).1, rfl⟩
  · push Not at hcb
    have hcC : [c] ∈ compLetters a₀ b₀ := ⟨c, hcb.1, hcb.2, rfl⟩
    have hcBC : [c] ∈ langMul (binWords a₀ b₀) (compLetters a₀ b₀) :=
      ⟨[], fun _ h => by simp at h, [c], hcC, rfl⟩
    exact append_mem_wordMonoid (mem_wordMonoid_of_mem hcBC) hw

private lemma splitLastC_spec [DecidableEq A] (a₀ b₀ : A) (w : List A) :
    (splitLastC a₀ b₀ w).1 ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀)) ∧
    (splitLastC a₀ b₀ w).2 ∈ binWords a₀ b₀ ∧
    (splitLastC a₀ b₀ w).1 ++ (splitLastC a₀ b₀ w).2 = w := by
  induction w with
  | nil =>
    exact ⟨nil_mem_wordMonoid _, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  | cons c rest ih =>
    rcases hsplit : splitLastC a₀ b₀ rest with ⟨p, q⟩
    rw [hsplit] at ih
    rcases ih with ⟨hpBC, hqB, hpq⟩
    simp only [splitLastC, hsplit]
    by_cases hp : p = []
    · simp only [hp, ↓reduceIte]
      have hrestB : rest ∈ binWords a₀ b₀ := by
        rw [hp, List.nil_append] at hpq
        rwa [← hpq]
      by_cases hcb : c = a₀ ∨ c = b₀
      · simp only [hcb, ↓reduceIte]
        refine ⟨nil_mem_wordMonoid _, fun d hd => ?_, rfl⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hcb
        · exact hrestB d hd
      · simp only [hcb, ↓reduceIte]
        push Not at hcb
        have hcC : [c] ∈ compLetters a₀ b₀ := ⟨c, hcb.1, hcb.2, rfl⟩
        have hcBC : [c] ∈ langMul (binWords a₀ b₀) (compLetters a₀ b₀) :=
          ⟨[], fun _ h => False.elim (List.not_mem_nil h), [c], hcC, rfl⟩
        exact ⟨mem_wordMonoid_of_mem hcBC, hrestB, rfl⟩
    · simp only [hp, ↓reduceIte]
      exact ⟨cons_mem_BCStar c hpBC hp, hqB, by simpa using congrArg (c :: ·) hpq⟩

private lemma exists_last_comp_of_mem_BCStar {a₀ b₀ : A} {p : List A}
    (hp : p ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀))) (hp_ne : p ≠ []) :
    ∃ r : List A, ∃ d : A, d ≠ a₀ ∧ d ≠ b₀ ∧ p = r ++ [d] := by
  obtain ⟨ws, hws, rfl⟩ := hp
  induction ws using List.reverseRecOn with
  | nil => exact absurd rfl hp_ne
  | append_singleton xs x _ =>
    obtain ⟨u, _, v, hv, hux⟩ := hws x (by simp)
    rcases not_mem_binWords_of_comp hv with ⟨d, hda, hdb, rfl⟩
    refine ⟨xs.flatten ++ u, d, hda, hdb, ?_⟩
    rw [List.flatten_append, List.flatten_singleton, ← hux, List.append_assoc]

private lemma BCStar_BStar_cancel_aux {a₀ b₀ : A} {p₁ q₁ p₂ q₂ c : List A}
    (hp₂ : p₂ ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀)))
    (hq₁ : q₁ ∈ binWords a₀ b₀)
    (hp : p₁ ++ c = p₂) (hq : q₁ = c ++ q₂) : c = [] := by
  by_contra hc
  have hp₂_ne : p₂ ≠ [] := by
    intro hnil
    rw [← hp, List.append_eq_nil_iff] at hnil
    exact hc hnil.2
  obtain ⟨r, d, hda, hdb, hr⟩ := exists_last_comp_of_mem_BCStar hp₂ hp₂_ne
  rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hc) with ⟨d', dr, hdr⟩
  have heq_rev := congrArg List.reverse (hr.symm.trans hp.symm)
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at heq_rev
  rw [hdr, List.cons_append] at heq_rev
  have hdd' : d = d' := (List.cons.inj heq_rev).1
  have hd_c : d ∈ c := by
    rw [← List.mem_reverse, hdr, ← hdd']
    simp
  have hd_q₁ : d ∈ q₁ := by
    rw [hq]
    exact List.mem_append_left q₂ hd_c
  rcases hq₁ d hd_q₁ with h | h
  · exact hda h
  · exact hdb h

/-- Unique cut after the last `C`-letter: `A* = (B* C)* B*`. -/
theorem exists_unique_split_BC_BStar (a₀ b₀ : A) (w : List A) :
    ∃! pq : List A × List A,
      pq.1 ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀)) ∧
      pq.2 ∈ binWords a₀ b₀ ∧
      pq.1 ++ pq.2 = w := by
  classical
  refine ⟨splitLastC a₀ b₀ w, splitLastC_spec a₀ b₀ w, ?_⟩
  rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁, hw₁⟩
  obtain ⟨hp₂, hq₂, hw₂⟩ := splitLastC_spec a₀ b₀ w
  rcases List.append_eq_append_iff.mp (hw₁.trans hw₂.symm) with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
  · have hc0 : c = [] := BCStar_BStar_cancel_aux hp₂ hq₁ hc1.symm hc2
    subst hc0
    simp only [List.append_nil, List.nil_append] at hc1 hc2
    exact Prod.ext hc1.symm hc2
  · have hc0 : c = [] := BCStar_BStar_cancel_aux hp₁ hq₂ hc1.symm hc2
    subst hc0
    simp only [List.append_nil, List.nil_append] at hc1 hc2
    exact Prod.ext hc1 hc2.symm

private lemma map_wordMonoid {B C : Type*} (f : B → C) (S : Set (List B)) :
    List.map f '' WordMonoid S = WordMonoid (List.map f '' S) := by
  ext w
  constructor
  · rintro ⟨u, ⟨ws, hws, rfl⟩, rfl⟩
    refine ⟨ws.map (List.map f), fun z hz => ?_, by simp [List.map_flatten]⟩
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact ⟨x, hws x hx, rfl⟩
  · rintro ⟨ws, hws, rfl⟩
    have hex : ∃ ws' : List (List B), (∀ x ∈ ws', x ∈ S) ∧ ws'.map (List.map f) = ws := by
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons z zs ih =>
        obtain ⟨x, hx, rfl⟩ := hws z (by simp)
        obtain ⟨zs', hzs', hmap⟩ := ih (fun w hw => hws w (by simp [hw]))
        refine ⟨x :: zs', fun w hw => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hx
        · exact hzs' w hw
    obtain ⟨ws', hws', rfl⟩ := hex
    exact ⟨ws'.flatten, ⟨ws', hws', rfl⟩, by simp [List.map_flatten]⟩

private lemma map_K1_eq {a₀ b₀ : A} :
    List.map (embedAB a₀ b₀) '' AB.K1 = WordMonoid ({[a₀, b₀, a₀, a₀, b₀]} : Set (List A)) := by
  rw [AB.K1, map_wordMonoid]
  congr 1
  ext w
  simp [embedAB]

private lemma BC_subset_wordMonoid_extPrefixCode {a₀ b₀ : A} :
    langMul (binWords a₀ b₀) (compLetters a₀ b₀) ⊆ WordMonoid (extPrefixCode a₀ b₀) := by
  classical
  let u : List A := [a₀, b₀, a₀, a₀, b₀]
  have huX : u ∈ extPrefixCode a₀ b₀ := Or.inl rfl
  rintro w ⟨p, hpB, v, hvC, rfl⟩
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    subst hn
    by_cases hpu : p ∈ langMul {u} (binWords a₀ b₀)
    · rcases hpu with ⟨u', hu', p', hp'B, rfl⟩
      simp only [Set.mem_singleton_iff] at hu'
      subst hu'
      have hlen : p'.length < (u ++ p').length := by
        simp only [u, List.length_append, List.length_cons, List.length_nil]
        omega
      have hrest : p' ++ v ∈ WordMonoid (extPrefixCode a₀ b₀) :=
        ih p'.length hlen p' hp'B rfl
      show (u ++ p') ++ v ∈ WordMonoid (extPrefixCode a₀ b₀)
      rw [List.append_assoc]
      exact append_mem_wordMonoid (mem_wordMonoid_of_mem huX) hrest
    · exact mem_wordMonoid_of_mem (Or.inr ⟨p, ⟨hpB, hpu⟩, v, hvC, rfl⟩)

/-- Absorbing leading `u*` into `(B* C)*`: every element of `(B* C)* u*` belongs to `WordMonoid (extPrefixCode a₀ b₀)`,
and `(extPrefixCode a₀ b₀)*` splits uniquely into `(B* C)* u*`. -/
theorem extFactor5_zero_split_unique {a₀ b₀ : A} (hab : a₀ ≠ b₀) :
    (∀ w ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀)),
      ∀ v ∈ List.map (embedAB a₀ b₀) '' AB.K1,
      w ++ v ∈ extFactor5 a₀ b₀ 0) ∧
    (∀ z ∈ extFactor5 a₀ b₀ 0, ∃! wv : List A × List A,
      wv.1 ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀)) ∧
      wv.2 ∈ List.map (embedAB a₀ b₀) '' AB.K1 ∧
      wv.1 ++ wv.2 = z) := by
  have _ := hab
  let u : List A := [a₀, b₀, a₀, a₀, b₀]
  have huX : u ∈ extPrefixCode a₀ b₀ := Or.inl rfl
  have huB : u ∈ binWords a₀ b₀ := by
    intro c hc
    simp only [u, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp
  have hBC_sub : WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀)) ⊆
      extFactor5 a₀ b₀ 0 :=
    wordMonoid_subset_of_isWordSubmonoid (isWordSubmonoid_wordMonoid _)
      BC_subset_wordMonoid_extPrefixCode
  have hK1_sub : List.map (embedAB a₀ b₀) '' AB.K1 ⊆ extFactor5 a₀ b₀ 0 := by
    rw [map_K1_eq]
    exact wordMonoid_mono (Set.singleton_subset_iff.mpr huX)
  have hB_sub : IsWordSubmonoid (binWords a₀ b₀) :=
    ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ _ => binWords_append⟩
  have hK1_sub_B : List.map (embedAB a₀ b₀) '' AB.K1 ⊆ binWords a₀ b₀ := by
    rw [map_K1_eq]
    apply wordMonoid_subset_of_isWordSubmonoid hB_sub
    rintro _ rfl
    exact huB
  refine ⟨?_, ?_⟩
  · intro w hw v hv
    exact append_mem_wordMonoid (hBC_sub hw) (hK1_sub hv)
  · intro z hz
    obtain ⟨ws, hws, rfl⟩ := hz
    have hex : ∃ w ∈ WordMonoid (langMul (binWords a₀ b₀) (compLetters a₀ b₀)),
        ∃ v ∈ List.map (embedAB a₀ b₀) '' AB.K1, w ++ v = ws.flatten := by
      induction ws using List.reverseRecOn with
      | nil =>
        refine ⟨[], nil_mem_wordMonoid _, [], ⟨[], nil_mem_wordMonoid _, rfl⟩, rfl⟩
      | append_singleton xs x ih =>
        obtain ⟨w, hw, v, hv, hflat⟩ := ih (fun y hy => hws y (by simp [hy]))
        rcases hws x (by simp) with rfl | ⟨p, ⟨hpB, _⟩, c, hcC, rfl⟩
        · refine ⟨w, hw, v ++ u, ?_, ?_⟩
          · rw [map_K1_eq] at hv ⊢
            exact append_mem_wordMonoid hv (mem_wordMonoid_of_mem rfl)
          · rw [List.flatten_append, List.flatten_singleton, ← List.append_assoc, hflat]
        · have hvB : v ∈ binWords a₀ b₀ := hK1_sub_B hv
          have hvpC : (v ++ p) ++ c ∈ langMul (binWords a₀ b₀) (compLetters a₀ b₀) :=
            ⟨v ++ p, binWords_append hvB hpB, c, hcC, rfl⟩
          refine ⟨w ++ ((v ++ p) ++ c), append_mem_wordMonoid hw (mem_wordMonoid_of_mem hvpC),
            [], ⟨[], nil_mem_wordMonoid _, rfl⟩, ?_⟩
          rw [List.append_nil, List.flatten_append, List.flatten_singleton]
          show w ++ ((v ++ p) ++ c) = xs.flatten ++ (p ++ c)
          rw [← hflat, List.append_assoc, List.append_assoc]
    obtain ⟨w, hw, v, hv, hflat⟩ := hex
    refine ⟨(w, v), ⟨hw, hv, hflat⟩, ?_⟩
    rintro ⟨w', v'⟩ ⟨hw', hv', hflat'⟩
    exact (exists_unique_split_BC_BStar a₀ b₀ ws.flatten).unique
      ⟨hw', hK1_sub_B hv', hflat'⟩ ⟨hw, hK1_sub_B hv, hflat⟩

theorem extFactor5_orderedFactorization {a₀ b₀ : A} (hab : a₀ ≠ b₀) :
    OrderedFactorization (extFactor5 a₀ b₀) := by
  have hinj : Function.Injective (embedAB a₀ b₀) := embedAB_injective hab
  have hsub : ∀ i : Fin 5, IsWordSubmonoid (extFactor5 a₀ b₀ i) := by
    intro i
    fin_cases i
    · exact isWordSubmonoid_wordMonoid _
    · exact isWordSubmonoid_map (embedAB a₀ b₀) (AB.factor2_isWordSubmonoid 1)
    · exact isWordSubmonoid_map (embedAB a₀ b₀) (AB.factor2_isWordSubmonoid 2)
    · exact isWordSubmonoid_map (embedAB a₀ b₀) (AB.factor2_isWordSubmonoid 3)
    · exact isWordSubmonoid_map (embedAB a₀ b₀) (AB.factor2_isWordSubmonoid 4)
  refine ⟨hsub, fun w => ?_⟩
  obtain ⟨⟨p, q⟩, ⟨hpBC, hqB, hpq⟩, hpq_uniq⟩ := exists_unique_split_BC_BStar a₀ b₀ w
  obtain ⟨q', hq'⟩ := exists_map_of_mem_binWords hqB
  obtain ⟨s, ⟨hsF, hsflat⟩, hs_uniq⟩ := AB.orderedFactorization_binary.2 q'
  let r : Fin 5 → List A := fun i => (s i).map (embedAB a₀ b₀)
  have hr_K1 : r 0 ∈ List.map (embedAB a₀ b₀) '' AB.K1 := ⟨s 0, hsF 0, rfl⟩
  let t : Fin 5 → List A := ![p ++ r 0, r 1, r 2, r 3, r 4]
  have ht_mem : ∀ i : Fin 5, t i ∈ extFactor5 a₀ b₀ i := by
    intro i
    fin_cases i
    · exact (extFactor5_zero_split_unique hab).1 p hpBC (r 0) hr_K1
    · exact ⟨s 1, hsF 1, rfl⟩
    · exact ⟨s 2, hsF 2, rfl⟩
    · exact ⟨s 3, hsF 3, rfl⟩
    · exact ⟨s 4, hsF 4, rfl⟩
  have hq_r : r 0 ++ r 1 ++ r 2 ++ r 3 ++ r 4 = q := by
    have hs5 : s 0 ++ s 1 ++ s 2 ++ s 3 ++ s 4 = q' := by
      simpa [flatten_ofFn_five] using hsflat
    have hmap := congrArg (List.map (embedAB a₀ b₀)) hs5
    simpa [r, List.map_append, hq'] using hmap
  have ht_flat : (List.ofFn t).flatten = w := by
    rw [flatten_ofFn_five]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    rw [← List.append_assoc (r 0), ← List.append_assoc (r 0 ++ r 1),
      ← List.append_assoc (r 0 ++ r 1 ++ r 2), hq_r, hpq]
  refine ⟨t, ⟨ht_mem, ht_flat⟩, ?_⟩
  rintro t' ⟨ht'_mem, ht'_flat⟩
  obtain ⟨⟨p', r0'⟩, ⟨hp'BC, hr0'_K1, hp'r0'⟩, _⟩ :=
    (extFactor5_zero_split_unique hab).2 (t' 0) (ht'_mem 0)
  obtain ⟨s0', hs0', hs0'_eq⟩ := hr0'_K1
  obtain ⟨s1', hs1', hs1'_eq⟩ := ht'_mem 1
  obtain ⟨s2', hs2', hs2'_eq⟩ := ht'_mem 2
  obtain ⟨s3', hs3', hs3'_eq⟩ := ht'_mem 3
  obtain ⟨s4', hs4', hs4'_eq⟩ := ht'_mem 4
  let s' : Fin 5 → List AB := ![s0', s1', s2', s3', s4']
  have hs'_mem : ∀ i : Fin 5, s' i ∈ AB.factor2 i := by
    intro i
    fin_cases i
    · exact hs0'
    · exact hs1'
    · exact hs2'
    · exact hs3'
    · exact hs4'
  let q'' : List A := (List.ofFn s').flatten.map (embedAB a₀ b₀)
  have hq''_eq : q'' = r0' ++ t' 1 ++ t' 2 ++ t' 3 ++ t' 4 := by
    simp only [q'', s', flatten_ofFn_five, List.map_append, hs0'_eq, hs1'_eq, hs2'_eq, hs3'_eq,
      hs4'_eq]
  have hq''_B : q'' ∈ binWords a₀ b₀ := mem_binWords_of_map _
  have hp'q'' : p' ++ q'' = w := by
    rw [hq''_eq]
    have hflat' : t' 0 ++ t' 1 ++ t' 2 ++ t' 3 ++ t' 4 = w := by
      simpa [flatten_ofFn_five] using ht'_flat
    rw [← hp'r0'] at hflat'
    simpa [List.append_assoc] using hflat'
  have hpq_eq : (p', q'') = (p, q) := hpq_uniq (p', q'') ⟨hp'BC, hq''_B, hp'q''⟩
  have hp'_eq : p' = p := congrArg Prod.fst hpq_eq
  have hq''_q : q'' = q := congrArg Prod.snd hpq_eq
  have hs'_flat : (List.ofFn s').flatten = q' :=
    List.map_injective_iff.mpr hinj (hq''_q.trans hq'.symm)
  have hs'_eq : s' = s := hs_uniq s' ⟨hs'_mem, hs'_flat⟩
  funext i
  fin_cases i
  · change t' 0 = p ++ r 0
    rw [← hp'r0', hp'_eq, ← hs0'_eq]
    exact congrArg (fun x => p ++ x.map (embedAB a₀ b₀)) (congrFun hs'_eq 0)
  · change t' 1 = r 1
    rw [← hs1'_eq]
    exact congrArg (List.map (embedAB a₀ b₀)) (congrFun hs'_eq 1)
  · change t' 2 = r 2
    rw [← hs2'_eq]
    exact congrArg (List.map (embedAB a₀ b₀)) (congrFun hs'_eq 2)
  · change t' 3 = r 3
    rw [← hs3'_eq]
    exact congrArg (List.map (embedAB a₀ b₀)) (congrFun hs'_eq 3)
  · change t' 4 = r 4
    rw [← hs4'_eq]
    exact congrArg (List.map (embedAB a₀ b₀)) (congrFun hs'_eq 4)

private lemma nontrivialSubmonoid_map {B C : Type*} (f : B → C) {M : Set (List B)}
    (hM : NontrivialSubmonoid M) : NontrivialSubmonoid (List.map f '' M) := by
  rcases hM with ⟨hsub, w, hw, hne⟩
  refine ⟨isWordSubmonoid_map f hsub, w.map f, ⟨w, hw, rfl⟩, ?_⟩
  simpa using hne

private lemma indecomposable_map {B C : Type*} {f : B → C} (hf : Function.Injective f)
    {M : Set (List B)} {w : List B} (hw : Indecomposable M w) :
    Indecomposable (List.map f '' M) (w.map f) := by
  refine ⟨⟨w, hw.mem, rfl⟩, by simpa using hw.ne_nil, ?_⟩
  rintro _ _ ⟨u, huM, rfl⟩ ⟨v, hvM, rfl⟩ hne_u hne_v heq
  have hu_ne : u ≠ [] := by simpa using hne_u
  have hv_ne : v ≠ [] := by simpa using hne_v
  have huv : u ++ v = w := List.map_injective_iff.mpr hf (by simpa [List.map_append] using heq)
  exact hw.no_split huM hvM hu_ne hv_ne huv

private lemma not_isFreeSubmonoid_map {B C : Type*} {f : B → C} (hf : Function.Injective f)
    {M : Set (List B)} (hnfree : ¬ IsFreeSubmonoid M) :
    ¬ IsFreeSubmonoid (List.map f '' M) := by
  intro hfree
  apply hnfree
  have hM_sub : IsWordSubmonoid M := by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw, hnil⟩ := hfree.1.nil_mem
      have hw0 : w = [] := List.map_eq_nil_iff.mp hnil
      exact hw0 ▸ hw
    · intro u v hu hv
      obtain ⟨w, hw, hw_eq⟩ := hfree.1.append_mem ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      have heq : w = u ++ v :=
        List.map_injective_iff.mpr hf (by simpa [List.map_append] using hw_eq)
      exact heq ▸ hw
  refine ⟨hM_sub, fun x hx => hx.ne_nil, ?_⟩
  intro ws₁ ws₂ h₁ h₂ hflat
  have h1' : ∀ z ∈ ws₁.map (List.map f), Indecomposable (List.map f '' M) z := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact indecomposable_map hf (h₁ x hx)
  have h2' : ∀ z ∈ ws₂.map (List.map f), Indecomposable (List.map f '' M) z := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact indecomposable_map hf (h₂ x hx)
  have hflat' : (ws₁.map (List.map f)).flatten = (ws₂.map (List.map f)).flatten := by
    simpa [List.map_flatten] using congrArg (List.map f) hflat
  have hmap := hfree.2.unique h1' h2' hflat'
  exact List.map_injective_iff.mpr (List.map_injective_iff.mpr hf) hmap

private lemma not_isFinitelyGenerated_map {B C : Type*} {f : B → C} (hf : Function.Injective f)
    {M : Set (List B)} (hM : IsWordSubmonoid M)
    (hinf : ({w | Indecomposable M w}).Infinite) :
    ¬ IsFinitelyGenerated (List.map f '' M) := by
  apply not_isFinitelyGenerated_of_infinite_indecomposables (isWordSubmonoid_map f hM)
  have himg : (List.map f '' {w | Indecomposable M w}).Infinite :=
    hinf.image (fun x _ y _ h => List.map_injective_iff.mpr hf h)
  refine himg.mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact indecomposable_map hf hw

/-- **General 5-factor construction (Section 5)**: for any finite alphabet `A` with `2 ≤ Fintype.card A`,
there exists a 5-factor ordered factorization of `A*` into nontrivial regular submonoids where
factors `0, 1, 3, 4` are free and factor `2` is nonfree (and not finitely generated). -/
theorem exists_five_factor_nonfree_of_two_le_card [Fintype A] (hcard : 2 ≤ Fintype.card A) :
    ∃ M : Fin 5 → Set (List A),
      OrderedFactorization M ∧
      (∀ i : Fin 5, NontrivialSubmonoid (M i)) ∧
      (∀ i : Fin 5, Language.IsRegular (M i)) ∧
      (∀ i : Fin 5, i ≠ 2 → IsFreeSubmonoid (M i)) ∧
      ¬ IsFreeSubmonoid (M 2) ∧
      ¬ IsFinitelyGenerated (M 2) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a₀, b₀, hab⟩ := exists_pair_ne A
  have hinj : Function.Injective (embedAB a₀ b₀) := embedAB_injective hab
  refine ⟨extFactor5 a₀ b₀, extFactor5_orderedFactorization hab, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨isWordSubmonoid_wordMonoid _, [a₀, b₀, a₀, a₀, b₀],
        mem_wordMonoid_of_mem (Or.inl rfl), by simp⟩
    · exact nontrivialSubmonoid_map (embedAB a₀ b₀) AB.K2_nontrivial
    · exact nontrivialSubmonoid_map (embedAB a₀ b₀) AB.K3_nontrivial
    · exact nontrivialSubmonoid_map (embedAB a₀ b₀) AB.K4_nontrivial
    · exact nontrivialSubmonoid_map (embedAB a₀ b₀) AB.K5_nontrivial
  · intro i
    fin_cases i
    · exact isRegular_wordMonoid (extPrefixCode_isRegular a₀ b₀)
    · exact isRegular_image_map hinj AB.K2_isRegular
    · exact isRegular_image_map hinj AB.K3_isRegular
    · exact isRegular_image_map hinj AB.K4_isRegular
    · exact isRegular_image_map hinj AB.K5_isRegular
  · intro i hi
    fin_cases i
    · exact (extPrefixCode_isPrefixCode hab).isCode.isFreeSubmonoid_wordMonoid
    · exact isFreeSubmonoid_map hinj AB.K2_isFree
    · exact absurd rfl hi
    · exact isFreeSubmonoid_map hinj AB.K4_isFree
    · exact isFreeSubmonoid_map hinj AB.K5_isFree
  · exact not_isFreeSubmonoid_map hinj AB.K3_not_isFreeSubmonoid
  · exact not_isFinitelyGenerated_map hinj
      (AB.KPreimage_isWordSubmonoid Sigma4.L4_isWordSubmonoid) AB.K3_infinite_indecomposables

end LargerAlphabet

section ArbitraryLengthExtension

variable {A : Type*}

/-- Right-factor splitting lemma (Section 5): if `X` is a regular code with `d ∈ X` and
`∃ d' ∈ X, d' ≠ d`, then `X' = (X \ {d}) d*` is a regular code with at least two distinct elements
(`d'` and `d' ++ d`), and `X*` splits uniquely as `d* (X')*`. -/
theorem split_regular_code_of_two_elements {X : Set (List A)}
    (hX_code : IsCode X) (hX_reg : Language.IsRegular X)
    {d : List A} (hd : d ∈ X) (hd2 : ∃ d' ∈ X, d' ≠ d) :
    let P := WordMonoid ({d} : Set (List A))
    let X' := langMul (X \ {d}) P
    let Q := WordMonoid X'
    IsCode X' ∧
    Language.IsRegular X' ∧
    NontrivialSubmonoid P ∧
    NontrivialSubmonoid Q ∧
    IsFreeSubmonoid P ∧
    IsFreeSubmonoid Q ∧
    Language.IsRegular P ∧
    Language.IsRegular Q ∧
    (∃ e₁ ∈ X', ∃ e₂ ∈ X', e₁ ≠ e₂) ∧
    (∀ w ∈ WordMonoid X, ∃! pq : List A × List A, pq.1 ∈ P ∧ pq.2 ∈ Q ∧ pq.1 ++ pq.2 = w) := by
  intro P X' Q
  have hd_ne : d ≠ [] := hX_code.ne_nil hd
  have hX'_code : IsCode X' := by
    refine ⟨?_, ?_⟩
    · rintro z ⟨x, ⟨hxX, _⟩, p, _, rfl⟩
      intro hnil
      exact hX_code.ne_nil hxX (List.append_eq_nil_iff.mp hnil).1
    · have hexpand : ∀ ws : List (List A), (∀ z ∈ ws, z ∈ X') →
          ∃ chunks : List (List (List A)),
            chunks.length = ws.length ∧
            (∀ i (hi : i < ws.length) (hic : i < chunks.length), chunks[i].flatten = ws[i]) ∧
            (∀ ch ∈ chunks, ∃ x ∈ X \ {d}, ∃ m : ℕ, ch = x :: List.replicate m d) := by
        intro ws hws
        induction ws with
        | nil => exact ⟨[], rfl, by simp, by simp⟩
        | cons z zs ih =>
          obtain ⟨x, hx, p, hp, rfl⟩ := hws z (by simp)
          obtain ⟨m, rfl⟩ := mem_wordMonoid_singleton_iff.mp hp
          obtain ⟨chunks, hlen, hflat, hshape⟩ := ih (fun w hw => hws w (by simp [hw]))
          refine ⟨(x :: List.replicate m d) :: chunks, by simp [hlen], ?_, ?_⟩
          · intro i hi hic
            cases i with
            | zero => simp [wordPower]
            | succ i =>
              simp only [List.length_cons] at hi hic
              simpa using hflat i (by omega) (by omega)
          · intro ch hch
            rcases List.mem_cons.mp hch with rfl | hch
            · exact ⟨x, hx, m, rfl⟩
            · exact hshape ch hch
      have huniq_chunks : ∀ cs₁ cs₂ : List (List (List A)),
          (∀ ch ∈ cs₁, ∃ x ∈ X \ {d}, ∃ m : ℕ, ch = x :: List.replicate m d) →
          (∀ ch ∈ cs₂, ∃ x ∈ X \ {d}, ∃ m : ℕ, ch = x :: List.replicate m d) →
          cs₁.flatten = cs₂.flatten → cs₁ = cs₂ := by
        intro cs₁ cs₂ hcs₁ hcs₂ heq
        induction cs₁ generalizing cs₂ with
        | nil =>
          cases cs₂ with
          | nil => rfl
          | cons c₂ cs₂' =>
            exfalso
            obtain ⟨x, _, m, rfl⟩ := hcs₂ c₂ (by simp)
            simp at heq
        | cons c₁ cs₁' ih =>
          cases cs₂ with
          | nil =>
            exfalso
            obtain ⟨x, _, m, rfl⟩ := hcs₁ c₁ (by simp)
            simp at heq
          | cons c₂ cs₂' =>
            obtain ⟨x₁, ⟨hx₁X, hx₁d⟩, m₁, rfl⟩ := hcs₁ c₁ (by simp)
            obtain ⟨x₂, ⟨hx₂X, hx₂d⟩, m₂, rfl⟩ := hcs₂ c₂ (by simp)
            simp only [List.flatten_cons, List.cons_append] at heq
            have heq_head : x₁ = x₂ := (List.cons.inj heq).1
            subst heq_head
            have htail : (List.replicate m₁ d ++ cs₁'.flatten) =
                (List.replicate m₂ d ++ cs₂'.flatten) := (List.cons.inj heq).2
            have hm_eq : m₁ = m₂ := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have h1 := congrArg (List.drop m₁) htail
                rw [List.drop_append_of_le_length (by simp), List.drop_replicate] at h1
                have hzero1 : m₁ - m₁ = 0 := Nat.sub_self m₁
                rw [hzero1, List.replicate_zero, List.nil_append] at h1
                have h2 : List.drop m₁ (List.replicate m₂ d ++ cs₂'.flatten) =
                    d :: (List.replicate (m₂ - m₁ - 1) d ++ cs₂'.flatten) := by
                  rw [List.drop_append, List.length_replicate]
                  have hsub1 : m₁ - m₂ = 0 := by omega
                  rw [hsub1, List.drop_zero, List.drop_replicate]
                  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m₂ - m₁ ≠ 0 by omega)
                  rw [hk, List.replicate_succ, List.cons_append]
                  simp
                rw [h2] at h1
                cases cs₁' with
                | nil => simp at h1
                | cons c₁' cs₁'' =>
                  obtain ⟨y₁, ⟨hy₁X, hy₁d⟩, n₁, rfl⟩ := hcs₁ c₁' (by simp)
                  simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h1
                  exact hy₁d h1.1
              · have h1 := congrArg (List.drop m₂) htail
                rw [List.drop_append_of_le_length (by simp; omega)] at h1
                have h2 : List.drop m₂ (List.replicate m₂ d ++ cs₂'.flatten) = cs₂'.flatten := by
                  rw [List.drop_append_of_le_length (by simp), List.drop_replicate]
                  have hzero2 : m₂ - m₂ = 0 := Nat.sub_self m₂
                  rw [hzero2, List.replicate_zero, List.nil_append]
                rw [h2] at h1
                have h3 : List.drop m₂ (List.replicate m₁ d) =
                    d :: List.replicate (m₁ - m₂ - 1) d := by
                  rw [List.drop_replicate]
                  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m₁ - m₂ ≠ 0 by omega)
                  rw [hk, List.replicate_succ]
                  simp
                rw [h3, List.cons_append] at h1
                cases cs₂' with
                | nil => simp at h1
                | cons c₂' cs₂'' =>
                  obtain ⟨y₂, ⟨hy₂X, hy₂d⟩, n₂, rfl⟩ := hcs₂ c₂' (by simp)
                  simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h1
                  exact hy₂d h1.1.symm
            subst hm_eq
            have hcs_eq : cs₁'.flatten = cs₂'.flatten := List.append_cancel_left htail
            have ih_res := ih cs₂' (fun ch hch => hcs₁ ch (by simp [hch]))
              (fun ch hch => hcs₂ ch (by simp [hch])) hcs_eq
            rw [ih_res]
      intro ws₁ ws₂ h₁ h₂ hflat
      obtain ⟨cs₁, hlen₁, hflat₁, hshape₁⟩ := hexpand ws₁ h₁
      obtain ⟨cs₂, hlen₂, hflat₂, hshape₂⟩ := hexpand ws₂ h₂
      have hmemX : ∀ cs : List (List (List A)),
          (∀ ch ∈ cs, ∃ x ∈ X \ {d}, ∃ m : ℕ, ch = x :: List.replicate m d) →
          ∀ x ∈ cs.flatten, x ∈ X := by
        intro cs hcs x hx
        rcases List.mem_flatten.mp hx with ⟨ch, hch, hxch⟩
        obtain ⟨x₀, ⟨hx₀X, _⟩, m, rfl⟩ := hcs ch hch
        rcases List.mem_cons.mp hxch with rfl | hxrep
        · exact hx₀X
        · simp only [List.mem_replicate] at hxrep
          exact hxrep.2 ▸ hd
      have hflateq : (cs₁.flatten).flatten = (cs₂.flatten).flatten := by
        have hfl : ∀ ws : List (List A), ∀ cs : List (List (List A)),
            cs.length = ws.length →
            (∀ i (hi : i < ws.length) (hic : i < cs.length), cs[i].flatten = ws[i]) →
            (cs.flatten).flatten = ws.flatten := by
          intro ws
          induction ws with
          | nil =>
            intro cs hlen _
            cases cs with
            | nil => rfl
            | cons _ _ => simp at hlen
          | cons z zs ih =>
            intro cs hlen hfi
            cases cs with
            | nil => simp at hlen
            | cons c cs' =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              simp only [List.flatten_cons, List.flatten_append]
              congr 1
              · exact hfi 0 (by simp) (by simp)
              · exact ih cs' hlen (fun i hi hic =>
                  hfi (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hic))
        rw [hfl ws₁ cs₁ hlen₁ hflat₁, hfl ws₂ cs₂ hlen₂ hflat₂, hflat]
      have hcs_flat : cs₁.flatten = cs₂.flatten :=
        hX_code.unique (hmemX cs₁ hshape₁) (hmemX cs₂ hshape₂) hflateq
      have hcs_eq : cs₁ = cs₂ := huniq_chunks cs₁ cs₂ hshape₁ hshape₂ hcs_flat
      have hcs_len : cs₁.length = cs₂.length := congrArg List.length hcs_eq
      apply List.ext_getElem (by omega)
      intro i hi₁ hi₂
      have h1i := hflat₁ i hi₁ (by omega)
      have h2i := hflat₂ i hi₂ (by omega)
      have hci : cs₁[i]'(by omega) = cs₂[i]'(by omega) := by simp [hcs_eq]
      rw [← h1i, ← h2i, hci]
  have hP_reg : Language.IsRegular P := isRegular_wordMonoid (isRegular_singleton d)
  have hX'_reg : Language.IsRegular X' :=
    isRegular_langMul (isRegular_sdiff hX_reg (isRegular_singleton d)) hP_reg
  have hQ_reg : Language.IsRegular Q := isRegular_wordMonoid hX'_reg
  obtain ⟨d', hd'X, hd'ne⟩ := hd2
  have hd'_mem_X' : d' ∈ X' :=
    ⟨d', ⟨hd'X, hd'ne⟩, [], nil_mem_wordMonoid _, by simp⟩
  have hd'd_mem_X' : d' ++ d ∈ X' :=
    ⟨d', ⟨hd'X, hd'ne⟩, d, mem_wordMonoid_of_mem (Set.mem_singleton d), rfl⟩
  have hd'_ne_d'd : d' ≠ d' ++ d := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_append] at hlen
    have : d.length = 0 := by omega
    exact hd_ne (List.eq_nil_of_length_eq_zero this)
  refine ⟨hX'_code, hX'_reg, ?_, ?_, ?_, ?_, hP_reg, hQ_reg, ?_, ?_⟩
  · exact ⟨isWordSubmonoid_wordMonoid _, d, mem_wordMonoid_of_mem (Set.mem_singleton d), hd_ne⟩
  · exact nontrivialSubmonoid_wordMonoid_iff.mpr ⟨d', hd'_mem_X', hX_code.ne_nil hd'X⟩
  · exact isFreeSubmonoid_singleton hd_ne
  · exact hX'_code.isFreeSubmonoid_wordMonoid
  · exact ⟨d', hd'_mem_X', d' ++ d, hd'd_mem_X', hd'_ne_d'd⟩
  · exact wordMonoid_split_code_left hX_code hd

/-- Inductive extension helper carrying the invariant that the last factor is `WordMonoid X`
for a regular code `X` containing at least two distinct elements. -/
theorem exists_add_five_factor_nonfree_with_last_code [Fintype A] (hcard : 2 ≤ Fintype.card A)
    (k : ℕ) :
    ∃ M : Fin (k + 5) → Set (List A),
      OrderedFactorization M ∧
      (∀ i : Fin (k + 5), NontrivialSubmonoid (M i)) ∧
      (∀ i : Fin (k + 5), Language.IsRegular (M i)) ∧
      (∀ i : Fin (k + 5), i ≠ ⟨2, by omega⟩ → IsFreeSubmonoid (M i)) ∧
      ¬ IsFreeSubmonoid (M ⟨2, by omega⟩) ∧
      ¬ IsFinitelyGenerated (M ⟨2, by omega⟩) ∧
      ∃ X : Set (List A), IsCode X ∧ Language.IsRegular X ∧
        (∃ d₁ ∈ X, ∃ d₂ ∈ X, d₁ ≠ d₂) ∧ M (Fin.last (k + 4)) = WordMonoid X := by
  induction k with
  | zero =>
    have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a₀, b₀, hab⟩ := exists_pair_ne A
    have hinj : Function.Injective (embedAB a₀ b₀) := embedAB_injective hab
    refine ⟨extFactor5 a₀ b₀, extFactor5_orderedFactorization hab, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨isWordSubmonoid_wordMonoid _, [a₀, b₀, a₀, a₀, b₀],
          mem_wordMonoid_of_mem (Or.inl rfl), by simp⟩
      · exact nontrivialSubmonoid_map (embedAB a₀ b₀) AB.K2_nontrivial
      · exact nontrivialSubmonoid_map (embedAB a₀ b₀) AB.K3_nontrivial
      · exact nontrivialSubmonoid_map (embedAB a₀ b₀) AB.K4_nontrivial
      · exact nontrivialSubmonoid_map (embedAB a₀ b₀) AB.K5_nontrivial
    · intro i
      fin_cases i
      · exact isRegular_wordMonoid (extPrefixCode_isRegular a₀ b₀)
      · exact isRegular_image_map hinj AB.K2_isRegular
      · exact isRegular_image_map hinj AB.K3_isRegular
      · exact isRegular_image_map hinj AB.K4_isRegular
      · exact isRegular_image_map hinj AB.K5_isRegular
    · intro i hi
      fin_cases i
      · exact (extPrefixCode_isPrefixCode hab).isCode.isFreeSubmonoid_wordMonoid
      · exact isFreeSubmonoid_map hinj AB.K2_isFree
      · exact absurd rfl hi
      · exact isFreeSubmonoid_map hinj AB.K4_isFree
      · exact isFreeSubmonoid_map hinj AB.K5_isFree
    · exact not_isFreeSubmonoid_map hinj AB.K3_not_isFreeSubmonoid
    · exact not_isFinitelyGenerated_map hinj
        (AB.KPreimage_isWordSubmonoid Sigma4.L4_isWordSubmonoid) AB.K3_infinite_indecomposables
    · let X₀ : Set (List A) := List.map (embedAB a₀ b₀) '' ({[AB.a], [AB.a, AB.a, AB.a, AB.b, AB.b]} : Set (List AB))
      refine ⟨X₀, AB.K5_gens_isSuffixCode.isCode.image_map hinj, ?_, ?_, ?_⟩
      · exact isRegular_image_map hinj (isRegular_finite (by simp : ({[AB.a], [AB.a, AB.a, AB.a, AB.b, AB.b]} : Set (List AB)).Finite))
      · refine ⟨[a₀], ⟨[AB.a], by simp, rfl⟩, [a₀, a₀, a₀, b₀, b₀],
          ⟨[AB.a, AB.a, AB.a, AB.b, AB.b], by simp, rfl⟩, ?_⟩
        simp
      · change List.map (embedAB a₀ b₀) '' AB.K5 = WordMonoid X₀
        exact map_wordMonoid (embedAB a₀ b₀) {[AB.a], [AB.a, AB.a, AB.a, AB.b, AB.b]}
  | succ k ih =>
    rcases ih with ⟨M, hM, hnt, hreg, hfree, hnfree, hnfg, X, hX_code, hX_reg, ⟨d, hd, d', hd', hne⟩, hlast⟩
    let P := WordMonoid ({d} : Set (List A))
    let X' := langMul (X \ {d}) P
    let Q := WordMonoid X'
    obtain ⟨hX'_code, hX'_reg, hP_nt, hQ_nt, hP_free, hQ_free, hP_reg, hQ_reg, hX'_two, hsplit⟩ :=
      split_regular_code_of_two_elements hX_code hX_reg hd ⟨d', hd', hne.symm⟩
    let M' : Fin (k + 6) → Set (List A) := Fin.snoc (Fin.snoc (Fin.init M) P) Q
    have hM'_init : ∀ i : Fin (k + 4), M' i.castSucc.castSucc = M i.castSucc := by
      intro i
      dsimp [M']
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      rfl
    have hM'_P : M' (Fin.castSucc (Fin.last (k + 4))) = P := by
      dsimp [M']
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    have hM'_Q : M' (Fin.last (k + 5)) = Q := by
      dsimp [M']
      rw [Fin.snoc_last]
    have hPQ_sub : ∀ p ∈ P, ∀ q ∈ Q, p ++ q ∈ M (Fin.last (k + 4)) := by
      intro p hp q hq
      rw [hlast]
      have hP_sub : P ⊆ WordMonoid X := wordMonoid_mono (Set.singleton_subset_iff.mpr hd)
      have hQ_sub : Q ⊆ WordMonoid X := by
        apply wordMonoid_subset_of_isWordSubmonoid (isWordSubmonoid_wordMonoid X)
        rintro z ⟨x, ⟨hx, _⟩, r, hr, rfl⟩
        exact append_mem_wordMonoid (mem_wordMonoid_of_mem hx) (hP_sub hr)
      exact append_mem_wordMonoid (hP_sub hp) (hQ_sub hq)
    have hsplit_M : ∀ w ∈ M (Fin.last (k + 4)), ∃! pq : List A × List A,
        pq.1 ∈ P ∧ pq.2 ∈ Q ∧ pq.1 ++ pq.2 = w := by
      intro w hw
      rw [hlast] at hw
      exact hsplit w hw
    have hM'_ord : OrderedFactorization M' :=
      hM.split_last P Q (isWordSubmonoid_wordMonoid _) (isWordSubmonoid_wordMonoid _)
        hPQ_sub hsplit_M
    have h2_eq : (⟨2, by omega⟩ : Fin (k + 6)) = (⟨2, by omega⟩ : Fin (k + 4)).castSucc.castSucc := rfl
    have hM'_2 : M' ⟨2, by omega⟩ = M ⟨2, by omega⟩ := by
      rw [h2_eq, hM'_init ⟨2, by omega⟩]
      rfl
    refine ⟨M', hM'_ord, ?_, ?_, ?_, ?_, ?_, X', hX'_code, hX'_reg, hX'_two, hM'_Q⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun r => ?_) j) i
      · rw [hM'_Q]; exact hQ_nt
      · rw [hM'_P]; exact hP_nt
      · rw [hM'_init r]; exact hnt r.castSucc
    · intro i
      refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun r => ?_) j) i
      · rw [hM'_Q]; exact hQ_reg
      · rw [hM'_P]; exact hP_reg
      · rw [hM'_init r]; exact hreg r.castSucc
    · intro i hi
      by_cases hiQ : i = Fin.last (k + 5)
      · rw [hiQ, hM'_Q]; exact hQ_free
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hiQ
        by_cases hjP : j = Fin.last (k + 4)
        · rw [hjP, hM'_P]; exact hP_free
        · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hjP
          rw [hM'_init r]
          apply hfree r.castSucc
          intro hr2
          apply hi
          ext
          exact (congrArg Fin.val hr2 : (r.castSucc : Fin (k + 5)).val = 2)
    · rw [hM'_2]; exact hnfree
    · rw [hM'_2]; exact hnfg

/-- Inductive extension to any number of factors `k + 5` (`n ≥ 5`):
there exists an ordered factorization of `A*` into `k + 5` nontrivial regular submonoids
where factor `2` is nonfree (and not finitely generated) and all other factors are free. -/
theorem exists_add_five_factor_nonfree_of_two_le_card [Fintype A] (hcard : 2 ≤ Fintype.card A)
    (k : ℕ) :
    ∃ M : Fin (k + 5) → Set (List A),
      OrderedFactorization M ∧
      (∀ i : Fin (k + 5), NontrivialSubmonoid (M i)) ∧
      (∀ i : Fin (k + 5), Language.IsRegular (M i)) ∧
      (∀ i : Fin (k + 5), i ≠ ⟨2, by omega⟩ → IsFreeSubmonoid (M i)) ∧
      ¬ IsFreeSubmonoid (M ⟨2, by omega⟩) ∧
      ¬ IsFinitelyGenerated (M ⟨2, by omega⟩) := by
  rcases exists_add_five_factor_nonfree_with_last_code hcard k with
    ⟨M, hM, hnt, hreg, hfree, hnfree, hnfg, _⟩
  exact ⟨M, hM, hnt, hreg, hfree, hnfree, hnfg⟩

/-- Arbitrary `n ≥ 5` formulation matching Theorem 1. -/
theorem exists_n_factor_nonfree_of_two_le_card [Fintype A] (hcard : 2 ≤ Fintype.card A)
    {n : ℕ} (hn : 5 ≤ n) :
    ∃ M : Fin n → Set (List A),
      OrderedFactorization M ∧
      (∀ i : Fin n, NontrivialSubmonoid (M i)) ∧
      (∀ i : Fin n, Language.IsRegular (M i)) ∧
      (∃! i : Fin n, ¬ IsFreeSubmonoid (M i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases exists_add_five_factor_nonfree_of_two_le_card hcard k with
    ⟨M, hM, hnt, hreg, hfree, hnfree, _⟩
  refine ⟨M, hM, hnt, hreg, ⟨2, by omega⟩, hnfree, ?_⟩
  intro j hj
  by_contra hne
  exact hj (hfree j hne)

end ArbitraryLengthExtension

section FiveFactorLowerBound

variable {A : Type*}

/-- Stability implies freeness for any word submonoid `M ⊆ A*` (no regularity assumption). -/
private theorem isFreeSubmonoid_of_stable_cond {M : Set (List A)} (hM : IsWordSubmonoid M)
    (hstab : ∀ p u q : List A, p ∈ M → p ++ u ∈ M → u ++ q ∈ M → q ∈ M → u ∈ M) :
    IsFreeSubmonoid M := by
  refine ⟨hM, fun _ hx => hx.ne_nil, ?_⟩
  intro ws₁
  induction ws₁ with
  | nil =>
    intro ws₂ _ h₂ heq
    cases ws₂ with
    | nil => rfl
    | cons y ys =>
      simp only [List.flatten_nil, List.flatten_cons] at heq
      have hy : y = [] := (List.append_eq_nil_iff.mp heq.symm).1
      exact absurd hy (h₂ y (by simp)).ne_nil
  | cons x₁ ws₁' ih =>
    intro ws₂ h₁ h₂ heq
    cases ws₂ with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil] at heq
      have hx : x₁ = [] := (List.append_eq_nil_iff.mp heq).1
      exact absurd hx (h₁ x₁ (by simp)).ne_nil
    | cons x₂ ws₂' =>
      simp only [List.flatten_cons] at heq
      have hx₁ : Indecomposable M x₁ := h₁ x₁ (by simp)
      have hx₂ : Indecomposable M x₂ := h₂ x₂ (by simp)
      have hws₁'_mem : ws₁'.flatten ∈ M :=
        hM.flatten_mem (fun w hw => (h₁ w (by simp [hw])).mem)
      have hws₂'_mem : ws₂'.flatten ∈ M :=
        hM.flatten_mem (fun w hw => (h₂ w (by simp [hw])).mem)
      rcases List.append_eq_append_iff.mp heq with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
      · by_cases hu_nil : u = []
        · subst hu_nil
          simp only [List.append_nil, List.nil_append] at hu1 hu2
          subst hu1
          congr 1
          exact ih ws₂' (fun w hw => h₁ w (by simp [hw]))
            (fun w hw => h₂ w (by simp [hw])) hu2
        · exfalso
          have hu_mem : u ∈ M := by
            apply hstab x₁ u ws₂'.flatten hx₁.mem
            · rw [← hu1]; exact hx₂.mem
            · rw [← hu2]; exact hws₁'_mem
            · exact hws₂'_mem
          exact hx₂.no_split hx₁.mem hu_mem hx₁.ne_nil hu_nil hu1.symm
      · by_cases hu_nil : u = []
        · subst hu_nil
          simp only [List.append_nil, List.nil_append] at hu1 hu2
          subst hu1
          congr 1
          exact ih ws₂' (fun w hw => h₁ w (by simp [hw]))
            (fun w hw => h₂ w (by simp [hw])) hu2.symm
        · exfalso
          have hu_mem : u ∈ M := by
            apply hstab x₂ u ws₁'.flatten hx₂.mem
            · rw [← hu1]; exact hx₁.mem
            · rw [← hu2]; exact hws₂'_mem
            · exact hws₁'_mem
          exact hx₁.no_split hx₂.mem hu_mem hx₂.ne_nil hu_nil hu1.symm

private theorem flatten_ofFn_single {n : ℕ} (i : Fin n) (w : List A) :
    (List.ofFn (fun j : Fin n => if j = i then w else [])).flatten = w := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [↓reduceIte, Fin.succ_ne_zero]
      simp
    · intro i'
      have h0ne : (0 : Fin (m + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      rw [if_neg h0ne, List.nil_append]
      have hfun : (fun j : Fin m => if j.succ = i'.succ then w else []) =
          (fun j : Fin m => if j = i' then w else []) := by
        funext j
        simp [Fin.succ_inj]
      rw [hfun, ih i']

private theorem flatten_ofFn_eq_of_eq_nil_except {n : ℕ} (t : Fin n → List A) (i : Fin n)
    (h : ∀ j : Fin n, j ≠ i → t j = []) :
    (List.ofFn t).flatten = t i := by
  have ht : t = fun j : Fin n => if j = i then t i else [] := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, h j hji]
  conv_lhs => rw [ht]
  exact flatten_ofFn_single i (t i)

private theorem flatten_ofFn_prepend_zero {n : ℕ} (hn : 0 < n) (p : List A) (t : Fin n → List A) :
    (List.ofFn (fun j : Fin n => if j = ⟨0, hn⟩ then p ++ t j else t j)).flatten =
      p ++ (List.ofFn t).flatten := by
  cases n with
  | zero => omega
  | succ m =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
    have h0 : (0 : Fin (m + 1)) = ⟨0, hn⟩ := rfl
    have htail : (fun j : Fin m => if j.succ = ⟨0, hn⟩ then p ++ t j.succ else t j.succ) =
        (fun j : Fin m => t j.succ) := by
      funext j
      exact if_neg (Fin.succ_ne_zero j)
    rw [if_pos h0, htail, List.append_assoc]

private theorem flatten_ofFn_prepend_one {n : ℕ} (hn : 1 < n) (p : List A) (t : Fin n → List A)
    (ht0 : t ⟨0, by omega⟩ = []) :
    (List.ofFn (fun j : Fin n => if j = ⟨1, hn⟩ then p ++ t j else t j)).flatten =
      p ++ (List.ofFn t).flatten := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      simp only [List.flatten_cons]
      have h0ne1 : (0 : Fin (k + 2)) ≠ ⟨1, hn⟩ := by
        intro h
        have hv := congrArg Fin.val h
        change 0 = 1 at hv
        omega
      have h1eq : (0 : Fin (k + 1)).succ = (⟨1, hn⟩ : Fin (k + 2)) := rfl
      have htail : (fun j : Fin k => if j.succ.succ = (⟨1, hn⟩ : Fin (k + 2)) then
          p ++ t j.succ.succ else t j.succ.succ) = (fun j : Fin k => t j.succ.succ) := by
        funext j
        have hne : j.succ.succ ≠ (⟨1, hn⟩ : Fin (k + 2)) := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_succ] at hv
          omega
        exact if_neg hne
      have ht0' : t (0 : Fin (k + 2)) = [] := ht0
      rw [if_neg h0ne1, if_pos h1eq, htail, ht0', List.nil_append, List.nil_append, List.append_assoc]

private theorem flatten_ofFn_rev_reverse {n : ℕ} (t : Fin n → List A) :
    (List.ofFn (fun i : Fin n => (t i.rev).reverse)).flatten = ((List.ofFn t).flatten).reverse := by
  induction n with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [List.ofFn_succ, List.flatten_cons]
    conv_rhs => rw [List.ofFn_succ', List.concat_eq_append, List.flatten_concat, List.reverse_append]
    simp only [Fin.rev_zero, Fin.rev_succ]
    congr 1
    exact ih (fun i : Fin m => t i.castSucc)

private theorem isWordSubmonoid_reverse {M : Set (List A)} (hM : IsWordSubmonoid M) :
    IsWordSubmonoid (List.reverse '' M) := by
  refine ⟨⟨[], hM.nil_mem, by simp⟩, ?_⟩
  rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  exact ⟨v ++ u, hM.append_mem hv hu, by simp⟩

/-- Reversing the order of factors and every word preserves `OrderedFactorization`. -/
theorem OrderedFactorization.reverse {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) :
    OrderedFactorization (fun i : Fin n => List.reverse '' M i.rev) := by
  refine ⟨fun i => isWordSubmonoid_reverse (hM.isWordSubmonoid i.rev), fun w => ?_⟩
  obtain ⟨t, ⟨htM, htflat⟩, htuniq⟩ := hM.exists_unique w.reverse
  refine ⟨fun i => (t i.rev).reverse, ⟨fun i => ⟨t i.rev, htM i.rev, rfl⟩, ?_⟩, ?_⟩
  · rw [flatten_ofFn_rev_reverse, htflat, List.reverse_reverse]
  · rintro s ⟨hsM, hsflat⟩
    let s' : Fin n → List A := fun i => (s i.rev).reverse
    have hs'M : ∀ i : Fin n, s' i ∈ M i := by
      intro i
      rcases hsM i.rev with ⟨u, hu, heq⟩
      have : s' i = u := by
        dsimp only [s']
        rw [← heq, List.reverse_reverse]
      rw [this]
      simpa using hu
    have hs'flat : (List.ofFn s').flatten = w.reverse := by
      have h := flatten_ofFn_rev_reverse s
      rw [hsflat] at h
      exact h
    have hs'eq : s' = t := htuniq s' ⟨hs'M, hs'flat⟩
    funext i
    have h1 := congrFun hs'eq i.rev
    dsimp only [s'] at h1
    rw [Fin.rev_rev] at h1
    rw [← h1, List.reverse_reverse]

private theorem OrderedFactorization.stable_zero {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) (hn : 0 < n) :
    ∀ p u q : List A, p ∈ M ⟨0, hn⟩ → p ++ u ∈ M ⟨0, hn⟩ →
      u ++ q ∈ M ⟨0, hn⟩ → q ∈ M ⟨0, hn⟩ → u ∈ M ⟨0, hn⟩ := by
  intro p u _ hp hpu _ _
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨t, ⟨htM, htflat⟩, _⟩ := hM.exists_unique u
  let t₁ : Fin n → List A := fun j => if j = i0 then p ++ t j else t j
  let t₂ : Fin n → List A := fun j => if j = i0 then p ++ u else []
  have ht₁M : ∀ j : Fin n, t₁ j ∈ M j := by
    intro j
    dsimp only [t₁]
    split_ifs with h
    · subst h; exact (hM.isWordSubmonoid i0).append_mem hp (htM i0)
    · exact htM j
  have ht₂M : ∀ j : Fin n, t₂ j ∈ M j := by
    intro j
    dsimp only [t₂]
    split_ifs with h
    · subst h; exact hpu
    · exact (hM.isWordSubmonoid j).nil_mem
  have hflat : (List.ofFn t₁).flatten = (List.ofFn t₂).flatten := by
    rw [flatten_ofFn_prepend_zero hn p t, htflat, flatten_ofFn_single]
  have heq : t₁ = t₂ := hM.unique ht₁M ht₂M hflat
  have htail : ∀ j : Fin n, j ≠ i0 → t j = [] := by
    intro j hj
    have h1 := congrFun heq j
    dsimp only [t₁, t₂] at h1
    simp [hj] at h1
    exact h1
  have hu : u = t i0 := by
    rw [← htflat, flatten_ofFn_eq_of_eq_nil_except t i0 htail]
  rw [hu]
  exact htM i0

private theorem OrderedFactorization.stable_one {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) (hn : 1 < n) :
    ∀ p u q : List A, p ∈ M ⟨1, hn⟩ → p ++ u ∈ M ⟨1, hn⟩ →
      u ++ q ∈ M ⟨1, hn⟩ → q ∈ M ⟨1, hn⟩ → u ∈ M ⟨1, hn⟩ := by
  intro p u q hp hpu huq _
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, hn⟩
  obtain ⟨t, ⟨htM, htflat⟩, _⟩ := hM.exists_unique u
  -- Write `u = t i0 ++ tail_u`, where `tail_u` is the concatenation of `t 1, ..., t (n-1)`.
  have hsplit : u = t i0 ++ (List.ofFn (fun j : Fin n => if j = i0 then [] else t j)).flatten := by
    cases n with
    | zero => omega
    | succ m =>
      rw [← htflat, List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
      have h0 : (0 : Fin (m + 1)) = i0 := rfl
      have htail : (fun j : Fin m => if j.succ = i0 then [] else t j.succ) =
          (fun j : Fin m => t j.succ) := by
        funext j
        have hne : j.succ ≠ i0 := Fin.succ_ne_zero j
        simp [hne]
      rw [htail]
      simp [h0]
  set tail_u := (List.ofFn (fun j : Fin n => if j = i0 then [] else t j)).flatten
  -- Step 1: Show `t i0 = []` by factoring `tail_u ++ q` and comparing `(t i0 ++ s i0, s 1, ...)` with `(u ++ q)` at `i1`.
  obtain ⟨s, ⟨hsM, hsflat⟩, _⟩ := hM.exists_unique (tail_u ++ q)
  let s₁ : Fin n → List A := fun j => if j = i0 then t i0 ++ s j else s j
  let s₂ : Fin n → List A := fun j => if j = i1 then u ++ q else []
  have hs₁M : ∀ j : Fin n, s₁ j ∈ M j := by
    intro j
    dsimp only [s₁]
    split_ifs with h
    · subst h; exact (hM.isWordSubmonoid i0).append_mem (htM i0) (hsM i0)
    · exact hsM j
  have hs₂M : ∀ j : Fin n, s₂ j ∈ M j := by
    intro j
    dsimp only [s₂]
    split_ifs with h
    · subst h; exact huq
    · exact (hM.isWordSubmonoid j).nil_mem
  have hsflat_eq : (List.ofFn s₁).flatten = (List.ofFn s₂).flatten := by
    rw [flatten_ofFn_prepend_zero (by omega) (t i0) s, hsflat, flatten_ofFn_single,
      ← List.append_assoc, ← hsplit]
  have hseq : s₁ = s₂ := hM.unique hs₁M hs₂M hsflat_eq
  have ht0_nil : t i0 = [] := by
    have h0 := congrFun hseq i0
    dsimp only [s₁, s₂] at h0
    have hne : i0 ≠ i1 := by
      intro h
      have hv := congrArg Fin.val h
      change 0 = 1 at hv
      omega
    simp [hne] at h0
    exact h0.1
  -- Step 2: With `t i0 = []`, compare `(p ++ t i1)` at `i1` with `(p ++ u)` at `i1`.
  let r₁ : Fin n → List A := fun j => if j = i1 then p ++ t j else t j
  let r₂ : Fin n → List A := fun j => if j = i1 then p ++ u else []
  have hr₁M : ∀ j : Fin n, r₁ j ∈ M j := by
    intro j
    dsimp only [r₁]
    split_ifs with h
    · subst h; exact (hM.isWordSubmonoid i1).append_mem hp (htM i1)
    · exact htM j
  have hr₂M : ∀ j : Fin n, r₂ j ∈ M j := by
    intro j
    dsimp only [r₂]
    split_ifs with h
    · subst h; exact hpu
    · exact (hM.isWordSubmonoid j).nil_mem
  have hrflat_eq : (List.ofFn r₁).flatten = (List.ofFn r₂).flatten := by
    rw [flatten_ofFn_prepend_one hn p t ht0_nil, htflat, flatten_ofFn_single]
  have hreq : r₁ = r₂ := hM.unique hr₁M hr₂M hrflat_eq
  have htail : ∀ j : Fin n, j ≠ i1 → t j = [] := by
    intro j hj
    have h1 := congrFun hreq j
    dsimp only [r₁, r₂] at h1
    simp [hj] at h1
    exact h1
  have hu : u = t i1 := by
    rw [← htflat, flatten_ofFn_eq_of_eq_nil_except t i1 htail]
  rw [hu]
  exact htM i1

/-- **Krob's positional freeness (first two factors)**:
In any ordered factorization `A* = M₀ ··· M_{n-1}` (with no regularity or finiteness assumption),
the first two factors (`i.val < 2`) are always free submonoids. -/
theorem orderedFactorization_isFree_of_lt_two {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) {i : Fin n} (hi : i.val < 2) :
    IsFreeSubmonoid (M i) := by
  apply isFreeSubmonoid_of_stable_cond (hM.isWordSubmonoid i)
  have hv : i.val = 0 ∨ i.val = 1 := by omega
  rcases hv with h0 | h1
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi0]
    exact hM.stable_zero (by omega)
  · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
    rw [hi1]
    exact hM.stable_one (by omega)

/-- **Krob's positional freeness (last two factors)**:
In any ordered factorization `A* = M₀ ··· M_{n-1}` (with no regularity or finiteness assumption),
the last two factors (`n ≤ i.val + 2`) are always free submonoids. -/
theorem orderedFactorization_isFree_of_last_two {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) {i : Fin n} (hi : n ≤ i.val + 2) :
    IsFreeSubmonoid (M i) := by
  have hrev := hM.reverse
  have hi_rev : i.rev.val < 2 := by
    simp only [Fin.val_rev]
    omega
  apply isFreeSubmonoid_of_stable_cond (hM.isWordSubmonoid i)
  intro p u q hp hpu huq hq
  have hstab_rev : ∀ p' u' q' : List A,
      p' ∈ List.reverse '' M i → p' ++ u' ∈ List.reverse '' M i →
      u' ++ q' ∈ List.reverse '' M i → q' ∈ List.reverse '' M i →
      u' ∈ List.reverse '' M i := by
    have hv : i.rev.val = 0 ∨ i.rev.val = 1 := by omega
    rcases hv with h0 | h1
    · have heq : i.rev = ⟨0, by omega⟩ := Fin.ext h0
      have hst := hrev.stable_zero (by omega)
      simpa [← heq, Fin.rev_rev] using hst
    · have heq : i.rev = ⟨1, by omega⟩ := Fin.ext h1
      have hst := hrev.stable_one (by omega)
      simpa [← heq, Fin.rev_rev] using hst
  have hmem := hstab_rev q.reverse u.reverse p.reverse
    ⟨q, hq, rfl⟩
    ⟨u ++ q, huq, by simp⟩
    ⟨p ++ u, hpu, by simp⟩
    ⟨p, hp, rfl⟩
  rcases hmem with ⟨u', hu', heq⟩
  have : u = u' := by
    have := congrArg List.reverse heq
    simpa using this.symm
  rwa [this]

/-- **Krob's 4-factor freeness theorem (5-factor necessity)**:
Every ordered factorization of `A*` into at most four submonoids (`n ≤ 4`) has only free
factors, with no regularity or finiteness assumption on `A` or the factors. -/
theorem orderedFactorization_all_free_of_le_four {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) (hn : n ≤ 4) :
    ∀ i : Fin n, IsFreeSubmonoid (M i) := by
  intro i
  by_cases hi : i.val < 2
  · exact orderedFactorization_isFree_of_lt_two hM hi
  · exact orderedFactorization_isFree_of_last_two hM (by omega)

end FiveFactorLowerBound

section Theorem1

/-- **Theorem 1 (Part 1 — Binary 5-factor factorization)**:
`{a, b}* = (abaab)* b* K₃ (ab)* {a, a³b²}*` is an ordered factorization into five nontrivial
regular submonoids in which the middle factor (`2`) is nonfree and all four others are free. -/
theorem theorem_1_binary_five_factor :
    OrderedFactorization AB.factor2 ∧
    (∀ i : Fin 5, NontrivialSubmonoid (AB.factor2 i)) ∧
    (∀ i : Fin 5, Language.IsRegular (AB.factor2 i)) ∧
    IsFreeSubmonoid (AB.factor2 0) ∧
    IsFreeSubmonoid (AB.factor2 1) ∧
    ¬ IsFreeSubmonoid (AB.factor2 2) ∧
    IsFreeSubmonoid (AB.factor2 3) ∧
    IsFreeSubmonoid (AB.factor2 4) :=
  ⟨AB.orderedFactorization_binary,
   fun i => by fin_cases i <;> first
     | exact AB.K1_nontrivial | exact AB.K2_nontrivial | exact AB.K3_nontrivial
     | exact AB.K4_nontrivial | exact AB.K5_nontrivial,
   fun i => by fin_cases i <;> first
     | exact AB.K1_isRegular | exact AB.K2_isRegular | exact AB.K3_isRegular
     | exact AB.K4_isRegular | exact AB.K5_isRegular,
   AB.K1_isFree, AB.K2_isFree, AB.K3_not_isFreeSubmonoid, AB.K4_isFree, AB.K5_isFree⟩

/-- **Theorem 1 (Part 2a — Alphabet minimality)**:
Every ordered factorization over an empty or unary alphabet (`Subsingleton A`, equivalently
`Fintype.card A < 2` for finite alphabets) has only free factors (and at most one nontrivial factor). -/
theorem theorem_1_alphabet_minimality {A : Type*} [Fintype A]
    (hcard : Fintype.card A < 2) {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) :
    ∀ i : Fin n, IsFreeSubmonoid (M i) := by
  have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact (orderedFactorization_all_free_of_subsingleton hM).2

/-- **Theorem 1 (Part 2b — Five-factor lower bound, Krob's theorem)**:
Every ordered factorization into at most four submonoids (`n ≤ 4`, over any alphabet and with
no regularity assumption) has only free factors. -/
theorem theorem_1_factor_count_minimality {A : Type*} {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) (hn : n ≤ 4) :
    ∀ i : Fin n, IsFreeSubmonoid (M i) :=
  orderedFactorization_all_free_of_le_four hM hn

/-- **Theorem 1 (Part 2b, contrapositive form)**:
Every ordered factorization with a nonfree factor has at least five factors (`5 ≤ n`),
with no regularity assumption. -/
theorem theorem_1_five_factors_necessary {A : Type*} {n : ℕ} {M : Fin n → Set (List A)}
    (hM : OrderedFactorization M) (hnonfree : ∃ i : Fin n, ¬ IsFreeSubmonoid (M i)) :
    5 ≤ n := by
  by_contra hlt
  rcases hnonfree with ⟨i, hi⟩
  exact hi (theorem_1_factor_count_minimality hM (by omega) i)

/-- **Theorem 1 (Part 3 — General alphabet and factor-count extension)**:
For every finite alphabet `A` with `2 ≤ Fintype.card A` and every `n ≥ 5`, there exists an
ordered factorization of `A*` into `n` nontrivial regular submonoids, exactly one of which is nonfree. -/
theorem theorem_1_general_extension {A : Type*} [Fintype A]
    (hcard : 2 ≤ Fintype.card A) {n : ℕ} (hn : 5 ≤ n) :
    ∃ M : Fin n → Set (List A),
      OrderedFactorization M ∧
      (∀ i : Fin n, NontrivialSubmonoid (M i)) ∧
      (∀ i : Fin n, Language.IsRegular (M i)) ∧
      (∃! i : Fin n, ¬ IsFreeSubmonoid (M i)) :=
  exists_n_factor_nonfree_of_two_le_card hcard hn

/-- **Theorem 1 (Complete statement)**:
Bundles every clause of Theorem 1 in *A binary ordered factorization with a nonfree factor*:
1. Existence of the binary 5-factor regular ordered factorization with only the middle factor nonfree.
2. Five factors are necessary (every ordered factorization with a nonfree factor has `5 ≤ n`,
   no regularity assumption).
3. At least two letters are necessary (every ordered factorization with a nonfree factor over a
   finite alphabet has `2 ≤ Fintype.card A`).
4. For every finite alphabet of size `≥ 2` and every `n ≥ 5`, there is an ordered factorization
   into `n` nontrivial regular submonoids with exactly one nonfree factor. -/
theorem theorem_1_complete :
    (OrderedFactorization AB.factor2 ∧
      (∀ i : Fin 5, NontrivialSubmonoid (AB.factor2 i)) ∧
      (∀ i : Fin 5, Language.IsRegular (AB.factor2 i)) ∧
      IsFreeSubmonoid (AB.factor2 0) ∧
      IsFreeSubmonoid (AB.factor2 1) ∧
      ¬ IsFreeSubmonoid (AB.factor2 2) ∧
      IsFreeSubmonoid (AB.factor2 3) ∧
      IsFreeSubmonoid (AB.factor2 4)) ∧
    (∀ {A : Type} {n : ℕ} {M : Fin n → Set (List A)},
      OrderedFactorization M → (∃ i : Fin n, ¬ IsFreeSubmonoid (M i)) → 5 ≤ n) ∧
    (∀ {A : Type} [Fintype A] {n : ℕ} {M : Fin n → Set (List A)},
      OrderedFactorization M → (∃ i : Fin n, ¬ IsFreeSubmonoid (M i)) → 2 ≤ Fintype.card A) ∧
    (∀ {A : Type} [Fintype A] {n : ℕ}, 2 ≤ Fintype.card A → 5 ≤ n →
      ∃ M : Fin n → Set (List A),
        OrderedFactorization M ∧
        (∀ i : Fin n, NontrivialSubmonoid (M i)) ∧
        (∀ i : Fin n, Language.IsRegular (M i)) ∧
        (∃! i : Fin n, ¬ IsFreeSubmonoid (M i))) := by
  refine ⟨theorem_1_binary_five_factor,
    fun hM hnf => theorem_1_five_factors_necessary hM hnf,
    fun hM hnf => ?_,
    fun hcard hn => theorem_1_general_extension hcard hn⟩
  by_contra hlt
  rcases hnf with ⟨i, hi⟩
  exact hi (theorem_1_alphabet_minimality (by omega) hM i)

end Theorem1

end BinaryNonfreeFactorization
