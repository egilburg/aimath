module

public import ComplexityFMCInclusion.BinaryConstruction

/-!
# Positive Completion from a 3-Coloring (Section 4.2)

This module formalizes Section 4.2 (*A positive completion from a coloring*) of
*Complexity of finite maximal code inclusion*:

Given `P : BinaryParams`, `n m : ℕ`, `assign : TokenAssignment P n m`, oriented edges
`src dst : Fin m → Fin n`, and a proper 3-coloring `χ : Fin n → Fin 3` with
`∀ i, χ (src i) ≠ χ (dst i)`:
1. Explicit positive polynomial factors `P_pos_set`, `Q_pos_set` (`P_pos_fps = FPS.char P_pos_set`,
   `Q_pos_fps = FPS.char Q_pos_set`) with `[] ∈ P_pos_set` and `[] ∈ Q_pos_set`:
   - `Y_pos_set = {h} ∪ {f_i | i} ∪ {g_i | i}` where `f_i = a^{p-3} e_i a^{χ(src i)}` and
     `g_i = a^{p-2} e_i a^{χ(dst i)}`.
   - `P_pos_set = {y ++ u | y ∈ {[]} ∪ Y_pos_set, u ∈ EX_set (2 * P.r)}`.
   - `Q_pos_set` corresponding to `[p]_a (1 + z) + ∑_v [p - χ(v)]_a d_v + ∑_i ([p-3]_a e_i a^{χ(src i)} + [p-2]_a e_i a^{χ(dst i)})`.
2. Explicit characteristic intermediate block-code `B_pos_set` satisfying
   `1 + (X - 1) * Q_pos_fps = FPS.char B_pos_set`, with `Y_pos_set ⊆ B_pos_set` and no word in
   `B_pos_set` properly extending any `y ∈ Y_pos_set`.
3. Explicit characteristic completion `C_pos_set = (B_pos_set \ Y_pos_set) ∪ Y_pos_set * B_pos_set`
   satisfying `1 + P_pos_fps * (A - 1) * Q_pos_fps = FPS.char C_pos_set`.
4. Headline YES-direction theorem `binary_yes_positive_completion`:
   - `IsMaximalCode (C_pos_set : Set (List AB))` (via `reutenauer_converse_char`),
   - positive factorization `∃ P_set Q_set : Finset (List AB), [] ∈ P_set ∧ [] ∈ Q_set ∧ ...`,
   - containment `(D_bin P assign.d assign.e src dst : Set (List AB)) ⊆ C_pos_set`,
   - length bound `∀ w ∈ C_pos_set, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1`.
-/

set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open BinaryNonfreeFactorization BinaryNonfreeFactorization.AB
open ReutenauerFactorization BoundedCodeFactors

section Helpers

private theorem char_image_eq_sum_single {α : Type*} (s : Finset α) (f : α → List AB)
    (hf : Set.InjOn f (s : Set α)) :
    (FPS.char ((s.image f : Finset (List AB)) : Set (List AB)) : FPS AB ℤ) =
      ∑ a ∈ s, FPS.single (f a) 1 := by
  ext w
  rw [ReutenauerFactorization.sum_coeff]
  classical
  rw [FPS.char_coeff]
  by_cases hw : w ∈ (s.image f : Finset (List AB))
  · have hw_coe : w ∈ ((s.image f : Finset (List AB)) : Set (List AB)) := hw
    rw [ite_eq_left hw_coe]
    simp only [Finset.mem_image] at hw
    rcases hw with ⟨a, ha, rfl⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hne
      have hne' : f a ≠ f b := fun heq => hne (hf hb ha heq.symm)
      simp [hne']
    · intro hna; exact absurd ha hna
  · have hw_coe : w ∉ ((s.image f : Finset (List AB)) : Set (List AB)) := hw
    rw [ite_eq_right hw_coe]
    rw [Finset.sum_eq_zero]
    intro a ha
    have hne : w ≠ f a := fun heq => hw (Finset.mem_image.mpr ⟨a, ha, heq.symm⟩)
    simp [hne]

private theorem char_finset_eq_sum_single (s : Finset (List AB)) :
    (FPS.char (s : Set (List AB)) : FPS AB ℤ) = ∑ w ∈ s, FPS.single w 1 := by
  have h := char_image_eq_sum_single s id (fun _ _ _ _ h => h)
  simpa using h

private theorem char_union_of_disjoint (S T : Finset (List AB)) (hdisj : Disjoint S T) :
    (FPS.char ((S ∪ T : Finset (List AB)) : Set (List AB)) : FPS AB ℤ) =
      FPS.char (S : Set (List AB)) + FPS.char (T : Set (List AB)) := by
  ext w
  classical
  simp only [ReutenauerFactorization.add_coeff, FPS.char_coeff, Finset.mem_coe, Finset.mem_union]
  by_cases hS : w ∈ S
  · have hT : w ∉ T := Finset.disjoint_left.mp hdisj hS
    simp [hS, hT]
  · by_cases hT : w ∈ T <;> simp [hS, hT]

private theorem char_sdiff_of_subset (S T : Finset (List AB)) (hsub : T ⊆ S) :
    (FPS.char ((S \ T : Finset (List AB)) : Set (List AB)) : FPS AB ℤ) =
      FPS.char (S : Set (List AB)) - FPS.char (T : Set (List AB)) := by
  ext w
  classical
  simp only [ReutenauerFactorization.sub_coeff, FPS.char_coeff, Finset.mem_coe, Finset.mem_sdiff]
  by_cases hT : w ∈ T
  · have hS : w ∈ S := hsub hT
    simp [hS, hT]
  · by_cases hS : w ∈ S <;> simp [hS, hT]

private theorem char_biUnion_of_pairwiseDisjoint {ι : Type*} (s : Finset ι)
    (f : ι → Finset (List AB)) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (FPS.char ((s.biUnion f : Finset (List AB)) : Set (List AB)) : FPS AB ℤ) =
      ∑ i ∈ s, FPS.char ((f i : Finset (List AB)) : Set (List AB)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext w
    simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj_s : (s : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj_a : Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun heq => ha (heq ▸ hb))
    rw [char_union_of_disjoint (f a) (s.biUnion f) hdisj_a, ih hdisj_s]

private theorem single_mul_char (y : List AB) (S : Finset (List AB)) :
    FPS.single y (1 : ℤ) * FPS.char (S : Set (List AB)) =
      FPS.char ((S.image (y ++ ·) : Finset (List AB)) : Set (List AB)) := by
  ext w
  rw [FPS.single_mul_coeff]
  classical
  by_cases hpre : y <+: w
  · rw [ite_eq_left hpre]
    rcases hpre with ⟨s, rfl⟩
    rw [List.drop_left, one_mul, FPS.char_coeff, FPS.char_coeff]
    simp only [Finset.mem_coe, Finset.mem_image, List.append_cancel_left_eq, exists_eq_right]
  · rw [ite_eq_right hpre, FPS.char_coeff, ite_eq_right]
    intro hmem
    simp only [Finset.mem_coe, Finset.mem_image] at hmem
    rcases hmem with ⟨u, _, rfl⟩
    exact hpre (List.prefix_append _ _)

private theorem sub_a_mul_pa (p : ℕ) :
    (FPS.single [AB.a] (1 : ℤ) - 1 : FPS AB ℤ) *
        (∑ j ∈ Finset.range p, FPS.single (List.replicate j AB.a) 1) =
      FPS.single (List.replicate p AB.a) 1 - 1 := by
  rw [Finset.mul_sum]
  have hstep : ∀ j : ℕ,
      (FPS.single [AB.a] (1 : ℤ) - 1) * FPS.single (List.replicate j AB.a) 1 =
        FPS.single (List.replicate (j + 1) AB.a) 1 - FPS.single (List.replicate j AB.a) 1 := by
    intro j
    rw [sub_mul, one_mul, FPS.single_mul_single, mul_one]
    have heq : [AB.a] ++ List.replicate j AB.a = List.replicate (j + 1) AB.a := by
      simp [List.replicate_succ]
    rw [heq]
  simp_rw [hstep]
  rw [Finset.sum_range_sub (fun j => (FPS.single (List.replicate j AB.a) (1 : ℤ) : FPS AB ℤ)) p]
  simp

private theorem getElem?_replicate_append_singleton (j : ℕ) (x : List AB) (rest : List (List AB)) :
    (List.replicate j [AB.a] ++ [x] ++ rest)[j]? = some x := by
  rw [List.append_assoc, List.getElem?_append_right (by simp)]
  simp

private theorem getElem?_replicate_append_cons (j : ℕ) (x : List AB) (rest : List (List AB)) :
    (List.replicate j [AB.a] ++ (x :: rest))[j]? = some x := by
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem getElem?_replicate_append_lt {j k : ℕ} (hk : k < j) (rest : List (List AB)) :
    (List.replicate j [AB.a] ++ rest)[k]? = some [AB.a] := by
  rw [List.getElem?_append_left (by simp; omega)]
  simp [hk]

private theorem parseX_a_tok_a_inj {j₁ j₂ c₁ c₂ : ℕ} {t₁ t₂ : List AB}
    (ht₁ : t₁ ≠ [AB.a]) (ht₂ : t₂ ≠ [AB.a])
    (h : List.replicate j₁ [AB.a] ++ [t₁] ++ List.replicate c₁ [AB.a] =
         List.replicate j₂ [AB.a] ++ [t₂] ++ List.replicate c₂ [AB.a]) :
    j₁ = j₂ ∧ t₁ = t₂ ∧ c₁ = c₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l : List (List AB) => l[j₁]?) h
      rw [getElem?_replicate_append_singleton, List.append_assoc,
        getElem?_replicate_append_lt hlt] at hget
      exact ht₁ (Option.some.inj hget)
    · have hget := congrArg (fun l : List (List AB) => l[j₂]?) h
      rw [List.append_assoc, getElem?_replicate_append_lt hgt] at hget
      rw [getElem?_replicate_append_singleton] at hget
      exact ht₂ (Option.some.inj hget).symm
  subst hj
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have hcons := List.cons.inj h1
  have hc : c₁ = c₂ := by
    have hlen := congrArg List.length hcons.2
    simpa using hlen
  exact ⟨rfl, hcons.1, hc⟩

private theorem parseX_x_a_tok_a_inj {x₁ x₂ t₁ t₂ : List AB} {j₁ j₂ c₁ c₂ : ℕ}
    (ht₁ : t₁ ≠ [AB.a]) (ht₂ : t₂ ≠ [AB.a])
    (h : [x₁] ++ List.replicate j₁ [AB.a] ++ [t₁] ++ List.replicate c₁ [AB.a] =
         [x₂] ++ List.replicate j₂ [AB.a] ++ [t₂] ++ List.replicate c₂ [AB.a]) :
    x₁ = x₂ ∧ j₁ = j₂ ∧ t₁ = t₂ ∧ c₁ = c₂ := by
  simp only [List.append_assoc, List.singleton_append] at h
  have hcons := List.cons.inj h
  have htail : List.replicate j₁ [AB.a] ++ [t₁] ++ List.replicate c₁ [AB.a] =
      List.replicate j₂ [AB.a] ++ [t₂] ++ List.replicate c₂ [AB.a] := by
    simpa [List.append_assoc] using hcons.2
  obtain ⟨hj, ht, hc⟩ := parseX_a_tok_a_inj ht₁ ht₂ htail
  exact ⟨hcons.1, hj, ht, hc⟩

private theorem parseX_B0_set_mem {P : BinaryParams} {w : List AB} (hw : w ∈ B0_set P) :
    (parseX (2 * P.r) w = List.replicate P.p [AB.a]) ∨
    (parseX (2 * P.r) w = List.replicate P.p [AB.a] ++ [zWord (2 * P.r)]) ∨
    (∃ x ∈ (X_set (2 * P.r)).erase [AB.a], ∃ j < P.p,
      parseX (2 * P.r) w = [x] ++ List.replicate j [AB.a] ∨
      parseX (2 * P.r) w = [x] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)]) := by
  rcases mem_B0_set.mp hw with rfl | rfl | ⟨hx, _⟩
  · left; simp
  · right; left
    rw [hWord, parseX_replicate_a_append, parseX_of_mem (zWord_mem_X_set (2 * P.r))]
  · right; right
    rcases mem_B0_xWords.mp hx with ⟨x, hxX, j, hj, rfl | rfl⟩
    · refine ⟨x, hxX, j, hj, Or.inl ?_⟩
      simp [parseX_append_of_mem (Finset.mem_erase.mp hxX).2]
    · refine ⟨x, hxX, j, hj, Or.inr ?_⟩
      simp [List.append_assoc, parseX_append_of_mem (Finset.mem_erase.mp hxX).2,
        parseX_replicate_a_append, parseX_of_mem (zWord_mem_X_set (2 * P.r))]

private theorem B0_set_length_le {P : BinaryParams} {u : List AB} (hu : u ∈ B0_set P) :
    u.length ≤ P.p + 2 * (2 * P.r) - 1 := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hrk : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hz_len : (zWord (2 * P.r)).length = 2 * P.r := zWord_length (by omega)
  have hh_len : (hWord P).length = P.p + 2 * P.r := hWord_length P
  rcases mem_B0_set.mp hu with rfl | rfl | ⟨hx, _⟩
  · simp; omega
  · rw [hh_len]; omega
  · rcases mem_B0_xWords.mp hx with ⟨x, hxX, j, hj, rfl | rfl⟩
    · have hx_len : x.length = 2 * P.r := by
        rcases Finset.mem_erase.mp hxX with ⟨hne, hx_mem⟩
        rcases mem_X_set.mp hx_mem with rfl | ⟨v, hv, rfl⟩
        · exact absurd rfl hne
        · simp [hv]; omega
      simp [hx_len]; omega
    · have hx_len : x.length = 2 * P.r := by
        rcases Finset.mem_erase.mp hxX with ⟨hne, hx_mem⟩
        rcases mem_X_set.mp hx_mem with rfl | ⟨v, hv, rfl⟩
        · exact absurd rfl hne
        · simp [hv]; omega
      simp [hx_len, hz_len]; omega

end Helpers

section PositiveCompletion

/-- Color-shifted vertex parameter `s_v = p - χ(v) ∈ {p, p-1, p-2}`. -/
def posShift (P : BinaryParams) {n : ℕ} (χ : Fin n → Fin 3) (v : Fin n) : ℕ :=
  P.p - (χ v).val

/-- First edge separator word `f_i = a^{p-3} e_i a^{χ(src i)}`. -/
def fWord (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src : Fin m → Fin n) (χ : Fin n → Fin 3) (i : Fin m) : List AB :=
  List.replicate (P.p - 3) AB.a ++ assign.e i ++ List.replicate (χ (src i)).val AB.a

/-- Second edge separator word `g_i = a^{p-2} e_i a^{χ(dst i)}`. -/
def gWord (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (dst : Fin m → Fin n) (χ : Fin n → Fin 3) (i : Fin m) : List AB :=
  List.replicate (P.p - 2) AB.a ++ assign.e i ++ List.replicate (χ (dst i)).val AB.a

/-- Separator set `Y = {h} ∪ {f_i | i} ∪ {g_i | i}` for the positive completion. -/
def Y_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : Finset (List AB) :=
  insert (hWord P)
    (Finset.univ.image (fWord P assign src χ) ∪ Finset.univ.image (gWord P assign dst χ))

/-- Left positive factor support `P_pos = ({[]} ∪ Y) * E_X`. -/
def P_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : Finset (List AB) :=
  (insert [] (Y_pos_set P assign src dst χ) ×ˢ EX_set (2 * P.r)).image (fun p => p.1 ++ p.2)

/-- Right positive factor support `Q_pos`. -/
def Q_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : Finset (List AB) :=
  (Finset.range P.p).image (fun j => List.replicate j AB.a) ∪
  (Finset.range P.p).image (fun j => List.replicate j AB.a ++ zWord (2 * P.r)) ∪
  (Finset.univ : Finset (Fin n)).biUnion (fun v =>
    (Finset.range (posShift P χ v)).image (fun j => List.replicate j AB.a ++ assign.d v)) ∪
  (Finset.univ : Finset (Fin m)).biUnion (fun i =>
    (Finset.range (P.p - 3)).image
      (fun j => List.replicate j AB.a ++ assign.e i ++ List.replicate (χ (src i)).val AB.a)) ∪
  (Finset.univ : Finset (Fin m)).biUnion (fun i =>
    (Finset.range (P.p - 2)).image
      (fun j => List.replicate j AB.a ++ assign.e i ++ List.replicate (χ (dst i)).val AB.a))

/-- Words deleted from `B₀` when forming `B = 1 + (X - 1) * Q_pos`. -/
def B_del_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : Finset (List AB) :=
  Finset.univ.image assign.d ∪
  Finset.univ.image (fun i => assign.e i ++ List.replicate (χ (src i)).val AB.a) ∪
  Finset.univ.image (fun i => assign.e i ++ List.replicate (χ (dst i)).val AB.a)

/-- `a`-initial words added to `B₀` when forming `B = 1 + (X - 1) * Q_pos`. -/
def B_add_a_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : Finset (List AB) :=
  Finset.univ.image (fun v => List.replicate (posShift P χ v) AB.a ++ assign.d v) ∪
  Finset.univ.image (fWord P assign src χ) ∪
  Finset.univ.image (gWord P assign dst χ)

/-- `(X \ {a})`-initial words added to `B₀` when forming `B = 1 + (X - 1) * Q_pos`. -/
def B_add_x_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : Finset (List AB) :=
  let X' := (X_set (2 * P.r)).erase [AB.a]
  (X' ×ˢ (Finset.univ : Finset (Fin n))).biUnion (fun p =>
    (Finset.range (posShift P χ p.2)).image
      (fun j => p.1 ++ List.replicate j AB.a ++ assign.d p.2)) ∪
  (X' ×ˢ (Finset.univ : Finset (Fin m))).biUnion (fun p =>
    (Finset.range (P.p - 3)).image
      (fun j => p.1 ++ List.replicate j AB.a ++ assign.e p.2 ++ List.replicate (χ (src p.2)).val AB.a)) ∪
  (X' ×ˢ (Finset.univ : Finset (Fin m))).biUnion (fun p =>
    (Finset.range (P.p - 2)).image
      (fun j => p.1 ++ List.replicate j AB.a ++ assign.e p.2 ++ List.replicate (χ (dst p.2)).val AB.a))

/-- Intermediate characteristic block-code `B_pos_set` satisfying
`1 + (X - 1) * Q_pos = FPS.char B_pos_set`. -/
def B_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : Finset (List AB) :=
  (B0_set P \ B_del_set P assign src dst χ) ∪
    B_add_a_set P assign src dst χ ∪
    B_add_x_set P assign src dst χ

/-- Positive completion `C_pos = (B - Y) + Y * B`. -/
def C_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : Finset (List AB) :=
  (B_pos_set P assign src dst χ \ Y_pos_set P assign src dst χ) ∪
    (Y_pos_set P assign src dst χ).biUnion
      (fun y => (B_pos_set P assign src dst χ).image (y ++ ·))

/-- Left positive factor series `P_pos = FPS.char P_pos_set`. -/
noncomputable def P_pos_fps (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : FPS AB ℤ :=
  FPS.char (P_pos_set P assign src dst χ : Set (List AB))

/-- Right positive factor series `Q_pos = FPS.char Q_pos_set`. -/
noncomputable def Q_pos_fps (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) : FPS AB ℤ :=
  FPS.char (Q_pos_set P assign src dst χ : Set (List AB))

/-! ### Parsing and Prefix-Incomparability of `Y_pos_set` -/

private theorem fWord_parseX (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src : Fin m → Fin n) (χ : Fin n → Fin 3) (i : Fin m) :
    parseX (2 * P.r) (fWord P assign src χ i) =
      List.replicate (P.p - 3) [AB.a] ++ [assign.e i] ++
        List.replicate (χ (src i)).val [AB.a] := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have heX : assign.e i ∈ X_set (2 * P.r) := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
  simp only [fWord, List.append_assoc, parseX_replicate_a_append, parseX_append_of_mem heX,
    parseX_replicate_a]
  simp

private theorem gWord_parseX (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (dst : Fin m → Fin n) (χ : Fin n → Fin 3) (i : Fin m) :
    parseX (2 * P.r) (gWord P assign dst χ i) =
      List.replicate (P.p - 2) [AB.a] ++ [assign.e i] ++
        List.replicate (χ (dst i)).val [AB.a] := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have heX : assign.e i ∈ X_set (2 * P.r) := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
  simp only [gWord, List.append_assoc, parseX_replicate_a_append, parseX_append_of_mem heX,
    parseX_replicate_a]
  simp

private theorem Y_pos_set_blocks_mem (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {y : List AB}
    (hy : y ∈ Y_pos_set P assign src dst χ) :
    ∀ b ∈ parseX (2 * P.r) y, b ∈ X_set (2 * P.r) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hXa : ([AB.a] : List AB) ∈ X_set (2 * P.r) := mem_X_set.mpr (Or.inl rfl)
  have hXz : zWord (2 * P.r) ∈ X_set (2 * P.r) := zWord_mem_X_set (2 * P.r)
  simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hy
  rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hp : parseX (2 * P.r) (hWord P) =
        List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] := by
      simpa using parseX_hWord_append P []
    rw [hp]
    intro b hb
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hb
    rcases hb with ⟨_, rfl⟩ | rfl
    · exact hXa
    · exact hXz
  · rw [fWord_parseX]
    intro b hb
    simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
      List.mem_nil_iff, or_false] at hb
    rcases hb with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
    · exact hXa
    · exact (tokenPool_mem_spec hr1 (assign.he_pool i)).1
    · exact hXa
  · rw [gWord_parseX]
    intro b hb
    simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
      List.mem_nil_iff, or_false] at hb
    rcases hb with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
    · exact hXa
    · exact (tokenPool_mem_spec hr1 (assign.he_pool i)).1
    · exact hXa

theorem Y_pos_set_ne_nil (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {y : List AB}
    (hy : y ∈ Y_pos_set P assign src dst χ) : y ≠ [] := by
  have hp29 : 29 ≤ P.p := P.p_ge_29
  simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hy
  intro hnil
  have hlen := congrArg List.length hnil
  rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [hWord_length] at hlen; omega
  · simp [fWord] at hlen; omega
  · simp [gWord] at hlen; omega

theorem Y_pos_set_length_ge (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {y : List AB}
    (hy : y ∈ Y_pos_set P assign src dst χ) : 2 * P.r ≤ y.length := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp3k : 3 * (2 * P.r) ≤ P.p := by have := P.three_k_le_p; dsimp [BinaryParams.k] at this; omega
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hy
  rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [hWord_length]; omega
  · have he := tokenPool_length_eq hr1 (assign.he_pool i)
    simp [fWord, he]; omega
  · have he := tokenPool_length_eq hr1 (assign.he_pool i)
    simp [gWord, he]; omega

theorem Y_pos_set_length_le (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {y : List AB}
    (hy : y ∈ Y_pos_set P assign src dst χ) : y.length ≤ P.p + 2 * P.r := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hy
  rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [hWord_length]
  · have he := tokenPool_length_eq hr1 (assign.he_pool i)
    have hchi := (χ (src i)).isLt
    simp [fWord, he]; omega
  · have he := tokenPool_length_eq hr1 (assign.he_pool i)
    have hchi := (χ (dst i)).isLt
    simp [gWord, he]; omega

theorem Y_pos_set_isPrefixCode (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    IsPrefixCode (Y_pos_set P assign src dst χ : Set (List AB)) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hea : ∀ i, assign.e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2
  refine ⟨fun y hy => Y_pos_set_ne_nil P assign src dst χ hy, ?_⟩
  intro y₁ hy₁ y₂ hy₂ hpre
  have hpre_parse : parseX (2 * P.r) y₁ <+: parseX (2 * P.r) y₂ := by
    rcases hpre with ⟨s, hs⟩
    rw [← hs, parseX_append_of_blocks (Y_pos_set_blocks_mem P assign src dst χ hy₁)]
    exact List.prefix_append _ _
  have hparse_h : parseX (2 * P.r) (hWord P) =
      List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] := by
    simpa using parseX_hWord_append P []
  simp only [Finset.mem_coe, Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hy₁ hy₂
  rcases hpre_parse with ⟨t, ht⟩
  rcases hy₁ with rfl | ⟨i₁, rfl⟩ | ⟨i₁, rfl⟩ <;> rcases hy₂ with rfl | ⟨i₂, rfl⟩ | ⟨i₂, rfl⟩
  · rfl
  · exfalso
    rw [hparse_h, fWord_parseX] at ht
    have hget := congrArg (fun l : List (List AB) => l[P.p - 3]?) ht
    have hL : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++ t)[P.p - 3]? = some [AB.a] := by
      rw [List.append_assoc]
      exact getElem?_replicate_append_lt (by omega) _
    have hR : (List.replicate (P.p - 3) [AB.a] ++ [assign.e i₂] ++
        List.replicate (χ (src i₂)).val [AB.a])[P.p - 3]? = some (assign.e i₂) :=
      getElem?_replicate_append_singleton (P.p - 3) (assign.e i₂) _
    rw [hL, hR] at hget
    exact hea i₂ (Option.some.inj hget).symm
  · exfalso
    rw [hparse_h, gWord_parseX] at ht
    have hget := congrArg (fun l : List (List AB) => l[P.p - 2]?) ht
    have hL : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++ t)[P.p - 2]? = some [AB.a] := by
      rw [List.append_assoc]
      exact getElem?_replicate_append_lt (by omega) _
    have hR : (List.replicate (P.p - 2) [AB.a] ++ [assign.e i₂] ++
        List.replicate (χ (dst i₂)).val [AB.a])[P.p - 2]? = some (assign.e i₂) :=
      getElem?_replicate_append_singleton (P.p - 2) (assign.e i₂) _
    rw [hL, hR] at hget
    exact hea i₂ (Option.some.inj hget).symm
  · exfalso
    rw [fWord_parseX, hparse_h] at ht
    have hget := congrArg (fun l : List (List AB) => l[P.p - 3]?) ht
    have hL : (List.replicate (P.p - 3) [AB.a] ++ [assign.e i₁] ++
        List.replicate (χ (src i₁)).val [AB.a] ++ t)[P.p - 3]? = some (assign.e i₁) := by
      simp only [List.append_assoc, List.singleton_append]
      exact getElem?_replicate_append_cons (P.p - 3) (assign.e i₁) _
    have hR : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)])[P.p - 3]? = some [AB.a] :=
      getElem?_replicate_append_lt (by omega) _
    rw [hL, hR] at hget
    exact hea i₁ (Option.some.inj hget)
  · rw [fWord_parseX, fWord_parseX] at ht
    have hget := congrArg (fun l : List (List AB) => l[P.p - 3]?) ht
    have hL : (List.replicate (P.p - 3) [AB.a] ++ [assign.e i₁] ++
        List.replicate (χ (src i₁)).val [AB.a] ++ t)[P.p - 3]? = some (assign.e i₁) := by
      simp only [List.append_assoc, List.singleton_append]
      exact getElem?_replicate_append_cons (P.p - 3) (assign.e i₁) _
    have hR : (List.replicate (P.p - 3) [AB.a] ++ [assign.e i₂] ++
        List.replicate (χ (src i₂)).val [AB.a])[P.p - 3]? = some (assign.e i₂) :=
      getElem?_replicate_append_singleton (P.p - 3) (assign.e i₂) _
    rw [hL, hR] at hget
    rw [assign.he_inj (Option.some.inj hget)]
  · exfalso
    rw [fWord_parseX, gWord_parseX] at ht
    have hget := congrArg (fun l : List (List AB) => l[P.p - 3]?) ht
    have hL : (List.replicate (P.p - 3) [AB.a] ++ [assign.e i₁] ++
        List.replicate (χ (src i₁)).val [AB.a] ++ t)[P.p - 3]? = some (assign.e i₁) := by
      simp only [List.append_assoc, List.singleton_append]
      exact getElem?_replicate_append_cons (P.p - 3) (assign.e i₁) _
    have hR : (List.replicate (P.p - 2) [AB.a] ++ [assign.e i₂] ++
        List.replicate (χ (dst i₂)).val [AB.a])[P.p - 3]? = some [AB.a] := by
      rw [List.append_assoc]
      exact getElem?_replicate_append_lt (by omega) _
    rw [hL, hR] at hget
    exact hea i₁ (Option.some.inj hget)
  · exfalso
    rw [gWord_parseX, hparse_h] at ht
    have hget := congrArg (fun l : List (List AB) => l[P.p - 2]?) ht
    have hL : (List.replicate (P.p - 2) [AB.a] ++ [assign.e i₁] ++
        List.replicate (χ (dst i₁)).val [AB.a] ++ t)[P.p - 2]? = some (assign.e i₁) := by
      simp only [List.append_assoc, List.singleton_append]
      exact getElem?_replicate_append_cons (P.p - 2) (assign.e i₁) _
    have hR : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)])[P.p - 2]? = some [AB.a] :=
      getElem?_replicate_append_lt (by omega) _
    rw [hL, hR] at hget
    exact hea i₁ (Option.some.inj hget)
  · exfalso
    rw [gWord_parseX, fWord_parseX] at ht
    have hget := congrArg (fun l : List (List AB) => l[P.p - 3]?) ht
    have hL : (List.replicate (P.p - 2) [AB.a] ++ [assign.e i₁] ++
        List.replicate (χ (dst i₁)).val [AB.a] ++ t)[P.p - 3]? = some [AB.a] := by
      rw [List.append_assoc, List.append_assoc]
      exact getElem?_replicate_append_lt (by omega) _
    have hR : (List.replicate (P.p - 3) [AB.a] ++ [assign.e i₂] ++
        List.replicate (χ (src i₂)).val [AB.a])[P.p - 3]? = some (assign.e i₂) :=
      getElem?_replicate_append_singleton (P.p - 3) (assign.e i₂) _
    rw [hL, hR] at hget
    exact hea i₂ (Option.some.inj hget).symm
  · rw [gWord_parseX, gWord_parseX] at ht
    have hget := congrArg (fun l : List (List AB) => l[P.p - 2]?) ht
    have hL : (List.replicate (P.p - 2) [AB.a] ++ [assign.e i₁] ++
        List.replicate (χ (dst i₁)).val [AB.a] ++ t)[P.p - 2]? = some (assign.e i₁) := by
      simp only [List.append_assoc, List.singleton_append]
      exact getElem?_replicate_append_cons (P.p - 2) (assign.e i₁) _
    have hR : (List.replicate (P.p - 2) [AB.a] ++ [assign.e i₂] ++
        List.replicate (χ (dst i₂)).val [AB.a])[P.p - 2]? = some (assign.e i₂) :=
      getElem?_replicate_append_singleton (P.p - 2) (assign.e i₂) _
    rw [hL, hR] at hget
    rw [assign.he_inj (Option.some.inj hget)]

theorem P_pos_fps_eq_mul (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    P_pos_fps P assign src dst χ =
      (1 + FPS.char (Y_pos_set P assign src dst χ : Set (List AB))) *
        FPS.char (EX_set (2 * P.r) : Set (List AB)) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hY_nil : ([] : List AB) ∉ Y_pos_set P assign src dst χ :=
    fun h => Y_pos_set_ne_nil P assign src dst χ h rfl
  have hY_pref := Y_pos_set_isPrefixCode P assign src dst χ
  have hEX_len : ∀ u ∈ EX_set (2 * P.r), u.length < 2 * P.r := by
    intro u hu
    rcases mem_EX_set.mp hu with rfl | ⟨t, ht, rfl⟩
    · simp; omega
    · simp; omega
  have hinj : Set.InjOn (fun p : List AB × List AB => p.1 ++ p.2)
      ((insert [] (Y_pos_set P assign src dst χ) ×ˢ EX_set (2 * P.r) :
        Finset (List AB × List AB)) : Set (List AB × List AB)) := by
    rintro ⟨y₁, u₁⟩ h₁ ⟨y₂, u₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert] at h₁ h₂
    dsimp only at heq
    rcases h₁.1 with rfl | hy₁ <;> rcases h₂.1 with rfl | hy₂
    · simp only [List.nil_append] at heq
      rw [heq]
    · exfalso
      have hlen := congrArg List.length heq
      have h1 := hEX_len u₁ h₁.2
      have h2 := Y_pos_set_length_ge P assign src dst χ hy₂
      simp only [List.nil_append, List.length_append] at hlen
      omega
    · exfalso
      have hlen := congrArg List.length heq
      have h1 := Y_pos_set_length_ge P assign src dst χ hy₁
      have h2 := hEX_len u₂ h₂.2
      simp only [List.nil_append, List.length_append] at hlen
      omega
    · have hy_eq : y₁ = y₂ := by
        rcases List.append_eq_append_iff.mp heq with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
        · exact hY_pref.2 y₁ hy₁ y₂ hy₂ ⟨c, hc.symm⟩
        · exact (hY_pref.2 y₂ hy₂ y₁ hy₁ ⟨c, hc.symm⟩).symm
      subst hy_eq
      have hu_eq : u₁ = u₂ := List.append_cancel_left heq
      rw [hu_eq]
  have hchar : (FPS.char (P_pos_set P assign src dst χ : Set (List AB)) : FPS AB ℤ) =
      ∑ p ∈ insert [] (Y_pos_set P assign src dst χ) ×ˢ EX_set (2 * P.r),
        FPS.single (p.1 ++ p.2) 1 := by
    rw [P_pos_set]
    exact char_image_eq_sum_single _ _ hinj
  rw [P_pos_fps, hchar, Finset.sum_product]
  have hmul_single : ∀ (y u : List AB),
      FPS.single (y ++ u) (1 : ℤ) = FPS.single y (1 : ℤ) * FPS.single u (1 : ℤ) := fun y u => by
    rw [FPS.single_mul_single, mul_one]
  simp_rw [hmul_single]
  have hmul : (∑ y ∈ insert [] (Y_pos_set P assign src dst χ),
      ∑ u ∈ EX_set (2 * P.r), FPS.single y (1 : ℤ) * FPS.single u 1) =
      (∑ y ∈ insert [] (Y_pos_set P assign src dst χ), FPS.single y (1 : ℤ)) *
        (∑ u ∈ EX_set (2 * P.r), FPS.single u (1 : ℤ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [hmul, Finset.sum_insert hY_nil, FPS.single_nil_one,
    ← char_finset_eq_sum_single, ← char_finset_eq_sum_single]

theorem nil_mem_P_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    [] ∈ P_pos_set P assign src dst χ := by
  rw [P_pos_set, Finset.mem_image]
  refine ⟨([], []), Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, mem_EX_set.mpr (Or.inl rfl)⟩, rfl⟩

theorem nil_mem_Q_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    [] ∈ Q_pos_set P assign src dst χ := by
  have hp29 : 29 ≤ P.p := P.p_ge_29
  rw [Q_pos_set]
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩))))

/-! ### Decomposition of `Q_pos_fps` -/

def qCode (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    ℕ ⊕ ℕ ⊕ (Fin n × ℕ) ⊕ (Fin m × ℕ) ⊕ (Fin m × ℕ) → List AB
  | Sum.inl j => List.replicate j AB.a
  | Sum.inr (Sum.inl j) => List.replicate j AB.a ++ zWord (2 * P.r)
  | Sum.inr (Sum.inr (Sum.inl (v, j))) => List.replicate j AB.a ++ assign.d v
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) =>
      List.replicate j AB.a ++ assign.e i ++ List.replicate (χ (src i)).val AB.a
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) =>
      List.replicate j AB.a ++ assign.e i ++ List.replicate (χ (dst i)).val AB.a

private theorem qCode_parseX (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    ∀ c, parseX (2 * P.r) (qCode P assign src dst χ c) = match c with
      | Sum.inl j => List.replicate j [AB.a]
      | Sum.inr (Sum.inl j) => List.replicate j [AB.a] ++ [zWord (2 * P.r)]
      | Sum.inr (Sum.inr (Sum.inl (v, j))) => List.replicate j [AB.a] ++ [assign.d v]
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) =>
          List.replicate j [AB.a] ++ [assign.e i] ++ List.replicate (χ (src i)).val [AB.a]
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) =>
          List.replicate j [AB.a] ++ [assign.e i] ++ List.replicate (χ (dst i)).val [AB.a] := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  rintro (j | j | ⟨v, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
  · simp [qCode]
  · simp [qCode, parseX_replicate_a_append, parseX_of_mem (zWord_mem_X_set (2 * P.r))]
  · have hdX := (tokenPool_mem_spec hr1 (assign.hd_pool v)).1
    simp [qCode, parseX_replicate_a_append, parseX_of_mem hdX]
  · have heX := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
    simp [qCode, List.append_assoc, parseX_replicate_a_append, parseX_append_of_mem heX]
  · have heX := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
    simp [qCode, List.append_assoc, parseX_replicate_a_append, parseX_append_of_mem heX]

private theorem qCode_inj (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3)
    (hχ : ∀ i : Fin m, χ (src i) ≠ χ (dst i)) :
    Function.Injective (qCode P assign src dst χ) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hza : zWord (2 * P.r) ≠ [AB.a] := zWord_ne_a (2 * P.r)
  have hda : ∀ v, assign.d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.2
  have hdz : ∀ v, assign.d v ≠ zWord (2 * P.r) :=
    fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.1
  have hea : ∀ i, assign.e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2
  have hez : ∀ i, assign.e i ≠ zWord (2 * P.r) :=
    fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.1
  intro c₁ c₂ heq
  have hpx := congrArg (parseX (2 * P.r)) heq
  rw [qCode_parseX, qCode_parseX] at hpx
  have not_all_a : ∀ {j₁ j₂ c : ℕ} {t : List AB}, t ≠ [AB.a] →
      List.replicate j₁ [AB.a] = List.replicate j₂ [AB.a] ++ [t] ++ List.replicate c [AB.a] →
      False := by
    intro j₁ j₂ c t ht h
    have hmem : t ∈ List.replicate j₁ [AB.a] := by
      rw [h]
      simp
    exact ht (List.mem_replicate.mp hmem).2
  rcases c₁ with j₁ | j₁ | ⟨v₁, j₁⟩ | ⟨i₁, j₁⟩ | ⟨i₁, j₁⟩ <;>
    rcases c₂ with j₂ | j₂ | ⟨v₂, j₂⟩ | ⟨i₂, j₂⟩ | ⟨i₂, j₂⟩
  · have hlen := congrArg List.length hpx
    simp at hlen; rw [hlen]
  · exact absurd (by simpa [List.append_assoc] using hpx) (not_all_a (c := 0) hza)
  · exact absurd (by simpa [List.append_assoc] using hpx) (not_all_a (c := 0) (hda v₂))
  · exact absurd hpx (not_all_a (hea i₂))
  · exact absurd hpx (not_all_a (hea i₂))
  · exact absurd (by simpa [List.append_assoc] using hpx.symm) (not_all_a (c := 0) hza)
  · obtain ⟨hj, _, _⟩ := parseX_a_tok_a_inj (c₁ := 0) (c₂ := 0) hza hza (by simpa using hpx)
    rw [hj]
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) (c₂ := 0) hza (hda v₂) (by simpa using hpx)
    exact absurd htok.symm (hdz v₂)
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) hza (hea i₂) (by simpa using hpx)
    exact absurd htok.symm (hez i₂)
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) hza (hea i₂) (by simpa using hpx)
    exact absurd htok.symm (hez i₂)
  · exact absurd (by simpa [List.append_assoc] using hpx.symm) (not_all_a (c := 0) (hda v₁))
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) (c₂ := 0) (hda v₁) hza (by simpa using hpx)
    exact absurd htok (hdz v₁)
  · obtain ⟨hj, htok, _⟩ :=
      parseX_a_tok_a_inj (c₁ := 0) (c₂ := 0) (hda v₁) (hda v₂) (by simpa using hpx)
    rw [assign.hd_inj htok, hj]
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) (hda v₁) (hea i₂) (by simpa using hpx)
    exact absurd htok (assign.hde_disj v₁ i₂)
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) (hda v₁) (hea i₂) (by simpa using hpx)
    exact absurd htok (assign.hde_disj v₁ i₂)
  · exact absurd hpx.symm (not_all_a (hea i₁))
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₂ := 0) (hea i₁) hza (by simpa using hpx)
    exact absurd htok (hez i₁)
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₂ := 0) (hea i₁) (hda v₂) (by simpa using hpx)
    exact absurd htok.symm (assign.hde_disj v₂ i₁)
  · obtain ⟨hj, htok, _⟩ := parseX_a_tok_a_inj (hea i₁) (hea i₂) hpx
    rw [assign.he_inj htok, hj]
  · obtain ⟨_, htok, hc⟩ := parseX_a_tok_a_inj (hea i₁) (hea i₂) hpx
    have hi := assign.he_inj htok
    subst hi
    exact absurd (Fin.ext hc) (hχ i₁)
  · exact absurd hpx.symm (not_all_a (hea i₁))
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₂ := 0) (hea i₁) hza (by simpa using hpx)
    exact absurd htok (hez i₁)
  · obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₂ := 0) (hea i₁) (hda v₂) (by simpa using hpx)
    exact absurd htok.symm (assign.hde_disj v₂ i₁)
  · obtain ⟨_, htok, hc⟩ := parseX_a_tok_a_inj (hea i₁) (hea i₂) hpx
    have hi := assign.he_inj htok
    subst hi
    exact absurd (Fin.ext hc.symm) (hχ i₁)
  · obtain ⟨hj, htok, _⟩ := parseX_a_tok_a_inj (hea i₁) (hea i₂) hpx
    rw [assign.he_inj htok, hj]

theorem Q_pos_fps_eq_sum (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3)
    (hχ : ∀ i : Fin m, χ (src i) ≠ χ (dst i)) :
    Q_pos_fps P assign src dst χ =
      (∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) *
        (1 + FPS.single (zWord (2 * P.r)) 1) +
      (∑ v : Fin n, (∑ j ∈ Finset.range (posShift P χ v), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.d v) 1) +
      (∑ i : Fin m, (∑ j ∈ Finset.range (P.p - 3), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.e i ++ List.replicate (χ (src i)).val AB.a) 1) +
      (∑ i : Fin m, (∑ j ∈ Finset.range (P.p - 2), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.e i ++ List.replicate (χ (dst i)).val AB.a) 1) := by
  classical
  let S₁ : Finset (ℕ ⊕ ℕ ⊕ (Fin n × ℕ) ⊕ (Fin m × ℕ) ⊕ (Fin m × ℕ)) :=
    (Finset.range P.p).image Sum.inl
  let S₂ : Finset (ℕ ⊕ ℕ ⊕ (Fin n × ℕ) ⊕ (Fin m × ℕ) ⊕ (Fin m × ℕ)) :=
    (Finset.range P.p).image (fun j => Sum.inr (Sum.inl j))
  let S₃ : Finset (ℕ ⊕ ℕ ⊕ (Fin n × ℕ) ⊕ (Fin m × ℕ) ⊕ (Fin m × ℕ)) :=
    ((Finset.univ : Finset (Fin n)).biUnion (fun v =>
      (Finset.range (posShift P χ v)).image (fun j => (v, j)))).image (fun p => Sum.inr (Sum.inr (Sum.inl p)))
  let S₄ : Finset (ℕ ⊕ ℕ ⊕ (Fin n × ℕ) ⊕ (Fin m × ℕ) ⊕ (Fin m × ℕ)) :=
    ((Finset.univ : Finset (Fin m)).biUnion (fun i =>
      (Finset.range (P.p - 3)).image (fun j => (i, j)))).image
      (fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
  let S₅ : Finset (ℕ ⊕ ℕ ⊕ (Fin n × ℕ) ⊕ (Fin m × ℕ) ⊕ (Fin m × ℕ)) :=
    ((Finset.univ : Finset (Fin m)).biUnion (fun i =>
      (Finset.range (P.p - 2)).image (fun j => (i, j)))).image
      (fun p => Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))
  let S := S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅
  have hQ_eq : Q_pos_set P assign src dst χ = S.image (qCode P assign src dst χ) := by
    ext w
    simp only [Q_pos_set, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨v, j, hj, rfl⟩) | ⟨i, j, hj, rfl⟩) | ⟨i, j, hj, rfl⟩)
      · exact ⟨Sum.inl j, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)))), rfl⟩
      · exact ⟨Sum.inr (Sum.inl j), Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)))), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl (v, j))), Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, j), Finset.mem_biUnion.mpr
            ⟨v, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩, rfl⟩))), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))), Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩, rfl⟩)), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩, rfl⟩), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      dsimp only [S, S₁, S₂, S₃, S₄, S₅] at hc
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hc
      rcases hc with (((hc | hc) | hc) | hc) | hc
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨j, hj, rfl⟩
        left; left; left; left; exact ⟨j, Finset.mem_range.mp hj, rfl⟩
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨j, hj, rfl⟩
        left; left; left; right; exact ⟨j, Finset.mem_range.mp hj, rfl⟩
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨v, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨v', _, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', hj', heq⟩
        cases heq
        left; left; right; exact ⟨v, j, Finset.mem_range.mp hj', rfl⟩
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨i, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨i', _, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', hj', heq⟩
        cases heq
        left; right; exact ⟨i, j, Finset.mem_range.mp hj', rfl⟩
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨i, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨i', _, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', hj', heq⟩
        cases heq
        right; exact ⟨i, j, Finset.mem_range.mp hj', rfl⟩
  rw [Q_pos_fps, hQ_eq, char_image_eq_sum_single _ _ (qCode_inj P assign src dst χ hχ).injOn]
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [S₁, S₂, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro c h1 h2
    dsimp only [S₁, S₂, S₃] at h1 h2
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨_, _, rfl⟩
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at h1
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hd1234 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := by
    rw [Finset.disjoint_left]; intro c h1 h2
    dsimp only [S₁, S₂, S₃, S₄] at h1 h2
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨_, _, rfl⟩
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image] at h1
    rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  have hd12345 : Disjoint (S₁ ∪ S₂ ∪ S₃ ∪ S₄) S₅ := by
    rw [Finset.disjoint_left]; intro c h1 h2
    dsimp only [S₁, S₂, S₃, S₄, S₅] at h1 h2
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨_, _, rfl⟩
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_image,
      Finset.mem_image, Finset.mem_image, Finset.mem_image] at h1
    rcases h1 with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  dsimp [S]
  rw [Finset.sum_union hd12345, Finset.sum_union hd1234, Finset.sum_union hd123,
    Finset.sum_union hd12]
  have hS₁ : (∑ c ∈ S₁, FPS.single (qCode P assign src dst χ c) (1 : ℤ)) =
      ∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1 := by
    dsimp [S₁]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    rfl
  have hS₂ : (∑ c ∈ S₂, FPS.single (qCode P assign src dst χ c) (1 : ℤ)) =
      (∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) *
        FPS.single (zWord (2 * P.r)) 1 := by
    dsimp [S₂]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [qCode, FPS.single_mul_single]
  have hS₃ : (∑ c ∈ S₃, FPS.single (qCode P assign src dst χ c) (1 : ℤ)) =
      ∑ v : Fin n, (∑ j ∈ Finset.range (posShift P χ v), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.d v) 1 := by
    dsimp [S₃]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [qCode, FPS.single_mul_single]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      rcases h1 with ⟨j₁, _, rfl⟩
      rcases h2 with ⟨j₂, _, he⟩
      exact hne ((Prod.ext_iff.mp he).1.symm)
  have hS₄ : (∑ c ∈ S₄, FPS.single (qCode P assign src dst χ c) (1 : ℤ)) =
      ∑ i : Fin m, (∑ j ∈ Finset.range (P.p - 3), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.e i ++ List.replicate (χ (src i)).val AB.a) 1 := by
    dsimp [S₄]
    rw [Finset.sum_image (fun _ _ _ _ h =>
      Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [qCode, FPS.single_mul_single, List.append_assoc]
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      rcases h1 with ⟨j₁, _, rfl⟩
      rcases h2 with ⟨j₂, _, he⟩
      exact hne ((Prod.ext_iff.mp he).1.symm)
  have hS₅ : (∑ c ∈ S₅, FPS.single (qCode P assign src dst χ c) (1 : ℤ)) =
      ∑ i : Fin m, (∑ j ∈ Finset.range (P.p - 2), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.e i ++ List.replicate (χ (dst i)).val AB.a) 1 := by
    dsimp [S₅]
    rw [Finset.sum_image (fun _ _ _ _ h =>
      Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [qCode, FPS.single_mul_single, List.append_assoc]
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      rcases h1 with ⟨j₁, _, rfl⟩
      rcases h2 with ⟨j₂, _, he⟩
      exact hne ((Prod.ext_iff.mp he).1.symm)
  rw [hS₁, hS₂, hS₃, hS₄, hS₅, mul_add, mul_one]

/-! ### Explicit Form of `B = 1 + (X - 1) * Q_pos` -/

private theorem B_del_set_fps (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3)
    (hχ : ∀ i : Fin m, χ (src i) ≠ χ (dst i)) :
    (FPS.char (B_del_set P assign src dst χ : Set (List AB)) : FPS AB ℤ) =
      (∑ v : Fin n, FPS.single (assign.d v) 1) +
      (∑ i : Fin m, FPS.single (assign.e i ++ List.replicate (χ (src i)).val AB.a) 1) +
      (∑ i : Fin m, FPS.single (assign.e i ++ List.replicate (χ (dst i)).val AB.a) 1) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hda : ∀ v, assign.d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.2
  have hea : ∀ i, assign.e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2
  have hd_parse : ∀ v, parseX (2 * P.r) (assign.d v) = [assign.d v] :=
    fun v => parseX_of_mem (tokenPool_mem_spec hr1 (assign.hd_pool v)).1
  have hf_parse : ∀ i, parseX (2 * P.r) (assign.e i ++ List.replicate (χ (src i)).val AB.a) =
      [assign.e i] ++ List.replicate (χ (src i)).val [AB.a] := fun i => by
    simp [parseX_append_of_mem (tokenPool_mem_spec hr1 (assign.he_pool i)).1]
  have hg_parse : ∀ i, parseX (2 * P.r) (assign.e i ++ List.replicate (χ (dst i)).val AB.a) =
      [assign.e i] ++ List.replicate (χ (dst i)).val [AB.a] := fun i => by
    simp [parseX_append_of_mem (tokenPool_mem_spec hr1 (assign.he_pool i)).1]
  have hd12 : Disjoint (Finset.univ.image assign.d)
      (Finset.univ.image (fun i => assign.e i ++ List.replicate (χ (src i)).val AB.a)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨v, rfl⟩
    rcases h2 with ⟨i, hi⟩
    have hpx := congrArg (parseX (2 * P.r)) hi
    rw [hf_parse, hd_parse] at hpx
    exact assign.hde_disj v i (List.cons.inj hpx).1.symm
  have hd12_3 : Disjoint
      (Finset.univ.image assign.d ∪
        Finset.univ.image (fun i => assign.e i ++ List.replicate (χ (src i)).val AB.a))
      (Finset.univ.image (fun i => assign.e i ++ List.replicate (χ (dst i)).val AB.a)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨i₂, rfl⟩
    rcases h1 with ⟨v, hv⟩ | ⟨i₁, hi⟩
    · have hpx := congrArg (parseX (2 * P.r)) hv
      rw [hd_parse, hg_parse] at hpx
      exact assign.hde_disj v i₂ (List.cons.inj hpx).1
    · have hpx := congrArg (parseX (2 * P.r)) hi
      rw [hf_parse, hg_parse] at hpx
      have hcons := List.cons.inj hpx
      have hieq := assign.he_inj hcons.1
      subst hieq
      have hlen := congrArg List.length hcons.2
      change (List.replicate (χ (src i₁)).val [AB.a]).length =
        (List.replicate (χ (dst i₁)).val [AB.a]).length at hlen
      rw [List.length_replicate, List.length_replicate] at hlen
      exact hχ i₁ (Fin.ext hlen)
  have hinj_f : Function.Injective (fun i => assign.e i ++ List.replicate (χ (src i)).val AB.a) := by
    intro i₁ i₂ heq
    have hpx := congrArg (parseX (2 * P.r)) heq
    rw [hf_parse, hf_parse] at hpx
    obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (j₁ := 0) (j₂ := 0)
      (hea i₁) (hea i₂) (by simpa using hpx)
    exact assign.he_inj htok
  have hinj_g : Function.Injective (fun i => assign.e i ++ List.replicate (χ (dst i)).val AB.a) := by
    intro i₁ i₂ heq
    have hpx := congrArg (parseX (2 * P.r)) heq
    rw [hg_parse, hg_parse] at hpx
    obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (j₁ := 0) (j₂ := 0)
      (hea i₁) (hea i₂) (by simpa using hpx)
    exact assign.he_inj htok
  rw [B_del_set, char_union_of_disjoint _ _ hd12_3, char_union_of_disjoint _ _ hd12]
  rw [char_image_eq_sum_single _ _ assign.hd_inj.injOn,
    char_image_eq_sum_single _ _ hinj_f.injOn,
    char_image_eq_sum_single _ _ hinj_g.injOn]

private theorem B_del_set_subset_B0_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    B_del_set P assign src dst χ ⊆ B0_set P := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  intro w hw
  simp only [B_del_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
  rcases hw with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · obtain ⟨hdX, hdz, hda⟩ := tokenPool_mem_spec hr1 (assign.hd_pool v)
    have hmem : assign.d v ∈ B0_xWords P :=
      mem_B0_xWords.mpr ⟨assign.d v, Finset.mem_erase.mpr ⟨hda, hdX⟩, 0, by omega, Or.inl (by simp)⟩
    exact mem_B0_set.mpr (Or.inr (Or.inr ⟨hmem, hdz⟩))
  · obtain ⟨heX, hez, hea⟩ := tokenPool_mem_spec hr1 (assign.he_pool i)
    have hmem : assign.e i ++ List.replicate (χ (src i)).val AB.a ∈ B0_xWords P :=
      mem_B0_xWords.mpr ⟨assign.e i, Finset.mem_erase.mpr ⟨hea, heX⟩,
        (χ (src i)).val, by have := (χ (src i)).isLt; omega, Or.inl rfl⟩
    have hnez : assign.e i ++ List.replicate (χ (src i)).val AB.a ≠ zWord (2 * P.r) := by
      intro heq
      have hpx := congrArg (parseX (2 * P.r)) heq
      rw [parseX_append_of_mem heX, parseX_replicate_a, parseX_of_mem (zWord_mem_X_set (2 * P.r))] at hpx
      exact hez (List.cons.inj hpx).1
    exact mem_B0_set.mpr (Or.inr (Or.inr ⟨hmem, hnez⟩))
  · obtain ⟨heX, hez, hea⟩ := tokenPool_mem_spec hr1 (assign.he_pool i)
    have hmem : assign.e i ++ List.replicate (χ (dst i)).val AB.a ∈ B0_xWords P :=
      mem_B0_xWords.mpr ⟨assign.e i, Finset.mem_erase.mpr ⟨hea, heX⟩,
        (χ (dst i)).val, by have := (χ (dst i)).isLt; omega, Or.inl rfl⟩
    have hnez : assign.e i ++ List.replicate (χ (dst i)).val AB.a ≠ zWord (2 * P.r) := by
      intro heq
      have hpx := congrArg (parseX (2 * P.r)) heq
      rw [parseX_append_of_mem heX, parseX_replicate_a, parseX_of_mem (zWord_mem_X_set (2 * P.r))] at hpx
      exact hez (List.cons.inj hpx).1
    exact mem_B0_set.mpr (Or.inr (Or.inr ⟨hmem, hnez⟩))

private theorem B_add_a_set_fps (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    (FPS.char (B_add_a_set P assign src dst χ : Set (List AB)) : FPS AB ℤ) =
      (∑ v : Fin n, FPS.single (List.replicate (posShift P χ v) AB.a ++ assign.d v) 1) +
      (∑ i : Fin m, FPS.single (fWord P assign src χ i) 1) +
      (∑ i : Fin m, FPS.single (gWord P assign dst χ i) 1) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hda : ∀ v, assign.d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.2
  have hea : ∀ i, assign.e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2
  have hd_parse : ∀ v, parseX (2 * P.r) (List.replicate (posShift P χ v) AB.a ++ assign.d v) =
      List.replicate (posShift P χ v) [AB.a] ++ [assign.d v] := fun v => by
    simp [parseX_replicate_a_append, parseX_of_mem (tokenPool_mem_spec hr1 (assign.hd_pool v)).1]
  have hd12 : Disjoint
      (Finset.univ.image (fun v => List.replicate (posShift P χ v) AB.a ++ assign.d v))
      (Finset.univ.image (fWord P assign src χ)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨v, rfl⟩
    rcases h2 with ⟨i, hi⟩
    have hpx := congrArg (parseX (2 * P.r)) hi
    rw [fWord_parseX, hd_parse] at hpx
    obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₂ := 0) (hea i) (hda v) (by simpa using hpx)
    exact assign.hde_disj v i htok.symm
  have hd12_3 : Disjoint
      (Finset.univ.image (fun v => List.replicate (posShift P χ v) AB.a ++ assign.d v) ∪
        Finset.univ.image (fWord P assign src χ))
      (Finset.univ.image (gWord P assign dst χ)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨i₂, rfl⟩
    rcases h1 with ⟨v, hv⟩ | ⟨i₁, hi⟩
    · have hpx := congrArg (parseX (2 * P.r)) hv
      rw [hd_parse, gWord_parseX] at hpx
      obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) (hda v) (hea i₂) (by simpa using hpx)
      exact assign.hde_disj v i₂ htok
    · have hpx := congrArg (parseX (2 * P.r)) hi
      rw [fWord_parseX, gWord_parseX] at hpx
      obtain ⟨hj, _, _⟩ := parseX_a_tok_a_inj (hea i₁) (hea i₂) hpx
      omega
  have hinj_d : Function.Injective (fun v => List.replicate (posShift P χ v) AB.a ++ assign.d v) := by
    intro v₁ v₂ heq
    have hpx := congrArg (parseX (2 * P.r)) heq
    rw [hd_parse, hd_parse] at hpx
    obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) (c₂ := 0)
      (hda v₁) (hda v₂) (by simpa using hpx)
    exact assign.hd_inj htok
  have hinj_f : Function.Injective (fWord P assign src χ) := by
    intro i₁ i₂ heq
    have hpx := congrArg (parseX (2 * P.r)) heq
    rw [fWord_parseX, fWord_parseX] at hpx
    obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (hea i₁) (hea i₂) hpx
    exact assign.he_inj htok
  have hinj_g : Function.Injective (gWord P assign dst χ) := by
    intro i₁ i₂ heq
    have hpx := congrArg (parseX (2 * P.r)) heq
    rw [gWord_parseX, gWord_parseX] at hpx
    obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (hea i₁) (hea i₂) hpx
    exact assign.he_inj htok
  rw [B_add_a_set, char_union_of_disjoint _ _ hd12_3, char_union_of_disjoint _ _ hd12]
  rw [char_image_eq_sum_single _ _ hinj_d.injOn,
    char_image_eq_sum_single _ _ hinj_f.injOn,
    char_image_eq_sum_single _ _ hinj_g.injOn]

def bAddXCode (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    ((List AB × Fin n) × ℕ) ⊕ ((List AB × Fin m) × ℕ) ⊕ ((List AB × Fin m) × ℕ) → List AB
  | Sum.inl ((x, v), j) => x ++ List.replicate j AB.a ++ assign.d v
  | Sum.inr (Sum.inl ((x, i), j)) =>
      x ++ List.replicate j AB.a ++ assign.e i ++ List.replicate (χ (src i)).val AB.a
  | Sum.inr (Sum.inr ((x, i), j)) =>
      x ++ List.replicate j AB.a ++ assign.e i ++ List.replicate (χ (dst i)).val AB.a

private theorem bAddXCode_parseX (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {x : List AB} (hx : x ∈ X_set (2 * P.r)) :
    (∀ v j, parseX (2 * P.r) (bAddXCode P assign src dst χ (Sum.inl ((x, v), j))) =
      [x] ++ List.replicate j [AB.a] ++ [assign.d v]) ∧
    (∀ i j, parseX (2 * P.r) (bAddXCode P assign src dst χ (Sum.inr (Sum.inl ((x, i), j)))) =
      [x] ++ List.replicate j [AB.a] ++ [assign.e i] ++
        List.replicate (χ (src i)).val [AB.a]) ∧
    (∀ i j, parseX (2 * P.r) (bAddXCode P assign src dst χ (Sum.inr (Sum.inr ((x, i), j)))) =
      [x] ++ List.replicate j [AB.a] ++ [assign.e i] ++
        List.replicate (χ (dst i)).val [AB.a]) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  refine ⟨fun v j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have hdX := (tokenPool_mem_spec hr1 (assign.hd_pool v)).1
    simp [bAddXCode, List.append_assoc, parseX_append_of_mem hx, parseX_replicate_a_append,
      parseX_of_mem hdX]
  · have heX := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
    simp [bAddXCode, List.append_assoc, parseX_append_of_mem hx, parseX_replicate_a_append,
      parseX_append_of_mem heX]
  · have heX := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
    simp [bAddXCode, List.append_assoc, parseX_append_of_mem hx, parseX_replicate_a_append,
      parseX_append_of_mem heX]

private theorem B_add_x_set_fps (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3)
    (hχ : ∀ i : Fin m, χ (src i) ≠ χ (dst i)) :
    (FPS.char (B_add_x_set P assign src dst χ : Set (List AB)) : FPS AB ℤ) =
      (∑ v : Fin n,
        FPS.char (((X_set (2 * P.r)).erase [AB.a] : Finset (List AB)) : Set (List AB)) *
          (∑ j ∈ Finset.range (posShift P χ v), FPS.single (List.replicate j AB.a) 1) *
          FPS.single (assign.d v) 1) +
      (∑ i : Fin m,
        FPS.char (((X_set (2 * P.r)).erase [AB.a] : Finset (List AB)) : Set (List AB)) *
          (∑ j ∈ Finset.range (P.p - 3), FPS.single (List.replicate j AB.a) 1) *
          FPS.single (assign.e i ++ List.replicate (χ (src i)).val AB.a) 1) +
      (∑ i : Fin m,
        FPS.char (((X_set (2 * P.r)).erase [AB.a] : Finset (List AB)) : Set (List AB)) *
          (∑ j ∈ Finset.range (P.p - 2), FPS.single (List.replicate j AB.a) 1) *
          FPS.single (assign.e i ++ List.replicate (χ (dst i)).val AB.a) 1) := by
  classical
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hda : ∀ v, assign.d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.2
  have hea : ∀ i, assign.e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2
  let X' := (X_set (2 * P.r)).erase [AB.a]
  let S₁ : Finset (((List AB × Fin n) × ℕ) ⊕ ((List AB × Fin m) × ℕ) ⊕ ((List AB × Fin m) × ℕ)) :=
    ((X' ×ˢ (Finset.univ : Finset (Fin n))).biUnion (fun p =>
      (Finset.range (posShift P χ p.2)).image (fun j => (p, j)))).image Sum.inl
  let S₂ : Finset (((List AB × Fin n) × ℕ) ⊕ ((List AB × Fin m) × ℕ) ⊕ ((List AB × Fin m) × ℕ)) :=
    ((X' ×ˢ (Finset.univ : Finset (Fin m))).biUnion (fun p =>
      (Finset.range (P.p - 3)).image (fun j => (p, j)))).image (fun q => Sum.inr (Sum.inl q))
  let S₃ : Finset (((List AB × Fin n) × ℕ) ⊕ ((List AB × Fin m) × ℕ) ⊕ ((List AB × Fin m) × ℕ)) :=
    ((X' ×ˢ (Finset.univ : Finset (Fin m))).biUnion (fun p =>
      (Finset.range (P.p - 2)).image (fun j => (p, j)))).image (fun q => Sum.inr (Sum.inr q))
  let S := S₁ ∪ S₂ ∪ S₃
  have hS_eq : B_add_x_set P assign src dst χ = S.image (bAddXCode P assign src dst χ) := by
    ext w
    simp only [B_add_x_set, Finset.mem_union, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_range]
    constructor
    · rintro ((⟨⟨x, v⟩, hx, j, hj, rfl⟩ | ⟨⟨x, i⟩, hx, j, hj, rfl⟩) | ⟨⟨x, i⟩, hx, j, hj, rfl⟩)
      · dsimp only at hx
        exact ⟨Sum.inl ((x, v), j),
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨((x, v), j), Finset.mem_biUnion.mpr ⟨(x, v), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩,
              Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩, rfl⟩)), rfl⟩
      · dsimp only at hx
        exact ⟨Sum.inr (Sum.inl ((x, i), j)),
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨((x, i), j), Finset.mem_biUnion.mpr ⟨(x, i), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩,
              Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩, rfl⟩)), rfl⟩
      · dsimp only at hx
        exact ⟨Sum.inr (Sum.inr ((x, i), j)),
          Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨((x, i), j), Finset.mem_biUnion.mpr ⟨(x, i), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩,
              Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩, rfl⟩), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      dsimp only [S, S₁, S₂, S₃] at hc
      rw [Finset.mem_union, Finset.mem_union] at hc
      rcases hc with (hc | hc) | hc
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨⟨x, v⟩, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨⟨x', v'⟩, hprod, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', hj', heq⟩
        cases heq
        left; left; exact ⟨(x, v), (Finset.mem_product.mp hprod).1, j, Finset.mem_range.mp hj', rfl⟩
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨⟨x, i⟩, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨⟨x', i'⟩, hprod, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', hj', heq⟩
        cases heq
        left; right; exact ⟨(x, i), (Finset.mem_product.mp hprod).1, j, Finset.mem_range.mp hj', rfl⟩
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨⟨x, i⟩, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨⟨x', i'⟩, hprod, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', hj', heq⟩
        cases heq
        right; exact ⟨(x, i), (Finset.mem_product.mp hprod).1, j, Finset.mem_range.mp hj', rfl⟩
  have hinj : Set.InjOn (bAddXCode P assign src dst χ) (S : Set _) := by
    have hc_mem : ∀ {c}, c ∈ S →
        match c with
        | Sum.inl ((x, _), _) => x ∈ X_set (2 * P.r)
        | Sum.inr (Sum.inl ((x, _), _)) => x ∈ X_set (2 * P.r)
        | Sum.inr (Sum.inr ((x, _), _)) => x ∈ X_set (2 * P.r) := by
      intro c hc
      dsimp only [S, S₁, S₂, S₃] at hc
      rw [Finset.mem_union, Finset.mem_union] at hc
      rcases hc with (hc | hc) | hc
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨⟨x, v⟩, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨⟨x', v'⟩, hprod, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', _, heq⟩
        cases heq
        exact (Finset.mem_erase.mp (Finset.mem_product.mp hprod).1).2
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨⟨x, i⟩, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨⟨x', i'⟩, hprod, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', _, heq⟩
        cases heq
        exact (Finset.mem_erase.mp (Finset.mem_product.mp hprod).1).2
      · rw [Finset.mem_image] at hc
        rcases hc with ⟨⟨⟨x, i⟩, j⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨⟨x', i'⟩, hprod, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨j', _, heq⟩
        cases heq
        exact (Finset.mem_erase.mp (Finset.mem_product.mp hprod).1).2
    intro c₁ h₁ c₂ h₂ heq
    have hx₁ := hc_mem h₁
    have hx₂ := hc_mem h₂
    have hpx := congrArg (parseX (2 * P.r)) heq
    rcases c₁ with ⟨⟨x₁, v₁⟩, j₁⟩ | ⟨⟨x₁, i₁⟩, j₁⟩ | ⟨⟨x₁, i₁⟩, j₁⟩ <;>
      rcases c₂ with ⟨⟨x₂, v₂⟩, j₂⟩ | ⟨⟨x₂, i₂⟩, j₂⟩ | ⟨⟨x₂, i₂⟩, j₂⟩
    · rw [(bAddXCode_parseX P assign src dst χ hx₁).1,
        (bAddXCode_parseX P assign src dst χ hx₂).1] at hpx
      obtain ⟨hx, hj, htok, _⟩ := parseX_x_a_tok_a_inj (c₁ := 0) (c₂ := 0)
        (hda v₁) (hda v₂) (by simpa using hpx)
      rw [hx, hj, assign.hd_inj htok]
    · exfalso
      rw [(bAddXCode_parseX P assign src dst χ hx₁).1,
        (bAddXCode_parseX P assign src dst χ hx₂).2.1] at hpx
      obtain ⟨_, _, htok, _⟩ := parseX_x_a_tok_a_inj (c₁ := 0)
        (hda v₁) (hea i₂) (by simpa using hpx)
      exact assign.hde_disj v₁ i₂ htok
    · exfalso
      rw [(bAddXCode_parseX P assign src dst χ hx₁).1,
        (bAddXCode_parseX P assign src dst χ hx₂).2.2] at hpx
      obtain ⟨_, _, htok, _⟩ := parseX_x_a_tok_a_inj (c₁ := 0)
        (hda v₁) (hea i₂) (by simpa using hpx)
      exact assign.hde_disj v₁ i₂ htok
    · exfalso
      rw [(bAddXCode_parseX P assign src dst χ hx₁).2.1,
        (bAddXCode_parseX P assign src dst χ hx₂).1] at hpx
      obtain ⟨_, _, htok, _⟩ := parseX_x_a_tok_a_inj (c₂ := 0)
        (hea i₁) (hda v₂) (by simpa using hpx)
      exact assign.hde_disj v₂ i₁ htok.symm
    · rw [(bAddXCode_parseX P assign src dst χ hx₁).2.1,
        (bAddXCode_parseX P assign src dst χ hx₂).2.1] at hpx
      obtain ⟨hx, hj, htok, _⟩ := parseX_x_a_tok_a_inj (hea i₁) (hea i₂) hpx
      rw [hx, hj, assign.he_inj htok]
    · exfalso
      rw [(bAddXCode_parseX P assign src dst χ hx₁).2.1,
        (bAddXCode_parseX P assign src dst χ hx₂).2.2] at hpx
      obtain ⟨_, _, htok, hc⟩ := parseX_x_a_tok_a_inj (hea i₁) (hea i₂) hpx
      have hi := assign.he_inj htok
      subst hi
      exact hχ i₁ (Fin.ext hc)
    · exfalso
      rw [(bAddXCode_parseX P assign src dst χ hx₁).2.2,
        (bAddXCode_parseX P assign src dst χ hx₂).1] at hpx
      obtain ⟨_, _, htok, _⟩ := parseX_x_a_tok_a_inj (c₂ := 0)
        (hea i₁) (hda v₂) (by simpa using hpx)
      exact assign.hde_disj v₂ i₁ htok.symm
    · exfalso
      rw [(bAddXCode_parseX P assign src dst χ hx₁).2.2,
        (bAddXCode_parseX P assign src dst χ hx₂).2.1] at hpx
      obtain ⟨_, _, htok, hc⟩ := parseX_x_a_tok_a_inj (hea i₁) (hea i₂) hpx
      have hi := assign.he_inj htok
      subst hi
      exact hχ i₁ (Fin.ext hc.symm)
    · rw [(bAddXCode_parseX P assign src dst χ hx₁).2.2,
        (bAddXCode_parseX P assign src dst χ hx₂).2.2] at hpx
      obtain ⟨hx, hj, htok, _⟩ := parseX_x_a_tok_a_inj (hea i₁) (hea i₂) hpx
      rw [hx, hj, assign.he_inj htok]
  rw [hS_eq, char_image_eq_sum_single _ _ hinj]
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [S₁, S₂, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro c h1 h2
    dsimp only [S₁, S₂, S₃] at h1 h2
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨_, _, rfl⟩
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at h1
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  dsimp [S]
  rw [Finset.sum_union hd123, Finset.sum_union hd12]
  have hX'_sum : (FPS.char (X' : Set (List AB)) : FPS AB ℤ) = ∑ x ∈ X', FPS.single x 1 :=
    char_finset_eq_sum_single X'
  have hS₁ : (∑ c ∈ S₁, FPS.single (bAddXCode P assign src dst χ c) (1 : ℤ)) =
      ∑ v : Fin n, FPS.char (X' : Set (List AB)) *
        (∑ j ∈ Finset.range (posShift P χ v), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.d v) 1 := by
    dsimp [S₁]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hX'_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [bAddXCode, FPS.single_mul_single]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hne ((Prod.ext_iff.mp h).1.symm)
  have hS₂ : (∑ c ∈ S₂, FPS.single (bAddXCode P assign src dst χ c) (1 : ℤ)) =
      ∑ i : Fin m, FPS.char (X' : Set (List AB)) *
        (∑ j ∈ Finset.range (P.p - 3), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.e i ++ List.replicate (χ (src i)).val AB.a) 1 := by
    dsimp [S₂]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))]
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hX'_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [bAddXCode, FPS.single_mul_single, List.append_assoc]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hne ((Prod.ext_iff.mp h).1.symm)
  have hS₃ : (∑ c ∈ S₃, FPS.single (bAddXCode P assign src dst χ c) (1 : ℤ)) =
      ∑ i : Fin m, FPS.char (X' : Set (List AB)) *
        (∑ j ∈ Finset.range (P.p - 2), FPS.single (List.replicate j AB.a) 1) *
        FPS.single (assign.e i ++ List.replicate (χ (dst i)).val AB.a) 1 := by
    dsimp [S₃]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))]
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hX'_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [bAddXCode, FPS.single_mul_single, List.append_assoc]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hne ((Prod.ext_iff.mp h).1.symm)
  rw [hS₁, hS₂, hS₃]

private theorem B_pos_sets_disjoint (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    Disjoint (B0_set P) (B_add_a_set P assign src dst χ) ∧
    Disjoint (B0_set P) (B_add_x_set P assign src dst χ) ∧
    Disjoint (B_add_a_set P assign src dst χ) (B_add_x_set P assign src dst χ) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hda : ∀ v, assign.d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.2
  have hdz : ∀ v, assign.d v ≠ zWord (2 * P.r) :=
    fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.1
  have hea : ∀ i, assign.e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2
  have hez : ∀ i, assign.e i ≠ zWord (2 * P.r) :=
    fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.1
  have hza : zWord (2 * P.r) ≠ [AB.a] := zWord_ne_a (2 * P.r)
  have haddA_parse : ∀ {w}, w ∈ B_add_a_set P assign src dst χ →
      ∃ j ≥ 1, ∃ t ≠ [AB.a], ∃ c : ℕ,
        t ≠ zWord (2 * P.r) ∧
        parseX (2 * P.r) w = List.replicate j [AB.a] ++ [t] ++ List.replicate c [AB.a] := by
    intro w hw
    simp only [B_add_a_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · have hs : 1 ≤ posShift P χ v := by
        have := (χ v).isLt; dsimp [posShift]; omega
      refine ⟨posShift P χ v, hs, assign.d v, hda v, 0, hdz v, ?_⟩
      simp [parseX_replicate_a_append, parseX_of_mem (tokenPool_mem_spec hr1 (assign.hd_pool v)).1]
    · refine ⟨P.p - 3, by omega, assign.e i, hea i, (χ (src i)).val, hez i, fWord_parseX P assign src χ i⟩
    · refine ⟨P.p - 2, by omega, assign.e i, hea i, (χ (dst i)).val, hez i, gWord_parseX P assign dst χ i⟩
  have haddX_parse : ∀ {w}, w ∈ B_add_x_set P assign src dst χ →
      ∃ x ∈ (X_set (2 * P.r)).erase [AB.a], ∃ j : ℕ, ∃ t ≠ [AB.a], ∃ c : ℕ,
        t ≠ zWord (2 * P.r) ∧
        parseX (2 * P.r) w = [x] ++ List.replicate j [AB.a] ++ [t] ++ List.replicate c [AB.a] := by
    intro w hw
    simp only [B_add_x_set, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with (⟨⟨x, v⟩, hx, j, _, rfl⟩ | ⟨⟨x, i⟩, hx, j, _, rfl⟩) |
        ⟨⟨x, i⟩, hx, j, _, rfl⟩
    · refine ⟨x, hx, j, assign.d v, hda v, 0, hdz v, ?_⟩
      have hxX := (Finset.mem_erase.mp hx).2
      have hdX := (tokenPool_mem_spec hr1 (assign.hd_pool v)).1
      simp [List.append_assoc, parseX_append_of_mem hxX, parseX_replicate_a_append, parseX_of_mem hdX]
    · refine ⟨x, hx, j, assign.e i, hea i, (χ (src i)).val, hez i, ?_⟩
      have hxX := (Finset.mem_erase.mp hx).2
      have heX := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
      simp [List.append_assoc, parseX_append_of_mem hxX, parseX_replicate_a_append,
        parseX_append_of_mem heX]
    · refine ⟨x, hx, j, assign.e i, hea i, (χ (dst i)).val, hez i, ?_⟩
      have hxX := (Finset.mem_erase.mp hx).2
      have heX := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
      simp [List.append_assoc, parseX_append_of_mem hxX, parseX_replicate_a_append,
        parseX_append_of_mem heX]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro w hw0 hwA
    obtain ⟨j, hj, t, ht_a, c, ht_z, hpA⟩ := haddA_parse hwA
    rcases parseX_B0_set_mem hw0 with h0 | h0 | ⟨x, hx, j', _, h0 | h0⟩
    · rw [h0] at hpA
      have hmem : t ∈ List.replicate P.p [AB.a] := by rw [hpA]; simp
      exact ht_a (List.mem_replicate.mp hmem).2
    · rw [h0] at hpA
      obtain ⟨_, htok, _⟩ := parseX_a_tok_a_inj (c₁ := 0) hza ht_a (by simpa using hpA)
      exact ht_z htok.symm
    · rw [h0] at hpA
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j₀, hj₀⟩
      rw [hj₀, List.replicate_succ] at hpA
      simp only [List.cons_append] at hpA
      exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpA).1
    · rw [h0] at hpA
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j₀, hj₀⟩
      rw [hj₀, List.replicate_succ] at hpA
      simp only [List.cons_append] at hpA
      exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpA).1
  · rw [Finset.disjoint_left]
    intro w hw0 hwX
    obtain ⟨x, hx, j, t, ht_a, c, ht_z, hpX⟩ := haddX_parse hwX
    rcases parseX_B0_set_mem hw0 with h0 | h0 | ⟨x₀, hx₀, j₀, _, h0 | h0⟩
    · rw [h0] at hpX
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨p', hp'⟩
      rw [hp', List.replicate_succ] at hpX
      simp only [List.cons_append] at hpX
      exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpX).1.symm
    · rw [h0] at hpX
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨p', hp'⟩
      rw [hp', List.replicate_succ] at hpX
      simp only [List.cons_append] at hpX
      exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpX).1.symm
    · rw [h0] at hpX
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hpX
      have hmem : t ∈ List.replicate j₀ [AB.a] := by
        rw [(List.cons.inj hpX).2]
        simp
      exact ht_a (List.mem_replicate.mp hmem).2
    · rw [h0] at hpX
      obtain ⟨_, _, htok, _⟩ := parseX_x_a_tok_a_inj (c₁ := 0) hza ht_a (by simpa using hpX)
      exact ht_z htok.symm
  · rw [Finset.disjoint_left]
    intro w hwA hwX
    obtain ⟨j₁, hj₁, _, _, _, _, hpA⟩ := haddA_parse hwA
    obtain ⟨x, hx, _, _, _, _, _, hpX⟩ := haddX_parse hwX
    rw [hpA] at hpX
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j₁ ≠ 0) with ⟨j₁', hj₁'⟩
    rw [hj₁', List.replicate_succ] at hpX
    simp only [List.cons_append] at hpX
    exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpX).1.symm

theorem B_pos_fps_eq (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3)
    (hχ : ∀ i : Fin m, χ (src i) ≠ χ (dst i)) :
    1 + (FPS.char (X_set (2 * P.r) : Set (List AB)) - 1) * Q_pos_fps P assign src dst χ =
      FPS.char (B_pos_set P assign src dst χ : Set (List AB)) := by
  set k := 2 * P.r
  set X' := (X_set k).erase [AB.a]
  have hXsplit : (FPS.char (X_set k : Set (List AB)) : FPS AB ℤ) - 1 =
      FPS.char (X' : Set (List AB)) + (FPS.single [AB.a] 1 - 1) := by
    ext w
    have ha : ([AB.a] : List AB) ∈ X_set k := mem_X_set.mpr (Or.inl rfl)
    classical
    simp only [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.add_coeff,
      FPS.char_coeff, Finset.mem_coe, Finset.mem_erase, ne_eq,
      ReutenauerFactorization.one_coeff, FPS.single_coeff, X']
    by_cases hwa : w = [AB.a]
    · subst hwa; simp [ha]
    · by_cases hw0 : w = []
      · subst hw0
        have hX0 : ([] : List AB) ∉ X_set k := fun h => X_set_ne_nil h rfl
        simp [hX0, hwa]
      · simp [hwa, hw0]
  have hterm : ∀ (t : ℕ) (y : List AB),
      ((FPS.char (X_set k : Set (List AB)) : FPS AB ℤ) - 1) *
          ((∑ j ∈ Finset.range t, FPS.single (List.replicate j AB.a) 1) * FPS.single y 1) =
        FPS.char (X' : Set (List AB)) *
          (∑ j ∈ Finset.range t, FPS.single (List.replicate j AB.a) 1) * FPS.single y 1 +
        FPS.single (List.replicate t AB.a ++ y) 1 - FPS.single y 1 := by
    intro t y
    rw [← mul_assoc, hXsplit, add_mul, sub_a_mul_pa t, add_mul, sub_mul, one_mul,
      FPS.single_mul_single, mul_one]
    noncomm_ring
  rw [Q_pos_fps_eq_sum P assign src dst χ hχ]
  rw [mul_add, mul_add, mul_add]
  have hB0 : (1 : FPS AB ℤ) + (FPS.char (X_set k : Set (List AB)) - 1) *
      ((∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) *
        (1 + FPS.single (zWord k) 1)) = FPS.char (B0_set P : Set (List AB)) := by
    rw [← mul_assoc]
    exact (B0_set_fps_eq P).symm
  rw [← add_assoc, ← add_assoc, ← add_assoc, hB0,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hfps_eq :
      (FPS.char (B0_set P : Set (List AB)) : FPS AB ℤ) -
        FPS.char (B_del_set P assign src dst χ : Set (List AB)) +
        FPS.char (B_add_a_set P assign src dst χ : Set (List AB)) +
        FPS.char (B_add_x_set P assign src dst χ : Set (List AB)) =
      (FPS.char (B0_set P : Set (List AB)) : FPS AB ℤ) -
        ((∑ x : Fin n, FPS.single (assign.d x) 1) +
          (∑ x : Fin m, FPS.single (assign.e x ++ List.replicate (χ (src x)).val AB.a) 1) +
          (∑ x : Fin m, FPS.single (assign.e x ++ List.replicate (χ (dst x)).val AB.a) 1)) +
        ((∑ x : Fin n, FPS.single (List.replicate (posShift P χ x) AB.a ++ assign.d x) 1) +
          (∑ x : Fin m, FPS.single (fWord P assign src χ x) 1) +
          (∑ x : Fin m, FPS.single (gWord P assign dst χ x) 1)) +
        ((∑ x : Fin n, FPS.char (X' : Set (List AB)) *
            (∑ j ∈ Finset.range (posShift P χ x), FPS.single (List.replicate j AB.a) 1) *
            FPS.single (assign.d x) 1) +
          (∑ x : Fin m, FPS.char (X' : Set (List AB)) *
            (∑ j ∈ Finset.range (P.p - 3), FPS.single (List.replicate j AB.a) 1) *
            FPS.single (assign.e x ++ List.replicate (χ (src x)).val AB.a) 1) +
          (∑ x : Fin m, FPS.char (X' : Set (List AB)) *
            (∑ j ∈ Finset.range (P.p - 2), FPS.single (List.replicate j AB.a) 1) *
            FPS.single (assign.e x ++ List.replicate (χ (dst x)).val AB.a) 1)) := by
    rw [B_del_set_fps P assign src dst χ hχ, B_add_a_set_fps P assign src dst χ,
      B_add_x_set_fps P assign src dst χ hχ]
  have hrearr :
      (FPS.char (B0_set P : Set (List AB)) : FPS AB ℤ) +
          ((∑ x : Fin n,
              FPS.char (X' : Set (List AB)) *
                (∑ j ∈ Finset.range (posShift P χ x), FPS.single (List.replicate j AB.a) 1) *
                FPS.single (assign.d x) 1) +
            (∑ x : Fin n, FPS.single (List.replicate (posShift P χ x) AB.a ++ assign.d x) 1) -
            ∑ x : Fin n, FPS.single (assign.d x) 1) +
          ((∑ x : Fin m,
              FPS.char (X' : Set (List AB)) *
                (∑ j ∈ Finset.range (P.p - 3), FPS.single (List.replicate j AB.a) 1) *
                FPS.single (assign.e x ++ List.replicate (χ (src x)).val AB.a) 1) +
            (∑ x : Fin m, FPS.single (List.replicate (P.p - 3) AB.a ++
              (assign.e x ++ List.replicate (χ (src x)).val AB.a)) 1) -
            ∑ x : Fin m, FPS.single (assign.e x ++ List.replicate (χ (src x)).val AB.a) 1) +
          ((∑ x : Fin m,
              FPS.char (X' : Set (List AB)) *
                (∑ j ∈ Finset.range (P.p - 2), FPS.single (List.replicate j AB.a) 1) *
                FPS.single (assign.e x ++ List.replicate (χ (dst x)).val AB.a) 1) +
            (∑ x : Fin m, FPS.single (List.replicate (P.p - 2) AB.a ++
              (assign.e x ++ List.replicate (χ (dst x)).val AB.a)) 1) -
            ∑ x : Fin m, FPS.single (assign.e x ++ List.replicate (χ (dst x)).val AB.a) 1) =
        (FPS.char (B0_set P : Set (List AB)) : FPS AB ℤ) -
          FPS.char (B_del_set P assign src dst χ : Set (List AB)) +
          FPS.char (B_add_a_set P assign src dst χ : Set (List AB)) +
          FPS.char (B_add_x_set P assign src dst χ : Set (List AB)) := by
    rw [hfps_eq]
    simp only [fWord, gWord, List.append_assoc]
    abel
  refine hrearr.trans ?_
  obtain ⟨hd0A, hd0X, hdAX⟩ := B_pos_sets_disjoint P assign src dst χ
  have hsub := B_del_set_subset_B0_set P assign src dst χ
  have hd_sdiff_A : Disjoint (B0_set P \ B_del_set P assign src dst χ)
      (B_add_a_set P assign src dst χ) :=
    hd0A.mono_left Finset.sdiff_subset
  have hd_sdiffA_X : Disjoint
      ((B0_set P \ B_del_set P assign src dst χ) ∪ B_add_a_set P assign src dst χ)
      (B_add_x_set P assign src dst χ) :=
    Finset.disjoint_union_left.mpr ⟨hd0X.mono_left Finset.sdiff_subset, hdAX⟩
  unfold B_pos_set
  rw [char_union_of_disjoint _ _ hd_sdiffA_X,
    char_union_of_disjoint _ _ hd_sdiff_A, char_sdiff_of_subset _ _ hsub]

/-! ### Properties of `B_pos_set` and Characteristic Identity for `C_pos_set` -/

theorem B_pos_set_ne_nil (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {w : List AB}
    (hw : w ∈ B_pos_set P assign src dst χ) : w ≠ [] := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  simp only [B_pos_set, Finset.mem_union, Finset.mem_sdiff] at hw
  rcases hw with (⟨hw0, _⟩ | hwA) | hwX
  · exact B0_set_ne_nil hw0
  · simp only [B_add_a_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwA
    intro hnil
    have hlen := congrArg List.length hnil
    rcases hwA with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · have hs : 1 ≤ posShift P χ v := by
        have := (χ v).isLt; dsimp [posShift]; omega
      simp at hlen; omega
    · simp [fWord] at hlen; omega
    · simp [gWord] at hlen; omega
  · simp only [B_add_x_set, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_range] at hwX
    intro hnil
    have hlen := congrArg List.length hnil
    rcases hwX with (⟨⟨x, v⟩, hx, j, _, rfl⟩ | ⟨⟨x, i⟩, hx, j, _, rfl⟩) |
        ⟨⟨x, i⟩, hx, j, _, rfl⟩ <;>
      · dsimp only at *
        have hxne := X_set_ne_nil (Finset.mem_erase.mp hx).2
        have hpos := List.length_pos_iff.mpr hxne
        simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
        omega

theorem Y_pos_set_subset_B_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    Y_pos_set P assign src dst χ ⊆ B_pos_set P assign src dst χ := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  intro y hy
  simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hy
  rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    refine Finset.mem_sdiff.mpr ⟨hWord_mem_B0_set P, ?_⟩
    intro hdel
    simp only [B_del_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hdel
    rcases hdel with (⟨v, hv⟩ | ⟨i, hi⟩) | ⟨i, hi⟩
    · have hpx := congrArg (parseX (2 * P.r)) hv
      rw [parseX_of_mem (tokenPool_mem_spec hr1 (assign.hd_pool v)).1] at hpx
      have hh := parseX_hWord_append P []
      simp only [List.append_nil] at hh
      rw [hh] at hpx
      have hlen := congrArg List.length hpx
      simp at hlen
      omega
    · have hpx := congrArg (parseX (2 * P.r)) hi
      rw [parseX_append_of_mem (tokenPool_mem_spec hr1 (assign.he_pool i)).1,
        parseX_replicate_a] at hpx
      have hh := parseX_hWord_append P []
      simp only [List.append_nil] at hh
      rw [hh] at hpx
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m', hm'⟩
      rw [hm', List.replicate_succ, List.cons_append] at hpx
      exact (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2 (List.cons.inj hpx).1
    · have hpx := congrArg (parseX (2 * P.r)) hi
      rw [parseX_append_of_mem (tokenPool_mem_spec hr1 (assign.he_pool i)).1,
        parseX_replicate_a] at hpx
      have hh := parseX_hWord_append P []
      simp only [List.append_nil] at hh
      rw [hh] at hpx
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m', hm'⟩
      rw [hm', List.replicate_succ, List.cons_append] at hpx
      exact (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2 (List.cons.inj hpx).1
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

private theorem no_strict_prefix_Y_in_B_pos_set (P : BinaryParams) {n m : ℕ}
    (assign : TokenAssignment P n m) (src dst : Fin m → Fin n) (χ : Fin n → Fin 3)
    {y u : List AB} (hy : y ∈ Y_pos_set P assign src dst χ)
    (hu : u ∈ B_pos_set P assign src dst χ) :
    y ++ u ∉ B_pos_set P assign src dst χ := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hda : ∀ v, assign.d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.2
  have hdz : ∀ v, assign.d v ≠ zWord (2 * P.r) :=
    fun v => (tokenPool_mem_spec hr1 (assign.hd_pool v)).2.1
  have hea : ∀ i, assign.e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.2
  have hez : ∀ i, assign.e i ≠ zWord (2 * P.r) :=
    fun i => (tokenPool_mem_spec hr1 (assign.he_pool i)).2.1
  have hza : zWord (2 * P.r) ≠ [AB.a] := zWord_ne_a (2 * P.r)
  have hu_ne : u ≠ [] := B_pos_set_ne_nil P assign src dst χ hu
  intro hw_mem
  have hw_len_gt : y.length < (y ++ u).length := by
    simp [List.length_pos_iff.mpr hu_ne]
  have hw_parse_pref : parseX (2 * P.r) y <+: parseX (2 * P.r) (y ++ u) := by
    rw [parseX_append_of_blocks (Y_pos_set_blocks_mem P assign src dst χ hy)]
    exact List.prefix_append _ _
  have hw_parse_u_ne : parseX (2 * P.r) u ≠ [] := by
    intro hnil
    exact hu_ne ((parseX_eq_nil_iff (2 * P.r)).mp hnil)
  have hplen_lt : (parseX (2 * P.r) y).length < (parseX (2 * P.r) (y ++ u)).length := by
    rw [parseX_append_of_blocks (Y_pos_set_blocks_mem P assign src dst χ hy), List.length_append]
    have hpos := List.length_pos_iff.mpr hw_parse_u_ne
    omega
  -- Characterize `parseX (2 * P.r) w` for `w ∈ B_pos_set`
  have hw_cases :
      (parseX (2 * P.r) (y ++ u) = List.replicate P.p [AB.a]) ∨
      (parseX (2 * P.r) (y ++ u) = List.replicate P.p [AB.a] ++ [zWord (2 * P.r)]) ∨
      (∃ x ∈ (X_set (2 * P.r)).erase [AB.a], ∃ bs',
        parseX (2 * P.r) (y ++ u) = x :: bs') ∨
      (∃ v : Fin n, parseX (2 * P.r) (y ++ u) =
        List.replicate (posShift P χ v) [AB.a] ++ [assign.d v]) ∨
      (∃ i : Fin m, y ++ u = fWord P assign src χ i) ∨
      (∃ i : Fin m, y ++ u = gWord P assign dst χ i) := by
    simp only [B_pos_set, Finset.mem_union, Finset.mem_sdiff] at hw_mem
    rcases hw_mem with (⟨hw0, _⟩ | hwA) | hwX
    · rcases parseX_B0_set_mem hw0 with h0 | h0 | ⟨x, hx, j, _, h0 | h0⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (Or.inl ⟨x, hx, List.replicate j [AB.a], by simpa using h0⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨x, hx, List.replicate j [AB.a] ++ [zWord (2 * P.r)],
          by simpa [List.append_assoc] using h0⟩))
    · simp only [B_add_a_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwA
      rcases hwA with (⟨v, hv⟩ | ⟨i, hi⟩) | ⟨i, hi⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨v, ?_⟩)))
        rw [← hv, parseX_replicate_a_append,
          parseX_of_mem (tokenPool_mem_spec hr1 (assign.hd_pool v)).1]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi.symm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi.symm⟩))))
    · simp only [B_add_x_set, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_range] at hwX
      rcases hwX with (⟨⟨x, v⟩, hx, j, _, h⟩ | ⟨⟨x, i⟩, hx, j, _, h⟩) |
          ⟨⟨x, i⟩, hx, j, _, h⟩
      · refine Or.inr (Or.inr (Or.inl ⟨x, hx, List.replicate j [AB.a] ++ [assign.d v], ?_⟩))
        have hxX := (Finset.mem_erase.mp hx).2
        have hdX := (tokenPool_mem_spec hr1 (assign.hd_pool v)).1
        rw [← h, List.append_assoc, parseX_append_of_mem hxX, parseX_replicate_a_append,
          parseX_of_mem hdX]
      · refine Or.inr (Or.inr (Or.inl ⟨x, hx,
          List.replicate j [AB.a] ++ [assign.e i] ++ List.replicate (χ (src i)).val [AB.a], ?_⟩))
        have hxX := (Finset.mem_erase.mp hx).2
        have heX := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
        rw [← h, List.append_assoc, List.append_assoc, parseX_append_of_mem hxX,
          parseX_replicate_a_append, parseX_append_of_mem heX, parseX_replicate_a]
        simp [List.append_assoc]
      · refine Or.inr (Or.inr (Or.inl ⟨x, hx,
          List.replicate j [AB.a] ++ [assign.e i] ++ List.replicate (χ (dst i)).val [AB.a], ?_⟩))
        have hxX := (Finset.mem_erase.mp hx).2
        have heX := (tokenPool_mem_spec hr1 (assign.he_pool i)).1
        rw [← h, List.append_assoc, List.append_assoc, parseX_append_of_mem hxX,
          parseX_replicate_a_append, parseX_append_of_mem heX, parseX_replicate_a]
        simp [List.append_assoc]
  -- Eliminate the `x :: bs'` case immediately because every `y ∈ Y_pos_set` starts with `[AB.a]`
  have hy_head_a : ∃ py', parseX (2 * P.r) y = [AB.a] :: py' := by
    simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hh := parseX_hWord_append P []
      simp only [List.append_nil] at hh
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨p', hp'⟩
      rw [hh, hp', List.replicate_succ, List.cons_append]
      exact ⟨_, rfl⟩
    · rw [fWord_parseX]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p - 3 ≠ 0) with ⟨p', hp'⟩
      rw [hp', List.replicate_succ, List.cons_append, List.cons_append]
      exact ⟨_, rfl⟩
    · rw [gWord_parseX]
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p - 2 ≠ 0) with ⟨p', hp'⟩
      rw [hp', List.replicate_succ, List.cons_append, List.cons_append]
      exact ⟨_, rfl⟩
  rcases hw_parse_pref with ⟨suf, hsuf⟩
  rcases hw_cases with h0 | h0 | ⟨x, hx, bs', h0⟩ | ⟨v, h0⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · -- `y ++ u` parses to `replicate P.p [a]`
    simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hh := parseX_hWord_append P []
      simp only [List.append_nil] at hh
      rw [hh] at hplen_lt
      rw [h0] at hplen_lt
      simp at hplen_lt
    · rw [fWord_parseX, h0] at hsuf
      have hmem : assign.e i ∈ List.replicate P.p [AB.a] := by
        rw [← hsuf]; simp
      exact hea i (List.mem_replicate.mp hmem).2
    · rw [gWord_parseX, h0] at hsuf
      have hmem : assign.e i ∈ List.replicate P.p [AB.a] := by
        rw [← hsuf]; simp
      exact hea i (List.mem_replicate.mp hmem).2
  · -- `y ++ u` parses to `replicate P.p [a] ++ [zWord]`
    simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hh := parseX_hWord_append P []
      simp only [List.append_nil] at hh
      rw [hh, h0] at hplen_lt
      simp at hplen_lt
    · rw [fWord_parseX, h0] at hsuf
      have hget := congrArg (fun l : List (List AB) => l[P.p - 3]?) hsuf
      have hL : (List.replicate (P.p - 3) [AB.a] ++ [assign.e i] ++
          List.replicate (χ (src i)).val [AB.a] ++ suf)[P.p - 3]? = some (assign.e i) := by
        simp only [List.append_assoc, List.singleton_append]
        exact getElem?_replicate_append_cons (P.p - 3) (assign.e i) _
      have hR : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)])[P.p - 3]? = some [AB.a] :=
        getElem?_replicate_append_lt (by omega) _
      rw [hL, hR] at hget
      exact hea i (Option.some.inj hget)
    · rw [gWord_parseX, h0] at hsuf
      have hget := congrArg (fun l : List (List AB) => l[P.p - 2]?) hsuf
      have hL : (List.replicate (P.p - 2) [AB.a] ++ [assign.e i] ++
          List.replicate (χ (dst i)).val [AB.a] ++ suf)[P.p - 2]? = some (assign.e i) := by
        simp only [List.append_assoc, List.singleton_append]
        exact getElem?_replicate_append_cons (P.p - 2) (assign.e i) _
      have hR : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)])[P.p - 2]? = some [AB.a] :=
        getElem?_replicate_append_lt (by omega) _
      rw [hL, hR] at hget
      exact hea i (Option.some.inj hget)
  · -- `y ++ u` starts with `x ∈ X \ {a}`
    obtain ⟨py', hpy'⟩ := hy_head_a
    rw [hpy', h0, List.cons_append] at hsuf
    exact (Finset.mem_erase.mp hx).1 (List.cons.inj hsuf).1.symm
  · -- `y ++ u` parses to `replicate (posShift P χ v) [a] ++ [d v]`
    have hsv_le : posShift P χ v ≤ P.p := by dsimp [posShift]; omega
    have hsv_ge : P.p - 2 ≤ posShift P χ v := by
      have := (χ v).isLt; dsimp [posShift]; omega
    simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hh := parseX_hWord_append P []
      simp only [List.append_nil] at hh
      rw [hh, h0] at hplen_lt
      simp at hplen_lt
      omega
    · rw [fWord_parseX, h0] at hsuf
      have hget := congrArg (fun l : List (List AB) => l[P.p - 3]?) hsuf
      have hL : (List.replicate (P.p - 3) [AB.a] ++ [assign.e i] ++
          List.replicate (χ (src i)).val [AB.a] ++ suf)[P.p - 3]? = some (assign.e i) := by
        simp only [List.append_assoc, List.singleton_append]
        exact getElem?_replicate_append_cons (P.p - 3) (assign.e i) _
      have hR : (List.replicate (posShift P χ v) [AB.a] ++ [assign.d v])[P.p - 3]? = some [AB.a] :=
        getElem?_replicate_append_lt (by omega) _
      rw [hL, hR] at hget
      exact hea i (Option.some.inj hget)
    · rw [gWord_parseX, h0] at hsuf
      have hget := congrArg (fun l : List (List AB) => l[P.p - 2]?) hsuf
      have hL : (List.replicate (P.p - 2) [AB.a] ++ [assign.e i] ++
          List.replicate (χ (dst i)).val [AB.a] ++ suf)[P.p - 2]? = some (assign.e i) := by
        simp only [List.append_assoc, List.singleton_append]
        exact getElem?_replicate_append_cons (P.p - 2) (assign.e i) _
      by_cases hlt : P.p - 2 < posShift P χ v
      · have hR : (List.replicate (posShift P χ v) [AB.a] ++ [assign.d v])[P.p - 2]? = some [AB.a] :=
          getElem?_replicate_append_lt hlt _
        rw [hL, hR] at hget
        exact hea i (Option.some.inj hget)
      · have heq : posShift P χ v = P.p - 2 := by omega
        have hR : (List.replicate (posShift P χ v) [AB.a] ++ [assign.d v])[P.p - 2]? =
            some (assign.d v) := by
          rw [heq]
          exact getElem?_replicate_append_cons (P.p - 2) (assign.d v) []
        rw [hL, hR] at hget
        exact assign.hde_disj v i (Option.some.inj hget).symm
  · -- `y ++ u = fWord i`
    have hf_mem : fWord P assign src χ i ∈ Y_pos_set P assign src dst χ := by
      simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      right; left; exact ⟨i, rfl⟩
    have hy_eq := (Y_pos_set_isPrefixCode P assign src dst χ).2 y hy
      (fWord P assign src χ i) hf_mem ⟨u, hi⟩
    have hlen := congrArg List.length hi
    rw [hy_eq, List.length_append] at hlen
    have hpos := List.length_pos_iff.mpr hu_ne
    omega
  · -- `y ++ u = gWord i`
    have hg_mem : gWord P assign dst χ i ∈ Y_pos_set P assign src dst χ := by
      simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      right; right; exact ⟨i, rfl⟩
    have hy_eq := (Y_pos_set_isPrefixCode P assign src dst χ).2 y hy
      (gWord P assign dst χ i) hg_mem ⟨u, hi⟩
    have hlen := congrArg List.length hi
    rw [hy_eq, List.length_append] at hlen
    have hpos := List.length_pos_iff.mpr hu_ne
    omega

theorem C_pos_fps_eq (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3)
    (hχ : ∀ i : Fin m, χ (src i) ≠ χ (dst i)) :
    1 + P_pos_fps P assign src dst χ * (FPS.alpha AB - 1) * Q_pos_fps P assign src dst χ =
      FPS.char (C_pos_set P assign src dst χ : Set (List AB)) := by
  have hr1 : 1 ≤ 2 * P.r := by have := P.hr; omega
  set B : FPS AB ℤ := FPS.char (B_pos_set P assign src dst χ : Set (List AB))
  set Y : FPS AB ℤ := FPS.char (Y_pos_set P assign src dst χ : Set (List AB))
  have hP : P_pos_fps P assign src dst χ * (FPS.alpha AB - 1) =
      (1 + Y) * (FPS.char (X_set (2 * P.r) : Set (List AB)) - 1) := by
    rw [P_pos_fps_eq_mul, mul_assoc, ← X_set_fps_eq hr1]
  have hB : (FPS.char (X_set (2 * P.r) : Set (List AB)) - 1) * Q_pos_fps P assign src dst χ =
      B - 1 := by
    have h := B_pos_fps_eq P assign src dst χ hχ
    change 1 + (FPS.char (X_set (2 * P.r) : Set (List AB)) - 1) * Q_pos_fps P assign src dst χ = B at h
    rw [← h]
    abel
  have halg : (1 : FPS AB ℤ) +
      P_pos_fps P assign src dst χ * (FPS.alpha AB - 1) * Q_pos_fps P assign src dst χ =
      (B - Y) + Y * B := by
    rw [mul_assoc, ← mul_assoc (P_pos_fps P assign src dst χ) (FPS.alpha AB - 1)
      (Q_pos_fps P assign src dst χ)]
    rw [hP, mul_assoc (1 + Y), hB]
    noncomm_ring
  rw [halg]
  have hY_sub : Y_pos_set P assign src dst χ ⊆ B_pos_set P assign src dst χ :=
    Y_pos_set_subset_B_pos_set P assign src dst χ
  have hBY : B - Y = FPS.char ((B_pos_set P assign src dst χ \ Y_pos_set P assign src dst χ :
      Finset (List AB)) : Set (List AB)) :=
    (char_sdiff_of_subset _ _ hY_sub).symm
  have hYB : Y * B = FPS.char (((Y_pos_set P assign src dst χ).biUnion
      (fun y => (B_pos_set P assign src dst χ).image (y ++ ·)) : Finset (List AB)) :
      Set (List AB)) := by
    have hYsum : Y = ∑ y ∈ Y_pos_set P assign src dst χ, FPS.single y 1 :=
      char_finset_eq_sum_single _
    rw [hYsum, Finset.sum_mul]
    simp_rw [B, single_mul_char]
    symm
    apply char_biUnion_of_pairwiseDisjoint
    intro y₁ hy₁ y₂ hy₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_image] at hw₁ hw₂
    rcases hw₁ with ⟨u₁, _, rfl⟩
    rcases hw₂ with ⟨u₂, _, heq⟩
    have hy_eq : y₁ = y₂ := by
      rcases List.append_eq_append_iff.mp heq with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
      · exact ((Y_pos_set_isPrefixCode P assign src dst χ).2 y₂ hy₂ y₁ hy₁ ⟨c, hc.symm⟩).symm
      · exact (Y_pos_set_isPrefixCode P assign src dst χ).2 y₁ hy₁ y₂ hy₂ ⟨c, hc.symm⟩
    exact hne hy_eq
  have hdisj : Disjoint (B_pos_set P assign src dst χ \ Y_pos_set P assign src dst χ)
      ((Y_pos_set P assign src dst χ).biUnion
        (fun y => (B_pos_set P assign src dst χ).image (y ++ ·))) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image] at hw₁ hw₂
    rcases hw₂ with ⟨y, hy, u, hu, rfl⟩
    exact no_strict_prefix_Y_in_B_pos_set P assign src dst χ hy hu hw₁.1
  rw [hBY, hYB, ← char_union_of_disjoint _ _ hdisj, C_pos_set]

/-! ### Headline YES-Direction Theorem (`binary_yes_positive_completion`) -/

theorem C_pos_set_ne_nil (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {w : List AB}
    (hw : w ∈ C_pos_set P assign src dst χ) : w ≠ [] := by
  simp only [C_pos_set, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_image] at hw
  rcases hw with ⟨hwB, _⟩ | ⟨y, hy, u, hu, rfl⟩
  · exact B_pos_set_ne_nil P assign src dst χ hwB
  · intro hnil
    exact Y_pos_set_ne_nil P assign src dst χ hy (List.append_eq_nil_iff.mp hnil).1

theorem C_pos_set_isMaximalCode (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3)
    (hχ : ∀ i : Fin m, χ (src i) ≠ χ (dst i)) :
    IsMaximalCode (C_pos_set P assign src dst χ : Set (List AB)) := by
  have h0 : ([] : List AB) ∉ (C_pos_set P assign src dst χ : Set (List AB)) :=
    fun h => C_pos_set_ne_nil P assign src dst χ h rfl
  have hPfin : (wsSupport (P_pos_fps P assign src dst χ).coeff).Finite :=
    FPS.isPoly_char_of_finite (P_pos_set P assign src dst χ).finite_toSet
  have hQfin : (wsSupport (Q_pos_fps P assign src dst χ).coeff).Finite :=
    FPS.isPoly_char_of_finite (Q_pos_set P assign src dst χ).finite_toSet
  have heq_fps : (FPS.char (C_pos_set P assign src dst χ : Set (List AB)) : FPS AB ℤ) - 1 =
      P_pos_fps P assign src dst χ * ((FPS.alpha AB - 1) * Q_pos_fps P assign src dst χ) := by
    rw [← mul_assoc, ← C_pos_fps_eq P assign src dst χ hχ]
    abel
  have heq := congrArg FPS.coeff heq_fps
  exact (reutenauer_converse_char h0 hPfin hQfin heq).2.1

theorem D_bin_subset_C_pos_set (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) :
    (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆
      (C_pos_set P assign src dst χ : Set (List AB)) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  intro w hw
  rw [Finset.mem_coe] at hw ⊢
  have h_not_del : ∀ {u}, u ∈ B_del_set P assign src dst χ →
      u ∉ delWords P assign.d assign.e → False := by
    intro u hu hndel
    apply hndel
    simp only [B_del_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
    simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rcases hu with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · left; exact ⟨v, Or.inl rfl⟩
    · right; exact ⟨i, (χ (src i)).val, (χ (src i)).isLt, Or.inl rfl⟩
    · right; exact ⟨i, (χ (dst i)).val, (χ (dst i)).isLt, Or.inl rfl⟩
  have h_not_hdel : ∀ {u}, u ∈ B_del_set P assign src dst χ →
      hWord P ++ u ∉ delWords P assign.d assign.e → False := by
    intro u hu hndel
    apply hndel
    simp only [B_del_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
    simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rcases hu with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · left; exact ⟨v, Or.inr rfl⟩
    · right; exact ⟨i, (χ (src i)).val, (χ (src i)).isLt, Or.inr (by simp [List.append_assoc])⟩
    · right; exact ⟨i, (χ (dst i)).val, (χ (dst i)).isLt, Or.inr (by simp [List.append_assoc])⟩
  have hh_mem_Y : hWord P ∈ Y_pos_set P assign src dst χ :=
    Finset.mem_insert_self _ _
  rw [D_bin, Finset.mem_union] at hw
  rcases hw with hwG | hwA
  · obtain ⟨hwG', hw_ndel⟩ := Finset.mem_sdiff.mp hwG
    rw [G_set, Finset.mem_union] at hwG'
    rcases hwG' with hwB0 | hw_img
    · obtain ⟨hw_neh, hwB⟩ := Finset.mem_erase.mp hwB0
      have hw_ndel_B : w ∉ B_del_set P assign src dst χ :=
        fun h => h_not_del h hw_ndel
      have hw_in_B : w ∈ B_pos_set P assign src dst χ :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwB, hw_ndel_B⟩))
      have hw_not_Y : w ∉ Y_pos_set P assign src dst χ := by
        intro hwY
        simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and] at hwY
        rcases hwY with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hw_neh rfl
        · have hfA : fWord P assign src χ i ∈ B_add_a_set P assign src dst χ := by
            simp only [B_add_a_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            left; right; exact ⟨i, rfl⟩
          exact Finset.disjoint_left.mp (B_pos_sets_disjoint P assign src dst χ).1 hwB hfA
        · have hgA : gWord P assign dst χ i ∈ B_add_a_set P assign src dst χ := by
            simp only [B_add_a_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            right; exact ⟨i, rfl⟩
          exact Finset.disjoint_left.mp (B_pos_sets_disjoint P assign src dst χ).1 hwB hgA
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw_in_B, hw_not_Y⟩)
    · simp only [Finset.mem_image] at hw_img
      rcases hw_img with ⟨u, huB, rfl⟩
      have hu_ndel_B : u ∉ B_del_set P assign src dst χ :=
        fun h => h_not_hdel h hw_ndel
      have hu_in_B : u ∈ B_pos_set P assign src dst χ :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huB, hu_ndel_B⟩))
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨hWord P, hh_mem_Y,
        Finset.mem_image.mpr ⟨u, hu_in_B, rfl⟩⟩)
  · simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwA
    rcases hwA with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · -- `VWord P (d v) = hWord P ++ (zWord k ++ a^{p-3} ++ d v)`
      have hzX : zWord (2 * P.r) ∈ (X_set (2 * P.r)).erase [AB.a] :=
        Finset.mem_erase.mpr ⟨zWord_ne_a _, zWord_mem_X_set _⟩
      have hj : P.p - 3 < posShift P χ v := by
        have := (χ v).isLt; dsimp [posShift]; omega
      have hu_in_B : zWord (2 * P.r) ++ List.replicate (P.p - 3) AB.a ++ assign.d v ∈
          B_pos_set P assign src dst χ := by
        apply Finset.mem_union_right
        simp only [B_add_x_set, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
          Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_range]
        left; left
        exact ⟨(zWord (2 * P.r), v), hzX, P.p - 3, hj, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨hWord P, hh_mem_Y,
        Finset.mem_image.mpr ⟨_, hu_in_B, by simp [VWord, List.append_assoc]⟩⟩)
    · -- `UWord P (e i) (d (src i)) = fWord i ++ (a^{posShift (src i)} ++ d (src i))`
      have hfY : fWord P assign src χ i ∈ Y_pos_set P assign src dst χ := by
        simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        right; left; exact ⟨i, rfl⟩
      have hu_in_B : List.replicate (posShift P χ (src i)) AB.a ++ assign.d (src i) ∈
          B_pos_set P assign src dst χ := by
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨src i, Finset.mem_univ _, rfl⟩))
      have heq : fWord P assign src χ i ++
          (List.replicate (posShift P χ (src i)) AB.a ++ assign.d (src i)) =
          UWord P (assign.e i) (assign.d (src i)) := by
        have hp_split : (χ (src i)).val + posShift P χ (src i) = P.p := by
          have := (χ (src i)).isLt; dsimp [posShift]; omega
        simp only [fWord, UWord, List.append_assoc]
        congr 2
        rw [← List.append_assoc, ← List.replicate_add, hp_split]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨fWord P assign src χ i, hfY,
        Finset.mem_image.mpr ⟨_, hu_in_B, heq⟩⟩)
    · -- `WWord P (e i) (d (dst i)) = gWord i ++ (a^{posShift (dst i)} ++ d (dst i))`
      have hgY : gWord P assign dst χ i ∈ Y_pos_set P assign src dst χ := by
        simp only [Y_pos_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        right; right; exact ⟨i, rfl⟩
      have hu_in_B : List.replicate (posShift P χ (dst i)) AB.a ++ assign.d (dst i) ∈
          B_pos_set P assign src dst χ := by
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨dst i, Finset.mem_univ _, rfl⟩))
      have heq : gWord P assign dst χ i ++
          (List.replicate (posShift P χ (dst i)) AB.a ++ assign.d (dst i)) =
          WWord P (assign.e i) (assign.d (dst i)) := by
        have hp_split : (χ (dst i)).val + posShift P χ (dst i) = P.p := by
          have := (χ (dst i)).isLt; dsimp [posShift]; omega
        simp only [gWord, WWord, List.append_assoc]
        congr 2
        rw [← List.append_assoc, ← List.replicate_add, hp_split]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨gWord P assign dst χ i, hgY,
        Finset.mem_image.mpr ⟨_, hu_in_B, heq⟩⟩)

theorem P_pos_set_length_le (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {u : List AB}
    (hu : u ∈ P_pos_set P assign src dst χ) :
    u.length ≤ P.p + 2 * (2 * P.r) - 1 := by
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  simp only [P_pos_set, Finset.mem_image, Finset.mem_product, Finset.mem_insert] at hu
  rcases hu with ⟨⟨y, e⟩, ⟨hy, he⟩, rfl⟩
  dsimp only
  have he_len : e.length ≤ 2 * P.r - 1 := by
    rcases mem_EX_set.mp he with rfl | ⟨t, ht, rfl⟩
    · simp
    · simp; omega
  have hy_len : y.length ≤ P.p + 2 * P.r := by
    rcases hy with rfl | hyY
    · simp
    · exact Y_pos_set_length_le P assign src dst χ hyY
  rw [List.length_append]
  omega

theorem Q_pos_set_length_le (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {v : List AB}
    (hv : v ∈ Q_pos_set P assign src dst χ) :
    v.length ≤ P.p + 2 * P.r - 1 := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hz_len : (zWord (2 * P.r)).length = 2 * P.r := zWord_length (by omega)
  simp only [Q_pos_set, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_range] at hv
  rcases hv with ((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨u, j, hj, rfl⟩) | ⟨i, j, hj, rfl⟩) |
    ⟨i, j, hj, rfl⟩)
  · simp; omega
  · simp [hz_len]; omega
  · have hd := tokenPool_length_eq hr1 (assign.hd_pool u)
    have hs : posShift P χ u ≤ P.p := by dsimp [posShift]; omega
    simp [hd]; omega
  · have he := tokenPool_length_eq hr1 (assign.he_pool i)
    have hchi := (χ (src i)).isLt
    simp [he]; omega
  · have he := tokenPool_length_eq hr1 (assign.he_pool i)
    have hchi := (χ (dst i)).isLt
    simp [he]; omega

theorem B_pos_set_length_le (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {u : List AB}
    (hu : u ∈ B_pos_set P assign src dst χ) :
    u.length ≤ P.p + 2 * (2 * P.r) - 1 := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  simp only [B_pos_set, Finset.mem_union, Finset.mem_sdiff] at hu
  rcases hu with (⟨hu0, _⟩ | huA) | huX
  · exact B0_set_length_le hu0
  · simp only [B_add_a_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at huA
    rcases huA with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · have hd := tokenPool_length_eq hr1 (assign.hd_pool v)
      have hs : posShift P χ v ≤ P.p := by dsimp [posShift]; omega
      simp [hd]; omega
    · have he := tokenPool_length_eq hr1 (assign.he_pool i)
      have hchi := (χ (src i)).isLt
      simp [fWord, he]; omega
    · have he := tokenPool_length_eq hr1 (assign.he_pool i)
      have hchi := (χ (dst i)).isLt
      simp [gWord, he]; omega
  · have hx_len : ∀ x ∈ (X_set (2 * P.r)).erase [AB.a], x.length = 2 * P.r := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hxX⟩
      rcases mem_X_set.mp hxX with rfl | ⟨t, ht, rfl⟩
      · exact absurd rfl hne
      · simp [ht]; omega
    simp only [B_add_x_set, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_range] at huX
    rcases huX with (⟨⟨x, v⟩, hx, j, hj, rfl⟩ | ⟨⟨x, i⟩, hx, j, hj, rfl⟩) |
        ⟨⟨x, i⟩, hx, j, hj, rfl⟩
    · dsimp only at *
      have hx' := hx_len x hx
      have hd := tokenPool_length_eq hr1 (assign.hd_pool v)
      have hs : posShift P χ v ≤ P.p := by dsimp [posShift]; omega
      simp [hx', hd]; omega
    · dsimp only at *
      have hx' := hx_len x hx
      have he := tokenPool_length_eq hr1 (assign.he_pool i)
      have hchi := (χ (src i)).isLt
      simp [hx', he]; omega
    · dsimp only at *
      have hx' := hx_len x hx
      have he := tokenPool_length_eq hr1 (assign.he_pool i)
      have hchi := (χ (dst i)).isLt
      simp [hx', he]; omega

theorem C_pos_set_length_le (P : BinaryParams) {n m : ℕ} (assign : TokenAssignment P n m)
    (src dst : Fin m → Fin n) (χ : Fin n → Fin 3) {w : List AB}
    (hw : w ∈ C_pos_set P assign src dst χ) :
    w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1 := by
  have hk8 : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  simp only [C_pos_set, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_image] at hw
  rcases hw with ⟨hwB, _⟩ | ⟨y, hy, u, hu, rfl⟩
  · have h := B_pos_set_length_le P assign src dst χ hwB
    omega
  · have hy_len := Y_pos_set_length_le P assign src dst χ hy
    have hu_len := B_pos_set_length_le P assign src dst χ hu
    rw [List.length_append]
    omega

/-- **Headline YES-direction theorem** (Section 4.2):
Any proper 3-coloring `χ` of the graph yields a finite maximal binary code `C = C_pos_set`
admitting a positive factorization, containing `D_bin`, and having maximum word length at most
`L = 2 * P.p + 3 * (2 * P.r) - 1`. -/
theorem binary_yes_positive_completion (P : BinaryParams) {n m : ℕ}
    (assign : TokenAssignment P n m) (src dst : Fin m → Fin n)
    (χ : Fin n → Fin 3) (hχ : ∀ i : Fin m, χ (src i) ≠ χ (dst i)) :
    IsMaximalCode (C_pos_set P assign src dst χ : Set (List AB)) ∧
    (∃ P_set Q_set : Finset (List AB),
      [] ∈ P_set ∧ [] ∈ Q_set ∧
      (FPS.char (C_pos_set P assign src dst χ : Set (List AB)) : FPS AB ℤ) - 1 =
        FPS.char (P_set : Set (List AB)) * (FPS.alpha AB - 1) *
          FPS.char (Q_set : Set (List AB))) ∧
    (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆
      (C_pos_set P assign src dst χ : Set (List AB)) ∧
    (∀ w ∈ C_pos_set P assign src dst χ, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1) := by
  refine ⟨C_pos_set_isMaximalCode P assign src dst χ hχ, ?_, ?_, ?_⟩
  · refine ⟨P_pos_set P assign src dst χ, Q_pos_set P assign src dst χ,
      nil_mem_P_pos_set P assign src dst χ, nil_mem_Q_pos_set P assign src dst χ, ?_⟩
    rw [← C_pos_fps_eq P assign src dst χ hχ]
    change 1 + P_pos_fps P assign src dst χ * (FPS.alpha AB - 1) * Q_pos_fps P assign src dst χ - 1 =
      P_pos_fps P assign src dst χ * (FPS.alpha AB - 1) * Q_pos_fps P assign src dst χ
    abel
  · exact D_bin_subset_C_pos_set P assign src dst χ
  · exact fun w hw => C_pos_set_length_le P assign src dst χ hw

/-- Edge-list specialization of `binary_yes_positive_completion` for `edges : List (Fin n × Fin n)`. -/
theorem binary_yes_positive_completion_edges (P : BinaryParams) {n : ℕ}
    (edges : List (Fin n × Fin n)) (assign : TokenAssignment P n edges.length)
    (χ : Fin n → Fin 3) (hχ : ∀ e ∈ edges, χ e.1 ≠ χ e.2) :
    let src : Fin edges.length → Fin n := fun i => edges[i].1
    let dst : Fin edges.length → Fin n := fun i => edges[i].2
    IsMaximalCode (C_pos_set P assign src dst χ : Set (List AB)) ∧
    (∃ P_set Q_set : Finset (List AB),
      [] ∈ P_set ∧ [] ∈ Q_set ∧
      (FPS.char (C_pos_set P assign src dst χ : Set (List AB)) : FPS AB ℤ) - 1 =
        FPS.char (P_set : Set (List AB)) * (FPS.alpha AB - 1) *
          FPS.char (Q_set : Set (List AB))) ∧
    (D_bin P assign.d assign.e src dst : Set (List AB)) ⊆
      (C_pos_set P assign src dst χ : Set (List AB)) ∧
    (∀ w ∈ C_pos_set P assign src dst χ, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1) := by
  intro src dst
  exact binary_yes_positive_completion P assign src dst χ
    (fun i => hχ edges[i] (List.getElem_mem i.isLt))

end PositiveCompletion

end ComplexityFMCInclusion
