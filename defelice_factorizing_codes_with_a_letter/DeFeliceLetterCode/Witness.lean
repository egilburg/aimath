module

public import DeFeliceLetterCode.Defs

@[expose] public section

/-!
# The 13-Word Binary Witness (`DeFeliceLetterCode.Witness`)

This module formalizes Section 3 and Section 3.1 (`Lemma 2` / `lem:unique`) of the report:
1. The explicit binary polynomials `P₁₃`, `S₁₃` and maximal code `C₁₃` of 13 codewords over
   `BinLet = {a, b}`.
2. Pure-kernel `decide` verification of `C₁₃` via `verifyFactorization01_sound`, proving
   finiteness, cardinality `13`, maximality, positive factorization, `[a] ∈ C₁₃`, and failure of
   both the prefix and suffix properties.
3. A general shortlex singleton-product lemma (`singleton_of_mul_eq_single`) for polynomials
   over any linearly ordered alphabet, together with `isUnit_of_mul_eq_one`.
4. The `(a, t)` free-algebra isomorphism (`BinAt`, `toAtPoly`, `toABPoly`) and `t`-layer proof of
   uniqueness of the normalized integral factorization (`C₁₃_unique_factorization`).
-/

set_option autoImplicit false

namespace DeFeliceLetterCode

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section WitnessDefinitions

/-- Left factor `P₁₃ = 1 + b + b³ a` of the 13-word binary witness. -/
noncomputable def P₁₃ : FPS BinLet ℤ :=
  1 + FPS.single [BinLet.b] 1 + FPS.single [.b, .b, .b, .a] 1

/-- Right factor `S₁₃ = 1 + ba + aba + baba` of the 13-word binary witness. -/
noncomputable def S₁₃ : FPS BinLet ℤ :=
  1 + FPS.single [.b, .a] 1 + FPS.single [.a, .b, .a] 1 + FPS.single [.b, .a, .b, .a] 1

/-- The 13-word binary maximal code `C₁₃` defined by `1 + P₁₃ * (a + b - 1) * S₁₃`. -/
def C₁₃ : Set (List BinLet) :=
  {w | (1 + P₁₃ * (FPS.alpha BinLet - 1) * S₁₃).coeff w = 1}

/-- Explicit list of the 13 codewords of `C₁₃` (Section 3 table), grouped by `b`-count. -/
def C₁₃_words : List (List BinLet) :=
  [ [.a]
  , [.a, .a, .b, .a]
  , [.a, .b, .a, .b, .a]
  , [.b, .a, .a, .b, .a]
  , [.b, .b]
  , [.b, .a, .b, .a, .b, .a]
  , [.b, .b, .a, .b, .a]
  , [.b, .b, .b, .a, .a]
  , [.b, .b, .b, .a, .a, .a, .b, .a]
  , [.b, .b, .b, .a, .b]
  , [.b, .b, .b, .a, .a, .b, .a, .b, .a]
  , [.b, .b, .b, .a, .b, .b, .a]
  , [.b, .b, .b, .a, .b, .b, .a, .b, .a]
  ]

theorem C₁₃_words_nodup : C₁₃_words.Nodup := by decide

theorem C₁₃_words_length : C₁₃_words.length = 13 := by decide

private def P₁₃_sparse : SparsePoly BinLet :=
  [([], 1), ([.b], 1), ([.b, .b, .b, .a], 1)]

private def S₁₃_sparse : SparsePoly BinLet :=
  [([], 1), ([.b, .a], 1), ([.a, .b, .a], 1), ([.b, .a, .b, .a], 1)]

private theorem sparseToFPS_P₁₃ : sparseToFPS P₁₃_sparse = P₁₃ := by
  simp [P₁₃_sparse, P₁₃, sparseToFPS_cons, FPS.single_nil_one, add_assoc]

private theorem sparseToFPS_S₁₃ : sparseToFPS S₁₃_sparse = S₁₃ := by
  simp [S₁₃_sparse, S₁₃, sparseToFPS_cons, FPS.single_nil_one, add_assoc]

theorem P₁₃_isPoly : P₁₃.IsPoly := by
  rw [← sparseToFPS_P₁₃]
  exact sparseToFPS_isPoly P₁₃_sparse

theorem S₁₃_isPoly : S₁₃.IsPoly := by
  rw [← sparseToFPS_S₁₃]
  exact sparseToFPS_isPoly S₁₃_sparse

theorem P₁₃_nil : P₁₃.coeff [] = 1 := by
  rw [← sparseToFPS_P₁₃, sparseToFPS_coeff]
  decide

theorem S₁₃_nil : S₁₃.coeff [] = 1 := by
  rw [← sparseToFPS_S₁₃, sparseToFPS_coeff]
  decide

theorem P₁₃_nonneg (w : List BinLet) : 0 ≤ P₁₃.coeff w := by
  simp only [P₁₃, add_coeff, one_coeff, FPS.single_coeff]
  split_ifs <;> omega

theorem S₁₃_nonneg (w : List BinLet) : 0 ≤ S₁₃.coeff w := by
  simp only [S₁₃, add_coeff, one_coeff, FPS.single_coeff]
  split_ifs <;> omega

theorem P₁₃_supp :
    wsSupport P₁₃.coeff = (([[], [.b], [.b, .b, .b, .a]] : List (List BinLet)).toFinset : Set (List BinLet)) := by
  ext w
  simp only [mem_wsSupport, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false]
  rw [← sparseToFPS_P₁₃, sparseToFPS_coeff]
  rcases eq_or_ne w [] with rfl | h0
  · simp [evalSparse, P₁₃_sparse]
  rcases eq_or_ne w [.b] with rfl | h1
  · simp [evalSparse, P₁₃_sparse]
  rcases eq_or_ne w [.b, .b, .b, .a] with rfl | h2
  · simp [evalSparse, P₁₃_sparse]
  have hev : evalSparse P₁₃_sparse w = 0 := by
    simp [P₁₃_sparse, evalSparse, Ne.symm h0, Ne.symm h1, Ne.symm h2]
  simp [hev, h0, h1, h2]

theorem S₁₃_supp :
    wsSupport S₁₃.coeff =
      (([[], [.b, .a], [.a, .b, .a], [.b, .a, .b, .a]] : List (List BinLet)).toFinset : Set (List BinLet)) := by
  ext w
  simp only [mem_wsSupport, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false]
  rw [← sparseToFPS_S₁₃, sparseToFPS_coeff]
  rcases eq_or_ne w [] with rfl | h0
  · simp [evalSparse, S₁₃_sparse]
  rcases eq_or_ne w [.b, .a] with rfl | h1
  · simp [evalSparse, S₁₃_sparse]
  rcases eq_or_ne w [.a, .b, .a] with rfl | h2
  · simp [evalSparse, S₁₃_sparse]
  rcases eq_or_ne w [.b, .a, .b, .a] with rfl | h3
  · simp [evalSparse, S₁₃_sparse]
  have hev : evalSparse S₁₃_sparse w = 0 := by
    simp [S₁₃_sparse, evalSparse, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  simp [hev, h0, h1, h2, h3]

theorem P₁₃_supp_card : (wsSupport P₁₃.coeff).ncard = 3 := by
  rw [P₁₃_supp, Set.ncard_coe_finset]
  decide

theorem S₁₃_supp_card : (wsSupport S₁₃.coeff).ncard = 4 := by
  rw [S₁₃_supp, Set.ncard_coe_finset]
  decide

private def alphaSubOne_sp : SparsePoly BinLet :=
  [([.a], 1), ([.b], 1), ([], -1)]

private def PA₁₃_sp : SparsePoly BinLet :=
  [ ([], -1), ([.a], 1), ([.b, .a], 1), ([.b, .b], 1)
  , ([.b, .b, .b, .a], -1), ([.b, .b, .b, .a, .a], 1), ([.b, .b, .b, .a, .b], 1)
  ]

private theorem PA₁₃_verify :
    verifySparseEq cmpBinLet (sparseMul P₁₃_sparse alphaSubOne_sp) PA₁₃_sp = true := by
  decide

private theorem C₁₃_verify_eq :
    verifySparseEq cmpBinLet (([], (1 : ℤ)) :: sparseMul PA₁₃_sp S₁₃_sparse)
      (C₁₃_words.map (fun w => (w, (1 : ℤ)))) = true := by
  decide

private theorem C₁₃_verified :
    1 + P₁₃ * (FPS.alpha BinLet - 1) * S₁₃ = FPS.char {w | w ∈ C₁₃_words} ∧
    ∀ w : List BinLet, (1 + P₁₃ * (FPS.alpha BinLet - 1) * S₁₃).coeff w =
      if w ∈ C₁₃_words then 1 else 0 := by
  have hmem : ∀ c : BinLet, c ∈ ([.a, .b] : List BinLet) := fun c => by cases c <;> simp
  have hnd : ([.a, .b] : List BinLet).Nodup := by decide
  have halpha : sparseToFPS alphaSubOne_sp = FPS.alpha BinLet - 1 := by
    have h1 : alphaSubOne_sp = ([BinLet.a, .b].map (fun c => ([c], (1 : ℤ))) ++ [([], -1)]) := rfl
    rw [h1, sparseToFPS_append, sparseToFPS_alpha_eq hmem hnd,
      sparseToFPS_cons, sparseToFPS_nil, add_zero]
    ext w
    by_cases hw : w = [] <;> simp [hw]
  have hPA : sparseToFPS PA₁₃_sp = P₁₃ * (FPS.alpha BinLet - 1) := by
    have hs := verifySparseEq_sound cmpBinLet cmpBinLet_eq _ _ PA₁₃_verify
    rw [sparseToFPS_mul, sparseToFPS_P₁₃, halpha] at hs
    exact hs.symm
  have hC : 1 + P₁₃ * (FPS.alpha BinLet - 1) * S₁₃ = FPS.char {w | w ∈ C₁₃_words} := by
    have hs := verifySparseEq_sound cmpBinLet cmpBinLet_eq _ _ C₁₃_verify_eq
    rw [sparseToFPS_cons, FPS.single_nil_one, sparseToFPS_mul, hPA, sparseToFPS_S₁₃,
      sparseToFPS_listChar_eq C₁₃_words_nodup] at hs
    exact hs
  refine ⟨hC, fun w => ?_⟩
  rw [hC]
  by_cases hw : w ∈ C₁₃_words
  · simp [hw]
  · simp [hw]

theorem C₁₃_eq_words : C₁₃ = {w | w ∈ C₁₃_words} := by
  ext w
  simp only [C₁₃, Set.mem_ofPred_eq, C₁₃_verified.2 w]
  split_ifs with hw <;> simp [hw]

theorem C₁₃_finite : C₁₃.Finite := by
  rw [C₁₃_eq_words]
  exact C₁₃_words.finite_toSet

theorem C₁₃_ncard : C₁₃.ncard = 13 := by
  have hset : C₁₃ = (C₁₃_words.toFinset : Set (List BinLet)) := by
    rw [C₁₃_eq_words]
    ext w
    simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup C₁₃_words_nodup, C₁₃_words_length]

theorem C₁₃_isPosFactorization : IsPosFactorization C₁₃ P₁₃ S₁₃ := by
  refine ⟨⟨P₁₃_isPoly, S₁₃_isPoly, P₁₃_nil, S₁₃_nil, ?_⟩, P₁₃_nonneg, S₁₃_nonneg⟩
  rw [C₁₃_eq_words, ← C₁₃_verified.1, add_sub_cancel_left]

theorem C₁₃_posFactorizing : PosFactorizing C₁₃ :=
  ⟨P₁₃, S₁₃, C₁₃_isPosFactorization⟩

theorem C₁₃_isMaximalCode : IsMaximalCode C₁₃ := by
  have h0 : ([] : List BinLet) ∉ C₁₃ := by
    rw [C₁₃_eq_words]
    decide
  exact (char_maximalCode_of_posFactorization h0 C₁₃_isPosFactorization).2

theorem C₁₃_mem_a : [BinLet.a] ∈ C₁₃ := by
  rw [C₁₃_eq_words]
  decide

theorem C₁₃_not_prefix : ¬ IsPrefixCode C₁₃ := by
  intro hpref
  have ha : [BinLet.a] ∈ C₁₃ := C₁₃_mem_a
  have haaba : [.a, .a, .b, .a] ∈ C₁₃ := by rw [C₁₃_eq_words]; decide
  have heq := hpref.2 [BinLet.a] ha [.a, .a, .b, .a] haaba ⟨[.a, .b, .a], rfl⟩
  cases heq

theorem C₁₃_not_suffix : ¬ IsSuffixCode C₁₃ := by
  intro hsuf
  have ha : [BinLet.a] ∈ C₁₃ := C₁₃_mem_a
  have haaba : [.a, .a, .b, .a] ∈ C₁₃ := by rw [C₁₃_eq_words]; decide
  have heq := hsuf.2 [BinLet.a] ha [.a, .a, .b, .a] haaba ⟨[.a, .a, .b], rfl⟩
  cases heq

end WitnessDefinitions

section ShortlexOrder

/-- Strict lexicographic order on lists over an ordered alphabet. -/
def lexLt {A : Type*} [LT A] : List A → List A → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ lexLt xs ys)

/-- Strict shortlex order on lists: shorter words come first, ties broken lexicographically. -/
def shortlexLt {A : Type*} [LT A] (u v : List A) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ lexLt u v)

/-- Reflexive shortlex order on lists. -/
def shortlexLe {A : Type*} [LT A] (u v : List A) : Prop :=
  u = v ∨ shortlexLt u v

private theorem lexLt_irrefl {A : Type*} [LinearOrder A] :
    ∀ u : List A, ¬ lexLt u u
  | [] => fun h => h
  | x :: xs => by
    rintro (hlt | ⟨_, hxs⟩)
    · exact lt_irrefl x hlt
    · exact lexLt_irrefl xs hxs

private theorem lexLt_trans {A : Type*} [LinearOrder A] :
    ∀ {u v w : List A}, lexLt u v → lexLt v w → lexLt u w
  | [], [], _ => fun h => False.elim h
  | [], _ :: _, _ :: _ => fun _ _ => trivial
  | [], _ :: _, [] => fun _ h => False.elim h
  | _ :: _, [], _ => fun h => False.elim h
  | _ :: _, _ :: _, [] => fun _ h => False.elim h
  | x :: xs, y :: ys, z :: zs => by
    rintro (hxy | ⟨rfl, hxs⟩) (hyz | ⟨rfl, hys⟩)
    · exact Or.inl (lt_trans hxy hyz)
    · exact Or.inl hxy
    · exact Or.inl hyz
    · exact Or.inr ⟨rfl, lexLt_trans hxs hys⟩

private theorem lexLt_trichotomy {A : Type*} [LinearOrder A] :
    ∀ u v : List A, u = v ∨ lexLt u v ∨ lexLt v u
  | [], [] => Or.inl rfl
  | [], _ :: _ => Or.inr (Or.inl trivial)
  | _ :: _, [] => Or.inr (Or.inr trivial)
  | x :: xs, y :: ys => by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact Or.inr (Or.inl (Or.inl hxy))
    · rcases lexLt_trichotomy xs ys with rfl | hxs | hys
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, hxs⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hys⟩))
    · exact Or.inr (Or.inr (Or.inl hyx))

theorem shortlexLt_irrefl {A : Type*} [LinearOrder A] (u : List A) :
    ¬ shortlexLt u u := by
  rintro (hlt | ⟨_, hlex⟩)
  · exact lt_irrefl _ hlt
  · exact lexLt_irrefl u hlex

theorem shortlexLt_trans {A : Type*} [LinearOrder A] {u v w : List A}
    (huv : shortlexLt u v) (hvw : shortlexLt v w) : shortlexLt u w := by
  rcases huv with huv_len | ⟨huv_eq, huv_lex⟩ <;>
    rcases hvw with hvw_len | ⟨hvw_eq, hvw_lex⟩
  · exact Or.inl (lt_trans huv_len hvw_len)
  · exact Or.inl (hvw_eq ▸ huv_len)
  · exact Or.inl (huv_eq ▸ hvw_len)
  · exact Or.inr ⟨huv_eq.trans hvw_eq, lexLt_trans huv_lex hvw_lex⟩

theorem shortlex_trichotomy {A : Type*} [LinearOrder A] (u v : List A) :
    u = v ∨ shortlexLt u v ∨ shortlexLt v u := by
  rcases lt_trichotomy u.length v.length with hlt | heq | hgt
  · exact Or.inr (Or.inl (Or.inl hlt))
  · rcases lexLt_trichotomy u v with rfl | huv | hvu
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inr ⟨heq, huv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hvu⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private theorem lexLt_append_right {A : Type*} [LinearOrder A] :
    ∀ {u₁ u₂ : List A} (v : List A), u₁.length = u₂.length → lexLt u₁ u₂ →
      lexLt (u₁ ++ v) (u₂ ++ v)
  | [], [], _, _, h => False.elim h
  | _ :: xs, _ :: ys, v, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rcases h with hlt | ⟨rfl, hxs⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, lexLt_append_right v hlen hxs⟩

private theorem lexLt_append_left {A : Type*} [LinearOrder A] :
    ∀ (u : List A) {v₁ v₂ : List A}, lexLt v₁ v₂ → lexLt (u ++ v₁) (u ++ v₂)
  | [], _, _, h => h
  | _ :: xs, _, _, h => Or.inr ⟨rfl, lexLt_append_left xs h⟩

theorem shortlexLt_append_right {A : Type*} [LinearOrder A] {u₁ u₂ : List A} (v : List A)
    (h : shortlexLt u₁ u₂) : shortlexLt (u₁ ++ v) (u₂ ++ v) := by
  rcases h with hlen | ⟨hlen, hlex⟩
  · exact Or.inl (by simp [hlen])
  · exact Or.inr ⟨by simp [hlen], lexLt_append_right v hlen hlex⟩

theorem shortlexLt_append_left {A : Type*} [LinearOrder A] (u : List A) {v₁ v₂ : List A}
    (h : shortlexLt v₁ v₂) : shortlexLt (u ++ v₁) (u ++ v₂) := by
  rcases h with hlen | ⟨hlen, hlex⟩
  · exact Or.inl (by simp [hlen])
  · exact Or.inr ⟨by simp [hlen], lexLt_append_left u hlex⟩

theorem shortlexLt_append_of_le {A : Type*} [LinearOrder A]
    {u₁ u₂ v₁ v₂ : List A} (hu : shortlexLe u₁ u₂) (hv : shortlexLe v₁ v₂)
    (hne : u₁ ≠ u₂ ∨ v₁ ≠ v₂) : shortlexLt (u₁ ++ v₁) (u₂ ++ v₂) := by
  rcases hu with rfl | hu
  · rcases hv with rfl | hv
    · cases hne with
      | inl h => exact absurd rfl h
      | inr h => exact absurd rfl h
    · exact shortlexLt_append_left u₁ hv
  · rcases hv with rfl | hv
    · exact shortlexLt_append_right v₁ hu
    · exact shortlexLt_trans (shortlexLt_append_right v₁ hu) (shortlexLt_append_left u₂ hv)

private theorem exists_shortlex_min {A : Type*} [LinearOrder A]
    (s : Finset (List A)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, shortlexLe m x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs_ne : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs_ne
      rcases shortlex_trichotomy a m with heqam | ham | hma
      · subst heqam
        refine ⟨a, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact hmin x hx
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · rcases hmin x hx with rfl | hmx
          · exact Or.inr ham
          · exact Or.inr (shortlexLt_trans ham hmx)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr hma
        · exact hmin x hx
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      exact ⟨a, Finset.mem_insert_self a ∅, fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact Or.inl rfl⟩

private theorem exists_shortlex_max {A : Type*} [LinearOrder A]
    (s : Finset (List A)) (hs : s.Nonempty) :
    ∃ M ∈ s, ∀ x ∈ s, shortlexLe x M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs_ne : s.Nonempty
    · obtain ⟨M, hM, hmax⟩ := ih hs_ne
      rcases shortlex_trichotomy a M with heqaM | haM | hMa
      · subst heqaM
        refine ⟨a, Finset.mem_insert_of_mem hM, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact hmax x hx
      · refine ⟨M, Finset.mem_insert_of_mem hM, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr haM
        · exact hmax x hx
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl rfl
        · rcases hmax x hx with rfl | hxM
          · exact Or.inr hMa
          · exact Or.inr (shortlexLt_trans hxM hMa)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      exact ⟨a, Finset.mem_insert_self a ∅, fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact Or.inl rfl⟩

/-- Any nonzero polynomial product `F * G = FPS.single w c` forces both `F` and `G` to be
monomials. -/
theorem singleton_of_mul_eq_single {A : Type*} [LinearOrder A] {F G : FPS A ℤ}
    (hFp : F.IsPoly) (hGp : G.IsPoly) {w : List A} {c : ℤ} (hc : c ≠ 0)
    (hFG : F * G = FPS.single w c) :
    ∃ u v : List A, ∃ cu cv : ℤ,
      u ++ v = w ∧ cu * cv = c ∧ F = FPS.single u cu ∧ G = FPS.single v cv := by
  have hFne : (FPS.suppFinset hFp).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hF0 : F = 0 := by
      ext x
      by_contra hx
      have hmem : x ∈ FPS.suppFinset hFp := (FPS.mem_suppFinset hFp).mpr hx
      rw [hempty] at hmem
      simp at hmem
    rw [hF0, zero_mul] at hFG
    have hw := congrArg (fun H : FPS A ℤ => H.coeff w) hFG
    simp at hw
    exact hc hw.symm
  have hGne : (FPS.suppFinset hGp).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hG0 : G = 0 := by
      ext x
      by_contra hx
      have hmem : x ∈ FPS.suppFinset hGp := (FPS.mem_suppFinset hGp).mpr hx
      rw [hempty] at hmem
      simp at hmem
    rw [hG0, mul_zero] at hFG
    have hw := congrArg (fun H : FPS A ℤ => H.coeff w) hFG
    simp at hw
    exact hc hw.symm
  obtain ⟨u₀, hu₀, humin⟩ := exists_shortlex_min (FPS.suppFinset hFp) hFne
  obtain ⟨u₁, hu₁, humax⟩ := exists_shortlex_max (FPS.suppFinset hFp) hFne
  obtain ⟨v₀, hv₀, hvmin⟩ := exists_shortlex_min (FPS.suppFinset hGp) hGne
  obtain ⟨v₁, hv₁, hvmax⟩ := exists_shortlex_max (FPS.suppFinset hGp) hGne
  have hcoeff_min : (F * G).coeff (u₀ ++ v₀) = F.coeff u₀ * G.coeff v₀ := by
    rw [mul_coeff]
    let k : Fin ((u₀ ++ v₀).length + 1) := ⟨u₀.length, by simp⟩
    have hsum : (∑ i : Fin ((u₀ ++ v₀).length + 1),
        F.coeff ((u₀ ++ v₀).take i) * G.coeff ((u₀ ++ v₀).drop i)) =
        F.coeff ((u₀ ++ v₀).take k) * G.coeff ((u₀ ++ v₀).drop k) := by
      refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases hFu : F.coeff ((u₀ ++ v₀).take i) = 0
      · simp [hFu]
      · by_cases hGv : G.coeff ((u₀ ++ v₀).drop i) = 0
        · simp [hGv]
        · exfalso
          have hle_u := humin _ ((FPS.mem_suppFinset hFp).mpr hFu)
          have hle_v := hvmin _ ((FPS.mem_suppFinset hGp).mpr hGv)
          have hne_pair : u₀ ≠ (u₀ ++ v₀).take i ∨ v₀ ≠ (u₀ ++ v₀).drop i := by
            left
            intro heq
            apply hi
            ext
            have hlen := congrArg List.length heq
            have hi_le : i.val ≤ (u₀ ++ v₀).length := Nat.lt_succ_iff.mp i.isLt
            rw [List.length_take_of_le hi_le] at hlen
            exact hlen.symm
          have hlt := shortlexLt_append_of_le hle_u hle_v hne_pair
          rw [List.take_append_drop] at hlt
          exact shortlexLt_irrefl _ hlt
    rw [hsum]
    simp [k]
  have hcoeff_max : (F * G).coeff (u₁ ++ v₁) = F.coeff u₁ * G.coeff v₁ := by
    rw [mul_coeff]
    let k : Fin ((u₁ ++ v₁).length + 1) := ⟨u₁.length, by simp⟩
    have hsum : (∑ i : Fin ((u₁ ++ v₁).length + 1),
        F.coeff ((u₁ ++ v₁).take i) * G.coeff ((u₁ ++ v₁).drop i)) =
        F.coeff ((u₁ ++ v₁).take k) * G.coeff ((u₁ ++ v₁).drop k) := by
      refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases hFu : F.coeff ((u₁ ++ v₁).take i) = 0
      · simp [hFu]
      · by_cases hGv : G.coeff ((u₁ ++ v₁).drop i) = 0
        · simp [hGv]
        · exfalso
          have hle_u := humax _ ((FPS.mem_suppFinset hFp).mpr hFu)
          have hle_v := hvmax _ ((FPS.mem_suppFinset hGp).mpr hGv)
          have hne_pair : (u₁ ++ v₁).take i ≠ u₁ ∨ (u₁ ++ v₁).drop i ≠ v₁ := by
            left
            intro heq
            apply hi
            ext
            have hlen := congrArg List.length heq
            have hi_le : i.val ≤ (u₁ ++ v₁).length := Nat.lt_succ_iff.mp i.isLt
            rw [List.length_take_of_le hi_le] at hlen
            exact hlen
          have hlt := shortlexLt_append_of_le hle_u hle_v hne_pair
          rw [List.take_append_drop] at hlt
          exact shortlexLt_irrefl _ hlt
    rw [hsum]
    simp [k]
  have hw_min : u₀ ++ v₀ = w := by
    have hne : (F * G).coeff (u₀ ++ v₀) ≠ 0 := by
      rw [hcoeff_min]
      exact mul_ne_zero ((FPS.mem_suppFinset hFp).mp hu₀) ((FPS.mem_suppFinset hGp).mp hv₀)
    rw [hFG] at hne
    classical
    by_contra hne_w
    exact hne (FPS.single_coeff_of_ne hne_w c)
  have hw_max : u₁ ++ v₁ = w := by
    have hne : (F * G).coeff (u₁ ++ v₁) ≠ 0 := by
      rw [hcoeff_max]
      exact mul_ne_zero ((FPS.mem_suppFinset hFp).mp hu₁) ((FPS.mem_suppFinset hGp).mp hv₁)
    rw [hFG] at hne
    classical
    by_contra hne_w
    exact hne (FPS.single_coeff_of_ne hne_w c)
  have hu_eq : u₀ = u₁ := by
    by_contra hne
    have hlt := shortlexLt_append_of_le (humin u₁ hu₁) (hvmin v₁ hv₁) (Or.inl hne)
    rw [hw_min, hw_max] at hlt
    exact shortlexLt_irrefl w hlt
  have hv_eq : v₀ = v₁ := by
    by_contra hne
    have hlt := shortlexLt_append_of_le (humin u₁ hu₁) (hvmin v₁ hv₁) (Or.inr hne)
    rw [hw_min, hw_max] at hlt
    exact shortlexLt_irrefl w hlt
  have hF_single : F = FPS.single u₀ (F.coeff u₀) := by
    classical
    ext x
    by_cases hx : x = u₀
    · subst hx; simp
    · rw [FPS.single_coeff_of_ne hx]
      by_contra hne
      have h1 := humin x ((FPS.mem_suppFinset hFp).mpr hne)
      have h2 := humax x ((FPS.mem_suppFinset hFp).mpr hne)
      rw [← hu_eq] at h2
      rcases h1 with rfl | h1
      · exact hx rfl
      · rcases h2 with rfl | h2
        · exact hx rfl
        · exact shortlexLt_irrefl _ (shortlexLt_trans h1 h2)
  have hG_single : G = FPS.single v₀ (G.coeff v₀) := by
    classical
    ext x
    by_cases hx : x = v₀
    · subst hx; simp
    · rw [FPS.single_coeff_of_ne hx]
      by_contra hne
      have h1 := hvmin x ((FPS.mem_suppFinset hGp).mpr hne)
      have h2 := hvmax x ((FPS.mem_suppFinset hGp).mpr hne)
      rw [← hv_eq] at h2
      rcases h1 with rfl | h1
      · exact hx rfl
      · rcases h2 with rfl | h2
        · exact hx rfl
        · exact shortlexLt_irrefl _ (shortlexLt_trans h1 h2)
  have hmul_c : F.coeff u₀ * G.coeff v₀ = c := by
    have h := congrArg (fun H : FPS A ℤ => H.coeff w) hFG
    rw [← hw_min, hcoeff_min] at h
    simpa [hw_min] using h
  exact ⟨u₀, v₀, F.coeff u₀, G.coeff v₀, hw_min, hmul_c, hF_single, hG_single⟩

/-- Any polynomial unit factorization `F * G = 1` in `FPS A ℤ` forces `F = G = 1` or `F = G = -1`. -/
theorem isUnit_of_mul_eq_one {A : Type*} [LinearOrder A] {F G : FPS A ℤ}
    (hFp : F.IsPoly) (hGp : G.IsPoly) (hFG : F * G = 1) :
    (F = 1 ∧ G = 1) ∨ (F = -1 ∧ G = -1) := by
  rw [← FPS.single_nil_one] at hFG
  obtain ⟨u, v, cu, cv, huv, hmul, rfl, rfl⟩ :=
    singleton_of_mul_eq_single hFp hGp (by decide : (1 : ℤ) ≠ 0) hFG
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨FPS.single_nil_one, FPS.single_nil_one⟩
  · have hneg : (FPS.single ([] : List A) (-1 : ℤ) : FPS A ℤ) = -1 := by
      classical
      ext w
      by_cases hw : w = [] <;> simp [hw]
    exact Or.inr ⟨hneg, hneg⟩

theorem mul_ne_zero_of_isPoly {A : Type*} {F G : FPS A ℤ}
    (hFp : F.IsPoly) (hGp : G.IsPoly) (hF : F ≠ 0) (hG : G ≠ 0) : F * G ≠ 0 :=
  FPS.mul_ne_zero hFp hGp hF hG

end ShortlexOrder

section AlphabetLinearOrders

instance : LinearOrder BinLet where
  le x y := match x, y with
    | .a, _ => True
    | .b, .b => True
    | .b, .a => False
  lt x y := match x, y with
    | .a, .b => True
    | _, _ => False
  le_refl x := by cases x <;> trivial
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp
  le_antisymm x y := by cases x <;> cases y <;> simp
  le_total x y := by cases x <;> cases y <;> simp
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> simp
  toDecidableLE x y := by
    cases x <;> cases y
    · exact isTrue trivial
    · exact isTrue trivial
    · exact isFalse id
    · exact isTrue trivial
  toDecidableEq := inferInstance
  toDecidableLT x y := by
    cases x <;> cases y
    · exact isFalse id
    · exact isTrue trivial
    · exact isFalse id
    · exact isFalse id

/-- Auxiliary alphabet `{a, t}` for the change of variables `t = a + b - 1`. -/
inductive BinAt : Type
  | a
  | t
  deriving DecidableEq, Repr

instance : Fintype BinAt where
  elems := {.a, .t}
  complete c := by cases c <;> simp

instance : LinearOrder BinAt where
  le x y := match x, y with
    | .a, _ => True
    | .t, .t => True
    | .t, .a => False
  lt x y := match x, y with
    | .a, .t => True
    | _, _ => False
  le_refl x := by cases x <;> trivial
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp
  le_antisymm x y := by cases x <;> cases y <;> simp
  le_total x y := by cases x <;> cases y <;> simp
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> simp
  toDecidableLE x y := by
    cases x <;> cases y
    · exact isTrue trivial
    · exact isTrue trivial
    · exact isFalse id
    · exact isTrue trivial
  toDecidableEq := inferInstance
  toDecidableLT x y := by
    cases x <;> cases y
    · exact isFalse id
    · exact isTrue trivial
    · exact isFalse id
    · exact isFalse id

/-- Letter comparator on `BinAt`. -/
def cmpBinAt : BinAt → BinAt → Ordering
  | .a, .a => .eq
  | .t, .t => .eq
  | .a, .t => .lt
  | .t, .a => .gt

theorem cmpBinAt_eq (x y : BinAt) (h : cmpBinAt x y = .eq) : x = y := by
  cases x <;> cases y <;> simp [cmpBinAt] at h ⊢

end AlphabetLinearOrders

section AlgebraSubstitution

/-- Monomial evaluation of `w : List T` along a letter assignment `f : T → FPS B ℤ`. -/
noncomputable def evalWord {T B : Type*} (f : T → FPS B ℤ) : List T → FPS B ℤ
  | [] => 1
  | x :: xs => f x * evalWord f xs

@[simp]
theorem evalWord_nil {T B : Type*} (f : T → FPS B ℤ) : evalWord f [] = 1 := rfl

@[simp]
theorem evalWord_cons {T B : Type*} (f : T → FPS B ℤ) (x : T) (xs : List T) :
    evalWord f (x :: xs) = f x * evalWord f xs := rfl

@[simp]
theorem evalWord_singleton {T B : Type*} (f : T → FPS B ℤ) (x : T) :
    evalWord f [x] = f x := by
  simp [evalWord]

theorem evalWord_append {T B : Type*} (f : T → FPS B ℤ) (u v : List T) :
    evalWord f (u ++ v) = evalWord f u * evalWord f v := by
  induction u with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

theorem evalWord_isPoly {T B : Type*} {f : T → FPS B ℤ} (hf : ∀ x, (f x).IsPoly)
    (w : List T) : (evalWord f w).IsPoly := by
  induction w with
  | nil => exact FPS.isPoly_one
  | cons x xs ih => exact (hf x).mul ih

/-- Free-algebra substitution `FPS T ℤ → FPS B ℤ` on polynomials (`0` if not `IsPoly`). -/
noncomputable def polySubst {T B : Type*} (f : T → FPS B ℤ) (F : FPS T ℤ) : FPS B ℤ :=
  open Classical in
  if hF : F.IsPoly then ∑ w ∈ hF.toFinset, F.coeff w • evalWord f w else 0

theorem polySubst_eq_sum_of_subset {T B : Type*} (f : T → FPS B ℤ) {F : FPS T ℤ}
    (hF : F.IsPoly) {s : Finset (List T)} (hs : hF.toFinset ⊆ s) :
    polySubst f F = ∑ w ∈ s, F.coeff w • evalWord f w := by
  classical
  rw [polySubst, dite_eq_left hF]
  exact Finset.sum_subset (M := FPS B ℤ) hs fun w _ hw => by
    have h0 : F.coeff w = 0 := by
      by_contra hne
      exact hw (hF.mem_toFinset.mpr hne)
    rw [h0, zero_smul]

theorem polySubst_isPoly {T B : Type*} {f : T → FPS B ℤ} (hf : ∀ x, (f x).IsPoly)
    (F : FPS T ℤ) : (polySubst f F).IsPoly := by
  classical
  rw [polySubst]
  split_ifs with hF
  · exact FPS.isPoly_sum _ fun w _ => (evalWord_isPoly hf w).smul _
  · exact FPS.isPoly_zero

@[simp]
theorem polySubst_zero {T B : Type*} (f : T → FPS B ℤ) :
    polySubst f (0 : FPS T ℤ) = 0 := by
  classical
  rw [polySubst, dite_eq_left FPS.isPoly_zero]
  simp

@[simp]
theorem polySubst_single {T B : Type*} (f : T → FPS B ℤ) (w : List T) (c : ℤ) :
    polySubst f (FPS.single w c : FPS T ℤ) = c • evalWord f w := by
  classical
  rw [polySubst_eq_sum_of_subset f (FPS.isPoly_single w c) (s := {w}) (fun u hu => by
    rw [Finset.mem_singleton]
    by_contra hne
    exact (FPS.isPoly_single w c).mem_toFinset.mp hu (FPS.single_coeff_of_ne hne c))]
  simp

@[simp]
theorem polySubst_one {T B : Type*} (f : T → FPS B ℤ) :
    polySubst f (1 : FPS T ℤ) = 1 := by
  rw [← FPS.single_nil_one, polySubst_single, evalWord_nil, one_smul]

theorem polySubst_add {T B : Type*} (f : T → FPS B ℤ) {F G : FPS T ℤ}
    (hF : F.IsPoly) (hG : G.IsPoly) :
    polySubst f (F + G) = polySubst f F + polySubst f G := by
  classical
  let s := hF.toFinset ∪ hG.toFinset
  have hFG : (F + G).IsPoly := hF.add hG
  have hsFG : hFG.toFinset ⊆ s := fun w hw => by
    rcases wsSupport_wsAdd_subset F.coeff G.coeff (hFG.mem_toFinset.mp hw) with h | h
    · exact Finset.mem_union_left _ (hF.mem_toFinset.mpr h)
    · exact Finset.mem_union_right _ (hG.mem_toFinset.mpr h)
  rw [polySubst_eq_sum_of_subset f hFG hsFG,
    polySubst_eq_sum_of_subset f hF Finset.subset_union_left,
    polySubst_eq_sum_of_subset f hG Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [add_coeff, add_smul]

@[simp]
theorem polySubst_neg {T B : Type*} (f : T → FPS B ℤ) (F : FPS T ℤ) :
    polySubst f (-F) = -polySubst f F := by
  classical
  by_cases hF : F.IsPoly
  · have hneg : (-F).IsPoly := hF.neg
    rw [polySubst_eq_sum_of_subset f hneg (s := hF.toFinset) (fun w hw =>
      hF.mem_toFinset.mpr (by simpa using hneg.mem_toFinset.mp hw)),
      polySubst_eq_sum_of_subset f hF Finset.Subset.rfl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [neg_coeff, neg_smul]
  · have hneg : ¬ (-F).IsPoly := fun h => hF (by simpa using h.neg)
    rw [polySubst, dite_eq_right hneg, polySubst, dite_eq_right hF, neg_zero]

theorem polySubst_sub {T B : Type*} (f : T → FPS B ℤ) {F G : FPS T ℤ}
    (hF : F.IsPoly) (hG : G.IsPoly) :
    polySubst f (F - G) = polySubst f F - polySubst f G := by
  rw [sub_eq_add_neg, polySubst_add f hF hG.neg, polySubst_neg, sub_eq_add_neg]

theorem polySubst_smul {T B : Type*} (f : T → FPS B ℤ) (r : ℤ) {F : FPS T ℤ}
    (hF : F.IsPoly) : polySubst f (r • F) = r • polySubst f F := by
  classical
  have hrF : (r • F).IsPoly := hF.smul r
  have hs : hrF.toFinset ⊆ hF.toFinset := fun w hw => by
    have hne : (r • F).coeff w ≠ 0 := hrF.mem_toFinset.mp hw
    exact hF.mem_toFinset.mpr (fun h0 => by rw [smul_coeff, h0, mul_zero] at hne; exact hne rfl)
  rw [polySubst_eq_sum_of_subset f hrF hs, polySubst_eq_sum_of_subset f hF Finset.Subset.rfl,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_coeff, smul_smul]

theorem polySubst_sum {T B ι : Type*} (f : T → FPS B ℤ) (s : Finset ι) {g : ι → FPS T ℤ}
    (hg : ∀ i ∈ s, (g i).IsPoly) :
    polySubst f (∑ i ∈ s, g i) = ∑ i ∈ s, polySubst f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      polySubst_add f (hg i (Finset.mem_insert_self i s))
        (FPS.isPoly_sum s fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

theorem polySubst_mul {T B : Type*} (f : T → FPS B ℤ) {F G : FPS T ℤ}
    (hF : F.IsPoly) (hG : G.IsPoly) :
    polySubst f (F * G) = polySubst f F * polySubst f G := by
  classical
  conv_lhs => rw [eq_sum_single_of_isPoly hF, eq_sum_single_of_isPoly hG]
  rw [Finset.sum_mul, polySubst_sum f _ (fun u _ => (FPS.isPoly_single u _).mul
    (FPS.isPoly_sum _ fun v _ => FPS.isPoly_single v _))]
  have hrow : ∀ u ∈ hF.toFinset,
      polySubst f (FPS.single u (F.coeff u) * ∑ v ∈ hG.toFinset, FPS.single v (G.coeff v)) =
        (F.coeff u • evalWord f u) * polySubst f G := by
    intro u _
    rw [Finset.mul_sum, polySubst_sum f _ (fun v _ =>
      (FPS.isPoly_single u _).mul (FPS.isPoly_single v _))]
    have hterm : ∀ v ∈ hG.toFinset,
        polySubst f (FPS.single u (F.coeff u) * FPS.single v (G.coeff v)) =
          (F.coeff u • evalWord f u) * (G.coeff v • evalWord f v) := by
      intro v _
      rw [FPS.single_mul_single, polySubst_single, evalWord_append,
        smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← polySubst_eq_sum_of_subset f hG Finset.Subset.rfl]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul,
    ← polySubst_eq_sum_of_subset f hF Finset.Subset.rfl]

theorem polySubst_comp {T B C : Type*} {f : T → FPS B ℤ} (hf : ∀ x, (f x).IsPoly)
    (g : B → FPS C ℤ) {F : FPS T ℤ} (hF : F.IsPoly) :
    polySubst g (polySubst f F) = polySubst (fun x => polySubst g (f x)) F := by
  classical
  have hev : ∀ w : List T, polySubst g (evalWord f w) = evalWord (fun x => polySubst g (f x)) w := by
    intro w
    induction w with
    | nil => simp
    | cons x xs ih =>
      rw [evalWord_cons, polySubst_mul g (hf x) (evalWord_isPoly hf xs), ih, evalWord_cons]
  rw [polySubst_eq_sum_of_subset f hF Finset.Subset.rfl,
    polySubst_sum g _ (fun w _ => (evalWord_isPoly hf w).smul _)]
  rw [polySubst_eq_sum_of_subset _ hF Finset.Subset.rfl]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [polySubst_smul g _ (evalWord_isPoly hf w), hev w]

theorem polySubst_id {T : Type*} {F : FPS T ℤ} (hF : F.IsPoly) :
    polySubst (fun x : T => FPS.single [x] (1 : ℤ)) F = F := by
  classical
  have hev : ∀ w : List T, evalWord (fun x : T => FPS.single [x] (1 : ℤ)) w = FPS.single w 1 := by
    intro w
    induction w with
    | nil => simp
    | cons x xs ih =>
      rw [evalWord_cons, ih, FPS.single_mul_single, one_mul, List.singleton_append]
  rw [polySubst_eq_sum_of_subset _ hF Finset.Subset.rfl]
  conv_rhs => rw [eq_sum_single_of_isPoly hF]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hev w, FPS.smul_single, mul_one]

/-- Generator assignment `BinLet → FPS BinAt ℤ`: `a ↦ a`, `b ↦ t + 1 - a`. -/
noncomputable def toAtGen : BinLet → FPS BinAt ℤ
  | .a => FPS.single [.a] 1
  | .b => FPS.single [.t] 1 + 1 - FPS.single [.a] 1

/-- Generator assignment `BinAt → FPS BinLet ℤ`: `a ↦ a`, `t ↦ a + b - 1`. -/
noncomputable def toABGen : BinAt → FPS BinLet ℤ
  | .a => FPS.single [.a] 1
  | .t => FPS.single [.a] 1 + FPS.single [.b] 1 - 1

theorem toAtGen_isPoly (x : BinLet) : (toAtGen x).IsPoly := by
  cases x with
  | a => exact FPS.isPoly_single _ _
  | b => exact ((FPS.isPoly_single _ _).add FPS.isPoly_one).sub (FPS.isPoly_single _ _)

theorem toABGen_isPoly (x : BinAt) : (toABGen x).IsPoly := by
  cases x with
  | a => exact FPS.isPoly_single _ _
  | t => exact ((FPS.isPoly_single _ _).add (FPS.isPoly_single _ _)).sub FPS.isPoly_one

/-- Ring homomorphism (on polynomials) `ℤ⟨a, b⟩ → ℤ⟨a, t⟩` sending `a ↦ a`, `b ↦ t + 1 - a`. -/
noncomputable def toAtPoly : FPS BinLet ℤ → FPS BinAt ℤ :=
  polySubst toAtGen

/-- Inverse homomorphism (on polynomials) `ℤ⟨a, t⟩ → ℤ⟨a, b⟩` sending `a ↦ a`, `t ↦ a + b - 1`. -/
noncomputable def toABPoly : FPS BinAt ℤ → FPS BinLet ℤ :=
  polySubst toABGen

theorem toAtPoly_isPoly (F : FPS BinLet ℤ) : (toAtPoly F).IsPoly :=
  polySubst_isPoly toAtGen_isPoly F

theorem toABPoly_isPoly (F : FPS BinAt ℤ) : (toABPoly F).IsPoly :=
  polySubst_isPoly toABGen_isPoly F

theorem toAtPoly_mul {F G : FPS BinLet ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    toAtPoly (F * G) = toAtPoly F * toAtPoly G :=
  polySubst_mul toAtGen hF hG

theorem toAtPoly_add {F G : FPS BinLet ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    toAtPoly (F + G) = toAtPoly F + toAtPoly G :=
  polySubst_add toAtGen hF hG

theorem toAtPoly_sub {F G : FPS BinLet ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    toAtPoly (F - G) = toAtPoly F - toAtPoly G :=
  polySubst_sub toAtGen hF hG

theorem toAtPoly_smul (r : ℤ) {F : FPS BinLet ℤ} (hF : F.IsPoly) :
    toAtPoly (r • F) = r • toAtPoly F :=
  polySubst_smul toAtGen r hF

theorem toABPoly_smul (r : ℤ) {F : FPS BinAt ℤ} (hF : F.IsPoly) :
    toABPoly (r • F) = r • toABPoly F :=
  polySubst_smul toABGen r hF

theorem toAtPoly_alpha_sub_one :
    toAtPoly (FPS.alpha BinLet - 1) = FPS.single [.t] 1 := by
  have halpha : (FPS.alpha BinLet : FPS BinLet ℤ) =
      FPS.single [.a] 1 + FPS.single [.b] 1 := by
    ext w
    rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
    · simp
    · cases x <;> simp
    · simp
  rw [halpha, toAtPoly_sub ((FPS.isPoly_single _ _).add (FPS.isPoly_single _ _)) FPS.isPoly_one,
    toAtPoly_add (FPS.isPoly_single _ _) (FPS.isPoly_single _ _)]
  simp only [toAtPoly, polySubst_single, evalWord_singleton, one_smul, polySubst_one, toAtGen]
  abel

theorem toABPoly_toAtPoly {F : FPS BinLet ℤ} (hF : F.IsPoly) :
    toABPoly (toAtPoly F) = F := by
  rw [toABPoly, toAtPoly, polySubst_comp toAtGen_isPoly toABGen hF]
  have hid : (fun x : BinLet => polySubst toABGen (toAtGen x)) =
      fun x : BinLet => FPS.single [x] (1 : ℤ) := by
    funext x
    cases x with
    | a => simp [toAtGen, toABGen]
    | b =>
      dsimp only [toAtGen]
      rw [polySubst_sub toABGen ((FPS.isPoly_single _ _).add FPS.isPoly_one)
        (FPS.isPoly_single _ _),
        polySubst_add toABGen (FPS.isPoly_single _ _) FPS.isPoly_one]
      simp only [polySubst_single, evalWord_singleton, one_smul, polySubst_one, toABGen]
      abel
  rw [hid]
  exact polySubst_id hF

theorem toAtPoly_toABPoly {F : FPS BinAt ℤ} (hF : F.IsPoly) :
    toAtPoly (toABPoly F) = F := by
  rw [toAtPoly, toABPoly, polySubst_comp toABGen_isPoly toAtGen hF]
  have hid : (fun x : BinAt => polySubst toAtGen (toABGen x)) =
      fun x : BinAt => FPS.single [x] (1 : ℤ) := by
    funext x
    cases x with
    | a => simp [toABGen, toAtGen]
    | t =>
      dsimp only [toABGen]
      rw [polySubst_sub toAtGen ((FPS.isPoly_single _ _).add (FPS.isPoly_single _ _))
        FPS.isPoly_one,
        polySubst_add toAtGen (FPS.isPoly_single _ _) (FPS.isPoly_single _ _)]
      simp only [polySubst_single, evalWord_singleton, one_smul, polySubst_one, toAtGen]
      abel
  rw [hid]
  exact polySubst_id hF

end AlgebraSubstitution

section TLayersAndUniqueness

/-- Number of occurrences of `t` in a `BinAt`-word. -/
def tCount (w : List BinAt) : ℕ := w.count .t

@[simp] theorem tCount_nil : tCount [] = 0 := rfl
@[simp] theorem tCount_cons_a (w : List BinAt) : tCount (.a :: w) = tCount w := by
  simp [tCount]
@[simp] theorem tCount_cons_t (w : List BinAt) : tCount (.t :: w) = tCount w + 1 := by
  simp [tCount]
@[simp] theorem tCount_append (u v : List BinAt) : tCount (u ++ v) = tCount u + tCount v := by
  simp [tCount, List.count_append]
@[simp] theorem tCount_singleton_t : tCount [.t] = 1 := rfl
@[simp] theorem tCount_singleton_a : tCount [.a] = 0 := rfl

/-- Homogeneous `t`-layer `k` of `F : FPS BinAt ℤ`. -/
def tLayer (k : ℕ) (F : FPS BinAt ℤ) : FPS BinAt ℤ :=
  ⟨fun w => if tCount w = k then F.coeff w else 0⟩

@[simp]
theorem tLayer_coeff (k : ℕ) (F : FPS BinAt ℤ) (w : List BinAt) :
    (tLayer k F).coeff w = if tCount w = k then F.coeff w else 0 := rfl

theorem tLayer_isPoly (k : ℕ) {F : FPS BinAt ℤ} (hF : F.IsPoly) :
    (tLayer k F).IsPoly := by
  refine hF.subset fun w hw => ?_
  simp only [mem_wsSupport, tLayer_coeff] at hw ⊢
  split_ifs at hw <;> simp_all

@[simp]
theorem tLayer_zero (k : ℕ) : tLayer k (0 : FPS BinAt ℤ) = 0 := by
  ext w; simp

@[simp]
theorem tLayer_add (k : ℕ) (F G : FPS BinAt ℤ) :
    tLayer k (F + G) = tLayer k F + tLayer k G := by
  ext w; by_cases h : tCount w = k <;> simp [h]

@[simp]
theorem tLayer_neg (k : ℕ) (F : FPS BinAt ℤ) :
    tLayer k (-F) = -tLayer k F := by
  ext w; by_cases h : tCount w = k <;> simp [h]

@[simp]
theorem tLayer_sub (k : ℕ) (F G : FPS BinAt ℤ) :
    tLayer k (F - G) = tLayer k F - tLayer k G := by
  ext w; by_cases h : tCount w = k <;> simp [h]

@[simp]
theorem tLayer_smul (k : ℕ) (r : ℤ) (F : FPS BinAt ℤ) :
    tLayer k (r • F) = r • tLayer k F := by
  ext w
  rw [tLayer_coeff, smul_coeff, smul_coeff, tLayer_coeff]
  split_ifs <;> simp

theorem tLayer_single_eq {k : ℕ} {w : List BinAt} (hw : tCount w = k) (c : ℤ) :
    tLayer k (FPS.single w c) = FPS.single w c := by
  classical
  ext u
  by_cases hu : u = w
  · subst hu; simp [hw]
  · simp [hu]

theorem tLayer_single_ne {k : ℕ} {w : List BinAt} (hw : tCount w ≠ k) (c : ℤ) :
    tLayer k (FPS.single w c) = 0 := by
  classical
  ext u
  by_cases hu : u = w
  · subst hu; simp [hw]
  · simp [hu]

theorem tLayer_mul (F G : FPS BinAt ℤ) (k : ℕ) :
    tLayer k (F * G) = ∑ i ∈ Finset.range (k + 1), tLayer i F * tLayer (k - i) G := by
  ext w
  rw [tLayer_coeff, sum_coeff]
  by_cases hwk : tCount w = k
  · rw [ite_eq_left hwk, mul_coeff, Finset.sum_congr rfl (fun i _ => mul_coeff _ _ w), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : tCount (w.take j) + tCount (w.drop j) = k := by
      rw [← tCount_append, List.take_append_drop, hwk]
    have hmem : tCount (w.take j) ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (tCount (w.take j))]
    · have hd : tCount (w.drop j) = k - tCount (w.take j) := by omega
      simp [hd]
    · intro i hi hne
      have hi1 : tCount (w.take j) ≠ i := Ne.symm hne
      simp [hi1]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hwk]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit : tCount (w.take j) + tCount (w.drop j) = tCount w := by
      rw [← tCount_append, List.take_append_drop]
    by_cases h1 : tCount (w.take j) = i
    · have h2 : tCount (w.drop j) ≠ k - i := by omega
      simp [h1, h2]
    · simp [h1]

theorem tLayer_mul_t_mul (U V : FPS BinAt ℤ) (k : ℕ) :
    tLayer (k + 1) (U * FPS.single [.t] 1 * V) =
      ∑ i ∈ Finset.range (k + 1), tLayer i U * FPS.single [.t] 1 * tLayer (k - i) V := by
  rw [mul_assoc, tLayer_mul]
  have h1 : tLayer 0 (FPS.single [.t] (1 : ℤ) * V) = 0 := by
    rw [tLayer_mul]
    simp [tLayer_single_ne (by decide : tCount [.t] ≠ 0)]
  have hsuc : ∀ m : ℕ, tLayer (m + 1) (FPS.single [.t] (1 : ℤ) * V) =
      FPS.single [.t] 1 * tLayer m V := by
    intro m
    rw [tLayer_mul, Finset.sum_eq_single 1]
    · have ht1 : tLayer 1 (FPS.single [BinAt.t] (1 : ℤ)) = FPS.single [BinAt.t] 1 :=
        tLayer_single_eq (by decide) 1
      rw [Nat.add_sub_cancel, ht1]
    · intro i hi hne
      rw [tLayer_single_ne (by simpa using Ne.symm hne), zero_mul]
    · intro hnot
      exfalso; apply hnot; rw [Finset.mem_range]; omega
  rw [Finset.sum_range_succ, Nat.sub_self, h1, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : k + 1 - i = (k - i) + 1 := by omega
  rw [hsub, hsuc (k - i), mul_assoc]

theorem tLayer_1_mul_t_mul (U V : FPS BinAt ℤ) :
    tLayer 1 (U * FPS.single [.t] 1 * V) =
      tLayer 0 U * FPS.single [.t] 1 * tLayer 0 V := by
  simpa using tLayer_mul_t_mul U V 0

theorem tLayer_2_mul_t_mul (U V : FPS BinAt ℤ) :
    tLayer 2 (U * FPS.single [.t] 1 * V) =
      tLayer 0 U * FPS.single [.t] 1 * tLayer 1 V +
      tLayer 1 U * FPS.single [.t] 1 * tLayer 0 V := by
  rw [tLayer_mul_t_mul U V 1, Finset.sum_range_succ, Finset.sum_range_one]

theorem tLayer_3_mul_t_mul (U V : FPS BinAt ℤ) :
    tLayer 3 (U * FPS.single [.t] 1 * V) =
      tLayer 0 U * FPS.single [.t] 1 * tLayer 2 V +
      tLayer 1 U * FPS.single [.t] 1 * tLayer 1 V +
      tLayer 2 U * FPS.single [.t] 1 * tLayer 0 V := by
  rw [tLayer_mul_t_mul U V 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- Maximum `t`-degree of a polynomial `F : FPS BinAt ℤ` (`0` if not `IsPoly`). -/
noncomputable def tDeg (F : FPS BinAt ℤ) : ℕ :=
  open Classical in if hF : F.IsPoly then (FPS.suppFinset hF).sup tCount else 0

theorem tLayer_eq_zero_of_tDeg_lt {F : FPS BinAt ℤ} (hF : F.IsPoly) {k : ℕ}
    (hk : tDeg F < k) : tLayer k F = 0 := by
  ext w
  rw [tLayer_coeff, zero_coeff]
  split_ifs with hwk
  · by_contra hne
    have hmem : w ∈ FPS.suppFinset hF := (FPS.mem_suppFinset hF).mpr hne
    have hle : tCount w ≤ (FPS.suppFinset hF).sup tCount := Finset.le_sup hmem
    have hdeg : tDeg F = (FPS.suppFinset hF).sup tCount := dite_eq_left hF
    omega
  · rfl

theorem tLayer_tDeg_ne_zero {F : FPS BinAt ℤ} (hF : F.IsPoly) (hne : F ≠ 0) :
    tLayer (tDeg F) F ≠ 0 := by
  have hnonempty : (FPS.suppFinset hF).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext w
    by_contra hw
    have hmem : w ∈ FPS.suppFinset hF := (FPS.mem_suppFinset hF).mpr hw
    rw [hempty] at hmem
    simp at hmem
  obtain ⟨w, hw_mem, hw_sup⟩ := (FPS.suppFinset hF).exists_mem_eq_sup hnonempty tCount
  have hwt : tCount w = tDeg F := by rw [tDeg, dite_eq_left hF, hw_sup]
  intro h0
  have hc := congrArg (fun H : FPS BinAt ℤ => H.coeff w) h0
  simp [hwt, (FPS.mem_suppFinset hF).mp hw_mem] at hc

theorem eq_sum_tLayer {F : FPS BinAt ℤ} (hF : F.IsPoly) :
    F = ∑ k ∈ Finset.range (tDeg F + 1), tLayer k F := by
  ext w
  rw [sum_coeff]
  by_cases hw0 : F.coeff w = 0
  · rw [hw0, Finset.sum_eq_zero]
    intro k _
    rw [tLayer_coeff, hw0, ite_self]
  · have hmem_supp : w ∈ FPS.suppFinset hF := (FPS.mem_suppFinset hF).mpr hw0
    have hle : tCount w ≤ tDeg F := by
      rw [tDeg, dite_eq_left hF]
      exact Finset.le_sup hmem_supp
    have hmem : tCount w ∈ Finset.range (tDeg F + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (tCount w)]
    · simp
    · intro k _ hne
      simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot

theorem tDeg_le_of_forall_tLayer_eq_zero {F : FPS BinAt ℤ} (hF : F.IsPoly) (N : ℕ)
    (h : ∀ k, N < k → tLayer k F = 0) : tDeg F ≤ N := by
  classical
  rw [tDeg, dite_eq_left hF]
  refine Finset.sup_le fun w hw => ?_
  by_contra hlt
  have hk : N < tCount w := Nat.lt_of_not_ge hlt
  have h0 := congrArg (fun H : FPS BinAt ℤ => H.coeff w) (h (tCount w) hk)
  simp only [tLayer_coeff, ↓reduceIte, zero_coeff] at h0
  exact (FPS.mem_suppFinset hF).mp hw h0

theorem tDeg_mul_t_mul {F G : FPS BinAt ℤ} (hFp : F.IsPoly) (hGp : G.IsPoly)
    (hF : F ≠ 0) (hG : G ≠ 0) :
    tDeg (F * FPS.single [.t] 1 * G) = tDeg F + 1 + tDeg G ∧
    tLayer (tDeg F + 1 + tDeg G) (F * FPS.single [.t] 1 * G) =
      tLayer (tDeg F) F * FPS.single [.t] 1 * tLayer (tDeg G) G := by
  have htop : tLayer (tDeg F + 1 + tDeg G) (F * FPS.single [.t] 1 * G) =
      tLayer (tDeg F) F * FPS.single [.t] 1 * tLayer (tDeg G) G := by
    rw [show tDeg F + 1 + tDeg G = (tDeg F + tDeg G) + 1 by omega, tLayer_mul_t_mul]
    have hmem : tDeg F ∈ Finset.range (tDeg F + tDeg G + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (tDeg F)]
    · simp
    · intro i hi hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hGlt : tDeg G < tDeg F + tDeg G - i := by omega
        rw [tLayer_eq_zero_of_tDeg_lt hGp hGlt, mul_zero]
      · rw [tLayer_eq_zero_of_tDeg_lt hFp hgt, zero_mul, zero_mul]
    · intro hnot; exact absurd hmem hnot
  have htop_ne : tLayer (tDeg F + 1 + tDeg G) (F * FPS.single [.t] 1 * G) ≠ 0 := by
    rw [htop]
    have ht_ne : (FPS.single [.t] (1 : ℤ) : FPS BinAt ℤ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun H : FPS BinAt ℤ => H.coeff [.t]) h0
      simp at hc
    exact mul_ne_zero_of_isPoly ((tLayer_isPoly _ hFp).mul (FPS.isPoly_single _ _))
      (tLayer_isPoly _ hGp)
      (mul_ne_zero_of_isPoly (tLayer_isPoly _ hFp) (FPS.isPoly_single _ _)
        (tLayer_tDeg_ne_zero hFp hF) ht_ne)
      (tLayer_tDeg_ne_zero hGp hG)
  have hFGp : (F * FPS.single [BinAt.t] 1 * G).IsPoly :=
    (hFp.mul (FPS.isPoly_single _ _)).mul hGp
  have hle : tDeg (F * FPS.single [.t] 1 * G) ≤ tDeg F + 1 + tDeg G := by
    refine tDeg_le_of_forall_tLayer_eq_zero hFGp (tDeg F + 1 + tDeg G) fun k hk => ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [tLayer_mul_t_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hiF : tDeg F < i
    · rw [tLayer_eq_zero_of_tDeg_lt hFp hiF, zero_mul, zero_mul]
    · have hmG : tDeg G < m - i := by omega
      rw [tLayer_eq_zero_of_tDeg_lt hGp hmG, mul_zero]
  have hge : tDeg F + 1 + tDeg G ≤ tDeg (F * FPS.single [.t] 1 * G) := by
    by_contra hlt
    exact htop_ne (tLayer_eq_zero_of_tDeg_lt hFGp (Nat.lt_of_not_ge hlt))
  exact ⟨le_antisymm hle hge, htop⟩

/-! ### Disjoint Block-Variable Coefficient Extraction -/

theorem coeff_mul_t_mul_eq_left {m : ℕ} {H K : FPS BinAt ℤ}
    (hH : ∀ w, H.coeff w ≠ 0 → tCount w = m)
    (hK : ∀ w, K.coeff w ≠ 0 → tCount w = 0)
    {u v : List BinAt} (hu : tCount u = m) (hv : tCount v = 0) :
    (H * FPS.single [BinAt.t] 1 * K).coeff (u ++ [BinAt.t] ++ v) = H.coeff u * K.coeff v := by
  rw [mul_assoc, mul_coeff]
  let w := u ++ [BinAt.t] ++ v
  let k : Fin (w.length + 1) := ⟨u.length, by simp [w]⟩
  have hsum : (∑ i : Fin (w.length + 1),
      H.coeff (w.take i) * (FPS.single [BinAt.t] 1 * K).coeff (w.drop i)) =
      H.coeff (w.take k) * (FPS.single [BinAt.t] 1 * K).coeff (w.drop k) := by
    refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    by_cases hHi : H.coeff (w.take i) = 0
    · rw [hHi, zero_mul]
    · by_cases hKi : (FPS.single [BinAt.t] 1 * K).coeff (w.drop i) = 0
      · rw [hKi, mul_zero]
      · exfalso
        have ht1 : tCount (w.take i) = m := hH _ hHi
        rw [FPS.single_mul_coeff] at hKi
        split_ifs at hKi with hpre
        · have hne_len : i.val ≠ u.length := fun heq => hi (Fin.ext heq)
          have hdrop_t : tCount (w.drop i) = 1 := by
            rcases hpre with ⟨s, hs⟩
            have hKs : K.coeff s ≠ 0 := by
              intro h0
              apply hKi
              rw [← hs, List.drop_left, h0, mul_zero]
            have hts := hK s hKs
            rw [← hs, tCount_append, tCount_singleton_t, hts]
          rcases lt_or_gt_of_ne hne_len with hlt | hgt
          · have hle_take : i.val ≤ u.length := Nat.le_of_lt hlt
            have htake_eq : w.take i = u.take i := by
              simp only [w, List.append_assoc]
              rw [List.take_append_of_le_length hle_take]
            have hdrop_eq : w.drop i = u.drop i ++ [BinAt.t] ++ v := by
              simp only [w, List.append_assoc]
              rw [List.drop_append_of_le_length hle_take, ← List.append_assoc]
            have hcount_u : tCount (u.take i) + tCount (u.drop i) = m := by
              rw [← tCount_append, List.take_append_drop, hu]
            rw [htake_eq] at ht1
            rw [hdrop_eq, tCount_append, tCount_append, tCount_singleton_t, hv] at hdrop_t
            have hdrop_t0 : tCount (u.drop i) = 0 := by omega
            have hdrop_ne : u.drop i ≠ [] := by
              intro hnil
              have hlen := congrArg List.length hnil
              simp at hlen
              omega
            rcases List.ne_nil_iff_exists_cons.mp hdrop_ne with ⟨c, cs, hcs⟩
            rcases hpre with ⟨s, hs⟩
            rw [hdrop_eq, hcs, List.cons_append, List.cons_append] at hs
            have hc : c = BinAt.t := (List.cons.inj hs).1.symm
            subst hc
            rw [hcs, tCount_cons_t] at hdrop_t0
            omega
          · have hu1_le : (u ++ [BinAt.t]).length ≤ i.val := by simp; omega
            have hdrop_eq : w.drop i = v.drop (i.val - (u ++ [BinAt.t]).length) := by
              simp only [w]
              rw [List.drop_append, List.drop_eq_nil_of_le hu1_le, List.nil_append]
            rw [hdrop_eq] at hdrop_t
            have hcount_v : tCount (v.take (i.val - (u ++ [BinAt.t]).length)) +
                tCount (v.drop (i.val - (u ++ [BinAt.t]).length)) = 0 := by
              rw [← tCount_append, List.take_append_drop, hv]
            omega
        · exact hKi rfl
  rw [hsum]
  have htake : w.take k = u := by
    simp only [w, k, List.append_assoc]; simp
  have hdrop : w.drop k = [BinAt.t] ++ v := by
    simp only [w, k, List.append_assoc]; simp
  rw [htake, hdrop, FPS.single_mul_append_coeff, one_mul]

theorem coeff_mul_t_mul_eq_right {m : ℕ} {H K : FPS BinAt ℤ}
    (hH : ∀ w, H.coeff w ≠ 0 → tCount w = 0)
    (hK : ∀ w, K.coeff w ≠ 0 → tCount w = m)
    {u v : List BinAt} (hu : tCount u = 0) (hv : tCount v = m) :
    (H * FPS.single [BinAt.t] 1 * K).coeff (u ++ [BinAt.t] ++ v) = H.coeff u * K.coeff v := by
  have hrev_prod : revFPS (H * FPS.single [BinAt.t] 1 * K) =
      revFPS K * FPS.single [BinAt.t] 1 * revFPS H := by
    rw [revFPS_mul, revFPS_mul, revFPS_single, List.reverse_singleton, mul_assoc]
  have hrev_w : (v.reverse ++ [BinAt.t] ++ u.reverse).reverse = u ++ [BinAt.t] ++ v := by
    simp [List.append_assoc]
  have hK' : ∀ w, (revFPS K).coeff w ≠ 0 → tCount w = m := fun w hw => by
    have := hK w.reverse hw
    simpa [tCount, List.count_reverse] using this
  have hH' : ∀ w, (revFPS H).coeff w ≠ 0 → tCount w = 0 := fun w hw => by
    have := hH w.reverse hw
    simpa [tCount, List.count_reverse] using this
  have hv' : tCount v.reverse = m := by simpa [tCount, List.count_reverse] using hv
  have hu' : tCount u.reverse = 0 := by simpa [tCount, List.count_reverse] using hu
  have h1 := coeff_mul_t_mul_eq_left hK' hH' hv' hu'
  rw [← hrev_prod, revFPS_coeff, hrev_w] at h1
  rw [h1, revFPS_coeff, revFPS_coeff, List.reverse_reverse, List.reverse_reverse, mul_comm]

theorem tCount_succ_split {m : ℕ} (w : List BinAt) (hw : tCount w = m + 1) :
    ∃ u v : List BinAt, w = u ++ [.t] ++ v ∧ tCount u = 0 ∧ tCount v = m := by
  induction w with
  | nil => simp at hw
  | cons x xs ih =>
    cases x with
    | a =>
      simp only [tCount_cons_a] at hw
      obtain ⟨u, v, rfl, hu, hv⟩ := ih hw
      exact ⟨.a :: u, v, by simp, by simp [hu], hv⟩
    | t =>
      simp only [tCount_cons_t, Nat.succ.injEq] at hw
      exact ⟨[], xs, rfl, rfl, hw⟩

theorem tCount_succ_split_right {m : ℕ} (w : List BinAt) (hw : tCount w = m + 1) :
    ∃ u v : List BinAt, w = u ++ [.t] ++ v ∧ tCount u = m ∧ tCount v = 0 := by
  have hw_rev : tCount w.reverse = m + 1 := by
    simpa [tCount, List.count_reverse] using hw
  obtain ⟨v', u', hrev, hv', hu'⟩ := tCount_succ_split w.reverse hw_rev
  refine ⟨u'.reverse, v'.reverse, ?_, ?_, ?_⟩
  · have := congrArg List.reverse hrev
    simpa [List.append_assoc] using this
  · simpa [tCount, List.count_reverse] using hu'
  · simpa [tCount, List.count_reverse] using hv'

/-! ### Explicit Sparse Representation of `toAtPoly P₁₃` and `toAtPoly S₁₃` -/

private def atA_sp : SparsePoly BinAt := [([.a], 1)]
private def atB_sp : SparsePoly BinAt := [([.t], 1), ([], 1), ([.a], -1)]

private def tPolyP₁₃_raw : SparsePoly BinAt :=
  sparseAdd (sparseAdd sparseOne atB_sp)
    (sparseMul atB_sp (sparseMul atB_sp (sparseMul atB_sp atA_sp)))

private def tPolyS₁₃_raw : SparsePoly BinAt :=
  let ba := sparseMul atB_sp atA_sp
  let aba := sparseMul atA_sp ba
  let baba := sparseMul atB_sp aba
  sparseAdd (sparseAdd (sparseAdd sparseOne ba) aba) baba

private def tPolyP₁₃ : SparsePoly BinAt :=
  [ ([], 2)
  , ([.a, .a], -3), ([.a, .a, .a], 3), ([.a, .a, .a, .a], -1)
  , ([.t], 1), ([.t, .a], 3), ([.t, .a, .a], -3), ([.a, .t, .a], -3)
  , ([.a, .a, .t, .a], 1), ([.t, .a, .a, .a], 1), ([.a, .t, .a, .a], 1)
  , ([.t, .t, .a], 3), ([.t, .a, .t, .a], -1), ([.a, .t, .t, .a], -1), ([.t, .t, .a, .a], -1)
  , ([.t, .t, .t, .a], 1)
  ]

private def tPolyS₁₃ : SparsePoly BinAt :=
  [ ([], 1), ([.a], 1), ([.a, .a], 1), ([.a, .a, .a], -3), ([.a, .a, .a, .a], 1)
  , ([.t, .a], 1), ([.a, .t, .a], 2), ([.t, .a, .a], 1), ([.t, .a, .a, .a], -1)
  , ([.a, .a, .t, .a], -1)
  , ([.t, .a, .t, .a], 1)
  ]

private theorem tPolyP₁₃_eq : verifySparseEq cmpBinAt tPolyP₁₃_raw tPolyP₁₃ = true := by decide
private theorem tPolyS₁₃_eq : verifySparseEq cmpBinAt tPolyS₁₃_raw tPolyS₁₃ = true := by decide

private theorem toAtPoly_P₁₃_eq : toAtPoly P₁₃ = sparseToFPS tPolyP₁₃ := by
  have h1 : toAtPoly P₁₃ = sparseToFPS tPolyP₁₃_raw := by
    have hP1 : (1 + FPS.single [BinLet.b] (1 : ℤ)).IsPoly :=
      FPS.isPoly_one.add (FPS.isPoly_single _ _)
    rw [P₁₃, toAtPoly_add hP1 (FPS.isPoly_single _ _),
      toAtPoly_add FPS.isPoly_one (FPS.isPoly_single _ _)]
    simp only [toAtPoly, polySubst_one, polySubst_single, evalWord_cons, evalWord_nil,
      mul_one, one_smul, toAtGen]
    have hA : FPS.single [BinAt.a] (1 : ℤ) = sparseToFPS atA_sp := by
      simp [atA_sp, sparseToFPS_cons]
    have hB : FPS.single [BinAt.t] (1 : ℤ) + 1 - FPS.single [.a] 1 = sparseToFPS atB_sp := by
      simp only [atB_sp, sparseToFPS_cons, sparseToFPS_nil, add_zero, FPS.single_nil_one]
      ext w
      by_cases h1 : w = [.t] <;> by_cases h2 : w = [] <;> by_cases h3 : w = [.a] <;>
        simp [h1, h2, h3]
    rw [hB, hA]
    simp [tPolyP₁₃_raw, sparseToFPS_add, sparseToFPS_mul, sparseToFPS_one]
  rw [h1]
  exact verifySparseEq_sound cmpBinAt cmpBinAt_eq tPolyP₁₃_raw tPolyP₁₃ tPolyP₁₃_eq

private theorem toAtPoly_S₁₃_eq : toAtPoly S₁₃ = sparseToFPS tPolyS₁₃ := by
  have h1 : toAtPoly S₁₃ = sparseToFPS tPolyS₁₃_raw := by
    have hS1 : (1 + FPS.single [BinLet.b, .a] (1 : ℤ)).IsPoly :=
      FPS.isPoly_one.add (FPS.isPoly_single _ _)
    have hS2 : (1 + FPS.single [BinLet.b, .a] (1 : ℤ) + FPS.single [BinLet.a, .b, .a] 1).IsPoly :=
      hS1.add (FPS.isPoly_single _ _)
    rw [S₁₃, toAtPoly_add hS2 (FPS.isPoly_single _ _),
      toAtPoly_add hS1 (FPS.isPoly_single _ _),
      toAtPoly_add FPS.isPoly_one (FPS.isPoly_single _ _)]
    simp only [toAtPoly, polySubst_one, polySubst_single, evalWord_cons, evalWord_nil,
      mul_one, one_smul, toAtGen]
    have hA : FPS.single [BinAt.a] (1 : ℤ) = sparseToFPS atA_sp := by
      simp [atA_sp, sparseToFPS_cons]
    have hB : FPS.single [BinAt.t] (1 : ℤ) + 1 - FPS.single [.a] 1 = sparseToFPS atB_sp := by
      simp only [atB_sp, sparseToFPS_cons, sparseToFPS_nil, add_zero, FPS.single_nil_one]
      ext w
      by_cases h1 : w = [.t] <;> by_cases h2 : w = [] <;> by_cases h3 : w = [.a] <;>
        simp [h1, h2, h3]
    rw [hB, hA]
    simp [tPolyS₁₃_raw, sparseToFPS_add, sparseToFPS_mul, sparseToFPS_one]
  rw [h1]
  exact verifySparseEq_sound cmpBinAt cmpBinAt_eq tPolyS₁₃_raw tPolyS₁₃ tPolyS₁₃_eq

private theorem tLayer_sparseToFPS (k : ℕ) (sp : SparsePoly BinAt) :
    tLayer k (sparseToFPS sp) = sparseToFPS (sp.filter (fun p => tCount p.1 == k)) := by
  ext w
  rw [tLayer_coeff, sparseToFPS_coeff, sparseToFPS_coeff]
  induction sp with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨u, c⟩
    by_cases huk : tCount u = k
    · have hbeq : (tCount u == k) = true := beq_iff_eq.mpr huk
      rw [List.filter_cons, ite_eq_left hbeq, evalSparse_cons, evalSparse_cons]
      by_cases hwk : tCount w = k
      · rw [ite_eq_left hwk] at ih ⊢
        rw [ih]
      · have huw : u ≠ w := fun h => hwk (h ▸ huk)
        rw [ite_eq_right hwk] at ih ⊢
        rw [ite_eq_right huw, zero_add, ih]
    · have hbeq : (tCount u == k) = false := beq_false_of_ne huk
      simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte, evalSparse_cons]
      by_cases hwk : tCount w = k
      · have huw : u ≠ w := fun h => huk (h ▸ hwk)
        rw [ite_eq_left hwk] at ih ⊢
        rw [ite_eq_right huw, zero_add, ih]
      · rw [ite_eq_right hwk] at ih ⊢
        exact ih

private theorem forall_coeff_ne_zero_of_all (sp : SparsePoly BinAt)
    (pred : List BinAt → Bool)
    (hall : sp.all (fun p => p.2 == 0 || pred p.1) = true) :
    ∀ w : List BinAt, (sparseToFPS sp).coeff w ≠ 0 → pred w = true := by
  intro w hw
  rw [sparseToFPS_coeff] at hw
  revert w hw
  induction sp with
  | nil =>
    intro w hw
    simp at hw
  | cons p ps ih =>
    rcases p with ⟨u, c⟩
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨hhead, htail⟩
    intro w hw
    simp only [evalSparse_cons] at hw
    by_cases huw : u = w
    · subst huw
      rcases hhead with rfl | hpred
      · simp only [↓reduceIte, zero_add] at hw
        exact ih htail u hw
      · exact hpred
    · simp only [ite_eq_right huw, zero_add] at hw
      exact ih htail w hw

private theorem hasPrefix4A_check :
    ∀ w : List BinAt, ([.a, .a, .a, .a] <+: w) ↔
      (w.take 4 == [.a, .a, .a, .a]) = true := by
  intro w
  constructor
  · rintro ⟨s, rfl⟩
    simp
  · intro h
    rw [beq_iff_eq] at h
    exact ⟨w.drop 4, by rw [← h, List.take_append_drop]⟩

private theorem hasPrefix2A_check :
    ∀ w : List BinAt, ([.a, .a] <+: w) ↔
      (w.take 2 == [.a, .a]) = true := by
  intro w
  constructor
  · rintro ⟨s, rfl⟩
    simp
  · intro h
    rw [beq_iff_eq] at h
    exact ⟨w.drop 2, by rw [← h, List.take_append_drop]⟩

private theorem hasSuffix4A_check :
    ∀ w : List BinAt, ([.a, .a, .a, .a] <:+ w) ↔
      (w.reverse.take 4 == [.a, .a, .a, .a]) = true := by
  intro w
  constructor
  · rintro ⟨p, rfl⟩
    simp
  · intro h
    rw [beq_iff_eq] at h
    refine ⟨(w.reverse.drop 4).reverse, ?_⟩
    have h1 := congrArg List.reverse (by rw [← h, List.take_append_drop] :
      [.a, .a, .a, .a] ++ w.reverse.drop 4 = w.reverse)
    simpa using h1

private theorem P₀_coeff_nil : (tLayer 0 (toAtPoly P₁₃)).coeff [] = 2 := by
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS, sparseToFPS_coeff]; decide
private theorem P₀_coeff_aa : (tLayer 0 (toAtPoly P₁₃)).coeff [.a, .a] = -3 := by
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS, sparseToFPS_coeff]; decide
private theorem P₀_coeff_4a : (tLayer 0 (toAtPoly P₁₃)).coeff [.a, .a, .a, .a] = -1 := by
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS, sparseToFPS_coeff]; decide
private theorem P₁_coeff_aata : (tLayer 1 (toAtPoly P₁₃)).coeff [.a, .a, .t, .a] = 1 := by
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS, sparseToFPS_coeff]; decide
private theorem P₂_coeff_ttaa : (tLayer 2 (toAtPoly P₁₃)).coeff [.t, .t, .a, .a] = -1 := by
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS, sparseToFPS_coeff]; decide
private theorem P₃_eq : tLayer 3 (toAtPoly P₁₃) = FPS.single [.t, .t, .t, .a] 1 := by
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS]
  ext w
  rw [sparseToFPS_coeff]
  classical
  have heq : verifySparseEq cmpBinAt (tPolyP₁₃.filter (fun p => tCount p.1 == 3))
      [([.t, .t, .t, .a], 1)] = true := by decide
  have hs := verifySparseEq_sound cmpBinAt cmpBinAt_eq _ _ heq
  rw [sparseToFPS_cons, sparseToFPS_nil, add_zero] at hs
  exact congrArg (fun F : FPS BinAt ℤ => F.coeff w) hs

private theorem S₀_coeff_nil : (tLayer 0 (toAtPoly S₁₃)).coeff [] = 1 := by
  rw [toAtPoly_S₁₃_eq, tLayer_sparseToFPS, sparseToFPS_coeff]; decide
private theorem S₀_coeff_4a : (tLayer 0 (toAtPoly S₁₃)).coeff [.a, .a, .a, .a] = 1 := by
  rw [toAtPoly_S₁₃_eq, tLayer_sparseToFPS, sparseToFPS_coeff]; decide
private theorem S₁_coeff_taaa : (tLayer 1 (toAtPoly S₁₃)).coeff [.t, .a, .a, .a] = -1 := by
  rw [toAtPoly_S₁₃_eq, tLayer_sparseToFPS, sparseToFPS_coeff]; decide
private theorem S₂_eq : tLayer 2 (toAtPoly S₁₃) = FPS.single [.t, .a, .t, .a] 1 := by
  rw [toAtPoly_S₁₃_eq, tLayer_sparseToFPS]
  ext w
  rw [sparseToFPS_coeff]
  classical
  have heq : verifySparseEq cmpBinAt (tPolyS₁₃.filter (fun p => tCount p.1 == 2))
      [([.t, .a, .t, .a], 1)] = true := by decide
  have hs := verifySparseEq_sound cmpBinAt cmpBinAt_eq _ _ heq
  rw [sparseToFPS_cons, sparseToFPS_nil, add_zero] at hs
  exact congrArg (fun F : FPS BinAt ℤ => F.coeff w) hs

private theorem P₁₃_tDeg_le : ∀ k, 3 < k → tLayer k (toAtPoly P₁₃) = 0 := by
  intro k hk
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS]
  have hall : (tPolyP₁₃.filter (fun p => tCount p.1 == k)) = [] := by
    have hbd : tPolyP₁₃.all (fun p => tCount p.1 <= 3) = true := by decide
    revert hbd
    generalize tPolyP₁₃ = sp
    intro hbd
    induction sp with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨u, c⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbd
      have hne : (tCount u == k) = false := beq_false_of_ne (by omega)
      simp [hne, ih hbd.2]
  rw [hall, sparseToFPS_nil]

private theorem S₁₃_tDeg_le : ∀ k, 2 < k → tLayer k (toAtPoly S₁₃) = 0 := by
  intro k hk
  rw [toAtPoly_S₁₃_eq, tLayer_sparseToFPS]
  have hall : (tPolyS₁₃.filter (fun p => tCount p.1 == k)) = [] := by
    have hbd : tPolyS₁₃.all (fun p => tCount p.1 <= 2) = true := by decide
    revert hbd
    generalize tPolyS₁₃ = sp
    intro hbd
    induction sp with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨u, c⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbd
      have hne : (tCount u == k) = false := beq_false_of_ne (by omega)
      simp [hne, ih hbd.2]
  rw [hall, sparseToFPS_nil]

private theorem P₁₃_tDeg_eq : tDeg (toAtPoly P₁₃) = 3 := by
  apply le_antisymm
  · exact tDeg_le_of_forall_tLayer_eq_zero (toAtPoly_isPoly P₁₃) 3 P₁₃_tDeg_le
  · by_contra hlt
    have h0 := P₃_eq
    rw [tLayer_eq_zero_of_tDeg_lt (toAtPoly_isPoly P₁₃) (by omega)] at h0
    have hc := congrArg (fun F : FPS BinAt ℤ => F.coeff [.t, .t, .t, .a]) h0
    simp at hc

private theorem S₁₃_tDeg_eq : tDeg (toAtPoly S₁₃) = 2 := by
  apply le_antisymm
  · exact tDeg_le_of_forall_tLayer_eq_zero (toAtPoly_isPoly S₁₃) 2 S₁₃_tDeg_le
  · by_contra hlt
    have h0 := S₂_eq
    rw [tLayer_eq_zero_of_tDeg_lt (toAtPoly_isPoly S₁₃) (by omega)] at h0
    have hc := congrArg (fun F : FPS BinAt ℤ => F.coeff [.t, .a, .t, .a]) h0
    simp at hc

private theorem P₁_no_4a_prefix :
    ∀ w : List BinAt, (tLayer 1 (toAtPoly P₁₃)).coeff w ≠ 0 → ¬ ([.a, .a, .a, .a] <+: w) := by
  intro w hw hpre
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS] at hw
  have hall : (tPolyP₁₃.filter (fun p => tCount p.1 == 1)).all
      (fun p => p.2 == 0 || !(p.1.take 4 == [.a, .a, .a, .a])) = true := by decide
  have hcheck := forall_coeff_ne_zero_of_all _
    (fun w => !(w.take 4 == [BinAt.a, .a, .a, .a])) hall w hw
  simp only [Bool.not_eq_true'] at hcheck
  have htrue := (hasPrefix4A_check w).mp hpre
  rw [htrue] at hcheck
  cases hcheck

private theorem P₂_no_2a_prefix :
    ∀ w : List BinAt, (tLayer 2 (toAtPoly P₁₃)).coeff w ≠ 0 → ¬ ([.a, .a] <+: w) := by
  intro w hw hpre
  rw [toAtPoly_P₁₃_eq, tLayer_sparseToFPS] at hw
  have hall : (tPolyP₁₃.filter (fun p => tCount p.1 == 2)).all
      (fun p => p.2 == 0 || !(p.1.take 2 == [.a, .a])) = true := by decide
  have hcheck := forall_coeff_ne_zero_of_all _
    (fun w => !(w.take 2 == [BinAt.a, .a])) hall w hw
  simp only [Bool.not_eq_true'] at hcheck
  have htrue := (hasPrefix2A_check w).mp hpre
  rw [htrue] at hcheck
  cases hcheck

private theorem S₁_no_4a_suffix :
    ∀ w : List BinAt, (tLayer 1 (toAtPoly S₁₃)).coeff w ≠ 0 → ¬ ([.a, .a, .a, .a] <:+ w) := by
  intro w hw hsuf
  rw [toAtPoly_S₁₃_eq, tLayer_sparseToFPS] at hw
  have hall : (tPolyS₁₃.filter (fun p => tCount p.1 == 1)).all
      (fun p => p.2 == 0 || !(p.1.reverse.take 4 == [.a, .a, .a, .a])) = true := by decide
  have hcheck := forall_coeff_ne_zero_of_all _
    (fun w => !(w.reverse.take 4 == [BinAt.a, .a, .a, .a])) hall w hw
  simp only [Bool.not_eq_true'] at hcheck
  have htrue := (hasSuffix4A_check w).mp hsuf
  rw [htrue] at hcheck
  cases hcheck

private theorem tLayer_eq_self_coeff {k : ℕ} {F : FPS BinAt ℤ} (hF : tLayer k F = F)
    {w : List BinAt} (hw : F.coeff w ≠ 0) : tCount w = k := by
  by_contra hne
  have h0 := congrArg (fun H : FPS BinAt ℤ => H.coeff w) hF
  simp [tLayer_coeff, hne] at h0
  exact hw h0.symm

private theorem tLayer_idem (k : ℕ) (F : FPS BinAt ℤ) : tLayer k (tLayer k F) = tLayer k F := by
  ext w; by_cases h : tCount w = k <;> simp [h]

private theorem tCount_single_t_mul (F : FPS BinAt ℤ) {k : ℕ}
    (hF : ∀ w, F.coeff w ≠ 0 → tCount w = k) :
    ∀ w, (FPS.single [BinAt.t] 1 * F).coeff w ≠ 0 → tCount w = k + 1 := by
  intro w hw
  rw [FPS.single_mul_coeff] at hw
  split_ifs at hw with hpre
  · rcases hpre with ⟨s, rfl⟩
    rw [List.drop_left, one_mul] at hw
    simp [hF s hw]
  · exact absurd rfl hw

private theorem tCount_mul_t_mul {m n : ℕ} {F G : FPS BinAt ℤ}
    (hF : ∀ w, F.coeff w ≠ 0 → tCount w = m)
    (hG : ∀ w, G.coeff w ≠ 0 → tCount w = n) :
    ∀ w, (F * FPS.single [BinAt.t] 1 * G).coeff w ≠ 0 → tCount w = m + 1 + n := by
  intro w hw
  rw [mul_assoc, mul_coeff] at hw
  have hex : ∃ i : Fin (w.length + 1),
      F.coeff (w.take i) ≠ 0 ∧ (FPS.single [BinAt.t] 1 * G).coeff (w.drop i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : F.coeff (w.take i) = 0
    · simp [h1]
    · simp [hall i h1]
  rcases hex with ⟨i, h1, h2⟩
  have ht1 := hF _ h1
  have ht2 := tCount_single_t_mul G hG _ h2
  have htot : tCount w = tCount (w.take i) + tCount (w.drop i) := by
    rw [← tCount_append, List.take_append_drop]
  omega

private theorem split_top_word (utop vtop : List BinAt)
    (hutv : utop ++ [BinAt.t] ++ vtop = [.t, .t, .t, .a, .t, .t, .a, .t, .a]) :
    (tCount utop = 0 ∧ utop = [] ∧ vtop = [.t, .t, .a, .t, .t, .a, .t, .a]) ∨
    (tCount utop = 1 ∧ utop = [.t] ∧ vtop = [.t, .a, .t, .t, .a, .t, .a]) ∨
    (tCount utop = 2 ∧ utop = [.t, .t] ∧ vtop = [.a, .t, .t, .a, .t, .a]) ∨
    (tCount utop = 3 ∧ utop = [.t, .t, .t, .a] ∧ vtop = [.t, .a, .t, .a]) ∨
    (tCount utop = 4 ∧ utop = [.t, .t, .t, .a, .t] ∧ vtop = [.a, .t, .a]) ∨
    (tCount utop = 5 ∧ utop = [.t, .t, .t, .a, .t, .t, .a] ∧ vtop = [.a]) := by
  have hu : utop = ([.t, .t, .t, .a, .t, .t, .a, .t, .a] : List BinAt).take utop.length := by
    have h := congrArg (List.take utop.length) hutv
    simpa [List.append_assoc] using h
  have hv : vtop = ([.t, .t, .t, .a, .t, .t, .a, .t, .a] : List BinAt).drop (utop.length + 1) := by
    have h := congrArg (List.drop (utop.length + 1)) hutv
    have hlen : (utop ++ [BinAt.t]).length = utop.length + 1 := by simp
    simpa [hlen] using h
  have hlen : utop.length < 9 := by
    have h := congrArg List.length hutv
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega
  rcases h : utop.length with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · rw [h] at hu hv; simp [hu, hv]
  · rw [h] at hu hv; simp [hu, hv]
  · rw [h] at hu hv; simp [hu, hv]
  · rw [h] at hu hv; simp [hu, hv] at hutv
  · rw [h] at hu hv; simp [hu, hv]
  · rw [h] at hu hv; simp [hu, hv]
  · rw [h] at hu hv; simp [hu, hv] at hutv
  · rw [h] at hu hv; simp [hu, hv]
  · rw [h] at hu hv; simp [hu, hv] at hutv
  · omega

/-- Uniqueness of the normalized integral factorization of `C₁₃` (Section 3.1, Lemma 2 /
`lem:unique`). -/
theorem C₁₃_unique_factorization {U V : FPS BinLet ℤ}
    (hUV : IsFactorization C₁₃ U V) : U = P₁₃ ∧ V = S₁₃ := by
  have heq_ab : U * (FPS.alpha BinLet - 1) * V = P₁₃ * (FPS.alpha BinLet - 1) * S₁₃ := by
    rw [← hUV.eq, ← C₁₃_isPosFactorization.eq]
  have heq_at : toAtPoly U * FPS.single [.t] 1 * toAtPoly V =
      toAtPoly P₁₃ * FPS.single [.t] 1 * toAtPoly S₁₃ := by
    have h1 := congrArg toAtPoly heq_ab
    rw [toAtPoly_mul (hUV.polyP.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) hUV.polyQ,
      toAtPoly_mul hUV.polyP (FPS.isPoly_alpha.sub FPS.isPoly_one),
      toAtPoly_mul (P₁₃_isPoly.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) S₁₃_isPoly,
      toAtPoly_mul P₁₃_isPoly (FPS.isPoly_alpha.sub FPS.isPoly_one),
      toAtPoly_alpha_sub_one] at h1
    exact h1
  set U' := toAtPoly U
  set V' := toAtPoly V
  set P' := toAtPoly P₁₃
  set S' := toAtPoly S₁₃
  have hU'p : U'.IsPoly := toAtPoly_isPoly U
  have hV'p : V'.IsPoly := toAtPoly_isPoly V
  have hP'p : P'.IsPoly := toAtPoly_isPoly P₁₃
  have hS'p : S'.IsPoly := toAtPoly_isPoly S₁₃
  set P₀ := tLayer 0 P'
  set P₁ := tLayer 1 P'
  set P₂ := tLayer 2 P'
  set S₀ := tLayer 0 S'
  set S₁ := tLayer 1 S'
  set S₂ := tLayer 2 S'
  -- Layer 1: fix reciprocal sign ε = ±1 over ℤ
  have hlayer1_raw : tLayer 0 U' * FPS.single [.t] 1 * tLayer 0 V' =
      P₀ * FPS.single [.t] 1 * S₀ := by
    have h := congrArg (tLayer 1) heq_at
    rwa [tLayer_1_mul_t_mul, tLayer_1_mul_t_mul] at h
  have hU0_t : ∀ w, (tLayer 0 U').coeff w ≠ 0 → tCount w = 0 :=
    fun w hw => tLayer_eq_self_coeff (tLayer_idem 0 U') hw
  have hV0_t : ∀ w, (tLayer 0 V').coeff w ≠ 0 → tCount w = 0 :=
    fun w hw => tLayer_eq_self_coeff (tLayer_idem 0 V') hw
  have hP0_t : ∀ w, P₀.coeff w ≠ 0 → tCount w = 0 :=
    fun w hw => tLayer_eq_self_coeff (tLayer_idem 0 P') hw
  have hS0_t : ∀ w, S₀.coeff w ≠ 0 → tCount w = 0 :=
    fun w hw => tLayer_eq_self_coeff (tLayer_idem 0 S') hw
  have hUV0_eval : ∀ u v : List BinAt, tCount u = 0 → tCount v = 0 →
      (tLayer 0 U').coeff u * (tLayer 0 V').coeff v = P₀.coeff u * S₀.coeff v := by
    intro u v hu hv
    have h := congrArg (fun F : FPS BinAt ℤ => F.coeff (u ++ [BinAt.t] ++ v)) hlayer1_raw
    rwa [coeff_mul_t_mul_eq_left hU0_t hV0_t hu hv,
      coeff_mul_t_mul_eq_left hP0_t hS0_t hu hv] at h
  set ε : ℤ := (tLayer 0 V').coeff []
  have hε_sq : ε * ε = 1 := by
    have h := hUV0_eval [.a, .a, .a, .a] [] rfl rfl
    rw [P₀_coeff_4a, S₀_coeff_nil] at h
    have hmul : (tLayer 0 U').coeff [.a, .a, .a, .a] * ε = -1 := by simpa [ε] using h
    rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp hmul with ⟨_, hε⟩ | ⟨_, hε⟩ <;>
      simp [hε]
  -- Rescale (Uhat, Vhat) := (ε • U', ε • V') so Uhat₀ = P₀ and Vhat₀ = S₀
  set Uhat := ε • U'
  set Vhat := ε • V'
  have hUhat_p : Uhat.IsPoly := hU'p.smul ε
  have hVhat_p : Vhat.IsPoly := hV'p.smul ε
  have heq_hat : Uhat * FPS.single [.t] 1 * Vhat = P' * FPS.single [.t] 1 * S' := by
    calc Uhat * FPS.single [.t] 1 * Vhat
        = (ε * ε) • (U' * FPS.single [.t] 1 * V') := by
          simp only [Uhat, Vhat, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = P' * FPS.single [.t] 1 * S' := by rw [hε_sq, one_smul, heq_at]
  have hUhat0 : tLayer 0 Uhat = P₀ := by
    ext w
    by_cases hw : tCount w = 0
    · have h := hUV0_eval w [] hw rfl
      rw [S₀_coeff_nil, mul_one] at h
      have h1 : ε * ((tLayer 0 U').coeff w * ε) = ε * P₀.coeff w := congrArg (ε * ·) h
      have h2 : (ε * ε) * (tLayer 0 U').coeff w = ε * P₀.coeff w := by linarith
      rw [hε_sq, one_mul] at h2
      have h3 : ε * (tLayer 0 U').coeff w = P₀.coeff w := by
        calc ε * (tLayer 0 U').coeff w = ε * (ε * P₀.coeff w) := congrArg (ε * ·) h2
          _ = (ε * ε) * P₀.coeff w := by ring
          _ = P₀.coeff w := by rw [hε_sq, one_mul]
      dsimp only [Uhat]
      rw [tLayer_smul, smul_coeff, tLayer_coeff, ite_eq_left hw]
      simpa [tLayer_coeff, hw] using h3
    · simp [tLayer_coeff, hw, P₀]
  have hVhat0 : tLayer 0 Vhat = S₀ := by
    have hUhat0_4a : (tLayer 0 Uhat).coeff [.a, .a, .a, .a] = -1 := by
      rw [hUhat0, P₀_coeff_4a]
    ext w
    by_cases hw : tCount w = 0
    · have h := hUV0_eval [.a, .a, .a, .a] w rfl hw
      rw [P₀_coeff_4a, neg_one_mul] at h
      have h1 : ε * ((tLayer 0 U').coeff [.a, .a, .a, .a] * (tLayer 0 V').coeff w) =
          ε * -S₀.coeff w := congrArg (ε * ·) h
      have hU_eq : ε * (tLayer 0 U').coeff [.a, .a, .a, .a] = -1 := by
        dsimp only [Uhat] at hUhat0_4a
        rw [tLayer_smul, smul_coeff] at hUhat0_4a
        exact hUhat0_4a
      have h2 : -1 * (tLayer 0 V').coeff w = ε * -S₀.coeff w := by
        calc -1 * (tLayer 0 V').coeff w
            = (ε * (tLayer 0 U').coeff [.a, .a, .a, .a]) * (tLayer 0 V').coeff w := by
              rw [hU_eq]
          _ = ε * ((tLayer 0 U').coeff [.a, .a, .a, .a] * (tLayer 0 V').coeff w) := by ring
          _ = ε * -S₀.coeff w := h1
      have h3 : ε * (tLayer 0 V').coeff w = S₀.coeff w := by
        calc ε * (tLayer 0 V').coeff w
            = -(ε * (-1 * (tLayer 0 V').coeff w)) := by ring
          _ = -(ε * (ε * -S₀.coeff w)) := by rw [h2]
          _ = (ε * ε) * S₀.coeff w := by ring
          _ = S₀.coeff w := by rw [hε_sq, one_mul]
      dsimp only [Vhat]
      rw [tLayer_smul, smul_coeff, tLayer_coeff, ite_eq_left hw]
      simpa [tLayer_coeff, hw] using h3
    · simp [tLayer_coeff, hw, S₀]
  -- Abbreviations for higher layers of Uhat, Vhat
  set U₁ := tLayer 1 Uhat
  set U₂ := tLayer 2 Uhat
  set V₁ := tLayer 1 Vhat
  set V₂ := tLayer 2 Vhat
  have hP1_t : ∀ w, P₁.coeff w ≠ 0 → tCount w = 1 :=
    fun w hw => tLayer_eq_self_coeff (tLayer_idem 1 P') hw
  have hS1_t : ∀ w, S₁.coeff w ≠ 0 → tCount w = 1 :=
    fun w hw => tLayer_eq_self_coeff (tLayer_idem 1 S') hw
  -- Layer 2: U₁ - P₁ = P₀ * t * h and V₁ - S₁ = - (h * t * S₀)
  have hlayer2 : (U₁ - P₁) * FPS.single [BinAt.t] 1 * S₀ +
      P₀ * FPS.single [BinAt.t] 1 * (V₁ - S₁) = 0 := by
    have h := congrArg (tLayer 2) heq_hat
    rw [tLayer_2_mul_t_mul, tLayer_2_mul_t_mul, hUhat0, hVhat0] at h
    calc (U₁ - P₁) * FPS.single [BinAt.t] 1 * S₀ + P₀ * FPS.single [BinAt.t] 1 * (V₁ - S₁)
        = (P₀ * FPS.single [BinAt.t] 1 * V₁ + U₁ * FPS.single [BinAt.t] 1 * S₀) -
            (P₀ * FPS.single [BinAt.t] 1 * S₁ + P₁ * FPS.single [BinAt.t] 1 * S₀) := by
          simp only [sub_mul, mul_sub]; abel
      _ = 0 := sub_eq_zero.mpr h
  let h_pol : FPS BinAt ℤ :=
    ⟨fun w => if tCount w = 0 then -(V₁ - S₁).coeff (w ++ [BinAt.t]) else 0⟩
  have hh_p : h_pol.IsPoly := by
    have hinj : Function.Injective (fun w : List BinAt => w ++ [BinAt.t]) :=
      fun _ _ heq => List.append_cancel_right heq
    have hsub : wsSupport h_pol.coeff ⊆
        (fun w : List BinAt => w ++ [BinAt.t]) ⁻¹' wsSupport (V₁ - S₁).coeff := by
      intro w hw
      simp only [mem_wsSupport, h_pol] at hw ⊢
      split_ifs at hw
      · exact neg_ne_zero.mp hw
      · exact absurd rfl hw
    exact (((tLayer_isPoly 1 hVhat_p).sub (tLayer_isPoly 1 hS'p)).preimage hinj.injOn).subset hsub
  have hh_t : ∀ w, h_pol.coeff w ≠ 0 → tCount w = 0 := by
    intro w hw
    by_contra hne
    simp [h_pol, hne] at hw
  have hU1_sub_t : ∀ w, (U₁ - P₁).coeff w ≠ 0 → tCount w = 1 := fun w hw => by
    by_contra hne
    have : (U₁ - P₁).coeff w = 0 := by
      rw [sub_coeff, tLayer_coeff, tLayer_coeff, ite_eq_right hne, ite_eq_right hne, sub_self]
    exact hw this
  have hV1_sub_t : ∀ w, (V₁ - S₁).coeff w ≠ 0 → tCount w = 1 := fun w hw => by
    by_contra hne
    have : (V₁ - S₁).coeff w = 0 := by
      rw [sub_coeff, tLayer_coeff, tLayer_coeff, ite_eq_right hne, ite_eq_right hne, sub_self]
    exact hw this
  have hU1_div : U₁ - P₁ = P₀ * FPS.single [BinAt.t] 1 * h_pol := by
    ext w
    by_cases hw : tCount w = 1
    · obtain ⟨u₀, u₁, rfl, hu₀, hu₁⟩ := tCount_succ_split w hw
      have hev := congrArg (fun F : FPS BinAt ℤ => F.coeff (u₀ ++ [BinAt.t] ++ (u₁ ++ [BinAt.t]))) hlayer2
      rw [add_coeff, zero_coeff] at hev
      have hl1 : ((U₁ - P₁) * FPS.single [BinAt.t] 1 * S₀).coeff ((u₀ ++ [BinAt.t] ++ u₁) ++ [BinAt.t] ++ []) =
          (U₁ - P₁).coeff (u₀ ++ [BinAt.t] ++ u₁) := by
        rw [coeff_mul_t_mul_eq_left hU1_sub_t hS0_t (by simp [hu₀, hu₁]) rfl, S₀_coeff_nil, mul_one]
      have hl1' : ((U₁ - P₁) * FPS.single [BinAt.t] 1 * S₀).coeff (u₀ ++ [BinAt.t] ++ (u₁ ++ [BinAt.t])) =
          (U₁ - P₁).coeff (u₀ ++ [BinAt.t] ++ u₁) := by
        simpa [List.append_assoc] using hl1
      have hl2 : (P₀ * FPS.single [BinAt.t] 1 * (V₁ - S₁)).coeff (u₀ ++ [BinAt.t] ++ (u₁ ++ [BinAt.t])) =
          P₀.coeff u₀ * (V₁ - S₁).coeff (u₁ ++ [BinAt.t]) :=
        coeff_mul_t_mul_eq_right hP0_t hV1_sub_t hu₀ (by simp [hu₁])
      rw [hl1', hl2] at hev
      have hr : (P₀ * FPS.single [BinAt.t] 1 * h_pol).coeff (u₀ ++ [BinAt.t] ++ u₁) =
          P₀.coeff u₀ * h_pol.coeff u₁ :=
        coeff_mul_t_mul_eq_left hP0_t hh_t hu₀ hu₁
      have hh_u1 : h_pol.coeff u₁ = -(V₁ - S₁).coeff (u₁ ++ [BinAt.t]) := by
        simp [h_pol, hu₁]
      rw [hr, hh_u1]
      linarith
    · have hl : (U₁ - P₁).coeff w = 0 := by
        rw [sub_coeff, tLayer_coeff, tLayer_coeff, ite_eq_right hw, ite_eq_right hw, sub_self]
      have hr : (P₀ * FPS.single [BinAt.t] 1 * h_pol).coeff w = 0 := by
        by_contra hne
        exact hw (by simpa using tCount_mul_t_mul hP0_t hh_t w hne)
      exact hl.trans hr.symm
  have hV1_div : V₁ - S₁ = -(h_pol * FPS.single [BinAt.t] 1 * S₀) := by
    have hprod : P₀ * FPS.single [BinAt.t] 1 * (h_pol * FPS.single [BinAt.t] 1 * S₀ + (V₁ - S₁)) = 0 := by
      calc P₀ * FPS.single [BinAt.t] 1 * (h_pol * FPS.single [BinAt.t] 1 * S₀ + (V₁ - S₁))
          = (P₀ * FPS.single [BinAt.t] 1 * h_pol) * FPS.single [BinAt.t] 1 * S₀ +
              P₀ * FPS.single [BinAt.t] 1 * (V₁ - S₁) := by
            simp only [mul_add, mul_assoc]
        _ = (U₁ - P₁) * FPS.single [BinAt.t] 1 * S₀ + P₀ * FPS.single [BinAt.t] 1 * (V₁ - S₁) := by
            rw [← hU1_div]
        _ = 0 := hlayer2
    have hsum_t : ∀ w, (h_pol * FPS.single [BinAt.t] 1 * S₀ + (V₁ - S₁)).coeff w ≠ 0 → tCount w = 1 := by
      intro w hw
      rw [add_coeff] at hw
      by_cases h1 : (h_pol * FPS.single [BinAt.t] 1 * S₀).coeff w = 0
      · simp only [h1, zero_add] at hw
        exact hV1_sub_t w hw
      · simpa using tCount_mul_t_mul hh_t hS0_t w h1
    have hsum0 : h_pol * FPS.single [BinAt.t] 1 * S₀ + (V₁ - S₁) = 0 := by
      ext w
      by_cases hw : tCount w = 1
      · have hev := congrArg
          (fun F : FPS BinAt ℤ => F.coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ w)) hprod
        rw [coeff_mul_t_mul_eq_right hP0_t hsum_t (by decide : tCount [BinAt.a, .a, .a, .a] = 0) hw,
          P₀_coeff_4a, zero_coeff] at hev
        rw [zero_coeff]
        linarith
      · by_contra hne
        exact hw (hsum_t w hne)
    exact eq_neg_of_add_eq_zero_right hsum0
  -- Layer 3: X = U₂ - P₂ - P₁ * t * h_pol and Y = V₂ - S₂ + h_pol * t * S₁ - h_pol * t * h_pol * t * S₀
  set X : FPS BinAt ℤ := U₂ - P₂ - P₁ * FPS.single [BinAt.t] 1 * h_pol
  set Y : FPS BinAt ℤ :=
    V₂ - S₂ + h_pol * FPS.single [BinAt.t] 1 * S₁ - h_pol * FPS.single [BinAt.t] 1 * h_pol * FPS.single [BinAt.t] 1 * S₀
  have hYp : Y.IsPoly :=
    (((tLayer_isPoly 2 hVhat_p).sub (tLayer_isPoly 2 hS'p)).add
      ((hh_p.mul (FPS.isPoly_single _ _)).mul (tLayer_isPoly 1 hS'p))).sub
      ((((hh_p.mul (FPS.isPoly_single _ _)).mul hh_p).mul (FPS.isPoly_single _ _)).mul
        (tLayer_isPoly 0 hS'p))
  have hX_t : ∀ w, X.coeff w ≠ 0 → tCount w = 2 := by
    intro w hw
    simp only [X, sub_coeff] at hw
    by_contra hne
    have h1 : U₂.coeff w = 0 := by simp [U₂, hne]
    have h2 : P₂.coeff w = 0 := by simp [P₂, hne]
    have h3 : (P₁ * FPS.single [BinAt.t] 1 * h_pol).coeff w = 0 := by
      by_contra h3ne
      exact hne (by simpa using tCount_mul_t_mul hP1_t hh_t w h3ne)
    simp [h1, h2, h3] at hw
  have hY_t : ∀ w, Y.coeff w ≠ 0 → tCount w = 2 := by
    intro w hw
    simp only [Y, sub_coeff, add_coeff] at hw
    by_contra hne
    have h1 : V₂.coeff w = 0 := by simp [V₂, hne]
    have h2 : S₂.coeff w = 0 := by simp [S₂, hne]
    have h3 : (h_pol * FPS.single [BinAt.t] 1 * S₁).coeff w = 0 := by
      by_contra h3ne
      exact hne (by simpa using tCount_mul_t_mul hh_t hS1_t w h3ne)
    have h4 : (h_pol * FPS.single [BinAt.t] 1 * h_pol * FPS.single [BinAt.t] 1 * S₀).coeff w = 0 := by
      by_contra h4ne
      have h4' : ((h_pol * FPS.single [BinAt.t] 1 * h_pol) * FPS.single [BinAt.t] 1 * S₀).coeff w ≠ 0 := by
        simpa [mul_assoc] using h4ne
      have ht_left : ∀ u, (h_pol * FPS.single [BinAt.t] 1 * h_pol).coeff u ≠ 0 → tCount u = 1 :=
        fun u hu => by simpa using tCount_mul_t_mul hh_t hh_t u hu
      exact hne (by simpa using tCount_mul_t_mul ht_left hS0_t w h4')
    simp [h1, h2, h3, h4] at hw
  have hlayer3 : X * FPS.single [BinAt.t] 1 * S₀ + P₀ * FPS.single [BinAt.t] 1 * Y = 0 := by
    have h := congrArg (tLayer 3) heq_hat
    rw [tLayer_3_mul_t_mul, tLayer_3_mul_t_mul, hUhat0, hVhat0] at h
    have hU1_eq : U₁ = P₁ + P₀ * FPS.single [BinAt.t] 1 * h_pol := eq_add_of_sub_eq' hU1_div
    have hV1_eq : V₁ = S₁ - h_pol * FPS.single [BinAt.t] 1 * S₀ :=
      (eq_add_of_sub_eq' hV1_div).trans (by abel)
    change P₀ * FPS.single [BinAt.t] 1 * V₂ + U₁ * FPS.single [BinAt.t] 1 * V₁ +
        U₂ * FPS.single [BinAt.t] 1 * S₀ =
      P₀ * FPS.single [BinAt.t] 1 * S₂ + P₁ * FPS.single [BinAt.t] 1 * S₁ +
        P₂ * FPS.single [BinAt.t] 1 * S₀ at h
    rw [hU1_eq, hV1_eq] at h
    have hexpand : P₀ * FPS.single [BinAt.t] 1 * V₂ +
        (P₁ + P₀ * FPS.single [BinAt.t] 1 * h_pol) * FPS.single [BinAt.t] 1 *
          (S₁ - h_pol * FPS.single [BinAt.t] 1 * S₀) +
        U₂ * FPS.single [BinAt.t] 1 * S₀ -
        (P₀ * FPS.single [BinAt.t] 1 * S₂ + P₁ * FPS.single [BinAt.t] 1 * S₁ +
          P₂ * FPS.single [BinAt.t] 1 * S₀) =
        X * FPS.single [BinAt.t] 1 * S₀ + P₀ * FPS.single [BinAt.t] 1 * Y := by
      simp only [X, Y, add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
      abel
    rw [← hexpand]
    exact sub_eq_zero.mpr h
  let A_pol : FPS BinAt ℤ :=
    ⟨fun w => if tCount w = 1 then -Y.coeff (w ++ [BinAt.t]) else 0⟩
  have hA_p : A_pol.IsPoly := by
    have hinj : Function.Injective (fun w : List BinAt => w ++ [BinAt.t]) :=
      fun _ _ heq => List.append_cancel_right heq
    have hsub : wsSupport A_pol.coeff ⊆
        (fun w : List BinAt => w ++ [BinAt.t]) ⁻¹' wsSupport Y.coeff := by
      intro w hw
      simp only [mem_wsSupport, A_pol] at hw ⊢
      split_ifs at hw
      · exact neg_ne_zero.mp hw
      · exact absurd rfl hw
    exact (hYp.preimage hinj.injOn).subset hsub
  have hA_t : ∀ w, A_pol.coeff w ≠ 0 → tCount w = 1 := by
    intro w hw
    by_contra hne
    simp [A_pol, hne] at hw
  have hX_div : X = P₀ * FPS.single [BinAt.t] 1 * A_pol := by
    ext w
    by_cases hw : tCount w = 2
    · obtain ⟨u₀, u₁, rfl, hu₀, hu₁⟩ := tCount_succ_split w hw
      have hev := congrArg (fun F : FPS BinAt ℤ => F.coeff (u₀ ++ [BinAt.t] ++ (u₁ ++ [BinAt.t]))) hlayer3
      rw [add_coeff, zero_coeff] at hev
      have hl1 : (X * FPS.single [BinAt.t] 1 * S₀).coeff ((u₀ ++ [BinAt.t] ++ u₁) ++ [BinAt.t] ++ []) =
          X.coeff (u₀ ++ [BinAt.t] ++ u₁) := by
        rw [coeff_mul_t_mul_eq_left hX_t hS0_t (by simp [hu₀, hu₁]) rfl, S₀_coeff_nil, mul_one]
      have hl1' : (X * FPS.single [BinAt.t] 1 * S₀).coeff (u₀ ++ [BinAt.t] ++ (u₁ ++ [BinAt.t])) =
          X.coeff (u₀ ++ [BinAt.t] ++ u₁) := by
        simpa [List.append_assoc] using hl1
      have hl2 : (P₀ * FPS.single [BinAt.t] 1 * Y).coeff (u₀ ++ [BinAt.t] ++ (u₁ ++ [BinAt.t])) =
          P₀.coeff u₀ * Y.coeff (u₁ ++ [BinAt.t]) :=
        coeff_mul_t_mul_eq_right hP0_t hY_t hu₀ (by simp [hu₁])
      rw [hl1', hl2] at hev
      have hr : (P₀ * FPS.single [BinAt.t] 1 * A_pol).coeff (u₀ ++ [BinAt.t] ++ u₁) =
          P₀.coeff u₀ * A_pol.coeff u₁ :=
        coeff_mul_t_mul_eq_right hP0_t hA_t hu₀ hu₁
      have hA_u1 : A_pol.coeff u₁ = -Y.coeff (u₁ ++ [BinAt.t]) := by
        simp [A_pol, hu₁]
      rw [hr, hA_u1]
      linarith
    · have hl : X.coeff w = 0 := by
        by_contra hne; exact hw (hX_t w hne)
      have hr : (P₀ * FPS.single [BinAt.t] 1 * A_pol).coeff w = 0 := by
        by_contra hne; exact hw (by simpa using tCount_mul_t_mul hP0_t hA_t w hne)
      exact hl.trans hr.symm
  let B_pol : FPS BinAt ℤ := h_pol * FPS.single [BinAt.t] 1 * h_pol - A_pol
  have hB_t : ∀ w, B_pol.coeff w ≠ 0 → tCount w = 1 := by
    intro w hw
    simp only [B_pol, sub_coeff] at hw
    by_contra hne
    have h1 : (h_pol * FPS.single [BinAt.t] 1 * h_pol).coeff w = 0 := by
      by_contra h1ne; exact hne (by simpa using tCount_mul_t_mul hh_t hh_t w h1ne)
    have h2 : A_pol.coeff w = 0 := by
      by_contra h2ne; exact hne (hA_t w h2ne)
    simp [h1, h2] at hw
  have hY_div : V₂ - S₂ + h_pol * FPS.single [BinAt.t] 1 * S₁ = B_pol * FPS.single [BinAt.t] 1 * S₀ := by
    have hprod : P₀ * FPS.single [BinAt.t] 1 * (A_pol * FPS.single [BinAt.t] 1 * S₀ + Y) = 0 := by
      calc P₀ * FPS.single [BinAt.t] 1 * (A_pol * FPS.single [BinAt.t] 1 * S₀ + Y)
          = (P₀ * FPS.single [BinAt.t] 1 * A_pol) * FPS.single [BinAt.t] 1 * S₀ +
              P₀ * FPS.single [BinAt.t] 1 * Y := by
            simp only [mul_add, mul_assoc]
        _ = X * FPS.single [BinAt.t] 1 * S₀ + P₀ * FPS.single [BinAt.t] 1 * Y := by rw [← hX_div]
        _ = 0 := hlayer3
    have hsum_t : ∀ w, (A_pol * FPS.single [BinAt.t] 1 * S₀ + Y).coeff w ≠ 0 → tCount w = 2 := by
      intro w hw
      rw [add_coeff] at hw
      by_cases h1 : (A_pol * FPS.single [BinAt.t] 1 * S₀).coeff w = 0
      · simp only [h1, zero_add] at hw
        exact hY_t w hw
      · simpa using tCount_mul_t_mul hA_t hS0_t w h1
    have hsum0 : A_pol * FPS.single [BinAt.t] 1 * S₀ + Y = 0 := by
      ext w
      by_cases hw : tCount w = 2
      · have hev := congrArg
          (fun F : FPS BinAt ℤ => F.coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ w)) hprod
        rw [coeff_mul_t_mul_eq_right hP0_t hsum_t (by decide : tCount [BinAt.a, .a, .a, .a] = 0) hw,
          P₀_coeff_4a, zero_coeff] at hev
        rw [zero_coeff]
        linarith
      · by_contra hne; exact hw (hsum_t w hne)
    have hY_eq : Y = -(A_pol * FPS.single [BinAt.t] 1 * S₀) := eq_neg_of_add_eq_zero_right hsum0
    calc V₂ - S₂ + h_pol * FPS.single [BinAt.t] 1 * S₁
        = Y + h_pol * FPS.single [BinAt.t] 1 * h_pol * FPS.single [BinAt.t] 1 * S₀ := by
          simp only [Y]; abel
      _ = -(A_pol * FPS.single [BinAt.t] 1 * S₀) +
            h_pol * FPS.single [BinAt.t] 1 * h_pol * FPS.single [BinAt.t] 1 * S₀ := by rw [hY_eq]
      _ = B_pol * FPS.single [BinAt.t] 1 * S₀ := by
          simp only [B_pol, sub_mul, mul_assoc]; abel
  -- Top-layer analysis: tDeg Uhat + tDeg Vhat = 5
  have hP'_ne : P' ≠ 0 := by
    intro h0
    have h2 : (tLayer 0 P').coeff [] = 2 := P₀_coeff_nil
    rw [h0, tLayer_coeff] at h2
    simp at h2
  have hS'_ne : S' ≠ 0 := by
    intro h0
    have h1 : (tLayer 0 S').coeff [] = 1 := S₀_coeff_nil
    rw [h0, tLayer_coeff] at h1
    simp at h1
  have hUhat_ne : Uhat ≠ 0 := by
    intro h0
    have hc := congrArg (fun F : FPS BinAt ℤ => (tLayer 0 F).coeff []) h0
    rw [hUhat0, P₀_coeff_nil] at hc
    simp at hc
  have hVhat_ne : Vhat ≠ 0 := by
    intro h0
    have hc := congrArg (fun F : FPS BinAt ℤ => (tLayer 0 F).coeff []) h0
    rw [hVhat0, S₀_coeff_nil] at hc
    simp at hc
  obtain ⟨hdeg_PS, htop_PS⟩ := tDeg_mul_t_mul hP'p hS'p hP'_ne hS'_ne
  obtain ⟨hdeg_UV, htop_UV⟩ := tDeg_mul_t_mul hUhat_p hVhat_p hUhat_ne hVhat_ne
  rw [P₁₃_tDeg_eq, S₁₃_tDeg_eq] at hdeg_PS htop_PS
  rw [heq_hat] at hdeg_UV
  rw [hdeg_PS] at hdeg_UV
  have hsum_deg : tDeg Uhat + tDeg Vhat = 5 := by omega
  have htop_eq : tLayer (tDeg Uhat) Uhat * FPS.single [.t] 1 * tLayer (tDeg Vhat) Vhat =
      FPS.single [.t, .t, .t, .a, .t, .t, .a, .t, .a] 1 := by
    have h1 := congrArg (tLayer 6) heq_hat
    have hUV_top : tLayer (tDeg Uhat + 1 + tDeg Vhat) (Uhat * FPS.single [.t] 1 * Vhat) =
        tLayer 6 (Uhat * FPS.single [.t] 1 * Vhat) := by
      congr 1; omega
    rw [← hUV_top, htop_UV] at h1
    rw [h1, htop_PS, P₃_eq, S₂_eq, FPS.single_mul_single, FPS.single_mul_single,
      one_mul, one_mul]
    rfl
  obtain ⟨ut, vtop, cut, cvtop, hutv, hmul_c, hut_single, hvtop_single⟩ :=
    singleton_of_mul_eq_single ((tLayer_isPoly _ hUhat_p).mul (FPS.isPoly_single _ _))
      (tLayer_isPoly _ hVhat_p) (by decide : (1 : ℤ) ≠ 0) htop_eq
  obtain ⟨utop, tword, cu, ct, hutt, _, hutop_single, ht_single⟩ :=
    singleton_of_mul_eq_single (tLayer_isPoly _ hUhat_p) (FPS.isPoly_single _ _)
      (by
        intro h0
        rw [h0, zero_mul] at hmul_c
        omega)
      hut_single
  have htword_eq : tword = [.t] := by
    have hcoeff := congrArg (fun F : FPS BinAt ℤ => F.coeff tword) ht_single
    simp only [FPS.single_coeff_self] at hcoeff
    by_contra hne
    have h0 : (FPS.single [.t] (1 : ℤ) : FPS BinAt ℤ).coeff tword = 0 :=
      FPS.single_coeff_of_ne hne 1
    rw [h0] at hcoeff
    have hcoeff_t := congrArg (fun F : FPS BinAt ℤ => F.coeff [.t]) ht_single
    rw [FPS.single_coeff_self, FPS.single_coeff_of_ne (Ne.symm hne) ct] at hcoeff_t
    omega
  subst htword_eq
  rw [← hutt] at hutv
  have hutop_t : tCount utop = tDeg Uhat := by
    have hne : (tLayer (tDeg Uhat) Uhat).coeff utop ≠ 0 := by
      rw [hutop_single, FPS.single_coeff_self]
      intro h0
      have hzero : tLayer (tDeg Uhat) Uhat = 0 := by
        ext w; simp [hutop_single, h0]
      rw [hzero, zero_mul] at hut_single
      have := congrArg (fun F : FPS BinAt ℤ => F.coeff ut) hut_single
      simp only [zero_coeff, FPS.single_coeff_self] at this
      rw [← this, zero_mul] at hmul_c
      omega
    exact tLayer_eq_self_coeff (tLayer_idem (tDeg Uhat) Uhat) hne
  have hvtop_t : tCount vtop = tDeg Vhat := by
    have hne : (tLayer (tDeg Vhat) Vhat).coeff vtop ≠ 0 := by
      rw [hvtop_single, FPS.single_coeff_self]
      intro h0
      rw [h0, mul_zero] at hmul_c
      omega
    exact tLayer_eq_self_coeff (tLayer_idem (tDeg Vhat) Vhat) hne
  -- Case split on the 6 splits of the top monomial t³a t²a t a
  have hVhat_eq_S' : Vhat = S' := by
    rcases split_top_word utop vtop hutv with
      ⟨ht0, rfl, _⟩ | ⟨ht1, rfl, _⟩ | ⟨ht2, rfl, _⟩ | ⟨ht3, _, rfl⟩ | ⟨ht4, _, rfl⟩ | ⟨ht5, _, rfl⟩
    · -- Split (0, 5): Uhat₀ is a monomial, contradicting P₀.coeff [.a, .a] = -3
      exfalso
      have hdeg0 : tDeg Uhat = 0 := hutop_t.symm.trans ht0
      rw [hdeg0, hUhat0] at hutop_single
      have hc := congrArg (fun F : FPS BinAt ℤ => F.coeff [.a, .a]) hutop_single
      rw [P₀_coeff_aa, FPS.single_coeff_of_ne (by decide)] at hc
      omega
    · -- Split (1, 4): U₁ is single [.t] cu, forcing h_pol = 0 and U₁ = P₁, impossible
      exfalso
      have hdeg1 : tDeg Uhat = 1 := hutop_t.symm.trans ht1
      rw [hdeg1] at hutop_single
      have hh0 : h_pol = 0 := by
        by_contra hne
        obtain ⟨v, hv⟩ : ∃ v, h_pol.coeff v ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (FPS.ext (funext hall))
        have hvt : tCount v = 0 := hh_t v hv
        have hev := congrArg
          (fun F : FPS BinAt ℤ => F.coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v)) hU1_div
        rw [coeff_mul_t_mul_eq_left hP0_t hh_t rfl hvt, P₀_coeff_4a, neg_one_mul] at hev
        have hU1_0 : U₁.coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v) = 0 := by
          change (tLayer 1 Uhat).coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v) = 0
          rw [hutop_single]
          exact FPS.single_coeff_of_ne (by simp) _
        have hP1_0 : P₁.coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v) = 0 := by
          by_contra hPne
          exact P₁_no_4a_prefix _ hPne ⟨[BinAt.t] ++ v, by simp⟩
        rw [sub_coeff, hU1_0, hP1_0, sub_self] at hev
        exact hv (by omega)
      rw [hh0, mul_zero, sub_eq_zero] at hU1_div
      have hc := congrArg (fun F : FPS BinAt ℤ => F.coeff [.a, .a, .t, .a]) hU1_div
      change (tLayer 1 Uhat).coeff [.a, .a, .t, .a] = P₁.coeff [.a, .a, .t, .a] at hc
      rw [hutop_single, P₁_coeff_aata, FPS.single_coeff_of_ne (by decide)] at hc
      omega
    · -- Split (2, 3): U₂ is single [.t, .t] cu, forcing A_pol = 0, h_pol = 0, U₂ = P₂, impossible
      exfalso
      have hdeg2 : tDeg Uhat = 2 := hutop_t.symm.trans ht2
      rw [hdeg2] at hutop_single
      have hA0 : A_pol = 0 := by
        by_contra hne
        obtain ⟨v, hv⟩ : ∃ v, A_pol.coeff v ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (FPS.ext (funext hall))
        have hvt : tCount v = 1 := hA_t v hv
        have hev := congrArg
          (fun F : FPS BinAt ℤ => F.coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v)) hX_div
        rw [coeff_mul_t_mul_eq_right hP0_t hA_t rfl hvt, P₀_coeff_4a, neg_one_mul] at hev
        have hU2_0 : U₂.coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v) = 0 := by
          change (tLayer 2 Uhat).coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v) = 0
          rw [hutop_single]
          exact FPS.single_coeff_of_ne (by simp) _
        have hP2_0 : P₂.coeff ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v) = 0 := by
          by_contra hPne
          exact P₂_no_2a_prefix _ hPne ⟨[BinAt.a, .a, .t] ++ v, by simp⟩
        have hP1h_0 : (P₁ * FPS.single [BinAt.t] 1 * h_pol).coeff
            ([BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v) = 0 := by
          rw [mul_assoc, mul_coeff]
          refine Finset.sum_eq_zero fun i _ => ?_
          let w := [BinAt.a, .a, .a, .a] ++ [BinAt.t] ++ v
          by_cases h1 : P₁.coeff (w.take i) = 0
          · rw [h1, zero_mul]
          · by_cases h2 : (FPS.single [BinAt.t] 1 * h_pol).coeff (w.drop i) = 0
            · rw [h2, mul_zero]
            · exfalso
              have htake_t : tCount (w.take i) = 1 := hP1_t _ h1
              have hle_i : 4 ≤ i.val := by
                by_contra hlt4
                have hle_len : (i : ℕ) ≤ ([BinAt.a, .a, .a, .a] : List BinAt).length := by
                  simp; omega
                have htake_eq : w.take i = ([BinAt.a, .a, .a, .a] : List BinAt).take i := by
                  simp only [w, List.append_assoc]
                  exact List.take_append_of_le_length hle_len
                have ht0 : tCount (([BinAt.a, .a, .a, .a] : List BinAt).take i) = 0 := by
                  have hadd : tCount (([BinAt.a, .a, .a, .a] : List BinAt).take i) +
                      tCount (([BinAt.a, .a, .a, .a] : List BinAt).drop i) =
                      tCount [BinAt.a, .a, .a, .a] := by
                    rw [← tCount_append, List.take_append_drop]
                  have h4a : tCount [BinAt.a, .a, .a, .a] = 0 := by decide
                  omega
                rw [htake_eq, ht0] at htake_t
                omega
              have hpre4 : [BinAt.a, .a, .a, .a] <+: w.take i := by
                refine ⟨([BinAt.t] ++ v).take (i.val - ([BinAt.a, .a, .a, .a] : List BinAt).length), ?_⟩
                simp only [w, List.append_assoc]
                have h4 : ([BinAt.a, .a, .a, .a] : List BinAt).length ≤ i.val := by simp; exact hle_i
                conv_rhs => rw [List.take_append, List.take_of_length_le h4]
              exact P₁_no_4a_prefix _ h1 hpre4
        simp only [X, sub_coeff, hU2_0, hP2_0, hP1h_0, sub_self] at hev
        exact hv (by omega)
      rw [hA0, mul_zero] at hX_div
      have hh0 : h_pol = 0 := by
        by_contra hne
        obtain ⟨v, hv⟩ : ∃ v, h_pol.coeff v ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (FPS.ext (funext hall))
        have hvt : tCount v = 0 := hh_t v hv
        have hev := congrArg
          (fun F : FPS BinAt ℤ => F.coeff ([BinAt.a, .a, .t, .a] ++ [BinAt.t] ++ v)) hX_div
        have hU2_0 : U₂.coeff ([BinAt.a, .a, .t, .a] ++ [BinAt.t] ++ v) = 0 := by
          change (tLayer 2 Uhat).coeff ([BinAt.a, .a, .t, .a] ++ [BinAt.t] ++ v) = 0
          rw [hutop_single]
          exact FPS.single_coeff_of_ne (by simp) _
        have hP2_0 : P₂.coeff ([BinAt.a, .a, .t, .a] ++ [BinAt.t] ++ v) = 0 := by
          by_contra hPne
          exact P₂_no_2a_prefix _ hPne ⟨[BinAt.t, .a, .t] ++ v, by simp⟩
        have hP1h : (P₁ * FPS.single [BinAt.t] 1 * h_pol).coeff
            ([BinAt.a, .a, .t, .a] ++ [BinAt.t] ++ v) = h_pol.coeff v := by
          rw [coeff_mul_t_mul_eq_left hP1_t hh_t (by decide : tCount [BinAt.a, .a, .t, .a] = 1) hvt,
            P₁_coeff_aata, one_mul]
        dsimp only [X] at hev
        rw [sub_coeff, sub_coeff, hU2_0, hP2_0, hP1h, zero_coeff] at hev
        exact hv (by omega)
      dsimp only [X] at hX_div
      rw [hh0, mul_zero, sub_zero, sub_eq_zero] at hX_div
      have hc := congrArg (fun F : FPS BinAt ℤ => F.coeff [.t, .t, .a, .a]) hX_div
      change (tLayer 2 Uhat).coeff [.t, .t, .a, .a] = P₂.coeff [.t, .t, .a, .a] at hc
      rw [hutop_single, P₂_coeff_ttaa, FPS.single_coeff_of_ne (by decide)] at hc
      omega
    · -- Split (3, 2): V₂ is single [.t, .a, .t, .a] cvtop, forcing B_pol = 0, h_pol = 0, Vhat = S'
      have hdeg3 : tDeg Uhat = 3 := hutop_t.symm.trans ht3
      have hdegV : tDeg Vhat = 2 := by omega
      rw [hdegV] at hvtop_single
      have hB0 : B_pol = 0 := by
        by_contra hne
        obtain ⟨u, hu⟩ : ∃ u, B_pol.coeff u ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (FPS.ext (funext hall))
        have hut : tCount u = 1 := hB_t u hu
        have hev := congrArg
          (fun F : FPS BinAt ℤ => F.coeff (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a])) hY_div
        rw [coeff_mul_t_mul_eq_left hB_t hS0_t hut rfl, S₀_coeff_4a, mul_one] at hev
        have hV2_0 : V₂.coeff (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a]) = 0 := by
          change (tLayer 2 Vhat).coeff (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a]) = 0
          rw [hvtop_single]
          exact FPS.single_coeff_of_ne (by
            intro h
            have hrev := congrArg List.reverse h
            simp [List.append_assoc] at hrev) _
        have hS2_0 : S₂.coeff (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a]) = 0 := by
          dsimp only [S₂, S']
          rw [S₂_eq]
          exact FPS.single_coeff_of_ne (by
            intro h
            have hrev := congrArg List.reverse h
            simp [List.append_assoc] at hrev) _
        have hhS1_0 : (h_pol * FPS.single [BinAt.t] 1 * S₁).coeff
            (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a]) = 0 := by
          rw [mul_assoc, mul_coeff]
          refine Finset.sum_eq_zero fun i _ => ?_
          let w := u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a]
          by_cases h1 : h_pol.coeff (w.take i) = 0
          · rw [h1, zero_mul]
          · by_cases h2 : (FPS.single [BinAt.t] 1 * S₁).coeff (w.drop i) = 0
            · rw [h2, mul_zero]
            · exfalso
              have htake_t : tCount (w.take i) = 0 := hh_t _ h1
              have hi_lt : i.val < u.length := by
                by_contra hge
                have hle : u.length ≤ i.val := Nat.le_of_not_gt hge
                have htake_u : u <+: w.take i := by
                  refine ⟨([BinAt.t] ++ [BinAt.a, .a, .a, .a]).take (i.val - u.length), ?_⟩
                  simp only [w, List.append_assoc]
                  conv_rhs => rw [List.take_append, List.take_of_length_le hle]
                rcases htake_u with ⟨r, hr⟩
                rw [← hr, tCount_append, hut] at htake_t
                omega
              rw [FPS.single_mul_coeff] at h2
              split_ifs at h2 with hpre
              · rcases hpre with ⟨s, hs⟩
                rw [← hs, List.drop_left, one_mul] at h2
                have hdrop_eq : w.drop i = u.drop i ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a] := by
                  simp only [w, List.append_assoc]
                  rw [List.drop_append_of_le_length (Nat.le_of_lt hi_lt), ← List.append_assoc]
                have hsuf : [BinAt.a, .a, .a, .a] <:+ s := by
                  have hhs : [BinAt.t] ++ s = (u.drop i ++ [BinAt.t]) ++ [BinAt.a, .a, .a, .a] :=
                    hs.trans hdrop_eq
                  have hlen_tail : 1 ≤ (u.drop i ++ [BinAt.t]).length := by simp
                  have htail := congrArg (List.drop 1) hhs
                  simp only [List.singleton_append, List.drop_succ_cons, List.drop_zero] at htail
                  rw [List.drop_append_of_le_length hlen_tail] at htail
                  exact ⟨(u.drop i ++ [BinAt.t]).drop 1, htail.symm⟩
                exact S₁_no_4a_suffix _ h2 hsuf
              · exact h2 rfl
        rw [add_coeff, sub_coeff, hV2_0, hS2_0, hhS1_0, sub_zero, add_zero] at hev
        exact hu hev.symm
      rw [hB0, zero_mul, zero_mul] at hY_div
      have hh0 : h_pol = 0 := by
        by_contra hne
        obtain ⟨u, hu⟩ : ∃ u, h_pol.coeff u ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (FPS.ext (funext hall))
        have hut : tCount u = 0 := hh_t u hu
        have hev := congrArg
          (fun F : FPS BinAt ℤ => F.coeff (u ++ [BinAt.t] ++ [BinAt.t, .a, .a, .a])) hY_div
        have hV2_0 : V₂.coeff (u ++ [BinAt.t] ++ [BinAt.t, .a, .a, .a]) = 0 := by
          change (tLayer 2 Vhat).coeff (u ++ [BinAt.t] ++ [BinAt.t, .a, .a, .a]) = 0
          rw [hvtop_single]
          exact FPS.single_coeff_of_ne (by
            intro h
            have hrev := congrArg List.reverse h
            simp [List.append_assoc] at hrev) _
        have hS2_0 : S₂.coeff (u ++ [BinAt.t] ++ [BinAt.t, .a, .a, .a]) = 0 := by
          dsimp only [S₂, S']
          rw [S₂_eq]
          exact FPS.single_coeff_of_ne (by
            intro h
            have hrev := congrArg List.reverse h
            simp [List.append_assoc] at hrev) _
        have hhS1 : (h_pol * FPS.single [BinAt.t] 1 * S₁).coeff
            (u ++ [BinAt.t] ++ [BinAt.t, .a, .a, .a]) = -h_pol.coeff u := by
          rw [coeff_mul_t_mul_eq_right hh_t hS1_t hut (by decide : tCount [.t, .a, .a, .a] = 1),
            S₁_coeff_taaa, mul_neg_one]
        rw [add_coeff, sub_coeff, hV2_0, hS2_0, hhS1, zero_coeff] at hev
        exact hu (by linarith)
      have hV0_eq : tLayer 0 Vhat = S₀ := hVhat0
      have hV1_eq : tLayer 1 Vhat = S₁ := by
        have h := hV1_div
        rw [hh0, zero_mul, zero_mul, neg_zero, sub_eq_zero] at h
        exact h
      have hV2_eq : tLayer 2 Vhat = S₂ := by
        have h := hY_div
        rw [hh0, zero_mul, zero_mul, add_zero, sub_eq_zero] at h
        exact h
      rw [eq_sum_tLayer hVhat_p, eq_sum_tLayer hS'p, hdegV, S₁₃_tDeg_eq,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        hV0_eq, hV1_eq, hV2_eq]
    · -- Split (4, 1): V₁ is single [.a, .t, .a] cvtop, forcing h_pol = 0 and V₁ = S₁, impossible
      exfalso
      have hdeg4 : tDeg Uhat = 4 := hutop_t.symm.trans ht4
      have hdegV : tDeg Vhat = 1 := by omega
      rw [hdegV] at hvtop_single
      have hh0 : h_pol = 0 := by
        by_contra hne
        obtain ⟨u, hu⟩ : ∃ u, h_pol.coeff u ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (FPS.ext (funext hall))
        have hut : tCount u = 0 := hh_t u hu
        have hev := congrArg
          (fun F : FPS BinAt ℤ => F.coeff (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a])) hV1_div
        rw [neg_coeff, coeff_mul_t_mul_eq_left hh_t hS0_t hut rfl, S₀_coeff_4a, mul_one] at hev
        have hV1_0 : V₁.coeff (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a]) = 0 := by
          change (tLayer 1 Vhat).coeff (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a]) = 0
          rw [hvtop_single]
          exact FPS.single_coeff_of_ne (by
            intro h
            have hrev := congrArg List.reverse h
            simp [List.append_assoc] at hrev) _
        have hS1_0 : S₁.coeff (u ++ [BinAt.t] ++ [BinAt.a, .a, .a, .a]) = 0 := by
          by_contra hSne
          exact S₁_no_4a_suffix _ hSne ⟨u ++ [BinAt.t], by simp [List.append_assoc]⟩
        rw [sub_coeff, hV1_0, hS1_0, sub_self] at hev
        exact hu (by linarith)
      rw [hh0, zero_mul, zero_mul, neg_zero, sub_eq_zero] at hV1_div
      have hc := congrArg (fun F : FPS BinAt ℤ => F.coeff [.t, .a, .a, .a]) hV1_div
      change (tLayer 1 Vhat).coeff [.t, .a, .a, .a] = S₁.coeff [.t, .a, .a, .a] at hc
      rw [hvtop_single, S₁_coeff_taaa, FPS.single_coeff_of_ne (by decide)] at hc
      omega
    · -- Split (5, 0): Vhat₀ is single [.a] cvtop, contradicting S₀.coeff [] = 1
      exfalso
      have hdeg5 : tDeg Uhat = 5 := hutop_t.symm.trans ht5
      have hdegV : tDeg Vhat = 0 := by omega
      rw [hdegV, hVhat0] at hvtop_single
      have hc := congrArg (fun F : FPS BinAt ℤ => F.coeff []) hvtop_single
      rw [S₀_coeff_nil, FPS.single_coeff_of_ne (by decide)] at hc
      omega
  -- Cancel FPS.single [.t] 1 * S' on the right to get Uhat = P'
  have hUhat_eq_P' : Uhat = P' := by
    have hmul0 : (Uhat - P') * (FPS.single [.t] 1 * S') = 0 := by
      calc (Uhat - P') * (FPS.single [.t] 1 * S')
          = Uhat * FPS.single [.t] 1 * S' - P' * FPS.single [.t] 1 * S' := by
            simp only [sub_mul, mul_assoc]
        _ = Uhat * FPS.single [.t] 1 * Vhat - P' * FPS.single [.t] 1 * S' := by
            rw [hVhat_eq_S']
        _ = 0 := sub_eq_zero.mpr heq_hat
    have htS_ne : FPS.single [BinAt.t] 1 * S' ≠ 0 := by
      intro h0
      have hc := congrArg (fun F : FPS BinAt ℤ => F.coeff [BinAt.t]) h0
      rw [FPS.single_mul_coeff, ite_eq_left (by simp), List.drop_length, one_mul, zero_coeff] at hc
      have hS_nil : S'.coeff [] = 1 := by
        have h := S₀_coeff_nil
        simpa [S₀, tLayer_coeff] using h
      rw [hS_nil] at hc
      omega
    have hdiff0 : Uhat - P' = 0 := by
      by_contra hne
      exact mul_ne_zero_of_isPoly (hUhat_p.sub hP'p) ((FPS.isPoly_single _ _).mul hS'p) hne htS_ne hmul0
    exact sub_eq_zero.mp hdiff0
  -- Transport back via toABPoly and fix ε = 1 using U [] = 1
  have hU_ab : ε • U = P₁₃ := by
    have h := congrArg toABPoly hUhat_eq_P'
    dsimp only [Uhat] at h
    rw [toABPoly_smul ε hU'p, toABPoly_toAtPoly hUV.polyP,
      toABPoly_toAtPoly P₁₃_isPoly] at h
    exact h
  have hV_ab : ε • V = S₁₃ := by
    have h := congrArg toABPoly hVhat_eq_S'
    dsimp only [Vhat] at h
    rw [toABPoly_smul ε hV'p, toABPoly_toAtPoly hUV.polyQ,
      toABPoly_toAtPoly S₁₃_isPoly] at h
    exact h
  have hε_one : ε = 1 := by
    have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff []) hU_ab
    rw [smul_coeff, hUV.nilP, P₁₃_nil, mul_one] at hc
    exact hc
  rw [hε_one, one_smul] at hU_ab hV_ab
  exact ⟨hU_ab, hV_ab⟩

end TLayersAndUniqueness

end DeFeliceLetterCode
