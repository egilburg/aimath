module

public import BinaryTransfer.Foundation.Defs

@[expose] public section

/-!
# Stability Criterion, Overlap Delay, and Regularity Under Homomorphic Preimages

This module formalizes the general monoid-combinatorial tools from Sections 2, 3, and 5 of
*A binary transfer for ordered factorizations and a five-factor overlap bound*:
- `IsStable`: Schützenberger's stability condition `p, pu, uq, q ∈ M → u ∈ M` (eq. 1).
- `isFreeSubmonoid_iff_stable`: equivalence between freeness and stability for any
  word submonoid `M`.
- `OverlapCond M p q` ($C(p, q)$): Krob's overlap delay condition on a chain of length `p + q`.
- `overlapCond_implies_stable` and `overlapCond_implies_isFreeSubmonoid`: any finite `C(p, q)`
  implies stability and hence freeness (Section 5 converse).
- `overlapCond_pullback`: pulling back `OverlapCond` along a monoid morphism `e` satisfying
  `e ⁻¹' N = M`.
- `isRegular_preimage_hom`: regularity is preserved under inverse images of word morphisms
  `extend f w = w.flatMap f` (used for the converse of regularity in Theorem 1).
-/

set_option autoImplicit false

namespace BinaryTransfer

open BinaryTransfer.Foundation
open Computability

section Stability

variable {A : Type*}

/-- Stability condition (eq. 1): `p ∈ M → p ++ u ∈ M → u ++ q ∈ M → q ∈ M → u ∈ M`. -/
def IsStable (M : Set (List A)) : Prop :=
  ∀ p u q : List A, p ∈ M → p ++ u ∈ M → u ++ q ∈ M → q ∈ M → u ∈ M

/-- **Stability criterion (eq. 1)**: a word submonoid `M ⊆ A*` is free if and only if it is
stable. -/
theorem isFreeSubmonoid_iff_stable {M : Set (List A)} (hM : IsWordSubmonoid M) :
    IsFreeSubmonoid M ↔ IsStable M := by
  constructor
  · rintro ⟨_, hcode⟩ p u q hp hpu huq hq
    obtain ⟨ws_p, hws_p, hfp⟩ := hM.exists_indecomposable_factorization p hp
    obtain ⟨ws_pu, hws_pu, hfpu⟩ := hM.exists_indecomposable_factorization (p ++ u) hpu
    obtain ⟨ws_uq, hws_uq, hfuq⟩ := hM.exists_indecomposable_factorization (u ++ q) huq
    obtain ⟨ws_q, hws_q, hfq⟩ := hM.exists_indecomposable_factorization q hq
    have hflat : (ws_p ++ ws_uq).flatten = (ws_pu ++ ws_q).flatten := by
      simp [hfp, hfuq, hfpu, hfq, List.append_assoc]
    have hmem₁ : ∀ x ∈ ws_p ++ ws_uq, x ∈ {w | Indecomposable M w} := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hws_p x hx
      · exact hws_uq x hx
    have hmem₂ : ∀ x ∈ ws_pu ++ ws_q, x ∈ {w | Indecomposable M w} := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hws_pu x hx
      · exact hws_q x hx
    have hws_eq : ws_p ++ ws_uq = ws_pu ++ ws_q := hcode.unique hmem₁ hmem₂ hflat
    rcases List.append_eq_append_iff.mp hws_eq with ⟨c, hpu_eq, _⟩ | ⟨c, hp_eq, _⟩
    · have hc_flat : p ++ u = p ++ c.flatten := by
        calc
          p ++ u = ws_pu.flatten := hfpu.symm
          _ = (ws_p ++ c).flatten := by rw [hpu_eq]
          _ = p ++ c.flatten := by simp [hfp]
      have hu_eq : u = c.flatten := List.append_cancel_left hc_flat
      rw [hu_eq]
      apply hM.flatten_mem
      intro x hx
      exact (hws_pu x (by rw [hpu_eq]; simp [hx])).mem
    · have hc_flat : p ++ [] = p ++ (u ++ c.flatten) := by
        calc
          p ++ [] = p := List.append_nil p
          _ = ws_p.flatten := hfp.symm
          _ = (ws_pu ++ c).flatten := by rw [hp_eq]
          _ = (p ++ u) ++ c.flatten := by simp [hfpu]
          _ = p ++ (u ++ c.flatten) := List.append_assoc p u c.flatten
      have hnil : [] = u ++ c.flatten := List.append_cancel_left hc_flat
      have hu_nil : u = [] := (List.append_eq_nil_iff.mp hnil.symm).1
      rw [hu_nil]
      exact hM.nil_mem
  · intro hstab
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

/-- Pulling back stability along a concatenation-preserving map `e` with `e ⁻¹' N = M`. -/
theorem isStable_pullback {B : Type*} {M : Set (List A)} {N : Set (List B)}
    (e : List A → List B) (he_app : ∀ u v, e (u ++ v) = e u ++ e v)
    (hpre : e ⁻¹' N = M) (hN : IsStable N) :
    IsStable M := by
  intro p u q hp hpu huq hq
  rw [← hpre] at hp hpu huq hq ⊢
  change e p ∈ N at hp
  change e (p ++ u) ∈ N at hpu
  change e (u ++ q) ∈ N at huq
  change e q ∈ N at hq
  rw [he_app] at hpu huq
  exact hN (e p) (e u) (e q) hp hpu huq hq

end Stability

section OverlapDelay

variable {A : Type*} {B : Type*}

/-- Krob's overlap condition `C(p, q)` on a word set `M`: every chain of words
`u 0, ..., u (p + q)` whose adjacent products `u j ++ u (j + 1)` all lie in `M`
satisfies `u p ∈ M`. -/
def OverlapCond (M : Set (List A)) (p q : ℕ) : Prop :=
  ∀ u : Fin (p + q + 1) → List A,
    (∀ j : Fin (p + q), u j.castSucc ++ u j.succ ∈ M) →
      u ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩ ∈ M

/-- Any finite overlap condition `C(p, q)` implies stability (Section 5 converse):
extend the 3-vertex chain `p', u, q'` by `[]` on each side (or truncate a side when
`p = 0` or `q = 0`) to a chain of length `p + q`. -/
theorem overlapCond_implies_stable {M : Set (List A)} (hM : IsWordSubmonoid M)
    {p q : ℕ} (hC : OverlapCond M p q) :
    IsStable M := by
  intro p' u q' hp' hp'u huq' hq'
  let f : Fin (p + q + 1) → List A := fun k =>
    if k.val = p then u
    else if k.val + 1 = p then p'
    else if k.val = p + 1 then q'
    else []
  have hchain : ∀ j : Fin (p + q), f j.castSucc ++ f j.succ ∈ M := by
    intro j
    have hcast : j.castSucc.val = j.val := Fin.val_castSucc j
    have hsucc : j.succ.val = j.val + 1 := Fin.val_succ j
    by_cases hjp : j.val + 1 = p
    · have h1 : f j.castSucc = p' := by
        dsimp [f]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have h2 : f j.succ = u := by
        dsimp [f]
        rw [ite_eq_left (by omega)]
      rw [h1, h2]
      exact hp'u
    · by_cases hjp' : j.val = p
      · have h1 : f j.castSucc = u := by
          dsimp [f]
          rw [ite_eq_left (by omega)]
        have h2 : f j.succ = q' := by
          dsimp [f]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [h1, h2]
        exact huq'
      · by_cases hj_left : j.val + 2 = p
        · have h1 : f j.castSucc = [] := by
            dsimp [f]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have h2 : f j.succ = p' := by
            dsimp [f]
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [h1, h2, List.nil_append]
          exact hp'
        · by_cases hj_right : j.val = p + 1
          · have h1 : f j.castSucc = q' := by
              dsimp [f]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            have h2 : f j.succ = [] := by
              dsimp [f]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [h1, h2, List.append_nil]
            exact hq'
          · have h1 : f j.castSucc = [] := by
              dsimp [f]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have h2 : f j.succ = [] := by
              dsimp [f]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [h1, h2, List.nil_append]
            exact hM.nil_mem
  have hmid : f ⟨p, by omega⟩ ∈ M := hC f hchain
  have hf_mid : f ⟨p, by omega⟩ = u := by
    dsimp [f]
    simp
  rwa [hf_mid] at hmid

/-- Any finite overlap condition `C(p, q)` on a word submonoid implies freeness. -/
theorem overlapCond_implies_isFreeSubmonoid {M : Set (List A)} (hM : IsWordSubmonoid M)
    {p q : ℕ} (hC : OverlapCond M p q) :
    IsFreeSubmonoid M :=
  (isFreeSubmonoid_iff_stable hM).mpr (overlapCond_implies_stable hM hC)

/-- Pulling back `OverlapCond` along a monoid morphism `e : List A → List B` satisfying
`e ⁻¹' N = M`: a counterexample chain in `M` maps under `e` to a counterexample chain in `N`. -/
theorem overlapCond_pullback {M : Set (List A)} {N : Set (List B)}
    (e : List A → List B) (he_app : ∀ u v, e (u ++ v) = e u ++ e v)
    (hpre : e ⁻¹' N = M) {p q : ℕ} (hN : OverlapCond N p q) :
    OverlapCond M p q := by
  intro u hu
  have hu' : ∀ j : Fin (p + q), e (u j.castSucc) ++ e (u j.succ) ∈ N := by
    intro j
    rw [← he_app]
    change u j.castSucc ++ u j.succ ∈ e ⁻¹' N
    rw [hpre]
    exact hu j
  have hmid : e (u ⟨p, by omega⟩) ∈ N := hN (fun k => e (u k)) hu'
  rw [← hpre]
  exact hmid

end OverlapDelay

section RegularPreimage

variable {A : Type*} {B : Type*}

/-- Extension of a letter map `f : A → List B` to a monoid morphism `List A → List B`. -/
def extendHom (f : A → List B) (w : List A) : List B :=
  w.flatMap f

@[simp]
theorem extendHom_nil (f : A → List B) : extendHom f [] = [] := rfl

@[simp]
theorem extendHom_cons (f : A → List B) (a : A) (w : List A) :
    extendHom f (a :: w) = f a ++ extendHom f w := by
  simp [extendHom]

theorem extendHom_append (f : A → List B) (u v : List A) :
    extendHom f (u ++ v) = extendHom f u ++ extendHom f v := by
  simp [extendHom]

/-- Inverse image under any word morphism `extendHom f` preserves regularity:
given a DFA `M` for `L`, run `fun s a => M.evalFrom s (f a)` on `A`. -/
theorem isRegular_preimage_hom (f : A → List B) {L : Set (List B)} (hL : Language.IsRegular L) :
    Language.IsRegular (extendHom f ⁻¹' L) := by
  rcases hL with ⟨σ, hfin, M, hM⟩
  let M' : DFA A σ :=
    { step := fun s a => M.evalFrom s (f a)
      start := M.start
      accept := M.accept }
  have heval : ∀ (w : List A) (s : σ), M'.evalFrom s w = M.evalFrom s (extendHom f w) := by
    intro w
    induction w with
    | nil => intro s; simp [DFA.evalFrom_nil]
    | cons a w ih =>
      intro s
      rw [DFA.evalFrom_cons, extendHom_cons, DFA.evalFrom_of_append]
      exact ih (M.evalFrom s (f a))
  refine ⟨σ, hfin, M', ?_⟩
  ext w
  change w ∈ M'.accepts ↔ extendHom f w ∈ L
  rw [← hM]
  simp only [DFA.mem_accepts, DFA.eval, heval]
  rfl

end RegularPreimage

end BinaryTransfer
