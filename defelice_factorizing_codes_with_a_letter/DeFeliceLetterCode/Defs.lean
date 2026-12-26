module

public import ReutenauerFactorization.Corollaries
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Core Definitions, Foundational Lemmas, and Computable Verifier (`DeFeliceLetterCode`)

This module provides the foundational definitions and core structural theorems for the
formalization of *A Counterexample to De Felice's Problem on Factorizing Codes*:
1. Binary alphabet `BinLet`, concatenation lift `wordLift`, and polynomial lift `liftPoly`.
2. Factorization predicates `IsFactorization`, `IsPosFactorization`, `PosFactorizing`,
   `SignedFactorizing`, and `Factorizes`, together with normalization and augmentation (`aug`).
3. Series reversal (`revFPS`) and code reversal invariance (`isCode_reverse`,
   `isMaximalCode_reverse`, `isPrefixCode_reverse_iff_isSuffixCode`).
4. Inductive classes `Generated`, `GeneratedPos`, `GeneratedSigned`, and their foundational
   closure/structural properties (`pos_to_signed`, `finite`, `finite_alphabet`, `isMaximalCode`,
   `factorizes`, `reverse_iff`, `map_equiv`, `restrict_inj`), plus prefix/suffix/composition/
   substitution characterizations (`prefix_iff_right_factor_one`, `suffix_iff_left_factor_one`,
   `comp_isMaximalCode_operands`, `substRight_disjoint_and_factorizes`,
   `substLeft_disjoint_and_factorizes`, `comp_factorizes`).
5. Support-cardinality and `{0, 1}` factor theorems (`PosFactorizing.char_factors`,
   `PosFactorizing.ncard_sub_one_eq`, `char_maximalCode_of_factorization`).
6. Pure-kernel computable sparse polynomial verifier (`SparsePoly`, `evalSparse`, `sparseMul`,
   `sparseToFPS`, `verifyFactorization01`) for `decide` with zero `native_decide`.
-/

set_option autoImplicit false

namespace DeFeliceLetterCode

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section FrozenDefinitions

/-- Canonical binary alphabet `{a, b}` for the 13-word witness. -/
inductive BinLet : Type
  | a
  | b
  deriving DecidableEq, Repr

instance : Fintype BinLet where
  elems := {.a, .b}
  complete c := by cases c <;> simp

/-- Flip involution on `BinLet`: `.a ↦ .b`, `.b ↦ .a`. -/
def BinLet.other : BinLet → BinLet
  | .a => .b
  | .b => .a

@[simp] theorem BinLet.other_a : BinLet.other .a = .b := rfl
@[simp] theorem BinLet.other_b : BinLet.other .b = .a := rfl
@[simp] theorem BinLet.other_other (x : BinLet) : x.other.other = x := by cases x <;> rfl
theorem BinLet.other_ne (x : BinLet) : x.other ≠ x := by cases x <;> decide
theorem BinLet.a_ne_b : BinLet.a ≠ BinLet.b := by decide
theorem BinLet.card_eq_two : Fintype.card BinLet = 2 := rfl

/-- Concatenation lift of a token word `ws : List T` along `φ : T → List A`. -/
def wordLift {T A : Type*} (φ : T → List A) (ws : List T) : List A :=
  (ws.map φ).flatten

/-- Polynomial lift of `F : FPS T ℤ` along `φ : T → List A` (`0` if not `IsPoly`). -/
noncomputable def liftPoly {T A : Type*} (φ : T → List A) (F : FPS T ℤ) : FPS A ℤ :=
  open Classical in
  if hF : F.IsPoly then ∑ ws ∈ hF.toFinset, FPS.single (wordLift φ ws) (F.coeff ws) else 0

/-- Normalized integral factorization: `P, Q ∈ ℤ⟨A⟩` polynomials with `P [] = Q [] = 1`
and `char C - 1 = P * (alpha A - 1) * Q`. -/
structure IsFactorization {A : Type*} (C : Set (List A)) (P Q : FPS A ℤ) : Prop where
  polyP : P.IsPoly
  polyQ : Q.IsPoly
  nilP : P.coeff [] = 1
  nilQ : Q.coeff [] = 1
  eq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q

/-- Normalized positive factorization (`P ≥ 0`, `Q ≥ 0`). -/
structure IsPosFactorization {A : Type*} (C : Set (List A)) (P Q : FPS A ℤ) : Prop
    extends IsFactorization C P Q where
  nonnegP : ∀ w, 0 ≤ P.coeff w
  nonnegQ : ∀ w, 0 ≤ Q.coeff w

/-- `C` admits a normalized positive factorization. -/
def PosFactorizing {A : Type*} (C : Set (List A)) : Prop :=
  ∃ P Q, IsPosFactorization C P Q

/-- `C` admits a normalized integral (signed) factorization. -/
def SignedFactorizing {A : Type*} (C : Set (List A)) : Prop :=
  ∃ P Q, IsFactorization C P Q

/-- Parameterized factorization predicate (`posOnly = true` positive, `posOnly = false` signed). -/
def Factorizes (posOnly : Bool) {A : Type*} (C : Set (List A)) (P Q : FPS A ℤ) : Prop :=
  IsFactorization C P Q ∧ (posOnly = true → (∀ w, 0 ≤ P.coeff w) ∧ (∀ w, 0 ≤ Q.coeff w))

universe u

/-- Inductive closure of finite maximal prefix and suffix codes under composition and
shared-factor substitution in both orientations (`posOnly = true` uses nonnegative shared
factors; `posOnly = false` allows integral/signed shared factors). -/
inductive Generated (posOnly : Bool) : ∀ {A : Type u}, Set (List A) → Prop where
  | basePrefix {A : Type u} {C : Set (List A)} :
      C.Finite → IsMaximalCode C → IsPrefixCode C → Generated posOnly C
  | baseSuffix {A : Type u} {C : Set (List A)} :
      C.Finite → IsMaximalCode C → IsSuffixCode C → Generated posOnly C
  | comp {A T : Type u} (φ : T → List A) (hφ : Function.Injective φ)
      {X : Set (List T)} (hX : Generated posOnly X)
      (hY : Generated posOnly (Set.range φ)) :
      Generated posOnly (wordLift φ '' X)
  | substRight {A : Type u} {C' D : Set (List A)} {w : List A}
      (hw : w ∈ C') (hC' : Generated posOnly C') (hD : Generated posOnly D)
      (hfact : ∃ P' P_D S : FPS A ℤ,
        Factorizes posOnly C' P' S ∧ Factorizes posOnly D P_D S) :
      Generated posOnly ((C' \ {w}) ∪ (fun d => w ++ d) '' D)
  | substLeft {A : Type u} {C' D : Set (List A)} {w : List A}
      (hw : w ∈ C') (hC' : Generated posOnly C') (hD : Generated posOnly D)
      (hfact : ∃ P S' S_D : FPS A ℤ,
        Factorizes posOnly C' P S' ∧ Factorizes posOnly D P S_D) :
      Generated posOnly ((C' \ {w}) ∪ (fun d => d ++ w) '' D)

/-- Class generated from prefix/suffix codes using positive substitutions. -/
abbrev GeneratedPos {A : Type u} (C : Set (List A)) : Prop :=
  Generated true C

/-- Class generated from prefix/suffix codes using signed (integral) substitutions. -/
abbrev GeneratedSigned {A : Type u} (C : Set (List A)) : Prop :=
  Generated false C

end FrozenDefinitions

section BasicFPSHelpers

theorem fps_mul_nonneg {A : Type*} {F G : FPS A ℤ}
    (hF : ∀ w, 0 ≤ F.coeff w) (hG : ∀ w, 0 ≤ G.coeff w) (w : List A) :
    0 ≤ (F * G).coeff w := by
  rw [mul_coeff]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hF _) (hG _)

theorem fps_add_nonneg {A : Type*} {F G : FPS A ℤ}
    (hF : ∀ w, 0 ≤ F.coeff w) (hG : ∀ w, 0 ≤ G.coeff w) (w : List A) :
    0 ≤ (F + G).coeff w :=
  add_nonneg (hF w) (hG w)

theorem fps_single_nonneg {A : Type*} (u : List A) {c : ℤ} (hc : 0 ≤ c) (w : List A) :
    0 ≤ (FPS.single u c : FPS A ℤ).coeff w := by
  classical
  rw [FPS.single_coeff]
  split_ifs <;> [exact hc; exact le_rfl]

theorem eq_sum_single_of_isPoly {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) :
    F = ∑ w ∈ hF.toFinset, FPS.single w (F.coeff w) := by
  classical
  ext u
  rw [sum_coeff]
  simp only [FPS.single_coeff]
  by_cases hu : F.coeff u = 0
  · rw [hu, Finset.sum_eq_zero]
    intro w _
    split_ifs with h
    · subst h; exact hu
    · rfl
  · have hmem : u ∈ hF.toFinset := hF.mem_toFinset.mpr hu
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu
      simp [Ne.symm hwu]
    · intro hnot
      exact absurd hmem hnot

theorem factorization_const_eq_one_of_nonneg {A : Type*} {C : Set (List A)} (hC0 : [] ∉ C)
    {P Q : FPS A ℤ} (hP : ∀ w, 0 ≤ P.coeff w) (hQ : ∀ w, 0 ≤ Q.coeff w)
    (heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q) :
    P.coeff [] = 1 ∧ Q.coeff [] = 1 := by
  have h0 := congrArg (fun F : FPS A ℤ => F.coeff []) heq
  simp only [sub_coeff, FPS.char_coeff_not_mem hC0, one_coeff_nil, mul_coeff_nil,
    FPS.alpha_coeff_nil, zero_sub] at h0
  have hmul : P.coeff [] * Q.coeff [] = 1 := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hP1, hQ1⟩ | ⟨hP1, hQ1⟩
  · exact ⟨hP1, hQ1⟩
  · have hP0 := hP []
    have hQ0 := hQ []
    omega

theorem exists_normalized_of_integral_factorization {A : Type*} {C : Set (List A)} (hC0 : [] ∉ C)
    {P Q : FPS A ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q) :
    ∃ P' Q' : FPS A ℤ, IsFactorization C P' Q' ∧
      ((P' = P ∧ Q' = Q) ∨ (P' = -P ∧ Q' = -Q)) := by
  have h0 := congrArg (fun F : FPS A ℤ => F.coeff []) heq
  simp only [sub_coeff, FPS.char_coeff_not_mem hC0, one_coeff_nil, mul_coeff_nil,
    FPS.alpha_coeff_nil, zero_sub] at h0
  have hmul : P.coeff [] * Q.coeff [] = 1 := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hP1, hQ1⟩ | ⟨hP1, hQ1⟩
  · exact ⟨P, Q, ⟨hPp, hQp, hP1, hQ1, heq⟩, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨-P, -Q, ⟨hPp.neg, hQp.neg, ?_, ?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · simp [hP1]
    · simp [hQ1]
    · simpa [neg_mul, mul_neg, neg_neg] using heq

theorem isFactorization_of_eq_one_add {A : Type*} {C : Set (List A)}
    {P Q : FPS A ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly) (hP0 : P.coeff [] = 1) (hQ0 : Q.coeff [] = 1)
    (heq : FPS.char C = 1 + P * (FPS.alpha A - 1) * Q) :
    IsFactorization C P Q :=
  ⟨hPp, hQp, hP0, hQ0, by rw [heq, add_sub_cancel_left]⟩

theorem Factorizes.toIsFactorization {posOnly : Bool} {A : Type*} {C : Set (List A)}
    {P Q : FPS A ℤ} (h : Factorizes posOnly C P Q) : IsFactorization C P Q :=
  h.1

theorem Factorizes.toIsPosFactorization {A : Type*} {C : Set (List A)}
    {P Q : FPS A ℤ} (h : Factorizes true C P Q) : IsPosFactorization C P Q :=
  ⟨h.1, (h.2 rfl).1, (h.2 rfl).2⟩

theorem Factorizes.pos_to_signed {A : Type*} {C : Set (List A)}
    {P Q : FPS A ℤ} (h : Factorizes true C P Q) : Factorizes false C P Q :=
  ⟨h.1, fun hc => by cases hc⟩

theorem isPosFactorization_iff_factorizes_true {A : Type*} {C : Set (List A)}
    {P Q : FPS A ℤ} : IsPosFactorization C P Q ↔ Factorizes true C P Q :=
  ⟨fun h => ⟨h.toIsFactorization, fun _ => ⟨h.nonnegP, h.nonnegQ⟩⟩,
   fun h => h.toIsPosFactorization⟩

end BasicFPSHelpers

section Reversal

/-- Word-reversal involution on formal power series `FPS A ℤ`. -/
def revFPS {A : Type*} (F : FPS A ℤ) : FPS A ℤ :=
  ⟨fun w => F.coeff w.reverse⟩

@[simp]
theorem revFPS_coeff {A : Type*} (F : FPS A ℤ) (w : List A) :
    (revFPS F).coeff w = F.coeff w.reverse := rfl

@[simp]
theorem revFPS_revFPS {A : Type*} (F : FPS A ℤ) :
    revFPS (revFPS F) = F := by
  ext w
  simp

@[simp]
theorem revFPS_zero {A : Type*} : revFPS (0 : FPS A ℤ) = 0 := by
  ext w; simp

@[simp]
theorem revFPS_one {A : Type*} : revFPS (1 : FPS A ℤ) = 1 := by
  ext w
  simp [revFPS_coeff, one_coeff]

@[simp]
theorem revFPS_add {A : Type*} (F G : FPS A ℤ) :
    revFPS (F + G) = revFPS F + revFPS G := by
  ext w; simp

@[simp]
theorem revFPS_neg {A : Type*} (F : FPS A ℤ) :
    revFPS (-F) = -revFPS F := by
  ext w; simp

@[simp]
theorem revFPS_sub {A : Type*} (F G : FPS A ℤ) :
    revFPS (F - G) = revFPS F - revFPS G := by
  ext w; simp

@[simp]
theorem revFPS_alpha {A : Type*} :
    revFPS (FPS.alpha A : FPS A ℤ) = FPS.alpha A := by
  ext w
  simp [revFPS_coeff, FPS.alpha_coeff]

@[simp]
theorem revFPS_char {A : Type*} (L : Set (List A)) :
    revFPS (FPS.char L : FPS A ℤ) = FPS.char (List.reverse '' L) := by
  classical
  ext w
  rw [revFPS_coeff, FPS.char_coeff, FPS.char_coeff]
  have hmem : w.reverse ∈ L ↔ w ∈ List.reverse '' L := by
    constructor
    · intro h
      exact ⟨w.reverse, h, List.reverse_reverse w⟩
    · rintro ⟨u, hu, hrev⟩
      rw [← hrev, List.reverse_reverse]
      exact hu
  simp [hmem]

@[simp]
theorem revFPS_single {A : Type*} (u : List A) (c : ℤ) :
    revFPS (FPS.single u c : FPS A ℤ) = FPS.single u.reverse c := by
  classical
  ext w
  simp only [revFPS_coeff, FPS.single_coeff]
  have heq : w.reverse = u ↔ w = u.reverse := by
    constructor
    · intro h; rw [← h, List.reverse_reverse]
    · intro h; rw [h, List.reverse_reverse]
  simp [heq]

theorem revFPS_mul {A : Type*} (F G : FPS A ℤ) :
    revFPS (F * G) = revFPS G * revFPS F := by
  ext w
  rw [revFPS_coeff, mul_coeff, mul_coeff]
  refine Finset.sum_bij
    (fun i _ => ⟨w.length - i.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => by
      have hv := congrArg Fin.val h
      dsimp at hv
      have h1 : i₁.val ≤ w.length := by have := Nat.lt_succ_iff.mp i₁.isLt; simpa using this
      have h2 : i₂.val ≤ w.length := by have := Nat.lt_succ_iff.mp i₂.isLt; simpa using this
      ext
      omega)
    (fun j _ => by
      have hj : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
      refine ⟨⟨w.length - j.val, by simp⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp
      omega)
    (fun i _ => by
      have hi : i.val ≤ w.length := by have := Nat.lt_succ_iff.mp i.isLt; simpa using this
      set k : ℕ := i.val
      have h1 : w.reverse = (w.drop (w.length - k)).reverse ++ (w.take (w.length - k)).reverse := by
        rw [← List.reverse_append, List.take_append_drop]
      have hlen : (w.drop (w.length - k)).reverse.length = k := by
        simp only [List.length_reverse, List.length_drop]
        omega
      have htake_rev : w.reverse.take k = (w.drop (w.length - k)).reverse := by
        calc
          w.reverse.take k
              = ((w.drop (w.length - k)).reverse ++ (w.take (w.length - k)).reverse).take
                  (w.drop (w.length - k)).reverse.length := by rw [h1, hlen]
          _ = (w.drop (w.length - k)).reverse := List.take_left
      have hdrop_rev : w.reverse.drop k = (w.take (w.length - k)).reverse := by
        calc
          w.reverse.drop k
              = ((w.drop (w.length - k)).reverse ++ (w.take (w.length - k)).reverse).drop
                  (w.drop (w.length - k)).reverse.length := by rw [h1, hlen]
          _ = (w.take (w.length - k)).reverse := List.drop_left
      dsimp only [k] at htake_rev hdrop_rev ⊢
      rw [htake_rev, hdrop_rev, revFPS_coeff, revFPS_coeff, mul_comm])

theorem revFPS_isPoly {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly) :
    (revFPS F).IsPoly := by
  have hsub : wsSupport (revFPS F).coeff ⊆ List.reverse '' wsSupport F.coeff := by
    intro w hw
    exact ⟨w.reverse, hw, List.reverse_reverse w⟩
  exact (hF.image List.reverse).subset hsub

theorem revFPS_isPoly_iff {A : Type*} (F : FPS A ℤ) :
    (revFPS F).IsPoly ↔ F.IsPoly :=
  ⟨fun h => by rw [← revFPS_revFPS F]; exact revFPS_isPoly h, revFPS_isPoly⟩

theorem isCode_reverse {A : Type*} {C : Set (List A)} (hC : IsCode C) :
    IsCode (List.reverse '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hC.ne_nil hx
  · intro ws₁ ws₂ h₁ h₂ hflat
    have hex : ∀ ws : List (List A), (∀ z ∈ ws, z ∈ List.reverse '' C) →
        ∃ ws' : List (List A), (∀ x ∈ ws', x ∈ C) ∧ ws'.map List.reverse = ws := by
      intro ws hws
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons z zs ih =>
        obtain ⟨x, hx, rfl⟩ := hws z (by simp)
        obtain ⟨zs', hzs', hmap⟩ := ih (fun w hw => hws w (by simp [hw]))
        refine ⟨x :: zs', fun w hw => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hx
        · exact hzs' w hw
    obtain ⟨ws₁', h₁', rfl⟩ := hex ws₁ h₁
    obtain ⟨ws₂', h₂', rfl⟩ := hex ws₂ h₂
    have hlist : ws₁'.reverse = ws₂'.reverse := by
      have h1 : (ws₁'.reverse).flatten = (ws₂'.reverse).flatten := by
        simpa [List.reverse_flatten] using congrArg List.reverse hflat
      exact hC.unique
        (fun x hx => h₁' x (List.mem_reverse.mp hx))
        (fun y hy => h₂' y (List.mem_reverse.mp hy))
        h1
    rw [List.reverse_injective hlist]

theorem isCode_reverse_iff {A : Type*} {C : Set (List A)} :
    IsCode (List.reverse '' C) ↔ IsCode C :=
  ⟨fun h => by
    have himg : List.reverse '' (List.reverse '' C) = C := by
      ext w; simp [Set.mem_image]
    rw [← himg]
    exact isCode_reverse h,
   isCode_reverse⟩

theorem isMaximalCode_reverse {A : Type*} {C : Set (List A)} (hC : IsMaximalCode C) :
    IsMaximalCode (List.reverse '' C) := by
  refine ⟨isCode_reverse hC.isCode, ?_⟩
  intro C' hC' hsub
  have hrev_code : IsCode (List.reverse '' C') := isCode_reverse hC'
  have hC_sub : C ⊆ List.reverse '' C' := by
    intro x hx
    exact ⟨x.reverse, hsub ⟨x, hx, rfl⟩, List.reverse_reverse x⟩
  have heq : List.reverse '' C' = C := hC.2 (List.reverse '' C') hrev_code hC_sub
  ext w
  constructor
  · intro hw
    have hw_rev : w.reverse ∈ List.reverse '' C' := ⟨w, hw, rfl⟩
    rw [heq] at hw_rev
    exact ⟨w.reverse, hw_rev, List.reverse_reverse w⟩
  · rintro ⟨x, hx, rfl⟩
    exact hsub ⟨x, hx, rfl⟩

theorem isMaximalCode_reverse_iff {A : Type*} {C : Set (List A)} :
    IsMaximalCode (List.reverse '' C) ↔ IsMaximalCode C :=
  ⟨fun h => by
    have himg : List.reverse '' (List.reverse '' C) = C := by
      ext w; simp [Set.mem_image]
    rw [← himg]
    exact isMaximalCode_reverse h,
   isMaximalCode_reverse⟩

theorem isPrefixCode_reverse_iff_isSuffixCode {A : Type*} {C : Set (List A)} :
    IsPrefixCode (List.reverse '' C) ↔ IsSuffixCode C := by
  constructor
  · rintro ⟨hne, hpref⟩
    refine ⟨fun x hx => ?_, fun x hx y hy hsuf => ?_⟩
    · simpa using hne x.reverse ⟨x, hx, rfl⟩
    · have hpr : x.reverse <+: y.reverse := by
        rcases hsuf with ⟨p, hp⟩
        refine ⟨p.reverse, ?_⟩
        have := congrArg List.reverse hp
        simpa using this
      exact List.reverse_injective (hpref x.reverse ⟨x, hx, rfl⟩ y.reverse ⟨y, hy, rfl⟩ hpr)
  · rintro ⟨hne, hsuf⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hne x hx
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hpref
      have hs : x <:+ y := by
        rcases hpref with ⟨s, hs⟩
        refine ⟨s.reverse, ?_⟩
        have := congrArg List.reverse hs
        simpa using this
      rw [hsuf x hx y hy hs]

theorem isSuffixCode_reverse_iff_isPrefixCode {A : Type*} {C : Set (List A)} :
    IsSuffixCode (List.reverse '' C) ↔ IsPrefixCode C := by
  have himg : List.reverse '' (List.reverse '' C) = C := by
    ext w; simp [Set.mem_image]
  conv_rhs => rw [← himg]
  exact isPrefixCode_reverse_iff_isSuffixCode.symm

theorem isFactorization_reverse_iff {A : Type*} {C : Set (List A)} {P Q : FPS A ℤ} :
    IsFactorization (List.reverse '' C) (revFPS Q) (revFPS P) ↔ IsFactorization C P Q := by
  constructor
  · intro h
    refine ⟨(revFPS_isPoly_iff P).mp h.polyQ, (revFPS_isPoly_iff Q).mp h.polyP,
      by simpa using h.nilQ, by simpa using h.nilP, ?_⟩
    have h1 := congrArg revFPS h.eq
    rw [revFPS_sub, revFPS_char, revFPS_one, revFPS_mul, revFPS_mul,
      revFPS_sub, revFPS_alpha, revFPS_one, revFPS_revFPS, revFPS_revFPS] at h1
    have himg : List.reverse '' (List.reverse '' C) = C := by ext w; simp [Set.mem_image]
    rw [himg, ← mul_assoc] at h1
    exact h1
  · intro h
    refine ⟨revFPS_isPoly h.polyQ, revFPS_isPoly h.polyP,
      by simpa using h.nilQ, by simpa using h.nilP, ?_⟩
    have h1 := congrArg revFPS h.eq
    rw [revFPS_sub, revFPS_char, revFPS_one, revFPS_mul, revFPS_mul,
      revFPS_sub, revFPS_alpha, revFPS_one, ← mul_assoc] at h1
    exact h1

theorem isPosFactorization_reverse_iff {A : Type*} {C : Set (List A)} {P Q : FPS A ℤ} :
    IsPosFactorization (List.reverse '' C) (revFPS Q) (revFPS P) ↔ IsPosFactorization C P Q := by
  constructor
  · intro h
    refine ⟨isFactorization_reverse_iff.mp h.toIsFactorization,
      fun w => by simpa using h.nonnegQ w.reverse,
      fun w => by simpa using h.nonnegP w.reverse⟩
  · intro h
    refine ⟨isFactorization_reverse_iff.mpr h.toIsFactorization,
      fun w => h.nonnegQ w.reverse,
      fun w => h.nonnegP w.reverse⟩

theorem factorizes_reverse_iff {posOnly : Bool} {A : Type*} {C : Set (List A)} {P Q : FPS A ℤ} :
    Factorizes posOnly (List.reverse '' C) (revFPS Q) (revFPS P) ↔ Factorizes posOnly C P Q := by
  constructor
  · rintro ⟨hf, hpos⟩
    refine ⟨isFactorization_reverse_iff.mp hf, fun hp => ?_⟩
    obtain ⟨hQ, hP⟩ := hpos hp
    exact ⟨fun w => by simpa using hP w.reverse, fun w => by simpa using hQ w.reverse⟩
  · rintro ⟨hf, hpos⟩
    refine ⟨isFactorization_reverse_iff.mpr hf, fun hp => ?_⟩
    obtain ⟨hP, hQ⟩ := hpos hp
    exact ⟨fun w => hQ w.reverse, fun w => hP w.reverse⟩

end Reversal

section Augmentation

/-- Augmentation (sum of coefficients) of a polynomial `F : FPS A ℤ` (`0` if not `IsPoly`). -/
noncomputable def aug {A : Type*} (F : FPS A ℤ) : ℤ :=
  open Classical in
  if hF : F.IsPoly then ∑ w ∈ hF.toFinset, F.coeff w else 0

theorem aug_eq_sum_of_subset {A : Type*} {F : FPS A ℤ} (hF : F.IsPoly)
    {s : Finset (List A)} (hs : hF.toFinset ⊆ s) :
    aug F = ∑ w ∈ s, F.coeff w := by
  classical
  rw [aug, dite_eq_left hF]
  refine Finset.sum_subset hs fun w _ hw => ?_
  by_contra hne
  exact hw (hF.mem_toFinset.mpr hne)

@[simp]
theorem aug_zero {A : Type*} : aug (0 : FPS A ℤ) = 0 := by
  classical
  rw [aug, dite_eq_left FPS.isPoly_zero]
  simp

@[simp]
theorem aug_single {A : Type*} (w : List A) (c : ℤ) :
    aug (FPS.single w c : FPS A ℤ) = c := by
  classical
  rw [aug_eq_sum_of_subset (FPS.isPoly_single w c) (s := {w}) (fun u hu => by
    rw [Finset.mem_singleton]
    by_contra hne
    exact (FPS.isPoly_single w c).mem_toFinset.mp hu (FPS.single_coeff_of_ne hne c))]
  simp

@[simp]
theorem aug_one {A : Type*} : aug (1 : FPS A ℤ) = 1 := by
  rw [← FPS.single_nil_one, aug_single]

theorem aug_add {A : Type*} {F G : FPS A ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    aug (F + G) = aug F + aug G := by
  classical
  let s := hF.toFinset ∪ hG.toFinset
  have hFG : (F + G).IsPoly := hF.add hG
  have hsFG : hFG.toFinset ⊆ s := fun w hw => by
    have := wsSupport_wsAdd_subset F.coeff G.coeff (hFG.mem_toFinset.mp hw)
    rcases this with hwF | hwG
    · exact Finset.mem_union_left _ (hF.mem_toFinset.mpr hwF)
    · exact Finset.mem_union_right _ (hG.mem_toFinset.mpr hwG)
  rw [aug_eq_sum_of_subset hFG hsFG,
    aug_eq_sum_of_subset hF Finset.subset_union_left,
    aug_eq_sum_of_subset hG Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  rfl

@[simp]
theorem aug_neg {A : Type*} (F : FPS A ℤ) : aug (-F) = -aug F := by
  classical
  by_cases hF : F.IsPoly
  · have hneg : (-F).IsPoly := hF.neg
    rw [aug_eq_sum_of_subset hneg (s := hF.toFinset) (fun w hw =>
      hF.mem_toFinset.mpr (by simpa using hneg.mem_toFinset.mp hw)),
      aug_eq_sum_of_subset hF Finset.Subset.rfl]
    simp [Finset.sum_neg_distrib]
  · have hneg : ¬ (-F).IsPoly := fun h => hF (by simpa using h.neg)
    rw [aug, dite_eq_right hneg, aug, dite_eq_right hF, neg_zero]

theorem aug_sub {A : Type*} {F G : FPS A ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    aug (F - G) = aug F - aug G := by
  rw [sub_eq_add_neg, aug_add hF hG.neg, aug_neg, sub_eq_add_neg]

theorem aug_sum {A ι : Type*} (s : Finset ι) {f : ι → FPS A ℤ}
    (hf : ∀ i ∈ s, (f i).IsPoly) :
    aug (∑ i ∈ s, f i) = ∑ i ∈ s, aug (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      aug_add (hf i (Finset.mem_insert_self i s))
        (FPS.isPoly_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem aug_mul {A : Type*} {F G : FPS A ℤ} (hF : F.IsPoly) (hG : G.IsPoly) :
    aug (F * G) = aug F * aug G := by
  classical
  conv_lhs => rw [eq_sum_single_of_isPoly hF, eq_sum_single_of_isPoly hG]
  rw [Finset.sum_mul]
  rw [aug_sum _ (fun u _ => (FPS.isPoly_single u _).mul
    (FPS.isPoly_sum _ fun v _ => FPS.isPoly_single v _))]
  have hrow : ∀ u ∈ hF.toFinset,
      aug (FPS.single u (F.coeff u) * ∑ v ∈ hG.toFinset, FPS.single v (G.coeff v)) =
        F.coeff u * aug G := by
    intro u _
    rw [Finset.mul_sum, aug_sum _ (fun v _ => (FPS.isPoly_single u _).mul (FPS.isPoly_single v _))]
    have hterm : ∀ v ∈ hG.toFinset,
        aug (FPS.single u (F.coeff u) * FPS.single v (G.coeff v)) = F.coeff u * G.coeff v := by
      intro v _
      rw [FPS.single_mul_single, aug_single]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, aug_eq_sum_of_subset hG Finset.Subset.rfl]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, aug_eq_sum_of_subset hF Finset.Subset.rfl]

theorem aug_char {A : Type*} {C : Set (List A)} (hC : C.Finite) :
    aug (FPS.char C : FPS A ℤ) = C.ncard := by
  classical
  have hpoly : (FPS.char C : FPS A ℤ).IsPoly := FPS.isPoly_char_of_finite hC
  have hsub : hpoly.toFinset ⊆ hC.toFinset := by
    intro w hw
    have hne : (FPS.char C : FPS A ℤ).coeff w ≠ 0 := hpoly.mem_toFinset.mp hw
    by_contra hnot
    exact hne (FPS.char_coeff_not_mem (hC.mem_toFinset.not.mp hnot))
  rw [aug_eq_sum_of_subset hpoly hsub]
  have hsum : ∑ w ∈ hC.toFinset, (FPS.char C : FPS A ℤ).coeff w = ∑ _w ∈ hC.toFinset, (1 : ℤ) :=
    Finset.sum_congr rfl fun w hw => FPS.char_coeff_mem (hC.mem_toFinset.mp hw)
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card C hC]

theorem aug_alpha {A : Type*} [Fintype A] :
    aug (FPS.alpha A : FPS A ℤ) = Fintype.card A := by
  classical
  let s : Finset (List A) := (Finset.univ : Finset A).image (fun a => [a])
  have hpoly : (FPS.alpha A : FPS A ℤ).IsPoly := FPS.isPoly_alpha
  have hsub : hpoly.toFinset ⊆ s := by
    intro w hw
    have hne : (FPS.alpha A : FPS A ℤ).coeff w ≠ 0 := hpoly.mem_toFinset.mp hw
    rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp at hne
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    · simp at hne
  rw [aug_eq_sum_of_subset hpoly hsub]
  have hsum : ∑ w ∈ s, (FPS.alpha A : FPS A ℤ).coeff w = ∑ _w ∈ s, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
    exact FPS.alpha_coeff_singleton a
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinj : Function.Injective (fun a : A => [a]) := fun _ _ h => (List.cons.inj h).1
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]

end Augmentation

section WordLiftAndLiftPoly

@[simp]
theorem wordLift_nil {T A : Type*} (φ : T → List A) : wordLift φ [] = [] := rfl

@[simp]
theorem wordLift_cons {T A : Type*} (φ : T → List A) (t : T) (ws : List T) :
    wordLift φ (t :: ws) = φ t ++ wordLift φ ws := rfl

@[simp]
theorem wordLift_singleton {T A : Type*} (φ : T → List A) (t : T) :
    wordLift φ [t] = φ t := by
  simp [wordLift]

theorem wordLift_append {T A : Type*} (φ : T → List A) (u v : List T) :
    wordLift φ (u ++ v) = wordLift φ u ++ wordLift φ v := by
  simp [wordLift]

theorem wordLift_eq_nil_iff {T A : Type*} {φ : T → List A} (hφ_ne : ∀ t, φ t ≠ [])
    {ws : List T} : wordLift φ ws = [] ↔ ws = [] := by
  cases ws with
  | nil => simp
  | cons t ts =>
    simp [wordLift_cons, List.append_eq_nil_iff, hφ_ne t]

theorem wordLift_injective {T A : Type*} {φ : T → List A}
    (hφ : Function.Injective φ) (hY : IsCode (Set.range φ)) :
    Function.Injective (wordLift φ) := by
  intro ws₁ ws₂ heq
  have h1 : ∀ x ∈ ws₁.map φ, x ∈ Set.range φ := fun x hx => by
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact Set.mem_range_self t
  have h2 : ∀ x ∈ ws₂.map φ, x ∈ Set.range φ := fun x hx => by
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact Set.mem_range_self t
  have hmap : ws₁.map φ = ws₂.map φ := hY.unique h1 h2 heq
  exact List.map_injective_iff.mpr hφ hmap

theorem liftPoly_eq_sum_of_subset {T A : Type*} (φ : T → List A) {F : FPS T ℤ}
    (hF : F.IsPoly) {s : Finset (List T)} (hs : hF.toFinset ⊆ s) :
    liftPoly φ F = ∑ ws ∈ s, FPS.single (wordLift φ ws) (F.coeff ws) := by
  classical
  rw [liftPoly, dite_eq_left hF]
  exact Finset.sum_subset (M := FPS A ℤ) hs fun ws _ hnot => by
    have h0 : F.coeff ws = 0 := by
      by_contra hne
      exact hnot (hF.mem_toFinset.mpr hne)
    rw [h0, FPS.single_zero]

theorem liftPoly_isPoly {T A : Type*} (φ : T → List A) (F : FPS T ℤ) :
    (liftPoly φ F).IsPoly := by
  classical
  rw [liftPoly]
  split_ifs with hF
  · exact FPS.isPoly_sum _ fun _ _ => FPS.isPoly_single _ _
  · exact FPS.isPoly_zero

@[simp]
theorem liftPoly_zero {T A : Type*} (φ : T → List A) :
    liftPoly φ (0 : FPS T ℤ) = 0 := by
  classical
  rw [liftPoly, dite_eq_left FPS.isPoly_zero]
  simp

@[simp]
theorem liftPoly_single {T A : Type*} (φ : T → List A) (ws : List T) (c : ℤ) :
    liftPoly φ (FPS.single ws c : FPS T ℤ) = FPS.single (wordLift φ ws) c := by
  classical
  rw [liftPoly_eq_sum_of_subset φ (FPS.isPoly_single ws c) (s := {ws}) (fun u hu => by
    rw [Finset.mem_singleton]
    by_contra hne
    exact (FPS.isPoly_single ws c).mem_toFinset.mp hu (FPS.single_coeff_of_ne hne c))]
  simp

@[simp]
theorem liftPoly_one {T A : Type*} (φ : T → List A) :
    liftPoly φ (1 : FPS T ℤ) = 1 := by
  rw [← FPS.single_nil_one, liftPoly_single, wordLift_nil, FPS.single_nil_one]

theorem liftPoly_add {T A : Type*} (φ : T → List A) {F G : FPS T ℤ}
    (hF : F.IsPoly) (hG : G.IsPoly) :
    liftPoly φ (F + G) = liftPoly φ F + liftPoly φ G := by
  classical
  let s := hF.toFinset ∪ hG.toFinset
  have hFG : (F + G).IsPoly := hF.add hG
  have hsFG : hFG.toFinset ⊆ s := fun w hw => by
    rcases wsSupport_wsAdd_subset F.coeff G.coeff (hFG.mem_toFinset.mp hw) with h | h
    · exact Finset.mem_union_left _ (hF.mem_toFinset.mpr h)
    · exact Finset.mem_union_right _ (hG.mem_toFinset.mpr h)
  rw [liftPoly_eq_sum_of_subset φ hFG hsFG,
    liftPoly_eq_sum_of_subset φ hF Finset.subset_union_left,
    liftPoly_eq_sum_of_subset φ hG Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ws _ => ?_
  rw [add_coeff, FPS.single_add]

@[simp]
theorem liftPoly_neg {T A : Type*} (φ : T → List A) (F : FPS T ℤ) :
    liftPoly φ (-F) = -liftPoly φ F := by
  classical
  by_cases hF : F.IsPoly
  · have hneg : (-F).IsPoly := hF.neg
    rw [liftPoly_eq_sum_of_subset φ hneg (s := hF.toFinset) (fun w hw =>
      hF.mem_toFinset.mpr (by simpa using hneg.mem_toFinset.mp hw)),
      liftPoly_eq_sum_of_subset φ hF Finset.Subset.rfl,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ws _ => ?_
    ext u
    by_cases hu : u = wordLift φ ws <;> simp [FPS.single_coeff, hu]
  · have hneg : ¬ (-F).IsPoly := fun h => hF (by simpa using h.neg)
    rw [liftPoly, dite_eq_right hneg, liftPoly, dite_eq_right hF, neg_zero]

theorem liftPoly_sub {T A : Type*} (φ : T → List A) {F G : FPS T ℤ}
    (hF : F.IsPoly) (hG : G.IsPoly) :
    liftPoly φ (F - G) = liftPoly φ F - liftPoly φ G := by
  rw [sub_eq_add_neg, liftPoly_add φ hF hG.neg, liftPoly_neg, sub_eq_add_neg]

theorem liftPoly_sum {T A ι : Type*} (φ : T → List A) (s : Finset ι) {f : ι → FPS T ℤ}
    (hf : ∀ i ∈ s, (f i).IsPoly) :
    liftPoly φ (∑ i ∈ s, f i) = ∑ i ∈ s, liftPoly φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      liftPoly_add φ (hf i (Finset.mem_insert_self i s))
        (FPS.isPoly_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem liftPoly_mul {T A : Type*} (φ : T → List A) {F G : FPS T ℤ}
    (hF : F.IsPoly) (hG : G.IsPoly) :
    liftPoly φ (F * G) = liftPoly φ F * liftPoly φ G := by
  classical
  conv_lhs => rw [eq_sum_single_of_isPoly hF, eq_sum_single_of_isPoly hG]
  rw [Finset.sum_mul, liftPoly_sum φ _ (fun u _ => (FPS.isPoly_single u _).mul
    (FPS.isPoly_sum _ fun v _ => FPS.isPoly_single v _))]
  have hrow : ∀ u ∈ hF.toFinset,
      liftPoly φ (FPS.single u (F.coeff u) * ∑ v ∈ hG.toFinset, FPS.single v (G.coeff v)) =
        FPS.single (wordLift φ u) (F.coeff u) * liftPoly φ G := by
    intro u _
    rw [Finset.mul_sum, liftPoly_sum φ _ (fun v _ => (FPS.isPoly_single u _).mul (FPS.isPoly_single v _))]
    have hterm : ∀ v ∈ hG.toFinset,
        liftPoly φ (FPS.single u (F.coeff u) * FPS.single v (G.coeff v)) =
          FPS.single (wordLift φ u) (F.coeff u) * FPS.single (wordLift φ v) (G.coeff v) := by
      intro v _
      rw [FPS.single_mul_single, liftPoly_single, wordLift_append, FPS.single_mul_single]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← liftPoly_eq_sum_of_subset φ hG Finset.Subset.rfl]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul,
    ← liftPoly_eq_sum_of_subset φ hF Finset.Subset.rfl]

theorem liftPoly_char {T A : Type*} (φ : T → List A) {X : Set (List T)}
    (hX : X.Finite) (hinj : Function.Injective (wordLift φ)) :
    liftPoly φ (FPS.char X : FPS T ℤ) = FPS.char (wordLift φ '' X) := by
  classical
  have hpoly : (FPS.char X : FPS T ℤ).IsPoly := FPS.isPoly_char_of_finite hX
  have hsub : hpoly.toFinset ⊆ hX.toFinset := fun ws hws => by
    have hne : (FPS.char X : FPS T ℤ).coeff ws ≠ 0 := hpoly.mem_toFinset.mp hws
    by_contra hnot
    exact hne (FPS.char_coeff_not_mem (hX.mem_toFinset.not.mp hnot))
  rw [liftPoly_eq_sum_of_subset φ hpoly hsub]
  ext u
  rw [sum_coeff, FPS.char_coeff]
  by_cases hu : u ∈ wordLift φ '' X
  · rcases hu with ⟨ws₀, hws₀, rfl⟩
    rw [ite_eq_left ⟨ws₀, hws₀, rfl⟩]
    have hmem : ws₀ ∈ hX.toFinset := hX.mem_toFinset.mpr hws₀
    rw [Finset.sum_eq_single ws₀]
    · simp [FPS.char_coeff_mem hws₀]
    · intro ws _ hne
      have hne' : wordLift φ ws₀ ≠ wordLift φ ws := fun h => hne (hinj h).symm
      rw [FPS.single_coeff_of_ne hne']
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right hu, Finset.sum_eq_zero]
    intro ws hws
    have hne : u ≠ wordLift φ ws := fun heq => hu ⟨ws, hX.mem_toFinset.mp hws, heq.symm⟩
    rw [FPS.single_coeff_of_ne hne]

theorem liftPoly_alpha {T A : Type*} [Fintype T] {φ : T → List A} (hφ : Function.Injective φ) :
    liftPoly φ (FPS.alpha T : FPS T ℤ) = FPS.char (Set.range φ) := by
  classical
  let s : Finset (List T) := (Finset.univ : Finset T).image (fun t => [t])
  have hpoly : (FPS.alpha T : FPS T ℤ).IsPoly := FPS.isPoly_alpha
  have hsub : hpoly.toFinset ⊆ s := fun ws hws => by
    have hne : (FPS.alpha T : FPS T ℤ).coeff ws ≠ 0 := hpoly.mem_toFinset.mp hws
    rcases ws with _ | ⟨t, _ | ⟨t', u⟩⟩
    · simp at hne
    · exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
    · simp at hne
  rw [liftPoly_eq_sum_of_subset φ hpoly hsub]
  ext u
  rw [sum_coeff, FPS.char_coeff]
  by_cases hu : u ∈ Set.range φ
  · rcases hu with ⟨t₀, rfl⟩
    rw [ite_eq_left (Set.mem_range_self t₀)]
    have hmem : [t₀] ∈ s := Finset.mem_image.mpr ⟨t₀, Finset.mem_univ t₀, rfl⟩
    rw [Finset.sum_eq_single [t₀]]
    · simp
    · intro ws hws hne
      rcases Finset.mem_image.mp hws with ⟨t, _, rfl⟩
      have ht : t ≠ t₀ := fun h => hne (by subst h; rfl)
      have hne' : φ t₀ ≠ φ t := fun h => ht (hφ h).symm
      rw [wordLift_singleton, FPS.single_coeff_of_ne hne']
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right hu, Finset.sum_eq_zero]
    intro ws hws
    rcases Finset.mem_image.mp hws with ⟨t, _, rfl⟩
    have hne : φ t ≠ u := fun h => hu ⟨t, h⟩
    rw [wordLift_singleton, FPS.single_coeff_of_ne hne.symm]

theorem liftPoly_nonneg {T A : Type*} (φ : T → List A) {F : FPS T ℤ}
    (hFnn : ∀ ws, 0 ≤ F.coeff ws) (w : List A) :
    0 ≤ (liftPoly φ F).coeff w := by
  classical
  rw [liftPoly]
  split_ifs with hF
  · rw [sum_coeff]
    exact Finset.sum_nonneg fun ws _ => fps_single_nonneg (wordLift φ ws) (hFnn ws) w
  · simp

theorem liftPoly_nil {T A : Type*} {φ : T → List A} (hφ_ne : ∀ t, φ t ≠ [])
    {F : FPS T ℤ} (hF : F.IsPoly) :
    (liftPoly φ F).coeff [] = F.coeff [] := by
  classical
  rw [liftPoly, dite_eq_left hF, sum_coeff]
  by_cases h0 : F.coeff [] = 0
  · rw [h0, Finset.sum_eq_zero]
    intro ws hws
    have hne : ws ≠ [] := fun h => by
      subst h
      exact hF.mem_toFinset.mp hws h0
    have hwl : ([] : List A) ≠ wordLift φ ws := fun h =>
      hne ((wordLift_eq_nil_iff hφ_ne).mp h.symm)
    rw [FPS.single_coeff_of_ne hwl]
  · have hmem : ([] : List T) ∈ hF.toFinset := hF.mem_toFinset.mpr h0
    rw [Finset.sum_eq_single []]
    · simp
    · intro ws _ hne
      have hwl : ([] : List A) ≠ wordLift φ ws := fun h =>
        hne ((wordLift_eq_nil_iff hφ_ne).mp h.symm)
      rw [FPS.single_coeff_of_ne hwl]
    · intro hnot
      exact absurd hmem hnot

end WordLiftAndLiftPoly

section CodeStructuralLemmas

/-- Direct Reutenauer converse certification: if `P, Q` are polynomials with `P [] * Q [] = 1`
(or `IsPosFactorization`/`IsFactorization`) and `FPS.char C - 1 = P * (FPS.alpha A - 1) * Q`
with `[] ∉ C`, then `C` is a finite maximal code. -/
theorem char_maximalCode_of_factorization {A : Type*} [Fintype A] {C : Set (List A)}
    (hC0 : [] ∉ C) {P Q : FPS A ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q) :
    C.Finite ∧ IsMaximalCode C ∧ P.coeff [] * Q.coeff [] = 1 := by
  have heq_ws : wsSub (wsChar C : WordSeries A ℤ) wsOne =
      wsMul P.coeff (wsMul (wsSub (wsAlpha A) wsOne) Q.coeff) := by
    have hcoeff := congrArg FPS.coeff heq
    change wsSub (wsChar C) wsOne =
      wsMul (wsMul P.coeff (wsSub (wsAlpha A) wsOne)) Q.coeff at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  exact reutenauer_converse_char hC0 hPp hQp heq_ws

theorem char_maximalCode_of_posFactorization {A : Type*} [Fintype A] {C : Set (List A)}
    (hC0 : [] ∉ C) {P Q : FPS A ℤ} (hPQ : IsPosFactorization C P Q) :
    C.Finite ∧ IsMaximalCode C := by
  obtain ⟨hfin, hmax, _⟩ :=
    char_maximalCode_of_factorization hC0 hPQ.polyP hPQ.polyQ hPQ.eq
  exact ⟨hfin, hmax⟩

theorem char_maximalCode_of_zeroOne {A : Type*} [Fintype A] {C : Set (List A)}
    (hC0 : [] ∉ C) {P Q : FPS A ℤ} (hPp : P.IsPoly) (hQp : Q.IsPoly)
    (h01 : ∀ w, (1 + P * (FPS.alpha A - 1) * Q).coeff w = (FPS.char C : FPS A ℤ).coeff w) :
    C.Finite ∧ IsMaximalCode C := by
  have heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * Q := by
    ext w
    rw [sub_coeff, one_coeff, ← h01 w]
    by_cases hw : w = [] <;> simp [hw]
  obtain ⟨hfin, hmax, _⟩ := char_maximalCode_of_factorization hC0 hPp hQp heq
  exact ⟨hfin, hmax⟩

/-- Every finite maximal code over `A` forces `A` to be finite (any unused letter `a` could be
adjoined as `[a]` to form a strictly larger code). -/
theorem finite_alphabet_of_finite_isMaximalCode {A : Type*} {C : Set (List A)}
    (hfin : C.Finite) (hmax : IsMaximalCode C) : Finite A := by
  have hcover : (Set.univ : Set A) ⊆ ⋃ w ∈ C, {a : A | a ∈ w} := by
    intro a _
    by_contra hmiss
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hmiss
    have ha_not_C : ([a] : List A) ∉ C := fun hmem => hmiss [a] hmem (by simp)
    have hcode_ins : IsCode (insert [a] C) := by
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | hxC
        · simp
        · exact hmax.isCode.ne_nil hxC
      · intro ws₁ ws₂ h₁ h₂ hflat
        have hmain : ∀ ws₁ ws₂ : List (List A),
            (∀ x ∈ ws₁, x ∈ insert [a] C) → (∀ x ∈ ws₂, x ∈ insert [a] C) →
            ws₁.flatten = ws₂.flatten → ws₁ = ws₂ := by
          intro ws₁
          induction hn : ws₁.length using Nat.strong_induction_on generalizing ws₁ with
          | _ n ih =>
            subst hn
            intro ws₂ h₁ h₂ hflat
            by_cases ha₁ : [a] ∈ ws₁
            · have hsplit₁ : ∃ p₁ s₁ : List (List A),
                  ws₁ = p₁ ++ [a] :: s₁ ∧ [a] ∉ p₁ := by
                clear ih h₂ hflat
                induction ws₁ with
                | nil => simp at ha₁
                | cons x xs ihx =>
                  by_cases hxa : x = [a]
                  · subst hxa
                    exact ⟨[], xs, rfl, by simp⟩
                  · have hxs : [a] ∈ xs := (List.mem_cons.mp ha₁).resolve_left (Ne.symm hxa)
                    obtain ⟨p, s, rfl, hp⟩ := ihx (fun y hy => h₁ y (by simp [hy])) hxs
                    exact ⟨x :: p, s, rfl, by simp [Ne.symm hxa, hp]⟩
              rcases hsplit₁ with ⟨p₁, s₁, rfl, hp₁⟩
              have ha_flat : a ∈ (p₁ ++ [a] :: s₁).flatten := by simp
              rw [hflat] at ha_flat
              have ha₂ : [a] ∈ ws₂ := by
                by_contra hnot
                rcases List.mem_flatten.mp ha_flat with ⟨x, hx, hax⟩
                have hxC : x ∈ C :=
                  (Set.mem_insert_iff.mp (h₂ x hx)).resolve_left (fun h => hnot (h ▸ hx))
                exact hmiss x hxC hax
              have hsplit₂ : ∃ p₂ s₂ : List (List A),
                  ws₂ = p₂ ++ [a] :: s₂ ∧ [a] ∉ p₂ := by
                clear ih h₁ hflat ha₁ ha_flat
                induction ws₂ with
                | nil => simp at ha₂
                | cons x xs ihx =>
                  by_cases hxa : x = [a]
                  · subst hxa
                    exact ⟨[], xs, rfl, by simp⟩
                  · have hxs : [a] ∈ xs := (List.mem_cons.mp ha₂).resolve_left (Ne.symm hxa)
                    obtain ⟨p, s, rfl, hp⟩ := ihx (fun y hy => h₂ y (by simp [hy])) hxs
                    exact ⟨x :: p, s, rfl, by simp [Ne.symm hxa, hp]⟩
              rcases hsplit₂ with ⟨p₂, s₂, rfl, hp₂⟩
              have hp₁_not : a ∉ p₁.flatten := by
                intro hmem
                rcases List.mem_flatten.mp hmem with ⟨x, hx, hax⟩
                have hxC : x ∈ C :=
                  (Set.mem_insert_iff.mp (h₁ x (by simp [hx]))).resolve_left (fun h => hp₁ (h ▸ hx))
                exact hmiss x hxC hax
              have hp₂_not : a ∉ p₂.flatten := by
                intro hmem
                rcases List.mem_flatten.mp hmem with ⟨x, hx, hax⟩
                have hxC : x ∈ C :=
                  (Set.mem_insert_iff.mp (h₂ x (by simp [hx]))).resolve_left (fun h => hp₂ (h ▸ hx))
                exact hmiss x hxC hax
              have hflat' : p₁.flatten ++ [a] ++ s₁.flatten =
                  p₂.flatten ++ [a] ++ s₂.flatten := by
                simpa [List.flatten_append, List.flatten_cons, List.append_assoc] using hflat
              have hp_len : p₁.flatten.length = p₂.flatten.length := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have h1 : (p₁.flatten ++ [a] ++ s₁.flatten)[p₁.flatten.length]? = some a := by
                    simp [List.append_assoc]
                  have h2 : (p₂.flatten ++ [a] ++ s₂.flatten)[p₁.flatten.length]? =
                      some p₂.flatten[p₁.flatten.length] := by
                    rw [List.append_assoc, List.getElem?_append_left (by omega),
                      List.getElem?_eq_getElem hlt]
                  rw [← hflat', h1] at h2
                  have ha_eq := Option.some.inj h2
                  exact hp₂_not (ha_eq.symm ▸ List.getElem_mem hlt)
                · have h1 : (p₂.flatten ++ [a] ++ s₂.flatten)[p₂.flatten.length]? = some a := by
                    simp [List.append_assoc]
                  have h2 : (p₁.flatten ++ [a] ++ s₁.flatten)[p₂.flatten.length]? =
                      some p₁.flatten[p₂.flatten.length] := by
                    rw [List.append_assoc, List.getElem?_append_left (by omega),
                      List.getElem?_eq_getElem hgt]
                  rw [hflat', h1] at h2
                  have ha_eq := Option.some.inj h2
                  exact hp₁_not (ha_eq.symm ▸ List.getElem_mem hgt)
              have hp_flat : p₁.flatten = p₂.flatten := by
                have htake := congrArg (List.take p₁.flatten.length) hflat'
                rw [List.append_assoc, List.take_left, hp_len, List.append_assoc, List.take_left] at htake
                exact htake
              have hs_flat : s₁.flatten = s₂.flatten := by
                have hdrop := congrArg (List.drop (p₁.flatten.length + 1)) hflat'
                have hl : (p₁.flatten ++ [a] ++ s₁.flatten).drop (p₁.flatten.length + 1) =
                    s₁.flatten := by
                  have hlen : (p₁.flatten ++ [a]).length = p₁.flatten.length + 1 := by simp
                  rw [← hlen, List.drop_left]
                have hr : (p₂.flatten ++ [a] ++ s₂.flatten).drop (p₁.flatten.length + 1) =
                    s₂.flatten := by
                  have hlen : (p₂.flatten ++ [a]).length = p₁.flatten.length + 1 := by
                    simp [hp_len]
                  rw [← hlen, List.drop_left]
                rw [hl, hr] at hdrop
                exact hdrop
              have hp_eq : p₁ = p₂ := hmax.isCode.unique
                (fun x hx => (Set.mem_insert_iff.mp (h₁ x (by simp [hx]))).resolve_left
                  (fun h => hp₁ (h ▸ hx)))
                (fun x hx => (Set.mem_insert_iff.mp (h₂ x (by simp [hx]))).resolve_left
                  (fun h => hp₂ (h ▸ hx)))
                hp_flat
              have hs_lt : s₁.length < (p₁ ++ [a] :: s₁).length := by
                simp only [List.length_append, List.length_cons]
                omega
              have hs_eq : s₁ = s₂ := ih s₁.length hs_lt s₁ rfl s₂
                (fun x hx => h₁ x (by simp [hx]))
                (fun x hx => h₂ x (by simp [hx]))
                hs_flat
              rw [hp_eq, hs_eq]
            · have ha₂ : [a] ∉ ws₂ := by
                intro hmem
                have ha_flat : a ∈ ws₂.flatten :=
                  List.mem_flatten.mpr ⟨[a], hmem, by simp⟩
                rw [← hflat] at ha_flat
                rcases List.mem_flatten.mp ha_flat with ⟨x, hx, hax⟩
                have hxC : x ∈ C :=
                  (Set.mem_insert_iff.mp (h₁ x hx)).resolve_left (fun h => ha₁ (h ▸ hx))
                exact hmiss x hxC hax
              exact hmax.isCode.unique
                (fun x hx => (Set.mem_insert_iff.mp (h₁ x hx)).resolve_left (fun h => ha₁ (h ▸ hx)))
                (fun x hx => (Set.mem_insert_iff.mp (h₂ x hx)).resolve_left (fun h => ha₂ (h ▸ hx)))
                hflat
        exact hmain ws₁ ws₂ h₁ h₂ hflat
    exact hmax.insert_not_isCode ha_not_C hcode_ins
  have hfin_union : (⋃ w ∈ C, {a : A | a ∈ w}).Finite :=
    hfin.biUnion fun w _ => w.finite_toSet
  exact Set.finite_univ_iff.mp (hfin_union.subset hcover)

theorem comp_isMaximalCode_operands {T A : Type*} [Fintype T] [Fintype A]
    (φ : T → List A) (hφ : Function.Injective φ) {X : Set (List T)}
    (hY_code : IsCode (Set.range φ))
    (hC_fin : (wordLift φ '' X).Finite) (hC_max : IsMaximalCode (wordLift φ '' X)) :
    X.Finite ∧ IsMaximalCode X ∧ (Set.range φ).Finite ∧ IsMaximalCode (Set.range φ) := by
  have hwl_inj : Function.Injective (wordLift φ) := wordLift_injective hφ hY_code
  have hφ_ne : ∀ t, φ t ≠ [] := fun t => hY_code.ne_nil (Set.mem_range_self t)
  have hX_fin : X.Finite := hC_fin.of_finite_image hwl_inj.injOn
  have hX_code : IsCode X := by
    refine ⟨fun x hx hnil => ?_, fun ws₁ ws₂ h₁ h₂ hflat => ?_⟩
    · subst hnil
      exact hC_max.isCode.ne_nil ⟨[], hx, rfl⟩ rfl
    · have hflat_map : (ws₁.map (wordLift φ)).flatten = (ws₂.map (wordLift φ)).flatten := by
        have hm : ∀ ws : List (List T), (ws.map (wordLift φ)).flatten = wordLift φ ws.flatten := by
          intro ws
          induction ws with
          | nil => simp
          | cons u us ih => simp [wordLift_append, ih]
        rw [hm, hm, hflat]
      have hmap := hC_max.isCode.unique
        (fun z hz => by rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact ⟨x, h₁ x hx, rfl⟩)
        (fun z hz => by rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact ⟨x, h₂ x hx, rfl⟩)
        hflat_map
      exact List.map_injective_iff.mpr hwl_inj hmap
  have hX_max : IsMaximalCode X := by
    refine ⟨hX_code, fun X' hX' hsub => ?_⟩
    have hC'_code : IsCode (wordLift φ '' X') := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ hnil
        exact hX'.ne_nil hx ((wordLift_eq_nil_iff hφ_ne).mp hnil)
      · intro zs₁ zs₂ hz₁ hz₂ hflat
        have hex : ∀ zs : List (List A), (∀ z ∈ zs, z ∈ wordLift φ '' X') →
            ∃ ws : List (List T), (∀ x ∈ ws, x ∈ X') ∧ ws.map (wordLift φ) = zs := by
          intro zs hzs
          induction zs with
          | nil => exact ⟨[], by simp, rfl⟩
          | cons z zs ih =>
            obtain ⟨x, hx, rfl⟩ := hzs z (by simp)
            obtain ⟨ws, hws, hmap⟩ := ih (fun w hw => hzs w (by simp [hw]))
            refine ⟨x :: ws, fun w hw => ?_, by simp [hmap]⟩
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hx
            · exact hws w hw
        obtain ⟨ws₁, hws₁, rfl⟩ := hex zs₁ hz₁
        obtain ⟨ws₂, hws₂, rfl⟩ := hex zs₂ hz₂
        have hm : ∀ ws : List (List T), (ws.map (wordLift φ)).flatten = wordLift φ ws.flatten := by
          intro ws
          induction ws with
          | nil => simp
          | cons u us ih => simp [wordLift_append, ih]
        rw [hm, hm] at hflat
        rw [hX'.unique hws₁ hws₂ (hwl_inj hflat)]
    have heq := hC_max.2 (wordLift φ '' X') hC'_code (Set.image_mono hsub)
    ext x
    constructor
    · intro hx
      have hx_img : wordLift φ x ∈ wordLift φ '' X' := ⟨x, hx, rfl⟩
      rw [heq] at hx_img
      rcases hx_img with ⟨x', hx', hxx'⟩
      exact hwl_inj hxx' ▸ hx'
    · exact fun hx => hsub hx
  have hY_fin : (Set.range φ).Finite := Set.finite_range φ
  have hY_max : IsMaximalCode (Set.range φ) := by
    refine ⟨hY_code, fun Y' hY' hsub => ?_⟩
    apply Set.Subset.antisymm _ hsub
    intro z hzY'
    by_contra hz_not_Y
    have hz_not_wm : z ∉ WordMonoid (Set.range φ) := by
      rintro ⟨ws, hws, hflat⟩
      have hwsY' : ∀ y ∈ ws, y ∈ Y' := fun y hy => hsub (hws y hy)
      have heq := hY'.unique
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact hzY')
        hwsY' (by simp [hflat])
      cases ws with
      | nil => simp at heq
      | cons y ys =>
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact hz_not_Y (hws z (by simp))
    have hz_not_C : z ∉ wordLift φ '' X := by
      rintro ⟨x, _, rfl⟩
      exact hz_not_wm ⟨x.map φ, fun y hy => by
        rcases List.mem_map.mp hy with ⟨t, _, rfl⟩; exact Set.mem_range_self t, rfl⟩
    let expand : List A → List (List A) := fun w =>
      open Classical in
      if hw : w = z then [z]
      else if hmem : w ∈ wordLift φ '' X then (Classical.choose hmem).map φ
      else []
    have hexp_prop : ∀ w ∈ insert z (wordLift φ '' X),
        (expand w).flatten = w ∧ (∀ y ∈ expand w, y ∈ Y') ∧ (z ∈ expand w ↔ w = z) := by
      intro w hw
      by_cases hwz : w = z
      · subst hwz
        simp [expand, hzY']
      · have hmem : w ∈ wordLift φ '' X := (Set.mem_insert_iff.mp hw).resolve_left hwz
        have hspec := Classical.choose_spec hmem
        simp only [expand, dite_eq_right hwz, dite_eq_left hmem]
        refine ⟨hspec.2, fun y hy => ?_, ?_⟩
        · rcases List.mem_map.mp hy with ⟨t, _, rfl⟩
          exact hsub (Set.mem_range_self t)
        · constructor
          · intro hy
            rcases List.mem_map.mp hy with ⟨t, _, ht⟩
            exact absurd (ht ▸ Set.mem_range_self t) hz_not_Y
          · intro h
            exact absurd h hwz
    have hcode_ins : IsCode (insert z (wordLift φ '' X)) := by
      refine ⟨fun w hw => ?_, ?_⟩
      · rcases Set.mem_insert_iff.mp hw with rfl | hwC
        · exact hY'.ne_nil hzY'
        · exact hC_max.isCode.ne_nil hwC
      · intro ws₁ ws₂ h₁ h₂ hflat
        have hexp_flat : ∀ ws : List (List A), (∀ w ∈ ws, w ∈ insert z (wordLift φ '' X)) →
            (ws.flatMap expand).flatten = ws.flatten ∧
            (∀ y ∈ ws.flatMap expand, y ∈ Y') ∧
            (z ∈ ws.flatMap expand ↔ z ∈ ws) := by
          intro ws hws
          induction ws with
          | nil => simp
          | cons w ws ih =>
            obtain ⟨ih1, ih2, ih3⟩ := ih (fun u hu => hws u (by simp [hu]))
            obtain ⟨hw1, hw2, hw3⟩ := hexp_prop w (hws w (by simp))
            refine ⟨by simp [hw1, ih1], fun y hy => ?_, ?_⟩
            · rcases List.mem_append.mp hy with hy | hy
              · exact hw2 y hy
              · exact ih2 y hy
            · simp only [List.flatMap_cons, List.mem_append, List.mem_cons]
              constructor
              · rintro (hy | hy)
                · exact Or.inl (hw3.mp hy).symm
                · exact Or.inr (ih3.mp hy)
              · rintro (rfl | hy)
                · exact Or.inl (hw3.mpr rfl)
                · exact Or.inr (ih3.mpr hy)
        obtain ⟨hf1, hY1, _⟩ := hexp_flat ws₁ h₁
        obtain ⟨hf2, hY2, _⟩ := hexp_flat ws₂ h₂
        have hexp_eq : ws₁.flatMap expand = ws₂.flatMap expand :=
          hY'.unique hY1 hY2 (by rw [hf1, hf2, hflat])
        have hmain : ∀ ws₁ ws₂ : List (List A),
            (∀ w ∈ ws₁, w ∈ insert z (wordLift φ '' X)) →
            (∀ w ∈ ws₂, w ∈ insert z (wordLift φ '' X)) →
            ws₁.flatMap expand = ws₂.flatMap expand → ws₁ = ws₂ := by
          intro ws₁
          induction hn : ws₁.length using Nat.strong_induction_on generalizing ws₁ with
          | _ n ih =>
            subst hn
            intro ws₂ h₁ h₂ hexp_eq
            by_cases hz₁ : z ∈ ws₁
            · have hsplit₁ : ∃ p₁ s₁ : List (List A),
                  ws₁ = p₁ ++ z :: s₁ ∧ z ∉ p₁ := by
                clear ih h₂ hexp_eq
                induction ws₁ with
                | nil => simp at hz₁
                | cons x xs ihx =>
                  by_cases hxz : x = z
                  · subst hxz; exact ⟨[], xs, rfl, by simp⟩
                  · have hxs : z ∈ xs := (List.mem_cons.mp hz₁).resolve_left (Ne.symm hxz)
                    obtain ⟨p, s, rfl, hp⟩ := ihx (fun y hy => h₁ y (by simp [hy])) hxs
                    exact ⟨x :: p, s, rfl, by simp [Ne.symm hxz, hp]⟩
              rcases hsplit₁ with ⟨p₁, s₁, rfl, hp₁⟩
              have hz_exp1 : z ∈ (p₁ ++ z :: s₁).flatMap expand :=
                (hexp_flat (p₁ ++ z :: s₁) h₁).2.2.mpr (by simp)
              rw [hexp_eq] at hz_exp1
              have hz₂ : z ∈ ws₂ := (hexp_flat ws₂ h₂).2.2.mp hz_exp1
              have hsplit₂ : ∃ p₂ s₂ : List (List A),
                  ws₂ = p₂ ++ z :: s₂ ∧ z ∉ p₂ := by
                clear ih h₁ hexp_eq hz₁ hz_exp1
                induction ws₂ with
                | nil => simp at hz₂
                | cons x xs ihx =>
                  by_cases hxz : x = z
                  · subst hxz; exact ⟨[], xs, rfl, by simp⟩
                  · have hxs : z ∈ xs := (List.mem_cons.mp hz₂).resolve_left (Ne.symm hxz)
                    obtain ⟨p, s, rfl, hp⟩ := ihx (fun y hy => h₂ y (by simp [hy])) hxs
                    exact ⟨x :: p, s, rfl, by simp [Ne.symm hxz, hp]⟩
              rcases hsplit₂ with ⟨p₂, s₂, rfl, hp₂⟩
              have hp₁_not : z ∉ p₁.flatMap expand :=
                fun hmem => hp₁ ((hexp_flat p₁ (fun w hw => h₁ w (by simp [hw]))).2.2.mp hmem)
              have hp₂_not : z ∉ p₂.flatMap expand :=
                fun hmem => hp₂ ((hexp_flat p₂ (fun w hw => h₂ w (by simp [hw]))).2.2.mp hmem)
              have hexp_z : expand z = [z] := by simp [expand]
              have hexp' : p₁.flatMap expand ++ [z] ++ s₁.flatMap expand =
                  p₂.flatMap expand ++ [z] ++ s₂.flatMap expand := by
                simpa [List.flatMap_append, List.flatMap_cons, hexp_z, List.append_assoc] using hexp_eq
              have hp_len : (p₁.flatMap expand).length = (p₂.flatMap expand).length := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have h1 : (p₁.flatMap expand ++ [z] ++ s₁.flatMap expand)[(p₁.flatMap expand).length]? =
                      some z := by simp [List.append_assoc]
                  have h2 : (p₂.flatMap expand ++ [z] ++ s₂.flatMap expand)[(p₁.flatMap expand).length]? =
                      some (p₂.flatMap expand)[(p₁.flatMap expand).length] := by
                    rw [List.append_assoc, List.getElem?_append_left (by omega),
                      List.getElem?_eq_getElem hlt]
                  rw [← hexp', h1] at h2
                  exact hp₂_not ((Option.some.inj h2).symm ▸ List.getElem_mem hlt)
                · have h1 : (p₂.flatMap expand ++ [z] ++ s₂.flatMap expand)[(p₂.flatMap expand).length]? =
                      some z := by simp [List.append_assoc]
                  have h2 : (p₁.flatMap expand ++ [z] ++ s₁.flatMap expand)[(p₂.flatMap expand).length]? =
                      some (p₁.flatMap expand)[(p₂.flatMap expand).length] := by
                    rw [List.append_assoc, List.getElem?_append_left (by omega),
                      List.getElem?_eq_getElem hgt]
                  rw [hexp', h1] at h2
                  exact hp₁_not ((Option.some.inj h2).symm ▸ List.getElem_mem hgt)
              have hp_exp_eq : p₁.flatMap expand = p₂.flatMap expand := by
                have htake := congrArg (List.take (p₁.flatMap expand).length) hexp'
                rw [List.append_assoc, List.take_left, hp_len, List.append_assoc, List.take_left] at htake
                exact htake
              have hs_exp_eq : s₁.flatMap expand = s₂.flatMap expand := by
                have hdrop := congrArg (List.drop ((p₁.flatMap expand).length + 1)) hexp'
                have hl : (p₁.flatMap expand ++ [z] ++ s₁.flatMap expand).drop
                    ((p₁.flatMap expand).length + 1) = s₁.flatMap expand := by
                  have hlen : (p₁.flatMap expand ++ [z]).length = (p₁.flatMap expand).length + 1 := by
                    simp
                  rw [← hlen, List.drop_left]
                have hr : (p₂.flatMap expand ++ [z] ++ s₂.flatMap expand).drop
                    ((p₁.flatMap expand).length + 1) = s₂.flatMap expand := by
                  have hlen : (p₂.flatMap expand ++ [z]).length = (p₁.flatMap expand).length + 1 := by
                    simp [hp_len]
                  rw [← hlen, List.drop_left]
                rw [hl, hr] at hdrop
                exact hdrop
              have hp_flat : p₁.flatten = p₂.flatten := by
                rw [← (hexp_flat p₁ (fun w hw => h₁ w (by simp [hw]))).1,
                  ← (hexp_flat p₂ (fun w hw => h₂ w (by simp [hw]))).1, hp_exp_eq]
              have hp_eq : p₁ = p₂ := hC_max.isCode.unique
                (fun w hw => (Set.mem_insert_iff.mp (h₁ w (by simp [hw]))).resolve_left
                  (fun h => hp₁ (h ▸ hw)))
                (fun w hw => (Set.mem_insert_iff.mp (h₂ w (by simp [hw]))).resolve_left
                  (fun h => hp₂ (h ▸ hw)))
                hp_flat
              have hs_lt : s₁.length < (p₁ ++ z :: s₁).length := by
                simp only [List.length_append, List.length_cons]
                omega
              have hs_eq : s₁ = s₂ := ih s₁.length hs_lt s₁ rfl s₂
                (fun w hw => h₁ w (by simp [hw]))
                (fun w hw => h₂ w (by simp [hw]))
                hs_exp_eq
              rw [hp_eq, hs_eq]
            · have hz₂ : z ∉ ws₂ := by
                intro hmem
                have hz_exp2 : z ∈ ws₂.flatMap expand := (hexp_flat ws₂ h₂).2.2.mpr hmem
                rw [← hexp_eq] at hz_exp2
                exact hz₁ ((hexp_flat ws₁ h₁).2.2.mp hz_exp2)
              have hflat' : ws₁.flatten = ws₂.flatten := by
                rw [← (hexp_flat ws₁ h₁).1, ← (hexp_flat ws₂ h₂).1, hexp_eq]
              exact hC_max.isCode.unique
                (fun w hw => (Set.mem_insert_iff.mp (h₁ w hw)).resolve_left (fun h => hz₁ (h ▸ hw)))
                (fun w hw => (Set.mem_insert_iff.mp (h₂ w hw)).resolve_left (fun h => hz₂ (h ▸ hw)))
                hflat'
        exact hmain ws₁ ws₂ h₁ h₂ hexp_eq
    exact hC_max.insert_not_isCode hz_not_C hcode_ins
  exact ⟨hX_fin, hX_max, hY_fin, hY_max⟩

/-- Proper prefixes of a prefix code `C` together with `[]` (safe when `C = ∅`). -/
def prefixLeftSet {A : Type*} (C : Set (List A)) : Set (List A) :=
  insert [] {p | ∃ c ∈ C, p <+: c ∧ p ≠ c}

theorem prefix_iff_right_factor_one {A : Type*} [Fintype A] {C : Set (List A)} (hC0 : [] ∉ C) :
    (C.Finite ∧ IsMaximalCode C ∧ IsPrefixCode C) ↔ ∃ P : FPS A ℤ, IsPosFactorization C P 1 := by
  classical
  constructor
  · rintro ⟨hCfin, hCmax, hCpref⟩
    let P_set := prefixLeftSet C
    let P : FPS A ℤ := FPS.char P_set
    have hPfin : P_set.Finite := by
      have hsub : P_set ⊆ insert []
          ((hCfin.toFinset.biUnion (fun c => (Finset.range c.length).image (fun k => c.take k))) :
            Set (List A)) := by
        intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | ⟨c, hcC, hpref, hne⟩
        · exact Set.mem_insert _ _
        · apply Set.mem_insert_of_mem
          rw [Finset.mem_coe, Finset.mem_biUnion]
          refine ⟨c, hCfin.mem_toFinset.mpr hcC, Finset.mem_image.mpr ?_⟩
          rcases hpref with ⟨s, rfl⟩
          have hs_ne : s ≠ [] := fun h => hne (by simp [h])
          have hlt : p.length < (p ++ s).length := by
            simp only [List.length_append]
            exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hs_ne)
          exact ⟨p.length, Finset.mem_range.mpr hlt, List.take_left⟩
      exact (Finset.finite_toSet _).insert [] |>.subset hsub
    have hPpoly : P.IsPoly := FPS.isPoly_char_of_finite hPfin
    have hP0 : P.coeff [] = 1 := FPS.char_coeff_mem (Set.mem_insert [] _)
    have hPnn : ∀ w, 0 ≤ P.coeff w := fun w => by
      rw [FPS.char_coeff]
      split_ifs <;> decide
    have hdisj : ∀ w, ¬ (w ∈ C ∧ w ∈ P_set) := by
      rintro w ⟨hwC, hwP⟩
      rcases Set.mem_insert_iff.mp hwP with rfl | ⟨c, hcC, hpref, hne⟩
      · exact hC0 hwC
      · exact hne (hCpref.2 w hwC c hcC hpref)
    have heq : FPS.char C - 1 = P * (FPS.alpha A - 1) * 1 := by
      rw [mul_one, mul_sub, mul_one, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
      ext w
      rw [add_coeff, add_coeff, one_coeff, FPS.mul_alpha_coeff]
      cases w with
      | nil =>
        simp [FPS.char_coeff_not_mem hC0, hP0]
      | cons a u =>
        set w := a :: u
        have hdrop_ne : w ≠ [] := List.cons_ne_nil a u
        rw [ite_eq_right hdrop_ne, ite_eq_right hdrop_ne, add_zero]
        simp only [P, FPS.char_coeff]
        by_cases hwC : w ∈ C
        · have hwP : w ∉ P_set := fun hp => hdisj w ⟨hwC, hp⟩
          have hdropP : w.dropLast ∈ P_set := by
            refine Set.mem_insert_of_mem _ ⟨w, hwC, List.dropLast_prefix w, ?_⟩
            intro h
            have hlen := congrArg List.length h
            simp [w] at hlen
          simp [hwC, hwP, hdropP]
        · by_cases hwP : w ∈ P_set
          · have hdropP : w.dropLast ∈ P_set := by
              rcases Set.mem_insert_iff.mp hwP with hnil | ⟨c, hcC, hpref, hne⟩
              · exact absurd hnil hdrop_ne
              · refine Set.mem_insert_of_mem _ ⟨c, hcC, (List.dropLast_prefix w).trans hpref, ?_⟩
                intro h
                have h1 := congrArg List.length h
                have h2 := hpref.length_le
                have hlen : w.dropLast.length < w.length := by simp [w]
                omega
            simp [hwC, hwP, hdropP]
          · have hdropP : w.dropLast ∉ P_set := by
              intro hdrop_mem
              have hpref_ins : IsPrefixCode (insert w C) := by
                refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
                · rcases Set.mem_insert_iff.mp hx with rfl | hxC
                  · exact hdrop_ne
                  · exact hCpref.1 x hxC
                · rcases Set.mem_insert_iff.mp hx with rfl | hxC <;>
                    rcases Set.mem_insert_iff.mp hy with rfl | hyC
                  · rfl
                  · by_contra hne
                    exact hwP (Set.mem_insert_of_mem _ ⟨y, hyC, hxy, hne⟩)
                  · by_contra hne
                    rcases hxy with ⟨s, hs⟩
                    have hs_ne : s ≠ [] := fun hs0 => hne (by simpa [hs0] using hs)
                    have hle : x.length ≤ w.dropLast.length := by
                      have hlen := congrArg List.length hs
                      have : s.length ≥ 1 := List.length_pos_iff.mpr hs_ne
                      simp only [w, List.length_dropLast, List.length_cons, List.length_append] at hlen ⊢
                      omega
                    have hx_drop : x <+: w.dropLast := by
                      refine ⟨w.dropLast.drop x.length, ?_⟩
                      have htake := congrArg (List.take x.length) hs
                      rw [List.take_left] at htake
                      have hdrop_eq : w.dropLast = w.take w.dropLast.length := by
                        simp [List.dropLast_eq_take]
                      have htake2 : w.take x.length = x := htake.symm
                      have htake3 : w.dropLast.take x.length = x := by
                        rw [hdrop_eq, List.take_take, Nat.min_eq_left hle, htake2]
                      conv_rhs => rw [← List.take_append_drop x.length w.dropLast, htake3]
                    rcases Set.mem_insert_iff.mp hdrop_mem with hnil | ⟨c, hcC, hc_pref, hc_ne⟩
                    · rw [hnil] at hx_drop
                      have hx_nil : x = [] := List.eq_nil_of_length_eq_zero (by simpa using hx_drop.length_le)
                      exact hC0 (hx_nil ▸ hxC)
                    · have hxc : x = c := hCpref.2 x hxC c hcC (hx_drop.trans hc_pref)
                      have hxc_len : x.length = c.length := congrArg List.length hxc
                      have hlen_x : x.length ≤ w.dropLast.length := hx_drop.length_le
                      have hlen_c : w.dropLast.length < c.length :=
                        lt_of_le_of_ne hc_pref.length_le (fun h =>
                          hc_ne (List.IsPrefix.eq_of_length hc_pref h))
                      omega
                  · exact hCpref.2 x hxC y hyC hxy
              exact hCmax.insert_not_isCode hwC hpref_ins.isCode
            simp [hwC, hwP, hdropP]
    exact ⟨P, ⟨⟨hPpoly, FPS.isPoly_one, hP0, one_coeff_nil, heq⟩, hPnn, fun w => by
      simp only [one_coeff]; split_ifs <;> decide⟩⟩
  · rintro ⟨P, hP⟩
    obtain ⟨hCfin, hCmax, _⟩ := char_maximalCode_of_factorization hC0 hP.polyP hP.polyQ hP.eq
    have heq : FPS.char C + P = 1 + P * FPS.alpha A := by
      have h1 := hP.eq
      rw [mul_one, mul_sub, mul_one] at h1
      ext w
      have hw := congrArg (fun F : FPS A ℤ => F.coeff w) h1
      simp only [sub_coeff, add_coeff, one_coeff] at hw ⊢
      linarith
    have hP_le_one : ∀ w : List A, P.coeff w ≤ 1 := by
      intro w
      induction hn : w.length using Nat.strong_induction_on generalizing w with
      | _ n ih =>
        subst hn
        cases w with
        | nil => rw [hP.nilP]
        | cons a u =>
          set v := a :: u
          have hw := congrArg (fun F : FPS A ℤ => F.coeff v) heq
          simp only [add_coeff, one_coeff, List.cons_ne_nil, ↓reduceIte, zero_add,
            FPS.mul_alpha_coeff, v] at hw
          have hdrop_lt : v.dropLast.length < v.length := by simp [v]
          have hdrop_le : P.coeff v.dropLast ≤ 1 := ih v.dropLast.length hdrop_lt v.dropLast rfl
          have hC_nn : 0 ≤ (FPS.char C : FPS A ℤ).coeff v := by
            rw [FPS.char_coeff]; split_ifs <;> decide
          linarith
    have hP_drop : ∀ w : List A, w ≠ [] → P.coeff w = 1 → P.coeff w.dropLast = 1 := by
      intro w hw_ne hPw
      have hw := congrArg (fun F : FPS A ℤ => F.coeff w) heq
      simp only [add_coeff, one_coeff, hw_ne, ↓reduceIte, zero_add,
        FPS.mul_alpha_coeff] at hw
      have hC_nn : 0 ≤ (FPS.char C : FPS A ℤ).coeff w := by
        rw [FPS.char_coeff]; split_ifs <;> decide
      have hdrop_le := hP_le_one w.dropLast
      omega
    have hP_pref : ∀ v w : List A, v <+: w → P.coeff w = 1 → P.coeff v = 1 := by
      intro v w hvw hPw
      induction hn : w.length using Nat.strong_induction_on generalizing w hvw with
      | _ n ih =>
        subst hn
        by_cases heqv : v = w
        · subst heqv; exact hPw
        · have hw_ne : w ≠ [] := by
            intro hnil
            subst hnil
            rcases hvw with ⟨s, hs⟩
            have hv0 : v = [] := (List.append_eq_nil_iff.mp hs).1
            exact heqv hv0
          have hv_drop : v <+: w.dropLast := by
            rcases hvw with ⟨s, hs⟩
            have hs_ne : s ≠ [] := fun h => heqv (by simpa [h] using hs)
            refine ⟨s.dropLast, ?_⟩
            have h1 := congrArg List.dropLast hs
            rw [List.dropLast_append_of_ne_nil hs_ne] at h1
            exact h1
          have hdrop_lt : w.dropLast.length < w.length := by
            cases w with
            | nil => exact absurd rfl hw_ne
            | cons _ _ => simp
          exact ih w.dropLast.length hdrop_lt w.dropLast hv_drop (hP_drop w hw_ne hPw) rfl
    refine ⟨hCfin, hCmax, fun x hx => hCmax.isCode.ne_nil hx, fun c₁ hc₁ c₂ hc₂ hpref => ?_⟩
    by_contra hne
    have hc₂_ne : c₂ ≠ [] := hCmax.isCode.ne_nil hc₂
    have hc₂_eval := congrArg (fun F : FPS A ℤ => F.coeff c₂) heq
    simp only [add_coeff, one_coeff, hc₂_ne, ↓reduceIte, zero_add, FPS.mul_alpha_coeff,
      FPS.char_coeff_mem hc₂] at hc₂_eval
    have hP_c2_nn := hP.nonnegP c₂
    have hP_drop_le := hP_le_one c₂.dropLast
    have hP_c2_drop : P.coeff c₂.dropLast = 1 := by omega
    have hc₁_drop : c₁ <+: c₂.dropLast := by
      rcases hpref with ⟨s, hs⟩
      have hs_ne : s ≠ [] := fun h => hne (by simpa [h] using hs)
      refine ⟨s.dropLast, ?_⟩
      have h1 := congrArg List.dropLast hs
      rw [List.dropLast_append_of_ne_nil hs_ne] at h1
      exact h1
    have hP_c1 : P.coeff c₁ = 1 := hP_pref c₁ c₂.dropLast hc₁_drop hP_c2_drop
    have hc₁_ne : c₁ ≠ [] := hCmax.isCode.ne_nil hc₁
    have hc₁_eval := congrArg (fun F : FPS A ℤ => F.coeff c₁) heq
    simp only [add_coeff, one_coeff, hc₁_ne, ↓reduceIte, zero_add, FPS.mul_alpha_coeff,
      FPS.char_coeff_mem hc₁, hP_c1] at hc₁_eval
    have h1 : P.coeff c₁.dropLast = 2 := by linarith
    have h2 := hP_le_one c₁.dropLast
    omega

theorem suffix_iff_left_factor_one {A : Type*} [Fintype A] {C : Set (List A)} (hC0 : [] ∉ C) :
    (C.Finite ∧ IsMaximalCode C ∧ IsSuffixCode C) ↔ ∃ S : FPS A ℤ, IsPosFactorization C 1 S := by
  have hrev0 : ([] : List A) ∉ List.reverse '' C := by
    rintro ⟨w, hw, hrev⟩
    exact hC0 (List.reverse_eq_nil_iff.mp hrev ▸ hw)
  have hpref := prefix_iff_right_factor_one hrev0
  rw [Set.finite_image_iff List.reverse_injective.injOn, isMaximalCode_reverse_iff,
    isPrefixCode_reverse_iff_isSuffixCode] at hpref
  rw [hpref]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨revFPS P, ?_⟩
    have h1 : revFPS (1 : FPS A ℤ) = 1 := revFPS_one
    rw [← h1] at hP
    exact isPosFactorization_reverse_iff.mp (by simpa using hP)
  · rintro ⟨S, hS⟩
    refine ⟨revFPS S, ?_⟩
    have hrev := isPosFactorization_reverse_iff.mpr hS
    simpa using hrev

end CodeStructuralLemmas

section FactorPropertiesAndSubstitutions

theorem PosFactorizing.char_factors {A : Type*} [Fintype A] {C : Set (List A)}
    (hC : IsMaximalCode C) {P Q : FPS A ℤ} (hPQ : IsPosFactorization C P Q) :
    (∀ w, P.coeff w = 0 ∨ P.coeff w = 1) ∧ (∀ w, Q.coeff w = 0 ∨ Q.coeff w = 1) := by
  have heq_ws : wsSub (wsChar C : WordSeries A ℤ) wsOne =
      wsMul P.coeff (wsMul (wsSub (wsAlpha A) wsOne) Q.coeff) := by
    have hcoeff := congrArg FPS.coeff hPQ.eq
    change wsSub (wsChar C) wsOne =
      wsMul (wsMul P.coeff (wsSub (wsAlpha A) wsOne)) Q.coeff at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  have hPQ0 : P.coeff [] * Q.coeff [] = 1 := by rw [hPQ.nilP, hPQ.nilQ, mul_one]
  have hstar_ws := star_identity_of_factorization hC.isCode hPQ0 heq_ws
  have hstar : Q * FPS.char (WordMonoid C) * P = FPS.char (Set.univ : Set (List A)) := by
    ext w
    have hw := congrFun hstar_ws w
    change (Q * (FPS.char (WordMonoid C) * P)).coeff w =
      (FPS.char (Set.univ : Set (List A)) : FPS A ℤ).coeff w at hw
    rw [mul_assoc]
    exact hw
  have hM_nn : ∀ w, 0 ≤ (FPS.char (WordMonoid C) : FPS A ℤ).coeff w := fun w => by
    rw [FPS.char_coeff]; split_ifs <;> decide
  have hM_nil : (FPS.char (WordMonoid C) : FPS A ℤ).coeff [] = 1 :=
    FPS.char_coeff_mem (nil_mem_wordMonoid C)
  have hMP_nn : ∀ w, 0 ≤ (FPS.char (WordMonoid C) * P).coeff w :=
    fps_mul_nonneg hM_nn hPQ.nonnegP
  have hMP_nil : (FPS.char (WordMonoid C) * P).coeff [] = 1 := by
    rw [mul_coeff_nil, hM_nil, hPQ.nilP, mul_one]
  have hQ_le : ∀ w, Q.coeff w ≤ 1 := by
    intro w
    have hw := congrArg (fun F : FPS A ℤ => F.coeff w) hstar
    rw [mul_assoc, mul_coeff, FPS.char_coeff_mem (Set.mem_univ w)] at hw
    have hnonneg : ∀ i : Fin (w.length + 1),
        0 ≤ Q.coeff (w.take i) * (FPS.char (WordMonoid C) * P).coeff (w.drop i) :=
      fun i => mul_nonneg (hPQ.nonnegQ _) (hMP_nn _)
    have hle := Finset.single_le_sum (f := fun i : Fin (w.length + 1) =>
      Q.coeff (w.take i) * (FPS.char (WordMonoid C) * P).coeff (w.drop i))
      (fun i _ => hnonneg i) (Finset.mem_univ (Fin.last w.length))
    simp only [Fin.val_last, List.take_length, List.drop_length, hMP_nil, mul_one] at hle
    omega
  have hMP_le : ∀ w, (FPS.char (WordMonoid C) * P).coeff w ≤ 1 := by
    intro w
    have hw := congrArg (fun F : FPS A ℤ => F.coeff w) hstar
    rw [mul_assoc, mul_coeff, FPS.char_coeff_mem (Set.mem_univ w)] at hw
    have hnonneg : ∀ i : Fin (w.length + 1),
        0 ≤ Q.coeff (w.take i) * (FPS.char (WordMonoid C) * P).coeff (w.drop i) :=
      fun i => mul_nonneg (hPQ.nonnegQ _) (hMP_nn _)
    have hle := Finset.single_le_sum (f := fun i : Fin (w.length + 1) =>
      Q.coeff (w.take i) * (FPS.char (WordMonoid C) * P).coeff (w.drop i))
      (fun i _ => hnonneg i) (Finset.mem_univ (0 : Fin (w.length + 1)))
    simp only [Fin.val_zero, List.take_zero, List.drop_zero, hPQ.nilQ, one_mul] at hle
    omega
  have hP_le : ∀ w, P.coeff w ≤ 1 := by
    intro w
    have hle_MP := hMP_le w
    rw [mul_coeff] at hle_MP
    have hnonneg : ∀ i : Fin (w.length + 1),
        0 ≤ (FPS.char (WordMonoid C) : FPS A ℤ).coeff (w.take i) * P.coeff (w.drop i) :=
      fun i => mul_nonneg (hM_nn _) (hPQ.nonnegP _)
    have hle := Finset.single_le_sum (f := fun i : Fin (w.length + 1) =>
      (FPS.char (WordMonoid C) : FPS A ℤ).coeff (w.take i) * P.coeff (w.drop i))
      (fun i _ => hnonneg i) (Finset.mem_univ (0 : Fin (w.length + 1)))
    simp only [Fin.val_zero, List.take_zero, List.drop_zero, hM_nil, one_mul] at hle
    omega
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have := hPQ.nonnegP w; have := hP_le w; omega
  · have := hPQ.nonnegQ w; have := hQ_le w; omega

private theorem aug_eq_ncard_of_zeroOne {A : Type*} {F : FPS A ℤ} (hFp : F.IsPoly)
    (h01 : ∀ w, F.coeff w = 0 ∨ F.coeff w = 1) :
    aug F = (wsSupport F.coeff).ncard := by
  classical
  rw [aug, dite_eq_left hFp]
  have hsum : ∑ w ∈ hFp.toFinset, F.coeff w = ∑ _w ∈ hFp.toFinset, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hne : F.coeff w ≠ 0 := hFp.mem_toFinset.mp hw
    exact (h01 w).resolve_left hne
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hFp]

theorem PosFactorizing.ncard_sub_one_eq {A : Type*} [Fintype A] {C : Set (List A)}
    (hCfin : C.Finite) (hCmax : IsMaximalCode C) {P Q : FPS A ℤ} (hPQ : IsPosFactorization C P Q) :
    C.ncard - 1 = (wsSupport P.coeff).ncard * (Fintype.card A - 1) * (wsSupport Q.coeff).ncard := by
  rcases Nat.eq_zero_or_pos (Fintype.card A) with hcard0 | hcard_pos
  · have : IsEmpty A := Fintype.card_eq_zero_iff.mp hcard0
    have hC_empty : C = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      cases w with
      | nil => exact hCmax.isCode.ne_nil hw rfl
      | cons a _ => exact IsEmpty.false a
    simp [hC_empty]
  · obtain ⟨hP01, hQ01⟩ := PosFactorizing.char_factors hCmax hPQ
    have haug := congrArg aug hPQ.eq
    rw [aug_sub (FPS.isPoly_char_of_finite hCfin) FPS.isPoly_one,
      aug_mul (hPQ.polyP.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) hPQ.polyQ,
      aug_mul hPQ.polyP (FPS.isPoly_alpha.sub FPS.isPoly_one),
      aug_sub FPS.isPoly_alpha FPS.isPoly_one,
      aug_char hCfin, aug_one, aug_alpha,
      aug_eq_ncard_of_zeroOne hPQ.polyP hP01,
      aug_eq_ncard_of_zeroOne hPQ.polyQ hQ01] at haug
    have hcard_cast : ((Fintype.card A : ℤ) - 1) = ((Fintype.card A - 1 : ℕ) : ℤ) := by
      omega
    have hC_pos : 1 ≤ C.ncard := by
      have hne : 0 ≤ ((wsSupport P.coeff).ncard : ℤ) * ((Fintype.card A : ℤ) - 1) *
          ((wsSupport Q.coeff).ncard : ℤ) := by
        rw [hcard_cast]
        positivity
      omega
    have hC_cast : ((C.ncard - 1 : ℕ) : ℤ) = (C.ncard : ℤ) - 1 := by omega
    rw [hcard_cast, ← hC_cast] at haug
    exact_mod_cast haug

theorem substRight_disjoint_and_factorizes {posOnly : Bool} {A : Type*} [Fintype A]
    {C' D : Set (List A)} {w : List A} (hw : w ∈ C')
    (hC'max : IsMaximalCode C') (hDmax : IsMaximalCode D)
    {P' P_D S : FPS A ℤ} (hC'fact : Factorizes posOnly C' P' S) (hDfact : Factorizes posOnly D P_D S) :
    let C := (C' \ {w}) ∪ (fun d => w ++ d) '' D
    Disjoint (C' \ {w}) ((fun d => w ++ d) '' D) ∧
      C.Finite ∧ IsMaximalCode C ∧ Factorizes posOnly C (P' + FPS.single w 1 * P_D) S := by
  intro C
  have hw_ne : w ≠ [] := hC'max.isCode.ne_nil hw
  have hC'0 : [] ∉ C' := fun h => hC'max.isCode.ne_nil h rfl
  have hD0 : [] ∉ D := fun h => hDmax.isCode.ne_nil h rfl
  let P := P' + FPS.single w 1 * P_D
  let F : FPS A ℤ := FPS.char (C' \ {w}) + FPS.char ((fun d => w ++ d) '' D)
  have hchar_diff : (FPS.char C' : FPS A ℤ) - FPS.single w 1 = FPS.char (C' \ {w}) := by
    classical
    ext u
    rw [sub_coeff, FPS.char_coeff, FPS.single_coeff, FPS.char_coeff]
    by_cases hu : u = w
    · subst hu; simp [hw]
    · simp [hu]
  have hchar_img : FPS.single w (1 : ℤ) * FPS.char D = FPS.char ((fun d => w ++ d) '' D) := by
    classical
    ext u
    rw [FPS.single_mul_coeff, FPS.char_coeff]
    by_cases hpre : w <+: u
    · rw [ite_eq_left hpre, one_mul, FPS.char_coeff]
      rcases hpre with ⟨t, rfl⟩
      simp only [List.drop_left, Set.mem_image, List.append_cancel_left_eq, exists_eq_right]
    · rw [ite_eq_right hpre, FPS.char_coeff, ite_eq_right]
      rintro ⟨d, _, rfl⟩
      exact hpre (List.prefix_append w d)
  have hF_eq : F - 1 = P * (FPS.alpha A - 1) * S := by
    calc
      F - 1 = (FPS.char C' - FPS.single w 1) + FPS.single w 1 * FPS.char D - 1 := by
        rw [hchar_diff, hchar_img]
      _ = (FPS.char C' - 1) + FPS.single w 1 * (FPS.char D - 1) := by
        rw [mul_sub, mul_one]; abel
      _ = P' * (FPS.alpha A - 1) * S + FPS.single w 1 * (P_D * (FPS.alpha A - 1) * S) := by
        rw [hC'fact.1.eq, hDfact.1.eq]
      _ = P * (FPS.alpha A - 1) * S := by
        dsimp [P]; simp only [add_mul, mul_assoc]
  have hPpoly : P.IsPoly := hC'fact.1.polyP.add ((FPS.isPoly_single w 1).mul hDfact.1.polyP)
  have hP0 : P.coeff [] = 1 := by
    classical
    have hnil_single : (FPS.single w (1 : ℤ) * P_D).coeff [] = 0 := by
      rw [FPS.single_mul_coeff, ite_eq_right]
      intro hpre
      exact hw_ne (List.eq_nil_of_length_eq_zero (by simpa using hpre.length_le))
    simp [P, hC'fact.1.nilP, hnil_single]
  have hFnn : ∀ u, 0 ≤ F.coeff u := fun u => by
    rw [add_coeff, FPS.char_coeff, FPS.char_coeff]
    split_ifs <;> decide
  have hF0 : F.coeff [] = 0 := by
    have hnot1 : ([] : List A) ∉ C' \ {w} := fun h => hC'0 h.1
    have hnot2 : ([] : List A) ∉ (fun d => w ++ d) '' D := by
      rintro ⟨d, _, h⟩
      exact hw_ne (List.append_eq_nil_iff.mp h).1
    simp [F, FPS.char_coeff_not_mem hnot1, FPS.char_coeff_not_mem hnot2]
  have heq_ws : wsSub F.coeff wsOne = wsMul P.coeff (wsMul (wsSub (wsAlpha A) wsOne) S.coeff) := by
    have hcoeff := congrArg FPS.coeff hF_eq
    change wsSub F.coeff wsOne =
      wsMul (wsMul P.coeff (wsSub (wsAlpha A) wsOne)) S.coeff at hcoeff
    rw [wsMul_assoc] at hcoeff
    exact hcoeff
  obtain ⟨hF_char, hF_fin, hF_max, _⟩ :=
    reutenauer_converse_nonneg hPpoly hC'fact.1.polyQ hFnn hF0 heq_ws
  have hdisj : Disjoint (C' \ {w}) ((fun d => w ++ d) '' D) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    have h2 : F.coeff u = 2 := by
      simp [F, FPS.char_coeff_mem hu1, FPS.char_coeff_mem hu2]
    have h1 := congrFun hF_char u
    rw [wsChar_mem (show u ∈ wsSupport F.coeff by simp [h2])] at h1
    omega
  have hsupp : wsSupport F.coeff = C := by
    ext u
    simp only [mem_wsSupport, F, add_coeff, FPS.char_coeff, C, Set.mem_union]
    by_cases h1 : u ∈ C' \ {w} <;> by_cases h2 : u ∈ (fun d => w ++ d) '' D <;> simp [h1, h2]
  rw [hsupp] at hF_fin hF_max
  have hF_is_char : F = FPS.char C := by
    ext u
    rw [congrFun hF_char u, hsupp]
    rfl
  have hC_eq : FPS.char C - 1 = P * (FPS.alpha A - 1) * S := by
    rw [← hF_is_char, hF_eq]
  refine ⟨hdisj, hF_fin, hF_max, ⟨hPpoly, hC'fact.1.polyQ, hP0, hC'fact.1.nilQ, hC_eq⟩, fun hp => ?_⟩
  obtain ⟨hP'nn, hSnn⟩ := hC'fact.2 hp
  obtain ⟨hPDnn, _⟩ := hDfact.2 hp
  exact ⟨fps_add_nonneg hP'nn (fps_mul_nonneg (fps_single_nonneg w (by decide)) hPDnn), hSnn⟩

theorem substLeft_disjoint_and_factorizes {posOnly : Bool} {A : Type*} [Fintype A]
    {C' D : Set (List A)} {w : List A} (hw : w ∈ C')
    (hC'max : IsMaximalCode C') (hDmax : IsMaximalCode D)
    {P S' S_D : FPS A ℤ} (hC'fact : Factorizes posOnly C' P S') (hDfact : Factorizes posOnly D P S_D) :
    let C := (C' \ {w}) ∪ (fun d => d ++ w) '' D
    Disjoint (C' \ {w}) ((fun d => d ++ w) '' D) ∧
      C.Finite ∧ IsMaximalCode C ∧ Factorizes posOnly C P (S' + S_D * FPS.single w 1) := by
  intro C
  have hw_rev : w.reverse ∈ List.reverse '' C' := ⟨w, hw, rfl⟩
  have hres := substRight_disjoint_and_factorizes hw_rev
    (isMaximalCode_reverse hC'max) (isMaximalCode_reverse hDmax)
    (factorizes_reverse_iff.mpr hC'fact) (factorizes_reverse_iff.mpr hDfact)
  have hC_rev : (List.reverse '' C' \ {w.reverse}) ∪ (fun d => w.reverse ++ d) '' (List.reverse '' D) =
      List.reverse '' C := by
    ext u
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, C]
    constructor
    · rintro (⟨⟨x, hx, rfl⟩, hne⟩ | ⟨d, ⟨y, hy, rfl⟩, rfl⟩)
      · exact ⟨x, Or.inl ⟨hx, fun h => hne (by rw [h])⟩, rfl⟩
      · exact ⟨y ++ w, Or.inr ⟨y, hy, rfl⟩, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      rcases hx with ⟨hx, hne⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨⟨x, hx, rfl⟩, fun h => hne (List.reverse_injective h)⟩
      · exact Or.inr ⟨y.reverse, ⟨y, hy, rfl⟩, by simp⟩
  rw [hC_rev] at hres
  rcases hres with ⟨hdisj_rev, hfin_rev, hmax_rev, hfact_rev⟩
  have hdisj : Disjoint (C' \ {w}) ((fun d => d ++ w) '' D) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    have hu1_rev : u.reverse ∈ (fun x => x.reverse) '' C' \ {w.reverse} :=
      ⟨⟨u, hu1.1, rfl⟩, fun h => hu1.2 (List.reverse_injective h)⟩
    have hu2_rev : u.reverse ∈ (fun d => w.reverse ++ d) '' ((fun x => x.reverse) '' D) := by
      rcases hu2 with ⟨d, hd, rfl⟩
      exact ⟨d.reverse, ⟨d, hd, rfl⟩, by simp⟩
    exact Set.disjoint_left.mp hdisj_rev hu1_rev hu2_rev
  have hfin : C.Finite := (Set.finite_image_iff List.reverse_injective.injOn).mp hfin_rev
  have hmax : IsMaximalCode C := isMaximalCode_reverse_iff.mp hmax_rev
  have hfact_eq : revFPS S' + FPS.single w.reverse 1 * revFPS S_D =
      revFPS (S' + S_D * FPS.single w 1) := by
    rw [revFPS_add, revFPS_mul, revFPS_single]
  rw [hfact_eq] at hfact_rev
  exact ⟨hdisj, hfin, hmax, factorizes_reverse_iff.mp hfact_rev⟩

theorem comp_factorizes {posOnly : Bool} {T A : Type*} [Fintype T] [Fintype A]
    (φ : T → List A) (hφ : Function.Injective φ) {X : Set (List T)}
    (hXfin : X.Finite) (hXmax : IsMaximalCode X)
    (hYfin : (Set.range φ).Finite) (hYmax : IsMaximalCode (Set.range φ))
    {P_X Q_X : FPS T ℤ} {P_Y Q_Y : FPS A ℤ}
    (hXfact : Factorizes posOnly X P_X Q_X) (hYfact : Factorizes posOnly (Set.range φ) P_Y Q_Y) :
    (wordLift φ '' X).Finite ∧ IsMaximalCode (wordLift φ '' X) ∧
      Factorizes posOnly (wordLift φ '' X) (liftPoly φ P_X * P_Y) (Q_Y * liftPoly φ Q_X) := by
  have hφ_ne : ∀ t, φ t ≠ [] := fun t => hYmax.isCode.ne_nil (Set.mem_range_self t)
  have hwl_inj : Function.Injective (wordLift φ) := wordLift_injective hφ hYmax.isCode
  have hC0 : ([] : List A) ∉ wordLift φ '' X := by
    rintro ⟨ws, hws, hnil⟩
    exact hXmax.isCode.ne_nil hws ((wordLift_eq_nil_iff hφ_ne).mp hnil)
  have hCeq : FPS.char (wordLift φ '' X) - 1 =
      (liftPoly φ P_X * P_Y) * (FPS.alpha A - 1) * (Q_Y * liftPoly φ Q_X) := by
    calc
      FPS.char (wordLift φ '' X) - 1
          = liftPoly φ (FPS.char X) - liftPoly φ 1 := by
        rw [liftPoly_char φ hXfin hwl_inj, liftPoly_one]
      _ = liftPoly φ (FPS.char X - 1) := (liftPoly_sub φ (FPS.isPoly_char_of_finite hXfin) FPS.isPoly_one).symm
      _ = liftPoly φ (P_X * (FPS.alpha T - 1) * Q_X) := by rw [hXfact.1.eq]
      _ = liftPoly φ P_X * (liftPoly φ (FPS.alpha T - 1)) * liftPoly φ Q_X := by
        rw [liftPoly_mul φ (hXfact.1.polyP.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) hXfact.1.polyQ,
          liftPoly_mul φ hXfact.1.polyP (FPS.isPoly_alpha.sub FPS.isPoly_one)]
      _ = liftPoly φ P_X * (FPS.char (Set.range φ) - 1) * liftPoly φ Q_X := by
        rw [liftPoly_sub φ FPS.isPoly_alpha FPS.isPoly_one, liftPoly_alpha hφ, liftPoly_one]
      _ = liftPoly φ P_X * (P_Y * (FPS.alpha A - 1) * Q_Y) * liftPoly φ Q_X := by
        rw [hYfact.1.eq]
      _ = (liftPoly φ P_X * P_Y) * (FPS.alpha A - 1) * (Q_Y * liftPoly φ Q_X) := by
        simp only [mul_assoc]
  have hPp : (liftPoly φ P_X * P_Y).IsPoly := (liftPoly_isPoly φ P_X).mul hYfact.1.polyP
  have hQp : (Q_Y * liftPoly φ Q_X).IsPoly := hYfact.1.polyQ.mul (liftPoly_isPoly φ Q_X)
  have hP0 : (liftPoly φ P_X * P_Y).coeff [] = 1 := by
    rw [mul_coeff_nil, liftPoly_nil hφ_ne hXfact.1.polyP, hXfact.1.nilP, hYfact.1.nilP, mul_one]
  have hQ0 : (Q_Y * liftPoly φ Q_X).coeff [] = 1 := by
    rw [mul_coeff_nil, hYfact.1.nilQ, liftPoly_nil hφ_ne hXfact.1.polyQ, hXfact.1.nilQ, mul_one]
  obtain ⟨hCfin, hCmax, _⟩ := char_maximalCode_of_factorization hC0 hPp hQp hCeq
  have _ := hYfin
  refine ⟨hCfin, hCmax, ⟨hPp, hQp, hP0, hQ0, hCeq⟩, fun hp => ?_⟩
  obtain ⟨hPXnn, hQXnn⟩ := hXfact.2 hp
  obtain ⟨hPYnn, hQYnn⟩ := hYfact.2 hp
  exact ⟨fps_mul_nonneg (liftPoly_nonneg φ hPXnn) hPYnn,
    fps_mul_nonneg hQYnn (liftPoly_nonneg φ hQXnn)⟩

end FactorPropertiesAndSubstitutions

section GeneratedProperties

theorem Generated.pos_to_signed {A : Type*} {C : Set (List A)} :
    GeneratedPos C → GeneratedSigned C := by
  intro h
  induction h with
  | basePrefix hfin hmax hpref => exact Generated.basePrefix hfin hmax hpref
  | baseSuffix hfin hmax hsuf => exact Generated.baseSuffix hfin hmax hsuf
  | comp φ hφ _ _ ihX ihY => exact Generated.comp φ hφ ihX ihY
  | substRight hw _ _ hfact ihC' ihD =>
    rcases hfact with ⟨P', P_D, S, hC'f, hDf⟩
    exact Generated.substRight hw ihC' ihD ⟨P', P_D, S, hC'f.pos_to_signed, hDf.pos_to_signed⟩
  | substLeft hw _ _ hfact ihC' ihD =>
    rcases hfact with ⟨P, S', S_D, hC'f, hDf⟩
    exact Generated.substLeft hw ihC' ihD ⟨P, S', S_D, hC'f.pos_to_signed, hDf.pos_to_signed⟩

theorem Generated.finite {posOnly : Bool} {A : Type*} {C : Set (List A)} :
    Generated posOnly C → C.Finite := by
  intro h
  induction h with
  | basePrefix hfin _ _ => exact hfin
  | baseSuffix hfin _ _ => exact hfin
  | comp φ _ _ _ ihX _ => exact ihX.image (wordLift φ)
  | substRight _ _ _ _ ihC' ihD => exact ihC'.sdiff.union (ihD.image _)
  | substLeft _ _ _ _ ihC' ihD => exact ihC'.sdiff.union (ihD.image _)

theorem Generated.finite_alphabet {posOnly : Bool} {A : Type*} {C : Set (List A)} :
    Generated posOnly C → Finite A := by
  intro h
  induction h with
  | basePrefix hfin hmax _ => exact finite_alphabet_of_finite_isMaximalCode hfin hmax
  | baseSuffix hfin hmax _ => exact finite_alphabet_of_finite_isMaximalCode hfin hmax
  | comp _ _ _ _ _ ihY => exact ihY
  | substRight _ _ _ _ ihC' _ => exact ihC'
  | substLeft _ _ _ _ ihC' _ => exact ihC'

private theorem generated_spec {posOnly : Bool} {A : Type*} {C : Set (List A)}
    (h : Generated posOnly C) :
    IsMaximalCode C ∧ ∃ P Q : FPS A ℤ, Factorizes posOnly C P Q := by
  induction h with
  | @basePrefix A C hfin hmax hpref =>
    have : Finite A := finite_alphabet_of_finite_isMaximalCode hfin hmax
    have : Fintype A := Fintype.ofFinite A
    have h0 : ([] : List A) ∉ C := fun hmem => hmax.isCode.ne_nil hmem rfl
    obtain ⟨P, hP⟩ := (prefix_iff_right_factor_one h0).mp ⟨hfin, hmax, hpref⟩
    exact ⟨hmax, P, 1, isPosFactorization_iff_factorizes_true.mp hP |>.1,
      fun _ => ⟨hP.nonnegP, hP.nonnegQ⟩⟩
  | @baseSuffix A C hfin hmax hsuf =>
    have : Finite A := finite_alphabet_of_finite_isMaximalCode hfin hmax
    have : Fintype A := Fintype.ofFinite A
    have h0 : ([] : List A) ∉ C := fun hmem => hmax.isCode.ne_nil hmem rfl
    obtain ⟨S, hS⟩ := (suffix_iff_left_factor_one h0).mp ⟨hfin, hmax, hsuf⟩
    exact ⟨hmax, 1, S, isPosFactorization_iff_factorizes_true.mp hS |>.1,
      fun _ => ⟨hS.nonnegP, hS.nonnegQ⟩⟩
  | @comp A T φ hφ X hX hY ihX ihY =>
    have : Finite A := hY.finite_alphabet
    have : Finite T := hX.finite_alphabet
    have : Fintype A := Fintype.ofFinite A
    have : Fintype T := Fintype.ofFinite T
    rcases ihX with ⟨hXmax, P_X, Q_X, hXfact⟩
    rcases ihY with ⟨hYmax, P_Y, Q_Y, hYfact⟩
    obtain ⟨_, hCmax, hCfact⟩ :=
      comp_factorizes φ hφ hX.finite hXmax hY.finite hYmax hXfact hYfact
    exact ⟨hCmax, _, _, hCfact⟩
  | @substRight A C' D w hw hC' hD hfact ihC' ihD =>
    have : Finite A := hC'.finite_alphabet
    have : Fintype A := Fintype.ofFinite A
    rcases hfact with ⟨P', P_D, S, hC'fact, hDfact⟩
    obtain ⟨_, _, hCmax, hCfact⟩ :=
      substRight_disjoint_and_factorizes hw ihC'.1 ihD.1 hC'fact hDfact
    exact ⟨hCmax, _, _, hCfact⟩
  | @substLeft A C' D w hw hC' hD hfact ihC' ihD =>
    have : Finite A := hC'.finite_alphabet
    have : Fintype A := Fintype.ofFinite A
    rcases hfact with ⟨P, S', S_D, hC'fact, hDfact⟩
    obtain ⟨_, _, hCmax, hCfact⟩ :=
      substLeft_disjoint_and_factorizes hw ihC'.1 ihD.1 hC'fact hDfact
    exact ⟨hCmax, _, _, hCfact⟩

theorem Generated.isMaximalCode {posOnly : Bool} {A : Type*} [Fintype A] {C : Set (List A)} :
    Generated posOnly C → IsMaximalCode C :=
  fun h => (generated_spec h).1

theorem Generated.factorizes {posOnly : Bool} {A : Type*} [Fintype A] {C : Set (List A)} :
    Generated posOnly C → ∃ P Q : FPS A ℤ, Factorizes posOnly C P Q :=
  fun h => (generated_spec h).2

private theorem generated_reverse_mp {posOnly : Bool} {A : Type*} {C : Set (List A)}
    (h : Generated posOnly C) : Generated posOnly (List.reverse '' C) := by
  induction h with
  | basePrefix hfin hmax hpref =>
    exact Generated.baseSuffix (hfin.image List.reverse) (isMaximalCode_reverse hmax)
      (isSuffixCode_reverse_iff_isPrefixCode.mpr hpref)
  | baseSuffix hfin hmax hsuf =>
    exact Generated.basePrefix (hfin.image List.reverse) (isMaximalCode_reverse hmax)
      (isPrefixCode_reverse_iff_isSuffixCode.mpr hsuf)
  | @comp A T φ hφ X hX hY ihX ihY =>
    have himg : List.reverse '' (wordLift φ '' X) =
        wordLift (List.reverse ∘ φ) '' (List.reverse '' X) := by
      ext u
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨ws, hws, rfl⟩, rfl⟩
        refine ⟨ws.reverse, ⟨ws, hws, rfl⟩, ?_⟩
        simp [wordLift, List.reverse_flatten]
      · rintro ⟨_, ⟨ws, hws, rfl⟩, rfl⟩
        refine ⟨wordLift φ ws, ⟨ws, hws, rfl⟩, ?_⟩
        simp [wordLift, List.reverse_flatten]
    have hrange : Set.range (List.reverse ∘ φ) = List.reverse '' Set.range φ := by
      ext u; simp [Set.mem_image, Set.mem_range]
    rw [himg]
    exact Generated.comp (List.reverse ∘ φ) (List.reverse_injective.comp hφ) ihX (hrange ▸ ihY)
  | @substRight A C' D w hw hC' hD hfact ihC' ihD =>
    rcases hfact with ⟨P', P_D, S, hC'fact, hDfact⟩
    have himg : List.reverse '' ((C' \ {w}) ∪ (fun d => w ++ d) '' D) =
        (List.reverse '' C' \ {w.reverse}) ∪ (fun d => d ++ w.reverse) '' (List.reverse '' D) := by
      ext u
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, (⟨hx, hne⟩ | ⟨d, hd, rfl⟩), rfl⟩
        · exact Or.inl ⟨⟨x, hx, rfl⟩, fun h => hne (List.reverse_injective h)⟩
        · exact Or.inr ⟨d.reverse, ⟨d, hd, rfl⟩, by simp⟩
      · rintro (⟨⟨x, hx, rfl⟩, hne⟩ | ⟨d, ⟨y, hy, rfl⟩, rfl⟩)
        · exact ⟨x, Or.inl ⟨hx, fun h => hne (by rw [h])⟩, rfl⟩
        · exact ⟨w ++ y, Or.inr ⟨y, hy, rfl⟩, by simp⟩
    rw [himg]
    exact Generated.substLeft ⟨w, hw, rfl⟩ ihC' ihD
      ⟨revFPS S, revFPS P', revFPS P_D,
        factorizes_reverse_iff.mpr hC'fact, factorizes_reverse_iff.mpr hDfact⟩
  | @substLeft A C' D w hw hC' hD hfact ihC' ihD =>
    rcases hfact with ⟨P, S', S_D, hC'fact, hDfact⟩
    have himg : List.reverse '' ((C' \ {w}) ∪ (fun d => d ++ w) '' D) =
        (List.reverse '' C' \ {w.reverse}) ∪ (fun d => w.reverse ++ d) '' (List.reverse '' D) := by
      ext u
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, (⟨hx, hne⟩ | ⟨d, hd, rfl⟩), rfl⟩
        · exact Or.inl ⟨⟨x, hx, rfl⟩, fun h => hne (List.reverse_injective h)⟩
        · exact Or.inr ⟨d.reverse, ⟨d, hd, rfl⟩, by simp⟩
      · rintro (⟨⟨x, hx, rfl⟩, hne⟩ | ⟨d, ⟨y, hy, rfl⟩, rfl⟩)
        · exact ⟨x, Or.inl ⟨hx, fun h => hne (by rw [h])⟩, rfl⟩
        · exact ⟨y ++ w, Or.inr ⟨y, hy, rfl⟩, by simp⟩
    rw [himg]
    exact Generated.substRight ⟨w, hw, rfl⟩ ihC' ihD
      ⟨revFPS S', revFPS S_D, revFPS P,
        factorizes_reverse_iff.mpr hC'fact, factorizes_reverse_iff.mpr hDfact⟩

theorem Generated.reverse_iff {posOnly : Bool} {A : Type*} {C : Set (List A)} :
    Generated posOnly (List.reverse '' C) ↔ Generated posOnly C :=
  ⟨fun h => by
    have himg : List.reverse '' (List.reverse '' C) = C := by
      ext w; simp [Set.mem_image]
    rw [← himg]
    exact generated_reverse_mp h,
   generated_reverse_mp⟩

private def mapEquivFPS {A B : Type*} (e : A ≃ B) (F : FPS A ℤ) : FPS B ℤ :=
  ⟨fun w => F.coeff (w.map e.symm)⟩

@[simp]
private theorem mapEquivFPS_coeff {A B : Type*} (e : A ≃ B) (F : FPS A ℤ) (w : List B) :
    (mapEquivFPS e F).coeff w = F.coeff (w.map e.symm) := rfl

private theorem mapEquivFPS_isPoly {A B : Type*} (e : A ≃ B) {F : FPS A ℤ} (hF : F.IsPoly) :
    (mapEquivFPS e F).IsPoly := by
  have hsub : wsSupport (mapEquivFPS e F).coeff ⊆ List.map e '' wsSupport F.coeff := by
    intro w hw
    refine ⟨w.map e.symm, hw, ?_⟩
    simp [List.map_map]
  exact (hF.image (List.map e)).subset hsub

private theorem mapEquivFPS_mul {A B : Type*} (e : A ≃ B) (F G : FPS A ℤ) :
    mapEquivFPS e (F * G) = mapEquivFPS e F * mapEquivFPS e G := by
  ext w
  rw [mapEquivFPS_coeff, mul_coeff, mul_coeff, List.length_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [List.map_take, List.map_drop]

private theorem mapEquivFPS_sub {A B : Type*} (e : A ≃ B) (F G : FPS A ℤ) :
    mapEquivFPS e (F - G) = mapEquivFPS e F - mapEquivFPS e G := by
  ext w; simp

private theorem mapEquivFPS_one {A B : Type*} (e : A ≃ B) :
    mapEquivFPS e (1 : FPS A ℤ) = 1 := by
  ext w; cases w <;> simp

private theorem mapEquivFPS_alpha {A B : Type*} (e : A ≃ B) :
    mapEquivFPS e (FPS.alpha A : FPS A ℤ) = FPS.alpha B := by
  ext w; simp [FPS.alpha_coeff]

private theorem mapEquivFPS_char {A B : Type*} (e : A ≃ B) (C : Set (List A)) :
    mapEquivFPS e (FPS.char C : FPS A ℤ) = FPS.char (List.map e '' C) := by
  classical
  ext w
  rw [mapEquivFPS_coeff, FPS.char_coeff, FPS.char_coeff]
  have hmem : w.map e.symm ∈ C ↔ w ∈ List.map e '' C := by
    constructor
    · intro h; exact ⟨w.map e.symm, h, by simp [List.map_map]⟩
    · rintro ⟨u, hu, rfl⟩; simpa [List.map_map] using hu
  simp [hmem]

private theorem factorizes_map_equiv {posOnly : Bool} {A B : Type*} (e : A ≃ B)
    {C : Set (List A)} {P Q : FPS A ℤ} (h : Factorizes posOnly C P Q) :
    Factorizes posOnly (List.map e '' C) (mapEquivFPS e P) (mapEquivFPS e Q) := by
  refine ⟨⟨mapEquivFPS_isPoly e h.1.polyP, mapEquivFPS_isPoly e h.1.polyQ,
    by simpa using h.1.nilP, by simpa using h.1.nilQ, ?_⟩, fun hp => ?_⟩
  · have h1 := congrArg (mapEquivFPS e) h.1.eq
    rw [mapEquivFPS_sub, mapEquivFPS_char, mapEquivFPS_one,
      mapEquivFPS_mul, mapEquivFPS_mul, mapEquivFPS_sub, mapEquivFPS_alpha, mapEquivFPS_one] at h1
    exact h1
  · obtain ⟨hP, hQ⟩ := h.2 hp
    exact ⟨fun w => hP _, fun w => hQ _⟩

private theorem isMaximalCode_map_equiv {A B : Type*} (e : A ≃ B) {C : Set (List A)}
    (hC : IsMaximalCode C) : IsMaximalCode (List.map e '' C) := by
  refine ⟨hC.isCode.image_map e.injective, fun C' hC' hsub => ?_⟩
  have hpre : IsCode (List.map e.symm '' C') := hC'.image_map e.symm.injective
  have hC_sub : C ⊆ List.map e.symm '' C' := by
    intro w hw
    exact ⟨w.map e, hsub ⟨w, hw, rfl⟩, by simp [List.map_map]⟩
  have heq := hC.2 _ hpre hC_sub
  ext w
  constructor
  · intro hw
    have hw' : w.map e.symm ∈ List.map e.symm '' C' := ⟨w, hw, rfl⟩
    rw [heq] at hw'
    exact ⟨w.map e.symm, hw', by simp [List.map_map]⟩
  · exact fun hw => hsub hw

private theorem isPrefixCode_map_equiv {A B : Type*} (e : A ≃ B) {C : Set (List A)}
    (hC : IsPrefixCode C) : IsPrefixCode (List.map e '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; simpa using hC.1 x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨s, hs⟩
    have hpref : x <+: y := by
      refine ⟨s.map e.symm, ?_⟩
      have h1 := congrArg (List.map e.symm) hs
      simpa [List.map_map] using h1
    rw [hC.2 x hx y hy hpref]

private theorem isSuffixCode_map_equiv {A B : Type*} (e : A ≃ B) {C : Set (List A)}
    (hC : IsSuffixCode C) : IsSuffixCode (List.map e '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; simpa using hC.1 x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨p, hp⟩
    have hsuf : x <:+ y := by
      refine ⟨p.map e.symm, ?_⟩
      have h1 := congrArg (List.map e.symm) hp
      simpa [List.map_map] using h1
    rw [hC.2 x hx y hy hsuf]

universe u v

private theorem generated_map_equiv_mp {posOnly : Bool} {A : Type u} {C : Set (List A)}
    (h : Generated posOnly C) :
    ∀ {B : Type v} (e : A ≃ B), Generated posOnly (List.map e '' C) := by
  induction h with
  | basePrefix hfin hmax hpref =>
    intro B e
    exact Generated.basePrefix (hfin.image (List.map e)) (isMaximalCode_map_equiv e hmax)
      (isPrefixCode_map_equiv e hpref)
  | baseSuffix hfin hmax hsuf =>
    intro B e
    exact Generated.baseSuffix (hfin.image (List.map e)) (isMaximalCode_map_equiv e hmax)
      (isSuffixCode_map_equiv e hsuf)
  | @comp A T φ hφ X hX hY ihX ihY =>
    intro B e
    have : Finite T := hX.finite_alphabet
    let T' : Type v := ULift.{v} (Fin (Nat.card T))
    have eT0 : T ≃ Fin (Nat.card T) := Finite.equivFin T
    let eT : T ≃ T' := eT0.trans Equiv.ulift.symm
    let φ' : T' → List B := fun t' => (φ (eT.symm t')).map e
    have hφ' : Function.Injective φ' := by
      intro t₁ t₂ ht
      have h1 := List.map_injective_iff.mpr e.injective ht
      exact eT.symm.injective (hφ h1)
    have hX' : Generated posOnly (List.map eT '' X) := ihX eT
    have hY' : Generated posOnly (Set.range φ') := by
      have hrange : Set.range φ' = List.map e '' Set.range φ := by
        ext u
        simp only [Set.mem_range, Set.mem_image, φ']
        constructor
        · rintro ⟨t', rfl⟩
          exact ⟨φ (eT.symm t'), ⟨eT.symm t', rfl⟩, rfl⟩
        · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
          exact ⟨eT t, by simp⟩
      rw [hrange]
      exact ihY e
    have himg : List.map e '' (wordLift φ '' X) = wordLift φ' '' (List.map eT '' X) := by
      ext u
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨ws, hws, rfl⟩, rfl⟩
        refine ⟨ws.map eT, ⟨ws, hws, rfl⟩, ?_⟩
        simp [wordLift, List.map_flatten, List.map_map, Function.comp_def, φ']
      · rintro ⟨_, ⟨ws', hws', rfl⟩, rfl⟩
        refine ⟨wordLift φ ws', ⟨ws', hws', rfl⟩, ?_⟩
        simp [wordLift, List.map_flatten, List.map_map, Function.comp_def, φ']
    rw [himg]
    exact Generated.comp φ' hφ' hX' hY'
  | @substRight A C' D w hw hC' hD hfact ihC' ihD =>
    intro B e
    rcases hfact with ⟨P', P_D, S, hC'fact, hDfact⟩
    have himg : List.map e '' ((C' \ {w}) ∪ (fun d => w ++ d) '' D) =
        (List.map e '' C' \ {w.map e}) ∪ (fun d => w.map e ++ d) '' (List.map e '' D) := by
      ext u
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, (⟨hx, hne⟩ | ⟨d, hd, rfl⟩), rfl⟩
        · exact Or.inl ⟨⟨x, hx, rfl⟩, fun h => hne (List.map_injective_iff.mpr e.injective h)⟩
        · exact Or.inr ⟨d.map e, ⟨d, hd, rfl⟩, by simp⟩
      · rintro (⟨⟨x, hx, rfl⟩, hne⟩ | ⟨d, ⟨y, hy, rfl⟩, rfl⟩)
        · exact ⟨x, Or.inl ⟨hx, fun h => hne (by rw [h])⟩, rfl⟩
        · exact ⟨w ++ y, Or.inr ⟨y, hy, rfl⟩, by simp⟩
    rw [himg]
    exact Generated.substRight ⟨w, hw, rfl⟩ (ihC' e) (ihD e)
      ⟨mapEquivFPS e P', mapEquivFPS e P_D, mapEquivFPS e S,
        factorizes_map_equiv e hC'fact, factorizes_map_equiv e hDfact⟩
  | @substLeft A C' D w hw hC' hD hfact ihC' ihD =>
    intro B e
    rcases hfact with ⟨P, S', S_D, hC'fact, hDfact⟩
    have himg : List.map e '' ((C' \ {w}) ∪ (fun d => d ++ w) '' D) =
        (List.map e '' C' \ {w.map e}) ∪ (fun d => d ++ w.map e) '' (List.map e '' D) := by
      ext u
      simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, (⟨hx, hne⟩ | ⟨d, hd, rfl⟩), rfl⟩
        · exact Or.inl ⟨⟨x, hx, rfl⟩, fun h => hne (List.map_injective_iff.mpr e.injective h)⟩
        · exact Or.inr ⟨d.map e, ⟨d, hd, rfl⟩, by simp⟩
      · rintro (⟨⟨x, hx, rfl⟩, hne⟩ | ⟨d, ⟨y, hy, rfl⟩, rfl⟩)
        · exact ⟨x, Or.inl ⟨hx, fun h => hne (by rw [h])⟩, rfl⟩
        · exact ⟨y ++ w, Or.inr ⟨y, hy, rfl⟩, by simp⟩
    rw [himg]
    exact Generated.substLeft ⟨w, hw, rfl⟩ (ihC' e) (ihD e)
      ⟨mapEquivFPS e P, mapEquivFPS e S', mapEquivFPS e S_D,
        factorizes_map_equiv e hC'fact, factorizes_map_equiv e hDfact⟩

theorem Generated.map_equiv {posOnly : Bool} {A B : Type*} (e : A ≃ B) {C : Set (List A)} :
    Generated posOnly (List.map e '' C) ↔ Generated posOnly C :=
  ⟨fun h => by
    have himg : List.map e.symm '' (List.map e '' C) = C := by
      ext w
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨u, hu, rfl⟩; simpa [List.map_map] using hu
      · intro hw; exact ⟨w, hw, by simp [List.map_map]⟩
    rw [← himg]
    exact generated_map_equiv_mp h e.symm,
   fun h => generated_map_equiv_mp h e⟩

private theorem restrictRingHom_char_int {A B : Type*} (ι : A → B) (C : Set (List B)) :
    FPS.restrictRingHom ι (FPS.char C : FPS B ℤ) = FPS.char (List.map ι ⁻¹' C) := by
  classical
  ext w
  rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
  rfl

private theorem restrictRingHom_alpha_int {A B : Type*} (ι : A → B) :
    FPS.restrictRingHom ι (FPS.alpha B : FPS B ℤ) = FPS.alpha A := by
  ext w
  simp [FPS.restrictRingHom_coeff, FPS.alpha_coeff]

private theorem factorizes_restrict_inj {posOnly : Bool} {A B : Type*}
    {ι : A → B} (hι : Function.Injective ι) {C : Set (List B)} {P Q : FPS B ℤ}
    (h : Factorizes posOnly C P Q) :
    Factorizes posOnly (List.map ι ⁻¹' C) (FPS.restrictRingHom ι P) (FPS.restrictRingHom ι Q) := by
  refine ⟨⟨h.1.polyP.restrictRingHom hι, h.1.polyQ.restrictRingHom hι,
    by simpa using h.1.nilP, by simpa using h.1.nilQ, ?_⟩, fun hp => ?_⟩
  · have hres := congrArg (FPS.restrictRingHom ι) h.1.eq
    rw [map_sub, map_one, map_mul, map_mul, map_sub, map_one,
      restrictRingHom_char_int, restrictRingHom_alpha_int] at hres
    exact hres
  · obtain ⟨hP, hQ⟩ := h.2 hp
    exact ⟨fun w => hP _, fun w => hQ _⟩

private theorem generated_restrict_inj_aux {posOnly : Bool} {B : Type v} {C : Set (List B)}
    (h : Generated posOnly C) :
    ∀ {A : Type u} (ι : A → B), Function.Injective ι → Generated posOnly (List.map ι ⁻¹' C) := by
  induction h with
  | @basePrefix B C hfin hmax hpref =>
    intro A ι hι
    have : Finite B := finite_alphabet_of_finite_isMaximalCode hfin hmax
    have : Fintype B := Fintype.ofFinite B
    have : Finite A := Finite.of_injective ι hι
    have : Fintype A := Fintype.ofFinite A
    obtain ⟨hCBfin, hCBmax, _⟩ := reutenauer_subalphabet_inj hι hmax hfin
    have hCBpref : IsPrefixCode (List.map ι ⁻¹' C) := by
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · intro hnil
        subst hnil
        exact hpref.1 [] (by simpa using hx) rfl
      · exact List.map_injective_iff.mpr hι (hpref.2 (x.map ι) hx (y.map ι) hy (hxy.map ι))
    exact Generated.basePrefix hCBfin hCBmax hCBpref
  | @baseSuffix B C hfin hmax hsuf =>
    intro A ι hι
    have : Finite B := finite_alphabet_of_finite_isMaximalCode hfin hmax
    have : Fintype B := Fintype.ofFinite B
    have : Finite A := Finite.of_injective ι hι
    have : Fintype A := Fintype.ofFinite A
    obtain ⟨hCBfin, hCBmax, _⟩ := reutenauer_subalphabet_inj hι hmax hfin
    have hCBsuf : IsSuffixCode (List.map ι ⁻¹' C) := by
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · intro hnil
        subst hnil
        exact hsuf.1 [] (by simpa using hx) rfl
      · exact List.map_injective_iff.mpr hι (hsuf.2 (x.map ι) hx (y.map ι) hy (hxy.map ι))
    exact Generated.baseSuffix hCBfin hCBmax hCBsuf
  | @comp B T φ hφ X hX hY ihX ihY =>
    intro A ι hι
    have : Finite T := hX.finite_alphabet
    let T' : Type v := {t : T // ∀ b ∈ φ t, b ∈ Set.range ι}
    have : Finite T' := inferInstance
    let T'' : Type u := ULift.{u} (Fin (Nat.card T'))
    have eT0 : T' ≃ Fin (Nat.card T') := Finite.equivFin T'
    let eT : T'' ≃ T' := Equiv.ulift.trans eT0.symm
    let κ : T'' → T := fun t'' => (eT t'').1
    have hκ : Function.Injective κ := fun t₁ t₂ ht => eT.injective (Subtype.ext ht)
    have hpre_word : ∀ (t : T'), ∃ u : List A, u.map ι = φ t.1 := by
      intro ⟨t, ht⟩
      have aux : ∀ l : List B, (∀ b' ∈ l, b' ∈ Set.range ι) → ∃ u : List A, u.map ι = l := by
        intro l hl
        induction l with
        | nil => exact ⟨[], rfl⟩
        | cons c cs ih =>
          obtain ⟨a', ha'⟩ := hl c (by simp)
          obtain ⟨u', hu'⟩ := ih (fun x hx => hl x (by simp [hx]))
          exact ⟨a' :: u', by simp [ha', hu']⟩
      exact aux (φ t) ht
    choose ψ₀ hψ₀ using hpre_word
    let ψ : T'' → List A := fun t'' => ψ₀ (eT t'')
    have hψ_map : ∀ t'' : T'', (ψ t'').map ι = φ (κ t'') := fun t'' => hψ₀ (eT t'')
    have hψ : Function.Injective ψ := by
      intro t₁ t₂ ht
      have h1 : φ (κ t₁) = φ (κ t₂) := by rw [← hψ_map t₁, ← hψ_map t₂, ht]
      exact hκ (hφ h1)
    have hrange : Set.range ψ = List.map ι ⁻¹' Set.range φ := by
      ext u
      simp only [Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨t'', rfl⟩
        exact ⟨κ t'', (hψ_map t'').symm⟩
      · rintro ⟨t, ht⟩
        have ht' : ∀ b ∈ φ t, b ∈ Set.range ι := by
          intro b hb
          rw [ht] at hb
          rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
          exact Set.mem_range_self a
        let t'' := eT.symm ⟨t, ht'⟩
        refine ⟨t'', List.map_injective_iff.mpr hι ?_⟩
        rw [hψ_map t'']
        change φ (eT (eT.symm ⟨t, ht'⟩)).1 = u.map ι
        rw [Equiv.apply_symm_apply]
        exact ht
    have hpre_eq : List.map ι ⁻¹' (wordLift φ '' X) = wordLift ψ '' (List.map κ ⁻¹' X) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨xs, hxs, hflat⟩
        have hxs' : ∀ t ∈ xs, ∀ b ∈ φ t, b ∈ Set.range ι := by
          intro t ht b hb
          have hb_flat : b ∈ wordLift φ xs := by
            rw [wordLift, List.mem_flatten]
            exact ⟨φ t, List.mem_map.mpr ⟨t, ht, rfl⟩, hb⟩
          rw [hflat] at hb_flat
          rcases List.mem_map.mp hb_flat with ⟨a, _, rfl⟩
          exact Set.mem_range_self a
        have hex : ∀ ys : List T, (∀ t ∈ ys, ∀ b ∈ φ t, b ∈ Set.range ι) →
            ∃ zs : List T'', zs.map κ = ys := by
          intro ys hys
          induction ys with
          | nil => exact ⟨[], rfl⟩
          | cons y ys ih =>
            obtain ⟨zs, hzs⟩ := ih (fun t ht => hys t (by simp [ht]))
            refine ⟨eT.symm ⟨y, hys y (by simp)⟩ :: zs, ?_⟩
            simp [κ, hzs]
        obtain ⟨zs, hzs⟩ := hex xs hxs'
        refine ⟨zs, by simpa [hzs] using hxs, List.map_injective_iff.mpr hι ?_⟩
        have hmap_wl : ∀ zs' : List T'', (wordLift ψ zs').map ι = wordLift φ (zs'.map κ) := by
          intro zs'
          induction zs' with
          | nil => simp
          | cons t'' ts ih =>
            simp only [wordLift_cons, List.map_append, hψ_map, List.map_cons, ih]
        rw [hmap_wl zs, hzs, hflat]
      · rintro ⟨zs, hzs, rfl⟩
        refine ⟨zs.map κ, hzs, ?_⟩
        clear hzs
        induction zs with
        | nil => simp
        | cons t'' ts ih =>
          simp only [wordLift_cons, List.map_append, hψ_map, List.map_cons, ih]
    rw [hpre_eq]
    exact Generated.comp ψ hψ (ihX κ hκ) (hrange ▸ ihY ι hι)
  | @substRight B C' D w hw hC' hD hfact ihC' ihD =>
    intro A ι hι
    rcases hfact with ⟨P', P_D, S, hC'fact, hDfact⟩
    by_cases hw_im : ∃ w₀ : List A, w₀.map ι = w
    · rcases hw_im with ⟨w₀, rfl⟩
      have hw₀ : w₀ ∈ List.map ι ⁻¹' C' := hw
      have hpre : List.map ι ⁻¹' ((C' \ {w₀.map ι}) ∪ (fun d => w₀.map ι ++ d) '' D) =
          ((List.map ι ⁻¹' C') \ {w₀}) ∪ (fun d₀ => w₀ ++ d₀) '' (List.map ι ⁻¹' D) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_image]
        constructor
        · rintro (⟨hu, hne⟩ | ⟨d, hd, hu⟩)
          · exact Or.inl ⟨hu, fun h => hne (by rw [h])⟩
          · refine Or.inr ⟨u.drop w₀.length, ?_, ?_⟩
            · have hdrop : (w₀.map ι ++ d).drop w₀.length = d := by
                have hlen : (w₀.map ι).length = w₀.length := List.length_map ι
                rw [← hlen, List.drop_left]
              have hu_drop := congrArg (List.drop w₀.length) hu
              rw [hdrop, ← List.map_drop] at hu_drop
              simpa [hu_drop] using hd
            · have htake : u.take w₀.length = w₀ := by
                apply List.map_injective_iff.mpr hι
                rw [List.map_take]
                calc (u.map ι).take w₀.length
                    = (w₀.map ι ++ d).take (w₀.map ι).length := by rw [hu, List.length_map]
                  _ = w₀.map ι := List.take_left
              conv_rhs => rw [← List.take_append_drop w₀.length u, htake]
        · rintro (⟨hu, hne⟩ | ⟨d₀, hd₀, rfl⟩)
          · exact Or.inl ⟨hu, fun h => hne (List.map_injective_iff.mpr hι h)⟩
          · exact Or.inr ⟨d₀.map ι, hd₀, by simp⟩
      rw [hpre]
      exact Generated.substRight hw₀ (ihC' ι hι) (ihD ι hι)
        ⟨FPS.restrictRingHom ι P', FPS.restrictRingHom ι P_D, FPS.restrictRingHom ι S,
          factorizes_restrict_inj hι hC'fact, factorizes_restrict_inj hι hDfact⟩
    · have hpre : List.map ι ⁻¹' ((C' \ {w}) ∪ (fun d => w ++ d) '' D) = List.map ι ⁻¹' C' := by
        ext u
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_image]
        constructor
        · rintro (⟨hu, _⟩ | ⟨d, _, hu⟩)
          · exact hu
          · exfalso
            apply hw_im
            refine ⟨u.take w.length, ?_⟩
            rw [List.map_take]
            have htake := congrArg (List.take w.length) hu
            rw [List.take_left] at htake
            exact htake.symm
        · intro hu
          exact Or.inl ⟨hu, fun h => hw_im ⟨u, h⟩⟩
      rw [hpre]
      exact ihC' ι hι
  | @substLeft B C' D w hw hC' hD hfact ihC' ihD =>
    intro A ι hι
    rcases hfact with ⟨P, S', S_D, hC'fact, hDfact⟩
    by_cases hw_im : ∃ w₀ : List A, w₀.map ι = w
    · rcases hw_im with ⟨w₀, rfl⟩
      have hw₀ : w₀ ∈ List.map ι ⁻¹' C' := hw
      have hpre : List.map ι ⁻¹' ((C' \ {w₀.map ι}) ∪ (fun d => d ++ w₀.map ι) '' D) =
          ((List.map ι ⁻¹' C') \ {w₀}) ∪ (fun d₀ => d₀ ++ w₀) '' (List.map ι ⁻¹' D) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_image]
        constructor
        · rintro (⟨hu, hne⟩ | ⟨d, hd, hu⟩)
          · exact Or.inl ⟨hu, fun h => hne (by rw [h])⟩
          · have hlen_d : d.length ≤ u.length := by
              have hlen := congrArg List.length hu
              simp only [List.length_map, List.length_append] at hlen
              omega
            have hlen_u : u.length = d.length + w₀.length := by
              have hlen := congrArg List.length hu
              simp only [List.length_map, List.length_append] at hlen
              exact hlen.symm
            refine Or.inr ⟨u.take (u.length - w₀.length), ?_, ?_⟩
            · have hlen_eq : u.length - w₀.length = d.length := by omega
              have hu_take : (u.take (u.length - w₀.length)).map ι = d := by
                calc (u.take (u.length - w₀.length)).map ι
                    = (u.map ι).take d.length := by rw [← List.map_take, hlen_eq]
                  _ = (d ++ w₀.map ι).take d.length := by rw [hu]
                  _ = d := List.take_left
              change (u.take (u.length - w₀.length)).map ι ∈ D
              rw [hu_take]
              exact hd
            · have hdrop : u.drop (u.length - w₀.length) = w₀ := by
                apply List.map_injective_iff.mpr hι
                rw [List.map_drop]
                have hlen_eq : u.length - w₀.length = d.length := by omega
                calc (u.map ι).drop (u.length - w₀.length)
                    = (d ++ w₀.map ι).drop d.length := by rw [hu, hlen_eq]
                  _ = w₀.map ι := List.drop_left
              conv_rhs => rw [← List.take_append_drop (u.length - w₀.length) u, hdrop]
        · rintro (⟨hu, hne⟩ | ⟨d₀, hd₀, rfl⟩)
          · exact Or.inl ⟨hu, fun h => hne (List.map_injective_iff.mpr hι h)⟩
          · exact Or.inr ⟨d₀.map ι, hd₀, by simp⟩
      rw [hpre]
      exact Generated.substLeft hw₀ (ihC' ι hι) (ihD ι hι)
        ⟨FPS.restrictRingHom ι P, FPS.restrictRingHom ι S', FPS.restrictRingHom ι S_D,
          factorizes_restrict_inj hι hC'fact, factorizes_restrict_inj hι hDfact⟩
    · have hpre : List.map ι ⁻¹' ((C' \ {w}) ∪ (fun d => d ++ w) '' D) = List.map ι ⁻¹' C' := by
        ext u
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_image]
        constructor
        · rintro (⟨hu, _⟩ | ⟨d, _, hu⟩)
          · exact hu
          · exfalso
            apply hw_im
            have hlen_eq : u.length = d.length + w.length := by
              have hlen := congrArg List.length hu
              simp only [List.length_map, List.length_append] at hlen
              exact hlen.symm
            refine ⟨u.drop d.length, ?_⟩
            rw [List.map_drop]
            have hdrop := congrArg (List.drop d.length) hu
            rw [List.drop_left] at hdrop
            exact hdrop.symm
        · intro hu
          exact Or.inl ⟨hu, fun h => hw_im ⟨u, h⟩⟩
      rw [hpre]
      exact ihC' ι hι

theorem Generated.restrict_inj {posOnly : Bool} {A B : Type*}
    {ι : A → B} (hι : Function.Injective ι) {C : Set (List B)} :
    Generated posOnly C → Generated posOnly (List.map ι ⁻¹' C) :=
  fun h => generated_restrict_inj_aux h ι hι

end GeneratedProperties

section SparseVerifier

/-- Computable sparse polynomial representation over `A` with integer coefficients. -/
abbrev SparsePoly (A : Type*) := List (List A × ℤ)

/-- Lexicographic comparison on lists from a letter comparator `cmpA`. -/
def listCmp {A : Type*} (cmpA : A → A → Ordering) : List A → List A → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match cmpA x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => listCmp cmpA xs ys

theorem listCmp_eq {A : Type*} {cmpA : A → A → Ordering}
    (heq : ∀ x y, cmpA x y = .eq → x = y) :
    ∀ u v : List A, listCmp cmpA u v = .eq → u = v := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons _ _ => simp [listCmp] at hv
  | cons x xs ih =>
    intro v hv
    cases v with
    | nil => simp [listCmp] at hv
    | cons y ys =>
      simp only [listCmp] at hv
      cases hxy : cmpA x y with
      | lt => rw [hxy] at hv; simp at hv
      | gt => rw [hxy] at hv; simp at hv
      | eq =>
        rw [hxy] at hv
        rw [heq x y hxy, ih ys hv]

/-- Letter comparator on `BinLet`. -/
def cmpBinLet : BinLet → BinLet → Ordering
  | .a, .a => .eq
  | .b, .b => .eq
  | .a, .b => .lt
  | .b, .a => .gt

theorem cmpBinLet_eq (x y : BinLet) (h : cmpBinLet x y = .eq) : x = y := by
  cases x <;> cases y <;> simp [cmpBinLet] at h ⊢

/-- Letter comparator on `Fin n`. -/
def cmpFin (n : ℕ) (x y : Fin n) : Ordering :=
  compare x.val y.val

theorem cmpFin_eq (n : ℕ) (x y : Fin n) (h : cmpFin n x y = .eq) : x = y :=
  Fin.ext (Nat.compare_eq_eq.mp h)

/-- Evaluates a sparse word polynomial at a word `w`. -/
def evalSparse {A : Type*} [DecidableEq A] (p : SparsePoly A) (w : List A) : ℤ :=
  match p with
  | [] => 0
  | (u, c) :: rest => (if u = w then c else 0) + evalSparse rest w

@[simp]
theorem evalSparse_nil {A : Type*} [DecidableEq A] (w : List A) :
    evalSparse ([] : SparsePoly A) w = 0 := rfl

@[simp]
theorem evalSparse_cons {A : Type*} [DecidableEq A] (u : List A) (c : ℤ)
    (p : SparsePoly A) (w : List A) :
    evalSparse ((u, c) :: p) w = (if u = w then c else 0) + evalSparse p w := rfl

theorem evalSparse_append {A : Type*} [DecidableEq A] (p q : SparsePoly A) (w : List A) :
    evalSparse (p ++ q) w = evalSparse p w + evalSparse q w := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    simp only [List.cons_append, evalSparse_cons, ih, add_assoc]

/-- Interprets a sparse polynomial as an `FPS A ℤ`. -/
noncomputable def sparseToFPS {A : Type*} [DecidableEq A] (p : SparsePoly A) : FPS A ℤ :=
  ⟨evalSparse p⟩

@[simp]
theorem sparseToFPS_coeff {A : Type*} [DecidableEq A] (p : SparsePoly A) (w : List A) :
    (sparseToFPS p).coeff w = evalSparse p w := rfl

@[simp]
theorem sparseToFPS_nil {A : Type*} [DecidableEq A] :
    (sparseToFPS ([] : SparsePoly A)) = 0 := by
  ext w; simp

theorem sparseToFPS_cons {A : Type*} [DecidableEq A] (u : List A) (c : ℤ) (p : SparsePoly A) :
    sparseToFPS ((u, c) :: p) = FPS.single u c + sparseToFPS p := by
  ext w
  classical
  by_cases h : w = u
  · subst h; simp
  · simp [h, Ne.symm h]

theorem sparseToFPS_append {A : Type*} [DecidableEq A] (p q : SparsePoly A) :
    sparseToFPS (p ++ q) = sparseToFPS p + sparseToFPS q := by
  ext w
  simp [evalSparse_append]

theorem sparseToFPS_isPoly {A : Type*} [DecidableEq A] (p : SparsePoly A) :
    (sparseToFPS p).IsPoly := by
  induction p with
  | nil => simpa using FPS.isPoly_zero
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    rw [sparseToFPS_cons]
    exact (FPS.isPoly_single u c).add ih

/-- Sparse unit polynomial `1`. -/
def sparseOne {A : Type*} : SparsePoly A := [([], 1)]

/-- Sparse monomial `c • w`. -/
def sparseSingle {A : Type*} (w : List A) (c : ℤ) : SparsePoly A := [(w, c)]

/-- Sparse polynomial addition. -/
def sparseAdd {A : Type*} (p q : SparsePoly A) : SparsePoly A := p ++ q

/-- Sparse polynomial negation. -/
def sparseNeg {A : Type*} (p : SparsePoly A) : SparsePoly A :=
  p.map (fun x => (x.1, -x.2))

/-- Sparse polynomial subtraction. -/
def sparseSub {A : Type*} (p q : SparsePoly A) : SparsePoly A :=
  sparseAdd p (sparseNeg q)

/-- Sparse polynomial multiplication. -/
def sparseMul {A : Type*} (p q : SparsePoly A) : SparsePoly A :=
  p.flatMap (fun x => q.map (fun y => (x.1 ++ y.1, x.2 * y.2)))

@[simp]
theorem sparseToFPS_one {A : Type*} [DecidableEq A] :
    sparseToFPS (sparseOne : SparsePoly A) = 1 := by
  rw [sparseOne, sparseToFPS_cons, sparseToFPS_nil, add_zero, FPS.single_nil_one]

@[simp]
theorem sparseToFPS_single {A : Type*} [DecidableEq A] (w : List A) (c : ℤ) :
    sparseToFPS (sparseSingle w c) = FPS.single w c := by
  rw [sparseSingle, sparseToFPS_cons, sparseToFPS_nil, add_zero]

theorem sparseToFPS_add {A : Type*} [DecidableEq A] (p q : SparsePoly A) :
    sparseToFPS (sparseAdd p q) = sparseToFPS p + sparseToFPS q :=
  sparseToFPS_append p q

theorem sparseToFPS_neg {A : Type*} [DecidableEq A] (p : SparsePoly A) :
    sparseToFPS (sparseNeg p) = -sparseToFPS p := by
  induction p with
  | nil => simp [sparseNeg]
  | cons hd tl ih =>
    rcases hd with ⟨u, c⟩
    simp only [sparseNeg, List.map_cons, sparseToFPS_cons, neg_add]
    have hneg : FPS.single u (-c) = -(FPS.single u c : FPS A ℤ) := by
      classical
      ext w
      by_cases hw : w = u <;> simp [hw]
    rw [hneg, ← ih]
    rfl

theorem sparseToFPS_sub {A : Type*} [DecidableEq A] (p q : SparsePoly A) :
    sparseToFPS (sparseSub p q) = sparseToFPS p - sparseToFPS q := by
  rw [sparseSub, sparseToFPS_add, sparseToFPS_neg, sub_eq_add_neg]

theorem sparseToFPS_mul {A : Type*} [DecidableEq A] (p q : SparsePoly A) :
    sparseToFPS (sparseMul p q) = sparseToFPS p * sparseToFPS q := by
  have hrow : ∀ (u : List A) (c : ℤ) (l : SparsePoly A),
      sparseToFPS (l.map (fun y => (u ++ y.1, c * y.2))) = FPS.single u c * sparseToFPS l := by
    intro u c l
    induction l with
    | nil => simp
    | cons y ys ih =>
      rcases y with ⟨v, d⟩
      simp only [List.map_cons, sparseToFPS_cons, ih, mul_add, FPS.single_mul_single]
  induction p with
  | nil => simp [sparseMul]
  | cons x xs ih =>
    rcases x with ⟨u, c⟩
    simp only [sparseMul, List.flatMap_cons, sparseToFPS_append, hrow, sparseToFPS_cons, add_mul]
    rw [← ih]
    rfl

/-- Helper for `mergeCombine`, structurally recursive on the second list. -/
def mergeCombineGo {K : Type*} (cmp : K → K → Ordering)
    (recCombine : List (K × ℤ) → List (K × ℤ)) (kx : K) (cx : ℤ) :
    List (K × ℤ) → List (K × ℤ)
  | [] => (kx, cx) :: recCombine []
  | (ky, cy) :: ys =>
    match cmp kx ky with
    | .lt => (kx, cx) :: recCombine ((ky, cy) :: ys)
    | .gt => (ky, cy) :: mergeCombineGo cmp recCombine kx cx ys
    | .eq =>
      let c := cx + cy
      if c = 0 then recCombine ys
      else (kx, c) :: recCombine ys

/-- Structurally recursive merge of two sparse polynomials combining equal keys and dropping zeros. -/
def mergeCombine {K : Type*} (cmp : K → K → Ordering) :
    List (K × ℤ) → List (K × ℤ) → List (K × ℤ)
  | [], ys => ys
  | (kx, cx) :: xs, ys => mergeCombineGo cmp (mergeCombine cmp xs) kx cx ys

private theorem evalSparse_mergeCombine_aux {A : Type*} [DecidableEq A]
    {cmp : List A → List A → Ordering} (heq : ∀ u v, cmp u v = .eq → u = v) :
    ∀ xs ys : SparsePoly A, ∀ w : List A,
      evalSparse (mergeCombine cmp xs ys) w = evalSparse xs w + evalSparse ys w := by
  intro xs
  induction xs with
  | nil => intro ys w; simp [mergeCombine]
  | cons p xs ih =>
    rcases p with ⟨kx, cx⟩
    intro ys w
    simp only [mergeCombine]
    induction ys with
    | nil =>
      simp only [mergeCombineGo, evalSparse_cons, ih [], evalSparse_nil, add_zero]
    | cons q ys ihy =>
      rcases q with ⟨ky, cy⟩
      simp only [mergeCombineGo]
      cases hcmp : cmp kx ky
      · simp only [evalSparse_cons, ih ((ky, cy) :: ys)]
        ring
      · have hxy : kx = ky := heq kx ky hcmp
        subst hxy
        by_cases hc : cx + cy = 0
        · simp only [hc, ↓reduceIte, evalSparse_cons, ih ys]
          split_ifs <;> omega
        · simp only [hc, ↓reduceIte, evalSparse_cons, ih ys]
          split_ifs <;> omega
      · simp only [evalSparse_cons, ihy]
        ring

/-- One pass of pairwise `mergeCombine`. -/
def mergeCombinePairs {K : Type*} (cmp : K → K → Ordering) :
    List (List (K × ℤ)) → List (List (K × ℤ))
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeCombine cmp a b :: mergeCombinePairs cmp rest

private theorem evalSparse_mergeCombinePairs_flatten {A : Type*} [DecidableEq A]
    {cmp : List A → List A → Ordering} (heq : ∀ u v, cmp u v = .eq → u = v)
    (xss : List (SparsePoly A)) (w : List A) :
    evalSparse (mergeCombinePairs cmp xss).flatten w = evalSparse xss.flatten w := by
  match xss with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [mergeCombinePairs, List.flatten_cons, evalSparse_append,
      evalSparse_mergeCombine_aux heq, evalSparse_mergeCombinePairs_flatten heq rest, add_assoc]

/-- Fuel-bounded structurally recursive bottom-up merge-combine sort. -/
def mergeCombineAll {K : Type*} (cmp : K → K → Ordering) :
    ℕ → List (List (K × ℤ)) → List (K × ℤ)
  | _, [] => []
  | _, [a] => a
  | 0, xss => xss.flatten
  | fuel + 1, xss => mergeCombineAll cmp fuel (mergeCombinePairs cmp xss)

private theorem evalSparse_mergeCombineAll {A : Type*} [DecidableEq A]
    {cmp : List A → List A → Ordering} (heq : ∀ u v, cmp u v = .eq → u = v)
    (fuel : ℕ) (xss : List (SparsePoly A)) (w : List A) :
    evalSparse (mergeCombineAll cmp fuel xss) w = evalSparse xss.flatten w := by
  induction fuel generalizing xss with
  | zero =>
    cases xss with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [mergeCombineAll]
      | cons b rest' => rfl
  | succ fuel ih =>
    cases xss with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [mergeCombineAll]
      | cons b rest' =>
        simp only [mergeCombineAll]
        rw [ih (mergeCombinePairs cmp (a :: b :: rest')),
          evalSparse_mergeCombinePairs_flatten heq]

/-- Sort, drop zero entries, and combine duplicate keys in a sparse polynomial. -/
def sortCombine {K : Type*} (cmp : K → K → Ordering) (xs : List (K × ℤ)) : List (K × ℤ) :=
  let nz := xs.filter (fun p => p.2 != 0)
  mergeCombineAll cmp nz.length (nz.map (fun x => [x]))

private theorem evalSparse_filter_ne_zero {A : Type*} [DecidableEq A]
    (xs : SparsePoly A) (w : List A) :
    evalSparse (xs.filter (fun p => p.2 != 0)) w = evalSparse xs w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨u, c⟩
    simp only [List.filter_cons]
    by_cases hc : c = 0
    · subst hc; simp [ih]
    · have hne : (c != 0) = true := bne_iff_ne.mpr hc
      simp [hne, ih]

theorem evalSparse_sortCombine {A : Type*} [DecidableEq A] {cmp : List A → List A → Ordering}
    (heq : ∀ u v, cmp u v = .eq → u = v) (xs : SparsePoly A) (w : List A) :
    evalSparse (sortCombine cmp xs) w = evalSparse xs w := by
  have hflat : ∀ ys : SparsePoly A, (ys.map (fun x => [x])).flatten = ys := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih => simp [ih]
  rw [sortCombine, evalSparse_mergeCombineAll heq, hflat, evalSparse_filter_ne_zero]

private theorem evalSparse_eq_zero_of_not_mem {A : Type*} [DecidableEq A]
    {t : SparsePoly A} {w : List A} (hnot : w ∉ t.map Prod.fst) :
    evalSparse t w = 0 := by
  induction t with
  | nil => rfl
  | cons p ts ih =>
    rcases p with ⟨u, c⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [evalSparse_cons, ite_eq_right (Ne.symm hnot.1), zero_add]
    exact ih hnot.2

private theorem evalSparse_eq_of_mem_nodup {A : Type*} [DecidableEq A]
    {t : SparsePoly A} (hnodup : (t.map Prod.fst).Nodup)
    {w : List A} {c : ℤ} (hm : (w, c) ∈ t) :
    evalSparse t w = c := by
  induction t with
  | nil => simp at hm
  | cons p ts ih =>
    rcases p with ⟨u, d⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.mem_cons] at hm
    rcases hm with h | hm
    · cases h
      have hnot : w ∉ ts.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨q, hq, hqw⟩
        exact hnodup.1 ⟨q, hq, hqw⟩
      simp [evalSparse_eq_zero_of_not_mem hnot]
    · have hu : u ≠ w := by
        intro heq
        apply hnodup.1
        exact ⟨(w, c), hm, heq.symm⟩
      simp [ite_eq_right hu, ih hnodup.2 hm]

theorem sparseToFPS_alpha_eq {A : Type*} [DecidableEq A]
    {alphaList : List A} (hmem : ∀ c : A, c ∈ alphaList) (hnodup : alphaList.Nodup) :
    sparseToFPS (alphaList.map (fun c => ([c], (1 : ℤ)))) = FPS.alpha A := by
  ext w
  rw [sparseToFPS_coeff, FPS.alpha_coeff]
  have hmap_nodup : ((alphaList.map (fun c => ([c], (1 : ℤ)))).map Prod.fst).Nodup := by
    have hinj : Function.Injective (fun c : A => [c]) := fun _ _ h => (List.singleton_inj).mp h
    simpa [List.map_map, Function.comp_def] using hnodup.map hinj
  cases w with
  | nil =>
    have hnot : ([] : List A) ∉ (alphaList.map (fun c => ([c], (1 : ℤ)))).map Prod.fst := by
      simp [List.map_map, Function.comp_def]
    rw [evalSparse_eq_zero_of_not_mem hnot]
    simp
  | cons a rest =>
    cases rest with
    | nil =>
      have hm : ([a], (1 : ℤ)) ∈ alphaList.map (fun c => ([c], (1 : ℤ))) :=
        List.mem_map.mpr ⟨a, hmem a, rfl⟩
      rw [evalSparse_eq_of_mem_nodup hmap_nodup hm]
      simp
    | cons b bs =>
      have hnot : (a :: b :: bs) ∉ (alphaList.map (fun c => ([c], (1 : ℤ)))).map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [evalSparse_eq_zero_of_not_mem hnot]
      simp

theorem sparseToFPS_listChar_eq {A : Type*} [DecidableEq A]
    {L : List (List A)} (hnodup : L.Nodup) :
    sparseToFPS (L.map (fun w => (w, (1 : ℤ)))) = FPS.char ({w | w ∈ L} : Set (List A)) := by
  ext w
  rw [sparseToFPS_coeff]
  have hmap_nodup : ((L.map (fun w => (w, (1 : ℤ)))).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hnodup
  by_cases hw : w ∈ L
  · have hm : (w, (1 : ℤ)) ∈ L.map (fun u => (u, (1 : ℤ))) :=
      List.mem_map.mpr ⟨w, hw, rfl⟩
    rw [evalSparse_eq_of_mem_nodup hmap_nodup hm,
      FPS.char_coeff_mem (show w ∈ ({w | w ∈ L} : Set (List A)) from hw)]
  · have hnot : w ∉ (L.map (fun u => (u, (1 : ℤ)))).map Prod.fst := by
      simpa [List.map_map, Function.comp_def] using hw
    rw [evalSparse_eq_zero_of_not_mem hnot,
      FPS.char_coeff_not_mem (show w ∉ ({w | w ∈ L} : Set (List A)) from hw)]

/-- Computes the normalized sparse polynomial `1 + P * (α - 1) * S`. -/
def computeFactorizationPoly {A : Type*} (alphaList : List A) (cmpA : A → A → Ordering)
    (P S : SparsePoly A) : SparsePoly A :=
  let cmp := listCmp cmpA
  let alphaSubOne : SparsePoly A := alphaList.map (fun c => ([c], (1 : ℤ))) ++ [([], -1)]
  let PA := sortCombine cmp (sparseMul P alphaSubOne)
  sortCombine cmp (([], (1 : ℤ)) :: sparseMul PA S)

theorem sparseToFPS_computeFactorizationPoly {A : Type*} [Fintype A] [DecidableEq A]
    (alphaList : List A) (hA_mem : ∀ c : A, c ∈ alphaList) (hA_nodup : alphaList.Nodup)
    (cmpA : A → A → Ordering) (hcmp_eq : ∀ x y, cmpA x y = .eq → x = y)
    (P S : SparsePoly A) :
    sparseToFPS (computeFactorizationPoly alphaList cmpA P S) =
      1 + sparseToFPS P * (FPS.alpha A - 1) * sparseToFPS S := by
  let cmp := listCmp cmpA
  have hlist_eq : ∀ u v, cmp u v = .eq → u = v := listCmp_eq hcmp_eq
  let alphaSubOne : SparsePoly A := alphaList.map (fun c => ([c], (1 : ℤ))) ++ [([], -1)]
  have halphaSubOne : sparseToFPS alphaSubOne = FPS.alpha A - 1 := by
    dsimp [alphaSubOne]
    rw [sparseToFPS_append, sparseToFPS_alpha_eq hA_mem hA_nodup,
      sparseToFPS_cons, sparseToFPS_nil, add_zero]
    ext w
    by_cases hw : w = [] <;> simp [hw]
  let PA := sortCombine cmp (sparseMul P alphaSubOne)
  have hPA : sparseToFPS PA = sparseToFPS P * (FPS.alpha A - 1) := by
    have h1 : sparseToFPS PA = sparseToFPS (sparseMul P alphaSubOne) := by
      ext w
      exact evalSparse_sortCombine hlist_eq _ w
    rw [h1, sparseToFPS_mul, halphaSubOne]
  have hF : sparseToFPS (computeFactorizationPoly alphaList cmpA P S) =
      sparseToFPS (([], (1 : ℤ)) :: sparseMul PA S) := by
    ext w
    exact evalSparse_sortCombine hlist_eq _ w
  rw [hF, sparseToFPS_cons, FPS.single_nil_one, sparseToFPS_mul, hPA]

/-- Computable kernel verifier checking `p = q` in `FPS A ℤ`. -/
def verifySparseEq {A : Type*} (cmpA : A → A → Ordering) (p q : SparsePoly A) : Bool :=
  (sortCombine (listCmp cmpA) (sparseSub p q)).isEmpty

theorem verifySparseEq_sound {A : Type*} [DecidableEq A]
    (cmpA : A → A → Ordering) (hcmp_eq : ∀ x y, cmpA x y = .eq → x = y)
    (p q : SparsePoly A) (hver : verifySparseEq cmpA p q = true) :
    sparseToFPS p = sparseToFPS q := by
  have hempty : sortCombine (listCmp cmpA) (sparseSub p q) = [] := by
    simpa [verifySparseEq, List.isEmpty_iff] using hver
  have hzero : sparseToFPS (sparseSub p q) = 0 := by
    ext w
    rw [sparseToFPS_coeff, ← evalSparse_sortCombine (listCmp_eq hcmp_eq) (sparseSub p q) w, hempty]
    rfl
  rw [sparseToFPS_sub, sub_eq_zero] at hzero
  exact hzero

/-- Computable kernel verifier checking that `C_list` has no duplicates and
`1 + P * (α - 1) * S = char C_list`. -/
def verifyFactorization01 {A : Type*} [DecidableEq A]
    (alphaList : List A) (cmpA : A → A → Ordering)
    (C_list : List (List A)) (P S : SparsePoly A) : Bool :=
  decide C_list.Nodup &&
    verifySparseEq cmpA (computeFactorizationPoly alphaList cmpA P S)
      (C_list.map (fun w => (w, (1 : ℤ))))

theorem verifyFactorization01_sound {A : Type*} [Fintype A] [DecidableEq A]
    (alphaList : List A) (hA_mem : ∀ c : A, c ∈ alphaList) (hA_nodup : alphaList.Nodup)
    (cmpA : A → A → Ordering) (hcmp_eq : ∀ x y, cmpA x y = .eq → x = y)
    (C_list : List (List A)) (P S : SparsePoly A)
    (hver : verifyFactorization01 alphaList cmpA C_list P S = true) :
    1 + sparseToFPS P * (FPS.alpha A - 1) * sparseToFPS S =
      FPS.char ({w | w ∈ C_list} : Set (List A)) ∧
    ∀ w : List A, (1 + sparseToFPS P * (FPS.alpha A - 1) * sparseToFPS S).coeff w =
      if w ∈ C_list then 1 else 0 := by
  simp only [verifyFactorization01, Bool.and_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨hnodup, heq_check⟩
  have heq := verifySparseEq_sound cmpA hcmp_eq _ _ heq_check
  rw [sparseToFPS_computeFactorizationPoly alphaList hA_mem hA_nodup cmpA hcmp_eq P S,
    sparseToFPS_listChar_eq hnodup] at heq
  refine ⟨heq, fun w => ?_⟩
  rw [heq]
  by_cases hw : w ∈ C_list
  · simp [hw]
  · simp [hw]

end SparseVerifier

end DeFeliceLetterCode
