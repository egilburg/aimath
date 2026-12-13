import FourWordCompletion

/-!
# Statement check — `FourWordCompletion`

Independent restatements of the endpoints of "A sharp four-word obstruction to positive code
completion". Each `example` writes the claim with the project
predicates unfolded to lists, sets, concatenation and unique existence, and is discharged by
the library theorem. A mismatch between a library statement and its paper reading would make
the corresponding `example` fail to elaborate.

From the packaged Lean project, run `lake env lean -DwarningAsError=true StatementCheck.lean`.
-/

open FourWordCompletion

namespace FourWordCompletionStatementCheck

universe u

variable {A : Type u}

/-- Unfolded unique decipherability of a language `X`. -/
def UD (X : Set (List A)) : Prop :=
  [] ∉ X ∧ ∀ xs ys : List (List A), (∀ x ∈ xs, x ∈ X) → (∀ y ∈ ys, y ∈ X) →
    xs.flatten = ys.flatten → xs = ys

/-- Unfolded membership in `X*`. -/
def InStar (X : Set (List A)) (w : List A) : Prop :=
  ∃ xs : List (List A), (∀ x ∈ xs, x ∈ X) ∧ xs.flatten = w

theorem UD_iff (X : Set (List A)) : UD X ↔ IsCode X := Iff.rfl

/-! ## Theorem 1(i): `W = {aa, aaba, abab, babab}` has a finite maximal completion -/

example [Finite A] {a b : A} (hab : a ≠ b) :
    ∃ C : Set (List A), C.Finite ∧
      ({[a, a], [a, a, b, a], [a, b, a, b], [b, a, b, a, b]} : Set (List A)) ⊆ C ∧
      UD C ∧ ∀ Y : Set (List A), UD Y → C ⊆ Y → Y = C := by
  obtain ⟨C, hfin, hsub, hcode, hmax⟩ := exists_finite_maximal_completion hab
  exact ⟨C, hfin, hsub, hcode, fun Y hY hCY => (hmax Y hY hCY).antisymm hCY⟩

/-- The explicit binary completion: 111 words, maximal length 15, containing `W`. -/
example :
    liCode.Finite ∧ liCode.ncard = 111 ∧
      ({[false, false], [false, false, true, false], [false, true, false, true],
        [true, false, true, false, true]} : Set (List Bool)) ⊆ liCode ∧
      UD liCode ∧ (∀ Y : Set (List Bool), UD Y → liCode ⊆ Y → Y = liCode) ∧
      (∀ w ∈ liCode, w.length ≤ 15) ∧ (∃ w ∈ liCode, w.length = 15) :=
  ⟨liCode_finite, liCode_ncard, fourWord_subset_liCode, liCode_isCode,
    fun Y hY h => (liCode_isMaximalCode.2 Y hY h).antisymm h,
    fun _ hw => liCode_length_le hw, exists_liCode_length_eq⟩

/-- The completion over a larger alphabet keeps maximal length 15. -/
example [DecidableEq A] [Finite A] {a b : A} (hab : a ≠ b) :
    (completion a).Finite ∧ fourWord a b ⊆ completion a ∧ UD (completion a) ∧
      (∀ Y : Set (List A), UD Y → completion a ⊆ Y → Y = completion a) ∧
      (∀ w ∈ completion a, w.length ≤ 15) ∧ ∃ w ∈ completion a, w.length = 15 :=
  ⟨completion_finite a, fourWord_subset_completion hab, completion_isCode a,
    fun Y hY h => ((completion_isMaximalCode hab).2 Y hY h).antisymm h,
    (completion_max_length hab).1, (completion_max_length hab).2⟩

/-! ## Theorem 1(ii): no code containing `W` admits a bijective `S × X* × P → A*` -/

/-- Unfolded: for arbitrary (not necessarily finite) `S, P`, some word has zero or several
factorizations `s x p`. No hypothesis `a ≠ b` is needed. -/
example (a b : A) (X : Set (List A)) (hX : UD X)
    (hW : ({[a, a], [a, a, b, a], [a, b, a, b], [b, a, b, a, b]} : Set (List A)) ⊆ X)
    (S P : Set (List A)) :
    ¬ ∀ w : List A, ∃! t : List A × List A × List A,
      t.1 ∈ S ∧ InStar X t.2.1 ∧ t.2.2 ∈ P ∧ t.1 ++ t.2.1 ++ t.2.2 = w := fun h =>
  not_bijective_concatMap a b hX hW S P ((bijective_concatMap_iff S X P).mpr h)

/-- The obstruction is local: uniqueness already fails on words of length at most six. -/
example (a b : A) (X : Set (List A)) (hX : UD X)
    (hW : ({[a, a], [a, a, b, a], [a, b, a, b], [b, a, b, a, b]} : Set (List A)) ⊆ X)
    (S P : Set (List A)) :
    ¬ ∀ w : List A, w.length ≤ 6 → ∃! t : List A × List A × List A,
      t.1 ∈ S ∧ InStar X t.2.1 ∧ t.2.2 ∈ P ∧ t.1 ++ t.2.1 ++ t.2.2 = w :=
  local_obstruction a b hX hW

/-- Depth six is sharp: with `S = {ε, ba}`, `X = W` and a suitable `P`, every word of length
at most five has exactly one factorization. -/
example {a b : A} (hab : a ≠ b) :
    ∃ P : Set (List A), ∀ w : List A, w.length ≤ 5 → ∃! t : List A × List A × List A,
      t.1 ∈ ({[], [b, a]} : Set (List A)) ∧
      InStar ({[a, a], [a, a, b, a], [a, b, a, b], [b, a, b, a, b]} : Set (List A)) t.2.1 ∧
      t.2.2 ∈ P ∧ t.1 ++ t.2.1 ++ t.2.2 = w := by
  classical
  exact consistent_through_five hab

/-- `W` is completable but has no positive finite maximal completion. -/
example [Finite A] {a b : A} (hab : a ≠ b) :
    (∃ C : Set (List A), C.Finite ∧ fourWord a b ⊆ C ∧ UD C ∧
        ∀ Y : Set (List A), UD Y → C ⊆ Y → Y = C) ∧
      ¬ ∃ C : Set (List A), C.Finite ∧ fourWord a b ⊆ C ∧ UD C ∧
        (∀ Y : Set (List A), UD Y → C ⊆ Y → Y = C) ∧
        ∃ S P : Set (List A), S.Finite ∧ P.Finite ∧
          Function.Bijective (fun t : S × {w // InStar C w} × P => t.1.1 ++ t.2.1.1 ++ t.2.2.1) := by
  obtain ⟨⟨C, hC⟩, hno⟩ := fourWord_completableNotPositive hab
  refine ⟨⟨C, hC.1, hC.2.1, hC.2.2.1, fun Y hY h => (hC.2.2.2 Y hY h).antisymm h⟩, ?_⟩
  rintro ⟨D, hfin, hsub, hcode, hmax, S, P, hS, hP, hbij⟩
  exact hno ⟨D, ⟨hfin, hsub, hcode, fun Y hY h => (hmax Y hY h).le⟩, S, P, hS, hP, hbij⟩

/-! ## Theorem 1(iii), conditional on the cited three-word theorem [small, Theorem 1] -/

example [Finite A] {a b : A} (hab : a ≠ b)
    (hsmall : ∀ Y : Finset (List A), IsCode (Y : Set (List A)) → Y.card ≤ 3 →
      HasPositiveCompletion (Y : Set (List A))) :
    (∃ Y : Finset (List A), IsCode (Y : Set (List A)) ∧ Y.card = 4 ∧
        CompletableNotPositive (Y : Set (List A))) ∧
      ∀ Y : Finset (List A), IsCode (Y : Set (List A)) →
        CompletableNotPositive (Y : Set (List A)) → 4 ≤ Y.card :=
  ⟨(least_size_four hab hsmall).1, fun Y hY hc => (least_size_four hab hsmall).2 ⟨Y, hY, rfl, hc⟩⟩

/-- `W` has four words and is a code. -/
example {a b : A} (hab : a ≠ b) : (fourWord a b).ncard = 4 ∧ UD (fourWord a b) :=
  ⟨fourWord_ncard hab, fourWord_isCode hab⟩

/-! ## Section 1: positivity as a factorization `1 - C = P (1 - A) S` -/

example {C : Set (List A)} (hC : UD C) :
    IsPositive C ↔ ∃ S P : Set (List A), S.Finite ∧ P.Finite ∧
      Series.one - Series.chr C = Series.chr P ⋆ (Series.one - Series.letters) ⋆ Series.chr S :=
  Series.isPositive_iff_factorization hC

/-! ## Section 3: Li's factorization and the failure of nonnegative factors -/

/-- `1 - C = Q₀ (1 - A) S₀`, with `S₀` the characteristic polynomial of ten words. -/
example : Series.one - Series.chr liCode =
      LiPoly.coeff LiPoly.Q0 ⋆ (Series.one - Series.letters) ⋆ LiPoly.coeff LiPoly.S0 ∧
    (∀ w, LiPoly.coeff LiPoly.S0 w = 0 ∨ LiPoly.coeff LiPoly.S0 w = 1) ∧
    LiPoly.coeff LiPoly.S0 [] = 1 :=
  ⟨LiPoly.one_sub_liCode_eq_factorization, LiPoly.S0_characteristic⟩

example : ¬ ∃ P S : Series Bool, (∀ w, 0 ≤ P w) ∧ (∀ w, 0 ≤ S w) ∧ P [] = 1 ∧ S [] = 1 ∧
    Series.one - Series.chr liCode = P ⋆ (Series.one - Series.letters) ⋆ S :=
  LiPoly.no_nonneg_factorization

/-- The single negative coefficient of `Q₀` sits at `aaba`. -/
example : LiPoly.coeff LiPoly.Q0 [false, false, true, false] = -1 ∧
    ∀ w, LiPoly.coeff LiPoly.Q0 w < 0 ↔ w = [false, false, true, false] :=
  ⟨LiPoly.Q0_signs.1, LiPoly.Q0_signs.2.1⟩

/-! ## Section 4: two letters are necessary -/

example (a : A) (hA : ∀ x : A, x = a) (Y : Set (List A)) (hY : UD Y) :
    HasPositiveCompletion Y :=
  unary_hasPositiveCompletion a hA hY

end FourWordCompletionStatementCheck
