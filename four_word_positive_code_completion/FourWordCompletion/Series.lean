module

public import FourWordCompletion.Words
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Ring

/-!
# Noncommutative formal power series and the factorization formulation

`Series A = List A → ℤ` is the ring of formal power series with integer coefficients in
the noncommuting letters of `A`, with the Cauchy product `(f ⋆ g)(w) = Σ_{uv=w} f(u) g(v)`.

Main results (Section 1, "Equivalently", and Section 4, "Alphabet and signs"):

* `bijective_iff_factorization`: for a code `C` and languages `S, P`, the map
  `S × C* × P → A*` is bijective iff `1 - C = P (1 - A) S` (characteristic series).
* `isPositive_iff_factorization`: a code is positive iff `1 - C = P (1 - A) S` for finite
  languages `P, S`; in either formulation `ε ∈ S` and `ε ∈ P`.
* `bijective_of_nonneg_factorization`: a factorization `1 - C = P (1 - A) S` with
  nonnegative integral series `P, S` of constant term one forces `P, S` to be
  characteristic and yields a bijection.
-/

@[expose] public section

namespace FourWordCompletion

universe u

/-- Formal power series with integer coefficients in noncommuting letters. -/
abbrev Series (A : Type u) := List A → ℤ

namespace Series

variable {A : Type u}

/-- The Cauchy product `(f ⋆ g)(w) = Σ_{uv = w} f(u) g(v)`. -/
def mul (f g : Series A) : Series A := fun w => ((splits w).map fun q => f q.1 * g q.2).sum

@[inherit_doc] infixl:70 " ⋆ " => mul

/-- The unit series `1` (the empty word). -/
def one : Series A
  | [] => 1
  | _ :: _ => 0

/-- The letter series `A = Σ_{d ∈ A} d`. -/
def letters : Series A := fun w => if w.length = 1 then 1 else 0

/-- The characteristic series of `A*`. -/
def ones : Series A := fun _ => 1

open Classical in
/-- The characteristic series of a language. -/
noncomputable def chr (L : Set (List A)) : Series A := fun w => if w ∈ L then 1 else 0

@[simp] theorem one_nil : (one : Series A) [] = 1 := rfl
@[simp] theorem one_cons (c : A) (w : List A) : (one : Series A) (c :: w) = 0 := rfl

theorem chr_of_mem {L : Set (List A)} {w : List A} (h : w ∈ L) : chr L w = 1 := by
  simp [chr, h]

theorem chr_of_not_mem {L : Set (List A)} {w : List A} (h : w ∉ L) : chr L w = 0 := by
  simp [chr, h]

open Classical in
theorem chr_mul_chr (L M : Set (List A)) (u v : List A) :
    chr L u * chr M v = if u ∈ L ∧ v ∈ M then 1 else 0 := by
  classical
  by_cases hu : u ∈ L <;> by_cases hv : v ∈ M <;> simp [chr, hu, hv]

theorem mul_nil (f g : Series A) : (f ⋆ g) [] = f [] * g [] := by
  simp [mul, splits]

/-- Left recursion for the Cauchy product. -/
theorem mul_cons (f g : Series A) (c : A) (w : List A) :
    (f ⋆ g) (c :: w) = f [] * g (c :: w) + ((fun u => f (c :: u)) ⋆ g) w := by
  simp [mul, splits, List.map_map, Function.comp_def]

theorem add_mul (f₁ f₂ g : Series A) : (f₁ + f₂) ⋆ g = f₁ ⋆ g + f₂ ⋆ g := by
  funext w
  simp [mul, _root_.add_mul, List.sum_map_add]

theorem mul_add (f g₁ g₂ : Series A) : f ⋆ (g₁ + g₂) = f ⋆ g₁ + f ⋆ g₂ := by
  funext w
  simp [mul, _root_.mul_add, List.sum_map_add]

theorem const_mul_mul (k : ℤ) (f g : Series A) :
    (fun u => k * f u) ⋆ g = fun w => k * (f ⋆ g) w := by
  funext w
  simp only [mul, _root_.mul_assoc, List.sum_map_mul_left]

theorem sum_map_sub' {α : Type*} (L : List α) (φ ψ : α → ℤ) :
    (L.map fun x => φ x - ψ x).sum = (L.map φ).sum - (L.map ψ).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]; ring

theorem sub_mul (f₁ f₂ g : Series A) : (f₁ - f₂) ⋆ g = f₁ ⋆ g - f₂ ⋆ g := by
  funext w
  simp [mul, _root_.sub_mul, sum_map_sub']

theorem mul_sub (f g₁ g₂ : Series A) : f ⋆ (g₁ - g₂) = f ⋆ g₁ - f ⋆ g₂ := by
  funext w
  simp [mul, _root_.mul_sub, sum_map_sub']

theorem zero_mul (g : Series A) : (0 : Series A) ⋆ g = 0 := by
  funext w; simp [mul]

theorem one_mul (g : Series A) : one ⋆ g = g := by
  funext w
  cases w with
  | nil => simp [mul_nil]
  | cons c w =>
    rw [mul_cons]
    have : (fun u => (one : Series A) (c :: u)) = 0 := by funext u; rfl
    rw [this, zero_mul]; simp

theorem mul_one (f : Series A) : f ⋆ one = f := by
  funext w
  induction w generalizing f with
  | nil => simp [mul_nil]
  | cons c w ih =>
    rw [mul_cons, ih (fun u => f (c :: u))]; simp

theorem mul_assoc (f g h : Series A) : (f ⋆ g) ⋆ h = f ⋆ (g ⋆ h) := by
  funext w
  induction w generalizing f g h with
  | nil => simp [mul_nil, _root_.mul_assoc]
  | cons c w ih =>
    have hd : (fun u => (f ⋆ g) (c :: u)) =
        (fun u => f [] * g (c :: u)) + (fun u => f (c :: u)) ⋆ g := by
      funext u; rw [mul_cons]; rfl
    rw [mul_cons, mul_cons f, mul_nil, mul_cons g, hd, add_mul, const_mul_mul]
    simp only [Pi.add_apply]
    rw [ih]
    ring

/-! ## Cancellation and inverses -/

/-- The coefficient of `f ⋆ g` at `w` depends only on coefficients of `g` at words no longer
than `w`. -/
theorem mul_congr_right (f : Series A) {g g' : Series A} {w : List A}
    (h : ∀ u : List A, u.length ≤ w.length → g u = g' u) : (f ⋆ g) w = (f ⋆ g') w := by
  unfold mul
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨q1, q2⟩ := q
  have := congrArg List.length (mem_splits.mp hq)
  simp only [List.length_append] at this
  rw [h q2 (by omega)]

/-- Left cancellation by a series of constant term one. -/
theorem left_cancel {f g h : Series A} (hf : f [] = 1) (he : f ⋆ g = f ⋆ h) : g = h := by
  funext w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil => simpa [mul_nil, hf] using congrFun he []
    | cons c w =>
      have h1 := congrFun he (c :: w)
      rw [mul_cons, mul_cons, hf, mul_congr_right _ (g' := h)] at h1
      · simpa using h1
      · intro u hu
        exact ih u.length (by simp at hn; omega) u rfl

/-- A one-sided inverse of a series of constant term one is two-sided. -/
theorem mul_eq_one_comm {f g : Series A} (hf : f [] = 1) (h : f ⋆ g = one) : g ⋆ f = one := by
  apply left_cancel hf
  rw [← mul_assoc, h, one_mul, mul_one]

theorem one_sub_letters_mul_ones : (one - letters : Series A) ⋆ ones = one := by
  funext w
  cases w with
  | nil => simp [mul_nil, letters, ones]
  | cons c w =>
    rw [mul_cons]
    have : (fun u => (one - letters : Series A) (c :: u)) = fun u => -1 * one u := by
      funext u; cases u <;> simp [letters]
    rw [this, const_mul_mul, one_mul]
    simp [letters, ones]

theorem ones_mul_one_sub_letters : ones ⋆ (one - letters : Series A) = one :=
  mul_eq_one_comm (by simp [letters]) one_sub_letters_mul_ones

/-! ## Counting decompositions -/

theorem sum_ite_eq_countP {α : Type*} (L : List α) (Q : α → Prop) [DecidablePred Q] :
    (L.map fun t => if Q t then (1 : ℤ) else 0).sum = (L.countP fun t => decide (Q t) : ℤ) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases hx : Q x <;> simp [hx, ih] ; ring

theorem countP_eq_one_of_unique {α : Type*} {L : List α} (hL : L.Nodup) {Q : α → Prop}
    [DecidablePred Q] {t₀ : α} (h₀ : t₀ ∈ L) (hQ : Q t₀) (hu : ∀ t ∈ L, Q t → t = t₀) :
    L.countP (fun t => decide (Q t)) = 1 := by
  induction L with
  | nil => simp at h₀
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    by_cases hx : x = t₀
    · subst hx
      rw [List.countP_cons_of_pos (by simpa using hQ), List.countP_eq_zero.mpr]
      intro t ht hQt
      exact hL.1 (hu t (List.mem_cons_of_mem _ ht) (by simpa using hQt) ▸ ht)
    · have hnx : ¬ Q x := fun h => hx (hu x (List.mem_cons_self) h)
      rw [List.countP_cons_of_neg (by simpa using hnx)]
      exact ih hL.2 ((List.mem_cons.mp h₀).resolve_left (Ne.symm hx))
        fun t ht => hu t (List.mem_cons_of_mem _ ht)

theorem exists_unique_of_countP_eq_one {α : Type*} {L : List α} {Q : α → Prop}
    [DecidablePred Q] (h : L.countP (fun t => decide (Q t)) = 1) :
    ∃ t₀ ∈ L, Q t₀ ∧ ∀ t ∈ L, Q t → t = t₀ := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    by_cases hx : Q x
    · rw [List.countP_cons_of_pos (by simpa using hx)] at h
      have h0 : L.countP (fun t => decide (Q t)) = 0 := by omega
      rw [List.countP_eq_zero] at h0
      refine ⟨x, List.mem_cons_self, hx, fun t ht hQ => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact absurd (by simpa using hQ) (h0 t ht)
    · rw [List.countP_cons_of_neg (by simpa using hx)] at h
      obtain ⟨t₀, h₀, hQ, hu⟩ := ih h
      refine ⟨t₀, List.mem_cons_of_mem _ h₀, hQ, fun t ht hQt => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact absurd hQt hx
      · exact hu t ht hQt

theorem sum_flatMap {α β : Type*} (L : List α) (F : α → List β) (φ : β → ℤ) :
    ((L.flatMap F).map φ).sum = (L.map fun x => ((F x).map φ).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The triple product as a sum over cuts `w = s x p`. -/
theorem mul_mul_apply (f g h : Series A) (w : List A) :
    (f ⋆ (g ⋆ h)) w = ((triples w).map fun t => f t.1 * g t.2.1 * h t.2.2).sum := by
  unfold triples
  rw [sum_flatMap]
  simp only [mul, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [← List.sum_map_mul_left]
  simp [_root_.mul_assoc]

theorem uniqueDecomp_iff_coeff (S X P : Set (List A)) (w : List A) :
    UniqueDecomp S X P w ↔ (chr S ⋆ (chr (Star X) ⋆ chr P)) w = 1 := by
  classical
  have key : (chr S ⋆ (chr (Star X) ⋆ chr P)) w = ((triples w).countP fun t =>
      decide (t.1 ∈ S ∧ t.2.1 ∈ Star X ∧ t.2.2 ∈ P) : ℤ) := by
    rw [mul_mul_apply, ← sum_ite_eq_countP]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [chr_mul_chr, chr]
    by_cases h1 : t.1 ∈ S <;> by_cases h2 : t.2.1 ∈ Star X <;> by_cases h3 : t.2.2 ∈ P <;>
      simp [h1, h2, h3]
  rw [key]
  constructor
  · rintro ⟨⟨s, x, p⟩, ⟨hs, hx, hp, he⟩, hu⟩
    have := countP_eq_one_of_unique (triples_nodup w) (mem_triples.mpr he)
      (Q := fun t => t.1 ∈ S ∧ t.2.1 ∈ Star X ∧ t.2.2 ∈ P) ⟨hs, hx, hp⟩
      (fun t ht hQ => hu t ⟨hQ.1, hQ.2.1, hQ.2.2, by
        obtain ⟨a, b, c⟩ := t; exact mem_triples.mp ht⟩)
    rw [this]; rfl
  · intro h
    have h' : (triples w).countP (fun t => decide (t.1 ∈ S ∧ t.2.1 ∈ Star X ∧ t.2.2 ∈ P)) = 1 := by
      exact_mod_cast h
    obtain ⟨⟨s, x, p⟩, h₀, hQ, hu⟩ := exists_unique_of_countP_eq_one h'
    refine ⟨(s, x, p), ⟨hQ.1, hQ.2.1, hQ.2.2, mem_triples.mp h₀⟩, ?_⟩
    rintro ⟨s', x', p'⟩ ⟨hs', hx', hp', he'⟩
    exact hu _ (mem_triples.mpr he') ⟨hs', hx', hp'⟩

theorem bijective_iff_coeff (S X P : Set (List A)) :
    Function.Bijective (concatMap S X P) ↔ chr S ⋆ (chr (Star X) ⋆ chr P) = ones := by
  rw [bijective_concatMap_iff]
  constructor
  · intro h; funext w; exact (uniqueDecomp_iff_coeff S X P w).mp (h w)
  · intro h w; exact (uniqueDecomp_iff_coeff S X P w).mpr (congrFun h w)

/-! ## The star of a code -/

/-- For a code `C`, `(1 - C) C* = 1`, i.e. `C*` is the inverse of `1 - C`. -/
theorem one_sub_chr_mul_chr_star {C : Set (List A)} (hC : IsCode C) :
    (one - chr C) ⋆ chr (Star C) = one := by
  classical
  rw [sub_mul, one_mul]
  funext w
  simp only [Pi.sub_apply]
  have hfirst : (chr C ⋆ chr (Star C)) w = ((splits w).countP fun q =>
      decide (q.1 ∈ C ∧ q.2 ∈ Star C) : ℤ) := by
    rw [mul, ← sum_ite_eq_countP]
    congr 1
    exact List.map_congr_left fun q _ => chr_mul_chr _ _ _ _
  rw [hfirst]
  cases w with
  | nil =>
    rw [List.countP_eq_zero.mpr]
    · simp [chr_of_mem (star_nil C)]
    · intro q hq hQ
      obtain ⟨q1, q2⟩ := q
      have := mem_splits.mp hq
      simp only [List.append_eq_nil_iff] at this
      obtain ⟨rfl, -⟩ := this
      simp only [decide_eq_true_eq] at hQ
      exact hC.1 hQ.1
  | cons c w =>
    by_cases hw : c :: w ∈ Star C
    · rcases star_cases hw with h0 | ⟨u, v, hu, hv, he⟩
      · exact absurd h0 (List.cons_ne_nil _ _)
      · rw [countP_eq_one_of_unique (splits_nodup _) (mem_splits.mpr he)
          (Q := fun q => q.1 ∈ C ∧ q.2 ∈ Star C) ⟨hu, hv⟩]
        · simp [chr_of_mem hw]
        · rintro ⟨u', v'⟩ hq ⟨hu', hv'⟩
          have he' := mem_splits.mp hq
          obtain ⟨xs, hxs, rfl⟩ := hv
          obtain ⟨ys, hys, rfl⟩ := hv'
          have := hC.2 (u' :: ys) (u :: xs) (by simp [hu', hys]) (by simp [hu, hxs])
            (by simp [he, he'])
          simp only [List.cons.injEq] at this
          rw [this.1, this.2]
    · rw [List.countP_eq_zero.mpr]
      · simp [chr_of_not_mem hw]
      · rintro ⟨u, v⟩ hq hQ
        simp only [decide_eq_true_eq] at hQ
        exact hw (mem_splits.mp hq ▸ star_append (mem_star_of_mem hQ.1) hQ.2)

theorem chr_star_mul_one_sub_chr {C : Set (List A)} (hC : IsCode C) :
    chr (Star C) ⋆ (one - chr C) = one :=
  mul_eq_one_comm (by simp [chr_of_not_mem hC.1]) (one_sub_chr_mul_chr_star hC)

/-! ## The factorization formulation -/

/-- From a factorization `1 - C = P (1 - A) S` with constant terms one, `S C* P = A*`. -/
theorem star_product_of_factorization {C : Set (List A)} (hC : IsCode C) {P S : Series A}
    (hP0 : P [] = 1) (hF : one - chr C = P ⋆ (one - letters) ⋆ S) :
    S ⋆ (chr (Star C) ⋆ P) = ones := by
  have h1 := one_sub_chr_mul_chr_star hC
  rw [hF, mul_assoc, mul_assoc] at h1
  have h2 := mul_eq_one_comm hP0 h1
  have h3 : ones ⋆ (((one - letters) ⋆ (S ⋆ chr (Star C))) ⋆ P) = ones := by
    rw [h2, mul_one]
  rw [← mul_assoc, ← mul_assoc, ones_mul_one_sub_letters, one_mul, mul_assoc] at h3
  exact h3

/-- Constant terms: a bijection forces `ε ∈ S` and `ε ∈ P`. -/
theorem nil_mem_of_bijective {S X P : Set (List A)}
    (h : Function.Bijective (concatMap S X P)) : [] ∈ S ∧ [] ∈ P := by
  rw [bijective_concatMap_iff] at h
  obtain ⟨⟨s, x, p⟩, ⟨hs, -, hp, he⟩, -⟩ := h []
  simp only [List.append_eq_nil_iff] at he
  obtain ⟨⟨rfl, -⟩, rfl⟩ := he
  exact ⟨hs, hp⟩

/-- **Equivalence of the two formulations** (arbitrary languages `S, P`). For a code `C`,
`S × C* × P → A*` is bijective iff `1 - C = P (1 - A) S` with characteristic series. -/
theorem bijective_iff_factorization {C : Set (List A)} (hC : IsCode C) (S P : Set (List A)) :
    Function.Bijective (concatMap S C P) ↔
      one - chr C = chr P ⋆ (one - letters) ⋆ chr S := by
  constructor
  · intro hb
    obtain ⟨hS, hP⟩ := nil_mem_of_bijective hb
    have hS0 : chr S [] = 1 := chr_of_mem hS
    have h := (bijective_iff_coeff S C P).mp hb
    have h2 : (one - letters) ⋆ (chr S ⋆ (chr (Star C) ⋆ chr P)) = one := by
      rw [h, one_sub_letters_mul_ones]
    rw [← mul_assoc, ← mul_assoc] at h2
    have h3 := mul_eq_one_comm (by simp [mul_nil, letters, hS0, chr_of_mem (star_nil C)]) h2
    have h4 : (chr P ⋆ ((one - letters) ⋆ chr S ⋆ chr (Star C))) ⋆ (one - chr C) =
        one - chr C := by rw [h3, one_mul]
    rw [mul_assoc, mul_assoc, chr_star_mul_one_sub_chr hC, mul_one, ← mul_assoc] at h4
    exact h4.symm
  · intro hF
    rw [bijective_iff_coeff]
    have hc := congrFun hF []
    simp only [Pi.sub_apply, one_nil, chr_of_not_mem hC.1, mul_nil, letters] at hc
    have hP0 : chr P [] = 1 := by
      by_cases hP : ([] : List A) ∈ P
      · exact chr_of_mem hP
      · simp [chr_of_not_mem hP] at hc
    exact star_product_of_factorization hC hP0 hF

/-- **Section 1.** A code is positive iff `1 - C = P (1 - A) S` for finite languages. -/
theorem isPositive_iff_factorization {C : Set (List A)} (hC : IsCode C) :
    IsPositive C ↔ ∃ S P : Set (List A), S.Finite ∧ P.Finite ∧
      one - chr C = chr P ⋆ (one - letters) ⋆ chr S := by
  unfold IsPositive
  constructor
  · rintro ⟨S, P, hS, hP, h⟩
    exact ⟨S, P, hS, hP, (bijective_iff_factorization hC S P).mp h⟩
  · rintro ⟨S, P, hS, hP, h⟩
    exact ⟨S, P, hS, hP, (bijective_iff_factorization hC S P).mpr h⟩

/-- In the factorization formulation `S, P` also contain the empty word. -/
theorem nil_mem_of_factorization {C : Set (List A)} (hC : IsCode C) {S P : Set (List A)}
    (hF : one - chr C = chr P ⋆ (one - letters) ⋆ chr S) : [] ∈ S ∧ [] ∈ P :=
  nil_mem_of_bijective ((bijective_iff_factorization hC S P).mpr hF)

/-- **Section 4, signs.** A factorization `1 - C = P (1 - A) S` by nonnegative integral
series with constant term one forces `P, S` to be characteristic and yields a bijection. -/
theorem bijective_of_nonneg_factorization {C : Set (List A)} (hC : IsCode C)
    {P S : Series A} (hP : ∀ w, 0 ≤ P w) (hS : ∀ w, 0 ≤ S w) (hP0 : P [] = 1)
    (hS0 : S [] = 1) (hF : one - chr C = P ⋆ (one - letters) ⋆ S) :
    (∀ w, P w = 0 ∨ P w = 1) ∧ (∀ w, S w = 0 ∨ S w = 1) ∧
      Function.Bijective (concatMap {w | S w = 1} C {w | P w = 1}) := by
  have hstar := star_product_of_factorization hC hP0 hF
  have hN : ∀ w, 0 ≤ chr (Star C) w := fun w => by
    classical
    unfold chr; split_ifs <;> norm_num
  have hle : ∀ w t, t ∈ triples w → S t.1 * chr (Star C) t.2.1 * P t.2.2 ≤ 1 := by
    intro w t ht
    have hsum := congrFun hstar w
    rw [mul_mul_apply] at hsum
    have := List.single_le_sum (l := (triples w).map fun t => S t.1 * chr (Star C) t.2.1 * P t.2.2)
      (fun x hx => by
        obtain ⟨t', _, rfl⟩ := List.mem_map.mp hx
        exact Int.mul_nonneg (Int.mul_nonneg (hS _) (hN _)) (hP _))
      _ (List.mem_map_of_mem ht)
    simpa [hsum, ones] using this
  have hN0 : chr (Star C) [] = 1 := chr_of_mem (star_nil C)
  have hS01 : ∀ w, S w = 0 ∨ S w = 1 := fun w => by
    have := hle w (w, [], []) (mem_triples.mpr (by simp))
    simp only [hN0, hP0, _root_.mul_one] at this
    have := hS w; omega
  have hP01 : ∀ w, P w = 0 ∨ P w = 1 := fun w => by
    have := hle w ([], [], w) (mem_triples.mpr (by simp))
    simp only [hN0, hS0, _root_.one_mul] at this
    have := hP w; omega
  have hSchr : S = chr {w | S w = 1} := by
    funext w
    rcases hS01 w with h | h
    · rw [chr_of_not_mem (by simp [h]), h]
    · rw [chr_of_mem (by simp [h]), h]
  have hPchr : P = chr {w | P w = 1} := by
    funext w
    rcases hP01 w with h | h
    · rw [chr_of_not_mem (by simp [h]), h]
    · rw [chr_of_mem (by simp [h]), h]
  refine ⟨hP01, hS01, ?_⟩
  rw [bijective_iff_coeff, ← hSchr, ← hPchr]
  exact hstar

end Series

end FourWordCompletion
