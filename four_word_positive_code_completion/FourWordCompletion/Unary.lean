module

public import FourWordCompletion.Words

/-!
# Unary alphabets (Section 4, "Alphabet and signs")

Over a one-letter alphabet any two words commute, so a code has at most one word. The
singleton `{aⁿ}` (`n ≥ 1`) is a positive maximal code, via `S = {ε}` and
`P = {ε, a, …, aⁿ⁻¹}`, and the empty code is completed by `{a}`. Hence every unary code has
a positive finite maximal completion, and two letters are necessary for the threshold.
-/

@[expose] public section

namespace FourWordCompletion

universe u

variable {A : Type u}

/-- Over a one-letter alphabet, words are determined by their lengths. -/
theorem eq_of_length_eq_unary (hA : ∀ x y : A, x = y) {u v : List A}
    (h : u.length = v.length) : u = v :=
  List.ext_getElem h fun _ _ _ => hA _ _

/-- A unary code has at most one word. -/
theorem unary_code_subsingleton (hA : ∀ x y : A, x = y) {X : Set (List A)} (hX : IsCode X) :
    X.Subsingleton := by
  intro u hu v hv
  have := hX.2 [u, v] [v, u] (by simp [hu, hv]) (by simp [hu, hv])
    (eq_of_length_eq_unary hA (by simp [Nat.add_comm]))
  simp only [List.cons.injEq] at this
  exact this.1

theorem length_flatten_replicate (a : A) (n k : Nat) :
    (List.replicate k (List.replicate n a)).flatten.length = k * n := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, Nat.succ_mul, Nat.add_comm]

theorem mem_star_power_iff (hA : ∀ x y : A, x = y) (a : A) (n : Nat) {x : List A} :
    x ∈ Star {List.replicate n a} ↔ ∃ k, x = List.replicate (k * n) a := by
  constructor
  · rintro ⟨xs, hp, rfl⟩
    refine ⟨xs.length, eq_of_length_eq_unary hA ?_⟩
    have : xs = List.replicate xs.length (List.replicate n a) :=
      List.eq_replicate_iff.mpr ⟨rfl, fun y hy => hp y hy⟩
    rw [List.length_replicate]
    conv_lhs => rw [this]
    rw [length_flatten_replicate]
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k (List.replicate n a), fun y hy => ?_,
      eq_of_length_eq_unary hA (by rw [length_flatten_replicate]; simp)⟩
    rw [(List.mem_replicate.mp hy).2]; rfl

/-- The singleton `{aⁿ}` (`n ≥ 1`) over a unary alphabet is a maximal code. -/
theorem power_isMaximalCode (hA : ∀ x y : A, x = y) (a : A) {n : Nat} (hn : 0 < n) :
    IsMaximalCode {List.replicate n a} := by
  refine ⟨⟨fun h => ?_, fun xs ys hxs hys he => ?_⟩, fun Y hY hsub y hy => ?_⟩
  · have := congrArg List.length (Set.mem_singleton_iff.mp h)
    simp at this; omega
  · have hx : xs = List.replicate xs.length (List.replicate n a) :=
      List.eq_replicate_iff.mpr ⟨rfl, fun y hy => hxs y hy⟩
    have hy : ys = List.replicate ys.length (List.replicate n a) :=
      List.eq_replicate_iff.mpr ⟨rfl, fun y hy => hys y hy⟩
    have hl := congrArg List.length he
    rw [hx, hy, length_flatten_replicate, length_flatten_replicate] at hl
    have : xs.length = ys.length := Nat.eq_of_mul_eq_mul_right hn hl
    rw [hx, hy, this]
  · exact Set.mem_singleton_iff.mpr
      (unary_code_subsingleton hA hY hy (hsub (Set.mem_singleton _)))

/-- `{aⁿ}` (`n ≥ 1`) is positive: `1 - aⁿ = (1 - a)(1 + a + ⋯ + aⁿ⁻¹)`, i.e. `S = {ε}` and
`P = {aⁱ | i < n}` give a bijection `S × {aⁿ}* × P → A*`. -/
theorem power_isPositive (hA : ∀ x y : A, x = y) (a : A) {n : Nat} (hn : 0 < n) :
    IsPositive {List.replicate n a} := by
  refine ⟨{[]}, {p | ∃ i < n, p = List.replicate i a}, Set.finite_singleton _, ?_, ?_⟩
  · have : {p | ∃ i < n, p = List.replicate i a} =
        (fun i => List.replicate i a) '' {i | i < n} := by
      ext p; simp [eq_comm]
    rw [this]; exact (Set.finite_lt_nat n).image _
  · rw [bijective_concatMap_iff]
    intro w
    refine ⟨([], List.replicate (w.length / n * n) a, List.replicate (w.length % n) a),
      ⟨rfl, (mem_star_power_iff hA a n).mpr ⟨_, rfl⟩, ⟨_, Nat.mod_lt _ hn, rfl⟩,
        eq_of_length_eq_unary hA (by simp [Nat.div_add_mod'])⟩, ?_⟩
    rintro ⟨s, x, p⟩ ⟨hs, hx, ⟨i, hi, rfl⟩, he⟩
    simp only [Set.mem_singleton_iff] at hs
    obtain ⟨k, rfl⟩ := (mem_star_power_iff hA a n).mp hx
    subst hs
    have hl := congrArg List.length he
    simp only [List.nil_append, List.length_append, List.length_replicate] at hl
    have hdm := (Nat.div_mod_unique (a := w.length) (b := n) (c := i) (d := k) hn).mpr
      ⟨by rw [Nat.mul_comm n k]; omega, hi⟩
    simp only [Prod.mk.injEq, true_and]
    exact ⟨by rw [hdm.1], by rw [hdm.2]⟩

/-- **Two letters are necessary.** Over a one-letter alphabet every code has a positive
finite maximal completion. -/
theorem unary_hasPositiveCompletion (a : A) (hA : ∀ x : A, x = a) {Y : Set (List A)}
    (hY : IsCode Y) : HasPositiveCompletion Y := by
  have hA' : ∀ x y : A, x = y := fun x y => (hA x).trans (hA y).symm
  rcases (unary_code_subsingleton hA' hY).eq_empty_or_singleton with rfl | ⟨y, rfl⟩
  · exact ⟨{List.replicate 1 a}, ⟨Set.finite_singleton _, Set.empty_subset _,
      power_isMaximalCode hA' a Nat.one_pos⟩, power_isPositive hA' a Nat.one_pos⟩
  · have hy0 : 0 < y.length :=
      List.length_pos_iff.mpr fun h => hY.1 (by rw [← h]; rfl)
    have hyr : y = List.replicate y.length a :=
      eq_of_length_eq_unary hA' (by simp)
    rw [hyr]
    exact ⟨{List.replicate y.length a}, ⟨Set.finite_singleton _, subset_rfl,
      power_isMaximalCode hA' a hy0⟩, power_isPositive hA' a hy0⟩

theorem unary_not_completableNotPositive (a : A) (hA : ∀ x : A, x = a) {Y : Set (List A)}
    (hY : IsCode Y) : ¬ CompletableNotPositive Y :=
  fun h => h.2 (unary_hasPositiveCompletion a hA hY)

end FourWordCompletion
