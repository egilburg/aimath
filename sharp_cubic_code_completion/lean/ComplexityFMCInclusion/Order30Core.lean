import ComplexityFMCInclusion.FiberLemma

/-!
# Order-30 Clause Enforcement and Local Templates (Section 3.1, 3.3, Appendix A)

This module formalizes:
1. **Explicit cyclotomic polynomials for divisors of `30`**:
   `phi30List d` for `d ∈ {1, 2, 3, 5, 6, 10, 15, 30}`, proofs that
   `Polynomial.cyclotomic d ℤ = polyOfList (phi30List d)`, and the complete
   classification of the `128` splits `(splitP mask, splitQ mask)` of `geomPoly 30`
   (`univariate_cyclotomic_split_30`).
2. **Pure-kernel refutation of `HasBoundedMultiple`**:
   a sound Farkas + bounded branch-and-bound certificate checker (`checkRefuteCert`,
   `checkRefuteCert_sound`) verified purely via `decide +kernel`, refuting all `128`
   splits on the `(1, 0, 0)` and `(0, 1, 1)` assignments after the `{0, 2}` and
   `{0, 3, 6}` guard tests (`guard_survivors_mem`, `order30_not_row100`,
   `order30_not_row011`).
3. **Order-30 Clause Enforcement (`order30_clause_nae`)**:
   for the 18-word gadget `clauseWords` of `\eqref{eq:clause}`, any finite maximal
   code containing `clauseWords` with oriented pins `p, q` and slot letters
   `x₁, x₂, x₃` forces `NAE (!b₁, b₂, b₃)`.
4. **Local 6-row Positive Templates**:
   explicit data structures `localTemplateP`, `localTemplateQ`, `localTemplateE`,
   `localTemplateH` for the 6 valid NAE rows (`mask ∈ {4, 21, 38, 93, 110, 127}`),
   together with pure-kernel verification of the 9-letter characteristic expansion
   (`localTemplate_char`, `localTemplate_char_word_mem`).
-/

set_option Elab.async false
set_option autoImplicit false

namespace ComplexityFMCInclusion

open BoundedCodeFactors BinaryNonfreeFactorization ReutenauerFactorization
open scoped Polynomial

section ListPolynomials

/-- Coefficient of `l` at degree `i`, defaulting to `0` past the end of the list. -/
def listCoeff : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => listCoeff l i

@[simp]
theorem listCoeff_nil (i : ℕ) : listCoeff [] i = 0 := rfl

@[simp]
theorem listCoeff_cons_zero (a : ℤ) (l : List ℤ) : listCoeff (a :: l) 0 = a := rfl

@[simp]
theorem listCoeff_cons_succ (a : ℤ) (l : List ℤ) (i : ℕ) :
    listCoeff (a :: l) (i + 1) = listCoeff l i := rfl

theorem listCoeff_eq_zero_of_le : ∀ (l : List ℤ) (i : ℕ), l.length ≤ i → listCoeff l i = 0
  | [], _, _ => rfl
  | _ :: l, i + 1, h => listCoeff_eq_zero_of_le l i (by simpa using h)

/-- Convert a coefficient list `[a₀, a₁, ...]` (constant term first) into `Polynomial ℤ`. -/
noncomputable def polyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * polyOfList l

@[simp]
theorem polyOfList_nil : polyOfList [] = 0 := rfl

@[simp]
theorem polyOfList_cons (a : ℤ) (l : List ℤ) :
    polyOfList (a :: l) = Polynomial.C a + Polynomial.X * polyOfList l := rfl

theorem polyOfList_coeff (l : List ℤ) (i : ℕ) :
    (polyOfList l).coeff i = listCoeff l i := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [polyOfList_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul, zero_add, ih, listCoeff_cons_succ]

theorem polyOfList_eval_one (l : List ℤ) :
    (polyOfList l).eval 1 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem polyOfList_natDegree_le_sub_one (l : List ℤ) :
    (polyOfList l).natDegree ≤ l.length - 1 := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [polyOfList_coeff]
    apply listCoeff_eq_zero_of_le
    simp only [List.length_cons] at hk ⊢
    omega

theorem polyOfList_natDegree_eq {l : List ℤ}
    (hlast : listCoeff l (l.length - 1) ≠ 0) :
    (polyOfList l).natDegree = l.length - 1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (polyOfList_natDegree_le_sub_one l)
  rw [polyOfList_coeff]
  exact hlast

theorem polyOfList_ne_zero {l : List ℤ}
    (hlast : listCoeff l (l.length - 1) ≠ 0) :
    polyOfList l ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff (l.length - 1)) h0
  rw [polyOfList_coeff, Polynomial.coeff_zero] at hc
  exact hlast hc

/-- Coefficientwise addition of `List ℤ` polynomials. -/
def addList : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: addList l m

/-- Convolution multiplication of `List ℤ` polynomials. -/
def mulList : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m =>
    if a == 0 then 0 :: mulList l m
    else if a == 1 then addList m (0 :: mulList l m)
    else addList (m.map (a * ·)) (0 :: mulList l m)

theorem polyOfList_add (l m : List ℤ) :
    polyOfList (addList l m) = polyOfList l + polyOfList m := by
  induction l generalizing m with
  | nil => cases m <;> simp [addList]
  | cons a l ih =>
    cases m with
    | nil => simp [addList]
    | cons b m =>
      simp only [addList, polyOfList_cons, ih, map_add, mul_add]
      ring

theorem polyOfList_map_mul (a : ℤ) (m : List ℤ) :
    polyOfList (m.map (a * ·)) = Polynomial.C a * polyOfList m := by
  induction m with
  | nil => simp
  | cons b m ih =>
    simp only [List.map_cons, polyOfList_cons, ih, map_mul]
    ring

theorem polyOfList_mul (l m : List ℤ) :
    polyOfList (mulList l m) = polyOfList l * polyOfList m := by
  induction l generalizing m with
  | nil => simp [mulList]
  | cons a l ih =>
    dsimp [mulList]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [beq_self_eq_true, ↓reduceIte, polyOfList_cons, ih, map_zero, zero_add]
      ring
    · by_cases ha1 : a = 1
      · subst ha1
        have h0 : ((1 : ℤ) == 0) = false := by decide
        simp only [h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, polyOfList_add,
          polyOfList_cons, ih, map_zero, map_one, zero_add]
        ring
      · have h0 : (a == 0) = false := beq_false_of_ne ha0
        have h1 : (a == 1) = false := beq_false_of_ne ha1
        simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, polyOfList_add, polyOfList_map_mul,
          polyOfList_cons, ih, map_zero, zero_add]
        ring

theorem mulList_length_cons (a b : ℤ) (hb : b ≠ 0) {l : List ℤ} (hne : l ≠ []) :
    (mulList [a, b] l).length = l.length + 1 := by
  have hadd : ∀ (x y : List ℤ), (addList x y).length = max x.length y.length := by
    intro x
    induction x with
    | nil => intro y; simp [addList]
    | cons u x ih =>
      intro y
      cases y with
      | nil => simp [addList]
      | cons v y =>
        simp only [addList, List.length_cons, ih y]
        omega
  have hb_len : (mulList [b] l).length = l.length := by
    have hb0 : (b == 0) = false := beq_false_of_ne hb
    rw [mulList]
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    cases l with
    | nil => exact absurd rfl hne
    | cons c l =>
      simp only [mulList]
      split_ifs <;> simp only [hadd, List.length_map, List.length_cons, List.length_nil] <;> omega
  cases l with
  | nil => exact absurd rfl hne
  | cons c l =>
    rw [mulList]
    split_ifs
    · rw [List.length_cons, hb_len]
    · rw [hadd]
      have h0len : (0 :: mulList [b] (c :: l)).length = (c :: l).length + 1 := by
        rw [List.length_cons, hb_len]
      rw [h0len]
      simp only [List.length_cons]
      omega
    · rw [hadd, List.length_map]
      have h0len : (0 :: mulList [b] (c :: l)).length = (c :: l).length + 1 := by
        rw [List.length_cons, hb_len]
      rw [h0len]
      simp only [List.length_cons]
      omega

private theorem polyOfList_replicate_zero_append (k : ℕ) (a : ℤ) :
    polyOfList (List.replicate k 0 ++ [a]) = Polynomial.C a * Polynomial.X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih, pow_succ]
    ring

private theorem polyOfList_xPowSubOne {n : ℕ} (hn : 1 ≤ n) :
    polyOfList ((-1 : ℤ) :: List.replicate (n - 1) 0 ++ [1]) = Polynomial.X ^ n - 1 := by
  rw [List.cons_append, polyOfList_cons, polyOfList_replicate_zero_append, map_neg, map_one]
  have hn1 : 1 + (n - 1) = n := by omega
  calc
    (-1 : Polynomial ℤ) + Polynomial.X * (1 * Polynomial.X ^ (n - 1))
        = Polynomial.X ^ (1 + (n - 1)) - 1 := by rw [pow_add, pow_one]; ring
    _ = Polynomial.X ^ n - 1 := by rw [hn1]

private theorem polyOfList_replicate_one (n : ℕ) :
    polyOfList (List.replicate n 1) = geomPoly n := by
  induction n with
  | zero => simp [geomPoly]
  | succ n ih =>
    rw [List.replicate_succ, polyOfList_cons, ih]
    conv_rhs => rw [geomPoly, Finset.sum_range_succ']
    simp only [geomPoly, Finset.mul_sum, pow_succ, mul_comm, map_one, pow_zero]
    ring

end ListPolynomials

section Cyclotomic30

/-- Explicit coefficient lists of `Φ_d(X) ∈ ℤ[X]` for `d ∣ 30`. -/
def phi30List : ℕ → List ℤ
  | 1 => [-1, 1]
  | 2 => [1, 1]
  | 3 => [1, 1, 1]
  | 5 => [1, 1, 1, 1, 1]
  | 6 => [1, -1, 1]
  | 10 => [1, -1, 1, -1, 1]
  | 15 => [1, -1, 0, 1, -1, 1, 0, -1, 1]
  | 30 => [1, 1, 0, -1, -1, -1, 0, 1, 1]
  | _ => []

theorem cyclotomic_eq_polyOfList_1 :
    Polynomial.cyclotomic 1 ℤ = polyOfList (phi30List 1) := by
  rw [Polynomial.cyclotomic_one]
  simp [phi30List]
  ring

private theorem cyclotomic_of_proper_eq {n : ℕ} (hn : 0 < n) (l : List ℤ)
    (hproper : (∏ k ∈ n.divisors.erase n, Polynomial.cyclotomic k ℤ) = polyOfList l)
    (hprod : mulList (phi30List n) l = (-1 : ℤ) :: List.replicate (n - 1) 0 ++ [1]) :
    Polynomial.cyclotomic n ℤ = polyOfList (phi30List n) := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
  have hmul := Finset.mul_prod_erase n.divisors (fun k => Polynomial.cyclotomic k ℤ) hmem
  rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ] at hmul
  have hmon : (∏ k ∈ n.divisors.erase n, Polynomial.cyclotomic k ℤ).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.cyclotomic.monic k ℤ
  have hne : (∏ k ∈ n.divisors.erase n, Polynomial.cyclotomic k ℤ) ≠ 0 := hmon.ne_zero
  apply mul_right_cancel₀ hne
  rw [hmul, hproper, ← polyOfList_mul, hprod, polyOfList_xPowSubOne hn]

theorem cyclotomic_eq_polyOfList_2 :
    Polynomial.cyclotomic 2 ℤ = polyOfList (phi30List 2) := by
  refine cyclotomic_of_proper_eq (by omega) (phi30List 1) ?_ (by decide +kernel)
  have hdiv : (2 : ℕ).divisors.erase 2 = {1} := by decide +kernel
  rw [hdiv, Finset.prod_singleton, cyclotomic_eq_polyOfList_1]

theorem cyclotomic_eq_polyOfList_3 :
    Polynomial.cyclotomic 3 ℤ = polyOfList (phi30List 3) := by
  refine cyclotomic_of_proper_eq (by omega) (phi30List 1) ?_ (by decide +kernel)
  have hdiv : (3 : ℕ).divisors.erase 3 = {1} := by decide +kernel
  rw [hdiv, Finset.prod_singleton, cyclotomic_eq_polyOfList_1]

theorem cyclotomic_eq_polyOfList_5 :
    Polynomial.cyclotomic 5 ℤ = polyOfList (phi30List 5) := by
  refine cyclotomic_of_proper_eq (by omega) (phi30List 1) ?_ (by decide +kernel)
  have hdiv : (5 : ℕ).divisors.erase 5 = {1} := by decide +kernel
  rw [hdiv, Finset.prod_singleton, cyclotomic_eq_polyOfList_1]

theorem cyclotomic_eq_polyOfList_6 :
    Polynomial.cyclotomic 6 ℤ = polyOfList (phi30List 6) := by
  refine cyclotomic_of_proper_eq (by omega)
      (mulList (phi30List 1) (mulList (phi30List 2) (phi30List 3))) ?_ (by decide +kernel)
  have hdiv : (6 : ℕ).divisors.erase 6 = {1, 2, 3} := by decide +kernel
  rw [hdiv, Finset.prod_insert (by decide +kernel), Finset.prod_insert (by decide +kernel),
    Finset.prod_singleton, cyclotomic_eq_polyOfList_1, cyclotomic_eq_polyOfList_2,
    cyclotomic_eq_polyOfList_3, polyOfList_mul, polyOfList_mul]

theorem cyclotomic_eq_polyOfList_10 :
    Polynomial.cyclotomic 10 ℤ = polyOfList (phi30List 10) := by
  refine cyclotomic_of_proper_eq (by omega)
      (mulList (phi30List 1) (mulList (phi30List 2) (phi30List 5))) ?_ (by decide +kernel)
  have hdiv : (10 : ℕ).divisors.erase 10 = {1, 2, 5} := by decide +kernel
  rw [hdiv, Finset.prod_insert (by decide +kernel), Finset.prod_insert (by decide +kernel),
    Finset.prod_singleton, cyclotomic_eq_polyOfList_1, cyclotomic_eq_polyOfList_2,
    cyclotomic_eq_polyOfList_5, polyOfList_mul, polyOfList_mul]

theorem cyclotomic_eq_polyOfList_15 :
    Polynomial.cyclotomic 15 ℤ = polyOfList (phi30List 15) := by
  refine cyclotomic_of_proper_eq (by omega)
      (mulList (phi30List 1) (mulList (phi30List 3) (phi30List 5))) ?_ (by decide +kernel)
  have hdiv : (15 : ℕ).divisors.erase 15 = {1, 3, 5} := by decide +kernel
  rw [hdiv, Finset.prod_insert (by decide +kernel), Finset.prod_insert (by decide +kernel),
    Finset.prod_singleton, cyclotomic_eq_polyOfList_1, cyclotomic_eq_polyOfList_3,
    cyclotomic_eq_polyOfList_5, polyOfList_mul, polyOfList_mul]

theorem cyclotomic_eq_polyOfList_30 :
    Polynomial.cyclotomic 30 ℤ = polyOfList (phi30List 30) := by
  refine cyclotomic_of_proper_eq (by omega)
      (mulList (phi30List 1) (mulList (phi30List 2) (mulList (phi30List 3)
        (mulList (phi30List 5) (mulList (phi30List 6)
          (mulList (phi30List 10) (phi30List 15))))))) ?_ (by decide +kernel)
  have hdiv : (30 : ℕ).divisors.erase 30 = {1, 2, 3, 5, 6, 10, 15} := by decide +kernel
  rw [hdiv, Finset.prod_insert (by decide +kernel), Finset.prod_insert (by decide +kernel),
    Finset.prod_insert (by decide +kernel), Finset.prod_insert (by decide +kernel),
    Finset.prod_insert (by decide +kernel), Finset.prod_insert (by decide +kernel),
    Finset.prod_singleton, cyclotomic_eq_polyOfList_1, cyclotomic_eq_polyOfList_2,
    cyclotomic_eq_polyOfList_3, cyclotomic_eq_polyOfList_5, cyclotomic_eq_polyOfList_6,
    cyclotomic_eq_polyOfList_10, cyclotomic_eq_polyOfList_15]
  simp only [polyOfList_mul]

theorem cyclotomic_eq_polyOfList_mem {d : ℕ} (hd : d ∈ ({2, 3, 5, 6, 10, 15, 30} : Finset ℕ)) :
    Polynomial.cyclotomic d ℤ = polyOfList (phi30List d) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cyclotomic_eq_polyOfList_2
  · exact cyclotomic_eq_polyOfList_3
  · exact cyclotomic_eq_polyOfList_5
  · exact cyclotomic_eq_polyOfList_6
  · exact cyclotomic_eq_polyOfList_10
  · exact cyclotomic_eq_polyOfList_15
  · exact cyclotomic_eq_polyOfList_30

/-- The 7 nontrivial divisors of `30`, indexed from bit `6` (`30`) down to bit `0` (`2`). -/
def div30Indexed : List (ℕ × ℕ) :=
  [(6, 30), (5, 15), (4, 10), (3, 6), (2, 5), (1, 3), (0, 2)]

/-- Coefficient list of `P_mask` for `mask : Fin 128`. -/
def splitPList (mask : Fin 128) : List ℤ :=
  (div30Indexed.filter (fun p => mask.val.testBit p.1)).foldl
    (fun acc p => mulList acc (phi30List p.2)) [1]

/-- Coefficient list of `Q_mask` for `mask : Fin 128`. -/
def splitQList (mask : Fin 128) : List ℤ :=
  (div30Indexed.filter (fun p => !mask.val.testBit p.1)).foldl
    (fun acc p => mulList acc (phi30List p.2)) [1]

/-- Polynomial `P_mask ∈ ℤ[X]` for `mask : Fin 128`. -/
noncomputable def splitP (mask : Fin 128) : Polynomial ℤ := polyOfList (splitPList mask)

/-- Polynomial `Q_mask ∈ ℤ[X]` for `mask : Fin 128`. -/
noncomputable def splitQ (mask : Fin 128) : Polynomial ℤ := polyOfList (splitQList mask)

private def splitAllFrom : List ℕ → Nat → List ℤ → List ℤ → List (Nat × List ℤ × List ℤ)
  | [], m, p, q => [(m, p, q)]
  | d :: ds, m, p, q =>
    splitAllFrom ds (2 * m) p (mulList q (phi30List d)) ++
    splitAllFrom ds (2 * m + 1) (mulList p (phi30List d)) q

private theorem splitAllFrom_spec
    (l : List (ℕ × ℕ)) (pred : Nat → List ℤ → List ℤ → Bool)
    (m : Nat) (p q : List ℤ) (b : Nat → Bool)
    (hall : (splitAllFrom (l.map Prod.snd) m p q).all (fun t => pred t.1 t.2.1 t.2.2) = true) :
    pred (l.foldl (fun acc x => 2 * acc + if b x.1 then 1 else 0) m)
      ((l.filter (fun x => b x.1)).foldl (fun acc x => mulList acc (phi30List x.2)) p)
      ((l.filter (fun x => !b x.1)).foldl (fun acc x => mulList acc (phi30List x.2)) q) = true := by
  induction l generalizing m p q with
  | nil => simpa [splitAllFrom] using hall
  | cons x xs ih =>
    simp only [List.map_cons, splitAllFrom, List.all_append, Bool.and_eq_true] at hall
    simp only [List.foldl_cons, List.filter_cons]
    cases hbx : b x.1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact ih (2 * m) p (mulList q (phi30List x.2)) hall.1
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact ih (2 * m + 1) (mulList p (phi30List x.2)) q hall.2

private theorem div30Indexed_foldl_bits_ok :
    (List.finRange 128).all (fun m =>
      div30Indexed.foldl (fun acc x => 2 * acc + if m.val.testBit x.1 then 1 else 0) 0 == m.val) =
      true := by
  decide +kernel

private theorem div30Indexed_foldl_bits (m : Fin 128) :
    div30Indexed.foldl (fun acc x => 2 * acc + if m.val.testBit x.1 then 1 else 0) 0 = m.val :=
  beq_iff_eq.mp (List.all_eq_true.mp div30Indexed_foldl_bits_ok m (List.mem_finRange m))

private def wfCoeffList (l : List ℤ) : Bool :=
  (!l.isEmpty) && (l.length ≤ 30) && (listCoeff l (l.length - 1) != 0) && (l.sum != 0)

private def maskValOfBools (b0 b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
  (if b6 then 64 else 0)

private theorem maskValOfBools_lt (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    maskValOfBools b0 b1 b2 b3 b4 b5 b6 < 128 := by
  dsimp [maskValOfBools]
  split_ifs <;> omega

private theorem maskValOfBools_testBit_all :
    (Bool.false :: [Bool.true]).all (fun b0 =>
    (Bool.false :: [Bool.true]).all (fun b1 =>
    (Bool.false :: [Bool.true]).all (fun b2 =>
    (Bool.false :: [Bool.true]).all (fun b3 =>
    (Bool.false :: [Bool.true]).all (fun b4 =>
    (Bool.false :: [Bool.true]).all (fun b5 =>
    (Bool.false :: [Bool.true]).all (fun b6 =>
      let m := maskValOfBools b0 b1 b2 b3 b4 b5 b6
      (m.testBit 0 == b0) && (m.testBit 1 == b1) && (m.testBit 2 == b2) &&
      (m.testBit 3 == b3) && (m.testBit 4 == b4) && (m.testBit 5 == b5) &&
      (m.testBit 6 == b6)))))))) = true := by
  decide +kernel

private theorem maskValOfBools_testBit (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    let m := maskValOfBools b0 b1 b2 b3 b4 b5 b6
    m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧
    m.testBit 3 = b3 ∧ m.testBit 4 = b4 ∧ m.testBit 5 = b5 ∧ m.testBit 6 = b6 := by
  have hb : ∀ b : Bool, b ∈ (Bool.false :: [Bool.true]) := by intro b; cases b <;> simp
  have h := List.all_eq_true.mp maskValOfBools_testBit_all b0 (hb b0)
  have h := List.all_eq_true.mp h b1 (hb b1)
  have h := List.all_eq_true.mp h b2 (hb b2)
  have h := List.all_eq_true.mp h b3 (hb b3)
  have h := List.all_eq_true.mp h b4 (hb b4)
  have h := List.all_eq_true.mp h b5 (hb b5)
  have h := List.all_eq_true.mp h b6 (hb b6)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private theorem prod_cyclotomic_filter_eq_foldl :
    ∀ (l : List (ℕ × ℕ)), (l.map Prod.snd).Nodup →
      (∀ p ∈ l, Polynomial.cyclotomic p.2 ℤ = polyOfList (phi30List p.2)) →
      ∀ (acc : List ℤ),
      polyOfList acc * ∏ d ∈ (l.map Prod.snd).toFinset, Polynomial.cyclotomic d ℤ =
        polyOfList (l.foldl (fun cur p => mulList cur (phi30List p.2)) acc)
  | [], _, _, acc => by simp
  | p :: l, hnd, hcyc, acc => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hmem_l : p.2 ∉ (l.map Prod.snd).toFinset := by
      simpa [List.mem_toFinset] using hnd.1
    have hcyc_p : Polynomial.cyclotomic p.2 ℤ = polyOfList (phi30List p.2) :=
      hcyc p (by simp)
    have hcyc_l : ∀ q ∈ l, Polynomial.cyclotomic q.2 ℤ = polyOfList (phi30List q.2) :=
      fun q hq => hcyc q (by simp [hq])
    rw [List.map_cons, List.toFinset_cons, Finset.prod_insert hmem_l,
      List.foldl_cons, ← mul_assoc, hcyc_p, ← polyOfList_mul]
    exact prod_cyclotomic_filter_eq_foldl l hnd.2 hcyc_l (mulList acc (phi30List p.2))

private theorem nodup_filter_snd {l : List (ℕ × ℕ)} (hnd : (l.map Prod.snd).Nodup)
    (pred : ℕ × ℕ → Bool) :
    (((l.filter pred).map Prod.snd).Nodup) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.filter_cons]
    split_ifs
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hqp⟩
    · exact ih hnd.2

/-- Every normalized split `P * Q = geomPoly 30` equals `(splitP mask, splitQ mask)`
for some `mask : Fin 128`. -/
theorem univariate_cyclotomic_split_30 {P Q : Polynomial ℤ}
    (hPQ : P * Q = geomPoly 30) (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1) :
    ∃ mask : Fin 128, P = splitP mask ∧ Q = splitQ mask := by
  classical
  obtain ⟨S, hS_sub, hP_eq, hQ_eq⟩ :=
    univariate_cyclotomic_split (by omega : 1 ≤ 30) hPQ hP0 hQ0
  have hdiv30 : (30 : ℕ).divisors.erase 1 = {2, 3, 5, 6, 10, 15, 30} := by decide +kernel
  rw [hdiv30] at hS_sub hQ_eq
  let mask : Fin 128 :=
    ⟨maskValOfBools (decide (2 ∈ S)) (decide (3 ∈ S)) (decide (5 ∈ S))
      (decide (6 ∈ S)) (decide (10 ∈ S)) (decide (15 ∈ S)) (decide (30 ∈ S)),
      maskValOfBools_lt _ _ _ _ _ _ _⟩
  have hbits := maskValOfBools_testBit (decide (2 ∈ S)) (decide (3 ∈ S)) (decide (5 ∈ S))
    (decide (6 ∈ S)) (decide (10 ∈ S)) (decide (15 ∈ S)) (decide (30 ∈ S))
  have htest : ∀ p ∈ div30Indexed, mask.val.testBit p.1 = decide (p.2 ∈ S) := by
    intro p hp
    simp only [div30Indexed, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbits.2.2.2.2.2.2
    · exact hbits.2.2.2.2.2.1
    · exact hbits.2.2.2.2.1
    · exact hbits.2.2.2.1
    · exact hbits.2.2.1
    · exact hbits.2.1
    · exact hbits.1
  have hdiv_mem : ∀ p ∈ div30Indexed, p.2 ∈ ({2, 3, 5, 6, 10, 15, 30} : Finset ℕ) := by
    intro p hp
    simp only [div30Indexed, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmem_div : ∀ d ∈ ({2, 3, 5, 6, 10, 15, 30} : Finset ℕ), ∃ i, (i, d) ∈ div30Indexed := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [div30Indexed]⟩
    · exact ⟨1, by simp [div30Indexed]⟩
    · exact ⟨2, by simp [div30Indexed]⟩
    · exact ⟨3, by simp [div30Indexed]⟩
    · exact ⟨4, by simp [div30Indexed]⟩
    · exact ⟨5, by simp [div30Indexed]⟩
    · exact ⟨6, by simp [div30Indexed]⟩
  have hS_set :
      ((div30Indexed.filter (fun p => mask.val.testBit p.1)).map Prod.snd).toFinset = S := by
    ext d
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hp, htb⟩, rfl⟩
      rw [htest (a, b) hp, decide_eq_true_iff] at htb
      exact htb
    · intro hdS
      obtain ⟨i, hi⟩ := hmem_div d (hS_sub hdS)
      refine ⟨i, d, ⟨hi, ?_⟩, rfl⟩
      rw [htest (i, d) hi, decide_eq_true_iff]
      exact hdS
  have hQ_set :
      ((div30Indexed.filter (fun p => !mask.val.testBit p.1)).map Prod.snd).toFinset =
        ({2, 3, 5, 6, 10, 15, 30} : Finset ℕ) \ S := by
    ext d
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Prod.exists, Finset.mem_sdiff]
    constructor
    · rintro ⟨a, b, ⟨hp, htb⟩, rfl⟩
      rw [htest (a, b) hp, Bool.not_eq_true', decide_eq_false_iff_not] at htb
      exact ⟨hdiv_mem (a, b) hp, htb⟩
    · rintro ⟨hd30, hdS⟩
      obtain ⟨i, hi⟩ := hmem_div d hd30
      refine ⟨i, d, ⟨hi, ?_⟩, rfl⟩
      rw [htest (i, d) hi, Bool.not_eq_true', decide_eq_false_iff_not]
      exact hdS
  have hnd_all : (div30Indexed.map Prod.snd).Nodup := by decide +kernel
  have hcyc_all : ∀ p ∈ div30Indexed,
      Polynomial.cyclotomic p.2 ℤ = polyOfList (phi30List p.2) :=
    fun p hp => cyclotomic_eq_polyOfList_mem (hdiv_mem p hp)
  refine ⟨mask, ?_, ?_⟩
  · have h := prod_cyclotomic_filter_eq_foldl
      (div30Indexed.filter (fun p => mask.val.testBit p.1))
      (nodup_filter_snd hnd_all _)
      (fun p hp => hcyc_all p (List.mem_filter.mp hp).1) [1]
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one, one_mul] at h
    rw [hP_eq, ← hS_set, h]
    rfl
  · have h := prod_cyclotomic_filter_eq_foldl
      (div30Indexed.filter (fun p => !mask.val.testBit p.1))
      (nodup_filter_snd hnd_all _)
      (fun p hp => hcyc_all p (List.mem_filter.mp hp).1) [1]
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one, one_mul] at h
    rw [hQ_eq, ← hQ_set, h]
    rfl

end Cyclotomic30

section RefuteBoundedMultiple

/-- The bounded-multiple predicate `\mathcal B(T, E, h)` of `\eqref{eq:bounded}`:
there exists `S ∈ ℤ[X]` with `deg S < 30`, `T ∣ S`, `S(1) = T(1)`, and
`1_{i ∈ E} ≤ S[X^i] ≤ h` for all `i : Fin 30`. -/
def HasBoundedMultiple (T : Polynomial ℤ) (E : Finset (Fin 30)) (h : ℤ) : Prop :=
  ∃ S : Polynomial ℤ,
    S.natDegree < 30 ∧
    T ∣ S ∧
    S.eval 1 = T.eval 1 ∧
    ∀ i : Fin 30, (if i ∈ E then (1 : ℤ) else 0) ≤ S.coeff i.val ∧ S.coeff i.val ≤ h

/-- Box-generalized bounded-multiple predicate used for branch-and-bound Farkas refutation. -/
def HasBoundedMultipleBox (T : Polynomial ℤ) (lo hi : Fin 30 → ℤ) : Prop :=
  ∃ S : Polynomial ℤ,
    S.natDegree < 30 ∧
    T ∣ S ∧
    S.eval 1 = T.eval 1 ∧
    ∀ i : Fin 30, lo i ≤ S.coeff i.val ∧ S.coeff i.val ≤ hi i

theorem hasBoundedMultiple_iff_box (T : Polynomial ℤ) (E : Finset (Fin 30)) (h : ℤ) :
    HasBoundedMultiple T E h ↔
      HasBoundedMultipleBox T (fun i => if i ∈ E then 1 else 0) (fun _ => h) :=
  Iff.rfl

/-- Certificate tree for refuting `HasBoundedMultipleBox T lo hi`:
either a Farkas linear dual `v ∈ ℤ^30`, or a binary coefficient split on `S[X^idx]`. -/
inductive RefuteCert : Type
  | farkas (dual : List ℤ)
  | split (idx : Nat) (mid : ℤ) (left right : RefuteCert)
  deriving Repr

private def dotAligned : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs =>
    if a == 0 || b == 0 then dotAligned as bs
    else if a == 1 then b + dotAligned as bs
    else if a == -1 then -b + dotAligned as bs
    else a * b + dotAligned as bs

private def checkOrtho (diffT : List ℤ) : Nat → List ℤ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, d :: ds => (dotAligned (d :: ds) diffT == 0) && checkOrtho diffT k ds

private def boundsSum : List ℤ → List ℤ → List ℤ → ℤ × ℤ
  | [], _, _ => (0, 0)
  | _, [], _ => (0, 0)
  | _, _, [] => (0, 0)
  | v :: vs, l :: ls, h :: hs =>
    let p := boundsSum vs ls hs
    if v == 0 then p
    else
      let vl := if v == 1 then l else if v == -1 then -l else v * l
      let vh := if v == 1 then h else if v == -1 then -h else v * h
      if vl ≤ vh then (vl + p.1, vh + p.2) else (vh + p.1, vl + p.2)

private def checkFarkasFast (tCoeffs diffT : List ℤ) (k : Nat) (lo hi dual : List ℤ) : Bool :=
  (dual.length == 30) &&
  checkOrtho diffT k dual &&
  (let lhs := dotAligned dual tCoeffs
   let b := boundsSum dual lo hi
   lhs < b.1 || b.2 < lhs)

/-- Fast pure-kernel Farkas dual check for a box `[lo, hi]`. -/
def checkFarkasBox (tCoeffs lo hi dual : List ℤ) : Bool :=
  checkFarkasFast tCoeffs (mulList [-1, 1] tCoeffs) (30 - tCoeffs.length) lo hi dual

private def checkRefuteCertAux (tCoeffs diffT : List ℤ) (k : Nat) (lo hi : List ℤ) :
    RefuteCert → Bool
  | .farkas dual => checkFarkasFast tCoeffs diffT k lo hi dual
  | .split idx mid left right =>
    (idx < 30) &&
    checkRefuteCertAux tCoeffs diffT k lo (hi.set idx (min (listCoeff hi idx) mid)) left &&
    checkRefuteCertAux tCoeffs diffT k (lo.set idx (max (listCoeff lo idx) (mid + 1))) hi right

/-- Recursive certificate checker for `RefuteCert`. -/
def checkRefuteCert (tCoeffs lo hi : List ℤ) (cert : RefuteCert) : Bool :=
  checkRefuteCertAux tCoeffs (mulList [-1, 1] tCoeffs) (30 - tCoeffs.length) lo hi cert

private theorem dotAligned_eq (l₁ l₂ : List ℤ) :
    dotAligned l₁ l₂ = ∑ m ∈ Finset.range l₂.length, listCoeff l₁ m * listCoeff l₂ m := by
  induction l₂ generalizing l₁ with
  | nil => cases l₁ <;> simp [dotAligned]
  | cons b bs ih =>
    cases l₁ with
    | nil => simp [dotAligned]
    | cons a as =>
      dsimp [dotAligned]
      rw [Finset.sum_range_succ']
      simp only [listCoeff_cons_zero, listCoeff_cons_succ]
      rw [← ih as]
      split_ifs with h0 h1 hm1
      · simp only [Bool.or_eq_true, beq_iff_eq] at h0
        rcases h0 with rfl | rfl <;> ring
      · rw [beq_iff_eq.mp h1]; ring
      · rw [beq_iff_eq.mp hm1]; ring
      · ring

private theorem listCoeff_drop (j : ℕ) (l : List ℤ) (m : ℕ) :
    listCoeff (l.drop j) m = listCoeff l (j + m) := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons, ih l, Nat.succ_add, listCoeff_cons_succ]

private theorem checkOrtho_eq (diffT : List ℤ) (k : ℕ) (l : List ℤ) :
    checkOrtho diffT k l = true → ∀ j < k, dotAligned (l.drop j) diffT = 0 := by
  induction k generalizing l with
  | zero => intro _ j hj; omega
  | succ k ih =>
    cases l with
    | nil => intro h; simp [checkOrtho] at h
    | cons d ds =>
      intro h j hj
      simp only [checkOrtho, Bool.and_eq_true, beq_iff_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ j =>
        rw [List.drop_succ_cons]
        exact ih ds h.2 j (by omega)

private theorem boundsSum_cons (v l h : ℤ) (vs ls hs : List ℤ) :
    (boundsSum (v :: vs) (l :: ls) (h :: hs)).1 =
      min (v * l) (v * h) + (boundsSum vs ls hs).1 ∧
    (boundsSum (v :: vs) (l :: ls) (h :: hs)).2 =
      max (v * l) (v * h) + (boundsSum vs ls hs).2 := by
  dsimp [boundsSum]
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hv0b : (v == 0) = false := beq_false_of_ne hv0
    simp only [hv0b, Bool.false_eq_true, ↓reduceIte]
    have hvl : (if v == 1 then l else if v == -1 then -l else v * l) = v * l := by
      split_ifs with h1 hm1
      · rw [beq_iff_eq.mp h1, one_mul]
      · rw [beq_iff_eq.mp hm1, neg_one_mul]
      · rfl
    have hvh : (if v == 1 then h else if v == -1 then -h else v * h) = v * h := by
      split_ifs with h1 hm1
      · rw [beq_iff_eq.mp h1, one_mul]
      · rw [beq_iff_eq.mp hm1, neg_one_mul]
      · rfl
    rw [hvl, hvh]
    split_ifs with hle
    · exact ⟨by simp [min_eq_left hle], by simp [max_eq_right hle]⟩
    · have hle' : v * h ≤ v * l := le_of_not_ge hle
      exact ⟨by simp [min_eq_right hle'], by simp [max_eq_left hle']⟩

private theorem boundsSum_eq (n : ℕ) (vs ls hs : List ℤ)
    (hv : vs.length = n) (hl : ls.length = n) (hh : hs.length = n) :
    (boundsSum vs ls hs).1 =
      (∑ i : Fin n, min (listCoeff vs i.val * listCoeff ls i.val)
        (listCoeff vs i.val * listCoeff hs i.val)) ∧
    (boundsSum vs ls hs).2 =
      (∑ i : Fin n, max (listCoeff vs i.val * listCoeff ls i.val)
        (listCoeff vs i.val * listCoeff hs i.val)) := by
  induction n generalizing vs ls hs with
  | zero =>
    cases vs <;> cases ls <;> cases hs <;> simp_all [boundsSum]
  | succ n ih =>
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      cases ls with
      | nil => simp at hl
      | cons l ls =>
        cases hs with
        | nil => simp at hh
        | cons h hs =>
          obtain ⟨ih1, ih2⟩ :=
            ih vs ls hs (by simpa using hv) (by simpa using hl) (by simpa using hh)
          obtain ⟨hc1, hc2⟩ := boundsSum_cons v l h vs ls hs
          rw [hc1, hc2, ih1, ih2, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp

private theorem listCoeff_set_eq (l : List ℤ) (idx : ℕ) (x : ℤ) (i : ℕ)
    (hi : i < l.length) :
    listCoeff (l.set idx x) i = if i = idx then x else listCoeff l i := by
  induction l generalizing idx i with
  | nil => simp at hi
  | cons a l ih =>
    cases idx with
    | zero =>
      cases i with
      | zero => simp
      | succ i => simp
    | succ idx =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.set_cons_succ, listCoeff_cons_succ]
        rw [ih idx i (by simp at hi; omega)]
        simp

private theorem polynomial_expansion_of_hasBoundedMultipleBox
    {tCoeffs : List ℤ} (hne : tCoeffs ≠ []) (hlen : tCoeffs.length ≤ 30)
    (hlast : listCoeff tCoeffs (tCoeffs.length - 1) ≠ 0) (hsum : tCoeffs.sum ≠ 0)
    {S : Polynomial ℤ} (hdeg : S.natDegree < 30) (hdvd : polyOfList tCoeffs ∣ S)
    (hev : S.eval 1 = (polyOfList tCoeffs).eval 1) :
    ∃ R : Polynomial ℤ,
      S = polyOfList tCoeffs +
        ∑ j ∈ Finset.range (30 - tCoeffs.length),
          Polynomial.C (R.coeff j) *
            ((Polynomial.X - 1) * Polynomial.X ^ j * polyOfList tCoeffs) := by
  set T : Polynomial ℤ := polyOfList tCoeffs
  have hT_ne : T ≠ 0 := polyOfList_ne_zero hlast
  have hT_deg : T.natDegree = tCoeffs.length - 1 := polyOfList_natDegree_eq hlast
  have hT_eval1 : T.eval 1 ≠ 0 := by
    dsimp [T]
    rw [polyOfList_eval_one]
    exact hsum
  rcases hdvd with ⟨H, rfl⟩
  have hH_eval1 : H.eval 1 = 1 := by
    rw [Polynomial.eval_mul] at hev
    exact mul_left_cancel₀ hT_eval1 (by simpa using hev)
  have hroot : (H - 1).IsRoot 1 := by simp [Polynomial.IsRoot, hH_eval1]
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hH_eq : H = 1 + (Polynomial.X - 1) * R := by
    calc
      H = 1 + (H - 1) := by ring
      _ = 1 + (Polynomial.X - Polynomial.C 1) * R := by rw [hR]
      _ = 1 + (Polynomial.X - 1) * R := by simp
  have hS_eq : T * H = T + (Polynomial.X - 1) * T * R := by
    rw [hH_eq]; ring
  have hR_coeff : ∀ j, 30 - tCoeffs.length ≤ j → R.coeff j = 0 := by
    intro j hj
    by_cases hR0 : R = 0
    · simp [hR0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hX1_ne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
      have hXT_ne : (Polynomial.X - 1 : Polynomial ℤ) * T ≠ 0 := mul_ne_zero hX1_ne hT_ne
      have hdeg_X1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_sub_C (1 : ℤ)
      have hdeg_XT : ((Polynomial.X - 1 : Polynomial ℤ) * T).natDegree = tCoeffs.length := by
        have hlc_X1 : (Polynomial.X - 1 : Polynomial ℤ).leadingCoeff = 1 := by
          simpa using Polynomial.leadingCoeff_X_sub_C (1 : ℤ)
        rw [Polynomial.natDegree_mul' (by
          rw [hlc_X1, one_mul]
          exact Polynomial.leadingCoeff_ne_zero.mpr hT_ne), hdeg_X1, hT_deg]
        have hpos : 1 ≤ tCoeffs.length := List.length_pos_of_ne_nil hne
        omega
      have hdeg_XTR : ((Polynomial.X - 1 : Polynomial ℤ) * T * R).natDegree =
          tCoeffs.length + R.natDegree := by
        have hlc : ((Polynomial.X - 1 : Polynomial ℤ) * T).leadingCoeff * R.leadingCoeff ≠ 0 :=
          mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hXT_ne)
            (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        rw [Polynomial.natDegree_mul' hlc, hdeg_XT]
      by_contra hge
      have hR_ge : 30 - tCoeffs.length ≤ R.natDegree := by omega
      have hlt : T.natDegree < ((Polynomial.X - 1 : Polynomial ℤ) * T * R).natDegree := by
        rw [hT_deg, hdeg_XTR]; omega
      have hS_deg : (T * H).natDegree = ((Polynomial.X - 1 : Polynomial ℤ) * T * R).natDegree := by
        rw [hS_eq]
        exact Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
      rw [hS_deg, hdeg_XTR] at hdeg
      omega
  have hR_sum : R = ∑ j ∈ Finset.range (30 - tCoeffs.length),
      Polynomial.C (R.coeff j) * Polynomial.X ^ j := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < 30 - tCoeffs.length
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [hR_coeff k (by omega), Finset.sum_eq_zero]
      intro j hj
      rw [Finset.mem_range] at hj
      have hne_jk : k ≠ j := by omega
      simp [hne_jk]
  refine ⟨R, ?_⟩
  rw [hS_eq]
  conv_lhs =>
    arg 2
    rw [hR_sum]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem checkFarkasFast_sound
    {tCoeffs lo hi dual : List ℤ}
    (hne : tCoeffs ≠ []) (hlen : tCoeffs.length ≤ 30)
    (hlast : listCoeff tCoeffs (tCoeffs.length - 1) ≠ 0) (hsum : tCoeffs.sum ≠ 0)
    (hlo : lo.length = 30) (hhi : hi.length = 30)
    (hcheck : checkFarkasFast tCoeffs (mulList [-1, 1] tCoeffs) (30 - tCoeffs.length) lo hi dual = true) :
    ¬ HasBoundedMultipleBox (polyOfList tCoeffs)
        (fun i => listCoeff lo i.val) (fun i => listCoeff hi i.val) := by
  dsimp [checkFarkasFast] at hcheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨hdual_len, h_ortho_bool⟩, h_gap⟩
  have h_ortho := checkOrtho_eq (mulList [-1, 1] tCoeffs) (30 - tCoeffs.length) dual h_ortho_bool
  rintro ⟨S, hS_deg, hS_dvd, hS_ev, hS_box⟩
  obtain ⟨R, hS_exp⟩ := polynomial_expansion_of_hasBoundedMultipleBox
    hne hlen hlast hsum hS_deg hS_dvd hS_ev
  set diffT := mulList [-1, 1] tCoeffs
  have hdiffT_eq : polyOfList diffT = (Polynomial.X - 1) * polyOfList tCoeffs := by
    dsimp [diffT]
    rw [polyOfList_mul]
    have hX1 : polyOfList [-1, 1] = Polynomial.X - 1 := by simp; ring
    rw [hX1]
  have hdiffT_len : diffT.length = tCoeffs.length + 1 :=
    mulList_length_cons (-1) 1 (by decide) hne
  have h_ortho_fin : ∀ j ∈ Finset.range (30 - tCoeffs.length),
      ∑ i : Fin 30, listCoeff dual i.val *
        ((Polynomial.X - 1) * Polynomial.X ^ j * polyOfList tCoeffs).coeff i.val = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hdot0 : dotAligned (dual.drop j) diffT = 0 := h_ortho j hj
    rw [dotAligned_eq] at hdot0
    simp_rw [listCoeff_drop] at hdot0
    have hmul_eq : (Polynomial.X - 1 : Polynomial ℤ) * Polynomial.X ^ j * polyOfList tCoeffs =
        Polynomial.X ^ j * polyOfList diffT := by
      rw [hdiffT_eq]; ring
    rw [hmul_eq]
    have hsum_eq : (∑ i : Fin 30, listCoeff dual i.val * (Polynomial.X ^ j * polyOfList diffT).coeff i.val) =
        ∑ i ∈ Finset.range 30, listCoeff dual i * (Polynomial.X ^ j * polyOfList diffT).coeff i :=
      Fin.sum_univ_eq_sum_range
        (fun i => listCoeff dual i * (Polynomial.X ^ j * polyOfList diffT).coeff i) 30
    rw [hsum_eq]
    have hcoeff_shift : ∀ i : ℕ, (Polynomial.X ^ j * polyOfList diffT).coeff i =
        if j ≤ i then listCoeff diffT (i - j) else 0 := by
      intro i
      rw [Polynomial.coeff_X_pow_mul', polyOfList_coeff]
    simp_rw [hcoeff_shift]
    have hj_len : j + diffT.length ≤ 30 := by omega
    have hsplit_j : ∑ i ∈ Finset.range 30,
        listCoeff dual i * (if j ≤ i then listCoeff diffT (i - j) else 0) =
        ∑ m ∈ Finset.range diffT.length, listCoeff dual (j + m) * listCoeff diffT m := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : j ≤ 30)]
      have h1 : ∑ i ∈ Finset.range j,
          listCoeff dual i * (if j ≤ i then listCoeff diffT (i - j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp [show ¬ j ≤ i by omega]
      rw [h1, zero_add]
      have hIco : Finset.Ico j 30 =
          Finset.Ico j (j + diffT.length) ∪ Finset.Ico (j + diffT.length) 30 := by
        ext i
        simp only [Finset.mem_union, Finset.mem_Ico]
        omega
      rw [hIco, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j (j + diffT.length) 30)]
      have h2 : ∑ i ∈ Finset.Ico (j + diffT.length) 30,
          listCoeff dual i * (if j ≤ i then listCoeff diffT (i - j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [if_pos (by omega), listCoeff_eq_zero_of_le diffT (i - j) (by omega), mul_zero]
      rw [h2, add_zero]
      have hbij : ∑ i ∈ Finset.Ico j (j + diffT.length),
          listCoeff dual i * (if j ≤ i then listCoeff diffT (i - j) else 0) =
          ∑ m ∈ Finset.range diffT.length, listCoeff dual (j + m) * listCoeff diffT m := by
        refine Finset.sum_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h
          rw [Finset.mem_Ico] at hi₁ hi₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨j + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [if_pos hi.1, show j + (i - j) = i by omega]
      exact hbij
    rw [hsplit_j, hdot0]
  have hS_dot : (∑ i : Fin 30, listCoeff dual i.val * S.coeff i.val) =
      ∑ i : Fin 30, listCoeff dual i.val * listCoeff tCoeffs i.val := by
    have hcoeff_S : ∀ i : Fin 30, S.coeff i.val =
        listCoeff tCoeffs i.val + ∑ j ∈ Finset.range (30 - tCoeffs.length),
          R.coeff j * ((Polynomial.X - 1) * Polynomial.X ^ j * polyOfList tCoeffs).coeff i.val := by
      intro i
      conv_lhs => rw [hS_exp]
      rw [Polynomial.coeff_add, polyOfList_coeff, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul]
    simp_rw [hcoeff_S, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hzero : (∑ i : Fin 30, ∑ j ∈ Finset.range (30 - tCoeffs.length),
        listCoeff dual i.val *
          (R.coeff j * ((Polynomial.X - 1) * Polynomial.X ^ j * polyOfList tCoeffs).coeff i.val)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      calc
        (∑ i : Fin 30, listCoeff dual i.val *
            (R.coeff j * ((Polynomial.X - 1) * Polynomial.X ^ j * polyOfList tCoeffs).coeff i.val))
            = ∑ i : Fin 30, R.coeff j * (listCoeff dual i.val *
                ((Polynomial.X - 1) * Polynomial.X ^ j * polyOfList tCoeffs).coeff i.val) := by
          refine Finset.sum_congr rfl fun i _ => by ring
        _ = R.coeff j * ∑ i : Fin 30, listCoeff dual i.val *
              ((Polynomial.X - 1) * Polynomial.X ^ j * polyOfList tCoeffs).coeff i.val := by
          rw [← Finset.mul_sum]
        _ = 0 := by rw [h_ortho_fin j hj, mul_zero]
    rw [hzero, add_zero]
  have h_bounds :
      (∑ i : Fin 30, min (listCoeff dual i.val * listCoeff lo i.val)
          (listCoeff dual i.val * listCoeff hi i.val)) ≤
        (∑ i : Fin 30, listCoeff dual i.val * S.coeff i.val) ∧
      (∑ i : Fin 30, listCoeff dual i.val * S.coeff i.val) ≤
        ∑ i : Fin 30, max (listCoeff dual i.val * listCoeff lo i.val)
          (listCoeff dual i.val * listCoeff hi i.val) := by
    constructor <;> refine Finset.sum_le_sum fun i _ => ?_
    · obtain ⟨hlo_i, hhi_i⟩ := hS_box i
      by_cases hv : 0 ≤ listCoeff dual i.val
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo_i hv)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi_i (by omega))
    · obtain ⟨hlo_i, hhi_i⟩ := hS_box i
      by_cases hv : 0 ≤ listCoeff dual i.val
      · exact (mul_le_mul_of_nonneg_left hhi_i hv).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left hlo_i (by omega)).trans (le_max_left _ _)
  have hdot_t : dotAligned dual tCoeffs =
      ∑ i : Fin 30, listCoeff dual i.val * listCoeff tCoeffs i.val := by
    rw [dotAligned_eq]
    symm
    rw [Fin.sum_univ_eq_sum_range (fun i => listCoeff dual i * listCoeff tCoeffs i),
      ← Finset.sum_range_add_sum_Ico _ hlen]
    have hzero_tail : ∑ i ∈ Finset.Ico tCoeffs.length 30,
        listCoeff dual i * listCoeff tCoeffs i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [listCoeff_eq_zero_of_le tCoeffs i hi.1, mul_zero]
    rw [hzero_tail, add_zero]
  obtain ⟨hb1, hb2⟩ := boundsSum_eq 30 dual lo hi hdual_len hlo hhi
  rw [hS_dot, ← hdot_t] at h_bounds
  rw [hb1, hb2] at h_gap
  omega

theorem checkFarkasBox_sound
    {tCoeffs lo hi dual : List ℤ}
    (hne : tCoeffs ≠ []) (hlen : tCoeffs.length ≤ 30)
    (hlast : listCoeff tCoeffs (tCoeffs.length - 1) ≠ 0) (hsum : tCoeffs.sum ≠ 0)
    (hlo : lo.length = 30) (hhi : hi.length = 30)
    (hcheck : checkFarkasBox tCoeffs lo hi dual = true) :
    ¬ HasBoundedMultipleBox (polyOfList tCoeffs)
        (fun i => listCoeff lo i.val) (fun i => listCoeff hi i.val) :=
  checkFarkasFast_sound hne hlen hlast hsum hlo hhi hcheck

theorem checkRefuteCert_sound
    {tCoeffs : List ℤ} (hne : tCoeffs ≠ []) (hlen : tCoeffs.length ≤ 30)
    (hlast : listCoeff tCoeffs (tCoeffs.length - 1) ≠ 0) (hsum : tCoeffs.sum ≠ 0)
    (cert : RefuteCert) :
    ∀ lo hi : List ℤ, lo.length = 30 → hi.length = 30 →
      checkRefuteCert tCoeffs lo hi cert = true →
      ¬ HasBoundedMultipleBox (polyOfList tCoeffs)
          (fun i => listCoeff lo i.val) (fun i => listCoeff hi i.val) := by
  dsimp [checkRefuteCert]
  induction cert with
  | farkas dual =>
    intro lo hi hlo hhi hcheck
    exact checkFarkasFast_sound hne hlen hlast hsum hlo hhi hcheck
  | split idx mid left right ihL ihR =>
    intro lo hi hlo hhi hcheck hbox
    dsimp [checkRefuteCertAux] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨hidx, hL⟩, hR⟩
    rcases hbox with ⟨S, hS_deg, hS_dvd, hS_ev, hS_box⟩
    by_cases hcmp : S.coeff idx ≤ mid
    · apply ihL lo (hi.set idx (min (listCoeff hi idx) mid)) hlo (by simp [hhi]) hL
      refine ⟨S, hS_deg, hS_dvd, hS_ev, fun i => ?_⟩
      obtain ⟨hlo_i, hhi_i⟩ := hS_box i
      refine ⟨hlo_i, ?_⟩
      dsimp only
      rw [listCoeff_set_eq hi idx _ i.val (by omega)]
      split_ifs with heq
      · subst heq
        exact le_min hhi_i hcmp
      · exact hhi_i
    · apply ihR (lo.set idx (max (listCoeff lo idx) (mid + 1))) hi (by simp [hlo]) hhi hR
      refine ⟨S, hS_deg, hS_dvd, hS_ev, fun i => ?_⟩
      obtain ⟨hlo_i, hhi_i⟩ := hS_box i
      refine ⟨?_, hhi_i⟩
      dsimp only
      rw [listCoeff_set_eq lo idx _ i.val (by omega)]
      split_ifs with heq
      · subst heq
        exact max_le hlo_i (by omega)
      · exact hlo_i

private theorem ne_nil_of_isEmpty_eq_false {α : Type*} {l : List α} (h : l.isEmpty = false) :
    l ≠ [] := by
  intro hnil; subst hnil; simp at h

private def loOfReqList (req : List Nat) : List ℤ :=
  (List.range 30).map (fun i => if i ∈ req then 1 else 0)

private theorem loOfReqList_length (req : List Nat) : (loOfReqList req).length = 30 := by
  simp [loOfReqList]

private theorem listCoeff_append_eq (l₁ l₂ : List ℤ) (m : ℕ) :
    listCoeff (l₁ ++ l₂) m =
      if m < l₁.length then listCoeff l₁ m else listCoeff l₂ (m - l₁.length) := by
  induction l₁ generalizing m with
  | nil => simp
  | cons a l₁ ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.cons_append, listCoeff_cons_succ, List.length_cons,
        Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
      exact ih m

private theorem listCoeff_loOfReqList (req : List Nat) (i : Fin 30) :
    listCoeff (loOfReqList req) i.val = if i.val ∈ req then 1 else 0 := by
  have h : ∀ (n k : ℕ), k < n →
      listCoeff ((List.range n).map (fun j => if j ∈ req then (1 : ℤ) else 0)) k =
        if k ∈ req then 1 else 0 := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [List.range_succ, List.map_append, List.map_singleton, listCoeff_append_eq]
      simp only [List.length_map, List.length_range]
      by_cases hkn : k < n
      · rw [if_pos hkn]
        exact ih k hkn
      · rw [if_neg hkn]
        have hkn_eq : k = n := by omega
        subst hkn_eq
        simp
  exact h 30 i.val i.isLt

private theorem listCoeff_replicate_30 (h : ℤ) (i : Fin 30) :
    listCoeff (List.replicate 30 h) i.val = h := by
  have hgen : ∀ (n k : ℕ), k < n → listCoeff (List.replicate n h) k = h := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      cases k with
      | zero => simp [List.replicate_succ]
      | succ k =>
        simp only [List.replicate_succ, listCoeff_cons_succ]
        exact ih k (by omega)
  exact hgen 30 i.val i.isLt

private theorem not_hasBoundedMultiple_of_cert
    {tCoeffs : List ℤ} (hne : tCoeffs ≠ []) (hlen : tCoeffs.length ≤ 30)
    (hlast : listCoeff tCoeffs (tCoeffs.length - 1) ≠ 0) (hsum : tCoeffs.sum ≠ 0)
    {req : List Nat} {E : Finset (Fin 30)}
    (hE : ∀ i : Fin 30, i ∈ E ↔ i.val ∈ req)
    {h : ℤ} {cert : RefuteCert}
    (hcheck : checkRefuteCert tCoeffs (loOfReqList req) (List.replicate 30 h) cert = true) :
    ¬ HasBoundedMultiple (polyOfList tCoeffs) E h := by
  rw [hasBoundedMultiple_iff_box]
  have hbox := checkRefuteCert_sound hne hlen hlast hsum cert
    (loOfReqList req) (List.replicate 30 h) (loOfReqList_length req) (by simp) hcheck
  intro H
  apply hbox
  rcases H with ⟨S, hdeg, hdvd, hev, hS⟩
  refine ⟨S, hdeg, hdvd, hev, fun i => ?_⟩
  dsimp only
  rw [listCoeff_loOfReqList, listCoeff_replicate_30]
  have hi := hS i
  by_cases hm : i ∈ E
  · have hm' : i.val ∈ req := (hE i).mp hm
    simpa [hm, hm'] using hi
  · have hm' : i.val ∉ req := fun h' => hm ((hE i).mpr h')
    simpa [hm, hm'] using hi

/-- The 38 guard-surviving masks of Appendix A. -/
def guardSurvivors : List Nat :=
  [4, 5, 6, 7, 12, 13, 14, 15, 21, 22, 23, 29, 31, 37, 38, 39, 46, 47, 53, 54,
   55, 63, 69, 70, 71, 77, 78, 79, 85, 87, 93, 95, 102, 103, 110, 111, 119, 127]

private def guardReq (kind : Nat) : List Nat :=
  if kind == 0 then [0, 2] else [0, 3, 6]

private def slotShift (sidx : Nat) : Nat :=
  if sidx == 0 then 5 else if sidx == 1 then 10 else 15

private def guardCertFor (mask : Nat) : Option (Nat × RefuteCert) :=
  match mask with
  | 0 => some (0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1])
  | 1 => some (0, RefuteCert.farkas [-1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0])
  | 2 => some (1, RefuteCert.farkas [-1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0])
  | 3 => some (1, RefuteCert.farkas [-1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0])
  | 8 => some (0, RefuteCert.farkas [-1, -2, -2, -1, 0, 0, -1, -2, -2, -1, 0, 0, -1, -2, -2, -1, 0, 0, -1, -2, -2, -1, 0, 0, -1, -2, -2, -1, 0, 0])
  | 9 => some (0, RefuteCert.farkas [-1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 0])
  | 10 => some (1, RefuteCert.farkas [-1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0])
  | 11 => some (1, RefuteCert.farkas [-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])
  | 16 => some (0, RefuteCert.farkas [-10, -7, -10, -8, 0, 0, -3, 0, -2, -10, -10, -7, -10, -8, 0, 0, -3, 0, -2, -10, -10, -7, -10, -8, 0, 0, -3, 0, -2, -10])
  | 17 => some (0, RefuteCert.farkas [-1, -1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0])
  | 18 => some (0, RefuteCert.farkas [-2, -2, -2, -1, 0, 0, 0, 0, -1, -2, -2, -2, -2, -1, 0, 0, 0, 0, -1, -2, -2, -2, -2, -1, 0, 0, 0, 0, -1, -2])
  | 19 => some (1, RefuteCert.farkas [-1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0])
  | 20 => some (1, RefuteCert.farkas [-1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0])
  | 24 => some (0, RefuteCert.farkas [-11, -8, -10, -7, 0, -3, -8, -4, -3, -8, -7, -6, -12, -11, -2, -1, -4, -2, -5, -12, -9, -4, -8, -9, -4, -5, -6, 0, -1, -10])
  | 25 => some (0, RefuteCert.farkas [-2, -1, -2, -2, -2, 0, -1, 0, 0, 0, -2, -1, -2, -2, -2, 0, -1, 0, 0, 0, -2, -1, -2, -2, -2, 0, -1, 0, 0, 0])
  | 26 => some (0, RefuteCert.farkas [-5, -5, -13, -5, 0, -5, 0, 0, -8, -5, -5, -10, -5, -5, -8, 0, 0, -5, 0, -5, -13, -5, -5, -10, 0, 0, -8, 0, 0, -10])
  | 27 => some (1, RefuteCert.farkas [-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0])
  | 28 => some (0, RefuteCert.split 6 (0) (RefuteCert.split 8 (0) (RefuteCert.split 14 (0) (RefuteCert.split 16 (0) (RefuteCert.farkas [0, -3, -13, -3, 0, -2, 3, -3, -3, -3, 0, 0, -10, -3, -3, -5, 3, 0, 0, -3, -3, -3, -10, 0, 0, -5, 0, -3, 0, 0]) (RefuteCert.farkas [-20, -20, -81, -17, 1, -19, -20, -20, 19, -18, -19, -39, -101, -18, 20, 1, -19, -39, -1, -19, 0, -19, -100, -37, 0, 0, 0, -19, 0, -38])) (RefuteCert.farkas [0, -3, -13, -3, 0, -2, 3, -3, -3, -3, 0, 0, -10, -3, -3, -5, 3, 0, 0, -3, -3, -3, -10, 0, 0, -5, 0, -3, 0, 0])) (RefuteCert.farkas [0, -3, -13, -3, 0, -2, 3, -3, -3, -3, 0, 0, -10, -3, -3, -5, 3, 0, 0, -3, -3, -3, -10, 0, 0, -5, 0, -3, 0, 0])) (RefuteCert.farkas [-130, -30, 0, -25, 3, -27, -30, -30, 0, -25, -100, -30, -30, -55, 3, 3, 0, -30, -30, -55, -100, 0, 0, -55, -27, -27, 0, 0, 0, -55]))
  | 30 => some (1, RefuteCert.split 23 (0) (RefuteCert.split 13 (0) (RefuteCert.split 15 (0) (RefuteCert.split 21 (0) (RefuteCert.split 9 (0) (RefuteCert.split 27 (0) (RefuteCert.farkas [15, 0, 14, -10, 9, 0, 6, 0, 14, 90, 5, 0, 10, -100, 23, 90, -4, 0, 10, 0, 19, 90, 0, -100, 19, 0, 10, 90, 0, 0]) (RefuteCert.farkas [0, 0, 0, 2, 0, 0, 0, 0, 0, -3, 0, 0, 0, 5, 0, -3, 0, 0, 0, 0, 0, -3, 0, 5, 0, 0, 0, -3, 0, 0])) (RefuteCert.farkas [0, 0, 0, 2, 0, 0, 0, 0, 0, -3, 0, 0, 0, 5, 0, -3, 0, 0, 0, 0, 0, -3, 0, 5, 0, 0, 0, -3, 0, 0])) (RefuteCert.farkas [0, 0, 0, 2, 0, 0, 0, 0, 0, -3, 0, 0, 0, 5, 0, -3, 0, 0, 0, 0, 0, -3, 0, 5, 0, 0, 0, -3, 0, 0])) (RefuteCert.farkas [0, 0, 0, 2, 0, 0, 0, 0, 0, -3, 0, 0, 0, 5, 0, -3, 0, 0, 0, 0, 0, -3, 0, 5, 0, 0, 0, -3, 0, 0])) (RefuteCert.farkas [-3, 0, 0, -5, 0, 0, -3, 0, 0, 0, 0, 0, -3, -5, 0, 0, 0, 0, -3, 0, 0, 0, 0, -5, -3, 0, 0, 0, 0, 0])) (RefuteCert.farkas [-3, 0, 0, -5, 0, 0, -3, 0, 0, 0, 0, 0, -3, -5, 0, 0, 0, 0, -3, 0, 0, 0, 0, -5, -3, 0, 0, 0, 0, 0]))
  | 32 => some (0, RefuteCert.farkas [-11, -4, -4, -2, -4, -1, -1, -2, 0, 0, 0, -7, -6, -10, -8, -11, -4, -4, -2, -4, -1, -1, -2, 0, 0, 0, -7, -6, -10, -8])
  | 33 => some (0, RefuteCert.farkas [-9, -4, 0, 1, -9, 0, 0, -2, -10, 0, 0, -5, -7, 0, 0, -9, -4, 0, 1, -9, 0, 0, -2, -10, 0, 0, -5, -7, 0, 0])
  | 34 => some (0, RefuteCert.farkas [-1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 35 => some (1, RefuteCert.farkas [-1, 0, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0])
  | 36 => some (0, RefuteCert.farkas [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 40 => some (0, RefuteCert.farkas [-111, -5, 7, -41, -3, 6, -6, -102, 4, -4, 2, -94, -6, -58, -86, -105, -3, 3, -47, -5, 10, 0, -100, 0, -10, 0, -90, 0, -56, -90])
  | 41 => some (0, RefuteCert.farkas [-101, -25, -26, -3, -18, 4, -12, -18, -4, -3, -18, -60, -57, -82, -86, -89, -43, -22, -15, 0, 0, 0, -36, 0, -15, 0, -64, -45, -100, -82])
  | 42 => some (0, RefuteCert.farkas [-10, -4, -10, -10, -10, 0, -3, 0, 0, 0, 0, -3, 0, 0, 0, -10, -4, -10, -10, -10, 0, -3, 0, 0, 0, 0, -3, 0, 0, 0])
  | 43 => some (1, RefuteCert.farkas [-1, 0, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0])
  | 44 => some (0, RefuteCert.farkas [-5, -1, -5, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, -5, -1, -5, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0])
  | 45 => some (0, RefuteCert.split 8 (0) (RefuteCert.split 27 (0) (RefuteCert.split 6 (0) (RefuteCert.split 3 (0) (RefuteCert.farkas [-7, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, -5, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0]) (RefuteCert.split 24 (0) (RefuteCert.farkas [2, 0, 0, -7, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]) (RefuteCert.farkas [-2, 0, 0, -3, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -5, 0, 0, 4, 0, 0, -2, 0, 0, 4, 0, 0]))) (RefuteCert.farkas [-6, -3, -3, 1, 0, 0, -6, 0, 0, 1, 0, 0, 4, 0, 0, 0, -3, -3, -5, 0, 0, 0, 0, 0, -5, 0, 0, 10, 0, 0])) (RefuteCert.split 5 (0) (RefuteCert.split 11 (0) (RefuteCert.farkas [0, 0, -2, 0, 0, 3, 0, 0, -2, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (RefuteCert.split 29 (0) (RefuteCert.farkas [0, 0, -2, 0, 0, 2, 0, 0, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2]) (RefuteCert.farkas [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -2]))) (RefuteCert.split 14 (0) (RefuteCert.farkas [0, 0, 1, 0, 0, -2, 0, 0, 2, 0, 0, -2, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (RefuteCert.split 9 (0) (RefuteCert.split 11 (0) (RefuteCert.farkas [0, 0, -2, 0, 0, 2, 0, 0, -1, 2, 0, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, -2, 0, 0]) (RefuteCert.farkas [-2, 0, 1, 0, 0, -2, 0, 0, 2, 2, 0, -2, 0, 0, 2, -2, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0])) (RefuteCert.split 11 (0) (RefuteCert.farkas [0, 0, -2, 0, 0, 2, 0, 0, -1, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]) (RefuteCert.farkas [0, 0, 1, 0, 0, -2, 0, 0, 2, 0, 0, -2, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))))) (RefuteCert.split 11 (0) (RefuteCert.farkas [0, 0, -2, 0, 0, 2, 0, 0, -2, 0, 0, 3, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]) (RefuteCert.split 14 (0) (RefuteCert.split 3 (0) (RefuteCert.split 5 (0) (RefuteCert.farkas [-2, 0, -2, 2, 0, 3, 0, 0, -2, 0, 0, 2, 0, 0, -2, -2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (RefuteCert.farkas [-2, 0, 2, 2, 0, -2, 0, 0, 1, 0, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0])) (RefuteCert.split 5 (0) (RefuteCert.farkas [0, 0, -2, 0, 0, 3, 0, 0, -2, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (RefuteCert.farkas [0, 0, 2, 0, 0, -2, 0, 0, 1, 0, 0, -2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]))) (RefuteCert.farkas [-1, 0, -2, 0, -1, 2, 0, 0, -2, 0, 0, 2, 0, 0, -2, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))))
  | 48 => some (0, RefuteCert.farkas [-10, -2, -8, 0, -4, 2, -3, -2, -4, -6, -2, -3, 2, -5, 2, -8, -4, -10, 0, -6, 0, -1, 0, -4, -4, 0, -5, 0, -5, 0])
  | 49 => some (0, RefuteCert.farkas [-11, -3, -3, 1, -2, 1, -3, -3, -3, -1, -1, -3, -3, -7, -7, -10, -6, -6, -2, -3, 0, 0, 0, 0, 0, 0, -6, -6, -10, -8])
  | 50 => some (0, RefuteCert.farkas [-100, -29, -100, -29, -15, 0, -28, 0, -28, -56, 0, -29, 0, -29, -1, -100, -57, -100, -57, -71, 0, 0, 0, 0, 0, 0, -57, 0, -57, -57])
  | 51 => some (0, RefuteCert.split 7 (0) (RefuteCert.farkas [0, 0, -2, 0, 0, 0, 0, 3, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) (RefuteCert.split 12 (0) (RefuteCert.farkas [0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (RefuteCert.farkas [-1, 0, -2, -1, -1, 0, -1, 2, 0, 0, 0, 0, -2, 0, 0, -1, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0])))
  | 52 => some (0, RefuteCert.farkas [-6, -2, -9, 0, -3, 3, -1, -1, 0, 0, -3, 1, 1, 0, 0, -3, 0, -10, 0, -3, 0, -3, 0, 0, 0, 0, 3, 0, 0, 0])
  | 56 => some (0, RefuteCert.farkas [-1016, -387, -1088, -423, -1052, 16, -243, 124, -243, 16, -52, -423, -88, -387, -16, -1000, -333, -1000, -333, -1000, 0, -333, 0, -333, 0, 0, -333, 0, -333, 0])
  | 57 => some (0, RefuteCert.farkas [-117, -37, -117, -38, -32, 33, -9, 19, 11, -29, -11, -42, -23, -95, -27, -100, -40, -76, -11, -67, 0, 0, 0, 0, 0, 0, -67, 2, -62, -40])
  | 58 => some (0, RefuteCert.farkas [-102, -53, -162, -45, 1, 13, -19, 11, -40, -55, -17, -52, -5, -39, 0, -39, 0, -98, -52, -100, -57, -26, 0, -26, 0, 0, -52, 52, 0, -48])
  | 59 => some (0, RefuteCert.split 7 (0) (RefuteCert.farkas [-11, -2, -16, 0, -7, 2, -4, 3, -7, 0, 1, -2, 0, -3, 0, -9, -3, -10, 0, -10, 0, 0, 0, -7, 0, 0, -6, 6, 0, 0]) (RefuteCert.farkas [-10, -2, 0, 0, -4, 3, -4, -10, -4, 0, 0, -2, 0, -6, 0, -4, 0, 0, 0, -10, -3, 0, -4, -4, 0, 0, -6, 0, 0, 0]))
  | 60 => some (0, RefuteCert.farkas [-141, -48, -86, -39, -8, 16, 12, 1, -10, -50, -68, 0, -37, -75, 0, -37, 0, -37, 0, -94, -100, 0, 0, -37, 0, 0, 0, 0, 0, -38])
  | 61 => some (0, RefuteCert.split 23 (0) (RefuteCert.split 9 (0) (RefuteCert.split 6 (0) (RefuteCert.farkas [-3, -4, -14, 0, 1, 4, 4, 0, 2, -1, 0, 0, 0, 0, 0, -3, 0, -10, -3, 0, 0, 0, 0, 9, 0, 0, 0, 0, -3, 3]) (RefuteCert.farkas [-9, -4, -14, 3, -2, 4, -2, 0, 2, 8, 0, 0, -3, 0, 0, -3, 0, -10, -3, 0, 0, 0, 0, 6, 0, 0, 0, 3, 0, 6])) (RefuteCert.farkas [-61, -33, -159, 17, 5, 33, 1, -3, 24, -30, 0, 29, 0, 0, 0, -29, 0, -100, -29, -57, -29, 0, 0, 100, 0, 0, 0, 29, -14, 0])) (RefuteCert.split 6 (0) (RefuteCert.split 9 (0) (RefuteCert.farkas [-13, -5, -9, 1, 0, 5, 1, -1, -1, 4, -5, 0, -3, -3, 0, -4, 0, -10, 0, 0, 0, 0, 0, -4, 0, 0, 5, 0, 0, 0]) (RefuteCert.farkas [-2, 0, -4, -1, 0, 2, 2, 0, 0, -2, -2, 0, 0, 0, 0, -2, 0, -2, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0])) (RefuteCert.farkas [-87, -30, -129, 1, -27, 30, -28, -1, -2, -1, 0, 0, -57, -57, 29, -29, 0, -100, 0, -86, 0, 0, 0, -29, 0, 0, 0, 0, 0, 0])))
  | 62 => some (1, RefuteCert.split 13 (0) (RefuteCert.split 8 (0) (RefuteCert.farkas [-3, 0, 0, -2, 0, 0, -3, 0, 5, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 0]) (RefuteCert.split 9 (0) (RefuteCert.split 12 (0) (RefuteCert.farkas [37, -1, -1, 25, 1, 1, 38, 0, -63, 62, 0, 0, 62, 62, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 25, 0, 0]) (RefuteCert.farkas [-37, 1, 1, -25, -1, -1, -38, 0, 63, 38, 0, 0, -37, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0])) (RefuteCert.farkas [3, 0, 0, 2, 0, 0, 3, 0, -5, -3, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))) (RefuteCert.farkas [-3, 0, 0, -2, 0, 0, -3, 0, 5, 3, 0, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0]))
  | 64 => some (0, RefuteCert.farkas [-2, 0, -1, -1, -1, -1, -1, -1, -1, -2, 0, -2, -1, -1, -2, 0, -2, -1, -1, -1, -1, -1, -1, -1, 0, -2, 0, -1, -1, 0])
  | 65 => some (0, RefuteCert.farkas [-10, 1, -9, 0, -3, -2, -2, -2, -1, -2, -2, -4, -3, -2, -9, -1, -12, -2, -11, -8, -9, -9, -9, -10, -9, -9, -7, -8, -9, -2])
  | 66 => some (0, RefuteCert.farkas [-9, -1, -7, 1, -6, -4, -5, -3, 1, -10, -1, -4, 0, -6, -4, -1, -5, 3, -11, 0, 0, -5, -3, -5, 0, -5, 0, -10, 0, 0])
  | 67 => some (1, RefuteCert.farkas [-13, -2, 2, -15, -5, -3, -5, -5, -6, -8, 0, 2, -15, 2, -1, -2, -3, -5, 0, 0, 0, -10, 0, 3, -7, -5, -5, 0, -7, -2])
  | 68 => some (0, RefuteCert.farkas [-7, 0, -12, 0, 0, -8, -2, -8, 0, 0, -5, -3, -2, 0, 0, -1, -2, 0, 0, 0, 0, 0, -4, 0, 0, -3, 1, -10, 0, 0])
  | 72 => some (0, RefuteCert.farkas [-2, -1, -1, -1, -1, -1, -2, -2, -2, -2, 0, -2, -2, -2, -2, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0])
  | 73 => some (0, RefuteCert.farkas [-1, 0, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 74 => some (0, RefuteCert.farkas [-1, 0, -2, -1, 0, -1, -1, -1, -2, -1, 0, -2, 0, -1, -2, 0, -1, 0, 0, -1, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0])
  | 75 => some (1, RefuteCert.farkas [-3, 0, 0, -3, -1, -1, -1, -1, 0, -2, 0, 0, -2, 1, 0, 0, -1, 0, 0, 0, 1, -2, 0, 0, -1, -1, 0, -1, -2, 0])
  | 76 => some (0, RefuteCert.farkas [-2, 0, -2, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, -2, 0, -2, 0, 0])
  | 80 => some (0, RefuteCert.farkas [-5, -3, -2, -2, -6, -5, -1, -6, -6, -2, -6, -6, -1, -6, -6, -1, -3, -4, -4, 0, -1, -5, 0, 0, -4, 0, 0, -5, 0, 0])
  | 81 => some (0, RefuteCert.farkas [-1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 82 => some (0, RefuteCert.farkas [-4, 0, -4, -1, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, -3, 0, -3, -4, 0, -4, -3, 0, -3, -4, 0, -4])
  | 83 => some (1, RefuteCert.farkas [-3, 0, 0, -2, 0, 0, -2, 0, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0])
  | 84 => some (0, RefuteCert.farkas [-2, 0, -2, 0, 0, -1, 0, -2, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, -2, 0, 0])
  | 86 => some (1, RefuteCert.farkas [-14, 0, 1, -18, 0, 1, -8, 1, 0, -8, 1, 0, -7, 0, 0, 7, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 88 => some (0, RefuteCert.farkas [-94, -15, -94, -15, 6, -15, 6, -15, 6, -15, 6, -15, 6, -15, 6, 0, -79, 0, -79, -100, -79, -100, -79, -100, -79, -100, -79, -100, -79, -100])
  | 89 => some (0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 90 => some (0, RefuteCert.farkas [-12, -1, -1, -3, 0, -1, -2, -1, 0, -3, 0, -1, -2, -1, 0, 0, 0, 0, -9, -1, 0, -10, 0, -1, -9, -1, 0, -10, 0, -1])
  | 91 => some (1, RefuteCert.farkas [-1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 92 => some (0, RefuteCert.farkas [-12, -1, -1, -1, 0, -3, 0, -1, 0, -1, -2, -1, 0, -1, 0, 0, 0, 0, 0, -1, -9, -1, 0, -1, 0, -10, 0, -1, 0, -1])
  | 94 => some (1, RefuteCert.farkas [-104, 0, 5, -109, 5, 1, -94, -6, 1, -5, 0, -5, 0, -5, 11, 0, 5, 0, 5, 0, 0, 0, 5, 0, -89, -5, 16, -100, 0, 0])
  | 96 => some (0, RefuteCert.farkas [-9, -3, -2, -6, -8, -9, 1, -9, -2, -9, 0, -6, 0, -3, -1, 0, 0, 0, -7, 0, 0, 0, -7, 0, 0, 0, -10, 0, 0, 0])
  | 97 => some (0, RefuteCert.farkas [-9, 0, -2, 0, -8, 0, 1, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, 0, -7, 0, 0, 0, -7, 0, 0, 0, -10, 0, 0, 0])
  | 98 => some (0, RefuteCert.farkas [-2, 0, -1, -1, -1, -1, 0, -1, -2, -1, 0, -2, -1, -1, -1, -1, -2, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 99 => some (0, RefuteCert.farkas [-7, 0, -7, -1, 0, -1, 0, 0, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -7, 0, -7, -1, -10, 0])
  | 100 => some (0, RefuteCert.farkas [-2, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 101 => some (0, RefuteCert.farkas [-17, 2, -25, 1, -15, 0, -1, -1, 0, 0, 0, 10, 0, 0, 0, -1, -1, -9, -6, 0, 1, 1, 0, 0, 0, 0, 0, 0, -8, 0])
  | 104 => some (0, RefuteCert.farkas [-9, 0, 0, 1, 0, -9, 1, 0, -9, 1, 0, -1, 0, -1, -1, 0, -10, -1, 0, -10, 0, -8, -9, -9, -8, 0, 0, -8, 0, 0])
  | 105 => some (0, RefuteCert.farkas [-10, -1, -1, 0, -9, -2, 0, -1, -1, -1, 0, -1, 0, 0, -1, 0, 0, -1, -9, 0, 0, 0, -9, -2, 0, 0, -10, 0, 0, -1])
  | 106 => some (0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 107 => some (0, RefuteCert.farkas [-1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 108 => some (0, RefuteCert.farkas [-11, 0, -1, 1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, -2, 0, -10, -1, 0, 0, -1])
  | 109 => some (0, RefuteCert.farkas [-14, 1, -2, 1, -1, -2, 3, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, -4, 0, 0, 0])
  | 112 => some (0, RefuteCert.farkas [-11, -3, -2, -3, -1, 0, 1, -1, -8, -10, 0, -1, 0, -1, 0, 3, -9, -9, 0, -1, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0])
  | 113 => some (0, RefuteCert.farkas [-15, -27, -1, -20, -15, 0, 0, -1, -1, -10, 0, 0, 0, -1, -1, 0, 0, -25, 0, -1, -12, 0, 0, -5, 0, 0, 0, 0, 0, 0])
  | 114 => some (0, RefuteCert.farkas [-9, 1, -1, -1, -7, -1, -1, -6, -1, -1, 0, 0, 0, -1, -1, 0, 0, 0, -5, -1, 0, -10, 0, -2, 0, 0, 0, -3, 0, 0])
  | 115 => some (0, RefuteCert.farkas [-27, -2, -4, -5, -6, 2, 0, 0, -2, -2, 0, 0, 0, -5, -2, 0, 0, 0, 0, -2, 8, -10, 0, 0, 0, 5, 0, -8, 0, 0])
  | 116 => some (0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 117 => some (0, RefuteCert.farkas [-1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 118 => some (1, RefuteCert.farkas [-1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 120 => some (0, RefuteCert.farkas [-129, -2, 5, -1, -76, 2, -2, -89, 21, -4, 39, -4, 0, -4, 0, 0, -4, 0, 0, -4, 4, -4, 0, -100, 0, 0, -68, 0, 0, 0])
  | 121 => some (0, RefuteCert.farkas [-11, -3, -3, -2, -3, -1, 0, -1, 0, 0, 0, -8, -7, -10, -8, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0])
  | 122 => some (0, RefuteCert.farkas [-6, -3, -6, -3, -1, 0, -1, 0, -1, -5, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0])
  | 123 => some (0, RefuteCert.farkas [-1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 124 => some (0, RefuteCert.farkas [-5, -2, -10, -5, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0])
  | 125 => some (0, RefuteCert.farkas [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 126 => some (1, RefuteCert.farkas [-1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | _ => none

private def row100CertFor (mask : Nat) : Option (Nat × Nat × RefuteCert) :=
  match mask with
  | 4 => some (0, 0, RefuteCert.farkas [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0])
  | 5 => some (0, 1, RefuteCert.farkas [-100, -9, 0, -9, 0, 0, -75, -100, -75, -100, 0, -8, 0, -8, 0, 0, 0, 0, 0, 0, 0, -8, 0, -8, 0, 0, 0, 0, 0, 0])
  | 6 => some (0, 1, RefuteCert.farkas [-85, -6, -70, 16, -6, 1, 0, -7, 0, -71, 0, -71, 0, -100, 0, 0, -7, 0, 0, -7, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0])
  | 7 => some (0, 1, RefuteCert.farkas [-129, -2, 5, -1, -76, 2, -2, -89, 21, -4, 39, -4, 0, -4, 0, 0, -4, 0, 0, -4, 4, -4, 0, -100, 0, 0, -68, 0, 0, 0])
  | 12 => some (0, 0, RefuteCert.farkas [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0])
  | 13 => some (0, 1, RefuteCert.farkas [-10, -1, -6, -2, -9, -2, -1, -6, -1, -1, 0, 0, 0, -1, -1, 0, 0, 0, -2, -1, 0, -10, 0, -6, 0, 0, 0, 0, 0, 0])
  | 14 => some (0, 1, RefuteCert.farkas [-15, -27, -1, -20, -15, 0, 0, -1, -1, -10, 0, 0, 0, -1, -1, 0, 0, -25, 0, -1, -12, 0, 0, -5, 0, 0, 0, 0, 0, 0])
  | 15 => some (0, 1, RefuteCert.farkas [-5, -1, -5, -5, -5, 0, 0, -1, 0, 0, 0, -5, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0])
  | 21 => some (2, 0, RefuteCert.farkas [-1, -1, -1, -1, -1, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 22 => some (0, 1, RefuteCert.farkas [-10, -1, -1, 0, -9, -2, 0, -1, -1, -1, 0, -1, 0, 0, -1, 0, 0, -1, -9, 0, 0, 0, -9, -2, 0, 0, -10, 0, 0, -1])
  | 23 => some (0, 1, RefuteCert.farkas [-9, 0, -9, 1, 0, -9, 1, 0, -9, 1, 0, -1, 0, -10, -1, 0, -10, -1, 0, -10, 0, -8, 0, 0, -8, 0, 0, -8, 0, 0])
  | 29 => some (2, 0, RefuteCert.farkas [-2, 0, -1, -1, -1, -1, 0, -1, -2, -1, 0, -2, -1, -1, -1, -1, -2, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 31 => some (0, 1, RefuteCert.farkas [-9, -3, -2, -6, -8, -9, 1, -9, -2, -9, 0, -6, 0, -3, -1, 0, 0, 0, -7, 0, 0, 0, -7, 0, 0, 0, -10, 0, 0, 0])
  | 37 => some (0, 1, RefuteCert.farkas [-14, -1, 0, -5, 0, -1, -4, -1, 0, -5, 0, -1, -4, -1, 0, 0, 0, -1, -9, -1, 0, -10, 0, -1, -9, -1, 0, -10, 0, -1])
  | 38 => some (1, 0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 39 => some (0, 1, RefuteCert.farkas [-14, -5, -4, -5, -4, -5, -4, -5, -4, -5, -4, -5, -4, -5, -4, 0, -9, -10, -9, -10, -9, -10, -9, -10, -9, -10, -9, -10, -9, -10])
  | 46 => some (1, 0, RefuteCert.farkas [-1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 47 => some (0, 1, RefuteCert.farkas [-9, -5, -5, -2, -10, -10, 0, -10, -10, -2, -10, -10, 0, -10, -10, -1, -5, -5, -8, 0, 0, -10, 0, 0, -8, 0, 0, -10, 0, 0])
  | 53 => some (2, 0, RefuteCert.farkas [-9, 0, 0, -6, -4, -3, -3, -4, -3, -10, -1, 0, -10, -4, -3, -4, -4, -3, -7, 0, 0, -10, 0, 0, -3, -3, -3, -3, 0, 0])
  | 54 => some (1, 0, RefuteCert.farkas [-2, 0, -2, 0, -2, -1, -1, -1, -2, -1, -2, 0, -2, -1, -2, 0, -2, 0, -2, 0, -1, -1, -1, 0, -1, 0, -2, 0, -1, 0])
  | 55 => some (0, 1, RefuteCert.farkas [-2, -1, -1, -1, -1, -1, -2, -2, -2, -2, 0, -2, -2, -2, -2, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0])
  | 63 => some (0, 1, RefuteCert.farkas [-2, 0, 0, -1, -1, -1, -1, 0, -2, -2, 0, -2, -1, -2, -2, 0, -2, -2, -1, -1, -1, -1, -2, 0, 0, -2, 0, -1, 0, 0])
  | 69 => some (0, 1, RefuteCert.farkas [-27, -14, -7, -2, 0, 4, -4, 0, 0, -2, -4, -14, -18, -10, 0, -5, 0, -7, -10, -10, 0, 0, 0, -10, -10, 0, 0, 0, 0, -10])
  | 70 => some (0, 1, RefuteCert.farkas [-19, -9, -2, -1, 0, 2, -4, -8, 0, -1, -2, -9, -4, -10, 0, -5, -1, -10, -3, -10, 0, 0, 0, -10, -3, 0, -1, 0, 0, -10])
  | 71 => some (0, 1, RefuteCert.farkas [-100, -10, -49, -7, -62, -14, -68, -58, -52, -12, 22, -2, 25, -21, 2, -100, -56, -99, -47, -96, 0, 0, 0, -26, 0, 0, -56, -11, -39, -24])
  | 77 => some (0, 1, RefuteCert.split 10 (0) (RefuteCert.split 5 (0) (RefuteCert.farkas [-12, -2, -2, -2, -6, 2, -3, -3, -3, 0, 3, -2, -2, -2, 0, -10, 0, 0, 0, -6, 0, -5, -5, -5, 0, 5, 0, 0, 0, 0]) (RefuteCert.farkas [-74, -30, -88, -30, -88, -26, -25, 2, -18, 2, 26, -30, -2, -30, -2, -100, -34, -86, -48, -86, 0, -21, 0, 0, 0, 0, -34, 0, -48, 0])) (RefuteCert.farkas [-68, -12, 1, -12, 1, 68, -15, -24, -15, -24, -68, -12, 1, -12, 1, 0, -2, -23, -2, -23, 0, -25, 0, -25, 0, 0, -2, -23, -2, -23]))
  | 78 => some (0, 1, RefuteCert.farkas [-14, -3, -9, -5, -3, -2, -4, -5, 0, -4, 2, -6, -2, -10, -6, -16, -7, -7, -5, -7, 0, 0, -7, 0, 0, 0, -10, 0, -10, -10])
  | 79 => some (0, 1, RefuteCert.farkas [-112, -21, -45, -16, -67, 8, -40, -60, -84, -49, -8, -27, 5, -16, 16, -104, -61, -61, 0, -83, 0, 0, -44, -100, -33, 0, -67, -11, 0, 0])
  | 85 => some (2, 0, RefuteCert.farkas [-2, -1, -1, -1, 0, -1, -1, 0, 0, 0, 0, -1, -1, 0, -1, -1, -1, -2, -2, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, -2])
  | 87 => some (0, 1, RefuteCert.farkas [-111, -5, 7, -41, -3, 6, -6, -102, 4, -4, 2, -94, -6, -58, -86, -105, -3, 3, -47, -5, 10, 0, -100, 0, -10, 0, -90, 0, -56, -90])
  | 93 => some (0, 0, RefuteCert.farkas [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 95 => some (0, 1, RefuteCert.farkas [-81, -13, -79, 4, -13, 2, 0, -17, 0, -83, -17, -83, 0, -100, 0, -81, -13, -79, 4, -13, 2, 0, -17, 0, -83, -17, -83, 0, -100, 0])
  | 102 => some (1, 0, RefuteCert.farkas [-10, -6, -10, -7, -7, 0, -7, -3, -3, 0, -7, -3, -10, -10, -10, 0, -4, 0, -3, -3, -10, -3, -7, -7, -10, -3, -7, 0, 0, 0])
  | 103 => some (0, 1, RefuteCert.farkas [-100, -21, 0, -22, 0, -21, -100, -100, -57, -79, -79, -21, -21, -43, 0, 0, -79, -100, -78, -100, -79, 0, 0, -43, -21, -21, -79, -79, -57, -100])
  | 110 => some (0, 0, RefuteCert.farkas [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 111 => some (0, 1, RefuteCert.farkas [-12, -5, -2, -5, -2, 0, -7, -10, -7, -10, -12, -5, -2, -5, -2, 0, -7, -10, -7, -10, -12, -5, -2, -5, -2, 0, -7, -10, -7, -10])
  | 119 => some (0, 1, RefuteCert.farkas [-2, -1, 0, 0, -1, -2, -2, -1, 0, 0, -1, -2, -2, -1, 0, 0, -1, -2, -2, -1, 0, 0, -1, -2, -2, -1, 0, 0, -1, -2])
  | 127 => some (1, 0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1])
  | _ => none

private def row011CertFor (mask : Nat) : Option (Nat × Nat × RefuteCert) :=
  match mask with
  | 4 => some (1, 0, RefuteCert.farkas [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0])
  | 5 => some (0, 0, RefuteCert.farkas [-9, 0, 0, 0, 0, -1, -8, -10, -8, -10, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0])
  | 6 => some (0, 0, RefuteCert.farkas [-2, -3, -10, -2, -3, -10, -8, -1, 0, -8, 0, 0, 0, -10, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0])
  | 7 => some (0, 0, RefuteCert.farkas [-3, -6, -8, -9, -11, -15, -3, -10, 0, -1, 0, -1, 0, -1, 0, 0, -1, 0, -8, -1, 0, -1, 0, 0, -5, 0, -6, 0, 0, 0])
  | 12 => some (1, 0, RefuteCert.farkas [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0])
  | 13 => some (0, 0, RefuteCert.farkas [0, -5, -10, 0, -9, -12, 1, -2, -1, -1, 0, 0, 0, -1, -1, 0, 0, 0, -10, -1, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0])
  | 14 => some (0, 0, RefuteCert.farkas [0, -12, -1, -10, -5, -10, 0, -1, -1, -5, 0, 0, -5, -1, -1, 0, 0, -5, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 15 => some (0, 0, RefuteCert.farkas [-4, -5, -19, -18, -17, -20, -16, -5, -1, -2, 0, 0, 0, -5, 0, 0, -3, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 21 => some (0, 0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 22 => some (0, 0, RefuteCert.farkas [-10, -1, -1, 0, -9, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1, -1, 0, -1, -9, 0, 0, 0, -9, -2, 0, 0, -10, 0, 0, -2])
  | 23 => some (0, 0, RefuteCert.farkas [-99, -10, -99, 1, -10, -10, 1, -10, -99, 1, 0, -11, 0, -11, -11, 0, -100, -11, 0, -100, 0, -78, 0, -89, -78, -89, 0, -78, 0, 0])
  | 29 => some (0, 0, RefuteCert.farkas [-2, 0, -1, -1, -1, -1, 0, -1, -2, -1, 0, -2, -1, -1, -1, -1, -2, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 31 => some (0, 0, RefuteCert.farkas [-8, -1, -2, -2, -10, -4, -2, -7, -4, -10, -2, -11, -2, -10, -2, -8, 0, -5, -8, -2, -2, 0, -8, 0, 0, 0, -10, 0, 0, 0])
  | 37 => some (0, 0, RefuteCert.farkas [-14, -1, 0, -5, 0, -1, -4, -1, 0, -5, 0, -1, -4, -1, 0, 0, 0, -1, -9, -1, 0, -10, 0, -1, -9, -1, 0, -10, 0, -1])
  | 38 => some (0, 0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 39 => some (0, 0, RefuteCert.farkas [-14, -5, -4, -5, -4, -5, -4, -5, -4, -5, -4, -5, -4, -5, -4, 0, -9, -10, -9, -10, -9, -10, -9, -10, -9, -10, -9, -10, -9, -10])
  | 46 => some (0, 0, RefuteCert.farkas [-1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 47 => some (0, 0, RefuteCert.farkas [-4, -2, 0, -1, -4, -1, 0, -4, -3, -1, -4, -4, 0, -4, -4, 0, -2, -4, -3, 0, -3, -4, 0, -1, -3, 0, 0, -4, 0, 0])
  | 53 => some (0, 0, RefuteCert.farkas [-2, 0, 0, -1, -1, -1, -1, -1, -1, -2, 0, -1, -2, -1, -1, 0, -1, -1, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0])
  | 54 => some (0, 0, RefuteCert.farkas [-1, 0, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 55 => some (0, 0, RefuteCert.farkas [-2, -1, -1, -1, -1, -1, -2, -2, -2, -2, 0, -2, -2, -2, -2, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0])
  | 63 => some (0, 0, RefuteCert.farkas [-2, 0, 0, -1, -1, -1, -1, 0, -2, -2, 0, -2, -1, -2, -2, 0, -2, -2, -1, -1, -1, -1, -2, 0, 0, -2, 0, -1, 0, 0])
  | 69 => some (0, 0, RefuteCert.farkas [-4, -2, -1, -2, -3, -2, -2, -2, 0, 0, 0, -2, 0, 0, 0, -2, -2, -5, -4, -1, 0, 0, 0, -2, -4, 0, 0, 0, 0, 0])
  | 70 => some (0, 0, RefuteCert.farkas [-21, -36, -12, -48, -28, -92, -12, 14, 5, -31, -10, -38, -75, -3, -23, -63, -100, 0, -40, 0, 0, 0, -100, -53, -7, 0, 0, -13, -47, -97])
  | 71 => some (0, 0, RefuteCert.farkas [-3, -20, -23, -15, -44, -81, -8, 2, -20, -62, -6, -19, 1, 3, 3, -69, -100, -79, -41, 0, -9, 0, -20, 0, -34, 0, -21, -49, -95, -31])
  | 77 => some (0, 0, RefuteCert.split 10 (0) (RefuteCert.farkas [-74, -30, -88, -30, -88, -26, -25, 2, -18, 2, 26, -30, -2, -30, -2, -100, -34, -86, -48, -86, 0, -21, 0, 0, 0, 0, -34, 0, -48, 0]) (RefuteCert.farkas [-92, -38, 1, -38, -18, -1, -42, -94, -42, -82, -92, -38, 1, -38, 2, 0, -80, -93, -80, -100, -93, 0, 0, 0, 0, 0, -80, -93, -80, -80]))
  | 78 => some (0, 0, RefuteCert.farkas [-14, -3, -9, -5, -3, -2, -4, -5, 0, -4, 2, -6, -2, -10, -6, -16, -7, -7, -5, -7, 0, 0, -7, 0, 0, 0, -10, 0, -10, -10])
  | 79 => some (0, 0, RefuteCert.farkas [-115, -29, -28, -28, -34, 2, -36, -61, -72, -38, -2, -31, -39, -28, -23, -113, -65, 0, 0, -72, 0, 0, -89, -100, 0, 0, -67, -11, 0, -61])
  | 85 => some (0, 0, RefuteCert.farkas [-2, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, -2, -2, -1, 0, 0, 0, -1, -1, 0, 0, 0, 0, -1])
  | 87 => some (0, 0, RefuteCert.farkas [-995, -73, 13, -491, -81, -4, -89, -1002, 4, -77, 2, -837, -6, -502, -829, -989, -71, 9, -497, -83, 0, -83, -1000, 0, -83, 0, -833, 0, -500, -833])
  | 93 => some (1, 0, RefuteCert.farkas [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 95 => some (0, 0, RefuteCert.farkas [-1, -2, -5, -1, -2, -5, -4, -1, 0, -4, 0, 0, 0, -5, 0, -1, -2, -5, -1, -2, -5, -4, -1, 0, -4, 0, 0, 0, -5, 0])
  | 102 => some (0, 0, RefuteCert.farkas [-1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1])
  | 103 => some (0, 0, RefuteCert.farkas [-100, -21, 0, -22, 0, -21, -100, -100, -57, -79, -79, -21, -21, -43, 0, 0, -79, -100, -78, -100, -79, 0, 0, -43, -21, -21, -79, -79, -57, -100])
  | 110 => some (2, 0, RefuteCert.farkas [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 111 => some (0, 0, RefuteCert.farkas [-5, -2, -1, -2, -1, -1, -4, -5, -4, -5, -5, -2, -1, -2, -1, -1, -4, -5, -4, -5, -5, -2, -1, -2, -1, -1, -4, -5, -4, -5])
  | 119 => some (0, 0, RefuteCert.farkas [-14, -11, -4, 0, -3, -10, -14, -11, -4, 0, -3, -10, -14, -11, -4, 0, -3, -10, -14, -11, -4, 0, -3, -10, -14, -11, -4, 0, -3, -10])
  | 127 => some (0, 0, RefuteCert.farkas [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1])
  | _ => none


private def checkSlotSub (pCoeffs qCoeffs : List ℤ) (orient : Bool) (d sub : Nat) (cert : RefuteCert) : Bool :=
  let pairCoeffs := if orient then pCoeffs else qCoeffs
  let otherCoeffs := if orient then qCoeffs else pCoeffs
  if sub == 0 then
    checkRefuteCert pairCoeffs (loOfReqList [0, d]) (List.replicate 30 2) cert
  else if sub == 1 then
    checkRefuteCert otherCoeffs (loOfReqList [0]) (List.replicate 30 1) cert
  else if sub == 2 then
    checkRefuteCert otherCoeffs (loOfReqList [d]) (List.replicate 30 1) cert
  else false

private def checkGuardMask (m : Nat) (pCoeffs : List ℤ) : Bool :=
  if m ∈ guardSurvivors then true
  else
    match guardCertFor m with
    | some (kind, cert) =>
      (kind == 0 || kind == 1) &&
      checkRefuteCert pCoeffs (loOfReqList (guardReq kind)) (List.replicate 30 1) cert
    | none => false

private def checkRowMask (row100 : Bool) (m : Nat) (pCoeffs qCoeffs : List ℤ) : Bool :=
  if !(m ∈ guardSurvivors) then true
  else
    let res := if row100 then row100CertFor m else row011CertFor m
    match res with
    | some (sidx, sub, cert) =>
      (sidx < 3) &&
      checkSlotSub pCoeffs qCoeffs (if row100 then sidx == 0 else sidx != 0) (slotShift sidx) sub cert
    | none => false

private theorem checkAllMaster_ok :
    (splitAllFrom (div30Indexed.map Prod.snd) 0 [1] [1]).all (fun t =>
      (mulList t.2.1 t.2.2 == List.replicate 30 1) &&
      wfCoeffList t.2.1 &&
      wfCoeffList t.2.2 &&
      checkGuardMask t.1 t.2.1 &&
      checkRowMask true t.1 t.2.1 t.2.2 &&
      checkRowMask false t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private theorem checkMaster_all (mask : Fin 128) :
    ((mulList (splitPList mask) (splitQList mask) == List.replicate 30 1) &&
      wfCoeffList (splitPList mask) && wfCoeffList (splitQList mask)) = true ∧
    checkGuardMask mask.val (splitPList mask) = true ∧
    checkRowMask true mask.val (splitPList mask) (splitQList mask) = true ∧
    checkRowMask false mask.val (splitPList mask) (splitQList mask) = true := by
  have h := splitAllFrom_spec div30Indexed
    (fun m p q =>
      (mulList p q == List.replicate 30 1) && wfCoeffList p && wfCoeffList q &&
      checkGuardMask m p && checkRowMask true m p q && checkRowMask false m p q)
    0 [1] [1] (fun i => mask.val.testBit i) checkAllMaster_ok
  rw [div30Indexed_foldl_bits mask] at h
  change ((mulList (splitPList mask) (splitQList mask) == List.replicate 30 1) &&
      wfCoeffList (splitPList mask) && wfCoeffList (splitQList mask) &&
      checkGuardMask mask.val (splitPList mask) &&
      checkRowMask true mask.val (splitPList mask) (splitQList mask) &&
      checkRowMask false mask.val (splitPList mask) (splitQList mask)) = true at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, h.1.1.2, h.1.2, h.2⟩
  simp only [Bool.and_eq_true]
  exact h.1.1.1

private theorem splitTree_geom_wf (mask : Fin 128) :
    ((mulList (splitPList mask) (splitQList mask) == List.replicate 30 1) &&
      wfCoeffList (splitPList mask) && wfCoeffList (splitQList mask)) = true :=
  (checkMaster_all mask).1

theorem splitP_mul_splitQ (mask : Fin 128) :
    splitP mask * splitQ mask = geomPoly 30 := by
  have h := splitTree_geom_wf mask
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  dsimp [splitP, splitQ]
  rw [← polyOfList_mul, h.1.1, polyOfList_replicate_one]

private theorem splitPList_wf (m : Fin 128) :
    splitPList m ≠ [] ∧ (splitPList m).length ≤ 30 ∧
      listCoeff (splitPList m) ((splitPList m).length - 1) ≠ 0 ∧ (splitPList m).sum ≠ 0 := by
  have h := splitTree_geom_wf m
  simp only [wfCoeffList, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨_, ⟨⟨⟨hne, hlen⟩, hlast⟩, hsum⟩⟩, _⟩
  exact ⟨ne_nil_of_isEmpty_eq_false hne, hlen, hlast, hsum⟩

private theorem splitQList_wf (m : Fin 128) :
    splitQList m ≠ [] ∧ (splitQList m).length ≤ 30 ∧
      listCoeff (splitQList m) ((splitQList m).length - 1) ≠ 0 ∧ (splitQList m).sum ≠ 0 := by
  have h := splitTree_geom_wf m
  simp only [wfCoeffList, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨_, ⟨⟨⟨hne, hlen⟩, hlast⟩, hsum⟩⟩
  exact ⟨ne_nil_of_isEmpty_eq_false hne, hlen, hlast, hsum⟩

private theorem checkMaster_mask (mask : Fin 128) :
    checkGuardMask mask.val (splitPList mask) = true ∧
    checkRowMask true mask.val (splitPList mask) (splitQList mask) = true ∧
    checkRowMask false mask.val (splitPList mask) (splitQList mask) = true :=
  (checkMaster_all mask).2

/-- Guard-survivor elimination for all `128` splits: surviving `{0, 2}` and `{0, 3, 6}`
forces `mask.val ∈ guardSurvivors`. -/
theorem guard_survivors_mem (mask : Fin 128)
    (hg1 : HasBoundedMultiple (splitP mask) {0, 2} 1)
    (hg2 : HasBoundedMultiple (splitP mask) {0, 3, 6} 1) :
    mask.val ∈ guardSurvivors := by
  by_contra hmem
  have hck := (checkMaster_mask mask).1
  dsimp [checkGuardMask] at hck
  rw [if_neg hmem] at hck
  cases hres : guardCertFor mask.val with
  | none => rw [hres] at hck; contradiction
  | some p =>
    rw [hres] at hck
    rcases p with ⟨kind, cert⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hck
    rcases hck with ⟨hk, hcert⟩
    have wf := splitPList_wf mask
    rcases hk with rfl | rfl
    · have hE : ∀ i : Fin 30, i ∈ ({0, 2} : Finset (Fin 30)) ↔ i.val ∈ guardReq 0 := by
        intro i; fin_cases i <;> decide
      exact not_hasBoundedMultiple_of_cert wf.1 wf.2.1 wf.2.2.1 wf.2.2.2 hE hcert hg1
    · have hE : ∀ i : Fin 30, i ∈ ({0, 3, 6} : Finset (Fin 30)) ↔ i.val ∈ guardReq 1 := by
        intro i; fin_cases i <;> decide
      exact not_hasBoundedMultiple_of_cert wf.1 wf.2.1 wf.2.2.1 wf.2.2.2 hE hcert hg2

/-- Slot conditions induced by a single slot with orientation `b : Bool` and shift `d : Fin 30`. -/
def slotCondition (P Q : Polynomial ℤ) (b : Bool) (d : Fin 30) : Prop :=
  if b then
    HasBoundedMultiple P {0, d} 2 ∧ HasBoundedMultiple Q {0} 1 ∧ HasBoundedMultiple Q {d} 1
  else
    HasBoundedMultiple Q {0, d} 2 ∧ HasBoundedMultiple P {0} 1 ∧ HasBoundedMultiple P {d} 1

private theorem not_slotCondition_of_check
    (mask : Fin 128) (orient : Bool) (d : Fin 30) (sub : Nat) (cert : RefuteCert)
    (hck : checkSlotSub (splitPList mask) (splitQList mask) orient d.val sub cert = true) :
    ¬ slotCondition (splitP mask) (splitQ mask) orient d := by
  intro hs
  have wfP := splitPList_wf mask
  have wfQ := splitQList_wf mask
  have hE2 : ∀ i : Fin 30, i ∈ ({0, d} : Finset (Fin 30)) ↔ i.val ∈ [0, d.val] := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.mem_nil_iff,
      or_false, Fin.ext_iff, Fin.val_zero]
  have hE0 : ∀ i : Fin 30, i ∈ ({0} : Finset (Fin 30)) ↔ i.val ∈ [0] := by
    intro i
    simp only [Finset.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false, Fin.ext_iff,
      Fin.val_zero]
  have hEd : ∀ i : Fin 30, i ∈ ({d} : Finset (Fin 30)) ↔ i.val ∈ [d.val] := by
    intro i
    simp only [Finset.mem_singleton, List.mem_cons, List.mem_nil_iff, or_false, Fin.ext_iff]
  dsimp [checkSlotSub] at hck
  cases orient with
  | true =>
    rcases hs with ⟨hpair, h0, hd⟩
    dsimp at hck
    split_ifs at hck with hsub0 hsub1 hsub2
    · exact not_hasBoundedMultiple_of_cert wfP.1 wfP.2.1 wfP.2.2.1 wfP.2.2.2 hE2 hck hpair
    · exact not_hasBoundedMultiple_of_cert wfQ.1 wfQ.2.1 wfQ.2.2.1 wfQ.2.2.2 hE0 hck h0
    · exact not_hasBoundedMultiple_of_cert wfQ.1 wfQ.2.1 wfQ.2.2.1 wfQ.2.2.2 hEd hck hd
  | false =>
    rcases hs with ⟨hpair, h0, hd⟩
    dsimp at hck
    split_ifs at hck with hsub0 hsub1 hsub2
    · exact not_hasBoundedMultiple_of_cert wfQ.1 wfQ.2.1 wfQ.2.2.1 wfQ.2.2.2 hE2 hck hpair
    · exact not_hasBoundedMultiple_of_cert wfP.1 wfP.2.1 wfP.2.2.1 wfP.2.2.2 hE0 hck h0
    · exact not_hasBoundedMultiple_of_cert wfP.1 wfP.2.1 wfP.2.2.1 wfP.2.2.2 hEd hck hd

private theorem not_row_of_check {row100 : Bool} (mask : Fin 128)
    (hsurv : mask.val ∈ guardSurvivors)
    (hck : checkRowMask row100 mask.val (splitPList mask) (splitQList mask) = true)
    (hs1 : slotCondition (splitP mask) (splitQ mask) row100 5)
    (hs2 : slotCondition (splitP mask) (splitQ mask) (!row100) 10)
    (hs3 : slotCondition (splitP mask) (splitQ mask) (!row100) 15) : False := by
  simp only [checkRowMask, hsurv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
  cases hres : (if row100 = true then row100CertFor mask.val else row011CertFor mask.val) with
  | none => rw [hres] at hck; contradiction
  | some t =>
    rw [hres] at hck
    rcases t with ⟨sidx, sub, cert⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with ⟨hsidx, hsub⟩
    have hcases : sidx = 0 ∨ sidx = 1 ∨ sidx = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hck1 : checkSlotSub (splitPList mask) (splitQList mask) row100 (5 : Fin 30).val sub cert = true := by
        cases row100 <;> simpa [slotShift] using hsub
      exact not_slotCondition_of_check mask row100 5 sub cert hck1 hs1
    · have hck2 : checkSlotSub (splitPList mask) (splitQList mask) (!row100) (10 : Fin 30).val sub cert = true := by
        cases row100 <;> simpa [slotShift] using hsub
      exact not_slotCondition_of_check mask (!row100) 10 sub cert hck2 hs2
    · have hck3 : checkSlotSub (splitPList mask) (splitQList mask) (!row100) (15 : Fin 30).val sub cert = true := by
        cases row100 <;> simpa [slotShift] using hsub
      exact not_slotCondition_of_check mask (!row100) 15 sub cert hck3 hs3

/-- Refutation of row `(1, 0, 0)` across all `128` splits. -/
theorem order30_not_row100 (mask : Fin 128)
    (hg1 : HasBoundedMultiple (splitP mask) {0, 2} 1)
    (hg2 : HasBoundedMultiple (splitP mask) {0, 3, 6} 1)
    (hs1 : slotCondition (splitP mask) (splitQ mask) true 5)
    (hs2 : slotCondition (splitP mask) (splitQ mask) false 10)
    (hs3 : slotCondition (splitP mask) (splitQ mask) false 15) : False :=
  not_row_of_check (row100 := true) mask (guard_survivors_mem mask hg1 hg2)
    (checkMaster_mask mask).2.1 hs1 hs2 hs3

/-- Refutation of row `(0, 1, 1)` across all `128` splits. -/
theorem order30_not_row011 (mask : Fin 128)
    (hg1 : HasBoundedMultiple (splitP mask) {0, 2} 1)
    (hg2 : HasBoundedMultiple (splitP mask) {0, 3, 6} 1)
    (hs1 : slotCondition (splitP mask) (splitQ mask) false 5)
    (hs2 : slotCondition (splitP mask) (splitQ mask) true 10)
    (hs3 : slotCondition (splitP mask) (splitQ mask) true 15) : False :=
  not_row_of_check (row100 := false) mask (guard_survivors_mem mask hg1 hg2)
    (checkMaster_mask mask).2.2 hs1 hs2 hs3

end RefuteBoundedMultiple

section Order30Clause

/-- The 18-word order-30 clause gadget `\eqref{eq:clause}`:
`c^30`, `s`, `c^2 s`, `t`, `c^3 t`, `c^6 t`, and for `d ∈ {5, 10, 15}`:
`l_i`, `x_i l_i c^d`, `r_i`, `c^d r_i x_i`. -/
def clauseWords {A : Type*} [DecidableEq A]
    (x₁ x₂ x₃ c s t l₁ l₂ l₃ r₁ r₂ r₃ : A) : Finset (List A) :=
  { List.replicate 30 c,
    [s], [c, c, s],
    [t], [c, c, c, t], [c, c, c, c, c, c, t],
    [l₁], [x₁, l₁] ++ List.replicate 5 c, [r₁], List.replicate 5 c ++ [r₁, x₁],
    [l₂], [x₂, l₂] ++ List.replicate 10 c, [r₂], List.replicate 10 c ++ [r₂, x₂],
    [l₃], [x₃, l₃] ++ List.replicate 15 c, [r₃], List.replicate 15 c ++ [r₃, x₃] }

/-- Boolean orientation of a square letter `x` (`true` for `P_x = 1 + X, Q_x = 1`;
`false` for `P_x = 1, Q_x = 1 + X`). -/
def slotOrientation {A : Type*} (P Q : WordSeries A ℤ)
    (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (x : A) (b : Bool) : Prop :=
  if b then wsEvalUnivariate x hPfin = 1 + Polynomial.X ∧ wsEvalUnivariate x hQfin = 1
  else wsEvalUnivariate x hPfin = 1 ∧ wsEvalUnivariate x hQfin = 1 + Polynomial.X

private theorem pure_power_two_of_PQ
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {x : A}
    (hprod : wsEvalUnivariate x hPfin * wsEvalUnivariate x hQfin = 1 + Polynomial.X) :
    List.replicate 2 x ∈ C := by
  obtain ⟨n, ⟨hn1, hnC⟩, _⟩ := exists_unique_pure_power hC hCfin x
  have hgeom := reutenauer_univariate_eq_geomPoly hC hCfin hPfin hQfin heq hn1 hnC
  rw [hprod] at hgeom
  have hev := congrArg (Polynomial.eval (1 : ℤ)) hgeom
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, geomPoly_eval_one] at hev
  have hn2 : n = 2 := by omega
  subst hn2
  exact hnC

private theorem guard_of_marker
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {c q m : A} (hmc : m ≠ c) (hmq : m ≠ q)
    (hc30 : List.replicate 30 c ∈ C) (hq2 : List.replicate 2 q ∈ C)
    (hqP : wsEvalUnivariate q hPfin = 1)
    (Pc Qc : Polynomial ℤ) (_hPc : Pc = wsEvalUnivariate c hPfin)
    (hQc : Qc = wsEvalUnivariate c hQfin) (hPQc : Pc * Qc = geomPoly 30)
    (E : Finset (Fin 30))
    (hE : ∀ i ∈ E, List.replicate i.val c ++ [m] ∈ C) :
    HasBoundedMultiple Pc E 1 := by
  have hconv := lemma_1_fiber_marker_conv hC hCfin hPfin hQfin hP0 hQ0 heq hmc hmq
    (by omega : 1 ≤ 30) (by omega : 1 ≤ 2) hc30 hq2
  rw [← hQc, hqP] at hconv
  obtain ⟨hdeg, hcoeff, hdvd, hev⟩ :=
    row_slice_of_P_eq_one (by omega : 1 ≤ 30) hPQc hconv (0 : Fin 2)
  refine ⟨_, hdeg, hdvd, hev, fun i => ?_⟩
  rw [hcoeff i]
  by_cases hmem : (i, (0 : Fin 2)) ∈ markerFiberSet C hCfin c q m 30 2 (by omega) (by omega)
  · by_cases hiE : i ∈ E <;> simp [hmem, hiE]
  · by_cases hiE : i ∈ E
    · exfalso
      apply hmem
      rw [mem_markerFiberSet]
      refine ⟨i.val, 0, ?_, Nat.mod_eq_of_lt i.isLt, rfl⟩
      simpa using hE i hiE
    · simp [hmem, hiE]

private theorem slot_of_markers
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {c x l r : A} (hlx : l ≠ x) (hlc : l ≠ c) (hrc : r ≠ c) (hrx : r ≠ x)
    (hc30 : List.replicate 30 c ∈ C)
    {b : Bool} (hslot : slotOrientation P Q hPfin hQfin x b)
    (Pc Qc : Polynomial ℤ) (hPc : Pc = wsEvalUnivariate c hPfin)
    (hQc : Qc = wsEvalUnivariate c hQfin) (hPQc : Pc * Qc = geomPoly 30)
    (d : Fin 30)
    (hl0 : [l] ∈ C) (hld : [x, l] ++ List.replicate d.val c ∈ C)
    (hr0 : [r] ∈ C) (hrd : List.replicate d.val c ++ [r, x] ∈ C) :
    slotCondition Pc Qc b d := by
  have hx2 : List.replicate 2 x ∈ C := by
    apply pure_power_two_of_PQ hC hCfin hPfin hQfin heq
    cases b
    · obtain ⟨hP_x, hQ_x⟩ := hslot
      rw [hP_x, hQ_x, one_mul]
    · obtain ⟨hP_x, hQ_x⟩ := hslot
      rw [hP_x, hQ_x, mul_one]
  have hQPc : Qc * Pc = geomPoly 30 := by rw [mul_comm]; exact hPQc
  have hconv_l := lemma_1_fiber_marker_conv hC hCfin hPfin hQfin hP0 hQ0 heq hlx hlc
    (by omega : 1 ≤ 2) (by omega : 1 ≤ 30) hx2 hc30
  have hconv_r := lemma_1_fiber_marker_conv hC hCfin hPfin hQfin hP0 hQ0 heq hrc hrx
    (by omega : 1 ≤ 30) (by omega : 1 ≤ 2) hc30 hx2
  rw [← hPc] at hconv_l
  rw [← hQc] at hconv_r
  have hl_mem0 : ((0 : Fin 2), (0 : Fin 30)) ∈ markerFiberSet C hCfin x c l 2 30 (by omega) (by omega) := by
    rw [mem_markerFiberSet]
    exact ⟨0, 0, by simpa using hl0, rfl, rfl⟩
  have hl_memd : ((1 : Fin 2), d) ∈ markerFiberSet C hCfin x c l 2 30 (by omega) (by omega) := by
    rw [mem_markerFiberSet]
    exact ⟨1, d.val, by simpa using hld, rfl, Nat.mod_eq_of_lt d.isLt⟩
  have hr_mem0 : ((0 : Fin 30), (0 : Fin 2)) ∈ markerFiberSet C hCfin c x r 30 2 (by omega) (by omega) := by
    rw [mem_markerFiberSet]
    exact ⟨0, 0, by simpa using hr0, rfl, rfl⟩
  have hr_mem1 : (d, (1 : Fin 2)) ∈ markerFiberSet C hCfin c x r 30 2 (by omega) (by omega) := by
    rw [mem_markerFiberSet]
    exact ⟨d.val, 1, by simpa [List.append_assoc] using hrd, Nat.mod_eq_of_lt d.isLt, rfl⟩
  cases b
  · -- b = false: P_x = 1, Q_x = 1 + X
    obtain ⟨hP_x, hQ_x⟩ := hslot
    rw [hQ_x] at hconv_l
    rw [hP_x] at hconv_r
    dsimp [slotCondition]
    refine ⟨?_, ?_, ?_⟩
    · -- HasBoundedMultiple Qc {0, d} 2
      obtain ⟨hdeg, hcoeff, hdvd, hev⟩ :=
        col_proj_of_Q_eq_one_add_X (by omega : 1 ≤ 30) hPQc hconv_l
      refine ⟨_, hdeg, hdvd, hev, fun i => ?_⟩
      rw [hcoeff i]
      have hcard_le : (Finset.univ.filter (fun a : Fin 2 =>
          (a, i) ∈ markerFiberSet C hCfin x c l 2 30 (by omega) (by omega))).card ≤ 2 :=
        (Finset.card_filter_le _ _).trans (by simp)
      refine ⟨?_, by exact_mod_cast hcard_le⟩
      split_ifs with hi
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hi0 | hid
        · rw [hi0]
          have h1 : (0 : Fin 2) ∈ Finset.univ.filter (fun a : Fin 2 =>
              (a, (0 : Fin 30)) ∈ markerFiberSet C hCfin x c l 2 30 (by omega) (by omega)) := by
            simp [hl_mem0]
          exact_mod_cast Finset.card_pos.mpr ⟨0, h1⟩
        · rw [hid]
          have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun a : Fin 2 =>
              (a, d) ∈ markerFiberSet C hCfin x c l 2 30 (by omega) (by omega)) := by
            simp [hl_memd]
          exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
      · exact Int.natCast_nonneg _
    · -- HasBoundedMultiple Pc {0} 1
      obtain ⟨hdeg, hcoeff, hdvd, hev⟩ :=
        row_slice_of_P_eq_one (by omega : 1 ≤ 30) hPQc hconv_r (0 : Fin 2)
      refine ⟨_, hdeg, hdvd, hev, fun i => ?_⟩
      rw [hcoeff i]
      split_ifs with hmem hi <;> simp_all
    · -- HasBoundedMultiple Pc {d} 1
      obtain ⟨hdeg, hcoeff, hdvd, hev⟩ :=
        row_slice_of_P_eq_one (by omega : 1 ≤ 30) hPQc hconv_r (1 : Fin 2)
      refine ⟨_, hdeg, hdvd, hev, fun i => ?_⟩
      rw [hcoeff i]
      split_ifs with hmem hi <;> simp_all
  · -- b = true: P_x = 1 + X, Q_x = 1
    obtain ⟨hP_x, hQ_x⟩ := hslot
    rw [hQ_x] at hconv_l
    rw [hP_x] at hconv_r
    dsimp [slotCondition]
    refine ⟨?_, ?_, ?_⟩
    · -- HasBoundedMultiple Pc {0, d} 2
      obtain ⟨hdeg, hcoeff, hdvd, hev⟩ :=
        row_proj_of_P_eq_one_add_X (by omega : 1 ≤ 30) hPQc hconv_r
      refine ⟨_, hdeg, hdvd, hev, fun i => ?_⟩
      rw [hcoeff i]
      have hcard_le : (Finset.univ.filter (fun b : Fin 2 =>
          (i, b) ∈ markerFiberSet C hCfin c x r 30 2 (by omega) (by omega))).card ≤ 2 :=
        (Finset.card_filter_le _ _).trans (by simp)
      refine ⟨?_, by exact_mod_cast hcard_le⟩
      split_ifs with hi
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hi0 | hid
        · rw [hi0]
          have h1 : (0 : Fin 2) ∈ Finset.univ.filter (fun b : Fin 2 =>
              ((0 : Fin 30), b) ∈ markerFiberSet C hCfin c x r 30 2 (by omega) (by omega)) := by
            simp [hr_mem0]
          exact_mod_cast Finset.card_pos.mpr ⟨0, h1⟩
        · rw [hid]
          have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun b : Fin 2 =>
              (d, b) ∈ markerFiberSet C hCfin c x r 30 2 (by omega) (by omega)) := by
            simp [hr_mem1]
          exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
      · exact Int.natCast_nonneg _
    · -- HasBoundedMultiple Qc {0} 1
      obtain ⟨hdeg, hcoeff, hdvd, hev⟩ :=
        col_slice_of_Q_eq_one (by omega : 1 ≤ 30) hPQc hconv_l (0 : Fin 2)
      refine ⟨_, hdeg, hdvd, hev, fun i => ?_⟩
      rw [hcoeff i]
      split_ifs with hmem hi <;> simp_all
    · -- HasBoundedMultiple Qc {d} 1
      obtain ⟨hdeg, hcoeff, hdvd, hev⟩ :=
        col_slice_of_Q_eq_one (by omega : 1 ≤ 30) hPQc hconv_l (1 : Fin 2)
      refine ⟨_, hdeg, hdvd, hev, fun i => ?_⟩
      rw [hcoeff i]
      split_ifs with hmem hi <;> simp_all

/-- **Order-30 Clause Enforcement Theorem**:
If `C` is a finite maximal code with normalized Reutenauer factors `P, Q`, oriented pins
`p ≠ q`, slot letters `x₁, x₂, x₃` with orientations `b₁, b₂, b₃ : Bool`, and 9 fresh
pairwise-distinct gate letters `c, s, t, l₁, l₂, l₃, r₁, r₂, r₃`, and
`clauseWords x₁ x₂ x₃ c s t l₁ l₂ l₃ r₁ r₂ r₃ ⊆ C`, then `NAE (!b₁, b₂, b₃)` holds:
`(b₁, b₂, b₃) ≠ (true, false, false)` and `(b₁, b₂, b₃) ≠ (false, true, true)`. -/
theorem order30_clause_nae
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {p q x₁ x₂ x₃ c s t l₁ l₂ l₃ r₁ r₂ r₃ : A}
    (_hpq : p ≠ q)
    (_hpP : wsEvalUnivariate p hPfin = 1 + Polynomial.X)
    (_hpQ : wsEvalUnivariate p hQfin = 1)
    (hqP : wsEvalUnivariate q hPfin = 1)
    (hqQ : wsEvalUnivariate q hQfin = 1 + Polynomial.X)
    {b₁ b₂ b₃ : Bool}
    (hx₁ : slotOrientation P Q hPfin hQfin x₁ b₁)
    (hx₂ : slotOrientation P Q hPfin hQfin x₂ b₂)
    (hx₃ : slotOrientation P Q hPfin hQfin x₃ b₃)
    (hgate_nodup : ([c, s, t, l₁, l₂, l₃, r₁, r₂, r₃] : List A).Nodup)
    (hgate_disj : ∀ g ∈ ([c, s, t, l₁, l₂, l₃, r₁, r₂, r₃] : List A),
      g ≠ p ∧ g ≠ q ∧ g ≠ x₁ ∧ g ≠ x₂ ∧ g ≠ x₃)
    (hsub : (clauseWords x₁ x₂ x₃ c s t l₁ l₂ l₃ r₁ r₂ r₃ : Set (List A)) ⊆ C) :
    ¬ (b₁ = true ∧ b₂ = false ∧ b₃ = false) ∧ ¬ (b₁ = false ∧ b₂ = true ∧ b₃ = true) := by
  have hmem : ∀ w ∈ clauseWords x₁ x₂ x₃ c s t l₁ l₂ l₃ r₁ r₂ r₃, w ∈ C :=
    fun w hw => hsub hw
  have hc30 : List.replicate 30 c ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hs0 : [s] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hs2 : [c, c, s] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have ht0 : [t] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have ht3 : [c, c, c, t] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have ht6 : [c, c, c, c, c, c, t] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hl₁0 : [l₁] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hl₁5 : [x₁, l₁] ++ List.replicate 5 c ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hr₁0 : [r₁] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hr₁5 : List.replicate 5 c ++ [r₁, x₁] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hl₂0 : [l₂] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hl₂10 : [x₂, l₂] ++ List.replicate 10 c ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hr₂0 : [r₂] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hr₂10 : List.replicate 10 c ++ [r₂, x₂] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hl₃0 : [l₃] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hl₃15 : [x₃, l₃] ++ List.replicate 15 c ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hr₃0 : [r₃] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hr₃15 : List.replicate 15 c ++ [r₃, x₃] ∈ C := hmem _ (by simp only [clauseWords, Finset.mem_insert, Finset.mem_singleton]; repeat (first | exact trivial | exact Or.inl trivial | right))
  have hq2 : List.replicate 2 q ∈ C := by
    apply pure_power_two_of_PQ hC hCfin hPfin hQfin heq
    rw [hqP, hqQ, one_mul]
  have hPQ_geom := reutenauer_univariate_eq_geomPoly hC hCfin hPfin hQfin heq
    (by omega : 1 ≤ 30) hc30
  have hPc0 : (wsEvalUnivariate c hPfin).coeff 0 = 1 := by
    rw [wsEvalUnivariate_coeff]; simpa using hP0
  have hQc0 : (wsEvalUnivariate c hQfin).coeff 0 = 1 := by
    rw [wsEvalUnivariate_coeff]; simpa using hQ0
  obtain ⟨mask, hPc_eq, hQc_eq⟩ := univariate_cyclotomic_split_30 hPQ_geom hPc0 hQc0
  have hPQ_mask : splitP mask * splitQ mask = geomPoly 30 := splitP_mul_splitQ mask
  -- Distinctness facts from hgate_nodup & hgate_disj
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hgate_nodup
  rcases hgate_nodup with ⟨⟨hcs, hct, hcl1, hcl2, hcl3, hcr1, hcr2, hcr3⟩, _⟩
  have hsc : s ≠ c := Ne.symm hcs
  have htc : t ≠ c := Ne.symm hct
  have hl1c : l₁ ≠ c := Ne.symm hcl1
  have hl2c : l₂ ≠ c := Ne.symm hcl2
  have hl3c : l₃ ≠ c := Ne.symm hcl3
  have hr1c : r₁ ≠ c := Ne.symm hcr1
  have hr2c : r₂ ≠ c := Ne.symm hcr2
  have hr3c : r₃ ≠ c := Ne.symm hcr3
  have hsq : s ≠ q := (hgate_disj s (by simp)).2.1
  have htq : t ≠ q := (hgate_disj t (by simp)).2.1
  have hl1x : l₁ ≠ x₁ := (hgate_disj l₁ (by simp)).2.2.1
  have hl2x : l₂ ≠ x₂ := (hgate_disj l₂ (by simp)).2.2.2.1
  have hl3x : l₃ ≠ x₃ := (hgate_disj l₃ (by simp)).2.2.2.2
  have hr1x : r₁ ≠ x₁ := (hgate_disj r₁ (by simp)).2.2.1
  have hr2x : r₂ ≠ x₂ := (hgate_disj r₂ (by simp)).2.2.2.1
  have hr3x : r₃ ≠ x₃ := (hgate_disj r₃ (by simp)).2.2.2.2
  have hg1 : HasBoundedMultiple (splitP mask) {0, 2} 1 := by
    refine guard_of_marker hC hCfin hPfin hQfin hP0 hQ0 heq hsc hsq hc30 hq2 hqP
      (splitP mask) (splitQ mask) hPc_eq.symm hQc_eq.symm hPQ_mask {0, 2} fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa using hs0
    · simpa using hs2
  have hg2 : HasBoundedMultiple (splitP mask) {0, 3, 6} 1 := by
    refine guard_of_marker hC hCfin hPfin hQfin hP0 hQ0 heq htc htq hc30 hq2 hqP
      (splitP mask) (splitQ mask) hPc_eq.symm hQc_eq.symm hPQ_mask {0, 3, 6} fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simpa using ht0
    · simpa using ht3
    · simpa using ht6
  have hslot1 : slotCondition (splitP mask) (splitQ mask) b₁ 5 :=
    slot_of_markers hC hCfin hPfin hQfin hP0 hQ0 heq hl1x hl1c hr1c hr1x hc30 hx₁
      (splitP mask) (splitQ mask) hPc_eq.symm hQc_eq.symm hPQ_mask 5 hl₁0 hl₁5 hr₁0 hr₁5
  have hslot2 : slotCondition (splitP mask) (splitQ mask) b₂ 10 :=
    slot_of_markers hC hCfin hPfin hQfin hP0 hQ0 heq hl2x hl2c hr2c hr2x hc30 hx₂
      (splitP mask) (splitQ mask) hPc_eq.symm hQc_eq.symm hPQ_mask 10 hl₂0 hl₂10 hr₂0 hr₂10
  have hslot3 : slotCondition (splitP mask) (splitQ mask) b₃ 15 :=
    slot_of_markers hC hCfin hPfin hQfin hP0 hQ0 heq hl3x hl3c hr3c hr3x hc30 hx₃
      (splitP mask) (splitQ mask) hPc_eq.symm hQc_eq.symm hPQ_mask 15 hl₃0 hl₃15 hr₃0 hr₃15
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact order30_not_row100 mask hg1 hg2 hslot1 hslot2 hslot3
  · rintro ⟨rfl, rfl, rfl⟩
    exact order30_not_row011 mask hg1 hg2 hslot1 hslot2 hslot3

end Order30Clause

section LocalTemplates

/-- The 9 gate letters of a single order-30 clause gadget. -/
inductive GateLetter : Type
  | c | s | t | l1 | l2 | l3 | r1 | r2 | r3
  deriving DecidableEq, Repr

/-- Canonical index `0..8` of a `GateLetter`. -/
def GateLetter.toNat : GateLetter → Nat
  | .c => 0 | .s => 1 | .t => 2
  | .l1 => 3 | .l2 => 4 | .l3 => 5
  | .r1 => 6 | .r2 => 7 | .r3 => 8

/-- Embed `GateLetter` into an ambient alphabet `A` by specifying the 9 gate letters. -/
def GateLetter.eval {A : Type*} (c s t l₁ l₂ l₃ r₁ r₂ r₃ : A) : GateLetter → A
  | .c => c | .s => s | .t => t
  | .l1 => l₁ | .l2 => l₂ | .l3 => l₃
  | .r1 => r₁ | .r2 => r₂ | .r3 => r₃

private def allGateLetters : List GateLetter :=
  [.c, .s, .t, .l1, .l2, .l3, .r1, .r2, .r3]

instance : Fintype GateLetter where
  elems := allGateLetters.toFinset
  complete g := by cases g <;> simp [allGateLetters]

/-- Whether `(b₁, b₂, b₃)` satisfies `NAE (!b₁, b₂, b₃)`. -/
def isValidNAERow (b₁ b₂ b₃ : Bool) : Bool :=
  !((b₁ && !b₂ && !b₃) || (!b₁ && b₂ && b₃))

/-- Mask index in `{4, 21, 38, 93, 110, 127}` for each valid NAE row `(b₁, b₂, b₃)`. -/
def templateMask (b₁ b₂ b₃ : Bool) : Fin 128 :=
  match b₁, b₂, b₃ with
  | false, false, false => 4
  | true,  false, true  => 21
  | true,  true,  false => 38
  | false, false, true  => 93
  | false, true,  false => 110
  | true,  true,  true  => 127
  | _,     _,     _     => 0

/-- Appending-depth parameter `h_k` (`5, 10, 15, 5, 5, 1`) for the 6 valid rows. -/
def localTemplateH (b₁ b₂ b₃ : Bool) : ℕ :=
  match b₁, b₂, b₃ with
  | false, false, false => 5
  | true,  false, true  => 10
  | true,  true,  false => 15
  | false, false, true  => 5
  | false, true,  false => 5
  | true,  true,  true  => 1
  | _,     _,     _     => 0

private def pureCWords (coeffs : List ℤ) : List (List GateLetter) :=
  (List.range coeffs.length).filterMap fun i =>
    if listCoeff coeffs i == 1 then some (List.replicate i GateLetter.c) else none

/-- Local left factor `P_k` for row `(b₁, b₂, b₃)` over `GateLetter`. -/
def localTemplateP (b₁ b₂ b₃ : Bool) : List (List GateLetter) :=
  let base := pureCWords (splitPList (templateMask b₁ b₂ b₃))
  match b₁, b₂, b₃ with
  | false, true, false =>
    base ++ [
      [.l3] ++ List.replicate 5 .c,
      [.l3] ++ List.replicate 6 .c,
      [.l3] ++ List.replicate 7 .c,
      [.l3] ++ List.replicate 8 .c,
      [.l3] ++ List.replicate 9 .c
    ]
  | _, _, _ => base

/-- Local right factor `Q_k` for row `(b₁, b₂, b₃)` over `GateLetter`. -/
def localTemplateQ (b₁ b₂ b₃ : Bool) : List (List GateLetter) :=
  let base := pureCWords (splitQList (templateMask b₁ b₂ b₃))
  match b₁, b₂, b₃ with
  | false, false, false => base ++ [[.c, .t]]
  | false, false, true  => base ++ [[.c, .t]]
  | false, true,  false => base ++ [[.c, .t]]
  | true,  false, true  => base ++ [List.replicate 5 .c ++ [.r3]]
  | _,     _,     _     => base

/-- The contribution `E_k` to prefix-orphans `E` from row `(b₁, b₂, b₃)` (Section 3.3). -/
def localTemplateE (b₁ b₂ b₃ : Bool) : List (List GateLetter) :=
  match b₁, b₂, b₃ with
  | true,  false, true  => [List.replicate 15 .c ++ [.r3]]
  | false, false, true  => [List.replicate 15 .c]
  | false, true,  false => [List.replicate 10 .c, List.replicate 20 .c, [.l3] ++ List.replicate 5 .c]
  | _,     _,     _     => []

private def wordLT : List GateLetter → List GateLetter → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: u, b :: v =>
    if a.toNat != b.toNat then a.toNat < b.toNat else wordLT u v

private theorem wordLT_irrefl (u : List GateLetter) : wordLT u u = false := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [wordLT, ih]

private theorem wordLT_cons_iff (x y : GateLetter) (u v : List GateLetter) :
    wordLT (x :: u) (y :: v) = true ↔
      x.toNat < y.toNat ∨ (x.toNat = y.toNat ∧ wordLT u v = true) := by
  dsimp [wordLT]
  by_cases h : x.toNat = y.toNat <;> simp [h]

private theorem wordLT_trans : ∀ {u v w : List GateLetter},
    wordLT u v = true → wordLT v w = true → wordLT u w = true
  | [], [], _ => by simp [wordLT]
  | [], _ :: _, [] => by simp [wordLT]
  | [], _ :: _, _ :: _ => by simp [wordLT]
  | _ :: _, [], _ => by simp [wordLT]
  | _ :: _, _ :: _, [] => by simp [wordLT]
  | x :: u, y :: v, z :: w => by
    rw [wordLT_cons_iff, wordLT_cons_iff, wordLT_cons_iff]
    rintro (h1 | ⟨hxy, hu⟩) (h2 | ⟨hyz, hv⟩)
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨hxy.trans hyz, wordLT_trans hu hv⟩

private def mergeTermsAux
    (xs : List (List GateLetter × ℤ))
    (ih : List (List GateLetter × ℤ) → List (List GateLetter × ℤ))
    (w₁ : List GateLetter) (c₁ : ℤ) :
    List (List GateLetter × ℤ) → List (List GateLetter × ℤ)
  | [] => (w₁, c₁) :: xs
  | (w₂, c₂) :: ys' =>
    if w₁ == w₂ then
      let s := c₁ + c₂
      if s == 0 then ih ys' else (w₁, s) :: ih ys'
    else if wordLT w₁ w₂ then
      (w₁, c₁) :: ih ((w₂, c₂) :: ys')
    else
      (w₂, c₂) :: mergeTermsAux xs ih w₁ c₁ ys'

private def mergeTerms :
    List (List GateLetter × ℤ) → List (List GateLetter × ℤ) → List (List GateLetter × ℤ)
  | [], ys => ys
  | (w₁, c₁) :: xs, ys => mergeTermsAux xs (mergeTerms xs) w₁ c₁ ys

private def mergePairs :
    List (List (List GateLetter × ℤ)) → List (List (List GateLetter × ℤ))
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergeTerms xs ys :: mergePairs rest

private theorem mergePairs_length_lt (a b : List (List GateLetter × ℤ))
    (rest : List (List (List GateLetter × ℤ))) :
    (mergePairs (a :: b :: rest)).length < (a :: b :: rest).length := by
  match rest with
  | [] => simp [mergePairs]
  | [_] => simp [mergePairs]
  | c :: d :: rest' =>
    have ih := mergePairs_length_lt c d rest'
    simp only [mergePairs, List.length_cons] at ih ⊢
    omega

private def mergeAllFuel : Nat → List (List (List GateLetter × ℤ)) → List (List GateLetter × ℤ)
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => xss.flatten
  | fuel + 1, a :: b :: rest => mergeAllFuel fuel (mergePairs (a :: b :: rest))

private def mergeAll (xss : List (List (List GateLetter × ℤ))) : List (List GateLetter × ℤ) :=
  mergeAllFuel xss.length xss

private def localExpansionTerms (b₁ b₂ b₃ : Bool) : List (List GateLetter × ℤ) :=
  let P := localTemplateP b₁ b₂ b₃
  let Q := localTemplateQ b₁ b₂ b₃
  let pairLists : List (List (List GateLetter × ℤ)) :=
    [([], (1 : ℤ))] ::
      (P.flatMap fun u =>
        Q.flatMap fun v =>
          [(u ++ v, (-1 : ℤ))] ::
            allGateLetters.map fun a => [(u ++ [a] ++ v, (1 : ℤ))])
  mergeAll pairLists

/-- Required 9-letter words in the local characteristic expansion of row `(b₁, b₂, b₃)`. -/
def requiredLocalWords (b₁ b₂ b₃ : Bool) : List (List GateLetter) :=
  [ List.replicate 30 .c,
    [.s], [.c, .c, .s],
    [.t], [.c, .c, .c, .t], [.c, .c, .c, .c, .c, .c, .t],
    [.l1], [.l2], [.l3], [.r1], [.r2], [.r3],
    if b₁ then List.replicate 5  .c ++ [.r1] else [.l1] ++ List.replicate 5  .c,
    if b₂ then List.replicate 10 .c ++ [.r2] else [.l2] ++ List.replicate 10 .c,
    if b₃ then List.replicate 15 .c ++ [.r3] else [.l3] ++ List.replicate 15 .c ]

private def isStrictlySortedTerms : List (List GateLetter × ℤ) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => wordLT p.1 q.1 && isStrictlySortedTerms (q :: rest)

private def checkLocalTemplate (b₁ b₂ b₃ : Bool) : Bool :=
  let P := localTemplateP b₁ b₂ b₃
  let Q := localTemplateQ b₁ b₂ b₃
  let terms := localExpansionTerms b₁ b₂ b₃
  let pure01 := (splitPList (templateMask b₁ b₂ b₃) ++ splitQList (templateMask b₁ b₂ b₃)).all
    (fun c => c == 0 || c == 1)
  pure01 &&
  P.Nodup && Q.Nodup &&
  isStrictlySortedTerms terms &&
  (terms.all fun p => p.2 == 1) &&
  ((requiredLocalWords b₁ b₂ b₃).all fun w => terms.any fun p => p.1 == w && p.2 == 1)

private theorem checkAllLocalTemplates_ok :
    (Bool.false :: [Bool.true]).all (fun b₁ =>
    (Bool.false :: [Bool.true]).all (fun b₂ =>
    (Bool.false :: [Bool.true]).all (fun b₃ =>
      !isValidNAERow b₁ b₂ b₃ || checkLocalTemplate b₁ b₂ b₃))) = true := by
  decide +kernel

/-- Characteristic `WordSeries A ℤ` of a duplicate-free list of words. -/
def listWS {A : Type*} [DecidableEq A] (ws : List (List A)) : WordSeries A ℤ :=
  fun w => if w ∈ ws then 1 else 0

private def termsEval (terms : List (List GateLetter × ℤ)) (w : List GateLetter) : ℤ :=
  (terms.map fun p => if p.1 == w then p.2 else 0).sum

private theorem termsEval_mergeTermsAux
    (xs : List (List GateLetter × ℤ))
    (ih : List (List GateLetter × ℤ) → List (List GateLetter × ℤ))
    (w : List GateLetter)
    (hih : ∀ ys, termsEval (ih ys) w = termsEval xs w + termsEval ys w)
    (w₁ : List GateLetter) (c₁ : ℤ) (ys : List (List GateLetter × ℤ)) :
    termsEval (mergeTermsAux xs ih w₁ c₁ ys) w =
      (if w₁ = w then c₁ else 0) + termsEval xs w + termsEval ys w := by
  induction ys with
  | nil =>
    dsimp [mergeTermsAux, termsEval]
    simp only [List.map_cons, List.sum_cons]
    by_cases h1w : w₁ = w
    · simp [h1w]
    · simp [h1w]
  | cons p ys' ih_ys =>
    rcases p with ⟨w₂, c₂⟩
    dsimp [mergeTermsAux]
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : c₁ + c₂ = 0
      · have hsb : (c₁ + c₂ == 0) = true := beq_iff_eq.mpr hs
        simp only [hsb, ↓reduceIte, hih]
        dsimp [termsEval]
        simp only [List.map_cons, List.sum_cons]
        by_cases h1w : w₁ = w
        · simp [h1w]; linarith
        · simp [h1w]
      · have hsb : (c₁ + c₂ == 0) = false := beq_false_of_ne hs
        simp only [hsb, Bool.false_eq_true, ↓reduceIte]
        dsimp [termsEval]
        simp only [List.map_cons, List.sum_cons]
        have h' := hih ys'
        dsimp [termsEval] at h'
        rw [h']
        by_cases h1w : w₁ = w
        · simp [h1w]; ring
        · simp [h1w]
    · have hwb : (w₁ == w₂) = false := beq_false_of_ne hw
      simp only [hwb, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : wordLT w₁ w₂ = true
      · simp only [hlt, ↓reduceIte]
        dsimp [termsEval]
        simp only [List.map_cons, List.sum_cons]
        have h' := hih ((w₂, c₂) :: ys')
        dsimp [termsEval] at h'
        simp only [List.map_cons, List.sum_cons] at h'
        rw [h']
        by_cases h1w : w₁ = w
        · simp [h1w]; ring
        · simp [h1w]
      · have hltf : wordLT w₁ w₂ = false := Bool.eq_false_iff.mpr hlt
        simp only [hltf, Bool.false_eq_true, ↓reduceIte]
        dsimp [termsEval]
        simp only [List.map_cons, List.sum_cons]
        dsimp [termsEval] at ih_ys
        rw [ih_ys]
        ring

private theorem termsEval_mergeTerms (xs ys : List (List GateLetter × ℤ)) (w : List GateLetter) :
    termsEval (mergeTerms xs ys) w = termsEval xs w + termsEval ys w := by
  induction xs generalizing ys with
  | nil => simp [mergeTerms, termsEval]
  | cons p xs ih =>
    rcases p with ⟨w₁, c₁⟩
    dsimp [mergeTerms]
    rw [termsEval_mergeTermsAux xs (mergeTerms xs) w ih w₁ c₁ ys]
    dsimp [termsEval]
    simp only [List.map_cons, List.sum_cons]
    by_cases h1w : w₁ = w
    · simp [h1w, add_assoc]
    · simp [h1w]

private theorem termsEval_mergePairs :
    ∀ (xss : List (List (List GateLetter × ℤ))) (w : List GateLetter),
      ((mergePairs xss).map (fun xs => termsEval xs w)).sum =
        (xss.map (fun xs => termsEval xs w)).sum
  | [], _ => rfl
  | [_], _ => rfl
  | xs :: ys :: rest, w => by
    simp only [mergePairs, List.map_cons, List.sum_cons,
      termsEval_mergeTerms, termsEval_mergePairs rest w, add_assoc]

private theorem termsEval_mergeAllFuel :
    ∀ (fuel : ℕ) (xss : List (List (List GateLetter × ℤ))) (w : List GateLetter),
      xss.length ≤ fuel →
      termsEval (mergeAllFuel fuel xss) w = (xss.map (fun xs => termsEval xs w)).sum
  | _, [], _, _ => by simp [mergeAllFuel, termsEval]
  | _, [_], _, _ => by simp [mergeAllFuel]
  | 0, a :: b :: rest, _, hle => by simp at hle
  | fuel + 1, a :: b :: rest, w, hle => by
    have hlt := mergePairs_length_lt a b rest
    have hle' : (mergePairs (a :: b :: rest)).length ≤ fuel := by
      simp only [List.length_cons] at hlt hle
      omega
    rw [mergeAllFuel, termsEval_mergeAllFuel fuel (mergePairs (a :: b :: rest)) w hle',
      termsEval_mergePairs]

private theorem termsEval_mergeAll (xss : List (List (List GateLetter × ℤ))) (w : List GateLetter) :
    termsEval (mergeAll xss) w = (xss.map (fun xs => termsEval xs w)).sum :=
  termsEval_mergeAllFuel xss.length xss w le_rfl

private theorem nodup_of_isStrictlySortedTerms :
    ∀ terms : List (List GateLetter × ℤ),
      isStrictlySortedTerms terms = true → (terms.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | p :: q :: rest, h => by
    have hpair : wordLT p.1 q.1 = true ∧ isStrictlySortedTerms (q :: rest) = true := by
      simpa [isStrictlySortedTerms, Bool.and_eq_true] using h
    have hlt_pq : wordLT p.1 q.1 = true := hpair.1
    have hrest : isStrictlySortedTerms (q :: rest) = true := hpair.2
    have hnd := nodup_of_isStrictlySortedTerms (q :: rest) hrest
    have hp_lt_all : ∀ r ∈ q :: rest, wordLT p.1 r.1 = true := by
      have hchain : ∀ (x : List GateLetter × ℤ) (xs : List (List GateLetter × ℤ)),
          isStrictlySortedTerms (x :: xs) = true → ∀ y ∈ xs, wordLT x.1 y.1 = true := by
        intro x xs
        induction xs generalizing x with
        | nil => intro _ y hy; simp at hy
        | cons z zs ih =>
          intro hs y hy
          simp only [isStrictlySortedTerms, Bool.and_eq_true] at hs
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hyz
          · exact hs.1
          · exact wordLT_trans hs.1 (ih z hs.2 y hyz)
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hlt_pq
      · exact wordLT_trans hlt_pq (hchain q rest hrest r hr)
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hnd⟩
    obtain ⟨r, hr, hrp⟩ := List.mem_map.mp hmem
    have hlt := hp_lt_all r hr
    rw [hrp, wordLT_irrefl] at hlt
    contradiction

private theorem termsEval_eq_indicator_of_sorted_ones
    (terms : List (List GateLetter × ℤ))
    (hsort : isStrictlySortedTerms terms = true)
    (hones : ∀ p ∈ terms, p.2 = 1) (w : List GateLetter) :
    termsEval terms w = if w ∈ terms.map Prod.fst then 1 else 0 := by
  induction terms with
  | nil => simp [termsEval]
  | cons p rest ih =>
    have hnd := nodup_of_isStrictlySortedTerms (p :: rest) hsort
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp2 : p.2 = 1 := hones p (by simp)
    have hrest_sort : isStrictlySortedTerms rest = true := by
      cases rest with
      | nil => rfl
      | cons q rest' =>
        exact (by simpa [isStrictlySortedTerms, Bool.and_eq_true] using hsort :
          wordLT p.1 q.1 = true ∧ isStrictlySortedTerms (q :: rest') = true).2
    have hrest_ones : ∀ r ∈ rest, r.2 = 1 := fun r hr => hones r (by simp [hr])
    dsimp [termsEval]
    rw [List.map_cons, List.sum_cons]
    have ih' := ih hrest_sort hrest_ones
    dsimp [termsEval] at ih'
    rw [ih']
    by_cases hpw : p.1 = w
    · subst hpw
      have hwn : p.1 ∉ rest.map Prod.fst := hnd.1
      simp [hwn, hp2]
    · have hne : (p.1 == w) = false := beq_false_of_ne hpw
      by_cases hw_rest : w ∈ rest.map Prod.fst
      · simp [List.map_cons, List.mem_cons, hne, Ne.symm hpw, hw_rest]
      · simp [List.map_cons, List.mem_cons, hne, Ne.symm hpw, hw_rest]

private theorem wsMul_alpha_sub_one_listWS
    (Q : List (List GateLetter)) (_hQ : Q.Nodup) (u : List GateLetter) :
    wsMul (wsSub (wsAlpha GateLetter) wsOne) (listWS Q) u =
      (if 1 ≤ u.length ∧ u.drop 1 ∈ Q then (1 : ℤ) else 0) - (if u ∈ Q then 1 else 0) := by
  rw [wsMul_apply, Fin.sum_univ_eq_sum_range
    (fun i => wsSub (wsAlpha GateLetter) wsOne (u.take i) * listWS Q (u.drop i))
    (u.length + 1)]
  cases hu : u with
  | nil =>
    by_cases hnil : ([] : List GateLetter) ∈ Q <;>
      simp [wsSub_apply, wsAlpha_apply, wsOne_nil, listWS, hnil]
  | cons a t =>
    rw [List.length_cons, Finset.sum_range_succ']
    have h0 : (wsSub (wsAlpha GateLetter) wsOne ((a :: t).take 0) * listWS Q ((a :: t).drop 0)) =
        -(if (a :: t) ∈ Q then (1 : ℤ) else 0) := by
      by_cases hat : (a :: t) ∈ Q <;>
        simp [wsSub_apply, wsAlpha_apply, wsOne_nil, listWS, hat]
    have hrest : (∑ k ∈ Finset.range (t.length + 1),
        wsSub (wsAlpha GateLetter) wsOne ((a :: t).take (k + 1)) *
          listWS Q ((a :: t).drop (k + 1))) =
        if 1 ≤ (a :: t).length ∧ (a :: t).drop 1 ∈ Q then (1 : ℤ) else 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [wsSub_apply, wsAlpha_apply, wsOne_cons, listWS]
      · intro k hk_mem hk
        rw [Finset.mem_range] at hk_mem
        have hlen : ((a :: t).take (k + 1)).length ≠ 1 := by
          rw [List.length_take_of_le (by simp only [List.length_cons]; omega)]
          omega
        have hne : (a :: t).take (k + 1) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          rw [List.length_take_of_le (by simp only [List.length_cons]; omega)] at this
          simp only [List.length_nil] at this
          omega
        simp only [wsSub_apply, wsAlpha_apply, wsOne_apply, hlen, hne, ↓reduceIte, sub_self,
          zero_mul]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ t.length)) h
    rw [add_comm, h0, hrest]
    simp; ring

private theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℤ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem localExpansionTerms_eval_eq (b₁ b₂ b₃ : Bool)
    (hPnd : (localTemplateP b₁ b₂ b₃).Nodup) (hQnd : (localTemplateQ b₁ b₂ b₃).Nodup)
    (w : List GateLetter) :
    termsEval (localExpansionTerms b₁ b₂ b₃) w =
      (wsAdd wsOne (wsMul (listWS (localTemplateP b₁ b₂ b₃))
        (wsMul (wsSub (wsAlpha GateLetter) wsOne) (listWS (localTemplateQ b₁ b₂ b₃))))) w := by
  set P := localTemplateP b₁ b₂ b₃
  set Q := localTemplateQ b₁ b₂ b₃
  have hnd_gate : allGateLetters.Nodup := by decide +kernel
  have hsingle : ∀ (u' : List GateLetter) (c : ℤ),
      termsEval [(u', c)] w = if u' = w then c else 0 := by
    intro u' c
    dsimp [termsEval]
    simp [beq_iff_eq]
  have hQ_flat : ∀ u : List GateLetter,
      ((Q.flatMap fun v => [(u ++ v, (-1 : ℤ))] ::
          allGateLetters.map fun a => [(u ++ [a] ++ v, (1 : ℤ))]).map
        (fun xs => termsEval xs w)).sum =
      (Q.map fun v =>
        (∑ a : GateLetter, if u ++ [a] ++ v = w then (1 : ℤ) else 0) -
          (if u ++ v = w then 1 else 0)).sum := by
    intro u
    rw [sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    rw [List.map_cons, List.sum_cons, List.map_map, hsingle]
    have hgate : (allGateLetters.map ((fun xs => termsEval xs w) ∘
        fun a => [(u ++ [a] ++ v, (1 : ℤ))])).sum =
        ∑ a : GateLetter, if u ++ [a] ++ v = w then (1 : ℤ) else 0 := by
      have hcomp : ((fun xs => termsEval xs w) ∘ fun a => [(u ++ [a] ++ v, (1 : ℤ))]) =
          (fun a => if u ++ [a] ++ v = w then (1 : ℤ) else 0) := by
        ext a; exact hsingle (u ++ [a] ++ v) 1
      rw [hcomp, ← List.sum_toFinset _ hnd_gate]
      rfl
    rw [hgate]
    by_cases huv : u ++ v = w <;> simp [huv, sub_eq_add_neg, add_comm]
  dsimp [localExpansionTerms]
  rw [termsEval_mergeAll, List.map_cons, List.sum_cons, sum_map_flatMap]
  have hP_flat : (P.map (fun u => ((Q.flatMap fun v => [(u ++ v, (-1 : ℤ))] ::
      allGateLetters.map fun a => [(u ++ [a] ++ v, (1 : ℤ))]).map
        (fun xs => termsEval xs w)).sum)).sum =
      (P.map fun u => (Q.map fun v =>
        (∑ a : GateLetter, if u ++ [a] ++ v = w then (1 : ℤ) else 0) -
          (if u ++ v = w then 1 else 0)).sum).sum := by
    congr 1
    exact List.map_congr_left fun u _ => hQ_flat u
  rw [hP_flat]
  have hinit : termsEval [([], (1 : ℤ))] w = (wsOne : WordSeries GateLetter ℤ) w := by
    dsimp [termsEval, wsOne_apply]
    by_cases hw : w = [] <;> simp [hw]
  rw [hinit]
  congr 1
  rw [← List.sum_toFinset _ hPnd]
  simp_rw [← List.sum_toFinset _ hQnd]
  rw [wsMul_apply, Fin.sum_univ_eq_sum_range
    (fun i => listWS P (w.take i) * wsMul (wsSub (wsAlpha GateLetter) wsOne) (listWS Q) (w.drop i))
    (w.length + 1)]
  have hsplit_eq : ∀ (u t : List GateLetter),
      (∑ i ∈ Finset.range (w.length + 1), if w.take i = u ∧ w.drop i = t then (1 : ℤ) else 0) =
        if u ++ t = w then 1 else 0 := by
    intro u t
    by_cases hut : u ++ t = w
    · subst hut
      rw [if_pos rfl, Finset.sum_eq_single u.length]
      · simp
      · intro i hi_mem hi
        rw [Finset.mem_range] at hi_mem
        simp only [List.length_append] at hi_mem
        rw [if_neg]
        rintro ⟨htake, _⟩
        have hlen := congrArg List.length htake
        rw [List.length_take_of_le (by simp only [List.length_append]; omega)] at hlen
        exact hi hlen
      · intro h
        exact absurd (Finset.mem_range.mpr (by simp)) h
    · rw [if_neg hut, Finset.sum_eq_zero]
      intro i _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hut (List.take_append_drop i w)
  have hQ_eq : ∀ (t : List GateLetter),
      wsMul (wsSub (wsAlpha GateLetter) wsOne) (listWS Q) t =
        ∑ v ∈ Q.toFinset,
          ((∑ a : GateLetter, if [a] ++ v = t then (1 : ℤ) else 0) -
            (if v = t then 1 else 0)) := by
    intro t
    rw [wsMul_alpha_sub_one_listWS Q hQnd t]
    have h1 : (if 1 ≤ t.length ∧ t.drop 1 ∈ Q then (1 : ℤ) else 0) =
        ∑ v ∈ Q.toFinset, ∑ a : GateLetter, if [a] ++ v = t then (1 : ℤ) else 0 := by
      cases t with
      | nil => simp
      | cons x xs =>
        have hdrop : (x :: xs).drop 1 = xs := rfl
        have hlen : 1 ≤ (x :: xs).length := by simp
        simp only [hlen, hdrop, true_and]
        have heq_xs : ∀ (v : List GateLetter) (a : GateLetter),
            ([a] ++ v = x :: xs) ↔ (a = x ∧ v = xs) := by
          intro v a; simp [eq_comm]
        simp_rw [heq_xs]
        by_cases hxs : xs ∈ Q
        · rw [if_pos hxs, Finset.sum_eq_single xs]
          · simp
          · intro v _ hv
            refine Finset.sum_eq_zero fun a _ => ?_
            simp [hv]
          · intro h; exact absurd (List.mem_toFinset.mpr hxs) h
        · rw [if_neg hxs, Finset.sum_eq_zero]
          intro v hv
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : v ≠ xs := fun h => hxs (h ▸ List.mem_toFinset.mp hv)
          simp [hne]
    have h2 : (if t ∈ Q then (1 : ℤ) else 0) =
        ∑ v ∈ Q.toFinset, if v = t then (1 : ℤ) else 0 := by
      by_cases ht : t ∈ Q
      · rw [if_pos ht, Finset.sum_eq_single t]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (List.mem_toFinset.mpr ht) h
      · rw [if_neg ht, Finset.sum_eq_zero]
        intro v hv
        have hne : v ≠ t := fun h => ht (h ▸ List.mem_toFinset.mp hv)
        simp [hne]
    rw [h1, h2, ← Finset.sum_sub_distrib]
  have hP_eq : ∀ (s : List GateLetter),
      listWS P s = ∑ u ∈ P.toFinset, if s = u then (1 : ℤ) else 0 := by
    intro s
    dsimp [listWS]
    by_cases hs : s ∈ P
    · rw [if_pos hs, Finset.sum_eq_single s]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (List.mem_toFinset.mpr hs) h
    · rw [if_neg hs, Finset.sum_eq_zero]
      intro u hu
      have hne : s ≠ u := fun h => hs (h ▸ List.mem_toFinset.mp hu)
      simp [hne]
  simp_rw [hP_eq, hQ_eq, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Eq.symm ?_
  calc
    (∑ i ∈ Finset.range (w.length + 1),
        (if w.take i = u then (1 : ℤ) else 0) *
          ((∑ a : GateLetter, if [a] ++ v = w.drop i then (1 : ℤ) else 0) -
            (if v = w.drop i then 1 else 0)))
        = (∑ i ∈ Finset.range (w.length + 1),
            ∑ a : GateLetter, if w.take i = u ∧ w.drop i = [a] ++ v then (1 : ℤ) else 0) -
          (∑ i ∈ Finset.range (w.length + 1),
            if w.take i = u ∧ w.drop i = v then (1 : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h1 : w.take i = u
        · by_cases h2 : w.drop i = [a] ++ v
          · have h2' : [a] ++ v = w.drop i := h2.symm
            rw [if_pos h1, if_pos h2', if_pos ⟨h1, h2⟩, one_mul]
          · rw [if_pos h1, if_neg (fun h => h2 h.symm), if_neg (fun h => h2 h.2), mul_zero]
        · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
      · by_cases h1 : w.take i = u
        · by_cases h2 : w.drop i = v
          · have h2' : v = w.drop i := h2.symm
            rw [if_pos h1, if_pos h2', if_pos ⟨h1, h2⟩, one_mul]
          · rw [if_pos h1, if_neg (fun h => h2 h.symm), if_neg (fun h => h2 h.2), mul_zero]
        · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
    _ = (∑ a : GateLetter, ∑ i ∈ Finset.range (w.length + 1),
            if w.take i = u ∧ w.drop i = [a] ++ v then (1 : ℤ) else 0) -
          (if u ++ v = w then (1 : ℤ) else 0) := by
      rw [Finset.sum_comm, hsplit_eq u v]
    _ = (∑ a : GateLetter, if u ++ [a] ++ v = w then (1 : ℤ) else 0) -
          (if u ++ v = w then 1 else 0) := by
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsplit_eq u ([a] ++ v)]
      simp [List.append_assoc]

/-- The 9-letter series `1 + P_k * (A_k - 1) * Q_k` for each valid NAE row `(b₁, b₂, b₃)`
has all coefficients in `{0, 1}` and equals `1` on every word in `requiredLocalWords b₁ b₂ b₃`. -/
theorem localTemplate_char (b₁ b₂ b₃ : Bool) (hvalid : isValidNAERow b₁ b₂ b₃ = true) :
    let F : WordSeries GateLetter ℤ :=
      wsAdd wsOne (wsMul (listWS (localTemplateP b₁ b₂ b₃))
        (wsMul (wsSub (wsAlpha GateLetter) wsOne) (listWS (localTemplateQ b₁ b₂ b₃))))
    (∀ w, F w = 0 ∨ F w = 1) ∧
    (∀ w ∈ requiredLocalWords b₁ b₂ b₃, F w = 1) := by
  have hb : ∀ b : Bool, b ∈ (Bool.false :: [Bool.true]) := by intro b; cases b <;> simp
  have hall := List.all_eq_true.mp checkAllLocalTemplates_ok b₁ (hb b₁)
  have hall := List.all_eq_true.mp hall b₂ (hb b₂)
  have hall := List.all_eq_true.mp hall b₃ (hb b₃)
  have hck : checkLocalTemplate b₁ b₂ b₃ = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hall
    rcases hall with h | h
    · rw [h] at hvalid; contradiction
    · exact h
  dsimp [checkLocalTemplate] at hck
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hck
  rcases hck with ⟨⟨⟨⟨⟨_, hPnd⟩, hQnd⟩, hsort⟩, hones⟩, hreq⟩
  intro F
  have hF_eq : ∀ w, F w = if w ∈ (localExpansionTerms b₁ b₂ b₃).map Prod.fst then 1 else 0 := by
    intro w
    have hev := localExpansionTerms_eval_eq b₁ b₂ b₃ (of_decide_eq_true hPnd) (of_decide_eq_true hQnd) w
    dsimp [wsAdd] at hev
    dsimp [F]
    rw [← hev]
    exact termsEval_eq_indicator_of_sorted_ones _ hsort hones w
  refine ⟨fun w => ?_, fun w hw => ?_⟩
  · rw [hF_eq w]
    split_ifs <;> simp
  · obtain ⟨p, hp, hpw, _⟩ := hreq w hw
    rw [hF_eq w, if_pos (List.mem_map.mpr ⟨p, hp, hpw⟩)]

end LocalTemplates

end ComplexityFMCInclusion
