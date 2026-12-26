module

public import DecidingAbstractFreenessFull.BinaryQuadraticDecision
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Unary Freeness Decision Algorithm (`K[x]`)

This file implements the factorization-free decision procedure for abstract freeness of finitely
generated subalgebras of `FreeAlgebra K (Fin 1) ≃ₐ[K] Polynomial K` over any `[Field K]
[DecidableEq K] [Primcodable K] [EffectiveField K]`, proving `decidable_free_one_letter`.

Following Appendix C of the manuscript, after testing whether all generators are constants,
we normalize one nonconstant generator to a monic polynomial `f` of degree `m ≥ 1`, work in
the `K[t]`-module identification `K[X] ≃ (Fin m → K[t])` (`t = f(X)`), compute the ascending
chain of `K[t]`-submodules via upper-triangular Hermite Normal Form (`hnfReduce`) until
stabilization (`Computable.find`), extract the minimal positive-degree monic `h ∈ R` via
canonical HNF reduction (`reduceModHNF`) and Gaussian elimination (`inSpan`), and check whether
every generator lies in `K[h]` by greedy degree division (`inAdjoinPoly`).
-/

namespace DecidingAbstractFreenessFull

open Encodable Denumerable

/-! ### 1. Canonical Isomorphism `FreeAlgebra K (Fin 1) ≃ₐ[K] Polynomial K` -/

section FreeAlgFin1Equiv

noncomputable def freeAlgFin1EquivPoly (K : Type*) [CommSemiring K] :
    FreeAlgebra K (Fin 1) ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift K (fun _ => Polynomial.X))
    (Polynomial.aeval (FreeAlgebra.ι K 0))
    (by
      ext
      simp)
    (by
      ext i
      fin_cases i
      simp)

@[simp]
lemma freeAlgFin1EquivPoly_ι (K : Type*) [CommSemiring K] (i : Fin 1) :
    freeAlgFin1EquivPoly K (FreeAlgebra.ι K i) = Polynomial.X := by
  simp [freeAlgFin1EquivPoly]

@[simp]
lemma freeAlgFin1EquivPoly_symm_X (K : Type*) [CommSemiring K] :
    (freeAlgFin1EquivPoly K).symm Polynomial.X = FreeAlgebra.ι K 0 := by
  simp [freeAlgFin1EquivPoly]

lemma freeAlgFin1EquivPoly_evalWord {K : Type*} [CommSemiring K] (w : List (Fin 1)) :
    freeAlgFin1EquivPoly K (evalWord w) = Polynomial.X ^ w.length := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons a w ih =>
    rw [evalWord_cons, map_mul, freeAlgFin1EquivPoly_ι, ih, List.length_cons, pow_succ']

end FreeAlgFin1Equiv

/-! ### 2. Computable Dense Polynomial Arithmetic (`List K` via `listToPoly`) -/

section DensePolyList

lemma listToPoly_nil {R : Type*} [Semiring R] : listToPoly ([] : List R) = 0 := rfl

lemma listToPoly_cons {R : Type*} [Semiring R] (c : R) (cs : List R) :
    listToPoly (c :: cs) = Polynomial.C c + Polynomial.X * listToPoly cs := rfl

lemma listToPoly_singleton {R : Type*} [Semiring R] (c : R) :
    listToPoly [c] = Polynomial.C c := by
  rw [listToPoly_cons, listToPoly_nil, mul_zero, add_zero]

lemma listToPoly_zero_cons {R : Type*} [Semiring R] (cs : List R) :
    listToPoly (0 :: cs) = Polynomial.X * listToPoly cs := by
  rw [listToPoly_cons, Polynomial.C_0, zero_add]

lemma coeff_listToPoly {R : Type*} [Semiring R] (p : List R) (i : ℕ) :
    (listToPoly p).coeff i = p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    cases i with
    | zero =>
      rw [listToPoly_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, add_zero]
      rfl
    | succ i =>
      rw [listToPoly_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih i]
      rfl

def trimPoly {K : Type*} [Zero K] [DecidableEq K] (p : List K) : List K :=
  p.foldr (fun c acc => if acc.isEmpty && decide (c = 0) then [] else c :: acc) []

def polyAddRaw {K : Type*} [Add K] [Zero K] (p q : List K) : List K :=
  (List.range (max p.length q.length)).map fun i => p.getD i 0 + q.getD i 0

def polyAdd {K : Type*} [Add K] [Zero K] [DecidableEq K] (p q : List K) : List K :=
  trimPoly (polyAddRaw p q)

def polyNeg {K : Type*} [Neg K] [Zero K] [DecidableEq K] (p : List K) : List K :=
  trimPoly (p.map (- ·))

def polySub {K : Type*} [Add K] [Neg K] [Zero K] [DecidableEq K] (p q : List K) : List K :=
  polyAdd p (polyNeg q)

def polyScale {K : Type*} [Mul K] [Zero K] [DecidableEq K] (c : K) (p : List K) : List K :=
  trimPoly (p.map (c * ·))

def polyMul {K : Type*} [Add K] [Mul K] [Zero K] [DecidableEq K] (p q : List K) : List K :=
  p.foldr (fun c acc => polyAdd (polyScale c q) (0 :: acc)) []

def polyPow {K : Type*} [Add K] [Mul K] [Zero K] [One K] [DecidableEq K]
    (p : List K) (n : ℕ) : List K :=
  Nat.rec [1] (fun _ acc => polyMul p acc) n

def polyComp {K : Type*} [Add K] [Mul K] [Zero K] [DecidableEq K]
    (p f : List K) : List K :=
  p.foldr (fun c acc => polyAdd [c] (polyMul f acc)) []

def monomialList {K : Type*} [Zero K] [DecidableEq K] (d : ℕ) (c : K) : List K :=
  if c = 0 then [] else List.replicate d 0 ++ [c]

def rawToPolyList {K : Type*} [Add K] [Zero K] [DecidableEq K]
    (p : RawPoly (Fin 1) K) : List K :=
  p.foldl (fun acc t => polyAdd acc (monomialList t.1.length t.2)) []

def IsTrimmed {K : Type*} [Zero K] (p : List K) : Prop :=
  ∀ h : p ≠ [], p.getLast h ≠ 0

lemma isTrimmed_nil {K : Type*} [Zero K] : IsTrimmed ([] : List K) :=
  fun h => absurd rfl h

lemma getLast_eq_getLastD {α : Type*} (l : List α) (h : l ≠ []) (d : α) :
    l.getLast h = l.getLastD d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some]

lemma getLastD_eq_getD_length_sub_one {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.getD (l.length - 1) d := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have h1 : (a :: b :: bs).getLastD d = (b :: bs).getLastD d := by
        simp [List.getLastD_eq_getLast?]
      rw [h1, ih]
      simp [List.getD_eq_getElem?_getD]

lemma trimPoly_isTrimmed {K : Type*} [Zero K] [DecidableEq K] (p : List K) :
    IsTrimmed (trimPoly p) := by
  unfold trimPoly
  induction p with
  | nil => intro h; exact absurd rfl h
  | cons c cs ih =>
    rw [List.foldr_cons]
    set acc := cs.foldr (fun c acc => if acc.isEmpty && decide (c = 0) then [] else c :: acc) []
    by_cases hcond : (acc.isEmpty && decide (c = 0)) = true
    · rw [ite_eq_left hcond]
      intro h; exact absurd rfl h
    · rw [ite_eq_right hcond]
      cases hacc : acc with
      | nil =>
        simp only [hacc, List.isEmpty_nil, Bool.true_and, decide_eq_true_eq] at hcond
        intro _
        simpa using hcond
      | cons a as =>
        intro _
        rw [List.getLast_cons (List.cons_ne_nil a as)]
        have ih' := ih (hacc ▸ List.cons_ne_nil a as)
        simpa [hacc] using ih'

lemma listToPoly_trimPoly {K : Type*} [Semiring K] [DecidableEq K] (p : List K) :
    listToPoly (trimPoly p) = listToPoly p := by
  unfold trimPoly
  induction p with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldr_cons]
    set acc := cs.foldr (fun c acc => if acc.isEmpty && decide (c = 0) then [] else c :: acc) []
    by_cases hcond : (acc.isEmpty && decide (c = 0)) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hcond
      rw [listToPoly_cons, ← ih, hcond.1, hcond.2, listToPoly_nil, Polynomial.C_0, mul_zero,
        add_zero]
    · rw [ite_eq_right hcond, listToPoly_cons, listToPoly_cons, ih]

lemma listToPoly_polyAddRaw {K : Type*} [Semiring K] (p q : List K) :
    listToPoly (polyAddRaw p q) = listToPoly p + listToPoly q := by
  ext i
  rw [coeff_listToPoly, Polynomial.coeff_add, coeff_listToPoly, coeff_listToPoly]
  dsimp only [polyAddRaw]
  by_cases hi : i < max p.length q.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hp : p.length ≤ i := le_trans (le_max_left _ _) (not_lt.mp hi)
    have hq : q.length ≤ i := le_trans (le_max_right _ _) (not_lt.mp hi)
    simp [List.getD_eq_getElem?_getD, hi, hp, hq]

lemma listToPoly_polyAdd {K : Type*} [Semiring K] [DecidableEq K] (p q : List K) :
    listToPoly (polyAdd p q) = listToPoly p + listToPoly q := by
  rw [polyAdd, listToPoly_trimPoly, listToPoly_polyAddRaw]

lemma listToPoly_polyNeg {K : Type*} [Ring K] [DecidableEq K] (p : List K) :
    listToPoly (polyNeg p) = -listToPoly p := by
  rw [polyNeg, listToPoly_trimPoly]
  ext i
  rw [coeff_listToPoly, Polynomial.coeff_neg, coeff_listToPoly]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[i]? <;> simp

lemma listToPoly_polySub {K : Type*} [Ring K] [DecidableEq K] (p q : List K) :
    listToPoly (polySub p q) = listToPoly p - listToPoly q := by
  rw [polySub, listToPoly_polyAdd, listToPoly_polyNeg, sub_eq_add_neg]

lemma listToPoly_polyScale {K : Type*} [CommSemiring K] [DecidableEq K] (c : K) (p : List K) :
    listToPoly (polyScale c p) = Polynomial.C c * listToPoly p := by
  rw [polyScale, listToPoly_trimPoly]
  ext i
  rw [coeff_listToPoly, Polynomial.coeff_C_mul, coeff_listToPoly]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[i]? <;> simp

lemma listToPoly_polyMul {K : Type*} [CommSemiring K] [DecidableEq K] (p q : List K) :
    listToPoly (polyMul p q) = listToPoly p * listToPoly q := by
  unfold polyMul
  induction p with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    rw [List.foldr_cons, listToPoly_polyAdd, listToPoly_polyScale, listToPoly_zero_cons, ih,
      listToPoly_cons]
    ring

lemma listToPoly_polyPow {K : Type*} [CommSemiring K] [DecidableEq K] (p : List K) (n : ℕ) :
    listToPoly (polyPow p n) = (listToPoly p) ^ n := by
  induction n with
  | zero => simp [polyPow, listToPoly]
  | succ n ih =>
    change listToPoly (polyMul p (polyPow p n)) = (listToPoly p) ^ (n + 1)
    rw [listToPoly_polyMul, ih, pow_succ']

lemma listToPoly_polyComp {K : Type*} [CommSemiring K] [DecidableEq K] (p f : List K) :
    listToPoly (polyComp p f) = (listToPoly p).comp (listToPoly f) := by
  unfold polyComp
  induction p with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    rw [List.foldr_cons, listToPoly_polyAdd, listToPoly_singleton, listToPoly_polyMul, ih,
      listToPoly_cons, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.X_comp]

lemma listToPoly_monomialList {K : Type*} [Semiring K] [DecidableEq K] (d : ℕ) (c : K) :
    listToPoly (monomialList d c) = Polynomial.C c * Polynomial.X ^ d := by
  unfold monomialList
  split_ifs with hc
  · simp [hc, listToPoly]
  · induction d with
    | zero => simp [listToPoly]
    | succ d ih =>
      rw [List.replicate_succ, List.cons_append, listToPoly_zero_cons, ih, pow_succ',
        ← mul_assoc, ← mul_assoc, Polynomial.X_mul_C]

lemma listToPoly_rawToPolyList {K : Type*} [CommSemiring K] [DecidableEq K]
    (p : RawPoly (Fin 1) K) :
    listToPoly (rawToPolyList p) = freeAlgFin1EquivPoly K (evalRawPoly p) := by
  have hgen : ∀ (l : RawPoly (Fin 1) K) (acc : List K),
      listToPoly (l.foldl (fun acc t => polyAdd acc (monomialList t.1.length t.2)) acc) =
        listToPoly acc + freeAlgFin1EquivPoly K (evalRawPoly l) := by
    intro l
    induction l with
    | nil => intro acc; simp [evalRawPoly]
    | cons t ts ih =>
      intro acc
      rw [List.foldl_cons, ih, listToPoly_polyAdd, listToPoly_monomialList]
      simp only [evalRawPoly, List.map_cons, List.sum_cons, map_add,
        Algebra.smul_def, map_mul, AlgEquiv.commutes, Polynomial.algebraMap_eq,
        freeAlgFin1EquivPoly_evalWord]
      ring
  simpa [rawToPolyList, listToPoly_nil] using hgen p []

lemma natDegree_listToPoly_of_isTrimmed {K : Type*} [Semiring K] {p : List K}
    (hp : IsTrimmed p) (hne : p ≠ []) :
    (listToPoly p).natDegree = p.length - 1 ∧
    (listToPoly p).leadingCoeff = p.getLast hne := by
  have hnt : Nontrivial K := ⟨⟨p.getLast hne, 0, hp hne⟩⟩
  induction p with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil =>
      have hc : c ≠ 0 := hp hne
      simp [listToPoly]
    | cons a as =>
      have hcs_ne : a :: as ≠ [] := List.cons_ne_nil a as
      have hcs_trim : IsTrimmed (a :: as) := by
        intro h
        simpa [List.getLast_cons hcs_ne] using hp (List.cons_ne_nil c (a :: as))
      obtain ⟨hdeg, hlc⟩ := ih hcs_trim hcs_ne
      have hcs0 : listToPoly (a :: as) ≠ 0 := by
        intro h0
        have := congrArg Polynomial.leadingCoeff h0
        rw [hlc, Polynomial.leadingCoeff_zero] at this
        exact hcs_trim hcs_ne this
      have hlt : (Polynomial.C c).natDegree < (Polynomial.X * listToPoly (a :: as)).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_mul hcs0, hdeg]
        simp
      have hdeg_add : (Polynomial.C c + Polynomial.X * listToPoly (a :: as)).natDegree =
          (Polynomial.X * listToPoly (a :: as)).natDegree :=
        Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
      rw [listToPoly_cons, hdeg_add]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_X_mul hcs0, hdeg]
        simp
      · rw [Polynomial.leadingCoeff, hdeg_add, Polynomial.coeff_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_add,
          Polynomial.natDegree_X_mul hcs0, Polynomial.coeff_X_mul, ← Polynomial.leadingCoeff,
          hlc, List.getLast_cons hcs_ne]

lemma listToPoly_eq_zero_iff_trimPoly {K : Type*} [Semiring K] [DecidableEq K] (p : List K) :
    listToPoly p = 0 ↔ trimPoly p = [] := by
  rw [← listToPoly_trimPoly p]
  constructor
  · intro h
    by_contra hne
    obtain ⟨_, hlc⟩ := natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed p) hne
    rw [h, Polynomial.leadingCoeff_zero] at hlc
    exact trimPoly_isTrimmed p hne hlc.symm
  · intro h
    rw [h, listToPoly_nil]

lemma listToPoly_length_of_isTrimmed {K : Type*} [Semiring K] {p : List K}
    (hp : IsTrimmed p) (h0 : listToPoly p ≠ 0) :
    p.length = (listToPoly p).natDegree + 1 := by
  have hne : p ≠ [] := fun h => h0 (by simp [h, listToPoly])
  have hdeg := (natDegree_listToPoly_of_isTrimmed hp hne).1
  rw [hdeg]
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hne
  omega

lemma isTrimmed_eq_iff_listToPoly_eq {K : Type*} [Semiring K] {p q : List K}
    (hp : IsTrimmed p) (hq : IsTrimmed q) :
    p = q ↔ listToPoly p = listToPoly q := by
  constructor
  · rintro rfl; rfl
  · intro heq
    have hlen : p.length = q.length := by
      by_cases hp0 : listToPoly p = 0
      · have hq0 : listToPoly q = 0 := heq ▸ hp0
        have hp_nil : p = [] := by
          by_contra hne
          have hlc := (natDegree_listToPoly_of_isTrimmed hp hne).2
          rw [hp0, Polynomial.leadingCoeff_zero] at hlc
          exact hp hne hlc.symm
        have hq_nil : q = [] := by
          by_contra hne
          have hlc := (natDegree_listToPoly_of_isTrimmed hq hne).2
          rw [hq0, Polynomial.leadingCoeff_zero] at hlc
          exact hq hne hlc.symm
        simp [hp_nil, hq_nil]
      · have hq0 : listToPoly q ≠ 0 := heq ▸ hp0
        rw [listToPoly_length_of_isTrimmed hp hp0, listToPoly_length_of_isTrimmed hq hq0, heq]
    refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
    have := congrArg (fun r : Polynomial K => r.coeff i) heq
    simpa [coeff_listToPoly, List.getD_eq_getElem?_getD, hi₁, hi₂] using this

lemma trimPoly_eq_self_of_isTrimmed {K : Type*} [Semiring K] [DecidableEq K] {p : List K}
    (hp : IsTrimmed p) : trimPoly p = p :=
  (isTrimmed_eq_iff_listToPoly_eq (trimPoly_isTrimmed p) hp).mpr (listToPoly_trimPoly p)

lemma polyAdd_isTrimmed {K : Type*} [Add K] [Zero K] [DecidableEq K] (p q : List K) :
    IsTrimmed (polyAdd p q) := trimPoly_isTrimmed _

lemma polyNeg_isTrimmed {K : Type*} [Neg K] [Zero K] [DecidableEq K] (p : List K) :
    IsTrimmed (polyNeg p) := trimPoly_isTrimmed _

lemma polySub_isTrimmed {K : Type*} [Add K] [Neg K] [Zero K] [DecidableEq K] (p q : List K) :
    IsTrimmed (polySub p q) := trimPoly_isTrimmed _

lemma polyScale_isTrimmed {K : Type*} [Mul K] [Zero K] [DecidableEq K] (c : K) (p : List K) :
    IsTrimmed (polyScale c p) := trimPoly_isTrimmed _

lemma polyMul_isTrimmed {K : Type*} [Add K] [Mul K] [Zero K] [DecidableEq K] (p q : List K) :
    IsTrimmed (polyMul p q) := by
  cases p with
  | nil => intro h; exact absurd rfl h
  | cons c cs => exact polyAdd_isTrimmed _ _

section DensePolyComputable

variable {K : Type*} [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]

omit [EffectiveField K] in
lemma computable_trimPoly : Computable (trimPoly (K := K)) := by
  have hstep : Computable (fun p : List K × K × List K =>
      if p.2.2.isEmpty && decide (p.2.1 = 0) then ([] : List K) else p.2.1 :: p.2.2) := by
    have hc : Computable (fun p : List K × K × List K => p.2.1) :=
      Computable.fst.comp Computable.snd
    have hacc : Computable (fun p : List K × K × List K => p.2.2) :=
      Computable.snd.comp Computable.snd
    have hemp := Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hacc) (Computable.const 0)
    have hzero := Primrec.eq.decide.to_comp.comp hc (Computable.const (0 : K))
    have hcond := Computable.cond hemp hzero (Computable.const false)
    refine (Computable.cond hcond (Computable.const ([] : List K))
      (Computable.list_cons.comp hc hacc)).of_eq fun p => ?_
    cases h : p.2.2 <;> by_cases hc0 : p.2.1 = 0 <;> simp [hc0]
  exact (computable_list_foldr _ (Computable.id : Computable (fun p : List K => p))
    (Computable.const ([] : List K)) hstep).of_eq fun _ => rfl

private lemma computable_polyAddRaw : Computable₂ (polyAddRaw (K := K)) := by
  have hlen : Computable (fun p : List K × List K => max p.1.length p.2.length) :=
    Primrec.nat_max.to_comp.comp
      (Computable.list_length.comp (Computable.fst : Computable (fun p : List K × List K => p.1)))
      (Computable.list_length.comp (Computable.snd : Computable (fun p : List K × List K => p.2)))
  have hget1 := computable_list_getD
    (Computable.fst.comp (Computable.fst : Computable (fun q : (List K × List K) × ℕ => q.1)))
    (Computable.snd : Computable (fun q : (List K × List K) × ℕ => q.2))
    (Computable.const (0 : K))
  have hget2 := computable_list_getD
    (Computable.snd.comp (Computable.fst : Computable (fun q : (List K × List K) × ℕ => q.1)))
    (Computable.snd : Computable (fun q : (List K × List K) × ℕ => q.2))
    (Computable.const (0 : K))
  have hadd := EffectiveField.computable_add.comp hget1 hget2
  exact (computable_list_map _ (computable_list_range.comp hlen) hadd).to₂.of_eq fun _ => rfl

lemma computable_polyAdd : Computable₂ (polyAdd (K := K)) :=
  (computable_trimPoly.comp computable_polyAddRaw).to₂.of_eq fun _ => rfl

lemma computable_polyNeg : Computable (polyNeg (K := K)) :=
  (computable_trimPoly.comp
    (computable_list_map _ (Computable.id : Computable (fun p : List K => p))
      (EffectiveField.computable_neg.comp (Computable.snd : Computable (fun q : List K × K => q.2))))).of_eq
    fun _ => rfl

lemma computable_polySub : Computable₂ (polySub (K := K)) :=
  (computable_polyAdd.comp (Computable.fst : Computable (fun p : List K × List K => p.1))
    (computable_polyNeg.comp (Computable.snd : Computable (fun p : List K × List K => p.2)))).to₂.of_eq
    fun _ => rfl

lemma computable_polyScale : Computable₂ (polyScale (K := K)) :=
  (computable_trimPoly.comp
    (computable_list_map _ (Computable.snd : Computable (fun p : K × List K => p.2))
      (EffectiveField.computable_mul.comp
        (Computable.fst.comp (Computable.fst : Computable (fun q : (K × List K) × K => q.1)))
        (Computable.snd : Computable (fun q : (K × List K) × K => q.2))))).to₂.of_eq
    fun _ => rfl

lemma computable_polyMul : Computable₂ (polyMul (K := K)) := by
  have hq : Computable (fun q : (List K × List K) × K × List K => q.1.2) :=
    Computable.snd.comp Computable.fst
  have hc : Computable (fun q : (List K × List K) × K × List K => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hacc : Computable (fun q : (List K × List K) × K × List K => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep := computable_polyAdd.comp (computable_polyScale.comp hc hq)
    (Computable.list_cons.comp (Computable.const (0 : K)) hacc)
  exact (computable_list_foldr _ (Computable.fst : Computable (fun p : List K × List K => p.1))
    (Computable.const ([] : List K)) hstep).to₂.of_eq fun _ => rfl

lemma computable_polyPow : Computable₂ (polyPow (K := K)) := by
  have hstep := computable_polyMul.comp
    (Computable.fst.comp (Computable.fst : Computable (fun q : (List K × ℕ) × ℕ × List K => q.1)))
    (Computable.snd.comp (Computable.snd : Computable (fun q : (List K × ℕ) × ℕ × List K => q.2)))
  exact (Computable.nat_rec (Computable.snd : Computable (fun p : List K × ℕ => p.2))
    (Computable.const ([1] : List K)) hstep.to₂).to₂.of_eq fun _ => rfl

lemma computable_polyComp : Computable₂ (polyComp (K := K)) := by
  have hf : Computable (fun q : (List K × List K) × K × List K => q.1.2) :=
    Computable.snd.comp Computable.fst
  have hc : Computable (fun q : (List K × List K) × K × List K => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hacc : Computable (fun q : (List K × List K) × K × List K => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep := computable_polyAdd.comp
    (Computable.list_cons.comp hc (Computable.const ([] : List K)))
    (computable_polyMul.comp hf hacc)
  exact (computable_list_foldr _ (Computable.fst : Computable (fun p : List K × List K => p.1))
    (Computable.const ([] : List K)) hstep).to₂.of_eq fun _ => rfl

omit [EffectiveField K] in
lemma computable_monomialList : Computable₂ (monomialList (K := K)) := by
  have hd : Computable (fun p : ℕ × K => p.1) := Computable.fst
  have hc : Computable (fun p : ℕ × K => p.2) := Computable.snd
  have hzero := Primrec.eq.decide.to_comp.comp hc (Computable.const (0 : K))
  have hrep : Computable (fun p : ℕ × K => List.replicate p.1 (0 : K)) :=
    (Computable.nat_rec hd (Computable.const ([] : List K))
      (Computable.list_cons.comp (Computable.const (0 : K))
        (Computable.snd.comp (Computable.snd : Computable (fun q : (ℕ × K) × ℕ × List K => q.2)))).to₂).of_eq
      fun p => by
        induction p.1 with
        | zero => rfl
        | succ n ih => exact congrArg ((0 : K) :: ·) ih
  have happ := Computable.list_append.comp hrep
    (Computable.list_cons.comp hc (Computable.const ([] : List K)))
  exact (Computable.cond hzero (Computable.const ([] : List K)) happ).to₂.of_eq fun p => by
    dsimp only [monomialList]
    by_cases h : p.2 = 0 <;> simp [h]

lemma computable_rawToPolyList : Computable (rawToPolyList (K := K)) := by
  have hacc : Computable (fun q : RawPoly (Fin 1) K × List K × (List (Fin 1) × K) => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hlen : Computable (fun q : RawPoly (Fin 1) K × List K × (List (Fin 1) × K) => q.2.2.1.length) :=
    Computable.list_length.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hc : Computable (fun q : RawPoly (Fin 1) K × List K × (List (Fin 1) × K) => q.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hstep := computable_polyAdd.comp hacc (computable_monomialList.comp hlen hc)
  exact (computable_list_foldl _ (Computable.id : Computable (fun p : RawPoly (Fin 1) K => p))
    (Computable.const ([] : List K)) hstep).of_eq fun _ => rfl

end DensePolyComputable

end DensePolyList

/-! ### 3. Computable Euclidean Division & Extended GCD (`polyDivMod`, `polyBezout`) -/

section PolyDivAndBezout

def polyDivStep {K : Type*} [Field K] [DecidableEq K] (b' : List K) (invLc : K)
    (st : List K × List K) : List K × List K :=
  let r := trimPoly st.2
  if r.length < b'.length then (st.1, r)
  else
    let shift := r.length - b'.length
    let c := r.getLastD 0 * invLc
    let term := List.replicate shift 0 ++ [c]
    let sub := List.replicate shift 0 ++ polyScale c b'
    (polyAdd st.1 term, polySub r sub)

def polyDivMod {K : Type*} [Field K] [DecidableEq K] (a b : List K) : List K × List K :=
  let b' := trimPoly b
  if b'.isEmpty then ([], trimPoly a)
  else
    let invLc := (b'.getLastD 0)⁻¹
    Nat.rec (motive := fun _ => List K × List K)
      ([], trimPoly a) (fun _ st => polyDivStep b' invLc st) (trimPoly a).length

lemma listToPoly_replicate_zero_append {K : Type*} [Semiring K] (d : ℕ) (p : List K) :
    listToPoly (List.replicate d 0 ++ p) = Polynomial.X ^ d * listToPoly p := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, listToPoly_zero_cons, ih, pow_succ', ← mul_assoc]

private lemma polyDivStep_inv {K : Type*} [Field K] [DecidableEq K]
    {b' a : List K} (hb' : IsTrimmed b') (hb'_ne : b' ≠ [])
    {st : List K × List K} (hst1 : IsTrimmed st.1)
    (heq : listToPoly st.1 * listToPoly b' + listToPoly st.2 = listToPoly a) :
    let invLc := (b'.getLastD 0)⁻¹
    let st' := polyDivStep b' invLc st
    listToPoly st'.1 * listToPoly b' + listToPoly st'.2 = listToPoly a ∧
    IsTrimmed st'.1 ∧ IsTrimmed st'.2 ∧
    (st'.2.length < b'.length ∨ st'.2.length < (trimPoly st.2).length) := by
  dsimp only [polyDivStep]
  set invLc := (b'.getLastD 0)⁻¹
  set r := trimPoly st.2
  by_cases hlt : r.length < b'.length
  · rw [ite_eq_left hlt]
    refine ⟨?_, hst1, trimPoly_isTrimmed st.2, Or.inl hlt⟩
    simpa [r, listToPoly_trimPoly] using heq
  · rw [ite_eq_right hlt]
    have hle : b'.length ≤ r.length := Nat.le_of_not_lt hlt
    have hb_pos : 0 < b'.length := List.length_pos_of_ne_nil hb'_ne
    have hr_ne : r ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le hb_pos hle)
    set shift := r.length - b'.length
    set c := r.getLastD 0 * invLc
    set term := List.replicate shift 0 ++ [c]
    set sub := List.replicate shift 0 ++ polyScale c b'
    have heq' : listToPoly (polyAdd st.1 term) * listToPoly b' + listToPoly (polySub r sub) =
        listToPoly a := by
      rw [listToPoly_polyAdd, listToPoly_polySub, listToPoly_replicate_zero_append,
        listToPoly_singleton, listToPoly_replicate_zero_append, listToPoly_polyScale]
      calc (listToPoly st.1 + Polynomial.X ^ shift * Polynomial.C c) * listToPoly b' +
            (listToPoly r - Polynomial.X ^ shift * (Polynomial.C c * listToPoly b'))
          = listToPoly st.1 * listToPoly b' + listToPoly r := by ring
        _ = listToPoly a := by simpa [r, listToPoly_trimPoly] using heq
    refine ⟨heq', polyAdd_isTrimmed _ _, polySub_isTrimmed r sub, ?_⟩
    right
    set r' := polySub r sub
    by_cases hr'0 : r' = []
    · rw [hr'0, List.length_nil]
      exact lt_of_lt_of_le hb_pos hle
    · have hr'_trim : IsTrimmed r' := polySub_isTrimmed r sub
      have hdeg_r : (listToPoly r).natDegree = r.length - 1 :=
        (natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed st.2) hr_ne).1
      have hdeg_b : (listToPoly b').natDegree = b'.length - 1 :=
        (natDegree_listToPoly_of_isTrimmed hb' hb'_ne).1
      have hlc_b : (listToPoly b').leadingCoeff = b'.getLastD 0 := by
        rw [(natDegree_listToPoly_of_isTrimmed hb' hb'_ne).2, getLast_eq_getLastD]
      have hlc_r : (listToPoly r).leadingCoeff = r.getLastD 0 := by
        rw [(natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed st.2) hr_ne).2,
          getLast_eq_getLastD]
      have hsub_eq : listToPoly sub = (Polynomial.C c * Polynomial.X ^ shift) * listToPoly b' := by
        dsimp only [sub]
        rw [listToPoly_replicate_zero_append, listToPoly_polyScale]
        ring
      have hlc_b_nz : (listToPoly b').leadingCoeff ≠ 0 := by
        rw [(natDegree_listToPoly_of_isTrimmed hb' hb'_ne).2]
        exact hb' hb'_ne
      have hc_eq : c = (listToPoly r).leadingCoeff * (listToPoly b').leadingCoeff⁻¹ := by
        simp [c, invLc, hlc_r, hlc_b]
      have hc_nz : c ≠ 0 := by
        rw [hc_eq]
        refine mul_ne_zero ?_ (inv_ne_zero hlc_b_nz)
        rw [(natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed st.2) hr_ne).2]
        exact trimPoly_isTrimmed st.2 hr_ne
      have hdeg_sub : (listToPoly sub).natDegree = r.length - 1 := by
        have hcx_nz : Polynomial.C c * Polynomial.X ^ shift ≠ 0 := by
          simp [hc_nz]
        have hb0 : listToPoly b' ≠ 0 := fun h => hlc_b_nz (by simp [h])
        rw [hsub_eq, Polynomial.natDegree_mul hcx_nz hb0,
          Polynomial.natDegree_C_mul_X_pow shift c hc_nz, hdeg_b]
        omega
      have hcoeff_top : (listToPoly r').coeff (r.length - 1) = 0 := by
        dsimp only [r']
        rw [listToPoly_polySub, Polynomial.coeff_sub]
        have h1 : (listToPoly r).coeff (r.length - 1) = r.getLastD 0 := by
          rw [← hdeg_r, Polynomial.coeff_natDegree, hlc_r]
        have h2 : (listToPoly sub).coeff (r.length - 1) = r.getLastD 0 := by
          have hsub_eq2 : listToPoly sub = Polynomial.C c * (Polynomial.X ^ shift * listToPoly b') := by
            rw [hsub_eq]; ring
          rw [hsub_eq2, Polynomial.coeff_C_mul]
          have hidx : r.length - 1 = (listToPoly b').natDegree + shift := by rw [hdeg_b]; omega
          rw [hidx, mul_comm (Polynomial.X ^ shift), Polynomial.coeff_mul_X_pow,
            Polynomial.coeff_natDegree, hlc_b]
          have hgl : b'.getLastD 0 ≠ 0 := by rw [← hlc_b]; exact hlc_b_nz
          change (r.getLastD 0 * (b'.getLastD 0)⁻¹) * b'.getLastD 0 = r.getLastD 0
          rw [mul_assoc, inv_mul_cancel₀ hgl, mul_one]
        rw [h1, h2, sub_self]
      have hr'_nz : listToPoly r' ≠ 0 := by
        intro h0
        exact hr'0 ((isTrimmed_eq_iff_listToPoly_eq hr'_trim isTrimmed_nil).mpr (by simpa [listToPoly] using h0))
      have hr'_len : r'.length ≤ r.length := by
        rw [listToPoly_length_of_isTrimmed hr'_trim hr'_nz]
        have hdeg_lt : (listToPoly r').natDegree ≤ r.length - 1 := by
          have hle_max : (listToPoly r').natDegree ≤ max (listToPoly r).natDegree (listToPoly sub).natDegree := by
            dsimp only [r']
            rw [listToPoly_polySub]
            exact Polynomial.natDegree_sub_le _ _
          rw [hdeg_r, hdeg_sub, max_self] at hle_max
          exact hle_max
        have hr_pos : 0 < r.length := lt_of_lt_of_le hb_pos hle
        omega
      have hr'_ne_top : r'.length ≠ r.length := by
        intro heq_len
        have hdeg_eq : (listToPoly r').natDegree = r.length - 1 := by
          rw [(natDegree_listToPoly_of_isTrimmed hr'_trim hr'0).1, heq_len]
        have hlc_nz : (listToPoly r').leadingCoeff ≠ 0 := by
          rw [(natDegree_listToPoly_of_isTrimmed hr'_trim hr'0).2]
          exact hr'_trim hr'0
        rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_top] at hlc_nz
        exact hlc_nz rfl
      change r'.length < r.length
      omega

lemma polyDivMod_spec {K : Type*} [Field K] [DecidableEq K] (a b : List K)
    (hb : listToPoly b ≠ 0) :
    let qr := polyDivMod a b
    listToPoly qr.1 = listToPoly a / listToPoly b ∧
    listToPoly qr.2 = listToPoly a % listToPoly b ∧
    IsTrimmed qr.1 ∧ IsTrimmed qr.2 := by
  have hb'_ne : trimPoly b ≠ [] := fun h => hb ((listToPoly_eq_zero_iff_trimPoly b).mpr h)
  have hb'_empty : (trimPoly b).isEmpty = false := by
    cases h : trimPoly b with
    | nil => exact absurd h hb'_ne
    | cons _ _ => rfl
  have hsteps : ∀ k : ℕ,
      let st := Nat.rec (motive := fun _ => List K × List K)
        ([], trimPoly a) (fun _ st => polyDivStep (trimPoly b) ((trimPoly b).getLastD 0)⁻¹ st) k
      listToPoly st.1 * listToPoly (trimPoly b) + listToPoly st.2 = listToPoly a ∧
      IsTrimmed st.1 ∧ IsTrimmed st.2 ∧
      (st.2.length < (trimPoly b).length ∨ st.2.length + k ≤ (trimPoly a).length) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, isTrimmed_nil, trimPoly_isTrimmed a, Or.inr (by simp)⟩
      simp [listToPoly_nil, listToPoly_trimPoly]
    | succ k ih =>
      obtain ⟨heq, htrim1, htrim2, hlen⟩ := ih
      obtain ⟨heq', htrim1', htrim2', hlen'⟩ := polyDivStep_inv (trimPoly_isTrimmed b) hb'_ne htrim1 heq
      refine ⟨heq', htrim1', htrim2', ?_⟩
      change (polyDivStep (trimPoly b) ((trimPoly b).getLastD 0)⁻¹ _).2.length < (trimPoly b).length ∨
        (polyDivStep (trimPoly b) ((trimPoly b).getLastD 0)⁻¹ _).2.length + (k + 1) ≤ (trimPoly a).length
      rcases hlen' with h1 | h1
      · exact Or.inl h1
      · rw [trimPoly_eq_self_of_isTrimmed htrim2] at h1
        rcases hlen with h2 | h2
        · exact Or.inl (lt_trans h1 h2)
        · right; omega
  have hfinal := hsteps (trimPoly a).length
  dsimp only at hfinal
  obtain ⟨heq, htrim1, htrim2, hlen⟩ := hfinal
  set qr := Nat.rec (motive := fun _ => List K × List K)
    ([], trimPoly a) (fun _ st => polyDivStep (trimPoly b) ((trimPoly b).getLastD 0)⁻¹ st) (trimPoly a).length
  have hqr_eq : polyDivMod a b = qr := by
    dsimp only [polyDivMod]
    rw [hb'_empty]
    rfl
  rw [hqr_eq]
  rw [listToPoly_trimPoly b] at heq
  have hlt : qr.2.length < (trimPoly b).length := by
    rcases hlen with h | h
    · exact h
    · have hb_pos : 0 < (trimPoly b).length := List.length_pos_of_ne_nil hb'_ne
      have h0 : qr.2.length = 0 := by omega
      omega
  have hdeg_lt : (listToPoly qr.2).degree < (listToPoly b).degree := by
    rw [← listToPoly_trimPoly b]
    by_cases hqr0 : qr.2 = []
    · rw [hqr0, listToPoly_nil, Polynomial.degree_zero]
      have hb0' : listToPoly (trimPoly b) ≠ 0 := by rwa [listToPoly_trimPoly]
      exact WithBot.bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hb0')
    · have hqr0' : listToPoly qr.2 ≠ 0 := fun h =>
        hqr0 ((isTrimmed_eq_iff_listToPoly_eq htrim2 isTrimmed_nil).mpr (by simpa [listToPoly] using h))
      have hb0' : listToPoly (trimPoly b) ≠ 0 := by rwa [listToPoly_trimPoly]
      rw [Polynomial.degree_eq_natDegree hqr0', Polynomial.degree_eq_natDegree hb0']
      have h1 := (natDegree_listToPoly_of_isTrimmed htrim2 hqr0).1
      have h2 := (natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed b) hb'_ne).1
      have hqr_pos : 0 < qr.2.length := List.length_pos_of_ne_nil hqr0
      have hnat_lt : (listToPoly qr.2).natDegree < (listToPoly (trimPoly b)).natDegree := by
        rw [h1, h2]
        omega
      exact WithBot.coe_lt_coe.mpr hnat_lt
  have hq_eq : listToPoly qr.1 = listToPoly a / listToPoly b := by
    by_contra hne
    have hdiff_nz : listToPoly qr.1 - listToPoly a / listToPoly b ≠ 0 := sub_ne_zero.mpr hne
    have hmul_eq : (listToPoly qr.1 - listToPoly a / listToPoly b) * listToPoly b =
        listToPoly a % listToPoly b - listToPoly qr.2 := by
      have hdiv := EuclideanDomain.div_add_mod (listToPoly a) (listToPoly b)
      linear_combination heq - hdiv
    have hdeg_ge : (listToPoly b).degree ≤
        ((listToPoly qr.1 - listToPoly a / listToPoly b) * listToPoly b).degree := by
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ (listToPoly qr.1 - listToPoly a / listToPoly b).degree :=
        Polynomial.zero_le_degree_iff.mpr hdiff_nz
      calc (listToPoly b).degree = 0 + (listToPoly b).degree := (zero_add _).symm
        _ ≤ (listToPoly qr.1 - listToPoly a / listToPoly b).degree + (listToPoly b).degree :=
            add_le_add_left h0 _
    have hdeg_mod : (listToPoly a % listToPoly b).degree < (listToPoly b).degree :=
      Polynomial.degree_mod_lt (listToPoly a) hb
    have hdeg_sub : (listToPoly a % listToPoly b - listToPoly qr.2).degree < (listToPoly b).degree :=
      (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdeg_mod hdeg_lt)
    rw [hmul_eq] at hdeg_ge
    exact absurd (lt_of_le_of_lt hdeg_ge hdeg_sub) (lt_irrefl _)
  have hr_eq : listToPoly qr.2 = listToPoly a % listToPoly b := by
    have hdiv := EuclideanDomain.div_add_mod (listToPoly a) (listToPoly b)
    rw [← hq_eq] at hdiv
    linear_combination heq - hdiv
  exact ⟨hq_eq, hr_eq, htrim1, htrim2⟩

lemma listToPoly_polyDivMod_fst {K : Type*} [Field K] [DecidableEq K] (a b : List K)
    (hb : listToPoly b ≠ 0) :
    listToPoly (polyDivMod a b).1 = listToPoly a / listToPoly b :=
  (polyDivMod_spec a b hb).1

lemma listToPoly_polyDivMod_snd {K : Type*} [Field K] [DecidableEq K] (a b : List K)
    (hb : listToPoly b ≠ 0) :
    listToPoly (polyDivMod a b).2 = listToPoly a % listToPoly b :=
  (polyDivMod_spec a b hb).2.1

/-! #### Extended Euclidean Algorithm (`polyBezout`) -/

abbrev BezoutState (K : Type*) :=
  (List K × List K × List K) × (List K × List K × List K)

def polyBezoutStep {K : Type*} [Field K] [DecidableEq K] (st : BezoutState K) : BezoutState K :=
  let r₁ := trimPoly st.2.1
  if r₁.isEmpty then st
  else
    let qr := polyDivMod st.1.1 r₁
    (st.2, (qr.2, polySub st.1.2.1 (polyMul qr.1 st.2.2.1),
      polySub st.1.2.2 (polyMul qr.1 st.2.2.2)))

def polyBezout {K : Type*} [Field K] [DecidableEq K] (a b : List K) :
    List K × List K × List K × List K :=
  let a' := trimPoly a
  let b' := trimPoly b
  let init : BezoutState K := ((a', [1], []), (b', [], [1]))
  let fin := Nat.rec (motive := fun _ => BezoutState K) init (fun _ => polyBezoutStep) (b'.length + 1)
  let r₀ := trimPoly fin.1.1
  if r₀.isEmpty then ([1], [], [], [1])
  else
    let invLc := (r₀.getLastD 0)⁻¹
    (polyScale invLc fin.1.2.1, polyScale invLc fin.1.2.2, fin.2.2.1, fin.2.2.2)

private lemma polyBezoutStep_inv {K : Type*} [Field K] [DecidableEq K]
    (A B : Polynomial K) {st : BezoutState K}
    (hr0 : listToPoly st.1.1 = listToPoly st.1.2.1 * A + listToPoly st.1.2.2 * B)
    (hr1 : listToPoly st.2.1 = listToPoly st.2.2.1 * A + listToPoly st.2.2.2 * B)
    (hdet : IsUnit (listToPoly st.1.2.1 * listToPoly st.2.2.2 -
        listToPoly st.1.2.2 * listToPoly st.2.2.1))
    (htrim1 : IsTrimmed st.2.1) :
    let st' := polyBezoutStep st
    listToPoly st'.1.1 = listToPoly st'.1.2.1 * A + listToPoly st'.1.2.2 * B ∧
    listToPoly st'.2.1 = listToPoly st'.2.2.1 * A + listToPoly st'.2.2.2 * B ∧
    IsUnit (listToPoly st'.1.2.1 * listToPoly st'.2.2.2 -
      listToPoly st'.1.2.2 * listToPoly st'.2.2.1) ∧
    IsTrimmed st'.2.1 ∧
    (st'.2.1 = [] ∨ st'.2.1.length < st.2.1.length) := by
  dsimp only [polyBezoutStep]
  by_cases hemp : (trimPoly st.2.1).isEmpty = true
  · rw [ite_eq_left hemp]
    have hnil : st.2.1 = [] := by
      rw [trimPoly_eq_self_of_isTrimmed htrim1] at hemp
      exact List.isEmpty_iff.mp hemp
    exact ⟨hr0, hr1, hdet, htrim1, Or.inl hnil⟩
  · rw [ite_eq_right hemp]
    have hemp_f : (trimPoly st.2.1).isEmpty = false := Bool.eq_false_iff.mpr hemp
    have hr1_ne : trimPoly st.2.1 ≠ [] := fun h => by simp [h] at hemp_f
    have hr1_nz : listToPoly (trimPoly st.2.1) ≠ 0 := by
      intro h0
      exact hr1_ne ((listToPoly_eq_zero_iff_trimPoly st.2.1).mp (by rwa [← listToPoly_trimPoly]))
    obtain ⟨hq, hr, _, htrim_r⟩ := polyDivMod_spec st.1.1 (trimPoly st.2.1) hr1_nz
    set qr := polyDivMod st.1.1 (trimPoly st.2.1)
    have hrem : listToPoly qr.2 = listToPoly st.1.1 - listToPoly qr.1 * listToPoly st.2.1 := by
      have hdiv := EuclideanDomain.div_add_mod (listToPoly st.1.1) (listToPoly (trimPoly st.2.1))
      rw [← hq, ← hr, listToPoly_trimPoly] at hdiv
      linear_combination hdiv
    refine ⟨hr1, ?_, ?_, htrim_r, ?_⟩
    · rw [hrem, listToPoly_polySub, listToPoly_polyMul, listToPoly_polySub, listToPoly_polyMul,
        hr0, hr1]
      ring
    · rw [listToPoly_polySub, listToPoly_polyMul, listToPoly_polySub, listToPoly_polyMul]
      have hid : listToPoly st.2.2.1 * (listToPoly st.1.2.2 - listToPoly qr.1 * listToPoly st.2.2.2) -
          listToPoly st.2.2.2 * (listToPoly st.1.2.1 - listToPoly qr.1 * listToPoly st.2.2.1) =
          -(listToPoly st.1.2.1 * listToPoly st.2.2.2 - listToPoly st.1.2.2 * listToPoly st.2.2.1) := by
        ring
      rw [hid]
      exact hdet.neg
    · by_cases hnil : qr.2 = []
      · exact Or.inl hnil
      · right
        have hqr2_nz : listToPoly qr.2 ≠ 0 := fun h0 =>
          hnil ((isTrimmed_eq_iff_listToPoly_eq htrim_r isTrimmed_nil).mpr (by simpa [listToPoly] using h0))
        have hr1_nz' : listToPoly st.2.1 ≠ 0 := by rwa [← listToPoly_trimPoly]
        have hlt_deg : (listToPoly qr.2).degree < (listToPoly st.2.1).degree := by
          rw [hr, listToPoly_trimPoly]
          exact Polynomial.degree_mod_lt _ hr1_nz'
        rw [Polynomial.degree_eq_natDegree hqr2_nz, Polynomial.degree_eq_natDegree hr1_nz'] at hlt_deg
        have hlt_nat : (listToPoly qr.2).natDegree < (listToPoly st.2.1).natDegree :=
          WithBot.coe_lt_coe.mp hlt_deg
        rw [listToPoly_length_of_isTrimmed htrim_r hqr2_nz,
          listToPoly_length_of_isTrimmed htrim1 hr1_nz']
        omega

lemma polyBezout_spec {K : Type*} [Field K] [DecidableEq K] (a b : List K)
    (hab : listToPoly a ≠ 0 ∨ listToPoly b ≠ 0) :
    let (s, t, u, v) := polyBezout a b
    let A := listToPoly a
    let B := listToPoly b
    let S := listToPoly s
    let T := listToPoly t
    let U := listToPoly u
    let V := listToPoly v
    (S * A + T * B).Monic ∧
    U * A + V * B = 0 ∧
    IsUnit (S * V - T * U) := by
  set a' := trimPoly a
  set b' := trimPoly b
  set init : BezoutState K := ((a', [1], []), (b', [], [1]))
  have hsteps : ∀ k : ℕ,
      let st := Nat.rec (motive := fun _ => BezoutState K) init (fun _ => polyBezoutStep) k
      listToPoly st.1.1 = listToPoly st.1.2.1 * listToPoly a + listToPoly st.1.2.2 * listToPoly b ∧
      listToPoly st.2.1 = listToPoly st.2.2.1 * listToPoly a + listToPoly st.2.2.2 * listToPoly b ∧
      IsUnit (listToPoly st.1.2.1 * listToPoly st.2.2.2 -
        listToPoly st.1.2.2 * listToPoly st.2.2.1) ∧
      IsTrimmed st.2.1 ∧
      (st.2.1 = [] ∨ st.2.1.length + k ≤ b'.length) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, trimPoly_isTrimmed b, Or.inr (by simp [init, b'])⟩
      · simp [init, a', listToPoly_trimPoly, listToPoly_singleton, listToPoly_nil]
      · simp [init, b', listToPoly_trimPoly, listToPoly_singleton, listToPoly_nil]
      · simp [init, listToPoly_singleton, listToPoly_nil]
    | succ k ih =>
      obtain ⟨h1, h2, hdet, htrim, hlen⟩ := ih
      obtain ⟨h1', h2', hdet', htrim', hlen'⟩ :=
        polyBezoutStep_inv (listToPoly a) (listToPoly b) h1 h2 hdet htrim
      refine ⟨h1', h2', hdet', htrim', ?_⟩
      change (polyBezoutStep (Nat.rec init (fun _ => polyBezoutStep) k)).2.1 = [] ∨
        (polyBezoutStep (Nat.rec init (fun _ => polyBezoutStep) k)).2.1.length + (k + 1) ≤ b'.length
      rcases hlen' with hnil | hlt
      · exact Or.inl hnil
      · rcases hlen with hnil0 | hle
        · rw [hnil0, List.length_nil] at hlt
          omega
        · right; omega
  have hfinal := hsteps (b'.length + 1)
  dsimp only at hfinal
  set fin := Nat.rec (motive := fun _ => BezoutState K) init (fun _ => polyBezoutStep) (b'.length + 1)
  obtain ⟨h1, h2, hdet, _, hlen⟩ := hfinal
  have hfin2_nil : fin.2.1 = [] := by
    rcases hlen with h | h
    · exact h
    · omega
  have h2_zero : listToPoly fin.2.2.1 * listToPoly a + listToPoly fin.2.2.2 * listToPoly b = 0 := by
    rw [← h2, hfin2_nil, listToPoly_nil]
  have hr0_nz : listToPoly fin.1.1 ≠ 0 := by
    intro h0
    have hA0 : (listToPoly fin.1.2.1 * listToPoly fin.2.2.2 -
        listToPoly fin.1.2.2 * listToPoly fin.2.2.1) * listToPoly a = 0 := by
      calc (listToPoly fin.1.2.1 * listToPoly fin.2.2.2 -
              listToPoly fin.1.2.2 * listToPoly fin.2.2.1) * listToPoly a
          = listToPoly fin.2.2.2 * (listToPoly fin.1.2.1 * listToPoly a + listToPoly fin.1.2.2 * listToPoly b) -
            listToPoly fin.1.2.2 * (listToPoly fin.2.2.1 * listToPoly a + listToPoly fin.2.2.2 * listToPoly b) := by ring
        _ = 0 := by rw [← h1, h0, h2_zero, mul_zero, mul_zero, sub_zero]
    have hB0 : (listToPoly fin.1.2.1 * listToPoly fin.2.2.2 -
        listToPoly fin.1.2.2 * listToPoly fin.2.2.1) * listToPoly b = 0 := by
      calc (listToPoly fin.1.2.1 * listToPoly fin.2.2.2 -
              listToPoly fin.1.2.2 * listToPoly fin.2.2.1) * listToPoly b
          = -listToPoly fin.2.2.1 * (listToPoly fin.1.2.1 * listToPoly a + listToPoly fin.1.2.2 * listToPoly b) +
            listToPoly fin.1.2.1 * (listToPoly fin.2.2.1 * listToPoly a + listToPoly fin.2.2.2 * listToPoly b) := by ring
        _ = 0 := by rw [← h1, h0, h2_zero, mul_zero, mul_zero, add_zero]
    rcases hab with ha | hb
    · exact ha (hdet.mul_right_eq_zero.mp hA0)
    · exact hb (hdet.mul_right_eq_zero.mp hB0)
  have hr0_ne : trimPoly fin.1.1 ≠ [] := fun h =>
    hr0_nz ((listToPoly_eq_zero_iff_trimPoly _).mpr h)
  have hr0_empty : (trimPoly fin.1.1).isEmpty = false := by
    cases h : trimPoly fin.1.1 with
    | nil => exact absurd h hr0_ne
    | cons _ _ => rfl
  dsimp only [polyBezout]
  change (let (s, t, u, v) :=
    if (trimPoly fin.1.1).isEmpty then ([1], [], [], [1])
    else
      let invLc := ((trimPoly fin.1.1).getLastD 0)⁻¹
      (polyScale invLc fin.1.2.1, polyScale invLc fin.1.2.2, fin.2.2.1, fin.2.2.2); _)
  rw [hr0_empty, ite_eq_right Bool.false_ne_true]
  dsimp only
  set invLc := ((trimPoly fin.1.1).getLastD 0)⁻¹
  have hlc_eq : (listToPoly fin.1.1).leadingCoeff = (trimPoly fin.1.1).getLastD 0 := by
    rw [← listToPoly_trimPoly fin.1.1, (natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed _) hr0_ne).2,
      getLast_eq_getLastD]
  have hlc_nz : (trimPoly fin.1.1).getLastD 0 ≠ 0 := by
    rw [← hlc_eq]
    exact Polynomial.leadingCoeff_ne_zero.mpr hr0_nz
  have hinv_nz : invLc ≠ 0 := inv_ne_zero hlc_nz
  refine ⟨?_, h2_zero, ?_⟩
  · rw [listToPoly_polyScale, listToPoly_polyScale]
    have hcomb : Polynomial.C invLc * listToPoly fin.1.2.1 * listToPoly a +
        Polynomial.C invLc * listToPoly fin.1.2.2 * listToPoly b =
        Polynomial.C invLc * listToPoly fin.1.1 := by
      rw [h1]; ring
    rw [hcomb, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hlc_eq]
    dsimp only [invLc]
    rw [inv_mul_cancel₀ hlc_nz]
  · rw [listToPoly_polyScale, listToPoly_polyScale]
    have hdet' : Polynomial.C invLc * listToPoly fin.1.2.1 * listToPoly fin.2.2.2 -
        Polynomial.C invLc * listToPoly fin.1.2.2 * listToPoly fin.2.2.1 =
        Polynomial.C invLc * (listToPoly fin.1.2.1 * listToPoly fin.2.2.2 -
          listToPoly fin.1.2.2 * listToPoly fin.2.2.1) := by ring
    rw [hdet']
    exact (IsUnit.map Polynomial.C (Ne.isUnit hinv_nz)).mul hdet

section PolyDivBezoutComputable

variable {K : Type*} [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]

omit [Field K] [DecidableEq K] [EffectiveField K] in
private lemma computable_list_getLastD :
    Computable (fun p : List K × K => p.1.getLastD p.2) := by
  have hfst : Computable (fun p : List K × K => p.1) := Computable.fst
  have hsnd : Computable (fun p : List K × K => p.2) := Computable.snd
  have h := computable_list_getD hfst
    (Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hfst) (Computable.const 1))
    hsnd
  exact h.of_eq fun p => (getLastD_eq_getD_length_sub_one p.1 p.2).symm

omit [DecidableEq K] [EffectiveField K] in
private lemma computable_list_replicate0 :
    Computable (fun n : ℕ => List.replicate n (0 : K)) := by
  exact (Computable.nat_rec Computable.id (Computable.const ([] : List K))
    (Computable.list_cons.comp (Computable.const (0 : K))
      (Computable.snd.comp (Computable.snd : Computable (fun q : ℕ × ℕ × List K => q.2)))).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg ((0 : K) :: ·) ih

private lemma computable_polyDivStep :
    Computable (fun p : (List K × K) × (List K × List K) => polyDivStep p.1.1 p.1.2 p.2) := by
  have hb' : Computable (fun p : (List K × K) × (List K × List K) => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hinv : Computable (fun p : (List K × K) × (List K × List K) => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hst1 : Computable (fun p : (List K × K) × (List K × List K) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hst2 : Computable (fun p : (List K × K) × (List K × List K) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hr : Computable (fun p : (List K × K) × (List K × List K) => trimPoly p.2.2) :=
    computable_trimPoly.comp hst2
  have hcond := Primrec.nat_lt.decide.to_comp.comp
    (Computable.list_length.comp hr) (Computable.list_length.comp hb')
  have hshift := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp hr) (Computable.list_length.comp hb')
  have hc := EffectiveField.computable_mul.comp
    (computable_list_getLastD.comp (Computable.pair hr (Computable.const (0 : K)))) hinv
  have hrep := (computable_list_replicate0 (K := K)).comp hshift
  have hterm := Computable.list_append.comp hrep
    (Computable.list_cons.comp hc (Computable.const ([] : List K)))
  have hsub := Computable.list_append.comp hrep (computable_polyScale.comp hc hb')
  have hthen := Computable.pair hst1 hr
  have helse := Computable.pair (computable_polyAdd.comp hst1 hterm) (computable_polySub.comp hr hsub)
  refine (Computable.cond hcond hthen helse).of_eq fun p => ?_
  dsimp only [polyDivStep]
  by_cases h : (trimPoly p.2.2).length < p.1.1.length <;> simp [h]

lemma computable_polyDivMod : Computable₂ (polyDivMod (K := K)) := by
  have ha' : Computable (fun p : List K × List K => trimPoly p.1) :=
    computable_trimPoly.comp Computable.fst
  have hb' : Computable (fun p : List K × List K => trimPoly p.2) :=
    computable_trimPoly.comp Computable.snd
  have hemp := Primrec.eq.decide.to_comp.comp
    (Computable.list_length.comp hb') (Computable.const 0)
  have hinv := EffectiveField.computable_inv.comp
    (computable_list_getLastD.comp (Computable.pair hb' (Computable.const (0 : K))))
  have hinit := Computable.pair (Computable.const ([] : List K)) ha'
  have hfstq : Computable (fun q : (List K × List K) × ℕ × (List K × List K) => q.1) := Computable.fst
  have hstq : Computable (fun q : (List K × List K) × ℕ × (List K × List K) => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep := computable_polyDivStep.comp
    (Computable.pair (Computable.pair (hb'.comp hfstq) (hinv.comp hfstq)) hstq)
  have hrec := Computable.nat_rec (Computable.list_length.comp ha') hinit hstep.to₂
  have hnil := Computable.pair (Computable.const ([] : List K)) ha'
  refine (Computable.cond hemp hnil hrec).to₂.of_eq fun p => ?_
  dsimp only [polyDivMod]
  cases h : trimPoly p.2 with
  | nil => simp
  | cons _ _ => simp

private lemma computable_polyBezoutStep : Computable (polyBezoutStep (K := K)) := by
  have hr1 : Computable (fun st : BezoutState K => trimPoly st.2.1) :=
    computable_trimPoly.comp (Computable.fst.comp Computable.snd)
  have hemp := Primrec.eq.decide.to_comp.comp
    (Computable.list_length.comp hr1) (Computable.const 0)
  have hr0 : Computable (fun st : BezoutState K => st.1.1) :=
    Computable.fst.comp Computable.fst
  have hs0 : Computable (fun st : BezoutState K => st.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have ht0 : Computable (fun st : BezoutState K => st.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hs1 : Computable (fun st : BezoutState K => st.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht1 : Computable (fun st : BezoutState K => st.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hqr := computable_polyDivMod.comp hr0 hr1
  have hq := Computable.fst.comp hqr
  have hr := Computable.snd.comp hqr
  have hs2 := computable_polySub.comp hs0 (computable_polyMul.comp hq hs1)
  have ht2 := computable_polySub.comp ht0 (computable_polyMul.comp hq ht1)
  have hnext := Computable.pair (Computable.snd : Computable (fun st : BezoutState K => st.2))
    (Computable.pair hr (Computable.pair hs2 ht2))
  refine (Computable.cond hemp (Computable.id : Computable (fun st : BezoutState K => st)) hnext).of_eq
    fun st => ?_
  dsimp only [polyBezoutStep]
  cases h : trimPoly st.2.1 with
  | nil => simp
  | cons _ _ => simp

lemma computable_polyBezout : Computable₂ (polyBezout (K := K)) := by
  have ha' : Computable (fun p : List K × List K => trimPoly p.1) :=
    computable_trimPoly.comp Computable.fst
  have hb' : Computable (fun p : List K × List K => trimPoly p.2) :=
    computable_trimPoly.comp Computable.snd
  have hinit := Computable.pair
    (Computable.pair ha' (Computable.const (([1], []) : List K × List K)))
    (Computable.pair hb' (Computable.const (([], [1]) : List K × List K)))
  have hsteps := Primrec.nat_add.to_comp.comp
    (Computable.list_length.comp hb') (Computable.const 1)
  have hfin := Computable.nat_rec hsteps hinit
    (computable_polyBezoutStep.comp
      (Computable.snd.comp (Computable.snd : Computable (fun q : (List K × List K) × ℕ × BezoutState K => q.2)))).to₂
  have hr0 := computable_trimPoly.comp (Computable.fst.comp (Computable.fst.comp hfin))
  have hemp := Primrec.eq.decide.to_comp.comp
    (Computable.list_length.comp hr0) (Computable.const 0)
  have hinv := EffectiveField.computable_inv.comp
    (computable_list_getLastD.comp (Computable.pair hr0 (Computable.const (0 : K))))
  have hs0 := Computable.fst.comp (Computable.snd.comp (Computable.fst.comp hfin))
  have ht0 := Computable.snd.comp (Computable.snd.comp (Computable.fst.comp hfin))
  have hs1 := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hfin))
  have ht1 := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hfin))
  have hres := Computable.pair (computable_polyScale.comp hinv hs0)
    (Computable.pair (computable_polyScale.comp hinv ht0) (Computable.pair hs1 ht1))
  refine (Computable.cond hemp
    (Computable.const (([1], [], [], [1]) : List K × List K × List K × List K)) hres).to₂.of_eq fun p => ?_
  dsimp only [polyBezout]
  cases h : trimPoly (Nat.rec (motive := fun _ => BezoutState K)
      ((trimPoly p.1, [1], []), (trimPoly p.2, [], [1]))
      (fun _ => polyBezoutStep) ((trimPoly p.2).length + 1)).1.1 with
  | nil => simp
  | cons _ _ => simp

end PolyDivBezoutComputable

end PolyDivAndBezout

/-! ### 4. `K[t]`-Module Coordinates on `K[X]` (`coordVec`, `evalCoord`, `polyToCoordList`) -/

section CoordModule

noncomputable def evalCoord {K : Type*} [CommSemiring K] (f : Polynomial K) {m : ℕ}
    (v : Fin m → Polynomial K) : Polynomial K :=
  ∑ i : Fin m, (v i).comp f * Polynomial.X ^ i.1

noncomputable def evalCoordLM (K : Type*) [CommSemiring K] (f : Polynomial K) (m : ℕ) :
    (Fin m → Polynomial K) →ₗ[K] Polynomial K where
  toFun := evalCoord f
  map_add' u v := by
    simp only [evalCoord, Pi.add_apply, Polynomial.add_comp, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [evalCoord, Pi.smul_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
      Polynomial.C_comp, RingHom.id_apply, Finset.mul_sum, mul_assoc]

lemma evalCoord_smul {K : Type*} [CommSemiring K] (f : Polynomial K) {m : ℕ}
    (c : Polynomial K) (v : Fin m → Polynomial K) :
    evalCoord f (c • v) = c.comp f * evalCoord f v := by
  simp [evalCoord, Pi.smul_apply, smul_eq_mul, Polynomial.mul_comp, Finset.mul_sum, mul_assoc]

lemma evalCoord_injective {K : Type*} [Field K] {f : Polynomial K} (hf : f.Monic)
    (hm : 1 ≤ f.natDegree) {m : ℕ} (hm_le : m ≤ f.natDegree) :
    Function.Injective (evalCoord f (m := m)) := by
  change Function.Injective (evalCoordLM K f m)
  rw [injective_iff_map_eq_zero]
  intro v hv
  change evalCoord f v = 0 at hv
  by_contra hv0
  classical
  have hex : ∃ i : Fin m, v i ≠ 0 := by
    by_contra h
    apply hv0
    funext i
    push Not at h
    exact h i
  let S : Finset (Fin m) := Finset.univ.filter (fun i => v i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let term : Fin m → Polynomial K := fun i => (v i).comp f * Polynomial.X ^ i.1
  have hterm_nz : ∀ i ∈ S, term i ≠ 0 := by
    intro i hi
    have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hcomp_lc : ((v i).comp f).leadingCoeff = (v i).leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by omega : f.natDegree ≠ 0), hf.leadingCoeff,
        one_pow, mul_one]
    have hcomp_nz : (v i).comp f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hcomp_lc
      exact hvi (Polynomial.leadingCoeff_eq_zero.mp hcomp_lc.symm)
    exact mul_ne_zero hcomp_nz (pow_ne_zero _ Polynomial.X_ne_zero)
  have hterm_deg : ∀ i ∈ S, (term i).natDegree = (v i).natDegree * f.natDegree + i.1 := by
    intro i hi
    have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hcomp_lc : ((v i).comp f).leadingCoeff = (v i).leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by omega : f.natDegree ≠ 0), hf.leadingCoeff,
        one_pow, mul_one]
    have hcomp_nz : (v i).comp f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hcomp_lc
      exact hvi (Polynomial.leadingCoeff_eq_zero.mp hcomp_lc.symm)
    dsimp only [term]
    rw [Polynomial.natDegree_mul hcomp_nz (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.natDegree_X_pow, Polynomial.natDegree_comp]
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S (fun i => (term i).natDegree) hS
  have hsum_eq : evalCoord f v = ∑ i ∈ S, term i := by
    dsimp only [evalCoord]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => v i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ v i ≠ 0), (v i).comp f * Polynomial.X ^ i.1 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hvi : v i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hvi]
    rw [hzero, add_zero]
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff (term i₀).natDegree) hv
  rw [hsum_eq, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i₀] at hcoeff
  · exact (Polynomial.leadingCoeff_ne_zero.mpr (hterm_nz i₀ hi₀)) hcoeff
  · intro j hj hne
    have hlt : (term j).natDegree < (term i₀).natDegree := by
      apply lt_of_le_of_ne (hmax j hj)
      intro heq
      apply hne
      rw [hterm_deg j hj, hterm_deg i₀ hi₀] at heq
      have hmod := congrArg (· % f.natDegree) heq
      have hj_lt : j.1 < f.natDegree := lt_of_lt_of_le j.isLt hm_le
      have hi₀_lt : i₀.1 < f.natDegree := lt_of_lt_of_le i₀.isLt hm_le
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hi₀_lt] at hmod
      exact Fin.ext hmod
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  · intro hnot; exact absurd hi₀ hnot

noncomputable def coordVecAux {K : Type*} [Field K] (f : Polynomial K) :
    ℕ → Polynomial K → (Fin f.natDegree → Polynomial K)
  | 0, _ => 0
  | n + 1, p => fun i => Polynomial.C ((p % f).coeff i.1) + Polynomial.X * coordVecAux f n (p / f) i

noncomputable def coordVec {K : Type*} [Field K] (f p : Polynomial K) :
    Fin f.natDegree → Polynomial K :=
  coordVecAux f (p.natDegree + 1) p

lemma evalCoord_coordVecAux {K : Type*} [Field K] {f : Polynomial K} (hm : 1 ≤ f.natDegree) :
    ∀ (n : ℕ) (p : Polynomial K), (p = 0 ∨ p.natDegree < n) →
      evalCoord f (coordVecAux f n p) = p := by
  intro n
  induction n with
  | zero =>
    intro p hp
    rcases hp with rfl | hlt
    · simp [coordVecAux, evalCoord]
    · exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      have h0 : evalCoord f (coordVecAux f n 0) = 0 := ih 0 (Or.inl rfl)
      simp only [coordVecAux, EuclideanDomain.zero_mod, Polynomial.coeff_zero, Polynomial.C_0, zero_add,
        EuclideanDomain.zero_div]
      have hvec : (fun i : Fin f.natDegree => Polynomial.X * coordVecAux f n 0 i) =
          Polynomial.X • coordVecAux f n 0 :=
        funext fun i => ((Pi.smul_apply Polynomial.X (coordVecAux f n 0) i).trans (smul_eq_mul _ _)).symm
      rw [hvec, evalCoord_smul, h0, mul_zero]
    · have hf0 : f ≠ 0 := fun h => by simp [h] at hm
      have hrem_deg : (p % f).degree < f.degree := Polynomial.degree_mod_lt p hf0
      have hrem_nat : p % f = 0 ∨ (p % f).natDegree < f.natDegree := by
        by_cases hr0 : p % f = 0
        · exact Or.inl hr0
        · right
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf0] at hrem_deg
          exact WithBot.coe_lt_coe.mp hrem_deg
      have hrem_sum : ∑ i : Fin f.natDegree, Polynomial.C ((p % f).coeff i.1) * Polynomial.X ^ i.1 =
          p % f := by
        rcases hrem_nat with hr0 | hrlt
        · simp [hr0]
        · rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C ((p % f).coeff i) * Polynomial.X ^ i)]
          conv_rhs => rw [Polynomial.as_sum_range' (p % f) f.natDegree hrlt]
          simp only [Polynomial.C_mul_X_pow_eq_monomial]
      have hquot_lt : p / f = 0 ∨ (p / f).natDegree < n := by
        by_cases hq0 : p / f = 0
        · exact Or.inl hq0
        · right
          have hdiv := EuclideanDomain.div_add_mod p f
          have hp_lt : p.natDegree < n + 1 := hp.resolve_left hp0
          have hdeg_f : (f * (p / f)).natDegree = f.natDegree + (p / f).natDegree :=
            Polynomial.natDegree_mul hf0 hq0
          have hdeg_rem : (p % f).natDegree < (f * (p / f)).natDegree := by
            rcases hrem_nat with hr0 | hrlt
            · rw [hr0, Polynomial.natDegree_zero, hdeg_f]; omega
            · rw [hdeg_f]; omega
          have hp_deg : p.natDegree = (f * (p / f)).natDegree := by
            conv_lhs => rw [← hdiv]
            exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_rem
          rw [hdeg_f] at hp_deg
          omega
      have hih := ih (p / f) hquot_lt
      have heval : evalCoord f (coordVecAux f (n + 1) p) =
          (∑ i : Fin f.natDegree, Polynomial.C ((p % f).coeff i.1) * Polynomial.X ^ i.1) +
            f * evalCoord f (coordVecAux f n (p / f)) := by
        dsimp only [evalCoord, coordVecAux]
        simp_rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
          add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
      rw [heval, hrem_sum, hih, add_comm]
      exact EuclideanDomain.div_add_mod p f

lemma evalCoord_coordVec {K : Type*} [Field K] {f : Polynomial K} (hm : 1 ≤ f.natDegree)
    (p : Polynomial K) :
    evalCoord f (coordVec f p) = p :=
  evalCoord_coordVecAux hm (p.natDegree + 1) p (Or.inr (Nat.lt_succ_self _))

lemma coordVec_evalCoord {K : Type*} [Field K] {f : Polynomial K} (hf : f.Monic)
    (hm : 1 ≤ f.natDegree) (v : Fin f.natDegree → Polynomial K) :
    coordVec f (evalCoord f v) = v :=
  evalCoord_injective hf hm le_rfl (evalCoord_coordVec hm (evalCoord f v))

lemma coordVec_add {K : Type*} [Field K] {f : Polynomial K} (hf : f.Monic)
    (hm : 1 ≤ f.natDegree) (p q : Polynomial K) :
    coordVec f (p + q) = coordVec f p + coordVec f q := by
  apply evalCoord_injective hf hm le_rfl
  change evalCoordLM K f f.natDegree (coordVec f (p + q)) =
    evalCoordLM K f f.natDegree (coordVec f p + coordVec f q)
  rw [(evalCoordLM K f f.natDegree).map_add]
  change evalCoord f (coordVec f (p + q)) = evalCoord f (coordVec f p) + evalCoord f (coordVec f q)
  rw [evalCoord_coordVec hm, evalCoord_coordVec hm, evalCoord_coordVec hm]

lemma coordVec_smul_K {K : Type*} [Field K] {f : Polynomial K} (hf : f.Monic)
    (hm : 1 ≤ f.natDegree) (c : K) (p : Polynomial K) :
    coordVec f (c • p) = c • coordVec f p := by
  apply evalCoord_injective hf hm le_rfl
  change evalCoordLM K f f.natDegree (coordVec f (c • p)) =
    evalCoordLM K f f.natDegree (c • coordVec f p)
  rw [(evalCoordLM K f f.natDegree).map_smul]
  change evalCoord f (coordVec f (c • p)) = c • evalCoord f (coordVec f p)
  rw [evalCoord_coordVec hm, evalCoord_coordVec hm]

lemma coordVec_comp_mul {K : Type*} [Field K] {f : Polynomial K} (hf : f.Monic)
    (hm : 1 ≤ f.natDegree) (c p : Polynomial K) :
    coordVec f (c.comp f * p) = c • coordVec f p := by
  apply evalCoord_injective hf hm le_rfl
  rw [evalCoord_smul, evalCoord_coordVec hm, evalCoord_coordVec hm]

lemma coordVec_one {K : Type*} [Field K] {f : Polynomial K} (hf : f.Monic)
    (hm : 1 ≤ f.natDegree) :
    coordVec f 1 = fun i => if i.1 = 0 then 1 else 0 := by
  apply evalCoord_injective hf hm le_rfl
  rw [evalCoord_coordVec hm]
  dsimp only [evalCoord]
  have h0 : (⟨0, hm⟩ : Fin f.natDegree) ∈ (Finset.univ : Finset (Fin f.natDegree)) := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hne
    have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
    simp [hi0]
  · intro hnot; exact absurd h0 hnot

/-! #### Computable `polyToCoordList`, `evalCoordList`, `mulByPolyCoord` -/

def polyCoordRemStep {K : Type*} [Field K] [DecidableEq K] (f : List K)
    (st : List K × List (List K)) : List K × List (List K) :=
  let qr := polyDivMod st.1 f
  (qr.1, qr.2 :: st.2)

def polyCoordBuildStep {K : Type*} [Add K] [Zero K] [DecidableEq K] (m : ℕ)
    (acc : List (List K)) (r : List K) : List (List K) :=
  (List.range m).map fun i => polyAdd [r.getD i 0] (0 :: acc.getD i [])

def polyToCoordRemList {K : Type*} [Field K] [DecidableEq K] (f p : List K) : List (List K) :=
  let f' := trimPoly f
  let p' := trimPoly p
  (Nat.rec (motive := fun _ => List K × List (List K))
    (p', []) (fun _ => polyCoordRemStep f') (p'.length + 1)).2

def polyCoordBuild {K : Type*} [Add K] [Zero K] [DecidableEq K]
    (m : ℕ) (rs : List (List K)) : List (List K) :=
  rs.foldl (polyCoordBuildStep m) (List.replicate m [])

def polyToCoordList {K : Type*} [Field K] [DecidableEq K] (f p : List K) : List (List K) :=
  polyCoordBuild ((trimPoly f).length - 1) (polyToCoordRemList f p)

def evalCoordList {K : Type*} [Add K] [Mul K] [Zero K] [DecidableEq K]
    (f : List K) (v : List (List K)) : List K :=
  v.foldr (fun c acc => polyAdd (polyComp c f) (0 :: acc)) []

def mulByPolyCoord {K : Type*} [Field K] [DecidableEq K]
    (f g : List K) (v : List (List K)) : List (List K) :=
  polyToCoordList f (polyMul g (evalCoordList f v))

noncomputable def rowVec {K : Type*} [Semiring K] (m : ℕ) (r : List (List K)) : Fin m → Polynomial K :=
  fun i => listToPoly (r.getD i.1 [])

private lemma polyCoordRemStep_append {K : Type*} [Field K] [DecidableEq K]
    (f p : List K) (n : ℕ) :
    let remRec := fun k q => Nat.rec (motive := fun _ => List K × List (List K))
      (q, []) (fun _ => polyCoordRemStep f) k
    (remRec (n + 1) p).1 = (remRec n (polyDivMod p f).1).1 ∧
    (remRec (n + 1) p).2 = (remRec n (polyDivMod p f).1).2 ++ [(polyDivMod p f).2] := by
  induction n generalizing p with
  | zero =>
    simp [polyCoordRemStep]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih p
    change (polyDivMod (polyCoordRemStep f (Nat.rec (motive := fun _ => List K × List (List K))
        (p, []) (fun _ => polyCoordRemStep f) n)).1 f).1 =
        (polyDivMod (Nat.rec (motive := fun _ => List K × List (List K))
          ((polyDivMod p f).1, []) (fun _ => polyCoordRemStep f) n).1 f).1 ∧
      (polyDivMod (polyCoordRemStep f (Nat.rec (motive := fun _ => List K × List (List K))
        (p, []) (fun _ => polyCoordRemStep f) n)).1 f).2 ::
          (polyCoordRemStep f (Nat.rec (motive := fun _ => List K × List (List K))
            (p, []) (fun _ => polyCoordRemStep f) n)).2 =
        (polyDivMod (Nat.rec (motive := fun _ => List K × List (List K))
          ((polyDivMod p f).1, []) (fun _ => polyCoordRemStep f) n).1 f).2 ::
            (Nat.rec (motive := fun _ => List K × List (List K))
              ((polyDivMod p f).1, []) (fun _ => polyCoordRemStep f) n).2 ++
          [(polyDivMod p f).2]
    dsimp only at h1 h2
    rw [h1, h2, List.cons_append]
    exact ⟨rfl, rfl⟩

lemma rowVec_polyToCoordList {K : Type*} [Field K] [DecidableEq K] (f p : List K)
    (hf : (listToPoly f).Monic) (hm : 1 ≤ (listToPoly f).natDegree) :
    rowVec (listToPoly f).natDegree (polyToCoordList f p) =
      coordVec (listToPoly f) (listToPoly p) := by
  have hf_nz : listToPoly f ≠ 0 := hf.ne_zero
  have hf'_ne : trimPoly f ≠ [] := fun h => hf_nz ((listToPoly_eq_zero_iff_trimPoly f).mpr h)
  have hf'_nz : listToPoly (trimPoly f) ≠ 0 := by rwa [listToPoly_trimPoly]
  have hm_eq : (trimPoly f).length - 1 = (listToPoly f).natDegree := by
    rw [← listToPoly_trimPoly f, (natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed f) hf'_ne).1]
  have hgen : ∀ (n : ℕ) (q : List K),
      (listToPoly q = 0 ∨ (listToPoly q).natDegree < n) →
      rowVec (listToPoly f).natDegree
        ((Nat.rec (motive := fun _ => List K × List (List K))
          (q, []) (fun _ => polyCoordRemStep (trimPoly f)) n).2.foldl
          (polyCoordBuildStep (listToPoly f).natDegree) (List.replicate (listToPoly f).natDegree [])) =
        coordVecAux (listToPoly f) n (listToPoly q) := by
    intro n
    induction n with
    | zero =>
      intro q _
      ext i
      simp [rowVec, coordVecAux, List.getD_eq_getElem?_getD, i.isLt, listToPoly_nil]
    | succ n ih =>
      intro q hq
      obtain ⟨_, h2⟩ := polyCoordRemStep_append (trimPoly f) q n
      dsimp only at h2
      rw [h2, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set qr := polyDivMod q (trimPoly f)
      obtain ⟨hq_eq, hr_eq, _, _⟩ := polyDivMod_spec q (trimPoly f) hf'_nz
      rw [listToPoly_trimPoly] at hq_eq hr_eq
      have hq_lt : listToPoly qr.1 = 0 ∨ (listToPoly qr.1).natDegree < n := by
        rw [hq_eq]
        by_cases hdiv0 : listToPoly q / listToPoly f = 0
        · exact Or.inl hdiv0
        · right
          have hq0 : listToPoly q ≠ 0 := by
            intro h0; apply hdiv0; simp [h0]
          have hq_deg : (listToPoly q).natDegree < n + 1 := hq.resolve_left hq0
          have hdiv := EuclideanDomain.div_add_mod (listToPoly q) (listToPoly f)
          have hrem_lt : (listToPoly q % listToPoly f).degree < (listToPoly f).degree :=
            Polynomial.degree_mod_lt _ hf_nz
          have hrem_nat : listToPoly q % listToPoly f = 0 ∨
              (listToPoly q % listToPoly f).natDegree < (listToPoly f).natDegree := by
            by_cases hr0 : listToPoly q % listToPoly f = 0
            · exact Or.inl hr0
            · right
              rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf_nz] at hrem_lt
              exact WithBot.coe_lt_coe.mp hrem_lt
          have hdeg_mul : (listToPoly f * (listToPoly q / listToPoly f)).natDegree =
              (listToPoly f).natDegree + (listToPoly q / listToPoly f).natDegree :=
            Polynomial.natDegree_mul hf_nz hdiv0
          have hdeg_lt_mul : (listToPoly q % listToPoly f).natDegree <
              (listToPoly f * (listToPoly q / listToPoly f)).natDegree := by
            rcases hrem_nat with hr0 | hrlt
            · rw [hr0, Polynomial.natDegree_zero, hdeg_mul]; omega
            · rw [hdeg_mul]; omega
          have hq_nat : (listToPoly q).natDegree =
              (listToPoly f * (listToPoly q / listToPoly f)).natDegree := by
            conv_lhs => rw [← hdiv]
            exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt_mul
          rw [hdeg_mul] at hq_nat
          omega
      have hih := ih qr.1 hq_lt
      funext i
      have hget := congrFun hih i
      dsimp only [rowVec] at hget ⊢
      rw [List.getD_eq_getElem?_getD] at hget
      simp only [polyCoordBuildStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range, i.isLt, Option.map_some, Option.getD_some]
      rw [listToPoly_polyAdd, listToPoly_singleton, listToPoly_zero_cons,
        hget, ← List.getD_eq_getElem?_getD, ← coeff_listToPoly,
        hr_eq, hq_eq, coordVecAux]
  have hp_lt : listToPoly (trimPoly p) = 0 ∨ (listToPoly (trimPoly p)).natDegree < (trimPoly p).length + 1 := by
    by_cases hp0 : trimPoly p = []
    · left; rw [hp0, listToPoly_nil]
    · right
      rw [(natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed p) hp0).1]
      omega
  have h1 := hgen ((trimPoly p).length + 1) (trimPoly p) hp_lt
  rw [listToPoly_trimPoly] at h1
  dsimp only [polyToCoordList, polyCoordBuild, polyToCoordRemList]
  rw [hm_eq, h1]
  apply evalCoord_injective hf hm le_rfl
  rw [evalCoord_coordVecAux hm _ _ (by
    rw [← listToPoly_trimPoly p]
    exact hp_lt), evalCoord_coordVec hm]

lemma listToPoly_evalCoordList {K : Type*} [CommSemiring K] [DecidableEq K]
    (f : List K) (v : List (List K)) :
    listToPoly (evalCoordList f v) = evalCoord (listToPoly f) (rowVec v.length v) := by
  induction v with
  | nil => simp [evalCoordList, evalCoord, listToPoly_nil]
  | cons c cs ih =>
    dsimp only [evalCoordList] at ih ⊢
    rw [List.foldr_cons, listToPoly_polyAdd, listToPoly_polyComp, listToPoly_zero_cons, ih]
    conv_rhs => rw [evalCoord, List.length_cons, Fin.sum_univ_succ]
    conv_lhs =>
      rhs; rhs
      rw [evalCoord]
    simp only [rowVec, Fin.val_zero, pow_zero, mul_one,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Fin.val_succ, List.getElem?_cons_succ, pow_succ', ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

lemma listToPoly_evalCoordList_of_len {K : Type*} [CommSemiring K] [DecidableEq K]
    {m : ℕ} (f : List K) {v : List (List K)} (hv : v.length = m) :
    listToPoly (evalCoordList f v) = evalCoord (listToPoly f) (rowVec m v) := by
  subst hv
  exact listToPoly_evalCoordList f v

lemma rowVec_mulByPolyCoord {K : Type*} [Field K] [DecidableEq K]
    (f g : List K) (v : List (List K))
    (hf : (listToPoly f).Monic) (hm : 1 ≤ (listToPoly f).natDegree)
    (hv : v.length = (listToPoly f).natDegree) :
    rowVec (listToPoly f).natDegree (mulByPolyCoord f g v) =
      coordVec (listToPoly f) (listToPoly g * evalCoord (listToPoly f) (rowVec (listToPoly f).natDegree v)) := by
  dsimp only [mulByPolyCoord]
  rw [rowVec_polyToCoordList f _ hf hm, listToPoly_polyMul, listToPoly_evalCoordList_of_len f hv]

section CoordComputable

variable {K : Type*} [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]

private lemma computable_polyCoordRemStep :
    Computable (fun p : List K × (List K × List (List K)) => polyCoordRemStep p.1 p.2) := by
  have hf : Computable (fun p : List K × (List K × List (List K)) => p.1) := Computable.fst
  have h1 : Computable (fun p : List K × (List K × List (List K)) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have h2 : Computable (fun p : List K × (List K × List (List K)) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hqr := computable_polyDivMod.comp h1 hf
  exact (Computable.pair (Computable.fst.comp hqr)
    (Computable.list_cons.comp (Computable.snd.comp hqr) h2)).of_eq fun _ => rfl

private lemma computable_polyCoordBuildStep :
    Computable (fun p : ℕ × List (List K) × List K => polyCoordBuildStep p.1 p.2.1 p.2.2) := by
  have hacc : Computable (fun q : (ℕ × List (List K) × List K) × ℕ => q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hr : Computable (fun q : (ℕ × List (List K) × List K) × ℕ => q.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hi : Computable (fun q : (ℕ × List (List K) × List K) × ℕ => q.2) := Computable.snd
  have hri := computable_list_getD hr hi (Computable.const (0 : K))
  have haci := computable_list_getD hacc hi (Computable.const ([] : List K))
  have hitem := computable_polyAdd.comp
    (Computable.list_cons.comp hri (Computable.const ([] : List K)))
    (Computable.list_cons.comp (Computable.const (0 : K)) haci)
  exact (computable_list_map _
    (computable_list_range.comp (Computable.fst : Computable (fun p : ℕ × List (List K) × List K => p.1)))
    hitem).of_eq fun _ => rfl

omit [Field K] [DecidableEq K] [EffectiveField K] in
private lemma computable_replicateNil :
    Computable (fun m : ℕ => List.replicate m ([] : List K)) := by
  exact (Computable.nat_rec Computable.id (Computable.const ([] : List (List K)))
    (Computable.list_cons.comp (Computable.const ([] : List K))
      (Computable.snd.comp (Computable.snd : Computable (fun q : ℕ × ℕ × List (List K) => q.2)))).to₂).of_eq
    fun m => by
      induction m with
      | zero => rfl
      | succ m ih => exact congrArg (([] : List K) :: ·) ih

private lemma computable_polyToCoordRemList : Computable₂ (polyToCoordRemList (K := K)) := by
  have hf' : Computable (fun p : List K × List K => trimPoly p.1) :=
    computable_trimPoly.comp Computable.fst
  have hp' : Computable (fun p : List K × List K => trimPoly p.2) :=
    computable_trimPoly.comp Computable.snd
  have hsteps := Primrec.nat_add.to_comp.comp (Computable.list_length.comp hp') (Computable.const 1)
  have hinit := Computable.pair hp' (Computable.const ([] : List (List K)))
  have hrecStep := computable_polyCoordRemStep.comp
    (Computable.pair (hf'.comp (Computable.fst : Computable (fun q : (List K × List K) × ℕ × (List K × List (List K)) => q.1)))
      (Computable.snd.comp (Computable.snd : Computable (fun q : (List K × List K) × ℕ × (List K × List (List K)) => q.2))))
  exact (Computable.snd.comp (Computable.nat_rec hsteps hinit hrecStep.to₂)).to₂.of_eq fun _ => rfl

private lemma computable_polyCoordBuild :
    Computable (fun p : ℕ × List (List K) => polyCoordBuild p.1 p.2) := by
  have hm : Computable (fun q : (ℕ × List (List K)) × List (List K) × List K => q.1.1) :=
    Computable.fst.comp Computable.fst
  have hacc : Computable (fun q : (ℕ × List (List K)) × List (List K) × List K => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hr : Computable (fun q : (ℕ × List (List K)) × List (List K) × List K => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep := computable_polyCoordBuildStep.comp (Computable.pair hm (Computable.pair hacc hr))
  exact (computable_list_foldl
    (fun q : (ℕ × List (List K)) × List (List K) × List K =>
      polyCoordBuildStep q.1.1 q.2.1 q.2.2)
    (Computable.snd : Computable (fun p : ℕ × List (List K) => p.2))
    (computable_replicateNil.comp (Computable.fst : Computable (fun p : ℕ × List (List K) => p.1)))
    hstep).of_eq fun _ => rfl

lemma computable_polyToCoordList : Computable₂ (polyToCoordList (K := K)) := by
  have hm : Computable (fun p : List K × List K => (trimPoly p.1).length - 1) :=
    Primrec.nat_sub.to_comp.comp
      (Computable.list_length.comp
        (computable_trimPoly.comp (Computable.fst : Computable (fun p : List K × List K => p.1))))
      (Computable.const 1)
  have hrem : Computable (fun p : List K × List K => polyToCoordRemList p.1 p.2) :=
    computable_polyToCoordRemList
  exact (computable_polyCoordBuild.comp (Computable.pair hm hrem)).to₂.of_eq fun _ => rfl

lemma computable_evalCoordList : Computable₂ (evalCoordList (K := K)) := by
  have hf : Computable (fun q : (List K × List (List K)) × List K × List K => q.1.1) :=
    Computable.fst.comp Computable.fst
  have hc : Computable (fun q : (List K × List (List K)) × List K × List K => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hacc : Computable (fun q : (List K × List (List K)) × List K × List K => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep := computable_polyAdd.comp (computable_polyComp.comp hc hf)
    (Computable.list_cons.comp (Computable.const (0 : K)) hacc)
  exact (computable_list_foldr _ (Computable.snd : Computable (fun p : List K × List (List K) => p.2))
    (Computable.const ([] : List K)) hstep).to₂.of_eq fun _ => rfl

lemma computable_mulByPolyCoord :
    Computable (fun p : List K × List K × List (List K) => mulByPolyCoord p.1 p.2.1 p.2.2) := by
  have hf : Computable (fun p : List K × List K × List (List K) => p.1) := Computable.fst
  have hg : Computable (fun p : List K × List K × List (List K) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hv : Computable (fun p : List K × List K × List (List K) => p.2.2) :=
    Computable.snd.comp Computable.snd
  exact (computable_polyToCoordList.comp hf
    (computable_polyMul.comp hg (computable_evalCoordList.comp hf hv))).of_eq fun _ => rfl

end CoordComputable

end CoordModule

/-! ### 5. Hermite Normal Form (HNF) over `K[t]` (`hnfReduce`, `reduceModHNF`, `memHNF`) -/

section HNF

def normPolyRow {K : Type*} [Zero K] [DecidableEq K] (m : ℕ) (r : List (List K)) :
    List (List K) :=
  (List.range m).map fun i => trimPoly (r.getD i [])

def scalePolyRow {K : Type*} [Add K] [Mul K] [Zero K] [DecidableEq K]
    (s : List K) (r : List (List K)) : List (List K) :=
  r.map (polyMul s)

def addPolyRow {K : Type*} [Add K] [Zero K] [DecidableEq K]
    (r₁ r₂ : List (List K)) : List (List K) :=
  List.zipWith polyAdd r₁ r₂

def subPolyRow {K : Type*} [Add K] [Neg K] [Zero K] [DecidableEq K]
    (r₁ r₂ : List (List K)) : List (List K) :=
  List.zipWith polySub r₁ r₂

def combPolyRow {K : Type*} [Add K] [Mul K] [Zero K] [DecidableEq K]
    (s t : List K) (r₁ r₂ : List (List K)) : List (List K) :=
  addPolyRow (scalePolyRow s r₁) (scalePolyRow t r₂)

def hnfColStep {K : Type*} [Field K] [DecidableEq K] (col : ℕ)
    (st : Option (List (List K)) × List (List (List K))) (row : List (List K)) :
    Option (List (List K)) × List (List (List K)) :=
  let a := trimPoly (row.getD col [])
  if a.isEmpty then (st.1, row :: st.2)
  else
    match st.1 with
    | none =>
      let invLc := (a.getLastD 0)⁻¹
      (some (scalePolyRow [invLc] row), st.2)
    | some p =>
      let b := trimPoly (p.getD col [])
      let (s, t, u, v) := polyBezout b a
      (some (combPolyRow s t p row), combPolyRow u v p row :: st.2)

def hnfReduce {K : Type*} [Field K] [DecidableEq K] (m : ℕ)
    (rows : List (List (List K))) : List (ℕ × List (List K)) :=
  ((List.range m).foldl (fun (st : List (ℕ × List (List K)) × List (List (List K))) col =>
    let res := st.2.foldl (hnfColStep col) (none, [])
    match res.1 with
    | none => (st.1, res.2)
    | some p => (st.1 ++ [(col, p)], res.2))
    ([], rows.map (normPolyRow m))).1

def reduceModHNF {K : Type*} [Field K] [DecidableEq K] (m : ℕ)
    (pivs : List (ℕ × List (List K))) (v : List (List K)) : List (List K) :=
  pivs.foldl (fun w cp =>
    let q := (polyDivMod (w.getD cp.1 []) (cp.2.getD cp.1 [])).1
    subPolyRow w (scalePolyRow q cp.2)) (normPolyRow m v)

def memHNF {K : Type*} [Field K] [DecidableEq K] (m : ℕ)
    (pivs : List (ℕ × List (List K))) (v : List (List K)) : Bool :=
  (reduceModHNF m pivs v).all fun e => (trimPoly e).isEmpty

def hnfContains {K : Type*} [Field K] [DecidableEq K] (m : ℕ)
    (pivs₁ pivs₂ : List (ℕ × List (List K))) : Bool :=
  pivs₂.all fun cp => memHNF m pivs₁ cp.2

section RowVecLemmas

lemma normPolyRow_length {K : Type*} [Zero K] [DecidableEq K] (m : ℕ) (r : List (List K)) :
    (normPolyRow m r).length = m := by
  simp [normPolyRow]

lemma rowVec_normPolyRow {K : Type*} [Semiring K] [DecidableEq K] (m : ℕ) (r : List (List K)) :
    rowVec m (normPolyRow m r) = rowVec m r := by
  ext i
  simp [rowVec, normPolyRow, List.getD_eq_getElem?_getD, i.isLt, listToPoly_trimPoly]

lemma scalePolyRow_length {K : Type*} [Add K] [Mul K] [Zero K] [DecidableEq K]
    (s : List K) (r : List (List K)) : (scalePolyRow s r).length = r.length := by
  simp [scalePolyRow]

lemma rowVec_scalePolyRow {K : Type*} [CommSemiring K] [DecidableEq K] (m : ℕ)
    (s : List K) {r : List (List K)} (hr : r.length = m) :
    rowVec m (scalePolyRow s r) = listToPoly s • rowVec m r := by
  ext i
  have hi : i.1 < r.length := hr ▸ i.isLt
  simp [rowVec, scalePolyRow, List.getD_eq_getElem?_getD, hi, listToPoly_polyMul]

lemma addPolyRow_length {K : Type*} [Add K] [Zero K] [DecidableEq K] {m : ℕ}
    {r₁ r₂ : List (List K)} (h₁ : r₁.length = m) (h₂ : r₂.length = m) :
    (addPolyRow r₁ r₂).length = m := by
  simp [addPolyRow, List.length_zipWith, h₁, h₂]

lemma rowVec_addPolyRow {K : Type*} [Semiring K] [DecidableEq K] (m : ℕ)
    {r₁ r₂ : List (List K)} (h₁ : r₁.length = m) (h₂ : r₂.length = m) :
    rowVec m (addPolyRow r₁ r₂) = rowVec m r₁ + rowVec m r₂ := by
  ext i
  have hi₁ : i.1 < r₁.length := h₁ ▸ i.isLt
  have hi₂ : i.1 < r₂.length := h₂ ▸ i.isLt
  simp [rowVec, addPolyRow, List.getD_eq_getElem?_getD, hi₁, hi₂, listToPoly_polyAdd]

lemma subPolyRow_length {K : Type*} [Add K] [Neg K] [Zero K] [DecidableEq K] {m : ℕ}
    {r₁ r₂ : List (List K)} (h₁ : r₁.length = m) (h₂ : r₂.length = m) :
    (subPolyRow r₁ r₂).length = m := by
  simp [subPolyRow, List.length_zipWith, h₁, h₂]

lemma rowVec_subPolyRow {K : Type*} [Ring K] [DecidableEq K] (m : ℕ)
    {r₁ r₂ : List (List K)} (h₁ : r₁.length = m) (h₂ : r₂.length = m) :
    rowVec m (subPolyRow r₁ r₂) = rowVec m r₁ - rowVec m r₂ := by
  ext i
  have hi₁ : i.1 < r₁.length := h₁ ▸ i.isLt
  have hi₂ : i.1 < r₂.length := h₂ ▸ i.isLt
  simp [rowVec, subPolyRow, List.getD_eq_getElem?_getD, hi₁, hi₂, listToPoly_polySub]

lemma combPolyRow_length {K : Type*} [Add K] [Mul K] [Zero K] [DecidableEq K] {m : ℕ}
    (s t : List K) {r₁ r₂ : List (List K)} (h₁ : r₁.length = m) (h₂ : r₂.length = m) :
    (combPolyRow s t r₁ r₂).length = m :=
  addPolyRow_length (by simpa [scalePolyRow_length] using h₁) (by simpa [scalePolyRow_length] using h₂)

lemma rowVec_combPolyRow {K : Type*} [CommSemiring K] [DecidableEq K] (m : ℕ)
    (s t : List K) {r₁ r₂ : List (List K)} (h₁ : r₁.length = m) (h₂ : r₂.length = m) :
    rowVec m (combPolyRow s t r₁ r₂) = listToPoly s • rowVec m r₁ + listToPoly t • rowVec m r₂ := by
  rw [combPolyRow, rowVec_addPolyRow m (by simpa [scalePolyRow_length] using h₁)
      (by simpa [scalePolyRow_length] using h₂),
    rowVec_scalePolyRow m s h₁, rowVec_scalePolyRow m t h₂]

end RowVecLemmas

def IsHNF {K : Type*} [Field K] (m : ℕ) (pivs : List (ℕ × List (List K))) : Prop :=
  (pivs.map Prod.fst).Pairwise (· < ·) ∧
  ∀ col p, (col, p) ∈ pivs →
    ∃ hcol : col < m, p.length = m ∧
    (∀ j : Fin m, j.1 < col → rowVec m p j = 0) ∧
    (rowVec m p ⟨col, hcol⟩).Monic

private lemma hnfColStep_inv {K : Type*} [Field K] [DecidableEq K] (m col : ℕ) (hcol : col < m)
    {st : Option (List (List K)) × List (List (List K))}
    {row : List (List K)}
    (hst_piv : ∀ p, st.1 = some p →
      p.length = m ∧ (∀ j : Fin m, j.1 < col → rowVec m p j = 0) ∧
      (rowVec m p ⟨col, hcol⟩).Monic)
    (hst_rem : ∀ r ∈ st.2, r.length = m ∧ (∀ j : Fin m, j.1 ≤ col → rowVec m r j = 0))
    (hrow : row.length = m ∧ (∀ j : Fin m, j.1 < col → rowVec m row j = 0)) :
    let st' := hnfColStep col st row
    (∀ p, st'.1 = some p →
      p.length = m ∧ (∀ j : Fin m, j.1 < col → rowVec m p j = 0) ∧
      (rowVec m p ⟨col, hcol⟩).Monic) ∧
    (∀ r ∈ st'.2, r.length = m ∧ (∀ j : Fin m, j.1 ≤ col → rowVec m r j = 0)) ∧
    Submodule.span (Polynomial K)
      (rowVec m '' (({ p | st'.1 = some p } : Set _) ∪ { r | r ∈ st'.2 })) =
    Submodule.span (Polynomial K)
      (rowVec m '' (({ p | st.1 = some p } : Set _) ∪ ({ r | r ∈ st.2 } ∪ {row}))) := by
  dsimp only [hnfColStep]
  set a := trimPoly (row.getD col [])
  by_cases ha : a.isEmpty = true
  · rw [ite_eq_left ha]
    have ha0 : listToPoly (row.getD col []) = 0 := by
      rw [← listToPoly_trimPoly (row.getD col [])]
      change listToPoly a = 0
      rw [List.isEmpty_iff.mp ha, listToPoly_nil]
    refine ⟨hst_piv, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · refine ⟨hrow.1, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact hrow.2 j hlt
        · have : j = ⟨col, hcol⟩ := Fin.ext heq
          subst this
          exact ha0
      · exact hst_rem r hr'
    · congr 1
      ext v
      simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hw with hw1 | rfl | hw2
        · exact ⟨w, Or.inl hw1, rfl⟩
        · exact ⟨w, Or.inr (Or.inr rfl), rfl⟩
        · exact ⟨w, Or.inr (Or.inl hw2), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rcases hw with hw1 | hw2 | rfl
        · exact ⟨w, Or.inl hw1, rfl⟩
        · exact ⟨w, Or.inr (Or.inr hw2), rfl⟩
        · exact ⟨w, Or.inr (Or.inl rfl), rfl⟩
  · rw [ite_eq_right ha]
    have ha_ne : a ≠ [] := fun h => by simp [h] at ha
    have ha_nz : rowVec m row ⟨col, hcol⟩ ≠ 0 := by
      dsimp only [rowVec]
      intro h0
      exact ha_ne ((listToPoly_eq_zero_iff_trimPoly _).mp h0)
    cases hst1 : st.1 with
    | none =>
      dsimp only
      set invLc := (a.getLastD 0)⁻¹
      have hlc_eq : (listToPoly a).leadingCoeff = a.getLastD 0 := by
        rw [(natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed _) ha_ne).2, getLast_eq_getLastD]
      have hlc_nz : a.getLastD 0 ≠ 0 := by
        intro h0
        apply ha_nz
        rw [rowVec, ← listToPoly_trimPoly]
        change listToPoly a = 0
        rw [← Polynomial.leadingCoeff_eq_zero, hlc_eq, h0]
      have hinv_nz : invLc ≠ 0 := inv_ne_zero hlc_nz
      refine ⟨?_, hst_rem, ?_⟩
      · intro p hp
        cases hp
        refine ⟨by simp [scalePolyRow_length, hrow.1], fun j hj => ?_, ?_⟩
        · rw [rowVec_scalePolyRow m [invLc] hrow.1, Pi.smul_apply, smul_eq_mul,
            hrow.2 j hj, mul_zero]
        · rw [rowVec_scalePolyRow m [invLc] hrow.1, Pi.smul_apply, smul_eq_mul,
            listToPoly_singleton, Polynomial.Monic, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_C]
          have hrow_eq : rowVec m row ⟨col, hcol⟩ = listToPoly a := by
            dsimp only [rowVec, a]; rw [listToPoly_trimPoly]
          rw [hrow_eq, hlc_eq]
          dsimp only [invLc]
          exact inv_mul_cancel₀ hlc_nz
      · apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨w, hw, rfl⟩
          rcases hw with hw1 | hw2
          · cases hw1
            rw [rowVec_scalePolyRow m [invLc] hrow.1]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨row, Or.inr (Or.inr rfl), rfl⟩)
          · exact Submodule.subset_span ⟨w, Or.inr (Or.inl hw2), rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨w, hw, rfl⟩
          rcases hw with hw1 | hw2 | hw3
          · cases hw1
          · exact Submodule.subset_span ⟨w, Or.inr hw2, rfl⟩
          · rw [Set.mem_singleton_iff] at hw3
            rw [hw3]
            have hrow_mem : rowVec m (scalePolyRow [invLc] row) ∈
                Submodule.span (Polynomial K)
                  (rowVec m '' ({ p | some (scalePolyRow [invLc] row) = some p } ∪ { r | r ∈ st.2 })) :=
              Submodule.subset_span ⟨_, Or.inl rfl, rfl⟩
            rw [rowVec_scalePolyRow m [invLc] hrow.1, listToPoly_singleton] at hrow_mem
            have hsmul := Submodule.smul_mem _ (Polynomial.C (a.getLastD 0)) hrow_mem
            rw [smul_smul, ← Polynomial.C_mul, mul_inv_cancel₀ hlc_nz, Polynomial.C_1, one_smul] at hsmul
            exact hsmul
    | some p₀ =>
      dsimp only
      obtain ⟨hp₀_len, hp₀_zeros, hp₀_monic⟩ := hst_piv p₀ hst1
      set b := trimPoly (p₀.getD col [])
      have hb_nz : listToPoly b ≠ 0 := by
        rw [listToPoly_trimPoly]
        exact hp₀_monic.ne_zero
      obtain ⟨hs_monic, hu_zero, hdet⟩ := polyBezout_spec b a (Or.inl hb_nz)
      set bez := polyBezout b a
      set s := bez.1
      set t := bez.2.1
      set u := bez.2.2.1
      set v := bez.2.2.2
      have hp'_len : (combPolyRow s t p₀ row).length = m := combPolyRow_length s t hp₀_len hrow.1
      have hz_len : (combPolyRow u v p₀ row).length = m := combPolyRow_length u v hp₀_len hrow.1
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        cases hp
        refine ⟨hp'_len, fun j hj => ?_, ?_⟩
        · rw [rowVec_combPolyRow m s t hp₀_len hrow.1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, hp₀_zeros j hj, hrow.2 j hj, mul_zero, mul_zero, add_zero]
        · rw [rowVec_combPolyRow m s t hp₀_len hrow.1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul]
          have hb_eq : rowVec m p₀ ⟨col, hcol⟩ = listToPoly b := by
            dsimp only [rowVec, b]; rw [listToPoly_trimPoly]
          have ha_eq : rowVec m row ⟨col, hcol⟩ = listToPoly a := by
            dsimp only [rowVec, a]; rw [listToPoly_trimPoly]
          rw [hb_eq, ha_eq]
          exact hs_monic
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · refine ⟨hz_len, fun j hj => ?_⟩
          rw [rowVec_combPolyRow m u v hp₀_len hrow.1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul]
          rcases Nat.lt_or_eq_of_le hj with hlt | heq
          · rw [hp₀_zeros j hlt, hrow.2 j hlt, mul_zero, mul_zero, add_zero]
          · have : j = ⟨col, hcol⟩ := Fin.ext heq
            subst this
            have hb_eq : rowVec m p₀ ⟨col, hcol⟩ = listToPoly b := by
              dsimp only [rowVec, b]; rw [listToPoly_trimPoly]
            have ha_eq : rowVec m row ⟨col, hcol⟩ = listToPoly a := by
              dsimp only [rowVec, a]; rw [listToPoly_trimPoly]
            rw [hb_eq, ha_eq]
            exact hu_zero
        · exact hst_rem r hr'
      · obtain ⟨d, hd⟩ := hdet.exists_left_inv
        have hd' : d * (listToPoly s * listToPoly v - listToPoly t * listToPoly u) = 1 := hd
        have hp'_vec : rowVec m (combPolyRow s t p₀ row) =
            listToPoly s • rowVec m p₀ + listToPoly t • rowVec m row :=
          rowVec_combPolyRow m s t hp₀_len hrow.1
        have hz_vec : rowVec m (combPolyRow u v p₀ row) =
            listToPoly u • rowVec m p₀ + listToPoly v • rowVec m row :=
          rowVec_combPolyRow m u v hp₀_len hrow.1
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨w, hw, rfl⟩
          rcases hw with hw1 | hw2
          · cases hw1
            rw [hp'_vec]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₀, Or.inl rfl, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨row, Or.inr (Or.inr rfl), rfl⟩))
          · rcases List.mem_cons.mp hw2 with rfl | hw'
            · rw [hz_vec]
              exact Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₀, Or.inl rfl, rfl⟩))
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨row, Or.inr (Or.inr rfl), rfl⟩))
            · exact Submodule.subset_span ⟨w, Or.inr (Or.inl hw'), rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨w, hw, rfl⟩
          have hp'_mem : rowVec m (combPolyRow s t p₀ row) ∈
              Submodule.span (Polynomial K) (rowVec m ''
                ({ p | some (combPolyRow s t p₀ row) = some p } ∪
                  { r | r ∈ combPolyRow u v p₀ row :: st.2 })) :=
            Submodule.subset_span ⟨_, Or.inl rfl, rfl⟩
          have hz_mem : rowVec m (combPolyRow u v p₀ row) ∈
              Submodule.span (Polynomial K) (rowVec m ''
                ({ p | some (combPolyRow s t p₀ row) = some p } ∪
                  { r | r ∈ combPolyRow u v p₀ row :: st.2 })) :=
            Submodule.subset_span ⟨_, Or.inr List.mem_cons_self, rfl⟩
          rcases hw with hw1 | hw2 | hw3
          · cases hw1
            have hcomb : d • (listToPoly v • rowVec m (combPolyRow s t p₀ row) -
                listToPoly t • rowVec m (combPolyRow u v p₀ row)) = rowVec m p₀ := by
              rw [hp'_vec, hz_vec]
              calc d • (listToPoly v • (listToPoly s • rowVec m p₀ + listToPoly t • rowVec m row) -
                    listToPoly t • (listToPoly u • rowVec m p₀ + listToPoly v • rowVec m row))
                  = (d * (listToPoly s * listToPoly v - listToPoly t * listToPoly u)) • rowVec m p₀ := by
                      module
                _ = rowVec m p₀ := by rw [hd', one_smul]
            rw [← hcomb]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _
              (Submodule.smul_mem _ _ hp'_mem) (Submodule.smul_mem _ _ hz_mem))
          · exact Submodule.subset_span ⟨w, Or.inr (List.mem_cons_of_mem _ hw2), rfl⟩
          · rw [Set.mem_singleton_iff] at hw3
            rw [hw3]
            have hcomb : d • (-(listToPoly u • rowVec m (combPolyRow s t p₀ row)) +
                listToPoly s • rowVec m (combPolyRow u v p₀ row)) = rowVec m row := by
              rw [hp'_vec, hz_vec]
              calc d • (-(listToPoly u • (listToPoly s • rowVec m p₀ + listToPoly t • rowVec m row)) +
                    listToPoly s • (listToPoly u • rowVec m p₀ + listToPoly v • rowVec m row))
                  = (d * (listToPoly s * listToPoly v - listToPoly t * listToPoly u)) • rowVec m row := by
                      module
                _ = rowVec m row := by rw [hd', one_smul]
            rw [← hcomb]
            exact Submodule.smul_mem _ _ (Submodule.add_mem _
              (Submodule.neg_mem _ (Submodule.smul_mem _ _ hp'_mem))
              (Submodule.smul_mem _ _ hz_mem))

noncomputable def hnfSpan {K : Type*} [Semiring K] (m : ℕ) (pivs : List (ℕ × List (List K))) :
    Submodule (Polynomial K) (Fin m → Polynomial K) :=
  Submodule.span (Polynomial K) (rowVec m '' { p | ∃ c, (c, p) ∈ pivs })

private lemma hnfColFold_inv {K : Type*} [Field K] [DecidableEq K] (m col : ℕ) (hcol : col < m) :
    ∀ (rem : List (List (List K))) (st : Option (List (List K)) × List (List (List K))),
      (∀ p, st.1 = some p →
        p.length = m ∧ (∀ j : Fin m, j.1 < col → rowVec m p j = 0) ∧
        (rowVec m p ⟨col, hcol⟩).Monic) →
      (∀ r ∈ st.2, r.length = m ∧ (∀ j : Fin m, j.1 ≤ col → rowVec m r j = 0)) →
      (∀ r ∈ rem, r.length = m ∧ (∀ j : Fin m, j.1 < col → rowVec m r j = 0)) →
      let st' := rem.foldl (hnfColStep col) st
      (∀ p, st'.1 = some p →
        p.length = m ∧ (∀ j : Fin m, j.1 < col → rowVec m p j = 0) ∧
        (rowVec m p ⟨col, hcol⟩).Monic) ∧
      (∀ r ∈ st'.2, r.length = m ∧ (∀ j : Fin m, j.1 ≤ col → rowVec m r j = 0)) ∧
      Submodule.span (Polynomial K)
        (rowVec m '' (({ p | st'.1 = some p } : Set _) ∪ { r | r ∈ st'.2 })) =
      Submodule.span (Polynomial K)
        (rowVec m '' (({ p | st.1 = some p } : Set _) ∪ { r | r ∈ st.2 } ∪ { r | r ∈ rem })) := by
  intro rem
  induction rem with
  | nil =>
    intro st hst_piv hst_rem _
    refine ⟨hst_piv, hst_rem, ?_⟩
    simp
  | cons row rows ih =>
    intro st hst_piv hst_rem hrem
    have hrow := hrem row List.mem_cons_self
    have hrows : ∀ r ∈ rows, r.length = m ∧ (∀ j : Fin m, j.1 < col → rowVec m r j = 0) :=
      fun r hr => hrem r (List.mem_cons_of_mem _ hr)
    obtain ⟨hp1, hr1, hsp1⟩ := hnfColStep_inv m col hcol hst_piv hst_rem hrow
    obtain ⟨hp2, hr2, hsp2⟩ := ih (hnfColStep col st row) hp1 hr1 hrows
    refine ⟨hp2, hr2, ?_⟩
    rw [List.foldl_cons]
    rw [hsp2]
    have hset1 :
        rowVec m '' (({ p | (hnfColStep col st row).1 = some p } : Set _) ∪
          { r | r ∈ (hnfColStep col st row).2 } ∪ { r | r ∈ rows }) =
        rowVec m '' (({ p | (hnfColStep col st row).1 = some p } : Set _) ∪
          { r | r ∈ (hnfColStep col st row).2 }) ∪ rowVec m '' { r | r ∈ rows } := by
      simp [Set.image_union]
    have hset2 :
        rowVec m '' (({ p | st.1 = some p } : Set _) ∪ { r | r ∈ st.2 } ∪ { r | r ∈ row :: rows }) =
        rowVec m '' (({ p | st.1 = some p } : Set _) ∪ ({ r | r ∈ st.2 } ∪ {row})) ∪
          rowVec m '' { r | r ∈ rows } := by
      ext v
      simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hw with (hw1 | hw2) | (rfl | hw3)
        · exact Or.inl ⟨w, Or.inl hw1, rfl⟩
        · exact Or.inl ⟨w, Or.inr (Or.inl hw2), rfl⟩
        · exact Or.inl ⟨w, Or.inr (Or.inr rfl), rfl⟩
        · exact Or.inr ⟨w, hw3, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · rcases hw with hw1 | hw2 | rfl
          · exact ⟨w, Or.inl (Or.inl hw1), rfl⟩
          · exact ⟨w, Or.inl (Or.inr hw2), rfl⟩
          · exact ⟨w, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨w, Or.inr (Or.inr hw), rfl⟩
    rw [hset1, hset2, Submodule.span_union, Submodule.span_union, hsp1]

lemma hnfReduce_spec {K : Type*} [Field K] [DecidableEq K] (m : ℕ) (rows : List (List (List K))) :
    IsHNF m (hnfReduce m rows) ∧
    hnfSpan m (hnfReduce m rows) =
      Submodule.span (Polynomial K) (rowVec m '' { r | r ∈ rows }) := by
  let stepFn : List (ℕ × List (List K)) × List (List (List K)) → ℕ →
      List (ℕ × List (List K)) × List (List (List K)) := fun st col =>
    let res := st.2.foldl (hnfColStep col) (none, [])
    match res.1 with
    | none => (st.1, res.2)
    | some p => (st.1 ++ [(col, p)], res.2)
  have hinv : ∀ k ≤ m,
      let st := (List.range k).foldl stepFn ([], rows.map (normPolyRow m))
      IsHNF m st.1 ∧
      (∀ c p, (c, p) ∈ st.1 → c < k) ∧
      (∀ r ∈ st.2, r.length = m ∧ (∀ j : Fin m, j.1 < k → rowVec m r j = 0)) ∧
      Submodule.span (Polynomial K)
        (rowVec m '' ({ p | ∃ c, (c, p) ∈ st.1 } ∪ { r | r ∈ st.2 })) =
      Submodule.span (Polynomial K) (rowVec m '' { r | r ∈ rows }) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨⟨List.Pairwise.nil, fun _ _ h => absurd h (List.not_mem_nil)⟩,
        fun _ _ h => absurd h (List.not_mem_nil), ?_, ?_⟩
      · intro r hr
        rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
        exact ⟨normPolyRow_length m r₀, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · congr 1
        ext v
        simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, List.not_mem_nil,
          exists_false, List.mem_map, false_or]
        constructor
        · rintro ⟨w, ⟨r₀, hr₀, rfl⟩, rfl⟩
          exact ⟨r₀, hr₀, (rowVec_normPolyRow m r₀).symm⟩
        · rintro ⟨r₀, hr₀, rfl⟩
          exact ⟨normPolyRow m r₀, ⟨r₀, hr₀, rfl⟩, rowVec_normPolyRow m r₀⟩
    | succ k ih =>
      intro hk
      obtain ⟨⟨hpw, hpiv⟩, hcol_lt, hrem, hsp⟩ := ih (Nat.le_of_lt hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl stepFn ([], rows.map (normPolyRow m))
      obtain ⟨hres_piv, hres_rem, hres_sp⟩ :=
        hnfColFold_inv m k hk st.2 (none, [])
          (fun _ h => by simp at h)
          (fun _ h => by simp at h)
          hrem
      have hres_sp' :
          Submodule.span (Polynomial K)
            (rowVec m '' (({ p | (st.2.foldl (hnfColStep k) (none, [])).1 = some p } : Set _) ∪
              { r | r ∈ (st.2.foldl (hnfColStep k) (none, [])).2 })) =
          Submodule.span (Polynomial K) (rowVec m '' { r | r ∈ st.2 }) := by
        rw [hres_sp]
        congr 1
        ext v
        simp
      dsimp only [stepFn]
      cases hres1 : (st.2.foldl (hnfColStep k) (none, [])).1 with
      | none =>
        dsimp only
        refine ⟨⟨hpw, hpiv⟩, fun c p hc => Nat.lt_succ_of_lt (hcol_lt c p hc), ?_, ?_⟩
        · intro r hr
          obtain ⟨hlen, hz⟩ := hres_rem r hr
          exact ⟨hlen, fun j hj => hz j (Nat.lt_succ_iff.mp hj)⟩
        · rw [← hsp]
          have hsplit : ∀ (A B : Set (List (List K))),
              Submodule.span (Polynomial K) (rowVec m '' (A ∪ B)) =
              Submodule.span (Polynomial K) (rowVec m '' A) ⊔
              Submodule.span (Polynomial K) (rowVec m '' B) := fun A B => by
            rw [Set.image_union, Submodule.span_union]
          rw [hsplit { p | ∃ c, (c, p) ∈ st.1 } _, hsplit { p | ∃ c, (c, p) ∈ st.1 } _,
            ← hres_sp']
          congr 1
          congr 1
          ext v
          simp [hres1]
      | some p =>
        dsimp only
        obtain ⟨hp_len, hp_zeros, hp_monic⟩ := hres_piv p hres1
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · rw [List.map_append, List.map_singleton, List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton _ _, fun c hc c' hc' => ?_⟩
          rcases List.mem_map.mp hc with ⟨⟨c₀, p₀⟩, hmem, rfl⟩
          simp only [List.mem_singleton] at hc'
          subst hc'
          exact hcol_lt c₀ p₀ hmem
        · intro c q hq
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact hpiv c q hq1
          · simp only [List.mem_singleton, Prod.mk.injEq] at hq2
            rcases hq2 with ⟨rfl, rfl⟩
            exact ⟨hk, hp_len, hp_zeros, hp_monic⟩
        · intro c q hq
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact Nat.lt_succ_of_lt (hcol_lt c q hq1)
          · simp only [List.mem_singleton, Prod.mk.injEq] at hq2
            rcases hq2 with ⟨rfl, _⟩
            exact Nat.lt_succ_self _
        · intro r hr
          obtain ⟨hlen, hz⟩ := hres_rem r hr
          exact ⟨hlen, fun j hj => hz j (Nat.lt_succ_iff.mp hj)⟩
        · rw [← hsp]
          have hsplit : ∀ (A B : Set (List (List K))),
              Submodule.span (Polynomial K) (rowVec m '' (A ∪ B)) =
              Submodule.span (Polynomial K) (rowVec m '' A) ⊔
              Submodule.span (Polynomial K) (rowVec m '' B) := fun A B => by
            rw [Set.image_union, Submodule.span_union]
          have h1 :
              Submodule.span (Polynomial K)
                (rowVec m '' ({ q | ∃ c, (c, q) ∈ st.1 ++ [(k, p)] } ∪
                  { r | r ∈ (st.2.foldl (hnfColStep k) (none, [])).2 })) =
              Submodule.span (Polynomial K) (rowVec m '' { q | ∃ c, (c, q) ∈ st.1 }) ⊔
              Submodule.span (Polynomial K) (rowVec m '' ({ p } ∪
                { r | r ∈ (st.2.foldl (hnfColStep k) (none, [])).2 })) := by
            rw [← hsplit]
            congr 1
            ext v
            simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, List.mem_append,
              List.mem_singleton, Prod.mk.injEq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨w, (⟨c, hc1 | ⟨_, rfl⟩⟩ | hw2), rfl⟩
              · exact ⟨w, Or.inl ⟨c, hc1⟩, rfl⟩
              · exact ⟨w, Or.inr (Or.inl rfl), rfl⟩
              · exact ⟨w, Or.inr (Or.inr hw2), rfl⟩
            · rintro ⟨w, (⟨c, hc⟩ | rfl | hw2), rfl⟩
              · exact ⟨w, Or.inl ⟨c, Or.inl hc⟩, rfl⟩
              · exact ⟨w, Or.inl ⟨k, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩
              · exact ⟨w, Or.inr hw2, rfl⟩
          rw [h1]
          have h2 :
              ({ p } ∪ { r | r ∈ (st.2.foldl (hnfColStep k) (none, [])).2 } : Set _) =
              { q | (st.2.foldl (hnfColStep k) (none, [])).1 = some q } ∪
                { r | r ∈ (st.2.foldl (hnfColStep k) (none, [])).2 } := by
            ext q
            simp [hres1, eq_comm]
          rw [h2, hres_sp', hsplit]
  obtain ⟨hHNF, _, hrem_m, hsp_m⟩ := hinv m le_rfl
  refine ⟨hHNF, ?_⟩
  change hnfSpan m ((List.range m).foldl stepFn ([], rows.map (normPolyRow m))).1 = _
  rw [← hsp_m, hnfSpan]
  set st := (List.range m).foldl stepFn ([], rows.map (normPolyRow m))
  have hzero_rem : ∀ r ∈ st.2, rowVec m r = 0 := by
    intro r hr
    funext j
    exact (hrem_m r hr).2 j j.isLt
  rw [Set.image_union, Submodule.span_union]
  have hspan_rem : Submodule.span (Polynomial K) (rowVec m '' { r | r ∈ st.2 }) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro v ⟨r, hr, rfl⟩
    exact hzero_rem r hr
  rw [hspan_rem, sup_bot_eq]

lemma hnf_reduced_zero_of_mem_span {K : Type*} [Field K] (m : ℕ) :
    ∀ (pivs : List (ℕ × List (List K))) (u : Fin m → Polynomial K),
      IsHNF m pivs →
      u ∈ hnfSpan m pivs →
      (∀ c p, (c, p) ∈ pivs → ∃ hc : c < m, (u ⟨c, hc⟩).degree < (rowVec m p ⟨c, hc⟩).degree) →
      u = 0
  | [] => fun u _ hu _ => by
    have : hnfSpan m ([] : List (ℕ × List (List K))) = ⊥ := by
      simp [hnfSpan]
    rwa [this, Submodule.mem_bot] at hu
  | (col, p) :: rest => fun u hHNF hu hdeg => by
    have hrest_HNF : IsHNF m rest := by
      refine ⟨(List.pairwise_cons.mp hHNF.1).2, fun c q hq => hHNF.2 c q (List.mem_cons_of_mem _ hq)⟩
    have hrest_gt : ∀ c q, (c, q) ∈ rest → col < c := by
      intro c q hq
      exact (List.pairwise_cons.mp hHNF.1).1 c (List.mem_map.mpr ⟨(c, q), hq, rfl⟩)
    obtain ⟨hcol, hp_len, hp_zeros, hp_monic⟩ := hHNF.2 col p List.mem_cons_self
    have hspan_split : hnfSpan m ((col, p) :: rest) =
        Submodule.span (Polynomial K) {rowVec m p} ⊔ hnfSpan m rest := by
      dsimp only [hnfSpan]
      rw [← Submodule.span_union, ← Set.image_singleton, ← Set.image_union]
      congr 2
      ext q
      simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, hc | hc⟩
        · left; exact (Prod.mk.injEq _ _ _ _).mp hc |>.2
        · right; exact ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨col, Or.inl rfl⟩
        · exact ⟨c, Or.inr hc⟩
    rw [hspan_split, Submodule.mem_sup] at hu
    obtain ⟨up, hup, urest, hurest, hsum⟩ := hu
    rw [Submodule.mem_span_singleton] at hup
    obtain ⟨α, rfl⟩ := hup
    have hurest_col : urest ⟨col, hcol⟩ = 0 := by
      have hsub : hnfSpan m rest ≤
          Submodule.span (Polynomial K) { v : Fin m → Polynomial K | v ⟨col, hcol⟩ = 0 } := by
        rw [hnfSpan, Submodule.span_le]
        rintro _ ⟨q, ⟨c, hcq⟩, rfl⟩
        obtain ⟨_, _, hq_zeros, _⟩ := hrest_HNF.2 c q hcq
        exact Submodule.subset_span (hq_zeros ⟨col, hcol⟩ (hrest_gt c q hcq))
      have hmem := hsub hurest
      have hle : Submodule.span (Polynomial K) { v : Fin m → Polynomial K | v ⟨col, hcol⟩ = 0 } ≤
          LinearMap.ker (LinearMap.proj ⟨col, hcol⟩) := by
        rw [Submodule.span_le]
        intro v hv
        exact hv
      exact hle hmem
    have hα : α = 0 := by
      by_contra hα0
      obtain ⟨hc', hdeg_lt⟩ := hdeg col p List.mem_cons_self
      have hu_col : u ⟨col, hcol⟩ = α * rowVec m p ⟨col, hcol⟩ := by
        rw [← hsum]
        simp [hurest_col, smul_eq_mul]
      have hdeg_mul : (u ⟨col, hcol⟩).degree = α.degree + (rowVec m p ⟨col, hcol⟩).degree := by
        rw [hu_col, Polynomial.degree_mul]
      have hα_nonneg : (0 : WithBot ℕ) ≤ α.degree := by
        rw [Polynomial.degree_eq_natDegree hα0]
        exact WithBot.coe_nonneg.mpr (Nat.zero_le _)
      have hle_deg : (rowVec m p ⟨col, hcol⟩).degree ≤ (u ⟨col, hcol⟩).degree := by
        rw [hdeg_mul]
        exact le_add_of_nonneg_left hα_nonneg
      exact absurd hdeg_lt (not_lt_of_ge hle_deg)
    subst hα
    rw [zero_smul, zero_add] at hsum
    subst hsum
    exact hnf_reduced_zero_of_mem_span m rest urest hrest_HNF hurest
      (fun c q hq => hdeg c q (List.mem_cons_of_mem _ hq))

private lemma reduceModHNF_fold_spec {K : Type*} [Field K] [DecidableEq K] (m : ℕ) :
    ∀ (pivs : List (ℕ × List (List K))) (w : List (List K)),
      IsHNF m pivs → w.length = m →
      let w' := pivs.foldl (fun acc cp =>
        let q := (polyDivMod (acc.getD cp.1 []) (cp.2.getD cp.1 [])).1
        subPolyRow acc (scalePolyRow q cp.2)) w
      w'.length = m ∧
      rowVec m w - rowVec m w' ∈ hnfSpan m pivs ∧
      (∀ c p, (c, p) ∈ pivs → ∃ hc : c < m, (rowVec m w' ⟨c, hc⟩).degree < (rowVec m p ⟨c, hc⟩).degree) ∧
      (∀ j : Fin m, (∀ c p, (c, p) ∈ pivs → j.1 < c) → rowVec m w' j = rowVec m w j)
  | [] => fun w _ hw => by
    refine ⟨hw, ?_, fun _ _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
    simp
  | (col, p) :: rest => fun w hHNF hw => by
    have hrest_HNF : IsHNF m rest :=
      ⟨(List.pairwise_cons.mp hHNF.1).2, fun c q hq => hHNF.2 c q (List.mem_cons_of_mem _ hq)⟩
    have hrest_gt : ∀ c q, (c, q) ∈ rest → col < c := fun c q hq =>
      (List.pairwise_cons.mp hHNF.1).1 c (List.mem_map.mpr ⟨(c, q), hq, rfl⟩)
    obtain ⟨hcol, hp_len, hp_zeros, hp_monic⟩ := hHNF.2 col p List.mem_cons_self
    set qr := polyDivMod (w.getD col []) (p.getD col [])
    set w₁ := subPolyRow w (scalePolyRow qr.1 p)
    have hw₁_len : w₁.length = m :=
      subPolyRow_length hw (by simpa [scalePolyRow_length] using hp_len)
    have hw₁_vec : rowVec m w₁ = rowVec m w - listToPoly qr.1 • rowVec m p := by
      dsimp only [w₁]
      exact (rowVec_subPolyRow m hw (by simpa [scalePolyRow_length] using hp_len)).trans (by
        rw [rowVec_scalePolyRow m qr.1 hp_len])
    have hb_nz : listToPoly (p.getD col []) ≠ 0 := by
      change rowVec m p ⟨col, hcol⟩ ≠ 0
      exact hp_monic.ne_zero
    obtain ⟨hq_eq, hr_eq, _, _⟩ := polyDivMod_spec (w.getD col []) (p.getD col []) hb_nz
    have hcol_eq : rowVec m w₁ ⟨col, hcol⟩ = listToPoly (w.getD col []) % listToPoly (p.getD col []) := by
      rw [hw₁_vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change listToPoly (w.getD col []) - listToPoly qr.1 * listToPoly (p.getD col []) =
        listToPoly (w.getD col []) % listToPoly (p.getD col [])
      rw [hq_eq]
      have hdiv := EuclideanDomain.div_add_mod (listToPoly (w.getD col [])) (listToPoly (p.getD col []))
      calc listToPoly (w.getD col []) -
            (listToPoly (w.getD col []) / listToPoly (p.getD col [])) * listToPoly (p.getD col [])
          = (listToPoly (p.getD col []) * (listToPoly (w.getD col []) / listToPoly (p.getD col [])) +
              listToPoly (w.getD col []) % listToPoly (p.getD col [])) -
            (listToPoly (w.getD col []) / listToPoly (p.getD col [])) * listToPoly (p.getD col []) := by
              rw [hdiv]
        _ = listToPoly (w.getD col []) % listToPoly (p.getD col []) := by ring
    have hw₁_deg : (rowVec m w₁ ⟨col, hcol⟩).degree < (rowVec m p ⟨col, hcol⟩).degree := by
      rw [hcol_eq]
      exact Polynomial.degree_mod_lt _ hb_nz
    obtain ⟨hw'_len, hw'_diff, hw'_deg, hw'_lt⟩ := reduceModHNF_fold_spec m rest w₁ hrest_HNF hw₁_len
    rw [List.foldl_cons]
    dsimp only at hw'_len hw'_diff hw'_deg hw'_lt ⊢
    have hsub_mono : hnfSpan m rest ≤ hnfSpan m ((col, p) :: rest) := by
      apply Submodule.span_mono
      rintro v ⟨q, ⟨c, hcq⟩, rfl⟩
      exact ⟨q, ⟨c, List.mem_cons_of_mem _ hcq⟩, rfl⟩
    refine ⟨hw'_len, ?_, ?_, ?_⟩
    · have hdiff1 : rowVec m w - rowVec m w₁ ∈ hnfSpan m ((col, p) :: rest) := by
        have : rowVec m w - rowVec m w₁ = listToPoly qr.1 • rowVec m p := by
          rw [hw₁_vec]; abel
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, ⟨col, List.mem_cons_self⟩, rfl⟩)
      set w' := rest.foldl (fun acc cp =>
        let q := (polyDivMod (acc.getD cp.1 []) (cp.2.getD cp.1 [])).1
        subPolyRow acc (scalePolyRow q cp.2)) w₁
      have hdiff2 : rowVec m w₁ - rowVec m w' ∈ hnfSpan m ((col, p) :: rest) :=
        hsub_mono hw'_diff
      have hsum : rowVec m w - rowVec m w' =
          (rowVec m w - rowVec m w₁) + (rowVec m w₁ - rowVec m w') := by abel
      rw [hsum]
      exact Submodule.add_mem _ hdiff1 hdiff2
    · intro c q hq
      rcases List.mem_cons.mp hq with heq | hq'
      · cases heq
        refine ⟨hcol, ?_⟩
        rw [hw'_lt ⟨col, hcol⟩ (fun c' q' hc' => hrest_gt c' q' hc')]
        exact hw₁_deg
      · exact hw'_deg c q hq'
    · intro j hj
      have hj_col : j.1 < col := hj col p List.mem_cons_self
      have hj_rest : ∀ c q, (c, q) ∈ rest → j.1 < c := fun c q hq =>
        hj c q (List.mem_cons_of_mem _ hq)
      rw [hw'_lt j hj_rest, hw₁_vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hp_zeros j hj_col, mul_zero, sub_zero]

lemma reduceModHNF_spec {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    {pivs : List (ℕ × List (List K))} (hpiv : IsHNF m pivs) (v : List (List K)) :
    (reduceModHNF m pivs v).length = m ∧
    rowVec m v - rowVec m (reduceModHNF m pivs v) ∈ hnfSpan m pivs ∧
    (∀ c p, (c, p) ∈ pivs → ∃ hc : c < m,
      (rowVec m (reduceModHNF m pivs v) ⟨c, hc⟩).degree < (rowVec m p ⟨c, hc⟩).degree) := by
  obtain ⟨hlen, hdiff, hdeg, _⟩ :=
    reduceModHNF_fold_spec m pivs (normPolyRow m v) hpiv (normPolyRow_length m v)
  rw [rowVec_normPolyRow] at hdiff
  exact ⟨hlen, hdiff, hdeg⟩

lemma reduceModHNF_eq_zero_iff {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    {pivs : List (ℕ × List (List K))} (hpiv : IsHNF m pivs) (v : List (List K)) :
    rowVec m (reduceModHNF m pivs v) = 0 ↔ rowVec m v ∈ hnfSpan m pivs := by
  obtain ⟨_, hdiff, hdeg⟩ := reduceModHNF_spec hpiv v
  constructor
  · intro h0
    rw [h0, sub_zero] at hdiff
    exact hdiff
  · intro hv
    have hmem : rowVec m (reduceModHNF m pivs v) ∈ hnfSpan m pivs := by
      have : rowVec m (reduceModHNF m pivs v) =
          rowVec m v - (rowVec m v - rowVec m (reduceModHNF m pivs v)) := by abel
      rw [this]
      exact Submodule.sub_mem _ hv hdiff
    exact hnf_reduced_zero_of_mem_span m pivs _ hpiv hmem hdeg

lemma reduceModHNF_linComb_eq_zero_iff {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}
    {pivs : List (ℕ × List (List K))} (hpiv : IsHNF m pivs)
    (c : Fin n → K) (v : Fin n → List (List K)) :
    ∑ j : Fin n, c j • rowVec m (reduceModHNF m pivs (v j)) = 0 ↔
      ∑ j : Fin n, c j • rowVec m (v j) ∈ hnfSpan m pivs := by
  have hdiff :
      (∑ j : Fin n, c j • rowVec m (v j)) -
        (∑ j : Fin n, c j • rowVec m (reduceModHNF m pivs (v j))) ∈ hnfSpan m pivs := by
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← smul_sub]
    have hC : Polynomial.C (c j) • (rowVec m (v j) - rowVec m (reduceModHNF m pivs (v j))) =
        c j • (rowVec m (v j) - rowVec m (reduceModHNF m pivs (v j))) := by
      funext i; simp [Polynomial.smul_eq_C_mul]
    rw [← hC]
    exact Submodule.smul_mem _ _ (reduceModHNF_spec hpiv (v j)).2.1
  have hdeg : ∀ col p, (col, p) ∈ pivs → ∃ hc : col < m,
      ((∑ j : Fin n, c j • rowVec m (reduceModHNF m pivs (v j))) ⟨col, hc⟩).degree <
        (rowVec m p ⟨col, hc⟩).degree := by
    intro col p hcp
    obtain ⟨hc, hp_len, _, hp_monic⟩ := hpiv.2 col p hcp
    refine ⟨hc, ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Polynomial.smul_eq_C_mul]
    have hp_nonneg : (⊥ : WithBot ℕ) < (rowVec m p ⟨col, hc⟩).degree := by
      rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero]
      exact WithBot.bot_lt_coe _
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff hp_nonneg]
    intro j _
    obtain ⟨hc', hj_lt⟩ := (reduceModHNF_spec hpiv (v j)).2.2 col p hcp
    have hc_eq : (⟨col, hc⟩ : Fin m) = ⟨col, hc'⟩ := rfl
    rw [hc_eq]
    by_cases hcj : c j = 0
    · simp [hcj, hp_nonneg]
    · rw [Polynomial.degree_C_mul hcj]
      exact hj_lt
  constructor
  · intro h0
    rw [h0, sub_zero] at hdiff
    exact hdiff
  · intro hmem
    have hred_mem : ∑ j : Fin n, c j • rowVec m (reduceModHNF m pivs (v j)) ∈ hnfSpan m pivs := by
      have heq : ∑ j : Fin n, c j • rowVec m (reduceModHNF m pivs (v j)) =
          (∑ j : Fin n, c j • rowVec m (v j)) -
          ((∑ j : Fin n, c j • rowVec m (v j)) -
            ∑ j : Fin n, c j • rowVec m (reduceModHNF m pivs (v j))) := by abel
      rw [heq]
      exact Submodule.sub_mem _ hmem hdiff
    exact hnf_reduced_zero_of_mem_span m pivs _ hpiv hred_mem hdeg

lemma memHNF_iff {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    {pivs : List (ℕ × List (List K))} (hpiv : IsHNF m pivs) (v : List (List K)) :
    memHNF m pivs v = true ↔ rowVec m v ∈ hnfSpan m pivs := by
  rw [← reduceModHNF_eq_zero_iff hpiv v, memHNF]
  have hlen : (reduceModHNF m pivs v).length = m := (reduceModHNF_spec hpiv v).1
  rw [List.all_eq_true]
  constructor
  · intro hall
    funext i
    have hi : i.1 < (reduceModHNF m pivs v).length := lt_of_lt_of_eq i.isLt hlen.symm
    have hmem := List.getElem_mem hi
    have htri := hall _ hmem
    rw [List.isEmpty_iff] at htri
    dsimp only [rowVec]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      ← listToPoly_trimPoly, htri, listToPoly_nil]
    rfl
  · intro h0 e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have hk_m : k < m := lt_of_lt_of_eq hk hlen
    have h0k := congrFun h0 ⟨k, hk_m⟩
    dsimp only [rowVec] at h0k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h0k
    rw [List.isEmpty_iff]
    exact (listToPoly_eq_zero_iff_trimPoly _).mp h0k

lemma hnfContains_iff {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    {pivs₁ pivs₂ : List (ℕ × List (List K))} (hpiv₁ : IsHNF m pivs₁) :
    hnfContains m pivs₁ pivs₂ = true ↔ hnfSpan m pivs₂ ≤ hnfSpan m pivs₁ := by
  rw [hnfContains, List.all_eq_true]
  constructor
  · intro hall
    rw [hnfSpan, Submodule.span_le]
    rintro _ ⟨p, ⟨c, hc⟩, rfl⟩
    exact (memHNF_iff hpiv₁ p).mp (hall (c, p) hc)
  · intro hle cp hcp
    exact (memHNF_iff hpiv₁ cp.2).mpr
      (hle (Submodule.subset_span ⟨cp.2, ⟨cp.1, hcp⟩, rfl⟩))

end HNF

section HNFComputable

variable {K : Type*} [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]

omit [EffectiveField K] in
lemma computable_normPolyRow :
    Computable₂ (normPolyRow (K := K)) := by
  have hm : Computable (fun q : (ℕ × List (List K)) × ℕ => q.1.1) :=
    Computable.fst.comp Computable.fst
  have hr : Computable (fun q : (ℕ × List (List K)) × ℕ => q.1.2) :=
    Computable.snd.comp Computable.fst
  have hi : Computable (fun q : (ℕ × List (List K)) × ℕ => q.2) := Computable.snd
  have hitem := computable_trimPoly.comp (computable_list_getD hr hi (Computable.const ([] : List K)))
  exact (computable_list_map _
    (computable_list_range.comp (Computable.fst : Computable (fun p : ℕ × List (List K) => p.1)))
    hitem).to₂.of_eq fun _ => rfl

lemma computable_scalePolyRow :
    Computable₂ (scalePolyRow (K := K)) := by
  have hs : Computable (fun q : (List K × List (List K)) × List K => q.1.1) :=
    Computable.fst.comp Computable.fst
  have hx : Computable (fun q : (List K × List (List K)) × List K => q.2) := Computable.snd
  exact (computable_list_map _
    (Computable.snd : Computable (fun p : List K × List (List K) => p.2))
    (computable_polyMul.comp hs hx)).to₂.of_eq fun _ => rfl

lemma computable_addPolyRow :
    Computable₂ (addPolyRow (K := K)) := by
  have h : Computable (fun q : (List (List K) × List (List K)) × List K × List K =>
      polyAdd q.2.1 q.2.2) :=
    computable_polyAdd.comp
      (Computable.fst.comp (Computable.snd : Computable (fun q : (List (List K) × List (List K)) × List K × List K => q.2)))
      (Computable.snd.comp (Computable.snd : Computable (fun q : (List (List K) × List (List K)) × List K × List K => q.2)))
  exact (computable_list_zipWith
    (fun q : (List (List K) × List (List K)) × List K × List K => polyAdd q.2.1 q.2.2)
    (Computable.fst : Computable (fun p : List (List K) × List (List K) => p.1))
    (Computable.snd : Computable (fun p : List (List K) × List (List K) => p.2))
    h).to₂.of_eq fun _ => rfl

lemma computable_subPolyRow :
    Computable₂ (subPolyRow (K := K)) := by
  have h : Computable (fun q : (List (List K) × List (List K)) × List K × List K =>
      polySub q.2.1 q.2.2) :=
    computable_polySub.comp
      (Computable.fst.comp (Computable.snd : Computable (fun q : (List (List K) × List (List K)) × List K × List K => q.2)))
      (Computable.snd.comp (Computable.snd : Computable (fun q : (List (List K) × List (List K)) × List K × List K => q.2)))
  exact (computable_list_zipWith
    (fun q : (List (List K) × List (List K)) × List K × List K => polySub q.2.1 q.2.2)
    (Computable.fst : Computable (fun p : List (List K) × List (List K) => p.1))
    (Computable.snd : Computable (fun p : List (List K) × List (List K) => p.2))
    h).to₂.of_eq fun _ => rfl

lemma computable_combPolyRow :
    Computable (fun p : List K × List K × List (List K) × List (List K) =>
      combPolyRow p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hs : Computable (fun p : List K × List K × List (List K) × List (List K) => p.1) :=
    Computable.fst
  have ht : Computable (fun p : List K × List K × List (List K) × List (List K) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hr1 : Computable (fun p : List K × List K × List (List K) × List (List K) => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hr2 : Computable (fun p : List K × List K × List (List K) × List (List K) => p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact (computable_addPolyRow.comp
    (computable_scalePolyRow.comp hs hr1)
    (computable_scalePolyRow.comp ht hr2)).of_eq fun _ => rfl

private def hnfColStepNone {K : Type*} [Field K] [DecidableEq K]
    (a : List K) (st2 : List (List (List K))) (row : List (List K)) :
    Option (List (List K)) × List (List (List K)) :=
  let invLc := (a.getLastD 0)⁻¹
  (some (scalePolyRow [invLc] row), st2)

private def hnfColStepSome {K : Type*} [Field K] [DecidableEq K]
    (col : ℕ) (a : List K) (st2 : List (List (List K))) (row p : List (List K)) :
    Option (List (List K)) × List (List (List K)) :=
  let b := trimPoly (p.getD col [])
  let (s, t, u, v) := polyBezout b a
  (some (combPolyRow s t p row), combPolyRow u v p row :: st2)

private def hnfColStepAux {K : Type*} [Field K] [DecidableEq K]
    (col : ℕ) (a : List K) (st : Option (List (List K)) × List (List (List K)))
    (row : List (List K)) :
    Option (List (List K)) × List (List (List K)) :=
  Option.casesOn st.1 (hnfColStepNone a st.2 row) (fun p => hnfColStepSome col a st.2 row p)

private lemma computable_hnfColStepNone :
    Computable (fun q : List K × List (List (List K)) × List (List K) =>
      hnfColStepNone q.1 q.2.1 q.2.2) := by
  have ha : Computable (fun q : List K × List (List (List K)) × List (List K) => q.1) :=
    Computable.fst
  have hst2 : Computable (fun q : List K × List (List (List K)) × List (List K) => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hrow : Computable (fun q : List K × List (List (List K)) × List (List K) => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hinvLc := EffectiveField.computable_inv.comp
    (computable_list_getLastD.comp (Computable.pair ha (Computable.const (0 : K))))
  have hsc := computable_scalePolyRow.comp
    (Computable.list_cons.comp hinvLc (Computable.const ([] : List K))) hrow
  exact (Computable.pair (Computable.option_some.comp hsc) hst2).of_eq fun _ => rfl

private lemma computable_hnfColStepSome :
    Computable (fun q : (ℕ × List K × List (List (List K)) × List (List K)) × List (List K) =>
      hnfColStepSome q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) := by
  let Q := (ℕ × List K × List (List (List K)) × List (List K)) × List (List K)
  have hcol : Computable (fun q : Q => q.1.1) := Computable.fst.comp Computable.fst
  have ha : Computable (fun q : Q => q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hst2 : Computable (fun q : Q => q.1.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hrow : Computable (fun q : Q => q.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hp : Computable (fun q : Q => q.2) := Computable.snd
  have hb := computable_trimPoly.comp (computable_list_getD hp hcol (Computable.const ([] : List K)))
  have hbez := computable_polyBezout.comp hb ha
  have hs := Computable.fst.comp hbez
  have ht := Computable.fst.comp (Computable.snd.comp hbez)
  have hu := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hbez))
  have hv := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hbez))
  have hp1 := computable_combPolyRow.comp
    (Computable.pair hs (Computable.pair ht (Computable.pair hp hrow)))
  have hr1 := computable_combPolyRow.comp
    (Computable.pair hu (Computable.pair hv (Computable.pair hp hrow)))
  exact (Computable.pair (Computable.option_some.comp hp1) (Computable.list_cons.comp hr1 hst2)).of_eq
    fun _ => rfl

private lemma computable_hnfColStepAux :
    Computable (fun q : ℕ × List K × (Option (List (List K)) × List (List (List K))) × List (List K) =>
      hnfColStepAux q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let Q := ℕ × List K × (Option (List (List K)) × List (List (List K))) × List (List K)
  have hcol : Computable (fun q : Q => q.1) := Computable.fst
  have ha : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
  have hst1 : Computable (fun q : Q => q.2.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hst2 : Computable (fun q : Q => q.2.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hrow : Computable (fun q : Q => q.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hnone := computable_hnfColStepNone.comp (Computable.pair ha (Computable.pair hst2 hrow))
  have hsome : Computable₂ (fun (q : Q) (p : List (List K)) =>
      hnfColStepSome q.1 q.2.1 q.2.2.1.2 q.2.2.2 p) :=
    (computable_hnfColStepSome.comp
      (Computable.pair
        (Computable.pair (hcol.comp (Computable.fst : Computable (fun qp : Q × List (List K) => qp.1)))
          (Computable.pair (ha.comp (Computable.fst : Computable (fun qp : Q × List (List K) => qp.1)))
            (Computable.pair (hst2.comp (Computable.fst : Computable (fun qp : Q × List (List K) => qp.1)))
              (hrow.comp (Computable.fst : Computable (fun qp : Q × List (List K) => qp.1))))))
        (Computable.snd : Computable (fun qp : Q × List (List K) => qp.2)))).to₂
  exact (Computable.option_casesOn hst1 hnone hsome).of_eq fun _ => rfl

private lemma computable_hnfColStep :
    Computable (fun q : ℕ × (Option (List (List K)) × List (List (List K))) × List (List K) =>
      hnfColStep q.1 q.2.1 q.2.2) := by
  let Q := ℕ × (Option (List (List K)) × List (List (List K))) × List (List K)
  have hcol : Computable (fun q : Q => q.1) := Computable.fst
  have hst1 : Computable (fun q : Q => q.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hst : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
  have hrow : Computable (fun q : Q => q.2.2) := Computable.snd.comp Computable.snd
  have ha : Computable (fun q : Q => trimPoly (q.2.2.getD q.1 [])) :=
    computable_trimPoly.comp (computable_list_getD hrow hcol (Computable.const ([] : List K)))
  have hcond : Computable (fun q : Q => (trimPoly (q.2.2.getD q.1 [])).length == 0) :=
    Primrec.eq.decide.to_comp.comp (Computable.list_length.comp ha) (Computable.const 0)
  have hthen : Computable (fun q : Q => (q.2.1.1, q.2.2 :: q.2.1.2)) :=
    Computable.pair hst1 (Computable.list_cons.comp hrow (Computable.snd.comp hst))
  have helse := computable_hnfColStepAux.comp
    (Computable.pair hcol (Computable.pair ha (Computable.pair hst hrow)))
  refine (Computable.cond hcond hthen helse).of_eq fun q => ?_
  dsimp only [hnfColStep, hnfColStepAux]
  cases hq : trimPoly (q.2.2.getD q.1 []) with
  | nil => simp
  | cons _ _ =>
    simp only [List.length_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases q.2.1.1 <;> rfl

private def hnfColFold {K : Type*} [Field K] [DecidableEq K]
    (col : ℕ) (rows : List (List (List K))) :
    Option (List (List K)) × List (List (List K)) :=
  rows.foldl (hnfColStep col) (none, [])

private lemma computable_hnfColFold :
    Computable (fun p : ℕ × List (List (List K)) => hnfColFold p.1 p.2) := by
  have hstep := computable_hnfColStep.comp
    (Computable.pair
      (Computable.fst.comp (Computable.fst : Computable (fun q : (ℕ × List (List (List K))) × (Option (List (List K)) × List (List (List K))) × List (List K) => q.1)))
      (Computable.snd : Computable (fun q : (ℕ × List (List (List K))) × (Option (List (List K)) × List (List (List K))) × List (List K) => q.2)))
  exact (computable_list_foldl
    (fun q : (ℕ × List (List (List K))) × (Option (List (List K)) × List (List (List K))) × List (List K) =>
      hnfColStep q.1.1 q.2.1 q.2.2)
    (Computable.snd : Computable (fun p : ℕ × List (List (List K)) => p.2))
    (Computable.const ((none, []) : Option (List (List K)) × List (List (List K))))
    hstep).of_eq fun _ => rfl

private def hnfOuterApply {K : Type*}
    (st : List (ℕ × List (List K)) × List (List (List K))) (col : ℕ)
    (res : Option (List (List K)) × List (List (List K))) :
    List (ℕ × List (List K)) × List (List (List K)) :=
  Option.casesOn res.1 (st.1, res.2) (fun p => (st.1 ++ [(col, p)], res.2))

omit [Field K] [DecidableEq K] [EffectiveField K] in
private lemma computable_hnfOuterApply :
    Computable (fun q : (List (ℕ × List (List K)) × List (List (List K))) × ℕ ×
        (Option (List (List K)) × List (List (List K))) =>
      hnfOuterApply q.1 q.2.1 q.2.2) := by
  let S := List (ℕ × List (List K)) × List (List (List K))
  let Q := S × ℕ × (Option (List (List K)) × List (List (List K)))
  have hst1 : Computable (fun q : Q => q.1.1) := Computable.fst.comp Computable.fst
  have hcol : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
  have hres1 : Computable (fun q : Q => q.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hres2 : Computable (fun q : Q => q.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hnone : Computable (fun q : Q => (q.1.1, q.2.2.2)) :=
    Computable.pair hst1 hres2
  have hsome : Computable₂ (fun (q : Q) (p : List (List K)) =>
      (q.1.1 ++ [(q.2.1, p)], q.2.2.2)) := by
    have hq : Computable (fun qp : Q × List (List K) => qp.1) := Computable.fst
    have hp : Computable (fun qp : Q × List (List K) => qp.2) := Computable.snd
    have happ := Computable.list_append.comp (hst1.comp hq)
      (Computable.list_cons.comp (Computable.pair (hcol.comp hq) hp)
        (Computable.const ([] : List (ℕ × List (List K)))))
    exact (Computable.pair happ (hres2.comp hq)).to₂.of_eq fun _ => rfl
  exact (Computable.option_casesOn hres1 hnone hsome).of_eq fun _ => rfl

private def hnfOuterStep {K : Type*} [Field K] [DecidableEq K]
    (st : List (ℕ × List (List K)) × List (List (List K))) (col : ℕ) :
    List (ℕ × List (List K)) × List (List (List K)) :=
  hnfOuterApply st col (hnfColFold col st.2)

private lemma computable_hnfOuterStep :
    Computable (fun q : (List (ℕ × List (List K)) × List (List (List K))) × ℕ =>
      hnfOuterStep q.1 q.2) := by
  let S := List (ℕ × List (List K)) × List (List (List K))
  have hst : Computable (fun q : S × ℕ => q.1) := Computable.fst
  have hst2 : Computable (fun q : S × ℕ => q.1.2) := Computable.snd.comp Computable.fst
  have hcol : Computable (fun q : S × ℕ => q.2) := Computable.snd
  have hres := computable_hnfColFold.comp (Computable.pair hcol hst2)
  exact (computable_hnfOuterApply.comp (Computable.pair hst (Computable.pair hcol hres))).of_eq
    fun _ => rfl

lemma computable_hnfReduce : Computable₂ (hnfReduce (K := K)) := by
  let S := List (ℕ × List (List K)) × List (List (List K))
  have hinit : Computable (fun p : ℕ × List (List (List K)) =>
      (([] : List (ℕ × List (List K))), p.2.map (normPolyRow p.1))) :=
    Computable.pair (Computable.const ([] : List (ℕ × List (List K))))
      (computable_list_map _
        (Computable.snd : Computable (fun p : ℕ × List (List (List K)) => p.2))
        (computable_normPolyRow.comp
          (Computable.fst.comp (Computable.fst : Computable (fun q : (ℕ × List (List (List K))) × List (List K) => q.1)))
          (Computable.snd : Computable (fun q : (ℕ × List (List (List K))) × List (List K) => q.2))))
  have hstep : Computable (fun q : (ℕ × List (List (List K))) × S × ℕ =>
      hnfOuterStep q.2.1 q.2.2) :=
    computable_hnfOuterStep.comp Computable.snd
  have hfold := computable_list_foldl
    (fun q : (ℕ × List (List (List K))) × S × ℕ => hnfOuterStep q.2.1 q.2.2)
    (computable_list_range.comp (Computable.fst : Computable (fun p : ℕ × List (List (List K)) => p.1)))
    hinit hstep
  refine (Computable.fst.comp hfold).to₂.of_eq fun p => ?_
  dsimp only [hnfReduce]
  congr 1
  congr 1
  funext st col
  dsimp only [hnfOuterStep, hnfOuterApply, hnfColFold]
  cases (st.2.foldl (hnfColStep col) (none, [])).1 <;> rfl

private def reduceModHNFStep {K : Type*} [Field K] [DecidableEq K]
    (w : List (List K)) (cp : ℕ × List (List K)) : List (List K) :=
  let quo := (polyDivMod (w.getD cp.1 []) (cp.2.getD cp.1 [])).1
  subPolyRow w (scalePolyRow quo cp.2)

private lemma computable_reduceModHNFStep :
    Computable (fun q : List (List K) × (ℕ × List (List K)) =>
      reduceModHNFStep q.1 q.2) := by
  let Q := List (List K) × (ℕ × List (List K))
  have hw : Computable (fun q : Q => q.1) := Computable.fst
  have hcol : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
  have hp : Computable (fun q : Q => q.2.2) := Computable.snd.comp Computable.snd
  have hwc := computable_list_getD hw hcol (Computable.const ([] : List K))
  have hpc := computable_list_getD hp hcol (Computable.const ([] : List K))
  have hquo := Computable.fst.comp (computable_polyDivMod.comp hwc hpc)
  exact (computable_subPolyRow.comp hw (computable_scalePolyRow.comp hquo hp)).of_eq fun _ => rfl

lemma computable_reduceModHNF :
    Computable (fun p : ℕ × List (ℕ × List (List K)) × List (List K) =>
      reduceModHNF p.1 p.2.1 p.2.2) := by
  let P := ℕ × List (ℕ × List (List K)) × List (List K)
  have hinit : Computable (fun p : P => normPolyRow p.1 p.2.2) :=
    computable_normPolyRow.comp Computable.fst (Computable.snd.comp Computable.snd)
  have hpivs : Computable (fun p : P => p.2.1) := Computable.fst.comp Computable.snd
  have hstep : Computable (fun q : P × List (List K) × (ℕ × List (List K)) =>
      reduceModHNFStep q.2.1 q.2.2) :=
    computable_reduceModHNFStep.comp Computable.snd
  exact (computable_list_foldl
    (fun q : P × List (List K) × (ℕ × List (List K)) => reduceModHNFStep q.2.1 q.2.2)
    hpivs hinit hstep).of_eq fun _ => rfl

lemma computable_memHNF :
    Computable (fun p : ℕ × List (ℕ × List (List K)) × List (List K) =>
      memHNF p.1 p.2.1 p.2.2) := by
  have hpred : Computable (fun q : (ℕ × List (ℕ × List (List K)) × List (List K)) × List K =>
      (trimPoly q.2).isEmpty) :=
    (Primrec.eq.decide.to_comp.comp
      (Computable.list_length.comp (computable_trimPoly.comp Computable.snd))
      (Computable.const 0)).of_eq fun q => by
        cases trimPoly q.2 <;> rfl
  exact (computable_list_all _ computable_reduceModHNF hpred).of_eq fun _ => rfl

lemma computable_hnfContains :
    Computable (fun p : ℕ × List (ℕ × List (List K)) × List (ℕ × List (List K)) =>
      hnfContains p.1 p.2.1 p.2.2) := by
  let P := ℕ × List (ℕ × List (List K)) × List (ℕ × List (List K))
  have hm : Computable (fun q : P × (ℕ × List (List K)) => q.1.1) :=
    Computable.fst.comp Computable.fst
  have hp1 : Computable (fun q : P × (ℕ × List (List K)) => q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hp2 : Computable (fun q : P × (ℕ × List (List K)) => q.2.2) :=
    Computable.snd.comp Computable.snd
  exact (computable_list_all _
    (Computable.snd.comp (Computable.snd : Computable (fun p : P => p.2)))
    (computable_memHNF.comp (Computable.pair hm (Computable.pair hp1 hp2)))).of_eq fun _ => rfl

end HNFComputable

/-! ### 6. Submodule Chain Stabilization via Noetherianity and `Computable.find` -/

section ChainStabilization

def initHNF {K : Type*} [Field K] [DecidableEq K] (f : List K) : List (ℕ × List (List K)) :=
  hnfReduce ((trimPoly f).length - 1) [polyToCoordList f [1]]

def stepHNF {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K)) (pivs : List (ℕ × List (List K))) :
    List (ℕ × List (List K)) :=
  let m := (trimPoly f).length - 1
  let rows := pivs.map Prod.snd
  let newRows := gs.flatMap fun g => rows.map (mulByPolyCoord f g)
  hnfReduce m (rows ++ newRows)

def chainHNF {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K)) (k : ℕ) : List (ℕ × List (List K)) :=
  Nat.rec (initHNF f) (fun _ acc => stepHNF f gs acc) k

lemma chainHNF_isHNF {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K)) (k : ℕ) :
    IsHNF ((trimPoly f).length - 1) (chainHNF f gs k) := by
  induction k with
  | zero => exact (hnfReduce_spec _ _).1
  | succ k _ => exact (hnfReduce_spec _ _).1

lemma chainHNF_mono {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K)) (k : ℕ) :
    hnfSpan ((trimPoly f).length - 1) (chainHNF f gs k) ≤
      hnfSpan ((trimPoly f).length - 1) (chainHNF f gs (k + 1)) := by
  change hnfSpan ((trimPoly f).length - 1) (chainHNF f gs k) ≤
    hnfSpan ((trimPoly f).length - 1) (stepHNF f gs (chainHNF f gs k))
  rw [stepHNF, (hnfReduce_spec _ _).2, hnfSpan, Submodule.span_le]
  rintro _ ⟨p, ⟨c, hc⟩, rfl⟩
  exact Submodule.subset_span ⟨p, List.mem_append_left _ (List.mem_map.mpr ⟨(c, p), hc, rfl⟩), rfl⟩

lemma chainHNF_mono_le {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K)) {i j : ℕ} (hij : i ≤ j) :
    hnfSpan ((trimPoly f).length - 1) (chainHNF f gs i) ≤
      hnfSpan ((trimPoly f).length - 1) (chainHNF f gs j) := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (chainHNF_mono f gs _)

lemma chainHNF_stabilizes {K : Type*} [Field K] [DecidableEq K]
    (p : List K × List (List K)) :
    ∃ k, hnfContains ((trimPoly p.1).length - 1)
      (chainHNF p.1 p.2 k) (chainHNF p.1 p.2 (k + 1)) = true := by
  let m := (trimPoly p.1).length - 1
  let F : ℕ →o Submodule (Polynomial K) (Fin m → Polynomial K) :=
    ⟨fun k => hnfSpan m (chainHNF p.1 p.2 k), fun _ _ h => chainHNF_mono_le p.1 p.2 h⟩
  have : IsNoetherian (Polynomial K) (Fin m → Polynomial K) := isNoetherian_pi
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr this F
  refine ⟨k, (hnfContains_iff (chainHNF_isHNF p.1 p.2 k)).mpr ?_⟩
  exact (hk (k + 1) (Nat.le_succ k)).symm.le

noncomputable def stabIdx {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K)) : ℕ :=
  Nat.find (chainHNF_stabilizes (f, gs))

noncomputable def stabHNF {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K)) : List (ℕ × List (List K)) :=
  chainHNF f gs (stabIdx f gs)

lemma stabHNF_isHNF {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K)) :
    IsHNF ((trimPoly f).length - 1) (stabHNF f gs) :=
  chainHNF_isHNF f gs _

lemma trimPoly_len_sub_one_eq_natDegree {K : Type*} [Field K] [DecidableEq K]
    {f : List K} (hf : (listToPoly f).Monic) :
    (trimPoly f).length - 1 = (listToPoly f).natDegree := by
  have hf_ne : trimPoly f ≠ [] := by
    intro h0
    apply hf.ne_zero
    exact (listToPoly_eq_zero_iff_trimPoly f).mpr h0
  rw [← listToPoly_trimPoly f]
  exact (natDegree_listToPoly_of_isTrimmed (trimPoly_isTrimmed f) hf_ne).1.symm

private lemma evalCoord_rowVec_chainHNF_mem {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K))
    (hf : (listToPoly f).Monic) (hm : 1 ≤ (listToPoly f).natDegree)
    (hf_mem : listToPoly f ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs })) :
    ∀ k : ℕ, ∀ v ∈ hnfSpan ((trimPoly f).length - 1) (chainHNF f gs k),
      evalCoord (listToPoly f)
        (fun i : Fin (listToPoly f).natDegree =>
          v ⟨i.1, (trimPoly_len_sub_one_eq_natDegree hf).symm ▸ i.2⟩) ∈
        Algebra.adjoin K (listToPoly '' { g | g ∈ gs }) := by
  set R := Algebra.adjoin K (listToPoly '' { g | g ∈ gs })
  have hcomp_mem : ∀ q : Polynomial K, q.comp (listToPoly f) ∈ R := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp]
      exact R.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      exact R.mul_mem (R.algebraMap_mem a) (R.pow_mem hf_mem n)
  have hm_eq : (trimPoly f).length - 1 = (listToPoly f).natDegree :=
    trimPoly_len_sub_one_eq_natDegree hf
  have hlift : ∀ (S : Set (Fin ((trimPoly f).length - 1) → Polynomial K)),
      (∀ u ∈ S, evalCoord (listToPoly f) (fun i : Fin (listToPoly f).natDegree =>
        u ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) ∈ R) →
      ∀ v ∈ Submodule.span (Polynomial K) S,
        evalCoord (listToPoly f) (fun i : Fin (listToPoly f).natDegree =>
          v ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) ∈ R := by
    intro S hS v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact hS x hx
    | zero =>
      simp only [Pi.zero_apply]
      have hz : evalCoord (listToPoly f) (0 : Fin (listToPoly f).natDegree → Polynomial K) = 0 :=
        (evalCoordLM K (listToPoly f) (listToPoly f).natDegree).map_zero
      convert R.zero_mem using 1
    | add x y _ _ hx hy =>
      have hadd := (evalCoordLM K (listToPoly f) (listToPoly f).natDegree).map_add
        (fun i => x ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)
        (fun i => y ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)
      change evalCoord (listToPoly f) _ = evalCoord (listToPoly f) _ + evalCoord (listToPoly f) _ at hadd
      rw [show (fun i : Fin (listToPoly f).natDegree => (x + y) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) =
          (fun i => x ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) +
          (fun i => y ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) from rfl, hadd]
      exact R.add_mem hx hy
    | smul a x _ hx =>
      have hsmul := evalCoord_smul (listToPoly f) a (fun i : Fin (listToPoly f).natDegree =>
        x ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)
      change evalCoord (listToPoly f) (fun i => a * x ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) =
        a.comp (listToPoly f) * evalCoord (listToPoly f) _ at hsmul
      convert R.mul_mem (hcomp_mem a) hx using 1
  intro k
  induction k with
  | zero =>
    change ∀ v ∈ hnfSpan ((trimPoly f).length - 1) (initHNF f), _
    rw [initHNF, (hnfReduce_spec _ _).2]
    apply hlift
    rintro _ ⟨r, hr, rfl⟩
    simp only [Set.mem_ofPred_eq, List.mem_singleton] at hr
    subst hr
    have hr_vec : (fun i : Fin (listToPoly f).natDegree =>
        rowVec ((trimPoly f).length - 1) (polyToCoordList f [1]) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) =
        coordVec (listToPoly f) 1 := by
      funext i
      have h := congrFun (rowVec_polyToCoordList f [1] hf hm) i
      dsimp only [rowVec] at h ⊢
      rw [listToPoly_singleton, Polynomial.C_1] at h
      exact h
    rw [hr_vec, evalCoord_coordVec hm]
    exact R.one_mem
  | succ k ih =>
    change ∀ v ∈ hnfSpan ((trimPoly f).length - 1) (stepHNF f gs (chainHNF f gs k)), _
    rw [stepHNF, (hnfReduce_spec _ _).2]
    apply hlift
    rintro _ ⟨r, hr, rfl⟩
    rcases List.mem_append.mp hr with hr_old | hr_new
    · rcases List.mem_map.mp hr_old with ⟨⟨c, p⟩, hcp, rfl⟩
      exact ih _ (Submodule.subset_span ⟨p, ⟨c, hcp⟩, rfl⟩)
    · rcases List.mem_flatMap.mp hr_new with ⟨g, hg, hrmap⟩
      rcases List.mem_map.mp hrmap with ⟨r₀, hr₀, rfl⟩
      rcases List.mem_map.mp hr₀ with ⟨⟨c, p₀⟩, hcp₀, rfl⟩
      have hp₀_HNF : IsHNF ((trimPoly f).length - 1) (chainHNF f gs k) :=
        chainHNF_isHNF f gs k
      obtain ⟨_, hp₀_len, _, _⟩ := hp₀_HNF.2 c p₀ hcp₀
      have hp₀_len' : p₀.length = (listToPoly f).natDegree := hp₀_len.trans hm_eq
      have hmul_vec : (fun i : Fin (listToPoly f).natDegree =>
          rowVec ((trimPoly f).length - 1) (mulByPolyCoord f g p₀) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) =
          coordVec (listToPoly f) (listToPoly g *
            evalCoord (listToPoly f) (rowVec (listToPoly f).natDegree p₀)) := by
        funext i
        have h := congrFun (rowVec_mulByPolyCoord f g p₀ hf hm hp₀_len') i
        dsimp only [rowVec] at h ⊢
        exact h
      rw [hmul_vec, evalCoord_coordVec hm]
      have hr₀_mem : evalCoord (listToPoly f) (rowVec (listToPoly f).natDegree p₀) ∈ R := by
        have h' := ih _ (Submodule.subset_span ⟨p₀, ⟨c, hcp₀⟩, rfl⟩)
        exact h'
      exact R.mul_mem (Algebra.subset_adjoin ⟨g, hg, rfl⟩) hr₀_mem

lemma stabHNF_coord_mem_iff {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K))
    (hf : (listToPoly f).Monic) (hm : 1 ≤ (listToPoly f).natDegree)
    (hf_mem : listToPoly f ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs }))
    (p : Polynomial K) :
    (fun i : Fin ((trimPoly f).length - 1) =>
      coordVec (listToPoly f) p ⟨i.1, lt_of_lt_of_eq i.2 (trimPoly_len_sub_one_eq_natDegree hf)⟩) ∈
      hnfSpan ((trimPoly f).length - 1) (stabHNF f gs) ↔
    p ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs }) := by
  set m := (trimPoly f).length - 1
  set R := Algebra.adjoin K (listToPoly '' { g | g ∈ gs })
  set H := stabHNF f gs
  have hm_eq : m = (listToPoly f).natDegree := trimPoly_len_sub_one_eq_natDegree hf
  have hHNF : IsHNF m H := stabHNF_isHNF f gs
  have hstab_bool : hnfContains m (chainHNF f gs (stabIdx f gs))
      (chainHNF f gs (stabIdx f gs + 1)) = true :=
    Nat.find_spec (chainHNF_stabilizes (f, gs))
  have hstab_span : hnfSpan m (chainHNF f gs (stabIdx f gs + 1)) ≤ hnfSpan m H :=
    (hnfContains_iff hHNF).mp hstab_bool
  constructor
  · intro hp_mem
    have hev := evalCoord_rowVec_chainHNF_mem f gs hf hm hf_mem (stabIdx f gs) _ hp_mem
    have heval : (fun i : Fin (listToPoly f).natDegree =>
        coordVec (listToPoly f) p
          ⟨i.1, lt_of_lt_of_eq (lt_of_lt_of_eq i.2 hm_eq.symm) hm_eq⟩) =
        coordVec (listToPoly f) p := rfl
    rw [heval, evalCoord_coordVec hm] at hev
    exact hev
  · intro hp_R
    let toM : Polynomial K → (Fin m → Polynomial K) := fun q i =>
      coordVec (listToPoly f) q ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩
    have htoM_add : ∀ a b, toM (a + b) = toM a + toM b := fun a b => by
      funext i; exact congrFun (coordVec_add hf hm a b) _
    have htoM_smul : ∀ (c : K) a, toM (c • a) = c • toM a := fun c a => by
      funext i; exact congrFun (coordVec_smul_K hf hm c a) _
    have htoM_comp : ∀ (q a : Polynomial K), toM (q.comp (listToPoly f) * a) = q • toM a := fun q a => by
      funext i; exact congrFun (coordVec_comp_mul hf hm q a) _
    have hmul_g : ∀ g ∈ gs, ∀ y : Polynomial K, toM y ∈ hnfSpan m H →
        toM (listToPoly g * y) ∈ hnfSpan m H := by
      intro g hg y hy
      have hgen_closed : ∀ v ∈ hnfSpan m H,
          toM (listToPoly g * evalCoord (listToPoly f)
            (fun i => v ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) ∈ hnfSpan m H := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨r, ⟨c, hcr⟩, rfl⟩
          obtain ⟨_, hr_len, _, _⟩ := hHNF.2 c r hcr
          have hr_len' : r.length = (listToPoly f).natDegree := hr_len.trans hm_eq
          have hmem_next : rowVec m (mulByPolyCoord f g r) ∈
              hnfSpan m (chainHNF f gs (stabIdx f gs + 1)) := by
            change rowVec m (mulByPolyCoord f g r) ∈ hnfSpan m (stepHNF f gs H)
            rw [stepHNF, (hnfReduce_spec _ _).2]
            refine Submodule.subset_span ⟨mulByPolyCoord f g r, List.mem_append_right _ ?_, rfl⟩
            exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨r, List.mem_map.mpr ⟨(c, r), hcr, rfl⟩, rfl⟩⟩
          have hmem_H := hstab_span hmem_next
          have heq_mul : toM (listToPoly g * evalCoord (listToPoly f)
              (fun i => rowVec m r ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) =
              rowVec m (mulByPolyCoord f g r) := by
            funext i
            have h := congrFun (rowVec_mulByPolyCoord f g r hf hm hr_len') ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩
            dsimp only [toM, rowVec] at h ⊢
            exact h.symm
          rwa [heq_mul]
        | zero =>
          simp only [Pi.zero_apply]
          have hz : evalCoord (listToPoly f) (0 : Fin (listToPoly f).natDegree → Polynomial K) = 0 :=
            (evalCoordLM K (listToPoly f) (listToPoly f).natDegree).map_zero
          have h0 : toM 0 = 0 := by
            funext i
            dsimp only [toM]
            have hc0 : coordVec (listToPoly f) (0 : Polynomial K) = 0 := by
              apply evalCoord_injective hf hm le_rfl
              rw [evalCoord_coordVec hm]
              exact (evalCoordLM K (listToPoly f) (listToPoly f).natDegree).map_zero.symm
            rw [hc0]; rfl
          change toM (listToPoly g * evalCoord (listToPoly f) (0 : Fin (listToPoly f).natDegree → Polynomial K)) ∈ _
          rw [hz, mul_zero, h0]
          exact (hnfSpan m H).zero_mem
        | add u₁ u₂ _ _ hu₁ hu₂ =>
          have hadd := (evalCoordLM K (listToPoly f) (listToPoly f).natDegree).map_add
            (fun i => u₁ ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)
            (fun i => u₂ ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)
          change evalCoord (listToPoly f) (fun i => u₁ ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩ +
              u₂ ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) =
            evalCoord (listToPoly f) _ + evalCoord (listToPoly f) _ at hadd
          have hsplit : toM (listToPoly g * evalCoord (listToPoly f)
              (fun i => (u₁ + u₂) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) =
              toM (listToPoly g * evalCoord (listToPoly f)
                (fun i => u₁ ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) +
              toM (listToPoly g * evalCoord (listToPoly f)
                (fun i => u₂ ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) := by
            change toM (listToPoly g * evalCoord (listToPoly f)
              (fun i => u₁ ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩ +
                u₂ ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) = _
            rw [hadd, mul_add, htoM_add]
          rw [hsplit]
          exact (hnfSpan m H).add_mem hu₁ hu₂
        | smul q u _ hu =>
          have hsmul := evalCoord_smul (listToPoly f) q (fun i : Fin (listToPoly f).natDegree =>
            u ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)
          change evalCoord (listToPoly f) (fun i => q * u ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) =
            q.comp (listToPoly f) * evalCoord (listToPoly f) _ at hsmul
          have hsplit : toM (listToPoly g * evalCoord (listToPoly f)
              (fun i => (q • u) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) =
              q • toM (listToPoly g * evalCoord (listToPoly f)
                (fun i => u ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) := by
            change toM (listToPoly g * evalCoord (listToPoly f)
              (fun i => q * u ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩)) = _
            rw [hsmul, mul_left_comm, htoM_comp]
          rw [hsplit]
          exact (hnfSpan m H).smul_mem q hu
      have hev := hgen_closed (toM y) hy
      have heval_eq : evalCoord (listToPoly f)
          (fun i => toM y ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) = y := by
        have h : (fun i : Fin (listToPoly f).natDegree =>
            toM y ⟨i.1, lt_of_lt_of_eq i.2 hm_eq.symm⟩) =
            coordVec (listToPoly f) y := rfl
        rw [h, evalCoord_coordVec hm]
      rwa [heval_eq] at hev
    have hmul_R : ∀ x ∈ R, ∀ y : Polynomial K, toM y ∈ hnfSpan m H → toM (x * y) ∈ hnfSpan m H := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨g, hg, rfl⟩
        exact hmul_g g hg
      | algebraMap c =>
        intro y hy
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, htoM_smul]
        have hC : c • toM y = Polynomial.C c • toM y := by
          funext i; simp [Polynomial.smul_eq_C_mul]
        rw [hC]
        exact (hnfSpan m H).smul_mem (Polynomial.C c) hy
      | add x y _ _ hx hy =>
        intro z hz
        rw [add_mul, htoM_add]
        exact (hnfSpan m H).add_mem (hx z hz) (hy z hz)
      | mul x y _ _ hx hy =>
        intro z hz
        rw [mul_assoc]
        exact hx (y * z) (hy z hz)
    have h1 : toM 1 ∈ hnfSpan m H := by
      have hinit : toM 1 ∈ hnfSpan m (initHNF f) := by
        rw [initHNF, (hnfReduce_spec _ _).2]
        have heq : rowVec m (polyToCoordList f [1]) = toM 1 := by
          funext i
          have h := congrFun (rowVec_polyToCoordList f [1] hf hm) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩
          dsimp only [toM, rowVec] at h ⊢
          rw [listToPoly_singleton, Polynomial.C_1] at h
          exact h
        rw [← heq]
        exact Submodule.subset_span ⟨_, List.mem_singleton_self _, rfl⟩
      exact chainHNF_mono_le f gs (Nat.zero_le _) hinit
    simpa only [mul_one] using hmul_R p hp_R 1 h1

lemma stabHNF_list_mem_iff {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K))
    (hf : (listToPoly f).Monic) (hm : 1 ≤ (listToPoly f).natDegree)
    (hf_mem : listToPoly f ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs }))
    (p : List K) :
    rowVec ((trimPoly f).length - 1) (polyToCoordList f p) ∈
      hnfSpan ((trimPoly f).length - 1) (stabHNF f gs) ↔
    listToPoly p ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs }) := by
  have hm_eq := trimPoly_len_sub_one_eq_natDegree hf
  have hrow : rowVec ((trimPoly f).length - 1) (polyToCoordList f p) =
      (fun i : Fin ((trimPoly f).length - 1) =>
        coordVec (listToPoly f) (listToPoly p) ⟨i.1, hm_eq ▸ i.2⟩) := by
    funext i
    have h := congrFun (rowVec_polyToCoordList f p hf hm) ⟨i.1, hm_eq ▸ i.2⟩
    dsimp only [rowVec] at h ⊢
    exact h
  rw [hrow]
  exact stabHNF_coord_mem_iff f gs hf hm hf_mem (listToPoly p)

end ChainStabilization

section ChainComputable

variable {K : Type*} [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]

omit [Field K] [DecidableEq K] [EffectiveField K] in
private lemma computable_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} (h : α × β → List γ) (hf : Computable f) (hh : Computable h) :
    Computable (fun a => (f a).flatMap (fun b => h (a, b))) := by
  have hstep : Computable (fun q : α × β × List γ => h (q.1, q.2.1) ++ q.2.2) :=
    Computable.list_append.comp
      (hh.comp (Computable.pair
        (Computable.fst : Computable (fun q : α × β × List γ => q.1))
        (Computable.fst.comp (Computable.snd : Computable (fun q : α × β × List γ => q.2)))))
      (Computable.snd.comp (Computable.snd : Computable (fun q : α × β × List γ => q.2)))
  refine (computable_list_foldr (fun q : α × β × List γ => h (q.1, q.2.1) ++ q.2.2)
    hf (Computable.const ([] : List γ)) hstep).of_eq fun a => ?_
  induction (f a) with
  | nil => rfl
  | cons b l ih => simp [ih]

lemma computable_initHNF : Computable (initHNF (K := K)) := by
  let hm := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp (computable_trimPoly : Computable (trimPoly (K := K))))
    (Computable.const 1)
  let hrow := computable_polyToCoordList.comp
    (Computable.id : Computable (fun f : List K => f)) (Computable.const ([1] : List K))
  let hrows := Computable.list_cons.comp hrow (Computable.const ([] : List (List (List K))))
  exact (computable_hnfReduce.comp hm hrows).of_eq fun _ => rfl

private def stepHNFNewRow {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (rows : List (List (List K))) (g : List K) : List (List (List K)) :=
  rows.map (mulByPolyCoord f g)

private lemma computable_stepHNFNewRow :
    Computable (fun q : (List K × List (List (List K))) × List K =>
      stepHNFNewRow q.1.1 q.1.2 q.2) := by
  let Q := (List K × List (List (List K))) × List K
  let hf : Computable (fun q : Q => q.1.1) := Computable.fst.comp Computable.fst
  let hrows : Computable (fun q : Q => q.1.2) := Computable.snd.comp Computable.fst
  let hg : Computable (fun q : Q => q.2) := Computable.snd
  let hmap := computable_mulByPolyCoord.comp
    (Computable.pair (hf.comp (Computable.fst : Computable (fun q : Q × List (List K) => q.1)))
      (Computable.pair (hg.comp (Computable.fst : Computable (fun q : Q × List (List K) => q.1)))
        (Computable.snd : Computable (fun q : Q × List (List K) => q.2))))
  exact (computable_list_map _ hrows hmap).of_eq fun _ => rfl

lemma computable_stepHNF :
    Computable (fun p : (List K × List (List K)) × List (ℕ × List (List K)) =>
      stepHNF p.1.1 p.1.2 p.2) := by
  let P := (List K × List (List K)) × List (ℕ × List (List K))
  let hf : Computable (fun p : P => p.1.1) := Computable.fst.comp Computable.fst
  let hgs : Computable (fun p : P => p.1.2) := Computable.snd.comp Computable.fst
  let hpivs : Computable (fun p : P => p.2) := Computable.snd
  let hm := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp (computable_trimPoly.comp hf)) (Computable.const 1)
  let hrows := computable_list_map _ hpivs
    (Computable.snd.comp (Computable.snd : Computable (fun q : P × (ℕ × List (List K)) => q.2)))
  let hinner := computable_stepHNFNewRow.comp
    (Computable.pair (Computable.pair (hf.comp (Computable.fst : Computable (fun q : P × List K => q.1)))
        (hrows.comp (Computable.fst : Computable (fun q : P × List K => q.1))))
      (Computable.snd : Computable (fun q : P × List K => q.2)))
  let hnew := computable_list_flatMap _ hgs hinner
  exact (computable_hnfReduce.comp hm (Computable.list_append.comp hrows hnew)).of_eq fun _ => rfl

lemma computable_chainHNF :
    Computable (fun p : (List K × List (List K)) × ℕ => chainHNF p.1.1 p.1.2 p.2) := by
  let Q := (List K × List (List K)) × ℕ
  let hinit := computable_initHNF.comp
    (Computable.fst.comp (Computable.fst : Computable (fun p : Q => p.1)))
  let hstep := computable_stepHNF.comp (Computable.pair
    (Computable.fst.comp (Computable.fst : Computable (fun q : Q × ℕ × List (ℕ × List (List K)) => q.1)))
    (Computable.snd.comp (Computable.snd : Computable (fun q : Q × ℕ × List (ℕ × List (List K)) => q.2))))
  exact (Computable.nat_rec (Computable.snd : Computable (fun p : Q => p.2)) hinit hstep.to₂).of_eq
    fun _ => rfl

lemma computable_stabIdx :
    Computable (fun p : List K × List (List K) => stabIdx p.1 p.2) := by
  have hf : Computable (fun q : (List K × List (List K)) × ℕ => q.1.1) :=
    Computable.fst.comp Computable.fst
  have hgs : Computable (fun q : (List K × List (List K)) × ℕ => q.1.2) :=
    Computable.snd.comp Computable.fst
  have hk : Computable (fun q : (List K × List (List K)) × ℕ => q.2) := Computable.snd
  have hm := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp (computable_trimPoly.comp hf)) (Computable.const 1)
  have hc0 := computable_chainHNF.comp (Computable.pair (Computable.pair hf hgs) hk)
  have hc1 := computable_chainHNF.comp
    (Computable.pair (Computable.pair hf hgs) (Primrec.nat_add.to_comp.comp hk (Computable.const 1)))
  have hcomp := computable_hnfContains.comp (Computable.pair hm (Computable.pair hc0 hc1))
  have hpred : ComputablePred (fun q : (List K × List (List K)) × ℕ =>
      hnfContains ((trimPoly q.1.1).length - 1)
        (chainHNF q.1.1 q.1.2 q.2) (chainHNF q.1.1 q.1.2 (q.2 + 1)) = true) :=
    ⟨fun q => instDecidableEqBool _ true, hcomp.of_eq fun q => by
      dsimp
      by_cases h : hnfContains ((trimPoly q.1.1).length - 1)
          (chainHNF q.1.1 q.1.2 q.2) (chainHNF q.1.1 q.1.2 (q.2 + 1)) = true
      · simp [h]
      · have h' := Bool.eq_false_iff.mpr h
        simp [h']⟩
  exact (Computable.find hpred chainHNF_stabilizes).of_eq fun _ => rfl

lemma computable_stabHNF : Computable₂ (stabHNF (K := K)) := by
  exact (computable_chainHNF.comp
    (Computable.pair Computable.id computable_stabIdx)).to₂.of_eq fun _ => rfl

end ChainComputable

/-! ### 7. Minimal Positive-Degree Monic Generator and Greedy Division Test -/

section MinMonicAndGreedy

def xPowList {K : Type*} [Zero K] [One K] (j : ℕ) : List K :=
  List.replicate j 0 ++ [1]

lemma listToPoly_xPowList {K : Type*} [Semiring K] (j : ℕ) :
    listToPoly (xPowList (K := K) j) = Polynomial.X ^ j := by
  rw [xPowList, listToPoly_replicate_zero_append, listToPoly_singleton, Polynomial.C_1, mul_one]

def remXPow {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (pivs : List (ℕ × List (List K))) (j : ℕ) : List (List K) :=
  reduceModHNF ((trimPoly f).length - 1) pivs (polyToCoordList f (xPowList j))

def maxPolyLen {K : Type*} [Zero K] [DecidableEq K] (l : List (List K)) : ℕ :=
  l.foldl (fun acc p => max acc (trimPoly p).length) 0

def maxRowPolyLen {K : Type*} [Zero K] [DecidableEq K] (vecs : List (List (List K))) : ℕ :=
  vecs.foldl (fun acc v => max acc (maxPolyLen v)) 0

private lemma le_foldl_max {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (f x)) acc ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun a x => max a (f x)) acc
  | [], acc => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | y :: ys, acc => by
    obtain ⟨h1, h2⟩ := le_foldl_max f ys (max acc (f y))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx'

lemma le_maxRowPolyLen {K : Type*} [Zero K] [DecidableEq K]
    {vecs : List (List (List K))} {v : List (List K)} (hv : v ∈ vecs)
    {p : List K} (hp : p ∈ v) :
    (trimPoly p).length ≤ maxRowPolyLen vecs := by
  have h1 := (le_foldl_max (fun v => maxPolyLen v) vecs 0).2 v hv
  have h2 := (le_foldl_max (fun p => (trimPoly p).length) v 0).2 p hp
  exact le_trans h2 h1

lemma getD_le_maxRowPolyLen {K : Type*} [Zero K] [DecidableEq K]
    {vecs : List (List (List K))} {v : List (List K)} (hv : v ∈ vecs) (i : ℕ) :
    (trimPoly (v.getD i [])).length ≤ maxRowPolyLen vecs := by
  by_cases hi : i < v.length
  · have hmem : v.getD i [] ∈ v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact le_maxRowPolyLen hv hmem
  · have hnil : v.getD i [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    rw [hnil]
    exact Nat.zero_le _

def padTrim {K : Type*} [Zero K] [DecidableEq K] (D : ℕ) (p : List K) : List K :=
  (List.range D).map fun k => (trimPoly p).getD k 0

lemma padTrim_length {K : Type*} [Zero K] [DecidableEq K] (D : ℕ) (p : List K) :
    (padTrim D p).length = D := by
  simp [padTrim]

lemma padTrim_getD {K : Type*} [CommSemiring K] [DecidableEq K]
    (D : ℕ) (p : List K) {k : ℕ} (hk : k < D) :
    (padTrim D p).getD k 0 = (listToPoly p).coeff k := by
  rw [padTrim, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk),
    Option.getD_some, List.getElem_map, List.getElem_range, ← coeff_listToPoly,
    listToPoly_trimPoly]

def flattenVec {K : Type*} [Zero K] [DecidableEq K] (m D : ℕ) (v : List (List K)) : List K :=
  ((List.range m).map fun i => padTrim D (v.getD i [])).flatten

private lemma flatten_fixed_len {α : Type*} [Zero α] (D : ℕ) :
    ∀ (L : List (List α)), (∀ l ∈ L, l.length = D) →
      L.flatten.length = L.length * D ∧
      ∀ i k, i < L.length → k < D → L.flatten.getD (i * D + k) 0 = (L.getD i []).getD k 0
  | [], _ => ⟨by simp, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | l :: Ls, hL => by
    have hl : l.length = D := hL l List.mem_cons_self
    have hLs : ∀ x ∈ Ls, x.length = D := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    obtain ⟨hlen, hget⟩ := flatten_fixed_len D Ls hLs
    refine ⟨by simp [hlen, hl, Nat.succ_mul, Nat.add_comm], fun i k hi hk => ?_⟩
    rw [List.flatten_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hl ▸ hk),
        ← List.getD_eq_getElem?_getD]
      rfl
    | succ i' =>
      have hi' : i' < Ls.length := Nat.lt_of_succ_lt_succ hi
      have hidx : (i' + 1) * D + k = l.length + (i' * D + k) := by
        rw [hl, Nat.succ_mul]; omega
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [← List.getD_eq_getElem?_getD, hget i' k hi' hk]
      rfl

lemma flattenVec_getD {K : Type*} [CommSemiring K] [DecidableEq K]
    (m D : ℕ) (v : List (List K)) {i k : ℕ} (hi : i < m) (hk : k < D) :
    (flattenVec m D v).getD (i * D + k) 0 = (listToPoly (v.getD i [])).coeff k := by
  let L := (List.range m).map fun i => padTrim D (v.getD i [])
  have hL : ∀ l ∈ L, l.length = D := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨idx, _, rfl⟩
    exact padTrim_length D _
  have hL_len : L.length = m := by simp [L]
  have h := (flatten_fixed_len D L hL).2 i k (hL_len ▸ hi) hk
  change (flattenVec m D v).getD (i * D + k) 0 = (L.getD i []).getD k 0 at h
  rw [h]
  have hLi : L.getD i [] = padTrim D (v.getD i []) := by
    simp [L, List.getD_eq_getElem?_getD, hi]
  rw [hLi, padTrim_getD D _ hk]

lemma listToPoly_coeff_eq_zero_of_trimPoly_len_le {K : Type*} [CommSemiring K] [DecidableEq K]
    (p : List K) {k : ℕ} (hk : (trimPoly p).length ≤ k) :
    (listToPoly p).coeff k = 0 := by
  rw [← listToPoly_trimPoly, coeff_listToPoly, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hk, Option.getD_none]

lemma listToVec_flattenVec_linComb_iff {K : Type*} [Field K] [DecidableEq K]
    {m D j : ℕ} (v : Fin j → List (List K)) (w : List (List K))
    (hv_deg : ∀ r : Fin j, ∀ i : Fin m, (trimPoly ((v r).getD i.1 [])).length ≤ D)
    (hw_deg : ∀ i : Fin m, (trimPoly (w.getD i.1 [])).length ≤ D)
    (c : Fin j → K) :
    ∑ r : Fin j, c r • listToVec (m * D) (flattenVec m D (v r)) =
      listToVec (m * D) (flattenVec m D w) ↔
    ∑ r : Fin j, c r • rowVec m (v r) = rowVec m w := by
  constructor
  · intro hvec
    funext i
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, Polynomial.finsetSum_coeff,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
    by_cases hk : k < D
    · have hidx : i.1 * D + k < m * D := by
        calc i.1 * D + k < i.1 * D + D := Nat.add_lt_add_left hk _
          _ = (i.1 + 1) * D := (Nat.succ_mul i.1 D).symm
          _ ≤ m * D := Nat.mul_le_mul_right D i.isLt
      have hcoord := congrFun hvec ⟨i.1 * D + k, hidx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, listToVec] at hcoord
      simp_rw [flattenVec_getD m D _ i.isLt hk] at hcoord
      exact hcoord
    · have hk_ge : D ≤ k := Nat.le_of_not_lt hk
      have hw0 : (rowVec m w i).coeff k = 0 :=
        listToPoly_coeff_eq_zero_of_trimPoly_len_le _ (le_trans (hw_deg i) hk_ge)
      have hv0 : ∀ r : Fin j, (rowVec m (v r) i).coeff k = 0 := fun r =>
        listToPoly_coeff_eq_zero_of_trimPoly_len_le _ (le_trans (hv_deg r i) hk_ge)
      simp [hw0, hv0]
  · intro hpoly
    funext idx
    have hD_pos : 0 < D := by
      cases D with
      | zero => exact absurd idx.isLt (by simp)
      | succ D' => exact Nat.succ_pos D'
    let i : ℕ := idx.1 / D
    let k : ℕ := idx.1 % D
    have hk : k < D := Nat.mod_lt _ hD_pos
    have hi : i < m := by
      have : idx.1 < D * m := Nat.mul_comm m D ▸ idx.isLt
      exact Nat.div_lt_of_lt_mul this
    have hidx_eq : idx.1 = i * D + k := by
      calc idx.1 = D * (idx.1 / D) + idx.1 % D := (Nat.div_add_mod idx.1 D).symm
        _ = (idx.1 / D) * D + idx.1 % D := by rw [Nat.mul_comm D (idx.1 / D)]
    have hcoord := congrArg (fun p : Polynomial K => p.coeff k) (congrFun hpoly ⟨i, hi⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, Polynomial.finsetSum_coeff,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at hcoord
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, listToVec, hidx_eq]
    simp_rw [flattenVec_getD m D _ hi hk]
    exact hcoord

def testMinDegRows {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (pivs : List (ℕ × List (List K))) (j : ℕ) :
    ℕ × List (List K) × List K :=
  let m := (trimPoly f).length - 1
  let vecs := (List.range (j + 1)).map (remXPow f pivs)
  let D := maxRowPolyLen vecs
  let rows := (List.range j).map fun r => flattenVec m D (remXPow f pivs r)
  let target := flattenVec m D (remXPow f pivs j)
  (m * D, rows, target)

def testMinDeg {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (pivs : List (ℕ × List (List K))) (j : ℕ) : Bool :=
  let d := testMinDegRows f pivs j
  inSpan d.1 d.2.1 d.2.2

def minDeg {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (pivs : List (ℕ × List (List K))) : ℕ :=
  (((List.range ((trimPoly f).length - 1)).map Nat.succ).find? (testMinDeg f pivs)).getD
    ((trimPoly f).length - 1)

def combineRows {K : Type*} [Add K] [Mul K] [Zero K]
    (dims : ℕ) (rows : List (List K)) (c : List K) : List K :=
  (List.range dims).map fun idx =>
    (List.zipWith (fun coef r => coef * r.getD idx 0) c rows).foldl (· + ·) 0

private lemma foldl_add_eq {K : Type*} [AddMonoid K] :
    ∀ (l : List K) (init : K), l.foldl (· + ·) init = init + l.foldl (· + ·) 0
  | [], init => (add_zero init).symm
  | x :: xs, init => by
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_eq xs (init + x), foldl_add_eq xs x, add_assoc]

private lemma combineRows_getD {K : Type*} [AddCommMonoid K] [Mul K]
    (dims : ℕ) (rows : List (List K)) (c : List K) (hc : c.length = rows.length)
    {idx : ℕ} (hidx : idx < dims) :
    (combineRows dims rows c).getD idx 0 =
      ∑ r : Fin rows.length, c[r.1]'(lt_of_lt_of_eq r.isLt hc.symm) * (rows[r.1]).getD idx 0 := by
  rw [combineRows, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx),
    Option.getD_some, List.getElem_map, List.getElem_range]
  have hgen : ∀ (l₁ : List K) (rl : List (List K)) (hl : l₁.length = rl.length),
      (List.zipWith (fun coef r => coef * r.getD idx 0) l₁ rl).foldl (· + ·) 0 =
        ∑ r : Fin rl.length, l₁[r.1]'(lt_of_lt_of_eq r.isLt hl.symm) * (rl[r.1]).getD idx 0 := by
    intro l₁ rl
    induction rl generalizing l₁ with
    | nil =>
      intro hl
      have : l₁ = [] := List.length_eq_zero_iff.mp hl
      subst this
      simp
    | cons r₀ rs ih =>
      intro hl
      cases l₁ with
      | nil => simp at hl
      | cons c₀ cs =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        rw [List.zipWith_cons_cons, List.foldl_cons, zero_add, foldl_add_eq, ih cs hl]
        symm
        refine (Fin.sum_univ_succ (fun r : Fin (rs.length + 1) =>
          (c₀ :: cs)[r.1]'(lt_of_lt_of_eq r.isLt (congrArg Nat.succ hl).symm) *
            (r₀ :: rs)[r.1].getD idx 0)).trans ?_
        simp
  exact hgen c rows hc

def extractCoeffsPred {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    (dims : ℕ) (rows : List (List K)) (target : List K) (n : ℕ) : Bool :=
  !(inSpan dims rows target) ||
    match Encodable.decode₂ (List K) n with
    | some c =>
      (c.length == rows.length) &&
        (List.range dims).all fun idx => decide ((combineRows dims rows c).getD idx 0 = target.getD idx 0)
    | none => false

lemma extractCoeffs_exists {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    (p : ℕ × List (List K) × List K) :
    ∃ n, extractCoeffsPred p.1 p.2.1 p.2.2 n = true := by
  rcases p with ⟨dims, rows, target⟩
  by_cases hin : inSpan dims rows target = true
  · have hmem := (gaussReduce_mem_span_iff dims rows target).mp hin
    have himg : listToVec dims target ∈
        Submodule.span K (Set.range fun i : Fin rows.length => listToVec dims rows[i.1]) := by
      convert hmem using 2
      ext v
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨rows[i.1], List.getElem_mem i.isLt, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        exact ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp himg
    let cList : List K := List.ofFn c
    refine ⟨Encodable.encode cList, ?_⟩
    dsimp only [extractCoeffsPred]
    rw [hin, Bool.not_true, Bool.false_or, Encodable.decode₂_encode]
    dsimp only
    have hlen : cList.length = rows.length := by simp [cList]
    rw [beq_iff_eq.mpr hlen, Bool.true_and, List.all_eq_true]
    intro idx hidx
    rw [List.mem_range] at hidx
    rw [decide_eq_true_iff, combineRows_getD dims rows cList hlen hidx]
    have hcoord := congrFun hc ⟨idx, hidx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, listToVec] at hcoord
    rw [← hcoord]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [cList]
  · refine ⟨0, ?_⟩
    dsimp only [extractCoeffsPred]
    have hf := Bool.eq_false_iff.mpr hin
    rw [hf]
    simp

noncomputable def extractCoeffs {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    (dims : ℕ) (rows : List (List K)) (target : List K) : List K :=
  match Encodable.decode₂ (List K) (Nat.find (extractCoeffs_exists (dims, rows, target))) with
  | some c => c
  | none => []

noncomputable def minMonicRel {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    (f : List K) (pivs : List (ℕ × List (List K))) : List K :=
  let j := minDeg f pivs
  let d := testMinDegRows f pivs j
  let c := extractCoeffs d.1 d.2.1 d.2.2
  polySub (xPowList j) c

lemma listToPoly_natDegree_lt_length {K : Type*} [Field K] (c : List K) (n : ℕ)
    (hc : c.length ≤ n) :
    listToPoly c = 0 ∨ (listToPoly c).natDegree < n := by
  induction c generalizing n with
  | nil => left; simp [listToPoly_nil]
  | cons a as ih =>
    cases n with
    | zero => simp at hc
    | succ n' =>
      rw [listToPoly_cons]
      have hlen : as.length ≤ n' := by simpa using hc
      rcases ih n' hlen with h0 | hlt
      · rw [h0, mul_zero, add_zero]
        by_cases ha : a = 0
        · left; simp [ha]
        · right; rw [Polynomial.natDegree_C]; omega
      · by_cases hX0 : Polynomial.X * listToPoly as = 0
        · rw [hX0, add_zero]
          by_cases ha : a = 0
          · left; simp [ha]
          · right; rw [Polynomial.natDegree_C]; omega
        · right
          have hdeg_as : listToPoly as ≠ 0 := fun h => hX0 (by simp [h])
          have hdeg_X : (Polynomial.X * listToPoly as).natDegree = (listToPoly as).natDegree + 1 := by
            rw [mul_comm Polynomial.X (listToPoly as), Polynomial.natDegree_mul_X hdeg_as]
          have hdeg_le := Polynomial.natDegree_add_le (Polynomial.C a) (Polynomial.X * listToPoly as)
          rw [Polynomial.natDegree_C, hdeg_X] at hdeg_le
          omega

private lemma rowVec_remXPow_linComb_iff {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K))
    (hf : (listToPoly f).Monic) (hm : 1 ≤ (listToPoly f).natDegree)
    (hf_mem : listToPoly f ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs }))
    (j : ℕ) (c : Fin j → K) :
    (∑ r : Fin j, c r • rowVec ((trimPoly f).length - 1) (remXPow f (stabHNF f gs) r.1) =
      rowVec ((trimPoly f).length - 1) (remXPow f (stabHNF f gs) j)) ↔
    (Polynomial.X ^ j - ∑ r : Fin j, Polynomial.C (c r) * Polynomial.X ^ r.1) ∈
      Algebra.adjoin K (listToPoly '' { g | g ∈ gs }) := by
  set m := (trimPoly f).length - 1
  set H := stabHNF f gs
  have hHNF : IsHNF m H := stabHNF_isHNF f gs
  have hm_eq : m = (listToPoly f).natDegree := trimPoly_len_sub_one_eq_natDegree hf
  let c' : Fin (j + 1) → K := fun r => if h : r.1 < j then c ⟨r.1, h⟩ else -1
  let v' : Fin (j + 1) → List (List K) := fun r => polyToCoordList f (xPowList r.1)
  have hsum_eq :
      ∑ r : Fin (j + 1), c' r • rowVec m (reduceModHNF m H (v' r)) =
        (∑ r : Fin j, c r • rowVec m (remXPow f H r.1)) - rowVec m (remXPow f H j) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, c',
      neg_smul, one_smul, ← sub_eq_add_neg]
    rfl
  rw [← sub_eq_zero, ← hsum_eq, reduceModHNF_linComb_eq_zero_iff hHNF c' v']
  have hr_eq : ∀ r : ℕ, rowVec m (polyToCoordList f (xPowList r)) =
      fun i : Fin m => coordVec (listToPoly f) (Polynomial.X ^ r)
        ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩ := fun r => by
    funext i
    have h := congrFun (rowVec_polyToCoordList f (xPowList r) hf hm) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩
    dsimp only [rowVec] at h ⊢
    rw [listToPoly_xPowList] at h
    exact h
  have hlin : ∀ (n : ℕ) (a : Fin n → K) (p : Fin n → Polynomial K) (i : Fin m),
      ∑ r : Fin n, Polynomial.C (a r) * coordVec (listToPoly f) (p r) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩ =
        coordVec (listToPoly f) (∑ r : Fin n, Polynomial.C (a r) * p r)
          ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩ := by
    intro n
    induction n with
    | zero =>
      intro a p i
      have h0 : coordVec (listToPoly f) (0 : Polynomial K) = 0 := by
        apply evalCoord_injective hf hm le_rfl
        rw [evalCoord_coordVec hm]
        exact (evalCoordLM K (listToPoly f) (listToPoly f).natDegree).map_zero.symm
      simp [h0]
    | succ n ih =>
      intro a p i
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ih]
      have hadd := congrFun (coordVec_add hf hm
        (∑ r : Fin n, Polynomial.C (a r.castSucc) * p r.castSucc)
        (Polynomial.C (a (Fin.last n)) * p (Fin.last n))) ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩
      have hsmul := congrFun (coordVec_smul_K hf hm (a (Fin.last n)) (p (Fin.last n)))
        ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩
      simp only [Pi.add_apply, Pi.smul_apply, Polynomial.smul_eq_C_mul] at hadd hsmul
      rw [hadd, hsmul]
  have hcoord_eq : ∑ r : Fin (j + 1), c' r • rowVec m (v' r) =
      fun i : Fin m =>
        coordVec (listToPoly f)
          ((∑ r : Fin j, Polynomial.C (c r) * Polynomial.X ^ r.1) - Polynomial.X ^ j)
          ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩ := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Polynomial.smul_eq_C_mul, v', hr_eq]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, c']
    rw [hlin j c (fun r => Polynomial.X ^ r.1) i, Polynomial.C_neg, Polynomial.C_1, neg_mul, one_mul]
    have hneg := congrFun (coordVec_smul_K hf hm (-1 : K) (Polynomial.X ^ j))
      ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩
    have hsub := congrFun (coordVec_add hf hm
      (∑ r : Fin j, Polynomial.C (c r) * Polynomial.X ^ r.1) (-(Polynomial.X ^ j)))
      ⟨i.1, lt_of_lt_of_eq i.2 hm_eq⟩
    simp only [Pi.smul_apply, Polynomial.smul_eq_C_mul, map_neg, map_one, neg_mul, one_mul,
      Pi.add_apply, ← sub_eq_add_neg] at hneg hsub
    rw [← hneg, ← hsub]
  rw [hcoord_eq, stabHNF_coord_mem_iff f gs hf hm hf_mem]
  constructor
  · intro h
    have := (Algebra.adjoin K (listToPoly '' { g | g ∈ gs })).neg_mem h
    simpa [neg_sub] using this
  · intro h
    have := (Algebra.adjoin K (listToPoly '' { g | g ∈ gs })).neg_mem h
    simpa [neg_sub] using this

lemma testMinDeg_iff {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (gs : List (List K))
    (hf : (listToPoly f).Monic) (hm : 1 ≤ (listToPoly f).natDegree)
    (hf_mem : listToPoly f ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs }))
    (j : ℕ) :
    testMinDeg f (stabHNF f gs) j = true ↔
      ∃ c : Fin j → K,
        (Polynomial.X ^ j - ∑ r : Fin j, Polynomial.C (c r) * Polynomial.X ^ r.1) ∈
          Algebra.adjoin K (listToPoly '' { g | g ∈ gs }) := by
  set m := (trimPoly f).length - 1
  set H := stabHNF f gs
  set vecs := (List.range (j + 1)).map (remXPow f H)
  set D := maxRowPolyLen vecs
  set rows := (List.range j).map fun r => flattenVec m D (remXPow f H r)
  set target := flattenVec m D (remXPow f H j)
  have hrem_deg : ∀ r ≤ j, ∀ i : Fin m, (trimPoly ((remXPow f H r).getD i.1 [])).length ≤ D :=
    fun r hr i => getD_le_maxRowPolyLen
      (List.mem_map.mpr ⟨r, List.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩) i.1
  change inSpan (m * D) rows target = true ↔ _
  rw [gaussReduce_mem_span_iff]
  have himg : listToVec (m * D) '' { r | r ∈ rows } =
      Set.range (fun r : Fin j => listToVec (m * D) (flattenVec m D (remXPow f H r.1))) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, rows, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨⟨r, hr⟩, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨flattenVec m D (remXPow f H r.1), ⟨r.1, r.isLt, rfl⟩, rfl⟩
  rw [himg, Submodule.mem_span_range_iff_exists_fun K]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (rowVec_remXPow_linComb_iff f gs hf hm hf_mem j c).mp ?_⟩
    exact (listToVec_flattenVec_linComb_iff
      (fun r : Fin j => remXPow f H r.1) (remXPow f H j)
      (fun r i => hrem_deg r.1 (Nat.le_of_lt r.isLt) i)
      (fun i => hrem_deg j le_rfl i) c).mp hc
  · rintro ⟨c, hc⟩
    refine ⟨c, (listToVec_flattenVec_linComb_iff
      (fun r : Fin j => remXPow f H r.1) (remXPow f H j)
      (fun r i => hrem_deg r.1 (Nat.le_of_lt r.isLt) i)
      (fun i => hrem_deg j le_rfl i) c).mpr ?_⟩
    exact (rowVec_remXPow_linComb_iff f gs hf hm hf_mem j c).mpr hc

private lemma extractCoeffs_spec {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    {dims : ℕ} {rows : List (List K)} {target : List K} (hin : inSpan dims rows target = true) :
    let c := extractCoeffs dims rows target
    c.length = rows.length ∧
      ∀ idx < dims, (combineRows dims rows c).getD idx 0 = target.getD idx 0 := by
  dsimp only [extractCoeffs]
  set n := Nat.find (extractCoeffs_exists (dims, rows, target))
  have hfind : extractCoeffsPred dims rows target n = true :=
    Nat.find_spec (extractCoeffs_exists (dims, rows, target))
  dsimp only [extractCoeffsPred] at hfind
  rw [hin, Bool.not_true, Bool.false_or] at hfind
  cases hdec : Encodable.decode₂ (List K) n with
  | none => rw [hdec] at hfind; simp at hfind
  | some c₀ =>
    rw [hdec] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hfind
    exact hfind

private lemma minMonicRel_hvec_eq {K : Type*} [Field K] [DecidableEq K]
    (f : List K) (H : List (ℕ × List (List K))) (j : ℕ) (c : List K)
    (hc_rows : c.length = (testMinDegRows f H j).2.1.length)
    (hc_get : ∀ idx < (testMinDegRows f H j).1,
      (combineRows (testMinDegRows f H j).1 (testMinDegRows f H j).2.1 c).getD idx 0 =
        (testMinDegRows f H j).2.2.getD idx 0) :
    let m := (trimPoly f).length - 1
    let D := maxRowPolyLen ((List.range (j + 1)).map (remXPow f H))
    let hc_len : c.length = j := hc_rows.trans (by simp [testMinDegRows])
    let cFun : Fin j → K := fun r => c[r.1]'(lt_of_lt_of_eq r.isLt hc_len.symm)
    ∑ r : Fin j, cFun r • listToVec (m * D) (flattenVec m D (remXPow f H r.1)) =
      listToVec (m * D) (flattenVec m D (remXPow f H j)) := by
  intro m D hc_len cFun
  funext idx
  set d := testMinDegRows f H j
  have hidx : idx.1 < d.1 := idx.isLt
  have hget := hc_get idx.1 hidx
  rw [combineRows_getD d.1 d.2.1 c hc_rows hidx] at hget
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, listToVec]
  change _ = d.2.2.getD idx.1 0
  rw [← hget]
  have hd_rows_len : d.2.1.length = j := by simp [d, testMinDegRows]
  have hlhs' : (∑ r : Fin j, cFun r * (flattenVec m D (remXPow f H r.1)).getD idx.1 0) =
      ∑ r ∈ Finset.range j, c.getD r 0 * (flattenVec m D (remXPow f H r)).getD idx.1 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun r => c.getD r 0 * (flattenVec m D (remXPow f H r)).getD idx.1 0) j]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [cFun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (lt_of_lt_of_eq r.isLt hc_len.symm), Option.getD_some]
  have hrhs' : (∑ r : Fin d.2.1.length,
        c[r.1]'(lt_of_lt_of_eq r.isLt hc_rows.symm) * (d.2.1[r.1]).getD idx.1 0) =
      ∑ r ∈ Finset.range j, c.getD r 0 * (flattenVec m D (remXPow f H r)).getD idx.1 0 := by
    rw [← congrArg Finset.range hd_rows_len, ← Fin.sum_univ_eq_sum_range
      (fun r => c.getD r 0 * (flattenVec m D (remXPow f H r)).getD idx.1 0) d.2.1.length]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr_lt : r.1 < j := hd_rows_len ▸ r.isLt
    have hrow_r : d.2.1[r.1] = flattenVec m D (remXPow f H r.1) := by
      simp only [d, testMinDegRows, D, List.getElem_map, List.getElem_range]
      rfl
    rw [hrow_r]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (lt_of_lt_of_eq r.isLt hc_rows.symm), Option.getD_some]
  exact hlhs'.trans hrhs'.symm

lemma minMonicRel_spec {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    (f : List K) (gs : List (List K))
    (hf : (listToPoly f).Monic) (hm : 1 ≤ (listToPoly f).natDegree)
    (hf_mem : listToPoly f ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs })) :
    let h := listToPoly (minMonicRel f (stabHNF f gs))
    h.Monic ∧
    1 ≤ h.natDegree ∧
    h.natDegree ≤ (listToPoly f).natDegree ∧
    h ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs }) ∧
    (∀ q ∈ Algebra.adjoin K (listToPoly '' { g | g ∈ gs }), 0 < q.natDegree → h.natDegree ≤ q.natDegree) := by
  set R := Algebra.adjoin K (listToPoly '' { g | g ∈ gs })
  set H := stabHNF f gs
  set m := (trimPoly f).length - 1
  have hm_eq : m = (listToPoly f).natDegree := trimPoly_len_sub_one_eq_natDegree hf
  have hm_pos : 1 ≤ m := hm_eq.symm ▸ hm
  have htest_m : testMinDeg f H m = true := by
    rw [testMinDeg_iff f gs hf hm hf_mem m]
    refine ⟨fun r => -(listToPoly f).coeff r.1, ?_⟩
    have hsum : listToPoly f = (∑ i ∈ Finset.range m, Polynomial.C ((listToPoly f).coeff i) * Polynomial.X ^ i) +
        Polynomial.X ^ m := by
      have h1 := Polynomial.as_sum_range_C_mul_X_pow (listToPoly f)
      rw [← hm_eq, Finset.sum_range_succ] at h1
      have hlc : (listToPoly f).coeff m = 1 := by rw [hm_eq]; exact hf.leadingCoeff
      rw [hlc, Polynomial.C_1, one_mul] at h1
      exact h1
    have hsum_fin : ∑ r : Fin m, Polynomial.C (-((listToPoly f).coeff r.1)) * Polynomial.X ^ r.1 =
        -(∑ i ∈ Finset.range m, Polynomial.C ((listToPoly f).coeff i) * Polynomial.X ^ i) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (-((listToPoly f).coeff k)) * Polynomial.X ^ k) m]
      simp [Polynomial.C_neg, Finset.sum_neg_distrib]
    rw [hsum_fin, sub_neg_eq_add, add_comm, ← hsum]
    exact hf_mem
  set j := minDeg f H
  set cands := (List.range m).map Nat.succ
  have hm_in : m ∈ cands := by
    simp only [cands, List.mem_map, List.mem_range]
    exact ⟨m - 1, by omega, by omega⟩
  have hfind_some : ∃ k, cands.find? (testMinDeg f H) = some k := by
    by_contra hnone
    have : cands.find? (testMinDeg f H) = none := by
      cases h : cands.find? (testMinDeg f H) with
      | none => rfl
      | some k => exact absurd ⟨k, h⟩ hnone
    have hfalse := List.find?_eq_none.mp this m hm_in
    simp [htest_m] at hfalse
  obtain ⟨k₀, hk₀⟩ := hfind_some
  have hj_eq : j = k₀ := by
    dsimp only [j, minDeg]
    change (cands.find? (testMinDeg f H)).getD m = k₀
    rw [hk₀]; rfl
  have hk₀_mem : k₀ ∈ cands := List.mem_of_find?_eq_some hk₀
  have hj_range : 1 ≤ j ∧ j ≤ m := by
    rw [hj_eq]
    rcases List.mem_map.mp hk₀_mem with ⟨r, hr, rfl⟩
    rw [List.mem_range] at hr
    omega
  have hj_test : testMinDeg f H j = true := by
    rw [hj_eq]
    exact List.find?_some hk₀
  have hj_min : ∀ d, 1 ≤ d → d < j → testMinDeg f H d = false := by
    intro d hd1 hdj
    rw [hj_eq] at hdj
    obtain ⟨_, l₁, l₂, heq, hnone_l₁⟩ := List.find?_eq_some_iff_append.mp hk₀
    have hd_mem : d ∈ cands := by
      simp only [cands, List.mem_map, List.mem_range]
      exact ⟨d - 1, by omega, by omega⟩
    have hd_not_l2 : d ∉ k₀ :: l₂ := by
      intro hmem
      have hord : ∀ x ∈ k₀ :: l₂, k₀ ≤ x := by
        have hsorted : cands.Pairwise (· < ·) := by
          apply List.Pairwise.map Nat.succ (fun _ _ h => Nat.succ_lt_succ h)
          exact List.pairwise_lt_range
        rw [heq] at hsorted
        have hsub : (k₀ :: l₂).Pairwise (· < ·) := (List.pairwise_append.mp hsorted).2.1
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hsub).1 x hx')
      have := hord d hmem
      omega
    have hd_l1 : d ∈ l₁ := by
      rw [heq] at hd_mem
      exact (List.mem_append.mp hd_mem).resolve_right hd_not_l2
    have hnot := hnone_l₁ d hd_l1
    simpa using hnot
  set d := testMinDegRows f H j
  set c := extractCoeffs d.1 d.2.1 d.2.2
  have hc_spec := extractCoeffs_spec (K := K) hj_test
  have hd_rows_len : d.2.1.length = j := by simp [d, testMinDegRows]
  have hc_len : c.length = j := hc_spec.1.trans hd_rows_len
  have hdeg_c : listToPoly c = 0 ∨ (listToPoly c).natDegree < j :=
    listToPoly_natDegree_lt_length c j hc_len.le
  have hpoly_eq : listToPoly (minMonicRel f H) = Polynomial.X ^ j - listToPoly c := by
    dsimp only [minMonicRel]
    change listToPoly (polySub (xPowList j) c) = _
    rw [listToPoly_polySub, listToPoly_xPowList]
  have hmonic : (listToPoly (minMonicRel f H)).Monic := by
    rw [hpoly_eq]
    rcases hdeg_c with hc0 | hclt
    · rw [hc0, sub_zero]; exact Polynomial.monic_X_pow j
    · apply Polynomial.monic_X_pow_sub
      by_cases hc0 : listToPoly c = 0
      · simp [hc0]
      · rw [Polynomial.degree_eq_natDegree hc0]
        exact WithBot.coe_lt_coe.mpr hclt
  have hdeg_h : (listToPoly (minMonicRel f H)).natDegree = j := by
    rw [hpoly_eq]
    rcases hdeg_c with hc0 | hclt
    · rw [hc0, sub_zero, Polynomial.natDegree_X_pow]
    · have hlt_X : (listToPoly c).natDegree < (Polynomial.X ^ j : Polynomial K).natDegree := by
        rw [Polynomial.natDegree_X_pow]; exact hclt
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_X, Polynomial.natDegree_X_pow]
  have hc_sum_eq : listToPoly c = ∑ r : Fin j, Polynomial.C (c[r.1]'(lt_of_lt_of_eq r.isLt hc_len.symm)) * Polynomial.X ^ r.1 := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < j
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [↓reduceIte, mul_one]
        rw [coeff_listToPoly, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (lt_of_lt_of_eq hk hc_len.symm), Option.getD_some]
      · intro r _ hrne
        have hne : k ≠ r.1 := fun h => hrne (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · rcases hdeg_c with hc0 | hclt
        · simp [hc0]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hclt (Nat.le_of_not_lt hk))
      · intro r _
        have hne : k ≠ r.1 := fun h => hk (h ▸ r.isLt)
        simp [hne]
  have hmem_R : listToPoly (minMonicRel f H) ∈ R := by
    set cFun : Fin j → K := fun r => c[r.1]'(lt_of_lt_of_eq r.isLt hc_len.symm)
    set D := maxRowPolyLen ((List.range (j + 1)).map (remXPow f H))
    have hrem_deg : ∀ r ≤ j, ∀ i : Fin m, (trimPoly ((remXPow f H r).getD i.1 [])).length ≤ D :=
      fun r hr i => getD_le_maxRowPolyLen
        (List.mem_map.mpr ⟨r, List.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩) i.1
    have hvec_eq := minMonicRel_hvec_eq f H j c hc_spec.1 hc_spec.2
    have hrow_eq := (listToVec_flattenVec_linComb_iff
      (fun r : Fin j => remXPow f H r.1) (remXPow f H j)
      (fun r i => hrem_deg r.1 (Nat.le_of_lt r.isLt) i)
      (fun i => hrem_deg j le_rfl i) cFun).mp hvec_eq
    have hmem_poly := (rowVec_remXPow_linComb_iff f gs hf hm hf_mem j cFun).mp hrow_eq
    rw [← hc_sum_eq, ← hpoly_eq] at hmem_poly
    exact hmem_poly
  refine ⟨hmonic, by rw [hdeg_h]; exact hj_range.1, by rw [hdeg_h, ← hm_eq]; exact hj_range.2, hmem_R, ?_⟩
  intro q hq hq_pos
  rw [hdeg_h]
  by_contra hlt
  have hq_lt : q.natDegree < j := Nat.lt_of_not_le hlt
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq_pos
  let q₁ := Polynomial.C q.leadingCoeff⁻¹ * q
  have hq₁_monic : q₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0)]
  have hq₁_deg : q₁.natDegree = q.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0))]
  have hq₁_mem : q₁ ∈ R := R.mul_mem (R.algebraMap_mem _) hq
  have htest_q : testMinDeg f H q.natDegree = true := by
    rw [testMinDeg_iff f gs hf hm hf_mem q.natDegree]
    refine ⟨fun r => -(q₁.coeff r.1), ?_⟩
    have hsum : q₁ = (∑ i ∈ Finset.range q.natDegree, Polynomial.C (q₁.coeff i) * Polynomial.X ^ i) +
        Polynomial.X ^ q.natDegree := by
      have h1 := Polynomial.as_sum_range_C_mul_X_pow q₁
      rw [hq₁_deg, Finset.sum_range_succ] at h1
      have hlc : q₁.coeff q.natDegree = 1 := by rw [← hq₁_deg]; exact hq₁_monic.leadingCoeff
      rw [hlc, Polynomial.C_1, one_mul] at h1
      exact h1
    have hsum_fin : ∑ r : Fin q.natDegree, Polynomial.C (-(q₁.coeff r.1)) * Polynomial.X ^ r.1 =
        -(∑ i ∈ Finset.range q.natDegree, Polynomial.C (q₁.coeff i) * Polynomial.X ^ i) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (-(q₁.coeff k)) * Polynomial.X ^ k) q.natDegree]
      simp [Polynomial.C_neg, Finset.sum_neg_distrib]
    rw [hsum_fin, sub_neg_eq_add, add_comm, ← hsum]
    exact hq₁_mem
  have hfalse := hj_min q.natDegree hq_pos hq_lt
  rw [htest_q] at hfalse
  cases hfalse

def inAdjoinPolyState {K : Type*} [Field K] [DecidableEq K]
    (h : List K) (st : Bool × List K) : Bool × List K :=
  if !st.1 then (false, [])
  else
    let p' := trimPoly st.2
    if p'.length ≤ 1 then (true, p')
    else
      let dp := p'.length - 1
      let dh := (trimPoly h).length - 1
      if dh == 0 then (false, [])
      else if dp % dh != 0 then (false, [])
      else
        let q := dp / dh
        let pNext := trimPoly (polySub p' (polyScale (p'.getLastD 0) (polyPow h q)))
        (true, pNext)

def inAdjoinPoly {K : Type*} [Field K] [DecidableEq K] (h p : List K) : Bool :=
  (Nat.rec (motive := fun _ => Bool × List K)
    (true, trimPoly p) (fun _ st => inAdjoinPolyState h st) (trimPoly p).length).1

private lemma nat_rec_iter_shift {α : Type*} (s : α → α) (x : α) (k : ℕ) :
    Nat.rec (motive := fun _ => α) x (fun _ => s) (k + 1) =
      Nat.rec (motive := fun _ => α) (s x) (fun _ => s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s (Nat.rec x (fun _ => s) (k + 1)) = s (Nat.rec (s x) (fun _ => s) k)
    rw [ih]

lemma adjoin_singleton_eq_range_comp {K : Type*} [CommRing K] (h x : Polynomial K) :
    x ∈ Algebra.adjoin K {h} ↔ ∃ Q : Polynomial K, Q.comp h = x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨Polynomial.X, Polynomial.X_comp⟩
    | algebraMap c =>
      exact ⟨Polynomial.C c, Polynomial.C_comp⟩
    | add a b _ _ ha hb =>
      obtain ⟨Q₁, rfl⟩ := ha
      obtain ⟨Q₂, rfl⟩ := hb
      exact ⟨Q₁ + Q₂, Polynomial.add_comp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨Q₁, rfl⟩ := ha
      obtain ⟨Q₂, rfl⟩ := hb
      exact ⟨Q₁ * Q₂, Polynomial.mul_comp Q₁ Q₂ h⟩
  · rintro ⟨Q, rfl⟩
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp]
      exact (Algebra.adjoin K {h}).add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      exact (Algebra.adjoin K {h}).mul_mem ((Algebra.adjoin K {h}).algebraMap_mem a)
        ((Algebra.adjoin K {h}).pow_mem (Algebra.subset_adjoin rfl) n)

private lemma trimPoly_idem {K : Type*} [Semiring K] [DecidableEq K] (p : List K) :
    trimPoly (trimPoly p) = trimPoly p :=
  trimPoly_eq_self_of_isTrimmed (trimPoly_isTrimmed p)

lemma inAdjoinPoly_eq_true_iff {K : Type*} [Field K] [DecidableEq K]
    {h : List K} (hh : (listToPoly h).Monic) (hdh : 1 ≤ (listToPoly h).natDegree)
    (p : List K) :
    inAdjoinPoly h p = true ↔ listToPoly p ∈ Algebra.adjoin K {listToPoly h} := by
  have hdh_eq : (trimPoly h).length - 1 = (listToPoly h).natDegree :=
    trimPoly_len_sub_one_eq_natDegree hh
  have hdh_ne0 : (trimPoly h).length - 1 ≠ 0 := by omega
  have hgen : ∀ (k : ℕ) (p₀ : List K), (trimPoly p₀).length ≤ k →
      ((Nat.rec (motive := fun _ => Bool × List K)
        (true, trimPoly p₀) (fun _ st => inAdjoinPolyState h st) k).1 = true ↔
        listToPoly p₀ ∈ Algebra.adjoin K {listToPoly h}) := by
    intro k
    induction k with
    | zero =>
      intro p₀ hp₀
      have hnil : trimPoly p₀ = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp₀)
      have hp₀_zero : listToPoly p₀ = 0 := (listToPoly_eq_zero_iff_trimPoly p₀).mpr hnil
      simp [hp₀_zero]
    | succ k ih =>
      intro p₀ hp₀
      rw [nat_rec_iter_shift (inAdjoinPolyState h)]
      dsimp only [inAdjoinPolyState]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, trimPoly_idem]
      set p' := trimPoly p₀
      have hp'_trim : IsTrimmed p' := trimPoly_isTrimmed p₀
      by_cases hlen1 : p'.length ≤ 1
      · rw [ite_eq_left hlen1]
        have hconst : ∀ q : List K, IsTrimmed q → q.length ≤ 1 →
            ∀ m : ℕ, (Nat.rec (motive := fun _ => Bool × List K)
              (true, q) (fun _ st => inAdjoinPolyState h st) m).1 = true := by
          intro q hqt hql m
          induction m generalizing q with
          | zero => rfl
          | succ m ihm =>
            rw [nat_rec_iter_shift]
            have hstep : inAdjoinPolyState h (true, q) = (true, q) := by
              dsimp only [inAdjoinPolyState]
              simp [trimPoly_eq_self_of_isTrimmed hqt, hql]
            change (Nat.rec (motive := fun _ => Bool × List K)
              (inAdjoinPolyState h (true, q)) (fun _ st => inAdjoinPolyState h st) m).1 = true
            rw [hstep]
            exact ihm q hqt hql
        rw [hconst p' hp'_trim hlen1 k]
        simp only [true_iff]
        rcases hp'_eq : p' with _ | ⟨c, _ | ⟨_, _⟩⟩
        · have hp₀0 : listToPoly p₀ = 0 := by
            rw [← listToPoly_trimPoly p₀]
            change listToPoly p' = 0
            rw [hp'_eq]; exact listToPoly_nil
          rw [hp₀0]; exact Subalgebra.zero_mem _
        · have hp₀C : listToPoly p₀ = Polynomial.C c := by
            rw [← listToPoly_trimPoly p₀]
            change listToPoly p' = Polynomial.C c
            rw [hp'_eq]; exact listToPoly_singleton c
          rw [hp₀C]; exact Subalgebra.algebraMap_mem _ c
        · rw [hp'_eq] at hlen1; simp at hlen1
      · rw [ite_eq_right hlen1]
        have hp'_gt1 : 1 < p'.length := Nat.lt_of_not_le hlen1
        have hp'_ne : p' ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hdp_eq : p'.length - 1 = (listToPoly p₀).natDegree := by
          rw [← listToPoly_trimPoly p₀]
          exact (natDegree_listToPoly_of_isTrimmed hp'_trim hp'_ne).1.symm
        have hdh_beq : (((trimPoly h).length - 1) == 0) = false := beq_false_of_ne hdh_ne0
        rw [hdh_beq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        set dp := p'.length - 1
        set dh := (trimPoly h).length - 1
        by_cases hdiv : dp % dh = 0
        · have hmod_f : (dp % dh != 0) = false := by simp [hdiv]
          rw [hmod_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          set q := dp / dh
          set c := p'.getLastD 0
          set pNext := trimPoly (polySub p' (polyScale c (polyPow h q)))
          have hsub_mem : listToPoly (polyScale c (polyPow h q)) ∈ Algebra.adjoin K {listToPoly h} := by
            rw [listToPoly_polyScale, listToPoly_polyPow]
            exact (Algebra.adjoin K {listToPoly h}).mul_mem
              ((Algebra.adjoin K {listToPoly h}).algebraMap_mem c)
              ((Algebra.adjoin K {listToPoly h}).pow_mem (Algebra.subset_adjoin rfl) q)
          have hpNext_eq : listToPoly pNext =
              listToPoly p₀ - Polynomial.C c * (listToPoly h) ^ q := by
            dsimp only [pNext]
            rw [listToPoly_trimPoly, listToPoly_polySub, listToPoly_polyScale, listToPoly_polyPow,
              listToPoly_trimPoly]
          have hp'_nz : listToPoly p₀ ≠ 0 := fun h0 => by
            apply hp'_ne
            exact (listToPoly_eq_zero_iff_trimPoly p₀).mp h0
          have hc_eq : c = (listToPoly p₀).leadingCoeff := by
            rw [← listToPoly_trimPoly p₀, (natDegree_listToPoly_of_isTrimmed hp'_trim hp'_ne).2,
              getLast_eq_getLastD]
          have hc_nz : c ≠ 0 := hc_eq ▸ Polynomial.leadingCoeff_ne_zero.mpr hp'_nz
          have hpow_monic : ((listToPoly h) ^ q).Monic := hh.pow q
          have hpow_deg : (Polynomial.C c * (listToPoly h) ^ q).natDegree = dp := by
            rw [Polynomial.natDegree_C_mul hc_nz, Polynomial.natDegree_pow, ← hdh_eq]
            exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
          have hpow_lc : (Polynomial.C c * (listToPoly h) ^ q).leadingCoeff = c := by
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hpow_monic.leadingCoeff, mul_one]
          have hpNext_lt : pNext.length ≤ k := by
            by_cases hpn0 : pNext = []
            · rw [hpn0, List.length_nil]; exact Nat.zero_le _
            · have hpn_nz : listToPoly pNext ≠ 0 := fun h0 =>
                hpn0 ((trimPoly_idem _).symm.trans ((listToPoly_eq_zero_iff_trimPoly pNext).mp h0))
              have hpn_deg : (listToPoly pNext).natDegree = pNext.length - 1 := by
                have hpt : IsTrimmed pNext := trimPoly_isTrimmed _
                exact (natDegree_listToPoly_of_isTrimmed hpt hpn0).1
              have hlt_deg : (listToPoly pNext).natDegree < dp := by
                rw [hpNext_eq, hdp_eq]
                have hdp_pos : 0 < (listToPoly p₀).natDegree := by omega
                have hle : (listToPoly p₀ - Polynomial.C c * (listToPoly h) ^ q).natDegree ≤
                    (listToPoly p₀).natDegree - 1 := by
                  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
                  intro N hN
                  have hN_ge : (listToPoly p₀).natDegree ≤ N := by omega
                  rw [Polynomial.coeff_sub]
                  rcases Nat.lt_or_eq_of_le hN_ge with hgt | rfl
                  · have h1 : (listToPoly p₀).coeff N = 0 :=
                      Polynomial.coeff_eq_zero_of_natDegree_lt hgt
                    have h2 : (Polynomial.C c * (listToPoly h) ^ q).coeff N = 0 :=
                      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpow_deg, hdp_eq]; exact hgt)
                    rw [h1, h2, sub_zero]
                  · have h1 : (listToPoly p₀).coeff (listToPoly p₀).natDegree = c := hc_eq.symm
                    have h2 : (Polynomial.C c * (listToPoly h) ^ q).coeff (listToPoly p₀).natDegree = c := by
                      rw [← hdp_eq, ← hpow_deg]
                      exact hpow_lc
                    rw [h1, h2, sub_self]
                omega
              dsimp only [dp] at hlt_deg
              omega
          have hih := ih pNext (by simpa [pNext, trimPoly_idem] using hpNext_lt)
          simp only [pNext, trimPoly_idem] at hih
          rw [hih, hpNext_eq]
          constructor
          · intro hpN
            have hadd := (Algebra.adjoin K {listToPoly h}).add_mem hpN hsub_mem
            rw [listToPoly_polyScale, listToPoly_polyPow] at hadd
            simpa using hadd
          · intro hp₀_mem
            rw [listToPoly_polyScale, listToPoly_polyPow] at hsub_mem
            exact (Algebra.adjoin K {listToPoly h}).sub_mem hp₀_mem hsub_mem
        · have hmod_t : (dp % dh != 0) = true := by simp [hdiv]
          rw [hmod_t]
          simp only [↓reduceIte]
          have hfalse : ∀ m : ℕ,
              (Nat.rec (motive := fun _ => Bool × List K)
                (false, ([] : List K)) (fun _ st => inAdjoinPolyState h st) m).1 = false := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm =>
              rw [nat_rec_iter_shift]
              have hs : inAdjoinPolyState h (false, ([] : List K)) = (false, []) := rfl
              change (Nat.rec (motive := fun _ => Bool × List K)
                (inAdjoinPolyState h (false, [])) (fun _ st => inAdjoinPolyState h st) m).1 = false
              rw [hs]
              exact ihm
          rw [hfalse k]
          constructor
          · intro hf_eq; cases hf_eq
          · intro hp₀_mem
            rw [adjoin_singleton_eq_range_comp] at hp₀_mem
            obtain ⟨Q, hQ⟩ := hp₀_mem
            have hdp_pos : 0 < dp := by omega
            have hdeg_comp : (listToPoly p₀).natDegree = Q.natDegree * (listToPoly h).natDegree := by
              rw [← hQ, Polynomial.natDegree_comp]
            rw [← hdp_eq, ← hdh_eq] at hdeg_comp
            exact absurd (Nat.mod_eq_zero_of_dvd ⟨Q.natDegree, by linarith⟩) hdiv
  exact hgen (trimPoly p).length p le_rfl

end MinMonicAndGreedy

section MinMonicComputable

variable {K : Type*} [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]

omit [DecidableEq K] [EffectiveField K] in
lemma computable_xPowList : Computable (xPowList (K := K)) := by
  have hrep := computable_list_replicate0 (K := K)
  exact (Computable.list_append.comp hrep (Computable.const ([1] : List K))).of_eq fun _ => rfl

lemma computable_remXPow :
    Computable (fun p : (List K × List (ℕ × List (List K))) × ℕ => remXPow p.1.1 p.1.2 p.2) := by
  let P := (List K × List (ℕ × List (List K))) × ℕ
  let hf : Computable (fun p : P => p.1.1) := Computable.fst.comp Computable.fst
  let hpivs : Computable (fun p : P => p.1.2) := Computable.snd.comp Computable.fst
  let hj : Computable (fun p : P => p.2) := Computable.snd
  let hm := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp (computable_trimPoly.comp hf)) (Computable.const 1)
  let hcoord := computable_polyToCoordList.comp hf (computable_xPowList.comp hj)
  exact (computable_reduceModHNF.comp (Computable.pair hm (Computable.pair hpivs hcoord))).of_eq
    fun _ => rfl

omit [EffectiveField K] in
lemma computable_maxPolyLen : Computable (maxPolyLen (K := K)) := by
  let hmax := Primrec.nat_max.to_comp.comp
    (Computable.fst.comp (Computable.snd : Computable (fun q : List (List K) × ℕ × List K => q.2)))
    (Computable.list_length.comp (computable_trimPoly.comp
      (Computable.snd.comp (Computable.snd : Computable (fun q : List (List K) × ℕ × List K => q.2)))))
  exact (computable_list_foldl _
    (Computable.id : Computable (fun l : List (List K) => l))
    (Computable.const 0) hmax).of_eq fun _ => rfl

omit [EffectiveField K] in
lemma computable_maxRowPolyLen : Computable (maxRowPolyLen (K := K)) := by
  let hmax := Primrec.nat_max.to_comp.comp
    (Computable.fst.comp (Computable.snd : Computable (fun q : List (List (List K)) × ℕ × List (List K) => q.2)))
    (computable_maxPolyLen.comp
      (Computable.snd.comp (Computable.snd : Computable (fun q : List (List (List K)) × ℕ × List (List K) => q.2))))
  exact (computable_list_foldl _
    (Computable.id : Computable (fun l : List (List (List K)) => l))
    (Computable.const 0) hmax).of_eq fun _ => rfl

omit [EffectiveField K] in
lemma computable_padTrim : Computable₂ (padTrim (K := K)) := by
  let Q := (ℕ × List K) × ℕ
  let hp : Computable (fun q : Q => q.1.2) := Computable.snd.comp Computable.fst
  let hk : Computable (fun q : Q => q.2) := Computable.snd
  let hitem := computable_list_getD (computable_trimPoly.comp hp) hk (Computable.const (0 : K))
  exact (computable_list_map _
    (computable_list_range.comp (Computable.fst : Computable (fun p : ℕ × List K => p.1)))
    hitem).to₂.of_eq fun _ => rfl

omit [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] in
private lemma computable_list_flatten {α : Type*} [Primcodable α] :
    Computable (List.flatten : List (List α) → List α) := by
  let hstep := Computable.list_append.comp
    (Computable.fst.comp (Computable.snd : Computable (fun q : List (List α) × List α × List α => q.2)))
    (Computable.snd.comp (Computable.snd : Computable (fun q : List (List α) × List α × List α => q.2)))
  refine (computable_list_foldr _ (Computable.id : Computable (fun L : List (List α) => L))
    (Computable.const ([] : List α)) hstep).of_eq fun L => ?_
  induction L with
  | nil => rfl
  | cons l ls ih =>
    change l ++ List.foldr (fun b s => (ls, b, s).2.1 ++ (ls, b, s).2.2) [] ls = (l :: ls).flatten
    rw [List.flatten_cons]
    exact congrArg (l ++ ·) ih

omit [EffectiveField K] in
lemma computable_flattenVec :
    Computable (fun p : ℕ × ℕ × List (List K) => flattenVec p.1 p.2.1 p.2.2) := by
  let P := ℕ × ℕ × List (List K)
  let Q := P × ℕ
  let hD : Computable (fun q : Q => q.1.2.1) := Computable.fst.comp (Computable.snd.comp Computable.fst)
  let hv : Computable (fun q : Q => q.1.2.2) := Computable.snd.comp (Computable.snd.comp Computable.fst)
  let hi : Computable (fun q : Q => q.2) := Computable.snd
  let hitem := computable_padTrim.comp hD (computable_list_getD hv hi (Computable.const ([] : List K)))
  let hmap := computable_list_map _
    (computable_list_range.comp (Computable.fst : Computable (fun p : P => p.1))) hitem
  exact (computable_list_flatten.comp hmap).of_eq fun _ => rfl

lemma computable_testMinDegRows :
    Computable (fun p : (List K × List (ℕ × List (List K))) × ℕ =>
      testMinDegRows p.1.1 p.1.2 p.2) := by
  let P := (List K × List (ℕ × List (List K))) × ℕ
  let hf : Computable (fun p : P => p.1.1) := Computable.fst.comp Computable.fst
  let hpivs : Computable (fun p : P => p.1.2) := Computable.snd.comp Computable.fst
  let hj : Computable (fun p : P => p.2) := Computable.snd
  let hm := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp (computable_trimPoly.comp hf)) (Computable.const 1)
  let hvecs := computable_list_map _
    (computable_list_range.comp (Primrec.nat_add.to_comp.comp hj (Computable.const 1)))
    (computable_remXPow.comp (Computable.pair (Computable.fst.comp (Computable.fst : Computable (fun q : P × ℕ => q.1)))
      (Computable.snd : Computable (fun q : P × ℕ => q.2))))
  let hD := computable_maxRowPolyLen.comp hvecs
  let hremr := computable_remXPow.comp
    (Computable.pair (Computable.fst.comp (Computable.fst : Computable (fun q : P × ℕ => q.1)))
      (Computable.snd : Computable (fun q : P × ℕ => q.2)))
  let hrowItem := computable_flattenVec.comp
    (Computable.pair (hm.comp (Computable.fst : Computable (fun q : P × ℕ => q.1)))
      (Computable.pair (hD.comp (Computable.fst : Computable (fun q : P × ℕ => q.1))) hremr))
  let hrows := computable_list_map _ (computable_list_range.comp hj) hrowItem
  let htarget := computable_flattenVec.comp
    (Computable.pair hm (Computable.pair hD (computable_remXPow.comp Computable.id)))
  let hdims := Primrec.nat_mul.to_comp.comp hm hD
  exact (Computable.pair hdims (Computable.pair hrows htarget)).of_eq fun _ => rfl

lemma computable_testMinDeg :
    Computable (fun p : (List K × List (ℕ × List (List K))) × ℕ =>
      testMinDeg p.1.1 p.1.2 p.2) := by
  exact (inSpan_computable.comp computable_testMinDegRows).of_eq fun _ => rfl

omit [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] in
private lemma computable_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} (p : α × β → Bool) (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).find? (fun b => p (a, b))) := by
  let hstep : Computable (fun q : α × β × Option β =>
      cond (p (q.1, q.2.1)) (some q.2.1) q.2.2) :=
    Computable.cond
      (hp.comp (Computable.pair
        (Computable.fst : Computable (fun q : α × β × Option β => q.1))
        (Computable.fst.comp (Computable.snd : Computable (fun q : α × β × Option β => q.2)))))
      (Computable.option_some.comp
        (Computable.fst.comp (Computable.snd : Computable (fun q : α × β × Option β => q.2))))
      (Computable.snd.comp (Computable.snd : Computable (fun q : α × β × Option β => q.2)))
  refine (computable_list_foldr _ hf (Computable.const (none : Option β)) hstep).of_eq fun a => ?_
  induction (f a) with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, List.find?_cons]
    dsimp only
    rw [ih]
    cases p (a, b) <;> simp

lemma computable_minDeg : Computable₂ (minDeg (K := K)) := by
  let P := List K × List (ℕ × List (List K))
  let hm := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp (computable_trimPoly.comp (Computable.fst : Computable (fun p : P => p.1))))
    (Computable.const 1)
  let hcands := computable_list_map _ (computable_list_range.comp hm)
    (Primrec.nat_add.to_comp.comp (Computable.snd : Computable (fun q : P × ℕ => q.2)) (Computable.const 1))
  let hfind := computable_list_find? _ hcands computable_testMinDeg
  exact (Computable.option_getD hfind hm).to₂.of_eq fun _ => rfl

lemma computable_combineRows :
    Computable (fun p : (ℕ × List (List K)) × List K =>
      combineRows p.1.1 p.1.2 p.2) := by
  let P := (ℕ × List (List K)) × List K
  let Q := P × ℕ
  let hrows : Computable (fun q : Q => q.1.1.2) := Computable.snd.comp (Computable.fst.comp Computable.fst)
  let hc : Computable (fun q : Q => q.1.2) := Computable.snd.comp Computable.fst
  let hidx : Computable (fun q : Q => q.2) := Computable.snd
  let hmul := EffectiveField.computable_mul.comp
    (Computable.fst.comp (Computable.snd : Computable (fun s : Q × K × List K => s.2)))
    (computable_list_getD
      (Computable.snd.comp (Computable.snd : Computable (fun s : Q × K × List K => s.2)))
      (hidx.comp (Computable.fst : Computable (fun s : Q × K × List K => s.1)))
      (Computable.const (0 : K)))
  let hzip := computable_list_zipWith _ hc hrows hmul
  let hadd := EffectiveField.computable_add.comp
    (Computable.fst.comp (Computable.snd : Computable (fun s : Q × K × K => s.2)))
    (Computable.snd.comp (Computable.snd : Computable (fun s : Q × K × K => s.2)))
  let hsum := computable_list_foldl _ hzip (Computable.const (0 : K)) hadd
  exact (computable_list_map _
    (computable_list_range.comp (Computable.fst.comp (Computable.fst : Computable (fun p : P => p.1))))
    hsum).of_eq fun _ => rfl

lemma computable_extractCoeffs :
    Computable (fun p : ℕ × List (List K) × List K => extractCoeffs p.1 p.2.1 p.2.2) := by
  let P := ℕ × List (List K) × List K
  let Q := P × ℕ
  let hdims : Computable (fun q : Q => q.1.1) := Computable.fst.comp Computable.fst
  let hrows : Computable (fun q : Q => q.1.2.1) := Computable.fst.comp (Computable.snd.comp Computable.fst)
  let htarget : Computable (fun q : Q => q.1.2.2) := Computable.snd.comp (Computable.snd.comp Computable.fst)
  let hn : Computable (fun q : Q => q.2) := Computable.snd
  let hnotIn := Computable.cond (inSpan_computable.comp (Computable.fst : Computable (fun q : Q => q.1)))
    (Computable.const false) (Computable.const true)
  let hdec : Computable (fun q : Q => Encodable.decode₂ (List K) q.2) :=
    (Primrec.decode₂.to_comp : Computable (Encodable.decode₂ (List K))).comp hn
  let hsome : Computable₂ (fun (q : Q) (c : List K) =>
      (c.length == q.1.2.1.length) &&
        (List.range q.1.1).all fun idx =>
          decide ((combineRows q.1.1 q.1.2.1 c).getD idx 0 = q.1.2.2.getD idx 0)) := by
    let S := Q × List K
    let hq : Computable (fun s : S => s.1) := Computable.fst
    let hc : Computable (fun s : S => s.2) := Computable.snd
    let hlenEq := Primrec.eq.decide.to_comp.comp
      (Computable.list_length.comp hc) (Computable.list_length.comp (hrows.comp hq))
    let hcomb := computable_combineRows.comp
      (Computable.pair (Computable.pair (hdims.comp hq) (hrows.comp hq)) hc)
    let heq := (EffectiveField.computable_eq K).decide.comp
      (Computable.pair
        (computable_list_getD (hcomb.comp (Computable.fst : Computable (fun s : S × ℕ => s.1)))
          (Computable.snd : Computable (fun s : S × ℕ => s.2)) (Computable.const (0 : K)))
        (computable_list_getD (htarget.comp (hq.comp (Computable.fst : Computable (fun s : S × ℕ => s.1))))
          (Computable.snd : Computable (fun s : S × ℕ => s.2)) (Computable.const (0 : K))))
    let hall := computable_list_all _ (computable_list_range.comp (hdims.comp hq)) heq
    exact (Computable.cond hlenEq hall (Computable.const false)).to₂.of_eq fun s => by
      by_cases hlen : s.2.length = s.1.1.2.1.length
      · simp [hlen, List.getD_eq_getElem?_getD]
      · simp [hlen]
  let hmatch := Computable.option_casesOn hdec (Computable.const false) hsome
  let hbool := Computable.cond hnotIn (Computable.const true) hmatch
  let hpred : ComputablePred (fun q : Q => extractCoeffsPred q.1.1 q.1.2.1 q.1.2.2 q.2 = true) :=
    ⟨fun q => instDecidableEqBool _ true, hbool.of_eq fun q => by
      dsimp only [extractCoeffsPred]
      by_cases h1 : inSpan q.1.1 q.1.2.1 q.1.2.2 = true
      · simp [h1]
        cases Encodable.decode₂ (List K) q.2 <;> simp
      · have h1f := Bool.eq_false_iff.mpr h1
        simp [h1f]⟩
  let hfind := Computable.find hpred extractCoeffs_exists
  let hdecFind := (Primrec.decode₂.to_comp : Computable (Encodable.decode₂ (List K))).comp hfind
  exact (Computable.option_getD hdecFind (Computable.const ([] : List K))).of_eq fun p => by
    dsimp only [extractCoeffs]
    cases Encodable.decode₂ (List K) (Nat.find (extractCoeffs_exists p)) <;> rfl

lemma computable_minMonicRel : Computable₂ (minMonicRel (K := K)) := by
  let P := List K × List (ℕ × List (List K))
  let hj := computable_minDeg (K := K)
  let hd := computable_testMinDegRows.comp (Computable.pair (Computable.id : Computable (fun p : P => p)) hj)
  let hc := computable_extractCoeffs.comp hd
  exact (computable_polySub.comp (computable_xPowList.comp hj) hc).to₂.of_eq fun _ => rfl

private lemma computable_inAdjoinPolyState :
    Computable (fun q : List K × (Bool × List K) => inAdjoinPolyState q.1 q.2) := by
  let Q := List K × (Bool × List K)
  let hh : Computable (fun q : Q => q.1) := Computable.fst
  let hst1 : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
  let hst2 : Computable (fun q : Q => q.2.2) := Computable.snd.comp Computable.snd
  let hp' := computable_trimPoly.comp hst2
  let hdp := Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hp') (Computable.const 1)
  let hdh := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp (computable_trimPoly.comp hh)) (Computable.const 1)
  let hq := Primrec.nat_div.to_comp.comp hdp hdh
  let hlc := computable_list_getLastD.comp (Computable.pair hp' (Computable.const (0 : K)))
  let hsub := computable_polySub.comp hp'
    (computable_polyScale.comp hlc (computable_polyPow.comp hh hq))
  let hpNext := computable_trimPoly.comp hsub
  let hstep5 := Computable.pair (Computable.const true) hpNext
  let hmod0 := Primrec.eq.decide.to_comp.comp
    (Primrec.nat_mod.to_comp.comp hdp hdh) (Computable.const 0)
  let hstep4 := Computable.cond hmod0 hstep5 (Computable.const (false, ([] : List K)))
  let hdh0 := Primrec.eq.decide.to_comp.comp hdh (Computable.const 0)
  let hstep3 := Computable.cond hdh0 (Computable.const (false, ([] : List K))) hstep4
  let hlen1 := Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hp') (Computable.const 1)
  let hstep2 := Computable.cond hlen1 (Computable.pair (Computable.const true) hp') hstep3
  refine (Computable.cond hst1 hstep2 (Computable.const (false, ([] : List K)))).of_eq fun q => ?_
  dsimp only [inAdjoinPolyState]
  cases q.2.1 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.cond_false, Bool.cond_true]
  by_cases h1 : (trimPoly q.2.2).length ≤ 1
  · simp [h1]
  · by_cases hdhz : (trimPoly q.1).length - 1 = 0
    · simp [h1, hdhz]
    · by_cases hmod : ((trimPoly q.2.2).length - 1) % ((trimPoly q.1).length - 1) = 0
      · simp [h1, hdhz, hmod]
      · simp [h1, hdhz, hmod]

lemma computable_inAdjoinPoly : Computable₂ (inAdjoinPoly (K := K)) := by
  let P := List K × List K
  let hp' := computable_trimPoly.comp (Computable.snd : Computable (fun p : P => p.2))
  let hinit := Computable.pair (Computable.const true) hp'
  let hstep := computable_inAdjoinPolyState.comp
    (Computable.pair (Computable.fst.comp (Computable.fst : Computable (fun q : P × ℕ × (Bool × List K) => q.1)))
      (Computable.snd.comp (Computable.snd : Computable (fun q : P × ℕ × (Bool × List K) => q.2))))
  let hrec := Computable.nat_rec (Computable.list_length.comp hp') hinit hstep.to₂
  exact (Computable.fst.comp hrec).to₂.of_eq fun _ => rfl

end MinMonicComputable

/-! ### 8. Main Decision Procedure and `decidable_free_one_letter` -/

section MainDecider

noncomputable def unaryFreeDeciderSome {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    (gs : List (List K)) (p : List K) : Bool :=
  let tp := trimPoly p
  let f := polyScale (tp.getLastD 0)⁻¹ tp
  let H := stabHNF f gs
  let h := minMonicRel f H
  gs.all (inAdjoinPoly h)

noncomputable def unaryFreeDecider {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    (Y : RawPolyList (Fin 1) K) : Bool :=
  let gs := Y.map rawToPolyList
  match gs.find? (fun g => decide (1 < (trimPoly g).length)) with
  | none => true
  | some p => unaryFreeDeciderSome gs p

lemma computable_unaryFreeDeciderSome {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (unaryFreeDeciderSome (K := K)) := by
  let P := List (List K) × List K
  let hgs : Computable (fun q : P => q.1) := Computable.fst
  let hp : Computable (fun q : P => q.2) := Computable.snd
  let htp := computable_trimPoly.comp hp
  let hlc := computable_list_getLastD.comp (Computable.pair htp (Computable.const (0 : K)))
  let hinv := (EffectiveField.computable_inv (K := K)).comp hlc
  let hf := computable_polyScale.comp hinv htp
  let hH := computable_stabHNF.comp hf hgs
  let hh := computable_minMonicRel.comp hf hH
  let hmem := computable_inAdjoinPoly.comp
    (hh.comp (Computable.fst : Computable (fun s : P × List K => s.1)))
    (Computable.snd : Computable (fun s : P × List K => s.2))
  exact (computable_list_all _ hgs hmem).to₂.of_eq fun _ => rfl

lemma computable_unaryFreeDecider {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable (unaryFreeDecider (K := K)) := by
  let hgs := computable_list_map _
    (Computable.id : Computable (fun Y : RawPolyList (Fin 1) K => Y))
    (computable_rawToPolyList.comp (Computable.snd : Computable (fun q : RawPolyList (Fin 1) K × RawPoly (Fin 1) K => q.2)))
  let hpred := Primrec.nat_lt.decide.to_comp.comp (Computable.const 1)
    (Computable.list_length.comp (computable_trimPoly.comp
      (Computable.snd : Computable (fun q : RawPolyList (Fin 1) K × List K => q.2))))
  let hfind := computable_list_find? _ hgs hpred
  let hsome := computable_unaryFreeDeciderSome.comp
    (hgs.comp (Computable.fst : Computable (fun q : RawPolyList (Fin 1) K × List K => q.1)))
    (Computable.snd : Computable (fun q : RawPolyList (Fin 1) K × List K => q.2))
  refine (Computable.option_casesOn hfind (Computable.const true) hsome.to₂).of_eq fun Y => ?_
  dsimp only [unaryFreeDecider]
  cases h : (Y.map rawToPolyList).find? (fun g => decide (1 < (trimPoly g).length)) <;>
    simp [h]

private def subalgebraCongr {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    {S₁ S₂ : Subalgebra K A} (h : S₁ = S₂) : S₁ ≃ₐ[K] S₂ :=
  Subalgebra.equivOfEq S₁ S₂ h

private lemma adjoinRawPolyList_equiv_poly {K : Type*} [Field K] [DecidableEq K]
    (Y : RawPolyList (Fin 1) K) :
    Nonempty (adjoinRawPolyList Y ≃ₐ[K]
      Algebra.adjoin K (listToPoly '' { g | g ∈ Y.map rawToPolyList })) := by
  let e₁ := freeAlgFin1EquivPoly K
  have himg : Subalgebra.map e₁.toAlgHom (adjoinRawPolyList Y) =
      Algebra.adjoin K (listToPoly '' { g | g ∈ Y.map rawToPolyList }) := by
    rw [adjoinRawPolyList, AlgHom.map_adjoin]
    congr 1
    ext q
    simp only [Set.mem_image, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨rawToPolyList p, ⟨p, hp, rfl⟩, ?_⟩
      exact listToPoly_rawToPolyList p
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨evalRawPoly p, ⟨p, hp, rfl⟩, ?_⟩
      exact (listToPoly_rawToPolyList p).symm
  have heq : adjoinRawPolyList Y ≃ₐ[K] Subalgebra.map e₁.toAlgHom (adjoinRawPolyList Y) :=
    Subalgebra.equivMapOfInjective (adjoinRawPolyList Y) e₁.toAlgHom e₁.injective
  exact ⟨heq.trans (subalgebraCongr himg)⟩

private def freeAlgFin0EquivK (K : Type*) [CommSemiring K] : FreeAlgebra K (Fin 0) ≃ₐ[K] K :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift K (Fin.elim0 : Fin 0 → K))
    (Algebra.ofId K (FreeAlgebra K (Fin 0)))
    (AlgHom.ext fun x => by simp)
    (by
      ext i
      exact Fin.elim0 i)

private noncomputable def botEquivK (K A : Type*) [Field K] [Ring A] [Algebra K A] [Nontrivial A] :
    (⊥ : Subalgebra K A) ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K (⊥ : Subalgebra K A))
    ⟨fun a b hab => by
        have h := congrArg Subtype.val hab
        simpa [Algebra.algebraMap_eq_smul_one] using (algebraMap K A).injective h,
      fun ⟨x, hx⟩ => by
        obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hx
        exact ⟨c, Subtype.ext hc⟩⟩).symm

private lemma aeval_poly_eq_comp {K : Type*} [CommRing K] (h Q : Polynomial K) :
    Polynomial.aeval h Q = Q.comp h := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Polynomial.add_comp]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.algebraMap_eq (R := K), Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

private lemma aeval_poly_injective {K : Type*} [Field K] {h : Polynomial K}
    (hdh : 1 ≤ h.natDegree) :
    Function.Injective (Polynomial.aeval h : Polynomial K →ₐ[K] Polynomial K) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  rw [aeval_poly_eq_comp] at hQ
  by_contra hQ0
  by_cases hQd : Q.natDegree = 0
  · have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQd
    have hc0 : Q.coeff 0 ≠ 0 := fun h0 => hQ0 (by rw [hQC, h0, Polynomial.C_0])
    rw [hQC, Polynomial.C_comp] at hQ
    exact hc0 (Polynomial.C_injective (hQ.trans Polynomial.C_0.symm))
  · have hpos : 0 < (Q.comp h).natDegree := by
      rw [Polynomial.natDegree_comp]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hQd) hdh
    rw [hQ, Polynomial.natDegree_zero] at hpos
    exact (Nat.lt_irrefl 0 hpos)

private lemma poly_eq_C_add_C_mul_X_of_natDegree_eq_one {K : Type*} [CommSemiring K]
    {Q : Polynomial K} (hQ : Q.natDegree = 1) :
    Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
  have h1 := Polynomial.as_sum_range_C_mul_X_pow Q
  rw [hQ, Finset.sum_range_succ, Finset.sum_range_one] at h1
  simpa [pow_zero, pow_one, mul_one, add_comm] using h1

private def IsFreePolySubalg {K : Type*} [CommSemiring K] (R : Subalgebra K (Polynomial K)) : Prop :=
  ∃ n : ℕ, Nonempty (↥R ≃ₐ[K] FreeAlgebra K (Fin n))

private lemma isFreePolySubalg_iff_adjoin_monic {K : Type*} [Field K]
    (R : Subalgebra K (Polynomial K)) (h : Polynomial K)
    (hh_mem : h ∈ R) (hdh : 1 ≤ h.natDegree)
    (hmin : ∀ q ∈ R, 0 < q.natDegree → h.natDegree ≤ q.natDegree)
    {f : Polynomial K} (hf_mem : f ∈ R) (hdf : 1 ≤ f.natDegree) :
    R = Algebra.adjoin K {h} ↔ IsFreePolySubalg R := by
  constructor
  · intro hR_eq
    have hinj := aeval_poly_injective hdh
    let φ : Polynomial K →ₐ[K] Polynomial K := Polynomial.aeval h
    have hrange : φ.range = Algebra.adjoin K {h} := by
      ext y
      simp only [AlgHom.mem_range, φ, aeval_poly_eq_comp, adjoin_singleton_eq_range_comp]
    have eR : R ≃ₐ[K] Polynomial K :=
      (subalgebraCongr (hR_eq.trans hrange.symm)).trans
        (AlgEquiv.ofInjective φ hinj).symm
    exact ⟨1, ⟨eR.trans (freeAlgFin1EquivPoly K).symm⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      let eK := e.trans (freeAlgFin0EquivK K)
      let x : R := ⟨f, hf_mem⟩
      have hx : x = algebraMap K R (eK x) := eK.injective (by simp)
      have hval := congrArg Subtype.val hx
      have hdeg0 : f.natDegree = 0 := by
        change f = Polynomial.C (eK x) at hval
        rw [hval, Polynomial.natDegree_C]
      omega
    have hn_lt2 : n < 2 := by
      by_contra hge
      have hge2 : 2 ≤ n := Nat.le_of_not_lt hge
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let u : R := e.symm (FreeAlgebra.ι K i0)
      let v : R := e.symm (FreeAlgebra.ι K i1)
      have huv : u * v = v * u := Subtype.ext (mul_comm (u : Polynomial K) (v : Polynomial K))
      have heuv : FreeAlgebra.ι K i0 * FreeAlgebra.ι K i1 =
          FreeAlgebra.ι K i1 * FreeAlgebra.ι K i0 := by
        simpa [u, v] using congrArg e huv
      have hma : toMA (evalWord (K := K) [i0, i1]) = toMA (evalWord (K := K) [i1, i0]) := by
        have hw : evalWord (K := K) [i0, i1] = (evalWord (K := K) [i1, i0] : FreeAlgebra K (Fin n)) := by
          simpa [evalWord_cons, evalWord_nil] using heuv
        exact congrArg toMA hw
      rw [toMA_evalWord, toMA_evalWord] at hma
      have hfin : Finsupp.single (FreeMonoid.ofList [i0, i1]) (1 : K) =
          Finsupp.single (FreeMonoid.ofList [i1, i0]) (1 : K) :=
        congrArg MonoidAlgebra.coeff hma
      have hEq : FreeMonoid.ofList [i0, i1] = FreeMonoid.ofList [i1, i0] :=
        (Finsupp.single_left_inj (one_ne_zero : (1 : K) ≠ 0)).mp hfin
      have hl : [i0, i1] = [i1, i0] := congrArg FreeMonoid.toList hEq
      have h01 : i0 = i1 := (List.cons.inj hl).1
      have : (0 : ℕ) = 1 := congrArg Fin.val h01
      omega
    have hn1 : n = 1 := by omega
    subst hn1
    let g : Polynomial K := (e.symm (FreeAlgebra.ι K 0) : Polynomial K)
    have hg_mem : g ∈ R := (e.symm (FreeAlgebra.ι K 0)).2
    have hR_sub_g : ∀ y ∈ R, ∃ Q : Polynomial K, Q.comp g = y := by
      intro y hy
      let Q := freeAlgFin1EquivPoly K (e ⟨y, hy⟩)
      have hQ_eq : e.symm ((freeAlgFin1EquivPoly K).symm Q) = ⟨y, hy⟩ := by simp [Q]
      have hsymm : (freeAlgFin1EquivPoly K).symm Q = Polynomial.aeval (FreeAlgebra.ι K 0) Q := rfl
      have hval : (e.symm (Polynomial.aeval (FreeAlgebra.ι K 0) Q) : Polynomial K) = Q.comp g := by
        induction Q using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, map_add, Subalgebra.coe_add, hp, hq, Polynomial.add_comp]
        | monomial m a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, AlgEquiv.commutes,
            Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
            Polynomial.algebraMap_eq (R := K), Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp]
      refine ⟨Q, ?_⟩
      rw [← hval, ← hsymm, hQ_eq]
    have hg_deg : 1 ≤ g.natDegree := by
      obtain ⟨Qf, hQf⟩ := hR_sub_g f hf_mem
      have hdegf : f.natDegree = Qf.natDegree * g.natDegree := by rw [← hQf, Polynomial.natDegree_comp]
      by_contra h0
      have hg0 : g.natDegree = 0 := by omega
      rw [hg0, mul_zero] at hdegf
      omega
    have hh_le_g : h.natDegree ≤ g.natDegree := hmin g hg_mem hg_deg
    obtain ⟨Qh, hQh⟩ := hR_sub_g h hh_mem
    have hdegh : h.natDegree = Qh.natDegree * g.natDegree := by rw [← hQh, Polynomial.natDegree_comp]
    have hQh_pos : 1 ≤ Qh.natDegree := by
      by_contra h0
      have : Qh.natDegree = 0 := by omega
      rw [this, zero_mul] at hdegh
      omega
    have hQh_deg : Qh.natDegree = 1 := by nlinarith
    have hQh_form := poly_eq_C_add_C_mul_X_of_natDegree_eq_one hQh_deg
    set a := Qh.coeff 1
    set b := Qh.coeff 0
    have ha0 : a ≠ 0 := by
      intro ha
      have h0 : (Polynomial.C b).natDegree = 0 := Polynomial.natDegree_C b
      rw [hQh_form, ha, Polynomial.C_0, zero_mul, zero_add, h0] at hQh_deg
      omega
    have hh_form : h = Polynomial.C a * g + Polynomial.C b := by
      rw [← hQh, hQh_form, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.C_comp, Polynomial.X_comp]
    have hg_in_h : g ∈ Algebra.adjoin K {h} := by
      have hg_eq : g = Polynomial.C a⁻¹ * (h - Polynomial.C b) := by
        rw [hh_form, add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul,
          inv_mul_cancel₀ ha0, Polynomial.C_1, one_mul]
      rw [hg_eq]
      exact (Algebra.adjoin K {h}).mul_mem ((Algebra.adjoin K {h}).algebraMap_mem _)
        ((Algebra.adjoin K {h}).sub_mem (Algebra.subset_adjoin rfl)
          ((Algebra.adjoin K {h}).algebraMap_mem _))
    apply le_antisymm
    · intro y hy
      obtain ⟨Q, rfl⟩ := hR_sub_g y hy
      have hy_g : Q.comp g ∈ Algebra.adjoin K {g} :=
        (adjoin_singleton_eq_range_comp g (Q.comp g)).mpr ⟨Q, rfl⟩
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hg_in_h) hy_g
    · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hh_mem)

lemma unaryFreeDecider_iff {K : Type*} [Field K] [DecidableEq K] [Primcodable K]
    (Y : RawPolyList (Fin 1) K) :
    unaryFreeDecider Y = true ↔ IsFreeFinAlgSubalgebra (adjoinRawPolyList Y) := by
  obtain ⟨e_alg⟩ := adjoinRawPolyList_equiv_poly Y
  have hfree_iff : IsFreeFinAlgSubalgebra (adjoinRawPolyList Y) ↔
      IsFreePolySubalg (Algebra.adjoin K (listToPoly '' { g | g ∈ Y.map rawToPolyList })) := by
    constructor
    · rintro ⟨n, ⟨e⟩⟩; exact ⟨n, ⟨e_alg.symm.trans e⟩⟩
    · rintro ⟨n, ⟨e⟩⟩; exact ⟨n, ⟨e_alg.trans e⟩⟩
  rw [hfree_iff]
  set gs := Y.map rawToPolyList
  set R := Algebra.adjoin K (listToPoly '' { g | g ∈ gs })
  dsimp only [unaryFreeDecider]
  cases hfind : gs.find? (fun g => decide (1 < (trimPoly g).length)) with
  | none =>
    simp only [true_iff]
    have hle1 : ∀ g ∈ gs, (trimPoly g).length ≤ 1 := by
      intro g hg
      have hnot := List.find?_eq_none.mp hfind g hg
      simp only [decide_eq_true_eq, not_lt] at hnot
      exact hnot
    have hR_bot : R = ⊥ := by
      apply le_antisymm
      · apply Algebra.adjoin_le
        rintro _ ⟨g, hg, rfl⟩
        have hlen := hle1 g hg
        rw [← listToPoly_trimPoly g]
        rcases htp_eq : trimPoly g with _ | ⟨c, _ | ⟨_, _⟩⟩
        · rw [listToPoly_nil]; exact Subalgebra.zero_mem _
        · rw [listToPoly_singleton]; exact Subalgebra.algebraMap_mem _ c
        · rw [htp_eq] at hlen; simp at hlen
      · exact bot_le
    have eR : R ≃ₐ[K] FreeAlgebra K (Fin 0) :=
      (subalgebraCongr hR_bot).trans
        ((botEquivK K (Polynomial K)).trans (freeAlgFin0EquivK K).symm)
    exact ⟨0, ⟨eR⟩⟩
  | some p =>
    have hp_mem : p ∈ gs := List.mem_of_find?_eq_some hfind
    have hp_deg1 : 1 < (trimPoly p).length :=
      of_decide_eq_true (List.find?_some (p := fun g => decide (1 < (trimPoly g).length)) hfind)
    set tp := trimPoly p
    have htp_trim : IsTrimmed tp := trimPoly_isTrimmed p
    have htp_ne : tp ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hp_nz : listToPoly p ≠ 0 := fun h0 =>
      htp_ne ((listToPoly_eq_zero_iff_trimPoly p).mp h0)
    have hlc_eq : tp.getLastD 0 = (listToPoly p).leadingCoeff := by
      rw [← listToPoly_trimPoly p, (natDegree_listToPoly_of_isTrimmed htp_trim htp_ne).2,
        getLast_eq_getLastD]
    have hlc_nz : tp.getLastD 0 ≠ 0 := hlc_eq ▸ Polynomial.leadingCoeff_ne_zero.mpr hp_nz
    set f := polyScale (tp.getLastD 0)⁻¹ tp
    have hf_eq : listToPoly f = Polynomial.C (tp.getLastD 0)⁻¹ * listToPoly p := by
      dsimp only [f]
      rw [listToPoly_polyScale, listToPoly_trimPoly]
    have hf_monic : (listToPoly f).Monic := by
      rw [hf_eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        ← hlc_eq, inv_mul_cancel₀ hlc_nz]
    have hf_deg1 : 1 ≤ (listToPoly f).natDegree := by
      rw [hf_eq, Polynomial.natDegree_C_mul (inv_ne_zero hlc_nz),
        ← listToPoly_trimPoly p, (natDegree_listToPoly_of_isTrimmed htp_trim htp_ne).1]
      omega
    have hf_mem : listToPoly f ∈ R := by
      rw [hf_eq]
      exact R.mul_mem (R.algebraMap_mem _) (Algebra.subset_adjoin ⟨p, hp_mem, rfl⟩)
    obtain ⟨hmonic, hdh, _, hh_mem, hmin⟩ := minMonicRel_spec f gs hf_monic hf_deg1 hf_mem
    set h := minMonicRel f (stabHNF f gs)
    have hall_iff : unaryFreeDeciderSome gs p = true ↔ R = Algebra.adjoin K {listToPoly h} := by
      change gs.all (inAdjoinPoly h) = true ↔ _
      have hin : ∀ g : List K,
          inAdjoinPoly h g = true ↔ listToPoly g ∈ Algebra.adjoin K {listToPoly h} :=
        fun g => inAdjoinPoly_eq_true_iff hmonic hdh g
      rw [List.all_eq_true]
      simp only [hin]
      constructor
      · intro hall
        apply le_antisymm
        · refine Algebra.adjoin_le ?_
          rintro _ ⟨g, hg, rfl⟩
          exact hall g hg
        · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hh_mem)
      · intro hR_eq g hg
        rw [← hR_eq]
        exact Algebra.subset_adjoin (Set.mem_image_of_mem listToPoly hg)
    exact hall_iff.trans
      (isFreePolySubalg_iff_adjoin_monic R (listToPoly h) hh_mem hdh hmin hf_mem hf_deg1)

theorem decidable_free_one_letter
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ComputablePred (fun Y : RawPolyList (Fin 1) K => IsFreeFinAlgSubalgebra (adjoinRawPolyList Y)) := by
  have hbool : ComputablePred (fun Y : RawPolyList (Fin 1) K => unaryFreeDecider Y = true) :=
    ⟨fun Y => instDecidableEqBool _ true, computable_unaryFreeDecider.of_eq fun Y => by
      cases h : unaryFreeDecider Y <;> simp [h]⟩
  exact hbool.of_eq fun Y => unaryFreeDecider_iff Y

end MainDecider

/-- Decidability of abstract freeness in `K[x]` for literal unital ring isomorphism,
    derived from `decidable_free_one_letter`, `isFreeRingSubalgebra_iff_isFreeAlgSubalgebra`,
    and `isFreeAlgSubalgebra_iff_exists_fin_basis`. -/
theorem decidable_free_ring_one_letter
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ComputablePred (fun Y : RawPolyList (Fin 1) K =>
      IsFreeRingSubalgebra.{_, 0, 0} (adjoinRawPolyList Y)) := by
  refine (decidable_free_one_letter K).of_eq fun Y => ?_
  have hfin : (evalRawPoly (K := K) '' { p | p ∈ Y }).Finite := (Y.finite_toSet).image _
  change IsFreeFinAlgSubalgebra (Algebra.adjoin K (evalRawPoly '' { p | p ∈ Y })) ↔
    IsFreeRingSubalgebra.{0, 0, 0} (Algebra.adjoin K (evalRawPoly '' { p | p ∈ Y }))
  rw [← isFreeAlgSubalgebra_iff_exists_fin_basis.{0, 0, 0} _ hfin,
    ← isFreeRingSubalgebra_iff_isFreeAlgSubalgebra.{0, 0, 0}]

end DecidingAbstractFreenessFull
