import BoundedCodeFactors.Core
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block

/-!
# Integral Rational Noncommutative Series

Linear representations over `ℤ` and closure under rational operations, isolated from `Core.lean`
so counterexample editions do not pull `Mathlib.Data.Matrix`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis
open Computability

section RationalSeries

open Matrix

variable {A : Type*}

/-- Product of step matrices along a word `w` in a finite linear representation. -/
def evalMatrices {n : ℕ} (step : A → Matrix (Fin n) (Fin n) ℤ) :
    List A → Matrix (Fin n) (Fin n) ℤ
  | [] => 1
  | a :: w => step a * evalMatrices step w

@[simp]
theorem evalMatrices_nil {n : ℕ} (step : A → Matrix (Fin n) (Fin n) ℤ) :
    evalMatrices step [] = 1 := rfl

@[simp]
theorem evalMatrices_cons {n : ℕ} (step : A → Matrix (Fin n) (Fin n) ℤ) (a : A) (w : List A) :
    evalMatrices step (a :: w) = step a * evalMatrices step w := rfl

theorem evalMatrices_append {n : ℕ} (step : A → Matrix (Fin n) (Fin n) ℤ) (u v : List A) :
    evalMatrices step (u ++ v) = evalMatrices step u * evalMatrices step v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Matrix.mul_assoc]

/-- Linear representation evaluation `λ ⬝ᵥ (M_w *ᵥ γ)` on a word `w`. -/
def evalRep {n : ℕ} (init : Fin n → ℤ) (step : A → Matrix (Fin n) (Fin n) ℤ)
    (final : Fin n → ℤ) (w : List A) : ℤ :=
  init ⬝ᵥ (evalMatrices step w *ᵥ final)

/-- An integral series `F : WordSeries A ℤ` is rational (`ℤ`-rational) if it is realized by
a finite linear representation `F[w] = λ M_w γ` over `ℤ` (equivalently, a finite weighted
automaton over `ℤ`). -/
def IsRationalSeries (F : WordSeries A ℤ) : Prop :=
  ∃ (n : ℕ) (init : Fin n → ℤ) (step : A → Matrix (Fin n) (Fin n) ℤ) (final : Fin n → ℤ),
    ∀ w : List A, F w = evalRep init step final w

theorem isRationalSeries_wsZero : IsRationalSeries (wsZero : WordSeries A ℤ) :=
  ⟨0, Fin.elim0, fun _ => Matrix.of (fun i _ => Fin.elim0 i), Fin.elim0, fun w => by
    simp [evalRep, dotProduct]⟩

theorem isRationalSeries_wsOne : IsRationalSeries (wsOne : WordSeries A ℤ) :=
  ⟨1, fun _ => 1, fun _ => 0, fun _ => 1, fun w => by
    cases w <;> simp [evalRep, dotProduct, mulVec]⟩

theorem isRationalSeries_wsAlpha : IsRationalSeries (wsAlpha A : WordSeries A ℤ) := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun i j => if i = 0 ∧ j = 1 then 1 else 0)
  refine ⟨2, ![1, 0], fun _ => M, ![0, 1], fun w => ?_⟩
  rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
  · simp [evalRep, dotProduct, mulVec, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  · simp [evalRep, M, dotProduct, mulVec, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  · have hzero : evalMatrices (fun (_ : A) => M) (a :: b :: u) = 0 := by
      have hsq : M * M = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
      simp [evalMatrices, ← Matrix.mul_assoc, hsq]
    simp [evalRep, hzero]

/-- Characteristic series of any regular language is `ℤ`-rational, via the transition
matrices of a DFA recognizing `L`. -/
theorem isRationalSeries_wsChar_of_isRegular {L : Set (List A)} (hL : Language.IsRegular L) :
    IsRationalSeries (wsChar L : WordSeries A ℤ) := by
  classical
  rcases hL with ⟨σ, _, M, rfl⟩
  obtain ⟨e⟩ := Fintype.truncEquivFin σ
  let n := Fintype.card σ
  let init : Fin n → ℤ := fun i => if i = e M.start then 1 else 0
  let step : A → Matrix (Fin n) (Fin n) ℤ :=
    fun a => Matrix.of (fun i j => if e (M.step (e.symm i) a) = j then 1 else 0)
  let final : Fin n → ℤ := fun j => if e.symm j ∈ M.accept then 1 else 0
  have heval : ∀ (w : List A) (s : σ),
      (evalMatrices step w *ᵥ final) (e s) = if M.evalFrom s w ∈ M.accept then 1 else 0 := by
    intro w
    induction w with
    | nil =>
      intro s
      simp only [evalMatrices_nil, Matrix.one_mulVec, final, e.symm_apply_apply, DFA.evalFrom_nil]
      split_ifs with h <;> simp [h]
    | cons a u ih =>
      intro s
      rw [evalMatrices_cons, ← Matrix.mulVec_mulVec]
      change ∑ j : Fin n, step a (e s) j * (evalMatrices step u *ᵥ final) j =
        if M.evalFrom s (a :: u) ∈ M.accept then 1 else 0
      simp only [step, Matrix.of_apply, e.symm_apply_apply]
      have hsingle : (∑ j : Fin n,
          (if e (M.step s a) = j then (1 : ℤ) else 0) * (evalMatrices step u *ᵥ final) j) =
          (evalMatrices step u *ᵥ final) (e (M.step s a)) := by
        rw [Finset.sum_eq_single (e (M.step s a))]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsingle, ih (M.step s a), DFA.evalFrom_cons]
  refine ⟨n, init, step, final, fun w => ?_⟩
  simp only [evalRep, dotProduct, init]
  have hsingle : (∑ i : Fin n, (if i = e M.start then (1 : ℤ) else 0) *
      (evalMatrices step w *ᵥ final) i) = (evalMatrices step w *ᵥ final) (e M.start) := by
    rw [Finset.sum_eq_single (e M.start)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsingle, heval w M.start]
  by_cases hw : w ∈ (M.accepts : Set (List A))
  · rw [wsChar_mem hw]
    have hmem : M.evalFrom M.start w ∈ M.accept := by simpa [DFA.mem_accepts, DFA.eval] using hw
    simp [hmem]
  · rw [wsChar_not_mem hw]
    have hmem : M.evalFrom M.start w ∉ M.accept := by simpa [DFA.mem_accepts, DFA.eval] using hw
    simp [hmem]

theorem isRationalSeries_neg {F : WordSeries A ℤ} (hF : IsRationalSeries F) :
    IsRationalSeries (wsNeg F) := by
  rcases hF with ⟨n, init, step, final, hrep⟩
  refine ⟨n, -init, step, final, fun w => ?_⟩
  simp [evalRep, hrep w, dotProduct]

theorem isRationalSeries_add {F G : WordSeries A ℤ}
    (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (wsAdd F G) := by
  rcases hF with ⟨n₁, lam₁, M₁, gam₁, hF⟩
  rcases hG with ⟨n₂, lam₂, M₂, gam₂, hG⟩
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let stepSum : A → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ :=
    fun a => Matrix.fromBlocks (M₁ a) 0 0 (M₂ a)
  let initSum : Fin n₁ ⊕ Fin n₂ → ℤ := Sum.elim lam₁ lam₂
  let finalSum : Fin n₁ ⊕ Fin n₂ → ℤ := Sum.elim gam₁ gam₂
  let evalSum : List A → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ :=
    List.foldr (fun a acc => stepSum a * acc) 1
  have heval_reindex : ∀ w : List A,
      evalMatrices (fun a => (stepSum a).reindex e e) w = (evalSum w).reindex e e := by
    intro w
    induction w with
    | nil =>
      simp [evalMatrices_nil, evalSum]
    | cons a u ih =>
      simp only [evalMatrices_cons, evalSum, List.foldr_cons] at ih ⊢
      rw [ih, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
      exact Matrix.submatrix_mul_equiv (stepSum a) (List.foldr (fun a acc => stepSum a * acc) 1 u)
        e.symm e.symm e.symm
  have heval_blocks : ∀ w : List A,
      evalSum w = Matrix.fromBlocks (evalMatrices M₁ w) 0 0 (evalMatrices M₂ w) := by
    intro w
    induction w with
    | nil =>
      simp [evalSum, evalMatrices_nil, Matrix.fromBlocks_one]
    | cons a u ih =>
      simp only [evalSum, List.foldr_cons] at ih ⊢
      rw [ih]
      simp [stepSum, Matrix.fromBlocks_multiply, evalMatrices_cons]
  refine ⟨n₁ + n₂, initSum ∘ e.symm, fun a => (stepSum a).reindex e e, finalSum ∘ e.symm, fun w => ?_⟩
  rw [wsAdd_apply, hF w, hG w]
  simp only [evalRep, heval_reindex w, heval_blocks w]
  have hmulVec : ((Matrix.fromBlocks (evalMatrices M₁ w) 0 0 (evalMatrices M₂ w)).reindex e e *ᵥ
      (finalSum ∘ e.symm)) =
      (Sum.elim (evalMatrices M₁ w *ᵥ gam₁) (evalMatrices M₂ w *ᵥ gam₂)) ∘ e.symm := by
    ext k
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← e.sum_comp]
    cases e.symm k <;> simp [finalSum, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  rw [hmulVec]
  simp only [dotProduct]
  rw [← e.sum_comp]
  simp [initSum, Fintype.sum_sum_type]

theorem isRationalSeries_sub {F G : WordSeries A ℤ}
    (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (wsSub F G) := by
  rw [wsSub_eq_wsAdd_wsNeg]
  exact isRationalSeries_add hF (isRationalSeries_neg hG)

/-- Closure of `IsRationalSeries` under Cauchy product, via block upper-triangular matrices. -/
theorem isRationalSeries_wsMul {F G : WordSeries A ℤ}
    (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (wsMul F G) := by
  rcases hF with ⟨n₁, lam₁, M₁, gam₁, hF⟩
  rcases hG with ⟨n₂, lam₂, M₂, gam₂, hG⟩
  simp only [evalRep] at hF hG
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let stepSum : A → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ :=
    fun a => Matrix.fromBlocks (M₁ a) (Matrix.of fun i j => (M₁ a *ᵥ gam₁) i * lam₂ j) 0 (M₂ a)
  let initSum : Fin n₁ ⊕ Fin n₂ → ℤ := Sum.elim lam₁ ((lam₁ ⬝ᵥ gam₁) • lam₂)
  let finalSum : Fin n₁ ⊕ Fin n₂ → ℤ := Sum.elim 0 gam₂
  let evalSum : List A → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ :=
    List.foldr (fun a acc => stepSum a * acc) 1
  let ur : List A → Fin n₁ → ℤ := fun w j =>
    ∑ i : Fin w.length, (evalMatrices M₁ (w.take (i.val + 1)) *ᵥ gam₁) j * G (w.drop (i.val + 1))
  have heval_reindex : ∀ w : List A,
      evalMatrices (fun a => (stepSum a).reindex e e) w = (evalSum w).reindex e e := by
    intro w
    induction w with
    | nil =>
      simp [evalMatrices_nil, evalSum]
    | cons a u ih =>
      simp only [evalMatrices_cons, evalSum, List.foldr_cons] at ih ⊢
      rw [ih, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
      exact Matrix.submatrix_mul_equiv (stepSum a) (List.foldr (fun a acc => stepSum a * acc) 1 u)
        e.symm e.symm e.symm
  have heval_vec : ∀ w : List A,
      evalSum w *ᵥ finalSum = Sum.elim (ur w) (evalMatrices M₂ w *ᵥ gam₂) := by
    intro w
    induction w with
    | nil =>
      ext k
      cases k <;> simp [evalSum, finalSum, ur]
    | cons a u ih =>
      have hstep : evalSum (a :: u) *ᵥ finalSum =
          stepSum a *ᵥ Sum.elim (ur u) (evalMatrices M₂ u *ᵥ gam₂) := by
        change (stepSum a * evalSum u) *ᵥ finalSum = _
        rw [← Matrix.mulVec_mulVec, ih]
      rw [hstep]
      ext k
      cases k with
      | inr k =>
        have hlhs : (stepSum a *ᵥ Sum.elim (ur u) (evalMatrices M₂ u *ᵥ gam₂)) (Sum.inr k) =
            (M₂ a *ᵥ (evalMatrices M₂ u *ᵥ gam₂)) k := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stepSum]
        rw [hlhs, Sum.elim_inr, evalMatrices_cons, ← Matrix.mulVec_mulVec]
      | inl j =>
        have hlhs : (stepSum a *ᵥ Sum.elim (ur u) (evalMatrices M₂ u *ᵥ gam₂)) (Sum.inl j) =
            (∑ i : Fin n₁, M₁ a j i * ur u i) +
              ∑ k : Fin n₂, (M₁ a *ᵥ gam₁) j * lam₂ k * (evalMatrices M₂ u *ᵥ gam₂) k := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stepSum, mul_assoc]
        rw [hlhs, Sum.elim_inl]
        have h1 : (∑ i : Fin n₁, M₁ a j i * ur u i) =
            ∑ idx : Fin u.length,
              (evalMatrices M₁ ((a :: u).take (idx.val + 2)) *ᵥ gam₁) j *
                G ((a :: u).drop (idx.val + 2)) := by
          simp only [ur, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hmul : (∑ i : Fin n₁,
              M₁ a j i * ((evalMatrices M₁ (u.take (idx.val + 1)) *ᵥ gam₁) i *
                G (u.drop (idx.val + 1)))) =
              (∑ i : Fin n₁, M₁ a j i * (evalMatrices M₁ (u.take (idx.val + 1)) *ᵥ gam₁) i) *
                G (u.drop (idx.val + 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hmul]
          have hmv : (∑ i : Fin n₁,
              M₁ a j i * (evalMatrices M₁ (u.take (idx.val + 1)) *ᵥ gam₁) i) =
              (evalMatrices M₁ ((a :: u).take (idx.val + 2)) *ᵥ gam₁) j := by
            change (M₁ a *ᵥ (evalMatrices M₁ (u.take (idx.val + 1)) *ᵥ gam₁)) j = _
            rw [Matrix.mulVec_mulVec, ← evalMatrices_cons]
            rfl
          rw [hmv]
          rfl
        have h2 : (∑ k : Fin n₂,
              (M₁ a *ᵥ gam₁) j * lam₂ k * (evalMatrices M₂ u *ᵥ gam₂) k) =
            (evalMatrices M₁ ((a :: u).take 1) *ᵥ gam₁) j * G ((a :: u).drop 1) := by
          have hmul : (∑ k : Fin n₂,
              (M₁ a *ᵥ gam₁) j * lam₂ k * (evalMatrices M₂ u *ᵥ gam₂) k) =
              (M₁ a *ᵥ gam₁) j * (lam₂ ⬝ᵥ (evalMatrices M₂ u *ᵥ gam₂)) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
          rw [hmul, ← hG u]
          simp [evalMatrices_cons, evalMatrices_nil]
        rw [h1, h2]
        symm
        dsimp only [ur]
        rw [List.length_cons, Fin.sum_univ_eq_sum_range (fun k =>
          (evalMatrices M₁ ((a :: u).take (k + 1)) *ᵥ gam₁) j * G ((a :: u).drop (k + 1))),
          Finset.sum_range_succ',
          Fin.sum_univ_eq_sum_range (fun k =>
            (evalMatrices M₁ ((a :: u).take (k + 2)) *ᵥ gam₁) j * G ((a :: u).drop (k + 2)))]
  refine ⟨n₁ + n₂, initSum ∘ e.symm, fun a => (stepSum a).reindex e e, finalSum ∘ e.symm,
    fun w => ?_⟩
  simp only [evalRep, heval_reindex w]
  have hmulVec : (evalSum w).reindex e e *ᵥ (finalSum ∘ e.symm) =
      (evalSum w *ᵥ finalSum) ∘ e.symm := by
    ext k
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← e.sum_comp]
    simp
  rw [hmulVec]
  have hdot : (initSum ∘ e.symm) ⬝ᵥ ((evalSum w *ᵥ finalSum) ∘ e.symm) =
      initSum ⬝ᵥ (evalSum w *ᵥ finalSum) := by
    simp only [dotProduct]
    rw [← e.sum_comp]
    simp
  rw [hdot, heval_vec w]
  have hsplit : initSum ⬝ᵥ Sum.elim (ur w) (evalMatrices M₂ w *ᵥ gam₂) =
      (∑ j : Fin n₁, lam₁ j * ur w j) +
        ∑ k : Fin n₂, ((lam₁ ⬝ᵥ gam₁) • lam₂) k * (evalMatrices M₂ w *ᵥ gam₂) k := by
    simp [dotProduct, Fintype.sum_sum_type, initSum]
  rw [hsplit]
  have hhead : (∑ j : Fin n₁, lam₁ j * ur w j) =
      ∑ i : Fin w.length, F (w.take (i.val + 1)) * G (w.drop (i.val + 1)) := by
    simp only [ur, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : (∑ j : Fin n₁,
        lam₁ j * ((evalMatrices M₁ (w.take (i.val + 1)) *ᵥ gam₁) j * G (w.drop (i.val + 1)))) =
        (lam₁ ⬝ᵥ (evalMatrices M₁ (w.take (i.val + 1)) *ᵥ gam₁)) * G (w.drop (i.val + 1)) := by
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hmul, ← hF (w.take (i.val + 1))]
  have htail : (∑ k : Fin n₂, ((lam₁ ⬝ᵥ gam₁) • lam₂) k * (evalMatrices M₂ w *ᵥ gam₂) k) =
      F (w.take 0) * G (w.drop 0) := by
    have hmul : (∑ k : Fin n₂, ((lam₁ ⬝ᵥ gam₁) • lam₂) k * (evalMatrices M₂ w *ᵥ gam₂) k) =
        (lam₁ ⬝ᵥ gam₁) * (lam₂ ⬝ᵥ (evalMatrices M₂ w *ᵥ gam₂)) := by
      trans (lam₁ ⬝ᵥ gam₁) * ∑ k : Fin n₂, lam₂ k * (evalMatrices M₂ w *ᵥ gam₂) k
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_assoc]
      · rfl
    rw [hmul, ← hG w]
    have hFnil : lam₁ ⬝ᵥ gam₁ = F [] := by
      simpa [evalMatrices_nil] using (hF []).symm
    rw [hFnil]
    simp
  rw [hhead, htail, wsMul_apply]
  symm
  rw [Fin.sum_univ_eq_sum_range (fun k => F (w.take k) * G (w.drop k)),
    Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun k => F (w.take (k + 1)) * G (w.drop (k + 1)))]

/-- Closure of `IsRationalSeries` under `wsStar` when `F [] = 0`. -/
theorem isRationalSeries_wsStar {F : WordSeries A ℤ}
    (hF : IsRationalSeries F) (hF0 : F [] = 0) :
    IsRationalSeries (wsStar F) := by
  let _ := hF0
  rcases hF with ⟨n, lam, M, gam, hF⟩
  simp only [evalRep] at hF
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let stepSum : A → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ := fun a =>
    Matrix.fromBlocks (M a) (Matrix.of fun i _ => (M a *ᵥ gam) i)
      (Matrix.of fun _ j => (lam ᵥ* M a) j) (Matrix.of fun _ _ => lam ⬝ᵥ (M a *ᵥ gam))
  let initSum : Fin n ⊕ Fin 1 → ℤ := Sum.elim 0 (fun _ => 1)
  let finalSum : Fin n ⊕ Fin 1 → ℤ := Sum.elim 0 (fun _ => 1)
  let evalSum : List A → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ :=
    List.foldr (fun a acc => stepSum a * acc) 1
  let ur : List A → Fin n → ℤ := fun w j =>
    ∑ i : Fin w.length, (evalMatrices M (w.take (i.val + 1)) *ᵥ gam) j * wsStar F (w.drop (i.val + 1))
  have heval_reindex : ∀ w : List A,
      evalMatrices (fun a => (stepSum a).reindex e e) w = (evalSum w).reindex e e := by
    intro w
    induction w with
    | nil =>
      simp [evalMatrices_nil, evalSum]
    | cons a u ih =>
      simp only [evalMatrices_cons, evalSum, List.foldr_cons] at ih ⊢
      rw [ih, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
      exact Matrix.submatrix_mul_equiv (stepSum a) (List.foldr (fun a acc => stepSum a * acc) 1 u)
        e.symm e.symm e.symm
  have heval_vec : ∀ w : List A,
      evalSum w *ᵥ finalSum = Sum.elim (ur w) (fun _ => wsStar F w) := by
    intro w
    induction w with
    | nil =>
      ext k
      cases k <;> simp [evalSum, finalSum, ur]
    | cons a u ih =>
      have hstep : evalSum (a :: u) *ᵥ finalSum =
          stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u) := by
        change (stepSum a * evalSum u) *ᵥ finalSum = _
        rw [← Matrix.mulVec_mulVec, ih]
      rw [hstep]
      ext k
      cases k with
      | inl j =>
        have hlhs : (stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u)) (Sum.inl j) =
            (∑ i : Fin n, M a j i * ur u i) + (M a *ᵥ gam) j * wsStar F u := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stepSum]
        rw [hlhs, Sum.elim_inl]
        have h1 : (∑ i : Fin n, M a j i * ur u i) =
            ∑ idx : Fin u.length,
              (evalMatrices M ((a :: u).take (idx.val + 2)) *ᵥ gam) j *
                wsStar F ((a :: u).drop (idx.val + 2)) := by
          simp only [ur, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hmul : (∑ i : Fin n,
              M a j i * ((evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i *
                wsStar F (u.drop (idx.val + 1)))) =
              (∑ i : Fin n, M a j i * (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i) *
                wsStar F (u.drop (idx.val + 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hmul]
          have hmv : (∑ i : Fin n,
              M a j i * (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i) =
              (evalMatrices M ((a :: u).take (idx.val + 2)) *ᵥ gam) j := by
            change (M a *ᵥ (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam)) j = _
            rw [Matrix.mulVec_mulVec, ← evalMatrices_cons]
            rfl
          rw [hmv]
          rfl
        have h2 : (M a *ᵥ gam) j * wsStar F u =
            (evalMatrices M ((a :: u).take 1) *ᵥ gam) j * wsStar F ((a :: u).drop 1) := by
          simp [evalMatrices_cons, evalMatrices_nil]
        rw [h1, h2]
        symm
        dsimp only [ur]
        rw [List.length_cons, Fin.sum_univ_eq_sum_range (fun k =>
          (evalMatrices M ((a :: u).take (k + 1)) *ᵥ gam) j * wsStar F ((a :: u).drop (k + 1))),
          Finset.sum_range_succ',
          Fin.sum_univ_eq_sum_range (fun k =>
            (evalMatrices M ((a :: u).take (k + 2)) *ᵥ gam) j * wsStar F ((a :: u).drop (k + 2)))]
      | inr z =>
        have hlhs : (stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u)) (Sum.inr 0) =
            (∑ i : Fin n, (lam ᵥ* M a) i * ur u i) + (lam ⬝ᵥ (M a *ᵥ gam)) * wsStar F u := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stepSum]
        have huniq : (stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u)) (Sum.inr z) =
            (stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u)) (Sum.inr 0) := by
          congr 1
          exact congrArg Sum.inr (Subsingleton.elim z 0)
        rw [huniq, hlhs, Sum.elim_inr]
        have h1 : (∑ i : Fin n, (lam ᵥ* M a) i * ur u i) =
            ∑ idx : Fin u.length,
              F ((a :: u).take (idx.val + 2)) * wsStar F ((a :: u).drop (idx.val + 2)) := by
          simp only [ur, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hmul : (∑ i : Fin n,
              (lam ᵥ* M a) i * ((evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i *
                wsStar F (u.drop (idx.val + 1)))) =
              (∑ i : Fin n, (lam ᵥ* M a) i *
                (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i) *
                wsStar F (u.drop (idx.val + 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hmul]
          have hvm : (∑ i : Fin n,
              (lam ᵥ* M a) i * (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i) =
              F ((a :: u).take (idx.val + 2)) := by
            let v : Fin n → ℤ := evalMatrices M (u.take (idx.val + 1)) *ᵥ gam
            have hswap : (∑ i : Fin n, (lam ᵥ* M a) i * v i) = lam ⬝ᵥ (M a *ᵥ v) := by
              simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              ring
            change (∑ i : Fin n, (lam ᵥ* M a) i * v i) = _
            rw [hswap]
            change lam ⬝ᵥ (M a *ᵥ (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam)) = _
            rw [Matrix.mulVec_mulVec, ← evalMatrices_cons]
            exact (hF ((a :: u).take (idx.val + 2))).symm
          rw [hvm]
          rfl
        have h2 : (lam ⬝ᵥ (M a *ᵥ gam)) * wsStar F u =
            F ((a :: u).take 1) * wsStar F ((a :: u).drop 1) := by
          have hFa : lam ⬝ᵥ (M a *ᵥ gam) = F [a] := by
            simpa [evalMatrices_cons, evalMatrices_nil] using (hF [a]).symm
          rw [hFa]
          rfl
        rw [h1, h2, wsStar_cons]
        symm
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          F ((a :: u).take (k + 1)) * wsStar F ((a :: u).drop (k + 1))),
          Finset.sum_range_succ',
          Fin.sum_univ_eq_sum_range (fun k =>
            F ((a :: u).take (k + 2)) * wsStar F ((a :: u).drop (k + 2)))]
  refine ⟨n + 1, initSum ∘ e.symm, fun a => (stepSum a).reindex e e, finalSum ∘ e.symm,
    fun w => ?_⟩
  simp only [evalRep, heval_reindex w]
  have hmulVec : (evalSum w).reindex e e *ᵥ (finalSum ∘ e.symm) =
      (evalSum w *ᵥ finalSum) ∘ e.symm := by
    ext k
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← e.sum_comp]
    simp
  rw [hmulVec]
  have hdot : (initSum ∘ e.symm) ⬝ᵥ ((evalSum w *ᵥ finalSum) ∘ e.symm) =
      initSum ⬝ᵥ (evalSum w *ᵥ finalSum) := by
    simp only [dotProduct]
    rw [← e.sum_comp]
    simp
  rw [hdot, heval_vec w]
  simp [dotProduct, Fintype.sum_sum_type, initSum]

end RationalSeries


section RationalHelpers

variable {A : Type*}

/-- Scalar multiplication of a formal series. -/
def wsSmul {R S : Type*} [SMul R S] (c : R) (F : WordSeries A S) : WordSeries A S :=
  fun w => c • F w

@[simp]
theorem wsSmul_apply {R S : Type*} [SMul R S] (c : R) (F : WordSeries A S) (w : List A) :
    wsSmul c F w = c • F w := rfl

theorem isRationalSeries_smul (c : ℤ) {F : WordSeries A ℤ} (hF : IsRationalSeries F) :
    IsRationalSeries (wsSmul c F) := by
  rcases hF with ⟨n, init, step, term, hrep⟩
  refine ⟨n, fun i => c * init i, step, term, fun w => ?_⟩
  rw [wsSmul_apply, smul_eq_mul, hrep w, evalRep, evalRep]
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

/-- `n`-th Cauchy power of `wsAlpha A`. -/
def wsPowAlpha (A : Type*) {R : Type*} [Semiring R] : ℕ → WordSeries A R
  | 0 => wsOne
  | n + 1 => wsMul (wsPowAlpha A n) (wsAlpha A)

theorem isRationalSeries_pow_wsAlpha (n : ℕ) :
    IsRationalSeries (wsPowAlpha A n : WordSeries A ℤ) := by
  induction n with
  | zero => exact isRationalSeries_wsOne
  | succ n ih => exact isRationalSeries_wsMul ih isRationalSeries_wsAlpha

end RationalHelpers

end BoundedCodeFactors
