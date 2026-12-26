module

public import DecidingAbstractFreenessFull.FixedDegreeFreeness
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Power-of-Two Clocked Verifier and Hilbert-Series Gap Separation

This file formalizes §7 ("Finite presentation and Hilbert-series complexity", pp. 12–14) of
`the revised full manuscript`:
1. General Hilbert-series and power-series helpers (`hilbertSeries_map_freeAlgebraCongr`,
   `powerSeries_eq_poly_of_finite_support`, `nat_clog_two_unique`, `rePred_image_pair_of_inj`).
2. `pow2Verifier`: extends `clockedVerifier` with `active` and `matched` scratch bits, a
   power-of-two capacity verifier (Stage 1.5), a strict clock-majority verifier (Stage 2.5),
   and an optional fixed target-prefix filter `exactTarget`.
3. `pow2Verifier_outdegLeOne`, `pow2Verifier_oneCellAcyclic`, `pow2Verifier_cycle_sound`,
   `pow2Verifier_cycle_complete`, and `pow2Verifier_core_spec` — establishing the exact
   rationality-vs-transcendence and finite-presentability-vs-non-FP separation when combined with
   `fourRuleSystem` via `WeightedRewriteSystem.disjointUnion`.
-/

namespace DecidingAbstractFreenessFull

open Encodable Denumerable
open scoped Classical Matrix

/-! ### 1. Hilbert-Series, Power-Series, and Computability Helpers -/

section PowerOfTwoHelpers

private lemma evalWord_map_freeAlgebraCongr {K A B : Type*} [CommSemiring K]
    (e : A ≃ B) (w : List A) :
    freeAlgebraCongr (K := K) e (evalWord w) = evalWord (w.map e) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons a w ih =>
    rw [evalWord_cons, map_mul, ih, List.map_cons, evalWord_cons]
    congr 1
    simp [freeAlgebraCongr]

private lemma coeff_freeAlgebraCongr {K A B : Type*} [CommSemiring K]
    (e : A ≃ B) (f : FreeAlgebra K A) (w : List A) :
    coeff (w.map e) (freeAlgebraCongr (K := K) e f) = coeff w f := by
  conv_lhs => rw [← sum_coeff_evalWord f]
  rw [map_sum, coeff_sum]
  simp_rw [map_smul, evalWord_map_freeAlgebraCongr, coeff_smul, coeff_evalWord, mul_ite, mul_one,
    mul_zero]
  by_cases hmem : FreeMonoid.ofList w ∈ (toMA f).coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · simp [coeff]
    · intro x _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      apply FreeMonoid.toListEquiv.injective
      exact List.map_injective_iff.mpr e.injective heq
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro x hx
      rw [ite_eq_right]
      intro heq
      apply hmem
      have hxw : FreeMonoid.toList x = w := List.map_injective_iff.mpr e.injective heq
      have hxe : x = FreeMonoid.ofList w := FreeMonoid.toListEquiv.injective hxw
      exact hxe ▸ hx

private lemma exists_map_of_coeff_freeAlgebraCongr_ne_zero {K A B : Type*} [CommSemiring K]
    (e : A ≃ B) {f : FreeAlgebra K A} {u : List B}
    (hu : coeff u (freeAlgebraCongr (K := K) e f) ≠ 0) :
    ∃ w : List A, u = w.map e ∧ coeff w f ≠ 0 := by
  refine ⟨u.map e.symm, ?_, ?_⟩
  · simp [List.map_map]
  · have h := coeff_freeAlgebraCongr e f (u.map e.symm)
    rw [List.map_map] at h
    simp only [Function.comp_def, Equiv.apply_symm_apply] at h
    rw [List.map_id'] at h
    exact h ▸ hu

theorem hilbertSeries_map_freeAlgebraCongr {K A B : Type*} [Field K]
    (e : A ≃ B) (R : Subalgebra K (FreeAlgebra K A)) :
    hilbertSeries (R.map (freeAlgebraCongr (K := K) e).toAlgHom) = hilbertSeries R := by
  apply PowerSeries.ext
  intro n
  rw [coeff_hilbertSeries, coeff_hilbertSeries]
  congr 1
  unfold hilbertCoeff
  let φ : FreeAlgebra K A →ₐ[K] FreeAlgebra K B := (freeAlgebraCongr (K := K) e).toAlgHom
  have hφ_inj : Function.Injective φ := (freeAlgebraCongr (K := K) e).injective
  let eR : R ≃ₐ[K] R.map φ := subalgebraMapEquivOfInj φ hφ_inj R
  have heR_val : ∀ r : R, (eR r).1 = freeAlgebraCongr (K := K) e r.1 := fun _ => rfl
  have hmem_iff : ∀ r : R,
      eR r ∈ homogSubmodule (R.map φ) n ↔ r ∈ homogSubmodule R n := by
    intro r
    simp only [mem_homogSubmodule_iff, heR_val]
    constructor
    · intro h w hw
      have hcw : coeff (w.map e) (freeAlgebraCongr (K := K) e r.1) ≠ 0 := by
        rwa [coeff_freeAlgebraCongr]
      simpa using h (w.map e) hcw
    · intro h u hu
      obtain ⟨w, rfl, hw⟩ := exists_map_of_coeff_freeAlgebraCongr_ne_zero e hu
      simpa using h w hw
  let eHomog : homogSubmodule R n ≃ₗ[K] homogSubmodule (R.map φ) n :=
    { toFun := fun r => ⟨eR r.1, (hmem_iff r.1).mpr r.2⟩
      map_add' := fun r₁ r₂ => by apply Subtype.ext; exact map_add eR r₁.1 r₂.1
      map_smul' := fun c r => by apply Subtype.ext; exact map_smul eR c r.1
      invFun := fun y => ⟨eR.symm y.1, (hmem_iff (eR.symm y.1)).mp (by simp)⟩
      left_inv := fun r => by apply Subtype.ext; exact eR.symm_apply_apply r.1
      right_inv := fun y => by apply Subtype.ext; exact eR.apply_symm_apply y.1 }
  exact eHomog.finrank_eq.symm

lemma hilbertSeries_eq_of_subalgebra_eq {K A : Type*} [Field K]
    {R₁ R₂ : Subalgebra K (FreeAlgebra K A)} (h : R₁ = R₂) :
    hilbertSeries R₁ = hilbertSeries R₂ := by
  subst h; rfl

lemma powerSeries_eq_poly_of_finite_support (F : PowerSeries ℚ) (N : ℕ)
    (hN : ∀ d : ℕ, N ≤ d → PowerSeries.coeff d F = 0) :
    ∃ P : Polynomial ℚ, (P : PowerSeries ℚ) = F := by
  let P : Polynomial ℚ := ∑ i ∈ Finset.range N, Polynomial.C (PowerSeries.coeff i F) * Polynomial.X ^ i
  refine ⟨P, ?_⟩
  apply PowerSeries.ext
  intro d
  rw [Polynomial.coeff_coe]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d < N
  · rw [Finset.sum_eq_single d]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
  · have hge : N ≤ d := Nat.le_of_not_lt hd
    rw [hN d hge, Finset.sum_eq_zero]
    intro i hi
    have hi_lt : i < N := Finset.mem_range.mp hi
    rw [ite_eq_right (by omega)]

lemma nat_clog_two_bounds {T : ℕ} (hT : 1 ≤ T) :
    2 ^ (Nat.clog 2 T) < 2 * T ∧ T ≤ 2 ^ (Nat.clog 2 T) := by
  refine ⟨?_, Nat.le_pow_clog (by decide : 1 < 2) T⟩
  cases hclog : Nat.clog 2 T with
  | zero =>
    have hle : T ≤ 1 := by
      have := Nat.le_pow_clog (by decide : 1 < 2) T
      rw [hclog, pow_zero] at this
      exact this
    omega
  | succ k =>
    have h1T : 1 < T := by
      by_contra hle
      have hT1 : T = 1 := by omega
      subst hT1
      simp at hclog
    have hlt : 2 ^ k < T := by
      have h1 := Nat.pow_pred_clog_lt_self 2 h1T
      rw [hclog] at h1
      exact h1
    rw [pow_succ']
    omega

lemma nat_clog_two_unique {T k : ℕ} (hT : 1 ≤ T) :
    (2 ^ k < 2 * T ∧ T ≤ 2 ^ k) ↔ k = Nat.clog 2 T := by
  constructor
  · rintro ⟨hk_lt, hT_le⟩
    obtain ⟨hc_lt, hT_le'⟩ := nat_clog_two_bounds hT
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (k + 1) ≤ 2 ^ (Nat.clog 2 T) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hlt
      rw [pow_succ'] at hpow
      omega
    · have hpow : 2 ^ (Nat.clog 2 T + 1) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hgt
      rw [pow_succ'] at hpow
      omega
  · rintro rfl
    exact nat_clog_two_bounds hT

lemma rePred_image_pair_of_inj {α : Type} [Primcodable α] [DecidableEq α]
    {f : ℕ → α} (hf : Computable f) (hinj : Function.Injective f)
    {Q : ℕ → ℕ → Prop} (hQ : REPred (fun p : ℕ × ℕ => Q p.1 p.2)) :
    REPred (fun q : α × ℕ => ∃ m : ℕ, q.1 = f m ∧ Q m q.2) := by
  let p : α → ℕ →. Bool := fun x m => Part.some (decide (x = f m))
  let findIdx : α →. ℕ := fun x => Nat.rfind (p x)
  have hpeq : Primrec (fun q : α × α => decide (q.1 = q.2)) := by
    rcases Primrec.eq (α := α) with ⟨d, hd⟩
    exact hd.of_eq fun q => congrArg (@decide (q.1 = q.2)) (Subsingleton.elim _ _)
  have hfind : Partrec findIdx := by
    refine Partrec.rfind ?_
    exact (hpeq.to_comp.comp (Computable.pair Computable.fst (hf.comp Computable.snd))).to₂
  let g : α × ℕ →. Unit := fun q =>
    (findIdx q.1).bind (fun m => Part.assert (Q m q.2) fun _ => Part.some ())
  have hg : Partrec g :=
    Partrec.bind (hfind.comp Computable.fst)
      (hQ.comp (Computable.pair Computable.snd (Computable.snd.comp Computable.fst)))
  refine hg.dom_re.of_eq fun ⟨x, n⟩ => ?_
  simp only [g, Part.dom_iff_mem, Part.mem_bind_iff, findIdx, Part.mem_some_iff,
    Part.mem_assert_iff]
  constructor
  · rintro ⟨_, m, hm_find, hQmn, _⟩
    rw [Nat.mem_rfind] at hm_find
    simp only [p, Part.mem_some_iff] at hm_find
    exact ⟨m, of_decide_eq_true hm_find.1.symm, hQmn⟩
  · rintro ⟨m, hm_eq, hQmn⟩
    have hdom : (Nat.rfind (p x)).Dom := by
      rw [Nat.rfind_dom]
      exact ⟨m, by simp [p, hm_eq], by intro k _; exact trivial⟩
    obtain ⟨m₁, hm₁⟩ := Part.dom_iff_mem.mp hdom
    have hm₁_mem : x = f m₁ ∧ ∀ k < m₁, x ≠ f k := by
      rw [Nat.mem_rfind] at hm₁
      simpa [p] using hm₁
    have hm_eq_id : m₁ = m := hinj (hm₁_mem.1.symm.trans hm_eq)
    exact ⟨(), m₁, hm₁, hm_eq_id ▸ hQmn, by simp⟩

/-- Count the leading block of `none`s after the initial `Option.some` prefix. -/
def countTailNones {Digit : Type} : List (Option Digit) → ℕ
  | [] => 0
  | some _ :: rest => countTailNones rest
  | none :: rest => (rest.takeWhile (·.isNone)).length + 1

lemma countTailNones_clockInputWord {Digit : Type} (w_e : List Digit) (n : ℕ) :
    countTailNones (clockInputWord w_e n) = n + 1 := by
  induction w_e with
  | nil =>
    simp only [clockInputWord, List.map_nil, List.nil_append, List.replicate_succ, countTailNones]
    have htw : (List.replicate n (none : Option Digit)).takeWhile (·.isNone) =
        List.replicate n none := by
      induction n with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih]
    rw [htw, List.length_replicate]
  | cons d ds ih =>
    simpa [clockInputWord, countTailNones] using ih

lemma primrec_countTailNones {Digit : Type} [Primcodable Digit] :
    Primrec (countTailNones (Digit := Digit)) := by
  let stepPair : List (Option Digit) → Option Digit × (ℕ × ℕ) → ℕ × ℕ := fun _ s =>
    Option.elim s.1 (s.2.1 + 1, s.2.1 + 1) (fun _ => (0, s.2.2))
  have hstepPair : Primrec₂ stepPair := by
    change Primrec (fun p : List (Option Digit) × (Option Digit × (ℕ × ℕ)) =>
      Option.elim p.2.1 (p.2.2.1 + 1, p.2.2.1 + 1) (fun _ => (0, p.2.2.2)))
    have hnone : Primrec (fun p : List (Option Digit) × (Option Digit × (ℕ × ℕ)) =>
        (p.2.2.1 + 1, p.2.2.1 + 1)) :=
      Primrec.pair
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have hsome : Primrec₂ (fun (p : List (Option Digit) × (Option Digit × (ℕ × ℕ))) (_ : Digit) =>
        (0, p.2.2.2)) :=
      Primrec.pair (Primrec.const 0)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    exact (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) hnone hsome).of_eq fun p => by
      cases p.2.1 <;> rfl
  have hpair_prim : Primrec (fun l : List (Option Digit) =>
      l.foldr (fun x acc => stepPair l (x, acc)) (0, 0)) :=
    Primrec.list_foldr (Primrec.id : Primrec (fun l : List (Option Digit) => l))
      (Primrec.const (0, 0)) hstepPair
  refine (Primrec.snd.comp hpair_prim).of_eq fun l => ?_
  have hspec : ∀ l₀ l' : List (Option Digit),
      l'.foldr (fun x acc => stepPair l₀ (x, acc)) (0, 0) =
        ((l'.takeWhile (·.isNone)).length, countTailNones l') := by
    intro l₀ l'
    induction l' with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, ih, stepPair]
      cases x with
      | none => simp [countTailNones]
      | some d => simp [countTailNones]
  exact congrArg Prod.snd (hspec l l)

lemma fourRuleSystem_not_isFree (K : Type*) [Field K] {r : ℕ} (hr : 0 < r) :
    ¬ IsFreeAlgSubalgebra.{_, _, 0} (fourRuleSystem K r).subalgebra := by
  rw [weighted_rewrite_criterion hr (fourRuleSystem K r)
    (fourRuleSystem_outdegLeOne K r) (fourRuleSystem_oneCellAcyclic K r)]
  intro h
  have hdet := h fourRuleCoreEdges (fourRuleCoreEdges_isCoreCycle K r).1
  have hprod : (fourRuleSystem K r).cycleProduct (fourRuleCoreEdges.map fun e => e.2.1) = 1 :=
    cycleProduct_eq_one_of_weight_eq_one (fourRuleSystem K r) (fun _ => rfl) _
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [hprod, sub_self, Matrix.det_zero] at hdet
  exact hdet rfl

lemma fourRuleSystem_isFP (K : Type*) [Field K] {r : ℕ} (hr : 0 < r) :
    IsFinitelyPresentedAlg K (fourRuleSystem K r).subalgebra := by
  rw [weighted_fp_iff_finite_nonzero_cycles hr (fourRuleSystem K r)
    (fourRuleSystem_outdegLeOne K r)]
  have hsub : { c : List (List (Fin 2) × Fin 4 × List (Fin 2)) |
      (fourRuleSystem K r).IsCoreCycle c ∧
      (1 - (fourRuleSystem K r).cycleProduct (c.map fun e => e.2.1)).det = 0 } ⊆
      (Finset.range 4).image (fun k => fourRuleCoreEdges.rotate k) := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := (fourRuleSystem_coreCycles K r).1 c hc.1
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  exact ((Finset.range 4).image (fun k => fourRuleCoreEdges.rotate k)).finite_toSet.subset hsub

end PowerOfTwoHelpers

/-! ### 2. Power-of-Two Capacity + Strict Clock Majority Verifier -/

section Pow2Verifier

structure Pow2Cell (Digit Γ : Type) : Type where
  label : ClockLabel Digit
  work : Γ
  hasHead : Bool
  clock : Bool
  active : Bool
  matched : Bool
  deriving DecidableEq

def pow2CellEquiv {Digit Γ : Type} :
    Pow2Cell Digit Γ ≃ ClockLabel Digit × Γ × Bool × Bool × Bool × Bool where
  toFun c := (c.label, c.work, c.hasHead, c.clock, c.active, c.matched)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl

instance instFintypePow2Cell {Digit Γ : Type} [Fintype Digit] [Fintype Γ] :
    Fintype (Pow2Cell Digit Γ) :=
  Fintype.ofEquiv _ pow2CellEquiv.symm

inductive Pow2Alph (Digit Γ : Type) : Type where
  | L
  | R
  | cell (c : Pow2Cell Digit Γ)
  deriving DecidableEq

def pow2AlphEquiv {Digit Γ : Type} :
    Pow2Alph Digit Γ ≃ Unit ⊕ Unit ⊕ Pow2Cell Digit Γ where
  toFun
    | .L => Sum.inl ()
    | .R => Sum.inr (Sum.inl ())
    | .cell c => Sum.inr (Sum.inr c)
  invFun
    | Sum.inl () => .L
    | Sum.inr (Sum.inl ()) => .R
    | Sum.inr (Sum.inr c) => .cell c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance instFintypePow2Alph {Digit Γ : Type} [Fintype Digit] [Fintype Γ] :
    Fintype (Pow2Alph Digit Γ) :=
  Fintype.ofEquiv _ pow2AlphEquiv.symm

inductive Pow2Parity : Type where
  | p0
  | p1
  | pEven
  | pOdd
  deriving DecidableEq

def pow2ParityEquiv : Pow2Parity ≃ Fin 4 where
  toFun
    | .p0 => 0
    | .p1 => 1
    | .pEven => 2
    | .pOdd => 3
  invFun
    | 0 => .p0
    | 1 => .p1
    | 2 => .pEven
    | 3 => .pOdd
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintypePow2Parity : Fintype Pow2Parity :=
  Fintype.ofEquiv _ pow2ParityEquiv.symm

inductive Pow2State (Q : Type) (k : ℕ) : Type where
  | start
  | valIdx (i : Fin (k + 2))
  | valTally
  | valPad
  | valRewind
  | pow2Scan (p : Pow2Parity)
  | pow2Rewind
  | pow2DoneRewind
  | clockSeek (q : Q)
  | clockRewind (q : Q)
  | headSeek (q : Q) (isZero : Bool)
  | placeHeadRight (q' : Q)
  | placeHeadLeft (q' : Q)
  | simRewind (q : Q)
  | majFindZero
  | majRewindForOne
  | majFindOne
  | majRewindLoop
  | majRewindFinal
  | majCheckLeftover
  | majSuccessRewind
  | resetScan (isFirst : Bool)
  | resetRewind
  deriving DecidableEq

def pow2StateEquiv {Q : Type} {k : ℕ} :
    Pow2State Q k ≃
      Fin 14 ⊕ Fin (k + 2) ⊕ Pow2Parity ⊕ Bool ⊕ (Fin 5 × Q) ⊕ (Q × Bool) where
  toFun
    | .start => Sum.inl 0
    | .valTally => Sum.inl 1
    | .valPad => Sum.inl 2
    | .valRewind => Sum.inl 3
    | .pow2Rewind => Sum.inl 4
    | .pow2DoneRewind => Sum.inl 5
    | .majFindZero => Sum.inl 6
    | .majRewindForOne => Sum.inl 7
    | .majFindOne => Sum.inl 8
    | .majRewindLoop => Sum.inl 9
    | .majRewindFinal => Sum.inl 10
    | .majCheckLeftover => Sum.inl 11
    | .majSuccessRewind => Sum.inl 12
    | .resetRewind => Sum.inl 13
    | .valIdx i => Sum.inr (Sum.inl i)
    | .pow2Scan p => Sum.inr (Sum.inr (Sum.inl p))
    | .resetScan b => Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))
    | .clockSeek q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, q)))))
    | .clockRewind q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, q)))))
    | .placeHeadRight q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, q)))))
    | .placeHeadLeft q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, q)))))
    | .simRewind q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (4, q)))))
    | .headSeek q b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, b)))))
  invFun
    | Sum.inl 0 => .start
    | Sum.inl 1 => .valTally
    | Sum.inl 2 => .valPad
    | Sum.inl 3 => .valRewind
    | Sum.inl 4 => .pow2Rewind
    | Sum.inl 5 => .pow2DoneRewind
    | Sum.inl 6 => .majFindZero
    | Sum.inl 7 => .majRewindForOne
    | Sum.inl 8 => .majFindOne
    | Sum.inl 9 => .majRewindLoop
    | Sum.inl 10 => .majRewindFinal
    | Sum.inl 11 => .majCheckLeftover
    | Sum.inl 12 => .majSuccessRewind
    | Sum.inl 13 => .resetRewind
    | Sum.inr (Sum.inl i) => .valIdx i
    | Sum.inr (Sum.inr (Sum.inl p)) => .pow2Scan p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) => .resetScan b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, q))))) => .clockSeek q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, q))))) => .clockRewind q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, q))))) => .placeHeadRight q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, q))))) => .placeHeadLeft q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (4, q))))) => .simRewind q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q, b))))) => .headSeek q b
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with u | i | p | b | ⟨j, q⟩ | ⟨q, b⟩
    · fin_cases u <;> rfl
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
    · rfl

instance instFintypePow2State {Q : Type} [Fintype Q] {k : ℕ} : Fintype (Pow2State Q k) :=
  Fintype.ofEquiv _ pow2StateEquiv.symm

def pow2Step {Digit : Type} [DecidableEq Digit] (M : OneSidedTM (Option Digit))
    {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    (q : Pow2State M.State k) (a : Pow2Alph Digit M.Γ) :
    Option (Pow2State M.State k × Pow2Alph Digit M.Γ × TMDir) :=
  match q, a with
  | .start, .L => some (.valIdx ⟨0, by omega⟩, .L, .right)
  | .valIdx i, .cell c =>
    if c.work = c.label.initWork M ∧ c.hasHead = decide (i.1 = 0) ∧
        c.clock = false ∧ c.active = true ∧ c.matched = false then
      match exactTarget with
      | none =>
        match c.label with
        | .indexDigit _ => some (.valIdx ⟨1, by omega⟩, .cell c, .right)
        | .sepHash => some (.valTally, .cell c, .right)
        | _ => none
      | some ⟨target, hlen⟩ =>
        if h : i.1 < k then
          match c.label with
          | .indexDigit d =>
            if d = target[i.1]'(by omega) then
              some (.valIdx ⟨i.1 + 1, by omega⟩, .cell c, .right)
            else none
          | _ => none
        else
          match c.label with
          | .sepHash => some (.valTally, .cell c, .right)
          | _ => none
    else none
  | .valTally, .cell c =>
    if c.work = c.label.initWork M ∧ c.hasHead = false ∧
        c.clock = false ∧ c.active = true ∧ c.matched = false then
      match c.label with
      | .tally1 => some (.valTally, .cell c, .right)
      | .bang => some (.valPad, .cell c, .right)
      | _ => none
    else none
  | .valPad, .cell c =>
    if c.work = c.label.initWork M ∧ c.hasHead = false ∧
        c.clock = false ∧ c.active = true ∧ c.matched = false ∧ c.label = .pad then
      some (.valPad, .cell c, .right)
    else none
  | .valPad, .R => some (.valRewind, .R, .left)
  | .valRewind, .cell c => some (.valRewind, .cell c, .left)
  | .valRewind, .L => some (.pow2Scan .p0, .L, .right)
  | .pow2Scan p, .cell c =>
    if c.active = false then
      some (.pow2Scan p, .cell c, .right)
    else
      match p with
      | .p0 => some (.pow2Scan .p1, .cell c, .right)
      | .p1 => some (.pow2Scan .pEven, .cell { c with active := false }, .right)
      | .pEven => some (.pow2Scan .pOdd, .cell c, .right)
      | .pOdd => some (.pow2Scan .pEven, .cell { c with active := false }, .right)
  | .pow2Scan p, .R =>
    match p with
    | .p1 => some (.pow2DoneRewind, .R, .left)
    | .pEven => some (.pow2Rewind, .R, .left)
    | .p0 | .pOdd => none
  | .pow2Rewind, .cell c => some (.pow2Rewind, .cell c, .left)
  | .pow2Rewind, .L => some (.pow2Scan .p0, .L, .right)
  | .pow2DoneRewind, .cell c => some (.pow2DoneRewind, .cell c, .left)
  | .pow2DoneRewind, .L =>
    some (if M.start = M.accept then .majFindZero else .clockSeek M.start, .L, .right)
  | .clockSeek q₀, .cell c =>
    if c.clock = false then
      some (.clockRewind q₀, .cell { c with clock := true }, .left)
    else
      some (.clockSeek q₀, .cell c, .right)
  | .clockRewind q₀, .cell c => some (.clockRewind q₀, .cell c, .left)
  | .clockRewind q₀, .L => some (.headSeek q₀ true, .L, .right)
  | .headSeek q₀ isZero, .cell c =>
    if c.hasHead = false then
      some (.headSeek q₀ false, .cell c, .right)
    else
      match M.step q₀ isZero c.work with
      | none => none
      | some (q', a', .stay) =>
        some (.simRewind q', .cell { c with work := a', hasHead := true }, .left)
      | some (q', a', .right) =>
        some (.placeHeadRight q', .cell { c with work := a', hasHead := false }, .right)
      | some (q', a', .left) =>
        if isZero then none
        else some (.placeHeadLeft q', .cell { c with work := a', hasHead := false }, .left)
  | .placeHeadRight q', .cell c =>
    some (.simRewind q', .cell { c with hasHead := true }, .left)
  | .placeHeadLeft q', .cell c =>
    some (.simRewind q', .cell { c with hasHead := true }, .left)
  | .simRewind q₀, .cell c => some (.simRewind q₀, .cell c, .left)
  | .simRewind q₀, .L =>
    some (if q₀ = M.accept then .majFindZero else .clockSeek q₀, .L, .right)
  | .majFindZero, .cell c =>
    if c.clock = false ∧ c.matched = false then
      some (.majRewindForOne, .cell { c with matched := true }, .left)
    else
      some (.majFindZero, .cell c, .right)
  | .majFindZero, .R => some (.majRewindFinal, .R, .left)
  | .majRewindForOne, .cell c => some (.majRewindForOne, .cell c, .left)
  | .majRewindForOne, .L => some (.majFindOne, .L, .right)
  | .majFindOne, .cell c =>
    if c.clock = true ∧ c.matched = false then
      some (.majRewindLoop, .cell { c with matched := true }, .left)
    else
      some (.majFindOne, .cell c, .right)
  | .majRewindLoop, .cell c => some (.majRewindLoop, .cell c, .left)
  | .majRewindLoop, .L => some (.majFindZero, .L, .right)
  | .majRewindFinal, .cell c => some (.majRewindFinal, .cell c, .left)
  | .majRewindFinal, .L => some (.majCheckLeftover, .L, .right)
  | .majCheckLeftover, .cell c =>
    if c.clock = true ∧ c.matched = false then
      some (.majSuccessRewind, .cell c, .left)
    else
      some (.majCheckLeftover, .cell c, .right)
  | .majSuccessRewind, .cell c => some (.majSuccessRewind, .cell c, .left)
  | .majSuccessRewind, .L => some (.resetScan true, .L, .right)
  | .resetScan isFirst, .cell c =>
    some (.resetScan false,
      .cell ⟨c.label, c.label.initWork M, isFirst, false, true, false⟩, .right)
  | .resetScan _, .R => some (.resetRewind, .R, .left)
  | .resetRewind, .cell c => some (.resetRewind, .cell c, .left)
  | .resetRewind, .L => some (.start, .L, .stay)
  | _, _ => none

def pow2Weight {Digit Q Γ : Type} {k : ℕ} {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K)
    (closeWeight : Matrix (Fin r) (Fin r) K)
    (q : Pow2State Q k) (a : Pow2Alph Digit Γ) : Matrix (Fin r) (Fin r) K :=
  match q, a with
  | .valIdx _, .cell c =>
    match c.label with
    | .indexDigit d => idxWeight d
    | _ => 1
  | .resetRewind, .L => closeWeight
  | _, _ => 1

def pow2Verifier {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit))
    {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K)
    (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K)
    (h_close_inv : IsUnit closeWeight.det) :
    FiniteTapeMachine (Pow2Alph Digit M.Γ) (Pow2State M.State k) K r where
  step := pow2Step M exactTarget
  weight := pow2Weight idxWeight closeWeight
  weight_inv q a := by
    cases q <;> cases a <;> simp [pow2Weight]
    · rename_i i c
      cases c.label with
      | indexDigit d => simpa using h_idx_inv d
      | sepHash | tally1 | bang | pad => simp
    · simpa using h_close_inv

private lemma pow2Verifier_stepCfg_cons {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u : List (Pow2Alph Digit M.Γ)) (q : Pow2State M.State k) (β : Pow2Alph Digit M.Γ)
    (v : List (Pow2Alph Digit M.Γ)) :
    (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).stepCfg ⟨u, q, β :: v⟩ =
      match pow2Step M exactTarget q β with
      | none => none
      | some (q', β', .left) =>
        if h : u = [] then none else some ⟨u.dropLast, q', u.getLast h :: β' :: v⟩
      | some (q', β', .right) => some ⟨u ++ [β'], q', v⟩
      | some (q', β', .stay) => some ⟨u, q', β' :: v⟩ := by
  simp only [pow2Verifier, FiniteTapeMachine.stepCfg]
  cases hs : pow2Step M exactTarget q β with
  | none => rfl
  | some val => rcases val with ⟨q', β', dir⟩; cases dir <;> rfl

lemma pow2Verifier_outdegLeOne {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS.outdegLeOne :=
  (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS_outdegLeOne

private lemma pow2Step_stay_eq {Digit : Type} [DecidableEq Digit] (M : OneSidedTM (Option Digit))
    {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {q q' : Pow2State M.State k} {a a' : Pow2Alph Digit M.Γ}
    (h : pow2Step M exactTarget q a = some (q', a', .stay)) :
    q = .resetRewind ∧ a = .L ∧ q' = .start ∧ a' = .L := by
  cases q <;> cases a <;> simp only [pow2Step] at h
  all_goals try (cases h; done)
  · rename_i i c
    by_cases hc : c.work = c.label.initWork M ∧ c.hasHead = decide (i.1 = 0) ∧
        c.clock = false ∧ c.active = true ∧ c.matched = false
    · rw [ite_eq_left hc] at h
      rcases c with ⟨lbl, wk, hh, ck, act, mat⟩
      cases exactTarget with
      | none =>
        cases lbl <;> simp only at h <;> cases h
      | some val =>
        rcases val with ⟨target, hlen⟩
        dsimp only at h
        by_cases hi : i.1 < k
        · rw [dite_eq_left hi] at h
          cases lbl with
          | indexDigit d =>
            dsimp only at h
            by_cases hd : d = target[i.1]'(by omega)
            · rw [ite_eq_left hd] at h; cases h
            · rw [ite_eq_right hd] at h; cases h
          | _ => simp only at h; cases h
        · rw [dite_eq_right hi] at h
          cases lbl <;> simp only at h <;> cases h
    · rw [ite_eq_right hc] at h; cases h
  · rename_i c
    by_cases hc : c.work = c.label.initWork M ∧ c.hasHead = false ∧
        c.clock = false ∧ c.active = true ∧ c.matched = false
    · rw [ite_eq_left hc] at h
      rcases c with ⟨lbl, wk, hh, ck, act, mat⟩
      cases lbl <;> simp only at h <;> cases h
    · rw [ite_eq_right hc] at h; cases h
  · rename_i c
    by_cases hc : c.work = c.label.initWork M ∧ c.hasHead = false ∧
        c.clock = false ∧ c.active = true ∧ c.matched = false ∧ c.label = .pad
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; cases h
  · rename_i p
    cases p <;> cases h
  · rename_i p c
    by_cases ha : c.active = false
    · rw [ite_eq_left ha] at h; cases h
    · rw [ite_eq_right ha] at h; cases p <;> cases h
  · rename_i q₀ c
    by_cases hc : c.clock = false <;>
      (try rw [ite_eq_left hc] at h) <;> (try rw [ite_eq_right hc] at h) <;> cases h
  · rename_i q₀ isZero c
    by_cases hh : c.hasHead = false
    · rw [ite_eq_left hh] at h; cases h
    · rw [ite_eq_right hh] at h
      cases hs : M.step q₀ isZero c.work with
      | none => rw [hs] at h; cases h
      | some val =>
        rcases val with ⟨q₁, a₁, dir⟩
        rw [hs] at h
        cases dir with
        | left =>
          dsimp only at h
          by_cases hiz : isZero = true
          · rw [ite_eq_left hiz] at h; cases h
          · rw [ite_eq_right hiz] at h; cases h
        | right => cases h
        | stay => cases h
  · rename_i c
    by_cases hc : c.clock = false ∧ c.matched = false
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; cases h
  · rename_i c
    by_cases hc : c.clock = true ∧ c.matched = false
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; cases h
  · rename_i c
    by_cases hc : c.clock = true ∧ c.matched = false
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

lemma pow2Verifier_oneCellAcyclic {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS.OneCellAcyclic := by
  apply (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS_oneCellAcyclic_of_no_stay_cycle
  rintro ⟨cs, hne, hchain⟩
  have hmem := List.forall_iff_forall_mem.mp hchain
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hzip0 : 0 < (cs.zip (cs.tail ++ [cs.head hne])).length := by
    rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
  have hz0 := hmem _ (List.getElem_mem hzip0)
  rw [List.getElem_zip] at hz0
  rcases hz0 with ⟨q₁, β₁, hstay₀, heq₀⟩
  change pow2Step M exactTarget (cs[0]).1 (cs[0]).2 = some (q₁, β₁, .stay) at hstay₀
  rcases pow2Step_stay_eq M exactTarget hstay₀ with ⟨hq₀, hβ₀, hq₁, hβ₁⟩
  rw [hq₁, hβ₁] at heq₀
  have hnext : cs[1 % cs.length]'(Nat.mod_lt _ hpos) = (.start, .L) := by
    by_cases h1 : 1 < cs.length
    · have h0tail : (cs.tail ++ [cs.head hne])[0]'(by rw [List.length_append, List.length_tail, List.length_singleton]; omega) = cs[1] := by
        rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail]
      rw [h0tail] at heq₀
      simp only [Nat.mod_eq_of_lt h1]
      exact heq₀
    · have hlen1 : cs.length = 1 := by omega
      have h0tail : (cs.tail ++ [cs.head hne])[0]'(by rw [List.length_append, List.length_tail, List.length_singleton]; omega) = cs[0] := by
        have htnil : cs.tail = [] := by rw [← List.length_eq_zero_iff, List.length_tail, hlen1]
        simp [htnil, List.head_eq_getElem]
      rw [h0tail] at heq₀
      simp only [hlen1, Nat.mod_self]
      exact heq₀
  have h1_zip : 1 % cs.length < (cs.zip (cs.tail ++ [cs.head hne])).length := by
    rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]
    have hlt := Nat.mod_lt 1 hpos
    omega
  have hz1 := hmem _ (List.getElem_mem h1_zip)
  rw [List.getElem_zip] at hz1
  rcases hz1 with ⟨q₂, β₂, hstay₁, _⟩
  change pow2Step M exactTarget (cs[1 % cs.length]'(Nat.mod_lt _ hpos)).1
    (cs[1 % cs.length]'(Nat.mod_lt _ hpos)).2 = some (q₂, β₂, .stay) at hstay₁
  rw [hnext] at hstay₁
  have hcontra := pow2Step_stay_eq M exactTarget hstay₁
  cases hcontra.1

def pow2CanonInitCells {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p : ℕ) : List (Pow2Cell Digit M.Γ) :=
  (canonClockLabels w_e n p).mapIdx fun i lbl =>
    ⟨lbl, lbl.initWork M, decide (i = 0), false, true, false⟩

lemma pow2CanonInitCells_length {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p : ℕ) :
    (pow2CanonInitCells M w_e n p).length = w_e.length + n + 2 + p := by
  simp [pow2CanonInitCells, canonClockLabels_length]

lemma pow2CanonInitCells_getElem {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p i : ℕ) (hi : i < (canonClockLabels w_e n p).length) :
    (pow2CanonInitCells M w_e n p)[i]'(by simpa [pow2CanonInitCells] using hi) =
      ⟨(canonClockLabels w_e n p)[i]'hi,
       ((canonClockLabels w_e n p)[i]'hi).initWork M,
       decide (i = 0), false, true, false⟩ := by
  simp [pow2CanonInitCells]

end Pow2Verifier

/-! ### 3. Monotonicity and Mandatory Closing Edge -/

section Pow2Monotonicity

private def pow2IsResetState {Q : Type} {k : ℕ} : Pow2State Q k → Bool
  | .resetScan _ => true
  | .resetRewind => true
  | _ => false

private def pow2ClearedInPass {Q : Type} {k : ℕ} : Pow2State Q k → Bool
  | .pow2Scan .pEven => true
  | .pow2Scan .pOdd => true
  | .pow2Rewind => true
  | _ => false

private def pow2ActiveFalseCount {Digit Γ Q : Type} {k : ℕ}
    (c : FTMCfg (Pow2Alph Digit Γ) (Pow2State Q k)) : ℕ :=
  c.tape.countP fun a => match a with | .cell x => !x.active | _ => false

private def pow2ClockTrueCount {Digit Γ Q : Type} {k : ℕ}
    (c : FTMCfg (Pow2Alph Digit Γ) (Pow2State Q k)) : ℕ :=
  c.tape.countP fun a => match a with | .cell x => x.clock | _ => false

private def pow2MatchedCount {Digit Γ Q : Type} {k : ℕ}
    (c : FTMCfg (Pow2Alph Digit Γ) (Pow2State Q k)) : ℕ :=
  c.tape.countP fun a => match a with | .cell x => x.matched | _ => false

private def pow2ActiveProg {Digit Γ Q : Type} {k : ℕ}
    (c : FTMCfg (Pow2Alph Digit Γ) (Pow2State Q k)) : ℕ :=
  2 * pow2ActiveFalseCount c + (if pow2ClearedInPass c.state then 0 else 1)

private def pow2Rank {Digit Γ Q : Type} {k : ℕ} (N : ℕ)
    (c : FTMCfg (Pow2Alph Digit Γ) (Pow2State Q k)) : ℕ × ℕ × ℕ × ℕ :=
  match c.state with
  | .start => (0, 0, 0, 0)
  | .valIdx _ => (0, 1, c.left.length, 0)
  | .valTally => (0, 2, c.left.length, 0)
  | .valPad => (0, 3, c.left.length, 0)
  | .valRewind => (0, 4, N + 2 - c.left.length, 0)
  | .pow2Scan _ => (1, pow2ActiveProg c, 0, c.left.length)
  | .pow2Rewind => (1, pow2ActiveProg c, 1, N + 2 - c.left.length)
  | .pow2DoneRewind => (1, pow2ActiveProg c, 2, N + 2 - c.left.length)
  | .clockRewind _ => (2, pow2ClockTrueCount c, 0, N + 2 - c.left.length)
  | .headSeek _ _ => (2, pow2ClockTrueCount c, 1, c.left.length)
  | .placeHeadRight _ | .placeHeadLeft _ => (2, pow2ClockTrueCount c, 2, 0)
  | .simRewind _ => (2, pow2ClockTrueCount c, 3, N + 2 - c.left.length)
  | .clockSeek _ => (2, pow2ClockTrueCount c, 4, c.left.length)
  | .majRewindLoop => (3, pow2MatchedCount c, 0, N + 2 - c.left.length)
  | .majFindZero => (3, pow2MatchedCount c, 1, c.left.length)
  | .majRewindForOne => (3, pow2MatchedCount c, 2, N + 2 - c.left.length)
  | .majFindOne => (3, pow2MatchedCount c, 3, c.left.length)
  | .majRewindFinal => (3, pow2MatchedCount c, 4, N + 2 - c.left.length)
  | .majCheckLeftover => (3, pow2MatchedCount c, 5, c.left.length)
  | .majSuccessRewind => (3, pow2MatchedCount c, 6, N + 2 - c.left.length)
  | .resetScan _ => (4, 0, c.left.length, 0)
  | .resetRewind => (4, 1, N + 2 - c.left.length, 0)

private def lex4Lt (a b : ℕ × ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
      (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)))))

private lemma lex4Lt_tuple (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℕ) :
    lex4Lt (a₁, a₂, a₃, a₄) (b₁, b₂, b₃, b₄) ↔
      a₁ < b₁ ∨ (a₁ = b₁ ∧ (a₂ < b₂ ∨ (a₂ = b₂ ∧ (a₃ < b₃ ∨ (a₃ = b₃ ∧ a₄ < b₄))))) :=
  Iff.rfl

private lemma lex4Lt_trans {a b c : ℕ × ℕ × ℕ × ℕ} (hab : lex4Lt a b) (hbc : lex4Lt b c) :
    lex4Lt a c := by
  simp only [lex4Lt] at hab hbc ⊢
  omega

private lemma lex4Lt_ne {a b : ℕ × ℕ × ℕ × ℕ} (h : lex4Lt a b) : a ≠ b := by
  intro heq
  subst heq
  simp only [lex4Lt] at h
  omega

private lemma countP_tape_dropLast {Digit Γ Q : Type} {k : ℕ} (f : Pow2Alph Digit Γ → Bool)
    {u v : List (Pow2Alph Digit Γ)} {q q' : Pow2State Q k}
    {x x' : Pow2Cell Digit Γ} (hu : u ≠ []) :
    (⟨u.dropLast, q', u.getLast hu :: .cell x' :: v⟩ : FTMCfg (Pow2Alph Digit Γ) (Pow2State Q k)).tape.countP f -
      (if f (.cell x') then 1 else 0) =
    (⟨u, q, .cell x :: v⟩ : FTMCfg (Pow2Alph Digit Γ) (Pow2State Q k)).tape.countP f -
      (if f (.cell x) then 1 else 0) := by
  have htape := List.dropLast_append_getLast hu
  dsimp only [FTMCfg.tape]
  conv_rhs => rw [← htape]
  simp only [List.countP_append, List.countP_cons, List.countP_nil]
  omega

private lemma pow2ActiveFalseCount_dropLast_eq {Digit Γ Q : Type} {k : ℕ}
    {u v : List (Pow2Alph Digit Γ)} {q q' : Pow2State Q k}
    {x x' : Pow2Cell Digit Γ} (hx : x'.active = x.active) (hu : u ≠ []) :
    pow2ActiveFalseCount ⟨u.dropLast, q', u.getLast hu :: .cell x' :: v⟩ =
      pow2ActiveFalseCount ⟨u, q, .cell x :: v⟩ := by
  have htape := List.dropLast_append_getLast hu
  dsimp only [pow2ActiveFalseCount, FTMCfg.tape]
  conv_rhs => rw [← htape]
  simp only [List.countP_append, List.countP_cons, List.countP_nil, hx]
  omega

private lemma pow2ActiveFalseCount_append_eq {Digit Γ Q : Type} {k : ℕ}
    {u v : List (Pow2Alph Digit Γ)} {q q' : Pow2State Q k}
    {x x' : Pow2Cell Digit Γ} (hx : x'.active = x.active) :
    pow2ActiveFalseCount ⟨u ++ [.cell x'], q', v⟩ =
      pow2ActiveFalseCount ⟨u, q, .cell x :: v⟩ := by
  simp only [pow2ActiveFalseCount, FTMCfg.tape, List.countP_append, List.countP_cons,
    List.countP_nil, hx]
  omega

private lemma pow2ClockTrueCount_dropLast_eq {Digit Γ Q : Type} {k : ℕ}
    {u v : List (Pow2Alph Digit Γ)} {q q' : Pow2State Q k}
    {x x' : Pow2Cell Digit Γ} (hx : x'.clock = x.clock) (hu : u ≠ []) :
    pow2ClockTrueCount ⟨u.dropLast, q', u.getLast hu :: .cell x' :: v⟩ =
      pow2ClockTrueCount ⟨u, q, .cell x :: v⟩ := by
  have htape := List.dropLast_append_getLast hu
  dsimp only [pow2ClockTrueCount, FTMCfg.tape]
  conv_rhs => rw [← htape]
  simp only [List.countP_append, List.countP_cons, List.countP_nil, hx]
  omega

private lemma pow2ClockTrueCount_append_eq {Digit Γ Q : Type} {k : ℕ}
    {u v : List (Pow2Alph Digit Γ)} {q q' : Pow2State Q k}
    {x x' : Pow2Cell Digit Γ} (hx : x'.clock = x.clock) :
    pow2ClockTrueCount ⟨u ++ [.cell x'], q', v⟩ =
      pow2ClockTrueCount ⟨u, q, .cell x :: v⟩ := by
  simp only [pow2ClockTrueCount, FTMCfg.tape, List.countP_append, List.countP_cons,
    List.countP_nil, hx]
  omega

private lemma pow2MatchedCount_dropLast_eq {Digit Γ Q : Type} {k : ℕ}
    {u v : List (Pow2Alph Digit Γ)} {q q' : Pow2State Q k}
    {x x' : Pow2Cell Digit Γ} (hx : x'.matched = x.matched) (hu : u ≠ []) :
    pow2MatchedCount ⟨u.dropLast, q', u.getLast hu :: .cell x' :: v⟩ =
      pow2MatchedCount ⟨u, q, .cell x :: v⟩ := by
  have htape := List.dropLast_append_getLast hu
  dsimp only [pow2MatchedCount, FTMCfg.tape]
  conv_rhs => rw [← htape]
  simp only [List.countP_append, List.countP_cons, List.countP_nil, hx]
  omega

private lemma pow2MatchedCount_append_eq {Digit Γ Q : Type} {k : ℕ}
    {u v : List (Pow2Alph Digit Γ)} {q q' : Pow2State Q k}
    {x x' : Pow2Cell Digit Γ} (hx : x'.matched = x.matched) :
    pow2MatchedCount ⟨u ++ [.cell x'], q', v⟩ =
      pow2MatchedCount ⟨u, q, .cell x :: v⟩ := by
  simp only [pow2MatchedCount, FTMCfg.tape, List.countP_append, List.countP_cons,
    List.countP_nil, hx]
  omega

private lemma pow2_step_tape_length {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c c' : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)}
    (hs : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c') :
    c'.tape.length = c.tape.length := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at hs
  · rw [pow2Verifier_stepCfg_cons] at hs
    cases hc : pow2Step M exactTarget q β with
    | none => rw [hc] at hs; cases hs
    | some val =>
      rcases val with ⟨q', β', dir⟩
      rw [hc] at hs
      cases dir with
      | right | stay =>
        simp only [Option.some.injEq] at hs; subst c'; simp [FTMCfg.tape]
      | left =>
        by_cases hu : u = []
        · simp [hu] at hs
        · simp only [hu, ↓reduceDIte, Option.some.injEq] at hs; subst c'
          have hup := List.length_pos_of_ne_nil hu
          simp only [FTMCfg.tape, List.length_append, List.length_cons, List.length_dropLast]
          omega

private lemma pow2Rank_lt_of_stepCfg {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (N : ℕ) {c c' : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)}
    (hstep : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c')
    (hlen : c.tape.length = N + 2)
    (hnot_close : ¬ (c.state = .resetRewind ∧ c.right.head? = some .L)) :
    lex4Lt (pow2Rank N c) (pow2Rank N c') := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at hstep
  · have hu_le : u.length ≤ N + 1 := by
      simp only [FTMCfg.tape, List.length_append, List.length_cons] at hlen
      omega
    clear hlen
    rw [pow2Verifier_stepCfg_cons] at hstep
    cases q with
    | start =>
      cases β with
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
      | R | cell _ => simp [pow2Step] at hstep
    | valIdx i =>
      cases β with
      | L | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hc : x.work = x.label.initWork M ∧ x.hasHead = decide (i.1 = 0) ∧
            x.clock = false ∧ x.active = true ∧ x.matched = false
        · rw [ite_eq_left hc] at hstep
          cases exactTarget with
          | none =>
            cases hl : x.label <;> simp only [hl] at hstep <;> cases hstep <;>
              · dsimp only [pow2Rank]; simp only [List.length_append, List.length_singleton]
                rw [lex4Lt_tuple]; omega
          | some val =>
            rcases val with ⟨target, hlen⟩
            dsimp only at hstep
            by_cases hi : i.1 < k
            · rw [dite_eq_left hi] at hstep
              cases hl : x.label <;> simp only [hl] at hstep
              · rename_i d
                by_cases hd : d = target[i.1]'(by omega)
                · rw [ite_eq_left hd] at hstep; cases hstep
                  dsimp only [pow2Rank]; simp only [List.length_append, List.length_singleton]
                  rw [lex4Lt_tuple]; omega
                · rw [ite_eq_right hd] at hstep; cases hstep
              all_goals cases hstep
            · rw [dite_eq_right hi] at hstep
              cases hl : x.label <;> simp only [hl] at hstep <;> cases hstep
              dsimp only [pow2Rank]; simp only [List.length_append, List.length_singleton]
              rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hc] at hstep; cases hstep
    | valTally =>
      cases β with
      | L | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hc : x.work = x.label.initWork M ∧ x.hasHead = false ∧
            x.clock = false ∧ x.active = true ∧ x.matched = false
        · rw [ite_eq_left hc] at hstep
          cases hl : x.label <;> simp only [hl] at hstep <;> cases hstep <;>
            · dsimp only [pow2Rank]; simp only [List.length_append, List.length_singleton]
              rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hc] at hstep; cases hstep
    | valPad =>
      cases β with
      | L => simp [pow2Step] at hstep
      | R =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hc : x.work = x.label.initWork M ∧ x.hasHead = false ∧
            x.clock = false ∧ x.active = true ∧ x.matched = false ∧ x.label = .pad
        · rw [ite_eq_left hc] at hstep; cases hstep
          dsimp only [pow2Rank]; simp only [List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hc] at hstep; cases hstep
    | valRewind =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          dsimp only [pow2Rank]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | pow2Scan p =>
      cases β with
      | L => simp [pow2Step] at hstep
      | R =>
        dsimp only [pow2Step] at hstep
        cases p with
        | p0 | pOdd => cases hstep
        | p1 =>
          by_cases hu : u = []
          · simp [hu] at hstep
          · simp only [hu, ↓reduceDIte, Option.some.injEq] at hstep; subst c'
            have hact : pow2ActiveFalseCount (⟨u.dropLast, .pow2DoneRewind, u.getLast hu :: .R :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
                pow2ActiveFalseCount (⟨u, .pow2Scan .p1, .R :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
              dsimp only [pow2ActiveFalseCount, FTMCfg.tape]
              rw [show u.dropLast ++ u.getLast hu :: .R :: v = (u.dropLast ++ [u.getLast hu]) ++ .R :: v by simp,
                List.dropLast_append_getLast hu]
            simp [pow2Rank, pow2ActiveProg, pow2ClearedInPass, hact, lex4Lt_tuple]
        | pEven =>
          by_cases hu : u = []
          · simp [hu] at hstep
          · simp only [hu, ↓reduceDIte, Option.some.injEq] at hstep; subst c'
            have hact : pow2ActiveFalseCount (⟨u.dropLast, .pow2Rewind, u.getLast hu :: .R :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
                pow2ActiveFalseCount (⟨u, .pow2Scan .pEven, .R :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
              dsimp only [pow2ActiveFalseCount, FTMCfg.tape]
              rw [show u.dropLast ++ u.getLast hu :: .R :: v = (u.dropLast ++ [u.getLast hu]) ++ .R :: v by simp,
                List.dropLast_append_getLast hu]
            simp [pow2Rank, pow2ActiveProg, pow2ClearedInPass, hact, lex4Lt_tuple]
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases ha : x.active = false
        · rw [ite_eq_left ha] at hstep; cases hstep
          have hact := pow2ActiveFalseCount_append_eq (q := (.pow2Scan p : Pow2State M.State k))
            (q' := .pow2Scan p) (u := u) (v := v) (x := x) (x' := x) rfl
          dsimp only [pow2Rank, pow2ActiveProg]
          cases p <;> simp only [pow2ClearedInPass, hact, List.length_append, List.length_singleton] <;>
            · rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right ha] at hstep
          have ha_t : x.active = true := Bool.eq_true_of_not_eq_false ha
          cases p with
          | p0 =>
            cases hstep
            have hact := pow2ActiveFalseCount_append_eq (q := (.pow2Scan .p0 : Pow2State M.State k))
              (q' := .pow2Scan .p1) (u := u) (v := v) (x := x) (x' := x) rfl
            dsimp only [pow2Rank, pow2ActiveProg, pow2ClearedInPass]
            rw [hact]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
            rw [lex4Lt_tuple]; omega
          | p1 =>
            cases hstep
            have hact_lt : pow2ActiveFalseCount (⟨u, .pow2Scan .p1, .cell x :: v⟩ :
                FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) + 1 =
                pow2ActiveFalseCount (⟨u ++ [.cell { x with active := false }], .pow2Scan .pEven, v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
              simp [pow2ActiveFalseCount, FTMCfg.tape, List.countP_append, ha_t]; omega
            dsimp only [pow2Rank, pow2ActiveProg, pow2ClearedInPass]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hact_lt, lex4Lt_tuple]; omega
          | pEven =>
            cases hstep
            have hact := pow2ActiveFalseCount_append_eq (q := (.pow2Scan .pEven : Pow2State M.State k))
              (q' := .pow2Scan .pOdd) (u := u) (v := v) (x := x) (x' := x) rfl
            dsimp only [pow2Rank, pow2ActiveProg, pow2ClearedInPass]
            rw [hact]; simp only [↓reduceIte, List.length_append, List.length_singleton]
            rw [lex4Lt_tuple]; omega
          | pOdd =>
            cases hstep
            have hact_lt : pow2ActiveFalseCount (⟨u, .pow2Scan .pOdd, .cell x :: v⟩ :
                FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) + 1 =
                pow2ActiveFalseCount (⟨u ++ [.cell { x with active := false }], .pow2Scan .pEven, v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
              simp [pow2ActiveFalseCount, FTMCfg.tape, List.countP_append, ha_t]; omega
            dsimp only [pow2Rank, pow2ActiveProg, pow2ClearedInPass]
            simp only [↓reduceIte]
            rw [← hact_lt, lex4Lt_tuple]; omega
    | pow2Rewind =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        have hact : pow2ActiveFalseCount (⟨u ++ [.L], .pow2Scan .p0, v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
            pow2ActiveFalseCount (⟨u, .pow2Rewind, .L :: v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
          simp [pow2ActiveFalseCount, FTMCfg.tape, List.countP_append]
        dsimp only [pow2Rank, pow2ActiveProg, pow2ClearedInPass]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [hact, lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hact := pow2ActiveFalseCount_dropLast_eq (q := (.pow2Rewind : Pow2State M.State k))
            (q' := .pow2Rewind) (v := v) (x := x) (x' := x) rfl hu
          dsimp only [pow2Rank, pow2ActiveProg, pow2ClearedInPass]
          rw [hact]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | pow2DoneRewind =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        by_cases hacc : M.start = M.accept <;>
          · simp only [hacc, ↓reduceIte]; dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hact := pow2ActiveFalseCount_dropLast_eq (q := (.pow2DoneRewind : Pow2State M.State k))
            (q' := .pow2DoneRewind) (v := v) (x := x) (x' := x) rfl hu
          dsimp only [pow2Rank, pow2ActiveProg, pow2ClearedInPass]
          rw [hact]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | clockSeek q₀ =>
      cases β with
      | L | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hc : x.clock = false
        · rw [ite_eq_left hc] at hstep; dsimp only at hstep
          by_cases hu : u = []
          · rw [dite_eq_left hu] at hstep; cases hstep
          · rw [dite_eq_right hu] at hstep; cases hstep
            have htape := List.dropLast_append_getLast hu
            have hck_lt : pow2ClockTrueCount (⟨u, .clockSeek q₀, .cell x :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) <
                pow2ClockTrueCount (⟨u.dropLast, .clockRewind q₀,
                  u.getLast hu :: .cell { x with clock := true } :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
              dsimp only [pow2ClockTrueCount, FTMCfg.tape]
              conv_lhs => rw [← htape]
              simp only [List.countP_append, List.countP_cons, List.countP_nil, hc,
                Bool.false_eq_true, ↓reduceIte]
              omega
            dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hc] at hstep; cases hstep
          have hck := pow2ClockTrueCount_append_eq (q := (.clockSeek q₀ : Pow2State M.State k))
            (q' := .clockSeek q₀) (u := u) (v := v) (x := x) (x' := x) rfl
          dsimp only [pow2Rank]
          rw [hck]; simp only [List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
    | clockRewind q₀ =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        have hck : pow2ClockTrueCount (⟨u ++ [.L], .headSeek q₀ true, v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
            pow2ClockTrueCount (⟨u, .clockRewind q₀, .L :: v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
          simp [pow2ClockTrueCount, FTMCfg.tape, List.countP_append]
        dsimp only [pow2Rank]; rw [hck, lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hck := pow2ClockTrueCount_dropLast_eq (q := (.clockRewind q₀ : Pow2State M.State k))
            (q' := .clockRewind q₀) (v := v) (x := x) (x' := x) rfl hu
          dsimp only [pow2Rank]; rw [hck]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | headSeek q₀ isZero =>
      cases β with
      | L | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hh : x.hasHead = false
        · rw [ite_eq_left hh] at hstep; cases hstep
          have hck := pow2ClockTrueCount_append_eq (q := (.headSeek q₀ isZero : Pow2State M.State k))
            (q' := .headSeek q₀ false) (u := u) (v := v) (x := x) (x' := x) rfl
          dsimp only [pow2Rank]; rw [hck]; simp only [List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hh] at hstep
          cases hm : M.step q₀ isZero x.work with
          | none => rw [hm] at hstep; cases hstep
          | some val =>
            rcases val with ⟨q', a', dir⟩
            rw [hm] at hstep
            cases dir with
            | stay =>
              dsimp only at hstep
              by_cases hu : u = []
              · rw [dite_eq_left hu] at hstep; cases hstep
              · rw [dite_eq_right hu] at hstep; cases hstep
                have hck := pow2ClockTrueCount_dropLast_eq (q := (.headSeek q₀ isZero : Pow2State M.State k))
                  (q' := .simRewind q') (v := v) (x := x) (x' := { x with work := a', hasHead := true })
                  rfl hu
                dsimp only [pow2Rank]; rw [hck, lex4Lt_tuple]; omega
            | right =>
              cases hstep
              have hck := pow2ClockTrueCount_append_eq (q := (.headSeek q₀ isZero : Pow2State M.State k))
                (q' := .placeHeadRight q') (u := u) (v := v) (x := x)
                (x' := { x with work := a', hasHead := false }) rfl
              dsimp only [pow2Rank]; rw [hck, lex4Lt_tuple]; omega
            | left =>
              dsimp only at hstep
              by_cases hz : isZero = true
              · rw [ite_eq_left hz] at hstep; cases hstep
              · rw [ite_eq_right hz] at hstep; dsimp only at hstep
                by_cases hu : u = []
                · rw [dite_eq_left hu] at hstep; cases hstep
                · rw [dite_eq_right hu] at hstep; cases hstep
                  have hck := pow2ClockTrueCount_dropLast_eq (q := (.headSeek q₀ isZero : Pow2State M.State k))
                    (q' := .placeHeadLeft q') (v := v) (x := x)
                    (x' := { x with work := a', hasHead := false }) rfl hu
                  dsimp only [pow2Rank]; rw [hck, lex4Lt_tuple]; omega
    | placeHeadRight q' =>
      cases β with
      | L | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hck := pow2ClockTrueCount_dropLast_eq (q := (.placeHeadRight q' : Pow2State M.State k))
            (q' := .simRewind q') (v := v) (x := x) (x' := { x with hasHead := true }) rfl hu
          dsimp only [pow2Rank]; rw [hck, lex4Lt_tuple]; omega
    | placeHeadLeft q' =>
      cases β with
      | L | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hck := pow2ClockTrueCount_dropLast_eq (q := (.placeHeadLeft q' : Pow2State M.State k))
            (q' := .simRewind q') (v := v) (x := x) (x' := { x with hasHead := true }) rfl hu
          dsimp only [pow2Rank]; rw [hck, lex4Lt_tuple]; omega
    | simRewind q₀ =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        have hck : pow2ClockTrueCount (⟨u ++ [.L],
              if q₀ = M.accept then .majFindZero else .clockSeek q₀, v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
            pow2ClockTrueCount (⟨u, .simRewind q₀, .L :: v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
          simp [pow2ClockTrueCount, FTMCfg.tape, List.countP_append]
        by_cases hacc : q₀ = M.accept
        · simp only [hacc, ↓reduceIte]; dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
        · simp only [hacc, ↓reduceIte] at hck ⊢
          dsimp only [pow2Rank]; rw [hck, lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hck := pow2ClockTrueCount_dropLast_eq (q := (.simRewind q₀ : Pow2State M.State k))
            (q' := .simRewind q₀) (v := v) (x := x) (x' := x) rfl hu
          dsimp only [pow2Rank]; rw [hck]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | majFindZero =>
      cases β with
      | L => simp [pow2Step] at hstep
      | R =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hm : pow2MatchedCount (⟨u.dropLast, .majRewindFinal, u.getLast hu :: .R :: v⟩ :
                FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
              pow2MatchedCount (⟨u, .majFindZero, .R :: v⟩ :
                FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
            have htape := List.dropLast_append_getLast hu
            dsimp only [pow2MatchedCount, FTMCfg.tape]
            conv_rhs => rw [← htape]
            simp only [List.countP_append, List.countP_cons, List.countP_nil]; omega
          dsimp only [pow2Rank]; rw [hm, lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hm : x.clock = false ∧ x.matched = false
        · rw [ite_eq_left hm] at hstep; dsimp only at hstep
          by_cases hu : u = []
          · rw [dite_eq_left hu] at hstep; cases hstep
          · rw [dite_eq_right hu] at hstep; cases hstep
            have htape := List.dropLast_append_getLast hu
            have hm_lt : pow2MatchedCount (⟨u, .majFindZero, .cell x :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) <
                pow2MatchedCount (⟨u.dropLast, .majRewindForOne,
                  u.getLast hu :: .cell { x with matched := true } :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
              dsimp only [pow2MatchedCount, FTMCfg.tape]
              conv_lhs => rw [← htape]
              simp only [List.countP_append, List.countP_cons, List.countP_nil, hm.2,
                Bool.false_eq_true, ↓reduceIte]
              omega
            dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hm] at hstep; cases hstep
          have hm_eq := pow2MatchedCount_append_eq (q := (.majFindZero : Pow2State M.State k)) (q' := .majFindZero)
            (u := u) (v := v) (x := x) (x' := x) rfl
          dsimp only [pow2Rank]; rw [hm_eq]; simp only [List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
    | majRewindForOne =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        have hm_eq : pow2MatchedCount (⟨u ++ [.L], .majFindOne, v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
            pow2MatchedCount (⟨u, .majRewindForOne, .L :: v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
          simp [pow2MatchedCount, FTMCfg.tape, List.countP_append]
        dsimp only [pow2Rank]; rw [hm_eq, lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hm_eq := pow2MatchedCount_dropLast_eq (q := (.majRewindForOne : Pow2State M.State k))
            (q' := .majRewindForOne) (v := v) (x := x) (x' := x) rfl hu
          dsimp only [pow2Rank]; rw [hm_eq]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | majFindOne =>
      cases β with
      | L | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hm : x.clock = true ∧ x.matched = false
        · rw [ite_eq_left hm] at hstep; dsimp only at hstep
          by_cases hu : u = []
          · rw [dite_eq_left hu] at hstep; cases hstep
          · rw [dite_eq_right hu] at hstep; cases hstep
            have htape := List.dropLast_append_getLast hu
            have hm_lt : pow2MatchedCount (⟨u, .majFindOne, .cell x :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) <
                pow2MatchedCount (⟨u.dropLast, .majRewindLoop,
                  u.getLast hu :: .cell { x with matched := true } :: v⟩ :
                  FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
              dsimp only [pow2MatchedCount, FTMCfg.tape]
              conv_lhs => rw [← htape]
              simp only [List.countP_append, List.countP_cons, List.countP_nil, hm.2,
                Bool.false_eq_true, ↓reduceIte]
              omega
            dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
        · rw [ite_eq_right hm] at hstep; cases hstep
          have hm_eq := pow2MatchedCount_append_eq (q := (.majFindOne : Pow2State M.State k)) (q' := .majFindOne)
            (u := u) (v := v) (x := x) (x' := x) rfl
          dsimp only [pow2Rank]; rw [hm_eq]; simp only [List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
    | majRewindLoop =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        have hm_eq : pow2MatchedCount (⟨u ++ [.L], .majFindZero, v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
            pow2MatchedCount (⟨u, .majRewindLoop, .L :: v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
          simp [pow2MatchedCount, FTMCfg.tape, List.countP_append]
        dsimp only [pow2Rank]; rw [hm_eq, lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hm_eq := pow2MatchedCount_dropLast_eq (q := (.majRewindLoop : Pow2State M.State k))
            (q' := .majRewindLoop) (v := v) (x := x) (x' := x) rfl hu
          dsimp only [pow2Rank]; rw [hm_eq]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | majRewindFinal =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        have hm_eq : pow2MatchedCount (⟨u ++ [.L], .majCheckLeftover, v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) =
            pow2MatchedCount (⟨u, .majRewindFinal, .L :: v⟩ :
              FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := by
          simp [pow2MatchedCount, FTMCfg.tape, List.countP_append]
        dsimp only [pow2Rank]; rw [hm_eq, lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hm_eq := pow2MatchedCount_dropLast_eq (q := (.majRewindFinal : Pow2State M.State k))
            (q' := .majRewindFinal) (v := v) (x := x) (x' := x) rfl hu
          dsimp only [pow2Rank]; rw [hm_eq]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | majCheckLeftover =>
      cases β with
      | L | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hm : x.clock = true ∧ x.matched = false
        · rw [ite_eq_left hm] at hstep; dsimp only at hstep
          by_cases hu : u = []
          · rw [dite_eq_left hu] at hstep; cases hstep
          · rw [dite_eq_right hu] at hstep; cases hstep
            have hm_eq := pow2MatchedCount_dropLast_eq (q := (.majCheckLeftover : Pow2State M.State k))
              (q' := .majSuccessRewind) (v := v) (x := x) (x' := x) rfl hu
            dsimp only [pow2Rank]; rw [hm_eq, lex4Lt_tuple]; omega
        · rw [ite_eq_right hm] at hstep; cases hstep
          have hm_eq := pow2MatchedCount_append_eq (q := (.majCheckLeftover : Pow2State M.State k))
            (q' := .majCheckLeftover) (u := u) (v := v) (x := x) (x' := x) rfl
          dsimp only [pow2Rank]; rw [hm_eq]; simp only [List.length_append, List.length_singleton]
          rw [lex4Lt_tuple]; omega
    | majSuccessRewind =>
      cases β with
      | R => simp [pow2Step] at hstep
      | L =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hm_eq := pow2MatchedCount_dropLast_eq (q := (.majSuccessRewind : Pow2State M.State k))
            (q' := .majSuccessRewind) (v := v) (x := x) (x' := x) rfl hu
          dsimp only [pow2Rank]; rw [hm_eq]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega
    | resetScan _ =>
      cases β with
      | L => simp [pow2Step] at hstep
      | cell x =>
        simp only [pow2Step, Option.some.injEq] at hstep; subst c'
        dsimp only [pow2Rank]; simp only [List.length_append, List.length_singleton]
        rw [lex4Lt_tuple]; omega
      | R =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          dsimp only [pow2Rank]; rw [lex4Lt_tuple]; omega
    | resetRewind =>
      cases β with
      | L => exact absurd ⟨rfl, rfl⟩ hnot_close
      | R => simp [pow2Step] at hstep
      | cell x =>
        dsimp only [pow2Step] at hstep
        by_cases hu : u = []
        · rw [dite_eq_left hu] at hstep; cases hstep
        · rw [dite_eq_right hu] at hstep; cases hstep
          have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
          dsimp only [pow2Rank]; simp only [List.length_dropLast]
          rw [lex4Lt_tuple]; omega

private lemma pow2Cycle_has_close {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {cs : List (FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k))}
    (hcs : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).IsCycle cs) :
    ∃ c ∈ cs, c.state = .resetRewind ∧ c.right.head? = some .L := by
  by_contra hno
  push Not at hno
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hcs.1
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  have hstep_at : ∀ i (hi : i < cs.length),
      V.stepCfg (cs[i]'hi) = some (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos)) := by
    intro i hi
    have hmem := List.forall_iff_forall_mem.mp hcs.2
    have hi_zip : i < (cs.zip (cs.tail ++ [cs.head hcs.1])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    have hz := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hz
    by_cases hlt1 : i + 1 < cs.length
    · rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail] at hz
      simpa [Nat.mod_eq_of_lt hlt1] using hz
    · have heq : i = cs.length - 1 := by omega
      rw [List.getElem_append_right (by rw [List.length_tail]; omega)] at hz
      have hidx : i - cs.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : (i + 1) % cs.length = 0 := by rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  have hlen_at : ∀ i (hi : i < cs.length), (cs[i]'hi).tape.length = (cs[0]'hpos).tape.length := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hstep := hstep_at i (by omega)
      simp only [Nat.mod_eq_of_lt hi] at hstep
      rw [pow2_step_tape_length M exactTarget idxWeight h_idx_inv closeWeight h_close_inv hstep,
        ih (by omega)]
  have htape_ge2 : 2 ≤ (cs[0]'hpos).tape.length := by
    cases hc0 : cs[0]'hpos with
    | mk u₀ q₀ r₀ =>
      cases r₀ with
      | nil =>
        have hs := hstep_at 0 hpos
        rw [hc0] at hs
        simp [FiniteTapeMachine.stepCfg] at hs
      | cons β₀ v₀ =>
        have hlen : (cs[0]'hpos).tape.length = u₀.length + (v₀.length + 1) := by
          rw [hc0]; simp [FTMCfg.tape]
        by_cases h2 : 2 ≤ u₀.length + (v₀.length + 1)
        · have hlen' : ({ left := u₀, state := q₀, right := β₀ :: v₀ } : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)).tape.length =
              u₀.length + (v₀.length + 1) := by simp [FTMCfg.tape]
          rw [hlen']; exact h2
        · exfalso
          have hu0 : u₀ = [] ∧ v₀ = [] :=
            ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
          rcases hu0 with ⟨rfl, rfl⟩
          have hs0 := hstep_at 0 hpos
          rw [hc0] at hs0
          rw [pow2Verifier_stepCfg_cons] at hs0
          cases hps : pow2Step M exactTarget q₀ β₀ with
          | none => rw [hps] at hs0; cases hs0
          | some val =>
            rcases val with ⟨q₁, β₁, dir⟩
            rw [hps] at hs0
            cases dir with
            | stay =>
              rcases pow2Step_stay_eq M exactTarget hps with ⟨rfl, rfl, _, _⟩
              exact hno _ (List.getElem_mem hpos) (by rw [hc0]) (by rw [hc0]; rfl)
            | left => simp at hs0
            | right =>
              simp only [Option.some.injEq] at hs0
              have hs1 := hstep_at (1 % cs.length) (Nat.mod_lt _ hpos)
              have hc1 : cs[1 % cs.length]'(Nat.mod_lt _ hpos) = ⟨[β₁], q₁, []⟩ := by
                simpa using hs0.symm
              rw [hc1] at hs1
              simp [FiniteTapeMachine.stepCfg] at hs1
  let N := (cs[0]'hpos).tape.length - 2
  have hN : ∀ i (hi : i < cs.length), (cs[i]'hi).tape.length = N + 2 := by
    intro i hi; rw [hlen_at i hi]; omega
  have hrank_step : ∀ i (hi : i < cs.length),
      lex4Lt (pow2Rank N (cs[i]'hi))
        (pow2Rank N (cs[(i + 1) % cs.length]'(Nat.mod_lt _ hpos))) := fun i hi =>
    pow2Rank_lt_of_stepCfg M exactTarget idxWeight h_idx_inv closeWeight h_close_inv N
      (hstep_at i hi) (hN i hi) (fun h => hno _ (List.getElem_mem hi) h.1 h.2)
  have hrank_walk : ∀ d : ℕ, 0 < d →
      lex4Lt (pow2Rank N (cs[0]'hpos))
        (pow2Rank N (cs[d % cs.length]'(Nat.mod_lt _ hpos))) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      have hst := hrank_step (d % cs.length) (Nat.mod_lt _ hpos)
      have hmod : (d % cs.length + 1) % cs.length = (d + 1) % cs.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hst' : lex4Lt (pow2Rank N (cs[d % cs.length]'(Nat.mod_lt _ hpos)))
          (pow2Rank N (cs[(d + 1) % cs.length]'(Nat.mod_lt _ hpos))) := by
        simpa only [hmod] using hst
      cases d with
      | zero => simpa using hst'
      | succ d => exact lex4Lt_trans (ih (by omega)) hst'
  have hbad := hrank_walk cs.length hpos
  simp only [Nat.mod_self] at hbad
  exact lex4Lt_ne hbad rfl

end Pow2Monotonicity

/-! ### 4. Rotation, Contraction, and Cycle-Product Helpers -/

section RotationHelpers

private lemma FTM_isCycle_rotate {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)}
    (hcs : M.IsCycle cs) (k : ℕ) : M.IsCycle (cs.rotate k) := by
  have hne : cs ≠ [] := hcs.1
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hne_rot : cs.rotate k ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [List.length_rotate, List.length_nil] at this; omega
  have hmem := List.forall_iff_forall_mem.mp hcs.2
  have hstep : ∀ idx (hidx : idx < cs.length),
      M.stepCfg (cs[idx]'hidx) = some (cs[(idx + 1) % cs.length]'(Nat.mod_lt _ hpos)) := by
    intro idx hidx
    have hzip : idx < (cs.zip (cs.tail ++ [cs.head hne])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    have hz := hmem _ (List.getElem_mem hzip)
    rw [List.getElem_zip] at hz
    by_cases h1 : idx + 1 < cs.length
    · rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail] at hz
      simpa [Nat.mod_eq_of_lt h1] using hz
    · have heq : idx = cs.length - 1 := by omega
      rw [List.getElem_append_right (by rw [List.length_tail]; omega)] at hz
      have hidx0 : idx - cs.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx0, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : (idx + 1) % cs.length = 0 := by rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  refine ⟨hne_rot, List.forall_iff_forall_mem.mpr fun p hp => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton,
    List.length_rotate] at ht
  rw [List.getElem_zip, List.getElem_rotate]
  have hmod1 : ((t + k) % cs.length + 1) % cs.length = ((t + 1) + k) % cs.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  by_cases h1 : t + 1 < cs.length
  · rw [List.getElem_append_left (by rw [List.length_tail, List.length_rotate]; omega),
      List.getElem_tail, List.getElem_rotate]
    simp only [← hmod1]
    exact hstep _ (Nat.mod_lt _ hpos)
  · have htl : (cs.rotate k).tail.length ≤ t := by rw [List.length_tail, List.length_rotate]; omega
    rw [List.getElem_append_right htl]
    have hidx0 : t - (cs.rotate k).tail.length = 0 := by rw [List.length_tail, List.length_rotate]; omega
    simp only [hidx0, List.getElem_singleton, List.head_eq_getElem, List.getElem_rotate, zero_add]
    have hwrap : ((t + k) % cs.length + 1) % cs.length = k % cs.length := by
      have ht_eq : t = cs.length - 1 := by omega
      rw [Nat.mod_add_mod, show t + k + 1 = k + cs.length by omega, Nat.add_mod_right]
    simp only [← hwrap]
    exact hstep _ (Nat.mod_lt _ hpos)

lemma FTM_isSimpleCycle_rotate {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)}
    (hcs : M.IsSimpleCycle cs) (k : ℕ) : M.IsSimpleCycle (cs.rotate k) :=
  ⟨FTM_isCycle_rotate M hcs.1 k, List.nodup_rotate.mpr hcs.2⟩

private lemma FTM_cfgWeight_isUnit {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (c : FTMCfg Alph Q) : IsUnit (M.cfgWeight c).det := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.cfgWeight]
  · simpa [FiniteTapeMachine.cfgWeight] using M.weight_inv q β

private lemma FTM_cycleProduct_rotate_det_zero_iff {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r) (cs : List (FTMCfg Alph Q)) (k : ℕ) :
    (1 - M.cycleProduct (cs.rotate k)).det = 0 ↔ (1 - M.cycleProduct cs).det = 0 := by
  have hdet_comm : ∀ (B A : Matrix (Fin r) (Fin r) K), IsUnit B.det →
      ((1 - B * A).det = 0 ↔ (1 - A * B).det = 0) := by
    intro B A hB
    have hmul : B * (1 - A * B) = (1 - B * A) * B := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul] at hdet
    constructor
    · intro h; rw [h, zero_mul] at hdet; exact (hB.mul_right_eq_zero).mp hdet
    · intro h; rw [h, mul_zero] at hdet; exact (hB.mul_left_eq_zero).mp hdet.symm
  have hfold_cons : ∀ (l : List (FTMCfg Alph Q)) (acc : Matrix (Fin r) (Fin r) K),
      l.foldl (fun a c => M.cfgWeight c * a) acc =
        l.foldl (fun a c => M.cfgWeight c * a) 1 * acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons c cs' ih =>
      intro acc
      simp only [List.foldl_cons, mul_one]
      rw [ih (M.cfgWeight c * acc), ih (M.cfgWeight c), Matrix.mul_assoc]
  have hrot1 : ∀ l : List (FTMCfg Alph Q),
      (1 - M.cycleProduct (l.rotate 1)).det = 0 ↔ (1 - M.cycleProduct l).det = 0 := by
    intro l
    cases l with
    | nil => simp
    | cons c cs' =>
      have h1 : M.cycleProduct (c :: cs') = M.cycleProduct cs' * M.cfgWeight c := by
        simp only [FiniteTapeMachine.cycleProduct, List.foldl_cons, mul_one]
        exact hfold_cons cs' (M.cfgWeight c)
      have h2 : M.cycleProduct ((c :: cs').rotate 1) = M.cfgWeight c * M.cycleProduct cs' := by
        simp only [List.rotate_cons_succ, List.rotate_zero, FiniteTapeMachine.cycleProduct,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [h1, h2]
      exact hdet_comm (M.cfgWeight c) (M.cycleProduct cs') (FTM_cfgWeight_isUnit M c)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 = k + 1 from rfl, ← List.rotate_rotate]
    exact (hrot1 (cs.rotate k)).trans ih

private def runCfgProd {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (V : FiniteTapeMachine Alph Q K r) :
    ℕ → FTMCfg Alph Q → Matrix (Fin r) (Fin r) K → Matrix (Fin r) (Fin r) K
  | 0, _, acc => acc
  | t + 1, c, acc =>
    match V.stepCfg c with
    | none => acc
    | some c' => runCfgProd V t c' (V.cfgWeight c * acc)

private lemma runCfgProd_add {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (V : FiniteTapeMachine Alph Q K r) (t₁ t₂ : ℕ) (c c₁ : FTMCfg Alph Q)
    (acc : Matrix (Fin r) (Fin r) K) (h₁ : V.runCfg t₁ c = some c₁) :
    runCfgProd V (t₁ + t₂) c acc = runCfgProd V t₂ c₁ (runCfgProd V t₁ c acc) := by
  induction t₁ generalizing c acc with
  | zero =>
    simp only [FiniteTapeMachine.runCfg, Option.some.injEq] at h₁
    subst c₁; simp [runCfgProd]
  | succ t₁ ih =>
    rw [show t₁ + 1 = 1 + t₁ by omega, V.runCfg_add 1 t₁, V.runCfg_one] at h₁
    rw [Nat.add_right_comm t₁ 1 t₂]
    cases hs : V.stepCfg c with
    | none => rw [hs] at h₁; simp at h₁
    | some cm =>
      rw [hs, Option.bind_some] at h₁
      simp only [runCfgProd, hs]
      exact ih cm (V.cfgWeight c * acc) h₁

private lemma runCfgProd_one {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (V : FiniteTapeMachine Alph Q K r) (c c' : FTMCfg Alph Q)
    (acc : Matrix (Fin r) (Fin r) K) (hs : V.stepCfg c = some c') :
    runCfgProd V 1 c acc = V.cfgWeight c * acc := by
  simp [runCfgProd, hs]

private lemma cycleProduct_eq_runCfgProd_of_isCycle {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (V : FiniteTapeMachine Alph Q K r) {cs : List (FTMCfg Alph Q)} (hcs : V.IsCycle cs) :
    V.cycleProduct cs =
      runCfgProd V cs.length (cs[0]'(List.length_pos_of_ne_nil hcs.1)) 1 := by
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hcs.1
  have haux : ∀ m ≤ cs.length, ∀ acc : Matrix (Fin r) (Fin r) K,
      runCfgProd V m (cs[0]'hpos) acc =
        (cs.take m).foldl (fun a c => V.cfgWeight c * a) acc := by
    intro m hm
    induction m with
    | zero => intro acc; simp [runCfgProd]
    | succ m ih =>
      intro acc
      have hm_lt : m < cs.length := by omega
      have hrun := V.runCfg_isCycle hcs m
      simp only [Nat.mod_eq_of_lt hm_lt] at hrun
      have hmem := List.forall_iff_forall_mem.mp hcs.2
      have hzip : m < (cs.zip (cs.tail ++ [cs.head hcs.1])).length := by
        rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
      have hz := hmem _ (List.getElem_mem hzip)
      rw [List.getElem_zip] at hz
      have hstep : ∃ cm, V.stepCfg (cs[m]'hm_lt) = some cm := ⟨_, hz⟩
      rcases hstep with ⟨cm, hcm⟩
      rw [runCfgProd_add V m 1 _ _ acc hrun, runCfgProd_one V _ cm _ hcm, ih (by omega) acc]
      have htake : cs.take (m + 1) = cs.take m ++ [cs[m]'hm_lt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h := haux cs.length le_rfl 1
  rw [List.take_of_length_le le_rfl] at h
  exact h.symm

def pow2HornerProd {Digit : Type} {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K)
    (closeWeight : Matrix (Fin r) (Fin r) K) (w_e : List Digit) : Matrix (Fin r) (Fin r) K :=
  closeWeight * w_e.foldl (fun acc d => idxWeight d * acc) 1

private lemma list_take_add_one_eq_append {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]

end RotationHelpers

/-! ### 5. Stage 1, Stage 1.5, Stage 2, Stage 2.5, Stage 3 Soundness & Completeness -/

section Pow2Phases

private lemma pow2_rewind_cells {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (q_rew : Pow2State M.State k)
    (hq : q_rew = .valRewind ∨ q_rew = .pow2Rewind ∨ q_rew = .pow2DoneRewind ∨
      (∃ q, q_rew = .clockRewind q) ∨ (∃ q, q_rew = .simRewind q) ∨
      q_rew = .majRewindForOne ∨ q_rew = .majRewindLoop ∨
      q_rew = .majRewindFinal ∨ q_rew = .majSuccessRewind ∨ q_rew = .resetRewind)
    (u₀ : List (Pow2Alph Digit M.Γ)) (cells : List (Pow2Cell Digit M.Γ))
    (x : Pow2Cell Digit M.Γ) (post : List (Pow2Alph Digit M.Γ)) :
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    V.runCfg (cells.length + 1)
      ⟨u₀ ++ [.L] ++ cells.map .cell, q_rew, .cell x :: post⟩ =
      some ⟨u₀, q_rew, .L :: (cells.map .cell) ++ .cell x :: post⟩ ∧
    (∀ t ≤ cells.length, ∃ ct,
      V.runCfg t ⟨u₀ ++ [.L] ++ cells.map .cell, q_rew, .cell x :: post⟩ = some ct ∧
      ct.state = q_rew ∧ ∃ y, ct.right.head? = some (.cell y)) ∧
    ∀ acc, runCfgProd V (cells.length + 1)
      ⟨u₀ ++ [.L] ++ cells.map .cell, q_rew, .cell x :: post⟩ acc = acc := by
  intro V
  have hstep_cell : ∀ u y p, V.stepCfg ⟨u, q_rew, .cell y :: p⟩ =
      if hu : u = [] then none else some ⟨u.dropLast, q_rew, u.getLast hu :: .cell y :: p⟩ := by
    intro u y p
    rcases hq with rfl | rfl | rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
      simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
  have hw_cell : ∀ u y p, V.cfgWeight ⟨u, q_rew, .cell y :: p⟩ = 1 := by
    intro u y p
    rcases hq with rfl | rfl | rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
      simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
  have hmid : ∀ (pref : List (Pow2Cell Digit M.Γ)) (y : Pow2Cell Digit M.Γ)
      (p : List (Pow2Alph Digit M.Γ)),
      V.runCfg pref.length ⟨u₀ ++ [.L] ++ pref.map .cell, q_rew, .cell y :: p⟩ =
        some ⟨u₀ ++ [.L], q_rew, (pref.map .cell) ++ .cell y :: p⟩ ∧
      (∀ t ≤ pref.length, ∃ ct,
        V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, q_rew, .cell y :: p⟩ = some ct ∧
        ct.state = q_rew ∧ ∃ z, ct.right.head? = some (.cell z)) ∧
      ∀ acc, runCfgProd V pref.length
        ⟨u₀ ++ [.L] ++ pref.map .cell, q_rew, .cell y :: p⟩ acc = acc := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro y p
      refine ⟨by simp; rfl, fun t ht => ?_, fun acc => rfl⟩
      simp only [List.length_nil] at ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨_, rfl, rfl, y, rfl⟩
    | append_singleton pref z ih =>
      intro y p
      have hlast : (u₀ ++ [Pow2Alph.L] ++ (pref ++ [z]).map Pow2Alph.cell).dropLast =
          u₀ ++ [Pow2Alph.L] ++ pref.map Pow2Alph.cell := by
        rw [List.map_append, List.map_singleton, ← List.append_assoc, List.dropLast_concat]
      have hget : (u₀ ++ [Pow2Alph.L] ++ (pref ++ [z]).map Pow2Alph.cell).getLast
          (by simp [List.map_append]) = Pow2Alph.cell z := by
        simp only [List.map_append, List.map_singleton, ← List.append_assoc, List.getLast_concat]
      have h1 : V.stepCfg ⟨u₀ ++ [.L] ++ (pref ++ [z]).map .cell, q_rew, .cell y :: p⟩ =
          some ⟨u₀ ++ [.L] ++ pref.map .cell, q_rew, .cell z :: .cell y :: p⟩ := by
        rw [hstep_cell]
        by_cases h0 : u₀ ++ [Pow2Alph.L] ++ (pref ++ [z]).map Pow2Alph.cell = []
        · simp [List.map_append] at h0
        · simp only [h0, ↓reduceDIte, hlast, hget]
      obtain ⟨ih_run, ih_stay, ih_prod⟩ := ih z (.cell y :: p)
      have hlen : (pref ++ [z]).length = 1 + pref.length := by simp; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hlen, V.runCfg_add 1 pref.length, V.runCfg_one, h1, Option.bind_some]
        simpa [List.map_append, List.append_assoc] using ih_run
      · intro t ht
        cases t with
        | zero => exact ⟨_, rfl, rfl, y, rfl⟩
        | succ t =>
          rw [Nat.add_comm t 1, V.runCfg_add 1 t, V.runCfg_one, h1, Option.bind_some]
          exact ih_stay t (by simp at ht; omega)
      · intro acc
        rw [hlen, runCfgProd_add V 1 pref.length _ _ acc (by rw [V.runCfg_one, h1]),
          runCfgProd_one V _ _ acc h1, hw_cell, one_mul]
        exact ih_prod acc
  obtain ⟨hr, hstay, hp⟩ := hmid cells x post
  have hlast_step : V.stepCfg ⟨u₀ ++ [.L], q_rew, (cells.map .cell) ++ .cell x :: post⟩ =
      some ⟨u₀, q_rew, .L :: (cells.map .cell) ++ .cell x :: post⟩ := by
    cases cells with
    | nil =>
      rw [List.map_nil, List.nil_append, hstep_cell]
      by_cases h0 : u₀ ++ [Pow2Alph.L] = []
      · simp at h0
      · simp [h0]
    | cons c₀ cs₀ =>
      rw [List.map_cons, List.cons_append, hstep_cell]
      by_cases h0 : u₀ ++ [Pow2Alph.L] = []
      · simp at h0
      · simp [h0]
  have hlast_w : V.cfgWeight ⟨u₀ ++ [.L], q_rew, (cells.map .cell) ++ .cell x :: post⟩ = 1 := by
    cases cells with
    | nil => rw [List.map_nil, List.nil_append]; exact hw_cell _ _ _
    | cons c₀ cs₀ => rw [List.map_cons, List.cons_append]; exact hw_cell _ _ _
  refine ⟨?_, hstay, ?_⟩
  · rw [V.runCfg_add cells.length 1, hr, Option.bind_some, V.runCfg_one]
    exact hlast_step
  · intro acc
    rw [runCfgProd_add V cells.length 1 _ _ acc hr, runCfgProd_one V _ _ _ hlast_step, hlast_w, one_mul]
    exact hp acc

private lemma pow2_rewind_from_R {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (q_R q_rew : Pow2State M.State k)
    (hstep_R : pow2Step M exactTarget q_R .R = some (q_rew, .R, .left))
    (hw_R : pow2Weight idxWeight closeWeight q_R (.R : Pow2Alph Digit M.Γ) = 1)
    (hq : q_rew = .valRewind ∨ q_rew = .pow2Rewind ∨ q_rew = .pow2DoneRewind ∨
      (∃ q, q_rew = .clockRewind q) ∨ (∃ q, q_rew = .simRewind q) ∨
      q_rew = .majRewindForOne ∨ q_rew = .majRewindLoop ∨
      q_rew = .majRewindFinal ∨ q_rew = .majSuccessRewind ∨ q_rew = .resetRewind)
    (u₀ : List (Pow2Alph Digit M.Γ)) (cells : List (Pow2Cell Digit M.Γ))
    (hc_ne : cells ≠ []) (post : List (Pow2Alph Digit M.Γ)) :
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    V.runCfg (cells.length + 1)
      ⟨u₀ ++ [.L] ++ cells.map .cell, q_R, .R :: post⟩ =
      some ⟨u₀, q_rew, .L :: cells.map .cell ++ .R :: post⟩ ∧
    (∀ t, 0 < t → t ≤ cells.length → ∃ ct,
      V.runCfg t ⟨u₀ ++ [.L] ++ cells.map .cell, q_R, .R :: post⟩ = some ct ∧
      ct.state = q_rew ∧ ∃ y, ct.right.head? = some (.cell y)) ∧
    ∀ acc, runCfgProd V (cells.length + 1)
      ⟨u₀ ++ [.L] ++ cells.map .cell, q_R, .R :: post⟩ acc = acc := by
  intro V
  let pre := cells.dropLast
  let x := cells.getLast hc_ne
  have hsplit : cells = pre ++ [x] := (List.dropLast_append_getLast hc_ne).symm
  have hpre_len : pre.length + 1 = cells.length := by
    have := congrArg List.length hsplit; simp at this; omega
  have hR_step : V.stepCfg ⟨u₀ ++ [.L] ++ cells.map .cell, q_R, .R :: post⟩ =
      some ⟨u₀ ++ [.L] ++ pre.map .cell, q_rew, .cell x :: .R :: post⟩ := by
    have hne : u₀ ++ [Pow2Alph.L] ++ cells.map Pow2Alph.cell ≠ [] := by simp
    have hd : (u₀ ++ [Pow2Alph.L] ++ cells.map Pow2Alph.cell).dropLast =
        u₀ ++ [Pow2Alph.L] ++ pre.map Pow2Alph.cell := by
      rw [hsplit, List.map_append, List.map_singleton, ← List.append_assoc, List.dropLast_concat]
    have hg : (u₀ ++ [Pow2Alph.L] ++ cells.map Pow2Alph.cell).getLast hne = .cell x := by
      simp only [hsplit, List.map_append, List.map_singleton, ← List.append_assoc, List.getLast_concat]
    dsimp only [V]; rw [pow2Verifier_stepCfg_cons, hstep_R]
    simp only [hne, ↓reduceDIte, hd, hg]
  have hR_w : V.cfgWeight ⟨u₀ ++ [.L] ++ cells.map .cell, q_R, .R :: post⟩ = 1 := by
    simpa [V, pow2Verifier, FiniteTapeMachine.cfgWeight] using hw_R
  obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
    pow2_rewind_cells M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      q_rew hq u₀ pre x (.R :: post)
  refine ⟨?_, ?_, ?_⟩
  · rw [show cells.length + 1 = 1 + (pre.length + 1) by omega,
      V.runCfg_add 1, V.runCfg_one, hR_step, Option.bind_some, hrew_r]
    simp [hsplit, List.append_assoc]
  · intro t ht0 htle
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht0)
    rw [Nat.succ_eq_add_one, Nat.add_comm t' 1, V.runCfg_add 1 t', V.runCfg_one, hR_step, Option.bind_some]
    exact hrew_stay t' (by omega)
  · intro acc
    rw [show cells.length + 1 = 1 + (pre.length + 1) by omega,
      runCfgProd_add V 1 _ _ _ acc (by rw [V.runCfg_one, hR_step]),
      runCfgProd_one V _ _ acc hR_step, hR_w, one_mul]
    exact hrew_p acc

/-! #### 5.1 Stage 1 (`Validation`) Soundness & Run -/

private def pow2ReachReset {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (c : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) : Prop :=
  ∃ t c_end,
    (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).runCfg t c = some c_end ∧
    c_end.state = .resetRewind ∧ c_end.right.head? = some .L

private lemma pow2_reachReset_step {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c c' : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)}
    (hnot : ¬ (c.state = .resetRewind ∧ c.right.head? = some .L))
    (hstep : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c')
    (hreach : pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv c) :
    pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv c' := by
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  rcases hreach with ⟨t, c_end, hrun, hs, hl⟩
  cases t with
  | zero =>
    simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; exact absurd ⟨hs, hl⟩ hnot
  | succ t =>
    rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one, hstep, Option.bind_some] at hrun
    exact ⟨t, c_end, hrun, hs, hl⟩

private lemma pow2_valPad_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    ∀ (rest u : List (Pow2Alph Digit M.Γ)),
      pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv ⟨u, .valPad, rest⟩ →
      ∃ (p : ℕ) (v_tail : List (Pow2Alph Digit M.Γ)),
        rest = (List.replicate p (Pow2Cell.mk .pad M.blank false false true false)).map .cell ++
          .R :: v_tail := by
  intro rest
  induction rest with
  | nil =>
    intro u ⟨t, c_end, hrun, hs, _⟩
    cases t with
    | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
    | succ t =>
      rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
      simp [FiniteTapeMachine.stepCfg] at hrun
  | cons a rest ih =>
    intro u hreach
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    cases a with
    | L =>
      exfalso
      rcases hreach with ⟨t, c_end, hrun, hs, _⟩
      cases t with
      | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
      | succ t =>
        rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
        simp [FiniteTapeMachine.stepCfg, pow2Verifier, pow2Step] at hrun
    | R => exact ⟨0, rest, by simp⟩
    | cell x =>
      have hst : ∃ c', V.stepCfg ⟨u, .valPad, .cell x :: rest⟩ = some c' := by
        rcases hreach with ⟨t, c_end, hrun, hs, _⟩
        cases t with
        | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
        | succ t =>
          rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one] at hrun
          cases hs' : V.stepCfg ⟨u, .valPad, .cell x :: rest⟩ with
          | none => rw [hs'] at hrun; simp at hrun
          | some c' => exact ⟨c', rfl⟩
      rcases hst with ⟨c', hc'⟩
      have hcond : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧
          x.active = true ∧ x.matched = false ∧ x.label = .pad ∧
          c' = ⟨u ++ [.cell x], .valPad, rest⟩ := by
        dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step] at hc'
        by_cases h1 : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧
            x.active = true ∧ x.matched = false ∧ x.label = .pad <;>
          simp only [h1, ↓reduceIte] at hc'
        · cases hc'; exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, rfl⟩
        · cases hc'
      rcases hcond with ⟨hw, hh, hc, ha, hm, hlbl, rfl⟩
      have hx : x = ⟨.pad, M.blank, false, false, true, false⟩ := by
        cases x; dsimp only at hw hh hc ha hm hlbl; subst hlbl
        simp [ClockLabel.initWork] at hw; simp [hw, hh, hc, ha, hm]
      have hreach' := pow2_reachReset_step M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        (fun h => by cases h.1) hc' hreach
      obtain ⟨p, v_tail, hrest⟩ := ih (u ++ [.cell x]) hreach'
      refine ⟨p + 1, v_tail, ?_⟩
      simp [List.replicate_succ, hx, hrest]

private lemma pow2_valTally_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    ∀ (rest u : List (Pow2Alph Digit M.Γ)),
      pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv ⟨u, .valTally, rest⟩ →
      ∃ (n p : ℕ) (v_tail : List (Pow2Alph Digit M.Γ)),
        rest = (List.replicate n (Pow2Cell.mk .tally1 (M.embed none) false false true false) ++
          [Pow2Cell.mk .bang M.blank false false true false] ++
          List.replicate p (Pow2Cell.mk .pad M.blank false false true false)).map .cell ++
          .R :: v_tail := by
  intro rest
  induction rest with
  | nil =>
    intro u ⟨t, c_end, hrun, hs, _⟩
    cases t with
    | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
    | succ t =>
      rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
      simp [FiniteTapeMachine.stepCfg] at hrun
  | cons a rest ih =>
    intro u hreach
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    cases a with
    | L | R =>
      exfalso
      rcases hreach with ⟨t, c_end, hrun, hs, _⟩
      cases t with
      | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
      | succ t =>
        rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
        simp [FiniteTapeMachine.stepCfg, pow2Verifier, pow2Step] at hrun
    | cell x =>
      have hst : ∃ c', V.stepCfg ⟨u, .valTally, .cell x :: rest⟩ = some c' := by
        rcases hreach with ⟨t, c_end, hrun, hs, _⟩
        cases t with
        | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
        | succ t =>
          rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one] at hrun
          cases hs' : V.stepCfg ⟨u, .valTally, .cell x :: rest⟩ with
          | none => rw [hs'] at hrun; simp at hrun
          | some c' => exact ⟨c', rfl⟩
      rcases hst with ⟨c', hc'⟩
      have hcases : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧
          x.active = true ∧ x.matched = false ∧
          ((x.label = .tally1 ∧ c' = ⟨u ++ [.cell x], .valTally, rest⟩) ∨
           (x.label = .bang ∧ c' = ⟨u ++ [.cell x], .valPad, rest⟩)) := by
        dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step] at hc'
        by_cases h1 : x.work = x.label.initWork M ∧ x.hasHead = false ∧ x.clock = false ∧
            x.active = true ∧ x.matched = false <;>
          simp only [h1, ↓reduceIte] at hc'
        · cases hx : x.label <;> simp only [hx] at hc'
          all_goals try (cases hc'; done)
          · rw [hx] at h1; cases hc'; exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, Or.inl ⟨rfl, rfl⟩⟩
          · rw [hx] at h1; cases hc'; exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, Or.inr ⟨rfl, rfl⟩⟩
        · cases hc'
      rcases hcases with ⟨hw, hh, hc, ha, hm, ⟨hlbl, rfl⟩ | ⟨hlbl, rfl⟩⟩
      · have hx : x = ⟨.tally1, M.embed none, false, false, true, false⟩ := by
          cases x; dsimp only at hw hh hc ha hm hlbl; subst hlbl
          simp [ClockLabel.initWork] at hw; simp [hw, hh, hc, ha, hm]
        have hreach' := pow2_reachReset_step M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          (fun h => by cases h.1) hc' hreach
        obtain ⟨n, p, v_tail, hrest⟩ := ih (u ++ [.cell x]) hreach'
        refine ⟨n + 1, p, v_tail, ?_⟩
        simp [List.replicate_succ, hx, hrest, List.append_assoc]
      · have hx : x = ⟨.bang, M.blank, false, false, true, false⟩ := by
          cases x; dsimp only at hw hh hc ha hm hlbl; subst hlbl
          simp [ClockLabel.initWork] at hw; simp [hw, hh, hc, ha, hm]
        have hreach' := pow2_reachReset_step M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          (fun h => by cases h.1) hc' hreach
        obtain ⟨p, v_tail, hrest⟩ := pow2_valPad_sound M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          rest (u ++ [.cell x]) hreach'
        refine ⟨0, p, v_tail, ?_⟩
        simp [hx, hrest]

private def pow2IndexCells {Digit : Type} (M : OneSidedTM (Option Digit)) :
    Bool → List Digit → List (Pow2Cell Digit M.Γ)
  | _, [] => []
  | isFirst, d :: ds =>
    Pow2Cell.mk (.indexDigit d) (M.embed (some d)) isFirst false true false ::
      pow2IndexCells M false ds

private lemma pow2IndexCells_length {Digit : Type} (M : OneSidedTM (Option Digit)) :
    ∀ (isFirst : Bool) (ds : List Digit), (pow2IndexCells M isFirst ds).length = ds.length
  | _, [] => rfl
  | _, _ :: ds => by simp [pow2IndexCells, pow2IndexCells_length M false ds]

private lemma pow2IndexCells_getElem {Digit : Type} (M : OneSidedTM (Option Digit)) :
    ∀ (isFirst : Bool) (ds : List Digit) (i : ℕ) (hi : i < (pow2IndexCells M isFirst ds).length),
      (pow2IndexCells M isFirst ds)[i]'hi =
        Pow2Cell.mk (.indexDigit (ds[i]'(by simpa [pow2IndexCells_length] using hi)))
          (M.embed (some (ds[i]'(by simpa [pow2IndexCells_length] using hi))))
          (isFirst && decide (i = 0)) false true false
  | _, [], _, hi => by simp [pow2IndexCells] at hi
  | isFirst, _ :: _, 0, _ => by simp [pow2IndexCells]
  | _, _ :: ds, i + 1, hi => by
    simp only [pow2IndexCells, List.getElem_cons_succ]
    simpa [Bool.false_and] using
      pow2IndexCells_getElem M false ds i (by simpa [pow2IndexCells] using hi)

private lemma pow2ValCells_eq_canonInitCells {Digit : Type} (M : OneSidedTM (Option Digit))
    (w_e : List Digit) (n p : ℕ) :
    pow2IndexCells M true w_e ++
      [Pow2Cell.mk .sepHash (M.embed none) (true && decide (w_e = [])) false true false] ++
      List.replicate n (Pow2Cell.mk .tally1 (M.embed none) false false true false) ++
      [Pow2Cell.mk .bang M.blank false false true false] ++
      List.replicate p (Pow2Cell.mk .pad M.blank false false true false) =
    pow2CanonInitCells M w_e n p := by
  apply List.ext_getElem
  · simp [pow2CanonInitCells_length, pow2IndexCells_length, List.length_append, List.length_replicate]
    omega
  · intro i hi1 hi2
    rw [pow2CanonInitCells_length] at hi2
    have hlbl_len : (canonClockLabels w_e n p).length = w_e.length + n + 2 + p :=
      canonClockLabels_length w_e n p
    rw [pow2CanonInitCells_getElem M w_e n p i (by omega)]
    by_cases h1 : i < w_e.length
    · have hget_lbl : (canonClockLabels w_e n p)[i]'(by omega) = .indexDigit w_e[i] := by
        simp only [canonClockLabels, List.append_assoc]
        rw [List.getElem_append_left (by simp [h1]), List.getElem_map]
      simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
      rw [List.getElem_append_left (by simp [pow2IndexCells_length, h1]), pow2IndexCells_getElem]
      simp
    · by_cases h2 : i = w_e.length
      · subst h2
        have hget_lbl : (canonClockLabels w_e n p)[w_e.length]'(by omega) = .sepHash := by
          simp only [canonClockLabels, List.append_assoc]
          rw [List.getElem_append_right (by simp)]
          simp
        simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
        rw [List.getElem_append_right (by simp [pow2IndexCells_length])]
        simp only [pow2IndexCells_length, Nat.sub_self]
        have heq_b : decide (w_e = []) = decide (w_e.length = 0) := by
          cases w_e <;> simp
        simp [heq_b]
      · by_cases h3 : i < w_e.length + 1 + n
        · have hget_lbl : (canonClockLabels w_e n p)[i]'(by omega) = .tally1 := by
            simp only [canonClockLabels, List.append_assoc]
            rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
            obtain ⟨m, hm⟩ : ∃ m, i - (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = m + 1 :=
              ⟨i - w_e.length - 1, by simp only [List.length_map]; omega⟩
            simp only [List.singleton_append, hm, List.getElem_cons_succ]
            simp only [List.length_map] at hm
            rw [List.getElem_append_left (by simp only [List.length_replicate]; omega)]
            simp
          simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
          rw [List.getElem_append_right (by simp only [pow2IndexCells_length]; omega)]
          obtain ⟨m, hm⟩ : ∃ m, i - (pow2IndexCells M true w_e).length = m + 1 :=
            ⟨i - w_e.length - 1, by simp only [pow2IndexCells_length]; omega⟩
          simp only [List.singleton_append, hm, List.getElem_cons_succ]
          simp only [pow2IndexCells_length] at hm
          rw [List.getElem_append_left (by simp only [List.length_replicate]; omega), List.getElem_replicate]
          simp [show i ≠ 0 by omega]
        · by_cases h4 : i = w_e.length + 1 + n
          · subst h4
            have hsub1 : w_e.length + 1 + n -
                (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = n + 1 := by
              rw [List.length_map]; omega
            have hget_lbl : (canonClockLabels w_e n p)[w_e.length + 1 + n]'(by omega) = .bang := by
              simp only [canonClockLabels, List.append_assoc]
              rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
              simp only [List.singleton_append, hsub1, List.getElem_cons_succ]
              rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
              simp
            have hsub2 : w_e.length + 1 + n - (pow2IndexCells M true w_e).length = n + 1 := by
              simp only [pow2IndexCells_length]; omega
            simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
            rw [List.getElem_append_right (by simp only [pow2IndexCells_length]; omega)]
            simp only [List.singleton_append, hsub2, List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
            simp
          · have hget_lbl : (canonClockLabels w_e n p)[i]'(by omega) = .pad := by
              simp only [canonClockLabels, List.append_assoc]
              rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
              obtain ⟨m, hm⟩ : ∃ m, i - (w_e.map (ClockLabel.indexDigit : Digit → ClockLabel Digit)).length = m + 1 :=
                ⟨i - w_e.length - 1, by simp only [List.length_map]; omega⟩
              simp only [List.singleton_append, hm, List.getElem_cons_succ]
              simp only [List.length_map] at hm
              have hm_ge : (List.replicate n (ClockLabel.tally1 : ClockLabel Digit)).length ≤ m := by
                simp only [List.length_replicate]; omega
              rw [List.getElem_append_right hm_ge]
              obtain ⟨r, hr⟩ : ∃ r, m - (List.replicate n (ClockLabel.tally1 : ClockLabel Digit)).length = r + 1 :=
                ⟨m - n - 1, by simp only [List.length_replicate] at hm_ge ⊢; omega⟩
              simp only [hr]
              simp
            simp only [hget_lbl, ClockLabel.initWork, List.append_assoc]
            rw [List.getElem_append_right (by simp only [pow2IndexCells_length]; omega)]
            obtain ⟨m, hm⟩ : ∃ m, i - (pow2IndexCells M true w_e).length = m + 1 :=
              ⟨i - w_e.length - 1, by simp only [pow2IndexCells_length]; omega⟩
            simp only [List.singleton_append, hm, List.getElem_cons_succ]
            simp only [pow2IndexCells_length] at hm
            have hm_ge : (List.replicate n (Pow2Cell.mk (.tally1 : ClockLabel Digit) (M.embed none) false false true false)).length ≤ m := by
              simp only [List.length_replicate]; omega
            rw [List.getElem_append_right hm_ge]
            obtain ⟨r, hr⟩ : ∃ r, m - (List.replicate n (Pow2Cell.mk (.tally1 : ClockLabel Digit) (M.embed none) false false true false)).length = r + 1 :=
              ⟨m - n - 1, by simp only [List.length_replicate] at hm_ge ⊢; omega⟩
            simp only [hr, List.getElem_cons_succ]
            simp [show i ≠ 0 by omega]

private lemma pow2_valIdx_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    ∀ (rest u : List (Pow2Alph Digit M.Γ)) (idx : Fin (k + 2)),
      pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv ⟨u, .valIdx idx, rest⟩ →
      ∃ (w_e : List Digit) (n p : ℕ) (v_tail : List (Pow2Alph Digit M.Γ)),
        (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_e = target.drop idx.1) ∧
        let cells :=
          pow2IndexCells M (decide (idx.1 = 0)) w_e ++
            [Pow2Cell.mk .sepHash (M.embed none) (decide (idx.1 = 0) && decide (w_e = [])) false true false] ++
            List.replicate n (Pow2Cell.mk .tally1 (M.embed none) false false true false) ++
            [Pow2Cell.mk .bang M.blank false false true false] ++
            List.replicate p (Pow2Cell.mk .pad M.blank false false true false)
        rest = cells.map .cell ++ .R :: v_tail := by
  intro rest
  induction rest with
  | nil =>
    intro u idx ⟨t, c_end, hrun, hs, _⟩
    cases t with
    | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
    | succ t =>
      rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
      simp [FiniteTapeMachine.stepCfg] at hrun
  | cons a rest ih =>
    intro u idx hreach
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    cases a with
    | L | R =>
      exfalso
      rcases hreach with ⟨t, c_end, hrun, hs, _⟩
      cases t with
      | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
      | succ t =>
        rw [Nat.add_comm, FiniteTapeMachine.runCfg_add, FiniteTapeMachine.runCfg_one] at hrun
        simp [FiniteTapeMachine.stepCfg, pow2Verifier, pow2Step] at hrun
    | cell x =>
      have hst : ∃ c', V.stepCfg ⟨u, .valIdx idx, .cell x :: rest⟩ = some c' := by
        rcases hreach with ⟨t, c_end, hrun, hs, _⟩
        cases t with
        | zero => simp [FiniteTapeMachine.runCfg] at hrun; subst hrun; cases hs
        | succ t =>
          rw [Nat.add_comm, V.runCfg_add 1 t, V.runCfg_one] at hrun
          cases hs' : V.stepCfg ⟨u, .valIdx idx, .cell x :: rest⟩ with
          | none => rw [hs'] at hrun; simp at hrun
          | some c' => exact ⟨c', rfl⟩
      rcases hst with ⟨c', hc'⟩
      have hcond : x.work = x.label.initWork M ∧ x.hasHead = decide (idx.1 = 0) ∧
          x.clock = false ∧ x.active = true ∧ x.matched = false := by
        dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step] at hc'
        by_cases h1 : x.work = x.label.initWork M ∧ x.hasHead = decide (idx.1 = 0) ∧
            x.clock = false ∧ x.active = true ∧ x.matched = false
        · exact h1
        · rw [ite_eq_right h1] at hc'; cases hc'
      rcases hcond with ⟨hw, hh, hc, ha, hm⟩
      have hc'_eq : (match exactTarget with
          | none =>
            match x.label with
            | .indexDigit _ => some ⟨u ++ [.cell x], .valIdx ⟨1, by omega⟩, rest⟩
            | .sepHash => some ⟨u ++ [.cell x], .valTally, rest⟩
            | _ => none
          | some ⟨target, hlen⟩ =>
            if h : idx.1 < k then
              match x.label with
              | .indexDigit d =>
                if d = target[idx.1]'(by omega) then
                  some ⟨u ++ [.cell x], .valIdx ⟨idx.1 + 1, by omega⟩, rest⟩
                else none
              | _ => none
            else
              match x.label with
              | .sepHash => some ⟨u ++ [.cell x], .valTally, rest⟩
              | _ => none) = some c' := by
        dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step] at hc'
        rw [ite_eq_left ⟨hw, hh, hc, ha, hm⟩] at hc'
        cases exactTarget with
        | none =>
          cases hl : x.label <;> simp only [hl] at hc' ⊢ <;> exact hc'
        | some val =>
          rcases val with ⟨target, hlen⟩
          dsimp only at hc' ⊢
          by_cases hi : idx.1 < k
          · rw [dite_eq_left hi] at hc' ⊢
            cases hl : x.label <;> simp only [hl] at hc' ⊢
            · rename_i d; by_cases hd : d = target[idx.1]'(by omega) <;> simp only [hd, ↓reduceIte] at hc' ⊢ <;> exact hc'
            all_goals exact hc'
          · rw [dite_eq_right hi] at hc' ⊢
            cases hl : x.label <;> simp only [hl] at hc' ⊢ <;> exact hc'
      have hreach' := pow2_reachReset_step M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        (fun h => by cases h.1) hc' hreach
      cases exactTarget with
      | none =>
        dsimp only at hc'_eq
        cases hl : x.label <;> simp only [hl] at hc'_eq <;> cases hc'_eq
        · rename_i d
          have hx : x = ⟨.indexDigit d, M.embed (some d), decide (idx.1 = 0), false, true, false⟩ := by
            cases x; dsimp only at hw hh hc ha hm hl; subst hl
            simp [ClockLabel.initWork] at hw; simp [hw, hh, hc, ha, hm]
          obtain ⟨w', n, p, v_tail, _, hrest⟩ :=
            ih (u ++ [.cell x]) ⟨1, by omega⟩ hreach'
          refine ⟨d :: w', n, p, v_tail, (fun _ _ hbad => by cases hbad), ?_⟩
          simp only [pow2IndexCells, hx, hrest, List.map_cons, List.map_append,
            List.cons_append, List.append_assoc]
          simp
        · have hx : x = ⟨.sepHash, M.embed none, decide (idx.1 = 0), false, true, false⟩ := by
            cases x; dsimp only at hw hh hc ha hm hl; subst hl
            simp [ClockLabel.initWork] at hw; simp [hw, hh, hc, ha, hm]
          obtain ⟨n, p, v_tail, hrest⟩ :=
            pow2_valTally_sound M none idxWeight h_idx_inv closeWeight h_close_inv
              rest (u ++ [.cell x]) hreach'
          refine ⟨[], n, p, v_tail, (fun _ _ hbad => by cases hbad), ?_⟩
          simp only [pow2IndexCells, List.nil_append, decide_true, Bool.and_true, hx, hrest,
            List.map_append, List.map_cons, List.cons_append, List.append_assoc]
      | some val =>
        rcases val with ⟨target, hlen⟩
        dsimp only at hc'_eq
        by_cases hi : idx.1 < k
        · rw [dite_eq_left hi] at hc'_eq
          cases hl : x.label <;> simp only [hl] at hc'_eq <;> try cases hc'_eq
          rename_i d
          by_cases hd : d = target[idx.1]'(by omega)
          · rw [ite_eq_left hd] at hc'_eq
            cases hc'_eq
            have hx : x = ⟨.indexDigit d, M.embed (some d), decide (idx.1 = 0), false, true, false⟩ := by
              cases x; dsimp only at hw hh hc ha hm hl; subst hl
              simp [ClockLabel.initWork] at hw; simp [hw, hh, hc, ha, hm]
            obtain ⟨w', n, p, v_tail, hw', hrest⟩ :=
              ih (u ++ [.cell x]) ⟨idx.1 + 1, by omega⟩ hreach'
            have hdrop : d :: w' = target.drop idx.1 := by
              rw [hw' target hlen rfl, hd]
              exact (List.drop_eq_getElem_cons (by omega)).symm
            refine ⟨d :: w', n, p, v_tail, ?_, ?_⟩
            · intro target' hlen' heq
              have ht' : target' = target := by cases heq; rfl
              subst ht'; exact hdrop
            · simp only [pow2IndexCells, hx, hrest, List.map_cons, List.map_append,
                List.cons_append, List.append_assoc]
              simp
          · rw [ite_eq_right hd] at hc'_eq; cases hc'_eq
        · rw [dite_eq_right hi] at hc'_eq
          cases hl : x.label <;> simp only [hl] at hc'_eq <;> cases hc'_eq
          have hx : x = ⟨.sepHash, M.embed none, decide (idx.1 = 0), false, true, false⟩ := by
            cases x; dsimp only at hw hh hc ha hm hl; subst hl
            simp [ClockLabel.initWork] at hw; simp [hw, hh, hc, ha, hm]
          obtain ⟨n, p, v_tail, hrest⟩ :=
            pow2_valTally_sound M (some ⟨target, hlen⟩) idxWeight h_idx_inv closeWeight h_close_inv
              rest (u ++ [.cell x]) hreach'
          refine ⟨[], n, p, v_tail, ?_, ?_⟩
          · intro target' hlen' heq
            have ht' : target' = target := by cases heq; rfl
            subst ht'
            symm
            exact List.drop_of_length_le (by omega)
          · simp only [pow2IndexCells, List.nil_append, decide_true, Bool.and_true, hx, hrest,
              List.map_append, List.map_cons, List.cons_append, List.append_assoc]

private def pow2Active {Digit Γ Q : Type} {k : ℕ}
    (ct : FTMCfg (Pow2Alph Digit Γ) (Pow2State Q k)) : Prop :=
  ct.state ≠ .start ∧ ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L)

private lemma pow2_concat_run {Alph Q : Type} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] {K : Type*} [Field K] {r : ℕ}
    (V : FiniteTapeMachine Alph Q K r)
    {c₀ c₁ c₂ : FTMCfg Alph Q} {t₁ t₂ : ℕ}
    (P : FTMCfg Alph Q → Prop)
    (h1 : V.runCfg t₁ c₀ = some c₁)
    (h2 : V.runCfg t₂ c₁ = some c₂)
    (hp1 : ∀ acc, runCfgProd V t₁ c₀ acc = acc)
    (hp2 : ∀ acc, runCfgProd V t₂ c₁ acc = acc)
    (hnr1 : ∀ t, 0 < t → t ≤ t₁ → ∃ ct, V.runCfg t c₀ = some ct ∧ P ct)
    (hnr2 : ∀ t, 0 < t → t ≤ t₂ → ∃ ct, V.runCfg t c₁ = some ct ∧ P ct) :
    V.runCfg (t₁ + t₂) c₀ = some c₂ ∧
    (∀ t, 0 < t → t ≤ t₁ + t₂ → ∃ ct, V.runCfg t c₀ = some ct ∧ P ct) ∧
    (∀ acc, runCfgProd V (t₁ + t₂) c₀ acc = acc) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [V.runCfg_add, h1, Option.bind_some]; exact h2
  · intro t ht0 htle
    by_cases h : t ≤ t₁
    · exact hnr1 t ht0 h
    · obtain ⟨ct, hct, hp⟩ := hnr2 (t - t₁) (by omega) (by omega)
      refine ⟨ct, ?_, hp⟩
      rw [show t = t₁ + (t - t₁) by omega, V.runCfg_add, h1, Option.bind_some]
      exact hct
  · intro acc
    rw [runCfgProd_add V t₁ t₂ c₀ c₁ acc h1, hp1, hp2]

private lemma pow2_reachReset_det_skip {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c₀ c₁ : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)} {d : ℕ}
    (hrun : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).runCfg d c₀ = some c₁)
    (hnr : ∀ s < d, ∃ cs,
      (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).runCfg s c₀ = some cs ∧
      ¬ (cs.state = .resetRewind ∧ cs.right.head? = some .L))
    (hreach : pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv c₀) :
    pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv c₁ := by
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  rcases hreach with ⟨t, c_end, ht, hs, hl⟩
  by_cases hlt : t < d
  · obtain ⟨cs, hcs, hnot⟩ := hnr t hlt
    rw [hcs] at ht; cases ht
    exact absurd ⟨hs, hl⟩ hnot
  · refine ⟨t - d, c_end, ?_, hs, hl⟩
    rw [show t = d + (t - d) by omega, V.runCfg_add, hrun, Option.bind_some] at ht
    exact ht

private lemma pow2_reachReset_det_halt {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c₀ c_halt : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)} {d : ℕ}
    (hrun : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).runCfg d c₀ = some c_halt)
    (hhalt : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c_halt = none)
    (hnr : ∀ s ≤ d, ∃ cs,
      (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).runCfg s c₀ = some cs ∧
      ¬ (cs.state = .resetRewind ∧ cs.right.head? = some .L)) :
    ¬ pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv c₀ := by
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  rintro ⟨t, c_end, ht, hs, hl⟩
  by_cases hle : t ≤ d
  · obtain ⟨cs, hcs, hnot⟩ := hnr t hle
    rw [hcs] at ht; cases ht
    exact absurd ⟨hs, hl⟩ hnot
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ t by omega)
    rw [hm, V.runCfg_add (d + 1) m, V.runCfg_add d 1, hrun, Option.bind_some, V.runCfg_one,
      hhalt] at ht
    cases ht

private lemma pow2_valIdx_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (w_pref : List Digit) (i0 : ℕ) (hi0 : i0 < k + 2)
    (hw_pref : ∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_pref = target.drop i0)
    (u_cells : List (Pow2Alph Digit M.Γ)) (rest_tail : List (Pow2Alph Digit M.Γ)) :
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    ∃ (j : Fin (k + 2)),
      (match exactTarget with
       | none => j.1 = (if w_pref = [] then i0 else 1)
       | some _ => j.1 = i0 + w_pref.length) ∧
      V.runCfg w_pref.length
        ⟨u_cells, .valIdx ⟨i0, hi0⟩,
          (pow2IndexCells M (decide (i0 = 0)) w_pref).map .cell ++ rest_tail⟩ =
        some ⟨u_cells ++ (pow2IndexCells M (decide (i0 = 0)) w_pref).map .cell,
          .valIdx j, rest_tail⟩ ∧
      (∀ t, 0 < t → t ≤ w_pref.length → ∃ ct,
        V.runCfg t ⟨u_cells, .valIdx ⟨i0, hi0⟩,
          (pow2IndexCells M (decide (i0 = 0)) w_pref).map .cell ++ rest_tail⟩ = some ct ∧
        pow2Active ct) ∧
      (∀ acc, runCfgProd V w_pref.length
        ⟨u_cells, .valIdx ⟨i0, hi0⟩,
          (pow2IndexCells M (decide (i0 = 0)) w_pref).map .cell ++ rest_tail⟩ acc =
        w_pref.foldl (fun a d => idxWeight d * a) acc) := by
  intro V
  induction w_pref generalizing i0 u_cells with
  | nil =>
    refine ⟨⟨i0, hi0⟩, ?_, ?_, ?_, ?_⟩
    · cases exactTarget <;> simp
    · simp [pow2IndexCells]; rfl
    · intro t ht0 htle; simp at htle; omega
    · intro acc; simp [runCfgProd]
  | cons d w_tail ih =>
    have hlen_tail : ∀ target hlen, exactTarget = some ⟨target, hlen⟩ →
        ∃ (hlt : i0 < k), d = target[i0]'(by omega) ∧ w_tail = target.drop (i0 + 1) := by
      intro target hlen hex
      have hdrop := hw_pref target hlen hex
      have hlt : i0 < target.length := by
        by_contra hge
        have hnil := List.drop_of_length_le (Nat.le_of_not_lt hge)
        rw [hnil] at hdrop; cases hdrop
      have hd' : target.drop i0 = target[i0]'hlt :: target.drop (i0 + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hd'] at hdrop; cases hdrop
      exact ⟨by omega, rfl, rfl⟩
    let j1 : ℕ := match exactTarget with | none => 1 | some _ => i0 + 1
    have hj1_lt : j1 < k + 2 := by
      cases exactTarget with
      | none => simp [j1]
      | some val => rcases val with ⟨target, hlen⟩; have hlt := (hlen_tail target hlen rfl).1; simp [j1]; omega
    have hj1_drop : ∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_tail = target.drop j1 := by
      intro target hlen hex; simpa [j1, hex] using (hlen_tail target hlen hex).2.2
    have hdec : decide (j1 = 0) = false := by
      cases exactTarget <;> simp [j1]
    let x0 : Pow2Cell Digit M.Γ := ⟨.indexDigit d, M.embed (some d), decide (i0 = 0), false, true, false⟩
    have hstep : V.stepCfg ⟨u_cells, .valIdx ⟨i0, hi0⟩,
          .cell x0 :: ((pow2IndexCells M (decide (j1 = 0)) w_tail).map .cell ++ rest_tail)⟩ =
        some ⟨u_cells ++ [.cell x0], .valIdx ⟨j1, hj1_lt⟩,
          (pow2IndexCells M (decide (j1 = 0)) w_tail).map .cell ++ rest_tail⟩ := by
      dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, x0, ClockLabel.initWork]
      simp only [and_self, ↓reduceIte]
      cases hex : exactTarget with
      | none => simp [j1, hex]
      | some val =>
        rcases val with ⟨target, hlen⟩
        have hinfo := hlen_tail target hlen hex
        simp [j1, dite_eq_left hinfo.1, hinfo.2.1.symm, hex]
    have hw0 : V.cfgWeight ⟨u_cells, .valIdx ⟨i0, hi0⟩,
          .cell x0 :: ((pow2IndexCells M (decide (j1 = 0)) w_tail).map .cell ++ rest_tail)⟩ =
        idxWeight d := by
      simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight, x0]
    obtain ⟨j_end, hj_eq, hih_run, hih_nr, hih_prod⟩ := ih j1 hj1_lt hj1_drop (u_cells ++ [.cell x0])
    have hstep' : V.stepCfg ⟨u_cells, .valIdx ⟨i0, hi0⟩,
        .cell x0 :: ((pow2IndexCells M false w_tail).map .cell ++ rest_tail)⟩ =
        some ⟨u_cells ++ [.cell x0], .valIdx ⟨j1, hj1_lt⟩,
          (pow2IndexCells M (decide (j1 = 0)) w_tail).map .cell ++ rest_tail⟩ := by
      simpa [hdec] using hstep
    have hw0' : V.cfgWeight ⟨u_cells, .valIdx ⟨i0, hi0⟩,
        .cell x0 :: ((pow2IndexCells M false w_tail).map .cell ++ rest_tail)⟩ =
        idxWeight d := by
      simpa [hdec] using hw0
    have hih_run' : V.runCfg w_tail.length
        ⟨u_cells ++ [.cell x0], .valIdx ⟨j1, hj1_lt⟩,
          (pow2IndexCells M (decide (j1 = 0)) w_tail).map .cell ++ rest_tail⟩ =
        some ⟨u_cells ++ [.cell x0] ++ (pow2IndexCells M false w_tail).map .cell,
          .valIdx j_end, rest_tail⟩ := by
      simpa [hdec] using hih_run
    refine ⟨j_end, ?_, ?_, ?_, ?_⟩
    · cases hex : exactTarget with
      | none =>
        rw [hex] at hj_eq; by_cases hwt : w_tail = [] <;> simp [j1, hwt, hex] at hj_eq ⊢ <;> exact hj_eq
      | some val =>
        rw [hex] at hj_eq; simp [j1, hex] at hj_eq ⊢; omega
    · simp only [pow2IndexCells, List.map_cons, List.cons_append, List.length_cons]
      rw [Nat.add_comm w_tail.length 1, V.runCfg_add 1 w_tail.length, V.runCfg_one, hstep',
        Option.bind_some, hih_run', List.append_assoc, List.singleton_append]
    · intro t ht0 htle
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht0)
      rw [Nat.succ_eq_add_one, Nat.add_comm t' 1, V.runCfg_add 1 t', V.runCfg_one]
      simp only [pow2IndexCells, List.map_cons, List.cons_append]
      rw [hstep', Option.bind_some]
      cases t' with
      | zero =>
        refine ⟨_, rfl, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
      | succ s =>
        have hlt_s : s + 1 ≤ w_tail.length := by simp at htle; omega
        obtain ⟨ct, hct, hp⟩ := hih_nr (s + 1) (by omega) hlt_s
        exact ⟨ct, by simpa [hdec] using hct, hp⟩
    · intro acc
      simp only [pow2IndexCells, List.map_cons, List.cons_append, List.length_cons, List.foldl_cons]
      rw [Nat.add_comm w_tail.length 1,
        runCfgProd_add V 1 w_tail.length _ _ acc (by rw [V.runCfg_one, hstep']),
        runCfgProd_one V _ _ acc hstep', hw0']
      exact hih_prod (idxWeight d * acc)

private lemma pow2_val_phase_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (w_e : List Digit) (n p : ℕ)
    (hw_e : ∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_e = target)
    (u_pref v_tail : List (Pow2Alph Digit M.Γ)) :
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    let T_val := 2 * (w_e.length + n + 2 + p) + 3
    V.runCfg T_val
      ⟨u_pref, .start,
        .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ =
      some ⟨u_pref ++ [.L], .pow2Scan .p0,
        (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ ∧
    (∀ t, 0 < t → t ≤ T_val → ∃ ct,
      V.runCfg t ⟨u_pref, .start,
        .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ = some ct ∧
      pow2Active ct) ∧
    (∀ acc, runCfgProd V T_val
      ⟨u_pref, .start,
        .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ acc =
      w_e.foldl (fun a d => idxWeight d * a) acc) := by
  intro V T_val
  have hcells := congrArg (List.map Pow2Alph.cell) (pow2ValCells_eq_canonInitCells M w_e n p)
  simp only [List.map_append, List.map_cons, List.map_nil] at hcells
  let cSep : Pow2Cell Digit M.Γ := ⟨.sepHash, M.embed none, decide (w_e = []), false, true, false⟩
  let cTally : Pow2Cell Digit M.Γ := ⟨.tally1, M.embed none, false, false, true, false⟩
  let cBang : Pow2Cell Digit M.Γ := ⟨.bang, M.blank, false, false, true, false⟩
  let cPad : Pow2Cell Digit M.Γ := ⟨.pad, M.blank, false, false, true, false⟩
  let tailAfterIdx : List (Pow2Alph Digit M.Γ) :=
    [.cell cSep] ++ (List.replicate n cTally).map .cell ++ [.cell cBang] ++
      (List.replicate p cPad).map .cell ++ .R :: v_tail
  have hcells_eq : (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail =
      (pow2IndexCells M true w_e).map .cell ++ tailAfterIdx := by
    dsimp only [tailAfterIdx]
    rw [← hcells]
    simp only [Bool.true_and, List.append_assoc, cSep, cTally, cBang, cPad]
  let cfg0 : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨u_pref, .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩
  let cfg1 : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨u_pref ++ [.L], .valIdx ⟨0, by omega⟩, (pow2IndexCells M true w_e).map .cell ++ tailAfterIdx⟩
  have hs0 : V.stepCfg cfg0 = some cfg1 := by
    dsimp only [cfg0, cfg1]
    rw [show Pow2Alph.L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail =
        .L :: ((pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail) from rfl, hcells_eq]
    simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
  have hw0 : V.cfgWeight cfg0 = 1 := by
    simp [cfg0, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
  obtain ⟨j_sep, hj_sep, hidx_r, hidx_nr, hidx_p⟩ :=
    pow2_valIdx_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      w_e 0 (by omega) (fun target hlen hex => by simpa using hw_e target hlen hex)
      (u_pref ++ [.L]) tailAfterIdx
  let cfg2 : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨u_pref ++ [.L] ++ (pow2IndexCells M true w_e).map .cell, .valIdx j_sep, tailAfterIdx⟩
  let cfg3 : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨u_pref ++ [.L] ++ (pow2IndexCells M true w_e).map .cell ++ [.cell cSep], .valTally,
      (List.replicate n cTally).map .cell ++ [.cell cBang] ++
        (List.replicate p cPad).map .cell ++ .R :: v_tail⟩
  have hdec_j : decide (j_sep.1 = 0) = decide (w_e = []) := by
    cases hex : exactTarget with
    | none =>
      rw [hex] at hj_sep
      by_cases hw0' : w_e = []
      · simp [hw0'] at hj_sep; simp [hw0', hj_sep]
      · simp [hw0'] at hj_sep; simp [hw0', hj_sep]
    | some val =>
      rcases val with ⟨target, hlen⟩
      rw [hex] at hj_sep
      have hwt := hw_e target hlen hex
      rw [hwt] at hj_sep ⊢
      by_cases hk0 : k = 0
      · subst hk0; simp [hj_sep, List.length_eq_zero_iff.mp hlen]
      · have hne : target ≠ [] := by intro h; simp [h] at hlen; exact hk0 hlen.symm
        simp [hj_sep, hlen, hk0, hne]
  have hs2 : V.stepCfg cfg2 = some cfg3 := by
    have hcond_sep : cSep.work = cSep.label.initWork M ∧ cSep.hasHead = decide (j_sep.1 = 0) ∧
        cSep.clock = false ∧ cSep.active = true ∧ cSep.matched = false := by
      refine ⟨?_, ?_, rfl, rfl, rfl⟩
      · simp [cSep, ClockLabel.initWork]
      · rw [hdec_j]
    have htail : tailAfterIdx = Pow2Alph.cell cSep ::
        (List.map Pow2Alph.cell (List.replicate n cTally) ++ [Pow2Alph.cell cBang] ++
          List.map Pow2Alph.cell (List.replicate p cPad) ++ Pow2Alph.R :: v_tail) := by
      simp [tailAfterIdx, List.append_assoc]
    dsimp only [cfg2, cfg3, V]
    rw [htail, pow2Verifier_stepCfg_cons]
    dsimp only [pow2Step]
    rw [ite_eq_left hcond_sep]
    cases hex : exactTarget with
    | none => simp [cSep, List.append_assoc]
    | some val =>
      rcases val with ⟨target, hlen⟩
      rw [hex] at hj_sep
      have hlen_w := congrArg List.length (hw_e target hlen hex)
      rw [hlen] at hlen_w
      have hnot : ¬ j_sep.1 < k := by rw [hj_sep, hlen_w]; simp
      simp [cSep, dite_eq_right hnot, List.append_assoc]
  have hw2 : V.cfgWeight cfg2 = 1 := by
    simp [cfg2, tailAfterIdx, cSep, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
  have htally : ∀ (m : ℕ) (u₀ v₀ : List (Pow2Alph Digit M.Γ)),
      V.runCfg m ⟨u₀, .valTally, (List.replicate m cTally).map .cell ++ v₀⟩ =
        some ⟨u₀ ++ (List.replicate m cTally).map .cell, .valTally, v₀⟩ ∧
      (∀ t, 0 < t → t ≤ m → ∃ ct,
        V.runCfg t ⟨u₀, .valTally, (List.replicate m cTally).map .cell ++ v₀⟩ = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V m ⟨u₀, .valTally, (List.replicate m cTally).map .cell ++ v₀⟩ acc = acc) := by
    intro m
    induction m with
    | zero => intro u₀ v₀; refine ⟨by simp; rfl, fun _ h0 hl => by omega, fun _ => rfl⟩
    | succ m ihm =>
      intro u₀ v₀
      have hs : V.stepCfg ⟨u₀, .valTally, .cell cTally :: ((List.replicate m cTally).map .cell ++ v₀)⟩ =
          some ⟨u₀ ++ [.cell cTally], .valTally, (List.replicate m cTally).map .cell ++ v₀⟩ := by
        simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, cTally, ClockLabel.initWork]
      have hw : V.cfgWeight ⟨u₀, .valTally, .cell cTally :: ((List.replicate m cTally).map .cell ++ v₀)⟩ = 1 := by
        simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
      obtain ⟨ih_r, ih_nr, ih_p⟩ := ihm (u₀ ++ [.cell cTally]) v₀
      simp only [List.replicate_succ, List.map_cons, List.cons_append]
      rw [Nat.add_comm m 1]
      obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := pow2_concat_run V pow2Active
        (by rw [V.runCfg_one]; exact hs) ih_r
        (fun acc => by rw [runCfgProd_one V _ _ _ hs, hw, one_mul]) ih_p
        (fun t ht0 htle => by
          have ht1 : t = 1 := by omega
          subst ht1
          refine ⟨_, by rw [V.runCfg_one]; exact hs, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
        ih_nr
      simpa [List.append_assoc] using And.intro hcat_r (And.intro hcat_nr hcat_p)
  have hpad : ∀ (m : ℕ) (u₀ v₀ : List (Pow2Alph Digit M.Γ)),
      V.runCfg m ⟨u₀, .valPad, (List.replicate m cPad).map .cell ++ v₀⟩ =
        some ⟨u₀ ++ (List.replicate m cPad).map .cell, .valPad, v₀⟩ ∧
      (∀ t, 0 < t → t ≤ m → ∃ ct,
        V.runCfg t ⟨u₀, .valPad, (List.replicate m cPad).map .cell ++ v₀⟩ = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V m ⟨u₀, .valPad, (List.replicate m cPad).map .cell ++ v₀⟩ acc = acc) := by
    intro m
    induction m with
    | zero => intro u₀ v₀; refine ⟨by simp; rfl, fun _ h0 hl => by omega, fun _ => rfl⟩
    | succ m ihm =>
      intro u₀ v₀
      have hs : V.stepCfg ⟨u₀, .valPad, .cell cPad :: ((List.replicate m cPad).map .cell ++ v₀)⟩ =
          some ⟨u₀ ++ [.cell cPad], .valPad, (List.replicate m cPad).map .cell ++ v₀⟩ := by
        simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, cPad, ClockLabel.initWork]
      have hw : V.cfgWeight ⟨u₀, .valPad, .cell cPad :: ((List.replicate m cPad).map .cell ++ v₀)⟩ = 1 := by
        simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
      obtain ⟨ih_r, ih_nr, ih_p⟩ := ihm (u₀ ++ [.cell cPad]) v₀
      simp only [List.replicate_succ, List.map_cons, List.cons_append]
      rw [Nat.add_comm m 1]
      obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := pow2_concat_run V pow2Active
        (by rw [V.runCfg_one]; exact hs) ih_r
        (fun acc => by rw [runCfgProd_one V _ _ _ hs, hw, one_mul]) ih_p
        (fun t ht0 htle => by
          have ht1 : t = 1 := by omega
          subst ht1
          refine ⟨_, by rw [V.runCfg_one]; exact hs, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
        ih_nr
      simpa [List.append_assoc] using And.intro hcat_r (And.intro hcat_nr hcat_p)
  let u_all := u_pref ++ [.L] ++ (pow2CanonInitCells M w_e n p).map .cell
  have hu_all : u_all = u_pref ++ [.L] ++ (pow2IndexCells M true w_e).map .cell ++ [.cell cSep] ++
      (List.replicate n cTally).map .cell ++ [.cell cBang] ++ (List.replicate p cPad).map .cell := by
    dsimp only [u_all]
    rw [← hcells]
    simp only [cSep, cTally, cBang, cPad, Bool.true_and, List.append_assoc]
  obtain ⟨ht_r, ht_nr, ht_p⟩ := htally n
    (u_pref ++ [.L] ++ (pow2IndexCells M true w_e).map .cell ++ [.cell cSep])
    ([.cell cBang] ++ (List.replicate p cPad).map .cell ++ .R :: v_tail)
  let cfg_after_tally : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨u_pref ++ [.L] ++ (pow2IndexCells M true w_e).map .cell ++ [.cell cSep] ++ (List.replicate n cTally).map .cell,
      .valTally, [.cell cBang] ++ (List.replicate p cPad).map .cell ++ .R :: v_tail⟩
  let cfg_after_bang : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨u_pref ++ [.L] ++ (pow2IndexCells M true w_e).map .cell ++ [.cell cSep] ++
        (List.replicate n cTally).map .cell ++ [.cell cBang],
      .valPad, (List.replicate p cPad).map .cell ++ .R :: v_tail⟩
  have hs_bang : V.stepCfg cfg_after_tally = some cfg_after_bang := by
    simp [cfg_after_tally, cfg_after_bang, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step,
      cBang, ClockLabel.initWork, List.append_assoc]
  have hw_bang : V.cfgWeight cfg_after_tally = 1 := by
    simp [cfg_after_tally, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
  obtain ⟨hp_r, hp_nr, hp_p⟩ := hpad p
    (u_pref ++ [.L] ++ (pow2IndexCells M true w_e).map .cell ++ [.cell cSep] ++
      (List.replicate n cTally).map .cell ++ [.cell cBang])
    (.R :: v_tail)
  have hrew_ne : pow2CanonInitCells M w_e n p ≠ [] := by
    intro h; have := congrArg List.length h
    simp only [List.length_nil] at this
    rw [pow2CanonInitCells_length] at this; omega
  obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
    pow2_rewind_from_R M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      .valPad .valRewind (by simp [pow2Step]) (by simp [pow2Weight]) (Or.inl rfl)
      u_pref (pow2CanonInitCells M w_e n p) hrew_ne v_tail
  let cfg_rewL : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨u_pref, .valRewind, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩
  let cfg_pow2 : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨u_pref ++ [.L], .pow2Scan .p0, (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩
  have hs_rewL : V.stepCfg cfg_rewL = some cfg_pow2 := by
    simp [cfg_rewL, cfg_pow2, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
  have hw_rewL : V.cfgWeight cfg_rewL = 1 := by
    simp [cfg_rewL, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
  have ht_bang : V.runCfg (n + 1) cfg3 = some cfg_after_bang ∧
      (∀ t, 0 < t → t ≤ n + 1 → ∃ ct, V.runCfg t cfg3 = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V (n + 1) cfg3 acc = acc) := by
    refine pow2_concat_run V pow2Active ?_ (by rw [V.runCfg_one]; exact hs_bang) ?_
      (fun acc => by rw [runCfgProd_one V _ _ _ hs_bang, hw_bang, one_mul]) ?_ ?_
    · simpa [cfg3, cfg_after_tally, List.append_assoc] using ht_r
    · intro acc; simpa [cfg3, List.append_assoc] using ht_p acc
    · intro t ht0 htle; simpa [cfg3, List.append_assoc] using ht_nr t ht0 htle
    · intro t ht0 htle
      have ht1 : t = 1 := by omega
      subst ht1; refine ⟨_, by rw [V.runCfg_one]; exact hs_bang, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
  have ht_pad : V.runCfg (n + 1 + p) cfg3 = some ⟨u_all, .valPad, .R :: v_tail⟩ ∧
      (∀ t, 0 < t → t ≤ n + 1 + p → ∃ ct, V.runCfg t cfg3 = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V (n + 1 + p) cfg3 acc = acc) := by
    obtain ⟨r1, r2, r3⟩ := pow2_concat_run V pow2Active ht_bang.1 hp_r ht_bang.2.2 hp_p ht_bang.2.1 hp_nr
    refine ⟨?_, r2, r3⟩
    simpa [hu_all, List.append_assoc] using r1
  have ht_rew : V.runCfg (n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1)) cfg3 = some cfg_rewL ∧
      (∀ t, 0 < t → t ≤ n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1) →
        ∃ ct, V.runCfg t cfg3 = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V (n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1)) cfg3 acc = acc) := by
    refine pow2_concat_run V pow2Active ht_pad.1 ?_ ht_pad.2.2 ?_ ht_pad.2.1 ?_
    · simpa [u_all, cfg_rewL, List.append_assoc] using hrew_r
    · intro acc; simpa [u_all, List.append_assoc] using hrew_p acc
    · intro t ht0 htle
      by_cases ht_last : t = (pow2CanonInitCells M w_e n p).length + 1
      · subst ht_last
        refine ⟨cfg_rewL, by simpa [u_all, cfg_rewL, List.append_assoc] using hrew_r,
          ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
      · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t ht0 (by omega)
        refine ⟨ct, by simpa [u_all, List.append_assoc] using hct, ?_⟩
        refine ⟨fun h => (by rw [hst] at h; cases h), fun h => (by rw [hst] at h; cases h.1)⟩
  have ht_pow2 : V.runCfg (n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1) + 1) cfg3 =
      some cfg_pow2 ∧
      (∀ t, 0 < t → t ≤ n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1) + 1 →
        ∃ ct, V.runCfg t cfg3 = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V (n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1) + 1) cfg3 acc = acc) := by
    refine pow2_concat_run V pow2Active ht_rew.1 (by rw [V.runCfg_one]; exact hs_rewL)
      ht_rew.2.2 (fun acc => by rw [runCfgProd_one V _ _ _ hs_rewL, hw_rewL, one_mul])
      ht_rew.2.1 ?_
    intro t ht0 htle
    have ht1 : t = 1 := by omega
    subst ht1; refine ⟨_, by rw [V.runCfg_one]; exact hs_rewL, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
  have ht_from2 : V.runCfg (1 + (n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1) + 1)) cfg2 =
      some cfg_pow2 ∧
      (∀ t, 0 < t → t ≤ 1 + (n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1) + 1) →
        ∃ ct, V.runCfg t cfg2 = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V (1 + (n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1) + 1)) cfg2 acc = acc) := by
    refine pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hs2) ht_pow2.1
      (fun acc => by rw [runCfgProd_one V _ _ _ hs2, hw2, one_mul]) ht_pow2.2.2
      (fun t ht0 htle => by
        have ht1 : t = 1 := by omega
        subst ht1; refine ⟨_, by rw [V.runCfg_one]; exact hs2, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
      ht_pow2.2.1
  have hlen_canon : (pow2CanonInitCells M w_e n p).length = w_e.length + n + 2 + p :=
    pow2CanonInitCells_length M w_e n p
  have htime_eq : T_val = 1 + w_e.length + (1 + (n + 1 + p + ((pow2CanonInitCells M w_e n p).length + 1) + 1)) := by
    dsimp only [T_val]; rw [hlen_canon]; omega
  rw [htime_eq]
  have h12 : V.runCfg (1 + w_e.length) cfg0 = some cfg2 ∧
      (∀ t, 0 < t → t ≤ 1 + w_e.length → ∃ ct, V.runCfg t cfg0 = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V (1 + w_e.length) cfg0 acc = w_e.foldl (fun a d => idxWeight d * a) acc) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [V.runCfg_add 1 w_e.length, V.runCfg_one, hs0, Option.bind_some]; exact hidx_r
    · intro t ht0 htle
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht0)
      rw [Nat.succ_eq_add_one, Nat.add_comm t' 1, V.runCfg_add 1 t', V.runCfg_one, hs0, Option.bind_some]
      cases t' with
      | zero => exact ⟨_, rfl, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
      | succ s => exact hidx_nr (s + 1) (by omega) (by omega)
    · intro acc
      rw [runCfgProd_add V 1 w_e.length cfg0 cfg1 acc (by rw [V.runCfg_one, hs0]),
        runCfgProd_one V cfg0 cfg1 acc hs0, hw0, one_mul]
      exact hidx_p acc
  refine ⟨?_, ?_, ?_⟩
  · rw [V.runCfg_add, h12.1, Option.bind_some]; exact ht_from2.1
  · intro t ht0 htle
    by_cases h : t ≤ 1 + w_e.length
    · exact h12.2.1 t ht0 h
    · obtain ⟨ct, hct, hp⟩ := ht_from2.2.1 (t - (1 + w_e.length)) (by omega) (by omega)
      refine ⟨ct, ?_, hp⟩
      rw [show t = (1 + w_e.length) + (t - (1 + w_e.length)) by omega,
        V.runCfg_add, h12.1, Option.bind_some]
      exact hct
  · intro acc
    rw [runCfgProd_add V (1 + w_e.length) _ _ _ acc h12.1, h12.2.2, ht_from2.2.2]

/-! #### 5.2 Stage 1.5 (`Pow2` Capacity Check) -/

private def pow2FlipCell {Digit Γ : Type} (p : Pow2Parity) (c : Pow2Cell Digit Γ) :
    Pow2Parity × Pow2Cell Digit Γ :=
  if c.active = false then (p, c)
  else match p with
    | .p0 => (.p1, c)
    | .p1 => (.pEven, { c with active := false })
    | .pEven => (.pOdd, c)
    | .pOdd => (.pEven, { c with active := false })

private def pow2ScanPass {Digit Γ : Type} :
    Pow2Parity → List (Pow2Cell Digit Γ) → Pow2Parity × List (Pow2Cell Digit Γ)
  | p, [] => (p, [])
  | p, c :: cs =>
    let (p', c') := pow2FlipCell p c
    let (p'', cs') := pow2ScanPass p' cs
    (p'', c' :: cs')

private lemma pow2ScanPass_length {Digit Γ : Type} :
    ∀ (p : Pow2Parity) (cells : List (Pow2Cell Digit Γ)),
      (pow2ScanPass p cells).2.length = cells.length
  | _, [] => rfl
  | p, c :: cs => by simp [pow2ScanPass, pow2ScanPass_length (pow2FlipCell p c).1 cs]

private def pow2ExpectedOut : Pow2Parity → ℕ → Pow2Parity
  | .p0, 0 => .p0
  | .p0, 1 => .p1
  | .p0, n + 2 => if n % 2 = 0 then .pEven else .pOdd
  | .p1, 0 => .p1
  | .p1, n + 1 => if n % 2 = 0 then .pEven else .pOdd
  | .pEven, n => if n % 2 = 0 then .pEven else .pOdd
  | .pOdd, n => if n % 2 = 0 then .pOdd else .pEven

private lemma pow2ScanPass_spec {Digit Γ : Type} :
    ∀ (p : Pow2Parity) (cells : List (Pow2Cell Digit Γ)),
      (pow2ScanPass p cells).1 = pow2ExpectedOut p (cells.countP (fun c => c.active)) ∧
      (pow2ScanPass p cells).2.countP (fun c => c.active) =
        (if p = .p0 ∨ p = .pEven then (cells.countP (fun c => c.active) + 1) / 2
         else cells.countP (fun c => c.active) / 2) ∧
      (pow2ScanPass p cells).2.length = cells.length ∧
      (∀ i (hi : i < (pow2ScanPass p cells).2.length),
        let c' := (pow2ScanPass p cells).2[i]'hi
        let c := cells[i]'(by rw [← pow2ScanPass_length p cells]; exact hi)
        c'.label = c.label ∧ c'.work = c.work ∧ c'.hasHead = c.hasHead ∧
        c'.clock = c.clock ∧ c'.matched = c.matched) ∧
      ((p = .p0 ∧ cells.countP (fun c => c.active) = 1) → (pow2ScanPass p cells).2 = cells) := by
  intro p cells
  induction cells generalizing p with
  | nil =>
    simp [pow2ScanPass]
    cases p <;> simp [pow2ExpectedOut]
  | cons c cs ih =>
    by_cases ha : c.active = true
    · have hcnt_cons : (c :: cs).countP (fun x => x.active) = cs.countP (fun x => x.active) + 1 := by
        simp [ha]
      cases p with
      | p0 =>
        obtain ⟨hp1, hc1, hlen1, hget1, _⟩ := ih .p1
        have hflip : pow2FlipCell .p0 c = (.p1, c) := by simp [pow2FlipCell, ha]
        simp only [pow2ScanPass, hflip]
        refine ⟨?_, ?_, by simpa using hlen1, ?_, ?_⟩
        · rcases hcs : cs.countP (fun x => x.active) with _ | _ | m <;>
            simp [pow2ExpectedOut, hcnt_cons, hcs] at hp1 ⊢ <;> exact hp1
        · simp [ha] at hc1 ⊢; omega
        · intro i hi
          cases i with
          | zero => simp
          | succ i => simp only [List.getElem_cons_succ]; exact hget1 i (by simpa [pow2ScanPass, hflip] using hi)
        · rintro ⟨_, h1⟩
          have hcs0 : cs.countP (fun x => x.active) = 0 := by omega
          have hcs_false : ∀ x ∈ cs, x.active = false := by
            intro x hx
            by_contra hx1
            have hxt : x.active = true := Bool.eq_true_of_not_eq_false (by simpa using hx1)
            have hpos : 0 < cs.countP (fun y => y.active) :=
              List.countP_pos_iff.mpr ⟨x, hx, by simp [hxt]⟩
            omega
          have hid : ∀ cs' : List (Pow2Cell Digit Γ),
              (∀ x ∈ cs', x.active = false) → (pow2ScanPass .p1 cs').2 = cs' := by
            intro cs' hff
            induction cs' with
            | nil => rfl
            | cons y ys ihy =>
              have hy : y.active = false := hff y (by simp)
              simp [pow2ScanPass, pow2FlipCell, hy, ihy (fun z hz => hff z (by simp [hz]))]
          simp [hid cs hcs_false]
      | p1 =>
        let c' : Pow2Cell Digit Γ := { c with active := false }
        obtain ⟨hp1, hc1, hlen1, hget1, _⟩ := ih .pEven
        have hflip : pow2FlipCell .p1 c = (.pEven, c') := by simp [pow2FlipCell, ha, c']
        simp only [pow2ScanPass, hflip]
        refine ⟨?_, ?_, by simpa using hlen1, ?_, by rintro ⟨h, _⟩; cases h⟩
        · rcases hcs : cs.countP (fun x => x.active) with _ | m <;>
            simp [pow2ExpectedOut, hcnt_cons, hcs] at hp1 ⊢
          · exact hp1
          · rw [hp1]
        · simp [ha, c'] at hc1 ⊢; omega
        · intro i hi
          cases i with
          | zero => simp [c']
          | succ i => simp only [List.getElem_cons_succ]; exact hget1 i (by simpa [pow2ScanPass, hflip] using hi)
      | pEven =>
        obtain ⟨hp1, hc1, hlen1, hget1, _⟩ := ih .pOdd
        have hflip : pow2FlipCell .pEven c = (.pOdd, c) := by simp [pow2FlipCell, ha]
        simp only [pow2ScanPass, hflip]
        refine ⟨?_, ?_, by simpa using hlen1, ?_, by rintro ⟨h, _⟩; cases h⟩
        · rw [hcnt_cons]; simp only [pow2ExpectedOut] at hp1 ⊢; rw [hp1]
          cases hpar : (cs.countP (fun x => x.active)) % 2 <;> simp <;> omega
        · simp [ha] at hc1 ⊢; omega
        · intro i hi
          cases i with
          | zero => simp
          | succ i => simp only [List.getElem_cons_succ]; exact hget1 i (by simpa [pow2ScanPass, hflip] using hi)
      | pOdd =>
        let c' : Pow2Cell Digit Γ := { c with active := false }
        obtain ⟨hp1, hc1, hlen1, hget1, _⟩ := ih .pEven
        have hflip : pow2FlipCell .pOdd c = (.pEven, c') := by simp [pow2FlipCell, ha, c']
        simp only [pow2ScanPass, hflip]
        refine ⟨?_, ?_, by simpa using hlen1, ?_, by rintro ⟨h, _⟩; cases h⟩
        · rw [hcnt_cons]; simp only [pow2ExpectedOut] at hp1 ⊢; rw [hp1]
          cases hpar : (cs.countP (fun x => x.active)) % 2 <;> simp <;> omega
        · simp [ha, c'] at hc1 ⊢; omega
        · intro i hi
          cases i with
          | zero => simp [c']
          | succ i => simp only [List.getElem_cons_succ]; exact hget1 i (by simpa [pow2ScanPass, hflip] using hi)
    · have haf : c.active = false := Bool.eq_false_of_not_eq_true ha
      obtain ⟨hp1, hc1, hlen1, hget1, heq1⟩ := ih p
      have hflip : pow2FlipCell p c = (p, c) := by simp [pow2FlipCell, haf]
      have hcnt_cons : (c :: cs).countP (fun x => x.active) = cs.countP (fun x => x.active) := by
        simp [haf]
      simp only [pow2ScanPass, hflip]
      refine ⟨by simpa [hcnt_cons] using hp1, ?_, by simpa using hlen1, ?_, ?_⟩
      · simp only [List.countP_cons, haf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hcnt_cons]
        exact hc1
      · intro i hi
        cases i with
        | zero => simp
        | succ i => simp only [List.getElem_cons_succ]; exact hget1 i (by simpa using hi)
      · intro ⟨hp0, h1⟩
        rw [heq1 ⟨hp0, by omega⟩]

private lemma pow2_scan_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (p : Pow2Parity) (cells : List (Pow2Cell Digit M.Γ))
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    let res := pow2ScanPass p cells
    V.runCfg cells.length ⟨u₀, .pow2Scan p, cells.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀ ++ res.2.map .cell, .pow2Scan res.1, .R :: v_tail⟩ ∧
    (∀ t, 0 < t → t ≤ cells.length → ∃ ct,
      V.runCfg t ⟨u₀, .pow2Scan p, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
    (∀ acc, runCfgProd V cells.length ⟨u₀, .pow2Scan p, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
  intro V res
  induction cells generalizing p u₀ with
  | nil => refine ⟨by simp [res, pow2ScanPass]; rfl, fun _ h0 hl => by simp at hl; omega, fun _ => rfl⟩
  | cons c cs ih =>
    let p' := (pow2FlipCell p c).1
    let c' := (pow2FlipCell p c).2
    have hstep : V.stepCfg ⟨u₀, .pow2Scan p, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
        some ⟨u₀ ++ [.cell c'], .pow2Scan p', cs.map .cell ++ .R :: v_tail⟩ := by
      dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, p', c', pow2FlipCell]
      by_cases ha : c.active = false
      · simp [ha]
      · simp only [ha]; cases p <;> rfl
    have hw : V.cfgWeight ⟨u₀, .pow2Scan p, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
      simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
    obtain ⟨ih_r, ih_nr, ih_p⟩ := ih p' (u₀ ++ [.cell c'])
    simp only [List.length_cons, List.map_cons, List.cons_append]
    rw [Nat.add_comm cs.length 1]
    obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := pow2_concat_run V pow2Active
      (by rw [V.runCfg_one]; exact hstep) ih_r
      (fun acc => by rw [runCfgProd_one V _ _ _ hstep, hw, one_mul]) ih_p
      (fun t ht0 htle => by
        have ht1 : t = 1 := by omega
        subst ht1; refine ⟨_, by rw [V.runCfg_one]; exact hstep, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
      ih_nr
    refine ⟨?_, hcat_nr, hcat_p⟩
    dsimp only [res, pow2ScanPass]
    simpa [p', c', List.append_assoc] using hcat_r

private lemma pow2_pow2_phase {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (a : ℕ) (cells : List (Pow2Cell Digit M.Γ)),
      cells.length ≥ 1 →
      cells.countP (fun c => c.active) = a →
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (∀ (j : ℕ), a = 2 ^ j →
        ∃ (t_pow2 : ℕ) (cells' : List (Pow2Cell Digit M.Γ)) (_ : cells'.length = cells.length),
          (∀ i (hi : i < cells'.length),
            let c' := cells'[i]'hi
            let c := cells[i]'(by omega)
            c'.label = c.label ∧ c'.work = c.work ∧ c'.hasHead = c.hasHead ∧
            c'.clock = c.clock ∧ c'.matched = c.matched) ∧
          V.runCfg t_pow2 ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], if M.start = M.accept then .majFindZero else .clockSeek M.start,
              cells'.map .cell ++ .R :: v_tail⟩ ∧
          (∀ t, 0 < t → t ≤ t_pow2 → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
            pow2Active ct) ∧
          (∀ acc, runCfgProd V t_pow2
            ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ acc = acc)) ∧
      ((¬ ∃ j : ℕ, a = 2 ^ j) →
        ¬ pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro cells hlen ha V
    have hc_ne : cells ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨h_out, h_cnt, h_len, h_fields, _⟩ := pow2ScanPass_spec .p0 cells
    obtain ⟨hscan_r, hscan_nr, hscan_p⟩ :=
      pow2_scan_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv .p0 cells (u₀ ++ [.L]) v_tail
    rw [ha] at h_out h_cnt
    constructor
    · intro j hj
      cases j with
      | zero =>
        have ha1 : a = 1 := by simpa using hj
        rw [ha1] at h_out
        simp only [pow2ExpectedOut] at h_out
        obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
          pow2_rewind_from_R M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            (.pow2Scan .p1) .pow2DoneRewind (by simp [pow2Step]) (by simp [pow2Weight])
            (Or.inr (Or.inr (Or.inl rfl))) u₀ (pow2ScanPass .p0 cells).2
            (by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [h_len] at this; omega) v_tail
        let c_doneL : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀, .pow2DoneRewind, .L :: (pow2ScanPass .p0 cells).2.map .cell ++ .R :: v_tail⟩
        let c_sim : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀ ++ [.L], if M.start = M.accept then .majFindZero else .clockSeek M.start,
            (pow2ScanPass .p0 cells).2.map .cell ++ .R :: v_tail⟩
        have hs_doneL : V.stepCfg c_doneL = some c_sim := by
          simp [c_doneL, c_sim, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hw_doneL : V.cfgWeight c_doneL = 1 := by
          simp [c_doneL, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        have hscan_r' : V.runCfg cells.length ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L] ++ (pow2ScanPass .p0 cells).2.map .cell, .pow2Scan .p1, .R :: v_tail⟩ := by
          simpa [h_out] using hscan_r
        have hstep1 : V.runCfg (cells.length + ((pow2ScanPass .p0 cells).2.length + 1))
            ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some c_doneL ∧
            (∀ t, 0 < t → t ≤ cells.length + ((pow2ScanPass .p0 cells).2.length + 1) →
              ∃ ct, V.runCfg t ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
            (∀ acc, runCfgProd V (cells.length + ((pow2ScanPass .p0 cells).2.length + 1))
              ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
          refine pow2_concat_run V pow2Active hscan_r' ?_ hscan_p hrew_p hscan_nr ?_
          · simpa [c_doneL, List.append_assoc] using hrew_r
          · intro t ht0 htle
            by_cases ht_last : t = (pow2ScanPass .p0 cells).2.length + 1
            · subst ht_last
              refine ⟨c_doneL, by simpa [c_doneL, List.append_assoc] using hrew_r,
                ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
            · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t ht0 (by omega)
              refine ⟨ct, by simpa [List.append_assoc] using hct, ?_⟩
              dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
        obtain ⟨hfin_r, hfin_nr, hfin_p⟩ := pow2_concat_run V pow2Active
          hstep1.1 (by rw [V.runCfg_one]; exact hs_doneL)
          hstep1.2.2 (fun acc => by rw [runCfgProd_one V _ _ _ hs_doneL, hw_doneL, one_mul])
          hstep1.2.1 (fun t ht0 htle => by
            have ht1 : t = 1 := by omega
            subst ht1
            refine ⟨_, by rw [V.runCfg_one]; exact hs_doneL, ⟨?_, ?_⟩⟩
            · intro h; dsimp only [c_sim] at h; split_ifs at h
            · intro h; dsimp only [c_sim] at h; split_ifs at h <;> cases h.1)
        exact ⟨cells.length + ((pow2ScanPass .p0 cells).2.length + 1) + 1,
          (pow2ScanPass .p0 cells).2, h_len, h_fields, hfin_r, hfin_nr, hfin_p⟩
      | succ j =>
        have ha_ge : a ≥ 2 := by
          have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
          rw [hj, pow_succ]; omega
        have ha_even : (a - 2) % 2 = 0 := by
          rw [hj, pow_succ]; omega
        obtain ⟨m, hm⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
        have hm_par : m % 2 = 0 := by rw [hm] at ha_even; simpa using ha_even
        have h_out_even : (pow2ScanPass .p0 cells).1 = .pEven := by
          rw [h_out, hm]; simp [pow2ExpectedOut, hm_par]
        have h_cnt_half : (pow2ScanPass .p0 cells).2.countP (fun c => c.active) = 2 ^ j := by
          rw [h_cnt]; simp only [true_or, ↓reduceIte]; rw [hj, pow_succ]; omega
        have h_half_lt : 2 ^ j < a := by rw [hj, pow_succ]; omega
        obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
          pow2_rewind_from_R M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            (.pow2Scan .pEven) .pow2Rewind (by simp [pow2Step]) (by simp [pow2Weight])
            (Or.inr (Or.inl rfl)) u₀ (pow2ScanPass .p0 cells).2
            (by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [h_len] at this; omega) v_tail
        let c_rewL : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀, .pow2Rewind, .L :: (pow2ScanPass .p0 cells).2.map .cell ++ .R :: v_tail⟩
        let c_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀ ++ [.L], .pow2Scan .p0, (pow2ScanPass .p0 cells).2.map .cell ++ .R :: v_tail⟩
        have hs_rewL : V.stepCfg c_rewL = some c_next := by
          simp [c_rewL, c_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hw_rewL : V.cfgWeight c_rewL = 1 := by
          simp [c_rewL, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        have hscan_r' : V.runCfg cells.length ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L] ++ (pow2ScanPass .p0 cells).2.map .cell, .pow2Scan .pEven, .R :: v_tail⟩ := by
          simpa [h_out_even] using hscan_r
        have hstep1 : V.runCfg (cells.length + ((pow2ScanPass .p0 cells).2.length + 1))
            ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some c_rewL ∧
            (∀ t, 0 < t → t ≤ cells.length + ((pow2ScanPass .p0 cells).2.length + 1) →
              ∃ ct, V.runCfg t ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
            (∀ acc, runCfgProd V (cells.length + ((pow2ScanPass .p0 cells).2.length + 1))
              ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
          refine pow2_concat_run V pow2Active hscan_r' ?_ hscan_p hrew_p hscan_nr ?_
          · simpa [c_rewL, List.append_assoc] using hrew_r
          · intro t ht0 htle
            by_cases ht_last : t = (pow2ScanPass .p0 cells).2.length + 1
            · subst ht_last
              refine ⟨c_rewL, by simpa [c_rewL, List.append_assoc] using hrew_r,
                ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
            · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t ht0 (by omega)
              refine ⟨ct, by simpa [List.append_assoc] using hct, ?_⟩
              dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
        have hpass : V.runCfg (cells.length + ((pow2ScanPass .p0 cells).2.length + 1) + 1)
            ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some c_next ∧
            (∀ t, 0 < t → t ≤ cells.length + ((pow2ScanPass .p0 cells).2.length + 1) + 1 →
              ∃ ct, V.runCfg t ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
            (∀ acc, runCfgProd V (cells.length + ((pow2ScanPass .p0 cells).2.length + 1) + 1)
              ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
          refine pow2_concat_run V pow2Active hstep1.1 (by rw [V.runCfg_one]; exact hs_rewL)
            hstep1.2.2 (fun acc => by rw [runCfgProd_one V _ _ _ hs_rewL, hw_rewL, one_mul])
            hstep1.2.1 (fun t ht0 htle => by
              have ht1 : t = 1 := by omega
              subst ht1
              refine ⟨_, by rw [V.runCfg_one]; exact hs_rewL, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
        obtain ⟨t_ih, cells', hc'_len, hc'_fields, hih_r, hih_nr, hih_p⟩ :=
          (ih (2 ^ j) h_half_lt (pow2ScanPass .p0 cells).2 (by omega) h_cnt_half).1 j rfl
        obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := pow2_concat_run V pow2Active
          hpass.1 hih_r hpass.2.2 hih_p hpass.2.1 hih_nr
        refine ⟨_, cells', by rw [hc'_len, h_len], ?_, hcat_r, hcat_nr, hcat_p⟩
        intro i hi
        have hi1 : i < (pow2ScanPass .p0 cells).2.length := by rw [← hc'_len]; exact hi
        have hf1 := h_fields i hi1
        have hf2 := hc'_fields i hi
        exact ⟨hf2.1.trans hf1.1, hf2.2.1.trans hf1.2.1, hf2.2.2.1.trans hf1.2.2.1,
          hf2.2.2.2.1.trans hf1.2.2.2.1, hf2.2.2.2.2.trans hf1.2.2.2.2⟩
    · intro hnotpow
      rcases eq_or_ne a 0 with rfl | ha0
      · simp only [pow2ExpectedOut] at h_out
        have hhalt : V.stepCfg ⟨u₀ ++ [.L] ++ (pow2ScanPass .p0 cells).2.map .cell,
            .pow2Scan (pow2ScanPass .p0 cells).1, .R :: v_tail⟩ = none := by
          rw [h_out]; simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        exact pow2_reachReset_det_halt M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          hscan_r hhalt (fun s hs => by
            cases s with
            | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
            | succ s' =>
              obtain ⟨ct, hct, hact⟩ := hscan_nr (s' + 1) (by omega) hs
              exact ⟨ct, hct, hact.2⟩)
      · have ha1 : a ≠ 1 := by intro h; exact hnotpow ⟨0, by simpa using h⟩
        have ha_ge : a ≥ 2 := by omega
        obtain ⟨m, hm⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
        by_cases hodd : m % 2 = 1
        · have h_out_odd : (pow2ScanPass .p0 cells).1 = .pOdd := by
            rw [h_out, hm]; simp [pow2ExpectedOut, hodd]
          have hhalt : V.stepCfg ⟨u₀ ++ [.L] ++ (pow2ScanPass .p0 cells).2.map .cell,
              .pow2Scan (pow2ScanPass .p0 cells).1, .R :: v_tail⟩ = none := by
            rw [h_out_odd]; simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
          exact pow2_reachReset_det_halt M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            hscan_r hhalt (fun s hs => by
              cases s with
              | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
              | succ s' =>
                obtain ⟨ct, hct, hact⟩ := hscan_nr (s' + 1) (by omega) hs
                exact ⟨ct, hct, hact.2⟩)
        · have heven : m % 2 = 0 := by omega
          have h_out_even : (pow2ScanPass .p0 cells).1 = .pEven := by
            rw [h_out, hm]; simp [pow2ExpectedOut, heven]
          have h_cnt_half : (pow2ScanPass .p0 cells).2.countP (fun c => c.active) = (m + 2) / 2 := by
            rw [h_cnt]; simp [hm]; omega
          have h_notpow_half : ¬ ∃ j : ℕ, (m + 2) / 2 = 2 ^ j := by
            rintro ⟨j, hj⟩
            apply hnotpow ⟨j + 1, ?_⟩
            rw [hm, pow_succ]; omega
          have h_half_lt : (m + 2) / 2 < a := by rw [hm]; omega
          obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
            pow2_rewind_from_R M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
              (.pow2Scan .pEven) .pow2Rewind (by simp [pow2Step]) (by simp [pow2Weight])
              (Or.inr (Or.inl rfl)) u₀ (pow2ScanPass .p0 cells).2
              (by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [h_len] at this; omega) v_tail
          let c_rewL : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
            ⟨u₀, .pow2Rewind, .L :: (pow2ScanPass .p0 cells).2.map .cell ++ .R :: v_tail⟩
          let c_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
            ⟨u₀ ++ [.L], .pow2Scan .p0, (pow2ScanPass .p0 cells).2.map .cell ++ .R :: v_tail⟩
          have hs_rewL : V.stepCfg c_rewL = some c_next := by
            simp [c_rewL, c_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
          have hw_rewL : V.cfgWeight c_rewL = 1 := by
            simp [c_rewL, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          have hscan_r' : V.runCfg cells.length ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ =
              some ⟨u₀ ++ [.L] ++ (pow2ScanPass .p0 cells).2.map .cell, .pow2Scan .pEven, .R :: v_tail⟩ := by
            simpa [h_out_even] using hscan_r
          have hstep1 : V.runCfg (cells.length + ((pow2ScanPass .p0 cells).2.length + 1))
              ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some c_rewL ∧
              (∀ t, 0 < t → t ≤ cells.length + ((pow2ScanPass .p0 cells).2.length + 1) →
                ∃ ct, V.runCfg t ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
              (∀ acc, runCfgProd V (cells.length + ((pow2ScanPass .p0 cells).2.length + 1))
                ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
            refine pow2_concat_run V pow2Active hscan_r' ?_ hscan_p hrew_p hscan_nr ?_
            · simpa [c_rewL, List.append_assoc] using hrew_r
            · intro t ht0 htle
              by_cases ht_last : t = (pow2ScanPass .p0 cells).2.length + 1
              · subst ht_last
                refine ⟨c_rewL, by simpa [c_rewL, List.append_assoc] using hrew_r,
                  ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
              · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t ht0 (by omega)
                refine ⟨ct, by simpa [List.append_assoc] using hct, ?_⟩
                dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
          have hpass : V.runCfg (cells.length + ((pow2ScanPass .p0 cells).2.length + 1) + 1)
              ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some c_next ∧
              (∀ t, 0 < t → t ≤ cells.length + ((pow2ScanPass .p0 cells).2.length + 1) + 1 →
                ∃ ct, V.runCfg t ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) := by
            obtain ⟨r1, r2, _⟩ := pow2_concat_run V pow2Active hstep1.1 (by rw [V.runCfg_one]; exact hs_rewL)
              hstep1.2.2 (fun acc => by rw [runCfgProd_one V _ _ _ hs_rewL, hw_rewL, one_mul])
              hstep1.2.1 (fun t ht0 htle => by
                have ht1 : t = 1 := by omega
                subst ht1
                refine ⟨_, by rw [V.runCfg_one]; exact hs_rewL, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
            exact ⟨r1, r2⟩
          intro hreach
          have hreach' := pow2_reachReset_det_skip M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            hpass.1 (fun s hs => by
              cases s with
              | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
              | succ s' =>
                obtain ⟨ct, hct, hact⟩ := hpass.2 (s' + 1) (by omega) (by omega)
                exact ⟨ct, hct, hact.2⟩)
            hreach
          exact (ih ((m + 2) / 2) h_half_lt (pow2ScanPass .p0 cells).2 (by omega) h_cnt_half).2
            h_notpow_half hreach'

/-! #### 5.3 Stage 2 (`Clock` + TM Simulation) -/

private lemma oneSidedTM_accept_unique {Γ₀ : Type} (M : OneSidedTM Γ₀) (cfg : M.Cfg) :
    ∀ t₁ t₂ c₁ c₂, M.runSteps t₁ cfg = some c₁ → c₁.state = M.accept →
      M.runSteps t₂ cfg = some c₂ → c₂.state = M.accept → t₁ = t₂ := by
  intro t₁
  induction t₁ generalizing cfg with
  | zero =>
    intro t₂ c₁ c₂ h1 hs1 h2 hs2
    simp only [OneSidedTM.runSteps, Option.some.injEq] at h1
    subst h1
    cases t₂ with
    | zero => rfl
    | succ t₂ =>
      simp only [OneSidedTM.runSteps] at h2
      have hhalt : M.stepCfg cfg = none := by
        simp [OneSidedTM.stepCfg, hs1, M.accept_halts]
      rw [hhalt] at h2; simp at h2
  | succ t₁ ih =>
    intro t₂ c₁ c₂ h1 hs1 h2 hs2
    cases t₂ with
    | zero =>
      simp only [OneSidedTM.runSteps, Option.some.injEq] at h2
      subst h2
      simp only [OneSidedTM.runSteps] at h1
      have hhalt : M.stepCfg cfg = none := by
        simp [OneSidedTM.stepCfg, hs2, M.accept_halts]
      rw [hhalt] at h1; simp at h1
    | succ t₂ =>
      simp only [OneSidedTM.runSteps] at h1 h2
      cases hs : M.stepCfg cfg with
      | none => rw [hs] at h1; simp at h1
      | some cfg' =>
        rw [hs, Option.bind_some] at h1 h2
        exact congrArg Nat.succ (ih cfg' t₂ c₁ c₂ h1 hs1 h2 hs2)

private lemma pow2_u₀L_cells_getLast {Digit Γ : Type} (u₀ : List (Pow2Alph Digit Γ))
    (p₀ : List (Pow2Cell Digit Γ)) (z : Pow2Cell Digit Γ)
    (hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell ≠ []) :
    (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).getLast hne =
      Pow2Alph.cell z := by
  have heq : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell =
      (u₀ ++ [Pow2Alph.L] ++ p₀.map Pow2Alph.cell) ++ [Pow2Alph.cell z] := by
    simp [List.append_assoc]
  have hcongr : ∀ (l₁ l₂ : List (Pow2Alph Digit Γ)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      l₁ = l₂ → l₁.getLast h₁ = l₂.getLast h₂ := by
    rintro l₁ l₂ h₁ h₂ rfl; rfl
  exact (hcongr _ _ hne (by simp) heq).trans (List.getLast_append_singleton _)

private lemma pow2_clockSeek_from_pref {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (q₀ : M.State) (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (cells pref : List (Pow2Cell Digit M.Γ)),
      (∀ x ∈ pref, x.clock = true) →
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (cells.countP (fun c => !c.clock) = 0 →
        V.runCfg cells.length ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀, cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (pref ++ cells).map .cell, .clockSeek q₀, .R :: v_tail⟩ ∧
        (∀ t, 0 < t → t ≤ cells.length → ∃ ct,
          V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
          pow2Active ct) ∧
        V.stepCfg ⟨u₀ ++ [.L] ++ (pref ++ cells).map .cell, .clockSeek q₀, .R :: v_tail⟩ = none) ∧
      (0 < cells.countP (fun c => !c.clock) →
        ∃ (t_ck : ℕ) (cells' : List (Pow2Cell Digit M.Γ)),
          cells'.length = (pref ++ cells).length ∧
          (∀ i (hi : i < cells'.length) (hic : i < (pref ++ cells).length),
            let c' := cells'[i]'hi
            let c := (pref ++ cells)[i]'hic
            c'.label = c.label ∧ c'.work = c.work ∧ c'.hasHead = c.hasHead ∧ c'.matched = c.matched) ∧
          cells'.countP (fun c => c.clock) = (pref ++ cells).countP (fun c => c.clock) + 1 ∧
          cells'.countP (fun c => !c.clock) + 1 = (pref ++ cells).countP (fun c => !c.clock) ∧
          V.runCfg t_ck ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], .headSeek q₀ true, cells'.map .cell ++ .R :: v_tail⟩ ∧
          (∀ t, 0 < t → t ≤ t_ck → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
            pow2Active ct) ∧
          (∀ acc, runCfgProd V t_ck
            ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀, cells.map .cell ++ .R :: v_tail⟩ acc = acc)) := by
  intro cells
  induction cells with
  | nil =>
    intro pref hpref V
    constructor
    · intro _; refine ⟨by simp [List.append_assoc]; rfl, fun _ h0 hl => by simp at hl; omega, ?_⟩
      simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
    · intro hpos; simp at hpos
  | cons c cs ih =>
    intro pref hpref V
    constructor
    · intro hzero
      have hc_true : c.clock = true := by
        by_contra h
        have hfalse : c.clock = false := Bool.eq_false_of_not_eq_true h
        simp [hfalse] at hzero
      have hcs_zero : cs.countP (fun x => !x.clock) = 0 := by
        simp only [List.countP_cons, hc_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero] at hzero
        exact hzero
      have hstep : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
          some ⟨u₀ ++ [.L] ++ (pref ++ [c]).map .cell, .clockSeek q₀, cs.map .cell ++ .R :: v_tail⟩ := by
        simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, hc_true, List.append_assoc]
      have hw : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
        simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
      have hpref' : ∀ x ∈ pref ++ [c], x.clock = true := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hpref x hx; exact hc_true
      obtain ⟨ih_r, ih_nr, ih_halt⟩ := (ih (pref ++ [c]) hpref').1 hcs_zero
      refine ⟨?_, ?_, by simpa [List.append_assoc] using ih_halt⟩
      · rw [List.length_cons, Nat.add_comm cs.length 1, V.runCfg_add 1 cs.length, V.runCfg_one,
          List.map_cons, List.cons_append, hstep, Option.bind_some]
        simpa [List.append_assoc] using ih_r
      · intro t ht0 htle
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht0)
        rw [Nat.succ_eq_add_one, Nat.add_comm t' 1, V.runCfg_add 1 t', V.runCfg_one,
          List.map_cons, List.cons_append, hstep, Option.bind_some]
        cases t' with
        | zero => exact ⟨_, rfl, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
        | succ s =>
          have hle_s : s + 1 ≤ cs.length := by simp at htle; omega
          exact ih_nr (s + 1) (by omega) hle_s
    · intro hpos
      by_cases hc : c.clock = false
      · let c' : Pow2Cell Digit M.Γ := { c with clock := true }
        rcases List.eq_nil_or_concat pref with rfl | ⟨pref₀, z, hpref_eq⟩
        · have hstep1 : V.stepCfg ⟨u₀ ++ [.L], .clockSeek q₀, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
              some ⟨u₀, .clockRewind q₀, .L :: .cell c' :: (cs.map .cell ++ .R :: v_tail)⟩ := by
            simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, hc, c']
          have hw1 : V.cfgWeight ⟨u₀ ++ [.L], .clockSeek q₀, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
            simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          have hstep2 : V.stepCfg ⟨u₀, .clockRewind q₀, .L :: .cell c' :: (cs.map .cell ++ .R :: v_tail)⟩ =
              some ⟨u₀ ++ [.L], .headSeek q₀ true, .cell c' :: (cs.map .cell ++ .R :: v_tail)⟩ := by
            simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
          have hw2 : V.cfgWeight ⟨u₀, .clockRewind q₀, .L :: .cell c' :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
            simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          refine ⟨2, c' :: cs, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi hic; cases i with | zero => simp [c'] | succ i => simp
          · simp [c', hc]
          · simp [c', hc]
          · simp only [List.map_nil, List.append_nil, List.map_cons, List.cons_append]
            rw [V.runCfg_add 1 1, V.runCfg_one, hstep1, Option.bind_some, V.runCfg_one, hstep2]
          · intro t ht0 htle
            simp only [List.map_nil, List.append_nil]
            cases t with
            | zero => omega
            | succ t =>
              cases t with
              | zero => exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
              | succ t =>
                have ht0' : t = 0 := by omega
                subst ht0'
                have ht2 : (0 : ℕ) + 1 + 1 = 1 + 1 := rfl
                rw [ht2, V.runCfg_add 1 1, V.runCfg_one, List.map_cons, List.cons_append, hstep1, Option.bind_some,
                  V.runCfg_one, hstep2]
                exact ⟨_, rfl, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
          · intro acc
            simp only [List.map_nil, List.append_nil, List.map_cons, List.cons_append]
            have ht2 : (2 : ℕ) = 1 + 1 := rfl
            have hr1 : V.runCfg 1 ⟨u₀ ++ [.L], .clockSeek q₀, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀, .clockRewind q₀, .L :: .cell c' :: (cs.map .cell ++ .R :: v_tail)⟩ := by
              rw [V.runCfg_one]; exact hstep1
            rw [ht2, runCfgProd_add V 1 1 _ _ acc hr1,
              runCfgProd_one V _ _ acc hstep1, hw1, one_mul,
              runCfgProd_one V _ _ _ hstep2, hw2, one_mul]
        · rw [List.concat_eq_append] at hpref_eq
          subst hpref_eq
          have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (pref₀ ++ [z]).map Pow2Alph.cell ≠ [] := by simp
          have hdrop : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (pref₀ ++ [z]).map Pow2Alph.cell).dropLast =
              u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref₀.map Pow2Alph.cell := by
            rw [List.map_append, List.map_singleton, ← List.append_assoc,
              List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
          have hlast : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (pref₀ ++ [z]).map Pow2Alph.cell).getLast hne = .cell z :=
            pow2_u₀L_cells_getLast u₀ pref₀ z hne
          have hstep1 : V.stepCfg ⟨u₀ ++ [.L] ++ (pref₀ ++ [z]).map .cell, .clockSeek q₀,
                .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
              some ⟨u₀ ++ [.L] ++ pref₀.map .cell, .clockRewind q₀,
                .cell z :: ((c' :: cs).map .cell ++ .R :: v_tail)⟩ := by
            dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
            rw [ite_eq_left hc]
            simp only [hne, ↓reduceDIte, hdrop, hlast, List.map_cons, List.cons_append, c']
          have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ (pref₀ ++ [z]).map .cell, .clockSeek q₀,
                .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
            simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
            pow2_rewind_cells M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
              (.clockRewind q₀) (Or.inr (Or.inr (Or.inr (Or.inl ⟨q₀, rfl⟩)))) u₀ pref₀ z
              ((c' :: cs).map .cell ++ .R :: v_tail)
          let cfg_L : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
            ⟨u₀, .clockRewind q₀, .L :: ((pref₀ ++ [z]) ++ c' :: cs).map .cell ++ .R :: v_tail⟩
          let cfg_head : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
            ⟨u₀ ++ [.L], .headSeek q₀ true, ((pref₀ ++ [z]) ++ c' :: cs).map .cell ++ .R :: v_tail⟩
          have hs_L : V.stepCfg cfg_L = some cfg_head := by
            simp [cfg_L, cfg_head, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
          have hw_L : V.cfgWeight cfg_L = 1 := by
            simp [cfg_L, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          have h12 : V.runCfg (1 + (pref₀.length + 1))
              ⟨u₀ ++ [.L] ++ (pref₀ ++ [z]).map .cell, .clockSeek q₀,
                .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = some cfg_L ∧
              (∀ t, 0 < t → t ≤ 1 + (pref₀.length + 1) →
                ∃ ct, V.runCfg t ⟨u₀ ++ [.L] ++ (pref₀ ++ [z]).map .cell, .clockSeek q₀,
                  .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = some ct ∧ pow2Active ct) ∧
              (∀ acc, runCfgProd V (1 + (pref₀.length + 1))
                ⟨u₀ ++ [.L] ++ (pref₀ ++ [z]).map .cell, .clockSeek q₀,
                  .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ acc = acc) := by
            refine pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hstep1)
              (by simpa [cfg_L, List.append_assoc] using hrew_r)
              (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul])
              (fun acc => by simpa [List.append_assoc] using hrew_p acc)
              (fun t ht0 htle => by
                have ht1 : t = 1 := by omega
                subst ht1; refine ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              (fun t ht0 htle => by
                by_cases ht_last : t = pref₀.length + 1
                · subst ht_last
                  refine ⟨cfg_L, by simpa [cfg_L, List.append_assoc] using hrew_r,
                    ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
                · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t (by omega)
                  refine ⟨ct, by simpa [List.append_assoc] using hct, ?_⟩
                  dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩)
          obtain ⟨hfin_r, hfin_nr, hfin_p⟩ := pow2_concat_run V pow2Active h12.1
            (by rw [V.runCfg_one]; exact hs_L) h12.2.2
            (fun acc => by rw [runCfgProd_one V _ _ _ hs_L, hw_L, one_mul]) h12.2.1
            (fun t ht0 htle => by
              have ht1 : t = 1 := by omega
              subst ht1; refine ⟨_, by rw [V.runCfg_one]; exact hs_L, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          refine ⟨_, (pref₀ ++ [z]) ++ c' :: cs, by simp, ?_, ?_, ?_, hfin_r, hfin_nr, hfin_p⟩
          · intro i hi hic
            by_cases hlt : i < (pref₀ ++ [z]).length
            · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]; exact ⟨rfl, rfl, rfl, rfl⟩
            · have hi_ge : (pref₀ ++ [z]).length ≤ i := Nat.le_of_not_lt hlt
              rw [List.getElem_append_right hi_ge, List.getElem_append_right hi_ge]
              simp only [List.length_append, List.length_singleton]
              rcases Nat.eq_zero_or_pos (i - (pref₀.length + 1)) with h0 | hpos_i
              · simp [h0, c']
              · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_i)
                simp [hm]
          · simp [List.countP_append, List.countP_cons, c', hc]; omega
          · simp [List.countP_append, List.countP_cons, c', hc]; omega
      · have hc_true : c.clock = true := Bool.eq_true_of_not_eq_false hc
        have hcs_pos : 0 < cs.countP (fun x => !x.clock) := by
          simpa [List.countP_cons, hc_true] using hpos
        have hpref' : ∀ x ∈ pref ++ [c], x.clock = true := by
          intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl; exact hpref x hx; exact hc_true
        have hstep1 : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀,
              .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀ ++ [.L] ++ (pref ++ [c]).map .cell, .clockSeek q₀, cs.map .cell ++ .R :: v_tail⟩ := by
          simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, hc_true, List.append_assoc]
        have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .clockSeek q₀,
              .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
          simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        obtain ⟨t_ih, cells', hc'_len, hc'_fields, hc'_ck, hc'_nck, hih_r, hih_nr, hih_p⟩ :=
          (ih (pref ++ [c]) hpref').2 hcs_pos
        rw [List.map_cons, List.cons_append]
        obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := pow2_concat_run V pow2Active
          (by rw [V.runCfg_one]; exact hstep1) hih_r
          (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul]) hih_p
          (fun t ht0 htle => by
            have ht1 : t = 1 := by omega
            subst ht1; refine ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          hih_nr
        have hassoc : pref ++ [c] ++ cs = pref ++ c :: cs := by simp
        rw [hassoc] at hc'_len hc'_fields hc'_ck hc'_nck
        exact ⟨1 + t_ih, cells', hc'_len, hc'_fields, hc'_ck, hc'_nck, hcat_r, hcat_nr, hcat_p⟩

private lemma pow2_headSeek_prefix {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (q₀ : M.State) (u₀ : List (Pow2Alph Digit M.Γ)) :
    ∀ (pref : List (Pow2Cell Digit M.Γ)) (isZero : Bool) (rest : List (Pow2Alph Digit M.Γ)),
      (∀ x ∈ pref, x.hasHead = false) →
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      V.runCfg pref.length ⟨u₀, .headSeek q₀ isZero, pref.map .cell ++ rest⟩ =
        some ⟨u₀ ++ pref.map .cell, .headSeek q₀ (if pref = [] then isZero else false), rest⟩ ∧
      (∀ t, 0 < t → t ≤ pref.length → ∃ ct,
        V.runCfg t ⟨u₀, .headSeek q₀ isZero, pref.map .cell ++ rest⟩ = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V pref.length ⟨u₀, .headSeek q₀ isZero, pref.map .cell ++ rest⟩ acc = acc) := by
  intro pref
  induction pref generalizing u₀ with
  | nil => intro isZero rest _; refine ⟨by simp [FiniteTapeMachine.runCfg], fun _ h0 hl => by simp at hl; omega, fun _ => rfl⟩
  | cons c cs ih =>
    intro isZero rest hc V
    have hc0 : c.hasHead = false := hc c (by simp)
    have hstep : V.stepCfg ⟨u₀, .headSeek q₀ isZero, .cell c :: (cs.map .cell ++ rest)⟩ =
        some ⟨u₀ ++ [.cell c], .headSeek q₀ false, cs.map .cell ++ rest⟩ := by
      simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, hc0]
    have hw : V.cfgWeight ⟨u₀, .headSeek q₀ isZero, .cell c :: (cs.map .cell ++ rest)⟩ = 1 := by
      simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
    obtain ⟨ih_r, ih_nr, ih_p⟩ := ih (u₀ ++ [.cell c]) false rest (fun x hx => hc x (by simp [hx]))
    rw [List.length_cons, Nat.add_comm cs.length 1, List.map_cons, List.cons_append]
    obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := pow2_concat_run V pow2Active
      (by rw [V.runCfg_one]; exact hstep) ih_r
      (fun acc => by rw [runCfgProd_one V _ _ _ hstep, hw, one_mul]) ih_p
      (fun t ht0 htle => by
        have ht1 : t = 1 := by omega
        subst ht1; refine ⟨_, by rw [V.runCfg_one]; exact hstep, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
      ih_nr
    have hcons_ne : (c :: cs) ≠ [] := by simp
    have hif : (if cs = [] then false else false) = false := by cases cs <;> rfl
    rw [hif] at hcat_r
    simp only [hcons_ne, ↓reduceIte, List.append_assoc] at hcat_r ⊢
    exact ⟨hcat_r, hcat_nr, hcat_p⟩

private lemma pow2_sim_one_step {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ))
    (cells : List (Pow2Cell Digit M.Γ)) (cfg : M.Cfg)
    (_hne : cfg.state ≠ M.accept)
    (hh_lt : cfg.head < cells.length)
    (hwork : ∀ i (hi : i < cells.length), (cells[i]'hi).work = cfg.tape i)
    (hhead : ∀ i (hi : i < cells.length), (cells[i]'hi).hasHead = decide (i = cfg.head))
    (hmatched : ∀ c ∈ cells, c.matched = false) :
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    (¬ pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        ⟨u₀ ++ [.L], .clockSeek cfg.state, cells.map .cell ++ .R :: v_tail⟩ ∧
      (cells.countP (fun c => !c.clock) = 0 ∨ M.stepCfg cfg = none ∨
        ∃ cfg', M.stepCfg cfg = some cfg' ∧ cfg'.head ≥ cells.length)) ∨
    (∃ (cfg' : M.Cfg) (cells' : List (Pow2Cell Digit M.Γ)) (t_step : ℕ),
      M.stepCfg cfg = some cfg' ∧
      cfg'.head < cells'.length ∧
      cells'.length = cells.length ∧
      (∀ i (hi : i < cells'.length) (hic : i < cells.length),
        let c' := cells'[i]'hi
        let c := cells[i]'hic
        c'.label = c.label ∧ c'.work = cfg'.tape i ∧ c'.hasHead = decide (i = cfg'.head)) ∧
      (∀ c ∈ cells', c.matched = false) ∧
      cells'.countP (fun c => c.clock) = cells.countP (fun c => c.clock) + 1 ∧
      cells'.countP (fun c => !c.clock) + 1 = cells.countP (fun c => !c.clock) ∧
      V.runCfg t_step ⟨u₀ ++ [.L], .clockSeek cfg.state, cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L], if cfg'.state = M.accept then .majFindZero else .clockSeek cfg'.state,
          cells'.map .cell ++ .R :: v_tail⟩ ∧
      (∀ t, 0 < t → t ≤ t_step → ∃ ct,
        V.runCfg t ⟨u₀ ++ [.L], .clockSeek cfg.state, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
        pow2Active ct) ∧
      (∀ acc, runCfgProd V t_step
        ⟨u₀ ++ [.L], .clockSeek cfg.state, cells.map .cell ++ .R :: v_tail⟩ acc = acc)) := by
  intro V
  have hck := pow2_clockSeek_from_pref M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    cfg.state u₀ v_tail cells [] (fun _ hx => by simp at hx)
  by_cases hnck0 : cells.countP (fun c => !c.clock) = 0
  · obtain ⟨hr, hnr, hhalt⟩ := hck.1 hnck0
    left; refine ⟨?_, Or.inl hnck0⟩
    simp only [List.nil_append, List.map_nil, List.append_nil] at hr hnr hhalt
    exact pow2_reachReset_det_halt M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      hr hhalt (fun s hs => by
        cases s with
        | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
        | succ s' =>
          obtain ⟨ct, hct, hact⟩ := hnr (s' + 1) (by omega) hs
          exact ⟨ct, hct, hact.2⟩)
  · have hnck_pos : 0 < cells.countP (fun c => !c.clock) := Nat.pos_of_ne_zero hnck0
    obtain ⟨t_ck, cells₁, hc1_len, hc1_fields, hc1_ck, hc1_nck, hck_r, hck_nr, hck_p⟩ :=
      hck.2 hnck_pos
    simp only [List.nil_append, List.map_nil, List.append_nil] at hc1_len hc1_fields hc1_ck hc1_nck hck_r hck_nr hck_p
    have hc1_matched : ∀ c ∈ cells₁, c.matched = false := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hic : i < cells.length := by rw [← hc1_len]; exact hi
      rw [(hc1_fields i hi hic).2.2.2]
      exact hmatched _ (List.getElem_mem hic)
    have hh_lt1 : cfg.head < cells₁.length := by rw [hc1_len]; exact hh_lt
    let pref := cells₁.take cfg.head
    let hd := cells₁[cfg.head]'hh_lt1
    let suff := cells₁.drop (cfg.head + 1)
    have hsplit : cells₁ = pref ++ hd :: suff := by
      refine List.ext_getElem (by simp [pref, suff]; omega) (fun i hi1 hi2 => ?_)
      by_cases hlt : i < cfg.head
      · rw [List.getElem_append_left (by simp [pref]; omega), List.getElem_take]
      · by_cases heq : i = cfg.head
        · subst heq
          rw [List.getElem_append_right (by simp [pref])]
          simp [pref, Nat.le_of_lt hh_lt1, hd]
        · rw [List.getElem_append_right (by simp [pref]; omega), List.getElem_cons,
            dite_eq_right (by simp [pref]; omega), List.getElem_drop]
          congr 1; simp [pref]; omega
    have hpref_len : pref.length = cfg.head := by simp [pref]; omega
    have hpref_head : ∀ x ∈ pref, x.hasHead = false := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi1 : i < cells₁.length := by omega
      have hic : i < cells.length := by omega
      have hget : pref[i]'hi = cells₁[i]'hi1 := List.getElem_take
      rw [hget, (hc1_fields i hi1 hic).2.2.1, hhead i hic]
      exact decide_eq_false (by omega)
    have hhd_head : hd.hasHead = true := by
      dsimp only [hd]; rw [(hc1_fields cfg.head hh_lt1 hh_lt).2.2.1, hhead cfg.head hh_lt]; simp
    have hhd_work : hd.work = cfg.tape cfg.head := by
      dsimp only [hd]; rw [(hc1_fields cfg.head hh_lt1 hh_lt).2.1, hwork cfg.head hh_lt]
    obtain ⟨hhs_r, hhs_nr, hhs_p⟩ :=
      pow2_headSeek_prefix M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        cfg.state (u₀ ++ [.L]) pref true (.cell hd :: (suff.map .cell ++ .R :: v_tail)) hpref_head
    have hiz : (if pref = [] then true else false) = decide (cfg.head = 0) := by
      by_cases hp : pref = []
      · have : cfg.head = 0 := by rw [← hpref_len, hp]; rfl
        simp [hp, this]
      · have : cfg.head ≠ 0 := by intro h; apply hp; rw [← List.length_eq_zero_iff, hpref_len, h]
        simp [hp, this]
    rw [hiz] at hhs_r
    have hsplit_tape : cells₁.map .cell ++ .R :: v_tail = pref.map .cell ++ .cell hd :: (suff.map .cell ++ .R :: v_tail) := by
      conv_lhs => rw [hsplit]; simp [List.append_assoc]
    have hck_hs : V.runCfg (t_ck + pref.length)
        ⟨u₀ ++ [.L], .clockSeek cfg.state, cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
          .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ ∧
        (∀ t, 0 < t → t ≤ t_ck + pref.length → ∃ ct,
          V.runCfg t ⟨u₀ ++ [.L], .clockSeek cfg.state, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧
          pow2Active ct) ∧
        (∀ acc, runCfgProd V (t_ck + pref.length)
          ⟨u₀ ++ [.L], .clockSeek cfg.state, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
      refine pow2_concat_run V pow2Active ?_ hhs_r hck_p hhs_p hck_nr hhs_nr
      rw [hck_r, hsplit_tape]
    cases hm : M.step cfg.state (decide (cfg.head = 0)) (cfg.tape cfg.head) with
    | none =>
      have hstep_none : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell,
          .headSeek cfg.state (decide (cfg.head = 0)), .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = none := by
        dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hhd_nf : hd.hasHead ≠ false := by rw [hhd_head]; decide
        rw [ite_eq_right hhd_nf, hhd_work, hm]
      have hM_none : M.stepCfg cfg = none := by simp [OneSidedTM.stepCfg, hm]
      left; refine ⟨?_, Or.inr (Or.inl hM_none)⟩
      exact pow2_reachReset_det_halt M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        hck_hs.1 hstep_none (fun s hs => by
          cases s with
          | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
          | succ s' =>
            obtain ⟨ct, hct, hact⟩ := hck_hs.2.1 (s' + 1) (by omega) hs
            exact ⟨ct, hct, hact.2⟩)
    | some val =>
      rcases val with ⟨q', a', dir⟩
      have hM_some : M.stepCfg cfg = some ⟨q', match dir with | .left => cfg.head - 1 | .stay => cfg.head | .right => cfg.head + 1, Function.update cfg.tape cfg.head a'⟩ := by
        cases dir <;> simp [OneSidedTM.stepCfg, hm]
      cases dir with
      | stay =>
        right
        let hd' : Pow2Cell Digit M.Γ := { hd with work := a', hasHead := true }
        let cells' := pref ++ hd' :: suff
        have hstep_stay : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
              .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
            some (if h0 : pref = [] then
              ⟨u₀, .simRewind q', .L :: .cell hd' :: (suff.map .cell ++ .R :: v_tail)⟩
            else
              ⟨u₀ ++ [.L] ++ pref.dropLast.map .cell, .simRewind q',
                .cell (pref.getLast (by simpa using h0)) :: .cell hd' :: (suff.map .cell ++ .R :: v_tail)⟩) := by
          dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
          have hhd_nf : hd.hasHead ≠ false := by rw [hhd_head]; decide
          rw [ite_eq_right hhd_nf, hhd_work, hm]
          by_cases h0 : pref = []
          · simp [h0, hd']
          · have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell ≠ [] := by simp
            have hpm : pref.map (Pow2Alph.cell : Pow2Cell Digit M.Γ → Pow2Alph Digit M.Γ) ≠ [] := by simpa
            have heq_l : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell =
                (u₀ ++ [Pow2Alph.L]) ++ pref.map Pow2Alph.cell := rfl
            have hdrop : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell).dropLast =
                u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.dropLast.map .cell := by
              rw [heq_l, List.dropLast_append_of_ne_nil hpm, ← List.map_dropLast]
            have hlast : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell).getLast hne = .cell (pref.getLast h0) := by
              have hcongr : ∀ (l₁ l₂ : List (Pow2Alph Digit M.Γ)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
                  l₁ = l₂ → l₁.getLast h₁ = l₂.getLast h₂ := by
                rintro l₁ l₂ h₁ h₂ rfl; rfl
              rw [hcongr _ _ hne (by simp) heq_l, List.getLast_append_of_ne_nil _ hpm, List.getLast_map]
            rw [dite_eq_right h0]; dsimp only
            rw [dite_eq_right hne, hdrop, hlast]
        have hw_stay : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
              .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = 1 := by
          simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        have hrewL : ∃ t_rew, V.runCfg t_rew
            ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
              .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀, .simRewind q', .L :: cells'.map .cell ++ .R :: v_tail⟩ ∧
            (∀ t, 0 < t → t ≤ t_rew → ∃ ct, V.runCfg t
              ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = some ct ∧ pow2Active ct) ∧
            (∀ acc, runCfgProd V t_rew
              ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ acc = acc) := by
          rcases List.eq_nil_or_concat pref with hpref_nil | ⟨p₀, z, hpref_eq⟩
          · rw [hpref_nil, dite_eq_left rfl] at hstep_stay
            simp only [hpref_nil, List.map_nil, List.append_nil] at hstep_stay hw_stay ⊢
            refine ⟨1, ?_, ?_, ?_⟩
            · simp only [cells', hpref_nil, List.nil_append, List.map_cons, List.cons_append]
              rw [V.runCfg_one]; exact hstep_stay
            · intro t ht0 htle
              have ht1 : t = 1 := by omega
              subst ht1
              refine ⟨_, by rw [V.runCfg_one]; exact hstep_stay, by simp [pow2Active]⟩
            · intro acc; rw [runCfgProd_one V _ _ _ hstep_stay, hw_stay, one_mul]
          · rw [List.concat_eq_append] at hpref_eq
            have hne0 : p₀ ++ [z] ≠ [] := by simp
            have hs1 : V.stepCfg ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                  .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀ ++ [.L] ++ p₀.map .cell, .simRewind q',
                  .cell z :: (hd' :: suff).map .cell ++ .R :: v_tail⟩ := by
              rw [← hpref_eq, hstep_stay, dite_eq_right (by simp [hpref_eq])]
              simp only [hpref_eq, List.dropLast_append_of_ne_nil (by simp : ([z] : List _) ≠ []),
                List.dropLast_singleton, List.append_nil, List.getLast_append_singleton,
                List.map_cons, List.cons_append]
            have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                  .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = 1 :=
              hw_stay
            obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
              pow2_rewind_cells M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
                (.simRewind q') (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q', rfl⟩))))) u₀ p₀ z
                ((hd' :: suff).map .cell ++ .R :: v_tail)
            obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hs1)
              (by simpa [cells', hpref_eq, List.append_assoc] using hrew_r)
              (fun acc => by rw [runCfgProd_one V _ _ _ hs1, hw1, one_mul]) hrew_p
              (fun t ht0 htle => by
                have ht1 : t = 1 := by omega
                subst ht1
                exact ⟨_, by rw [V.runCfg_one]; exact hs1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              (fun t ht0 htle => by
                by_cases ht_last : t = p₀.length + 1
                · subst ht_last
                  refine ⟨_, by simpa [cells', hpref_eq, List.append_assoc] using hrew_r,
                    ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
                · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t (by omega)
                  exact ⟨ct, hct, by dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
            exact ⟨_, by simpa [cells', hpref_eq, List.append_assoc] using r,
              by simpa [hpref_eq] using nr, by simpa [hpref_eq] using pr⟩
        rcases hrewL with ⟨t_rew, hrew_r, hrew_nr, hrew_p⟩
        let cfg_L : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀, .simRewind q', .L :: cells'.map .cell ++ .R :: v_tail⟩
        let cfg_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀ ++ [.L], if q' = M.accept then .majFindZero else .clockSeek q', cells'.map .cell ++ .R :: v_tail⟩
        have hs_L : V.stepCfg cfg_L = some cfg_next := by
          simp [cfg_L, cfg_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hw_L : V.cfgWeight cfg_L = 1 := by
          simp [cfg_L, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        obtain ⟨hfin1_r, hfin1_nr, hfin1_p⟩ := pow2_concat_run V pow2Active hck_hs.1 hrew_r hck_hs.2.2 hrew_p hck_hs.2.1 hrew_nr
        obtain ⟨hfin_r, hfin_nr, hfin_p⟩ := pow2_concat_run V pow2Active hfin1_r (by rw [V.runCfg_one]; exact hs_L)
          hfin1_p (fun acc => by rw [runCfgProd_one V _ _ _ hs_L, hw_L, one_mul]) hfin1_nr
          (fun t ht0 htle => by
            have ht1 : t = 1 := by omega
            subst ht1
            refine ⟨_, by rw [V.runCfg_one]; exact hs_L, ⟨?_, ?_⟩⟩
            · intro h; dsimp only [cfg_next] at h; split_ifs at h
            · intro h; dsimp only [cfg_next] at h; split_ifs at h <;> cases h.1)
        have hlen' : cells'.length = cells.length := by
          simp [cells', hpref_len, suff, hc1_len]; omega
        refine ⟨_, cells', _, hM_some, by dsimp; omega, hlen', ?_, ?_, ?_, ?_, hfin_r, hfin_nr, hfin_p⟩
        · intro i hi hic
          have hi1 : i < cells₁.length := by omega
          have hcf := hc1_fields i hi1 hic
          by_cases hlt : i < cfg.head
          · have hi_p : i < pref.length := by omega
            have hg1 : cells'[i]'hi = pref[i]'hi_p := by dsimp only [cells']; rw [List.getElem_append_left hi_p]
            have hg2 : pref[i]'hi_p = cells₁[i]'hi1 := List.getElem_take
            rw [hg1, hg2]
            refine ⟨hcf.1, ?_, ?_⟩
            · dsimp only; rw [hcf.2.1, hwork i hic, Function.update_of_ne (by omega)]
            · dsimp only; rw [hcf.2.2.1, hhead i hic]
          · by_cases heq : i = cfg.head
            · subst heq
              have hg1 : cells'[cfg.head]'hi = hd' := by
                dsimp only [cells']; rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_left (by omega)]
              rw [hg1]; simp [hd', hd, hcf.1, Function.update_self]
            · have hgt : pref.length < i := by omega
              have hg1 : cells'[i]'hi = suff[i - pref.length - 1]'(by simp [suff, hc1_len] at *; omega) := by
                dsimp only [cells']; rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_right (by omega)]
              have hg2 : suff[i - pref.length - 1]'(by simp [suff, hc1_len] at *; omega) = cells₁[i]'hi1 := by
                dsimp only [suff]; rw [List.getElem_drop]; congr 1; omega
              rw [hg1, hg2]
              refine ⟨hcf.1, ?_, ?_⟩
              · dsimp only; rw [hcf.2.1, hwork i hic, Function.update_of_ne heq]
              · dsimp only; rw [hcf.2.2.1, hhead i hic]
        · intro c hc
          simp only [cells', List.mem_append, List.mem_cons] at hc
          rcases hc with hc | rfl | hc
          · exact hc1_matched c (List.mem_of_mem_take hc)
          · exact hc1_matched hd (List.getElem_mem _)
          · exact hc1_matched c (List.mem_of_mem_drop hc)
        · have hcp : cells'.countP (fun c => c.clock) = cells₁.countP (fun c => c.clock) := by
            conv_rhs => rw [hsplit]
            simp [cells', hd', List.countP_append, List.countP_cons]
          rw [hcp, hc1_ck]
        · have hcp : cells'.countP (fun c => !c.clock) = cells₁.countP (fun c => !c.clock) := by
            conv_rhs => rw [hsplit]
            simp [cells', hd', List.countP_append, List.countP_cons]
          rw [hcp, hc1_nck]
      | right =>
        by_cases hbound : cfg.head + 1 ≥ cells.length
        · have hsuff_nil : suff = [] := by
            rw [← List.length_eq_zero_iff]; simp [suff, hc1_len]; omega
          have hstep1 : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
              some ⟨u₀ ++ [.L] ++ pref.map .cell ++ [.cell { hd with work := a', hasHead := false }],
                .placeHeadRight q', .R :: v_tail⟩ := by
            dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
            have hhd_nf : hd.hasHead ≠ false := by rw [hhd_head]; decide
            rw [ite_eq_right hhd_nf, hhd_work, hm, hsuff_nil]; simp
          have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = 1 := by
            simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          have hstep_halt : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell ++ [.cell { hd with work := a', hasHead := false }],
                .placeHeadRight q', .R :: v_tail⟩ = none := by
            simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
          obtain ⟨hcat_r, hcat_nr, _⟩ := pow2_concat_run V pow2Active hck_hs.1 (by rw [V.runCfg_one]; exact hstep1)
            hck_hs.2.2 (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul]) hck_hs.2.1
            (fun t ht0 htle => by
              rcases (show t = 1 by omega) with rfl
              exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          left; refine ⟨?_, Or.inr (Or.inr ⟨_, hM_some, by dsimp; omega⟩)⟩
          exact pow2_reachReset_det_halt M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            hcat_r hstep_halt (fun s hs => by
              cases s with
              | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
              | succ s' =>
                obtain ⟨ct, hct, hact⟩ := hcat_nr (s' + 1) (by omega) hs
                exact ⟨ct, hct, hact.2⟩)
        · right
          have hlt_suc : cfg.head + 1 < cells₁.length := by rw [hc1_len]; omega
          have hsuff_ne : suff ≠ [] := by
            intro h; have := congrArg List.length h; simp [suff, hc1_len] at this; omega
          let hd_next := suff.head hsuff_ne
          let suff' := suff.tail
          have hsuff_eq : suff = hd_next :: suff' := (List.cons_head_tail hsuff_ne).symm
          have hhd_next_eq : hd_next = cells₁[cfg.head + 1]'hlt_suc := by
            dsimp only [hd_next, suff]; rw [List.head_eq_getElem, List.getElem_drop]
          let hd0 : Pow2Cell Digit M.Γ := { hd with work := a', hasHead := false }
          let hd1 : Pow2Cell Digit M.Γ := { hd_next with hasHead := true }
          let cells' := pref ++ hd0 :: hd1 :: suff'
          have hstep1 : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
              some ⟨u₀ ++ [.L] ++ pref.map .cell ++ [.cell hd0],
                .placeHeadRight q', .cell hd_next :: (suff'.map .cell ++ .R :: v_tail)⟩ := by
            dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
            have hhd_nf : hd.hasHead ≠ false := by rw [hhd_head]; decide
            have hsuff_map : suff.map Pow2Alph.cell = .cell hd_next :: suff'.map .cell := by
              conv_lhs => rw [hsuff_eq]; simp
            rw [ite_eq_right hhd_nf, hhd_work, hm, hsuff_map]; simp [hd0]
          have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = 1 := by
            simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          have hstep2 : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell ++ [.cell hd0],
                .placeHeadRight q', .cell hd_next :: (suff'.map .cell ++ .R :: v_tail)⟩ =
              some ⟨u₀ ++ [.L] ++ pref.map .cell, .simRewind q',
                .cell hd0 :: .cell hd1 :: (suff'.map .cell ++ .R :: v_tail)⟩ := by
            have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell ++ [Pow2Alph.cell hd0] ≠ [] := by simp
            have hdrop : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell ++ [Pow2Alph.cell hd0]).dropLast =
                u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map .cell := by
              rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
            have hlast : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell ++ [Pow2Alph.cell hd0]).getLast hne = .cell hd0 := by
              rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_singleton]
            dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
            rw [dite_eq_right hne, hdrop, hlast]
          have hw2 : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell ++ [.cell hd0],
                .placeHeadRight q', .cell hd_next :: (suff'.map .cell ++ .R :: v_tail)⟩ = 1 := by
            simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          have h12_rew : ∃ t_rew, V.runCfg t_rew
              ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
              some ⟨u₀, .simRewind q', .L :: cells'.map .cell ++ .R :: v_tail⟩ ∧
              (∀ t, 0 < t → t ≤ t_rew → ∃ ct, V.runCfg t
                ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                  .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = some ct ∧ pow2Active ct) ∧
              (∀ acc, runCfgProd V t_rew
                ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                  .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ acc = acc) := by
            rcases List.eq_nil_or_concat pref with hpref_nil | ⟨p₀, z, hpref_eq⟩
            · have hs3 : V.stepCfg ⟨u₀ ++ [.L], .simRewind q',
                    .cell hd0 :: .cell hd1 :: (suff'.map .cell ++ .R :: v_tail)⟩ =
                  some ⟨u₀, .simRewind q', .L :: (hd0 :: hd1 :: suff').map .cell ++ .R :: v_tail⟩ := by
                have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ≠ [] := by simp
                dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
                rw [dite_eq_right hne, List.dropLast_concat, List.getLast_concat]; simp
              have hw3 : V.cfgWeight ⟨u₀ ++ [.L], .simRewind q',
                    .cell hd0 :: .cell hd1 :: (suff'.map .cell ++ .R :: v_tail)⟩ = 1 := by
                simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
              simp only [hpref_nil, List.map_nil, List.append_nil] at hstep1 hstep2 hw1 hw2
              obtain ⟨r12, nr12, p12⟩ := pow2_concat_run V pow2Active
                (by rw [V.runCfg_one]; exact hstep1) (by rw [V.runCfg_one]; exact hstep2)
                (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul])
                (fun acc => by rw [runCfgProd_one V _ _ _ hstep2, hw2, one_mul])
                (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
                (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep2, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active r12 (by rw [V.runCfg_one]; exact hs3)
                p12 (fun acc => by rw [runCfgProd_one V _ _ _ hs3, hw3, one_mul])
                nr12
                (fun t ht0 htle => by
                  rcases (show t = 1 by omega) with rfl
                  exact ⟨_, by rw [V.runCfg_one]; exact hs3, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              exact ⟨_, by simpa [cells', hpref_nil] using r, by simpa [hpref_nil] using nr, by simpa [hpref_nil] using pr⟩
            · rw [List.concat_eq_append] at hpref_eq
              have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell ≠ [] := by simp
              have hdrop : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).dropLast =
                  u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ p₀.map .cell := by
                rw [List.map_append, List.map_singleton, ← List.append_assoc,
                  List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
              have hlast : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).getLast hne = .cell z :=
                pow2_u₀L_cells_getLast u₀ p₀ z hne
              have hs3 : V.stepCfg ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .simRewind q',
                    .cell hd0 :: .cell hd1 :: (suff'.map .cell ++ .R :: v_tail)⟩ =
                  some ⟨u₀ ++ [.L] ++ p₀.map .cell, .simRewind q',
                    .cell z :: ((hd0 :: hd1 :: suff').map .cell ++ .R :: v_tail)⟩ := by
                dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
                rw [dite_eq_right hne, hdrop, hlast]; simp
              have hw3 : V.cfgWeight ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .simRewind q',
                    .cell hd0 :: .cell hd1 :: (suff'.map .cell ++ .R :: v_tail)⟩ = 1 := by
                simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
              rw [hpref_eq] at hstep1 hstep2 hw1 hw2
              obtain ⟨r12, nr12, p12⟩ := pow2_concat_run V pow2Active
                (by rw [V.runCfg_one]; exact hstep1) (by rw [V.runCfg_one]; exact hstep2)
                (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul])
                (fun acc => by rw [runCfgProd_one V _ _ _ hstep2, hw2, one_mul])
                (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
                (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep2, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
                pow2_rewind_cells M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
                  (.simRewind q') (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q', rfl⟩))))) u₀ p₀ z
                  ((hd0 :: hd1 :: suff').map .cell ++ .R :: v_tail)
              obtain ⟨r3, nr3, pr3⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hs3)
                (by simpa [List.append_assoc] using hrew_r)
                (fun acc => by rw [runCfgProd_one V _ _ _ hs3, hw3, one_mul]) hrew_p
                (fun t ht0 htle => by
                  rcases (show t = 1 by omega) with rfl
                  exact ⟨_, by rw [V.runCfg_one]; exact hs3, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
                (fun t ht0 htle => by
                  by_cases ht_last : t = p₀.length + 1
                  · subst ht_last
                    refine ⟨_, hrew_r, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
                  · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t (by omega)
                    exact ⟨ct, hct, by dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active r12 r3 p12 pr3 nr12 nr3
              exact ⟨_, by simpa [cells', hpref_eq, List.append_assoc] using r,
                by simpa [hpref_eq] using nr, by simpa [hpref_eq] using pr⟩
          rcases h12_rew with ⟨t_rew, hrew_r, hrew_nr, hrew_p⟩
          let cfg_L : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
            ⟨u₀, .simRewind q', .L :: cells'.map .cell ++ .R :: v_tail⟩
          let cfg_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
            ⟨u₀ ++ [.L], if q' = M.accept then .majFindZero else .clockSeek q', cells'.map .cell ++ .R :: v_tail⟩
          have hs_L : V.stepCfg cfg_L = some cfg_next := by
            simp [cfg_L, cfg_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
          have hw_L : V.cfgWeight cfg_L = 1 := by
            simp [cfg_L, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
          obtain ⟨hfin1_r, hfin1_nr, hfin1_p⟩ := pow2_concat_run V pow2Active hck_hs.1 hrew_r hck_hs.2.2 hrew_p hck_hs.2.1 hrew_nr
          obtain ⟨hfin_r, hfin_nr, hfin_p⟩ := pow2_concat_run V pow2Active hfin1_r (by rw [V.runCfg_one]; exact hs_L)
            hfin1_p (fun acc => by rw [runCfgProd_one V _ _ _ hs_L, hw_L, one_mul]) hfin1_nr
            (fun t ht0 htle => by
              rcases (show t = 1 by omega) with rfl
              refine ⟨_, by rw [V.runCfg_one]; exact hs_L, ⟨?_, ?_⟩⟩
              · intro h; dsimp only [cfg_next] at h; split_ifs at h
              · intro h; dsimp only [cfg_next] at h; split_ifs at h <;> cases h.1)
          have hlen' : cells'.length = cells.length := by
            have := congrArg List.length hsuff_eq
            simp [cells', hpref_len, suff, hc1_len] at this ⊢; omega
          refine ⟨_, cells', _, hM_some, by dsimp; omega, hlen', ?_, ?_, ?_, ?_, hfin_r, hfin_nr, hfin_p⟩
          · intro i hi hic
            have hi1 : i < cells₁.length := by omega
            have hcf := hc1_fields i hi1 hic
            by_cases hlt : i < cfg.head
            · have hi_p : i < pref.length := by omega
              have hg1 : cells'[i]'hi = pref[i]'hi_p := by dsimp only [cells']; rw [List.getElem_append_left hi_p]
              have hg2 : pref[i]'hi_p = cells₁[i]'hi1 := List.getElem_take
              rw [hg1, hg2]; refine ⟨hcf.1, ?_, ?_⟩
              · dsimp only; rw [hcf.2.1, hwork i hic, Function.update_of_ne (by omega)]
              · dsimp only; rw [hcf.2.2.1, hhead i hic]
                simp [show i ≠ cfg.head by omega, show i ≠ cfg.head + 1 by omega]
            · by_cases heq : i = cfg.head
              · subst heq
                have hg1 : cells'[cfg.head]'hi = hd0 := by
                  dsimp only [cells']
                  rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_left (by omega)]
                rw [hg1]; dsimp only
                refine ⟨by dsimp only [hd0, hd]; exact hcf.1,
                  by dsimp only [hd0]; simp [Function.update_self],
                  by dsimp only [hd0]; simp⟩
              · by_cases heq1 : i = cfg.head + 1
                · subst heq1
                  have hg1 : cells'[cfg.head + 1]'hi = hd1 := by
                    dsimp only [cells']
                    rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_right (by omega),
                      List.getElem_cons, dite_eq_left (by omega)]
                  have hcf1 := hc1_fields (cfg.head + 1) hlt_suc (by omega)
                  rw [hg1]; simp only [hd1, hhd_next_eq]
                  refine ⟨hcf1.1, ?_, by simp⟩
                  rw [hcf1.2.1, hwork (cfg.head + 1) (by omega), Function.update_of_ne (by omega)]
                · have hg1 : cells'[i]'hi = suff'[i - pref.length - 2]'(by have := congrArg List.length hsuff_eq; simp [suff, hc1_len] at *; omega) := by
                    dsimp only [cells']
                    rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_right (by omega),
                      List.getElem_cons, dite_eq_right (by omega)]
                    congr 1
                  have hg2 : suff'[i - pref.length - 2]'(by have := congrArg List.length hsuff_eq; simp [suff, hc1_len] at *; omega) =
                      cells₁[i]'hi1 := by
                    dsimp only [suff', suff]; rw [List.getElem_tail, List.getElem_drop]; congr 1; omega
                  rw [hg1, hg2]; refine ⟨hcf.1, ?_, ?_⟩
                  · dsimp only; rw [hcf.2.1, hwork i hic, Function.update_of_ne heq]
                  · dsimp only; rw [hcf.2.2.1, hhead i hic]; simp [heq, heq1]
          · intro c hc
            simp only [cells', List.mem_append, List.mem_cons] at hc
            rcases hc with hc | rfl | rfl | hc
            · exact hc1_matched c (List.mem_of_mem_take hc)
            · exact hc1_matched hd (List.getElem_mem _)
            · exact hc1_matched hd_next (by rw [hhd_next_eq]; exact List.getElem_mem _)
            · exact hc1_matched c (List.mem_of_mem_drop (by rw [← show suff = List.drop (cfg.head + 1) cells₁ from rfl, hsuff_eq]; simp [hc]))
          · have hcp : cells'.countP (fun c => c.clock) = cells₁.countP (fun c => c.clock) := by
              conv_rhs => rw [hsplit, hsuff_eq]
              simp [cells', hd0, hd1, List.countP_append, List.countP_cons]
            rw [hcp, hc1_ck]
          · have hcp : cells'.countP (fun c => !c.clock) = cells₁.countP (fun c => !c.clock) := by
              conv_rhs => rw [hsplit, hsuff_eq]
              simp [cells', hd0, hd1, List.countP_append, List.countP_cons]
            rw [hcp, hc1_nck]
      | left =>
        right
        have hnot_zero : cfg.head ≠ 0 := by
          intro hz
          have hzero : decide (cfg.head = 0) = true := decide_eq_true hz
          rw [hzero] at hm
          exact absurd rfl (M.no_left_at_zero _ _ _ _ _ hm)
        obtain ⟨h₀, hh₀⟩ := Nat.exists_eq_succ_of_ne_zero hnot_zero
        have hpref_ne : pref ≠ [] := by intro h; have := congrArg List.length h; simp [hpref_len, hh₀] at this
        let pref₀ := pref.dropLast
        let z := pref.getLast hpref_ne
        have hpref_split : pref = pref₀ ++ [z] := (List.dropLast_append_getLast hpref_ne).symm
        have hp₀_len : pref₀.length = h₀ := by
          have := congrArg List.length hpref_split; rw [hpref_len, hh₀] at this; simp at this; exact this.symm
        let hd0 : Pow2Cell Digit M.Γ := { hd with work := a', hasHead := false }
        let hz1 : Pow2Cell Digit M.Γ := { z with hasHead := true }
        let cells' := pref₀ ++ hz1 :: hd0 :: suff
        have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell ≠ [] := by simp
        have hdrop : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell).dropLast =
            u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref₀.map .cell := by
          rw [hpref_split, List.map_append, List.map_singleton, ← List.append_assoc,
            List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
        have hlast : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell).getLast hne = .cell z := by
          have heq : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ pref.map Pow2Alph.cell =
              (u₀ ++ [Pow2Alph.L] ++ pref₀.map Pow2Alph.cell) ++ [Pow2Alph.cell z] := by
            rw [hpref_split, List.map_append, List.map_singleton, ← List.append_assoc]
          have hcongr : ∀ (l₁ l₂ : List (Pow2Alph Digit M.Γ)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
              l₁ = l₂ → l₁.getLast h₁ = l₂.getLast h₂ := by
            rintro l₁ l₂ h₁ h₂ rfl; rfl
          exact (hcongr _ _ hne (by simp) heq).trans (List.getLast_append_singleton _)
        have hstep1 : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
              .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀ ++ [.L] ++ pref₀.map .cell, .placeHeadLeft q',
              .cell z :: .cell hd0 :: (suff.map .cell ++ .R :: v_tail)⟩ := by
          dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
          have hhd_nf : hd.hasHead ≠ false := by rw [hhd_head]; decide
          have hiz_f : decide (cfg.head = 0) = false := decide_eq_false hnot_zero
          rw [ite_eq_right hhd_nf, hhd_work, hm]
          simp only [hiz_f, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hdrop, hlast, hd0]
        have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
              .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = 1 := by
          simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        have h12_rew : ∃ t_rew, V.runCfg t_rew
            ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
              .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀, .simRewind q', .L :: cells'.map .cell ++ .R :: v_tail⟩ ∧
            (∀ t, 0 < t → t ≤ t_rew → ∃ ct, V.runCfg t
              ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ = some ct ∧ pow2Active ct) ∧
            (∀ acc, runCfgProd V t_rew
              ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ acc = acc) := by
          rcases List.eq_nil_or_concat pref₀ with hnil | ⟨p₀, y, hp₀⟩
          · have hs2 : V.stepCfg ⟨u₀ ++ [.L], .placeHeadLeft q',
                  .cell z :: .cell hd0 :: (suff.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀, .simRewind q', .L :: (hz1 :: hd0 :: suff).map .cell ++ .R :: v_tail⟩ := by
              have hne2 : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ≠ [] := by simp
              dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
              rw [dite_eq_right hne2, List.dropLast_concat, List.getLast_concat]; simp [hz1]
            have hw2 : V.cfgWeight ⟨u₀ ++ [.L], .placeHeadLeft q',
                  .cell z :: .cell hd0 :: (suff.map .cell ++ .R :: v_tail)⟩ = 1 := by
              simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
            have hstep1' : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                  .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀ ++ [.L], .placeHeadLeft q',
                  .cell z :: .cell hd0 :: (suff.map .cell ++ .R :: v_tail)⟩ := by
              simpa [hnil] using hstep1
            obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active
              (by rw [V.runCfg_one]; exact hstep1')
              (by rw [V.runCfg_one]; exact hs2)
              (fun acc => by rw [runCfgProd_one V _ _ _ hstep1', hw1, one_mul])
              (fun acc => by rw [runCfgProd_one V _ _ _ hs2, hw2, one_mul])
              (fun t ht0 htle => by
                rcases (show t = 1 by omega) with rfl
                exact ⟨_, by rw [V.runCfg_one]; exact hstep1', ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              (fun t ht0 htle => by
                rcases (show t = 1 by omega) with rfl
                exact ⟨_, by rw [V.runCfg_one]; exact hs2, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
            exact ⟨_, by simpa [cells', hnil] using r, nr, pr⟩
          · rw [List.concat_eq_append] at hp₀
            have hne2 : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [y]).map Pow2Alph.cell ≠ [] := by simp
            have hdrop2 : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [y]).map Pow2Alph.cell).dropLast =
                u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ p₀.map .cell := by
              rw [List.map_append, List.map_singleton, ← List.append_assoc,
                List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
            have hlast2 : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [y]).map Pow2Alph.cell).getLast hne2 = .cell y :=
              pow2_u₀L_cells_getLast u₀ p₀ y hne2
            have hs2 : V.stepCfg ⟨u₀ ++ [.L] ++ (p₀ ++ [y]).map .cell, .placeHeadLeft q',
                  .cell z :: .cell hd0 :: (suff.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀ ++ [.L] ++ p₀.map .cell, .simRewind q',
                  .cell y :: ((hz1 :: hd0 :: suff).map .cell ++ .R :: v_tail)⟩ := by
              dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
              rw [dite_eq_right hne2, hdrop2, hlast2]; simp [hz1]
            have hw2 : V.cfgWeight ⟨u₀ ++ [.L] ++ (p₀ ++ [y]).map .cell, .placeHeadLeft q',
                  .cell z :: .cell hd0 :: (suff.map .cell ++ .R :: v_tail)⟩ = 1 := by
              simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
            obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
              pow2_rewind_cells M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
                (.simRewind q') (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q', rfl⟩))))) u₀ p₀ y
                ((hz1 :: hd0 :: suff).map .cell ++ .R :: v_tail)
            obtain ⟨r2, nr2, pr2⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hs2)
              (by simpa [List.append_assoc] using hrew_r)
              (fun acc => by rw [runCfgProd_one V _ _ _ hs2, hw2, one_mul]) hrew_p
              (fun t ht0 htle => by
                rcases (show t = 1 by omega) with rfl
                exact ⟨_, by rw [V.runCfg_one]; exact hs2, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              (fun t ht0 htle => by
                by_cases ht_last : t = p₀.length + 1
                · subst ht_last
                  refine ⟨_, hrew_r, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
                · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t (by omega)
                  exact ⟨ct, hct, by dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
            have hstep1' : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .headSeek cfg.state (decide (cfg.head = 0)),
                  .cell hd :: (suff.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀ ++ [.L] ++ (p₀ ++ [y]).map .cell, .placeHeadLeft q',
                  .cell z :: .cell hd0 :: (suff.map .cell ++ .R :: v_tail)⟩ := by
              simpa [hp₀] using hstep1
            obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hstep1')
              r2 (fun acc => by rw [runCfgProd_one V _ _ _ hstep1', hw1, one_mul]) pr2
              (fun t ht0 htle => by
                rcases (show t = 1 by omega) with rfl
                exact ⟨_, by rw [V.runCfg_one]; exact hstep1', ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              nr2
            exact ⟨_, by simpa [cells', hp₀, List.append_assoc] using r, nr, pr⟩
        rcases h12_rew with ⟨t_rew, hrew_r, hrew_nr, hrew_p⟩
        let cfg_L : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀, .simRewind q', .L :: cells'.map .cell ++ .R :: v_tail⟩
        let cfg_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀ ++ [.L], if q' = M.accept then .majFindZero else .clockSeek q', cells'.map .cell ++ .R :: v_tail⟩
        have hs_L : V.stepCfg cfg_L = some cfg_next := by
          simp [cfg_L, cfg_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hw_L : V.cfgWeight cfg_L = 1 := by
          simp [cfg_L, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        obtain ⟨hfin1_r, hfin1_nr, hfin1_p⟩ := pow2_concat_run V pow2Active hck_hs.1 hrew_r hck_hs.2.2 hrew_p hck_hs.2.1 hrew_nr
        obtain ⟨hfin_r, hfin_nr, hfin_p⟩ := pow2_concat_run V pow2Active hfin1_r (by rw [V.runCfg_one]; exact hs_L)
          hfin1_p (fun acc => by rw [runCfgProd_one V _ _ _ hs_L, hw_L, one_mul]) hfin1_nr
          (fun t ht0 htle => by
            rcases (show t = 1 by omega) with rfl
            refine ⟨_, by rw [V.runCfg_one]; exact hs_L, ⟨?_, ?_⟩⟩
            · intro h; dsimp only [cfg_next] at h; split_ifs at h
            · intro h; dsimp only [cfg_next] at h; split_ifs at h <;> cases h.1)
        have hlen' : cells'.length = cells.length := by
          simp [cells', hp₀_len, suff, hc1_len]; omega
        refine ⟨_, cells', _, hM_some, by dsimp; omega, hlen', ?_, ?_, ?_, ?_, hfin_r, hfin_nr, hfin_p⟩
        · intro i hi hic
          have hi1 : i < cells₁.length := by omega
          have hcf := hc1_fields i hi1 hic
          by_cases hlt : i < h₀
          · have hi_p0 : i < pref₀.length := by omega
            have hi_p : i < pref.length := by omega
            have hg1 : cells'[i]'hi = pref₀[i]'hi_p0 := by dsimp only [cells']; rw [List.getElem_append_left hi_p0]
            have hg2 : pref₀[i]'hi_p0 = cells₁[i]'hi1 := by
              have : pref₀[i]'hi_p0 = pref[i]'hi_p := by simp [pref₀, List.getElem_dropLast]
              rw [this]; exact List.getElem_take
            rw [hg1, hg2]; refine ⟨hcf.1, ?_, ?_⟩
            · dsimp only; rw [hcf.2.1, hwork i hic, Function.update_of_ne (by omega)]
            · dsimp only; rw [hcf.2.2.1, hhead i hic, show cfg.head - 1 = h₀ by omega]
              simp [show i ≠ h₀ by omega, show i ≠ cfg.head by omega]
          · by_cases heq0 : i = h₀
            · have hg1 : cells'[i]'hi = hz1 := by
                dsimp only [cells']
                rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_left (by omega)]
              have hz_eq : z = cells₁[i]'hi1 := by
                dsimp only [z]; rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; simp only [hpref_len, hh₀]; omega
              rw [hg1]; simp only [hz1, hz_eq]
              refine ⟨hcf.1, ?_, ?_⟩
              · rw [hcf.2.1, hwork i hic, Function.update_of_ne (by omega)]
              · simp [heq0, show cfg.head - 1 = h₀ by omega]
            · by_cases heq1 : i = cfg.head
              · subst heq1
                have hg1 : cells'[cfg.head]'hi = hd0 := by
                  dsimp only [cells']
                  rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_right (by omega),
                    List.getElem_cons, dite_eq_left (by omega)]
                rw [hg1]; dsimp only
                refine ⟨by dsimp only [hd0, hd]; exact hcf.1,
                  by dsimp only [hd0]; simp [Function.update_self],
                  by dsimp only [hd0]; simp [show cfg.head ≠ cfg.head - 1 by omega]⟩
              · have hg1 : cells'[i]'hi = suff[i - pref₀.length - 2]'(by simp [suff, hc1_len] at *; omega) := by
                  dsimp only [cells']
                  rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_right (by omega),
                    List.getElem_cons, dite_eq_right (by omega)]
                  congr 1
                have hg2 : suff[i - pref₀.length - 2]'(by simp [suff, hc1_len] at *; omega) = cells₁[i]'hi1 := by
                  dsimp only [suff]; rw [List.getElem_drop]; congr 1; omega
                rw [hg1, hg2]; refine ⟨hcf.1, ?_, ?_⟩
                · dsimp only; rw [hcf.2.1, hwork i hic, Function.update_of_ne heq1]
                · dsimp only; rw [hcf.2.2.1, hhead i hic, show cfg.head - 1 = h₀ by omega]; simp [heq0, heq1]
        · intro c hc
          simp only [cells', List.mem_append, List.mem_cons] at hc
          rcases hc with hc | rfl | rfl | hc
          · have hc_p : c ∈ pref := by rw [hpref_split]; simp [hc]
            exact hc1_matched c (List.mem_of_mem_take hc_p)
          · have hz_p : z ∈ pref := by rw [hpref_split]; simp
            exact hc1_matched z (List.mem_of_mem_take hz_p)
          · exact hc1_matched hd (List.getElem_mem _)
          · exact hc1_matched c (List.mem_of_mem_drop hc)
        · have hcp : cells'.countP (fun c => c.clock) = cells₁.countP (fun c => c.clock) := by
            conv_rhs => rw [hsplit, hpref_split]
            simp [cells', hz1, hd0, List.countP_append, List.countP_cons]
          rw [hcp, hc1_ck]
        · have hcp : cells'.countP (fun c => !c.clock) = cells₁.countP (fun c => !c.clock) := by
            conv_rhs => rw [hsplit, hpref_split]
            simp [cells', hz1, hd0, List.countP_append, List.countP_cons]
          rw [hcp, hc1_nck]

private lemma pow2_sim_phase {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (rem : ℕ) (cells : List (Pow2Cell Digit M.Γ)) (cfg : M.Cfg),
      cells.countP (fun c => !c.clock) = rem →
      cfg.head < cells.length →
      (∀ i (hi : i < cells.length), (cells[i]'hi).work = cfg.tape i) →
      (∀ i (hi : i < cells.length), (cells[i]'hi).hasHead = decide (i = cfg.head)) →
      (∀ c ∈ cells, c.matched = false) →
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (¬ pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          ⟨u₀ ++ [.L], if cfg.state = M.accept then .majFindZero else .clockSeek cfg.state,
            cells.map .cell ++ .R :: v_tail⟩ ∧
        (∀ k_tm cfg_acc, k_tm ≤ rem → M.runSteps k_tm cfg = some cfg_acc → cfg_acc.state = M.accept →
          ∃ t < k_tm, ∃ ct, M.runSteps (t + 1) cfg = some ct ∧ ct.head ≥ cells.length)) ∨
      (∃ (k_tm t_sim : ℕ) (cfg_acc : M.Cfg) (cells_end : List (Pow2Cell Digit M.Γ)),
        k_tm ≤ rem ∧
        M.runSteps k_tm cfg = some cfg_acc ∧ cfg_acc.state = M.accept ∧
        cells_end.length = cells.length ∧
        (∀ i (hi : i < cells_end.length) (hic : i < cells.length), (cells_end[i]'hi).label = (cells[i]'hic).label) ∧
        (∀ c ∈ cells_end, c.matched = false) ∧
        cells_end.countP (fun c => c.clock) = cells.countP (fun c => c.clock) + k_tm ∧
        V.runCfg t_sim
          ⟨u₀ ++ [.L], if cfg.state = M.accept then .majFindZero else .clockSeek cfg.state,
            cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L], .majFindZero, cells_end.map .cell ++ .R :: v_tail⟩ ∧
        (∀ t, 0 < t → t ≤ t_sim → ∃ ct,
          V.runCfg t ⟨u₀ ++ [.L], if cfg.state = M.accept then .majFindZero else .clockSeek cfg.state,
            cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
        (∀ acc, runCfgProd V t_sim
          ⟨u₀ ++ [.L], if cfg.state = M.accept then .majFindZero else .clockSeek cfg.state,
            cells.map .cell ++ .R :: v_tail⟩ acc = acc)) := by
  intro rem
  induction rem with
  | zero =>
    intro cells cfg hrem hh_lt hwork hhead hmatched V
    by_cases hacc : cfg.state = M.accept
    · right
      refine ⟨0, 0, cfg, cells, le_rfl, rfl, hacc, rfl, fun i hi hic => rfl, hmatched, by simp, ?_, ?_, ?_⟩
      · simp [hacc, FiniteTapeMachine.runCfg]
      · intro t ht0 htle; omega
      · intro acc; simp [runCfgProd]
    · have h1 := pow2_sim_one_step M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        u₀ v_tail cells cfg hacc hh_lt hwork hhead hmatched
      rcases h1 with ⟨hnr, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hnck, _⟩
      · left
        refine ⟨by simpa [hacc] using hnr, ?_⟩
        intro k_tm cfg_acc hk_le hrun hacc_end
        have hk0 : k_tm = 0 := by omega
        subst hk0; simp [OneSidedTM.runSteps] at hrun; subst hrun; exact absurd hacc_end hacc
      · omega
  | succ rem ih =>
    intro cells cfg hrem hh_lt hwork hhead hmatched V
    by_cases hacc : cfg.state = M.accept
    · right
      refine ⟨0, 0, cfg, cells, by omega, rfl, hacc, rfl, fun i hi hic => rfl, hmatched, by simp, ?_, ?_, ?_⟩
      · simp [hacc, FiniteTapeMachine.runCfg]
      · intro t ht0 htle; omega
      · intro acc; simp [runCfgProd]
    · have h1 := pow2_sim_one_step M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        u₀ v_tail cells cfg hacc hh_lt hwork hhead hmatched
      rcases h1 with ⟨hnr, hbad⟩ | ⟨cfg', cells', t_step, hMstep, hh'_lt, hlen', hfields', hmatched', hck', hnck', hstep_r, hstep_nr, hstep_p⟩
      · left
        refine ⟨by simpa [hacc] using hnr, ?_⟩
        intro k_tm cfg_acc hk_le hrun hacc_end
        cases k_tm with
        | zero => simp [OneSidedTM.runSteps] at hrun; subst hrun; exact absurd hacc_end hacc
        | succ k_tm' =>
          simp only [OneSidedTM.runSteps] at hrun
          rcases hbad with h0 | hMnone | ⟨cfg', hM', hbound⟩
          · omega
          · rw [hMnone] at hrun; simp at hrun
          · rw [hM'] at hrun
            refine ⟨0, by omega, cfg', ?_, hbound⟩
            simp [OneSidedTM.runSteps, hM']
      · have hrem' : cells'.countP (fun c => !c.clock) = rem := by omega
        have hih := ih cells' cfg' hrem' hh'_lt
          (fun i hi => (hfields' i hi (by omega)).2.1)
          (fun i hi => (hfields' i hi (by omega)).2.2)
          hmatched'
        rcases hih with ⟨hnr', hbad'⟩ | ⟨k_tm', t_sim', cfg_acc, cells_end, hk_le', hMrun', hacc', hlen_end, hlbl_end, hmatched_end, hck_end, hsim_r, hsim_nr, hsim_p⟩
        · left
          refine ⟨?_, ?_⟩
          · rw [ite_eq_right hacc]
            intro hreach
            apply hnr'
            exact pow2_reachReset_det_skip M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
              hstep_r (fun s hs => by
                cases s with
                | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
                | succ s' =>
                  obtain ⟨ct, hct, hact⟩ := hstep_nr (s' + 1) (by omega) (by omega)
                  exact ⟨ct, hct, hact.2⟩)
              hreach
          · intro k_tm cfg_acc hk_le hrun hacc_end
            cases k_tm with
            | zero => simp [OneSidedTM.runSteps] at hrun; subst hrun; exact absurd hacc_end hacc
            | succ k_tm' =>
              simp only [OneSidedTM.runSteps, hMstep, Option.bind_some] at hrun
              obtain ⟨t, ht, ct, hct, hbd⟩ := hbad' k_tm' cfg_acc (by omega) hrun hacc_end
              refine ⟨t + 1, by omega, ct, ?_, by rw [← hlen']; exact hbd⟩
              simp only [OneSidedTM.runSteps, hMstep, Option.bind_some]
              exact hct
        · right
          rw [ite_eq_right hacc]
          obtain ⟨hcat_r, hcat_nr, hcat_p⟩ := pow2_concat_run V pow2Active
            hstep_r hsim_r hstep_p hsim_p hstep_nr hsim_nr
          refine ⟨k_tm' + 1, t_step + t_sim', cfg_acc, cells_end, by omega, ?_, hacc', by rw [hlen_end, hlen'], ?_, hmatched_end, by rw [hck_end, hck']; omega, hcat_r, hcat_nr, hcat_p⟩
          · simp only [OneSidedTM.runSteps, hMstep, Option.bind_some]; exact hMrun'
          · intro i hi hic
            have hi1 : i < cells'.length := by rw [← hlen_end]; exact hi
            exact (hlbl_end i hi hi1).trans (hfields' i hi1 hic).1

/-! #### 5.4 Stage 2.5 (`Strict Clock Majority`) -/

private lemma pow2_majFindZero_pass {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (cells pref : List (Pow2Cell Digit M.Γ)),
      (∀ x ∈ pref, ¬ (x.clock = false ∧ x.matched = false)) →
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (cells.countP (fun c => !c.clock && !c.matched) = 0 →
        ∃ t_done,
          V.runCfg t_done ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], .majCheckLeftover, (pref ++ cells).map .cell ++ .R :: v_tail⟩ ∧
          (∀ t, 0 < t → t ≤ t_done → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
          (∀ acc, runCfgProd V t_done
            ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, cells.map .cell ++ .R :: v_tail⟩ acc = acc)) ∧
      (0 < cells.countP (fun c => !c.clock && !c.matched) →
        ∃ (t_z : ℕ) (cells' : List (Pow2Cell Digit M.Γ)),
          cells'.length = (pref ++ cells).length ∧
          (∀ i (hi : i < cells'.length) (hic : i < (pref ++ cells).length),
            let c' := cells'[i]'hi
            let c := (pref ++ cells)[i]'hic
            c'.label = c.label ∧ c'.clock = c.clock) ∧
          cells'.countP (fun c => !c.clock && !c.matched) + 1 = (pref ++ cells).countP (fun c => !c.clock && !c.matched) ∧
          cells'.countP (fun c => c.clock && !c.matched) = (pref ++ cells).countP (fun c => c.clock && !c.matched) ∧
          V.runCfg t_z ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], .majFindOne, cells'.map .cell ++ .R :: v_tail⟩ ∧
          (∀ t, 0 < t → t ≤ t_z → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
          (∀ acc, runCfgProd V t_z
            ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, cells.map .cell ++ .R :: v_tail⟩ acc = acc)) := by
  intro cells
  induction cells with
  | nil =>
    intro pref hpref V
    constructor
    · intro _
      rcases List.eq_nil_or_concat pref with rfl | ⟨p₀, z, hpref_eq⟩
      · have hstep1 : V.stepCfg ⟨u₀ ++ [.L], .majFindZero, .R :: v_tail⟩ =
            some ⟨u₀, .majRewindFinal, .L :: .R :: v_tail⟩ := by
          simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hw1 : V.cfgWeight ⟨u₀ ++ [.L], .majFindZero, .R :: v_tail⟩ = 1 := by
          simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        have hstep2 : V.stepCfg ⟨u₀, .majRewindFinal, .L :: .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], .majCheckLeftover, .R :: v_tail⟩ := by
          simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hw2 : V.cfgWeight ⟨u₀, .majRewindFinal, .L :: .R :: v_tail⟩ = 1 := by
          simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active
          (by rw [V.runCfg_one]; exact hstep1) (by rw [V.runCfg_one]; exact hstep2)
          (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul])
          (fun acc => by rw [runCfgProd_one V _ _ _ hstep2, hw2, one_mul])
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep2, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
        exact ⟨_, by simpa using r, by simpa using nr, by simpa using pr⟩
      · rw [List.concat_eq_append] at hpref_eq
        subst hpref_eq
        have hne : p₀ ++ [z] ≠ [] := by simp
        obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
          pow2_rewind_from_R M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            .majFindZero .majRewindFinal (by simp [pow2Step]) (by simp [pow2Weight])
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) u₀ (p₀ ++ [z]) hne v_tail
        let cfg_L : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀, .majRewindFinal, .L :: (p₀ ++ [z]).map .cell ++ .R :: v_tail⟩
        let cfg_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀ ++ [.L], .majCheckLeftover, (p₀ ++ [z]).map .cell ++ .R :: v_tail⟩
        have hsL : V.stepCfg cfg_L = some cfg_next := by
          simp [cfg_L, cfg_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hwL : V.cfgWeight cfg_L = 1 := by
          simp [cfg_L, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active
          hrew_r (by rw [V.runCfg_one]; exact hsL)
          hrew_p
          (fun acc => by rw [runCfgProd_one V _ _ _ hsL, hwL, one_mul])
          (fun t ht0 htle => by
            by_cases ht_last : t = (p₀ ++ [z]).length + 1
            · subst ht_last
              exact ⟨⟨u₀, .majRewindFinal, .L :: (p₀ ++ [z]).map .cell ++ .R :: v_tail⟩,
                hrew_r, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
            · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t ht0 (by omega)
              exact ⟨ct, hct, by dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hsL, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
        exact ⟨_, by simpa [List.append_assoc, cfg_next] using r, by simpa [List.append_assoc] using nr, by simpa [List.append_assoc] using pr⟩
    · intro hpos; simp at hpos
  | cons c cs ih =>
    intro pref hpref V
    by_cases hc : c.clock = false ∧ c.matched = false
    · constructor
      · intro hzero; simp [hc.1, hc.2] at hzero
      · intro _
        let c' : Pow2Cell Digit M.Γ := { c with matched := true }
        have hrewL : ∃ t_rew, V.runCfg t_rew
            ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀, .majRewindForOne, .L :: (pref ++ c' :: cs).map .cell ++ .R :: v_tail⟩ ∧
            (∀ t, 0 < t → t ≤ t_rew → ∃ ct, V.runCfg t
              ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = some ct ∧ pow2Active ct) ∧
            (∀ acc, runCfgProd V t_rew
              ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ acc = acc) := by
          rcases List.eq_nil_or_concat pref with rfl | ⟨p₀, z, hpref_eq⟩
          · have hs1 : V.stepCfg ⟨u₀ ++ [.L], .majFindZero, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀, .majRewindForOne, .L :: .cell c' :: (cs.map .cell ++ .R :: v_tail)⟩ := by
              simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, hc.1, hc.2, c']
            have hw1 : V.cfgWeight ⟨u₀ ++ [.L], .majFindZero, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
              simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
            refine ⟨1, by simpa using (by rw [V.runCfg_one]; exact hs1), ?_, ?_⟩
            · intro t ht0 htle; rcases (show t = 1 by omega) with rfl; exact ⟨_, by simpa using (by rw [V.runCfg_one]; exact hs1), ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
            · intro acc; simpa using (by rw [runCfgProd_one V _ _ _ hs1, hw1, one_mul] : runCfgProd V 1 _ acc = acc)
          · rw [List.concat_eq_append] at hpref_eq
            subst hpref_eq
            have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell ≠ [] := by simp
            have hdrop : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).dropLast =
                u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ p₀.map .cell := by
              rw [List.map_append, List.map_singleton, ← List.append_assoc,
                List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
            have hlast : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).getLast hne = .cell z :=
              pow2_u₀L_cells_getLast u₀ p₀ z hne
            have hs1 : V.stepCfg ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .majFindZero, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀ ++ [.L] ++ p₀.map .cell, .majRewindForOne, .cell z :: ((c' :: cs).map .cell ++ .R :: v_tail)⟩ := by
              dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
              rw [ite_eq_left hc]; simp only [hne, ↓reduceDIte, hdrop, hlast, List.map_cons, List.cons_append, c']
            have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .majFindZero, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
              simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
            obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
              pow2_rewind_cells M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
                .majRewindForOne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) u₀ p₀ z
                ((c' :: cs).map .cell ++ .R :: v_tail)
            obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hs1)
              (by simpa [List.append_assoc] using hrew_r)
              (fun acc => by rw [runCfgProd_one V _ _ _ hs1, hw1, one_mul]) hrew_p
              (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hs1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              (fun t ht0 htle => by
                by_cases ht_last : t = p₀.length + 1
                · subst ht_last
                  exact ⟨⟨u₀, .majRewindForOne, .L :: ((p₀ ++ [z]) ++ c' :: cs).map .cell ++ .R :: v_tail⟩,
                    by simpa [List.append_assoc] using hrew_r,
                    ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
                · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t (by omega)
                  exact ⟨ct, hct, by dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
            exact ⟨_, by simpa [List.append_assoc] using r, nr, pr⟩
        rcases hrewL with ⟨t_rew, hrew_r, hrew_nr, hrew_p⟩
        let cfg_L : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀, .majRewindForOne, .L :: (pref ++ c' :: cs).map .cell ++ .R :: v_tail⟩
        let cfg_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀ ++ [.L], .majFindOne, (pref ++ c' :: cs).map .cell ++ .R :: v_tail⟩
        have hsL : V.stepCfg cfg_L = some cfg_next := by
          simp [cfg_L, cfg_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hwL : V.cfgWeight cfg_L = 1 := by
          simp [cfg_L, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active hrew_r (by rw [V.runCfg_one]; exact hsL)
          hrew_p (fun acc => by rw [runCfgProd_one V _ _ _ hsL, hwL, one_mul]) hrew_nr
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hsL, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
        refine ⟨_, pref ++ c' :: cs, by simp, ?_, ?_, ?_, r, nr, pr⟩
        · intro i hi hic
          by_cases hlt : i < pref.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]; exact ⟨rfl, rfl⟩
          · have hge : pref.length ≤ i := Nat.le_of_not_lt hlt
            rw [List.getElem_append_right hge, List.getElem_append_right hge]
            rcases Nat.eq_zero_or_pos (i - pref.length) with h0 | hpos_i
            · simp [h0, c']
            · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_i)
              simp [hm]
        · simp [List.countP_append, c', hc.1, hc.2]; omega
        · simp [List.countP_append, c', hc.1, hc.2]
    · have hstep1 : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero,
            .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
          some ⟨u₀ ++ [.L] ++ (pref ++ [c]).map .cell, .majFindZero, cs.map .cell ++ .R :: v_tail⟩ := by
        dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        rw [ite_eq_right hc]; simp [List.append_assoc]
      have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindZero,
            .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
        simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
      have hpref' : ∀ x ∈ pref ++ [c], ¬ (x.clock = false ∧ x.matched = false) := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hpref x hx; exact hc
      have hcnt_c : (!c.clock && !c.matched) = false := by
        cases hcl : c.clock <;> cases hma : c.matched <;> simp_all
      constructor
      · intro hzero
        have hcs_zero : cs.countP (fun x => !x.clock && !x.matched) = 0 := by
          simp only [List.countP_cons, hcnt_c, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hzero
          exact hzero
        obtain ⟨t_ih, ih_r, ih_nr, ih_p⟩ := (ih (pref ++ [c]) hpref').1 hcs_zero
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hstep1)
          ih_r (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul]) ih_p
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          ih_nr
        exact ⟨1 + t_ih, by simpa [List.append_assoc] using r, nr, pr⟩
      · intro hpos
        have hcs_pos : 0 < cs.countP (fun x => !x.clock && !x.matched) := by
          simpa [List.countP_cons, hcnt_c] using hpos
        obtain ⟨t_ih, cells', hc'_len, hc'_fields, hc'_0, hc'_1, ih_r, ih_nr, ih_p⟩ :=
          (ih (pref ++ [c]) hpref').2 hcs_pos
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hstep1)
          ih_r (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul]) ih_p
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          ih_nr
        have hassoc : pref ++ [c] ++ cs = pref ++ c :: cs := by simp
        rw [hassoc] at hc'_len hc'_fields hc'_0 hc'_1
        exact ⟨1 + t_ih, cells', hc'_len, hc'_fields, hc'_0, hc'_1, r, nr, pr⟩

private lemma pow2_majFindOne_pass {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (cells pref : List (Pow2Cell Digit M.Γ)),
      (∀ x ∈ pref, ¬ (x.clock = true ∧ x.matched = false)) →
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (cells.countP (fun c => c.clock && !c.matched) = 0 →
        V.runCfg cells.length ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne, cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (pref ++ cells).map .cell, .majFindOne, .R :: v_tail⟩ ∧
        (∀ t, 0 < t → t ≤ cells.length → ∃ ct,
          V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
        V.stepCfg ⟨u₀ ++ [.L] ++ (pref ++ cells).map .cell, .majFindOne, .R :: v_tail⟩ = none) ∧
      (0 < cells.countP (fun c => c.clock && !c.matched) →
        ∃ (t_o : ℕ) (cells' : List (Pow2Cell Digit M.Γ)),
          cells'.length = (pref ++ cells).length ∧
          (∀ i (hi : i < cells'.length) (hic : i < (pref ++ cells).length),
            let c' := cells'[i]'hi
            let c := (pref ++ cells)[i]'hic
            c'.label = c.label ∧ c'.clock = c.clock) ∧
          cells'.countP (fun c => !c.clock && !c.matched) = (pref ++ cells).countP (fun c => !c.clock && !c.matched) ∧
          cells'.countP (fun c => c.clock && !c.matched) + 1 = (pref ++ cells).countP (fun c => c.clock && !c.matched) ∧
          V.runCfg t_o ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], .majFindZero, cells'.map .cell ++ .R :: v_tail⟩ ∧
          (∀ t, 0 < t → t ≤ t_o → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
          (∀ acc, runCfgProd V t_o
            ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne, cells.map .cell ++ .R :: v_tail⟩ acc = acc)) := by
  intro cells
  induction cells with
  | nil =>
    intro pref hpref V
    constructor
    · intro _; refine ⟨by simp [FiniteTapeMachine.runCfg], fun _ h0 hl => by simp at hl; omega, ?_⟩
      simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
    · intro hpos; simp at hpos
  | cons c cs ih =>
    intro pref hpref V
    by_cases hc : c.clock = true ∧ c.matched = false
    · constructor
      · intro hzero; simp [hc.1, hc.2] at hzero
      · intro _
        let c' : Pow2Cell Digit M.Γ := { c with matched := true }
        have hrewL : ∃ t_rew, V.runCfg t_rew
            ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀, .majRewindLoop, .L :: (pref ++ c' :: cs).map .cell ++ .R :: v_tail⟩ ∧
            (∀ t, 0 < t → t ≤ t_rew → ∃ ct, V.runCfg t
              ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = some ct ∧ pow2Active ct) ∧
            (∀ acc, runCfgProd V t_rew
              ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ acc = acc) := by
          rcases List.eq_nil_or_concat pref with rfl | ⟨p₀, z, hpref_eq⟩
          · have hs1 : V.stepCfg ⟨u₀ ++ [.L], .majFindOne, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀, .majRewindLoop, .L :: .cell c' :: (cs.map .cell ++ .R :: v_tail)⟩ := by
              simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, hc.1, hc.2, c']
            have hw1 : V.cfgWeight ⟨u₀ ++ [.L], .majFindOne, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
              simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
            refine ⟨1, by simpa using (by rw [V.runCfg_one]; exact hs1), ?_, ?_⟩
            · intro t ht0 htle; rcases (show t = 1 by omega) with rfl; exact ⟨_, by simpa using (by rw [V.runCfg_one]; exact hs1), ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
            · intro acc; simpa using (by rw [runCfgProd_one V _ _ _ hs1, hw1, one_mul] : runCfgProd V 1 _ acc = acc)
          · rw [List.concat_eq_append] at hpref_eq
            subst hpref_eq
            have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell ≠ [] := by simp
            have hdrop : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).dropLast =
                u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ p₀.map .cell := by
              rw [List.map_append, List.map_singleton, ← List.append_assoc,
                List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
            have hlast : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).getLast hne = .cell z :=
              pow2_u₀L_cells_getLast u₀ p₀ z hne
            have hs1 : V.stepCfg ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .majFindOne, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀ ++ [.L] ++ p₀.map .cell, .majRewindLoop, .cell z :: ((c' :: cs).map .cell ++ .R :: v_tail)⟩ := by
              dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
              rw [ite_eq_left hc]; simp only [hne, ↓reduceDIte, hdrop, hlast, List.map_cons, List.cons_append, c']
            have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .majFindOne, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
              simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
            obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
              pow2_rewind_cells M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
                .majRewindLoop (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) u₀ p₀ z
                ((c' :: cs).map .cell ++ .R :: v_tail)
            obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hs1)
              (by simpa [List.append_assoc] using hrew_r)
              (fun acc => by rw [runCfgProd_one V _ _ _ hs1, hw1, one_mul]) hrew_p
              (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hs1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              (fun t ht0 htle => by
                by_cases ht_last : t = p₀.length + 1
                · subst ht_last
                  exact ⟨⟨u₀, .majRewindLoop, .L :: ((p₀ ++ [z]) ++ c' :: cs).map .cell ++ .R :: v_tail⟩,
                    by simpa [List.append_assoc] using hrew_r,
                    ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
                · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t (by omega)
                  exact ⟨ct, hct, by dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
            exact ⟨_, by simpa [List.append_assoc] using r, nr, pr⟩
        rcases hrewL with ⟨t_rew, hrew_r, hrew_nr, hrew_p⟩
        let cfg_L : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀, .majRewindLoop, .L :: (pref ++ c' :: cs).map .cell ++ .R :: v_tail⟩
        let cfg_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀ ++ [.L], .majFindZero, (pref ++ c' :: cs).map .cell ++ .R :: v_tail⟩
        have hsL : V.stepCfg cfg_L = some cfg_next := by
          simp [cfg_L, cfg_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hwL : V.cfgWeight cfg_L = 1 := by
          simp [cfg_L, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active hrew_r (by rw [V.runCfg_one]; exact hsL)
          hrew_p (fun acc => by rw [runCfgProd_one V _ _ _ hsL, hwL, one_mul]) hrew_nr
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hsL, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
        refine ⟨_, pref ++ c' :: cs, by simp, ?_, ?_, ?_, r, nr, pr⟩
        · intro i hi hic
          by_cases hlt : i < pref.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]; exact ⟨rfl, rfl⟩
          · have hge : pref.length ≤ i := Nat.le_of_not_lt hlt
            rw [List.getElem_append_right hge, List.getElem_append_right hge]
            rcases Nat.eq_zero_or_pos (i - pref.length) with h0 | hpos_i
            · simp [h0, c']
            · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_i)
              simp [hm]
        · simp [List.countP_append, c', hc.1, hc.2]
        · simp [List.countP_append, c', hc.1, hc.2]; omega
    · have hstep1 : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne,
            .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
          some ⟨u₀ ++ [.L] ++ (pref ++ [c]).map .cell, .majFindOne, cs.map .cell ++ .R :: v_tail⟩ := by
        dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        rw [ite_eq_right hc]; simp [List.append_assoc]
      have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne,
            .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
        simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
      have hpref' : ∀ x ∈ pref ++ [c], ¬ (x.clock = true ∧ x.matched = false) := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hpref x hx; exact hc
      have hcnt_c : (c.clock && !c.matched) = false := by
        cases hcl : c.clock <;> cases hma : c.matched <;> simp_all
      constructor
      · intro hzero
        have hcs_zero : cs.countP (fun x => x.clock && !x.matched) = 0 := by
          simp only [List.countP_cons, hcnt_c, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hzero
          exact hzero
        obtain ⟨ih_r, ih_nr, ih_halt⟩ := (ih (pref ++ [c]) hpref').1 hcs_zero
        have hr_cat : V.runCfg (1 + cs.length) ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne,
              .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀ ++ [.L] ++ (pref ++ [c] ++ cs).map .cell, .majFindOne, .R :: v_tail⟩ := by
          rw [V.runCfg_add, V.runCfg_one, hstep1, Option.bind_some]; exact ih_r
        have hnr_cat : ∀ t, 0 < t → t ≤ (c :: cs).length → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .majFindOne,
              (.cell c :: cs.map .cell) ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct := by
          intro t ht0 htle
          by_cases ht1 : t = 1
          · subst ht1; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
          · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
            rw [hm, V.runCfg_add 1 m, V.runCfg_one, List.cons_append, hstep1, Option.bind_some]
            exact ih_nr m (by omega) (by simp only [List.length_cons] at htle; omega)
        refine ⟨by rw [List.length_cons, Nat.add_comm cs.length 1]; simpa [List.append_assoc] using hr_cat,
          hnr_cat, by simpa [List.append_assoc] using ih_halt⟩
      · intro hpos
        have hcs_pos : 0 < cs.countP (fun x => x.clock && !x.matched) := by
          simpa [List.countP_cons, hcnt_c] using hpos
        obtain ⟨t_ih, cells', hc'_len, hc'_fields, hc'_0, hc'_1, ih_r, ih_nr, ih_p⟩ :=
          (ih (pref ++ [c]) hpref').2 hcs_pos
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hstep1)
          ih_r (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul]) ih_p
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          ih_nr
        have hassoc : pref ++ [c] ++ cs = pref ++ c :: cs := by simp
        rw [hassoc] at hc'_len hc'_fields hc'_0 hc'_1
        exact ⟨1 + t_ih, cells', hc'_len, hc'_fields, hc'_0, hc'_1, r, nr, pr⟩

private lemma pow2_majCheckLeftover_pass {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (cells pref : List (Pow2Cell Digit M.Γ)),
      (∀ x ∈ pref, ¬ (x.clock = true ∧ x.matched = false)) →
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (cells.countP (fun c => c.clock && !c.matched) = 0 →
        V.runCfg cells.length ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover, cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ (pref ++ cells).map .cell, .majCheckLeftover, .R :: v_tail⟩ ∧
        (∀ t, 0 < t → t ≤ cells.length → ∃ ct,
          V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
        V.stepCfg ⟨u₀ ++ [.L] ++ (pref ++ cells).map .cell, .majCheckLeftover, .R :: v_tail⟩ = none) ∧
      (0 < cells.countP (fun c => c.clock && !c.matched) →
        ∃ t_ok,
          V.runCfg t_ok ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], .resetScan true, (pref ++ cells).map .cell ++ .R :: v_tail⟩ ∧
          (∀ t, 0 < t → t ≤ t_ok → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
          (∀ acc, runCfgProd V t_ok
            ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover, cells.map .cell ++ .R :: v_tail⟩ acc = acc)) := by
  intro cells
  induction cells with
  | nil =>
    intro pref hpref V
    constructor
    · intro _; refine ⟨by simp [FiniteTapeMachine.runCfg], fun _ h0 hl => by simp at hl; omega, ?_⟩
      simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
    · intro hpos; simp at hpos
  | cons c cs ih =>
    intro pref hpref V
    by_cases hc : c.clock = true ∧ c.matched = false
    · constructor
      · intro hzero; simp [hc.1, hc.2] at hzero
      · intro _
        have hrewL : ∃ t_rew, V.runCfg t_rew
            ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀, .majSuccessRewind, .L :: (pref ++ c :: cs).map .cell ++ .R :: v_tail⟩ ∧
            (∀ t, 0 < t → t ≤ t_rew → ∃ ct, V.runCfg t
              ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = some ct ∧ pow2Active ct) ∧
            (∀ acc, runCfgProd V t_rew
              ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ acc = acc) := by
          rcases List.eq_nil_or_concat pref with rfl | ⟨p₀, z, hpref_eq⟩
          · have hs1 : V.stepCfg ⟨u₀ ++ [.L], .majCheckLeftover, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀, .majSuccessRewind, .L :: .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ := by
              simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, hc.1, hc.2]
            have hw1 : V.cfgWeight ⟨u₀ ++ [.L], .majCheckLeftover, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
              simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
            refine ⟨1, by simpa using (by rw [V.runCfg_one]; exact hs1), ?_, ?_⟩
            · intro t ht0 htle; rcases (show t = 1 by omega) with rfl; exact ⟨_, by simpa using (by rw [V.runCfg_one]; exact hs1), ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
            · intro acc; simpa using (by rw [runCfgProd_one V _ _ _ hs1, hw1, one_mul] : runCfgProd V 1 _ acc = acc)
          · rw [List.concat_eq_append] at hpref_eq
            subst hpref_eq
            have hne : u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell ≠ [] := by simp
            have hdrop : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).dropLast =
                u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ p₀.map .cell := by
              rw [List.map_append, List.map_singleton, ← List.append_assoc,
                List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
            have hlast : (u₀ ++ ([Pow2Alph.L] : List (Pow2Alph Digit M.Γ)) ++ (p₀ ++ [z]).map Pow2Alph.cell).getLast hne = .cell z :=
              pow2_u₀L_cells_getLast u₀ p₀ z hne
            have hs1 : V.stepCfg ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .majCheckLeftover, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
                some ⟨u₀ ++ [.L] ++ p₀.map .cell, .majSuccessRewind, .cell z :: ((c :: cs).map .cell ++ .R :: v_tail)⟩ := by
              dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
              rw [ite_eq_left hc]; simp only [hne, ↓reduceDIte, hdrop, hlast, List.map_cons, List.cons_append]
            have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ (p₀ ++ [z]).map .cell, .majCheckLeftover, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
              simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
            obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
              pow2_rewind_cells M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
                .majSuccessRewind (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) u₀ p₀ z
                ((c :: cs).map .cell ++ .R :: v_tail)
            obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hs1)
              (by simpa [List.append_assoc] using hrew_r)
              (fun acc => by rw [runCfgProd_one V _ _ _ hs1, hw1, one_mul]) hrew_p
              (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hs1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
              (fun t ht0 htle => by
                by_cases ht_last : t = p₀.length + 1
                · subst ht_last
                  exact ⟨⟨u₀, .majSuccessRewind, .L :: ((p₀ ++ [z]) ++ c :: cs).map .cell ++ .R :: v_tail⟩,
                    by simpa [List.append_assoc] using hrew_r,
                    ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
                · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t (by omega)
                  exact ⟨ct, hct, by dsimp only [pow2Active]; rw [hst]; exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
            exact ⟨_, by simpa [List.append_assoc] using r, nr, pr⟩
        rcases hrewL with ⟨t_rew, hrew_r, hrew_nr, hrew_p⟩
        let cfg_L : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀, .majSuccessRewind, .L :: (pref ++ c :: cs).map .cell ++ .R :: v_tail⟩
        let cfg_next : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
          ⟨u₀ ++ [.L], .resetScan true, (pref ++ c :: cs).map .cell ++ .R :: v_tail⟩
        have hsL : V.stepCfg cfg_L = some cfg_next := by
          simp [cfg_L, cfg_next, V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        have hwL : V.cfgWeight cfg_L = 1 := by
          simp [cfg_L, V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active hrew_r (by rw [V.runCfg_one]; exact hsL)
          hrew_p (fun acc => by rw [runCfgProd_one V _ _ _ hsL, hwL, one_mul]) hrew_nr
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hsL, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
        exact ⟨_, r, nr, pr⟩
    · have hstep1 : V.stepCfg ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover,
            .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
          some ⟨u₀ ++ [.L] ++ (pref ++ [c]).map .cell, .majCheckLeftover, cs.map .cell ++ .R :: v_tail⟩ := by
        dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
        rw [ite_eq_right hc]; simp [List.append_assoc]
      have hw1 : V.cfgWeight ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover,
            .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
        simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
      have hpref' : ∀ x ∈ pref ++ [c], ¬ (x.clock = true ∧ x.matched = false) := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hpref x hx; exact hc
      have hcnt_c : (c.clock && !c.matched) = false := by
        cases hcl : c.clock <;> cases hma : c.matched <;> simp_all
      constructor
      · intro hzero
        have hcs_zero : cs.countP (fun x => x.clock && !x.matched) = 0 := by
          simp only [List.countP_cons, hcnt_c, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hzero
          exact hzero
        obtain ⟨ih_r, ih_nr, ih_halt⟩ := (ih (pref ++ [c]) hpref').1 hcs_zero
        have hr_cat : V.runCfg (1 + cs.length) ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover,
              .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
            some ⟨u₀ ++ [.L] ++ (pref ++ [c] ++ cs).map .cell, .majCheckLeftover, .R :: v_tail⟩ := by
          rw [V.runCfg_add, V.runCfg_one, hstep1, Option.bind_some]; exact ih_r
        have hnr_cat : ∀ t, 0 < t → t ≤ (c :: cs).length → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L] ++ pref.map .cell, .majCheckLeftover,
              (.cell c :: cs.map .cell) ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct := by
          intro t ht0 htle
          by_cases ht1 : t = 1
          · subst ht1; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩
          · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
            rw [hm, V.runCfg_add 1 m, V.runCfg_one, List.cons_append, hstep1, Option.bind_some]
            exact ih_nr m (by omega) (by simp only [List.length_cons] at htle; omega)
        refine ⟨by rw [List.length_cons, Nat.add_comm cs.length 1]; simpa [List.append_assoc] using hr_cat,
          hnr_cat, by simpa [List.append_assoc] using ih_halt⟩
      · intro hpos
        have hcs_pos : 0 < cs.countP (fun x => x.clock && !x.matched) := by
          simpa [List.countP_cons, hcnt_c] using hpos
        obtain ⟨t_ih, ih_r, ih_nr, ih_p⟩ := (ih (pref ++ [c]) hpref').2 hcs_pos
        obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hstep1)
          ih_r (fun acc => by rw [runCfgProd_one V _ _ _ hstep1, hw1, one_mul]) ih_p
          (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep1, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
          ih_nr
        exact ⟨1 + t_ih, by simpa [List.append_assoc] using r, nr, pr⟩

private lemma pow2_maj_phase {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (m0 : ℕ) (cells : List (Pow2Cell Digit M.Γ)),
      cells.countP (fun c => !c.clock && !c.matched) = m0 →
      let m1 := cells.countP (fun c => c.clock && !c.matched)
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (m0 < m1 →
        ∃ (t_maj : ℕ) (cells' : List (Pow2Cell Digit M.Γ)),
          cells'.length = cells.length ∧
          (∀ i (hi : i < cells'.length) (hic : i < cells.length), (cells'[i]'hi).label = (cells[i]'hic).label) ∧
          V.runCfg t_maj ⟨u₀ ++ [.L], .majFindZero, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], .resetScan true, cells'.map .cell ++ .R :: v_tail⟩ ∧
          (∀ t, 0 < t → t ≤ t_maj → ∃ ct,
            V.runCfg t ⟨u₀ ++ [.L], .majFindZero, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
          (∀ acc, runCfgProd V t_maj
            ⟨u₀ ++ [.L], .majFindZero, cells.map .cell ++ .R :: v_tail⟩ acc = acc)) ∧
      (m1 ≤ m0 →
        ¬ pow2ReachReset M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          ⟨u₀ ++ [.L], .majFindZero, cells.map .cell ++ .R :: v_tail⟩) := by
  intro m0
  induction m0 with
  | zero =>
    intro cells hm0 m1 V
    have hz := pow2_majFindZero_pass M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail cells [] (fun _ hx => by simp at hx)
    obtain ⟨t_done, hdone_r, hdone_nr, hdone_p⟩ := hz.1 hm0
    have hchk := pow2_majCheckLeftover_pass M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail cells [] (fun _ hx => by simp at hx)
    simp only [List.nil_append, List.map_nil, List.append_nil] at hdone_r hdone_nr hdone_p hchk
    constructor
    · intro hlt
      have hm1_pos : 0 < m1 := by omega
      obtain ⟨t_ok, hok_r, hok_nr, hok_p⟩ := hchk.2 hm1_pos
      obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active hdone_r hok_r hdone_p hok_p hdone_nr hok_nr
      exact ⟨_, cells, rfl, fun i hi hic => rfl, r, nr, pr⟩
    · intro hle
      have hm1_0 : m1 = 0 := by omega
      obtain ⟨hchk_r, hchk_nr, hchk_halt⟩ := hchk.1 hm1_0
      have r_end : V.runCfg (t_done + cells.length) ⟨u₀ ++ [.L], .majFindZero, cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L] ++ cells.map .cell, .majCheckLeftover, .R :: v_tail⟩ := by
        rw [V.runCfg_add, hdone_r, Option.bind_some]; exact hchk_r
      refine pow2_reachReset_det_halt M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        r_end hchk_halt (fun s hs => by
          cases s with
          | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
          | succ s' =>
            by_cases hle1 : s' + 1 ≤ t_done
            · obtain ⟨ct, hct, hact⟩ := hdone_nr (s' + 1) (by omega) hle1; exact ⟨ct, hct, hact.2⟩
            · obtain ⟨ct, hct, hact⟩ := hchk_nr (s' + 1 - t_done) (by omega) (by omega)
              refine ⟨ct, ?_, hact.2⟩
              rw [show s' + 1 = t_done + (s' + 1 - t_done) by omega, V.runCfg_add, hdone_r, Option.bind_some]
              exact hct)
  | succ m0 ih =>
    intro cells hm0 m1 V
    have hz := (pow2_majFindZero_pass M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail cells [] (fun _ hx => by simp at hx)).2 (by omega)
    rcases hz with ⟨t_z, cells₁, hc1_len, hc1_fields, hc1_0, hc1_1, hz_r, hz_nr, hz_p⟩
    simp only [List.nil_append, List.map_nil, List.append_nil] at hc1_len hc1_fields hc1_0 hc1_1 hz_r hz_nr hz_p
    have ho := pow2_majFindOne_pass M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail cells₁ [] (fun _ hx => by simp at hx)
    simp only [List.nil_append, List.map_nil, List.append_nil] at ho
    constructor
    · intro hlt
      have hm1_pos : 0 < cells₁.countP (fun c => c.clock && !c.matched) := by dsimp [m1] at hlt; omega
      obtain ⟨t_o, cells₂, hc2_len, hc2_fields, hc2_0, hc2_1, ho_r, ho_nr, ho_p⟩ := ho.2 hm1_pos
      have hm0_2 : cells₂.countP (fun c => !c.clock && !c.matched) = m0 := by omega
      have hlt_2 : m0 < cells₂.countP (fun c => c.clock && !c.matched) := by dsimp [m1] at hlt; omega
      obtain ⟨t_ih, cells', hc'_len, hc'_fields, hih_r, hih_nr, hih_p⟩ := (ih cells₂ hm0_2).1 hlt_2
      obtain ⟨r1, nr1, p1⟩ := pow2_concat_run V pow2Active hz_r ho_r hz_p ho_p hz_nr ho_nr
      obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active r1 hih_r p1 hih_p nr1 hih_nr
      refine ⟨_, cells', by rw [hc'_len, hc2_len, hc1_len], ?_, r, nr, pr⟩
      intro i hi hic
      have hi2 : i < cells₂.length := by rw [← hc'_len]; exact hi
      have hi1 : i < cells₁.length := by rw [← hc2_len]; exact hi2
      exact (hc'_fields i hi hi2).trans ((hc2_fields i hi2 hi1).1.trans (hc1_fields i hi1 hic).1)
    · intro hle
      by_cases hm1_0 : cells₁.countP (fun c => c.clock && !c.matched) = 0
      · obtain ⟨ho_r, ho_nr, ho_halt⟩ := ho.1 hm1_0
        have r_end : V.runCfg (t_z + cells₁.length) ⟨u₀ ++ [.L], .majFindZero, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L] ++ cells₁.map .cell, .majFindOne, .R :: v_tail⟩ := by
          rw [V.runCfg_add, hz_r, Option.bind_some]; exact ho_r
        exact pow2_reachReset_det_halt M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          r_end ho_halt (fun s hs => by
            cases s with
            | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
            | succ s' =>
              by_cases hle1 : s' + 1 ≤ t_z
              · obtain ⟨ct, hct, hact⟩ := hz_nr (s' + 1) (by omega) hle1; exact ⟨ct, hct, hact.2⟩
              · obtain ⟨ct, hct, hact⟩ := ho_nr (s' + 1 - t_z) (by omega) (by omega)
                refine ⟨ct, ?_, hact.2⟩
                rw [show s' + 1 = t_z + (s' + 1 - t_z) by omega, V.runCfg_add, hz_r, Option.bind_some]
                exact hct)
      · have hm1_pos : 0 < cells₁.countP (fun c => c.clock && !c.matched) := Nat.pos_of_ne_zero hm1_0
        obtain ⟨t_o, cells₂, hc2_len, hc2_fields, hc2_0, hc2_1, ho_r, ho_nr, ho_p⟩ := ho.2 hm1_pos
        have hm0_2 : cells₂.countP (fun c => !c.clock && !c.matched) = m0 := by omega
        have hle_2 : cells₂.countP (fun c => c.clock && !c.matched) ≤ m0 := by dsimp [m1] at hle; omega
        have hih_halt := (ih cells₂ hm0_2).2 hle_2
        obtain ⟨r1, nr1, _⟩ := pow2_concat_run V pow2Active hz_r ho_r hz_p ho_p hz_nr ho_nr
        intro hreach
        apply hih_halt
        exact pow2_reachReset_det_skip M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          r1 (fun s hs => by
            cases s with
            | zero => exact ⟨_, rfl, by intro h; cases h.1⟩
            | succ s' => obtain ⟨ct, hct, hact⟩ := nr1 (s' + 1) (by omega) (by omega); exact ⟨ct, hct, hact.2⟩)
          hreach

/-! #### 5.5 Stage 3 (`Reset`) -/

private lemma pow2_resetScan_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (cells : List (Pow2Cell Digit M.Γ)) (isFirst : Bool),
      let resetCells := cells.mapIdx fun i c =>
        Pow2Cell.mk c.label (c.label.initWork M) (isFirst && decide (i = 0)) false true false
      let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      V.runCfg cells.length ⟨u₀, .resetScan isFirst, cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ resetCells.map .cell, .resetScan (if cells = [] then isFirst else false), .R :: v_tail⟩ ∧
      (∀ t, 0 < t → t ≤ cells.length → ∃ ct,
        V.runCfg t ⟨u₀, .resetScan isFirst, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
      (∀ acc, runCfgProd V cells.length ⟨u₀, .resetScan isFirst, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
  intro cells
  induction cells generalizing u₀ with
  | nil => intro isFirst; refine ⟨by simp; rfl, fun _ h0 hl => by simp at hl; omega, fun _ => rfl⟩
  | cons c cs ih =>
    intro isFirst
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    let c' : Pow2Cell Digit M.Γ := ⟨c.label, c.label.initWork M, isFirst, false, true, false⟩
    have hstep : V.stepCfg ⟨u₀, .resetScan isFirst, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ =
        some ⟨u₀ ++ [.cell c'], .resetScan false, cs.map .cell ++ .R :: v_tail⟩ := by
      simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, c']
    have hw : V.cfgWeight ⟨u₀, .resetScan isFirst, .cell c :: (cs.map .cell ++ .R :: v_tail)⟩ = 1 := by
      simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
    obtain ⟨ih_r, ih_nr, ih_p⟩ := ih (u₀ ++ [.cell c']) false
    rw [List.length_cons, Nat.add_comm cs.length 1, List.map_cons, List.cons_append]
    obtain ⟨r, nr, pr⟩ := pow2_concat_run V pow2Active (by rw [V.runCfg_one]; exact hstep)
      ih_r (fun acc => by rw [runCfgProd_one V _ _ _ hstep, hw, one_mul]) ih_p
      (fun t ht0 htle => by rcases (show t = 1 by omega) with rfl; exact ⟨_, by rw [V.runCfg_one]; exact hstep, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩⟩)
      ih_nr
    have hcons_ne : c :: cs ≠ [] := by simp
    have hif_f : (if cs = [] then false else false) = false := by cases cs <;> rfl
    have hmapIdx : (c :: cs).mapIdx (fun i x =>
        Pow2Cell.mk x.label (x.label.initWork M) (isFirst && decide (i = 0)) false true false) =
        c' :: cs.mapIdx (fun i x => Pow2Cell.mk x.label (x.label.initWork M) false false true false) := by
      simp [List.mapIdx_cons, c']
    rw [hif_f] at r
    simp only [hcons_ne, ↓reduceIte, hmapIdx, List.map_cons, List.cons_append, List.append_assoc] at r ⊢
    exact ⟨by simpa [Bool.false_and] using r, nr, pr⟩

private lemma pow2_reset_phase_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ))
    (w_e : List Digit) (n p : ℕ)
    (cells : List (Pow2Cell Digit M.Γ))
    (hc_len : cells.length = w_e.length + n + 2 + p)
    (hlbl : ∀ i (hi : i < cells.length),
      (cells[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length]; omega)) :
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    let N := w_e.length + n + 2 + p
    V.runCfg (2 * N + 1) ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀, .resetRewind, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ ∧
    V.runCfg (2 * N + 2) ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀, .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ ∧
    (∀ t, 0 < t → t < 2 * N + 1 → ∃ ct,
      V.runCfg t ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) ∧
    (∀ t, 0 < t → t ≤ 2 * N + 1 → ∃ ct,
      V.runCfg t ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ = some ct ∧ ct.state ≠ .start) ∧
    (∀ acc, runCfgProd V (2 * N + 2)
      ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ acc = closeWeight * acc) := by
  intro V N
  have hreset_eq : cells.mapIdx (fun i c => Pow2Cell.mk c.label (c.label.initWork M) (true && decide (i = 0)) false true false) =
      pow2CanonInitCells M w_e n p := by
    apply List.ext_getElem
    · simp [pow2CanonInitCells_length, hc_len]
    · intro i hi1 hi2
      rw [pow2CanonInitCells_length] at hi2
      have hic : i < cells.length := by simpa using hi1
      simp only [List.getElem_mapIdx, Bool.true_and,
        pow2CanonInitCells_getElem M w_e n p i (by rw [canonClockLabels_length]; omega),
        hlbl i hic]
  obtain ⟨hscan_r, hscan_nr, hscan_p⟩ :=
    pow2_resetScan_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (u₀ ++ [.L]) v_tail cells true
  rw [hreset_eq] at hscan_r
  have hrew_ne : pow2CanonInitCells M w_e n p ≠ [] := by
    intro h; have := congrArg List.length h
    simp only [List.length_nil] at this; rw [pow2CanonInitCells_length] at this; omega
  have hs_R : pow2Step M exactTarget (.resetScan (if cells = [] then true else false)) .R =
      some (.resetRewind, .R, .left) := by
    cases cells <;> simp [pow2Step]
  have hw_R : pow2Weight idxWeight closeWeight (.resetScan (if cells = [] then true else false) : Pow2State M.State k) (.R : Pow2Alph Digit M.Γ) = 1 := by
    cases cells <;> simp [pow2Weight]
  obtain ⟨hrew_r, hrew_stay, hrew_p⟩ :=
    pow2_rewind_from_R M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      (.resetScan (if cells = [] then true else false)) .resetRewind hs_R hw_R
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
      u₀ (pow2CanonInitCells M w_e n p) hrew_ne v_tail
  have hlen_canon : (pow2CanonInitCells M w_e n p).length = N := pow2CanonInitCells_length M w_e n p
  have h21 : 2 * N + 1 = cells.length + ((pow2CanonInitCells M w_e n p).length + 1) := by
    dsimp only [N]; rw [hc_len, hlen_canon]; omega
  obtain ⟨r21, nr21, p21⟩ := pow2_concat_run V (fun ct => ct.state ≠ .start) hscan_r
    hrew_r hscan_p hrew_p
    (fun t ht0 htle => by
      obtain ⟨ct, hct, hact⟩ := hscan_nr t ht0 htle
      exact ⟨ct, hct, hact.1⟩)
    (fun t ht0 htle => by
      by_cases ht_last : t = (pow2CanonInitCells M w_e n p).length + 1
      · subst ht_last
        exact ⟨⟨u₀, .resetRewind, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩,
          hrew_r, by intro h; cases h⟩
      · obtain ⟨ct, hct, hst, _⟩ := hrew_stay t ht0 (by omega)
        exact ⟨ct, hct, by rw [hst]; intro h; cases h⟩)
  rw [← h21] at r21 nr21 p21
  have hs_close : V.stepCfg ⟨u₀, .resetRewind, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀, .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ := by
    simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
  have hw_close : V.cfgWeight ⟨u₀, .resetRewind, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ =
      closeWeight := by
    simp [V, pow2Verifier, FiniteTapeMachine.cfgWeight, pow2Weight]
  refine ⟨r21, ?_, ?_, nr21, ?_⟩
  · rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega, V.runCfg_add, r21, Option.bind_some, V.runCfg_one, hs_close]
  · intro t ht0 hlt
    by_cases hle_scan : t ≤ cells.length
    · exact hscan_nr t ht0 hle_scan
    · have hsub_pos : 0 < t - cells.length := by omega
      have hsub_le : t - cells.length ≤ (pow2CanonInitCells M w_e n p).length := by
        dsimp only [N] at hlt; rw [hc_len] at hle_scan; rw [hlen_canon]; omega
      obtain ⟨ct, hct, hst, y, hy⟩ := hrew_stay (t - cells.length) hsub_pos hsub_le
      have ht_add : t = cells.length + (t - cells.length) := by omega
      have hrun_t : V.runCfg t ⟨u₀ ++ [.L], .resetScan true, cells.map .cell ++ .R :: v_tail⟩ = some ct := by
        rw [ht_add, V.runCfg_add, hscan_r, Option.bind_some]
        exact hct
      refine ⟨ct, hrun_t, ⟨(by rw [hst]; intro h; cases h), ?_⟩⟩
      rintro ⟨_, hL⟩; rw [hy] at hL; cases hL
  · intro acc
    rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega,
      runCfgProd_add V (2 * N + 1) 1 _ _ acc r21,
      runCfgProd_one V _ _ _ hs_close, hw_close, p21]

end Pow2Phases

/-! ### 6. Cycle Soundness, Completeness, Freeness Criterion, and Non-FP Witness -/

section Pow2CycleProof

private lemma pow2Step_to_start {Digit : Type} [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {ql : Pow2State M.State k} {βl β₁ : Pow2Alph Digit M.Γ} {dir : TMDir}
    (hs : pow2Step M exactTarget ql βl = some (.start, β₁, dir)) :
    ql = .resetRewind ∧ βl = .L ∧ β₁ = .L ∧ dir = .stay := by
  cases ql with
  | start | pow2Rewind | clockRewind _ | placeHeadRight _ | placeHeadLeft _
  | majRewindForOne | majRewindLoop | majRewindFinal | majSuccessRewind | resetScan _ =>
    cases βl <;> simp [pow2Step] at hs
  | valTally =>
    rcases βl with _ | _ | c
    · simp [pow2Step] at hs
    · simp [pow2Step] at hs
    · simp only [pow2Step] at hs
      split_ifs at hs
      cases hl : c.label <;> simp [hl] at hs
  | valIdx i =>
    rcases βl with _ | _ | c
    · simp [pow2Step] at hs
    · simp [pow2Step] at hs
    · simp only [pow2Step] at hs
      split_ifs at hs <;>
        (cases exactTarget <;> (cases hl : c.label <;> simp [hl] at hs))
  | valPad =>
    cases βl with
    | L | R => simp [pow2Step] at hs
    | cell c => simp only [pow2Step] at hs; split_ifs at hs; cases hs
  | valRewind => cases βl <;> simp [pow2Step] at hs
  | pow2Scan p =>
    cases βl with
    | L => simp [pow2Step] at hs
    | R => cases p <;> simp [pow2Step] at hs
    | cell c =>
      simp only [pow2Step] at hs
      split_ifs at hs
      · cases hs
      · cases p <;> simp at hs
  | pow2DoneRewind =>
    cases βl with
    | L =>
      simp only [pow2Step, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨h1, _⟩
      by_cases hacc : M.start = M.accept <;> simp [hacc] at h1
    | R | cell _ => simp [pow2Step] at hs
  | clockSeek q₀ =>
    cases βl with
    | L | R => simp [pow2Step] at hs
    | cell c => simp only [pow2Step] at hs; split_ifs at hs <;> cases hs
  | headSeek q₀ isZero =>
    cases βl with
    | L | R => simp [pow2Step] at hs
    | cell c =>
      simp only [pow2Step] at hs
      by_cases hh : c.hasHead = false
      · simp [hh] at hs
      · simp only [hh] at hs
        cases hm : M.step q₀ isZero c.work with
        | none => simp [hm] at hs
        | some val =>
          rcases val with ⟨q', a', d'⟩
          cases d' with
          | left => simp only [hm] at hs; by_cases hz : isZero = true <;> simp [hz] at hs
          | stay | right => simp [hm] at hs
  | simRewind q₀ =>
    cases βl with
    | L =>
      simp only [pow2Step, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨h1, _⟩
      by_cases hacc : q₀ = M.accept <;> simp [hacc] at h1
    | R | cell _ => simp [pow2Step] at hs
  | majFindZero | majFindOne | majCheckLeftover =>
    cases βl with
    | L | R => simp [pow2Step] at hs
    | cell c => simp only [pow2Step] at hs; split_ifs at hs <;> cases hs
  | resetRewind =>
    cases βl with
    | L =>
      simp only [pow2Step, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    | R | cell _ => simp [pow2Step] at hs

private lemma pow2Verifier_stepCfg_tape_length {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c c' : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)}
    (hstep : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c') :
    c'.tape.length = c.tape.length := by
  rcases c with ⟨u, q, _ | ⟨β, v⟩⟩
  · simp [FiniteTapeMachine.stepCfg] at hstep
  · rw [pow2Verifier_stepCfg_cons] at hstep
    cases hs : pow2Step M exactTarget q β with
    | none => rw [hs] at hstep; cases hstep
    | some val =>
      rcases val with ⟨q', β', dir⟩
      rw [hs] at hstep
      cases dir with
      | right => cases hstep; simp [FTMCfg.tape]
      | stay => cases hstep; simp [FTMCfg.tape]
      | left =>
        by_cases hu : u = []
        · simp [hu] at hstep
        · dsimp only at hstep
          rw [dite_eq_right hu] at hstep
          cases hstep
          have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
          simp [FTMCfg.tape, List.length_dropLast]; omega

private lemma pow2Step_at_L {Digit : Type} [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {q q' : Pow2State M.State k} {β' : Pow2Alph Digit M.Γ} {dir : TMDir}
    (hs : pow2Step M exactTarget q .L = some (q', β', dir)) :
    dir ≠ .left ∧ β' = .L := by
  cases q <;> simp only [pow2Step] at hs
  all_goals cases hs
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩

private lemma pow2Step_at_R {Digit : Type} [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {q q' : Pow2State M.State k} {β' : Pow2Alph Digit M.Γ} {dir : TMDir}
    (hs : pow2Step M exactTarget q .R = some (q', β', dir)) :
    dir = .left ∧ β' = .R := by
  cases q <;> simp only [pow2Step] at hs
  all_goals try cases hs
  · exact ⟨rfl, rfl⟩
  · rename_i p
    cases p <;> simp at hs <;> rcases hs with ⟨_, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

def Pow2InBounds {Digit Γ Q : Type} (u₀ v_tail : List (Pow2Alph Digit Γ))
    (c : FTMCfg (Pow2Alph Digit Γ) Q) : Prop :=
  ∃ u₁ r₁, c.left = u₀ ++ u₁ ∧ c.right = r₁ ++ v_tail ∧ r₁ ≠ [] ∧
    (u₁ ++ r₁).head? = some .L ∧ (u₁ ++ r₁).getLast? = some .R

private lemma list_head?_append_nonempty {α : Type*} {a b : List α} (ha : a ≠ []) :
    (a ++ b).head? = a.head? := by
  cases a with
  | nil => exact absurd rfl ha
  | cons _ _ => rfl

private lemma list_getLast?_append_nonempty {α : Type*} {a b : List α} (hb : b ≠ []) :
    (a ++ b).getLast? = b.getLast? :=
  List.getLast?_append_of_ne_nil a hb

private lemma pow2Verifier_bounds_step {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ))
    {c c' : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)}
    (hb : Pow2InBounds u₀ v_tail c)
    (hstep : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).stepCfg c = some c') :
    Pow2InBounds u₀ v_tail c' := by
  rcases c with ⟨cl, cq, cr⟩
  rcases hb with ⟨u₁, r₁, hl, hr, hr_ne, hL, hR⟩
  dsimp only at hl hr
  subst hl hr
  rcases r₁ with _ | ⟨b, rs⟩
  · exact absurd rfl hr_ne
  · rw [List.cons_append, pow2Verifier_stepCfg_cons] at hstep
    cases hs : pow2Step M exactTarget cq b with
    | none => rw [hs] at hstep; cases hstep
    | some val =>
      rcases val with ⟨q', β', dir⟩
      rw [hs] at hstep
      have hnot_sing_nonleft : rs = [] → dir = .left ∧ β' = .R := by
        intro hrs
        subst hrs
        have hlast : (u₁ ++ [b]).getLast? = some b := by
          rw [list_getLast?_append_nonempty (by simp)]; simp
        rw [hlast] at hR
        cases hR
        exact pow2Step_at_R M exactTarget hs
      cases dir with
      | right =>
        cases hstep
        have hrs_ne : rs ≠ [] := by
          intro hrs
          have hbad := (hnot_sing_nonleft hrs).1
          cases hbad
        refine ⟨u₁ ++ [β'], rs, by simp [List.append_assoc], rfl, hrs_ne, ?_, ?_⟩
        · by_cases hu₁ : u₁ = []
          · subst hu₁
            simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hL
            subst hL
            rcases pow2Step_at_L M exactTarget hs with ⟨_, rfl⟩
            simp
          · rw [List.append_assoc, list_head?_append_nonempty hu₁]
            rw [list_head?_append_nonempty hu₁] at hL
            exact hL
        · rw [list_getLast?_append_nonempty hrs_ne]
          rw [list_getLast?_append_nonempty (List.cons_ne_nil _ _)] at hR
          cases h_rs : rs with
          | nil => exact absurd h_rs hrs_ne
          | cons r₀ rs₀ =>
            simp only [h_rs, List.getLast?_cons_cons] at hR ⊢
            exact hR
      | stay =>
        cases hstep
        have hrs_ne : rs ≠ [] := by
          intro hrs
          have hbad := (hnot_sing_nonleft hrs).1
          cases hbad
        refine ⟨u₁, β' :: rs, rfl, by simp, List.cons_ne_nil _ _, ?_, ?_⟩
        · by_cases hu₁ : u₁ = []
          · subst hu₁
            simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hL
            subst hL
            rcases pow2Step_at_L M exactTarget hs with ⟨_, rfl⟩
            simp
          · rw [list_head?_append_nonempty hu₁]
            rw [list_head?_append_nonempty hu₁] at hL
            exact hL
        · rw [list_getLast?_append_nonempty (List.cons_ne_nil _ _)]
          rw [list_getLast?_append_nonempty (List.cons_ne_nil _ _)] at hR
          cases hrs : rs with
          | nil => exact absurd hrs hrs_ne
          | cons r₀ rs₀ =>
            simp only [hrs, List.getLast?_cons_cons] at hR ⊢
            exact hR
      | left =>
        have hu₁_ne : u₁ ≠ [] := by
          intro hu₁
          subst hu₁
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hL
          subst hL
          exact (pow2Step_at_L M exactTarget hs).1 rfl
        have hu₀_ne : u₀ ++ u₁ ≠ [] := by simp [hu₁_ne]
        dsimp only at hstep
        rw [dite_eq_right hu₀_ne] at hstep
        cases hstep
        have hdrop : (u₀ ++ u₁).dropLast = u₀ ++ u₁.dropLast :=
          List.dropLast_append_of_ne_nil hu₁_ne
        have hlast : (u₀ ++ u₁).getLast hu₀_ne = u₁.getLast hu₁_ne := by
          simp [hu₁_ne]
        refine ⟨u₁.dropLast, u₁.getLast hu₁_ne :: β' :: rs, hdrop,
          by simp [hlast], List.cons_ne_nil _ _, ?_, ?_⟩
        · have hu₁_split : u₁.dropLast ++ [u₁.getLast hu₁_ne] = u₁ :=
            List.dropLast_append_getLast hu₁_ne
          have hcat : u₁.dropLast ++ u₁.getLast hu₁_ne :: β' :: rs = u₁ ++ β' :: rs := by
            conv_rhs => rw [← hu₁_split]
            simp [List.append_assoc]
          rw [hcat, list_head?_append_nonempty hu₁_ne]
          rw [list_head?_append_nonempty hu₁_ne] at hL
          exact hL
        · by_cases hrs : rs = []
          · subst hrs
            rcases hnot_sing_nonleft rfl with ⟨_, rfl⟩
            rw [list_getLast?_append_nonempty (List.cons_ne_nil _ _)]
            simp
          · rw [list_getLast?_append_nonempty (List.cons_ne_nil _ _)] at hR ⊢
            cases h_rs : rs with
            | nil => exact absurd h_rs hrs
            | cons r₀ rs₀ =>
              simp only [h_rs, List.getLast?_cons_cons] at hR ⊢
              exact hR

private lemma pow2Verifier_bounds_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ)) :
    ∀ (t : ℕ) {c c' : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)},
      Pow2InBounds u₀ v_tail c →
      (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).runCfg t c = some c' →
      Pow2InBounds u₀ v_tail c' := by
  intro t
  induction t with
  | zero => intro c c' hb h; simp [FiniteTapeMachine.runCfg] at h; subst h; exact hb
  | succ t ih =>
    intro c c' hb h
    rw [FiniteTapeMachine.runCfg_add _ t 1] at h
    cases hr : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).runCfg t c with
    | none => rw [hr] at h; cases h
    | some cm =>
      rw [hr, Option.bind_some, FiniteTapeMachine.runCfg_one] at h
      exact pow2Verifier_bounds_step M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        u₀ v_tail (ih hb hr) h

private lemma pow2Verifier_expandCfg_inBounds {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    (u₀ v_tail : List (Pow2Alph Digit M.Γ))
    {c : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)}
    (hb : Pow2InBounds u₀ v_tail c)
    {e : List (Pow2Alph Digit M.Γ) × FTMRuleIdx (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv) × List (Pow2Alph Digit M.Γ)}
    (he : e ∈ (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).expandCfg c) :
    u₀.length ≤ e.1.length ∧ v_tail.length ≤ e.2.2.length := by
  rcases c with ⟨cl, cq, cr⟩
  rcases hb with ⟨u₁, r₁, hl, hr, hr_ne, hL, _⟩
  dsimp only at hl hr
  subst hl hr
  rcases r₁ with _ | ⟨b, rs⟩
  · exact absurd rfl hr_ne
  · dsimp only [FiniteTapeMachine.expandCfg] at he
    rw [List.cons_append] at he
    dsimp only at he
    split at he
    · simp at he
    · next q' β' dir hs =>
      cases dir with
      | right =>
        simp only [List.mem_singleton] at he; subst he; simp
      | stay =>
        simp only [List.mem_singleton] at he; subst he; simp
      | left =>
        have hu₁_ne : u₁ ≠ [] := by
          intro hu₁
          subst hu₁
          simp at hL
          subst hL
          exact (pow2Step_at_L M exactTarget hs).1 rfl
        have hu_ne : u₀ ++ u₁ ≠ [] := by simp [hu₁_ne]
        rw [dite_eq_right hu_ne] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | he
        · subst he; simp
        · subst he
          have hu_pos : 0 < u₁.length := List.length_pos_of_ne_nil hu₁_ne
          simp only [List.length_dropLast, List.length_append, List.length_cons]
          omega

theorem pow2Verifier_cycle_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {cs : List (FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k))}
    (hcs : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).IsSimpleCycle cs) :
    ∃ (w_e : List Digit) (n p T : ℕ) (cfg_acc : M.Cfg) (u₀ v_tail : List (Pow2Alph Digit M.Γ))
      (rot : ℕ),
      (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_e = target) ∧
      (∃ j : ℕ, w_e.length + n + 2 + p = 2 ^ j) ∧
      T ≤ w_e.length + n + 2 + p ∧
      w_e.length + n + 2 + p < 2 * T ∧
      M.runSteps T (M.initCfg (clockInputWord w_e n)) = some cfg_acc ∧
      cfg_acc.state = M.accept ∧
      (cs.rotate rot).head (FTM_isSimpleCycle_rotate _ hcs rot).1.1 =
        ⟨u₀, .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ ∧
      (∀ c ∈ cs.rotate rot, Pow2InBounds u₀ v_tail c) ∧
      ((1 - (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).cycleProduct cs).det = 0 ↔
        (1 - clockedHornerProd idxWeight closeWeight w_e).det = 0) := by
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  obtain ⟨c_close, hc_mem, hc_st, hc_hd⟩ :=
    pow2Cycle_has_close M exactTarget idxWeight h_idx_inv closeWeight h_close_inv hcs.1
  obtain ⟨i_c, hi_c, rfl⟩ := List.mem_iff_getElem.mp hc_mem
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hcs.1.1
  let rot := (i_c + 1) % cs.length
  let cs' := cs.rotate rot
  have hcs' : V.IsSimpleCycle cs' := FTM_isSimpleCycle_rotate V hcs rot
  have hlen' : cs'.length = cs.length := List.length_rotate cs rot
  have hrot_det : (1 - V.cycleProduct cs).det = 0 ↔ (1 - V.cycleProduct cs').det = 0 :=
    (FTM_cycleProduct_rotate_det_zero_iff V cs rot).symm
  have hc_step : V.stepCfg (cs[i_c]'hi_c) = some (cs'[0]'(by rw [hlen']; exact hpos)) := by
    have hmem := List.forall_iff_forall_mem.mp hcs.1.2
    have hi_zip : i_c < (cs.zip (cs.tail ++ [cs.head hcs.1.1])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    have hz := hmem _ (List.getElem_mem hi_zip)
    rw [List.getElem_zip] at hz
    have hrot_get : cs'[0]'(by rw [hlen']; exact hpos) = cs[rot]'(Nat.mod_lt _ hpos) := by
      simp [cs', rot, List.getElem_rotate]
    rw [hrot_get]
    by_cases hlt1 : i_c + 1 < cs.length
    · rw [List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail] at hz
      simpa [rot, Nat.mod_eq_of_lt hlt1] using hz
    · have heq : i_c = cs.length - 1 := by omega
      rw [List.getElem_append_right (by rw [List.length_tail]; omega)] at hz
      have hidx : i_c - cs.tail.length = 0 := by rw [List.length_tail]; omega
      simp only [hidx, List.getElem_singleton, List.head_eq_getElem] at hz
      have hm : rot = 0 := by dsimp [rot]; rw [heq, Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hm] using hz
  have hc0_form : ∃ u₀ v₀, cs'[0]'(by rw [hlen']; exact hpos) = ⟨u₀, .start, .L :: v₀⟩ := by
    rcases hc_close_eq : cs[i_c]'hi_c with ⟨u₀, q₀, _ | ⟨β₀, vr₀⟩⟩
    · simp [hc_close_eq] at hc_hd
    · simp only [hc_close_eq] at hc_st hc_hd hc_step
      subst hc_st
      cases hc_hd
      simp only [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, Option.some.injEq] at hc_step
      exact ⟨u₀, vr₀, hc_step.symm⟩
  rcases hc0_form with ⟨u₀, v₀, hc0_eq⟩
  have hlast_form : cs'[cs'.length - 1]'(by rw [hlen']; exact Nat.sub_lt hpos Nat.one_pos) =
      ⟨u₀, .resetRewind, .L :: v₀⟩ := by
    have hmem := List.forall_iff_forall_mem.mp hcs'.1.2
    have hpos' : 0 < cs'.length := by omega
    have hzip : cs'.length - 1 < (cs'.zip (cs'.tail ++ [cs'.head hcs'.1.1])).length := by
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]; omega
    have hz := hmem _ (List.getElem_mem hzip)
    rw [List.getElem_zip] at hz
    have hge : cs'.tail.length ≤ cs'.length - 1 := by rw [List.length_tail]
    rw [List.getElem_append_right hge] at hz
    have hidx : cs'.length - 1 - cs'.tail.length = 0 := by rw [List.length_tail, Nat.sub_self]
    simp only [hidx, List.getElem_singleton, List.head_eq_getElem, hc0_eq] at hz
    rcases hcl : cs'[cs'.length - 1]'(Nat.sub_lt hpos' Nat.one_pos) with ⟨ul, ql, _ | ⟨βl, vl⟩⟩
    · simp [hcl, FiniteTapeMachine.stepCfg] at hz
    · rw [hcl] at hz
      have hwrap_step : V.stepCfg ⟨ul, ql, βl :: vl⟩ = some ⟨u₀, .start, .L :: v₀⟩ := hz
      dsimp only [V, pow2Verifier, FiniteTapeMachine.stepCfg] at hwrap_step
      cases hs : pow2Step M exactTarget ql βl with
      | none => rw [hs] at hwrap_step; cases hwrap_step
      | some val =>
        rcases val with ⟨q₁, β₁, dir⟩
        rw [hs] at hwrap_step
        cases dir with
        | stay =>
          simp only [Option.some.injEq, FTMCfg.mk.injEq] at hwrap_step
          obtain ⟨rfl, rfl, hβ⟩ := hwrap_step
          rcases pow2Step_to_start M exactTarget hs with ⟨rfl, rfl, rfl, _⟩
          cases hβ; rfl
        | right =>
          simp only [Option.some.injEq, FTMCfg.mk.injEq] at hwrap_step
          obtain ⟨_, rfl, _⟩ := hwrap_step
          have hdir := (pow2Step_to_start M exactTarget hs).2.2.2
          cases hdir
        | left =>
          by_cases hu : ul = []
          · simp only [hu, ↓reduceDIte] at hwrap_step; cases hwrap_step
          · simp only [hu, ↓reduceDIte, Option.some.injEq, FTMCfg.mk.injEq] at hwrap_step
            obtain ⟨_, rfl, _⟩ := hwrap_step
            have hdir := (pow2Step_to_start M exactTarget hs).2.2.2
            cases hdir
  have hrun_last : V.runCfg (cs'.length - 1) ⟨u₀, .start, .L :: v₀⟩ =
      some ⟨u₀, .resetRewind, .L :: v₀⟩ := by
    have h1 := V.runCfg_isCycle hcs'.1 (cs'.length - 1)
    have hmod : (cs'.length - 1) % cs'.length = cs'.length - 1 :=
      Nat.mod_eq_of_lt (Nat.sub_lt (by omega) Nat.one_pos)
    simp only [hc0_eq, hmod, hlast_form] at h1
    exact h1
  have hge2 : 2 ≤ cs'.length := by
    rcases Nat.lt_trichotomy cs'.length 1 with h0 | h1 | hgt
    · omega
    · have h0_eq : cs'.length - 1 = 0 := by omega
      have hlast0 : cs'[0]'(by omega) = ⟨u₀, .resetRewind, .L :: v₀⟩ := by
        simpa [h0_eq] using hlast_form
      rw [hc0_eq] at hlast0
      cases hlast0
    · exact hgt
  have hrun_val : V.runCfg (cs'.length - 2) ⟨u₀ ++ [.L], .valIdx ⟨0, by omega⟩, v₀⟩ =
      some ⟨u₀, .resetRewind, .L :: v₀⟩ := by
    have hstep0 : V.stepCfg ⟨u₀, .start, .L :: v₀⟩ = some ⟨u₀ ++ [.L], .valIdx ⟨0, by omega⟩, v₀⟩ := by
      simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step]
    rw [show cs'.length - 1 = 1 + (cs'.length - 2) by omega, V.runCfg_add 1, V.runCfg_one,
      hstep0, Option.bind_some] at hrun_last
    exact hrun_last
  obtain ⟨w_e, n, p, v_tail, hw_e_target, hv₀⟩ :=
    pow2_valIdx_sound M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      v₀ (u₀ ++ [.L]) ⟨0, by omega⟩ ⟨cs'.length - 2, _, hrun_val, rfl, rfl⟩
  simp only [List.drop_zero] at hw_e_target
  simp only [decide_true] at hv₀
  rw [pow2ValCells_eq_canonInitCells] at hv₀
  let cells := pow2CanonInitCells M w_e n p
  have hcells_len : cells.length = w_e.length + n + 2 + p := pow2CanonInitCells_length M w_e n p
  let T_val := 2 * cells.length + 3
  obtain ⟨hval_run, hval_nr, hval_prod⟩ :=
    pow2_val_phase_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      w_e n p hw_e_target u₀ v_tail
  have hv₀' : Pow2Alph.L :: v₀ = Pow2Alph.L :: cells.map Pow2Alph.cell ++ Pow2Alph.R :: v_tail := by
    rw [hv₀]; simp [cells]
  have hval_le : T_val ≤ cs'.length - 1 := by
    by_contra hlt
    have hlt_pos : 0 < cs'.length - 1 := by omega
    dsimp only [T_val] at hlt
    rw [hcells_len] at hlt
    obtain ⟨ct, hct, hact⟩ := hval_nr (cs'.length - 1) hlt_pos (by omega)
    rw [← hv₀'] at hct
    rw [hct] at hrun_last; cases hrun_last; exact absurd ⟨rfl, rfl⟩ hact.2
  obtain ⟨t_after_val, ht_av⟩ := Nat.exists_eq_add_of_le hval_le
  rw [hv₀'] at hrun_last
  rw [← hcells_len] at hval_run
  rw [ht_av, V.runCfg_add, hval_run, Option.bind_some] at hrun_last
  have hcells_active : cells.countP (fun c => c.active) = cells.length := by
    rw [List.countP_eq_length]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length, ← hcells_len]; exact hi
    rw [pow2CanonInitCells_getElem M w_e n p i hi']
  have hpow2_ph := pow2_pow2_phase M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    u₀ v_tail cells.length cells (by rw [hcells_len]; omega) hcells_active
  have hex_j : ∃ j : ℕ, cells.length = 2 ^ j := by
    by_contra hnj
    exact hpow2_ph.2 hnj ⟨t_after_val, _, hrun_last, rfl, rfl⟩
  rcases hex_j with ⟨j, hj_len⟩
  obtain ⟨t_pow2, cells₁, hc1_len, hc1_fields, hpow2_run, hpow2_nr, hpow2_prod⟩ :=
    hpow2_ph.1 j hj_len
  have hpow2_le : t_pow2 ≤ t_after_val := by
    by_contra hlt
    have hlt_pos : 0 < t_after_val := by
      cases hta0 : t_after_val with
      | zero =>
        rw [hta0, FiniteTapeMachine.runCfg] at hrun_last
        have hlen_bad := congrArg (Option.map (fun c => c.left.length)) hrun_last
        simp at hlen_bad
      | succ _ => omega
    obtain ⟨ct, hct, hact⟩ := hpow2_nr t_after_val hlt_pos (by omega)
    rw [hct] at hrun_last; cases hrun_last; exact absurd ⟨rfl, rfl⟩ hact.2
  obtain ⟨t_after_pow2, ht_ap⟩ := Nat.exists_eq_add_of_le hpow2_le
  rw [ht_ap, V.runCfg_add, hpow2_run, Option.bind_some] at hrun_last
  have hinit_lbl : ∀ i (hi : i < cells₁.length),
      (cells₁[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length, ← hcells_len, ← hc1_len]; exact hi) := by
    intro i hi
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length, ← hcells_len, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).1]
    exact congrArg Pow2Cell.label (pow2CanonInitCells_getElem M w_e n p i hi')
  have hinit_work : ∀ i (hi : i < cells₁.length), (cells₁[i]'hi).work = (M.initCfg (clockInputWord w_e n)).tape i := by
    intro i hi
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length, ← hcells_len, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.1, pow2CanonInitCells_getElem M w_e n p i hi']
    exact canonClockLabels_initWork M w_e n p i hi'
  have hinit_head : ∀ i (hi : i < cells₁.length),
      (cells₁[i]'hi).hasHead = decide (i = (M.initCfg (clockInputWord w_e n)).head) := by
    intro i hi
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length, ← hcells_len, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.2.1, pow2CanonInitCells_getElem M w_e n p i hi']
    rfl
  have hc1_matched : ∀ c ∈ cells₁, c.matched = false := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length, ← hcells_len, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.2.2.2, pow2CanonInitCells_getElem M w_e n p i hi']
  have hc1_nck : cells₁.countP (fun c => !c.clock) = cells.length := by
    rw [← hc1_len, List.countP_eq_length]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length, ← hcells_len, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.2.2.1]
    dsimp only [cells]
    rw [pow2CanonInitCells_getElem M w_e n p i hi']
    rfl
  have hsim_ph := pow2_sim_phase M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    u₀ v_tail cells.length cells₁ (M.initCfg (clockInputWord w_e n))
    hc1_nck (by simp [OneSidedTM.initCfg, hc1_len, hcells_len]) hinit_work hinit_head hc1_matched
  rcases hsim_ph with ⟨hno_reach, _⟩ |
    ⟨T_tm, t_sim, cfg_acc, cells_end, hT_le, hMrun, hacc, hc_end_len, hlbl_end, hend_matched,
      hend_ck, hsim_run, hsim_nr, hsim_prod⟩
  · exact absurd ⟨t_after_pow2, _, hrun_last, rfl, rfl⟩ hno_reach
  dsimp only [OneSidedTM.initCfg] at hsim_run hsim_nr hsim_prod
  have hafter_sim : ∃ t_after_sim, t_after_pow2 = t_sim + t_after_sim ∧
      V.runCfg t_after_sim ⟨u₀ ++ [.L], .majFindZero, cells_end.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀, .resetRewind, .L :: cells.map .cell ++ .R :: v_tail⟩ ∧
      V.runCfg (t_pow2 + t_sim) ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L], .majFindZero, cells_end.map .cell ++ .R :: v_tail⟩ ∧
      (∀ acc, runCfgProd V (t_pow2 + t_sim)
        ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
    have hstep_sim : ∀ (st_mid : Pow2State M.State k),
        V.runCfg t_after_pow2 ⟨u₀ ++ [.L], st_mid, cells₁.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀, .resetRewind, .L :: cells.map .cell ++ .R :: v_tail⟩ →
        V.runCfg t_pow2 ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L], st_mid, cells₁.map .cell ++ .R :: v_tail⟩ →
        V.runCfg t_sim ⟨u₀ ++ [.L], st_mid, cells₁.map .cell ++ .R :: v_tail⟩ =
          some ⟨u₀ ++ [.L], .majFindZero, cells_end.map .cell ++ .R :: v_tail⟩ →
        (∀ t, 0 < t → t ≤ t_after_pow2 → t ≤ t_sim → ∃ ct,
          V.runCfg t ⟨u₀ ++ [.L], st_mid, cells₁.map .cell ++ .R :: v_tail⟩ = some ct ∧ pow2Active ct) →
        (∀ acc, runCfgProd V t_sim ⟨u₀ ++ [.L], st_mid, cells₁.map .cell ++ .R :: v_tail⟩ acc = acc) →
        ∃ t_after_sim, t_after_pow2 = t_sim + t_after_sim ∧
          V.runCfg t_after_sim ⟨u₀ ++ [.L], .majFindZero, cells_end.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀, .resetRewind, .L :: cells.map .cell ++ .R :: v_tail⟩ ∧
          V.runCfg (t_pow2 + t_sim) ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ =
            some ⟨u₀ ++ [.L], .majFindZero, cells_end.map .cell ++ .R :: v_tail⟩ ∧
          (∀ acc, runCfgProd V (t_pow2 + t_sim)
            ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ acc = acc) := by
      intro st_mid hrl' hpr' hsr' hnr' hsp'
      have hsim_le : t_sim ≤ t_after_pow2 := by
        by_contra hlt
        have hlt_pos : 0 < t_after_pow2 := by
          cases hts0 : t_after_pow2 with
          | zero =>
            rw [hts0, FiniteTapeMachine.runCfg] at hrl'
            have hbad := congrArg (Option.map (fun c => c.left.length)) hrl'
            simp at hbad
          | succ _ => omega
        obtain ⟨ct, hct, hact⟩ := hnr' t_after_pow2 hlt_pos le_rfl (by omega)
        rw [hct] at hrl'; cases hrl'; exact absurd ⟨rfl, rfl⟩ hact.2
      obtain ⟨t_after_sim, ht_as⟩ := Nat.exists_eq_add_of_le hsim_le
      rw [ht_as, V.runCfg_add, hsr', Option.bind_some] at hrl'
      refine ⟨t_after_sim, ht_as, hrl', ?_, fun acc => ?_⟩
      · rw [V.runCfg_add, hpr', Option.bind_some]; exact hsr'
      · rw [runCfgProd_add V t_pow2 t_sim _ _ acc hpr', hsp', hpow2_prod]
    by_cases hstart : M.start = M.accept
    · simp only [hstart, ↓reduceIte] at hrun_last hpow2_run hsim_run hsim_nr hsim_prod
      exact hstep_sim .majFindZero hrun_last hpow2_run hsim_run (fun t ht _ hts => hsim_nr t ht hts) hsim_prod
    · simp only [hstart, ↓reduceIte] at hrun_last hpow2_run hsim_run hsim_nr hsim_prod
      exact hstep_sim (.clockSeek M.start) hrun_last hpow2_run hsim_run (fun t ht _ hts => hsim_nr t ht hts) hsim_prod
  rcases hafter_sim with ⟨t_after_sim, ht_as, hrun_last_sim, hpow2_sim_run, hpow2_sim_prod⟩
  have hc1_ck_zero : cells₁.countP (fun c => c.clock) = 0 := by
    rw [List.countP_eq_zero]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < (canonClockLabels w_e n p).length := by rw [canonClockLabels_length, ← hcells_len, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.2.2.1, pow2CanonInitCells_getElem M w_e n p i hi']
    simp
  rw [hc1_ck_zero, zero_add] at hend_ck
  have hend_m1 : cells_end.countP (fun c => c.clock && !c.matched) = T_tm := by
    rw [← hend_ck]
    exact List.countP_congr fun c hc => by simp [hend_matched c hc]
  have hck_sum : ∀ l : List (Pow2Cell Digit M.Γ),
      l.countP (fun c => c.clock) + l.countP (fun c => !c.clock) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons, List.length_cons]
      cases x.clock <;> simp <;> omega
  have hend_m0 : cells_end.countP (fun c => !c.clock && !c.matched) = cells.length - T_tm := by
    have heq : cells_end.countP (fun c => !c.clock && !c.matched) = cells_end.countP (fun c => !c.clock) :=
      List.countP_congr fun c hc => by simp [hend_matched c hc]
    rw [heq]
    have hs := hck_sum cells_end
    rw [hend_ck, hc_end_len, hc1_len] at hs
    omega
  have hmaj_ph := pow2_maj_phase M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    u₀ v_tail (cells.length - T_tm) cells_end hend_m0
  rw [hend_m1] at hmaj_ph
  have hlt_maj : cells.length - T_tm < T_tm := by
    by_contra hge
    exact hmaj_ph.2 (by omega) ⟨t_after_sim, _, hrun_last_sim, rfl, rfl⟩
  obtain ⟨t_maj, cells_maj, hcm_len, hcm_lbl, hmaj_run, hmaj_nr, hmaj_prod⟩ :=
    hmaj_ph.1 hlt_maj
  have hmaj_le : t_maj ≤ t_after_sim := by
    by_contra hlt
    have hlt_pos : 0 < t_after_sim := by
      cases htm0 : t_after_sim with
      | zero =>
        rw [htm0, FiniteTapeMachine.runCfg] at hrun_last_sim
        have hbad := congrArg (Option.map (fun c => c.left.length)) hrun_last_sim
        simp at hbad
      | succ _ => omega
    obtain ⟨ct, hct, hact⟩ := hmaj_nr t_after_sim hlt_pos (by omega)
    rw [hct] at hrun_last_sim; cases hrun_last_sim; exact absurd ⟨rfl, rfl⟩ hact.2
  obtain ⟨t_after_maj, ht_am⟩ := Nat.exists_eq_add_of_le hmaj_le
  rw [ht_am, V.runCfg_add, hmaj_run, Option.bind_some] at hrun_last_sim
  have hcm_lbl_canon : ∀ i (hi : i < cells_maj.length),
      (cells_maj[i]'hi).label = (canonClockLabels w_e n p)[i]'(by rw [canonClockLabels_length, ← hcells_len, ← hc1_len, ← hc_end_len, ← hcm_len]; exact hi) := by
    intro i hi
    rw [hcm_lbl i hi (by omega), hlbl_end i (by omega) (by omega), hinit_lbl i (by omega)]
  obtain ⟨hrst_run, hrst_close_run, hrst_nr_lt, _, hrst_prod⟩ :=
    pow2_reset_phase_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail w_e n p cells_maj (by rw [hcm_len, hc_end_len, hc1_len, hcells_len]) hcm_lbl_canon
  let T_rst := 2 * (w_e.length + n + 2 + p) + 1
  have hrst_le : T_rst ≤ t_after_maj := by
    by_contra hlt
    have hlt_pos : 0 < t_after_maj := by
      cases htr0 : t_after_maj with
      | zero =>
        rw [htr0, FiniteTapeMachine.runCfg] at hrun_last_sim
        have hbad := congrArg (Option.map (fun c => c.left.length)) hrun_last_sim
        simp at hbad
      | succ _ => omega
    obtain ⟨ct, hct, hact⟩ := hrst_nr_lt t_after_maj hlt_pos (by dsimp only [T_rst] at hlt; omega)
    rw [hct] at hrun_last_sim; cases hrun_last_sim; exact absurd ⟨rfl, rfl⟩ hact.2
  have htotal_eq : T_val + t_pow2 + t_sim + t_maj + T_rst = cs'.length - 1 := by
    by_contra hne
    have hlt_len : T_val + t_pow2 + t_sim + t_maj + T_rst < cs'.length - 1 := by
      clear hpow2_ph hmaj_ph
      omega
    have hhit_start : V.runCfg (T_val + t_pow2 + t_sim + t_maj + (T_rst + 1)) ⟨u₀, .start, .L :: v₀⟩ =
        some ⟨u₀, .start, .L :: v₀⟩ := by
      rw [hv₀',
        show T_val + t_pow2 + t_sim + t_maj + (T_rst + 1) =
          (T_val + (t_pow2 + t_sim) + t_maj) + (2 * (w_e.length + n + 2 + p) + 2) by dsimp only [T_rst]; omega,
        V.runCfg_add (T_val + (t_pow2 + t_sim) + t_maj),
        V.runCfg_add (T_val + (t_pow2 + t_sim)) t_maj,
        V.runCfg_add T_val (t_pow2 + t_sim),
        hval_run, Option.bind_some, hpow2_sim_run, Option.bind_some,
        hmaj_run, Option.bind_some, hrst_close_run]
    have hcyc_at := V.runCfg_isCycle hcs'.1 (T_val + t_pow2 + t_sim + t_maj + (T_rst + 1))
    have hlt_cs : T_val + t_pow2 + t_sim + t_maj + (T_rst + 1) < cs'.length := by
      clear hpow2_ph hmaj_ph
      omega
    have hmod : (T_val + t_pow2 + t_sim + t_maj + (T_rst + 1)) % cs'.length =
        T_val + t_pow2 + t_sim + t_maj + (T_rst + 1) :=
      Nat.mod_eq_of_lt hlt_cs
    simp only [hc0_eq, hmod, hhit_start, Option.some.injEq] at hcyc_at
    have hinj := List.nodup_iff_injective_getElem.mp hcs'.2
    have h0 : (⟨0, hlen' ▸ hpos⟩ : Fin cs'.length) =
        ⟨T_val + t_pow2 + t_sim + t_maj + (T_rst + 1), hlt_cs⟩ := by
      apply hinj
      dsimp only
      rw [hc0_eq]
      exact hcyc_at
    cases h0
  have hhead_cs' : cs'.head hcs'.1.1 =
      ⟨u₀, .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ .R :: v_tail⟩ := by
    rw [List.head_eq_getElem, hc0_eq, hv₀']
  have hb0 : Pow2InBounds u₀ v_tail (cs'.head hcs'.1.1) := by
    rw [hhead_cs']
    refine ⟨[], .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R], by simp,
      by simp [List.append_assoc], by simp, by simp, ?_⟩
    rw [List.nil_append]
    exact list_getLast?_append_nonempty (by simp)
  have hbounds_all : ∀ c ∈ cs', Pow2InBounds u₀ v_tail c := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
    have hrun_t := V.runCfg_isCycle hcs'.1 t
    simp only [Nat.mod_eq_of_lt ht, ← List.head_eq_getElem hcs'.1.1] at hrun_t
    exact pow2Verifier_bounds_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail t hb0 hrun_t
  refine ⟨w_e, n, p, T_tm, cfg_acc, u₀, v_tail, rot, hw_e_target, ⟨j, by rw [← hcells_len]; exact hj_len⟩,
    by rw [← hcells_len]; exact hT_le, by clear hpow2_ph hmaj_ph; rw [← hcells_len]; omega,
    hMrun, hacc, hhead_cs', hbounds_all, ?_⟩
  rw [hrot_det, cycleProduct_eq_runCfgProd_of_isCycle V hcs'.1, hc0_eq, hv₀']
  have hTv : T_val = 2 * (w_e.length + n + 2 + p) + 3 := by dsimp only [T_val]; rw [hcells_len]
  have hcs_len_eq : cs'.length = (2 * (w_e.length + n + 2 + p) + 3 + (t_pow2 + t_sim) + t_maj) +
      (2 * (w_e.length + n + 2 + p) + 2) := by
    clear hpow2_ph hmaj_ph
    dsimp only [T_rst] at htotal_eq
    rw [hTv] at htotal_eq
    omega
  have hval_run' : V.runCfg (2 * (w_e.length + n + 2 + p) + 3)
      ⟨u₀, .start, .L :: cells.map .cell ++ .R :: v_tail⟩ =
      some ⟨u₀ ++ [.L], .pow2Scan .p0, cells.map .cell ++ .R :: v_tail⟩ := by
    simpa only [hcells_len] using hval_run
  have h_pow2_sim_reach : V.runCfg (2 * (w_e.length + n + 2 + p) + 3 + (t_pow2 + t_sim))
      ⟨u₀, .start, .L :: cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L], .majFindZero, cells_end.map .cell ++ .R :: v_tail⟩ := by
    rw [V.runCfg_add (2 * (w_e.length + n + 2 + p) + 3) (t_pow2 + t_sim), hval_run', Option.bind_some]
    exact hpow2_sim_run
  have h_maj_reach : V.runCfg (2 * (w_e.length + n + 2 + p) + 3 + (t_pow2 + t_sim) + t_maj)
      ⟨u₀, .start, .L :: cells.map .cell ++ .R :: v_tail⟩ =
        some ⟨u₀ ++ [.L], .resetScan true, cells_maj.map .cell ++ .R :: v_tail⟩ := by
    rw [V.runCfg_add (2 * (w_e.length + n + 2 + p) + 3 + (t_pow2 + t_sim)) t_maj, h_pow2_sim_reach, Option.bind_some]
    exact hmaj_run
  have hprod_eq : runCfgProd V cs'.length ⟨u₀, .start, .L :: cells.map .cell ++ .R :: v_tail⟩ 1 =
      clockedHornerProd idxWeight closeWeight w_e := by
    rw [hcs_len_eq,
      runCfgProd_add V (2 * (w_e.length + n + 2 + p) + 3 + (t_pow2 + t_sim) + t_maj)
        (2 * (w_e.length + n + 2 + p) + 2) _ _ _ h_maj_reach,
      hrst_prod,
      runCfgProd_add V (2 * (w_e.length + n + 2 + p) + 3 + (t_pow2 + t_sim)) t_maj _ _ _ h_pow2_sim_reach,
      hmaj_prod,
      runCfgProd_add V (2 * (w_e.length + n + 2 + p) + 3) (t_pow2 + t_sim) _ _ _ hval_run',
      hpow2_sim_prod,
      hval_prod]
    rfl
  rw [hprod_eq]

private lemma pow2_coreTapeLen_rotate_of_isCycle {K Alph Z RuleIdx : Type*} [Field K] {r : ℕ}
    (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    {c : List (List Alph × RuleIdx × List Alph)} (hc : W.IsCycle c) (k : ℕ) :
    coreTapeLen (c.rotate k) = coreTapeLen c := by
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
  have hlink := (isCycle_getElem_pub hc).1
  have hsrc_len : ∀ e : List Alph × RuleIdx × List Alph,
      (W.source e).left.length + 1 + (W.source e).right.length = edgeTapeLen e + 1 := by
    intro e
    dsimp only [WeightedRewriteSystem.source, edgeTapeLen]
    cases (W.lhs e.2.1).markerRight <;> simp <;> omega
  have htgt_len : ∀ e : List Alph × RuleIdx × List Alph,
      (W.target e).left.length + 1 + (W.target e).right.length = edgeTapeLen e + 1 := by
    intro e
    dsimp only [WeightedRewriteSystem.target, edgeTapeLen]
    cases (W.rhs e.2.1).markerRight <;> simp <;> omega
  have hconst : ∀ t (ht : t < c.length), edgeTapeLen (c[t]'ht) = edgeTapeLen (c[0]'hpos) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hs := hlink t ht
      have hlen := congrArg (fun cfg : OneMarkerCfg Alph Z => cfg.left.length + 1 + cfg.right.length) hs
      have ih' := ih (by omega)
      rw [htgt_len, hsrc_len] at hlen
      omega
  cases hc0 : c with
  | nil => exact absurd hc0 hc.1
  | cons e₀ es =>
    have hne_rot : (e₀ :: es).rotate k ≠ [] := by simp
    cases hrot : (e₀ :: es).rotate k with
    | nil => exact absurd hrot hne_rot
    | cons er ers =>
      have her_mem : er ∈ c := by
        rw [hc0]; exact List.mem_rotate.mp (by rw [hrot]; exact List.mem_cons_self)
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp her_mem
      have hlen_t := hconst t ht
      have he₀_eq : c[0]'hpos = e₀ := by simp [hc0]
      rw [hteq, he₀_eq] at hlen_t
      simpa [coreTapeLen] using hlen_t

private lemma ftm_inl_mem_expandCfg_of_mem_cycle {Alph Q : Type} {K : Type*} [Fintype Alph] [Fintype Q]
    [DecidableEq Alph] [DecidableEq Q] [Field K] {r : ℕ}
    (M : FiniteTapeMachine Alph Q K r)
    {edges : List (List Alph × FTMRuleIdx M × List Alph)} (hcyc : M.toWRS.IsCycle edges)
    {ul vl : List Alph} {q : Q} {β : Alph} {hsome : (M.step q β).isSome = true}
    (he : (ul, Sum.inl ⟨(q, β), hsome⟩, vl) ∈ edges) :
    (ul, Sum.inl ⟨(q, β), hsome⟩, vl) ∈ M.expandCfg ⟨ul, q, β :: vl⟩ := by
  dsimp only [FiniteTapeMachine.expandCfg]
  split
  · next h => simp [h] at hsome
  · next q' _ dir h =>
    split
    · simp
    · simp
    · have hul_ne : ul ≠ [] := by
        intro hul
        obtain ⟨i, hi, he_i⟩ := List.mem_iff_getElem.mp he
        have hlen_zip : i < (edges.zip (edges.tail ++ [edges.head hcyc.1])).length := by
          simp [List.length_zip, List.length_tail]; omega
        have hp_mem := List.getElem_mem hlen_zip
        have hlink := List.forall_iff_forall_mem.mp hcyc.2 _ hp_mem
        rw [List.getElem_zip, he_i] at hlink
        have hrhs : (M.toWRS.rhs (Sum.inl ⟨(q, β), hsome⟩)).markerRight = false ∧
            (M.toWRS.rhs (Sum.inl ⟨(q, β), hsome⟩)).marker = Sum.inr q' := by
          simp [FiniteTapeMachine.toWRS, h]
        have hleft_tgt : (M.toWRS.target (ul, Sum.inl ⟨(q, β), hsome⟩, vl)).left = [] ∧
            (M.toWRS.target (ul, Sum.inl ⟨(q, β), hsome⟩, vl)).marker = Sum.inr q' := by
          simp [WeightedRewriteSystem.target, hrhs.1, hrhs.2, hul]
        rw [hlink] at hleft_tgt
        set e_next := (edges.tail ++ [edges.head hcyc.1])[i]'(by simp [List.length_tail]; omega)
        rcases hnext : e_next.2.1 with ρ₁ | ⟨q₁, α₁⟩
        · simp [WeightedRewriteSystem.source, FiniteTapeMachine.toWRS, hnext] at hleft_tgt
        · simp [WeightedRewriteSystem.source, FiniteTapeMachine.toWRS, hnext] at hleft_tgt
      simp [hul_ne]

lemma pow2Verifier_wrs_coreCycle_sound {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {edges : List (List (Pow2Alph Digit M.Γ) ×
      FTMRuleIdx (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv) ×
      List (Pow2Alph Digit M.Γ))}
    (hedges : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS.IsCoreCycle edges) :
    ∃ (w_e : List Digit) (n p T : ℕ) (cfg_acc : M.Cfg) (j : ℕ),
      (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_e = target) ∧
      w_e.length + n + 2 + p = 2 ^ j ∧
      T ≤ w_e.length + n + 2 + p ∧
      w_e.length + n + 2 + p < 2 * T ∧
      M.runSteps T (M.initCfg (clockInputWord w_e n)) = some cfg_acc ∧
      cfg_acc.state = M.accept ∧
      coreTapeLen edges = 2 ^ j + 2 ∧
      ((1 - (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS.cycleProduct
        (edges.map fun e => e.2.1)).det = 0 ↔
        (1 - clockedHornerProd idxWeight closeWeight w_e).det = 0) := by
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  let cs := V.contractCycle edges
  have hcs : V.IsSimpleCycle cs := FTM_toWRS_contract_isSimpleCycle V hedges.1
  obtain ⟨w_e, n, p, T, cfg_acc, u₀, v_tail, rot, hw_e, ⟨j, hj⟩, hT_le, hN_lt, hMrun, hacc,
    hhead_rot, hbounds, hdet_iff⟩ :=
    pow2Verifier_cycle_sound M exactTarget idxWeight h_idx_inv closeWeight h_close_inv hcs
  let cs' := cs.rotate rot
  have hcs' : V.IsSimpleCycle cs' := FTM_isSimpleCycle_rotate V hcs rot
  have hrot_exp : ∃ k_rot, (V.expandCycle cs').rotate k_rot = edges := by
    have hmem_exp : ∃ e, e ∈ V.expandCycle cs' ∧ e ∈ edges := by
      have hcon_ne : cs' ≠ [] := hcs'.1.1
      have hc0_mem : cs'.head hcon_ne ∈ cs := List.mem_rotate.mp (List.head_mem hcon_ne)
      simp only [cs, FiniteTapeMachine.contractCycle, List.mem_filterMap] at hc0_mem
      rcases hc0_mem with ⟨e, he_edges, he_map⟩
      rcases e with ⟨ul, ρ, vl⟩
      rcases ρ with ⟨⟨q, β⟩, hsome⟩ | _
      · simp only [Option.some.injEq] at he_map
        refine ⟨(ul, Sum.inl ⟨(q, β), hsome⟩, vl), ?_, he_edges⟩
        simp only [FiniteTapeMachine.expandCycle, List.mem_flatMap]
        refine ⟨cs'.head hcon_ne, List.head_mem hcon_ne, ?_⟩
        rw [← he_map]
        exact ftm_inl_mem_expandCfg_of_mem_cycle V hedges.1.1 he_edges
      · cases he_map
    rcases hmem_exp with ⟨e, he1, he2⟩
    obtain ⟨k_rot, _, hk_rot⟩ := simpleCycle_is_rotate_of_mem V.toWRS V.toWRS_outdegLeOne
      (V.expandCycle_isSimpleCycle hcs') hedges.1 he1 he2
    exact ⟨k_rot, hk_rot⟩
  rcases hrot_exp with ⟨k_rot, hk_rot⟩
  have hu₀_empty : u₀ = [] := by
    rcases hedges.2.1 with ⟨e, he, he1⟩
    rw [← hk_rot, List.mem_rotate] at he
    simp only [FiniteTapeMachine.expandCycle, List.mem_flatMap] at he
    rcases he with ⟨c, hc, hec⟩
    have hlen := (pow2Verifier_expandCfg_inBounds M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail (hbounds c hc) hec).1
    rw [he1, List.length_nil] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  have hv_empty : v_tail = [] := by
    rcases hedges.2.2 with ⟨e, he, he2⟩
    rw [← hk_rot, List.mem_rotate] at he
    simp only [FiniteTapeMachine.expandCycle, List.mem_flatMap] at he
    rcases he with ⟨c, hc, hec⟩
    have hlen := (pow2Verifier_expandCfg_inBounds M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail (hbounds c hc) hec).2
    rw [he2, List.length_nil] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  have hcore_len : coreTapeLen edges = 2 ^ j + 2 := by
    rw [← hk_rot, pow2_coreTapeLen_rotate_of_isCycle V.toWRS (V.expandCycle_isCycle hcs'.1)]
    have hc0_eq : cs'.head hcs'.1.1 =
        ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
      simpa [hu₀_empty, hv_empty] using hhead_rot
    cases hcs'_cons : cs' with
    | nil => exact absurd hcs'_cons hcs'.1.1
    | cons c₀ rest =>
      have hc0_val : c₀ = ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
        simpa [hcs'_cons] using hc0_eq
      subst hc0_val
      have hexp0 : V.expandCfg ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ =
          [([], Sum.inl ⟨(.start, .L), by simp [V, pow2Verifier, pow2Step]⟩,
            (pow2CanonInitCells M w_e n p).map .cell ++ [.R])] := rfl
      simp only [FiniteTapeMachine.expandCycle, List.flatMap_cons, hexp0, List.singleton_append,
        coreTapeLen, edgeTapeLen, List.head?_cons, Option.map_some, Option.getD_some,
        List.length_nil, zero_add, List.length_append, List.length_map, List.length_singleton,
        pow2CanonInitCells_length, hj]
      omega
  refine ⟨w_e, n, p, T, cfg_acc, j, hw_e, hj, hT_le, hN_lt, hMrun, hacc, hcore_len, ?_⟩
  rw [V.toWRS_contract_det_zero_iff hedges.1]
  exact hdet_iff

private lemma tm_runSteps_add {Γ₀ : Type} (M : OneSidedTM Γ₀) (t₁ t₂ : ℕ) (c : M.Cfg) :
    M.runSteps (t₁ + t₂) c = (M.runSteps t₁ c).bind (M.runSteps t₂) := by
  induction t₁ generalizing c with
  | zero => simp [OneSidedTM.runSteps]
  | succ t₁ ih =>
    rw [Nat.add_right_comm, OneSidedTM.runSteps, OneSidedTM.runSteps]
    cases M.stepCfg c with
    | none => rfl
    | some c' => exact ih c'

def OneSidedTM.ClockFriendly {Digit : Type} (M : OneSidedTM (Option Digit)) : Prop :=
  ∀ (w : List (Option Digit)) (T : ℕ) (cfg : M.Cfg),
    M.runSteps T (M.initCfg w) = some cfg → cfg.state = M.accept →
      2 * w.length + 1 ≤ T ∧
      ∀ t ≤ T, ∃ cfg_t, M.runSteps t (M.initCfg w) = some cfg_t ∧ cfg_t.head < T

theorem pow2Verifier_cycle_complete {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (hM_cf : M.ClockFriendly)
    {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {w_e : List Digit} {n T : ℕ} {cfg_acc : M.Cfg}
    (hw_e : ∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_e = target)
    (hMrun : M.runSteps T (M.initCfg (clockInputWord w_e n)) = some cfg_acc)
    (hacc : cfg_acc.state = M.accept) :
    let j := Nat.clog 2 T
    let p := 2 ^ j - (w_e.length + n + 2)
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    ∃ cs : List (FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)),
      V.IsCoreCycle cs ∧
      cs.head? = some ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ ∧
      w_e.length + n + 2 + p = 2 ^ j ∧
      V.cycleProduct cs = clockedHornerProd idxWeight closeWeight w_e := by
  classical
  intro j p V
  obtain ⟨hT_lb, hhead_lt⟩ := hM_cf (clockInputWord w_e n) T cfg_acc hMrun hacc
  have hw_len : (clockInputWord w_e n).length = w_e.length + n + 1 := by
    simp [clockInputWord, List.length_append, List.length_map, List.length_replicate]; omega
  rw [hw_len] at hT_lb
  have hT_pos : 0 < T := by omega
  obtain ⟨hpow_lt, hT_le_pow⟩ := nat_clog_two_bounds hT_pos
  have hp_eq : w_e.length + n + 2 + p = 2 ^ j := by dsimp only [p, j] at *; omega
  let cells₀ := pow2CanonInitCells M w_e n p
  have hcells₀_len : cells₀.length = 2 ^ j := by
    rw [pow2CanonInitCells_length, hp_eq]
  let N := cells₀.length
  let c₀ : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) :=
    ⟨[], .start, .L :: cells₀.map .cell ++ [.R]⟩
  let T_val := 2 * N + 3
  obtain ⟨hval_run, hval_nr, hval_prod⟩ :=
    pow2_val_phase_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv w_e n p hw_e [] []
  rw [← pow2CanonInitCells_length M w_e n p] at hval_run hval_nr hval_prod
  have hcells₀_active : cells₀.countP (fun c => c.active) = N := by
    rw [List.countP_eq_length]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < (canonClockLabels w_e n p).length := by
      rw [canonClockLabels_length, ← pow2CanonInitCells_length M w_e n p]; exact hi
    rw [pow2CanonInitCells_getElem M w_e n p i hi']
  have hpow2_ph := (pow2_pow2_phase M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    [] [] N cells₀ (by rw [hcells₀_len]; exact Nat.one_le_two_pow) hcells₀_active).1 j hcells₀_len
  rcases hpow2_ph with ⟨t_pow2, cells₁, hc1_len, hc1_fields, hpow2_run, hpow2_nr, hpow2_prod⟩
  have hinit_work : ∀ i (hi : i < cells₁.length), (cells₁[i]'hi).work = (M.initCfg (clockInputWord w_e n)).tape i := by
    intro i hi
    have hi' : i < (canonClockLabels w_e n p).length := by
      rw [canonClockLabels_length, ← pow2CanonInitCells_length M w_e n p, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.1, pow2CanonInitCells_getElem M w_e n p i hi']
    exact canonClockLabels_initWork M w_e n p i hi'
  have hinit_head : ∀ i (hi : i < cells₁.length),
      (cells₁[i]'hi).hasHead = decide (i = (M.initCfg (clockInputWord w_e n)).head) := by
    intro i hi
    have hi' : i < (canonClockLabels w_e n p).length := by
      rw [canonClockLabels_length, ← pow2CanonInitCells_length M w_e n p, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.2.1, pow2CanonInitCells_getElem M w_e n p i hi']
    rfl
  have hc1_matched : ∀ c ∈ cells₁, c.matched = false := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < (canonClockLabels w_e n p).length := by
      rw [canonClockLabels_length, ← pow2CanonInitCells_length M w_e n p, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.2.2.2, pow2CanonInitCells_getElem M w_e n p i hi']
  have hc1_nck : cells₁.countP (fun c => !c.clock) = N := by
    dsimp only [N]
    rw [← hc1_len, List.countP_eq_length]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < (canonClockLabels w_e n p).length := by
      rw [canonClockLabels_length, ← pow2CanonInitCells_length M w_e n p, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.2.2.1]
    dsimp only [cells₀]
    rw [pow2CanonInitCells_getElem M w_e n p i hi']
    rfl
  have hsim_ph := pow2_sim_phase M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    [] [] N cells₁ (M.initCfg (clockInputWord w_e n))
    hc1_nck (by simp [OneSidedTM.initCfg, hc1_len, hcells₀_len])
    hinit_work hinit_head hc1_matched
  rcases hsim_ph with ⟨_, hbad_head⟩ |
    ⟨k_tm, t_sim, cfg_acc', cells_end, _, hMrun', hacc', hc_end_len, hlbl_end, hend_matched,
      hend_ck, hsim_run, hsim_nr, hsim_prod⟩
  · exfalso
    obtain ⟨t, ht_lt, ct, hct, hct_ge⟩ := hbad_head T cfg_acc (by dsimp only [N]; rw [hcells₀_len]; exact hT_le_pow) hMrun hacc
    obtain ⟨ct', hct', hlt'⟩ := hhead_lt (t + 1) (by omega)
    rw [hct] at hct'; cases hct'
    have hle_c1 : T ≤ cells₁.length := by
      dsimp only [j] at hcells₀_len
      rw [hc1_len, hcells₀_len]
      exact hT_le_pow
    omega
  have hk_eq_T : k_tm = T := by
    rcases lt_trichotomy k_tm T with hlt | rfl | hgt
    · exfalso
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, show k_tm + d + 1 = k_tm + (d + 1) by omega,
        tm_runSteps_add, hMrun', Option.bind_some] at hMrun
      have hs_none : M.stepCfg cfg_acc' = none := by
        simp [OneSidedTM.stepCfg, hacc', M.accept_halts]
      simp [OneSidedTM.runSteps, hs_none] at hMrun
    · rfl
    · exfalso
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
      rw [hd, show T + d + 1 = T + (d + 1) by omega,
        tm_runSteps_add, hMrun, Option.bind_some] at hMrun'
      have hs_none : M.stepCfg cfg_acc = none := by
        simp [OneSidedTM.stepCfg, hacc, M.accept_halts]
      simp [OneSidedTM.runSteps, hs_none] at hMrun'
  subst k_tm
  have hc1_ck_zero : cells₁.countP (fun c => c.clock) = 0 := by
    rw [List.countP_eq_zero]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < (canonClockLabels w_e n p).length := by
      rw [canonClockLabels_length, ← pow2CanonInitCells_length M w_e n p, ← hc1_len]; exact hi
    rw [(hc1_fields i hi).2.2.2.1]
    dsimp only [cells₀]
    rw [pow2CanonInitCells_getElem M w_e n p i hi']
    simp
  rw [hc1_ck_zero, zero_add] at hend_ck
  have hend_m1 : cells_end.countP (fun c => c.clock && !c.matched) = T := by
    rw [← hend_ck]
    exact List.countP_congr fun c hc => by simp [hend_matched c hc]
  have hck_sum : ∀ l : List (Pow2Cell Digit M.Γ),
      l.countP (fun c => c.clock) + l.countP (fun c => !c.clock) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.countP_cons, List.length_cons]; cases x.clock <;> simp <;> omega
  have hend_m0 : cells_end.countP (fun c => !c.clock && !c.matched) = N - T := by
    have heq : cells_end.countP (fun c => !c.clock && !c.matched) = cells_end.countP (fun c => !c.clock) :=
      List.countP_congr fun c hc => by simp [hend_matched c hc]
    rw [heq]
    have hs := hck_sum cells_end
    rw [hend_ck, hc_end_len, hc1_len] at hs
    omega
  have hlt_maj : N - T < T := by dsimp only [N, j] at *; rw [hcells₀_len]; omega
  have hmaj_ph := (pow2_maj_phase M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    [] [] (N - T) cells_end hend_m0).1 (by rw [hend_m1]; exact hlt_maj)
  rcases hmaj_ph with ⟨t_maj, cells_maj, hcm_len, hcm_lbl, hmaj_run, hmaj_nr, hmaj_prod⟩
  have hcm_len_cells0 : cells_maj.length = cells₀.length := by
    rw [hcm_len, hc_end_len, hc1_len]
  have hcm_lbl_canon : ∀ i (hi : i < cells_maj.length),
      (cells_maj[i]'hi).label = (canonClockLabels w_e n p)[i]'(by
        rw [canonClockLabels_length, ← pow2CanonInitCells_length M w_e n p]; exact hcm_len_cells0 ▸ hi) := by
    intro i hi
    have hic : i < cells₀.length := hcm_len_cells0 ▸ hi
    have hi' : i < (canonClockLabels w_e n p).length := by
      rw [canonClockLabels_length, ← pow2CanonInitCells_length M w_e n p]; exact hic
    rw [hcm_lbl i hi (by rw [hc_end_len, hc1_len]; exact hic),
      hlbl_end i (by rw [hc_end_len, hc1_len]; exact hic) (by rw [hc1_len]; exact hic),
      (hc1_fields i (by rw [hc1_len]; exact hic)).1,
      pow2CanonInitCells_getElem M w_e n p i hi']
  obtain ⟨hrst_run_rw, hrst_run_start, hrst_nr_lt, _, hrst_prod⟩ :=
    pow2_reset_phase_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      [] [] w_e n p cells_maj (by rw [hcm_len_cells0, pow2CanonInitCells_length]) hcm_lbl_canon
  let T_rst := 2 * (w_e.length + n + 2 + p) + 1
  let L := T_val + t_pow2 + t_sim + t_maj + T_rst + 1
  have hL_pos : 0 < L := by dsimp only [L]; omega
  simp only [List.nil_append] at hval_run hval_nr hpow2_run hpow2_nr hpow2_prod hsim_run hsim_nr hsim_prod hmaj_run hmaj_nr hmaj_prod hrst_run_rw hrst_run_start hrst_nr_lt hrst_prod
  dsimp only [OneSidedTM.initCfg] at hsim_run hsim_nr hsim_prod
  have hmain : ∀ (st_mid : Pow2State M.State k),
      V.runCfg t_pow2 ⟨[.L], .pow2Scan .p0, cells₀.map .cell ++ [.R]⟩ =
        some ⟨[.L], st_mid, cells₁.map .cell ++ [.R]⟩ →
      V.runCfg t_sim ⟨[.L], st_mid, cells₁.map .cell ++ [.R]⟩ =
        some ⟨[.L], .majFindZero, cells_end.map .cell ++ [.R]⟩ →
      (∀ t, 0 < t → t ≤ t_sim → ∃ ct,
        V.runCfg t ⟨[.L], st_mid, cells₁.map .cell ++ [.R]⟩ = some ct ∧ pow2Active ct) →
      (∀ acc, runCfgProd V t_sim ⟨[.L], st_mid, cells₁.map .cell ++ [.R]⟩ acc = acc) →
      ∃ cs : List (FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)),
        V.IsCoreCycle cs ∧
        cs.head? = some c₀ ∧
        w_e.length + n + 2 + p = 2 ^ j ∧
        V.cycleProduct cs = clockedHornerProd idxWeight closeWeight w_e := by
    intro st_mid hpow2_run' hsim_run' hsim_nr' hsim_prod'
    have hrun_not_close : ∀ t < L - 1, ∃ ct, V.runCfg t c₀ = some ct ∧
        ¬ (ct.state = .resetRewind ∧ ct.right.head? = some .L) := by
      intro t ht
      by_cases h0 : t = 0
      · subst h0; exact ⟨c₀, rfl, by simp [c₀]⟩
      · by_cases h1 : t ≤ T_val
        · obtain ⟨ct, hct, hact⟩ := hval_nr t (by omega) h1
          exact ⟨ct, hct, hact.2⟩
        · by_cases h2 : t ≤ T_val + t_pow2
          · obtain ⟨ct, hct, hact⟩ := hpow2_nr (t - T_val) (by omega) (by omega)
            refine ⟨ct, ?_, hact.2⟩
            rw [show t = T_val + (t - T_val) by omega, V.runCfg_add, hval_run, Option.bind_some]
            exact hct
          · by_cases h3 : t ≤ T_val + t_pow2 + t_sim
            · obtain ⟨ct, hct, hact⟩ := hsim_nr' (t - (T_val + t_pow2)) (by omega) (by omega)
              refine ⟨ct, ?_, hact.2⟩
              rw [show t = (T_val + t_pow2) + (t - (T_val + t_pow2)) by omega,
                V.runCfg_add, V.runCfg_add T_val t_pow2, hval_run, Option.bind_some, hpow2_run', Option.bind_some]
              exact hct
            · by_cases h4 : t ≤ T_val + t_pow2 + t_sim + t_maj
              · obtain ⟨ct, hct, hact⟩ := hmaj_nr (t - (T_val + t_pow2 + t_sim)) (by omega) (by omega)
                refine ⟨ct, ?_, hact.2⟩
                rw [show t = (T_val + t_pow2 + t_sim) + (t - (T_val + t_pow2 + t_sim)) by omega,
                  V.runCfg_add, V.runCfg_add (T_val + t_pow2) t_sim, V.runCfg_add T_val t_pow2,
                  hval_run, Option.bind_some, hpow2_run', Option.bind_some, hsim_run', Option.bind_some]
                exact hct
              · obtain ⟨ct, hct, hact⟩ := hrst_nr_lt (t - (T_val + t_pow2 + t_sim + t_maj))
                  (by omega) (by dsimp only [L, T_rst] at ht; omega)
                refine ⟨ct, ?_, hact.2⟩
                rw [show t = (T_val + t_pow2 + t_sim + t_maj) + (t - (T_val + t_pow2 + t_sim + t_maj)) by omega,
                  V.runCfg_add, V.runCfg_add (T_val + t_pow2 + t_sim) t_maj,
                  V.runCfg_add (T_val + t_pow2) t_sim, V.runCfg_add T_val t_pow2,
                  hval_run, Option.bind_some, hpow2_run', Option.bind_some,
                  hsim_run', Option.bind_some, hmaj_run, Option.bind_some]
                exact hct
    have hrun_last : V.runCfg (L - 1) c₀ =
        some ⟨[], .resetRewind, .L :: cells₀.map .cell ++ [.R]⟩ := by
      rw [show L - 1 = (T_val + t_pow2 + t_sim + t_maj) + T_rst by dsimp only [L]; omega,
        V.runCfg_add, V.runCfg_add (T_val + t_pow2 + t_sim) t_maj,
        V.runCfg_add (T_val + t_pow2) t_sim, V.runCfg_add T_val t_pow2,
        hval_run, Option.bind_some, hpow2_run', Option.bind_some,
        hsim_run', Option.bind_some, hmaj_run, Option.bind_some]
      simpa [T_rst, cells₀] using hrst_run_rw
    have hstep_close : V.stepCfg ⟨[], .resetRewind, .L :: cells₀.map .cell ++ [.R]⟩ = some c₀ := by
      simp [V, pow2Verifier, FiniteTapeMachine.stepCfg, pow2Step, c₀]
    have hlen_fn : ∀ k_len ck, V.runCfg k_len c₀ = some ck → ck.tape.length = N + 2 := by
      intro k_len
      induction k_len with
      | zero => intro ck hck; simp [FiniteTapeMachine.runCfg] at hck; subst ck; simp [c₀, FTMCfg.tape, N]
      | succ s ih =>
        intro ck hck
        rw [V.runCfg_add s 1] at hck
        cases hrs : V.runCfg s c₀ with
        | none => rw [hrs] at hck; cases hck
        | some cm =>
          rw [hrs, Option.bind_some, V.runCfg_one] at hck
          exact (pow2Verifier_stepCfg_tape_length M exactTarget idxWeight h_idx_inv closeWeight h_close_inv hck).trans
            (ih cm hrs)
    have hrun_all : ∀ t ≤ L - 1, ∃ ct, V.runCfg t c₀ = some ct ∧ ct.tape.length = N + 2 := by
      intro t ht
      by_cases hlt : t < L - 1
      · obtain ⟨ct, hct, _⟩ := hrun_not_close t hlt
        exact ⟨ct, hct, hlen_fn t ct hct⟩
      · have heq : t = L - 1 := by omega
        subst heq
        exact ⟨_, hrun_last, by simp [FTMCfg.tape, N]⟩
    let cfgAt : ℕ → FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k) := fun t =>
      if h : t ≤ L - 1 then (hrun_all t h).choose else c₀
    have hcfgAt_eq : ∀ t (ht : t ≤ L - 1), V.runCfg t c₀ = some (cfgAt t) := by
      intro t ht
      dsimp only [cfgAt]
      rw [dite_eq_left ht]
      exact (hrun_all t ht).choose_spec.1
    let cs : List (FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) := List.ofFn (fun i : Fin L => cfgAt i.1)
    have hcs_len : cs.length = L := List.length_ofFn
    have hcs_get : ∀ i (hi : i < L), V.runCfg i c₀ = some (cs[i]'(by rw [hcs_len]; exact hi)) := by
      intro i hi
      dsimp only [cs]
      rw [List.getElem_ofFn]
      exact hcfgAt_eq i (by omega)
    have hcs_step : ∀ i (hi : i + 1 < L),
        V.stepCfg (cs[i]'(by rw [hcs_len]; omega)) = some (cs[i + 1]'(by rw [hcs_len]; exact hi)) := by
      intro i hi
      have hi0 := hcs_get i (by omega)
      have hi1 := hcs_get (i + 1) hi
      rw [V.runCfg_add i 1, hi0, Option.bind_some, V.runCfg_one] at hi1
      exact hi1
    have hcs_ne : cs ≠ [] := by
      intro h
      have hlen0 := congrArg List.length h
      simp [hcs_len] at hlen0
    have hcs_cyc : V.IsCycle cs := by
      refine ⟨hcs_ne, List.forall_iff_forall_mem.mpr fun p_e hp_e => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_e
      rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton, hcs_len] at hi
      rw [List.getElem_zip]
      have hiL : i < L := by omega
      by_cases hlt1 : i + 1 < L
      · rw [List.getElem_append_left (by rw [List.length_tail, hcs_len]; omega), List.getElem_tail]
        exact hcs_step i hlt1
      · have hi_last : i = L - 1 := by omega
        rw [List.getElem_append_right (by rw [List.length_tail, hcs_len]; omega)]
        have hidx : i - cs.tail.length = 0 := by rw [List.length_tail, hcs_len]; omega
        simp only [hidx, List.getElem_singleton, List.head_eq_getElem]
        have hci : cs[i]'(by rw [hcs_len]; exact hiL) =
            ⟨[], .resetRewind, .L :: cells₀.map .cell ++ [.R]⟩ := by
          have h1 := hcs_get (L - 1) (by omega)
          rw [hrun_last, Option.some.injEq] at h1
          have hidx_eq : cs[i]'(by rw [hcs_len]; exact hiL) = cs[L - 1]'(by rw [hcs_len]; omega) := by
            congr 1
          rw [hidx_eq, ← h1]
        have hc0_get : cs[0]'(by rw [hcs_len]; exact hL_pos) = c₀ := by
          have h1 := hcs_get 0 hL_pos
          simp [FiniteTapeMachine.runCfg] at h1
          exact h1.symm
        rw [hci, hc0_get]
        exact hstep_close
    have hrank_mono : ∀ a d (hle : a + d ≤ L - 1) (_hd : 0 < d),
        lex4Lt (pow2Rank N (cs[a]'(by rw [hcs_len]; exact lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hle) (Nat.sub_lt hL_pos Nat.one_pos))))
          (pow2Rank N (cs[a + d]'(by rw [hcs_len]; exact lt_of_le_of_lt hle (Nat.sub_lt hL_pos Nat.one_pos)))) := by
      intro a d hle hd
      induction d with
      | zero => omega
      | succ d ih =>
        have ha_step : V.stepCfg (cs[a + d]'(by rw [hcs_len]; omega)) =
            some (cs[a + (d + 1)]'(by rw [hcs_len]; omega)) := by
          simpa [Nat.add_assoc] using hcs_step (a + d) (by omega)
        have hlen_t : (cs[a + d]'(by rw [hcs_len]; omega)).tape.length = N + 2 := by
          obtain ⟨ct, hct, hlen⟩ := hrun_all (a + d) (by omega)
          rw [hcs_get (a + d) (by omega), Option.some.injEq] at hct
          rw [hct]; exact hlen
        have hnc_t : ¬ ((cs[a + d]'(by rw [hcs_len]; omega)).state = .resetRewind ∧
            (cs[a + d]'(by rw [hcs_len]; omega)).right.head? = some .L) := by
          obtain ⟨ct, hct, hnc⟩ := hrun_not_close (a + d) (by omega)
          rw [hcs_get (a + d) (by omega), Option.some.injEq] at hct
          rw [hct]; exact hnc
        have hlt_last := pow2Rank_lt_of_stepCfg M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          N ha_step hlen_t hnc_t
        cases d with
        | zero => simpa using hlt_last
        | succ d => exact lex4Lt_trans (ih (by omega) (by omega)) hlt_last
    have hcs_nodup : cs.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      dsimp only at hij
      by_contra hne
      have hne' : i ≠ j := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have := hrank_mono i (j - i) (by rw [hcs_len] at hj; omega) (by omega)
        simp only [show i + (j - i) = j by omega] at this
        rw [hij] at this
        exact lex4Lt_ne this rfl
      · have := hrank_mono j (i - j) (by rw [hcs_len] at hi; omega) (by omega)
        simp only [show j + (i - j) = i by omega] at this
        rw [hij] at this
        exact lex4Lt_ne this rfl
    have hc0_mem : c₀ ∈ cs := by
      have h1 := hcs_get 0 hL_pos
      simp [FiniteTapeMachine.runCfg] at h1
      rw [h1]
      exact List.getElem_mem (by rw [hcs_len]; exact hL_pos)
    have hscan_rst_end : ∃ u_r st_r,
        V.runCfg cells_maj.length ⟨[.L], .resetScan true, cells_maj.map .cell ++ [.R]⟩ =
          some ⟨u_r, st_r, [.R]⟩ := by
      obtain ⟨hscan_r, _, _⟩ :=
        pow2_resetScan_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv [.L] [] cells_maj true
      exact ⟨_, _, hscan_r⟩
    obtain ⟨u_r, st_r, hscan_r⟩ := hscan_rst_end
    have hc_R_mem : (⟨u_r, st_r, [.R]⟩ : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)) ∈ cs := by
      let idx_R := T_val + t_pow2 + t_sim + t_maj + cells_maj.length
      have hidx_R : idx_R < L := by
        dsimp only [idx_R, L, T_rst]
        rw [hcm_len, hc_end_len, hc1_len, pow2CanonInitCells_length]
        omega
      have hrun_R : V.runCfg idx_R c₀ = some ⟨u_r, st_r, [.R]⟩ := by
        dsimp only [idx_R]
        rw [V.runCfg_add (T_val + t_pow2 + t_sim + t_maj),
          V.runCfg_add (T_val + t_pow2 + t_sim) t_maj,
          V.runCfg_add (T_val + t_pow2) t_sim,
          V.runCfg_add T_val t_pow2,
          hval_run, Option.bind_some, hpow2_run', Option.bind_some,
          hsim_run', Option.bind_some, hmaj_run, Option.bind_some]
        exact hscan_r
      have hcs_R := hcs_get idx_R hidx_R
      rw [hrun_R, Option.some.injEq] at hcs_R
      rw [hcs_R]
      exact List.getElem_mem (by rw [hcs_len]; exact hidx_R)
    have hcs_core : V.IsCoreCycle cs :=
      ⟨⟨hcs_cyc, hcs_nodup⟩, ⟨c₀, hc0_mem, rfl⟩, ⟨⟨u_r, st_r, [.R]⟩, hc_R_mem, rfl⟩⟩
    have hc0_head : cs.head? = some c₀ := by
      rw [List.head?_eq_some_iff]
      refine ⟨cs.tail, ?_⟩
      have h1 := hcs_get 0 hL_pos
      simp [FiniteTapeMachine.runCfg] at h1
      have h0_eq : cs.head hcs_ne = c₀ := by rw [List.head_eq_getElem]; exact h1.symm
      have := List.cons_head_tail hcs_ne
      rw [h0_eq] at this
      exact this.symm
    have hprod_eq : V.cycleProduct cs = clockedHornerProd idxWeight closeWeight w_e := by
      have htake_prod : ∀ m ≤ L,
          (cs.take m).foldl (fun acc c => V.cfgWeight c * acc) 1 = runCfgProd V m c₀ 1 := by
        intro m hm
        induction m with
        | zero => simp [runCfgProd]
        | succ m ih =>
          have htake : cs.take (m + 1) = cs.take m ++ [cs[m]'(by rw [hcs_len]; omega)] := by
            apply List.ext_getElem
            · simp only [List.length_take, List.length_append, List.length_singleton, hcs_len]; omega
            · intro x hx1 hx2
              by_cases hxm : x < m
              · rw [List.getElem_append_left (by simp [List.length_take, hcs_len]; omega),
                  List.getElem_take, List.getElem_take]
              · have hxm_eq : x = m := by simp only [List.length_take, hcs_len] at hx1; omega
                subst hxm_eq
                have htl : (cs.take x).length = x := by rw [List.length_take, hcs_len]; omega
                rw [List.getElem_append_right (by omega)]
                simp [htl]
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hrun_m := hcs_get m (by omega)
          have hex_step : ∃ cm', V.stepCfg (cs[m]'(by rw [hcs_len]; omega)) = some cm' := by
            by_cases hm1 : m + 1 < L
            · exact ⟨_, hcs_step m hm1⟩
            · have hm_eq : m = L - 1 := by omega
              have hci : cs[m]'(by rw [hcs_len]; omega) =
                  ⟨[], .resetRewind, .L :: cells₀.map .cell ++ [.R]⟩ := by
                have h1 := hcs_get (L - 1) (by omega)
                rw [hrun_last, Option.some.injEq] at h1
                have hidx_eq : cs[m]'(by rw [hcs_len]; omega) = cs[L - 1]'(by rw [hcs_len]; omega) := by
                  congr 1
                rw [hidx_eq, ← h1]
              rw [hci]
              exact ⟨c₀, hstep_close⟩
          obtain ⟨cm', hstep_m⟩ := hex_step
          rw [runCfgProd_add V m 1 c₀ _ 1 hrun_m, runCfgProd_one V _ _ _ hstep_m]
      have hprod_L : V.cycleProduct cs = runCfgProd V L c₀ 1 := by
        have h := htake_prod L le_rfl
        rw [List.take_of_length_le (by rw [hcs_len])] at h
        exact h
      rw [hprod_L]
      have hL_split : L = (T_val + t_pow2 + t_sim + t_maj) + (2 * (w_e.length + n + 2 + p) + 2) := by
        dsimp only [L, T_rst]; omega
      rw [hL_split,
        runCfgProd_add V (T_val + t_pow2 + t_sim + t_maj) (2 * (w_e.length + n + 2 + p) + 2) _ _ 1 (by
          rw [V.runCfg_add (T_val + t_pow2 + t_sim) t_maj,
            V.runCfg_add (T_val + t_pow2) t_sim,
            V.runCfg_add T_val t_pow2,
            hval_run, Option.bind_some, hpow2_run', Option.bind_some,
            hsim_run', Option.bind_some]
          exact hmaj_run),
        hrst_prod,
        runCfgProd_add V (T_val + t_pow2 + t_sim) t_maj _ _ 1 (by
          rw [V.runCfg_add (T_val + t_pow2) t_sim, V.runCfg_add T_val t_pow2,
            hval_run, Option.bind_some, hpow2_run', Option.bind_some]
          exact hsim_run'),
        hmaj_prod,
        runCfgProd_add V (T_val + t_pow2) t_sim _ _ 1 (by
          rw [V.runCfg_add T_val t_pow2, hval_run, Option.bind_some]; exact hpow2_run'),
        hsim_prod',
        runCfgProd_add V T_val t_pow2 _ _ 1 hval_run,
        hpow2_prod,
        hval_prod]
      rfl
    exact ⟨cs, hcs_core, hc0_head, hp_eq, hprod_eq⟩
  by_cases hstart : M.start = M.accept
  · simp only [hstart, ↓reduceIte] at hpow2_run hsim_run hsim_nr hsim_prod
    exact hmain .majFindZero hpow2_run hsim_run hsim_nr hsim_prod
  · simp only [hstart, ↓reduceIte] at hpow2_run hsim_run hsim_nr hsim_prod
    exact hmain (.clockSeek M.start) hpow2_run hsim_run hsim_nr hsim_prod

theorem pow2Verifier_isFree_iff {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (hM_cf : M.ClockFriendly)
    {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ} (hr : 0 < r)
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    IsFreeAlgSubalgebra.{_, _, 0}
        (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS.subalgebra ↔
      ∀ (w_e : List Digit) (n : ℕ),
        (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_e = target) →
        M.Accepts (clockInputWord w_e n) →
          (1 - clockedHornerProd idxWeight closeWeight w_e).det ≠ 0 := by
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  rw [weighted_rewrite_criterion hr V.toWRS
    (pow2Verifier_outdegLeOne M exactTarget idxWeight h_idx_inv closeWeight h_close_inv)
    (pow2Verifier_oneCellAcyclic M exactTarget idxWeight h_idx_inv closeWeight h_close_inv)]
  constructor
  · intro hfree w_e n hw_e ⟨T, cfg_acc, hMrun, hacc⟩ hdet0
    obtain ⟨cs, hcore, _, _, hprod⟩ :=
      pow2Verifier_cycle_complete M hM_cf exactTarget idxWeight h_idx_inv closeWeight h_close_inv
        hw_e hMrun hacc
    have hedges : V.toWRS.IsSimpleCycle (V.expandCycle cs) :=
      V.expandCycle_isSimpleCycle hcore.1
    have hres := hfree (V.expandCycle cs) hedges
    rw [V.expandCycle_cycleProduct hcore.1.1, hprod] at hres
    exact hres hdet0
  · intro hcond edges hedges
    have hcs : V.IsSimpleCycle (V.contractCycle edges) := FTM_toWRS_contract_isSimpleCycle V hedges
    obtain ⟨w_e, n, _, T, cfg_acc, _, _, _, hw_e, _, _, _, hMrun, hacc, _, _, hdet_iff⟩ :=
      pow2Verifier_cycle_sound M exactTarget idxWeight h_idx_inv closeWeight h_close_inv hcs
    rw [FTM_toWRS_contract_cycleProduct V edges]
    intro h0
    exact hcond w_e n hw_e ⟨T, cfg_acc, hMrun, hacc⟩ (hdet_iff.mp h0)

end Pow2CycleProof

/-! ### 7. Unified Core-Cycle & Hilbert-Series Characterization (`pow2Verifier_disjointUnion_spec`) -/

section Pow2CoreSpec

private lemma oneSidedTM_acceptTime_unique {Γ₀ : Type} (M : OneSidedTM Γ₀) {w : List Γ₀}
    {T₁ T₂ : ℕ} (h1 : M.AcceptTime w T₁) (h2 : M.AcceptTime w T₂) : T₁ = T₂ := by
  rcases h1 with ⟨c₁, hr1, ha1⟩
  rcases h2 with ⟨c₂, hr2, ha2⟩
  rcases lt_trichotomy T₁ T₂ with hlt | rfl | hgt
  · exfalso
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hd, show T₁ + d + 1 = T₁ + (d + 1) by omega,
      tm_runSteps_add, hr1, Option.bind_some] at hr2
    have hs_none : M.stepCfg c₁ = none := by simp [OneSidedTM.stepCfg, ha1, M.accept_halts]
    simp [OneSidedTM.runSteps, hs_none] at hr2
  · rfl
  · exfalso
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
    rw [hd, show T₂ + d + 1 = T₂ + (d + 1) by omega,
      tm_runSteps_add, hr2, Option.bind_some] at hr1
    have hs_none : M.stepCfg c₂ = none := by simp [OneSidedTM.stepCfg, ha2, M.accept_halts]
    simp [OneSidedTM.runSteps, hs_none] at hr1

private lemma countP_tally1_canonClockLabels {Digit : Type} (w_e : List Digit) (n p : ℕ) :
    (canonClockLabels w_e n p).countP (fun l => decide (l = .tally1)) = n := by
  simp [canonClockLabels, List.countP_append, List.countP_map, List.countP_replicate]

private lemma simpleCycle_unique_of_start_run {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {c₀ : FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)}
    {cs₁ cs₂ : List (FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k))}
    (h1 : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).IsSimpleCycle cs₁)
    (h2 : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).IsSimpleCycle cs₂)
    (hh1 : cs₁.head h1.1.1 = c₀) (hh2 : cs₂.head h2.1.1 = c₀) :
    cs₁ = cs₂ := by
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  have hstep_eq : ∀ t (ht₁ : t < cs₁.length) (ht₂ : t < cs₂.length),
      cs₁[t]'ht₁ = cs₂[t]'ht₂ := by
    intro t
    induction t with
    | zero =>
      intro ht₁ ht₂
      rw [← List.head_eq_getElem h1.1.1, ← List.head_eq_getElem h2.1.1, hh1, hh2]
    | succ t ih =>
      intro ht₁ ht₂
      have h1_step := V.runCfg_isCycle h1.1 (t + 1)
      have h2_step := V.runCfg_isCycle h2.1 (t + 1)
      simp only [Nat.mod_eq_of_lt ht₁, ← List.head_eq_getElem h1.1.1, hh1] at h1_step
      simp only [Nat.mod_eq_of_lt ht₂, ← List.head_eq_getElem h2.1.1, hh2] at h2_step
      rw [h1_step] at h2_step
      exact Option.some.inj h2_step
  have hlen : cs₁.length = cs₂.length := by
    rcases lt_trichotomy cs₁.length cs₂.length with hlt | heq | hgt
    · exfalso
      have hwrap1 := V.runCfg_isCycle h1.1 cs₁.length
      have hwrap2 := V.runCfg_isCycle h2.1 cs₁.length
      simp only [Nat.mod_self, ← List.head_eq_getElem h1.1.1, hh1] at hwrap1
      simp only [Nat.mod_eq_of_lt hlt, ← List.head_eq_getElem h2.1.1, hh2] at hwrap2
      rw [hwrap1] at hwrap2
      have hc2_eq : cs₂[cs₁.length]'hlt = cs₂[0]'(List.length_pos_of_ne_nil h2.1.1) := by
        rw [← List.head_eq_getElem h2.1.1, hh2]
        exact Option.some.inj hwrap2.symm
      have hinj := List.nodup_iff_injective_getElem.mp h2.2
      have hfin := hinj (a₁ := ⟨cs₁.length, hlt⟩) (a₂ := ⟨0, List.length_pos_of_ne_nil h2.1.1⟩) hc2_eq
      have hval : cs₁.length = 0 := congrArg Fin.val hfin
      exact absurd hval (Nat.ne_of_gt (List.length_pos_of_ne_nil h1.1.1))
    · exact heq
    · exfalso
      have hwrap1 := V.runCfg_isCycle h1.1 cs₂.length
      have hwrap2 := V.runCfg_isCycle h2.1 cs₂.length
      simp only [Nat.mod_eq_of_lt hgt, ← List.head_eq_getElem h1.1.1, hh1] at hwrap1
      simp only [Nat.mod_self, ← List.head_eq_getElem h2.1.1, hh2] at hwrap2
      rw [hwrap2] at hwrap1
      have hc1_eq : cs₁[cs₂.length]'hgt = cs₁[0]'(List.length_pos_of_ne_nil h1.1.1) := by
        rw [← List.head_eq_getElem h1.1.1, hh1]
        exact Option.some.inj hwrap1.symm
      have hinj := List.nodup_iff_injective_getElem.mp h1.2
      have hfin := hinj (a₁ := ⟨cs₂.length, hgt⟩) (a₂ := ⟨0, List.length_pos_of_ne_nil h1.1.1⟩) hc1_eq
      have hval : cs₂.length = 0 := congrArg Fin.val hfin
      exact absurd hval (Nat.ne_of_gt (List.length_pos_of_ne_nil h2.1.1))
  exact List.ext_getElem hlen fun i hi₁ hi₂ => hstep_eq i hi₁ hi₂

private lemma coreCycleCoeff_ne_zero_iff {K Alph Z RuleIdx : Type*} [Field K]
    [Fintype Alph] [Fintype Z] [Fintype RuleIdx]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r) (d : ℕ) :
    coreCycleCoeff W d ≠ 0 ↔
      ∃ c : List (List Alph × RuleIdx × List Alph),
        W.IsCanonCore c ∧ coreTapeLen c + 1 = d ∧
          (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0 := by
  classical
  unfold coreCycleCoeff
  constructor
  · intro hsum
    obtain ⟨c, hc_mem, hc_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    rw [Set.Finite.mem_toFinset] at hc_mem
    have hfr_pos : 0 < Module.finrank K (coreEigenspace W c) := Nat.pos_of_ne_zero hc_pos
    have hbot : coreEigenspace W c ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hfr_pos
      omega
    obtain ⟨v, hv_mem, hv_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    rw [mem_coreEigenspace_iff] at hv_mem
    have hdet0 : (1 - W.cycleProduct (c.map fun e => e.2.1)).det = 0 := by
      by_contra hdet_ne0
      have hunit : IsUnit (1 - W.cycleProduct (c.map fun e => e.2.1)).det := isUnit_iff_ne_zero.mpr hdet_ne0
      have hmul := congrArg (fun x => (1 - W.cycleProduct (c.map fun e => e.2.1))⁻¹ *ᵥ x) hv_mem
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hv_ne0 hmul
    exact ⟨c, hc_mem.1, hc_mem.2, hdet0⟩
  · rintro ⟨c, hc_canon, hd_eq, hdet0⟩
    obtain ⟨v, hv_ne0, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_mem : v ∈ coreEigenspace W c := by
      rw [mem_coreEigenspace_iff]
      exact hv_zero
    have hpos_fr : 0 < Module.finrank K (coreEigenspace W c) := by
      rw [Module.finrank_pos_iff]
      exact ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne0 (congrArg Subtype.val h)⟩⟩
    exact Nat.ne_of_gt (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨c, (Set.Finite.mem_toFinset _).mpr ⟨hc_canon, hd_eq⟩, hpos_fr⟩)

private lemma canonClockLabels_inj_word_tally {Digit : Type} :
    ∀ {w₁ w₂ : List Digit} {n₁ n₂ p₁ p₂ : ℕ},
      canonClockLabels w₁ n₁ p₁ = canonClockLabels w₂ n₂ p₂ →
      w₁ = w₂ ∧ n₁ = n₂ := by
  have hw : ∀ (w₁ w₂ : List Digit) (n₁ n₂ p₁ p₂ : ℕ),
      canonClockLabels w₁ n₁ p₁ = canonClockLabels w₂ n₂ p₂ → w₁ = w₂ := by
    intro w₁
    induction w₁ with
    | nil =>
      intro w₂ n₁ n₂ p₁ p₂ h
      cases w₂ with
      | nil => rfl
      | cons d₂ ds₂ => simp [canonClockLabels] at h
    | cons d₁ ds₁ ih =>
      intro w₂ n₁ n₂ p₁ p₂ h
      cases w₂ with
      | nil => simp [canonClockLabels] at h
      | cons d₂ ds₂ =>
        simp only [canonClockLabels, List.map_cons, List.cons_append, List.cons.injEq,
          ClockLabel.indexDigit.injEq] at h
        rcases h with ⟨rfl, htail⟩
        exact congrArg (d₁ :: ·) (ih ds₂ n₁ n₂ p₁ p₂ htail)
  intro w₁ w₂ n₁ n₂ p₁ p₂ h
  have hweq := hw w₁ w₂ n₁ n₂ p₁ p₂ h
  refine ⟨hweq, ?_⟩
  have hc := congrArg (List.countP (fun l => decide (l = (ClockLabel.tally1 : ClockLabel Digit)))) h
  rw [countP_tally1_canonClockLabels, countP_tally1_canonClockLabels] at hc
  exact hc

private lemma wrs_cycleProduct_rotate_det_zero_iff {K Alph Z RuleIdx : Type*} [Field K]
    {r : ℕ} (W : WeightedRewriteSystem K Alph Z RuleIdx r)
    (edges : List (List Alph × RuleIdx × List Alph)) (k : ℕ) :
    (1 - W.cycleProduct ((edges.rotate k).map fun e => e.2.1)).det = 0 ↔
      (1 - W.cycleProduct (edges.map fun e => e.2.1)).det = 0 := by
  have hdet_comm : ∀ (B A : Matrix (Fin r) (Fin r) K), IsUnit B.det →
      ((1 - B * A).det = 0 ↔ (1 - A * B).det = 0) := by
    intro B A hB
    have hmul : B * (1 - A * B) = (1 - B * A) * B := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul] at hdet
    constructor
    · intro h; rw [h, zero_mul] at hdet; exact (hB.mul_right_eq_zero).mp hdet
    · intro h; rw [h, mul_zero] at hdet; exact (hB.mul_left_eq_zero).mp hdet.symm
  have hfold_cons : ∀ (l : List RuleIdx) (acc : Matrix (Fin r) (Fin r) K),
      l.foldl (fun a ρ => W.weight ρ * a) acc =
        l.foldl (fun a ρ => W.weight ρ * a) 1 * acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons ρ rs ih =>
      intro acc
      simp only [List.foldl_cons, mul_one]
      rw [ih (W.weight ρ * acc), ih (W.weight ρ), Matrix.mul_assoc]
  have hrot1 : ∀ l : List (List Alph × RuleIdx × List Alph),
      (1 - W.cycleProduct ((l.rotate 1).map fun e => e.2.1)).det = 0 ↔
        (1 - W.cycleProduct (l.map fun e => e.2.1)).det = 0 := by
    intro l
    cases l with
    | nil => simp
    | cons e es =>
      have h1 : W.cycleProduct ((e :: es).map fun x => x.2.1) =
          W.cycleProduct (es.map fun x => x.2.1) * W.weight e.2.1 := by
        simp only [WeightedRewriteSystem.cycleProduct, List.map_cons, List.foldl_cons, mul_one]
        exact hfold_cons (es.map fun x => x.2.1) (W.weight e.2.1)
      have h2 : W.cycleProduct (((e :: es).rotate 1).map fun x => x.2.1) =
          W.weight e.2.1 * W.cycleProduct (es.map fun x => x.2.1) := by
        simp only [List.rotate_cons_succ, List.rotate_zero, WeightedRewriteSystem.cycleProduct,
          List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [h1, h2]
      exact hdet_comm (W.weight e.2.1) (W.cycleProduct (es.map fun x => x.2.1)) (W.weight_invertible e.2.1)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact (hrot1 (edges.rotate k)).trans ih

private lemma pow2Verifier_wrs_coreCycle_rotate_unique_start {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det)
    {edges : List (List (Pow2Alph Digit M.Γ) ×
      FTMRuleIdx (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv) ×
      List (Pow2Alph Digit M.Γ))}
    (hedges : (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS.IsCoreCycle edges) :
    ∃ (w_e : List Digit) (n p T : ℕ) (cfg_acc : M.Cfg) (j : ℕ)
      (cs_canon : List (FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k))) (r0 : ℕ),
      (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → w_e = target) ∧
      w_e.length + n + 2 + p = 2 ^ j ∧
      T ≤ w_e.length + n + 2 + p ∧
      w_e.length + n + 2 + p < 2 * T ∧
      M.runSteps T (M.initCfg (clockInputWord w_e n)) = some cfg_acc ∧
      cfg_acc.state = M.accept ∧
      (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).IsSimpleCycle cs_canon ∧
      cs_canon.head? = some ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ ∧
      r0 < ((pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).expandCycle cs_canon).length ∧
      ((pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).expandCycle cs_canon).rotate r0 = edges ∧
      ((1 - (pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv).toWRS.cycleProduct
        (edges.map fun e => e.2.1)).det = 0 ↔
        (1 - clockedHornerProd idxWeight closeWeight w_e).det = 0) := by
  let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  let cs := V.contractCycle edges
  have hcs : V.IsSimpleCycle cs := FTM_toWRS_contract_isSimpleCycle V hedges.1
  obtain ⟨w_e, n, p, T, cfg_acc, u₀, v_tail, rot, hw_e, ⟨j, hj⟩, hT_le, hN_lt, hMrun, hacc,
    hhead_rot, hbounds, hdet_iff⟩ :=
    pow2Verifier_cycle_sound M exactTarget idxWeight h_idx_inv closeWeight h_close_inv hcs
  let cs' := cs.rotate rot
  have hcs' : V.IsSimpleCycle cs' := FTM_isSimpleCycle_rotate V hcs rot
  have hexp_rot : ∃ r0 < (V.expandCycle cs').length, (V.expandCycle cs').rotate r0 = edges := by
    have hmem_exp : ∃ e, e ∈ V.expandCycle cs' ∧ e ∈ edges := by
      have hcon_ne : cs' ≠ [] := hcs'.1.1
      have hc0_mem : cs'.head hcon_ne ∈ cs := List.mem_rotate.mp (List.head_mem hcon_ne)
      simp only [cs, FiniteTapeMachine.contractCycle, List.mem_filterMap] at hc0_mem
      rcases hc0_mem with ⟨e, he_edges, he_map⟩
      rcases e with ⟨ul, ρ, vl⟩
      rcases ρ with ⟨⟨q, β⟩, hsome⟩ | _
      · simp only [Option.some.injEq] at he_map
        refine ⟨(ul, Sum.inl ⟨(q, β), hsome⟩, vl), ?_, he_edges⟩
        simp only [FiniteTapeMachine.expandCycle, List.mem_flatMap]
        refine ⟨cs'.head hcon_ne, List.head_mem hcon_ne, ?_⟩
        rw [← he_map]
        exact ftm_inl_mem_expandCfg_of_mem_cycle V hedges.1.1 he_edges
      · cases he_map
    rcases hmem_exp with ⟨e, he1, he2⟩
    exact simpleCycle_is_rotate_of_mem V.toWRS V.toWRS_outdegLeOne (V.expandCycle_isSimpleCycle hcs')
      hedges.1 he1 he2
  rcases hexp_rot with ⟨r0, hr0_lt, hr0_eq⟩
  have hu₀_empty : u₀ = [] := by
    rcases hedges.2.1 with ⟨e, he, he1⟩
    rw [← hr0_eq, List.mem_rotate] at he
    simp only [FiniteTapeMachine.expandCycle, List.mem_flatMap] at he
    rcases he with ⟨c, hc, hec⟩
    have hlen := (pow2Verifier_expandCfg_inBounds M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail (hbounds c hc) hec).1
    rw [he1, List.length_nil] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  have hv_empty : v_tail = [] := by
    rcases hedges.2.2 with ⟨e, he, he2⟩
    rw [← hr0_eq, List.mem_rotate] at he
    simp only [FiniteTapeMachine.expandCycle, List.mem_flatMap] at he
    rcases he with ⟨c, hc, hec⟩
    have hlen := (pow2Verifier_expandCfg_inBounds M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
      u₀ v_tail (hbounds c hc) hec).2
    rw [he2, List.length_nil] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  have hhead_cs' : cs'.head? =
      some ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
    have hhe : cs'.head hcs'.1.1 = ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
      simpa [hu₀_empty, hv_empty] using hhead_rot
    rw [List.head?_eq_some_iff]
    refine ⟨cs'.tail, ?_⟩
    rw [← hhe]
    exact (List.cons_head_tail hcs'.1.1).symm
  refine ⟨w_e, n, p, T, cfg_acc, j, cs', r0, hw_e, hj, hT_le, hN_lt, hMrun, hacc, hcs', hhead_cs',
    hr0_lt, hr0_eq, ?_⟩
  rw [V.toWRS_contract_det_zero_iff hedges.1]
  exact hdet_iff

private lemma set_finite_list_length_le {Digit : Type} [Fintype Digit] (B : ℕ) :
    { q : List Digit × ℕ | q.1.length + q.2 ≤ B }.Finite := by
  let S_w : Set (List Digit) := Set.range (fun p : (k : Fin (B + 1)) × (Fin k.1 → Digit) => List.ofFn p.2)
  have hSw_fin : S_w.Finite := Set.finite_range _
  have hsub : { q : List Digit × ℕ | q.1.length + q.2 ≤ B } ⊆ S_w ×ˢ (Finset.range (B + 1) : Set ℕ) := by
    rintro ⟨w, n⟩ hle
    have hwl : w.length ≤ B := by dsimp at hle; omega
    have hnl : n < B + 1 := by dsimp at hle; omega
    refine ⟨⟨⟨⟨w.length, by omega⟩, fun i => w[i.1]'i.2⟩, ?_⟩, Finset.mem_coe.mpr (Finset.mem_range.mpr hnl)⟩
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  exact (hSw_fin.prod (Finset.finite_toSet _)).subset hsub

theorem pow2Verifier_disjointUnion_spec {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (hM_cf : M.ClockFriendly)
    {k : ℕ} (exactTarget : Option { t : List Digit // t.length = k })
    {K : Type*} [Field K] {r : ℕ} (hr : 0 < r)
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    let V := pow2Verifier M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
    let W := V.toWRS.disjointUnion (fourRuleSystem K r)
    let S_acc : Set (List Digit × ℕ) :=
      { q | (∀ target hlen, exactTarget = some ⟨target, hlen⟩ → q.1 = target) ∧
            M.Accepts (clockInputWord q.1 q.2) ∧
            (1 - clockedHornerProd idxWeight closeWeight q.1).det = 0 }
    (¬ IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra) ∧
    (S_acc.Finite →
      IsFinitelyPresentedAlg K W.subalgebra ∧
      IsRationalSeries (hilbertSeries W.subalgebra) ∧
      ∀ m : ℕ, 1 ≤ m → IsRationalSeries (substPow m (hilbertSeries W.subalgebra))) ∧
    (S_acc.Infinite →
      ¬ IsFinitelyPresentedAlg K W.subalgebra ∧
      ¬ IsAlgebraicSeries (hilbertSeries W.subalgebra) ∧
      ∀ m : ℕ, 1 ≤ m → ¬ IsAlgebraicSeries (substPow m (hilbertSeries W.subalgebra))) := by
  classical
  intro V W S_acc
  have h1cell_V : V.toWRS.OneCellAcyclic :=
    pow2Verifier_oneCellAcyclic M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  have hout_V : V.toWRS.outdegLeOne :=
    pow2Verifier_outdegLeOne M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
  have h1cell_4 : (fourRuleSystem K r).OneCellAcyclic := fourRuleSystem_oneCellAcyclic K r
  have hout_4 : (fourRuleSystem K r).outdegLeOne := fourRuleSystem_outdegLeOne K r
  have hout_W : W.outdegLeOne := disjointUnion_outdegLeOne V.toWRS (fourRuleSystem K r) hout_V hout_4
  have hrec_W : hilbertSeries W.subalgebra *
      ((1 - (Fintype.card ((Pow2Alph Digit M.Γ) ⊕ Fin 2) : PowerSeries ℚ) * PowerSeries.X -
        ((Fintype.card ((FTMRuleIdx V ⊕ Fin 4)) * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 +
        coreCycleSeries W)) = 1 := by
    simpa [W] using weighted_reciprocal_hilbertSeries hr W hout_W
  have hcore_W : coreCycleSeries W =
      coreCycleSeries V.toWRS + (r : PowerSeries ℚ) * PowerSeries.X ^ 3 := by
    rw [disjointUnion_coreCycleSeries V.toWRS (fourRuleSystem K r),
      (fourRuleSystem_coreCycles K r).2.2.2]
  have h_not_free : ¬ IsFreeAlgSubalgebra.{_, _, 0} W.subalgebra := by
    rw [disjointUnion_isFree_iff hr V.toWRS (fourRuleSystem K r) hout_V hout_4 h1cell_V h1cell_4]
    intro hboth
    exact fourRuleSystem_not_isFree K hr hboth.2
  refine ⟨h_not_free, ?_, ?_⟩
  · -- Finite `S_acc`: finitely presented + rational Hilbert series
    intro hfin
    have hV_core_fin : { edges : List (List (Pow2Alph Digit M.Γ) × FTMRuleIdx V × List (Pow2Alph Digit M.Γ)) |
        V.toWRS.IsCoreCycle edges ∧
        (1 - V.toWRS.cycleProduct (edges.map fun e => e.2.1)).det = 0 }.Finite := by
      have hsub : { edges : List (List (Pow2Alph Digit M.Γ) × FTMRuleIdx V × List (Pow2Alph Digit M.Γ)) |
          V.toWRS.IsCoreCycle edges ∧
          (1 - V.toWRS.cycleProduct (edges.map fun e => e.2.1)).det = 0 } ⊆
          (hfin.toFinset.biUnion fun q : List Digit × ℕ =>
            if hq : M.Accepts (clockInputWord q.1 q.2) then
              let T := hq.choose
              let j := Nat.clog 2 T
              let p := 2 ^ j - (q.1.length + q.2 + 2)
              if hcs : ∃ cs, V.IsCoreCycle cs ∧
                  cs.head? = some ⟨[], .start, .L :: (pow2CanonInitCells M q.1 q.2 p).map .cell ++ [.R]⟩ then
                let exp := V.expandCycle hcs.choose
                (Finset.range (exp.length + 1)).image (fun r0 => exp.rotate r0)
              else ∅
            else ∅ : Finset _) := by
        intro edges ⟨hedges, hdet0⟩
        rw [Finset.mem_coe, Finset.mem_biUnion]
        obtain ⟨w_e, n, p, T, cfg_acc, j, cs_e', r0, hw_e, hj, hT_le, hN_lt, hMrun, hacc,
          hcs_e', hhd_e', hr0_lt, hr0_eq, hdet_iff⟩ :=
          pow2Verifier_wrs_coreCycle_rotate_unique_start M exactTarget idxWeight h_idx_inv
            closeWeight h_close_inv hedges
        have hq_mem : (w_e, n) ∈ hfin.toFinset :=
          hfin.mem_toFinset.mpr ⟨hw_e, ⟨T, cfg_acc, hMrun, hacc⟩, hdet_iff.mp hdet0⟩
        have hacc_wn : M.Accepts (clockInputWord w_e n) := ⟨T, cfg_acc, hMrun, hacc⟩
        refine ⟨(w_e, n), hq_mem, ?_⟩
        rw [dite_eq_left hacc_wn]
        have hT_eq : hacc_wn.choose = T := by
          obtain ⟨c', hr', ha'⟩ := hacc_wn.choose_spec
          exact oneSidedTM_acceptTime_unique M ⟨c', hr', ha'⟩ ⟨cfg_acc, hMrun, hacc⟩
        have hj_eq : Nat.clog 2 hacc_wn.choose = j := by
          rw [hT_eq]
          exact ((nat_clog_two_unique (by omega : 1 ≤ T)).mp ⟨by rw [← hj]; exact hN_lt, by rw [← hj]; exact hT_le⟩).symm
        have hp_eq : 2 ^ Nat.clog 2 hacc_wn.choose - (w_e.length + n + 2) = p := by
          rw [hj_eq, ← hj]; omega
        obtain ⟨cs_w, hcs_w, hhd_w, _, _⟩ :=
          pow2Verifier_cycle_complete M hM_cf exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            hw_e hMrun hacc
        have hex_cs : ∃ cs, V.IsCoreCycle cs ∧
            cs.head? = some ⟨[], .start, .L :: (pow2CanonInitCells M w_e n (2 ^ Nat.clog 2 hacc_wn.choose - (w_e.length + n + 2))).map .cell ++ [.R]⟩ := by
          refine ⟨cs_w, hcs_w, ?_⟩
          rw [hhd_w]
          congr 4
          rw [hT_eq]
        rw [dite_eq_left hex_cs]
        simp only [Finset.mem_image, Finset.mem_range]
        let cs0 := hex_cs.choose
        have hcs0 : V.IsCoreCycle cs0 := hex_cs.choose_spec.1
        have hhd0 : cs0.head? = some ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
          change hex_cs.choose.head? = _
          rw [← hp_eq]
          exact hex_cs.choose_spec.2
        have hhead0_val : cs0.head hcs0.1.1.1 =
            ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
          rw [List.head_eq_getElem]
          have := hhd0
          rw [List.head?_eq_some_iff] at this
          rcases this with ⟨t, ht⟩
          have h0 : cs0[0]'(List.length_pos_of_ne_nil hcs0.1.1.1) =
              ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
            simp [ht]
          exact h0
        have hheade_val : cs_e'.head hcs_e'.1.1 =
            ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
          rw [List.head_eq_getElem]
          have := hhd_e'
          rw [List.head?_eq_some_iff] at this
          rcases this with ⟨t, ht⟩
          have h0 : cs_e'[0]'(List.length_pos_of_ne_nil hcs_e'.1.1) =
              ⟨[], .start, .L :: (pow2CanonInitCells M w_e n p).map .cell ++ [.R]⟩ := by
            simp [ht]
          exact h0
        have hcs_eq : cs_e' = cs0 :=
          simpleCycle_unique_of_start_run M exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            hcs_e' hcs0.1 hheade_val hhead0_val
        refine ⟨r0, Nat.lt_succ_of_lt (by simpa [cs0, hcs_eq] using hr0_lt), ?_⟩
        change (V.expandCycle cs0).rotate r0 = edges
        rw [← hcs_eq]
        exact hr0_eq
      exact (Finset.finite_toSet _).subset hsub
    have hW_fp : IsFinitelyPresentedAlg K W.subalgebra := by
      rw [disjointUnion_fp_iff hr V.toWRS (fourRuleSystem K r) hout_V hout_4,
        weighted_fp_iff_finite_nonzero_cycles hr V.toWRS hout_V]
      exact ⟨hV_core_fin, fourRuleSystem_isFP K hr⟩
    let B : ℕ := hV_core_fin.toFinset.sup (fun edges => coreTapeLen edges + 1)
    have hV_poly : ∃ Q : Polynomial ℚ, (Q : PowerSeries ℚ) = coreCycleSeries V.toWRS := by
      refine ⟨∑ d ∈ Finset.range (B + 1), Polynomial.C (PowerSeries.coeff d (coreCycleSeries V.toWRS)) * Polynomial.X ^ d, ?_⟩
      apply PowerSeries.ext
      intro d
      change PowerSeries.coeff d (Polynomial.coeToPowerSeries.ringHom
          (∑ x ∈ Finset.range (B + 1), Polynomial.C (PowerSeries.coeff x (coreCycleSeries V.toWRS)) * Polynomial.X ^ x)) =
        PowerSeries.coeff d (coreCycleSeries V.toWRS)
      rw [map_sum]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, map_sum, PowerSeries.coeff_C_mul_X_pow]
      by_cases hd : d ≤ B
      · rw [Finset.sum_eq_single d]
        · simp
        · intro k _ hne; split_ifs <;> first | rfl | exact absurd ‹_› hne.symm
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Finset.sum_eq_zero]
        · symm
          rw [coeff_coreCycleSeries]
          by_contra hne0
          obtain ⟨c, hc_canon, hc_len, hc_det0⟩ :=
            (coreCycleCoeff_ne_zero_iff V.toWRS d).mp (Nat.cast_ne_zero.mp hne0)
          have hc_mem : c ∈ hV_core_fin.toFinset := hV_core_fin.mem_toFinset.mpr ⟨hc_canon.1, hc_det0⟩
          have hle_B : coreTapeLen c + 1 ≤ B :=
            Finset.le_sup (f := fun edges => coreTapeLen edges + 1) hc_mem
          omega
        · intro k hk; have := Finset.mem_range.mp hk; split_ifs <;> first | rfl | omega
    obtain ⟨QV, hQV⟩ := hV_poly
    let Qlin : Polynomial ℚ :=
      1 - Polynomial.C (Fintype.card ((Pow2Alph Digit M.Γ) ⊕ Fin 2) : ℚ) * Polynomial.X -
        Polynomial.C ((Fintype.card ((FTMRuleIdx V ⊕ Fin 4)) * r : ℕ) : ℚ) * Polynomial.X ^ 2 +
        QV + Polynomial.C (r : ℚ) * Polynomial.X ^ 3
    have hQlin : (Qlin : PowerSeries ℚ) =
        1 - (Fintype.card ((Pow2Alph Digit M.Γ) ⊕ Fin 2) : PowerSeries ℚ) * PowerSeries.X -
          ((Fintype.card ((FTMRuleIdx V ⊕ Fin 4)) * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 +
          coreCycleSeries W := by
      rw [hcore_W, ← hQV]
      simp only [Qlin, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow,
        map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ)]
      change 1 - (Fintype.card ((Pow2Alph Digit M.Γ) ⊕ Fin 2) : PowerSeries ℚ) * PowerSeries.X -
          ((Fintype.card ((FTMRuleIdx V ⊕ Fin 4)) * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 +
          (QV : PowerSeries ℚ) + (r : PowerSeries ℚ) * PowerSeries.X ^ 3 = _
      ring
    have hrat_W : IsRationalSeries (hilbertSeries W.subalgebra) :=
      isRationalSeries_of_mul_eq_one_poly hrec_W ⟨Qlin, hQlin⟩
    exact ⟨hW_fp, hrat_W, fun m hm => isRationalSeries_substPow (by omega : 0 < m) hrat_W⟩
  · -- Infinite `S_acc`: non-FP + transcendental Hilbert series
    intro hinf
    have hV_core_inf : { edges : List (List (Pow2Alph Digit M.Γ) × FTMRuleIdx V × List (Pow2Alph Digit M.Γ)) |
        V.toWRS.IsCoreCycle edges ∧
        (1 - V.toWRS.cycleProduct (edges.map fun e => e.2.1)).det = 0 }.Infinite := by
      have hfn : ∀ q : S_acc, ∃ cs : List (FTMCfg (Pow2Alph Digit M.Γ) (Pow2State M.State k)),
          V.IsCoreCycle cs ∧
          (1 - V.toWRS.cycleProduct ((V.expandCycle cs).map fun e => e.2.1)).det = 0 ∧
          cs.head? = some ⟨[], .start, .L :: (pow2CanonInitCells M q.1.1 q.1.2
            (2 ^ (Nat.clog 2 q.2.2.1.choose) - (q.1.1.length + q.1.2 + 2))).map .cell ++ [.R]⟩ := by
        rintro ⟨⟨w_e, n⟩, hw_e, hacc_wn, hdet0⟩
        obtain ⟨cfg_acc, hMrun, hacc⟩ := hacc_wn.choose_spec
        obtain ⟨cs, hcore, hhd, _, hprod⟩ :=
          pow2Verifier_cycle_complete M hM_cf exactTarget idxWeight h_idx_inv closeWeight h_close_inv
            hw_e hMrun hacc
        refine ⟨cs, hcore, ?_, hhd⟩
        rw [V.expandCycle_cycleProduct hcore.1.1, hprod]; exact hdet0
      choose cs_fn hcs_core hcs_det0 hcs_hd using hfn
      let edges_fn : S_acc → List (List (Pow2Alph Digit M.Γ) × FTMRuleIdx V × List (Pow2Alph Digit M.Γ)) :=
        fun q => V.expandCycle (cs_fn q)
      have hinj : Function.Injective edges_fn := by
        intro q₁ q₂ heq
        have hcon : cs_fn q₁ = cs_fn q₂ := by
          have h1 := V.contractCycle_expandCycle (hcs_core q₁).1.1
          have h2 := V.contractCycle_expandCycle (hcs_core q₂).1.1
          dsimp only [edges_fn] at heq
          rw [← h1, ← h2, heq]
        have hhd_eq := congrArg List.head? hcon
        rw [hcs_hd q₁, hcs_hd q₂, Option.some.injEq, FTMCfg.mk.injEq] at hhd_eq
        have htail := (List.cons.inj hhd_eq.2.2).2
        have hstrip : ∀ (l : List (Pow2Cell Digit M.Γ)),
            (l.map Pow2Alph.cell ++ [Pow2Alph.R]).filterMap
              (fun a : Pow2Alph Digit M.Γ => match a with | .cell c => some c.label | _ => none) =
              l.map Pow2Cell.label := by
          intro l; induction l with | nil => simp | cons c cs ih => simp [ih]
        have hf := congrArg (List.filterMap (fun a : Pow2Alph Digit M.Γ =>
          match a with | .cell c => some c.label | _ => none)) htail
        simp only [List.append_eq] at hf
        rw [hstrip, hstrip] at hf
        have hlbls : ∀ (w_e : List Digit) (n p : ℕ),
            (pow2CanonInitCells M w_e n p).map Pow2Cell.label = canonClockLabels w_e n p := by
          intro w_e n p
          apply List.ext_getElem
          · simp [pow2CanonInitCells_length, canonClockLabels_length]
          · intro i hi1 hi2
            rw [List.getElem_map, pow2CanonInitCells_getElem M w_e n p i
              (by simpa [pow2CanonInitCells_length, canonClockLabels_length] using hi1)]
        rw [hlbls, hlbls] at hf
        obtain ⟨hw_eq, hn_eq⟩ := canonClockLabels_inj_word_tally hf
        apply Subtype.ext
        ext <;> simp [hw_eq, hn_eq]
      have hsub_set : Set.range edges_fn ⊆ { edges | V.toWRS.IsCoreCycle edges ∧
          (1 - V.toWRS.cycleProduct (edges.map fun e => e.2.1)).det = 0 } := by
        rintro _ ⟨q, rfl⟩
        exact ⟨V.expandCycle_isCoreCycle (hcs_core q), hcs_det0 q⟩
      have : Infinite S_acc := hinf.to_subtype
      exact (Set.infinite_range_of_injective hinj).mono hsub_set
    have hW_nfp : ¬ IsFinitelyPresentedAlg K W.subalgebra := by
      rw [disjointUnion_fp_iff hr V.toWRS (fourRuleSystem K r) hout_V hout_4,
        weighted_fp_iff_finite_nonzero_cycles hr V.toWRS hout_V]
      intro ⟨hfin_V, _⟩
      exact hV_core_inf hfin_V
    let CW := coreCycleSeries W
    have hCW_pow2 : ∀ d : ℕ, 3 < d → PowerSeries.coeff d CW ≠ 0 → ∃ j : ℕ, d = 2 ^ j + 3 := by
      intro d hd3 hne0
      have hne_V : PowerSeries.coeff d (coreCycleSeries V.toWRS) ≠ 0 := by
        have hc := congrArg (PowerSeries.coeff d) hcore_W
        have hx3 : PowerSeries.coeff d ((r : PowerSeries ℚ) * PowerSeries.X ^ 3) = 0 := by
          simp only [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul_X_pow,
            ite_eq_right (show d ≠ 3 by omega)]
        rw [map_add, hx3, add_zero] at hc
        rwa [← hc]
      rw [coeff_coreCycleSeries] at hne_V
      obtain ⟨c, hc_canon, hc_len, _⟩ :=
        (coreCycleCoeff_ne_zero_iff V.toWRS d).mp (Nat.cast_ne_zero.mp hne_V)
      obtain ⟨_, _, _, _, _, j, _, hj_eq, _, _, _, _, hctl, _⟩ :=
        pow2Verifier_wrs_coreCycle_sound M exactTarget idxWeight h_idx_inv closeWeight h_close_inv hc_canon.1
      exact ⟨j, by omega⟩
    have hCW_inf : Set.Infinite { d : ℕ | PowerSeries.coeff d CW ≠ 0 } := by
      rw [Set.infinite_iff_exists_gt]
      intro B
      have hex_q : ∃ q ∈ S_acc, ¬ (q.1.length + q.2 ≤ B) := by
        by_contra hall
        push Not at hall
        exact hinf ((set_finite_list_length_le B).subset fun q hq => hall q hq)
      rcases hex_q with ⟨⟨w_e, n⟩, ⟨hw_e, ⟨T, cfg_acc, hMrun, hacc⟩, hdet0⟩, hgt⟩
      have hlen_gt : B < w_e.length + n := by dsimp at hgt; omega
      obtain ⟨hT_lb, _⟩ := hM_cf (clockInputWord w_e n) T cfg_acc hMrun hacc
      have hw_len : (clockInputWord w_e n).length = w_e.length + n + 1 := by
        simp [clockInputWord, List.length_append, List.length_map, List.length_replicate]; omega
      rw [hw_len] at hT_lb
      have hT_pos : 0 < T := by omega
      obtain ⟨_, hT_le_pow⟩ := nat_clog_two_bounds hT_pos
      let j := Nat.clog 2 T
      let d := 2 ^ j + 3
      have hd_gt : B < d := by dsimp only [d, j]; omega
      have hd3 : 3 < d := by dsimp only [d, j]; omega
      obtain ⟨cs, hcore, hhd, hp_eq, hprod⟩ :=
        pow2Verifier_cycle_complete M hM_cf exactTarget idxWeight h_idx_inv closeWeight h_close_inv
          hw_e hMrun hacc
      have hexp_core : V.toWRS.IsCoreCycle (V.expandCycle cs) := V.expandCycle_isCoreCycle hcore
      obtain ⟨k_min, _, hk_min⟩ := exists_rotate_isMinStart V.toWRS hexp_core.1
      let c_can := (V.expandCycle cs).rotate k_min
      have hc_can_core : V.toWRS.IsCoreCycle c_can := by
        refine ⟨⟨isCycle_rotate hexp_core.1.1 k_min, ?_⟩, ?_, ?_⟩
        · dsimp only [c_can]; rw [List.map_rotate]; exact List.nodup_rotate.mpr hexp_core.1.2
        · rcases hexp_core.2.1 with ⟨e, he, he1⟩
          exact ⟨e, List.mem_rotate.mpr he, he1⟩
        · rcases hexp_core.2.2 with ⟨e, he, he2⟩
          exact ⟨e, List.mem_rotate.mpr he, he2⟩
      have hcanon : V.toWRS.IsCanonCore c_can := ⟨hc_can_core, hk_min⟩
      have hdet0_exp : (1 - V.toWRS.cycleProduct ((V.expandCycle cs).map fun e => e.2.1)).det = 0 := by
        rw [V.expandCycle_cycleProduct hcore.1.1, hprod]; exact hdet0
      have hdet0_can : (1 - V.toWRS.cycleProduct (c_can.map fun e => e.2.1)).det = 0 := by
        dsimp only [c_can]
        rwa [wrs_cycleProduct_rotate_det_zero_iff]
      have hctl_can : coreTapeLen c_can = 2 ^ j + 2 := by
        dsimp only [c_can]
        rw [pow2_coreTapeLen_rotate_of_isCycle V.toWRS hexp_core.1.1]
        cases cs with
        | nil => exact absurd rfl hcore.1.1.1
        | cons c₀ rest =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          have hexp0 : V.expandCfg ⟨[], .start, .L :: (pow2CanonInitCells M w_e n (2 ^ Nat.clog 2 T - (w_e.length + n + 2))).map .cell ++ [.R]⟩ =
              [([], Sum.inl ⟨(.start, .L), by simp [V, pow2Verifier, pow2Step]⟩,
                (pow2CanonInitCells M w_e n (2 ^ Nat.clog 2 T - (w_e.length + n + 2))).map .cell ++ [.R])] := rfl
          simp only [FiniteTapeMachine.expandCycle, List.flatMap_cons, hexp0, List.singleton_append,
            coreTapeLen, edgeTapeLen, List.head?_cons, Option.map_some, Option.getD_some,
            List.length_nil, zero_add, List.length_append, List.length_map, List.length_singleton,
            pow2CanonInitCells_length, hp_eq]
          dsimp only [j]; omega
      have hcoeff_V : PowerSeries.coeff d (coreCycleSeries V.toWRS) ≠ 0 := by
        rw [coeff_coreCycleSeries]
        exact Nat.cast_ne_zero.mpr ((coreCycleCoeff_ne_zero_iff V.toWRS d).mpr ⟨c_can, hcanon, by omega, hdet0_can⟩)
      have hcoeff_W : PowerSeries.coeff d CW ≠ 0 := by
        have hc := congrArg (PowerSeries.coeff d) hcore_W
        have hx3 : PowerSeries.coeff d ((r : PowerSeries ℚ) * PowerSeries.X ^ 3) = 0 := by
          simp only [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul_X_pow,
            ite_eq_right (show d ≠ 3 by omega)]
        rw [map_add, hx3, add_zero] at hc
        rwa [hc]
      exact ⟨d, hcoeff_W, hd_gt⟩
    have hCW_gaps : ∀ L N₀ : ℕ, ∃ M_gap ≥ N₀, ∀ t < L, PowerSeries.coeff (M_gap + t) CW = 0 := by
      intro L N₀
      let B := max (L + 1) (N₀ + 4)
      have hB_le : B ≤ 2 ^ B := le_of_lt Nat.lt_two_pow_self
      refine ⟨2 ^ B + 4, by omega, fun t ht => ?_⟩
      by_contra hne0
      obtain ⟨j, hj⟩ := hCW_pow2 (2 ^ B + 4 + t) (by omega) hne0
      have hlt_j : 2 ^ B < 2 ^ j := by omega
      have hj_ge : B + 1 ≤ j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_j
      have hpow_ge : 2 ^ (B + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj_ge
      have hpow_succ : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by rw [pow_succ, mul_two]
      omega
    let P_lin : Polynomial ℚ :=
      1 - Polynomial.C (Fintype.card ((Pow2Alph Digit M.Γ) ⊕ Fin 2) : ℚ) * Polynomial.X ^ 1 -
        Polynomial.C ((Fintype.card ((FTMRuleIdx V ⊕ Fin 4)) * r : ℕ) : ℚ) * Polynomial.X ^ 2
    have hCW_trans_sub : ∀ m : ℕ, 1 ≤ m → ¬ IsAlgebraicSeries (substPow m (hilbertSeries W.subalgebra)) := by
      intro m hm
      let P_lin_m : Polynomial ℚ :=
        1 - Polynomial.C (Fintype.card ((Pow2Alph Digit M.Γ) ⊕ Fin 2) : ℚ) * Polynomial.X ^ m -
          Polynomial.C ((Fintype.card ((FTMRuleIdx V ⊕ Fin 4)) * r : ℕ) : ℚ) * Polynomial.X ^ (2 * m)
      have hPm : (P_lin_m : PowerSeries ℚ) = substPow m (P_lin : PowerSeries ℚ) := by
        apply PowerSeries.ext
        intro d
        simp only [P_lin_m, P_lin, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, map_sub,
          PowerSeries.coeff_C_mul_X_pow, coeff_substPow]
        by_cases hmd : m ∣ d
        · rw [ite_eq_left hmd]
          rcases hmd with ⟨q, rfl⟩
          rw [Nat.mul_div_right q hm]
          have h1 : m * q = 0 ↔ q = 0 := mul_eq_zero_iff_left (by omega)
          have h2 : m * q = m ↔ q = 1 :=
            ⟨fun h => Nat.mul_left_cancel hm (by simpa using h), fun h => by simp [h]⟩
          have h3 : m * q = 2 * m ↔ q = 2 :=
            ⟨fun h => Nat.mul_left_cancel hm (by rw [h, mul_comm]), fun h => by simp [h, mul_comm]⟩
          simp only [PowerSeries.coeff_one, h1, h2, h3]
        · rw [ite_eq_right hmd]
          have hne0 : d ≠ 0 := fun h => hmd ⟨0, by simp [h]⟩
          have hnem : d ≠ m := fun h => hmd ⟨1, by simp [h]⟩
          have hne2m : d ≠ 2 * m := fun h => hmd ⟨2, by rw [h, mul_comm]⟩
          simp [PowerSeries.coeff_one, hne0, hnem, hne2m]
      have hmul_sub : substPow m (hilbertSeries W.subalgebra) *
          ((P_lin_m : PowerSeries ℚ) + substPow m CW) = 1 := by
        rw [hPm, ← substPow_add, ← substPow_mul]
        have h1 : (P_lin : PowerSeries ℚ) + CW =
            1 - (Fintype.card ((Pow2Alph Digit M.Γ) ⊕ Fin 2) : PowerSeries ℚ) * PowerSeries.X -
              ((Fintype.card ((FTMRuleIdx V ⊕ Fin 4)) * r : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 2 +
              coreCycleSeries W := by
          simp only [P_lin, CW, pow_one, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
            Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow,
            map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ)]
        rw [h1, hrec_W, substPow_one']
      have hsub_inf : Set.Infinite { d : ℕ | PowerSeries.coeff d (substPow m CW) ≠ 0 } := by
        have hinj_mul : Function.Injective (fun d : ℕ => m * d) := fun a b h => Nat.mul_left_cancel hm h
        have hsub : (fun d => m * d) '' { d : ℕ | PowerSeries.coeff d CW ≠ 0 } ⊆
            { d : ℕ | PowerSeries.coeff d (substPow m CW) ≠ 0 } := by
          rintro _ ⟨d, hd, rfl⟩
          simp only [Set.mem_ofPred_eq, coeff_substPow, dvd_mul_right, ↓reduceIte,
            Nat.mul_div_right _ hm]
          exact hd
        exact (hCW_inf.image (hinj_mul.injOn)).mono hsub
      have hsub_gaps : ∀ L N₀ : ℕ, ∃ M_gap ≥ N₀,
          ∀ t < L, PowerSeries.coeff (M_gap + t) (substPow m CW) = 0 := by
        intro L N₀
        obtain ⟨M_gap, hM_ge, hM_zero⟩ := hCW_gaps L N₀
        refine ⟨m * M_gap, le_trans hM_ge (Nat.le_mul_of_pos_left M_gap hm), fun t ht => ?_⟩
        rw [coeff_substPow]
        split_ifs with hdvd
        · rcases hdvd with ⟨q, hq⟩
          have hq_ge : M_gap ≤ q := by nlinarith
          have hq_lt : q - M_gap < L := by
            have : m * (q - M_gap) = t := by
              rw [Nat.mul_sub_left_distrib, ← hq]
              omega
            nlinarith
          have hzq := hM_zero (q - M_gap) hq_lt
          rw [Nat.add_sub_cancel' hq_ge] at hzq
          have hdiv : (m * M_gap + t) / m = q := by rw [hq, Nat.mul_div_right _ hm]
          rwa [hdiv]
        · rfl
      have hsub_trans : ¬ IsAlgebraicSeries (substPow m CW) :=
        transcendental_of_infinite_support_arbitrarily_long_zero_gaps (substPow m CW) hsub_inf hsub_gaps
      intro halg
      have halg1 := isAlgebraicSeries_of_inv hmul_sub halg
      have halg2 := isAlgebraicSeries_add_poly (-P_lin_m) halg1
      have hsimpl : ((P_lin_m : PowerSeries ℚ) + substPow m CW) + ((-P_lin_m : Polynomial ℚ) : PowerSeries ℚ) =
          substPow m CW := by
        simp only [Polynomial.coe_neg]
        ring
      rw [hsimpl] at halg2
      exact hsub_trans halg2
    refine ⟨hW_nfp, ?_, hCW_trans_sub⟩
    simpa [substPow_one'] using hCW_trans_sub 1 le_rfl

end Pow2CoreSpec

end DecidingAbstractFreenessFull



