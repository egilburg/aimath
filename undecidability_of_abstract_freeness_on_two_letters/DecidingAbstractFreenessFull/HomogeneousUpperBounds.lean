module

public import DecidingAbstractFreenessFull.TwelveMarkerPCP
public import DecidingAbstractFreenessFull.CyclePresentation
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Homogeneous Upper Bounds ($\Pi^0_1$ Freeness and $\Sigma^0_2$ Presentation/Hilbert Series)

This file formalizes all homogeneous upper bounds for `AbstractFreenessFull`:
1. Parametric computable field-operation engine (`FieldOps`, `CompFieldOps`, `FieldOpsHom`)
   covering both arbitrary `[EffectiveField K]` and varying finite-extension quotients
   `AdjoinRoot (listToPoly q)` (`q : List (ZMod p)`) uniformly.
2. Computable exact homogeneous linear-algebra engine (`normHomogGensOps`, `wordsOfWeight`,
   `evalWordMatOps`, `compHilbertCoeff`, `compKerBasis`):
   - Exact Hilbert coefficient `compHilbertCoeff x n = hilbertCoeff (adjoinHomogVarAlph x) n`.
   - Exact kernel basis `compKerBasis` via augmented RREF `[evalWordMat | I]`.
3. $\Sigma^0_2$ upper bound for finite presentability (`fpTestUpTo`, `fp_varAlph_homog_isSigma02`,
   `fp_quadBinom_isSigma02`, `fp_homog_isSigma02`, `fp_bounded_deg_homog_isSigma02`,
   `fp_uniform_finExt_homog_isSigma02`).
4. $\Pi^0_1$ upper bound for homogeneous abstract freeness (`freeHomogTest`,
   `free_varAlph_homog_isPi01`, `free_quadBinom_codim12_isPi01`, `free_two_letter_homog_isPi01`,
   `free_bounded_deg_homog_isPi01`, `free_uniform_finExt_homog_isPi01`) via greedy generator
   selection modulo $R_+^2$ and `injective_of_surjective_aug_indep_mod_sq`.
5. $\Sigma^0_2$ upper bounds for rationality and algebraicity of homogeneous Hilbert series
   across all four input regimes (`ratHilbert_*_isSigma02`, `algHilbert_*_isSigma02`).
-/

namespace DecidingAbstractFreenessFull

open Encodable Denumerable

/-! ### 1. Computable List & Predicate Combinators -/

section ComputableHelpers

private lemma computable_list_append {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → List β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a ++ g a) :=
  Computable.list_append.comp hf hg

private lemma computable_list_flatten {α : Type*} [Primcodable α] :
    Computable (List.flatten : List (List α) → List α) := by
  have hfold := computable_list_foldr
    (fun p : List (List α) × List α × List α => p.2.1 ++ p.2.2)
    Computable.id (Computable.const ([] : List α))
    (Computable.list_append.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))
  refine hfold.of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a l ih =>
    dsimp only [id_eq] at ih ⊢
    rw [List.foldr_cons, ih]
    rfl

private lemma computable_list_flatMap {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} (h : α × β → List γ)
    (hf : Computable f) (hh : Computable h) :
    Computable (fun a => (f a).flatMap (fun b => h (a, b))) := by
  have hmap := computable_list_map h hf hh
  exact (computable_list_flatten.comp hmap).of_eq fun a => by
    simp [List.flatMap_def]

private lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} (p : α × β → Bool)
    (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).any (fun b => p (a, b))) := by
  have hstep : Computable (fun q : α × β × Bool => p (q.1, q.2.1) || q.2.2) :=
    Primrec.or.to_comp.comp
      (hp.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr
    (fun q : α × β × Bool => p (q.1, q.2.1) || q.2.2)
    hf (Computable.const false) hstep
  refine hfold.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

private lemma computable_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable (fun a => List.replicate (n a) (x a)) := by
  have hrec := Computable.nat_rec hn (Computable.const ([] : List β))
    (Computable.list_cons.comp (hx.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => exact congrArg (x a :: ·) ih

private def takeLastAux {β : Type*} (m : ℕ) (x : β) (acc : List β × ℕ) : List β × ℕ :=
  if acc.2 < m then (x :: acc.1, acc.2 + 1) else (acc.1, acc.2 + 1)

private lemma takeLastAux_eq {β : Type*} (m : ℕ) (l : List β) :
    l.foldr (takeLastAux m) ([], 0) = (l.drop (l.length - m), l.length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons, ih, takeLastAux, List.length_cons]
    split_ifs with h
    · have h1 : l.length + 1 - m = 0 := by omega
      have h2 : l.length - m = 0 := by omega
      simp [h1, h2]
    · have hsub : l.length + 1 - m = (l.length - m) + 1 := by omega
      rw [hsub, List.drop_succ_cons]

private lemma computable_list_drop {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → List β} (hn : Computable n) (hf : Computable f) :
    Computable (fun a => (f a).drop (n a)) := by
  have hm : Computable (fun a => (f a).length - n a) :=
    Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hf) hn
  let Q := (α × ℕ) × β × (List β × ℕ)
  have hlt : Computable (fun q : Q => decide (q.2.2.2 < q.1.2)) :=
    Primrec.nat_lt.decide.to_comp.comp
      ((Computable.snd : Computable (fun s : List β × ℕ => s.2)).comp
        ((Computable.snd : Computable (fun p : β × (List β × ℕ) => p.2)).comp Computable.snd))
      ((Computable.snd : Computable (fun t : α × ℕ => t.2)).comp Computable.fst)
  have hx : Computable (fun q : Q => q.2.1) :=
    (Computable.fst : Computable (fun p : β × (List β × ℕ) => p.1)).comp Computable.snd
  have hacc1 : Computable (fun q : Q => q.2.2.1) :=
    (Computable.fst : Computable (fun s : List β × ℕ => s.1)).comp
      ((Computable.snd : Computable (fun p : β × (List β × ℕ) => p.2)).comp Computable.snd)
  have hacc2 : Computable (fun q : Q => q.2.2.2 + 1) :=
    Computable.succ.comp
      ((Computable.snd : Computable (fun s : List β × ℕ => s.2)).comp
        ((Computable.snd : Computable (fun p : β × (List β × ℕ) => p.2)).comp Computable.snd))
  have hstep : Computable (fun q : Q => takeLastAux q.1.2 q.2.1 q.2.2) :=
    (Computable.cond hlt
      (Computable.pair (Computable.list_cons.comp hx hacc1) hacc2)
      (Computable.pair hacc1 hacc2)).of_eq fun q => by
      dsimp only [takeLastAux]
      cases h : decide (q.2.2.2 < q.1.2)
      · simp only [decide_eq_false_iff_not] at h
        simp [h]
      · simp only [decide_eq_true_eq] at h
        simp [h]
  have hfold := computable_list_foldr
    (fun q : Q => takeLastAux q.1.2 q.2.1 q.2.2)
    (hf.comp Computable.fst)
    (Computable.const (([] : List β), 0))
    hstep
  refine (Computable.fst.comp (hfold.comp (Computable.pair Computable.id hm))).of_eq fun a => ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [takeLastAux_eq]
  by_cases hle : n a ≤ (f a).length
  · rw [Nat.sub_sub_self hle]
  · rw [show (f a).length - n a = 0 by omega, Nat.sub_zero, List.drop_length,
      List.drop_eq_nil_of_le (by omega)]

private lemma computable_list_getLastD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {d : α → β} (hf : Computable f) (hd : Computable d) :
    Computable (fun a => (f a).getLastD (d a)) := by
  have h := computable_list_getD hf
    (Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hf) (Computable.const 1)) hd
  exact h.of_eq fun a => (getLastD_eq_getD_length_sub_one (f a) (d a)).symm

private lemma computable_nat_pow {α : Type*} [Primcodable α]
    {b e : α → ℕ} (hb : Computable b) (he : Computable e) :
    Computable (fun a => (b a) ^ (e a)) := by
  have hrec := Computable.nat_rec he (Computable.const 1)
    (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
      (hb.comp Computable.fst)).to₂
  refine hrec.of_eq fun a => ?_
  induction e a with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

private lemma computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Bool} {f g : α → β}
    (hp : Computable p) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := by
  refine (Computable.cond hp hf hg).of_eq fun a => ?_
  cases p a <;> rfl

private lemma computablePred_of_bool {α : Type*} [Primcodable α] {b : α → Bool}
    (hb : Computable b) {P : α → Prop} (hP : ∀ x, b x = true ↔ P x) : ComputablePred P :=
  ⟨fun x => decidable_of_iff (b x = true) (hP x),
   hb.of_eq fun x => by
     cases hbx : b x
     · exact (@decide_eq_false (P x) (decidable_of_iff (b x = true) (hP x))
         (fun hp => by rw [(hP x).mpr hp] at hbx; cases hbx)).symm
     · exact (@decide_eq_true (P x) (decidable_of_iff (b x = true) (hP x))
         ((hP x).mp hbx)).symm⟩

private lemma computablePred_and {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) : ComputablePred (fun x => P x ∧ Q x) := by
  rcases hP with ⟨dP, hP⟩
  rcases hQ with ⟨dQ, hQ⟩
  refine computablePred_of_bool (Computable.cond hP hQ (Computable.const false)) fun x => ?_
  by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [h1, h2]

end ComputableHelpers

/-! ### 2. Parametric Computable Field Operations (`FieldOps`, `FieldOpsHom`, `CompFieldOps`) -/

section FieldOpsSection

structure FieldOps (F : Type*) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  sub : F → F → F
  mul : F → F → F
  inv : F → F
  eqZero : F → Bool

structure FieldOpsHom {F K : Type*} [Field K] (ops : FieldOps F) (φ : F → K) : Prop where
  map_zero : φ ops.zero = 0
  map_one : φ ops.one = 1
  map_add : ∀ a b, φ (ops.add a b) = φ a + φ b
  map_neg : ∀ a, φ (ops.neg a) = - φ a
  map_sub : ∀ a b, φ (ops.sub a b) = φ a - φ b
  map_mul : ∀ a b, φ (ops.mul a b) = φ a * φ b
  map_inv : ∀ a, φ (ops.inv a) = (φ a)⁻¹
  eqZero_iff : ∀ a, ops.eqZero a = true ↔ φ a = 0

def effectiveFieldOps (K : Type*) [Field K] [DecidableEq K] : FieldOps K where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  inv := Inv.inv
  eqZero a := decide (a = 0)

lemma effectiveFieldOpsHom (K : Type*) [Field K] [DecidableEq K] :
    FieldOpsHom (effectiveFieldOps K) id where
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_neg _ := rfl
  map_sub _ _ := rfl
  map_mul _ _ := rfl
  map_inv _ := rfl
  eqZero_iff a := by simp [effectiveFieldOps]

structure CompFieldOps (α F : Type*) [Primcodable α] [Primcodable F] where
  ops : α → FieldOps F
  computable_zero : Computable (fun a => (ops a).zero)
  computable_one : Computable (fun a => (ops a).one)
  computable_add : Computable (fun p : α × F × F => (ops p.1).add p.2.1 p.2.2)
  computable_neg : Computable (fun p : α × F => (ops p.1).neg p.2)
  computable_sub : Computable (fun p : α × F × F => (ops p.1).sub p.2.1 p.2.2)
  computable_mul : Computable (fun p : α × F × F => (ops p.1).mul p.2.1 p.2.2)
  computable_inv : Computable (fun p : α × F => (ops p.1).inv p.2)
  computable_eqZero : Computable (fun p : α × F => (ops p.1).eqZero p.2)

def compFieldOpsEffective (K : Type*) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    CompFieldOps Unit K where
  ops _ := effectiveFieldOps K
  computable_zero := Computable.const 0
  computable_one := Computable.const 1
  computable_add := EffectiveField.computable_add.comp
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  computable_neg := EffectiveField.computable_neg.comp Computable.snd
  computable_sub := (EffectiveField.computable_sub K).comp
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  computable_mul := EffectiveField.computable_mul.comp
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  computable_inv := EffectiveField.computable_inv.comp Computable.snd
  computable_eqZero := (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const (0 : K))).of_eq
    fun _ => rfl

end FieldOpsSection

/-! ### 3. Parametric Gaussian Elimination & Left Nullspace -/

section ParametricGauss

def normRowOps {F : Type*} (ops : FieldOps F) (n : ℕ) (r : List F) : List F :=
  (List.range n).map fun i => r.getD i ops.zero

def scaleRowOps {F : Type*} (ops : FieldOps F) (c : F) (r : List F) : List F :=
  r.map (ops.mul c)

def subScaledRowOps {F : Type*} (ops : FieldOps F) (r : List F) (c : F) (p : List F) : List F :=
  List.zipWith (fun a b => ops.sub a (ops.mul c b)) r p

def splitFirstPivotStepOps {F : Type*} (ops : FieldOps F) (col : ℕ) (r : List F)
    (st : List (List F) × Option (List F × List (List F))) :
    List (List F) × Option (List F × List (List F)) :=
  (r :: st.1,
    if !(ops.eqZero (r.getD col ops.zero)) then some (r, st.1)
    else st.2.map fun pr => (pr.1, r :: pr.2))

def splitFirstPivotOps {F : Type*} (ops : FieldOps F) (col : ℕ) (rows : List (List F)) :
    Option (List F × List (List F)) :=
  (rows.foldr (splitFirstPivotStepOps ops col) ([], none)).2

def gaussStepOps {F : Type*} (ops : FieldOps F) (col : ℕ)
    (st : List (ℕ × List F) × List (List F)) : List (ℕ × List F) × List (List F) :=
  match splitFirstPivotOps ops col st.2 with
  | none => st
  | some pr =>
    let p' := scaleRowOps ops (ops.inv (pr.1.getD col ops.zero)) pr.1
    let pivs' := st.1.map (fun q => (q.1, subScaledRowOps ops q.2 (q.2.getD col ops.zero) p')) ++ [(col, p')]
    let rem'' := pr.2.map (fun r => subScaledRowOps ops r (r.getD col ops.zero) p')
    (pivs', rem'')

def gaussReduceWithPivotsOps {F : Type*} (ops : FieldOps F) (n : ℕ) (rows : List (List F)) :
    List (ℕ × List F) :=
  ((List.range n).foldl (fun st col => gaussStepOps ops col st) ([], rows.map (normRowOps ops n))).1

def gaussReduceOps {F : Type*} (ops : FieldOps F) (n : ℕ) (rows : List (List F)) :
    List (List F) :=
  (gaussReduceWithPivotsOps ops n rows).map Prod.snd

def inSpanOps {F : Type*} (ops : FieldOps F) (n : ℕ) (rows : List (List F)) (v : List F) : Bool :=
  let pivs := gaussReduceWithPivotsOps ops n rows
  let v' := pivs.foldl (fun w cp => subScaledRowOps ops w (w.getD cp.1 ops.zero) cp.2) (normRowOps ops n v)
  v'.all ops.eqZero

def oneHotOps {F : Type*} (ops : FieldOps F) (r i : ℕ) : List F :=
  (List.range r).map fun j => if j = i then ops.one else ops.zero

def augIdentMatOps {F : Type*} (ops : FieldOps F) (C : ℕ) (rows : List (List F)) :
    List (List F) :=
  (List.range rows.length).map fun i =>
    normRowOps ops C (rows.getD i []) ++ oneHotOps ops rows.length i

def leftNullspaceBasisOps {F : Type*} (ops : FieldOps F) (C : ℕ) (rows : List (List F)) :
    List (List F) :=
  let aug := augIdentMatOps ops C rows
  let pivs := gaussReduceWithPivotsOps ops (C + rows.length) aug
  (pivs.filter (fun cp => decide (C ≤ cp.1))).map (fun cp => cp.2.drop C)

section GaussOpsMap

variable {F K : Type*} [Field K] [DecidableEq K] {ops : FieldOps F} {φ : F → K}

omit [DecidableEq K] in
private lemma getD_map_zero (hφ : FieldOpsHom ops φ) (r : List F) (i : ℕ) :
    (r.map φ).getD i 0 = φ (r.getD i ops.zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[i]? <;> simp [hφ.map_zero]

omit [DecidableEq K] in
private lemma normRowOps_map (hφ : FieldOpsHom ops φ) (n : ℕ) (r : List F) :
    (normRowOps ops n r).map φ = normRow n (r.map φ) := by
  simp only [normRowOps, normRow, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  exact (getD_map_zero hφ r i).symm

omit [DecidableEq K] in
private lemma scaleRowOps_map (hφ : FieldOpsHom ops φ) (c : F) (r : List F) :
    (scaleRowOps ops c r).map φ = scaleRow (φ c) (r.map φ) := by
  simp only [scaleRowOps, scaleRow, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp [hφ.map_mul]

omit [DecidableEq K] in
private lemma subScaledRowOps_map (hφ : FieldOpsHom ops φ) (r : List F) (c : F) (p : List F) :
    (subScaledRowOps ops r c p).map φ = subScaledRow (r.map φ) (φ c) (p.map φ) := by
  induction r generalizing p with
  | nil => simp [subScaledRowOps, subScaledRow]
  | cons a r ih =>
    cases p with
    | nil => simp [subScaledRowOps, subScaledRow]
    | cons b p =>
      simp only [subScaledRowOps, subScaledRow, List.zipWith_cons_cons, List.map_cons]
      congr 1
      · simp [hφ.map_sub, hφ.map_mul]
      · exact ih p

private lemma splitFirstPivotOps_map (hφ : FieldOpsHom ops φ) (col : ℕ) (rows : List (List F)) :
    (splitFirstPivotOps ops col rows).map (fun pr => (pr.1.map φ, pr.2.map (List.map φ))) =
      splitFirstPivot col (rows.map (List.map φ)) := by
  have hfold : ∀ rs : List (List F),
      let st1 := rs.foldr (splitFirstPivotStepOps ops col) ([], none)
      let st2 := (rs.map (List.map φ)).foldr (splitFirstPivotStep col) ([], none)
      st2 = (st1.1.map (List.map φ), st1.2.map (fun pr => (pr.1.map φ, pr.2.map (List.map φ)))) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih]
      dsimp only [splitFirstPivotStepOps, splitFirstPivotStep]
      congr 1
      have hzero_iff : (ops.eqZero (r.getD col ops.zero) = true) ↔ ((r.map φ).getD col 0 = 0) := by
        rw [getD_map_zero hφ]
        exact hφ.eqZero_iff _
      by_cases hzero : ops.eqZero (r.getD col ops.zero) = true
      · have hzero' : ¬ ((r.map φ).getD col 0 ≠ 0) := not_not.mpr (hzero_iff.mp hzero)
        have hfalse : (!ops.eqZero (r.getD col ops.zero)) = false := by rw [hzero]; rfl
        rw [ite_eq_right hzero', ite_eq_right (by rw [hfalse]; exact Bool.false_ne_true)]
        cases (rs.foldr (splitFirstPivotStepOps ops col) ([], none)).2 <;> simp
      · have hne' : (r.map φ).getD col 0 ≠ 0 := fun hz => hzero (hzero_iff.mpr hz)
        have htrue : (!ops.eqZero (r.getD col ops.zero)) = true := by
          cases h1 : ops.eqZero (r.getD col ops.zero)
          · rfl
          · exact absurd h1 hzero
        rw [ite_eq_left hne', ite_eq_left htrue]
        rfl
  exact congrArg Prod.snd (hfold rows) |>.symm

private lemma gaussStepOps_map (hφ : FieldOpsHom ops φ) (col : ℕ)
    (st : List (ℕ × List F) × List (List F)) :
    (let st' := gaussStepOps ops col st
     (st'.1.map (fun q => (q.1, q.2.map φ)), st'.2.map (List.map φ))) =
      gaussStep col (st.1.map (fun q => (q.1, q.2.map φ)), st.2.map (List.map φ)) := by
  dsimp only [gaussStepOps, gaussStep]
  rw [← splitFirstPivotOps_map hφ col st.2]
  cases splitFirstPivotOps ops col st.2 with
  | none => rfl
  | some pr =>
    dsimp only
    simp only [Option.map_some, List.map_append, List.map_cons, List.map_nil, List.map_map]
    have hp' : (scaleRowOps ops (ops.inv (pr.1.getD col ops.zero)) pr.1).map φ =
        scaleRow ((pr.1.map φ).getD col 0)⁻¹ (pr.1.map φ) := by
      rw [scaleRowOps_map hφ, hφ.map_inv, getD_map_zero hφ]
    rw [Prod.mk.injEq]
    constructor
    · congr 1
      · refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp_apply]
        rw [subScaledRowOps_map hφ, getD_map_zero hφ, hp']
      · simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
        exact hp'
    · refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply]
      rw [subScaledRowOps_map hφ, getD_map_zero hφ, hp']

lemma gaussReduceWithPivotsOps_map (hφ : FieldOpsHom ops φ) (n : ℕ) (rows : List (List F)) :
    (gaussReduceWithPivotsOps ops n rows).map (fun q => (q.1, q.2.map φ)) =
      gaussReduceWithPivots n (rows.map (List.map φ)) := by
  unfold gaussReduceWithPivotsOps gaussReduceWithPivots
  have hgen : ∀ l : List ℕ,
      (let st := l.foldl (fun st col => gaussStepOps ops col st) ([], rows.map (normRowOps ops n))
       (st.1.map (fun q => (q.1, q.2.map φ)), st.2.map (List.map φ))) =
      l.foldl (fun st col => gaussStep col st) ([], (rows.map (List.map φ)).map (normRow n)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      simp only [List.foldl_nil, List.map_nil, List.map_map]
      refine Prod.ext rfl (List.map_congr_left fun r _ => ?_)
      exact normRowOps_map hφ n r
    | append_singleton l col ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [← ih, gaussStepOps_map hφ col]
  exact congrArg Prod.fst (hgen (List.range n))

lemma gaussReduceOps_map (hφ : FieldOpsHom ops φ) (n : ℕ) (rows : List (List F)) :
    (gaussReduceOps ops n rows).map (List.map φ) = gaussReduce n (rows.map (List.map φ)) := by
  simp only [gaussReduceOps, gaussReduce, ← gaussReduceWithPivotsOps_map hφ n rows, List.map_map]
  rfl

lemma inSpanOps_map (hφ : FieldOpsHom ops φ) (n : ℕ) (rows : List (List F)) (v : List F) :
    inSpanOps ops n rows v = inSpan n (rows.map (List.map φ)) (v.map φ) := by
  dsimp only [inSpanOps, inSpan]
  rw [← gaussReduceWithPivotsOps_map hφ n rows]
  set pivs := gaussReduceWithPivotsOps ops n rows
  have hfold : ∀ (l : List (ℕ × List F)) (w : List F),
      (l.foldl (fun w cp => subScaledRowOps ops w (w.getD cp.1 ops.zero) cp.2) w).map φ =
      (l.map (fun q => (q.1, q.2.map φ))).foldl (fun w cp => subScaledRow w (w.getD cp.1 0) cp.2)
        (w.map φ) := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons cp l ih =>
      intro w
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, subScaledRowOps_map hφ, getD_map_zero hφ]
  rw [← normRowOps_map hφ n v, ← hfold pivs (normRowOps ops n v)]
  set w' := pivs.foldl (fun w cp => subScaledRowOps ops w (w.getD cp.1 ops.zero) cp.2)
    (normRowOps ops n v)
  rw [List.all_map]
  congr 1
  funext a
  simp only [Function.comp_apply]
  cases h : ops.eqZero a
  · simp [(mt (hφ.eqZero_iff a).mpr) (by simp [h])]
  · simp [(hφ.eqZero_iff a).mp h]

lemma leftNullspaceBasisOps_map (hφ : FieldOpsHom ops φ) (C : ℕ) (rows : List (List F)) :
    (leftNullspaceBasisOps ops C rows).map (List.map φ) =
      leftNullspaceBasisOps (effectiveFieldOps K) C (rows.map (List.map φ)) := by
  dsimp only [leftNullspaceBasisOps]
  have haug : (augIdentMatOps ops C rows).map (List.map φ) =
      augIdentMatOps (effectiveFieldOps K) C (rows.map (List.map φ)) := by
    dsimp only [augIdentMatOps]
    rw [List.length_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, List.map_append, normRowOps_map hφ]
    congr 1
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases rows[i]? with
      | none => simp [normRowOps, normRow, effectiveFieldOps]
      | some r => rfl
    · simp only [oneHotOps, effectiveFieldOps, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      split_ifs
      · exact hφ.map_one
      · exact hφ.map_zero
  rw [List.length_map, ← haug]
  have hpivs2 := gaussReduceWithPivotsOps_map hφ (C + rows.length) (augIdentMatOps ops C rows)
  have heq : gaussReduceWithPivotsOps (effectiveFieldOps K) (C + rows.length)
      ((augIdentMatOps ops C rows).map (List.map φ)) =
      (gaussReduceWithPivotsOps ops (C + rows.length) (augIdentMatOps ops C rows)).map
        (fun q => (q.1, q.2.map φ)) := by
    have hcomp2 := (gaussReduceWithPivotsOps_map (effectiveFieldOpsHom K) (C + rows.length)
      ((augIdentMatOps ops C rows).map (List.map φ))).symm
    have hmap_id : (List.map id : List K → List K) = id := funext List.map_id
    simp only [hmap_id, List.map_id] at hcomp2
    rw [← hpivs2] at hcomp2
    simpa using hcomp2.symm
  rw [heq, List.filter_map, List.map_map, List.map_map]
  refine List.map_congr_left fun cp _ => ?_
  simp [List.map_drop]

end GaussOpsMap

section LeftNullspaceCorrectness

lemma leftNullspaceBasis_span_eq {K : Type*} [Field K] [DecidableEq K]
    (C : ℕ) (rows : List (List K)) :
    Submodule.span K (listToVec rows.length ''
        { v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) C rows }) =
      { coeffs : Fin rows.length → K |
        ∑ i : Fin rows.length, coeffs i • listToVec C (rows.getD i.1 []) = 0 } := by
  set aug := augIdentMatOps (effectiveFieldOps K) C rows
  have haug_len : aug.length = rows.length := by simp [aug, augIdentMatOps]
  have hpivs_eq : gaussReduceWithPivotsOps (effectiveFieldOps K) (C + rows.length) aug =
      gaussReduceWithPivots (C + rows.length) aug := by
    have h := gaussReduceWithPivotsOps_map (effectiveFieldOpsHom K) (C + rows.length) aug
    simpa using h
  set pivs := gaussReduceWithPivots (C + rows.length) aug
  obtain ⟨hpw, hrref⟩ := gaussReduceWithPivots_isRREF (C + rows.length) aug
  have hspan_aug :
      Submodule.span K (listToVec (C + rows.length) '' (Prod.snd '' { p | p ∈ pivs })) =
        Submodule.span K (listToVec (C + rows.length) '' { r | r ∈ aug }) := by
    rw [← gaussReduce_span_eq (C + rows.length) aug]
    congr 2
    ext r
    simp [gaussReduce, pivs]
  have haug_get : ∀ i : Fin rows.length,
      (∀ j : Fin C, listToVec (C + rows.length) aug[i.1] ⟨j.1, by omega⟩ =
        listToVec C (rows.getD i.1 []) j) ∧
      (∀ k : Fin rows.length, listToVec (C + rows.length) aug[i.1] ⟨C + k.1, by omega⟩ =
        if k = i then 1 else 0) := by
    intro i
    have hi_aug : i.1 < aug.length := by rw [haug_len]; exact i.isLt
    have hrow : aug[i.1]'hi_aug =
        normRow C (rows.getD i.1 []) ++ oneHotOps (effectiveFieldOps K) rows.length i.1 := by
      simp [aug, augIdentMatOps, i.isLt, normRowOps, normRow, effectiveFieldOps]
    have hnorm_len : (normRow C (rows.getD i.1 [])).length = C := normRow_length C _
    constructor
    · intro j
      have hj := normRow_getD C (rows.getD i.1 []) j.isLt
      simp only [listToVec]
      rw [List.getD_eq_getElem?_getD, hrow, List.getElem?_append_left (by rw [hnorm_len]; exact j.isLt)]
      simpa [List.getD_eq_getElem?_getD] using hj
    · intro k
      simp only [listToVec]
      rw [List.getD_eq_getElem?_getD, hrow, List.getElem?_append_right (by rw [hnorm_len]; omega), hnorm_len]
      simp [oneHotOps, effectiveFieldOps, k.isLt, Fin.ext_iff]
  have hbasis_eq :
      leftNullspaceBasisOps (effectiveFieldOps K) C rows =
        (pivs.filter (fun cp => decide (C ≤ cp.1))).map (fun cp => cp.2.drop C) := by
    simp [leftNullspaceBasisOps, aug, hpivs_eq, pivs]
  have hvec_split : ∀ p ∈ Submodule.span K (listToVec (C + rows.length) '' { r | r ∈ aug }),
      ∃ coeffs : Fin rows.length → K,
        (∀ k : Fin rows.length, coeffs k = p ⟨C + k.1, by omega⟩) ∧
        (∀ j : Fin C, p ⟨j.1, by omega⟩ = ∑ i : Fin rows.length, coeffs i * listToVec C (rows.getD i.1 []) j) := by
    intro p hp
    have himg : { r | r ∈ aug } = Set.range (fun i : Fin rows.length => aug[i.1]'(by rw [haug_len]; exact i.isLt)) := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_range, List.mem_iff_getElem]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i.1, by omega, rfl⟩
    have hp' : p ∈ Submodule.span K (Set.range fun i : Fin rows.length => listToVec (C + rows.length) (aug[i.1]'(by rw [haug_len]; exact i.isLt))) := by
      convert hp using 2
      rw [himg, ← Set.range_comp]
      rfl
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp'
    refine ⟨c, fun k => ?_, fun j => ?_⟩
    · have hk := congrFun hc ⟨C + k.1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [← hk]
      symm
      rw [Finset.sum_eq_single k]
      · rw [(haug_get k).2 k, ite_eq_left rfl, mul_one]
      · intro i _ hne
        rw [(haug_get i).2 k, ite_eq_right hne.symm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    · have hj := congrFun hc ⟨j.1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      rw [← hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(haug_get i).1 j]
  let N : Submodule K (Fin rows.length → K) :=
    { carrier := { coeffs : Fin rows.length → K |
        ∑ i : Fin rows.length, coeffs i • listToVec C (rows.getD i.1 []) = 0 }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        rw [ha, smul_zero] }
  ext coeffs
  simp only [Submodule.mem_span_set, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hmem
    rw [← Submodule.mem_span_set] at hmem
    have hsub : Submodule.span K (listToVec rows.length ''
        { v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) C rows }) ≤ N := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [Set.mem_ofPred_eq, hbasis_eq, List.mem_map] at hv
      rcases hv with ⟨⟨col, p⟩, hcp_filt, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq] at hcp_filt
      rcases hcp_filt with ⟨hcp_piv, hC_le⟩
      have hp_span : listToVec (C + rows.length) p ∈
          Submodule.span K (listToVec (C + rows.length) '' { r | r ∈ aug }) := by
        rw [← hspan_aug]
        exact Submodule.subset_span ⟨p, ⟨(col, p), hcp_piv, rfl⟩, rfl⟩
      obtain ⟨c, hc_right, hc_left⟩ := hvec_split _ hp_span
      have hp_len := (hrref col p hcp_piv).2.1
      have hp_zeros := (hrref col p hcp_piv).2.2.2.1
      have hc_eq : listToVec rows.length (p.drop C) = c := by
        ext k
        rw [hc_right k]
        simp [listToVec, List.getD_eq_getElem?_getD, List.getElem?_drop]
      change ∑ i : Fin rows.length, listToVec rows.length (p.drop C) i • listToVec C (rows.getD i.1 []) = 0
      rw [hc_eq]
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hc_left j]
      exact hp_zeros j.1 (lt_of_lt_of_le j.isLt hC_le)
    exact hsub hmem
  · intro hzero
    let v : Fin (C + rows.length) → K := fun idx =>
      if h : idx.1 < C then 0 else coeffs ⟨idx.1 - C, by omega⟩
    have hv_span : v ∈ Submodule.span K (listToVec (C + rows.length) '' { r | r ∈ aug }) := by
      have hv_eq : v = ∑ i : Fin rows.length,
          coeffs i • listToVec (C + rows.length) (aug[i.1]'(by rw [haug_len]; exact i.isLt)) := by
        ext idx
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
        by_cases hidx : idx.1 < C
        · rw [dite_eq_left hidx]
          have h0 := congrFun hzero ⟨idx.1, hidx⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
          rw [← h0]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 := (haug_get i).1 ⟨idx.1, hidx⟩
          simpa using congrArg (coeffs i * ·) h1.symm
        · rw [dite_eq_right hidx]
          let k : Fin rows.length := ⟨idx.1 - C, by omega⟩
          have hidx_eq : idx = ⟨C + k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          conv_rhs => rw [hidx_eq]
          symm
          rw [Finset.sum_eq_single k]
          · rw [(haug_get k).2 k, ite_eq_left rfl, mul_one]
          · intro i _ hne
            rw [(haug_get i).2 k, ite_eq_right hne.symm, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hv_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨aug[i.1]'(by rw [haug_len]; exact i.isLt),
        List.getElem_mem (by rw [haug_len]; exact i.isLt), rfl⟩
    rw [← hspan_aug] at hv_span
    have hv_range : v ∈ Submodule.span K (Set.range fun i : Fin pivs.length =>
        listToVec (C + rows.length) pivs[i].2) := by
      convert hv_span using 2
      ext x
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨pivs[i].2, ⟨pivs[i].1, pivs[i].2, List.getElem_mem i.isLt, rfl⟩, rfl⟩
      · rintro ⟨r, ⟨c, p, hcp, rfl⟩, rfl⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hcp
        exact ⟨⟨i, hi⟩, by simp [heq]⟩
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv_range
    have hα_lt : ∀ i : Fin pivs.length, pivs[i].1 < C → α i = 0 := by
      intro i hiC
      have hi_mem : (pivs[i].1, pivs[i].2) ∈ pivs := List.getElem_mem i.isLt
      obtain ⟨hci_lt, _, hci_1, _, _⟩ := hrref _ _ hi_mem
      have hv_coord := congrFun hα ⟨pivs[i].1, hci_lt⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv_coord
      have hv0 : v ⟨pivs[i].1, hci_lt⟩ = 0 := dite_eq_left hiC
      have hsum : ∑ j : Fin pivs.length, α j * listToVec (C + rows.length) pivs[j].2 ⟨pivs[i].1, hci_lt⟩ = α i := by
        rw [Finset.sum_eq_single i]
        · change α i * pivs[i].2.getD pivs[i].1 0 = α i
          rw [hci_1, mul_one]
        · intro j _ hji
          have hj_mem : (pivs[j].1, pivs[j].2) ∈ pivs := List.getElem_mem j.isLt
          have hne : pivs[i].1 ≠ pivs[j].1 := by
            have hnodup : (pivs.map Prod.fst).Nodup := hpw.nodup
            intro heq
            apply hji
            have heq' : (pivs.map Prod.fst)[j.1]'(by simp) =
                (pivs.map Prod.fst)[i.1]'(by simp) := by simpa using heq.symm
            exact Fin.ext (hnodup.getElem_inj_iff.mp heq')
          have h0 := (hrref _ _ hj_mem).2.2.2.2 _ _ hi_mem hne
          change α j * pivs[j].2.getD pivs[i].1 0 = 0
          rw [h0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hsum, hv0] at hv_coord
      exact hv_coord
    have hcoeffs_eq : coeffs = ∑ i : Fin pivs.length,
        if C ≤ pivs[i].1 then α i • listToVec rows.length (pivs[i].2.drop C) else 0 := by
      ext k
      have hk := congrFun hα ⟨C + k.1, by omega⟩
      have hvk : v ⟨C + k.1, by omega⟩ = coeffs k := by
        simp [v, show ¬ C + k.1 < C by omega]
      rw [hvk] at hk
      rw [← hk]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiC : C ≤ pivs[i].1
      · rw [ite_eq_left hiC]
        simp [listToVec, List.getD_eq_getElem?_getD, List.getElem?_drop]
      · rw [ite_eq_right hiC, hα_lt i (Nat.lt_of_not_ge hiC), zero_mul, Pi.zero_apply]
    rw [← Submodule.mem_span_set, hcoeffs_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hiC : C ≤ pivs[i].1
    · rw [ite_eq_left hiC]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨pivs[i].2.drop C, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, hbasis_eq, List.mem_map]
      exact ⟨pivs[i], List.mem_filter.mpr ⟨List.getElem_mem i.isLt, decide_eq_true hiC⟩, rfl⟩
    · rw [ite_eq_right hiC]
      exact Submodule.zero_mem _

end LeftNullspaceCorrectness

section ParametricGaussComputable

variable {α F : Type*} [Primcodable α] [Primcodable F] (cf : CompFieldOps α F)

private lemma computable_normRowOps :
    Computable (fun t : α × ℕ × List F => normRowOps (cf.ops t.1) t.2.1 t.2.2) := by
  let Q := (α × ℕ × List F) × ℕ
  have ha : Computable (fun q : Q => q.1.1) :=
    (Computable.fst : Computable (fun t : α × ℕ × List F => t.1)).comp Computable.fst
  have hr : Computable (fun q : Q => q.1.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × List F => p.2)).comp
      ((Computable.snd : Computable (fun t : α × ℕ × List F => t.2)).comp Computable.fst)
  have hi : Computable (fun q : Q => q.2) := Computable.snd
  have hget : Computable (fun q : Q => q.1.2.2.getD q.2 (cf.ops q.1.1).zero) :=
    computable_list_getD hr hi (cf.computable_zero.comp ha)
  have hrng : Computable (fun t : α × ℕ × List F => List.range t.2.1) :=
    computable_list_range.comp
      ((Computable.fst : Computable (fun p : ℕ × List F => p.1)).comp Computable.snd)
  exact (computable_list_map _ hrng hget).of_eq fun _ => rfl

private lemma computable_scaleRowOps :
    Computable (fun t : α × F × List F => scaleRowOps (cf.ops t.1) t.2.1 t.2.2) := by
  let Q := (α × F × List F) × F
  have ha : Computable (fun q : Q => q.1.1) :=
    (Computable.fst : Computable (fun t : α × F × List F => t.1)).comp Computable.fst
  have hc : Computable (fun q : Q => q.1.2.1) :=
    (Computable.fst : Computable (fun p : F × List F => p.1)).comp
      ((Computable.snd : Computable (fun t : α × F × List F => t.2)).comp Computable.fst)
  have hx : Computable (fun q : Q => q.2) := Computable.snd
  have hmul := cf.computable_mul.comp (Computable.pair ha (Computable.pair hc hx))
  have hr : Computable (fun t : α × F × List F => t.2.2) :=
    (Computable.snd : Computable (fun p : F × List F => p.2)).comp Computable.snd
  exact (computable_list_map _ hr hmul).of_eq fun _ => rfl

private lemma computable_subScaledRowOps :
    Computable (fun t : α × List F × F × List F =>
      subScaledRowOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  let T := α × List F × F × List F
  let Q := T × F × F
  have ha : Computable (fun q : Q => q.1.1) :=
    (Computable.fst : Computable (fun t : T => t.1)).comp Computable.fst
  have hc : Computable (fun q : Q => q.1.2.2.1) :=
    (Computable.fst : Computable (fun p : F × List F => p.1)).comp
      ((Computable.snd : Computable (fun p : List F × F × List F => p.2)).comp
        ((Computable.snd : Computable (fun t : T => t.2)).comp Computable.fst))
  have h1 : Computable (fun q : Q => q.2.1) :=
    (Computable.fst : Computable (fun p : F × F => p.1)).comp Computable.snd
  have h2 : Computable (fun q : Q => q.2.2) :=
    (Computable.snd : Computable (fun p : F × F => p.2)).comp Computable.snd
  have hmul := cf.computable_mul.comp (Computable.pair ha (Computable.pair hc h2))
  have hsub := cf.computable_sub.comp (Computable.pair ha (Computable.pair h1 hmul))
  have hr1 : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun p : List F × F × List F => p.1)).comp Computable.snd
  have hr2 : Computable (fun t : T => t.2.2.2) :=
    (Computable.snd : Computable (fun p : F × List F => p.2)).comp
      ((Computable.snd : Computable (fun p : List F × F × List F => p.2)).comp Computable.snd)
  exact (computable_list_zipWith _ hr1 hr2 hsub).of_eq fun _ => rfl

private lemma computable_splitFirstPivotStepOps :
    Computable (fun p : (α × ℕ × List (List F)) × List F ×
        (List (List F) × Option (List F × List (List F))) =>
      splitFirstPivotStepOps (cf.ops p.1.1) p.1.2.1 p.2.1 p.2.2) := by
  let P := (α × ℕ × List (List F)) × List F × (List (List F) × Option (List F × List (List F)))
  have ha : Computable (fun p : P => p.1.1) :=
    (Computable.fst : Computable (fun t : α × ℕ × List (List F) => t.1)).comp Computable.fst
  have hcol : Computable (fun p : P => p.1.2.1) :=
    (Computable.fst : Computable (fun q : ℕ × List (List F) => q.1)).comp
      ((Computable.snd : Computable (fun t : α × ℕ × List (List F) => t.2)).comp Computable.fst)
  have hr : Computable (fun p : P => p.2.1) :=
    (Computable.fst : Computable (fun q : List F × _ => q.1)).comp Computable.snd
  have hst1 : Computable (fun p : P => p.2.2.1) :=
    (Computable.fst : Computable (fun q : List (List F) × _ => q.1)).comp
      ((Computable.snd : Computable (fun q : List F × _ => q.2)).comp Computable.snd)
  have hst2 : Computable (fun p : P => p.2.2.2) :=
    (Computable.snd : Computable (fun q : List (List F) × _ => q.2)).comp
      ((Computable.snd : Computable (fun q : List F × _ => q.2)).comp Computable.snd)
  have hget := computable_list_getD hr hcol (cf.computable_zero.comp ha)
  have heqz := cf.computable_eqZero.comp (Computable.pair ha hget)
  have hsome_case : Computable₂ (fun (p : P) (pr : List F × List (List F)) =>
      some (pr.1, p.2.1 :: pr.2)) :=
    (Computable.option_some.comp (Computable.pair
      ((Computable.fst : Computable (fun r : List F × List (List F) => r.1)).comp Computable.snd)
      (Computable.list_cons.comp (hr.comp Computable.fst)
        ((Computable.snd : Computable (fun r : List F × List (List F) => r.2)).comp Computable.snd)))).to₂
  have hmap := Computable.option_casesOn hst2 (Computable.const (none : Option (List F × List (List F)))) hsome_case
  have hopt := Computable.cond heqz hmap (Computable.option_some.comp (Computable.pair hr hst1))
  refine (Computable.pair (Computable.list_cons.comp hr hst1) hopt).of_eq fun p => ?_
  dsimp only [splitFirstPivotStepOps]
  cases h : (cf.ops p.1.1).eqZero (p.2.1.getD p.1.2.1 (cf.ops p.1.1).zero) <;>
    simp only [Bool.cond_true, Bool.cond_false]
  · simp
  · cases p.2.2.2 <;> simp

private lemma computable_splitFirstPivotOps :
    Computable (fun t : α × ℕ × List (List F) =>
      splitFirstPivotOps (cf.ops t.1) t.2.1 t.2.2) := by
  have hrows : Computable (fun t : α × ℕ × List (List F) => t.2.2) :=
    (Computable.snd : Computable (fun q : ℕ × List (List F) => q.2)).comp Computable.snd
  have hfold := computable_list_foldr
    (fun p : (α × ℕ × List (List F)) × List F ×
        (List (List F) × Option (List F × List (List F))) =>
      splitFirstPivotStepOps (cf.ops p.1.1) p.1.2.1 p.2.1 p.2.2)
    hrows (Computable.const (([] : List (List F)), (none : Option (List F × List (List F)))))
    (computable_splitFirstPivotStepOps cf)
  exact Computable.snd.comp hfold

private def gaussPivotRowOps {F : Type*} (ops : FieldOps F) (col : ℕ) (p : List F) : List F :=
  scaleRowOps ops (ops.inv (p.getD col ops.zero)) p

private def gaussPivotElimOps {F : Type*} (ops : FieldOps F) (col : ℕ) (p' : List F)
    (q : ℕ × List F) : ℕ × List F :=
  (q.1, subScaledRowOps ops q.2 (q.2.getD col ops.zero) p')

private def gaussRemElimOps {F : Type*} (ops : FieldOps F) (col : ℕ) (p' r : List F) : List F :=
  subScaledRowOps ops r (r.getD col ops.zero) p'

private lemma computable_gaussPivotRowOps :
    Computable (fun t : α × ℕ × List F => gaussPivotRowOps (cf.ops t.1) t.2.1 t.2.2) := by
  let T := α × ℕ × List F
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hcol : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun q : ℕ × List F => q.1)).comp Computable.snd
  have hp : Computable (fun t : T => t.2.2) :=
    (Computable.snd : Computable (fun q : ℕ × List F => q.2)).comp Computable.snd
  have hget := computable_list_getD hp hcol (cf.computable_zero.comp ha)
  have hinv := cf.computable_inv.comp (Computable.pair ha hget)
  exact ((computable_scaleRowOps cf).comp (Computable.pair ha (Computable.pair hinv hp))).of_eq
    fun _ => rfl

private lemma computable_gaussPivotElimOps :
    Computable (fun u : (α × ℕ × List F) × (ℕ × List F) =>
      gaussPivotElimOps (cf.ops u.1.1) u.1.2.1 u.1.2.2 u.2) := by
  let U := (α × ℕ × List F) × (ℕ × List F)
  have ha : Computable (fun u : U => u.1.1) :=
    (Computable.fst : Computable (fun t : α × ℕ × List F => t.1)).comp Computable.fst
  have hcol : Computable (fun u : U => u.1.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × List F => p.1)).comp
      ((Computable.snd : Computable (fun t : α × ℕ × List F => t.2)).comp Computable.fst)
  have hp' : Computable (fun u : U => u.1.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × List F => p.2)).comp
      ((Computable.snd : Computable (fun t : α × ℕ × List F => t.2)).comp Computable.fst)
  have hq1 : Computable (fun u : U => u.2.1) :=
    (Computable.fst : Computable (fun q : ℕ × List F => q.1)).comp Computable.snd
  have hq2 : Computable (fun u : U => u.2.2) :=
    (Computable.snd : Computable (fun q : ℕ × List F => q.2)).comp Computable.snd
  have hc := computable_list_getD hq2 hcol (cf.computable_zero.comp ha)
  have hsub := (computable_subScaledRowOps cf).comp
    (Computable.pair ha (Computable.pair hq2 (Computable.pair hc hp')))
  exact (Computable.pair hq1 hsub).of_eq fun _ => rfl

private lemma computable_gaussRemElimOps :
    Computable (fun u : (α × ℕ × List F) × List F =>
      gaussRemElimOps (cf.ops u.1.1) u.1.2.1 u.1.2.2 u.2) := by
  let U := (α × ℕ × List F) × List F
  have ha : Computable (fun u : U => u.1.1) :=
    (Computable.fst : Computable (fun t : α × ℕ × List F => t.1)).comp Computable.fst
  have hcol : Computable (fun u : U => u.1.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × List F => p.1)).comp
      ((Computable.snd : Computable (fun t : α × ℕ × List F => t.2)).comp Computable.fst)
  have hp' : Computable (fun u : U => u.1.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × List F => p.2)).comp
      ((Computable.snd : Computable (fun t : α × ℕ × List F => t.2)).comp Computable.fst)
  have hr : Computable (fun u : U => u.2) := Computable.snd
  have hc := computable_list_getD hr hcol (cf.computable_zero.comp ha)
  exact ((computable_subScaledRowOps cf).comp
    (Computable.pair ha (Computable.pair hr (Computable.pair hc hp')))).of_eq fun _ => rfl

private lemma computable_gaussMapPivsOps :
    Computable (fun u : (α × ℕ × List F) × List (ℕ × List F) =>
      u.2.map (gaussPivotElimOps (cf.ops u.1.1) u.1.2.1 u.1.2.2)) :=
  (computable_list_map _
    (Computable.snd : Computable (fun u : (α × ℕ × List F) × List (ℕ × List F) => u.2))
    ((computable_gaussPivotElimOps cf).comp
      (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))).of_eq
    fun _ => rfl

private lemma computable_gaussMapRemOps :
    Computable (fun u : (α × ℕ × List F) × List F × List (List F) =>
      u.2.2.map (gaussRemElimOps (cf.ops u.1.1) u.1.2.1 u.1.2.2)) :=
  (computable_list_map _
    ((Computable.snd : Computable (fun p : List F × List (List F) => p.2)).comp Computable.snd)
    ((computable_gaussRemElimOps cf).comp
      (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))).of_eq
    fun _ => rfl

private def gaussStepSomeOps {F : Type*} (ops : FieldOps F) (col : ℕ)
    (st : List (ℕ × List F) × List (List F)) (pr : List F × List (List F)) :
    List (ℕ × List F) × List (List F) :=
  let p' := gaussPivotRowOps ops col pr.1
  (st.1.map (gaussPivotElimOps ops col p') ++ [(col, p')],
   pr.2.map (gaussRemElimOps ops col p'))

private lemma computable_gaussStepSomeOps :
    Computable (fun p : (α × ℕ × List (ℕ × List F) × List (List F)) × (List F × List (List F)) =>
      gaussStepSomeOps (cf.ops p.1.1) p.1.2.1 p.1.2.2 p.2) := by
  let P := (α × ℕ × List (ℕ × List F) × List (List F)) × (List F × List (List F))
  have ha : Computable (fun p : P => p.1.1) :=
    (Computable.fst : Computable (fun t : α × ℕ × (List (ℕ × List F) × List (List F)) => t.1)).comp Computable.fst
  have hcol : Computable (fun p : P => p.1.2.1) :=
    (Computable.fst : Computable (fun q : ℕ × (List (ℕ × List F) × List (List F)) => q.1)).comp
      ((Computable.snd : Computable (fun t : α × ℕ × (List (ℕ × List F) × List (List F)) => t.2)).comp Computable.fst)
  have hpivs : Computable (fun p : P => p.1.2.2.1) :=
    (Computable.fst : Computable (fun q : List (ℕ × List F) × List (List F) => q.1)).comp
      ((Computable.snd : Computable (fun q : ℕ × (List (ℕ × List F) × List (List F)) => q.2)).comp
        ((Computable.snd : Computable (fun t : α × ℕ × (List (ℕ × List F) × List (List F)) => t.2)).comp Computable.fst))
  have hp1 : Computable (fun p : P => p.2.1) :=
    (Computable.fst : Computable (fun q : List F × List (List F) => q.1)).comp Computable.snd
  have hp' := (computable_gaussPivotRowOps cf).comp (Computable.pair ha (Computable.pair hcol hp1))
  have hctx := Computable.pair ha (Computable.pair hcol hp')
  have hmapPivs := (computable_gaussMapPivsOps cf).comp (Computable.pair hctx hpivs)
  have hmapRem := (computable_gaussMapRemOps cf).comp (Computable.pair hctx Computable.snd)
  have hpivs' := Computable.list_append.comp hmapPivs
    (Computable.list_cons.comp (Computable.pair hcol hp') (Computable.const ([] : List (ℕ × List F))))
  exact (Computable.pair hpivs' hmapRem).of_eq fun _ => rfl

private lemma computable_gaussStepOps :
    Computable (fun t : α × ℕ × List (ℕ × List F) × List (List F) =>
      gaussStepOps (cf.ops t.1) t.2.1 t.2.2) := by
  let T := α × ℕ × List (ℕ × List F) × List (List F)
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hcol : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun q : ℕ × (List (ℕ × List F) × List (List F)) => q.1)).comp Computable.snd
  have hst : Computable (fun t : T => t.2.2) :=
    (Computable.snd : Computable (fun q : ℕ × (List (ℕ × List F) × List (List F)) => q.2)).comp Computable.snd
  have hrem : Computable (fun t : T => t.2.2.2) :=
    (Computable.snd : Computable (fun q : List (ℕ × List F) × List (List F) => q.2)).comp hst
  have hsplit := (computable_splitFirstPivotOps cf).comp
    (Computable.pair ha (Computable.pair hcol hrem))
  refine (Computable.option_casesOn hsplit hst (computable_gaussStepSomeOps cf).to₂).of_eq fun t => ?_
  dsimp only [gaussStepOps, gaussStepSomeOps, gaussPivotRowOps, gaussPivotElimOps, gaussRemElimOps]
  cases splitFirstPivotOps (cf.ops t.1) t.2.1 t.2.2.2 <;> rfl

private def gaussInitOps {F : Type*} (ops : FieldOps F) (n : ℕ) (rows : List (List F)) :
    List (ℕ × List F) × List (List F) :=
  ([], rows.map (normRowOps ops n))

private lemma computable_gaussInitOps :
    Computable (fun t : α × ℕ × List (List F) =>
      gaussInitOps (cf.ops t.1) t.2.1 t.2.2) := by
  have ha : Computable (fun t : α × ℕ × List (List F) => t.1) := Computable.fst
  have hn : Computable (fun t : α × ℕ × List (List F) => t.2.1) :=
    (Computable.fst : Computable (fun q : ℕ × List (List F) => q.1)).comp Computable.snd
  have hrows : Computable (fun t : α × ℕ × List (List F) => t.2.2) :=
    (Computable.snd : Computable (fun q : ℕ × List (List F) => q.2)).comp Computable.snd
  have hnorm := computable_list_map _ hrows
    ((computable_normRowOps cf).comp
      (Computable.pair (ha.comp Computable.fst)
        (Computable.pair (hn.comp Computable.fst) Computable.snd)))
  refine (Computable.pair (Computable.const ([] : List (ℕ × List F))) hnorm).of_eq fun t => ?_
  simp only [gaussInitOps]

theorem computable_gaussReduceWithPivotsOps :
    Computable (fun t : α × ℕ × List (List F) =>
      gaussReduceWithPivotsOps (cf.ops t.1) t.2.1 t.2.2) := by
  have hn : Computable (fun t : α × ℕ × List (List F) => t.2.1) :=
    (Computable.fst : Computable (fun q : ℕ × List (List F) => q.1)).comp Computable.snd
  have hq_a : Computable (fun q : (α × ℕ × List (List F)) × (List (ℕ × List F) × List (List F)) × ℕ => q.1.1) :=
    (Computable.fst : Computable (fun t : α × ℕ × List (List F) => t.1)).comp Computable.fst
  have hq_col : Computable (fun q : (α × ℕ × List (List F)) × (List (ℕ × List F) × List (List F)) × ℕ => q.2.2) :=
    (Computable.snd : Computable (fun p : (List (ℕ × List F) × List (List F)) × ℕ => p.2)).comp Computable.snd
  have hq_st : Computable (fun q : (α × ℕ × List (List F)) × (List (ℕ × List F) × List (List F)) × ℕ => q.2.1) :=
    (Computable.fst : Computable (fun p : (List (ℕ × List F) × List (List F)) × ℕ => p.1)).comp Computable.snd
  have hstep := (computable_gaussStepOps cf).comp (Computable.pair hq_a (Computable.pair hq_col hq_st))
  have hfold := computable_list_foldl _
    (computable_list_range.comp hn) (computable_gaussInitOps cf) hstep
  refine (Computable.fst.comp hfold).of_eq fun t => ?_
  simp only [gaussReduceWithPivotsOps, gaussInitOps]

theorem computable_gaussReduceOps :
    Computable (fun t : α × ℕ × List (List F) =>
      gaussReduceOps (cf.ops t.1) t.2.1 t.2.2) :=
  (computable_list_map
    (fun q : (α × ℕ × List (List F)) × (ℕ × List F) => q.2.2)
    (computable_gaussReduceWithPivotsOps cf)
    ((Computable.snd : Computable (fun p : ℕ × List F => p.2)).comp Computable.snd)).of_eq
    fun _ => rfl

theorem computable_inSpanOps :
    Computable (fun t : α × ℕ × List (List F) × List F =>
      inSpanOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  let T := α × ℕ × List (List F) × List F
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hn : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × List (List F) × List F => p.1)).comp Computable.snd
  have hrows : Computable (fun t : T => t.2.2.1) :=
    (Computable.fst : Computable (fun p : List (List F) × List F => p.1)).comp
      ((Computable.snd : Computable (fun p : ℕ × List (List F) × List F => p.2)).comp Computable.snd)
  have hv : Computable (fun t : T => t.2.2.2) :=
    (Computable.snd : Computable (fun p : List (List F) × List F => p.2)).comp
      ((Computable.snd : Computable (fun p : ℕ × List (List F) × List F => p.2)).comp Computable.snd)
  have hpivs := (computable_gaussReduceWithPivotsOps cf).comp
    (Computable.pair ha (Computable.pair hn hrows))
  have hinit := (computable_normRowOps cf).comp
    (Computable.pair ha (Computable.pair hn hv))
  let Q := T × List F × (ℕ × List F)
  have hqa : Computable (fun q : Q => q.1.1) := ha.comp Computable.fst
  have hqw : Computable (fun q : Q => q.2.1) :=
    (Computable.fst : Computable (fun p : List F × (ℕ × List F) => p.1)).comp Computable.snd
  have hqc1 : Computable (fun q : Q => q.2.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × List F => p.1)).comp
      ((Computable.snd : Computable (fun p : List F × (ℕ × List F) => p.2)).comp Computable.snd)
  have hqc2 : Computable (fun q : Q => q.2.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × List F => p.2)).comp
      ((Computable.snd : Computable (fun p : List F × (ℕ × List F) => p.2)).comp Computable.snd)
  have hcoeff := computable_list_getD hqw hqc1 (cf.computable_zero.comp hqa)
  have hstep := (computable_subScaledRowOps cf).comp
    (Computable.pair hqa (Computable.pair hqw (Computable.pair hcoeff hqc2)))
  have hfold := computable_list_foldl
    (fun q : Q => subScaledRowOps (cf.ops q.1.1) q.2.1 (q.2.1.getD q.2.2.1 (cf.ops q.1.1).zero) q.2.2.2)
    hpivs hinit hstep
  exact (computable_list_all _ hfold
    (cf.computable_eqZero.comp (Computable.pair (ha.comp Computable.fst) Computable.snd))).of_eq
    fun _ => rfl

private lemma computable_oneHotOps :
    Computable (fun t : α × ℕ × ℕ => oneHotOps (cf.ops t.1) t.2.1 t.2.2) := by
  let T := α × ℕ × ℕ
  let Q := T × ℕ
  have ha : Computable (fun q : Q => q.1.1) :=
    (Computable.fst : Computable (fun t : T => t.1)).comp Computable.fst
  have hi : Computable (fun q : Q => q.1.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × ℕ => p.2)).comp
      ((Computable.snd : Computable (fun t : T => t.2)).comp Computable.fst)
  have hj : Computable (fun q : Q => q.2) := Computable.snd
  have heq := Primrec.eq.decide.to_comp.comp hj hi
  have hite := computable_ite heq (cf.computable_one.comp ha) (cf.computable_zero.comp ha)
  have hrng : Computable (fun t : T => List.range t.2.1) :=
    computable_list_range.comp
      ((Computable.fst : Computable (fun p : ℕ × ℕ => p.1)).comp Computable.snd)
  refine (computable_list_map _ hrng hite).of_eq fun t => ?_
  dsimp only [oneHotOps]
  congr 1
  funext j
  by_cases h : j = t.2.2 <;> simp [h]

private lemma computable_augIdentMatOps :
    Computable (fun t : α × ℕ × List (List F) => augIdentMatOps (cf.ops t.1) t.2.1 t.2.2) := by
  let T := α × ℕ × List (List F)
  let Q := T × ℕ
  have ha : Computable (fun q : Q => q.1.1) :=
    (Computable.fst : Computable (fun t : T => t.1)).comp Computable.fst
  have hC : Computable (fun q : Q => q.1.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × List (List F) => p.1)).comp
      ((Computable.snd : Computable (fun t : T => t.2)).comp Computable.fst)
  have hrows : Computable (fun q : Q => q.1.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × List (List F) => p.2)).comp
      ((Computable.snd : Computable (fun t : T => t.2)).comp Computable.fst)
  have hi : Computable (fun q : Q => q.2) := Computable.snd
  have hrow := computable_list_getD hrows hi (Computable.const ([] : List F))
  have hleft := (computable_normRowOps cf).comp (Computable.pair ha (Computable.pair hC hrow))
  have hright := (computable_oneHotOps cf).comp
    (Computable.pair ha (Computable.pair (Computable.list_length.comp hrows) hi))
  have hrng := computable_list_range.comp
    (Computable.list_length.comp
      ((Computable.snd : Computable (fun p : ℕ × List (List F) => p.2)).comp
        (Computable.snd : Computable (fun t : T => t.2))))
  exact (computable_list_map _ hrng (Computable.list_append.comp hleft hright)).of_eq fun _ => rfl

theorem computable_leftNullspaceBasisOps :
    Computable (fun t : α × ℕ × List (List F) =>
      leftNullspaceBasisOps (cf.ops t.1) t.2.1 t.2.2) := by
  let T := α × ℕ × List (List F)
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hC : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × List (List F) => p.1)).comp Computable.snd
  have hrows : Computable (fun t : T => t.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × List (List F) => p.2)).comp Computable.snd
  have hC_add := Primrec.nat_add.to_comp.comp hC (Computable.list_length.comp hrows)
  have hpivs := (computable_gaussReduceWithPivotsOps cf).comp
    (Computable.pair ha (Computable.pair hC_add (computable_augIdentMatOps cf)))
  have hfilt := computable_list_filter
    (fun q : T × (ℕ × List F) => decide (q.1.2.1 ≤ q.2.1))
    hpivs
    (Primrec.nat_le.decide.to_comp.comp
      (hC.comp Computable.fst)
      ((Computable.fst : Computable (fun p : ℕ × List F => p.1)).comp Computable.snd))
  have hdrop := computable_list_drop
    (hC.comp Computable.fst)
    ((Computable.snd : Computable (fun p : ℕ × List F => p.2)).comp Computable.snd)
  exact (computable_list_map _ hfilt hdrop).of_eq fun _ => rfl

end ParametricGaussComputable

end ParametricGauss

/-! ### 4. Uniform Homogeneous Linear-Algebra Engine -/

section HomogEngineDefs

def mapRawPoly {F K : Type*} (φ : F → K) (p : RawPoly ℕ F) : RawPoly ℕ K :=
  p.map fun t => (t.1, φ t.2)

def wordsOfLen (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (List.range m).flatMap fun a => (wordsOfLen m n).map (a :: ·)

def polySynDeg {F : Type*} (p : RawPoly ℕ F) : ℕ :=
  match p with
  | [] => 0
  | t :: _ => t.1.length

def rawPolyToWordVecOps {F : Type*} (ops : FieldOps F) (m n : ℕ) (p : RawPoly ℕ F) : List F :=
  (wordsOfLen m n).map fun u =>
    (p.filter fun t => decide (t.1 = u)).foldl (fun acc t => ops.add acc t.2) ops.zero

def isPosNonzeroHomogOps {F : Type*} (ops : FieldOps F) (m : ℕ) (p : RawPoly ℕ F) : Bool :=
  let d := polySynDeg p
  decide (1 ≤ d) && !((rawPolyToWordVecOps ops m d p).all ops.eqZero)

def normHomogGensOps {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F) :
    List (RawPoly ℕ F × ℕ) :=
  (Y.filter (isPosNonzeroHomogOps ops m)).map fun p => (p, polySynDeg p)

def wordsOfWeightStep (ws : List ℕ) (k : ℕ) (prev : List (List (List ℕ))) :
    List (List (List ℕ)) :=
  let next := (List.range ws.length).flatMap fun i =>
    let wi := ws.getD i 0
    if decide (1 ≤ wi) && decide (wi ≤ k + 1) then
      (prev.getD (k + 1 - wi) []).map (i :: ·)
    else []
  prev ++ [next]

def wordsOfWeightTable (ws : List ℕ) : ℕ → List (List (List ℕ))
  | 0 => [[[]]]
  | k + 1 => wordsOfWeightStep ws k (wordsOfWeightTable ws k)

def wordsOfWeight (ws : List ℕ) (n : ℕ) : List (List ℕ) :=
  (wordsOfWeightTable ws n).getD n []

def rawPolyOneOps {F : Type*} (ops : FieldOps F) : RawPoly ℕ F :=
  [([], ops.one)]

def rawPolyMulOps {F : Type*} (ops : FieldOps F) (p q : RawPoly ℕ F) : RawPoly ℕ F :=
  p.flatMap fun t1 => q.map fun t2 => (t1.1 ++ t2.1, ops.mul t1.2 t2.2)

def evalWordProdOps {F : Type*} (ops : FieldOps F) (G : List (RawPoly ℕ F × ℕ))
    (u : List ℕ) : RawPoly ℕ F :=
  u.foldr (fun i acc => rawPolyMulOps ops (G.getD i ([], 0)).1 acc) (rawPolyOneOps ops)

def evalWordMatGensOps {F : Type*} (ops : FieldOps F) (m : ℕ)
    (G : List (RawPoly ℕ F × ℕ)) (n : ℕ) : List (List F) :=
  let ws := G.map Prod.snd
  (wordsOfWeight ws n).map fun u => rawPolyToWordVecOps ops m n (evalWordProdOps ops G u)

def evalWordMatOps {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F) (n : ℕ) :
    List (List F) :=
  evalWordMatGensOps ops m (normHomogGensOps ops m Y) n

def compHilbertCoeffOps {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F) (n : ℕ) : ℕ :=
  (gaussReduceOps ops (m ^ n) (evalWordMatOps ops m Y n)).length

def compKerBasisOps {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F) (n : ℕ) :
    List (List F) :=
  leftNullspaceBasisOps ops (m ^ n) (evalWordMatOps ops m Y n)

end HomogEngineDefs

section HomogEngineMap

variable {F K : Type*} [Field K] [DecidableEq K] {ops : FieldOps F} {φ : F → K}

omit [Field K] [DecidableEq K] in
private lemma polySynDeg_mapRawPoly (φ : F → K) (p : RawPoly ℕ F) :
    polySynDeg (mapRawPoly φ p) = polySynDeg p := by
  cases p with
  | nil => rfl
  | cons _ _ => rfl

private lemma rawPolyToWordVecOps_map (hφ : FieldOpsHom ops φ) (m n : ℕ) (p : RawPoly ℕ F) :
    (rawPolyToWordVecOps ops m n p).map φ =
      rawPolyToWordVecOps (effectiveFieldOps K) m n (mapRawPoly φ p) := by
  simp only [rawPolyToWordVecOps, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp_apply, mapRawPoly, List.filter_map, effectiveFieldOps]
  have hfold : ∀ (l : RawPoly ℕ F) (acc : F),
      φ (l.foldl (fun a t => ops.add a t.2) acc) =
        (l.map fun t => (t.1, φ t.2)).foldl (fun a t => a + t.2) (φ acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons t l ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, hφ.map_add]
  rw [hfold _ ops.zero, hφ.map_zero]
  congr 1

private lemma isPosNonzeroHomogOps_map (hφ : FieldOpsHom ops φ) (m : ℕ) (p : RawPoly ℕ F) :
    isPosNonzeroHomogOps (effectiveFieldOps K) m (mapRawPoly φ p) =
      isPosNonzeroHomogOps ops m p := by
  simp only [isPosNonzeroHomogOps, polySynDeg_mapRawPoly]
  rw [← rawPolyToWordVecOps_map hφ m (polySynDeg p) p, List.all_map]
  congr 2
  congr 1
  funext a
  simp only [Function.comp_apply, effectiveFieldOps]
  cases h : ops.eqZero a
  · simp [mt (hφ.eqZero_iff a).mpr (by simp [h])]
  · simp [(hφ.eqZero_iff a).mp h]

lemma normHomogGensOps_map (hφ : FieldOpsHom ops φ) (m : ℕ) (Y : RawPolyList ℕ F) :
    (normHomogGensOps ops m Y).map (fun q => (mapRawPoly φ q.1, q.2)) =
      normHomogGensOps (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) := by
  simp only [normHomogGensOps, List.filter_map]
  have hfilt : Y.filter (isPosNonzeroHomogOps (effectiveFieldOps K) m ∘ mapRawPoly φ) =
      Y.filter (isPosNonzeroHomogOps ops m) := by
    congr 1
    funext p
    exact isPosNonzeroHomogOps_map hφ m p
  rw [hfilt, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp [polySynDeg_mapRawPoly]

private lemma rawPolyMulOps_map (hφ : FieldOpsHom ops φ) (p q : RawPoly ℕ F) :
    mapRawPoly φ (rawPolyMulOps ops p q) =
      rawPolyMulOps (effectiveFieldOps K) (mapRawPoly φ p) (mapRawPoly φ q) := by
  simp only [mapRawPoly, rawPolyMulOps, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  funext t1
  refine List.map_congr_left fun t2 _ => ?_
  simp [effectiveFieldOps, hφ.map_mul]

private lemma evalWordProdOps_map (hφ : FieldOpsHom ops φ) (G : List (RawPoly ℕ F × ℕ))
    (u : List ℕ) :
    mapRawPoly φ (evalWordProdOps ops G u) =
      evalWordProdOps (effectiveFieldOps K) (G.map fun q => (mapRawPoly φ q.1, q.2)) u := by
  induction u with
  | nil =>
    simp [evalWordProdOps, rawPolyOneOps, mapRawPoly, effectiveFieldOps, hφ.map_one]
  | cons i u ih =>
    simp only [evalWordProdOps, List.foldr_cons] at ih ⊢
    rw [rawPolyMulOps_map hφ, ih]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases G[i]? with
    | none => simp [mapRawPoly]
    | some q => rfl

lemma evalWordMatGensOps_map (hφ : FieldOpsHom ops φ) (m : ℕ) (G : List (RawPoly ℕ F × ℕ)) (n : ℕ) :
    (evalWordMatGensOps ops m G n).map (List.map φ) =
      evalWordMatGensOps (effectiveFieldOps K) m (G.map fun q => (mapRawPoly φ q.1, q.2)) n := by
  simp only [evalWordMatGensOps]
  have hws : (G.map fun q => (mapRawPoly φ q.1, q.2)).map Prod.snd = G.map Prod.snd := by
    simp [List.map_map]
  rw [hws, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp_apply]
  rw [rawPolyToWordVecOps_map hφ, evalWordProdOps_map hφ]

lemma evalWordMatOps_map (hφ : FieldOpsHom ops φ) (m : ℕ) (Y : RawPolyList ℕ F) (n : ℕ) :
    (evalWordMatOps ops m Y n).map (List.map φ) =
      evalWordMatOps (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) n := by
  simp only [evalWordMatOps, evalWordMatGensOps_map hφ, normHomogGensOps_map hφ]

lemma compHilbertCoeffOps_map (hφ : FieldOpsHom ops φ) (m : ℕ) (Y : RawPolyList ℕ F) (n : ℕ) :
    compHilbertCoeffOps ops m Y n =
      compHilbertCoeffOps (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) n := by
  simp only [compHilbertCoeffOps]
  rw [← List.length_map (List.map φ), gaussReduceOps_map hφ, evalWordMatOps_map hφ]
  have hmap_id := (gaussReduceOps_map (effectiveFieldOpsHom K) (m ^ n)
    (evalWordMatOps (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) n)).symm
  have hid : (List.map id : List K → List K) = id := funext List.map_id
  simp only [hid, List.map_id] at hmap_id
  rw [hmap_id]

lemma compKerBasisOps_map (hφ : FieldOpsHom ops φ) (m : ℕ) (Y : RawPolyList ℕ F) (n : ℕ) :
    (compKerBasisOps ops m Y n).map (List.map φ) =
      compKerBasisOps (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) n := by
  simp only [compKerBasisOps, leftNullspaceBasisOps_map hφ, evalWordMatOps_map hφ]

end HomogEngineMap

section HomogEngineComputable

private def wordsOfLenStep (m : ℕ) (prev : List (List ℕ)) : List (List ℕ) :=
  (List.range m).flatMap fun a => prev.map (a :: ·)

private lemma computable_wordsOfLenStep :
    Computable (fun q : ℕ × List (List ℕ) => wordsOfLenStep q.1 q.2) := by
  have hm : Computable (fun q : ℕ × List (List ℕ) => q.1) := Computable.fst
  have hprev : Computable (fun q : (ℕ × List (List ℕ)) × ℕ => q.1.2) :=
    (Computable.snd : Computable (fun p : ℕ × List (List ℕ) => p.2)).comp Computable.fst
  have hcons := Computable.list_cons.comp
    ((Computable.snd : Computable (fun r : (ℕ × List (List ℕ)) × ℕ => r.2)).comp Computable.fst)
    (Computable.snd : Computable (fun s : ((ℕ × List (List ℕ)) × ℕ) × List ℕ => s.2))
  have hinner := computable_list_map _ hprev hcons
  exact (computable_list_flatMap _ (computable_list_range.comp hm) hinner).of_eq fun _ => rfl

lemma computable_wordsOfLen : Computable₂ wordsOfLen := by
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (acc : ℕ × List (List ℕ)) =>
      wordsOfLenStep p.1 acc.2) :=
    (computable_wordsOfLenStep.comp
      (Computable.pair
        ((Computable.fst : Computable (fun p : ℕ × ℕ => p.1)).comp Computable.fst)
        ((Computable.snd : Computable (fun acc : ℕ × List (List ℕ) => acc.2)).comp Computable.snd))).to₂
  have hrec := Computable.nat_rec Computable.snd (Computable.const ([[]] : List (List ℕ))) hstep
  refine hrec.of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih =>
    change wordsOfLenStep p.1 (Nat.rec [[]] (fun _ prev => wordsOfLenStep p.1 prev) k) =
      wordsOfLen p.1 (k + 1)
    rw [ih]
    rfl

lemma computable_polySynDeg {F : Type*} [Primcodable F] :
    Computable (polySynDeg : RawPoly ℕ F → ℕ) := by
  have hlens := computable_list_map
    (fun s : RawPoly ℕ F × (List ℕ × F) => s.2.1.length)
    (Computable.id : Computable (fun p : RawPoly ℕ F => p))
    (Computable.list_length.comp
      ((Computable.fst : Computable (fun t : List ℕ × F => t.1)).comp Computable.snd))
  have hfold := computable_list_foldr
    (fun q : RawPoly ℕ F × ℕ × ℕ => q.2.1)
    hlens (Computable.const 0)
    ((Computable.fst : Computable (fun s : ℕ × ℕ => s.1)).comp Computable.snd)
  refine hfold.of_eq fun p => ?_
  cases p <;> rfl

lemma computable_wordsOfWeightStep :
    Computable (fun t : (List ℕ × ℕ) × List (List (List ℕ)) =>
      wordsOfWeightStep t.1.1 t.1.2 t.2) := by
  let T := (List ℕ × ℕ) × List (List (List ℕ))
  have hws : Computable (fun t : T => t.1.1) :=
    (Computable.fst : Computable (fun p : List ℕ × ℕ => p.1)).comp Computable.fst
  have hk : Computable (fun t : T => t.1.2) :=
    (Computable.snd : Computable (fun p : List ℕ × ℕ => p.2)).comp Computable.fst
  have hprev : Computable (fun t : T => t.2) := Computable.snd
  let Q := T × ℕ
  have hwi : Computable (fun q : Q => q.1.1.1.getD q.2 0) :=
    computable_list_getD (hws.comp Computable.fst) Computable.snd (Computable.const 0)
  have hk1 : Computable (fun q : Q => q.1.1.2 + 1) := Computable.succ.comp (hk.comp Computable.fst)
  have hcond1 : Computable (fun q : Q => decide (1 ≤ q.1.1.1.getD q.2 0)) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.const 1) hwi
  have hcond2 : Computable (fun q : Q => decide (q.1.1.1.getD q.2 0 ≤ q.1.1.2 + 1)) :=
    Primrec.nat_le.decide.to_comp.comp hwi hk1
  have hcond := Primrec.and.to_comp.comp hcond1 hcond2
  have hidx := Primrec.nat_sub.to_comp.comp hk1 hwi
  have hlist := computable_list_getD (hprev.comp Computable.fst) hidx (Computable.const ([] : List (List ℕ)))
  have hmapped := computable_list_map _ hlist
    (Computable.list_cons.comp
      ((Computable.snd : Computable (fun q : Q => q.2)).comp Computable.fst)
      Computable.snd)
  have hbranch := Computable.cond hcond hmapped (Computable.const ([] : List (List ℕ)))
  have hnext := computable_list_flatMap _ (computable_list_range.comp (Computable.list_length.comp hws)) hbranch
  refine (Computable.list_append.comp hprev
    (Computable.list_cons.comp hnext (Computable.const ([] : List (List (List ℕ)))))).of_eq fun t => ?_
  dsimp only [wordsOfWeightStep]
  congr 1
  rw [List.cons_eq_cons]
  refine ⟨?_, rfl⟩
  congr 1
  funext i
  cases decide (1 ≤ t.1.1.getD i 0) && decide (t.1.1.getD i 0 ≤ t.1.2 + 1) <;> simp

lemma computable_wordsOfWeightTable : Computable₂ wordsOfWeightTable := by
  have hstep : Computable₂ (fun (p : List ℕ × ℕ) (acc : ℕ × List (List (List ℕ))) =>
      wordsOfWeightStep p.1 acc.1 acc.2) :=
    (computable_wordsOfWeightStep.comp
      (Computable.pair
        (Computable.pair
          ((Computable.fst : Computable (fun p : List ℕ × ℕ => p.1)).comp Computable.fst)
          ((Computable.fst : Computable (fun acc : ℕ × List (List (List ℕ)) => acc.1)).comp Computable.snd))
        ((Computable.snd : Computable (fun acc : ℕ × List (List (List ℕ)) => acc.2)).comp Computable.snd))).to₂
  have hrec := Computable.nat_rec Computable.snd
    (Computable.const ([[[]]] : List (List (List ℕ)))) hstep
  refine hrec.of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih =>
    change wordsOfWeightStep p.1 k (Nat.rec [[[]]] (fun k acc => wordsOfWeightStep p.1 k acc) k) =
      wordsOfWeightTable p.1 (k + 1)
    rw [ih]
    rfl

lemma computable_wordsOfWeight : Computable₂ wordsOfWeight :=
  (computable_list_getD computable_wordsOfWeightTable Computable.snd
    (Computable.const ([] : List (List ℕ)))).of_eq fun _ => rfl

variable {α F : Type*} [Primcodable α] [Primcodable F] (cf : CompFieldOps α F)

private def rawPolyWordCoeffOps {F : Type*} (ops : FieldOps F) (p : RawPoly ℕ F) (u : List ℕ) : F :=
  (p.filter fun t => decide (t.1 = u)).foldl (fun acc t => ops.add acc t.2) ops.zero

private lemma computable_list_nat_eq_bool :
    Computable (fun p : List ℕ × List ℕ => decide (p.1 = p.2)) :=
  (Primrec.eq.decide.to_comp.comp
    (Computable.encode.comp Computable.fst)
    (Computable.encode.comp Computable.snd)).of_eq fun p => by
    simp [Encodable.encode_inj]

private lemma computable_rawPolyWordCoeffOps :
    Computable (fun q : (α × RawPoly ℕ F) × List ℕ =>
      rawPolyWordCoeffOps (cf.ops q.1.1) q.1.2 q.2) := by
  have hpred := computable_list_nat_eq_bool.comp
    (Computable.pair
      ((Computable.fst : Computable (fun s : List ℕ × F => s.1)).comp Computable.snd)
      ((Computable.snd : Computable (fun q : (α × RawPoly ℕ F) × List ℕ => q.2)).comp Computable.fst))
  have hfilt := computable_list_filter _
    ((Computable.snd : Computable (fun s : α × RawPoly ℕ F => s.2)).comp Computable.fst)
    hpred
  have hinit : Computable (fun q : (α × RawPoly ℕ F) × List ℕ => (cf.ops q.1.1).zero) :=
    cf.computable_zero.comp
      ((Computable.fst : Computable (fun s : α × RawPoly ℕ F => s.1)).comp Computable.fst)
  have hstep := cf.computable_add.comp (Computable.pair
    ((Computable.fst : Computable (fun u : α × RawPoly ℕ F => u.1)).comp
      ((Computable.fst : Computable (fun q : (α × RawPoly ℕ F) × List ℕ => q.1)).comp Computable.fst))
    (Computable.pair
      ((Computable.fst : Computable (fun p : F × (List ℕ × F) => p.1)).comp Computable.snd)
      ((Computable.snd : Computable (fun v : List ℕ × F => v.2)).comp
        ((Computable.snd : Computable (fun p : F × (List ℕ × F) => p.2)).comp Computable.snd))))
  refine (computable_list_foldl _ hfilt hinit hstep).of_eq fun q => ?_
  simp [rawPolyWordCoeffOps]

lemma computable_rawPolyToWordVecOps :
    Computable (fun t : α × ℕ × ℕ × RawPoly ℕ F =>
      rawPolyToWordVecOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  let T := α × ℕ × ℕ × RawPoly ℕ F
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hm : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × _ => p.1)).comp Computable.snd
  have hn : Computable (fun t : T => t.2.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × _ => p.1)).comp
      ((Computable.snd : Computable (fun p : ℕ × _ => p.2)).comp Computable.snd)
  have hp : Computable (fun t : T => t.2.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × _ => p.2)).comp
      ((Computable.snd : Computable (fun p : ℕ × _ => p.2)).comp Computable.snd)
  have hwords := Computable.comp (computable_wordsOfLen : Computable _) (Computable.pair hm hn)
  have hcoeff := (computable_rawPolyWordCoeffOps cf).comp
    (Computable.pair (Computable.pair (ha.comp Computable.fst) (hp.comp Computable.fst)) Computable.snd)
  exact (computable_list_map _ hwords hcoeff).of_eq fun _ => rfl

lemma computable_isPosNonzeroHomogOps :
    Computable (fun t : α × ℕ × RawPoly ℕ F =>
      isPosNonzeroHomogOps (cf.ops t.1) t.2.1 t.2.2) := by
  let T := α × ℕ × RawPoly ℕ F
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hm : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × RawPoly ℕ F => p.1)).comp Computable.snd
  have hp : Computable (fun t : T => t.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × RawPoly ℕ F => p.2)).comp Computable.snd
  have hd := computable_polySynDeg.comp hp
  have hvec := (computable_rawPolyToWordVecOps cf).comp
    (Computable.pair ha (Computable.pair hm (Computable.pair hd hp)))
  have hall := computable_list_all _ hvec
    (cf.computable_eqZero.comp (Computable.pair (ha.comp Computable.fst) Computable.snd))
  have hpos := Primrec.nat_le.decide.to_comp.comp (Computable.const 1) hd
  exact (Primrec.and.to_comp.comp hpos (Primrec.not.to_comp.comp hall)).of_eq fun _ => rfl

lemma computable_normHomogGensOps :
    Computable (fun t : α × ℕ × RawPolyList ℕ F =>
      normHomogGensOps (cf.ops t.1) t.2.1 t.2.2) := by
  let T := α × ℕ × RawPolyList ℕ F
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hm : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun p : ℕ × RawPolyList ℕ F => p.1)).comp Computable.snd
  have hY : Computable (fun t : T => t.2.2) :=
    (Computable.snd : Computable (fun p : ℕ × RawPolyList ℕ F => p.2)).comp Computable.snd
  have hfilt := computable_list_filter _ hY
    ((computable_isPosNonzeroHomogOps cf).comp
      (Computable.pair (ha.comp Computable.fst) (Computable.pair (hm.comp Computable.fst) Computable.snd)))
  have hmap := computable_list_map _ hfilt
    (Computable.pair Computable.snd (computable_polySynDeg.comp Computable.snd))
  exact hmap.of_eq fun _ => rfl

private def rawPolyMulTermOps {F : Type*} (ops : FieldOps F) (t1 : List ℕ × F)
    (q : RawPoly ℕ F) : RawPoly ℕ F :=
  q.map fun t2 => (t1.1 ++ t2.1, ops.mul t1.2 t2.2)

private lemma computable_rawPolyMulTermOps :
    Computable (fun s : (α × RawPoly ℕ F) × (List ℕ × F) =>
      rawPolyMulTermOps (cf.ops s.1.1) s.2 s.1.2) := by
  have ha : Computable (fun s : (α × RawPoly ℕ F) × (List ℕ × F) => s.1.1) :=
    (Computable.fst : Computable (fun u : α × RawPoly ℕ F => u.1)).comp Computable.fst
  have hq : Computable (fun s : (α × RawPoly ℕ F) × (List ℕ × F) => s.1.2) :=
    (Computable.snd : Computable (fun u : α × RawPoly ℕ F => u.2)).comp Computable.fst
  have hword := Computable.list_append.comp
    ((Computable.fst : Computable (fun v : List ℕ × F => v.1)).comp
      ((Computable.snd : Computable (fun s : (α × RawPoly ℕ F) × (List ℕ × F) => s.2)).comp Computable.fst))
    ((Computable.fst : Computable (fun v : List ℕ × F => v.1)).comp Computable.snd)
  have hcoeff := cf.computable_mul.comp (Computable.pair
    (ha.comp Computable.fst)
    (Computable.pair
      ((Computable.snd : Computable (fun v : List ℕ × F => v.2)).comp
        ((Computable.snd : Computable (fun s : (α × RawPoly ℕ F) × (List ℕ × F) => s.2)).comp Computable.fst))
      ((Computable.snd : Computable (fun v : List ℕ × F => v.2)).comp Computable.snd)))
  exact (computable_list_map _ hq (Computable.pair hword hcoeff)).of_eq fun _ => rfl

lemma computable_rawPolyMulOps :
    Computable (fun t : α × RawPoly ℕ F × RawPoly ℕ F =>
      rawPolyMulOps (cf.ops t.1) t.2.1 t.2.2) := by
  have hp : Computable (fun t : α × RawPoly ℕ F × RawPoly ℕ F => t.2.1) :=
    (Computable.fst : Computable (fun s : RawPoly ℕ F × RawPoly ℕ F => s.1)).comp Computable.snd
  have hstep := (computable_rawPolyMulTermOps cf).comp (Computable.pair
    (Computable.pair
      ((Computable.fst : Computable (fun t : α × RawPoly ℕ F × RawPoly ℕ F => t.1)).comp Computable.fst)
      ((Computable.snd : Computable (fun s : RawPoly ℕ F × RawPoly ℕ F => s.2)).comp
        ((Computable.snd : Computable (fun t : α × RawPoly ℕ F × RawPoly ℕ F => t.2)).comp Computable.fst)))
    Computable.snd)
  exact (computable_list_flatMap _ hp hstep).of_eq fun _ => rfl

lemma computable_evalWordProdOps :
    Computable (fun t : α × List (RawPoly ℕ F × ℕ) × List ℕ =>
      evalWordProdOps (cf.ops t.1) t.2.1 t.2.2) := by
  let T := α × List (RawPoly ℕ F × ℕ) × List ℕ
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hG : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun s : List (RawPoly ℕ F × ℕ) × List ℕ => s.1)).comp Computable.snd
  have hu : Computable (fun t : T => t.2.2) :=
    (Computable.snd : Computable (fun s : List (RawPoly ℕ F × ℕ) × List ℕ => s.2)).comp Computable.snd
  have hone := Computable.list_cons.comp
    (Computable.pair (Computable.const ([] : List ℕ)) (cf.computable_one.comp ha))
    (Computable.const ([] : RawPoly ℕ F) : Computable (fun _ : T => ([] : RawPoly ℕ F)))
  have hg := computable_list_getD (hG.comp Computable.fst)
    ((Computable.fst : Computable (fun s : ℕ × RawPoly ℕ F => s.1)).comp Computable.snd)
    (Computable.const (([] : RawPoly ℕ F), 0))
  have hstep := (computable_rawPolyMulOps cf).comp (Computable.pair
    (ha.comp Computable.fst)
    (Computable.pair
      ((Computable.fst : Computable (fun s : RawPoly ℕ F × ℕ => s.1)).comp hg)
      ((Computable.snd : Computable (fun s : ℕ × RawPoly ℕ F => s.2)).comp Computable.snd)))
  exact (computable_list_foldr _ hu hone hstep).of_eq fun _ => rfl

lemma computable_evalWordMatGensOps :
    Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ =>
      evalWordMatGensOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  let T := α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hm : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun s : ℕ × List (RawPoly ℕ F × ℕ) × ℕ => s.1)).comp Computable.snd
  have hG : Computable (fun t : T => t.2.2.1) :=
    (Computable.fst : Computable (fun s : List (RawPoly ℕ F × ℕ) × ℕ => s.1)).comp
      ((Computable.snd : Computable (fun s : ℕ × List (RawPoly ℕ F × ℕ) × ℕ => s.2)).comp Computable.snd)
  have hn : Computable (fun t : T => t.2.2.2) :=
    (Computable.snd : Computable (fun s : List (RawPoly ℕ F × ℕ) × ℕ => s.2)).comp
      ((Computable.snd : Computable (fun s : ℕ × List (RawPoly ℕ F × ℕ) × ℕ => s.2)).comp Computable.snd)
  have hws := computable_list_map _ hG
    ((Computable.snd : Computable (fun p : RawPoly ℕ F × ℕ => p.2)).comp Computable.snd)
  have hwords := Computable.comp (computable_wordsOfWeight : Computable _) (Computable.pair hws hn)
  have hprod := (computable_evalWordProdOps cf).comp
    (Computable.pair (ha.comp Computable.fst) (Computable.pair (hG.comp Computable.fst) Computable.snd))
  have hvec := (computable_rawPolyToWordVecOps cf).comp
    (Computable.pair (ha.comp Computable.fst)
      (Computable.pair (hm.comp Computable.fst) (Computable.pair (hn.comp Computable.fst) hprod)))
  exact (computable_list_map _ hwords hvec).of_eq fun _ => rfl

lemma computable_evalWordMatOps :
    Computable (fun t : α × ℕ × RawPolyList ℕ F × ℕ =>
      evalWordMatOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  let T := α × ℕ × RawPolyList ℕ F × ℕ
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hm : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun s : ℕ × RawPolyList ℕ F × ℕ => s.1)).comp Computable.snd
  have hY : Computable (fun t : T => t.2.2.1) :=
    (Computable.fst : Computable (fun s : RawPolyList ℕ F × ℕ => s.1)).comp
      ((Computable.snd : Computable (fun s : ℕ × RawPolyList ℕ F × ℕ => s.2)).comp Computable.snd)
  have hn : Computable (fun t : T => t.2.2.2) :=
    (Computable.snd : Computable (fun s : RawPolyList ℕ F × ℕ => s.2)).comp
      ((Computable.snd : Computable (fun s : ℕ × RawPolyList ℕ F × ℕ => s.2)).comp Computable.snd)
  have hG := (computable_normHomogGensOps cf).comp (Computable.pair ha (Computable.pair hm hY))
  exact ((computable_evalWordMatGensOps cf).comp (Computable.pair ha (Computable.pair hm (Computable.pair hG hn)))).of_eq
    fun _ => rfl

lemma computable_compHilbertCoeffOps :
    Computable (fun t : α × ℕ × RawPolyList ℕ F × ℕ =>
      compHilbertCoeffOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  let T := α × ℕ × RawPolyList ℕ F × ℕ
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hm : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun s : ℕ × RawPolyList ℕ F × ℕ => s.1)).comp Computable.snd
  have hn : Computable (fun t : T => t.2.2.2) :=
    (Computable.snd : Computable (fun s : RawPolyList ℕ F × ℕ => s.2)).comp
      ((Computable.snd : Computable (fun s : ℕ × RawPolyList ℕ F × ℕ => s.2)).comp Computable.snd)
  have hC := computable_nat_pow hm hn
  have hred := (computable_gaussReduceOps cf).comp
    (Computable.pair ha (Computable.pair hC (computable_evalWordMatOps cf)))
  exact (Computable.list_length.comp hred).of_eq fun _ => rfl

lemma computable_compKerBasisOps :
    Computable (fun t : α × ℕ × RawPolyList ℕ F × ℕ =>
      compKerBasisOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  let T := α × ℕ × RawPolyList ℕ F × ℕ
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hm : Computable (fun t : T => t.2.1) :=
    (Computable.fst : Computable (fun s : ℕ × RawPolyList ℕ F × ℕ => s.1)).comp Computable.snd
  have hn : Computable (fun t : T => t.2.2.2) :=
    (Computable.snd : Computable (fun s : RawPolyList ℕ F × ℕ => s.2)).comp
      ((Computable.snd : Computable (fun s : ℕ × RawPolyList ℕ F × ℕ => s.2)).comp Computable.snd)
  have hC := computable_nat_pow hm hn
  exact ((computable_leftNullspaceBasisOps cf).comp
    (Computable.pair ha (Computable.pair hC (computable_evalWordMatOps cf)))).of_eq fun _ => rfl

end HomogEngineComputable

/-! ### 5. Uniform Computable Field Operations for Finite Extensions `AdjoinRoot (listToPoly q)` -/

section FinExtFieldOpsSection

private lemma list_sum_range_eq_foldr {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).foldr (· + ·) 0 = ∑ i ∈ Finset.range n, f i := by
  have hfold : ∀ l : List R, l.foldr (· + ·) 0 = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  rw [hfold]
  clear hfold
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma coeff_listToPoly_finExt {R : Type*} [Semiring R] (cs : List R) (k : ℕ) :
    (listToPoly cs).coeff k = cs.getD k 0 := by
  induction cs generalizing k with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    simp only [listToPoly, List.foldr_cons]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, List.getD_cons_succ]
      exact ih k

private lemma listToPoly_eq_of_coeffs_finExt {R : Type*} [Semiring R] (P : Polynomial R) :
    listToPoly ((List.range (P.natDegree + 1)).map P.coeff) = P := by
  ext k
  rw [coeff_listToPoly_finExt, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < P.natDegree + 1
  · simp [hk]
  · have hgt : P.natDegree < k := by omega
    rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

def zmodPolyTrim (p : ℕ) [NeZero p] (cs : List (ZMod p)) : List (ZMod p) :=
  cs.foldr (fun c acc => if acc = [] ∧ c = 0 then [] else c :: acc) []

private lemma zmodPolyTrim_cons (p : ℕ) [NeZero p] (c : ZMod p) (cs : List (ZMod p)) :
    zmodPolyTrim p (c :: cs) =
      if zmodPolyTrim p cs = [] ∧ c = 0 then [] else c :: zmodPolyTrim p cs := rfl

private lemma listToPoly_cons' {R : Type*} [Semiring R] (c : R) (cs : List R) :
    listToPoly (c :: cs) = Polynomial.C c + Polynomial.X * listToPoly cs := rfl

private lemma listToPoly_zmodPolyTrim (p : ℕ) [NeZero p] (cs : List (ZMod p)) :
    listToPoly (zmodPolyTrim p cs) = listToPoly cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [zmodPolyTrim_cons]
    split_ifs with h
    · rw [listToPoly_cons', ← ih, h.1, h.2]
      simp [listToPoly]
    · rw [listToPoly_cons', listToPoly_cons', ih]

private lemma zmodPolyTrim_getLastD_ne_zero (p : ℕ) [NeZero p] (cs : List (ZMod p))
    (hne : zmodPolyTrim p cs ≠ []) :
    (zmodPolyTrim p cs).getLastD 0 ≠ 0 := by
  induction cs with
  | nil => simp [zmodPolyTrim] at hne
  | cons c cs ih =>
    rw [zmodPolyTrim_cons] at hne ⊢
    split_ifs with h
    · exact absurd h (by simpa using hne)
    · cases hcs : zmodPolyTrim p cs with
      | nil =>
        have hc0 : c ≠ 0 := fun hc => h ⟨hcs, hc⟩
        simpa using hc0
      | cons d ds =>
        have hrec : (c :: d :: ds).getLastD 0 = (d :: ds).getLastD 0 := by
          simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
        rw [hrec, ← hcs]
        exact ih (by rw [hcs]; exact List.cons_ne_nil _ _)

private lemma zmodPolyTrim_eq_nil_iff (p : ℕ) [NeZero p] (cs : List (ZMod p)) :
    zmodPolyTrim p cs = [] ↔ listToPoly cs = 0 := by
  rw [← listToPoly_zmodPolyTrim p cs]
  constructor
  · intro h; rw [h]; rfl
  · intro h0
    by_contra hne
    have hl := zmodPolyTrim_getLastD_ne_zero p cs hne
    have hpos : 0 < (zmodPolyTrim p cs).length := List.length_pos_of_ne_nil hne
    have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff ((zmodPolyTrim p cs).length - 1)) h0
    rw [coeff_listToPoly_finExt, Polynomial.coeff_zero,
      ← getLastD_eq_getD_length_sub_one] at hc
    exact hl hc

private lemma zmodPolyTrim_length_le (p : ℕ) [NeZero p] (cs : List (ZMod p)) :
    (zmodPolyTrim p cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [zmodPolyTrim]
  | cons c cs ih =>
    rw [zmodPolyTrim_cons]
    split_ifs
    · simp
    · simp; exact ih

private lemma zmodPolyTrim_idem (p : ℕ) [NeZero p] (cs : List (ZMod p)) :
    zmodPolyTrim p (zmodPolyTrim p cs) = zmodPolyTrim p cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [zmodPolyTrim_cons]
    split_ifs with h
    · rfl
    · rw [zmodPolyTrim_cons, ih, ite_eq_right h]

private lemma natDegree_listToPoly_eq (p : ℕ) [NeZero p] (cs : List (ZMod p)) :
    (listToPoly cs).natDegree = (zmodPolyTrim p cs).length - 1 := by
  by_cases hnil : zmodPolyTrim p cs = []
  · have h0 := (zmodPolyTrim_eq_nil_iff p cs).mp hnil
    rw [h0, hnil]
    simp
  · rw [← listToPoly_zmodPolyTrim p cs]
    have hpos : 0 < (zmodPolyTrim p cs).length := List.length_pos_of_ne_nil hnil
    have hne_coeff : (listToPoly (zmodPolyTrim p cs)).coeff ((zmodPolyTrim p cs).length - 1) ≠ 0 := by
      rw [coeff_listToPoly_finExt, ← getLastD_eq_getD_length_sub_one]
      exact zmodPolyTrim_getLastD_ne_zero p cs hnil
    have hle : (zmodPolyTrim p cs).length - 1 ≤ (listToPoly (zmodPolyTrim p cs)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hne_coeff
    have hge : (listToPoly (zmodPolyTrim p cs)).natDegree ≤ (zmodPolyTrim p cs).length - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [coeff_listToPoly_finExt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), Option.getD_none]
    omega

private lemma monic_listToPoly_iff (p : ℕ) [Fact p.Prime] (cs : List (ZMod p)) :
    (listToPoly cs).Monic ↔ zmodPolyTrim p cs ≠ [] ∧ (zmodPolyTrim p cs).getLastD 0 = 1 := by
  by_cases hnil : zmodPolyTrim p cs = []
  · have h0 := (zmodPolyTrim_eq_nil_iff p cs).mp hnil
    simp [hnil, h0]
  · rw [← listToPoly_zmodPolyTrim p cs]
    simp only [hnil, ne_eq, not_false_eq_true, true_and]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_listToPoly_eq p (zmodPolyTrim p cs),
      zmodPolyTrim_idem, coeff_listToPoly_finExt, ← getLastD_eq_getD_length_sub_one]

def zmodPolyAdd (p : ℕ) [NeZero p] (a b : List (ZMod p)) : List (ZMod p) :=
  (List.range (max a.length b.length)).map fun i => a.getD i 0 + b.getD i 0

def zmodPolyNeg (p : ℕ) [NeZero p] (a : List (ZMod p)) : List (ZMod p) :=
  a.map (- ·)

def zmodPolySub (p : ℕ) [NeZero p] (a b : List (ZMod p)) : List (ZMod p) :=
  (List.range (max a.length b.length)).map fun i => a.getD i 0 - b.getD i 0

def zmodPolyMul (p : ℕ) [NeZero p] (a b : List (ZMod p)) : List (ZMod p) :=
  a.foldr (fun c acc => zmodPolyAdd p (b.map (c * ·)) (0 :: acc)) []

private lemma listToPoly_zmodPolyAdd (p : ℕ) [NeZero p] (a b : List (ZMod p)) :
    listToPoly (zmodPolyAdd p a b) = listToPoly a + listToPoly b := by
  ext k
  rw [coeff_listToPoly_finExt, Polynomial.coeff_add, coeff_listToPoly_finExt, coeff_listToPoly_finExt]
  dsimp only [zmodPolyAdd]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < max a.length b.length
  · simp [hk]
  · have ha : a.length ≤ k := by omega
    have hb : b.length ≤ k := by omega
    rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none ha, Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hb, Option.getD_none, add_zero]

private lemma listToPoly_zmodPolyNeg (p : ℕ) [NeZero p] (a : List (ZMod p)) :
    listToPoly (zmodPolyNeg p a) = - listToPoly a := by
  ext k
  rw [coeff_listToPoly_finExt, Polynomial.coeff_neg, coeff_listToPoly_finExt]
  dsimp only [zmodPolyNeg]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[k]? <;> simp

private lemma listToPoly_zmodPolySub (p : ℕ) [NeZero p] (a b : List (ZMod p)) :
    listToPoly (zmodPolySub p a b) = listToPoly a - listToPoly b := by
  ext k
  rw [coeff_listToPoly_finExt, Polynomial.coeff_sub, coeff_listToPoly_finExt, coeff_listToPoly_finExt]
  dsimp only [zmodPolySub]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < max a.length b.length
  · simp [hk]
  · have ha : a.length ≤ k := by omega
    have hb : b.length ≤ k := by omega
    rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none ha, Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hb, Option.getD_none, sub_zero]

private lemma listToPoly_map_mul (p : ℕ) [NeZero p] (c : ZMod p) (b : List (ZMod p)) :
    listToPoly (b.map (c * ·)) = Polynomial.C c * listToPoly b := by
  ext k
  rw [coeff_listToPoly_finExt, Polynomial.coeff_C_mul, coeff_listToPoly_finExt,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases b[k]? <;> simp

private lemma listToPoly_zmodPolyMul (p : ℕ) [NeZero p] (a b : List (ZMod p)) :
    listToPoly (zmodPolyMul p a b) = listToPoly a * listToPoly b := by
  induction a with
  | nil => simp [zmodPolyMul, listToPoly]
  | cons c a ih =>
    change listToPoly (zmodPolyAdd p (b.map (c * ·)) (0 :: zmodPolyMul p a b)) =
      listToPoly (c :: a) * listToPoly b
    rw [listToPoly_zmodPolyAdd, listToPoly_map_mul]
    simp only [listToPoly, List.foldr_cons, map_zero, zero_add]
    change Polynomial.C c * listToPoly b + Polynomial.X * listToPoly (zmodPolyMul p a b) =
      (Polynomial.C c + Polynomial.X * listToPoly a) * listToPoly b
    rw [ih]
    ring

def zmodPolyModStep (p : ℕ) [NeZero p] (qt r : List (ZMod p)) : List (ZMod p) :=
  let rt := zmodPolyTrim p r
  if qt = [] ∨ rt.length < qt.length then rt
  else
    let k := rt.length - qt.length
    let c := rt.getLastD 0 * (qt.getLastD 0)⁻¹
    zmodPolyTrim p (zmodPolySub p rt (List.replicate k 0 ++ qt.map (c * ·)))

private lemma listToPoly_replicate_zero_append' {R : Type*} [Semiring R] (k : ℕ) (l : List R) :
    listToPoly (List.replicate k 0 ++ l) = Polynomial.X ^ k * listToPoly l := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, listToPoly, List.foldr_cons, map_zero, zero_add]
    change Polynomial.X * listToPoly (List.replicate k 0 ++ l) = Polynomial.X ^ (k + 1) * listToPoly l
    rw [ih, pow_succ', mul_assoc]

private lemma zmodPolyModStep_dvd_sub (p : ℕ) [Fact p.Prime] (qt r : List (ZMod p)) :
    listToPoly qt ∣ listToPoly r - listToPoly (zmodPolyModStep p qt r) := by
  dsimp only [zmodPolyModStep]
  split_ifs with h
  · rw [listToPoly_zmodPolyTrim, sub_self]
    exact dvd_zero _
  · rw [listToPoly_zmodPolyTrim, listToPoly_zmodPolySub, listToPoly_replicate_zero_append',
      listToPoly_map_mul, listToPoly_zmodPolyTrim]
    set c := (zmodPolyTrim p r).getLastD 0 * (qt.getLastD 0)⁻¹
    have heq : listToPoly r - (listToPoly r - Polynomial.X ^ ((zmodPolyTrim p r).length - qt.length) *
        (Polynomial.C c * listToPoly qt)) =
        (Polynomial.X ^ ((zmodPolyTrim p r).length - qt.length) * Polynomial.C c) * listToPoly qt := by
      ring
    rw [heq]
    exact dvd_mul_left _ _

private lemma zmodPolyModStep_length_le (p : ℕ) [Fact p.Prime] (qt r : List (ZMod p))
    (hqt : qt ≠ []) (hqt_last : qt.getLastD 0 ≠ 0) :
    (zmodPolyModStep p qt r).length ≤ max ((zmodPolyTrim p r).length - 1) (qt.length - 1) ∧
    (zmodPolyModStep p qt r).length ≤ (zmodPolyTrim p r).length ∧
    ((zmodPolyTrim p r).length < qt.length → zmodPolyModStep p qt r = zmodPolyTrim p r) := by
  dsimp only [zmodPolyModStep]
  split_ifs with h
  · rcases h with h0 | hlt
    · exact absurd h0 hqt
    · exact ⟨le_trans (Nat.le_sub_one_of_lt hlt) (le_max_right _ _), le_rfl, fun _ => rfl⟩
  · push Not at h
    rcases h with ⟨_, hge⟩
    set rt := zmodPolyTrim p r
    set k := rt.length - qt.length
    set c := rt.getLastD 0 * (qt.getLastD 0)⁻¹
    set sub := zmodPolySub p rt (List.replicate k 0 ++ qt.map (c * ·))
    have hqt_pos : 0 < qt.length := List.length_pos_of_ne_nil hqt
    have hrt_pos : 0 < rt.length := lt_of_lt_of_le hqt_pos hge
    have hsub_len : sub.length = rt.length := by
      dsimp only [sub, zmodPolySub]
      simp only [List.length_map, List.length_range, List.length_append, List.length_replicate,
        List.length_map]
      omega
    have hsub_last : (listToPoly sub).coeff (rt.length - 1) = 0 := by
      rw [listToPoly_zmodPolySub, Polynomial.coeff_sub, coeff_listToPoly_finExt,
        ← getLastD_eq_getD_length_sub_one, coeff_listToPoly_finExt]
      have hidx : rt.length - 1 = k + (qt.length - 1) := by omega
      have hrep_len : (List.replicate k (0 : ZMod p)).length = k := List.length_replicate
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hrep_len,
        Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some]
      have hq_elem : qt[qt.length - 1] = qt.getLastD 0 := by
        rw [getLastD_eq_getD_length_sub_one, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hq_elem]
      change rt.getLastD 0 - c * qt.getLastD 0 = 0
      have hmul : c * qt.getLastD 0 = rt.getLastD 0 := by
        dsimp only [c]
        rw [mul_assoc, inv_mul_cancel₀ hqt_last, mul_one]
      rw [hmul, sub_self]
    have htrim_lt : (zmodPolyTrim p sub).length < rt.length := by
      by_cases hnil : zmodPolyTrim p sub = []
      · rw [hnil, List.length_nil]; exact hrt_pos
      · have hdeg := natDegree_listToPoly_eq p sub
        have hlt_deg : (listToPoly sub).natDegree < rt.length - 1 := by
          refine lt_of_le_of_ne (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
            rw [coeff_listToPoly_finExt, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega), Option.getD_none]) ?_
          intro heq
          have hne_c : (listToPoly sub).coeff (rt.length - 1) ≠ 0 := by
            rw [← heq]
            exact Polynomial.leadingCoeff_ne_zero.mpr ((mt (zmodPolyTrim_eq_nil_iff p sub).mpr) hnil)
          exact hne_c hsub_last
        omega
    exact ⟨le_trans (Nat.le_sub_one_of_lt htrim_lt) (le_max_left _ _),
      le_of_lt htrim_lt, fun hlt => absurd hlt (not_lt.mpr hge)⟩

def zmodPolyMod (p : ℕ) [NeZero p] (a q : List (ZMod p)) : List (ZMod p) :=
  let qt := zmodPolyTrim p q
  if qt = [] then a
  else Nat.rec (zmodPolyTrim p a) (fun _ r => zmodPolyModStep p qt r) a.length

private lemma zmodPolyMod_dvd_sub (p : ℕ) [Fact p.Prime] (a q : List (ZMod p)) :
    listToPoly q ∣ listToPoly a - listToPoly (zmodPolyMod p a q) := by
  dsimp only [zmodPolyMod]
  split_ifs with hqt
  · rw [sub_self]; exact dvd_zero _
  · rw [← listToPoly_zmodPolyTrim p q]
    have hgen : ∀ n : ℕ, listToPoly (zmodPolyTrim p q) ∣
        listToPoly a - listToPoly (Nat.rec (zmodPolyTrim p a)
          (fun _ r => zmodPolyModStep p (zmodPolyTrim p q) r) n) := by
      intro n
      induction n with
      | zero =>
        change listToPoly (zmodPolyTrim p q) ∣ listToPoly a - listToPoly (zmodPolyTrim p a)
        rw [listToPoly_zmodPolyTrim p a, sub_self]; exact dvd_zero _
      | succ n ih =>
        have hstep := zmodPolyModStep_dvd_sub p (zmodPolyTrim p q)
          (Nat.rec (zmodPolyTrim p a) (fun _ r => zmodPolyModStep p (zmodPolyTrim p q) r) n)
        have hsum : listToPoly a - listToPoly (zmodPolyModStep p (zmodPolyTrim p q)
            (Nat.rec (zmodPolyTrim p a) (fun _ r => zmodPolyModStep p (zmodPolyTrim p q) r) n)) =
            (listToPoly a - listToPoly (Nat.rec (zmodPolyTrim p a)
              (fun _ r => zmodPolyModStep p (zmodPolyTrim p q) r) n)) +
            (listToPoly (Nat.rec (zmodPolyTrim p a)
              (fun _ r => zmodPolyModStep p (zmodPolyTrim p q) r) n) -
              listToPoly (zmodPolyModStep p (zmodPolyTrim p q)
                (Nat.rec (zmodPolyTrim p a) (fun _ r => zmodPolyModStep p (zmodPolyTrim p q) r) n))) := by
          abel
        rw [hsum]
        exact dvd_add ih hstep
    exact hgen a.length

private lemma zmodPolyMod_length_lt (p : ℕ) [Fact p.Prime] (a q : List (ZMod p))
    (hq : listToPoly q ≠ 0) :
    (zmodPolyMod p a q).length < (zmodPolyTrim p q).length := by
  have hqt : zmodPolyTrim p q ≠ [] := mt (zmodPolyTrim_eq_nil_iff p q).mp hq
  have hqt_last := zmodPolyTrim_getLastD_ne_zero p q hqt
  dsimp only [zmodPolyMod]
  rw [ite_eq_right hqt]
  have hgen : ∀ n : ℕ,
      let r := Nat.rec (zmodPolyTrim p a) (fun _ r => zmodPolyModStep p (zmodPolyTrim p q) r) n
      zmodPolyTrim p r = r ∧
      r.length ≤ max (a.length - n) ((zmodPolyTrim p q).length - 1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨zmodPolyTrim_idem p a, le_trans (zmodPolyTrim_length_le p a) (le_max_left _ _)⟩
    | succ n ih =>
      rcases ih with ⟨ih_idem, ih_len⟩
      have hstep := zmodPolyModStep_length_le p (zmodPolyTrim p q)
        (Nat.rec (zmodPolyTrim p a) (fun _ r => zmodPolyModStep p (zmodPolyTrim p q) r) n)
        hqt hqt_last
      have htrim_step : ∀ u v : List (ZMod p),
          zmodPolyTrim p (zmodPolyModStep p u v) = zmodPolyModStep p u v := by
        intro u v
        dsimp only [zmodPolyModStep]
        split_ifs <;> exact zmodPolyTrim_idem p _
      refine ⟨htrim_step _ _, ?_⟩
      refine le_trans hstep.1 ?_
      rw [ih_idem]
      exact max_le (by omega) (le_max_right _ _)
  have hfinal := (hgen a.length).2
  have hqt_pos : 0 < (zmodPolyTrim p q).length := List.length_pos_of_ne_nil hqt
  simp only [Nat.sub_self, zero_max] at hfinal
  omega

private lemma zmodPolyMod_eq_nil_iff_dvd (p : ℕ) [Fact p.Prime] (a q : List (ZMod p))
    (hq : listToPoly q ≠ 0) :
    zmodPolyMod p a q = [] ↔ listToPoly q ∣ listToPoly a := by
  have hsub := zmodPolyMod_dvd_sub p a q
  have hlen := zmodPolyMod_length_lt p a q hq
  constructor
  · intro heq
    rw [heq] at hsub
    simpa [listToPoly] using hsub
  · intro hdvd
    have hdvd_rem : listToPoly q ∣ listToPoly (zmodPolyMod p a q) := by
      have heq : listToPoly (zmodPolyMod p a q) =
          listToPoly a - (listToPoly a - listToPoly (zmodPolyMod p a q)) := by abel
      rw [heq]
      exact dvd_sub hdvd hsub
    by_contra hne
    have hrem_pos : 0 < (zmodPolyMod p a q).length := List.length_pos_of_ne_nil hne
    have hrem_ne0 : listToPoly (zmodPolyMod p a q) ≠ 0 := by
      intro h0
      have hnil := (zmodPolyTrim_eq_nil_iff p (zmodPolyMod p a q)).mpr h0
      have htrim : zmodPolyTrim p (zmodPolyMod p a q) = zmodPolyMod p a q := by
        have hqt : zmodPolyTrim p q ≠ [] := mt (zmodPolyTrim_eq_nil_iff p q).mp hq
        dsimp only [zmodPolyMod]
        rw [ite_eq_right hqt]
        cases ha : a.length with
        | zero => exact zmodPolyTrim_idem p a
        | succ m =>
          dsimp only [zmodPolyModStep]
          split_ifs <;> exact zmodPolyTrim_idem p _
      rw [htrim] at hnil
      exact hne hnil
    have hdeg_le : (listToPoly q).natDegree ≤ (listToPoly (zmodPolyMod p a q)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_rem hrem_ne0
    have hdeg_q := natDegree_listToPoly_eq p q
    have hdeg_r := natDegree_listToPoly_eq p (zmodPolyMod p a q)
    have hr_le := zmodPolyTrim_length_le p (zmodPolyMod p a q)
    have hqt_pos : 0 < (zmodPolyTrim p q).length := lt_trans hrem_pos hlen
    omega

def natToZModDigits (p d m : ℕ) : List (ZMod p) :=
  (List.range d).map fun i => ((m / p ^ i : ℕ) : ZMod p)

private lemma natToZModDigits_length (p d m : ℕ) : (natToZModDigits p d m).length = d := by
  simp [natToZModDigits]

private lemma exists_natToZModDigits (p : ℕ) [Fact p.Prime] {d : ℕ} (P : Polynomial (ZMod p))
    (hdeg : P.natDegree < d) :
    ∃ m < p ^ d, listToPoly (natToZModDigits p d m) = P := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have hp0 : 0 < p := by omega
  let m : ℕ := ∑ i ∈ Finset.range d, (P.coeff i).val * p ^ i
  have hm_lt : m < p ^ d := by
    have hgen : ∀ k : ℕ, ∑ i ∈ Finset.range k, (P.coeff i).val * p ^ i < p ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hc : (P.coeff k).val < p := ZMod.val_lt (P.coeff k)
        have hle : (P.coeff k).val ≤ p - 1 := Nat.le_pred_of_lt hc
        calc
          (∑ i ∈ Finset.range k, (P.coeff i).val * p ^ i) + (P.coeff k).val * p ^ k
            < p ^ k + (p - 1) * p ^ k := by
              have := Nat.mul_le_mul_right (p ^ k) hle
              omega
          _ = p ^ k * p := by
              rw [Nat.sub_mul, one_mul, mul_comm (p ^ k) p, Nat.add_sub_cancel'
                (Nat.le_mul_of_pos_left (p ^ k) hp0)]
    exact hgen d
  refine ⟨m, hm_lt, ?_⟩
  ext k
  rw [coeff_listToPoly_finExt, natToZModDigits, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < d
  · simp only [List.getElem?_range hk, Option.map_some, Option.getD_some]
    have hsplit : m = (∑ i ∈ Finset.range k, (P.coeff i).val * p ^ i) +
        ((P.coeff k).val + p * (∑ j ∈ Finset.range (d - k - 1), (P.coeff (k + 1 + j)).val * p ^ j)) * p ^ k := by
      have hm1 : m = ∑ i ∈ Finset.range (k + 1 + (d - k - 1)), (P.coeff i).val * p ^ i := by
        dsimp only [m]
        rw [show k + 1 + (d - k - 1) = d by omega]
      rw [hm1, Finset.sum_range_add, Finset.sum_range_succ, add_assoc]
      congr 1
      rw [add_mul]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + 1 + j = j + (k + 1) by omega, pow_add, pow_succ']
      ring
    have hlt_pk : (∑ i ∈ Finset.range k, (P.coeff i).val * p ^ i) < p ^ k := by
      have hgen : ∀ r : ℕ, ∑ i ∈ Finset.range r, (P.coeff i).val * p ^ i < p ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have hle : (P.coeff r).val ≤ p - 1 := Nat.le_pred_of_lt (ZMod.val_lt _)
          have := Nat.mul_le_mul_right (p ^ r) hle
          calc
            (∑ i ∈ Finset.range r, (P.coeff i).val * p ^ i) + (P.coeff r).val * p ^ r
              < p ^ r + (p - 1) * p ^ r := by omega
            _ = p ^ r * p := by
              rw [Nat.sub_mul, one_mul, mul_comm (p ^ r) p, Nat.add_sub_cancel'
                (Nat.le_mul_of_pos_left _ hp0)]
      exact hgen k
    have hdiv : m / p ^ k = (P.coeff k).val +
        p * (∑ j ∈ Finset.range (d - k - 1), (P.coeff (k + 1 + j)).val * p ^ j) := by
      rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos hp0 k), Nat.div_eq_of_lt hlt_pk, zero_add]
    rw [hdiv]
    push_cast
    simp
  · have hge : d ≤ k := by omega
    rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hge)]

private def validFinExtPolyBool (p : ℕ) [NeZero p] (q : List (ZMod p)) : Bool :=
  let qt := zmodPolyTrim p q
  if decide (2 ≤ qt.length ∧ qt.getLastD 0 = 1) then
    let d := qt.length - 1
    (List.range (p ^ (d / 2 + 1))).all fun m =>
      let cs := zmodPolyTrim p (natToZModDigits p (d / 2 + 1) m)
      !(decide (2 ≤ cs.length ∧ cs.length - 1 ≤ d / 2 ∧ cs.getLastD 0 = 1)) ||
        !(decide (zmodPolyMod p qt cs = []))
  else false

private lemma validFinExtPolyBool_eq_true_iff (p : ℕ) [Fact p.Prime] (q : List (ZMod p)) :
    validFinExtPolyBool p q = true ↔ ValidFinExtPoly q := by
  dsimp only [validFinExtPolyBool, ValidFinExtPoly]
  set qt := zmodPolyTrim p q
  by_cases hmon : 2 ≤ qt.length ∧ qt.getLastD 0 = 1
  · rw [ite_eq_left (decide_eq_true hmon)]
    have hmonP : (listToPoly q).Monic := (monic_listToPoly_iff p q).mpr ⟨by
      intro h0; simp [qt, h0] at hmon, hmon.2⟩
    have hd_eq : qt.length - 1 = (listToPoly q).natDegree := (natDegree_listToPoly_eq p q).symm
    have hdegP : 1 ≤ (listToPoly q).natDegree := by omega
    have hP_ne1 : listToPoly q ≠ 1 := by
      intro h1
      have := congrArg Polynomial.natDegree h1
      simp only [Polynomial.natDegree_one] at this
      omega
    simp only [hmonP, hdegP, true_and, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    rw [hmonP.irreducible_iff_lt_natDegree_lt hP_ne1]
    constructor
    · intro hall D hD_mon hD_deg hD_dvd
      rw [Finset.mem_Ioc] at hD_deg
      obtain ⟨m, hm, hm_eq⟩ := exists_natToZModDigits p (d := (qt.length - 1) / 2 + 1) D
        (by rw [hd_eq]; omega)
      have hspec := hall m hm
      set cs := zmodPolyTrim p (natToZModDigits p ((qt.length - 1) / 2 + 1) m)
      have hcs_mon := (monic_listToPoly_iff p (natToZModDigits p ((qt.length - 1) / 2 + 1) m)).mp
        (hm_eq ▸ hD_mon)
      have hcs_deg := natDegree_listToPoly_eq p (natToZModDigits p ((qt.length - 1) / 2 + 1) m)
      rw [hm_eq] at hcs_deg
      have hcs_len : 2 ≤ cs.length := by change 2 ≤ (zmodPolyTrim p _).length; omega
      have hcs_deg_le : cs.length - 1 ≤ (qt.length - 1) / 2 := by
        change (zmodPolyTrim p _).length - 1 ≤ _; rw [← hcs_deg, hd_eq]; omega
      rcases hspec with hnot | hmod_ne
      · exact hnot ⟨hcs_len, hcs_deg_le, hcs_mon.2⟩
      · apply hmod_ne
        rw [zmodPolyMod_eq_nil_iff_dvd p qt cs (by
          dsimp only [cs]; rw [listToPoly_zmodPolyTrim, hm_eq]; exact hD_mon.ne_zero)]
        rw [show listToPoly qt = listToPoly q from listToPoly_zmodPolyTrim p q,
          show listToPoly cs = D by dsimp only [cs]; rw [listToPoly_zmodPolyTrim, hm_eq]]
        exact hD_dvd
    · intro hirr m _
      set cs := zmodPolyTrim p (natToZModDigits p ((qt.length - 1) / 2 + 1) m)
      by_cases hcs : 2 ≤ cs.length ∧ cs.length - 1 ≤ (qt.length - 1) / 2 ∧ cs.getLastD 0 = 1
      · right
        have hD_mon : (listToPoly cs).Monic := by
          rw [monic_listToPoly_iff p cs]
          dsimp only [cs]
          rw [zmodPolyTrim_idem]
          exact ⟨by intro h0; simp [cs, h0] at hcs, hcs.2.2⟩
        have hD_deg : (listToPoly cs).natDegree ∈ Finset.Ioc 0 ((listToPoly q).natDegree / 2) := by
          rw [Finset.mem_Ioc, natDegree_listToPoly_eq p cs]
          have hcs_eq : zmodPolyTrim p cs = cs := zmodPolyTrim_idem p _
          rw [hcs_eq, ← hd_eq]
          omega
        rw [zmodPolyMod_eq_nil_iff_dvd p qt cs hD_mon.ne_zero,
          show listToPoly qt = listToPoly q from listToPoly_zmodPolyTrim p q]
        exact hirr (listToPoly cs) hD_mon hD_deg
      · left; exact hcs
  · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact hmon)]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hmonP hdegP _
    apply hmon
    have hmon' := (monic_listToPoly_iff p q).mp hmonP
    have hdeg' := natDegree_listToPoly_eq p q
    exact ⟨by dsimp only [qt]; omega, hmon'.2⟩

def zmodPolyInv (p : ℕ) [NeZero p] (q a : List (ZMod p)) : List (ZMod p) :=
  let qt := zmodPolyTrim p q
  let d := qt.length - 1
  (((List.range (p ^ d)).filter fun m =>
      decide (zmodPolyMod p (zmodPolySub p (zmodPolyMul p a (natToZModDigits p d m)) [1]) qt = [])).head?.map
    (natToZModDigits p d)).getD []

private lemma zmodPolyInv_spec (p : ℕ) [Fact p.Prime] {q : List (ZMod p)} (h : ValidFinExtPoly q)
    (a : List (ZMod p)) :
    have : Fact (Irreducible (listToPoly q)) := ⟨h.2.2⟩
    AdjoinRoot.mk (listToPoly q) (listToPoly (zmodPolyInv p q a)) =
      (AdjoinRoot.mk (listToPoly q) (listToPoly a))⁻¹ := by
  have : Fact (Irreducible (listToPoly q)) := ⟨h.2.2⟩
  let P := listToPoly q
  have hP0 : P ≠ 0 := h.1.ne_zero
  have hP1 : P ≠ 1 := h.2.2.ne_one
  dsimp only [zmodPolyInv]
  set qt := zmodPolyTrim p q
  set d := qt.length - 1
  have hqt_P : listToPoly qt = P := listToPoly_zmodPolyTrim p q
  have hqt_ne0 : listToPoly qt ≠ 0 := by rw [hqt_P]; exact hP0
  have hd_eq : d = P.natDegree := (natDegree_listToPoly_eq p q).symm
  set l := (List.range (p ^ d)).filter fun m =>
    decide (zmodPolyMod p (zmodPolySub p (zmodPolyMul p a (natToZModDigits p d m)) [1]) qt = [])
  by_cases ha0 : AdjoinRoot.mk P (listToPoly a) = 0
  · have hl_empty : l = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro m hm
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
      have hdvd : P ∣ listToPoly (zmodPolySub p (zmodPolyMul p a (natToZModDigits p d m)) [1]) := by
        rw [← hqt_P, ← zmodPolyMod_eq_nil_iff_dvd p _ qt hqt_ne0]
        exact hm.2
      have hmk1 : AdjoinRoot.mk P (listToPoly a) *
          AdjoinRoot.mk P (listToPoly (natToZModDigits p d m)) - 1 = 0 := by
        rw [← map_mul, ← listToPoly_zmodPolyMul,
          show (1 : AdjoinRoot P) = AdjoinRoot.mk P (listToPoly [1]) by simp [listToPoly],
          ← map_sub, ← listToPoly_zmodPolySub, AdjoinRoot.mk_eq_zero]
        exact hdvd
      rw [ha0, zero_mul, zero_sub, neg_eq_zero] at hmk1
      exact one_ne_zero hmk1
    rw [hl_empty]
    change (AdjoinRoot.mk P) (listToPoly ([] : List (ZMod p))) = ((AdjoinRoot.mk P) (listToPoly a))⁻¹
    rw [show listToPoly ([] : List (ZMod p)) = 0 from rfl, map_zero, ha0, inv_zero]
  · have hex_inv : ∃ m < p ^ d,
        zmodPolyMod p (zmodPolySub p (zmodPolyMul p a (natToZModDigits p d m)) [1]) qt = [] := by
      let y := (AdjoinRoot.mk P (listToPoly a))⁻¹
      obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective y
      have hf_mod : AdjoinRoot.mk P (f %ₘ P) = y := by
        rw [← hf, AdjoinRoot.mk_eq_mk]
        have hadd := Polynomial.modByMonic_add_div f P
        have heq : f %ₘ P - f = -(P * (f /ₘ P)) := by
          nth_rw 2 [← hadd]
          ring
        rw [heq]
        exact dvd_neg.mpr (dvd_mul_right P _)
      have hdeg_f : (f %ₘ P).natDegree < d := by
        rw [hd_eq]
        exact Polynomial.natDegree_modByMonic_lt f h.1 hP1
      obtain ⟨m, hm_lt, hm_eq⟩ := exists_natToZModDigits p (f %ₘ P) hdeg_f
      refine ⟨m, hm_lt, ?_⟩
      rw [zmodPolyMod_eq_nil_iff_dvd p _ qt hqt_ne0, hqt_P,
        listToPoly_zmodPolySub, listToPoly_zmodPolyMul, hm_eq,
        show listToPoly [1] = (1 : Polynomial (ZMod p)) by simp [listToPoly],
        ← AdjoinRoot.mk_eq_zero, map_sub, map_mul, hf_mod,
        mul_inv_cancel₀ ha0, map_one, sub_self]
    have hl_ne : l ≠ [] := by
      obtain ⟨m, hm_lt, hm_ok⟩ := hex_inv
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hm_lt, decide_eq_true hm_ok⟩)
    cases hl : l with
    | nil => exact absurd hl hl_ne
    | cons m ms =>
      have hm_mem : m ∈ l := by simp [hl]
      rw [List.mem_filter, decide_eq_true_eq] at hm_mem
      have hmk1 : AdjoinRoot.mk P (listToPoly a) *
          AdjoinRoot.mk P (listToPoly (natToZModDigits p d m)) = 1 := by
        rw [← sub_eq_zero, ← map_mul, ← listToPoly_zmodPolyMul,
          show (1 : AdjoinRoot P) = AdjoinRoot.mk P (listToPoly [1]) by simp [listToPoly],
          ← map_sub, ← listToPoly_zmodPolySub, AdjoinRoot.mk_eq_zero,
          ← hqt_P, ← zmodPolyMod_eq_nil_iff_dvd p _ qt hqt_ne0]
        exact hm_mem.2
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      exact eq_inv_of_mul_eq_one_right hmk1

def finExtFieldOps (p : ℕ) [NeZero p] (q : List (ZMod p)) : FieldOps (List (ZMod p)) where
  zero := []
  one := [1]
  add := zmodPolyAdd p
  neg := zmodPolyNeg p
  sub := zmodPolySub p
  mul a b := zmodPolyMod p (zmodPolyMul p a b) q
  inv := zmodPolyInv p q
  eqZero a := decide (zmodPolyMod p a q = [])

private lemma finExtFieldOpsHom (p : ℕ) [Fact p.Prime] {q : List (ZMod p)} (h : ValidFinExtPoly q) :
    have : Fact (Irreducible (listToPoly q)) := ⟨h.2.2⟩
    FieldOpsHom (finExtFieldOps p q) (fun cs => AdjoinRoot.mk (listToPoly q) (listToPoly cs)) := by
  have : Fact (Irreducible (listToPoly q)) := ⟨h.2.2⟩
  let P := listToPoly q
  have hP0 : P ≠ 0 := h.1.ne_zero
  have hmk_mod : ∀ a : List (ZMod p),
      AdjoinRoot.mk P (listToPoly (zmodPolyMod p a q)) = AdjoinRoot.mk P (listToPoly a) := by
    intro a
    symm
    rw [AdjoinRoot.mk_eq_mk]
    exact zmodPolyMod_dvd_sub p a q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [finExtFieldOps, show listToPoly ([] : List (ZMod p)) = 0 from rfl]
  · simp [finExtFieldOps, show listToPoly ([1] : List (ZMod p)) = 1 from by simp [listToPoly]]
  · intro a b
    dsimp only [finExtFieldOps]
    rw [listToPoly_zmodPolyAdd, map_add]
  · intro a
    dsimp only [finExtFieldOps]
    rw [listToPoly_zmodPolyNeg, map_neg]
  · intro a b
    dsimp only [finExtFieldOps]
    rw [listToPoly_zmodPolySub, map_sub]
  · intro a b
    dsimp only [finExtFieldOps]
    rw [hmk_mod, listToPoly_zmodPolyMul, map_mul]
  · exact zmodPolyInv_spec p h
  · intro a
    dsimp only [finExtFieldOps]
    rw [decide_eq_true_eq, zmodPolyMod_eq_nil_iff_dvd p a q hP0, AdjoinRoot.mk_eq_zero]

section FinExtComputable

lemma computable_list_zmod_eq_bool (p : ℕ) [NeZero p] :
    Computable (fun t : List (ZMod p) × List (ZMod p) => decide (t.1 = t.2)) :=
  (Primrec.eq.decide.to_comp.comp
    ((Computable.encode : Computable (Encodable.encode : List (ZMod p) → ℕ)).comp Computable.fst)
    ((Computable.encode : Computable (Encodable.encode : List (ZMod p) → ℕ)).comp Computable.snd)).of_eq
    fun t => by simp [Encodable.encode_inj]

private lemma computable_zmodPolyTrim (p : ℕ) [NeZero p] :
    Computable (zmodPolyTrim p) := by
  let Q := List (ZMod p) × ZMod p × List (ZMod p)
  have hzero : Computable (fun _ : List (ZMod p) => ([] : List (ZMod p))) := Computable.const []
  have hq22 : Computable (fun q : Q => q.2.2) :=
    (Computable.snd : Computable (fun s : ZMod p × List (ZMod p) => s.2)).comp Computable.snd
  have hq21 : Computable (fun q : Q => q.2.1) :=
    (Computable.fst : Computable (fun s : ZMod p × List (ZMod p) => s.1)).comp Computable.snd
  have hcond := Primrec.and.to_comp.comp
    ((computable_list_zmod_eq_bool p).comp (Computable.pair hq22 (Computable.const ([] : List (ZMod p)))))
    ((computable_of_fintype (fun c : ZMod p => decide (c = 0))).comp hq21)
  have hcons := Computable.list_cons.comp hq21 hq22
  have hstep := Computable.cond hcond (Computable.const ([] : List (ZMod p))) hcons
  refine (computable_list_foldr _ (Computable.id : Computable (fun cs : List (ZMod p) => cs))
    hzero hstep).of_eq fun cs => ?_
  dsimp only [zmodPolyTrim]
  congr 1
  funext c acc
  by_cases h1 : acc = [] <;> by_cases h2 : c = 0 <;> simp [h1, h2]

private lemma computable_nat_max {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => max (f a) (g a)) :=
  (computable_ite (Primrec.nat_le.decide.to_comp.comp hf hg) hg hf).of_eq fun a => by
    by_cases h : f a ≤ g a <;> simp [h, Nat.le_of_not_ge]

lemma computable_zmodPolyAdd (p : ℕ) [NeZero p] :
    Computable (fun t : List (ZMod p) × List (ZMod p) => zmodPolyAdd p t.1 t.2) := by
  let T := List (ZMod p) × List (ZMod p)
  have hmax : Computable (fun t : T => max t.1.length t.2.length) :=
    computable_nat_max (Computable.list_length.comp Computable.fst)
      (Computable.list_length.comp Computable.snd)
  have ht1 : Computable (fun s : T × ℕ => s.1.1) :=
    (Computable.fst : Computable (fun t : T => t.1)).comp Computable.fst
  have ht2 : Computable (fun s : T × ℕ => s.1.2) :=
    (Computable.snd : Computable (fun t : T => t.2)).comp Computable.fst
  have ha := computable_list_getD ht1 Computable.snd (Computable.const (0 : ZMod p))
  have hb := computable_list_getD ht2 Computable.snd (Computable.const (0 : ZMod p))
  have hadd := (computable_of_fintype (fun q : ZMod p × ZMod p => q.1 + q.2)).comp (Computable.pair ha hb)
  exact (computable_list_map _ (computable_list_range.comp hmax) hadd).of_eq fun _ => rfl

lemma computable_zmodPolyNeg (p : ℕ) [NeZero p] :
    Computable (zmodPolyNeg p) :=
  (computable_list_map _ (Computable.id : Computable (fun a : List (ZMod p) => a))
    ((computable_of_fintype (Neg.neg : ZMod p → ZMod p)).comp Computable.snd)).of_eq fun _ => rfl

lemma computable_zmodPolySub (p : ℕ) [NeZero p] :
    Computable (fun t : List (ZMod p) × List (ZMod p) => zmodPolySub p t.1 t.2) := by
  let T := List (ZMod p) × List (ZMod p)
  have hmax : Computable (fun t : T => max t.1.length t.2.length) :=
    computable_nat_max (Computable.list_length.comp Computable.fst)
      (Computable.list_length.comp Computable.snd)
  have ht1 : Computable (fun s : T × ℕ => s.1.1) :=
    (Computable.fst : Computable (fun t : T => t.1)).comp Computable.fst
  have ht2 : Computable (fun s : T × ℕ => s.1.2) :=
    (Computable.snd : Computable (fun t : T => t.2)).comp Computable.fst
  have ha := computable_list_getD ht1 Computable.snd (Computable.const (0 : ZMod p))
  have hb := computable_list_getD ht2 Computable.snd (Computable.const (0 : ZMod p))
  have hsub := (computable_of_fintype (fun q : ZMod p × ZMod p => q.1 - q.2)).comp (Computable.pair ha hb)
  exact (computable_list_map _ (computable_list_range.comp hmax) hsub).of_eq fun _ => rfl

lemma computable_zmodPolyMul (p : ℕ) [NeZero p] :
    Computable (fun t : List (ZMod p) × List (ZMod p) => zmodPolyMul p t.1 t.2) := by
  let Q := (List (ZMod p) × List (ZMod p)) × ZMod p × List (ZMod p)
  have hb : Computable (fun q : Q => q.1.2) :=
    (Computable.snd : Computable (fun t : List (ZMod p) × List (ZMod p) => t.2)).comp Computable.fst
  have hc : Computable (fun q : Q => q.2.1) :=
    (Computable.fst : Computable (fun s : ZMod p × List (ZMod p) => s.1)).comp Computable.snd
  have hacc : Computable (fun q : Q => q.2.2) :=
    (Computable.snd : Computable (fun s : ZMod p × List (ZMod p) => s.2)).comp Computable.snd
  have hmul_b := computable_list_map _ hb
    ((computable_of_fintype (fun s : ZMod p × ZMod p => s.1 * s.2)).comp
      (Computable.pair (hc.comp Computable.fst) Computable.snd))
  have hstep := (computable_zmodPolyAdd p).comp
    (Computable.pair hmul_b (Computable.list_cons.comp (Computable.const (0 : ZMod p)) hacc))
  exact (computable_list_foldr _ Computable.fst (Computable.const ([] : List (ZMod p))) hstep).of_eq
    fun _ => rfl

private lemma computable_zmodPolyModStep (p : ℕ) [NeZero p] :
    Computable (fun t : List (ZMod p) × List (ZMod p) => zmodPolyModStep p t.1 t.2) := by
  let T := List (ZMod p) × List (ZMod p)
  have hqt : Computable (fun t : T => t.1) := Computable.fst
  have hrt : Computable (fun t : T => zmodPolyTrim p t.2) :=
    (computable_zmodPolyTrim p).comp Computable.snd
  have hcond1 := (computable_list_zmod_eq_bool p).comp
    (Computable.pair hqt (Computable.const ([] : List (ZMod p))))
  have hcond2 := Primrec.nat_lt.decide.to_comp.comp
    (Computable.list_length.comp hrt) (Computable.list_length.comp hqt)
  have hcond := Primrec.or.to_comp.comp hcond1 hcond2
  have hk := Primrec.nat_sub.to_comp.comp
    (Computable.list_length.comp hrt) (Computable.list_length.comp hqt)
  have hrt_last := computable_list_getLastD hrt (Computable.const (0 : ZMod p))
  have hqt_last := computable_list_getLastD hqt (Computable.const (0 : ZMod p))
  have hc := (computable_of_fintype (fun q : ZMod p × ZMod p => q.1 * q.2⁻¹)).comp
    (Computable.pair hrt_last hqt_last)
  have hrep := computable_list_replicate hk (Computable.const (0 : ZMod p))
  have hscaled := computable_list_map _ hqt
    ((computable_of_fintype (fun q : ZMod p × ZMod p => q.1 * q.2)).comp
      (Computable.pair (hc.comp Computable.fst) Computable.snd))
  have hsub := (computable_zmodPolySub p).comp
    (Computable.pair hrt (Computable.list_append.comp hrep hscaled))
  have helse := (computable_zmodPolyTrim p).comp hsub
  refine (Computable.cond hcond hrt helse).of_eq fun t => ?_
  dsimp only [zmodPolyModStep]
  by_cases h : t.1 = [] ∨ (zmodPolyTrim p t.2).length < t.1.length
  · rw [ite_eq_left h]
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  · rw [ite_eq_right h]
    have h1 : t.1 ≠ [] := fun hc => h (Or.inl hc)
    have h2 : ¬ (zmodPolyTrim p t.2).length < t.1.length := fun hc => h (Or.inr hc)
    simp [h1, h2]

lemma computable_zmodPolyMod (p : ℕ) [NeZero p] :
    Computable (fun t : List (ZMod p) × List (ZMod p) => zmodPolyMod p t.1 t.2) := by
  let T := List (ZMod p) × List (ZMod p)
  have ha : Computable (fun t : T => t.1) := Computable.fst
  have hqt : Computable (fun t : T => zmodPolyTrim p t.2) :=
    (computable_zmodPolyTrim p).comp Computable.snd
  have hcond := (computable_list_zmod_eq_bool p).comp
    (Computable.pair hqt (Computable.const ([] : List (ZMod p))))
  have hinit := (computable_zmodPolyTrim p).comp ha
  have hstep : Computable₂ (fun (t : T) (acc : ℕ × List (ZMod p)) =>
      zmodPolyModStep p (zmodPolyTrim p t.2) acc.2) :=
    ((computable_zmodPolyModStep p).comp
      (Computable.pair (hqt.comp Computable.fst)
        ((Computable.snd : Computable (fun s : ℕ × List (ZMod p) => s.2)).comp Computable.snd))).to₂
  have hrec := Computable.nat_rec (Computable.list_length.comp ha) hinit hstep
  refine (Computable.cond hcond ha hrec).of_eq fun t => ?_
  dsimp only [zmodPolyMod]
  by_cases h : zmodPolyTrim p t.2 = []
  · simp [h]
  · simp only [h, decide_false, Bool.cond_false]
    induction t.1.length with
    | zero => rfl
    | succ k ih => exact congrArg (zmodPolyModStep p (zmodPolyTrim p t.2)) ih

private lemma computable_natToZModDigits (p : ℕ) [NeZero p] :
    Computable (fun t : ℕ × ℕ => natToZModDigits p t.1 t.2) := by
  have hrng := computable_list_range.comp (Computable.fst : Computable (fun t : ℕ × ℕ => t.1))
  have hpow := computable_nat_pow (Computable.const p)
    (Computable.snd : Computable (fun s : (ℕ × ℕ) × ℕ => s.2))
  have hdiv := Primrec.nat_div.to_comp.comp
    ((Computable.snd : Computable (fun t : ℕ × ℕ => t.2)).comp
      (Computable.fst : Computable (fun s : (ℕ × ℕ) × ℕ => s.1))) hpow
  have hmod := Primrec.nat_mod.to_comp.comp hdiv (Computable.const p)
  let tbl : List (ZMod p) := (List.range p).map (fun k : ℕ => (k : ZMod p))
  have hcast := computable_list_getD (Computable.const tbl) hmod (Computable.const (0 : ZMod p))
  refine (computable_list_map _ hrng hcast).of_eq fun t => ?_
  dsimp only [natToZModDigits]
  refine List.map_congr_left fun i _ => ?_
  have hlt : (t.2 / p ^ i) % p < p := Nat.mod_lt _ (NeZero.pos p)
  simp [tbl, List.getD_eq_getElem?_getD, List.getElem?_range hlt, ZMod.natCast_mod]

private lemma computable_zmodPolyAdd_comp {α : Type*} [Primcodable α] (p : ℕ) [NeZero p]
    {f g : α → List (ZMod p)} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => zmodPolyAdd p (f a) (g a)) :=
  ((computable_zmodPolyAdd p).comp (Computable.pair hf hg)).of_eq fun _ => rfl

private lemma computable_zmodPolySub_comp {α : Type*} [Primcodable α] (p : ℕ) [NeZero p]
    {f g : α → List (ZMod p)} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => zmodPolySub p (f a) (g a)) :=
  ((computable_zmodPolySub p).comp (Computable.pair hf hg)).of_eq fun _ => rfl

private lemma computable_zmodPolyMul_comp {α : Type*} [Primcodable α] (p : ℕ) [NeZero p]
    {f g : α → List (ZMod p)} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => zmodPolyMul p (f a) (g a)) :=
  ((computable_zmodPolyMul p).comp (Computable.pair hf hg)).of_eq fun _ => rfl

private lemma computable_zmodPolyMod_comp {α : Type*} [Primcodable α] (p : ℕ) [NeZero p]
    {f g : α → List (ZMod p)} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => zmodPolyMod p (f a) (g a)) :=
  ((computable_zmodPolyMod p).comp (Computable.pair hf hg)).of_eq fun _ => rfl

private lemma computable_natToZModDigits_comp {α : Type*} [Primcodable α] (p : ℕ) [NeZero p]
    {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => natToZModDigits p (f a) (g a)) :=
  ((computable_natToZModDigits p).comp (Computable.pair hf hg)).of_eq fun _ => rfl

private lemma list_all_eq_not_any_not {α : Type*} (l : List α) (f : α → Bool) :
    l.all f = !(l.any fun x => !(f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private def validFinExtCheckCand (p : ℕ) [NeZero p] (q : List (ZMod p)) (m : ℕ) : Bool :=
  let qt := zmodPolyTrim p q
  let d := qt.length - 1
  let cs := zmodPolyTrim p (natToZModDigits p (d / 2 + 1) m)
  decide (2 ≤ cs.length) &&
    (decide (cs.length - 1 ≤ d / 2) &&
      (decide (cs.getLastD 0 = 1) && decide (zmodPolyMod p qt cs = [])))

private lemma computable_validFinExtCheckCand (p : ℕ) [NeZero p] :
    Computable (fun t : List (ZMod p) × ℕ => validFinExtCheckCand p t.1 t.2) := by
  let S := List (ZMod p) × ℕ
  have hqt : Computable (fun t : S => zmodPolyTrim p t.1) :=
    (computable_zmodPolyTrim p).comp (Computable.fst : Computable (fun t : S => t.1))
  have hd : Computable (fun t : S => (zmodPolyTrim p t.1).length - 1) :=
    Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hqt) (Computable.const 1)
  have hhalf : Computable (fun t : S => ((zmodPolyTrim p t.1).length - 1) / 2) :=
    Primrec.nat_div.to_comp.comp hd (Computable.const 2)
  have hcs : Computable (fun t : S =>
      zmodPolyTrim p (natToZModDigits p (((zmodPolyTrim p t.1).length - 1) / 2 + 1) t.2)) :=
    (computable_zmodPolyTrim p).comp
      (computable_natToZModDigits_comp p (Computable.succ.comp hhalf)
        (Computable.snd : Computable (fun t : S => t.2)))
  have hcsLen := Computable.list_length.comp hcs
  have hcsLast := computable_list_getLastD hcs (Computable.const (0 : ZMod p))
  have hb1 := Primrec.nat_le.decide.to_comp.comp (Computable.const 2) hcsLen
  have hb2 := Primrec.nat_le.decide.to_comp.comp
    (Primrec.nat_sub.to_comp.comp hcsLen (Computable.const 1)) hhalf
  have hb3 := (computable_of_fintype (fun c : ZMod p => decide (c = 1))).comp hcsLast
  have hb4 := (computable_list_zmod_eq_bool p).comp
    (Computable.pair (computable_zmodPolyMod_comp p hqt hcs) (Computable.const ([] : List (ZMod p))))
  exact (Primrec.and.to_comp.comp hb1
    (Primrec.and.to_comp.comp hb2 (Primrec.and.to_comp.comp hb3 hb4))).of_eq fun _ => rfl

private lemma validFinExtPolyBool_eq_check (p : ℕ) [NeZero p] (q : List (ZMod p)) :
    validFinExtPolyBool p q =
      (if decide (2 ≤ (zmodPolyTrim p q).length) && decide ((zmodPolyTrim p q).getLastD 0 = 1) then
        !((List.range (p ^ (((zmodPolyTrim p q).length - 1) / 2 + 1))).any
            (validFinExtCheckCand p q))
      else false) := by
  dsimp only [validFinExtPolyBool]
  by_cases hm : 2 ≤ (zmodPolyTrim p q).length ∧ (zmodPolyTrim p q).getLastD 0 = 1
  · have h1 : decide (2 ≤ (zmodPolyTrim p q).length ∧ (zmodPolyTrim p q).getLastD 0 = 1) = true :=
      decide_eq_true hm
    have h2 : (decide (2 ≤ (zmodPolyTrim p q).length) && decide ((zmodPolyTrim p q).getLastD 0 = 1)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm.1, decide_eq_true hm.2⟩
    rw [ite_eq_left h1, ite_eq_left h2, list_all_eq_not_any_not]
    congr 2
    funext m
    dsimp only [validFinExtCheckCand]
    generalize zmodPolyTrim p q = qt
    generalize zmodPolyTrim p (natToZModDigits p ((qt.length - 1) / 2 + 1) m) = cs
    by_cases ha : 2 ≤ cs.length <;>
      by_cases hb : cs.length - 1 ≤ (qt.length - 1) / 2 <;>
      by_cases hc : cs.getLastD 0 = 1 <;>
      by_cases hd : zmodPolyMod p qt cs = [] <;>
      simp [ha, hb, hd]
  · have h1 : decide (2 ≤ (zmodPolyTrim p q).length ∧ (zmodPolyTrim p q).getLastD 0 = 1) = false :=
      decide_eq_false hm
    have h2 : (decide (2 ≤ (zmodPolyTrim p q).length) && decide ((zmodPolyTrim p q).getLastD 0 = 1)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact Classical.not_and_iff_not_or_not.mp hm
    rw [ite_eq_right (Bool.eq_false_iff.mp h1), ite_eq_right (Bool.eq_false_iff.mp h2)]

private lemma computable_validFinExtPolyBool (p : ℕ) [NeZero p] :
    Computable (validFinExtPolyBool p) := by
  have hqt : Computable (fun q : List (ZMod p) => zmodPolyTrim p q) := computable_zmodPolyTrim p
  have hlen := Computable.list_length.comp hqt
  have hlast := computable_list_getLastD hqt (Computable.const (0 : ZMod p))
  have hmon := Primrec.and.to_comp.comp
    (Primrec.nat_le.decide.to_comp.comp (Computable.const 2) hlen)
    ((computable_of_fintype (fun c : ZMod p => decide (c = 1))).comp hlast)
  have hdegBound : Computable (fun q : List (ZMod p) => ((zmodPolyTrim p q).length - 1) / 2 + 1) :=
    Computable.succ.comp
      (Primrec.nat_div.to_comp.comp
        (Primrec.nat_sub.to_comp.comp hlen (Computable.const 1))
        (Computable.const 2))
  have hrng := computable_list_range.comp (computable_nat_pow (Computable.const p) hdegBound)
  have hany := computable_list_any (fun t : List (ZMod p) × ℕ => validFinExtCheckCand p t.1 t.2)
    hrng (computable_validFinExtCheckCand p)
  have hall := Primrec.not.to_comp.comp hany
  exact (computable_ite hmon hall (Computable.const false)).of_eq fun q =>
    (validFinExtPolyBool_eq_check p q).symm

private def zmodPolyInvPred (p : ℕ) [NeZero p] (t : List (ZMod p) × List (ZMod p)) (m : ℕ) : Bool :=
  let qt := zmodPolyTrim p t.1
  let d := qt.length - 1
  decide (zmodPolyMod p (zmodPolySub p (zmodPolyMul p t.2 (natToZModDigits p d m)) [1]) qt = [])

private lemma computable_zmodPolyInvPred (p : ℕ) [NeZero p] :
    Computable (fun s : (List (ZMod p) × List (ZMod p)) × ℕ => zmodPolyInvPred p s.1 s.2) := by
  let T := List (ZMod p) × List (ZMod p)
  have hsfst : Computable (fun s : T × ℕ => s.1) := Computable.fst
  have hssnd : Computable (fun s : T × ℕ => s.2) := Computable.snd
  have hqt : Computable (fun s : T × ℕ => zmodPolyTrim p s.1.1) :=
    (computable_zmodPolyTrim p).comp ((Computable.fst : Computable (fun t : T => t.1)).comp hsfst)
  have hd : Computable (fun s : T × ℕ => (zmodPolyTrim p s.1.1).length - 1) :=
    Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hqt) (Computable.const 1)
  have hdig := computable_natToZModDigits_comp p hd hssnd
  have ha : Computable (fun s : T × ℕ => s.1.2) :=
    (Computable.snd : Computable (fun t : T => t.2)).comp hsfst
  have hmul := computable_zmodPolyMul_comp p ha hdig
  have hsub := computable_zmodPolySub_comp p hmul (Computable.const ([1] : List (ZMod p)))
  have hmod := computable_zmodPolyMod_comp p hsub hqt
  exact ((computable_list_zmod_eq_bool p).comp
    (Computable.pair hmod (Computable.const ([] : List (ZMod p))))).of_eq fun _ => rfl

lemma computable_zmodPolyInv (p : ℕ) [NeZero p] :
    Computable (fun t : List (ZMod p) × List (ZMod p) => zmodPolyInv p t.1 t.2) := by
  let T := List (ZMod p) × List (ZMod p)
  have hqt : Computable (fun t : T => zmodPolyTrim p t.1) := (computable_zmodPolyTrim p).comp Computable.fst
  have hd : Computable (fun t : T => (zmodPolyTrim p t.1).length - 1) :=
    Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hqt) (Computable.const 1)
  have hrng := computable_list_range.comp (computable_nat_pow (Computable.const p) hd)
  have hfilt := computable_list_filter (fun s : T × ℕ => zmodPolyInvPred p s.1 s.2)
    hrng (computable_zmodPolyInvPred p)
  have hdig := computable_natToZModDigits_comp p
    (hd.comp (Computable.fst : Computable (fun s : T × ℕ => s.1)))
    (Computable.snd : Computable (fun s : T × ℕ => s.2))
  have hmapped := computable_list_map _ hfilt hdig
  have hres := computable_list_getD hmapped (Computable.const 0) (Computable.const ([] : List (ZMod p)))
  refine hres.of_eq fun t => ?_
  dsimp only [zmodPolyInv]
  have hget : ∀ (l : List ℕ) (f : ℕ → List (ZMod p)),
      (l.map f).getD 0 [] = (l.head?.map f).getD [] := by
    intro l f
    cases l with
    | nil => rfl
    | cons _ _ => rfl
  rw [hget]
  rfl

lemma computablePred_validFinExtPoly (p : ℕ) [Fact p.Prime] :
    ComputablePred (fun q : List (ZMod p) => ValidFinExtPoly q) :=
  computablePred_of_bool (computable_validFinExtPolyBool p) (validFinExtPolyBool_eq_true_iff p)

def compFieldOpsFinExt (p : ℕ) [Fact p.Prime] : CompFieldOps (List (ZMod p)) (List (ZMod p)) where
  ops := finExtFieldOps p
  computable_zero := Computable.const []
  computable_one := Computable.const [1]
  computable_add := (computable_zmodPolyAdd p).comp Computable.snd
  computable_neg := (computable_zmodPolyNeg p).comp Computable.snd
  computable_sub := (computable_zmodPolySub p).comp Computable.snd
  computable_mul := (computable_zmodPolyMod p).comp
    (Computable.pair ((computable_zmodPolyMul p).comp Computable.snd) Computable.fst)
  computable_inv := (computable_zmodPolyInv p).comp Computable.id
  computable_eqZero := (computable_list_zmod_eq_bool p).comp
    (Computable.pair
      ((computable_zmodPolyMod p).comp (Computable.pair Computable.snd Computable.fst))
      (Computable.const ([] : List (ZMod p))))

end FinExtComputable

end FinExtFieldOpsSection

/-! ### 6. Semantic Bridge for the Uniform Homogeneous Engine -/

section HomogEngineSemantics

private lemma wordsOfLen_length (m n : ℕ) : (wordsOfLen m n).length = m ^ n := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_range, Nat.pow_succ, mul_comm]

lemma mem_wordsOfLen_iff_hub (m n : ℕ) (w : List ℕ) :
    w ∈ wordsOfLen m n ↔ w.length = n ∧ ∀ x ∈ w, x < m := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons a w =>
      simp only [wordsOfLen, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a', ha', w', hw', rfl, rfl⟩
        rw [ih] at hw'
        exact ⟨hw'.1, ha', hw'.2⟩
      · rintro ⟨hlen, ha, hw⟩
        exact ⟨a, ha, w, (ih w).mpr ⟨hlen, hw⟩, rfl, rfl⟩

private lemma wordsOfLen_nodup (m n : ℕ) : (wordsOfLen m n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen]
    refine List.nodup_flatMap.mpr ⟨fun a _ => ih.map fun _ _ h => (List.cons.inj h).2, ?_⟩
    refine List.Pairwise.imp (fun {a b} hab => ?_) List.nodup_range
    intro w hw1 hw2
    simp only [List.mem_map] at hw1 hw2
    rcases hw1 with ⟨w1, _, rfl⟩
    rcases hw2 with ⟨w2, _, h2⟩
    exact hab (List.cons.inj h2).1.symm

def weightSum (ws : List ℕ) (u : List ℕ) : ℕ :=
  (u.map fun i => ws.getD i 0).sum

@[simp]
private lemma weightSum_nil (ws : List ℕ) : weightSum ws [] = 0 := rfl

@[simp]
private lemma weightSum_cons (ws : List ℕ) (i : ℕ) (u : List ℕ) :
    weightSum ws (i :: u) = ws.getD i 0 + weightSum ws u := by
  simp [weightSum]

private lemma wordsOfWeightTable_length (ws : List ℕ) (n : ℕ) :
    (wordsOfWeightTable ws n).length = n + 1 := by
  induction n with
  | zero => simp [wordsOfWeightTable]
  | succ n ih => simp [wordsOfWeightTable, wordsOfWeightStep, ih]

private lemma wordsOfWeightTable_prefix (ws : List ℕ) (n k : ℕ) (hk : k ≤ n) :
    (wordsOfWeightTable ws n).getD k [] = wordsOfWeight ws k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hk_le : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hlen : k < (wordsOfWeightTable ws n).length := by
        rw [wordsOfWeightTable_length]; omega
      change (wordsOfWeightStep ws n (wordsOfWeightTable ws n)).getD k [] = wordsOfWeight ws k
      dsimp only [wordsOfWeightStep]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
        ← List.getD_eq_getElem?_getD]
      exact ih hk_le
    · rfl

lemma wordsOfWeight_mem_iff (ws : List ℕ) (hpos : ∀ w ∈ ws, 1 ≤ w) (n : ℕ) (u : List ℕ) :
    u ∈ wordsOfWeight ws n ↔ (∀ i ∈ u, i < ws.length) ∧ weightSum ws u = n := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    cases n with
    | zero =>
      change u ∈ ([[]] : List (List ℕ)) ↔ (∀ i ∈ u, i < ws.length) ∧ weightSum ws u = 0
      cases u with
      | nil => simp [weightSum]
      | cons i u =>
        simp only [List.mem_singleton, List.cons_ne_nil, false_iff, not_and]
        intro hi
        have hil : i < ws.length := hi i (by simp)
        have hwi : 1 ≤ ws.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
          exact hpos _ (List.getElem_mem hil)
        rw [weightSum_cons]
        omega
    | succ n =>
      have htab : wordsOfWeight ws (n + 1) =
          (List.range ws.length).flatMap fun i =>
            let wi := ws.getD i 0
            if decide (1 ≤ wi) && decide (wi ≤ n + 1) then
              ((wordsOfWeightTable ws n).getD (n + 1 - wi) []).map (i :: ·)
            else [] := by
        change (wordsOfWeightStep ws n (wordsOfWeightTable ws n)).getD (n + 1) [] = _
        dsimp only [wordsOfWeightStep]
        have hlen := wordsOfWeightTable_length ws n
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      rw [htab, List.mem_flatMap]
      cases u with
      | nil =>
        simp only [List.mem_range]
        constructor
        · rintro ⟨i, _, hmem⟩
          split_ifs at hmem <;> simp at hmem
        · intro ⟨_, h0⟩
          simp [weightSum] at h0
      | cons i u =>
        simp only [List.mem_range, List.mem_cons, forall_eq_or_imp, weightSum_cons]
        constructor
        · rintro ⟨i', hi', hmem⟩
          split_ifs at hmem with hcond
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases List.mem_map.mp hmem with ⟨v, hv, heq⟩
            rcases List.cons.inj heq with ⟨rfl, rfl⟩
            rw [wordsOfWeightTable_prefix ws n _ (by omega)] at hv
            have hlt_n : n + 1 - ws.getD i' 0 < n + 1 := by omega
            obtain ⟨huv, hsum⟩ := (ih _ hlt_n v).mp hv
            exact ⟨⟨hi', huv⟩, by omega⟩
          · simp at hmem
        · rintro ⟨⟨hi, hu⟩, hsum⟩
          refine ⟨i, hi, ?_⟩
          have hwi1 : 1 ≤ ws.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hpos _ (List.getElem_mem hi)
          have hwi_le : ws.getD i 0 ≤ n + 1 := by omega
          rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hwi1, decide_eq_true hwi_le⟩),
            List.mem_map, wordsOfWeightTable_prefix ws n _ (by omega)]
          exact ⟨u, (ih _ (by omega) u).mpr ⟨hu, by omega⟩, rfl⟩

lemma wordsOfWeight_nodup (ws : List ℕ) (_hpos : ∀ w ∈ ws, 1 ≤ w) (n : ℕ) :
    (wordsOfWeight ws n).Nodup := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [wordsOfWeight, wordsOfWeightTable]
    | succ n =>
      have htab : wordsOfWeight ws (n + 1) =
          (List.range ws.length).flatMap fun i =>
            let wi := ws.getD i 0
            if decide (1 ≤ wi) && decide (wi ≤ n + 1) then
              ((wordsOfWeightTable ws n).getD (n + 1 - wi) []).map (i :: ·)
            else [] := by
        change (wordsOfWeightStep ws n (wordsOfWeightTable ws n)).getD (n + 1) [] = _
        dsimp only [wordsOfWeightStep]
        have hlen := wordsOfWeightTable_length ws n
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      rw [htab, List.nodup_flatMap]
      constructor
      · intro i hi
        dsimp only
        split_ifs with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rw [wordsOfWeightTable_prefix ws n _ (by omega)]
          exact (ih _ (by omega)).map fun _ _ h => (List.cons.inj h).2
        · simp
      · refine List.Pairwise.imp (fun {i j} hij => ?_) List.nodup_range
        intro u hu1 hu2
        dsimp only at hu1 hu2
        split_ifs at hu1
        · split_ifs at hu2
          · rcases List.mem_map.mp hu1 with ⟨u1, _, rfl⟩
            rcases List.mem_map.mp hu2 with ⟨u2, _, heq⟩
            exact hij (List.cons.inj heq).1.symm
          · simp at hu2
        · simp at hu1

def ithWordFin (m n : ℕ) (i : Fin (m ^ n)) : List (Fin m) :=
  ((wordsOfLen m n)[i.1]'(by rw [wordsOfLen_length]; exact i.isLt)).pmap
    (fun a ha => ⟨a, ha⟩)
    (fun a ha => ((mem_wordsOfLen_iff_hub m n _).mp (List.getElem_mem _)).2 a ha)

private lemma ithWordFin_map_val (m n : ℕ) (i : Fin (m ^ n)) :
    (ithWordFin m n i).map Fin.val = (wordsOfLen m n)[i.1]'(by rw [wordsOfLen_length]; exact i.isLt) := by
  dsimp only [ithWordFin]
  rw [List.map_pmap]
  simp

private lemma ithWordFin_length (m n : ℕ) (i : Fin (m ^ n)) : (ithWordFin m n i).length = n := by
  have h := congrArg List.length (ithWordFin_map_val m n i)
  rw [List.length_map] at h
  rw [h]
  exact ((mem_wordsOfLen_iff_hub m n _).mp (List.getElem_mem _)).1

private lemma exists_ithWordFin_of_length {m n : ℕ} (w : List (Fin m)) (hw : w.length = n) :
    ∃ i : Fin (m ^ n), ithWordFin m n i = w := by
  have hmem : w.map Fin.val ∈ wordsOfLen m n :=
    (mem_wordsOfLen_iff_hub m n _).mpr ⟨by simp [hw], fun x hx => by
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.isLt⟩
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨k, by rw [← wordsOfLen_length]; exact hk⟩, ?_⟩
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [ithWordFin_map_val]
  exact hget

private lemma coeff_liftWordFin {K : Type*} [CommRing K] (m : ℕ) (u : List ℕ) (w : List (Fin m)) :
    coeff w (liftWordFin (K := K) m u) =
      if (∀ x ∈ u, x < m) ∧ w.map Fin.val = u then 1 else 0 := by
  by_cases hu : ∀ x ∈ u, x < m
  · have hlist : ∃ u' : List (Fin m), u'.map Fin.val = u ∧
        liftWordFin (K := K) m u = evalWord u' := by
      induction u with
      | nil => exact ⟨[], rfl, by simp [liftWordFin, evalWord]⟩
      | cons a us ih =>
        have ha : a < m := hu a (by simp)
        obtain ⟨us', hus', heq⟩ := ih (fun x hx => hu x (by simp [hx]))
        refine ⟨⟨a, ha⟩ :: us', by simp [hus'], ?_⟩
        simp only [liftWordFin, List.map_cons, List.prod_cons, dite_eq_left ha, evalWord] at heq ⊢
        rw [heq]
    rcases hlist with ⟨u', rfl, heq⟩
    rw [heq, coeff_evalWord]
    have hinj : w = u' ↔ w.map Fin.val = u'.map Fin.val :=
      (List.map_injective_iff.mpr Fin.val_injective).eq_iff.symm
    by_cases hwu : u' = w
    · subst hwu; simp
    · have hneq : ¬ (w.map Fin.val = u'.map Fin.val) := fun h => hwu (hinj.mpr h).symm
      simp [hwu, hneq]
  · have hzero : liftWordFin (K := K) m u = 0 := by
      dsimp only [liftWordFin]
      rw [not_forall] at hu
      obtain ⟨x, hx⟩ := hu
      rw [Classical.not_imp] at hx
      exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx.1, by simp [hx.2]⟩)
    rw [hzero, coeff_zero, ite_eq_right (fun h => hu h.1)]

private lemma foldl_add_rawPoly_eq_sum {K : Type*} [CommRing K] (p : RawPoly ℕ K) (acc : K) :
    p.foldl (fun a t => a + t.2) acc = acc + (p.map Prod.snd).sum := by
  induction p generalizing acc with
  | nil => simp
  | cons t ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma coeff_evalRawPolyFin_eq_foldl {K : Type*} [CommRing K] [DecidableEq K]
    (m : ℕ) (p : RawPoly ℕ K) (hp : ∀ t ∈ p, ∀ x ∈ t.1, x < m) (w : List (Fin m)) :
    coeff w (evalRawPolyFin (K := K) m p) =
      (p.filter fun t => decide (t.1 = w.map Fin.val)).foldl (fun acc t => acc + t.2) 0 := by
  rw [foldl_add_rawPoly_eq_sum, zero_add]
  induction p with
  | nil => simp [evalRawPolyFin, coeff_zero]
  | cons t ps ih =>
    have hps : ∀ s ∈ ps, ∀ x ∈ s.1, x < m := fun s hs => hp s (by simp [hs])
    change coeff w (t.2 • liftWordFin m t.1 + evalRawPolyFin m ps) = _
    rw [coeff_add, coeff_smul, coeff_liftWordFin m t.1 w, ih hps]
    simp only [List.filter_cons]
    by_cases hw : t.1 = w.map Fin.val
    · have ht : ∀ x ∈ t.1, x < m := hp t (by simp)
      rw [ite_eq_left ⟨ht, hw.symm⟩, mul_one, ite_eq_left (decide_eq_true hw)]
      simp
    · rw [ite_eq_right (fun h => hw h.2.symm), mul_zero, zero_add]
      have hfd : decide (t.1 = w.map Fin.val) = false := decide_eq_false hw
      simp [hfd]

noncomputable def wordVecLin (K : Type*) [Field K] (m n : ℕ) :
    FreeAlgebra K (Fin m) →ₗ[K] (Fin (m ^ n) → K) where
  toFun f i := coeff (ithWordFin m n i) f
  map_add' f g := by ext i; exact coeff_add _ _ _
  map_smul' c f := by ext i; simp [coeff_smul]

private lemma wordVecLin_rawPolyToWordVecOps {K : Type*} [Field K] [DecidableEq K]
    (m n : ℕ) (p : RawPoly ℕ K) (hp : ∀ t ∈ p, ∀ x ∈ t.1, x < m) :
    listToVec (m ^ n) (rawPolyToWordVecOps (effectiveFieldOps K) m n p) =
      wordVecLin K m n (evalRawPolyFin (K := K) m p) := by
  ext i
  dsimp only [listToVec, rawPolyToWordVecOps, wordVecLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [wordsOfLen_length]; exact i.isLt),
    Option.map_some, Option.getD_some, coeff_evalRawPolyFin_eq_foldl m p hp, ithWordFin_map_val]
  rfl

private lemma wordVecLin_inj_on_homog {K : Type*} [Field K] (m n : ℕ)
    {f : FreeAlgebra K (Fin m)} (hf : ∀ w : List (Fin m), coeff w f ≠ 0 → w.length = n)
    (h0 : wordVecLin K m n f = 0) : f = 0 := by
  apply ext_coeff
  intro w
  rw [coeff_zero]
  by_cases hw : w.length = n
  · obtain ⟨i, rfl⟩ := exists_ithWordFin_of_length w hw
    exact congrFun h0 i
  · by_contra hne
    exact hw (hf w hne)

private lemma evalRawPolyFin_vars_lt {K : Type*} [CommRing K]
    (m : ℕ) (p : RawPoly ℕ K) (d : ℕ) (hp : ∀ t ∈ p, t.1.length = d) :
    ∀ w : List (Fin m), coeff w (evalRawPolyFin (K := K) m p) ≠ 0 → w.length = d := by
  intro w hw
  induction p with
  | nil =>
    simp only [evalRawPolyFin, List.map_nil, List.sum_nil, coeff_zero, ne_eq, not_true_eq_false] at hw
  | cons t ps ih =>
    simp only [evalRawPolyFin, List.map_cons, List.sum_cons, coeff_add, coeff_smul] at hw
    by_cases ht : coeff w (liftWordFin (K := K) m t.1) = 0
    · rw [ht, mul_zero, zero_add] at hw
      exact ih (fun s hs => hp s (by simp [hs])) hw
    · rw [coeff_liftWordFin] at ht
      split_ifs at ht with h
      · have hlen := (congrArg List.length h.2).symm
        rw [List.length_map] at hlen
        rw [← hlen]
        exact hp t (by simp)
      · exact absurd rfl ht

private lemma isPosNonzeroHomogOps_iff {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (p : RawPoly ℕ K) (hHom : IsSyntacticHomog p) (hVars : ∀ t ∈ p, ∀ x ∈ t.1, x < m) :
    isPosNonzeroHomogOps (effectiveFieldOps K) m p = true ↔
      1 ≤ polySynDeg p ∧ evalRawPolyFin (K := K) m p ≠ 0 := by
  dsimp only [isPosNonzeroHomogOps]
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, Ne,
    List.all_eq_true]
  push Not
  have hp_deg : ∀ t ∈ p, t.1.length = polySynDeg p := by
    rcases hHom with ⟨d, hd⟩
    cases p with
    | nil => intro t ht; cases ht
    | cons s ss =>
      intro t ht
      change t.1.length = s.1.length
      exact (hd t ht).trans (hd s (by simp)).symm
  have hdeg_f : ∀ w : List (Fin m), coeff w (evalRawPolyFin (K := K) m p) ≠ 0 →
      w.length = polySynDeg p :=
    evalRawPolyFin_vars_lt m p (polySynDeg p) hp_deg
  constructor
  · rintro ⟨hd, x, hx, hnz⟩
    refine ⟨hd, fun hf0 => ?_⟩
    dsimp only [rawPolyToWordVecOps] at hx
    rw [List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩
    dsimp only [effectiveFieldOps] at hnz
    rw [ne_eq, decide_eq_true_eq] at hnz
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hu
    have hk' : k < m ^ polySynDeg p := by rw [← wordsOfLen_length]; exact hk
    have hcoeff := congrFun (wordVecLin_rawPolyToWordVecOps m (polySynDeg p) p hVars) ⟨k, hk'⟩
    simp only [listToVec, rawPolyToWordVecOps, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, wordVecLin,
      LinearMap.coe_mk, AddHom.coe_mk, hf0, coeff_zero, hget] at hcoeff
    exact hnz hcoeff
  · rintro ⟨hd, hfne⟩
    refine ⟨hd, ?_⟩
    have hvne : wordVecLin K m (polySynDeg p) (evalRawPolyFin (K := K) m p) ≠ 0 :=
      fun h0 => hfne (wordVecLin_inj_on_homog m (polySynDeg p) hdeg_f h0)
    have hne : ∃ i : Fin (m ^ polySynDeg p),
        wordVecLin K m (polySynDeg p) (evalRawPolyFin (K := K) m p) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hvne (funext h)
    rcases hne with ⟨i, hi⟩
    rw [← wordVecLin_rawPolyToWordVecOps m (polySynDeg p) p hVars] at hi
    dsimp only [listToVec] at hi
    have hlen : (rawPolyToWordVecOps (effectiveFieldOps K) m (polySynDeg p) p).length = m ^ polySynDeg p := by
      simp [rawPolyToWordVecOps, wordsOfLen_length]
    have hilt : i.1 < (rawPolyToWordVecOps (effectiveFieldOps K) m (polySynDeg p) p).length := by
      rw [hlen]; exact i.isLt
    refine ⟨(rawPolyToWordVecOps (effectiveFieldOps K) m (polySynDeg p) p)[i.1],
      List.getElem_mem hilt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some] at hi
    simp only [effectiveFieldOps, ne_eq, decide_eq_true_eq]
    exact hi

lemma adjoin_normHomogGensOps_eq {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y }) =
      Algebra.adjoin K ((fun q : RawPoly ℕ K × ℕ => evalRawPolyFin (K := K) m q.1) ''
        { q | q ∈ normHomogGensOps (effectiveFieldOps K) m Y }) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨g, hg, rfl⟩
    by_cases hf0 : evalRawPolyFin (K := K) m g = 0
    · rw [hf0]; exact Subalgebra.zero_mem _
    · by_cases hd : 1 ≤ polySynDeg g
      · apply Algebra.subset_adjoin
        refine ⟨(g, polySynDeg g), ?_, rfl⟩
        rw [Set.mem_ofPred_eq, normHomogGensOps, List.mem_map]
        exact ⟨g, List.mem_filter.mpr ⟨hg, (isPosNonzeroHomogOps_iff m g (hHom g hg) (hVars g hg)).mpr ⟨hd, hf0⟩⟩, rfl⟩
      · have hd0 : polySynDeg g = 0 := by omega
        have hall0 : ∀ t ∈ g, t.1 = [] := by
          rcases hHom g hg with ⟨d, hd_len⟩
          cases g with
          | nil => intro t ht; cases ht
          | cons s ss =>
            intro t ht
            have hsl : s.1.length = 0 := hd0
            have htl : t.1.length = 0 := (hd_len t ht).trans ((hd_len s (by simp)).symm.trans hsl)
            exact List.length_eq_zero_iff.mp htl
        have hconst : evalRawPolyFin (K := K) m g =
            algebraMap K (FreeAlgebra K (Fin m)) ((g.map Prod.snd).sum) := by
          clear hHom hVars hd0 hd hf0 hg
          induction g with
          | nil => simp [evalRawPolyFin]
          | cons t gs ih =>
            have ht0 : t.1 = [] := hall0 t (by simp)
            simp only [evalRawPolyFin, List.map_cons, List.sum_cons, map_add]
            change t.2 • liftWordFin m t.1 + evalRawPolyFin m gs = _
            rw [ih (fun s hs => hall0 s (by simp [hs])), ht0, liftWordFin, List.map_nil,
              List.prod_nil, Algebra.smul_def, mul_one]
        rw [hconst]
        exact Subalgebra.algebraMap_mem _ _
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨q, hq, rfl⟩
    rw [Set.mem_ofPred_eq, normHomogGensOps, List.mem_map] at hq
    rcases hq with ⟨g, hg, rfl⟩
    rw [List.mem_filter] at hg
    exact Algebra.subset_adjoin ⟨g, hg.1, rfl⟩

def evalWordProdGen {K : Type*} [Field K] (m : ℕ) (G : List (RawPoly ℕ K × ℕ)) (u : List ℕ) :
    FreeAlgebra K (Fin m) :=
  (u.map fun i => evalRawPolyFin (K := K) m (G.getD i ([], 0)).1).prod

private lemma rawPolyMulOps_vars_lt {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) {p q : RawPoly ℕ K}
    (hp : ∀ t ∈ p, ∀ x ∈ t.1, x < m) (hq : ∀ t ∈ q, ∀ x ∈ t.1, x < m) :
    ∀ t ∈ rawPolyMulOps (effectiveFieldOps K) p q, ∀ x ∈ t.1, x < m := by
  intro t ht x hx
  simp only [rawPolyMulOps, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ⟨t1, ht1, t2, ht2, rfl⟩
  rcases List.mem_append.mp hx with h1 | h2
  · exact hp t1 ht1 x h1
  · exact hq t2 ht2 x h2

private lemma evalRawPolyFin_append {K : Type*} [CommRing K]
    (m : ℕ) (p q : RawPoly ℕ K) :
    evalRawPolyFin (K := K) m (p ++ q) = evalRawPolyFin m p + evalRawPolyFin m q := by
  simp [evalRawPolyFin]

private lemma evalRawPolyFin_cons {K : Type*} [CommRing K]
    (m : ℕ) (t : List ℕ × K) (p : RawPoly ℕ K) :
    evalRawPolyFin (K := K) m (t :: p) = t.2 • liftWordFin m t.1 + evalRawPolyFin m p := by
  simp [evalRawPolyFin]

private lemma evalRawPolyFin_rawPolyMulOps {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (p q : RawPoly ℕ K) :
    evalRawPolyFin (K := K) m (rawPolyMulOps (effectiveFieldOps K) p q) =
      evalRawPolyFin (K := K) m p * evalRawPolyFin (K := K) m q := by
  have hword_app : ∀ w₁ w₂ : List ℕ,
      liftWordFin (K := K) m (w₁ ++ w₂) = liftWordFin m w₁ * liftWordFin m w₂ := by
    intro w₁ w₂
    simp [liftWordFin]
  induction p with
  | nil => simp [evalRawPolyFin, rawPolyMulOps]
  | cons t1 p ih =>
    change evalRawPolyFin m ((q.map fun t2 => (t1.1 ++ t2.1, t1.2 * t2.2)) ++
        rawPolyMulOps (effectiveFieldOps K) p q) = _
    rw [evalRawPolyFin_append, ih, evalRawPolyFin_cons, add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [evalRawPolyFin]
    | cons t2 q ihq =>
      rw [List.map_cons, evalRawPolyFin_cons, evalRawPolyFin_cons, mul_add, ihq]
      congr 1
      change (t1.2 * t2.2) • liftWordFin m (t1.1 ++ t2.1) =
        (t1.2 • liftWordFin m t1.1) * (t2.2 • liftWordFin m t2.1)
      rw [hword_app, smul_mul_smul_comm]

private lemma evalWordProdOps_vars_lt {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (G : List (RawPoly ℕ K × ℕ))
    (hG : ∀ q ∈ G, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m) (u : List ℕ) :
    ∀ t ∈ evalWordProdOps (effectiveFieldOps K) G u, ∀ x ∈ t.1, x < m := by
  induction u with
  | nil => simp [evalWordProdOps, rawPolyOneOps]
  | cons i u ih =>
    simp only [evalWordProdOps, List.foldr_cons] at ih ⊢
    refine rawPolyMulOps_vars_lt m ?_ ih
    intro t ht x hx
    rw [List.getD_eq_getElem?_getD] at ht
    cases h : G[i]? with
    | none => simp [h] at ht
    | some q =>
      simp only [h, Option.getD_some] at ht
      exact hG q (List.mem_of_getElem? h) t ht x hx

private lemma evalRawPolyFin_evalWordProdOps {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (G : List (RawPoly ℕ K × ℕ)) (u : List ℕ) :
    evalRawPolyFin (K := K) m (evalWordProdOps (effectiveFieldOps K) G u) = evalWordProdGen m G u := by
  induction u with
  | nil => simp [evalWordProdOps, rawPolyOneOps, evalRawPolyFin, evalWordProdGen, liftWordFin, effectiveFieldOps]
  | cons i u ih =>
    simp only [evalWordProdOps, List.foldr_cons, evalWordProdGen, List.map_cons, List.prod_cons] at ih ⊢
    rw [evalRawPolyFin_rawPolyMulOps, ih]

private lemma evalWordProdGen_homog_deg {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (_hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m)
    {u : List ℕ}
    (hu : ∀ i ∈ u, i < (normHomogGensOps (effectiveFieldOps K) m Y).length) :
    let G := normHomogGensOps (effectiveFieldOps K) m Y
    ∀ w : List (Fin m), coeff w (evalWordProdGen (K := K) m G u) ≠ 0 →
      w.length = weightSum (G.map Prod.snd) u := by
  intro G
  induction u with
  | nil =>
    intro w hw
    simp only [evalWordProdGen, List.map_nil, List.prod_nil, coeff_one] at hw
    split_ifs at hw with h
    · simp [h, weightSum]
    · exact absurd rfl hw
  | cons i u ih =>
    intro w hw
    have hi : i < G.length := hu i (by simp)
    have hrest : ∀ j ∈ u, j < G.length := fun j hj => hu j (by simp [hj])
    simp only [evalWordProdGen, List.map_cons, List.prod_cons, coeff_mul] at hw
    obtain ⟨k, hk, hknz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := left_ne_zero_of_mul hknz
    have h2 := right_ne_zero_of_mul hknz
    have hqi : G[i] ∈ G := List.getElem_mem hi
    have hqi_hom : ∀ t ∈ (G.getD i ([], 0)).1, t.1.length = (G.map Prod.snd).getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Option.getD_some]
      have hmem := hqi
      dsimp only [G, normHomogGensOps] at hmem
      rcases List.mem_map.mp hmem with ⟨g, hg, hgeq⟩
      rw [List.mem_filter] at hg
      rcases hHom g hg.1 with ⟨d, hd⟩
      cases g with
      | nil => simp [isPosNonzeroHomogOps, polySynDeg] at hg
      | cons s ss =>
        intro t ht
        change (s :: ss, polySynDeg (s :: ss)) = G[i] at hgeq
        rw [← hgeq] at ht ⊢
        exact (hd t ht).trans (hd s (by simp)).symm
    have hlen1 := evalRawPolyFin_vars_lt m _ _ hqi_hom (w.take k) h1
    have hlen2 := ih hrest (w.drop k) h2
    rw [weightSum_cons]
    have hlt1 : (w.take k).length = min k w.length := List.length_take
    have hlt2 : (w.drop k).length = w.length - k := List.length_drop
    omega

private lemma homogSubmodule_eq_span_wordsOfWeight {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) (n : ℕ) :
    let R := Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y })
    let G := normHomogGensOps (effectiveFieldOps K) m Y
    (homogSubmodule R n).map R.val.toLinearMap =
      Submodule.span K (evalWordProdGen (K := K) m G ''
        { u | u ∈ wordsOfWeight (G.map Prod.snd) n }) := by
  intro R G
  have hpos : ∀ w ∈ G.map Prod.snd, 1 ≤ w := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨q, hq, rfl⟩
    dsimp only [G, normHomogGensOps] at hq
    rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
    rw [List.mem_filter] at hg
    exact (isPosNonzeroHomogOps_iff m g (hHom g hg.1) (hVars g hg.1)).mp hg.2 |>.1
  apply le_antisymm
  · rintro x hx
    rcases (Submodule.mem_map).mp hx with ⟨r, hr, rfl⟩
    have hrR : r.1 ∈ Subalgebra.toSubmodule
        (Algebra.adjoin K ((fun q : RawPoly ℕ K × ℕ => evalRawPolyFin (K := K) m q.1) ''
          { q | q ∈ G })) := by
      change r.1 ∈ Algebra.adjoin K _
      rw [← adjoin_normHomogGensOps_eq m Y hHom hVars]
      exact r.2
    rw [Algebra.adjoin_eq_span] at hrR
    have hsub_closure : (Submonoid.closure ((fun q : RawPoly ℕ K × ℕ => evalRawPolyFin (K := K) m q.1) ''
          { q | q ∈ G }) : Set (FreeAlgebra K (Fin m))) ⊆
        { f | ∃ u : List ℕ, (∀ i ∈ u, i < G.length) ∧ f = evalWordProdGen m G u } := by
      intro f hf
      induction hf using Submonoid.closure_induction with
      | mem x hx =>
        rcases hx with ⟨q, hq, rfl⟩
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hq
        refine ⟨[i], (fun j hj => by simp at hj; omega), ?_⟩
        simp only [evalWordProdGen, List.map_singleton, List.prod_singleton,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
      | one =>
        exact ⟨[], (fun _ h => by simp at h), by simp [evalWordProdGen]⟩
      | mul x y _ _ ihx ihy =>
        rcases ihx with ⟨u1, hu1, rfl⟩
        rcases ihy with ⟨u2, hu2, rfl⟩
        refine ⟨u1 ++ u2, (fun j hj => ?_), ?_⟩
        · rcases List.mem_append.mp hj with h1 | h2
          · exact hu1 j h1
          · exact hu2 j h2
        · simp [evalWordProdGen]
    have hr_span := Submodule.span_mono hsub_closure hrR
    let hnLin : FreeAlgebra K (Fin m) →ₗ[K] FreeAlgebra K (Fin m) :=
      { toFun := homogPart n
        map_add' := homogPart_add n
        map_smul' := homogPart_smul n }
    have hself : r.1 = hnLin r.1 :=
      (homogPart_eq_self_of_forall_len ((mem_homogSubmodule_iff R n r).mp hr)).symm
    change r.1 ∈ _
    rw [hself]
    have himg := Submodule.apply_mem_span_image_of_mem_span hnLin hr_span
    have himg_le : Submodule.span K (hnLin ''
          { f | ∃ u : List ℕ, (∀ i ∈ u, i < G.length) ∧ f = evalWordProdGen m G u }) ≤
        Submodule.span K (evalWordProdGen (K := K) m G ''
          { u | u ∈ wordsOfWeight (G.map Prod.snd) n }) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      by_cases hsum : weightSum (G.map Prod.snd) u = n
      · have hhom := evalWordProdGen_homog_deg m Y hHom hVars hu
        change homogPart n (evalWordProdGen m G u) ∈ _
        rw [homogPart_eq_self_of_forall_len (fun w hw => (hhom w hw).trans hsum)]
        apply Submodule.subset_span
        exact ⟨u, (wordsOfWeight_mem_iff (G.map Prod.snd) hpos n u).mpr
          ⟨fun i hi => by simp [hu i hi], hsum⟩, rfl⟩
      · have h0 : homogPart n (evalWordProdGen (K := K) m G u) = 0 := by
          apply ext_coeff
          intro w
          rw [coeff_homogPart, coeff_zero]
          split_ifs with hw
          · by_contra hne
            exact hsum ((evalWordProdGen_homog_deg m Y hHom hVars hu w hne).symm.trans hw)
          · rfl
        change homogPart n (evalWordProdGen m G u) ∈ _
        rw [h0]
        exact Submodule.zero_mem _
    exact himg_le himg
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_len, hu_sum⟩ := (wordsOfWeight_mem_iff (G.map Prod.snd) hpos n u).mp hu
    simp only [List.length_map] at hu_len
    have huR : evalWordProdGen (K := K) m G u ∈ R := by
      dsimp only [R]
      rw [adjoin_normHomogGensOps_eq m Y hHom hVars]
      dsimp only [evalWordProdGen]
      refine Subalgebra.list_prod_mem _ fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      apply Algebra.subset_adjoin
      have hiG : i < G.length := hu_len i hi
      refine ⟨G[i], List.getElem_mem hiG, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiG, Option.getD_some]
    refine Submodule.mem_map.mpr ⟨⟨evalWordProdGen m G u, huR⟩, ?_, rfl⟩
    rw [mem_homogSubmodule_iff]
    intro w hw
    exact (evalWordProdGen_homog_deg m Y hHom hVars hu_len w hw).trans hu_sum

lemma compHilbertCoeffOps_eq_hilbertCoeff {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) (n : ℕ) :
    compHilbertCoeffOps (effectiveFieldOps K) m Y n =
      hilbertCoeff (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y })) n := by
  let R := Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y })
  let G := normHomogGensOps (effectiveFieldOps K) m Y
  have hvars_G : ∀ q ∈ G, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m := by
    intro q hq
    dsimp only [G, normHomogGensOps] at hq
    rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
    rw [List.mem_filter] at hg
    exact hVars g hg.1
  have hmat_eq : gaussReduceOps (effectiveFieldOps K) (m ^ n) (evalWordMatOps (effectiveFieldOps K) m Y n) =
      gaussReduce (m ^ n) (evalWordMatOps (effectiveFieldOps K) m Y n) := by
    have h := gaussReduceOps_map (effectiveFieldOpsHom K) (m ^ n) (evalWordMatOps (effectiveFieldOps K) m Y n)
    simpa using h
  have hrank_vec : (gaussReduceOps (effectiveFieldOps K) (m ^ n)
        (evalWordMatOps (effectiveFieldOps K) m Y n)).length =
      Module.finrank K (Submodule.span K (listToVec (m ^ n) ''
        { r | r ∈ evalWordMatOps (effectiveFieldOps K) m Y n })) := by
    rw [hmat_eq, gaussReduce_length_eq_finrank]
  have himg_span : Submodule.span K (listToVec (m ^ n) ''
        { r | r ∈ evalWordMatOps (effectiveFieldOps K) m Y n }) =
      (homogSubmodule R n).map (wordVecLin K m n ∘ₗ R.val.toLinearMap) := by
    have hsub := homogSubmodule_eq_span_wordsOfWeight m Y hHom hVars n
    rw [Submodule.map_comp, hsub, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, evalWordMatOps, evalWordMatGensOps, List.mem_map]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨evalWordProdGen m G u, ⟨u, hu, rfl⟩, ?_⟩
      rw [wordVecLin_rawPolyToWordVecOps m n _ (evalWordProdOps_vars_lt m G hvars_G u),
        evalRawPolyFin_evalWordProdOps]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨rawPolyToWordVecOps (effectiveFieldOps K) m n (evalWordProdOps (effectiveFieldOps K) G u),
        ⟨u, hu, rfl⟩, ?_⟩
      rw [wordVecLin_rawPolyToWordVecOps m n _ (evalWordProdOps_vars_lt m G hvars_G u),
        evalRawPolyFin_evalWordProdOps]
  have hinj : Set.InjOn (wordVecLin K m n ∘ₗ R.val.toLinearMap) (homogSubmodule R n : Set R) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [← sub_eq_zero]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    have hdiff : r₁ - r₂ ∈ homogSubmodule R n := Submodule.sub_mem _ hr₁ hr₂
    apply wordVecLin_inj_on_homog m n ((mem_homogSubmodule_iff R n (r₁ - r₂)).mp hdiff)
    simp only [AddSubgroupClass.coe_sub, map_sub, sub_eq_zero]
    exact heq
  change (gaussReduceOps (effectiveFieldOps K) (m ^ n) _).length =
    Module.finrank K (homogSubmodule R n)
  rw [hrank_vec, himg_span]
  symm
  let Φ := ((wordVecLin K m n ∘ₗ R.val.toLinearMap).domRestrict (homogSubmodule R n)).codRestrict
      (Submodule.map (wordVecLin K m n ∘ₗ R.val.toLinearMap) (homogSubmodule R n))
    fun x : homogSubmodule R n => Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective Φ ⟨?_, ?_⟩)
  · intro x y hxy
    apply Subtype.ext
    exact hinj x.2 y.2 (congrArg Subtype.val hxy)
  · rintro ⟨y, hy⟩
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

private lemma mem_span_listToVec_cast {K : Type*} [Field K]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (S : Set (List K)) (c : Fin n₂ → K) :
    c ∈ Submodule.span K (listToVec n₂ '' S) ↔
      (fun i : Fin n₁ => c ⟨i.1, h ▸ i.isLt⟩) ∈ Submodule.span K (listToVec n₁ '' S) := by
  subst h
  rfl

lemma compKerBasisOps_span_eq {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) (n : ℕ) :
    let G := normHomogGensOps (effectiveFieldOps K) m Y
    let Wn := wordsOfWeight (G.map Prod.snd) n
    Submodule.span K (listToVec Wn.length ''
        { v | v ∈ compKerBasisOps (effectiveFieldOps K) m Y n }) =
      { coeffs : Fin Wn.length → K |
        ∑ i : Fin Wn.length, coeffs i • evalWordProdGen (K := K) m G Wn[i.1] = 0 } := by
  intro G Wn
  have hvars_G : ∀ q ∈ G, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m := by
    intro q hq
    dsimp only [G, normHomogGensOps] at hq
    rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
    rw [List.mem_filter] at hg
    exact hVars g hg.1
  have hpos : ∀ w ∈ G.map Prod.snd, 1 ≤ w := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨q, hq, rfl⟩
    dsimp only [G, normHomogGensOps] at hq
    rcases List.mem_map.mp hq with ⟨g, hg, rfl⟩
    rw [List.mem_filter] at hg
    exact (isPosNonzeroHomogOps_iff m g (hHom g hg.1) (hVars g hg.1)).mp hg.2 |>.1
  let rows := evalWordMatOps (effectiveFieldOps K) m Y n
  have hrows_len : rows.length = Wn.length := by
    simp [rows, evalWordMatOps, evalWordMatGensOps, Wn, G]
  have hker := leftNullspaceBasis_span_eq (K := K) (m ^ n) rows
  ext coeffs
  rw [SetLike.mem_coe, mem_span_listToVec_cast hrows_len]
  change (fun i : Fin rows.length => coeffs ⟨i.1, hrows_len ▸ i.isLt⟩) ∈
      (Submodule.span K (listToVec rows.length ''
        { v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ n) rows }) : Set _) ↔ _
  rw [hker]
  simp only [Set.mem_ofPred_eq]
  have hrow_i : ∀ i : Fin Wn.length,
      listToVec (m ^ n) (rows.getD i.1 []) =
        wordVecLin K m n (evalWordProdGen m G Wn[i.1]) := by
    intro i
    have hi : i.1 < rows.length := hrows_len.symm ▸ i.isLt
    have hi' : i.1 < (evalWordMatGensOps (effectiveFieldOps K) m G n).length := hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    change listToVec (m ^ n) ((evalWordMatGensOps (effectiveFieldOps K) m G n)[i.1]'hi') = _
    simp only [evalWordMatGensOps, List.getElem_map]
    rw [wordVecLin_rawPolyToWordVecOps m n _ (evalWordProdOps_vars_lt m G hvars_G _),
      evalRawPolyFin_evalWordProdOps]
  have hsum_vec : (∑ i : Fin rows.length, coeffs ⟨i.1, hrows_len ▸ i.isLt⟩ •
        listToVec (m ^ n) (rows.getD i.1 [])) =
      wordVecLin K m n (∑ i : Fin Wn.length, coeffs i • evalWordProdGen m G Wn[i.1]) := by
    rw [map_sum]
    refine Finset.sum_equiv (finCongr hrows_len) (fun _ => by simp) fun i _ => ?_
    simp only [finCongr_apply, Fin.val_cast, map_smul]
    congr 1
    exact hrow_i ⟨i.1, hrows_len ▸ i.isLt⟩
  rw [hsum_vec]
  constructor
  · intro h0
    apply wordVecLin_inj_on_homog m n _ h0
    have hfin : ∀ (S : Finset (Fin Wn.length)) (w : List (Fin m)),
        coeff w (∑ i ∈ S, coeffs i • evalWordProdGen m G Wn[i.1]) ≠ 0 → w.length = n := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro w hw; simp [coeff_zero] at hw
      | @insert i s hi ih =>
        intro w hw
        rw [Finset.sum_insert hi, coeff_add, coeff_smul] at hw
        by_cases hci : coeff w (evalWordProdGen m G Wn[i.1]) = 0
        · rw [hci, mul_zero, zero_add] at hw
          exact ih w hw
        · obtain ⟨hu_len, hu_sum⟩ := (wordsOfWeight_mem_iff (G.map Prod.snd) hpos n Wn[i.1]).mp
            (List.getElem_mem i.isLt)
          simp only [List.length_map] at hu_len
          exact (evalWordProdGen_homog_deg m Y hHom hVars hu_len w hci).trans hu_sum
    exact hfin Finset.univ
  · intro h0
    rw [h0, map_zero]

end HomogEngineSemantics

section HomogFreenessPi01

open Computability

section Ops

variable {F : Type*} (ops : FieldOps F)

def toNatRawPoly (n : ℕ) (p : RawPoly (Fin n) F) : RawPoly ℕ F :=
  p.map (fun t => (t.1.map Fin.val, t.2))

def decomposableRowsOps (m : ℕ) (G : List (RawPoly ℕ F × ℕ)) (d : ℕ) : List (List F) :=
  ((wordsOfWeight (G.map Prod.snd) d).filter (fun u => decide (2 ≤ u.length))).map
    (fun u => rawPolyToWordVecOps ops m d (evalWordProdOps ops G u))

def keptAtDegStepOps (m d : ℕ)
    (st : List (List F) × List (RawPoly ℕ F × ℕ)) (q : RawPoly ℕ F × ℕ) :
    List (List F) × List (RawPoly ℕ F × ℕ) :=
  if q.2 = d then
    let v := rawPolyToWordVecOps ops m d q.1
    if inSpanOps ops (m ^ d) st.1 v then st
    else (v :: st.1, st.2 ++ [q])
  else st

def keptAtDegOps (m d : ℕ) (G : List (RawPoly ℕ F × ℕ)) : List (RawPoly ℕ F × ℕ) :=
  (G.foldl (keptAtDegStepOps ops m d) (decomposableRowsOps ops m G d, [])).2

def maxDegOps (G : List (RawPoly ℕ F × ℕ)) : ℕ :=
  G.foldl (fun acc q => max acc q.2) 0

def selectMinBasisOps (m : ℕ) (Y : List (RawPoly ℕ F)) : List (RawPoly ℕ F × ℕ) :=
  let G := normHomogGensOps ops m Y
  ((List.range (maxDegOps G + 1)).map (fun d => keptAtDegOps ops m d G)).foldr (· ++ ·) []

def freeHomogTestOps (m : ℕ) (Y : List (RawPoly ℕ F)) (n : ℕ) : Bool :=
  let B := selectMinBasisOps ops m Y
  let rows := evalWordMatGensOps ops m B n
  decide ((gaussReduceOps ops (m ^ n) rows).length = rows.length)

end Ops

section Map

variable {F E : Type*} [Field E] [DecidableEq E]
  {ops : FieldOps F} {φ : F → E}

lemma decomposableRowsOps_map (hφ : FieldOpsHom ops φ)
    (m : ℕ) (G : List (RawPoly ℕ F × ℕ)) (d : ℕ) :
    (decomposableRowsOps ops m G d).map (List.map φ) =
      decomposableRowsOps (effectiveFieldOps E) m (G.map (fun q => (mapRawPoly φ q.1, q.2))) d := by
  simp only [decomposableRowsOps, List.map_map]
  have hlen : List.map (Prod.snd ∘ fun q : RawPoly ℕ F × ℕ => (mapRawPoly φ q.1, q.2)) G =
      G.map Prod.snd := by
    simp [Function.comp_def]
  rw [hlen]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [rawPolyToWordVecOps_map hφ, evalWordProdOps_map hφ]

lemma keptAtDegStepOps_map (hφ : FieldOpsHom ops φ) (m d : ℕ)
    (st : List (List F) × List (RawPoly ℕ F × ℕ)) (q : RawPoly ℕ F × ℕ) :
    let st' := keptAtDegStepOps ops m d st q
    (st'.1.map (List.map φ), st'.2.map (fun r => (mapRawPoly φ r.1, r.2))) =
      keptAtDegStepOps (effectiveFieldOps E) m d
        (st.1.map (List.map φ), st.2.map (fun r => (mapRawPoly φ r.1, r.2)))
        (mapRawPoly φ q.1, q.2) := by
  dsimp only [keptAtDegStepOps]
  by_cases hd : q.2 = d
  · simp only [hd, ↓reduceIte]
    have hvec : (rawPolyToWordVecOps ops m d q.1).map φ =
        rawPolyToWordVecOps (effectiveFieldOps E) m d (mapRawPoly φ q.1) :=
      rawPolyToWordVecOps_map hφ m d q.1
    have hin1 := inSpanOps_map hφ (m ^ d) st.1 (rawPolyToWordVecOps ops m d q.1)
    have hin2 := inSpanOps_map (effectiveFieldOpsHom E) (m ^ d)
      (st.1.map (List.map φ)) ((rawPolyToWordVecOps ops m d q.1).map φ)
    have hid : ((rawPolyToWordVecOps ops m d q.1).map φ).map id =
        (rawPolyToWordVecOps ops m d q.1).map φ := by simp
    have hid2 : (st.1.map (List.map φ)).map (List.map id) = st.1.map (List.map φ) := by simp
    rw [hid, hid2] at hin2
    have hin : inSpanOps (effectiveFieldOps E) (m ^ d) (st.1.map (List.map φ))
        (rawPolyToWordVecOps (effectiveFieldOps E) m d (mapRawPoly φ q.1)) =
        inSpanOps ops (m ^ d) st.1 (rawPolyToWordVecOps ops m d q.1) := by
      rw [← hvec, hin2, hin1]
    rw [hin]
    by_cases hsp : inSpanOps ops (m ^ d) st.1 (rawPolyToWordVecOps ops m d q.1) = true
    · simp only [hsp, ↓reduceIte]
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte, List.map_cons, hvec, List.map_append,
        List.map_nil, hd]
  · simp [hd]

lemma keptAtDegOps_map (hφ : FieldOpsHom ops φ) (m d : ℕ) (G : List (RawPoly ℕ F × ℕ)) :
    (keptAtDegOps ops m d G).map (fun q => (mapRawPoly φ q.1, q.2)) =
      keptAtDegOps (effectiveFieldOps E) m d (G.map (fun q => (mapRawPoly φ q.1, q.2))) := by
  simp only [keptAtDegOps]
  have hfold : ∀ (xs : List (RawPoly ℕ F × ℕ))
      (st : List (List F) × List (RawPoly ℕ F × ℕ)),
      let st' := xs.foldl (keptAtDegStepOps ops m d) st
      (st'.1.map (List.map φ), st'.2.map (fun q => (mapRawPoly φ q.1, q.2))) =
        (xs.map (fun q => (mapRawPoly φ q.1, q.2))).foldl
          (keptAtDegStepOps (effectiveFieldOps E) m d)
          (st.1.map (List.map φ), st.2.map (fun q => (mapRawPoly φ q.1, q.2))) := by
    intro xs
    induction xs with
    | nil => intro st; rfl
    | cons x xs ih =>
      intro st
      simp only [List.foldl_cons, List.map_cons]
      rw [← keptAtDegStepOps_map hφ m d st x]
      exact ih (keptAtDegStepOps ops m d st x)
  have h := congrArg Prod.snd (hfold G (decomposableRowsOps ops m G d, []))
  simpa [decomposableRowsOps_map hφ] using h

omit [Field E] [DecidableEq E] in
lemma maxDegOps_map (G : List (RawPoly ℕ F × ℕ)) :
    maxDegOps (G.map (fun q => (mapRawPoly φ q.1, q.2))) = maxDegOps G := by
  simp only [maxDegOps]
  have hfold : ∀ (xs : List (RawPoly ℕ F × ℕ)) (acc : ℕ),
      (xs.map (fun q => (mapRawPoly φ q.1, q.2))).foldl (fun a q => max a q.2) acc =
        xs.foldl (fun a q => max a q.2) acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      exact ih (max acc x.2)
  exact hfold G 0

lemma selectMinBasisOps_map (hφ : FieldOpsHom ops φ) (m : ℕ) (Y : List (RawPoly ℕ F)) :
    (selectMinBasisOps ops m Y).map (fun q => (mapRawPoly φ q.1, q.2)) =
      selectMinBasisOps (effectiveFieldOps E) m (Y.map (mapRawPoly φ)) := by
  simp only [selectMinBasisOps]
  rw [← normHomogGensOps_map hφ m Y, maxDegOps_map]
  have hfoldr : ∀ (ds : List ℕ),
      ((ds.map (fun d => keptAtDegOps ops m d (normHomogGensOps ops m Y))).foldr (· ++ ·) []).map
        (fun q => (mapRawPoly φ q.1, q.2)) =
      (ds.map (fun d => keptAtDegOps (effectiveFieldOps E) m d
        ((normHomogGensOps ops m Y).map (fun q => (mapRawPoly φ q.1, q.2))))).foldr (· ++ ·) [] := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.foldr_cons, List.map_append, ih, keptAtDegOps_map hφ]
  exact hfoldr _

lemma freeHomogTestOps_map (hφ : FieldOpsHom ops φ)
    (m : ℕ) (Y : List (RawPoly ℕ F)) (n : ℕ) :
    freeHomogTestOps ops m Y n =
      freeHomogTestOps (effectiveFieldOps E) m (Y.map (mapRawPoly φ)) n := by
  simp only [freeHomogTestOps, ← selectMinBasisOps_map hφ]
  have hrows := evalWordMatGensOps_map hφ m (selectMinBasisOps ops m Y) n
  have hgauss1 := gaussReduceOps_map hφ (m ^ n)
    (evalWordMatGensOps ops m (selectMinBasisOps ops m Y) n)
  have hgauss2 := gaussReduceOps_map (effectiveFieldOpsHom E) (m ^ n)
    ((evalWordMatGensOps ops m (selectMinBasisOps ops m Y) n).map (List.map φ))
  have hid : ((evalWordMatGensOps ops m (selectMinBasisOps ops m Y) n).map (List.map φ)).map
      (List.map id) =
      (evalWordMatGensOps ops m (selectMinBasisOps ops m Y) n).map (List.map φ) := by simp
  rw [hid] at hgauss2
  rw [← hrows]
  have hlen1 : (gaussReduceOps (effectiveFieldOps E) (m ^ n)
      ((evalWordMatGensOps ops m (selectMinBasisOps ops m Y) n).map (List.map φ))).length =
      (gaussReduceOps ops (m ^ n)
        (evalWordMatGensOps ops m (selectMinBasisOps ops m Y) n)).length := by
    have hlen2 : (gaussReduce (m ^ n) ((evalWordMatGensOps ops m (selectMinBasisOps ops m Y) n).map
        (List.map φ))).length =
        ((gaussReduceOps ops (m ^ n)
          (evalWordMatGensOps ops m (selectMinBasisOps ops m Y) n)).map (List.map φ)).length :=
      congrArg List.length hgauss1.symm
    have hlen3 := congrArg List.length hgauss2
    rw [List.length_map] at hlen2 hlen3
    omega
  rw [hlen1, List.length_map]

end Map

section Computability

lemma computable_toNatRawPoly (n : ℕ) {F : Type*} [Primcodable F] :
    Computable (toNatRawPoly n : RawPoly (Fin n) F → RawPoly ℕ F) := by
  have hval : Computable (fun p : (List (Fin n) × F) × Fin n => p.2.val) :=
    Computable.comp (Primrec.fin_val (n := n)).to_comp Computable.snd
  have hw := computable_list_map (fun p : (List (Fin n) × F) × Fin n => p.2.val)
    (Computable.fst : Computable (fun t : List (Fin n) × F => t.1)) hval
  have hword := Computable.pair hw (Computable.snd : Computable (fun t : List (Fin n) × F => t.2))
  have hterm := hword.comp (Computable.snd : Computable (fun p : RawPoly (Fin n) F × (List (Fin n) × F) => p.2))
  have hid : Computable (fun x : RawPoly (Fin n) F => x) := Computable.id
  exact (computable_list_map (fun p : RawPoly (Fin n) F × (List (Fin n) × F) =>
    (p.2.1.map Fin.val, p.2.2)) hid hterm).of_eq fun p => by
      simp only [toNatRawPoly]

private lemma computable_nat_pow' : Computable (fun p : ℕ × ℕ => p.1 ^ p.2) := by
  have hstep : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2 * p.1.1) :=
    (Primrec.to_comp Primrec.nat_mul).comp
      (Computable.pair (Computable.comp Computable.snd Computable.snd)
        (Computable.comp Computable.fst Computable.fst))
  refine (Computable.nat_rec Computable.snd (Computable.const 1) hstep.to₂).of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih => simpa [Nat.pow_succ] using congrArg (· * p.1) ih

private def decomposableWordList {F : Type*} (G : List (RawPoly ℕ F × ℕ)) (d : ℕ) :
    List (List ℕ) :=
  (wordsOfWeight (G.map Prod.snd) d).filter (fun u => decide (2 ≤ u.length))

private lemma computable_decomposableWordList {F : Type*} [Primcodable F] :
    Computable (fun p : List (RawPoly ℕ F × ℕ) × ℕ => decomposableWordList p.1 p.2) := by
  have hfst : Computable (fun p : List (RawPoly ℕ F × ℕ) × ℕ => p.1) := Computable.fst
  have hsnd : Computable (fun p : List (RawPoly ℕ F × ℕ) × ℕ => p.2) := Computable.snd
  have hsnd2 : Computable (fun q : (List (RawPoly ℕ F × ℕ) × ℕ) × (RawPoly ℕ F × ℕ) => q.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hmap := computable_list_map _ hfst hsnd2
  have hws0 := Computable₂.comp computable_wordsOfWeight hmap hsnd
  have hf : Computable (fun q : (List (RawPoly ℕ F × ℕ) × ℕ) × List ℕ => decide (2 ≤ q.2.length)) :=
    Primrec.to_comp ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2)
      (Primrec.list_length.comp Primrec.snd)).decide)
  exact (computable_list_filter _ hws0 hf).of_eq fun p => by
    simp [decomposableWordList]

private lemma computable_decomposableRowsOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ =>
      decomposableRowsOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  have hα : Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ => t.1) := Computable.fst
  have hm : Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hG : Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ => t.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.snd)
  have hd : Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ => t.2.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd)
  have hws := computable_decomposableWordList.comp (Computable.pair hG hd)
  have hq1 : Computable (fun q : (α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ) × List ℕ => q.1) :=
    Computable.fst
  have hq2 : Computable (fun q : (α × ℕ × List (RawPoly ℕ F × ℕ) × ℕ) × List ℕ => q.2) :=
    Computable.snd
  have hev := (computable_evalWordProdOps cf).comp
    (Computable.pair (hα.comp hq1) (Computable.pair (hG.comp hq1) hq2))
  have hvec := (computable_rawPolyToWordVecOps cf).comp
    (Computable.pair (hα.comp hq1) (Computable.pair (hm.comp hq1) (Computable.pair (hd.comp hq1) hev)))
  exact (computable_list_map _ hws hvec).of_eq fun t => by
    simp only [decomposableRowsOps, decomposableWordList]

private lemma computable_keptAtDegStepOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
        (RawPoly ℕ F × ℕ) =>
      keptAtDegStepOps (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  have hα : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.1.1) :=
    Computable.comp Computable.fst Computable.fst
  have hm : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst)
  have hd : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.1.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)
  have hst : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hrows : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.2.1.1) :=
    Computable.comp Computable.fst hst
  have hkept : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.2.1.2) :=
    Computable.comp Computable.snd hst
  have hq : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hq1 : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.2.2.1) :=
    Computable.comp Computable.fst hq
  have hq2 : Computable (fun t : (α × ℕ × ℕ) × (List (List F) × List (RawPoly ℕ F × ℕ)) ×
      (RawPoly ℕ F × ℕ) => t.2.2.2) :=
    Computable.comp Computable.snd hq
  have hv := (computable_rawPolyToWordVecOps cf).comp
    (Computable.pair hα (Computable.pair hm (Computable.pair hd hq1)))
  have hpow := computable_nat_pow'.comp (Computable.pair hm hd)
  have hin := (computable_inSpanOps cf).comp
    (Computable.pair hα (Computable.pair hpow (Computable.pair hrows hv)))
  have hcond1 := (Primrec.to_comp (Primrec.eq (α := ℕ)).decide).comp (Computable.pair hq2 hd)
  have hnew := Computable.pair (Computable.list_cons.comp hv hrows) (Computable.list_concat.comp hkept hq)
  refine (Computable.cond hcond1 (Computable.cond hin hst hnew) hst).of_eq fun t => ?_
  dsimp only [keptAtDegStepOps]
  by_cases h : t.2.2.2 = t.1.2.2
  · simp only [h, ↓reduceIte, decide_true, Bool.cond_true]
    by_cases hsp : inSpanOps (cf.ops t.1.1) (t.1.2.1 ^ t.1.2.2) t.2.1.1
        (rawPolyToWordVecOps (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.2.1) = true
    · simp [hsp]
    · simp [hsp]
  · simp [h]

private lemma computable_keptAtDegOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : α × ℕ × ℕ × List (RawPoly ℕ F × ℕ) =>
      keptAtDegOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  have hα : Computable (fun t : α × ℕ × ℕ × List (RawPoly ℕ F × ℕ) => t.1) := Computable.fst
  have hm : Computable (fun t : α × ℕ × ℕ × List (RawPoly ℕ F × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hd : Computable (fun t : α × ℕ × ℕ × List (RawPoly ℕ F × ℕ) => t.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.snd)
  have hG : Computable (fun t : α × ℕ × ℕ × List (RawPoly ℕ F × ℕ) => t.2.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd)
  have hinit := Computable.pair
    ((computable_decomposableRowsOps cf).comp
      (Computable.pair hα (Computable.pair hm (Computable.pair hG hd))))
    (Computable.const ([] : List (RawPoly ℕ F × ℕ)))
  have hp1 : Computable (fun p : (α × ℕ × ℕ × List (RawPoly ℕ F × ℕ)) ×
      (List (List F) × List (RawPoly ℕ F × ℕ)) × (RawPoly ℕ F × ℕ) => p.1) := Computable.fst
  have hp2 : Computable (fun p : (α × ℕ × ℕ × List (RawPoly ℕ F × ℕ)) ×
      (List (List F) × List (RawPoly ℕ F × ℕ)) × (RawPoly ℕ F × ℕ) => p.2) := Computable.snd
  have hstep := (computable_keptAtDegStepOps cf).comp
    (Computable.pair (Computable.pair (hα.comp hp1)
      (Computable.pair (hm.comp hp1) (hd.comp hp1))) hp2)
  have hfold := computable_list_foldl _ hG hinit hstep
  exact (Computable.snd.comp hfold).of_eq fun t => by
    simp only [keptAtDegOps]

private lemma computable_maxDegOps {F : Type*} [Primcodable F] :
    Computable (maxDegOps : List (RawPoly ℕ F × ℕ) → ℕ) := by
  have hstep : Computable (fun p : List (RawPoly ℕ F × ℕ) × ℕ × (RawPoly ℕ F × ℕ) =>
      max p.2.1 p.2.2.2) :=
    (Primrec.to_comp Primrec.nat_max).comp
      (Computable.pair (Computable.comp Computable.fst Computable.snd)
        (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd)))
  have hfold := computable_list_foldl _ Computable.id (Computable.const 0) hstep
  exact hfold.of_eq fun G => rfl

private def selectMinBasisFromG {F : Type*} (ops : FieldOps F) (m : ℕ)
    (G : List (RawPoly ℕ F × ℕ)) : List (RawPoly ℕ F × ℕ) :=
  ((List.range (maxDegOps G + 1)).map (fun d => keptAtDegOps ops m d G)).foldr (· ++ ·) []

private lemma computable_selectMinBasisFromG {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) =>
      selectMinBasisFromG (cf.ops t.1) t.2.1 t.2.2) := by
  have hα : Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) => t.1) := Computable.fst
  have hm : Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hG : Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hrng : Computable (fun t : α × ℕ × List (RawPoly ℕ F × ℕ) =>
      List.range (maxDegOps t.2.2 + 1)) :=
    (computable_list_range.comp ((Primrec.to_comp Primrec.succ).comp
      (computable_maxDegOps.comp hG))).of_eq fun _ => rfl
  have hp1 : Computable (fun p : (α × ℕ × List (RawPoly ℕ F × ℕ)) × ℕ => p.1) := Computable.fst
  have hp2 : Computable (fun p : (α × ℕ × List (RawPoly ℕ F × ℕ)) × ℕ => p.2) := Computable.snd
  have hkept := (computable_keptAtDegOps cf).comp
    (Computable.pair (hα.comp hp1)
      (Computable.pair (hm.comp hp1) (Computable.pair hp2 (hG.comp hp1))))
  have hmap := computable_list_map _ hrng hkept
  have hf1 : Computable (fun p : (α × ℕ × List (RawPoly ℕ F × ℕ)) × List (RawPoly ℕ F × ℕ) ×
      List (RawPoly ℕ F × ℕ) => p.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hf2 : Computable (fun p : (α × ℕ × List (RawPoly ℕ F × ℕ)) × List (RawPoly ℕ F × ℕ) ×
      List (RawPoly ℕ F × ℕ) => p.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have happ : Computable (fun p : (α × ℕ × List (RawPoly ℕ F × ℕ)) × List (RawPoly ℕ F × ℕ) ×
      List (RawPoly ℕ F × ℕ) => p.2.1 ++ p.2.2) :=
    Computable.list_append.comp hf1 hf2
  have hflat := computable_list_foldr _ hmap (Computable.const ([] : List (RawPoly ℕ F × ℕ))) happ
  exact hflat.of_eq fun t => by
    simp only [selectMinBasisFromG]

lemma computable_selectMinBasisOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : α × ℕ × List (RawPoly ℕ F) =>
      selectMinBasisOps (cf.ops t.1) t.2.1 t.2.2) := by
  have hα : Computable (fun t : α × ℕ × List (RawPoly ℕ F) => t.1) := Computable.fst
  have hm : Computable (fun t : α × ℕ × List (RawPoly ℕ F) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hG := computable_normHomogGensOps cf
  exact ((computable_selectMinBasisFromG cf).comp
    (Computable.pair hα (Computable.pair hm hG))).of_eq fun t => by
      simp only [selectMinBasisOps, selectMinBasisFromG]

lemma computable_freeHomogTestOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : α × ℕ × List (RawPoly ℕ F) × ℕ =>
      freeHomogTestOps (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  have hα : Computable (fun t : α × ℕ × List (RawPoly ℕ F) × ℕ => t.1) := Computable.fst
  have hm : Computable (fun t : α × ℕ × List (RawPoly ℕ F) × ℕ => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hY : Computable (fun t : α × ℕ × List (RawPoly ℕ F) × ℕ => t.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.snd)
  have hn : Computable (fun t : α × ℕ × List (RawPoly ℕ F) × ℕ => t.2.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd)
  have hB := (computable_selectMinBasisOps cf).comp (Computable.pair hα (Computable.pair hm hY))
  have hrows := (computable_evalWordMatGensOps cf).comp
    (Computable.pair hα (Computable.pair hm (Computable.pair hB hn)))
  have hpow := computable_nat_pow'.comp (Computable.pair hm hn)
  have hgauss := (computable_gaussReduceOps cf).comp (Computable.pair hα (Computable.pair hpow hrows))
  exact ((Primrec.to_comp (Primrec.eq (α := ℕ)).decide).comp
    (Computable.pair (Computable.list_length.comp hgauss) (Computable.list_length.comp hrows))).of_eq
    fun t => by simp only [freeHomogTestOps]

end Computability

section Semantics

lemma toNatRawPoly_mapCoeff {F E : Type*} (φ : F → E) (n : ℕ) (p : RawPoly (Fin n) F) :
    toNatRawPoly n (RawPoly.mapCoeff φ p) = mapRawPoly φ (toNatRawPoly n p) := by
  simp [toNatRawPoly, RawPoly.mapCoeff, mapRawPoly, List.map_map]

lemma isSyntacticHomog_toNatRawPoly {F : Type*} {n : ℕ} {g : RawPoly (Fin n) F}
    (hg : IsSyntacticHomog g) : IsSyntacticHomog (toNatRawPoly n g) := by
  rcases hg with ⟨d, hd⟩
  refine ⟨d, fun t ht => ?_⟩
  simp only [toNatRawPoly, List.mem_map] at ht
  rcases ht with ⟨s, hs, rfl⟩
  simpa using hd s hs

lemma toNatRawPoly_vars_lt {F : Type*} (n : ℕ) (g : RawPoly (Fin n) F) :
    ∀ t ∈ toNatRawPoly n g, ∀ x ∈ t.1, x < n := by
  intro t ht x hx
  simp only [toNatRawPoly, List.mem_map] at ht
  rcases ht with ⟨s, _, rfl⟩
  simp only [List.mem_map] at hx
  rcases hx with ⟨a, _, rfl⟩
  exact a.isLt

lemma isSyntacticHomog_mapRawPoly {F E : Type*} (φ : F → E) {p : RawPoly ℕ F}
    (hp : IsSyntacticHomog p) : IsSyntacticHomog (mapRawPoly φ p) := by
  rcases hp with ⟨d, hd⟩
  refine ⟨d, fun t ht => ?_⟩
  simp only [mapRawPoly, List.mem_map] at ht
  rcases ht with ⟨s, hs, rfl⟩
  exact hd s hs

lemma mapRawPoly_vars_lt {F E : Type*} (φ : F → E) {m : ℕ} {p : RawPoly ℕ F}
    (hp : ∀ t ∈ p, ∀ x ∈ t.1, x < m) : ∀ t ∈ mapRawPoly φ p, ∀ x ∈ t.1, x < m := by
  intro t ht x hx
  simp only [mapRawPoly, List.mem_map] at ht
  rcases ht with ⟨s, hs, rfl⟩
  exact hp s hs x hx

lemma isSyntacticHomog_of_isLetterOrQuadBinom {m : ℕ} {g : RawPoly ℕ ℤ}
    (hg : IsLetterOrQuadBinom m g) : IsSyntacticHomog g := by
  rcases hg with ⟨x, _, rfl⟩ | ⟨x₁, y₁, x₂, y₂, _, _, _, _, rfl⟩
  · exact ⟨1, fun t ht => by simp_all⟩
  · exact ⟨2, fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> rfl⟩

lemma vars_lt_of_isLetterOrQuadBinom {m : ℕ} {g : RawPoly ℕ ℤ}
    (hg : IsLetterOrQuadBinom m g) : ∀ t ∈ g, ∀ x ∈ t.1, x < m := by
  rcases hg with ⟨a, ha, rfl⟩ | ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, rfl⟩
  · intro t ht x hx
    simp only [List.mem_singleton] at ht
    subst ht
    simp only [List.mem_singleton] at hx
    subst hx
    exact ha
  · intro t ht x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption

private lemma eq_zero_of_forall_coeff_zero {K A : Type*} [CommSemiring K]
    {f : FreeAlgebra K A} (h : ∀ w : List A, coeff w f = 0) : f = 0 := by
  apply toMA.injective
  rw [map_zero]
  ext w
  simpa [coeff] using h (FreeMonoid.toList w)

private lemma evalRawPolyFin_toNatRawPoly {K : Type*} [Field K] (n : ℕ) (p : RawPoly (Fin n) K) :
    evalRawPolyFin n (toNatRawPoly n p) = evalRawPoly p := by
  have hw : ∀ w : List (Fin n),
      (liftWordFin n (w.map Fin.val) : FreeAlgebra K (Fin n)) = evalWord w := by
    intro w
    induction w with
    | nil => simp [liftWordFin, evalWord]
    | cons a as iha =>
      calc liftWordFin n (List.map Fin.val (a :: as))
          = (if h : (a : ℕ) < n then FreeAlgebra.ι K ⟨a, h⟩ else 0) *
              liftWordFin n (List.map Fin.val as) := by
              simp [liftWordFin]
        _ = FreeAlgebra.ι K a * evalWord as := by
              rw [dite_eq_left a.isLt, Fin.eta, iha]
        _ = evalWord (a :: as) := by simp [evalWord]
  induction p with
  | nil => simp [evalRawPolyFin, evalRawPoly, toNatRawPoly]
  | cons b bs ihb =>
    simp only [toNatRawPoly, List.map_cons, evalRawPolyFin, evalRawPoly, List.sum_cons, hw b.1]
    exact congrArg (_ + ·) ihb

private lemma mem_normHomogGensOps_iff {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K) (q : RawPoly ℕ K × ℕ) :
    q ∈ normHomogGensOps (effectiveFieldOps K) m Y ↔
      q.1 ∈ Y ∧ isPosNonzeroHomogOps (effectiveFieldOps K) m q.1 = true ∧ q.2 = polySynDeg q.1 := by
  simp only [normHomogGensOps, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨p, ⟨hpY, hpPos⟩, rfl⟩
    exact ⟨hpY, hpPos, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨q.1, ⟨h1, h2⟩, ?_⟩
    ext <;> simp [h3]

private lemma normHomogGensOps_prop {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m)
    {q : RawPoly ℕ K × ℕ} (hq : q ∈ normHomogGensOps (effectiveFieldOps K) m Y) :
    q.1 ∈ Y ∧ IsSyntacticHomog q.1 ∧ (∀ t ∈ q.1, ∀ x ∈ t.1, x < m) ∧
      1 ≤ q.2 ∧ evalRawPolyFin m q.1 ≠ 0 ∧
      (∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2) := by
  obtain ⟨hqY, hqPos, hqDeg⟩ := (mem_normHomogGensOps_iff m Y q).mp hq
  have hhom := hY_homog q.1 hqY
  have hvars := hY_vars q.1 hqY
  obtain ⟨h1, hne⟩ := (isPosNonzeroHomogOps_iff m q.1 hhom hvars).mp hqPos
  refine ⟨hqY, hhom, hvars, hqDeg ▸ h1, hne, ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  have hev : evalRawPolyFin m (normHomogGensOps (effectiveFieldOps K) m Y)[i].1 =
      evalWordProdGen m (normHomogGensOps (effectiveFieldOps K) m Y) [i] := by
    simp [evalWordProdGen, List.getD_eq_getElem?_getD, hi]
  intro w hw
  rw [hev] at hw
  have hdeg := evalWordProdGen_homog_deg m Y hY_homog hY_vars
    (u := [i]) (fun j hj => by simp only [List.mem_singleton] at hj; subst hj; exact hi) w hw
  simpa [weightSum, List.getD_eq_getElem?_getD, hi] using hdeg

private lemma normHomogGensOps_weights_pos {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    ∀ w ∈ (normHomogGensOps (effectiveFieldOps K) m Y).map Prod.snd, 1 ≤ w := by
  intro w hw
  simp only [List.mem_map] at hw
  rcases hw with ⟨q, hq, rfl⟩
  exact (normHomogGensOps_prop m Y hY_homog hY_vars hq).2.2.2.1

private lemma le_maxDegOps_of_mem {F : Type*} {G : List (RawPoly ℕ F × ℕ)}
    {q : RawPoly ℕ F × ℕ} (hq : q ∈ G) : q.2 ≤ maxDegOps G := by
  simp only [maxDegOps]
  have hfold : ∀ (xs : List (RawPoly ℕ F × ℕ)) (acc : ℕ),
      acc ≤ xs.foldl (fun a r => max a r.2) acc ∧
        (q ∈ xs → q.2 ≤ xs.foldl (fun a r => max a r.2) acc) := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨le_rfl, fun h => by simp at h⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨hacc, hmem⟩ := ih (max acc x.2)
      refine ⟨le_trans (le_max_left _ _) hacc, ?_⟩
      intro hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_trans (le_max_right _ _) hacc
      · exact hmem hx
  exact (hfold G 0).2 hq

private lemma keptAtDegOps_mem {K : Type*} [Field K] [DecidableEq K]
    (m d : ℕ) (G : List (RawPoly ℕ K × ℕ)) :
    ∀ q ∈ keptAtDegOps (effectiveFieldOps K) m d G, q ∈ G ∧ q.2 = d := by
  have hfold : ∀ (xs : List (RawPoly ℕ K × ℕ))
      (st : List (List K) × List (RawPoly ℕ K × ℕ)),
      (∀ q ∈ st.2, q ∈ G ∧ q.2 = d) →
      (∀ x ∈ xs, x ∈ G) →
      ∀ q ∈ (xs.foldl (keptAtDegStepOps (effectiveFieldOps K) m d) st).2, q ∈ G ∧ q.2 = d := by
    intro xs
    induction xs with
    | nil => intro st hst _ q hq; exact hst q hq
    | cons x xs ih =>
      intro st hst hxs q hq
      apply ih (keptAtDegStepOps (effectiveFieldOps K) m d st x) _
        (fun y hy => hxs y (List.mem_cons_of_mem x hy)) q hq
      intro r hr
      dsimp only [keptAtDegStepOps] at hr
      split_ifs at hr with hd hsp
      · exact hst r hr
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hst r hr
        · exact ⟨hxs _ (List.mem_cons_self ..), hd⟩
      · exact hst r hr
  exact hfold G (decomposableRowsOps (effectiveFieldOps K) m G d, [])
    (fun _ h => by simp at h) (fun _ h => h)

private lemma mem_selectMinBasisOps_sub {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K) :
    ∀ q ∈ selectMinBasisOps (effectiveFieldOps K) m Y,
      q ∈ normHomogGensOps (effectiveFieldOps K) m Y := by
  intro q hq
  simp only [selectMinBasisOps] at hq
  have hfoldr : ∀ ds : List ℕ,
      q ∈ (ds.map (fun d => keptAtDegOps (effectiveFieldOps K) m d
        (normHomogGensOps (effectiveFieldOps K) m Y))).foldr (· ++ ·) [] →
      q ∈ normHomogGensOps (effectiveFieldOps K) m Y := by
    intro ds
    induction ds with
    | nil => intro h; simp at h
    | cons d ds ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons, List.mem_append] at h
      rcases h with h | h
      · exact (keptAtDegOps_mem m d (normHomogGensOps (effectiveFieldOps K) m Y) q h).1
      · exact ih h
  exact hfoldr _ hq

private lemma mem_keptAtDegOps_of_mem_selectMinBasisOps {K : Type*} [Field K] [DecidableEq K]
    (m d : ℕ) (Y : RawPolyList ℕ K)
    (h : d ≤ maxDegOps (normHomogGensOps (effectiveFieldOps K) m Y)) :
    ∀ q ∈ keptAtDegOps (effectiveFieldOps K) m d (normHomogGensOps (effectiveFieldOps K) m Y),
      q ∈ selectMinBasisOps (effectiveFieldOps K) m Y := by
  intro q hq
  simp only [selectMinBasisOps]
  have hmem : d ∈ List.range (maxDegOps (normHomogGensOps (effectiveFieldOps K) m Y) + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le h)
  have hfoldr : ∀ ds : List ℕ, d ∈ ds →
      q ∈ (ds.map (fun d' => keptAtDegOps (effectiveFieldOps K) m d'
        (normHomogGensOps (effectiveFieldOps K) m Y))).foldr (· ++ ·) [] := by
    intro ds hds
    induction ds with
    | nil => simp at hds
    | cons a ds ih =>
      simp only [List.mem_cons] at hds
      simp only [List.map_cons, List.foldr_cons, List.mem_append]
      rcases hds with rfl | hds
      · exact Or.inl hq
      · exact Or.inr (ih hds)
  exact hfoldr _ hmem

private lemma evalWordProdGen_append {K : Type*} [Field K] (m : ℕ)
    (G : List (RawPoly ℕ K × ℕ)) (u v : List ℕ) :
    evalWordProdGen m G (u ++ v) = evalWordProdGen m G u * evalWordProdGen m G v := by
  simp [evalWordProdGen, List.map_append, List.prod_append]

private noncomputable def decomposableSubmodule (K : Type*) [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K) (d : ℕ) : Submodule K (FreeAlgebra K (Fin m)) :=
  let G := normHomogGensOps (effectiveFieldOps K) m Y
  Submodule.span K ((fun u => evalWordProdGen m G u) '' {u | u ∈ decomposableWordList G d})

private lemma decomposableSubmodule_homog {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m)
    (d : ℕ) {p : FreeAlgebra K (Fin m)} (hp : p ∈ decomposableSubmodule K m Y d) :
    ∀ w : List (Fin m), coeff w p ≠ 0 → w.length = d := by
  let G := normHomogGensOps (effectiveFieldOps K) m Y
  have hG_pos := normHomogGensOps_weights_pos m Y hY_homog hY_vars
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨u, hu, rfl⟩ w hw
    have huW := (wordsOfWeight_mem_iff (G.map Prod.snd) hG_pos d u).mp (List.mem_filter.mp hu).1
    simp only [List.length_map] at huW
    rw [evalWordProdGen_homog_deg m Y hY_homog hY_vars huW.1 w hw, huW.2]
  · intro w hw; rw [coeff_zero] at hw; exact absurd rfl hw
  · intro x y _ _ hx hy w hw
    rw [coeff_add] at hw
    by_cases hxw : coeff w x = 0
    · simp only [hxw, zero_add] at hw; exact hy w hw
    · exact hx w hxw
  · intro c x _ hx w hw
    rw [coeff_smul] at hw
    exact hx w (right_ne_zero_of_mul hw)

private lemma keptAtDegOps_prefix_props {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m)
    (d : ℕ) :
    let G := normHomogGensOps (effectiveFieldOps K) m Y
    ∀ k : ℕ, k ≤ G.length →
      ((G.take k).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
        (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2 ⊆
        keptAtDegOps (effectiveFieldOps K) m d G ∧
      (Submodule.span K (listToVec (m ^ d) ''
          {r | r ∈ ((G.take k).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
            (decomposableRowsOps (effectiveFieldOps K) m G d, [])).1}) =
        Submodule.map (wordVecLin K m d)
          (decomposableSubmodule K m Y d ⊔
            Submodule.span K ((fun q => evalRawPolyFin m q.1) ''
              {q | q ∈ ((G.take k).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
                (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2}))) ∧
      (∀ q ∈ G.take k, q.2 = d →
        evalRawPolyFin m q.1 ∈ decomposableSubmodule K m Y d ⊔
          Submodule.span K ((fun r => evalRawPolyFin m r.1) ''
            {r | r ∈ ((G.take k).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
              (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2})) ∧
      (∀ c : Fin ((G.take k).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
          (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2.length → K,
        (∑ i, c i • evalRawPolyFin m
          (((G.take k).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
            (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2)[i].1) ∈
          decomposableSubmodule K m Y d →
        c = 0) := by
  intro G k hk
  have hG_pos := normHomogGensOps_weights_pos m Y hY_homog hY_vars
  have hsub_foldl : ∀ (ys : List (RawPoly ℕ K × ℕ))
      (s : List (List K) × List (RawPoly ℕ K × ℕ)),
      s.2 ⊆ (ys.foldl (keptAtDegStepOps (effectiveFieldOps K) m d) s).2 := by
    intro ys
    induction ys with
    | nil => intro s r hr; exact hr
    | cons y ys ihys =>
      intro s r hr
      apply ihys
      dsimp only [keptAtDegStepOps]
      split_ifs <;> simp_all
  have hst_sub : ∀ (j : ℕ) (hj : j ≤ G.length),
      ((G.take j).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
        (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2 ⊆
      keptAtDegOps (effectiveFieldOps K) m d G := by
    intro j hj r hr
    have hsplit : G.take j ++ G.drop j = G := List.take_append_drop j G
    change r ∈ (G.foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
      (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2
    nth_rw 2 [← hsplit]
    rw [List.foldl_append]
    exact hsub_foldl (G.drop j) _ hr
  induction k with
  | zero =>
    refine ⟨fun _ h => by simp at h, ?_, fun _ h => by simp at h, fun c _ => funext fun i => i.elim0⟩
    simp only [List.take_zero, List.foldl_nil, List.not_mem_nil, Set.ofPred_false, Set.image_empty,
      Submodule.span_empty, sup_bot_eq]
    dsimp only [decomposableSubmodule]
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, decomposableRowsOps, List.mem_map]
    constructor
    · rintro ⟨r, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨evalWordProdGen m G u, ⟨u, hu, rfl⟩, ?_⟩
      have hvars_prod := evalWordProdOps_vars_lt m G
        (fun q hq => (normHomogGensOps_prop m Y hY_homog hY_vars hq).2.2.1) u
      rw [wordVecLin_rawPolyToWordVecOps m d _ hvars_prod, evalRawPolyFin_evalWordProdOps]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨rawPolyToWordVecOps (effectiveFieldOps K) m d (evalWordProdOps (effectiveFieldOps K) G u),
        ⟨u, hu, rfl⟩, ?_⟩
      have hvars_prod := evalWordProdOps_vars_lt m G
        (fun q hq => (normHomogGensOps_prop m Y hY_homog hY_vars hq).2.2.1) u
      rw [wordVecLin_rawPolyToWordVecOps m d _ hvars_prod, evalRawPolyFin_evalWordProdOps]
  | succ k ih =>
    have hk_lt : k < G.length := hk
    obtain ⟨_, ih_span, ih_mem, ih_indep⟩ := ih (Nat.le_of_lt hk_lt)
    let st := (G.take k).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
      (decomposableRowsOps (effectiveFieldOps K) m G d, [])
    let x := G[k]
    have hxG : x ∈ G := List.getElem_mem hk_lt
    have hx_prop := normHomogGensOps_prop m Y hY_homog hY_vars hxG
    have htake : G.take (k + 1) = G.take k ++ [x] := List.take_succ_eq_append_getElem hk_lt
    have hstep_eq : (G.take (k + 1)).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
        (decomposableRowsOps (effectiveFieldOps K) m G d, []) =
        keptAtDegStepOps (effectiveFieldOps K) m d st x := by
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hst_sub_k : st.2 ⊆ keptAtDegOps (effectiveFieldOps K) m d G := hst_sub k (Nat.le_of_lt hk_lt)
    have hhom_span : ∀ p ∈ decomposableSubmodule K m Y d ⊔
        Submodule.span K ((fun q => evalRawPolyFin m q.1) '' {q | q ∈ st.2}),
        ∀ w : List (Fin m), coeff w p ≠ 0 → w.length = d := by
      intro p hp
      rw [Submodule.mem_sup] at hp
      rcases hp with ⟨p1, hp1, p2, hp2, rfl⟩
      have hp1_hom := decomposableSubmodule_homog m Y hY_homog hY_vars d hp1
      have hp2_hom : ∀ w : List (Fin m), coeff w p2 ≠ 0 → w.length = d := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp2
        · rintro _ ⟨q, hq, rfl⟩ w hw
          have hq_mem := keptAtDegOps_mem m d G q (hst_sub_k hq)
          have hq_prop := normHomogGensOps_prop m Y hY_homog hY_vars hq_mem.1
          rw [hq_prop.2.2.2.2.2 w hw, hq_mem.2]
        · intro w hw; rw [coeff_zero] at hw; exact absurd rfl hw
        · intro a b _ _ ha hb w hw
          rw [coeff_add] at hw
          by_cases haw : coeff w a = 0
          · simp only [haw, zero_add] at hw; exact hb w hw
          · exact ha w haw
        · intro c a _ ha w hw
          rw [coeff_smul] at hw
          exact ha w (right_ne_zero_of_mul hw)
      intro w hw
      rw [coeff_add] at hw
      by_cases h1 : coeff w p1 = 0
      · simp only [h1, zero_add] at hw; exact hp2_hom w hw
      · exact hp1_hom w h1
    by_cases hxd : x.2 = d
    · let v := rawPolyToWordVecOps (effectiveFieldOps K) m d x.1
      have hv_eq : listToVec (m ^ d) v = wordVecLin K m d (evalRawPolyFin m x.1) :=
        wordVecLin_rawPolyToWordVecOps m d x.1 hx_prop.2.2.1
      have hin_iff : inSpanOps (effectiveFieldOps K) (m ^ d) st.1 v = true ↔
          listToVec (m ^ d) v ∈ Submodule.span K (listToVec (m ^ d) '' {r | r ∈ st.1}) := by
        have hmap := inSpanOps_map (effectiveFieldOpsHom K) (m ^ d) st.1 v
        have hid1 : st.1.map (List.map id) = st.1 := by simp
        have hid2 : v.map id = v := by simp
        rw [hid1, hid2] at hmap
        rw [hmap, gaussReduce_mem_span_iff]
      by_cases hsp : inSpanOps (effectiveFieldOps K) (m ^ d) st.1 v = true
      · have hst' : (G.take (k + 1)).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
            (decomposableRowsOps (effectiveFieldOps K) m G d, []) = st := by
          rw [hstep_eq]; simp [keptAtDegStepOps, hxd, v, hsp]
        have hx_in : evalRawPolyFin m x.1 ∈ decomposableSubmodule K m Y d ⊔
            Submodule.span K ((fun r => evalRawPolyFin m r.1) '' {r | r ∈ st.2}) := by
          have hmem_vec := hin_iff.mp hsp
          rw [hv_eq, ih_span, Submodule.mem_map] at hmem_vec
          rcases hmem_vec with ⟨p, hp, hpeq⟩
          have hdiff : evalRawPolyFin m x.1 - p = 0 := by
            refine wordVecLin_inj_on_homog m d ?_ ?_
            · intro w hw
              rw [coeff_sub] at hw
              by_cases h1 : coeff w (evalRawPolyFin m x.1) = 0
              · simp only [h1, zero_sub, neg_ne_zero] at hw
                exact hhom_span p hp w hw
              · exact hxd ▸ hx_prop.2.2.2.2.2 w h1
            · rw [map_sub, hpeq, sub_self]
          rw [sub_eq_zero.mp hdiff]
          exact hp
        refine ⟨hst'.symm ▸ hst_sub_k, hst'.symm ▸ ih_span, ?_, ?_⟩
        · intro q hq hqd
          rw [hst']
          rw [htake, List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact ih_mem q hq hqd
          · exact hx_in
        · let P : List (List K) × List (RawPoly ℕ K × ℕ) → Prop := fun s =>
              ∀ c : Fin s.2.length → K,
                (∑ i, c i • evalRawPolyFin m s.2[i].1) ∈ decomposableSubmodule K m Y d → c = 0
          exact @Eq.subst _ P st _ hst'.symm ih_indep
      · have hst' : (G.take (k + 1)).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
            (decomposableRowsOps (effectiveFieldOps K) m G d, []) =
            (v :: st.1, st.2 ++ [x]) := by
          rw [hstep_eq]; simp [keptAtDegStepOps, hxd, v, hsp]
        refine ⟨hst_sub (k + 1) hk, ?_, ?_, ?_⟩
        · rw [hst']
          have h1 : Submodule.span K (listToVec (m ^ d) '' {r | r ∈ v :: st.1}) =
              Submodule.span K (insert (listToVec (m ^ d) v) (listToVec (m ^ d) '' {r | r ∈ st.1})) := by
            congr 1; ext u
            simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_cons]
            constructor
            · rintro ⟨r, rfl | hr, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨r, hr, rfl⟩
            · rintro (rfl | ⟨r, hr, rfl⟩)
              · exact ⟨v, Or.inl rfl, rfl⟩
              · exact ⟨r, Or.inr hr, rfl⟩
          have h2 : Submodule.span K ((fun q => evalRawPolyFin m q.1) '' {q | q ∈ st.2 ++ [x]}) =
              Submodule.span K (insert (evalRawPolyFin m x.1) ((fun q => evalRawPolyFin m q.1) '' {q | q ∈ st.2})) := by
            congr 1; ext u
            simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨q, hq | rfl, rfl⟩
              · exact Or.inr ⟨q, hq, rfl⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨q, hq, rfl⟩)
              · exact ⟨x, Or.inr rfl, rfl⟩
              · exact ⟨q, Or.inl hq, rfl⟩
          have hms : Submodule.map (wordVecLin K m d) (K ∙ evalRawPolyFin m x.1) = K ∙ listToVec (m ^ d) v := by
            rw [Submodule.map_span, Set.image_singleton, hv_eq]
          rw [h1, h2, Submodule.span_insert, Submodule.span_insert, ih_span]
          simp only [Submodule.map_sup]
          rw [hms]
          simp only [sup_comm, sup_assoc]
          rfl
        · intro q hq hqd
          rw [hst']
          rw [htake, List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · have hm := ih_mem q hq hqd
            rcases Submodule.mem_sup.mp hm with ⟨a, ha, b, hb, hab⟩
            rw [← hab]
            refine Submodule.add_mem _ (Submodule.mem_sup_left ha)
              (Submodule.mem_sup_right (Submodule.span_mono ?_ hb))
            intro y hy
            simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_append] at hy ⊢
            rcases hy with ⟨r, hr, rfl⟩
            exact ⟨r, Or.inl hr, rfl⟩
          · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
            exact ⟨x, by simp, rfl⟩
        · let P : List (List K) × List (RawPoly ℕ K × ℕ) → Prop := fun s =>
              ∀ c : Fin s.2.length → K,
                (∑ i, c i • evalRawPolyFin m s.2[i].1) ∈ decomposableSubmodule K m Y d → c = 0
          refine @Eq.subst _ P (v :: st.1, st.2 ++ [x]) _ hst'.symm ?_
          intro c hc
          change (∑ i : Fin (st.2 ++ [x]).length, c i • evalRawPolyFin m (st.2 ++ [x])[i].1) ∈
            decomposableSubmodule K m Y d at hc
          let last : Fin (st.2 ++ [x]).length := ⟨st.2.length, by simp⟩
          have hle_st : st.2.length ≤ (st.2 ++ [x]).length := by simp
          have hsum_split : (∑ i : Fin (st.2 ++ [x]).length, c i • evalRawPolyFin m (st.2 ++ [x])[i].1) =
              c last • evalRawPolyFin m x.1 +
                ∑ i : Fin st.2.length, c (Fin.castLE hle_st i) • evalRawPolyFin m st.2[i].1 := by
            have hlen : (st.2 ++ [x]).length = st.2.length + 1 := by simp
            rw [Fintype.sum_equiv (finCongr hlen) _ (fun i =>
              c (Fin.cast hlen.symm i) • evalRawPolyFin m (st.2 ++ [x])[Fin.cast hlen.symm i].1)
              (fun i => by simp)]
            rw [Fin.sum_univ_castSucc, add_comm]
            refine congrArg₂ (· + ·) ?_ ?_
            · have hi : Fin.cast hlen.symm (Fin.last st.2.length) = last := Fin.ext (by simp [last])
              have hterm : c (Fin.cast hlen.symm (Fin.last st.2.length)) •
                  evalRawPolyFin m (st.2 ++ [x])[Fin.cast hlen.symm (Fin.last st.2.length)].1 =
                  c last • evalRawPolyFin m x.1 := by
                rw [congrArg (fun idx : Fin (st.2 ++ [x]).length =>
                  c idx • evalRawPolyFin m (st.2 ++ [x])[idx].1) hi]
                simp [last]
              exact hterm
            · refine Finset.sum_congr rfl fun i _ => ?_
              have hi : Fin.cast hlen.symm i.castSucc = Fin.castLE hle_st i := Fin.ext rfl
              rw [congrArg (fun idx : Fin (st.2 ++ [x]).length =>
                c idx • evalRawPolyFin m (st.2 ++ [x])[idx].1) hi]
              simp [List.getElem_append_left i.isLt]
          by_cases hcl : c last = 0
          · have hmem_D : (∑ i : Fin st.2.length,
                c (Fin.castLE hle_st i) • evalRawPolyFin m st.2[i].1) ∈
                decomposableSubmodule K m Y d := by
              rw [hsum_split, hcl, zero_smul, zero_add] at hc
              exact hc
            have hc0 := ih_indep (fun i => c (Fin.castLE hle_st i)) hmem_D
            ext i
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using i.isLt)) with hi | hi
            · have hieq : (Fin.castLE hle_st ⟨i.1, hi⟩ : Fin (st.2 ++ [x]).length) = i := Fin.ext rfl
              rw [← hieq]
              exact congrFun hc0 ⟨i.1, hi⟩
            · have hil : i = last := Fin.ext hi
              rw [hil, hcl]; rfl
          · exfalso
            have hx_in : evalRawPolyFin m x.1 ∈ decomposableSubmodule K m Y d ⊔
                Submodule.span K ((fun r => evalRawPolyFin m r.1) '' {r | r ∈ st.2}) := by
              rw [hsum_split] at hc
              have h1 : c last • evalRawPolyFin m x.1 ∈ decomposableSubmodule K m Y d ⊔
                  Submodule.span K ((fun r => evalRawPolyFin m r.1) '' {r | r ∈ st.2}) := by
                have hsum_mem : (∑ i : Fin st.2.length,
                    c (Fin.castLE hle_st i) • evalRawPolyFin m st.2[i].1) ∈
                    decomposableSubmodule K m Y d ⊔
                      Submodule.span K ((fun r => evalRawPolyFin m r.1) '' {r | r ∈ st.2}) :=
                  Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ =>
                    Submodule.smul_mem _ _ (Submodule.subset_span ⟨st.2[i], List.getElem_mem i.isLt, rfl⟩))
                have hadd : (c last • evalRawPolyFin m x.1 +
                    ∑ i : Fin st.2.length, c (Fin.castLE hle_st i) • evalRawPolyFin m st.2[i].1) -
                    ∑ i : Fin st.2.length, c (Fin.castLE hle_st i) • evalRawPolyFin m st.2[i].1 ∈
                    decomposableSubmodule K m Y d ⊔
                      Submodule.span K ((fun r => evalRawPolyFin m r.1) '' {r | r ∈ st.2}) :=
                  Submodule.sub_mem _ (Submodule.mem_sup_left hc) hsum_mem
                simpa using hadd
              have h2 := Submodule.smul_mem _ (c last)⁻¹ h1
              simpa [hcl] using h2
            have hvec_mem : listToVec (m ^ d) v ∈ Submodule.span K (listToVec (m ^ d) '' {r | r ∈ st.1}) := by
              rw [hv_eq, ih_span]
              exact Submodule.mem_map_of_mem hx_in
            exact hsp (hin_iff.mpr hvec_mem)
    · have hst' : (G.take (k + 1)).foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
          (decomposableRowsOps (effectiveFieldOps K) m G d, []) = st := by
        rw [hstep_eq]; simp [keptAtDegStepOps, hxd]
      refine ⟨hst'.symm ▸ hst_sub_k, hst'.symm ▸ ih_span, ?_, ?_⟩
      · intro q hq hqd
        rw [hst']
        rw [htake, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact ih_mem q hq hqd
        · exact absurd hqd hxd
      · let P : List (List K) × List (RawPoly ℕ K × ℕ) → Prop := fun s =>
            ∀ c : Fin s.2.length → K,
              (∑ i, c i • evalRawPolyFin m s.2[i].1) ∈ decomposableSubmodule K m Y d → c = 0
        exact @Eq.subst _ P st _ hst'.symm ih_indep

private lemma keptAtDegOps_nodup {K : Type*} [Field K] [DecidableEq K]
    (m d : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    (keptAtDegOps (effectiveFieldOps K) m d (normHomogGensOps (effectiveFieldOps K) m Y)).Nodup := by
  let G := normHomogGensOps (effectiveFieldOps K) m Y
  let Kd := keptAtDegOps (effectiveFieldOps K) m d G
  have hpref := keptAtDegOps_prefix_props m Y hY_homog hY_vars d G.length le_rfl
  have htl : G.take G.length = G := List.take_length
  have hpref_indep : ∀ c : Fin Kd.length → K,
      (∑ i, c i • evalRawPolyFin m Kd[i].1) ∈ decomposableSubmodule K m Y d → c = 0 := by
    let P : List (RawPoly ℕ K × ℕ) → Prop := fun xs =>
      ∀ c : Fin (xs.foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
        (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2.length → K,
      (∑ i, c i • evalRawPolyFin m (xs.foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
        (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2[i].1) ∈
        decomposableSubmodule K m Y d → c = 0
    exact (htl ▸ (hpref.2.2.2 : P (G.take G.length)) : P G)
  change Kd.Nodup
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  by_contra hne
  let c0 : Fin Kd.length → K := fun x => if x = a then 1 else if x = b then -1 else 0
  have hsum0 : (∑ x : Fin Kd.length, c0 x • evalRawPolyFin m Kd[x].1) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩)]
    have hrest : (∑ x ∈ (Finset.univ.erase a).erase b, c0 x • evalRawPolyFin m Kd[x].1) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [c0, hxa, hxb]
    have hca : c0 a = 1 := by simp [c0]
    have hcb : c0 b = -1 := by simp [c0, Ne.symm hne]
    have hab1 : Kd[a].1 = Kd[b].1 := congrArg Prod.fst hab
    rw [hrest, add_zero, hca, hcb, one_smul, neg_one_smul, hab1, add_neg_cancel]
  have hc0 := hpref_indep c0 (by rw [hsum0]; exact Submodule.zero_mem _)
  have hca := congrFun hc0 a
  simp [c0] at hca

private lemma weightSum_cons_getElem {K : Type*} (G : List (RawPoly ℕ K × ℕ))
    (a : ℕ) (ha : a < G.length) (as : List ℕ) :
    weightSum (G.map Prod.snd) (a :: as) = G[a].2 + weightSum (G.map Prod.snd) as := by
  simp [weightSum_cons, List.getD_eq_getElem?_getD, ha]

private lemma adjoin_selectMinBasisOps_eq {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    Algebra.adjoin K ((fun q => evalRawPolyFin m q.1) ''
        {q | q ∈ selectMinBasisOps (effectiveFieldOps K) m Y}) =
      Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y}) := by
  let G := normHomogGensOps (effectiveFieldOps K) m Y
  let B := selectMinBasisOps (effectiveFieldOps K) m Y
  let SB := Algebra.adjoin K ((fun q => evalRawPolyFin m q.1) '' {q | q ∈ B})
  have hG_pos := normHomogGensOps_weights_pos m Y hY_homog hY_vars
  rw [adjoin_normHomogGensOps_eq m Y hY_homog hY_vars]
  refine le_antisymm ?_ ?_
  · apply Algebra.adjoin_le
    rintro _ ⟨q, hq, rfl⟩
    exact Algebra.subset_adjoin ⟨q, mem_selectMinBasisOps_sub m Y q hq, rfl⟩
  · apply Algebra.adjoin_le
    suffices hdeg : ∀ d : ℕ, ∀ g ∈ G, g.2 = d → evalRawPolyFin m g.1 ∈ SB by
      rintro _ ⟨g, hg, rfl⟩
      exact hdeg g.2 g hg rfl
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro g hg hgd
      have hd_max : d ≤ maxDegOps G := hgd ▸ le_maxDegOps_of_mem hg
      have hdecomp : ∀ u ∈ decomposableWordList G d, evalWordProdGen m G u ∈ SB := by
        intro u hu
        simp only [decomposableWordList, List.mem_filter, decide_eq_true_eq] at hu
        rcases hu with ⟨huW, huLen⟩
        have hws := (wordsOfWeight_mem_iff (G.map Prod.snd) hG_pos d u).mp huW
        simp only [List.length_map] at hws
        have hall : ∀ i ∈ u, evalRawPolyFin m (G.getD i ([], 0)).1 ∈ SB := by
          intro i hi
          have hilt : i < G.length := hws.1 i hi
          have hget : G.getD i ([], 0) = G[i] := by simp [List.getD_eq_getElem?_getD, hilt]
          rw [hget]
          have hiG : G[i] ∈ G := List.getElem_mem hilt
          have hlt : G[i].2 < d := by
            have haux : ∀ (ts : List ℕ) (j : ℕ), j ∈ ts → (hj : j < G.length) →
                (∀ y ∈ ts, y < G.length) → G[j].2 ≤ weightSum (G.map Prod.snd) ts := by
              intro ts j hj hj_lt hbd
              induction ts with
              | nil => simp at hj
              | cons c cs ihcs =>
                have hc_lt : c < G.length := hbd c (by simp)
                rw [weightSum_cons_getElem G c hc_lt cs]
                rw [List.mem_cons] at hj
                rcases hj with rfl | hj
                · omega
                · have := ihcs hj (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
                  omega
            have hstrict : ∀ (ts : List ℕ) (j : ℕ), j ∈ ts → (hj : j < G.length) →
                2 ≤ ts.length → (∀ y ∈ ts, y < G.length) →
                G[j].2 < weightSum (G.map Prod.snd) ts := by
              intro ts j hj hj_lt hlen2 hbd
              cases ts with
              | nil => simp at hj
              | cons a as =>
                cases as with
                | nil => simp at hlen2
                | cons b bs =>
                  have ha_lt : a < G.length := hbd a (by simp)
                  have hb_lt : b < G.length := hbd b (by simp)
                  have ha1 : 1 ≤ G[a].2 := (normHomogGensOps_prop m Y hY_homog hY_vars
                    (List.getElem_mem ha_lt)).2.2.2.1
                  have hb1 : 1 ≤ G[b].2 := (normHomogGensOps_prop m Y hY_homog hY_vars
                    (List.getElem_mem hb_lt)).2.2.2.1
                  rw [weightSum_cons_getElem G a ha_lt (b :: bs),
                    weightSum_cons_getElem G b hb_lt bs]
                  rw [List.mem_cons] at hj
                  rcases hj with rfl | hj
                  · omega
                  · have := haux (b :: bs) j hj hj_lt (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
                    rw [weightSum_cons_getElem G b hb_lt bs] at this
                    omega
            rw [← hws.2]
            exact hstrict u i hi hilt huLen hws.1
          exact ih G[i].2 hlt G[i] hiG rfl
        have hprod : ∀ l : List ℕ, (∀ i ∈ l, evalRawPolyFin m (G.getD i ([], 0)).1 ∈ SB) →
            evalWordProdGen m G l ∈ SB := by
          intro l hl
          induction l with
          | nil => simp [evalWordProdGen, SB.one_mem]
          | cons a as ihl =>
            simp only [evalWordProdGen, List.map_cons, List.prod_cons]
            exact SB.mul_mem (hl a (by simp)) (ihl fun y hy => hl y (by simp [hy]))
        exact hprod u hall
      have hD_le : decomposableSubmodule K m Y d ≤ SB.toSubmodule := by
        rw [decomposableSubmodule, Submodule.span_le]
        rintro _ ⟨u, hu, rfl⟩
        exact hdecomp u hu
      have hK_le : Submodule.span K ((fun q => evalRawPolyFin m q.1) ''
          {q | q ∈ keptAtDegOps (effectiveFieldOps K) m d G}) ≤ SB.toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨q, hq, rfl⟩
        exact Algebra.subset_adjoin ⟨q, mem_keptAtDegOps_of_mem_selectMinBasisOps m d Y hd_max q hq, rfl⟩
      have hpref := keptAtDegOps_prefix_props m Y hY_homog hY_vars d G.length le_rfl
      have hpmem : ∀ q ∈ G, q.2 = d → evalRawPolyFin m q.1 ∈
          decomposableSubmodule K m Y d ⊔
            Submodule.span K ((fun r => evalRawPolyFin m r.1) '' {r | r ∈ keptAtDegOps (effectiveFieldOps K) m d G}) := by
        let P : List (RawPoly ℕ K × ℕ) → Prop := fun xs =>
          ∀ q ∈ xs, q.2 = d → evalRawPolyFin m q.1 ∈ decomposableSubmodule K m Y d ⊔
            Submodule.span K ((fun r => evalRawPolyFin m r.1) ''
              {r | r ∈ (xs.foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
                (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2})
        exact (List.take_length (l := G) ▸ (hpref.2.2.1 : P (G.take G.length)) : P G)
      exact (sup_le hD_le hK_le) (hpmem g hg hgd)

private lemma augSqSubmodule_homogPart_mem_decomposable {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m)
    {x : Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})}
    (hx : x ∈ augSqSubmodule (Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})))
    (d : ℕ) :
    homogPart d x.1 ∈ decomposableSubmodule K m Y d := by
  let G := normHomogGensOps (effectiveFieldOps K) m Y
  let R := Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})
  have hG_pos := normHomogGensOps_weights_pos m Y hY_homog hY_vars
  have hR_eq : R = Algebra.adjoin K ((fun q => evalRawPolyFin m q.1) '' {q | q ∈ G}) :=
    adjoin_normHomogGensOps_eq m Y hY_homog hY_vars
  let SpanAll : Submodule K (FreeAlgebra K (Fin m)) :=
    Submodule.span K ((fun u => evalWordProdGen m G u) '' {u | ∀ i ∈ u, i < G.length})
  let SpanPos : Submodule K (FreeAlgebra K (Fin m)) :=
    Submodule.span K ((fun u => evalWordProdGen m G u) '' {u | 1 ≤ u.length ∧ ∀ i ∈ u, i < G.length})
  let SpanTwo : Submodule K (FreeAlgebra K (Fin m)) :=
    Submodule.span K ((fun u => evalWordProdGen m G u) '' {u | 2 ≤ u.length ∧ ∀ i ∈ u, i < G.length})
  have hR_span : ∀ a : FreeAlgebra K (Fin m), a ∈ R → a ∈ SpanAll := by
    intro a ha
    rw [hR_eq] at ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      apply Submodule.subset_span
      refine ⟨[i], fun j hj => by simp only [List.mem_singleton] at hj; subst hj; exact hi, ?_⟩
      simp [evalWordProdGen, List.getD_eq_getElem?_getD, hi]
    · intro c
      rw [Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem _ c (Submodule.subset_span ⟨[], fun _ h => by simp at h, ?_⟩)
      simp [evalWordProdGen]
    · intro a b _ _ ha' hb'
      exact Submodule.add_mem _ ha' hb'
    · intro a b _ _ ha' hb'
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha'
      · rintro _ ⟨u, hu, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb'
        · rintro _ ⟨v, hv, rfl⟩
          apply Submodule.subset_span
          refine ⟨u ++ v, fun j hj => ?_, evalWordProdGen_append m G u v⟩
          rw [List.mem_append] at hj
          rcases hj with hj | hj <;> [exact hu j hj; exact hv j hj]
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx' hy'; rw [mul_add]; exact Submodule.add_mem _ hx' hy'
        · intro c x _ hx'; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx'
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro x y _ _ hx' hy'; rw [add_mul]; exact Submodule.add_mem _ hx' hy'
      · intro c x _ hx'; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx'
  have haug_span : ∀ a : R, a ∈ augSubmodule R → a.1 ∈ SpanPos := by
    intro a ha
    have ha' : a.1 ∈ SpanAll := hR_span a.1 a.2
    have hcoeff0 : coeff ([] : List (Fin m)) a.1 = 0 := by
      simpa [mem_augSubmodule_iff] using ha
    have hsplit_all : ∀ z ∈ SpanAll, ∃ c : K, z - c • (1 : FreeAlgebra K (Fin m)) ∈ SpanPos := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨u, hu, rfl⟩
        cases u with
        | nil =>
          refine ⟨1, ?_⟩
          simp [evalWordProdGen]
        | cons i is =>
          refine ⟨0, ?_⟩
          simp only [zero_smul, sub_zero]
          exact Submodule.subset_span ⟨i :: is, ⟨by simp, hu⟩, rfl⟩
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨cx, hx'⟩ ⟨cy, hy'⟩
        refine ⟨cx + cy, ?_⟩
        convert Submodule.add_mem SpanPos hx' hy' using 1
        rw [add_smul]; abel
      · rintro r x _ ⟨cx, hx'⟩
        refine ⟨r * cx, ?_⟩
        convert Submodule.smul_mem SpanPos r hx' using 1
        rw [smul_sub, smul_smul]
    obtain ⟨c, hc⟩ := hsplit_all a.1 ha'
    have hpos_coeff0 : ∀ z ∈ SpanPos, coeff ([] : List (Fin m)) z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨u, ⟨huLen, huBd⟩, rfl⟩
        by_contra hnz
        have hdeg := evalWordProdGen_homog_deg m Y hY_homog hY_vars huBd [] hnz
        simp only [List.length_nil] at hdeg
        cases u with
        | nil => simp at huLen
        | cons i is =>
          have hi : i < G.length := huBd i (by simp)
          have h1 : 1 ≤ G[i].2 := (normHomogGensOps_prop m Y hY_homog hY_vars
            (List.getElem_mem hi)).2.2.2.1
          change 0 = weightSum (G.map Prod.snd) (i :: is) at hdeg
          rw [weightSum_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
            Option.getD_some, List.getElem_map] at hdeg
          omega
      · exact coeff_zero _
      · intro x y _ _ hx' hy'; rw [coeff_add, hx', hy', add_zero]
      · intro r x _ hx'; rw [coeff_smul, hx', mul_zero]
    have hc0 : c = 0 := by
      have h0 := hpos_coeff0 _ hc
      rw [coeff_sub, coeff_smul, hcoeff0, zero_sub] at h0
      have h1 : coeff ([] : List (Fin m)) (1 : FreeAlgebra K (Fin m)) = 1 := by simp [coeff_one]
      rw [h1, mul_one, neg_eq_zero] at h0
      exact h0
    simpa [hc0] using hc
  have hsq_span : ∀ z : R, z ∈ augSqSubmodule R → z.1 ∈ SpanTwo := by
    intro z hz
    dsimp only [augSqSubmodule] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' := haug_span a ha
      have hb' := haug_span b hb
      change a.1 * b.1 ∈ SpanTwo
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha'
      · rintro _ ⟨u, ⟨huLen, huBd⟩, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb'
        · rintro _ ⟨v, ⟨hvLen, hvBd⟩, rfl⟩
          apply Submodule.subset_span
          refine ⟨u ++ v, ⟨by simp; omega, fun j hj => ?_⟩, evalWordProdGen_append m G u v⟩
          rw [List.mem_append] at hj
          rcases hj with hj | hj <;> [exact huBd j hj; exact hvBd j hj]
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx' hy'; rw [mul_add]; exact Submodule.add_mem _ hx' hy'
        · intro c x _ hx'; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx'
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro x y _ _ hx' hy'; rw [add_mul]; exact Submodule.add_mem _ hx' hy'
      · intro c x _ hx'; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx'
    · exact Submodule.zero_mem _
    · intro a b _ _ ha' hb'; exact Submodule.add_mem _ ha' hb'
    · intro c a _ ha'; exact Submodule.smul_mem _ c ha'
  have hx2 : x.1 ∈ SpanTwo := hsq_span x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx2
  · rintro _ ⟨u, ⟨huLen, huBd⟩, rfl⟩
    by_cases hwd : weightSum (G.map Prod.snd) u = d
    · have hhom : homogPart d (evalWordProdGen m G u) = evalWordProdGen m G u := by
        apply homogPart_eq_self_of_forall_len
        intro w hw
        rw [evalWordProdGen_homog_deg m Y hY_homog hY_vars huBd w hw, hwd]
      rw [hhom]
      apply Submodule.subset_span
      refine ⟨u, ?_, rfl⟩
      simp only [decomposableWordList, List.mem_filter, decide_eq_true_eq]
      refine ⟨(wordsOfWeight_mem_iff (G.map Prod.snd) hG_pos d u).mpr ⟨?_, hwd⟩, huLen⟩
      simpa using huBd
    · have hzero : homogPart d (evalWordProdGen m G u) = 0 := by
        apply eq_zero_of_forall_coeff_zero
        intro w
        rw [coeff_homogPart]
        split_ifs with hwl
        · by_contra hnz
          have hdeg_w := evalWordProdGen_homog_deg m Y hY_homog hY_vars huBd w hnz
          change w.length = weightSum (G.map Prod.snd) u at hdeg_w
          omega
        · rfl
      rw [hzero]
      exact Submodule.zero_mem _
  · rw [homogPart_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha' hb'; rw [homogPart_add]; exact Submodule.add_mem _ ha' hb'
  · intro c a _ ha'; rw [homogPart_smul]; exact Submodule.smul_mem _ c ha'

private lemma selectMinBasisOps_coeff_zero {K : Type*} [Field K] [DecidableEq K]
    (m d : ℕ) (B Kd : List (RawPoly ℕ K × ℕ)) (D : Submodule K (FreeAlgebra K (Fin m)))
    (s : Finset (Fin B.length)) (c : Fin B.length → K) (i : Fin B.length)
    (hi : i ∈ s) (hid : B[i].2 = d)
    (hhom : (∑ j ∈ s.filter (fun j => B[j].2 = d), c j • evalRawPolyFin m B[j].1) ∈ D)
    (hnod : Kd.Nodup) (hinj : ∀ j₁ j₂ : Fin B.length, B[j₁] = B[j₂] → j₁ = j₂)
    (hbij : ∀ j : Fin B.length, B[j].2 = d → ∃ k : Fin Kd.length, Kd[k] = B[j])
    (hindep : ∀ cK : Fin Kd.length → K,
      (∑ k : Fin Kd.length, cK k • evalRawPolyFin m Kd[k].1) ∈ D → cK = 0) :
    c i = 0 := by
  let cK : Fin Kd.length → K := fun k =>
    ∑ j ∈ s.filter (fun j => B[j].2 = d), if Kd[k] = B[j] then c j else 0
  have hsumK : (∑ k : Fin Kd.length, cK k • evalRawPolyFin m Kd[k].1) =
      ∑ j ∈ s.filter (fun j => B[j].2 = d), c j • evalRawPolyFin m B[j].1 := by
    simp only [cK, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : B[j].2 = d := (Finset.mem_filter.mp hj).2
    obtain ⟨kj, hkj⟩ := hbij j hjd
    rw [Finset.sum_eq_single kj]
    · simp only [hkj, ↓reduceIte]
    · intro k _ hk_ne
      have hneq : Kd[k] ≠ B[j] := fun heq =>
        hk_ne ((List.nodup_iff_injective_getElem.mp hnod) (heq.trans hkj.symm))
      simp only [hneq, ↓reduceIte, zero_smul]
    · intro h; exact absurd (Finset.mem_univ kj) h
  rw [← hsumK] at hhom
  have hcK0 := hindep cK hhom
  obtain ⟨ki, hki⟩ := hbij i hid
  have hci := congrFun hcK0 ki
  simp only [cK, Pi.zero_apply] at hci
  rw [Finset.sum_eq_single i] at hci
  · rwa [ite_eq_left hki] at hci
  · intro j _ hji
    have hneq : Kd[ki] ≠ B[j] := fun heq => hji (hinj j i (heq.symm.trans hki))
    exact ite_eq_right hneq
  · intro hi'; exact absurd (Finset.mem_filter.mpr ⟨hi, hid⟩) hi'

private lemma linearIndependent_aug_mod_sq_selectMinBasisOps {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    let B := selectMinBasisOps (effectiveFieldOps K) m Y
    let R := Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})
    let f : FreeAlgebra K (Fin B.length) →ₐ[K] R :=
      FreeAlgebra.lift K fun j =>
        ⟨evalRawPolyFin m B[j].1, by
          change evalRawPolyFin m B[j].1 ∈ Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})
          rw [← adjoin_selectMinBasisOps_eq m Y hY_homog hY_vars]
          exact Algebra.subset_adjoin ⟨B[j], List.getElem_mem j.isLt, rfl⟩⟩
    Function.Surjective f ∧
    (∀ j : Fin B.length, f (FreeAlgebra.ι K j) ∈ augSubmodule R) ∧
    LinearIndependent K (fun j : Fin B.length => (augSqSubmodule R).mkQ (f (FreeAlgebra.ι K j))) := by
  intro B R f
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have hr' : r ∈ Algebra.adjoin K ((fun q => evalRawPolyFin m q.1) '' {q | q ∈ B}) := by
      rw [adjoin_selectMinBasisOps_eq m Y hY_homog hY_vars]; exact hr
    have hr_rng : (⟨r, hr⟩ : R) ∈ f.range := by
      let S := Algebra.adjoin K ((fun q => evalRawPolyFin m q.1) '' {q | q ∈ B})
      have hgen : ∀ y ∈ S, ∃ z : FreeAlgebra K (Fin B.length), (f z).1 = y := by
        intro y hy
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨q, hq, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
          refine ⟨FreeAlgebra.ι K ⟨j, hj⟩, ?_⟩
          simp [f]
        · intro c
          refine ⟨algebraMap K _ c, ?_⟩
          simp
        · rintro a b _ _ ⟨za, rfl⟩ ⟨zb, rfl⟩
          exact ⟨za + zb, by simp⟩
        · rintro a b _ _ ⟨za, rfl⟩ ⟨zb, rfl⟩
          exact ⟨za * zb, by simp⟩
      obtain ⟨z, hz⟩ := hgen r hr'
      exact ⟨z, Subtype.ext hz⟩
    exact hr_rng
  · intro j
    rw [mem_augSubmodule_iff]
    simp only [f, FreeAlgebra.lift_ι_apply]
    have hjG : B[j] ∈ normHomogGensOps (effectiveFieldOps K) m Y :=
      mem_selectMinBasisOps_sub m Y B[j] (List.getElem_mem j.isLt)
    have hprop := normHomogGensOps_prop m Y hY_homog hY_vars hjG
    by_contra hnz
    have hdeg := hprop.2.2.2.2.2 [] hnz
    simp only [List.length_nil] at hdeg
    omega
  · rw [linearIndependent_iff']
    intro s c hc i hi
    have hx_mem : (∑ j ∈ s, c j • f (FreeAlgebra.ι K j)) ∈ augSqSubmodule R := by
      have hmk : (augSqSubmodule R).mkQ (∑ j ∈ s, c j • f (FreeAlgebra.ι K j)) = 0 := by
        simpa [map_sum, map_smul] using hc
      exact (Submodule.Quotient.mk_eq_zero _).mp hmk
    let G := normHomogGensOps (effectiveFieldOps K) m Y
    let d := B[i].2
    have hhom_mem := augSqSubmodule_homogPart_mem_decomposable m Y hY_homog hY_vars hx_mem d
    have hsum_eq : homogPart d (∑ j ∈ s, c j • f (FreeAlgebra.ι K j)).1 =
        ∑ j ∈ s.filter (fun j => B[j].2 = d), c j • evalRawPolyFin m B[j].1 := by
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, homogPart_sum, homogPart_smul,
        f, FreeAlgebra.lift_ι_apply]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjG : B[j] ∈ G := mem_selectMinBasisOps_sub m Y B[j] (List.getElem_mem j.isLt)
      have hprop := normHomogGensOps_prop m Y hY_homog hY_vars hjG
      split_ifs with hjd
      · rw [homogPart_eq_self_of_forall_len]
        intro w hw
        rw [hprop.2.2.2.2.2 w hw, hjd]
      · have h0 : homogPart d (evalRawPolyFin m B[j].1) = 0 := by
          apply eq_zero_of_forall_coeff_zero
          intro w
          rw [coeff_homogPart]
          split_ifs with hwl
          · by_contra hnz
            exact hjd ((hprop.2.2.2.2.2 w hnz).symm.trans hwl)
          · rfl
        rw [h0, smul_zero]
    rw [hsum_eq] at hhom_mem
    let Kd := keptAtDegOps (effectiveFieldOps K) m d G
    have hpref := keptAtDegOps_prefix_props m Y hY_homog hY_vars d G.length le_rfl
    have htl : G.take G.length = G := List.take_length
    have hpref_indep : ∀ c : Fin Kd.length → K,
        (∑ i, c i • evalRawPolyFin m Kd[i].1) ∈ decomposableSubmodule K m Y d → c = 0 := by
      let P : List (RawPoly ℕ K × ℕ) → Prop := fun xs =>
        ∀ c : Fin (xs.foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
          (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2.length → K,
        (∑ i, c i • evalRawPolyFin m (xs.foldl (keptAtDegStepOps (effectiveFieldOps K) m d)
          (decomposableRowsOps (effectiveFieldOps K) m G d, [])).2[i].1) ∈
          decomposableSubmodule K m Y d → c = 0
      exact (htl ▸ (hpref.2.2.2 : P (G.take G.length)) : P G)
    have hnod_Kd : Kd.Nodup := keptAtDegOps_nodup m d Y hY_homog hY_vars
    have h_bij : ∀ j : Fin B.length, B[j].2 = d → ∃ k : Fin Kd.length, Kd[k] = B[j] := by
      intro j hjd
      have hj_mem : B[j] ∈ B := List.getElem_mem j.isLt
      have hds : B[j] ∈ ((List.range (maxDegOps G + 1)).map
          (fun d' => keptAtDegOps (effectiveFieldOps K) m d' G)).foldr (· ++ ·) [] := hj_mem
      have hfoldr : ∀ ds : List ℕ,
          B[j] ∈ (ds.map (fun d' => keptAtDegOps (effectiveFieldOps K) m d' G)).foldr (· ++ ·) [] →
          B[j] ∈ Kd := by
        intro ds hds'
        induction ds with
        | nil => simp at hds'
        | cons a ds' ih =>
          simp only [List.map_cons, List.foldr_cons, List.mem_append] at hds'
          rcases hds' with h | h
          · have ha := (keptAtDegOps_mem m a G B[j] h).2
            rw [ha] at hjd
            subst hjd
            exact h
          · exact ih h
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (hfoldr _ hds)
      exact ⟨⟨k, hk⟩, hkeq⟩
    have hnodup_B : ∀ xs : List ℕ, xs.Nodup →
        (∀ d' ∈ xs, (keptAtDegOps (effectiveFieldOps K) m d' G).Nodup) →
        ((xs.map (fun d' => keptAtDegOps (effectiveFieldOps K) m d' G)).foldr (· ++ ·) []).Nodup := by
      intro xs hxs hnod
      induction xs with
      | nil => simp
      | cons a xs' ih =>
        simp only [List.nodup_cons] at hxs
        simp only [List.map_cons, List.foldr_cons]
        refine List.nodup_append.mpr ⟨hnod a (by simp), ih hxs.2 (fun d' hd' => hnod d' (by simp [hd'])), ?_⟩
        intro q hqa r hr heq
        subst heq
        have ha := (keptAtDegOps_mem m a G q hqa).2
        have hmem_xs : ∃ d' ∈ xs', q ∈ keptAtDegOps (effectiveFieldOps K) m d' G := by
          have haux_mem : ∀ l : List ℕ,
              q ∈ (l.map (fun d' => keptAtDegOps (effectiveFieldOps K) m d' G)).foldr (· ++ ·) [] →
              ∃ d' ∈ l, q ∈ keptAtDegOps (effectiveFieldOps K) m d' G := by
            intro l hl
            induction l with
            | nil => simp at hl
            | cons b bs ih' =>
              change q ∈ keptAtDegOps (effectiveFieldOps K) m b G ++
                (bs.map (fun d' => keptAtDegOps (effectiveFieldOps K) m d' G)).foldr (· ++ ·) [] at hl
              rw [List.mem_append] at hl
              rcases hl with hl | hl
              · exact ⟨b, by simp, hl⟩
              · obtain ⟨d', hd', hqd'⟩ := ih' hl
                exact ⟨d', by simp [hd'], hqd'⟩
          exact haux_mem xs' hr
        rcases hmem_xs with ⟨d', hd', hqd'⟩
        have hd'eq := (keptAtDegOps_mem m d' G q hqd').2
        exact hxs.1 (ha.symm.trans hd'eq ▸ hd')
    have hB_nodup : B.Nodup :=
      hnodup_B _ List.nodup_range fun d' _ => keptAtDegOps_nodup m d' Y hY_homog hY_vars
    have hinj_B : ∀ j₁ j₂ : Fin B.length, B[j₁] = B[j₂] → j₁ = j₂ := fun j₁ j₂ h =>
      (List.nodup_iff_injective_getElem.mp hB_nodup) h
    exact selectMinBasisOps_coeff_zero m d B Kd (decomposableSubmodule K m Y d)
      s c i hi rfl hhom_mem hnod_Kd hinj_B h_bij hpref_indep

private lemma evalWord_eq_prod_iota {K : Type*} [CommSemiring K] {G : Type*} (u : List G) :
    evalWord (K := K) u = (u.map (FreeAlgebra.ι K)).prod := by
  induction u with
  | nil => simp [evalWord_nil]
  | cons a as ih => simp [evalWord_cons, ih]

private lemma freeAlg_wordProd_linearIndependent {K : Type*} [Field K] {G : Type*} :
    LinearIndependent K (fun u : List G => (u.map (FreeAlgebra.ι K)).prod) := by
  refine LinearIndependent.of_comp (toMA (K := K) (A := G)).toLinearMap ?_
  rw [linearIndependent_iff']
  intro s c hc u hu
  have hval := congrArg (fun f : MonoidAlgebra K (FreeMonoid G) =>
    f.coeff (FreeMonoid.ofList u)) hc
  simp only [Function.comp_apply, AlgEquiv.toLinearMap_apply, ← evalWord_eq_prod_iota, toMA_evalWord,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
  rw [Finset.sum_eq_single u] at hval
  · rw [Finsupp.single_eq_same, mul_one] at hval
    exact hval
  · intro w _ hwu
    have hne : FreeMonoid.ofList w ≠ FreeMonoid.ofList u := fun h => hwu (congrArg FreeMonoid.toList h)
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
  · intro h; exact absurd hu h

private lemma free_homog_rows_linearIndependent {K : Type*} [Field K] [DecidableEq K]
    (m n : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w)
    (hB_vars : ∀ q ∈ B, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m)
    (hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2)
    (R : Subalgebra K (FreeAlgebra K (Fin m)))
    (f : FreeAlgebra K (Fin B.length) →ₐ[K] R)
    (hf_inj : Function.Injective f)
    (hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j].1) :
    LinearIndependent K (fun i : Fin (evalWordMatGensOps (effectiveFieldOps K) m B n).length =>
      listToVec (m ^ n) (evalWordMatGensOps (effectiveFieldOps K) m B n)[i]) := by
  have hword_eq : ∀ u : List ℕ, (hu : ∀ i ∈ u, i < B.length) →
      (f ((u.pmap (fun i hi => FreeAlgebra.ι K ⟨i, hi⟩) hu).prod)).1 = evalWordProdGen m B u := by
    intro u hu
    induction u with
    | nil => simp [evalWordProdGen]
    | cons a as ih =>
      simp only [List.pmap_cons, List.prod_cons, map_mul, Subalgebra.coe_mul,
        hf_iota ⟨a, hu a (by simp)⟩, ih (fun j hj => hu j (by simp [hj])), evalWordProdGen,
        List.map_cons, List.prod_cons, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hu a (by simp)), Option.getD_some]
      rfl
  have hword_homog : ∀ u : List ℕ, (hu : ∀ i ∈ u, i < B.length) →
      ∀ w : List (Fin m), coeff w (evalWordProdGen m B u) ≠ 0 →
        w.length = weightSum (B.map Prod.snd) u := by
    intro u hu
    induction u with
    | nil =>
      intro w hw
      simp only [evalWordProdGen, List.map_nil, List.prod_nil] at hw
      have hw0 : w = [] := by
        by_contra hne
        simp [coeff_one, hne] at hw
      simp [hw0, weightSum]
    | cons a as ih =>
      intro w hw
      have ha : a < B.length := hu a (by simp)
      simp only [evalWordProdGen, List.map_cons, List.prod_cons, List.getD_eq_getElem?_getD, ha,
        List.getElem?_eq_getElem, Option.getD_some] at hw
      rw [coeff_mul] at hw
      obtain ⟨k, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have h1 : coeff (w.take k) (evalRawPolyFin m B[a].1) ≠ 0 := left_ne_zero_of_mul hnz
      have h2 : coeff (w.drop k) (evalWordProdGen m B as) ≠ 0 := right_ne_zero_of_mul hnz
      have hl1 := hB_homog B[a] (List.getElem_mem ha) (w.take k) h1
      have hl2 := ih (fun j hj => hu j (by simp [hj])) (w.drop k) h2
      have hwlen : w.length = (w.take k).length + (w.drop k).length := by
        rw [← List.length_append, List.take_append_drop]
      rw [hwlen, hl1, hl2, weightSum_cons_getElem B a ha as]
  let Wn := wordsOfWeight (B.map Prod.snd) n
  let rows := evalWordMatGensOps (effectiveFieldOps K) m B n
  have hrows_def : rows = Wn.map (fun u => rawPolyToWordVecOps (effectiveFieldOps K) m n
      (evalWordProdOps (effectiveFieldOps K) B u)) := rfl
  have hlen : rows.length = Wn.length := by simp only [hrows_def, List.length_map]
  have hWn_nod : Wn.Nodup := wordsOfWeight_nodup (B.map Prod.snd) hB_pos n
  let wfn : Fin rows.length → List (Fin B.length) := fun i =>
    Wn[i.1].pmap (fun k hk => ⟨k, hk⟩)
      (fun k hk => by
        have hmem := (wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos n Wn[i.1]).mp
          (List.getElem_mem (hlen ▸ i.isLt))
        simpa using hmem.1 k hk)
  have hwfn_inj : Function.Injective wfn := by
    intro i₁ i₂ heq
    have hmap_eq : (wfn i₁).map Fin.val = (wfn i₂).map Fin.val := congrArg (List.map Fin.val) heq
    have hp1 : ∀ (u : List ℕ) (hu : ∀ k ∈ u, k < B.length),
        (u.pmap (fun k hk => (⟨k, hk⟩ : Fin B.length)) hu).map Fin.val = u := by
      intro u hu
      induction u with
      | nil => rfl
      | cons a as iha => simp only [List.pmap_cons, List.map_cons, iha]
    rw [hp1, hp1] at hmap_eq
    have heqIdx : (⟨i₁.1, hlen ▸ i₁.isLt⟩ : Fin Wn.length) = ⟨i₂.1, hlen ▸ i₂.isLt⟩ :=
      (List.nodup_iff_injective_getElem.mp hWn_nod) hmap_eq
    exact Fin.ext (congrArg (Fin.val : Fin Wn.length → ℕ) heqIdx)
  have hfree_li : LinearIndependent K (fun i : Fin rows.length =>
      (wfn i).map (FreeAlgebra.ι K) |>.prod) :=
    freeAlg_wordProd_linearIndependent.comp wfn hwfn_inj
  have hf_li : LinearIndependent K (fun i : Fin rows.length =>
      (f (((wfn i).map (FreeAlgebra.ι K)).prod)).1) :=
    hfree_li.map' (R.val.toLinearMap.comp f.toLinearMap)
      (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp hf_inj))
  have hev_eq : ∀ i : Fin rows.length,
      (f (((wfn i).map (FreeAlgebra.ι K)).prod)).1 = evalWordProdGen m B Wn[i.1] := by
    intro i
    have hu : ∀ k ∈ Wn[i.1], k < B.length := fun k hk => by
      have hmem := (wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos n Wn[i.1]).mp
        (List.getElem_mem (hlen ▸ i.isLt))
      simpa using hmem.1 k hk
    have hpm : (wfn i).map (FreeAlgebra.ι K) =
        Wn[i.1].pmap (fun k hk => FreeAlgebra.ι K ⟨k, hk⟩) hu := by
      have hgen : ∀ (u : List ℕ) (hu1 hu2 : ∀ k ∈ u, k < B.length),
          (u.pmap (fun k hk => (⟨k, hk⟩ : Fin B.length)) hu1).map (FreeAlgebra.ι K) =
            u.pmap (fun k hk => FreeAlgebra.ι K ⟨k, hk⟩) hu2 := by
        intro u hu1 hu2
        induction u with
        | nil => rfl
        | cons a as iha =>
          simp only [List.pmap_cons, List.map_cons]
          exact congrArg (FreeAlgebra.ι K ⟨a, hu1 a (by simp)⟩ :: ·) (iha _ _)
      exact hgen Wn[i.1] _ hu
    rw [hpm]
    exact hword_eq Wn[i.1] hu
  have hvec_eq : ∀ i : Fin rows.length,
      listToVec (m ^ n) rows[i] = wordVecLin K m n (evalWordProdGen m B Wn[i.1]) := by
    intro i
    have hvars_prod := evalWordProdOps_vars_lt m B hB_vars Wn[i.1]
    have hr_get : rows[i] = rawPolyToWordVecOps (effectiveFieldOps K) m n
        (evalWordProdOps (effectiveFieldOps K) B Wn[i.1]) := by
      change (Wn.map (fun u => rawPolyToWordVecOps (effectiveFieldOps K) m n
        (evalWordProdOps (effectiveFieldOps K) B u)))[i.1] = _
      simp only [List.getElem_map]
    rw [hr_get, wordVecLin_rawPolyToWordVecOps m n _ hvars_prod, evalRawPolyFin_evalWordProdOps]
  let Homog := Submodule.span K
    {p : FreeAlgebra K (Fin m) | ∀ w : List (Fin m), coeff w p ≠ 0 → w.length = n}
  have hdom : ∀ i : Fin rows.length, evalWordProdGen m B Wn[i.1] ∈ Homog := by
    intro i
    apply Submodule.subset_span
    have hmem := (wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos n Wn[i.1]).mp
      (List.getElem_mem (hlen ▸ i.isLt))
    intro w hw
    rw [hword_homog Wn[i.1] (by simpa using hmem.1) w hw, hmem.2]
  have hker : LinearMap.ker ((wordVecLin K m n).domRestrict Homog) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro ⟨p, hp⟩ ⟨q, hq⟩ heq
    ext1
    rw [← sub_eq_zero]
    refine wordVecLin_inj_on_homog m n ?_ (by simpa using sub_eq_zero.mpr heq)
    have hsub : p - q ∈ Homog := Homog.sub_mem hp hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
    · exact fun _ h => h
    · intro w hw; rw [coeff_zero] at hw; exact absurd rfl hw
    · intro a b _ _ ha hb w hw
      rw [coeff_add] at hw
      by_cases h1 : coeff w a = 0
      · simp only [h1, zero_add] at hw; exact hb w hw
      · exact ha w h1
    · intro c a _ ha w hw
      rw [coeff_smul] at hw
      exact ha w (right_ne_zero_of_mul hw)
  have hf_li' : LinearIndependent K (fun i : Fin rows.length => evalWordProdGen m B Wn[i.1]) := by
    simp only [hev_eq] at hf_li
    exact hf_li
  have hhom_li : LinearIndependent K (fun i : Fin rows.length =>
      (⟨evalWordProdGen m B Wn[i.1], hdom i⟩ : Homog)) :=
    LinearIndependent.of_comp Homog.subtype hf_li'
  have hfinal := hhom_li.map' ((wordVecLin K m n).domRestrict Homog) hker
  exact linearIndependent_iff'.mpr fun s c hc i hi =>
    linearIndependent_iff'.mp hfinal s c (by
      refine Eq.trans ?_ hc
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Function.comp_apply, LinearMap.domRestrict_apply, ← hvec_eq j]) i hi

private lemma linearIndependent_of_card_eq_finrank_span {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι] {v : ι → V}
    (h : Fintype.card ι = Module.finrank K (Submodule.span K (Set.range v))) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  by_contra hnz
  have hi₀_mem : v i₀ ∈ Submodule.span K (Set.range fun j : {j : ι // j ≠ i₀} => v j.1) := by
    have heq : g i₀ • v i₀ + ∑ j ∈ Finset.univ.erase i₀, g j • v j = 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => g j • v j) (Finset.mem_univ i₀)] at hg
      exact hg
    have hsm : g i₀ • v i₀ = - ∑ j ∈ Finset.univ.erase i₀, g j • v j :=
      eq_neg_of_add_eq_zero_left heq
    have hmem_neg : g i₀ • v i₀ ∈ Submodule.span K (Set.range fun j : {j : ι // j ≠ i₀} => v j.1) := by
      rw [hsm]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, rfl⟩))
    have hsub := Submodule.smul_mem _ (g i₀)⁻¹ hmem_neg
    simpa [hnz] using hsub
  have hle : Submodule.span K (Set.range v) ≤
      Submodule.span K (Set.range fun j : {j : ι // j ≠ i₀} => v j.1) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i₀
    · subst hj; exact hi₀_mem
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  classical
  let s : Finset V := Finset.univ.image (fun j : {j : ι // j ≠ i₀} => v j.1)
  have hs_eq : (s : Set V) = Set.range fun j : {j : ι // j ≠ i₀} => v j.1 := by
    ext x; simp [s]
  have hfin_span : Module.Finite K
      (Submodule.span K (Set.range fun j : {j : ι // j ≠ i₀} => v j.1)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have h1 : Module.finrank K (Submodule.span K (Set.range v)) ≤
      Module.finrank K (Submodule.span K (Set.range fun j : {j : ι // j ≠ i₀} => v j.1)) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank K (Submodule.span K (Set.range fun j : {j : ι // j ≠ i₀} => v j.1)) ≤
      s.card := by
    rw [← hs_eq]
    exact finrank_span_finset_le_card s
  have hle_card : Module.finrank K (Submodule.span K (Set.range v)) ≤ s.card := h1.trans h2
  have hfin : Module.finrank K (Submodule.span K (Set.range v)) ≤
      Fintype.card {j : ι // j ≠ i₀} :=
    hle_card.trans (Finset.card_image_le.trans (by simp))
  have hlt : Fintype.card {j : ι // j ≠ i₀} < Fintype.card ι := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h1 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    omega
  omega

private lemma free_homog_injective_of_forall_test {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w)
    (hB_vars : ∀ q ∈ B, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m)
    (hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2)
    (R : Subalgebra K (FreeAlgebra K (Fin m)))
    (f : FreeAlgebra K (Fin B.length) →ₐ[K] R)
    (hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j].1)
    (htest : ∀ n : ℕ, (gaussReduceOps (effectiveFieldOps K) (m ^ n)
      (evalWordMatGensOps (effectiveFieldOps K) m B n)).length =
      (evalWordMatGensOps (effectiveFieldOps K) m B n).length) :
    Function.Injective f := by
  have hword_eq : ∀ u : List ℕ, (hu : ∀ i ∈ u, i < B.length) →
      (f ((u.pmap (fun i hi => FreeAlgebra.ι K ⟨i, hi⟩) hu).prod)).1 = evalWordProdGen m B u := by
    intro u hu
    induction u with
    | nil => simp [evalWordProdGen]
    | cons a as ih =>
      simp only [List.pmap_cons, List.prod_cons, map_mul, Subalgebra.coe_mul,
        hf_iota ⟨a, hu a (by simp)⟩, ih (fun j hj => hu j (by simp [hj])), evalWordProdGen,
        List.map_cons, List.prod_cons, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hu a (by simp)), Option.getD_some]
      rfl
  have hword_homog : ∀ u : List ℕ, (hu : ∀ i ∈ u, i < B.length) →
      ∀ w : List (Fin m), coeff w (evalWordProdGen m B u) ≠ 0 →
        w.length = weightSum (B.map Prod.snd) u := by
    intro u hu
    induction u with
    | nil =>
      intro w hw
      simp only [evalWordProdGen, List.map_nil, List.prod_nil] at hw
      have hw0 : w = [] := by
        by_contra hne
        simp [coeff_one, hne] at hw
      simp [hw0, weightSum]
    | cons a as ih =>
      intro w hw
      have ha : a < B.length := hu a (by simp)
      simp only [evalWordProdGen, List.map_cons, List.prod_cons, List.getD_eq_getElem?_getD, ha,
        List.getElem?_eq_getElem, Option.getD_some] at hw
      rw [coeff_mul] at hw
      obtain ⟨k, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have h1 : coeff (w.take k) (evalRawPolyFin m B[a].1) ≠ 0 := left_ne_zero_of_mul hnz
      have h2 : coeff (w.drop k) (evalWordProdGen m B as) ≠ 0 := right_ne_zero_of_mul hnz
      have hl1 := hB_homog B[a] (List.getElem_mem ha) (w.take k) h1
      have hl2 := ih (fun j hj => hu j (by simp [hj])) (w.drop k) h2
      have hwlen : w.length = (w.take k).length + (w.drop k).length := by
        rw [← List.length_append, List.take_append_drop]
      rw [hwlen, hl1, hl2, weightSum_cons_getElem B a ha as]
  rw [injective_iff_map_eq_zero]
  intro p hp
  let ep := toMA p
  have hdecomp : p = ∑ w ∈ ep.coeff.support,
      (ep.coeff w) • evalWord (FreeMonoid.toList w) := by
    apply toMA.injective
    rw [map_sum]
    conv_lhs => change ep
    have hsum : ep = ∑ w ∈ ep.coeff.support, MonoidAlgebra.single w (ep.coeff w) := by
      ext w
      change ep.coeff w = (∑ c ∈ ep.coeff.support, MonoidAlgebra.single c (ep.coeff c)).coeff w
      rw [MonoidAlgebra.coeff_sum]
      simp only [MonoidAlgebra.coeff_single, FunLike.coe_sum, Finset.sum_apply]
      have hss := congrArg (fun fn : FreeMonoid (Fin B.length) →₀ K => fn w)
        (Finsupp.sum_single ep.coeff)
      dsimp only [Finsupp.sum] at hss
      simp only [FunLike.coe_sum, Finset.sum_apply] at hss
      exact hss.symm
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, toMA_evalWord, FreeMonoid.ofList_toList, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  have hcoeff0 : ∀ w ∈ ep.coeff.support, ep.coeff w = 0 := by
    intro w hw
    let n := weightSum (B.map Prod.snd) ((FreeMonoid.toList w).map Fin.val)
    have hf_eq : (f p).1 = 0 := congrArg Subtype.val hp
    have hhom_n := congrArg (homogPart n) hf_eq
    rw [homogPart_zero] at hhom_n
    have hpart : homogPart n (f p).1 =
        ∑ u ∈ ep.coeff.support.filter
            (fun u => weightSum (B.map Prod.snd) ((FreeMonoid.toList u).map Fin.val) = n),
          (ep.coeff u) • evalWordProdGen m B ((FreeMonoid.toList u).map Fin.val) := by
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        homogPart_sum, homogPart_smul]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu_bd : ∀ i ∈ (FreeMonoid.toList u).map Fin.val, i < B.length := by
        intro i hi
        simp only [List.mem_map] at hi
        rcases hi with ⟨a, _, rfl⟩
        exact a.isLt
      have hgen_pm : ∀ (l : List (Fin B.length)) (hl : ∀ i ∈ l.map Fin.val, i < B.length),
          l.map (FreeAlgebra.ι K) =
            (l.map Fin.val).pmap (fun i hi => FreeAlgebra.ι K ⟨i, hi⟩) hl := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a as iha =>
          simp only [List.map_cons, List.pmap_cons]
          exact congrArg (FreeAlgebra.ι K a :: ·) (iha _)
      have hfu : (f (evalWord (FreeMonoid.toList u))).1 =
          evalWordProdGen m B ((FreeMonoid.toList u).map Fin.val) := by
        rw [evalWord_eq_prod_iota, hgen_pm (FreeMonoid.toList u) hu_bd]
        exact hword_eq ((FreeMonoid.toList u).map Fin.val) hu_bd
      rw [hfu]
      split_ifs with hun
      · rw [homogPart_eq_self_of_forall_len]
        intro v hv
        rw [hword_homog _ hu_bd v hv, hun]
      · have h0 : homogPart n (evalWordProdGen m B ((FreeMonoid.toList u).map Fin.val)) = 0 := by
          apply eq_zero_of_forall_coeff_zero
          intro v
          rw [coeff_homogPart]
          split_ifs with hvl
          · by_contra hnz
            exact hun ((hword_homog _ hu_bd v hnz).symm.trans hvl)
          · rfl
        rw [h0, smul_zero]
    rw [hpart] at hhom_n
    let Wn := wordsOfWeight (B.map Prod.snd) n
    let rows := evalWordMatGensOps (effectiveFieldOps K) m B n
    have hrows_def : rows = Wn.map (fun u => rawPolyToWordVecOps (effectiveFieldOps K) m n
        (evalWordProdOps (effectiveFieldOps K) B u)) := rfl
    have hWn_nod : Wn.Nodup := wordsOfWeight_nodup (B.map Prod.snd) hB_pos n
    have htest_n := htest n
    have hgauss_eq : (gaussReduceOps (effectiveFieldOps K) (m ^ n) rows).length =
        (gaussReduce (m ^ n) rows).length := by
      have hg := gaussReduceOps_map (effectiveFieldOpsHom K) (m ^ n) rows
      have hid : rows.map (List.map id) = rows := by simp
      rw [hid] at hg
      have hlen_map := congrArg List.length hg
      simpa only [List.length_map] using hlen_map
    have hspan_range : Set.range (fun i : Fin rows.length => listToVec (m ^ n) rows[i]) =
        listToVec (m ^ n) '' {r | r ∈ rows} := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨rows[i], List.getElem_mem i.isLt, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        exact ⟨⟨i, hi⟩, rfl⟩
    have hfinrank : Fintype.card (Fin rows.length) =
        Module.finrank K
          (Submodule.span K (Set.range fun i : Fin rows.length => listToVec (m ^ n) rows[i])) := by
      rw [Fintype.card_fin, hspan_range, ← gaussReduce_length_eq_finrank, ← hgauss_eq]
      exact htest_n.symm
    have hrows_li : LinearIndependent K (fun i : Fin rows.length => listToVec (m ^ n) rows[i]) :=
      linearIndependent_of_card_eq_finrank_span hfinrank
    have hvec_li : LinearIndependent K (fun i : Fin Wn.length =>
        wordVecLin K m n (evalWordProdGen m B Wn[i.1])) := by
      have hlen : rows.length = Wn.length := by simp only [hrows_def, List.length_map]
      have hcomp : (fun i : Fin Wn.length => wordVecLin K m n (evalWordProdGen m B Wn[i.1])) =
          fun i => listToVec (m ^ n) rows[Fin.cast hlen.symm i] := by
        funext i
        have hvars_prod := evalWordProdOps_vars_lt m B hB_vars Wn[i.1]
        have hr_get : rows[Fin.cast hlen.symm i] = rawPolyToWordVecOps (effectiveFieldOps K) m n
            (evalWordProdOps (effectiveFieldOps K) B Wn[i.1]) := by
          change (Wn.map (fun u => rawPolyToWordVecOps (effectiveFieldOps K) m n
            (evalWordProdOps (effectiveFieldOps K) B u)))[i.1] = _
          simp only [List.getElem_map]
        rw [hr_get, wordVecLin_rawPolyToWordVecOps m n _ hvars_prod, evalRawPolyFin_evalWordProdOps]
      rw [hcomp]
      exact hrows_li.comp _ (Fin.cast_injective _)
    have hgen_li : LinearIndependent K (fun i : Fin Wn.length => evalWordProdGen m B Wn[i.1]) :=
      LinearIndependent.of_comp (wordVecLin K m n) hvec_li
    let s' := ep.coeff.support.filter
      (fun u => weightSum (B.map Prod.snd) ((FreeMonoid.toList u).map Fin.val) = n)
    have hmem_Wn : ∀ u ∈ s', (FreeMonoid.toList u).map Fin.val ∈ Wn := by
      intro u hu
      have hun := (Finset.mem_filter.mp hu).2
      refine (wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos n
        ((FreeMonoid.toList u).map Fin.val)).mpr ⟨?_, hun⟩
      intro i hi
      simp only [List.mem_map] at hi
      rcases hi with ⟨a, _, rfl⟩
      rw [List.length_map]
      exact a.isLt
    let idxFn : Fin Wn.length → K := fun i =>
      ∑ u ∈ s', if (FreeMonoid.toList u).map Fin.val = Wn[i.1] then ep.coeff u else 0
    have hsum_Wn : (∑ i : Fin Wn.length, idxFn i • evalWordProdGen m B Wn[i.1]) =
        ∑ u ∈ s', (ep.coeff u) • evalWordProdGen m B ((FreeMonoid.toList u).map Fin.val) := by
      simp only [idxFn, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨iu, hiu, hweq⟩ := List.mem_iff_getElem.mp (hmem_Wn u hu)
      rw [Finset.sum_eq_single ⟨iu, hiu⟩]
      · simp only [hweq, ↓reduceIte]
      · intro i _ hine
        have hneq : (FreeMonoid.toList u).map Fin.val ≠ Wn[i.1] := by
          intro heq
          have heqIdx : i = ⟨iu, hiu⟩ :=
            (List.nodup_iff_injective_getElem.mp hWn_nod) (heq.symm.trans hweq.symm)
          exact hine heqIdx
        simp only [hneq, ↓reduceIte, zero_smul]
      · intro h; exact absurd (Finset.mem_univ (⟨iu, hiu⟩ : Fin Wn.length)) h
    rw [← hsum_Wn] at hhom_n
    have hzero_fn := (linearIndependent_iff'.mp hgen_li) Finset.univ idxFn hhom_n
    obtain ⟨iw, hiw, hweq⟩ := List.mem_iff_getElem.mp (hmem_Wn w (Finset.mem_filter.mpr ⟨hw, rfl⟩))
    have hcw := hzero_fn ⟨iw, hiw⟩ (Finset.mem_univ _)
    simp only [idxFn] at hcw
    rw [Finset.sum_eq_single w] at hcw
    · exact (ite_eq_left hweq.symm).symm.trans hcw
    · intro u _ huw
      have hneq : (FreeMonoid.toList u).map Fin.val ≠ Wn[iw] := by
        intro heq
        have hmeq : (FreeMonoid.toList u).map Fin.val = (FreeMonoid.toList w).map Fin.val :=
          heq.trans hweq
        have hleq : FreeMonoid.toList u = FreeMonoid.toList w :=
          List.map_injective_iff.mpr Fin.val_injective hmeq
        exact huw (FreeMonoid.toListEquiv.injective hleq)
      exact ite_eq_right hneq
    · intro h
      have hw_s' : w ∈ s' := Finset.mem_filter.mpr ⟨hw, rfl⟩
      exact absurd hw_s' h
  apply toMA.injective
  rw [map_zero]
  ext w
  change ep.coeff w = 0
  by_cases hw : w ∈ ep.coeff.support
  · exact hcoeff0 w hw
  · exact Finsupp.notMem_support_iff.mp hw

theorem isFreeFinAlgSubalgebra_iff_forall_freeHomogTestOps {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    IsFreeFinAlgSubalgebra (Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})) ↔
      ∀ n : ℕ, freeHomogTestOps (effectiveFieldOps K) m Y n = true := by
  let B := selectMinBasisOps (effectiveFieldOps K) m Y
  let R := Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})
  let f : FreeAlgebra K (Fin B.length) →ₐ[K] R :=
    FreeAlgebra.lift K fun j =>
      ⟨evalRawPolyFin m B[j].1, by
        change evalRawPolyFin m B[j].1 ∈ Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})
        rw [← adjoin_selectMinBasisOps_eq m Y hY_homog hY_vars]
        exact Algebra.subset_adjoin ⟨B[j], List.getElem_mem j.isLt, rfl⟩⟩
  obtain ⟨hf_surj, hf_aug, hf_indep⟩ :=
    linearIndependent_aug_mod_sq_selectMinBasisOps m Y hY_homog hY_vars
  have hB_prop : ∀ q ∈ B, q ∈ normHomogGensOps (effectiveFieldOps K) m Y :=
    mem_selectMinBasisOps_sub m Y
  have hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w := by
    intro w hw
    simp only [List.mem_map] at hw
    rcases hw with ⟨q, hq, rfl⟩
    exact (normHomogGensOps_prop m Y hY_homog hY_vars (hB_prop q hq)).2.2.2.1
  have hB_vars : ∀ q ∈ B, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m := fun q hq =>
    (normHomogGensOps_prop m Y hY_homog hY_vars (hB_prop q hq)).2.2.1
  have hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2 :=
    fun q hq => (normHomogGensOps_prop m Y hY_homog hY_vars (hB_prop q hq)).2.2.2.2.2
  constructor
  · intro hFreeFin n
    have hFree : IsFreeAlgSubalgebra.{_, _, 0} R := by
      rcases hFreeFin with ⟨k, ⟨e⟩⟩
      exact ⟨Fin k, ⟨e⟩⟩
    have hf_inj : Function.Injective f :=
      injective_of_aug_indep_mod_sq R hFree f hf_aug hf_indep
    let Wn := wordsOfWeight (B.map Prod.snd) n
    let rows := evalWordMatGensOps (effectiveFieldOps K) m B n
    have hrows_def : rows = Wn.map (fun u => rawPolyToWordVecOps (effectiveFieldOps K) m n
        (evalWordProdOps (effectiveFieldOps K) B u)) := rfl
    have hlen : rows.length = Wn.length := by simp only [hrows_def, List.length_map]
    have hrows_li : LinearIndependent K (fun i : Fin rows.length => listToVec (m ^ n) rows[i]) :=
      free_homog_rows_linearIndependent m n B hB_pos hB_vars hB_homog R f hf_inj
        (fun j => by simp [f])
    have hgauss_eq : (gaussReduceOps (effectiveFieldOps K) (m ^ n) rows).length =
        (gaussReduce (m ^ n) rows).length := by
      have hg := gaussReduceOps_map (effectiveFieldOpsHom K) (m ^ n) rows
      have hid : rows.map (List.map id) = rows := by simp
      rw [hid] at hg
      have hlen_map := congrArg List.length hg
      simpa only [List.length_map] using hlen_map
    have hspan_range : listToVec (m ^ n) '' {r | r ∈ rows} =
        Set.range (fun i : Fin rows.length => listToVec (m ^ n) rows[i]) := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨rows[i], List.getElem_mem i.isLt, rfl⟩
    simp only [freeHomogTestOps, decide_eq_true_eq]
    rw [hgauss_eq, gaussReduce_length_eq_finrank, hspan_range, finrank_span_eq_card hrows_li,
      Fintype.card_fin]
  · intro htest
    have htest' : ∀ n : ℕ, (gaussReduceOps (effectiveFieldOps K) (m ^ n)
        (evalWordMatGensOps (effectiveFieldOps K) m B n)).length =
        (evalWordMatGensOps (effectiveFieldOps K) m B n).length := by
      intro n
      have hn := htest n
      simp only [freeHomogTestOps, decide_eq_true_eq] at hn
      exact hn
    have hf_inj : Function.Injective f :=
      free_homog_injective_of_forall_test m B hB_pos hB_vars hB_homog R f
        (fun j => by simp [f]) htest'
    exact ⟨B.length, ⟨(AlgEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩⟩

private lemma primrec_subtype_enc_val {S α : Type*} [Primcodable S] [Primcodable α]
    (val : S → α) (d₀ : α) (h_enc : ∀ x : S, Encodable.encode x = Encodable.encode (val x)) :
    Primrec val := by
  have h : Primrec (fun x : S =>
      (Encodable.decode (α := α) (Encodable.encode x)).getD d₀) :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := α)).comp Primrec.encode)
      (Primrec.const d₀)
  exact h.of_eq fun x => by
    rw [h_enc x, Encodable.encodek, Option.getD_some]

private lemma computablePred_comp' {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  rcases hp with ⟨d, hd⟩
  exact ⟨fun a => d (f a), hd.comp hf⟩

theorem free_varAlph_homog_isPi01
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ R : HomogVarAlphInput K → ℕ → Prop,
      ComputablePred (fun p : HomogVarAlphInput K × ℕ => R p.1 p.2) ∧
      ∀ x : HomogVarAlphInput K, IsFreeFinAlgSubalgebra (adjoinHomogVarAlph x) ↔ ∀ n : ℕ, R x n := by
  refine ⟨fun x n => freeHomogTestOps (effectiveFieldOps K) x.1.1 x.1.2 n = true, ?_, ?_⟩
  · have hsub : Computable (fun x : HomogVarAlphInput K => x.1) :=
      (primrec_subtype_enc_val (fun x : HomogVarAlphInput K => x.1) (0, []) fun _ => rfl).to_comp
    have hcomp := (computable_freeHomogTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.const ())
        (Computable.pair
          (Computable.comp Computable.fst (hsub.comp Computable.fst))
          (Computable.pair
            (Computable.comp Computable.snd (hsub.comp Computable.fst))
            Computable.snd)))
    exact computablePred_of_bool hcomp fun _ => Iff.rfl
  · intro x
    exact isFreeFinAlgSubalgebra_iff_forall_freeHomogTestOps x.1.1 x.1.2
      (fun g hg => (x.2 g hg).1) (fun g hg => (x.2 g hg).2)

theorem free_quadBinom_codim12_isPi01
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ R : QuadBinomCodim12Input → ℕ → Prop,
      ComputablePred (fun p : QuadBinomCodim12Input × ℕ => R p.1 p.2) ∧
      ∀ x : QuadBinomCodim12Input, IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1) ↔ ∀ n : ℕ, R x n := by
  refine ⟨fun x n => freeHomogTestOps (effectiveFieldOps K) x.1.1.1
      (x.1.1.2.map (mapRawPoly Int.cast)) n = true, ?_, ?_⟩
  · have hcast : Computable (Int.cast : ℤ → K) := EffectiveField.computable_intCast K
    have hmap_poly : Computable (fun g : RawPoly ℕ ℤ => mapRawPoly (Int.cast : ℤ → K) g) := by
      have ht : Computable (fun p : RawPoly ℕ ℤ × (List ℕ × ℤ) => (p.2.1, (p.2.2 : K))) :=
        Computable.pair (Computable.comp Computable.fst Computable.snd)
          (hcast.comp (Computable.comp Computable.snd Computable.snd))
      exact (computable_list_map _ Computable.id ht).of_eq
        fun g => by simp [mapRawPoly]
    have hsub1 : Computable (fun x : QuadBinomCodim12Input => x.1) :=
      (primrec_subtype_enc_val (fun x : QuadBinomCodim12Input => x.1)
        ⟨(0, []), fun g h => by simp at h⟩ fun _ => rfl).to_comp
    have hsub2 : Computable (fun x : QuadBinomInput => x.1) :=
      (primrec_subtype_enc_val (fun x : QuadBinomInput => x.1) (0, []) fun _ => rfl).to_comp
    have hval : Computable (fun p : QuadBinomCodim12Input × ℕ => p.1.1.1) :=
      hsub2.comp (hsub1.comp Computable.fst)
    have hval1 := Computable.fst.comp hval
    have hval2 := Computable.snd.comp hval
    have hY := computable_list_map _ hval2 (hmap_poly.comp Computable.snd)
    have hcomp := (computable_freeHomogTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.const ())
        (Computable.pair hval1 (Computable.pair hY Computable.snd)))
    exact computablePred_of_bool hcomp fun _ => Iff.rfl
  · intro x
    have hhom : ∀ g ∈ x.1.1.2.map (mapRawPoly (Int.cast : ℤ → K)), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_of_isLetterOrQuadBinom (x.1.2 g₀ hg₀))
    have hvars : ∀ g ∈ x.1.1.2.map (mapRawPoly (Int.cast : ℤ → K)),
        ∀ t ∈ g, ∀ a ∈ t.1, a < x.1.1.1 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact mapRawPoly_vars_lt _ (vars_lt_of_isLetterOrQuadBinom (x.1.2 g₀ hg₀))
    have hadj : adjoinQuadBinom K x.1 =
        Algebra.adjoin K (evalRawPolyFin x.1.1.1 ''
          {g | g ∈ x.1.1.2.map (mapRawPoly (Int.cast : ℤ → K))}) := by
      dsimp only [adjoinQuadBinom]
      congr 1
      ext z
      simp [RawPoly.mapCoeff, mapRawPoly]
    rw [hadj]
    exact isFreeFinAlgSubalgebra_iff_forall_freeHomogTestOps x.1.1.1
      (x.1.1.2.map (mapRawPoly Int.cast)) hhom hvars

theorem free_two_letter_homog_isPi01
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] :
    ∃ R : HomogTwoLetterInput K → ℕ → Prop,
      ComputablePred (fun p : HomogTwoLetterInput K × ℕ => R p.1 p.2) ∧
      ∀ Y : HomogTwoLetterInput K, FreeTwoLetterPred K Y.1 ↔ ∀ n : ℕ, R Y n := by
  refine ⟨fun Y n => freeHomogTestOps (effectiveFieldOps K) 2 (Y.1.map (toNatRawPoly 2)) n = true, ?_, ?_⟩
  · have hsub : Computable (fun Y : HomogTwoLetterInput K => Y.1) :=
      (primrec_subtype_enc_val (fun Y : HomogTwoLetterInput K => Y.1) [] fun _ => rfl).to_comp
    have hval : Computable (fun p : HomogTwoLetterInput K × ℕ => p.1.1) :=
      hsub.comp Computable.fst
    have hY := computable_list_map _ hval ((computable_toNatRawPoly 2).comp Computable.snd)
    have hcomp := (computable_freeHomogTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.const ())
        (Computable.pair (Computable.const 2) (Computable.pair hY Computable.snd)))
    exact computablePred_of_bool hcomp fun _ => Iff.rfl
  · intro Y
    have hhom : ∀ g ∈ Y.1.map (toNatRawPoly 2), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_toNatRawPoly (Y.2 g₀ hg₀)
    have hvars : ∀ g ∈ Y.1.map (toNatRawPoly 2), ∀ t ∈ g, ∀ x ∈ t.1, x < 2 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, _, rfl⟩
      exact toNatRawPoly_vars_lt 2 g₀
    have hadj : adjoinRawPolyList Y.1 =
        Algebra.adjoin K (evalRawPolyFin 2 '' {g | g ∈ Y.1.map (toNatRawPoly 2)}) := by
      dsimp only [adjoinRawPolyList]
      congr 1
      ext z
      simp [evalRawPolyFin_toNatRawPoly]
    dsimp only [FreeTwoLetterPred]
    rw [hadj]
    rw [isFreeAlgSubalgebra_iff_exists_fin_basis _ (Set.Finite.image _ (List.finite_toSet _))]
    exact isFreeFinAlgSubalgebra_iff_forall_freeHomogTestOps 2 (Y.1.map (toNatRawPoly 2)) hhom hvars

theorem free_bounded_deg_homog_isPi01
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] (d : ℕ) :
    ∃ R : HomogBoundedDegInput K d → ℕ → Prop,
      ComputablePred (fun p : HomogBoundedDegInput K d × ℕ => R p.1 p.2) ∧
      ∀ Y : HomogBoundedDegInput K d,
        FreeBoundedDegPred K d ⟨Y.1, fun g hg t ht => (Y.2 g hg).2 t ht⟩ ↔ ∀ n : ℕ, R Y n := by
  refine ⟨fun Y n => freeHomogTestOps (effectiveFieldOps K) 2 (Y.1.map (toNatRawPoly 2)) n = true, ?_, ?_⟩
  · have hsub : Computable (fun Y : HomogBoundedDegInput K d => Y.1) :=
      (primrec_subtype_enc_val (fun Y : HomogBoundedDegInput K d => Y.1) [] fun _ => rfl).to_comp
    have hval : Computable (fun p : HomogBoundedDegInput K d × ℕ => p.1.1) :=
      hsub.comp Computable.fst
    have hY := computable_list_map _ hval ((computable_toNatRawPoly 2).comp Computable.snd)
    have hcomp := (computable_freeHomogTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.const ())
        (Computable.pair (Computable.const 2) (Computable.pair hY Computable.snd)))
    exact computablePred_of_bool hcomp fun _ => Iff.rfl
  · intro Y
    have hhom : ∀ g ∈ Y.1.map (toNatRawPoly 2), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_toNatRawPoly (Y.2 g₀ hg₀).1
    have hvars : ∀ g ∈ Y.1.map (toNatRawPoly 2), ∀ t ∈ g, ∀ x ∈ t.1, x < 2 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, _, rfl⟩
      exact toNatRawPoly_vars_lt 2 g₀
    have hadj : adjoinRawPolyList Y.1 =
        Algebra.adjoin K (evalRawPolyFin 2 '' {g | g ∈ Y.1.map (toNatRawPoly 2)}) := by
      dsimp only [adjoinRawPolyList]
      congr 1
      ext z
      simp [evalRawPolyFin_toNatRawPoly]
    dsimp only [FreeBoundedDegPred]
    rw [hadj]
    rw [isFreeAlgSubalgebra_iff_exists_fin_basis _ (Set.Finite.image _ (List.finite_toSet _))]
    exact isFreeFinAlgSubalgebra_iff_forall_freeHomogTestOps 2 (Y.1.map (toNatRawPoly 2)) hhom hvars

theorem free_uniform_finExt_homog_isPi01 (p d : ℕ) [Fact p.Prime] :
    ∃ R : HomogBoundedFinExtInput p d → ℕ → Prop,
      ComputablePred (fun q : HomogBoundedFinExtInput p d × ℕ => R q.1 q.2) ∧
      ∀ x : HomogBoundedFinExtInput p d,
        FreeFinExtBoundedDegPred p d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩ ↔ ∀ n : ℕ, R x n := by
  refine ⟨fun x n => ValidFinExtPoly x.1.1 ∧
      freeHomogTestOps (finExtFieldOps p x.1.1) 2 (x.1.2.map (toNatRawPoly 2)) n = true, ?_, ?_⟩
  · have hsub : Computable (fun x : HomogBoundedFinExtInput p d => x.1) :=
      (primrec_subtype_enc_val (fun x : HomogBoundedFinExtInput p d => x.1) ([], []) fun _ => rfl).to_comp
    have hval : Computable (fun q : HomogBoundedFinExtInput p d × ℕ => q.1.1) :=
      hsub.comp Computable.fst
    have hq := Computable.fst.comp hval
    have hY0 := Computable.snd.comp hval
    have hY := computable_list_map _ hY0 ((computable_toNatRawPoly 2).comp Computable.snd)
    have hvpred : ComputablePred (fun q : HomogBoundedFinExtInput p d × ℕ => ValidFinExtPoly q.1.1.1) :=
      computablePred_comp' (computablePred_validFinExtPoly p) hq
    have htest := (computable_freeHomogTestOps (compFieldOpsFinExt p)).comp
      (Computable.pair hq (Computable.pair (Computable.const 2) (Computable.pair hY Computable.snd)))
    exact computablePred_and hvpred (computablePred_of_bool htest fun _ => Iff.rfl)
  · intro x
    dsimp only [FreeFinExtBoundedDegPred]
    constructor
    · rintro ⟨hv, hfree⟩ n
      refine ⟨hv, ?_⟩
      have : Fact (Irreducible (listToPoly x.1.1)) := ⟨hv.2.2⟩
      let φ : List (ZMod p) → AdjoinRoot (listToPoly x.1.1) :=
        fun cs => AdjoinRoot.mk (listToPoly x.1.1) (listToPoly cs)
      have hφ := finExtFieldOpsHom p hv
      rw [freeHomogTestOps_map hφ 2 (x.1.2.map (toNatRawPoly 2)) n]
      have hhom : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ), IsSyntacticHomog g := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_toNatRawPoly (x.2 g₀ hg₀).1)
      have hvars : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ),
          ∀ t ∈ g, ∀ a ∈ t.1, a < 2 := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, _, rfl⟩, rfl⟩
        exact mapRawPoly_vars_lt _ (toNatRawPoly_vars_lt 2 g₀)
      have hadj : adjoinFinExt (listToPoly x.1.1) x.1.2 =
          Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
            (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)}) := by
        dsimp only [adjoinFinExt]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨mapRawPoly φ (toNatRawPoly 2 a), ⟨toNatRawPoly 2 a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
      rw [hadj] at hfree
      exact (isFreeFinAlgSubalgebra_iff_forall_freeHomogTestOps 2
        ((x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)) hhom hvars).mp hfree n
    · intro h
      have hv : ValidFinExtPoly x.1.1 := (h 0).1
      refine ⟨hv, ?_⟩
      have : Fact (Irreducible (listToPoly x.1.1)) := ⟨hv.2.2⟩
      let φ : List (ZMod p) → AdjoinRoot (listToPoly x.1.1) :=
        fun cs => AdjoinRoot.mk (listToPoly x.1.1) (listToPoly cs)
      have hφ := finExtFieldOpsHom p hv
      have hhom : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ), IsSyntacticHomog g := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_toNatRawPoly (x.2 g₀ hg₀).1)
      have hvars : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ),
          ∀ t ∈ g, ∀ a ∈ t.1, a < 2 := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, _, rfl⟩, rfl⟩
        exact mapRawPoly_vars_lt _ (toNatRawPoly_vars_lt 2 g₀)
      have hadj : adjoinFinExt (listToPoly x.1.1) x.1.2 =
          Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
            (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)}) := by
        dsimp only [adjoinFinExt]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨mapRawPoly φ (toNatRawPoly 2 a), ⟨toNatRawPoly 2 a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
      have hfreeFin : IsFreeFinAlgSubalgebra (Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
          (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)})) :=
        (isFreeFinAlgSubalgebra_iff_forall_freeHomogTestOps 2
          ((x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)) hhom hvars).mpr fun n => by
            rw [← freeHomogTestOps_map hφ 2 (x.1.2.map (toNatRawPoly 2)) n]
            exact (h n).2
      rw [hadj]
      exact hfreeFin

end Semantics

end HomogFreenessPi01

/-!
## Section 8: Homogeneous Finite Presentability in `Σ⁰₂`
-/

section HomogFPSigma02

section FPSigma02Computable

def embedCtxRowOps {F : Type*} (ops : FieldOps F) (Wd Wn : List (List ℕ))
    (u v : List ℕ) (c : List F) : List F :=
  Wn.map fun w =>
    (List.range Wd.length).foldl
      (fun acc j =>
        if u ++ Wd.getD j [] ++ v = w then ops.add acc (c.getD j ops.zero) else acc)
      ops.zero

def fpContextRowsAtDegOps {F : Type*} (ops : FieldOps F) (m : ℕ)
    (B : List (RawPoly ℕ F × ℕ)) (Wn : List (List ℕ)) (n d : ℕ) : List (List F) :=
  let ws := B.map Prod.snd
  let Wd := wordsOfWeight ws d
  let Kd := leftNullspaceBasisOps ops (m ^ d) (evalWordMatGensOps ops m B d)
  (List.range (n - d + 1)).flatMap fun l =>
    let r := n - d - l
    (wordsOfWeight ws l).flatMap fun u =>
      (wordsOfWeight ws r).flatMap fun v =>
        Kd.map fun c => embedCtxRowOps ops Wd Wn u v c

def fpContextRowsFromBOps {F : Type*} (ops : FieldOps F) (m : ℕ)
    (B : List (RawPoly ℕ F × ℕ)) (b n : ℕ) : List (List F) :=
  let ws := B.map Prod.snd
  let Wn := wordsOfWeight ws n
  (List.range (b + 1)).flatMap fun d =>
    if d ≤ n then fpContextRowsAtDegOps ops m B Wn n d else []

def fpTestFromBOps {F : Type*} (ops : FieldOps F) (m : ℕ)
    (B : List (RawPoly ℕ F × ℕ)) (b n : ℕ) : Bool :=
  let ws := B.map Prod.snd
  let Wn := wordsOfWeight ws n
  let ctxRows := fpContextRowsFromBOps ops m B b n
  (leftNullspaceBasisOps ops (m ^ n) (evalWordMatGensOps ops m B n)).all
    (inSpanOps ops Wn.length ctxRows)

def fpTestOps {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F) (b n : ℕ) : Bool :=
  fpTestFromBOps ops m (selectMinBasisOps ops m Y) b n

private lemma embedCtxRowOps_map {F K : Type*} [Field K] [DecidableEq K]
    {ops : FieldOps F} {φ : F → K} (hφ : FieldOpsHom ops φ)
    (Wd Wn : List (List ℕ)) (u v : List ℕ) (c : List F) :
    (embedCtxRowOps ops Wd Wn u v c).map φ =
      embedCtxRowOps (effectiveFieldOps K) Wd Wn u v (c.map φ) := by
  dsimp only [embedCtxRowOps]
  rw [List.map_map]
  refine List.map_congr_left fun w _ => ?_
  have hfold : ∀ (js : List ℕ) (acc : F),
      φ (js.foldl (fun acc j =>
          if u ++ Wd.getD j [] ++ v = w then ops.add acc (c.getD j ops.zero) else acc) acc) =
        js.foldl (fun acc j =>
          if u ++ Wd.getD j [] ++ v = w then (effectiveFieldOps K).add acc
            ((c.map φ).getD j (effectiveFieldOps K).zero) else acc) (φ acc) := by
    intro js
    induction js with
    | nil => intro acc; rfl
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hw : u ++ Wd.getD j [] ++ v = w
      · simp only [hw, ↓reduceIte]
        rw [ih, hφ.map_add]
        have hget : φ (c.getD j ops.zero) = (c.map φ).getD j (effectiveFieldOps K).zero := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          change φ (c[j]?.getD ops.zero) = (Option.map φ c[j]?).getD (0 : K)
          cases hcj : c[j]? with
          | none => simp [hφ.map_zero]
          | some x => simp
        rw [hget]
        rfl
      · simp only [hw, ↓reduceIte]
        exact ih acc
  have hres := hfold (List.range Wd.length) ops.zero
  rw [hφ.map_zero] at hres
  exact hres

private lemma fpContextRowsAtDegOps_map {F K : Type*} [Field K] [DecidableEq K]
    {ops : FieldOps F} {φ : F → K} (hφ : FieldOpsHom ops φ)
    (m : ℕ) (B : List (RawPoly ℕ F × ℕ)) (Wn : List (List ℕ)) (n d : ℕ) :
    (fpContextRowsAtDegOps ops m B Wn n d).map (List.map φ) =
      fpContextRowsAtDegOps (effectiveFieldOps K) m
        (B.map (fun q => (mapRawPoly φ q.1, q.2))) Wn n d := by
  dsimp only [fpContextRowsAtDegOps]
  have hws : (B.map (fun q => (mapRawPoly φ q.1, q.2))).map Prod.snd = B.map Prod.snd := by
    simp [List.map_map, Function.comp_def]
  rw [hws, ← evalWordMatGensOps_map hφ m B d, ← leftNullspaceBasisOps_map hφ]
  simp only [List.map_flatMap, List.map_map, Function.comp_def, embedCtxRowOps_map hφ]

private lemma fpContextRowsFromBOps_map {F K : Type*} [Field K] [DecidableEq K]
    {ops : FieldOps F} {φ : F → K} (hφ : FieldOpsHom ops φ)
    (m : ℕ) (B : List (RawPoly ℕ F × ℕ)) (b n : ℕ) :
    (fpContextRowsFromBOps ops m B b n).map (List.map φ) =
      fpContextRowsFromBOps (effectiveFieldOps K) m
        (B.map (fun q => (mapRawPoly φ q.1, q.2))) b n := by
  dsimp only [fpContextRowsFromBOps]
  have hws : (B.map (fun q => (mapRawPoly φ q.1, q.2))).map Prod.snd = B.map Prod.snd := by
    simp [List.map_map, Function.comp_def]
  rw [hws]
  simp only [List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun d _ => ?_)
  by_cases hdn : d ≤ n
  · simp only [hdn, ↓reduceIte, fpContextRowsAtDegOps_map hφ]
  · simp [hdn]

private lemma fpTestFromBOps_map {F K : Type*} [Field K] [DecidableEq K]
    {ops : FieldOps F} {φ : F → K} (hφ : FieldOpsHom ops φ)
    (m : ℕ) (B : List (RawPoly ℕ F × ℕ)) (b n : ℕ) :
    fpTestFromBOps ops m B b n =
      fpTestFromBOps (effectiveFieldOps K) m (B.map (fun q => (mapRawPoly φ q.1, q.2))) b n := by
  dsimp only [fpTestFromBOps]
  have hws : (B.map (fun q => (mapRawPoly φ q.1, q.2))).map Prod.snd = B.map Prod.snd := by
    simp [List.map_map, Function.comp_def]
  rw [hws, ← evalWordMatGensOps_map hφ m B n, ← leftNullspaceBasisOps_map hφ,
    ← fpContextRowsFromBOps_map hφ m B b n, List.all_map]
  congr 1
  funext v
  have h1 := inSpanOps_map hφ (wordsOfWeight (B.map Prod.snd) n).length
    (fpContextRowsFromBOps ops m B b n) v
  have h2 := inSpanOps_map (effectiveFieldOpsHom K) (wordsOfWeight (B.map Prod.snd) n).length
    ((fpContextRowsFromBOps ops m B b n).map (List.map φ)) (v.map φ)
  have hid : ((fpContextRowsFromBOps ops m B b n).map (List.map φ)).map (List.map (id : K → K)) =
      (fpContextRowsFromBOps ops m B b n).map (List.map φ) := by simp
  have hidv : (v.map φ).map (id : K → K) = v.map φ := by simp
  rw [hid, hidv] at h2
  exact h1.trans h2.symm

lemma fpTestOps_map {F K : Type*} [Field K] [DecidableEq K]
    {ops : FieldOps F} {φ : F → K} (hφ : FieldOpsHom ops φ)
    (m : ℕ) (Y : RawPolyList ℕ F) (b n : ℕ) :
    fpTestOps ops m Y b n =
      fpTestOps (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) b n := by
  dsimp only [fpTestOps]
  rw [fpTestFromBOps_map hφ, selectMinBasisOps_map hφ]

private def embedCtxStep {α F : Type*} [Primcodable α] [Primcodable F] (cf : CompFieldOps α F)
    (p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ) : F :=
  if p.1.2.2.2.1 ++ p.1.2.1.getD p.2.2 [] ++ p.1.2.2.2.2.1 = p.1.2.2.2.2.2 then
    (cf.ops p.1.1).add p.2.1 (p.1.2.2.1.getD p.2.2 (cf.ops p.1.1).zero)
  else p.2.1

private lemma computable_embedCtxStep {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) : Computable (embedCtxStep cf) := by
  have ha : Computable (fun p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ => p.1.1) :=
    Computable.comp Computable.fst Computable.fst
  have hWd : Computable (fun p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ => p.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst)
  have hc : Computable (fun p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ => p.1.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))
  have hu : Computable (fun p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ => p.1.2.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)))
  have hv : Computable (fun p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ => p.1.2.2.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))
  have hw : Computable (fun p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ => p.1.2.2.2.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))
  have hacc : Computable (fun p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ => p.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hj : Computable (fun p : (α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ) × F × ℕ => p.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hgetW := computable_list_getD hWd hj (Computable.const ([] : List ℕ))
  have hword1 := Computable₂.comp Primrec.list_append.to_comp hu hgetW
  have hword := Computable₂.comp Primrec.list_append.to_comp hword1 hv
  have hcond_b := computable_list_nat_eq_bool.comp (Computable.pair hword hw)
  have hgetC := computable_list_getD hc hj (cf.computable_zero.comp ha)
  have hadd := cf.computable_add.comp (Computable.pair ha (Computable.pair hacc hgetC))
  exact (Computable.cond hcond_b hadd hacc).of_eq fun p => by
    dsimp only [embedCtxStep]
    by_cases h : p.1.2.2.2.1 ++ p.1.2.1.getD p.2.2 [] ++ p.1.2.2.2.2.1 = p.1.2.2.2.2.2 <;>
      simp

private def embedCtxWord {F : Type*} (ops : FieldOps F) (Wd : List (List ℕ))
    (c : List F) (u v w : List ℕ) : F :=
  (List.range Wd.length).foldl
    (fun acc j => if u ++ Wd.getD j [] ++ v = w then ops.add acc (c.getD j ops.zero) else acc)
    ops.zero

private lemma computable_embedCtxWord {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun x : α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ =>
      embedCtxWord (cf.ops x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have hlen : Computable (fun x : α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ =>
      x.2.1.length) :=
    Primrec.list_length.to_comp.comp (Computable.comp Computable.fst Computable.snd)
  have hz : Computable (fun x : α × List (List ℕ) × List F × List ℕ × List ℕ × List ℕ =>
      (cf.ops x.1).zero) :=
    cf.computable_zero.comp Computable.fst
  have hfold := computable_list_foldl
    _
    (computable_list_range.comp hlen)
    hz
    (computable_embedCtxStep cf)
  exact hfold.of_eq fun _ => rfl

private lemma computable_embedCtxRowOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : α × (List (List ℕ) × List (List ℕ)) × (List ℕ × List ℕ) × List F =>
      embedCtxRowOps (cf.ops t.1) t.2.1.1 t.2.1.2 t.2.2.1.1 t.2.2.1.2 t.2.2.2) := by
  have hWn : Computable (fun t : α × (List (List ℕ) × List (List ℕ)) × (List ℕ × List ℕ) × List F =>
      t.2.1.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.fst Computable.snd)
  have harg : Computable (fun p : (α × (List (List ℕ) × List (List ℕ)) × (List ℕ × List ℕ) × List F) × List ℕ =>
      (p.1.1, p.1.2.1.1, p.1.2.2.2, p.1.2.2.1.1, p.1.2.2.1.2, p.2)) :=
    Computable.pair
      (Computable.comp Computable.fst Computable.fst)
      (Computable.pair
        (Computable.comp Computable.fst (Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst)))
        (Computable.pair
          (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)))
          (Computable.pair
            (Computable.comp Computable.fst (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))
            (Computable.pair
              (Computable.comp Computable.snd (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))
              Computable.snd))))
  have hmap := computable_list_map _ hWn ((computable_embedCtxWord cf).comp harg)
  exact hmap.of_eq fun _ => rfl

private def fpCtxLoopC {F : Type*} (ops : FieldOps F) (Wd Wn : List (List ℕ))
    (Kd : List (List F)) (u v : List ℕ) : List (List F) :=
  Kd.map fun c => embedCtxRowOps ops Wd Wn u v c

private lemma computable_fpCtxLoopC {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun x : α × List (List ℕ) × List (List ℕ) × List (List F) × List ℕ × List ℕ =>
      fpCtxLoopC (cf.ops x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have hKd : Computable (fun x : α × List (List ℕ) × List (List ℕ) × List (List F) × List ℕ × List ℕ =>
      x.2.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd))
  have harg : Computable (fun p : (α × List (List ℕ) × List (List ℕ) × List (List F) × List ℕ × List ℕ) × List F =>
      (p.1.1, (p.1.2.1, p.1.2.2.1), (p.1.2.2.2.2.1, p.1.2.2.2.2.2), p.2)) :=
    Computable.pair
      (Computable.comp Computable.fst Computable.fst)
      (Computable.pair
        (Computable.pair
          (Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst))
          (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))
        (Computable.pair
          (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))
          Computable.snd))
  have hmap := computable_list_map _ hKd ((computable_embedCtxRowOps cf).comp harg)
  exact hmap.of_eq fun _ => rfl

private def fpCtxLoopV {F : Type*} (ops : FieldOps F) (ws : List ℕ)
    (Wd Wn : List (List ℕ)) (Kd : List (List F)) (r : ℕ) (u : List ℕ) : List (List F) :=
  ((wordsOfWeight ws r).map fun v => fpCtxLoopC ops Wd Wn Kd u v).flatten

private lemma computable_fpCtxLoopV {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun x : α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × List ℕ =>
      fpCtxLoopV (cf.ops x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  have hws : Computable (fun x : α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × List ℕ =>
      x.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hr : Computable (fun x : α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × List ℕ =>
      x.2.2.2.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd))))
  have harg : Computable (fun p : (α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × List ℕ) × List ℕ =>
      (p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.2, p.2)) :=
    Computable.pair
      (Computable.comp Computable.fst Computable.fst)
      (Computable.pair
        (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)))
        (Computable.pair
          (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))
          (Computable.pair
            (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)))))
            (Computable.pair
              (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))))
              Computable.snd))))
  have hmap := computable_list_map _
    (Computable₂.comp computable_wordsOfWeight hws hr)
    ((computable_fpCtxLoopC cf).comp harg)
  exact (computable_list_flatten.comp hmap).of_eq fun _ => rfl

private def fpCtxLoopU {F : Type*} (ops : FieldOps F) (ws : List ℕ)
    (Wd Wn : List (List ℕ)) (Kd : List (List F)) (nd l : ℕ) : List (List F) :=
  ((wordsOfWeight ws l).map fun u => fpCtxLoopV ops ws Wd Wn Kd (nd - l) u).flatten

private lemma computable_fpCtxLoopU {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun x : α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × ℕ =>
      fpCtxLoopU (cf.ops x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  have hws : Computable (fun x : α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × ℕ =>
      x.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hl : Computable (fun x : α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × ℕ =>
      x.2.2.2.2.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd))))
  have hnd : Computable (fun x : α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × ℕ =>
      x.2.2.2.2.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd))))
  have harg : Computable (fun p : (α × List ℕ × List (List ℕ) × List (List ℕ) × List (List F) × ℕ × ℕ) × List ℕ =>
      (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.1 - p.1.2.2.2.2.2.2, p.2)) :=
    Computable.pair
      (Computable.comp Computable.fst Computable.fst)
      (Computable.pair
        (hws.comp Computable.fst)
        (Computable.pair
          (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)))
          (Computable.pair
            (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst))))
            (Computable.pair
              (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)))))
              (Computable.pair
                (Computable₂.comp Primrec.nat_sub.to_comp (hnd.comp Computable.fst) (hl.comp Computable.fst))
                Computable.snd)))))
  have hmap := computable_list_map _
    (Computable₂.comp computable_wordsOfWeight hws hl)
    ((computable_fpCtxLoopV cf).comp harg)
  exact (computable_list_flatten.comp hmap).of_eq fun _ => rfl

private lemma computable_fpContextRowsAtDegOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) =>
      fpContextRowsAtDegOps (cf.ops t.1.1.1) t.1.1.2.1 t.1.1.2.2 t.1.2 t.2.1 t.2.2) := by
  have ha : Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) => t.1.1.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.fst Computable.fst)
  have hm : Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) => t.1.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.fst Computable.fst))
  have hB : Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) => t.1.1.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.fst Computable.fst))
  have hWn : Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) => t.1.2) :=
    Computable.comp Computable.snd Computable.fst
  have hn : Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hd : Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hws := computable_list_map _ hB
    (Computable.comp Computable.snd (Computable.snd : Computable (fun p : (((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ)) × (RawPoly ℕ F × ℕ) => p.2)))
  have hWd := Computable₂.comp computable_wordsOfWeight hws hd
  have hpow := computable_nat_pow hm hd
  have hmat := (computable_evalWordMatGensOps cf).comp (Computable.pair ha (Computable.pair hm (Computable.pair hB hd)))
  have hKd := (computable_leftNullspaceBasisOps cf).comp (Computable.pair ha (Computable.pair hpow hmat))
  have hnd := Computable₂.comp Primrec.nat_sub.to_comp hn hd
  have harg : Computable (fun p : (((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ =>
      (p.1.1.1.1, p.1.1.1.2.2.map Prod.snd, wordsOfWeight (p.1.1.1.2.2.map Prod.snd) p.1.2.2, p.1.1.2,
        leftNullspaceBasisOps (cf.ops p.1.1.1.1) (p.1.1.1.2.1 ^ p.1.2.2)
          (evalWordMatGensOps (cf.ops p.1.1.1.1) p.1.1.1.2.1 p.1.1.1.2.2 p.1.2.2),
        p.1.2.1 - p.1.2.2, p.2)) :=
    Computable.pair
      (ha.comp Computable.fst)
      (Computable.pair
        (hws.comp Computable.fst)
        (Computable.pair
          (hWd.comp Computable.fst)
          (Computable.pair
            (hWn.comp Computable.fst)
            (Computable.pair
              (hKd.comp Computable.fst)
              (Computable.pair (hnd.comp Computable.fst) Computable.snd)))))
  have hmap := computable_list_map _
    (computable_list_range.comp (Primrec.succ.to_comp.comp hnd))
    ((computable_fpCtxLoopU cf).comp harg)
  exact (computable_list_flatten.comp hmap).of_eq fun t => by
    dsimp only [fpContextRowsAtDegOps, fpCtxLoopU, fpCtxLoopV, fpCtxLoopC]
    simp only [List.flatMap_def]

private def fpCtxDegBranch {F : Type*} (ops : FieldOps F) (m : ℕ)
    (B : List (RawPoly ℕ F × ℕ)) (Wn : List (List ℕ)) (n d : ℕ) : List (List F) :=
  if d ≤ n then fpContextRowsAtDegOps ops m B Wn n d else []

private lemma computable_fpCtxDegBranch {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) =>
      fpCtxDegBranch (cf.ops t.1.1.1) t.1.1.2.1 t.1.1.2.2 t.1.2 t.2.1 t.2.2) := by
  have hd : Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hn : Computable (fun t : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × List (List ℕ)) × (ℕ × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hcond := Computable₂.comp Primrec.nat_le.decide.to_comp hd hn
  exact (Computable.cond hcond (computable_fpContextRowsAtDegOps cf)
    (Computable.const ([] : List (List F)))).of_eq fun t => by
      dsimp only [fpCtxDegBranch]
      by_cases h : t.2.2 ≤ t.2.1 <;> simp [h]

private lemma computable_fpContextRowsFromBOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × List (RawPoly ℕ F × ℕ)) × (ℕ × ℕ) =>
      fpContextRowsFromBOps (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  have hB : Computable (fun t : (α × ℕ × List (RawPoly ℕ F × ℕ)) × (ℕ × ℕ) => t.1.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)
  have hws := computable_list_map _ hB
    (Computable.comp Computable.snd (Computable.snd : Computable (fun p : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × (ℕ × ℕ)) × (RawPoly ℕ F × ℕ) => p.2)))
  have hn : Computable (fun t : (α × ℕ × List (RawPoly ℕ F × ℕ)) × (ℕ × ℕ) => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hb : Computable (fun t : (α × ℕ × List (RawPoly ℕ F × ℕ)) × (ℕ × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hWn := Computable₂.comp computable_wordsOfWeight hws hn
  have harg : Computable (fun q : ((α × ℕ × List (RawPoly ℕ F × ℕ)) × (ℕ × ℕ)) × ℕ =>
      ((q.1.1, wordsOfWeight (q.1.1.2.2.map Prod.snd) q.1.2.2), (q.1.2.2, q.2))) :=
    Computable.pair
      (Computable.pair (Computable.comp Computable.fst Computable.fst) (hWn.comp Computable.fst))
      (Computable.pair (hn.comp Computable.fst) Computable.snd)
  have hmap := computable_list_map _
    (computable_list_range.comp (Primrec.succ.to_comp.comp hb))
    ((computable_fpCtxDegBranch cf).comp harg)
  exact (computable_list_flatten.comp hmap).of_eq fun t => by
    dsimp only [fpContextRowsFromBOps, fpCtxDegBranch]
    rw [List.flatMap_def]

private def fpTestAllInSpan {F : Type*} (ops : FieldOps F) (len : ℕ)
    (ctxRows kn : List (List F)) : Bool :=
  kn.all (inSpanOps ops len ctxRows)

private lemma computable_fpTestAllInSpan {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : α × ℕ × List (List F) × List (List F) =>
      fpTestAllInSpan (cf.ops t.1) t.2.1 t.2.2.1 t.2.2.2) := by
  have hkn : Computable (fun t : α × ℕ × List (List F) × List (List F) => t.2.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.snd)
  have hall := computable_list_all _ hkn
    ((computable_inSpanOps cf).comp (Computable.pair
      (Computable.comp Computable.fst Computable.fst)
      (Computable.pair
        (Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst))
        (Computable.pair
          (Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)))
          Computable.snd))))
  exact hall.of_eq fun _ => rfl

lemma computable_fpTestOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) =>
      fpTestOps (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  have hB : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) =>
      selectMinBasisOps (cf.ops t.1.1) t.1.2.1 t.1.2.2) :=
    (computable_selectMinBasisOps cf).comp Computable.fst
  have ha : Computable (fun u : ((α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ)) × List (RawPoly ℕ F × ℕ) => u.1.1.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.fst Computable.fst)
  have hm : Computable (fun u : ((α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ)) × List (RawPoly ℕ F × ℕ) => u.1.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.fst Computable.fst))
  have hb : Computable (fun u : ((α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ)) × List (RawPoly ℕ F × ℕ) => u.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst)
  have hn : Computable (fun u : ((α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ)) × List (RawPoly ℕ F × ℕ) => u.1.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)
  have hB2 : Computable (fun u : ((α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ)) × List (RawPoly ℕ F × ℕ) => u.2) :=
    Computable.snd
  have hws := computable_list_map _ hB2
    (Computable.comp Computable.snd (Computable.snd : Computable (fun p : (((α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ)) × List (RawPoly ℕ F × ℕ)) × (RawPoly ℕ F × ℕ) => p.2)))
  have hWn := Computable₂.comp computable_wordsOfWeight hws hn
  have hctx := (computable_fpContextRowsFromBOps cf).comp (Computable.pair
    (Computable.pair ha (Computable.pair hm hB2))
    (Computable.pair hb hn))
  have hpow := computable_nat_pow hm hn
  have hmat := (computable_evalWordMatGensOps cf).comp
    (Computable.pair ha (Computable.pair hm (Computable.pair hB2 hn)))
  have hKn := (computable_leftNullspaceBasisOps cf).comp
    (Computable.pair ha (Computable.pair hpow hmat))
  have hres := (computable_fpTestAllInSpan cf).comp (Computable.pair
    ha (Computable.pair (Primrec.list_length.to_comp.comp hWn) (Computable.pair hctx hKn)))
  exact (hres.comp (Computable.pair Computable.id hB)).of_eq fun _ => rfl

end FPSigma02Computable

section FPSigma02Semantics

private lemma fp_weightSum_append (ws u v : List ℕ) :
    weightSum ws (u ++ v) = weightSum ws u + weightSum ws v := by
  induction u with
  | nil => simp [weightSum_nil]
  | cons a u ih =>
    simp only [List.cons_append, weightSum_cons, ih, add_assoc]

private noncomputable def fp_wordGen (K : Type*) [Field K] (k : ℕ) (u : List ℕ) :
    FreeAlgebra K (Fin k) :=
  (u.map fun i => if hi : i < k then FreeAlgebra.ι K ⟨i, hi⟩ else 0).prod

private lemma fp_wordGen_nil (K : Type*) [Field K] (k : ℕ) :
    fp_wordGen K k [] = 1 := rfl

private lemma fp_wordGen_cons (K : Type*) [Field K] (k i : ℕ) (hi : i < k) (u : List ℕ) :
    fp_wordGen K k (i :: u) = FreeAlgebra.ι K ⟨i, hi⟩ * fp_wordGen K k u := by
  simp [fp_wordGen, dite_eq_left hi]

private lemma fp_wordGen_append (K : Type*) [Field K] (k : ℕ) (u v : List ℕ) :
    fp_wordGen K k (u ++ v) = fp_wordGen K k u * fp_wordGen K k v := by
  simp [fp_wordGen, List.map_append, List.prod_append]

private lemma fp_wordGen_map_fin (K : Type*) [Field K] {k : ℕ} (w : List (Fin k)) :
    fp_wordGen K k (w.map Fin.val) =
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)).symm
        (MonoidAlgebra.of K (FreeMonoid (Fin k)) (FreeMonoid.ofList w)) := by
  induction w with
  | nil =>
    rw [List.map_nil, fp_wordGen_nil]
    have h1 : FreeMonoid.ofList ([] : List (Fin k)) = 1 := rfl
    rw [h1, map_one, map_one]
  | cons a w ih =>
    rw [List.map_cons, fp_wordGen_cons K k a.1 a.isLt, ih]
    have ha : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)).symm
        (MonoidAlgebra.of K (FreeMonoid (Fin k)) (FreeMonoid.of a)) = FreeAlgebra.ι K a := by
      apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)).injective
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    have hmul : FreeMonoid.of a * FreeMonoid.ofList w = FreeMonoid.ofList (a :: w) := rfl
    rw [← hmul, map_mul, map_mul, ha]

private lemma fp_coeff_fp_wordGen_map (K : Type*) [Field K] {k : ℕ} (v w : List (Fin k)) :
    coeff v (fp_wordGen K k (w.map Fin.val)) = if v = w then 1 else 0 := by
  rw [fp_wordGen_map_fin]
  change ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k))
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)).symm
      (MonoidAlgebra.of K (FreeMonoid (Fin k)) (FreeMonoid.ofList w)))).coeff
    (FreeMonoid.ofList v) = if v = w then 1 else 0
  rw [AlgEquiv.apply_symm_apply]
  change (Finsupp.single (FreeMonoid.ofList w) (1 : K)) (FreeMonoid.ofList v) =
    if v = w then 1 else 0
  by_cases hvw : v = w
  · subst hvw; simp
  · have hne : FreeMonoid.ofList w ≠ FreeMonoid.ofList v := by
      intro heq
      exact hvw (congrArg FreeMonoid.toList heq).symm
    simp [hvw]

private lemma fp_coeff_fp_wordGen (K : Type*) [Field K] {k : ℕ} (v : List (Fin k))
    (u : List ℕ) (hu : ∀ i ∈ u, i < k) :
    coeff v (fp_wordGen K k u) = if v.map Fin.val = u then 1 else 0 := by
  let w : List (Fin k) := u.pmap (fun i hi => ⟨i, hi⟩) hu
  have hw : w.map Fin.val = u := by
    simp only [w, List.map_pmap, List.pmap_eq_map, List.map_id']
  have h1 : coeff v (fp_wordGen K k (w.map Fin.val)) = if v = w then 1 else 0 :=
    fp_coeff_fp_wordGen_map K v w
  rw [hw] at h1
  rw [h1]
  by_cases hvw : v = w
  · subst hvw; simp [hw]
  · have hne : v.map Fin.val ≠ u := by
      intro heq
      rw [← hw] at heq
      exact hvw (List.map_injective_iff.mpr Fin.val_injective heq)
    simp [hvw, hne]

private noncomputable def fp_weightedHomogPart {K : Type*} [Field K] (ws : List ℕ) (d : ℕ)
    {k : ℕ} (p : FreeAlgebra K (Fin k)) : FreeAlgebra K (Fin k) :=
  let ep := (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)) p
  ∑ u ∈ ep.coeff.support.filter (fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val) = d),
    (ep.coeff u) • fp_wordGen K k ((FreeMonoid.toList u).map Fin.val)

private lemma fp_freeAlg_eq_sum {K : Type*} [Field K] {k : ℕ} (p : FreeAlgebra K (Fin k)) :
    let ep := (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)) p
    p = ∑ u ∈ ep.coeff.support,
      (ep.coeff u) • fp_wordGen K k ((FreeMonoid.toList u).map Fin.val) := by
  intro ep
  let toMA := (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)).toRingEquiv
  apply toMA.injective
  have hsum : ep = ∑ u ∈ ep.coeff.support,
      (ep.coeff u) • MonoidAlgebra.of K (FreeMonoid (Fin k)) u := by
    classical
    have hs := Finsupp.sum_single ep.coeff
    rw [Finsupp.sum] at hs
    ext x
    change ep.coeff x = (∑ u ∈ ep.coeff.support,
      (ep.coeff u) • MonoidAlgebra.of K (FreeMonoid (Fin k)) u).coeff x
    have h1 : (∑ u ∈ ep.coeff.support,
        (ep.coeff u) • MonoidAlgebra.of K (FreeMonoid (Fin k)) u) =
        ∑ u ∈ ep.coeff.support, ⟨Finsupp.single u (ep.coeff u)⟩ := by
      refine Finset.sum_congr rfl fun u _ => ?_
      ext y
      change (ep.coeff u) * (Finsupp.single u (1 : K)) y = (Finsupp.single u (ep.coeff u)) y
      by_cases hy : u = y
      · subst hy; simp
      · simp [hy]
    rw [h1, MonoidAlgebra.coeff_sum]
    conv_lhs => rw [← hs]
  change ep = toMA (∑ u ∈ ep.coeff.support,
    (ep.coeff u) • fp_wordGen K k ((FreeMonoid.toList u).map Fin.val))
  rw [map_sum]
  conv_lhs => rw [hsum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hm : toMA ((ep.coeff u) • fp_wordGen K k ((FreeMonoid.toList u).map Fin.val)) =
      (ep.coeff u) • toMA (fp_wordGen K k ((FreeMonoid.toList u).map Fin.val)) :=
    map_smul (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)) _ _
  rw [hm]
  congr 1
  have hu : u = FreeMonoid.ofList (FreeMonoid.toList u) := rfl
  rw [fp_wordGen_map_fin]
  change MonoidAlgebra.of K (FreeMonoid (Fin k)) u =
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k))
      ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)).symm
        (MonoidAlgebra.of K (FreeMonoid (Fin k)) (FreeMonoid.ofList (FreeMonoid.toList u))))
  rw [AlgEquiv.apply_symm_apply, ← hu]

private lemma fp_coeff_ext {K : Type*} [Field K] {k : ℕ} {f g : FreeAlgebra K (Fin k)}
    (h : ∀ w : List (Fin k), coeff w f = coeff w g) : f = g := by
  let toMA := (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)).toRingEquiv
  apply toMA.injective
  ext u
  exact h (FreeMonoid.toList u)

private lemma fp_coeff_weightedHomogPart {K : Type*} [Field K] (ws : List ℕ) (d : ℕ)
    {k : ℕ} (p : FreeAlgebra K (Fin k)) (w : List (Fin k)) :
    coeff w (fp_weightedHomogPart ws d p) =
      if weightSum ws (w.map Fin.val) = d then coeff w p else 0 := by
  classical
  let ep := (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)) p
  dsimp only [fp_weightedHomogPart]
  rw [coeff_sum]
  simp only [coeff_smul]
  have h1 : ∀ u ∈ ep.coeff.support.filter (fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val) = d),
      ep.coeff u * coeff w (fp_wordGen K k ((FreeMonoid.toList u).map Fin.val)) =
      if u = FreeMonoid.ofList w then ep.coeff u else 0 := by
    intro u _
    rw [fp_coeff_fp_wordGen_map K w (FreeMonoid.toList u)]
    by_cases hwu : w = FreeMonoid.toList u
    · have huw : u = FreeMonoid.ofList w := congrArg FreeMonoid.ofList hwu.symm
      rw [ite_eq_left hwu, mul_one, ite_eq_left huw]
    · have huw : u ≠ FreeMonoid.ofList w := fun h => hwu (congrArg FreeMonoid.toList h.symm)
      rw [ite_eq_right hwu, mul_zero, ite_eq_right huw]
  rw [Finset.sum_congr rfl h1]
  by_cases hwdeg : weightSum ws (w.map Fin.val) = d
  · simp only [hwdeg, ↓reduceIte]
    by_cases hmem : FreeMonoid.ofList w ∈ ep.coeff.support
    · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
      · simp; rfl
      · intro u _ huw; simp [huw]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hmem, hwdeg⟩)
    · have hzero : coeff w p = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hzero, Finset.sum_eq_zero]
      intro u hu
      have hne : u ≠ FreeMonoid.ofList w := fun heq => hmem (heq ▸ (Finset.mem_filter.mp hu).1)
      simp [hne]
  · simp only [hwdeg, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro u hu
    have hu_deg := (Finset.mem_filter.mp hu).2
    have hne : u ≠ FreeMonoid.ofList w := by
      intro heq
      apply hwdeg
      rw [← hu_deg, heq]
    simp [hne]

private lemma fp_weightedHomogPart_zero {K : Type*} [Field K] (ws : List ℕ) (d : ℕ) (k : ℕ) :
    fp_weightedHomogPart ws d (0 : FreeAlgebra K (Fin k)) = 0 := by
  apply fp_coeff_ext; intro w
  rw [fp_coeff_weightedHomogPart]; simp [coeff]

private lemma fp_weightedHomogPart_add {K : Type*} [Field K] (ws : List ℕ) (d : ℕ)
    {k : ℕ} (a b : FreeAlgebra K (Fin k)) :
    fp_weightedHomogPart ws d (a + b) =
      fp_weightedHomogPart ws d a + fp_weightedHomogPart ws d b := by
  apply fp_coeff_ext; intro w
  rw [coeff_add, fp_coeff_weightedHomogPart, fp_coeff_weightedHomogPart, fp_coeff_weightedHomogPart,
    coeff_add]
  by_cases h : weightSum ws (w.map Fin.val) = d <;> simp [h]

private lemma fp_weightedHomogPart_neg {K : Type*} [Field K] (ws : List ℕ) (d : ℕ)
    {k : ℕ} (a : FreeAlgebra K (Fin k)) :
    fp_weightedHomogPart ws d (-a) = -fp_weightedHomogPart ws d a := by
  have h := fp_weightedHomogPart_add ws d (-a) a
  rw [neg_add_cancel, fp_weightedHomogPart_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma fp_weightedHomogPart_smul {K : Type*} [Field K] (ws : List ℕ) (d : ℕ)
    {k : ℕ} (c : K) (a : FreeAlgebra K (Fin k)) :
    fp_weightedHomogPart ws d (c • a) = c • fp_weightedHomogPart ws d a := by
  apply fp_coeff_ext; intro w
  rw [coeff_smul, fp_coeff_weightedHomogPart, fp_coeff_weightedHomogPart, coeff_smul]
  by_cases h : weightSum ws (w.map Fin.val) = d <;> simp [h]

private lemma fp_sum_weightedHomogPart {K : Type*} [Field K] (ws : List ℕ)
    {k : ℕ} (p : FreeAlgebra K (Fin k)) :
    ∃ N : ℕ, (∑ d ∈ Finset.range (N + 1), fp_weightedHomogPart ws d p) = p ∧
      ∀ d > N, fp_weightedHomogPart ws d p = 0 := by
  let ep := (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin k)) p
  refine ⟨ep.coeff.support.sup (fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val)), ?_, ?_⟩
  · apply fp_coeff_ext; intro w
    rw [coeff_sum]
    simp_rw [fp_coeff_weightedHomogPart]
    by_cases hmem : FreeMonoid.ofList w ∈ ep.coeff.support
    · have hle : weightSum ws (w.map Fin.val) ≤
          ep.coeff.support.sup (fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val)) :=
        Finset.le_sup (f := fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val)) hmem
      rw [Finset.sum_eq_single (weightSum ws (w.map Fin.val))]
      · simp
      · intro d _ hd; simp [hd.symm]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    · have hzero : coeff w p = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hzero, Finset.sum_eq_zero]
      intro d _
      split_ifs <;> simp
  · intro d hd
    apply fp_coeff_ext; intro w
    rw [fp_coeff_weightedHomogPart]
    have hz : coeff w (0 : FreeAlgebra K (Fin k)) = 0 := by simp [coeff]
    rw [hz]
    by_cases hw : weightSum ws (w.map Fin.val) = d
    · by_cases hmem : FreeMonoid.ofList w ∈ ep.coeff.support
      · have hle : weightSum ws (w.map Fin.val) ≤
            ep.coeff.support.sup (fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val)) :=
          Finset.le_sup (f := fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val)) hmem
        omega
      · have hzero : coeff w p = 0 := Finsupp.notMem_support_iff.mp hmem
        simp [hw, hzero]
    · simp [hw]

private lemma fp_weightedHomogPart_homog {K : Type*} [Field K] (ws : List ℕ) (d : ℕ)
    {k : ℕ} (p : FreeAlgebra K (Fin k)) (w : List (Fin k)) :
    coeff w (fp_weightedHomogPart ws d p) ≠ 0 → weightSum ws (w.map Fin.val) = d := by
  rw [fp_coeff_weightedHomogPart]
  intro h
  by_cases hw : weightSum ws (w.map Fin.val) = d
  · exact hw
  · simp [hw] at h

private lemma fp_weightedHomogPart_of_homog {K : Type*} [Field K] (ws : List ℕ)
    {k : ℕ} (d₀ : ℕ) (x : FreeAlgebra K (Fin k))
    (hx : ∀ w : List (Fin k), coeff w x ≠ 0 → weightSum ws (w.map Fin.val) = d₀)
    (d : ℕ) :
    fp_weightedHomogPart ws d x = if d = d₀ then x else 0 := by
  apply fp_coeff_ext; intro w
  rw [fp_coeff_weightedHomogPart]
  by_cases hxw : coeff w x = 0
  · by_cases hd : d = d₀
    · simp [hd, hxw]
    · have hz : coeff w (0 : FreeAlgebra K (Fin k)) = 0 := by simp [coeff]
      simp [hd, hxw, hz]
  · have hw := hx w hxw
    rw [hw]
    by_cases hd : d = d₀
    · simp [hd]
    · have hne : d₀ ≠ d := fun h => hd h.symm
      simp [hd, hne, coeff]

private lemma fp_coeff_mul_homog {K : Type*} [Field K] {m : ℕ}
    {d₁ d₂ : ℕ} {a b : FreeAlgebra K (Fin m)}
    (ha : ∀ w : List (Fin m), coeff w a ≠ 0 → w.length = d₁)
    (hb : ∀ w : List (Fin m), coeff w b ≠ 0 → w.length = d₂) :
    ∀ w : List (Fin m), coeff w (a * b) ≠ 0 → w.length = d₁ + d₂ := by
  intro w hw
  rw [coeff_mul] at hw
  obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h1 := ha (w.take i) (left_ne_zero_of_mul hterm)
  have h2 := hb (w.drop i) (right_ne_zero_of_mul hterm)
  have hlen : (w.take i).length + (w.drop i).length = w.length := by
    rw [← List.length_append, List.take_append_drop]
  omega

private lemma fp_coeff_evalWordProdGen_homog {K : Type*} [Field K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2)
    (u : List ℕ) (hu : ∀ i ∈ u, i < B.length) :
    ∀ w : List (Fin m), coeff w (evalWordProdGen m B u) ≠ 0 →
      w.length = weightSum (B.map Prod.snd) u := by
  induction u with
  | nil =>
    intro w hw
    change coeff w (1 : FreeAlgebra K (Fin m)) ≠ 0 at hw
    have hw0 : w = [] := by
      by_contra hne
      apply hw
      have hone : (1 : FreeAlgebra K (Fin m)) = fp_wordGen K m (([] : List (Fin m)).map Fin.val) := rfl
      rw [hone, fp_coeff_fp_wordGen_map]
      simp [hne]
    subst hw0; rfl
  | cons a u ih =>
    intro w hw
    have ha_lt : a < B.length := hu a (by simp)
    have hu' : ∀ i ∈ u, i < B.length := fun i hi => hu i (by simp [hi])
    have hmul : evalWordProdGen m B (a :: u) =
        evalRawPolyFin m B[a].1 * evalWordProdGen m B u := by
      simp [evalWordProdGen, ha_lt]
    rw [hmul] at hw
    have ha_hom := hB_homog B[a] (List.getElem_mem ha_lt)
    have hu_hom := ih hu'
    have hlen := fp_coeff_mul_homog ha_hom hu_hom w hw
    rw [weightSum_cons_getElem B a ha_lt u]
    exact hlen

private lemma fp_f_wordGen_eq {K : Type*} [Field K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (R : Subalgebra K (FreeAlgebra K (Fin m)))
    (f : FreeAlgebra K (Fin B.length) →ₐ[K] R)
    (hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j.1].1)
    (u : List ℕ) (hu : ∀ i ∈ u, i < B.length) :
    (f (fp_wordGen K B.length u)).1 = evalWordProdGen m B u := by
  induction u with
  | nil =>
    simp [fp_wordGen, evalWordProdGen]
  | cons a u ih =>
    have ha : a < B.length := hu a (by simp)
    have hu' : ∀ i ∈ u, i < B.length := fun i hi => hu i (by simp [hi])
    rw [fp_wordGen_cons K B.length a ha u, map_mul, R.coe_mul, hf_iota ⟨a, ha⟩, ih hu']
    simp [evalWordProdGen, ha]

private lemma fp_f_weightedHomog_len {K : Type*} [Field K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2)
    (R : Subalgebra K (FreeAlgebra K (Fin m)))
    (f : FreeAlgebra K (Fin B.length) →ₐ[K] R)
    (hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j.1].1)
    (d : ℕ) (x : FreeAlgebra K (Fin B.length))
    (hx : ∀ w : List (Fin B.length), coeff w x ≠ 0 → weightSum (B.map Prod.snd) (w.map Fin.val) = d) :
    ∀ w : List (Fin m), coeff w (f x).1 ≠ 0 → w.length = d := by
  intro w hw
  rw [fp_freeAlg_eq_sum x] at hw
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, coeff_sum] at hw
  obtain ⟨u, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [map_smul, SetLike.val_smul, coeff_smul] at hterm
  have hcu : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin B.length) x).coeff u ≠ 0 :=
    left_ne_zero_of_mul hterm
  have hcw : coeff (FreeMonoid.toList u) x ≠ 0 := hcu
  have hudeg := hx (FreeMonoid.toList u) hcw
  have hlt : ∀ i ∈ (FreeMonoid.toList u).map Fin.val, i < B.length := by
    intro i hi
    simp only [List.mem_map] at hi
    rcases hi with ⟨a, _, rfl⟩
    exact a.isLt
  rw [fp_f_wordGen_eq m B R f hf_iota _ hlt] at hterm
  have hlen := fp_coeff_evalWordProdGen_homog m B hB_homog _ hlt w (right_ne_zero_of_mul hterm)
  exact hlen.trans hudeg

private lemma fp_homogPart_f_eq {K : Type*} [Field K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2)
    (R : Subalgebra K (FreeAlgebra K (Fin m)))
    (f : FreeAlgebra K (Fin B.length) →ₐ[K] R)
    (hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j.1].1)
    (d : ℕ) (p : FreeAlgebra K (Fin B.length)) :
    homogPart d (f p).1 = (f (fp_weightedHomogPart (B.map Prod.snd) d p)).1 := by
  obtain ⟨N, hsum, hgt⟩ := fp_sum_weightedHomogPart (B.map Prod.snd) p
  let M := max N d
  have hMN : N ≤ M := le_max_left N d
  have hMd : d ≤ M := le_max_right N d
  have hsumM : (∑ n ∈ Finset.range (M + 1), fp_weightedHomogPart (B.map Prod.snd) n p) = p := by
    have hsplit : Finset.range (M + 1) = Finset.range (N + 1) ∪
        (Finset.range (M + 1) \ Finset.range (N + 1)) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
      omega
    rw [hsplit, Finset.sum_union disjoint_sdiff_self_right, hsum]
    have hz : ∑ n ∈ Finset.range (M + 1) \ Finset.range (N + 1),
        fp_weightedHomogPart (B.map Prod.snd) n p = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [Finset.mem_sdiff, Finset.mem_range] at hn
      exact hgt n (by omega)
    rw [hz, add_zero]
  apply fp_coeff_ext; intro w
  rw [coeff_homogPart]
  conv_lhs => rw [← hsumM]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, coeff_sum]
  have hd_mem : d ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hterm : ∀ n ∈ Finset.range (M + 1),
      coeff w (f (fp_weightedHomogPart (B.map Prod.snd) n p)).1 =
        if w.length = n then coeff w (f (fp_weightedHomogPart (B.map Prod.snd) n p)).1 else 0 := by
    intro n _
    by_cases hw : w.length = n
    · simp [hw]
    · have hc0 : coeff w (f (fp_weightedHomogPart (B.map Prod.snd) n p)).1 = 0 := by
        by_contra hne
        exact hw (fp_f_weightedHomog_len m B hB_homog R f hf_iota n _
          (fp_weightedHomogPart_homog _ n p) w hne)
      simp [hw, hc0]
  by_cases hwd : w.length = d
  · simp only [hwd, ↓reduceIte]
    rw [Finset.sum_eq_single d]
    · intro n hn hnd
      have hnM : n < M + 1 := Finset.mem_range.mp hn
      rw [hterm n hn]
      have hne : d ≠ n := hnd.symm
      simp [hwd, hne]
    · intro h; exact absurd hd_mem h
  · simp only [hwd, ↓reduceIte]
    have hcd0 : coeff w (f (fp_weightedHomogPart (B.map Prod.snd) d p)).1 = 0 := by
      by_contra hne
      exact hwd (fp_f_weightedHomog_len m B hB_homog R f hf_iota d _
        (fp_weightedHomogPart_homog _ d p) w hne)
    exact hcd0.symm

private noncomputable def fp_decodeWd {K : Type*} [Field K] (B : List (RawPoly ℕ K × ℕ)) (d : ℕ)
    (c : Fin (wordsOfWeight (B.map Prod.snd) d).length → K) : FreeAlgebra K (Fin B.length) :=
  ∑ j : Fin (wordsOfWeight (B.map Prod.snd) d).length,
    c j • fp_wordGen K B.length (wordsOfWeight (B.map Prod.snd) d)[j.1]

private lemma fp_decodeWd_add {K : Type*} [Field K] (B : List (RawPoly ℕ K × ℕ)) (d : ℕ)
    (c₁ c₂ : Fin (wordsOfWeight (B.map Prod.snd) d).length → K) :
    fp_decodeWd B d (c₁ + c₂) = fp_decodeWd B d c₁ + fp_decodeWd B d c₂ := by
  simp [fp_decodeWd, add_smul, Finset.sum_add_distrib]

private lemma fp_decodeWd_smul {K : Type*} [Field K] (B : List (RawPoly ℕ K × ℕ)) (d : ℕ)
    (a : K) (c : Fin (wordsOfWeight (B.map Prod.snd) d).length → K) :
    fp_decodeWd B d (a • c) = a • fp_decodeWd B d c := by
  simp [fp_decodeWd, Finset.smul_sum, smul_smul]

private lemma fp_decodeWd_homog {K : Type*} [Field K] (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w) (d : ℕ)
    (c : Fin (wordsOfWeight (B.map Prod.snd) d).length → K) :
    ∀ w : List (Fin B.length), coeff w (fp_decodeWd B d c) ≠ 0 →
      weightSum (B.map Prod.snd) (w.map Fin.val) = d := by
  intro w hw
  dsimp only [fp_decodeWd] at hw
  rw [coeff_sum] at hw
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [coeff_smul] at hj
  have hmem := (wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mp
    (List.getElem_mem j.isLt)
  have hvars : ∀ i ∈ (wordsOfWeight (B.map Prod.snd) d)[j.1], i < B.length := by
    intro i hi
    rw [← List.length_map (f := Prod.snd)]
    exact hmem.1 i hi
  rw [fp_coeff_fp_wordGen K w _ hvars] at hj
  by_cases heq : w.map Fin.val = (wordsOfWeight (B.map Prod.snd) d)[j.1]
  · rw [heq]; exact hmem.2
  · simp [heq] at hj

private lemma fp_coeff_fp_decodeWd_getElem {K : Type*} [Field K] (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w) (d : ℕ)
    (c : Fin (wordsOfWeight (B.map Prod.snd) d).length → K)
    (j₀ : Fin (wordsOfWeight (B.map Prod.snd) d).length) :
    let Wd := wordsOfWeight (B.map Prod.snd) d
    let hvars : ∀ i ∈ Wd[j₀.1], i < B.length := by
      intro i hi
      rw [← List.length_map (f := Prod.snd)]
      exact ((wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mp (List.getElem_mem j₀.isLt)).1 i hi
    coeff (Wd[j₀.1].pmap (fun i hi => ⟨i, hi⟩) hvars) (fp_decodeWd B d c) = c j₀ := by
  intro Wd hvars
  let w₀ : List (Fin B.length) := Wd[j₀.1].pmap (fun i hi => ⟨i, hi⟩) hvars
  have hw₀ : w₀.map Fin.val = Wd[j₀.1] := by
    simp [w₀, List.map_pmap, List.pmap_eq_map]
  dsimp only [fp_decodeWd]
  rw [coeff_sum]
  rw [Finset.sum_eq_single j₀]
  · rw [coeff_smul]
    have hvars0 : ∀ i ∈ Wd[j₀.1], i < B.length := hvars
    rw [fp_coeff_fp_wordGen K w₀ Wd[j₀.1] hvars0, ite_eq_left hw₀, mul_one]
  · intro j _ hjne
    have hjvars : ∀ i ∈ Wd[j.1], i < B.length := by
      intro i hi
      rw [← List.length_map (f := Prod.snd)]
      exact ((wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mp (List.getElem_mem j.isLt)).1 i hi
    rw [coeff_smul, fp_coeff_fp_wordGen K w₀ Wd[j.1] hjvars]
    have hnod : Wd.Nodup := wordsOfWeight_nodup (B.map Prod.snd) hB_pos d
    have hneq : w₀.map Fin.val ≠ Wd[j.1] := by
      intro heq
      rw [hw₀] at heq
      exact hjne ((List.nodup_iff_injective_getElem.mp hnod) heq).symm
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma fp_decodeWd_injective {K : Type*} [Field K] (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w) (d : ℕ) :
    Function.Injective (fp_decodeWd B d) := by
  intro c₁ c₂ h
  funext j₀
  have h1 := fp_coeff_fp_decodeWd_getElem B hB_pos d c₁ j₀
  have h2 := fp_coeff_fp_decodeWd_getElem B hB_pos d c₂ j₀
  dsimp only at h1 h2
  rw [← h1, ← h2, h]

private lemma fp_homog_eq_decodeWd {K : Type*} [Field K] (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w) (d : ℕ) (x : FreeAlgebra K (Fin B.length))
    (hx : ∀ w : List (Fin B.length), coeff w x ≠ 0 → weightSum (B.map Prod.snd) (w.map Fin.val) = d) :
    ∃ c : Fin (wordsOfWeight (B.map Prod.snd) d).length → K, fp_decodeWd B d c = x := by
  let Wd := wordsOfWeight (B.map Prod.snd) d
  let c : Fin Wd.length → K := fun j =>
    let hvars : ∀ i ∈ Wd[j.1], i < B.length := by
      intro i hi
      rw [← List.length_map (f := Prod.snd)]
      exact ((wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mp (List.getElem_mem j.isLt)).1 i hi
    coeff (Wd[j.1].pmap (fun i hi => ⟨i, hi⟩) hvars) x
  refine ⟨c, fp_coeff_ext fun w => ?_⟩
  by_cases hxw : coeff w x = 0
  · by_cases hw_deg : weightSum (B.map Prod.snd) (w.map Fin.val) = d
    · have hmem : w.map Fin.val ∈ Wd :=
        (wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mpr ⟨fun i hi => by
          simp only [List.mem_map] at hi
          rcases hi with ⟨a, _, rfl⟩
          rw [List.length_map]
          exact a.isLt, hw_deg⟩
      obtain ⟨j₀, hj₀, hweq⟩ := List.mem_iff_getElem.mp hmem
      have hvars0 : ∀ i ∈ Wd[j₀], i < B.length := by
        intro i hi
        rw [← List.length_map (f := Prod.snd)]
        exact ((wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mp (List.getElem_mem hj₀)).1 i hi
      have hw_pmap : w = Wd[j₀].pmap (fun i hi => ⟨i, hi⟩) hvars0 := by
        apply List.map_injective_iff.mpr Fin.val_injective
        have hpm : (Wd[j₀].pmap (fun i hi => (⟨i, hi⟩ : Fin B.length)) hvars0).map Fin.val = Wd[j₀] := by
          simp [List.map_pmap, List.pmap_eq_map]
        rw [hpm, hweq]
      rw [hw_pmap, fp_coeff_fp_decodeWd_getElem B hB_pos d c ⟨j₀, hj₀⟩]
    · have hd0 : coeff w (fp_decodeWd B d c) = 0 := by
        by_contra hne
        exact hw_deg (fp_decodeWd_homog B hB_pos d c w hne)
      rw [hd0, hxw]
  · have hw_deg := hx w hxw
    have hmem : w.map Fin.val ∈ Wd :=
      (wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mpr ⟨fun i hi => by
        simp only [List.mem_map] at hi
        rcases hi with ⟨a, _, rfl⟩
        rw [List.length_map]
        exact a.isLt, hw_deg⟩
    obtain ⟨j₀, hj₀, hweq⟩ := List.mem_iff_getElem.mp hmem
    have hvars0 : ∀ i ∈ Wd[j₀], i < B.length := by
      intro i hi
      rw [← List.length_map (f := Prod.snd)]
      exact ((wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mp (List.getElem_mem hj₀)).1 i hi
    have hw_pmap : w = Wd[j₀].pmap (fun i hi => ⟨i, hi⟩) hvars0 := by
      apply List.map_injective_iff.mpr Fin.val_injective
      have hpm : (Wd[j₀].pmap (fun i hi => (⟨i, hi⟩ : Fin B.length)) hvars0).map Fin.val = Wd[j₀] := by
        simp [List.map_pmap, List.pmap_eq_map]
      rw [hpm, hweq]
    rw [hw_pmap, fp_coeff_fp_decodeWd_getElem B hB_pos d c ⟨j₀, hj₀⟩]

private lemma fp_decodeWd_mem_ker_iff {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w)
    (hB_vars : ∀ q ∈ B, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m)
    (hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2)
    (R : Subalgebra K (FreeAlgebra K (Fin m)))
    (f : FreeAlgebra K (Fin B.length) →ₐ[K] R)
    (hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j.1].1)
    (d : ℕ) (c : Fin (wordsOfWeight (B.map Prod.snd) d).length → K) :
    fp_decodeWd B d c ∈ TwoSidedIdeal.ker f.toRingHom ↔
      c ∈ Submodule.span K (listToVec (wordsOfWeight (B.map Prod.snd) d).length ''
        {v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d)
          (evalWordMatGensOps (effectiveFieldOps K) m B d)}) := by
  let Wd := wordsOfWeight (B.map Prod.snd) d
  let rows := evalWordMatGensOps (effectiveFieldOps K) m B d
  have hrows_len : rows.length = Wd.length := by
    simp [rows, evalWordMatGensOps, Wd]
  have hker : fp_decodeWd B d c ∈ TwoSidedIdeal.ker f.toRingHom ↔ (f (fp_decodeWd B d c)).1 = 0 := by
    rw [TwoSidedIdeal.mem_ker]
    change f (fp_decodeWd B d c) = 0 ↔ (f (fp_decodeWd B d c)).1 = 0
    exact Subtype.ext_iff
  rw [hker]
  have hhom : ∀ w : List (Fin m), coeff w (f (fp_decodeWd B d c)).1 ≠ 0 → w.length = d :=
    fp_f_weightedHomog_len m B hB_homog R f hf_iota d _ (fp_decodeWd_homog B hB_pos d c)
  have hinj : (f (fp_decodeWd B d c)).1 = 0 ↔ wordVecLin K m d (f (fp_decodeWd B d c)).1 = 0 := by
    constructor
    · intro h; rw [h, map_zero]
    · intro h
      exact wordVecLin_inj_on_homog m d hhom h
  rw [hinj]
  have hvec : wordVecLin K m d (f (fp_decodeWd B d c)).1 =
      ∑ j : Fin Wd.length, c j • listToVec (m ^ d) (rows.getD j.1 []) := by
    dsimp only [fp_decodeWd]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, SetLike.val_smul, map_smul]
    congr 1
    have hj_vars : ∀ i ∈ Wd[j.1], i < B.length := by
      intro i hi
      rw [← List.length_map (f := Prod.snd)]
      exact ((wordsOfWeight_mem_iff (B.map Prod.snd) hB_pos d _).mp (List.getElem_mem j.isLt)).1 i hi
    rw [fp_f_wordGen_eq m B R f hf_iota Wd[j.1] hj_vars, ← evalRawPolyFin_evalWordProdOps,
      ← wordVecLin_rawPolyToWordVecOps m d _ (evalWordProdOps_vars_lt m B hB_vars Wd[j.1])]
    congr 1
    have hjlt : j.1 < rows.length := by rw [hrows_len]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
    simp only [rows, evalWordMatGensOps, List.getElem_map]
    rfl
  rw [hvec]
  let c' : Fin rows.length → K := fun i => c ⟨i.1, hrows_len ▸ i.isLt⟩
  have hsum_cast : (∑ j : Fin Wd.length, c j • listToVec (m ^ d) (rows.getD j.1 [])) =
      ∑ i : Fin rows.length, c' i • listToVec (m ^ d) (rows.getD i.1 []) := by
    refine Finset.sum_bij (fun j _ => ⟨j.1, hrows_len.symm ▸ j.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ j₂ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun i _ => ⟨⟨i.1, hrows_len ▸ i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_cast]
  have hnull := leftNullspaceBasis_span_eq (K := K) (m ^ d) rows
  have hmem_null : c' ∈ Submodule.span K (listToVec rows.length ''
      {v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d) rows}) ↔
      ∑ i : Fin rows.length, c' i • listToVec (m ^ d) (rows.getD i.1 []) = 0 := by
    change c' ∈ (Submodule.span K (listToVec rows.length ''
      {v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d) rows}) : Set _) ↔ _
    rw [hnull]; rfl
  rw [← hmem_null]
  let e : (Fin Wd.length → K) ≃ₗ[K] (Fin rows.length → K) :=
    { toFun := fun g i => g ⟨i.1, hrows_len ▸ i.isLt⟩
      invFun := fun g j => g ⟨j.1, hrows_len.symm ▸ j.isLt⟩
      left_inv := fun g => by funext j; rfl
      right_inv := fun g => by funext i; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc' : c' = e.toLinearMap c := rfl
  have himg : e.toLinearMap '' (listToVec Wd.length ''
      {v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d) rows}) =
      listToVec rows.length ''
        {v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d) rows} := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, by funext i; simp [e, listToVec]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨listToVec Wd.length v, ⟨v, hv, rfl⟩, by funext i; simp [e, listToVec]⟩
  rw [hc', ← himg, ← Submodule.map_span]
  constructor
  · intro h
    rcases Submodule.mem_map.mp h with ⟨c₀, hc₀, heq⟩
    rw [← e.injective heq]
    exact hc₀
  · intro hc
    exact Submodule.mem_map_of_mem hc

private lemma fp_decodeWd_embedCtxRowOps {K : Type*} [Field K] [DecidableEq K]
    (B : List (RawPoly ℕ K × ℕ)) (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w)
    (d l r n : ℕ) (hdr : l + d + r = n)
    (u v : List ℕ)
    (hu : u ∈ wordsOfWeight (B.map Prod.snd) l)
    (hv : v ∈ wordsOfWeight (B.map Prod.snd) r)
    (c : List K) :
    let ws := B.map Prod.snd
    let Wd := wordsOfWeight ws d
    let Wn := wordsOfWeight ws n
    fp_decodeWd B n (listToVec Wn.length (embedCtxRowOps (effectiveFieldOps K) Wd Wn u v c)) =
      fp_wordGen K B.length u * fp_decodeWd B d (listToVec Wd.length c) *
        fp_wordGen K B.length v := by
  intro ws Wd Wn
  have hWn_nod : Wn.Nodup := wordsOfWeight_nodup ws hB_pos n
  have hu_mem := (wordsOfWeight_mem_iff ws hB_pos l u).mp hu
  have hv_mem := (wordsOfWeight_mem_iff ws hB_pos r v).mp hv
  have hRHS : fp_wordGen K B.length u * fp_decodeWd B d (listToVec Wd.length c) *
      fp_wordGen K B.length v =
      ∑ j : Fin Wd.length, (c.getD j.1 0) • fp_wordGen K B.length (u ++ Wd[j.1] ++ v) := by
    dsimp only [fp_decodeWd]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← fp_wordGen_append, ← fp_wordGen_append]
    rfl
  rw [hRHS]
  have hemb : ∀ i : Fin Wn.length,
      (listToVec Wn.length (embedCtxRowOps (effectiveFieldOps K) Wd Wn u v c)) i =
        ∑ j : Fin Wd.length, if u ++ Wd[j.1] ++ v = Wn[i.1] then c.getD j.1 0 else 0 := by
    intro i
    change (embedCtxRowOps (effectiveFieldOps K) Wd Wn u v c).getD i.1 0 = _
    rw [List.getD_eq_getElem?_getD]
    dsimp only [embedCtxRowOps]
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some]
    have hfold_gen : ∀ (m₀ : ℕ) (acc : K), m₀ ≤ Wd.length →
        (List.range m₀).foldl (fun acc j =>
          if u ++ Wd.getD j [] ++ v = Wn[i.1] then acc + c.getD j 0 else acc) acc =
        acc + ∑ j ∈ (Finset.univ : Finset (Fin Wd.length)).filter (fun j => j.1 < m₀),
          if u ++ Wd[j.1] ++ v = Wn[i.1] then c.getD j.1 0 else 0 := by
      intro m₀
      induction m₀ with
      | zero =>
        intro acc _; simp
      | succ m₀ ih =>
        intro acc hm₀
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih acc (Nat.le_of_succ_le hm₀)]
        have hsplit : (Finset.univ : Finset (Fin Wd.length)).filter (fun j => j.1 < m₀ + 1) =
            insert ⟨m₀, hm₀⟩ ((Finset.univ : Finset (Fin Wd.length)).filter (fun j => j.1 < m₀)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨m₀, hm₀⟩ : Fin Wd.length) ∉
            (Finset.univ : Finset (Fin Wd.length)).filter (fun j => j.1 < m₀) := by
          simp
        rw [hsplit, Finset.sum_insert hnot]
        have hget : Wd.getD m₀ [] = Wd[m₀] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm₀, Option.getD_some]
        rw [hget]
        split_ifs <;> ring
    have h0 := hfold_gen Wd.length 0 le_rfl
    simpa [effectiveFieldOps] using h0
  dsimp only [fp_decodeWd]
  simp_rw [hemb, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_mem := (wordsOfWeight_mem_iff ws hB_pos d Wd[j.1]).mp (List.getElem_mem j.isLt)
  have hmem_Wn : u ++ Wd[j.1] ++ v ∈ Wn := by
    refine (wordsOfWeight_mem_iff ws hB_pos n _).mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hu_mem.1 x hx
      · exact hj_mem.1 x hx
      · exact hv_mem.1 x hx
    · rw [fp_weightSum_append, fp_weightSum_append, hu_mem.2, hj_mem.2, hv_mem.2, hdr]
  obtain ⟨iw, hiw, hweq⟩ := List.mem_iff_getElem.mp hmem_Wn
  rw [Finset.sum_eq_single ⟨iw, hiw⟩]
  · dsimp only [Wn]
    rw [hweq]
    simp [List.append_assoc]
  · intro i _ hine
    have hneq : u ++ Wd[j.1] ++ v ≠ Wn[i.1] := by
      intro heq
      have hidx : i = ⟨iw, hiw⟩ :=
        (List.nodup_iff_injective_getElem.mp hWn_nod) (heq.symm.trans hweq.symm)
      exact hine hidx
    rw [List.append_assoc] at hneq
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ (⟨iw, hiw⟩ : Fin Wn.length)) h

private noncomputable def fp_contextSubmodule {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ)) (b n : ℕ) :
    Submodule K (FreeAlgebra K (Fin B.length)) :=
  let ws := B.map Prod.snd
  let Wn := wordsOfWeight ws n
  Submodule.span K (fp_decodeWd B n '' (listToVec Wn.length ''
    {row | row ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b n}))

private lemma fp_contextSubmodule_mul_left {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ)) (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w)
    (b l n : ℕ) (u : List ℕ) (hu : u ∈ wordsOfWeight (B.map Prod.snd) l)
    {x : FreeAlgebra K (Fin B.length)} (hx : x ∈ fp_contextSubmodule m B b n) :
    fp_wordGen K B.length u * x ∈ fp_contextSubmodule m B b (l + n) := by
  let L : FreeAlgebra K (Fin B.length) →ₗ[K] FreeAlgebra K (Fin B.length) :=
    LinearMap.mul K (FreeAlgebra K (Fin B.length)) (fp_wordGen K B.length u)
  have hmem : L x ∈ (fp_contextSubmodule m B b n).map L := Submodule.mem_map_of_mem hx
  have hle : (fp_contextSubmodule m B b n).map L ≤ fp_contextSubmodule m B b (l + n) := by
    dsimp only [fp_contextSubmodule]
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨row, hrow, rfl⟩, rfl⟩, rfl⟩
    change row ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b n at hrow
    dsimp only [fpContextRowsFromBOps] at hrow
    rw [List.mem_flatMap] at hrow
    rcases hrow with ⟨d, hd_mem, hrow_d⟩
    rw [List.mem_range] at hd_mem
    by_cases hdn : d ≤ n
    · simp only [hdn, ↓reduceIte] at hrow_d
      dsimp only [fpContextRowsAtDegOps] at hrow_d
      simp only [List.mem_flatMap, List.mem_map] at hrow_d
      rcases hrow_d with ⟨l₀, hl₀, u₀, hu₀, v₀, hv₀, c, hc, rfl⟩
      rw [List.mem_range] at hl₀
      set r₀ := n - d - l₀
      have hdr₀ : l₀ + d + r₀ = n := by omega
      have hdr' : (l + l₀) + d + r₀ = l + n := by omega
      have huu₀ : u ++ u₀ ∈ wordsOfWeight (B.map Prod.snd) (l + l₀) := by
        have h1 := (wordsOfWeight_mem_iff _ hB_pos l u).mp hu
        have h2 := (wordsOfWeight_mem_iff _ hB_pos l₀ u₀).mp hu₀
        exact (wordsOfWeight_mem_iff _ hB_pos (l + l₀) _).mpr ⟨fun z hz => by
          rw [List.mem_append] at hz
          rcases hz with hz | hz
          · exact h1.1 z hz
          · exact h2.1 z hz, by rw [fp_weightSum_append, h1.2, h2.2]⟩
      let row' := embedCtxRowOps (effectiveFieldOps K) (wordsOfWeight (B.map Prod.snd) d)
        (wordsOfWeight (B.map Prod.snd) (l + n)) (u ++ u₀) v₀ c
      have hrow' : row' ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b (l + n) := by
        dsimp only [fpContextRowsFromBOps]
        rw [List.mem_flatMap]
        refine ⟨d, List.mem_range.mpr hd_mem, ?_⟩
        have hdn' : d ≤ l + n := by omega
        simp only [hdn', ↓reduceIte]
        dsimp only [fpContextRowsAtDegOps]
        simp only [List.mem_flatMap, List.mem_map]
        have hr_eq : l + n - d - (l + l₀) = r₀ := by omega
        have hv₀' : v₀ ∈ wordsOfWeight (B.map Prod.snd) (l + n - d - (l + l₀)) := by
          rw [hr_eq]; exact hv₀
        refine ⟨l + l₀, List.mem_range.mpr (by omega), u ++ u₀, huu₀, v₀, hv₀', c, hc, rfl⟩
      have hgen_eq : L (fp_decodeWd B n (listToVec (wordsOfWeight (B.map Prod.snd) n).length
            (embedCtxRowOps (effectiveFieldOps K) (wordsOfWeight (B.map Prod.snd) d)
              (wordsOfWeight (B.map Prod.snd) n) u₀ v₀ c))) =
          fp_decodeWd B (l + n) (listToVec (wordsOfWeight (B.map Prod.snd) (l + n)).length row') := by
        change fp_wordGen K B.length u * _ = _
        rw [fp_decodeWd_embedCtxRowOps B hB_pos d l₀ r₀ n hdr₀ u₀ v₀ hu₀ hv₀ c,
          fp_decodeWd_embedCtxRowOps B hB_pos d (l + l₀) r₀ (l + n) hdr' (u ++ u₀) v₀ huu₀ hv₀ c,
          fp_wordGen_append]
        simp only [mul_assoc]
      rw [hgen_eq]
      exact Submodule.subset_span ⟨_, ⟨row', hrow', rfl⟩, rfl⟩
    · simp [hdn] at hrow_d
  exact hle hmem

private lemma fp_contextSubmodule_mul_right {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ)) (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w)
    (b n r : ℕ) (v : List ℕ) (hv : v ∈ wordsOfWeight (B.map Prod.snd) r)
    {x : FreeAlgebra K (Fin B.length)} (hx : x ∈ fp_contextSubmodule m B b n) :
    x * fp_wordGen K B.length v ∈ fp_contextSubmodule m B b (n + r) := by
  let Rmap : FreeAlgebra K (Fin B.length) →ₗ[K] FreeAlgebra K (Fin B.length) :=
    (LinearMap.mul K (FreeAlgebra K (Fin B.length))).flip (fp_wordGen K B.length v)
  have hmem : Rmap x ∈ (fp_contextSubmodule m B b n).map Rmap := Submodule.mem_map_of_mem hx
  have hle : (fp_contextSubmodule m B b n).map Rmap ≤ fp_contextSubmodule m B b (n + r) := by
    dsimp only [fp_contextSubmodule]
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨row, hrow, rfl⟩, rfl⟩, rfl⟩
    change row ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b n at hrow
    dsimp only [fpContextRowsFromBOps] at hrow
    rw [List.mem_flatMap] at hrow
    rcases hrow with ⟨d, hd_mem, hrow_d⟩
    rw [List.mem_range] at hd_mem
    by_cases hdn : d ≤ n
    · simp only [hdn, ↓reduceIte] at hrow_d
      dsimp only [fpContextRowsAtDegOps] at hrow_d
      simp only [List.mem_flatMap, List.mem_map] at hrow_d
      rcases hrow_d with ⟨l₀, hl₀, u₀, hu₀, v₀, hv₀, c, hc, rfl⟩
      rw [List.mem_range] at hl₀
      set r₀ := n - d - l₀
      have hdr₀ : l₀ + d + r₀ = n := by omega
      have hdr' : l₀ + d + (r₀ + r) = n + r := by omega
      have hv₀v : v₀ ++ v ∈ wordsOfWeight (B.map Prod.snd) (r₀ + r) := by
        have h1 := (wordsOfWeight_mem_iff _ hB_pos r₀ v₀).mp hv₀
        have h2 := (wordsOfWeight_mem_iff _ hB_pos r v).mp hv
        exact (wordsOfWeight_mem_iff _ hB_pos (r₀ + r) _).mpr ⟨fun z hz => by
          rw [List.mem_append] at hz
          rcases hz with hz | hz
          · exact h1.1 z hz
          · exact h2.1 z hz, by rw [fp_weightSum_append, h1.2, h2.2]⟩
      let row' := embedCtxRowOps (effectiveFieldOps K) (wordsOfWeight (B.map Prod.snd) d)
        (wordsOfWeight (B.map Prod.snd) (n + r)) u₀ (v₀ ++ v) c
      have hrow' : row' ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b (n + r) := by
        dsimp only [fpContextRowsFromBOps]
        rw [List.mem_flatMap]
        refine ⟨d, List.mem_range.mpr hd_mem, ?_⟩
        have hdn' : d ≤ n + r := by omega
        simp only [hdn', ↓reduceIte]
        dsimp only [fpContextRowsAtDegOps]
        simp only [List.mem_flatMap, List.mem_map]
        have hr_eq : n + r - d - l₀ = r₀ + r := by omega
        have hv₀v' : v₀ ++ v ∈ wordsOfWeight (B.map Prod.snd) (n + r - d - l₀) := by
          rw [hr_eq]; exact hv₀v
        exact ⟨l₀, List.mem_range.mpr (by omega), u₀, hu₀, v₀ ++ v, hv₀v', c, hc, rfl⟩
      have hgen_eq : Rmap (fp_decodeWd B n (listToVec (wordsOfWeight (B.map Prod.snd) n).length
            (embedCtxRowOps (effectiveFieldOps K) (wordsOfWeight (B.map Prod.snd) d)
              (wordsOfWeight (B.map Prod.snd) n) u₀ v₀ c))) =
          fp_decodeWd B (n + r) (listToVec (wordsOfWeight (B.map Prod.snd) (n + r)).length row') := by
        change _ * fp_wordGen K B.length v = _
        rw [fp_decodeWd_embedCtxRowOps B hB_pos d l₀ r₀ n hdr₀ u₀ v₀ hu₀ hv₀ c,
          fp_decodeWd_embedCtxRowOps B hB_pos d l₀ (r₀ + r) (n + r) hdr' u₀ (v₀ ++ v) hu₀ hv₀v c,
          fp_wordGen_append]
        simp only [mul_assoc]
      rw [hgen_eq]
      exact Submodule.subset_span ⟨_, ⟨row', hrow', rfl⟩, rfl⟩
    · simp [hdn] at hrow_d
  exact hle hmem

private lemma fp_weightedHomogPart_mul_word_left {K : Type*} [Field K] (ws : List ℕ)
    (l d₀ n : ℕ) {k : ℕ} (u : List (Fin k)) (hu : weightSum ws (u.map Fin.val) = l)
    (y : FreeAlgebra K (Fin k))
    (hy : ∀ w : List (Fin k), coeff w y ≠ 0 → weightSum ws (w.map Fin.val) = d₀) :
    fp_weightedHomogPart ws n (fp_wordGen K k (u.map Fin.val) * y) =
      if l + d₀ = n then fp_wordGen K k (u.map Fin.val) * y else 0 := by
  have hhom : ∀ w : List (Fin k), coeff w (fp_wordGen K k (u.map Fin.val) * y) ≠ 0 →
      weightSum ws (w.map Fin.val) = l + d₀ := by
    intro w hw
    rw [coeff_mul] at hw
    obtain ⟨i, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have h1 := left_ne_zero_of_mul hterm
    have h2 := right_ne_zero_of_mul hterm
    rw [fp_coeff_fp_wordGen_map K] at h1
    by_cases htake : w.take i = u
    · have hdy := hy (w.drop i) h2
      have hsplit : w.map Fin.val = (w.take i).map Fin.val ++ (w.drop i).map Fin.val := by
        rw [← List.map_append, List.take_append_drop]
      rw [hsplit, fp_weightSum_append, htake, hu, hdy]
    · simp [htake] at h1
  rw [fp_weightedHomogPart_of_homog ws (l + d₀) _ hhom n]
  simp [eq_comm]

private lemma fp_weightedHomogPart_mul_word_right {K : Type*} [Field K] (ws : List ℕ)
    (d₀ r n : ℕ) {k : ℕ} (v : List (Fin k)) (hv : weightSum ws (v.map Fin.val) = r)
    (y : FreeAlgebra K (Fin k))
    (hy : ∀ w : List (Fin k), coeff w y ≠ 0 → weightSum ws (w.map Fin.val) = d₀) :
    fp_weightedHomogPart ws n (y * fp_wordGen K k (v.map Fin.val)) =
      if d₀ + r = n then y * fp_wordGen K k (v.map Fin.val) else 0 := by
  have hhom : ∀ w : List (Fin k), coeff w (y * fp_wordGen K k (v.map Fin.val)) ≠ 0 →
      weightSum ws (w.map Fin.val) = d₀ + r := by
    intro w hw
    rw [coeff_mul] at hw
    obtain ⟨i, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have h1 := left_ne_zero_of_mul hterm
    have h2 := right_ne_zero_of_mul hterm
    rw [fp_coeff_fp_wordGen_map K] at h2
    by_cases hdrop : w.drop i = v
    · have hdy := hy (w.take i) h1
      have hsplit : w.map Fin.val = (w.take i).map Fin.val ++ (w.drop i).map Fin.val := by
        rw [← List.map_append, List.take_append_drop]
      rw [hsplit, fp_weightSum_append, hdrop, hv, hdy]
    · simp [hdrop] at h2
  rw [fp_weightedHomogPart_of_homog ws (d₀ + r) _ hhom n]
  simp [eq_comm]

private lemma fp_exists_b_forall_test_of_fp {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w)
    (hB_vars : ∀ q ∈ B, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m)
    (hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2)
    (R : Subalgebra K (FreeAlgebra K (Fin m)))
    (f : FreeAlgebra K (Fin B.length) →ₐ[K] R)
    (hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j.1].1)
    (hf_surj : Function.Surjective f)
    (hFP : IsFinitelyPresentedAlg K R) :
    ∃ b : ℕ, ∀ n : ℕ, fpTestFromBOps (effectiveFieldOps K) m B b n = true := by
  classical
  rw [fp_iff_ker_fg_of_surjective f hf_surj] at hFP
  rcases hFP with ⟨H, hH⟩
  let ws := B.map Prod.snd
  let degOf : FreeAlgebra K (Fin B.length) → ℕ := fun h =>
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin B.length) h).coeff.support).sup
      (fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val))
  let b := H.sup degOf
  refine ⟨b, fun n => ?_⟩
  dsimp only [fpTestFromBOps]
  rw [List.all_eq_true]
  intro v hv
  let Wn := wordsOfWeight ws n
  have hmem_span_ctx : fp_decodeWd B n (listToVec Wn.length v) ∈ fp_contextSubmodule m B b n := by
    have hv_ker : fp_decodeWd B n (listToVec Wn.length v) ∈ TwoSidedIdeal.ker f.toRingHom := by
      refine (fp_decodeWd_mem_ker_iff m B hB_pos hB_vars hB_homog R f hf_iota n _).mpr ?_
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    rw [hH] at hv_ker
    have hP : ∀ x : FreeAlgebra K (Fin B.length), x ∈ TwoSidedIdeal.span (H : Set _) →
        ∀ d' : ℕ, fp_weightedHomogPart ws d' x ∈ fp_contextSubmodule m B b d' := by
      intro x hx
      induction hx using TwoSidedIdeal.span_induction with
      | mem h hh =>
        intro d'
        have hker_h : h ∈ TwoSidedIdeal.ker f.toRingHom := by
          rw [hH]; exact TwoSidedIdeal.subset_span hh
        have hker_part : fp_weightedHomogPart ws d' h ∈ TwoSidedIdeal.ker f.toRingHom := by
          rw [TwoSidedIdeal.mem_ker] at hker_h ⊢
          change f h = 0 at hker_h
          change f (fp_weightedHomogPart ws d' h) = 0
          apply Subtype.ext
          rw [← fp_homogPart_f_eq m B hB_homog R f hf_iota d' h, hker_h, Subalgebra.coe_zero,
            homogPart_zero]
        by_cases hdb : d' ≤ b
        · obtain ⟨c, hc_eq⟩ := fp_homog_eq_decodeWd B hB_pos d' (fp_weightedHomogPart ws d' h)
            (fp_weightedHomogPart_homog ws d' h)
          rw [← hc_eq] at hker_part ⊢
          have hc_span := (fp_decodeWd_mem_ker_iff m B hB_pos hB_vars hB_homog R f hf_iota d' c).mp
            hker_part
          have hsub : Submodule.span K (fp_decodeWd B d' '' (listToVec (wordsOfWeight ws d').length ''
              {c0 | c0 ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d')
                (evalWordMatGensOps (effectiveFieldOps K) m B d')})) ≤
              fp_contextSubmodule m B b d' := by
            dsimp only [fp_contextSubmodule]
            rw [Submodule.span_le]
            rintro _ ⟨_, ⟨c0, hc0, rfl⟩, rfl⟩
            have h0_mem : ([] : List ℕ) ∈ wordsOfWeight ws 0 :=
              (wordsOfWeight_mem_iff ws hB_pos 0 []).mpr ⟨by simp, rfl⟩
            let row := embedCtxRowOps (effectiveFieldOps K) (wordsOfWeight ws d')
              (wordsOfWeight ws d') [] [] c0
            have hrow : row ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b d' := by
              dsimp only [fpContextRowsFromBOps]
              rw [List.mem_flatMap]
              refine ⟨d', List.mem_range.mpr (Nat.lt_succ_of_le hdb), ?_⟩
              simp only [le_refl, ↓reduceIte]
              dsimp only [fpContextRowsAtDegOps]
              simp only [List.mem_flatMap, List.mem_map]
              refine ⟨0, List.mem_range.mpr (by omega), [], h0_mem, [], ?_, c0, hc0, rfl⟩
              have hsub0 : d' - d' - 0 = 0 := by omega
              rw [hsub0]; exact h0_mem
            have hdec : fp_decodeWd B d' (listToVec (wordsOfWeight ws d').length row) =
                fp_decodeWd B d' (listToVec (wordsOfWeight ws d').length c0) := by
              rw [fp_decodeWd_embedCtxRowOps B hB_pos d' 0 0 d' (by omega) [] [] h0_mem h0_mem c0,
                fp_wordGen_nil, one_mul, mul_one]
            rw [← hdec]
            exact Submodule.subset_span ⟨_, ⟨row, hrow, rfl⟩, rfl⟩
          apply hsub
          let lin : (Fin (wordsOfWeight ws d').length → K) →ₗ[K] FreeAlgebra K (Fin B.length) :=
            ⟨⟨fp_decodeWd B d', fp_decodeWd_add B d'⟩, fp_decodeWd_smul B d'⟩
          have hc_mem := Submodule.mem_map_of_mem (f := lin) hc_span
          rw [Submodule.map_span] at hc_mem
          have heq_img : (lin '' (listToVec (wordsOfWeight ws d').length ''
              {c0 | c0 ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d')
                (evalWordMatGensOps (effectiveFieldOps K) m B d')})) =
              (fp_decodeWd B d' '' (listToVec (wordsOfWeight ws d').length ''
                {c0 | c0 ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d')
                  (evalWordMatGensOps (effectiveFieldOps K) m B d')})) := rfl
          rw [heq_img] at hc_mem
          exact hc_mem
        · have hb_le : degOf h ≤ b := Finset.le_sup (f := degOf) hh
          have hzero : fp_weightedHomogPart ws d' h = 0 := by
            apply fp_coeff_ext; intro w
            rw [fp_coeff_weightedHomogPart]
            have hz : coeff w (0 : FreeAlgebra K (Fin B.length)) = 0 := by simp [coeff]
            rw [hz]
            by_cases hw : weightSum ws (w.map Fin.val) = d'
            · simp only [hw, ↓reduceIte]
              by_contra hnz
              have hmem : FreeMonoid.ofList w ∈
                  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin B.length) h).coeff.support :=
                Finsupp.mem_support_iff.mpr hnz
              have hle : weightSum ws (w.map Fin.val) ≤ degOf h :=
                Finset.le_sup (f := fun u => weightSum ws ((FreeMonoid.toList u).map Fin.val)) hmem
              omega
            · simp [hw]
          rw [hzero]
          exact Submodule.zero_mem _
      | zero =>
        intro d'
        rw [fp_weightedHomogPart_zero]
        exact Submodule.zero_mem _
      | add x y _ _ ihx ihy =>
        intro d'
        rw [fp_weightedHomogPart_add]
        exact Submodule.add_mem _ (ihx d') (ihy d')
      | neg x _ ihx =>
        intro d'
        rw [fp_weightedHomogPart_neg]
        exact Submodule.neg_mem _ (ihx d')
      | left_absorb a x _ ihx =>
        intro d'
        have ha_eq := fp_freeAlg_eq_sum a
        nth_rw 1 [ha_eq]
        rw [Finset.sum_mul]
        have hpart : ∀ s : Finset (FreeMonoid (Fin B.length)),
            fp_weightedHomogPart ws d' (∑ u ∈ s,
              ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin B.length) a).coeff u •
                fp_wordGen K B.length ((FreeMonoid.toList u).map Fin.val)) * x) =
            ∑ u ∈ s, fp_weightedHomogPart ws d'
              (((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin B.length) a).coeff u •
                fp_wordGen K B.length ((FreeMonoid.toList u).map Fin.val)) * x) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [fp_weightedHomogPart_zero]
          | @insert u s hnot ihs =>
            rw [Finset.sum_insert hnot, fp_weightedHomogPart_add, ihs, Finset.sum_insert hnot]
        rw [hpart]
        refine Submodule.sum_mem _ fun u _ => ?_
        rw [smul_mul_assoc, fp_weightedHomogPart_smul]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨N, hsum, _⟩ := fp_sum_weightedHomogPart ws x
        nth_rw 1 [← hsum]
        rw [Finset.mul_sum]
        have hpart2 : ∀ s : Finset ℕ,
            fp_weightedHomogPart ws d' (∑ k ∈ s,
              fp_wordGen K B.length ((FreeMonoid.toList u).map Fin.val) * fp_weightedHomogPart ws k x) =
            ∑ k ∈ s, fp_weightedHomogPart ws d'
              (fp_wordGen K B.length ((FreeMonoid.toList u).map Fin.val) * fp_weightedHomogPart ws k x) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [fp_weightedHomogPart_zero]
          | @insert k s hnot ihs =>
            rw [Finset.sum_insert hnot, fp_weightedHomogPart_add, ihs, Finset.sum_insert hnot]
        rw [hpart2]
        refine Submodule.sum_mem _ fun k _ => ?_
        set l := weightSum ws ((FreeMonoid.toList u).map Fin.val)
        rw [fp_weightedHomogPart_mul_word_left ws l k d' (FreeMonoid.toList u) rfl _
          (fp_weightedHomogPart_homog ws k x)]
        by_cases hlk : l + k = d'
        · simp only [hlk, ↓reduceIte]
          subst hlk
          have hu_mem : (FreeMonoid.toList u).map Fin.val ∈ wordsOfWeight ws l :=
            (wordsOfWeight_mem_iff ws hB_pos l _).mpr ⟨fun i hi => by
              simp only [List.mem_map] at hi
              rcases hi with ⟨a0, _, rfl⟩
              rw [List.length_map]
              exact a0.isLt, rfl⟩
          exact fp_contextSubmodule_mul_left m B hB_pos b l k _ hu_mem (ihx k)
        · simp only [hlk, ↓reduceIte]
          exact Submodule.zero_mem _
      | right_absorb a x _ ihx =>
        intro d'
        have ha_eq := fp_freeAlg_eq_sum a
        nth_rw 1 [ha_eq]
        rw [Finset.mul_sum]
        have hpart : ∀ s : Finset (FreeMonoid (Fin B.length)),
            fp_weightedHomogPart ws d' (∑ u ∈ s,
              x * ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin B.length) a).coeff u •
                fp_wordGen K B.length ((FreeMonoid.toList u).map Fin.val))) =
            ∑ u ∈ s, fp_weightedHomogPart ws d'
              (x * ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := Fin B.length) a).coeff u •
                fp_wordGen K B.length ((FreeMonoid.toList u).map Fin.val))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [fp_weightedHomogPart_zero]
          | @insert u s hnot ihs =>
            rw [Finset.sum_insert hnot, fp_weightedHomogPart_add, ihs, Finset.sum_insert hnot]
        rw [hpart]
        refine Submodule.sum_mem _ fun u _ => ?_
        rw [mul_smul_comm, fp_weightedHomogPart_smul]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨N, hsum, _⟩ := fp_sum_weightedHomogPart ws x
        nth_rw 1 [← hsum]
        rw [Finset.sum_mul]
        have hpart2 : ∀ s : Finset ℕ,
            fp_weightedHomogPart ws d' (∑ k ∈ s,
              fp_weightedHomogPart ws k x * fp_wordGen K B.length ((FreeMonoid.toList u).map Fin.val)) =
            ∑ k ∈ s, fp_weightedHomogPart ws d'
              (fp_weightedHomogPart ws k x * fp_wordGen K B.length ((FreeMonoid.toList u).map Fin.val)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [fp_weightedHomogPart_zero]
          | @insert k s hnot ihs =>
            rw [Finset.sum_insert hnot, fp_weightedHomogPart_add, ihs, Finset.sum_insert hnot]
        rw [hpart2]
        refine Submodule.sum_mem _ fun k _ => ?_
        set r := weightSum ws ((FreeMonoid.toList u).map Fin.val)
        rw [fp_weightedHomogPart_mul_word_right ws k r d' (FreeMonoid.toList u) rfl _
          (fp_weightedHomogPart_homog ws k x)]
        by_cases hkr : k + r = d'
        · simp only [hkr, ↓reduceIte]
          subst hkr
          have hu_mem : (FreeMonoid.toList u).map Fin.val ∈ wordsOfWeight ws r :=
            (wordsOfWeight_mem_iff ws hB_pos r _).mpr ⟨fun i hi => by
              simp only [List.mem_map] at hi
              rcases hi with ⟨a0, _, rfl⟩
              rw [List.length_map]
              exact a0.isLt, rfl⟩
          exact fp_contextSubmodule_mul_right m B hB_pos b k r _ hu_mem (ihx k)
        · simp only [hkr, ↓reduceIte]
          exact Submodule.zero_mem _
    have hpart_self : fp_weightedHomogPart ws n (fp_decodeWd B n (listToVec Wn.length v)) =
        fp_decodeWd B n (listToVec Wn.length v) := by
      rw [fp_weightedHomogPart_of_homog ws n _ (fp_decodeWd_homog B hB_pos n _)]
      simp
    rw [← hpart_self]
    exact hP _ hv_ker n
  have hvec_mem : listToVec Wn.length v ∈ Submodule.span K (listToVec Wn.length ''
      {row | row ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b n}) := by
    let lin : (Fin Wn.length → K) →ₗ[K] FreeAlgebra K (Fin B.length) :=
      ⟨⟨fp_decodeWd B n, fp_decodeWd_add B n⟩, fp_decodeWd_smul B n⟩
    have hmem_map : lin (listToVec Wn.length v) ∈
        Submodule.map lin (Submodule.span K (listToVec Wn.length ''
          {row | row ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b n})) := by
      rw [Submodule.map_span]
      exact hmem_span_ctx
    rcases Submodule.mem_map.mp hmem_map with ⟨c', hc', heq⟩
    have hinj := fp_decodeWd_injective B hB_pos n heq
    rwa [← hinj]
  rw [inSpanOps_map (effectiveFieldOpsHom K)]
  have hid : (fpContextRowsFromBOps (effectiveFieldOps K) m B b n).map (List.map (id : K → K)) =
      fpContextRowsFromBOps (effectiveFieldOps K) m B b n := by simp
  have hidv : v.map (id : K → K) = v := by simp
  rw [hid, hidv, gaussReduce_mem_span_iff]
  exact hvec_mem

private lemma fp_fp_of_exists_b_forall_test {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (B : List (RawPoly ℕ K × ℕ))
    (hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w)
    (hB_vars : ∀ q ∈ B, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m)
    (hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2)
    (R : Subalgebra K (FreeAlgebra K (Fin m)))
    (f : FreeAlgebra K (Fin B.length) →ₐ[K] R)
    (hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j.1].1)
    (hf_surj : Function.Surjective f)
    (hb : ∃ b : ℕ, ∀ n : ℕ, fpTestFromBOps (effectiveFieldOps K) m B b n = true) :
    IsFinitelyPresentedAlg K R := by
  classical
  rcases hb with ⟨b, htest⟩
  let ws := B.map Prod.snd
  let H_list : List (FreeAlgebra K (Fin B.length)) :=
    (List.range (b + 1)).flatMap fun d =>
      (leftNullspaceBasisOps (effectiveFieldOps K) (m ^ d)
        (evalWordMatGensOps (effectiveFieldOps K) m B d)).map fun v =>
          fp_decodeWd B d (listToVec (wordsOfWeight ws d).length v)
  let H : Finset (FreeAlgebra K (Fin B.length)) := H_list.toFinset
  rw [fp_iff_ker_fg_of_surjective f hf_surj]
  refine ⟨H, le_antisymm ?_ ?_⟩
  · intro p hp
    obtain ⟨N, hsum, _⟩ := fp_sum_weightedHomogPart ws p
    rw [← hsum]
    have hsum_mem : ∀ s : Finset ℕ,
        (∀ n ∈ s, fp_weightedHomogPart ws n p ∈ TwoSidedIdeal.span (H : Set _)) →
        (∑ n ∈ s, fp_weightedHomogPart ws n p) ∈ TwoSidedIdeal.span (H : Set _) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert n s hnot ihs =>
        intro hs
        rw [Finset.sum_insert hnot]
        exact TwoSidedIdeal.add_mem _ (hs n (Finset.mem_insert_self _ _))
          (ihs fun k hk => hs k (Finset.mem_insert_of_mem hk))
    refine hsum_mem (Finset.range (N + 1)) fun n _ => ?_
    have hker_n : fp_weightedHomogPart ws n p ∈ TwoSidedIdeal.ker f.toRingHom := by
      rw [TwoSidedIdeal.mem_ker] at hp ⊢
      change f p = 0 at hp
      change f (fp_weightedHomogPart ws n p) = 0
      apply Subtype.ext
      rw [← fp_homogPart_f_eq m B hB_homog R f hf_iota n p, hp, Subalgebra.coe_zero,
        homogPart_zero]
    obtain ⟨c, hc_eq⟩ := fp_homog_eq_decodeWd B hB_pos n (fp_weightedHomogPart ws n p)
      (fp_weightedHomogPart_homog ws n p)
    rw [← hc_eq] at hker_n ⊢
    have hc_span := (fp_decodeWd_mem_ker_iff m B hB_pos hB_vars hB_homog R f hf_iota n c).mp hker_n
    let Wn := wordsOfWeight ws n
    have hspan_ctx : Submodule.span K (listToVec Wn.length ''
        {v | v ∈ leftNullspaceBasisOps (effectiveFieldOps K) (m ^ n)
          (evalWordMatGensOps (effectiveFieldOps K) m B n)}) ≤
        Submodule.span K (listToVec Wn.length ''
          {row | row ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b n}) := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      have htn := htest n
      dsimp only [fpTestFromBOps] at htn
      rw [List.all_eq_true] at htn
      have hinv := htn v hv
      rw [inSpanOps_map (effectiveFieldOpsHom K)] at hinv
      have hid : (fpContextRowsFromBOps (effectiveFieldOps K) m B b n).map (List.map (id : K → K)) =
          fpContextRowsFromBOps (effectiveFieldOps K) m B b n := by simp
      have hidv : v.map (id : K → K) = v := by simp
      rw [hid, hidv, gaussReduce_mem_span_iff] at hinv
      exact hinv
    have hc_ctx := hspan_ctx hc_span
    let lin : (Fin Wn.length → K) →ₗ[K] FreeAlgebra K (Fin B.length) :=
      ⟨⟨fp_decodeWd B n, fp_decodeWd_add B n⟩, fp_decodeWd_smul B n⟩
    have hmem_ctx : lin c ∈ fp_contextSubmodule m B b n := by
      have h1 := Submodule.mem_map_of_mem (f := lin) hc_ctx
      rwa [Submodule.map_span] at h1
    have hctx_le : ∀ x ∈ fp_contextSubmodule m B b n, x ∈ TwoSidedIdeal.span (H : Set _) := by
      have hspan_ideal : ∀ S : Set (FreeAlgebra K (Fin B.length)),
          (∀ y ∈ S, y ∈ TwoSidedIdeal.span (H : Set _)) →
          ∀ x ∈ Submodule.span K S, x ∈ TwoSidedIdeal.span (H : Set _) := by
        intro S hS x hx
        induction hx using Submodule.span_induction with
        | mem y hy => exact hS y hy
        | zero => exact TwoSidedIdeal.zero_mem _
        | add y z _ _ ihy ihz => exact TwoSidedIdeal.add_mem _ ihy ihz
        | smul a y _ ihy =>
          rw [Algebra.smul_def]
          exact TwoSidedIdeal.mul_mem_left _ _ _ ihy
      refine hspan_ideal _ ?_
      rintro _ ⟨_, ⟨row, hrow, rfl⟩, rfl⟩
      change row ∈ fpContextRowsFromBOps (effectiveFieldOps K) m B b n at hrow
      dsimp only [fpContextRowsFromBOps] at hrow
      rw [List.mem_flatMap] at hrow
      rcases hrow with ⟨d, hd_mem, hrow_d⟩
      rw [List.mem_range] at hd_mem
      by_cases hdn : d ≤ n
      · simp only [hdn, ↓reduceIte] at hrow_d
        dsimp only [fpContextRowsAtDegOps] at hrow_d
        simp only [List.mem_flatMap, List.mem_map] at hrow_d
        rcases hrow_d with ⟨l, hl, u, hu, v, hv, c0, hc0, rfl⟩
        rw [List.mem_range] at hl
        have hdr : l + d + (n - d - l) = n := by omega
        rw [fp_decodeWd_embedCtxRowOps B hB_pos d l (n - d - l) n hdr u v hu hv c0]
        have hmem_H : fp_decodeWd B d (listToVec (wordsOfWeight ws d).length c0) ∈ H := by
          dsimp only [H]
          rw [List.mem_toFinset]
          dsimp only [H_list]
          rw [List.mem_flatMap]
          refine ⟨d, List.mem_range.mpr hd_mem, List.mem_map.mpr ⟨c0, hc0, rfl⟩⟩
        exact TwoSidedIdeal.mul_mem_right _ _ _
          (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hmem_H))
      · simp [hdn] at hrow_d
    exact hctx_le _ hmem_ctx
  · rw [TwoSidedIdeal.span_le]
    intro r hr
    change r ∈ H at hr
    dsimp only [H] at hr
    rw [List.mem_toFinset] at hr
    dsimp only [H_list] at hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨d, _, v, hv, rfl⟩
    exact (fp_decodeWd_mem_ker_iff m B hB_pos hB_vars hB_homog R f hf_iota d _).mpr
      (Submodule.subset_span ⟨v, hv, rfl⟩)

theorem isFinitelyPresentedAlg_iff_exists_forall_fpTestOps {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hY_homog : ∀ g ∈ Y, IsSyntacticHomog g)
    (hY_vars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    IsFinitelyPresentedAlg K (Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})) ↔
      ∃ b : ℕ, ∀ n : ℕ, fpTestOps (effectiveFieldOps K) m Y b n = true := by
  let B := selectMinBasisOps (effectiveFieldOps K) m Y
  let R := Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})
  let f : FreeAlgebra K (Fin B.length) →ₐ[K] R :=
    FreeAlgebra.lift K fun j =>
      ⟨evalRawPolyFin m B[j].1, by
        change evalRawPolyFin m B[j].1 ∈ Algebra.adjoin K (evalRawPolyFin m '' {g | g ∈ Y})
        rw [← adjoin_selectMinBasisOps_eq m Y hY_homog hY_vars]
        exact Algebra.subset_adjoin ⟨B[j], List.getElem_mem j.isLt, rfl⟩⟩
  obtain ⟨hf_surj, _, _⟩ := linearIndependent_aug_mod_sq_selectMinBasisOps m Y hY_homog hY_vars
  have hB_prop : ∀ q ∈ B, q ∈ normHomogGensOps (effectiveFieldOps K) m Y :=
    mem_selectMinBasisOps_sub m Y
  have hB_pos : ∀ w ∈ B.map Prod.snd, 1 ≤ w := by
    intro w hw
    simp only [List.mem_map] at hw
    rcases hw with ⟨q, hq, rfl⟩
    exact (normHomogGensOps_prop m Y hY_homog hY_vars (hB_prop q hq)).2.2.2.1
  have hB_vars : ∀ q ∈ B, ∀ t ∈ q.1, ∀ x ∈ t.1, x < m := fun q hq =>
    (normHomogGensOps_prop m Y hY_homog hY_vars (hB_prop q hq)).2.2.1
  have hB_homog : ∀ q ∈ B, ∀ w : List (Fin m), coeff w (evalRawPolyFin m q.1) ≠ 0 → w.length = q.2 :=
    fun q hq => (normHomogGensOps_prop m Y hY_homog hY_vars (hB_prop q hq)).2.2.2.2.2
  have hf_iota : ∀ j : Fin B.length, (f (FreeAlgebra.ι K j)).1 = evalRawPolyFin m B[j.1].1 := by
    intro j; simp [f]
  constructor
  · intro hFP
    exact fp_exists_b_forall_test_of_fp m B hB_pos hB_vars hB_homog R f hf_iota hf_surj hFP
  · intro hb
    exact fp_fp_of_exists_b_forall_test m B hB_pos hB_vars hB_homog R f hf_iota hf_surj hb

theorem fp_varAlph_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : HomogVarAlphInput K → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogVarAlphInput K × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ x : HomogVarAlphInput K, FPVarAlphHomogPred K x ↔ ∃ b : ℕ, ∀ n : ℕ, R x b n := by
  refine ⟨fun x b n => fpTestOps (effectiveFieldOps K) x.1.1 x.1.2 b n = true, ?_, ?_⟩
  · have hval : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun x : HomogVarAlphInput K => x.1)
        (0, []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.1))
    have htest := (computable_fpTestOps (compFieldOpsEffective K)).comp
      (Computable.pair
        (Computable.pair (Computable.const ()) (Computable.pair
          (Computable.comp Computable.fst hval)
          (Computable.comp Computable.snd hval)))
        (Computable.snd : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro x
    have hhom : ∀ g ∈ x.1.2, IsSyntacticHomog g := fun g hg => (x.2 g hg).1
    have hvars : ∀ g ∈ x.1.2, ∀ t ∈ g, ∀ v ∈ t.1, v < x.1.1 := fun g hg => (x.2 g hg).2
    exact isFinitelyPresentedAlg_iff_exists_forall_fpTestOps x.1.1 x.1.2 hhom hvars

theorem fp_quadBinom_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : QuadBinomInput → ℕ → ℕ → Prop,
      ComputablePred (fun p : QuadBinomInput × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ x : QuadBinomInput,
          IsFinitelyPresentedAlg K (adjoinQuadBinom K x) ↔ ∃ b : ℕ, ∀ n : ℕ, R x b n := by
  refine ⟨fun x b n =>
      fpTestOps (effectiveFieldOps K) x.1.1 (x.1.2.map (mapRawPoly (Int.cast : ℤ → K))) b n = true,
    ?_, ?_⟩
  · have hval : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun x : QuadBinomInput => x.1)
        (0, []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.1))
    have hmap_poly : Computable (fun g : RawPoly ℕ ℤ => mapRawPoly (Int.cast : ℤ → K) g) := by
      have hm := computable_list_map
        (fun q : RawPoly ℕ ℤ × (List ℕ × ℤ) => (q.2.1, (q.2.2 : K)))
        (Computable.id : Computable (fun g : RawPoly ℕ ℤ => g))
        (Computable.pair
          (Computable.comp Computable.fst Computable.snd)
          ((EffectiveField.computable_intCast K).comp (Computable.comp Computable.snd Computable.snd)))
      exact hm.of_eq fun g => by simp [mapRawPoly]
    have hY := computable_list_map
      (fun q : (QuadBinomInput × ℕ × ℕ) × RawPoly ℕ ℤ => mapRawPoly (Int.cast : ℤ → K) q.2)
      (Computable.comp Computable.snd hval)
      (hmap_poly.comp Computable.snd)
    have htest := (computable_fpTestOps (compFieldOpsEffective K)).comp
      (Computable.pair
        (Computable.pair (Computable.const ()) (Computable.pair
          (Computable.comp Computable.fst hval) hY))
        (Computable.snd : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro x
    have hhom : ∀ g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K)), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_of_isLetterOrQuadBinom (x.2 g₀ hg₀))
    have hvars : ∀ g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K)),
        ∀ t ∈ g, ∀ v ∈ t.1, v < x.1.1 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact mapRawPoly_vars_lt _ (vars_lt_of_isLetterOrQuadBinom (x.2 g₀ hg₀))
    have hadj : adjoinQuadBinom K x =
        Algebra.adjoin K (evalRawPolyFin x.1.1 ''
          {g | g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K))}) := by
      dsimp only [adjoinQuadBinom]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨mapRawPoly (Int.cast : ℤ → K) g, ⟨g, hg, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, hg, rfl⟩
    rw [hadj]
    exact isFinitelyPresentedAlg_iff_exists_forall_fpTestOps x.1.1 _ hhom hvars

theorem fp_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : HomogTwoLetterInput K → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogTwoLetterInput K × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ Y : HomogTwoLetterInput K, FPTwoLetterHomogPred K Y ↔ ∃ b : ℕ, ∀ n : ℕ, R Y b n := by
  refine ⟨fun Y b n => fpTestOps (effectiveFieldOps K) 2 (Y.1.map (toNatRawPoly 2)) b n = true, ?_, ?_⟩
  · have hval : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun Y : HomogTwoLetterInput K => Y.1)
        [] fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.1))
    have hY := computable_list_map
      (fun q : (HomogTwoLetterInput K × ℕ × ℕ) × RawPoly (Fin 2) K => toNatRawPoly 2 q.2)
      hval ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_fpTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.pair (Computable.const ()) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro Y
    have hhom : ∀ g ∈ Y.1.map (toNatRawPoly 2), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_toNatRawPoly (Y.2 g₀ hg₀)
    have hvars : ∀ g ∈ Y.1.map (toNatRawPoly 2), ∀ t ∈ g, ∀ x ∈ t.1, x < 2 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact toNatRawPoly_vars_lt 2 g₀
    have hadj : adjoinRawPolyList Y.1 =
        Algebra.adjoin K (evalRawPolyFin 2 '' {g | g ∈ Y.1.map (toNatRawPoly 2)}) := by
      dsimp only [adjoinRawPolyList]
      congr 1
      ext z
      simp [evalRawPolyFin_toNatRawPoly]
    dsimp only [FPTwoLetterHomogPred]
    rw [hadj]
    exact isFinitelyPresentedAlg_iff_exists_forall_fpTestOps 2 (Y.1.map (toNatRawPoly 2)) hhom hvars

theorem fp_bounded_deg_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] (d : ℕ) :
    ∃ R : HomogBoundedDegInput K d → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogBoundedDegInput K d × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ Y : HomogBoundedDegInput K d,
          FPBoundedDegHomogPred K d Y ↔ ∃ b : ℕ, ∀ n : ℕ, R Y b n := by
  refine ⟨fun Y b n => fpTestOps (effectiveFieldOps K) 2 (Y.1.map (toNatRawPoly 2)) b n = true, ?_, ?_⟩
  · have hval : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun Y : HomogBoundedDegInput K d => Y.1)
        [] fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.1))
    have hY := computable_list_map
      (fun q : (HomogBoundedDegInput K d × ℕ × ℕ) × RawPoly (Fin 2) K => toNatRawPoly 2 q.2)
      hval ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_fpTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.pair (Computable.const ()) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro Y
    have hhom : ∀ g ∈ Y.1.map (toNatRawPoly 2), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_toNatRawPoly (Y.2 g₀ hg₀).1
    have hvars : ∀ g ∈ Y.1.map (toNatRawPoly 2), ∀ t ∈ g, ∀ x ∈ t.1, x < 2 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact toNatRawPoly_vars_lt 2 g₀
    have hadj : adjoinRawPolyList Y.1 =
        Algebra.adjoin K (evalRawPolyFin 2 '' {g | g ∈ Y.1.map (toNatRawPoly 2)}) := by
      dsimp only [adjoinRawPolyList]
      congr 1
      ext z
      simp [evalRawPolyFin_toNatRawPoly]
    dsimp only [FPBoundedDegHomogPred]
    rw [hadj]
    exact isFinitelyPresentedAlg_iff_exists_forall_fpTestOps 2 (Y.1.map (toNatRawPoly 2)) hhom hvars

theorem fp_uniform_finExt_homog_isSigma02 (p d : ℕ) [Fact p.Prime] :
    ∃ R : HomogBoundedFinExtInput p d → ℕ → ℕ → Prop,
      ComputablePred (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => R q.1 q.2.1 q.2.2) ∧
        ∀ x : HomogBoundedFinExtInput p d,
          FPFinExtHomogBoundedDegPred p d x ↔ ∃ b : ℕ, ∀ n : ℕ, R x b n := by
  refine ⟨fun x b n => ValidFinExtPoly x.1.1 ∧
      fpTestOps (finExtFieldOps p x.1.1) 2 (x.1.2.map (toNatRawPoly 2)) b n = true, ?_, ?_⟩
  · have hval : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1.1) :=
      (primrec_subtype_enc_val (fun x : HomogBoundedFinExtInput p d => x.1)
        ([], []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1))
    have hY0 : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1.1.2) :=
      Computable.comp Computable.snd hval
    have hY := computable_list_map
      (fun q : (HomogBoundedFinExtInput p d × ℕ × ℕ) × RawPoly (Fin 2) (List (ZMod p)) =>
        toNatRawPoly 2 q.2)
      hY0 ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_fpTestOps (compFieldOpsFinExt p)).comp
      (Computable.pair
        (Computable.pair (Computable.comp Computable.fst hval) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.2)))
    exact computablePred_and
      (computablePred_comp' (computablePred_validFinExtPoly p) (Computable.comp Computable.fst hval))
      (computablePred_of_bool htest fun _ => Iff.rfl)
  · intro x
    constructor
    · rintro ⟨hv, hfp⟩
      have : Fact (Irreducible (listToPoly x.1.1)) := ⟨hv.2.2⟩
      have hφ := finExtFieldOpsHom p hv
      let φ : List (ZMod p) → AdjoinRoot (listToPoly x.1.1) :=
        fun cs => AdjoinRoot.mk (listToPoly x.1.1) (listToPoly cs)
      have hhom : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ), IsSyntacticHomog g := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_toNatRawPoly (x.2 g₀ hg₀).1)
      have hvars : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ),
          ∀ t ∈ g, ∀ z ∈ t.1, z < 2 := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact mapRawPoly_vars_lt _ (toNatRawPoly_vars_lt 2 g₀)
      have hadj : adjoinFinExt (listToPoly x.1.1) x.1.2 =
          Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
            (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)}) := by
        dsimp only [adjoinFinExt]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨mapRawPoly φ (toNatRawPoly 2 a), ⟨toNatRawPoly 2 a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
      rw [hadj] at hfp
      obtain ⟨b, hb⟩ := (isFinitelyPresentedAlg_iff_exists_forall_fpTestOps 2
        ((x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)) hhom hvars).mp hfp
      refine ⟨b, fun n => ⟨hv, ?_⟩⟩
      rw [fpTestOps_map hφ 2 (x.1.2.map (toNatRawPoly 2)) b n]
      exact hb n
    · rintro ⟨b, hb⟩
      have hv : ValidFinExtPoly x.1.1 := (hb 0).1
      have : Fact (Irreducible (listToPoly x.1.1)) := ⟨hv.2.2⟩
      have hφ := finExtFieldOpsHom p hv
      let φ : List (ZMod p) → AdjoinRoot (listToPoly x.1.1) :=
        fun cs => AdjoinRoot.mk (listToPoly x.1.1) (listToPoly cs)
      have hhom : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ), IsSyntacticHomog g := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_toNatRawPoly (x.2 g₀ hg₀).1)
      have hvars : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ),
          ∀ t ∈ g, ∀ z ∈ t.1, z < 2 := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact mapRawPoly_vars_lt _ (toNatRawPoly_vars_lt 2 g₀)
      have hadj : adjoinFinExt (listToPoly x.1.1) x.1.2 =
          Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
            (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)}) := by
        dsimp only [adjoinFinExt]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨mapRawPoly φ (toNatRawPoly 2 a), ⟨toNatRawPoly 2 a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
      refine ⟨hv, ?_⟩
      rw [hadj]
      refine (isFinitelyPresentedAlg_iff_exists_forall_fpTestOps 2
        ((x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)) hhom hvars).mpr ⟨b, fun n => ?_⟩
      rw [← fpTestOps_map hφ 2 (x.1.2.map (toNatRawPoly 2)) b n]
      exact (hb n).2

end FPSigma02Semantics

end HomogFPSigma02

/-! ## Section 9: Rational & Algebraic Hilbert Series $\Sigma^0_2$ Upper Bounds -/

section HomogHilbertSigma02

section HilbertHelpers

private lemma list_foldl_add_eq {β : Type*} [AddCommMonoid β] (l : List β) (init : β) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]

private lemma list_range_map_sum {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).foldl (· + ·) 0 = ∑ i ∈ Finset.range n, f i := by
  rw [list_foldl_add_eq, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private def addFoldStep {α : Type*} (s : α × ℚ × ℚ) : ℚ := s.2.1 + s.2.2

private lemma computable_addFoldStep {α : Type*} [Primcodable α] :
    Computable (addFoldStep (α := α)) :=
  (Computable₂.comp (EffectiveField.computable_add (K := ℚ))
    (Computable.comp Computable.fst Computable.snd)
    (Computable.comp Computable.snd Computable.snd)).of_eq fun _ => rfl

private lemma computable_rat_eq_bool {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) :
    Computable (fun x => decide (f x = g x)) :=
  (Computable₂.comp Primrec.eq.decide.to_comp
    (Computable.encode.comp hf) (Computable.encode.comp hg)).of_eq fun x => by
    simp [Encodable.encode_inj]

end HilbertHelpers

section RatHilbertEngine

def homogRatTerm {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F)
    (csQ : List ℚ) (n k : ℕ) : ℚ :=
  csQ.getD k 0 * (compHilbertCoeffOps ops m Y (n - k) : ℚ)

def homogRatLHS {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F)
    (csQ : List ℚ) (n : ℕ) : ℚ :=
  ((List.range (n + 1)).map fun k => homogRatTerm ops m Y csQ n k).foldl (· + ·) 0

def decRatPair (a : ℕ) : List ℚ × List ℚ :=
  (@Encodable.decode (List ℚ × List ℚ) Primcodable.toEncodable a).getD ([], [])

private lemma computable_decRatPair : Computable decRatPair :=
  Computable.option_getD Computable.decode (Computable.const (([], []) : List ℚ × List ℚ))

def homogRatTestOps {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F)
    (a n : ℕ) : Bool :=
  let pq := decRatPair a
  decide (pq.2.getD 0 0 ≠ 0) && decide (homogRatLHS ops m Y pq.2 n = pq.1.getD n 0)

lemma homogRatTestOps_map {F K : Type*} [Field K] [DecidableEq K]
    {ops : FieldOps F} {φ : F → K} (hφ : FieldOpsHom ops φ)
    (m : ℕ) (Y : RawPolyList ℕ F) (a n : ℕ) :
    homogRatTestOps ops m Y a n =
      homogRatTestOps (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) a n := by
  have hlhs : ∀ csQ, homogRatLHS ops m Y csQ n =
      homogRatLHS (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) csQ n := by
    intro csQ
    dsimp only [homogRatLHS]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [homogRatTerm, compHilbertCoeffOps_map hφ]
  dsimp only [homogRatTestOps]
  rw [hlhs]

private def homogRatTermPair {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) (p : ((α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ) × ℕ) : ℚ :=
  homogRatTerm (cf.ops p.1.1.1) p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2

private lemma computable_homogRatTermPair {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) : Computable (homogRatTermPair cf) := by
  have ha : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ) × ℕ => p.1.1.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.fst Computable.fst)
  have hm : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ) × ℕ => p.1.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.fst Computable.fst))
  have hY : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ) × ℕ => p.1.1.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.fst Computable.fst))
  have hcsQ : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ) × ℕ => p.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst)
  have hn : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ) × ℕ => p.1.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)
  have hk : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ) × ℕ => p.2) :=
    Computable.snd
  have hq := computable_list_getD hcsQ hk (Computable.const (0 : ℚ))
  have hsub := Computable₂.comp Primrec.nat_sub.to_comp hn hk
  have hcoeff := (computable_compHilbertCoeffOps cf).comp
    (Computable.pair ha (Computable.pair hm (Computable.pair hY hsub)))
  have hcast := (EffectiveField.computable_natCast ℚ).comp hcoeff
  exact (Computable₂.comp (EffectiveField.computable_mul (K := ℚ)) hq hcast).of_eq fun _ => rfl

private lemma computable_homogRatLHS {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ =>
      homogRatLHS (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  have hn : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hmap := computable_list_map _
    (computable_list_range.comp (Primrec.succ.to_comp.comp hn))
    (computable_homogRatTermPair cf)
  have hfold := computable_list_foldl _ hmap (Computable.const (0 : ℚ))
    (computable_addFoldStep (α := (α × ℕ × RawPolyList ℕ F) × List ℚ × ℕ))
  exact hfold.of_eq fun _ => rfl

lemma computable_homogRatTestOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) =>
      homogRatTestOps (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  have ha_enc : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hpq : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => decRatPair t.2.1) :=
    computable_decRatPair.comp ha_enc
  have hcsP : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => (decRatPair t.2.1).1) :=
    Computable.comp Computable.fst hpq
  have hcsQ : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => (decRatPair t.2.1).2) :=
    Computable.comp Computable.snd hpq
  have hn : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hq0 := computable_list_getD hcsQ (Computable.const 0) (Computable.const (0 : ℚ))
  have hQ0_ne : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) =>
      decide ((decRatPair t.2.1).2.getD 0 0 ≠ 0)) :=
    (Primrec.not.to_comp.comp (computable_rat_eq_bool hq0 (Computable.const (0 : ℚ)))).of_eq
      fun _ => by simp
  have hfirst : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.1) :=
    Computable.fst
  have hlhs := (computable_homogRatLHS cf).comp
    (Computable.pair hfirst (Computable.pair hcsQ hn))
  have hrhs := computable_list_getD hcsP hn (Computable.const (0 : ℚ))
  have heq := computable_rat_eq_bool hlhs hrhs
  exact (Computable₂.comp Primrec.and.to_comp hQ0_ne heq).of_eq fun _ => rfl

lemma isRationalSeries_iff_exists_forall_homogRatTestOps {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    IsRationalSeries
        (hilbertSeries (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y }))) ↔
      ∃ a : ℕ, ∀ n : ℕ, homogRatTestOps (effectiveFieldOps K) m Y a n = true := by
  let R := Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y })
  let H := hilbertSeries R
  have hcoeffH : ∀ k, (compHilbertCoeffOps (effectiveFieldOps K) m Y k : ℚ) = H.coeff k := by
    intro k
    rw [compHilbertCoeffOps_eq_hilbertCoeff m Y hHom hVars k, coeff_hilbertSeries]
  constructor
  · rintro ⟨P, Q, hQ0, hQF⟩
    let csP : List ℚ := (List.range (P.natDegree + 1)).map P.coeff
    let csQ : List ℚ := (List.range (Q.natDegree + 1)).map Q.coeff
    have hP_eq : listToPoly csP = P := listToPoly_eq_of_coeffs_finExt P
    have hQ_eq : listToPoly csQ = Q := listToPoly_eq_of_coeffs_finExt Q
    let a := @Encodable.encode (List ℚ × List ℚ) Primcodable.toEncodable (csP, csQ)
    have hdec : decRatPair a = (csP, csQ) := by
      simp only [decRatPair, a, @Encodable.encodek _ Primcodable.toEncodable, Option.getD_some]
    refine ⟨a, fun n => ?_⟩
    simp only [homogRatTestOps, hdec, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [← coeff_listToPoly_finExt csQ 0, hQ_eq]
      exact hQ0
    · dsimp only [homogRatLHS, homogRatTerm]
      rw [list_range_map_sum]
      have hsum : (∑ k ∈ Finset.range (n + 1),
          csQ.getD k 0 * (compHilbertCoeffOps (effectiveFieldOps K) m Y (n - k) : ℚ)) =
          ((Q : PowerSeries ℚ) * H).coeff n := by
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (Q : PowerSeries ℚ).coeff i * H.coeff j) n]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← coeff_listToPoly_finExt csQ k, hQ_eq, Polynomial.coeff_coe, hcoeffH (n - k)]
      rw [hsum, hQF, Polynomial.coeff_coe, ← hP_eq, coeff_listToPoly_finExt]
  · rintro ⟨a, ha⟩
    let pq := decRatPair a
    refine ⟨listToPoly pq.1, listToPoly pq.2, ?_, ?_⟩
    · have h0 := ha 0
      simp only [homogRatTestOps, Bool.and_eq_true, decide_eq_true_eq] at h0
      rw [coeff_listToPoly_finExt]
      exact h0.1
    · apply PowerSeries.ext
      intro n
      have hn := ha n
      simp only [homogRatTestOps, Bool.and_eq_true, decide_eq_true_eq, homogRatLHS, homogRatTerm,
        list_range_map_sum] at hn
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (listToPoly pq.2 : PowerSeries ℚ).coeff i *
            (hilbertSeries (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y }))).coeff j) n,
        Polynomial.coeff_coe, coeff_listToPoly_finExt, ← hn.2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_coe, coeff_listToPoly_finExt, hcoeffH (n - k)]

end RatHilbertEngine

section AlgHilbertEngine

def homogPolyListNeZeroBool (csA : List (List ℚ)) : Bool :=
  !(csA.all fun cs => cs.all fun q => decide (q = 0))

private lemma homogPolyListNeZeroBool_eq_true_iff (csA : List (List ℚ)) :
    homogPolyListNeZeroBool csA = true ↔ listToPoly (csA.map listToPoly) ≠ 0 := by
  have hinner : ∀ cs : List ℚ,
      (cs.all fun q => decide (q = 0)) = true ↔ listToPoly cs = 0 := by
    intro cs
    rw [List.all_eq_true]
    constructor
    · intro h
      ext i
      rw [coeff_listToPoly_finExt, Polynomial.coeff_zero]
      by_cases hi : i < cs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact of_decide_eq_true (h cs[i] (List.getElem_mem hi))
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none]
    · intro h q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      have h0 : (listToPoly cs).coeff i = 0 := by rw [h, Polynomial.coeff_zero]
      rw [coeff_listToPoly_finExt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some] at h0
      exact decide_eq_true h0
  simp only [homogPolyListNeZeroBool, Bool.not_eq_true', ne_eq]
  rw [Bool.eq_false_iff, not_iff_not, List.all_eq_true]
  constructor
  · intro h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    rw [coeff_listToPoly_finExt, Polynomial.coeff_zero, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    by_cases hk : k < csA.length
    · rw [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
      exact (hinner csA[k]).mp (h csA[k] (List.getElem_mem hk))
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.map_none, Option.getD_none]
  · intro h cs hcs
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcs
    have h0 : (listToPoly (csA.map listToPoly)).coeff k = 0 := by rw [h, Polynomial.coeff_zero]
    rw [coeff_listToPoly_finExt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some] at h0
    exact (hinner csA[k]).mpr h0

private def homogListAllZeroBool (cs : List ℚ) : Bool :=
  cs.all fun q => decide (q = 0)

private lemma computable_homogListAllZeroBool : Computable homogListAllZeroBool := by
  have hitem : Computable (fun p : List ℚ × ℚ => decide (p.2 = 0)) :=
    computable_rat_eq_bool Computable.snd (Computable.const (0 : ℚ))
  exact (computable_list_all _ Computable.id hitem).of_eq fun _ => rfl

private lemma computable_homogPolyListNeZeroBool : Computable homogPolyListNeZeroBool := by
  have hall := computable_list_all _ Computable.id
    (computable_homogListAllZeroBool.comp Computable.snd)
  exact (Primrec.not.to_comp.comp hall).of_eq fun _ => rfl

def homogCoeffsList {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F)
    (N : ℕ) : List ℚ :=
  (List.range (N + 1)).map fun j => (compHilbertCoeffOps ops m Y j : ℚ)

private lemma computable_homogCoeffsList {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × RawPolyList ℕ F) × ℕ =>
      homogCoeffsList (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2) := by
  have hitem : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × ℕ) × ℕ =>
      (compHilbertCoeffOps (cf.ops p.1.1.1) p.1.1.2.1 p.1.1.2.2 p.2 : ℚ)) := by
    have ha : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × ℕ) × ℕ => p.1.1.1) :=
      Computable.comp Computable.fst (Computable.comp Computable.fst Computable.fst)
    have hm : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × ℕ) × ℕ => p.1.1.2.1) :=
      Computable.comp Computable.fst (Computable.comp Computable.snd (Computable.comp Computable.fst Computable.fst))
    have hY : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × ℕ) × ℕ => p.1.1.2.2) :=
      Computable.comp Computable.snd (Computable.comp Computable.snd (Computable.comp Computable.fst Computable.fst))
    have hj : Computable (fun p : ((α × ℕ × RawPolyList ℕ F) × ℕ) × ℕ => p.2) :=
      Computable.snd
    have hcoeff := (computable_compHilbertCoeffOps cf).comp
      (Computable.pair ha (Computable.pair hm (Computable.pair hY hj)))
    exact (EffectiveField.computable_natCast ℚ).comp hcoeff
  have ht2 : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × ℕ => t.2) := Computable.snd
  have hrng := computable_list_range.comp (Primrec.succ.to_comp.comp ht2)
  exact (computable_list_map _ hrng hitem).of_eq fun _ => rfl

def homogPowInit (N : ℕ) : List ℚ :=
  (List.range (N + 1)).map fun j => if j = 0 then 1 else 0

private lemma computable_homogPowInit : Computable homogPowInit := by
  have hj : Computable (fun p : ℕ × ℕ => p.2) := Computable.snd
  have hitem : Computable (fun p : ℕ × ℕ => cond (decide (p.2 = 0)) (1 : ℚ) 0) :=
    Computable.cond
      (Computable₂.comp Primrec.eq.decide.to_comp hj (Computable.const 0))
      (Computable.const (1 : ℚ))
      (Computable.const (0 : ℚ))
  have hrng := computable_list_range.comp Primrec.succ.to_comp
  refine (computable_list_map _ hrng hitem).of_eq fun N => ?_
  dsimp only [homogPowInit]
  congr 1
  ext j
  by_cases h : j = 0 <;> simp [h]

private def homogPowInnerTerm (p : ((List ℚ × List ℚ) × ℕ) × ℕ) : ℚ :=
  p.1.1.2.getD p.2 0 * p.1.1.1.getD (p.1.2 - p.2) 0

private lemma computable_homogPowInnerTerm : Computable homogPowInnerTerm := by
  have hpow : Computable (fun p : ((List ℚ × List ℚ) × ℕ) × ℕ => p.1.1.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.fst Computable.fst)
  have hhh : Computable (fun p : ((List ℚ × List ℚ) × ℕ) × ℕ => p.1.1.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.fst Computable.fst)
  have hj : Computable (fun p : ((List ℚ × List ℚ) × ℕ) × ℕ => p.1.2) :=
    Computable.comp Computable.snd Computable.fst
  have hi : Computable (fun p : ((List ℚ × List ℚ) × ℕ) × ℕ => p.2) := Computable.snd
  have h1 := computable_list_getD hpow hi (Computable.const (0 : ℚ))
  have hsub := Computable₂.comp Primrec.nat_sub.to_comp hj hi
  have h2 := computable_list_getD hhh hsub (Computable.const (0 : ℚ))
  exact (Computable₂.comp (EffectiveField.computable_mul (K := ℚ)) h1 h2).of_eq fun _ => rfl

def homogPowStep (N : ℕ) (hh pow : List ℚ) : List ℚ :=
  (List.range (N + 1)).map fun j =>
    ((List.range (j + 1)).map fun i => pow.getD i 0 * hh.getD (j - i) 0).foldl (· + ·) 0

private def homogPowStepCell (q : (List ℚ × List ℚ) × ℕ) : ℚ :=
  ((List.range (q.2 + 1)).map fun i => homogPowInnerTerm (q, i)).foldl (· + ·) 0

private lemma computable_homogPowStepCell : Computable homogPowStepCell := by
  have hq2 : Computable (fun q : (List ℚ × List ℚ) × ℕ => q.2) := Computable.snd
  have hrng := computable_list_range.comp (Primrec.succ.to_comp.comp hq2)
  have hmap := computable_list_map _ hrng computable_homogPowInnerTerm
  exact (computable_list_foldl _ hmap (Computable.const (0 : ℚ))
    (computable_addFoldStep (α := (List ℚ × List ℚ) × ℕ))).of_eq fun _ => rfl

private lemma computable_homogPowStep :
    Computable (fun x : ℕ × List ℚ × List ℚ => homogPowStep x.1 x.2.1 x.2.2) := by
  have hN : Computable (fun x : ℕ × List ℚ × List ℚ => x.1) := Computable.fst
  have hrngN := computable_list_range.comp (Primrec.succ.to_comp.comp hN)
  have hhhpow : Computable (fun p : (ℕ × List ℚ × List ℚ) × ℕ => p.1.2) :=
    Computable.comp Computable.snd Computable.fst
  have hj : Computable (fun p : (ℕ × List ℚ × List ℚ) × ℕ => p.2) := Computable.snd
  have hcell := computable_homogPowStepCell.comp (Computable.pair hhhpow hj)
  exact (computable_list_map _ hrngN hcell).of_eq fun _ => rfl

def homogPowLoop (x : ℕ × List ℚ) (k : ℕ) : List ℚ :=
  Nat.rec (homogPowInit x.1) (fun _ acc => homogPowStep x.1 x.2 acc) k

private lemma computable_homogPowLoop :
    Computable (fun t : (ℕ × List ℚ) × ℕ => homogPowLoop t.1 t.2) := by
  have hk : Computable (fun t : (ℕ × List ℚ) × ℕ => t.2) := Computable.snd
  have ht11 : Computable (fun t : (ℕ × List ℚ) × ℕ => t.1.1) :=
    Computable.comp (Computable.fst : Computable (fun x : ℕ × List ℚ => x.1))
      (Computable.fst : Computable (fun t : (ℕ × List ℚ) × ℕ => t.1))
  have hinit : Computable (fun t : (ℕ × List ℚ) × ℕ => homogPowInit t.1.1) :=
    (Computable.comp computable_homogPowInit ht11).of_eq fun _ => rfl
  have h1 : Computable (fun q : ((ℕ × List ℚ) × ℕ) × (ℕ × List ℚ) => q.1.1.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.fst
      (Computable.fst : Computable (fun q : ((ℕ × List ℚ) × ℕ) × (ℕ × List ℚ) => q.1)))
  have h2 : Computable (fun q : ((ℕ × List ℚ) × ℕ) × (ℕ × List ℚ) => q.1.1.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.fst
      (Computable.fst : Computable (fun q : ((ℕ × List ℚ) × ℕ) × (ℕ × List ℚ) => q.1)))
  have h3 : Computable (fun q : ((ℕ × List ℚ) × ℕ) × (ℕ × List ℚ) => q.2.2) :=
    Computable.comp Computable.snd
      (Computable.snd : Computable (fun q : ((ℕ × List ℚ) × ℕ) × (ℕ × List ℚ) => q.2))
  have hpair : Computable (fun q : ((ℕ × List ℚ) × ℕ) × (ℕ × List ℚ) => (q.1.1.1, q.1.1.2, q.2.2)) :=
    Computable.pair h1 (Computable.pair h2 h3)
  have hstep : Computable (fun q : ((ℕ × List ℚ) × ℕ) × (ℕ × List ℚ) =>
      homogPowStep q.1.1.1 q.1.1.2 q.2.2) :=
    (Computable.comp computable_homogPowStep hpair).of_eq fun _ => rfl
  refine (Computable.nat_rec hk hinit hstep.to₂).of_eq fun ⟨x, k⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    change homogPowStep x.1 x.2 _ = homogPowStep x.1 x.2 _
    rw [ih]

def homogPowCoeffs {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F)
    (k N : ℕ) : List ℚ :=
  homogPowLoop (N, homogCoeffsList ops m Y N) k

private lemma computable_homogPowCoeffs {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) =>
      homogPowCoeffs (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  have hY : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.1) := Computable.fst
  have hk : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hN : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hh := (computable_homogCoeffsList cf).comp (Computable.pair hY hN)
  exact (computable_homogPowLoop.comp (Computable.pair (Computable.pair hN hh) hk)).of_eq
    fun _ => rfl

def homogAlgInnerTerm (p : (List ℚ × List ℚ × ℕ) × ℕ) : ℚ :=
  p.1.1.getD p.2 0 * p.1.2.1.getD (p.1.2.2 - p.2) 0

private lemma computable_homogAlgInnerTerm : Computable homogAlgInnerTerm := by
  have hrow : Computable (fun p : (List ℚ × List ℚ × ℕ) × ℕ => p.1.1) :=
    Computable.comp Computable.fst Computable.fst
  have hpow : Computable (fun p : (List ℚ × List ℚ × ℕ) × ℕ => p.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst)
  have hN : Computable (fun p : (List ℚ × List ℚ × ℕ) × ℕ => p.1.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)
  have hi : Computable (fun p : (List ℚ × List ℚ × ℕ) × ℕ => p.2) := Computable.snd
  have h1 := computable_list_getD hrow hi (Computable.const (0 : ℚ))
  have hsub := Computable₂.comp Primrec.nat_sub.to_comp hN hi
  have h2 := computable_list_getD hpow hsub (Computable.const (0 : ℚ))
  exact (Computable₂.comp (EffectiveField.computable_mul (K := ℚ)) h1 h2).of_eq fun _ => rfl

def homogAlgDot (p : List ℚ × List ℚ × ℕ) : ℚ :=
  ((List.range (p.2.2 + 1)).map fun i => homogAlgInnerTerm (p, i)).foldl (· + ·) 0

private lemma computable_homogAlgDot : Computable homogAlgDot := by
  have hN : Computable (fun p : List ℚ × List ℚ × ℕ => p.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hmap := computable_list_map _
    (computable_list_range.comp (Primrec.succ.to_comp.comp hN))
    computable_homogAlgInnerTerm
  exact (computable_list_foldl _ hmap (Computable.const (0 : ℚ))
    (computable_addFoldStep (α := List ℚ × List ℚ × ℕ))).of_eq fun _ => rfl

private def homogAlgOuterTerm {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F)
    (q : ((α × ℕ × RawPolyList ℕ F) × List (List ℚ) × ℕ) × ℕ) : ℚ :=
  homogAlgDot
    (q.1.2.1.getD q.2 [],
      homogPowCoeffs (cf.ops q.1.1.1) q.1.1.2.1 q.1.1.2.2 q.2 q.1.2.2,
      q.1.2.2)

private lemma computable_homogAlgOuterTerm {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) : Computable (homogAlgOuterTerm cf) := by
  have hY : Computable (fun q : ((α × ℕ × RawPolyList ℕ F) × List (List ℚ) × ℕ) × ℕ => q.1.1) :=
    Computable.comp Computable.fst Computable.fst
  have hcsA : Computable (fun q : ((α × ℕ × RawPolyList ℕ F) × List (List ℚ) × ℕ) × ℕ => q.1.2.1) :=
    Computable.comp Computable.fst (Computable.comp Computable.snd Computable.fst)
  have hN : Computable (fun q : ((α × ℕ × RawPolyList ℕ F) × List (List ℚ) × ℕ) × ℕ => q.1.2.2) :=
    Computable.comp Computable.snd (Computable.comp Computable.snd Computable.fst)
  have hk : Computable (fun q : ((α × ℕ × RawPolyList ℕ F) × List (List ℚ) × ℕ) × ℕ => q.2) :=
    Computable.snd
  have hrow := computable_list_getD hcsA hk (Computable.const ([] : List ℚ))
  have hpow := (computable_homogPowCoeffs cf).comp
    (Computable.pair hY (Computable.pair hk hN))
  exact (computable_homogAlgDot.comp (Computable.pair hrow (Computable.pair hpow hN))).of_eq
    fun _ => rfl

def homogAlgEvalLHS {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F)
    (csA : List (List ℚ)) (N : ℕ) : ℚ :=
  ((List.range csA.length).map fun k =>
    homogAlgDot (csA.getD k [], homogPowCoeffs ops m Y k N, N)).foldl (· + ·) 0

private lemma computable_homogAlgEvalLHS {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × RawPolyList ℕ F) × List (List ℚ) × ℕ =>
      homogAlgEvalLHS (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  have hlen : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × List (List ℚ) × ℕ => t.2.1.length) :=
    Primrec.list_length.to_comp.comp (Computable.comp Computable.fst Computable.snd)
  have hmap := computable_list_map _
    (computable_list_range.comp hlen)
    (computable_homogAlgOuterTerm cf)
  exact (computable_list_foldl _ hmap (Computable.const (0 : ℚ))
    (computable_addFoldStep (α := (α × ℕ × RawPolyList ℕ F) × List (List ℚ) × ℕ))).of_eq
    fun _ => rfl

def decAlgList (a : ℕ) : List (List ℚ) :=
  (@Encodable.decode (List (List ℚ)) Primcodable.toEncodable a).getD []

private lemma computable_decAlgList : Computable decAlgList :=
  Computable.option_getD Computable.decode (Computable.const ([] : List (List ℚ)))

def homogAlgTestOps {F : Type*} (ops : FieldOps F) (m : ℕ) (Y : RawPolyList ℕ F)
    (a N : ℕ) : Bool :=
  let csA := decAlgList a
  homogPolyListNeZeroBool csA && decide (homogAlgEvalLHS ops m Y csA N = 0)

lemma homogAlgTestOps_map {F K : Type*} [Field K] [DecidableEq K]
    {ops : FieldOps F} {φ : F → K} (hφ : FieldOpsHom ops φ)
    (m : ℕ) (Y : RawPolyList ℕ F) (a N : ℕ) :
    homogAlgTestOps ops m Y a N =
      homogAlgTestOps (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) a N := by
  have hpow : ∀ k, homogPowCoeffs ops m Y k N =
      homogPowCoeffs (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) k N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change homogPowStep N (homogCoeffsList ops m Y N) (homogPowCoeffs ops m Y k N) =
        homogPowStep N (homogCoeffsList (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) N)
          (homogPowCoeffs (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) k N)
      rw [ih]
      simp only [homogCoeffsList, compHilbertCoeffOps_map hφ]
  have hlhs : ∀ csA, homogAlgEvalLHS ops m Y csA N =
      homogAlgEvalLHS (effectiveFieldOps K) m (Y.map (mapRawPoly φ)) csA N := by
    intro csA
    dsimp only [homogAlgEvalLHS]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    rw [hpow k]
  dsimp only [homogAlgTestOps]
  rw [hlhs]

lemma computable_homogAlgTestOps {α F : Type*} [Primcodable α] [Primcodable F]
    (cf : CompFieldOps α F) :
    Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) =>
      homogAlgTestOps (cf.ops t.1.1) t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  have ha_enc : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.2.1) :=
    Computable.comp Computable.fst Computable.snd
  have hcsA : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => decAlgList t.2.1) :=
    computable_decAlgList.comp ha_enc
  have hN : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.2.2) :=
    Computable.comp Computable.snd Computable.snd
  have hnz := computable_homogPolyListNeZeroBool.comp hcsA
  have hfirst : Computable (fun t : (α × ℕ × RawPolyList ℕ F) × (ℕ × ℕ) => t.1) :=
    Computable.fst
  have hlhs := (computable_homogAlgEvalLHS cf).comp
    (Computable.pair hfirst (Computable.pair hcsA hN))
  have heq := computable_rat_eq_bool hlhs (Computable.const (0 : ℚ))
  exact (Computable₂.comp Primrec.and.to_comp hnz heq).of_eq fun _ => rfl

private lemma homogPowCoeffs_eq_coeff_pow {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m)
    (k N j : ℕ) (hj : j ≤ N) :
    (homogPowCoeffs (effectiveFieldOps K) m Y k N).getD j 0 =
      ((hilbertSeries (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y }))) ^ k).coeff j := by
  let H := hilbertSeries (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y }))
  have hH_get : ∀ i ≤ N,
      (homogCoeffsList (effectiveFieldOps K) m Y N).getD i 0 = H.coeff i := by
    intro i hi
    have hilt : i < N + 1 := Nat.lt_succ_of_le hi
    simp only [homogCoeffsList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hilt, Option.map_some, Option.getD_some]
    rw [compHilbertCoeffOps_eq_hilbertCoeff m Y hHom hVars i, coeff_hilbertSeries]
  induction k generalizing j with
  | zero =>
    have hjlt : j < N + 1 := Nat.lt_succ_of_le hj
    change (homogPowInit N).getD j 0 = (H ^ 0).coeff j
    simp only [homogPowInit, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hjlt, Option.map_some, Option.getD_some, pow_zero, PowerSeries.coeff_one]
  | succ k ih =>
    have hjlt : j < N + 1 := Nat.lt_succ_of_le hj
    change (homogPowStep N (homogCoeffsList (effectiveFieldOps K) m Y N)
      (homogPowCoeffs (effectiveFieldOps K) m Y k N)).getD j 0 = (H ^ (k + 1)).coeff j
    dsimp only [homogPowStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hjlt, Option.map_some, Option.getD_some]
    rw [list_range_map_sum, pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (H ^ k).coeff a * H.coeff b) j]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ih i (le_trans hi_le hj), hH_get (j - i) (le_trans (Nat.sub_le j i) hj)]

private lemma homogAlgEvalLHS_eq_coeff {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m)
    (csA : List (List ℚ)) (hcs : csA ≠ []) (N : ℕ) :
    homogAlgEvalLHS (effectiveFieldOps K) m Y csA N =
      PowerSeries.coeff N
        (Polynomial.aeval
          (hilbertSeries (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y })))
          ((listToPoly (csA.map listToPoly)).map (Polynomial.coeToPowerSeries.ringHom (R := ℚ)))) := by
  let H := hilbertSeries (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y }))
  let A := listToPoly (csA.map listToPoly)
  have hpos : 0 < csA.length := List.length_pos_of_ne_nil hcs
  have hdeg : A.natDegree < csA.length := by
    have hle : A.natDegree ≤ csA.length - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have hk_ge : csA.length ≤ k := by omega
      rw [coeff_listToPoly_finExt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none hk_ge, Option.map_none, Option.getD_none]
    omega
  rw [aeval_map_coeToPowerSeries, Polynomial.aeval_eq_sum_range' hdeg, map_sum]
  simp only [homogAlgEvalLHS, list_range_map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt : k < csA.length := Finset.mem_range.mp hk
  have hcoeffA : A.coeff k = listToPoly (csA.getD k []) := by
    dsimp only [A]
    rw [coeff_listToPoly_finExt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hklt, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
  change homogAlgDot (csA.getD k [], homogPowCoeffs (effectiveFieldOps K) m Y k N, N) =
    PowerSeries.coeff N (algebraMap (Polynomial ℚ) (PowerSeries ℚ) (A.coeff k) * H ^ k)
  have halg : algebraMap (Polynomial ℚ) (PowerSeries ℚ) (A.coeff k) =
      ((A.coeff k : Polynomial ℚ) : PowerSeries ℚ) := rfl
  rw [halg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((A.coeff k : Polynomial ℚ) : PowerSeries ℚ).coeff i * (H ^ k).coeff j) N]
  dsimp only [homogAlgDot, homogAlgInnerTerm]
  rw [list_range_map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_coe, hcoeffA, coeff_listToPoly_finExt,
    homogPowCoeffs_eq_coeff_pow m Y hHom hVars k N (N - i) (Nat.sub_le N i)]

lemma isAlgebraicSeries_iff_exists_forall_homogAlgTestOps {K : Type*} [Field K] [DecidableEq K]
    (m : ℕ) (Y : RawPolyList ℕ K)
    (hHom : ∀ g ∈ Y, IsSyntacticHomog g)
    (hVars : ∀ g ∈ Y, ∀ t ∈ g, ∀ x ∈ t.1, x < m) :
    IsAlgebraicSeries
        (hilbertSeries (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y }))) ↔
      ∃ a : ℕ, ∀ N : ℕ, homogAlgTestOps (effectiveFieldOps K) m Y a N = true := by
  let H := hilbertSeries (Algebra.adjoin K (evalRawPolyFin (K := K) m '' { g | g ∈ Y }))
  constructor
  · rintro ⟨A, hA0, hAH⟩
    let csA : List (List ℚ) :=
      (List.range (A.natDegree + 1)).map fun k =>
        (List.range ((A.coeff k).natDegree + 1)).map (A.coeff k).coeff
    have hA_eq : listToPoly (csA.map listToPoly) = A := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      rw [coeff_listToPoly_finExt, List.getD_eq_getElem?_getD, List.getElem?_map]
      by_cases hk : k < A.natDegree + 1
      · simp only [csA, List.getElem?_map, List.getElem?_range hk, Option.map_some,
          Option.getD_some, listToPoly_eq_of_coeffs_finExt]
      · have hgt : A.natDegree < k := by omega
        have hnone : csA[k]? = none := by
          rw [List.getElem?_eq_none]
          simp only [csA, List.length_map, List.length_range]
          omega
        rw [hnone, Option.map_none, Option.getD_none, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have hcsA_nz : homogPolyListNeZeroBool csA = true := by
      rw [homogPolyListNeZeroBool_eq_true_iff, hA_eq]
      exact hA0
    have hcsA_ne : csA ≠ [] := by
      intro hempty
      rw [hempty] at hcsA_nz
      simp [homogPolyListNeZeroBool] at hcsA_nz
    let a := @Encodable.encode (List (List ℚ)) Primcodable.toEncodable csA
    have hdec : decAlgList a = csA := by
      simp only [decAlgList, a, @Encodable.encodek _ Primcodable.toEncodable, Option.getD_some]
    refine ⟨a, fun N => ?_⟩
    simp only [homogAlgTestOps, hdec, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hcsA_nz, ?_⟩
    rw [homogAlgEvalLHS_eq_coeff m Y hHom hVars csA hcsA_ne N, hA_eq, hAH, map_zero]
  · rintro ⟨a, ha⟩
    let csA := decAlgList a
    have hnz : homogPolyListNeZeroBool csA = true := by
      have h0 := ha 0
      simp only [homogAlgTestOps, Bool.and_eq_true] at h0
      exact h0.1
    have hcsA_ne : csA ≠ [] := by
      intro hempty
      rw [hempty] at hnz
      simp [homogPolyListNeZeroBool] at hnz
    refine ⟨listToPoly (csA.map listToPoly), (homogPolyListNeZeroBool_eq_true_iff csA).mp hnz, ?_⟩
    apply PowerSeries.ext
    intro N
    have hN := ha N
    simp only [homogAlgTestOps, Bool.and_eq_true, decide_eq_true_eq] at hN
    rw [← homogAlgEvalLHS_eq_coeff m Y hHom hVars csA hcsA_ne N, hN.2, map_zero]

end AlgHilbertEngine

section HilbertSigma02Theorems

theorem ratHilbert_quadBinom_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : QuadBinomInput → ℕ → ℕ → Prop,
      ComputablePred (fun p : QuadBinomInput × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ x : QuadBinomInput,
          RatHilbertQuadBinomPred K x ↔ ∃ a : ℕ, ∀ n : ℕ, R x a n := by
  refine ⟨fun x a n =>
      homogRatTestOps (effectiveFieldOps K) x.1.1
        (x.1.2.map (mapRawPoly (Int.cast : ℤ → K))) a n = true,
    ?_, ?_⟩
  · have hval : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun x : QuadBinomInput => x.1)
        (0, []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.1))
    have hmap_poly : Computable (fun g : RawPoly ℕ ℤ => mapRawPoly (Int.cast : ℤ → K) g) := by
      have hm := computable_list_map
        (fun q : RawPoly ℕ ℤ × (List ℕ × ℤ) => (q.2.1, (q.2.2 : K)))
        (Computable.id : Computable (fun g : RawPoly ℕ ℤ => g))
        (Computable.pair
          (Computable.comp Computable.fst Computable.snd)
          ((EffectiveField.computable_intCast K).comp (Computable.comp Computable.snd Computable.snd)))
      exact hm.of_eq fun g => by simp [mapRawPoly]
    have hY := computable_list_map
      (fun q : (QuadBinomInput × ℕ × ℕ) × RawPoly ℕ ℤ => mapRawPoly (Int.cast : ℤ → K) q.2)
      (Computable.comp Computable.snd hval)
      (hmap_poly.comp Computable.snd)
    have htest := (computable_homogRatTestOps (compFieldOpsEffective K)).comp
      (Computable.pair
        (Computable.pair (Computable.const ()) (Computable.pair
          (Computable.comp Computable.fst hval) hY))
        (Computable.snd : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro x
    have hhom : ∀ g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K)), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_of_isLetterOrQuadBinom (x.2 g₀ hg₀))
    have hvars : ∀ g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K)),
        ∀ t ∈ g, ∀ v ∈ t.1, v < x.1.1 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact mapRawPoly_vars_lt _ (vars_lt_of_isLetterOrQuadBinom (x.2 g₀ hg₀))
    have hadj : adjoinQuadBinom K x =
        Algebra.adjoin K (evalRawPolyFin x.1.1 ''
          {g | g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K))}) := by
      dsimp only [adjoinQuadBinom]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨mapRawPoly (Int.cast : ℤ → K) g, ⟨g, hg, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, hg, rfl⟩
    dsimp only [RatHilbertQuadBinomPred]
    rw [hadj]
    exact isRationalSeries_iff_exists_forall_homogRatTestOps x.1.1 _ hhom hvars

theorem ratHilbert_two_letter_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : HomogTwoLetterInput K → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogTwoLetterInput K × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ Y : HomogTwoLetterInput K,
          RatHilbertTwoLetterHomogPred K Y ↔ ∃ a : ℕ, ∀ n : ℕ, R Y a n := by
  refine ⟨fun Y a n => homogRatTestOps (effectiveFieldOps K) 2 (Y.1.map (toNatRawPoly 2)) a n = true,
    ?_, ?_⟩
  · have hval : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun Y : HomogTwoLetterInput K => Y.1)
        [] fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.1))
    have hY := computable_list_map
      (fun q : (HomogTwoLetterInput K × ℕ × ℕ) × RawPoly (Fin 2) K => toNatRawPoly 2 q.2)
      hval ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_homogRatTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.pair (Computable.const ()) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro Y
    have hhom : ∀ g ∈ Y.1.map (toNatRawPoly 2), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_toNatRawPoly (Y.2 g₀ hg₀)
    have hvars : ∀ g ∈ Y.1.map (toNatRawPoly 2), ∀ t ∈ g, ∀ x ∈ t.1, x < 2 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact toNatRawPoly_vars_lt 2 g₀
    have hadj : adjoinRawPolyList Y.1 =
        Algebra.adjoin K (evalRawPolyFin 2 '' {g | g ∈ Y.1.map (toNatRawPoly 2)}) := by
      dsimp only [adjoinRawPolyList]
      congr 1
      ext z
      simp [evalRawPolyFin_toNatRawPoly]
    dsimp only [RatHilbertTwoLetterHomogPred]
    rw [hadj]
    exact isRationalSeries_iff_exists_forall_homogRatTestOps 2 (Y.1.map (toNatRawPoly 2)) hhom hvars

theorem ratHilbert_bounded_deg_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] (d : ℕ) :
    ∃ R : HomogBoundedDegInput K d → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogBoundedDegInput K d × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ Y : HomogBoundedDegInput K d,
          RatHilbertBoundedDegHomogPred K d Y ↔ ∃ a : ℕ, ∀ n : ℕ, R Y a n := by
  refine ⟨fun Y a n => homogRatTestOps (effectiveFieldOps K) 2 (Y.1.map (toNatRawPoly 2)) a n = true,
    ?_, ?_⟩
  · have hval : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun Y : HomogBoundedDegInput K d => Y.1)
        [] fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.1))
    have hY := computable_list_map
      (fun q : (HomogBoundedDegInput K d × ℕ × ℕ) × RawPoly (Fin 2) K => toNatRawPoly 2 q.2)
      hval ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_homogRatTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.pair (Computable.const ()) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro Y
    have hhom : ∀ g ∈ Y.1.map (toNatRawPoly 2), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_toNatRawPoly (Y.2 g₀ hg₀).1
    have hvars : ∀ g ∈ Y.1.map (toNatRawPoly 2), ∀ t ∈ g, ∀ x ∈ t.1, x < 2 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact toNatRawPoly_vars_lt 2 g₀
    have hadj : adjoinRawPolyList Y.1 =
        Algebra.adjoin K (evalRawPolyFin 2 '' {g | g ∈ Y.1.map (toNatRawPoly 2)}) := by
      dsimp only [adjoinRawPolyList]
      congr 1
      ext z
      simp [evalRawPolyFin_toNatRawPoly]
    dsimp only [RatHilbertBoundedDegHomogPred]
    rw [hadj]
    exact isRationalSeries_iff_exists_forall_homogRatTestOps 2 (Y.1.map (toNatRawPoly 2)) hhom hvars

theorem ratHilbert_uniform_finExt_homog_isSigma02 (p d : ℕ) [Fact p.Prime] :
    ∃ R : HomogBoundedFinExtInput p d → ℕ → ℕ → Prop,
      ComputablePred (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => R q.1 q.2.1 q.2.2) ∧
        ∀ x : HomogBoundedFinExtInput p d,
          RatHilbertFinExtHomogBoundedDegPred p d x ↔ ∃ a : ℕ, ∀ n : ℕ, R x a n := by
  refine ⟨fun x a n => ValidFinExtPoly x.1.1 ∧
      homogRatTestOps (finExtFieldOps p x.1.1) 2 (x.1.2.map (toNatRawPoly 2)) a n = true, ?_, ?_⟩
  · have hval : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1.1) :=
      (primrec_subtype_enc_val (fun x : HomogBoundedFinExtInput p d => x.1)
        ([], []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1))
    have hY0 : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1.1.2) :=
      Computable.comp Computable.snd hval
    have hY := computable_list_map
      (fun q : (HomogBoundedFinExtInput p d × ℕ × ℕ) × RawPoly (Fin 2) (List (ZMod p)) =>
        toNatRawPoly 2 q.2)
      hY0 ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_homogRatTestOps (compFieldOpsFinExt p)).comp
      (Computable.pair
        (Computable.pair (Computable.comp Computable.fst hval) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.2)))
    exact computablePred_and
      (computablePred_comp' (computablePred_validFinExtPoly p) (Computable.comp Computable.fst hval))
      (computablePred_of_bool htest fun _ => Iff.rfl)
  · intro x
    constructor
    · rintro ⟨hv, hrat⟩
      have : Fact (Irreducible (listToPoly x.1.1)) := ⟨hv.2.2⟩
      have hφ := finExtFieldOpsHom p hv
      let φ : List (ZMod p) → AdjoinRoot (listToPoly x.1.1) :=
        fun cs => AdjoinRoot.mk (listToPoly x.1.1) (listToPoly cs)
      have hhom : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ), IsSyntacticHomog g := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_toNatRawPoly (x.2 g₀ hg₀).1)
      have hvars : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ),
          ∀ t ∈ g, ∀ z ∈ t.1, z < 2 := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact mapRawPoly_vars_lt _ (toNatRawPoly_vars_lt 2 g₀)
      have hadj : adjoinFinExt (listToPoly x.1.1) x.1.2 =
          Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
            (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)}) := by
        dsimp only [adjoinFinExt]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨mapRawPoly φ (toNatRawPoly 2 a), ⟨toNatRawPoly 2 a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
      rw [hadj] at hrat
      obtain ⟨a, ha⟩ := (isRationalSeries_iff_exists_forall_homogRatTestOps 2
        ((x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)) hhom hvars).mp hrat
      refine ⟨a, fun n => ⟨hv, ?_⟩⟩
      rw [homogRatTestOps_map hφ 2 (x.1.2.map (toNatRawPoly 2)) a n]
      exact ha n
    · rintro ⟨a, ha⟩
      have hv : ValidFinExtPoly x.1.1 := (ha 0).1
      have : Fact (Irreducible (listToPoly x.1.1)) := ⟨hv.2.2⟩
      have hφ := finExtFieldOpsHom p hv
      let φ : List (ZMod p) → AdjoinRoot (listToPoly x.1.1) :=
        fun cs => AdjoinRoot.mk (listToPoly x.1.1) (listToPoly cs)
      have hhom : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ), IsSyntacticHomog g := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_toNatRawPoly (x.2 g₀ hg₀).1)
      have hvars : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ),
          ∀ t ∈ g, ∀ z ∈ t.1, z < 2 := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact mapRawPoly_vars_lt _ (toNatRawPoly_vars_lt 2 g₀)
      have hadj : adjoinFinExt (listToPoly x.1.1) x.1.2 =
          Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
            (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)}) := by
        dsimp only [adjoinFinExt]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨mapRawPoly φ (toNatRawPoly 2 a), ⟨toNatRawPoly 2 a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
      refine ⟨hv, ?_⟩
      rw [hadj]
      refine (isRationalSeries_iff_exists_forall_homogRatTestOps 2
        ((x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)) hhom hvars).mpr ⟨a, fun n => ?_⟩
      rw [← homogRatTestOps_map hφ 2 (x.1.2.map (toNatRawPoly 2)) a n]
      exact (ha n).2

theorem algHilbert_quadBinom_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : QuadBinomInput → ℕ → ℕ → Prop,
      ComputablePred (fun p : QuadBinomInput × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ x : QuadBinomInput,
          AlgHilbertQuadBinomPred K x ↔ ∃ a : ℕ, ∀ n : ℕ, R x a n := by
  refine ⟨fun x a n =>
      homogAlgTestOps (effectiveFieldOps K) x.1.1
        (x.1.2.map (mapRawPoly (Int.cast : ℤ → K))) a n = true,
    ?_, ?_⟩
  · have hval : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun x : QuadBinomInput => x.1)
        (0, []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.1))
    have hmap_poly : Computable (fun g : RawPoly ℕ ℤ => mapRawPoly (Int.cast : ℤ → K) g) := by
      have hm := computable_list_map
        (fun q : RawPoly ℕ ℤ × (List ℕ × ℤ) => (q.2.1, (q.2.2 : K)))
        (Computable.id : Computable (fun g : RawPoly ℕ ℤ => g))
        (Computable.pair
          (Computable.comp Computable.fst Computable.snd)
          ((EffectiveField.computable_intCast K).comp (Computable.comp Computable.snd Computable.snd)))
      exact hm.of_eq fun g => by simp [mapRawPoly]
    have hY := computable_list_map
      (fun q : (QuadBinomInput × ℕ × ℕ) × RawPoly ℕ ℤ => mapRawPoly (Int.cast : ℤ → K) q.2)
      (Computable.comp Computable.snd hval)
      (hmap_poly.comp Computable.snd)
    have htest := (computable_homogAlgTestOps (compFieldOpsEffective K)).comp
      (Computable.pair
        (Computable.pair (Computable.const ()) (Computable.pair
          (Computable.comp Computable.fst hval) hY))
        (Computable.snd : Computable (fun p : QuadBinomInput × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro x
    have hhom : ∀ g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K)), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_of_isLetterOrQuadBinom (x.2 g₀ hg₀))
    have hvars : ∀ g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K)),
        ∀ t ∈ g, ∀ v ∈ t.1, v < x.1.1 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact mapRawPoly_vars_lt _ (vars_lt_of_isLetterOrQuadBinom (x.2 g₀ hg₀))
    have hadj : adjoinQuadBinom K x =
        Algebra.adjoin K (evalRawPolyFin x.1.1 ''
          {g | g ∈ x.1.2.map (mapRawPoly (Int.cast : ℤ → K))}) := by
      dsimp only [adjoinQuadBinom]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨mapRawPoly (Int.cast : ℤ → K) g, ⟨g, hg, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, hg, rfl⟩
    dsimp only [AlgHilbertQuadBinomPred]
    rw [hadj]
    exact isAlgebraicSeries_iff_exists_forall_homogAlgTestOps x.1.1 _ hhom hvars

theorem algHilbert_two_letter_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : HomogTwoLetterInput K → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogTwoLetterInput K × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ Y : HomogTwoLetterInput K,
          AlgHilbertTwoLetterHomogPred K Y ↔ ∃ a : ℕ, ∀ n : ℕ, R Y a n := by
  refine ⟨fun Y a n => homogAlgTestOps (effectiveFieldOps K) 2 (Y.1.map (toNatRawPoly 2)) a n = true,
    ?_, ?_⟩
  · have hval : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun Y : HomogTwoLetterInput K => Y.1)
        [] fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.1))
    have hY := computable_list_map
      (fun q : (HomogTwoLetterInput K × ℕ × ℕ) × RawPoly (Fin 2) K => toNatRawPoly 2 q.2)
      hval ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_homogAlgTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.pair (Computable.const ()) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun p : HomogTwoLetterInput K × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro Y
    have hhom : ∀ g ∈ Y.1.map (toNatRawPoly 2), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_toNatRawPoly (Y.2 g₀ hg₀)
    have hvars : ∀ g ∈ Y.1.map (toNatRawPoly 2), ∀ t ∈ g, ∀ x ∈ t.1, x < 2 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact toNatRawPoly_vars_lt 2 g₀
    have hadj : adjoinRawPolyList Y.1 =
        Algebra.adjoin K (evalRawPolyFin 2 '' {g | g ∈ Y.1.map (toNatRawPoly 2)}) := by
      dsimp only [adjoinRawPolyList]
      congr 1
      ext z
      simp [evalRawPolyFin_toNatRawPoly]
    dsimp only [AlgHilbertTwoLetterHomogPred]
    rw [hadj]
    exact isAlgebraicSeries_iff_exists_forall_homogAlgTestOps 2 (Y.1.map (toNatRawPoly 2)) hhom hvars

theorem algHilbert_bounded_deg_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] (d : ℕ) :
    ∃ R : HomogBoundedDegInput K d → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogBoundedDegInput K d × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ Y : HomogBoundedDegInput K d,
          AlgHilbertBoundedDegHomogPred K d Y ↔ ∃ a : ℕ, ∀ n : ℕ, R Y a n := by
  refine ⟨fun Y a n => homogAlgTestOps (effectiveFieldOps K) 2 (Y.1.map (toNatRawPoly 2)) a n = true,
    ?_, ?_⟩
  · have hval : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun Y : HomogBoundedDegInput K d => Y.1)
        [] fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.1))
    have hY := computable_list_map
      (fun q : (HomogBoundedDegInput K d × ℕ × ℕ) × RawPoly (Fin 2) K => toNatRawPoly 2 q.2)
      hval ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_homogAlgTestOps (compFieldOpsEffective K)).comp
      (Computable.pair (Computable.pair (Computable.const ()) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun p : HomogBoundedDegInput K d × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro Y
    have hhom : ∀ g ∈ Y.1.map (toNatRawPoly 2), IsSyntacticHomog g := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact isSyntacticHomog_toNatRawPoly (Y.2 g₀ hg₀).1
    have hvars : ∀ g ∈ Y.1.map (toNatRawPoly 2), ∀ t ∈ g, ∀ x ∈ t.1, x < 2 := by
      intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨g₀, hg₀, rfl⟩
      exact toNatRawPoly_vars_lt 2 g₀
    have hadj : adjoinRawPolyList Y.1 =
        Algebra.adjoin K (evalRawPolyFin 2 '' {g | g ∈ Y.1.map (toNatRawPoly 2)}) := by
      dsimp only [adjoinRawPolyList]
      congr 1
      ext z
      simp [evalRawPolyFin_toNatRawPoly]
    dsimp only [AlgHilbertBoundedDegHomogPred]
    rw [hadj]
    exact isAlgebraicSeries_iff_exists_forall_homogAlgTestOps 2 (Y.1.map (toNatRawPoly 2)) hhom hvars

theorem algHilbert_uniform_finExt_homog_isSigma02 (p d : ℕ) [Fact p.Prime] :
    ∃ R : HomogBoundedFinExtInput p d → ℕ → ℕ → Prop,
      ComputablePred (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => R q.1 q.2.1 q.2.2) ∧
        ∀ x : HomogBoundedFinExtInput p d,
          AlgHilbertFinExtHomogBoundedDegPred p d x ↔ ∃ a : ℕ, ∀ n : ℕ, R x a n := by
  refine ⟨fun x a n => ValidFinExtPoly x.1.1 ∧
      homogAlgTestOps (finExtFieldOps p x.1.1) 2 (x.1.2.map (toNatRawPoly 2)) a n = true, ?_, ?_⟩
  · have hval : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1.1) :=
      (primrec_subtype_enc_val (fun x : HomogBoundedFinExtInput p d => x.1)
        ([], []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1))
    have hY0 : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.1.1.2) :=
      Computable.comp Computable.snd hval
    have hY := computable_list_map
      (fun q : (HomogBoundedFinExtInput p d × ℕ × ℕ) × RawPoly (Fin 2) (List (ZMod p)) =>
        toNatRawPoly 2 q.2)
      hY0 ((computable_toNatRawPoly 2).comp Computable.snd)
    have htest := (computable_homogAlgTestOps (compFieldOpsFinExt p)).comp
      (Computable.pair
        (Computable.pair (Computable.comp Computable.fst hval) (Computable.pair (Computable.const 2) hY))
        (Computable.snd : Computable (fun q : HomogBoundedFinExtInput p d × ℕ × ℕ => q.2)))
    exact computablePred_and
      (computablePred_comp' (computablePred_validFinExtPoly p) (Computable.comp Computable.fst hval))
      (computablePred_of_bool htest fun _ => Iff.rfl)
  · intro x
    constructor
    · rintro ⟨hv, halg⟩
      have : Fact (Irreducible (listToPoly x.1.1)) := ⟨hv.2.2⟩
      have hφ := finExtFieldOpsHom p hv
      let φ : List (ZMod p) → AdjoinRoot (listToPoly x.1.1) :=
        fun cs => AdjoinRoot.mk (listToPoly x.1.1) (listToPoly cs)
      have hhom : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ), IsSyntacticHomog g := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_toNatRawPoly (x.2 g₀ hg₀).1)
      have hvars : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ),
          ∀ t ∈ g, ∀ z ∈ t.1, z < 2 := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact mapRawPoly_vars_lt _ (toNatRawPoly_vars_lt 2 g₀)
      have hadj : adjoinFinExt (listToPoly x.1.1) x.1.2 =
          Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
            (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)}) := by
        dsimp only [adjoinFinExt]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨mapRawPoly φ (toNatRawPoly 2 a), ⟨toNatRawPoly 2 a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
      rw [hadj] at halg
      obtain ⟨a, ha⟩ := (isAlgebraicSeries_iff_exists_forall_homogAlgTestOps 2
        ((x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)) hhom hvars).mp halg
      refine ⟨a, fun n => ⟨hv, ?_⟩⟩
      rw [homogAlgTestOps_map hφ 2 (x.1.2.map (toNatRawPoly 2)) a n]
      exact ha n
    · rintro ⟨a, ha⟩
      have hv : ValidFinExtPoly x.1.1 := (ha 0).1
      have : Fact (Irreducible (listToPoly x.1.1)) := ⟨hv.2.2⟩
      have hφ := finExtFieldOpsHom p hv
      let φ : List (ZMod p) → AdjoinRoot (listToPoly x.1.1) :=
        fun cs => AdjoinRoot.mk (listToPoly x.1.1) (listToPoly cs)
      have hhom : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ), IsSyntacticHomog g := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact isSyntacticHomog_mapRawPoly _ (isSyntacticHomog_toNatRawPoly (x.2 g₀ hg₀).1)
      have hvars : ∀ g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ),
          ∀ t ∈ g, ∀ z ∈ t.1, z < 2 := by
        intro g hg
        simp only [List.mem_map] at hg
        rcases hg with ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩
        exact mapRawPoly_vars_lt _ (toNatRawPoly_vars_lt 2 g₀)
      have hadj : adjoinFinExt (listToPoly x.1.1) x.1.2 =
          Algebra.adjoin (AdjoinRoot (listToPoly x.1.1))
            (evalRawPolyFin 2 '' {g | g ∈ (x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)}) := by
        dsimp only [adjoinFinExt]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨mapRawPoly φ (toNatRawPoly 2 a), ⟨toNatRawPoly 2 a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
        · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          rw [← toNatRawPoly_mapCoeff, evalRawPolyFin_toNatRawPoly]
      refine ⟨hv, ?_⟩
      rw [hadj]
      refine (isAlgebraicSeries_iff_exists_forall_homogAlgTestOps 2
        ((x.1.2.map (toNatRawPoly 2)).map (mapRawPoly φ)) hhom hvars).mpr ⟨a, fun n => ?_⟩
      rw [← homogAlgTestOps_map hφ 2 (x.1.2.map (toNatRawPoly 2)) a n]
      exact (ha n).2

theorem ratHilbert_varAlph_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : HomogVarAlphInput K → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogVarAlphInput K × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ x : HomogVarAlphInput K,
          IsRationalSeries (hilbertSeries (adjoinHomogVarAlph x)) ↔
            ∃ a : ℕ, ∀ n : ℕ, R x a n := by
  refine ⟨fun x a n => homogRatTestOps (effectiveFieldOps K) x.1.1 x.1.2 a n = true, ?_, ?_⟩
  · have hval : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun x : HomogVarAlphInput K => x.1)
        (0, []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.1))
    have htest := (computable_homogRatTestOps (compFieldOpsEffective K)).comp
      (Computable.pair
        (Computable.pair (Computable.const ()) (Computable.pair
          (Computable.comp Computable.fst hval)
          (Computable.comp Computable.snd hval)))
        (Computable.snd : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro x
    have hhom : ∀ g ∈ x.1.2, IsSyntacticHomog g := fun g hg => (x.2 g hg).1
    have hvars : ∀ g ∈ x.1.2, ∀ t ∈ g, ∀ v ∈ t.1, v < x.1.1 := fun g hg => (x.2 g hg).2
    exact isRationalSeries_iff_exists_forall_homogRatTestOps x.1.1 x.1.2 hhom hvars

theorem algHilbert_varAlph_homog_isSigma02 (K : Type) [Field K] [DecidableEq K]
    [Primcodable K] [EffectiveField K] :
    ∃ R : HomogVarAlphInput K → ℕ → ℕ → Prop,
      ComputablePred (fun p : HomogVarAlphInput K × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
        ∀ x : HomogVarAlphInput K,
          IsAlgebraicSeries (hilbertSeries (adjoinHomogVarAlph x)) ↔
            ∃ a : ℕ, ∀ n : ℕ, R x a n := by
  refine ⟨fun x a n => homogAlgTestOps (effectiveFieldOps K) x.1.1 x.1.2 a n = true, ?_, ?_⟩
  · have hval : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.1.1) :=
      (primrec_subtype_enc_val (fun x : HomogVarAlphInput K => x.1)
        (0, []) fun _ => rfl).to_comp.comp
        (Computable.fst : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.1))
    have htest := (computable_homogAlgTestOps (compFieldOpsEffective K)).comp
      (Computable.pair
        (Computable.pair (Computable.const ()) (Computable.pair
          (Computable.comp Computable.fst hval)
          (Computable.comp Computable.snd hval)))
        (Computable.snd : Computable (fun p : HomogVarAlphInput K × ℕ × ℕ => p.2)))
    exact computablePred_of_bool htest fun _ => Iff.rfl
  · intro x
    have hhom : ∀ g ∈ x.1.2, IsSyntacticHomog g := fun g hg => (x.2 g hg).1
    have hvars : ∀ g ∈ x.1.2, ∀ t ∈ g, ∀ v ∈ t.1, v < x.1.1 := fun g hg => (x.2 g hg).2
    exact isAlgebraicSeries_iff_exists_forall_homogAlgTestOps x.1.1 x.1.2 hhom hvars

end HilbertSigma02Theorems

end HomogHilbertSigma02

end DecidingAbstractFreenessFull
