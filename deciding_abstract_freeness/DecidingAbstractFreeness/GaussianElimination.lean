module

public import DecidingAbstractFreeness.Computability

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreeness

/-! ### Computable Gaussian Elimination and Span Membership over `[EffectiveField K]` -/

section GaussianElimination

def listToVec {K : Type*} [Zero K] (n : ℕ) (r : List K) : Fin n → K :=
  fun i => r.getD i.1 0

def normRow {K : Type*} [Zero K] (n : ℕ) (r : List K) : List K :=
  (List.range n).map fun i => r.getD i 0

def scaleRow {K : Type*} [Mul K] (c : K) (r : List K) : List K :=
  r.map (c * ·)

def subScaledRow {K : Type*} [Sub K] [Mul K] (r : List K) (c : K) (p : List K) : List K :=
  List.zipWith (fun a b => a - c * b) r p

def splitFirstPivotStep {K : Type*} [Zero K] [DecidableEq K] (col : ℕ) (r : List K)
    (st : List (List K) × Option (List K × List (List K))) :
    List (List K) × Option (List K × List (List K)) :=
  (r :: st.1,
    if r.getD col 0 ≠ 0 then some (r, st.1)
    else st.2.map fun pr => (pr.1, r :: pr.2))

def splitFirstPivot {K : Type*} [Zero K] [DecidableEq K] (col : ℕ) (rows : List (List K)) :
    Option (List K × List (List K)) :=
  (rows.foldr (splitFirstPivotStep col) ([], none)).2

def gaussStep {K : Type*} [Field K] [DecidableEq K] (col : ℕ)
    (st : List (ℕ × List K) × List (List K)) : List (ℕ × List K) × List (List K) :=
  match splitFirstPivot col st.2 with
  | none => st
  | some pr =>
    let p' := scaleRow (pr.1.getD col 0)⁻¹ pr.1
    let pivs' := st.1.map (fun q => (q.1, subScaledRow q.2 (q.2.getD col 0) p')) ++ [(col, p')]
    let rem'' := pr.2.map (fun r => subScaledRow r (r.getD col 0) p')
    (pivs', rem'')

def gaussReduceWithPivots {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (rows : List (List K)) : List (ℕ × List K) :=
  ((List.range n).foldl (fun st col => gaussStep col st) ([], rows.map (normRow n))).1

def gaussReduce {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (rows : List (List K)) : List (List K) :=
  (gaussReduceWithPivots n rows).map Prod.snd

def inSpan {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (rows : List (List K)) (v : List K) : Bool :=
  let pivs := gaussReduceWithPivots n rows
  let v' := pivs.foldl (fun w cp => subScaledRow w (w.getD cp.1 0) cp.2) (normRow n v)
  v'.all fun x => decide (x = 0)

def gaussReduceVec {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (rows : List (Fin n → K)) : List (Fin n → K) :=
  (gaussReduce n (rows.map List.ofFn)).map (listToVec n)

section GaussComputable

variable {K : Type*} [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]

omit [DecidableEq K] [EffectiveField K] in
private lemma computable_normRow :
    Computable₂ (normRow (K := K)) := by
  have h := computable_list_map (fun p : (ℕ × List K) × ℕ => p.1.2.getD p.2 (0 : K))
    (computable_list_range.comp Computable.fst)
    (computable_list_getD (Computable.snd.comp Computable.fst) Computable.snd (Computable.const (0 : K)))
  exact h.to₂.of_eq fun _ => rfl

private lemma computable_scaleRow :
    Computable₂ (scaleRow (K := K)) := by
  have h := computable_list_map (fun p : (K × List K) × K => p.1.1 * p.2)
    Computable.snd
    (EffectiveField.computable_mul.comp (Computable.fst.comp Computable.fst) Computable.snd)
  exact h.to₂.of_eq fun _ => rfl

private lemma computable_subScaledRow :
    Computable (fun p : List K × K × List K => subScaledRow p.1 p.2.1 p.2.2) := by
  have hc : Computable (fun q : (List K × K × List K) × K × K => q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have ha : Computable (fun q : (List K × K × List K) × K × K => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hb : Computable (fun q : (List K × K × List K) × K × K => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hmul : Computable (fun q : (List K × K × List K) × K × K => q.1.2.1 * q.2.2) :=
    EffectiveField.computable_mul.comp hc hb
  have hsub : Computable (fun q : (List K × K × List K) × K × K => q.2.1 - q.1.2.1 * q.2.2) :=
    (EffectiveField.computable_sub K).comp ha hmul
  exact (computable_list_zipWith
    (fun q : (List K × K × List K) × K × K => q.2.1 - q.1.2.1 * q.2.2)
    Computable.fst (Computable.snd.comp Computable.snd) hsub).of_eq fun _ => rfl

omit [EffectiveField K] in
private lemma computable_splitFirstPivotStep :
    Computable (fun p : (ℕ × List (List K)) × List K × (List (List K) × Option (List K × List (List K))) =>
      splitFirstPivotStep (K := K) p.1.1 p.2.1 p.2.2) := by
  have heq := EffectiveField.computable_eq K
  have hget : Computable (fun p : (ℕ × List (List K)) × List K × (List (List K) × Option (List K × List (List K))) =>
      p.2.1.getD p.1.1 (0 : K)) :=
    computable_list_getD (Computable.fst.comp Computable.snd)
      (Computable.fst.comp Computable.fst) (Computable.const (0 : K))
  have h0 := heq.decide.comp (Computable.pair hget (Computable.const (0 : K)))
  have hr : Computable (fun p : (ℕ × List (List K)) × List K × (List (List K) × Option (List K × List (List K))) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hst1 : Computable (fun p : (ℕ × List (List K)) × List K × (List (List K) × Option (List K × List (List K))) => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hst2 : Computable (fun p : (ℕ × List (List K)) × List K × (List (List K) × Option (List K × List (List K))) => p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hmap : Computable (fun p : (ℕ × List (List K)) × List K × (List (List K) × Option (List K × List (List K))) =>
      p.2.2.2.map fun pr => (pr.1, p.2.1 :: pr.2)) :=
    Computable.option_map hst2
      ((Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.list_cons.comp (hr.comp Computable.fst)
          (Computable.snd.comp Computable.snd))).to₂)
  have hres := Computable.pair (Computable.list_cons.comp hr hst1)
    (Computable.cond h0 hmap (Computable.option_some.comp (Computable.pair hr hst1)))
  refine hres.of_eq fun p => ?_
  dsimp only [splitFirstPivotStep]
  by_cases h : p.2.1.getD p.1.1 0 = 0
  · simp
  · simp

omit [EffectiveField K] in
private lemma computable_splitFirstPivot :
    Computable₂ (splitFirstPivot (K := K)) := by
  have hfold := computable_list_foldr
    (fun p : (ℕ × List (List K)) × List K × (List (List K) × Option (List K × List (List K))) =>
      splitFirstPivotStep (K := K) p.1.1 p.2.1 p.2.2)
    Computable.snd (Computable.const ([], none)) computable_splitFirstPivotStep
  exact (Computable.snd.comp hfold).to₂

private def gaussPivotRow {K : Type*} [Field K] (col : ℕ) (p : List K) : List K :=
  scaleRow (p.getD col 0)⁻¹ p

private def gaussPivotElim {K : Type*} [Field K] (col : ℕ) (p' : List K) (q : ℕ × List K) :
    ℕ × List K :=
  (q.1, subScaledRow q.2 (q.2.getD col 0) p')

private def gaussRemElim {K : Type*} [Field K] (col : ℕ) (p' : List K) (r : List K) : List K :=
  subScaledRow r (r.getD col 0) p'

private lemma computable_gaussPivotRow :
    Computable₂ (gaussPivotRow (K := K)) := by
  have hget : Computable (fun p : ℕ × List K => p.2.getD p.1 (0 : K)) :=
    computable_list_getD Computable.snd Computable.fst (Computable.const (0 : K))
  have hinv : Computable (fun p : ℕ × List K => (p.2.getD p.1 (0 : K))⁻¹) :=
    EffectiveField.computable_inv.comp hget
  have h := computable_scaleRow.comp hinv Computable.snd
  exact h.of_eq fun _ => rfl

private lemma computable_gaussPivotElim :
    Computable (fun u : (ℕ × List K) × (ℕ × List K) => gaussPivotElim (K := K) u.1.1 u.1.2 u.2) := by
  have hcol : Computable (fun u : (ℕ × List K) × (ℕ × List K) => u.1.1) :=
    Computable.fst.comp Computable.fst
  have hp' : Computable (fun u : (ℕ × List K) × (ℕ × List K) => u.1.2) :=
    Computable.snd.comp Computable.fst
  have hq1 : Computable (fun u : (ℕ × List K) × (ℕ × List K) => u.2.1) :=
    Computable.fst.comp Computable.snd
  have hq2 : Computable (fun u : (ℕ × List K) × (ℕ × List K) => u.2.2) :=
    Computable.snd.comp Computable.snd
  have hc : Computable (fun u : (ℕ × List K) × (ℕ × List K) => u.2.2.getD u.1.1 (0 : K)) :=
    computable_list_getD hq2 hcol (Computable.const (0 : K))
  have hsub := computable_subScaledRow.comp (Computable.pair hq2 (Computable.pair hc hp'))
  exact (Computable.pair hq1 hsub).of_eq fun _ => rfl

private lemma computable_gaussRemElim :
    Computable (fun u : (ℕ × List K) × List K => gaussRemElim (K := K) u.1.1 u.1.2 u.2) := by
  have hcol : Computable (fun u : (ℕ × List K) × List K => u.1.1) :=
    Computable.fst.comp Computable.fst
  have hp' : Computable (fun u : (ℕ × List K) × List K => u.1.2) :=
    Computable.snd.comp Computable.fst
  have hr : Computable (fun u : (ℕ × List K) × List K => u.2) := Computable.snd
  have hc : Computable (fun u : (ℕ × List K) × List K => u.2.getD u.1.1 (0 : K)) :=
    computable_list_getD hr hcol (Computable.const (0 : K))
  exact (computable_subScaledRow.comp (Computable.pair hr (Computable.pair hc hp'))).of_eq fun _ => rfl

private lemma computable_gaussMapPivs :
    Computable (fun u : (ℕ × List K) × List (ℕ × List K) =>
      u.2.map (gaussPivotElim (K := K) u.1.1 u.1.2)) :=
  (computable_list_map _
    (Computable.snd : Computable (fun u : (ℕ × List K) × List (ℕ × List K) => u.2))
    (computable_gaussPivotElim.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))).of_eq
    fun _ => rfl

private lemma computable_gaussMapRem :
    Computable (fun u : (ℕ × List K) × List (List K) =>
      u.2.map (gaussRemElim (K := K) u.1.1 u.1.2)) :=
  (computable_list_map _
    (Computable.snd : Computable (fun u : (ℕ × List K) × List (List K) => u.2))
    (computable_gaussRemElim.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))).of_eq
    fun _ => rfl

private def gaussStepSome {K : Type*} [Field K] (col : ℕ)
    (st : List (ℕ × List K) × List (List K)) (pr : List K × List (List K)) :
    List (ℕ × List K) × List (List K) :=
  let p' := gaussPivotRow col pr.1
  (st.1.map (gaussPivotElim col p') ++ [(col, p')], pr.2.map (gaussRemElim col p'))

private lemma computable_gaussStepSome :
    Computable₂ (fun t : ℕ × List (ℕ × List K) × List (List K) =>
      fun pr : List K × List (List K) => gaussStepSome (K := K) t.1 t.2 pr) := by
  have hcol : Computable (fun x : (ℕ × List (ℕ × List K) × List (List K)) × (List K × List (List K)) => x.1.1) :=
    Computable.fst.comp Computable.fst
  have hpivs : Computable (fun x : (ℕ × List (ℕ × List K) × List (List K)) × (List K × List (List K)) => x.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hp : Computable (fun x : (ℕ × List (ℕ × List K) × List (List K)) × (List K × List (List K)) => x.2.1) :=
    Computable.fst.comp Computable.snd
  have hrem : Computable (fun x : (ℕ × List (ℕ × List K) × List (List K)) × (List K × List (List K)) => x.2.2) :=
    Computable.snd.comp Computable.snd
  have hp' := computable_gaussPivotRow.comp hcol hp
  have hcp' := Computable.pair hcol hp'
  have hpivs_map := computable_gaussMapPivs.comp (Computable.pair hcp' hpivs)
  have hpivs' := Computable.list_concat.comp hpivs_map hcp'
  have hrem'' := computable_gaussMapRem.comp (Computable.pair hcp' hrem)
  exact (Computable.pair hpivs' hrem'').of_eq fun _ => rfl

private lemma computable_gaussStep :
    Computable₂ (gaussStep (K := K)) := by
  have hsplit : Computable (fun p : ℕ × List (ℕ × List K) × List (List K) =>
      splitFirstPivot (K := K) p.1 p.2.2) :=
    computable_splitFirstPivot.comp Computable.fst (Computable.snd.comp Computable.snd)
  have hcases := Computable.option_casesOn hsplit Computable.snd computable_gaussStepSome
  exact hcases.to₂.of_eq fun p => by
    dsimp only [gaussStep]
    cases splitFirstPivot p.1 p.2.2 with
    | none => rfl
    | some pr => rfl

theorem gaussReduceWithPivots_computable :
    Computable₂ (gaussReduceWithPivots (K := K)) := by
  have hinit : Computable (fun p : ℕ × List (List K) => ([], p.2.map (normRow p.1))) :=
    Computable.pair (Computable.const ([] : List (ℕ × List K)))
      (computable_list_map (fun q : (ℕ × List (List K)) × List K => normRow q.1.1 q.2)
        Computable.snd
        (computable_normRow.comp (Computable.fst.comp Computable.fst) Computable.snd))
  have hfold := computable_list_foldl
    (fun q : (ℕ × List (List K)) × (List (ℕ × List K) × List (List K)) × ℕ =>
      gaussStep q.2.2 q.2.1)
    (computable_list_range.comp Computable.fst) hinit
    (computable_gaussStep.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd))
  exact (Computable.fst.comp hfold).to₂

theorem gaussReduce_computable :
    Computable₂ (gaussReduce (K := K)) := by
  exact (computable_list_map
    (fun q : (ℕ × List (List K)) × (ℕ × List K) => q.2.2)
    gaussReduceWithPivots_computable
    (Computable.snd.comp Computable.snd)).to₂.of_eq fun _ => rfl

private def inSpanStep {K : Type*} [Field K] (w : List K) (cp : ℕ × List K) : List K :=
  subScaledRow w (w.getD cp.1 0) cp.2

private lemma computable_inSpanStep :
    Computable₂ (inSpanStep (K := K)) := by
  have hw : Computable (fun p : List K × (ℕ × List K) => p.1) := Computable.fst
  have hc1 : Computable (fun p : List K × (ℕ × List K) => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hc2 : Computable (fun p : List K × (ℕ × List K) => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hc : Computable (fun p : List K × (ℕ × List K) => p.1.getD p.2.1 (0 : K)) :=
    computable_list_getD hw hc1 (Computable.const (0 : K))
  exact (computable_subScaledRow.comp (Computable.pair hw (Computable.pair hc hc2))).to₂.of_eq
    fun _ => rfl

theorem inSpan_computable :
    Computable (fun t : ℕ × List (List K) × List K => inSpan (K := K) t.1 t.2.1 t.2.2) := by
  have hpivs : Computable (fun t : ℕ × List (List K) × List K =>
      gaussReduceWithPivots (K := K) t.1 t.2.1) :=
    gaussReduceWithPivots_computable.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hinit : Computable (fun t : ℕ × List (List K) × List K => normRow (K := K) t.1 t.2.2) :=
    computable_normRow.comp Computable.fst (Computable.snd.comp Computable.snd)
  have hq21 : Computable (fun q : (ℕ × List (List K) × List K) × List K × (ℕ × List K) => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hq22 : Computable (fun q : (ℕ × List (List K) × List K) × List K × (ℕ × List K) => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hstep : Computable (fun q : (ℕ × List (List K) × List K) × List K × (ℕ × List K) =>
      inSpanStep (K := K) q.2.1 q.2.2) :=
    computable_inSpanStep.comp hq21 hq22
  have hfold := computable_list_foldl
    (fun q : (ℕ × List (List K) × List K) × List K × (ℕ × List K) =>
      inSpanStep (K := K) q.2.1 q.2.2)
    hpivs hinit hstep
  have heq := EffectiveField.computable_eq K
  have hpred := heq.decide.comp (Computable.pair (Computable.snd : Computable (fun q : (ℕ × List (List K) × List K) × K => q.2)) (Computable.const (0 : K)))
  have hall := computable_list_all
    (fun q : (ℕ × List (List K) × List K) × K => decide (q.2 = (0 : K))) hfold hpred
  refine hall.of_eq fun t => ?_
  dsimp only [inSpan]
  congr 1

end GaussComputable

section GaussCorrectness

variable {K : Type*} [Field K]

omit [Field K] in
lemma normRow_length [Zero K] (n : ℕ) (r : List K) : (normRow n r).length = n := by
  simp [normRow]

omit [Field K] in
lemma normRow_getD [Zero K] (n : ℕ) (r : List K) {i : ℕ} (hi : i < n) :
    (normRow n r).getD i 0 = r.getD i 0 := by
  simp [normRow, List.getD_eq_getElem?_getD, hi]

omit [Field K] in
lemma listToVec_normRow [Zero K] (n : ℕ) (r : List K) :
    listToVec n (normRow n r) = listToVec n r := by
  ext i
  exact normRow_getD n r i.isLt

omit [Field K] in
@[simp]
lemma scaleRow_length [Mul K] (c : K) (r : List K) : (scaleRow c r).length = r.length := by
  simp [scaleRow]

omit [Field K] in
lemma scaleRow_getD [Mul K] [Zero K] (c : K) (r : List K) {i : ℕ} (hi : i < r.length) :
    (scaleRow c r).getD i 0 = c * r.getD i 0 := by
  simp [scaleRow, List.getD_eq_getElem?_getD, hi]

lemma listToVec_scaleRow (n : ℕ) (c : K) (r : List K) (hr : r.length = n) :
    listToVec n (scaleRow c r) = c • listToVec n r := by
  ext i
  exact scaleRow_getD c r (hr ▸ i.isLt)

omit [Field K] in
lemma subScaledRow_length [Sub K] [Mul K] {n : ℕ} {c : K} {r p : List K} (hr : r.length = n) (hp : p.length = n) :
    (subScaledRow r c p).length = n := by
  simp [subScaledRow, List.length_zipWith, hr, hp]

omit [Field K] in
lemma subScaledRow_getD [Sub K] [Mul K] [Zero K] {r p : List K} (c : K) {i : ℕ}
    (hir : i < r.length) (hip : i < p.length) :
    (subScaledRow r c p).getD i 0 = r.getD i 0 - c * p.getD i 0 := by
  simp [subScaledRow, List.getD_eq_getElem?_getD, hir, hip]

lemma listToVec_subScaledRow (n : ℕ) (c : K) {r p : List K} (hr : r.length = n) (hp : p.length = n) :
    listToVec n (subScaledRow r c p) = listToVec n r - c • listToVec n p := by
  ext i
  exact subScaledRow_getD c (hr ▸ i.isLt) (hp ▸ i.isLt)

section WithDecidableEq
variable [DecidableEq K]

private lemma splitFirstPivot_aux (col : ℕ) (rows : List (List K)) :
    (rows.foldr (splitFirstPivotStep col) ([], none)).1 = rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldr_cons]
    dsimp only [splitFirstPivotStep]
    rw [ih]

private lemma splitFirstPivot_none {col : ℕ} {rows : List (List K)}
    (h : splitFirstPivot col rows = none) :
    ∀ r ∈ rows, r.getD col 0 = 0 := by
  induction rows with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    dsimp only [splitFirstPivot] at h ⊢
    rw [List.foldr_cons] at h
    dsimp only [splitFirstPivotStep] at h
    rw [splitFirstPivot_aux] at h
    by_cases hr0 : r.getD col 0 = 0
    · rw [ite_eq_right (not_not.mpr hr0)] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hr0
      · refine ih ?_ x hx'
        dsimp only [splitFirstPivot]
        cases hopt : (rs.foldr (splitFirstPivotStep col) ([], none)).2 with
        | none => rfl
        | some v => rw [hopt] at h; simp at h
    · rw [ite_eq_left hr0] at h
      cases h

private lemma splitFirstPivot_some {col : ℕ} {rows : List (List K)}
    {p : List K} {rem' : List (List K)}
    (h : splitFirstPivot col rows = some (p, rem')) :
    p.getD col 0 ≠ 0 ∧ ∀ x, x ∈ p :: rem' ↔ x ∈ rows := by
  induction rows generalizing p rem' with
  | nil => simp [splitFirstPivot] at h
  | cons r rs ih =>
    dsimp only [splitFirstPivot] at h
    rw [List.foldr_cons] at h
    dsimp only [splitFirstPivotStep] at h
    rw [splitFirstPivot_aux] at h
    by_cases hr0 : r.getD col 0 ≠ 0
    · rw [ite_eq_left hr0] at h
      cases h
      exact ⟨hr0, fun _ => Iff.rfl⟩
    · rw [ite_eq_right hr0] at h
      cases hopt : (rs.foldr (splitFirstPivotStep col) ([], none)).2 with
      | none => rw [hopt] at h; simp at h
      | some v =>
        rcases v with ⟨p', rs'⟩
        rw [hopt] at h
        simp only [Option.map_some, Option.some.injEq] at h
        cases h
        obtain ⟨hp0, hmem⟩ := ih hopt
        refine ⟨hp0, fun x => ?_⟩
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | rfl | hx)
          · exact Or.inr ((hmem x).mp List.mem_cons_self)
          · exact Or.inl rfl
          · exact Or.inr ((hmem x).mp (List.mem_cons_of_mem _ hx))
        · rintro (rfl | hx)
          · exact Or.inr (Or.inl rfl)
          · rcases List.mem_cons.mp ((hmem x).mpr hx) with rfl | hx'
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hx')

def IsRREF (n : ℕ) (pivs : List (ℕ × List K)) : Prop :=
  (pivs.map Prod.fst).Pairwise (· < ·) ∧
  ∀ (col : ℕ) (p : List K), (col, p) ∈ pivs →
    col < n ∧ p.length = n ∧ p.getD col 0 = 1 ∧
    (∀ j < col, p.getD j 0 = 0) ∧
    (∀ (col' : ℕ) (p' : List K), (col', p') ∈ pivs → col' ≠ col → p.getD col' 0 = 0)

private def GaussStateInv (n : ℕ) (rows : List (List K)) (k : ℕ)
    (st : List (ℕ × List K) × List (List K)) : Prop :=
  IsRREF n st.1 ∧
  (∀ c p, (c, p) ∈ st.1 → c < k) ∧
  (∀ r ∈ st.2, r.length = n ∧ ∀ j < k, r.getD j 0 = 0) ∧
  Submodule.span K (listToVec n '' (Prod.snd '' { x | x ∈ st.1 } ∪ { r | r ∈ st.2 })) =
    Submodule.span K (listToVec n '' { r | r ∈ rows })

private lemma gaussStep_preserves (n : ℕ) (rows : List (List K)) {k : ℕ} (hk : k < n)
    {st : List (ℕ × List K) × List (List K)} (hinv : GaussStateInv n rows k st) :
    GaussStateInv n rows (k + 1) (gaussStep k st) := by
  rcases hinv with ⟨⟨hpw, hrref⟩, hlt, hrem, hspan⟩
  rcases st with ⟨pivs, rem⟩
  dsimp only [gaussStep]
  cases hsplit : splitFirstPivot k rem with
  | none =>
    refine ⟨⟨hpw, hrref⟩, fun c p hcp => Nat.lt_succ_of_lt (hlt c p hcp), fun r hr => ?_, hspan⟩
    obtain ⟨hlen, hz⟩ := hrem r hr
    refine ⟨hlen, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · exact hz j hjk
    · exact splitFirstPivot_none hsplit r hr
  | some pr =>
    rcases pr with ⟨p, rem'⟩
    obtain ⟨hp_nz, hmem_rem⟩ := splitFirstPivot_some hsplit
    have hp_in_rem : p ∈ rem := (hmem_rem p).mp List.mem_cons_self
    obtain ⟨hp_len, hp_zeros⟩ := hrem p hp_in_rem
    let invc : K := (p.getD k 0)⁻¹
    let p' : List K := scaleRow invc p
    have hp'_len : p'.length = n := by simp [p', hp_len]
    have hp'_getk : p'.getD k 0 = 1 := by
      rw [scaleRow_getD invc p (hp_len ▸ hk)]
      exact inv_mul_cancel₀ hp_nz
    have hp'_zeros : ∀ j < k, p'.getD j 0 = 0 := by
      intro j hj
      rw [scaleRow_getD invc p (hp_len ▸ lt_trans hj hk), hp_zeros j hj, mul_zero]
    let pivs' := pivs.map (fun (c, q) => (c, subScaledRow q (q.getD k 0) p')) ++ [(k, p')]
    let rem'' := rem'.map (fun r => subScaledRow r (r.getD k 0) p')
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have hmap_fst : pivs'.map Prod.fst = pivs.map Prod.fst ++ [k] := by
        simp [pivs', Function.comp_def]
      rw [hmap_fst, List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
      intro c hc _ hk_eq
      rw [List.mem_singleton] at hk_eq
      subst hk_eq
      rcases List.mem_map.mp hc with ⟨⟨c', q'⟩, hmem, rfl⟩
      exact hlt c' q' hmem
    · intro col q hcolq
      rcases List.mem_append.mp hcolq with hleft | hright
      · rcases List.mem_map.mp hleft with ⟨⟨c, q₀⟩, hcq₀, heq⟩
        cases heq
        obtain ⟨hc_lt, hq₀_len, hq₀_1, hq₀_zeros, hq₀_other⟩ := hrref c q₀ hcq₀
        have hc_lt_k : c < k := hlt c q₀ hcq₀
        have hq_len : (subScaledRow q₀ (q₀.getD k 0) p').length = n :=
          subScaledRow_length hq₀_len hp'_len
        have hget_lt : ∀ j < k, (subScaledRow q₀ (q₀.getD k 0) p').getD j 0 = q₀.getD j 0 := by
          intro j hj
          rw [subScaledRow_getD _ (hq₀_len ▸ lt_trans hj hk) (hp'_len ▸ lt_trans hj hk),
            hp'_zeros j hj, mul_zero, sub_zero]
        have hget_k : (subScaledRow q₀ (q₀.getD k 0) p').getD k 0 = 0 := by
          rw [subScaledRow_getD _ (hq₀_len ▸ hk) (hp'_len ▸ hk), hp'_getk, mul_one, sub_self]
        refine ⟨hc_lt, hq_len, ?_, ?_, ?_⟩
        · rw [hget_lt c hc_lt_k]; exact hq₀_1
        · intro j hj; rw [hget_lt j (lt_trans hj hc_lt_k)]; exact hq₀_zeros j hj
        · intro col' q' hcol'q' hne
          rcases List.mem_append.mp hcol'q' with hleft' | hright'
          · rcases List.mem_map.mp hleft' with ⟨⟨c', q₀'⟩, hcq₀', heq'⟩
            cases heq'
            have hc'_lt_k : c' < k := hlt c' q₀' hcq₀'
            rw [hget_lt c' hc'_lt_k]
            exact hq₀_other c' q₀' hcq₀' hne
          · rw [List.mem_singleton] at hright'
            cases hright'
            exact hget_k
      · rw [List.mem_singleton] at hright
        cases hright
        refine ⟨hk, hp'_len, hp'_getk, hp'_zeros, ?_⟩
        intro col' q' hcol'q' hne
        rcases List.mem_append.mp hcol'q' with hleft' | hright'
        · rcases List.mem_map.mp hleft' with ⟨⟨c', q₀'⟩, hcq₀', heq'⟩
          cases heq'
          exact hp'_zeros c' (hlt c' q₀' hcq₀')
        · rw [List.mem_singleton] at hright'
          cases hright'
          exact absurd rfl hne
    · intro c q hcq
      rcases List.mem_append.mp hcq with hleft | hright
      · rcases List.mem_map.mp hleft with ⟨⟨c', q₀⟩, hcq₀, heq⟩
        cases heq
        exact Nat.lt_succ_of_lt (hlt c' q₀ hcq₀)
      · rw [List.mem_singleton] at hright
        cases hright
        exact Nat.lt_succ_self k
    · intro r'' hr''
      rcases List.mem_map.mp hr'' with ⟨r, hr, rfl⟩
      have hr_in_rem : r ∈ rem := (hmem_rem r).mp (List.mem_cons_of_mem p hr)
      obtain ⟨hr_len, hr_zeros⟩ := hrem r hr_in_rem
      refine ⟨subScaledRow_length hr_len hp'_len, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
      · rw [subScaledRow_getD _ (hr_len ▸ lt_trans hjk hk) (hp'_len ▸ lt_trans hjk hk),
          hr_zeros j hjk, hp'_zeros j hjk, mul_zero, sub_zero]
      · rw [subScaledRow_getD _ (hr_len ▸ hk) (hp'_len ▸ hk), hp'_getk, mul_one, sub_self]
    · rw [← hspan]
      have hp'_vec : listToVec n p' = invc • listToVec n p := listToVec_scaleRow n invc p hp_len
      have hp_vec : listToVec n p = (p.getD k 0) • listToVec n p' := by
        rw [hp'_vec, smul_smul, mul_inv_cancel₀ hp_nz, one_smul]
      have hp'_in_old : listToVec n p' ∈
          Submodule.span K (listToVec n '' (Prod.snd '' { x | x ∈ pivs } ∪ { r | r ∈ rem })) := by
        rw [hp'_vec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, Or.inr hp_in_rem, rfl⟩)
      have hp'_in_new : listToVec n p' ∈
          Submodule.span K (listToVec n '' (Prod.snd '' { x | x ∈ pivs' } ∪ { r | r ∈ rem'' })) :=
        Submodule.subset_span ⟨p', Or.inl ⟨(k, p'), by simp [pivs'], rfl⟩, rfl⟩
      change Submodule.span K (listToVec n '' (Prod.snd '' { x | x ∈ pivs' } ∪ { r | r ∈ rem'' })) =
        Submodule.span K (listToVec n '' (Prod.snd '' { x | x ∈ pivs } ∪ { r | r ∈ rem }))
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rcases hv with ⟨⟨c, q⟩, hcq, rfl⟩ | hv_rem''
        · rcases List.mem_append.mp hcq with hleft | hright
          · rcases List.mem_map.mp hleft with ⟨⟨c', q₀⟩, hcq₀, heq⟩
            cases heq
            have hq₀_len := (hrref c q₀ hcq₀).2.1
            rw [listToVec_subScaledRow _ _ hq₀_len hp'_len]
            exact Submodule.sub_mem _
              (Submodule.subset_span ⟨q₀, Or.inl ⟨(c, q₀), hcq₀, rfl⟩, rfl⟩)
              (Submodule.smul_mem _ _ hp'_in_old)
          · rw [List.mem_singleton] at hright
            cases hright
            exact hp'_in_old
        · rcases List.mem_map.mp hv_rem'' with ⟨r, hr, rfl⟩
          have hr_in_rem : r ∈ rem := (hmem_rem r).mp (List.mem_cons_of_mem p hr)
          have hr_len := (hrem r hr_in_rem).1
          rw [listToVec_subScaledRow _ _ hr_len hp'_len]
          exact Submodule.sub_mem _
            (Submodule.subset_span ⟨r, Or.inr hr_in_rem, rfl⟩)
            (Submodule.smul_mem _ _ hp'_in_old)
      · rw [Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rcases hv with ⟨⟨c, q₀⟩, hcq₀, rfl⟩ | hv_rem
        · have hq₀_len := (hrref c q₀ hcq₀).2.1
          have hmem_new : subScaledRow q₀ (q₀.getD k 0) p' ∈
              Prod.snd '' { x | x ∈ pivs' } :=
            ⟨(c, subScaledRow q₀ (q₀.getD k 0) p'),
              List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(c, q₀), hcq₀, rfl⟩)), rfl⟩
          have hsub_in : listToVec n (subScaledRow q₀ (q₀.getD k 0) p') ∈
              Submodule.span K (listToVec n '' (Prod.snd '' { x | x ∈ pivs' } ∪ { r | r ∈ rem'' })) :=
            Submodule.subset_span ⟨_, Or.inl hmem_new, rfl⟩
          rw [listToVec_subScaledRow _ _ hq₀_len hp'_len] at hsub_in
          have heq : listToVec n q₀ =
              (listToVec n q₀ - q₀.getD k 0 • listToVec n p') + q₀.getD k 0 • listToVec n p' := by
            abel
          rw [heq]
          exact Submodule.add_mem _ hsub_in (Submodule.smul_mem _ _ hp'_in_new)
        · rcases List.mem_cons.mp ((hmem_rem v).mpr hv_rem) with rfl | hv_rem'
          · rw [hp_vec]
            exact Submodule.smul_mem _ _ hp'_in_new
          · have hv_len := (hrem v hv_rem).1
            have hmem_new : subScaledRow v (v.getD k 0) p' ∈ rem'' :=
              List.mem_map.mpr ⟨v, hv_rem', rfl⟩
            have hsub_in : listToVec n (subScaledRow v (v.getD k 0) p') ∈
                Submodule.span K (listToVec n '' (Prod.snd '' { x | x ∈ pivs' } ∪ { r | r ∈ rem'' })) :=
              Submodule.subset_span ⟨_, Or.inr hmem_new, rfl⟩
            rw [listToVec_subScaledRow _ _ hv_len hp'_len] at hsub_in
            have heq : listToVec n v =
                (listToVec n v - v.getD k 0 • listToVec n p') + v.getD k 0 • listToVec n p' := by
              abel
            rw [heq]
            exact Submodule.add_mem _ hsub_in (Submodule.smul_mem _ _ hp'_in_new)

private lemma gaussReduceWithPivots_inv (n : ℕ) (rows : List (List K)) :
    ∃ rem : List (List K),
      GaussStateInv n rows n (gaussReduceWithPivots n rows, rem) := by
  have htake : ∀ k ≤ n, GaussStateInv n rows k
      ((List.range k).foldl (fun st col => gaussStep col st) ([], rows.map (normRow n))) := by
    intro k hk
    induction k with
    | zero =>
      rw [List.range_zero, List.foldl_nil]
      refine ⟨⟨List.Pairwise.nil, fun _ _ h => by simp at h⟩, fun _ _ h => by simp at h, ?_, ?_⟩
      · intro r hr
        rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
        exact ⟨normRow_length n r₀, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · simp only [List.not_mem_nil, Set.ofPred_false, Set.image_empty, Set.empty_union]
        congr 1
        ext v
        simp only [Set.mem_image, List.mem_map, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
          exact ⟨r, hr, (listToVec_normRow n r).symm⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨normRow n r, ⟨r, hr, rfl⟩, listToVec_normRow n r⟩
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact gaussStep_preserves n rows hk_lt (ih (Nat.le_of_lt hk_lt))
  have hfinal := htake n le_rfl
  exact ⟨_, hfinal⟩

theorem gaussReduceWithPivots_isRREF (n : ℕ) (rows : List (List K)) :
    IsRREF n (gaussReduceWithPivots n rows) :=
  (gaussReduceWithPivots_inv n rows).choose_spec.1

theorem gaussReduce_span_eq (n : ℕ) (rows : List (List K)) :
    Submodule.span K (listToVec n '' { r | r ∈ gaussReduce n rows }) =
      Submodule.span K (listToVec n '' { r | r ∈ rows }) := by
  obtain ⟨rem, _, _, hrem, hspan⟩ := gaussReduceWithPivots_inv n rows
  rw [← hspan]
  have hrem0 : ∀ r ∈ rem, listToVec n r = 0 := by
    intro r hr
    ext i
    exact (hrem r hr).2 i.1 i.isLt
  have himg : listToVec n '' { r | r ∈ gaussReduce n rows } =
      listToVec n '' (Prod.snd '' { x | x ∈ gaussReduceWithPivots n rows }) := by
    ext v
    simp [gaussReduce]
  rw [himg]
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono Set.subset_union_left)
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases hv with hv1 | hv2
    · exact Submodule.subset_span ⟨v, hv1, rfl⟩
    · rw [hrem0 v hv2]
      exact Submodule.zero_mem _


theorem gaussReduce_mem_span_iff (n : ℕ) (rows : List (List K)) (v : List K) :
    inSpan n rows v = true ↔
      listToVec n v ∈ Submodule.span K (listToVec n '' { r | r ∈ rows }) := by
  let pivs := gaussReduceWithPivots n rows
  obtain ⟨hpw, hrref⟩ := gaussReduceWithPivots_isRREF n rows
  have hin : ∀ (l : List (ℕ × List K)) (w : List K),
      (∀ c p, (c, p) ∈ l → (c, p) ∈ pivs) →
      w.length = n →
      let w' := l.foldl (fun u (col, p) => subScaledRow u (u.getD col 0) p) w
      w'.length = n ∧
      (listToVec n w' ∈ Submodule.span K (listToVec n '' { r | r ∈ rows }) ↔
        listToVec n w ∈ Submodule.span K (listToVec n '' { r | r ∈ rows })) ∧
      (∀ c p, (c, p) ∈ l → w'.getD c 0 = 0) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro w _ hw
      exact ⟨hw, Iff.rfl, fun _ _ h => by cases h⟩
    | append_singleton l cp ih =>
      rcases cp with ⟨col, p⟩
      intro w hl hw
      have hcp_piv : (col, p) ∈ pivs := hl col p (by simp)
      obtain ⟨hcol_lt, hp_len, hp_1, _, hp_other⟩ := hrref col p hcp_piv
      obtain ⟨hwl_len, hwl_span, hwl_zero⟩ :=
        ih w (fun c q hcq => hl c q (List.mem_append.mpr (Or.inl hcq))) hw
      set wl := l.foldl (fun u (c, q) => subScaledRow u (u.getD c 0) q) w
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsub_len : (subScaledRow wl (wl.getD col 0) p).length = n :=
        subScaledRow_length hwl_len hp_len
      have hp_in_span : listToVec n p ∈ Submodule.span K (listToVec n '' { r | r ∈ rows }) := by
        rw [← gaussReduce_span_eq n rows]
        exact Submodule.subset_span ⟨p, by simpa [gaussReduce] using ⟨col, hcp_piv⟩, rfl⟩
      refine ⟨hsub_len, ?_, ?_⟩
      · rw [listToVec_subScaledRow _ _ hwl_len hp_len,
          Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ hp_in_span), hwl_span]
      · intro c q hcq
        rcases List.mem_append.mp hcq with hmem_l | hmem_s
        · have hc_piv : (c, q) ∈ pivs := hl c q (List.mem_append.mpr (Or.inl hmem_l))
          have hc_lt := (hrref c q hc_piv).1
          rw [subScaledRow_getD _ (hwl_len ▸ hc_lt) (hp_len ▸ hc_lt)]
          change wl.getD c 0 - wl.getD col 0 * p.getD c 0 = 0
          rw [hwl_zero c q hmem_l]
          by_cases hcc : c = col
          · subst hcc
            rw [hwl_zero c q hmem_l, hp_1, mul_one, sub_self]
          · rw [hp_other c q hc_piv hcc, mul_zero, sub_zero]
        · rw [List.mem_singleton] at hmem_s
          cases hmem_s
          rw [subScaledRow_getD _ (hwl_len ▸ hcol_lt) (hp_len ▸ hcol_lt), hp_1, mul_one, sub_self]
  obtain ⟨hv'_len, hv'_span, hv'_zero⟩ :=
    hin pivs (normRow n v) (fun _ _ h => h) (normRow_length n v)
  dsimp only at hv'_len hv'_span hv'_zero
  rw [listToVec_normRow] at hv'_span
  set v' := pivs.foldl (fun w (col, p) => subScaledRow w (w.getD col 0) p) (normRow n v)
  change (v'.all fun x => decide (x = 0)) = true ↔ _
  rw [← hv'_span, ← gaussReduce_span_eq n rows]
  constructor
  · intro hall
    have hv'0 : listToVec n v' = 0 := by
      ext i
      have hi : i.1 < v'.length := Nat.lt_of_lt_of_eq i.isLt hv'_len.symm
      have hmem : v'[i.1] ∈ v' := List.getElem_mem hi
      have hdec := List.all_eq_true.mp hall v'[i.1] hmem
      simp only [decide_eq_true_eq] at hdec
      simp [listToVec, List.getD_eq_getElem?_getD, hi, hdec]
    rw [hv'0]
    exact Submodule.zero_mem _
  · intro hmem
    have himg : listToVec n v' ∈
        Submodule.span K (Set.range fun i : Fin pivs.length => listToVec n pivs[i].2) := by
      convert hmem using 2
      ext x
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, gaussReduce, pivs,
        List.mem_map, Prod.exists]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨pivs[i].2, ⟨pivs[i].1, pivs[i].2, List.getElem_mem i.isLt, rfl⟩, rfl⟩
      · rintro ⟨r, ⟨c, b, hcr, rfl⟩, rfl⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hcr
        exact ⟨⟨i, hi⟩, by simp [heq]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp himg
    have hc0 : ∀ i : Fin pivs.length, c i = 0 := by
      intro i
      have hi_mem : (pivs[i].1, pivs[i].2) ∈ pivs := List.getElem_mem i.isLt
      obtain ⟨hci_lt, _, hci_1, _, _⟩ := hrref _ _ hi_mem
      have hcoord := congrFun hc ⟨pivs[i].1, hci_lt⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      have hsum : ∑ j : Fin pivs.length, c j * listToVec n pivs[j].2 ⟨pivs[i].1, hci_lt⟩ = c i := by
        rw [Finset.sum_eq_single i]
        · change c i * pivs[i].2.getD pivs[i].1 0 = c i
          rw [hci_1, mul_one]
        · intro j _ hji
          have hj_mem : (pivs[j].1, pivs[j].2) ∈ pivs := List.getElem_mem j.isLt
          have hne : pivs[i].1 ≠ pivs[j].1 := by
            have hnodup : (pivs.map Prod.fst).Nodup := hpw.nodup
            intro heq
            apply hji
            have heq' : (pivs.map Prod.fst)[j.1]'(by simp) =
                (pivs.map Prod.fst)[i.1]'(by simp) := by
              simpa using heq.symm
            exact Fin.ext (hnodup.getElem_inj_iff.mp heq')
          have h0 := (hrref _ _ hj_mem).2.2.2.2 _ _ hi_mem hne
          change c j * pivs[j].2.getD pivs[i].1 0 = 0
          rw [h0, mul_zero]
        · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
      rw [hsum] at hcoord
      have hv0 := hv'_zero _ _ hi_mem
      change c i = v'.getD pivs[i].1 0 at hcoord
      rw [hv0] at hcoord
      exact hcoord
    have hv'0 : listToVec n v' = 0 := by
      rw [← hc]
      simp [hc0]
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk_lt : k < n := Nat.lt_of_lt_of_eq hk hv'_len
    have hcoord := congrFun hv'0 ⟨k, hk_lt⟩
    simpa [listToVec, List.getD_eq_getElem?_getD, hk] using hcoord

end WithDecidableEq

end GaussCorrectness
end GaussianElimination

end DecidingAbstractFreeness
