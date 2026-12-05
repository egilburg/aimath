import ComplexityFMCInclusion.FiberLemma
import ComplexityFMCInclusion.Order30Core
import ComplexityFMCInclusion.LocalCertCore
import ComplexityFMCInclusion.LocalCertAll
import ReutenauerFactorization.Corollaries

/-!
# Unbounded Variable-Alphabet Reduction Core (Theorem 1, Section 3)

This module formalizes the complete mathematical core of **Theorem 1 (`thm:unbounded`)**
from Section 3 (*The unbounded reduction*) of *Complexity of finite maximal code inclusion*:

1. **Input dictionary `unboundedDict Φ`**:
   Over the explicit alphabet `Fin (20 * Φ.numVars + 9 * Φ.clauses.length + 2)`,
   `unboundedDict Φ` has `38 * Φ.numVars + 18 * Φ.clauses.length + 4` words, all of
   length `≤ 30`.
2. **Unique decipherability (`unboundedDict_isCode`)**:
   Every `unboundedDict Φ` is a code via Section 3.2's explicit Sardinas–Patterson
   reachable-suffix invariant (`ReachableSuffix`).
3. **NO direction (`unbounded_no_superalphabet`)**:
   If `¬ Φ.Satisfiable`, then `unboundedDict Φ` admits no finite maximal completion over
   its base alphabet or over any finite superalphabet `A'` via an injection `ι`.
4. **Global-to-local profile embedding (`GateSystem.additiveSeries_char_and_D`)**:
   Every valid `GateSystem A` induces a characteristic polynomial `1 + P * (A - 1) * Q`
   equal to `1` on `sys.D` and supported on words of length `≤ 61`, certified by embedding
   each critical word into a `≤ 2`-gate profile from `LocalCertAll.all_local_profiles_verified`.
5. **YES direction (`unbounded_yes_positive_completion`, `unbounded_yes_superalphabet`)**:
   If `Φ` is NAE-3SAT satisfiable, the global additive construction yields a positive
   finite maximal completion `C` containing `unboundedDict Φ`, with max word length `≤ 61`,
   polynomial size bound in `Φ.numVars + Φ.clauses.length + 1`, and superalphabet lift
   for any finite `A'` with injective `ι`.
-/

set_option Elab.async false
set_option autoImplicit false

namespace ComplexityFMCInclusion.Unbounded

open BoundedCodeFactors BinaryNonfreeFactorization ReutenauerFactorization
open ComplexityFMCInclusion
open scoped Polynomial

/-! ## Section 1: Formula, Alphabet, Dictionary, and Global `GateSystem` -/

section InputAndGates

/-- An instance of Not-All-Equal 3-SAT with `numVars` variables and a list of 3-literal clauses. -/
structure NAE3Formula where
  numVars : ℕ
  clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))

/-- Evaluate a literal `(v, b)` under truth assignment `val`. -/
def evalLit {n : ℕ} (val : Fin n → Bool) (lit : Fin n × Bool) : Bool :=
  if lit.2 then val lit.1 else !(val lit.1)

/-- `Φ` is NAE-satisfiable if there exists a truth assignment under which no clause has
all three literals evaluating to the same truth value. -/
def NAE3Formula.Satisfiable (Φ : NAE3Formula) : Prop :=
  ∃ val : Fin Φ.numVars → Bool,
    ∀ cl ∈ Φ.clauses,
      ¬ (evalLit val cl.1 = evalLit val cl.2.1 ∧ evalLit val cl.2.1 = evalLit val cl.2.2)

/-- Explicit alphabet `Fin (20 * Φ.numVars + 9 * Φ.clauses.length + 2)`. -/
abbrev UnboundedAlpha (Φ : NAE3Formula) : Type :=
  Fin (20 * Φ.numVars + 9 * Φ.clauses.length + 2)

/-- Pin letter `p` (`0`). -/
def pLetter (Φ : NAE3Formula) : UnboundedAlpha Φ :=
  ⟨0, by omega⟩

/-- Pin letter `q` (`1`). -/
def qLetter (Φ : NAE3Formula) : UnboundedAlpha Φ :=
  ⟨1, by omega⟩

/-- Positive literal letter `x_v` (`2 + 2 * v`). -/
def xPosLetter (Φ : NAE3Formula) (v : Fin Φ.numVars) : UnboundedAlpha Φ :=
  ⟨2 + 2 * v.val, by have := v.isLt; omega⟩

/-- Negative literal letter `¬x_v` (`2 + 2 * v + 1`). -/
def xNegLetter (Φ : NAE3Formula) (v : Fin Φ.numVars) : UnboundedAlpha Φ :=
  ⟨2 + 2 * v.val + 1, by have := v.isLt; omega⟩

/-- Literal letter with optional polarity flip (`true` flips the literal). -/
def litLetter (Φ : NAE3Formula) (l : Fin Φ.numVars × Bool) (flip : Bool) : UnboundedAlpha Φ :=
  if xor l.2 flip then xPosLetter Φ l.1 else xNegLetter Φ l.1

/-- Boolean value of a literal with optional polarity flip. -/
def litVal {n : ℕ} (val : Fin n → Bool) (l : Fin n × Bool) (flip : Bool) : Bool :=
  if xor l.2 flip then val l.1 else !(val l.1)

theorem litVal_false {n : ℕ} (val : Fin n → Bool) (l : Fin n × Bool) :
    litVal val l false = evalLit val l := by
  cases hl : l.2 <;> simp [litVal, evalLit, hl]

theorem litVal_true {n : ℕ} (val : Fin n → Bool) (l : Fin n × Bool) :
    litVal val l true = !(evalLit val l) := by
  cases hl : l.2 <;> simp [litVal, evalLit, hl]

private theorem localGateLetter_toNat_lt9 (l : LocalGateLetter) : l.toNat < 9 := by
  cases l <;> simp [LocalGateLetter.toNat]

private theorem localGateLetter_toNat_inj : Function.Injective LocalGateLetter.toNat := by
  intro a b h
  cases a <;> cases b <;> simp [LocalGateLetter.toNat] at h ⊢

/-- First consistency gate letters `(p, x_v, ¬x_v)` for variable `v`. -/
def varGate1Letter (Φ : NAE3Formula) (v : Fin Φ.numVars) (l : LocalGateLetter) :
    UnboundedAlpha Φ :=
  ⟨2 + 2 * Φ.numVars + 18 * v.val + l.toNat, by
    have hv := v.isLt
    have hl := localGateLetter_toNat_lt9 l
    omega⟩

/-- Second consistency gate letters `(q, x_v, ¬x_v)` for variable `v`. -/
def varGate2Letter (Φ : NAE3Formula) (v : Fin Φ.numVars) (l : LocalGateLetter) :
    UnboundedAlpha Φ :=
  ⟨2 + 2 * Φ.numVars + 18 * v.val + 9 + l.toNat, by
    have hv := v.isLt
    have hl := localGateLetter_toNat_lt9 l
    omega⟩

/-- Clause gate letters for formula clause `j`. -/
def clauseGateLetter (Φ : NAE3Formula) (j : Fin Φ.clauses.length) (l : LocalGateLetter) :
    UnboundedAlpha Φ :=
  ⟨2 + 20 * Φ.numVars + 9 * j.val + l.toNat, by
    have hj := j.isLt
    have hl := localGateLetter_toNat_lt9 l
    omega⟩

/-- First consistency `GateSpec` `(p, x_v, ¬x_v)` for variable `v`. -/
def varGate1Spec (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) (v : Fin Φ.numVars) :
    GateSpec (UnboundedAlpha Φ) where
  b₁ := true
  b₂ := val v
  b₃ := !(val v)
  x₁ := pLetter Φ
  x₂ := xPosLetter Φ v
  x₃ := xNegLetter Φ v
  letter := varGate1Letter Φ v

/-- Second consistency `GateSpec` `(q, x_v, ¬x_v)` for variable `v`. -/
def varGate2Spec (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) (v : Fin Φ.numVars) :
    GateSpec (UnboundedAlpha Φ) where
  b₁ := false
  b₂ := val v
  b₃ := !(val v)
  x₁ := qLetter Φ
  x₂ := xPosLetter Φ v
  x₃ := xNegLetter Φ v
  letter := varGate2Letter Φ v

/-- Formula clause `GateSpec` for clause `j`. -/
def clauseGateSpec (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) (j : Fin Φ.clauses.length) :
    GateSpec (UnboundedAlpha Φ) :=
  let cl := Φ.clauses[j]
  { b₁ := litVal val cl.1 true
    b₂ := litVal val cl.2.1 false
    b₃ := litVal val cl.2.2 false
    x₁ := litLetter Φ cl.1 true
    x₂ := litLetter Φ cl.2.1 false
    x₃ := litLetter Φ cl.2.2 false
    letter := clauseGateLetter Φ j }

/-- The `4` pin words `[p,p], [q,q], [p,q], [p,p,q]`. -/
def pinWords (Φ : NAE3Formula) : List (List (UnboundedAlpha Φ)) :=
  [ [pLetter Φ, pLetter Φ],
    [qLetter Φ, qLetter Φ],
    [pLetter Φ, qLetter Φ],
    [pLetter Φ, pLetter Φ, qLetter Φ] ]

/-- Ordered list of all `38 * N + 18 * M + 4` words of the Section 3 dictionary `D(Φ)`. -/
def unboundedDictList (Φ : NAE3Formula) : List (List (UnboundedAlpha Φ)) :=
  pinWords Φ ++
    ((List.finRange Φ.numVars).flatMap fun v =>
      [[xPosLetter Φ v, xPosLetter Φ v], [xNegLetter Φ v, xNegLetter Φ v]] ++
        (varGate1Spec Φ (fun _ => false) v).clauseWordList ++
        (varGate2Spec Φ (fun _ => false) v).clauseWordList) ++
    ((List.finRange Φ.clauses.length).flatMap fun j =>
      (clauseGateSpec Φ (fun _ => false) j).clauseWordList)

/-- The finite dictionary `unboundedDict Φ : Finset (List (UnboundedAlpha Φ))`. -/
def unboundedDict (Φ : NAE3Formula) : Finset (List (UnboundedAlpha Φ)) :=
  (unboundedDictList Φ).toFinset

/-- Global `GateSystem` for a formula `Φ` and truth assignment `val`. -/
def mkGateSystem (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) :
    GateSystem (UnboundedAlpha Φ) where
  p := pLetter Φ
  q := qLetter Φ
  V₁ := insert (pLetter Φ)
    ((Finset.univ : Finset (Fin Φ.numVars)).image fun v =>
      if val v then xPosLetter Φ v else xNegLetter Φ v)
  V₀ := insert (qLetter Φ)
    ((Finset.univ : Finset (Fin Φ.numVars)).image fun v =>
      if val v then xNegLetter Φ v else xPosLetter Φ v)
  gates :=
    ((List.finRange Φ.numVars).flatMap fun v =>
      [varGate1Spec Φ val v, varGate2Spec Φ val v]) ++
    ((List.finRange Φ.clauses.length).map fun j =>
      clauseGateSpec Φ val j)

private theorem finRange_three_eq : List.finRange 3 = [0, 1, 2] := rfl

private theorem clauseWordList_length {A : Type*} (g : GateSpec A) :
    g.clauseWordList.length = 18 := by
  simp [GateSpec.clauseWordList, finRange_three_eq]

private theorem sum_const_list {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    ring

theorem unboundedDictList_length (Φ : NAE3Formula) :
    (unboundedDictList Φ).length = 38 * Φ.numVars + 18 * Φ.clauses.length + 4 := by
  unfold unboundedDictList
  rw [List.length_append, List.length_append, List.length_flatMap, List.length_flatMap]
  have h1 : ((List.finRange Φ.numVars).map fun v =>
      ([[xPosLetter Φ v, xPosLetter Φ v], [xNegLetter Φ v, xNegLetter Φ v]] ++
        (varGate1Spec Φ (fun _ => false) v).clauseWordList ++
        (varGate2Spec Φ (fun _ => false) v).clauseWordList).length).sum = 38 * Φ.numVars := by
    have hfun : (fun v : Fin Φ.numVars =>
        ([[xPosLetter Φ v, xPosLetter Φ v], [xNegLetter Φ v, xNegLetter Φ v]] ++
          (varGate1Spec Φ (fun _ => false) v).clauseWordList ++
          (varGate2Spec Φ (fun _ => false) v).clauseWordList).length) = fun _ => 38 := by
      ext v
      simp [clauseWordList_length]
    rw [List.map_congr_left (fun v _ => congrFun hfun v), sum_const_list, List.length_finRange]
    ring
  have h2 : ((List.finRange Φ.clauses.length).map fun j =>
      (clauseGateSpec Φ (fun _ => false) j).clauseWordList.length).sum =
      18 * Φ.clauses.length := by
    have hfun : (fun j : Fin Φ.clauses.length =>
        (clauseGateSpec Φ (fun _ => false) j).clauseWordList.length) = fun _ => 18 := by
      ext j
      exact clauseWordList_length _
    rw [List.map_congr_left (fun j _ => congrFun hfun j), sum_const_list, List.length_finRange]
    ring
  rw [h1, h2]
  simp [pinWords]
  omega

theorem clauseWordList_eq_clauseWords {A : Type*} [DecidableEq A] (g : GateSpec A) :
    g.clauseWordList.toFinset =
      clauseWords (g.x₁) (g.x₂) (g.x₃)
        (g.letter .c) (g.letter .s) (g.letter .t)
        (g.letter .l1) (g.letter .l2) (g.letter .l3)
        (g.letter .r1) (g.letter .r2) (g.letter .r3) := by
  ext w
  simp [GateSpec.clauseWordList, clauseWords, finRange_three_eq,
    GateSpec.slotVar, GateSpec.slotL, GateSpec.slotR, slotDist]

private theorem list_flatMap_flatMap_local {α β γ : Type*}
    (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem gates_all_clauseWordList (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) :
    ((mkGateSystem Φ val).gates.flatMap GateSpec.clauseWordList) =
      ((List.finRange Φ.numVars).flatMap fun v =>
        (varGate1Spec Φ (fun _ => false) v).clauseWordList ++
        (varGate2Spec Φ (fun _ => false) v).clauseWordList) ++
      ((List.finRange Φ.clauses.length).flatMap fun j =>
        (clauseGateSpec Φ (fun _ => false) j).clauseWordList) := by
  dsimp [mkGateSystem]
  rw [List.flatMap_append, list_flatMap_flatMap_local, List.flatMap_map]
  rfl

theorem mkGateSystem_D_eq (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) :
    (mkGateSystem Φ val).D = unboundedDict Φ := by
  ext w
  simp only [GateSystem.D, unboundedDict, unboundedDictList, List.mem_toFinset,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, pinWords]
  have hgates := gates_all_clauseWordList Φ val
  constructor
  · rintro ((hpins | ⟨x, hx, rfl⟩) | hgw)
    · left; left
      rcases hpins with rfl | rfl | rfl | rfl <;> simp [mkGateSystem]
    · rcases hx with hx1 | hx0
      · simp only [mkGateSystem, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hx1
        rcases hx1 with rfl | ⟨v, hv⟩
        · left; left; simp
        · left; right
          refine ⟨v, ?_⟩
          cases hvv : val v <;> simp only [hvv, Bool.false_eq_true, ↓reduceIte] at hv <;>
            simp [← hv]
      · simp only [mkGateSystem, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hx0
        rcases hx0 with rfl | ⟨v, hv⟩
        · left; left; simp
        · left; right
          refine ⟨v, ?_⟩
          cases hvv : val v <;> simp only [hvv, Bool.false_eq_true, ↓reduceIte] at hv <;>
            simp [← hv]
    · have hmem : w ∈ (mkGateSystem Φ val).gates.flatMap GateSpec.clauseWordList :=
        List.mem_flatMap.mpr hgw
      rw [hgates, List.mem_append, List.mem_flatMap, List.mem_flatMap] at hmem
      rcases hmem with ⟨v, _, hvw⟩ | ⟨j, _, hjw⟩
      · left; right; refine ⟨v, ?_⟩
        rcases List.mem_append.mp hvw with h | h <;> simp [h]
      · right; exact ⟨j, hjw⟩
  · rintro ((hpins | ⟨v, hv⟩) | ⟨j, hj⟩)
    · left; left
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpins
      rcases hpins with rfl | rfl | rfl | rfl <;> simp [mkGateSystem]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ((rfl | rfl) | hcw) | hcw
      · left; right
        refine ⟨xPosLetter Φ v, ?_, rfl⟩
        by_cases hvv : val v = true
        · left; simp [mkGateSystem]; right; exact ⟨v, by simp [hvv]⟩
        · right; simp [mkGateSystem]; right; exact ⟨v, by simp [hvv]⟩
      · left; right
        refine ⟨xNegLetter Φ v, ?_, rfl⟩
        by_cases hvv : val v = true
        · right; simp [mkGateSystem]; right; exact ⟨v, by simp [hvv]⟩
        · left; simp [mkGateSystem]; right; exact ⟨v, by simp [hvv]⟩
      · right
        have hmem : w ∈ (mkGateSystem Φ val).gates.flatMap GateSpec.clauseWordList := by
          rw [hgates, List.mem_append, List.mem_flatMap]
          left; exact ⟨v, List.mem_finRange v, List.mem_append.mpr (Or.inl hcw)⟩
        exact List.mem_flatMap.mp hmem
      · right
        have hmem : w ∈ (mkGateSystem Φ val).gates.flatMap GateSpec.clauseWordList := by
          rw [hgates, List.mem_append, List.mem_flatMap]
          left; exact ⟨v, List.mem_finRange v, List.mem_append.mpr (Or.inr hcw)⟩
        exact List.mem_flatMap.mp hmem
    · right
      have hmem : w ∈ (mkGateSystem Φ val).gates.flatMap GateSpec.clauseWordList := by
        rw [hgates, List.mem_append]
        right; exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hj⟩
      exact List.mem_flatMap.mp hmem

/-! ### Structural disjointness and `GateSystem.Valid` for `mkGateSystem` -/

private theorem pLetter_ne_qLetter (Φ : NAE3Formula) : pLetter Φ ≠ qLetter Φ := by
  intro h; have := congrArg Fin.val h; simp [pLetter, qLetter] at this

private theorem xPosLetter_ne_xNegLetter (Φ : NAE3Formula) (v : Fin Φ.numVars) :
    xPosLetter Φ v ≠ xNegLetter Φ v := by
  intro h; have := congrArg Fin.val h; simp [xPosLetter, xNegLetter] at this

private theorem xPosLetter_inj (Φ : NAE3Formula) : Function.Injective (xPosLetter Φ) := by
  intro u v h; have := congrArg Fin.val h; simp [xPosLetter] at this; exact Fin.ext (by omega)

private theorem xNegLetter_inj (Φ : NAE3Formula) : Function.Injective (xNegLetter Φ) := by
  intro u v h; have := congrArg Fin.val h; simp [xNegLetter] at this; exact Fin.ext (by omega)

private theorem xPosLetter_ne_xNegLetter' (Φ : NAE3Formula) (u v : Fin Φ.numVars) :
    xPosLetter Φ u ≠ xNegLetter Φ v := by
  intro h; have := congrArg Fin.val h; simp [xPosLetter, xNegLetter] at this; omega

private theorem pLetter_ne_lit (Φ : NAE3Formula) (v : Fin Φ.numVars) :
    pLetter Φ ≠ xPosLetter Φ v ∧ pLetter Φ ≠ xNegLetter Φ v := by
  constructor <;>
    (intro h; have := congrArg Fin.val h; simp [pLetter, xPosLetter, xNegLetter] at this; try omega)

private theorem qLetter_ne_lit (Φ : NAE3Formula) (v : Fin Φ.numVars) :
    qLetter Φ ≠ xPosLetter Φ v ∧ qLetter Φ ≠ xNegLetter Φ v := by
  constructor <;>
    (intro h; have := congrArg Fin.val h; simp [qLetter, xPosLetter, xNegLetter] at this; try omega)

private theorem varGate1Letter_inj (Φ : NAE3Formula) (v : Fin Φ.numVars) :
    Function.Injective (varGate1Letter Φ v) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp [varGate1Letter] at hv
  exact localGateLetter_toNat_inj hv

private theorem varGate2Letter_inj (Φ : NAE3Formula) (v : Fin Φ.numVars) :
    Function.Injective (varGate2Letter Φ v) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp [varGate2Letter] at hv
  exact localGateLetter_toNat_inj hv

private theorem clauseGateLetter_inj (Φ : NAE3Formula) (j : Fin Φ.clauses.length) :
    Function.Injective (clauseGateLetter Φ j) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp [clauseGateLetter] at hv
  exact localGateLetter_toNat_inj hv

private theorem mkGateSystem_letter_inj (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) :
    ∀ g ∈ (mkGateSystem Φ val).gates, Function.Injective g.letter := by
  intro g hg
  simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
  · exact varGate1Letter_inj Φ v
  · exact varGate2Letter_inj Φ v
  · exact clauseGateLetter_inj Φ j

private theorem mkGateSystem_letter_disj_vars (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) :
    ∀ g ∈ (mkGateSystem Φ val).gates, ∀ l : LocalGateLetter,
      g.letter l ∉ (mkGateSystem Φ val).V₁ ∧ g.letter l ∉ (mkGateSystem Φ val).V₀ := by
  have hdisj : ∀ (g : GateSpec (UnboundedAlpha Φ)),
      g ∈ (mkGateSystem Φ val).gates → ∀ l : LocalGateLetter,
      2 + 2 * Φ.numVars ≤ (g.letter l).val := by
    intro g hg l
    simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
    rcases hg with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
    · simp [varGate1Spec, varGate1Letter]; omega
    · simp [varGate2Spec, varGate2Letter]; omega
    · simp [clauseGateSpec, clauseGateLetter]; omega
  intro g hg l
  have hge := hdisj g hg l
  constructor
  · intro hv1
    simp only [mkGateSystem, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hv1
    rcases hv1 with heq | ⟨v, hv⟩
    · have hgv : (g.letter l).val = 0 := by simpa [pLetter] using (congrArg Fin.val heq)
      omega
    · have hv_lt : (if val v then xPosLetter Φ v else xNegLetter Φ v).val < 2 + 2 * Φ.numVars := by
        cases val v <;> (simp [xPosLetter, xNegLetter]; try (have hvlt := v.isLt; omega))
      rw [← hv] at hge; omega
  · intro hv0
    simp only [mkGateSystem, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hv0
    rcases hv0 with heq | ⟨v, hv⟩
    · have hgv : (g.letter l).val = 1 := by simpa [qLetter] using (congrArg Fin.val heq)
      omega
    · have hv_lt : (if val v then xNegLetter Φ v else xPosLetter Φ v).val < 2 + 2 * Φ.numVars := by
        cases val v <;> (simp [xPosLetter, xNegLetter]; try (have hvlt := v.isLt; omega))
      rw [← hv] at hge; omega

private theorem mkGateSystem_gates_base_lt (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) :
    ∀ g ∈ (mkGateSystem Φ val).gates,
      ∀ l : LocalGateLetter, (g.letter l).val = (g.letter .c).val + l.toNat := by
  intro g hg l
  simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
  · simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
  · simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]
  · simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]

private theorem mkGateSystem_gates_disjoint (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) :
    (mkGateSystem Φ val).gates.Pairwise fun g₁ g₂ =>
      ∀ l₁ l₂ : LocalGateLetter, g₁.letter l₁ ≠ g₂.letter l₂ := by
  have hpw_bases : (mkGateSystem Φ val).gates.Pairwise fun g₁ g₂ =>
      (g₁.letter .c).val + 9 ≤ (g₂.letter .c).val := by
    have hfin : ∀ n : ℕ, (List.finRange n).Pairwise (·.val < ·.val) := by
      intro n
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [hij]
    have h1 : ((List.finRange Φ.numVars).flatMap fun v =>
        [varGate1Spec Φ val v, varGate2Spec Φ val v]).Pairwise fun g₁ g₂ =>
        (g₁.letter .c).val + 9 ≤ (g₂.letter .c).val := by
      have hsub : ∀ v : Fin Φ.numVars,
          ([varGate1Spec Φ val v, varGate2Spec Φ val v]).Pairwise fun g₁ g₂ =>
            (g₁.letter .c).val + 9 ≤ (g₂.letter .c).val := by
        intro v
        simp [varGate1Spec, varGate2Spec, varGate1Letter, varGate2Letter, LocalGateLetter.toNat]
      refine List.pairwise_flatMap.mpr ⟨fun v _ => hsub v, ?_⟩
      refine (hfin Φ.numVars).imp_of_mem ?_
      intro u v _ _ huv g₁ hg₁ g₂ hg₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl <;>
        simp [varGate1Spec, varGate2Spec, varGate1Letter, varGate2Letter, LocalGateLetter.toNat] <;>
        omega
    have h2 : ((List.finRange Φ.clauses.length).map fun j =>
        clauseGateSpec Φ val j).Pairwise fun g₁ g₂ =>
        (g₁.letter .c).val + 9 ≤ (g₂.letter .c).val := by
      rw [List.pairwise_map]
      refine (hfin Φ.clauses.length).imp_of_mem ?_
      intro i j _ _ hij
      simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
      omega
    refine List.pairwise_append.mpr ⟨h1, h2, fun g₁ hg₁ g₂ hg₂ => ?_⟩
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hg₁
    simp only [List.mem_map, List.mem_finRange, true_and] at hg₂
    rcases hg₁ with ⟨v, rfl | rfl⟩ <;> rcases hg₂ with ⟨j, rfl⟩
    · simp [varGate1Spec, clauseGateSpec, varGate1Letter, clauseGateLetter, LocalGateLetter.toNat]
      have := v.isLt; omega
    · simp [varGate2Spec, clauseGateSpec, varGate2Letter, clauseGateLetter, LocalGateLetter.toNat]
      have := v.isLt; omega
  refine hpw_bases.imp_of_mem ?_
  intro g₁ g₂ hg₁ hg₂ hbase l₁ l₂ heq
  have h1 := mkGateSystem_gates_base_lt Φ val g₁ hg₁ l₁
  have h2 := mkGateSystem_gates_base_lt Φ val g₂ hg₂ l₂
  have hl1 := localGateLetter_toNat_lt9 l₁
  have hv := congrArg Fin.val heq
  omega

theorem mkGateSystem_valid (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool)
    (hval : ∀ cl ∈ Φ.clauses,
      ¬ (evalLit val cl.1 = evalLit val cl.2.1 ∧ evalLit val cl.2.1 = evalLit val cl.2.2)) :
    (mkGateSystem Φ val).Valid := by
  refine
    { p_mem := by simp [mkGateSystem]
      q_mem := by simp [mkGateSystem]
      sides_disjoint := by
        rw [Finset.disjoint_left]
        intro x hx1 hx0
        simp only [mkGateSystem, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hx1 hx0
        rcases hx1 with rfl | ⟨u, rfl⟩ <;> rcases hx0 with hq | ⟨v, heq⟩
        · exact pLetter_ne_qLetter Φ hq
        · cases hvv : val v <;> simp [hvv] at heq
          · exact (pLetter_ne_lit Φ v).1 heq.symm
          · exact (pLetter_ne_lit Φ v).2 heq.symm
        · cases hvv : val u <;> simp [hvv] at hq
          · exact (qLetter_ne_lit Φ u).2 hq.symm
          · exact (qLetter_ne_lit Φ u).1 hq.symm
        · cases hu : val u <;> cases hv : val v <;> simp [hu, hv] at heq
          · exact xPosLetter_ne_xNegLetter' Φ v u heq
          · have huv := xNegLetter_inj Φ heq
            rw [huv, hu] at hv; contradiction
          · have huv := xPosLetter_inj Φ heq
            rw [huv, hu] at hv; contradiction
          · exact xPosLetter_ne_xNegLetter' Φ u v heq.symm
      rows_valid := by
        intro g hg
        simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
        rcases hg with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
        · cases hvv : val v <;> simp [varGate1Spec, validRowBool, hvv]
        · cases hvv : val v <;> simp [varGate2Spec, validRowBool, hvv]
        · have hcl := hval (Φ.clauses[j.val]) (List.getElem_mem j.isLt)
          dsimp [clauseGateSpec, validRowBool]
          rw [litVal_true, litVal_false, litVal_false]
          cases h1 : evalLit val (Φ.clauses[j.val]).1 <;>
            cases h2 : evalLit val (Φ.clauses[j.val]).2.1 <;>
            cases h3 : evalLit val (Φ.clauses[j.val]).2.2 <;>
            simp [h1, h2, h3] at hcl ⊢
      letter_inj := mkGateSystem_letter_inj Φ val
      letter_disj_vars := mkGateSystem_letter_disj_vars Φ val
      gates_disjoint := mkGateSystem_gates_disjoint Φ val
      slot_vars_side := by
        intro g hg i
        simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
        rcases hg with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
        · fin_cases i
          · simp [varGate1Spec, GateSpec.slotVal, GateSpec.slotVar, mkGateSystem]
          · cases hvv : val v <;> simp [varGate1Spec, GateSpec.slotVal, GateSpec.slotVar,
              mkGateSystem, hvv]
            · right; exact ⟨v, by simp [hvv]⟩
            · right; exact ⟨v, by simp [hvv]⟩
          · cases hvv : val v <;> simp [varGate1Spec, GateSpec.slotVal, GateSpec.slotVar,
              mkGateSystem, hvv]
            · right; exact ⟨v, by simp [hvv]⟩
            · right; exact ⟨v, by simp [hvv]⟩
        · fin_cases i
          · simp [varGate2Spec, GateSpec.slotVal, GateSpec.slotVar, mkGateSystem]
          · cases hvv : val v <;> simp [varGate2Spec, GateSpec.slotVal, GateSpec.slotVar,
              mkGateSystem, hvv]
            · right; exact ⟨v, by simp [hvv]⟩
            · right; exact ⟨v, by simp [hvv]⟩
          · cases hvv : val v <;> simp [varGate2Spec, GateSpec.slotVal, GateSpec.slotVar,
              mkGateSystem, hvv]
            · right; exact ⟨v, by simp [hvv]⟩
            · right; exact ⟨v, by simp [hvv]⟩
        · have hlit : ∀ l : Fin Φ.numVars × Bool, ∀ fl : Bool,
              if litVal val l fl then litLetter Φ l fl ∈ (mkGateSystem Φ val).V₁
              else litLetter Φ l fl ∈ (mkGateSystem Φ val).V₀ := by
            rintro ⟨v, b⟩ fl
            dsimp [litVal, litLetter, evalLit]
            cases b <;> cases fl <;> by_cases hvv : val v = true <;>
              simp [mkGateSystem, hvv] <;> right <;> exact ⟨v, by simp [hvv]⟩
          fin_cases i
          · exact hlit (Φ.clauses[j]).1 true
          · exact hlit (Φ.clauses[j]).2.1 false
          · exact hlit (Φ.clauses[j]).2.2 false }

private theorem mem_unboundedDict_iff (Φ : NAE3Formula) (w : List (UnboundedAlpha Φ)) :
    w ∈ unboundedDict Φ ↔
      w = [pLetter Φ, pLetter Φ] ∨
      w = [qLetter Φ, qLetter Φ] ∨
      w = [pLetter Φ, qLetter Φ] ∨
      w = [pLetter Φ, pLetter Φ, qLetter Φ] ∨
      (∃ v : Fin Φ.numVars, w = [xPosLetter Φ v, xPosLetter Φ v] ∨
        w = [xNegLetter Φ v, xNegLetter Φ v]) ∨
      ∃ g ∈ (mkGateSystem Φ (fun _ => false)).gates, w ∈ g.clauseWordList := by
  rw [← mkGateSystem_D_eq Φ (fun _ => false)]
  simp only [GateSystem.D, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_flatMap, mkGateSystem]
  constructor
  · rintro ((hpins | ⟨x, hx, rfl⟩) | hgw)
    · rcases hpins with rfl | rfl | rfl | rfl <;> tauto
    · rcases hx with hx1 | hx0
      · rcases hx1 with rfl | ⟨v, rfl⟩
        · left; rfl
        · right; right; right; right; left; exact ⟨v, Or.inr rfl⟩
      · rcases hx0 with rfl | ⟨v, rfl⟩
        · right; left; rfl
        · right; right; right; right; left; exact ⟨v, Or.inl rfl⟩
    · right; right; right; right; right; exact hgw
  · rintro (rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | hgw)
    · left; left; left; rfl
    · left; left; right; left; rfl
    · left; left; right; right; left; rfl
    · left; left; right; right; right; rfl
    · left; right; refine ⟨xPosLetter Φ v, Or.inr ?_, rfl⟩
      simp
    · left; right; refine ⟨xNegLetter Φ v, Or.inl ?_, rfl⟩
      simp
    · right; exact hgw

theorem unboundedDict_length_le_30 (Φ : NAE3Formula) :
    ∀ w ∈ unboundedDict Φ, w.length ≤ 30 := by
  intro w hw
  rw [mem_unboundedDict_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g, _, hgw⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatMap, List.mem_finRange, true_and] at hgw
    rcases hgw with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · have hd : slotDist i ≤ 15 := by fin_cases i <;> simp [slotDist]
      rcases hi with rfl | rfl | rfl | rfl <;> (simp; try omega)

theorem unboundedDict_ne_nil (Φ : NAE3Formula) :
    ∀ w ∈ unboundedDict Φ, w ≠ [] := by
  intro w hw
  rw [mem_unboundedDict_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g, _, hgw⟩ <;> try (intro h; simp at h)
  simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_flatMap, List.mem_finRange, true_and] at hgw
  rcases hgw with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi⟩ <;> try (intro h; simp at h)
  rcases hi with rfl | rfl | rfl | rfl <;> simp

theorem unboundedDictList_nodup (Φ : NAE3Formula) :
    (unboundedDictList Φ).Nodup := by
  have hcw_nd : ∀ g ∈ (mkGateSystem Φ (fun _ => false)).gates, g.clauseWordList.Nodup := by
    intro g hg
    have hinj := mkGateSystem_letter_inj Φ (fun _ => false) g hg
    have hdisj := mkGateSystem_letter_disj_vars Φ (fun _ => false) g hg
    have hx_ne : ∀ i : Fin 3, ∀ l : LocalGateLetter, g.slotVar i ≠ g.letter l := by
      intro i l heq
      have hsl : g.slotVar i ∈ (mkGateSystem Φ (fun _ => false)).V₁ ∪
          (mkGateSystem Φ (fun _ => false)).V₀ := by
        simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
        rcases hg with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
        · fin_cases i
          · simp [varGate1Spec, GateSpec.slotVar, mkGateSystem]
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨v, Finset.mem_univ v, by simp [varGate1Spec, GateSpec.slotVar]⟩))
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨v, Finset.mem_univ v, by simp [varGate1Spec, GateSpec.slotVar]⟩))
        · fin_cases i
          · simp [varGate2Spec, GateSpec.slotVar, mkGateSystem]
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨v, Finset.mem_univ v, by simp [varGate2Spec, GateSpec.slotVar]⟩))
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨v, Finset.mem_univ v, by simp [varGate2Spec, GateSpec.slotVar]⟩))
        · have hlit : ∀ lit : Fin Φ.numVars × Bool, ∀ fl : Bool,
              litLetter Φ lit fl ∈ (mkGateSystem Φ (fun _ => false)).V₁ ∪
                (mkGateSystem Φ (fun _ => false)).V₀ := by
            intro lit fl
            dsimp [litLetter]
            cases xor lit.2 fl
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨lit.1, Finset.mem_univ _, by simp⟩))
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨lit.1, Finset.mem_univ _, by simp⟩))
          fin_cases i
          · exact hlit (Φ.clauses[j]).1 true
          · exact hlit (Φ.clauses[j]).2.1 false
          · exact hlit (Φ.clauses[j]).2.2 false
      rcases Finset.mem_union.mp hsl with h1 | h0
      · exact (hdisj l).1 (heq ▸ h1)
      · exact (hdisj l).2 (heq ▸ h0)
    let tag (a : UnboundedAlpha Φ) : Option LocalGateLetter :=
      allLocalGateLetters.find? (fun l => decide (g.letter l = a))
    have htag_l : ∀ l : LocalGateLetter, tag (g.letter l) = some l := by
      intro l
      cases l <;>
        simp [tag, allLocalGateLetters, List.find?_cons, hinj.eq_iff]
    have htag_v : ∀ i : Fin 3, tag (g.slotVar i) = none := by
      intro i
      simp [tag, allLocalGateLetters, fun l => (hx_ne i l).symm]
    let temp : List (List (Option LocalGateLetter)) :=
      [ List.replicate 30 (some LocalGateLetter.c),
        [some .s], [some .c, some .c, some .s],
        [some .t], [some .c, some .c, some .c, some .t],
        List.replicate 6 (some .c) ++ [some .t] ] ++
      (List.finRange 3).flatMap fun i =>
        [ [some (GateSpec.slotL i)],
          [none, some (GateSpec.slotL i)] ++ List.replicate (slotDist i) (some .c),
          [some (GateSpec.slotR i)],
          List.replicate (slotDist i) (some .c) ++ [some (GateSpec.slotR i), none] ]
    have htemp_nd : temp.Nodup := by decide
    have hmap_eq : g.clauseWordList.map (List.map tag) = temp := by
      simp [GateSpec.clauseWordList, temp, finRange_three_eq, List.map_replicate,
        htag_l, htag_v]
    exact List.Nodup.of_map _ (hmap_eq.symm ▸ htemp_nd)
  have hcw_has_gate : ∀ g : GateSpec (UnboundedAlpha Φ),
      ∀ w ∈ g.clauseWordList, ∃ l : LocalGateLetter, g.letter l ∈ w := by
    intro g w hw
    simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatMap, List.mem_finRange, true_and] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi⟩
    · exact ⟨.c, by simp⟩
    · exact ⟨.s, by simp⟩
    · exact ⟨.s, by simp⟩
    · exact ⟨.t, by simp⟩
    · exact ⟨.t, by simp⟩
    · exact ⟨.t, by simp⟩
    · rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨GateSpec.slotL i, by simp⟩
      · exact ⟨GateSpec.slotL i, by simp⟩
      · exact ⟨GateSpec.slotR i, by simp⟩
      · exact ⟨GateSpec.slotR i, by simp⟩
  have hpin_nd : (pinWords Φ).Nodup := by
    have hpq := pLetter_ne_qLetter Φ
    simp [pinWords, hpq, hpq.symm]
  have hfin_nd : ∀ n : ℕ, (List.finRange n).Nodup := List.nodup_finRange
  -- Check pairwise disjointness of the three major blocks + within each block
  rw [unboundedDictList, List.nodup_append]
  refine ⟨List.nodup_append.mpr ⟨hpin_nd, ?_, ?_⟩, ?_, ?_⟩
  · -- variable block nodup
    refine List.nodup_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
    · have hv1 : varGate1Spec Φ (fun _ => false) v ∈ (mkGateSystem Φ (fun _ => false)).gates := by
        simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false]
        left; exact ⟨v, Or.inl rfl⟩
      have hv2 : varGate2Spec Φ (fun _ => false) v ∈ (mkGateSystem Φ (fun _ => false)).gates := by
        simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false]
        left; exact ⟨v, Or.inr rfl⟩
      have hdisj12 : ∀ l₁ l₂ : LocalGateLetter,
          (varGate1Spec Φ (fun _ => false) v).letter l₁ ≠
          (varGate2Spec Φ (fun _ => false) v).letter l₂ := by
        intro l₁ l₂ heq
        have hval := congrArg Fin.val heq
        simp [varGate1Spec, varGate2Spec, varGate1Letter, varGate2Letter] at hval
        have hl9 := localGateLetter_toNat_lt9 l₁
        omega
      have hnd1 := hcw_nd _ hv1
      have hnd2 := hcw_nd _ hv2
      have hsq_nd : ([xPosLetter Φ v, xPosLetter Φ v] : List (UnboundedAlpha Φ)) ≠
          [xNegLetter Φ v, xNegLetter Φ v] := by
        intro h
        exact xPosLetter_ne_xNegLetter Φ v (List.cons.inj h).1
      rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨by simp [hsq_nd], hnd1, ?_⟩, hnd2, ?_⟩
      · intro w hsq w₂ hcw hweq
        subst hweq
        obtain ⟨l, hl⟩ := hcw_has_gate _ w hcw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsq
        rcases hsq with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          have hval := congrArg Fin.val hl
          simp [varGate1Spec, varGate1Letter, xPosLetter] at hval
          have hvlt := v.isLt; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          have hval := congrArg Fin.val hl
          simp [varGate1Spec, varGate1Letter, xNegLetter] at hval
          have hvlt := v.isLt; omega
      · intro w h12 w₂ h2 hweq
        subst hweq
        obtain ⟨l₂, hl₂⟩ := hcw_has_gate _ w h2
        rcases List.mem_append.mp h12 with hsq | h1
        · rcases List.mem_cons.mp hsq with rfl | hsq'
          · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl₂
            have hval := congrArg Fin.val hl₂
            simp [varGate2Spec, varGate2Letter, xPosLetter] at hval
            have hvlt := v.isLt; omega
          · rcases List.mem_singleton.mp hsq' with rfl
            simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl₂
            have hval := congrArg Fin.val hl₂
            simp [varGate2Spec, varGate2Letter, xNegLetter] at hval
            have hvlt := v.isLt; omega
        · obtain ⟨l₁, hl₁⟩ := hcw_has_gate _ w h1
          have hmem_w : ∀ a ∈ w, a ∈ (varGate1Spec Φ (fun _ => false) v).letter '' Set.univ ∪
              {pLetter Φ, xPosLetter Φ v, xNegLetter Φ v} := by
            intro a ha
            simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, List.mem_flatMap, List.mem_finRange, true_and] at h1
            rcases h1 with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi⟩
            · simp only [List.mem_replicate] at ha; exact Or.inl ⟨.c, Set.mem_univ _, ha.2.symm⟩
            · simp at ha; subst ha; exact Or.inl ⟨.s, Set.mem_univ _, rfl⟩
            · simp at ha; rcases ha with rfl | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
                exact Or.inl ⟨.s, Set.mem_univ _, rfl⟩]
            · simp at ha; exact Or.inl ⟨.t, Set.mem_univ _, ha.symm⟩
            · simp at ha; rcases ha with rfl | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
                exact Or.inl ⟨.t, Set.mem_univ _, rfl⟩]
            · simp at ha; rcases ha with ⟨_, rfl⟩ | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
                exact Or.inl ⟨.t, Set.mem_univ _, rfl⟩]
            · rcases hi with rfl | rfl | rfl | rfl
              · simp at ha; subst ha; exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · simp at ha; rcases ha with rfl | rfl | ⟨_, rfl⟩
                · right; fin_cases i <;> simp [varGate1Spec, GateSpec.slotVar]
                · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
                · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · simp at ha; subst ha; exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · simp at ha; rcases ha with ⟨_, rfl⟩ | rfl | rfl
                · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
                · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
                · right; fin_cases i <;> simp [varGate1Spec, GateSpec.slotVar]
          rcases hmem_w _ hl₂ with ⟨l₁', _, heq⟩ | hvar
          · exact hdisj12 l₁' l₂ heq
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvar
            have hl₂_ge : 2 + 2 * Φ.numVars ≤ ((varGate2Spec Φ (fun _ => false) v).letter l₂).val := by
              simp [varGate2Spec, varGate2Letter]; omega
            rcases hvar with heq | heq | heq <;> rw [heq] at hl₂_ge
            · simp [pLetter] at hl₂_ge
            · simp [xPosLetter] at hl₂_ge; have hvlt := v.isLt; omega
            · simp [xNegLetter] at hl₂_ge; have hvlt := v.isLt; omega
    · refine (hfin_nd Φ.numVars).imp_of_mem ?_
      intro u v _ _ huv w hu hv
      have hu_lt : ∀ a ∈ w, a.val < 2 + 2 * u.val + 2 ∨
          (2 + 2 * Φ.numVars + 18 * u.val ≤ a.val ∧
            a.val < 2 + 2 * Φ.numVars + 18 * u.val + 18) := by
        intro a ha
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with ((rfl | rfl) | h1) | h2
        · left; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
          rw [ha]; simp [xPosLetter]
        · left; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
          rw [ha]; simp [xNegLetter]
        · simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_flatMap, List.mem_finRange, true_and] at h1
          rcases h1 with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi⟩
          · right; simp only [List.mem_replicate] at ha
            rw [ha.2]; simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
          · right; simp at ha; subst ha; simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
          · right; simp at ha; rcases ha with rfl | rfl <;>
              simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
          · right; simp at ha; subst ha; simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
          · right; simp at ha; rcases ha with rfl | rfl <;>
              simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
          · right; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
            rcases ha with ⟨_, rfl⟩ | rfl <;>
              simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
          · rcases hi with rfl | rfl | rfl | rfl
            · right; simp at ha; subst ha; simp [varGate1Spec, varGate1Letter]
              have hl := localGateLetter_toNat_lt9 (GateSpec.slotL i); have hult := u.isLt; omega
            · simp [slotDist] at ha
              rcases ha with rfl | rfl | rfl
              · left; fin_cases i <;>
                  (simp [varGate1Spec, GateSpec.slotVar, pLetter, xPosLetter, xNegLetter]; try omega)
              · right; simp [varGate1Spec, varGate1Letter]
                have hl := localGateLetter_toNat_lt9 (GateSpec.slotL i); have hult := u.isLt; omega
              · right; simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
            · right; simp at ha; subst ha; simp [varGate1Spec, varGate1Letter]
              have hl := localGateLetter_toNat_lt9 (GateSpec.slotR i); have hult := u.isLt; omega
            · simp [slotDist] at ha
              rcases ha with rfl | rfl | rfl
              · right; simp [varGate1Spec, varGate1Letter, LocalGateLetter.toNat]
              · right; simp [varGate1Spec, varGate1Letter]
                have hl := localGateLetter_toNat_lt9 (GateSpec.slotR i); have hult := u.isLt; omega
              · left; fin_cases i <;>
                  (simp [varGate1Spec, GateSpec.slotVar, pLetter, xPosLetter, xNegLetter]; try omega)
        · simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_flatMap, List.mem_finRange, true_and] at h2
          rcases h2 with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi⟩
          · right; simp only [List.mem_replicate] at ha
            rw [ha.2]; simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]
          · right; simp at ha; subst ha; simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]
            try (have hult := u.isLt; omega)
          · right; simp at ha; rcases ha with rfl | rfl <;>
              (simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]; try (have hult := u.isLt; omega))
          · right; simp at ha; subst ha; simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]
            try (have hult := u.isLt; omega)
          · right; simp at ha; rcases ha with rfl | rfl <;>
              (simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]; try (have hult := u.isLt; omega))
          · right; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at ha
            rcases ha with ⟨_, rfl⟩ | rfl <;>
              (simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]; try (have hult := u.isLt; omega))
          · rcases hi with rfl | rfl | rfl | rfl
            · right; simp at ha; subst ha; simp [varGate2Spec, varGate2Letter]
              have hl := localGateLetter_toNat_lt9 (GateSpec.slotL i); have hult := u.isLt; omega
            · simp [slotDist] at ha
              rcases ha with rfl | rfl | rfl
              · left; fin_cases i <;>
                  (simp [varGate2Spec, GateSpec.slotVar, qLetter, xPosLetter, xNegLetter]; try omega)
              · right; simp [varGate2Spec, varGate2Letter]
                have hl := localGateLetter_toNat_lt9 (GateSpec.slotL i); have hult := u.isLt; omega
              · right; simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]
            · right; simp at ha; subst ha; simp [varGate2Spec, varGate2Letter]
              have hl := localGateLetter_toNat_lt9 (GateSpec.slotR i); have hult := u.isLt; omega
            · simp [slotDist] at ha
              rcases ha with rfl | rfl | rfl
              · right; simp [varGate2Spec, varGate2Letter, LocalGateLetter.toNat]
              · right; simp [varGate2Spec, varGate2Letter]
                have hl := localGateLetter_toNat_lt9 (GateSpec.slotR i); have hult := u.isLt; omega
              · left; fin_cases i <;>
                  (simp [varGate2Spec, GateSpec.slotVar, qLetter, xPosLetter, xNegLetter]; try omega)
      -- And in `hv`, the word has either `[xPos v, xPos v]`/`[xNeg v, xNeg v]` or a gate letter of `v`!
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ((rfl | rfl) | h1) | h2
      · have hmem : xPosLetter Φ v ∈ [xPosLetter Φ v, xPosLetter Φ v] := by simp
        rcases hu_lt _ hmem with hlt | ⟨hlo, _⟩
        · simp [xPosLetter] at hlt
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with ((hu | hu) | hu1) | hu2
          · exact huv (xPosLetter_inj Φ (List.cons.inj hu).1).symm
          · exact xPosLetter_ne_xNegLetter' Φ v u (List.cons.inj hu).1
          · obtain ⟨l, hl⟩ := hcw_has_gate _ _ hu1
            simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
            have hval := congrArg Fin.val hl
            simp [varGate1Spec, varGate1Letter, xPosLetter] at hval
            have hvlt := v.isLt; omega
          · obtain ⟨l, hl⟩ := hcw_has_gate _ _ hu2
            simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
            have hval := congrArg Fin.val hl
            simp [varGate2Spec, varGate2Letter, xPosLetter] at hval
            have hvlt := v.isLt; omega
        · simp [xPosLetter] at hlo; have hvlt := v.isLt; omega
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with ((hu | hu) | hu1) | hu2
        · exact xPosLetter_ne_xNegLetter' Φ u v (List.cons.inj hu).1.symm
        · exact huv (xNegLetter_inj Φ (List.cons.inj hu).1).symm
        · obtain ⟨l, hl⟩ := hcw_has_gate _ _ hu1
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          have hval := congrArg Fin.val hl
          simp [varGate1Spec, varGate1Letter, xNegLetter] at hval
          have hvlt := v.isLt; omega
        · obtain ⟨l, hl⟩ := hcw_has_gate _ _ hu2
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          have hval := congrArg Fin.val hl
          simp [varGate2Spec, varGate2Letter, xNegLetter] at hval
          have hvlt := v.isLt; omega
      · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h1
        rcases hu_lt _ hl with hlt | ⟨hlo, hhi⟩
        · simp [varGate1Spec, varGate1Letter] at hlt; have hult := u.isLt; omega
        · simp [varGate1Spec, varGate1Letter] at hlo hhi
          have hl9 := localGateLetter_toNat_lt9 l
          apply huv; ext; omega
      · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h2
        rcases hu_lt _ hl with hlt | ⟨hlo, hhi⟩
        · simp [varGate2Spec, varGate2Letter] at hlt; have hult := u.isLt; omega
        · simp [varGate2Spec, varGate2Letter] at hlo hhi
          have hl9 := localGateLetter_toNat_lt9 l
          apply huv; ext; omega
  · -- pinWords disjoint from variable block
    intro w hpin w₂ hvar hweq
    subst hweq
    rcases List.mem_cons.mp hpin with rfl | hpin
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hvar
      rcases hvar with ⟨v, ((heq | heq) | h1) | h2⟩
      · exact (pLetter_ne_lit Φ v).1 (List.cons.inj heq).1
      · exact (pLetter_ne_lit Φ v).2 (List.cons.inj heq).1
      · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h1
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
        have hval := congrArg Fin.val hl; simp [varGate1Spec, varGate1Letter, pLetter] at hval; try omega
      · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h2
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
        have hval := congrArg Fin.val hl; simp [varGate2Spec, varGate2Letter, pLetter] at hval; try omega
    · rcases List.mem_cons.mp hpin with rfl | hpin
      · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hvar
        rcases hvar with ⟨v, ((heq | heq) | h1) | h2⟩
        · exact (qLetter_ne_lit Φ v).1 (List.cons.inj heq).1
        · exact (qLetter_ne_lit Φ v).2 (List.cons.inj heq).1
        · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h1
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          have hval := congrArg Fin.val hl; simp [varGate1Spec, varGate1Letter, qLetter] at hval; try omega
        · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h2
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          have hval := congrArg Fin.val hl; simp [varGate2Spec, varGate2Letter, qLetter] at hval; try omega
      · rcases List.mem_cons.mp hpin with rfl | hpin
        · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hvar
          rcases hvar with ⟨v, ((heq | heq) | h1) | h2⟩
          · exact (pLetter_ne_lit Φ v).1 (List.cons.inj heq).1
          · exact (pLetter_ne_lit Φ v).2 (List.cons.inj heq).1
          · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with heq | heq
            · have hval := congrArg Fin.val heq; simp [varGate1Spec, varGate1Letter, pLetter] at hval; try omega
            · have hval := congrArg Fin.val heq; simp [varGate1Spec, varGate1Letter, qLetter] at hval; try omega
          · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with heq | heq
            · have hval := congrArg Fin.val heq; simp [varGate2Spec, varGate2Letter, pLetter] at hval; try omega
            · have hval := congrArg Fin.val heq; simp [varGate2Spec, varGate2Letter, qLetter] at hval; try omega
        · simp only [List.mem_singleton] at hpin
          subst hpin
          simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hvar
          rcases hvar with ⟨v, ((heq | heq) | h1) | h2⟩
          · have hlen := congrArg List.length heq; simp at hlen
          · have hlen := congrArg List.length heq; simp at hlen
          · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with heq | heq | heq
            · have hval := congrArg Fin.val heq; simp [varGate1Spec, varGate1Letter, pLetter] at hval; try omega
            · have hval := congrArg Fin.val heq; simp [varGate1Spec, varGate1Letter, pLetter] at hval; try omega
            · have hval := congrArg Fin.val heq; simp [varGate1Spec, varGate1Letter, qLetter] at hval; try omega
          · obtain ⟨l, hl⟩ := hcw_has_gate _ _ h2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with heq | heq | heq
            · have hval := congrArg Fin.val heq; simp [varGate2Spec, varGate2Letter, pLetter] at hval; try omega
            · have hval := congrArg Fin.val heq; simp [varGate2Spec, varGate2Letter, pLetter] at hval; try omega
            · have hval := congrArg Fin.val heq; simp [varGate2Spec, varGate2Letter, qLetter] at hval; try omega
  · -- clause block nodup
    refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
    · exact hcw_nd _ (by
        simp only [mkGateSystem, List.mem_append, List.mem_map, List.mem_finRange, true_and]
        right; exact ⟨j, rfl⟩)
    · refine (hfin_nd Φ.clauses.length).imp_of_mem ?_
      intro i j _ _ hij w hi hj
      obtain ⟨l₂, hl₂⟩ := hcw_has_gate _ _ hj
      have hl₂_ge : 2 + 20 * Φ.numVars + 9 * j.val ≤ ((clauseGateSpec Φ (fun _ => false) j).letter l₂).val ∧
          ((clauseGateSpec Φ (fun _ => false) j).letter l₂).val < 2 + 20 * Φ.numVars + 9 * j.val + 9 := by
        simp [clauseGateSpec, clauseGateLetter, localGateLetter_toNat_lt9]
      -- any letter in `w` from `hi` is either `< 2 + 2 * N` or in `[2 + 20N + 9i, 2 + 20N + 9i + 9)`
      have hlit_lt : ∀ (lit : Fin Φ.numVars × Bool) (fl : Bool),
          (litLetter Φ lit fl).val < 2 + 2 * Φ.numVars := by
        intro lit fl
        dsimp [litLetter]; split_ifs
        · simp [xPosLetter]
        · simp [xNegLetter]; try (have hvlt := lit.1.isLt; omega)
      have hmem_i : ∀ a ∈ w, a.val < 2 + 2 * Φ.numVars ∨
          (2 + 20 * Φ.numVars + 9 * i.val ≤ a.val ∧
            a.val < 2 + 20 * Φ.numVars + 9 * i.val + 9) := by
        intro a ha
        simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_flatMap, List.mem_finRange, true_and] at hi
        rcases hi with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨s, hs⟩
        · right; simp at ha; subst ha; simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
        · right; simp at ha; subst ha; simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
        · right; simp at ha; rcases ha with rfl | rfl <;>
            simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
        · right; simp at ha; subst ha; simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
        · right; simp at ha; rcases ha with rfl | rfl <;>
            simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
        · right; simp at ha; rcases ha with rfl | rfl <;>
            simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
        · rcases hs with rfl | rfl | rfl | rfl
          · right; simp at ha; subst ha; simp [clauseGateSpec, clauseGateLetter]
            have hl := localGateLetter_toNat_lt9 (GateSpec.slotL s); omega
          · simp [slotDist] at ha; rcases ha with rfl | rfl | rfl
            · left; fin_cases s <;> exact hlit_lt _ _
            · right; simp [clauseGateSpec, clauseGateLetter]
              have hl := localGateLetter_toNat_lt9 (GateSpec.slotL s); omega
            · right; simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
          · right; simp at ha; subst ha; simp [clauseGateSpec, clauseGateLetter]
            have hl := localGateLetter_toNat_lt9 (GateSpec.slotR s); omega
          · simp [slotDist] at ha; rcases ha with rfl | rfl | rfl
            · right; simp [clauseGateSpec, clauseGateLetter, LocalGateLetter.toNat]
            · right; simp [clauseGateSpec, clauseGateLetter]
              have hl := localGateLetter_toNat_lt9 (GateSpec.slotR s); omega
            · left; fin_cases s <;> exact hlit_lt _ _
      rcases hmem_i _ hl₂ with hlt | ⟨hlo, hhi⟩
      · omega
      · apply hij; ext; omega
  · -- pin+var block disjoint from clause block
    intro w h1 w₂ h2 hweq; subst hweq
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at h2
    rcases h2 with ⟨j, hj⟩
    obtain ⟨l, hl⟩ := hcw_has_gate _ _ hj
    have hl_ge : 2 + 20 * Φ.numVars ≤ ((clauseGateSpec Φ (fun _ => false) j).letter l).val := by
      simp [clauseGateSpec, clauseGateLetter]; omega
    simp only [pinWords, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at h1
    have hlt_20N : ∀ a ∈ w, a.val < 2 + 20 * Φ.numVars := by
      intro a ha
      rcases h1 with (rfl | rfl | rfl | rfl) | ⟨v, ((rfl | rfl) | hv1) | hv2⟩
      · simp at ha; subst ha; simp [pLetter]; try omega
      · simp at ha; subst ha; simp [qLetter]; try omega
      · simp at ha; rcases ha with rfl | rfl <;> (simp [pLetter, qLetter]; try omega)
      · simp at ha; rcases ha with rfl | rfl <;> (simp [pLetter, qLetter]; try omega)
      · simp at ha; subst ha; simp [xPosLetter]; try (have hvlt := v.isLt; omega)
      · simp at ha; subst ha; simp [xNegLetter]; try (have hvlt := v.isLt; omega)
      · have : a ∈ (varGate1Spec Φ (fun _ => false) v).letter '' Set.univ ∪
            {pLetter Φ, xPosLetter Φ v, xNegLetter Φ v} := by
          simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_flatMap, List.mem_finRange, true_and] at hv1
          rcases hv1 with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi⟩
          · simp at ha; subst ha; exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩
          · simp at ha; subst ha; exact Or.inl ⟨.s, Set.mem_univ _, rfl⟩
          · simp at ha; rcases ha with rfl | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
              exact Or.inl ⟨.s, Set.mem_univ _, rfl⟩]
          · simp at ha; subst ha; exact Or.inl ⟨.t, Set.mem_univ _, rfl⟩
          · simp at ha; rcases ha with rfl | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
              exact Or.inl ⟨.t, Set.mem_univ _, rfl⟩]
          · simp at ha; rcases ha with rfl | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
              exact Or.inl ⟨.t, Set.mem_univ _, rfl⟩]
          · rcases hi with rfl | rfl | rfl | rfl
            · simp at ha; subst ha; exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
            · simp [slotDist] at ha; rcases ha with rfl | rfl | rfl
              · right; fin_cases i <;> simp [varGate1Spec, GateSpec.slotVar]
              · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
            · simp at ha; subst ha; exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
            · simp [slotDist] at ha; rcases ha with rfl | rfl | rfl
              · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · right; fin_cases i <;> simp [varGate1Spec, GateSpec.slotVar]
        rcases this with ⟨l', _, rfl⟩ | hvar
        · simp [varGate1Spec, varGate1Letter]
          have hvlt := v.isLt; have hl' := localGateLetter_toNat_lt9 l'; omega
        · rcases hvar with rfl | rfl | rfl
          · simp [pLetter]; try omega
          · simp [xPosLetter]; try (have hvlt := v.isLt; omega)
          · simp [xNegLetter]; try (have hvlt := v.isLt; omega)
      · have : a ∈ (varGate2Spec Φ (fun _ => false) v).letter '' Set.univ ∪
            {qLetter Φ, xPosLetter Φ v, xNegLetter Φ v} := by
          simp only [GateSpec.clauseWordList, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_flatMap, List.mem_finRange, true_and] at hv2
          rcases hv2 with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi⟩
          · simp at ha; subst ha; exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩
          · simp at ha; subst ha; exact Or.inl ⟨.s, Set.mem_univ _, rfl⟩
          · simp at ha; rcases ha with rfl | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
              exact Or.inl ⟨.s, Set.mem_univ _, rfl⟩]
          · simp at ha; subst ha; exact Or.inl ⟨.t, Set.mem_univ _, rfl⟩
          · simp at ha; rcases ha with rfl | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
              exact Or.inl ⟨.t, Set.mem_univ _, rfl⟩]
          · simp at ha; rcases ha with rfl | rfl <;> [exact Or.inl ⟨.c, Set.mem_univ _, rfl⟩;
              exact Or.inl ⟨.t, Set.mem_univ _, rfl⟩]
          · rcases hi with rfl | rfl | rfl | rfl
            · simp at ha; subst ha; exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
            · simp [slotDist] at ha; rcases ha with rfl | rfl | rfl
              · right; fin_cases i <;> simp [varGate2Spec, GateSpec.slotVar]
              · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
            · simp at ha; subst ha; exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
            · simp [slotDist] at ha; rcases ha with rfl | rfl | rfl
              · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · exact Or.inl ⟨_, Set.mem_univ _, rfl⟩
              · right; fin_cases i <;> simp [varGate2Spec, GateSpec.slotVar]
        rcases this with ⟨l', _, rfl⟩ | hvar
        · simp [varGate2Spec, varGate2Letter]
          have hvlt := v.isLt; have hl' := localGateLetter_toNat_lt9 l'; omega
        · rcases hvar with rfl | rfl | rfl
          · simp [qLetter]; try omega
          · simp [xPosLetter]; try (have hvlt := v.isLt; omega)
          · simp [xNegLetter]; try (have hvlt := v.isLt; omega)
    have hlt_l := hlt_20N _ hl
    omega

theorem unboundedDict_card (Φ : NAE3Formula) :
    (unboundedDict Φ).card = 38 * Φ.numVars + 18 * Φ.clauses.length + 4 := by
  rw [unboundedDict, List.toFinset_card_of_nodup (unboundedDictList_nodup Φ),
    unboundedDictList_length]

end InputAndGates

/-! ## Section 2: Unique Decipherability (`unboundedDict_isCode`) -/

section SardinasPatterson

private abbrev gates₀ (Φ : NAE3Formula) : List (GateSpec (UnboundedAlpha Φ)) :=
  (mkGateSystem Φ (fun _ => false)).gates

private theorem gates₀_unique_of_shared {Φ : NAE3Formula}
    {g₁ g₂ : GateSpec (UnboundedAlpha Φ)} (hg₁ : g₁ ∈ gates₀ Φ) (hg₂ : g₂ ∈ gates₀ Φ)
    {l₁ l₂ : LocalGateLetter} (heq : g₁.letter l₁ = g₂.letter l₂) : g₁ = g₂ := by
  have hpw := mkGateSystem_gates_disjoint Φ (fun _ => false)
  rcases List.mem_iff_getElem.mp hg₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.mem_iff_getElem.mp hg₂ with ⟨i₂, hi₂, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne (fun (h : i₁ = i₂) => hne (by subst h; rfl)) with hlt | hlt
  · exact List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ hlt l₁ l₂ heq
  · exact List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ hlt l₂ l₁ heq.symm

private theorem gates₀_letter_ne_pin_or_lit {Φ : NAE3Formula}
    {g : GateSpec (UnboundedAlpha Φ)} (hg : g ∈ gates₀ Φ) (l : LocalGateLetter) :
    g.letter l ≠ pLetter Φ ∧ g.letter l ≠ qLetter Φ ∧
      ∀ v : Fin Φ.numVars, g.letter l ≠ xPosLetter Φ v ∧ g.letter l ≠ xNegLetter Φ v := by
  have hdisj := mkGateSystem_letter_disj_vars Φ (fun _ => false) g hg l
  refine ⟨?_, ?_, fun v => ⟨?_, ?_⟩⟩
  · intro h; exact hdisj.1 (h ▸ by simp [mkGateSystem])
  · intro h; exact hdisj.2 (h ▸ by simp [mkGateSystem])
  · intro h
    exact hdisj.2 (h ▸ by
      simp only [mkGateSystem, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      right; exact ⟨v, rfl⟩)
  · intro h
    exact hdisj.1 (h ▸ by
      simp only [mkGateSystem, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      right; exact ⟨v, rfl⟩)

private theorem gates₀_x2_x3_ne_q {Φ : NAE3Formula}
    {g : GateSpec (UnboundedAlpha Φ)} (hg : g ∈ gates₀ Φ) :
    g.x₂ ≠ qLetter Φ ∧ g.x₃ ≠ qLetter Φ := by
  simp only [gates₀, mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(qLetter_ne_lit Φ v).1.symm, (qLetter_ne_lit Φ v).2.symm⟩
  · exact ⟨(qLetter_ne_lit Φ v).1.symm, (qLetter_ne_lit Φ v).2.symm⟩
  · constructor
    · dsimp [clauseGateSpec, litLetter]
      split_ifs <;> [exact (qLetter_ne_lit Φ _).1.symm; exact (qLetter_ne_lit Φ _).2.symm]
    · dsimp [clauseGateSpec, litLetter]
      split_ifs <;> [exact (qLetter_ne_lit Φ _).1.symm; exact (qLetter_ne_lit Φ _).2.symm]

private theorem mem_clauseWordList_iff_cases {A : Type*} (g : GateSpec A) (w : List A) :
    w ∈ g.clauseWordList ↔
      w = List.replicate 30 (g.letter .c) ∨
      w = [g.letter .s] ∨
      w = [g.letter .c, g.letter .c, g.letter .s] ∨
      w = [g.letter .t] ∨
      w = [g.letter .c, g.letter .c, g.letter .c, g.letter .t] ∨
      w = List.replicate 6 (g.letter .c) ++ [g.letter .t] ∨
      w = [g.letter .l1] ∨
      w = [g.x₁, g.letter .l1] ++ List.replicate 5 (g.letter .c) ∨
      w = [g.letter .r1] ∨
      w = List.replicate 5 (g.letter .c) ++ [g.letter .r1, g.x₁] ∨
      w = [g.letter .l2] ∨
      w = [g.x₂, g.letter .l2] ++ List.replicate 10 (g.letter .c) ∨
      w = [g.letter .r2] ∨
      w = List.replicate 10 (g.letter .c) ++ [g.letter .r2, g.x₂] ∨
      w = [g.letter .l3] ∨
      w = [g.x₃, g.letter .l3] ++ List.replicate 15 (g.letter .c) ∨
      w = [g.letter .r3] ∨
      w = List.replicate 15 (g.letter .c) ++ [g.letter .r3, g.x₃] := by
  simp only [GateSpec.clauseWordList, finRange_three_eq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, GateSpec.slotL, GateSpec.slotR, GateSpec.slotVar, slotDist]
  tauto

/-- Explicit Sardinas–Patterson reachable-suffix invariant for `unboundedDict Φ`. -/
private inductive ReachableSuffix (Φ : NAE3Formula) : List (UnboundedAlpha Φ) → Prop
  | q : ReachableSuffix Φ [qLetter Φ]
  | lc (g : GateSpec (UnboundedAlpha Φ)) : g ∈ gates₀ Φ → g.x₁ = qLetter Φ →
      ReachableSuffix Φ ([g.letter .l1] ++ List.replicate 5 (g.letter .c))
  | c5 (g : GateSpec (UnboundedAlpha Φ)) : g ∈ gates₀ Φ → g.x₁ = qLetter Φ →
      ReachableSuffix Φ (List.replicate 5 (g.letter .c))
  | c25 (g : GateSpec (UnboundedAlpha Φ)) : g ∈ gates₀ Φ → g.x₁ = qLetter Φ →
      ReachableSuffix Φ (List.replicate 25 (g.letter .c))
  | rq (g : GateSpec (UnboundedAlpha Φ)) : g ∈ gates₀ Φ → g.x₁ = qLetter Φ →
      ReachableSuffix Φ [g.letter .r1, qLetter Φ]
  | ct (g : GateSpec (UnboundedAlpha Φ)) : g ∈ gates₀ Φ → g.x₁ = qLetter Φ →
      ReachableSuffix Φ [g.letter .c, g.letter .t]
  | c5rx (g : GateSpec (UnboundedAlpha Φ)) : g ∈ gates₀ Φ → g.x₁ = qLetter Φ →
      ReachableSuffix Φ (List.replicate 5 (g.letter .c) ++ [g.letter .r2, g.x₂])
  | c10rx (g : GateSpec (UnboundedAlpha Φ)) : g ∈ gates₀ Φ → g.x₁ = qLetter Φ →
      ReachableSuffix Φ (List.replicate 10 (g.letter .c) ++ [g.letter .r3, g.x₃])

private theorem reachableSuffix_ne_nil {Φ : NAE3Formula} {s : List (UnboundedAlpha Φ)}
    (hs : ReachableSuffix Φ s) : s ≠ [] := by
  cases hs <;> simp

private theorem gate_head_eq_of_mem_clauseWordList {Φ : NAE3Formula}
    {g₁ g₂ : GateSpec (UnboundedAlpha Φ)} (hg₁ : g₁ ∈ gates₀ Φ) (hg₂ : g₂ ∈ gates₀ Φ)
    {l₁ l₂ : LocalGateLetter} (heq : g₁.letter l₁ = g₂.letter l₂) :
    g₁ = g₂ ∧ l₁ = l₂ := by
  obtain rfl := gates₀_unique_of_shared hg₁ hg₂ heq
  exact ⟨rfl, mkGateSystem_letter_inj Φ _ g₁ hg₁ heq⟩

private theorem reachableSuffix_not_mem_dict {Φ : NAE3Formula} {s : List (UnboundedAlpha Φ)}
    (hs : ReachableSuffix Φ s) : s ∉ unboundedDict Φ := by
  intro hw
  rw [mem_unboundedDict_iff] at hw
  rcases hs with _ | ⟨g, hg, hgx1⟩ | ⟨g, hg, _⟩ | ⟨g, hg, _⟩ | ⟨g, hg, _⟩ |
      ⟨g, hg, _⟩ | ⟨g, hg, _⟩ | ⟨g, hg, _⟩
  · -- s = [q]
    rcases hw with h | h | h | h | ⟨v, h | h⟩ | ⟨g', hg', hgw⟩
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;>
        first
        | (have hlen := congrArg List.length h; simp at hlen; done)
        | (have hhd := congrArg (·[0]?) h; simp at hhd;
            exact (gates₀_letter_ne_pin_or_lit hg' _).2.1 hhd.symm)
  · -- s = [l1] ++ c^5 (length 6)
    rcases hw with h | h | h | h | ⟨v, h | h⟩ | ⟨g', hg', hgw⟩
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;>
        exact absurd (congrArg List.length h) (by simp)
  · -- s = c^5 (length 5)
    rcases hw with h | h | h | h | ⟨v, h | h⟩ | ⟨g', hg', hgw⟩
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;>
        exact absurd (congrArg List.length h) (by simp)
  · -- s = c^25 (length 25)
    rcases hw with h | h | h | h | ⟨v, h | h⟩ | ⟨g', hg', hgw⟩
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;>
        exact absurd (congrArg List.length h) (by simp)
  · -- s = [r1, q] (length 2)
    have hdisj := gates₀_letter_ne_pin_or_lit hg .r1
    rcases hw with h | h | h | h | ⟨v, h | h⟩ | ⟨g', hg', hgw⟩
    · exact hdisj.1 (List.cons.inj h).1
    · exact hdisj.2.1 (List.cons.inj h).1
    · exact hdisj.1 (List.cons.inj h).1
    · exact absurd (congrArg List.length h) (by simp)
    · exact (hdisj.2.2 v).1 (List.cons.inj h).1
    · exact (hdisj.2.2 v).2 (List.cons.inj h).1
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;>
        exact absurd (congrArg List.length h) (by simp)
  · -- s = [c, t] (length 2)
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with h | h | h | h | ⟨v, h | h⟩ | ⟨g', hg', hgw⟩
    · exact hdisj.1 (List.cons.inj h).1
    · exact hdisj.2.1 (List.cons.inj h).1
    · exact hdisj.1 (List.cons.inj h).1
    · exact absurd (congrArg List.length h) (by simp)
    · exact (hdisj.2.2 v).1 (List.cons.inj h).1
    · exact (hdisj.2.2 v).2 (List.cons.inj h).1
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;>
        exact absurd (congrArg List.length h) (by simp)
  · -- s = c^5 ++ [r2, x2] (length 7)
    rcases hw with h | h | h | h | ⟨v, h | h⟩ | ⟨g', hg', hgw⟩
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;>
        first
        | (have hlen := congrArg List.length h; simp at hlen; done)
        | (have h5 := congrArg (·[5]?) h; simp at h5;
            exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h5).2 (by decide))
  · -- s = c^10 ++ [r3, x3] (length 12)
    rcases hw with h | h | h | h | ⟨v, h | h⟩ | ⟨g', hg', hgw⟩
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · exact absurd (congrArg List.length h) (by simp)
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;>
        first
        | (have hlen := congrArg List.length h; simp at hlen; done)
        | (have h10 := congrArg (·[10]?) h; simp at h10;
            exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h10).2 (by decide))

private theorem reachableSuffix_step_prefix_word {Φ : NAE3Formula}
    {s w r : List (UnboundedAlpha Φ)}
    (hs : ReachableSuffix Φ s) (hw : w ∈ unboundedDict Φ)
    (hr : r ≠ []) (hwr : w = s ++ r) :
    ReachableSuffix Φ r := by
  have hw_len : s.length < w.length := by rw [hwr, List.length_append]; have := List.length_pos_of_ne_nil hr; omega
  rw [mem_unboundedDict_iff] at hw
  rcases hs with _ | ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩ |
      ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩
  · -- s = [q]
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩
    · exact absurd (List.cons.inj hwr).1 (pLetter_ne_qLetter Φ)
    · obtain rfl : r = [qLetter Φ] := (List.cons.inj hwr).2.symm
      exact .q
    · exact absurd (List.cons.inj hwr).1 (pLetter_ne_qLetter Φ)
    · exact absurd (List.cons.inj hwr).1 (pLetter_ne_qLetter Φ)
    · exact absurd (List.cons.inj hwr).1 (qLetter_ne_lit Φ v).1.symm
    · exact absurd (List.cons.inj hwr).1 (qLetter_ne_lit Φ v).2.symm
    · rw [mem_clauseWordList_iff_cases] at hgw
      rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hw_len; done))
      all_goals
        have h0 := congrArg (·[0]?) hwr
        simp at h0
      · exact absurd h0 (gates₀_letter_ne_pin_or_lit hg' .c).2.1
      · exact absurd h0 (gates₀_letter_ne_pin_or_lit hg' .c).2.1
      · exact absurd h0 (gates₀_letter_ne_pin_or_lit hg' .c).2.1
      · exact absurd h0 (gates₀_letter_ne_pin_or_lit hg' .c).2.1
      · have hgx : g'.x₁ = qLetter Φ := h0
        obtain rfl : r = [g'.letter .l1] ++ List.replicate 5 (g'.letter .c) :=
          (List.cons.inj hwr).2.symm
        exact .lc g' hg' hgx
      · exact absurd h0 (gates₀_letter_ne_pin_or_lit hg' .c).2.1
      · exact absurd h0 (gates₀_x2_x3_ne_q hg').1
      · exact absurd h0 (gates₀_letter_ne_pin_or_lit hg' .c).2.1
      · exact absurd h0 (gates₀_x2_x3_ne_q hg').2
      · exact absurd h0 (gates₀_letter_ne_pin_or_lit hg' .c).2.1
  · -- s = [l1] ++ c^5 (length 6)
    have hdisj := gates₀_letter_ne_pin_or_lit hg .l1
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hwr; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exfalso
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact hdisj.1 (by simpa [varGate1Spec] using h0.symm)
      · exact hdisj.2.1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exfalso
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').1 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exfalso
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').2 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').2 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
  · -- s = c^5 (length 5)
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done))
    · -- c^30
      have h0 := congrArg (·[0]?) hwr; simp at h0
      obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have hr_eq : r = List.replicate 25 (g.letter .c) := by
        have hdrop := congrArg (List.drop 5) hwr
        simp only [List.drop_append, List.drop_replicate, List.length_replicate] at hdrop
        simp at hdrop
        exact hdrop.symm
      rw [hr_eq]; exact .c25 g hg hgx1
    · -- c^6 t
      have h0 := congrArg (·[0]?) hwr; simp at h0
      obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have hdrop := congrArg (List.drop 5) hwr
      simp only [List.drop_append, List.drop_replicate, List.length_replicate] at hdrop
      simp at hdrop
      rw [← hdrop]; exact .ct g hg hgx1
    · -- x1 l1 c^5
      exfalso
      have h0 := congrArg (·[0]?) hwr; simp at h0
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact hdisj.1 (by simpa [varGate1Spec] using h0.symm)
      · exact hdisj.2.1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · -- c^5 r1 x1
      have h0 := congrArg (·[0]?) hwr; simp at h0
      obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have hdrop := congrArg (List.drop 5) hwr
      simp only [List.drop_append, List.drop_replicate, List.length_replicate] at hdrop
      simp at hdrop
      rw [← hdrop, hgx1]; exact .rq g hg hgx1
    · -- x2 l2 c^10
      exfalso
      have h0 := congrArg (·[0]?) hwr; simp at h0
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').1 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · -- c^10 r2 x2
      have h0 := congrArg (·[0]?) hwr; simp at h0
      obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have hdrop := congrArg (List.drop 5) hwr
      simp only [List.drop_append, List.drop_replicate, List.length_replicate] at hdrop
      simp at hdrop
      rw [← hdrop]; exact .c5rx g hg hgx1
    · -- x3 l3 c^15
      exfalso
      have h0 := congrArg (·[0]?) hwr; simp at h0
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').2 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').2 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · -- c^15 r3 x3
      have h0 := congrArg (·[0]?) hwr; simp at h0
      obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have hdrop := congrArg (List.drop 5) hwr
      simp only [List.drop_append, List.drop_replicate, List.length_replicate] at hdrop
      simp at hdrop
      rw [← hdrop]; exact .c10rx g hg hgx1
  · -- s = c^25 (length 25)
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done))
    have h0 := congrArg (·[0]?) hwr; simp at h0
    obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
    have hdrop := congrArg (List.drop 25) hwr
    simp only [List.drop_append, List.drop_replicate, List.length_replicate] at hdrop
    simp at hdrop
    rw [← hdrop]; exact .c5 g hg hgx1
  · -- s = [r1, q] (length 2)
    have hdisj := gates₀_letter_ne_pin_or_lit hg .r1
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done)) <;>
      (try (exact absurd (List.cons.inj hwr).1.symm hdisj.1))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hwr; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exfalso
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact hdisj.1 (by simpa [varGate1Spec] using h0.symm)
      · exact hdisj.2.1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exfalso
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').1 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
    · exfalso
      simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').2 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').2 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0.symm).2 (by decide)
  · -- s = [c, t] (length 2)
    exfalso
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done)) <;>
      (try (exact absurd (List.cons.inj hwr).1.symm hdisj.1))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hwr; simp at h0)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h1 := congrArg (·[1]?) hwr; simp at h1
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h1) (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h1 := congrArg (·[1]?) hwr; simp at h1
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h1) (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h1 := congrArg (·[1]?) hwr; simp at h1
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h1) (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h1 := congrArg (·[1]?) hwr; simp at h1
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h1) (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact hdisj.1 (by simpa [varGate1Spec] using h0.symm)
      · exact hdisj.2.1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h1 := congrArg (·[1]?) hwr; simp at h1
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h1) (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').1 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h1 := congrArg (·[1]?) hwr; simp at h1
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h1) (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').2 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').2 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h1 := congrArg (·[1]?) hwr; simp at h1
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h1) (by decide)
  · -- s = c^5 ++ [r2, x2] (length 7)
    exfalso
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hwr; simp at h0)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h5 := congrArg (·[5]?) hwr; simp at h5
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h5) (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').1 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').1 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h5 := congrArg (·[5]?) hwr; simp at h5
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h5) (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').2 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').2 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h5 := congrArg (·[5]?) hwr; simp at h5
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h5) (by decide)
  · -- s = c^10 ++ [r3, x3] (length 12)
    exfalso
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hwr; simp at h0)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h10 := congrArg (·[10]?) hwr; simp at h10
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h10) (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').2 (by simpa [varGate1Spec] using h0.symm)
      · exact (hdisj.2.2 v').2 (by simpa [varGate2Spec] using h0.symm)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0.symm; exact (hdisj.2.2 _).2 h0.symm]
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0.symm
      have h10 := congrArg (·[10]?) hwr; simp at h10
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h10) (by decide)

private theorem reachableSuffix_step_word_prefix {Φ : NAE3Formula}
    {s w r : List (UnboundedAlpha Φ)}
    (hs : ReachableSuffix Φ s) (hw : w ∈ unboundedDict Φ)
    (hr : r ≠ []) (hsw : s = w ++ r) :
    ReachableSuffix Φ r := by
  have hw_len : w.length < s.length := by rw [hsw, List.length_append]; have := List.length_pos_of_ne_nil hr; omega
  rw [mem_unboundedDict_iff] at hw
  rcases hs with _ | ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩ |
      ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩ | ⟨g, hg, hgx1⟩
  · -- s = [q]
    have hw_ne := unboundedDict_ne_nil Φ w (by
      rw [mem_unboundedDict_iff]; exact hw)
    have : 1 ≤ w.length := List.length_pos_of_ne_nil hw_ne
    simp only [List.length_cons, List.length_nil] at hw_len; omega
  · -- s = [l1] ++ c^5 (length 6)
    have hdisj := gates₀_letter_ne_pin_or_lit hg .l1
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (have h0 := congrArg (·[0]?) hsw; simp at h0; first
        | exact absurd h0 hdisj.1 | exact absurd h0 hdisj.2.1
        | exact absurd h0 (hdisj.2.2 v).1 | exact absurd h0 (hdisj.2.2 v).2))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hsw; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have hr_eq : r = List.replicate 5 (g.letter .c) := (List.cons.inj hsw).2.symm
      rw [hr_eq]; exact .c5 g hg hgx1
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
  · -- s = c^5 (length 5)
    exfalso
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (have h0 := congrArg (·[0]?) hsw; simp at h0; first
        | exact absurd h0 hdisj.1 | exact absurd h0 hdisj.2.1
        | exact absurd h0 (hdisj.2.2 v).1 | exact absurd h0 (hdisj.2.2 v).2))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hsw; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h2 := congrArg (·[2]?) hsw; simp at h2
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h2) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h3 := congrArg (·[3]?) hsw; simp at h3
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h3) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
  · -- s = c^25 (length 25)
    exfalso
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (have h0 := congrArg (·[0]?) hsw; simp at h0; first
        | exact absurd h0 hdisj.1 | exact absurd h0 hdisj.2.1
        | exact absurd h0 (hdisj.2.2 v).1 | exact absurd h0 (hdisj.2.2 v).2))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hsw; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h2 := congrArg (·[2]?) hsw; simp at h2
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h2) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h3 := congrArg (·[3]?) hsw; simp at h3
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h3) (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h6 := congrArg (·[6]?) hsw; simp at h6
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h6) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact hdisj.1 (by simpa [varGate1Spec] using h0)
      · exact hdisj.2.1 (by simpa [varGate2Spec] using h0)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0; exact (hdisj.2.2 _).2 h0]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h5 := congrArg (·[5]?) hsw; simp at h5
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h5) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').1 (by simpa [varGate1Spec] using h0)
      · exact (hdisj.2.2 v').1 (by simpa [varGate2Spec] using h0)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0; exact (hdisj.2.2 _).2 h0]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h10 := congrArg (·[10]?) hsw; simp at h10
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h10) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact (hdisj.2.2 v').2 (by simpa [varGate1Spec] using h0)
      · exact (hdisj.2.2 v').2 (by simpa [varGate2Spec] using h0)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0; exact (hdisj.2.2 _).2 h0]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h15 := congrArg (·[15]?) hsw; simp at h15
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h15) (by decide)
  · -- s = [r1, q] (length 2)
    have hdisj := gates₀_letter_ne_pin_or_lit hg .r1
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hsw; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have hr_eq : r = [qLetter Φ] := (List.cons.inj hsw).2.symm
      rw [hr_eq]; exact .q
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
  · -- s = [c, t] (length 2)
    exfalso
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (simp at hw_len; done))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hsw; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
  · -- s = c^5 ++ [r2, x2] (length 7)
    exfalso
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (have h0 := congrArg (·[0]?) hsw; simp at h0; first
        | exact absurd h0 hdisj.1 | exact absurd h0 hdisj.2.1
        | exact absurd h0 (hdisj.2.2 v).1 | exact absurd h0 (hdisj.2.2 v).2))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hsw; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h2 := congrArg (·[2]?) hsw; simp at h2
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h2) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h3 := congrArg (·[3]?) hsw; simp at h3
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h3) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
  · -- s = c^10 ++ [r3, x3] (length 12)
    exfalso
    have hdisj := gates₀_letter_ne_pin_or_lit hg .c
    rcases hw with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g', hg', hgw⟩ <;>
      (try (have h0 := congrArg (·[0]?) hsw; simp at h0; first
        | exact absurd h0 hdisj.1 | exact absurd h0 hdisj.2.1
        | exact absurd h0 (hdisj.2.2 v).1 | exact absurd h0 (hdisj.2.2 v).2))
    rw [mem_clauseWordList_iff_cases] at hgw
    rcases hgw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hw_len; done)) <;>
      (have h0 := congrArg (·[0]?) hsw; simp at h0)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h2 := congrArg (·[2]?) hsw; simp at h2
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h2) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h3 := congrArg (·[3]?) hsw; simp at h3
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h3) (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h6 := congrArg (·[6]?) hsw; simp at h6
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h6) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg'
      rcases hg' with ⟨v', rfl | rfl⟩ | ⟨j', rfl⟩
      · exact hdisj.1 (by simpa [varGate1Spec] using h0)
      · exact hdisj.2.1 (by simpa [varGate2Spec] using h0)
      · dsimp [clauseGateSpec, litLetter] at h0; split_ifs at h0 <;>
          [exact (hdisj.2.2 _).1 h0; exact (hdisj.2.2 _).2 h0]
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · obtain ⟨rfl, _⟩ := gate_head_eq_of_mem_clauseWordList hg hg' h0
      have h5 := congrArg (·[5]?) hsw; simp at h5
      exact absurd (mkGateSystem_letter_inj Φ _ g hg h5) (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)
    · exact absurd (gate_head_eq_of_mem_clauseWordList hg hg' h0).2 (by decide)

private theorem dict_strict_prefix_eq {Φ : NAE3Formula}
    {w₁ w₂ r : List (UnboundedAlpha Φ)}
    (hw₁ : w₁ ∈ unboundedDict Φ) (hw₂ : w₂ ∈ unboundedDict Φ)
    (hr : r ≠ []) (heq : w₂ = w₁ ++ r) :
    w₁ = [pLetter Φ, pLetter Φ] ∧ w₂ = [pLetter Φ, pLetter Φ, qLetter Φ] ∧ r = [qLetter Φ] := by
  have hlen : w₁.length < w₂.length := by
    rw [heq, List.length_append]; have := List.length_pos_of_ne_nil hr; omega
  rw [mem_unboundedDict_iff] at hw₁ hw₂
  rcases hw₁ with rfl | rfl | rfl | rfl | ⟨v₁, rfl | rfl⟩ | ⟨g₁, hg₁, hgw₁⟩
  · -- w₁ = [p, p]
    rcases hw₂ with rfl | rfl | rfl | rfl | ⟨v₂, rfl | rfl⟩ | ⟨g₂, hg₂, hgw₂⟩ <;>
      (try (simp at hlen; done))
    · obtain rfl : r = [qLetter Φ] := (List.cons.inj (List.cons.inj heq).2).2.symm
      exact ⟨rfl, rfl, rfl⟩
    · exfalso
      rw [mem_clauseWordList_iff_cases] at hgw₂
      rcases hgw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        have h1 := congrArg (·[1]?) heq; simp at h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l1).1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l2).1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l3).1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
  · -- w₁ = [q, q]
    exfalso
    rcases hw₂ with rfl | rfl | rfl | rfl | ⟨v₂, rfl | rfl⟩ | ⟨g₂, hg₂, hgw₂⟩ <;>
      (try (simp at hlen; done))
    · exact pLetter_ne_qLetter Φ (List.cons.inj heq).1
    · rw [mem_clauseWordList_iff_cases] at hgw₂
      rcases hgw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        have h1 := congrArg (·[1]?) heq; simp at h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).2.1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).2.1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).2.1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).2.1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l1).2.1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).2.1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l2).2.1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).2.1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l3).2.1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).2.1 h0
  · -- w₁ = [p, q]
    exfalso
    rcases hw₂ with rfl | rfl | rfl | rfl | ⟨v₂, rfl | rfl⟩ | ⟨g₂, hg₂, hgw₂⟩ <;>
      (try (simp at hlen; done))
    · exact pLetter_ne_qLetter Φ (List.cons.inj (List.cons.inj heq).2).1
    · rw [mem_clauseWordList_iff_cases] at hgw₂
      rcases hgw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        have h1 := congrArg (·[1]?) heq; simp at h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l1).2.1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l2).2.1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .l3).2.1 h1
      · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
  · -- w₁ = [p, p, q]
    exfalso
    rcases hw₂ with rfl | rfl | rfl | rfl | ⟨v₂, rfl | rfl⟩ | ⟨g₂, hg₂, hgw₂⟩ <;>
      (try (simp at hlen; done))
    rw [mem_clauseWordList_iff_cases] at hgw₂
    rcases hgw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (simp at hlen; done))
    all_goals
      have h0 := congrArg (·[0]?) heq; simp at h0
      have h1 := congrArg (·[1]?) heq; simp at h1
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .l1).1 h1
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .l2).1 h1
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .l3).1 h1
    · exact (gates₀_letter_ne_pin_or_lit hg₂ .c).1 h0
  · -- w₁ = [xPos v₁, xPos v₁]
    exfalso
    rcases hw₂ with rfl | rfl | rfl | rfl | ⟨v₂, rfl | rfl⟩ | ⟨g₂, hg₂, hgw₂⟩ <;>
      (try (simp at hlen; done))
    · exact (pLetter_ne_lit Φ v₁).1 (List.cons.inj heq).1
    · rw [mem_clauseWordList_iff_cases] at hgw₂
      rcases hgw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        have h1 := congrArg (·[1]?) heq; simp at h1
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).1 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).1 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).1 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).1 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .l1).2.2 v₁).1 h1
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).1 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .l2).2.2 v₁).1 h1
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).1 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .l3).2.2 v₁).1 h1
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).1 h0
  · -- w₁ = [xNeg v₁, xNeg v₁]
    exfalso
    rcases hw₂ with rfl | rfl | rfl | rfl | ⟨v₂, rfl | rfl⟩ | ⟨g₂, hg₂, hgw₂⟩ <;>
      (try (simp at hlen; done))
    · exact (pLetter_ne_lit Φ v₁).2 (List.cons.inj heq).1
    · rw [mem_clauseWordList_iff_cases] at hgw₂
      rcases hgw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        have h1 := congrArg (·[1]?) heq; simp at h1
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).2 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).2 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).2 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).2 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .l1).2.2 v₁).2 h1
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).2 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .l2).2.2 v₁).2 h1
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).2 h0
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .l3).2.2 v₁).2 h1
      · exact ((gates₀_letter_ne_pin_or_lit hg₂ .c).2.2 v₁).2 h0
  · -- w₁ ∈ g₁.clauseWordList
    exfalso
    have hfirst_not_gate : ∀ {l : LocalGateLetter} {a : UnboundedAlpha Φ},
        a = pLetter Φ ∨ a = qLetter Φ ∨ (∃ v, a = xPosLetter Φ v ∨ a = xNegLetter Φ v) →
        a ≠ g₁.letter l := by
      intro l a ha heqa
      have hdisj := gates₀_letter_ne_pin_or_lit hg₁ l
      rcases ha with rfl | rfl | ⟨v, rfl | rfl⟩
      · exact hdisj.1 heqa.symm
      · exact hdisj.2.1 heqa.symm
      · exact (hdisj.2.2 v).1 heqa.symm
      · exact (hdisj.2.2 v).2 heqa.symm
    rcases hw₂ with rfl | rfl | rfl | rfl | ⟨v, rfl | rfl⟩ | ⟨g₂, hg₂, hgw₂⟩
    · rw [mem_clauseWordList_iff_cases] at hgw₁
      rcases hgw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        exact hfirst_not_gate (Or.inl rfl) h0
    · rw [mem_clauseWordList_iff_cases] at hgw₁
      rcases hgw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        exact hfirst_not_gate (Or.inr (Or.inl rfl)) h0
    · rw [mem_clauseWordList_iff_cases] at hgw₁
      rcases hgw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        exact hfirst_not_gate (Or.inl rfl) h0
    · rw [mem_clauseWordList_iff_cases] at hgw₁
      rcases hgw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        exact hfirst_not_gate (Or.inl rfl) h0
    · rw [mem_clauseWordList_iff_cases] at hgw₁
      rcases hgw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        exact hfirst_not_gate (Or.inr (Or.inr ⟨v, Or.inl rfl⟩)) h0
    · rw [mem_clauseWordList_iff_cases] at hgw₁
      rcases hgw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        have h0 := congrArg (·[0]?) heq; simp at h0
        exact hfirst_not_gate (Or.inr (Or.inr ⟨v, Or.inr rfl⟩)) h0
    · -- Both `w₁ ∈ g₁.clauseWordList` and `w₂ ∈ g₂.clauseWordList`
      have hnot_x : ∀ (g : GateSpec (UnboundedAlpha Φ)) (hg : g ∈ gates₀ Φ) (l : LocalGateLetter),
          g.letter l ≠ g.x₁ ∧ g.letter l ≠ g.x₂ ∧ g.letter l ≠ g.x₃ := by
        intro g hg l
        have hdisj := gates₀_letter_ne_pin_or_lit hg l
        simp only [gates₀, mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
        rcases hg with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
        · exact ⟨hdisj.1, (hdisj.2.2 v).1, (hdisj.2.2 v).2⟩
        · exact ⟨hdisj.2.1, (hdisj.2.2 v).1, (hdisj.2.2 v).2⟩
        · have hlx : ∀ lit fl, (clauseGateSpec Φ (fun _ => false) j).letter l ≠ litLetter Φ lit fl := by
            intro lit fl; dsimp [litLetter]; split_ifs <;>
              [exact (hdisj.2.2 _).1; exact (hdisj.2.2 _).2]
          exact ⟨hlx _ _, hlx _ _, hlx _ _⟩
      have hgate_eq : g₁ = g₂ := by
        -- Find a letter in w₁ that is g₁.letter l₁, and check where it lands in w₂
        have hw1_has : ∃ idx < w₁.length, ∃ l₁ : LocalGateLetter, w₁[idx]? = some (g₁.letter l₁) := by
          rw [mem_clauseWordList_iff_cases] at hgw₁
          rcases hgw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by simp, .c, by simp⟩
          · exact ⟨0, by simp, .s, by simp⟩
          · exact ⟨0, by simp, .c, by simp⟩
          · exact ⟨0, by simp, .t, by simp⟩
          · exact ⟨0, by simp, .c, by simp⟩
          · exact ⟨0, by simp, .c, by simp⟩
          · exact ⟨0, by simp, .l1, by simp⟩
          · exact ⟨1, by simp, .l1, by simp⟩
          · exact ⟨0, by simp, .r1, by simp⟩
          · exact ⟨0, by simp, .c, by simp⟩
          · exact ⟨0, by simp, .l2, by simp⟩
          · exact ⟨1, by simp, .l2, by simp⟩
          · exact ⟨0, by simp, .r2, by simp⟩
          · exact ⟨0, by simp, .c, by simp⟩
          · exact ⟨0, by simp, .l3, by simp⟩
          · exact ⟨1, by simp, .l3, by simp⟩
          · exact ⟨0, by simp, .r3, by simp⟩
          · exact ⟨0, by simp, .c, by simp⟩
        rcases hw1_has with ⟨idx, hidx, l₁, hw1_idx⟩
        have hw2_idx : w₂[idx]? = some (g₁.letter l₁) := by
          have := congrArg (·[idx]?) heq
          rw [List.getElem?_append_left hidx, hw1_idx] at this
          exact this
        have hmem_w2 : g₁.letter l₁ ∈ w₂ := List.mem_of_getElem? hw2_idx
        have hdisj1 := gates₀_letter_ne_pin_or_lit hg₁ l₁
        have hnot_var2 : g₁.letter l₁ ≠ g₂.x₁ ∧ g₁.letter l₁ ≠ g₂.x₂ ∧ g₁.letter l₁ ≠ g₂.x₃ := by
          simp only [mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
            true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg₂
          rcases hg₂ with ⟨v, rfl | rfl⟩ | ⟨j, rfl⟩
          · exact ⟨hdisj1.1, (hdisj1.2.2 v).1, (hdisj1.2.2 v).2⟩
          · exact ⟨hdisj1.2.1, (hdisj1.2.2 v).1, (hdisj1.2.2 v).2⟩
          · have hlx : ∀ lit fl, g₁.letter l₁ ≠ litLetter Φ lit fl := by
              intro lit fl; dsimp [litLetter]; split_ifs <;>
                [exact (hdisj1.2.2 _).1; exact (hdisj1.2.2 _).2]
            exact ⟨hlx _ _, hlx _ _, hlx _ _⟩
        rw [mem_clauseWordList_iff_cases] at hgw₂
        rcases hgw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at hmem_w2
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2.2
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2
        · rcases hmem_w2 with h | h | h <;> exact gates₀_unique_of_shared hg₁ hg₂ h
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2
        · rcases hmem_w2 with h | h | h | h <;> exact gates₀_unique_of_shared hg₁ hg₂ h
        · rcases hmem_w2 with ⟨_, h⟩ | h <;> exact gates₀_unique_of_shared hg₁ hg₂ h
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2
        · rcases hmem_w2 with (h | h) | ⟨_, h⟩
          · exact absurd h hnot_var2.1
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2
        · rcases hmem_w2 with ⟨_, h⟩ | h | h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact absurd h hnot_var2.1
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2
        · rcases hmem_w2 with (h | h) | ⟨_, h⟩
          · exact absurd h hnot_var2.2.1
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2
        · rcases hmem_w2 with ⟨_, h⟩ | h | h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact absurd h hnot_var2.2.1
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2
        · rcases hmem_w2 with (h | h) | ⟨_, h⟩
          · exact absurd h hnot_var2.2.2
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
        · exact gates₀_unique_of_shared hg₁ hg₂ hmem_w2
        · rcases hmem_w2 with ⟨_, h⟩ | h | h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact gates₀_unique_of_shared hg₁ hg₂ h
          · exact absurd h hnot_var2.2.2
      subst hgate_eq
      rw [mem_clauseWordList_iff_cases] at hgw₁ hgw₂
      have hinj := mkGateSystem_letter_inj Φ _ g₁ hg₁
      rcases hgw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hgw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try (simp at hlen; done))
      all_goals
        first
        | (have h := congrArg (·[0]?) heq; simp at h;
            first
            | exact absurd (hinj h) (by decide)
            | exact absurd h (hnot_x g₁ hg₁ _).1
            | exact absurd h (hnot_x g₁ hg₁ _).2.1
            | exact absurd h (hnot_x g₁ hg₁ _).2.2
            | exact absurd h.symm (hnot_x g₁ hg₁ _).1
            | exact absurd h.symm (hnot_x g₁ hg₁ _).2.1
            | exact absurd h.symm (hnot_x g₁ hg₁ _).2.2)
        | (have h := congrArg (·[1]?) heq; simp at h; exact absurd (hinj h) (by decide))
        | (have h := congrArg (·[2]?) heq; simp at h; exact absurd (hinj h) (by decide))
        | (have h := congrArg (·[3]?) heq; simp at h; exact absurd (hinj h) (by decide))
        | (have h := congrArg (·[5]?) heq; simp at h; exact absurd (hinj h) (by decide))
        | (have h := congrArg (·[6]?) heq; simp at h; exact absurd (hinj h) (by decide))
        | (have h := congrArg (·[10]?) heq; simp at h; exact absurd (hinj h) (by decide))
        | (have h := congrArg (·[15]?) heq; simp at h; exact absurd (hinj h) (by decide))

private theorem no_reachableSuffix_concat {Φ : NAE3Formula} :
    ∀ (n : ℕ) (s : List (UnboundedAlpha Φ)) (ws₁ ws₂ : List (List (UnboundedAlpha Φ))),
      ws₁.flatten.length + ws₂.flatten.length = n →
      ReachableSuffix Φ s →
      (∀ x ∈ ws₁, x ∈ unboundedDict Φ) →
      (∀ x ∈ ws₂, x ∈ unboundedDict Φ) →
      s ++ ws₁.flatten ≠ ws₂.flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s ws₁ ws₂ hn hs hws₁ hws₂ heq
    have hs_ne : s ≠ [] := reachableSuffix_ne_nil hs
    cases ws₂ with
    | nil =>
      simp only [List.flatten_nil, List.append_eq_nil_iff] at heq
      exact hs_ne heq.1
    | cons w ws₂' =>
      have hw_mem : w ∈ unboundedDict Φ := hws₂ w (by simp)
      have hw_ne : w ≠ [] := unboundedDict_ne_nil Φ w hw_mem
      have hws₂' : ∀ x ∈ ws₂', x ∈ unboundedDict Φ := fun x hx => hws₂ x (by simp [hx])
      simp only [List.flatten_cons] at heq
      rcases List.append_eq_append_iff.mp heq with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
      · by_cases hr_nil : r = []
        · subst hr_nil
          simp only [List.append_nil] at hr1
          rw [← hr1] at hs
          exact reachableSuffix_not_mem_dict hs hw_mem
        · have hs' : ReachableSuffix Φ r := reachableSuffix_step_prefix_word hs hw_mem hr_nil hr1
          have hlen_lt : ws₂'.flatten.length + ws₁.flatten.length < n := by
            rw [← hn]
            simp only [List.flatten_cons, List.length_append]
            have := List.length_pos_of_ne_nil hw_ne
            omega
          exact ih _ hlen_lt r ws₂' ws₁ rfl hs' hws₂' hws₁ hr2.symm
      · by_cases hr_nil : r = []
        · subst hr_nil
          simp only [List.append_nil] at hr1
          rw [hr1] at hs
          exact reachableSuffix_not_mem_dict hs hw_mem
        · have hs' : ReachableSuffix Φ r := reachableSuffix_step_word_prefix hs hw_mem hr_nil hr1
          have hlen_lt : ws₁.flatten.length + ws₂'.flatten.length < n := by
            rw [← hn]
            simp only [List.flatten_cons, List.length_append]
            have := List.length_pos_of_ne_nil hw_ne
            omega
          exact ih _ hlen_lt r ws₁ ws₂' rfl hs' hws₁ hws₂' hr2.symm

/-- **Unique decipherability of `unboundedDict Φ`** (Section 3.2, Sardinas–Patterson). -/
theorem unboundedDict_isCode (Φ : NAE3Formula) :
    IsCode (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) := by
  refine ⟨fun x hx => unboundedDict_ne_nil Φ x hx, ?_⟩
  intro ws₁ ws₂ h₁ h₂ hflat
  induction ws₁ generalizing ws₂ with
  | nil =>
    cases ws₂ with
    | nil => rfl
    | cons w₂ ws₂' =>
      simp only [List.flatten_nil, List.flatten_cons] at hflat
      exact absurd (List.append_eq_nil_iff.mp hflat.symm).1 (unboundedDict_ne_nil Φ w₂ (h₂ w₂ (by simp)))
  | cons w₁ ws₁' ih =>
    cases ws₂ with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil] at hflat
      exact absurd (List.append_eq_nil_iff.mp hflat).1 (unboundedDict_ne_nil Φ w₁ (h₁ w₁ (by simp)))
    | cons w₂ ws₂' =>
      have hw₁ : w₁ ∈ unboundedDict Φ := h₁ w₁ (by simp)
      have hw₂ : w₂ ∈ unboundedDict Φ := h₂ w₂ (by simp)
      have h₁' : ∀ x ∈ ws₁', x ∈ unboundedDict Φ := fun x hx => h₁ x (by simp [hx])
      have h₂' : ∀ x ∈ ws₂', x ∈ unboundedDict Φ := fun x hx => h₂ x (by simp [hx])
      simp only [List.flatten_cons] at hflat
      rcases List.append_eq_append_iff.mp hflat with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
      · by_cases hr_nil : r = []
        · subst hr_nil
          simp only [List.append_nil] at hr1
          rw [hr1]
          congr 1
          exact ih ws₂' h₁' h₂' (by simpa using hr2)
        · exfalso
          obtain ⟨_, _, hrq⟩ := dict_strict_prefix_eq hw₁ hw₂ hr_nil hr1
          subst hrq
          exact no_reachableSuffix_concat _ [qLetter Φ] ws₂' ws₁' rfl .q h₂' h₁' hr2.symm
      · by_cases hr_nil : r = []
        · subst hr_nil
          simp only [List.append_nil] at hr1
          rw [hr1]
          congr 1
          exact ih ws₂' h₁' h₂' (by simpa using hr2.symm)
        · exfalso
          obtain ⟨_, _, hrq⟩ := dict_strict_prefix_eq hw₂ hw₁ hr_nil hr1
          subst hrq
          exact no_reachableSuffix_concat _ [qLetter Φ] ws₁' ws₂' rfl .q h₁' h₂' hr2.symm

end SardinasPatterson

/-! ## Section 3: NO Direction (`unbounded_no_superalphabet`) -/

section NoDirection

private theorem nodup_gateLetters {A : Type*} (letter : LocalGateLetter → A)
    (hinj : Function.Injective letter) :
    ([letter .c, letter .s, letter .t, letter .l1, letter .l2, letter .l3,
      letter .r1, letter .r2, letter .r3] : List A).Nodup := by
  have hraw : ([LocalGateLetter.c, .s, .t, .l1, .l2, .l3, .r1, .r2, .r3] :
      List LocalGateLetter).Nodup := by decide
  exact hraw.map hinj

private theorem slotOrientation_of_square
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {P Q : WordSeries A ℤ} (hPfin : (wsSupport P).Finite) (hQfin : (wsSupport Q).Finite)
    (hP0 : P [] = 1) (hQ0 : Q [] = 1)
    (heq : wsSub (wsChar C) wsOne = wsMul P (wsMul (wsSub (wsAlpha A) wsOne) Q))
    {x : A} (hx : [x, x] ∈ C) :
    ∃ b : Bool, slotOrientation P Q hPfin hQfin x b := by
  have hx2 : List.replicate 2 x ∈ C := hx
  rcases square_code_split hC hCfin hPfin hQfin hP0 hQ0 heq hx2 with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · exact ⟨true, by simp [slotOrientation, hP, hQ]⟩
  · exact ⟨false, by simp [slotOrientation, hP, hQ]⟩

private theorem clauseWords_subset_of_dict_any {Φ : NAE3Formula} {C : Set (List (UnboundedAlpha Φ))}
    (hsub : (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) ⊆ C)
    {g : GateSpec (UnboundedAlpha Φ)} (hg : g ∈ gates₀ Φ)
    (inst : DecidableEq (UnboundedAlpha Φ)) :
    (@clauseWords _ inst g.x₁ g.x₂ g.x₃ (g.letter .c) (g.letter .s) (g.letter .t)
      (g.letter .l1) (g.letter .l2) (g.letter .l3)
      (g.letter .r1) (g.letter .r2) (g.letter .r3) : Set (List (UnboundedAlpha Φ))) ⊆ C := by
  intro w hw
  apply hsub
  rw [Finset.mem_coe, mem_unboundedDict_iff]
  right; right; right; right; right
  refine ⟨g, hg, ?_⟩
  rw [mem_clauseWordList_iff_cases]
  simp only [Finset.mem_coe, clauseWords, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem bool_not_nae_both {b₁ b₂ : Bool}
    (h1 : ¬ (true = true ∧ b₁ = false ∧ b₂ = false) ∧
      ¬ (true = false ∧ b₁ = true ∧ b₂ = true))
    (h2 : ¬ (false = true ∧ b₁ = false ∧ b₂ = false) ∧
      ¬ (false = false ∧ b₁ = true ∧ b₂ = true)) : b₂ = !b₁ := by
  cases b₁ <;> cases b₂ <;> simp at h1 h2 ⊢

private theorem bool_nae_of_order30 {b₁ b₂ b₃ : Bool}
    (h : ¬ ((!b₁) = true ∧ b₂ = false ∧ b₃ = false) ∧
      ¬ ((!b₁) = false ∧ b₂ = true ∧ b₃ = true)) : ¬ (b₁ = b₂ ∧ b₂ = b₃) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at h ⊢

/-- Base-alphabet NO direction: if `unboundedDict Φ` admits a finite maximal completion over
`UnboundedAlpha Φ`, then `Φ` is NAE-3SAT satisfiable. -/
theorem unbounded_no_base (Φ : NAE3Formula)
    {C : Set (List (UnboundedAlpha Φ))}
    (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hsub : (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) ⊆ C) :
    Φ.Satisfiable := by
  obtain ⟨P, Q, hPfin, hQfin, hP0, hQ0, heq⟩ := reutenauer_factorization hC hCfin
  have hmemD : ∀ w ∈ unboundedDict Φ, w ∈ C := fun w hw => hsub hw
  have hpp : [pLetter Φ, pLetter Φ] ∈ C := hmemD _ (by rw [mem_unboundedDict_iff]; left; rfl)
  have hqq : [qLetter Φ, qLetter Φ] ∈ C := hmemD _ (by rw [mem_unboundedDict_iff]; right; left; rfl)
  have hpq : [pLetter Φ, qLetter Φ] ∈ C := hmemD _ (by rw [mem_unboundedDict_iff]; right; right; left; rfl)
  have hppq : [pLetter Φ, pLetter Φ, qLetter Φ] ∈ C :=
    hmemD _ (by rw [mem_unboundedDict_iff]; right; right; right; left; rfl)
  obtain ⟨hpP, hpQ, hqP, hqQ⟩ :=
    pins_orientation hC hCfin hPfin hQfin hP0 hQ0 heq (pLetter_ne_qLetter Φ) hpp hqq hpq hppq
  have horient_p : slotOrientation P Q hPfin hQfin (pLetter Φ) true := by
    simp [slotOrientation, hpP, hpQ]
  have horient_q : slotOrientation P Q hPfin hQfin (qLetter Φ) false := by
    simp [slotOrientation, hqP, hqQ]
  have hpos_ex : ∀ v : Fin Φ.numVars,
      ∃ b : Bool, slotOrientation P Q hPfin hQfin (xPosLetter Φ v) b := fun v =>
    slotOrientation_of_square hC hCfin hPfin hQfin hP0 hQ0 heq
      (hmemD _ (by rw [mem_unboundedDict_iff]; right; right; right; right; left; exact ⟨v, Or.inl rfl⟩))
  have hneg_ex : ∀ v : Fin Φ.numVars,
      ∃ b : Bool, slotOrientation P Q hPfin hQfin (xNegLetter Φ v) b := fun v =>
    slotOrientation_of_square hC hCfin hPfin hQfin hP0 hQ0 heq
      (hmemD _ (by rw [mem_unboundedDict_iff]; right; right; right; right; left; exact ⟨v, Or.inr rfl⟩))
  choose val hval_pos using hpos_ex
  choose nval hval_neg using hneg_ex
  have hnval_eq : ∀ v : Fin Φ.numVars, nval v = !(val v) := by
    intro v
    have hg1 : varGate1Spec Φ (fun _ => false) v ∈ gates₀ Φ := by
      simp only [gates₀, mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
      left; exact ⟨v, Or.inl rfl⟩
    have hg2 : varGate2Spec Φ (fun _ => false) v ∈ gates₀ Φ := by
      simp only [gates₀, mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
      left; exact ⟨v, Or.inr rfl⟩
    have hdisj1 : ∀ a ∈ ([varGate1Letter Φ v .c, varGate1Letter Φ v .s, varGate1Letter Φ v .t,
        varGate1Letter Φ v .l1, varGate1Letter Φ v .l2, varGate1Letter Φ v .l3,
        varGate1Letter Φ v .r1, varGate1Letter Φ v .r2, varGate1Letter Φ v .r3] :
        List (UnboundedAlpha Φ)),
        a ≠ pLetter Φ ∧ a ≠ qLetter Φ ∧ a ≠ pLetter Φ ∧
          a ≠ xPosLetter Φ v ∧ a ≠ xNegLetter Φ v := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact let h := gates₀_letter_ne_pin_or_lit hg1 _;
          ⟨h.1, h.2.1, h.1, (h.2.2 v).1, (h.2.2 v).2⟩
    have hdisj2 : ∀ a ∈ ([varGate2Letter Φ v .c, varGate2Letter Φ v .s, varGate2Letter Φ v .t,
        varGate2Letter Φ v .l1, varGate2Letter Φ v .l2, varGate2Letter Φ v .l3,
        varGate2Letter Φ v .r1, varGate2Letter Φ v .r2, varGate2Letter Φ v .r3] :
        List (UnboundedAlpha Φ)),
        a ≠ pLetter Φ ∧ a ≠ qLetter Φ ∧ a ≠ qLetter Φ ∧
          a ≠ xPosLetter Φ v ∧ a ≠ xNegLetter Φ v := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact let h := gates₀_letter_ne_pin_or_lit hg2 _;
          ⟨h.1, h.2.1, h.2.1, (h.2.2 v).1, (h.2.2 v).2⟩
    have hnae1 := order30_clause_nae hC hCfin hPfin hQfin hP0 hQ0 heq (pLetter_ne_qLetter Φ)
      hpP hpQ hqP hqQ horient_p (hval_pos v) (hval_neg v)
      (nodup_gateLetters (varGate1Letter Φ v) (varGate1Letter_inj Φ v))
      hdisj1 (clauseWords_subset_of_dict_any hsub hg1 _)
    have hnae2 := order30_clause_nae hC hCfin hPfin hQfin hP0 hQ0 heq (pLetter_ne_qLetter Φ)
      hpP hpQ hqP hqQ horient_q (hval_pos v) (hval_neg v)
      (nodup_gateLetters (varGate2Letter Φ v) (varGate2Letter_inj Φ v))
      hdisj2 (clauseWords_subset_of_dict_any hsub hg2 _)
    exact bool_not_nae_both hnae1 hnae2
  refine ⟨val, fun cl hcl => ?_⟩
  rcases List.mem_iff_getElem.mp hcl with ⟨j, hj, hcl_eq⟩
  let jFin : Fin Φ.clauses.length := ⟨j, hj⟩
  have hg : clauseGateSpec Φ (fun _ => false) jFin ∈ gates₀ Φ := by
    simp only [gates₀, mkGateSystem, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
    right; exact ⟨jFin, rfl⟩
  have hlit_orient : ∀ (l : Fin Φ.numVars × Bool) (fl : Bool),
      slotOrientation P Q hPfin hQfin (litLetter Φ l fl) (litVal val l fl) := by
    intro l fl
    dsimp [litLetter, litVal]
    cases xor l.2 fl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hnval_eq l.1]
      exact hval_neg l.1
    · simp only [↓reduceIte]
      exact hval_pos l.1
  have hdisj : ∀ a ∈ ([clauseGateLetter Φ jFin .c, clauseGateLetter Φ jFin .s,
      clauseGateLetter Φ jFin .t, clauseGateLetter Φ jFin .l1, clauseGateLetter Φ jFin .l2,
      clauseGateLetter Φ jFin .l3, clauseGateLetter Φ jFin .r1, clauseGateLetter Φ jFin .r2,
      clauseGateLetter Φ jFin .r3] : List (UnboundedAlpha Φ)),
      a ≠ pLetter Φ ∧ a ≠ qLetter Φ ∧ a ≠ litLetter Φ cl.1 true ∧
        a ≠ litLetter Φ cl.2.1 false ∧ a ≠ litLetter Φ cl.2.2 false := by
    intro a ha
    have hlne : ∀ (l : LocalGateLetter) (lit : Fin Φ.numVars × Bool) (fl : Bool),
        clauseGateLetter Φ jFin l ≠ litLetter Φ lit fl := by
      intro l lit fl
      have hd := gates₀_letter_ne_pin_or_lit hg l
      dsimp [litLetter]; split_ifs
      · exact (hd.2.2 lit.1).1
      · exact (hd.2.2 lit.1).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact let h := gates₀_letter_ne_pin_or_lit hg _;
        ⟨h.1, h.2.1, hlne _ _ _, hlne _ _ _, hlne _ _ _⟩
  have hsub_cl := clauseWords_subset_of_dict_any hsub hg (inferInstance)
  dsimp [clauseGateSpec] at hsub_cl
  rw [hcl_eq] at hsub_cl
  have hnae := order30_clause_nae hC hCfin hPfin hQfin hP0 hQ0 heq (pLetter_ne_qLetter Φ)
    hpP hpQ hqP hqQ (hlit_orient cl.1 true) (hlit_orient cl.2.1 false) (hlit_orient cl.2.2 false)
    (nodup_gateLetters (clauseGateLetter Φ jFin) (clauseGateLetter_inj Φ jFin))
    hdisj hsub_cl
  rw [litVal_true, litVal_false, litVal_false] at hnae
  exact bool_nae_of_order30 hnae

/-- **NO direction over any finite superalphabet** (Section 3.2):
if `Φ` is NOT NAE-3SAT satisfiable, then for ANY finite superalphabet `A'` and ANY injective
embedding `ι : UnboundedAlpha Φ → A'`, `List.map ι '' (unboundedDict Φ : Set _)` admits NO
finite maximal completion over `A'`. -/
theorem unbounded_no_superalphabet (Φ : NAE3Formula) (hunsat : ¬ Φ.Satisfiable)
    {A' : Type*} [Fintype A'] (ι : UnboundedAlpha Φ → A') (hι : Function.Injective ι) :
    ¬ ∃ C' : Set (List A'), C'.Finite ∧ IsMaximalCode C' ∧
      List.map ι '' (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) ⊆ C' := by
  rintro ⟨C', hC'fin, hC', hsub'⟩
  obtain ⟨hCfin, hC, _⟩ := reutenauer_subalphabet_inj hι hC' hC'fin
  apply hunsat
  refine unbounded_no_base Φ hC hCfin ?_
  intro w hw
  exact hsub' ⟨w, hw, rfl⟩

end NoDirection

end ComplexityFMCInclusion.Unbounded

namespace ComplexityFMCInclusion

open ReutenauerFactorization

/-! ## Section 4: Global-to-Local Profile Embedding (`GateSystem.additiveSeries_char_and_D`) -/

section ProfileEmbedding

private theorem list_map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp at h ⊢
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons (hf h.1) (ih h.2)

/-- Functorial pushforward of a `GateSpec` along an alphabet map `f : A → B`. -/
def GateSpec.map {A B : Type*} (f : A → B) (g : GateSpec A) : GateSpec B where
  b₁ := g.b₁
  b₂ := g.b₂
  b₃ := g.b₃
  x₁ := f g.x₁
  x₂ := f g.x₂
  x₃ := f g.x₃
  letter l := f (g.letter l)

@[simp]
private theorem GateSpec.map_slotVal {A B : Type*} (f : A → B) (g : GateSpec A) (i : Fin 3) :
    (g.map f).slotVal i = g.slotVal i := by
  fin_cases i <;> rfl

@[simp]
private theorem GateSpec.map_slotVar {A B : Type*} (f : A → B) (g : GateSpec A) (i : Fin 3) :
    (g.map f).slotVar i = f (g.slotVar i) := by
  fin_cases i <;> rfl

private theorem GateSpec.map_localPWords {A B : Type*} (f : A → B) (g : GateSpec A) :
    (g.map f).localPWords = g.localPWords.map (List.map f) := by
  simp [GateSpec.localPWords, GateSpec.map, List.map_map]

private theorem GateSpec.map_localQWords {A B : Type*} (f : A → B) (g : GateSpec A) :
    (g.map f).localQWords = g.localQWords.map (List.map f) := by
  simp [GateSpec.localQWords, GateSpec.map, List.map_map]

private theorem GateSpec.map_localEWords {A B : Type*} (f : A → B) (g : GateSpec A) :
    (g.map f).localEWords = g.localEWords.map (List.map f) := by
  simp [GateSpec.localEWords, GateSpec.map, List.map_map]

private theorem GateSpec.map_slotPWords {A B : Type*} (f : A → B) (g : GateSpec A) :
    (g.map f).slotPWords = g.slotPWords.map (List.map f) := by
  rcases g with ⟨b₁, b₂, b₃, x₁, x₂, x₃, glet⟩
  simp only [GateSpec.slotPWords]
  rw [List.map_flatMap]
  congr 1; funext i
  cases b₁ <;> cases b₂ <;> cases b₃ <;> fin_cases i <;>
    simp [GateSpec.slotVal, GateSpec.slotVar, GateSpec.map]

private theorem GateSpec.map_slotQWords {A B : Type*} (f : A → B) (g : GateSpec A) :
    (g.map f).slotQWords = g.slotQWords.map (List.map f) := by
  rcases g with ⟨b₁, b₂, b₃, x₁, x₂, x₃, glet⟩
  simp only [GateSpec.slotQWords]
  rw [List.map_flatMap]
  congr 1; funext i
  cases b₁ <;> cases b₂ <;> cases b₃ <;> fin_cases i <;>
    simp [GateSpec.slotVal, GateSpec.slotVar, GateSpec.map]

private theorem GateSpec.map_clauseWordList {A B : Type*} (f : A → B) (g : GateSpec A) :
    (g.map f).clauseWordList = g.clauseWordList.map (List.map f) := by
  simp only [GateSpec.clauseWordList, GateSpec.map, List.map_append, List.map_cons,
    List.map_nil, List.map_replicate, List.map_flatMap]
  congr 1

private theorem nonempty_localQWords_contains_gateLetter {A : Type*} {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localQWords) (hne : w ≠ []) : ∃ l : LocalGateLetter, g.letter l ∈ w := by
  simp only [GateSpec.localQWords, List.mem_map] at hw
  rcases hw with ⟨u, _, rfl⟩
  have hpos : 0 < (u.map g.letter).length := List.length_pos_of_ne_nil hne
  have hmem := List.getElem_mem hpos
  rcases List.mem_map.mp (List.getElem_mem hpos) with ⟨l, _, hl⟩
  exact ⟨l, hl ▸ hmem⟩

private theorem slotQWords_contains_gateLetter {A : Type*} {g : GateSpec A} {w : List A}
    (hw : w ∈ g.slotQWords) : ∃ l : LocalGateLetter, g.letter l ∈ w := by
  simp only [GateSpec.slotQWords, List.mem_flatMap, List.mem_finRange, true_and] at hw
  rcases hw with ⟨i, hi⟩
  split_ifs at hi
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hi
    rcases hi with ⟨t, _, rfl⟩ | rfl
    · exact ⟨GateSpec.slotR i, by simp⟩
    · exact ⟨GateSpec.slotL i, by simp⟩
  · simp at hi

private theorem nonempty_localPWords_contains_gateLetter {A : Type*} {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localPWords) (hne : w ≠ []) : ∃ l : LocalGateLetter, g.letter l ∈ w := by
  simp only [GateSpec.localPWords, List.mem_map] at hw
  rcases hw with ⟨u, _, rfl⟩
  have hpos : 0 < (u.map g.letter).length := List.length_pos_of_ne_nil hne
  have hmem := List.getElem_mem hpos
  rcases List.mem_map.mp hmem with ⟨l, _, hl⟩
  exact ⟨l, hl ▸ hmem⟩

private theorem slotPWords_contains_gateLetter {A : Type*} {g : GateSpec A} {w : List A}
    (hw : w ∈ g.slotPWords) : ∃ l : LocalGateLetter, g.letter l ∈ w := by
  simp only [GateSpec.slotPWords, List.mem_flatMap, List.mem_finRange, true_and] at hw
  rcases hw with ⟨i, hi⟩
  split_ifs at hi
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hi
    rcases hi with ⟨t, _, rfl⟩ | rfl
    · exact ⟨GateSpec.slotL i, by simp⟩
    · exact ⟨GateSpec.slotR i, by simp⟩
  · simp at hi

private theorem valid_gate_unique_of_letter {A : Type*} {sys : GateSystem A} (hval : sys.Valid)
    {g₁ g₂ : GateSpec A} (hg₁ : g₁ ∈ sys.gates) (hg₂ : g₂ ∈ sys.gates)
    {l₁ l₂ : LocalGateLetter} (heq : g₁.letter l₁ = g₂.letter l₂) : g₁ = g₂ := by
  rcases List.mem_iff_getElem.mp hg₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.mem_iff_getElem.mp hg₂ with ⟨i₂, hi₂, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne (fun h : i₁ = i₂ => hne (by subst h; rfl)) with hlt | hlt
  · exact List.pairwise_iff_getElem.mp hval.gates_disjoint i₁ i₂ hi₁ hi₂ hlt l₁ l₂ heq
  · exact List.pairwise_iff_getElem.mp hval.gates_disjoint i₂ i₁ hi₂ hi₁ hlt l₂ l₁ heq.symm

/-- Pad `sys` with two fresh non-slot variable letters `Sum.inr 0 ∈ V₁` and `Sum.inr 1 ∈ V₀`. -/
private def GateSystem.pad {A : Type*} [DecidableEq A] (sys : GateSystem A) :
    GateSystem (A ⊕ Fin 2) where
  p := Sum.inl sys.p
  q := Sum.inl sys.q
  V₁ := sys.V₁.image Sum.inl ∪ {Sum.inr 0}
  V₀ := sys.V₀.image Sum.inl ∪ {Sum.inr 1}
  gates := sys.gates.map (GateSpec.map Sum.inl)

private theorem GateSystem.pad_valid {A : Type*} [DecidableEq A]
    (sys : GateSystem A) (hval : sys.Valid) : sys.pad.Valid where
  p_mem := by simp [GateSystem.pad, hval.p_mem]
  q_mem := by simp [GateSystem.pad, hval.q_mem]
  sides_disjoint := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    simp only [GateSystem.pad, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx1 hx0
    rcases hx1 with ⟨a, ha1, rfl⟩ | rfl
    · rcases hx0 with ⟨b, hb0, heq⟩ | heq
      · exact Finset.disjoint_left.mp hval.sides_disjoint ha1 (Sum.inl.inj heq ▸ hb0)
      · cases heq
    · rcases hx0 with ⟨_, _, heq⟩ | heq <;> cases heq
  rows_valid := by
    intro g hg
    simp only [GateSystem.pad, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact hval.rows_valid g₀ hg₀
  letter_inj := by
    intro g hg a b heq
    simp only [GateSystem.pad, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact hval.letter_inj g₀ hg₀ (Sum.inl.inj heq)
  letter_disj_vars := by
    intro g hg l
    simp only [GateSystem.pad, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    have hd := hval.letter_disj_vars g₀ hg₀ l
    simp [GateSystem.pad, GateSpec.map, hd.1, hd.2]
  gates_disjoint := by
    rw [GateSystem.pad, List.pairwise_map]
    refine List.Pairwise.imp (fun h l₁ l₂ heq => ?_) hval.gates_disjoint
    exact h l₁ l₂ (Sum.inl.inj heq)
  slot_vars_side := by
    intro g hg i
    simp only [GateSystem.pad, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    have hs := hval.slot_vars_side g₀ hg₀ i
    simp only [GateSpec.map_slotVal, GateSpec.map_slotVar, GateSystem.pad, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton]
    split_ifs at hs ⊢
    · left; exact ⟨g₀.slotVar i, hs, rfl⟩
    · left; exact ⟨g₀.slotVar i, hs, rfl⟩

private theorem GateSystem.mem_pad_Q_iff {A : Type*} [DecidableEq A]
    (sys : GateSystem A) (hval : sys.Valid) {w : List A} :
    w.map Sum.inl ∈ sys.pad.Q ↔ w ∈ sys.Q := by
  have _ := hval
  constructor
  · intro hw
    simp only [GateSystem.Q, GateSystem.pad, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      Finset.mem_singleton, List.mem_toFinset, List.mem_flatMap, List.mem_map,
      List.mem_append] at hw
    rcases hw with (hnil | ⟨y, hy, hyw⟩) | ⟨g, ⟨g₀, hg₀, rfl⟩, hloc | hslot⟩
    · cases w with
      | nil => exact sys.mem_Q_nil
      | cons _ _ => simp at hnil
    · rcases hy with ⟨v, hv, rfl⟩ | rfl
      · have hwv : w = [v] := @list_map_inj A (A ⊕ Fin 2) Sum.inl (fun _ _ => Sum.inl.inj) _ _ (by simpa using hyw.symm)
        subst hwv
        simp [GateSystem.Q, hv]
      · cases w <;> simp at hyw
    · rw [GateSpec.map_localQWords] at hloc
      rcases List.mem_map.mp hloc with ⟨u, hu, huw⟩
      have hwu : w = u := @list_map_inj A (A ⊕ Fin 2) Sum.inl (fun _ _ => Sum.inl.inj) _ _ huw.symm
      subst hwu
      simp only [GateSystem.Q, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_append]
      right; exact ⟨g₀, hg₀, Or.inl hu⟩
    · rw [GateSpec.map_slotQWords] at hslot
      rcases List.mem_map.mp hslot with ⟨u, hu, huw⟩
      have hwu : w = u := @list_map_inj A (A ⊕ Fin 2) Sum.inl (fun _ _ => Sum.inl.inj) _ _ huw.symm
      subst hwu
      simp only [GateSystem.Q, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_append]
      right; exact ⟨g₀, hg₀, Or.inr hu⟩
  · intro hw
    simp only [GateSystem.Q, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset, List.mem_flatMap, List.mem_append] at hw
    rcases hw with (rfl | ⟨v, hv, rfl⟩) | ⟨g₀, hg₀, hloc | hslot⟩
    · exact sys.pad.mem_Q_nil
    · simp only [GateSystem.Q, GateSystem.pad, Finset.mem_union, Finset.mem_insert,
        Finset.mem_image, Finset.mem_singleton]
      left; right; exact ⟨Sum.inl v, Or.inl ⟨v, hv, rfl⟩, rfl⟩
    · simp only [GateSystem.Q, GateSystem.pad, Finset.mem_union, List.mem_toFinset,
        List.mem_flatMap, List.mem_map, List.mem_append]
      right; refine ⟨g₀.map Sum.inl, ⟨g₀, hg₀, rfl⟩, Or.inl ?_⟩
      rw [GateSpec.map_localQWords]
      exact List.mem_map.mpr ⟨w, hloc, rfl⟩
    · simp only [GateSystem.Q, GateSystem.pad, Finset.mem_union, List.mem_toFinset,
        List.mem_flatMap, List.mem_map, List.mem_append]
      right; refine ⟨g₀.map Sum.inl, ⟨g₀, hg₀, rfl⟩, Or.inr ?_⟩
      rw [GateSpec.map_slotQWords]
      exact List.mem_map.mpr ⟨w, hslot, rfl⟩

private theorem GateSystem.mem_pad_P₀_iff {A : Type*} [DecidableEq A]
    (sys : GateSystem A) {w : List A} :
    w.map Sum.inl ∈ sys.pad.P₀ ↔ w ∈ sys.P₀ := by
  constructor
  · intro hw
    simp only [GateSystem.P₀, GateSystem.pad, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      Finset.mem_singleton, List.mem_toFinset, List.mem_flatMap, List.mem_map,
      List.mem_append] at hw
    rcases hw with (hnil | ⟨y, hy, hyw⟩) | ⟨g, ⟨g₀, hg₀, rfl⟩, hloc | hslot⟩
    · cases w with
      | nil => exact sys.mem_P₀_nil
      | cons _ _ => simp at hnil
    · rcases hy with ⟨v, hv, rfl⟩ | rfl
      · have hwv : w = [v] := @list_map_inj A (A ⊕ Fin 2) Sum.inl (fun _ _ => Sum.inl.inj) _ _ (by simpa using hyw.symm)
        subst hwv
        simp [GateSystem.P₀, hv]
      · cases w <;> simp at hyw
    · rw [GateSpec.map_localPWords] at hloc
      rcases List.mem_map.mp hloc with ⟨u, hu, huw⟩
      have hwu : w = u := @list_map_inj A (A ⊕ Fin 2) Sum.inl (fun _ _ => Sum.inl.inj) _ _ huw.symm
      subst hwu
      simp only [GateSystem.P₀, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_append]
      right; exact ⟨g₀, hg₀, Or.inl hu⟩
    · rw [GateSpec.map_slotPWords] at hslot
      rcases List.mem_map.mp hslot with ⟨u, hu, huw⟩
      have hwu : w = u := @list_map_inj A (A ⊕ Fin 2) Sum.inl (fun _ _ => Sum.inl.inj) _ _ huw.symm
      subst hwu
      simp only [GateSystem.P₀, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_append]
      right; exact ⟨g₀, hg₀, Or.inr hu⟩
  · intro hw
    simp only [GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset, List.mem_flatMap, List.mem_append] at hw
    rcases hw with (rfl | ⟨v, hv, rfl⟩) | ⟨g₀, hg₀, hloc | hslot⟩
    · exact sys.pad.mem_P₀_nil
    · simp only [GateSystem.P₀, GateSystem.pad, Finset.mem_union, Finset.mem_insert,
        Finset.mem_image, Finset.mem_singleton]
      left; right; exact ⟨Sum.inl v, Or.inl ⟨v, hv, rfl⟩, rfl⟩
    · simp only [GateSystem.P₀, GateSystem.pad, Finset.mem_union, List.mem_toFinset,
        List.mem_flatMap, List.mem_map, List.mem_append]
      right; refine ⟨g₀.map Sum.inl, ⟨g₀, hg₀, rfl⟩, Or.inl ?_⟩
      rw [GateSpec.map_localPWords]
      exact List.mem_map.mpr ⟨w, hloc, rfl⟩
    · simp only [GateSystem.P₀, GateSystem.pad, Finset.mem_union, List.mem_toFinset,
        List.mem_flatMap, List.mem_map, List.mem_append]
      right; refine ⟨g₀.map Sum.inl, ⟨g₀, hg₀, rfl⟩, Or.inr ?_⟩
      rw [GateSpec.map_slotPWords]
      exact List.mem_map.mpr ⟨w, hslot, rfl⟩

private theorem GateSystem.extWordsFrom_pad_map {A : Type*} [DecidableEq A]
    (sys : GateSystem A) (u : List A) :
    sys.pad.extWordsFrom (u.map Sum.inl) = (sys.extWordsFrom u).map (List.map Sum.inl) := by
  simp only [GateSystem.extWordsFrom, GateSystem.pad, List.flatMap_map, List.map_flatMap]
  congr 1; funext g
  have hlast : (@bne (Option (A ⊕ Fin 2)) (@Option.instBEq (A ⊕ Fin 2) instBEqOfDecidableEq)
      ((u.map (@Sum.inl A (Fin 2))).getLast?)
      (some ((GateSpec.map (@Sum.inl A (Fin 2)) g).letter .c))) =
      (u.getLast? != some (g.letter .c)) := by
    rw [List.getLast?_map]
    cases u.getLast? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, GateSpec.map]
      change (!(@BEq.beq (A ⊕ Fin 2) instBEqOfDecidableEq (Sum.inl a) (Sum.inl (g.letter .c)))) =
        (!(a == g.letter .c))
      congr 1
      simp only [BEq.beq, Sum.inl.injEq]
  simp only [List.map_append]
  congr 1
  · rw [hlast]
    split_ifs
    · simp [List.map_map, List.map_append, List.map_replicate, Function.comp_def, GateSpec.map]
    · rfl
  · simp only [GateSpec.map]
    rw [List.map_flatMap]
    congr 1; funext i
    rcases g with ⟨b₁, b₂, b₃, x₁, x₂, x₃, glet⟩
    cases b₁ <;> cases b₂ <;> cases b₃ <;> fin_cases i <;>
      simp [GateSpec.slotVal, List.map_map, List.map_append, List.map_replicate, Function.comp_def]

private theorem GateSystem.mem_pad_P_iff {A : Type*} [DecidableEq A]
    (sys : GateSystem A) (hval : sys.Valid) {w : List A} :
    w.map Sum.inl ∈ sys.pad.P ↔ w ∈ sys.P := by
  have hval_pad := sys.pad_valid hval
  constructor
  · intro hw
    simp only [GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hw
    rcases hw with hw0 | ⟨u, huE, huext⟩
    · exact Finset.mem_union_left _ ((sys.mem_pad_P₀_iff).mp hw0)
    · rw [sys.pad.E_eq_localE hval_pad] at huE
      simp only [GateSystem.pad, List.mem_toFinset, List.mem_flatMap, List.mem_map] at huE
      rcases huE with ⟨g, ⟨g₀, hg₀, rfl⟩, hu_loc⟩
      rw [GateSpec.map_localEWords] at hu_loc
      rcases List.mem_map.mp hu_loc with ⟨u₀, hu₀, rfl⟩
      rw [sys.extWordsFrom_pad_map u₀] at huext
      rcases List.mem_map.mp huext with ⟨w₀, hw₀, hweq⟩
      have hww₀ : w = w₀ := @list_map_inj A (A ⊕ Fin 2) Sum.inl (fun _ _ => Sum.inl.inj) _ _ hweq.symm
      subst hww₀
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u₀, ?_, List.mem_toFinset.mpr hw₀⟩)
      rw [sys.E_eq_localE hval]
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g₀, hg₀, hu₀⟩)
  · intro hw
    simp only [GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hw
    rcases hw with hw0 | ⟨u, huE, huext⟩
    · exact Finset.mem_union_left _ ((sys.mem_pad_P₀_iff).mpr hw0)
    · rw [sys.E_eq_localE hval] at huE
      simp only [List.mem_toFinset, List.mem_flatMap] at huE
      rcases huE with ⟨g₀, hg₀, hu₀⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u.map Sum.inl, ?_, ?_⟩)
      · rw [sys.pad.E_eq_localE hval_pad]
        refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g₀.map Sum.inl, ?_, ?_⟩)
        · simp [GateSystem.pad]; exact ⟨g₀, hg₀, rfl⟩
        · rw [GateSpec.map_localEWords]; exact List.mem_map.mpr ⟨u, hu₀, rfl⟩
      · rw [sys.extWordsFrom_pad_map u, List.mem_toFinset]
        exact List.mem_map.mpr ⟨w, huext, rfl⟩

private theorem GateSystem.additiveSeries_pad_coeff {A : Type*} [Fintype A] [DecidableEq A]
    (sys : GateSystem A) (hval : sys.Valid) (w : List A) :
    (additiveSeries sys.pad.P sys.pad.Q).coeff (w.map Sum.inl) =
      (additiveSeries sys.P sys.Q).coeff w := by
  have hP : FPS.restrictRingHom Sum.inl (FPS.char (sys.pad.P : Set (List (A ⊕ Fin 2))) :
      FPS (A ⊕ Fin 2) ℤ) = FPS.char (sys.P : Set (List A)) := by
    ext u
    rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
    have hmem : u.map Sum.inl ∈ (sys.pad.P : Set (List (A ⊕ Fin 2))) ↔ u ∈ (sys.P : Set (List A)) :=
      sys.mem_pad_P_iff hval
    by_cases hu : u ∈ (sys.P : Set (List A))
    · simp [hu, hmem.mpr hu]
    · have hu' : u.map Sum.inl ∉ (sys.pad.P : Set (List (A ⊕ Fin 2))) := fun h => hu (hmem.mp h)
      simp [hu, hu']
  have hQ : FPS.restrictRingHom Sum.inl (FPS.char (sys.pad.Q : Set (List (A ⊕ Fin 2))) :
      FPS (A ⊕ Fin 2) ℤ) = FPS.char (sys.Q : Set (List A)) := by
    ext u
    rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
    have hmem : u.map Sum.inl ∈ (sys.pad.Q : Set (List (A ⊕ Fin 2))) ↔ u ∈ (sys.Q : Set (List A)) :=
      sys.mem_pad_Q_iff hval
    by_cases hu : u ∈ (sys.Q : Set (List A))
    · simp [hu, hmem.mpr hu]
    · have hu' : u.map Sum.inl ∉ (sys.pad.Q : Set (List (A ⊕ Fin 2))) := fun h => hu (hmem.mp h)
      simp [hu, hu']
  have hA : FPS.restrictRingHom Sum.inl (FPS.alpha (A ⊕ Fin 2) : FPS (A ⊕ Fin 2) ℤ) =
      FPS.alpha A := by
    ext u
    simp [FPS.restrictRingHom_coeff, FPS.alpha_coeff]
  have heq : FPS.restrictRingHom Sum.inl (additiveSeries sys.pad.P sys.pad.Q) =
      additiveSeries sys.P sys.Q := by
    unfold additiveSeries
    rw [map_add, map_one, map_mul, map_mul, map_sub, map_one, hP, hA, hQ]
  simpa [FPS.restrictRingHom_coeff] using congrArg (fun F : FPS A ℤ => F.coeff w) heq

private theorem GateSystem.mem_pad_D {A : Type*} [DecidableEq A]
    (sys : GateSystem A) {w : List A} (hw : w ∈ sys.D) :
    w.map Sum.inl ∈ sys.pad.D := by
  simp only [GateSystem.D, GateSystem.pad, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, List.mem_toFinset, List.mem_flatMap,
    List.mem_map] at hw ⊢
  rcases hw with ((rfl | rfl | rfl | rfl) | ⟨v, hv, rfl⟩) | ⟨g, hg, hgw⟩
  · left; left; left; rfl
  · left; left; right; left; rfl
  · left; left; right; right; left; rfl
  · left; left; right; right; right; rfl
  · left; right; refine ⟨Sum.inl v, ?_, rfl⟩
    rcases hv with hv1 | hv0
    · left; left; exact ⟨v, hv1, rfl⟩
    · right; left; exact ⟨v, hv0, rfl⟩
  · right; refine ⟨g.map Sum.inl, ⟨g, hg, rfl⟩, ?_⟩
    rw [GateSpec.map_clauseWordList]
    exact List.mem_map.mpr ⟨w, hgw, rfl⟩

/-! ### RGS Canonicalization and `profilesOfCount` Membership -/

private def posOf {α : Type*} [DecidableEq α] (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else posOf x ys + 1

private theorem posOf_lt_of_mem {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → posOf x l < l.length
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [posOf]
    split_ifs with heq
    · simp
    · rcases List.mem_cons.mp h with rfl | hys
      · exact absurd rfl heq
      · simp [Nat.succ_lt_succ (posOf_lt_of_mem hys)]

private theorem getElem?_posOf_of_mem {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → l[posOf x l]? = some x
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [posOf]
    split_ifs with heq
    · subst heq; simp
    · rcases List.mem_cons.mp h with rfl | hys
      · exact absurd rfl heq
      · simp [getElem?_posOf_of_mem hys]

private def rgsBuild {α : Type*} [DecidableEq α] :
    List α → List ℕ → List α → List α × List ℕ
  | seen, acc, [] => (seen, acc)
  | seen, acc, x :: rest =>
    if x ∈ seen then
      rgsBuild seen (acc ++ [posOf x seen]) rest
    else
      rgsBuild (seen ++ [x]) (acc ++ [seen.length]) rest

private theorem rgsPartitions_length :
    ∀ {n : ℕ} {l : List ℕ}, l ∈ rgsPartitions n → l.length = n
  | 0, l, hl => by simp [rgsPartitions] at hl; subst hl; rfl
  | n + 1, l, hl => by
    simp only [rgsPartitions, List.mem_flatMap, List.mem_map, List.mem_range] at hl
    rcases hl with ⟨pref, hpref, lbl, _, rfl⟩
    simp [rgsPartitions_length hpref]

private theorem rgsPartitions_append {n : ℕ} {pref : List ℕ} (hp : pref ∈ rgsPartitions n)
    {lbl : ℕ} (hlbl : lbl < if pref.isEmpty then 1 else pref.foldl max 0 + 2) :
    pref ++ [lbl] ∈ rgsPartitions (n + 1) := by
  simp only [rgsPartitions, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨pref, hp, lbl, hlbl, rfl⟩

private theorem getElem?_append_lt {α : Type*} {l₁ l₂ : List α} {k : ℕ} (hk : k < l₁.length) :
    (l₁ ++ l₂)[k]? = l₁[k]? :=
  List.getElem?_append_left hk

private theorem rgsBuild_aux {α : Type*} [DecidableEq α] :
    ∀ (rest seen origPref : List α) (acc : List ℕ),
      seen.Nodup →
      acc ∈ rgsPartitions origPref.length →
      (if acc.isEmpty then seen = [] else acc.foldl max 0 + 1 = seen.length) →
      (∀ v ∈ acc, v < seen.length) →
      (∀ y ∈ seen, y ∈ origPref) →
      acc.map (seen[·]?) = origPref.map some →
      let res := rgsBuild seen acc rest
      res.1.Nodup ∧
      res.2 ∈ rgsPartitions (origPref.length + rest.length) ∧
      res.2.length = origPref.length + rest.length ∧
      (∀ v ∈ res.2, v < res.1.length) ∧
      (∀ y ∈ res.1, y ∈ origPref ++ rest) ∧
      res.2.map (res.1[·]?) = (origPref ++ rest).map some
  | [], seen, origPref, acc, hnd, hpart, hmax, hlt, hmem, hmap => by
    have hlen : acc.length = origPref.length := rgsPartitions_length hpart
    refine ⟨hnd, ?_, ?_, hlt, ?_, ?_⟩
    · simpa [rgsBuild] using hpart
    · simpa [rgsBuild] using hlen
    · simpa [rgsBuild] using hmem
    · simpa [rgsBuild] using hmap
  | x :: rest, seen, origPref, acc, hnd, hpart, hmax, hlt, hmem, hmap => by
    dsimp only [rgsBuild]
    split_ifs with hx
    · have hpos_lt : posOf x seen < seen.length := posOf_lt_of_mem hx
      have hnot_empty : acc.isEmpty = false := by
        cases he : acc.isEmpty
        · rfl
        · rw [he] at hmax; simp only [↓reduceIte] at hmax; subst hmax; simp at hx
      have hmx_eq : acc.foldl max 0 + 1 = seen.length := by simpa [hnot_empty] using hmax
      have hbound : posOf x seen < if acc.isEmpty then 1 else acc.foldl max 0 + 2 := by
        simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]; omega
      have hpart' : acc ++ [posOf x seen] ∈ rgsPartitions (origPref ++ [x]).length := by
        simpa using rgsPartitions_append hpart hbound
      have hmax' : (if (acc ++ [posOf x seen]).isEmpty then seen = []
          else (acc ++ [posOf x seen]).foldl max 0 + 1 = seen.length) := by
        have hne : (acc ++ [posOf x seen]).isEmpty = false := by simp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        omega
      have hlt' : ∀ v ∈ acc ++ [posOf x seen], v < seen.length := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hlt v hv
        · simp at hv; subst hv; exact hpos_lt
      have hmem' : ∀ y ∈ seen, y ∈ origPref ++ [x] := fun y hy => List.mem_append_left _ (hmem y hy)
      have hmap' : (acc ++ [posOf x seen]).map (seen[·]?) = (origPref ++ [x]).map some := by
        simp [List.map_append, hmap, getElem?_posOf_of_mem hx]
      have ih := rgsBuild_aux rest seen (origPref ++ [x]) (acc ++ [posOf x seen])
        hnd hpart' hmax' hlt' hmem' hmap'
      have hlen_eq : origPref.length + (rest.length + 1) = (origPref ++ [x]).length + rest.length := by
        simp; omega
      simpa [hlen_eq, List.append_assoc] using ih
    · have hnd' : (seen ++ [x]).Nodup :=
        List.nodup_append.mpr ⟨hnd, List.nodup_singleton x, fun a ha b hb heq => by
          simp at hb; subst hb; subst heq; exact hx ha⟩
      have hbound : seen.length < if acc.isEmpty then 1 else acc.foldl max 0 + 2 := by
        cases he : acc.isEmpty
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hmax ⊢; omega
        · simp only [he, ↓reduceIte] at hmax ⊢; subst hmax; simp
      have hpart' : acc ++ [seen.length] ∈ rgsPartitions (origPref ++ [x]).length := by
        simpa using rgsPartitions_append hpart hbound
      have hmax' : (if (acc ++ [seen.length]).isEmpty then seen ++ [x] = []
          else (acc ++ [seen.length]).foldl max 0 + 1 = (seen ++ [x]).length) := by
        have hne : (acc ++ [seen.length]).isEmpty = false := by simp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.foldl_append, List.foldl_cons,
          List.foldl_nil, List.length_append, List.length_singleton]
        cases he : acc.isEmpty
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hmax; omega
        · simp only [he, ↓reduceIte] at hmax; subst hmax
          cases acc with
          | nil => simp
          | cons _ _ => simp at he
      have hlt' : ∀ v ∈ acc ++ [seen.length], v < (seen ++ [x]).length := by
        intro v hv
        simp only [List.length_append, List.length_singleton]
        rcases List.mem_append.mp hv with hv | hv
        · exact Nat.lt_trans (hlt v hv) (Nat.lt_succ_self _)
        · simp at hv; subst hv; exact Nat.lt_succ_self _
      have hmem' : ∀ y ∈ seen ++ [x], y ∈ origPref ++ [x] := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ (hmem y hy)
        · simp at hy; subst hy; exact List.mem_append_right _ (by simp)
      have hmap_pref : acc.map ((seen ++ [x])[·]?) = acc.map (seen[·]?) := by
        refine List.map_congr_left fun v hv => ?_
        exact getElem?_append_lt (hlt v hv)
      have hmap_last : (seen ++ [x])[seen.length]? = some x := by simp
      have hmap' : (acc ++ [seen.length]).map ((seen ++ [x])[·]?) = (origPref ++ [x]).map some := by
        simp [List.map_append, hmap_pref, hmap]
      have ih := rgsBuild_aux rest (seen ++ [x]) (origPref ++ [x]) (acc ++ [seen.length])
        hnd' hpart' hmax' hlt' hmem' hmap'
      have hlen_eq : origPref.length + (rest.length + 1) = (origPref ++ [x]).length + rest.length := by
        simp; omega
      simpa [hlen_eq, List.append_assoc] using ih

private theorem rgsBuild_spec {α : Type*} [DecidableEq α] (L : List α) :
    let res := rgsBuild [] [] L
    res.1.Nodup ∧
    res.2 ∈ rgsPartitions L.length ∧
    res.2.length = L.length ∧
    (∀ v ∈ res.2, v < res.1.length) ∧
    (∀ y ∈ res.1, y ∈ L) ∧
    res.2.map (res.1[·]?) = L.map some := by
  have h := rgsBuild_aux L [] [] [] List.nodup_nil (by simp [rgsPartitions])
    (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp)
  simpa using h

private def GateSpec.pVars {A : Type*} (g : GateSpec A) : List A :=
  (if g.b₁ then [g.x₁] else []) ++
  (if g.b₂ then [g.x₂] else []) ++
  (if g.b₃ then [g.x₃] else [])

private def GateSpec.qVars {A : Type*} (g : GateSpec A) : List A :=
  (if !g.b₁ then [g.x₁] else []) ++
  (if !g.b₂ then [g.x₂] else []) ++
  (if !g.b₃ then [g.x₃] else [])

private theorem mem_validNAERows_iff {b₁ b₂ b₃ : Bool} :
    (b₁, b₂, b₃) ∈ validNAERows ↔ validRowBool b₁ b₂ b₃ = true := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem mem_rowListsOfCount {rows : List (Bool × Bool × Bool)}
    (hrows : ∀ r ∈ rows, r ∈ validNAERows) :
    rows ∈ rowListsOfCount rows.length := by
  induction rows with
  | nil => simp [rowListsOfCount]
  | cons r rest ih =>
    simp only [List.length_cons, rowListsOfCount, List.mem_flatMap, List.mem_map]
    exact ⟨r, hrows r (by simp), rest, ih (fun x hx => hrows x (by simp [hx])), rfl⟩

private theorem pCnt_eq_flatMap_length {A : Type*} (G : List (GateSpec A)) :
    (G.map fun g => (g.b₁, g.b₂, g.b₃)).foldl
      (fun acc r => acc + (if r.1 then 1 else 0) + (if r.2.1 then 1 else 0) +
        (if r.2.2 then 1 else 0)) 0 = (G.flatMap GateSpec.pVars).length := by
  have hgen : ∀ (G' : List (GateSpec A)) (init : ℕ),
      (G'.map fun g => (g.b₁, g.b₂, g.b₃)).foldl
        (fun acc r => acc + (if r.1 then 1 else 0) + (if r.2.1 then 1 else 0) +
          (if r.2.2 then 1 else 0)) init =
        init + (G'.flatMap GateSpec.pVars).length := by
    intro G'
    induction G' with
    | nil => intro init; simp
    | cons g rest ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, List.flatMap_cons, List.length_append, ih,
        GateSpec.pVars]
      cases g.b₁ <;> cases g.b₂ <;> cases g.b₃ <;> simp <;> omega
  simpa using hgen G 0

private theorem qCnt_eq_flatMap_length {A : Type*} (G : List (GateSpec A)) :
    3 * (G.map fun g => (g.b₁, g.b₂, g.b₃)).length -
      (G.map fun g => (g.b₁, g.b₂, g.b₃)).foldl
        (fun acc r => acc + (if r.1 then 1 else 0) + (if r.2.1 then 1 else 0) +
          (if r.2.2 then 1 else 0)) 0 = (G.flatMap GateSpec.qVars).length := by
  rw [List.length_map, pCnt_eq_flatMap_length]
  have hsum : ∀ G' : List (GateSpec A),
      (G'.flatMap GateSpec.pVars).length + (G'.flatMap GateSpec.qVars).length = 3 * G'.length := by
    intro G'
    induction G' with
    | nil => simp
    | cons g rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, GateSpec.pVars,
        GateSpec.qVars]
      cases g.b₁ <;> cases g.b₂ <;> cases g.b₃ <;> simp at * <;> omega
  have hs := hsum G
  omega

private theorem assignAllSlots_length :
    ∀ (rows : List (Bool × Bool × Bool)) (ls rs : List ℕ),
      (assignAllSlots rows ls rs).length = rows.length
  | [], _, _ => rfl
  | r :: rest, ls, rs => by
    simp [assignAllSlots, assignAllSlots_length]

private theorem assignAllSlots_spec {A : Type*} (pReps qReps : List A) :
    ∀ (G : List (GateSpec A)) (ls rs : List ℕ),
      (∀ v ∈ ls, v < pReps.length) →
      (∀ v ∈ rs, v < qReps.length) →
      ls.map (pReps[·]?) = (G.flatMap GateSpec.pVars).map some →
      rs.map (qReps[·]?) = (G.flatMap GateSpec.qVars).map some →
      let gps := assignAllSlots (G.map fun g => (g.b₁, g.b₂, g.b₃)) ls rs
      gps.length = G.length ∧
      (∀ gp ∈ gps, (∀ v ∈ gp.pVars, v < pReps.length) ∧ (∀ v ∈ gp.qVars, v < qReps.length)) ∧
      (∀ k : ℕ, ∀ (hk : k < G.length),
        let g := G[k]
        let gp := gps[k]'(by rw [assignAllSlots_length, List.length_map]; exact hk)
        gp.b₁ = g.b₁ ∧ gp.b₂ = g.b₂ ∧ gp.b₃ = g.b₃ ∧
        (if gp.b₁ then pReps[gp.v₁]? else qReps[gp.v₁]?) = some g.x₁ ∧
        (if gp.b₂ then pReps[gp.v₂]? else qReps[gp.v₂]?) = some g.x₂ ∧
        (if gp.b₃ then pReps[gp.v₃]? else qReps[gp.v₃]?) = some g.x₃)
  | [], ls, rs, _, _, _, _ => by
    simp [assignAllSlots]
  | g :: rest, ls, rs, hls_lt, hrs_lt, hls_map, hrs_map => by
    rcases g with ⟨gb1, gb2, gb3, gx1, gx2, gx3, glet⟩
    simp only [List.map_cons, assignAllSlots]
    cases gb1 <;> cases gb2 <;> cases gb3 <;>
      simp only [GateSpec.pVars, GateSpec.qVars, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.flatMap_cons,
        List.map_append, List.map_cons, List.map_nil] at hls_map hrs_map
    · -- f, f, f
      rcases rs with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, rs⟩⟩⟩ <;> try simp at hrs_map
      simp only [assignRowSlots]
      obtain ⟨hr₁, hr₂, hr₃, hrs_rest⟩ := by simpa [List.cons.injEq] using hrs_map
      have hlt_r₁ : r₁ < qReps.length := hrs_lt r₁ (by simp)
      have hlt_r₂ : r₂ < qReps.length := hrs_lt r₂ (by simp)
      have hlt_r₃ : r₃ < qReps.length := hrs_lt r₃ (by simp)
      have hrs_lt' : ∀ v ∈ rs, v < qReps.length := fun v hv => hrs_lt v (by simp [hv])
      obtain ⟨hlen, hmem_v, hk⟩ := assignAllSlots_spec pReps qReps rest ls rs hls_lt hrs_lt'
        hls_map (by simpa using hrs_rest)
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro gp hgp
        rcases List.mem_cons.mp hgp with rfl | hrest
        · refine ⟨fun v hv => by simp [GateProfile.pVars] at hv,
            fun v hv => by simp [GateProfile.qVars] at hv; rcases hv with rfl | rfl | rfl <;> assumption⟩
        · exact hmem_v gp hrest
      · intro k hlt
        cases k with
        | zero => simp [hr₁, hr₂, hr₃]
        | succ k => simp only [List.getElem_cons_succ]; exact hk k (Nat.lt_of_succ_lt_succ hlt)
    · -- f, f, t
      rcases ls with _ | ⟨l₁, ls⟩ <;> try simp at hls_map
      rcases rs with _ | ⟨r₁, _ | ⟨r₂, rs⟩⟩ <;> try simp at hrs_map
      simp only [assignRowSlots]
      obtain ⟨hl₁, hls_rest⟩ := by simpa [List.cons.injEq] using hls_map
      obtain ⟨hr₁, hr₂, hrs_rest⟩ := by simpa [List.cons.injEq] using hrs_map
      have hlt_l₁ : l₁ < pReps.length := hls_lt l₁ (by simp)
      have hlt_r₁ : r₁ < qReps.length := hrs_lt r₁ (by simp)
      have hlt_r₂ : r₂ < qReps.length := hrs_lt r₂ (by simp)
      obtain ⟨hlen, hmem_v, hk⟩ := assignAllSlots_spec pReps qReps rest ls rs
        (fun v hv => hls_lt v (by simp [hv])) (fun v hv => hrs_lt v (by simp [hv]))
        hls_rest hrs_rest
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro gp hgp
        rcases List.mem_cons.mp hgp with rfl | hrest
        · refine ⟨fun v hv => by simp [GateProfile.pVars] at hv; subst hv; exact hlt_l₁,
            fun v hv => by simp [GateProfile.qVars] at hv; rcases hv with rfl | rfl <;> assumption⟩
        · exact hmem_v gp hrest
      · intro k hlt
        cases k with
        | zero => simp [hl₁, hr₁, hr₂]
        | succ k => simp only [List.getElem_cons_succ]; exact hk k (Nat.lt_of_succ_lt_succ hlt)
    · -- f, t, f
      rcases ls with _ | ⟨l₁, ls⟩ <;> try simp at hls_map
      rcases rs with _ | ⟨r₁, _ | ⟨r₂, rs⟩⟩ <;> try simp at hrs_map
      simp only [assignRowSlots]
      obtain ⟨hl₁, hls_rest⟩ := by simpa [List.cons.injEq] using hls_map
      obtain ⟨hr₁, hr₂, hrs_rest⟩ := by simpa [List.cons.injEq] using hrs_map
      have hlt_l₁ : l₁ < pReps.length := hls_lt l₁ (by simp)
      have hlt_r₁ : r₁ < qReps.length := hrs_lt r₁ (by simp)
      have hlt_r₂ : r₂ < qReps.length := hrs_lt r₂ (by simp)
      obtain ⟨hlen, hmem_v, hk⟩ := assignAllSlots_spec pReps qReps rest ls rs
        (fun v hv => hls_lt v (by simp [hv])) (fun v hv => hrs_lt v (by simp [hv]))
        hls_rest hrs_rest
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro gp hgp
        rcases List.mem_cons.mp hgp with rfl | hrest
        · refine ⟨fun v hv => by simp [GateProfile.pVars] at hv; subst hv; exact hlt_l₁,
            fun v hv => by simp [GateProfile.qVars] at hv; rcases hv with rfl | rfl <;> assumption⟩
        · exact hmem_v gp hrest
      · intro k hlt
        cases k with
        | zero => simp [hl₁, hr₁, hr₂]
        | succ k => simp only [List.getElem_cons_succ]; exact hk k (Nat.lt_of_succ_lt_succ hlt)
    · -- f, t, t
      rcases ls with _ | ⟨l₁, _ | ⟨l₂, ls⟩⟩ <;> try simp at hls_map
      rcases rs with _ | ⟨r₁, rs⟩ <;> try simp at hrs_map
      simp only [assignRowSlots]
      obtain ⟨hl₁, hl₂, hls_rest⟩ := by simpa [List.cons.injEq] using hls_map
      obtain ⟨hr₁, hrs_rest⟩ := by simpa [List.cons.injEq] using hrs_map
      have hlt_l₁ : l₁ < pReps.length := hls_lt l₁ (by simp)
      have hlt_l₂ : l₂ < pReps.length := hls_lt l₂ (by simp)
      have hlt_r₁ : r₁ < qReps.length := hrs_lt r₁ (by simp)
      obtain ⟨hlen, hmem_v, hk⟩ := assignAllSlots_spec pReps qReps rest ls rs
        (fun v hv => hls_lt v (by simp [hv])) (fun v hv => hrs_lt v (by simp [hv]))
        hls_rest hrs_rest
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro gp hgp
        rcases List.mem_cons.mp hgp with rfl | hrest
        · refine ⟨fun v hv => by simp [GateProfile.pVars] at hv; rcases hv with rfl | rfl <;> assumption,
            fun v hv => by simp [GateProfile.qVars] at hv; subst hv; exact hlt_r₁⟩
        · exact hmem_v gp hrest
      · intro k hlt
        cases k with
        | zero => simp [hl₁, hl₂, hr₁]
        | succ k => simp only [List.getElem_cons_succ]; exact hk k (Nat.lt_of_succ_lt_succ hlt)
    · -- t, f, f
      rcases ls with _ | ⟨l₁, ls⟩ <;> try simp at hls_map
      rcases rs with _ | ⟨r₁, _ | ⟨r₂, rs⟩⟩ <;> try simp at hrs_map
      simp only [assignRowSlots]
      obtain ⟨hl₁, hls_rest⟩ := by simpa [List.cons.injEq] using hls_map
      obtain ⟨hr₁, hr₂, hrs_rest⟩ := by simpa [List.cons.injEq] using hrs_map
      have hlt_l₁ : l₁ < pReps.length := hls_lt l₁ (by simp)
      have hlt_r₁ : r₁ < qReps.length := hrs_lt r₁ (by simp)
      have hlt_r₂ : r₂ < qReps.length := hrs_lt r₂ (by simp)
      obtain ⟨hlen, hmem_v, hk⟩ := assignAllSlots_spec pReps qReps rest ls rs
        (fun v hv => hls_lt v (by simp [hv])) (fun v hv => hrs_lt v (by simp [hv]))
        hls_rest hrs_rest
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro gp hgp
        rcases List.mem_cons.mp hgp with rfl | hrest
        · refine ⟨fun v hv => by simp [GateProfile.pVars] at hv; subst hv; exact hlt_l₁,
            fun v hv => by simp [GateProfile.qVars] at hv; rcases hv with rfl | rfl <;> assumption⟩
        · exact hmem_v gp hrest
      · intro k hlt
        cases k with
        | zero => simp [hl₁, hr₁, hr₂]
        | succ k => simp only [List.getElem_cons_succ]; exact hk k (Nat.lt_of_succ_lt_succ hlt)
    · -- t, f, t
      rcases ls with _ | ⟨l₁, _ | ⟨l₂, ls⟩⟩ <;> try simp at hls_map
      rcases rs with _ | ⟨r₁, rs⟩ <;> try simp at hrs_map
      simp only [assignRowSlots]
      obtain ⟨hl₁, hl₂, hls_rest⟩ := by simpa [List.cons.injEq] using hls_map
      obtain ⟨hr₁, hrs_rest⟩ := by simpa [List.cons.injEq] using hrs_map
      have hlt_l₁ : l₁ < pReps.length := hls_lt l₁ (by simp)
      have hlt_l₂ : l₂ < pReps.length := hls_lt l₂ (by simp)
      have hlt_r₁ : r₁ < qReps.length := hrs_lt r₁ (by simp)
      obtain ⟨hlen, hmem_v, hk⟩ := assignAllSlots_spec pReps qReps rest ls rs
        (fun v hv => hls_lt v (by simp [hv])) (fun v hv => hrs_lt v (by simp [hv]))
        hls_rest hrs_rest
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro gp hgp
        rcases List.mem_cons.mp hgp with rfl | hrest
        · refine ⟨fun v hv => by simp [GateProfile.pVars] at hv; rcases hv with rfl | rfl <;> assumption,
            fun v hv => by simp [GateProfile.qVars] at hv; subst hv; exact hlt_r₁⟩
        · exact hmem_v gp hrest
      · intro k hlt
        cases k with
        | zero => simp [hl₁, hl₂, hr₁]
        | succ k => simp only [List.getElem_cons_succ]; exact hk k (Nat.lt_of_succ_lt_succ hlt)
    · -- t, t, f
      rcases ls with _ | ⟨l₁, _ | ⟨l₂, ls⟩⟩ <;> try simp at hls_map
      rcases rs with _ | ⟨r₁, rs⟩ <;> try simp at hrs_map
      simp only [assignRowSlots]
      obtain ⟨hl₁, hl₂, hls_rest⟩ := by simpa [List.cons.injEq] using hls_map
      obtain ⟨hr₁, hrs_rest⟩ := by simpa [List.cons.injEq] using hrs_map
      have hlt_l₁ : l₁ < pReps.length := hls_lt l₁ (by simp)
      have hlt_l₂ : l₂ < pReps.length := hls_lt l₂ (by simp)
      have hlt_r₁ : r₁ < qReps.length := hrs_lt r₁ (by simp)
      obtain ⟨hlen, hmem_v, hk⟩ := assignAllSlots_spec pReps qReps rest ls rs
        (fun v hv => hls_lt v (by simp [hv])) (fun v hv => hrs_lt v (by simp [hv]))
        hls_rest hrs_rest
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro gp hgp
        rcases List.mem_cons.mp hgp with rfl | hrest
        · refine ⟨fun v hv => by simp [GateProfile.pVars] at hv; rcases hv with rfl | rfl <;> assumption,
            fun v hv => by simp [GateProfile.qVars] at hv; subst hv; exact hlt_r₁⟩
        · exact hmem_v gp hrest
      · intro k hlt
        cases k with
        | zero => simp [hl₁, hl₂, hr₁]
        | succ k => simp only [List.getElem_cons_succ]; exact hk k (Nat.lt_of_succ_lt_succ hlt)
    · -- t, t, t
      rcases ls with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, ls⟩⟩⟩ <;> try simp at hls_map
      simp only [assignRowSlots]
      obtain ⟨hl₁, hl₂, hl₃, hls_rest⟩ := by simpa [List.cons.injEq] using hls_map
      have hlt_l₁ : l₁ < pReps.length := hls_lt l₁ (by simp)
      have hlt_l₂ : l₂ < pReps.length := hls_lt l₂ (by simp)
      have hlt_l₃ : l₃ < pReps.length := hls_lt l₃ (by simp)
      obtain ⟨hlen, hmem_v, hk⟩ := assignAllSlots_spec pReps qReps rest ls rs
        (fun v hv => hls_lt v (by simp [hv])) hrs_lt hls_rest hrs_map
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro gp hgp
        rcases List.mem_cons.mp hgp with rfl | hrest
        · refine ⟨fun v hv => by simp [GateProfile.pVars] at hv; rcases hv with rfl | rfl | rfl <;> assumption,
            fun v hv => by simp [GateProfile.qVars] at hv⟩
        · exact hmem_v gp hrest
      · intro k hlt
        cases k with
        | zero => simp [hl₁, hl₂, hl₃]
        | succ k => simp only [List.getElem_cons_succ]; exact hk k (Nat.lt_of_succ_lt_succ hlt)

private theorem foldl_max_succ_le_of_forall :
    ∀ (L : List ℕ) (init bound : ℕ), init ≤ bound → (∀ v ∈ L, v < bound) →
      L.foldl (fun acc v => max acc (v + 1)) init ≤ bound
  | [], _, _, hi, _ => hi
  | v :: rest, init, bound, hi, hv => by
    simp only [List.foldl_cons]
    refine foldl_max_succ_le_of_forall rest (max init (v + 1)) bound
      (max_le hi (hv v (by simp))) (fun x hx => hv x (by simp [hx]))

private def localGateLetterOfNat : ℕ → LocalGateLetter
  | 0 => .c
  | 1 => .s
  | 2 => .t
  | 3 => .l1
  | 4 => .l2
  | 5 => .l3
  | 6 => .r1
  | 7 => .r2
  | _ => .r3

@[simp]
private theorem localGateLetterOfNat_toNat (l : LocalGateLetter) :
    localGateLetterOfNat l.toNat = l := by
  cases l <;> rfl

private theorem toNat_localGateLetterOfNat {n : ℕ} (hn : n < 9) :
    (localGateLetterOfNat n).toNat = n := by
  interval_cases n <;> rfl

private theorem listEnumFrom_length {α : Type*} :
    ∀ (L : List α) (idx : ℕ), (listEnumFrom idx L).length = L.length
  | [], _ => rfl
  | _ :: rest, idx => by simp [listEnumFrom, listEnumFrom_length rest (idx + 1)]

private theorem listEnumFrom_getElem {α : Type*} :
    ∀ (L : List α) (idx k : ℕ) (hk : k < L.length),
      (listEnumFrom idx L)[k]'(by rw [listEnumFrom_length]; exact hk) = (idx + k, L[k])
  | [], _, k, hk => by simp at hk
  | a :: rest, idx, 0, _ => rfl
  | a :: rest, idx, k + 1, hk => by
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    have hstep : (listEnumFrom idx (a :: rest))[k + 1]'(by rw [listEnumFrom_length]; exact hk) =
        (listEnumFrom (idx + 1) rest)[k]'(by rw [listEnumFrom_length]; exact hk') := rfl
    rw [hstep, listEnumFrom_getElem rest (idx + 1) k hk']
    simp only [List.getElem_cons_succ]
    congr 1
    omega

private theorem localGateLetter_toNat_lt9 (l : LocalGateLetter) : l.toNat < 9 := by
  cases l <;> decide

private theorem localEWords_len_ge_six' {A : Type*} {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localEWords) : 6 ≤ w.length := by
  simp only [GateSpec.localEWords, List.mem_map] at hw
  rcases hw with ⟨u, hu, rfl⟩
  rw [List.length_map]
  cases hb1 : g.b₁ <;> cases hb2 : g.b₂ <;> cases hb3 : g.b₃ <;>
    simp only [hb1, hb2, hb3, rowLocalE, List.mem_cons, List.mem_nil_iff, or_false] at hu <;>
    rcases hu with rfl | rfl | rfl <;> simp

private theorem localEWords_subset_gateRange' {A : Type*} {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localEWords) : ∀ a ∈ w, ∃ l : LocalGateLetter, g.letter l = a := by
  simp only [GateSpec.localEWords, List.mem_map] at hw
  rcases hw with ⟨u, _, rfl⟩
  intro a ha
  rcases List.mem_map.mp ha with ⟨l, _, rfl⟩
  exact ⟨l, rfl⟩

private theorem foldl_max_succ_ge' :
    ∀ (L : List ℕ) (x : ℕ), x ≤ L.foldl (fun acc v => max acc (v + 1)) x
  | [], _ => le_rfl
  | a :: rest, x => by
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (foldl_max_succ_ge' rest (max x (a + 1)))

private theorem foldl_max_succ_lt' :
    ∀ (L : List ℕ) (init v : ℕ), v ∈ L →
      v < L.foldl (fun acc x => max acc (x + 1)) init
  | [], _, _, h => by simp at h
  | a :: rest, init, v, h => by
    simp only [List.foldl_cons, List.mem_cons] at h ⊢
    rcases h with rfl | hrest
    · exact lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_trans (le_max_right _ _) (foldl_max_succ_ge' rest (max init (v + 1))))
    · exact foldl_max_succ_lt' rest _ v hrest

private theorem gateProfile_v_lt' (prof : ProfileSpec) {g : GateProfile} (hg : g ∈ prof.gates) :
    (if g.b₁ then g.v₁ < prof.pClassCount else g.v₁ < prof.qClassCount) ∧
    (if g.b₂ then g.v₂ < prof.pClassCount else g.v₂ < prof.qClassCount) ∧
    (if g.b₃ then g.v₃ < prof.pClassCount else g.v₃ < prof.qClassCount) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hb : g.b₁
    · exact foldl_max_succ_lt' _ 0 g.v₁ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.qVars, hb]⟩)
    · exact foldl_max_succ_lt' _ 0 g.v₁ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.pVars, hb]⟩)
  · cases hb : g.b₂
    · exact foldl_max_succ_lt' _ 0 g.v₂ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.qVars, hb]⟩)
    · exact foldl_max_succ_lt' _ 0 g.v₂ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.pVars, hb]⟩)
  · cases hb : g.b₃
    · exact foldl_max_succ_lt' _ 0 g.v₃ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.qVars, hb]⟩)
    · exact foldl_max_succ_lt' _ 0 g.v₃ (List.mem_flatMap.mpr ⟨g, hg, by simp [GateProfile.pVars, hb]⟩)

private theorem profileSpec_toFin_val (prof : ProfileSpec) {k : ℕ} (hk : k < prof.alphabetSize) :
    (prof.toFin k).val = k := by
  simp [ProfileSpec.toFin, hk]

private theorem GateSystem.additiveSeries_coeff_map_of_iso {A' B : Type*}
    [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (profSys : GateSystem A') (hprof_val : profSys.Valid)
    (sys : GateSystem B) (hval : sys.Valid)
    (φ : A' → B) (hφ_inj : Function.Injective φ)
    (G : List (GateSpec B)) (hG_sub : ∀ g ∈ G, g ∈ sys.gates)
    (hgates_map : profSys.gates.map (GateSpec.map φ) = G)
    (hV1_iff : ∀ x : A', φ x ∈ sys.V₁ ↔ x ∈ profSys.V₁)
    (hV0_iff : ∀ x : A', φ x ∈ sys.V₀ ↔ x ∈ profSys.V₀)
    (hgate_preimage : ∀ {g : GateSpec B}, g ∈ sys.gates →
      ∀ {l : LocalGateLetter} {x : A'}, φ x = g.letter l →
      ∃ g_loc ∈ profSys.gates, g_loc.map φ = g) :
    ∀ w_loc : List A',
      (additiveSeries sys.P sys.Q).coeff (w_loc.map φ) =
        (additiveSeries profSys.P profSys.Q).coeff w_loc := by
  have hV1_sub : ∀ x ∈ profSys.V₁, φ x ∈ sys.V₁ := fun x hx => (hV1_iff x).mpr hx
  have hV0_sub : ∀ x ∈ profSys.V₀, φ x ∈ sys.V₀ := fun x hx => (hV0_iff x).mpr hx
  have hQ_iff : ∀ u : List A', u.map φ ∈ sys.Q ↔ u ∈ profSys.Q := by
    intro u
    constructor
    · intro hu
      simp only [GateSystem.Q, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        List.mem_toFinset, List.mem_flatMap, List.mem_append] at hu
      rcases hu with (hnil | ⟨v, hv0, hvu⟩) | ⟨g, hg, hloc | hslot⟩
      · cases u with
        | nil => exact profSys.mem_Q_nil
        | cons _ _ => simp at hnil
      · cases u with
        | nil => simp at hvu
        | cons x rest =>
          cases rest with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvu
            have hx0 : x ∈ profSys.V₀ := (hV0_iff x).mp (hvu.symm ▸ hv0)
            simp [GateSystem.Q, hx0]
          | cons _ _ => simp at hvu
      · by_cases hu_nil : u = []
        · subst hu_nil; exact profSys.mem_Q_nil
        · have hne_map : u.map φ ≠ [] := by simp [hu_nil]
          rcases nonempty_localQWords_contains_gateLetter hloc hne_map with ⟨l, hl⟩
          rcases List.mem_map.mp hl with ⟨x, _, hx_eq⟩
          rcases hgate_preimage hg hx_eq with ⟨g_loc, hg_loc, rfl⟩
          rw [GateSpec.map_localQWords, List.mem_map] at hloc
          rcases hloc with ⟨u₀, hu₀, hueq⟩
          have hu_eq : u = u₀ := list_map_inj hφ_inj hueq.symm
          subst hu_eq
          simp only [GateSystem.Q, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
            List.mem_append]
          right; exact ⟨g_loc, hg_loc, Or.inl hu₀⟩
      · rcases slotQWords_contains_gateLetter hslot with ⟨l, hl⟩
        rcases List.mem_map.mp hl with ⟨x, _, hx_eq⟩
        rcases hgate_preimage hg hx_eq with ⟨g_loc, hg_loc, rfl⟩
        rw [GateSpec.map_slotQWords, List.mem_map] at hslot
        rcases hslot with ⟨u₀, hu₀, hueq⟩
        have hu_eq : u = u₀ := list_map_inj hφ_inj hueq.symm
        subst hu_eq
        simp only [GateSystem.Q, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_append]
        right; exact ⟨g_loc, hg_loc, Or.inr hu₀⟩
    · intro hu
      simp only [GateSystem.Q, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        List.mem_toFinset, List.mem_flatMap, List.mem_append] at hu
      rcases hu with (rfl | ⟨x, hx0, rfl⟩) | ⟨g_loc, hg_loc, hloc | hslot⟩
      · exact sys.mem_Q_nil
      · simp [GateSystem.Q, hV0_sub x hx0]
      · have hg_G : g_loc.map φ ∈ G := hgates_map ▸ List.mem_map_of_mem hg_loc
        simp only [GateSystem.Q, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_append]
        right; refine ⟨g_loc.map φ, hG_sub _ hg_G, Or.inl ?_⟩
        rw [GateSpec.map_localQWords]
        exact List.mem_map_of_mem hloc
      · have hg_G : g_loc.map φ ∈ G := hgates_map ▸ List.mem_map_of_mem hg_loc
        simp only [GateSystem.Q, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_append]
        right; refine ⟨g_loc.map φ, hG_sub _ hg_G, Or.inr ?_⟩
        rw [GateSpec.map_slotQWords]
        exact List.mem_map_of_mem hslot
  have hP₀_iff : ∀ u : List A', u.map φ ∈ sys.P₀ ↔ u ∈ profSys.P₀ := by
    intro u
    constructor
    · intro hu
      simp only [GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        List.mem_toFinset, List.mem_flatMap, List.mem_append] at hu
      rcases hu with (hnil | ⟨v, hv1, hvu⟩) | ⟨g, hg, hloc | hslot⟩
      · cases u with
        | nil => exact profSys.mem_P₀_nil
        | cons _ _ => simp at hnil
      · cases u with
        | nil => simp at hvu
        | cons x rest =>
          cases rest with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvu
            have hx1 : x ∈ profSys.V₁ := (hV1_iff x).mp (hvu.symm ▸ hv1)
            simp [GateSystem.P₀, hx1]
          | cons _ _ => simp at hvu
      · by_cases hu_nil : u = []
        · subst hu_nil; exact profSys.mem_P₀_nil
        · have hne_map : u.map φ ≠ [] := by simp [hu_nil]
          rcases nonempty_localPWords_contains_gateLetter hloc hne_map with ⟨l, hl⟩
          rcases List.mem_map.mp hl with ⟨x, _, hx_eq⟩
          rcases hgate_preimage hg hx_eq with ⟨g_loc, hg_loc, rfl⟩
          rw [GateSpec.map_localPWords, List.mem_map] at hloc
          rcases hloc with ⟨u₀, hu₀, hueq⟩
          have hu_eq : u = u₀ := list_map_inj hφ_inj hueq.symm
          subst hu_eq
          simp only [GateSystem.P₀, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
            List.mem_append]
          right; exact ⟨g_loc, hg_loc, Or.inl hu₀⟩
      · rcases slotPWords_contains_gateLetter hslot with ⟨l, hl⟩
        rcases List.mem_map.mp hl with ⟨x, _, hx_eq⟩
        rcases hgate_preimage hg hx_eq with ⟨g_loc, hg_loc, rfl⟩
        rw [GateSpec.map_slotPWords, List.mem_map] at hslot
        rcases hslot with ⟨u₀, hu₀, hueq⟩
        have hu_eq : u = u₀ := list_map_inj hφ_inj hueq.symm
        subst hu_eq
        simp only [GateSystem.P₀, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_append]
        right; exact ⟨g_loc, hg_loc, Or.inr hu₀⟩
    · intro hu
      simp only [GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        List.mem_toFinset, List.mem_flatMap, List.mem_append] at hu
      rcases hu with (rfl | ⟨x, hx1, rfl⟩) | ⟨g_loc, hg_loc, hloc | hslot⟩
      · exact sys.mem_P₀_nil
      · simp [GateSystem.P₀, hV1_sub x hx1]
      · have hg_G : g_loc.map φ ∈ G := hgates_map ▸ List.mem_map_of_mem hg_loc
        simp only [GateSystem.P₀, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_append]
        right; refine ⟨g_loc.map φ, hG_sub _ hg_G, Or.inl ?_⟩
        rw [GateSpec.map_localPWords]
        exact List.mem_map_of_mem hloc
      · have hg_G : g_loc.map φ ∈ G := hgates_map ▸ List.mem_map_of_mem hg_loc
        simp only [GateSystem.P₀, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_append]
        right; refine ⟨g_loc.map φ, hG_sub _ hg_G, Or.inr ?_⟩
        rw [GateSpec.map_slotPWords]
        exact List.mem_map_of_mem hslot
  have hP_iff : ∀ u : List A', u.map φ ∈ sys.P ↔ u ∈ profSys.P := by
    intro u
    constructor
    · intro hu
      simp only [GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hu
      rcases hu with hu0 | ⟨e, heE, huext⟩
      · exact Finset.mem_union_left _ ((hP₀_iff u).mp hu0)
      · rw [sys.E_eq_localE hval] at heE
        simp only [List.mem_toFinset, List.mem_flatMap] at heE
        rcases heE with ⟨g₁, hg₁, he_loc⟩
        simp only [GateSystem.extWordsFrom, List.mem_flatMap] at huext
        rcases huext with ⟨g₂, hg₂, hu_g2⟩
        have he_ne : e ≠ [] := by
          intro hnil
          have hlen := localEWords_len_ge_six' he_loc
          simp [hnil] at hlen
        have hg2_G : ∃ g₂_loc ∈ profSys.gates, g₂_loc.map φ = g₂ := by
          have hmem_suf : ∃ l₂ : LocalGateLetter, g₂.letter l₂ ∈ u.map φ := by
            rcases List.mem_append.mp hu_g2 with he1 | hi
            · by_cases hcond : (e.getLast? != some (g₂.letter .c)) = true
              · simp only [hcond, ↓reduceIte, List.mem_map, List.mem_range] at he1
                rcases he1 with ⟨k, _, hweq⟩
                refine ⟨.c, ?_⟩
                rw [← hweq]; simp
              · simp [hcond] at he1
            · rcases List.mem_flatMap.mp hi with ⟨i, _, hi⟩
              by_cases hcond : (!g₂.slotVal i) = true
              · simp only [hcond, ↓reduceIte, List.mem_map, List.mem_range] at hi
                rcases hi with ⟨t, _, hweq⟩
                refine ⟨GateSpec.slotL i, ?_⟩
                rw [← hweq]; simp
              · simp [hcond] at hi
          rcases hmem_suf with ⟨l₂, hl₂⟩
          rcases List.mem_map.mp hl₂ with ⟨x, _, hx_eq⟩
          exact hgate_preimage hg₂ hx_eq
        have hg1_G : ∃ g₁_loc ∈ profSys.gates, g₁_loc.map φ = g₁ := by
          have he_pos : 0 < e.length := List.length_pos_of_ne_nil he_ne
          have h0_mem : e[0] ∈ e := List.getElem_mem he_pos
          rcases localEWords_subset_gateRange' he_loc _ h0_mem with ⟨l₁, hl₁⟩
          have hu_mem : e[0] ∈ u.map φ := by
            rcases List.mem_append.mp hu_g2 with he1 | hi
            · by_cases hcond : (e.getLast? != some (g₂.letter .c)) = true
              · simp only [hcond, ↓reduceIte, List.mem_map, List.mem_range] at he1
                rcases he1 with ⟨k, _, hweq⟩
                rw [← hweq]; exact List.mem_append_left _ h0_mem
              · simp [hcond] at he1
            · rcases List.mem_flatMap.mp hi with ⟨i, _, hi⟩
              by_cases hcond : (!g₂.slotVal i) = true
              · simp only [hcond, ↓reduceIte, List.mem_map, List.mem_range] at hi
                rcases hi with ⟨t, _, hweq⟩
                rw [← hweq, List.append_assoc]; exact List.mem_append_left _ h0_mem
              · simp [hcond] at hi
          rcases List.mem_map.mp hu_mem with ⟨x, _, hx_eq⟩
          exact hgate_preimage hg₁ (hx_eq.trans hl₁.symm)
        rcases hg1_G with ⟨g₁_loc, hg₁_loc, rfl⟩
        rcases hg2_G with ⟨g₂_loc, hg₂_loc, rfl⟩
        rw [GateSpec.map_localEWords, List.mem_map] at he_loc
        rcases he_loc with ⟨e_loc, he_loc_mem, rfl⟩
        have he_loc_E : e_loc ∈ profSys.E := by
          rw [profSys.E_eq_localE hprof_val]
          exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g₁_loc, hg₁_loc, he_loc_mem⟩)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e_loc, he_loc_E, ?_⟩)
        simp only [List.mem_toFinset, GateSystem.extWordsFrom, List.mem_flatMap]
        refine ⟨g₂_loc, hg₂_loc, ?_⟩
        have hlast : ((e_loc.map φ).getLast? != some ((g₂_loc.map φ).letter .c)) =
            (e_loc.getLast? != some (g₂_loc.letter .c)) := by
          rw [List.getLast?_map]
          cases e_loc.getLast? with
          | none => rfl
          | some a =>
            apply Bool.eq_iff_iff.mpr
            simp [bne_iff_ne, GateSpec.map, hφ_inj.eq_iff]
        rcases List.mem_append.mp hu_g2 with he1 | hi
        · apply List.mem_append_left
          rw [hlast] at he1
          by_cases hcond : (e_loc.getLast? != some (g₂_loc.letter .c)) = true
          · simp only [hcond, ↓reduceIte, List.mem_map, List.mem_range] at he1 ⊢
            rcases he1 with ⟨k, hk, hweq⟩
            refine ⟨k, hk, list_map_inj hφ_inj ?_⟩
            simpa [List.map_append, List.map_replicate, GateSpec.map] using hweq
          · simp [hcond] at he1
        · apply List.mem_append_right
          rcases List.mem_flatMap.mp hi with ⟨i, _, hi⟩
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          by_cases hcond : (!g₂_loc.slotVal i) = true
          · simp only [GateSpec.map_slotVal, hcond, ↓reduceIte, List.mem_map, List.mem_range] at hi ⊢
            rcases hi with ⟨t, ht, hweq⟩
            refine ⟨t, ht, list_map_inj hφ_inj ?_⟩
            simpa [List.map_append, List.map_replicate, GateSpec.map] using hweq
          · simp [GateSpec.map_slotVal, hcond] at hi
    · intro hu
      simp only [GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hu
      rcases hu with hu0 | ⟨e_loc, heE, huext⟩
      · exact Finset.mem_union_left _ ((hP₀_iff u).mpr hu0)
      · rw [profSys.E_eq_localE hprof_val] at heE
        simp only [List.mem_toFinset, List.mem_flatMap] at heE
        rcases heE with ⟨g₁_loc, hg₁_loc, he_loc⟩
        simp only [GateSystem.extWordsFrom, List.mem_flatMap] at huext
        rcases huext with ⟨g₂_loc, hg₂_loc, hu_g2⟩
        have hg₁_sub : g₁_loc.map φ ∈ sys.gates := hG_sub _ (hgates_map ▸ List.mem_map_of_mem hg₁_loc)
        have hg₂_sub : g₂_loc.map φ ∈ sys.gates := hG_sub _ (hgates_map ▸ List.mem_map_of_mem hg₂_loc)
        have he_E : e_loc.map φ ∈ sys.E := by
          rw [sys.E_eq_localE hval]
          refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g₁_loc.map φ, hg₁_sub, ?_⟩)
          rw [GateSpec.map_localEWords]
          exact List.mem_map_of_mem he_loc
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e_loc.map φ, he_E, ?_⟩)
        simp only [List.mem_toFinset, GateSystem.extWordsFrom, List.mem_flatMap]
        refine ⟨g₂_loc.map φ, hg₂_sub, ?_⟩
        have hlast : ((e_loc.map φ).getLast? != some ((g₂_loc.map φ).letter .c)) =
            (e_loc.getLast? != some (g₂_loc.letter .c)) := by
          rw [List.getLast?_map]
          cases e_loc.getLast? with
          | none => rfl
          | some a =>
            apply Bool.eq_iff_iff.mpr
            simp [bne_iff_ne, GateSpec.map, hφ_inj.eq_iff]
        rcases List.mem_append.mp hu_g2 with he1 | hi
        · apply List.mem_append_left
          rw [hlast]
          by_cases hcond : (e_loc.getLast? != some (g₂_loc.letter .c)) = true
          · simp only [hcond, ↓reduceIte, List.mem_map, List.mem_range] at he1 ⊢
            rcases he1 with ⟨k, hk, hweq⟩
            refine ⟨k, hk, ?_⟩
            simpa [List.map_append, List.map_replicate, GateSpec.map] using congrArg (List.map φ) hweq
          · simp [hcond] at he1
        · apply List.mem_append_right
          rcases List.mem_flatMap.mp hi with ⟨i, _, hi⟩
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          by_cases hcond : (!g₂_loc.slotVal i) = true
          · simp only [GateSpec.map_slotVal, hcond, ↓reduceIte, List.mem_map, List.mem_range] at hi ⊢
            rcases hi with ⟨t, ht, hweq⟩
            refine ⟨t, ht, ?_⟩
            simpa [List.map_append, List.map_replicate, GateSpec.map] using congrArg (List.map φ) hweq
          · simp [hcond] at hi
  intro w_loc
  have hP : FPS.restrictRingHom φ (FPS.char (sys.P : Set (List B)) : FPS B ℤ) =
      FPS.char (profSys.P : Set (List A')) := by
    ext u
    rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
    by_cases hu : u ∈ (profSys.P : Set (List A'))
    · simp [hu, (hP_iff u).mpr hu]
    · have hu' : u.map φ ∉ (sys.P : Set (List B)) := fun h => hu ((hP_iff u).mp h)
      simp [hu, hu']
  have hQ : FPS.restrictRingHom φ (FPS.char (sys.Q : Set (List B)) : FPS B ℤ) =
      FPS.char (profSys.Q : Set (List A')) := by
    ext u
    rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
    by_cases hu : u ∈ (profSys.Q : Set (List A'))
    · simp [hu, (hQ_iff u).mpr hu]
    · have hu' : u.map φ ∉ (sys.Q : Set (List B)) := fun h => hu ((hQ_iff u).mp h)
      simp [hu, hu']
  have hA : FPS.restrictRingHom φ (FPS.alpha B : FPS B ℤ) = FPS.alpha A' := by
    ext u
    simp [FPS.restrictRingHom_coeff, FPS.alpha_coeff]
  have heq : FPS.restrictRingHom φ (additiveSeries sys.P sys.Q) =
      additiveSeries profSys.P profSys.Q := by
    unfold additiveSeries
    rw [map_add, map_one, map_mul, map_mul, map_sub, map_one, hP, hA, hQ]
  simpa [FPS.restrictRingHom_coeff] using congrArg (fun F : FPS A' ℤ => F.coeff w_loc) heq

/-- Local embedding of a `≤ 2`-gate sub-configuration `(G, x₁Star, x₀Star)` into `all_local_profiles_verified`. -/
private theorem GateSystem.embed_subconfig {B : Type*} [Fintype B] [DecidableEq B]
    (sys : GateSystem B) (hval : sys.Valid)
    (G : List (GateSpec B)) (hG_nd : G.Nodup) (hG_le : G.length ≤ 2) (hG_sub : ∀ g ∈ G, g ∈ sys.gates)
    (x₁Star x₀Star : B) (hx1_mem : x₁Star ∈ sys.V₁) (hx0_mem : x₀Star ∈ sys.V₀)
    (hx_non_slot : ∀ g ∈ G, ∀ i : Fin 3,
      (g.slotVal i = true → g.slotVar i ≠ x₁Star) ∧ (g.slotVal i = false → g.slotVar i ≠ x₀Star)) :
    ∃ (prof : ProfileSpec) (φ : Fin prof.alphabetSize → B),
      prof ∈ profilesOfCount G.length ∧
      Function.Injective φ ∧
      φ (prof.toGateSystem.p) = x₁Star ∧
      φ (prof.toGateSystem.q) = x₀Star ∧
      prof.toGateSystem.gates.map (GateSpec.map φ) = G ∧
      (∀ x ∈ prof.toGateSystem.V₁, φ x ∈ sys.V₁) ∧
      (∀ x ∈ prof.toGateSystem.V₀, φ x ∈ sys.V₀) ∧
      (∀ g ∈ G, ∀ i : Fin 3, g.slotVar i ∈ Set.range φ) ∧
      (∀ g ∈ G, ∀ l : LocalGateLetter, g.letter l ∈ Set.range φ) ∧
      (∀ w_loc : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff (w_loc.map φ) =
          (additiveSeries prof.toGateSystem.P prof.toGateSystem.Q).coeff w_loc) := by
  let rows := G.map fun g => (g.b₁, g.b₂, g.b₃)
  let L₁ := G.flatMap GateSpec.pVars
  let L₀ := G.flatMap GateSpec.qVars
  let pReps := (rgsBuild [] [] L₁).1
  let ls := (rgsBuild [] [] L₁).2
  let qReps := (rgsBuild [] [] L₀).1
  let rs := (rgsBuild [] [] L₀).2
  obtain ⟨hp_nd, hp_part, _, hp_lt, hp_mem, hp_map⟩ := rgsBuild_spec L₁
  obtain ⟨hq_nd, hq_part, _, hq_lt, hq_mem, hq_map⟩ := rgsBuild_spec L₀
  let prof : ProfileSpec := ⟨assignAllSlots rows ls rs⟩
  have hprof_mem : prof ∈ profilesOfCount G.length := by
    simp only [profilesOfCount, List.mem_flatMap, profilesForRowList, List.mem_map]
    refine ⟨rows, ?_, ls, ?_, rs, ?_, rfl⟩
    · have hlen_rows : rows.length = G.length := List.length_map _
      rw [← hlen_rows]
      refine mem_rowListsOfCount fun r hr => ?_
      simp only [rows, List.mem_map] at hr
      rcases hr with ⟨g, hg, rfl⟩
      exact mem_validNAERows_iff.mpr (hval.rows_valid g (hG_sub g hg))
    · rwa [pCnt_eq_flatMap_length]
    · rwa [qCnt_eq_flatMap_length]
  obtain ⟨hgps_len, hgps_v, hgps_idx⟩ :=
    assignAllSlots_spec pReps qReps G ls rs hp_lt hq_lt hp_map hq_map
  have hpClass_le : prof.pClassCount ≤ pReps.length := by
    refine foldl_max_succ_le_of_forall _ 0 _ (Nat.zero_le _) fun v hv => ?_
    rcases List.mem_flatMap.mp hv with ⟨gp, hgp, hvp⟩
    exact (hgps_v gp hgp).1 v hvp
  have hqClass_le : prof.qClassCount ≤ qReps.length := by
    refine foldl_max_succ_le_of_forall _ 0 _ (Nat.zero_le _) fun v hv => ?_
    rcases List.mem_flatMap.mp hv with ⟨gp, hgp, hvq⟩
    exact (hgps_v gp hgp).2 v hvq
  have hpReps_V1 : ∀ y ∈ pReps, y ∈ sys.V₁ ∧ y ≠ x₁Star := by
    intro y hy
    rcases List.mem_flatMap.mp (hp_mem y hy) with ⟨g, hg, hy_p⟩
    have hsv := hval.slot_vars_side g (hG_sub g hg)
    have hns := hx_non_slot g hg
    simp only [GateSpec.pVars, List.mem_append] at hy_p
    rcases hy_p with (h1 | h2) | h3
    · split_ifs at h1 with hb1
      · simp at h1; subst h1
        exact ⟨by simpa [GateSpec.slotVal, GateSpec.slotVar, hb1] using hsv 0,
          (hns 0).1 (by simp [GateSpec.slotVal, hb1])⟩
      · simp at h1
    · split_ifs at h2 with hb2
      · simp at h2; subst h2
        exact ⟨by simpa [GateSpec.slotVal, GateSpec.slotVar, hb2] using hsv 1,
          (hns 1).1 (by simp [GateSpec.slotVal, hb2])⟩
      · simp at h2
    · split_ifs at h3 with hb3
      · simp at h3; subst h3
        exact ⟨by simpa [GateSpec.slotVal, GateSpec.slotVar, hb3] using hsv 2,
          (hns 2).1 (by simp [GateSpec.slotVal, hb3])⟩
      · simp at h3
  have hqReps_V0 : ∀ y ∈ qReps, y ∈ sys.V₀ ∧ y ≠ x₀Star := by
    intro y hy
    rcases List.mem_flatMap.mp (hq_mem y hy) with ⟨g, hg, hy_q⟩
    have hsv := hval.slot_vars_side g (hG_sub g hg)
    have hns := hx_non_slot g hg
    simp only [GateSpec.qVars, List.mem_append] at hy_q
    rcases hy_q with (h1 | h2) | h3
    · split_ifs at h1 with hb1
      · simp at h1; subst h1
        have hb1f : g.b₁ = false := by cases h : g.b₁ <;> simp_all
        exact ⟨by simpa [GateSpec.slotVal, GateSpec.slotVar, hb1f] using hsv 0,
          (hns 0).2 (by simp [GateSpec.slotVal, hb1f])⟩
      · simp at h1
    · split_ifs at h2 with hb2
      · simp at h2; subst h2
        have hb2f : g.b₂ = false := by cases h : g.b₂ <;> simp_all
        exact ⟨by simpa [GateSpec.slotVal, GateSpec.slotVar, hb2f] using hsv 1,
          (hns 1).2 (by simp [GateSpec.slotVal, hb2f])⟩
      · simp at h2
    · split_ifs at h3 with hb3
      · simp at h3; subst h3
        have hb3f : g.b₃ = false := by cases h : g.b₃ <;> simp_all
        exact ⟨by simpa [GateSpec.slotVal, GateSpec.slotVar, hb3f] using hsv 2,
          (hns 2).2 (by simp [GateSpec.slotVal, hb3f])⟩
      · simp at h3
  let φ_nat (n : ℕ) : B :=
    if h0 : n = 0 then x₁Star
    else if h1 : n = 1 then x₀Star
    else if h2 : n < 2 + prof.pClassCount then
      pReps[n - 2]'(by omega)
    else if h3 : n < 2 + prof.pClassCount + prof.qClassCount then
      qReps[n - (2 + prof.pClassCount)]'(by omega)
    else
      let idx := n - (2 + prof.pClassCount + prof.qClassCount)
      let j := idx / 9
      let l := localGateLetterOfNat (idx % 9)
      if hj : j < G.length then (G[j]).letter l else x₁Star
  let φ (x : Fin prof.alphabetSize) : B := φ_nat x.val
  have hprof_gates_len : prof.gates.length = G.length := by simpa [prof, rows] using hgps_len
  have hφ_0 : φ (prof.toFin 0) = x₁Star := by
    have hpos : 0 < prof.alphabetSize := by simp [ProfileSpec.alphabetSize]
    simp [φ, φ_nat, ProfileSpec.toFin, hpos]
  have hφ_1 : φ (prof.toFin 1) = x₀Star := by
    have h1 : 1 < prof.alphabetSize := by simp [ProfileSpec.alphabetSize]; omega
    simp [φ, φ_nat, ProfileSpec.toFin, h1]
  have hφ_pVar : ∀ {c : ℕ} (hc : c < prof.pClassCount),
      φ (prof.toFin (2 + c)) = pReps[c]'(by omega) := by
    intro c hc
    have hlt : 2 + c < prof.alphabetSize := by simp [ProfileSpec.alphabetSize]; omega
    have hne1 : 2 + c ≠ 1 := by omega
    simp [φ, φ_nat, ProfileSpec.toFin, hlt, hne1, hc]
  have hφ_qVar : ∀ {c : ℕ} (hc : c < prof.qClassCount),
      φ (prof.toFin (2 + prof.pClassCount + c)) = qReps[c]'(by omega) := by
    intro c hc
    have hlt : 2 + prof.pClassCount + c < prof.alphabetSize := by simp [ProfileSpec.alphabetSize]; omega
    have hne1 : 2 + prof.pClassCount + c ≠ 1 := by omega
    have hge2 : ¬ (2 + prof.pClassCount + c < 2 + prof.pClassCount) := by omega
    have hlt3 : 2 + prof.pClassCount + c < 2 + prof.pClassCount + prof.qClassCount := by omega
    simp [φ, φ_nat, ProfileSpec.toFin, hlt, hne1, hge2, hlt3]
  have hφ_gate : ∀ {j : ℕ} (hj : j < G.length) (l : LocalGateLetter),
      φ (prof.toFin (2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat)) = (G[j]).letter l := by
    intro j hj l
    have hl9 := localGateLetter_toNat_lt9 l
    have hlt : 2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat < prof.alphabetSize := by
      simp [ProfileSpec.alphabetSize, hprof_gates_len]; omega
    have hne1 : 2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat ≠ 1 := by omega
    have hge2 : ¬ (2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat < 2 + prof.pClassCount) := by omega
    have hge3 : ¬ (2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat <
        2 + prof.pClassCount + prof.qClassCount) := by omega
    have hidx : 2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat -
        (2 + prof.pClassCount + prof.qClassCount) = 9 * j + l.toNat := by omega
    have hdiv : (9 * j + l.toNat) / 9 = j := by omega
    have hmod : (9 * j + l.toNat) % 9 = l.toNat := by omega
    simp [φ, φ_nat, ProfileSpec.toFin, hlt, hne1, hge2, hge3, hidx, hdiv, hmod, hj]
  -- Membership of `φ_nat n` in V₁, V₀, or gate letters according to `n < prof.alphabetSize`:
  have hφ_side : ∀ x : Fin prof.alphabetSize,
      (x.val = 0 → φ x = x₁Star) ∧
      (x.val = 1 → φ x = x₀Star) ∧
      (2 ≤ x.val → x.val < 2 + prof.pClassCount →
        φ x ∈ pReps ∧ φ x ∈ sys.V₁ ∧ φ x ≠ x₁Star) ∧
      (2 + prof.pClassCount ≤ x.val → x.val < 2 + prof.pClassCount + prof.qClassCount →
        φ x ∈ qReps ∧ φ x ∈ sys.V₀ ∧ φ x ≠ x₀Star) ∧
      (2 + prof.pClassCount + prof.qClassCount ≤ x.val →
        ∃ (j : ℕ) (hj : j < G.length) (l : LocalGateLetter),
          x.val = 2 + prof.pClassCount + prof.qClassCount + 9 * j + l.toNat ∧
          φ x = (G[j]).letter l) := by
    intro x
    refine ⟨fun h => by simp [φ, φ_nat, h], fun h => by simp [φ, φ_nat, h],
      fun hlo hhi => ?_, fun hlo hhi => ?_, fun hlo => ?_⟩
    · have hne0 : x.val ≠ 0 := by omega
      have hne1 : x.val ≠ 1 := by omega
      have hφx : φ x = pReps[x.val - 2]'(by omega) := by
        simp [φ, φ_nat, hne0, hne1, hhi]
      rw [hφx]
      have hmem := List.getElem_mem (by omega : x.val - 2 < pReps.length)
      exact ⟨hmem, hpReps_V1 _ hmem⟩
    · have hne0 : x.val ≠ 0 := by omega
      have hne1 : x.val ≠ 1 := by omega
      have hge2 : ¬ (x.val < 2 + prof.pClassCount) := by omega
      have hφx : φ x = qReps[x.val - (2 + prof.pClassCount)]'(by omega) := by
        simp [φ, φ_nat, hne0, hne1, hge2, hhi]
      rw [hφx]
      have hmem := List.getElem_mem (by omega : x.val - (2 + prof.pClassCount) < qReps.length)
      exact ⟨hmem, hqReps_V0 _ hmem⟩
    · have hx_lt := x.isLt
      simp only [ProfileSpec.alphabetSize, hprof_gates_len] at hx_lt
      let idx := x.val - (2 + prof.pClassCount + prof.qClassCount)
      let j := idx / 9
      let lnat := idx % 9
      have hj : j < G.length := by omega
      have hlnat : lnat < 9 := Nat.mod_lt _ (by omega)
      have hne0 : x.val ≠ 0 := by omega
      have hne1 : x.val ≠ 1 := by omega
      have hge2 : ¬ (x.val < 2 + prof.pClassCount) := by omega
      have hge3 : ¬ (x.val < 2 + prof.pClassCount + prof.qClassCount) := by omega
      refine ⟨j, hj, localGateLetterOfNat lnat, ?_, ?_⟩
      · rw [toNat_localGateLetterOfNat hlnat]; omega
      · simp [φ, φ_nat, hne0, hne1, hge2, hge3, idx, j, lnat, hj]
  have hφ_inj : Function.Injective φ := by
    have hp_pw : ∀ (i j : ℕ) (hi : i < pReps.length) (hj : j < pReps.length),
        i < j → pReps[i] ≠ pReps[j] := List.pairwise_iff_getElem.mp hp_nd
    have hq_pw : ∀ (i j : ℕ) (hi : i < qReps.length) (hj : j < qReps.length),
        i < j → qReps[i] ≠ qReps[j] := List.pairwise_iff_getElem.mp hq_nd
    have hG_pw : ∀ (i j : ℕ) (hi : i < G.length) (hj : j < G.length),
        i < j → G[i] ≠ G[j] := List.pairwise_iff_getElem.mp hG_nd
    have hV1_ne_V0 : ∀ {x y : B}, x ∈ sys.V₁ → y ∈ sys.V₀ → x ≠ y :=
      fun hx hy h => Finset.disjoint_left.mp hval.sides_disjoint hx (h ▸ hy)
    have hgate_ne_V1 : ∀ {j : ℕ} (hj : j < G.length) {l : LocalGateLetter} {y : B},
        y ∈ sys.V₁ → (G[j]).letter l ≠ y := by
      intro j hj l y hy h
      exact (hval.letter_disj_vars _ (hG_sub _ (List.getElem_mem hj)) l).1 (h ▸ hy)
    have hgate_ne_V0 : ∀ {j : ℕ} (hj : j < G.length) {l : LocalGateLetter} {y : B},
        y ∈ sys.V₀ → (G[j]).letter l ≠ y := by
      intro j hj l y hy h
      exact (hval.letter_disj_vars _ (hG_sub _ (List.getElem_mem hj)) l).2 (h ▸ hy)
    have hV1_side : ∀ {x : Fin prof.alphabetSize},
        x.val = 0 ∨ (2 ≤ x.val ∧ x.val < 2 + prof.pClassCount) → φ x ∈ sys.V₁ := by
      intro x hx
      rcases hx with hx0 | ⟨hlo, hhi⟩
      · simpa [(hφ_side x).1 hx0] using hx1_mem
      · exact ((hφ_side x).2.2.1 hlo hhi).2.1
    have hV0_side : ∀ {x : Fin prof.alphabetSize},
        x.val = 1 ∨ (2 + prof.pClassCount ≤ x.val ∧ x.val < 2 + prof.pClassCount + prof.qClassCount) →
          φ x ∈ sys.V₀ := by
      intro x hx
      rcases hx with hx1 | ⟨hlo, hhi⟩
      · simpa [(hφ_side x).2.1 hx1] using hx0_mem
      · exact ((hφ_side x).2.2.2.1 hlo hhi).2.1
    intro a b heq
    have ha := hφ_side a
    have hb := hφ_side b
    by_cases ha0 : a.val = 0
    · rw [ha.1 ha0] at heq
      by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · by_cases hb1 : b.val = 1
        · exact absurd heq (hV1_ne_V0 hx1_mem (hV0_side (Or.inl hb1)))
        · by_cases hb2 : b.val < 2 + prof.pClassCount
          · have hmem := (hb.2.2.1 (by omega) hb2).2.2
            exact absurd heq.symm hmem
          · by_cases hb3 : b.val < 2 + prof.pClassCount + prof.qClassCount
            · exact absurd heq (hV1_ne_V0 hx1_mem (hV0_side (Or.inr ⟨by omega, hb3⟩)))
            · rcases hb.2.2.2.2 (by omega) with ⟨jb, hjb, lb, _, hφb⟩
              exact absurd (heq.trans hφb).symm (hgate_ne_V1 hjb hx1_mem)
    · by_cases ha1 : a.val = 1
      · rw [ha.2.1 ha1] at heq
        by_cases hb0 : b.val = 0
        · exact absurd (heq.trans (hb.1 hb0)).symm (hV1_ne_V0 hx1_mem hx0_mem)
        · by_cases hb1 : b.val = 1
          · exact Fin.ext (ha1.trans hb1.symm)
          · by_cases hb2 : b.val < 2 + prof.pClassCount
            · exact absurd heq.symm (hV1_ne_V0 (hV1_side (Or.inr ⟨by omega, hb2⟩)) hx0_mem)
            · by_cases hb3 : b.val < 2 + prof.pClassCount + prof.qClassCount
              · have hmem := (hb.2.2.2.1 (by omega) hb3).2.2
                exact absurd heq.symm hmem
              · rcases hb.2.2.2.2 (by omega) with ⟨jb, hjb, lb, _, hφb⟩
                exact absurd (heq.trans hφb).symm (hgate_ne_V0 hjb hx0_mem)
      · by_cases ha2 : a.val < 2 + prof.pClassCount
        · have hpa := ha.2.2.1 (by omega) ha2
          have hφa_eq : φ a = pReps[a.val - 2]'(by omega) := by
            simp [φ, φ_nat, ha0, ha1, ha2]
          by_cases hb0 : b.val = 0
          · exact absurd (heq.trans (hb.1 hb0)) hpa.2.2
          · by_cases hb1 : b.val = 1
            · exact absurd heq (hV1_ne_V0 hpa.2.1 (hV0_side (Or.inl hb1)))
            · by_cases hb2 : b.val < 2 + prof.pClassCount
              · have hφb_eq : φ b = pReps[b.val - 2]'(by omega) := by
                  simp [φ, φ_nat, hb0, hb1, hb2]
                rw [hφa_eq, hφb_eq] at heq
                rcases lt_trichotomy (a.val - 2) (b.val - 2) with hlt | heqv | hgt
                · exact absurd heq (hp_pw (a.val - 2) (b.val - 2) (by omega) (by omega) hlt)
                · exact Fin.ext (by omega)
                · exact absurd heq.symm (hp_pw (b.val - 2) (a.val - 2) (by omega) (by omega) hgt)
              · by_cases hb3 : b.val < 2 + prof.pClassCount + prof.qClassCount
                · exact absurd heq (hV1_ne_V0 hpa.2.1 (hV0_side (Or.inr ⟨by omega, hb3⟩)))
                · rcases hb.2.2.2.2 (by omega) with ⟨jb, hjb, lb, _, hφb⟩
                  exact absurd (heq.trans hφb).symm (hgate_ne_V1 hjb hpa.2.1)
        · by_cases ha3 : a.val < 2 + prof.pClassCount + prof.qClassCount
          · have hqa := ha.2.2.2.1 (by omega) ha3
            have hφa_eq : φ a = qReps[a.val - (2 + prof.pClassCount)]'(by omega) := by
              simp [φ, φ_nat, ha0, ha1, ha2, ha3]
            by_cases hb0 : b.val = 0
            · exact absurd heq.symm (hV1_ne_V0 (hV1_side (Or.inl hb0)) hqa.2.1)
            · by_cases hb1 : b.val = 1
              · rw [hb.2.1 hb1] at heq
                exact absurd heq hqa.2.2
              · by_cases hb2 : b.val < 2 + prof.pClassCount
                · exact absurd heq.symm (hV1_ne_V0 (hV1_side (Or.inr ⟨by omega, hb2⟩)) hqa.2.1)
                · by_cases hb3 : b.val < 2 + prof.pClassCount + prof.qClassCount
                  · have hφb_eq : φ b = qReps[b.val - (2 + prof.pClassCount)]'(by omega) := by
                      simp [φ, φ_nat, hb0, hb1, hb2, hb3]
                    rw [hφa_eq, hφb_eq] at heq
                    rcases lt_trichotomy (a.val - (2 + prof.pClassCount))
                        (b.val - (2 + prof.pClassCount)) with hlt | heqv | hgt
                    · exact absurd heq (hq_pw _ _ (by omega) (by omega) hlt)
                    · exact Fin.ext (by omega)
                    · exact absurd heq.symm (hq_pw _ _ (by omega) (by omega) hgt)
                  · rcases hb.2.2.2.2 (by omega) with ⟨jb, hjb, lb, _, hφb⟩
                    exact absurd (heq.trans hφb).symm (hgate_ne_V0 hjb hqa.2.1)
          · rcases ha.2.2.2.2 (by omega) with ⟨ja, hja, la, ha_val, hφa⟩
            by_cases hb0 : b.val = 0
            · rw [hφa, hb.1 hb0] at heq; exact absurd heq (hgate_ne_V1 hja hx1_mem)
            · by_cases hb1 : b.val = 1
              · rw [hφa, hb.2.1 hb1] at heq; exact absurd heq (hgate_ne_V0 hja hx0_mem)
              · by_cases hb2 : b.val < 2 + prof.pClassCount
                · exact absurd (hφa.symm.trans heq) (hgate_ne_V1 hja (hV1_side (Or.inr ⟨by omega, hb2⟩)))
                · by_cases hb3 : b.val < 2 + prof.pClassCount + prof.qClassCount
                  · exact absurd (hφa.symm.trans heq) (hgate_ne_V0 hja (hV0_side (Or.inr ⟨by omega, hb3⟩)))
                  · rcases hb.2.2.2.2 (by omega) with ⟨jb, hjb, lb, hb_val, hφb⟩
                    rw [hφa, hφb] at heq
                    have hg_eq : G[ja] = G[jb] :=
                      valid_gate_unique_of_letter hval (hG_sub _ (List.getElem_mem hja))
                        (hG_sub _ (List.getElem_mem hjb)) heq
                    have hj_eq : ja = jb := by
                      rcases lt_trichotomy ja jb with hlt | rfl | hgt
                      · exact absurd hg_eq (hG_pw ja jb hja hjb hlt)
                      · rfl
                      · exact absurd hg_eq.symm (hG_pw jb ja hjb hja hgt)
                    subst hj_eq
                    have hl_eq : la = lb := hval.letter_inj _ (hG_sub _ (List.getElem_mem hja)) heq
                    subst hl_eq
                    exact Fin.ext (ha_val.trans hb_val.symm)
  have hgates_map : prof.toGateSystem.gates.map (GateSpec.map φ) = G := by
    have hlen_prof : prof.toGateSystem.gates.length = G.length := by
      simp only [ProfileSpec.toGateSystem, List.length_map, listEnumFrom_length, hprof_gates_len]
    refine List.ext_getElem (by simp [hlen_prof]) fun j hj1 hj2 => ?_
    have hj : j < G.length := hj2
    have hgp_mem : prof.gates[j]'(by omega) ∈ prof.gates := List.getElem_mem (by omega)
    have hv_lt := gateProfile_v_lt' prof hgp_mem
    have hidx := hgps_idx j (by simpa [rows] using hj)
    have hget : prof.toGateSystem.gates[j]'(by omega) =
        prof.gateSpecFin j (prof.gates[j]'(by omega)) := by
      simp only [ProfileSpec.toGateSystem, List.getElem_map]
      rw [listEnumFrom_getElem prof.gates 0 j (by omega)]
      simp only [Nat.zero_add]
    rw [List.getElem_map, hget]
    rcases hidx with ⟨hb1, hb2, hb3, hx1, hx2, hx3⟩
    have hx_eq : ∀ (g₀ : GateSpec B) (b₁ b₂ b₃ : Bool) (v₁ v₂ v₃ : ℕ)
        (let₁ : LocalGateLetter → B),
        b₁ = g₀.b₁ → b₂ = g₀.b₂ → b₃ = g₀.b₃ →
        φ (prof.toFin (if b₁ then 2 + v₁ else 2 + prof.pClassCount + v₁)) = g₀.x₁ →
        φ (prof.toFin (if b₂ then 2 + v₂ else 2 + prof.pClassCount + v₂)) = g₀.x₂ →
        φ (prof.toFin (if b₃ then 2 + v₃ else 2 + prof.pClassCount + v₃)) = g₀.x₃ →
        (∀ l, let₁ l = g₀.letter l) →
        GateSpec.mk b₁ b₂ b₃
          (φ (prof.toFin (if b₁ then 2 + v₁ else 2 + prof.pClassCount + v₁)))
          (φ (prof.toFin (if b₂ then 2 + v₂ else 2 + prof.pClassCount + v₂)))
          (φ (prof.toFin (if b₃ then 2 + v₃ else 2 + prof.pClassCount + v₃)))
          let₁ = g₀ := by
      intro g₀ b₁ b₂ b₃ v₁ v₂ v₃ let₁ eb1 eb2 eb3 ex1 ex2 ex3 elet
      rcases g₀ with ⟨gb1, gb2, gb3, gx1, gx2, gx3, glet⟩
      subst eb1 eb2 eb3 ex1 ex2 ex3
      congr 1; funext l; exact elet l
    simp only [GateSpec.map, ProfileSpec.gateSpecFin]
    refine hx_eq (G[j]) (prof.gates[j]'(by omega)).b₁ (prof.gates[j]'(by omega)).b₂
      (prof.gates[j]'(by omega)).b₃ (prof.gates[j]'(by omega)).v₁
      (prof.gates[j]'(by omega)).v₂ (prof.gates[j]'(by omega)).v₃ _
      hb1 hb2 hb3 ?_ ?_ ?_ (fun l => hφ_gate hj l)
    · cases hbb : (prof.gates[j]'(by omega)).b₁
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢
        have hv1 : (prof.gates[j]'(by omega)).v₁ < qReps.length :=
          Nat.lt_of_lt_of_le hv_lt.1 hqClass_le
        dsimp only [prof, rows] at hbb
        simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hx1
        have hx1' : qReps[(prof.gates[j]'(by omega)).v₁]? = some (G[j]).x₁ := hx1
        rw [List.getElem?_eq_getElem hv1] at hx1'
        rw [hφ_qVar hv_lt.1]; exact Option.some.inj hx1'
      · simp only [hbb, ↓reduceIte] at hv_lt ⊢
        have hv1 : (prof.gates[j]'(by omega)).v₁ < pReps.length :=
          Nat.lt_of_lt_of_le hv_lt.1 hpClass_le
        dsimp only [prof, rows] at hbb
        simp only [hbb, ↓reduceIte] at hx1
        have hx1' : pReps[(prof.gates[j]'(by omega)).v₁]? = some (G[j]).x₁ := hx1
        rw [List.getElem?_eq_getElem hv1] at hx1'
        rw [hφ_pVar hv_lt.1]; exact Option.some.inj hx1'
    · cases hbb : (prof.gates[j]'(by omega)).b₂
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢
        have hv2 : (prof.gates[j]'(by omega)).v₂ < qReps.length :=
          Nat.lt_of_lt_of_le hv_lt.2.1 hqClass_le
        dsimp only [prof, rows] at hbb
        simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hx2
        have hx2' : qReps[(prof.gates[j]'(by omega)).v₂]? = some (G[j]).x₂ := hx2
        rw [List.getElem?_eq_getElem hv2] at hx2'
        rw [hφ_qVar hv_lt.2.1]; exact Option.some.inj hx2'
      · simp only [hbb, ↓reduceIte] at hv_lt ⊢
        have hv2 : (prof.gates[j]'(by omega)).v₂ < pReps.length :=
          Nat.lt_of_lt_of_le hv_lt.2.1 hpClass_le
        dsimp only [prof, rows] at hbb
        simp only [hbb, ↓reduceIte] at hx2
        have hx2' : pReps[(prof.gates[j]'(by omega)).v₂]? = some (G[j]).x₂ := hx2
        rw [List.getElem?_eq_getElem hv2] at hx2'
        rw [hφ_pVar hv_lt.2.1]; exact Option.some.inj hx2'
    · cases hbb : (prof.gates[j]'(by omega)).b₃
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢
        have hv3 : (prof.gates[j]'(by omega)).v₃ < qReps.length :=
          Nat.lt_of_lt_of_le hv_lt.2.2 hqClass_le
        dsimp only [prof, rows] at hbb
        simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hx3
        have hx3' : qReps[(prof.gates[j]'(by omega)).v₃]? = some (G[j]).x₃ := hx3
        rw [List.getElem?_eq_getElem hv3] at hx3'
        rw [hφ_qVar hv_lt.2.2]; exact Option.some.inj hx3'
      · simp only [hbb, ↓reduceIte] at hv_lt ⊢
        have hv3 : (prof.gates[j]'(by omega)).v₃ < pReps.length :=
          Nat.lt_of_lt_of_le hv_lt.2.2 hpClass_le
        dsimp only [prof, rows] at hbb
        simp only [hbb, ↓reduceIte] at hx3
        have hx3' : pReps[(prof.gates[j]'(by omega)).v₃]? = some (G[j]).x₃ := hx3
        rw [List.getElem?_eq_getElem hv3] at hx3'
        rw [hφ_pVar hv_lt.2.2]; exact Option.some.inj hx3'
  have hV1_sub : ∀ x ∈ prof.toGateSystem.V₁, φ x ∈ sys.V₁ := by
    intro x hx
    simp only [ProfileSpec.toGateSystem, List.map_cons, List.toFinset_cons, Finset.mem_insert,
      List.mem_toFinset, List.mem_map, List.mem_range] at hx
    rcases hx with rfl | ⟨k, ⟨c, hc, rfl⟩, rfl⟩
    · simpa [hφ_0] using hx1_mem
    · rw [hφ_pVar hc]
      exact (hpReps_V1 _ (List.getElem_mem (by omega))).1
  have hV0_sub : ∀ x ∈ prof.toGateSystem.V₀, φ x ∈ sys.V₀ := by
    intro x hx
    simp only [ProfileSpec.toGateSystem, List.map_cons, List.toFinset_cons, Finset.mem_insert,
      List.mem_toFinset, List.mem_map, List.mem_range] at hx
    rcases hx with rfl | ⟨k, ⟨c, hc, rfl⟩, rfl⟩
    · simpa [hφ_1] using hx0_mem
    · rw [hφ_qVar hc]
      exact (hqReps_V0 _ (List.getElem_mem (by omega))).1
  have hV1_iff : ∀ x : Fin prof.alphabetSize, φ x ∈ sys.V₁ ↔ x ∈ prof.toGateSystem.V₁ := by
    intro x
    refine ⟨fun hxV1 => ?_, hV1_sub x⟩
    have hx := hφ_side x
    by_cases h0 : x.val = 0
    · have hxeq : x = prof.toFin 0 := Fin.ext (by
        have hpos : 0 < prof.alphabetSize := by simp [ProfileSpec.alphabetSize]
        rw [h0, profileSpec_toFin_val prof hpos])
      subst hxeq; simp [ProfileSpec.toGateSystem]
    · by_cases h1 : x.val = 1
      · rw [hx.2.1 h1] at hxV1
        exact absurd hx0_mem (Finset.disjoint_left.mp hval.sides_disjoint hxV1)
      · by_cases h2 : x.val < 2 + prof.pClassCount
        · have hxeq : x = prof.toFin (2 + (x.val - 2)) := Fin.ext (by
            have hlt : 2 + (x.val - 2) < prof.alphabetSize := by
              simp [ProfileSpec.alphabetSize]; omega
            rw [profileSpec_toFin_val prof hlt]; omega)
          rw [hxeq]
          simp only [ProfileSpec.toGateSystem, List.map_cons, List.toFinset_cons, Finset.mem_insert,
            List.mem_toFinset, List.mem_map, List.mem_range]
          right; exact ⟨2 + (x.val - 2), ⟨x.val - 2, by omega, rfl⟩, rfl⟩
        · by_cases h3 : x.val < 2 + prof.pClassCount + prof.qClassCount
          · exact absurd (hx.2.2.2.1 (by omega) h3).2.1
              (Finset.disjoint_left.mp hval.sides_disjoint hxV1)
          · rcases hx.2.2.2.2 (by omega) with ⟨j, hj, l, _, hφx⟩
            rw [hφx] at hxV1
            exact absurd hxV1 (hval.letter_disj_vars _ (hG_sub _ (List.getElem_mem hj)) l).1
  have hV0_iff : ∀ x : Fin prof.alphabetSize, φ x ∈ sys.V₀ ↔ x ∈ prof.toGateSystem.V₀ := by
    intro x
    refine ⟨fun hxV0 => ?_, hV0_sub x⟩
    have hx := hφ_side x
    by_cases h0 : x.val = 0
    · rw [hx.1 h0] at hxV0
      exact absurd hx1_mem (Finset.disjoint_right.mp hval.sides_disjoint hxV0)
    · by_cases h1 : x.val = 1
      · have hxeq : x = prof.toFin 1 := Fin.ext (by
          have hlt : 1 < prof.alphabetSize := by simp [ProfileSpec.alphabetSize]; omega
          rw [h1, profileSpec_toFin_val prof hlt])
        subst hxeq; simp [ProfileSpec.toGateSystem]
      · by_cases h2 : x.val < 2 + prof.pClassCount
        · exact absurd (hx.2.2.1 (by omega) h2).2.1
            (fun h => Finset.disjoint_left.mp hval.sides_disjoint h hxV0)
        · by_cases h3 : x.val < 2 + prof.pClassCount + prof.qClassCount
          · have hc : x.val - (2 + prof.pClassCount) < prof.qClassCount := by omega
            have hxeq : x = prof.toFin (2 + prof.pClassCount + (x.val - (2 + prof.pClassCount))) :=
              Fin.ext (by
                have hlt : 2 + prof.pClassCount + (x.val - (2 + prof.pClassCount)) <
                    prof.alphabetSize := by simp [ProfileSpec.alphabetSize]; omega
                rw [profileSpec_toFin_val prof hlt]; omega)
            rw [hxeq]
            simp only [ProfileSpec.toGateSystem, List.map_cons, List.toFinset_cons, Finset.mem_insert,
              List.mem_toFinset, List.mem_map, List.mem_range]
            right; exact ⟨2 + prof.pClassCount + (x.val - (2 + prof.pClassCount)),
              ⟨x.val - (2 + prof.pClassCount), hc, rfl⟩, rfl⟩
          · rcases hx.2.2.2.2 (by omega) with ⟨j, hj, l, _, hφx⟩
            rw [hφx] at hxV0
            exact absurd hxV0 (hval.letter_disj_vars _ (hG_sub _ (List.getElem_mem hj)) l).2
  have hgate_preimage : ∀ {g : GateSpec B} (hg : g ∈ sys.gates) {l : LocalGateLetter}
      {x : Fin prof.alphabetSize}, φ x = g.letter l →
      ∃ g_loc ∈ prof.toGateSystem.gates, g_loc.map φ = g := by
    intro g hg l x hx_eq
    have hx := hφ_side x
    by_cases h0 : x.val = 0
    · rw [hx.1 h0] at hx_eq
      exact absurd hx1_mem (hx_eq ▸ (hval.letter_disj_vars g hg l).1)
    · by_cases h1 : x.val = 1
      · rw [hx.2.1 h1] at hx_eq
        exact absurd hx0_mem (hx_eq ▸ (hval.letter_disj_vars g hg l).2)
      · by_cases h2 : x.val < 2 + prof.pClassCount
        · exact absurd (hx.2.2.1 (by omega) h2).2.1 (hx_eq ▸ (hval.letter_disj_vars g hg l).1)
        · by_cases h3 : x.val < 2 + prof.pClassCount + prof.qClassCount
          · exact absurd (hx.2.2.2.1 (by omega) h3).2.1 (hx_eq ▸ (hval.letter_disj_vars g hg l).2)
          · rcases hx.2.2.2.2 (by omega) with ⟨j, hj, l', _, hφx⟩
            rw [hφx] at hx_eq
            have hg_eq := valid_gate_unique_of_letter hval (hG_sub _ (List.getElem_mem hj)) hg hx_eq
            have hg_G : g ∈ G := hg_eq ▸ List.getElem_mem hj
            rw [← hgates_map, List.mem_map] at hg_G
            exact hg_G
  have hprof_valid : prof.toGateSystem.Valid :=
    (all_local_profiles_verified G.length hG_le prof hprof_mem).1
  refine ⟨prof, φ, hprof_mem, hφ_inj, hφ_0, hφ_1, hgates_map, hV1_sub, hV0_sub, ?_, ?_, ?_⟩
  · intro g hg i
    rw [← hgates_map, List.mem_map] at hg
    rcases hg with ⟨g_loc, _, rfl⟩
    exact ⟨g_loc.slotVar i, by simp⟩
  · intro g hg l
    rw [← hgates_map, List.mem_map] at hg
    rcases hg with ⟨g_loc, _, rfl⟩
    exact ⟨g_loc.letter l, rfl⟩
  · exact GateSystem.additiveSeries_coeff_map_of_iso prof.toGateSystem hprof_valid sys hval φ hφ_inj
      G hG_sub hgates_map hV1_iff hV0_iff hgate_preimage

private theorem list_mem_range_map {α β : Type*} (f : α → β) :
    ∀ {w : List β}, (∀ b ∈ w, b ∈ Set.range f) → ∃ u : List α, u.map f = w
  | [], _ => ⟨[], rfl⟩
  | b :: rest, hb => by
    obtain ⟨a, ha⟩ := hb b (by simp)
    obtain ⟨u, hu⟩ := list_mem_range_map f (w := rest) (fun x hx => hb x (by simp [hx]))
    exact ⟨a :: u, by simp [ha, hu]⟩

private theorem localQWords_subset_gateRange' {A : Type*} {g : GateSpec A} {w : List A}
    (hw : w ∈ g.localQWords) : ∀ a ∈ w, ∃ l : LocalGateLetter, g.letter l = a := by
  simp only [GateSpec.localQWords, List.mem_map] at hw
  rcases hw with ⟨u, _, rfl⟩
  intro a ha
  rcases List.mem_map.mp ha with ⟨l, _, rfl⟩
  exact ⟨l, rfl⟩

private theorem slotQWords_subset' {A : Type*} {g : GateSpec A} {w : List A}
    (hw : w ∈ g.slotQWords) :
    ∀ a ∈ w, (∃ l : LocalGateLetter, g.letter l = a) ∨ (∃ i : Fin 3, g.slotVar i = a) := by
  simp only [GateSpec.slotQWords, List.mem_flatMap, List.mem_finRange, true_and] at hw
  rcases hw with ⟨i, hi⟩
  by_cases hcond : (!g.slotVal i) = true
  · simp only [hcond, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton] at hi
    intro a ha
    rcases hi with ⟨t, _, rfl⟩ | rfl
    · simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ⟨_, rfl⟩ | rfl | rfl
      · exact Or.inl ⟨.c, rfl⟩
      · exact Or.inl ⟨GateSpec.slotR i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at ha
      rcases ha with rfl | ⟨_, rfl⟩
      · exact Or.inl ⟨GateSpec.slotL i, rfl⟩
      · exact Or.inl ⟨.c, rfl⟩
  · simp [hcond] at hi

private theorem GateSystem.q_elem_decomp {B : Type*} [DecidableEq B]
    (sys : GateSystem B) {q : List B} (hq : q ∈ sys.Q) :
    q = [] ∨
    (∃ v ∈ sys.V₀, q = [v]) ∨
    (∃ g ∈ sys.gates, ∀ a ∈ q,
      (∃ l : LocalGateLetter, g.letter l = a) ∨ (∃ i : Fin 3, g.slotVar i = a)) := by
  simp only [GateSystem.Q, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    List.mem_toFinset, List.mem_flatMap, List.mem_append] at hq
  rcases hq with (rfl | ⟨v, hv, rfl⟩) | ⟨g, hg, hloc | hslot⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
  · exact Or.inr (Or.inr ⟨g, hg, fun a ha => Or.inl (localQWords_subset_gateRange' hloc a ha)⟩)
  · exact Or.inr (Or.inr ⟨g, hg, slotQWords_subset' hslot⟩)

private theorem GateSystem.critical_word_decomp {B : Type*} [Fintype B] [DecidableEq B]
    (sys : GateSystem B) (hval : sys.Valid) {w : List B}
    (hw : (w ∈ sys.Q ∧ w ≠ []) ∨ (∃ u ∈ reentrySet sys.P, ∃ q ∈ sys.Q, u ++ q = w) ∨
      IsCollision sys.P sys.Q w) :
    ∃ u q : List B, u ++ q = w ∧
      (u = [] ∨ ∃ g₁ ∈ sys.gates, ∀ a ∈ u, ∃ l : LocalGateLetter, g₁.letter l = a) ∧
      q ∈ sys.Q := by
  rcases hw with ⟨hwQ, _⟩ | ⟨u, hu, q, hq, rfl⟩ | ⟨pole, i, q₁, hpole, _, _, _, hq₁, _, hwu⟩
  · exact ⟨[], w, rfl, Or.inl rfl, hwQ⟩
  · refine ⟨u, q, rfl, Or.inr ?_, hq⟩
    rw [sys.reentrySet_P_eq_E hval, sys.E_eq_localE hval] at hu
    simp only [List.mem_toFinset, List.mem_flatMap] at hu
    rcases hu with ⟨g₁, hg₁, hloc⟩
    exact ⟨g₁, hg₁, localEWords_subset_gateRange' hloc⟩
  · refine ⟨pole.take i, q₁, hwu, Or.inr ?_, hq₁⟩
    rw [sys.reentrySet_P_eq_E hval, sys.E_eq_localE hval] at hpole
    simp only [List.mem_toFinset, List.mem_flatMap] at hpole
    rcases hpole with ⟨g₁, hg₁, hloc⟩
    exact ⟨g₁, hg₁, fun a ha => localEWords_subset_gateRange' hloc a (List.mem_of_mem_take ha)⟩

private theorem GateSystem.additiveSeries_char_and_D_of_free {B : Type*} [Fintype B] [DecidableEq B]
    (sys : GateSystem B) (hval : sys.Valid)
    (x₁Free x₀Free : B) (hx1_mem : x₁Free ∈ sys.V₁) (hx0_mem : x₀Free ∈ sys.V₀)
    (hx_free : ∀ g ∈ sys.gates, ∀ i : Fin 3, g.slotVar i ≠ x₁Free ∧ g.slotVar i ≠ x₀Free) :
    (∀ w : List B,
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) := by
  have hx_ns_all : ∀ (G : List (GateSpec B)), (∀ g ∈ G, g ∈ sys.gates) →
      ∀ g ∈ G, ∀ i : Fin 3,
        (g.slotVal i = true → g.slotVar i ≠ x₁Free) ∧
        (g.slotVal i = false → g.slotVar i ≠ x₀Free) := by
    intro G hG g hg i
    exact ⟨fun _ => (hx_free g (hG g hg) i).1, fun _ => (hx_free g (hG g hg) i).2⟩
  constructor
  · refine additiveSeries_char_of_local_checks sys.mem_P_nil sys.mem_Q_nil fun w hw => ?_
    obtain ⟨u, q, rfl, hu, hq⟩ := sys.critical_word_decomp hval hw
    rcases sys.q_elem_decomp hq with rfl | ⟨v, hv0, rfl⟩ | ⟨g₂, hg₂, hq_sub⟩
    · rcases hu with rfl | ⟨g₁, hg₁, hu_sub⟩
      · obtain ⟨prof, φ, hprof_mem, _, _, _, _, _, _, _, _, hcoeff⟩ :=
          sys.embed_subconfig hval [] List.nodup_nil (by simp) (fun _ h => by simp at h)
            x₁Free x₀Free hx1_mem hx0_mem (fun _ h => by simp at h)
        have hmap : ([] : List (Fin prof.alphabetSize)).map φ = ([] ++ [] : List B) := rfl
        rw [← hmap, hcoeff []]
        exact (all_local_profiles_verified 0 (by omega) prof hprof_mem).2.2.1 []
      · obtain ⟨prof, φ, hprof_mem, _, _, _, _, _, _, _, hlet_range, hcoeff⟩ :=
          sys.embed_subconfig hval [g₁] (List.nodup_singleton g₁) (by simp)
            (fun g hg => by simp at hg; subst hg; exact hg₁)
            x₁Free x₀Free hx1_mem hx0_mem (hx_ns_all [g₁] (fun g hg => by simp at hg; subst hg; exact hg₁))
        have hw_range : ∀ a ∈ u ++ [], a ∈ Set.range φ := by
          intro a ha
          simp only [List.append_nil] at ha
          rcases hu_sub a ha with ⟨l, rfl⟩
          exact hlet_range g₁ (by simp) l
        obtain ⟨w_loc, hw_loc⟩ := list_mem_range_map φ hw_range
        rw [← hw_loc, hcoeff w_loc]
        exact (all_local_profiles_verified 1 (by omega) prof hprof_mem).2.2.1 w_loc
    · rcases hu with rfl | ⟨g₁, hg₁, hu_sub⟩
      · obtain ⟨prof, φ, hprof_mem, _, _, hφq, _, _, _, _, _, hcoeff⟩ :=
          sys.embed_subconfig hval [] List.nodup_nil (by simp) (fun _ h => by simp at h)
            x₁Free v hx1_mem hv0 (fun _ h => by simp at h)
        have hmap : [prof.toGateSystem.q].map φ = ([] ++ [v] : List B) := by simp [hφq]
        rw [← hmap, hcoeff [prof.toGateSystem.q]]
        exact (all_local_profiles_verified 0 (by omega) prof hprof_mem).2.2.1 [prof.toGateSystem.q]
      · by_cases hslot : ∀ i : Fin 3, g₁.slotVal i = false → g₁.slotVar i ≠ v
        · have hxns : ∀ g ∈ [g₁], ∀ i : Fin 3,
              (g.slotVal i = true → g.slotVar i ≠ x₁Free) ∧ (g.slotVal i = false → g.slotVar i ≠ v) := by
            intro g hg i
            simp only [List.mem_singleton] at hg; subst hg
            exact ⟨fun _ => (hx_free g hg₁ i).1, hslot i⟩
          obtain ⟨prof, φ, hprof_mem, _, _, hφq, _, _, _, _, hlet_range, hcoeff⟩ :=
            sys.embed_subconfig hval [g₁] (List.nodup_singleton g₁) (by simp)
              (fun g hg => by simp at hg; subst hg; exact hg₁)
              x₁Free v hx1_mem hv0 hxns
          have hw_range : ∀ a ∈ u ++ [v], a ∈ Set.range φ := by
            intro a ha
            rcases List.mem_append.mp ha with ha_u | ha_v
            · rcases hu_sub a ha_u with ⟨l, rfl⟩
              exact hlet_range g₁ (by simp) l
            · simp only [List.mem_singleton] at ha_v; subst ha_v
              exact ⟨prof.toGateSystem.q, hφq⟩
          obtain ⟨w_loc, hw_loc⟩ := list_mem_range_map φ hw_range
          rw [← hw_loc, hcoeff w_loc]
          exact (all_local_profiles_verified 1 (by omega) prof hprof_mem).2.2.1 w_loc
        · push Not at hslot
          rcases hslot with ⟨i₀, _, hv_slot⟩
          obtain ⟨prof, φ, hprof_mem, _, _, _, _, _, _, hslot_range, hlet_range, hcoeff⟩ :=
            sys.embed_subconfig hval [g₁] (List.nodup_singleton g₁) (by simp)
              (fun g hg => by simp at hg; subst hg; exact hg₁)
              x₁Free x₀Free hx1_mem hx0_mem
              (hx_ns_all [g₁] (fun g hg => by simp at hg; subst hg; exact hg₁))
          have hw_range : ∀ a ∈ u ++ [v], a ∈ Set.range φ := by
            intro a ha
            rcases List.mem_append.mp ha with ha_u | ha_v
            · rcases hu_sub a ha_u with ⟨l, rfl⟩
              exact hlet_range g₁ (by simp) l
            · simp only [List.mem_singleton] at ha_v; subst ha_v
              rw [← hv_slot]; exact hslot_range g₁ (by simp) i₀
          obtain ⟨w_loc, hw_loc⟩ := list_mem_range_map φ hw_range
          rw [← hw_loc, hcoeff w_loc]
          exact (all_local_profiles_verified 1 (by omega) prof hprof_mem).2.2.1 w_loc
    · rcases hu with rfl | ⟨g₁, hg₁, hu_sub⟩
      · obtain ⟨prof, φ, hprof_mem, _, _, _, _, _, _, hslot_range, hlet_range, hcoeff⟩ :=
          sys.embed_subconfig hval [g₂] (List.nodup_singleton g₂) (by simp)
            (fun g hg => by simp at hg; subst hg; exact hg₂)
            x₁Free x₀Free hx1_mem hx0_mem
            (hx_ns_all [g₂] (fun g hg => by simp at hg; subst hg; exact hg₂))
        have hw_range : ∀ a ∈ [] ++ q, a ∈ Set.range φ := by
          intro a ha
          simp only [List.nil_append] at ha
          rcases hq_sub a ha with ⟨l, rfl⟩ | ⟨i, rfl⟩
          · exact hlet_range g₂ (by simp) l
          · exact hslot_range g₂ (by simp) i
        obtain ⟨w_loc, hw_loc⟩ := list_mem_range_map φ hw_range
        rw [← hw_loc, hcoeff w_loc]
        exact (all_local_profiles_verified 1 (by omega) prof hprof_mem).2.2.1 w_loc
      · by_cases h12 : g₁ = g₂
        · subst h12
          obtain ⟨prof, φ, hprof_mem, _, _, _, _, _, _, hslot_range, hlet_range, hcoeff⟩ :=
            sys.embed_subconfig hval [g₁] (List.nodup_singleton g₁) (by simp)
              (fun g hg => by simp at hg; subst hg; exact hg₁)
              x₁Free x₀Free hx1_mem hx0_mem
              (hx_ns_all [g₁] (fun g hg => by simp at hg; subst hg; exact hg₁))
          have hw_range : ∀ a ∈ u ++ q, a ∈ Set.range φ := by
            intro a ha
            rcases List.mem_append.mp ha with ha_u | ha_q
            · rcases hu_sub a ha_u with ⟨l, rfl⟩
              exact hlet_range g₁ (by simp) l
            · rcases hq_sub a ha_q with ⟨l, rfl⟩ | ⟨i, rfl⟩
              · exact hlet_range g₁ (by simp) l
              · exact hslot_range g₁ (by simp) i
          obtain ⟨w_loc, hw_loc⟩ := list_mem_range_map φ hw_range
          rw [← hw_loc, hcoeff w_loc]
          exact (all_local_profiles_verified 1 (by omega) prof hprof_mem).2.2.1 w_loc
        · have hG_nd : [g₁, g₂].Nodup := by simp [h12]
          have hG_sub : ∀ g ∈ [g₁, g₂], g ∈ sys.gates := by
            intro g hg; rcases List.mem_cons.mp hg with rfl | hg
            · exact hg₁
            · simp at hg; subst hg; exact hg₂
          obtain ⟨prof, φ, hprof_mem, _, _, _, _, _, _, hslot_range, hlet_range, hcoeff⟩ :=
            sys.embed_subconfig hval [g₁, g₂] hG_nd (by simp) hG_sub
              x₁Free x₀Free hx1_mem hx0_mem (hx_ns_all [g₁, g₂] hG_sub)
          have hw_range : ∀ a ∈ u ++ q, a ∈ Set.range φ := by
            intro a ha
            rcases List.mem_append.mp ha with ha_u | ha_q
            · rcases hu_sub a ha_u with ⟨l, rfl⟩
              exact hlet_range g₁ (by simp) l
            · rcases hq_sub a ha_q with ⟨l, rfl⟩ | ⟨i, rfl⟩
              · exact hlet_range g₂ (by simp) l
              · exact hslot_range g₂ (by simp) i
          obtain ⟨w_loc, hw_loc⟩ := list_mem_range_map φ hw_range
          rw [← hw_loc, hcoeff w_loc]
          exact (all_local_profiles_verified 2 (by omega) prof hprof_mem).2.2.1 w_loc
  · intro w hw
    simp only [GateSystem.D, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, List.mem_toFinset, List.mem_flatMap] at hw
    rcases hw with ((rfl | rfl | rfl | rfl) | ⟨v, hv, rfl⟩) | ⟨g, hg, hgw⟩
    · obtain ⟨prof, φ, hprof_mem, _, hφp, _, _, _, _, _, _, hcoeff⟩ :=
        sys.embed_subconfig hval [] List.nodup_nil (by simp) (fun _ h => by simp at h)
          sys.p sys.q hval.p_mem hval.q_mem (fun _ h => by simp at h)
      have hw_loc : [prof.toGateSystem.p, prof.toGateSystem.p] ∈ prof.toGateSystem.D := by
        simp [GateSystem.D]
      have hmap : [prof.toGateSystem.p, prof.toGateSystem.p].map φ = [sys.p, sys.p] := by
        simp [hφp]
      rw [← hmap, hcoeff [prof.toGateSystem.p, prof.toGateSystem.p]]
      exact (all_local_profiles_verified 0 (by omega) prof hprof_mem).2.2.2.2.1 _ hw_loc
    · obtain ⟨prof, φ, hprof_mem, _, _, hφq, _, _, _, _, _, hcoeff⟩ :=
        sys.embed_subconfig hval [] List.nodup_nil (by simp) (fun _ h => by simp at h)
          sys.p sys.q hval.p_mem hval.q_mem (fun _ h => by simp at h)
      have hw_loc : [prof.toGateSystem.q, prof.toGateSystem.q] ∈ prof.toGateSystem.D := by
        simp [GateSystem.D]
      have hmap : [prof.toGateSystem.q, prof.toGateSystem.q].map φ = [sys.q, sys.q] := by
        simp [hφq]
      rw [← hmap, hcoeff [prof.toGateSystem.q, prof.toGateSystem.q]]
      exact (all_local_profiles_verified 0 (by omega) prof hprof_mem).2.2.2.2.1 _ hw_loc
    · obtain ⟨prof, φ, hprof_mem, _, hφp, hφq, _, _, _, _, _, hcoeff⟩ :=
        sys.embed_subconfig hval [] List.nodup_nil (by simp) (fun _ h => by simp at h)
          sys.p sys.q hval.p_mem hval.q_mem (fun _ h => by simp at h)
      have hw_loc : [prof.toGateSystem.p, prof.toGateSystem.q] ∈ prof.toGateSystem.D := by
        simp [GateSystem.D]
      have hmap : [prof.toGateSystem.p, prof.toGateSystem.q].map φ = [sys.p, sys.q] := by
        simp [hφp, hφq]
      rw [← hmap, hcoeff [prof.toGateSystem.p, prof.toGateSystem.q]]
      exact (all_local_profiles_verified 0 (by omega) prof hprof_mem).2.2.2.2.1 _ hw_loc
    · obtain ⟨prof, φ, hprof_mem, _, hφp, hφq, _, _, _, _, _, hcoeff⟩ :=
        sys.embed_subconfig hval [] List.nodup_nil (by simp) (fun _ h => by simp at h)
          sys.p sys.q hval.p_mem hval.q_mem (fun _ h => by simp at h)
      have hw_loc : [prof.toGateSystem.p, prof.toGateSystem.p, prof.toGateSystem.q] ∈ prof.toGateSystem.D := by
        simp [GateSystem.D]
      have hmap : [prof.toGateSystem.p, prof.toGateSystem.p, prof.toGateSystem.q].map φ =
          [sys.p, sys.p, sys.q] := by
        simp [hφp, hφq]
      rw [← hmap, hcoeff [prof.toGateSystem.p, prof.toGateSystem.p, prof.toGateSystem.q]]
      exact (all_local_profiles_verified 0 (by omega) prof hprof_mem).2.2.2.2.1 _ hw_loc
    · rcases hv with hv1 | hv0
      · obtain ⟨prof, φ, hprof_mem, _, hφp, _, _, _, _, _, _, hcoeff⟩ :=
          sys.embed_subconfig hval [] List.nodup_nil (by simp) (fun _ h => by simp at h)
            v sys.q hv1 hval.q_mem (fun _ h => by simp at h)
        have hw_loc : [prof.toGateSystem.p, prof.toGateSystem.p] ∈ prof.toGateSystem.D := by
          simp [GateSystem.D]
        have hmap : [prof.toGateSystem.p, prof.toGateSystem.p].map φ = [v, v] := by
          simp [hφp]
        rw [← hmap, hcoeff [prof.toGateSystem.p, prof.toGateSystem.p]]
        exact (all_local_profiles_verified 0 (by omega) prof hprof_mem).2.2.2.2.1 _ hw_loc
      · obtain ⟨prof, φ, hprof_mem, _, _, hφq, _, _, _, _, _, hcoeff⟩ :=
          sys.embed_subconfig hval [] List.nodup_nil (by simp) (fun _ h => by simp at h)
            sys.p v hval.p_mem hv0 (fun _ h => by simp at h)
        have hw_loc : [prof.toGateSystem.q, prof.toGateSystem.q] ∈ prof.toGateSystem.D := by
          simp [GateSystem.D]
        have hmap : [prof.toGateSystem.q, prof.toGateSystem.q].map φ = [v, v] := by
          simp [hφq]
        rw [← hmap, hcoeff [prof.toGateSystem.q, prof.toGateSystem.q]]
        exact (all_local_profiles_verified 0 (by omega) prof hprof_mem).2.2.2.2.1 _ hw_loc
    · obtain ⟨prof, φ, hprof_mem, _, _, _, hgates_map, _, _, _, _, hcoeff⟩ :=
        sys.embed_subconfig hval [g] (List.nodup_singleton g) (by simp)
          (fun g' hg' => by simp at hg'; subst hg'; exact hg)
          x₁Free x₀Free hx1_mem hx0_mem
          (hx_ns_all [g] (fun g' hg' => by simp at hg'; subst hg'; exact hg))
      have hg_ex : ∃ g_loc ∈ prof.toGateSystem.gates, g_loc.map φ = g := by
        have : g ∈ prof.toGateSystem.gates.map (GateSpec.map φ) := by rw [hgates_map]; simp
        exact List.mem_map.mp this
      rcases hg_ex with ⟨g_loc, hg_loc, rfl⟩
      rw [GateSpec.map_clauseWordList, List.mem_map] at hgw
      rcases hgw with ⟨w_loc, hw_loc, rfl⟩
      have hw_D : w_loc ∈ prof.toGateSystem.D := by
        simp only [GateSystem.D, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        right; exact ⟨g_loc, hg_loc, hw_loc⟩
      have hloc := (all_local_profiles_verified 1 (by omega) prof hprof_mem).2.2.2.2.1 _ hw_D
      exact (hcoeff w_loc).trans hloc

/-- **Global Additive Construction Certification (Section 4)**: for EVERY valid `GateSystem A`,
the series `1 + P(A - 1)Q` takes values in `{0, 1}`, vanishes at `[]`, equals `1` on `sys.D`,
has support of word length `≤ 61`, and is a polynomial. -/
theorem GateSystem.additiveSeries_char_and_D {A : Type*} [Fintype A] [DecidableEq A]
    (sys : GateSystem A) (hval : sys.Valid) :
    (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
    (∀ w : List A,
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (∀ w : List A, (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
    (additiveSeries sys.P sys.Q).IsPoly := by
  have hpad_val := sys.pad_valid hval
  have hx1_mem : (Sum.inr 0 : A ⊕ Fin 2) ∈ sys.pad.V₁ := by simp [GateSystem.pad]
  have hx0_mem : (Sum.inr 1 : A ⊕ Fin 2) ∈ sys.pad.V₀ := by simp [GateSystem.pad]
  have hx_free : ∀ g ∈ sys.pad.gates, ∀ i : Fin 3,
      g.slotVar i ≠ (Sum.inr 0 : A ⊕ Fin 2) ∧ g.slotVar i ≠ (Sum.inr 1 : A ⊕ Fin 2) := by
    intro g hg i
    simp only [GateSystem.pad, List.mem_map] at hg
    rcases hg with ⟨g₀, _, rfl⟩
    simp [GateSpec.map_slotVar]
  obtain ⟨hpad_char, hpad_D⟩ :=
    GateSystem.additiveSeries_char_and_D_of_free sys.pad hpad_val
      (Sum.inr 0) (Sum.inr 1) hx1_mem hx0_mem hx_free
  refine ⟨additiveSeries_coeff_nil sys.mem_P_nil sys.mem_Q_nil, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [← sys.additiveSeries_pad_coeff hval w]
    exact hpad_char (w.map Sum.inl)
  · intro w hw
    rw [← sys.additiveSeries_pad_coeff hval w]
    exact hpad_D (w.map Sum.inl) (sys.mem_pad_D hw)
  · intro w hw
    exact sys.additiveSeries_length_le_61 hval hw
  · exact additiveSeries_isPoly sys.P sys.Q

end ProfileEmbedding

end ComplexityFMCInclusion

namespace ComplexityFMCInclusion.Unbounded

open BoundedCodeFactors BinaryNonfreeFactorization ReutenauerFactorization
open ComplexityFMCInclusion
open scoped Polynomial

/-! ## Section 5: YES Direction (`unbounded_yes_positive_completion`, `unbounded_yes_superalphabet`) -/

section YESDirection

private theorem additiveSeries_suppFinset_card_le {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Finset (List A)) (hP0 : [] ∈ P) (hQ0 : [] ∈ Q) :
    (FPS.suppFinset (additiveSeries_isPoly P Q)).card ≤
      P.card * (Fintype.card A + 1) * Q.card := by
  classical
  let M : Finset (List A) := insert [] (Finset.univ.image List.singleton)
  let S : Finset (List A) := (P ×ˢ (M ×ˢ Q)).image (fun x => x.1 ++ x.2.1 ++ x.2.2)
  have hM_card : M.card ≤ Fintype.card A + 1 := by
    calc
      M.card ≤ (Finset.univ.image (List.singleton : A → List A)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset A).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
      _ = Fintype.card A + 1 := by rw [Finset.card_univ]
  have hS_card : S.card ≤ P.card * (Fintype.card A + 1) * Q.card := by
    calc
      S.card ≤ (P ×ˢ (M ×ˢ Q)).card := Finset.card_image_le
      _ = P.card * (M.card * Q.card) := by simp [Finset.card_product]
      _ = P.card * M.card * Q.card := by ring
      _ ≤ P.card * (Fintype.card A + 1) * Q.card :=
        Nat.mul_le_mul_right Q.card (Nat.mul_le_mul_left P.card hM_card)
  refine le_trans (Finset.card_le_card ?_) hS_card
  intro w hw
  rw [FPS.mem_suppFinset] at hw
  have hne : w ≠ [] := by
    intro hnil
    subst hnil
    exact hw (additiveSeries_coeff_nil hP0 hQ0)
  have hterm : ((FPS.char (P : Set (List A)) : FPS A ℤ) * (FPS.alpha A - 1) *
      FPS.char (Q : Set (List A))).coeff w ≠ 0 := by
    simpa [additiveSeries, hne] using hw
  rw [ReutenauerFactorization.mul_coeff] at hterm
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  have hQmem : w.drop i ∈ Q := by
    by_contra hnot
    have h0 : (FPS.char (Q : Set (List A)) : FPS A ℤ).coeff (w.drop i) = 0 :=
      FPS.char_coeff_not_mem hnot
    exact hi (by simp [h0])
  have hPA : ((FPS.char (P : Set (List A)) : FPS A ℤ) *
      (FPS.alpha A - 1)).coeff (w.take i) ≠ 0 := by
    intro h0
    exact hi (by simp [h0])
  rw [ReutenauerFactorization.mul_coeff] at hPA
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPA
  have hPmem : (w.take i).take j ∈ P := by
    by_contra hnot
    have h0 : (FPS.char (P : Set (List A)) : FPS A ℤ).coeff ((w.take i).take j) = 0 :=
      FPS.char_coeff_not_mem hnot
    exact hj (by simp [h0])
  have hA1 : (FPS.alpha A - 1 : FPS A ℤ).coeff ((w.take i).drop j) ≠ 0 := by
    intro h0
    exact hj (by simp [h0])
  have hMmem : (w.take i).drop j ∈ M := by
    cases hm : (w.take i).drop j with
    | nil => exact Finset.mem_insert_self _ _
    | cons a t =>
      cases t with
      | nil =>
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      | cons b s =>
        exfalso
        apply hA1
        rw [hm]
        simp [ReutenauerFactorization.sub_coeff, FPS.alpha_coeff, ReutenauerFactorization.one_coeff]
  refine Finset.mem_image.mpr ⟨((w.take i).take j, ((w.take i).drop j, w.drop i)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨hPmem, Finset.mem_product.mpr ⟨hMmem, hQmem⟩⟩
  · dsimp
    rw [List.take_append_drop, List.take_append_drop]

private theorem list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := hk a (by simp)
    have hrest := ih (fun x hx => hk x (by simp [hx]))
    nlinarith

private theorem rowLocalP_length_le_30 (b₁ b₂ b₃ : Bool) : (rowLocalP b₁ b₂ b₃).length ≤ 30 := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem rowLocalQ_length_le_7 (b₁ b₂ b₃ : Bool) : (rowLocalQ b₁ b₂ b₃).length ≤ 7 := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem rowAnnH_le_15 (b₁ b₂ b₃ : Bool) : rowAnnH b₁ b₂ b₃ ≤ 15 := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem gateSpec_localPWords_length_le {A : Type*} (g : GateSpec A) :
    g.localPWords.length ≤ 30 := by
  simpa [GateSpec.localPWords] using rowLocalP_length_le_30 g.b₁ g.b₂ g.b₃

private theorem gateSpec_localQWords_length_le {A : Type*} (g : GateSpec A) :
    g.localQWords.length ≤ 7 := by
  simpa [GateSpec.localQWords] using rowLocalQ_length_le_7 g.b₁ g.b₂ g.b₃

private theorem gateSpec_slotPWords_length_le {A : Type*} (g : GateSpec A) :
    g.slotPWords.length ≤ 33 := by
  have hfin : (List.finRange 3) = [0, 1, 2] := by decide
  dsimp [GateSpec.slotPWords]
  rw [hfin]
  by_cases h0 : g.slotVal 0 <;> by_cases h1 : g.slotVal 1 <;> by_cases h2 : g.slotVal 2 <;>
    simp [h0, h1, h2, slotDist]

private theorem gateSpec_slotQWords_length_le {A : Type*} (g : GateSpec A) :
    g.slotQWords.length ≤ 33 := by
  have hfin : (List.finRange 3) = [0, 1, 2] := by decide
  dsimp [GateSpec.slotQWords]
  rw [hfin]
  by_cases h0 : g.slotVal 0 <;> by_cases h1 : g.slotVal 1 <;> by_cases h2 : g.slotVal 2 <;>
    simp [h0, h1, h2, slotDist]

private theorem gateSystem_extWordsFrom_length_le {A : Type*} [DecidableEq A]
    (sys : GateSystem A) (u : List A) :
    (sys.extWordsFrom u).length ≤ sys.gates.length * 44 := by
  refine list_flatMap_length_le sys.gates _ 44 fun g _ => ?_
  rw [List.length_append]
  have ha : (if u.getLast? != some (g.letter .c) then
      (List.range (rowAnnH g.b₁ g.b₂ g.b₃ - 1)).map fun k =>
        u ++ List.replicate (k + 1) (g.letter .c) else []).length ≤ 14 := by
    have hrow := rowAnnH_le_15 g.b₁ g.b₂ g.b₃
    split_ifs
    · simp; omega
    · simp
  have hb : ((List.finRange 3).flatMap fun i =>
      if !g.slotVal i then
        (List.range (slotDist i)).map fun t =>
          u ++ [g.letter (GateSpec.slotL i)] ++ List.replicate t (g.letter .c)
      else []).length ≤ 30 := by
    have hfin : (List.finRange 3) = [0, 1, 2] := by decide
    rw [hfin]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have h0 : (if !g.slotVal 0 then (List.range (slotDist 0)).map fun t =>
        u ++ [g.letter (GateSpec.slotL 0)] ++ List.replicate t (g.letter .c) else []).length ≤ 5 := by
      split_ifs <;> simp [slotDist]
    have h1 : (if !g.slotVal 1 then (List.range (slotDist 1)).map fun t =>
        u ++ [g.letter (GateSpec.slotL 1)] ++ List.replicate t (g.letter .c) else []).length ≤ 10 := by
      split_ifs <;> simp [slotDist]
    have h2 : (if !g.slotVal 2 then (List.range (slotDist 2)).map fun t =>
        u ++ [g.letter (GateSpec.slotL 2)] ++ List.replicate t (g.letter .c) else []).length ≤ 15 := by
      split_ifs <;> simp [slotDist]
    omega
  omega

private theorem mkGateSystem_PQ_card_le (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool) :
    let sys := mkGateSystem Φ val
    sys.P.card ≤ 12000 * (Φ.numVars + Φ.clauses.length + 1) ^ 2 ∧
      sys.Q.card ≤ 82 * (Φ.numVars + Φ.clauses.length + 1) := by
  intro sys
  set K : ℕ := Φ.numVars + Φ.clauses.length + 1
  have hgates : sys.gates.length ≤ 2 * K := by
    dsimp [sys, mkGateSystem]
    rw [List.length_append, List.length_flatMap, List.length_map, List.length_finRange]
    have hconst : ((List.finRange Φ.numVars).map fun v =>
        [varGate1Spec Φ val v, varGate2Spec Φ val v].length).sum = 2 * Φ.numVars := by
      have hfun : (fun v : Fin Φ.numVars => [varGate1Spec Φ val v, varGate2Spec Φ val v].length) =
          fun _ => 2 := rfl
      rw [List.map_congr_left (fun v _ => congrFun hfun v), sum_const_list, List.length_finRange]
      ring
    rw [hconst]
    omega
  have hV1 : sys.V₁.card ≤ K := by
    dsimp [sys, mkGateSystem]
    calc
      (insert (pLetter Φ) ((Finset.univ : Finset (Fin Φ.numVars)).image
          fun v => if val v then xPosLetter Φ v else xNegLetter Φ v)).card
        ≤ ((Finset.univ : Finset (Fin Φ.numVars)).image
            fun v => if val v then xPosLetter Φ v else xNegLetter Φ v).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin Φ.numVars)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = Φ.numVars + 1 := by simp
      _ ≤ K := by omega
  have hV0 : sys.V₀.card ≤ K := by
    dsimp [sys, mkGateSystem]
    calc
      (insert (qLetter Φ) ((Finset.univ : Finset (Fin Φ.numVars)).image
          fun v => if val v then xNegLetter Φ v else xPosLetter Φ v)).card
        ≤ ((Finset.univ : Finset (Fin Φ.numVars)).image
            fun v => if val v then xNegLetter Φ v else xPosLetter Φ v).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin Φ.numVars)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = Φ.numVars + 1 := by simp
      _ ≤ K := by omega
  have hP0 : sys.P₀.card ≤ 128 * K := by
    have hl : (sys.gates.flatMap fun g => g.localPWords ++ g.slotPWords).length ≤
        sys.gates.length * 63 := by
      refine list_flatMap_length_le sys.gates _ 63 fun g _ => ?_
      rw [List.length_append]
      have h1 := gateSpec_localPWords_length_le g
      have h2 := gateSpec_slotPWords_length_le g
      omega
    calc
      sys.P₀.card ≤ (insert [] (sys.V₁.image fun v => [v])).card +
          (sys.gates.flatMap fun g => g.localPWords ++ g.slotPWords).toFinset.card :=
        Finset.card_union_le _ _
      _ ≤ ((sys.V₁.image fun v => [v]).card + 1) +
          (sys.gates.flatMap fun g => g.localPWords ++ g.slotPWords).length :=
        Nat.add_le_add (Finset.card_insert_le _ _) (List.toFinset_card_le _)
      _ ≤ (sys.V₁.card + 1) + sys.gates.length * 63 :=
        Nat.add_le_add (Nat.add_le_add_right Finset.card_image_le 1) hl
      _ ≤ (K + 1) + (2 * K) * 63 := by omega
      _ ≤ 128 * K := by omega
  have hQ : sys.Q.card ≤ 82 * K := by
    have hl : (sys.gates.flatMap fun g => g.localQWords ++ g.slotQWords).length ≤
        sys.gates.length * 40 := by
      refine list_flatMap_length_le sys.gates _ 40 fun g _ => ?_
      rw [List.length_append]
      have h1 := gateSpec_localQWords_length_le g
      have h2 := gateSpec_slotQWords_length_le g
      omega
    calc
      sys.Q.card ≤ (insert [] (sys.V₀.image fun v => [v])).card +
          (sys.gates.flatMap fun g => g.localQWords ++ g.slotQWords).toFinset.card :=
        Finset.card_union_le _ _
      _ ≤ ((sys.V₀.image fun v => [v]).card + 1) +
          (sys.gates.flatMap fun g => g.localQWords ++ g.slotQWords).length :=
        Nat.add_le_add (Finset.card_insert_le _ _) (List.toFinset_card_le _)
      _ ≤ (sys.V₀.card + 1) + sys.gates.length * 40 :=
        Nat.add_le_add (Nat.add_le_add_right Finset.card_image_le 1) hl
      _ ≤ (K + 1) + (2 * K) * 40 := by omega
      _ ≤ 82 * K := by omega
  have hE : sys.E.card ≤ 128 * K := by
    calc
      sys.E.card ≤ sys.P₀.card := by
        simpa [GateSystem.E, reentrySet] using Finset.card_filter_le sys.P₀ _
      _ ≤ 128 * K := hP0
  have hP : sys.P.card ≤ 12000 * K ^ 2 := by
    have hbi : (sys.E.biUnion fun u => (sys.extWordsFrom u).toFinset).card ≤
        sys.E.card * (88 * K) := by
      calc
        (sys.E.biUnion fun u => (sys.extWordsFrom u).toFinset).card
          ≤ ∑ u ∈ sys.E, (sys.extWordsFrom u).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ sys.E, (88 * K) := by
          refine Finset.sum_le_sum fun u _ => ?_
          calc
            (sys.extWordsFrom u).toFinset.card ≤ (sys.extWordsFrom u).length :=
              List.toFinset_card_le _
            _ ≤ sys.gates.length * 44 := gateSystem_extWordsFrom_length_le sys u
            _ ≤ (2 * K) * 44 := Nat.mul_le_mul_right 44 hgates
            _ = 88 * K := by ring
        _ = sys.E.card * (88 * K) := by simp
    calc
      sys.P.card ≤ sys.P₀.card + (sys.E.biUnion fun u => (sys.extWordsFrom u).toFinset).card :=
        Finset.card_union_le _ _
      _ ≤ 128 * K + sys.E.card * (88 * K) := Nat.add_le_add hP0 hbi
      _ ≤ 128 * K + (128 * K) * (88 * K) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hE) _
      _ ≤ 12000 * K ^ 2 := by
        have hK1 : 1 ≤ K := by omega
        nlinarith
  exact ⟨hP, hQ⟩

/-- **YES direction with explicit witness**: given a satisfying NAE-3SAT assignment `val` for `Φ`,
the global additive construction `sys := mkGateSystem Φ val` produces a finite maximal completion `C`
over `UnboundedAlpha Φ` with positive factorization `C - 1 = P * (A - 1) * Q`, word length `≤ 61`,
and explicit polynomial size bound `C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1)^4`. -/
theorem unbounded_yes_positive_completion_of_val (Φ : NAE3Formula) (val : Fin Φ.numVars → Bool)
    (hval : ∀ cl ∈ Φ.clauses,
      ¬ (evalLit val cl.1 = evalLit val cl.2.1 ∧ evalLit val cl.2.1 = evalLit val cl.2.2)) :
    let sys := mkGateSystem Φ val
    ∃ C : Finset (List (UnboundedAlpha Φ)),
      IsMaximalCode (C : Set (List (UnboundedAlpha Φ))) ∧
      [] ∈ sys.P ∧
      [] ∈ sys.Q ∧
      (FPS.char (C : Set (List (UnboundedAlpha Φ))) : FPS (UnboundedAlpha Φ) ℤ) - 1 =
        FPS.char (sys.P : Set _) * (FPS.alpha (UnboundedAlpha Φ) - 1) *
          FPS.char (sys.Q : Set _) ∧
      (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) ⊆ (C : Set _) ∧
      (∀ w ∈ C, w.length ≤ 61) ∧
      C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 4 := by
  intro sys
  have hsys_valid : sys.Valid := mkGateSystem_valid Φ val hval
  obtain ⟨hnil, h01, hD, hlen, hpoly⟩ := sys.additiveSeries_char_and_D hsys_valid
  let C : Finset (List (UnboundedAlpha Φ)) := FPS.suppFinset hpoly
  have hC_char : (FPS.char (C : Set (List (UnboundedAlpha Φ))) : FPS (UnboundedAlpha Φ) ℤ) =
      additiveSeries sys.P sys.Q := by
    ext w
    rw [FPS.char_coeff]
    have hmem : w ∈ (C : Set (List (UnboundedAlpha Φ))) ↔
        (additiveSeries sys.P sys.Q).coeff w ≠ 0 := by
      exact FPS.mem_suppFinset hpoly
    rcases h01 w with h0 | h1
    · have hnot : w ∉ (C : Set (List (UnboundedAlpha Φ))) := fun h => (hmem.mp h) h0
      simp [hnot, h0]
    · have hin : w ∈ (C : Set (List (UnboundedAlpha Φ))) := hmem.mpr (by rw [h1]; decide)
      simp [hin, h1]
  have hC0 : ([] : List (UnboundedAlpha Φ)) ∉ (C : Set (List (UnboundedAlpha Φ))) := by
    rw [Finset.mem_coe, FPS.mem_suppFinset hpoly]
    simpa using hnil
  have heq_fps : (FPS.char (C : Set (List (UnboundedAlpha Φ))) : FPS (UnboundedAlpha Φ) ℤ) - 1 =
      FPS.char (sys.P : Set _) * (FPS.alpha (UnboundedAlpha Φ) - 1) * FPS.char (sys.Q : Set _) := by
    rw [hC_char, additiveSeries, add_sub_cancel_left]
  have heq_ws : wsSub (wsChar (C : Set (List (UnboundedAlpha Φ))))
        (wsOne : WordSeries (UnboundedAlpha Φ) ℤ) =
      wsMul (wsChar (sys.P : Set _))
        (wsMul (wsSub (wsAlpha (UnboundedAlpha Φ)) wsOne) (wsChar (sys.Q : Set _))) := by
    ext w
    have hw := congrArg (fun F : FPS (UnboundedAlpha Φ) ℤ => F.coeff w) heq_fps
    change (FPS.char (C : Set _) - 1 : FPS (UnboundedAlpha Φ) ℤ).coeff w =
        ((FPS.char (sys.P : Set _) * ((FPS.alpha (UnboundedAlpha Φ) - 1) *
          FPS.char (sys.Q : Set _)) : FPS (UnboundedAlpha Φ) ℤ)).coeff w
    rw [← mul_assoc]
    exact hw
  obtain ⟨_, hmax, _⟩ := reutenauer_converse_char hC0
    (FPS.isPoly_char_of_finite sys.P.finite_toSet)
    (FPS.isPoly_char_of_finite sys.Q.finite_toSet) heq_ws
  have hsub : (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) ⊆ (C : Set _) := by
    intro w hw
    have hwD : w ∈ sys.D := by rwa [mkGateSystem_D_eq]
    rw [Finset.mem_coe, FPS.mem_suppFinset hpoly, hD w hwD]
    decide
  have hlenC : ∀ w ∈ C, w.length ≤ 61 := by
    intro w hw
    rw [FPS.mem_suppFinset hpoly] at hw
    exact hlen w hw
  have hcardC : C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 4 := by
    obtain ⟨hPcard, hQcard⟩ := mkGateSystem_PQ_card_le Φ val
    have hsupp := additiveSeries_suppFinset_card_le sys.P sys.Q sys.mem_P_nil sys.mem_Q_nil
    have hA : Fintype.card (UnboundedAlpha Φ) + 1 ≤ 20 * (Φ.numVars + Φ.clauses.length + 1) := by
      simp [Fintype.card_fin]
      omega
    set K : ℕ := Φ.numVars + Φ.clauses.length + 1
    calc
      C.card ≤ sys.P.card * (Fintype.card (UnboundedAlpha Φ) + 1) * sys.Q.card := hsupp
      _ ≤ (12000 * K ^ 2) * (20 * K) * (82 * K) :=
        Nat.mul_le_mul (Nat.mul_le_mul hPcard hA) hQcard
      _ = 19680000 * K ^ 4 := by ring
      _ ≤ 20000000 * K ^ 4 := Nat.mul_le_mul_right (K ^ 4) (by decide)
  exact ⟨C, hmax, sys.mem_P_nil, sys.mem_Q_nil, heq_fps, hsub, hlenC, hcardC⟩

/-- **YES direction over `UnboundedAlpha Φ`** (Theorem 1, YES side): if `Φ` is NAE-3SAT
satisfiable, then `unboundedDict Φ` admits a positive finite maximal completion `C` over
`UnboundedAlpha Φ` with `C - 1 = P * (A - 1) * Q`, `[] ∈ P`, `[] ∈ Q`, word length `≤ 61`,
and polynomial size bound `C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1)^4`. -/
theorem unbounded_yes_positive_completion (Φ : NAE3Formula) (hsat : Φ.Satisfiable) :
    ∃ (C P Q : Finset (List (UnboundedAlpha Φ))),
      IsMaximalCode (C : Set (List (UnboundedAlpha Φ))) ∧
      [] ∈ P ∧
      [] ∈ Q ∧
      (FPS.char (C : Set (List (UnboundedAlpha Φ))) : FPS (UnboundedAlpha Φ) ℤ) - 1 =
        FPS.char (P : Set _) * (FPS.alpha (UnboundedAlpha Φ) - 1) * FPS.char (Q : Set _) ∧
      (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) ⊆ (C : Set _) ∧
      (∀ w ∈ C, w.length ≤ 61) ∧
      C.card ≤ 20000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 4 := by
  rcases hsat with ⟨val, hval⟩
  obtain ⟨C, hmax, hP0, hQ0, heq, hsub, hlen, hcard⟩ :=
    unbounded_yes_positive_completion_of_val Φ val hval
  exact ⟨C, (mkGateSystem Φ val).P, (mkGateSystem Φ val).Q, hmax, hP0, hQ0, heq, hsub, hlen, hcard⟩

/-- **YES direction over ANY finite superalphabet `A'`**: if `Φ` is NAE-3SAT satisfiable and
`ι : UnboundedAlpha Φ → A'` is any injective embedding into a finite alphabet `A'`, then the
lifted additive factorization `1 + ι(P) * (A' - 1) * ι(Q)` produces a positive finite maximal
completion `C'` over `A'` containing `List.map ι '' (unboundedDict Φ)` with word length `≤ 61`
and polynomial size bound `C'.card ≤ 1000000 * (Φ.numVars + Φ.clauses.length + 1)^3 * (|A'| + 1)`. -/
theorem unbounded_yes_superalphabet (Φ : NAE3Formula) (hsat : Φ.Satisfiable)
    {A' : Type*} [Fintype A'] [DecidableEq A']
    (ι : UnboundedAlpha Φ → A') (hι : Function.Injective ι) :
    ∃ (C' P' Q' : Finset (List A')),
      IsMaximalCode (C' : Set (List A')) ∧
      [] ∈ P' ∧
      [] ∈ Q' ∧
      (FPS.char (C' : Set (List A')) : FPS A' ℤ) - 1 =
        FPS.char (P' : Set _) * (FPS.alpha A' - 1) * FPS.char (Q' : Set _) ∧
      List.map ι '' (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) ⊆ (C' : Set _) ∧
      (∀ w ∈ C', w.length ≤ 61) ∧
      C'.card ≤ 1000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 3 * (Fintype.card A' + 1) := by
  rcases hsat with ⟨val, hval⟩
  let sys := mkGateSystem Φ val
  have hsys_valid : sys.Valid := mkGateSystem_valid Φ val hval
  obtain ⟨_, h01, hD, _, _⟩ := sys.additiveSeries_char_and_D hsys_valid
  let P' : Finset (List A') := sys.P.image (List.map ι)
  let Q' : Finset (List A') := sys.Q.image (List.map ι)
  have hP'0 : ([] : List A') ∈ P' := Finset.mem_image.mpr ⟨[], sys.mem_P_nil, rfl⟩
  have hQ'0 : ([] : List A') ∈ Q' := Finset.mem_image.mpr ⟨[], sys.mem_Q_nil, rfl⟩
  have hnil' : (additiveSeries P' Q').coeff [] = 0 := additiveSeries_coeff_nil hP'0 hQ'0
  have hpoly' : (additiveSeries P' Q').IsPoly := additiveSeries_isPoly P' Q'
  have hmap_inj : Function.Injective (List.map ι) := List.map_injective_iff.mpr hι
  have hrestrict : FPS.restrictRingHom ι (additiveSeries P' Q') = additiveSeries sys.P sys.Q := by
    have hP_res : FPS.restrictRingHom ι (FPS.char (P' : Set (List A')) : FPS A' ℤ) =
        FPS.char (sys.P : Set (List (UnboundedAlpha Φ))) := by
      ext u
      rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
      have hiff : u.map ι ∈ (P' : Set (List A')) ↔ u ∈ (sys.P : Set (List (UnboundedAlpha Φ))) := by
        simp only [P', Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨u₀, hu₀, heq⟩
          rw [← hmap_inj heq]
          exact hu₀
        · intro hu
          exact ⟨u, hu, rfl⟩
      by_cases hu : u ∈ (sys.P : Set (List (UnboundedAlpha Φ)))
      · simp [hiff.mpr hu, hu]
      · simp [mt hiff.mp hu, hu]
    have hQ_res : FPS.restrictRingHom ι (FPS.char (Q' : Set (List A')) : FPS A' ℤ) =
        FPS.char (sys.Q : Set (List (UnboundedAlpha Φ))) := by
      ext u
      rw [FPS.restrictRingHom_coeff, FPS.char_coeff, FPS.char_coeff]
      have hiff : u.map ι ∈ (Q' : Set (List A')) ↔ u ∈ (sys.Q : Set (List (UnboundedAlpha Φ))) := by
        simp only [Q', Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨u₀, hu₀, heq⟩
          rw [← hmap_inj heq]
          exact hu₀
        · intro hu
          exact ⟨u, hu, rfl⟩
      by_cases hu : u ∈ (sys.Q : Set (List (UnboundedAlpha Φ)))
      · simp [hiff.mpr hu, hu]
      · simp [mt hiff.mp hu, hu]
    have hA_res : FPS.restrictRingHom ι (FPS.alpha A' : FPS A' ℤ) =
        FPS.alpha (UnboundedAlpha Φ) := by
      ext u
      rw [FPS.restrictRingHom_coeff, FPS.alpha_coeff, FPS.alpha_coeff, List.length_map]
    simp only [additiveSeries, map_add, map_one, map_mul, map_sub, hP_res, hA_res, hQ_res]
  have h01' : ∀ w : List A',
      (additiveSeries P' Q').coeff w = 0 ∨ (additiveSeries P' Q').coeff w = 1 := by
    intro w
    by_cases hrange : ∀ a ∈ w, a ∈ Set.range ι
    · have hex : ∃ u : List (UnboundedAlpha Φ), u.map ι = w := by
        clear h01 hD hrestrict
        induction w with
        | nil => exact ⟨[], rfl⟩
        | cons a t ih =>
          obtain ⟨x, rfl⟩ := hrange a (by simp)
          obtain ⟨u, rfl⟩ := ih (fun b hb => hrange b (by simp [hb]))
          exact ⟨x :: u, rfl⟩
      rcases hex with ⟨u, rfl⟩
      have hc : (additiveSeries P' Q').coeff (u.map ι) = (additiveSeries sys.P sys.Q).coeff u := by
        rw [← FPS.restrictRingHom_coeff ι, hrestrict]
      rw [hc]
      exact h01 u
    · push Not at hrange
      rcases hrange with ⟨a, ha_mem, ha_not⟩
      rcases List.mem_iff_getElem.mp ha_mem with ⟨k, hk_lt, rfl⟩
      let pref : List A' := w.take k
      let suf : List A' := w.drop (k + 1)
      have hpref_len : pref.length = k := List.length_take_of_le (Nat.le_of_lt hk_lt)
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hk_lt)
      have hPQ_zero : ((FPS.char (P' : Set (List A')) : FPS A' ℤ) *
          FPS.char (Q' : Set (List A'))).coeff w = 0 := by
        rw [ReutenauerFactorization.mul_coeff]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : k < i.val
        · have hnotP : w.take i ∉ (P' : Set (List A')) := by
            intro hmem
            simp only [P', Finset.mem_coe, Finset.mem_image] at hmem
            rcases hmem with ⟨u, _, hu⟩
            have ha_in : w[k] ∈ w.take i := by
              rw [List.mem_iff_getElem]
              have hlen_take : (w.take i).length = min i.val w.length := List.length_take
              refine ⟨k, by omega, ?_⟩
              rw [List.getElem_take]
            rw [← hu, List.mem_map] at ha_in
            rcases ha_in with ⟨x, _, hx⟩
            exact ha_not ⟨x, hx⟩
          rw [FPS.char_coeff_not_mem hnotP, zero_mul]
        · have hi_le : i.val ≤ k := Nat.le_of_not_lt hi
          have hnotQ : w.drop i ∉ (Q' : Set (List A')) := by
            intro hmem
            simp only [Q', Finset.mem_coe, Finset.mem_image] at hmem
            rcases hmem with ⟨u, _, hu⟩
            have ha_in : w[k] ∈ w.drop i := by
              rw [List.mem_iff_getElem]
              refine ⟨k - i.val, by rw [List.length_drop]; omega, ?_⟩
              rw [List.getElem_drop]
              have hidx : i.val + (k - i.val) = k := by omega
              simp [hidx]
            rw [← hu, List.mem_map] at ha_in
            rcases ha_in with ⟨x, _, hx⟩
            exact ha_not ⟨x, hx⟩
          rw [FPS.char_coeff_not_mem hnotQ, mul_zero]
      have hPAQ : ((FPS.char (P' : Set (List A')) : FPS A' ℤ) * FPS.alpha A' *
          FPS.char (Q' : Set (List A'))).coeff w =
          if pref ∈ P' ∧ suf ∈ Q' then 1 else 0 := by
        rw [ReutenauerFactorization.mul_coeff]
        let i₀ : Fin (w.length + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
        have hsum_i : (∑ i : Fin (w.length + 1),
            ((FPS.char (P' : Set (List A')) : FPS A' ℤ) * FPS.alpha A').coeff (w.take i) *
              (FPS.char (Q' : Set (List A')) : FPS A' ℤ).coeff (w.drop i)) =
            ((FPS.char (P' : Set (List A')) : FPS A' ℤ) * FPS.alpha A').coeff (w.take i₀) *
              (FPS.char (Q' : Set (List A')) : FPS A' ℤ).coeff (w.drop i₀) := by
          refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
          have hne_val : i.val ≠ k + 1 := fun h => hi (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have hi_le : i.val ≤ k := Nat.lt_succ_iff.mp hlt
            have hnotQ : w.drop i ∉ (Q' : Set (List A')) := by
              intro hmem
              simp only [Q', Finset.mem_coe, Finset.mem_image] at hmem
              rcases hmem with ⟨u, _, hu⟩
              have ha_in : w[k] ∈ w.drop i := by
                rw [List.mem_iff_getElem]
                refine ⟨k - i.val, by rw [List.length_drop]; omega, ?_⟩
                rw [List.getElem_drop]
                have hidx : i.val + (k - i.val) = k := by omega
                simp [hidx]
              rw [← hu, List.mem_map] at ha_in
              rcases ha_in with ⟨x, _, hx⟩
              exact ha_not ⟨x, hx⟩
            rw [FPS.char_coeff_not_mem hnotQ, mul_zero]
          · have hPA0 : ((FPS.char (P' : Set (List A')) : FPS A' ℤ) *
                FPS.alpha A').coeff (w.take i) = 0 := by
              rw [ReutenauerFactorization.mul_coeff]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hi_le : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
              have htake_len : (w.take i).length = i.val := List.length_take_of_le hi_le
              have hj_le : j.val ≤ (w.take i).length := Nat.lt_succ_iff.mp j.isLt
              by_cases hj : j.val + 1 = i.val
              · have hk_lt_j : k < j.val := by omega
                have hnotP : (w.take i).take j ∉ (P' : Set (List A')) := by
                  intro hmem
                  simp only [P', Finset.mem_coe, Finset.mem_image] at hmem
                  rcases hmem with ⟨u, _, hu⟩
                  have ha_in : w[k] ∈ (w.take i).take j := by
                    rw [List.mem_iff_getElem]
                    have hlen_tj : ((w.take i).take j).length = min j.val (w.take i).length :=
                      List.length_take
                    refine ⟨k, by omega, ?_⟩
                    rw [List.getElem_take, List.getElem_take]
                  rw [← hu, List.mem_map] at ha_in
                  rcases ha_in with ⟨x, _, hx⟩
                  exact ha_not ⟨x, hx⟩
                rw [FPS.char_coeff_not_mem hnotP, zero_mul]
              · have hlen_d : ((w.take i).drop j).length = (w.take i).length - j.val := List.length_drop
                have hne1 : ((w.take i).drop j).length ≠ 1 := by omega
                rw [FPS.alpha_coeff, if_neg hne1, mul_zero]
            rw [hPA0, zero_mul]
        rw [hsum_i]
        have hdrop_i0 : w.drop i₀ = suf := rfl
        have htake_i0_len : (w.take i₀).length = k + 1 :=
          List.length_take_of_le (Nat.succ_le_of_lt hk_lt)
        let j₀ : Fin ((w.take i₀).length + 1) := ⟨k, by omega⟩
        have hPA_i0 : ((FPS.char (P' : Set (List A')) : FPS A' ℤ) *
            FPS.alpha A').coeff (w.take i₀) =
            (FPS.char (P' : Set (List A')) : FPS A' ℤ).coeff pref := by
          rw [ReutenauerFactorization.mul_coeff]
          have hsum_j : (∑ j : Fin ((w.take i₀).length + 1),
              (FPS.char (P' : Set (List A')) : FPS A' ℤ).coeff ((w.take i₀).take j) *
                (FPS.alpha A' : FPS A' ℤ).coeff ((w.take i₀).drop j)) =
              (FPS.char (P' : Set (List A')) : FPS A' ℤ).coeff ((w.take i₀).take j₀) *
                (FPS.alpha A' : FPS A' ℤ).coeff ((w.take i₀).drop j₀) := by
            refine Finset.sum_eq_single j₀ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)
            have hj_ne : j.val ≠ k := fun h => hj (Fin.ext h)
            have hlen_d : ((w.take i₀).drop j).length = (w.take i₀).length - j.val := List.length_drop
            have hne1 : ((w.take i₀).drop j).length ≠ 1 := by omega
            rw [FPS.alpha_coeff, if_neg hne1, mul_zero]
          rw [hsum_j]
          have hlen_d0 : ((w.take i₀).drop j₀).length = (w.take i₀).length - j₀.val := List.length_drop
          have hlen1 : ((w.take i₀).drop j₀).length = 1 := by
            have hj0 : j₀.val = k := rfl
            omega
          have htake_j0 : (w.take i₀).take j₀ = pref := by
            dsimp [pref, i₀, j₀]
            rw [List.take_take]
            simp
          rw [htake_j0, FPS.alpha_coeff, if_pos hlen1, mul_one]
        rw [hPA_i0, hdrop_i0, FPS.char_coeff, FPS.char_coeff]
        by_cases hp : pref ∈ P' <;> by_cases hq : suf ∈ Q' <;> simp [hp, hq]
      have hcoeff_w : (additiveSeries P' Q').coeff w =
          ((FPS.char (P' : Set (List A')) : FPS A' ℤ) * FPS.alpha A' *
            FPS.char (Q' : Set (List A'))).coeff w -
          ((FPS.char (P' : Set (List A')) : FPS A' ℤ) *
            FPS.char (Q' : Set (List A'))).coeff w := by
        have hdecomp : additiveSeries P' Q' = 1 +
            (FPS.char (P' : Set (List A')) * FPS.alpha A' * FPS.char (Q' : Set (List A')) -
              FPS.char (P' : Set (List A')) * FPS.char (Q' : Set (List A'))) := by
          unfold additiveSeries
          rw [mul_sub, mul_one, sub_mul]
        rw [hdecomp, ReutenauerFactorization.add_coeff, ReutenauerFactorization.one_coeff,
          if_neg hw_ne, zero_add, ReutenauerFactorization.sub_coeff]
      rw [hcoeff_w, hPAQ, hPQ_zero, sub_zero]
      by_cases hps : pref ∈ P' ∧ suf ∈ Q'
      · right; simp [hps]
      · left; simp [hps]
  let C' : Finset (List A') := FPS.suppFinset hpoly'
  have hC'_char : (FPS.char (C' : Set (List A')) : FPS A' ℤ) = additiveSeries P' Q' := by
    ext w
    rw [FPS.char_coeff]
    have hmem : w ∈ (C' : Set (List A')) ↔ (additiveSeries P' Q').coeff w ≠ 0 :=
      FPS.mem_suppFinset hpoly'
    rcases h01' w with h0 | h1
    · have hnot : w ∉ (C' : Set (List A')) := fun h => (hmem.mp h) h0
      simp [hnot, h0]
    · have hin : w ∈ (C' : Set (List A')) := hmem.mpr (by rw [h1]; decide)
      simp [hin, h1]
  have hC'0 : ([] : List A') ∉ (C' : Set (List A')) := by
    rw [Finset.mem_coe, FPS.mem_suppFinset hpoly']
    simpa using hnil'
  have heq_fps : (FPS.char (C' : Set (List A')) : FPS A' ℤ) - 1 =
      FPS.char (P' : Set _) * (FPS.alpha A' - 1) * FPS.char (Q' : Set _) := by
    rw [hC'_char, additiveSeries, add_sub_cancel_left]
  have heq_ws : wsSub (wsChar (C' : Set (List A'))) (wsOne : WordSeries A' ℤ) =
      wsMul (wsChar (P' : Set _))
        (wsMul (wsSub (wsAlpha A') wsOne) (wsChar (Q' : Set _))) := by
    ext w
    have hw := congrArg (fun F : FPS A' ℤ => F.coeff w) heq_fps
    change (FPS.char (C' : Set _) - 1 : FPS A' ℤ).coeff w =
        ((FPS.char (P' : Set _) * ((FPS.alpha A' - 1) *
          FPS.char (Q' : Set _)) : FPS A' ℤ)).coeff w
    rw [← mul_assoc]
    exact hw
  obtain ⟨_, hmax', _⟩ := reutenauer_converse_char hC'0
    (FPS.isPoly_char_of_finite P'.finite_toSet)
    (FPS.isPoly_char_of_finite Q'.finite_toSet) heq_ws
  have hsub' : List.map ι '' (unboundedDict Φ : Set (List (UnboundedAlpha Φ))) ⊆ (C' : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    have hwD : w ∈ sys.D := by rwa [mkGateSystem_D_eq]
    rw [Finset.mem_coe, FPS.mem_suppFinset hpoly']
    have hc : (additiveSeries P' Q').coeff (w.map ι) = (additiveSeries sys.P sys.Q).coeff w := by
      rw [← FPS.restrictRingHom_coeff ι, hrestrict]
    rw [hc, hD w hwD]
    decide
  have hdP' : ∀ u ∈ P', u.length ≤ 35 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
    rw [List.length_map]
    exact sys.deg_P_le_35 hsys_valid u₀ hu₀
  have hdQ' : ∀ v ∈ Q', v.length ≤ 25 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
    rw [List.length_map]
    exact sys.deg_Q_le_25 hsys_valid v₀ hv₀
  have hlenC' : ∀ w ∈ C', w.length ≤ 61 := by
    intro w hw
    rw [FPS.mem_suppFinset hpoly'] at hw
    exact additiveSeries_length_le hP'0 hQ'0 hdP' hdQ' hw
  have hcardC' : C'.card ≤ 1000000 * (Φ.numVars + Φ.clauses.length + 1) ^ 3 * (Fintype.card A' + 1) := by
    obtain ⟨hPcard, hQcard⟩ := mkGateSystem_PQ_card_le Φ val
    have hP'card : P'.card ≤ sys.P.card := Finset.card_image_le
    have hQ'card : Q'.card ≤ sys.Q.card := Finset.card_image_le
    have hsupp' := additiveSeries_suppFinset_card_le P' Q' hP'0 hQ'0
    set K : ℕ := Φ.numVars + Φ.clauses.length + 1
    calc
      C'.card ≤ P'.card * (Fintype.card A' + 1) * Q'.card := hsupp'
      _ ≤ sys.P.card * (Fintype.card A' + 1) * sys.Q.card :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hP'card) hQ'card
      _ ≤ (12000 * K ^ 2) * (Fintype.card A' + 1) * (82 * K) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hPcard) hQcard
      _ = 984000 * K ^ 3 * (Fintype.card A' + 1) := by ring
      _ ≤ 1000000 * K ^ 3 * (Fintype.card A' + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact ⟨C', P', Q', hmax', hP'0, hQ'0, heq_fps, hsub', hlenC', hcardC'⟩

end YESDirection

end ComplexityFMCInclusion.Unbounded
