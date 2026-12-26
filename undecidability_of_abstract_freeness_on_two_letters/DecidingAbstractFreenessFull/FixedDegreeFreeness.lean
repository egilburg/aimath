module

public import DecidingAbstractFreenessFull.FixedDegreeMachines
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Fixed-Degree Undecidability, Decidability, Non-FP Separation, and $\Pi^0_1$-Hardness

This file proves all §5 and §6 (fixed-degree) theorems of `the revised full manuscript`:
1. `monicIrredSeq` and `effectiveMinPolySeq` / `effective_minpoly_seq`
2. `undecidable_bounded_deg_infinite_order` (single varying closing coefficient, homogeneous)
3. `undecidable_bounded_deg_charZero_affine` (2×2 affine closing weight, single varying coefficient, homogeneous)
4. `undecidable_bounded_deg_algebraic_charP` (2×2 Horner weights over infinite torsion characteristic `p`)
5. `undecidable_bounded_deg_of_infinite` (every infinite effective field)
6. `decidable_bounded_deg_of_fintype` (every finite field)
7. `undecidable_uniform_finExt_bounded_deg` (uniform finite extensions over `𝔽_p`)
8. `bounded_deg_nonfree_not_fp` & `uniform_finExt_nonfree_not_fp` (§6 free ↔ FP separation)
9. $\Pi^0_1$-hardness reductions across all four undecidability regimes (`pi01_hard_free_*`).
-/

namespace DecidingAbstractFreenessFull

open Encodable Denumerable
open scoped Classical Matrix

/-! ### 1. General Computability, Many-One Reduction, and Algebra Helpers -/

section Helpers

lemma manyOneReducible_not {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → Prop} {Q : β → Prop} (h : P ≤₀ Q) :
    (fun x => ¬ P x) ≤₀ (fun y => ¬ Q y) :=
  let ⟨f, hf, hiff⟩ := h
  ⟨f, hf, fun x => not_congr (hiff x)⟩

lemma manyOneReducible_trans {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {P : α → Prop} {Q : β → Prop} {R : γ → Prop} (h1 : P ≤₀ Q) (h2 : Q ≤₀ R) :
    P ≤₀ R := by
  rcases h1 with ⟨f, hf, h1'⟩
  rcases h2 with ⟨g, hg, h2'⟩
  exact ⟨g ∘ f, hg.comp hf, fun x => (h1' x).trans (h2' (f x))⟩

/-- Extract the leading `Option.some` prefix of a tape word. -/
def extractPrefix {Digit : Type} : List (Option Digit) → List Digit
  | [] => []
  | none :: _ => []
  | some d :: rest => d :: extractPrefix rest

lemma extractPrefix_clockInputWord {Digit : Type} (w_e : List Digit) (n : ℕ) :
    extractPrefix (clockInputWord w_e n) = w_e := by
  induction w_e with
  | nil =>
    simp [clockInputWord, List.replicate_succ, extractPrefix]
  | cons d ds ih =>
    simp [clockInputWord, extractPrefix] at ih ⊢
    exact ih

private lemma primrecPred_decide {α : Type*} [Primcodable α] {p : α → Prop}
    [DecidablePred p] (hp : PrimrecPred p) : Primrec fun a => decide (p a) := by
  rcases hp with ⟨d, hd⟩
  exact hd.of_eq fun a => congrArg (@decide (p a)) (Subsingleton.elim _ _)

private lemma computablePred_decide {α : Type*} [Primcodable α] {p : α → Prop}
    [DecidablePred p] (hp : ComputablePred p) : Computable fun a => decide (p a) := by
  rcases hp with ⟨d, hd⟩
  exact hd.of_eq fun a => congrArg (@decide (p a)) (Subsingleton.elim _ _)

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  rcases hp with ⟨d, hd⟩
  exact ⟨fun a => d (f a), hd.comp hf⟩

private lemma primrec_homogBoundedDegInput_val {K : Type} [Field K] [Primcodable K] (d : ℕ) :
    Primrec (fun Y : HomogBoundedDegInput K d => Y.1) := by
  have h : Primrec (fun Y : HomogBoundedDegInput K d =>
      (Encodable.decode (α := RawPolyList (Fin 2) K) (Encodable.encode Y)).getD []) :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := RawPolyList (Fin 2) K)).comp Primrec.encode)
      (Primrec.const [])
  exact h.of_eq fun Y => by
    change (Encodable.decode (α := RawPolyList (Fin 2) K) (Encodable.encode Y.1)).getD [] = Y.1
    rw [Encodable.encodek, Option.getD_some]

private lemma primrec_boundedDegInput_val {K : Type} [Field K] [Primcodable K] (d : ℕ) :
    Primrec (fun Y : BoundedDegInput K d => Y.1) := by
  have h : Primrec (fun Y : BoundedDegInput K d =>
      (Encodable.decode (α := RawPolyList (Fin 2) K) (Encodable.encode Y)).getD []) :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := RawPolyList (Fin 2) K)).comp Primrec.encode)
      (Primrec.const [])
  exact h.of_eq fun Y => by
    change (Encodable.decode (α := RawPolyList (Fin 2) K) (Encodable.encode Y.1)).getD [] = Y.1
    rw [Encodable.encodek, Option.getD_some]

private lemma primrec_homogBoundedFinExtInput_val (p d : ℕ) [Fact p.Prime] :
    Primrec (fun x : HomogBoundedFinExtInput p d => x.1) := by
  have h : Primrec (fun x : HomogBoundedFinExtInput p d =>
      (Encodable.decode (α := List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p)))
        (Encodable.encode x)).getD ([], [])) :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p)))).comp Primrec.encode)
      (Primrec.const ([], []))
  exact h.of_eq fun x => by
    change (Encodable.decode (α := List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p)))
      (Encodable.encode x.1)).getD ([], []) = x.1
    rw [Encodable.encodek, Option.getD_some]

lemma primrec_extractPrefix {Digit : Type} [Primcodable Digit] :
    Primrec (extractPrefix (Digit := Digit)) := by
  let step : List (Option Digit) → Option Digit × List Digit → List Digit :=
    fun _ s => Option.casesOn s.1 ([] : List Digit) (fun d => d :: s.2)
  have hstep : Primrec₂ step :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.const ([] : List Digit))
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hrec : Primrec (fun l : List (Option Digit) =>
      List.foldr (fun b s => step l (b, s)) [] l) :=
    Primrec.list_foldr (Primrec.id : Primrec (fun l : List (Option Digit) => l))
      (Primrec.const ([] : List Digit)) hstep
  refine hrec.of_eq fun l => ?_
  have hfold : ∀ (l₀ l' : List (Option Digit)),
      List.foldr (fun b s => step l₀ (b, s)) [] l' = extractPrefix l' := by
    intro l₀ l'
    induction l' with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, step] at ih ⊢
      cases x with
      | none => rfl
      | some d => exact congrArg (d :: ·) ih
  exact hfold l l

lemma rePred_to_clockedTM {Digit : Type} [Fintype Digit] [DecidableEq Digit] [Primcodable Digit]
    (R : List Digit → Prop) (hR : REPred R) :
    ∃ M : OneSidedTM (Option Digit), ∀ (w_e : List Digit) (n : ℕ),
      M.Accepts (clockInputWord w_e n) ↔ R w_e := by
  have hR' : REPred (fun w : List (Option Digit) => R (extractPrefix w)) :=
    hR.comp primrec_extractPrefix.to_comp
  obtain ⟨M, hM, _⟩ := rePred_to_oneSidedTM (fun w : List (Option Digit) => R (extractPrefix w)) hR'
  exact ⟨M, fun w_e n => by rw [hM (clockInputWord w_e n), extractPrefix_clockInputWord]⟩

lemma rePred_image_of_inj {α : Type} [Primcodable α] [DecidableEq α]
    {f : ℕ → α} (hf : Computable f) (hinj : Function.Injective f)
    {P : ℕ → Prop} (hP : REPred P) :
    REPred (fun x : α => ∃ m : ℕ, x = f m ∧ P m) := by
  let p : α → ℕ →. Bool := fun x m => Part.some (decide (x = f m))
  let findIdx : α →. ℕ := fun x => Nat.rfind (p x)
  have hpeq : Primrec (fun q : α × α => decide (q.1 = q.2)) := primrecPred_decide Primrec.eq
  have hfind : Partrec findIdx := by
    refine Partrec.rfind ?_
    exact (hpeq.to_comp.comp (Computable.pair Computable.fst (hf.comp Computable.snd))).to₂
  let g : α →. Unit := fun x => (findIdx x).bind (fun m => Part.assert (P m) fun _ => Part.some ())
  have hg : Partrec g := Partrec.bind hfind (hP.comp Computable.snd)
  refine hg.dom_re.of_eq fun x => ?_
  simp only [g, Part.dom_iff_mem, Part.mem_bind_iff, findIdx, Part.mem_some_iff,
    Part.mem_assert_iff]
  constructor
  · rintro ⟨_, m, hm_find, hPm, _⟩
    rw [Nat.mem_rfind] at hm_find
    simp only [p, Part.mem_some_iff] at hm_find
    exact ⟨m, of_decide_eq_true hm_find.1.symm, hPm⟩
  · rintro ⟨m, hm_eq, hPm⟩
    have hdom : (Nat.rfind (p x)).Dom := by
      rw [Nat.rfind_dom]
      exact ⟨m, by simp [p, hm_eq], by intro k _; exact trivial⟩
    obtain ⟨m₁, hm₁⟩ := Part.dom_iff_mem.mp hdom
    have hm₁_mem : x = f m₁ ∧ ∀ k < m₁, x ≠ f k := by
      rw [Nat.mem_rfind] at hm₁
      simpa [p] using hm₁
    have hm_eq_id : m₁ = m := hinj (hm₁_mem.1.symm.trans hm_eq)
    exact ⟨(), m₁, hm₁, hm_eq_id ▸ hPm, by simp⟩

lemma computable_list_append {α : Type*} [Primcodable α] :
    Computable₂ (α := List α) (β := List α) (· ++ ·) :=
  Primrec.list_append.to_comp

lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).any (fun b => p (a, b))) := by
  have h := computable_list_all (fun q : α × β => !(p q)) hf
    (Primrec.not.to_comp.comp hp)
  refine (Primrec.not.to_comp.comp h).of_eq fun a => ?_
  induction f a <;> simp [*]

lemma computable_ofFn {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    (f : α → Fin n → σ) (hf : ∀ i : Fin n, Computable (fun a => f a i)) :
    Computable (fun a => List.ofFn (f a)) := by
  induction n with
  | zero => simp [List.ofFn_zero]; exact Computable.const []
  | succ n ih =>
    have hrest := ih (fun a i => f a i.succ) (fun i => hf i.succ)
    exact (Computable.list_cons.comp (hf 0) hrest).of_eq fun a => by
      rw [List.ofFn_succ]

lemma primrec_ofFn {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    (f : α → Fin n → σ) (hf : ∀ i : Fin n, Primrec (fun a => f a i)) :
    Primrec (fun a => List.ofFn (f a)) := by
  induction n with
  | zero => simp [List.ofFn_zero]; exact Primrec.const []
  | succ n ih =>
    have hrest := ih (fun a i => f a i.succ) (fun i => hf i.succ)
    exact (Primrec.list_cons.comp (hf 0) hrest).of_eq fun a => by
      rw [List.ofFn_succ]

lemma encodeRawPolyToBinary_cons {K : Type*} (n : ℕ) (w : List ℕ) (c : K) (rest : RawPoly ℕ K) :
    encodeRawPolyToBinary n ((w, c) :: rest) =
      match encodeWordToBinary n w with
      | none => encodeRawPolyToBinary n rest
      | some w' => (w', c) :: encodeRawPolyToBinary n rest := by
  dsimp only [encodeRawPolyToBinary]
  rw [List.filterMap_cons]
  cases encodeWordToBinary n w <;> rfl

lemma primrec_encodeRawPolyToBinary_fixedWords {K : Type*} [Primcodable K]
    (n : ℕ) : ∀ (ws : List (List ℕ)),
    Primrec (fun cs : List K => encodeRawPolyToBinary n (ws.zip cs))
  | [] => by
    simp only [List.zip_nil_left, encodeRawPolyToBinary, List.filterMap_nil]
    exact Primrec.const ([] : RawPoly (Fin 2) K)
  | w :: ws => by
    have ih := primrec_encodeRawPolyToBinary_fixedWords (K := K) n ws
    have hbranch : Primrec₂ (fun (_ : List K) (p : K × List K) =>
        match encodeWordToBinary n w with
        | none => encodeRawPolyToBinary n (ws.zip p.2)
        | some w' => (w', p.1) :: encodeRawPolyToBinary n (ws.zip p.2)) := by
      cases encodeWordToBinary n w with
      | none => exact ih.comp (Primrec.snd.comp Primrec.snd)
      | some w' =>
        exact Primrec.list_cons.comp
          (Primrec.pair (Primrec.const w') (Primrec.fst.comp Primrec.snd))
          (ih.comp (Primrec.snd.comp Primrec.snd))
    have hcons : Primrec (fun cs : List K =>
        match cs with
        | [] => ([] : RawPoly (Fin 2) K)
        | c :: cs' =>
          match encodeWordToBinary n w with
          | none => encodeRawPolyToBinary n (ws.zip cs')
          | some w' => (w', c) :: encodeRawPolyToBinary n (ws.zip cs')) :=
      (Primrec.list_casesOn (Primrec.id : Primrec (fun l : List K => l))
        (Primrec.const ([] : RawPoly (Fin 2) K)) hbranch).of_eq fun cs => by
        cases cs <;> rfl
    refine hcons.of_eq fun cs => ?_
    cases cs with
    | nil => simp [encodeRawPolyToBinary]
    | cons c cs' =>
      dsimp only
      rw [List.zip_cons_cons, encodeRawPolyToBinary_cons]

lemma primrecPred_degLe_fdf {A C : Type*} [Primcodable A] [Primcodable C] (d : ℕ) :
    PrimrecPred (fun p : RawPoly A C => ∀ t ∈ p, t.1.length ≤ d) := by
  let step : RawPoly A C → Bool × (List A × C) → Bool :=
    fun _ s => s.1 && decide (s.2.1.length ≤ d)
  have hle : Primrec (fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) := primrecPred_decide Primrec.nat_le
  have hstep : Primrec₂ step :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hle.comp (Primrec.pair
        (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const d)))
  have hb : Primrec (fun p : RawPoly A C =>
      List.foldl (fun acc t => step p (acc, t)) true p) :=
    Primrec.list_foldl (Primrec.id : Primrec (fun p : RawPoly A C => p)) (Primrec.const true) hstep
  have hfold : ∀ (p₀ : RawPoly A C) (init : Bool) (l : RawPoly A C),
      (l.foldl (fun acc t => step p₀ (acc, t)) init = true) ↔
        (init = true ∧ ∀ t ∈ l, t.1.length ≤ d) := by
    intro p₀ init l
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.mem_cons, step] at ih ⊢
      rw [ih]
      cases init <;> by_cases hx : x.1.length ≤ d <;> simp [hx]
  let d_out : DecidablePred (fun p : RawPoly A C => ∀ t ∈ p, t.1.length ≤ d) :=
    fun p => decidable_of_iff
      (List.foldl (fun acc t => step p (acc, t)) true p = true)
      (by simpa using hfold p true p)
  exact ⟨d_out, hb.of_eq fun p => by
    rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (d_out p)]
    simpa using hfold p true p⟩

lemma primrecPred_listAll_homog {A C : Type*} [Primcodable A] [Primcodable C] :
    PrimrecPred (fun Y : List (RawPoly A C) => ∀ p ∈ Y, IsSyntacticHomog p) := by
  rcases primrecPred_isSyntacticHomog (A := A) (K := C) with ⟨d_hom, hhom⟩
  let step : List (RawPoly A C) → Bool × RawPoly A C → Bool :=
    fun _ s => s.1 && @decide (IsSyntacticHomog s.2) (d_hom s.2)
  have hstep : Primrec₂ step :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) (hhom.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun Y : List (RawPoly A C) =>
      Y.foldl (fun acc p => step Y (acc, p)) true) :=
    Primrec.list_foldl (Primrec.id : Primrec (fun Y : List (RawPoly A C) => Y))
      (Primrec.const true) hstep
  have hfold : ∀ (Y₀ : List (RawPoly A C)) (init : Bool) (l : List (RawPoly A C)),
      (l.foldl (fun acc p => step Y₀ (acc, p)) init = true) ↔
        (init = true ∧ ∀ p ∈ l, IsSyntacticHomog p) := by
    intro Y₀ init l
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.mem_cons, step] at ih ⊢
      rw [ih]
      cases init with
      | false => simp
      | true =>
        by_cases hx : @decide (IsSyntacticHomog x) (d_hom x) = true
        · have hx' : IsSyntacticHomog x := (@decide_eq_true_iff _ (d_hom x)).mp hx
          simp only [Bool.true_and, forall_eq_or_imp, hx', true_and, decide_true]
        · have hx' : ¬ IsSyntacticHomog x := fun h => hx ((@decide_eq_true_iff _ (d_hom x)).mpr h)
          simp only [hx, Bool.and_false, Bool.false_eq_true, false_and, true_and, false_iff]
          exact fun h => hx' (h x (Or.inl rfl))
  let d_out : DecidablePred (fun Y : List (RawPoly A C) => ∀ p ∈ Y, IsSyntacticHomog p) :=
    fun Y => decidable_of_iff
      (Y.foldl (fun acc p => step Y (acc, p)) true = true)
      (by simpa using hfold Y true Y)
  exact ⟨d_out, hb.of_eq fun Y => by
    rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (d_out Y)]
    simpa using hfold Y true Y⟩

lemma primrecPred_listAll_degLe {A C : Type*} [Primcodable A] [Primcodable C] (d : ℕ) :
    PrimrecPred (fun Y : List (RawPoly A C) => ∀ p ∈ Y, ∀ t ∈ p, t.1.length ≤ d) := by
  rcases primrecPred_degLe_fdf (A := A) (C := C) d with ⟨d_deg, hdeg⟩
  let step : List (RawPoly A C) → Bool × RawPoly A C → Bool :=
    fun _ s => s.1 && @decide (∀ t ∈ s.2, t.1.length ≤ d) (d_deg s.2)
  have hstep : Primrec₂ step :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) (hdeg.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun Y : List (RawPoly A C) =>
      Y.foldl (fun acc p => step Y (acc, p)) true) :=
    Primrec.list_foldl (Primrec.id : Primrec (fun Y : List (RawPoly A C) => Y))
      (Primrec.const true) hstep
  have hfold : ∀ (Y₀ : List (RawPoly A C)) (init : Bool) (l : List (RawPoly A C)),
      (l.foldl (fun acc p => step Y₀ (acc, p)) init = true) ↔
        (init = true ∧ ∀ p ∈ l, ∀ t ∈ p, t.1.length ≤ d) := by
    intro Y₀ init l
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.mem_cons, step] at ih ⊢
      rw [ih]
      cases init with
      | false => simp
      | true =>
        by_cases hx : @decide (∀ t ∈ x, t.1.length ≤ d) (d_deg x) = true
        · have hx' : ∀ t ∈ x, t.1.length ≤ d := (@decide_eq_true_iff _ (d_deg x)).mp hx
          simp only [hx, Bool.true_and, forall_eq_or_imp, true_and]
          exact ⟨fun h => ⟨hx', h⟩, fun h => h.2⟩
        · have hx' : ¬ ∀ t ∈ x, t.1.length ≤ d := fun h => hx ((@decide_eq_true_iff _ (d_deg x)).mpr h)
          simp only [hx, Bool.and_false, Bool.false_eq_true, false_and, true_and, false_iff]
          exact fun h => hx' (h x (Or.inl rfl))
  let d_out : DecidablePred (fun Y : List (RawPoly A C) => ∀ p ∈ Y, ∀ t ∈ p, t.1.length ≤ d) :=
    fun Y => decidable_of_iff
      (Y.foldl (fun acc p => step Y (acc, p)) true = true)
      (by simpa using hfold Y true Y)
  exact ⟨d_out, hb.of_eq fun Y => by
    rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (d_out Y)]
    simpa using hfold Y true Y⟩

lemma primrecPred_listAll_homogDegLe {A C : Type*} [Primcodable A] [Primcodable C] (d : ℕ) :
    PrimrecPred (fun Y : List (RawPoly A C) =>
      ∀ p ∈ Y, IsSyntacticHomog p ∧ ∀ t ∈ p, t.1.length ≤ d) :=
  (primrecPred_listAll_homog.and (primrecPred_listAll_degLe d)).of_eq fun Y => by
    simp [forall_and]

/-- Transfer `IsFreeFinAlgSubalgebra` from `IsFreeAlgSubalgebra` on any finitely generated subalgebra. -/
lemma isFreeFinAlgSubalgebra_of_isFreeAlg_adjoin_finite
    {K A : Type*} [Field K] {S : Set (FreeAlgebra K A)} (hS : S.Finite)
    (hfree : IsFreeAlgSubalgebra.{_, _, 0} (Algebra.adjoin K S)) :
    IsFreeFinAlgSubalgebra (Algebra.adjoin K S) := by
  obtain ⟨B, ⟨e⟩⟩ := hfree
  have finite_vars_of_elem : ∀ x : FreeAlgebra K B, ∃ T : Finset B,
      x ∈ Algebra.adjoin K ((fun b => FreeAlgebra.ι K b) '' (T : Set B)) := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r => exact ⟨∅, Subalgebra.algebraMap_mem _ r⟩
    | grade1 b => exact ⟨{b}, Algebra.subset_adjoin ⟨b, by simp, rfl⟩⟩
    | mul a b iha ihb =>
      rcases iha with ⟨Ta, ha⟩
      rcases ihb with ⟨Tb, hb⟩
      refine ⟨Ta ∪ Tb, Subalgebra.mul_mem _ ?_ ?_⟩
      · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) ha
      · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hb
    | add a b iha ihb =>
      rcases iha with ⟨Ta, ha⟩
      rcases ihb with ⟨Tb, hb⟩
      refine ⟨Ta ∪ Tb, Subalgebra.add_mem _ ?_ ?_⟩
      · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) ha
      · exact Algebra.adjoin_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hb
  have hs_cov : ∀ s : S, ∃ T : Finset B,
      e ⟨s.1, Algebra.subset_adjoin s.2⟩ ∈ Algebra.adjoin K ((fun b => FreeAlgebra.ι K b) '' (T : Set B)) :=
    fun s => finite_vars_of_elem (e ⟨s.1, Algebra.subset_adjoin s.2⟩)
  choose Tfn hTfn using hs_cov
  let B₀ : Finset B := hS.toFinset.attach.biUnion fun s => Tfn ⟨s.1, hS.mem_toFinset.mp s.2⟩
  let φ : FreeAlgebra K B →ₐ[K] FreeAlgebra K B :=
    FreeAlgebra.lift K (fun b : B => if b ∈ B₀ then FreeAlgebra.ι K b else 0)
  have hφ_sub : ∀ y : FreeAlgebra K B,
      y ∈ Algebra.adjoin K ((fun b => FreeAlgebra.ι K b) '' (B₀ : Set B)) → φ y = y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨b, hb, rfl⟩
      simp [φ, FreeAlgebra.lift_ι_apply, Finset.mem_coe.mp hb]
    | algebraMap r => simp [AlgHom.commutes]
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
    | mul _ _ _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
  have hφ_eq : ∀ y : FreeAlgebra K B, φ y = y := by
    intro y
    let x : ↥(Algebra.adjoin K S) := e.symm y
    have hfix : φ (e x) = e x := by
      have hgens : ∀ z : FreeAlgebra K A, ∀ hz : z ∈ Algebra.adjoin K S,
          φ (e ⟨z, hz⟩) = e ⟨z, hz⟩ := by
        intro z hz
        induction hz using Algebra.adjoin_induction with
        | mem s hs =>
          refine hφ_sub _ (Algebra.adjoin_mono ?_ (hTfn ⟨s, hs⟩))
          refine Set.image_mono (Finset.coe_subset.mpr ?_)
          intro b hb
          exact Finset.mem_biUnion.mpr ⟨⟨s, hS.mem_toFinset.mpr hs⟩, Finset.mem_attach _ _, hb⟩
        | algebraMap r =>
          have h1 : (⟨algebraMap K _ r, Subalgebra.algebraMap_mem _ r⟩ : ↥(Algebra.adjoin K S)) =
              algebraMap K _ r := rfl
          rw [h1]
          simp only [AlgEquiv.commutes, AlgHom.commutes]
        | add a b ha hb iha ihb =>
          have : (⟨a + b, Subalgebra.add_mem _ ha hb⟩ : ↥(Algebra.adjoin K S)) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [this, map_add, map_add, iha, ihb]
        | mul a b ha hb iha ihb =>
          have : (⟨a * b, Subalgebra.mul_mem _ ha hb⟩ : ↥(Algebra.adjoin K S)) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [this, map_mul, map_mul, iha, ihb]
      exact hgens x.1 x.2
    simpa [x] using hfix
  have hB_sub : ∀ b : B, b ∈ B₀ := by
    intro b
    by_contra hb
    have h0 := hφ_eq (FreeAlgebra.ι K b)
    simp only [φ, FreeAlgebra.lift_ι_apply, ite_eq_right hb] at h0
    have h1 := congrArg (FreeAlgebra.lift K (fun _ : B => (1 : K))) h0
    simp only [map_zero, FreeAlgebra.lift_ι_apply] at h1
    exact zero_ne_one h1
  let eB : B ≃ Fin (Fintype.card B₀) :=
    (Equiv.subtypeUnivEquiv hB_sub).symm.trans (Fintype.equivFin B₀)
  let eFA : FreeAlgebra K B ≃ₐ[K] FreeAlgebra K (Fin (Fintype.card B₀)) :=
    AlgEquiv.ofAlgHom
      (FreeAlgebra.lift K (fun b => FreeAlgebra.ι K (eB b)))
      (FreeAlgebra.lift K (fun i => FreeAlgebra.ι K (eB.symm i)))
      (FreeAlgebra.hom_ext (funext fun i => by simp))
      (FreeAlgebra.hom_ext (funext fun b => by simp))
  exact ⟨Fintype.card B₀, ⟨e.trans eFA⟩⟩

lemma isFinitelyPresentedAlg_of_isFreeFin {K A : Type*} [Field K]
    {R : Subalgebra K (FreeAlgebra K A)} (h : IsFreeFinAlgSubalgebra R) :
    IsFinitelyPresentedAlg K R := by
  obtain ⟨n, ⟨e⟩⟩ := h
  refine ⟨n, e.symm.toAlgHom, e.symm.surjective, ∅, ?_⟩
  have h2s : TwoSidedIdeal.ker e.symm.toAlgHom.toRingHom = ⊥ := by
    ext x
    simp [TwoSidedIdeal.mem_ker, map_eq_zero_iff e.symm e.symm.injective]
  rw [h2s]
  exact le_antisymm bot_le (TwoSidedIdeal.span_le.mpr (by simp))

lemma isFreeFinAlgSubalgebra_iff_isFreeAlg_adjoin_finite
    {K A : Type*} [Field K] {S : Set (FreeAlgebra K A)} (hS : S.Finite) :
    IsFreeFinAlgSubalgebra (Algebra.adjoin K S) ↔ IsFreeAlgSubalgebra.{_, _, 0} (Algebra.adjoin K S) :=
  ⟨fun ⟨n, ⟨e⟩⟩ => ⟨Fin n, ⟨e⟩⟩, isFreeFinAlgSubalgebra_of_isFreeAlg_adjoin_finite hS⟩

end Helpers

/-! ### 2. Generic `clockedVerifier` Binary Homogeneous Encoder -/

section ClockedEncoder

/-- Rule index of `clockedVerifier` independent of field `K` and weights. -/
abbrev ClockRuleIdx {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) : Type :=
  { p : ClockState M.State × ClockAlph Digit M.Γ // (clockedStep M p.1 p.2).isSome } ⊕
    (ClockState M.State × ClockAlph Digit M.Γ)

/-- Variables of `(clockedVerifier M ...).toWRS` independent of `K` and weights. -/
abbrev ClockVar {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) : Type :=
  ClockAlph Digit M.Γ ⊕ (ClockState M.State ⊕ ClockState M.State) × Fin r

noncomputable def clockVarCard {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) : ℕ :=
  Fintype.card (ClockVar M r)

lemma clockVarCard_pos {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) : 0 < clockVarCard M r :=
  Fintype.card_pos_iff.mpr ⟨Sum.inl ClockAlph.L⟩

noncomputable def clockVarEquiv {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) :
    ClockVar M r ≃ Fin (clockVarCard M r) :=
  Fintype.equivFin (ClockVar M r)

def clockLhs {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) :
    ClockRuleIdx M → OneMarkerPattern (ClockAlph Digit M.Γ) (ClockState M.State ⊕ ClockState M.State)
  | Sum.inl ⟨(q, β), _⟩ => { markerRight := false, tape := β, marker := Sum.inl q }
  | Sum.inr (q', α) => { markerRight := true, tape := α, marker := Sum.inr q' }

def clockRhs {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) :
    ClockRuleIdx M → OneMarkerPattern (ClockAlph Digit M.Γ) (ClockState M.State ⊕ ClockState M.State)
  | Sum.inl ⟨(q, β), h⟩ =>
    let res := (clockedStep M q β).get h
    match res.2.2 with
    | .right => { markerRight := true, tape := res.2.1, marker := Sum.inl res.1 }
    | .stay => { markerRight := false, tape := res.2.1, marker := Sum.inl res.1 }
    | .left => { markerRight := false, tape := res.2.1, marker := Sum.inr res.1 }
  | Sum.inr (q', α) => { markerRight := false, tape := α, marker := Sum.inl q' }

def clockWeightRaw {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type*} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K)
    (closeWeight : Matrix (Fin r) (Fin r) K) :
    ClockRuleIdx M → Matrix (Fin r) (Fin r) K
  | Sum.inl ⟨(q, a), _⟩ => clockedWeight idxWeight closeWeight q a
  | Sum.inr _ => 1

noncomputable def clockPatRaw {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ)
    (pat : OneMarkerPattern (ClockAlph Digit M.Γ) (ClockState M.State ⊕ ClockState M.State))
    (i : Fin r) : List ℕ :=
  if pat.markerRight then
    [(clockVarEquiv M r (Sum.inl pat.tape)).1, (clockVarEquiv M r (Sum.inr (pat.marker, i))).1]
  else
    [(clockVarEquiv M r (Sum.inr (pat.marker, i))).1, (clockVarEquiv M r (Sum.inl pat.tape)).1]

noncomputable def clockTapeRaw {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C)
    (a : ClockAlph Digit M.Γ) : RawPoly (Fin 2) C :=
  encodeRawPolyToBinary (clockVarCard M r) [([(clockVarEquiv M r (Sum.inl a)).1], c1)]

noncomputable def clockRuleRaw {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C)
    (negW : ClockRuleIdx M → Fin r → Fin r → C)
    (ρ : ClockRuleIdx M) (j : Fin r) : RawPoly (Fin 2) C :=
  encodeRawPolyToBinary (clockVarCard M r)
    ((clockPatRaw M r (clockLhs M ρ) j, c1) ::
      List.ofFn fun i : Fin r => (clockPatRaw M r (clockRhs M ρ) i, negW ρ i j))

noncomputable def clockAllRawPolys {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C)
    (negW : ClockRuleIdx M → Fin r → Fin r → C) : RawPolyList (Fin 2) C :=
  let eAlph := Fintype.equivFin (ClockAlph Digit M.Γ)
  let eRule := Fintype.equivFin (ClockRuleIdx M × Fin r)
  (List.ofFn fun k : Fin (Fintype.card (ClockAlph Digit M.Γ)) =>
      clockTapeRaw M r c1 (eAlph.symm k)) ++
    (List.ofFn fun k : Fin (Fintype.card (ClockRuleIdx M × Fin r)) =>
      let p := eRule.symm k
      clockRuleRaw M r c1 negW p.1 p.2)

lemma clockAllRawPolys_length {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C)
    (negW : ClockRuleIdx M → Fin r → Fin r → C) :
    (clockAllRawPolys M r c1 negW).length =
      Fintype.card (ClockAlph Digit M.Γ) + Fintype.card (ClockRuleIdx M × Fin r) := by
  simp [clockAllRawPolys]

private def matNegEntry {r : ℕ} {K : Type*} [Neg K] (A : Matrix (Fin r) (Fin r) K)
    (i j : Fin r) : K :=
  - A i j

lemma clockAllRawPolys_getElem_lt {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C)
    (negW : ClockRuleIdx M → Fin r → Fin r → C)
    (i : ℕ) (hi : i < (clockAllRawPolys M r c1 negW).length)
    (hlt : i < Fintype.card (ClockAlph Digit M.Γ)) :
    (clockAllRawPolys M r c1 negW)[i]'hi =
      clockTapeRaw M r c1 ((Fintype.equivFin (ClockAlph Digit M.Γ)).symm ⟨i, hlt⟩) := by
  dsimp only [clockAllRawPolys] at hi ⊢
  have hl : i < (List.ofFn fun k : Fin (Fintype.card (ClockAlph Digit M.Γ)) =>
      clockTapeRaw M r c1 ((Fintype.equivFin (ClockAlph Digit M.Γ)).symm k)).length := by
    simpa using hlt
  rw [List.getElem_append_left hl, List.getElem_ofFn]

lemma clockAllRawPolys_getElem_ge {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C)
    (negW : ClockRuleIdx M → Fin r → Fin r → C)
    (i : ℕ) (hi : i < (clockAllRawPolys M r c1 negW).length)
    (hge : Fintype.card (ClockAlph Digit M.Γ) ≤ i)
    (hsub : i - Fintype.card (ClockAlph Digit M.Γ) < Fintype.card (ClockRuleIdx M × Fin r)) :
    (clockAllRawPolys M r c1 negW)[i]'hi =
      clockRuleRaw M r c1 negW
        ((Fintype.equivFin (ClockRuleIdx M × Fin r)).symm ⟨i - Fintype.card (ClockAlph Digit M.Γ), hsub⟩).1
        ((Fintype.equivFin (ClockRuleIdx M × Fin r)).symm ⟨i - Fintype.card (ClockAlph Digit M.Γ), hsub⟩).2 := by
  dsimp only [clockAllRawPolys] at hi ⊢
  have hlen1 : (List.ofFn fun k : Fin (Fintype.card (ClockAlph Digit M.Γ)) =>
      clockTapeRaw M r c1 ((Fintype.equivFin (ClockAlph Digit M.Γ)).symm k)).length =
      Fintype.card (ClockAlph Digit M.Γ) :=
    List.length_ofFn
  have hge' : (List.ofFn fun k : Fin (Fintype.card (ClockAlph Digit M.Γ)) =>
      clockTapeRaw M r c1 ((Fintype.equivFin (ClockAlph Digit M.Γ)).symm k)).length ≤ i := by
    simpa [hlen1] using hge
  rw [List.getElem_append_right hge', List.getElem_ofFn]
  simp only [hlen1]

lemma clockTapeRaw_homog {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C) (a : ClockAlph Digit M.Γ) :
    IsSyntacticHomog (clockTapeRaw M r c1 a) ∧
      ∀ t ∈ clockTapeRaw M r c1 a, t.1.length ≤ 2 * clockVarCard M r := by
  refine ⟨encodeRawPolyToBinary_isSyntacticHomog _ ⟨1, by simp⟩, ?_⟩
  have hle := encodeRawPolyToBinary_deg_le (K := C) (clockVarCard M r)
    (p := [([(clockVarEquiv M r (Sum.inl a)).1], c1)]) (d := 1) (by simp)
  intro t ht
  exact le_trans (hle t ht) (by omega)

lemma clockRuleRaw_homog {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C)
    (negW : ClockRuleIdx M → Fin r → Fin r → C) (ρ : ClockRuleIdx M) (j : Fin r) :
    IsSyntacticHomog (clockRuleRaw M r c1 negW ρ j) ∧
      ∀ t ∈ clockRuleRaw M r c1 negW ρ j, t.1.length ≤ 2 * clockVarCard M r := by
  have hpat_len : ∀ pat i, (clockPatRaw M r pat i).length = 2 := by
    intro pat i
    dsimp only [clockPatRaw]
    split_ifs <;> rfl
  have hhom : IsSyntacticHomog
      ((clockPatRaw M r (clockLhs M ρ) j, c1) ::
        List.ofFn fun i : Fin r => (clockPatRaw M r (clockRhs M ρ) i, negW ρ i j)) := by
    refine ⟨2, fun t ht => ?_⟩
    simp only [List.mem_cons, List.mem_ofFn] at ht
    rcases ht with rfl | ⟨i, rfl⟩
    · exact hpat_len _ _
    · exact hpat_len _ _
  refine ⟨encodeRawPolyToBinary_isSyntacticHomog _ hhom, ?_⟩
  have hle := encodeRawPolyToBinary_deg_le (K := C) (clockVarCard M r)
    (p := (clockPatRaw M r (clockLhs M ρ) j, c1) ::
      List.ofFn fun i : Fin r => (clockPatRaw M r (clockRhs M ρ) i, negW ρ i j)) (d := 2)
    (fun t ht => by
      simp only [List.mem_cons, List.mem_ofFn] at ht
      rcases ht with rfl | ⟨i, rfl⟩ <;> rw [hpat_len])
  intro t ht
  exact le_trans (hle t ht) (by omega)

lemma clockAllRawPolys_homog {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) (r : ℕ) {C : Type*} (c1 : C)
    (negW : ClockRuleIdx M → Fin r → Fin r → C) :
    ∀ g ∈ clockAllRawPolys M r c1 negW,
      IsSyntacticHomog g ∧ ∀ t ∈ g, t.1.length ≤ 2 * clockVarCard M r := by
  intro g hg
  simp only [clockAllRawPolys, List.mem_append, List.mem_ofFn] at hg
  rcases hg with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact clockTapeRaw_homog M r c1 _
  · exact clockRuleRaw_homog M r c1 negW _ _

lemma clockAllRawPolys_algEquiv {Digit : Type} [Fintype Digit] [DecidableEq Digit]
    (M : OneSidedTM (Option Digit)) {K : Type} [Field K] {r : ℕ}
    (idxWeight : Digit → Matrix (Fin r) (Fin r) K) (h_idx_inv : ∀ d, IsUnit (idxWeight d).det)
    (closeWeight : Matrix (Fin r) (Fin r) K) (h_close_inv : IsUnit closeWeight.det) :
    let V := clockedVerifier M idxWeight h_idx_inv closeWeight h_close_inv
    let gens := clockAllRawPolys M r (1 : K) (fun ρ i j => - (clockWeightRaw M idxWeight closeWeight ρ i j))
    Nonempty (↥V.toWRS.subalgebra ≃ₐ[K] ↥(adjoinRawPolyList gens)) := by
  intro V gens
  let n := clockVarCard M r
  let eVar := clockVarEquiv M r
  let φ₀ : FreeAlgebra K (ClockVar M r) →ₐ[K] FreeAlgebra K (Fin n) :=
    FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (eVar x))
  let ψ₀ : FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (ClockVar M r) :=
    FreeAlgebra.lift K (fun i => FreeAlgebra.ι K (eVar.symm i))
  have hφψ : Function.LeftInverse ψ₀ φ₀ := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c => simp [φ₀, ψ₀, AlgHom.commutes]
    | grade1 v => simp [φ₀, ψ₀]
    | mul _ _ iha ihb => simp [map_mul, iha, ihb]
    | add _ _ iha ihb => simp [map_add, iha, ihb]
  have hφ_inj : Function.Injective φ₀ := hφψ.injective
  let φ : FreeAlgebra K (ClockVar M r) →ₐ[K] FreeAlgebra K (Fin 2) :=
    (binaryHomogEmbed K n).comp φ₀
  have hφ_comp_inj : Function.Injective φ :=
    (binaryHomogEmbed_injective K n).comp hφ_inj
  let e1 := subalgebraMapEquivOfInj φ hφ_comp_inj V.toWRS.subalgebra
  have heval_tape : ∀ a : ClockAlph Digit M.Γ,
      φ (FreeAlgebra.ι K (Sum.inl a)) = evalRawPoly (clockTapeRaw M r (1 : K) a) := by
    intro a
    dsimp only [clockTapeRaw]
    rw [evalRawPoly_encodeRawPolyToBinary]
    dsimp only [φ, AlgHom.comp_apply]
    congr 1
    simp [φ₀, evalRawPolyFin, liftWordFin, FreeAlgebra.lift_ι_apply, n, eVar,
      (clockVarEquiv M r (Sum.inl a)).2]
  have heval_pat : ∀ pat i,
      φ₀ (if pat.markerRight = true
        then FreeAlgebra.ι K (Sum.inl pat.tape) * FreeAlgebra.ι K (Sum.inr (pat.marker, i))
        else FreeAlgebra.ι K (Sum.inr (pat.marker, i)) * FreeAlgebra.ι K (Sum.inl pat.tape)) =
      liftWordFin n (clockPatRaw M r pat i) := by
    intro pat i
    dsimp only [clockPatRaw]
    split_ifs <;> simp [φ₀, liftWordFin, FreeAlgebra.lift_ι_apply, n, eVar,
      (clockVarEquiv M r (Sum.inl pat.tape)).2,
      (clockVarEquiv M r (Sum.inr (pat.marker, i))).2]
  have heval_rule : ∀ (ρ : ClockRuleIdx M) (j : Fin r),
      φ (V.toWRS.diffPoly ρ j) =
        evalRawPoly (clockRuleRaw M r (1 : K)
          (fun ρ i j => - (clockWeightRaw M idxWeight closeWeight ρ i j)) ρ j) := by
    intro ρ j
    dsimp only [clockRuleRaw]
    rw [evalRawPoly_encodeRawPolyToBinary]
    dsimp only [φ, AlgHom.comp_apply]
    congr 1
    dsimp only [WeightedRewriteSystem.diffPoly]
    have hlhs : V.toWRS.lhs ρ = clockLhs M ρ := by cases ρ <;> rfl
    have hrhs : V.toWRS.rhs ρ = clockRhs M ρ := by cases ρ <;> rfl
    have hw : V.toWRS.weight ρ = clockWeightRaw M idxWeight closeWeight ρ := by cases ρ <;> rfl
    rw [hlhs, hrhs, hw]
    simp only [sub_eq_add_neg, map_add, map_neg, map_sum, map_smul, evalRawPolyFin,
      List.map_cons, List.map_ofFn, List.sum_cons, List.sum_ofFn, Function.comp_apply,
      one_smul, neg_smul]
    congr 1
    · exact heval_pat (clockLhs M ρ) j
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heval_pat (clockRhs M ρ) i]
  have hsub_eq : Subalgebra.map φ V.toWRS.subalgebra = adjoinRawPolyList gens := by
    dsimp only [WeightedRewriteSystem.subalgebra, adjoinRawPolyList]
    rw [AlgHom.map_adjoin, Set.image_union]
    congr 1
    ext z
    simp only [Set.mem_union, Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, gens,
      clockAllRawPolys, List.mem_append, List.mem_ofFn]
    constructor
    · rintro (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨⟨ρ, j⟩, rfl⟩, rfl⟩)
      · refine ⟨_, Or.inl ⟨(Fintype.equivFin (ClockAlph Digit M.Γ)) a, rfl⟩, ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact (heval_tape a).symm
      · refine ⟨_, Or.inr ⟨(Fintype.equivFin (ClockRuleIdx M × Fin r)) (ρ, j), rfl⟩, ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact (heval_rule ρ j).symm
    · rintro ⟨g, ⟨k, rfl⟩ | ⟨k, rfl⟩, rfl⟩
      · left; exact ⟨_, ⟨_, rfl⟩, heval_tape _⟩
      · right; exact ⟨_, ⟨(_, _), rfl⟩, heval_rule _ _⟩
  exact ⟨e1.trans (Subalgebra.equivOfEq _ _ hsub_eq)⟩

lemma clockedWeight_ne_resetRewind_L {Digit Q Γ : Type} {K : Type*} [Field K] {r : ℕ}
    (idxWeight₁ idxWeight₂ : Digit → Matrix (Fin r) (Fin r) K)
    (closeWeight₁ closeWeight₂ : Matrix (Fin r) (Fin r) K)
    (hidx : idxWeight₁ = idxWeight₂) (q : ClockState Q) (a : ClockAlph Digit Γ)
    (hne : (q, a) ≠ (.resetRewind, .L)) :
    clockedWeight idxWeight₁ closeWeight₁ q a = clockedWeight idxWeight₂ closeWeight₂ q a := by
  subst hidx
  cases q with
  | start => rfl
  | resetRewind =>
    cases a with
    | L => exact absurd rfl hne
    | R | cell _ => rfl
  | valIndex _ =>
    cases a with
    | L | R => rfl
    | cell c => cases c.label <;> rfl
  | valTally | valPad | valRewind | clockSeek _ | clockRewind _ | headSeek _ _
    | placeHeadRight _ | placeHeadLeft _ | simRewind _ | resetScan _ => rfl

end ClockedEncoder

/-! ### 3. Infinite Multiplicative Order & Affine Characteristic Zero -/

section SingleCoeffRegimes

lemma haltingCode_to_unit_clockedTM :
    ∃ M : OneSidedTM (Option Unit), ∀ (w_e : List Unit) (n : ℕ),
      M.Accepts (clockInputWord w_e n) ↔ HaltingCode w_e.length := by
  have hRE : REPred (fun w : List Unit => HaltingCode w.length) :=
    rePred_haltingCode.comp Primrec.list_length.to_comp
  exact rePred_to_clockedTM _ hRE

lemma undecidable_bounded_deg_infinite_order_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (g : K) (hg0 : g ≠ 0) (hg_ord : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) :
    ∃ d : ℕ, ∃ red : ℕ → HomogBoundedDegInput K d,
      Computable red ∧
      (∀ m : ℕ, ∃ hlen : (red m).1.length = (red 0).1.length,
        ∃ idx : Fin (red 0).1.length,
          ∀ j : Fin (red 0).1.length, j ≠ idx →
            (red m).1[j.1]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm) = (red 0).1[j]) ∧
      (∀ m : ℕ, FreeTwoLetterPred K (red m).1 ↔ ¬ HaltingCode m) ∧
      (∀ m : ℕ, HaltingCode m → ¬ IsFinitelyPresentedAlg K (adjoinRawPolyList (red m).1)) := by
  obtain ⟨M, hM⟩ := haltingCode_to_unit_clockedTM
  let d := 2 * clockVarCard M 1
  let idxWeight : Unit → Matrix (Fin 1) (Fin 1) K := fun _ => !![g]
  have h_idx_inv : ∀ u, IsUnit (idxWeight u).det := fun _ => by
    simpa [idxWeight, Matrix.det_fin_one] using isUnit_iff_ne_zero.mpr hg0
  let closeWeight : ℕ → Matrix (Fin 1) (Fin 1) K := fun m => !![(g ^ m)⁻¹]
  have h_close_inv : ∀ m, IsUnit (closeWeight m).det := fun m => by
    simpa [closeWeight, Matrix.det_fin_one] using
      isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero m hg0))
  let V : ℕ → FiniteTapeMachine (ClockAlph Unit M.Γ) (ClockState M.State) K 1 :=
    fun m => clockedVerifier M idxWeight h_idx_inv (closeWeight m) (h_close_inv m)
  let eAlph := Fintype.equivFin (ClockAlph Unit M.Γ)
  let eRule := Fintype.equivFin (ClockRuleIdx M × Fin 1)
  have hstep_reset : (clockedStep M .resetRewind .L).isSome = true := by
    simp [clockedStep]
  let ρ_close : ClockRuleIdx M := Sum.inl ⟨(.resetRewind, .L), hstep_reset⟩
  let k_close : Fin (Fintype.card (ClockRuleIdx M × Fin 1)) := eRule (ρ_close, 0)
  let rawGen : ℕ → RawPolyList (Fin 2) K :=
    fun m => clockAllRawPolys M 1 (1 : K)
      (fun ρ i j => matNegEntry (clockWeightRaw M idxWeight (closeWeight m) ρ) i j)
  let red : ℕ → HomogBoundedDegInput K d := fun m =>
    ⟨rawGen m, fun p hp => clockAllRawPolys_homog M 1 (1 : K) _ p hp⟩
  have hred_comp : Computable red := by
    refine Computable.subtype_mk (primrecPred_listAll_homogDegLe d) ?_
    have hneg_w : ∀ (k : Fin (Fintype.card (ClockRuleIdx M × Fin 1))),
        Computable (fun m => clockRuleRaw M 1 (1 : K)
          (fun ρ i j => matNegEntry (clockWeightRaw M idxWeight (closeWeight m) ρ) i j)
          (eRule.symm k).1 (eRule.symm k).2) := by
      intro k
      rcases hpk : eRule.symm k with ⟨ρ, j⟩
      obtain rfl : j = 0 := Fin.eq_zero j
      dsimp only
      have hw : Computable (fun m => - (clockWeightRaw M idxWeight (closeWeight m) ρ 0 0)) := by
        cases ρ with
        | inl p =>
          rcases p with ⟨⟨q, a⟩, hp⟩
          by_cases hqa : (q, a) = (.resetRewind, .L)
          · rcases hqa with ⟨rfl, rfl⟩
            have hc : Computable (fun m : ℕ => - (g ^ m)⁻¹) :=
              EffectiveField.computable_neg.comp
                (EffectiveField.computable_inv.comp
                  ((EffectiveField.computable_pow K).comp (Computable.const g) Computable.id))
            exact hc.of_eq fun m => by
              simp [clockWeightRaw, clockedWeight, closeWeight]
          · have hconst : ∀ m, - (clockWeightRaw M idxWeight (closeWeight m) (Sum.inl ⟨(q, a), hp⟩) 0 0) =
                - (clockWeightRaw M idxWeight (closeWeight 0) (Sum.inl ⟨(q, a), hp⟩) 0 0) := by
              intro m
              congr 1
              exact congrArg (fun M' => M' 0 0)
                (clockedWeight_ne_resetRewind_L idxWeight idxWeight (closeWeight m) (closeWeight 0)
                  rfl q a hqa)
            exact (Computable.const (- (clockWeightRaw M idxWeight (closeWeight 0)
              (Sum.inl ⟨(q, a), hp⟩) 0 0))).of_eq (fun m => (hconst m).symm)
        | inr p =>
          exact (Computable.const (- (1 : K))).of_eq fun _ => by
            simp [clockWeightRaw]
      let ws := [clockPatRaw M 1 (clockLhs M ρ) 0, clockPatRaw M 1 (clockRhs M ρ) 0]
      have hbin : Primrec (fun c : K => encodeRawPolyToBinary (clockVarCard M 1) (ws.zip [(1 : K), c])) :=
        (primrec_encodeRawPolyToBinary_fixedWords (clockVarCard M 1) ws).comp
          (Primrec.list_cons.comp (Primrec.const (1 : K))
            (Primrec.list_cons.comp (Primrec.id : Primrec (fun c : K => c)) (Primrec.const ([] : List K))))
      refine (hbin.to_comp.comp hw).of_eq fun m => ?_
      dsimp only [clockRuleRaw, ws, List.ofFn_succ, List.ofFn_zero, List.zip_cons_cons,
        List.zip_nil_right, matNegEntry]
      rfl
    exact computable_list_append.comp (Computable.const _) (computable_ofFn _ hneg_w)
  have hhorner : ∀ m (w_e : List Unit),
      (1 - clockedHornerProd idxWeight (closeWeight m) w_e).det = 1 - (g ^ m)⁻¹ * g ^ w_e.length := by
    intro m w_e
    have hfold : ∀ l : List Unit,
        l.foldl (fun acc u => idxWeight u * acc) 1 = !![g ^ l.length] := by
      intro l
      induction l using List.reverseRecOn with
      | nil => ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      | append_singleton l u ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp [idxWeight, Matrix.mul_apply, pow_succ, mul_comm]
    dsimp only [clockedHornerProd]
    rw [hfold, Matrix.det_fin_one]
    simp [closeWeight]
  refine ⟨d, red, hred_comp, ?_, ?_, ?_⟩
  · intro m
    have hk_lt : Fintype.card (ClockAlph Unit M.Γ) + k_close.1 < (red 0).1.length := by
      have := k_close.isLt
      change Fintype.card (ClockAlph Unit M.Γ) + k_close.1 < (clockAllRawPolys M 1 (1 : K) _).length
      rw [clockAllRawPolys_length]
      omega
    refine ⟨by simp [red, rawGen, clockAllRawPolys_length],
      ⟨Fintype.card (ClockAlph Unit M.Γ) + k_close.1, hk_lt⟩, fun j hj => ?_⟩
    simp only [Fin.getElem_fin]
    dsimp only [red, rawGen]
    by_cases hlt : j.1 < Fintype.card (ClockAlph Unit M.Γ)
    · rw [clockAllRawPolys_getElem_lt M 1 (1 : K) _ j.1 _ hlt,
        clockAllRawPolys_getElem_lt M 1 (1 : K) _ j.1 _ hlt]
    · have hsub_lt : j.1 - Fintype.card (ClockAlph Unit M.Γ) < Fintype.card (ClockRuleIdx M × Fin 1) := by
        have hlen := j.isLt
        simp only [red, rawGen, clockAllRawPolys_length] at hlen
        omega
      rw [clockAllRawPolys_getElem_ge M 1 (1 : K) _ j.1 _ (Nat.le_of_not_lt hlt) hsub_lt,
        clockAllRawPolys_getElem_ge M 1 (1 : K) _ j.1 _ (Nat.le_of_not_lt hlt) hsub_lt]
      have hne_k : (⟨j.1 - Fintype.card (ClockAlph Unit M.Γ), hsub_lt⟩ :
          Fin (Fintype.card (ClockRuleIdx M × Fin 1))) ≠ k_close := by
        intro heq
        have hval : j.1 - Fintype.card (ClockAlph Unit M.Γ) = k_close.1 := congrArg Fin.val heq
        apply hj; exact Fin.ext (by dsimp; omega)
      have hne_pair : eRule.symm ⟨j.1 - Fintype.card (ClockAlph Unit M.Γ), hsub_lt⟩ ≠ (ρ_close, 0) :=
        fun h => hne_k (eRule.symm_apply_eq.mp h)
      dsimp only [clockRuleRaw]; congr 1
      simp only [List.cons.injEq, true_and, List.ofFn_inj]
      funext i
      rw [Fin.eq_zero i]
      simp only [matNegEntry]
      congr 1
      rcases hp : eRule.symm ⟨j.1 - Fintype.card (ClockAlph Unit M.Γ), hsub_lt⟩ with ⟨ρ, j'⟩
      cases ρ with
      | inl p =>
        rcases p with ⟨⟨q, a⟩, hp'⟩
        have hqa : (q, a) ≠ (.resetRewind, .L) := by
          intro hqa'; apply hne_pair; rw [hp, Fin.eq_zero j']; rcases hqa' with ⟨rfl, rfl⟩; rfl
        have hwt := clockedWeight_ne_resetRewind_L idxWeight idxWeight (closeWeight m) (closeWeight 0)
          rfl q a hqa
        simp [clockWeightRaw, hwt]
      | inr p => rfl
  · intro m
    obtain ⟨e⟩ := clockAllRawPolys_algEquiv M idxWeight h_idx_inv (closeWeight m) (h_close_inv m)
    have hfree_eq : FreeTwoLetterPred K (red m).1 ↔ IsFreeAlgSubalgebra (V m).toWRS.subalgebra :=
      ⟨fun h => IsFreeAlgSubalgebra.of_algEquiv e.symm h,
       fun h => IsFreeAlgSubalgebra.of_algEquiv e h⟩
    rw [hfree_eq, clockedVerifier_isFree_iff M Nat.one_pos idxWeight h_idx_inv (closeWeight m) (h_close_inv m)]
    constructor
    · intro hfree hhalt
      have hdet0 : (1 - clockedHornerProd idxWeight (closeWeight m) (List.replicate m ())).det = 0 := by
        rw [hhorner, List.length_replicate, inv_mul_cancel₀ (pow_ne_zero m hg0), sub_self]
      exact hfree (List.replicate m ()) 0
        ((hM (List.replicate m ()) 0).mpr (by simpa using hhalt)) hdet0
    · intro hnhalt w_e n hacc hdet0
      rw [hM w_e n] at hacc
      rw [hhorner] at hdet0
      have heq_pow : g ^ w_e.length = g ^ m := by
        have : (g ^ m)⁻¹ * g ^ w_e.length = 1 := (sub_eq_zero.mp hdet0).symm
        calc g ^ w_e.length = g ^ m * ((g ^ m)⁻¹ * g ^ w_e.length) := by
              rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hg0), one_mul]
          _ = g ^ m := by rw [this, mul_one]
      have hlen_eq : w_e.length = m := by
        rcases lt_trichotomy w_e.length m with hlt | heq | hgt
        · exfalso
          have hdiv : g ^ (m - w_e.length) = 1 := by
            have hpow : g ^ m = g ^ w_e.length * g ^ (m - w_e.length) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            rw [← heq_pow] at hpow
            exact mul_left_cancel₀ (pow_ne_zero _ hg0) (by simpa using hpow.symm)
          exact hg_ord (m - w_e.length) (by omega) hdiv
        · exact heq
        · exfalso
          have hdiv : g ^ (w_e.length - m) = 1 := by
            have hpow : g ^ w_e.length = g ^ m * g ^ (w_e.length - m) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
            rw [heq_pow] at hpow
            exact mul_left_cancel₀ (pow_ne_zero _ hg0) (by simpa using hpow.symm)
          exact hg_ord (w_e.length - m) (by omega) hdiv
      rw [hlen_eq] at hacc
      exact hnhalt hacc
  · intro m hhalt hfp
    obtain ⟨e⟩ := clockAllRawPolys_algEquiv M idxWeight h_idx_inv (closeWeight m) (h_close_inv m)
    have hdet0 : (1 - clockedHornerProd idxWeight (closeWeight m) (List.replicate m ())).det = 0 := by
      rw [hhorner, List.length_replicate, inv_mul_cancel₀ (pow_ne_zero m hg0), sub_self]
    have hM_acc : M.Accepts (clockInputWord (List.replicate m ()) 0) :=
      (hM _ _).mpr (by simpa using hhalt)
    exact clockedVerifier_not_fp_of_witness M Nat.one_pos idxWeight h_idx_inv
      (closeWeight m) (h_close_inv m) hM_acc hdet0
      (IsFinitelyPresentedAlg.of_algEquiv e.symm hfp)

theorem undecidable_bounded_deg_infinite_order
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (g : K) (hg0 : g ≠ 0) (hg_ord : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) :
    ∃ d : ℕ, ∃ red : ℕ → BoundedDegInput K d,
      Computable red ∧
      (∀ m : ℕ, ∃ hlen : (red m).1.length = (red 0).1.length,
        ∃ idx : Fin (red 0).1.length,
          ∀ j : Fin (red 0).1.length, j ≠ idx →
            (red m).1[j.1]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm) = (red 0).1[j]) ∧
      ¬ ComputablePred (fun m => FreeBoundedDegPred K d (red m)) := by
  obtain ⟨d, redH, hcompH, hsingle, hiff, _⟩ :=
    undecidable_bounded_deg_infinite_order_homog K g hg0 hg_ord
  let red : ℕ → BoundedDegInput K d :=
    fun m => ⟨(redH m).1, fun p hp t ht => ((redH m).2 p hp).2 t ht⟩
  have hcomp : Computable red :=
    Computable.subtype_mk (primrecPred_listAll_degLe d)
      ((primrec_homogBoundedDegInput_val d).to_comp.comp hcompH)
  refine ⟨d, red, hcomp, hsingle, fun hpred => ?_⟩
  exact not_computablePred_haltingCode ((hpred.of_eq hiff).not.of_eq fun _ => not_not)

lemma undecidable_bounded_deg_charZero_affine_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [CharZero K] :
    ∃ d : ℕ, ∃ red : ℕ → HomogBoundedDegInput K d,
      Computable red ∧
      (∀ m : ℕ, ∃ hlen : (red m).1.length = (red 0).1.length,
        ∃ idx : Fin (red 0).1.length,
          ∀ j : Fin (red 0).1.length, j ≠ idx →
            (red m).1[j.1]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm) = (red 0).1[j]) ∧
      (∀ m : ℕ, FreeTwoLetterPred K (red m).1 ↔ ¬ HaltingCode m) ∧
      (∀ m : ℕ, HaltingCode m → ¬ IsFinitelyPresentedAlg K (adjoinRawPolyList (red m).1)) := by
  obtain ⟨M, hM⟩ := haltingCode_to_unit_clockedTM
  let d := 2 * clockVarCard M 2
  let A : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, 1]
  let idxWeight : Unit → Matrix (Fin 2) (Fin 2) K := fun _ => A
  have h_idx_inv : ∀ u, IsUnit (idxWeight u).det := fun _ => by
    simp [idxWeight, A, Matrix.det_fin_two]
  let closeWeight : ℕ → Matrix (Fin 2) (Fin 2) K := fun m => !![0, -1; 1, 2 - (m : K)]
  have h_close_inv : ∀ m, IsUnit (closeWeight m).det := fun m => by
    simp [closeWeight, Matrix.det_fin_two]
  let V : ℕ → FiniteTapeMachine (ClockAlph Unit M.Γ) (ClockState M.State) K 2 :=
    fun m => clockedVerifier M idxWeight h_idx_inv (closeWeight m) (h_close_inv m)
  let eAlph := Fintype.equivFin (ClockAlph Unit M.Γ)
  let eRule := Fintype.equivFin (ClockRuleIdx M × Fin 2)
  have hstep_reset : (clockedStep M .resetRewind .L).isSome = true := by
    simp [clockedStep]
  let ρ_close : ClockRuleIdx M := Sum.inl ⟨(.resetRewind, .L), hstep_reset⟩
  let k_close : Fin (Fintype.card (ClockRuleIdx M × Fin 2)) := eRule (ρ_close, 1)
  let rawGen : ℕ → RawPolyList (Fin 2) K :=
    fun m => clockAllRawPolys M 2 (1 : K)
      (fun ρ i j => matNegEntry (clockWeightRaw M idxWeight (closeWeight m) ρ) i j)
  let red : ℕ → HomogBoundedDegInput K d := fun m =>
    ⟨rawGen m, fun p hp => clockAllRawPolys_homog M 2 (1 : K) _ p hp⟩
  have hred_comp : Computable red := by
    refine Computable.subtype_mk (primrecPred_listAll_homogDegLe d) ?_
    have hneg_w : ∀ (k : Fin (Fintype.card (ClockRuleIdx M × Fin 2))),
        Computable (fun m => clockRuleRaw M 2 (1 : K)
          (fun ρ i j => matNegEntry (clockWeightRaw M idxWeight (closeWeight m) ρ) i j)
          (eRule.symm k).1 (eRule.symm k).2) := by
      intro k
      rcases hpk : eRule.symm k with ⟨ρ, j⟩
      dsimp only
      have hw : ∀ i : Fin 2,
          Computable (fun m => - (clockWeightRaw M idxWeight (closeWeight m) ρ i j)) := by
        intro i
        cases ρ with
        | inl p =>
          rcases p with ⟨⟨q, a⟩, hp⟩
          by_cases hqa : (q, a) = (.resetRewind, .L)
          · rcases hqa with ⟨rfl, rfl⟩
            fin_cases i <;> fin_cases j
            · exact (Computable.const (0 : K)).of_eq fun _ => by
                simp [clockWeightRaw, clockedWeight, closeWeight]
            · exact (Computable.const (1 : K)).of_eq fun _ => by
                simp [clockWeightRaw, clockedWeight, closeWeight]
            · exact (Computable.const (-1 : K)).of_eq fun _ => by
                simp [clockWeightRaw, clockedWeight, closeWeight]
            · have hc : Computable (fun m : ℕ => - (2 - (m : K))) :=
                EffectiveField.computable_neg.comp
                  ((EffectiveField.computable_sub K).comp (Computable.const 2)
                    (EffectiveField.computable_natCast K))
              exact hc.of_eq fun m => by
                simp [clockWeightRaw, clockedWeight, closeWeight]
          · have hconst : ∀ m, - (clockWeightRaw M idxWeight (closeWeight m) (Sum.inl ⟨(q, a), hp⟩) i j) =
                - (clockWeightRaw M idxWeight (closeWeight 0) (Sum.inl ⟨(q, a), hp⟩) i j) := by
              intro m
              congr 1
              exact congrArg (fun M' => M' i j)
                (clockedWeight_ne_resetRewind_L idxWeight idxWeight (closeWeight m) (closeWeight 0)
                  rfl q a hqa)
            exact (Computable.const (- (clockWeightRaw M idxWeight (closeWeight 0)
              (Sum.inl ⟨(q, a), hp⟩) i j))).of_eq (fun m => (hconst m).symm)
        | inr p =>
          exact (Computable.const (- ((1 : Matrix (Fin 2) (Fin 2) K) i j))).of_eq fun _ => by
            simp [clockWeightRaw]
      let ws := [clockPatRaw M 2 (clockLhs M ρ) j,
        clockPatRaw M 2 (clockRhs M ρ) 0,
        clockPatRaw M 2 (clockRhs M ρ) 1]
      have hbin : Primrec (fun cs : K × K =>
          encodeRawPolyToBinary (clockVarCard M 2) (ws.zip [(1 : K), cs.1, cs.2])) :=
        (primrec_encodeRawPolyToBinary_fixedWords (clockVarCard M 2) ws).comp
          (Primrec.list_cons.comp (Primrec.const (1 : K))
            (Primrec.list_cons.comp (Primrec.fst : Primrec (fun cs : K × K => cs.1))
              (Primrec.list_cons.comp (Primrec.snd : Primrec (fun cs : K × K => cs.2))
                (Primrec.const ([] : List K)))))
      refine (hbin.to_comp.comp (Computable.pair (hw 0) (hw 1))).of_eq fun m => ?_
      dsimp only [clockRuleRaw, ws, List.ofFn_succ, List.ofFn_zero, List.zip_cons_cons,
        List.zip_nil_right, matNegEntry]
      rfl
    exact computable_list_append.comp (Computable.const _) (computable_ofFn _ hneg_w)
  have hhorner : ∀ m (w_e : List Unit),
      (1 - clockedHornerProd idxWeight (closeWeight m) w_e).det = (m : K) - (w_e.length : K) := by
    intro m w_e
    have hfold : ∀ l : List Unit,
        l.foldl (fun acc u => idxWeight u * acc) 1 = !![1, (l.length : K); 0, 1] := by
      intro l
      induction l using List.reverseRecOn with
      | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
      | append_singleton l u ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [idxWeight, A, Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [clockedHornerProd]
    rw [hfold]
    have hmul : closeWeight m * !![1, (w_e.length : K); 0, 1] =
        !![0, -1; 1, (w_e.length : K) + 2 - (m : K)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [closeWeight, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hmul, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨d, red, hred_comp, ?_, ?_, ?_⟩
  · intro m
    have hk_lt : Fintype.card (ClockAlph Unit M.Γ) + k_close.1 < (red 0).1.length := by
      have := k_close.isLt
      change Fintype.card (ClockAlph Unit M.Γ) + k_close.1 < (clockAllRawPolys M 2 (1 : K) _).length
      rw [clockAllRawPolys_length]
      omega
    refine ⟨by simp [red, rawGen, clockAllRawPolys_length],
      ⟨Fintype.card (ClockAlph Unit M.Γ) + k_close.1, hk_lt⟩, fun j hj => ?_⟩
    simp only [Fin.getElem_fin]
    dsimp only [red, rawGen]
    by_cases hlt : j.1 < Fintype.card (ClockAlph Unit M.Γ)
    · rw [clockAllRawPolys_getElem_lt M 2 (1 : K) _ j.1 _ hlt,
        clockAllRawPolys_getElem_lt M 2 (1 : K) _ j.1 _ hlt]
    · have hsub_lt : j.1 - Fintype.card (ClockAlph Unit M.Γ) < Fintype.card (ClockRuleIdx M × Fin 2) := by
        have hlen := j.isLt
        simp only [red, rawGen, clockAllRawPolys_length] at hlen
        omega
      rw [clockAllRawPolys_getElem_ge M 2 (1 : K) _ j.1 _ (Nat.le_of_not_lt hlt) hsub_lt,
        clockAllRawPolys_getElem_ge M 2 (1 : K) _ j.1 _ (Nat.le_of_not_lt hlt) hsub_lt]
      have hne_k : (⟨j.1 - Fintype.card (ClockAlph Unit M.Γ), hsub_lt⟩ :
          Fin (Fintype.card (ClockRuleIdx M × Fin 2))) ≠ k_close := by
        intro heq
        have hval : j.1 - Fintype.card (ClockAlph Unit M.Γ) = k_close.1 := congrArg Fin.val heq
        apply hj; exact Fin.ext (by dsimp; omega)
      have hne_pair : eRule.symm ⟨j.1 - Fintype.card (ClockAlph Unit M.Γ), hsub_lt⟩ ≠ (ρ_close, 1) :=
        fun h => hne_k (eRule.symm_apply_eq.mp h)
      dsimp only [clockRuleRaw]; congr 1
      simp only [List.cons.injEq, true_and, List.ofFn_inj]
      funext i
      simp only [matNegEntry]
      congr 1
      rcases hp : eRule.symm ⟨j.1 - Fintype.card (ClockAlph Unit M.Γ), hsub_lt⟩ with ⟨ρ, j'⟩
      cases ρ with
      | inl p =>
        rcases p with ⟨⟨q, a⟩, hp'⟩
        by_cases hqa : (q, a) = (.resetRewind, .L)
        · have hj0 : j' = 0 := by
            fin_cases j'
            · rfl
            · exfalso; apply hne_pair; rw [hp]; rcases hqa with ⟨rfl, rfl⟩; rfl
          subst hj0
          rcases hqa with ⟨rfl, rfl⟩
          fin_cases i <;> simp [clockWeightRaw, clockedWeight, closeWeight]
        · have hwt := clockedWeight_ne_resetRewind_L idxWeight idxWeight (closeWeight m) (closeWeight 0)
            rfl q a hqa
          simp [clockWeightRaw, hwt]
      | inr p => rfl
  · intro m
    obtain ⟨e⟩ := clockAllRawPolys_algEquiv M idxWeight h_idx_inv (closeWeight m) (h_close_inv m)
    have hfree_eq : FreeTwoLetterPred K (red m).1 ↔ IsFreeAlgSubalgebra (V m).toWRS.subalgebra :=
      ⟨fun h => IsFreeAlgSubalgebra.of_algEquiv e.symm h,
       fun h => IsFreeAlgSubalgebra.of_algEquiv e h⟩
    rw [hfree_eq, clockedVerifier_isFree_iff M (by omega) idxWeight h_idx_inv (closeWeight m) (h_close_inv m)]
    constructor
    · intro hfree hhalt
      have hdet0 : (1 - clockedHornerProd idxWeight (closeWeight m) (List.replicate m ())).det = 0 := by
        rw [hhorner, List.length_replicate, sub_self]
      exact hfree (List.replicate m ()) 0
        ((hM (List.replicate m ()) 0).mpr (by simpa using hhalt)) hdet0
    · intro hnhalt w_e n hacc hdet0
      rw [hM w_e n] at hacc
      rw [hhorner] at hdet0
      have heq : (w_e.length : K) = (m : K) := (sub_eq_zero.mp hdet0).symm
      have hlen : w_e.length = m := Nat.cast_injective heq
      rw [hlen] at hacc
      exact hnhalt hacc
  · intro m hhalt hfp
    obtain ⟨e⟩ := clockAllRawPolys_algEquiv M idxWeight h_idx_inv (closeWeight m) (h_close_inv m)
    have hdet0 : (1 - clockedHornerProd idxWeight (closeWeight m) (List.replicate m ())).det = 0 := by
      rw [hhorner, List.length_replicate, sub_self]
    have hM_acc : M.Accepts (clockInputWord (List.replicate m ()) 0) :=
      (hM _ _).mpr (by simpa using hhalt)
    exact clockedVerifier_not_fp_of_witness M (by omega) idxWeight h_idx_inv
      (closeWeight m) (h_close_inv m) hM_acc hdet0
      (IsFinitelyPresentedAlg.of_algEquiv e.symm hfp)

theorem undecidable_bounded_deg_charZero_affine
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [CharZero K] :
    ∃ d : ℕ, ∃ red : ℕ → BoundedDegInput K d,
      Computable red ∧
      (∀ m : ℕ, ∃ hlen : (red m).1.length = (red 0).1.length,
        ∃ idx : Fin (red 0).1.length,
          ∀ j : Fin (red 0).1.length, j ≠ idx →
            (red m).1[j.1]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm) = (red 0).1[j]) ∧
      ¬ ComputablePred (fun m => FreeBoundedDegPred K d (red m)) := by
  obtain ⟨d, redH, hcompH, hsingle, hiff, _⟩ :=
    undecidable_bounded_deg_charZero_affine_homog K
  let red : ℕ → BoundedDegInput K d :=
    fun m => ⟨(redH m).1, fun p hp t ht => ((redH m).2 p hp).2 t ht⟩
  have hcomp : Computable red :=
    Computable.subtype_mk (primrecPred_listAll_degLe d)
      ((primrec_homogBoundedDegInput_val d).to_comp.comp hcompH)
  refine ⟨d, red, hcomp, hsingle, fun hpred => ?_⟩
  exact not_computablePred_haltingCode ((hpred.of_eq hiff).not.of_eq fun _ => not_not)

end SingleCoeffRegimes

/-! ### 4. Computable Monic Irreducibles and Effective Minimal Polynomial Sequences -/

section MinPolySequences

/-- Multiply two polynomials given as coefficient lists (constant term first). -/
def polyMulList {R : Type*} [Semiring R] (a b : List R) : List R :=
  if a.isEmpty || b.isEmpty then []
  else (List.range (a.length + b.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum

lemma listToPoly_coeff {R : Type*} [Semiring R] (cs : List R) (k : ℕ) :
    (listToPoly cs).coeff k = cs.getD k 0 := by
  induction cs generalizing k with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    simp only [listToPoly, List.foldr_cons]
    cases k with
    | zero => simp [Polynomial.coeff_C]
    | succ k =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Polynomial.coeff_X_mul, zero_add, List.getD_cons_succ]
      exact ih k

lemma listToPoly_polyMulList {R : Type*} [CommSemiring R] (a b : List R) :
    listToPoly (polyMulList a b) = listToPoly a * listToPoly b := by
  by_cases ha : a = []
  · subst ha; simp [polyMulList, listToPoly]
  by_cases hb : b = []
  · subst hb; simp [polyMulList, listToPoly]
  have ha_ne : a.isEmpty = false := List.isEmpty_eq_false_iff.mpr ha
  have hb_ne : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr hb
  ext k
  rw [listToPoly_coeff, Polynomial.coeff_mul]
  simp only [polyMulList, ha_ne, hb_ne, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  by_cases hk : k < a.length + b.length - 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum_range : ∀ n (f : ℕ → R),
        ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
    rw [hsum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [listToPoly_coeff, listToPoly_coeff]
  · have hge : a.length + b.length - 1 ≤ k := Nat.le_of_not_lt hk
    have hnone : ((List.range (a.length + b.length - 1)).map fun k =>
        ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum)[k]? = none := by
      rw [List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]
    rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [listToPoly_coeff, listToPoly_coeff]
    by_cases h1 : x.1 < a.length
    · have h2 : b.length ≤ x.2 := by
        have : 0 < a.length := List.length_pos_of_ne_nil ha
        have : 0 < b.length := List.length_pos_of_ne_nil hb
        omega
      rw [List.getD_eq_getElem?_getD (l := b), List.getElem?_eq_none h2, Option.getD_none, mul_zero]
    · have h2 : a.length ≤ x.1 := Nat.le_of_not_lt h1
      rw [List.getD_eq_getElem?_getD (l := a), List.getElem?_eq_none h2, Option.getD_none, zero_mul]

lemma listToPoly_eq_of_getLast_one {R : Type*} [Semiring R] [Nontrivial R]
    {a b : List R} (ha : a.getLast? = some 1) (hb : b.getLast? = some 1)
    (heq : listToPoly a = listToPoly b) : a = b := by
  have ha_ne : a ≠ [] := fun h => by simp [h] at ha
  have hb_ne : b ≠ [] := fun h => by simp [h] at hb
  have hlast_a : a.getD (a.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, ha]; rfl
  have hlast_b : b.getD (b.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hb]; rfl
  have hlen : a.length = b.length := by
    rcases lt_trichotomy a.length b.length with hlt | heq_l | hgt
    · exfalso
      have hc := congrArg (fun p : Polynomial R => p.coeff (b.length - 1)) heq
      rw [listToPoly_coeff, listToPoly_coeff, hlast_b] at hc
      have hge : a.length ≤ b.length - 1 := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none] at hc
      exact zero_ne_one hc
    · exact heq_l
    · exfalso
      have hc := congrArg (fun p : Polynomial R => p.coeff (a.length - 1)) heq
      rw [listToPoly_coeff, listToPoly_coeff, hlast_a] at hc
      have hge : b.length ≤ a.length - 1 := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none] at hc
      exact one_ne_zero hc
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have hc := congrArg (fun p : Polynomial R => p.coeff i) heq
  rw [listToPoly_coeff, listToPoly_coeff, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hc
  exact hc

lemma listToPoly_monic_and_deg {R : Type*} [Semiring R] [Nontrivial R]
    {cs : List R} (hlast : cs.getLast? = some 1) :
    (listToPoly cs).Monic ∧ (listToPoly cs).natDegree = cs.length - 1 := by
  have hne : cs ≠ [] := fun h => by simp [h] at hlast
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  have hdeg_le : (listToPoly cs).natDegree ≤ cs.length - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [listToPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none]
  have hlead : (listToPoly cs).coeff (cs.length - 1) = 1 := by
    rw [listToPoly_coeff, List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast]; rfl
  have hdeg : (listToPoly cs).natDegree = cs.length - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
  refine ⟨?_, hdeg⟩
  dsimp only [Polynomial.Monic, Polynomial.leadingCoeff]
  rw [hdeg, hlead]

lemma poly_to_list_of_monic {R : Type*} [Semiring R] [Nontrivial R]
    {P : Polynomial R} (hmon : P.Monic) :
    ∃ cs : List R, cs.length = P.natDegree + 1 ∧ cs.getLast? = some 1 ∧ listToPoly cs = P := by
  let cs := List.ofFn fun i : Fin (P.natDegree + 1) => P.coeff i.1
  refine ⟨cs, List.length_ofFn, ?_, ?_⟩
  · rw [List.getLast?_eq_getElem?]
    simp only [cs, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn,
      lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte]
    exact congrArg some hmon.leadingCoeff
  · ext k
    rw [listToPoly_coeff, List.getD_eq_getElem?_getD]
    by_cases hk : k < P.natDegree + 1
    · rw [List.getElem?_ofFn]; simp [hk]
    · rw [List.getElem?_eq_none (by dsimp only [cs]; rw [List.length_ofFn]; omega), Option.getD_none]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma primrec_polyMulList (p : ℕ) [Fact p.Prime] :
    Primrec₂ (polyMulList (R := ZMod p)) := by
  have hadd : Primrec₂ (fun x y : ZMod p => x + y) :=
    Primrec.dom_finite (α := ZMod p × ZMod p) (fun xy => xy.1 + xy.2)
  have hmul : Primrec₂ (fun x y : ZMod p => x * y) :=
    Primrec.dom_finite (α := ZMod p × ZMod p) (fun xy => xy.1 * xy.2)
  have hsum : Primrec (fun l : List (ZMod p) => l.sum) := by
    have hf := Primrec.list_foldl (Primrec.id : Primrec (fun l : List (ZMod p) => l))
      (Primrec.const (0 : ZMod p))
      (show Primrec₂ (fun _ : List (ZMod p) => fun sb : ZMod p × ZMod p => sb.1 + sb.2) from
        hadd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    exact hf.of_eq fun l => by
      clear hf
      have : ∀ (s : ZMod p) (xs : List (ZMod p)), xs.foldl (· + ·) s = s + xs.sum := by
        intro s xs
        induction xs generalizing s with
        | nil => simp
        | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]
      simpa using this 0 l
  have hgetD : Primrec₂ (fun (l : List (ZMod p)) (i : ℕ) => l.getD i 0) :=
    (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const (0 : ZMod p))).of_eq fun q => by
      dsimp only
      rw [List.getD_eq_getElem?_getD]
  have hcoeff : Primrec₂ (fun (ab : List (ZMod p) × List (ZMod p)) (k : ℕ) =>
      ((List.range (k + 1)).map fun i => ab.1.getD i 0 * ab.2.getD (k - i) 0).sum) := by
    have hmap := Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (show Primrec₂ (fun (abk : (List (ZMod p) × List (ZMod p)) × ℕ) (i : ℕ) =>
          abk.1.1.getD i 0 * abk.1.2.getD (abk.2 - i) 0) from
        hmul.comp
          (hgetD.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (hgetD.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
    exact hsum.comp hmap
  have hprod := Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_sub.comp
        (Primrec.nat_add.comp
          (Primrec.list_length.comp Primrec.fst)
          (Primrec.list_length.comp Primrec.snd))
        (Primrec.const 1)))
    hcoeff
  have heq_list : Primrec (fun q : List (ZMod p) × List (ZMod p) => decide (q.1 = q.2)) :=
    primrecPred_decide Primrec.eq
  have hcond := Primrec.cond
    (Primrec.or.comp
      (heq_list.comp (Primrec.pair Primrec.fst (Primrec.const ([] : List (ZMod p)))))
      (heq_list.comp (Primrec.pair Primrec.snd (Primrec.const ([] : List (ZMod p))))))
    (Primrec.const ([] : List (ZMod p)))
    hprod
  refine hcond.of_eq fun ab => ?_
  rcases ab with ⟨a, b⟩
  dsimp only [polyMulList]
  cases a <;> cases b <;> simp

def listCodeBound (p : ℕ) [Fact p.Prime] (L : ℕ) : ℕ :=
  let M₀ := (Finset.univ : Finset (ZMod p)).sup Encodable.encode
  Nat.rec 1 (fun _ acc => Nat.pair M₀ acc + 1) L

lemma primrec_listCodeBound (p : ℕ) [Fact p.Prime] :
    Primrec (listCodeBound p) := by
  let M₀ := (Finset.univ : Finset (ZMod p)).sup Encodable.encode
  have hstep : Primrec₂ (fun (_ : ℕ) (q : ℕ × ℕ) => Nat.pair M₀ q.2 + 1) :=
    (Primrec.succ.comp ((Primrec.encode (α := ℕ × ℕ)).comp
      (Primrec.pair (Primrec.const M₀) (Primrec.snd.comp Primrec.snd)))).of_eq fun _ => rfl
  exact (Primrec.nat_rec (Primrec.const (1 : ℕ)) hstep).comp
    (Primrec.id : Primrec (fun n : ℕ => n)) (Primrec.id : Primrec (fun n : ℕ => n))

lemma encode_lt_listCodeBound (p : ℕ) [Fact p.Prime] :
    ∀ {L : ℕ} {cs : List (ZMod p)}, cs.length ≤ L → Encodable.encode cs < listCodeBound p L := by
  intro L
  induction L with
  | zero =>
    intro cs hle
    have h0 : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    simp [listCodeBound]
  | succ L ih =>
    intro cs hle
    cases cs with
    | nil =>
      have : ∀ n, 0 < listCodeBound p n := by
        intro n; induction n <;> simp [listCodeBound]
      simpa using this (L + 1)
    | cons a cs =>
      have hlen : cs.length ≤ L := by simpa using hle
      have hrec := ih hlen
      have ha_le : Encodable.encode a ≤ (Finset.univ : Finset (ZMod p)).sup Encodable.encode :=
        Finset.le_sup (Finset.mem_univ a)
      change Encodable.encode (a :: cs) < Nat.pair _ (listCodeBound p L) + 1
      have hstrict : Nat.pair (Encodable.encode a) (Encodable.encode cs) <
          Nat.pair ((Finset.univ : Finset (ZMod p)).sup Encodable.encode) (listCodeBound p L) := by
        have hstep1 : Nat.pair (Encodable.encode a) (Encodable.encode cs) ≤
            Nat.pair ((Finset.univ : Finset (ZMod p)).sup Encodable.encode) (Encodable.encode cs) := by
          dsimp only [Nat.pair]
          split_ifs <;> nlinarith
        have hstep2 : Nat.pair ((Finset.univ : Finset (ZMod p)).sup Encodable.encode) (Encodable.encode cs) <
            Nat.pair ((Finset.univ : Finset (ZMod p)).sup Encodable.encode) (listCodeBound p L) :=
          Nat.pair_lt_pair_right _ hrec
        exact lt_of_le_of_lt hstep1 hstep2
      have henc : Encodable.encode (a :: cs) = Nat.pair (Encodable.encode a) (Encodable.encode cs) + 1 := rfl
      omega

def isValidFinExtBool (p : ℕ) [Fact p.Prime] (cs : List (ZMod p)) : Bool :=
  decide (2 ≤ cs.length) &&
    decide (cs.getLast? = some 1) &&
    decide (cs ≠ [0, 1]) &&
    !(List.range (listCodeBound p cs.length)).any fun c₁ =>
      match Encodable.decode (α := List (ZMod p)) c₁ with
      | none => false
      | some g =>
        decide (2 ≤ g.length) && decide (g.length < cs.length) && decide (g.getLast? = some 1) &&
          (List.range (listCodeBound p cs.length)).any fun c₂ =>
            match Encodable.decode (α := List (ZMod p)) c₂ with
            | none => false
            | some q =>
              decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
                decide (polyMulList g q = cs)

lemma primrec_isValidFinExtBool (p : ℕ) [Fact p.Prime] :
    Primrec (isValidFinExtBool p) := by
  have hany : ∀ {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ → Bool},
      Primrec f → Primrec₂ g → Primrec (fun a => (f a).any (g a)) := by
    intro α _ f g hf hg
    have hfold := Primrec.list_foldl hf (Primrec.const false)
      (show Primrec₂ (fun (a : α) (sb : Bool × ℕ) => sb.1 || g a sb.2) from
        Primrec.or.comp (Primrec.fst.comp Primrec.snd)
          (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
    refine hfold.of_eq fun a => ?_
    clear hfold
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, Bool.false_or, List.any_cons]
      cases hx : g a x with
      | false => simpa [hx] using ih
      | true =>
        clear ih
        have ht : ∀ l : List ℕ, l.foldl (fun acc y => acc || g a y) true = true := by
          intro l; induction l <;> simp [*]
        simpa [hx] using ht xs
  have hdec : Primrec (Encodable.decode (α := List (ZMod p))) := Primrec.decode
  have hlast : Primrec (fun l : List (ZMod p) => l.getLast?) := by
    have hf : Primrec (fun l : List (ZMod p) => l[l.length - 1]?) :=
      Primrec.list_getElem?.comp Primrec.id
        (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
    exact hf.of_eq fun l => (List.getLast?_eq_getElem?).symm
  have hle : Primrec (fun q : ℕ × ℕ => decide (q.1 ≤ q.2)) := primrecPred_decide Primrec.nat_le
  have hlt : Primrec (fun q : ℕ × ℕ => decide (q.1 < q.2)) := primrecPred_decide Primrec.nat_lt
  have heq_opt : Primrec (fun q : Option (ZMod p) × Option (ZMod p) => decide (q.1 = q.2)) :=
    primrecPred_decide Primrec.eq
  have heq_list : Primrec (fun q : List (ZMod p) × List (ZMod p) => decide (q.1 = q.2)) :=
    primrecPred_decide Primrec.eq
  have hinner : Primrec (fun p' : (List (ZMod p) × List (ZMod p)) × ℕ =>
      match Encodable.decode (α := List (ZMod p)) p'.2 with
      | none => false
      | some q =>
        decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
          decide (polyMulList p'.1.2 q = p'.1.1)) := by
    have hinner_some_raw : Primrec (fun s : ((List (ZMod p) × List (ZMod p)) × ℕ) × List (ZMod p) =>
        decide (2 ≤ s.2.length) && decide (s.2.getLast? = some 1) &&
          decide (polyMulList s.1.1.2 s.2 = s.1.1.1)) :=
      Primrec.and.comp
        (Primrec.and.comp
          (hle.comp (Primrec.pair (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)))
          (heq_opt.comp (Primrec.pair (hlast.comp Primrec.snd) (Primrec.const (some (1 : ZMod p))))))
        (heq_list.comp (Primrec.pair
          (Primrec.comp (primrec_polyMulList p)
            (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    have hinner_some : Primrec₂ (fun (a : (List (ZMod p) × List (ZMod p)) × ℕ) (q : List (ZMod p)) =>
        decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
          decide (polyMulList a.1.2 q = a.1.1)) := hinner_some_raw
    refine (Primrec.option_casesOn (hdec.comp Primrec.snd) (Primrec.const false) hinner_some).of_eq fun p' => ?_
    cases Encodable.decode (α := List (ZMod p)) p'.2 <;> rfl
  have hinner₂ : Primrec₂ (fun (csg : List (ZMod p) × List (ZMod p)) (c₂ : ℕ) =>
      match Encodable.decode (α := List (ZMod p)) c₂ with
      | none => false
      | some q =>
        decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
          decide (polyMulList csg.2 q = csg.1)) := hinner
  have hinner_any : Primrec (fun csg : List (ZMod p) × List (ZMod p) =>
      (List.range (listCodeBound p csg.1.length)).any (fun c₂ =>
        match Encodable.decode (α := List (ZMod p)) c₂ with
        | none => false
        | some q =>
          decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
            decide (polyMulList csg.2 q = csg.1))) :=
    hany (Primrec.list_range.comp ((primrec_listCodeBound p).comp (Primrec.list_length.comp Primrec.fst)))
      hinner₂
  have houter : Primrec (fun p' : List (ZMod p) × ℕ =>
      match Encodable.decode (α := List (ZMod p)) p'.2 with
      | none => false
      | some g =>
        decide (2 ≤ g.length) && decide (g.length < p'.1.length) && decide (g.getLast? = some 1) &&
          (List.range (listCodeBound p p'.1.length)).any fun c₂ =>
            match Encodable.decode (α := List (ZMod p)) c₂ with
            | none => false
            | some q =>
              decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
                decide (polyMulList g q = p'.1)) := by
    have houter_some_raw : Primrec (fun s : (List (ZMod p) × ℕ) × List (ZMod p) =>
        decide (2 ≤ s.2.length) && decide (s.2.length < s.1.1.length) &&
          decide (s.2.getLast? = some 1) &&
          (List.range (listCodeBound p s.1.1.length)).any fun c₂ =>
            match Encodable.decode (α := List (ZMod p)) c₂ with
            | none => false
            | some q =>
              decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
                decide (polyMulList s.2 q = s.1.1)) :=
      Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (hle.comp (Primrec.pair (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)))
            (hlt.comp (Primrec.pair (Primrec.list_length.comp Primrec.snd)
              (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))))
          (heq_opt.comp (Primrec.pair (hlast.comp Primrec.snd) (Primrec.const (some (1 : ZMod p))))))
        (hinner_any.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
    have houter_some : Primrec₂ (fun (a : List (ZMod p) × ℕ) (g : List (ZMod p)) =>
        decide (2 ≤ g.length) && decide (g.length < a.1.length) &&
          decide (g.getLast? = some 1) &&
          (List.range (listCodeBound p a.1.length)).any fun c₂ =>
            match Encodable.decode (α := List (ZMod p)) c₂ with
            | none => false
            | some q =>
              decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
                decide (polyMulList g q = a.1)) := houter_some_raw
    refine (Primrec.option_casesOn (hdec.comp Primrec.snd) (Primrec.const false) houter_some).of_eq fun p' => ?_
    cases Encodable.decode (α := List (ZMod p)) p'.2 <;> rfl
  have houter₂ : Primrec₂ (fun (cs : List (ZMod p)) (c₁ : ℕ) =>
      match Encodable.decode (α := List (ZMod p)) c₁ with
      | none => false
      | some g =>
        decide (2 ≤ g.length) && decide (g.length < cs.length) && decide (g.getLast? = some 1) &&
          (List.range (listCodeBound p cs.length)).any fun c₂ =>
            match Encodable.decode (α := List (ZMod p)) c₂ with
            | none => false
            | some q =>
              decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
                decide (polyMulList g q = cs)) := houter
  have houter_any := hany (Primrec.list_range.comp ((primrec_listCodeBound p).comp Primrec.list_length))
    houter₂
  have hne01 : Primrec (fun cs : List (ZMod p) => decide (cs ≠ [0, 1])) :=
    (Primrec.not.comp (heq_list.comp (Primrec.pair Primrec.id (Primrec.const ([0, 1] : List (ZMod p)))))).of_eq fun cs => by
      simp [ne_eq]
  have hbody := Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (hle.comp (Primrec.pair (Primrec.const 2) Primrec.list_length))
        (heq_opt.comp (Primrec.pair hlast (Primrec.const (some (1 : ZMod p))))))
      hne01)
    (Primrec.not.comp houter_any)
  exact hbody.of_eq fun cs => rfl

lemma isValidFinExtBool_iff (p : ℕ) [Fact p.Prime] (cs : List (ZMod p)) :
    isValidFinExtBool p cs = true ↔
      cs.getLast? = some 1 ∧ ValidFinExtPoly cs ∧ listToPoly cs ≠ Polynomial.X := by
  dsimp only [isValidFinExtBool]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_false,
    List.mem_range, ne_eq]
  constructor
  · rintro ⟨⟨⟨hlen, hlast⟩, hne01⟩, hno⟩
    obtain ⟨hmon, hdeg⟩ := listToPoly_monic_and_deg hlast
    have hdeg1 : 1 ≤ (listToPoly cs).natDegree := by omega
    have hneX : listToPoly cs ≠ Polynomial.X := by
      intro hX
      apply hne01
      exact listToPoly_eq_of_getLast_one hlast (by simp) (by simpa [listToPoly] using hX)
    have hirred : Irreducible (listToPoly cs) := by
      refine irreducible_iff.mpr ⟨fun hu => by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
        fun a b hmul => ?_⟩
      by_contra hnot
      simp only [not_or] at hnot
      rcases hnot with ⟨hau, hbu⟩
      have ha0 : a ≠ 0 := fun h => by subst h; simp at hmul; exact hmon.ne_zero hmul
      have hb0 : b ≠ 0 := fun h => by subst h; simp at hmul; exact hmon.ne_zero hmul
      have ha_pos : 1 ≤ a.natDegree := by
        by_contra h0
        have ha0_deg : a.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0_deg] at hau ha0
        exact hau (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using ha0)))
      have hb_pos : 1 ≤ b.natDegree := by
        by_contra h0
        have hb0_deg : b.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0_deg] at hbu hb0
        exact hbu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hb0)))
      let gm := Polynomial.C a.leadingCoeff⁻¹ * a
      let qm := Polynomial.C b.leadingCoeff⁻¹ * b
      have hgm_deg : gm.natDegree = a.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0))
      have hqm_deg : qm.natDegree = b.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb0))
      have hgm_mon : gm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hgm_deg, Polynomial.coeff_C_mul]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0)
      have hqm_mon : qm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hqm_deg, Polynomial.coeff_C_mul]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hb0)
      have hlead_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hmul
        rw [Polynomial.leadingCoeff_mul, hmon.leadingCoeff] at this
        exact this.symm
      have hgm_qm : gm * qm = listToPoly cs := by
        calc gm * qm = Polynomial.C (a.leadingCoeff * b.leadingCoeff)⁻¹ * (a * b) := by
              simp only [gm, qm, mul_inv, map_mul]; ring
          _ = listToPoly cs := by rw [hlead_mul, inv_one, map_one, one_mul, ← hmul]
      have hdeg_sum : gm.natDegree + qm.natDegree = (listToPoly cs).natDegree := by
        rw [← Polynomial.natDegree_mul hgm_mon.ne_zero hqm_mon.ne_zero, hgm_qm]
      obtain ⟨gL, hgL_len, hgL_last, hgL_poly⟩ := poly_to_list_of_monic hgm_mon
      obtain ⟨qL, hqL_len, hqL_last, hqL_poly⟩ := poly_to_list_of_monic hqm_mon
      have hgL_ge2 : 2 ≤ gL.length := by omega
      have hqL_ge2 : 2 ≤ qL.length := by omega
      have hgq_ne : gL ≠ [] ∧ qL ≠ [] :=
        ⟨List.ne_nil_of_length_pos (by omega), List.ne_nil_of_length_pos (by omega)⟩
      have hlast_mul : (polyMulList gL qL).getLast? = some 1 := by
        have hlen_m : (polyMulList gL qL).length = gL.length + qL.length - 1 := by
          simp [polyMulList, List.isEmpty_eq_false_iff.mpr hgq_ne.1,
            List.isEmpty_eq_false_iff.mpr hgq_ne.2]
        rw [List.getLast?_eq_getElem?, hlen_m]
        have hm_lt : gL.length + qL.length - 1 - 1 < (polyMulList gL qL).length := by
          rw [hlen_m]; omega
        rw [List.getElem?_eq_getElem hm_lt]
        congr 1
        have hcoeff : (listToPoly (polyMulList gL qL)).coeff (gL.length + qL.length - 2) = 1 := by
          rw [listToPoly_polyMulList, hgL_poly, hqL_poly, hgm_qm]
          have hdeg_eq : (listToPoly cs).natDegree = gL.length + qL.length - 2 := by omega
          rw [← hdeg_eq]
          exact hmon.leadingCoeff
        have hidx_eq : gL.length + qL.length - 1 - 1 = gL.length + qL.length - 2 := by omega
        rw [listToPoly_coeff, List.getD_eq_getElem?_getD, ← hidx_eq,
          List.getElem?_eq_getElem hm_lt, Option.getD_some] at hcoeff
        exact hcoeff
      have heq_mul : polyMulList gL qL = cs := by
        apply listToPoly_eq_of_getLast_one hlast_mul hlast
        rw [listToPoly_polyMulList, hgL_poly, hqL_poly, hgm_qm]
      have hc1 : Encodable.encode gL < listCodeBound p cs.length :=
        encode_lt_listCodeBound p (by omega)
      have hc2 : Encodable.encode qL < listCodeBound p cs.length :=
        encode_lt_listCodeBound p (by omega)
      have hbad := hno (Encodable.encode gL) hc1
      simp only [Encodable.encodek] at hbad
      have htrue : (decide (2 ≤ gL.length) && decide (gL.length < cs.length) &&
          decide (gL.getLast? = some 1) &&
          (List.range (listCodeBound p cs.length)).any (fun c₂ =>
            match Encodable.decode (α := List (ZMod p)) c₂ with
            | none => false
            | some q => decide (2 ≤ q.length) && decide (q.getLast? = some 1) &&
                decide (polyMulList gL q = cs))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
        refine ⟨⟨⟨hgL_ge2, by omega⟩, hgL_last⟩, Encodable.encode qL, hc2, ?_⟩
        simp only [Encodable.encodek, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hqL_ge2, hqL_last⟩, heq_mul⟩
      exact hbad htrue
    exact ⟨hlast, ⟨hmon, hdeg1, hirred⟩, hneX⟩
  · rintro ⟨hlast, ⟨hmon, hdeg1, hirred⟩, hneX⟩
    have hdeg := (listToPoly_monic_and_deg hlast).2
    have hlen : 2 ≤ cs.length := by omega
    have hne01 : cs ≠ [0, 1] := fun h => by apply hneX; simp [h, listToPoly]
    refine ⟨⟨⟨hlen, hlast⟩, hne01⟩, fun c₁ hc₁ => ?_⟩
    cases hd1 : Encodable.decode (α := List (ZMod p)) c₁ with
    | none => simp
    | some g =>
      by_contra htrue
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at htrue
      rcases htrue with ⟨⟨⟨hg_len, hg_lt⟩, hg_last⟩, c₂, _, h2⟩
      cases hd2 : Encodable.decode (α := List (ZMod p)) c₂ with
      | none => simp [hd2] at h2
      | some q =>
        simp only [hd2, Bool.and_eq_true, decide_eq_true_eq] at h2
        rcases h2 with ⟨⟨hq_len, hq_last⟩, hmul⟩
        have hpoly : listToPoly cs = listToPoly g * listToPoly q := by
          rw [← hmul, listToPoly_polyMulList]
        obtain ⟨hg_mon, hg_deg⟩ := listToPoly_monic_and_deg hg_last
        obtain ⟨hq_mon, hq_deg⟩ := listToPoly_monic_and_deg hq_last
        have hirr_unit := hirred.isUnit_or_isUnit hpoly
        rcases hirr_unit with hgu | hqu
        · have := Polynomial.natDegree_eq_zero_of_isUnit hgu; omega
        · have := Polynomial.natDegree_eq_zero_of_isUnit hqu; omega

def validFinExtSearchBool (p : ℕ) [Fact p.Prime] (seen : List (List (ZMod p))) (c : ℕ) : Bool :=
  match Encodable.decode (α := List (ZMod p)) c with
  | none => false
  | some cs => isValidFinExtBool p cs && decide (cs ∉ seen)

lemma exists_fresh_validFinExtBool (p : ℕ) [Fact p.Prime] (seen : List (List (ZMod p))) :
    ∃ c : ℕ, validFinExtSearchBool p seen c = true := by
  let polys : List (Polynomial (ZMod p)) :=
    (seen.map listToPoly).filter (fun q => decide (q ≠ 0 ∧ q ≠ Polynomial.X))
  let P : Polynomial (ZMod p) := Polynomial.X * polys.prod + 1
  have hprod_ne : polys.prod ≠ 0 := by
    intro h0
    rw [List.prod_eq_zero_iff] at h0
    simp only [polys, List.mem_filter, List.mem_map, decide_eq_true_eq] at h0
    exact h0.2.1 rfl
  have hXP_deg : 1 ≤ (Polynomial.X * polys.prod).natDegree := by
    rw [Polynomial.natDegree_X_mul hprod_ne]
    omega
  have hP_deg : 1 ≤ P.natDegree := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hXP_deg
    · simp only [Polynomial.natDegree_one]; omega
  have hP_ne0 : P ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hP_deg
    omega
  have hP_nu : ¬ IsUnit P := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨f, hfirr, hfdvd⟩ := WfDvdMonoid.exists_irreducible_factor hP_nu hP_ne0
  have hf0 : f ≠ 0 := hfirr.ne_zero
  let g := Polynomial.C f.leadingCoeff⁻¹ * f
  have hg_deg : g.natDegree = f.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0))
  have hg_mon : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, Polynomial.coeff_C_mul]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0)
  have hunitC : IsUnit (Polynomial.C (f.leadingCoeff⁻¹)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0)))
  have hgirr : Irreducible g := (associated_unit_mul_left f _ hunitC).symm.irreducible hfirr
  have hgdvd : g ∣ P := hunitC.mul_left_dvd.mpr hfdvd
  have hg_neX : g ≠ Polynomial.X := by
    intro hX
    rw [hX] at hgdvd
    have hX1 : (Polynomial.X : Polynomial (ZMod p)) ∣ 1 := by
      have : (Polynomial.X : Polynomial (ZMod p)) ∣ P - Polynomial.X * polys.prod :=
        dvd_sub hgdvd (dvd_mul_right Polynomial.X polys.prod)
      have hsub : P - Polynomial.X * polys.prod = 1 := add_sub_cancel_left _ _
      rwa [hsub] at this
    have hXu : IsUnit (Polynomial.X : Polynomial (ZMod p)) := isUnit_iff_dvd_one.mpr hX1
    have := Polynomial.natDegree_eq_zero_of_isUnit hXu
    simp at this
  have hg_deg1 : 1 ≤ g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hgirr hg_mon
    have h1 : Polynomial.C (g.coeff 0) = 1 := by
      have := hg_mon.leadingCoeff
      simp [Polynomial.leadingCoeff] at this
      simp [this]
    rw [h1] at hgirr
    exact hgirr.not_isUnit isUnit_one
  obtain ⟨cs, _, hcs_last, hcs_poly⟩ := poly_to_list_of_monic hg_mon
  have hval : isValidFinExtBool p cs = true :=
    (isValidFinExtBool_iff p cs).mpr ⟨hcs_last, ⟨hcs_poly ▸ hg_mon, hcs_poly ▸ hg_deg1, hcs_poly ▸ hgirr⟩,
      hcs_poly ▸ hg_neX⟩
  have hnot_mem : cs ∉ seen := by
    intro hmem
    have hg_mem : g ∈ polys := by
      simp only [polys, List.mem_filter, List.mem_map, decide_eq_true_eq]
      refine ⟨⟨cs, hmem, hcs_poly⟩, hg_mon.ne_zero, hg_neX⟩
    have hgdvd_prod : g ∣ polys.prod := List.dvd_prod hg_mem
    have hgdvd_1 : g ∣ 1 := by
      have : g ∣ P - Polynomial.X * polys.prod :=
        dvd_sub hgdvd (dvd_mul_of_dvd_right hgdvd_prod Polynomial.X)
      have hsub : P - Polynomial.X * polys.prod = 1 := add_sub_cancel_left _ _
      rwa [hsub] at this
    exact hgirr.not_isUnit (isUnit_iff_dvd_one.mpr hgdvd_1)
  refine ⟨Encodable.encode cs, ?_⟩
  dsimp only [validFinExtSearchBool]
  simp only [Encodable.encodek, hval, decide_eq_true hnot_mem, Bool.and_self]

def nextValidFinExt (p : ℕ) [Fact p.Prime] (seen : List (List (ZMod p))) : List (ZMod p) :=
  let c := Nat.find (exists_fresh_validFinExtBool p seen)
  (Encodable.decode (α := List (ZMod p)) c).getD []

lemma computable_nextValidFinExt (p : ℕ) [Fact p.Prime] :
    Computable (nextValidFinExt p) := by
  have hbool : Computable (fun q : List (List (ZMod p)) × ℕ => validFinExtSearchBool p q.1 q.2) := by
    have hnotmem : Computable (fun q : List (List (ZMod p)) × List (ZMod p) => decide (q.2 ∉ q.1)) := by
      have hany := computable_list_any (Computable.fst : Computable (fun q : List (List (ZMod p)) × List (ZMod p) => q.1))
        ((primrecPred_decide Primrec.eq).to_comp.comp
          (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
      refine (Primrec.not.to_comp.comp hany).of_eq fun q => ?_
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false]
      constructor
      · intro h hm
        exact absurd (decide_eq_true rfl) (h q.2 hm)
      · intro h x hx hdec
        have hqx : q.2 = x := of_decide_eq_true hdec
        rw [← hqx] at hx
        exact h hx
    have hsome_raw : Computable (fun s : (List (List (ZMod p)) × ℕ) × List (ZMod p) =>
        isValidFinExtBool p s.2 && decide (s.2 ∉ s.1.1)) :=
      (Computable.cond
        ((primrec_isValidFinExtBool p).to_comp.comp Computable.snd)
        (hnotmem.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
        (Computable.const false)).of_eq fun s => by
          cases isValidFinExtBool p s.2 <;> rfl
    have hsome : Computable₂ (fun (q : List (List (ZMod p)) × ℕ) (cs : List (ZMod p)) =>
        isValidFinExtBool p cs && decide (cs ∉ q.1)) := hsome_raw
    refine (Computable.option_casesOn
      ((Primrec.decode (α := List (ZMod p))).to_comp.comp Computable.snd)
      (Computable.const false) hsome).of_eq fun q => ?_
    dsimp only [validFinExtSearchBool]
    cases Encodable.decode (α := List (ZMod p)) q.2 <;> rfl
  have hpred : ComputablePred (fun q : List (List (ZMod p)) × ℕ =>
      validFinExtSearchBool p q.1 q.2 = true) :=
    ⟨fun q => inferInstanceAs (Decidable (validFinExtSearchBool p q.1 q.2 = true)),
      hbool.of_eq fun q => by cases h : validFinExtSearchBool p q.1 q.2 <;> simp [h]⟩
  have hfind : Computable (fun seen : List (List (ZMod p)) =>
      Nat.find (exists_fresh_validFinExtBool p seen)) :=
    Computable.find (P := fun seen c => validFinExtSearchBool p seen c = true)
      hpred (exists_fresh_validFinExtBool p)
  exact (Computable.comp Primrec.option_getD.to_comp
    (Computable.pair
      ((Primrec.decode (α := List (ZMod p))).to_comp.comp hfind)
      (Computable.const ([] : List (ZMod p))))).of_eq fun _ => rfl

lemma nextValidFinExt_spec (p : ℕ) [Fact p.Prime] (seen : List (List (ZMod p))) :
    isValidFinExtBool p (nextValidFinExt p seen) = true ∧ nextValidFinExt p seen ∉ seen := by
  let c := Nat.find (exists_fresh_validFinExtBool p seen)
  have hspec : (match Encodable.decode (α := List (ZMod p)) c with
      | none => false
      | some cs => isValidFinExtBool p cs && decide (cs ∉ seen)) = true :=
    Nat.find_spec (exists_fresh_validFinExtBool p seen)
  dsimp only [nextValidFinExt]
  change isValidFinExtBool p ((Encodable.decode (α := List (ZMod p)) c).getD []) = true ∧
    (Encodable.decode (α := List (ZMod p)) c).getD [] ∉ seen
  cases hd : Encodable.decode (α := List (ZMod p)) c with
  | none =>
    rw [hd] at hspec
    exact absurd hspec Bool.false_ne_true
  | some cs =>
    rw [hd] at hspec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
    rw [Option.getD_some]
    exact hspec

def monicIrredSeqAux (p : ℕ) [Fact p.Prime] : ℕ → List (List (ZMod p))
  | 0 => []
  | n + 1 =>
    let prev := monicIrredSeqAux p n
    prev ++ [nextValidFinExt p prev]

/-- Reusable computable sequence of distinct monic irreducible polynomials `≠ X` in `(ZMod p)[X]`. -/
def monicIrredSeq (p : ℕ) [Fact p.Prime] (n : ℕ) : List (ZMod p) :=
  nextValidFinExt p (monicIrredSeqAux p n)

lemma computable_monicIrredSeqAux (p : ℕ) [Fact p.Prime] :
    Computable (monicIrredSeqAux p) := by
  have hrec := Computable.nat_rec Computable.id (Computable.const ([] : List (List (ZMod p))))
    (show Computable₂ (fun _ : ℕ => fun q : ℕ × List (List (ZMod p)) =>
        q.2 ++ [nextValidFinExt p q.2]) from
      computable_list_append.comp (Computable.snd.comp Computable.snd)
        (Computable.list_cons.comp
          ((computable_nextValidFinExt p).comp (Computable.snd.comp Computable.snd))
          (Computable.const ([] : List (List (ZMod p))))))
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    dsimp only [monicIrredSeqAux] at ih ⊢
    rw [← ih]

lemma computable_monicIrredSeq (p : ℕ) [Fact p.Prime] :
    Computable (monicIrredSeq p) :=
  (computable_nextValidFinExt p).comp (computable_monicIrredSeqAux p)

lemma monicIrredSeq_spec (p : ℕ) [Fact p.Prime] :
    (∀ m : ℕ, (monicIrredSeq p m).getLast? = some 1 ∧
      ValidFinExtPoly (monicIrredSeq p m) ∧
      listToPoly (monicIrredSeq p m) ≠ Polynomial.X) ∧
    Function.Injective (monicIrredSeq p) := by
  have hmem : ∀ i j : ℕ, i < j → monicIrredSeq p i ∈ monicIrredSeqAux p j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [monicIrredSeqAux, List.mem_append, List.mem_singleton]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr rfl
  refine ⟨fun m => (isValidFinExtBool_iff p _).mp (nextValidFinExt_spec p _).1, fun m₁ m₂ heq => ?_⟩
  dsimp only [monicIrredSeq] at heq
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exfalso
    have hbad := (nextValidFinExt_spec p (monicIrredSeqAux p m₂)).2
    rw [← heq] at hbad
    exact hbad (hmem m₁ m₂ hlt)
  · rfl
  · exfalso
    have hbad := (nextValidFinExt_spec p (monicIrredSeqAux p m₁)).2
    rw [heq] at hbad
    exact hbad (hmem m₂ m₁ hgt)

lemma monicIrredSeq_poly_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun m => listToPoly (monicIrredSeq p m)) := by
  intro m₁ m₂ heq
  apply (monicIrredSeq_spec p).2
  exact listToPoly_eq_of_getLast_one ((monicIrredSeq_spec p).1 m₁).1
    ((monicIrredSeq_spec p).1 m₂).1 heq

/-- Evaluate a coefficient list over `ZMod p` at `τ : K` using `ℕ`-casts (`c.val : K`). -/
def evalZModList (K : Type*) [Semiring K] {p : ℕ} (cs : List (ZMod p)) (τ : K) : K :=
  cs.foldr (fun c acc => (c.val : K) + τ * acc) 0

lemma evalZModList_eq_aeval {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (cs : List (ZMod p)) (τ : K) :
    letI : Algebra (ZMod p) K := ZMod.algebra K p
    evalZModList K cs τ = Polynomial.aeval τ (listToPoly cs) := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  induction cs with
  | nil => simp [evalZModList, listToPoly]
  | cons c cs ih =>
    change (c.val : K) + τ * evalZModList K cs τ =
      Polynomial.aeval τ (Polynomial.C c + Polynomial.X * listToPoly cs)
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ih]
    congr 1
    have hcast : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
    rw [← map_natCast (algebraMap (ZMod p) K) c.val, hcast]

lemma computable_evalZModList (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (p : ℕ) [Fact p.Prime] :
    Computable₂ (fun (cs : List (ZMod p)) (τ : K) => evalZModList K cs τ) := by
  have hrev_eq : ∀ (cs : List (ZMod p)) (τ : K),
      evalZModList K cs τ = cs.reverse.foldl (fun acc c => (c.val : K) + τ * acc) 0 := by
    intro cs τ
    dsimp only [evalZModList]
    rw [← List.foldr_reverse]
    simp [List.reverse_reverse]
  have hstep : Computable (fun q : (List (ZMod p) × K) × K × ZMod p =>
      (q.2.2.val : K) + q.1.2 * q.2.1) := by
    have hc : Computable (fun q : (List (ZMod p) × K) × K × ZMod p => (q.2.2.val : K)) :=
      (EffectiveField.computable_natCast K).comp
        ((Primrec.dom_finite (fun c : ZMod p => c.val)).to_comp.comp
          (Computable.snd.comp Computable.snd))
    exact EffectiveField.computable_add.comp hc
      (EffectiveField.computable_mul.comp
        (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
  have hfold := computable_list_foldl _
    (Primrec.list_reverse.to_comp.comp Computable.fst)
    (Computable.const (0 : K))
    hstep
  exact hfold.of_eq fun q => (hrev_eq q.1 q.2).symm

def rootMinPolySearchBool (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [Infinite K] (p : ℕ) [Fact p.Prime] (seen : List (List (ZMod p))) (k : ℕ) : Bool :=
  let i := (Nat.unpair k).1
  let c := (Nat.unpair k).2
  match Encodable.decode (α := List (ZMod p)) c with
  | none => false
  | some cs =>
    isValidFinExtBool p cs &&
      decide (cs ∉ seen) &&
      decide (enumK K i ≠ 0) &&
      decide (evalZModList K cs (enumK K i) = 0)

lemma exists_fresh_root_minpoly (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1)
    (seen : List (List (ZMod p))) :
    ∃ k : ℕ, rootMinPolySearchBool K p seen k = true := by
  let alg : Algebra (ZMod p) K := ZMod.algebra K p
  let : Algebra (ZMod p) K := alg
  let polys : List (Polynomial (ZMod p)) :=
    (seen.map listToPoly).filter (fun q => decide (q ≠ 0))
  let badP : Polynomial K :=
    Polynomial.X * ((polys.map (Polynomial.map (algebraMap (ZMod p) K))).prod)
  have hbad_ne : badP ≠ 0 := by
    refine mul_ne_zero Polynomial.X_ne_zero ?_
    intro h0
    rw [List.prod_eq_zero_iff] at h0
    simp only [polys, List.mem_map, List.mem_filter, decide_eq_true_eq] at h0
    rcases h0 with ⟨q, ⟨_, hq0⟩, hmap0⟩
    exact hq0 ((Polynomial.map_injective _ (RingHom.injective (algebraMap (ZMod p) K))) (by simpa using hmap0))
  have hinf := Infinite.exists_notMem_finset (badP.roots.toFinset)
  obtain ⟨τ, hτ_not_mem⟩ := hinf
  have hτ_nroot : badP.eval τ ≠ 0 := by
    intro hev
    apply hτ_not_mem
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hbad_ne]
    exact hev
  have hτ0 : τ ≠ 0 := by
    intro h0
    apply hτ_nroot
    simp [badP, h0]
  have hτ_seen : ∀ cs ∈ seen, listToPoly cs ≠ 0 → evalZModList K cs τ ≠ 0 := by
    intro cs hmem hne0 hev
    rw [evalZModList_eq_aeval p] at hev
    apply hτ_nroot
    have hmem_p : listToPoly cs ∈ polys := by
      simp [polys, hne0]
      exact ⟨cs, hmem, rfl⟩
    have hdvd : Polynomial.map (algebraMap (ZMod p) K) (listToPoly cs) ∣ badP :=
      dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hmem_p)) _
    rcases hdvd with ⟨Q, hQ⟩
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.aeval_def, hev, zero_mul]
  obtain ⟨i, hi⟩ := enumK_surjective K τ
  obtain ⟨n, hn_pos, hn_pow⟩ := htors τ hτ0
  have halg : IsAlgebraic (ZMod p) τ := by
    refine ⟨Polynomial.X ^ n - 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff n) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_right (Nat.ne_of_gt hn_pos), sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    · simp [map_sub, map_pow, hn_pow]
  let mp := minpoly (ZMod p) τ
  have hmp_mon : mp.Monic := minpoly.monic halg.isIntegral
  have hmp_irr : Irreducible mp := minpoly.irreducible halg.isIntegral
  have hmp_deg : 1 ≤ mp.natDegree := Nat.succ_le_of_lt (minpoly.natDegree_pos halg.isIntegral)
  have hmp_neX : mp ≠ Polynomial.X := by
    intro hX
    have := minpoly.aeval (ZMod p) τ
    rw [show minpoly (ZMod p) τ = mp from rfl, hX, Polynomial.aeval_X] at this
    exact hτ0 this
  obtain ⟨cs, _, hcs_last, hcs_poly⟩ := poly_to_list_of_monic hmp_mon
  have hval : isValidFinExtBool p cs = true :=
    (isValidFinExtBool_iff p cs).mpr ⟨hcs_last, ⟨hcs_poly ▸ hmp_mon, hcs_poly ▸ hmp_deg, hcs_poly ▸ hmp_irr⟩,
      hcs_poly ▸ hmp_neX⟩
  have hev0 : evalZModList K cs τ = 0 := by
    rw [evalZModList_eq_aeval p, hcs_poly]
    exact minpoly.aeval (ZMod p) τ
  have hnot_seen : cs ∉ seen := by
    intro hmem
    exact hτ_seen cs hmem (hcs_poly ▸ hmp_mon.ne_zero) hev0
  refine ⟨Nat.pair i (Encodable.encode cs), ?_⟩
  dsimp only [rootMinPolySearchBool]
  simp [Nat.unpair_pair, Encodable.encodek, hval, hnot_seen, hi, hτ0, hev0]

noncomputable def nextEffectiveMinPoly (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1)
    (seen : List (List (ZMod p))) : K × List (ZMod p) :=
  let k := Nat.find (exists_fresh_root_minpoly K p htors seen)
  let i := (Nat.unpair k).1
  let c := (Nat.unpair k).2
  (enumK K i, (Encodable.decode (α := List (ZMod p)) c).getD [])

lemma computable_nextEffectiveMinPoly (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1) :
    Computable (nextEffectiveMinPoly K p htors) := by
  have heval := computable_evalZModList K p
  have hbool : Computable (fun q : List (List (ZMod p)) × ℕ => rootMinPolySearchBool K p q.1 q.2) := by
    have hunp : Computable (fun q : List (List (ZMod p)) × ℕ => Nat.unpair q.2) :=
      Primrec.unpair.to_comp.comp Computable.snd
    have hnotmem : Computable (fun q : List (List (ZMod p)) × List (ZMod p) => decide (q.2 ∉ q.1)) := by
      have hany := computable_list_any (Computable.fst : Computable (fun q : List (List (ZMod p)) × List (ZMod p) => q.1))
        ((primrecPred_decide Primrec.eq).to_comp.comp
          (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
      refine (Primrec.not.to_comp.comp hany).of_eq fun q => ?_
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false]
      constructor
      · intro h hm
        exact absurd (decide_eq_true rfl) (h q.2 hm)
      · intro h x hx hdec
        have hqx : q.2 = x := of_decide_eq_true hdec
        rw [← hqx] at hx
        exact h hx
    have hτ : Computable (fun s : (List (List (ZMod p)) × ℕ) × List (ZMod p) =>
        enumK K (Nat.unpair s.1.2).1) :=
      (EffectiveField.computable_enumK K).comp
        (Computable.fst.comp (Primrec.unpair.to_comp.comp (Computable.snd.comp Computable.fst)))
    have hne0 : Computable (fun s : (List (List (ZMod p)) × ℕ) × List (ZMod p) =>
        decide (enumK K (Nat.unpair s.1.2).1 ≠ 0)) :=
      (Primrec.not.to_comp.comp
        ((computablePred_decide (EffectiveField.computable_eq K)).comp
          (Computable.pair hτ (Computable.const (0 : K))))).of_eq fun s => by
        simp [ne_eq]
    have hev_val : Computable (fun s : (List (List (ZMod p)) × ℕ) × List (ZMod p) =>
        evalZModList K s.2 (enumK K (Nat.unpair s.1.2).1)) :=
      (Computable.comp heval (Computable.pair Computable.snd hτ)).of_eq fun _ => rfl
    have hev0 : Computable (fun s : (List (List (ZMod p)) × ℕ) × List (ZMod p) =>
        decide (evalZModList K s.2 (enumK K (Nat.unpair s.1.2).1) = 0)) :=
      ((computablePred_decide (EffectiveField.computable_eq K)).comp
        (Computable.pair hev_val (Computable.const (0 : K)))).of_eq fun _ => rfl
    have hb1 : Computable (fun s : (List (List (ZMod p)) × ℕ) × List (ZMod p) =>
        isValidFinExtBool p s.2 && decide (s.2 ∉ s.1.1)) :=
      (Computable.cond
        ((primrec_isValidFinExtBool p).to_comp.comp Computable.snd)
        (hnotmem.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
        (Computable.const false)).of_eq fun s => by
          cases isValidFinExtBool p s.2 <;> rfl
    have hb2 : Computable (fun s : (List (List (ZMod p)) × ℕ) × List (ZMod p) =>
        (isValidFinExtBool p s.2 && decide (s.2 ∉ s.1.1)) &&
          decide (enumK K (Nat.unpair s.1.2).1 ≠ 0)) :=
      (Computable.cond hb1 hne0 (Computable.const false)).of_eq fun s => by
        cases isValidFinExtBool p s.2 && decide (s.2 ∉ s.1.1) <;> rfl
    have hsome_raw : Computable (fun s : (List (List (ZMod p)) × ℕ) × List (ZMod p) =>
        isValidFinExtBool p s.2 && decide (s.2 ∉ s.1.1) &&
          decide (enumK K (Nat.unpair s.1.2).1 ≠ 0) &&
          decide (evalZModList K s.2 (enumK K (Nat.unpair s.1.2).1) = 0)) :=
      (Computable.cond hb2 hev0 (Computable.const false)).of_eq fun s => by
        cases isValidFinExtBool p s.2 && decide (s.2 ∉ s.1.1) &&
          decide (enumK K (Nat.unpair s.1.2).1 ≠ 0) <;> rfl
    have hsome : Computable₂ (fun (q : List (List (ZMod p)) × ℕ) (cs : List (ZMod p)) =>
        isValidFinExtBool p cs && decide (cs ∉ q.1) &&
          decide (enumK K (Nat.unpair q.2).1 ≠ 0) &&
          decide (evalZModList K cs (enumK K (Nat.unpair q.2).1) = 0)) := hsome_raw
    refine (Computable.option_casesOn
      ((Primrec.decode (α := List (ZMod p))).to_comp.comp (Computable.snd.comp hunp))
      (Computable.const false) hsome).of_eq fun q => ?_
    dsimp only [rootMinPolySearchBool]
    cases Encodable.decode (α := List (ZMod p)) (Nat.unpair q.2).2 <;> rfl
  have hpred : ComputablePred (fun q : List (List (ZMod p)) × ℕ =>
      rootMinPolySearchBool K p q.1 q.2 = true) :=
    ⟨fun q => inferInstanceAs (Decidable (rootMinPolySearchBool K p q.1 q.2 = true)),
      hbool.of_eq fun q => by cases h : rootMinPolySearchBool K p q.1 q.2 <;> simp [h]⟩
  have hfind : Computable (fun seen : List (List (ZMod p)) =>
      Nat.find (exists_fresh_root_minpoly K p htors seen)) :=
    Computable.find (P := fun seen k => rootMinPolySearchBool K p seen k = true)
      hpred (exists_fresh_root_minpoly K p htors)
  exact Computable.pair
    ((EffectiveField.computable_enumK K).comp (Computable.fst.comp (Primrec.unpair.to_comp.comp hfind)))
    (Computable.comp Primrec.option_getD.to_comp
      (Computable.pair
        ((Primrec.decode (α := List (ZMod p))).to_comp.comp (Computable.snd.comp (Primrec.unpair.to_comp.comp hfind)))
        (Computable.const ([] : List (ZMod p)))))

noncomputable def effectiveMinPolySeqAux (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1) : ℕ → List (List (ZMod p))
  | 0 => []
  | n + 1 =>
    let prev := effectiveMinPolySeqAux K p htors n
    prev ++ [(nextEffectiveMinPoly K p htors prev).2]

/-- Reusable computable sequence `(τ_m, cs_m)` of elements in `K` with pairwise distinct
monic irreducible minimal polynomials `listToPoly cs_m ≠ X` over `ZMod p`. -/
noncomputable def effectiveMinPolySeq (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1) (m : ℕ) : K × List (ZMod p) :=
  nextEffectiveMinPoly K p htors (effectiveMinPolySeqAux K p htors m)

theorem effective_minpoly_seq (K : Type) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1) :
    Computable (effectiveMinPolySeq K p htors) ∧
    (∀ m : ℕ,
      let τ := (effectiveMinPolySeq K p htors m).1
      let cs := (effectiveMinPolySeq K p htors m).2
      letI : Algebra (ZMod p) K := ZMod.algebra K p
      τ ≠ 0 ∧ cs.getLast? = some 1 ∧ ValidFinExtPoly cs ∧ listToPoly cs ≠ Polynomial.X ∧
        Polynomial.aeval τ (listToPoly cs) = 0 ∧ minpoly (ZMod p) τ = listToPoly cs) ∧
    Function.Injective (fun m => (effectiveMinPolySeq K p htors m).2) := by
  have haux_comp : Computable (effectiveMinPolySeqAux K p htors) := by
    have hrec := Computable.nat_rec Computable.id (Computable.const ([] : List (List (ZMod p))))
      (show Computable₂ (fun _ : ℕ => fun q : ℕ × List (List (ZMod p)) =>
          q.2 ++ [(nextEffectiveMinPoly K p htors q.2).2]) from
        computable_list_append.comp (Computable.snd.comp Computable.snd)
          (Computable.list_cons.comp
            (Computable.snd.comp ((computable_nextEffectiveMinPoly K p htors).comp
              (Computable.snd.comp Computable.snd)))
            (Computable.const ([] : List (List (ZMod p))))))
    refine hrec.of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [id_eq] at ih ⊢
      dsimp only [effectiveMinPolySeqAux] at ih ⊢
      rw [← ih]
  have hcomp : Computable (effectiveMinPolySeq K p htors) :=
    (computable_nextEffectiveMinPoly K p htors).comp haux_comp
  have hnext : ∀ seen,
      let res := nextEffectiveMinPoly K p htors seen
      letI : Algebra (ZMod p) K := ZMod.algebra K p
      res.1 ≠ 0 ∧ res.2.getLast? = some 1 ∧ ValidFinExtPoly res.2 ∧
        listToPoly res.2 ≠ Polynomial.X ∧ Polynomial.aeval res.1 (listToPoly res.2) = 0 ∧
        res.2 ∉ seen := by
    intro seen
    let k := Nat.find (exists_fresh_root_minpoly K p htors seen)
    have hspec : (match Encodable.decode (α := List (ZMod p)) (Nat.unpair k).2 with
        | none => false
        | some cs =>
          isValidFinExtBool p cs &&
            decide (cs ∉ seen) &&
            decide (enumK K (Nat.unpair k).1 ≠ 0) &&
            decide (evalZModList K cs (enumK K (Nat.unpair k).1) = 0)) = true :=
      Nat.find_spec (exists_fresh_root_minpoly K p htors seen)
    dsimp only [nextEffectiveMinPoly]
    change enumK K (Nat.unpair k).1 ≠ 0 ∧
      ((Encodable.decode (α := List (ZMod p)) (Nat.unpair k).2).getD []).getLast? = some 1 ∧
      ValidFinExtPoly ((Encodable.decode (α := List (ZMod p)) (Nat.unpair k).2).getD []) ∧
      listToPoly ((Encodable.decode (α := List (ZMod p)) (Nat.unpair k).2).getD []) ≠ Polynomial.X ∧
      letI : Algebra (ZMod p) K := ZMod.algebra K p
      Polynomial.aeval (enumK K (Nat.unpair k).1)
        (listToPoly ((Encodable.decode (α := List (ZMod p)) (Nat.unpair k).2).getD [])) = 0 ∧
      ((Encodable.decode (α := List (ZMod p)) (Nat.unpair k).2).getD []) ∉ seen
    cases hd : Encodable.decode (α := List (ZMod p)) (Nat.unpair k).2 with
    | none =>
      rw [hd] at hspec
      exact absurd hspec Bool.false_ne_true
    | some cs =>
      rw [hd] at hspec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
      rcases hspec with ⟨⟨⟨hval, hnot⟩, hne0⟩, hev⟩
      obtain ⟨hlast, hvf, hneX⟩ := (isValidFinExtBool_iff p cs).mp hval
      let : Algebra (ZMod p) K := ZMod.algebra K p
      rw [Option.getD_some]
      refine ⟨hne0, hlast, hvf, hneX, ?_, hnot⟩
      rw [← evalZModList_eq_aeval p]
      exact hev
  refine ⟨hcomp, fun m => ?_, ?_⟩
  · obtain ⟨hne0, hlast, hvf, hneX, haeval, _⟩ := hnext (effectiveMinPolySeqAux K p htors m)
    dsimp only [effectiveMinPolySeq]
    let : Algebra (ZMod p) K := ZMod.algebra K p
    refine ⟨hne0, hlast, hvf, hneX, haeval, ?_⟩
    have hint : IsIntegral (ZMod p) (nextEffectiveMinPoly K p htors (effectiveMinPolySeqAux K p htors m)).1 :=
      ⟨listToPoly _, hvf.1, haeval⟩
    have hdvd : minpoly (ZMod p) (nextEffectiveMinPoly K p htors (effectiveMinPolySeqAux K p htors m)).1 ∣
        listToPoly (nextEffectiveMinPoly K p htors (effectiveMinPolySeqAux K p htors m)).2 :=
      minpoly.dvd (ZMod p) _ haeval
    have hmon_mp : (minpoly (ZMod p) (nextEffectiveMinPoly K p htors (effectiveMinPolySeqAux K p htors m)).1).Monic :=
      minpoly.monic hint
    have hassoc := (minpoly.irreducible hint).associated_of_dvd hvf.2.2 hdvd
    exact Polynomial.eq_of_monic_of_associated hmon_mp hvf.1 hassoc
  · have hmem : ∀ i j : ℕ, i < j →
        (effectiveMinPolySeq K p htors i).2 ∈ effectiveMinPolySeqAux K p htors j := by
      intro i j hij
      induction j with
      | zero => omega
      | succ j ih =>
        simp only [effectiveMinPolySeqAux, List.mem_append, List.mem_singleton]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
        · exact Or.inl (ih hlt)
        · exact Or.inr rfl
    intro m₁ m₂ heq
    dsimp only [effectiveMinPolySeq] at heq
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exfalso
      have hbad := (hnext (effectiveMinPolySeqAux K p htors m₂)).2.2.2.2.2
      rw [← heq] at hbad
      exact hbad (hmem m₁ m₂ hlt)
    · rfl
    · exfalso
      have hbad := (hnext (effectiveMinPolySeqAux K p htors m₁)).2.2.2.2.2
      rw [heq] at hbad
      exact hbad (hmem m₂ m₁ hgt)

end MinPolySequences

/-! ### 5. Infinite Algebraic Char-p, General Infinite Fields, and Finite-Field Decidability -/

section AlgebraicCharPAndGeneralInfinite

lemma horner_fold_det {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (τ : K) :
    let idxWeight : ZMod p → Matrix (Fin 2) (Fin 2) K := fun c => !![τ, (c.val : K); 0, 1]
    let closeWeight : Matrix (Fin 2) (Fin 2) K := !![1, 0; 1, 1]
    ∀ w_e : List (ZMod p),
      (1 - clockedHornerProd idxWeight closeWeight w_e).det = - evalZModList K w_e.reverse τ := by
  intro idxWeight closeWeight w_e
  have hfold : ∀ l : List (ZMod p),
      l.foldl (fun acc c => idxWeight c * acc) 1 =
        !![τ ^ l.length, evalZModList K l.reverse τ; 0, 1] := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [evalZModList]
    | append_singleton l c ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hrev : evalZModList K (l ++ [c]).reverse τ = (c.val : K) + τ * evalZModList K l.reverse τ := by
        simp [evalZModList]
      rw [hrev]
      ext i j; fin_cases i <;> fin_cases j <;> simp [idxWeight, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, mul_comm]
      ring
  dsimp only [clockedHornerProd]
  rw [hfold]
  have hmul : closeWeight * !![τ ^ w_e.length, evalZModList K w_e.reverse τ; 0, 1] =
      !![τ ^ w_e.length, evalZModList K w_e.reverse τ;
        τ ^ w_e.length, evalZModList K w_e.reverse τ + 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [closeWeight, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma undecidable_bounded_deg_algebraic_charP_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1) :
    ∃ d : ℕ, ∃ red : ℕ → HomogBoundedDegInput K d,
      Computable red ∧
      (∀ m : ℕ, FreeTwoLetterPred K (red m).1 ↔ ¬ HaltingCode m) ∧
      (∀ m : ℕ, HaltingCode m → ¬ IsFinitelyPresentedAlg K (adjoinRawPolyList (red m).1)) := by
  obtain ⟨hseq_comp, hseq_spec, hseq_inj⟩ := effective_minpoly_seq K p htors
  let seq := effectiveMinPolySeq K p htors
  have hrev_inj : Function.Injective (fun m => (seq m).2.reverse) :=
    fun m₁ m₂ heq => hseq_inj (List.reverse_injective heq)
  let R_alg : List (ZMod p) → Prop := fun w_e => ∃ m : ℕ, w_e = (seq m).2.reverse ∧ HaltingCode m
  have hRE : REPred R_alg :=
    rePred_image_of_inj
      (Primrec.list_reverse.to_comp.comp (Computable.snd.comp hseq_comp))
      hrev_inj rePred_haltingCode
  obtain ⟨M, hM⟩ := rePred_to_clockedTM R_alg hRE
  let d := 2 * clockVarCard M 2
  let idxWeight : ℕ → ZMod p → Matrix (Fin 2) (Fin 2) K :=
    fun m c => !![(seq m).1, (c.val : K); 0, 1]
  have h_idx_inv : ∀ m c, IsUnit (idxWeight m c).det := fun m c => by
    have hτ0 : (seq m).1 ≠ 0 := (hseq_spec m).1
    simpa [idxWeight, Matrix.det_fin_two] using isUnit_iff_ne_zero.mpr hτ0
  let closeWeight : Matrix (Fin 2) (Fin 2) K := !![1, 0; 1, 1]
  have h_close_inv : IsUnit closeWeight.det := by
    simp [closeWeight, Matrix.det_fin_two]
  let V : ℕ → FiniteTapeMachine (ClockAlph (ZMod p) M.Γ) (ClockState M.State) K 2 :=
    fun m => clockedVerifier M (idxWeight m) (h_idx_inv m) closeWeight h_close_inv
  let eRule := Fintype.equivFin (ClockRuleIdx M × Fin 2)
  let rawGen : ℕ → RawPolyList (Fin 2) K :=
    fun m => clockAllRawPolys M 2 (1 : K)
      (fun ρ i j => - (clockWeightRaw M (idxWeight m) closeWeight ρ i j))
  let red : ℕ → HomogBoundedDegInput K d := fun m =>
    ⟨rawGen m, fun g hg => clockAllRawPolys_homog M 2 (1 : K) _ g hg⟩
  have hred_comp : Computable red := by
    refine Computable.subtype_mk (primrecPred_listAll_homogDegLe d) ?_
    have hτ_comp : Computable (fun m => (seq m).1) := Computable.fst.comp hseq_comp
    have hneg_w : ∀ (k : Fin (Fintype.card (ClockRuleIdx M × Fin 2))),
        Computable (fun m => clockRuleRaw M 2 (1 : K)
          (fun ρ i j => - (clockWeightRaw M (idxWeight m) closeWeight ρ i j))
          (eRule.symm k).1 (eRule.symm k).2) := by
      intro k
      rcases hpk : eRule.symm k with ⟨ρ, j⟩
      have hw : ∀ i : Fin 2,
          Computable (fun m => - (clockWeightRaw M (idxWeight m) closeWeight ρ i j)) := by
        intro i
        cases ρ with
        | inl p' =>
          rcases p' with ⟨⟨q, a⟩, hp'⟩
          cases q with
          | valIndex isFirst =>
            cases a with
            | L | R => exact Computable.const (- ((1 : Matrix (Fin 2) (Fin 2) K) i j))
            | cell cell =>
              cases hc : cell.label with
              | indexDigit c =>
                fin_cases i <;> fin_cases j
                · exact (EffectiveField.computable_neg.comp hτ_comp).of_eq fun m => by
                    simp [clockWeightRaw, clockedWeight, idxWeight, hc]
                · exact (Computable.const (- ((c.val : K)))).of_eq fun m => by
                    simp [clockWeightRaw, clockedWeight, idxWeight, hc]
                · exact (Computable.const (0 : K)).of_eq fun m => by
                    simp [clockWeightRaw, clockedWeight, idxWeight, hc]
                · exact (Computable.const (- (1 : K))).of_eq fun m => by
                    simp [clockWeightRaw, clockedWeight, idxWeight, hc]
              | sepHash | tally1 | bang | pad =>
                exact (Computable.const (- ((1 : Matrix (Fin 2) (Fin 2) K) i j))).of_eq fun m => by
                  simp [clockWeightRaw, clockedWeight, hc]
          | resetRewind =>
            cases a with
            | L =>
              exact (Computable.const (- (closeWeight i j))).of_eq fun m => by
                simp [clockWeightRaw, clockedWeight]
            | R | cell _ =>
              exact (Computable.const (- ((1 : Matrix (Fin 2) (Fin 2) K) i j))).of_eq fun m => by
                simp [clockWeightRaw, clockedWeight]
          | start | valTally | valPad | valRewind | clockSeek _ | clockRewind _ | headSeek _ _
            | placeHeadRight _ | placeHeadLeft _ | simRewind _ | resetScan _ =>
            exact (Computable.const (- ((1 : Matrix (Fin 2) (Fin 2) K) i j))).of_eq fun m => by
              simp [clockWeightRaw, clockedWeight]
        | inr p' =>
          exact (Computable.const (- ((1 : Matrix (Fin 2) (Fin 2) K) i j))).of_eq fun m => by
            simp [clockWeightRaw]
      let ws := [clockPatRaw M 2 (clockLhs M ρ) j,
        clockPatRaw M 2 (clockRhs M ρ) 0,
        clockPatRaw M 2 (clockRhs M ρ) 1]
      have hbin : Primrec (fun cs : K × K =>
          encodeRawPolyToBinary (clockVarCard M 2) (ws.zip [(1 : K), cs.1, cs.2])) :=
        (primrec_encodeRawPolyToBinary_fixedWords (clockVarCard M 2) ws).comp
          (Primrec.list_cons.comp (Primrec.const (1 : K))
            (Primrec.list_cons.comp (Primrec.fst : Primrec (fun cs : K × K => cs.1))
              (Primrec.list_cons.comp (Primrec.snd : Primrec (fun cs : K × K => cs.2))
                (Primrec.const ([] : List K)))))
      refine (hbin.to_comp.comp (Computable.pair (hw 0) (hw 1))).of_eq fun m => ?_
      dsimp only [clockRuleRaw, ws, List.ofFn_succ, List.ofFn_zero, List.zip_cons_cons,
        List.zip_nil_right, hpk]
      rfl
    exact computable_list_append.comp (Computable.const _) (computable_ofFn _ hneg_w)
  have hdet_iff : ∀ m m' : ℕ,
      (1 - clockedHornerProd (idxWeight m) closeWeight (seq m').2.reverse).det = 0 ↔ m' = m := by
    intro m m'
    let letAlg := ZMod.algebra K p
    let : Algebra (ZMod p) K := letAlg
    rw [horner_fold_det p (seq m).1 _, List.reverse_reverse, neg_eq_zero,
      evalZModList_eq_aeval p]
    constructor
    · intro haeval
      have hdvd : minpoly (ZMod p) (seq m).1 ∣ listToPoly (seq m').2 := minpoly.dvd (ZMod p) _ haeval
      have hmp := (hseq_spec m).2.2.2.2.2
      rw [hmp] at hdvd
      have hassoc := (hseq_spec m).2.2.1.2.2.associated_of_dvd (hseq_spec m').2.2.1.2.2 hdvd
      have hpoly_eq := Polynomial.eq_of_monic_of_associated
        (hseq_spec m).2.2.1.1 (hseq_spec m').2.2.1.1 hassoc
      exact hseq_inj (listToPoly_eq_of_getLast_one (hseq_spec m').2.1 (hseq_spec m).2.1 hpoly_eq.symm)
    · rintro rfl
      exact (hseq_spec m').2.2.2.2.1
  refine ⟨d, red, hred_comp, ?_, ?_⟩
  · intro m
    obtain ⟨e⟩ := clockAllRawPolys_algEquiv M (idxWeight m) (h_idx_inv m) closeWeight h_close_inv
    have hfree_eq : FreeTwoLetterPred K (red m).1 ↔ IsFreeAlgSubalgebra (V m).toWRS.subalgebra :=
      ⟨fun h => IsFreeAlgSubalgebra.of_algEquiv e.symm h,
       fun h => IsFreeAlgSubalgebra.of_algEquiv e h⟩
    rw [hfree_eq, clockedVerifier_isFree_iff M (by omega) (idxWeight m) (h_idx_inv m) closeWeight h_close_inv]
    constructor
    · intro hfree hhalt
      have hdet0 : (1 - clockedHornerProd (idxWeight m) closeWeight (seq m).2.reverse).det = 0 :=
        (hdet_iff m m).mpr rfl
      exact hfree (seq m).2.reverse 0 ((hM _ _).mpr ⟨m, rfl, hhalt⟩) hdet0
    · intro hnhalt w_e n hacc hdet0
      rw [hM w_e n] at hacc
      rcases hacc with ⟨m', rfl, hm'⟩
      have heq := (hdet_iff m m').mp hdet0
      subst heq
      exact hnhalt hm'
  · intro m hhalt hfp
    obtain ⟨e⟩ := clockAllRawPolys_algEquiv M (idxWeight m) (h_idx_inv m) closeWeight h_close_inv
    have hdet0 : (1 - clockedHornerProd (idxWeight m) closeWeight (seq m).2.reverse).det = 0 :=
      (hdet_iff m m).mpr rfl
    have hM_acc : M.Accepts (clockInputWord (seq m).2.reverse 0) :=
      (hM _ _).mpr ⟨m, rfl, hhalt⟩
    exact clockedVerifier_not_fp_of_witness M (by omega) (idxWeight m) (h_idx_inv m)
      closeWeight h_close_inv hM_acc hdet0
      (IsFinitelyPresentedAlg.of_algEquiv e.symm hfp)

theorem undecidable_bounded_deg_algebraic_charP
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (htors : ∀ g : K, g ≠ 0 → ∃ n : ℕ, 0 < n ∧ g ^ n = 1) :
    ∃ d : ℕ, ¬ ComputablePred (FreeBoundedDegPred K d) := by
  obtain ⟨d, redH, hcompH, hiff, _⟩ :=
    undecidable_bounded_deg_algebraic_charP_homog K p htors
  let red : ℕ → BoundedDegInput K d :=
    fun m => ⟨(redH m).1, fun q hq t ht => ((redH m).2 q hq).2 t ht⟩
  have hcomp : Computable red :=
    Computable.subtype_mk (primrecPred_listAll_degLe d)
      ((primrec_homogBoundedDegInput_val d).to_comp.comp hcompH)
  refine ⟨d, fun hpred => ?_⟩
  exact not_computablePred_haltingCode
    (((computablePred_comp hpred hcomp).of_eq hiff).not.of_eq fun _ => not_not)

lemma homog_bounded_deg_of_infinite
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, ∃ red : ℕ → HomogBoundedDegInput K d,
      Computable red ∧
      (∀ m : ℕ, FreeTwoLetterPred K (red m).1 ↔ ¬ HaltingCode m) ∧
      (∀ m : ℕ, HaltingCode m → ¬ IsFinitelyPresentedAlg K (adjoinRawPolyList (red m).1)) := by
  rcases CharP.exists K with ⟨p, hchar⟩
  by_cases hp0 : p = 0
  · subst hp0
    let hcz : CharZero K := CharP.charP_to_charZero K
    let : CharZero K := hcz
    obtain ⟨d, red, hcomp, _, hiff, hfp⟩ := undecidable_bounded_deg_charZero_affine_homog K
    exact ⟨d, red, hcomp, hiff, hfp⟩
  · have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
    let hfp : Fact p.Prime := ⟨hprime⟩
    let : Fact p.Prime := hfp
    by_cases hinf_ord : ∃ g : K, g ≠ 0 ∧ ∀ n : ℕ, 0 < n → g ^ n ≠ 1
    · rcases hinf_ord with ⟨g, hg0, hg_ord⟩
      obtain ⟨d, red, hcomp, _, hiff, hfp⟩ :=
        undecidable_bounded_deg_infinite_order_homog K g hg0 hg_ord
      exact ⟨d, red, hcomp, hiff, hfp⟩
    · push Not at hinf_ord
      exact undecidable_bounded_deg_algebraic_charP_homog K p hinf_ord

theorem undecidable_bounded_deg_of_infinite
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, ¬ ComputablePred (FreeBoundedDegPred K d) := by
  obtain ⟨d, redH, hcompH, hiff, _⟩ := homog_bounded_deg_of_infinite K
  let red : ℕ → BoundedDegInput K d :=
    fun m => ⟨(redH m).1, fun q hq t ht => ((redH m).2 q hq).2 t ht⟩
  have hcomp : Computable red :=
    Computable.subtype_mk (primrecPred_listAll_degLe d)
      ((primrec_homogBoundedDegInput_val d).to_comp.comp hcompH)
  refine ⟨d, fun hpred => ?_⟩
  exact not_computablePred_haltingCode
    (((computablePred_comp hpred hcomp).of_eq hiff).not.of_eq fun _ => not_not)

private def bitsToNat : List Bool → ℕ :=
  List.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0

private lemma bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.foldr_cons, List.length_cons, pow_succ'] at ih ⊢
    cases b <;> dsimp <;> omega

private def bitsToFin (B : ℕ) (hB : 0 < B) (bs : List Bool) : Fin B :=
  ⟨bitsToNat bs % B, Nat.mod_lt _ hB⟩

private lemma primrec_bitsToFin (B : ℕ) (hB : 0 < B) : Primrec (bitsToFin B hB) := by
  have hfold : Primrec bitsToNat := by
    have hadd : Primrec (fun q : Bool × ℕ => (if q.1 = true then 1 else 0) + 2 * q.2) :=
      Primrec.nat_add.comp
        ((Primrec.cond Primrec.fst (Primrec.const 1) (Primrec.const 0)).of_eq fun q => by
          cases q.1 <;> rfl)
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    exact Primrec.list_foldr (Primrec.id : Primrec (fun bs : List Bool => bs))
      (Primrec.const 0)
      (show Primrec₂ (fun (_ : List Bool) (q : Bool × ℕ) => (if q.1 = true then 1 else 0) + 2 * q.2) from
        hadd.comp Primrec.snd)
  have hdec : Primrec (fun n : ℕ => (Encodable.decode (α := Fin B) n).getD ⟨0, hB⟩) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const (⟨0, hB⟩ : Fin B))
  exact (hdec.comp (Primrec.nat_mod.comp hfold (Primrec.const B))).of_eq fun bs => by
    have hm : bitsToNat bs % B < B := Nat.mod_lt _ hB
    change (Encodable.decode (α := Fin B) (Encodable.encode (⟨bitsToNat bs % B, hm⟩ : Fin B))).getD ⟨0, hB⟩ = _
    rw [Encodable.encodek, Option.getD_some]
    rfl

private lemma primrec_listAllBool : Primrec (fun l : List Bool => l.all id) := by
  have hf := Primrec.list_foldl (Primrec.id : Primrec (fun l : List Bool => l))
    (Primrec.const true)
    (show Primrec₂ (fun (_ : List Bool) (sb : Bool × Bool) => sb.1 && sb.2) from
      Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact hf.of_eq fun l => by
    clear hf
    have : ∀ (s : Bool) (xs : List Bool), xs.foldl (· && ·) s = (s && xs.all id) := by
      intro s xs
      induction xs generalizing s with
      | nil => simp
      | cons x xs ih => simp [List.foldl_cons, ih, Bool.and_assoc]
    simpa using this true l

private lemma bitsToNat_inj : ∀ {b₁ b₂ : List Bool},
    b₁.length = b₂.length → bitsToNat b₁ = bitsToNat b₂ → b₁ = b₂
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hval => by
    simp only [List.length_cons] at hlen
    have hlen_eq : xs.length = ys.length := by omega
    simp only [bitsToNat, List.foldr_cons] at hval
    have hxy : x = y := by cases x <;> cases y <;> simp at hval ⊢ <;> omega
    subst hxy
    have htail : bitsToNat xs = bitsToNat ys := by
      dsimp only [bitsToNat]
      cases x <;> simp at hval <;> omega
    exact congrArg (x :: ·) (bitsToNat_inj hlen_eq htail)

private lemma decidable_bounded_deg_of_words
    (K : Type) [Field K] [Fintype K] [DecidableEq K] [Primcodable K] [EffectiveField K]
    (d : ℕ) (words : List (List (Fin 2))) (hnodup : words.Nodup)
    (hmem : ∀ w : List (Fin 2), w.length ≤ d → w ∈ words)
    (N : ℕ) (eV : (Fin words.length → K) ≃ Fin N) :
    ComputablePred (FreeBoundedDegPred K d) := by
  let M := words.length
  let polyVec : RawPoly (Fin 2) K → (Fin M → K) := fun p i =>
    (p.foldl (fun acc t => if t.1 = words[i] then acc + t.2 else acc) 0)
  let V := Fin M → K
  let sigBools : BoundedDegInput K d → List Bool := fun Y =>
    List.ofFn fun k : Fin N =>
      Y.1.any fun p => (List.finRange M).all fun i => decide (polyVec p i = (eV.symm k) i)
  let hpow_pos : 0 < 2 ^ N := by positivity
  let sig : BoundedDegInput K d → Fin (2 ^ N) := fun Y => bitsToFin (2 ^ N) hpow_pos (sigBools Y)
  have hpolyVec_eval : ∀ (p : RawPoly (Fin 2) K), (∀ t ∈ p, t.1.length ≤ d) →
      evalRawPoly p = ∑ i : Fin M, (polyVec p i) • (words[i].map (FreeAlgebra.ι K)).prod := by
    intro p hp
    have hfold : ∀ (l : RawPoly (Fin 2) K), (∀ t ∈ l, t.1.length ≤ d) →
        ∀ (init : Fin M → K),
        (∑ i : Fin M,
          (l.foldl (fun acc t => if t.1 = words[i] then acc + t.2 else acc) (init i)) •
            (words[i].map (FreeAlgebra.ι K)).prod) =
        (∑ i : Fin M, (init i) • (words[i].map (FreeAlgebra.ι K)).prod) + evalRawPoly l := by
      intro l hl
      induction l with
      | nil =>
        intro init
        simp [evalRawPoly]
      | cons t ts ih =>
        intro init
        have ht_mem : t.1 ∈ words := hmem t.1 (hl t (List.mem_cons_self))
        obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.mem_iff_getElem.mp ht_mem
        have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          (fun i => if t.1 = words[i] then init i + t.2 else init i)
        simp only [List.foldl_cons, evalRawPoly, evalWord, List.map_cons, List.sum_cons] at ih' ⊢
        rw [ih']
        have hsum_init :
            (∑ i : Fin M, (if t.1 = words[i] then init i + t.2 else init i) •
              (words[i].map (FreeAlgebra.ι K)).prod) =
            (∑ i : Fin M, (init i) • (words[i].map (FreeAlgebra.ι K)).prod) +
              t.2 • (t.1.map (FreeAlgebra.ι K)).prod := by
          have hinj : ∀ i : Fin M, (t.1 = words[i]) ↔ i = ⟨i₀, hi₀⟩ := by
            intro i
            constructor
            · intro heq
              ext
              have := hnodup.getElem_inj_iff.mp (hi₀_eq.trans heq)
              exact this.symm
            · rintro rfl
              exact hi₀_eq.symm
          calc (∑ i : Fin M, (if t.1 = words[i] then init i + t.2 else init i) •
                  (words[i].map (FreeAlgebra.ι K)).prod)
              = ∑ i : Fin M, ((init i) • (words[i].map (FreeAlgebra.ι K)).prod +
                  (if i = ⟨i₀, hi₀⟩ then t.2 • (words[i].map (FreeAlgebra.ι K)).prod else 0)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hti : i = ⟨i₀, hi₀⟩
                · simp [hinj i |>.mpr hti, hti, add_smul]
                · have hne : t.1 ≠ words[i] := mt (hinj i).mp hti
                  simp only [Fin.getElem_fin] at hne ⊢
                  simp [hti, hne]
            _ = (∑ i : Fin M, (init i) • (words[i].map (FreeAlgebra.ι K)).prod) +
                  t.2 • (t.1.map (FreeAlgebra.ι K)).prod := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
                congr 1
                simp only [Fin.getElem_fin, hi₀_eq]
        rw [hsum_init, add_assoc]
    simpa [polyVec] using (hfold p hp (fun _ => 0)).symm
  have hbits_inj : ∀ {b₁ b₂ : List Bool}, b₁.length = N → b₂.length = N →
      bitsToFin (2 ^ N) hpow_pos b₁ = bitsToFin (2 ^ N) hpow_pos b₂ → b₁ = b₂ := by
    intro b₁ b₂ h1 h2 heq
    have hval := congrArg Fin.val heq
    dsimp only [bitsToFin] at hval
    rw [Nat.mod_eq_of_lt (h1 ▸ bitsToNat_lt b₁), Nat.mod_eq_of_lt (h2 ▸ bitsToNat_lt b₂)] at hval
    exact bitsToNat_inj (h1.trans h2.symm) hval
  have hsig_iff : ∀ Y₁ Y₂ : BoundedDegInput K d, sig Y₁ = sig Y₂ →
      (FreeBoundedDegPred K d Y₁ ↔ FreeBoundedDegPred K d Y₂) := by
    intro Y₁ Y₂ heq
    have hb_eq : sigBools Y₁ = sigBools Y₂ :=
      hbits_inj List.length_ofFn List.length_ofFn heq
    have hvec_iff : ∀ v : V, (∃ p ∈ Y₁.1, polyVec p = v) ↔ (∃ p ∈ Y₂.1, polyVec p = v) := by
      intro v
      have hk := congrArg (fun l => l[(eV v).1]?) hb_eq
      simp only [sigBools, List.getElem?_ofFn, (eV v).isLt, ↓reduceDIte, Option.some.injEq,
        Fin.eta, Equiv.symm_apply_apply] at hk
      rw [Bool.eq_iff_iff] at hk
      simp only [List.any_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
        true_implies] at hk
      simp only [funext_iff]
      exact hk
    have hadj : adjoinRawPolyList Y₁.1 = adjoinRawPolyList Y₂.1 := by
      dsimp only [adjoinRawPolyList]
      have hset : (evalRawPoly '' {p | p ∈ Y₁.1}) = (evalRawPoly '' {p | p ∈ Y₂.1}) := by
        ext z
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨q, hq, hq_eq⟩ := (hvec_iff (polyVec p)).mp ⟨p, hp, rfl⟩
          refine ⟨q, hq, ?_⟩
          rw [hpolyVec_eval p (Y₁.2 p hp), hpolyVec_eval q (Y₂.2 q hq), hq_eq]
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨p, hp, hp_eq⟩ := (hvec_iff (polyVec q)).mpr ⟨q, hq, rfl⟩
          refine ⟨p, hp, ?_⟩
          rw [hpolyVec_eval q (Y₂.2 q hq), hpolyVec_eval p (Y₁.2 p hp), hp_eq]
      rw [hset]
    simp only [FreeBoundedDegPred, hadj]
  have hpolyVec_comp : ∀ i : Fin M, Computable (fun p : RawPoly (Fin 2) K => polyVec p i) := by
    intro i
    have hstep : Computable (fun q : RawPoly (Fin 2) K × K × (List (Fin 2) × K) =>
        if q.2.2.1 = words[i] then q.2.1 + q.2.2.2 else q.2.1) := by
      have hc : Computable (fun q : RawPoly (Fin 2) K × K × (List (Fin 2) × K) =>
          decide (q.2.2.1 = words[i])) :=
        (primrecPred_decide Primrec.eq).to_comp.comp
          (Computable.pair (Primrec.fst.to_comp.comp (Computable.snd.comp Computable.snd))
            (Computable.const words[i]))
      have hadd := EffectiveField.computable_add.comp
        (Computable.fst.comp (Computable.snd : Computable (fun q : RawPoly (Fin 2) K × K × (List (Fin 2) × K) => q.2)))
        (Primrec.snd.to_comp.comp (Computable.snd.comp
          (Computable.snd : Computable (fun q : RawPoly (Fin 2) K × K × (List (Fin 2) × K) => q.2))))
      exact (Computable.cond hc hadd
        (Computable.fst.comp (Computable.snd : Computable (fun q : RawPoly (Fin 2) K × K × (List (Fin 2) × K) => q.2)))).of_eq fun q => by
        by_cases h : q.2.2.1 = words[i] <;> simp [h]
    exact computable_list_foldl _ Computable.id (Computable.const (0 : K)) hstep
  have hsig_comp : Computable sig := by
    have hbools : Computable sigBools := by
      refine computable_ofFn _ fun k => ?_
      have hany_p : Computable (fun q : BoundedDegInput K d × RawPoly (Fin 2) K =>
          (List.finRange M).all fun i => decide (polyVec q.2 i = (eV.symm k) i)) := by
        have hcomp_list : Computable (fun q : BoundedDegInput K d × RawPoly (Fin 2) K =>
            List.ofFn fun i : Fin M => decide (polyVec q.2 i = (eV.symm k) i)) := by
          refine computable_ofFn _ fun i => ?_
          exact (computablePred_decide (EffectiveField.computable_eq K)).comp
            (Computable.pair ((hpolyVec_comp i).comp Computable.snd) (Computable.const ((eV.symm k) i)))
        refine (primrec_listAllBool.to_comp.comp hcomp_list).of_eq fun q => ?_
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true, List.mem_ofFn, List.mem_finRange, id_eq, true_implies,
          forall_exists_index, forall_apply_eq_imp_iff]
      exact computable_list_any ((primrec_boundedDegInput_val d).to_comp) hany_p
    exact (primrec_bitsToFin (2 ^ N) hpow_pos).to_comp.comp hbools
  let PredFin : Fin (2 ^ N) → Prop :=
    fun b => ∃ Y : BoundedDegInput K d, sig Y = b ∧ FreeBoundedDegPred K d Y
  have hPredFin : ComputablePred PredFin :=
    let dec := Classical.decPred PredFin
    ⟨dec, computable_of_fintype (fun b => @decide (PredFin b) (dec b))⟩
  refine (computablePred_comp hPredFin hsig_comp).of_eq fun Y => ?_
  constructor
  · rintro ⟨Y', hsig', hfree'⟩
    exact (hsig_iff Y Y' hsig'.symm).mpr hfree'
  · exact fun h => ⟨Y, rfl, h⟩

theorem decidable_bounded_deg_of_fintype
    (K : Type) [Field K] [Fintype K] [DecidableEq K] [Primcodable K] (d : ℕ) :
    ComputablePred (FreeBoundedDegPred K d) := by
  let : EffectiveField K := instEffectiveFieldFintype K
  let wordsOfLen : ℕ → List (List (Fin 2)) :=
    Nat.rec [[]] (fun _ acc => acc.map (0 :: ·) ++ acc.map (1 :: ·))
  let allWords : List (List (Fin 2)) := ((List.range (d + 1)).flatMap wordsOfLen).dedup
  have hall_nodup : allWords.Nodup := List.nodup_dedup _
  have hmem_allWords : ∀ w : List (Fin 2), w.length ≤ d → w ∈ allWords := by
    have hlen : ∀ n (w : List (Fin 2)), w.length = n → w ∈ wordsOfLen n := by
      intro n
      induction n with
      | zero => intro w hw; rw [List.length_eq_zero_iff.mp hw]; simp [wordsOfLen]
      | succ n ih =>
        intro w hw
        cases w with
        | nil => simp at hw
        | cons b ws =>
          have hws : ws ∈ wordsOfLen n := ih ws (by simpa using hw)
          fin_cases b <;> simp [wordsOfLen, hws]
    intro w hw
    rw [List.mem_dedup]
    simp only [List.mem_flatMap, List.mem_range]
    exact ⟨w.length, Nat.lt_succ_of_le hw, hlen w.length w rfl⟩
  exact decidable_bounded_deg_of_words K d allWords hall_nodup hmem_allWords
    (Fintype.card (Fin allWords.length → K)) (Fintype.equivFin _)

end AlgebraicCharPAndGeneralInfinite

/-! ### 6. Uniform Finite Extensions and Non-FP Separation (§6) -/

section UniformFinExtAndFP

lemma rawPoly_mapCoeff_encodeRawPolyToBinary {C₁ C₂ : Type*} (f : C₁ → C₂) (n : ℕ)
    (p : RawPoly ℕ C₁) :
    RawPoly.mapCoeff f (encodeRawPolyToBinary n p) =
      encodeRawPolyToBinary n (RawPoly.mapCoeff f p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨w, c⟩
    cases hw : encodeWordToBinary n w with
    | none =>
      simp only [RawPoly.mapCoeff, List.map_cons, encodeRawPolyToBinary_cons, hw]
      exact ih
    | some w' =>
      have htail : RawPoly.mapCoeff f (encodeRawPolyToBinary n ts) =
          encodeRawPolyToBinary n (RawPoly.mapCoeff f ts) := ih
      simp only [RawPoly.mapCoeff, List.map_cons, encodeRawPolyToBinary_cons, hw] at htail ⊢
      exact congrArg ((w', f c) :: ·) htail

lemma uniform_finExt_core (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, ∃ red : ℕ → HomogBoundedFinExtInput p d,
      Computable red ∧
      (∀ m : ℕ, (red m).1.1 = monicIrredSeq p m) ∧
      (∀ m : ℕ, FreeFinExtBoundedDegPred p d ⟨(red m).1, fun g hg t ht => ((red m).2 g hg).2 t ht⟩ ↔
        ¬ HaltingCode m) ∧
      (∀ m : ℕ, HaltingCode m → ∀ (h_val : ValidFinExtPoly (red m).1.1),
        letI : Fact (Irreducible (listToPoly (red m).1.1)) := ⟨h_val.2.2⟩
        ¬ IsFinitelyPresentedAlg (AdjoinRoot (listToPoly (red m).1.1))
          (adjoinFinExt (listToPoly (red m).1.1) (red m).1.2)) := by
  let R_fin : List (ZMod p) → Prop :=
    fun w_e => ∃ m : ℕ, w_e = (monicIrredSeq p m).reverse ∧ HaltingCode m
  have hRE : REPred R_fin :=
    rePred_image_of_inj
      (Primrec.list_reverse.to_comp.comp (computable_monicIrredSeq p))
      (fun m₁ m₂ heq => (monicIrredSeq_spec p).2 (List.reverse_injective heq))
      rePred_haltingCode
  obtain ⟨M, hM⟩ := rePred_to_clockedTM R_fin hRE
  let d := 2 * clockVarCard M 2
  let negWList : ClockRuleIdx M → Fin 2 → Fin 2 → List (ZMod p)
    | Sum.inl ⟨(q, a), _⟩, i, j =>
      match q, a with
      | .valIndex _, .cell cell =>
        match cell.label with
        | .indexDigit c =>
          match i.1, j.1 with
          | 0, 0 => [0, -1]
          | 0, 1 => [-c]
          | 1, 0 => []
          | _, _ => [-1]
        | _ => if i = j then [-1] else []
      | .resetRewind, .L =>
        if i.1 = 0 ∧ j.1 = 1 then [] else [-1]
      | _, _ => if i = j then [-1] else []
    | Sum.inr _, i, j => if i = j then [-1] else []
  let fixedGens : RawPolyList (Fin 2) (List (ZMod p)) :=
    clockAllRawPolys M 2 ([1] : List (ZMod p)) negWList
  let red : ℕ → HomogBoundedFinExtInput p d := fun m =>
    ⟨(monicIrredSeq p m, fixedGens), fun g hg => clockAllRawPolys_homog M 2 [1] negWList g hg⟩
  have hred_comp : Computable red :=
    Computable.subtype_mk
      ((primrecPred_listAll_homogDegLe d).comp
        (Primrec.snd : Primrec (fun x : List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p)) => x.2)))
      (Computable.pair (computable_monicIrredSeq p) (Computable.const fixedGens))
  have hbridge : ∀ m : ℕ,
      let cs := monicIrredSeq p m
      let q := listToPoly cs
      let F := AdjoinRoot q
      letI : Fact (Irreducible q) := ⟨((monicIrredSeq_spec p).1 m).2.1.2.2⟩
      let idxW : ZMod p → Matrix (Fin 2) (Fin 2) F :=
        fun c => !![AdjoinRoot.root q, (c.val : F); 0, 1]
      have h_idx_inv : ∀ c, IsUnit (idxW c).det := by
        intro c
        have hτ0 : AdjoinRoot.root q ≠ 0 := by
          intro h0
          have hev : Polynomial.aeval (AdjoinRoot.root q) (Polynomial.X : Polynomial (ZMod p)) = 0 := by
            simp [h0]
          rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hev
          have hirr := ((monicIrredSeq_spec p).1 m).2.1.2.2
          have hassoc := hirr.associated_of_dvd Polynomial.irreducible_X hev
          have hmonX : (Polynomial.X : Polynomial (ZMod p)).Monic := Polynomial.monic_X
          exact ((monicIrredSeq_spec p).1 m).2.2
            (Polynomial.eq_of_monic_of_associated ((monicIrredSeq_spec p).1 m).2.1.1 hmonX hassoc)
        rw [Matrix.det_fin_two]
        simp only [idxW, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
        exact isUnit_iff_ne_zero.mpr hτ0
      let closeW : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
      have h_close_inv : IsUnit closeW.det := by simp [closeW, Matrix.det_fin_two]
      let V := clockedVerifier M idxW h_idx_inv closeW h_close_inv
      Nonempty (↥V.toWRS.subalgebra ≃ₐ[F] ↥(adjoinFinExt q fixedGens)) := by
    intro m
    dsimp only
    let cs := monicIrredSeq p m
    let q := listToPoly cs
    let F := AdjoinRoot q
    have : Fact (Irreducible q) := ⟨((monicIrredSeq_spec p).1 m).2.1.2.2⟩
    let idxW : ZMod p → Matrix (Fin 2) (Fin 2) F :=
      fun c => !![AdjoinRoot.root q, (c.val : F); 0, 1]
    have h_idx_inv : ∀ c, IsUnit (idxW c).det := by
      intro c
      have hτ0 : AdjoinRoot.root q ≠ 0 := by
        intro h0
        have hev : Polynomial.aeval (AdjoinRoot.root q) (Polynomial.X : Polynomial (ZMod p)) = 0 := by
          simp [h0]
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hev
        have hirr := ((monicIrredSeq_spec p).1 m).2.1.2.2
        have hassoc := hirr.associated_of_dvd Polynomial.irreducible_X hev
        exact ((monicIrredSeq_spec p).1 m).2.2
          (Polynomial.eq_of_monic_of_associated ((monicIrredSeq_spec p).1 m).2.1.1 Polynomial.monic_X hassoc)
      rw [Matrix.det_fin_two]
      simp only [idxW, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
      exact isUnit_iff_ne_zero.mpr hτ0
    let closeW : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
    have h_close_inv : IsUnit closeW.det := by simp [closeW, Matrix.det_fin_two]
    let V := clockedVerifier M idxW h_idx_inv closeW h_close_inv
    obtain ⟨e⟩ := clockAllRawPolys_algEquiv M idxW h_idx_inv closeW h_close_inv
    let mapC : List (ZMod p) → F := fun cs' => AdjoinRoot.mk q (listToPoly cs')
    have hmap_negW : ∀ ρ i j,
        mapC (negWList ρ i j) = - (clockWeightRaw M idxW closeW ρ i j) := by
      intro ρ i j
      have hc_eq : ∀ c : ZMod p, mapC [-c] = - (c.val : F) := by
        intro c
        simp only [mapC, listToPoly, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, map_neg,
          AdjoinRoot.mk_C]
        congr 1
        have hval : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
        nth_rw 1 [← hval]
        rw [map_natCast]
      have h1_eq : mapC [-1] = - (1 : F) := by
        simp [mapC, listToPoly]
      have h0_eq : mapC [] = (0 : F) := by
        simp [mapC, listToPoly]
      have hτ_eq : mapC [0, -1] = - AdjoinRoot.root q := by
        simp [mapC, listToPoly, AdjoinRoot.mk_X]
      have h1_mat : mapC (if i = j then [-1] else []) = - ((1 : Matrix (Fin 2) (Fin 2) F) i j) := by
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply, h1_eq, h0_eq]
      cases ρ with
      | inl p' =>
        rcases p' with ⟨⟨st, a⟩, hp'⟩
        cases st with
        | valIndex isFirst =>
          cases a with
          | L | R =>
            simp only [negWList, clockWeightRaw, clockedWeight]
            exact h1_mat
          | cell cell =>
            cases hlab : cell.label with
            | indexDigit c =>
              have hZ1 : (ZMod.cast (1 : ZMod p) : F) = 1 := by
                rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]
              fin_cases i <;> fin_cases j <;>
                simp [negWList, clockWeightRaw, clockedWeight, hlab, idxW, hτ_eq, hc_eq, h0_eq, hZ1]
            | sepHash | tally1 | bang | pad =>
              simp only [negWList, clockWeightRaw, clockedWeight, hlab]
              exact h1_mat
        | resetRewind =>
          cases a with
          | L =>
            fin_cases i <;> fin_cases j <;>
              simp [negWList, clockWeightRaw, clockedWeight, closeW, h1_eq, h0_eq]
          | R | cell _ =>
            simp only [negWList, clockWeightRaw, clockedWeight]
            exact h1_mat
        | start | valTally | valPad | valRewind | clockSeek _ | clockRewind _ | headSeek _ _
          | placeHeadRight _ | placeHeadLeft _ | simRewind _ | resetScan _ =>
          simp only [negWList, clockWeightRaw, clockedWeight]
          exact h1_mat
      | inr _ =>
        simp only [negWList, clockWeightRaw]
        exact h1_mat
    have hgens_eq : fixedGens.map (RawPoly.mapCoeff mapC) =
        clockAllRawPolys M 2 (1 : F) (fun ρ i j => - (clockWeightRaw M idxW closeW ρ i j)) := by
      change fixedGens.map (RawPoly.mapCoeff mapC) =
        clockAllRawPolys M 2 (1 : F) (fun ρ i j => matNegEntry (clockWeightRaw M idxW closeW ρ) i j)
      dsimp only [fixedGens, clockAllRawPolys]
      rw [List.map_append, List.map_ofFn, List.map_ofFn]
      congr 1
      · refine congrArg List.ofFn (funext fun k => ?_)
        dsimp only [Function.comp_def, clockTapeRaw]
        rw [rawPoly_mapCoeff_encodeRawPolyToBinary]
        congr 1
        simp [RawPoly.mapCoeff, mapC, listToPoly]
      · refine congrArg List.ofFn (funext fun k => ?_)
        dsimp only [Function.comp_def, clockRuleRaw]
        rw [rawPoly_mapCoeff_encodeRawPolyToBinary]
        congr 1
        simp only [RawPoly.mapCoeff, List.map_cons, List.map_ofFn]
        congr 1
        · simp [mapC, listToPoly]
        · refine congrArg List.ofFn (funext fun i => ?_)
          simp [matNegEntry, hmap_negW]
    have hadj_eq : adjoinFinExt q fixedGens =
        adjoinRawPolyList (clockAllRawPolys M 2 (1 : F)
          (fun ρ i j => - (clockWeightRaw M idxW closeW ρ i j))) := by
      dsimp only [adjoinFinExt, adjoinRawPolyList]
      rw [← hgens_eq]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      dsimp only [mapC]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    exact ⟨e.trans (Subalgebra.equivOfEq _ _ hadj_eq.symm)⟩
  have hdet_iff : ∀ m m' : ℕ,
      let cs := monicIrredSeq p m
      let q := listToPoly cs
      let F := AdjoinRoot q
      letI : Fact (Irreducible q) := ⟨((monicIrredSeq_spec p).1 m).2.1.2.2⟩
      let idxW : ZMod p → Matrix (Fin 2) (Fin 2) F :=
        fun c => !![AdjoinRoot.root q, (c.val : F); 0, 1]
      let closeW : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
      (1 - clockedHornerProd idxW closeW (monicIrredSeq p m').reverse).det = 0 ↔ m' = m := by
    intro m m'
    dsimp only
    let cs := monicIrredSeq p m
    let q := listToPoly cs
    let F := AdjoinRoot q
    have : Fact (Irreducible q) := ⟨((monicIrredSeq_spec p).1 m).2.1.2.2⟩
    let idxW : ZMod p → Matrix (Fin 2) (Fin 2) F :=
      fun c => !![AdjoinRoot.root q, (c.val : F); 0, 1]
    let closeW : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
    have hτ_char : CharP F p :=
      charP_of_injective_ringHom (algebraMap (ZMod p) F).injective p
    have hAlg_eq : (ZMod.algebra F p : Algebra (ZMod p) F) = AdjoinRoot.instAlgebra q :=
      Algebra.algebra_ext _ _ fun c => by
        rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast]
    rw [horner_fold_det p (AdjoinRoot.root q) _, List.reverse_reverse, neg_eq_zero,
      evalZModList_eq_aeval p, hAlg_eq]
    have haeval : Polynomial.aeval (AdjoinRoot.root q) (listToPoly (monicIrredSeq p m')) = 0 ↔
        q ∣ listToPoly (monicIrredSeq p m') := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    rw [haeval]
    constructor
    · intro hdvd
      have hassoc := ((monicIrredSeq_spec p).1 m).2.1.2.2.associated_of_dvd
        ((monicIrredSeq_spec p).1 m').2.1.2.2 hdvd
      have hpoly_eq := Polynomial.eq_of_monic_of_associated
        ((monicIrredSeq_spec p).1 m).2.1.1 ((monicIrredSeq_spec p).1 m').2.1.1 hassoc
      exact monicIrredSeq_poly_injective p hpoly_eq.symm
    · rintro rfl
      exact dvd_refl _
  refine ⟨d, red, hred_comp, fun m => rfl, fun m => ?_, fun m hhalt _ => ?_⟩
  · let cs := monicIrredSeq p m
    let q := listToPoly cs
    let F := AdjoinRoot q
    have : Fact (Irreducible q) := ⟨((monicIrredSeq_spec p).1 m).2.1.2.2⟩
    let idxW : ZMod p → Matrix (Fin 2) (Fin 2) F :=
      fun c => !![AdjoinRoot.root q, (c.val : F); 0, 1]
    have h_idx_inv : ∀ c, IsUnit (idxW c).det := by
      intro c
      have hτ0 : AdjoinRoot.root q ≠ 0 := by
        intro h0
        have hev : Polynomial.aeval (AdjoinRoot.root q) (Polynomial.X : Polynomial (ZMod p)) = 0 := by
          simp [h0]
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hev
        have hassoc := ((monicIrredSeq_spec p).1 m).2.1.2.2.associated_of_dvd
          Polynomial.irreducible_X hev
        exact ((monicIrredSeq_spec p).1 m).2.2
          (Polynomial.eq_of_monic_of_associated
            ((monicIrredSeq_spec p).1 m).2.1.1 Polynomial.monic_X hassoc)
      rw [Matrix.det_fin_two]
      simp only [idxW, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
      exact isUnit_iff_ne_zero.mpr hτ0
    let closeW : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
    have h_close_inv : IsUnit closeW.det := by simp [closeW, Matrix.det_fin_two]
    let V := clockedVerifier M idxW h_idx_inv closeW h_close_inv
    obtain ⟨e⟩ := hbridge m
    have hval_poly : ValidFinExtPoly cs := ((monicIrredSeq_spec p).1 m).2.1
    have hfin_eq : IsFreeFinAlgSubalgebra (adjoinFinExt q fixedGens) ↔
        IsFreeAlgSubalgebra (V.toWRS.subalgebra) := by
      have hS_fin : ((fun g => evalRawPoly (RawPoly.mapCoeff
          (fun cs' => (AdjoinRoot.mk q) (listToPoly cs')) g)) '' {g | g ∈ fixedGens}).Finite :=
        Set.Finite.image _ (List.finite_toSet fixedGens)
      rw [adjoinFinExt, isFreeFinAlgSubalgebra_iff_isFreeAlg_adjoin_finite hS_fin]
      exact ⟨fun h => IsFreeAlgSubalgebra.of_algEquiv e.symm h,
        fun h => IsFreeAlgSubalgebra.of_algEquiv e h⟩
    dsimp only [FreeFinExtBoundedDegPred, red]
    rw [and_iff_right hval_poly, hfin_eq,
      clockedVerifier_isFree_iff M (by omega) idxW h_idx_inv closeW h_close_inv]
    constructor
    · intro hfree hhalt
      have hdet0 : (1 - clockedHornerProd idxW closeW (monicIrredSeq p m).reverse).det = 0 :=
        (hdet_iff m m).mpr rfl
      exact hfree (monicIrredSeq p m).reverse 0 ((hM _ _).mpr ⟨m, rfl, hhalt⟩) hdet0
    · intro hnhalt w_e n hacc hdet0
      rw [hM w_e n] at hacc
      rcases hacc with ⟨m', rfl, hm'⟩
      have heq := (hdet_iff m m').mp hdet0
      subst heq
      exact hnhalt hm'
  · intro hfp
    let cs := monicIrredSeq p m
    let q := listToPoly cs
    let F := AdjoinRoot q
    have : Fact (Irreducible q) := ⟨((monicIrredSeq_spec p).1 m).2.1.2.2⟩
    let idxW : ZMod p → Matrix (Fin 2) (Fin 2) F :=
      fun c => !![AdjoinRoot.root q, (c.val : F); 0, 1]
    have h_idx_inv : ∀ c, IsUnit (idxW c).det := by
      intro c
      have hτ0 : AdjoinRoot.root q ≠ 0 := by
        intro h0
        have hev : Polynomial.aeval (AdjoinRoot.root q) (Polynomial.X : Polynomial (ZMod p)) = 0 := by
          simp [h0]
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hev
        have hassoc := ((monicIrredSeq_spec p).1 m).2.1.2.2.associated_of_dvd
          Polynomial.irreducible_X hev
        exact ((monicIrredSeq_spec p).1 m).2.2
          (Polynomial.eq_of_monic_of_associated
            ((monicIrredSeq_spec p).1 m).2.1.1 Polynomial.monic_X hassoc)
      rw [Matrix.det_fin_two]
      simp only [idxW, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
      exact isUnit_iff_ne_zero.mpr hτ0
    let closeW : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
    have h_close_inv : IsUnit closeW.det := by simp [closeW, Matrix.det_fin_two]
    obtain ⟨e⟩ := hbridge m
    have hdet0 : (1 - clockedHornerProd idxW closeW (monicIrredSeq p m).reverse).det = 0 :=
      (hdet_iff m m).mpr rfl
    have hM_acc : M.Accepts (clockInputWord (monicIrredSeq p m).reverse 0) :=
      (hM _ _).mpr ⟨m, rfl, hhalt⟩
    exact clockedVerifier_not_fp_of_witness M (by omega) idxW h_idx_inv closeW h_close_inv
      hM_acc hdet0 (IsFinitelyPresentedAlg.of_algEquiv e.symm hfp)

theorem undecidable_uniform_finExt_bounded_deg (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, ¬ ComputablePred (FreeFinExtBoundedDegPred p d) := by
  obtain ⟨d, redH, hcompH, _, hiff, _⟩ := uniform_finExt_core p
  let red : ℕ → BoundedFinExtInput p d :=
    fun m => ⟨(redH m).1, fun g hg t ht => ((redH m).2 g hg).2 t ht⟩
  have hcomp : Computable red :=
    Computable.subtype_mk
      ((primrecPred_listAll_degLe d).comp
        (Primrec.snd : Primrec (fun x : List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p)) => x.2)))
      ((primrec_homogBoundedFinExtInput_val p d).to_comp.comp hcompH)
  refine ⟨d, fun hpred => ?_⟩
  exact not_computablePred_haltingCode
    (((computablePred_comp hpred hcomp).of_eq hiff).not.of_eq fun _ => not_not)

theorem bounded_deg_nonfree_not_fp
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, ∃ red : ℕ → BoundedDegInput K d, Computable red ∧
      ¬ ComputablePred (fun m => FreeBoundedDegPred K d (red m)) ∧
      ∀ m : ℕ, FreeBoundedDegPred K d (red m) ↔
        IsFinitelyPresentedAlg K (adjoinRawPolyList (red m).1) := by
  obtain ⟨d, redH, hcompH, hiff, hnfp⟩ := homog_bounded_deg_of_infinite K
  let red : ℕ → BoundedDegInput K d :=
    fun m => ⟨(redH m).1, fun q hq t ht => ((redH m).2 q hq).2 t ht⟩
  have hcomp : Computable red :=
    Computable.subtype_mk (primrecPred_listAll_degLe d)
      ((primrec_homogBoundedDegInput_val d).to_comp.comp hcompH)
  refine ⟨d, red, hcomp, fun hpred => ?_, fun m => ?_⟩
  · exact not_computablePred_haltingCode ((hpred.of_eq hiff).not.of_eq fun _ => not_not)
  · constructor
    · intro hfree
      have hS_fin : (evalRawPoly '' {g | g ∈ (red m).1}).Finite :=
        Set.Finite.image _ (List.finite_toSet _)
      have hfin := (isFreeFinAlgSubalgebra_iff_isFreeAlg_adjoin_finite hS_fin).mpr hfree
      exact isFinitelyPresentedAlg_of_isFreeFin hfin
    · intro hfp
      by_contra hnf
      have hhalt : HaltingCode m := by
        by_contra hnh
        exact hnf ((hiff m).mpr hnh)
      exact hnfp m hhalt hfp

theorem uniform_finExt_nonfree_not_fp (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, ∃ red : ℕ → BoundedFinExtInput p d, Computable red ∧
      ¬ ComputablePred (fun m => FreeFinExtBoundedDegPred p d (red m)) ∧
      ∀ m : ℕ, ∃ h : ValidFinExtPoly (red m).1.1,
        letI : Fact (Irreducible (listToPoly (red m).1.1)) := ⟨h.2.2⟩
        IsFreeFinAlgSubalgebra (adjoinFinExt (listToPoly (red m).1.1) (red m).1.2) ↔
          IsFinitelyPresentedAlg (AdjoinRoot (listToPoly (red m).1.1))
            (adjoinFinExt (listToPoly (red m).1.1) (red m).1.2) := by
  obtain ⟨d, redH, hcompH, hseq, hiff, hnfp⟩ := uniform_finExt_core p
  let red : ℕ → BoundedFinExtInput p d :=
    fun m => ⟨(redH m).1, fun g hg t ht => ((redH m).2 g hg).2 t ht⟩
  have hcomp : Computable red :=
    Computable.subtype_mk
      ((primrecPred_listAll_degLe d).comp
        (Primrec.snd : Primrec (fun x : List (ZMod p) × RawPolyList (Fin 2) (List (ZMod p)) => x.2)))
      ((primrec_homogBoundedFinExtInput_val p d).to_comp.comp hcompH)
  refine ⟨d, red, hcomp, fun hpred => ?_, fun m => ?_⟩
  · exact not_computablePred_haltingCode ((hpred.of_eq hiff).not.of_eq fun _ => not_not)
  · have hval : ValidFinExtPoly (red m).1.1 := by
      change ValidFinExtPoly (redH m).1.1
      rw [hseq m]
      exact ((monicIrredSeq_spec p).1 m).2.1
    refine ⟨hval, ?_⟩
    have : Fact (Irreducible (listToPoly (red m).1.1)) := ⟨hval.2.2⟩
    constructor
    · intro hfree
      exact isFinitelyPresentedAlg_of_isFreeFin hfree
    · intro hfp
      by_contra hnf
      have hfree_pred : ¬ FreeFinExtBoundedDegPred p d (red m) :=
        fun h => hnf h.2
      have hhalt : HaltingCode m := by
        by_contra hnh
        exact hfree_pred ((hiff m).mpr hnh)
      exact hnfp m hhalt hval hfp

end UniformFinExtAndFP

/-! ### 7. $\Pi^0_1$-Hardness Reductions Across All Four Undecidability Regimes -/

section Pi01Hardness

theorem pi01_hard_free_varAlph_quadBinom_codim12 (K : Type) [Field K] :
    IsPi01Hard (fun x : QuadBinomCodim12Input => IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1)) := by
  intro β _ Q hQ
  have h1 : Q ≤₀ (fun n => ¬ HaltingCode n) := not_haltingCode_pi01_complete.2 Q hQ
  have h2 : (fun n => ¬ HaltingCode n) ≤₀ (fun P => ¬ HasBinaryPCPSolution P) :=
    manyOneReducible_not haltingCode_manyOne_hasBinaryPCPSolution
  have h3 : (fun P => ¬ HasBinaryPCPSolution P) ≤₀
      (fun x : QuadBinomCodim12Input => IsFreeFinAlgSubalgebra (adjoinQuadBinom K x.1)) :=
    ⟨pcp12ToCodim12, computable_pcp12ToCodim12, fun P => (pcp12ToQuadBinom_free_iff K P).symm⟩
  exact manyOneReducible_trans h1 (manyOneReducible_trans h2 h3)

theorem pi01_hard_free_two_letter_homog
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] :
    IsPi01Hard (fun Y : HomogTwoLetterInput K => FreeTwoLetterPred K Y.1) := by
  let coeffFromInt : ℤ → K := fun c => if c = 1 then 1 else if c = -1 then -1 else 0
  have hcoeff_prim : Primrec coeffFromInt :=
    (Primrec.cond ((primrecPred_decide Primrec.eq).comp (Primrec.pair Primrec.id (Primrec.const (1 : ℤ))))
      (Primrec.const (1 : K))
      (Primrec.cond ((primrecPred_decide Primrec.eq).comp (Primrec.pair Primrec.id (Primrec.const (-1 : ℤ))))
        (Primrec.const (-1 : K))
        (Primrec.const (0 : K)))).of_eq fun c => by
      by_cases h1 : c = 1 <;> by_cases h2 : c = -1 <;> simp [coeffFromInt, h1, h2]
  let encQB : QuadBinomInput → RawPolyList (Fin 2) K := fun x =>
    x.1.2.map fun g => encodeRawPolyToBinary x.1.1 (RawPoly.mapCoeff coeffFromInt g)
  have henc_hom : ∀ x : QuadBinomInput, ∀ g ∈ encQB x, IsSyntacticHomog g := by
    intro x g hg
    simp only [encQB, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    refine encodeRawPolyToBinary_isSyntacticHomog x.1.1 ?_
    have hqb := x.2 g₀ hg₀
    rcases hqb with ⟨v, _, rfl⟩ | ⟨x₁, y₁, x₂, y₂, _, _, _, _, rfl⟩
    · exact ⟨1, by simp [RawPoly.mapCoeff]⟩
    · exact ⟨2, by simp [RawPoly.mapCoeff]⟩
  let redQB : QuadBinomInput → HomogTwoLetterInput K :=
    fun x => ⟨encQB x, henc_hom x⟩
  have hredQB_comp : Computable redQB := by
    refine Computable.subtype_mk primrecPred_listAll_homog ?_
    have hm : Primrec (fun p : ℕ × RawPoly ℕ ℤ =>
        encodeRawPolyToBinary p.1 (RawPoly.mapCoeff coeffFromInt p.2)) := by
      have hm0 : Primrec (fun p : ℕ × RawPoly ℕ ℤ =>
          (p.1, RawPoly.mapCoeff coeffFromInt p.2)) :=
        Primrec.pair Primrec.fst
          (Primrec.list_map Primrec.snd (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (hcoeff_prim.comp (Primrec.snd.comp Primrec.snd))))
      have hrep : Primrec₂ (fun (n : ℕ) (b : Fin 2) => List.replicate n b) := by
        have hrec := Primrec.nat_rec (Primrec.const ([] : List (Fin 2)))
          (show Primrec₂ (fun (b : Fin 2) (s : ℕ × List (Fin 2)) => b :: s.2) from
            Primrec.list_cons.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        exact (hrec.comp Primrec.snd Primrec.fst).of_eq fun q => by
          dsimp only
          induction q.1 with
          | zero => rfl
          | succ n ih => simp [List.replicate_succ, ih]
      have hcode : Primrec₂ (fun (n a : ℕ) =>
          if a < n then some (List.replicate a (0 : Fin 2) ++ [1] ++ List.replicate (n - 1 - a) 0)
          else none) := by
        have hlt : Primrec (fun p : ℕ × ℕ => decide (p.2 < p.1)) :=
          (primrecPred_decide Primrec.nat_lt).comp (Primrec.pair Primrec.snd Primrec.fst)
        refine (Primrec.cond hlt
          (Primrec.option_some.comp
            (Primrec.list_append.comp
              (Primrec.list_append.comp
                (hrep.comp Primrec.snd (Primrec.const (0 : Fin 2)))
                (Primrec.const [(1 : Fin 2)]))
              (hrep.comp
                (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) Primrec.snd)
                (Primrec.const (0 : Fin 2)))))
          (Primrec.const none)).of_eq fun p => by
          by_cases h : p.2 < p.1 <;> simp [h]
      have hword : Primrec₂ (fun (n : ℕ) (w : List ℕ) => encodeWordToBinary n w) := by
        have hstep_inner_raw : Primrec (fun p : (((ℕ × List ℕ) × (ℕ × Option (List (Fin 2)))) × List (Fin 2)) × List (Fin 2) =>
            some (p.1.2 ++ p.2)) :=
          Primrec.option_some.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        have hstep_inner_some : Primrec₂ (fun (p : ((ℕ × List ℕ) × (ℕ × Option (List (Fin 2)))) × List (Fin 2))
            (acc : List (Fin 2)) => some (p.2 ++ acc)) := hstep_inner_raw
        have hstep_inner : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × Option (List (Fin 2)))) × List (Fin 2) =>
            @Option.casesOn _ (fun _ => Option (List (Fin 2))) p.1.2.2 none (fun acc => some (p.2 ++ acc))) :=
          Primrec.option_casesOn (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.const none) hstep_inner_some
        have hstep_inner₂ : Primrec₂ (fun (p : (ℕ × List ℕ) × (ℕ × Option (List (Fin 2)))) (c : List (Fin 2)) =>
            @Option.casesOn _ (fun _ => Option (List (Fin 2))) p.2.2 none (fun acc => some (c ++ acc))) :=
          hstep_inner
        have hstep_prod : Primrec (fun q : (ℕ × List ℕ) × (ℕ × Option (List (Fin 2))) =>
            @Option.casesOn _ (fun _ => Option (List (Fin 2)))
              (if q.2.1 < q.1.1 then
                some (List.replicate q.2.1 (0 : Fin 2) ++ [1] ++ List.replicate (q.1.1 - 1 - q.2.1) 0)
              else none)
              none
              (fun c => @Option.casesOn _ (fun _ => Option (List (Fin 2))) q.2.2 none (fun acc => some (c ++ acc)))) :=
          Primrec.option_casesOn
            (hcode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
            (Primrec.const none) hstep_inner₂
        have hstep : Primrec₂ (fun (q : ℕ × List ℕ) (s : ℕ × Option (List (Fin 2))) =>
            @Option.casesOn _ (fun _ => Option (List (Fin 2)))
              (if s.1 < q.1 then
                some (List.replicate s.1 (0 : Fin 2) ++ [1] ++ List.replicate (q.1 - 1 - s.1) 0)
              else none)
              none
              (fun c => @Option.casesOn _ (fun _ => Option (List (Fin 2))) s.2 none (fun acc => some (c ++ acc)))) :=
          hstep_prod
        have hfold := Primrec.list_foldr (Primrec.snd : Primrec (fun q : ℕ × List ℕ => q.2))
          (Primrec.const (some ([] : List (Fin 2)))) hstep
        refine hfold.of_eq fun p => ?_
        clear hfold
        dsimp only [encodeWordToBinary]
        induction p.2 with
        | nil => simp
        | cons a ws ih =>
          simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp, List.flatMap_cons]
          by_cases ha : a < p.1
          · rw [ih]
            by_cases hws : ∀ b ∈ ws, b < p.1
            · have hcons : a < p.1 ∧ ∀ b ∈ ws, b < p.1 := ⟨ha, hws⟩
              rw [ite_eq_left hws, ite_eq_left hcons]
              simp [ha, binaryFixedLenCode]
            · have hcons : ¬(a < p.1 ∧ ∀ b ∈ ws, b < p.1) := fun h => hws h.2
              rw [ite_eq_right hws, ite_eq_right hcons]
              simp [ha]
          · simp [ha]
      have henc_b : Primrec (fun q : ℕ × RawPoly ℕ K => encodeRawPolyToBinary q.1 q.2) := by
        have hstep_some_raw : Primrec (fun q : ((ℕ × RawPoly ℕ K) × ((List ℕ × K) × RawPoly (Fin 2) K)) × List (Fin 2) =>
            (q.2, q.1.2.1.2) :: q.1.2.2) :=
          Primrec.list_cons.comp
            (Primrec.pair Primrec.snd
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        have hstep_some : Primrec₂ (fun (p : (ℕ × RawPoly ℕ K) × ((List ℕ × K) × RawPoly (Fin 2) K))
            (w' : List (Fin 2)) => (w', p.2.1.2) :: p.2.2) := hstep_some_raw
        have hstep_prod : Primrec (fun q : (ℕ × RawPoly ℕ K) × ((List ℕ × K) × RawPoly (Fin 2) K) =>
            @Option.casesOn _ (fun _ => RawPoly (Fin 2) K) (encodeWordToBinary q.1.1 q.2.1.1) q.2.2 (fun w' => (w', q.2.1.2) :: q.2.2)) :=
          Primrec.option_casesOn
            (hword.comp (Primrec.fst.comp Primrec.fst)
              (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.snd.comp Primrec.snd) hstep_some
        have hstep : Primrec₂ (fun (q : ℕ × RawPoly ℕ K) (s : (List ℕ × K) × RawPoly (Fin 2) K) =>
            @Option.casesOn _ (fun _ => RawPoly (Fin 2) K) (encodeWordToBinary q.1 s.1.1) s.2 (fun w' => (w', s.1.2) :: s.2)) :=
          hstep_prod
        have hfold := Primrec.list_foldr (Primrec.snd : Primrec (fun q : ℕ × RawPoly ℕ K => q.2))
          (Primrec.const ([] : RawPoly (Fin 2) K)) hstep
        refine hfold.of_eq fun q => ?_
        clear hfold
        induction q.2 with
        | nil => simp [encodeRawPolyToBinary]
        | cons t ts ih =>
          rcases t with ⟨w, c⟩
          simp only [List.foldr_cons, encodeRawPolyToBinary_cons]
          cases encodeWordToBinary q.1 w <;> simp [ih]
      exact henc_b.comp hm0
    have hqb_val : Primrec (fun x : QuadBinomInput => x.1) := by
      have h : Primrec (fun x : QuadBinomInput =>
          (Encodable.decode (α := ℕ × List (RawPoly ℕ ℤ)) (Encodable.encode x)).getD (0, [])) :=
        Primrec.option_getD.comp
          ((Primrec.decode (α := ℕ × List (RawPoly ℕ ℤ))).comp Primrec.encode)
          (Primrec.const (0, ([] : List (RawPoly ℕ ℤ))))
      exact h.of_eq fun x => by
        change (Encodable.decode (α := ℕ × List (RawPoly ℕ ℤ))
          (Encodable.encode x.1)).getD (0, []) = x.1
        rw [Encodable.encodek, Option.getD_some]
    have hm₂ : Primrec₂ (fun (x : ℕ × List (RawPoly ℕ ℤ)) (g : RawPoly ℕ ℤ) =>
        encodeRawPolyToBinary x.1 (RawPoly.mapCoeff coeffFromInt g)) :=
      hm.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
    exact (Primrec.list_map (Primrec.snd : Primrec (fun q : ℕ × List (RawPoly ℕ ℤ) => q.2)) hm₂).to_comp.comp
      hqb_val.to_comp
  intro β _ Q hQ
  have h1 : Q ≤₀ (fun n => ¬ HaltingCode n) := not_haltingCode_pi01_complete.2 Q hQ
  have h2 : (fun n => ¬ HaltingCode n) ≤₀ (fun P => ¬ HasBinaryPCPSolution P) :=
    manyOneReducible_not haltingCode_manyOne_hasBinaryPCPSolution
  have h3 : (fun P => ¬ HasBinaryPCPSolution P) ≤₀
      (fun Y : HomogTwoLetterInput K => FreeTwoLetterPred K Y.1) := by
    refine ⟨redQB ∘ pcp12ToQuadBinom, hredQB_comp.comp computable_pcp12ToQuadBinom, fun P => ?_⟩
    let x := pcp12ToQuadBinom P
    have hcoeff_eq : ∀ g ∈ x.1.2, RawPoly.mapCoeff coeffFromInt g = RawPoly.mapCoeff Int.cast g := by
      intro g hg
      rcases x.2 g hg with ⟨v, _, rfl⟩ | ⟨x₁, y₁, x₂, y₂, _, _, _, _, rfl⟩ <;>
        simp [RawPoly.mapCoeff, coeffFromInt]
    have hadj_eq : adjoinRawPolyList (redQB x).1 =
        Subalgebra.map (binaryHomogEmbed K x.1.1) (adjoinQuadBinom K x) := by
      dsimp only [adjoinRawPolyList, adjoinQuadBinom, redQB, encQB]
      rw [AlgHom.map_adjoin]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨evalRawPolyFin x.1.1 (RawPoly.mapCoeff Int.cast g), ⟨g, hg, rfl⟩, ?_⟩
        rw [hcoeff_eq g hg, evalRawPoly_encodeRawPolyToBinary]
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
        rw [hcoeff_eq g hg, evalRawPoly_encodeRawPolyToBinary]
    have hequiv : Nonempty (↥(adjoinQuadBinom K x) ≃ₐ[K] ↥(adjoinRawPolyList (redQB x).1)) :=
      ⟨(subalgebraMapEquivOfInj (binaryHomogEmbed K x.1.1)
        (binaryHomogEmbed_injective K x.1.1) (adjoinQuadBinom K x)).trans
        (Subalgebra.equivOfEq _ _ hadj_eq.symm)⟩
    obtain ⟨e⟩ := hequiv
    have hS_fin : (evalRawPoly '' {g | g ∈ (redQB x).1}).Finite :=
      Set.Finite.image _ (List.finite_toSet _)
    change (¬ HasBinaryPCPSolution P) ↔ FreeTwoLetterPred K (redQB x).1
    dsimp only [FreeTwoLetterPred, adjoinRawPolyList]
    rw [← pcp12ToQuadBinom_free_iff K P, ← isFreeFinAlgSubalgebra_iff_isFreeAlg_adjoin_finite hS_fin]
    exact ⟨fun h => IsFreeFinAlgSubalgebra.of_algEquiv e h,
      fun h => IsFreeFinAlgSubalgebra.of_algEquiv e.symm h⟩
  exact manyOneReducible_trans h1 (manyOneReducible_trans h2 h3)

theorem pi01_hard_free_bounded_deg_infinite
    (K : Type) [Field K] [DecidableEq K] [Primcodable K] [EffectiveField K] [Infinite K] :
    ∃ d : ℕ, IsPi01Hard (fun Y : HomogBoundedDegInput K d => FreeTwoLetterPred K Y.1) := by
  obtain ⟨d, red, hcomp, hiff, _⟩ := homog_bounded_deg_of_infinite K
  refine ⟨d, fun {β} _ Q hQ => ?_⟩
  have h1 : Q ≤₀ (fun n => ¬ HaltingCode n) := not_haltingCode_pi01_complete.2 Q hQ
  have h2 : (fun n => ¬ HaltingCode n) ≤₀
      (fun Y : HomogBoundedDegInput K d => FreeTwoLetterPred K Y.1) :=
    ⟨red, hcomp, fun m => (hiff m).symm⟩
  exact manyOneReducible_trans h1 h2

theorem pi01_hard_free_uniform_finExt (p : ℕ) [Fact p.Prime] :
    ∃ d : ℕ, IsPi01Hard (fun x : HomogBoundedFinExtInput p d =>
      FreeFinExtBoundedDegPred p d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩) := by
  obtain ⟨d, red, hcomp, _, hiff, _⟩ := uniform_finExt_core p
  refine ⟨d, fun {β} _ Q hQ => ?_⟩
  have h1 : Q ≤₀ (fun n => ¬ HaltingCode n) := not_haltingCode_pi01_complete.2 Q hQ
  have h2 : (fun n => ¬ HaltingCode n) ≤₀
      (fun x : HomogBoundedFinExtInput p d =>
        FreeFinExtBoundedDegPred p d ⟨x.1, fun g hg t ht => (x.2 g hg).2 t ht⟩) :=
    ⟨red, hcomp, fun m => (hiff m).symm⟩
  exact manyOneReducible_trans h1 h2

end Pi01Hardness

end DecidingAbstractFreenessFull

