module

public import SyntacticGroupPreimageRanks.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SyntacticGroupPreimageRanks

/-! ## Reduced words and free-group injectivity -/

/-- A word in `β × Bool` has no adjacent inverse pair `(x, b), (x, !b)`. -/
def NoBacktrack {β : Type*} : List (β × Bool) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => (x.1 = y.1 → x.2 = y.2) ∧ NoBacktrack (y :: rest)

def redCons {β : Type*} [DecidableEq β] (x : β × Bool) :
    List (β × Bool) → List (β × Bool)
  | [] => [x]
  | y :: ys => if x.1 = y.1 ∧ x.2 = !y.2 then ys else x :: y :: ys

lemma redCons_noBacktrack {β : Type*} [DecidableEq β] (x : β × Bool)
    {l : List (β × Bool)} (hl : NoBacktrack l) : NoBacktrack (redCons x l) := by
  cases l with
  | nil => trivial
  | cons y ys =>
    dsimp only [redCons]
    split_ifs with h
    · cases ys with
      | nil => trivial
      | cons z zs => exact hl.2
    · refine ⟨?_, hl⟩
      intro heq
      cases hx : x.2 <;> cases hy : y.2 <;> simp_all

lemma redCons_cancel {β : Type*} [DecidableEq β] (x : β × Bool)
    {l : List (β × Bool)} (hl : NoBacktrack l) :
    redCons (x.1, !x.2) (redCons x l) = l := by
  rcases x with ⟨x1, x2⟩
  cases l with
  | nil => simp [redCons]
  | cons y ys =>
    rcases y with ⟨y1, y2⟩
    dsimp only [redCons]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      cases ys with
      | nil => cases y2 <;> rfl
      | cons z zs =>
        rcases z with ⟨z1, z2⟩
        have hnz : ¬ (x1 = z1 ∧ !(!y2) = !z2) := by
          intro ⟨hz1, hz2⟩
          subst hz1
          have hyz2 : y2 = z2 := hl.1 rfl
          subst hyz2
          cases y2 <;> simp at hz2
        have hnz' : ¬ (x1 = z1 ∧ y2 = !z2) := by
          intro ⟨hz1, hz2⟩; exact hnz ⟨hz1, by simp [hz2]⟩
        simp only [hnz', ↓reduceIte, Bool.not_not]
    · simp

lemma freeGroup_mk_cons {β : Type*} (a : β) (b : Bool) (xs : List (β × Bool)) :
    FreeGroup.mk ((a, b) :: xs) =
      (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk xs := by
  cases b
  · have hinv : (FreeGroup.of a)⁻¹ = FreeGroup.mk [(a, false)] := by
      rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
    rw [ite_eq_right (by decide), hinv, FreeGroup.mul_mk]; rfl
  · rw [ite_eq_left rfl, FreeGroup.of, FreeGroup.mul_mk]; rfl

private def redPerm {β : Type*} [DecidableEq β] (b : β) :
    Equiv.Perm {l : List (β × Bool) // NoBacktrack l} where
  toFun l := ⟨redCons (b, true) l.1, redCons_noBacktrack (b, true) l.2⟩
  invFun l := ⟨redCons (b, false) l.1, redCons_noBacktrack (b, false) l.2⟩
  left_inv l := Subtype.ext (by simpa using redCons_cancel (b, true) l.2)
  right_inv l := Subtype.ext (by simpa using redCons_cancel (b, false) l.2)

private lemma redPerm_action {β : Type*} [DecidableEq β] (l : List (β × Bool))
    (hl : NoBacktrack l) :
    ((FreeGroup.lift (redPerm (β := β)) (FreeGroup.mk l)) ⟨[], trivial⟩).1 = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hxs : NoBacktrack xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact hl.2
    rw [show x = (x.1, x.2) from rfl, freeGroup_mk_cons, map_mul, Equiv.Perm.mul_apply]
    rw [show (FreeGroup.lift (redPerm (β := β)) (FreeGroup.mk xs)) ⟨[], trivial⟩ =
        ⟨xs, hxs⟩ from Subtype.ext (ih hxs)]
    have hact : ((FreeGroup.lift (redPerm (β := β))
        (if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹)) ⟨xs, hxs⟩).1 =
        redCons (x.1, x.2) xs := by
      cases hb : x.2 <;> simp [redPerm]
    rw [hact]
    cases xs with
    | nil => simp [redCons]
    | cons y ys =>
      have hne : ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
        intro ⟨h1, h2⟩
        have := hl.1 h1
        cases hx2 : x.2 <;> cases hy2 : y.2 <;> simp_all
      simp [redCons, hne]

/-- A nonempty word without adjacent inverse pairs represents a nonidentity element
in the free group. -/
theorem noBacktrack_mk_ne_one {β : Type*} {l : List (β × Bool)}
    (hl : NoBacktrack l) (hne : l ≠ []) : FreeGroup.mk l ≠ 1 := by
  classical
  intro h
  have := redPerm_action l hl
  rw [h, map_one, Equiv.Perm.one_apply] at this
  exact hne this.symm

/-- `FreeGroup.mk l` equals the product of the letter labels of `l`. -/
lemma freeGroup_mk_eq_prod {β : Type*} (l : List (β × Bool)) :
    FreeGroup.mk l = (l.map fun x => if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹).prod := by
  induction l with
  | nil => simp [FreeGroup.one_eq_mk]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ← ih, show x = (x.1, x.2) from rfl, freeGroup_mk_cons]

private lemma isChain_to_noBacktrack {β : Type*} :
    ∀ {l : List (β × Bool)}, l.IsChain (fun p q => p.1 = q.1 → p.2 = q.2) → NoBacktrack l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => by
    rw [List.isChain_cons_cons] at h
    exact ⟨h.1, isChain_to_noBacktrack h.2⟩

/-- Every element of `FreeGroup β` is `FreeGroup.mk l` for some `l` with `NoBacktrack l`. -/
theorem exists_noBacktrack_mk {β : Type*} (x : FreeGroup β) :
    ∃ l : List (β × Bool), NoBacktrack l ∧ FreeGroup.mk l = x := by
  classical
  exact ⟨FreeGroup.toWord x, isChain_to_noBacktrack FreeGroup.isReduced_toWord, FreeGroup.mk_toWord⟩

/-! ## Rank uniqueness and generator cardinality bound -/

/-- The cardinality of `FreeGroup (Fin r) →* Multiplicative (ZMod 2)` is `2 ^ r`. -/
lemma card_hom_freeGroup_zmod2 (r : ℕ) :
    Nat.card (FreeGroup (Fin r) →* Multiplicative (ZMod 2)) = 2 ^ r := by
  have e : (FreeGroup (Fin r) →* Multiplicative (ZMod 2)) ≃ (Fin r → Multiplicative (ZMod 2)) :=
    { toFun := fun f i => f (FreeGroup.of i)
      invFun := fun g => FreeGroup.lift g
      left_inv := fun f => by
        apply FreeGroup.ext_hom
        intro i
        exact FreeGroup.lift_apply_of
      right_inv := fun g => funext fun _ => FreeGroup.lift_apply_of }
  rw [Nat.card_congr e, Nat.card_pi]
  have hZ2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  simp [hZ2]

/-- Free rank of a subgroup is unique. -/
theorem hasFreeRank_unique {α : Type*} {K : Subgroup (FreeGroup α)} {r₁ r₂ : ℕ}
    (h₁ : HasFreeRank K r₁) (h₂ : HasFreeRank K r₂) : r₁ = r₂ := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  have hcard : ∀ r, (K ≃* FreeGroup (Fin r)) →
      Nat.card (K →* Multiplicative (ZMod 2)) = 2 ^ r := fun r e => by
    have heq : (K →* Multiplicative (ZMod 2)) ≃ (FreeGroup (Fin r) →* Multiplicative (ZMod 2)) :=
      { toFun := fun f => f.comp e.symm.toMonoidHom
        invFun := fun f => f.comp e.toMonoidHom
        left_inv := fun f => by ext x; simp
        right_inv := fun f => by ext x; simp }
    rw [Nat.card_congr heq, card_hom_freeGroup_zmod2]
  have : (2 : ℕ) ^ r₁ = 2 ^ r₂ := (hcard r₁ e₁).symm.trans (hcard r₂ e₂)
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) this

/-- If a free group on `B` is generated by a finite set of `s` elements, then `B` is
finite and `Nat.card B ≤ s`. -/
theorem free_basis_card_le_of_generators {G B : Type*} [Group G]
    (e : G ≃* FreeGroup B) {s : ℕ} (gen : Fin s → G)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Finite B ∧ Nat.card B ≤ s := by
  let inj : (B → ZMod 2) → (Fin s → ZMod 2) :=
    fun f i => Multiplicative.toAdd (FreeGroup.lift (fun b => Multiplicative.ofAdd (f b)) (e (gen i)))
  have hinj : Function.Injective inj := by
    intro f₁ f₂ heq
    have hhom : (FreeGroup.lift (fun b => Multiplicative.ofAdd (f₁ b))).comp e.toMonoidHom =
        (FreeGroup.lift (fun b => Multiplicative.ofAdd (f₂ b))).comp e.toMonoidHom := by
      have : ∀ x ∈ Subgroup.closure (Set.range gen),
          FreeGroup.lift (fun b => Multiplicative.ofAdd (f₁ b)) (e x) =
          FreeGroup.lift (fun b => Multiplicative.ofAdd (f₂ b)) (e x) := by
        intro x hx
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          exact congrArg Multiplicative.ofAdd (congrFun heq i)
        · simp
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro a _ ha; simp [ha]
      ext x
      exact this x (by rw [hgen]; trivial)
    ext b
    have := congrArg (fun φ => Multiplicative.toAdd (φ (e.symm (FreeGroup.of b)))) hhom
    simpa using this
  have : Finite (B → ZMod 2) := Finite.of_injective inj hinj
  have hfinB : Finite B := by
    classical
    by_contra hinf
    have : Infinite B := not_finite_iff_infinite.mp hinf
    let emb : B → (B → ZMod 2) := fun b b' => if b' = b then 1 else 0
    have hemb : Function.Injective emb := by
      intro b₁ b₂ h
      by_contra hne
      have := congrFun h b₁
      simp [emb, hne] at this
    have : Infinite (B → ZMod 2) := Infinite.of_injective emb hemb
    exact not_finite_iff_infinite.mpr inferInstance ‹Finite (B → ZMod 2)›
  have : Fintype B := Fintype.ofFinite B
  have hle : 2 ^ Fintype.card B ≤ 2 ^ s := by
    rw [show 2 ^ Fintype.card B = Nat.card (B → ZMod 2) by
          rw [Nat.card_pi]; simp [Nat.card_eq_fintype_card, ZMod.card],
        show 2 ^ s = Nat.card (Fin s → ZMod 2) by
          rw [Nat.card_pi]; simp [Nat.card_eq_fintype_card, ZMod.card]]
    exact Nat.card_le_card_of_injective inj hinj
  have hcard : Fintype.card B ≤ s :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  exact ⟨hfinB, by simpa [Nat.card_eq_fintype_card] using hcard⟩

/-- A subgroup of a free group generated by `s` elements has finite free rank `r ≤ s`
(given that it is free on some basis `B`). -/
theorem hasFreeRank_le_of_free_and_generators {α : Type*} {K : Subgroup (FreeGroup α)}
    {B : Set K} (e : K ≃* FreeGroup B) {s : ℕ} (gen : Fin s → K)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    ∃ r : ℕ, HasFreeRank K r ∧ r ≤ s := by
  obtain ⟨hfin, hle⟩ := free_basis_card_le_of_generators e gen hgen
  have : Fintype B := Fintype.ofFinite B
  let r := Fintype.card B
  let eqv : B ≃ Fin r := Fintype.equivFin B
  have e' : K ≃* FreeGroup (Fin r) := e.trans (FreeGroup.freeGroupCongr eqv)
  exact ⟨r, ⟨e'⟩, by simpa [r, Nat.card_eq_fintype_card] using hle⟩

/-! ## Walk calculus on directed labeled multigraphs -/

/-- Inverse of a traversal step. -/
def dirInv {E : Type*} (d : DirEdge E) : DirEdge E := (d.1, !d.2)

/-- Reverse of a walk. -/
def walkRev {E : Type*} (w : List (DirEdge E)) : List (DirEdge E) :=
  (w.map dirInv).reverse

lemma dirSrc_inv {V E α : Type*} (g : LabeledGraph V E α) (d : DirEdge E) :
    dirSrc g (dirInv d) = dirDst g d := by
  rcases d with ⟨e, b⟩; cases b <;> rfl

lemma dirDst_inv {V E α : Type*} (g : LabeledGraph V E α) (d : DirEdge E) :
    dirDst g (dirInv d) = dirSrc g d := by
  rcases d with ⟨e, b⟩; cases b <;> rfl

lemma dirLabel_inv {V E α : Type*} (g : LabeledGraph V E α) (d : DirEdge E) :
    dirLabel g (dirInv d) = (dirLabel g d)⁻¹ := by
  rcases d with ⟨e, b⟩; cases b <;> simp [dirLabel, dirInv]

lemma isWalk_append {V E α : Type*} (g : LabeledGraph V E α)
    {u v w : V} {p q : List (DirEdge E)}
    (hp : IsWalk g u p v) (hq : IsWalk g v q w) : IsWalk g u (p ++ q) w := by
  induction p generalizing u with
  | nil => simpa [IsWalk] using hp ▸ hq
  | cons d ds ih => exact ⟨hp.1, ih hp.2⟩

lemma isDirWalk_append {V E α : Type*} (g : LabeledGraph V E α)
    {u v w : V} {p q : List (DirEdge E)}
    (hp : IsDirWalk g u p v) (hq : IsDirWalk g v q w) : IsDirWalk g u (p ++ q) w :=
  ⟨isWalk_append g hp.1 hq.1, fun d hd => by
    rcases List.mem_append.mp hd with h | h
    · exact hp.2 d h
    · exact hq.2 d h⟩

lemma isWalk_rev {V E α : Type*} (g : LabeledGraph V E α)
    {u v : V} {p : List (DirEdge E)} (hp : IsWalk g u p v) : IsWalk g v (walkRev p) u := by
  induction p generalizing u with
  | nil => simpa [IsWalk, walkRev] using hp.symm
  | cons d ds ih =>
    simp only [walkRev, List.map_cons, List.reverse_cons]
    refine isWalk_append g (ih hp.2) ?_
    simp [IsWalk, dirSrc_inv, dirDst_inv, hp.1]

lemma walkLabel_append {V E α : Type*} (g : LabeledGraph V E α) (p q : List (DirEdge E)) :
    walkLabel g (p ++ q) = walkLabel g p * walkLabel g q := by
  simp [walkLabel, List.map_append, List.prod_append]

lemma walkLabel_rev {V E α : Type*} (g : LabeledGraph V E α) (p : List (DirEdge E)) :
    walkLabel g (walkRev p) = (walkLabel g p)⁻¹ := by
  induction p with
  | nil => simp [walkLabel, walkRev]
  | cons d ds ih =>
    have hrev : walkRev (d :: ds) = walkRev ds ++ [dirInv d] := by
      simp [walkRev, List.map_cons, List.reverse_cons]
    rw [hrev, walkLabel_append, ih]
    simp [walkLabel, dirLabel_inv]

lemma isWalk_singleton {V E α : Type*} (g : LabeledGraph V E α) (d : DirEdge E) :
    IsWalk g (dirSrc g d) [d] (dirDst g d) :=
  ⟨rfl, rfl⟩

/-- A walk has no immediate backtracking `(e, b), (e, !b)`. -/
def IsReducedWalk {E : Type*} : List (DirEdge E) → Prop
  | [] => True
  | [_] => True
  | d₁ :: d₂ :: rest => d₂ ≠ dirInv d₁ ∧ IsReducedWalk (d₂ :: rest)

def redWalkCons {E : Type*} [DecidableEq E] (d : DirEdge E) :
    List (DirEdge E) → List (DirEdge E)
  | [] => [d]
  | d' :: ds => if d' = dirInv d then ds else d :: d' :: ds

/-- Reduce a walk by canceling adjacent inverse steps. -/
def reduceWalk {E : Type*} [DecidableEq E] : List (DirEdge E) → List (DirEdge E)
  | [] => []
  | d :: ds => redWalkCons d (reduceWalk ds)

lemma isReducedWalk_reduceWalk {E : Type*} [DecidableEq E] (w : List (DirEdge E)) :
    IsReducedWalk (reduceWalk w) := by
  induction w with
  | nil => trivial
  | cons d ds ih =>
    cases hr : reduceWalk ds with
    | nil => simp [reduceWalk, hr, redWalkCons, IsReducedWalk]
    | cons d' ds' =>
      rw [hr] at ih
      simp only [reduceWalk, hr, redWalkCons]
      split_ifs with h
      · cases ds' with
        | nil => trivial
        | cons d'' ds'' => exact ih.2
      · exact ⟨h, ih⟩

lemma isWalk_reduceWalk {V E α : Type*} [DecidableEq E] (g : LabeledGraph V E α)
    {u v : V} {w : List (DirEdge E)} (hw : IsWalk g u w v) :
    IsWalk g u (reduceWalk w) v := by
  induction w generalizing u with
  | nil => simpa [reduceWalk] using hw
  | cons d ds ih =>
    have hrec := ih hw.2
    cases hr : reduceWalk ds with
    | nil =>
      rw [hr] at hrec
      simp only [reduceWalk, hr, redWalkCons]
      exact ⟨hw.1, hrec⟩
    | cons d' ds' =>
      rw [hr] at hrec
      simp only [reduceWalk, hr, redWalkCons]
      split_ifs with h
      · rw [h] at hrec
        have hdst : dirDst g (dirInv d) = u := by rw [dirDst_inv, hw.1]
        exact hdst ▸ hrec.2
      · exact ⟨hw.1, hrec⟩

lemma walkLabel_reduceWalk {V E α : Type*} [DecidableEq E] (g : LabeledGraph V E α)
    (w : List (DirEdge E)) : walkLabel g (reduceWalk w) = walkLabel g w := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    simp only [reduceWalk, walkLabel, List.map_cons, List.prod_cons]
    have ih' : (List.map (dirLabel g) (reduceWalk ds)).prod = (List.map (dirLabel g) ds).prod := ih
    rw [← ih']
    cases hr : reduceWalk ds with
    | nil => simp [redWalkCons]
    | cons d' ds' =>
      dsimp only [redWalkCons]
      split_ifs with h
      · rw [h, List.map_cons, List.prod_cons, dirLabel_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      · simp

/-- A walk lies in a subgraph `T : Set E`. -/
def InSubgraph {E : Type*} (T : Set E) (w : List (DirEdge E)) : Prop :=
  ∀ d ∈ w, d.1 ∈ T

lemma inSubgraph_reduceWalk {E : Type*} [DecidableEq E] {T : Set E}
    {w : List (DirEdge E)} (hw : InSubgraph T w) : InSubgraph T (reduceWalk w) := by
  induction w with
  | nil => intro x hx; simp [reduceWalk] at hx
  | cons d ds ih =>
    have hrec := ih (fun x hx => hw x (List.mem_cons_of_mem d hx))
    cases hr : reduceWalk ds with
    | nil =>
      intro x hx
      simp [reduceWalk, hr, redWalkCons] at hx
      rw [hx]; exact hw d (List.mem_cons_self ..)
    | cons d' ds' =>
      rw [hr] at hrec
      intro x hx
      simp only [reduceWalk, hr, redWalkCons] at hx
      split_ifs at hx with h
      · exact hrec x (List.mem_cons_of_mem d' hx)
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact hw x (List.mem_cons_self ..)
        · exact hrec x hmem

lemma inSubgraph_append {E : Type*} {T : Set E} {p q : List (DirEdge E)}
    (hp : InSubgraph T p) (hq : InSubgraph T q) : InSubgraph T (p ++ q) := fun d hd => by
  rcases List.mem_append.mp hd with h | h
  · exact hp d h
  · exact hq d h

lemma inSubgraph_rev {E : Type*} {T : Set E} {p : List (DirEdge E)}
    (hp : InSubgraph T p) : InSubgraph T (walkRev p) := by
  intro d hd
  simp only [walkRev, List.mem_reverse, List.mem_map] at hd
  obtain ⟨x, hx, rfl⟩ := hd
  exact hp x hx

/-- In a folded graph, a reduced walk maps to a word with no adjacent inverse pairs. -/
lemma isFolded_noBacktrack {V E α : Type*} (g : LabeledGraph V E α) (hf : IsFolded g)
    {u v : V} {w : List (DirEdge E)} (hw : IsWalk g u w v) (hr : IsReducedWalk w) :
    NoBacktrack (w.map fun d => (g.label d.1, d.2)) := by
  induction w generalizing u with
  | nil => trivial
  | cons d ds ih =>
    cases ds with
    | nil => trivial
    | cons d' ds' =>
      simp only [List.map_cons]
      refine ⟨?_, ih hw.2 hr.2⟩
      intro hlbl
      by_contra hne
      have hbd : d'.2 = !d.2 := by
        cases h1 : d.2 <;> cases h2 : d'.2 <;> simp_all
      have hjoin : dirDst g d = dirSrc g d' := hw.2.1.symm
      have heq : d'.1 = d.1 := by
        cases h1 : d.2 <;> cases h2 : d'.2
        · simp_all
        · simp only [dirDst, dirSrc, h1, h2, Bool.false_eq_true, ↓reduceIte] at hjoin
          exact (hf.1 d.1 d'.1 hjoin hlbl).symm
        · simp only [dirDst, dirSrc, h1, h2, Bool.false_eq_true, ↓reduceIte] at hjoin
          exact (hf.2 d.1 d'.1 hjoin hlbl).symm
        · simp_all
      exact hr.1 (Prod.ext heq hbd)

lemma walkLabel_eq_mk {V E α : Type*} (g : LabeledGraph V E α) (w : List (DirEdge E)) :
    walkLabel g w = FreeGroup.mk (w.map fun d => (g.label d.1, d.2)) := by
  rw [freeGroup_mk_eq_prod, List.map_map]
  rfl

/-- In a folded graph, every nonempty reduced walk has nonidentity label. -/
theorem isFolded_reducedWalk_ne_one {V E α : Type*} (g : LabeledGraph V E α) (hf : IsFolded g)
    {u v : V} {w : List (DirEdge E)} (hw : IsWalk g u w v) (hr : IsReducedWalk w)
    (hne : w ≠ []) : walkLabel g w ≠ 1 := by
  rw [walkLabel_eq_mk]
  refine noBacktrack_mk_ne_one (isFolded_noBacktrack g hf hw hr) ?_
  intro h; exact hne (List.map_eq_nil_iff.mp h)

/-- Projection of a walk onto its non-tree edges. -/
def nonTreeProj {E : Type*} [DecidableEq E] (T : Set E) [DecidablePred (· ∈ T)] :
    List (DirEdge E) → List ({e : E // e ∉ T} × Bool)
  | [] => []
  | d :: ds =>
    if h : d.1 ∈ T then nonTreeProj T ds
    else (⟨d.1, h⟩, d.2) :: nonTreeProj T ds

lemma nonTreeProj_append {E : Type*} [DecidableEq E] (T : Set E) [DecidablePred (· ∈ T)]
    (p q : List (DirEdge E)) :
    nonTreeProj T (p ++ q) = nonTreeProj T p ++ nonTreeProj T q := by
  induction p with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, nonTreeProj]
    split_ifs <;> simp [ih]

lemma nonTreeProj_inSubgraph {E : Type*} [DecidableEq E] (T : Set E) [DecidablePred (· ∈ T)]
    {w : List (DirEdge E)} (hw : InSubgraph T w) : nonTreeProj T w = [] := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    simp [nonTreeProj, hw d (List.mem_cons_self ..),
      ih (fun x hx => hw x (List.mem_cons_of_mem d hx))]

lemma nonTreeProj_redWalkCons {E : Type*} [DecidableEq E] (T : Set E) [DecidablePred (· ∈ T)]
    (d : DirEdge E) (ds : List (DirEdge E)) :
    FreeGroup.mk (nonTreeProj T (redWalkCons d ds)) =
      FreeGroup.mk (nonTreeProj T (d :: ds)) := by
  cases ds with
  | nil => rfl
  | cons d' ds' =>
    simp only [redWalkCons]
    split_ifs with h
    · rw [h]
      simp only [nonTreeProj, dirInv]
      by_cases hT : d.1 ∈ T
      · simp [hT]
      · simp only [hT, ↓reduceDIte, freeGroup_mk_eq_prod, List.map_cons, List.prod_cons]
        cases d.2 <;> simp [← mul_assoc]
    · rfl

lemma nonTreeProj_reduceWalk_mk {E : Type*} [DecidableEq E] (T : Set E) [DecidablePred (· ∈ T)]
    (w : List (DirEdge E)) :
    FreeGroup.mk (nonTreeProj T (reduceWalk w)) = FreeGroup.mk (nonTreeProj T w) := by
  induction w with
  | nil => rfl
  | cons d ds ih =>
    simp only [reduceWalk]
    rw [nonTreeProj_redWalkCons]
    simp only [nonTreeProj]
    split_ifs with hT
    · exact ih
    · simp only [freeGroup_mk_eq_prod, List.map_cons, List.prod_cons]
      congr 1
      simpa [freeGroup_mk_eq_prod] using ih

/-! ## Spanning trees via Zorn's lemma (works for arbitrary infinite graphs) -/

/-- A subgraph `T : Set E` is a forest if it contains no nonempty reduced closed walk. -/
def IsForest {V E α : Type*} (g : LabeledGraph V E α) (T : Set E) : Prop :=
  ∀ (u : V) (w : List (DirEdge E)),
    IsWalk g u w u → InSubgraph T w → IsReducedWalk w → w = []

/-- A subgraph `T : Set E` is a spanning tree if it is a forest and every vertex is
reachable from `g.base` using edges of `T`. -/
def IsSpanningTree {V E α : Type*} (g : LabeledGraph V E α) (T : Set E) : Prop :=
  IsForest g T ∧ ∀ v : V, ∃ w : List (DirEdge E), IsWalk g g.base w v ∧ InSubgraph T w

lemma isForest_empty {V E α : Type*} (g : LabeledGraph V E α) : IsForest g ∅ := by
  intro u w _ hsub _
  cases w with
  | nil => rfl
  | cons d ds => exact (hsub d (List.mem_cons_self ..)).elim

lemma isForest_chain_sUnion {V E α : Type*} (g : LabeledGraph V E α)
    (c : Set (Set E)) (hc : IsChain (· ⊆ ·) c) (hf : ∀ T ∈ c, IsForest g T) :
    IsForest g (⋃₀ c) := by
  intro u w hw hsub hr
  have hfin : ∀ l : List (DirEdge E), InSubgraph (⋃₀ c) l →
      (c.Nonempty) → ∃ T ∈ c, InSubgraph T l := by
    intro l hl hne
    induction l with
    | nil =>
      obtain ⟨T, hT⟩ := hne
      exact ⟨T, hT, fun d hd => by simp at hd⟩
    | cons d ds ih =>
      obtain ⟨T₁, hT₁, hd₁⟩ := hl d (List.mem_cons_self ..)
      obtain ⟨T₂, hT₂, hds⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem d hx))
      rcases hc.total hT₁ hT₂ with h12 | h21
      · exact ⟨T₂, hT₂, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact h12 hd₁
          · exact hds x hx'⟩
      · exact ⟨T₁, hT₁, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hd₁
          · exact h21 (hds x hx')⟩
  by_cases hne : c.Nonempty
  · obtain ⟨T, hT, hsubT⟩ := hfin w hsub hne
    exact hf T hT u w hw hsubT hr
  · cases w with
    | nil => rfl
    | cons d ds =>
      obtain ⟨T, hT, _⟩ := hsub d (List.mem_cons_self ..)
      exact (hne ⟨T, hT⟩).elim

/-- Reachability equivalence in a subgraph `T`. -/
def ReachableIn {V E α : Type*} (g : LabeledGraph V E α) (T : Set E) (u v : V) : Prop :=
  ∃ w : List (DirEdge E), IsWalk g u w v ∧ InSubgraph T w

lemma reachableIn_refl {V E α : Type*} (g : LabeledGraph V E α) (T : Set E) (u : V) :
    ReachableIn g T u u := ⟨[], rfl, fun d hd => by simp at hd⟩

lemma reachableIn_symm {V E α : Type*} (g : LabeledGraph V E α) (T : Set E) {u v : V}
    (h : ReachableIn g T u v) : ReachableIn g T v u :=
  let ⟨w, hw, hsub⟩ := h
  ⟨walkRev w, isWalk_rev g hw, inSubgraph_rev hsub⟩

lemma reachableIn_trans {V E α : Type*} (g : LabeledGraph V E α) (T : Set E) {u v w : V}
    (h₁ : ReachableIn g T u v) (h₂ : ReachableIn g T v w) : ReachableIn g T u w :=
  let ⟨p, hp, hsp⟩ := h₁
  let ⟨q, hq, hsq⟩ := h₂
  ⟨p ++ q, isWalk_append g hp hq, inSubgraph_append hsp hsq⟩

/-- Helper: adding an edge whose endpoints are in different components of a forest
preserves being a forest. -/
lemma isForest_insert {V E α : Type*} (g : LabeledGraph V E α) {T : Set E}
    (hf : IsForest g T) {e : E} (hnot : ¬ ReachableIn g T (g.src e) (g.dst e)) :
    IsForest g (insert e T) := by
  classical
  -- If there is a closed reduced walk in `insert e T` using `e`, take one of minimal length
  -- (Wait: even simpler — track parity/first occurrence of `e`!)
  intro u w hw hsub hr
  by_contra hne
  -- First, any walk in `insert e T` that contains no `e` is in `T`, so impossible by `hf`.
  have hhas : ∃ d ∈ w, d.1 = e := by
    by_contra hno
    push Not at hno
    have hsubT : InSubgraph T w := fun d hd => by
      rcases hsub d hd with heq | hT
      · exact (hno d hd heq).elim
      · exact hT
    exact hne (hf u w hw hsubT hr)
  -- Rotate the closed reduced walk so it starts with an `e`-step.
  -- Actually, induct on number of `e`-occurrences? No: split at the first `e`-step!
  -- Write `w = p ++ d :: q` where `p` is in `T` and `d.1 = e`.
  -- Form `w' = reduceWalk (q ++ p ++ [d])`, NO — even simpler!
  -- Just prove by strong induction on `w.length` for ANY closed reduced walk `w` in `insert e T`
  -- that uses `e` at least once, we get a contradiction!
  -- If `w` uses `e` at least once, consider the first `e`-step `d₁` and the remaining walk.
  -- If there is NO other `e`-step after `d₁`, then `q ++ p` is a walk in `T` from `dirDst d₁`
  -- to `dirSrc d₁`, contradicting `hnot`!
  -- If there IS another `e`-step, let `d₂` be the FIRST `e`-step after `d₁`, separated by `m` in `T`.
  -- Case `d₂ = dirInv d₁`: then `m` is a closed walk in `T`! Since `w` is reduced, `m ≠ []`!
  --   Contradicts `hf`!
  -- Case `d₂ = d₁`: then `m` is a walk in `T` from `dirDst d₁` to `dirSrc d₁`,
  --   contradicting `hnot`!
  have aux : ∀ (l : List (DirEdge E)) (x : V),
      IsWalk g x l x → InSubgraph (insert e T) l → IsReducedWalk l →
      (∃ d ∈ l, d.1 = e) → False := by
    intro l x hl hsubl hrl ⟨d0, hd0, hd0e⟩
    -- Find first occurrence of `e` in `l`
    have split_first : ∀ {y z : V} (s : List (DirEdge E)),
        IsWalk g y s z → InSubgraph (insert e T) s → (∃ d ∈ s, d.1 = e) →
        ∃ (p : List (DirEdge E)) (d : DirEdge E) (q : List (DirEdge E)),
          s = p ++ d :: q ∧ InSubgraph T p ∧ d.1 = e := by
      intro y z s hs hss ⟨dx, hdx, hdxe⟩
      induction s generalizing y with
      | nil => simp at hdx
      | cons a as iha =>
        by_cases hae : a.1 = e
        · exact ⟨[], a, as, rfl, fun t ht => by simp at ht, hae⟩
        · have haT : a.1 ∈ T := (hss a (List.mem_cons_self ..)).resolve_left hae
          have hmem : dx ∈ as := (List.mem_cons.mp hdx).resolve_left (fun heq => hae (heq ▸ hdxe))
          obtain ⟨p, d, q, heq, hpT, hde⟩ := iha hs.2 (fun t ht => hss t (List.mem_cons_of_mem a ht)) hmem
          refine ⟨a :: p, d, q, by simp [heq], ?_, hde⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact haT
          · exact hpT t ht'
    obtain ⟨p, d₁, q, hsplit, hpT, hd₁e⟩ := split_first l hl hsubl ⟨d0, hd0, hd0e⟩
    have hsplit_walk : ∀ {y z : V} (a b : List (DirEdge E)),
        IsWalk g y (a ++ b) z → ∃ mid, IsWalk g y a mid ∧ IsWalk g mid b z := by
      intro y z a b hab
      induction a generalizing y with
      | nil => exact ⟨y, rfl, hab⟩
      | cons t ts iha =>
        obtain ⟨mid, hm1, hm2⟩ := iha hab.2
        exact ⟨mid, ⟨hab.1, hm1⟩, hm2⟩
    have hred_split : ∀ (a b : List (DirEdge E)), IsReducedWalk (a ++ b) → IsReducedWalk b := by
      intro a b hab
      induction a with
      | nil => exact hab
      | cons t ts iha =>
        apply iha
        cases ts with
        | nil =>
          cases b with
          | nil => trivial
          | cons b' bs' => exact hab.2
        | cons t' ts' => exact hab.2
    rw [hsplit] at hl hrl
    obtain ⟨v₁, hp_w, hdq_w⟩ := hsplit_walk p (d₁ :: q) hl
    have hr_dq : IsReducedWalk (d₁ :: q) := hred_split p (d₁ :: q) hrl
    have hv₁ : dirSrc g d₁ = v₁ := hdq_w.1
    have hq_w : IsWalk g (dirDst g d₁) q x := hdq_w.2
    have hq_sub : InSubgraph (insert e T) q := fun t ht =>
      hsubl t (by rw [hsplit]; simp [ht])
    by_cases hq_has : ∃ d ∈ q, d.1 = e
    · obtain ⟨m, d₂, r, hqeq, hmT, hd₂e⟩ := split_first q hq_w hq_sub hq_has
      rw [hqeq] at hq_w hr_dq
      obtain ⟨v₂, hm_w, hdr_w⟩ := hsplit_walk m (d₂ :: r) hq_w
      have hv₂ : dirSrc g d₂ = v₂ := hdr_w.1
      by_cases hinv : d₂ = dirInv d₁
      · subst hinv
        have hdst_eq : v₂ = dirDst g d₁ := by rw [← hv₂, dirSrc_inv]
        rw [hdst_eq] at hm_w
        have hm_red : IsReducedWalk m := by
          have hpre : ∀ (a b : List (DirEdge E)), IsReducedWalk (a ++ b) → IsReducedWalk a := by
            intro a b hab
            induction a with
            | nil => trivial
            | cons t ts iha =>
              cases ts with
              | nil => trivial
              | cons t' ts' => exact ⟨hab.1, iha hab.2⟩
          exact hpre m (dirInv d₁ :: r) (by
            cases m with
            | nil => exact hr_dq.2
            | cons _ _ => exact hr_dq.2)
        have hm_nil : m = [] := hf (dirDst g d₁) m hm_w hmT hm_red
        rw [hm_nil] at hr_dq
        exact hr_dq.1 rfl
      · have heq_d : d₂ = d₁ := by
          rcases d₁ with ⟨e₁, b₁⟩
          rcases d₂ with ⟨e₂, b₂⟩
          simp only at hd₁e hd₂e hinv ⊢
          subst hd₁e hd₂e
          cases b₁ <;> cases b₂
          · rfl
          · exact (hinv rfl).elim
          · exact (hinv rfl).elim
          · rfl
        rw [heq_d, hv₁] at hv₂
        rw [← hv₂] at hm_w
        have hreach : ReachableIn g T (dirDst g d₁) (dirSrc g d₁) := by
          rw [hv₁]; exact ⟨m, hm_w, hmT⟩
        cases hb : d₁.2
        · have h1 : dirDst g d₁ = g.src e := by simp [dirDst, hb, hd₁e]
          have h2 : dirSrc g d₁ = g.dst e := by simp [dirSrc, hb, hd₁e]
          rw [h1, h2] at hreach; exact hnot hreach
        · have h1 : dirDst g d₁ = g.dst e := by simp [dirDst, hb, hd₁e]
          have h2 : dirSrc g d₁ = g.src e := by simp [dirSrc, hb, hd₁e]
          rw [h1, h2] at hreach; exact hnot (reachableIn_symm g T hreach)
    · push Not at hq_has
      have hqT : InSubgraph T q := fun t ht =>
        (hq_sub t ht).resolve_left (hq_has t ht)
      have hqp : IsWalk g (dirDst g d₁) (q ++ p) (dirSrc g d₁) := by
        rw [hv₁]; exact isWalk_append g hq_w hp_w
      have hreach : ReachableIn g T (dirDst g d₁) (dirSrc g d₁) :=
        ⟨q ++ p, hqp, inSubgraph_append hqT hpT⟩
      cases hb : d₁.2
      · have h1 : dirDst g d₁ = g.src e := by simp [dirDst, hb, hd₁e]
        have h2 : dirSrc g d₁ = g.dst e := by simp [dirSrc, hb, hd₁e]
        rw [h1, h2] at hreach; exact hnot hreach
      · have h1 : dirDst g d₁ = g.dst e := by simp [dirDst, hb, hd₁e]
        have h2 : dirSrc g d₁ = g.src e := by simp [dirSrc, hb, hd₁e]
        rw [h1, h2] at hreach; exact hnot (reachableIn_symm g T hreach)
  exact aux w u hw hsub hr hhas

/-- Every connected labeled graph has a spanning tree. -/
theorem exists_spanningTree {V E α : Type*} (g : LabeledGraph V E α)
    (hconn : ∀ v : V, ∃ w : List (DirEdge E), IsWalk g g.base w v) :
    ∃ T : Set E, IsSpanningTree g T := by
  obtain ⟨T, hTmax⟩ := zorn_subset {T : Set E | IsForest g T} fun c hcf hchain =>
    ⟨⋃₀ c, isForest_chain_sUnion g c hchain hcf, fun T hT => Set.subset_sUnion_of_mem hT⟩
  refine ⟨T, hTmax.prop, ?_⟩
  intro v
  obtain ⟨w, hw⟩ := hconn v
  -- Every edge of `g` has its endpoints reachable in `T` (else inserting it stays a forest).
  have hedge : ∀ e : E, ReachableIn g T (g.src e) (g.dst e) := by
    intro e
    by_contra hnot
    have hfor : IsForest g (insert e T) := isForest_insert g hTmax.prop hnot
    have hsub : insert e T ⊆ T := hTmax.le_of_ge hfor (Set.subset_insert e T)
    have heT : e ∈ T := hsub (Set.mem_insert e T)
    exact hnot ⟨[(e, true)], ⟨rfl, rfl⟩, fun d hd => by
      simp at hd; subst hd; exact heT⟩
  have hwalk_reach : ∀ {u x : V} (p : List (DirEdge E)), IsWalk g u p x → ReachableIn g T u x := by
    intro u x p hp
    induction p generalizing u with
    | nil => rw [hp]; exact reachableIn_refl g T x
    | cons d ds ih =>
      have hd : ReachableIn g T u (dirDst g d) := by
        rw [← hp.1]
        cases hb : d.2
        · simp only [dirSrc, dirDst, hb, Bool.false_eq_true, ↓reduceIte]
          exact reachableIn_symm g T (hedge d.1)
        · simp only [dirSrc, dirDst, hb, ↓reduceIte]
          exact hedge d.1
      exact reachableIn_trans g T hd (ih hp.2)
  exact hwalk_reach w hw

/-- In a forest, any closed walk in the forest has label `1`. -/
lemma isForest_closedWalk_label_one {V E α : Type*} [DecidableEq E]
    (g : LabeledGraph V E α) {T : Set E} (hf : IsForest g T)
    {u : V} {w : List (DirEdge E)} (hw : IsWalk g u w u) (hsub : InSubgraph T w) :
    walkLabel g w = 1 := by
  have hnil : reduceWalk w = [] :=
    hf u (reduceWalk w) (isWalk_reduceWalk g hw) (inSubgraph_reduceWalk hsub)
      (isReducedWalk_reduceWalk w)
  rw [← walkLabel_reduceWalk g w, hnil]
  rfl

/-! ## Fundamental generators, surjectivity, and folded injectivity -/

/-- The spanning-tree homomorphism `FreeGroup {e // e ∉ T} →* FreeGroup α` mapping each
non-tree edge `e` to `p(src e) * label(e) * p(dst e)⁻¹`. -/
def treeFundHom {V E α : Type*} (g : LabeledGraph V E α) (T : Set E)
    (p : V → List (DirEdge E)) : FreeGroup {e : E // e ∉ T} →* FreeGroup α :=
  FreeGroup.lift fun e =>
    walkLabel g (p (g.src e.1)) * FreeGroup.of (g.label e.1) * (walkLabel g (p (g.dst e.1)))⁻¹

lemma treeFundHom_step {V E α : Type*} (g : LabeledGraph V E α) {T : Set E}
    (hf : IsForest g T) (p : V → List (DirEdge E))
    (hp : ∀ v, IsWalk g g.base (p v) v ∧ InSubgraph T (p v))
    [DecidableEq E] [DecidablePred (· ∈ T)] (d : DirEdge E) :
    walkLabel g (p (dirSrc g d)) * dirLabel g d * (walkLabel g (p (dirDst g d)))⁻¹ =
      treeFundHom g T p (FreeGroup.mk (nonTreeProj T [d])) := by
  by_cases hT : d.1 ∈ T
  · simp only [nonTreeProj, hT, ↓reduceDIte]
    have hclosed : IsWalk g g.base (p (dirSrc g d) ++ [d] ++ walkRev (p (dirDst g d))) g.base :=
      isWalk_append g (isWalk_append g (hp (dirSrc g d)).1 (isWalk_singleton g d))
        (isWalk_rev g (hp (dirDst g d)).1)
    have hsub : InSubgraph T (p (dirSrc g d) ++ [d] ++ walkRev (p (dirDst g d))) :=
      inSubgraph_append (inSubgraph_append (hp (dirSrc g d)).2
        (fun x hx => by simp at hx; subst hx; exact hT))
        (inSubgraph_rev (hp (dirDst g d)).2)
    have := isForest_closedWalk_label_one g hf hclosed hsub
    change walkLabel g (p (dirSrc g d) ++ [d] ++ walkRev (p (dirDst g d))) = 1 at this
    rw [walkLabel_append, walkLabel_append, walkLabel_rev] at this
    rw [show FreeGroup.mk ([] : List ({e : E // e ∉ T} × Bool)) = 1 from FreeGroup.one_eq_mk.symm, map_one]
    simpa [walkLabel, mul_assoc] using this
  · simp only [nonTreeProj, hT, ↓reduceDIte]
    cases hb : d.2
    · simp only [dirSrc, dirDst, dirLabel, hb, Bool.false_eq_true, ↓reduceIte,
        freeGroup_mk_eq_prod, List.map_singleton, List.prod_singleton, map_inv,
        treeFundHom, FreeGroup.lift_apply_of, mul_inv_rev, inv_inv, mul_assoc]
    · simp only [dirSrc, dirDst, dirLabel, hb, ↓reduceIte,
        freeGroup_mk_eq_prod, List.map_singleton, List.prod_singleton,
        treeFundHom, FreeGroup.lift_apply_of, mul_assoc]

/-- Telescoping: for any walk `w` from `u` to `v`, `p(u) * label(w) * p(v)⁻¹` equals
`treeFundHom` applied to the non-tree projection of `w`. -/
lemma treeFundHom_walk {V E α : Type*} (g : LabeledGraph V E α) {T : Set E}
    (hf : IsForest g T) (p : V → List (DirEdge E))
    (hp : ∀ v, IsWalk g g.base (p v) v ∧ InSubgraph T (p v))
    [DecidableEq E] [DecidablePred (· ∈ T)]
    {u v : V} {w : List (DirEdge E)} (hw : IsWalk g u w v) :
    walkLabel g (p u) * walkLabel g w * (walkLabel g (p v))⁻¹ =
      treeFundHom g T p (FreeGroup.mk (nonTreeProj T w)) := by
  induction w generalizing u with
  | nil =>
    rw [hw]
    simp [walkLabel, nonTreeProj, show FreeGroup.mk ([] : List ({e : E // e ∉ T} × Bool)) = 1 from FreeGroup.one_eq_mk.symm]
  | cons d ds ih =>
    have hstep := treeFundHom_step g hf p hp d
    have hrest := ih hw.2
    rw [← hw.1]
    have hsplit : walkLabel g (p (dirSrc g d)) * walkLabel g (d :: ds) * (walkLabel g (p v))⁻¹ =
        (walkLabel g (p (dirSrc g d)) * dirLabel g d * (walkLabel g (p (dirDst g d)))⁻¹) *
        (walkLabel g (p (dirDst g d)) * walkLabel g ds * (walkLabel g (p v))⁻¹) := by
      simp [walkLabel, mul_assoc]
    rw [hsplit, hstep, hrest, ← map_mul]
    congr 1
    rw [show d :: ds = [d] ++ ds from rfl, nonTreeProj_append,
      freeGroup_mk_eq_prod (nonTreeProj T [d] ++ nonTreeProj T ds),
      List.map_append, List.prod_append,
      ← freeGroup_mk_eq_prod (nonTreeProj T [d]),
      ← freeGroup_mk_eq_prod (nonTreeProj T ds)]

/-- Expand a list of non-tree edge steps into a closed walk at `g.base` using `p`. -/
def expandNonTree {V E α : Type*} (g : LabeledGraph V E α) (T : Set E)
    (p : V → List (DirEdge E)) : List ({e : E // e ∉ T} × Bool) → List (DirEdge E)
  | [] => []
  | (e, b) :: rest =>
    p (dirSrc g (e.1, b)) ++ [(e.1, b)] ++ walkRev (p (dirDst g (e.1, b))) ++
      expandNonTree g T p rest

lemma isWalk_expandNonTree {V E α : Type*} (g : LabeledGraph V E α) {T : Set E}
    (p : V → List (DirEdge E))
    (hp : ∀ v, IsWalk g g.base (p v) v ∧ InSubgraph T (p v))
    (l : List ({e : E // e ∉ T} × Bool)) :
    IsWalk g g.base (expandNonTree g T p l) g.base := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨e, b⟩
    simp only [expandNonTree]
    refine isWalk_append g ?_ ih
    exact isWalk_append g (isWalk_append g (hp _).1 (isWalk_singleton g (e.1, b)))
      (isWalk_rev g (hp _).1)

lemma walkLabel_expandNonTree {V E α : Type*} (g : LabeledGraph V E α) {T : Set E}
    (p : V → List (DirEdge E)) (l : List ({e : E // e ∉ T} × Bool)) :
    walkLabel g (expandNonTree g T p l) = treeFundHom g T p (FreeGroup.mk l) := by
  induction l with
  | nil =>
    simp [expandNonTree, walkLabel,
      show FreeGroup.mk ([] : List ({e : E // e ∉ T} × Bool)) = 1 from FreeGroup.one_eq_mk.symm]
  | cons x xs ih =>
    rcases x with ⟨e, b⟩
    simp only [expandNonTree, walkLabel_append, walkLabel_rev, ih]
    have hhead : walkLabel g (p (dirSrc g (e.1, b))) * walkLabel g [(e.1, b)] *
        (walkLabel g (p (dirDst g (e.1, b))))⁻¹ =
        treeFundHom g T p (if b then FreeGroup.of e else (FreeGroup.of e)⁻¹) := by
      cases b <;> simp [dirSrc, dirDst, walkLabel, dirLabel, treeFundHom, mul_inv_rev, mul_assoc]
    rw [hhead, ← map_mul, ← freeGroup_mk_cons]

lemma nonTreeProj_expandNonTree {V E α : Type*} [DecidableEq E] (g : LabeledGraph V E α)
    {T : Set E} [DecidablePred (· ∈ T)] (p : V → List (DirEdge E))
    (hp : ∀ v, IsWalk g g.base (p v) v ∧ InSubgraph T (p v))
    (l : List ({e : E // e ∉ T} × Bool)) :
    nonTreeProj T (expandNonTree g T p l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨e, b⟩
    simp only [expandNonTree, nonTreeProj_append, ih,
      nonTreeProj_inSubgraph T (hp _).2,
      nonTreeProj_inSubgraph T (inSubgraph_rev (hp _).2),
      List.nil_append, List.append_nil]
    simp [nonTreeProj, e.2]

/-- Spanning-tree theorem: for any spanning tree `T` of a connected graph `g` with
`p base = []`, the range of `treeFundHom g T p` equals `closedWalkSubgroup g`. -/
theorem range_treeFundHom_eq_closedWalkSubgroup {V E α : Type*} (g : LabeledGraph V E α)
    {T : Set E} (hf : IsForest g T) (p : V → List (DirEdge E))
    (hp : ∀ v, IsWalk g g.base (p v) v ∧ InSubgraph T (p v))
    (hbase : p g.base = []) :
    (treeFundHom g T p).range = closedWalkSubgroup g := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨l, _, rfl⟩ := exists_noBacktrack_mk x
    rw [← walkLabel_expandNonTree g p l]
    exact Subgroup.subset_closure ⟨expandNonTree g T p l, isWalk_expandNonTree g p hp l, rfl⟩
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have h := treeFundHom_walk g hf p hp hw
    rw [hbase] at h
    simp only [walkLabel, List.map_nil, List.prod_nil, one_mul, inv_one, mul_one] at h
    exact ⟨FreeGroup.mk (nonTreeProj T w), h.symm⟩

/-- In a folded graph, `treeFundHom g T p` is injective. -/
theorem treeFundHom_injective_of_isFolded {V E α : Type*} (g : LabeledGraph V E α)
    (hfold : IsFolded g) {T : Set E} (p : V → List (DirEdge E))
    (hp : ∀ v, IsWalk g g.base (p v) v ∧ InSubgraph T (p v)) :
    Function.Injective (treeFundHom g T p) := by
  classical
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨l, hl, rfl⟩ := exists_noBacktrack_mk x
  by_contra hne
  have hlne : l ≠ [] := fun h => hne (by rw [h, FreeGroup.one_eq_mk])
  let w := expandNonTree g T p l
  let w' := reduceWalk w
  have hw'_walk : IsWalk g g.base w' g.base := isWalk_reduceWalk g (isWalk_expandNonTree g p hp l)
  have hw'_red : IsReducedWalk w' := isReducedWalk_reduceWalk w
  have hw'_lbl : walkLabel g w' = 1 := by
    rw [walkLabel_reduceWalk, walkLabel_expandNonTree, hx]
  have hw'_ne : w' ≠ [] := by
    intro hnil
    have h1 : FreeGroup.mk (nonTreeProj T w') = FreeGroup.mk (nonTreeProj T w) :=
      nonTreeProj_reduceWalk_mk T w
    rw [hnil, nonTreeProj_expandNonTree g p hp l] at h1
    exact noBacktrack_mk_ne_one hl hlne h1.symm
  exact isFolded_reducedWalk_ne_one g hfold hw'_walk hw'_red hw'_ne hw'_lbl

/-- For any folded connected graph `g` with spanning tree `T` and `p base = []`,
`closedWalkSubgroup g ≃* FreeGroup {e : E // e ∉ T}`. -/
noncomputable def closedWalkSubgroupEquivOfFolded {V E α : Type*} (g : LabeledGraph V E α)
    (hfold : IsFolded g) {T : Set E} (hf : IsForest g T) (p : V → List (DirEdge E))
    (hp : ∀ v, IsWalk g g.base (p v) v ∧ InSubgraph T (p v))
    (hbase : p g.base = []) :
    FreeGroup {e : E // e ∉ T} ≃* closedWalkSubgroup g :=
  (MulEquiv.ofBijective (treeFundHom g T p).rangeRestrict
    ⟨fun _ _ h => treeFundHom_injective_of_isFolded g hfold p hp (congrArg Subtype.val h),
     (treeFundHom g T p).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (range_treeFundHom_eq_closedWalkSubgroup g hf p hp hbase))

/-! ## Directed loops generate the closed-walk subgroup in strongly connected graphs -/

/-- In a strongly connected graph, `dirLoopSubgroup g = closedWalkSubgroup g`. -/
theorem dirLoopSubgroup_eq_closedWalkSubgroup {V E α : Type*} (g : LabeledGraph V E α)
    (hsc : IsStronglyConnected g) :
    dirLoopSubgroup g = closedWalkSubgroup g := by
  classical
  apply le_antisymm
  · refine Subgroup.closure_mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.1, rfl⟩
  · have hchoose : ∀ v : V, ∃ p q : List (DirEdge E),
        IsDirWalk g g.base p v ∧ IsDirWalk g v q g.base := fun v => by
      obtain ⟨p, hp⟩ := hsc g.base v
      obtain ⟨q, hq⟩ := hsc v g.base
      exact ⟨p, q, hp, hq⟩
    choose p q hp hq using hchoose
    have hp0 : ∀ v : V, IsDirWalk g g.base (if v = g.base then [] else p v) v := fun v => by
      split_ifs with h
      · subst h; exact ⟨rfl, fun _ h => by simp at h⟩
      · exact hp v
    have hq0 : ∀ v : V, IsDirWalk g v (if v = g.base then [] else q v) g.base := fun v => by
      split_ifs with h
      · subst h; exact ⟨rfl, fun _ h => by simp at h⟩
      · exact hq v
    let p' : V → List (DirEdge E) := fun v => if v = g.base then [] else p v
    let q' : V → List (DirEdge E) := fun v => if v = g.base then [] else q v
    have hstep : ∀ d : DirEdge E,
        walkLabel g (p' (dirSrc g d)) * dirLabel g d * (walkLabel g (p' (dirDst g d)))⁻¹ ∈
          dirLoopSubgroup g := by
      intro d
      cases hb : d.2
      · -- backward step: inverse of forward step
        have hfwd : walkLabel g (p' (g.src d.1)) * FreeGroup.of (g.label d.1) *
            (walkLabel g (p' (g.dst d.1)))⁻¹ ∈ dirLoopSubgroup g := by
          have hloop1 : IsDirWalk g g.base (p' (g.src d.1) ++ [(d.1, true)] ++ q' (g.dst d.1)) g.base :=
            isDirWalk_append g (isDirWalk_append g (hp0 _)
              ⟨isWalk_singleton g (d.1, true), fun x hx => by simp at hx; subst hx; rfl⟩)
              (hq0 _)
          have hloop2 : IsDirWalk g g.base (p' (g.dst d.1) ++ q' (g.dst d.1)) g.base :=
            isDirWalk_append g (hp0 _) (hq0 _)
          have h1 : walkLabel g (p' (g.src d.1) ++ [(d.1, true)] ++ q' (g.dst d.1)) ∈
              dirLoopSubgroup g := Subgroup.subset_closure ⟨_, hloop1, rfl⟩
          have h2 : (walkLabel g (p' (g.dst d.1) ++ q' (g.dst d.1)))⁻¹ ∈
              dirLoopSubgroup g := Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, hloop2, rfl⟩)
          have hmul := Subgroup.mul_mem (dirLoopSubgroup g) h1 h2
          convert hmul using 1
          simp [walkLabel, dirLabel, mul_assoc]
        have hinv := Subgroup.inv_mem (dirLoopSubgroup g) hfwd
        convert hinv using 1
        simp [dirSrc, dirDst, dirLabel, hb]; group
      · have hloop1 : IsDirWalk g g.base (p' (g.src d.1) ++ [(d.1, true)] ++ q' (g.dst d.1)) g.base :=
          isDirWalk_append g (isDirWalk_append g (hp0 _)
            ⟨isWalk_singleton g (d.1, true), fun x hx => by simp at hx; subst hx; rfl⟩)
            (hq0 _)
        have hloop2 : IsDirWalk g g.base (p' (g.dst d.1) ++ q' (g.dst d.1)) g.base :=
          isDirWalk_append g (hp0 _) (hq0 _)
        have h1 : walkLabel g (p' (g.src d.1) ++ [(d.1, true)] ++ q' (g.dst d.1)) ∈
            dirLoopSubgroup g := Subgroup.subset_closure ⟨_, hloop1, rfl⟩
        have h2 : (walkLabel g (p' (g.dst d.1) ++ q' (g.dst d.1)))⁻¹ ∈
            dirLoopSubgroup g := Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, hloop2, rfl⟩)
        have hmul := Subgroup.mul_mem (dirLoopSubgroup g) h1 h2
        convert hmul using 1
        simp [dirSrc, dirDst, walkLabel, dirLabel, hb, mul_assoc]
    have htele : ∀ {u v : V} (w : List (DirEdge E)), IsWalk g u w v →
        walkLabel g (p' u) * walkLabel g w * (walkLabel g (p' v))⁻¹ ∈ dirLoopSubgroup g := by
      intro u v w hw
      induction w generalizing u with
      | nil =>
        rw [hw]; simp [walkLabel]
      | cons d ds ih =>
        rw [← hw.1]
        have hsplit : walkLabel g (p' (dirSrc g d)) * walkLabel g (d :: ds) *
            (walkLabel g (p' v))⁻¹ =
            (walkLabel g (p' (dirSrc g d)) * dirLabel g d * (walkLabel g (p' (dirDst g d)))⁻¹) *
            (walkLabel g (p' (dirDst g d)) * walkLabel g ds * (walkLabel g (p' v))⁻¹) := by
          simp [walkLabel, mul_assoc]
        rw [hsplit]
        exact Subgroup.mul_mem _ (hstep d) (ih hw.2)
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have := htele w hw
    simpa [p', walkLabel] using this

/-! ## Finite spanning tree edge count: `|T| + 1 = |V|` -/

/-- For a finite connected graph with a spanning tree `T`, `T` has `|V| - 1` edges
and the non-tree edges number `|E| + 1 - |V|`. -/
theorem finite_spanningTree_card {V E α : Type*} [Fintype V] [Fintype E]
    (g : LabeledGraph V E α) {T : Set E} [DecidablePred (· ∈ T)]
    (hT : IsSpanningTree g T) :
    (Finset.univ.filter (· ∈ T)).card + 1 = Fintype.card V ∧
    Fintype.card {e : E // e ∉ T} = Fintype.card E + 1 - Fintype.card V := by
  classical
  -- Grow a connected vertex set `S : Finset V` containing `g.base` and its tree edges `T_S`
  -- starting from `{g.base}` (0 edges, 1 vertex). At each step add one tree edge crossing `(S, Sᶜ)`.
  let Tfin : Finset E := Finset.univ.filter (· ∈ T)
  have hno_extra : ∀ (S : Finset V) (F : Finset E),
      F ⊆ Tfin →
      g.base ∈ S →
      (∀ e ∈ F, g.src e ∈ S ∧ g.dst e ∈ S) →
      (∀ v ∈ S, ∃ w : List (DirEdge E), IsWalk g g.base w v ∧ ∀ d ∈ w, d.1 ∈ F) →
      F.card + 1 = S.card →
      (S = Finset.univ ∧ F = Tfin) ∨
      ∃ e ∈ Tfin \ F, (g.src e ∈ S ∧ g.dst e ∉ S) ∨ (g.dst e ∈ S ∧ g.src e ∉ S) := by
    intro S F hFT hbase hclosed hreach hcard
    by_cases hfull : S = Finset.univ
    · left
      refine ⟨hfull, Finset.Subset.antisymm hFT ?_⟩
      intro e he
      by_contra hnot
      -- Both endpoints are in `S`, hence connected by a walk in `F`.
      obtain ⟨w₁, hw₁, hs₁⟩ := hreach (g.src e) (hfull ▸ Finset.mem_univ _)
      obtain ⟨w₂, hw₂, hs₂⟩ := hreach (g.dst e) (hfull ▸ Finset.mem_univ _)
      let loop := reduceWalk ([(e, true)] ++ walkRev w₂ ++ w₁)
      have hlw : IsWalk g (g.src e) loop (g.src e) :=
        isWalk_reduceWalk g (isWalk_append g
          (isWalk_append g (isWalk_singleton g (e, true)) (isWalk_rev g hw₂)) hw₁)
      have hlsub : InSubgraph T loop := inSubgraph_reduceWalk <| by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · rcases List.mem_append.mp h1 with h11 | h12
          · simp at h11; subst h11; exact (Finset.mem_filter.mp he).2
          · exact (Finset.mem_filter.mp (hFT (by
              simp only [walkRev, List.mem_reverse, List.mem_map] at h12
              obtain ⟨x, hx, hxd⟩ := h12
              have : d.1 = x.1 := by rw [← hxd]; rfl
              rw [this]; exact hs₂ x hx))).2
        · exact (Finset.mem_filter.mp (hFT (hs₁ d h2))).2
      have hnil := hT.1 (g.src e) loop hlw hlsub (isReducedWalk_reduceWalk _)
      -- Check that `e` occurs exactly once in `[(e,true)] ++ walkRev w₂ ++ w₁`, so cannot cancel!
      have hcnt : ∀ (l : List (DirEdge E)), (∀ d ∈ l, d.1 ≠ e) →
          (reduceWalk ([(e, true)] ++ l)).any (fun d => d.1 == e) = true := by
        intro l hl
        have hstep_any : ∀ (x : List (DirEdge E)), (∀ d ∈ x, d.1 ≠ e) →
            (redWalkCons (e, true) x).any (fun d => d.1 == e) = true := by
          intro x hx
          cases x with
          | nil => simp [redWalkCons]
          | cons d ds =>
            have hne : d ≠ dirInv (e, true) := fun heq =>
              hx d (List.mem_cons_self ..) (by rw [heq]; rfl)
            simp [redWalkCons, hne]
        refine hstep_any (reduceWalk l) fun d hd => ?_
        have hno_mem : ∀ (m : List (DirEdge E)), (∀ t ∈ m, t.1 ≠ e) →
            ∀ t ∈ reduceWalk m, t.1 ≠ e := by
          intro m hm
          induction m with
          | nil => intro t ht; simp [reduceWalk] at ht
          | cons a as iha =>
            have hrec := iha (fun t ht => hm t (List.mem_cons_of_mem a ht))
            cases hr : reduceWalk as with
            | nil =>
              intro t ht
              simp [reduceWalk, hr, redWalkCons] at ht; rw [ht]
              exact hm a (List.mem_cons_self ..)
            | cons b bs =>
              rw [hr] at hrec
              intro t ht
              simp only [reduceWalk, hr, redWalkCons] at ht
              split_ifs at ht
              · exact hrec t (List.mem_cons_of_mem b ht)
              · rcases List.mem_cons.mp ht with rfl | ht'
                · exact hm t (List.mem_cons_self ..)
                · exact hrec t ht'
        exact hno_mem l hl d hd
      have hno_e : ∀ d ∈ walkRev w₂ ++ w₁, d.1 ≠ e := by
        intro d hd heq
        rcases List.mem_append.mp hd with h1 | h2
        · simp only [walkRev, List.mem_reverse, List.mem_map] at h1
          obtain ⟨x, hx, rfl⟩ := h1
          exact hnot (heq ▸ hs₂ x hx)
        · exact hnot (heq ▸ hs₁ d h2)
      have hany := hcnt (walkRev w₂ ++ w₁) hno_e
      have hloop_eq : loop = reduceWalk ([(e, true)] ++ (walkRev w₂ ++ w₁)) := by
        simp [loop]
      rw [← hloop_eq, hnil] at hany
      simp at hany
    · right
      have hex : ∃ v : V, v ∉ S := by
        by_contra hall; push Not at hall
        exact hfull (Finset.eq_univ_of_forall hall)
      obtain ⟨v, hv⟩ := hex
      obtain ⟨w, hw, hsubw⟩ := hT.2 v
      -- Find the first step in `w` leaving `S`
      have hcross : ∀ {u : V} (l : List (DirEdge E)),
          IsWalk g u l v → InSubgraph T l → u ∈ S →
          ∃ d ∈ l, dirSrc g d ∈ S ∧ dirDst g d ∉ S := by
        intro u l hl hsubl hu
        induction l generalizing u with
        | nil => rw [hl] at hu; exact (hv hu).elim
        | cons d ds ih =>
          by_cases hd : dirDst g d ∈ S
          · obtain ⟨d', hd', h1, h2⟩ := ih hl.2 (fun x hx => hsubl x (List.mem_cons_of_mem d hx)) hd
            exact ⟨d', List.mem_cons_of_mem d hd', h1, h2⟩
          · exact ⟨d, List.mem_cons_self .., hl.1 ▸ hu, hd⟩
      obtain ⟨d, hd, hsrc, hdst⟩ := hcross w hw hsubw hbase
      have hdT : d.1 ∈ Tfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubw d hd⟩
      have hdnotF : d.1 ∉ F := fun hF => by
        obtain ⟨hs, ht⟩ := hclosed d.1 hF
        cases hb : d.2
        · simp [dirDst, hb] at hdst; exact hdst hs
        · simp [dirDst, hb] at hdst; exact hdst ht
      refine ⟨d.1, Finset.mem_sdiff.mpr ⟨hdT, hdnotF⟩, ?_⟩
      cases hb : d.2
      · right; simpa [dirSrc, dirDst, hb] using And.intro hsrc hdst
      · left; simpa [dirSrc, dirDst, hb] using And.intro hsrc hdst
  -- Induct on `Fintype.card V - S.card`
  have grow : ∀ k : ℕ, ∀ (S : Finset V) (F : Finset E),
      Fintype.card V - S.card = k →
      F ⊆ Tfin →
      g.base ∈ S →
      (∀ e ∈ F, g.src e ∈ S ∧ g.dst e ∈ S) →
      (∀ v ∈ S, ∃ w : List (DirEdge E), IsWalk g g.base w v ∧ ∀ d ∈ w, d.1 ∈ F) →
      F.card + 1 = S.card →
      Tfin.card + 1 = Fintype.card V := by
    intro k
    induction k with
    | zero =>
      intro S F hk hFT hbase hclosed hreach hcard
      have hSuniv : S = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
        omega
      rcases hno_extra S F hFT hbase hclosed hreach hcard with ⟨_, hFeq⟩ | ⟨e, he, hcross⟩
      · rw [← hFeq, hcard, hSuniv, Finset.card_univ]
      · simp [hSuniv] at hcross
    | succ k ih =>
      intro S F hk hFT hbase hclosed hreach hcard
      rcases hno_extra S F hFT hbase hclosed hreach hcard with ⟨hSuniv, _⟩ | ⟨e, he, hcross⟩
      · rw [hSuniv, Finset.card_univ] at hk; omega
      · obtain ⟨heT, henotF⟩ := Finset.mem_sdiff.mp he
        let vnew := if g.src e ∈ S then g.dst e else g.src e
        have hvnew : vnew ∉ S := by
          rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [vnew, h1, h2]
          · simp [vnew, h2]
        let S' := insert vnew S
        let F' := insert e F
        have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hvnew
        have hF'card : F'.card = F.card + 1 := Finset.card_insert_of_notMem henotF
        refine ih S' F' (by omega)
          (Finset.insert_subset heT hFT)
          (Finset.mem_insert_of_mem hbase)
          (fun e' he' => by
            rcases Finset.mem_insert.mp he' with rfl | hF'
            · rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨Finset.mem_insert_of_mem h1, by simp [S', vnew, h1]⟩
              · exact ⟨by simp [S', vnew, h2], Finset.mem_insert_of_mem h1⟩
            · obtain ⟨h1, h2⟩ := hclosed e' hF'
              exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩)
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvS
            · rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · obtain ⟨w, hw, hsw⟩ := hreach (g.src e) h1
                refine ⟨w ++ [(e, true)], ?_, fun d hd => ?_⟩
                · simpa [vnew, h1, dirSrc, dirDst] using isWalk_append g hw (isWalk_singleton g (e, true))
                · rcases List.mem_append.mp hd with h | h
                  · exact Finset.mem_insert_of_mem (hsw d h)
                  · simp at h; rw [h]; exact Finset.mem_insert_self ..
              · obtain ⟨w, hw, hsw⟩ := hreach (g.dst e) h1
                refine ⟨w ++ [(e, false)], ?_, fun d hd => ?_⟩
                · simpa [vnew, h2, dirSrc, dirDst] using isWalk_append g hw (isWalk_singleton g (e, false))
                · rcases List.mem_append.mp hd with h | h
                  · exact Finset.mem_insert_of_mem (hsw d h)
                  · simp at h; rw [h]; exact Finset.mem_insert_self ..
            · obtain ⟨w, hw, hsw⟩ := hreach v hvS
              exact ⟨w, hw, fun d hd => Finset.mem_insert_of_mem (hsw d hd)⟩)
          (by omega)
  have hTcard : Tfin.card + 1 = Fintype.card V :=
    grow (Fintype.card V - 1) {g.base} ∅ (by simp) (Finset.empty_subset _)
      (Finset.mem_singleton_self _) (fun _ h => by simp at h)
      (fun v hv => by
        rw [Finset.mem_singleton.mp hv]; exact ⟨[], rfl, fun _ h => by simp at h⟩)
      (by simp)
  refine ⟨hTcard, ?_⟩
  have hsplit : Fintype.card {e : E // e ∉ T} + Tfin.card = Fintype.card E := by
    have h1 : Fintype.card {e : E // e ∉ T} = (Finset.univ.filter (fun e : E => e ∉ T)).card :=
      Fintype.card_subtype (· ∉ T)
    have h2 : Tfin.card = (Finset.univ.filter (fun e : E => e ∈ T)).card := rfl
    rw [h1, h2, add_comm]
    exact Finset.card_filter_add_card_filter_not (· ∈ T)
  omega

/-! ## Right coset graph of a subgroup of a free group -/

/-- Equivalence relation for right cosets `Kx = Ky ↔ x * y⁻¹ ∈ K`. -/
def rightCosetSetoid {G : Type*} [Group G] (K : Subgroup G) : Setoid G where
  r x y := x * y⁻¹ ∈ K
  iseqv :=
    ⟨fun x => by simp,
     fun h => by simpa [mul_inv_rev] using K.inv_mem h,
     fun h₁ h₂ => by
       have := K.mul_mem h₁ h₂
       simpa [mul_assoc] using this⟩

/-- Type of right cosets `K \ G`. -/
abbrev RightCoset {G : Type*} [Group G] (K : Subgroup G) := Quotient (rightCosetSetoid K)

/-- Right multiplication on right cosets. -/
def rightCosetMul {G : Type*} [Group G] (K : Subgroup G) (c : RightCoset K) (g : G) :
    RightCoset K :=
  Quotient.liftOn c (fun x => Quotient.mk (rightCosetSetoid K) (x * g)) fun x y h =>
    Quotient.sound (show (x * g) * (y * g)⁻¹ ∈ K by
      have h' : x * y⁻¹ ∈ K := h
      simpa [mul_inv_rev, mul_assoc] using h')

/-- Base coset `K * 1`. -/
def rightCosetOne {G : Type*} [Group G] (K : Subgroup G) : RightCoset K :=
  Quotient.mk (rightCosetSetoid K) 1

lemma rightCosetMul_one {G : Type*} [Group G] (K : Subgroup G) (c : RightCoset K) :
    rightCosetMul K c 1 = c :=
  Quotient.inductionOn c fun x => by simp [rightCosetMul]

lemma rightCosetMul_mul {G : Type*} [Group G] (K : Subgroup G) (c : RightCoset K) (g h : G) :
    rightCosetMul K (rightCosetMul K c g) h = rightCosetMul K c (g * h) :=
  Quotient.inductionOn c fun x => by simp [rightCosetMul, mul_assoc]

lemma rightCosetMul_mk {G : Type*} [Group G] (K : Subgroup G) (x g : G) :
    rightCosetMul K (Quotient.mk (rightCosetSetoid K) x) g =
      Quotient.mk (rightCosetSetoid K) (x * g) := rfl

lemma rightCoset_eq_one_iff {G : Type*} [Group G] (K : Subgroup G) (x : G) :
    Quotient.mk (rightCosetSetoid K) x = rightCosetOne K ↔ x ∈ K := by
  rw [rightCosetOne, Quotient.eq]
  change x * 1⁻¹ ∈ K ↔ x ∈ K
  simp

/-- The right Schreier coset graph of `K ≤ FreeGroup α`. -/
def rightCosetGraph {α : Type*} (K : Subgroup (FreeGroup α)) :
    LabeledGraph (RightCoset K) (RightCoset K × α) α where
  src e := e.1
  dst e := rightCosetMul K e.1 (FreeGroup.of e.2)
  label e := e.2
  base := rightCosetOne K

lemma rightCosetGraph_isFolded {α : Type*} (K : Subgroup (FreeGroup α)) :
    IsFolded (rightCosetGraph K) := by
  constructor
  · rintro ⟨c₁, a₁⟩ ⟨c₂, a₂⟩ hs hl
    exact Prod.ext hs hl
  · rintro ⟨c₁, a₁⟩ ⟨c₂, a₂⟩ hd hl
    change a₁ = a₂ at hl; subst hl
    refine Prod.ext ?_ rfl
    have h := congrArg (fun c => rightCosetMul K c (FreeGroup.of a₁)⁻¹) hd
    simpa [rightCosetGraph, rightCosetMul_mul, rightCosetMul_one] using h

lemma rightCosetGraph_walk_endpoint {α : Type*} (K : Subgroup (FreeGroup α))
    {c₁ c₂ : RightCoset K} {w : List (DirEdge (RightCoset K × α))}
    (hw : IsWalk (rightCosetGraph K) c₁ w c₂) :
    rightCosetMul K c₁ (walkLabel (rightCosetGraph K) w) = c₂ := by
  induction w generalizing c₁ with
  | nil => rw [hw]; simp [walkLabel, rightCosetMul_one]
  | cons d ds ih =>
    simp only [walkLabel, List.map_cons, List.prod_cons, ← rightCosetMul_mul]
    have hstep : rightCosetMul K c₁ (dirLabel (rightCosetGraph K) d) =
        dirDst (rightCosetGraph K) d := by
      rw [← hw.1]
      rcases d with ⟨⟨c, a⟩, b⟩
      cases b
      · simp [dirSrc, dirDst, dirLabel, rightCosetGraph, rightCosetMul_mul, rightCosetMul_one]
      · simp [dirSrc, dirDst, dirLabel, rightCosetGraph]
    rw [hstep]
    exact ih hw.2

lemma rightCosetGraph_exists_walk {α : Type*} (K : Subgroup (FreeGroup α))
    (c : RightCoset K) (g : FreeGroup α) :
    ∃ w : List (DirEdge (RightCoset K × α)),
      IsWalk (rightCosetGraph K) c w (rightCosetMul K c g) ∧
      walkLabel (rightCosetGraph K) w = g := by
  obtain ⟨l, _, rfl⟩ := exists_noBacktrack_mk g
  clear * -
  induction l generalizing c with
  | nil =>
    exact ⟨[], by simp [IsWalk, rightCosetMul_one,
      show FreeGroup.mk ([] : List (α × Bool)) = 1 from FreeGroup.one_eq_mk.symm],
      by simp [walkLabel, FreeGroup.one_eq_mk]⟩
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    let c' := rightCosetMul K c (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹)
    let d : DirEdge (RightCoset K × α) :=
      if b then ((c, a), true) else ((c', a), false)
    have hd_src : dirSrc (rightCosetGraph K) d = c := by
      cases b <;> simp [d, dirSrc, rightCosetGraph, c', rightCosetMul_mul, rightCosetMul_one]
    have hd_dst : dirDst (rightCosetGraph K) d = c' := by
      cases b <;> simp [d, dirDst, rightCosetGraph, c']
    have hd_lbl : dirLabel (rightCosetGraph K) d =
        (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) := by
      cases b <;> simp [d, dirLabel, rightCosetGraph]
    obtain ⟨w, hw, hwl⟩ := ih c'
    refine ⟨d :: w, ⟨hd_src, by rw [hd_dst, freeGroup_mk_cons, ← rightCosetMul_mul]; exact hw⟩, ?_⟩
    rw [freeGroup_mk_cons]; simp only [walkLabel, List.map_cons, List.prod_cons, hd_lbl]
    change (if b = true then FreeGroup.of a else (FreeGroup.of a)⁻¹) *
      walkLabel (rightCosetGraph K) w = _
    rw [hwl]

lemma rightCosetGraph_connected {α : Type*} (K : Subgroup (FreeGroup α))
    (c : RightCoset K) :
    ∃ w : List (DirEdge (RightCoset K × α)),
      IsWalk (rightCosetGraph K) (rightCosetGraph K).base w c := by
  refine Quotient.inductionOn c fun x => ?_
  obtain ⟨w, hw, _⟩ := rightCosetGraph_exists_walk K (rightCosetOne K) x
  have h1 : rightCosetMul K (rightCosetOne K) x = Quotient.mk (rightCosetSetoid K) x := by
    rw [rightCosetOne, rightCosetMul_mk, one_mul]
  exact ⟨w, h1 ▸ hw⟩

lemma rightCosetGraph_closedWalkSubgroup {α : Type*} (K : Subgroup (FreeGroup α)) :
    closedWalkSubgroup (rightCosetGraph K) = K := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have := rightCosetGraph_walk_endpoint K hw
    change rightCosetMul K (rightCosetOne K) (walkLabel (rightCosetGraph K) w) =
      rightCosetOne K at this
    rw [rightCosetOne, rightCosetMul_mk, one_mul] at this
    exact (rightCoset_eq_one_iff K _).mp this
  · intro x hx
    obtain ⟨w, hw, hwl⟩ := rightCosetGraph_exists_walk K (rightCosetOne K) x
    have hend : rightCosetMul K (rightCosetOne K) x = rightCosetOne K := by
      rw [rightCosetOne, rightCosetMul_mk, one_mul]
      exact (rightCoset_eq_one_iff K x).mpr hx
    rw [hend] at hw
    exact Subgroup.subset_closure ⟨w, hw, hwl⟩

/-- **Nielsen–Schreier theorem**: every subgroup of a free group is free. -/
theorem subgroup_is_free {α : Type*} (K : Subgroup (FreeGroup α)) :
    ∃ B : Set K, Nonempty (K ≃* FreeGroup B) := by
  classical
  let g := rightCosetGraph K
  obtain ⟨T, hforest, hreach⟩ := exists_spanningTree g (rightCosetGraph_connected K)
  choose p hp using hreach
  let p' : RightCoset K → List (DirEdge (RightCoset K × α)) :=
    fun v => if v = g.base then [] else p v
  have hp' : ∀ v, IsWalk g g.base (p' v) v ∧ InSubgraph T (p' v) := fun v => by
    dsimp [p']
    split_ifs with h
    · subst h; exact ⟨rfl, fun d hd => by simp at hd⟩
    · exact hp v
  have hbase : p' g.base = [] := by simp [p']
  let e1 : FreeGroup {e : RightCoset K × α // e ∉ T} ≃* closedWalkSubgroup g :=
    closedWalkSubgroupEquivOfFolded g (rightCosetGraph_isFolded K) hforest p' hp' hbase
  let e : K ≃* FreeGroup {e : RightCoset K × α // e ∉ T} :=
    (MulEquiv.subgroupCongr (rightCosetGraph_closedWalkSubgroup K).symm).trans e1.symm
  let B : Set K := Set.range (fun t => e.symm (FreeGroup.of t))
  have hinj : Function.Injective (fun t : {e : RightCoset K × α // e ∉ T} =>
      e.symm (FreeGroup.of t)) := by
    intro t₁ t₂ h
    have := congrArg e h
    simp only [MulEquiv.apply_symm_apply] at this
    exact FreeGroup.of_injective this
  let eqv : {e : RightCoset K × α // e ∉ T} ≃ B := Equiv.ofInjective _ hinj
  exact ⟨B, ⟨e.trans (FreeGroup.freeGroupCongr eqv)⟩⟩

/-- Cardinality of `RightCoset K` equals `K.index`. -/
lemma card_rightCoset_eq_index {G : Type*} [Group G] (K : Subgroup G) :
    Nat.card (RightCoset K) = K.index := by
  rw [Subgroup.index]
  have e : RightCoset K ≃ G ⧸ K :=
    { toFun := Quotient.lift (fun x => QuotientGroup.mk x⁻¹) fun x y h => by
        rw [QuotientGroup.eq]
        have h' : x * y⁻¹ ∈ K := h
        simpa [inv_inv] using h'
      invFun := Quotient.lift (fun x => Quotient.mk (rightCosetSetoid K) x⁻¹) fun x y h => by
        refine Quotient.sound ?_
        change x⁻¹ * y⁻¹⁻¹ ∈ K
        simpa [inv_inv] using (QuotientGroup.leftRel_apply.mp h)
      left_inv := Quotient.ind fun x => by
        change Quotient.mk (rightCosetSetoid K) (x⁻¹)⁻¹ = Quotient.mk (rightCosetSetoid K) x
        simp
      right_inv := Quotient.ind fun x => by
        change QuotientGroup.mk (x⁻¹)⁻¹ = QuotientGroup.mk x
        simp }
  exact Nat.card_congr e

/-! ## Section 3.1 main theorem: loop generation, graph rank, and Schreier -/

/-- For any finite strongly connected directed labeled graph `g`, the directed-loop
subgroup equals the closed-walk subgroup and has finite free rank `r ≤ E + 1 - V`,
with equality when `g` is folded. -/
theorem finite_stronglyConnected_rank {V E α : Type*} [Fintype V] [Fintype E]
    (g : LabeledGraph V E α) (hsc : IsStronglyConnected g) :
    dirLoopSubgroup g = closedWalkSubgroup g ∧
    ∃ r : ℕ, HasFreeRank (closedWalkSubgroup g) r ∧
      r ≤ Fintype.card E + 1 - Fintype.card V ∧
      (IsFolded g → r = Fintype.card E + 1 - Fintype.card V) := by
  classical
  have hdir : dirLoopSubgroup g = closedWalkSubgroup g :=
    dirLoopSubgroup_eq_closedWalkSubgroup g hsc
  have hconn : ∀ v : V, ∃ w : List (DirEdge E), IsWalk g g.base w v := fun v =>
    let ⟨w, hw⟩ := hsc g.base v; ⟨w, hw.1⟩
  obtain ⟨T, hT⟩ := exists_spanningTree g hconn
  choose p hp using hT.2
  let p' : V → List (DirEdge E) := fun v => if v = g.base then [] else p v
  have hp' : ∀ v, IsWalk g g.base (p' v) v ∧ InSubgraph T (p' v) := fun v => by
    dsimp [p']
    split_ifs with h
    · subst h; exact ⟨rfl, fun d hd => by simp at hd⟩
    · exact hp v
  have hbase : p' g.base = [] := by simp [p']
  have hrange : (treeFundHom g T p').range = closedWalkSubgroup g :=
    range_treeFundHom_eq_closedWalkSubgroup g hT.1 p' hp' hbase
  have ⟨_, hcard_nonT⟩ := finite_spanningTree_card g hT
  refine ⟨hdir, ?_⟩
  by_cases hfold : IsFolded g
  · let e : FreeGroup {e : E // e ∉ T} ≃* closedWalkSubgroup g :=
      closedWalkSubgroupEquivOfFolded g hfold hT.1 p' hp' hbase
    let eqv : {e : E // e ∉ T} ≃ Fin (Fintype.card E + 1 - Fintype.card V) :=
      Fintype.equivOfCardEq (by simp [hcard_nonT])
    exact ⟨Fintype.card E + 1 - Fintype.card V,
      ⟨e.symm.trans (FreeGroup.freeGroupCongr eqv)⟩, le_rfl, fun _ => rfl⟩
  · obtain ⟨B, ⟨eB⟩⟩ := subgroup_is_free (closedWalkSubgroup g)
    let eqv : Fin (Fintype.card E + 1 - Fintype.card V) ≃ {e : E // e ∉ T} :=
      (Fintype.equivOfCardEq (by simp [hcard_nonT])).symm
    let gen : Fin (Fintype.card E + 1 - Fintype.card V) → closedWalkSubgroup g :=
      fun i => ⟨treeFundHom g T p' (FreeGroup.of (eqv i)),
        by rw [← hrange]; exact ⟨FreeGroup.of (eqv i), rfl⟩⟩
    have hgen : Subgroup.closure (Set.range gen) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x.1 ∈ (treeFundHom g T p').range := hrange.symm ▸ x.2
      obtain ⟨y, hy⟩ := hx
      obtain ⟨l, _, rfl⟩ := exists_noBacktrack_mk y
      have hgen_mem : ∀ (m : List ({e : E // e ∉ T} × Bool)),
          (⟨treeFundHom g T p' (FreeGroup.mk m), by rw [← hrange]; exact ⟨_, rfl⟩⟩ :
            closedWalkSubgroup g) ∈ Subgroup.closure (Set.range gen) := by
        intro m
        induction m with
        | nil =>
          have h1 : (⟨treeFundHom g T p' (FreeGroup.mk []), by rw [← hrange]; exact ⟨_, rfl⟩⟩ :
              closedWalkSubgroup g) = 1 :=
            Subtype.ext (by simp [show FreeGroup.mk ([] : List ({e : E // e ∉ T} × Bool)) = 1 from FreeGroup.one_eq_mk.symm])
          rw [h1]; exact Subgroup.one_mem _
        | cons t ts ih =>
          rcases t with ⟨e, b⟩
          have hmul := freeGroup_mk_cons e b ts
          have hstep : (⟨treeFundHom g T p' (if b then FreeGroup.of e else (FreeGroup.of e)⁻¹),
              by rw [← hrange]; exact ⟨_, rfl⟩⟩ : closedWalkSubgroup g) ∈
              Subgroup.closure (Set.range gen) := by
            have hg : (⟨treeFundHom g T p' (FreeGroup.of e),
                by rw [← hrange]; exact ⟨_, rfl⟩⟩ : closedWalkSubgroup g) ∈
                Subgroup.closure (Set.range gen) := by
              refine Subgroup.subset_closure ⟨eqv.symm e, Subtype.ext (by simp [gen])⟩
            cases b
            · have hi : (⟨treeFundHom g T p' (if false = true then FreeGroup.of e else (FreeGroup.of e)⁻¹),
                  by rw [← hrange]; exact ⟨_, rfl⟩⟩ : closedWalkSubgroup g) =
                  (⟨treeFundHom g T p' (FreeGroup.of e), by rw [← hrange]; exact ⟨_, rfl⟩⟩ :
                    closedWalkSubgroup g)⁻¹ := Subtype.ext (by simp)
              rw [hi]; exact Subgroup.inv_mem _ hg
            · exact hg
          have heq_sub : (⟨treeFundHom g T p' (FreeGroup.mk ((e, b) :: ts)),
              by rw [← hrange]; exact ⟨_, rfl⟩⟩ : closedWalkSubgroup g) =
              ⟨treeFundHom g T p' (if b then FreeGroup.of e else (FreeGroup.of e)⁻¹),
                by rw [← hrange]; exact ⟨_, rfl⟩⟩ *
              ⟨treeFundHom g T p' (FreeGroup.mk ts), by rw [← hrange]; exact ⟨_, rfl⟩⟩ :=
            Subtype.ext (by
              change treeFundHom g T p' (FreeGroup.mk ((e, b) :: ts)) =
                treeFundHom g T p' (if b then FreeGroup.of e else (FreeGroup.of e)⁻¹) *
                treeFundHom g T p' (FreeGroup.mk ts)
              rw [hmul, map_mul])
          rw [heq_sub]
          exact Subgroup.mul_mem _ hstep ih
      have hx_eq : x = ⟨treeFundHom g T p' (FreeGroup.mk l), by rw [← hrange]; exact ⟨_, rfl⟩⟩ :=
        Subtype.ext hy.symm
      rw [hx_eq]; exact hgen_mem l
    obtain ⟨r, hr, hle⟩ := hasFreeRank_le_of_free_and_generators eB gen hgen
    exact ⟨r, hr, hle, fun hf => (hfold hf).elim⟩

/-- **Schreier's index-rank formula**: for `K ≤ H ≤ FreeGroup α` with `HasFreeRank H s`
and finite relative index `k = K.relIndex H`, `K` has free rank `r` with
`(r : ℤ) - 1 = k * (s - 1)`. -/
theorem schreier_index_rank {α : Type*} (K H : Subgroup (FreeGroup α)) (s : ℕ)
    (hle : K ≤ H) (hs : HasFreeRank H s) (hk : K.relIndex H ≠ 0) :
    ∃ r : ℕ, HasFreeRank K r ∧ (r : ℤ) - 1 = (K.relIndex H : ℤ) * ((s : ℤ) - 1) := by
  classical
  obtain ⟨eH⟩ := hs
  let K' : Subgroup (FreeGroup (Fin s)) := Subgroup.map eH.toMonoidHom (K.subgroupOf H)
  have hK'idx : K'.index = K.relIndex H := by
    rw [Subgroup.relIndex]
    have hmap : K' = (K.subgroupOf H).map eH.toMonoidHom := rfl
    rw [hmap]
    exact Subgroup.index_map_equiv (K.subgroupOf H) eH
  have : Finite (RightCoset K') :=
    Nat.finite_of_card_ne_zero (by rw [card_rightCoset_eq_index, hK'idx]; exact hk)
  have : Fintype (RightCoset K') := Fintype.ofFinite _
  let g := rightCosetGraph K'
  have hsc : IsStronglyConnected g := by
    intro c₁ c₂
    have hgen_dir : ∀ (c : RightCoset K') (a : Fin s),
        ∃ w : List (DirEdge (RightCoset K' × Fin s)),
          IsDirWalk g (rightCosetMul K' c (FreeGroup.of a)) w c := by
      intro c a
      let f : Equiv.Perm (RightCoset K') :=
        { toFun := fun x => rightCosetMul K' x (FreeGroup.of a)
          invFun := fun x => rightCosetMul K' x (FreeGroup.of a)⁻¹
          left_inv := fun x => by simp [rightCosetMul_mul, rightCosetMul_one]
          right_inv := fun x => by simp [rightCosetMul_mul, rightCosetMul_one] }
      have hpos : ∃ n : ℕ, 0 < n ∧ (f ^ n) c = c := by
        have hfin : ∃ n : ℕ, 0 < n ∧ f ^ n = 1 :=
          ⟨orderOf f, orderOf_pos f, pow_orderOf_eq_one f⟩
        obtain ⟨n, hn, hpow⟩ := hfin
        exact ⟨n, hn, by rw [hpow]; rfl⟩
      obtain ⟨n, hn, hfn⟩ := hpos
      have build : ∀ k : ℕ, ∀ x : RightCoset K',
          ∃ w : List (DirEdge (RightCoset K' × Fin s)),
            IsDirWalk g x w ((f ^ k) x) := by
        intro k
        induction k with
        | zero => intro x; exact ⟨[], rfl, fun _ h => by simp at h⟩
        | succ k ih =>
          intro x
          obtain ⟨w, hw⟩ := ih (f x)
          refine ⟨((x, a), true) :: w, ?_, ?_⟩
          · refine ⟨rfl, ?_⟩
            have hpow : (f ^ (k + 1)) x = (f ^ k) (f x) := by
              rw [pow_succ, Equiv.Perm.mul_apply]
            rw [hpow]
            exact hw.1
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hmem
            · rfl
            · exact hw.2 d hmem
      obtain ⟨w, hw⟩ := build (n - 1) (f c)
      refine ⟨w, ?_⟩
      have : (f ^ (n - 1)) (f c) = c := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hn, hfn]
      rw [this] at hw
      exact hw
    have hstep_dir : ∀ (d : DirEdge (RightCoset K' × Fin s)),
        ∃ w : List (DirEdge (RightCoset K' × Fin s)),
          IsDirWalk g (dirSrc g d) w (dirDst g d) := by
      intro d
      cases hb : d.2
      · obtain ⟨w, hw⟩ := hgen_dir d.1.1 d.1.2
        exact ⟨w, by simpa [dirSrc, dirDst, hb, g, rightCosetGraph] using hw⟩
      · exact ⟨[d], isWalk_singleton g d, fun x hx => by simp at hx; subst hx; exact hb⟩
    have hwalk_dir : ∀ {u v : RightCoset K'} (w : List (DirEdge (RightCoset K' × Fin s))),
        IsWalk g u w v → ∃ w', IsDirWalk g u w' v := by
      intro u v w hw
      induction w generalizing u with
      | nil => exact ⟨[], hw, fun _ h => by simp at h⟩
      | cons d ds ih =>
        obtain ⟨wd, hwd⟩ := hstep_dir d
        obtain ⟨wds, hwds⟩ := ih hw.2
        rw [hw.1] at hwd
        exact ⟨wd ++ wds, isDirWalk_append g hwd hwds⟩
    obtain ⟨w₁, hw₁⟩ := rightCosetGraph_connected K' c₁
    obtain ⟨w₂, hw₂⟩ := rightCosetGraph_connected K' c₂
    exact hwalk_dir (walkRev w₁ ++ w₂) (isWalk_append g (isWalk_rev g hw₁) hw₂)
  obtain ⟨_, r, hr_eq, _, hfold_eq⟩ := finite_stronglyConnected_rank g hsc
  have hr : r = Fintype.card (RightCoset K' × Fin s) + 1 - Fintype.card (RightCoset K') :=
    hfold_eq (rightCosetGraph_isFolded K')
  have hV : Fintype.card (RightCoset K') = K.relIndex H := by
    rw [← Nat.card_eq_fintype_card, card_rightCoset_eq_index, hK'idx]
  have hE : Fintype.card (RightCoset K' × Fin s) = K.relIndex H * s := by
    simp [hV]
  have hK_eq : K ≃* closedWalkSubgroup g := by
    have e1 : K ≃* K.subgroupOf H :=
      { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have e2 : K.subgroupOf H ≃* K' :=
      { toFun := fun x => ⟨eH x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun x => ⟨eH.symm x.1, by
          obtain ⟨y, hy, hye⟩ := x.2
          have : eH.symm x.1 = y := by rw [← hye]; simp
          rw [this]; exact hy⟩
        left_inv := fun x => by ext; simp
        right_inv := fun x => by ext; simp
        map_mul' := fun x y => by ext; simp }
    exact e1.trans (e2.trans (MulEquiv.subgroupCongr (rightCosetGraph_closedWalkSubgroup K').symm))
  obtain ⟨er⟩ := hr_eq
  refine ⟨r, ⟨hK_eq.trans er⟩, ?_⟩
  have hVpos : 1 ≤ K.relIndex H := Nat.one_le_iff_ne_zero.mpr hk
  rw [hr, hE, hV]
  by_cases hs0 : s = 0
  · subst hs0
    have hK1 : K.relIndex H = 1 := by
      rw [← hK'idx]
      have : K' = ⊤ := by
        ext x
        simp only [Subgroup.mem_top, iff_true]
        have hx : x = 1 := by
          obtain ⟨l, _, rfl⟩ := exists_noBacktrack_mk x
          cases l with
          | nil => exact FreeGroup.one_eq_mk.symm
          | cons a _ => exact Fin.elim0 a.1
        rw [hx]; exact K'.one_mem
      rw [this, Subgroup.index_top]
    simp [hK1]
  · have hge : K.relIndex H ≤ K.relIndex H * s := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hs0)
    have hcast : ((K.relIndex H * s + 1 - K.relIndex H : ℕ) : ℤ) =
        (K.relIndex H : ℤ) * s + 1 - (K.relIndex H : ℤ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    linarith

end SyntacticGroupPreimageRanks
