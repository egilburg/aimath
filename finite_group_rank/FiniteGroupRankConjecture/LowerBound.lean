module

public import FiniteGroupRankConjecture.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Sections 1–2: Syntactic monoid, full maximal subgroup, and uniform lower bound

Unconditional proof of:
1. Transition monoid of a trim minimal decoder equals the syntactic monoid of `X*`.
2. Full maximal subgroup characterization via words mapping `I = im e` onto itself.
3. Prefix-code state finiteness, positive out-degree, and excess out-degree sum `≤ |X| - 1`.
4. Branching bound `k ≤ E - V + 1 ≤ 1 + Nat.choose (|X| - 1) d` for every finite nonempty
   prefix code and every maximal subgroup of its syntactic monoid.
5. Uniform lower bound: `n ≥ 1` (`k = 0, 1`), `n ≥ d + 1` (`k = 2`), `n ≥ d + 2` (`k ≥ 3`).
6. Empty-code remark (`n = 0`, `d = 1`, `k = 0`) and `k ≤ r_H` under `IsSCCFolded`.
-/

namespace FiniteGroupRankConjecture

private lemma freeGroup_mk_map_true {α : Type*} (w : List α) :
    FreeGroup.mk (w.map fun a => (a, true)) = wordToFree w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, wordToFree, List.prod_cons, FreeGroup.of] at ih ⊢
    rw [← ih]; rfl

private lemma isChain_cons_iff {α : Type*} {R : α → α → Prop} {a : α} {l : List α} :
    List.IsChain R (a :: l) ↔ (∀ b, l.head? = some b → R a b) ∧ List.IsChain R l := by
  cases l with
  | nil => simp
  | cons b t => simp

private lemma isChain_append_split {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : List.IsChain R (l₁ ++ l₂)) :
    List.IsChain R l₁ ∧ List.IsChain R l₂ ∧
    (∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) := by
  induction l₁ with
  | nil => exact ⟨by simp, by simpa using h, by simp⟩
  | cons x xs ih =>
    simp only [List.cons_append] at h
    obtain ⟨hhead, htail⟩ := isChain_cons_iff.mp h
    obtain ⟨hxs, hl₂, hjoin⟩ := ih htail
    refine ⟨isChain_cons_iff.mpr ⟨fun y hy => hhead y (by simp [hy]), hxs⟩, hl₂, fun a b ha hb => ?_⟩
    cases xs with
    | nil => simp at ha; subst ha; exact hhead b (by simpa using hb)
    | cons y ys => exact hjoin a b (by simpa using ha) hb

private lemma isChain_append_mk {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : List.IsChain R l₁) (h₂ : List.IsChain R l₂)
    (hjoin : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) :
    List.IsChain R (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := isChain_cons_iff.mp h₁
    refine isChain_cons_iff.mpr ⟨fun y hy => ?_, ih htail (fun a b ha hb => hjoin a b (by
      cases xs with
      | nil => simp at ha
      | cons z zs => simpa using ha) hb)⟩
    cases xs with
    | nil => exact hjoin x y rfl (by simpa using hy)
    | cons z zs => exact hhead y (by simpa using hy)

/-! ### Basic automaton and partial transformation lemmas -/

lemma evalOpt_none {α Q : Type*} (step : Q → α → Option Q) (w : List α) :
    evalOpt step none w = none := by
  cases w <;> rfl

lemma evalOpt_append {α Q : Type*} (step : Q → α → Option Q) (o : Option Q) (u v : List α) :
    evalOpt step o (u ++ v) = evalOpt step (evalOpt step o u) v := by
  induction u generalizing o with
  | nil => rfl
  | cons a u ih =>
    cases o with
    | none => simp [evalOpt, evalOpt_none]
    | some q => exact ih (step q a)

lemma evalWord_nil {α Q : Type*} (A : PartialDetAuto α Q) (q : Q) :
    evalWord A q [] = some q := rfl

lemma evalWord_cons {α Q : Type*} (A : PartialDetAuto α Q) (q : Q) (a : α) (w : List α) :
    evalWord A q (a :: w) = (A.step q a).bind (fun q' => evalWord A q' w) := by
  unfold evalWord evalOpt
  cases h : A.step q a with
  | none => simp [evalOpt_none]
  | some q' => cases w <;> rfl

lemma evalWord_append {α Q : Type*} (A : PartialDetAuto α Q) (q : Q) (u v : List α) :
    evalWord A q (u ++ v) = (evalWord A q u).bind (fun q' => evalWord A q' v) := by
  unfold evalWord
  rw [evalOpt_append]
  cases h : evalOpt A.step (some q) u with
  | none => simp [evalOpt_none]
  | some q' => rfl

lemma evalWord_singleton {α Q : Type*} (A : PartialDetAuto α Q) (q : Q) (a : α) :
    evalWord A q [a] = A.step q a := by
  simp [evalWord, evalOpt]

lemma pMul_assoc {Q : Type*} (f g h : Q → Option Q) :
    pMul (pMul f g) h = pMul f (pMul g h) := by
  funext q
  simp only [pMul, Option.bind_assoc]; rfl

lemma pMul_one {Q : Type*} (f : Q → Option Q) : pMul f pOne = f := by
  funext q; simp [pMul, pOne]

lemma one_pMul {Q : Type*} (f : Q → Option Q) : pMul pOne f = f := by
  funext q; simp [pMul, pOne]

lemma syntaxMorph_nil {α Q : Type*} (A : PartialDetAuto α Q) :
    syntaxMorph A [] = pOne := rfl

lemma syntaxMorph_append {α Q : Type*} (A : PartialDetAuto α Q) (u v : List α) :
    syntaxMorph A (u ++ v) = pMul (syntaxMorph A u) (syntaxMorph A v) := by
  funext q; exact evalWord_append A q u v

lemma syntaxMorph_wordPow_mul {α Q : Type*} (A : PartialDetAuto α Q) (w : List α) :
    ∀ m n : ℕ, syntaxMorph A (wordPow w (m + n)) =
      pMul (syntaxMorph A (wordPow w m)) (syntaxMorph A (wordPow w n))
  | 0, n => by simp [wordPow, syntaxMorph_nil, one_pMul]
  | m + 1, n => by
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [show wordPow w (m + 1 + n) = w ++ wordPow w (m + n) by rw [this]; rfl]
    rw [show wordPow w (m + 1) = w ++ wordPow w m from rfl]
    rw [syntaxMorph_append, syntaxMorph_append, pMul_assoc, syntaxMorph_wordPow_mul A w m n]

lemma inTransMonoid_pMul {α Q : Type*} {A : PartialDetAuto α Q} {f g : Q → Option Q}
    (hf : InTransMonoid A f) (hg : InTransMonoid A g) : InTransMonoid A (pMul f g) := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hg
  exact ⟨u ++ v, syntaxMorph_append A u v⟩

lemma inTransMonoid_one {α Q : Type*} (A : PartialDetAuto α Q) : InTransMonoid A pOne :=
  ⟨[], rfl⟩

lemma acceptsFrom_append {α Q : Type*} (A : PartialDetAuto α Q) (q : Q) (u v : List α) :
    acceptsFrom A q (u ++ v) ↔ ∃ q' : Q, evalWord A q u = some q' ∧ acceptsFrom A q' v := by
  simp only [acceptsFrom, evalWord_append]
  cases evalWord A q u with
  | none => simp
  | some q' => simp

lemma evalWord_of_prefix {α Q : Type*} (A : PartialDetAuto α Q) {q qf : Q} {u w : List α}
    (hp : u <+: w) (hw : evalWord A q w = some qf) :
    ∃ q' : Q, evalWord A q u = some q' := by
  obtain ⟨v, rfl⟩ := hp
  rw [evalWord_append] at hw
  cases hu : evalWord A q u with
  | none => simp [hu] at hw
  | some q' => exact ⟨q', rfl⟩

/-! ### `starSet` basics -/

lemma nil_mem_starSet {α : Type*} (X : Set (List α)) : [] ∈ starSet X :=
  ⟨[], by simp, rfl⟩

lemma mem_starSet_of_mem {α : Type*} {X : Set (List α)} {u : List α} (hu : u ∈ X) :
    u ∈ starSet X :=
  ⟨[u], by simpa using hu, by simp⟩

lemma append_mem_starSet {α : Type*} {X : Set (List α)} {u v : List α}
    (hu : u ∈ starSet X) (hv : v ∈ starSet X) : u ++ v ∈ starSet X := by
  obtain ⟨l₁, hl₁, rfl⟩ := hu
  obtain ⟨l₂, hl₂, rfl⟩ := hv
  exact ⟨l₁ ++ l₂, fun w hw => (List.mem_append.mp hw).elim (hl₁ w) (hl₂ w), by simp⟩

lemma starSet_nonempty_decomp {α : Type*} {X : Set (List α)}
    (_hne : ∀ w ∈ X, w ≠ []) {w : List α} (hw : w ∈ starSet X) (hwn : w ≠ []) :
    ∃ u ∈ X, ∃ v ∈ starSet X, u ++ v = w := by
  obtain ⟨l, hl, hflat⟩ := hw
  induction l with
  | nil => simp at hflat; exact (hwn hflat).elim
  | cons u rest ih =>
    have hu : u ∈ X := hl u (List.mem_cons_self ..)
    exact ⟨u, hu, rest.flatten, ⟨rest, fun x hx => hl x (List.mem_cons_of_mem _ hx), rfl⟩,
      by simpa using hflat⟩

/-! ### Section 2: Transition monoid equals syntactic monoid -/

theorem syntaxMorph_eq_iff_syntacticEquiv {α Q : Type*} {A : PartialDetAuto α Q}
    {X : Set (List α)} (htrim : IsTrimMinimalFor A X) (u v : List α) :
    syntaxMorph A u = syntaxMorph A v ↔ SyntacticEquiv (starSet X) u v := by
  obtain ⟨hreach, hcoreach, hlang, hmin⟩ := htrim
  constructor
  · intro heq x y
    rw [← hlang, ← hlang]
    simp only [List.append_assoc, acceptsFrom_append]
    constructor
    · rintro ⟨q₁, hx, q₂, hu, hy⟩
      have hv : evalWord A q₁ v = some q₂ := (congrFun heq q₁).symm.trans hu
      exact ⟨q₁, hx, q₂, hv, hy⟩
    · rintro ⟨q₁, hx, q₂, hv, hy⟩
      have hu : evalWord A q₁ u = some q₂ := (congrFun heq q₁).trans hv
      exact ⟨q₁, hx, q₂, hu, hy⟩
  · intro hsyn
    funext q
    obtain ⟨x, hx⟩ := hreach q
    have hiff : ∀ y : List α, (∃ q₂, evalWord A q u = some q₂ ∧ acceptsFrom A q₂ y) ↔
        (∃ q₂, evalWord A q v = some q₂ ∧ acceptsFrom A q₂ y) := by
      intro y
      have hxy := hsyn x y
      rw [← hlang, ← hlang] at hxy
      simpa only [acceptsFrom_append, hx, Option.some.injEq, exists_eq_left',
        List.append_assoc] using hxy
    change evalWord A q u = evalWord A q v
    cases hu : evalWord A q u with
    | none =>
      cases hv : evalWord A q v with
      | none => rfl
      | some qv =>
        obtain ⟨y, hy⟩ := hcoreach qv
        have := (hiff y).mpr ⟨qv, hv, hy⟩
        simp [hu] at this
    | some qu =>
      cases hv : evalWord A q v with
      | none =>
        obtain ⟨y, hy⟩ := hcoreach qu
        have := (hiff y).mp ⟨qu, hu, hy⟩
        simp [hv] at this
      | some qv =>
        have : qu = qv := hmin qu qv fun y => by
          have := hiff y
          simpa [hu, hv] using this
        exact congrArg some this

/-! ### Section 2: Full maximal subgroup characterization -/

lemma idempotent_fixes_pIm {Q : Type*} {e : Q → Option Q} (he : pMul e e = e)
    {q : Q} (hq : q ∈ pIm e) : e q = some q := by
  obtain ⟨p, hp⟩ := hq
  have := congrFun he p
  simpa [pMul, hp] using this

lemma pMul_idempotent_eq_of_maps {Q : Type*} {e f : Q → Option Q} (he : pMul e e = e)
    (hmaps : ∀ q ∈ pIm e, ∃ q' ∈ pIm e, f q = some q') :
    pMul (pMul e f) e = pMul e f := by
  funext p
  simp only [pMul]
  cases hp : e p with
  | none => simp
  | some q =>
    obtain ⟨q', hq', hf⟩ := hmaps q ⟨p, hp⟩
    simp [hf, idempotent_fixes_pIm he hq']

theorem maxSubgroupPermSet_iff_words {α Q : Type*} {A : PartialDetAuto α Q}
    {e : Q → Option Q} (he : IsIdempotent A e) (hfin : (pIm e).Finite)
    (σ : Equiv.Perm (pIm e)) :
    σ ∈ maxSubgroupPermSet A e ↔
      ∃ w : List α, ∀ q : pIm e, syntaxMorph A w q.1 = some (σ q).1 := by
  constructor
  · rintro ⟨h, hh, hact⟩
    obtain ⟨w, rfl⟩ := hh.1
    exact ⟨w, hact⟩
  · rintro ⟨w, hact⟩
    have : Fintype (pIm e) := hfin.fintype
    let h := pMul e (syntaxMorph A w)
    have hmaps : ∀ q ∈ pIm e, ∃ q' ∈ pIm e, syntaxMorph A w q = some q' := fun q hq =>
      ⟨(σ ⟨q, hq⟩).1, (σ ⟨q, hq⟩).2, hact ⟨q, hq⟩⟩
    have heh : pMul e h = h := by
      simp only [h, ← pMul_assoc, he.2]
    have hhe : pMul h e = h := pMul_idempotent_eq_of_maps he.2 hmaps
    have h_in : InTransMonoid A h := inTransMonoid_pMul he.1 ⟨w, rfl⟩
    have hpow_act : ∀ m : ℕ, ∀ q : pIm e,
        syntaxMorph A (wordPow w m) q.1 = some ((σ ^ m) q).1 := by
      intro m
      induction m with
      | zero => intro q; simp [wordPow, syntaxMorph_nil, pOne]
      | succ m ih =>
        intro q
        rw [show wordPow w (m + 1) = w ++ wordPow w m from rfl, syntaxMorph_append]
        simp [pMul, hact q, ih (σ q), pow_succ]
    let ord := orderOf σ
    have hord_pos : 0 < ord := orderOf_pos σ
    have hord_eq : σ ^ ord = 1 := pow_orderOf_eq_one σ
    have hpow_inv : ∀ q : pIm e,
        syntaxMorph A (wordPow w (ord - 1)) q.1 = some (σ⁻¹ q).1 := by
      intro q
      have h1 : σ ^ (ord - 1) = σ⁻¹ := by
        have hmul : σ ^ (ord - 1) * σ = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hord_pos, hord_eq]
        exact eq_inv_of_mul_eq_one_left hmul
      simpa [h1] using hpow_act (ord - 1) q
    let h' := pMul e (syntaxMorph A (wordPow w (ord - 1)))
    have hmaps' : ∀ q ∈ pIm e, ∃ q' ∈ pIm e,
        syntaxMorph A (wordPow w (ord - 1)) q = some q' := fun q hq =>
      ⟨(σ⁻¹ ⟨q, hq⟩).1, (σ⁻¹ ⟨q, hq⟩).2, hpow_inv ⟨q, hq⟩⟩
    have hh'_in : InTransMonoid A h' := inTransMonoid_pMul he.1 ⟨wordPow w (ord - 1), rfl⟩
    have heh' : pMul e h' = h' := by simp only [h', ← pMul_assoc, he.2]
    have hh'e : pMul h' e = h' := pMul_idempotent_eq_of_maps he.2 hmaps'
    have hhh' : pMul h h' = e := by
      funext p
      simp only [pMul, h, h']
      cases hp : e p with
      | none => simp
      | some q =>
        have hq : q ∈ pIm e := ⟨p, hp⟩
        simp only [Option.bind_some, hact ⟨q, hq⟩,
          idempotent_fixes_pIm he.2 (σ ⟨q, hq⟩).2, hpow_inv (σ ⟨q, hq⟩)]
        simp
    have hh'h : pMul h' h = e := by
      funext p
      simp only [pMul, h, h']
      cases hp : e p with
      | none => simp
      | some q =>
        have hq : q ∈ pIm e := ⟨p, hp⟩
        simp only [Option.bind_some, hpow_inv ⟨q, hq⟩,
          idempotent_fixes_pIm he.2 (σ⁻¹ ⟨q, hq⟩).2, hact (σ⁻¹ ⟨q, hq⟩)]
        simp
    refine ⟨h, ⟨h_in, heh, hhe, h', hh'_in, heh', hh'e, hhh', hh'h⟩, ?_⟩
    intro q
    simp [h, pMul, idempotent_fixes_pIm he.2 q.2, hact q]

/-- The maximal subgroup `H_e` as a `Subgroup (Equiv.Perm (pIm e))`. -/
def maxSubgroup {α Q : Type*} (A : PartialDetAuto α Q) (e : Q → Option Q)
    (he : IsIdempotent A e) (hfin : (pIm e).Finite) : Subgroup (Equiv.Perm (pIm e)) where
  carrier := maxSubgroupPermSet A e
  one_mem' := (maxSubgroupPermSet_iff_words he hfin 1).mpr ⟨[], fun _ => rfl⟩
  mul_mem' {σ τ} hσ hτ := by
    rw [maxSubgroupPermSet_iff_words he hfin] at hσ hτ ⊢
    obtain ⟨u, hu⟩ := hσ
    obtain ⟨v, hv⟩ := hτ
    refine ⟨v ++ u, fun q => ?_⟩
    rw [syntaxMorph_append]
    simp [pMul, hv q, hu (τ q)]
  inv_mem' {σ} hσ := by
    have : Fintype (pIm e) := hfin.fintype
    rw [maxSubgroupPermSet_iff_words he hfin] at hσ ⊢
    obtain ⟨w, hw⟩ := hσ
    have hpow : ∀ m : ℕ, ∀ q : pIm e,
        syntaxMorph A (wordPow w m) q.1 = some ((σ ^ m) q).1 := by
      intro m; induction m with
      | zero => intro q; simp [wordPow, syntaxMorph_nil, pOne]
      | succ m ih =>
        intro q
        rw [show wordPow w (m + 1) = w ++ wordPow w m from rfl, syntaxMorph_append]
        simp [pMul, hw q, ih (σ q), pow_succ]
    refine ⟨wordPow w (orderOf σ - 1), fun q => ?_⟩
    have h1 : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
    simpa [h1] using hpow (orderOf σ - 1) q

/-! ### Prefix-code decoder properties: finiteness, `outDeg ≥ 1`, excess sum `≤ |X| - 1` -/

/-- Out-degree of a decoder state `q`. -/
def outDeg {α Q : Type*} [Fintype α] (A : PartialDetAuto α Q) (q : Q) : ℕ :=
  (Finset.univ.filter fun a : α => (A.step q a).isSome).card

/-- Proper prefixes of a finite set of words `X`. -/
def properPrefixes {α : Type*} [DecidableEq α] (X : Finset (List α)) : Finset (List α) :=
  X.biUnion fun w => (Finset.range w.length).image fun i => w.take i

lemma mem_properPrefixes_iff {α : Type*} [DecidableEq α] (X : Finset (List α)) (p : List α) :
    p ∈ properPrefixes X ↔ ∃ w ∈ X, p <+: w ∧ p ≠ w := by
  simp only [properPrefixes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨w, hw, i, hi, rfl⟩
    refine ⟨w, hw, List.take_prefix i w, ?_⟩
    intro heq
    have := congrArg List.length heq
    simp [Nat.min_eq_left (Nat.le_of_lt hi)] at this
    omega
  · rintro ⟨w, hw, ⟨t, rfl⟩, hne⟩
    refine ⟨p ++ t, hw, p.length, ?_, by simp⟩
    have ht : t ≠ [] := by intro h; subst h; simp at hne
    have : 0 < t.length := List.length_pos_of_ne_nil ht
    simp; omega

lemma nil_mem_properPrefixes {α : Type*} [DecidableEq α] {X : Finset (List α)}
    (hXne : X.Nonempty) (hne : ∀ w ∈ X, w ≠ []) : [] ∈ properPrefixes X := by
  obtain ⟨w, hw⟩ := hXne
  rw [mem_properPrefixes_iff]
  exact ⟨w, hw, List.nil_prefix, (hne w hw).symm⟩

/-- In a trim minimal decoder of `X*` for a prefix code `X`, `A.accept q ↔ q = A.start`. -/
lemma accept_iff_eq_start_of_prefixCode {α Q : Type*} {X : Set (List α)}
    (hcode : IsPrefixCode X) {A : PartialDetAuto α Q} (htrim : IsTrimMinimalFor A X) (q : Q) :
    A.accept q ↔ q = A.start := by
  obtain ⟨hreach, _, hlang, hmin⟩ := htrim
  constructor
  · intro hacc
    apply hmin
    intro v
    obtain ⟨u, hu⟩ := hreach q
    have hu_star : u ∈ starSet X := (hlang u).mp ⟨q, hu, hacc⟩
    have hstart_star : ∀ w : List α, acceptsFrom A A.start w ↔ w ∈ starSet X := hlang
    rw [hstart_star]
    have hq_iff : acceptsFrom A q v ↔ u ++ v ∈ starSet X := by
      rw [← hlang, acceptsFrom_append]
      simp [hu]
    rw [hq_iff]
    constructor
    · intro huv
      -- Cancel `u ∈ X*` from the left of `u ++ v ∈ X*` using prefix-freeness
      obtain ⟨l, hl, hflat⟩ := hu_star
      clear hu hacc hq_iff
      induction l generalizing u v with
      | nil => simp at hflat; subst hflat; simpa using huv
      | cons c rest ih =>
        have hc : c ∈ X := hl c (List.mem_cons_self ..)
        have hrest : ∀ x ∈ rest, x ∈ X := fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have hucv : c ++ (rest.flatten ++ v) ∈ starSet X := by
          simpa [List.append_assoc, ← hflat] using huv
        have hne_c : c ≠ [] := hcode.1 c hc
        have hne_cv : c ++ (rest.flatten ++ v) ≠ [] := by simp [hne_c]
        obtain ⟨c', hc', r, hr, hdecomp⟩ := starSet_nonempty_decomp hcode.1 hucv hne_cv
        have hceq : c' = c := by
          rcases List.append_eq_append_iff.mp hdecomp with ⟨t, ht1, _⟩ | ⟨t, ht1, _⟩
          · have : c' <+: c := ⟨t, ht1.symm⟩
            exact hcode.2 c' hc' c hc this
          · have : c <+: c' := ⟨t, ht1.symm⟩
            exact (hcode.2 c hc c' hc' this).symm
        subst hceq
        have hrv : rest.flatten ++ v = r := List.append_cancel_left hdecomp.symm
        rw [← hrv] at hr
        exact ih v rest.flatten hr hrest rfl
    · intro hv
      exact append_mem_starSet hu_star hv
  · rintro rfl
    have : [] ∈ starSet X := nil_mem_starSet X
    obtain ⟨qf, hqf, hacc⟩ := (hlang []).mpr this
    simp [evalWord_nil] at hqf
    rwa [← hqf] at hacc

/-- Every state of a trim minimal decoder of a prefix code `X*` is reached by a proper
prefix of `X`. -/
lemma exists_properPrefix_reaching {α Q : Type*} [DecidableEq α] {X : Finset (List α)}
    (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    {A : PartialDetAuto α Q} (htrim : IsTrimMinimalFor A (X : Set (List α))) (q : Q) :
    ∃ p ∈ properPrefixes X, evalWord A A.start p = some q := by
  have hacc_eq := accept_iff_eq_start_of_prefixCode hcode htrim
  obtain ⟨hreach, hcoreach, hlang, _⟩ := htrim
  -- For any word `u` reaching `q`, strip nonempty prefixes in `X*`
  have hstrip : ∀ u : List α, evalWord A A.start u = some q →
      ∃ p : List α, evalWord A A.start p = some q ∧
        (∀ w ∈ X, ¬ w <+: p) := by
    intro u
    induction hn : u.length using Nat.strong_induction_on generalizing u with
    | _ n ih =>
      intro hu
      by_cases hex : ∃ w ∈ X, w <+: u
      · obtain ⟨w, hw, t, rfl⟩ := hex
        have hw_acc : acceptsFrom A A.start w := (hlang w).mpr (mem_starSet_of_mem hw)
        obtain ⟨qf, hqf, hacc⟩ := hw_acc
        have hqf_eq : qf = A.start := (hacc_eq qf).mp hacc
        subst hqf_eq
        rw [evalWord_append, hqf] at hu
        have hlen : t.length < n := by
          have : w ≠ [] := hcode.1 w hw
          have : 0 < w.length := List.length_pos_of_ne_nil this
          simp at hn; omega
        exact ih t.length hlen t rfl hu
      · push Not at hex
        exact ⟨u, hu, hex⟩
  obtain ⟨u, hu⟩ := hreach q
  obtain ⟨p, hp, hno_pre⟩ := hstrip u hu
  by_cases hp0 : p = []
  · subst hp0
    exact ⟨[], nil_mem_properPrefixes hXne hcode.1, hp⟩
  · obtain ⟨v, qf, hv, hacc⟩ := hcoreach q
    have hpv_star : p ++ v ∈ starSet (X : Set (List α)) :=
      (hlang (p ++ v)).mp ⟨qf, by rw [evalWord_append]; simp [hp, hv], hacc⟩
    have hpv_ne : p ++ v ≠ [] := by simp [hp0]
    obtain ⟨w, hw, _, _, hdecomp⟩ := starSet_nonempty_decomp hcode.1 hpv_star hpv_ne
    have hpre : p <+: w := by
      rcases List.append_eq_append_iff.mp hdecomp with ⟨t, ht1, _⟩ | ⟨t, ht1, _⟩
      · exact (hno_pre w hw ⟨t, ht1.symm⟩).elim
      · exact ⟨t, ht1.symm⟩
    have hne : p ≠ w := by
      intro heq; subst heq; exact hno_pre p hw (List.prefix_refl p)
    exact ⟨p, (mem_properPrefixes_iff X p).mpr ⟨w, hw, hpre, hne⟩, hp⟩

/-- Every proper prefix of a prefix code `X` reaches a unique state (Wait: if `p` is a proper
prefix of `w ∈ X`, then `p` is defined in `A` and its outgoing letters are bounded by its
children in the prefix tree of `X`). -/
lemma prefix_step_isSome_iff_child {α Q : Type*} [DecidableEq α] {X : Finset (List α)}
    (hcode : IsPrefixCode (X : Set (List α)))
    {A : PartialDetAuto α Q} (htrim : IsTrimMinimalFor A (X : Set (List α)))
    {p : List α} {q : Q} (hp_mem : p ∈ properPrefixes X)
    (hp_eval : evalWord A A.start p = some q) (a : α) :
    (A.step q a).isSome →
      ∃ w ∈ X, p ++ [a] <+: w := by
  have hacc_eq := accept_iff_eq_start_of_prefixCode hcode htrim
  have hno_pre : ∀ w ∈ X, ¬ w <+: p := by
    intro w hw hpre
    obtain ⟨w', hw', hpre', hne'⟩ := (mem_properPrefixes_iff X p).mp hp_mem
    have : w <+: w' := hpre.trans hpre'
    have heq : w = w' := hcode.2 w hw w' hw' this
    subst heq
    have := List.IsPrefix.length_le hpre
    have := List.IsPrefix.length_le hpre'
    exact hne' (List.IsPrefix.eq_of_length hpre' (by omega))
  intro hsome
  cases hstep : A.step q a with
  | none => simp [hstep] at hsome
  | some q' =>
    obtain ⟨v, qf, hv, hacc⟩ := htrim.2.1 q'
    have hword : (p ++ [a]) ++ v ∈ starSet (X : Set (List α)) :=
      (htrim.2.2.1 _).mp ⟨qf, by
        rw [evalWord_append, evalWord_append, hp_eval]
        simp [evalWord_singleton, hstep, hv], hacc⟩
    have hne : (p ++ [a]) ++ v ≠ [] := by simp
    obtain ⟨w, hw, _, _, hdecomp⟩ := starSet_nonempty_decomp hcode.1 hword hne
    rcases List.append_eq_append_iff.mp hdecomp with ⟨t, ht1, _⟩ | ⟨t, ht1, _⟩
    · by_cases ht0 : t = []
      · subst ht0; exact ⟨w, hw, by simp [ht1]⟩
      · have hpw : w <+: p := by
          have hlen : w.length ≤ p.length := by
            have h1 := congrArg List.length ht1
            have : 0 < t.length := List.length_pos_of_ne_nil ht0
            simp at h1; omega
          have h1 := congrArg (List.take w.length) ht1
          simp [List.take_append_of_le_length hlen] at h1
          exact ⟨p.drop w.length, by simpa [h1] using List.take_append_drop w.length p⟩
        exact (hno_pre w hw hpw).elim
    · exact ⟨w, hw, ⟨t, ht1.symm⟩⟩

/-- Counting excess out-degrees in the prefix tree of a finite nonempty prefix code:
`∑_{p ∈ properPrefixes X} (children(p) - 1) ≤ X.card - 1`. -/
lemma prefixTree_excess_sum_le {α : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α))) :
    let P := properPrefixes X
    let childCount := fun p : List α =>
      (Finset.univ.filter fun a : α => ∃ w ∈ X, p ++ [a] <+: w).card
    (∀ p ∈ P, 1 ≤ childCount p) ∧
    ∑ p ∈ P, (childCount p - 1) ≤ X.card - 1 := by
  intro P childCount
  have hpos : ∀ p ∈ P, 1 ≤ childCount p := by
    intro p hp
    obtain ⟨w, hw, ⟨t, hwt⟩, hne⟩ := (mem_properPrefixes_iff X p).mp hp
    cases t with
    | nil => simp at hwt; exact (hne hwt).elim
    | cons a t' =>
      refine Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, w, hw, ?_⟩⟩
      exact ⟨t', by simpa [List.append_assoc] using hwt⟩
  refine ⟨hpos, ?_⟩
  -- Bijection from edges `{(p, a) | p ∈ P, ∃ w ∈ X, p ++ [a] <+: w}` into `(P.erase []) ∪ X`
  let edges : Finset (List α × α) :=
    P.biUnion fun p =>
      (Finset.univ.filter fun a : α => ∃ w ∈ X, p ++ [a] <+: w).image fun a => (p, a)
  have hedges_card : edges.card = ∑ p ∈ P, childCount p := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  have hsub : edges.image (fun e => e.1 ++ [e.2]) ⊆ (P.erase []) ∪ X := by
    intro u hu
    obtain ⟨⟨p, a⟩, he, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p', _, hp'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp hp'
    have hp_eq : p' = p := (Prod.mk.inj heq).1
    have ha_eq : a' = a := (Prod.mk.inj heq).2
    rw [hp_eq, ha_eq] at ha'
    obtain ⟨_, w, hw, hpre⟩ := Finset.mem_filter.mp ha'
    by_cases heqw : p ++ [a] = w
    · exact Finset.mem_union_right _ (heqw ▸ hw)
    · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, ?_⟩)
      exact (mem_properPrefixes_iff X _).mpr ⟨w, hw, hpre, heqw⟩
  have hinj : Set.InjOn (fun e : List α × α => e.1 ++ [e.2]) (edges : Set (List α × α)) := by
    rintro ⟨p₁, a₁⟩ _ ⟨p₂, a₂⟩ _ heq
    have h1 := List.append_inj_left' heq rfl
    have h2 := List.append_inj_right' heq rfl
    subst h1; simp at h2; subst h2; rfl
  have hnil : [] ∈ P := nil_mem_properPrefixes hXne hcode.1
  have hcard_le : ∑ p ∈ P, childCount p ≤ P.card - 1 + X.card := by
    calc ∑ p ∈ P, childCount p
        = edges.card := hedges_card.symm
      _ = (edges.image fun e => e.1 ++ [e.2]).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((P.erase []) ∪ X).card := Finset.card_le_card hsub
      _ ≤ (P.erase []).card + X.card := Finset.card_union_le _ _
      _ = P.card - 1 + X.card := by rw [Finset.card_erase_of_mem hnil]
  have hsum_add : (∑ p ∈ P, (childCount p - 1)) + P.card = ∑ p ∈ P, childCount p := by
    calc (∑ p ∈ P, (childCount p - 1)) + P.card
        = ∑ p ∈ P, ((childCount p - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ p ∈ P, childCount p :=
          Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hpos p hp)
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
  have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨[], hnil⟩
  omega

/-- Combined prefix-code decoder properties: finite state space, positive out-degree at
every state, and excess out-degree sum `≤ X.card - 1`. -/
theorem trimMinimal_of_prefixCode_props {α Q : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α))) :
    Finite Q ∧
    (∀ q : Q, 1 ≤ outDeg A q) ∧
    (∀ [Fintype Q], ∑ q : Q, (outDeg A q - 1) ≤ X.card - 1) := by
  classical
  let P := properPrefixes X
  have hex : ∀ q : Q, ∃ p ∈ P, evalWord A A.start p = some q :=
    exists_properPrefix_reaching hXne hcode htrim
  choose rep hrep_mem hrep_eval using hex
  have hrep_inj : Function.Injective rep := by
    intro q₁ q₂ h
    have h1 := hrep_eval q₁
    have h2 := hrep_eval q₂
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hfinQ : Finite Q := Finite.of_injective (fun q => (⟨rep q, hrep_mem q⟩ : P))
    (fun q₁ q₂ h => hrep_inj (congrArg Subtype.val h))
  have ⟨hchild_pos, htree_sum⟩ := prefixTree_excess_sum_le X hXne hcode
  let childCount := fun p : List α =>
    (Finset.univ.filter fun a : α => ∃ w ∈ X, p ++ [a] <+: w).card
  have hdeg_le : ∀ q : Q, outDeg A q ≤ childCount (rep q) := by
    intro q
    refine Finset.card_le_card fun a ha => ?_
    have hsome := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      prefix_step_isSome_iff_child hcode htrim (hrep_mem q) (hrep_eval q) a hsome⟩
  have hdeg_pos : ∀ q : Q, 1 ≤ outDeg A q := by
    intro q
    obtain ⟨w, hw, ⟨t, hwt⟩, hne⟩ := (mem_properPrefixes_iff X (rep q)).mp (hrep_mem q)
    cases t with
    | nil => simp at hwt; exact (hne hwt).elim
    | cons a t' =>
      have hw_acc : acceptsFrom A A.start w := (htrim.2.2.1 w).mpr (mem_starSet_of_mem hw)
      obtain ⟨qf, hqf, _⟩ := hw_acc
      have hpa : rep q ++ [a] <+: w := ⟨t', by simpa [List.append_assoc] using hwt⟩
      obtain ⟨q', hq'⟩ := evalWord_of_prefix A hpa hqf
      rw [evalWord_append, hrep_eval q] at hq'
      simp [evalWord_singleton] at hq'
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [hq']⟩⟩
  refine ⟨hfinQ, hdeg_pos, ?_⟩
  intro _
  calc ∑ q : Q, (outDeg A q - 1)
      ≤ ∑ q : Q, (childCount (rep q) - 1) :=
        Finset.sum_le_sum fun q _ => Nat.sub_le_sub_right (hdeg_le q) 1
    _ = ∑ p ∈ Finset.univ.image rep, (childCount p - 1) := by
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => hrep_inj h)]
    _ ≤ ∑ p ∈ P, (childCount p - 1) := by
        refine Finset.sum_le_sum_of_subset fun p hp => ?_
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
        exact hrep_mem q
    _ ≤ X.card - 1 := htree_sum

/-! ### Elementary symmetric polynomial inequality -/

theorem sum_powersetCard_prod_le_choose {Q : Type*} [Fintype Q] [DecidableEq Q]
    (c : Q → ℕ) (d : ℕ) :
    ∑ J ∈ (Finset.univ : Finset Q).powersetCard d, (∏ q ∈ J, c q) ≤
      Nat.choose (∑ q : Q, c q) d := by
  classical
  let Ω := Σ q : Q, Fin (c q)
  have hcard_Ω : Fintype.card Ω = ∑ q : Q, c q := by simp [Ω, Fintype.card_sigma]
  have htarget : ((Finset.univ : Finset Ω).powersetCard d).card = Nat.choose (∑ q : Q, c q) d := by
    rw [Finset.card_powersetCard, Finset.card_univ, hcard_Ω]
  rw [← htarget]
  let choices := Σ J : {J : Finset Q // J.card = d}, (∀ q : J.1, Fin (c q.1))
  have hcard_choices : Fintype.card choices =
      ∑ J ∈ (Finset.univ : Finset Q).powersetCard d, (∏ q ∈ J, c q) := by
    rw [Fintype.card_sigma]
    have hsub : (∑ J : {J : Finset Q // J.card = d}, Fintype.card (∀ q : J.1, Fin (c q.1))) =
        ∑ J : {J : Finset Q // J.card = d}, ∏ q ∈ J.1, c q := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Fintype.card_pi]; simp only [Fintype.card_fin]; exact Finset.prod_coe_sort J.1 c
    rw [hsub]
    refine Finset.sum_bij (fun J _ => J.1) ?_ ?_ ?_ ?_
    · intro J _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, J.2⟩
    · intro J₁ _ J₂ _ h; exact Subtype.ext h
    · intro J hJ; exact ⟨⟨J, (Finset.mem_powersetCard.mp hJ).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [← hcard_choices]
  let enc : choices → {S : Finset Ω // S.card = d} := fun ⟨⟨J, hJ⟩, f⟩ =>
    ⟨J.attach.image fun q => ⟨q.1, f q⟩, by
      rw [Finset.card_image_of_injective]
      · simpa [Finset.card_attach] using hJ
      · intro q₁ q₂ heq; exact Subtype.ext (congrArg Sigma.fst heq)⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨⟨J₁, hJ₁⟩, f₁⟩ ⟨⟨J₂, hJ₂⟩, f₂⟩ heq
    have hset : J₁.attach.image (fun q => (⟨q.1, f₁ q⟩ : Ω)) =
        J₂.attach.image (fun q => (⟨q.1, f₂ q⟩ : Ω)) := congrArg Subtype.val heq
    have hJeq : J₁ = J₂ := by
      ext q
      constructor
      · intro hq
        have hmem : (⟨q, f₁ ⟨q, hq⟩⟩ : Ω) ∈ J₂.attach.image (fun q => (⟨q.1, f₂ q⟩ : Ω)) := by
          rw [← hset]; exact Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
        obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp hmem
        have : q₂.1 = q := congrArg Sigma.fst hq₂
        exact this ▸ q₂.2
      · intro hq
        have hmem : (⟨q, f₂ ⟨q, hq⟩⟩ : Ω) ∈ J₁.attach.image (fun q => (⟨q.1, f₁ q⟩ : Ω)) := by
          rw [hset]; exact Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
        obtain ⟨q₁, _, hq₁⟩ := Finset.mem_image.mp hmem
        have : q₁.1 = q := congrArg Sigma.fst hq₁
        exact this ▸ q₁.2
    subst hJeq
    congr 1; funext q
    have hmem : (⟨q.1, f₁ q⟩ : Ω) ∈ J₁.attach.image (fun q' => (⟨q'.1, f₂ q'⟩ : Ω)) := by
      rw [← hset]; exact Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩
    obtain ⟨q', _, hq'⟩ := Finset.mem_image.mp hmem
    have hqeq : q' = q := Subtype.ext (congrArg Sigma.fst hq')
    subst hqeq
    exact (eq_of_heq (Sigma.mk.inj hq').2).symm
  calc Fintype.card choices
      ≤ Fintype.card {S : Finset Ω // S.card = d} := Fintype.card_le_of_injective enc henc_inj
    _ = ((Finset.univ : Finset Ω).powersetCard d).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
            invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }

lemma le_prod_of_forall_le {Q : Type*} [DecidableEq Q] (J : Finset Q) (hJ : J.Nonempty)
    (c : Q → ℕ) (m : ℕ) (hm : ∀ q ∈ J, m ≤ c q) : m ≤ ∏ q ∈ J, c q := by
  by_cases hm0 : m = 0
  · subst hm0; exact Nat.zero_le _
  · obtain ⟨q₀, hq₀⟩ := hJ
    calc m ≤ c q₀ := hm q₀ hq₀
      _ ≤ ∏ q ∈ J, c q := by
        rw [← Finset.mul_prod_erase J c hq₀]
        refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq => ?_)
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hm0) (hm q (Finset.mem_erase.mp hq).2)

/-! ### Section 2: `d`-set SCC graph, spanning tree, and branching bound `k ≤ 1 + C(n-1, d)` -/

section BranchingBound

variable {α Q : Type*} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]

/-- Image of a finset under a letter `a`, when `a` is defined and injective on `S`. -/
def stepSet (A : PartialDetAuto α Q) (S : Finset Q) (a : α) : Option (Finset Q) :=
  if h : ∀ q ∈ S, (A.step q a).isSome then
    let T := S.attach.image fun q => (A.step q.1 a).get (h q.1 q.2)
    if T.card = S.card then some T else none
  else none

omit [Fintype α] [DecidableEq α] in
lemma stepSet_eq_some_iff (A : PartialDetAuto α Q) (S T : Finset Q) (a : α) :
    stepSet A S a = some T ↔ MapsSetTo A [a] (S : Set Q) (T : Set Q) := by
  classical
  simp only [stepSet, MapsSetTo, evalWord_singleton]
  constructor
  · intro h
    split_ifs at h with hdef hcard
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      refine ⟨(A.step q a).get (hdef q hq), ?_, (Option.some_get _).symm⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩)
    · -- Injectivity from cardinality equality
      let T' : Finset Q := S.attach.image fun q => (A.step q.1 a).get (hdef q.1 q.2)
      let f : S → T' := fun q =>
        ⟨(A.step q.1 a).get (hdef q.1 q.2),
         Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩⟩
      have hsurj : Function.Surjective f := by
        rintro ⟨q', hq'⟩
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hq'
        exact ⟨q, rfl⟩
      have hcard_eq : Fintype.card S = Fintype.card T' := by
        simp only [Fintype.card_coe]; exact (Finset.card_attach.symm.trans (by simp [T', hcard]))
      have hinj : Function.Injective f :=
        (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩ |>.1
      intro q₁ hq₁ q₂ hq₂ q' h1 h2
      have hfeq : f ⟨q₁, hq₁⟩ = f ⟨q₂, hq₂⟩ := Subtype.ext <| by
        have h1' : (A.step q₁ a).get (hdef q₁ hq₁) = q' := by
          have := (Option.some_get (hdef q₁ hq₁)).trans h1; exact Option.some.inj this
        have h2' : (A.step q₂ a).get (hdef q₂ hq₂) = q' := by
          have := (Option.some_get (hdef q₂ hq₂)).trans h2; exact Option.some.inj this
        exact h1'.trans h2'.symm
      exact congrArg Subtype.val (hinj hfeq)
    · intro q' hq'
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq')
      exact ⟨q.1, q.2, (Option.some_get _).symm⟩
  · rintro ⟨hdef, hinj, hsurj⟩
    have hdef' : ∀ q ∈ S, (A.step q a).isSome := fun q hq => by
      obtain ⟨q', _, hq'⟩ := hdef q hq; simp [hq']
    rw [dite_eq_left hdef']
    have hTeq : (S.attach.image fun q => (A.step q.1 a).get (hdef' q.1 q.2)) = T := by
      ext q'
      constructor
      · intro hq'
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hq'
        obtain ⟨q'', hq'', heq⟩ := hdef q.1 q.2
        have : (A.step q.1 a).get (hdef' q.1 q.2) = q'' :=
          Option.some.inj ((Option.some_get _).trans heq)
        exact this ▸ hq''
      · intro hq'
        obtain ⟨q, hq, heq⟩ := hsurj q' hq'
        refine Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, ?_⟩
        exact Option.some.inj ((Option.some_get _).trans heq)
    rw [hTeq]
    have hcard : T.card = S.card := by
      rw [← hTeq]
      refine Finset.card_image_of_injective _ (fun q₁ q₂ h => Subtype.ext ?_) |>.trans
        (Finset.card_attach)
      exact hinj q₁.1 q₁.2 q₂.1 q₂.2 _ (Option.some_get _).symm ((Option.some_get _).symm.trans (congrArg some h.symm))
    simp [hcard]

omit [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] in
lemma mapsSetTo_nil {S T : Set Q} (A : PartialDetAuto α Q) :
    MapsSetTo A [] S T ↔ S = T := by
  simp only [MapsSetTo, evalWord_nil, Option.some.injEq]
  constructor
  · rintro ⟨h1, _, h3⟩
    ext q
    exact ⟨fun hq => by obtain ⟨q', hq', rfl⟩ := h1 q hq; exact hq',
           fun hq => by obtain ⟨q', hq', rfl⟩ := h3 q hq; exact hq'⟩
  · rintro rfl
    exact ⟨fun q hq => ⟨q, hq, rfl⟩, fun _ _ _ _ _ h1 h2 => h1.trans h2.symm,
           fun q hq => ⟨q, hq, rfl⟩⟩

omit [Fintype α] [DecidableEq α] in
lemma mapsSetTo_cons {A : PartialDetAuto α Q} {a : α} {w : List α} {S T : Set Q}
    (h : MapsSetTo A (a :: w) S T) :
    ∃ M : Finset Q, MapsSetTo A [a] S (M : Set Q) ∧ MapsSetTo A w (M : Set Q) T := by
  classical
  obtain ⟨hdef, hinj, hsurj⟩ := h
  have hdef_a : ∀ q ∈ S, (A.step q a).isSome := fun q hq => by
    obtain ⟨q', _, hq'⟩ := hdef q hq
    rw [evalWord_cons] at hq'
    cases hs : A.step q a with
    | none => simp [hs] at hq'
    | some m => simp
  let Sfin : Finset Q := Finset.univ.filter fun q => q ∈ S
  let M : Finset Q := Sfin.attach.image fun q =>
    (A.step q.1 a).get (hdef_a q.1 (Finset.mem_filter.mp q.2).2)
  refine ⟨M, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro q hq
      have hqs : q ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
      refine ⟨(A.step q a).get (hdef_a q hq), ?_, by rw [evalWord_singleton]; exact (Option.some_get _).symm⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hqs⟩, Finset.mem_attach _ _, rfl⟩)
    · intro q₁ hq₁ q₂ hq₂ m h1 h2
      rw [evalWord_singleton] at h1 h2
      obtain ⟨q', _, hq'⟩ := hdef q₁ hq₁
      rw [evalWord_cons, h1] at hq'
      have h2' : evalWord A q₂ (a :: w) = some q' := by rw [evalWord_cons, h2]; exact hq'
      have h1' : evalWord A q₁ (a :: w) = some q' := by rw [evalWord_cons, h1]; exact hq'
      exact hinj q₁ hq₁ q₂ hq₂ q' h1' h2'
    · intro m hm
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      exact ⟨q.1, (Finset.mem_filter.mp q.2).2,
        by rw [evalWord_singleton]; exact (Option.some_get _).symm⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      have hq : q.1 ∈ S := (Finset.mem_filter.mp q.2).2
      obtain ⟨q', hq', hev⟩ := hdef q.1 hq
      rw [evalWord_cons] at hev
      have hs := (Option.some_get (hdef_a q.1 hq)).symm
      rw [hs] at hev
      exact ⟨q', hq', hev⟩
    · intro m₁ hm₁ m₂ hm₂ q' h1 h2
      obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm₁)
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm₂)
      have hq₁ : q₁.1 ∈ S := (Finset.mem_filter.mp q₁.2).2
      have hq₂ : q₂.1 ∈ S := (Finset.mem_filter.mp q₂.2).2
      have hs₁ := (Option.some_get (hdef_a q₁.1 hq₁)).symm
      have hs₂ := (Option.some_get (hdef_a q₂.1 hq₂)).symm
      have hev₁ : evalWord A q₁.1 (a :: w) = some q' := by rw [evalWord_cons, hs₁]; exact h1
      have hev₂ : evalWord A q₂.1 (a :: w) = some q' := by rw [evalWord_cons, hs₂]; exact h2
      have hqeq : q₁.1 = q₂.1 := hinj q₁.1 hq₁ q₂.1 hq₂ q' hev₁ hev₂
      exact Option.some.inj ((Option.some_get (hdef_a q₁.1 hq₁)).trans
        (by rw [hqeq]; exact (Option.some_get (hdef_a q₂.1 hq₂)).symm))
    · intro q' hq'
      obtain ⟨q, hq, hev⟩ := hsurj q' hq'
      rw [evalWord_cons] at hev
      have hs := (Option.some_get (hdef_a q hq)).symm
      rw [hs] at hev
      have hqs : q ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
      exact ⟨(A.step q a).get (hdef_a q hq),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hqs⟩, Finset.mem_attach _ _, rfl⟩), hev⟩

omit [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] in
lemma mapsSetTo_append {A : PartialDetAuto α Q} {u v : List α} {S M T : Set Q}
    (hu : MapsSetTo A u S M) (hv : MapsSetTo A v M T) : MapsSetTo A (u ++ v) S T := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨m, hm, hqm⟩ := hu.1 q hq
    obtain ⟨q', hq', hmq'⟩ := hv.1 m hm
    exact ⟨q', hq', by rw [evalWord_append, hqm]; exact hmq'⟩
  · intro q₁ hq₁ q₂ hq₂ q' h1 h2
    obtain ⟨m₁, hm₁, hqm₁⟩ := hu.1 q₁ hq₁
    obtain ⟨m₂, hm₂, hqm₂⟩ := hu.1 q₂ hq₂
    rw [evalWord_append, hqm₁] at h1
    rw [evalWord_append, hqm₂] at h2
    have hmeq : m₁ = m₂ := hv.2.1 m₁ hm₁ m₂ hm₂ q' h1 h2
    subst hmeq
    exact hu.2.1 q₁ hq₁ q₂ hq₂ m₁ hqm₁ hqm₂
  · intro q' hq'
    obtain ⟨m, hm, hmq'⟩ := hv.2.2 q' hq'
    obtain ⟨q, hq, hqm⟩ := hu.2.2 m hm
    exact ⟨q, hq, by rw [evalWord_append, hqm]; exact hmq'⟩

omit [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] in
lemma mapsSetTo_of_perm {A : PartialDetAuto α Q} {e : Q → Option Q} {w : List α}
    {σ : Equiv.Perm (pIm e)} (hw : ∀ q : pIm e, evalWord A q.1 w = some (σ q).1) :
    MapsSetTo A w (pIm e) (pIm e) := by
  refine ⟨fun q hq => ⟨(σ ⟨q, hq⟩).1, (σ ⟨q, hq⟩).2, hw ⟨q, hq⟩⟩, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ q' h1 h2
    have h1' := Option.some.inj ((hw ⟨q₁, hq₁⟩).symm.trans h1)
    have h2' := Option.some.inj ((hw ⟨q₂, hq₂⟩).symm.trans h2)
    have : σ ⟨q₁, hq₁⟩ = σ ⟨q₂, hq₂⟩ := Subtype.ext (h1'.trans h2'.symm)
    exact congrArg Subtype.val (σ.injective this)
  · intro q' hq'
    refine ⟨(σ⁻¹ ⟨q', hq'⟩).1, (σ⁻¹ ⟨q', hq'⟩).2, ?_⟩
    simpa using hw (σ⁻¹ ⟨q', hq'⟩)

/-- Vertices of the strongly connected component of `Ifin` in the `d`-set graph. -/
noncomputable def sccVerts (A : PartialDetAuto α Q) (Ifin : Finset Q) : Finset (Finset Q) :=
  open scoped Classical in
  Finset.univ.filter fun S =>
    (∃ u : List α, MapsSetTo A u (Ifin : Set Q) (S : Set Q)) ∧
    (∃ v : List α, MapsSetTo A v (S : Set Q) (Ifin : Set Q))

omit [Fintype α] [DecidableEq α] [DecidableEq Q] in
lemma mem_sccVerts_iff (A : PartialDetAuto α Q) (Ifin S : Finset Q) :
    S ∈ sccVerts A Ifin ↔
      (∃ u : List α, MapsSetTo A u (Ifin : Set Q) (S : Set Q)) ∧
      (∃ v : List α, MapsSetTo A v (S : Set Q) (Ifin : Set Q)) := by
  classical simp [sccVerts]

omit [Fintype α] [DecidableEq α] [DecidableEq Q] in
lemma base_mem_sccVerts (A : PartialDetAuto α Q) (Ifin : Finset Q) :
    Ifin ∈ sccVerts A Ifin :=
  (mem_sccVerts_iff A Ifin Ifin).mpr
    ⟨⟨[], (mapsSetTo_nil A).mpr rfl⟩, ⟨[], (mapsSetTo_nil A).mpr rfl⟩⟩

omit [Fintype α] [DecidableEq α] [DecidableEq Q] in
lemma sccVerts_card_eq (A : PartialDetAuto α Q) (Ifin S : Finset Q)
    (hS : S ∈ sccVerts A Ifin) : S.card = Ifin.card := by
  obtain ⟨⟨u, hu⟩, _⟩ := (mem_sccVerts_iff A Ifin S).mp hS
  have h1 : Ifin.card ≤ S.card := by
    let f : Ifin → S := fun q => ⟨(hu.1 q.1 q.2).choose, (hu.1 q.1 q.2).choose_spec.1⟩
    have hf : Function.Injective f := fun q₁ q₂ h => Subtype.ext <|
      hu.2.1 q₁.1 q₁.2 q₂.1 q₂.2 (f q₁).1 (hu.1 q₁.1 q₁.2).choose_spec.2
        ((congrArg Subtype.val h) ▸ (hu.1 q₂.1 q₂.2).choose_spec.2)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have h2 : S.card ≤ Ifin.card := by
    let g : S → Ifin := fun q' => ⟨(hu.2.2 q'.1 q'.2).choose, (hu.2.2 q'.1 q'.2).choose_spec.1⟩
    have hg : Function.Injective g := fun q₁ q₂ h => Subtype.ext <| by
      have heq1 := (hu.2.2 q₁.1 q₁.2).choose_spec.2
      have heq2 := (hu.2.2 q₂.1 q₂.2).choose_spec.2
      have hgeq : (g q₁).1 = (g q₂).1 := congrArg Subtype.val h
      have h1' : evalWord A (g q₁).1 u = some q₁.1 := heq1
      rw [hgeq] at h1'
      exact Option.some.inj (h1'.symm.trans heq2)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg
  omega

/-- Edges of the SCC: `(S, a)` with `S ∈ V`, `stepSet A S a = some T`, and `T ∈ V`. -/
noncomputable def sccEdges (A : PartialDetAuto α Q) (Ifin : Finset Q) : Finset (Finset Q × α) :=
  open scoped Classical in
  (sccVerts A Ifin).biUnion fun S =>
    (Finset.univ.filter fun a : α =>
      ∃ T ∈ sccVerts A Ifin, MapsSetTo A [a] (S : Set Q) (T : Set Q)).image fun a => (S, a)

/-- Noncomputable target vertex of a valid edge. -/
noncomputable def edgeDst (A : PartialDetAuto α Q) (Ifin : Finset Q) (ed : Finset Q × α) : Finset Q :=
  open scoped Classical in
  if h : ∃ T ∈ sccVerts A Ifin, MapsSetTo A [ed.2] (ed.1 : Set Q) (T : Set Q)
  then h.choose else ed.1

lemma mem_sccEdges_iff (A : PartialDetAuto α Q) (Ifin : Finset Q) (ed : Finset Q × α) :
    ed ∈ sccEdges A Ifin ↔
      ed.1 ∈ sccVerts A Ifin ∧
      ∃ T ∈ sccVerts A Ifin, MapsSetTo A [ed.2] (ed.1 : Set Q) (T : Set Q) := by
  classical
  simp only [sccEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, hS, a, ha, rfl⟩; exact ⟨hS, ha⟩
  · rintro ⟨hS, ha⟩; exact ⟨ed.1, hS, ed.2, ha, rfl⟩

lemma mapsSetTo_edgeDst {A : PartialDetAuto α Q} {Ifin : Finset Q} {ed : Finset Q × α}
    (hed : ed ∈ sccEdges A Ifin) :
    ed.1 ∈ sccVerts A Ifin ∧
    edgeDst A Ifin ed ∈ sccVerts A Ifin ∧
    MapsSetTo A [ed.2] (ed.1 : Set Q) (edgeDst A Ifin ed : Set Q) := by
  classical
  obtain ⟨hS, hex⟩ := (mem_sccEdges_iff A Ifin ed).mp hed
  simp only [edgeDst, dite_eq_left hex]
  exact ⟨hS, hex.choose_spec.1, hex.choose_spec.2⟩

/-- For any edge `ed`, `MapsSetTo A [ed.2] ed.1 T` forces `T = edgeDst A Ifin ed`. -/
lemma edgeDst_unique {A : PartialDetAuto α Q} {Ifin : Finset Q} {ed : Finset Q × α}
    {T : Finset Q} (hed : ed ∈ sccEdges A Ifin) (hT : MapsSetTo A [ed.2] (ed.1 : Set Q) (T : Set Q)) :
    T = edgeDst A Ifin ed := by
  have h1 := (mapsSetTo_edgeDst hed).2.2
  have hs1 := (stepSet_eq_some_iff A ed.1 T ed.2).mpr hT
  have hs2 := (stepSet_eq_some_iff A ed.1 (edgeDst A Ifin ed) ed.2).mpr h1
  exact Option.some.inj (hs1.symm.trans hs2)

/-- The bijection `Ifin ≃ S` induced by a word `w` with `MapsSetTo A w Ifin S`. -/
noncomputable def mapsEquiv {A : PartialDetAuto α Q} {Ifin S : Finset Q} {w : List α}
    (hw : MapsSetTo A w (Ifin : Set Q) (S : Set Q)) : Equiv Ifin S :=
  Equiv.ofBijective
    (fun q => ⟨(hw.1 q.1 q.2).choose, (hw.1 q.1 q.2).choose_spec.1⟩)
    ⟨fun q₁ q₂ h => Subtype.ext <| by
      have heq : (hw.1 q₁.1 q₁.2).choose = (hw.1 q₂.1 q₂.2).choose := congrArg Subtype.val h
      exact hw.2.1 q₁.1 q₁.2 q₂.1 q₂.2 _ (hw.1 q₁.1 q₁.2).choose_spec.2
        (heq.symm ▸ (hw.1 q₂.1 q₂.2).choose_spec.2),
     fun q' => by
      obtain ⟨q, hq, hqq'⟩ := hw.2.2 q'.1 q'.2
      refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
      exact Option.some.inj ((hw.1 q hq).choose_spec.2.symm.trans hqq')⟩

omit [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] in
lemma mapsEquiv_eval {A : PartialDetAuto α Q} {Ifin S : Finset Q} {w : List α}
    (hw : MapsSetTo A w (Ifin : Set Q) (S : Set Q)) (q : Ifin) :
    evalWord A q.1 w = some (mapsEquiv hw q).1 :=
  (hw.1 q.1 q.2).choose_spec.2

/-- Shortest word length reaching `S` from `Ifin` within `sccVerts`. -/
noncomputable def sccDist (A : PartialDetAuto α Q) (Ifin S : Finset Q) : ℕ :=
  open scoped Classical in
  if h : ∃ u : List α, MapsSetTo A u (Ifin : Set Q) (S : Set Q)
  then Nat.find (show ∃ n, ∃ u : List α, u.length = n ∧ MapsSetTo A u (Ifin : Set Q) (S : Set Q)
    from ⟨h.choose.length, h.choose, rfl, h.choose_spec⟩)
  else 0

omit [Fintype α] [DecidableEq α] [DecidableEq Q] in
lemma sccDist_spec {A : PartialDetAuto α Q} {Ifin S : Finset Q} (hS : S ∈ sccVerts A Ifin) :
    ∃ u : List α, u.length = sccDist A Ifin S ∧ MapsSetTo A u (Ifin : Set Q) (S : Set Q) := by
  classical
  have hex : ∃ u : List α, MapsSetTo A u (Ifin : Set Q) (S : Set Q) := ((mem_sccVerts_iff A Ifin S).mp hS).1
  simp only [sccDist, dite_eq_left hex]
  exact Nat.find_spec (show ∃ n, ∃ u : List α, u.length = n ∧ MapsSetTo A u (Ifin : Set Q) (S : Set Q)
    from ⟨hex.choose.length, hex.choose, rfl, hex.choose_spec⟩)

omit [Fintype α] [DecidableEq α] [DecidableEq Q] in
lemma sccDist_le {A : PartialDetAuto α Q} {Ifin S : Finset Q} {u : List α}
    (hS : S ∈ sccVerts A Ifin) (hu : MapsSetTo A u (Ifin : Set Q) (S : Set Q)) :
    sccDist A Ifin S ≤ u.length := by
  classical
  have hex : ∃ u : List α, MapsSetTo A u (Ifin : Set Q) (S : Set Q) := ((mem_sccVerts_iff A Ifin S).mp hS).1
  simp only [sccDist, dite_eq_left hex]
  exact Nat.find_min' _ ⟨u, rfl, hu⟩

omit [Fintype α] [DecidableEq α] [DecidableEq Q] in
lemma sccDist_eq_zero_iff {A : PartialDetAuto α Q} {Ifin S : Finset Q}
    (hS : S ∈ sccVerts A Ifin) : sccDist A Ifin S = 0 ↔ S = Ifin := by
  constructor
  · intro h0
    obtain ⟨u, hlen, hu⟩ := sccDist_spec hS
    have : u = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
    subst this
    exact Finset.coe_injective ((mapsSetTo_nil A).mp hu).symm
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (sccDist_le hS ((mapsSetTo_nil A).mpr rfl))

/-- For every non-base vertex `S ∈ V \ {Ifin}`, splitting a shortest word at its last letter
gives a tree edge `(pred(S), a)` pointing to `S` with `dist(pred(S)) < dist(S)`. -/
lemma exists_treeEdge {A : PartialDetAuto α Q} {Ifin S : Finset Q}
    (hS : S ∈ sccVerts A Ifin) (hne : S ≠ Ifin) :
    ∃ (ed : Finset Q × α), ed ∈ sccEdges A Ifin ∧ edgeDst A Ifin ed = S ∧
      sccDist A Ifin ed.1 < sccDist A Ifin S := by
  obtain ⟨u, hlen, hu⟩ := sccDist_spec hS
  have hdpos : 0 < sccDist A Ifin S :=
    Nat.pos_of_ne_zero fun h0 => hne ((sccDist_eq_zero_iff hS).mp h0)
  have hupos : 0 < u.length := by omega
  let p := u.dropLast
  let a := u.getLast (List.ne_nil_of_length_pos hupos)
  have hu_eq : p ++ [a] = u := List.dropLast_append_getLast (List.ne_nil_of_length_pos hupos)
  rw [← hu_eq] at hu
  -- Build intermediate set `M` reached by `p`
  have hdef_p : ∀ q ∈ Ifin, (evalWord A q p).isSome := fun q hq => by
    obtain ⟨q', _, hq'⟩ := hu.1 q hq
    rw [evalWord_append] at hq'
    cases hp : evalWord A q p with
    | none => simp [hp] at hq'
    | some m => simp
  let M : Finset Q := Ifin.attach.image fun q => (evalWord A q.1 p).get (hdef_p q.1 q.2)
  have hpm : MapsSetTo A p (Ifin : Set Q) (M : Set Q) := by
    refine ⟨fun q hq => ⟨(evalWord A q p).get (hdef_p q hq),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩),
        (Option.some_get _).symm⟩, ?_, ?_⟩
    · intro q₁ hq₁ q₂ hq₂ m h1 h2
      obtain ⟨q', _, hq'⟩ := hu.1 q₁ hq₁
      rw [evalWord_append, h1] at hq'
      have h2' : evalWord A q₂ (p ++ [a]) = some q' := by rw [evalWord_append, h2]; exact hq'
      have h1' : evalWord A q₁ (p ++ [a]) = some q' := by rw [evalWord_append, h1]; exact hq'
      exact hu.2.1 q₁ hq₁ q₂ hq₂ q' h1' h2'
    · intro m hm
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      exact ⟨q.1, q.2, (Option.some_get _).symm⟩
  have hma : MapsSetTo A [a] (M : Set Q) (S : Set Q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      obtain ⟨q', hq', hev⟩ := hu.1 q.1 q.2
      rw [evalWord_append, (Option.some_get (hdef_p q.1 q.2)).symm] at hev
      exact ⟨q', hq', hev⟩
    · intro m₁ hm₁ m₂ hm₂ q' h1 h2
      obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm₁)
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm₂)
      have h1' : evalWord A q₁.1 (p ++ [a]) = some q' := by
        rw [evalWord_append, (Option.some_get (hdef_p q₁.1 q₁.2)).symm]; exact h1
      have h2' : evalWord A q₂.1 (p ++ [a]) = some q' := by
        rw [evalWord_append, (Option.some_get (hdef_p q₂.1 q₂.2)).symm]; exact h2
      have hqeq := hu.2.1 q₁.1 q₁.2 q₂.1 q₂.2 q' h1' h2'
      exact Option.some.inj (Option.some_get _ |>.trans (by rw [hqeq]; exact (Option.some_get _).symm))
    · intro q' hq'
      obtain ⟨q, hq, hev⟩ := hu.2.2 q' hq'
      rw [evalWord_append, (Option.some_get (hdef_p q hq)).symm] at hev
      exact ⟨(evalWord A q p).get (hdef_p q hq),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩), hev⟩
  obtain ⟨v, hv⟩ := ((mem_sccVerts_iff A Ifin S).mp hS).2
  have hM : M ∈ sccVerts A Ifin :=
    (mem_sccVerts_iff A Ifin M).mpr ⟨⟨p, hpm⟩, ⟨[a] ++ v, mapsSetTo_append hma hv⟩⟩
  have hed : (M, a) ∈ sccEdges A Ifin :=
    (mem_sccEdges_iff A Ifin (M, a)).mpr ⟨hM, S, hS, hma⟩
  have hdst : edgeDst A Ifin (M, a) = S := (edgeDst_unique hed hma).symm
  have hdist : sccDist A Ifin M < sccDist A Ifin S := by
    have h1 := sccDist_le hM hpm
    have h2 : p.length < u.length := by rw [← hu_eq]; simp
    omega
  exact ⟨(M, a), hed, hdst, hdist⟩

attribute [local irreducible] sccVerts edgeDst mapsEquiv

/-- The branching estimate for every finite nonempty prefix code:
`k ≤ E - V + 1 ≤ 1 + Nat.choose (X.card - 1) d`. -/
theorem branching_genCount_le (X : Finset (List α)) (hXne : X.Nonempty)
    (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α)))
    (e : Q → Option Q) (he : IsIdempotent A e) (hd : 1 ≤ (pIm e).ncard)
    (H : Subgroup (Equiv.Perm (pIm e)))
    (hH : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e) :
    ∃ (S : Finset H), Subgroup.closure (S : Set H) = ⊤ ∧
      S.card ≤ 1 + Nat.choose (X.card - 1) (pIm e).ncard := by
  classical
  obtain ⟨_, hdeg_pos, hsum_le⟩ := trimMinimal_of_prefixCode_props X hXne hcode A htrim
  let Ifin : Finset Q := Finset.univ.filter fun q => q ∈ pIm e
  have hIfin : (Ifin : Set Q) = pIm e := by ext q; simp [Ifin]
  have hIfin_card : Ifin.card = (pIm e).ncard := by rw [← hIfin, Set.ncard_coe_finset]
  have hfinI : (pIm e).Finite := Set.toFinite _
  let V := sccVerts A Ifin
  let E := sccEdges A Ifin
  -- Build spanning tree `T` by picking one incoming edge for each `S ∈ V.erase Ifin`
  have hchoice : ∀ S : Finset Q, S ∈ V.erase Ifin →
      ∃ ed ∈ E, edgeDst A Ifin ed = S ∧ sccDist A Ifin ed.1 < sccDist A Ifin S := fun S hS =>
    exists_treeEdge (Finset.mem_erase.mp hS).2 (Finset.mem_erase.mp hS).1
  choose treeEd htree_mem htree_dst htree_dist using hchoice
  obtain ⟨T, hT_sub, hT_card, hT_inv⟩ : ∃ T : Finset (Finset Q × α),
      T ⊆ E ∧ T.card = V.card - 1 ∧
      ∀ ed ∈ T, ∃ (S : Finset Q) (hS : S ∈ V.erase Ifin), ed = treeEd S hS := by
    let T0 : Finset (Finset Q × α) := (V.erase Ifin).attach.image fun S => treeEd S.1 S.2
    have hT0_sub : T0 ⊆ E := fun ed hed => by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hed; exact htree_mem S.1 S.2
    have hT0_card : T0.card = V.card - 1 := by
      have hinj : Function.Injective (fun S : {S // S ∈ V.erase Ifin} => treeEd S.1 S.2) := by
        intro S₁ S₂ h; apply Subtype.ext; dsimp only at h
        rw [← htree_dst S₁.1 S₁.2, ← htree_dst S₂.1 S₂.2, h]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
        Finset.card_erase_of_mem (base_mem_sccVerts A Ifin)]
    exact ⟨T0, hT0_sub, hT0_card, fun ed hed => by
      obtain ⟨⟨S, hS⟩, _, rfl⟩ := Finset.mem_image.mp hed; exact ⟨S, hS, rfl⟩⟩
  -- Define the canonical tree word `tw S` recursively along `treeEd`
  obtain ⟨tw, htw_eq⟩ : ∃ tw : Finset Q → List α, ∀ S : Finset Q, tw S =
      if hS : S ∈ V.erase Ifin then tw (treeEd S hS).1 ++ [(treeEd S hS).2] else [] := by
    let F : ∀ S : Finset Q, (∀ S', sccDist A Ifin S' < sccDist A Ifin S → List α) → List α :=
      fun S rec =>
        if hS : S ∈ V.erase Ifin then
          rec (treeEd S hS).1 (htree_dist S hS) ++ [(treeEd S hS).2]
        else []
    exact ⟨WellFounded.fix (measure (sccDist A Ifin)).wf F,
      fun S => WellFounded.fix_eq (measure (sccDist A Ifin)).wf F S⟩
  have htw_base : tw Ifin = [] := by rw [htw_eq Ifin, dite_eq_right (by simp)]
  have htw_step : ∀ (S : Finset Q) (hS : S ∈ V.erase Ifin),
      tw S = tw (treeEd S hS).1 ++ [(treeEd S hS).2] := by
    intro S hS; rw [htw_eq S, dite_eq_left hS]
  have htw_maps : ∀ S ∈ V, MapsSetTo A (tw S) (Ifin : Set Q) (S : Set Q) := by
    suffices h : ∀ n : ℕ, ∀ S ∈ V, sccDist A Ifin S ≤ n →
        MapsSetTo A (tw S) (Ifin : Set Q) (S : Set Q) from fun S hS => h _ S hS le_rfl
    intro n
    induction n with
    | zero =>
      intro S hS hd0
      have hSeq : S = Ifin := (sccDist_eq_zero_iff hS).mp (Nat.eq_zero_of_le_zero hd0)
      subst hSeq; rw [htw_base]; exact (mapsSetTo_nil A).mpr rfl
    | succ n ih =>
      intro S hS hdn
      by_cases hSeq : S = Ifin
      · subst hSeq; rw [htw_base]; exact (mapsSetTo_nil A).mpr rfl
      · have hSerase : S ∈ V.erase Ifin := Finset.mem_erase.mpr ⟨hSeq, hS⟩
        rw [htw_step S hSerase]
        have hmem := mapsSetTo_edgeDst (htree_mem S hSerase)
        have hpred_d : sccDist A Ifin (treeEd S hSerase).1 ≤ n := by
          have := htree_dist S hSerase; omega
        have h1 := ih (treeEd S hSerase).1 hmem.1 hpred_d
        have h2 : MapsSetTo A [(treeEd S hSerase).2] ((treeEd S hSerase).1 : Set Q) (S : Set Q) := by
          simpa [htree_dst S hSerase] using hmem.2.2
        exact mapsSetTo_append h1 h2
  -- Numbering bijection `φ S : Ifin ≃ S` for each `S ∈ V`
  let φ : ∀ S : Finset Q, S ∈ V → Equiv Ifin S := fun S hS => mapsEquiv (htw_maps S hS)
  have hφ_base : ∀ q : Ifin, (φ Ifin (base_mem_sccVerts A Ifin) q).1 = q.1 := by
    intro q
    have h1 := mapsEquiv_eval (htw_maps Ifin (base_mem_sccVerts A Ifin)) q
    change evalWord A q.1 (tw Ifin) = some (φ Ifin (base_mem_sccVerts A Ifin) q).1 at h1
    rw [htw_base, evalWord_nil] at h1
    exact (Option.some.inj h1).symm
  -- Convert between `pIm e` and `Ifin`
  let eIfin : pIm e ≃ Ifin :=
    { toFun := fun q => ⟨q.1, by rw [← Finset.mem_coe, hIfin]; exact q.2⟩
      invFun := fun q => ⟨q.1, by rw [← hIfin]; exact q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Edge permutation `edgePerm ed hed : Equiv.Perm (pIm e)` (reading order)
  let edgePerm : ∀ ed ∈ E, Equiv.Perm (pIm e) := fun ed hed =>
    let hm := mapsSetTo_edgeDst hed
    let σ1 := φ ed.1 hm.1
    let σa := mapsEquiv hm.2.2
    let σ2 := φ (edgeDst A Ifin ed) hm.2.1
    eIfin.trans ((σ1.trans σa).trans σ2.symm) |>.trans eIfin.symm
  have hedgePerm_eval : ∀ (ed : Finset Q × α) (hed : ed ∈ E) (q : pIm e),
      let hm := mapsSetTo_edgeDst hed
      evalWord A (φ ed.1 hm.1 (eIfin q)).1 [ed.2] =
        some (φ (edgeDst A Ifin ed) hm.2.1 (eIfin (edgePerm ed hed q))).1 := by
    intro ed hed q
    have hm := mapsSetTo_edgeDst hed
    have h1 := mapsEquiv_eval hm.2.2 (φ ed.1 hm.1 (eIfin q))
    simpa [edgePerm, Equiv.trans_apply, Equiv.apply_symm_apply] using h1
  -- Every edge permutation belongs to `H`
  have hedgePerm_mem : ∀ (ed : Finset Q × α) (hed : ed ∈ E), edgePerm ed hed ∈ H := by
    intro ed hed
    change edgePerm ed hed ∈ (H : Set (Equiv.Perm (pIm e)))
    rw [hH, maxSubgroupPermSet_iff_words he hfinI]
    have hm := mapsSetTo_edgeDst hed
    obtain ⟨v, hv⟩ := ((mem_sccVerts_iff A Ifin _).mp hm.2.1).2
    have h1 := mapsSetTo_append (htw_maps ed.1 hm.1) (mapsSetTo_append hm.2.2 hv)
    have h2 := mapsSetTo_append (htw_maps (edgeDst A Ifin ed) hm.2.1) hv
    let σ₁ : Equiv.Perm (pIm e) := (eIfin.trans (mapsEquiv h1)).trans eIfin.symm
    let σ₂ : Equiv.Perm (pIm e) := (eIfin.trans (mapsEquiv h2)).trans eIfin.symm
    have hσ₁_mem : σ₁ ∈ H := by
      change σ₁ ∈ (H : Set (Equiv.Perm (pIm e)))
      rw [hH, maxSubgroupPermSet_iff_words he hfinI]
      exact ⟨tw ed.1 ++ ([ed.2] ++ v), fun q => mapsEquiv_eval h1 (eIfin q)⟩
    have hσ₂_mem : σ₂ ∈ H := by
      change σ₂ ∈ (H : Set (Equiv.Perm (pIm e)))
      rw [hH, maxSubgroupPermSet_iff_words he hfinI]
      exact ⟨tw (edgeDst A Ifin ed) ++ v, fun q => mapsEquiv_eval h2 (eIfin q)⟩
    have hperm_eq : edgePerm ed hed = σ₂⁻¹ * σ₁ := by
      ext q
      have hev1 : evalWord A q.1 (tw ed.1 ++ ([ed.2] ++ v)) = some (σ₁ q).1 :=
        mapsEquiv_eval h1 (eIfin q)
      have hev2 : evalWord A (edgePerm ed hed q).1 (tw (edgeDst A Ifin ed) ++ v) =
          some (σ₂ (edgePerm ed hed q)).1 :=
        mapsEquiv_eval h2 (eIfin (edgePerm ed hed q))
      have hev_lhs : evalWord A q.1 (tw ed.1 ++ ([ed.2] ++ v)) =
          some (σ₂ (edgePerm ed hed q)).1 := by
        rw [evalWord_append]
        have htw1 := mapsEquiv_eval (htw_maps ed.1 hm.1) (eIfin q)
        change evalWord A q.1 (tw ed.1) = some (φ ed.1 hm.1 (eIfin q)).1 at htw1
        rw [htw1, Option.bind_some, evalWord_append, hedgePerm_eval ed hed q, Option.bind_some]
        have htw2 := mapsEquiv_eval (htw_maps (edgeDst A Ifin ed) hm.2.1) (eIfin (edgePerm ed hed q))
        change evalWord A (edgePerm ed hed q).1 (tw (edgeDst A Ifin ed)) =
          some (φ (edgeDst A Ifin ed) hm.2.1 (eIfin (edgePerm ed hed q))).1 at htw2
        rw [evalWord_append, htw2, Option.bind_some] at hev2
        exact hev2
      have hseq : σ₁ q = σ₂ (edgePerm ed hed q) :=
        Subtype.ext (Option.some.inj (hev1.symm.trans hev_lhs))
      have : (σ₂⁻¹ * σ₁) q = edgePerm ed hed q := by
        apply σ₂.injective
        rw [show σ₂ ((σ₂⁻¹ * σ₁) q) = σ₁ q by change (σ₂ * σ₂⁻¹) (σ₁ q) = σ₁ q; simp, hseq]
      exact congrArg Subtype.val this.symm
    rw [hperm_eq]
    exact (maxSubgroupPermSet_iff_words he hfinI _).mp (hH ▸ H.mul_mem (H.inv_mem hσ₂_mem) hσ₁_mem)
  -- Every tree edge has `edgePerm = 1`
  have hedgePerm_tree : ∀ (ed : Finset Q × α) (hedT : ed ∈ T) (hedE : ed ∈ E),
      edgePerm ed hedE = 1 := by
    intro ed hedT hedE
    obtain ⟨S, hS, rfl⟩ := hT_inv ed hedT
    have hm := mapsSetTo_edgeDst hedE
    have hdst : edgeDst A Ifin (treeEd S hS) = S := htree_dst S hS
    ext q
    simp only [Equiv.Perm.coe_one, id_eq]
    have hleft : evalWord A q.1 (tw S) =
        some (φ (edgeDst A Ifin (treeEd S hS)) hm.2.1 (eIfin (edgePerm (treeEd S hS) hedE q))).1 := by
      rw [htw_step S hS, evalWord_append]
      have h1 := mapsEquiv_eval (htw_maps (treeEd S hS).1 hm.1) (eIfin q)
      change evalWord A q.1 (tw (treeEd S hS).1) = some (φ (treeEd S hS).1 hm.1 (eIfin q)).1 at h1
      rw [h1]
      simp only [Option.bind_some]
      exact hedgePerm_eval (treeEd S hS) hedE q
    have hright : evalWord A q.1 (tw S) =
        some (φ S (Finset.mem_erase.mp hS).2 (eIfin q)).1 :=
      mapsEquiv_eval (htw_maps S (Finset.mem_erase.mp hS).2) (eIfin q)
    have hval_eq : (φ (edgeDst A Ifin (treeEd S hS)) hm.2.1
        (eIfin (edgePerm (treeEd S hS) hedE q))).1 =
        (φ S (Finset.mem_erase.mp hS).2 (eIfin q)).1 :=
      Option.some.inj (hleft.symm.trans hright)
    have hS_eq : ∀ (T₁ T₂ : Finset Q) (h₁ : T₁ ∈ V) (h₂ : T₂ ∈ V) (heq : T₁ = T₂) (x y : Ifin),
        (φ T₁ h₁ x).1 = (φ T₂ h₂ y).1 → x = y := by
      intro T₁ T₂ h₁ h₂ heq x y hxy; subst heq
      exact (φ T₁ h₁).injective (Subtype.ext hxy)
    exact congrArg Subtype.val
      (eIfin.injective (hS_eq _ _ hm.2.1 (Finset.mem_erase.mp hS).2 hdst _ _ hval_eq))
  -- Generating set: `{edgePerm ed | ed ∈ E \ T}`
  obtain ⟨genSet, hgen_mem, hgen_card⟩ : ∃ genSet : Finset H,
      (∀ (ed : Finset Q × α) (hed : ed ∈ E), ed ∉ T →
        (⟨edgePerm ed hed, hedgePerm_mem ed hed⟩ : H) ∈ genSet) ∧
      genSet.card ≤ (E \ T).card := by
    let gS : Finset H := (E \ T).attach.image fun ed =>
      ⟨edgePerm ed.1 (Finset.mem_sdiff.mp ed.2).1,
       hedgePerm_mem ed.1 (Finset.mem_sdiff.mp ed.2).1⟩
    exact ⟨gS,
      fun ed hed hnot => Finset.mem_image.mpr
        ⟨⟨ed, Finset.mem_sdiff.mpr ⟨hed, hnot⟩⟩, Finset.mem_attach _ _, rfl⟩,
      Finset.card_image_le.trans (by rw [Finset.card_attach])⟩
  have hgen_eq : Subgroup.closure (genSet : Set H) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨σ, hσ⟩ _
    have hσ_mem : σ ∈ maxSubgroupPermSet A e := hH ▸ hσ
    obtain ⟨w, hw⟩ := (maxSubgroupPermSet_iff_words he hfinI σ).mp hσ_mem
    have hwalk : ∀ (w : List α) (S : Finset Q) (hS : S ∈ V)
        (hw : MapsSetTo A w (S : Set Q) (Ifin : Set Q)),
        ∃ g ∈ Subgroup.closure (genSet : Set H),
          ∀ q : pIm e, evalWord A (φ S hS (eIfin q)).1 w = some (g.1 q).1 := by
      intro w
      induction w with
      | nil =>
        intro S hS hw
        have hSeq : S = Ifin := Finset.coe_injective ((mapsSetTo_nil A).mp hw)
        subst hSeq
        refine ⟨1, Subgroup.one_mem _, fun q => ?_⟩
        simp [evalWord_nil, hφ_base (eIfin q)]; rfl
      | cons a rest ih =>
        intro S hS hw
        obtain ⟨M, hSa, hMr⟩ := mapsSetTo_cons hw
        have hM_in : M ∈ V := by
          obtain ⟨⟨u, hu⟩, _⟩ := (mem_sccVerts_iff A Ifin S).mp hS
          exact (mem_sccVerts_iff A Ifin M).mpr
            ⟨⟨u ++ [a], mapsSetTo_append hu hSa⟩, ⟨rest, hMr⟩⟩
        have hedE : (S, a) ∈ E :=
          (mem_sccEdges_iff A Ifin (S, a)).mpr ⟨hS, M, hM_in, hSa⟩
        have hdst : edgeDst A Ifin (S, a) = M := (edgeDst_unique hedE hSa).symm
        obtain ⟨g₂, hg₂, hg₂_ev⟩ := ih M hM_in hMr
        let g₁ : H := ⟨edgePerm (S, a) hedE, hedgePerm_mem (S, a) hedE⟩
        have hg₁ : g₁ ∈ Subgroup.closure (genSet : Set H) := by
          by_cases hT : (S, a) ∈ T
          · have h1 : g₁ = 1 := Subtype.ext (hedgePerm_tree (S, a) hT hedE)
            rw [h1]; exact Subgroup.one_mem _
          · apply Subgroup.subset_closure
            exact hgen_mem (S, a) hedE hT
        refine ⟨g₂ * g₁, Subgroup.mul_mem (Subgroup.closure (genSet : Set H)) hg₂ hg₁, fun q => ?_⟩
        rw [evalWord_cons]
        have hstep_ev := hedgePerm_eval (S, a) hedE q
        dsimp only at hstep_ev
        rw [evalWord_singleton] at hstep_ev
        rw [hstep_ev]
        simp only [Option.bind_some]
        have heq_dst : ∀ (T₁ T₂ : Finset Q) (h₁ : T₁ ∈ V) (h₂ : T₂ ∈ V) (heq : T₁ = T₂) (x : Ifin),
            (φ T₁ h₁ x).1 = (φ T₂ h₂ x).1 := by
          intro T₁ T₂ h₁ h₂ heq x; subst heq; rfl
        rw [heq_dst _ _ (mapsSetTo_edgeDst hedE).2.1 hM_in hdst]
        exact hg₂_ev (g₁.1 q)
    have hmw : MapsSetTo A w (Ifin : Set Q) (Ifin : Set Q) := by
      rw [hIfin]; exact mapsSetTo_of_perm hw
    obtain ⟨g, hg, hgev⟩ := hwalk w Ifin (base_mem_sccVerts A Ifin) hmw
    have hgeq : g = ⟨σ, hσ⟩ := by
      apply Subtype.ext; ext q
      have h1 := hgev q
      rw [hφ_base (eIfin q)] at h1
      exact Option.some.inj (h1.symm.trans (hw q))
    rwa [← hgeq]
  -- Cardinality bound

  have hsdiff_card : (E \ T).card = E.card - T.card := Finset.card_sdiff_of_subset hT_sub
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨Ifin, base_mem_sccVerts A Ifin⟩
  have hEV_le_choose : E.card - T.card ≤ 1 + Nat.choose (X.card - 1) (pIm e).ncard := by
    by_cases hE0 : E.card = 0
    · simp [hE0]
    · have hout_pos : ∀ S ∈ V, 1 ≤ (Finset.univ.filter fun a : α =>
          ∃ T' ∈ V, MapsSetTo A [a] (S : Set Q) (T' : Set Q)).card := by
        intro S hS
        by_cases hV1 : V.card = 1
        · obtain ⟨ed, hed⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE0)
          have hm := mapsSetTo_edgeDst hed
          have hSeq : ed.1 = S := Finset.card_le_one.mp (le_of_eq hV1) ed.1 hm.1 S hS
          subst hSeq
          exact Finset.card_pos.mpr ⟨ed.2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ ed.2, edgeDst A Ifin ed, hm.2.1, hm.2.2⟩⟩
        · by_cases hSeq : S = Ifin
          · subst hSeq
            have hex : ∃ S' ∈ V, S' ≠ Ifin := by
              by_contra hall; push Not at hall
              have : V.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
                (hall a ha).trans (hall b hb).symm
              omega
            obtain ⟨S', hS', hne⟩ := hex
            obtain ⟨u, hu⟩ := ((mem_sccVerts_iff A Ifin S').mp hS').1
            obtain ⟨v, hv⟩ := ((mem_sccVerts_iff A Ifin S').mp hS').2
            cases u with
            | nil => exact (hne (Finset.coe_injective ((mapsSetTo_nil A).mp hu)).symm).elim
            | cons a rest =>
              obtain ⟨M, hMa, hMr⟩ := mapsSetTo_cons hu
              have hM_in : M ∈ V := (mem_sccVerts_iff A Ifin M).mpr
                ⟨⟨[a], hMa⟩, ⟨rest ++ v, mapsSetTo_append hMr hv⟩⟩
              exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, M, hM_in, hMa⟩⟩
          · obtain ⟨v, hv⟩ := ((mem_sccVerts_iff A Ifin S).mp hS).2
            cases v with
            | nil => exact (hSeq (Finset.coe_injective ((mapsSetTo_nil A).mp hv))).elim
            | cons a rest =>
              obtain ⟨M, hMa, hMr⟩ := mapsSetTo_cons hv
              obtain ⟨u, hu⟩ := ((mem_sccVerts_iff A Ifin S).mp hS).1
              have hM_in : M ∈ V := (mem_sccVerts_iff A Ifin M).mpr
                ⟨⟨u ++ [a], mapsSetTo_append hu hMa⟩, ⟨rest, hMr⟩⟩
              exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, M, hM_in, hMa⟩⟩
      let outE := fun S : Finset Q => (Finset.univ.filter fun a : α =>
        ∃ T' ∈ V, MapsSetTo A [a] (S : Set Q) (T' : Set Q)).card
      have hE_sum : E.card = ∑ S ∈ V, outE S := by
        show (sccEdges A Ifin).card = ∑ S ∈ V, outE S
        unfold sccEdges
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun S _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro S₁ _ S₂ _ hne
          refine Finset.disjoint_left.mpr fun ed h1 h2 => ?_
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj heq).1.symm
      have hsum_add : (∑ S ∈ V, (outE S - 1)) + V.card = E.card := by
        rw [hE_sum]
        calc (∑ S ∈ V, (outE S - 1)) + V.card
            = ∑ S ∈ V, ((outE S - 1) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ S ∈ V, outE S :=
              Finset.sum_congr rfl fun S hS => Nat.sub_add_cancel (hout_pos S hS)
      let c : Q → ℕ := fun q => outDeg A q - 1
      have hout_le_prod : ∀ S ∈ V, outE S - 1 ≤ ∏ q ∈ S, c q := by
        intro S hS
        have hSne : S.Nonempty := by
          have : S.card = (pIm e).ncard := (sccVerts_card_eq A Ifin S hS).trans hIfin_card
          exact Finset.card_pos.mp (by omega)
        refine le_prod_of_forall_le S hSne c (outE S - 1) fun q hq => ?_
        have hsub : (Finset.univ.filter fun a : α =>
            ∃ T' ∈ V, MapsSetTo A [a] (S : Set Q) (T' : Set Q)) ⊆
            (Finset.univ.filter fun a : α => (A.step q a).isSome) := by
          intro a ha
          obtain ⟨T', _, hT'⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨q', _, hq'⟩ := hT'.1 q hq
          rw [evalWord_singleton] at hq'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [hq']⟩
        exact Nat.sub_le_sub_right (Finset.card_le_card hsub) 1
      have hV_sub : V ⊆ (Finset.univ : Finset Q).powersetCard (pIm e).ncard := by
        intro S hS
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (sccVerts_card_eq A Ifin S hS).trans hIfin_card⟩
      have hEV_bound : ∑ S ∈ V, (outE S - 1) ≤ Nat.choose (X.card - 1) (pIm e).ncard :=
        calc ∑ S ∈ V, (outE S - 1)
            ≤ ∑ S ∈ V, ∏ q ∈ S, c q := Finset.sum_le_sum hout_le_prod
          _ ≤ ∑ S ∈ (Finset.univ : Finset Q).powersetCard (pIm e).ncard, ∏ q ∈ S, c q :=
              Finset.sum_le_sum_of_subset hV_sub
          _ ≤ Nat.choose (∑ q : Q, c q) (pIm e).ncard :=
              sum_powersetCard_prod_le_choose c (pIm e).ncard
          _ ≤ Nat.choose (X.card - 1) (pIm e).ncard :=
              Nat.choose_le_choose _ hsum_le
      calc E.card - T.card
          = 1 + ∑ S ∈ V, (outE S - 1) := by rw [hT_card]; omega
        _ ≤ 1 + Nat.choose (X.card - 1) (pIm e).ncard := Nat.add_le_add_left hEV_bound 1
  refine ⟨genSet, hgen_eq, ?_⟩
  exact le_trans hgen_card (by rw [hsdiff_card]; exact hEV_le_choose)

end BranchingBound

/-! ### Main Section 2 theorems -/

/-- The branching estimate `k ≤ 1 + Nat.choose (X.card - 1) d` for any finite nonempty
prefix code and any full maximal subgroup of its syntactic monoid. -/
theorem prefixCode_rank_le_one_add_choose {α Q : Type*} [Fintype α] [DecidableEq α]
    [Fintype Q] (X : Finset (List α)) (hXne : X.Nonempty)
    (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α)))
    (e : Q → Option Q) (he : IsIdempotent A e) (hd : 1 ≤ (pIm e).ncard)
    (H : Subgroup (Equiv.Perm (pIm e)))
    (hH : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e)
    (k : ℕ) (hk : HasMinGenCount H k) :
    k ≤ 1 + Nat.choose (X.card - 1) (pIm e).ncard := by
  classical
  obtain ⟨S, hScl, hScard⟩ := branching_genCount_le X hXne hcode A htrim e he hd H hH
  let S' : Finset (Equiv.Perm (pIm e)) := S.image Subtype.val
  have hS'_cl : Subgroup.closure (S' : Set (Equiv.Perm (pIm e))) = H := by
    have := congrArg (Subgroup.map H.subtype) hScl
    have htop : Subgroup.map H.subtype ⊤ = H := by ext g; simp
    simpa [S', MonoidHom.map_closure, Finset.coe_image, htop] using this
  have hk_le : k ≤ S'.card := hk.2 S' hS'_cl
  exact hk_le.trans (Finset.card_image_le.trans hScard)

/-- Every finite subgroup admits a minimum generator count. -/
lemma exists_hasMinGenCount {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    ∃ k : ℕ, HasMinGenCount H k := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ S : Finset G, S.card = m ∧ Subgroup.closure (S : Set G) = H
  have hP : ∃ m, P m := by
    let S : Finset G := Finset.univ.filter fun g => g ∈ H
    refine ⟨S.card, S, rfl, ?_⟩
    have hset : (S : Set G) = (H : Set G) := by ext g; simp [S]
    rw [hset, Subgroup.closure_eq]
  refine ⟨Nat.find hP, Nat.find_spec hP, ?_⟩
  intro S hS
  exact Nat.find_min' hP ⟨S, rfl, hS⟩

/-- Uniform lower bound for every finite nonempty prefix (hence bifix) code. -/
theorem uniform_lower_bound_of_prefixCode {α Q : Type*} [Fintype α] [DecidableEq α]
    [Fintype Q] (X : Finset (List α)) (hXne : X.Nonempty)
    (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α)))
    (e : Q → Option Q) (he : IsIdempotent A e) (hd : 1 ≤ (pIm e).ncard)
    (H : Subgroup (Equiv.Perm (pIm e)))
    (hH : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e)
    (k : ℕ) (hk : HasMinGenCount H k) :
    k ≤ 1 + Nat.choose (X.card - 1) (pIm e).ncard ∧
    (k = 0 ∨ k = 1 → 1 ≤ X.card) ∧
    (k = 2 → (pIm e).ncard + 1 ≤ X.card) ∧
    (3 ≤ k → (pIm e).ncard + 2 ≤ X.card) := by
  have hbr := prefixCode_rank_le_one_add_choose X hXne hcode A htrim e he hd H hH k hk
  refine ⟨hbr, ?_, ?_, ?_⟩
  · intro _; exact Finset.card_pos.mpr hXne
  · intro hk2
    by_contra hlt; push Not at hlt
    have : Nat.choose (X.card - 1) (pIm e).ncard = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    omega
  · intro hk3
    by_contra hlt; push Not at hlt
    by_cases hle : X.card - 1 < (pIm e).ncard
    · have : Nat.choose (X.card - 1) (pIm e).ncard = 0 := Nat.choose_eq_zero_of_lt hle
      omega
    · have heq : X.card - 1 = (pIm e).ncard := by omega
      rw [heq, Nat.choose_self] at hbr
      omega

/-- Corollary for `HasSyntacticGroupRank` over an arbitrary alphabet `α`. -/
theorem uniform_lower_bound_of_rank {α : Type*} (X : Finset (List α)) (hXne : X.Nonempty)
    (hcode : IsPrefixCode (X : Set (List α))) (d k : ℕ)
    (hrank : HasSyntacticGroupRank (X : Set (List α)) d k) :
    k ≤ 1 + Nat.choose (X.card - 1) d ∧
    (k = 0 ∨ k = 1 → 1 ≤ X.card) ∧
    (k = 2 → d + 1 ≤ X.card) ∧
    (3 ≤ k → d + 2 ≤ X.card) := by
  classical
  obtain ⟨Q, hfinQ, A, e, H, htrim, he, hd_eq, hd_pos, hH, _, hk⟩ := hrank
  let usedLetters : Finset α := X.biUnion (fun w => w.toFinset)
  have hcode_mem : ∀ w ∈ X, ∀ a ∈ w, a ∈ usedLetters := fun w hw a ha =>
    Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr ha⟩
  have hno_unused : ∀ q : Q, ∀ a : α, a ∉ usedLetters → A.step q a = none := by
    intro q a ha
    cases hs : A.step q a with
    | none => rfl
    | some q' =>
      obtain ⟨u, hu⟩ := htrim.1 q
      obtain ⟨v, qf, hv, hacc⟩ := htrim.2.1 q'
      have hw : u ++ [a] ++ v ∈ starSet (X : Set (List α)) :=
        (htrim.2.2.1 _).mp ⟨qf, by
          rw [evalWord_append, evalWord_append, hu]
          simp [evalWord_singleton, hs, hv], hacc⟩
      obtain ⟨l, hl, hflat⟩ := hw
      have hmem : a ∈ l.flatten := by rw [hflat]; simp
      obtain ⟨w, hwl, haw⟩ := List.mem_flatten.mp hmem
      exact (ha (hcode_mem w (hl w hwl) a haw)).elim
  let β := {a : α // a ∈ usedLetters}
  let lift : List β → List α := List.map Subtype.val
  let A' : PartialDetAuto β Q := ⟨fun q a => A.step q a.1, A.start, A.accept⟩
  have heval_lift : ∀ q : Q, ∀ w : List β, evalWord A' q w = evalWord A q (lift w) := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [lift, List.map_cons, evalWord_cons, A']
      cases A.step q a.1 with
      | none => simp
      | some q' => exact ih q'
  have hword_in_used : ∀ {q q' : Q} {w : List α}, evalWord A q w = some q' →
      ∃ w' : List β, lift w' = w := by
    intro q q' w
    induction w generalizing q with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons a w ih =>
      intro hw
      rw [evalWord_cons] at hw
      have hmem : a ∈ usedLetters := by
        by_contra ha; rw [hno_unused q a ha] at hw; simp at hw
      cases hs : A.step q a with
      | none => simp [hs] at hw
      | some m =>
        rw [hs] at hw
        obtain ⟨w', rfl⟩ := ih hw
        exact ⟨⟨a, hmem⟩ :: w', rfl⟩
  let X' : Finset (List β) := X.attach.image fun w =>
    w.1.pmap Subtype.mk (fun a ha => hcode_mem w.1 w.2 a ha)
  have hlift_X' : ∀ w' : List β, w' ∈ X' ↔ lift w' ∈ X := by
    intro w'
    constructor
    · intro h
      obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_image.mp h
      have : lift (w.pmap Subtype.mk (fun a ha => hcode_mem w hw a ha)) = w := by
        simp [lift, List.map_pmap]
      rwa [this]
    · intro h
      refine Finset.mem_image.mpr ⟨⟨lift w', h⟩, Finset.mem_attach _ _, ?_⟩
      apply List.ext_getElem (by simp [lift])
      intro i _ _
      simp [lift, List.getElem_pmap]
  have hX'_card : X'.card = X.card := by
    have hinj : Function.Injective (fun w : {w // w ∈ X} =>
        w.1.pmap Subtype.mk (fun a ha => hcode_mem w.1 w.2 a ha)) := by
      intro w₁ w₂ heq
      apply Subtype.ext
      have := congrArg lift heq
      simpa [lift, List.map_pmap] using this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hX'_ne : X'.Nonempty := Finset.card_pos.mp (hX'_card ▸ Finset.card_pos.mpr hXne)
  have hcode' : IsPrefixCode (X' : Set (List β)) := by
    refine ⟨?_, ?_⟩
    · intro w' hw' hnil
      have h := hcode.1 (lift w') ((hlift_X' w').mp hw')
      simp [hnil, lift] at h
    · intro u' hu' v' hv' ⟨t, ht⟩
      have hpre : lift u' <+: lift v' := ⟨lift t, by rw [← ht]; simp [lift, List.map_append]⟩
      have heq := hcode.2 (lift u') ((hlift_X' u').mp hu') (lift v') ((hlift_X' v').mp hv') hpre
      exact List.map_injective_iff.mpr Subtype.val_injective heq
  have hstar_lift : ∀ w' : List β,
      w' ∈ starSet (X' : Set (List β)) ↔ lift w' ∈ starSet (X : Set (List α)) := by
    intro w'
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨l.map lift, fun u hu => ?_, by
        induction l with
        | nil => rfl
        | cons u rest ih => simp [lift, List.map_append]⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      exact (hlift_X' u').mp (hl u' hu')
    · rintro ⟨l, hl, hflat⟩
      have hlift_l : ∀ x ∈ l, ∃ x' : List β, lift x' = x ∧ x' ∈ X' := fun x hx => by
        refine ⟨x.pmap Subtype.mk (fun a ha => hcode_mem x (hl x hx) a ha),
          by simp [lift, List.map_pmap], ?_⟩
        exact (hlift_X' _).mpr (by simpa [lift, List.map_pmap] using hl x hx)
      choose f hf_lift hf_mem using fun x : {x // x ∈ l} => hlift_l x.1 x.2
      let l' : List (List β) := l.attach.map f
      refine ⟨l', fun u' hu' => ?_, ?_⟩
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu'; exact hf_mem x
      · apply List.map_injective_iff.mpr Subtype.val_injective
        change lift l'.flatten = lift w'
        have hlift_flat : ∀ (xs : List (List β)), lift xs.flatten = (xs.map lift).flatten := fun xs => by
          induction xs with
          | nil => rfl
          | cons x r ih => simp [lift, List.map_append, ih]
        have hmap_l' : l'.map lift = l := by
          have : ∀ (xs : List (List α)) (g : {x // x ∈ xs} → List β),
              (∀ x, lift (g x) = x.1) → (xs.attach.map g).map lift = xs := by
            intro xs g hg
            induction xs with
            | nil => rfl
            | cons x r ih =>
              simp only [List.attach_cons, List.map_cons, hg]
              congr 1
              rw [List.map_map]
              simpa [List.map_map, Function.comp_def] using
                ih (fun y => g ⟨y.1, List.mem_cons_of_mem _ y.2⟩) (fun y => hg _)
          exact this l f hf_lift
        rw [hlift_flat, hmap_l', hflat]
  have htrim' : IsTrimMinimalFor A' (X' : Set (List β)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨u, hu⟩ := htrim.1 q
      obtain ⟨u', rfl⟩ := hword_in_used hu
      exact ⟨u', by rwa [heval_lift]⟩
    · intro q
      obtain ⟨v, qf, hv, hacc⟩ := htrim.2.1 q
      obtain ⟨v', rfl⟩ := hword_in_used hv
      exact ⟨v', qf, by rwa [heval_lift], hacc⟩
    · intro w'
      simp only [acceptsFrom, heval_lift]
      exact (htrim.2.2.1 (lift w')).trans (hstar_lift w').symm
    · intro p q hiff
      apply htrim.2.2.2 p q
      intro v
      constructor
      · rintro ⟨qf, hv, hacc⟩
        obtain ⟨v', rfl⟩ := hword_in_used hv
        obtain ⟨qf', hv', hacc'⟩ := (hiff v').mp ⟨qf, by rwa [heval_lift], hacc⟩
        exact ⟨qf', by rwa [← heval_lift], hacc'⟩
      · rintro ⟨qf, hv, hacc⟩
        obtain ⟨v', rfl⟩ := hword_in_used hv
        obtain ⟨qf', hv', hacc'⟩ := (hiff v').mpr ⟨qf, by rwa [heval_lift], hacc⟩
        exact ⟨qf', by rwa [← heval_lift], hacc'⟩
  have hfinI : (pIm e).Finite := Set.toFinite _
  have he' : IsIdempotent A' e := by
    refine ⟨?_, he.2⟩
    obtain ⟨w, hw⟩ := he.1
    have hne : (pIm e).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hdef : evalWord A hne.choose w = some hne.choose := by
      have h1 := idempotent_fixes_pIm he.2 hne.choose_spec
      exact (congrFun hw hne.choose).trans h1
    obtain ⟨w', hw'⟩ := hword_in_used hdef
    subst hw'
    exact ⟨w', funext fun q => (heval_lift q w').trans (congrFun hw q)⟩
  have hH' : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A' e := by
    rw [hH]; ext σ
    rw [maxSubgroupPermSet_iff_words he hfinI, maxSubgroupPermSet_iff_words he' hfinI]
    constructor
    · rintro ⟨w, hw⟩
      have hne : (pIm e).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨w', rfl⟩ := hword_in_used (hw ⟨hne.choose, hne.choose_spec⟩)
      exact ⟨w', fun q => (heval_lift q.1 w').trans (hw q)⟩
    · rintro ⟨w', hw'⟩
      exact ⟨lift w', fun q => (heval_lift q.1 w').symm.trans (hw' q)⟩
  have hres := uniform_lower_bound_of_prefixCode X' hX'_ne hcode' A' htrim' e he'
    (hd_eq ▸ hd_pos) H hH' k hk
  rwa [hX'_card, hd_eq] at hres

/-- Empty-code remark (§1): `X = ∅` has `n = 0`, single-state trim minimal decoder on `Unit`,
degree `d = 1`, trivial maximal subgroup, and rank `k = 0`. -/
theorem empty_code_remark :
    let X : Finset (List (Fin 2)) := ∅
    let A : PartialDetAuto (Fin 2) Unit := ⟨fun _ _ => none, (), fun _ => True⟩
    let e : Unit → Option Unit := pOne
    X.card = 0 ∧
    IsBifixCode (X : Set (List (Fin 2))) ∧
    IsTrimMinimalFor A (X : Set (List (Fin 2))) ∧
    IsIdempotent A e ∧
    (pIm e).ncard = 1 ∧
    HasMinGenCount (⊥ : Subgroup (Equiv.Perm (pIm e))) 0 ∧
    ((⊥ : Subgroup (Equiv.Perm (pIm e))) : Set (Equiv.Perm (pIm e))) =
      maxSubgroupPermSet A e := by
  intro X A e
  have hstar : starSet (X : Set (List (Fin 2))) = {[]} := by
    ext w; constructor
    · rintro ⟨l, hl, rfl⟩
      cases l with
      | nil => rfl
      | cons u _ => exact (by simpa [X] using hl u (List.mem_cons_self ..) : False).elim
    · rintro rfl; exact nil_mem_starSet _
  have he : IsIdempotent A e := ⟨⟨[], rfl⟩, rfl⟩
  have hfinI : (pIm e).Finite := Set.toFinite _
  have hH_eq : ((⊥ : Subgroup (Equiv.Perm (pIm e))) : Set (Equiv.Perm (pIm e))) =
      maxSubgroupPermSet A e := by
    ext σ; rw [maxSubgroupPermSet_iff_words he hfinI]
    simp only [SetLike.mem_coe, Subgroup.mem_bot]
    constructor
    · rintro rfl; exact ⟨[], fun _ => rfl⟩
    · rintro ⟨w, hw⟩; ext ⟨⟨⟩, _⟩
  refine ⟨rfl, ⟨⟨by simp [X], by simp [X]⟩, ⟨by simp [X], by simp [X]⟩⟩, ?_, he, ?_, ?_, hH_eq⟩
  · refine ⟨fun _ => ⟨[], rfl⟩, fun _ => ⟨[], (), rfl, trivial⟩, ?_, fun _ _ _ => rfl⟩
    intro w; rw [hstar]; cases w with
    | nil => simp [acceptsFrom, evalWord_nil, A]
    | cons _ _ => simp [acceptsFrom, evalWord_cons, A]
  · have : pIm e = Set.univ := by
      ext ⟨⟩; simp [pIm]; exact ⟨(), rfl⟩
    rw [this]; simp [Set.ncard_univ]
  · refine ⟨⟨∅, rfl, by simp⟩, fun _ _ => Nat.zero_le _⟩

/-! ### Group-rank invariance under `MulEquiv` -/

theorem hasMinGenCount_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (hmap : H₁.map e.toMonoidHom = H₂) {k : ℕ} (hk : HasMinGenCount H₁ k) :
    HasMinGenCount H₂ k := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hScard, hScl⟩ := hk.1
    refine ⟨S.image e, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.injective, hScard]
    · have := congrArg (Subgroup.map e.toMonoidHom) hScl
      rw [MonoidHom.map_closure, hmap] at this; simpa [Finset.coe_image] using this
  · intro S hS
    have hpre : Subgroup.closure ((S.image e.symm : Finset G₁) : Set G₁) = H₁ := by
      have := congrArg (Subgroup.map e.symm.toMonoidHom) hS
      rw [MonoidHom.map_closure] at this
      have hback : H₂.map e.symm.toMonoidHom = H₁ := by
        rw [← hmap, Subgroup.map_map]
        have : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G₁ := by ext x; simp
        rw [this, Subgroup.map_id]
      rw [hback] at this; simpa [Finset.coe_image] using this
    calc k ≤ (S.image e.symm).card := hk.2 _ hpre
      _ = S.card := Finset.card_image_of_injective _ e.symm.injective

theorem hasMinGenCount_top_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {k : ℕ} (hk : HasMinGenCount (⊤ : Subgroup G₁) k) :
    HasMinGenCount (⊤ : Subgroup G₂) k :=
  hasMinGenCount_of_mulEquiv e (by ext y; simp) hk

/-! ### Link between free preimage rank `r_H` and finite group rank `k` (folded SCC) -/

/-- For a folded `d`-set SCC graph, any free rank `r` of `maxPreimageSubgroup A e`
satisfies `k ≤ r`. -/
theorem minGenCount_le_freeRank_of_folded {α Q : Type*} [Fintype α] [DecidableEq α]
    [Fintype Q] [DecidableEq Q]
    (A : PartialDetAuto α Q) (e : Q → Option Q) (he : IsIdempotent A e)
    (hfold : IsSCCFolded A e)
    (H : Subgroup (Equiv.Perm (pIm e)))
    (hH : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e)
    {k r : ℕ} (hk : HasMinGenCount H k) (hr : HasFreeRank (maxPreimageSubgroup A e) r) :
    k ≤ r := by
  classical
  let Ifin : Finset Q := Finset.univ.filter fun q => q ∈ pIm e
  have hIfin : (Ifin : Set Q) = pIm e := by ext q; simp [Ifin]
  have hfinI : (pIm e).Finite := Set.toFinite _
  let V := sccVerts A Ifin
  let E := sccEdges A Ifin
  let stepSrc : E × Bool → V := fun ⟨ed, b⟩ =>
    if b then ⟨ed.1.1, (mapsSetTo_edgeDst ed.2).1⟩
    else ⟨edgeDst A Ifin ed.1, (mapsSetTo_edgeDst ed.2).2.1⟩
  let stepDst : E × Bool → V := fun ⟨ed, b⟩ =>
    if b then ⟨edgeDst A Ifin ed.1, (mapsSetTo_edgeDst ed.2).2.1⟩
    else ⟨ed.1.1, (mapsSetTo_edgeDst ed.2).1⟩
  let stepLabel : E × Bool → α × Bool := fun ⟨ed, b⟩ => (ed.1.2, b)
  let stepInv : E × Bool → E × Bool := fun ⟨ed, b⟩ => (ed, !b)
  have hstepSrc_inv : ∀ d, stepSrc (stepInv d) = stepDst d := by rintro ⟨_, b⟩; cases b <;> rfl
  have hstepDst_inv : ∀ d, stepDst (stepInv d) = stepSrc d := by rintro ⟨_, b⟩; cases b <;> rfl
  have hstepLabel_inv : ∀ d, stepLabel (stepInv d) = (d.1.1.2, !d.2) := by rintro ⟨_, b⟩; cases b <;> rfl
  have hout_det : ∀ (d₁ d₂ : E × Bool), stepSrc d₁ = stepSrc d₂ →
      stepLabel d₁ = stepLabel d₂ → d₁ = d₂ := by
    rintro ⟨⟨⟨S₁, a₁⟩, he₁⟩, b₁⟩ ⟨⟨⟨S₂, a₂⟩, he₂⟩, b₂⟩ hsrc hlab
    have ⟨ha, hb⟩ := Prod.mk.inj hlab
    subst ha hb
    cases b₁ with
    | true =>
      have hS : S₁ = S₂ := congrArg Subtype.val hsrc
      subst hS; rfl
    | false =>
      have hT : edgeDst A Ifin (S₁, a₁) = edgeDst A Ifin (S₂, a₁) := congrArg Subtype.val hsrc
      have h1 : ∃ u v, MapsSetTo A u (pIm e) (S₁ : Set Q) ∧ MapsSetTo A v (S₁ : Set Q) (pIm e) := by
        rw [← hIfin]
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (mem_sccVerts_iff A Ifin S₁).mp (mapsSetTo_edgeDst he₁).1
        exact ⟨u, v, hu, hv⟩
      have h2 : ∃ u v, MapsSetTo A u (pIm e) (S₂ : Set Q) ∧ MapsSetTo A v (S₂ : Set Q) (pIm e) := by
        rw [← hIfin]
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := (mem_sccVerts_iff A Ifin S₂).mp (mapsSetTo_edgeDst he₂).1
        exact ⟨u, v, hu, hv⟩
      have hm1 := (mapsSetTo_edgeDst he₁).2.2
      have hm2 : MapsSetTo A [a₁] (S₂ : Set Q) (edgeDst A Ifin (S₁, a₁) : Set Q) := by
        rw [hT]; exact (mapsSetTo_edgeDst he₂).2.2
      have hS : S₁ = S₂ := Finset.coe_injective (hfold _ _ _ a₁ h1 h2 hm1 hm2)
      subst hS; rfl
  have hwalk_det : ∀ (p₁ p₂ : List (E × Bool)) (u : V),
      (p₁.IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) →
      (p₂.IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) →
      (∀ d, p₁.head? = some d → stepSrc d = u) →
      (∀ d, p₂.head? = some d → stepSrc d = u) →
      p₁.map stepLabel = p₂.map stepLabel → p₁ = p₂ := by
    intro p₁
    induction p₁ with
    | nil => intro p₂ _ _ _ _ _ hm; cases p₂ <;> simp at hm ⊢
    | cons d₁ r₁ ih =>
      intro p₂ u hc₁ hc₂ hh₁ hh₂ hm
      cases p₂ with
      | nil => simp at hm
      | cons d₂ r₂ =>
        simp only [List.map_cons, List.cons.injEq] at hm
        have hd : d₁ = d₂ := hout_det d₁ d₂ ((hh₁ d₁ rfl).trans (hh₂ d₂ rfl).symm) hm.1
        subst hd
        congr 1
        refine ih r₂ (stepDst d₁) (isChain_cons_iff.mp hc₁).2 (isChain_cons_iff.mp hc₂).2 ?_ ?_ hm.2
        · intro d hd; cases r₁ with
          | nil => simp at hd
          | cons d' _ => simp at hd; subst hd; exact ((isChain_cons_iff.mp hc₁).1 d' rfl).symm
        · intro d hd; cases r₂ with
          | nil => simp at hd
          | cons d' _ => simp at hd; subst hd; exact ((isChain_cons_iff.mp hc₂).1 d' rfl).symm
  -- Reach words with `rwS baseV = []` and edge permutations
  let baseV : V := ⟨Ifin, base_mem_sccVerts A Ifin⟩
  have hreach_ex : ∀ S : V, ∃ w : List α,
      (S = baseV → w = []) ∧ MapsSetTo A w (Ifin : Set Q) (S.1 : Set Q) := fun S => by
    by_cases h : S = baseV
    · subst h; exact ⟨[], fun _ => rfl, (mapsSetTo_nil A).mpr rfl⟩
    · obtain ⟨w, hw⟩ := ((mem_sccVerts_iff A Ifin S.1).mp S.2).1
      exact ⟨w, fun heq => (h heq).elim, hw⟩
  choose rwS hrwS_base hrwS using hreach_ex
  let eIfin : pIm e ≃ Ifin :=
    { toFun := fun q => ⟨q.1, by rw [← Finset.mem_coe, hIfin]; exact q.2⟩
      invFun := fun q => ⟨q.1, by rw [← hIfin]; exact q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let φ : ∀ S : V, Equiv Ifin S.1 := fun S => mapsEquiv (hrwS S)
  have hφ_base : ∀ q : Ifin, (φ baseV q).1 = q.1 := by
    intro q
    have h1 := mapsEquiv_eval (hrwS baseV) q
    change evalWord A q.1 (rwS baseV) = some (φ baseV q).1 at h1
    rw [hrwS_base baseV rfl, evalWord_nil] at h1
    exact (Option.some.inj h1).symm
  let edgePerm : E → Equiv.Perm (pIm e) := fun ed =>
    let S₁ : V := ⟨ed.1.1, (mapsSetTo_edgeDst ed.2).1⟩
    let S₂ : V := ⟨edgeDst A Ifin ed.1, (mapsSetTo_edgeDst ed.2).2.1⟩
    eIfin.trans (((φ S₁).trans (mapsEquiv (mapsSetTo_edgeDst ed.2).2.2)).trans (φ S₂).symm) |>.trans eIfin.symm
  let stepPerm : E × Bool → Equiv.Perm (pIm e) := fun ⟨ed, b⟩ =>
    if b then edgePerm ed else (edgePerm ed)⁻¹
  have hedgePerm_mem : ∀ ed : E, edgePerm ed ∈ H := by
    intro ed
    change edgePerm ed ∈ (H : Set _)
    rw [hH, maxSubgroupPermSet_iff_words he hfinI]
    let S₁ : V := ⟨ed.1.1, (mapsSetTo_edgeDst ed.2).1⟩
    let S₂ : V := ⟨edgeDst A Ifin ed.1, (mapsSetTo_edgeDst ed.2).2.1⟩
    obtain ⟨v, hv⟩ := ((mem_sccVerts_iff A Ifin S₂.1).mp S₂.2).2
    have h1 := mapsSetTo_append (hrwS S₁) (mapsSetTo_append (mapsSetTo_edgeDst ed.2).2.2 hv)
    have h2 := mapsSetTo_append (hrwS S₂) hv
    let σ₁ : Equiv.Perm (pIm e) := (eIfin.trans (mapsEquiv h1)).trans eIfin.symm
    let σ₂ : Equiv.Perm (pIm e) := (eIfin.trans (mapsEquiv h2)).trans eIfin.symm
    have hσ₁ : σ₁ ∈ H := by
      change σ₁ ∈ (H : Set _); rw [hH, maxSubgroupPermSet_iff_words he hfinI]
      exact ⟨rwS S₁ ++ ([ed.1.2] ++ v), fun q => mapsEquiv_eval h1 (eIfin q)⟩
    have hσ₂ : σ₂ ∈ H := by
      change σ₂ ∈ (H : Set _); rw [hH, maxSubgroupPermSet_iff_words he hfinI]
      exact ⟨rwS S₂ ++ v, fun q => mapsEquiv_eval h2 (eIfin q)⟩
    have heq : edgePerm ed = σ₂⁻¹ * σ₁ := by
      ext q
      have hev1 : evalWord A q.1 (rwS S₁ ++ ([ed.1.2] ++ v)) = some (σ₁ q).1 :=
        mapsEquiv_eval h1 (eIfin q)
      have hev2 : evalWord A (edgePerm ed q).1 (rwS S₂ ++ v) = some (σ₂ (edgePerm ed q)).1 :=
        mapsEquiv_eval h2 (eIfin (edgePerm ed q))
      have hstep : evalWord A (φ S₁ (eIfin q)).1 [ed.1.2] =
          some (φ S₂ (eIfin (edgePerm ed q))).1 := by
        simpa [edgePerm, S₁, S₂, Equiv.trans_apply, Equiv.apply_symm_apply] using
          mapsEquiv_eval (mapsSetTo_edgeDst ed.2).2.2 (φ S₁ (eIfin q))
      have hlhs : evalWord A q.1 (rwS S₁ ++ ([ed.1.2] ++ v)) = some (σ₂ (edgePerm ed q)).1 := by
        rw [evalWord_append]
        have hr1 := mapsEquiv_eval (hrwS S₁) (eIfin q)
        change evalWord A q.1 (rwS S₁) = some (φ S₁ (eIfin q)).1 at hr1
        rw [hr1, Option.bind_some, evalWord_append, hstep, Option.bind_some]
        have hr2 := mapsEquiv_eval (hrwS S₂) (eIfin (edgePerm ed q))
        change evalWord A (edgePerm ed q).1 (rwS S₂) = some (φ S₂ (eIfin (edgePerm ed q))).1 at hr2
        rw [evalWord_append, hr2, Option.bind_some] at hev2
        exact hev2
      have hseq : σ₁ q = σ₂ (edgePerm ed q) := Subtype.ext (Option.some.inj (hev1.symm.trans hlhs))
      have : (σ₂⁻¹ * σ₁) q = edgePerm ed q := by
        apply σ₂.injective
        rw [show σ₂ ((σ₂⁻¹ * σ₁) q) = σ₁ q by change (σ₂ * σ₂⁻¹) (σ₁ q) = σ₁ q; simp, hseq]
      exact congrArg Subtype.val this.symm
    rw [heq]
    exact (maxSubgroupPermSet_iff_words he hfinI _).mp (hH ▸ H.mul_mem (H.inv_mem hσ₂) hσ₁)
  -- Walk permutation (reading order)
  let walkPerm : List (E × Bool) → Equiv.Perm (pIm e) := fun p => (p.reverse.map stepPerm).prod
  have hwalkPerm_mem : ∀ p, walkPerm p ∈ H := by
    intro p; induction p with
    | nil => simp [walkPerm]
    | cons d r ih =>
      have : walkPerm (d :: r) = walkPerm r * stepPerm d := by simp [walkPerm]
      rw [this]; refine H.mul_mem ih ?_
      rcases d with ⟨ed, b⟩; cases b with
      | true => exact hedgePerm_mem ed
      | false => exact H.inv_mem (hedgePerm_mem ed)
  have hstepPerm_inv : ∀ d, stepPerm (stepInv d) = (stepPerm d)⁻¹ := by
    rintro ⟨ed, b⟩; cases b <;> simp [stepInv, stepPerm]
  -- Closed walk predicate at `baseV`
  let IsClosedWalk : List (E × Bool) → Prop := fun p =>
    (p.IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) ∧
    (∀ d, p.head? = some d → stepSrc d = baseV) ∧
    (∀ d, p.getLast? = some d → stepDst d = baseV)
  -- One step of free-group reduction lifts uniquely to a walk cancellation
  have hchain_split : ∀ (p₁ p₂ : List (E × Bool)),
      ((p₁ ++ p₂).IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) →
      (p₁.IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) ∧
      (p₂.IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) ∧
      (∀ d₁ d₂, p₁.getLast? = some d₁ → p₂.head? = some d₂ → stepDst d₁ = stepSrc d₂) :=
    fun _ _ h => isChain_append_split h
  have hred_step : ∀ {p : List (E × Bool)} {l' : List (α × Bool)},
      IsClosedWalk p → FreeGroup.Red.Step (p.map stepLabel) l' →
      ∃ p' : List (E × Bool), IsClosedWalk p' ∧ p'.map stepLabel = l' ∧ walkPerm p' = walkPerm p := by
    intro p l' ⟨hc, hh, hl⟩ hstep
    generalize hm : p.map stepLabel = l at hstep
    cases hstep with
    | @not l₁ l₂ a b =>
      have heq_map' : p.map stepLabel = l₁ ++ ((a, b) :: (a, !b) :: l₂) := hm
      obtain ⟨p₁, p₂₃, hp_eq, hp₁_m, hp₂₃_m⟩ := List.map_eq_append_iff.mp heq_map'
      cases p₂₃ with
      | nil => simp at hp₂₃_m
      | cons d₁ p₃ =>
        cases p₃ with
        | nil => simp at hp₂₃_m
        | cons d₂ p₂ =>
          simp only [List.map_cons, List.cons.injEq] at hp₂₃_m
          subst hp_eq
          have ⟨hc₁, hc₂₃, hjoin₁⟩ := hchain_split p₁ (d₁ :: d₂ :: p₂) hc
          have ⟨hd₁d₂, hc₂_cons⟩ := isChain_cons_iff.mp hc₂₃
          have hd₁₂_link : stepDst d₁ = stepSrc d₂ := hd₁d₂ d₂ rfl
          have hinv_eq : d₂ = stepInv d₁ := by
            apply hout_det d₂ (stepInv d₁)
            · rw [hstepSrc_inv]; exact hd₁₂_link.symm
            · rw [hp₂₃_m.2.1, hstepLabel_inv]
              have hlab₁ := hp₂₃_m.1
              simp only [stepLabel, Prod.mk.injEq] at hlab₁
              rw [hlab₁.1, hlab₁.2]
          subst hinv_eq
          have hdst_src : stepDst (stepInv d₁) = stepSrc d₁ := hstepDst_inv d₁
          have hc' : (p₁ ++ p₂).IsChain fun x y => stepDst x = stepSrc y := by
            refine isChain_append_mk hc₁ (isChain_cons_iff.mp hc₂_cons).2 fun x y hx hy => ?_
            have h1 := hjoin₁ x d₁ hx rfl
            have h2 := (isChain_cons_iff.mp hc₂_cons).1 y hy
            rw [hdst_src] at h2
            exact h1.trans h2
          refine ⟨p₁ ++ p₂, ⟨hc', ?_, ?_⟩, ?_, ?_⟩
          · intro d hd
            match p₁ with
            | [] =>
              simp only [List.nil_append] at hd
              have h1 := hh d₁ rfl
              have h2 := (isChain_cons_iff.mp hc₂_cons).1 d hd
              rw [hdst_src] at h2; exact h2.symm.trans h1
            | x :: xs => exact hh d (by simpa using hd)
          · intro d hd
            match p₂ with
            | [] =>
              simp only [List.append_nil] at hd
              have h1 := hl (stepInv d₁) (by simp)
              rw [hdst_src] at h1
              have h2 := hjoin₁ d d₁ hd rfl
              exact h2.trans h1
            | x :: xs => exact hl d (by simpa using hd)
          · rw [List.map_append, hp₁_m, hp₂₃_m.2.2]
          · simp only [walkPerm, List.reverse_append, List.reverse_cons, List.map_append,
              List.map_cons, List.prod_append, List.prod_cons, hstepPerm_inv, mul_assoc]
            simp
  -- Iterated reduction: any closed walk reduces to a closed walk with `map stepLabel = toWord`
  have hred_star : ∀ {p : List (E × Bool)} {l' : List (α × Bool)},
      IsClosedWalk p → FreeGroup.Red (p.map stepLabel) l' →
      ∃ p' : List (E × Bool), IsClosedWalk p' ∧ p'.map stepLabel = l' ∧ walkPerm p' = walkPerm p := by
    intro p l' hp hred
    generalize hl : p.map stepLabel = l at hred
    induction hred generalizing p with
    | refl => exact ⟨p, hp, hl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨p₁, hp₁, hm₁, hw₁⟩ := ih hp hl
      rw [← hm₁] at hstep
      obtain ⟨p₂, hp₂, hm₂, hw₂⟩ := hred_step hp₁ hstep
      exact ⟨p₂, hp₂, hm₂, hw₂.trans hw₁⟩
  -- Closure of closed-walk labels contains `maxPreimageSubgroup A e`
  let CW : Subgroup (FreeGroup α) :=
    Subgroup.closure {x | ∃ p : List (E × Bool), IsClosedWalk p ∧ FreeGroup.mk (p.map stepLabel) = x}
  have hmax_le_CW : maxPreimageSubgroup A e ≤ CW := by
    apply (Subgroup.closure_le CW).mpr
    rintro x ⟨w, rfl, σ, _, _, hact⟩
    have hmw : MapsSetTo A w (Ifin : Set Q) (Ifin : Set Q) := by
      rw [hIfin]; exact mapsSetTo_of_perm (fun q => hact q)
    -- Lift a directed word mapping `S₁` to `S₂` into a forward walk
    have hlift : ∀ (w : List α) (S₁ S₂ : V),
        MapsSetTo A w (S₁.1 : Set Q) (S₂.1 : Set Q) →
        ∃ p : List (E × Bool),
          (p.IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) ∧
          (∀ d, p.head? = some d → stepSrc d = S₁) ∧
          (∀ d, p.getLast? = some d → stepDst d = S₂) ∧
          (p = [] → S₁ = S₂) ∧
          p.map stepLabel = w.map (fun a => (a, true)) := by
      intro w
      induction w with
      | nil =>
        intro S₁ S₂ hw
        have heq : S₁ = S₂ := Subtype.ext (Finset.coe_injective ((mapsSetTo_nil A).mp hw))
        exact ⟨[], List.isChain_nil, by simp, by simp, fun _ => heq, rfl⟩
      | cons a rest ih =>
        intro S₁ S₂ hw
        obtain ⟨M, hMa, hMr⟩ := mapsSetTo_cons hw
        have hM_in : M ∈ V := by
          obtain ⟨⟨u, hu⟩, _⟩ := (mem_sccVerts_iff A Ifin S₁.1).mp S₁.2
          obtain ⟨v, hv⟩ := ((mem_sccVerts_iff A Ifin S₂.1).mp S₂.2).2
          exact (mem_sccVerts_iff A Ifin M).mpr
            ⟨⟨u ++ [a], mapsSetTo_append hu hMa⟩, ⟨rest ++ v, mapsSetTo_append hMr hv⟩⟩
        have hedE : (S₁.1, a) ∈ E :=
          (mem_sccEdges_iff A Ifin (S₁.1, a)).mpr ⟨S₁.2, M, hM_in, hMa⟩
        let d : E × Bool := (⟨(S₁.1, a), hedE⟩, true)
        let MV : V := ⟨M, hM_in⟩
        have hdst_eq : stepDst d = MV := Subtype.ext (edgeDst_unique hedE hMa).symm
        obtain ⟨p, hcp, hhp, hlp, hnilp, hmp⟩ := ih MV S₂ hMr
        refine ⟨d :: p, ?_, ?_, ?_, by simp, ?_⟩
        · refine isChain_cons_iff.mpr ⟨fun d' hd' => ?_, hcp⟩
          rw [hdst_eq]; exact (hhp d' hd').symm
        · intro d' hd'; simp at hd'; subst hd'; rfl
        · intro d' hd'
          cases p with
          | nil => simp at hd'; subst hd'; rw [hdst_eq, hnilp rfl]
          | cons x xs => exact hlp d' (by simpa using hd')
        · simp [stepLabel, d, hmp]
    obtain ⟨p, hcp, hhp, hlp, _, hmp⟩ := hlift w baseV baseV hmw
    apply Subgroup.subset_closure
    refine ⟨p, ⟨hcp, hhp, hlp⟩, ?_⟩
    rw [hmp]
    exact freeGroup_mk_map_true w
  -- Well-defined permutation map `ψ : CW →* H`
  have hcw_mem : ∀ x : FreeGroup α, x ∈ CW →
      ∃ p : List (E × Bool), IsClosedWalk p ∧ p.map stepLabel = x.toWord := by
    intro x hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨p, hp, rfl⟩
      have hred : FreeGroup.Red (p.map stepLabel) (FreeGroup.mk (p.map stepLabel)).toWord := by
        rw [FreeGroup.toWord_mk]; exact FreeGroup.reduce.red
      obtain ⟨p', hp', hm', _⟩ := hred_star hp hred
      exact ⟨p', hp', hm'⟩
    · exact ⟨[], ⟨List.isChain_nil, by simp, by simp⟩, by simp⟩
    · intro x y _ _ ⟨px, hpx, hmx⟩ ⟨py, hpy, hmy⟩
      have hjoin : IsClosedWalk (px ++ py) := by
        refine ⟨?_, ?_, ?_⟩
        · exact isChain_append_mk hpx.1 hpy.1 fun d₁ d₂ hd₁ hd₂ => (hpx.2.2 d₁ hd₁).trans (hpy.2.1 d₂ hd₂).symm
        · intro d hd; cases px with
          | nil => exact hpy.2.1 d (by simpa using hd)
          | cons _ _ => exact hpx.2.1 d (by simpa using hd)
        · intro d hd; cases py with
          | nil => exact hpx.2.2 d (by simpa using hd)
          | cons _ _ => exact hpy.2.2 d (by simpa using hd)
      have hmk : FreeGroup.mk ((px ++ py).map stepLabel) = x * y := by
        rw [List.map_append, hmx, hmy, FreeGroup.mul_mk.symm,
          FreeGroup.mk_toWord, FreeGroup.mk_toWord]
      have hred : FreeGroup.Red ((px ++ py).map stepLabel) (x * y).toWord := by
        rw [← hmk, FreeGroup.toWord_mk]; exact FreeGroup.reduce.red
      obtain ⟨p', hp', hm', _⟩ := hred_star hjoin hred
      exact ⟨p', hp', hm'⟩
    · intro x _ ⟨px, hpx, hmx⟩
      let pxinv : List (E × Bool) := px.reverse.map stepInv
      have hpinv : IsClosedWalk pxinv := by
        refine ⟨?_, ?_, ?_⟩
        · have hrev_chain : ∀ q : List (E × Bool),
              (q.IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) →
              ((q.reverse.map stepInv).IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) := by
            intro q; induction q with
            | nil => simp
            | cons d r ih =>
              intro hq
              obtain ⟨hhead, htail⟩ := isChain_cons_iff.mp hq
              simp only [List.reverse_cons, List.map_append, List.map_singleton]
              refine isChain_append_mk (ih htail) (List.isChain_singleton _) fun d₁ d₂ hd₁ hd₂ => ?_
              simp at hd₂; subst hd₂
              cases r with
              | nil => simp at hd₁
              | cons x xs =>
                simp only [List.getLast?_map, List.getLast?_reverse, List.head?_cons,
                  Option.map_some, Option.some.injEq] at hd₁
                subst hd₁
                rw [hstepDst_inv, hstepSrc_inv]
                exact (hhead x rfl).symm
          exact hrev_chain px hpx.1
        · intro d hd
          simp only [pxinv, List.head?_map, List.head?_reverse, Option.map_eq_some_iff] at hd
          obtain ⟨d₀, hd₀, rfl⟩ := hd
          rw [hstepSrc_inv]; exact hpx.2.2 d₀ hd₀
        · intro d hd
          simp only [pxinv, List.getLast?_map, List.getLast?_reverse, Option.map_eq_some_iff] at hd
          obtain ⟨d₀, hd₀, rfl⟩ := hd
          rw [hstepDst_inv]; exact hpx.2.1 d₀ hd₀
      have hmk : FreeGroup.mk (pxinv.map stepLabel) = x⁻¹ := by
        have hlab_inv : pxinv.map stepLabel = FreeGroup.invRev (px.map stepLabel) := by
          simp only [pxinv, FreeGroup.invRev, List.map_reverse, List.map_map, Function.comp_def, hstepLabel_inv, stepLabel]
        rw [hlab_inv, hmx, FreeGroup.inv_mk.symm, FreeGroup.mk_toWord]
      have hred : FreeGroup.Red (pxinv.map stepLabel) x⁻¹.toWord := by
        rw [← hmk, FreeGroup.toWord_mk]; exact FreeGroup.reduce.red
      obtain ⟨p', hp', hm', _⟩ := hred_star hpinv hred
      exact ⟨p', hp', hm'⟩
  -- Build the homomorphism `ψ : CW →* Hᵐᵒᵖ`
  have hcw_unique : ∀ (x : CW), ∃! p : List (E × Bool),
      IsClosedWalk p ∧ p.map stepLabel = x.1.toWord := by
    intro x
    obtain ⟨p, hp, hm⟩ := hcw_mem x.1 x.2
    refine ⟨p, ⟨hp, hm⟩, fun q ⟨hq, hmq⟩ => ?_⟩
    exact hwalk_det q p baseV hq.1 hp.1 hq.2.1 hp.2.1 (hmq.trans hm.symm)
  have hcw_hom : ∃ ψ : CW →* Hᵐᵒᵖ, ∀ (p : List (E × Bool)) (hp : IsClosedWalk p),
      ∀ (hx : FreeGroup.mk (p.map stepLabel) ∈ CW),
        (ψ ⟨FreeGroup.mk (p.map stepLabel), hx⟩).unop = ⟨walkPerm p, hwalkPerm_mem p⟩ := by
    let ψ : CW →* Hᵐᵒᵖ :=
      { toFun := fun x => MulOpposite.op ⟨walkPerm (hcw_unique x).choose, hwalkPerm_mem _⟩
        map_one' := by
          apply MulOpposite.unop_injective; apply Subtype.ext
          have hnil : (hcw_unique 1).choose = [] := by
            have := (hcw_unique 1).choose_spec.1.2
            have hnil' : (hcw_unique 1).choose.map stepLabel = [] := by simpa using this
            exact List.map_eq_nil_iff.mp hnil'
          simp only [hnil]; rfl
        map_mul' := fun x y => by
          apply MulOpposite.unop_injective; apply Subtype.ext
          let px := (hcw_unique x).choose
          let py := (hcw_unique y).choose
          have hpx := (hcw_unique x).choose_spec.1
          have hpy := (hcw_unique y).choose_spec.1
          have hjoin : IsClosedWalk (px ++ py) := by
            refine ⟨?_, ?_, ?_⟩
            · exact isChain_append_mk hpx.1.1 hpy.1.1 fun d₁ d₂ hd₁ hd₂ => (hpx.1.2.2 d₁ hd₁).trans (hpy.1.2.1 d₂ hd₂).symm
            · intro d hd
              rw [List.head?_append] at hd
              cases hpx_h : px.head? with
              | none => simp [hpx_h] at hd; exact hpy.1.2.1 d hd
              | some d' => simp [hpx_h] at hd; subst hd; exact hpx.1.2.1 d' hpx_h
            · intro d hd
              rw [List.getLast?_append] at hd
              cases hpy_l : py.getLast? with
              | none => simp [hpy_l] at hd; exact hpx.1.2.2 d hd
              | some d' => simp [hpy_l] at hd; subst hd; exact hpy.1.2.2 d' hpy_l
          have hmk : FreeGroup.mk ((px ++ py).map stepLabel) = (x * y).1 := by
            rw [List.map_append, hpx.2, hpy.2, FreeGroup.mul_mk.symm,
              FreeGroup.mk_toWord, FreeGroup.mk_toWord]; rfl
          have hred : FreeGroup.Red ((px ++ py).map stepLabel) (x * y).1.toWord := by
            rw [← hmk, FreeGroup.toWord_mk]; exact FreeGroup.reduce.red
          obtain ⟨p', hp', hm', hw'⟩ := hred_star hjoin hred
          have heq : p' = (hcw_unique (x * y)).choose :=
            (hcw_unique (x * y)).choose_spec.2 p' ⟨hp', hm'⟩
          change walkPerm (hcw_unique (x * y)).choose = walkPerm py * walkPerm px
          rw [← heq, hw']; simp [walkPerm] }
    refine ⟨ψ, fun p hp hx => ?_⟩
    apply Subtype.ext
    have hred : FreeGroup.Red (p.map stepLabel) (FreeGroup.mk (p.map stepLabel)).toWord := by
      rw [FreeGroup.toWord_mk]; exact FreeGroup.reduce.red
    obtain ⟨p', hp', hm', hw'⟩ := hred_star hp hred
    have heq : p' = (hcw_unique ⟨FreeGroup.mk (p.map stepLabel), hx⟩).choose :=
      (hcw_unique _).choose_spec.2 p' ⟨hp', hm'⟩
    change walkPerm (hcw_unique _).choose = walkPerm p
    rw [← heq, hw']
  obtain ⟨ψ, hψ_walk⟩ := hcw_hom
  -- Restrict `ψ` to `maxPreimageSubgroup A e ≤ CW`; it is surjective onto `Hᵐᵒᵖ`!
  let incl : maxPreimageSubgroup A e →* CW := Subgroup.inclusion hmax_le_CW
  let ψ' : maxPreimageSubgroup A e →* Hᵐᵒᵖ := ψ.comp incl
  have hψ'_surj : Function.Surjective ψ' := by
    intro ⟨σ, hσ⟩
    have hσ_mem : σ ∈ maxSubgroupPermSet A e := hH ▸ hσ
    obtain ⟨h, hh, hact⟩ := hσ_mem
    obtain ⟨w, hw_eq⟩ := hh.1
    have hw : ∀ q : pIm e, evalWord A q.1 w = some (σ q).1 := fun q => by
      have := hact q; rwa [← hw_eq] at this
    have hmw : MapsSetTo A w (Ifin : Set Q) (Ifin : Set Q) := by
      rw [hIfin]; exact mapsSetTo_of_perm hw
    have hlift_perm : ∀ (w : List α) (S₁ S₂ : V)
        (hw : MapsSetTo A w (S₁.1 : Set Q) (S₂.1 : Set Q)),
        ∃ p : List (E × Bool),
          (p.IsChain fun d₁ d₂ => stepDst d₁ = stepSrc d₂) ∧
          (∀ d, p.head? = some d → stepSrc d = S₁) ∧
          (∀ d, p.getLast? = some d → stepDst d = S₂) ∧
          (p = [] → S₁ = S₂) ∧
          p.map stepLabel = w.map (fun a => (a, true)) ∧
          (∀ q : pIm e, evalWord A (φ S₁ (eIfin q)).1 w =
            some (φ S₂ (eIfin ((walkPerm p) q))).1) := by
      intro w
      induction w with
      | nil =>
        intro S₁ S₂ hw
        have heq : S₁ = S₂ := Subtype.ext (Finset.coe_injective ((mapsSetTo_nil A).mp hw))
        subst heq
        exact ⟨[], List.isChain_nil, by simp, by simp, fun _ => rfl, rfl, fun q => by simp [walkPerm, evalWord_nil]⟩
      | cons a rest ih =>
        intro S₁ S₂ hw
        obtain ⟨M, hMa, hMr⟩ := mapsSetTo_cons hw
        have hM_in : M ∈ V := by
          obtain ⟨⟨u, hu⟩, _⟩ := (mem_sccVerts_iff A Ifin S₁.1).mp S₁.2
          obtain ⟨v, hv⟩ := ((mem_sccVerts_iff A Ifin S₂.1).mp S₂.2).2
          exact (mem_sccVerts_iff A Ifin M).mpr
            ⟨⟨u ++ [a], mapsSetTo_append hu hMa⟩, ⟨rest ++ v, mapsSetTo_append hMr hv⟩⟩
        have hedE : (S₁.1, a) ∈ E :=
          (mem_sccEdges_iff A Ifin (S₁.1, a)).mpr ⟨S₁.2, M, hM_in, hMa⟩
        let ed : E := ⟨(S₁.1, a), hedE⟩
        let d : E × Bool := (ed, true)
        let MV : V := ⟨M, hM_in⟩
        have hdst_eq : stepDst d = MV := Subtype.ext (edgeDst_unique hedE hMa).symm
        obtain ⟨p, hcp, hhp, hlp, hnilp, hmp, hpeval⟩ := ih MV S₂ hMr
        refine ⟨d :: p, ?_, ?_, ?_, by simp, ?_, ?_⟩
        · exact isChain_cons_iff.mpr ⟨fun d' hd' => hdst_eq.trans (hhp d' hd').symm, hcp⟩
        · intro d' hd'; simp at hd'; subst hd'; rfl
        · intro d' hd'; cases p with
          | nil => simp at hd'; subst hd'; rw [hdst_eq, hnilp rfl]
          | cons _ _ => exact hlp d' (by simpa using hd')
        · simp [stepLabel, d, ed, hmp]
        · intro q
          rw [evalWord_cons]
          have hstep : evalWord A (φ S₁ (eIfin q)).1 [a] =
              some (φ MV (eIfin (edgePerm ed q))).1 := by
            have := mapsEquiv_eval (mapsSetTo_edgeDst hedE).2.2 (φ S₁ (eIfin q))
            have hφ_eq : ∀ (T₁ T₂ : V) (heq : T₁ = T₂) (x : Ifin),
                (φ T₁ x).1 = (φ T₂ x).1 := by intro T₁ T₂ heq x; subst heq; rfl
            have h2 : evalWord A (φ S₁ (eIfin q)).1 [a] = some (mapsEquiv (mapsSetTo_edgeDst hedE).2.2 (φ S₁ (eIfin q))).1 := this
            rw [h2]; congr 1
            have h3 : (φ MV (eIfin (edgePerm ed q))).1 = (φ ⟨edgeDst A Ifin ed.1, (mapsSetTo_edgeDst hedE).2.1⟩ (eIfin (edgePerm ed q))).1 := hφ_eq MV _ hdst_eq.symm _
            rw [h3]; simp [edgePerm, Equiv.trans_apply, Equiv.apply_symm_apply, ed]
          rw [evalWord_singleton] at hstep
          rw [hstep, Option.bind_some]
          have hwp : walkPerm (d :: p) = walkPerm p * edgePerm ed := by
            simp [walkPerm, stepPerm, d]
          rw [hwp, Equiv.Perm.mul_apply]
          exact hpeval (edgePerm ed q)
    obtain ⟨p, hcp, hhp, hlp, _, hmp, hpeval⟩ := hlift_perm w baseV baseV hmw
    have hmk_eq : FreeGroup.mk (p.map stepLabel) = wordToFree w := by
      rw [hmp]; exact freeGroup_mk_map_true w
    have hword_mem : wordToFree w ∈ maxPreimageSubgroup A e := by
      apply Subgroup.subset_closure
      exact ⟨w, rfl, σ, hH ▸ hσ, hw_eq.symm ▸ hh, fun q => by have := hact q; rwa [← hw_eq] at this⟩
    have hwalk_eq_σ : walkPerm p = σ := by
      ext q
      have h1 := hpeval q
      rw [hφ_base (eIfin q), hφ_base (eIfin ((walkPerm p) q))] at h1
      exact Option.some.inj (h1.symm.trans (hw q))
    refine ⟨⟨wordToFree w, hword_mem⟩, ?_⟩
    apply MulOpposite.unop_injective
    have hψp := hψ_walk p ⟨hcp, hhp, hlp⟩ (hmk_eq.symm ▸ hmax_le_CW hword_mem)
    have hx_eq : (⟨FreeGroup.mk (p.map stepLabel), hmk_eq.symm ▸ hmax_le_CW hword_mem⟩ : CW) =
        incl ⟨wordToFree w, hword_mem⟩ := Subtype.ext hmk_eq
    rw [hx_eq] at hψp
    exact hψp.trans (Subtype.ext hwalk_eq_σ)
  obtain ⟨f⟩ := hr
  let surjOp : FreeGroup (Fin r) →* Hᵐᵒᵖ := ψ'.comp f.symm.toMonoidHom
  let gens : Finset (Equiv.Perm (pIm e)) :=
    Finset.univ.image fun i : Fin r => (MulOpposite.unop (surjOp (FreeGroup.of i))).1
  have hgens_cl : Subgroup.closure (gens : Set (Equiv.Perm (pIm e))) = H := by
    apply le_antisymm
    · apply (Subgroup.closure_le H).mpr
      intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      exact (MulOpposite.unop (surjOp (FreeGroup.of i))).2
    · intro g hg
      obtain ⟨x, hx⟩ := hψ'_surj (MulOpposite.op ⟨g, hg⟩)
      let y : FreeGroup (Fin r) := f x
      have hval : (MulOpposite.unop (surjOp y)).1 = g := by
        have : surjOp y = MulOpposite.op ⟨g, hg⟩ := by simp [surjOp, y, hx]
        simp [this]
      have hy_mem : ∀ z : FreeGroup (Fin r),
          (MulOpposite.unop (surjOp z)).1 ∈ Subgroup.closure (gens : Set (Equiv.Perm (pIm e))) := by
        intro z
        refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
        · simp [map_one]
        · intro i
          apply Subgroup.subset_closure
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        · intro i hi
          rw [map_inv, MulOpposite.unop_inv]; exact Subgroup.inv_mem _ hi
        · intro z₁ z₂ h₁ h₂
          rw [map_mul, MulOpposite.unop_mul]; exact Subgroup.mul_mem _ h₂ h₁
      have := hy_mem y
      rwa [hval] at this
  exact (hk.2 gens hgens_cl).trans (by
    calc gens.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := Fintype.card_fin r)

/-! ### §1 remark: finite group rank `k` and free preimage rank `r_H` can differ -/

/-- For the two-word binary bifix code `X = {[0], [1]}` (`n = 2`), the minimal trim
decoder has 1 state, `d = 1`, trivial syntactic group `H = ⊥` (`k = 0`), and free
preimage subgroup `K_H = ⊤ ≃* FreeGroup (Fin 2)` (`r_H = 2 > 0`). -/
theorem different_ranks_example :
    let X : Finset (List (Fin 2)) := {[(0 : Fin 2)], [1]}
    let A : PartialDetAuto (Fin 2) Unit := ⟨fun _ _ => some (), (), fun _ => True⟩
    let e : Unit → Option Unit := pOne
    let H : Subgroup (Equiv.Perm (pIm e)) := ⊥
    X.card = 2 ∧
    IsBifixCode (X : Set (List (Fin 2))) ∧
    IsTrimMinimalFor A (X : Set (List (Fin 2))) ∧
    IsIdempotent A e ∧
    (pIm e).ncard = 1 ∧
    (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
    IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
    HasMinGenCount H 0 ∧
    HasFreeRank (maxPreimageSubgroup A e) 2 := by
  intro X A e H
  have hcard : X.card = 2 := by decide
  have hbif : IsBifixCode (X : Set (List (Fin 2))) := by
    have hne : ∀ w ∈ (X : Set (List (Fin 2))), w ≠ [] := by
      intro w hw; simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> simp
    have hlen1 : ∀ u ∈ (X : Set (List (Fin 2))), ∀ v ∈ (X : Set (List (Fin 2))),
        u.length = 1 ∧ v.length = 1 := by
      intro u hu v hv
      simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩
    refine ⟨⟨hne, fun u hu v hv hp => ?_⟩, ⟨hne, fun u hu v hv hs => ?_⟩⟩
    · obtain ⟨t, ht⟩ := hp
      have hl := hlen1 u hu v hv
      have : t = [] := by
        have := congrArg List.length ht; simp only [List.length_append, hl.1, hl.2] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      simpa [this] using ht
    · obtain ⟨t, ht⟩ := hs
      have hl := hlen1 u hu v hv
      have : t = [] := by
        have := congrArg List.length ht; simp only [List.length_append, hl.1, hl.2] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      simpa [this] using ht
  have heval : ∀ (q : Unit) (w : List (Fin 2)), evalWord A q w = some () := by
    intro _ w; induction w with
    | nil => rfl
    | cons c r ih => rw [evalWord_cons]; exact ih
  have htrim : IsTrimMinimalFor A (X : Set (List (Fin 2))) := by
    refine ⟨fun _ => ⟨[], rfl⟩, fun _ => ⟨[], (), rfl, trivial⟩, fun w => ?_,
      fun _ _ _ => Subsingleton.elim _ _⟩
    constructor
    · intro _; refine ⟨w.map fun c => [c], fun u hu => ?_, ?_⟩
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hu
        fin_cases c <;> simp [X]
      · have hfl : ∀ u : List (Fin 2), (u.map fun c => [c]).flatten = u := fun u => by
          induction u with
          | nil => rfl
          | cons c r ih => simp [ih]
        exact hfl w
    · intro _; exact ⟨(), heval () w, trivial⟩
  have he : IsIdempotent A e := ⟨⟨[], rfl⟩, rfl⟩
  have hpIm : pIm e = Set.univ := by ext u; exact ⟨fun _ => trivial, fun _ => ⟨u, rfl⟩⟩
  have hdeg : (pIm e).ncard = 1 := by rw [hpIm, Set.ncard_univ, Nat.card_eq_fintype_card]; rfl
  have hH_eq : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e := by
    ext σ
    have hσ1 : σ = 1 := by ext x
    subst hσ1
    simp only [H, Subgroup.coe_bot, Set.mem_singleton_iff, true_iff]
    exact ⟨e, ⟨⟨[], rfl⟩, rfl, rfl, e, ⟨[], rfl⟩, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  have htrans : IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) := by
    intro x y; refine ⟨1, Subgroup.one_mem _, Subtype.ext (Subsingleton.elim _ _)⟩
  have hrank : HasMinGenCount H 0 := ⟨⟨∅, rfl, by simp [H]⟩, fun _ _ => Nat.zero_le _⟩
  have htop : maxPreimageSubgroup A e = ⊤ := by
    rw [eq_top_iff]; intro x _
    refine FreeGroup.induction_on x (one_mem _) (fun c => ?_) (fun c hc => inv_mem hc)
      (fun _ _ h1 h2 => mul_mem h1 h2)
    apply Subgroup.subset_closure
    refine ⟨[c], by simp [wordToFree], 1, ?_, ?_, fun _ => rfl⟩
    · rw [← hH_eq]; exact Subgroup.one_mem _
    · have hm : syntaxMorph A [c] = e := funext fun _ => rfl
      rw [hm]; exact ⟨⟨[], rfl⟩, rfl, rfl, e, ⟨[], rfl⟩, rfl, rfl, rfl, rfl⟩
  have hfree : HasFreeRank (maxPreimageSubgroup A e) 2 := by
    rw [htop]; exact ⟨Subgroup.topEquiv⟩
  exact ⟨hcard, hbif, htrim, he, hdeg, hH_eq, htrans, hrank, hfree⟩

end FiniteGroupRankConjecture
