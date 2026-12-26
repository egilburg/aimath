module

public import GroupsOfCodesQuestion5.PrefixDecoder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Reduced Deterministic Decoder, Cyclic Letter Coordinates, and Alignment

Formalizes Sections 6 and 7.1 of the report:
- Minimal counterexample deterministic automaton `DetAuto` (finite, complete, strongly
  connected, acyclic off root) with Frobenius minimum-image action of degree `d ≥ 4`.
- Separation quotient and line-connected component reductions.
- Single-letter cyclic coordinates of exact length `k = d`, Frobenius kernel `N`,
  affine word bijections, odd degree `d ≥ 5`, intersection property (`|I ∩ J| ≤ 1`),
  and cycle alignment `h_A(L_x) = x` with off-zero forward paths `L_y → A_x` (`0 < y < x`).
-/

namespace GroupsOfCodesQuestion5

/-! ### Abstract finite complete strongly connected automaton with acyclic root deletion -/

/-- A finite complete strongly connected deterministic automaton in `Type 0` with distinguished
root `root` such that deleting `root` leaves an acyclic graph. -/
structure DetAuto where
  Q : Type
  Alph : Type
  instFintypeQ : Fintype Q
  instDecQ : DecidableEq Q
  instFintypeAlph : Fintype Alph
  instNonemptyAlph : Nonempty Alph
  instDecAlph : DecidableEq Alph
  step : Q → Alph → Q
  root : Q
  strong_conn : ∀ p q : Q, ∃ w : List Alph, List.foldl step p w = q
  acyclic_off_root : ∀ (q : Q) (w : List Alph), q ≠ root → w ≠ [] →
    List.foldl step q w = q → ∃ k < w.length, List.foldl step q (w.take (k + 1)) = root

attribute [instance] DetAuto.instFintypeQ DetAuto.instDecQ DetAuto.instFintypeAlph
  DetAuto.instNonemptyAlph DetAuto.instDecAlph

namespace DetAuto

/-- Word evaluation in a `DetAuto`. -/
def eval (D : DetAuto) (p : D.Q) (w : List D.Alph) : D.Q :=
  List.foldl D.step p w

@[simp] theorem eval_nil (D : DetAuto) (p : D.Q) : D.eval p [] = p := rfl
@[simp] theorem eval_cons (D : DetAuto) (p : D.Q) (a : D.Alph) (w : List D.Alph) :
    D.eval p (a :: w) = D.eval (D.step p a) w := rfl
theorem eval_append (D : DetAuto) (p : D.Q) (w₁ w₂ : List D.Alph) :
    D.eval p (w₁ ++ w₂) = D.eval (D.eval p w₁) w₂ := List.foldl_append

/-- Image of `D.Q` under a word `w`. -/
def img (D : DetAuto) (w : List D.Alph) : Finset D.Q :=
  Finset.univ.image (fun p => D.eval p w)

theorem img_append (D : DetAuto) (w₁ w₂ : List D.Alph) :
    D.img (w₁ ++ w₂) = (D.img w₁).image (fun p => D.eval p w₂) := by
  ext q
  simp only [img, Finset.mem_image, Finset.mem_univ, true_and, eval_append]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨D.eval p w₁, ⟨p, rfl⟩, rfl⟩
  · rintro ⟨r, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩

theorem img_card_le_left (D : DetAuto) (w₁ w₂ : List D.Alph) :
    (D.img (w₁ ++ w₂)).card ≤ (D.img w₁).card := by
  rw [img_append]; exact Finset.card_image_le

theorem img_card_le_right (D : DetAuto) (w₁ w₂ : List D.Alph) :
    (D.img (w₁ ++ w₂)).card ≤ (D.img w₂).card := by
  rw [img_append]
  exact Finset.card_le_card (fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)

open Classical in
/-- Minimum image cardinality `d` of `D`. -/
noncomputable def minRank (D : DetAuto) : ℕ :=
  Nat.find (⟨Fintype.card D.Q, [], by simp [img]⟩ : ∃ n : ℕ, ∃ w : List D.Alph, (D.img w).card = n)

open Classical in
theorem minRank_le (D : DetAuto) (w : List D.Alph) : D.minRank ≤ (D.img w).card :=
  Nat.find_min' (⟨Fintype.card D.Q, [], by simp [img]⟩ : ∃ n : ℕ, ∃ w : List D.Alph, (D.img w).card = n) ⟨w, rfl⟩

open Classical in
theorem exists_minWord (D : DetAuto) : ∃ w : List D.Alph, (D.img w).card = D.minRank :=
  Nat.find_spec (⟨Fintype.card D.Q, [], by simp [img]⟩ : ∃ n : ℕ, ∃ w : List D.Alph, (D.img w).card = n)

/-- A word of minimum rank. -/
def IsMinWord (D : DetAuto) (w : List D.Alph) : Prop :=
  (D.img w).card = D.minRank

/-- A line (minimum-rank image) of `D`. -/
def IsLine (D : DetAuto) (I : Finset D.Q) : Prop :=
  (∃ w : List D.Alph, D.img w = I) ∧ I.card = D.minRank

theorem IsMinWord.append_right {D : DetAuto} {w : List D.Alph} (hw : D.IsMinWord w) (u : List D.Alph) :
    D.IsMinWord (w ++ u) :=
  le_antisymm (le_trans (D.img_card_le_left w u) (le_of_eq hw)) (D.minRank_le _)

theorem IsMinWord.append_left {D : DetAuto} {w : List D.Alph} (hw : D.IsMinWord w) (u : List D.Alph) :
    D.IsMinWord (u ++ w) :=
  le_antisymm (le_trans (D.img_card_le_right u w) (le_of_eq hw)) (D.minRank_le _)

theorem IsLine.image_isLine {D : DetAuto} {I : Finset D.Q} (hI : D.IsLine I) (w : List D.Alph) :
    D.IsLine (I.image (fun p => D.eval p w)) := by
  rcases hI.1 with ⟨u, rfl⟩
  have hmin : D.IsMinWord u := hI.2
  have hmin' : (D.img (u ++ w)).card = D.minRank := hmin.append_right w
  rw [D.img_append] at hmin'
  exact ⟨⟨u ++ w, D.img_append u w⟩, hmin'⟩

theorem IsLine.injOn {D : DetAuto} {I : Finset D.Q} (hI : D.IsLine I) (w : List D.Alph) :
    Set.InjOn (fun p => D.eval p w) (I : Set D.Q) := by
  have hcard : (I.image (fun p => D.eval p w)).card = I.card := by
    rw [(hI.image_isLine w).2, hI.2]
  exact Finset.injOn_of_card_image_eq hcard

theorem IsLine.exists_proj {D : DetAuto} {I : Finset D.Q} (hI : D.IsLine I) :
    ∃ e : List D.Alph, D.img e = I ∧ ∀ p ∈ I, D.eval p e = p := by
  rcases hI.1 with ⟨w, rfl⟩
  have hinj := hI.injOn w
  have himg_eq : (D.img w).image (fun p => D.eval p w) = D.img w := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    · rw [(hI.image_isLine w).2, hI.2]
  let f : D.img w → D.img w := fun p =>
    ⟨D.eval p.1 w, (congrArg (D.eval p.1 w ∈ ·) himg_eq).mp (Finset.mem_image_of_mem _ p.2)⟩
  have hf_bi : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun p₁ p₂ h => Subtype.ext (hinj p₁.2 p₂.2 (congrArg Subtype.val h)), rfl⟩
  let σ : Equiv.Perm (D.img w) := Equiv.ofBijective f hf_bi
  let m := orderOf σ
  have hm_pos : 0 < m := orderOf_pos σ
  have hpow : ∀ k : ℕ, ∀ p : D.img w, D.eval p.1 (wordPow w k) = ((σ ^ k) p).1 := by
    intro k
    induction k with
    | zero => intro p; simp [wordPow]
    | succ k ih =>
      intro p
      rw [wordPow_succ, eval_append]
      have h1 : D.eval p.1 w = (σ p).1 := rfl
      rw [h1, ih (σ p), pow_succ]; rfl
  refine ⟨wordPow w m, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq, wordPow_succ_right, eval_append]
      exact Finset.mem_image.mpr ⟨D.eval p (wordPow w (m - 1)), Finset.mem_univ _, rfl⟩
    · rw [hI.2]; exact D.minRank_le _
  · intro p hp
    have := hpow m ⟨p, hp⟩
    rw [pow_orderOf_eq_one] at this
    exact this

/-- A permutation of a line `I` belongs to the global group `G(D, I)` if induced by some word. -/
def IsGroupPerm (D : DetAuto) (I : Finset D.Q) (σ : Equiv.Perm I) : Prop :=
  ∃ w : List D.Alph, ∀ p : I, D.eval p.1 w = (σ p).1

/-- The global group `G(D, I)` as a subgroup of `Equiv.Perm I`. -/
def lineSubgroup (D : DetAuto) (I : Finset D.Q) : Subgroup (Equiv.Perm I) where
  carrier := {σ | D.IsGroupPerm I σ}
  one_mem' := ⟨[], fun _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    exact ⟨w₂ ++ w₁, fun p => by rw [eval_append, hw₂ p, hw₁ (τ p)]; rfl⟩
  inv_mem' := by
    rintro σ ⟨w, hw⟩
    let m := orderOf σ
    have hm_pos : 0 < m := orderOf_pos σ
    refine ⟨wordPow w (m - 1), fun p => ?_⟩
    have hpow : ∀ k : ℕ, ∀ q : I, D.eval q.1 (wordPow w k) = ((σ ^ k) q).1 := by
      intro k
      induction k with
      | zero => intro q; simp [wordPow]
      | succ k ih =>
        intro q
        rw [wordPow_succ, eval_append, hw q, ih (σ q), pow_succ]; rfl
    rw [hpow (m - 1) p]
    have hinv : σ ^ (m - 1) = σ⁻¹ := by
      apply mul_left_cancel (a := σ)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hm_pos, pow_orderOf_eq_one]
    rw [hinv]

/-- Any word mapping line `I` to line `J` induces a bijection `I ≃ J` with a word inverse on `J`,
conjugating `G(D, I)` to `G(D, J)`. -/
theorem IsLine.word_bijection {D : DetAuto} {I J : Finset D.Q}
    (hI : D.IsLine I) (hJ : D.IsLine J) {w : List D.Alph}
    (hw : I.image (fun p => D.eval p w) = J) :
    ∃ (ψ : I ≃ J) (wInv : List D.Alph),
      (∀ p : I, D.eval p.1 w = (ψ p).1) ∧
      (∀ q : J, D.eval q.1 wInv = (ψ.symm q).1) ∧
      (∀ σ : Equiv.Perm I, D.IsGroupPerm I σ ↔ D.IsGroupPerm J (ψ.permCongr σ)) := by
  have hinj := hI.injOn w
  let f : I → J := fun p => ⟨D.eval p.1 w, by rw [← hw]; exact Finset.mem_image_of_mem _ p.2⟩
  have hf_bi : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun p₁ p₂ h => Subtype.ext (hinj p₁.2 p₂.2 (congrArg Subtype.val h)),
       by simp [hI.2, hJ.2]⟩
  let ψ : I ≃ J := Equiv.ofBijective f hf_bi
  rcases hI.exists_proj with ⟨eI, heI_img, _⟩
  have heI_JI : J.image (fun q => D.eval q eI) = I := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
      rw [← heI_img]; exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    · rw [(hJ.image_isLine eI).2, hI.2]
  have hge_inj := hJ.injOn eI
  let g : J → I := fun q => ⟨D.eval q.1 eI, by rw [← heI_JI]; exact Finset.mem_image_of_mem _ q.2⟩
  have hg_bi : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun q₁ q₂ h => Subtype.ext (hge_inj q₁.2 q₂.2 (congrArg Subtype.val h)),
       by simp [hI.2, hJ.2]⟩
  let gf : Equiv.Perm I := ψ.trans (Equiv.ofBijective g hg_bi)
  let m := orderOf gf
  have hm_pos : 0 < m := orderOf_pos gf
  let wInv := eI ++ wordPow (w ++ eI) (m - 1)
  have hwInv_act : ∀ q : J, D.eval q.1 wInv = (ψ.symm q).1 := by
    intro q
    have hgf_pow : ∀ k : ℕ, ∀ p : I, D.eval p.1 (wordPow (w ++ eI) k) = ((gf ^ k) p).1 := by
      intro k
      induction k with
      | zero => intro p; simp [wordPow]
      | succ k ih =>
        intro p
        rw [wordPow_succ, eval_append, eval_append]
        have hstep : D.eval (D.eval p.1 w) eI = (gf p).1 := rfl
        rw [hstep, ih (gf p), pow_succ]; rfl
    simp only [wInv, eval_append]
    have hq_g : D.eval q.1 eI = (g q).1 := rfl
    rw [hq_g, hgf_pow (m - 1) (g q)]
    have hEq : (gf ^ (m - 1)) (g q) = ψ.symm q := by
      apply gf.injective
      have hL : gf ((gf ^ (m - 1)) (g q)) = (gf ^ m) (g q) := by
        have : m = (m - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ']
        rfl
      rw [hL, pow_orderOf_eq_one]
      change g q = g (ψ (ψ.symm q))
      rw [Equiv.apply_symm_apply]
    rw [hEq]
  refine ⟨ψ, wInv, fun _ => rfl, hwInv_act, fun σ => ?_⟩
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨wInv ++ u ++ w, fun q => ?_⟩
    rw [eval_append, eval_append, hwInv_act q, hu (ψ.symm q)]; rfl
  · rintro ⟨u, hu⟩
    refine ⟨w ++ u ++ wInv, fun p => ?_⟩
    rw [eval_append D _ (w ++ u) wInv, eval_append D _ w u]
    have hp : D.eval p.1 w = (ψ p).1 := rfl
    rw [hp, hu (ψ p), hwInv_act]; simp [Equiv.permCongr_apply]

theorem IsLine.permIso {D : DetAuto} {I J : Finset D.Q} (hI : D.IsLine I) (hJ : D.IsLine J) :
    IsPermIso {σ : Equiv.Perm I | D.IsGroupPerm I σ} {σ : Equiv.Perm J | D.IsGroupPerm J σ} := by
  rcases hJ.1 with ⟨wJ, hwJ⟩
  have himg : I.image (fun p => D.eval p wJ) = J := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      rw [← hwJ]; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    · rw [(hI.image_isLine wJ).2, hJ.2]
  rcases hI.word_bijection hJ himg with ⟨ψ, _, _, _, hiso⟩
  exact ⟨ψ, hiso⟩

/-- A `DetAuto` has a Frobenius global action of degree `d`. -/
def HasFrobAction (D : DetAuto) (d : ℕ) : Prop :=
  D.minRank = d ∧ ∃ I : Finset D.Q, D.IsLine I ∧ IsFrobeniusAction {σ : Equiv.Perm I | D.IsGroupPerm I σ}

theorem isFrobeniusAction_of_isPermIso {β γ : Type*} {G : Set (Equiv.Perm β)}
    {H : Set (Equiv.Perm γ)} (hiso : IsPermIso G H) (hfrob : IsFrobeniusAction G) :
    IsFrobeniusAction H := by
  rcases hiso with ⟨ψ, hψ⟩
  rcases hfrob with ⟨htrans, ⟨x₀, g₀, hg₀, hg₀_ne, hg₀_fix⟩, htwo⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rcases htrans (ψ.symm x) (ψ.symm y) with ⟨g, hg, hgx⟩
    refine ⟨ψ.permCongr g, (hψ g).mp hg, ?_⟩
    simp [Equiv.permCongr_apply, hgx]
  · refine ⟨ψ x₀, ψ.permCongr g₀, (hψ g₀).mp hg₀, ?_, ?_⟩
    · intro h1; apply hg₀_ne
      apply Equiv.ext; intro y
      have := congrFun (congrArg DFunLike.coe h1) (ψ y)
      simp [Equiv.permCongr_apply] at this
      exact this
    · simp [Equiv.permCongr_apply, hg₀_fix]
  · intro h hh hh_ne x y hx hy
    let g := ψ.symm.permCongr h
    have hg_eq : ψ.permCongr g = h := by
      ext z; simp [g, Equiv.permCongr_apply]
    have hg_mem : g ∈ G := (hψ g).mpr (hg_eq ▸ hh)
    have hg_ne : g ≠ 1 := by
      intro h1; apply hh_ne; rw [← hg_eq, h1]; ext z; simp [Equiv.permCongr_apply]
    have hgx : g (ψ.symm x) = ψ.symm x := by simp [g, Equiv.permCongr_apply, hx]
    have hgy : g (ψ.symm y) = ψ.symm y := by simp [g, Equiv.permCongr_apply, hy]
    exact ψ.symm.injective (htwo g hg_mem hg_ne (ψ.symm x) (ψ.symm y) hgx hgy)

theorem HasFrobAction.all_lines {D : DetAuto} {d : ℕ} (hf : D.HasFrobAction d)
    {J : Finset D.Q} (hJ : D.IsLine J) :
    IsFrobeniusAction {σ : Equiv.Perm J | D.IsGroupPerm J σ} := by
  rcases hf.2 with ⟨I, hI, hIf⟩
  exact isFrobeniusAction_of_isPermIso (hI.permIso hJ) hIf

/-- Every state of `D` lies on some line (by strong connectivity). -/
theorem exists_line_mem (D : DetAuto) (q : D.Q) : ∃ I : Finset D.Q, D.IsLine I ∧ q ∈ I := by
  rcases D.exists_minWord with ⟨w, hw⟩
  have hI : D.IsLine (D.img w) := ⟨⟨w, rfl⟩, hw⟩
  have hne : (D.img w).Nonempty := ⟨D.eval D.root w, Finset.mem_image.mpr ⟨D.root, Finset.mem_univ _, rfl⟩⟩
  rcases hne with ⟨p, hp⟩
  rcases D.strong_conn p q with ⟨u, hu⟩
  refine ⟨(D.img w).image (fun r => D.eval r u), hI.image_isLine u, ?_⟩
  exact Finset.mem_image.mpr ⟨p, hp, hu⟩

/-! ### Converting a finite maximal prefix code decoder into a `DetAuto` -/

theorem exists_detAuto_of_maxPrefix {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α)))
    {I₀ : Finset (List α)} (hI₀ : IsMinImage X I₀)
    (hfrob : IsFrobeniusAction {σ : Equiv.Perm I₀ | IsDecoderPerm X I₀ σ}) :
    ∃ D : DetAuto, D.HasFrobAction I₀.card := by
  classical
  let Qset := properPrefixesFinset X
  let eQ : Qset ≃ Fin Qset.card := (Fintype.equivFin Qset).trans (finCongr (Fintype.card_coe Qset))
  let eAlph : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hnil_mem : [] ∈ Qset := nil_mem_properPrefixesFinset X hmax
  let stepF : Fin Qset.card → Fin (Fintype.card α) → Fin Qset.card := fun q a =>
    eQ ⟨decoderStep X (eQ.symm q).1 (eAlph.symm a),
      decoderStep_mem_properPrefixes X hmax (eQ.symm q).2 (eAlph.symm a)⟩
  have heval_eq : ∀ (q : Fin Qset.card) (w : List (Fin (Fintype.card α))),
      (eQ.symm (List.foldl stepF q w)).1 = decoderEval X (eQ.symm q).1 (w.map eAlph.symm) := by
    intro q w
    induction w generalizing q with
    | nil => simp [decoderEval]
    | cons a w ih =>
      simp only [List.foldl_cons, List.map_cons, decoderEval_cons]
      rw [ih (stepF q a)]
      simp [stepF]
  have hstrong : ∀ p q : Fin Qset.card, ∃ w : List (Fin (Fintype.card α)),
      List.foldl stepF p w = q := by
    intro p q
    rcases decoder_exists_return X hmax.1 (eQ.symm p).2 with ⟨s, hs⟩
    let qlist := (eQ.symm q).1
    have hq_reach : decoderEval X [] qlist = qlist := by
      rcases (mem_properPrefixesFinset X qlist).mp (eQ.symm q).2 with ⟨x, hx, ⟨t, ht⟩, hne⟩
      have hlen : qlist.length < x.length := by
        rw [← ht, List.length_append]
        cases t with
        | nil => simp at ht; exact (hne ht).elim
        | cons _ _ => simp
      have htake : x.take qlist.length = qlist := by rw [← ht]; simp
      have := decoderEval_nil_properPrefix X hmax.1 hx qlist.length hlen
      rwa [htake] at this
    refine ⟨(s ++ qlist).map eAlph, ?_⟩
    apply eQ.symm.injective
    apply Subtype.ext
    rw [heval_eq]
    have hmap : ((s ++ qlist).map eAlph).map eAlph.symm = s ++ qlist := by
      rw [List.map_map]; simp
    rw [hmap, decoderEval_append, hs, hq_reach]
  have hacyc : ∀ (q : Fin Qset.card) (w : List (Fin (Fintype.card α))),
      q ≠ eQ ⟨[], hnil_mem⟩ → w ≠ [] → List.foldl stepF q w = q →
      ∃ k < w.length, List.foldl stepF q (w.take (k + 1)) = eQ ⟨[], hnil_mem⟩ := by
    intro q w hq_ne hw_ne hloop
    by_contra hno
    push Not at hno
    -- If it never hits root, length strictly increases by |w|!
    have hgrow : ∀ k ≤ w.length,
        (eQ.symm (List.foldl stepF q (w.take k))).1.length = (eQ.symm q).1.length + k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep_ne : List.foldl stepF q (w.take (k + 1)) ≠ eQ ⟨[], hnil_mem⟩ := hno k (by omega)
        have h1 := heval_eq q (w.take (k + 1))
        have h2 := heval_eq q (w.take k)
        have htake : w.take (k + 1) = w.take k ++ [w[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [htake, List.map_append, decoderEval_append, List.map_singleton] at h1
        simp only [decoderEval, List.foldl_cons, List.foldl_nil, decoderStep] at h1
        split_ifs at h1 with hmem
        · exfalso; apply hstep_ne
          apply eQ.symm.injective; apply Subtype.ext; rw [htake]; simpa using h1
        · rw [htake, h1, List.length_append]
          change (decoderEval X (eQ.symm q).1 ((w.take k).map eAlph.symm)).length + _ = _
          rw [← h2, ih (by omega)]
          simp; omega
    have hfull := hgrow w.length (le_refl _)
    rw [List.take_length, hloop] at hfull
    have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
    omega
  have : Nonempty (Fin (Fintype.card α)) := ⟨eAlph (Classical.arbitrary α)⟩
  let D : DetAuto :=
    ⟨Fin Qset.card, Fin (Fintype.card α), inferInstance, inferInstance, inferInstance, inferInstance,
     inferInstance, stepF, eQ ⟨[], hnil_mem⟩, hstrong, hacyc⟩
  -- Compare images of D with decoderImage X
  have himg_card : ∀ w : List (Fin (Fintype.card α)),
      (D.img w).card = (decoderImage X (w.map eAlph.symm)).card := by
    intro w
    have heq_img : (D.img w).image (fun q => (eQ.symm q).1) = decoderImage X (w.map eAlph.symm) := by
      ext s
      simp only [DetAuto.img, decoderImage, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, ⟨p, rfl⟩, rfl⟩
        exact ⟨(eQ.symm p).1, (eQ.symm p).2, (heval_eq p w).symm⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨D.eval (eQ ⟨p, hp⟩) w, ⟨eQ ⟨p, hp⟩, rfl⟩, ?_⟩
        change (eQ.symm (List.foldl stepF (eQ ⟨p, hp⟩) w)).1 = _
        rw [heval_eq]; simp
    rw [← heq_img, Finset.card_image_of_injective _ (fun a b h => eQ.symm.injective (Subtype.ext h))]
  have hminRank : D.minRank = I₀.card := by
    apply le_antisymm
    · rcases hI₀.1 with ⟨w₀, hw₀⟩
      calc D.minRank ≤ (D.img (w₀.map eAlph)).card := D.minRank_le _
        _ = (decoderImage X ((w₀.map eAlph).map eAlph.symm)).card := himg_card _
        _ = I₀.card := by rw [List.map_map]; simp [hw₀]
    · rcases D.exists_minWord with ⟨w, hw⟩
      rw [← hw, himg_card]
      exact hI₀.2 _
  rcases hI₀.1 with ⟨w₀, hw₀⟩
  let I_D := D.img (w₀.map eAlph)
  have hI_D_line : D.IsLine I_D := by
    refine ⟨⟨w₀.map eAlph, rfl⟩, ?_⟩
    rw [himg_card, List.map_map]; simp [hw₀, hminRank]
  -- Bijection I₀ ≃ I_D preserving global group permutations!
  have hI_D_mem : ∀ q : Fin Qset.card, q ∈ I_D ↔ (eQ.symm q).1 ∈ I₀ := by
    intro q
    rw [← hw₀]
    simp only [I_D, DetAuto.img, decoderImage, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(eQ.symm p).1, (eQ.symm p).2, ?_⟩
      change decoderEval X (eQ.symm p).1 w₀ = (eQ.symm (List.foldl stepF p (w₀.map eAlph))).1
      have h1 := heval_eq p (w₀.map eAlph)
      rw [List.map_map] at h1; simpa using h1.symm
    · rintro ⟨p, hp, hp_eq⟩
      refine ⟨eQ ⟨p, hp⟩, ?_⟩
      apply eQ.symm.injective; apply Subtype.ext
      change (eQ.symm (List.foldl stepF (eQ ⟨p, hp⟩) (w₀.map eAlph))).1 = (eQ.symm q).1
      have h1 := heval_eq (eQ ⟨p, hp⟩) (w₀.map eAlph)
      simp only [List.map_map, Equiv.symm_comp_self, List.map_id, Equiv.symm_apply_apply] at h1
      exact h1.trans hp_eq
  let ψ : I₀ ≃ I_D :=
    { toFun := fun p => ⟨eQ ⟨p.1, decoderImage_subset X hmax w₀ (hw₀.symm ▸ p.2)⟩,
        (hI_D_mem _).mpr (by simp)⟩
      invFun := fun q => ⟨(eQ.symm q.1).1, (hI_D_mem q.1).mp q.2⟩
      left_inv := fun p => by apply Subtype.ext; simp
      right_inv := fun q => by apply Subtype.ext; simp }
  have hiso : IsPermIso {σ : Equiv.Perm I₀ | IsDecoderPerm X I₀ σ}
      {σ : Equiv.Perm I_D | D.IsGroupPerm I_D σ} := by
    refine ⟨ψ, fun σ => ?_⟩
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w.map eAlph, fun q => ?_⟩
      apply eQ.symm.injective; apply Subtype.ext
      have h1 := heval_eq q.1 (w.map eAlph)
      rw [List.map_map] at h1
      simp only [Equiv.symm_comp_self, List.map_id] at h1
      change (eQ.symm (List.foldl stepF q.1 (w.map eAlph))).1 = _
      have hq : decoderEval X (eQ.symm q.1).1 w = (σ (ψ.symm q)).1 := hw (ψ.symm q)
      rw [h1, hq]
      simp [ψ, Equiv.permCongr_apply]
    · rintro ⟨w, hw⟩
      refine ⟨w.map eAlph.symm, fun p => ?_⟩
      have h1 := heval_eq (ψ p).1 w
      have h2 : (eQ.symm (ψ p).1).1 = p.1 := by simp [ψ]
      rw [h2] at h1
      rw [← h1]
      have h3 := hw (ψ p)
      change (eQ.symm (D.eval (ψ p).1 w)).1 = (σ p).1
      rw [h3]
      simp [ψ, Equiv.permCongr_apply]
  exact ⟨D, hminRank, I_D, hI_D_line, isFrobeniusAction_of_isPermIso hiso hfrob⟩

/-! ### Separation and connectedness reductions for a minimal-state `DetAuto` -/

/-- Two states are min-word equivalent if they agree under all minimum-rank words. -/
def MinEquiv (D : DetAuto) (p q : D.Q) : Prop :=
  ∀ w : List D.Alph, D.IsMinWord w → D.eval p w = D.eval q w

/-- `D` is separated if distinct states are distinguished by some minimum-rank word. -/
def IsSeparated (D : DetAuto) : Prop :=
  ∀ p q : D.Q, D.MinEquiv p q → p = q

/-- `D` is minimal among `DetAuto`s with a Frobenius action of degree `d`. -/
def IsMinimalFrob (D : DetAuto) (d : ℕ) : Prop :=
  D.HasFrobAction d ∧ ∀ D' : DetAuto, D'.HasFrobAction d → Fintype.card D.Q ≤ Fintype.card D'.Q

theorem IsMinimalFrob.separated {D : DetAuto} {d : ℕ} (hmin : D.IsMinimalFrob d) :
    D.IsSeparated := by
  classical
  let s : Setoid D.Q :=
    ⟨D.MinEquiv,
     ⟨fun _ _ _ => rfl, fun h w hw => (h w hw).symm, fun h₁ h₂ w hw => (h₁ w hw).trans (h₂ w hw)⟩⟩
  let Q' := Quotient s
  have hcong : ∀ (p q : D.Q) (a : D.Alph), D.MinEquiv p q → D.MinEquiv (D.step p a) (D.step q a) := by
    intro p q a hpq w hw
    have hw' : D.IsMinWord (a :: w) := by
      have : a :: w = [a] ++ w := rfl
      rw [this]; exact hw.append_left [a]
    exact hpq (a :: w) hw'
  let step' : Q' → D.Alph → Q' := fun x a =>
    Quotient.liftOn x (fun p => Quotient.mk s (D.step p a)) (fun _ _ h => Quotient.sound (hcong _ _ a h))
  have heval' : ∀ (p : D.Q) (w : List D.Alph), List.foldl step' (Quotient.mk s p) w = Quotient.mk s (D.eval p w) := by
    intro p w
    induction w generalizing p with
    | nil => rfl
    | cons a w ih => exact ih (D.step p a)
  have hstrong' : ∀ x y : Q', ∃ w : List D.Alph, List.foldl step' x w = y := by
    intro x y
    refine Quotient.inductionOn₂ x y fun p q => ?_
    rcases D.strong_conn p q with ⟨w, hw⟩
    exact ⟨w, by rw [heval']; exact congrArg (Quotient.mk s) hw⟩
  have hacyc' : ∀ (x : Q') (w : List D.Alph), x ≠ Quotient.mk s D.root → w ≠ [] →
      List.foldl step' x w = x → ∃ k < w.length, List.foldl step' x (w.take (k + 1)) = Quotient.mk s D.root := by
    intro x w hx_ne hw_ne hloop
    refine Quotient.inductionOn x (fun p hx_ne hloop => ?_) hx_ne hloop
    by_contra hno
    push Not at hno
    -- Trace p, eval p w, eval p w^2, ... in finite D.Q; none can ever hit D.root!
    have hno_pow : ∀ m : ℕ, ∀ k < (wordPow w m).length,
        D.eval p (wordPow w m |>.take (k + 1)) ≠ D.root := by
      intro m k hk hhit
      -- Write k = q_div * w.length + rem with rem < w.length
      have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
      let qd := k / w.length
      let rem := k % w.length
      have hrem_lt : rem < w.length := Nat.mod_lt k hw_pos
      have hk_eq : k + 1 = qd * w.length + (rem + 1) := by
        have hdm := Nat.div_add_mod k w.length
        rw [Nat.mul_comm] at hdm
        dsimp only [qd, rem]; omega
      have hqd_lt : qd < m := by
        rw [wordPow_length] at hk
        by_contra hge
        have : m * w.length ≤ qd * w.length := Nat.mul_le_mul_right _ (Nat.le_of_not_lt hge)
        omega
      have htake_pow : (wordPow w m).take (k + 1) = wordPow w qd ++ w.take (rem + 1) := by
        have hm_split : wordPow w m = wordPow w qd ++ (w ++ wordPow w (m - qd - 1)) := by
          rw [← wordPow_succ, ← wordPow_add]; congr 1; omega
        rw [hm_split, hk_eq, ← wordPow_length w qd, List.take_append,
            List.take_of_length_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega)]
      rw [htake_pow, eval_append] at hhit
      have hloop_pow : ∀ j : ℕ, List.foldl step' (Quotient.mk s p) (wordPow w j) = Quotient.mk s p := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [wordPow_succ, List.foldl_append, hloop, ih]
      have hq_eq : Quotient.mk s (D.eval p (wordPow w qd)) = Quotient.mk s p := by
        rw [← heval', hloop_pow qd]
      have hres : List.foldl step' (Quotient.mk s p) (w.take (rem + 1)) = Quotient.mk s D.root := by
        rw [← hq_eq, heval', hhit]
      exact hno rem hrem_lt hres
    let seq : ℕ → D.Q := fun m => D.eval p (wordPow w m)
    rcases Finite.exists_ne_map_eq_of_infinite seq with ⟨i, j, hij_ne, hseq⟩
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hseq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
    have hloop_ij : D.eval (seq i) (wordPow w (j - i)) = seq i := by
      dsimp [seq] at hseq ⊢
      rw [← eval_append, ← wordPow_add, Nat.add_sub_of_le (le_of_lt hij)]
      exact hseq.symm
    have hsi_ne : seq i ≠ D.root := by
      intro h0
      have hloop_pow : ∀ m : ℕ, List.foldl step' (Quotient.mk s p) (wordPow w m) = Quotient.mk s p := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [wordPow_succ, List.foldl_append, hloop, ih]
      apply hx_ne
      rw [← hloop_pow i, heval']
      exact congrArg (Quotient.mk s) h0
    have hwji_ne : wordPow w (j - i) ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      rw [wordPow_length, List.length_nil] at hlen
      have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
      have hji_pos : 0 < j - i := Nat.sub_pos_of_lt hij
      nlinarith
    rcases D.acyclic_off_root (seq i) (wordPow w (j - i)) hsi_ne hwji_ne hloop_ij with ⟨k, hk, hhit⟩
    have hfull_hit : D.eval p ((wordPow w j).take (i * w.length + k + 1)) = D.root := by
      have hj_eq : wordPow w j = wordPow w i ++ wordPow w (j - i) := by
        rw [← wordPow_add, Nat.add_sub_of_le (le_of_lt hij)]
      rw [hj_eq, List.take_append]
      have h1 : (wordPow w i).take (i * w.length + k + 1) = wordPow w i :=
        List.take_of_length_le (by rw [wordPow_length]; omega)
      have h2 : i * w.length + k + 1 - (wordPow w i).length = k + 1 := by
        rw [wordPow_length]; omega
      rw [h1, h2, eval_append]
      exact hhit
    have hlt_j : i * w.length + k < (wordPow w j).length := by
      rw [wordPow_length] at hk ⊢
      have : j = i + (j - i) := by omega
      rw [this, Nat.add_mul]
      omega
    exact hno_pow j (i * w.length + k) hlt_j hfull_hit
  let D' : DetAuto :=
    ⟨Q', D.Alph, inferInstance, inferInstance, D.instFintypeAlph, D.instNonemptyAlph, D.instDecAlph,
     step', Quotient.mk s D.root, hstrong', hacyc'⟩
  -- Prove D' has the exact same Frobenius action of degree d!
  have himg'_eq : ∀ w : List D.Alph, D'.img w = (D.img w).image (Quotient.mk s) := by
    intro w
    ext x
    simp only [DetAuto.img, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      refine Quotient.inductionOn y fun p => ⟨D.eval p w, ⟨p, rfl⟩, (heval' p w).symm⟩
    · rintro ⟨q, ⟨p, rfl⟩, rfl⟩
      exact ⟨Quotient.mk s p, heval' p w⟩
  have hinj_line : ∀ {I : Finset D.Q}, D.IsLine I → Set.InjOn (Quotient.mk s) (I : Set D.Q) := by
    intro I hI p hp q hq hEq
    rcases hI.exists_proj with ⟨eI, heI_img, heI_fix⟩
    have hmin_e : D.IsMinWord eI := by rw [IsMinWord, heI_img, hI.2]
    have hmeq : D.MinEquiv p q := Quotient.exact hEq
    rw [← heI_fix p hp, ← heI_fix q hq]
    exact hmeq eI hmin_e
  have hminRank' : D'.minRank = d := by
    apply le_antisymm
    · rcases D.exists_minWord with ⟨w, hw⟩
      calc D'.minRank ≤ (D'.img w).card := D'.minRank_le w
        _ ≤ (D.img w).card := by rw [himg'_eq]; exact Finset.card_image_le
        _ = d := hw.trans hmin.1.1
    · rcases D'.exists_minWord with ⟨w, hw⟩
      rcases D.exists_minWord with ⟨u, hu⟩
      have hI : D.IsLine (D.img u) := ⟨⟨u, rfl⟩, hu⟩
      have hIu : D.IsLine ((D.img u).image (fun p => D.eval p w)) := hI.image_isLine w
      have hsub : ((D.img u).image (fun p => D.eval p w)).image (Quotient.mk s) ⊆ D'.img w := by
        rw [himg'_eq]
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
        exact Finset.mem_image.mpr ⟨D.eval p w, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, rfl⟩
      calc d = ((D.img u).image (fun p => D.eval p w)).card := hmin.1.1.symm.trans hIu.2.symm
        _ = (((D.img u).image (fun p => D.eval p w)).image (Quotient.mk s)).card :=
            (Finset.card_image_of_injOn (hinj_line hIu)).symm
        _ ≤ (D'.img w).card := Finset.card_le_card hsub
        _ = D'.minRank := hw
  rcases hmin.1.2 with ⟨I, hI, hIfrob⟩
  let I' := I.image (Quotient.mk s)
  have hI'_line : D'.IsLine I' := by
    rcases hI.1 with ⟨wI, rfl⟩
    refine ⟨⟨wI, himg'_eq wI⟩, ?_⟩
    rw [Finset.card_image_of_injOn (hinj_line hI), hI.2, hmin.1.1, hminRank']
  let ψ : I ≃ I' := Equiv.ofBijective
    (fun p => ⟨Quotient.mk s p.1, Finset.mem_image_of_mem _ p.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun p₁ p₂ h => Subtype.ext (hinj_line hI p₁.2 p₂.2 (congrArg Subtype.val h)),
       by rw [Fintype.card_coe, Fintype.card_coe, Finset.card_image_of_injOn (hinj_line hI)]⟩)
  have hiso : IsPermIso {σ : Equiv.Perm I | D.IsGroupPerm I σ}
      {σ : Equiv.Perm I' | D'.IsGroupPerm I' σ} := by
    rcases hI.exists_proj with ⟨eI, heI_img, heI_fix⟩
    have hmin_eI : D.IsMinWord eI := by rw [IsMinWord, heI_img, hI.2]
    refine ⟨ψ, fun σ => ?_⟩
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, fun q => ?_⟩
      let p := ψ.symm q
      have hqp : q.1 = Quotient.mk s p.1 := (congrArg Subtype.val (ψ.apply_symm_apply q)).symm
      rw [hqp]
      change List.foldl step' (Quotient.mk s p.1) w = _
      rw [heval', hw p]
      rfl
    · rintro ⟨w, hw⟩
      refine ⟨w ++ eI, fun p => ?_⟩
      rw [eval_append]
      have h1 := hw (ψ p)
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
      change List.foldl step' (Quotient.mk s p.1) w = Quotient.mk s (σ p).1 at h1
      rw [heval'] at h1
      have hmeq : D.MinEquiv (D.eval p.1 w) (σ p).1 := Quotient.exact h1
      rw [hmeq eI hmin_eI, heI_fix (σ p).1 (σ p).2]
  have hD'_frob : D'.HasFrobAction d :=
    ⟨hminRank', I', hI'_line, isFrobeniusAction_of_isPermIso hiso hIfrob⟩
  have hcard_le : Fintype.card D.Q ≤ Fintype.card Q' := hmin.2 D' hD'_frob
  -- Since Quotient.mk s : D.Q → Q' is surjective and |D.Q| ≤ |Q'|, it is injective!
  have hsurj : Function.Surjective (Quotient.mk s) := Quotient.exists_rep
  have hcard_ge : Fintype.card Q' ≤ Fintype.card D.Q := Fintype.card_le_of_surjective _ hsurj
  have hinj : Function.Injective (Quotient.mk s) :=
    (Fintype.bijective_iff_surjective_and_card (Quotient.mk s)).mpr ⟨hsurj, le_antisymm hcard_le hcard_ge⟩ |>.1
  intro p q hpq
  exact hinj (Quotient.sound hpq)

/-- Two states lie on a common line. -/
def SameLine (D : DetAuto) (p q : D.Q) : Prop :=
  ∃ I : Finset D.Q, D.IsLine I ∧ p ∈ I ∧ q ∈ I

/-- Line-connectedness equivalence relation on `D.Q`. -/
def LineConn (D : DetAuto) (p q : D.Q) : Prop :=
  Relation.ReflTransGen D.SameLine p q

theorem LineConn.refl (D : DetAuto) (p : D.Q) : D.LineConn p p :=
  Relation.ReflTransGen.refl

theorem LineConn.symm {D : DetAuto} {p q : D.Q} (h : D.LineConn p q) : D.LineConn q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨I, hI, ha, hb⟩
    exact Relation.ReflTransGen.head ⟨I, hI, hb, ha⟩ ih

theorem LineConn.trans {D : DetAuto} {p q r : D.Q} (h₁ : D.LineConn p q) (h₂ : D.LineConn q r) :
    D.LineConn p r :=
  Relation.ReflTransGen.trans h₁ h₂

theorem LineConn.step {D : DetAuto} {p q : D.Q} (h : D.LineConn p q) (a : D.Alph) :
    D.LineConn (D.step p a) (D.step q a) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨I, hI, ha, hb⟩
    refine Relation.ReflTransGen.tail ih ⟨I.image (fun x => D.eval x [a]), hI.image_isLine [a], ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ ha
    · exact Finset.mem_image_of_mem _ hb

theorem LineConn.eval {D : DetAuto} {p q : D.Q} (h : D.LineConn p q) (w : List D.Alph) :
    D.LineConn (D.eval p w) (D.eval q w) := by
  induction w generalizing p q with
  | nil => exact h
  | cons a w ih => exact ih (h.step a)

/-- Minimality forces the line-connected component of `root` to be all of `D.Q`. -/
theorem IsMinimalFrob.lineConnected {D : DetAuto} {d : ℕ} (hmin : D.IsMinimalFrob d) :
    ∀ q : D.Q, D.LineConn D.root q := by
  classical
  let Comp := {q : D.Q // D.LineConn D.root q}
  -- First-return words to Comp from D.root
  let IsFR (w : List D.Alph) : Prop :=
    w ≠ [] ∧ D.LineConn D.root (D.eval D.root w) ∧
    ∀ k, 1 ≤ k → k < w.length → ¬ D.LineConn D.root (D.eval D.root (w.take k))
  -- Every first-return word has length ≤ Fintype.card D.Q!
  have hFR_len : ∀ w : List D.Alph, IsFR w → w.length ≤ Fintype.card D.Q := by
    intro w ⟨_, _, hno⟩
    by_contra hgt
    have hge : Fintype.card D.Q + 1 ≤ w.length := by omega
    let f : Fin (Fintype.card D.Q) → {q : D.Q // q ≠ D.root} := fun i =>
      ⟨D.eval D.root (w.take (i.1 + 1)), fun hEq => by
        have hconn : D.LineConn D.root (D.eval D.root (w.take (i.1 + 1))) := by
          rw [hEq]; exact LineConn.refl D D.root
        exact hno (i.1 + 1) (by omega) (by omega) hconn⟩
    have hlt_card : Fintype.card {q : D.Q // q ≠ D.root} < Fintype.card (Fin (Fintype.card D.Q)) := by
      have h1 : Fintype.card {q : D.Q // q ≠ D.root} + 1 = Fintype.card D.Q := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have : 1 ≤ Fintype.card D.Q := Fintype.card_pos_iff.mpr ⟨D.root⟩
        omega
      simp; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt f hlt_card with ⟨i, j, hij_ne, hfij⟩
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
    let mid := (w.drop (i.1 + 1)).take (j.1 - i.1)
    have hmid_ne : mid ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp [mid] at this
      have : j.1 - i.1 ≤ w.length - (i.1 + 1) := by omega
      omega
    have htake_j : w.take (j.1 + 1) = w.take (i.1 + 1) ++ mid := by
      have h1 : j.1 + 1 = (i.1 + 1) + (j.1 - i.1) := by omega
      rw [h1, List.take_add]
    have hloop : D.eval (f i).1 mid = (f i).1 := by
      have hval : (f i).1 = (f j).1 := congrArg Subtype.val hfij
      dsimp [f] at hval ⊢
      rw [← eval_append, ← htake_j]
      exact hval.symm
    rcases D.acyclic_off_root (f i).1 mid (f i).2 hmid_ne hloop with ⟨k, hk, hhit⟩
    have hmid_len : mid.length = j.1 - i.1 := by
      simp [mid]; omega
    have htake_hit : w.take (i.1 + 1 + (k + 1)) = w.take (i.1 + 1) ++ mid.take (k + 1) := by
      rw [List.take_add]
      congr 1
      dsimp [mid]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hhit_root : D.eval D.root (w.take (i.1 + 1 + (k + 1))) = D.root := by
      rw [htake_hit, eval_append]; exact hhit
    exact hno (i.1 + 1 + (k + 1)) (by omega) (by omega) (by rw [hhit_root]; exact LineConn.refl D D.root)
  -- The type of first-return words is finite (embeds into Σ k : Fin (|Q| + 1), Fin k → D.Alph) and nonempty!
  let FR := {w : List D.Alph // IsFR w}
  have hFR_fin : Finite FR := by
    let toFin : FR → (Fin (Fintype.card D.Q + 1) → Option D.Alph) := fun w i => w.1[i.1]?
    have hinj : Function.Injective toFin := by
      intro w₁ w₂ heq
      apply Subtype.ext
      apply List.ext_getElem?
      intro i
      by_cases hi : i < Fintype.card D.Q + 1
      · exact congrFun heq ⟨i, hi⟩
      · have h1 : w₁.1.length ≤ i := le_trans (hFR_len w₁.1 w₁.2) (by omega)
        have h2 : w₂.1.length ≤ i := le_trans (hFR_len w₂.1 w₂.2) (by omega)
        rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    exact Finite.of_injective toFin hinj
  let _ : Fintype FR := Fintype.ofFinite FR
  -- Nonempty: take any a : D.Alph, find a path from D.step D.root a back to D.root, take first prefix hitting Comp!
  have hFR_ne : Nonempty FR := by
    obtain ⟨a⟩ := D.instNonemptyAlph
    rcases D.strong_conn (D.step D.root a) D.root with ⟨u, hu⟩
    let w₀ := a :: u
    have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ w₀.length ∧ D.LineConn D.root (D.eval D.root (w₀.take k)) :=
      ⟨w₀.length, by simp [w₀], le_refl _, by
        rw [List.take_length]
        change D.LineConn D.root (List.foldl D.step (D.step D.root a) u)
        rw [hu]; exact LineConn.refl D D.root⟩
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨hk1, hkle, hkconn⟩
    have hulen : (w₀.take k).length = k := List.length_take_of_le hkle
    refine ⟨⟨w₀.take k, ?_, hkconn, ?_⟩⟩
    · intro h0; have := congrArg List.length h0; rw [hulen] at this; simp at this; omega
    · intro j hj1 hjk hjconn
      rw [hulen] at hjk
      have htake_j : (w₀.take k).take j = w₀.take j := List.take_take.trans (by rw [Nat.min_eq_left (by omega)])
      rw [htake_j] at hjconn
      exact Nat.find_min hex hjk ⟨hj1, by omega, hjconn⟩
  -- Factoring any word returning Comp to Comp into FR words!
  have hfactor_FR : ∀ (n : ℕ) (w : List D.Alph), w.length = n →
      D.LineConn D.root (D.eval D.root w) →
      ∃ ws : List FR, (ws.map Subtype.val).flatten = w := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlen hconn
      cases w with
      | nil => exact ⟨[], rfl⟩
      | cons a w' =>
        have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ (a :: w').length ∧ D.LineConn D.root (D.eval D.root ((a :: w').take k)) :=
          ⟨(a :: w').length, by simp, le_refl _, by rwa [List.take_length]⟩
        let k := Nat.find hex
        rcases Nat.find_spec hex with ⟨hk1, hkle, hkconn⟩
        let u := (a :: w').take k
        let v := (a :: w').drop k
        have hulen : u.length = k := List.length_take_of_le hkle
        have hu_FR : IsFR u := by
          refine ⟨?_, hkconn, ?_⟩
          · intro h0; have := congrArg List.length h0; rw [hulen] at this; simp at this; omega
          · intro j hj1 hjk hjconn
            rw [hulen] at hjk
            have htj : u.take j = (a :: w').take j := List.take_take.trans (by rw [Nat.min_eq_left (by omega)])
            rw [htj] at hjconn
            exact Nat.find_min hex hjk ⟨hj1, by omega, hjconn⟩
        have hv_conn : D.LineConn D.root (D.eval D.root v) := by
          have h1 : D.LineConn (D.eval D.root v) (D.eval (D.eval D.root u) v) :=
            hkconn.eval v
          rw [← eval_append, List.take_append_drop] at h1
          exact hconn.trans h1.symm
        have hv_lt : v.length < n := by simp [v, ← hlen]; omega
        rcases ih v.length hv_lt v rfl hv_conn with ⟨ws, hws⟩
        refine ⟨⟨u, hu_FR⟩ :: ws, ?_⟩
        simp only [List.map_cons, List.flatten_cons, hws, u, v, List.take_append_drop]
  -- Define component automaton D_c on Comp with alphabet FR!
  let stepC : Comp → FR → Comp := fun q a =>
    ⟨D.eval q.1 a.1, a.2.2.1.trans (q.2.eval a.1)⟩
  have hevalC : ∀ (q : Comp) (ws : List FR),
      (List.foldl stepC q ws).1 = D.eval q.1 (ws.map Subtype.val).flatten := by
    intro q ws
    induction ws generalizing q with
    | nil => rfl
    | cons a ws ih =>
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons, eval_append]
      exact ih (stepC q a)
  have hstrongC : ∀ p q : Comp, ∃ ws : List FR, List.foldl stepC p ws = q := by
    intro p q
    rcases D.strong_conn p.1 q.1 with ⟨w, hw⟩
    change D.eval p.1 w = q.1 at hw
    have hw_conn : D.LineConn D.root (D.eval D.root w) := by
      have h1 : D.LineConn (D.eval D.root w) (D.eval p.1 w) := p.2.eval w
      rw [hw] at h1
      exact q.2.trans h1.symm
    rcases hfactor_FR w.length w rfl hw_conn with ⟨ws, hws⟩
    exact ⟨ws, Subtype.ext (by rw [hevalC, hws, hw])⟩
  have hacycC : ∀ (q : Comp) (ws : List FR), q ≠ ⟨D.root, LineConn.refl D D.root⟩ → ws ≠ [] →
      List.foldl stepC q ws = q →
      ∃ k < ws.length, List.foldl stepC q (ws.take (k + 1)) = ⟨D.root, LineConn.refl D D.root⟩ := by
    intro q ws hq_ne hws_ne hloop
    let w := (ws.map Subtype.val).flatten
    have hw_ne : w ≠ [] := by
      cases ws with
      | nil => exact (hws_ne rfl).elim
      | cons a ws' =>
        simp only [w, List.map_cons, List.flatten_cons]
        intro h0; exact a.2.1 (List.append_eq_nil_iff.mp h0).1
    have hq_val_ne : q.1 ≠ D.root := fun h => hq_ne (Subtype.ext h)
    have hloop_D : D.eval q.1 w = q.1 := by rw [← hevalC, hloop]
    rcases D.acyclic_off_root q.1 w hq_val_ne hw_ne hloop_D with ⟨m, hm, hhit⟩
    change D.eval q.1 (w.take (m + 1)) = D.root at hhit
    -- Since D.root ∈ Comp, the hit at index m + 1 MUST occur at the end of one of the FR blocks!
    have hhit_block : ∀ (us : List FR) (r : Comp) (m : ℕ),
        m < (us.map Subtype.val).flatten.length →
        D.LineConn D.root (D.eval r.1 ((us.map Subtype.val).flatten.take (m + 1))) →
        ∃ k < us.length, ((us.take (k + 1)).map Subtype.val).flatten = (us.map Subtype.val).flatten.take (m + 1) := by
      intro us
      induction us with
      | nil => intro _ _ hm; simp at hm
      | cons a us ih =>
        intro r m hm hconn
        simp only [List.map_cons, List.flatten_cons] at hm hconn ⊢
        by_cases hlt : m + 1 < a.1.length
        · exfalso
          rw [List.take_append_of_le_length (le_of_lt hlt)] at hconn
          have h1 : D.LineConn (D.eval D.root (a.1.take (m + 1))) (D.eval r.1 (a.1.take (m + 1))) :=
            r.2.eval _
          exact a.2.2.2 (m + 1) (by omega) hlt (hconn.trans h1.symm)
        · by_cases heq : m + 1 = a.1.length
          · refine ⟨0, by simp, ?_⟩
            simp [heq]
          · have hgt : a.1.length < m + 1 := by omega
            have htake : (a.1 ++ (us.map Subtype.val).flatten).take (m + 1) =
                a.1 ++ (us.map Subtype.val).flatten.take (m + 1 - a.1.length) := by
              rw [List.take_append, List.take_of_length_le (le_of_lt hgt)]
            rw [htake, eval_append] at hconn
            have hm' : m - a.1.length < (us.map Subtype.val).flatten.length := by
              rw [List.length_append] at hm; omega
            have hsub : m + 1 - a.1.length = (m - a.1.length) + 1 := by omega
            rw [hsub] at hconn
            rcases ih (stepC r a) (m - a.1.length) hm' hconn with ⟨k, hk, hflat⟩
            refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
            simp only [List.take_succ_cons, List.map_cons, List.flatten_cons, htake, hsub, hflat]
    have hhit_conn : D.LineConn D.root (D.eval q.1 ((ws.map Subtype.val).flatten.take (m + 1))) := by
      change D.LineConn D.root (D.eval q.1 (w.take (m + 1)))
      rw [hhit]; exact LineConn.refl D D.root
    rcases hhit_block ws q m hm hhit_conn with ⟨k, hk, hflat⟩
    refine ⟨k, hk, Subtype.ext ?_⟩
    rw [hevalC, hflat]; exact hhit
  let D_c : DetAuto :=
    ⟨Comp, FR, inferInstance, inferInstance, inferInstance, hFR_ne, inferInstance,
     stepC, ⟨D.root, LineConn.refl D D.root⟩, hstrongC, hacycC⟩
  -- Take a line I₀ of D containing D.root (so I₀ ⊆ Comp)!
  rcases D.exists_line_mem D.root with ⟨I₀, hI₀, hroot_I₀⟩
  have hI₀_sub : ∀ p ∈ I₀, D.LineConn D.root p := fun p hp =>
    Relation.ReflTransGen.single ⟨I₀, hI₀, hroot_I₀, hp⟩
  let I₀_c : Finset Comp := Finset.univ.filter (fun p : Comp => p.1 ∈ I₀)
  have hI₀_c_card : I₀_c.card = d := by
    have himg : I₀_c.image Subtype.val = I₀ := by
      ext p
      simp only [I₀_c, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact hq
      · intro hp; exact ⟨⟨p, hI₀_sub p hp⟩, hp, rfl⟩
    rw [← hmin.1.1, ← hI₀.2, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  -- Projection eI₀ of I₀ maps D.root into I₀ ⊆ Comp, so it factors over FR!
  rcases hI₀.exists_proj with ⟨eI₀, heI₀_img, heI₀_fix⟩
  have heI₀_conn : D.LineConn D.root (D.eval D.root eI₀) :=
    hI₀_sub _ (heI₀_img ▸ Finset.mem_image.mpr ⟨D.root, Finset.mem_univ _, rfl⟩)
  rcases hfactor_FR eI₀.length eI₀ rfl heI₀_conn with ⟨ws_proj, hws_proj⟩
  have hD_c_img_proj : D_c.img ws_proj = I₀_c := by
    ext q
    simp only [DetAuto.img, I₀_c, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      have hval : (D_c.eval p ws_proj).1 = D.eval p.1 eI₀ := by rw [← hws_proj]; exact hevalC p ws_proj
      rw [hval, ← heI₀_img]
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩
    · intro hq
      refine ⟨q, Subtype.ext ?_⟩
      change (List.foldl stepC q ws_proj).1 = q.1
      rw [hevalC, hws_proj, heI₀_fix q.1 hq]
  have hD_c_minRank : D_c.minRank = d := by
    apply le_antisymm
    · rw [← hI₀_c_card, ← hD_c_img_proj]; exact D_c.minRank_le ws_proj
    · rcases D_c.exists_minWord with ⟨ws, hws⟩
      rw [← hws]
      have hinj : Set.InjOn (fun p : Comp => D_c.eval p ws) (I₀_c : Set Comp) := by
        intro p hp q hq hEq
        have h1 : D.eval p.1 (ws.map Subtype.val).flatten = D.eval q.1 (ws.map Subtype.val).flatten := by
          rw [← hevalC p ws, ← hevalC q ws]; exact congrArg Subtype.val hEq
        exact Subtype.ext (hI₀.injOn _ (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 h1)
      calc d = I₀_c.card := hI₀_c_card.symm
        _ = (I₀_c.image (fun p => D_c.eval p ws)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (D_c.img ws).card := Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
            exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
  have hI₀_c_line : D_c.IsLine I₀_c := ⟨⟨ws_proj, hD_c_img_proj⟩, hI₀_c_card.trans hD_c_minRank.symm⟩
  let ψ : I₀ ≃ I₀_c :=
    { toFun := fun p => ⟨⟨p.1, hI₀_sub p.1 p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
      invFun := fun q => ⟨q.1.1, (Finset.mem_filter.mp q.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hiso : IsPermIso {σ : Equiv.Perm I₀ | D.IsGroupPerm I₀ σ}
      {σ : Equiv.Perm I₀_c | D_c.IsGroupPerm I₀_c σ} := by
    refine ⟨ψ, fun σ => ?_⟩
    constructor
    · rintro ⟨w, hw⟩
      have hw_conn : D.LineConn D.root (D.eval D.root w) := by
        have h1 : D.eval D.root w = (σ ⟨D.root, hroot_I₀⟩).1 := hw ⟨D.root, hroot_I₀⟩
        rw [h1]; exact hI₀_sub _ (σ ⟨D.root, hroot_I₀⟩).2
      rcases hfactor_FR w.length w rfl hw_conn with ⟨ws, hws⟩
      refine ⟨ws, fun q => Subtype.ext ?_⟩
      change (List.foldl stepC q.1 ws).1 = _
      have hq : D.eval q.1.1 w = (σ (ψ.symm q)).1 := hw (ψ.symm q)
      rw [hevalC, hws, hq]
      rfl
    · rintro ⟨ws, hws⟩
      refine ⟨(ws.map Subtype.val).flatten, fun p => ?_⟩
      have h1 := congrArg Subtype.val (hws (ψ p))
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
      change (List.foldl stepC (ψ p).1 ws).1 = (σ p).1 at h1
      rw [hevalC] at h1
      exact h1
  have hD_c_frob : D_c.HasFrobAction d :=
    ⟨hD_c_minRank, I₀_c, hI₀_c_line, isFrobeniusAction_of_isPermIso hiso (hmin.1.all_lines hI₀)⟩
  have hcard_le : Fintype.card D.Q ≤ Fintype.card Comp := hmin.2 D_c hD_c_frob
  intro q
  by_contra hnot
  have hlt : Fintype.card Comp < Fintype.card D.Q := by
    have := Fintype.card_subtype_lt (p := fun x => D.LineConn D.root x) hnot
    exact this
  omega

/-! ### Section 6.1: Cyclic coordinates of exact length `k = d` for every letter -/

/-- Frobenius kernel counting: a Frobenius subgroup `G` on a finite set `I` of size `d` has
exact `d - 1` fixed-point-free elements. -/
theorem frobenius_fpf_card {β : Type*} [Fintype β] [DecidableEq β]
    (G : Subgroup (Equiv.Perm β)) [Fintype G]
    (hfrob : IsFrobeniusAction (G : Set (Equiv.Perm β))) :
    (Finset.univ.filter (fun g : G => ∀ x : β, g.1 x ≠ x)).card = Fintype.card β - 1 := by
  classical
  rcases hfrob with ⟨htrans, ⟨x₀, g₀, hg₀, _, _⟩, htwo⟩
  -- For each x : β, let S_x = {g : G | g.1 ≠ 1 ∧ g.1 x = x}
  let S : β → Finset G := fun x => Finset.univ.filter (fun g : G => g.1 ≠ 1 ∧ g.1 x = x)
  have hS_same_card : ∀ x : β, (S x).card = (S x₀).card := by
    intro x
    rcases htrans x₀ x with ⟨t, ht, htx⟩
    let conj : G ≃ G :=
      { toFun := fun g => ⟨t * g.1 * t⁻¹, G.mul_mem (G.mul_mem ht g.2) (G.inv_mem ht)⟩
        invFun := fun g => ⟨t⁻¹ * g.1 * t, G.mul_mem (G.mul_mem (G.inv_mem ht) g.2) ht⟩
        left_inv := fun g => by apply Subtype.ext; simp [mul_assoc]
        right_inv := fun g => by apply Subtype.ext; simp [mul_assoc] }
    have himg : (S x₀).image conj = S x := by
      ext g
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, ⟨hne, hfix⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro h1; apply hne
          change t * h.1 * t⁻¹ = 1 at h1
          have h2 : t⁻¹ * (t * h.1 * t⁻¹) * t = t⁻¹ * 1 * t := by rw [h1]
          simpa [mul_assoc] using h2
        · change (t * h.1 * t⁻¹) x = x
          rw [← htx]
          simp [Equiv.Perm.mul_apply, hfix]
      · rintro ⟨hne, hfix⟩
        refine ⟨conj.symm g, ⟨?_, ?_⟩, conj.apply_symm_apply g⟩
        · intro h1; apply hne
          change t⁻¹ * g.1 * t = 1 at h1
          have h2 : t * (t⁻¹ * g.1 * t) * t⁻¹ = t * 1 * t⁻¹ := by rw [h1]
          simpa [mul_assoc] using h2
        · change (t⁻¹ * g.1 * t) x₀ = x₀
          simp only [Equiv.Perm.mul_apply, htx, hfix]
          rw [← htx]
          show (t⁻¹ * t) x₀ = x₀
          simp
    rw [← himg, Finset.card_image_of_injective _ conj.injective]
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset β) S := by
    intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgx hgy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hgx hgy
    exact hxy (htwo g.1 g.2 hgx.1 x y hgx.2 hgy.2)
  -- Orbit-stabilizer: |G| = |β| * (|S x₀| + 1)
  have hG_card : Fintype.card G = Fintype.card β * ((S x₀).card + 1) := by
    -- Partition G by image of x₀: each fiber {g : G | g.1 x₀ = y} has size |S x₀| + 1!
    have hfib : ∀ y : β, (Finset.univ.filter (fun g : G => g.1 x₀ = y)).card = (S x₀).card + 1 := by
      intro y
      rcases htrans x₀ y with ⟨t, ht, hty⟩
      let stab := Finset.univ.filter (fun g : G => g.1 x₀ = x₀)
      have hstab_eq : stab = insert (1 : G) (S x₀) := by
        ext g
        simp only [stab, S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : g = 1
        · subst h1; simp
        · have hne : g.1 ≠ 1 := fun h => h1 (Subtype.ext h)
          simp [h1, hne]
      have h1_not : (1 : G) ∉ S x₀ := by simp [S]
      have hstab_card : stab.card = (S x₀).card + 1 := by
        rw [hstab_eq, Finset.card_insert_of_notMem h1_not]
      let shift : G ≃ G :=
        { toFun := fun g => ⟨t * g.1, G.mul_mem ht g.2⟩
          invFun := fun g => ⟨t⁻¹ * g.1, G.mul_mem (G.inv_mem ht) g.2⟩
          left_inv := fun g => by apply Subtype.ext; simp
          right_inv := fun g => by apply Subtype.ext; simp }
      have himg : stab.image shift = Finset.univ.filter (fun g : G => g.1 x₀ = y) := by
        ext g
        simp only [stab, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, hfix, rfl⟩
          change (t * h.1) x₀ = y
          simp [Equiv.Perm.mul_apply, hfix, hty]
        · intro hg
          refine ⟨shift.symm g, ?_, shift.apply_symm_apply g⟩
          change (t⁻¹ * g.1) x₀ = x₀
          simp [Equiv.Perm.mul_apply, hg, ← hty]
      rw [← himg, Finset.card_image_of_injective _ shift.injective, hstab_card]
    have hsum : (Finset.univ : Finset G).card =
        ∑ y : β, (Finset.univ.filter (fun g : G => g.1 x₀ = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext g; simp
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro g h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [Finset.card_univ] at hsum
    simp_rw [hfib] at hsum
    simpa [Finset.sum_const] using hsum
  -- Partition G into {1}, ⋃_x S x, and FPF!
  let FPF := Finset.univ.filter (fun g : G => ∀ x : β, g.1 x ≠ x)
  let NonIdFix := Finset.univ.biUnion S
  have hNonIdFix_card : NonIdFix.card = Fintype.card β * (S x₀).card := by
    rw [Finset.card_biUnion hS_disj]
    simp_rw [hS_same_card]
    simp
  have hpart : FPF.card + (1 + NonIdFix.card) = Fintype.card G := by
    have hunion : FPF ∪ insert (1 : G) NonIdFix = Finset.univ := by
      ext g
      simp only [FPF, NonIdFix, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S]
      by_cases h1 : g = 1
      · right; left; exact h1
      · by_cases hfix : ∃ x : β, g.1 x = x
        · rcases hfix with ⟨x, hx⟩
          right; right; exact ⟨x, fun h => h1 (Subtype.ext h), hx⟩
        · push Not at hfix; left; exact hfix
    have hdisj : Disjoint FPF (insert (1 : G) NonIdFix) := by
      rw [Finset.disjoint_left]
      intro g hgF hgR
      simp only [FPF, Finset.mem_filter, Finset.mem_univ, true_and] at hgF
      simp only [Finset.mem_insert, NonIdFix, Finset.mem_biUnion, Finset.mem_univ, true_and, S,
        Finset.mem_filter] at hgR
      rcases hgR with rfl | ⟨x, _, hx⟩
      · exact hgF x₀ rfl
      · exact hgF x hx
    have h1_not : (1 : G) ∉ NonIdFix := by
      simp [NonIdFix, S]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Finset.card_insert_of_notMem h1_not] at hcard
    omega
  have hβ_pos : 1 ≤ Fintype.card β := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hmul : Fintype.card β * ((S x₀).card + 1) = Fintype.card β * (S x₀).card + Fintype.card β := by ring
  have hcomb : FPF.card + (1 + NonIdFix.card) = NonIdFix.card + Fintype.card β := by
    rw [hpart, hG_card, hmul, ← hNonIdFix_card]
  change FPF.card = Fintype.card β - 1
  omega

/-- Every letter `a` in a minimal Frobenius `DetAuto` has a unique cycle of exact length `d`
containing `D.root`, and every state enters this cycle within `|Q|` steps. -/
theorem letter_cycle_len_eq_d {D : DetAuto} {d : ℕ} (hmin : D.IsMinimalFrob d) (hd : 4 ≤ d)
    (a : D.Alph) :
    ∃ (k : ℕ), k = d ∧
      D.eval D.root (List.replicate k a) = D.root ∧
      (∀ i j, i < k → j < k →
        D.eval D.root (List.replicate i a) = D.eval D.root (List.replicate j a) → i = j) ∧
      (∀ q : D.Q, ∃ t < k, D.eval q (List.replicate (Fintype.card D.Q) a) =
        D.eval D.root (List.replicate t a)) := by
  classical
  have hsep : D.IsSeparated := hmin.separated
  have hconn : ∀ q : D.Q, D.LineConn D.root q := hmin.lineConnected
  -- First, find the exact cycle length k of D.root under a!
  have hex_ret : ∃ k : ℕ, 1 ≤ k ∧ D.eval D.root (List.replicate k a) = D.root := by
    let seq : ℕ → D.Q := fun n => D.eval D.root (List.replicate n a)
    rcases Finite.exists_ne_map_eq_of_infinite seq with ⟨i, j, hij_ne, hseq⟩
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hseq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
    by_cases hi0 : seq i = D.root
    · refine ⟨j - i, by omega, ?_⟩
      have h1 : seq j = D.eval (seq i) (List.replicate (j - i) a) := by
        dsimp [seq]; rw [← eval_append, ← List.replicate_add, Nat.add_sub_of_le (le_of_lt hij)]
      rw [← hseq, hi0] at h1; exact h1.symm
    · have hloop : D.eval (seq i) (List.replicate (j - i) a) = seq i := by
        dsimp [seq] at hseq ⊢
        rw [← eval_append, ← List.replicate_add, Nat.add_sub_of_le (le_of_lt hij)]
        exact hseq.symm
      have hne : List.replicate (j - i) a ≠ [] := by intro h0; simp at h0; omega
      rcases D.acyclic_off_root (seq i) (List.replicate (j - i) a) hi0 hne hloop with ⟨r, hr, hhit⟩
      have htake : (List.replicate (j - i) a).take (r + 1) = List.replicate (r + 1) a := by
        rw [List.length_replicate] at hr
        simp [List.take_replicate, Nat.min_eq_left (by omega : r + 1 ≤ j - i)]
      rw [htake] at hhit
      refine ⟨i + (r + 1), by omega, ?_⟩
      rw [List.replicate_add, eval_append]; exact hhit
  let k := Nat.find hex_ret
  rcases Nat.find_spec hex_ret with ⟨hk_pos, hk_ret⟩
  have hk_min : ∀ m, 1 ≤ m → m < k → D.eval D.root (List.replicate m a) ≠ D.root :=
    fun m hm1 hmk hEq => Nat.find_min hex_ret hmk ⟨hm1, hEq⟩
  have hcyc_mod : ∀ n : ℕ, D.eval D.root (List.replicate n a) = D.eval D.root (List.replicate (n % k) a) := by
    intro n
    have hmul : ∀ q : ℕ, D.eval D.root (List.replicate (q * k) a) = D.root := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, List.replicate_add, eval_append, ih, hk_ret]
    have hdiv : n = (n / k) * k + n % k := by have := Nat.div_add_mod n k; rw [Nat.mul_comm] at this; exact this.symm
    conv_lhs => rw [hdiv, List.replicate_add, eval_append, hmul (n / k)]
  have hcyc_inj : ∀ i j, i < k → j < k →
      D.eval D.root (List.replicate i a) = D.eval D.root (List.replicate j a) → i = j := by
    intro i j hi hj hEq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    -- Apply a^(k - j) to both sides: D.root = eval D.root (replicate (i + (k - j)) a)!
    have h1 := congrArg (fun q => D.eval q (List.replicate (k - j) a)) hEq
    rw [← eval_append, ← eval_append, ← List.replicate_add, ← List.replicate_add,
        Nat.add_sub_of_le (le_of_lt hj), hk_ret] at h1
    exact hk_min (i + (k - j)) (by omega) (by omega) h1
  -- Every state q enters the cycle within |Q| steps!
  have hreach_cyc : ∀ q : D.Q, ∃ t < k, D.eval q (List.replicate (Fintype.card D.Q) a) =
      D.eval D.root (List.replicate t a) := by
    intro q
    let seq : Fin (Fintype.card D.Q + 1) → D.Q := fun i => D.eval q (List.replicate i.1 a)
    rcases Fintype.exists_ne_map_eq_of_card_lt seq (by simp) with ⟨i, j, hij_ne, hseq⟩
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hseq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
    -- The loop from seq i hits D.root at some step r < j - i, so seq (i + r + 1) = D.root with i + r + 1 ≤ j ≤ |Q|!
    have hex_hit : ∃ m ≤ Fintype.card D.Q, D.eval q (List.replicate m a) = D.root := by
      by_cases hi0 : seq i = D.root
      · exact ⟨i.1, by omega, hi0⟩
      · have hloop : D.eval (seq i) (List.replicate (j.1 - i.1) a) = seq i := by
          dsimp [seq] at hseq ⊢
          rw [← eval_append, ← List.replicate_add, Nat.add_sub_of_le (le_of_lt hij)]
          exact hseq.symm
        have hne : List.replicate (j.1 - i.1) a ≠ [] := by intro h0; simp at h0; omega
        rcases D.acyclic_off_root (seq i) (List.replicate (j.1 - i.1) a) hi0 hne hloop with ⟨r, hr, hhit⟩
        have htake : (List.replicate (j.1 - i.1) a).take (r + 1) = List.replicate (r + 1) a := by
          rw [List.length_replicate] at hr
          simp [List.take_replicate, Nat.min_eq_left (by omega : r + 1 ≤ j.1 - i.1)]
        rw [htake] at hhit
        refine ⟨i.1 + (r + 1), by simp at hr; omega, ?_⟩
        rw [List.replicate_add, eval_append]; exact hhit
    rcases hex_hit with ⟨m, hm_le, hm_root⟩
    refine ⟨(Fintype.card D.Q - m) % k, Nat.mod_lt _ hk_pos, ?_⟩
    have hsplit : Fintype.card D.Q = m + (Fintype.card D.Q - m) := by omega
    conv_lhs => rw [hsplit, List.replicate_add, eval_append, hm_root]
    exact hcyc_mod _
  -- Now prove k = d following Section 6.1!
  have : NeZero k := ⟨Nat.ne_of_gt hk_pos⟩
  let pos : ZMod k → D.Q := fun t => D.eval D.root (List.replicate t.val a)
  have hpos_inj : Function.Injective pos := by
    intro t₁ t₂ hEq
    have hval := hcyc_inj t₁.val t₂.val t₁.val_lt t₂.val_lt hEq
    exact (ZMod.val_injective k) hval
  have hpos_step : ∀ t : ZMod k, D.step (pos t) a = pos (t + 1) := by
    intro t
    change D.eval (D.eval D.root (List.replicate t.val a)) [a] = D.eval D.root (List.replicate (t + 1).val a)
    rw [← eval_append, ← List.replicate_succ', hcyc_mod]
    congr 2
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have hpos_rep : ∀ (t : ZMod k) (n : ℕ), D.eval (pos t) (List.replicate n a) = pos (t + (n : ZMod k)) := by
    intro t n
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, eval_cons, hpos_step, ih]
      push_cast; ring_nf
  -- General torsion lemma for ANY line I lying on the a-cycle!
  have hline_torsion : ∀ (I : Finset D.Q), D.IsLine I → (∀ x ∈ I, ∃ t : ZMod k, pos t = x) →
      d ∣ k ∧ ∀ t₁ t₂ : ZMod k, pos t₁ ∈ I → pos t₂ ∈ I → d • (t₂ - t₁) = 0 := by
    intro I hI_line hI_on_cyc
    have hI_card : I.card = d := hI_line.2.trans hmin.1.1
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    let o : I := ⟨hI_ne.choose, hI_ne.choose_spec⟩
    rcases hI_on_cyc o.1 o.2 with ⟨t₀, ht₀⟩
    -- For each x : I, unique relative offset i_x : ZMod k with pos (t₀ + i_x) = x.1
    have hex_off : ∀ x : I, ∃ i : ZMod k, pos (t₀ + i) = x.1 := fun x => by
      rcases hI_on_cyc x.1 x.2 with ⟨t, ht⟩
      exact ⟨t - t₀, by simpa [add_sub_cancel] using ht⟩
    choose off hoff using hex_off
    have hoff_o : off o = 0 := by
      apply add_left_cancel (a := t₀)
      apply hpos_inj
      rw [hoff o, add_zero, ht₀]
    have hoff_inj : Function.Injective off := fun x y h =>
      Subtype.ext (by rw [← hoff x, ← hoff y, h])
    -- For ANY min-rank word w and projection eI onto I, construct the permutations h_t ∈ lineSubgroup D I
    rcases hI_line.exists_proj with ⟨eI, heI_img, heI_fix⟩
    have hIfrob := hmin.1.all_lines hI_line
    let G := D.lineSubgroup I
    let _ : Fintype G := Fintype.ofFinite G
    let FPF_set : Finset G := Finset.univ.filter (fun g : G => ∀ x : I, g.1 x ≠ x)
    have hFPF_card : FPF_set.card = d - 1 := by
      have := frobenius_fpf_card G hIfrob
      simpa [FPF_set, Fintype.card_coe, hI_card] using this
    -- For any min-rank word w, define h_t(w) ∈ G induced by a^{t.val} ++ w ++ eI
    have hmake_ht : ∀ (w : List D.Alph), D.IsMinWord w → ∀ t : ZMod k,
        ∃ h : G, ∀ x : I, (h.1 x).1 = D.eval (pos (t₀ + t + off x)) (w ++ eI) := by
      intro w hw t
      let word := List.replicate t.val a ++ w ++ eI
      have himg : I.image (fun p => D.eval p word) = I := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
          rw [← heI_img]
          simp only [word, eval_append]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · rw [(hI_line.image_isLine word).2, hI_line.2]
      let f : I → I := fun x => ⟨D.eval x.1 word, (congrArg (D.eval x.1 word ∈ ·) himg).mp (Finset.mem_image_of_mem _ x.2)⟩
      have hf_bi : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨fun x y h => Subtype.ext (hI_line.injOn word x.2 y.2 (congrArg Subtype.val h)), rfl⟩
      let σ : Equiv.Perm I := Equiv.ofBijective f hf_bi
      refine ⟨⟨σ, ⟨word, fun _ => rfl⟩⟩, fun x => ?_⟩
      change D.eval x.1 (List.replicate t.val a ++ w ++ eI) = _
      rw [eval_append, eval_append, ← hoff x, hpos_rep, ZMod.natCast_zmod_val, ← eval_append]
      congr 2; ring
    -- Key uniqueness: for EVERY x : I, there is a UNIQUE g_x ∈ {1} ∪ FPF_set sending o ↦ x,
    -- and for EVERY min-rank word w and EVERY t : ZMod k, (h_t w)⁻¹ * (h_{t + off x} w) = g_x!
    have hg_exist_uniq : ∀ (w : List D.Alph) (hw : D.IsMinWord w) (t : ZMod k)
        (h : ZMod k → G) (hh : ∀ u x, ((h u).1 x).1 = D.eval (pos (t₀ + u + off x)) (w ++ eI)),
        ∀ x : I, ((h t)⁻¹ * h (t + off x)).1 o = x ∧
          (x ≠ o → ((h t)⁻¹ * h (t + off x)) ∈ FPF_set) := by
      intro w hw t h hh x
      have hact : ∀ u y : I, (((h t)⁻¹ * h (t + off u)).1 y).1 =
          (((h t)⁻¹ * h (t + off y)).1 u).1 := by
        intro u y
        have h1 : ((h (t + off u)).1 y).1 = ((h (t + off y)).1 u).1 := by
          rw [hh (t + off u) y, hh (t + off y) u]
          congr 2; ring
        have h2 : (h (t + off u)).1 y = (h (t + off y)).1 u := Subtype.ext h1
        change ((h t).1⁻¹ ((h (t + off u)).1 y)).1 = ((h t).1⁻¹ ((h (t + off y)).1 u)).1
        rw [h2]
      have hgo : ((h t)⁻¹ * h (t + off x)).1 o = x := by
        apply (h t).1.injective
        apply Subtype.ext
        change (((h t * ((h t)⁻¹ * h (t + off x))).1) o).1 = ((h t).1 x).1
        rw [mul_inv_cancel_left, hh (t + off x) o, hh t x, hoff_o, add_zero, add_assoc]
      refine ⟨hgo, fun hx_ne => ?_⟩
      simp only [FPF_set, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      have h1 : (((h t)⁻¹ * h (t + off y)).1 x).1 = y.1 := by
        rw [← hact x y, hy]
      have h2 : ((h t)⁻¹ * h (t + off y)).1 x = ((h t)⁻¹ * h (t + off y)).1 o := by
        apply Subtype.ext
        rw [h1]
        have hgy : ((h t)⁻¹ * h (t + off y)).1 o = y := by
          apply (h t).1.injective; apply Subtype.ext
          change (((h t * ((h t)⁻¹ * h (t + off y))).1) o).1 = ((h t).1 y).1
          rw [mul_inv_cancel_left, hh (t + off y) o, hh t y, hoff_o, add_zero, add_assoc]
        rw [hgy]
      exact hx_ne (((h t)⁻¹ * h (t + off y)).1.injective h2)
    -- Since |FPF_set| = d - 1 and |{x : I | x ≠ o}| = d - 1, g_x is uniquely determined by x alone!
    have hg_uniq_of_fpf : ∀ g₁ g₂ : G,
        (g₁ = 1 ∨ g₁ ∈ FPF_set) → (g₂ = 1 ∨ g₂ ∈ FPF_set) →
        g₁.1 o = g₂.1 o → g₁ = g₂ := by
      rcases D.exists_minWord with ⟨w₀, hw₀⟩
      choose h₀ hh₀ using hmake_ht w₀ hw₀
      let gRef : I → G := fun x => (h₀ 0)⁻¹ * h₀ (off x)
      have hgRef_o : ∀ x : I, (gRef x).1 o = x := fun x => by
        simpa [gRef] using (hg_exist_uniq w₀ hw₀ 0 h₀ hh₀ x).1
      have hgRef_fpf : ∀ x : I, x ≠ o → gRef x ∈ FPF_set := fun x hx => by
        simpa [gRef] using (hg_exist_uniq w₀ hw₀ 0 h₀ hh₀ x).2 hx
      have hFPF_eq : (Finset.univ.erase o).image gRef = FPF_set := by
        apply Finset.eq_of_subset_of_card_le
        · intro g hg
          rcases Finset.mem_image.mp hg with ⟨x, hx, rfl⟩
          exact hgRef_fpf x (Finset.mem_erase.mp hx).1
        · rw [Finset.card_image_of_injOn (fun x _ y _ h => by
              have := congrArg (fun g : G => g.1 o) h
              rwa [hgRef_o, hgRef_o] at this),
            Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_coe, hI_card, hFPF_card]
      intro g₁ g₂ hg₁ hg₂ ho_eq
      have hmem_ref : ∀ g : G, (g = 1 ∨ g ∈ FPF_set) → g = gRef (g.1 o) := by
        intro g hg
        rcases hg with rfl | hgF
        · have h1 : gRef o = 1 := by simp [gRef, hoff_o]
          simp [h1]
        · rw [← hFPF_eq] at hgF
          rcases Finset.mem_image.mp hgF with ⟨x, _, rfl⟩
          rw [hgRef_o]
      rw [hmem_ref g₁ hg₁, hmem_ref g₂ hg₂, ho_eq]
    -- Pick canonical gRef : I → G; prove h_{t + off x} = h_t * gRef x for ALL min-rank w and ALL t!
    rcases D.exists_minWord with ⟨w₀, hw₀⟩
    choose h₀ hh₀ using hmake_ht w₀ hw₀
    let gRef : I → G := fun x => (h₀ 0)⁻¹ * h₀ (off x)
    have hgRef_o : ∀ x : I, (gRef x).1 o = x := fun x => by
      simpa [gRef] using (hg_exist_uniq w₀ hw₀ 0 h₀ hh₀ x).1
    have hgRef_mem : ∀ x : I, gRef x = 1 ∨ gRef x ∈ FPF_set := fun x => by
      by_cases hx : x = o
      · left; subst hx; simp [gRef, hoff_o]
      · right; simpa [gRef] using (hg_exist_uniq w₀ hw₀ 0 h₀ hh₀ x).2 hx
    have hh_shift : ∀ (w : List D.Alph) (hw : D.IsMinWord w)
        (h : ZMod k → G) (hh : ∀ u x, ((h u).1 x).1 = D.eval (pos (t₀ + u + off x)) (w ++ eI))
        (t : ZMod k) (x : I),
        h (t + off x) = h t * gRef x := by
      intro w hw h hh t x
      have hgx_o := (hg_exist_uniq w hw t h hh x).1
      have hgx_mem : (h t)⁻¹ * h (t + off x) = 1 ∨ (h t)⁻¹ * h (t + off x) ∈ FPF_set := by
        by_cases hx : x = o
        · left; subst hx; simp [hoff_o]
        · right; exact (hg_exist_uniq w hw t h hh x).2 hx
      have heq := hg_uniq_of_fpf ((h t)⁻¹ * h (t + off x)) (gRef x) hgx_mem (hgRef_mem x)
        (hgx_o.trans (hgRef_o x).symm)
      calc h (t + off x) = h t * ((h t)⁻¹ * h (t + off x)) := (mul_inv_cancel_left _ _).symm
        _ = h t * gRef x := by rw [heq]
    -- Subgroup U = AddSubgroup.closure (Set.range off) ≤ ZMod k; homomorphism Φ : U →* G!
    let U : AddSubgroup (ZMod k) := AddSubgroup.closure (Set.range off)
    have hshift_h₀ : ∀ u ∈ U, ∀ t : ZMod k, h₀ (t + u) = h₀ t * ((h₀ 0)⁻¹ * h₀ u) := by
      intro u hu
      refine AddSubgroup.closure_induction
        (p := fun u _ => ∀ t : ZMod k, h₀ (t + u) = h₀ t * ((h₀ 0)⁻¹ * h₀ u))
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, rfl⟩ t
        exact hh_shift w₀ hw₀ h₀ hh₀ t x
      · intro t; simp
      · intro u₁ u₂ _ _ ih₁ ih₂ t
        have h1 : h₀ (t + (u₁ + u₂)) = h₀ ((t + u₁) + u₂) := by rw [add_assoc]
        have h2 : h₀ (u₁ + u₂) = h₀ u₁ * ((h₀ 0)⁻¹ * h₀ u₂) := ih₂ u₁
        rw [h1, ih₂ (t + u₁), ih₁ t, h2]; simp [mul_assoc]
      · intro u _ ih t
        have h1 : h₀ t = h₀ ((t + (-u)) + u) := by ring_nf
        rw [ih (t + (-u))] at h1
        have h2 : h₀ (t + (-u)) = h₀ t * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := by
          calc h₀ (t + (-u)) = h₀ (t + (-u)) * ((h₀ 0)⁻¹ * h₀ u) * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := (mul_inv_cancel_right _ _).symm
            _ = h₀ t * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := by rw [← h1]
        have h3 : h₀ (-u) = h₀ 0 * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := by
          have hz : h₀ 0 = h₀ ((-u) + u) := by ring_nf
          rw [ih (-u)] at hz
          calc h₀ (-u) = h₀ (-u) * ((h₀ 0)⁻¹ * h₀ u) * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := (mul_inv_cancel_right _ _).symm
            _ = h₀ 0 * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := by rw [← hz]
        rw [h2, h3]; simp
    have hshift_all : ∀ (w : List D.Alph) (hw : D.IsMinWord w)
        (h : ZMod k → G) (hh : ∀ u x, ((h u).1 x).1 = D.eval (pos (t₀ + u + off x)) (w ++ eI))
        (u : ZMod k), u ∈ U → ∀ t : ZMod k, h (t + u) = h t * ((h₀ 0)⁻¹ * h₀ u) := by
      intro w hw h hh u hu
      refine AddSubgroup.closure_induction
        (p := fun u _ => ∀ t : ZMod k, h (t + u) = h t * ((h₀ 0)⁻¹ * h₀ u))
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, rfl⟩ t
        exact hh_shift w hw h hh t x
      · intro t; simp
      · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂ t
        have h1 : h (t + (u₁ + u₂)) = h ((t + u₁) + u₂) := by rw [add_assoc]
        have h2 : h₀ (u₁ + u₂) = h₀ u₁ * ((h₀ 0)⁻¹ * h₀ u₂) := hshift_h₀ u₂ hu₂ u₁
        rw [h1, ih₂ (t + u₁), ih₁ t, h2]; simp [mul_assoc]
      · intro u hu ih t
        have h1 : h t = h ((t + (-u)) + u) := by ring_nf
        rw [ih (t + (-u))] at h1
        have h2 : h (t + (-u)) = h t * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := by
          calc h (t + (-u)) = h (t + (-u)) * ((h₀ 0)⁻¹ * h₀ u) * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := (mul_inv_cancel_right _ _).symm
            _ = h t * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := by rw [← h1]
        have h3 : h₀ (-u) = h₀ 0 * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := by
          have hz : h₀ 0 = h₀ ((-u) + u) := by ring_nf
          rw [hshift_h₀ u hu (-u)] at hz
          calc h₀ (-u) = h₀ (-u) * ((h₀ 0)⁻¹ * h₀ u) * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := (mul_inv_cancel_right _ _).symm
            _ = h₀ 0 * ((h₀ 0)⁻¹ * h₀ u)⁻¹ := by rw [← hz]
        rw [h2, h3]; simp
    -- Define Φ : U → G; prove Φ is a homomorphism whose image N is abelian, transitive, hence regular of order d!
    let Φ : U → G := fun u => (h₀ 0)⁻¹ * h₀ u.1
    have hΦ_zero : Φ 0 = 1 := by simp [Φ]
    have hΦ_add : ∀ u v : U, Φ (u + v) = Φ u * Φ v := by
      intro u v
      simp only [Φ, AddSubgroup.coe_add]
      rw [hshift_h₀ v.1 v.2 u.1]; simp [mul_assoc]
    have hΦ_comm : ∀ u v : U, Φ u * Φ v = Φ v * Φ u := by
      intro u v; rw [← hΦ_add, add_comm, hΦ_add]
    have hΦ_nsmul : ∀ (n : ℕ) (u : U), Φ (n • u) = (Φ u) ^ n := by
      intro n u
      induction n with
      | zero => simp [hΦ_zero]
      | succ n ih => rw [succ_nsmul, hΦ_add, ih, pow_succ]
    -- Regularity of N = range Φ: if Φ u fixes any point y : I, then Φ u = 1!
    have hΦ_reg : ∀ (u : U) (y : I), (Φ u).1 y = y → Φ u = 1 := by
      intro u y hy
      apply Subtype.ext
      apply Equiv.ext
      intro z
      let vy : U := ⟨off y, AddSubgroup.subset_closure ⟨y, rfl⟩⟩
      let vz : U := ⟨off z, AddSubgroup.subset_closure ⟨z, rfl⟩⟩
      have hvy : (Φ vy).1 o = y := hgRef_o y
      have hvz : (Φ vz).1 o = z := hgRef_o z
      have hstep1 : (Φ u).1 o = o := by
        have hcomm := congrArg (fun g : G => g.1 o) (hΦ_comm u vy)
        change (Φ u).1 ((Φ vy).1 o) = (Φ vy).1 ((Φ u).1 o) at hcomm
        rw [hvy, hy] at hcomm
        exact (Φ vy).1.injective (hcomm.symm.trans hvy.symm)
      have hcomm2 := congrArg (fun g : G => g.1 o) (hΦ_comm u vz)
      change (Φ u).1 ((Φ vz).1 o) = (Φ vz).1 ((Φ u).1 o) at hcomm2
      rw [hvz, hstep1, hvz] at hcomm2
      exact hcomm2
    -- Therefore N := (Finset.univ.image Φ) has cardinality d, and every (Φ u)^d = 1!
    let N : Subgroup G :=
      { carrier := Set.range Φ
        one_mem' := ⟨0, hΦ_zero⟩
        mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, hΦ_add u v⟩
        inv_mem' := by
          rintro _ ⟨u, rfl⟩
          refine ⟨-u, ?_⟩
          apply mul_left_cancel (a := Φ u)
          rw [← hΦ_add, add_neg_cancel, hΦ_zero, mul_inv_cancel] }
    have hN_card : Fintype.card N = d := by
      let ev : N → I := fun g => g.1.1 o
      have hev_bi : Function.Bijective ev := by
        constructor
        · intro g₁ g₂ hEq
          rcases g₁.2 with ⟨u₁, hu₁⟩
          rcases g₂.2 with ⟨u₂, hu₂⟩
          have hfix : (Φ (u₁ - u₂)).1 o = o := by
            have hsub : Φ (u₁ - u₂) = Φ u₁ * (Φ u₂)⁻¹ := by
              apply mul_right_cancel (b := Φ u₂)
              rw [← hΦ_add, sub_add_cancel, inv_mul_cancel_right]
            rw [hsub, hu₁, hu₂]
            change g₁.1.1 (g₂.1.1⁻¹ o) = o
            have hcomm := congrArg (fun g : G => g.1 o) (hΦ_comm u₁ (-u₂))
            have hneg : Φ (-u₂) = (Φ u₂)⁻¹ := by
              apply mul_left_cancel (a := Φ u₂)
              rw [← hΦ_add, add_neg_cancel, hΦ_zero, mul_inv_cancel]
            rw [hneg, hu₁, hu₂] at hcomm
            change g₁.1.1 (g₂.1.1⁻¹ o) = g₂.1.1⁻¹ (g₁.1.1 o) at hcomm
            change g₁.1.1 o = g₂.1.1 o at hEq
            rw [hcomm, hEq]
            show (g₂.1.1⁻¹ * g₂.1.1) o = o
            simp
          have h1 : Φ (u₁ - u₂) = 1 := hΦ_reg (u₁ - u₂) o hfix
          have hsub : Φ (u₁ - u₂) = Φ u₁ * (Φ u₂)⁻¹ := by
            apply mul_right_cancel (b := Φ u₂)
            rw [← hΦ_add, sub_add_cancel, inv_mul_cancel_right]
          rw [hsub, hu₁, hu₂] at h1
          apply Subtype.ext
          calc g₁.1 = (g₁.1 * g₂.1⁻¹) * g₂.1 := (inv_mul_cancel_right _ _).symm
            _ = 1 * g₂.1 := by rw [h1]
            _ = g₂.1 := one_mul _
        · intro x
          let vx : U := ⟨off x, AddSubgroup.subset_closure ⟨x, rfl⟩⟩
          exact ⟨⟨Φ vx, ⟨vx, rfl⟩⟩, hgRef_o x⟩
      rw [Fintype.card_of_bijective hev_bi, Fintype.card_coe, hI_card]
    have hΦ_pow_d : ∀ u : U, Φ (d • u) = 1 := by
      intro u
      rw [hΦ_nsmul]
      have hmem : (⟨Φ u, ⟨u, rfl⟩⟩ : N) ^ Fintype.card N = 1 := pow_card_eq_one
      rw [hN_card] at hmem
      exact congrArg Subtype.val hmem
    -- By separation, d • u = 0 in ZMod k for EVERY u ∈ U!
    have hd_smul_zero : ∀ u ∈ U, d • u = 0 := by
      intro u hu
      have hsep_pos : pos (t₀ + d • u) = pos t₀ := by
        apply hsep
        intro w hw
        choose hw_fn hhw using hmake_ht w hw
        have hshift_du := hshift_all w hw hw_fn hhw (d • u) (U.nsmul_mem hu d) 0
        have hΦ_eq : (h₀ 0)⁻¹ * h₀ (d • u) = 1 := by
          simpa [Φ] using hΦ_pow_d ⟨u, hu⟩
        rw [hΦ_eq, mul_one, zero_add] at hshift_du
        have heo : ((hw_fn (d • u)).1 o).1 = ((hw_fn 0).1 o).1 := by rw [hshift_du]
        rw [hhw (d • u) o, hhw 0 o, hoff_o, add_zero, add_zero, add_zero] at heo
        rw [eval_append, eval_append] at heo
        have hJw : D.IsLine (D.img w) := ⟨⟨w, rfl⟩, hw⟩
        exact hJw.injOn eI
          (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) heo
      have ht_eq := hpos_inj hsep_pos
      simpa using sub_eq_zero.mpr ht_eq
    -- Count solutions to d • u = 0 in ZMod k: at most gcd d k ≤ d, while |U| ≥ |range off| = d!
    let Z := Finset.univ.filter (fun u : ZMod k => d • u = 0)
    have hZ_card_le : Z.card ≤ d := by
      let g := Nat.gcd d k
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hk_pos
      let m := k / g
      have hmg : m * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_right d k)
      have hk_ne0 : k ≠ 0 := by dsimp [k]; omega
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hk_ne0 (by rw [← hmg, h0, zero_mul]))
      let toFin : Z → Fin g := fun u => ⟨u.1.val / m, by
        have hlt : u.1.val < m * g := by rw [hmg]; exact u.1.val_lt
        exact Nat.div_lt_of_lt_mul hlt⟩
      have htoFin_inj : Function.Injective toFin := by
        intro u₁ u₂ hEq
        have hdiv : ∀ u : Z, m ∣ u.1.val := by
          intro u
          have hzero : d • u.1 = 0 := (Finset.mem_filter.mp u.2).2
          have hdvd : k ∣ d * u.1.val := by
            have : ((d * u.1.val : ℕ) : ZMod k) = 0 := by
              simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hzero
            exact (ZMod.natCast_eq_zero_iff (d * u.1.val) k).mp this
          have hdvd' : m * g ∣ d * u.1.val := (congrArg (· ∣ d * u.1.val) hmg).mpr hdvd
          have hcop : Nat.Coprime m (d / g) := by
            have h := Nat.coprime_div_gcd_div_gcd hg_pos
            exact h.symm
          have hd_eq : d = (d / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left d k)).symm
          have hdvd2 : m * g ∣ (d / g) * u.1.val * g := by
            have : d * u.1.val = (d / g) * u.1.val * g := by
              calc d * u.1.val = (d / g) * g * u.1.val := by rw [← hd_eq]
                _ = (d / g) * u.1.val * g := by ring
            rwa [this] at hdvd'
          have hdvd3 : m ∣ (d / g) * u.1.val := (mul_dvd_mul_iff_right (Nat.ne_of_gt hg_pos)).mp hdvd2
          exact hcop.dvd_of_dvd_mul_left hdvd3
        have hq_eq : u₁.1.val / m = u₂.1.val / m := congrArg Fin.val hEq
        have hval_eq : u₁.1.val = u₂.1.val := by
          rw [← Nat.mul_div_cancel' (hdiv u₁), ← Nat.mul_div_cancel' (hdiv u₂), hq_eq]
        exact Subtype.ext (ZMod.val_injective k hval_eq)
      have hcard_g : Z.card ≤ g := by
        have := Fintype.card_le_of_injective toFin htoFin_inj
        simpa using this
      exact le_trans hcard_g (Nat.gcd_le_left k (by omega))
    have hrange_sub_Z : Finset.univ.image off ⊆ Z := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_smul_zero (off x) (AddSubgroup.subset_closure ⟨x, rfl⟩)⟩
    have hrange_card : (Finset.univ.image off).card = d := by
      rw [Finset.card_image_of_injective _ hoff_inj, Finset.card_univ, Fintype.card_coe, hI_card]
    have hZ_card_eq : Z.card = d := le_antisymm hZ_card_le (hrange_card ▸ Finset.card_le_card hrange_sub_Z)
    have hrange_eq_Z : Finset.univ.image off = Z :=
      Finset.eq_of_subset_of_card_le hrange_sub_Z (by omega)
    -- Since |Z| = d, we get d ∣ k, and EVERY line on the a-cycle is a coset of Z = m * ZMod k!
    have hd_dvd_k : d ∣ k := by
      let g := Nat.gcd d k
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hk_pos
      let m := k / g
      have hmg : m * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_right d k)
      have hk_ne0 : k ≠ 0 := by dsimp [k]; omega
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hk_ne0 (by rw [← hmg, h0, zero_mul]))
      have hd_le_g : d ≤ Nat.gcd d k := by
        let toFin : Z → Fin g := fun u => ⟨u.1.val / m, by
          have hlt : u.1.val < m * g := by rw [hmg]; exact u.1.val_lt
          exact Nat.div_lt_of_lt_mul hlt⟩
        have htoFin_inj : Function.Injective toFin := by
          intro u₁ u₂ hEq
          have hdiv : ∀ u : Z, m ∣ u.1.val := by
            intro u
            have hzero : d • u.1 = 0 := (Finset.mem_filter.mp u.2).2
            have hdvd : k ∣ d * u.1.val := by
              have : ((d * u.1.val : ℕ) : ZMod k) = 0 := by
                simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hzero
              exact (ZMod.natCast_eq_zero_iff (d * u.1.val) k).mp this
            have hdvd' : m * g ∣ d * u.1.val := (congrArg (· ∣ d * u.1.val) hmg).mpr hdvd
            have hcop : Nat.Coprime m (d / g) := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
            have hd_eq : d = (d / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left d k)).symm
            have hdvd2 : m * g ∣ (d / g) * u.1.val * g := by
              have : d * u.1.val = (d / g) * u.1.val * g := by
                calc d * u.1.val = (d / g) * g * u.1.val := by rw [← hd_eq]
                  _ = (d / g) * u.1.val * g := by ring
              rwa [this] at hdvd'
            exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_right (Nat.ne_of_gt hg_pos)).mp hdvd2)
          have hq_eq : u₁.1.val / m = u₂.1.val / m := congrArg Fin.val hEq
          exact Subtype.ext (ZMod.val_injective k (by rw [← Nat.mul_div_cancel' (hdiv u₁), ← Nat.mul_div_cancel' (hdiv u₂), hq_eq]))
        have := Fintype.card_le_of_injective toFin htoFin_inj
        simpa [hZ_card_eq] using this
      have hg_eq_d : Nat.gcd d k = d := le_antisymm (Nat.gcd_le_left k (by omega)) hd_le_g
      rw [← hg_eq_d]
      exact Nat.gcd_dvd_right d k
    refine ⟨hd_dvd_k, fun t₁ t₂ ht₁ ht₂ => ?_⟩
    have hu₁ : t₁ - t₀ ∈ U := by
      have h1 : pos (t₀ + (t₁ - t₀)) = pos t₁ := by ring_nf
      have h2 : off ⟨pos t₁, ht₁⟩ = t₁ - t₀ := by
        apply add_left_cancel (a := t₀)
        apply hpos_inj
        rw [hoff ⟨pos t₁, ht₁⟩, h1]
      rw [← h2]; exact AddSubgroup.subset_closure ⟨⟨pos t₁, ht₁⟩, rfl⟩
    have hu₂ : t₂ - t₀ ∈ U := by
      have h1 : pos (t₀ + (t₂ - t₀)) = pos t₂ := by ring_nf
      have h2 : off ⟨pos t₂, ht₂⟩ = t₂ - t₀ := by
        apply add_left_cancel (a := t₀)
        apply hpos_inj
        rw [hoff ⟨pos t₂, ht₂⟩, h1]
      rw [← h2]; exact AddSubgroup.subset_closure ⟨⟨pos t₂, ht₂⟩, rfl⟩
    have hdiff : t₂ - t₁ = (t₂ - t₀) - (t₁ - t₀) := by ring
    rw [hdiff]
    exact hd_smul_zero _ (U.sub_mem hu₂ hu₁)
  -- Apply hline_torsion to a line I₀ pushed onto the a-cycle to get d ∣ k!
  rcases hmin.1.2 with ⟨I₀, hI₀, _⟩
  let I_cyc := I₀.image (fun q => D.eval q (List.replicate (Fintype.card D.Q) a))
  have hI_cyc_on : ∀ x ∈ I_cyc, ∃ t : ZMod k, pos t = x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
    rcases hreach_cyc q with ⟨t, ht, hqt⟩
    exact ⟨(t : ZMod k), by simp [pos, ZMod.val_natCast_of_lt ht, hqt]⟩
  have hd_dvd_k : d ∣ k := (hline_torsion I_cyc (hI₀.image_isLine _) hI_cyc_on).1
  let m := k / d
  have hmd : m * d = k := Nat.div_mul_cancel hd_dvd_k
  have hk_ne0 : k ≠ 0 := by dsimp [k]; omega
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hk_ne0 (by rw [← hmd, h0, zero_mul]))
  have hZ_dvd_m : ∀ u : ZMod k, d • u = 0 → m ∣ u.val := by
    intro u hu
    have hdvd : k ∣ d * u.val := by
      have : ((d * u.val : ℕ) : ZMod k) = 0 := by
        simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hu
      exact (ZMod.natCast_eq_zero_iff (d * u.val) k).mp this
    have hdvd' : m * d ∣ d * u.val := (congrArg (· ∣ d * u.val) hmd).mpr hdvd
    have hdvd2 : d * m ∣ d * u.val := by rwa [Nat.mul_comm] at hdvd'
    exact (mul_dvd_mul_iff_left (by omega : d ≠ 0)).mp hdvd2
  -- Define residue mod m of the a-cycle image of q!
  have hex_pos : ∀ q : D.Q, ∃ t : ZMod k, D.eval q (List.replicate (Fintype.card D.Q) a) = pos t := by
    intro q
    rcases hreach_cyc q with ⟨t, ht, hqt⟩
    exact ⟨(t : ZMod k), by simp [pos, ZMod.val_natCast_of_lt ht, hqt]⟩
  choose cycPos hcycPos using hex_pos
  have hres_sameLine : ∀ p q : D.Q, D.SameLine p q → (cycPos p).val % m = (cycPos q).val % m := by
    rintro p q ⟨J₀, hJ₀, hp, hq⟩
    let J := J₀.image (fun r => D.eval r (List.replicate (Fintype.card D.Q) a))
    have hJ_on : ∀ x ∈ J, ∃ t : ZMod k, pos t = x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact ⟨cycPos r, (hcycPos r).symm⟩
    have hpJ : pos (cycPos p) ∈ J := by
      rw [← hcycPos p]; exact Finset.mem_image_of_mem _ hp
    have hqJ : pos (cycPos q) ∈ J := by
      rw [← hcycPos q]; exact Finset.mem_image_of_mem _ hq
    have htor := (hline_torsion J (hJ₀.image_isLine _) hJ_on).2 (cycPos p) (cycPos q) hpJ hqJ
    have hdiv : m ∣ (cycPos q - cycPos p).val := hZ_dvd_m _ htor
    have hm_dvd_k : m ∣ k := ⟨d, hmd.symm⟩
    have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
    have hZ_eq : ((cycPos q).val : ZMod m) = ((cycPos p).val : ZMod m) := by
      have hcast := congrArg (ZMod.castHom hm_dvd_k (ZMod m)) (sub_add_cancel (cycPos q) (cycPos p))
      rw [map_add] at hcast
      have h0 : ZMod.castHom hm_dvd_k (ZMod m) (cycPos q - cycPos p) = 0 := by
        rw [← ZMod.natCast_zmod_val (cycPos q - cycPos p), map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdiv
      rw [h0, zero_add] at hcast
      have hcast_val : ∀ x : ZMod k, ZMod.castHom hm_dvd_k (ZMod m) x = (x.val : ZMod m) := fun x => by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast _ _
      rw [hcast_val, hcast_val] at hcast
      exact hcast.symm
    have hval_eq := congrArg ZMod.val hZ_eq
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval_eq
    exact hval_eq.symm
  have hres_const : ∀ q : D.Q, (cycPos q).val % m = (cycPos D.root).val % m := by
    intro q
    have hc := hconn q
    induction hc with
    | refl => rfl
    | tail _ hstep ih => exact (hres_sameLine _ _ hstep).symm.trans ih
  -- Every r < m is achieved as (cycPos q).val % m for q = pos (r - |Q|)!
  have hm_eq_one : m = 1 := by
    by_contra hm_ne
    have hm_ge2 : 2 ≤ m := by omega
    have hachieve : ∀ r < m, (r : ℕ) = (cycPos D.root).val % m := by
      intro r hr
      have hr_lt_k : r < k := by nlinarith
      let q := pos ((r : ZMod k) - (Fintype.card D.Q : ZMod k))
      have hq_img : D.eval q (List.replicate (Fintype.card D.Q) a) = pos (r : ZMod k) := by
        dsimp [q]; rw [hpos_rep]; ring_nf
      have hcyc_eq : cycPos q = (r : ZMod k) := hpos_inj ((hcycPos q).symm.trans hq_img)
      have h1 := hres_const q
      rw [hcyc_eq, ZMod.val_natCast_of_lt hr_lt_k, Nat.mod_eq_of_lt hr] at h1
      exact h1
    have h0 := hachieve 0 (by omega)
    have h1 := hachieve 1 (by omega)
    omega
  have hk_eq_d : k = d := by rw [← hmd, hm_eq_one, one_mul]
  exact ⟨k, hk_eq_d, hk_ret, hcyc_inj, hreach_cyc⟩

end DetAuto

end GroupsOfCodesQuestion5

