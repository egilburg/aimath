module

public import DecidingAbstractFreenessFull.OneMarkerPathsCore
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# One-Marker Path Presentations and Binary Cubic Specialization (Sections 4–7)

This file completes the formalization of Proposition 6 and its binary cubic prefix-code
specialization (`AbstractFreenessFull.OneMarkerPaths`), building on `OneMarkerPathsCore`:
- Section 4: Homogeneous left `S`-basis of `U₀`, lifting to `T_S(U) → R`, ideal generation
  `ker evalAdapted = span (range coreRel)`, and basis transport to any `K`-basis `bW` of `W`.
- Section 5: Freeness (`a * b = 0`), finite presentability (`a * b = 0 ∨ m = 0`), and minimal
  core-path defining relations (`OMP-1` through `OMP-6`).
- Section 6: Unified `(d_tape ≥ 1, 1)` ambient-filtered Hilbert series (`OMP-7`, `OMP-8`, `OMP-9`).
- Section 7: Binary cubic prefix-code specialization (`X = Fin 2`, `d_tape = 2`, `OMP-10`–`OMP-12`).
-/

namespace DecidingAbstractFreenessFull

section LeftSBasisAndTransport
open scoped Classical

/-! ### 4. Homogeneous Left `S`-Basis of `U₀`, Lifting, Ideal Generation & Basis Transport -/

lemma wtPart_add {K A : Type*} [CommSemiring K] (wt : List A → ℕ) (d : ℕ)
    (f g : FreeAlgebra K A) :
    wtPart wt d (f + g) = wtPart wt d f + wtPart wt d g :=
  map_add (wtPart wt d) f g

lemma wtPart_smul {K A : Type*} [CommSemiring K] (wt : List A → ℕ) (d : ℕ)
    (c : K) (f : FreeAlgebra K A) :
    wtPart wt d (c • f) = c • wtPart wt d f :=
  map_smul (wtPart wt d) c f

lemma wtPart_sum {K A ι : Type*} [CommSemiring K] (wt : List A → ℕ) (d : ℕ)
    (s : Finset ι) (f : ι → FreeAlgebra K A) :
    wtPart wt d (∑ i ∈ s, f i) = ∑ i ∈ s, wtPart wt d (f i) :=
  map_sum (wtPart wt d) f s

lemma wtPart_idem {K A : Type*} [CommSemiring K] (wt : List A → ℕ) (d : ℕ)
    (f : FreeAlgebra K A) :
    wtPart wt d (wtPart wt d f) = wtPart wt d f :=
  gradeProj_idem wt d f

lemma wtPart_eq_self_of_wtDeg_le {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    {d : ℕ} {f : FreeAlgebra K A} (hf : ∀ w : List A, coeff w f ≠ 0 → wt w = d) :
    wtPart wt d f = f :=
  gradeProj_eq_self_of_forall hf

lemma wtDeg_le_of_wtPart_eq_self {K A : Type*} [CommSemiring K] {wt : List A → ℕ}
    {d : ℕ} {f : FreeAlgebra K A} (hf : wtPart wt d f = f) :
    wtDeg wt f ≤ d := by
  rw [wtDeg_le_iff]
  intro w hw
  have h1 := congrArg (coeff w) hf
  rw [coeff_gradeProj, ite_eq_right (Nat.ne_of_gt hw)] at h1
  exact h1.symm

lemma wtPart_wtB_embedTape_evalWord {K X : Type*} [CommSemiring K] (d_tape : ℕ) (w : List X) :
    wtPart (wtB d_tape) (d_tape * w.length) (embedTape (K := K) (evalWord w)) =
      embedTape (evalWord w) := by
  apply wtPart_eq_self_of_wtDeg_le
  intro u hu
  rw [embedTape_evalWord, coeff_evalWord] at hu
  split_ifs at hu with h
  · subst h; rw [wtB_map_inl]
  · exact absurd rfl hu

lemma wtPart_ι_inl_wtB {K X : Type*} [CommSemiring K] (d_tape : ℕ) (x : X) :
    wtPart (wtB d_tape) d_tape (FreeAlgebra.ι K (Sum.inl x : X ⊕ Unit)) =
      FreeAlgebra.ι K (Sum.inl x) := by
  apply wtPart_eq_self_of_wtDeg_le
  intro w hw
  rw [coeff_ι] at hw
  split_ifs at hw with h
  · subst h; simp [wtB, genWtB]
  · exact absurd rfl hw

lemma wtPart_ι_inl_wtA {K X Rule : Type*} [CommSemiring K] (d_tape : ℕ) (x : X) :
    wtPart (wtA d_tape) d_tape (FreeAlgebra.ι K (Sum.inl x : X ⊕ Rule)) =
      FreeAlgebra.ι K (Sum.inl x) := by
  apply wtPart_eq_self_of_wtDeg_le
  intro w hw
  rw [coeff_ι] at hw
  split_ifs at hw with h
  · subst h; simp [wtA, genWtA]
  · exact absurd rfl hw

lemma wtPart_ι_inr_wtA {K X Rule : Type*} [CommSemiring K] (d_tape : ℕ) (ρ : Rule) :
    wtPart (wtA d_tape) (d_tape + 1) (FreeAlgebra.ι K (Sum.inr ρ : X ⊕ Rule)) =
      FreeAlgebra.ι K (Sum.inr ρ) := by
  apply wtPart_eq_self_of_wtDeg_le
  intro w hw
  rw [coeff_ι] at hw
  split_ifs at hw with h
  · subst h; simp [wtA, genWtA]
  · exact absurd rfl hw

lemma wtDeg_map_prod_le {K A B : Type*} [CommSemiring K] {wt : List A → ℕ}
    (h0 : wt [] = 0) (hadd : ∀ u v : List A, wt (u ++ v) = wt u + wt v)
    (f : B → FreeAlgebra K A) (deg : B → ℕ) (hf : ∀ b, wtDeg wt (f b) ≤ deg b)
    (bs : List B) :
    wtDeg wt (bs.map f).prod ≤ (bs.map deg).sum := by
  induction bs with
  | nil => simp [wtDeg_one h0]
  | cons b bs ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (wtDeg_mul_le hadd (f b) (bs.map f).prod).trans (Nat.add_le_add (hf b) ih)

lemma wtPart_map_prod_top {K A B : Type*} [CommSemiring K] {wt : List A → ℕ}
    (h0 : wt [] = 0) (hadd : ∀ u v : List A, wt (u ++ v) = wt u + wt v)
    (f g : B → FreeAlgebra K A) (deg : B → ℕ)
    (hf : ∀ b, wtDeg wt (f b) ≤ deg b)
    (hpart : ∀ b, wtPart wt (deg b) (f b) = g b)
    (bs : List B) :
    wtPart wt (bs.map deg).sum (bs.map f).prod = (bs.map g).prod := by
  induction bs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.prod_nil]
    exact wtPart_eq_self_of_wtDeg_le fun w hw => by
      rw [coeff_one] at hw
      split_ifs at hw with h
      · subst h; exact h0
      · exact absurd rfl hw
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    rw [wtPart_mul_top hadd (hf b) (wtDeg_map_prod_le h0 hadd f deg hf bs), hpart b, ih]

lemma gradeProj_inrCount_map_prod {K X Rule B : Type*} [CommSemiring K]
    (f : B → FreeAlgebra K (X ⊕ Rule))
    (hf : ∀ b, gradeProj inrCount 1 (f b) = f b) (bs : List B) :
    gradeProj inrCount bs.length (bs.map f).prod = (bs.map f).prod := by
  induction bs with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.prod_nil]
    exact gradeProj_eq_self_of_forall fun w hw => by
      rw [coeff_one] at hw
      split_ifs at hw with h
      · subst h; rfl
      · exact absurd rfl hw
  | cons b bs ih =>
    rw [List.length_cons, List.map_cons, List.prod_cons]
    have h := gradeProj_mul_of_add inrCount_append (hf b) ih
    rwa [add_comm] at h

lemma gradeProj_inrCount_embedTapeA {K X Rule : Type*} [CommSemiring K] (s : FreeAlgebra K X) :
    gradeProj inrCount 0
      (FreeAlgebra.lift K (fun x : X => FreeAlgebra.ι K (Sum.inl x : X ⊕ Rule)) s) =
      FreeAlgebra.lift K (fun x : X => FreeAlgebra.ι K (Sum.inl x : X ⊕ Rule)) s := by
  rw [gradeProj_algHom (degX := fun _ : List X => 0) rfl (fun _ _ => rfl)
    rfl inrCount_append _ (fun x => by
      rw [FreeAlgebra.lift_ι_apply]
      exact gradeProj_eq_self_of_forall fun w hw => by
        rw [coeff_ι] at hw
        split_ifs at hw with h
        · subst h; rfl
        · exact absurd rfl hw)]
  congr 1
  exact gradeProj_eq_self_of_forall fun _ _ => rfl

lemma exists_embedTapeA_of_inrCount_zero {K X Rule : Type*} [CommSemiring K]
    {f : FreeAlgebra K (X ⊕ Rule)} (hf : gradeProj inrCount 0 f = f) :
    ∃ s : FreeAlgebra K X,
      FreeAlgebra.lift K (fun x : X => FreeAlgebra.ι K (Sum.inl x : X ⊕ Rule)) s = f := by
  let emb : FreeAlgebra K X →ₐ[K] FreeAlgebra K (X ⊕ Rule) :=
    FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x))
  have hemb_word : ∀ u : List X, emb (evalWord u) = evalWord (u.map Sum.inl) := fun u => by
    induction u with
    | nil => simp [emb, evalWord_nil]
    | cons x u ih => simp [emb, evalWord_cons, ih]
  have hterm : ∀ w ∈ (toMA f).coeff.support,
      ∃ u : List X, FreeMonoid.toList w = u.map Sum.inl := by
    intro w hw
    have hm : inrCount (FreeMonoid.toList w) = 0 :=
      forall_of_gradeProj_eq_self hf (FreeMonoid.toList w) (Finsupp.mem_support_iff.mp hw)
    obtain ⟨u, hu⟩ := listInl?_ne_none_of_inrCount_zero hm
    exact ⟨u, (listInl?_eq_some_iff _ u).mp hu⟩
  let s : FreeAlgebra K X :=
    ∑ w ∈ (toMA f).coeff.support.attach,
      (toMA f).coeff w.1 • evalWord (K := K) (hterm w.1 w.2).choose
  refine ⟨s, ?_⟩
  change emb s = f
  rw [map_sum]
  conv_rhs => rw [← sum_coeff_evalWord f]
  rw [← Finset.sum_attach (toMA f).coeff.support]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, hemb_word, ← (hterm w.1 w.2).choose_spec]

private lemma inrCount_le_wtB {X : Type*} (d_tape : ℕ) (w : List (X ⊕ Unit)) :
    inrCount w ≤ wtB d_tape w := by
  induction w with
  | nil => simp [wtB]
  | cons x w ih =>
    dsimp only [wtB] at ih ⊢
    cases x with
    | inl _ => simp only [wordWt_cons, genWtB, inrCount_inl]; omega
    | inr _ => simp only [wordWt_cons, genWtB, inrCount_inr]; omega

private lemma inrCount_reverse {α β : Type*} (w : List (α ⊕ β)) :
    inrCount w.reverse = inrCount w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.reverse_cons, inrCount_append, ih]
    cases x <;> simp

private def splitLastInr {X : Type*} (w : List (X ⊕ Unit)) : Option (List (X ⊕ Unit) × List X) :=
  (splitFirstInr w.reverse).map fun p => (p.2.2.reverse, p.1.reverse)

private lemma splitLastInr_eq_some_iff {X : Type*} (w pref : List (X ⊕ Unit)) (suf : List X) :
    splitLastInr w = some (pref, suf) ↔ w = pref ++ [Sum.inr ()] ++ suf.map Sum.inl := by
  dsimp only [splitLastInr]
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨sRev, ⟨⟩, pRev⟩, hsp, hEq⟩
    have hsp' := (splitFirstInr_eq_some_iff w.reverse sRev () pRev).mp hsp
    have hrev := congrArg List.reverse hsp'
    rw [List.reverse_reverse] at hrev
    have hp := Prod.mk.inj hEq
    dsimp only at hp
    rw [← hp.1, ← hp.2]
    simpa [List.reverse_append, List.map_reverse, List.append_assoc] using hrev
  · intro hw
    refine ⟨(suf.reverse, (), pref.reverse), ?_, ?_⟩
    · rw [splitFirstInr_eq_some_iff, hw]
      simp [List.reverse_append, List.map_reverse, List.append_assoc]
    · simp

private lemma splitLastInr_ne_none_of_inrCount_pos {X : Type*} {w : List (X ⊕ Unit)}
    (hw : 0 < inrCount w) : splitLastInr w ≠ none := by
  have hwrev : 0 < inrCount w.reverse := by rwa [inrCount_reverse]
  have hsp := splitFirstInr_ne_none_of_inrCount_pos hwrev
  intro hnone
  apply hsp
  dsimp only [splitLastInr] at hnone
  cases h : splitFirstInr w.reverse with
  | none => rfl
  | some p => simp [h] at hnone

private lemma inrCount_eq_of_splitLastInr {X : Type*} {w pref : List (X ⊕ Unit)} {suf : List X}
    (h : splitLastInr w = some (pref, suf)) :
    inrCount w = inrCount pref + 1 := by
  rw [(splitLastInr_eq_some_iff w pref suf).mp h, inrCount_append, inrCount_append,
    inrCount_map_inl, inrCount_inr, inrCount_nil]

private lemma inrCount_eq_zero_of_append_inr_prefix {X : Type*}
    {pref pref' rest : List (X ⊕ Unit)} {k : ℕ}
    (hp : inrCount pref = k) (hp' : inrCount pref' = k)
    (hpre : pref ++ [Sum.inr ()] <+: (pref' ++ [Sum.inr ()]) ++ rest) :
    pref = pref' := by
  rcases hpre with ⟨t, ht⟩
  rcases List.append_eq_append_iff.mp ht with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
  · have hc_cnt : inrCount c = 0 := by
      have hcnt := congrArg inrCount hc1
      simp only [inrCount_append, inrCount_inr, inrCount_nil, hp, hp'] at hcnt
      omega
    cases c using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at hc1
      exact (List.append_cancel_right hc1).symm
    | append_singleton c₀ x =>
      have hlast : x = Sum.inr () := by
        have hc1' : (pref ++ [Sum.inr ()] ++ c₀) ++ [x] = pref' ++ [Sum.inr ()] := by
          simpa [List.append_assoc] using hc1.symm
        exact List.singleton_inj.mp (List.append_inj_right' hc1' rfl)
      subst hlast
      rw [inrCount_append, inrCount_inr, inrCount_nil] at hc_cnt
      omega
  · have hc_cnt : inrCount c = 0 := by
      have hcnt := congrArg inrCount hc1
      simp only [inrCount_append, inrCount_inr, inrCount_nil, hp, hp'] at hcnt
      omega
    cases c using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at hc1
      exact List.append_cancel_right hc1
    | append_singleton c₀ x =>
      have hlast : x = Sum.inr () := by
        have hc1' : (pref' ++ [Sum.inr ()] ++ c₀) ++ [x] = pref ++ [Sum.inr ()] := by
          simpa [List.append_assoc] using hc1.symm
        exact List.singleton_inj.mp (List.append_inj_right' hc1' rfl)
      subst hlast
      rw [inrCount_append, inrCount_inr, inrCount_nil] at hc_cnt
      omega

namespace OneMarkerDecomp

noncomputable def U₀_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Submodule K (FreeAlgebra K (X ⊕ Unit)) :=
  Submodule.map D.evalAdapted₀.toLinearMap (M_sub K X D.RuleIdx)

noncomputable def U_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Submodule K (FreeAlgebra K (X ⊕ Unit)) :=
  Submodule.map D.evalAdapted.toLinearMap (M_sub K X D.RuleIdx)

lemma U₀_sub_le_N {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    D.U₀_sub ≤ N_sub K X := by
  rintro _ ⟨x, hx, rfl⟩
  exact (D.evalAdapted₀M ⟨x, hx⟩).2

lemma U_sub_le_N {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    D.U_sub ≤ N_sub K X := by
  rintro _ ⟨x, hx, rfl⟩
  exact (D.evalAdaptedM ⟨x, hx⟩).2

lemma wtPart_wtB_mem_U₀_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (d : ℕ) {y₀ : FreeAlgebra K (X ⊕ Unit)} (hy₀ : y₀ ∈ D.U₀_sub) :
    wtPart (wtB d_tape) d y₀ ∈ D.U₀_sub := by
  rcases Submodule.mem_map.mp hy₀ with ⟨x0, hx0M, rfl⟩
  let xM : M_sub K X D.RuleIdx := ⟨x0, hx0M⟩
  let xPart : M_sub K X D.RuleIdx :=
    ∑ p ∈ (D.basisM₀.repr xM).support,
      if d_tape * (p.1.length + p.2.2.length + 1) + 1 = d then
        D.basisM₀.repr xM p • D.basisM₀ p else 0
  have hx0_de : D.evalAdapted₀ x0 =
      ∑ p ∈ (D.basisM₀.repr xM).support,
        D.basisM₀.repr xM p • D.evalAdapted₀ (D.basisM₀ p).1 := by
    have h := (D.basisM₀.linearCombination_repr xM).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    conv_lhs => change D.evalAdapted₀ xM.1; rw [h, AddSubmonoidClass.coe_finsetSum, map_sum]
    simp [SetLike.val_smul, map_smul]
  have hpart_eq : wtPart (wtB d_tape) d (D.evalAdapted₀ x0) = D.evalAdapted₀ xPart.1 := by
    rw [hx0_de, wtPart_sum]
    dsimp only [xPart]
    rw [AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with heq
    · rw [SetLike.val_smul, map_smul, map_smul]
      congr 1
      rw [D.evalAdapted₀_basisM₀]
      rcases p with ⟨u, ρ, v⟩
      dsimp only at heq
      rcases ρ with α | β | i
      · dsimp only
        have hbn := (D.wtDeg_wtB_basisN₀ hd (u ++ [D.pureL α]) v).2
        have hlen : u.length + v.length + 1 = (u ++ [D.pureL α]).length + v.length := by
          simp [List.length_append]; omega
        rw [← heq, hlen]
        exact hbn
      · dsimp only
        have hbn := (D.wtDeg_wtB_basisN₀ hd u (D.pureR β :: v)).2
        have hlen : u.length + v.length + 1 = u.length + (D.pureR β :: v).length := by
          simp [List.length_cons]; omega
        rw [← heq, hlen]
        exact hbn
      · dsimp only
        have hbn1 := (D.wtDeg_wtB_basisN₀ hd (u ++ [D.mixL i]) v).2
        have hbn2 := (D.wtDeg_wtB_basisN₀ hd u (D.mixR i :: v)).2
        have hlen1 : u.length + v.length + 1 = (u ++ [D.mixL i]).length + v.length := by
          simp [List.length_append]; omega
        have hlen2 : u.length + v.length + 1 = u.length + (D.mixR i :: v).length := by
          simp [List.length_cons]; omega
        rw [map_sub]
        conv_lhs => arg 1; rw [← heq, hlen1, hbn1]
        conv_lhs => arg 2; rw [← heq, hlen2, hbn2]
    · rw [ZeroMemClass.coe_zero, map_zero, map_smul]
      have h0 : wtPart (wtB d_tape) d (D.evalAdapted₀ (D.basisM₀ p).1) = 0 := by
        rw [D.evalAdapted₀_basisM₀]
        rcases p with ⟨u, ρ, v⟩
        dsimp only at heq
        rcases ρ with α | β | i
        · dsimp only
          have h := (D.wtDeg_wtB_basisN₀ hd (u ++ [D.pureL α]) v).2
          have hlen : u.length + v.length + 1 = (u ++ [D.pureL α]).length + v.length := by
            simp [List.length_append]; omega
          dsimp only [wtPart] at h ⊢
          rw [← h, gradeProj_gradeProj_ne _ (by rw [← hlen]; exact Ne.symm heq)]
        · dsimp only
          have h := (D.wtDeg_wtB_basisN₀ hd u (D.pureR β :: v)).2
          have hlen : u.length + v.length + 1 = u.length + (D.pureR β :: v).length := by
            simp [List.length_cons]; omega
          dsimp only [wtPart] at h ⊢
          rw [← h, gradeProj_gradeProj_ne _ (by rw [← hlen]; exact Ne.symm heq)]
        · dsimp only
          rw [map_sub]
          have h1 := (D.wtDeg_wtB_basisN₀ hd (u ++ [D.mixL i]) v).2
          have h2 := (D.wtDeg_wtB_basisN₀ hd u (D.mixR i :: v)).2
          have hlen1 : u.length + v.length + 1 = (u ++ [D.mixL i]).length + v.length := by
            simp [List.length_append]; omega
          have hlen2 : u.length + v.length + 1 = u.length + (D.mixR i :: v).length := by
            simp [List.length_cons]; omega
          dsimp only [wtPart] at h1 h2 ⊢
          conv_lhs => arg 1; rw [← h1, gradeProj_gradeProj_ne _ (by rw [← hlen1]; exact Ne.symm heq)]
          conv_lhs => arg 2; rw [← h2, gradeProj_gradeProj_ne _ (by rw [← hlen2]; exact Ne.symm heq)]
          simp
      rw [h0, smul_zero]
  change wtPart (wtB d_tape) d (D.evalAdapted₀ x0) ∈ D.U₀_sub
  rw [hpart_eq]
  exact Submodule.mem_map.mpr ⟨xPart.1, xPart.2, rfl⟩

lemma embedTape_mul_mem_U₀_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (s : FreeAlgebra K X) {y₀ : FreeAlgebra K (X ⊕ Unit)} (hy₀ : y₀ ∈ D.U₀_sub) :
    embedTape s * y₀ ∈ D.U₀_sub := by
  rcases Submodule.mem_map.mp hy₀ with ⟨x, hx, rfl⟩
  have hmem : D.embedTapeA s * x ∈ M_sub K X D.RuleIdx := by
    rw [mem_M_sub_iff]
    dsimp only [embedTapeA]
    exact gradeProj_mul_of_add inrCount_append (gradeProj_inrCount_embedTapeA s) hx
  refine Submodule.mem_map.mpr ⟨D.embedTapeA s * x, hmem, ?_⟩
  simp only [AlgHom.toLinearMap_apply, map_mul, D.evalAdapted₀_embedTapeA]

lemma embedTape_mul_mem_U_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (s : FreeAlgebra K X) {y : FreeAlgebra K (X ⊕ Unit)} (hy : y ∈ D.U_sub) :
    embedTape s * y ∈ D.U_sub := by
  rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
  have hmem : D.embedTapeA s * x ∈ M_sub K X D.RuleIdx := by
    rw [mem_M_sub_iff]
    dsimp only [embedTapeA]
    exact gradeProj_mul_of_add inrCount_append (gradeProj_inrCount_embedTapeA s) hx
  refine Submodule.mem_map.mpr ⟨D.embedTapeA s * x, hmem, ?_⟩
  simp only [AlgHom.toLinearMap_apply, map_mul, D.evalAdapted_embedTapeA]

noncomputable def U₀_hom {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape d : ℕ) :
    Submodule K (FreeAlgebra K (X ⊕ Unit)) where
  carrier := { y | y ∈ D.U₀_sub ∧ wtPart (wtB d_tape) d y = y }
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
  smul_mem' c a ha := ⟨Submodule.smul_mem _ c ha.1, by rw [map_smul, ha.2]⟩

lemma U₀_hom_zero {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ) :
    D.U₀_hom d_tape 0 = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  apply ext_coeff
  intro w
  rw [coeff_zero]
  by_contra hnz
  have h1 : inrCount w = 1 := forall_of_gradeProj_eq_self (D.U₀_sub_le_N hy.1) w hnz
  have h0 : wtB d_tape w = 0 := forall_of_gradeProj_eq_self hy.2 w hnz
  have hle := inrCount_le_wtB d_tape w
  omega

private def listLenLeSubEquiv {A : Type*} (n : ℕ) :
    { w : List A // w.length ≤ n } ↪ Fin (n + 1) × (Fin n → Option A) where
  toFun w := (⟨w.1.length, Nat.lt_succ_of_le w.2⟩, fun i => w.1[i.1]?)
  inj' w₁ w₂ h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hlen : w₁.1.length = w₂.1.length := Fin.mk.inj h1
    apply Subtype.ext
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    have hi_n : i < n := lt_of_lt_of_le hi₁ w₁.2
    have heq := congrFun h2 ⟨i, hi_n⟩
    simp only [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.some.injEq] at heq
    exact heq

lemma U₀_hom_finiteDimensional {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (d : ℕ) :
    Module.Finite K (D.U₀_hom d_tape d) := by
  have : Finite { w : List (X ⊕ Unit) // w.length ≤ d } :=
    Finite.of_injective _ (listLenLeSubEquiv d).injective
  let φ : D.U₀_hom d_tape d →ₗ[K] ({ w : List (X ⊕ Unit) // w.length ≤ d } → K) :=
    { toFun := fun y w => coeff w.1 y.1
      map_add' := fun y₁ y₂ => by ext w; exact coeff_add w.1 y₁.1 y₂.1
      map_smul' := fun c y => by ext w; exact coeff_smul w.1 c y.1 }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext
    apply ext_coeff
    intro w
    rw [ZeroMemClass.coe_zero, coeff_zero]
    by_cases hw : w.length ≤ d
    · exact congrFun hy ⟨w, hw⟩
    · have hwt_le : wtDeg (wtB d_tape) y.1 ≤ d := wtDeg_le_of_wtPart_eq_self y.2.2
      have hlen_le : w.length ≤ wtB d_tape w := length_le_wordWt (wtB_pos hd) w
      exact coeff_eq_zero_of_wtDeg_lt (lt_of_le_of_lt hwt_le (lt_of_lt_of_le (Nat.lt_of_not_ge hw) hlen_le))
  exact Module.Finite.of_injective φ hφ

lemma ι_inl_mul_mem_U₀_hom {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ)
    {n : ℕ} (x : X) {y₀ : FreeAlgebra K (X ⊕ Unit)} (hy₀ : y₀ ∈ D.U₀_hom d_tape n) :
    FreeAlgebra.ι K (Sum.inl x) * y₀ ∈ D.U₀_hom d_tape (d_tape + n) := by
  refine ⟨?_, ?_⟩
  · rw [← embedTape_ι]
    exact D.embedTape_mul_mem_U₀_sub _ hy₀.1
  · exact gradeProj_mul_of_add (wtB_append d_tape) (wtPart_ι_inl_wtB d_tape x) hy₀.2

noncomputable def prevLeftSpan {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape d : ℕ) :
    Submodule K (D.U₀_hom d_tape d) :=
  if d_tape ≤ d then
    (Submodule.span K { z : FreeAlgebra K (X ⊕ Unit) |
      ∃ (x : X) (y : D.U₀_hom d_tape (d - d_tape)),
        z = FreeAlgebra.ι K (Sum.inl x) * y.1 }).comap (D.U₀_hom d_tape d).subtype
  else
    ⊥

noncomputable def V₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape d : ℕ) :
    Submodule K (D.U₀_hom d_tape d) :=
  Classical.choose (Submodule.exists_isCompl (D.prevLeftSpan d_tape d))

lemma V₀_isCompl {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape d : ℕ) :
    IsCompl (D.prevLeftSpan d_tape d) (D.V₀ d_tape d) :=
  Classical.choose_spec (Submodule.exists_isCompl (D.prevLeftSpan d_tape d))

lemma V₀_finiteDimensional {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (d : ℕ) :
    Module.Finite K (D.V₀ d_tape d) := by
  have _ : Module.Finite K (D.U₀_hom d_tape d) := D.U₀_hom_finiteDimensional hd d
  exact Module.Finite.of_injective (D.V₀ d_tape d).subtype Subtype.val_injective

abbrev B₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ) : Type _ :=
  Σ d : ℕ, Fin (Module.finrank K (D.V₀ d_tape d))

noncomputable def bV₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (d : ℕ) :
    Module.Basis (Fin (Module.finrank K (D.V₀ d_tape d))) K (D.V₀ d_tape d) := by
  letI : Module.Finite K (D.V₀ d_tape d) := D.V₀_finiteDimensional hd d
  letI : Module.Free K (D.V₀ d_tape d) := Module.Free.of_divisionRing K (D.V₀ d_tape d)
  exact Module.finBasis K (D.V₀ d_tape d)

noncomputable def v₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) : FreeAlgebra K (X ⊕ Unit) :=
  (D.bV₀ hd b.1 b.2).1.1

lemma v₀_mem_U₀_hom {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    D.v₀ hd b ∈ D.U₀_hom d_tape b.1 :=
  (D.bV₀ hd b.1 b.2).1.2

lemma v₀_mem_U₀_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    D.v₀ hd b ∈ D.U₀_sub :=
  (D.v₀_mem_U₀_hom hd b).1

lemma v₀_wtPart {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    wtPart (wtB d_tape) b.1 (D.v₀ hd b) = D.v₀ hd b :=
  (D.v₀_mem_U₀_hom hd b).2

lemma v₀_wtDeg_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    wtDeg (wtB d_tape) (D.v₀ hd b) ≤ b.1 :=
  wtDeg_le_of_wtPart_eq_self (D.v₀_wtPart hd b)

lemma v₀_inrCount {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    gradeProj inrCount 1 (D.v₀ hd b) = D.v₀ hd b :=
  D.U₀_sub_le_N (D.v₀_mem_U₀_sub hd b)

lemma leftS_span_U₀_hom {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (d : ℕ) (y₀ : FreeAlgebra K (X ⊕ Unit)) (hy₀ : y₀ ∈ D.U₀_hom d_tape d) :
    y₀ ∈ Submodule.span K { z : FreeAlgebra K (X ⊕ Unit) |
      ∃ (w : List X) (b : D.B₀ d_tape),
        d_tape * w.length + b.1 = d ∧ z = embedTape (evalWord w) * D.v₀ hd b } := by
  induction d using Nat.strong_induction_on generalizing y₀ with
  | ind d ih =>
    have hsup : D.prevLeftSpan d_tape d ⊔ D.V₀ d_tape d = ⊤ :=
      (D.V₀_isCompl d_tape d).sup_eq_top
    have hy_sup : (⟨y₀, hy₀⟩ : D.U₀_hom d_tape d) ∈ D.prevLeftSpan d_tape d ⊔ D.V₀ d_tape d := by
      rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hy_sup with ⟨y_prev, hy_prev, y_V, hy_V, hsum⟩
    have hy₀_eq : y₀ = y_prev.1 + y_V.1 := (congrArg (fun z : D.U₀_hom d_tape d => z.1) hsum).symm
    have hyV_mem : y_V.1 ∈ Submodule.span K { z : FreeAlgebra K (X ⊕ Unit) |
        ∃ (w : List X) (b : D.B₀ d_tape),
          d_tape * w.length + b.1 = d ∧ z = embedTape (evalWord w) * D.v₀ hd b } := by
      let bV := D.bV₀ hd d
      have hrepr : (⟨y_V, hy_V⟩ : D.V₀ d_tape d) =
          ∑ i ∈ (bV.repr ⟨y_V, hy_V⟩).support, bV.repr ⟨y_V, hy_V⟩ i • bV i := by
        have h1 := (bV.linearCombination_repr ⟨y_V, hy_V⟩).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      have hval := congrArg (fun z : D.V₀ d_tape d => z.1.1) hrepr
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
      rw [hval]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨[], ⟨d, i⟩, by simp, by simp [v₀, bV, evalWord_nil]⟩
    have hyPrev_mem : y_prev.1 ∈ Submodule.span K { z : FreeAlgebra K (X ⊕ Unit) |
        ∃ (w : List X) (b : D.B₀ d_tape),
          d_tape * w.length + b.1 = d ∧ z = embedTape (evalWord w) * D.v₀ hd b } := by
      dsimp only [prevLeftSpan] at hy_prev
      split_ifs at hy_prev with hd_le
      · change y_prev.1 ∈ Submodule.span K _ at hy_prev
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_prev
        · rintro _ ⟨x, z, rfl⟩
          have hz_span := ih (d - d_tape) (Nat.sub_lt (lt_of_lt_of_le hd hd_le) hd) z.1 z.2
          have hmul : ∀ u ∈ Submodule.span K { z' : FreeAlgebra K (X ⊕ Unit) |
              ∃ (w : List X) (b : D.B₀ d_tape),
                d_tape * w.length + b.1 = d - d_tape ∧ z' = embedTape (evalWord w) * D.v₀ hd b },
              FreeAlgebra.ι K (Sum.inl x) * u ∈ Submodule.span K { z' : FreeAlgebra K (X ⊕ Unit) |
                ∃ (w : List X) (b : D.B₀ d_tape),
                  d_tape * w.length + b.1 = d ∧ z' = embedTape (evalWord w) * D.v₀ hd b } := by
            intro u hu
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨w, b, hwb, rfl⟩
              refine Submodule.subset_span ⟨x :: w, b, ?_, ?_⟩
              · rw [List.length_cons, Nat.mul_succ]; omega
              · rw [evalWord_cons, map_mul, embedTape_ι, mul_assoc]
            · simp
            · intro a b _ _ iha ihb; rw [mul_add]; exact Submodule.add_mem _ iha ihb
            · intro c a _ iha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c iha
          exact hmul z.1 hz_span
        · exact Submodule.zero_mem _
        · intro a b _ _ iha ihb; exact Submodule.add_mem _ iha ihb
        · intro c a _ iha; exact Submodule.smul_mem _ c iha
      · rw [Submodule.mem_bot] at hy_prev
        have h0 : y_prev.1 = 0 := congrArg (fun z : D.U₀_hom d_tape d => z.1) hy_prev
        rw [h0]
        exact Submodule.zero_mem _
    rw [hy₀_eq]
    exact Submodule.add_mem _ hyPrev_mem hyV_mem

lemma leftS_span_U₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    {y₀ : FreeAlgebra K (X ⊕ Unit)} (hy₀ : y₀ ∈ D.U₀_sub) :
    y₀ ∈ Submodule.span K (Set.range (fun p : List X × D.B₀ d_tape =>
      embedTape (evalWord p.1) * D.v₀ hd p.2)) := by
  rw [← sum_wtPart (wtB d_tape) y₀]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hd_mem : wtPart (wtB d_tape) d y₀ ∈ D.U₀_hom d_tape d :=
    ⟨D.wtPart_wtB_mem_U₀_sub hd d hy₀, wtPart_idem (wtB d_tape) d y₀⟩
  have hsp := D.leftS_span_U₀_hom hd d (wtPart (wtB d_tape) d y₀) hd_mem
  refine Submodule.span_mono ?_ hsp
  rintro _ ⟨w, b, _, rfl⟩
  exact ⟨(w, b), rfl⟩

private lemma leftS_indep_hom {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    ∀ (d : ℕ) (S : Finset (List X × D.B₀ d_tape)) (c : List X × D.B₀ d_tape → K),
      (∀ p ∈ S, d_tape * p.1.length + p.2.1 = d) →
      (∑ p ∈ S, c p • (embedTape (evalWord p.1) * D.v₀ hd p.2)) = 0 →
      ∀ p ∈ S, c p = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S c hdeg hsum
    let S_nil := S.filter (fun p => p.1 = [])
    let S_cons := S.filter (fun p => p.1 ≠ [])
    have hsplit : (∑ p ∈ S, c p • (embedTape (evalWord p.1) * D.v₀ hd p.2)) =
        (∑ p ∈ S_nil, c p • (embedTape (evalWord p.1) * D.v₀ hd p.2)) +
        (∑ p ∈ S_cons, c p • (embedTape (evalWord p.1) * D.v₀ hd p.2)) := by
      exact (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = []) _).symm
    let zV_raw : FreeAlgebra K (X ⊕ Unit) :=
      ∑ p ∈ S_nil, c p • (embedTape (evalWord p.1) * D.v₀ hd p.2)
    let zPrev_raw : FreeAlgebra K (X ⊕ Unit) :=
      ∑ p ∈ S_cons, c p • (embedTape (evalWord p.1) * D.v₀ hd p.2)
    have hz_term_mem : ∀ p ∈ S,
        embedTape (evalWord p.1) * D.v₀ hd p.2 ∈ D.U₀_hom d_tape d := by
      intro p hp
      refine ⟨D.embedTape_mul_mem_U₀_sub _ (D.v₀_mem_U₀_sub hd p.2), ?_⟩
      rw [← hdeg p hp]
      exact gradeProj_mul_of_add (wtB_append d_tape)
        (wtPart_wtB_embedTape_evalWord d_tape p.1) (D.v₀_wtPart hd p.2)
    have hzV_hom : zV_raw ∈ D.U₀_hom d_tape d :=
      Submodule.sum_mem _ fun p hp =>
        Submodule.smul_mem _ _ (hz_term_mem p (Finset.mem_filter.mp hp).1)
    have hzPrev_hom : zPrev_raw ∈ D.U₀_hom d_tape d :=
      Submodule.sum_mem _ fun p hp =>
        Submodule.smul_mem _ _ (hz_term_mem p (Finset.mem_filter.mp hp).1)
    have hzV_in_V : (⟨zV_raw, hzV_hom⟩ : D.U₀_hom d_tape d) ∈ D.V₀ d_tape d := by
      have hterm_V : ∀ p ∈ S_nil,
          ∃ m : D.U₀_hom d_tape d, m.1 = embedTape (evalWord p.1) * D.v₀ hd p.2 ∧
            m ∈ D.V₀ d_tape d := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hp_nil⟩
        have hpd : p.2.1 = d := by
          have := hdeg p hpS
          rw [hp_nil, List.length_nil, mul_zero, zero_add] at this
          exact this
        rcases p with ⟨w₀, ⟨b1, b2⟩⟩
        dsimp only at hp_nil hpd
        subst hp_nil hpd
        refine ⟨(D.bV₀ hd b1 b2).1, ?_, (D.bV₀ hd b1 b2).2⟩
        simp [v₀, evalWord_nil]
      choose m hm_eq hm_V using fun p : { p // p ∈ S_nil } => hterm_V p.1 p.2
      have hsum_V : (⟨zV_raw, hzV_hom⟩ : D.U₀_hom d_tape d) =
          ∑ p ∈ S_nil.attach, c p.1 • m p := by
        apply Subtype.ext
        dsimp only [zV_raw]
        rw [AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach S_nil]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [SetLike.val_smul, hm_eq p]
      rw [hsum_V]
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hm_V p)
    have hzPrev_in_prev : (⟨zPrev_raw, hzPrev_hom⟩ : D.U₀_hom d_tape d) ∈ D.prevLeftSpan d_tape d := by
      by_cases hS_empty : S_cons = ∅
      · have hz0 : zPrev_raw = 0 := by simp [zPrev_raw, hS_empty]
        have hsub0 : (⟨zPrev_raw, hzPrev_hom⟩ : D.U₀_hom d_tape d) = 0 := Subtype.ext hz0
        rw [hsub0]
        exact Submodule.zero_mem _
      · obtain ⟨p0, hp0⟩ := Finset.ne_empty_iff_nonempty.symm.mpr hS_empty
        rcases Finset.mem_filter.mp hp0 with ⟨hp0S, hp0_ne⟩
        have hd_ge : d_tape ≤ d := by
          have h1 := hdeg p0 hp0S
          have hlen : 1 ≤ p0.1.length := List.length_pos_of_ne_nil hp0_ne
          have hmul : d_tape ≤ d_tape * p0.1.length := Nat.le_mul_of_pos_right d_tape hlen
          omega
        dsimp only [prevLeftSpan]
        rw [ite_eq_left hd_ge]
        change zPrev_raw ∈ Submodule.span K _
        dsimp only [zPrev_raw]
        refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rcases Finset.mem_filter.mp hp with ⟨hpS, hp_ne⟩
        rcases hcons : p.1 with _ | ⟨x, w'⟩
        · exact absurd hcons hp_ne
        · have hdeg_w : d_tape * w'.length + p.2.1 = d - d_tape := by
            have := hdeg p hpS
            rw [hcons, List.length_cons, Nat.mul_succ] at this
            omega
          have hw'_mem : embedTape (evalWord w') * D.v₀ hd p.2 ∈
              D.U₀_hom d_tape (d - d_tape) := by
            refine ⟨D.embedTape_mul_mem_U₀_sub _ (D.v₀_mem_U₀_sub hd p.2), ?_⟩
            rw [← hdeg_w]
            exact gradeProj_mul_of_add (wtB_append d_tape)
              (wtPart_wtB_embedTape_evalWord d_tape w') (D.v₀_wtPart hd p.2)
          refine ⟨x, ⟨embedTape (evalWord w') * D.v₀ hd p.2, hw'_mem⟩, ?_⟩
          rw [evalWord_cons, map_mul, embedTape_ι, mul_assoc]
    have hbot : (⟨zV_raw, hzV_hom⟩ : D.U₀_hom d_tape d) = 0 := by
      have hsum_sub : (⟨zPrev_raw, hzPrev_hom⟩ : D.U₀_hom d_tape d) +
          ⟨zV_raw, hzV_hom⟩ = 0 := by
        apply Subtype.ext
        change zPrev_raw + zV_raw = 0
        rw [add_comm]
        exact hsplit.symm.trans hsum
      have hneg : (⟨zV_raw, hzV_hom⟩ : D.U₀_hom d_tape d) = -⟨zPrev_raw, hzPrev_hom⟩ :=
        eq_neg_of_add_eq_zero_right hsum_sub
      have hmem : (⟨zV_raw, hzV_hom⟩ : D.U₀_hom d_tape d) ∈
          D.prevLeftSpan d_tape d ⊓ D.V₀ d_tape d :=
        ⟨hneg ▸ Submodule.neg_mem _ hzPrev_in_prev, hzV_in_V⟩
      rw [(D.V₀_isCompl d_tape d).inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    have hzV0 : zV_raw = 0 := congrArg Subtype.val hbot
    have hzPrev0 : zPrev_raw = 0 := by
      have h0 : zV_raw + zPrev_raw = 0 := hsplit.symm.trans hsum
      rwa [hzV0, zero_add] at h0
    have hnil_zero : ∀ p ∈ S_nil, c p = 0 := by
      have hv_d_indep :
          LinearIndependent K (fun i : Fin (Module.finrank K (D.V₀ d_tape d)) =>
            D.v₀ hd ⟨d, i⟩) := by
        rw [linearIndependent_iff']
        intro T g hg i hi
        let bV := D.bV₀ hd d
        have hg' : ∑ j ∈ T, g j • bV j = 0 := by
          apply Subtype.ext; apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
            ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
          simp only [SetLike.val_smul]
          exact hg
        have hrep := congrArg (fun z => bV.repr z i) hg'
        rw [map_sum, map_zero, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_zero,
          Pi.zero_apply, Finset.sum_eq_single i] at hrep
        · simp only [map_smul, bV.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_eq_same, mul_one] at hrep
          exact hrep
        · intro j _ hne
          rw [map_smul, bV.repr_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, ite_eq_right hne.symm, mul_zero]
        · intro hnot; exact absurd hi hnot
      let toIdx : { p // p ∈ S_nil } → Fin (Module.finrank K (D.V₀ d_tape d)) := fun p =>
        Fin.cast (by
          have hpS := (Finset.mem_filter.mp p.2).1
          have hpn := (Finset.mem_filter.mp p.2).2
          have := hdeg p.1 hpS
          rw [hpn, List.length_nil, mul_zero, zero_add] at this
          rw [this]) p.1.2.2
      have hinj_idx : Set.InjOn toIdx S_nil.attach := by
        intro p₁ _ p₂ _ heq
        have h1 := (Finset.mem_filter.mp p₁.2).2
        have h2 := (Finset.mem_filter.mp p₂.2).2
        have hd1 : p₁.1.2.1 = d := by
          have := hdeg p₁.1 (Finset.mem_filter.mp p₁.2).1
          rw [h1, List.length_nil, mul_zero, zero_add] at this
          exact this
        have hd2 : p₂.1.2.1 = d := by
          have := hdeg p₂.1 (Finset.mem_filter.mp p₂.2).1
          rw [h2, List.length_nil, mul_zero, zero_add] at this
          exact this
        rcases p₁ with ⟨⟨w₁, ⟨b1₁, b2₁⟩⟩, hp1⟩
        rcases p₂ with ⟨⟨w₂, ⟨b1₂, b2₂⟩⟩, hp2⟩
        dsimp only at h1 h2 hd1 hd2
        subst h1 h2 hd1 hd2
        dsimp only [toIdx, Fin.cast] at heq
        exact Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val heq)))))
      let S_idx : Finset (Fin (Module.finrank K (D.V₀ d_tape d))) := S_nil.attach.image toIdx
      let c_idx : Fin (Module.finrank K (D.V₀ d_tape d)) → K := fun i =>
        ∑ p ∈ S_nil.attach, if toIdx p = i then c p.1 else 0
      have hc_idx : ∀ p ∈ S_nil.attach, c_idx (toIdx p) = c p.1 := fun p _ => by
        dsimp only [c_idx]
        rw [Finset.sum_eq_single p]
        · rw [ite_eq_left rfl]
        · intro q hq hne
          rw [ite_eq_right (fun h => hne (hinj_idx hq (Finset.mem_attach _ _) h))]
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      have hsum_idx : (∑ i ∈ S_idx, c_idx i • D.v₀ hd ⟨d, i⟩) = 0 := by
        rw [← hzV0]
        dsimp only [zV_raw, S_idx]
        rw [Finset.sum_image hinj_idx, ← Finset.sum_attach S_nil]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hc_idx p hp]
        have hpn := (Finset.mem_filter.mp p.2).2
        have hpd : p.1.2.1 = d := by
          have := hdeg p.1 (Finset.mem_filter.mp p.2).1
          rw [hpn, List.length_nil, mul_zero, zero_add] at this
          exact this
        rcases p with ⟨⟨w₀, ⟨b1, b2⟩⟩, hp'⟩
        dsimp only at hpn hpd
        subst hpn hpd
        simp [toIdx, evalWord_nil]
      have hind_idx := linearIndependent_iff'.mp hv_d_indep S_idx c_idx hsum_idx
      intro p hp
      rw [← hc_idx ⟨p, hp⟩ (Finset.mem_attach _ _)]
      exact hind_idx (toIdx ⟨p, hp⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
    have hcons_zero : ∀ p ∈ S_cons, c p = 0 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp_ne⟩
      rcases hcons : p.1 with _ | ⟨x, w'⟩
      · exact absurd hcons hp_ne
      · have hd_ge : d_tape ≤ d := by
          have := hdeg p hpS
          rw [hcons, List.length_cons, Nat.mul_succ] at this
          omega
        let S_cons_x := S_cons.filter (fun q => q.1.head? = some x)
        let S_x : Finset (List X × D.B₀ d_tape) :=
          S_cons_x.image (fun q => (q.1.tail, q.2))
        let c_x : List X × D.B₀ d_tape → K := fun q => c (x :: q.1, q.2)
        have hS_x_deg : ∀ q ∈ S_x, d_tape * q.1.length + q.2.1 = d - d_tape := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
          rcases Finset.mem_filter.mp hq₀ with ⟨hq₀_cons, hq₀_hd⟩
          have hq₀S := (Finset.mem_filter.mp hq₀_cons).1
          rcases hq0_list : q₀.1 with _ | ⟨x', w''⟩
          · simp [hq0_list] at hq₀_hd
          · have hdeg0 := hdeg q₀ hq₀S
            rw [hq0_list, List.length_cons, Nat.mul_succ] at hdeg0
            dsimp only [List.tail_cons]
            omega
        have hinj_x : Set.InjOn (fun q : List X × D.B₀ d_tape => (q.1.tail, q.2)) S_cons_x := by
          intro q₁ hq₁ q₂ hq₂ heq
          have h1 := (Finset.mem_filter.mp hq₁).2
          have h2 := (Finset.mem_filter.mp hq₂).2
          rcases q₁ with ⟨w₁, b₁⟩
          rcases q₂ with ⟨w₂, b₂⟩
          rcases w₁ with _ | ⟨x₁, w₁'⟩
          · simp at h1
          · rcases w₂ with _ | ⟨x₂, w₂'⟩
            · simp at h2
            · simp only [List.head?_cons, Option.some.injEq] at h1 h2
              obtain ⟨htail, hb⟩ := Prod.mk.inj heq
              dsimp only [List.tail_cons] at htail hb
              rw [h1, h2, htail, hb]
        have hstrip0 : ∑ q ∈ S_x, c_x q • (embedTape (evalWord q.1) * D.v₀ hd q.2) = 0 := by
          have hst := congrArg (stripHead (K := K) (Sum.inl x)) hzPrev0
          rw [map_zero, map_sum] at hst
          have hterm : ∀ q ∈ S_cons,
              stripHead (K := K) (Sum.inl x)
                (c q • (embedTape (evalWord q.1) * D.v₀ hd q.2)) =
              if q.1.head? = some x then
                c q • (embedTape (evalWord q.1.tail) * D.v₀ hd q.2)
              else 0 := by
            intro q hq
            rw [map_smul]
            rcases hq_list : q.1 with _ | ⟨x', w''⟩
            · exact absurd hq_list (Finset.mem_filter.mp hq).2
            · simp only [List.head?_cons, Option.some.injEq, List.tail_cons]
              rw [evalWord_cons, map_mul (embedTape (K := K)), embedTape_ι, mul_assoc,
                stripHead_mul_of_homogOne (Sum.inl x) (fun w hw => by
                  rw [coeff_ι] at hw
                  split_ifs at hw with h
                  · subst h; rfl
                  · exact absurd rfl hw), coeff_ι]
              by_cases hx' : x' = x
              · subst hx'; rw [ite_eq_left rfl, ite_eq_left rfl, one_smul]
              · rw [ite_eq_right hx',
                  ite_eq_right (fun h => hx' (Sum.inl.inj (List.singleton_inj.mp h)).symm),
                  zero_smul, smul_zero]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hst
          rw [← hst]
          dsimp only [S_x]
          rw [Finset.sum_image hinj_x]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hhd := (Finset.mem_filter.mp hq).2
          rcases hq_list : q.1 with _ | ⟨x', w''⟩
          · simp [hq_list] at hhd
          · simp only [hq_list, List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            dsimp only [c_x, List.tail_cons]
            rw [← hq_list]
        have ih_x := ih (d - d_tape) (Nat.sub_lt (lt_of_lt_of_le hd hd_ge) hd) S_x c_x hS_x_deg hstrip0
        have hp_in_Sx : (w', p.2) ∈ S_x := by
          refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, ?_⟩
          · rw [hcons]; rfl
          · rw [hcons]; rfl
        have hres := ih_x (w', p.2) hp_in_Sx
        dsimp only [c_x] at hres
        rwa [← hcons] at hres
    intro p hp
    by_cases hnil : p.1 = []
    · exact hnil_zero p (Finset.mem_filter.mpr ⟨hp, hnil⟩)
    · exact hcons_zero p (Finset.mem_filter.mpr ⟨hp, hnil⟩)

lemma leftS_indep_U₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    LinearIndependent K (fun p : List X × D.B₀ d_tape =>
      embedTape (evalWord p.1) * D.v₀ hd p.2) := by
  rw [linearIndependent_iff']
  intro S c hsum p hp
  let d := d_tape * p.1.length + p.2.1
  let S_d := S.filter (fun q => d_tape * q.1.length + q.2.1 = d)
  have hpart := congrArg (wtPart (wtB d_tape) d) hsum
  rw [map_zero, wtPart_sum] at hpart
  have hterm : ∀ q ∈ S,
      wtPart (wtB d_tape) d (c q • (embedTape (evalWord q.1) * D.v₀ hd q.2)) =
        if d_tape * q.1.length + q.2.1 = d then
          c q • (embedTape (evalWord q.1) * D.v₀ hd q.2) else 0 := by
    intro q _
    rw [wtPart_smul]
    have hq_hom : wtPart (wtB d_tape) (d_tape * q.1.length + q.2.1)
        (embedTape (evalWord q.1) * D.v₀ hd q.2) =
        embedTape (evalWord q.1) * D.v₀ hd q.2 :=
      gradeProj_mul_of_add (wtB_append d_tape)
        (wtPart_wtB_embedTape_evalWord d_tape q.1) (D.v₀_wtPart hd q.2)
    split_ifs with heq
    · rw [← heq, hq_hom]
    · dsimp only [wtPart] at hq_hom ⊢
      rw [← hq_hom, gradeProj_gradeProj_ne _ (Ne.symm heq), smul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hpart
  exact D.leftS_indep_hom hd d S_d c (fun q hq => (Finset.mem_filter.mp hq).2) hpart p
    (Finset.mem_filter.mpr ⟨hp, rfl⟩)

/-! #### Lifting `v₀` to `v` and `u_A`, Products `P_A`, `P`, `P₀`, and Ideal Generation -/

noncomputable def u_A {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) : FreeAlgebra K (X ⊕ D.RuleIdx) :=
  Classical.choose (D.evalAdapted₀_lift_strict_M hd (D.v₀_mem_U₀_sub hd b) (D.v₀_wtPart hd b))

lemma u_A_spec {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    D.u_A hd b ∈ M_sub K X D.RuleIdx ∧
    wtDeg (wtA d_tape) (D.u_A hd b) ≤ b.1 ∧
    wtDeg (wtB d_tape) (D.evalAdapted (D.u_A hd b)) ≤ b.1 ∧
    wtPart (wtB d_tape) b.1 (D.evalAdapted (D.u_A hd b)) = D.v₀ hd b :=
  Classical.choose_spec (D.evalAdapted₀_lift_strict_M hd (D.v₀_mem_U₀_sub hd b) (D.v₀_wtPart hd b))

noncomputable def v_lift {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) : FreeAlgebra K (X ⊕ Unit) :=
  D.evalAdapted (D.u_A hd b)

lemma v_lift_mem_oneMarkerSubalgebra {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    D.v_lift hd b ∈ oneMarkerSubalgebra W lam :=
  D.evalAdapted_mem_oneMarkerSubalgebra (D.u_A hd b)

lemma v_lift_mem_U_sub {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    D.v_lift hd b ∈ D.U_sub :=
  Submodule.mem_map.mpr ⟨D.u_A hd b, (D.u_A_spec hd b).1, rfl⟩

lemma v_lift_inrCount {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (b : D.B₀ d_tape) :
    gradeProj inrCount 1 (D.v_lift hd b) = D.v_lift hd b :=
  D.U_sub_le_N (D.v_lift_mem_U_sub hd b)

def wtBs {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ)
    (bs : List (D.B₀ d_tape)) : ℕ :=
  (bs.map Sigma.fst).sum

def wtP {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) : ℕ :=
  d_tape * w₀.length + D.wtBs d_tape bs

noncomputable def P_A {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) : FreeAlgebra K (X ⊕ D.RuleIdx) :=
  D.embedTapeA (evalWord w₀) * (bs.map (D.u_A hd)).prod

noncomputable def P_B {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) : FreeAlgebra K (X ⊕ Unit) :=
  embedTape (evalWord w₀) * (bs.map (D.v_lift hd)).prod

noncomputable def P₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) : FreeAlgebra K (X ⊕ Unit) :=
  embedTape (evalWord w₀) * (bs.map (D.v₀ hd)).prod

lemma evalAdapted_P_A {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) :
    D.evalAdapted (D.P_A hd w₀ bs) = D.P_B hd w₀ bs := by
  dsimp only [P_A, P_B, v_lift]
  rw [map_mul, D.evalAdapted_embedTapeA, map_list_prod, List.map_map]
  rfl

lemma P_B_mem_oneMarkerSubalgebra {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) :
    D.P_B hd w₀ bs ∈ oneMarkerSubalgebra W lam := by
  rw [← D.evalAdapted_P_A hd]
  exact D.evalAdapted_mem_oneMarkerSubalgebra _

lemma gradeProj_inrCount_P_A {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) :
    gradeProj inrCount bs.length (D.P_A hd w₀ bs) = D.P_A hd w₀ bs := by
  dsimp only [P_A, embedTapeA]
  simpa using gradeProj_mul_of_add inrCount_append
    (gradeProj_inrCount_embedTapeA _)
    (gradeProj_inrCount_map_prod (D.u_A hd) (fun b => (D.u_A_spec hd b).1) bs)

lemma gradeProj_inrCount_P₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) :
    gradeProj inrCount bs.length (D.P₀ hd w₀ bs) = D.P₀ hd w₀ bs := by
  dsimp only [P₀]
  simpa using gradeProj_mul_of_add inrCount_append
    (inrCount_eq_zero_of_mem_range_embedTape _)
    (gradeProj_inrCount_map_prod (D.v₀ hd) (D.v₀_inrCount hd) bs)

lemma wtDeg_P_B_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) :
    wtDeg (wtB d_tape) (D.P_B hd w₀ bs) ≤ D.wtP d_tape w₀ bs := by
  dsimp only [P_B, wtP, wtBs]
  refine (wtDeg_mul_le (wtB_append d_tape) _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (wtDeg_wtB_embedTape_le d_tape _).trans ?_
    rw [polyDeg_evalWord]
  · exact wtDeg_map_prod_le rfl (wtB_append d_tape) (D.v_lift hd) Sigma.fst
      (fun b => (D.u_A_spec hd b).2.2.1) bs

lemma wtPart_P_B {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) :
    wtPart (wtB d_tape) (D.wtP d_tape w₀ bs) (D.P_B hd w₀ bs) = D.P₀ hd w₀ bs := by
  dsimp only [P_B, P₀, wtP, wtBs]
  have h1 : wtDeg (wtB d_tape) (embedTape (K := K) (evalWord w₀)) ≤ d_tape * w₀.length := by
    refine (wtDeg_wtB_embedTape_le d_tape _).trans ?_
    rw [polyDeg_evalWord]
  have h2 : wtDeg (wtB d_tape) (bs.map (D.v_lift hd)).prod ≤ (bs.map Sigma.fst).sum :=
    wtDeg_map_prod_le rfl (wtB_append d_tape) (D.v_lift hd) Sigma.fst
      (fun b => (D.u_A_spec hd b).2.2.1) bs
  rw [wtPart_mul_top (wtB_append d_tape) h1 h2, wtPart_wtB_embedTape_evalWord]
  congr 1
  exact wtPart_map_prod_top rfl (wtB_append d_tape) (D.v_lift hd) (D.v₀ hd) Sigma.fst
    (fun b => (D.u_A_spec hd b).2.2.1) (fun b => (D.u_A_spec hd b).2.2.2) bs

private lemma P₀_linearIndependent_fixed_len {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    ∀ (k : ℕ) (S : Finset (List X × List (D.B₀ d_tape)))
      (c : List X × List (D.B₀ d_tape) → K),
      (∀ p ∈ S, p.2.length = k) →
      (∑ p ∈ S, c p • D.P₀ hd p.1 p.2) = 0 →
      ∀ p ∈ S, c p = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S c hlen hsum
    rcases k with _ | _ | k'
    · intro p hp
      have hnil : ∀ q ∈ S, q.2 = [] := fun q hq => List.length_eq_zero_iff.mp (hlen q hq)
      have hsum_emb : embedTape (K := K) (∑ q ∈ S, c q • evalWord q.1) = 0 := by
        rw [map_sum]
        convert hsum using 2 with q hq
        rw [map_smul, P₀, hnil q hq, List.map_nil, List.prod_nil, mul_one]
      have hs0 := embedTape_injective (hsum_emb.trans (map_zero _).symm)
      have hc := congrArg (coeff p.1) hs0
      rw [coeff_sum, coeff_zero, Finset.sum_eq_single p] at hc
      · rw [coeff_smul, coeff_evalWord_self] at hc
        simpa using hc
      · intro q hq hne
        rw [coeff_smul, coeff_evalWord, ite_eq_right]
        · simp
        · intro hq1
          apply hne
          exact Prod.ext hq1 ((hnil q hq).trans (hnil p hp).symm)
      · intro hnot; exact absurd hp hnot
    · let S₁ : Finset (List X × D.B₀ d_tape) :=
        S.attach.image (fun q =>
          (q.1.1, q.1.2[0]'(by have := hlen q.1 q.2; omega)))
      let c₁ : List X × D.B₀ d_tape → K := fun q => c (q.1, [q.2])
      have hinj₁ : Set.InjOn
          (fun q : { q // q ∈ S } =>
            (q.1.1, q.1.2[0]'(by have := hlen q.1 q.2; omega))) S.attach := by
        intro q₁ _ q₂ _ heq
        have hlen1 : q₁.1.2.length = 1 := hlen q₁.1 q₁.2
        have hlen2 : q₂.1.2.length = 1 := hlen q₂.1 q₂.2
        rcases q₁ with ⟨⟨w₁, l₁⟩, hq1⟩
        rcases q₂ with ⟨⟨w₂, l₂⟩, hq2⟩
        rcases l₁ with _ | ⟨b₁, _ | ⟨_, _⟩⟩
        · simp at hlen1
        · rcases l₂ with _ | ⟨b₂, _ | ⟨_, _⟩⟩
          · simp at hlen2
          · obtain ⟨hw, hb⟩ := Prod.mk.inj heq
            dsimp only at hw hb
            dsimp at hb
            exact Subtype.ext (Prod.ext hw (congrArg (fun b => [b]) hb))
          · simp at hlen2
        · simp at hlen1
      have hsum₁ : (∑ q ∈ S₁, c₁ q • (embedTape (evalWord q.1) * D.v₀ hd q.2)) = 0 := by
        rw [← hsum]
        dsimp only [S₁]
        rw [Finset.sum_image hinj₁, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun q _ => ?_
        rcases q with ⟨⟨w, l⟩, hq_mem⟩
        have hl := hlen (w, l) hq_mem
        rcases l with _ | ⟨b, _ | ⟨_, _⟩⟩
        · simp at hl
        · simp [c₁, P₀]
        · simp at hl
      have hind₁ := linearIndependent_iff'.mp (D.leftS_indep_U₀ hd) S₁ c₁ hsum₁
      intro p hp
      have hl : p.2.length = 1 := hlen p hp
      rcases hp2 : p.2 with _ | ⟨b, _ | ⟨_, _⟩⟩
      · simp [hp2] at hl
      · have hp₁ : (p.1, b) ∈ S₁ := by
          refine Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, ?_⟩
          simp [hp2]
        have hc0 := hind₁ (p.1, b) hp₁
        dsimp only [c₁] at hc0
        rwa [← hp2] at hc0
      · simp [hp2] at hl
    · have hlast_eq : ∀ {α : Type _} (l : List α) (hne : l ≠ []),
          l.getLast? = some (l.getLast hne) := by
        intro α l hne
        cases l using List.reverseRecOn with
        | nil => exact absurd rfl hne
        | append_singleton a x => simp
      let B_fin : Finset (D.B₀ d_tape) :=
        S.attach.image (fun q => q.1.2.getLast (List.ne_nil_of_length_eq_add_one (hlen q.1 q.2)))
      let Z : D.B₀ d_tape → FreeAlgebra K (X ⊕ Unit) := fun b =>
        ∑ q ∈ S with q.2.getLast? = some b, c q • D.P₀ hd q.1 q.2.dropLast
      have hZ_sum : ∑ b ∈ B_fin, Z b * D.v₀ hd b = 0 := by
        rw [← hsum]
        have hfib : (∑ q ∈ S, c q • D.P₀ hd q.1 q.2) =
            ∑ b ∈ B_fin, ∑ q ∈ S with q.2.getLast? = some b, c q • D.P₀ hd q.1 q.2 := by
          have h1 : (∑ bo ∈ B_fin.image some, ∑ q ∈ S with q.2.getLast? = bo,
              c q • D.P₀ hd q.1 q.2) =
              ∑ q ∈ S, c q • D.P₀ hd q.1 q.2 :=
            Finset.sum_fiberwise_of_maps_to (fun q hq => by
              have hne : q.2 ≠ [] := List.ne_nil_of_length_eq_add_one (hlen q hq)
              rw [hlast_eq q.2 hne]
              exact Finset.mem_image_of_mem some
                (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩)) _
          rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h1
          exact h1.symm
        rw [hfib]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [Z]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_filter.mp hq with ⟨hqS, hq_last⟩
        have hne : q.2 ≠ [] := List.ne_nil_of_length_eq_add_one (hlen q hqS)
        have hdrop : q.2.dropLast ++ [b] = q.2 := by
          rw [hlast_eq q.2 hne] at hq_last
          have hb_eq : q.2.getLast hne = b := Option.some.inj hq_last
          rw [← hb_eq]
          exact List.dropLast_append_getLast hne
        rw [smul_mul_assoc]
        congr 1
        dsimp only [P₀]
        conv_rhs => rw [← hdrop, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ← mul_assoc]
      have hZ_inr : ∀ b, gradeProj inrCount (k' + 1) (Z b) = Z b := fun b => by
        dsimp only [Z]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [map_smul]
        congr 1
        have hlen_drop : q.2.dropLast.length = k' + 1 := by
          have h1 := hlen q (Finset.mem_filter.mp hq).1
          rw [List.length_dropLast, h1]
          omega
        simpa [hlen_drop] using D.gradeProj_inrCount_P₀ hd q.1 q.2.dropLast
      have hZ_zero : ∀ b ∈ B_fin, Z b = 0 := by
        intro b _
        apply ext_coeff
        intro w
        rw [coeff_zero]
        by_cases hw_inr : inrCount w = k' + 1
        · have hpos : 0 < inrCount w := by omega
          rcases Option.ne_none_iff_exists.mp (splitLastInr_ne_none_of_inrCount_pos hpos) with
            ⟨⟨pref, suf⟩, hsp⟩
          have hw_eq := (splitLastInr_eq_some_iff w pref suf).mp hsp.symm
          have hpref_inr : inrCount pref = k' := by
            have := inrCount_eq_of_splitLastInr hsp.symm
            omega
          have hstrip_zero : stripPrefix (K := K) (pref ++ [Sum.inr ()]) (Z b) = 0 := by
            have hstrip_all := congrArg (stripPrefix (K := K) (pref ++ [Sum.inr ()])) hZ_sum
            rw [map_zero, map_sum] at hstrip_all
            have hstrip_Z : ∀ b' ∈ B_fin,
                ∃ s_b : FreeAlgebra K X,
                  embedTape s_b = stripPrefix (K := K) (pref ++ [Sum.inr ()]) (Z b') ∧
                  stripPrefix (K := K) (pref ++ [Sum.inr ()]) (Z b' * D.v₀ hd b') =
                    embedTape s_b * D.v₀ hd b' := by
              intro b' _
              have hZ_inr0 : gradeProj inrCount 0 (stripPrefix (K := K) (pref ++ [Sum.inr ()]) (Z b')) =
                  stripPrefix (K := K) (pref ++ [Sum.inr ()]) (Z b') := by
                apply gradeProj_eq_self_of_forall
                intro u hu
                rw [coeff_stripPrefix] at hu
                have hinr_all := forall_of_gradeProj_eq_self (hZ_inr b') _ hu
                rw [inrCount_append, inrCount_append, inrCount_inr, inrCount_nil, hpref_inr] at hinr_all
                omega
              obtain ⟨s_b, hs_b⟩ := exists_embedTape_of_inrCount_zero hZ_inr0
              refine ⟨s_b, hs_b, ?_⟩
              rw [hs_b]
              conv_lhs =>
                rw [← sum_coeff_evalWord (Z b'), ← sum_coeff_evalWord (D.v₀ hd b'),
                  Finset.sum_mul, map_sum]
              conv_rhs =>
                rw [← sum_coeff_evalWord (Z b'), ← sum_coeff_evalWord (D.v₀ hd b'),
                  map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun wZ hwZ => ?_
              rw [Finset.mul_sum, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun uV huV => ?_
              simp only [smul_mul_assoc, mul_smul_comm, map_smul, ← evalWord_append]
              congr 2
              have hwZ_inr : inrCount (FreeMonoid.toList wZ) = k' + 1 :=
                forall_of_gradeProj_eq_self (hZ_inr b') _ (Finsupp.mem_support_iff.mp hwZ)
              have huV_inr : inrCount (FreeMonoid.toList uV) = 1 :=
                forall_of_gradeProj_eq_self (D.v₀_inrCount hd b') _ (Finsupp.mem_support_iff.mp huV)
              have hwZ_pos : 0 < inrCount (FreeMonoid.toList wZ) := by omega
              rcases Option.ne_none_iff_exists.mp (splitLastInr_ne_none_of_inrCount_pos hwZ_pos) with
                ⟨⟨pref', suf'⟩, hsp'⟩
              have hwZ_eq := (splitLastInr_eq_some_iff (FreeMonoid.toList wZ) pref' suf').mp hsp'.symm
              have hpref'_inr : inrCount pref' = k' := by
                have := inrCount_eq_of_splitLastInr hsp'.symm
                omega
              rw [hwZ_eq, List.append_assoc, List.append_assoc]
              rw [stripPrefix_evalWord, stripPrefix_evalWord]
              by_cases hpre1 : pref ++ [Sum.inr ()] <+:
                  pref' ++ ([Sum.inr ()] ++ (suf'.map Sum.inl ++ FreeMonoid.toList uV))
              · have hpre1' : pref ++ [Sum.inr ()] <+:
                    (pref' ++ [Sum.inr ()]) ++ (suf'.map Sum.inl ++ FreeMonoid.toList uV) := by
                  simpa [List.append_assoc] using hpre1
                have heq_p := inrCount_eq_zero_of_append_inr_prefix hpref_inr hpref'_inr hpre1'
                subst heq_p
                have hpre2 : pref ++ [Sum.inr ()] <+: pref ++ [Sum.inr ()] ++ suf'.map Sum.inl :=
                  ⟨suf'.map Sum.inl, rfl⟩
                rw [ite_eq_left hpre1, ite_eq_left hpre2]
                have hlen_p : (pref ++ [Sum.inr ()]).length = pref.length + 1 := by simp
                rw [hlen_p, ← List.append_assoc, List.drop_left' (by simp),
                  List.drop_left' (by simp), evalWord_append]
              · have hpre2 : ¬ (pref ++ [Sum.inr ()] <+: pref' ++ [Sum.inr ()] ++ suf'.map Sum.inl) := by
                  intro h
                  apply hpre1
                  rcases h with ⟨t, ht⟩
                  exact ⟨t ++ FreeMonoid.toList uV, by
                    simpa [List.append_assoc] using congrArg (· ++ FreeMonoid.toList uV) ht⟩
                rw [ite_eq_right hpre1, ite_eq_right hpre2, zero_mul]
            choose s_b hs_b_eq hs_b_mul using fun b' : { b' // b' ∈ B_fin } => hstrip_Z b'.1 b'.2
            have hsum_s : (∑ b' ∈ B_fin.attach, embedTape (s_b b') * D.v₀ hd b'.1) = 0 := by
              rw [← Finset.sum_attach B_fin (fun b' => stripPrefix (K := K) (pref ++ [Sum.inr ()]) (Z b' * D.v₀ hd b'))] at hstrip_all
              convert hstrip_all using 2 with b' _
              exact (hs_b_mul b').symm
            let S_sb : Finset (List X × D.B₀ d_tape) :=
              B_fin.attach.biUnion fun b' =>
                (toMA (s_b b')).coeff.support.image fun u => (FreeMonoid.toList u, b'.1)
            let c_sb : List X × D.B₀ d_tape → K := fun p =>
              if h : p.2 ∈ B_fin then coeff p.1 (s_b ⟨p.2, h⟩) else 0
            have hsum_sb : (∑ p ∈ S_sb, c_sb p • (embedTape (evalWord p.1) * D.v₀ hd p.2)) = 0 := by
              rw [← hsum_s]
              have hexp : ∀ b' ∈ B_fin.attach,
                  embedTape (s_b b') * D.v₀ hd b'.1 =
                    ∑ u ∈ (toMA (s_b b')).coeff.support,
                      (toMA (s_b b')).coeff u •
                        (embedTape (evalWord (FreeMonoid.toList u)) * D.v₀ hd b'.1) := by
                intro b' _
                conv_lhs => rw [← sum_coeff_evalWord (s_b b'), map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_mul_assoc]
              rw [Finset.sum_congr rfl hexp]
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun b' _ => ?_
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl fun u _ => ?_
                  dsimp only [c_sb]
                  rw [dite_eq_left b'.2]
                  rfl
                · intro u₁ _ u₂ _ hu
                  exact FreeMonoid.toListEquiv.injective (Prod.mk.inj hu).1
              · intro b₁ _ b₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                rw [Finset.mem_image] at hp1 hp2
                rcases hp1 with ⟨_, _, rfl⟩
                rcases hp2 with ⟨_, _, h2⟩
                exact hne (Subtype.ext (Prod.mk.inj h2).2.symm)
            have hsb0 := linearIndependent_iff'.mp (D.leftS_indep_U₀ hd) S_sb c_sb hsum_sb
            have hsb_zero : s_b ⟨b, ‹b ∈ B_fin›⟩ = 0 := by
              apply ext_coeff
              intro u
              rw [coeff_zero]
              by_cases hu : FreeMonoid.ofList u ∈ (toMA (s_b ⟨b, ‹b ∈ B_fin›⟩)).coeff.support
              · have hp_mem : (u, b) ∈ S_sb :=
                  Finset.mem_biUnion.mpr ⟨⟨b, ‹b ∈ B_fin›⟩, Finset.mem_attach _ _,
                    Finset.mem_image.mpr ⟨FreeMonoid.ofList u, hu, by simp⟩⟩
                have h0 := hsb0 (u, b) hp_mem
                dsimp only [c_sb] at h0
                rwa [dite_eq_left ‹b ∈ B_fin›] at h0
              · exact Finsupp.notMem_support_iff.mp hu
            rw [← hs_b_eq ⟨b, ‹b ∈ B_fin›⟩, hsb_zero, map_zero]
          have hc_suf := congrArg (coeff (suf.map Sum.inl)) hstrip_zero
          rw [coeff_stripPrefix, coeff_zero, ← hw_eq] at hc_suf
          exact hc_suf
        · by_contra hnz
          exact hw_inr (forall_of_gradeProj_eq_self (hZ_inr b) w hnz)
      intro p hp
      have hne : p.2 ≠ [] := List.ne_nil_of_length_eq_add_one (hlen p hp)
      let b := p.2.getLast hne
      have hb_mem : b ∈ B_fin := Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
      let S_b := S.filter (fun q => q.2.getLast? = some b)
      let f_drop : List X × List (D.B₀ d_tape) → List X × List (D.B₀ d_tape) :=
        fun q => (q.1, q.2.dropLast)
      let S_b' : Finset (List X × List (D.B₀ d_tape)) := S_b.image f_drop
      have hinj_drop : Set.InjOn f_drop S_b := by
        intro q₁ hq₁ q₂ hq₂ heq
        rcases Finset.mem_filter.mp hq₁ with ⟨hq₁S, hq₁_last⟩
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂S, hq₂_last⟩
        have hne₁ : q₁.2 ≠ [] := List.ne_nil_of_length_eq_add_one (hlen q₁ hq₁S)
        have hne₂ : q₂.2 ≠ [] := List.ne_nil_of_length_eq_add_one (hlen q₂ hq₂S)
        have hd₁ : q₁.2.dropLast ++ [b] = q₁.2 := by
          rw [hlast_eq q₁.2 hne₁] at hq₁_last
          rw [← Option.some.inj hq₁_last]
          exact List.dropLast_append_getLast hne₁
        have hd₂ : q₂.2.dropLast ++ [b] = q₂.2 := by
          rw [hlast_eq q₂.2 hne₂] at hq₂_last
          rw [← Option.some.inj hq₂_last]
          exact List.dropLast_append_getLast hne₂
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        exact Prod.ext h1 (by rw [← hd₁, ← hd₂, h2])
      let c_b' : List X × List (D.B₀ d_tape) → K := fun q => c (q.1, q.2 ++ [b])
      have hsum_b' : ∑ q ∈ S_b', c_b' q • D.P₀ hd q.1 q.2 = 0 := by
        rw [← hZ_zero b hb_mem]
        dsimp only [Z, S_b']
        rw [Finset.sum_image hinj_drop]
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_filter.mp hq with ⟨hqS, hq_last⟩
        have hne_q : q.2 ≠ [] := List.ne_nil_of_length_eq_add_one (hlen q hqS)
        have hdq : q.2.dropLast ++ [b] = q.2 := by
          rw [hlast_eq q.2 hne_q] at hq_last
          rw [← Option.some.inj hq_last]
          exact List.dropLast_append_getLast hne_q
        dsimp only [c_b', f_drop]
        rw [hdq]
      have hlen_b' : ∀ q ∈ S_b', q.2.length = k' + 1 := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
        have hq₀S := (Finset.mem_filter.mp hq₀).1
        have h1 := hlen q₀ hq₀S
        simp only [f_drop, List.length_dropLast, h1]
        omega
      have ih_b := ih (k' + 1) (by omega) S_b' c_b' hlen_b' hsum_b'
      have hp_b : p ∈ S_b := Finset.mem_filter.mpr ⟨hp, hlast_eq p.2 hne⟩
      have hp_b' : f_drop p ∈ S_b' := Finset.mem_image_of_mem f_drop hp_b
      have hc0 := ih_b (f_drop p) hp_b'
      dsimp only [c_b', f_drop] at hc0
      rwa [List.dropLast_append_getLast hne] at hc0

lemma P₀_linearIndependent {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    LinearIndependent K (fun p : List X × List (D.B₀ d_tape) => D.P₀ hd p.1 p.2) := by
  rw [linearIndependent_iff']
  intro S c hsum p hp
  let k := p.2.length
  let S_k := S.filter (fun q => q.2.length = k)
  have hpart := congrArg (gradeProj inrCount k) hsum
  rw [map_zero, map_sum] at hpart
  have hterm : ∀ q ∈ S,
      gradeProj inrCount k (c q • D.P₀ hd q.1 q.2) =
        if q.2.length = k then c q • D.P₀ hd q.1 q.2 else 0 := by
    intro q _
    rw [map_smul]
    have hq_hom := D.gradeProj_inrCount_P₀ hd q.1 q.2
    split_ifs with heq
    · rw [← heq, hq_hom]
    · rw [← hq_hom, gradeProj_gradeProj_ne _ (Ne.symm heq), smul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hpart
  exact D.P₀_linearIndependent_fixed_len hd k S_k c (fun q hq => (Finset.mem_filter.mp hq).2)
    hpart p (Finset.mem_filter.mpr ⟨hp, rfl⟩)

lemma P_B_wtDeg {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w₀ : List X) (bs : List (D.B₀ d_tape)) :
    wtDeg (wtB d_tape) (D.P_B hd w₀ bs) = D.wtP d_tape w₀ bs := by
  apply le_antisymm (D.wtDeg_P_B_le hd w₀ bs)
  by_contra hlt
  have h0 : wtPart (wtB d_tape) (D.wtP d_tape w₀ bs) (D.P_B hd w₀ bs) = 0 :=
    wtPart_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
  rw [D.wtPart_P_B hd] at h0
  exact (D.P₀_linearIndependent hd).ne_zero (w₀, bs) h0

lemma P_B_linearIndependent {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    LinearIndependent K (fun p : List X × List (D.B₀ d_tape) => D.P_B hd p.1 p.2) := by
  rw [linearIndependent_iff']
  intro S c hsum
  have hcard : ∀ (n : ℕ) (S' : Finset (List X × List (D.B₀ d_tape))),
      S'.card = n →
      (∑ p ∈ S', c p • D.P_B hd p.1 p.2) = 0 →
      ∀ p ∈ S', c p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S' hcard' hsum'
      rcases S'.eq_empty_or_nonempty with rfl | hne
      · intro p hp; simp at hp
      · let N := S'.sup (fun p => D.wtP d_tape p.1 p.2)
        have hpart := congrArg (wtPart (wtB d_tape) N) hsum'
        rw [map_zero, wtPart_sum] at hpart
        have hterm : ∀ q ∈ S',
            wtPart (wtB d_tape) N (c q • D.P_B hd q.1 q.2) =
              if D.wtP d_tape q.1 q.2 = N then c q • D.P₀ hd q.1 q.2 else 0 := by
          intro q hq
          rw [wtPart_smul]
          have hle : D.wtP d_tape q.1 q.2 ≤ N :=
            Finset.le_sup (f := fun p : List X × List (D.B₀ d_tape) => D.wtP d_tape p.1 p.2) hq
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [ite_eq_left heq, ← heq, D.wtPart_P_B hd]
          · rw [ite_eq_right (Nat.ne_of_lt hlt),
              wtPart_eq_zero_of_lt (lt_of_le_of_lt (D.wtDeg_P_B_le hd q.1 q.2) hlt), smul_zero]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hpart
        let S_top := S'.filter (fun q => D.wtP d_tape q.1 q.2 = N)
        have hc_top : ∀ q ∈ S_top, c q = 0 :=
          linearIndependent_iff'.mp (D.P₀_linearIndependent hd) S_top c hpart
        obtain ⟨p_top, hp_top, hp_eq⟩ :=
          Finset.exists_mem_eq_sup S' hne (fun p => D.wtP d_tape p.1 p.2)
        have hp_top_in : p_top ∈ S_top := Finset.mem_filter.mpr ⟨hp_top, hp_eq.symm⟩
        have hcp0 : c p_top = 0 := hc_top p_top hp_top_in
        have hsum_er : ∑ q ∈ S'.erase p_top, c q • D.P_B hd q.1 q.2 = 0 := by
          rw [← hsum']
          symm
          rw [← Finset.add_sum_erase S' (fun q => c q • D.P_B hd q.1 q.2) hp_top,
            hcp0, zero_smul, zero_add]
        have hnpos : n ≠ 0 := hcard' ▸ Nat.ne_of_gt (Finset.card_pos.mpr hne)
        have ih_er := ih (S'.erase p_top).card (by
            rw [Finset.card_erase_of_mem hp_top, hcard']
            exact Nat.pred_lt hnpos)
          (S'.erase p_top) rfl hsum_er
        intro p hp
        by_cases hpeq : p = p_top
        · subst hpeq; exact hcp0
        · exact ih_er p (Finset.mem_erase.mpr ⟨hpeq, hp⟩)
  exact hcard S.card S rfl hsum

lemma wtP_le_of_sum_P_B_wtDeg_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (S : Finset (List X × List (D.B₀ d_tape))) (c : List X × List (D.B₀ d_tape) → K)
    {n : ℕ} (hdeg : wtDeg (wtB d_tape) (∑ p ∈ S, c p • D.P_B hd p.1 p.2) ≤ n) :
    ∀ p ∈ S, c p ≠ 0 → D.wtP d_tape p.1 p.2 ≤ n := by
  let S_nz := S.filter (fun p => c p ≠ 0)
  have hsum_nz : ∑ p ∈ S_nz, c p • D.P_B hd p.1 p.2 = ∑ p ∈ S, c p • D.P_B hd p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · simp only [not_not] at h; rw [h, zero_smul]
  intro p hp hcp
  by_contra hgt
  have hne : S_nz.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hcp⟩⟩
  let N := S_nz.sup (fun q => D.wtP d_tape q.1 q.2)
  have hp_le : D.wtP d_tape p.1 p.2 ≤ N :=
    Finset.le_sup (f := fun q : List X × List (D.B₀ d_tape) => D.wtP d_tape q.1 q.2)
      (Finset.mem_filter.mpr ⟨hp, hcp⟩)
  have hn_lt : n < N := lt_of_lt_of_le (Nat.lt_of_not_ge hgt) hp_le
  have hpart0 : wtPart (wtB d_tape) N (∑ q ∈ S_nz, c q • D.P_B hd q.1 q.2) = 0 := by
    rw [hsum_nz]
    exact wtPart_eq_zero_of_lt (lt_of_le_of_lt hdeg hn_lt)
  rw [wtPart_sum] at hpart0
  have hterm : ∀ q ∈ S_nz,
      wtPart (wtB d_tape) N (c q • D.P_B hd q.1 q.2) =
        if D.wtP d_tape q.1 q.2 = N then c q • D.P₀ hd q.1 q.2 else 0 := by
    intro q hq
    rw [wtPart_smul]
    have hle : D.wtP d_tape q.1 q.2 ≤ N :=
      Finset.le_sup (f := fun r : List X × List (D.B₀ d_tape) => D.wtP d_tape r.1 r.2) hq
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [ite_eq_left heq, ← heq, D.wtPart_P_B hd]
    · rw [ite_eq_right (Nat.ne_of_lt hlt),
        wtPart_eq_zero_of_lt (lt_of_le_of_lt (D.wtDeg_P_B_le hd q.1 q.2) hlt), smul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at hpart0
  obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_sup S_nz hne (fun q => D.wtP d_tape q.1 q.2)
  have hc0 := linearIndependent_iff'.mp (D.P₀_linearIndependent hd)
    (S_nz.filter (fun q => D.wtP d_tape q.1 q.2 = N)) c hpart0
    q₀ (Finset.mem_filter.mpr ⟨hq₀, hq₀_eq.symm⟩)
  exact (Finset.mem_filter.mp hq₀).2 hc0

private lemma twoSidedIdeal_sum_mem_loc {R ι : Type*} [Ring R] (I : TwoSidedIdeal R)
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) :
    ∑ i ∈ s, f i ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [I.zero_mem]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma U_sub_span_P_B_one {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    ∀ (n : ℕ) (y : FreeAlgebra K (X ⊕ Unit)), y ∈ D.U_sub → wtDeg (wtB d_tape) y ≤ n →
      ∃ (S : Finset (List X × D.B₀ d_tape)) (c : List X × D.B₀ d_tape → K),
        y = ∑ p ∈ S, c p • D.P_B hd p.1 [p.2] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy hdeg
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hy0 : y = 0 := by
        apply ext_coeff
        intro w
        rw [coeff_zero]
        by_contra hnz
        have h1 := forall_of_gradeProj_eq_self (D.U_sub_le_N hy) w hnz
        have hle := inrCount_le_wtB d_tape w
        have hlt : wtDeg (wtB d_tape) y < wtB d_tape w := by omega
        exact hnz (coeff_eq_zero_of_wtDeg_lt hlt)
      exact ⟨∅, fun _ => 0, by simp [hy0]⟩
    · have hpart_U₀ : wtPart (wtB d_tape) n y ∈ D.U₀_sub :=
        (D.evalAdapted_strict hd hy hdeg).2
      have hpart_hom : wtPart (wtB d_tape) n y ∈ D.U₀_hom d_tape n :=
        ⟨hpart_U₀, wtPart_idem (wtB d_tape) n y⟩
      have hsp := D.leftS_span_U₀_hom hd n (wtPart (wtB d_tape) n y) hpart_hom
      have hex_top : ∃ (S₁ : Finset (List X × D.B₀ d_tape)) (c₁ : List X × D.B₀ d_tape → K),
          (∀ p ∈ S₁, d_tape * p.1.length + p.2.1 = n) ∧
          wtPart (wtB d_tape) n y = ∑ p ∈ S₁, c₁ p • (embedTape (evalWord p.1) * D.v₀ hd p.2) := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hsp
        · rintro _ ⟨w, b, hwb, rfl⟩
          exact ⟨{(w, b)}, fun _ => 1, fun q hq => by simp only [Finset.mem_singleton] at hq; rw [hq, hwb],
            by simp⟩
        · exact ⟨∅, fun _ => 0, fun _ h => by simp at h, by simp⟩
        · rintro _ _ _ _ ⟨S₁, c₁, h₁, rfl⟩ ⟨S₂, c₂, h₂, rfl⟩
          refine ⟨S₁ ∪ S₂, fun p => (if p ∈ S₁ then c₁ p else 0) + (if p ∈ S₂ then c₂ p else 0),
            fun p hp => by rcases Finset.mem_union.mp hp with h | h; exact h₁ p h; exact h₂ p h, ?_⟩
          simp_rw [add_smul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left]
            · refine Finset.sum_congr rfl fun p hp => by rw [ite_eq_left hp]
            · intro p _ hp; rw [ite_eq_right hp, zero_smul]
          · rw [← Finset.sum_subset Finset.subset_union_right]
            · refine Finset.sum_congr rfl fun p hp => by rw [ite_eq_left hp]
            · intro p _ hp; rw [ite_eq_right hp, zero_smul]
        · rintro k _ _ ⟨S₁, c₁, h₁, rfl⟩
          exact ⟨S₁, fun p => k * c₁ p, h₁, by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun p _ => by rw [smul_smul]⟩
      obtain ⟨S₁, c₁, hS₁_deg, htop_eq⟩ := hex_top
      let y_top := ∑ p ∈ S₁, c₁ p • D.P_B hd p.1 [p.2]
      have hy_top_U : y_top ∈ D.U_sub :=
        Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (by
          simpa [P_B] using D.embedTape_mul_mem_U_sub _ (D.v_lift_mem_U_sub hd p.2))
      have hy_top_deg : wtDeg (wtB d_tape) y_top ≤ n := by
        dsimp only [y_top]
        refine wtDeg_sum_le (wtB d_tape) _ _ n fun p hp => ?_
        refine (wtDeg_smul_le _ _ _).trans ?_
        refine (D.wtDeg_P_B_le hd p.1 [p.2]).trans ?_
        dsimp only [wtP, wtBs]
        simp only [List.map_singleton, List.sum_singleton]
        exact le_of_eq (hS₁_deg p hp)
      have hy_top_part : wtPart (wtB d_tape) n y_top = wtPart (wtB d_tape) n y := by
        rw [htop_eq]
        dsimp only [y_top]
        rw [wtPart_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [wtPart_smul]
        congr 1
        have heq : D.wtP d_tape p.1 [p.2] = n := by
          simpa [wtP, wtBs] using hS₁_deg p hp
        rw [← heq, D.wtPart_P_B hd]
        simp [P₀]
      let y' := y - y_top
      have hy'_U : y' ∈ D.U_sub := Submodule.sub_mem _ hy hy_top_U
      have hy'_lt : wtDeg (wtB d_tape) y' < n := by
        have hle : wtDeg (wtB d_tape) y' ≤ n :=
          (wtDeg_sub_le (wtB d_tape) y y_top).trans (max_le hdeg hy_top_deg)
        have hpart0 : wtPart (wtB d_tape) n y' = 0 := by
          change wtPart (wtB d_tape) n (y - y_top) = 0
          rw [map_sub, hy_top_part, sub_self]
        have hsub := wtDeg_sub_wtPart_lt hn_pos hle
        rwa [hpart0, sub_zero] at hsub
      obtain ⟨S₂, c₂, hy'_eq⟩ := ih (n - 1) (Nat.sub_lt hn_pos Nat.one_pos) y' hy'_U (by omega)
      refine ⟨S₁ ∪ S₂, fun p => (if p ∈ S₁ then c₁ p else 0) + (if p ∈ S₂ then c₂ p else 0), ?_⟩
      have hy_split : y = y_top + y' := by dsimp only [y']; abel
      rw [hy_split]
      dsimp only [y_top]
      rw [hy'_eq]
      simp_rw [add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun p hp => by rw [ite_eq_left hp]
        · intro p _ hp; rw [ite_eq_right hp, zero_smul]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun p hp => by rw [ite_eq_left hp]
        · intro p _ hp; rw [ite_eq_right hp, zero_smul]

private lemma reduce_inrCount_mod_coreRel {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    ∀ (k : ℕ) (f : FreeAlgebra K (X ⊕ D.RuleIdx)),
      gradeProj inrCount k f = f →
      ∃ (S : Finset (List X × List (D.B₀ d_tape))) (c : List X × List (D.B₀ d_tape) → K),
        (∀ p ∈ S, p.2.length = k) ∧
        f - ∑ p ∈ S, c p • D.P_A hd p.1 p.2 ∈ TwoSidedIdeal.span (Set.range D.coreRel) := by
  let I := TwoSidedIdeal.span (Set.range D.coreRel)
  have hk0 : ∀ f : FreeAlgebra K (X ⊕ D.RuleIdx), gradeProj inrCount 0 f = f →
      ∃ (S : Finset (List X × List (D.B₀ d_tape))) (c : List X × List (D.B₀ d_tape) → K),
        (∀ p ∈ S, p.2.length = 0) ∧
        f - ∑ p ∈ S, c p • D.P_A hd p.1 p.2 ∈ I := by
    intro f hf
    obtain ⟨s, hs⟩ := exists_embedTapeA_of_inrCount_zero hf
    let S := (toMA s).coeff.support.image (fun w => (FreeMonoid.toList w, ([] : List (D.B₀ d_tape))))
    let c : List X × List (D.B₀ d_tape) → K := fun p => coeff p.1 s
    refine ⟨S, c, fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨w, _, rfl⟩; rfl, ?_⟩
    have hf_eq : f = ∑ p ∈ S, c p • D.P_A hd p.1 p.2 := by
      rw [← hs]
      conv_lhs => rw [← sum_coeff_evalWord s, map_sum]
      dsimp only [S]
      rw [Finset.sum_image (f := fun p => c p • D.P_A hd p.1 p.2) (g := fun w : FreeMonoid X => (w.toList, ([] : List (D.B₀ d_tape)))) (fun w₁ _ w₂ _ hw => FreeMonoid.toListEquiv.injective (Prod.mk.inj hw).1)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_smul]
      congr 1
      dsimp only [P_A, embedTapeA]; simp
    rw [hf_eq, sub_self]
    exact I.zero_mem
  have hk1 : ∀ f : FreeAlgebra K (X ⊕ D.RuleIdx), f ∈ M_sub K X D.RuleIdx →
      ∃ (S : Finset (List X × List (D.B₀ d_tape))) (c : List X × List (D.B₀ d_tape) → K),
        (∀ p ∈ S, p.2.length = 1) ∧
        f - ∑ p ∈ S, c p • D.P_A hd p.1 p.2 ∈ I := by
    intro f hf
    have hyU : D.evalAdapted f ∈ D.U_sub := Submodule.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨S₁, c₁, hyeq⟩ := D.U_sub_span_P_B_one hd (wtDeg (wtB d_tape) (D.evalAdapted f))
      (D.evalAdapted f) hyU le_rfl
    let S : Finset (List X × List (D.B₀ d_tape)) := S₁.image (fun p => (p.1, [p.2]))
    let c : List X × List (D.B₀ d_tape) → K := fun p => match p.2 with
      | [b] => c₁ (p.1, b)
      | _ => 0
    let q : FreeAlgebra K (X ⊕ D.RuleIdx) := ∑ p ∈ S, c p • D.P_A hd p.1 p.2
    have hq_M : q ∈ M_sub K X D.RuleIdx := by
      dsimp only [q]
      refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
      rw [mem_M_sub_iff]
      rcases Finset.mem_image.mp hp with ⟨p₁, _, rfl⟩
      simpa using D.gradeProj_inrCount_P_A hd p₁.1 [p₁.2]
    have hdiff_ker : (⟨f - q, Submodule.sub_mem _ hf hq_M⟩ : M_sub K X D.RuleIdx) ∈ D.J_sub := by
      rw [J_sub, LinearMap.mem_ker]
      change D.evalAdapted (f - q) = 0
      rw [map_sub, hyeq, sub_eq_zero]
      dsimp only [q, S]
      rw [map_sum, Finset.sum_image (fun p₁ _ p₂ _ hp =>
        Prod.ext (Prod.mk.inj hp).1 (List.cons.inj (Prod.mk.inj hp).2).1)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, D.evalAdapted_P_A hd]
    have hJ_in_I : ∀ j : D.J_sub, j.1.1 ∈ I := by
      intro j
      have hj_de : j = ∑ k ∈ (D.basisJ.repr j).support, D.basisJ.repr j k • D.basisJ k := by
        have h := (D.basisJ.linearCombination_repr j).symm
        rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
      have hval : j.1.1 = ∑ k ∈ (D.basisJ.repr j).support,
          D.basisJ.repr j k • D.coreBasisEl k.1 k.2.1 k.2.2 := by
        conv_lhs => rw [hj_de]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, D.basisJ_apply]
      rw [hval]
      refine twoSidedIdeal_sum_mem_loc I _ _ fun k _ => ?_
      rw [Algebra.smul_def]
      refine I.mul_mem_left _ _ ?_
      dsimp only [coreBasisEl]
      exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (TwoSidedIdeal.subset_span ⟨k.2.1, rfl⟩))
    refine ⟨S, c, fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨p₁, _, rfl⟩; rfl,
      hJ_in_I ⟨⟨f - q, Submodule.sub_mem _ hf hq_M⟩, hdiff_ker⟩⟩
  intro k
  induction k with
  | zero => exact hk0
  | succ k ih =>
    rcases k with _ | m
    · exact hk1
    · intro f hf
      let supp := (toMA f).coeff.support
      have hword : ∀ w : supp,
          ∃ (u : List X) (ρ : D.RuleIdx) (rest : List (X ⊕ D.RuleIdx)),
            splitFirstInr (FreeMonoid.toList w.1) = some (u, ρ, rest) := by
        intro ⟨w, hw⟩
        have hm : inrCount (FreeMonoid.toList w) = m + 2 :=
          forall_of_gradeProj_eq_self hf _ (Finsupp.mem_support_iff.mp hw)
        have hpos : 0 < inrCount (FreeMonoid.toList w) := by omega
        rcases Option.ne_none_iff_exists.mp (splitFirstInr_ne_none_of_inrCount_pos hpos) with
          ⟨⟨u, ρ, rest⟩, hsp⟩
        exact ⟨u, ρ, rest, hsp.symm⟩
      choose u_w ρ_w r_w hw_sp using hword
      let BR : Finset (List (X ⊕ D.RuleIdx)) := supp.attach.image r_w
      let m_of : List (X ⊕ D.RuleIdx) → FreeAlgebra K (X ⊕ D.RuleIdx) := fun rest =>
        ∑ w ∈ supp.attach with r_w w = rest,
          (toMA f).coeff w.1 •
            (D.embedTapeA (evalWord (u_w w)) * FreeAlgebra.ι K (Sum.inr (ρ_w w)))
      have hf_eq : f = ∑ rest ∈ BR, m_of rest * evalWord rest := by
        conv_lhs => rw [← sum_coeff_evalWord f, ← Finset.sum_attach supp]
        rw [← Finset.sum_fiberwise_of_maps_to (s := supp.attach) (t := BR) (g := r_w)
          (fun w hw => Finset.mem_image_of_mem _ hw)]
        refine Finset.sum_congr rfl fun rest _ => ?_
        dsimp only [m_of]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => ?_
        rcases Finset.mem_filter.mp hw with ⟨_, hrw⟩
        rw [smul_mul_assoc]
        congr 1
        have hlist := (splitFirstInr_eq_some_iff _ _ _ _).mp (hw_sp w)
        rw [hlist, evalWord_append, evalWord_append, D.embedTapeA_evalWord, evalWord_singleton, hrw]
      have hm_M : ∀ rest, m_of rest ∈ M_sub K X D.RuleIdx := fun rest => by
        dsimp only [m_of]
        refine Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ ?_
        rw [mem_M_sub_iff]
        have h1 : gradeProj inrCount 1 (FreeAlgebra.ι K (Sum.inr (ρ_w w) : X ⊕ D.RuleIdx)) =
            FreeAlgebra.ι K (Sum.inr (ρ_w w)) :=
          gradeProj_eq_self_of_forall fun v hv => by
            rw [coeff_ι] at hv
            split_ifs at hv with heq
            · subst heq
              simp
            · exact absurd rfl hv
        dsimp only [embedTapeA]
        exact gradeProj_mul_of_add inrCount_append (gradeProj_inrCount_embedTapeA _) h1
      have hred_m : ∀ rest : BR,
          ∃ (S_r : Finset (List X × List (D.B₀ d_tape))) (c_r : List X × List (D.B₀ d_tape) → K),
            (∀ p ∈ S_r, p.2.length = 1) ∧
            m_of rest.1 - ∑ p ∈ S_r, c_r p • D.P_A hd p.1 p.2 ∈ I :=
        fun rest => hk1 (m_of rest.1) (hm_M rest.1)
      choose S_r c_r hS_r_len hS_r_mem using hred_m
      let B_one_r : BR → Finset (List X × D.B₀ d_tape) := fun rest =>
        (S_r rest).attach.image fun p =>
          (p.1.1, p.1.2[0]'(by have := hS_r_len rest p.1 p.2; omega))
      let B_one : Finset (List X × D.B₀ d_tape) := BR.attach.biUnion B_one_r
      let z_of : List X × D.B₀ d_tape → FreeAlgebra K (X ⊕ D.RuleIdx) := fun p₁ =>
        ∑ rest ∈ BR.attach,
          if (p₁.1, [p₁.2]) ∈ S_r rest then c_r rest (p₁.1, [p₁.2]) • evalWord rest.1 else 0
      have hstep1 : f - ∑ p₁ ∈ B_one, D.P_A hd p₁.1 [p₁.2] * z_of p₁ ∈ I := by
        have hdiff_eq : f - ∑ p₁ ∈ B_one, D.P_A hd p₁.1 [p₁.2] * z_of p₁ =
            ∑ rest ∈ BR.attach,
              (m_of rest.1 - ∑ p ∈ S_r rest, c_r rest p • D.P_A hd p.1 p.2) * evalWord rest.1 := by
          have hsub_sum : ∑ p₁ ∈ B_one, D.P_A hd p₁.1 [p₁.2] * z_of p₁ =
              ∑ rest ∈ BR.attach, (∑ p ∈ S_r rest, c_r rest p • D.P_A hd p.1 p.2) * evalWord rest.1 := by
            dsimp only [z_of]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun rest _ => ?_
            rw [Finset.sum_mul]
            have hinj_r : Set.InjOn
                (fun p : { p // p ∈ S_r rest } =>
                  (p.1.1, p.1.2[0]'(by have := hS_r_len rest p.1 p.2; omega)))
                (S_r rest).attach := by
              intro q₁ _ q₂ _ heq
              have hlen1 : q₁.1.2.length = 1 := hS_r_len rest q₁.1 q₁.2
              have hlen2 : q₂.1.2.length = 1 := hS_r_len rest q₂.1 q₂.2
              rcases q₁ with ⟨⟨w₁, l₁⟩, hq1⟩
              rcases q₂ with ⟨⟨w₂, l₂⟩, hq2⟩
              rcases l₁ with _ | ⟨b₁, _ | ⟨_, _⟩⟩
              · simp at hlen1
              · rcases l₂ with _ | ⟨b₂, _ | ⟨_, _⟩⟩
                · simp at hlen2
                · obtain ⟨hw, hb⟩ := Prod.mk.inj heq
                  dsimp only at hw hb
                  dsimp at hb
                  exact Subtype.ext (Prod.ext hw (congrArg (fun b => [b]) hb))
                · simp at hlen2
              · simp at hlen1
            rw [← Finset.sum_subset (s₁ := B_one_r rest)
                (Finset.subset_biUnion_of_mem B_one_r (Finset.mem_attach _ rest))]
            · dsimp only [B_one_r]
              rw [Finset.sum_image hinj_r, ← Finset.sum_attach (S_r rest)]
              refine Finset.sum_congr rfl fun p _ => ?_
              rcases p with ⟨⟨w, l⟩, hp_mem⟩
              have hl := hS_r_len rest (w, l) hp_mem
              rcases l with _ | ⟨b, _ | ⟨_, _⟩⟩
              · simp at hl
              · simp [hp_mem]
              · simp at hl
            · intro p₁ _ hnot
              have hnot' : (p₁.1, [p₁.2]) ∉ S_r rest := fun h => hnot
                (Finset.mem_image.mpr ⟨⟨(p₁.1, [p₁.2]), h⟩, Finset.mem_attach _ _, rfl⟩)
              simp [hnot']
          rw [hsub_sum]
          conv_lhs => rw [hf_eq, ← Finset.sum_attach BR (fun rest => m_of rest * evalWord rest)]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun rest _ => by rw [sub_mul]
        rw [hdiff_eq]
        exact twoSidedIdeal_sum_mem_loc I _ _ fun rest _ =>
          I.mul_mem_right _ _ (hS_r_mem rest)
      have hz_inr : ∀ p₁, gradeProj inrCount (m + 1) (z_of p₁) = z_of p₁ := fun p₁ => by
        dsimp only [z_of]
        rw [map_sum]
        refine Finset.sum_congr rfl fun rest _ => ?_
        split_ifs
        · rw [map_smul]
          congr 1
          rcases Finset.mem_image.mp rest.2 with ⟨w, _, hw_eq⟩
          have hm_w : inrCount (FreeMonoid.toList w.1) = m + 2 :=
            forall_of_gradeProj_eq_self hf _ (Finsupp.mem_support_iff.mp w.2)
          have hr_inr : inrCount rest.1 = m + 1 := by
            have := inrCount_eq_of_splitFirstInr (hw_sp w)
            rw [hw_eq] at this
            omega
          exact gradeProj_eq_self_of_forall fun v hv => by
            rw [coeff_evalWord] at hv
            split_ifs at hv with h
            · subst h; exact hr_inr
            · exact absurd rfl hv
        · exact map_zero _
      choose Sz cz hSz_len hSz_mem using fun p₁ : List X × D.B₀ d_tape =>
        ih (z_of p₁) (hz_inr p₁)
      have hstep2 : f - ∑ p₁ ∈ B_one, ∑ p₂ ∈ Sz p₁,
          cz p₁ p₂ • (D.embedTapeA (evalWord p₁.1) *
            (D.u_A hd p₁.2 * D.embedTapeA (evalWord p₂.1)) * (p₂.2.map (D.u_A hd)).prod) ∈ I := by
        have hdiff_eq : (f - ∑ p₁ ∈ B_one, D.P_A hd p₁.1 [p₁.2] * z_of p₁) +
            ∑ p₁ ∈ B_one, D.P_A hd p₁.1 [p₁.2] * (z_of p₁ - ∑ p₂ ∈ Sz p₁, cz p₁ p₂ • D.P_A hd p₂.1 p₂.2) =
            f - ∑ p₁ ∈ B_one, ∑ p₂ ∈ Sz p₁,
              cz p₁ p₂ • (D.embedTapeA (evalWord p₁.1) *
                (D.u_A hd p₁.2 * D.embedTapeA (evalWord p₂.1)) * (p₂.2.map (D.u_A hd)).prod) := by
          have hsum_rew : ∑ p₁ ∈ B_one, D.P_A hd p₁.1 [p₁.2] * (∑ p₂ ∈ Sz p₁, cz p₁ p₂ • D.P_A hd p₂.1 p₂.2) =
              ∑ p₁ ∈ B_one, ∑ p₂ ∈ Sz p₁,
                cz p₁ p₂ • (D.embedTapeA (evalWord p₁.1) *
                  (D.u_A hd p₁.2 * D.embedTapeA (evalWord p₂.1)) * (p₂.2.map (D.u_A hd)).prod) := by
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₂ _ => ?_
            rw [mul_smul_comm]
            congr 1
            dsimp only [P_A]
            simp only [List.map_singleton, List.prod_singleton, mul_assoc]
          rw [← hsum_rew]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          abel
        rw [← hdiff_eq]
        exact I.add_mem hstep1 (twoSidedIdeal_sum_mem_loc I _ _ fun p₁ _ =>
          I.mul_mem_left _ _ (hSz_mem p₁))
      have hmid_M : ∀ (b : D.B₀ d_tape) (w₁ : List X),
          D.u_A hd b * D.embedTapeA (evalWord w₁) ∈ M_sub K X D.RuleIdx := fun b w₁ => by
        rw [mem_M_sub_iff]
        exact gradeProj_mul_of_add inrCount_append (D.u_A_spec hd b).1
          (gradeProj_inrCount_embedTapeA _)
      choose Sm cm hSm_len hSm_mem using fun p : D.B₀ d_tape × List X =>
        hk1 (D.u_A hd p.1 * D.embedTapeA (evalWord p.2)) (hmid_M p.1 p.2)
      let pairs : Finset ((_ : List X × D.B₀ d_tape) × (List X × List (D.B₀ d_tape))) :=
        B_one.sigma (fun p₁ => Sz p₁)
      let prodOf : ((_ : List X × D.B₀ d_tape) × (List X × List (D.B₀ d_tape))) ×
          (List X × List (D.B₀ d_tape)) → List X × List (D.B₀ d_tape) := fun ⟨⟨p₁, p₂⟩, pm⟩ =>
        (p₁.1 ++ pm.1, pm.2 ++ p₂.2)
      let S_all : Finset (List X × List (D.B₀ d_tape)) :=
        (pairs.attach.biUnion fun ⟨p, _⟩ => (Sm (p.1.2, p.2.1)).image (fun pm => prodOf (p, pm)))
      let c_all : List X × List (D.B₀ d_tape) → K := fun q =>
        ∑ p ∈ pairs,
          ∑ pm ∈ Sm (p.1.2, p.2.1),
            if prodOf (p, pm) = q then cz p.1 p.2 * cm (p.1.2, p.2.1) pm else 0
      have hfinal : f - ∑ q ∈ S_all, c_all q • D.P_A hd q.1 q.2 ∈ I := by
        let midSum := ∑ p₁ ∈ B_one, ∑ p₂ ∈ Sz p₁,
          cz p₁ p₂ • (D.embedTapeA (evalWord p₁.1) *
            (D.u_A hd p₁.2 * D.embedTapeA (evalWord p₂.1)) * (p₂.2.map (D.u_A hd)).prod)
        have hstep3 : midSum - ∑ q ∈ S_all, c_all q • D.P_A hd q.1 q.2 ∈ I := by
          have hbig : ∑ q ∈ S_all, c_all q • D.P_A hd q.1 q.2 =
              ∑ p₁ ∈ B_one, ∑ p₂ ∈ Sz p₁,
                cz p₁ p₂ • (D.embedTapeA (evalWord p₁.1) *
                  (∑ pm ∈ Sm (p₁.2, p₂.1), cm (p₁.2, p₂.1) pm • D.P_A hd pm.1 pm.2) *
                  (p₂.2.map (D.u_A hd)).prod) := by
            have h1 : ∑ q ∈ S_all, c_all q • D.P_A hd q.1 q.2 =
                ∑ p ∈ pairs, ∑ pm ∈ Sm (p.1.2, p.2.1),
                  (cz p.1 p.2 * cm (p.1.2, p.2.1) pm) •
                    D.P_A hd (prodOf (p, pm)).1 (prodOf (p, pm)).2 := by
              dsimp only [c_all]
              simp_rw [Finset.sum_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun pm hpm => ?_
              have hmem_S : prodOf (p, pm) ∈ S_all :=
                Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _,
                  Finset.mem_image_of_mem _ hpm⟩
              rw [Finset.sum_eq_single (prodOf (p, pm))]
              · rw [ite_eq_left rfl]
              · intro q _ hne
                rw [ite_eq_right hne.symm, zero_smul]
              · intro hnot; exact absurd hmem_S hnot
            rw [h1]
            dsimp only [pairs]
            rw [Finset.sum_sigma (s := B_one) (t := Sz)]
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun pm _ => ?_
            rw [mul_smul_comm, smul_mul_assoc, ← mul_smul]
            congr 1
            dsimp only [prodOf, P_A]
            rw [evalWord_append, map_mul, List.map_append, List.prod_append]
            simp only [mul_assoc]
          rw [hbig]
          dsimp only [midSum]
          rw [← Finset.sum_sub_distrib]
          refine twoSidedIdeal_sum_mem_loc I _ _ fun p₁ _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine twoSidedIdeal_sum_mem_loc I _ _ fun p₂ _ => ?_
          rw [← smul_sub, Algebra.smul_def]
          refine I.mul_mem_left _ _ ?_
          rw [← sub_mul, ← mul_sub]
          exact I.mul_mem_right _ _ (I.mul_mem_left _ _ (hSm_mem (p₁.2, p₂.1)))
        have hstep2' : f - midSum ∈ I := hstep2
        have hmem_add : (f - midSum) + (midSum - ∑ q ∈ S_all, c_all q • D.P_A hd q.1 q.2) ∈ I :=
          I.add_mem hstep2' hstep3
        rwa [sub_add_sub_cancel] at hmem_add
      refine ⟨S_all, c_all, fun q hq => ?_, hfinal⟩
      rcases Finset.mem_biUnion.mp hq with ⟨⟨⟨p₁, p₂⟩, hp⟩, _, hq_img⟩
      rcases Finset.mem_image.mp hq_img with ⟨pm, hpm, rfl⟩
      have hp₂_len : p₂.2.length = m + 1 := hSz_len p₁ p₂ (Finset.mem_sigma.mp hp).2
      have hpm_len : pm.2.length = 1 := hSm_len (p₁.2, p₂.1) pm hpm
      simp only [prodOf, List.length_append, hpm_len, hp₂_len]
      omega

lemma evalAdapted_coreRel {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (c : D.CoreIdx) :
    D.evalAdapted (D.coreRel c) = 0 := by
  have h := D.evalAdapted_coreBasisEl [] c []
  simpa [coreBasisEl, evalWord_nil, map_one, one_mul, mul_one] using h

lemma ker_evalAdapted_eq_span_coreRel {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    TwoSidedIdeal.ker D.evalAdapted.toRingHom = TwoSidedIdeal.span (Set.range D.coreRel) := by
  apply le_antisymm
  · intro f hf
    rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
    rw [← sum_gradeProj (deg := inrCount) inrCount_le_length f]
    refine twoSidedIdeal_sum_mem_loc _ _ _ fun k _ => ?_
    obtain ⟨S, c, _, hmem⟩ := D.reduce_inrCount_mod_coreRel one_pos k (gradeProj inrCount k f)
      (gradeProj_idem _ _ _)
    have hsum_eval : ∑ p ∈ S, c p • D.P_B one_pos p.1 p.2 = 0 := by
      have hdiff_eval : D.evalAdapted (gradeProj inrCount k f - ∑ p ∈ S, c p • D.P_A one_pos p.1 p.2) = 0 := by
        have hle : TwoSidedIdeal.span (Set.range D.coreRel) ≤ TwoSidedIdeal.ker D.evalAdapted.toRingHom := by
          rw [TwoSidedIdeal.span_le]
          rintro _ ⟨c₀, rfl⟩
          rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact D.evalAdapted_coreRel c₀
        have hker := hle hmem
        rwa [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hker
      have hk0 : D.evalAdapted (gradeProj inrCount k f) = 0 := by
        rw [← D.gradeProj_inrCount_evalAdapted, hf, map_zero]
      rw [map_sub, hk0, zero_sub, neg_eq_zero, map_sum] at hdiff_eval
      simpa only [map_smul, D.evalAdapted_P_A one_pos] using hdiff_eval
    have hc0 := linearIndependent_iff'.mp (D.P_B_linearIndependent one_pos) S c hsum_eval
    have hsum0 : ∑ p ∈ S, c p • D.P_A one_pos p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hc0 p hp, zero_smul]
    rwa [hsum0, sub_zero] at hmem
  · rw [TwoSidedIdeal.span_le]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact D.evalAdapted_coreRel c

lemma oneMarkerSubalgebra_eq_range_evalAdapted {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    oneMarkerSubalgebra W lam = D.evalAdapted.range := by
  have heq : D.evalAdapted.codRestrict (oneMarkerSubalgebra W lam) D.evalAdapted_mem_oneMarkerSubalgebra =
      oneMarkerDisplayedEval W lam D.ruleBasis := by
    apply FreeAlgebra.hom_ext
    funext g
    apply Subtype.ext
    cases g <;> simp [evalAdapted, oneMarkerDisplayedEval]
  ext y
  constructor
  · intro hy
    obtain ⟨f, hf⟩ := oneMarkerDisplayedEval_surjective W lam D.ruleBasis ⟨y, hy⟩
    rw [← heq] at hf
    exact ⟨f, congrArg Subtype.val hf⟩
  · rintro ⟨f, rfl⟩
    exact D.evalAdapted_mem_oneMarkerSubalgebra f

lemma wtFilteredSubmodule_span_P_B {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (n : ℕ) (r : wtFilteredSubmodule (wtB d_tape) (oneMarkerSubalgebra W lam) n) :
    r ∈ Submodule.span K (Set.range (fun p : { p : List X × List (D.B₀ d_tape) //
        D.wtP d_tape p.1 p.2 ≤ n } =>
      (⟨⟨D.P_B hd p.1.1 p.1.2, D.P_B_mem_oneMarkerSubalgebra hd p.1.1 p.1.2⟩,
        (D.wtDeg_P_B_le hd p.1.1 p.1.2).trans p.2⟩ :
        wtFilteredSubmodule (wtB d_tape) (oneMarkerSubalgebra W lam) n))) := by
  have hr_range : r.1.1 ∈ D.evalAdapted.range := by
    rw [← D.oneMarkerSubalgebra_eq_range_evalAdapted]
    exact r.1.2
  rcases hr_range with ⟨f, hf⟩
  have hred_all : ∃ (S : Finset (List X × List (D.B₀ d_tape)))
      (c : List X × List (D.B₀ d_tape) → K),
      r.1.1 = ∑ p ∈ S, c p • D.P_B hd p.1 p.2 := by
    have hex_k : ∀ k : ℕ, ∃ (Sk : Finset (List X × List (D.B₀ d_tape)))
        (ck : List X × List (D.B₀ d_tape) → K),
        D.evalAdapted (gradeProj inrCount k f) = ∑ p ∈ Sk, ck p • D.P_B hd p.1 p.2 := by
      intro k
      obtain ⟨Sk, ck, _, hmem⟩ := D.reduce_inrCount_mod_coreRel hd k (gradeProj inrCount k f)
        (gradeProj_idem _ _ _)
      have hker : D.evalAdapted (gradeProj inrCount k f - ∑ p ∈ Sk, ck p • D.P_A hd p.1 p.2) = 0 := by
        have hsub : TwoSidedIdeal.span (Set.range D.coreRel) ≤ TwoSidedIdeal.ker D.evalAdapted.toRingHom := by
          rw [D.ker_evalAdapted_eq_span_coreRel]
        have hk := hsub hmem
        rwa [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
      rw [map_sub, sub_eq_zero, map_sum] at hker
      refine ⟨Sk, ck, ?_⟩
      simpa only [map_smul, D.evalAdapted_P_A hd] using hker
    choose Sk ck hSk using hex_k
    let S_all : Finset (List X × List (D.B₀ d_tape)) :=
      (Finset.range (polyDeg f + 1)).biUnion Sk
    let c_all : List X × List (D.B₀ d_tape) → K := fun p =>
      ∑ k ∈ Finset.range (polyDeg f + 1), if p ∈ Sk k then ck k p else 0
    refine ⟨S_all, c_all, ?_⟩
    rw [← hf]
    conv_lhs => rw [← sum_gradeProj (deg := inrCount) inrCount_le_length f, map_sum]
    change (∑ k ∈ Finset.range (polyDeg f + 1), D.evalAdapted (gradeProj inrCount k f)) = _
    rw [Finset.sum_congr rfl fun k _ => hSk k]
    have hpad : ∀ k ∈ Finset.range (polyDeg f + 1),
        ∑ p ∈ Sk k, ck k p • D.P_B hd p.1 p.2 =
        ∑ p ∈ S_all, (if p ∈ Sk k then ck k p else 0) • D.P_B hd p.1 p.2 := by
      intro k hk
      rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem Sk hk)]
      · refine Finset.sum_congr rfl fun p hp => by rw [ite_eq_left hp]
      · intro p _ hp; rw [ite_eq_right hp, zero_smul]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by simp only [c_all, Finset.sum_smul]
  obtain ⟨S, c, hr_eq⟩ := hred_all
  have hwt_le : ∀ p ∈ S, c p ≠ 0 → D.wtP d_tape p.1 p.2 ≤ n :=
    D.wtP_le_of_sum_P_B_wtDeg_le hd S c (by rw [← hr_eq]; exact r.2)
  let S_le := S.filter (fun p => c p ≠ 0)
  have hr_eq' : r = ∑ p ∈ S_le.attach,
      c p.1 • (⟨⟨D.P_B hd p.1.1 p.1.2, D.P_B_mem_oneMarkerSubalgebra hd p.1.1 p.1.2⟩,
        (D.wtDeg_P_B_le hd p.1.1 p.1.2).trans
          (hwt_le p.1 (Finset.mem_filter.mp p.2).1 (Finset.mem_filter.mp p.2).2)⟩ :
        wtFilteredSubmodule (wtB d_tape) (oneMarkerSubalgebra W lam) n) := by
    apply Subtype.ext; apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
    rw [Finset.sum_attach S_le (fun p => c p • D.P_B hd p.1 p.2), hr_eq, Finset.sum_filter]
    symm
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · simp only [not_not] at h; rw [h, zero_smul]
  rw [hr_eq']
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨p.1, hwt_le p.1 (Finset.mem_filter.mp p.2).1 (Finset.mem_filter.mp p.2).2⟩, rfl⟩)

noncomputable def wtFilteredSubmoduleBasis {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (n : ℕ) :
    Module.Basis { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n } K
      (wtFilteredSubmodule (wtB d_tape) (oneMarkerSubalgebra W lam) n) := by
  let v : { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n } →
      wtFilteredSubmodule (wtB d_tape) (oneMarkerSubalgebra W lam) n := fun p =>
    ⟨⟨D.P_B hd p.1.1 p.1.2, D.P_B_mem_oneMarkerSubalgebra hd p.1.1 p.1.2⟩,
      (D.wtDeg_P_B_le hd p.1.1 p.1.2).trans p.2⟩
  have hv_indep : LinearIndependent K v := by
    have hli : LinearIndependent K
        (fun p : { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n } =>
          D.P_B hd p.1.1 p.1.2) :=
      (D.P_B_linearIndependent hd).comp
        (fun p : { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n } => p.1)
        Subtype.val_injective
    refine LinearIndependent.of_comp
      ((oneMarkerSubalgebra W lam).toSubmodule.subtype.comp
        (wtFilteredSubmodule (wtB d_tape) (oneMarkerSubalgebra W lam) n).subtype) ?_
    exact hli
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := fun r _ =>
    D.wtFilteredSubmodule_span_P_B hd n r
  exact Module.Basis.mk hv_indep hv_span

/-! #### Basis Transport Along `Ψ : FreeAlgebra K (X ⊕ D.RuleIdx) ≃ₐ[K] FreeAlgebra K (X ⊕ ι)` -/

noncomputable def markerBasisChangeEquiv {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W) :
    FreeAlgebra K (X ⊕ D.RuleIdx) ≃ₐ[K] FreeAlgebra K (X ⊕ ι) :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift K (fun g => match g with
      | Sum.inl x => FreeAlgebra.ι K (Sum.inl x)
      | Sum.inr ρ => ∑ j ∈ (bW.repr (D.ruleBasis ρ)).support,
          bW.repr (D.ruleBasis ρ) j • FreeAlgebra.ι K (Sum.inr j)))
    (FreeAlgebra.lift K (fun g => match g with
      | Sum.inl x => FreeAlgebra.ι K (Sum.inl x)
      | Sum.inr j => ∑ ρ : D.RuleIdx,
          D.ruleBasis.repr (bW j) ρ • FreeAlgebra.ι K (Sum.inr ρ)))
    (by
      ext g
      cases g with
      | inl x => simp
      | inr j =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          FreeAlgebra.lift_ι_apply, map_sum, map_smul]
        have hrepr : bW j = ∑ ρ : D.RuleIdx, D.ruleBasis.repr (bW j) ρ • D.ruleBasis ρ := by
          have h1 := (D.ruleBasis.sum_repr (bW j)).symm
          exact h1
        have hcoord : ∀ j' : ι,
            ∑ ρ : D.RuleIdx, D.ruleBasis.repr (bW j) ρ * bW.repr (D.ruleBasis ρ) j' =
              if j' = j then 1 else 0 := by
          intro j'
          have h1 := congrArg (fun w => bW.repr w j') hrepr
          rw [bW.repr_self, Finsupp.single_apply, map_sum] at h1
          simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
            Pi.smul_apply, smul_eq_mul] at h1
          rw [← h1]
        let supp_all : Finset ι :=
          Finset.univ.biUnion (fun ρ : D.RuleIdx => (bW.repr (D.ruleBasis ρ)).support) ∪ {j}
        have hpad : ∀ ρ : D.RuleIdx,
            (∑ j' ∈ (bW.repr (D.ruleBasis ρ)).support,
              bW.repr (D.ruleBasis ρ) j' • FreeAlgebra.ι K (Sum.inr j' : X ⊕ ι)) =
            ∑ j' ∈ supp_all,
              bW.repr (D.ruleBasis ρ) j' • FreeAlgebra.ι K (Sum.inr j' : X ⊕ ι) := by
          intro ρ
          rw [← Finset.sum_subset (Finset.subset_union_left.trans'
            (Finset.subset_biUnion_of_mem _ (Finset.mem_univ ρ)))]
          intro j' _ hj'
          rw [Finsupp.notMem_support_iff.mp hj', zero_smul]
        simp_rw [hpad, Finset.smul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single j]
        · simp_rw [smul_smul, ← Finset.sum_smul]
          rw [hcoord j, ite_eq_left rfl, one_smul]
        · intro j' _ hne
          simp_rw [smul_smul, ← Finset.sum_smul]
          rw [hcoord j', ite_eq_right hne, zero_smul]
        · intro hnot
          exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self j)) hnot)
    (by
      ext g
      cases g with
      | inl x => simp
      | inr ρ =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          FreeAlgebra.lift_ι_apply, map_sum, map_smul]
        have hrepr : D.ruleBasis ρ =
            ∑ j ∈ (bW.repr (D.ruleBasis ρ)).support, bW.repr (D.ruleBasis ρ) j • bW j := by
          have h1 := (bW.linearCombination_repr (D.ruleBasis ρ)).symm
          rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
        have hcoord : ∀ ρ' : D.RuleIdx,
            ∑ j ∈ (bW.repr (D.ruleBasis ρ)).support,
              bW.repr (D.ruleBasis ρ) j * D.ruleBasis.repr (bW j) ρ' =
              if ρ' = ρ then 1 else 0 := by
          intro ρ'
          have h1 := congrArg (fun w => D.ruleBasis.repr w ρ') hrepr
          rw [D.ruleBasis.repr_self, Finsupp.single_apply, map_sum] at h1
          simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
            Pi.smul_apply, smul_eq_mul] at h1
          rw [← h1]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single ρ]
        · simp_rw [smul_smul, ← Finset.sum_smul]
          rw [hcoord ρ, ite_eq_left rfl, one_smul]
        · intro ρ' _ hne
          simp_rw [smul_smul, ← Finset.sum_smul]
          rw [hcoord ρ', ite_eq_right hne, zero_smul]
        · intro hnot; exact absurd (Finset.mem_univ ρ) hnot)

lemma oneMarkerDisplayedEval_comp_markerBasisChangeEquiv {K X ι : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W) :
    (oneMarkerDisplayedEval W lam bW).comp (D.markerBasisChangeEquiv bW).toAlgHom =
      D.evalAdapted.codRestrict (oneMarkerSubalgebra W lam) D.evalAdapted_mem_oneMarkerSubalgebra := by
  apply FreeAlgebra.hom_ext
  funext g
  apply Subtype.ext
  cases g with
  | inl x =>
    change ((oneMarkerDisplayedEval W lam bW)
      ((D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inl x)))).1 =
      D.evalAdapted (FreeAlgebra.ι K (Sum.inl x))
    simp [markerBasisChangeEquiv, oneMarkerDisplayedEval, evalAdapted]
  | inr ρ =>
    change ((oneMarkerDisplayedEval W lam bW)
      ((D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inr ρ)))).1 =
      D.evalAdapted (FreeAlgebra.ι K (Sum.inr ρ))
    have hrepr : D.ruleBasis ρ =
        ∑ j ∈ (bW.repr (D.ruleBasis ρ)).support, bW.repr (D.ruleBasis ρ) j • bW j := by
      have h1 := (bW.linearCombination_repr (D.ruleBasis ρ)).symm
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
    dsimp only [markerBasisChangeEquiv]
    rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply, map_sum]
    conv_rhs => rw [evalAdapted, FreeAlgebra.lift_ι_apply]; dsimp only; rw [hrepr]
    simp only [map_smul, oneMarkerDisplayedEval, FreeAlgebra.lift_ι_apply,
      AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, smul_eq_mul,
      Finset.sum_add_distrib, smul_add, smul_smul, Finset.sum_smul]

lemma markerBasisChangeEquiv_embedTapeA {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W)
    (s : FreeAlgebra K X) :
    D.markerBasisChangeEquiv bW (D.embedTapeA s) =
      FreeAlgebra.lift K (fun x : X => FreeAlgebra.ι K (Sum.inl x : X ⊕ ι)) s := by
  induction s using FreeAlgebra.induction with
  | grade0 c => simp [AlgHom.commutes]
  | grade1 x => simp [markerBasisChangeEquiv, embedTapeA]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

lemma gradeProj_inrCount_markerBasisChangeEquiv {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W)
    (k : ℕ) (f : FreeAlgebra K (X ⊕ D.RuleIdx)) :
    gradeProj inrCount k (D.markerBasisChangeEquiv bW f) =
      D.markerBasisChangeEquiv bW (gradeProj inrCount k f) := by
  refine gradeProj_algHom (degX := inrCount) (degY := inrCount)
    rfl inrCount_append rfl inrCount_append (D.markerBasisChangeEquiv bW).toAlgHom ?_ k f
  intro g
  cases g with
  | inl x =>
    have hdeg : inrCount ([Sum.inl x] : List (X ⊕ D.RuleIdx)) = 0 := rfl
    rw [hdeg]
    change gradeProj inrCount 0 ((D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inl x))) =
      (D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inl x))
    dsimp only [markerBasisChangeEquiv]
    rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply]
    exact gradeProj_eq_self_of_forall fun w hw => by
      rw [coeff_ι] at hw
      split_ifs at hw with h
      · subst h; rfl
      · exact absurd rfl hw
  | inr ρ =>
    have hdeg : inrCount ([Sum.inr ρ] : List (X ⊕ D.RuleIdx)) = 1 := by simp
    rw [hdeg]
    change gradeProj inrCount 1 ((D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inr ρ))) =
      (D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inr ρ))
    dsimp only [markerBasisChangeEquiv]
    rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    congr 1
    exact gradeProj_eq_self_of_forall fun w hw => by
      rw [coeff_ι] at hw
      split_ifs at hw with h
      · subst h; rfl
      · exact absurd rfl hw

lemma gradeProj_wtA_markerBasisChangeEquiv {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W)
    (d_tape k : ℕ) (f : FreeAlgebra K (X ⊕ D.RuleIdx)) :
    wtPart (wtA d_tape) k (D.markerBasisChangeEquiv bW f) =
      D.markerBasisChangeEquiv bW (wtPart (wtA d_tape) k f) := by
  refine gradeProj_algHom (degX := wtA d_tape) (degY := wtA d_tape)
    rfl (wtA_append d_tape) rfl (wtA_append d_tape)
    (D.markerBasisChangeEquiv bW).toAlgHom ?_ k f
  intro g
  cases g with
  | inl x =>
    have hdeg : wtA d_tape ([Sum.inl x] : List (X ⊕ D.RuleIdx)) = d_tape := by simp [wtA, genWtA]
    rw [hdeg]
    change wtPart (wtA d_tape) d_tape ((D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inl x))) =
      (D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inl x))
    dsimp only [markerBasisChangeEquiv]
    rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply]
    exact wtPart_ι_inl_wtA d_tape x
  | inr ρ =>
    have hdeg : wtA d_tape ([Sum.inr ρ] : List (X ⊕ D.RuleIdx)) = d_tape + 1 := by simp [wtA, genWtA]
    rw [hdeg]
    change wtPart (wtA d_tape) (d_tape + 1)
      ((D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inr ρ))) =
      (D.markerBasisChangeEquiv bW) (FreeAlgebra.ι K (Sum.inr ρ))
    dsimp only [markerBasisChangeEquiv]
    rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    congr 1
    exact wtPart_ι_inr_wtA d_tape j

lemma wtDeg_wtA_markerBasisChangeEquiv {K X ι : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W)
    (d_tape : ℕ) (f : FreeAlgebra K (X ⊕ D.RuleIdx)) :
    wtDeg (wtA d_tape) (D.markerBasisChangeEquiv bW f) = wtDeg (wtA d_tape) f := by
  apply le_antisymm
  · rw [wtDeg_le_iff]
    intro w hw
    have h1 := D.gradeProj_wtA_markerBasisChangeEquiv bW d_tape (wtA d_tape w) f
    have h2 : wtPart (wtA d_tape) (wtA d_tape w) f = 0 := wtPart_eq_zero_of_lt hw
    rw [h2, map_zero] at h1
    have hc := congrArg (coeff w) h1
    rwa [coeff_gradeProj, ite_eq_left rfl, coeff_zero] at hc
  · rw [wtDeg_le_iff]
    intro w hw
    have h1 := D.gradeProj_wtA_markerBasisChangeEquiv bW d_tape (wtA d_tape w) f
    have h2 : wtPart (wtA d_tape) (wtA d_tape w) (D.markerBasisChangeEquiv bW f) = 0 :=
      wtPart_eq_zero_of_lt hw
    rw [h2] at h1
    have h3 := (D.markerBasisChangeEquiv bW).injective (h1.symm.trans (map_zero _).symm)
    have hc := congrArg (coeff w) h3
    rwa [coeff_gradeProj, ite_eq_left rfl, coeff_zero] at hc

end OneMarkerDecomp

end LeftSBasisAndTransport

section FreenessAndMinimalPresentation
open scoped Classical

/-! ### 5. Freeness, Finite Presentability, and Minimal Defining Relations (OMP-1 to OMP-6) -/

private lemma coeff_tapeVec_at_nil {K X : Type*} [Field K] [Fintype X] (v : X → K) :
    coeff ([] : List X) (∑ x : X, v x • FreeAlgebra.ι K x) = 0 := by
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun x _ => by simp [coeff_smul, coeff_ι]

private lemma wtDeg_wtA_embedTapeA_affineBasisEquiv_le {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K (X → K)) (c : ι → K) (d_tape : ℕ) (u : List ι) :
    wtDeg (wtA d_tape) (D.embedTapeA (affineBasisEquiv b c (evalWord u))) ≤ d_tape * u.length := by
  refine (D.wtDeg_wtA_embedTapeA_le d_tape _).trans ?_
  refine Nat.mul_le_mul_left d_tape ?_
  induction u with
  | nil => simp [evalWord_nil, polyDeg_one]
  | cons i u ih =>
    rw [evalWord_cons, map_mul, List.length_cons, Nat.add_comm u.length 1]
    refine (polyDeg_mul_le _ _).trans (Nat.add_le_add ?_ ih)
    dsimp only [affineBasisEquiv]
    rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply, affineBasisGen]
    refine (polyDeg_add_le _ _).trans (max_le ?_ ((polyDeg_smul_le _ _).trans (by simp [polyDeg_one])))
    dsimp only [tapeVec]
    refine polyDeg_sum_le _ _ 1 fun x _ => ?_
    exact (polyDeg_smul_le _ _).trans (by rw [polyDeg_ι])

private lemma wtPart_wtA_embedTapeA_affineBasisEquiv {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K (X → K)) (c : ι → K) {d_tape : ℕ} (hd : 0 < d_tape) (u : List ι) :
    wtPart (wtA d_tape) (d_tape * u.length)
      (D.embedTapeA (affineBasisEquiv b c (evalWord u))) =
      D.embedTapeA (affineBasisEquiv b 0 (evalWord u)) := by
  induction u with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, evalWord_nil, map_one]
    exact wtPart_eq_self_of_wtDeg_le fun w hw => by
      rw [coeff_one] at hw
      split_ifs at hw with h
      · subst h; rfl
      · exact absurd rfl hw
  | cons i u ih =>
    rw [evalWord_cons, map_mul (affineBasisEquiv b c), map_mul D.embedTapeA,
      map_mul (affineBasisEquiv b 0), map_mul D.embedTapeA, List.length_cons, Nat.mul_succ,
      Nat.add_comm (d_tape * u.length) d_tape]
    have h1 : wtDeg (wtA d_tape)
        (D.embedTapeA (affineBasisEquiv b c (FreeAlgebra.ι K i))) ≤ d_tape := by
      simpa [evalWord_singleton] using wtDeg_wtA_embedTapeA_affineBasisEquiv_le D b c d_tape [i]
    have h2 : wtDeg (wtA d_tape)
        (D.embedTapeA (affineBasisEquiv b c (evalWord u))) ≤ d_tape * u.length :=
      wtDeg_wtA_embedTapeA_affineBasisEquiv_le D b c d_tape u
    rw [wtPart_mul_top (wtA_append d_tape) h1 h2, ih]
    congr 1
    dsimp only [affineBasisEquiv]
    rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply,
      AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply, affineBasisGen, affineBasisGen,
      Pi.zero_apply, zero_smul, add_zero, map_add, map_smul, map_one, map_add, wtPart_smul]
    have htv : wtPart (wtA d_tape) d_tape (D.embedTapeA (tapeVec (b i))) =
        D.embedTapeA (tapeVec (b i)) := by
      change wtPart (wtA d_tape) d_tape
          (D.embedTapeA (∑ x : X, b i x • FreeAlgebra.ι K x)) =
        D.embedTapeA (∑ x : X, b i x • FreeAlgebra.ι K x)
      rw [map_sum, wtPart_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, wtPart_smul]
      congr 1
      rw [show D.embedTapeA (FreeAlgebra.ι K x) =
          (FreeAlgebra.ι K (Sum.inl x : X ⊕ D.RuleIdx) : FreeAlgebra K (X ⊕ D.RuleIdx)) by
        dsimp only [OneMarkerDecomp.embedTapeA]; rw [FreeAlgebra.lift_ι_apply]]
      exact wtPart_ι_inl_wtA d_tape x
    have h1_lt : wtPart (wtA d_tape) d_tape (1 : FreeAlgebra K (X ⊕ D.RuleIdx)) = 0 :=
      wtPart_eq_zero_of_lt (by rw [wtDeg_one (by simp [wtA])]; exact hd)
    rw [htv, h1_lt, smul_zero, add_zero]

private lemma wtDeg_wtA_ι_inr {K X Rule : Type*} [CommSemiring K] (d_tape : ℕ) (ρ : Rule) :
    wtDeg (wtA d_tape) (FreeAlgebra.ι K (Sum.inr ρ : X ⊕ Rule)) ≤ d_tape + 1 := by
  rw [wtDeg_le_iff]
  intro w hw
  rw [coeff_ι]
  split_ifs with h
  · exfalso
    rw [h] at hw
    simp [wtA, genWtA] at hw
  · rfl

namespace OneMarkerDecomp

lemma equivL_eq_equivL₀_of_lam_zero {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (hlam : lam = 0) :
    D.equivL = D.equivL₀ := by
  have hcL : D.cL = 0 := by
    ext i
    rcases i with α | i | k
    · simp [D.hcL_inl α, hlam]
    · simp [D.hcL_mix i, hlam]
    · simp [D.hcL_ext k]
  simp [equivL, equivL₀, hcL]

lemma equivR_eq_equivR₀_of_lam_zero {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (hlam : lam = 0) :
    D.equivR = D.equivR₀ := by
  have hcR : D.cR = 0 := by
    ext i
    rcases i with β | i | k
    · simp [D.hcR_inl β, hlam]
    · simp [D.hcR_mix i]
    · simp [D.hcR_ext k]
  simp [equivR, equivR₀, hcR]

lemma coreRel_eq_coreRel₀_of_lam_zero {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (hlam : lam = 0) (c : D.CoreIdx) :
    D.coreRel c = D.coreRel₀ c := by
  rcases c with ⟨α, seq, β⟩
  simp [coreRel, coreRel₀, D.equivL_eq_equivL₀_of_lam_zero hlam,
    D.equivR_eq_equivR₀_of_lam_zero hlam]

lemma coreRel_injective {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    Function.Injective D.coreRel := by
  intro c₁ c₂ h
  have h1 : (D.basisJ ([], c₁, [])).1.1 = D.coreRel c₁ := by
    rw [D.basisJ_apply]
    simp [coreBasisEl, evalWord_nil, map_one, one_mul, mul_one]
  have h2 : (D.basisJ ([], c₂, [])).1.1 = D.coreRel c₂ := by
    rw [D.basisJ_apply]
    simp [coreBasisEl, evalWord_nil, map_one, one_mul, mul_one]
  have hb : D.basisJ ([], c₁, []) = D.basisJ ([], c₂, []) :=
    Subtype.ext (Subtype.ext (h1.trans (h.trans h2.symm)))
  have hinj := D.basisJ.injective hb
  exact (Prod.mk.inj (Prod.mk.inj hinj).2).1

lemma coreRel_inrCount {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (c : D.CoreIdx) :
    gradeProj inrCount 1 (D.coreRel c) = D.coreRel c := by
  have h1 : (D.basisJ ([], c, [])).1.1 = D.coreRel c := by
    rw [D.basisJ_apply]
    simp [coreBasisEl, evalWord_nil, map_one, one_mul, mul_one]
  rw [← h1, ← mem_M_sub_iff]
  exact (D.basisJ ([], c, [])).1.2

lemma coreRel_wtPart_wtA {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (c : D.CoreIdx) :
    wtDeg (wtA d_tape) (D.coreRel c) = d_tape * c.2.1.length + 2 * d_tape + 1 ∧
      wtPart (wtA d_tape) (d_tape * c.2.1.length + 2 * d_tape + 1) (D.coreRel c) =
        D.coreRel₀ c := by
  rcases c with ⟨α, seq, β⟩
  dsimp only
  let N := d_tape * seq.length + 2 * d_tape + 1
  have hN1 : (d_tape + 1) + d_tape * (seq.map D.mixR ++ [D.pureR β]).length = N := by
    simp only [List.length_append, List.length_map, List.length_singleton, N]
    ring
  have hN2 : d_tape * ([D.pureL α] ++ seq.map D.mixL).length + (d_tape + 1) = N := by
    simp only [List.length_append, List.length_map, List.length_singleton, N]
    ring
  have hN3 : ∀ j : Fin seq.length,
      (d_tape * ([D.pureL α] ++ (seq.map D.mixL).take j.1).length + (d_tape + 1)) +
        d_tape * ((seq.map D.mixR).drop (j.1 + 1) ++ [D.pureR β]).length = N := by
    intro j
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
      List.length_drop, List.length_map, N]
    have hj : j.1 < seq.length := j.2
    have hmin : min j.1 seq.length = j.1 := min_eq_left (le_of_lt hj)
    rw [hmin]
    have hsplit : j.1 + 1 + (seq.length - (j.1 + 1)) = seq.length := by omega
    calc
      d_tape * (0 + 1 + j.1) + (d_tape + 1) + d_tape * (seq.length - (j.1 + 1) + (0 + 1))
          = d_tape * (j.1 + 1 + (seq.length - (j.1 + 1))) + 2 * d_tape + 1 := by ring
      _ = d_tape * seq.length + 2 * d_tape + 1 := by rw [hsplit]
  have hdeg1 : wtDeg (wtA d_tape)
      (FreeAlgebra.ι K (Sum.inr (Sum.inl α) : X ⊕ D.RuleIdx) *
        D.embedTapeA (D.equivR (evalWord (seq.map D.mixR ++ [D.pureR β])))) ≤ N := by
    rw [← hN1]
    exact (wtDeg_mul_le (wtA_append d_tape) _ _).trans
      (Nat.add_le_add (wtDeg_wtA_ι_inr d_tape _)
        (wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bR D.cR d_tape _))
  have hdeg2 : wtDeg (wtA d_tape)
      (D.embedTapeA (D.equivL (evalWord ([D.pureL α] ++ seq.map D.mixL))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β)) : X ⊕ D.RuleIdx)) ≤ N := by
    rw [← hN2]
    exact (wtDeg_mul_le (wtA_append d_tape) _ _).trans
      (Nat.add_le_add (wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bL D.cL d_tape _)
        (wtDeg_wtA_ι_inr d_tape _))
  have hdeg3 : ∀ j : Fin seq.length, wtDeg (wtA d_tape)
      (D.embedTapeA (D.equivL (evalWord ([D.pureL α] ++ (seq.map D.mixL).take j.1))) *
        FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr seq[j])) : X ⊕ D.RuleIdx) *
        D.embedTapeA (D.equivR (evalWord ((seq.map D.mixR).drop (j.1 + 1) ++ [D.pureR β])))) ≤ N := by
    intro j
    rw [← hN3 j]
    refine (wtDeg_mul_le (wtA_append d_tape) _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (wtDeg_mul_le (wtA_append d_tape) _ _).trans
        (Nat.add_le_add (wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bL D.cL d_tape _)
          (wtDeg_wtA_ι_inr d_tape _))
    · exact wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bR D.cR d_tape _
  have hdeg_le : wtDeg (wtA d_tape) (D.coreRel (α, seq, β)) ≤ N := by
    dsimp only [coreRel]
    refine (wtDeg_add_le (wtA d_tape) _ _).trans (max_le
      ((wtDeg_sub_le (wtA d_tape) _ _).trans (max_le hdeg1 hdeg2))
      (wtDeg_sum_le (wtA d_tape) _ _ N fun j _ => ?_))
    simpa [List.map_take, List.map_drop] using hdeg3 j
  have hpart : wtPart (wtA d_tape) N (D.coreRel (α, seq, β)) = D.coreRel₀ (α, seq, β) := by
    dsimp only [coreRel, coreRel₀, OneMarkerDecomp.equivL, OneMarkerDecomp.equivR,
      OneMarkerDecomp.equivL₀, OneMarkerDecomp.equivR₀]
    rw [map_add, map_sub, wtPart_sum]
    congr 1
    · congr 1
      · rw [← hN1, wtPart_mul_top (wtA_append d_tape) (wtDeg_wtA_ι_inr d_tape _)
          (wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bR D.cR d_tape _),
          wtPart_ι_inr_wtA, wtPart_wtA_embedTapeA_affineBasisEquiv D D.bR D.cR hd _]
      · rw [← hN2, wtPart_mul_top (wtA_append d_tape)
          (wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bL D.cL d_tape _) (wtDeg_wtA_ι_inr d_tape _),
          wtPart_ι_inr_wtA, wtPart_wtA_embedTapeA_affineBasisEquiv D D.bL D.cL hd _]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hN3 j]
      have hleft_deg : wtDeg (wtA d_tape)
          (D.embedTapeA (affineBasisEquiv D.bL D.cL
              (evalWord ([D.pureL α] ++ List.map D.mixL (List.take j.1 seq)))) *
            FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inr seq[j])) : X ⊕ D.RuleIdx)) ≤
          d_tape * ([D.pureL α] ++ (seq.map D.mixL).take j.1).length + (d_tape + 1) := by
        have h_len : ([D.pureL α] ++ (seq.map D.mixL).take j.1).length =
            ([D.pureL α] ++ List.map D.mixL (List.take j.1 seq)).length := by
          simp [List.map_take]
        rw [h_len]
        exact (wtDeg_mul_le (wtA_append d_tape) _ _).trans
          (Nat.add_le_add (wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bL D.cL d_tape
              ([D.pureL α] ++ List.map D.mixL (List.take j.1 seq)))
            (wtDeg_wtA_ι_inr d_tape _))
      have hright_deg : wtDeg (wtA d_tape)
          (D.embedTapeA (affineBasisEquiv D.bR D.cR
            (evalWord (List.map D.mixR (List.drop (j.1 + 1) seq) ++ [D.pureR β])))) ≤
          d_tape * ((seq.map D.mixR).drop (j.1 + 1) ++ [D.pureR β]).length := by
        have h_len : ((seq.map D.mixR).drop (j.1 + 1) ++ [D.pureR β]).length =
            (List.map D.mixR (List.drop (j.1 + 1) seq) ++ [D.pureR β]).length := by
          simp [List.map_drop]
        rw [h_len]
        exact wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bR D.cR d_tape
          (List.map D.mixR (List.drop (j.1 + 1) seq) ++ [D.pureR β])
      have hleft0 : wtDeg (wtA d_tape)
          (D.embedTapeA (affineBasisEquiv D.bL D.cL
            (evalWord ([D.pureL α] ++ List.map D.mixL (List.take j.1 seq))))) ≤
          d_tape * ([D.pureL α] ++ (seq.map D.mixL).take j.1).length := by
        have h_len : ([D.pureL α] ++ (seq.map D.mixL).take j.1).length =
            ([D.pureL α] ++ List.map D.mixL (List.take j.1 seq)).length := by
          simp [List.map_take]
        rw [h_len]
        exact wtDeg_wtA_embedTapeA_affineBasisEquiv_le D D.bL D.cL d_tape
          ([D.pureL α] ++ List.map D.mixL (List.take j.1 seq))
      rw [wtPart_mul_top (wtA_append d_tape) hleft_deg hright_deg,
        wtPart_mul_top (wtA_append d_tape) hleft0 (wtDeg_wtA_ι_inr d_tape _),
        wtPart_ι_inr_wtA]
      congr 1
      · congr 1
        simpa [List.map_take] using
          wtPart_wtA_embedTapeA_affineBasisEquiv D D.bL D.cL hd
            ([D.pureL α] ++ List.map D.mixL (List.take j.1 seq))
      · simpa [List.map_drop] using
          wtPart_wtA_embedTapeA_affineBasisEquiv D D.bR D.cR hd
            (List.map D.mixR (List.drop (j.1 + 1) seq) ++ [D.pureR β])
  have hne0 : D.coreRel₀ (α, seq, β) ≠ 0 := by
    have h0 : (D.basisJ₀ ([], (α, seq, β), [])).1.1 = D.coreRel₀ (α, seq, β) := by
      rw [D.basisJ₀_apply]
      simp [coreBasis₀El, evalWord_nil, map_one, one_mul, mul_one]
    intro hz
    apply D.basisJ₀.ne_zero ([], (α, seq, β), [])
    exact Subtype.ext (Subtype.ext (h0.trans hz))
  have hdeg_ge : N ≤ wtDeg (wtA d_tape) (D.coreRel (α, seq, β)) := by
    by_contra hlt
    have h0 : wtPart (wtA d_tape) N (D.coreRel (α, seq, β)) = 0 :=
      wtPart_eq_zero_of_lt (Nat.lt_of_not_ge hlt)
    rw [hpart] at h0
    exact hne0 h0
  exact ⟨le_antisymm hdeg_le hdeg_ge, hpart⟩

end OneMarkerDecomp

lemma markerZ_notMem_oneMarkerSubalgebra {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    markerZ K X ∉ oneMarkerSubalgebra W lam := by
  intro hz
  have h1 : ∃ f : FreeAlgebra K (X ⊕ D.RuleIdx), D.evalAdapted f = markerZ K X := by
    have hz' : markerZ K X ∈ D.evalAdapted.range := by
      rwa [← D.oneMarkerSubalgebra_eq_range_evalAdapted]
    exact hz'
  rcases h1 with ⟨f, hf⟩
  have hf1_M : gradeProj inrCount 1 f ∈ M_sub K X D.RuleIdx := by
    rw [mem_M_sub_iff]
    exact gradeProj_idem _ _ _
  have hz_U : markerZ K X ∈ D.U_sub := by
    refine Submodule.mem_map.mpr ⟨gradeProj inrCount 1 f, hf1_M, ?_⟩
    change D.evalAdapted (gradeProj inrCount 1 f) = markerZ K X
    rw [← D.gradeProj_inrCount_evalAdapted, hf]
    exact gradeProj_eq_self_of_forall fun w hw => by
      dsimp only [markerZ] at hw
      rw [coeff_ι] at hw
      split_ifs at hw with heq
      · subst heq; simp
      · exact absurd rfl hw
  have hdeg_z : wtDeg (wtB 1) (markerZ K X) ≤ 1 := by
    rw [wtDeg_le_iff]
    intro w hw
    dsimp only [markerZ]
    rw [coeff_ι]
    split_ifs with heq
    · exfalso
      rw [heq] at hw
      simp [wtB, genWtB] at hw
    · rfl
  have hz_U0 : wtPart (wtB 1) 1 (markerZ K X) ∈ D.U₀_sub :=
    (D.evalAdapted_strict one_pos hz_U hdeg_z).2
  have hz_part : wtPart (wtB 1) 1 (markerZ K X) = markerZ K X :=
    wtPart_eq_self_of_wtDeg_le fun w hw => by
      dsimp only [markerZ] at hw
      rw [coeff_ι] at hw
      split_ifs at hw with heq
      · subst heq; simp [wtB, genWtB]
      · exact absurd rfl hw
  rw [hz_part] at hz_U0
  rcases Submodule.mem_map.mp hz_U0 with ⟨x0, hx0M, hx0_eq⟩
  let xM : M_sub K X D.RuleIdx := ⟨x0, hx0M⟩
  have hrepr : D.evalAdapted₀ x0 =
      ∑ p ∈ (D.basisM₀.repr xM).support,
        D.basisM₀.repr xM p • D.evalAdapted₀ (D.basisM₀ p).1 := by
    have h := (D.basisM₀.linearCombination_repr xM).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    conv_lhs => change D.evalAdapted₀ xM.1; rw [h, AddSubmonoidClass.coe_finsetSum, map_sum]
    simp [SetLike.val_smul, map_smul]
  have hpart0 : wtPart (wtB 1) 1 (D.evalAdapted₀ x0) = 0 := by
    rw [hrepr, wtPart_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [wtPart_smul, D.evalAdapted₀_basisM₀]
    have hlt_bn : ∀ (u : List D.LIdx) (v : List D.RIdx), 1 ≤ u.length + v.length →
        wtPart (wtB 1) 1 (D.basisN₀ (u, v)).1 = 0 := fun u v huv => by
      have hne : (1 : ℕ) ≠ 1 * (u.length + v.length) + 1 := by omega
      rw [← (D.wtDeg_wtB_basisN₀ one_pos u v).2]
      exact gradeProj_gradeProj_ne (K := K) (wtB 1) hne (D.basisN₀ (u, v)).1
    rcases p with ⟨u, α | β | i, v⟩
    · rw [hlt_bn _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
        smul_zero]
    · rw [hlt_bn _ _ (by simp only [List.length_cons]; omega), smul_zero]
    · rw [map_sub,
        hlt_bn _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
        hlt_bn _ _ (by simp only [List.length_cons]; omega), sub_self, smul_zero]
  have hz0 : markerZ K X = 0 := by
    rw [← hz_part, ← hx0_eq]
    exact hpart0
  have hcoeff := congrArg (coeff [Sum.inr ()]) hz0
  rw [markerZ, coeff_ι, ite_eq_left rfl, coeff_zero] at hcoeff
  exact one_ne_zero hcoeff

theorem oneMarker_isFreeAlg_iff.{u, v, w} {K : Type u} {X : Type v}
    [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    IsFreeAlgSubalgebra.{u, v, w} (oneMarkerSubalgebra W lam) ↔ D.a * D.b = 0 := by
  constructor
  · intro hfree
    by_contra hne
    have hpos : 0 < D.a * D.b := Nat.pos_of_ne_zero hne
    have ha : 0 < D.a := (Nat.pos_of_mul_pos_right hpos)
    have hb : 0 < D.b := (Nat.pos_of_mul_pos_left hpos)
    let α : Fin D.a := ⟨0, ha⟩
    let β : Fin D.b := ⟨0, hb⟩
    let v : FreeAlgebra K (X ⊕ Unit) := embedTape (D.equivL (FreeAlgebra.ι K (D.pureL α)))
    let t : FreeAlgebra K (X ⊕ Unit) := embedTape (D.equivR (FreeAlgebra.ι K (D.pureR β)))
    have hv_mem : v ∈ oneMarkerSubalgebra W lam := by
      dsimp only [v]
      rw [← D.evalAdapted_embedTapeA]
      exact D.evalAdapted_mem_oneMarkerSubalgebra _
    have ht_mem : t ∈ oneMarkerSubalgebra W lam := by
      dsimp only [t]
      rw [← D.evalAdapted_embedTapeA]
      exact D.evalAdapted_mem_oneMarkerSubalgebra _
    have hv0 : v ≠ 0 := by
      intro hvz
      have h1 : D.equivL (FreeAlgebra.ι K (D.pureL α)) = 0 :=
        embedTape_injective (hvz.trans (map_zero _).symm)
      have h2 : (FreeAlgebra.ι K (D.pureL α) : FreeAlgebra K D.LIdx) = 0 :=
        D.equivL.injective (h1.trans (map_zero _).symm)
      have h3 := congrArg (coeff [D.pureL α]) h2
      rw [coeff_ι, ite_eq_left rfl, coeff_zero] at h3
      exact one_ne_zero h3
    have ht0 : t ≠ 0 := by
      intro htz
      have h1 : D.equivR (FreeAlgebra.ι K (D.pureR β)) = 0 :=
        embedTape_injective (htz.trans (map_zero _).symm)
      have h2 : (FreeAlgebra.ι K (D.pureR β) : FreeAlgebra K D.RIdx) = 0 :=
        D.equivR.injective (h1.trans (map_zero _).symm)
      have h3 := congrArg (coeff [D.pureR β]) h2
      rw [coeff_ι, ite_eq_left rfl, coeff_zero] at h3
      exact one_ne_zero h3
    have hvz : v * markerZ K X ∈ oneMarkerSubalgebra W lam := by
      have heq : v * markerZ K X = D.evalAdapted (FreeAlgebra.ι K (Sum.inr (Sum.inl α))) :=
        (D.evalAdapted_inr_inl α).symm
      rw [heq]
      exact D.evalAdapted_mem_oneMarkerSubalgebra _
    have hzt : markerZ K X * t ∈ oneMarkerSubalgebra W lam := by
      have heq : markerZ K X * t =
          D.evalAdapted (FreeAlgebra.ι K (Sum.inr (Sum.inr (Sum.inl β)))) :=
        (D.evalAdapted_inr_inr_inl β).symm
      rw [heq]
      exact D.evalAdapted_mem_oneMarkerSubalgebra _
    exact markerZ_notMem_oneMarkerSubalgebra D
      (kolotov_anti_ideal (oneMarkerSubalgebra W lam) hfree hv_mem ht_mem hv0 ht0
        (markerZ K X) hvz hzt)
  · intro hab
    have : IsEmpty D.CoreIdx := by
      rcases Nat.mul_eq_zero.mp hab with ha0 | hb0
      · exact ⟨fun c => by have := c.1.2; omega⟩
      · exact ⟨fun c => by have := c.2.2.2; omega⟩
    have hsp_empty : TwoSidedIdeal.span (∅ : Set (FreeAlgebra K (X ⊕ D.RuleIdx))) = ⊥ :=
      le_bot_iff.mp (TwoSidedIdeal.span_le.mpr (by simp))
    have hker : TwoSidedIdeal.ker D.evalAdapted.toRingHom = ⊥ := by
      rw [D.ker_evalAdapted_eq_span_coreRel, Set.range_eq_empty, hsp_empty]
    have hinj : Function.Injective D.evalAdapted := by
      intro f₁ f₂ h
      have hmem : f₁ - f₂ ∈ TwoSidedIdeal.ker D.evalAdapted.toRingHom := by
        rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, h, sub_self]
      rw [hker, TwoSidedIdeal.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    have hsurj : Function.Surjective
        (D.evalAdapted.codRestrict (oneMarkerSubalgebra W lam)
          D.evalAdapted_mem_oneMarkerSubalgebra) := by
      rintro ⟨y, hy⟩
      rw [D.oneMarkerSubalgebra_eq_range_evalAdapted] at hy
      rcases hy with ⟨f, rfl⟩
      exact ⟨f, rfl⟩
    have hinj' : Function.Injective
        (D.evalAdapted.codRestrict (oneMarkerSubalgebra W lam)
          D.evalAdapted_mem_oneMarkerSubalgebra) := fun f₁ f₂ h =>
      hinj (congrArg Subtype.val h)
    let e₁ : FreeAlgebra K (X ⊕ D.RuleIdx) ≃ₐ[K] oneMarkerSubalgebra W lam :=
      AlgEquiv.ofBijective _ ⟨hinj', hsurj⟩
    let eqFin : (X ⊕ D.RuleIdx) ≃ ULift.{w} (Fin (Fintype.card (X ⊕ D.RuleIdx))) :=
      (Fintype.equivFin (X ⊕ D.RuleIdx)).trans Equiv.ulift.symm
    let e₂ : oneMarkerSubalgebra W lam ≃ₐ[K]
        FreeAlgebra K (ULift.{w} (Fin (Fintype.card (X ⊕ D.RuleIdx)))) :=
      e₁.symm.trans (freeAlgebraCongr eqFin)
    exact ⟨ULift.{w} (Fin (Fintype.card (X ⊕ D.RuleIdx))), ⟨e₂⟩⟩

theorem oneMarker_isFree_iff {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    IsFreeFinAlgSubalgebra (oneMarkerSubalgebra W lam) ↔ D.a * D.b = 0 := by
  let Y := (Set.range fun x : X => FreeAlgebra.ι K (Sum.inl x : X ⊕ Unit)) ∪
    Set.range fun j : D.RuleIdx => (D.ruleBasis j).1 + lam (D.ruleBasis j) • markerZ K X
  have hY : oneMarkerSubalgebra W lam = Algebra.adjoin K Y :=
    oneMarkerSubalgebra_eq_adjoin_basis W lam D.ruleBasis
  have hY_fin : Y.Finite := (Set.finite_range _).union (Set.finite_range _)
  rw [hY, ← isFreeAlgSubalgebra_iff_exists_fin_basis.{_, _, 0} Y hY_fin, ← hY]
  exact oneMarker_isFreeAlg_iff.{_, _, 0} D

theorem oneMarker_isFreeRing_iff.{u, v, w} {K : Type u} {X : Type v}
    [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    IsFreeRingSubalgebra.{u, v, w} (oneMarkerSubalgebra W lam) ↔ D.a * D.b = 0 := by
  rw [isFreeRingSubalgebra_iff_isFreeAlgSubalgebra]
  exact oneMarker_isFreeAlg_iff.{u, v, w} D

lemma card_coreIdx_length_eq (a m b k : ℕ) :
    Nat.card { c : Fin a × List (Fin m) × Fin b | c.2.1.length = k } = a * b * m ^ k := by
  let e : { c : Fin a × List (Fin m) × Fin b | c.2.1.length = k } ≃
      Fin a × Fin b × (Fin k → Fin m) :=
    { toFun := fun ⟨⟨α, seq, β⟩, h⟩ =>
        ⟨α, β, fun i => seq.get (Fin.cast h.symm i)⟩
      invFun := fun ⟨α, β, f⟩ =>
        ⟨(α, List.ofFn f, β), by simp⟩
      left_inv := fun ⟨⟨α, seq, β⟩, h⟩ => by
        apply Subtype.ext
        ext1
        · rfl
        · ext1
          · apply List.ext_getElem (by simpa using h.symm)
            intro i hi₁ hi₂
            simp
          · rfl
      right_inv := fun ⟨α, β, f⟩ => by
        ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, Nat.card_fin]
  ring

private lemma gradeProj_inrCount_eq_zero_of_lt {K A B : Type*} [CommSemiring K] {k : ℕ}
    {f : FreeAlgebra K (A ⊕ B)} (hf : polyDeg f < k) :
    gradeProj inrCount k f = 0 := by
  apply ext_coeff
  intro w
  rw [coeff_gradeProj, coeff_zero]
  split_ifs with h
  · exact coeff_eq_zero_of_polyDeg_lt (lt_of_lt_of_le hf (h ▸ inrCount_le_length w))
  · rfl

private lemma sum_gradeProj_inrCount_add_two {K A B : Type*} [CommSemiring K]
    (f : FreeAlgebra K (A ⊕ B)) :
    ∑ k ∈ Finset.range (polyDeg f + 2), gradeProj inrCount k f = f := by
  rw [Finset.sum_range_succ, gradeProj_inrCount_eq_zero_of_lt (by omega), add_zero]
  exact sum_gradeProj inrCount_le_length f

private lemma gradeProj_inrCount_one_mul_of_zero_right {K A B : Type*} [CommSemiring K]
    (a y : FreeAlgebra K (A ⊕ B)) (hy0 : gradeProj inrCount 0 y = 0) :
    gradeProj inrCount 1 (a * y) = gradeProj inrCount 0 a * gradeProj inrCount 1 y := by
  conv_lhs => rw [← sum_gradeProj_inrCount_add_two a, ← sum_gradeProj_inrCount_add_two y,
    Finset.sum_mul]
  rw [map_sum]
  have hrow : ∀ i ∈ Finset.range (polyDeg a + 2),
      gradeProj inrCount 1 (gradeProj inrCount i a *
        ∑ j ∈ Finset.range (polyDeg y + 2), gradeProj inrCount j y) =
      if i = 0 then gradeProj inrCount 0 a * gradeProj inrCount 1 y else 0 := by
    intro i _
    rw [Finset.mul_sum, map_sum]
    have hterm : ∀ j ∈ Finset.range (polyDeg y + 2),
        gradeProj inrCount 1 (gradeProj inrCount i a * gradeProj inrCount j y) =
        if i = 0 ∧ j = 1 then gradeProj inrCount 0 a * gradeProj inrCount 1 y else 0 := by
      intro j _
      have hmul : gradeProj inrCount (i + j) (gradeProj inrCount i a * gradeProj inrCount j y) =
          gradeProj inrCount i a * gradeProj inrCount j y :=
        gradeProj_mul_of_add inrCount_append (gradeProj_idem _ _ _) (gradeProj_idem _ _ _)
      by_cases hij : i = 0 ∧ j = 1
      · rcases hij with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩]
        simpa using hmul
      · rw [ite_eq_right hij]
        by_cases hsum : i + j = 1
        · have hij' : i = 1 ∧ j = 0 := by omega
          rw [hij'.2, hy0, mul_zero, map_zero]
        · rw [← hmul, gradeProj_gradeProj_ne _ (Ne.symm hsum)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl, Finset.sum_eq_single 1]
      · simp
      · intro j _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hi h.1)
  rw [Finset.sum_congr rfl hrow, Finset.sum_eq_single 0]
  · simp
  · intro i _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma gradeProj_inrCount_one_mul_of_zero_left {K A B : Type*} [CommSemiring K]
    (y b : FreeAlgebra K (A ⊕ B)) (hy0 : gradeProj inrCount 0 y = 0) :
    gradeProj inrCount 1 (y * b) = gradeProj inrCount 1 y * gradeProj inrCount 0 b := by
  conv_lhs => rw [← sum_gradeProj_inrCount_add_two y, ← sum_gradeProj_inrCount_add_two b,
    Finset.sum_mul]
  rw [map_sum]
  have hrow : ∀ i ∈ Finset.range (polyDeg y + 2),
      gradeProj inrCount 1 (gradeProj inrCount i y *
        ∑ j ∈ Finset.range (polyDeg b + 2), gradeProj inrCount j b) =
      if i = 1 then gradeProj inrCount 1 y * gradeProj inrCount 0 b else 0 := by
    intro i _
    rw [Finset.mul_sum, map_sum]
    have hterm : ∀ j ∈ Finset.range (polyDeg b + 2),
        gradeProj inrCount 1 (gradeProj inrCount i y * gradeProj inrCount j b) =
        if i = 1 ∧ j = 0 then gradeProj inrCount 1 y * gradeProj inrCount 0 b else 0 := by
      intro j _
      have hmul : gradeProj inrCount (i + j) (gradeProj inrCount i y * gradeProj inrCount j b) =
          gradeProj inrCount i y * gradeProj inrCount j b :=
        gradeProj_mul_of_add inrCount_append (gradeProj_idem _ _ _) (gradeProj_idem _ _ _)
      by_cases hij : i = 1 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩]
        simpa using hmul
      · rw [ite_eq_right hij]
        by_cases hsum : i + j = 1
        · have hij' : i = 0 ∧ j = 1 := by omega
          rw [hij'.1, hy0, zero_mul, map_zero]
        · rw [← hmul, gradeProj_gradeProj_ne _ (Ne.symm hsum)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hi : i = 1
    · subst hi
      rw [ite_eq_left rfl, Finset.sum_eq_single 0]
      · simp
      · intro j _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hi h.1)
  rw [Finset.sum_congr rfl hrow, Finset.sum_eq_single 1]
  · simp
  · intro i _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma twoSidedIdeal_comap_ker_algEquiv {K A B R : Type*} [CommRing K]
    [Ring R] [Algebra K R]
    (eA : FreeAlgebra K A →ₐ[K] R) (eB : FreeAlgebra K B →ₐ[K] R)
    (Ψ : FreeAlgebra K A ≃ₐ[K] FreeAlgebra K B)
    (hcomp : eB.comp Ψ.toAlgHom = eA)
    (S : Set (FreeAlgebra K A))
    (hkerA : TwoSidedIdeal.ker eA.toRingHom = TwoSidedIdeal.span S) :
    TwoSidedIdeal.ker eB.toRingHom = TwoSidedIdeal.span (Ψ '' S) := by
  let Ipull : TwoSidedIdeal (FreeAlgebra K A) :=
    TwoSidedIdeal.mk' { f : FreeAlgebra K A | Ψ f ∈ TwoSidedIdeal.span (Ψ '' S) }
      (by
        change Ψ 0 ∈ TwoSidedIdeal.span (Ψ '' S)
        rw [map_zero]
        exact (TwoSidedIdeal.span (Ψ '' S)).zero_mem)
      (fun {x y} hx hy => by
        change Ψ (x + y) ∈ TwoSidedIdeal.span (Ψ '' S)
        rw [map_add]
        exact (TwoSidedIdeal.span (Ψ '' S)).add_mem hx hy)
      (fun {x} hx => by
        change Ψ (-x) ∈ TwoSidedIdeal.span (Ψ '' S)
        rw [map_neg]
        exact (TwoSidedIdeal.span (Ψ '' S)).neg_mem hx)
      (fun {x y} hy => by
        change Ψ (x * y) ∈ TwoSidedIdeal.span (Ψ '' S)
        rw [map_mul]
        exact (TwoSidedIdeal.span (Ψ '' S)).mul_mem_left _ _ hy)
      (fun {x y} hx => by
        change Ψ (x * y) ∈ TwoSidedIdeal.span (Ψ '' S)
        rw [map_mul]
        exact (TwoSidedIdeal.span (Ψ '' S)).mul_mem_right _ _ hx)
  apply le_antisymm
  · intro f hf
    rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
    have hfA : Ψ.symm f ∈ TwoSidedIdeal.ker eA.toRingHom := by
      rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hc := congrArg (fun φ : FreeAlgebra K A →ₐ[K] R => φ (Ψ.symm f)) hcomp
      have heq : eB (Ψ (Ψ.symm f)) = eA (Ψ.symm f) := hc
      rw [Ψ.apply_symm_apply, hf] at heq
      exact heq.symm
    have hspA : TwoSidedIdeal.ker eA.toRingHom ≤ Ipull := by
      rw [hkerA, TwoSidedIdeal.span_le]
      intro s hs
      have hs' : Ψ s ∈ TwoSidedIdeal.span (Ψ '' S) :=
        TwoSidedIdeal.subset_span (Set.mem_image_of_mem Ψ hs)
      simpa [Ipull] using hs'
    have hmem : Ψ (Ψ.symm f) ∈ TwoSidedIdeal.span (Ψ '' S) := by
      simpa [Ipull] using hspA hfA
    simpa using hmem
  · rw [TwoSidedIdeal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hfA : f ∈ TwoSidedIdeal.ker eA.toRingHom := hkerA ▸ TwoSidedIdeal.subset_span hf
    rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hfA
    have hc := congrArg (fun φ : FreeAlgebra K A →ₐ[K] R => φ f) hcomp
    simpa using hc.trans hfA

private lemma oneMarker_ker_gradeProj_inrCount_eq {K X ι : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W)
    {g : FreeAlgebra K (X ⊕ ι)}
    (hg : g ∈ TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom) :
    gradeProj inrCount 0 g = 0 ∧
      gradeProj inrCount 1 g ∈ TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom := by
  let Ψ := D.markerBasisChangeEquiv bW
  have hcomp := D.oneMarkerDisplayedEval_comp_markerBasisChangeEquiv bW
  rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hg
  have hg' : D.evalAdapted (Ψ.symm g) = 0 := by
    have hg0 : ((oneMarkerDisplayedEval W lam bW) (Ψ (Ψ.symm g))).1 = 0 := by
      rw [Ψ.apply_symm_apply]
      exact congrArg Subtype.val hg
    have hc := congrArg (fun φ : FreeAlgebra K (X ⊕ D.RuleIdx) →ₐ[K]
        oneMarkerSubalgebra W lam => (φ (Ψ.symm g)).1) hcomp
    exact hc.symm.trans hg0
  have h0' : D.evalAdapted (gradeProj inrCount 0 (Ψ.symm g)) = 0 := by
    rw [← D.gradeProj_inrCount_evalAdapted, hg', map_zero]
  obtain ⟨s, hs⟩ := exists_embedTapeA_of_inrCount_zero (gradeProj_idem inrCount 0 (Ψ.symm g))
  change D.embedTapeA s = gradeProj inrCount 0 (Ψ.symm g) at hs
  have hs0 : s = 0 := by
    apply embedTape_injective
    rw [← D.evalAdapted_embedTapeA s, hs, h0', map_zero]
  have hsymm0 : gradeProj inrCount 0 (Ψ.symm g) = 0 := by
    rw [← hs, hs0, map_zero]
  have hg0 : gradeProj inrCount 0 g = 0 := by
    have hgr := D.gradeProj_inrCount_markerBasisChangeEquiv bW 0 (Ψ.symm g)
    simpa [Ψ, hsymm0] using hgr
  have h1' : D.evalAdapted (gradeProj inrCount 1 (Ψ.symm g)) = 0 := by
    rw [← D.gradeProj_inrCount_evalAdapted, hg', map_zero]
  have hg1 : gradeProj inrCount 1 g ∈
      TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom := by
    rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hgr := D.gradeProj_inrCount_markerBasisChangeEquiv bW 1 (Ψ.symm g)
    have heq : gradeProj inrCount 1 g = Ψ (gradeProj inrCount 1 (Ψ.symm g)) := by
      simpa [Ψ] using hgr
    rw [heq]
    have hc := congrArg (fun φ : FreeAlgebra K (X ⊕ D.RuleIdx) →ₐ[K]
        oneMarkerSubalgebra W lam => (φ (gradeProj inrCount 1 (Ψ.symm g))).1) hcomp
    apply Subtype.ext
    exact hc.trans h1'
  exact ⟨hg0, hg1⟩

noncomputable def oneMarkerDisplayedJ {K X ι : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K)
    (bW : Module.Basis ι K W) : Submodule K (M_sub K X ι) :=
  ((oneMarkerDisplayedEval W lam bW).toLinearMap.comp (M_sub K X ι).subtype).ker

noncomputable def oneMarkerDisplayedBimod {K X ι : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K)
    (bW : Module.Basis ι K W) : Submodule K (oneMarkerDisplayedJ W lam bW) :=
  Submodule.span K { j : oneMarkerDisplayedJ W lam bW |
    ∃ s ∈ OneMarkerDecomp.tapeAugSubmodule K X ι,
      ∃ j₀ : oneMarkerDisplayedJ W lam bW, j.1.1 = s * j₀.1.1 ∨ j.1.1 = j₀.1.1 * s }

noncomputable instance instAddCommGroupOneMarkerDisplayedJ {K X ι : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (X ⊕ Unit))) (lam : W →ₗ[K] K)
    (bW : Module.Basis ι K W) : AddCommGroup ↥(oneMarkerDisplayedJ W lam bW) :=
  Submodule.addCommGroup _

private noncomputable def bimoduleQuotientEquivTransport {K X ι : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W) :
    (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) ≃ₗ[K]
      D.CoreIdx →₀ K := by
  let Ψ := D.markerBasisChangeEquiv bW
  have hcomp := D.oneMarkerDisplayedEval_comp_markerBasisChangeEquiv bW
  have hM_fwd : ∀ x : M_sub K X D.RuleIdx, Ψ x.1 ∈ M_sub K X ι := fun x => by
    rw [mem_M_sub_iff, D.gradeProj_inrCount_markerBasisChangeEquiv bW]
    rw [(mem_M_sub_iff x.1).mp x.2]
  have hM_bwd : ∀ y : M_sub K X ι, Ψ.symm y.1 ∈ M_sub K X D.RuleIdx := fun y => by
    rw [mem_M_sub_iff]
    apply Ψ.injective
    rw [← D.gradeProj_inrCount_markerBasisChangeEquiv bW, Ψ.apply_symm_apply]
    exact (mem_M_sub_iff y.1).mp y.2
  have hJ_fwd : ∀ j : D.J_sub, (⟨Ψ j.1.1, hM_fwd j.1⟩ : M_sub K X ι) ∈
      oneMarkerDisplayedJ W lam bW := fun j => by
    dsimp only [oneMarkerDisplayedJ]
    rw [LinearMap.mem_ker]
    have hc := congrArg (fun φ : FreeAlgebra K (X ⊕ D.RuleIdx) →ₐ[K]
        oneMarkerSubalgebra W lam => (φ j.1.1).1) hcomp
    apply Subtype.ext
    have hj : D.evalAdapted j.1.1 = 0 := j.2
    exact hc.trans hj
  have hJ_bwd : ∀ j : oneMarkerDisplayedJ W lam bW,
      (⟨Ψ.symm j.1.1, hM_bwd j.1⟩ : M_sub K X D.RuleIdx) ∈ D.J_sub := fun j => by
    rw [OneMarkerDecomp.J_sub, LinearMap.mem_ker]
    have hc := congrArg (fun φ : FreeAlgebra K (X ⊕ D.RuleIdx) →ₐ[K]
        oneMarkerSubalgebra W lam => (φ (Ψ.symm j.1.1)).1) hcomp
    have hj : ((oneMarkerDisplayedEval W lam bW) (Ψ (Ψ.symm j.1.1))).1 = 0 := by
      rw [Ψ.apply_symm_apply]
      exact congrArg Subtype.val j.2
    exact hc.symm.trans hj
  let eJ : D.J_sub ≃ₗ[K] oneMarkerDisplayedJ W lam bW :=
    { toFun := fun j => ⟨⟨Ψ j.1.1, hM_fwd j.1⟩, hJ_fwd j⟩
      invFun := fun j => ⟨⟨Ψ.symm j.1.1, hM_bwd j.1⟩, hJ_bwd j⟩
      map_add' := fun j₁ j₂ => by apply Subtype.ext; apply Subtype.ext; simp [map_add]
      map_smul' := fun c j => by apply Subtype.ext; apply Subtype.ext; simp [map_smul]
      left_inv := fun j => by apply Subtype.ext; apply Subtype.ext; simp [Ψ]
      right_inv := fun j => by apply Subtype.ext; apply Subtype.ext; simp [Ψ] }
  have hAug : ∀ s, s ∈ OneMarkerDecomp.tapeAugSubmodule K X D.RuleIdx ↔
      Ψ s ∈ OneMarkerDecomp.tapeAugSubmodule K X ι := fun s => by
    simp only [OneMarkerDecomp.tapeAugSubmodule, Submodule.mem_map, LinearMap.mem_ker,
      AlgHom.toLinearMap_apply]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (D.markerBasisChangeEquiv_embedTapeA bW t).symm⟩
    · rintro ⟨t, ht, hts⟩
      refine ⟨t, ht, Ψ.injective ?_⟩
      exact (D.markerBasisChangeEquiv_embedTapeA bW t).trans hts
  have hmap : D.bimodSubJ.map eJ.toLinearMap = oneMarkerDisplayedBimod W lam bW := by
    dsimp only [OneMarkerDecomp.bimodSubJ, oneMarkerDisplayedBimod]
    rw [Submodule.map_span]
    congr 1
    ext j
    constructor
    · rintro ⟨j', ⟨s, hs, j₀, hmul⟩, rfl⟩
      refine ⟨Ψ s, (hAug s).mp hs, eJ j₀, ?_⟩
      rcases hmul with h | h
      · left; change Ψ j'.1.1 = Ψ s * Ψ j₀.1.1; rw [h, map_mul]
      · right; change Ψ j'.1.1 = Ψ j₀.1.1 * Ψ s; rw [h, map_mul]
    · rintro ⟨s, hs, j₀, hmul⟩
      refine ⟨eJ.symm j, ⟨Ψ.symm s, (hAug (Ψ.symm s)).mpr (by simpa using hs), eJ.symm j₀, ?_⟩,
        eJ.apply_symm_apply j⟩
      rcases hmul with h | h
      · left; change Ψ.symm j.1.1 = Ψ.symm s * Ψ.symm j₀.1.1; rw [h, map_mul]
      · right; change Ψ.symm j.1.1 = Ψ.symm j₀.1.1 * Ψ.symm s; rw [h, map_mul]
  let _ : AddCommGroup ↥D.J_sub := Submodule.addCommGroup D.J_sub
  exact ((Submodule.Quotient.equiv D.bimodSubJ (oneMarkerDisplayedBimod W lam bW) eJ hmap).symm).trans
    D.bimoduleQuotientEquiv

private lemma bimod_quot_span_of_twoSidedIdeal_span {K X ι : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (bW : Module.Basis ι K W)
    (G : Set (FreeAlgebra K (X ⊕ ι)))
    (hG : TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span G) :
    ∃ (proj : G → (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW)),
      Submodule.span K (Set.range proj) = ⊤ := by
  let e := oneMarkerDisplayedEval W lam bW
  let Ψ := D.markerBasisChangeEquiv bW
  have hg_in_ker : ∀ g : G, g.1 ∈ TwoSidedIdeal.ker e.toRingHom := fun g =>
    hG ▸ TwoSidedIdeal.subset_span g.2
  let mkJ1 : ∀ x : FreeAlgebra K (X ⊕ ι),
      x ∈ TwoSidedIdeal.ker e.toRingHom → oneMarkerDisplayedJ W lam bW := fun x hx =>
    ⟨⟨gradeProj inrCount 1 x, (mem_M_sub_iff _).mpr (gradeProj_idem _ _ _)⟩, by
      dsimp only [oneMarkerDisplayedJ]
      rw [LinearMap.mem_ker]
      have h1 := (oneMarker_ker_gradeProj_inrCount_eq D bW hx).2
      rwa [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1⟩
  let proj : G → (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) := fun g =>
    Submodule.Quotient.mk (mkJ1 g.1 (hg_in_ker g))
  let S_quot := Submodule.span K (Set.range proj)
  have hmul_tape_left : ∀ (s₀ : FreeAlgebra K (X ⊕ ι)) (j₀ : oneMarkerDisplayedJ W lam bW),
      gradeProj inrCount 0 s₀ = s₀ →
      ∃ (c : K) (j₁ : oneMarkerDisplayedJ W lam bW), j₁.1.1 = s₀ * j₀.1.1 ∧
        (Submodule.Quotient.mk j₁ :
          ↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) =
          c • Submodule.Quotient.mk j₀ := by
    intro s₀ j₀ hs₀
    have hs₀' : gradeProj inrCount 0 (Ψ.symm s₀) = Ψ.symm s₀ := by
      apply Ψ.injective
      rw [← D.gradeProj_inrCount_markerBasisChangeEquiv bW, Ψ.apply_symm_apply, hs₀]
    obtain ⟨t, ht⟩ := exists_embedTapeA_of_inrCount_zero hs₀'
    let c : K := coeff ([] : List X) t
    let t' : FreeAlgebra K X := t - c • 1
    have ht'_aug : t' ∈ (augHom K X).toLinearMap.ker := by
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, map_one,
        augHom_eq_coeff_nil]
      simp [c]
    have hdecomp : s₀ = c • 1 + FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x)) t' := by
      have h1 : t = c • 1 + t' := by dsimp only [t']; abel
      have h2 := congrArg (fun u => Ψ (D.embedTapeA u)) h1
      change Ψ (D.embedTapeA t) = Ψ (D.embedTapeA (c • 1 + t')) at h2
      have hht : D.embedTapeA t = Ψ.symm s₀ := ht
      rw [hht, Ψ.apply_symm_apply, map_add D.embedTapeA, map_smul D.embedTapeA,
        map_one D.embedTapeA, map_add Ψ, map_smul Ψ, map_one Ψ,
        D.markerBasisChangeEquiv_embedTapeA bW t'] at h2
      exact h2
    have hM_mul : s₀ * j₀.1.1 ∈ M_sub K X ι := by
      rw [mem_M_sub_iff]
      exact gradeProj_mul_of_add inrCount_append hs₀ ((mem_M_sub_iff j₀.1.1).mp j₀.1.2)
    have hJ_mul : (⟨s₀ * j₀.1.1, hM_mul⟩ : M_sub K X ι) ∈ oneMarkerDisplayedJ W lam bW := by
      dsimp only [oneMarkerDisplayedJ]
      rw [LinearMap.mem_ker]
      change e (s₀ * j₀.1.1) = 0
      rw [map_mul]
      have hj₀ : e j₀.1.1 = 0 := j₀.2
      rw [hj₀, mul_zero]
    let j₁ : oneMarkerDisplayedJ W lam bW := ⟨⟨s₀ * j₀.1.1, hM_mul⟩, hJ_mul⟩
    refine ⟨c, j₁, rfl, ?_⟩
    have hdiff : j₁ - c • j₀ ∈ oneMarkerDisplayedBimod W lam bW := by
      refine Submodule.subset_span ?_
      refine ⟨FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x)) t',
        ⟨t', ht'_aug, rfl⟩, j₀, Or.inl ?_⟩
      change s₀ * j₀.1.1 - c • j₀.1.1 = _
      rw [hdecomp, add_mul, smul_mul_assoc, one_mul]
      abel
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact hdiff
  have hmul_tape_right : ∀ (j₀ : oneMarkerDisplayedJ W lam bW) (s₀ : FreeAlgebra K (X ⊕ ι)),
      gradeProj inrCount 0 s₀ = s₀ →
      ∃ (c : K) (j₁ : oneMarkerDisplayedJ W lam bW), j₁.1.1 = j₀.1.1 * s₀ ∧
        (Submodule.Quotient.mk j₁ :
          ↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) =
          c • Submodule.Quotient.mk j₀ := by
    intro j₀ s₀ hs₀
    have hs₀' : gradeProj inrCount 0 (Ψ.symm s₀) = Ψ.symm s₀ := by
      apply Ψ.injective
      rw [← D.gradeProj_inrCount_markerBasisChangeEquiv bW, Ψ.apply_symm_apply, hs₀]
    obtain ⟨t, ht⟩ := exists_embedTapeA_of_inrCount_zero hs₀'
    let c : K := coeff ([] : List X) t
    let t' : FreeAlgebra K X := t - c • 1
    have ht'_aug : t' ∈ (augHom K X).toLinearMap.ker := by
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, map_smul, map_one,
        augHom_eq_coeff_nil]
      simp [c]
    have hdecomp : s₀ = c • 1 + FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x)) t' := by
      have h1 : t = c • 1 + t' := by dsimp only [t']; abel
      have h2 := congrArg (fun u => Ψ (D.embedTapeA u)) h1
      change Ψ (D.embedTapeA t) = Ψ (D.embedTapeA (c • 1 + t')) at h2
      have hht : D.embedTapeA t = Ψ.symm s₀ := ht
      rw [hht, Ψ.apply_symm_apply, map_add D.embedTapeA, map_smul D.embedTapeA,
        map_one D.embedTapeA, map_add Ψ, map_smul Ψ, map_one Ψ,
        D.markerBasisChangeEquiv_embedTapeA bW t'] at h2
      exact h2
    have hM_mul : j₀.1.1 * s₀ ∈ M_sub K X ι := by
      rw [mem_M_sub_iff]
      simpa using gradeProj_mul_of_add inrCount_append ((mem_M_sub_iff j₀.1.1).mp j₀.1.2) hs₀
    have hJ_mul : (⟨j₀.1.1 * s₀, hM_mul⟩ : M_sub K X ι) ∈ oneMarkerDisplayedJ W lam bW := by
      dsimp only [oneMarkerDisplayedJ]
      rw [LinearMap.mem_ker]
      change e (j₀.1.1 * s₀) = 0
      rw [map_mul]
      have hj₀ : e j₀.1.1 = 0 := j₀.2
      rw [hj₀, zero_mul]
    let j₁ : oneMarkerDisplayedJ W lam bW := ⟨⟨j₀.1.1 * s₀, hM_mul⟩, hJ_mul⟩
    refine ⟨c, j₁, rfl, ?_⟩
    have hdiff : j₁ - c • j₀ ∈ oneMarkerDisplayedBimod W lam bW := by
      refine Submodule.subset_span ?_
      refine ⟨FreeAlgebra.lift K (fun x => FreeAlgebra.ι K (Sum.inl x)) t',
        ⟨t', ht'_aug, rfl⟩, j₀, Or.inr ?_⟩
      change j₀.1.1 * s₀ - c • j₀.1.1 = _
      rw [hdecomp, mul_add, mul_smul_comm, mul_one]
      abel
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact hdiff
  let I_sub : TwoSidedIdeal (FreeAlgebra K (X ⊕ ι)) :=
    TwoSidedIdeal.mk' { x : FreeAlgebra K (X ⊕ ι) |
        ∃ hx : x ∈ TwoSidedIdeal.ker e.toRingHom,
          Submodule.Quotient.mk (mkJ1 x hx) ∈ S_quot }
      ⟨(TwoSidedIdeal.ker e.toRingHom).zero_mem, by
        have hz : mkJ1 0 (TwoSidedIdeal.ker e.toRingHom).zero_mem = 0 := by
          apply Subtype.ext; apply Subtype.ext; exact map_zero _
        rw [hz, Submodule.Quotient.mk_zero]
        exact S_quot.zero_mem⟩
      (fun {x y} ⟨hx, hqx⟩ ⟨hy, hqy⟩ =>
        ⟨(TwoSidedIdeal.ker e.toRingHom).add_mem hx hy, by
          have heq : mkJ1 (x + y) ((TwoSidedIdeal.ker e.toRingHom).add_mem hx hy) =
              mkJ1 x hx + mkJ1 y hy := by
            apply Subtype.ext; apply Subtype.ext; exact map_add _ _ _
          rw [heq, Submodule.Quotient.mk_add]
          exact S_quot.add_mem hqx hqy⟩)
      (fun {x} ⟨hx, hqx⟩ =>
        ⟨(TwoSidedIdeal.ker e.toRingHom).neg_mem hx, by
          have heq : mkJ1 (-x) ((TwoSidedIdeal.ker e.toRingHom).neg_mem hx) = -mkJ1 x hx := by
            apply Subtype.ext; apply Subtype.ext; exact map_neg _ _
          rw [heq, Submodule.Quotient.mk_neg]
          exact S_quot.neg_mem hqx⟩)
      (fun {a y} ⟨hy, hqy⟩ =>
        ⟨(TwoSidedIdeal.ker e.toRingHom).mul_mem_left a y hy, by
          obtain ⟨c, j₁, hj₁_eq, hq_eq⟩ := hmul_tape_left (gradeProj inrCount 0 a) (mkJ1 y hy)
            (gradeProj_idem _ _ _)
          have heq : mkJ1 (a * y) ((TwoSidedIdeal.ker e.toRingHom).mul_mem_left a y hy) = j₁ := by
            apply Subtype.ext; apply Subtype.ext
            change gradeProj inrCount 1 (a * y) = j₁.1.1
            rw [hj₁_eq, gradeProj_inrCount_one_mul_of_zero_right a y
              (oneMarker_ker_gradeProj_inrCount_eq D bW hy).1]
          rw [heq, hq_eq]
          exact S_quot.smul_mem c hqy⟩)
      (fun {x b} ⟨hx, hqx⟩ =>
        ⟨(TwoSidedIdeal.ker e.toRingHom).mul_mem_right x b hx, by
          obtain ⟨c, j₁, hj₁_eq, hq_eq⟩ := hmul_tape_right (mkJ1 x hx) (gradeProj inrCount 0 b)
            (gradeProj_idem _ _ _)
          have heq : mkJ1 (x * b) ((TwoSidedIdeal.ker e.toRingHom).mul_mem_right x b hx) = j₁ := by
            apply Subtype.ext; apply Subtype.ext
            change gradeProj inrCount 1 (x * b) = j₁.1.1
            rw [hj₁_eq, gradeProj_inrCount_one_mul_of_zero_left x b
              (oneMarker_ker_gradeProj_inrCount_eq D bW hx).1]
          rw [heq, hq_eq]
          exact S_quot.smul_mem c hqx⟩)
  have hle : TwoSidedIdeal.ker e.toRingHom ≤ I_sub := by
    rw [hG, TwoSidedIdeal.span_le]
    intro g hg
    have hg_ker : g - 0 ∈ TwoSidedIdeal.ker e.toRingHom := by
      simpa using hg_in_ker ⟨g, hg⟩
    refine ⟨hg_ker, ?_⟩
    have heq_g : mkJ1 (g - 0) hg_ker = mkJ1 g (hg_in_ker ⟨g, hg⟩) := by
      apply Subtype.ext; apply Subtype.ext; simp [mkJ1]
    rw [heq_g]
    exact Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
  refine ⟨proj, eq_top_iff.mpr fun q _ => ?_⟩
  obtain ⟨j, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hj_ker : j.1.1 ∈ TwoSidedIdeal.ker e.toRingHom := by
    rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact j.2
  have hmem := hle hj_ker
  change ∃ hx : j.1.1 - 0 ∈ TwoSidedIdeal.ker e.toRingHom,
    Submodule.Quotient.mk (mkJ1 (j.1.1 - 0) hx) ∈ S_quot at hmem
  rcases hmem with ⟨hx, hq⟩
  have heq : mkJ1 (j.1.1 - 0) hx = j := by
    apply Subtype.ext; apply Subtype.ext
    change gradeProj inrCount 1 (j.1.1 - 0) = j.1.1
    rw [sub_zero]
    exact (mem_M_sub_iff j.1.1).mp j.1.2
  rwa [← heq]

theorem oneMarker_minimal_presentation {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    {q : ℕ} (bW : Module.Basis (Fin q) K W) :
    ∃ coreRel : (Fin D.a × List (Fin D.m) × Fin D.b) → FreeAlgebra K (X ⊕ Fin q),
      Function.Injective coreRel ∧
      TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom =
        TwoSidedIdeal.span (Set.range coreRel) ∧
      (∀ α seq β, wtDeg (wtA 1) (coreRel (α, seq, β)) = seq.length + 3) ∧
      (∀ c, gradeProj inrCount 1 (coreRel c) = coreRel c) ∧
      (lam = 0 → ∀ α seq β,
        wtPart (wtA 1) (seq.length + 3) (coreRel (α, seq, β)) = coreRel (α, seq, β)) ∧
      (∀ k : ℕ, Nat.card { c : Fin D.a × List (Fin D.m) × Fin D.b | c.2.1.length = k } =
        D.a * D.b * D.m ^ k) ∧
      Nonempty ((↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) ≃ₗ[K]
        ((Fin D.a × List (Fin D.m) × Fin D.b) →₀ K)) ∧
      (∀ G : Finset (FreeAlgebra K (X ⊕ Fin q)),
        TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span ↑G →
        (D.m = 0 → D.a * D.b ≤ G.card) ∧ ¬ (0 < D.a * D.b ∧ 0 < D.m)) ∧
      (∀ G : Set (FreeAlgebra K (X ⊕ Fin q)),
        TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span G →
        (D.m = 0 → G.Finite → D.a * D.b ≤ G.ncard) ∧
          (0 < D.a * D.b → 0 < D.m → G.Infinite)) := by
  let Ψ := D.markerBasisChangeEquiv bW
  let coreRel : (Fin D.a × List (Fin D.m) × Fin D.b) → FreeAlgebra K (X ⊕ Fin q) :=
    fun c => Ψ (D.coreRel c)
  have hcomp : (oneMarkerDisplayedEval W lam bW).comp Ψ.toAlgHom =
      D.evalAdapted.codRestrict (oneMarkerSubalgebra W lam)
        D.evalAdapted_mem_oneMarkerSubalgebra :=
    D.oneMarkerDisplayedEval_comp_markerBasisChangeEquiv bW
  have hker_cod : TwoSidedIdeal.ker
      (D.evalAdapted.codRestrict (oneMarkerSubalgebra W lam)
        D.evalAdapted_mem_oneMarkerSubalgebra).toRingHom =
      TwoSidedIdeal.span (Set.range D.coreRel) := by
    rw [← D.ker_evalAdapted_eq_span_coreRel]
    ext f
    simp only [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.coe_codRestrict, Subtype.ext_iff, ZeroMemClass.coe_zero]
  have hker_bW : TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom =
      TwoSidedIdeal.span (Set.range coreRel) := by
    rw [show Set.range coreRel = Ψ '' Set.range D.coreRel by ext x; simp [coreRel]]
    exact twoSidedIdeal_comap_ker_algEquiv _ _ Ψ hcomp (Set.range D.coreRel) hker_cod
  have hquot := bimoduleQuotientEquivTransport D bW
  have hbound_set : ∀ G : Set (FreeAlgebra K (X ⊕ Fin q)),
      TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span G →
      (D.m = 0 → G.Finite → D.a * D.b ≤ G.ncard) ∧
        (0 < D.a * D.b → 0 < D.m → G.Infinite) := by
    intro G hG
    obtain ⟨proj, hspan⟩ := bimod_quot_span_of_twoSidedIdeal_span D bW G hG
    let eQuot := hquot
    have hfin_bound : ∀ (hm0 : D.m = 0) (hfin : G.Finite), D.a * D.b ≤ G.ncard := by
      intro hm0 hfin
      let _ : Fintype G := hfin.fintype
      have hcard_ab : Nat.card D.CoreIdx = D.a * D.b := by
        have h0 := card_coreIdx_length_eq D.a D.m D.b 0
        have hset : D.CoreIdx ≃ { c : Fin D.a × List (Fin D.m) × Fin D.b | c.2.1.length = 0 } :=
          { toFun := fun ⟨α, seq, β⟩ => ⟨⟨α, seq, β⟩, by
              have : IsEmpty (Fin D.m) := by rw [hm0]; exact Fin.isEmpty
              cases seq with
              | nil => rfl
              | cons i _ => exact isEmptyElim i⟩
            invFun := fun ⟨c, _⟩ => c
            left_inv := fun _ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        simpa [Nat.card_congr hset] using h0
      by_cases hab0 : D.a * D.b = 0
      · omega
      · have hfin_core : Finite D.CoreIdx := Nat.finite_of_card_ne_zero (hcard_ab ▸ hab0)
        let _ : Fintype D.CoreIdx := Fintype.ofFinite D.CoreIdx
        have hfin_q : Module.finrank K
            (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) ≤ G.ncard := by
          have htop : (⊤ : Submodule K _) = Submodule.span K (Set.range proj) := hspan.symm
          have hfr_top : Module.finrank K
              (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) ≤
              Fintype.card G := by
            rw [← finrank_top]
            rw [htop]
            exact (finrank_span_le_card (Set.range proj)).trans
              (by simpa using Finset.card_image_le (s := (Finset.univ : Finset G)) (f := proj))
          rw [Set.ncard_eq_toFinset_card G hfin]
          simpa [Fintype.card_coe] using hfr_top
        have hfr_eq : Module.finrank K (D.CoreIdx →₀ K) = D.a * D.b := by
          rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, hcard_ab]
        rw [eQuot.finrank_eq, hfr_eq] at hfin_q
        exact hfin_q
    have hinf : 0 < D.a * D.b → 0 < D.m → G.Infinite := by
      intro hab hm hfin
      let _ : Fintype G := hfin.fintype
      have ha : 0 < D.a := Nat.pos_of_mul_pos_right hab
      have hb : 0 < D.b := Nat.pos_of_mul_pos_left hab
      let n := Fintype.card G + 1
      let f_seq : Fin n → D.CoreIdx := fun k =>
        (⟨0, ha⟩, List.replicate k.1 ⟨0, hm⟩, ⟨0, hb⟩)
      have hf_inj : Function.Injective f_seq := by
        intro k₁ k₂ hk
        have hlen := congrArg (fun c : D.CoreIdx => c.2.1.length) hk
        simp [f_seq] at hlen
        exact Fin.ext hlen
      let v : Fin n → D.CoreIdx →₀ K := fun k => Finsupp.single (f_seq k) 1
      have hv_li : LinearIndependent K v :=
        (Finsupp.basisSingleOne (R := K) (ι := D.CoreIdx)).linearIndependent.comp
          f_seq hf_inj
      let w : Fin n → _ := fun k => eQuot.symm (v k)
      have hw_li : LinearIndependent K w := hv_li.map' eQuot.symm.toLinearMap eQuot.symm.ker
      have htop_le : Fintype.card (Fin n) ≤ Fintype.card G := by
        have hfg : (⊤ : Submodule K
            (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW)).FG := by
          rw [← hspan]
          exact Submodule.fg_span (Set.finite_range proj)
        have h1 : Module.finrank K (Submodule.span K (Set.range w)) ≤
            Module.finrank K
              (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) := by
          have : Module.Finite K
              (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) :=
            (Module.Finite.of_fg hfg).equiv (Submodule.topEquiv (R := K)
              (M := ↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW))
          exact Submodule.finrank_le _
        have h2 : Module.finrank K
            (↥(oneMarkerDisplayedJ W lam bW) ⧸ oneMarkerDisplayedBimod W lam bW) ≤
            Fintype.card G := by
          rw [← finrank_top, ← hspan]
          exact (finrank_span_le_card (Set.range proj)).trans
            (by simpa using Finset.card_image_le (s := (Finset.univ : Finset G)) (f := proj))
        rw [finrank_span_eq_card hw_li] at h1
        exact h1.trans h2
      simp [n] at htop_le
    exact ⟨hfin_bound, hinf⟩
  refine ⟨coreRel, Ψ.injective.comp D.coreRel_injective, hker_bW, ?_, ?_, ?_,
    card_coreIdx_length_eq D.a D.m D.b, ⟨hquot⟩, ?_, hbound_set⟩
  · intro α seq β
    dsimp only [coreRel, Ψ]
    rw [D.wtDeg_wtA_markerBasisChangeEquiv bW 1]
    have := (D.coreRel_wtPart_wtA one_pos (α, seq, β)).1
    simpa [Nat.one_mul] using this
  · intro c
    dsimp only [coreRel, Ψ]
    rw [D.gradeProj_inrCount_markerBasisChangeEquiv bW 1, D.coreRel_inrCount c]
  · intro hlam α seq β
    dsimp only [coreRel, Ψ]
    rw [D.gradeProj_wtA_markerBasisChangeEquiv bW 1]
    have h1 := (D.coreRel_wtPart_wtA one_pos (α, seq, β)).2
    have h2 : D.coreRel (α, seq, β) = D.coreRel₀ (α, seq, β) :=
      D.coreRel_eq_coreRel₀_of_lam_zero hlam (α, seq, β)
    simpa [Nat.one_mul, h2] using h1
  · intro G hG
    have hb := hbound_set (↑G) hG
    refine ⟨fun hm0 => ?_, fun ⟨hab, hm⟩ => hb.2 hab hm G.finite_toSet⟩
    simpa [Set.ncard_coe_finset] using hb.1 hm0 G.finite_toSet

theorem oneMarker_isFinitelyPresented_iff {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    IsFinitelyPresentedAlg K (oneMarkerSubalgebra W lam) ↔ D.a * D.b = 0 ∨ D.m = 0 := by
  let bW : Module.Basis (Fin D.q) K W := D.ruleBasis.reindex (Fintype.equivFinOfCardEq D.card_RuleIdx)
  have hfp := fp_iff_ker_fg_of_surjective (oneMarkerDisplayedEval W lam bW)
    (oneMarkerDisplayedEval_surjective W lam bW)
  obtain ⟨coreRel, _, hker, _, _, _, _, _, hfin_bnd, _⟩ := oneMarker_minimal_presentation D bW
  constructor
  · intro h
    rw [hfp] at h
    rcases h with ⟨G, hG⟩
    have hnot := (hfin_bnd G hG).2
    by_contra hneither
    push Not at hneither
    exact hnot ⟨Nat.pos_of_ne_zero hneither.1, Nat.pos_of_ne_zero hneither.2⟩
  · intro h
    rw [hfp]
    rcases h with hab0 | hm0
    · have : IsEmpty (Fin D.a × List (Fin D.m) × Fin D.b) := by
        rcases Nat.mul_eq_zero.mp hab0 with ha0 | hb0
        · exact ⟨fun c => by have := c.1.2; omega⟩
        · exact ⟨fun c => by have := c.2.2.2; omega⟩
      refine ⟨∅, ?_⟩
      rw [hker, Finset.coe_empty, Set.range_eq_empty]
    · have : IsEmpty (Fin D.m) := by rw [hm0]; exact Fin.isEmpty
      let G : Finset (FreeAlgebra K (X ⊕ Fin D.q)) :=
        (Finset.univ : Finset (Fin D.a × Fin D.b)).image fun p => coreRel (p.1, [], p.2)
      refine ⟨G, ?_⟩
      rw [hker]
      congr 1
      ext r
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, G]
      constructor
      · rintro ⟨⟨α, seq, β⟩, rfl⟩
        cases seq with
        | nil => exact ⟨(α, β), rfl⟩
        | cons i _ => exact isEmptyElim i
      · rintro ⟨⟨α, β⟩, rfl⟩
        exact ⟨(α, [], β), rfl⟩

end FreenessAndMinimalPresentation

section UnifiedHilbertSeries
open scoped Classical

/-! ### 6. Unified Filtered Hilbert Series (OMP-7, OMP-8, OMP-9) -/

private lemma OneMarkerDecomp.pos_of_B₀ {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape : ℕ) (b : D.B₀ d_tape) :
    1 ≤ b.1 := by
  by_contra hlt
  have hb0 : b.1 = 0 := by omega
  have hfr0 : Module.finrank K (D.V₀ d_tape b.1) = 0 := by
    rw [hb0]
    have hbot : D.U₀_hom d_tape 0 = ⊥ := D.U₀_hom_zero d_tape
    have : Subsingleton (D.U₀_hom d_tape 0) := by
      rw [hbot]; infer_instance
    have : Subsingleton (D.V₀ d_tape 0) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    exact Submodule.finrank_eq_zero.mpr (by
      rw [eq_bot_iff]; intro v _; exact Subsingleton.elim v 0)
  have hlt2 : b.2.1 < 0 := hfr0 ▸ b.2.isLt
  exact Nat.not_lt_zero _ hlt2

private lemma finite_list_length_eq {A : Type*} [Finite A] (n : ℕ) :
    Finite { w : List A // w.length = n } := by
  let f : { w : List A // w.length = n } → (Fin n → A) := fun ⟨w, h⟩ i =>
    w.get (Fin.cast h.symm i)
  refine Finite.of_injective f fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ heq => ?_
  apply Subtype.ext
  apply List.ext_getElem (h₁.trans h₂.symm)
  intro i hi₁ hi₂
  have h := congrFun heq ⟨i, h₁ ▸ hi₁⟩
  simpa [f] using h

private lemma finite_list_mul_length_eq {A : Type*} [Finite A] {d_tape : ℕ} (hd : 0 < d_tape)
    (n : ℕ) : Finite { w : List A // d_tape * w.length = n } := by
  by_cases hdiv : d_tape ∣ n
  · rcases hdiv with ⟨m, hm⟩
    have heq : { w : List A // d_tape * w.length = n } ≃ { w : List A // w.length = m } :=
      { toFun := fun ⟨w, hw⟩ => ⟨w, Nat.eq_of_mul_eq_mul_left hd (hw.trans hm)⟩
        invFun := fun ⟨w, hw⟩ => ⟨w, by rw [hw, hm]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have _ : Finite { w : List A // w.length = m } := finite_list_length_eq m
    exact Finite.of_equiv _ heq.symm
  · have : IsEmpty { w : List A // d_tape * w.length = n } :=
      ⟨fun ⟨w, hw⟩ => hdiv ⟨w.length, hw.symm⟩⟩
    infer_instance

private lemma card_list_length_eq {A : Type*} [Fintype A] (n : ℕ) :
    Nat.card { w : List A // w.length = n } = (Fintype.card A) ^ n := by
  let e : { w : List A // w.length = n } ≃ (Fin n → A) :=
    { toFun := fun ⟨w, h⟩ i => w.get (Fin.cast h.symm i)
      invFun := fun g => ⟨List.ofFn g, by simp⟩
      left_inv := fun ⟨w, h⟩ => by
        apply Subtype.ext
        apply List.ext_getElem (by simpa using h.symm)
        intro i hi₁ hi₂
        simp
      right_inv := fun g => by
        ext i; simp }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin]

private lemma OneMarkerDecomp.finite_B₀_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) (d_tape n : ℕ) :
    Finite { b : D.B₀ d_tape // b.1 ≤ n } := by
  let f : { b : D.B₀ d_tape // b.1 ≤ n } →
      Σ d : Fin (n + 1), Fin (Module.finrank K (D.V₀ d_tape d.1)) :=
    fun ⟨⟨d, j⟩, hd⟩ => ⟨⟨d, Nat.lt_succ_of_le hd⟩, j⟩
  refine Finite.of_injective f fun ⟨⟨d₁, j₁⟩, hd₁⟩ ⟨⟨d₂, j₂⟩, hd₂⟩ heq => ?_
  dsimp only [f] at heq
  have hd_eq : d₁ = d₂ := congrArg (fun p => p.1.1) heq
  subst hd_eq
  have hj_eq : j₁ = j₂ := eq_of_heq (Sigma.mk.inj heq).2
  subst hj_eq
  rfl

private lemma OneMarkerDecomp.finite_P_le {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) (n : ℕ) :
    Finite { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n } := by
  have hlen_bs : ∀ bs : List (D.B₀ d_tape), bs.length ≤ D.wtBs d_tape bs := by
    intro bs
    induction bs with
    | nil => simp [OneMarkerDecomp.wtBs]
    | cons b bs ih =>
      simp only [OneMarkerDecomp.wtBs, List.map_cons, List.sum_cons, List.length_cons]
      have hb1 := D.pos_of_B₀ d_tape b
      dsimp only [OneMarkerDecomp.wtBs] at ih
      omega
  have hmem_bs : ∀ (bs : List (D.B₀ d_tape)) (i : Fin bs.length),
      (bs.get i).1 ≤ D.wtBs d_tape bs := fun bs i =>
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem bs i))
  have _ : Finite { b : D.B₀ d_tape // b.1 ≤ n } := D.finite_B₀_le d_tape n
  let T := (Fin n → Option X) × (Fin n → Option { b : D.B₀ d_tape // b.1 ≤ n })
  have hw_le : ∀ (w : List X) (bs : List (D.B₀ d_tape)), D.wtP d_tape w bs ≤ n →
      w.length ≤ n ∧ bs.length ≤ n := fun w bs hp => by
    dsimp only [OneMarkerDecomp.wtP] at hp
    have h1 : w.length ≤ d_tape * w.length := Nat.le_mul_of_pos_left _ hd
    have h2 := hlen_bs bs
    omega
  let f : { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n } → T := fun p =>
    (fun i => p.1.1[i.1]?,
     fun i => if h : i.1 < p.1.2.length then
       some ⟨p.1.2.get ⟨i.1, h⟩, le_trans (hmem_bs p.1.2 ⟨i.1, h⟩) (by
         have hp := p.2; dsimp only [OneMarkerDecomp.wtP] at hp; omega)⟩
     else none)
  refine Finite.of_injective f fun ⟨⟨w₁, bs₁⟩, hp₁⟩ ⟨⟨w₂, bs₂⟩, hp₂⟩ heq => ?_
  have hw1_le := (hw_le w₁ bs₁ hp₁).1
  have hw2_le := (hw_le w₂ bs₂ hp₂).1
  have hbs1_le := (hw_le w₁ bs₁ hp₁).2
  have hbs2_le := (hw_le w₂ bs₂ hp₂).2
  have hf1 : (fun i : Fin n => w₁[i.1]?) = (fun i : Fin n => w₂[i.1]?) :=
    (Prod.mk.inj heq).1
  have hf2 : (fun i : Fin n => if h : i.1 < bs₁.length then
        some (⟨bs₁.get ⟨i.1, h⟩, le_trans (hmem_bs bs₁ ⟨i.1, h⟩) (by
          dsimp only [OneMarkerDecomp.wtP] at hp₁; omega)⟩ : { b : D.B₀ d_tape // b.1 ≤ n })
      else none) =
      (fun i : Fin n => if h : i.1 < bs₂.length then
        some (⟨bs₂.get ⟨i.1, h⟩, le_trans (hmem_bs bs₂ ⟨i.1, h⟩) (by
          dsimp only [OneMarkerDecomp.wtP] at hp₂; omega)⟩ : { b : D.B₀ d_tape // b.1 ≤ n })
      else none) :=
    (Prod.mk.inj heq).2
  have hw_eq : w₁ = w₂ := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun hf1 ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hbs_eq : bs₁ = bs₂ := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · have hmap : ∀ (bs : List (D.B₀ d_tape)) (hnd : ∀ h : i < bs.length,
            (bs.get ⟨i, h⟩).1 ≤ n),
          Option.map Subtype.val (if h : i < bs.length then
            some (⟨bs.get ⟨i, h⟩, hnd h⟩ : { b : D.B₀ d_tape // b.1 ≤ n }) else none) =
          bs[i]? := fun bs hnd => by
        by_cases hb : i < bs.length
        · simp [hb]
        · simp [hb]
      have h1 := congrArg (Option.map Subtype.val) (congrFun hf2 ⟨i, hi⟩)
      rw [hmap bs₁ (fun h => le_trans (hmem_bs bs₁ ⟨i, h⟩) (by
            dsimp only [OneMarkerDecomp.wtP] at hp₁; omega)),
          hmap bs₂ (fun h => le_trans (hmem_bs bs₂ ⟨i, h⟩) (by
            dsimp only [OneMarkerDecomp.wtP] at hp₂; omega))] at h1
      exact h1
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  exact Subtype.ext (Prod.ext hw_eq hbs_eq)

private lemma OneMarkerDecomp.coeff_wtFilteredHilbertSeries_eq {K X : Type*} [Field K]
    [Fintype X] [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) (n : ℕ) :
    PowerSeries.coeff n (wtFilteredHilbertSeries (wtB d_tape) (oneMarkerSubalgebra W lam)) =
      (Nat.card { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 = n } : ℚ) := by
  rw [wtFilteredHilbertSeries, PowerSeries.coeff_mk]
  have hfin : ∀ m, Module.finrank K
      (wtFilteredSubmodule (wtB d_tape) (oneMarkerSubalgebra W lam) m) =
      Nat.card { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m } := fun m =>
    Module.finrank_eq_nat_card_basis (D.wtFilteredSubmoduleBasis hd m)
  cases n with
  | zero =>
    rw [wtFilteredHilbertCoeff, hfin 0]
    congr 1
    exact Nat.card_congr
      { toFun := fun ⟨p, hp⟩ => ⟨p, Nat.le_zero.mp hp⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, le_of_eq hp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  | succ m =>
    rw [wtFilteredHilbertCoeff, hfin (m + 1), hfin m]
    have _ : Finite { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m + 1 } :=
      D.finite_P_le hd (m + 1)
    have _ : Finite { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m } :=
      D.finite_P_le hd m
    let e : { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m + 1 } ≃
        { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m } ⊕
        { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 = m + 1 } :=
      { toFun := fun ⟨p, hp⟩ =>
          if h : D.wtP d_tape p.1 p.2 ≤ m then Sum.inl ⟨p, h⟩
          else Sum.inr ⟨p, by omega⟩
        invFun := fun
          | Sum.inl ⟨p, hp⟩ => ⟨p, Nat.le_succ_of_le hp⟩
          | Sum.inr ⟨p, hp⟩ => ⟨p, le_of_eq hp⟩
        left_inv := fun ⟨p, hp⟩ => by
          by_cases h : D.wtP d_tape p.1 p.2 ≤ m <;> simp [h]
        right_inv := fun
          | Sum.inl ⟨p, hp⟩ => by simp [hp]
          | Sum.inr ⟨p, hp⟩ => by
            have hnot : ¬ D.wtP d_tape p.1 p.2 ≤ m := by omega
            simp [hnot] }
    have _ : Finite { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 = m + 1 } :=
      Finite.of_injective (fun p : { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 = m + 1 } =>
        (⟨p.1, le_of_eq p.2⟩ : { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m + 1 }))
        (fun a b h => Subtype.ext (congrArg (Subtype.val :
          { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m + 1 } → _) h))
    have hcard_sum := Nat.card_congr e
    rw [Nat.card_sum] at hcard_sum
    have hsub : Nat.card { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m + 1 } -
        Nat.card { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ m } =
        Nat.card { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 = m + 1 } := by
      omega
    rw [hsub]

private lemma coeff_geomSeries_eq_card {A : Type*} [Fintype A] {d_tape : ℕ} (hd : 0 < d_tape)
    (n : ℕ) :
    PowerSeries.coeff n (geomSeries (Fintype.card A) d_tape) =
      (Nat.card { w : List A // d_tape * w.length = n } : ℚ) := by
  rw [geomSeries, PowerSeries.coeff_mk]
  split_ifs with hdiv
  · rcases dvd_def.mp (Nat.dvd_of_mod_eq_zero hdiv) with ⟨k, rfl⟩
    have hdiv_eq : (d_tape * k) / d_tape = k := Nat.mul_div_cancel_left k hd
    have heq : { w : List A // d_tape * w.length = d_tape * k } ≃ { w : List A // w.length = k } :=
      { toFun := fun ⟨w, hw⟩ => ⟨w, Nat.eq_of_mul_eq_mul_left hd hw⟩
        invFun := fun ⟨w, hw⟩ => ⟨w, by rw [hw]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hdiv_eq, Nat.card_congr heq, card_list_length_eq]
    push_cast
    rfl
  · have : IsEmpty { w : List A // d_tape * w.length = n } :=
      ⟨fun ⟨w, hw⟩ => hdiv (Nat.mod_eq_zero_of_dvd ⟨w.length, hw.symm⟩)⟩
    simp

private lemma OneMarkerDecomp.evalAdapted₀_basisM₀_mem_wtPart {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (u : List D.LIdx) (ρ : D.RuleIdx) (v : List D.RIdx) :
    wtPart (wtB d_tape) (d_tape * (u.length + v.length + 1) + 1)
        (D.evalAdapted₀ (D.basisM₀ (u, ρ, v)).1) =
      D.evalAdapted₀ (D.basisM₀ (u, ρ, v)).1 := by
  rw [D.evalAdapted₀_basisM₀]
  have hpart : ∀ (u' : List D.LIdx) (v' : List D.RIdx),
      u'.length + v'.length = u.length + v.length + 1 →
      wtPart (wtB d_tape) (d_tape * (u.length + v.length + 1) + 1)
        (D.basisN₀ (u', v')).1 = (D.basisN₀ (u', v')).1 := fun u' v' hlen => by
    rw [← hlen]
    exact (D.wtDeg_wtB_basisN₀ hd u' v').2
  rcases ρ with α | β | i
  · exact hpart _ _ (by simp only [List.length_append, List.length_singleton]; omega)
  · exact hpart _ _ (by simp only [List.length_cons]; omega)
  · rw [map_sub, hpart _ _ (by simp only [List.length_append, List.length_singleton]; omega),
      hpart _ _ (by simp only [List.length_cons]; omega)]

private lemma OneMarkerDecomp.evalAdapted₀_mul_embedTapeA_mem_M {K X : Type*} [Field K]
    [Fintype X] [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (w : List X) {y : FreeAlgebra K (X ⊕ Unit)} (hy : y ∈ D.U₀_sub) :
    embedTape (evalWord w) * y ∈ D.U₀_sub := by
  rcases Submodule.mem_map.mp hy with ⟨x, hxM, rfl⟩
  refine Submodule.mem_map.mpr ⟨D.embedTapeA (evalWord w) * x, ?_, ?_⟩
  · rw [mem_M_sub_iff]
    have heq : D.embedTapeA (evalWord w) = evalWord (w.map Sum.inl) := by
      induction w with
      | nil => simp [evalWord_nil]
      | cons a w ih =>
        rw [evalWord_cons, List.map_cons, evalWord_cons, map_mul, ih]
        congr 1
        dsimp only [OneMarkerDecomp.embedTapeA]
        rw [FreeAlgebra.lift_ι_apply]
    have h0 : gradeProj inrCount 0 (D.embedTapeA (evalWord w)) = D.embedTapeA (evalWord w) := by
      apply gradeProj_eq_self_of_forall
      intro u hu
      rw [heq, coeff_evalWord] at hu
      split_ifs at hu with h
      · subst h; simp
      · exact absurd rfl hu
    exact gradeProj_mul_of_add inrCount_append h0 ((mem_M_sub_iff x).mp hxM)
  · change D.evalAdapted₀ (D.embedTapeA (evalWord w) * x) = embedTape (evalWord w) * D.evalAdapted₀ x
    rw [map_mul, D.evalAdapted₀_embedTapeA]

private lemma OneMarkerDecomp.leftS_prod_mem_U₀_hom {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    (w : List X) (b : D.B₀ d_tape) :
    embedTape (evalWord w) * D.v₀ hd b ∈ D.U₀_hom d_tape (d_tape * w.length + b.1) := by
  have hmem := D.v₀_mem_U₀_hom hd b
  refine ⟨D.evalAdapted₀_mul_embedTapeA_mem_M w hmem.1, ?_⟩
  have hw_deg : wtDeg (wtB d_tape) (embedTape (K := K) (evalWord w)) ≤ d_tape * w.length :=
    wtDeg_le_of_wtPart_eq_self (wtPart_wtB_embedTape_evalWord d_tape w)
  have hb_deg : wtDeg (wtB d_tape) (D.v₀ hd b) ≤ b.1 :=
    wtDeg_le_of_wtPart_eq_self hmem.2
  rw [wtPart_mul_top (wtB_append d_tape) hw_deg hb_deg,
    wtPart_wtB_embedTape_evalWord d_tape w, hmem.2]

private lemma OneMarkerDecomp.series_HR_eq_HS_add_HV_HR {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    let HR := wtFilteredHilbertSeries (wtB d_tape) (oneMarkerSubalgebra W lam)
    let HS := geomSeries (Fintype.card X) d_tape
    let HV := PowerSeries.mk fun d => (Module.finrank K (D.V₀ d_tape d) : ℚ)
    HR = HS + HV * HR := by
  intro HR HS HV
  ext n
  rw [map_add, D.coeff_wtFilteredHilbertSeries_eq hd n, coeff_geomSeries_eq_card hd n,
    PowerSeries.coeff_mul]
  let P_eq := { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 = n }
  let S_nil := { w : List X // d_tape * w.length = n }
  let S_cons := Σ i : Finset.antidiagonal n,
    Fin (Module.finrank K (D.V₀ d_tape i.1.1)) ×
    { q : List X × List (D.B₀ d_tape) // D.wtP d_tape q.1 q.2 = i.1.2 }
  let e : P_eq ≃ S_nil ⊕ S_cons :=
    { toFun := fun
        | ⟨⟨w, []⟩, hp⟩ => Sum.inl ⟨w, by simpa [OneMarkerDecomp.wtP, OneMarkerDecomp.wtBs] using hp⟩
        | ⟨⟨w, b :: bs⟩, hp⟩ =>
          have hp' : b.1 + D.wtP d_tape w bs = n := by
            simp only [OneMarkerDecomp.wtP, OneMarkerDecomp.wtBs, List.map_cons,
              List.sum_cons] at hp ⊢
            omega
          Sum.inr ⟨⟨(b.1, D.wtP d_tape w bs), Finset.mem_antidiagonal.mpr hp'⟩, b.2, ⟨(w, bs), rfl⟩⟩
      invFun := fun
        | Sum.inl ⟨w, hw⟩ => ⟨(w, []), by simpa [OneMarkerDecomp.wtP, OneMarkerDecomp.wtBs] using hw⟩
        | Sum.inr ⟨⟨⟨d, k⟩, hdk⟩, j, ⟨⟨w, bs⟩, hq⟩⟩ =>
          ⟨(w, ⟨d, j⟩ :: bs), by
            have hdk' : d + k = n := Finset.mem_antidiagonal.mp hdk
            simp only [OneMarkerDecomp.wtP, OneMarkerDecomp.wtBs, List.map_cons, List.sum_cons] at hq ⊢
            omega⟩
      left_inv := fun
        | ⟨⟨w, []⟩, _⟩ => rfl
        | ⟨⟨w, ⟨d, j⟩ :: bs⟩, _⟩ => rfl
      right_inv := fun
        | Sum.inl ⟨_, _⟩ => rfl
        | Sum.inr ⟨⟨⟨d, k⟩, hdk⟩, j, ⟨⟨w, bs⟩, hq⟩⟩ => by
          dsimp only [OneMarkerDecomp.wtP] at hq
          refine congrArg Sum.inr (Sigma.ext
            (Subtype.ext (Prod.ext rfl (by simpa [OneMarkerDecomp.wtP] using hq))) ?_)
          subst hq
          rfl }
  have _ : Finite { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n } :=
    D.finite_P_le hd n
  have _ : Finite P_eq :=
    Finite.of_injective (fun p : P_eq => (⟨p.1, le_of_eq p.2⟩ :
        { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n }))
      (fun a b h => Subtype.ext (congrArg (Subtype.val :
        { p : List X × List (D.B₀ d_tape) // D.wtP d_tape p.1 p.2 ≤ n } → _) h))
  have _ : Finite S_nil := finite_list_mul_length_eq hd n
  have : ∀ p : Finset.antidiagonal n,
      Finite (Fin (Module.finrank K (D.V₀ d_tape p.1.1)) ×
        { q : List X × List (D.B₀ d_tape) // D.wtP d_tape q.1 q.2 = p.1.2 }) := fun p =>
    @Finite.instProd _ _ inferInstance
      (Finite.of_injective (fun q : { q : List X × List (D.B₀ d_tape) // D.wtP d_tape q.1 q.2 = p.1.2 } =>
          (⟨q.1, le_trans (le_of_eq q.2) (by have := Finset.mem_antidiagonal.mp p.2; omega)⟩ :
            { r : List X × List (D.B₀ d_tape) // D.wtP d_tape r.1 r.2 ≤ n }))
        (fun a b h => Subtype.ext (congrArg (Subtype.val :
          { r : List X × List (D.B₀ d_tape) // D.wtP d_tape r.1 r.2 ≤ n } → _) h)))
  have _ : Finite S_cons := Finite.instSigma
  have hcard : Nat.card P_eq = Nat.card S_nil + Nat.card S_cons := by
    rw [Nat.card_congr e, Nat.card_sum]
  have hcard_cons : (Nat.card S_cons : ℚ) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 HV * PowerSeries.coeff p.2 HR := by
    rw [Nat.card_sigma, Nat.cast_sum]
    have hsum_anti : (∑ i : Finset.antidiagonal n,
        (Nat.card (Fin (Module.finrank K (D.V₀ d_tape i.1.1)) ×
          { q : List X × List (D.B₀ d_tape) // D.wtP d_tape q.1 q.2 = i.1.2 }) : ℚ)) =
        ∑ p ∈ Finset.antidiagonal n,
          (Module.finrank K (D.V₀ d_tape p.1) : ℚ) *
            (Nat.card { q : List X × List (D.B₀ d_tape) // D.wtP d_tape q.1 q.2 = p.2 } : ℚ) := by
      rw [← Finset.sum_attach (Finset.antidiagonal n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.card_prod, Nat.card_fin, Nat.cast_mul]
    rw [hsum_anti]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show PowerSeries.coeff p.1 HV = (Module.finrank K (D.V₀ d_tape p.1) : ℚ) from
        PowerSeries.coeff_mk _ _,
      D.coeff_wtFilteredHilbertSeries_eq hd p.2]
  rw [hcard, Nat.cast_add, hcard_cons]

private lemma OneMarkerDecomp.finrank_U₀_hom_eq {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) (d : ℕ) :
    let HS := geomSeries (Fintype.card X) d_tape
    let HV := PowerSeries.mk fun k => (Module.finrank K (D.V₀ d_tape k) : ℚ)
    (Module.finrank K (D.U₀_hom d_tape d) : ℚ) = PowerSeries.coeff d (HS * HV) := by
  intro HS HV
  let I := { p : List X × D.B₀ d_tape // d_tape * p.1.length + p.2.1 = d }
  let f : I → D.U₀_hom d_tape d := fun ⟨p, hp⟩ =>
    ⟨embedTape (evalWord p.1) * D.v₀ hd p.2, hp ▸ D.leftS_prod_mem_U₀_hom hd p.1 p.2⟩
  have hli : LinearIndependent K f := by
    have hcomp := (D.leftS_indep_U₀ hd).comp (fun p : I => p.1)
      (fun a b h => Subtype.ext h)
    exact LinearIndependent.of_comp (D.U₀_hom d_tape d).subtype hcomp
  have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
    intro y _
    have hy_span := D.leftS_span_U₀_hom hd d y.1 y.2
    have hmem : (D.U₀_hom d_tape d).subtype y ∈
        Submodule.span K ((D.U₀_hom d_tape d).subtype '' Set.range f) := by
      refine Submodule.span_le.mpr ?_ hy_span
      rintro _ ⟨w, b, hwb, rfl⟩
      exact Submodule.subset_span ⟨f ⟨(w, b), hwb⟩, ⟨⟨(w, b), hwb⟩, rfl⟩, rfl⟩
    rw [← Submodule.map_span, Submodule.mem_map] at hmem
    rcases hmem with ⟨z, hz, hz_eq⟩
    rwa [← Subtype.ext hz_eq]
  let bas : Module.Basis I K (D.U₀_hom d_tape d) := Module.Basis.mk hli hsp
  have hfr : Module.finrank K (D.U₀_hom d_tape d) = Nat.card I :=
    Module.finrank_eq_nat_card_basis bas
  let J := Σ i : Finset.antidiagonal d,
    { w : List X // d_tape * w.length = i.1.1 } × Fin (Module.finrank K (D.V₀ d_tape i.1.2))
  let e : I ≃ J :=
    { toFun := fun ⟨⟨w, b⟩, hwb⟩ =>
        ⟨⟨(d_tape * w.length, b.1), Finset.mem_antidiagonal.mpr hwb⟩, ⟨w, rfl⟩, b.2⟩
      invFun := fun ⟨⟨⟨a, k⟩, hak⟩, ⟨w, hw⟩, j⟩ =>
        ⟨(w, ⟨k, j⟩), by
          have hak' := Finset.mem_antidiagonal.mp hak
          dsimp only at hak' hw ⊢
          omega⟩
      left_inv := fun ⟨⟨w, ⟨k, j⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨a, k⟩, hak⟩, ⟨w, hw⟩, j⟩ => by
        dsimp only at hw
        subst hw
        rfl }
  have _ : ∀ i : Finset.antidiagonal d,
      Finite ({ w : List X // d_tape * w.length = i.1.1 } ×
        Fin (Module.finrank K (D.V₀ d_tape i.1.2))) := fun i => by
    have _ : Finite { w : List X // d_tape * w.length = i.1.1 } :=
      finite_list_mul_length_eq hd i.1.1
    infer_instance
  rw [hfr, Nat.card_congr e, Nat.card_sigma, PowerSeries.coeff_mul, Nat.cast_sum,
    ← Finset.sum_attach (Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.card_prod, Nat.card_fin, Nat.cast_mul, coeff_geomSeries_eq_card hd i.1.1,
    PowerSeries.coeff_mk]

private lemma coeff_mul_supported_on_multiples {f g : PowerSeries ℚ} {d : ℕ} (hd : 0 < d)
    (hf : ∀ n, ¬ d ∣ n → PowerSeries.coeff n f = 0)
    (hg : ∀ n, ¬ d ∣ n → PowerSeries.coeff n g = 0) :
    (∀ n, ¬ d ∣ n → PowerSeries.coeff n (f * g) = 0) ∧
      (∀ k, PowerSeries.coeff (d * k) (f * g) =
        ∑ i ∈ Finset.antidiagonal k, PowerSeries.coeff (d * i.1) f * PowerSeries.coeff (d * i.2) g) := by
  constructor
  · intro n hn
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases h1 : d ∣ p.1
    · have h2 : ¬ d ∣ p.2 := fun h2 => hn (by rw [← hp']; exact dvd_add h1 h2)
      rw [hg p.2 h2, mul_zero]
    · rw [hf p.1 h1, zero_mul]
  · intro k
    rw [PowerSeries.coeff_mul,
      ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => d ∣ p.1 ∧ d ∣ p.2) (fun p _ hnz => by
        constructor
        · by_contra h1; exact hnz (by rw [hf p.1 h1, zero_mul])
        · by_contra h2; exact hnz (by rw [hg p.2 h2, mul_zero]))]
    refine Finset.sum_nbij'
      (fun p => (p.1 / d, p.2 / d))
      (fun i => (d * i.1, d * i.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ad, ⟨a, ha⟩, ⟨b, hb⟩⟩
      have hp' := Finset.mem_antidiagonal.mp hp_ad
      rw [Finset.mem_antidiagonal, ha, hb, Nat.mul_div_cancel_left a hd,
        Nat.mul_div_cancel_left b hd]
      have hsum : d * (a + b) = d * k := by linarith
      exact Nat.eq_of_mul_eq_mul_left hd hsum
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      have hi' := Finset.mem_antidiagonal.mp hi
      refine ⟨?_, ⟨i.1, rfl⟩, ⟨i.2, rfl⟩⟩
      nlinarith
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩
      ext <;> dsimp only
      · rw [ha, Nat.mul_div_cancel_left _ hd]
      · rw [hb, Nat.mul_div_cancel_left _ hd]
    · intro i _
      ext <;> dsimp only
      · exact Nat.mul_div_cancel_left i.1 hd
      · exact Nat.mul_div_cancel_left i.2 hd
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
      rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]

private lemma coeff_geomSeries_ne_dvd (m : ℕ) {d n : ℕ} (h : ¬ d ∣ n) :
    PowerSeries.coeff n (geomSeries m d) = 0 := by
  rw [geomSeries, PowerSeries.coeff_mk, ite_eq_right (fun hm => h (Nat.dvd_of_mod_eq_zero hm))]

private lemma coeff_geomSeries_mul_self (m : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    PowerSeries.coeff (d * k) (geomSeries m d) = (m : ℚ) ^ k := by
  rw [geomSeries, PowerSeries.coeff_mk, ite_eq_left (Nat.mul_mod_right d k),
    Nat.mul_div_cancel_left k hd]

private lemma OneMarkerDecomp.card_I_M_eq {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    {L : ℕ} (hL1 : 1 ≤ L) :
    let HS := geomSeries (Fintype.card X) d_tape
    (Nat.card { p : List D.LIdx × D.RuleIdx × List D.RIdx // p.1.length + p.2.2.length + 1 = L } : ℚ) =
      PowerSeries.coeff (d_tape * L + 1)
        ((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) * (HS * HS)) := by
  intro HS
  let I_M := { p : List D.LIdx × D.RuleIdx × List D.RIdx // p.1.length + p.2.2.length + 1 = L }
  have hHS2 := coeff_mul_supported_on_multiples hd
    (fun m hm => coeff_geomSeries_ne_dvd (Fintype.card X) hm)
    (fun m hm => coeff_geomSeries_ne_dvd (Fintype.card X) hm)
  have hdecomp : (Nat.card I_M : ℚ) =
      ∑ i ∈ Finset.antidiagonal (L - 1),
        (D.q : ℚ) * ((Fintype.card X : ℚ) ^ i.1 * (Fintype.card X : ℚ) ^ i.2) := by
    let eM : I_M ≃ Σ i : Finset.antidiagonal (L - 1),
        { u : List D.LIdx // u.length = i.1.1 } × D.RuleIdx ×
        { v : List D.RIdx // v.length = i.1.2 } :=
      { toFun := fun x =>
          let u := x.1.1
          let ρ := x.1.2.1
          let v := x.1.2.2
          have hx : u.length + v.length + 1 = L := x.2
          ⟨⟨(u.length, v.length), Finset.mem_antidiagonal.mpr (by omega)⟩, ⟨u, rfl⟩, ρ, ⟨v, rfl⟩⟩
        invFun := fun ⟨⟨⟨l₁, l₂⟩, hl⟩, ⟨u, hu⟩, ρ, ⟨v, hv⟩⟩ =>
          have hl' : l₁ + l₂ = L - 1 := Finset.mem_antidiagonal.mp hl
          have hu' : u.length = l₁ := hu
          have hv' : v.length = l₂ := hv
          ⟨(u, ρ, v), by change u.length + v.length + 1 = L; omega⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, hu⟩, _, ⟨_, hv⟩⟩ => by cases hu; cases hv; rfl }
    have : ∀ a : Finset.antidiagonal (L - 1),
        Finite ({ u : List D.LIdx // u.length = a.1.1 } × D.RuleIdx ×
          { v : List D.RIdx // v.length = a.1.2 }) := fun a =>
      @Finite.instProd _ _ (finite_list_length_eq _)
        (@Finite.instProd _ _ inferInstance (finite_list_length_eq _))
    rw [Nat.card_congr eM, Nat.card_sigma, Nat.cast_sum,
      ← Finset.sum_attach (Finset.antidiagonal (L - 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.card_prod, Nat.card_prod, card_list_length_eq, card_list_length_eq,
      Nat.card_eq_fintype_card, D.card_LIdx, D.card_RIdx, D.card_RuleIdx]
    push_cast; ring
  rw [hdecomp, mul_assoc ((D.q : PowerSeries ℚ)),
    show (D.q : PowerSeries ℚ) = PowerSeries.C (D.q : ℚ) from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  have hd_le : d_tape + 1 ≤ d_tape * L + 1 := by nlinarith
  rw [ite_eq_left hd_le]
  have hsub : d_tape * L + 1 - (d_tape + 1) = d_tape * (L - 1) := by
    cases L with | zero => omega | succ k => simp [Nat.mul_succ]
  rw [hsub, hHS2.2 (L - 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_geomSeries_mul_self _ hd i.1, coeff_geomSeries_mul_self _ hd i.2]

private lemma OneMarkerDecomp.card_I_J_eq {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape)
    {L : ℕ} (hL1 : 1 ≤ L) :
    let HS := geomSeries (Fintype.card X) d_tape
    let HM := geomSeries D.m d_tape
    (Nat.card { k : List D.LIdx × D.CoreIdx × List D.RIdx //
        k.1.length + k.2.1.2.1.length + k.2.2.length + 2 = L } : ℚ) =
      PowerSeries.coeff (d_tape * L + 1)
        (((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * (HM * (HS * HS))) := by
  intro HS HM
  let I_J := { k : List D.LIdx × D.CoreIdx × List D.RIdx //
    k.1.length + k.2.1.2.1.length + k.2.2.length + 2 = L }
  have hHS2 := coeff_mul_supported_on_multiples hd
    (fun m hm => coeff_geomSeries_ne_dvd (Fintype.card X) hm)
    (fun m hm => coeff_geomSeries_ne_dvd (Fintype.card X) hm)
  have hHMHS2 := coeff_mul_supported_on_multiples hd
    (fun m hm => coeff_geomSeries_ne_dvd D.m hm) hHS2.1
  by_cases hL2 : 2 ≤ L
  · have hdecomp : (Nat.card I_J : ℚ) =
        ∑ i ∈ Finset.antidiagonal (L - 2),
          ((D.a * D.b : ℕ) : ℚ) * ((D.m : ℚ) ^ i.1 *
            ∑ j ∈ Finset.antidiagonal i.2,
              (Fintype.card X : ℚ) ^ j.1 * (Fintype.card X : ℚ) ^ j.2) := by
      let eCore (k : ℕ) : { seq : D.CoreIdx // seq.2.1.length = k } ≃
          Fin D.a × Fin D.b × (Fin k → Fin D.m) :=
        { toFun := fun ⟨⟨α, seq, β⟩, h⟩ => (α, β, fun idx => seq[idx.1]'(h.symm ▸ idx.2))
          invFun := fun ⟨α, β, g⟩ => ⟨⟨α, List.ofFn g, β⟩, List.length_ofFn⟩
          left_inv := fun ⟨⟨α, seq, β⟩, h⟩ => by
            apply Subtype.ext
            simp only [Prod.mk.injEq, true_and, and_true]
            apply List.ext_getElem (by simp [h])
            intro r hr₁ hr₂
            simp
          right_inv := fun ⟨α, β, g⟩ => by
            ext idx <;> simp }
      let I_J' := Σ i : Finset.antidiagonal (L - 2),
        { seq : D.CoreIdx // seq.2.1.length = i.1.1 } ×
        Σ j : Finset.antidiagonal i.1.2,
          { extL : List D.LIdx // extL.length = j.1.1 } ×
          { extR : List D.RIdx // extR.length = j.1.2 }
      let eJ : I_J ≃ I_J' :=
        { toFun := fun x =>
            let extL := x.1.1
            let c := x.1.2.1
            let extR := x.1.2.2
            have hx : extL.length + c.2.1.length + extR.length + 2 = L := x.2
            ⟨⟨(c.2.1.length, extL.length + extR.length),
                Finset.mem_antidiagonal.mpr (by omega)⟩,
             ⟨c, rfl⟩,
             ⟨⟨(extL.length, extR.length), Finset.mem_antidiagonal.mpr rfl⟩,
              ⟨extL, rfl⟩, ⟨extR, rfl⟩⟩⟩
          invFun := fun ⟨⟨⟨l₂, l₁₃⟩, hl⟩, ⟨c, hc⟩, ⟨⟨⟨l₁, l₃⟩, hj⟩, ⟨extL, h₁⟩, ⟨extR, h₃⟩⟩⟩ =>
            have hl' : l₂ + l₁₃ = L - 2 := Finset.mem_antidiagonal.mp hl
            have hj' : l₁ + l₃ = l₁₃ := Finset.mem_antidiagonal.mp hj
            have hc' : c.2.1.length = l₂ := hc
            have h₁' : extL.length = l₁ := h₁
            have h₃' : extR.length = l₃ := h₃
            ⟨(extL, c, extR), by change extL.length + c.2.1.length + extR.length + 2 = L; omega⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨⟨l₂, l₁₃⟩, hl⟩, ⟨c, hc⟩, ⟨⟨⟨l₁, l₃⟩, hj⟩, ⟨extL, h₁⟩, ⟨extR, h₃⟩⟩⟩ => by
            cases hc; cases h₁; cases h₃
            have hj' : extL.length + extR.length = l₁₃ := Finset.mem_antidiagonal.mp hj
            subst hj'; rfl }
      have : ∀ p : Finset.antidiagonal (L - 2),
          Finite { seq : D.CoreIdx // seq.2.1.length = p.1.1 } := fun p =>
        Finite.of_equiv _ (eCore p.1.1).symm
      have : ∀ p : Finset.antidiagonal (L - 2), ∀ j : Finset.antidiagonal p.1.2,
          Finite ({ extL : List D.LIdx // extL.length = j.1.1 } ×
            { extR : List D.RIdx // extR.length = j.1.2 }) := fun p j =>
        @Finite.instProd _ _ (finite_list_length_eq _) (finite_list_length_eq _)
      rw [Nat.card_congr eJ, Nat.card_sigma, Nat.cast_sum,
        ← Finset.sum_attach (Finset.antidiagonal (L - 2))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.card_prod, Nat.card_sigma, Nat.cast_mul, Nat.cast_sum,
        ← Finset.sum_attach (Finset.antidiagonal i.1.2)]
      have hcard_core : Nat.card { seq : D.CoreIdx // seq.2.1.length = i.1.1 } =
          D.a * D.b * D.m ^ i.1.1 := by
        rw [Nat.card_congr (eCore i.1.1), Nat.card_prod, Nat.card_prod,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        simp [mul_assoc]
      rw [hcard_core, Nat.cast_mul, Nat.cast_pow, mul_assoc ((D.a * D.b : ℕ) : ℚ)]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.card_prod, card_list_length_eq, card_list_length_eq,
        D.card_LIdx, D.card_RIdx]
      push_cast; rfl
    rw [hdecomp, mul_assoc (((D.a * D.b : ℕ) : PowerSeries ℚ)),
      show ((D.a * D.b : ℕ) : PowerSeries ℚ) = PowerSeries.C ((D.a * D.b : ℕ) : ℚ) from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hd_le : 2 * d_tape + 1 ≤ d_tape * L + 1 := by nlinarith
    rw [ite_eq_left hd_le]
    have hsub : d_tape * L + 1 - (2 * d_tape + 1) = d_tape * (L - 2) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL2
      simp [Nat.mul_add]
      omega
    rw [hsub, hHMHS2.2 (L - 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_geomSeries_mul_self _ hd i.1, hHS2.2 i.2]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_geomSeries_mul_self _ hd j.1, coeff_geomSeries_mul_self _ hd j.2]
  · have hemp : IsEmpty I_J := ⟨fun ⟨⟨extL, c, extR⟩, h⟩ => by dsimp only at h; omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero,
      mul_assoc (((D.a * D.b : ℕ) : PowerSeries ℚ)),
      show ((D.a * D.b : ℕ) : PowerSeries ℚ) = PowerSeries.C ((D.a * D.b : ℕ) : ℚ) from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hlt : ¬ (2 * d_tape + 1 ≤ d_tape * L + 1) := by nlinarith
    rw [ite_eq_right hlt, mul_zero]

private lemma OneMarkerDecomp.finrank_U₀_hom_exact_neg {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) {n : ℕ}
    (hn_form : ¬ ∃ L : ℕ, 1 ≤ L ∧ d_tape * L + 1 = n) :
    let HS := geomSeries (Fintype.card X) d_tape
    let HM := geomSeries D.m d_tape
    (Module.finrank K (D.U₀_hom d_tape n) : ℚ) =
      PowerSeries.coeff n (((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) -
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) * HS * HS) := by
  intro HS HM
  have hbot : D.U₀_hom d_tape n = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rcases Submodule.mem_map.mp hy.1 with ⟨x, hxM, rfl⟩
    let xM : M_sub K X D.RuleIdx := ⟨x, hxM⟩
    have hx_eq : D.evalAdapted₀ x =
        ∑ p ∈ (D.basisM₀.repr xM).support,
          D.basisM₀.repr xM p • D.evalAdapted₀ (D.basisM₀ p).1 := by
      have h := (D.basisM₀.linearCombination_repr xM).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
      conv_lhs => change D.evalAdapted₀ xM.1; rw [h, AddSubmonoidClass.coe_finsetSum, map_sum]
      simp [SetLike.val_smul, map_smul]
    have hy2 : wtPart (wtB d_tape) n (D.evalAdapted₀ x) = D.evalAdapted₀ x := hy.2
    change D.evalAdapted₀ x = 0
    rw [← hy2, hx_eq, wtPart_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [wtPart_smul]
    have hne : n ≠ d_tape * (p.1.length + p.2.2.length + 1) + 1 := by
      intro heq
      exact hn_form ⟨p.1.length + p.2.2.length + 1, by omega, heq.symm⟩
    rw [← D.evalAdapted₀_basisM₀_mem_wtPart hd p.1 p.2.1 p.2.2,
      gradeProj_gradeProj_ne (wtB d_tape) hne, smul_zero]
  have hfr0 : Module.finrank K (D.U₀_hom d_tape n) = 0 := by
    rw [hbot]; exact finrank_bot K (FreeAlgebra K (X ⊕ Unit))
  have hHS2 := coeff_mul_supported_on_multiples hd
    (fun m hm => coeff_geomSeries_ne_dvd (Fintype.card X) hm)
    (fun m hm => coeff_geomSeries_ne_dvd (Fintype.card X) hm)
  have hHMHS2 := coeff_mul_supported_on_multiples hd
    (fun m hm => coeff_geomSeries_ne_dvd D.m hm) hHS2.1
  have hc1 : PowerSeries.coeff n
      ((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) * (HS * HS)) = 0 := by
    rw [mul_assoc ((D.q : PowerSeries ℚ)),
      show (D.q : PowerSeries ℚ) = PowerSeries.C (D.q : ℚ) from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · have hndiv : ¬ d_tape ∣ (n - (d_tape + 1)) := by
        rintro ⟨k, hk⟩
        have heq : d_tape * (k + 1) + 1 = n := by
          have : n = d_tape * k + (d_tape + 1) := by omega
          linarith
        exact hn_form ⟨k + 1, by omega, heq⟩
      rw [hHS2.1 _ hndiv, mul_zero]
    · simp
  have hc2 : PowerSeries.coeff n
      (((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * (HM * (HS * HS))) = 0 := by
    rw [mul_assoc (((D.a * D.b : ℕ) : PowerSeries ℚ)),
      show ((D.a * D.b : ℕ) : PowerSeries ℚ) = PowerSeries.C ((D.a * D.b : ℕ) : ℚ) from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · have hndiv : ¬ d_tape ∣ (n - (2 * d_tape + 1)) := by
        rintro ⟨k, hk⟩
        have heq : d_tape * (k + 2) + 1 = n := by
          have : n = d_tape * k + (2 * d_tape + 1) := by omega
          linarith
        exact hn_form ⟨k + 2, by omega, heq⟩
      rw [hHMHS2.1 _ hndiv, mul_zero]
    · simp
  rw [hfr0, Nat.cast_zero]
  symm
  rw [sub_mul, sub_mul, map_sub]
  have hc1' : PowerSeries.coeff n ((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) * HS * HS) = 0 := by
    rw [mul_assoc _ HS HS]; exact hc1
  have hc2' : PowerSeries.coeff n (((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM * HS * HS) = 0 := by
    rw [mul_assoc _ HS HS, mul_assoc _ HM (HS * HS)]; exact hc2
  rw [hc1', hc2', sub_zero]

private lemma OneMarkerDecomp.finrank_U₀_hom_exact {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) (n : ℕ) :
    let HS := geomSeries (Fintype.card X) d_tape
    let HM := geomSeries D.m d_tape
    (Module.finrank K (D.U₀_hom d_tape n) : ℚ) =
      PowerSeries.coeff n (((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) -
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) * HS * HS) := by
  intro HS HM
  by_cases hn_form : ∃ L : ℕ, 1 ≤ L ∧ d_tape * L + 1 = n
  · rcases hn_form with ⟨L, hL1, rfl⟩
    let M_L : Submodule K (M_sub K X D.RuleIdx) := Submodule.span K
      { x : M_sub K X D.RuleIdx | ∃ p : List D.LIdx × D.RuleIdx × List D.RIdx,
        p.1.length + p.2.2.length + 1 = L ∧ x = D.basisM₀ p }
    let J_L : Submodule K (M_sub K X D.RuleIdx) := Submodule.span K
      { x : M_sub K X D.RuleIdx | ∃ k : List D.LIdx × D.CoreIdx × List D.RIdx,
        k.1.length + k.2.1.2.1.length + k.2.2.length + 2 = L ∧ x = (D.basisJ₀ k).1 }
    let I_M := { p : List D.LIdx × D.RuleIdx × List D.RIdx // p.1.length + p.2.2.length + 1 = L }
    let basM_L : Module.Basis I_M K M_L := by
      let f : I_M → M_L := fun ⟨p, hp⟩ =>
        ⟨D.basisM₀ p, Submodule.subset_span ⟨p, hp, rfl⟩⟩
      have hli : LinearIndependent K f :=
        LinearIndependent.of_comp M_L.subtype
          (D.basisM₀.linearIndependent.comp (fun p : I_M => p.1) (fun a b h => Subtype.ext h))
      have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
        intro z _
        have hz := z.2
        have hmem : M_L.subtype z ∈ Submodule.span K (M_L.subtype '' Set.range f) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨p, hp, rfl⟩
          exact Submodule.subset_span ⟨f ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
        rw [← Submodule.map_span, Submodule.mem_map] at hmem
        rcases hmem with ⟨z', hz', hz_eq⟩
        rwa [← Subtype.ext hz_eq]
      exact Module.Basis.mk hli hsp
    let I_J := { k : List D.LIdx × D.CoreIdx × List D.RIdx //
      k.1.length + k.2.1.2.1.length + k.2.2.length + 2 = L }
    let basJ_L : Module.Basis I_J K J_L := by
      let f : I_J → J_L := fun x =>
        ⟨(D.basisJ₀ x.1).1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
      have hli : LinearIndependent K f := by
        let _ : AddCommGroup ↥J_L := Submodule.addCommGroup J_L
        rw [linearIndependent_iff']
        intro s g hg i hi
        have hg_sub : ∑ j ∈ s, g j • D.basisJ₀ j.1 = 0 := by
          apply Subtype.ext
          have hval := congrArg J_L.subtype hg
          simpa [f, map_sum, map_smul, SetLike.val_smul] using hval
        have hrepr := congrArg (fun z => (D.basisJ₀.repr z) i.1) hg_sub
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, FunLike.coe_zero, Pi.zero_apply, map_zero] at hrepr
        rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right (fun h => hji (Subtype.ext h.symm)))
          (fun hni => absurd hi hni), ite_eq_left rfl] at hrepr
        exact hrepr
      have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
        intro z _
        have hz := z.2
        have hmem : J_L.subtype z ∈ Submodule.span K (J_L.subtype '' Set.range f) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨k, hk, rfl⟩
          exact Submodule.subset_span ⟨f ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
        rw [← Submodule.map_span, Submodule.mem_map] at hmem
        rcases hmem with ⟨z', hz', hz_eq⟩
        rwa [← Subtype.ext hz_eq]
      exact Module.Basis.mk hli hsp
    have hmap_M : ∀ x : M_L, D.evalAdapted₀ x.1.1 ∈ D.U₀_hom d_tape (d_tape * L + 1) := by
      intro ⟨x, hx⟩
      refine ⟨Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩, ?_⟩
      refine Submodule.span_induction (p := fun z _ =>
        wtPart (wtB d_tape) (d_tape * L + 1) (D.evalAdapted₀ z.1) = D.evalAdapted₀ z.1)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨⟨u, ρ, v⟩, hp, rfl⟩
        rw [← hp]
        exact D.evalAdapted₀_basisM₀_mem_wtPart hd u ρ v
      · simp
      · intro a b _ _ ha hb; simp [map_add, ha, hb]
      · intro c a _ ha; simp [map_smul, ha]
    let T_L : M_L →ₗ[K] D.U₀_hom d_tape (d_tape * L + 1) :=
      { toFun := fun x => ⟨D.evalAdapted₀ x.1.1, hmap_M x⟩
        map_add' := fun x y => by apply Subtype.ext; simp [map_add]
        map_smul' := fun c x => by apply Subtype.ext; simp [map_smul] }
    have hT_surj : LinearMap.range T_L = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨y, hyU, hypart⟩ _
      rcases Submodule.mem_map.mp hyU with ⟨x0, hx0M, rfl⟩
      let xM : M_sub K X D.RuleIdx := ⟨x0, hx0M⟩
      let suppL := (D.basisM₀.repr xM).support.filter
        (fun p : List D.LIdx × D.RuleIdx × List D.RIdx => p.1.length + p.2.2.length + 1 = L)
      let xL : M_sub K X D.RuleIdx := ∑ p ∈ suppL, D.basisM₀.repr xM p • D.basisM₀ p
      have hxL_mem : xL ∈ M_L := Submodule.sum_mem M_L fun p hp =>
        Submodule.smul_mem M_L _ (Submodule.subset_span ⟨p, (Finset.mem_filter.mp hp).2, rfl⟩)
      have hxM_eq : D.evalAdapted₀ x0 =
          ∑ p ∈ (D.basisM₀.repr xM).support,
            D.basisM₀.repr xM p • D.evalAdapted₀ (D.basisM₀ p).1 := by
        have h := (D.basisM₀.linearCombination_repr xM).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
        conv_lhs => change D.evalAdapted₀ xM.1; rw [h, AddSubmonoidClass.coe_finsetSum, map_sum]
        simp [SetLike.val_smul, map_smul]
      have hpart_eval : wtPart (wtB d_tape) (d_tape * L + 1) (D.evalAdapted₀ x0) =
          D.evalAdapted₀ xL.1 := by
        rw [hxM_eq, wtPart_sum]
        have hterm : ∀ p ∈ (D.basisM₀.repr xM).support,
            wtPart (wtB d_tape) (d_tape * L + 1)
              (D.basisM₀.repr xM p • D.evalAdapted₀ (D.basisM₀ p).1) =
            if p ∈ suppL then D.basisM₀.repr xM p • D.evalAdapted₀ (D.basisM₀ p).1 else 0 := by
          intro p hp
          by_cases hmem : p ∈ suppL
          · rw [ite_eq_left hmem, wtPart_smul]
            congr 1
            rw [← (Finset.mem_filter.mp hmem).2]
            exact D.evalAdapted₀_basisM₀_mem_wtPart hd p.1 p.2.1 p.2.2
          · rw [ite_eq_right hmem, wtPart_smul]
            have hneL : p.1.length + p.2.2.length + 1 ≠ L := fun h => hmem (Finset.mem_filter.mpr ⟨hp, h⟩)
            have hne_wt : d_tape * L + 1 ≠ d_tape * (p.1.length + p.2.2.length + 1) + 1 := by
              intro heq
              have := Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel heq)
              exact hneL this.symm
            rw [← D.evalAdapted₀_basisM₀_mem_wtPart hd p.1 p.2.1 p.2.2,
              gradeProj_gradeProj_ne (wtB d_tape) hne_wt, smul_zero]
        have hsub_supp := Finset.sum_subset
          (Finset.filter_subset (fun p => p.1.length + p.2.2.length + 1 = L)
            (D.basisM₀.repr xM).support)
          (f := fun p => if p ∈ suppL then
            (D.basisM₀.repr xM) p • D.evalAdapted₀ ↑(D.basisM₀ p) else 0)
          (fun p _ hp => ite_eq_right hp)
        rw [Finset.sum_congr rfl hterm, ← hsub_supp]
        simp only [xL, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul]
        refine Finset.sum_congr rfl fun p hp => ite_eq_left hp
      refine ⟨⟨xL, hxL_mem⟩, ?_⟩
      apply Subtype.ext
      change D.evalAdapted₀ xL.1 = D.evalAdapted₀ x0
      change wtPart (wtB d_tape) (d_tape * L + 1) (D.evalAdapted₀ x0) = D.evalAdapted₀ x0 at hypart
      rw [← hpart_eval, hypart]
    have hM_support_of_mem : ∀ z ∈ M_L, ∀ p : List D.LIdx × D.RuleIdx × List D.RIdx,
        D.basisM₀.repr z p ≠ 0 → p.1.length + p.2.2.length + 1 = L := by
      intro z hzM p hp
      have h0 : z ∈ Submodule.span K (Set.range fun q : I_M => D.basisM₀ q.1) := by
        refine Submodule.span_le.mpr ?_ hzM
        rintro _ ⟨q, hq, rfl⟩
        exact Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩
      clear hzM
      revert hp
      induction h0 using Submodule.span_induction with
      | mem _ hq =>
        intro hp
        rcases hq with ⟨q, rfl⟩
        rw [D.basisM₀.repr_self] at hp
        by_cases hqp : q.1 = p
        · subst hqp; exact q.2
        · simp [hqp] at hp
      | zero => intro hp; simp at hp
      | add x y _ _ hx hy =>
        intro hp
        rw [map_add, FunLike.coe_add, Pi.add_apply] at hp
        by_cases hx0 : D.basisM₀.repr x p = 0
        · exact hy (fun h => hp (by rw [hx0, h, add_zero]))
        · exact hx hx0
      | smul c x _ hx =>
        intro hp
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hp
        exact hx (right_ne_zero_of_mul hp)
    have hJ_abs : ∀ k, (D.basisJ₀ k).1 = D.abstractCoreEl D.basisM₀ k.1 k.2.1 k.2.2 := fun k =>
      Subtype.ext (by rw [D.basisJ₀_apply, D.coreBasis₀El_eq_abstractCoreEl])
    have hker_eq : LinearMap.ker T_L = J_L.comap M_L.subtype := by
      apply le_antisymm
      · intro ⟨z, hzM⟩ hzker
        have hzker0 : D.evalAdapted₀ z.1 = 0 := congrArg Subtype.val hzker
        have hzJ₀ : z ∈ D.J₀_sub := by
          rw [D.J₀_sub_eq_ker_evalAdapted₀M, LinearMap.mem_ker]
          exact Subtype.ext hzker0
        let zJ : D.J₀_sub := ⟨z, hzJ₀⟩
        have hz_repr : z = ∑ k ∈ (D.basisJ₀.repr zJ).support,
            D.basisJ₀.repr zJ k • (D.basisJ₀ k).1 := by
          have h := (D.basisJ₀.linearCombination_repr zJ).symm
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
          have h' := congrArg D.J₀_sub.subtype h
          simpa only [map_sum, map_smul, Submodule.coe_subtype] using h'
        have hzM_support := hM_support_of_mem z hzM
        have hmem_J : z ∈ J_L := by
          rw [hz_repr]
          refine Submodule.sum_mem J_L fun k hk => Submodule.smul_mem J_L _ (Submodule.subset_span ?_)
          rcases k with ⟨extL, ⟨α, seq, β⟩, extR⟩
          refine ⟨(extL, (α, seq, β), extR), ?_, rfl⟩
          have hcoeff : D.basisM₀.repr z (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR) =
              D.basisJ₀.repr zJ (extL, (α, seq, β), extR) := by
            conv_lhs => rw [hz_repr, map_sum]
            rw [FunLike.coe_sum, Finset.sum_apply,
              Finset.sum_eq_single (extL, (α, seq, β), extR)]
            · rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
                hJ_abs, D.repr_abstractCoreEl_inl,
                ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩, mul_one]
            · rintro ⟨extL', ⟨α', seq', β'⟩, extR'⟩ _ hne
              rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
                hJ_abs, D.repr_abstractCoreEl_inl]
              have hnot : ¬ (extL' = extL ∧ α' = α ∧ seq' = seq ∧ β' = β ∧ extR' = extR) := by
                rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; exact hne rfl
              rw [ite_eq_right hnot, mul_zero]
            · intro hnot
              rw [Finsupp.notMem_support_iff.mp hnot, zero_smul, map_zero, FunLike.coe_zero,
                Pi.zero_apply]
          have hnz : D.basisM₀.repr z (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR) ≠ 0 := by
            rw [hcoeff]
            exact Finsupp.mem_support_iff.mp hk
          have hlen := hzM_support _ hnz
          simp only [List.length_append, List.length_cons, List.length_map] at hlen ⊢
          omega
        exact hmem_J
      · intro ⟨z, hzM⟩ hzJ
        change z ∈ J_L at hzJ
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change D.evalAdapted₀ z.1 = 0
        refine Submodule.span_induction (p := fun w _ => D.evalAdapted₀ w.1 = 0)
          ?_ ?_ ?_ ?_ hzJ
        · rintro _ ⟨k, _, rfl⟩
          rw [D.basisJ₀_apply]
          exact D.evalAdapted₀_coreBasis₀El k.1 k.2.1 k.2.2
        · simp
        · intro a b _ _ ha hb; simp [map_add, ha, hb]
        · intro c a _ ha; simp [map_smul, ha]
    have hJ_le_M : J_L ≤ M_L := by
      dsimp only [J_L]
      rw [Submodule.span_le]
      rintro _ ⟨⟨extL, ⟨α, seq, β⟩, extR⟩, hk, rfl⟩
      have hsub : (D.basisJ₀ (extL, (α, seq, β), extR)).1 =
          D.basisM₀ (extL, Sum.inl α, seq.map D.mixR ++ D.pureR β :: extR) -
            D.basisM₀ (extL ++ [D.pureL α] ++ seq.map D.mixL, Sum.inr (Sum.inl β), extR) +
          ∑ j : Fin seq.length, D.basisM₀
            (extL ++ [D.pureL α] ++ (seq.map D.mixL).take j.1,
              Sum.inr (Sum.inr seq[j]),
              (seq.map D.mixR).drop (j.1 + 1) ++ D.pureR β :: extR) := by
        apply Subtype.ext
        rw [D.basisJ₀_apply, D.coreBasis₀El_eq_basisM₀]
        simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_add, Submodule.coe_sub,
          List.map_take, List.map_drop]
      rw [SetLike.mem_coe, hsub]
      dsimp only at hk
      have mem_M : ∀ (u : List D.LIdx) (ρ : D.RuleIdx) (v : List D.RIdx),
          u.length + v.length + 1 = L → D.basisM₀ (u, ρ, v) ∈ M_L := fun u ρ v h =>
        Submodule.subset_span ⟨(u, ρ, v), h, rfl⟩
      refine Submodule.add_mem _ (Submodule.sub_mem _ (mem_M _ _ _ ?_) (mem_M _ _ _ ?_))
        (Submodule.sum_mem _ fun j _ => mem_M _ _ _ ?_)
      · simp only [List.length_cons, List.length_append, List.length_map]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
          List.length_drop, List.length_map]
        have hj : j.1 < seq.length := j.2
        rw [min_eq_left (le_of_lt hj)]
        omega
    have hker_iso : Module.finrank K (LinearMap.ker T_L) = Module.finrank K J_L := by
      rw [hker_eq]
      let eKer : J_L.comap M_L.subtype ≃ₗ[K] J_L :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hJ_le_M x.2⟩, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact eKer.finrank_eq
    have _ : Finite I_M := by
      let T := (Fin L → Option D.LIdx) × D.RuleIdx × (Fin L → Option D.RIdx)
      let f : I_M → T := fun ⟨⟨u, ρ, v⟩, _⟩ => (fun i => u[i.1]?, ρ, fun i => v[i.1]?)
      refine Finite.of_injective f fun ⟨⟨u₁, ρ₁, v₁⟩, h₁⟩ ⟨⟨u₂, ρ₂, v₂⟩, h₂⟩ heq => ?_
      dsimp only at h₁ h₂
      have hρ : ρ₁ = ρ₂ := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hu : u₁ = u₂ := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < L
        · exact congrFun (Prod.mk.inj heq).1 ⟨i, hi⟩
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have hv : v₁ = v₂ := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < L
        · exact congrFun (Prod.mk.inj (Prod.mk.inj heq).2).2 ⟨i, hi⟩
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      subst hρ; subst hu; subst hv; rfl
    have _ : Finite I_J := by
      let T := (Fin L → Option D.LIdx) × Fin D.a × (Fin L → Option (Fin D.m)) ×
        Fin D.b × (Fin L → Option D.RIdx)
      let f : I_J → T := fun ⟨⟨extL, ⟨α, seq, β⟩, extR⟩, _⟩ =>
        (fun i => extL[i.1]?, α, fun i => seq[i.1]?, β, fun i => extR[i.1]?)
      refine Finite.of_injective f
        fun ⟨⟨u₁, ⟨α₁, s₁, β₁⟩, v₁⟩, h₁⟩ ⟨⟨u₂, ⟨α₂, s₂, β₂⟩, v₂⟩, h₂⟩ heq => ?_
      dsimp only at h₁ h₂
      have hα : α₁ = α₂ := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hβ : β₁ = β₂ := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2).1
      have hu : u₁ = u₂ := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < L
        · exact congrFun (Prod.mk.inj heq).1 ⟨i, hi⟩
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have hs : s₁ = s₂ := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < L
        · exact congrFun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1 ⟨i, hi⟩
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have hv : v₁ = v₂ := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < L
        · exact congrFun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2).2 ⟨i, hi⟩
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      subst hα; subst hβ; subst hu; subst hs; subst hv; rfl
    let _ : Fintype I_M := Fintype.ofFinite I_M
    let _ : Fintype I_J := Fintype.ofFinite I_J
    let _ : Module.Finite K M_L := Module.Finite.of_basis basM_L
    let _ : AddCommGroup ↥M_L := Submodule.addCommGroup M_L
    let _ : AddCommGroup ↥(D.U₀_hom d_tape (d_tape * L + 1)) := Submodule.addCommGroup _
    have hrk := LinearMap.finrank_range_add_finrank_ker T_L
    rw [hT_surj, finrank_top, hker_iso, Module.finrank_eq_nat_card_basis basM_L,
      Module.finrank_eq_nat_card_basis basJ_L] at hrk
    have hfr_U : (Module.finrank K (D.U₀_hom d_tape (d_tape * L + 1)) : ℚ) =
        (Nat.card I_M : ℚ) - (Nat.card I_J : ℚ) := by
      have := congrArg (Nat.cast : ℕ → ℚ) hrk
      push_cast at this
      linarith
    rw [hfr_U, D.card_I_M_eq hd hL1, D.card_I_J_eq hd hL1, sub_mul, sub_mul, map_sub]
    dsimp only [HS, HM]
    simp only [mul_assoc]
  · exact D.finrank_U₀_hom_exact_neg hd hn_form

theorem oneMarker_wtFilteredHilbertSeries {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) {d_tape : ℕ} (hd : 0 < d_tape) :
    (wtFilteredHilbertSeries (wtB d_tape) (oneMarkerSubalgebra W lam) *
      (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
        (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) +
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) *
          geomSeries D.m d_tape) = 1) ∧
    (wtFilteredHilbertSeries (wtB d_tape) (oneMarkerSubalgebra W lam) *
      ((1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
        (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1)) *
          (1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape) +
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1)) =
      1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape) := by
  let HR := wtFilteredHilbertSeries (wtB d_tape) (oneMarkerSubalgebra W lam)
  let HS := geomSeries (Fintype.card X) d_tape
  let HM := geomSeries D.m d_tape
  let HV := PowerSeries.mk fun k => (Module.finrank K (D.V₀ d_tape k) : ℚ)
  have h1 : HR = HS + HV * HR := D.series_HR_eq_HS_add_HV_HR hd
  have h2 : HS * HV = ((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) -
      ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) * HS * HS := by
    ext n
    rw [← D.finrank_U₀_hom_eq hd n, D.finrank_U₀_hom_exact hd n]
  have hHS_inv : HS * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape) = 1 :=
    geomSeries_mul_one_sub (Fintype.card X) d_tape hd
  have hHV : HV = ((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) -
      ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) * HS := by
    have h := congrArg (fun p : PowerSeries ℚ =>
      p * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape)) h2
    calc HV
        = (HS * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape)) * HV := by
          rw [hHS_inv, one_mul]
      _ = (HS * HV) * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape) := by ring
      _ = (((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) -
            ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) *
            HS * HS) * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape) := h
      _ = ((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) -
            ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) *
            (HS * (HS * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape))) := by ring
      _ = ((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) -
            ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) * HS := by
          rw [hHS_inv, mul_one]
  have hHR_sub : HR * (1 - HV) = HS := by
    calc HR * (1 - HV) = HR - HV * HR := by ring
      _ = HS := sub_eq_of_eq_add h1
  have h_geom : HR * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
      (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) +
      ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) = 1 := by
    have hfactor : 1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
        (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) +
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM =
        (1 - HV) * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape) := by
      rw [hHV]
      calc 1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
            (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) +
            ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM
          = (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape) -
            ((D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) -
              ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) *
              (HS * (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape)) := by
            rw [hHS_inv, mul_one]; ring
        _ = _ := by ring
    rw [hfactor, ← mul_assoc, hHR_sub, hHS_inv]
  have hHM_inv : HM * (1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape) = 1 :=
    geomSeries_mul_one_sub D.m d_tape hd
  have h_clear : HR * ((1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
      (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1)) *
        (1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape) +
      ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1)) =
      1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape := by
    have h_eq : ((1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
        (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1)) *
          (1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape) +
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1)) =
        (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
          (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1) +
          ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) * HM) *
          (1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape) := by
      calc _ = (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X ^ d_tape -
            (D.q : PowerSeries ℚ) * PowerSeries.X ^ (d_tape + 1)) *
              (1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape) +
            ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ (2 * d_tape + 1) *
              (HM * (1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ d_tape)) := by
            rw [hHM_inv, mul_one]
        _ = _ := by ring
    rw [h_eq, ← mul_assoc, h_geom, one_mul]
  exact ⟨h_geom, h_clear⟩

theorem oneMarker_filteredHilbertSeries {K X : Type*} [Field K] [Fintype X] [DecidableEq X]
    {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    (filteredHilbertSeries (oneMarkerSubalgebra W lam) *
      (1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X -
        (D.q : PowerSeries ℚ) * PowerSeries.X ^ 2 +
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 3 *
          PowerSeries.mk (fun k => (D.m : ℚ) ^ k)) = 1) ∧
    (filteredHilbertSeries (oneMarkerSubalgebra W lam) *
      ((1 - (Fintype.card X : PowerSeries ℚ) * PowerSeries.X -
        (D.q : PowerSeries ℚ) * PowerSeries.X ^ 2) *
          (1 - (D.m : PowerSeries ℚ) * PowerSeries.X) +
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 3) =
      1 - (D.m : PowerSeries ℚ) * PowerSeries.X) := by
  have hwt := oneMarker_wtFilteredHilbertSeries D one_pos
  have hcongr : wtFilteredHilbertSeries (wtB 1) (oneMarkerSubalgebra W lam) =
      filteredHilbertSeries (oneMarkerSubalgebra W lam) := by
    rw [← wtFilteredHilbertSeries_length_eq]
    exact wtFilteredHilbertSeries_congr (fun w => wtB_one_eq_length w) _
  simp only [hcongr, pow_one, geomSeries_one] at hwt
  exact hwt

theorem oneMarker_filteredHilbertSeries_threeGen_case {K X : Type*} [Field K] [Fintype X]
    [DecidableEq X] {W : Submodule K (FreeAlgebra K (X ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K X ⊔ rightMarkerSpace K X}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    (hs : Fintype.card X = 1) (ha : D.a = 1) (hb : D.b = 1) (hm : D.m = 0) :
    filteredHilbertSeries (oneMarkerSubalgebra W lam) *
      (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) = 1 := by
  have hq : D.q = 2 := by
    have := D.hsum_dim
    omega
  have h := (oneMarker_filteredHilbertSeries D).2
  rw [hs, ha, hb, hm, hq] at h
  simpa using h

end UnifiedHilbertSeries

/-! ### Section 7: Binary Cubic Prefix-Code Specialization (`X = Fin 2`, `d_tape = 2`, OMP-10..12) -/

section BinaryCubicSpecialization

open scoped Classical

private def binCode : Fin 2 ⊕ Unit → List (Fin 2)
  | Sum.inl 0 => [0, 0]
  | Sum.inl 1 => [0, 1]
  | Sum.inr () => [1]

private lemma binCode_isPrefixCode : IsPrefixCode binCode := by
  refine ⟨?_, ?_⟩
  · intro a
    rcases a with x | ⟨⟩
    · fin_cases x <;> simp [binCode]
    · simp [binCode]
  · intro a₁ a₂ hne hpre
    rcases a₁ with x₁ | ⟨⟩ <;> rcases a₂ with x₂ | ⟨⟩
    · fin_cases x₁ <;> fin_cases x₂ <;> simp_all [binCode]
    · fin_cases x₁ <;> simp_all [binCode]
    · fin_cases x₂ <;> simp_all [binCode]
    · exact hne rfl

private lemma flatMap_binCode_injective :
    Function.Injective (fun w : List (Fin 2 ⊕ Unit) => w.flatMap binCode) := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons a₂ t₂ =>
      exfalso
      have hne := binCode_isPrefixCode.1 a₂
      simp [List.flatMap_cons] at h
      exact hne h.1
  | cons a₁ t₁ ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      exfalso
      have hne := binCode_isPrefixCode.1 a₁
      simp [List.flatMap_cons] at h
      exact hne h.1
    | cons a₂ t₂ =>
      simp only [List.flatMap_cons] at h
      have ha : a₁ = a₂ := by
        by_contra hne
        rcases List.append_eq_append_iff.mp h with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
        · exact binCode_isPrefixCode.2 a₁ a₂ hne ⟨s, hs.symm⟩
        · exact binCode_isPrefixCode.2 a₂ a₁ (Ne.symm hne) ⟨s, hs.symm⟩
      subst ha
      have ht : t₁ = t₂ := ih (List.append_cancel_left h)
      subst ht; rfl

private lemma length_flatMap_binCode (w : List (Fin 2 ⊕ Unit)) :
    (w.flatMap binCode).length = wtB 2 w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, ih, ← List.singleton_append, wtB_append]
    rcases a with x | ⟨⟩
    · fin_cases x <;> rfl
    · rfl

/-- The binary cubic prefix-code embedding `FreeAlgebra K (Fin 2 ⊕ Unit) →ₐ[K] FreeAlgebra K (Fin 2)`
sending `inl 0 ↦ x₀²`, `inl 1 ↦ x₀ x₁`, and `inr () ↦ x₁`. -/
noncomputable def binaryCubicEmbed (K : Type*) [CommSemiring K] :
    FreeAlgebra K (Fin 2 ⊕ Unit) →ₐ[K] FreeAlgebra K (Fin 2) :=
  FreeAlgebra.lift K fun a => match a with
    | Sum.inl 0 => FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0
    | Sum.inl 1 => FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1
    | Sum.inr () => FreeAlgebra.ι K 1

@[simp]
lemma binaryCubicEmbed_inl_zero (K : Type*) [CommSemiring K] :
    binaryCubicEmbed K (FreeAlgebra.ι K (Sum.inl 0)) = FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 := by
  simp [binaryCubicEmbed]

@[simp]
lemma binaryCubicEmbed_inl_one (K : Type*) [CommSemiring K] :
    binaryCubicEmbed K (FreeAlgebra.ι K (Sum.inl 1)) = FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 := by
  simp [binaryCubicEmbed]

@[simp]
lemma binaryCubicEmbed_inr (K : Type*) [CommSemiring K] :
    binaryCubicEmbed K (FreeAlgebra.ι K (Sum.inr ())) = FreeAlgebra.ι K 1 := by
  simp [binaryCubicEmbed]

private lemma binaryCubicEmbed_eq_lift_evalWord (K : Type*) [CommSemiring K] :
    binaryCubicEmbed K = FreeAlgebra.lift K (fun a => evalWord (binCode a)) := by
  apply FreeAlgebra.hom_ext
  ext a
  rcases a with x | ⟨⟩
  · fin_cases x <;> simp [binaryCubicEmbed, binCode, evalWord]
  · simp [binaryCubicEmbed, binCode, evalWord]

theorem binaryCubicEmbed_injective (K : Type*) [CommSemiring K] :
    Function.Injective (binaryCubicEmbed K) := by
  rw [binaryCubicEmbed_eq_lift_evalWord]
  exact prefixCode_algHom_injective binCode_isPrefixCode

private lemma binaryCubicEmbed_evalWord {K : Type*} [CommSemiring K]
    (w : List (Fin 2 ⊕ Unit)) :
    binaryCubicEmbed K (evalWord w) = evalWord (w.flatMap binCode) := by
  rw [binaryCubicEmbed_eq_lift_evalWord]
  induction w with
  | nil => simp [evalWord]
  | cons a t ih =>
    rw [List.flatMap_cons, evalWord_append, ← List.singleton_append, evalWord_append,
      map_mul, ih]
    congr 1
    simp [evalWord]

private lemma coeff_zero_local {K A : Type*} [CommSemiring K] (w : List A) :
    coeff w (0 : FreeAlgebra K A) = 0 := by
  have h := coeff_smul w (0 : K) (0 : FreeAlgebra K A)
  simpa using h

private lemma coeff_sum_local {K A ι : Type*} [CommSemiring K] (u : List A)
    (s : Finset ι) (f : ι → FreeAlgebra K A) :
    coeff u (∑ i ∈ s, f i) = ∑ i ∈ s, coeff u (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero_local]
  | insert a s ha ih => simp [Finset.sum_insert ha, coeff_add, ih]

private lemma coeff_binaryCubicEmbed_eq {K : Type*} [CommSemiring K]
    (u : List (Fin 2)) (f : FreeAlgebra K (Fin 2 ⊕ Unit)) :
    coeff u (binaryCubicEmbed K f) =
      ∑ w ∈ (toMA f).coeff.support,
        if (FreeMonoid.toList w).flatMap binCode = u then (toMA f).coeff w else 0 := by
  have hf : f = ∑ w ∈ (toMA f).coeff.support,
      (toMA f).coeff w • evalWord (FreeMonoid.toList w) := by
    have h1 : toMA f = ∑ w ∈ (toMA f).coeff.support,
        MonoidAlgebra.single w ((toMA f).coeff w) := by
      simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single (toMA f)).symm
    have h2 := congrArg toMA.symm h1
    rw [toMA.symm_apply_apply, map_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun w _ => ?_)
    exact toMA_symm_single w ((toMA f).coeff w)
  have hemb : binaryCubicEmbed K f = ∑ w ∈ (toMA f).coeff.support,
      (toMA f).coeff w • evalWord ((FreeMonoid.toList w).flatMap binCode) := by
    conv_lhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, binaryCubicEmbed_evalWord]
  rw [hemb, coeff_sum_local]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [coeff_smul, coeff_evalWord]
  split_ifs <;> simp

private lemma coeff_binaryCubicEmbed_flatten {K : Type*} [CommSemiring K]
    (w₀ : List (Fin 2 ⊕ Unit)) (f : FreeAlgebra K (Fin 2 ⊕ Unit)) :
    coeff (w₀.flatMap binCode) (binaryCubicEmbed K f) = coeff w₀ f := by
  rw [coeff_binaryCubicEmbed_eq]
  have hsingle : (∑ w ∈ (toMA f).coeff.support,
      if (FreeMonoid.toList w).flatMap binCode = w₀.flatMap binCode then
        (toMA f).coeff w else 0) =
      if FreeMonoid.ofList w₀ ∈ (toMA f).coeff.support then
        (toMA f).coeff (FreeMonoid.ofList w₀) else 0 := by
    by_cases hmem : FreeMonoid.ofList w₀ ∈ (toMA f).coeff.support
    · rw [ite_eq_left hmem, Finset.sum_eq_single (FreeMonoid.ofList w₀)]
      · simp
      · intro w _ hne
        rw [ite_eq_right]
        intro heq
        exact hne (by
          have := flatMap_binCode_injective heq
          simpa using congrArg FreeMonoid.ofList this)
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [ite_eq_right]
      intro heq
      have hwl : FreeMonoid.toList w = w₀ := flatMap_binCode_injective heq
      have hwo : w = FreeMonoid.ofList w₀ := by
        simpa using congrArg FreeMonoid.ofList hwl
      exact hmem (hwo ▸ hw)
  rw [hsingle]
  split_ifs with hmem
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hmem).symm

private lemma coeff_binaryCubicEmbed_of_not_mem {K : Type*} [CommSemiring K]
    {u : List (Fin 2)} (hu : ¬ ∃ w : List (Fin 2 ⊕ Unit), w.flatMap binCode = u)
    (f : FreeAlgebra K (Fin 2 ⊕ Unit)) :
    coeff u (binaryCubicEmbed K f) = 0 := by
  rw [coeff_binaryCubicEmbed_eq]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [ite_eq_right]
  intro h
  exact hu ⟨FreeMonoid.toList w, h⟩

theorem polyDeg_binaryCubicEmbed_eq_wtDeg {K : Type*} [CommSemiring K]
    (f : FreeAlgebra K (Fin 2 ⊕ Unit)) :
    polyDeg (binaryCubicEmbed K f) = wtDeg (wtB 2) f := by
  apply le_antisymm
  · rw [polyDeg_le_iff]
    intro u hu
    by_cases hex : ∃ w : List (Fin 2 ⊕ Unit), w.flatMap binCode = u
    · rcases hex with ⟨w, rfl⟩
      rw [coeff_binaryCubicEmbed_flatten, coeff_eq_zero_of_wtDeg_lt]
      rw [length_flatMap_binCode] at hu
      exact hu
    · exact coeff_binaryCubicEmbed_of_not_mem hex f
  · rw [wtDeg_le_iff]
    intro w hw
    rw [← coeff_binaryCubicEmbed_flatten w f]
    rw [polyDeg_le_iff.mp (le_rfl : polyDeg (binaryCubicEmbed K f) ≤ polyDeg (binaryCubicEmbed K f))]
    rw [length_flatMap_binCode]
    exact hw

private lemma wtDeg_wtB_le_of_mem_leftMarker {K X : Type*} [Field K]
    {d_tape : ℕ} (_hd : 0 < d_tape) {f : FreeAlgebra K (X ⊕ Unit)}
    (hf : f ∈ leftMarkerSpace K X) :
    wtDeg (wtB d_tape) f ≤ d_tape + 1 := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨x, rfl⟩
    refine le_trans (wtDeg_mul_le (wtB_append d_tape) _ _) ?_
    refine le_trans (Nat.add_le_add (wtDeg_ι_le (wtB d_tape) _) (wtDeg_ι_le (wtB d_tape) _)) ?_
    have h1 : wtB d_tape [Sum.inl x] = d_tape := by
      simp [wtB, wordWt, genWtB]
    have h2 : wtB d_tape [(Sum.inr () : X ⊕ Unit)] = 1 := by
      simp [wtB, wordWt, genWtB]
    change wtB d_tape [Sum.inl x] + wtB d_tape [(Sum.inr () : X ⊕ Unit)] ≤ d_tape + 1
    rw [h1, h2]
  | zero => simp
  | add x y _ _ hx hy => exact le_trans (wtDeg_add_le _ x y) (max_le hx hy)
  | smul c x _ hx => exact le_trans (wtDeg_smul_le _ c x) hx

private lemma wtDeg_wtB_le_of_mem_rightMarker {K X : Type*} [Field K]
    {d_tape : ℕ} (_hd : 0 < d_tape) {f : FreeAlgebra K (X ⊕ Unit)}
    (hf : f ∈ rightMarkerSpace K X) :
    wtDeg (wtB d_tape) f ≤ d_tape + 1 := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨x, rfl⟩
    refine le_trans (wtDeg_mul_le (wtB_append d_tape) _ _) ?_
    refine le_trans (Nat.add_le_add (wtDeg_ι_le (wtB d_tape) _) (wtDeg_ι_le (wtB d_tape) _)) ?_
    have h1 : wtB d_tape [Sum.inl x] = d_tape := by
      simp [wtB, wordWt, genWtB]
    have h2 : wtB d_tape [(Sum.inr () : X ⊕ Unit)] = 1 := by
      simp [wtB, wordWt, genWtB]
    change wtB d_tape [(Sum.inr () : X ⊕ Unit)] + wtB d_tape [Sum.inl x] ≤ d_tape + 1
    rw [h1, h2]; omega
  | zero => simp
  | add x y _ _ hx hy => exact le_trans (wtDeg_add_le _ x y) (max_le hx hy)
  | smul c x _ hx => exact le_trans (wtDeg_smul_le _ c x) hx

private lemma wtDeg_wtB_le_of_mem_sup {K X : Type*} [Field K]
    {d_tape : ℕ} (hd : 0 < d_tape) {f : FreeAlgebra K (X ⊕ Unit)}
    (hf : f ∈ leftMarkerSpace K X ⊔ rightMarkerSpace K X) :
    wtDeg (wtB d_tape) f ≤ d_tape + 1 := by
  rw [Submodule.mem_sup] at hf
  rcases hf with ⟨u, hu, v, hv, rfl⟩
  exact le_trans (wtDeg_add_le _ u v)
    (max_le (wtDeg_wtB_le_of_mem_leftMarker hd hu) (wtDeg_wtB_le_of_mem_rightMarker hd hv))

theorem binaryCubic_mem_polyDeg_le_three {K : Type*} [Field K]
    {W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))}
    (hW : W ≤ leftMarkerSpace K (Fin 2) ⊔ rightMarkerSpace K (Fin 2))
    (lam : W →ₗ[K] K) :
    (∀ x : Fin 2, polyDeg (binaryCubicEmbed K (FreeAlgebra.ι K (Sum.inl x))) ≤ 3) ∧
      (∀ w : W, polyDeg (binaryCubicEmbed K (w.1 + lam w • markerZ K (Fin 2))) ≤ 3) ∧
      (∀ x : Fin 2, binaryCubicEmbed K (FreeAlgebra.ι K (Sum.inl x)) ∈
        Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)) ∧
      (∀ w : W, binaryCubicEmbed K (w.1 + lam w • markerZ K (Fin 2)) ∈
        Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)) ∧
      Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam) =
        Algebra.adjoin K ((Set.range fun x : Fin 2 =>
          binaryCubicEmbed K (FreeAlgebra.ι K (Sum.inl x))) ∪
          Set.range fun w : W => binaryCubicEmbed K (w.1 + lam w • markerZ K (Fin 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [polyDeg_binaryCubicEmbed_eq_wtDeg]
    refine le_trans (wtDeg_ι_le (wtB 2) (Sum.inl x)) ?_
    have h : wtB 2 [Sum.inl x] = 2 := by simp [wtB, wordWt, genWtB]
    omega
  · intro w
    rw [polyDeg_binaryCubicEmbed_eq_wtDeg]
    refine le_trans (wtDeg_add_le (wtB 2) _ _) (max_le (wtDeg_wtB_le_of_mem_sup (by decide) (hW w.2)) ?_)
    refine le_trans (wtDeg_smul_le (wtB 2) _ _) (le_trans (wtDeg_ι_le (wtB 2) (Sum.inr ())) ?_)
    have h : wtB 2 [(Sum.inr () : Fin 2 ⊕ Unit)] = 1 := by simp [wtB, wordWt, genWtB]
    omega
  · intro x
    refine Subalgebra.mem_map.mpr ⟨FreeAlgebra.ι K (Sum.inl x), ?_, rfl⟩
    exact Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)
  · intro w
    refine Subalgebra.mem_map.mpr ⟨w.1 + lam w • markerZ K (Fin 2), ?_, rfl⟩
    exact Algebra.subset_adjoin (Or.inr ⟨w, rfl⟩)
  · rw [oneMarkerSubalgebra, AlgHom.map_adjoin, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl

theorem filteredHilbertSeries_binaryCubic_eq {K : Type*} [Field K]
    (R : Subalgebra K (FreeAlgebra K (Fin 2 ⊕ Unit))) :
    filteredHilbertSeries (Subalgebra.map (binaryCubicEmbed K) R) =
      wtFilteredHilbertSeries (wtB 2) R := by
  rw [← wtFilteredHilbertSeries_length_eq]
  apply PowerSeries.ext
  intro n
  rw [wtFilteredHilbertSeries, wtFilteredHilbertSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hfin : ∀ k, Module.finrank K
      (wtFilteredSubmodule List.length (Subalgebra.map (binaryCubicEmbed K) R) k) =
      Module.finrank K (wtFilteredSubmodule (wtB 2) R k) := by
    intro k
    let eR := subalgebraMapEquivOfInj (binaryCubicEmbed K) (binaryCubicEmbed_injective K) R
    let ek : wtFilteredSubmodule (wtB 2) R k ≃ₗ[K]
        wtFilteredSubmodule List.length (Subalgebra.map (binaryCubicEmbed K) R) k :=
      { toFun := fun ⟨x, hx⟩ => ⟨eR x, by
          change polyDeg (binaryCubicEmbed K x.1) ≤ k
          rw [polyDeg_binaryCubicEmbed_eq_wtDeg]
          exact hx⟩
        invFun := fun ⟨y, hy⟩ => ⟨eR.symm y, by
          have hy' : polyDeg y.1 ≤ k := hy
          have hy'' : polyDeg (binaryCubicEmbed K (eR.symm y).1) ≤ k := by
            have heq : binaryCubicEmbed K (eR.symm y).1 = y.1 := by
              have h := congrArg Subtype.val (eR.apply_symm_apply y)
              exact h
            rwa [heq]
          change wtDeg (wtB 2) (eR.symm y).1 ≤ k
          rwa [← polyDeg_binaryCubicEmbed_eq_wtDeg]⟩
        map_add' := fun x y => by
          apply Subtype.ext
          exact eR.map_add x.1 y.1
        map_smul' := fun c x => by
          apply Subtype.ext
          exact eR.toLinearEquiv.map_smul c x.1
        left_inv := fun ⟨x, _⟩ => Subtype.ext (eR.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (eR.apply_symm_apply y) }
    exact ek.finrank_eq.symm
  cases n with
  | zero => simp [wtFilteredHilbertCoeff, hfin]
  | succ k => simp [wtFilteredHilbertCoeff, hfin]

theorem binaryCubic_isFree_iff {K : Type*} [Field K]
    {W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K (Fin 2) ⊔ rightMarkerSpace K (Fin 2)}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    IsFreeFinAlgSubalgebra (Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)) ↔
      D.a * D.b = 0 := by
  rw [← isFreeFinAlgSubalgebra_of_inj_subalgebra_embed (binaryCubicEmbed K)
    (binaryCubicEmbed_injective K) (oneMarkerSubalgebra W lam)]
  exact oneMarker_isFree_iff D

theorem binaryCubic_isFreeAlg_iff.{u, w} {K : Type u} [Field K]
    {W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K (Fin 2) ⊔ rightMarkerSpace K (Fin 2)}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    IsFreeAlgSubalgebra.{u, 0, w}
      (Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)) ↔ D.a * D.b = 0 := by
  rw [← isFreeAlgSubalgebra_of_inj_subalgebra_embed.{u, 0, 0, w} (binaryCubicEmbed K)
    (binaryCubicEmbed_injective K) (oneMarkerSubalgebra W lam)]
  exact oneMarker_isFreeAlg_iff.{u, 0, w} D

theorem binaryCubic_isFreeRing_iff.{u, w} {K : Type u} [Field K]
    {W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K (Fin 2) ⊔ rightMarkerSpace K (Fin 2)}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    IsFreeRingSubalgebra.{u, 0, w}
      (Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)) ↔ D.a * D.b = 0 := by
  rw [isFreeRingSubalgebra_iff_isFreeAlgSubalgebra.{u, 0, w}]
  exact binaryCubic_isFreeAlg_iff.{u, w} D

theorem binaryCubic_isFinitelyPresented_iff {K : Type*} [Field K]
    {W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K (Fin 2) ⊔ rightMarkerSpace K (Fin 2)}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    IsFinitelyPresentedAlg K
      (Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)) ↔
      D.a * D.b = 0 ∨ D.m = 0 := by
  rw [← isFinitelyPresentedAlg_of_inj_subalgebra_embed (binaryCubicEmbed K)
    (binaryCubicEmbed_injective K) (oneMarkerSubalgebra W lam)]
  exact oneMarker_isFinitelyPresented_iff D

/-- Canonical displayed presentation homomorphism from `FreeAlgebra K (Fin 2 ⊕ ι)` onto
the binary cubic subalgebra `Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)`
for any basis `bW : Module.Basis ι K W`. -/
noncomputable def binaryCubicDisplayedEval {K : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))) (lam : W →ₗ[K] K)
    {ι : Type*} (bW : Module.Basis ι K W) :
    FreeAlgebra K (Fin 2 ⊕ ι) →ₐ[K]
      Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam) :=
  (subalgebraMapEquivOfInj (binaryCubicEmbed K) (binaryCubicEmbed_injective K)
    (oneMarkerSubalgebra W lam)).toAlgHom.comp (oneMarkerDisplayedEval W lam bW)

lemma binaryCubicDisplayedEval_surjective {K : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))) (lam : W →ₗ[K] K)
    {ι : Type*} (bW : Module.Basis ι K W) :
    Function.Surjective (binaryCubicDisplayedEval W lam bW) := by
  exact (subalgebraMapEquivOfInj (binaryCubicEmbed K) (binaryCubicEmbed_injective K)
    (oneMarkerSubalgebra W lam)).surjective.comp (oneMarkerDisplayedEval_surjective W lam bW)

private lemma ker_binaryCubicDisplayedEval {K : Type*} [Field K]
    (W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))) (lam : W →ₗ[K] K)
    {ι : Type*} (bW : Module.Basis ι K W) :
    TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom =
      TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom := by
  ext x
  simp only [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    binaryCubicDisplayedEval, AlgHom.comp_apply]
  constructor
  · intro hx
    exact (subalgebraMapEquivOfInj (binaryCubicEmbed K) (binaryCubicEmbed_injective K)
      (oneMarkerSubalgebra W lam)).injective (by simpa using hx)
  · intro hx
    simp [hx]

theorem binaryCubic_minimal_presentation {K : Type*} [Field K]
    {W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K (Fin 2) ⊔ rightMarkerSpace K (Fin 2)}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam)
    {q : ℕ} (bW : Module.Basis (Fin q) K W) :
    ∃ coreRel : (Fin D.a × List (Fin D.m) × Fin D.b) → FreeAlgebra K (Fin 2 ⊕ Fin q),
      Function.Injective coreRel ∧
      TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom =
        TwoSidedIdeal.span (Set.range coreRel) ∧
      (∀ α seq β, wtDeg (wtA 2) (coreRel (α, seq, β)) = 2 * seq.length + 5) ∧
      (∀ c, gradeProj inrCount 1 (coreRel c) = coreRel c) ∧
      (lam = 0 → ∀ α seq β,
        wtPart (wtA 2) (2 * seq.length + 5) (coreRel (α, seq, β)) = coreRel (α, seq, β)) ∧
      (∀ k : ℕ, Nat.card { c : Fin D.a × List (Fin D.m) × Fin D.b | c.2.1.length = k } =
        D.a * D.b * D.m ^ k) ∧
      Nonempty ((oneMarkerDisplayedJ W lam bW ⧸ oneMarkerDisplayedBimod W lam bW) ≃ₗ[K]
        ((Fin D.a × List (Fin D.m) × Fin D.b) →₀ K)) ∧
      (∀ G : Finset (FreeAlgebra K (Fin 2 ⊕ Fin q)),
        TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span ↑G →
          (D.m = 0 → D.a * D.b ≤ G.card) ∧ ¬ (0 < D.a * D.b ∧ 0 < D.m)) ∧
      (∀ G : Set (FreeAlgebra K (Fin 2 ⊕ Fin q)),
        TwoSidedIdeal.ker (binaryCubicDisplayedEval W lam bW).toRingHom = TwoSidedIdeal.span G →
          (D.m = 0 → G.Finite → D.a * D.b ≤ G.ncard) ∧
            (0 < D.a * D.b → 0 < D.m → G.Infinite)) := by
  let Ψ := D.markerBasisChangeEquiv bW
  let coreRel : (Fin D.a × List (Fin D.m) × Fin D.b) → FreeAlgebra K (Fin 2 ⊕ Fin q) :=
    fun c => Ψ (D.coreRel c)
  have hcomp := D.oneMarkerDisplayedEval_comp_markerBasisChangeEquiv bW
  have hker_one : TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom =
      TwoSidedIdeal.span (Set.range coreRel) := by
    apply le_antisymm
    · intro x hx
      have hx0 : D.evalAdapted (Ψ.symm x) = 0 := by
        have h1 : (oneMarkerDisplayedEval W lam bW) (Ψ (Ψ.symm x)) = 0 := by
          simpa using (TwoSidedIdeal.mem_ker _).mp hx
        have h2 := congrArg (fun z : oneMarkerSubalgebra W lam => z.1) h1
        have hcomp_pt := congrArg (fun z : oneMarkerSubalgebra W lam => z.1)
          (AlgHom.congr_fun hcomp (Ψ.symm x))
        simpa [Ψ] using hcomp_pt.symm.trans h2
      have hx_span : Ψ.symm x ∈ TwoSidedIdeal.span (Set.range D.coreRel) := by
        rw [← D.ker_evalAdapted_eq_span_coreRel]
        exact (TwoSidedIdeal.mem_ker _).mpr hx0
      have hle : TwoSidedIdeal.span (Set.range D.coreRel) ≤
          TwoSidedIdeal.comap Ψ.toRingEquiv.toRingHom (TwoSidedIdeal.span (Set.range coreRel)) := by
        refine TwoSidedIdeal.span_le.mpr ?_
        intro y hy
        rcases hy with ⟨c, rfl⟩
        change D.coreRel c ∈ TwoSidedIdeal.comap Ψ.toRingEquiv.toRingHom
          (TwoSidedIdeal.span (Set.range coreRel))
        rw [TwoSidedIdeal.mem_comap]
        exact TwoSidedIdeal.subset_span ⟨c, rfl⟩
      have hmemI := (TwoSidedIdeal.mem_comap Ψ.toRingEquiv.toRingHom).mp (hle hx_span)
      change Ψ (Ψ.symm x) ∈ TwoSidedIdeal.span (Set.range coreRel) at hmemI
      rwa [Ψ.apply_symm_apply] at hmemI
    · refine TwoSidedIdeal.span_le.mpr ?_
      intro y hy
      rcases hy with ⟨c, rfl⟩
      change coreRel c ∈ TwoSidedIdeal.ker (oneMarkerDisplayedEval W lam bW).toRingHom
      rw [TwoSidedIdeal.mem_ker _]
      apply Subtype.ext
      change ((oneMarkerDisplayedEval W lam bW).comp Ψ.toAlgHom (D.coreRel c)).1 = 0
      rw [hcomp]
      change D.evalAdapted (D.coreRel c) = 0
      exact D.evalAdapted_coreRel c
  have homp := oneMarker_minimal_presentation D bW
  rcases homp with ⟨_, _, _, _, _, _, hcard, hbim, hfin, hset⟩
  refine ⟨coreRel, Ψ.injective.comp D.coreRel_injective, ?_, ?_, ?_, ?_, hcard, hbim, ?_, ?_⟩
  · rw [ker_binaryCubicDisplayedEval, hker_one]
  · intro α seq β
    have hwt := D.wtDeg_wtA_markerBasisChangeEquiv bW 2 (D.coreRel (α, seq, β))
    have hcr := (D.coreRel_wtPart_wtA (by decide : 0 < 2) (α, seq, β)).1
    dsimp only [coreRel, Ψ]
    rw [hwt, hcr]
  · intro c
    dsimp only [coreRel, Ψ]
    rw [D.gradeProj_inrCount_markerBasisChangeEquiv, D.coreRel_inrCount]
  · intro hlam α seq β
    have hwt := D.gradeProj_wtA_markerBasisChangeEquiv bW 2 (2 * seq.length + 5)
      (D.coreRel (α, seq, β))
    have hpart := (D.coreRel_wtPart_wtA (by decide : 0 < 2) (α, seq, β)).2
    have hzero : D.coreRel (α, seq, β) = D.coreRel₀ (α, seq, β) :=
      D.coreRel_eq_coreRel₀_of_lam_zero hlam (α, seq, β)
    dsimp only [coreRel, Ψ]
    have h25 : 2 * seq.length + 2 * 2 + 1 = 2 * seq.length + 5 := by omega
    rw [hwt, ← h25, hpart, ← hzero]
  · intro G hG
    rw [ker_binaryCubicDisplayedEval] at hG
    exact hfin G hG
  · intro G hG
    rw [ker_binaryCubicDisplayedEval] at hG
    exact hset G hG

theorem binaryCubic_filteredHilbertSeries {K : Type*} [Field K]
    {W : Submodule K (FreeAlgebra K (Fin 2 ⊕ Unit))}
    {hW : W ≤ leftMarkerSpace K (Fin 2) ⊔ rightMarkerSpace K (Fin 2)}
    {lam : W →ₗ[K] K} (D : OneMarkerDecomp W hW lam) :
    (filteredHilbertSeries (Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)) *
      (1 - 2 * PowerSeries.X ^ 2 - (D.q : PowerSeries ℚ) * PowerSeries.X ^ 3 +
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 5 *
          PowerSeries.mk (fun k => if k % 2 = 0 then (D.m : ℚ) ^ (k / 2) else 0)) = 1) ∧
    (filteredHilbertSeries (Subalgebra.map (binaryCubicEmbed K) (oneMarkerSubalgebra W lam)) *
      ((1 - 2 * PowerSeries.X ^ 2 - (D.q : PowerSeries ℚ) * PowerSeries.X ^ 3) *
          (1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ 2) +
        ((D.a * D.b : ℕ) : PowerSeries ℚ) * PowerSeries.X ^ 5) =
      1 - (D.m : PowerSeries ℚ) * PowerSeries.X ^ 2) := by
  have hwt := oneMarker_wtFilteredHilbertSeries D (by decide : 0 < 2)
  rw [← filteredHilbertSeries_binaryCubic_eq (oneMarkerSubalgebra W lam), Fintype.card_fin] at hwt
  simp only [Nat.cast_ofNat, geomSeries_two] at hwt
  exact hwt

end BinaryCubicSpecialization

end DecidingAbstractFreenessFull



