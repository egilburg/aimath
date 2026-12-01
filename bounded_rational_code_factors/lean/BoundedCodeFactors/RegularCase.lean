import BoundedCodeFactors.Mass

/-!
# Regular-Input Factorization (Theorem 2, Section 3.1)

This module formalizes Section 3 and Section 3.1 of the manuscript (*Theorem 2: The
regular-input question*, pp. 2–3):
- `PartialDFA A σ`: partial deterministic finite automaton (allowing partial transitions
  `step : σ → A → Option σ`), plus `PartialDFA.toDFA` showing any language recognized
  by a finite `PartialDFA` is `Language.IsRegular` and conversely every total `DFA` yields
  a `PartialDFA` of the exact same state cardinality `d = Fintype.card σ`.
- Suffix construction for a regular maximal code `C`:
  `Y := Suff (WordMonoid C)`, `H := {w | w ≠ [] ∧ w ∉ Y ∧ w.tail ∈ Y}`.
  - `Y` is regular, suffix-closed, and `[] ∈ Y`.
  - `H` is a regular suffix code (`H_isSuffixCode`, `H_isRegular`).
  - `(1 - A) * Y = 1 - H` (`one_sub_alpha_mul_Y`).
  - With `P = wsChar (WordMonoid H)` and `Q = wsMul (wsChar Y) (wsSub wsOne (wsChar C))`:
    `P * (A - 1) * Q = C - 1` (`P_mul_alpha_sub_one_mul_Q`).
- Coefficient bounds:
  `∀ w, 1 - (Fintype.card σ : ℤ) ≤ Q w ∧ Q w ≤ 1` for ANY `PartialDFA` of finite state space
  `σ` recognizing `WordMonoid C` (including a partial trim automaton!).
- Thinness (nondensity) of `P` and `Q`:
  - `P_thin`: via `y_m = μ(Y ∩ A^m)` decreasing and `(L+1) y_m ≥ s^{-L}` → `μ(H) < 1`
    → `μ(H*) < ∞` + Lemma 3.
  - `Q_thin`: via `Q⁺ ⊆ Suff C` (`Q_pos_subset_suff`), `r`-weighted `μ_r(Q⁻) ≤ μ_r(Q⁺) ≤ μ(Q⁺)`
    monotone convergence as `r ↑ 1`, and regularity of `wsSupport Q` (`Q_support_isRegular`) + Lemma 3.
- **Theorem 2** (`theorem_2_regular_maximal_code_factorization`).
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis
open Computability

section PartialDFA

/-- A partial deterministic finite automaton over alphabet `A` and state space `σ`.
Unlike Mathlib's total `DFA`, `step : σ → A → Option σ` may be undefined (`none`),
modeling partial trim automata faithfully as in Theorem 2. -/
structure PartialDFA (A : Type*) (σ : Type*) where
  step : σ → A → Option σ
  start : Option σ
  accept : Set σ

namespace PartialDFA

variable {A : Type*} {σ : Type*} (M : PartialDFA A σ)

/-- Run a `PartialDFA` from an optional state along a word `w`. -/
def evalOpt : Option σ → List A → Option σ
  | none, _ => none
  | some s, [] => some s
  | some s, a :: w => evalOpt (M.step s a) w

@[simp]
theorem evalOpt_none (w : List A) : M.evalOpt none w = none := by
  cases w <;> rfl

@[simp]
theorem evalOpt_some_nil (s : σ) : M.evalOpt (some s) [] = some s := rfl

@[simp]
theorem evalOpt_some_cons (s : σ) (a : A) (w : List A) :
    M.evalOpt (some s) (a :: w) = M.evalOpt (M.step s a) w := rfl

theorem evalOpt_append (q : Option σ) (u v : List A) :
    M.evalOpt q (u ++ v) = M.evalOpt (M.evalOpt q u) v := by
  induction u generalizing q with
  | nil => cases q <;> simp
  | cons a u ih =>
    cases q with
    | none => simp
    | some s => simp [ih]

/-- Language accepted by a `PartialDFA`. -/
def accepts : Set (List A) :=
  {w | ∃ s, M.evalOpt M.start w = some s ∧ s ∈ M.accept}

/-- Embed any total `DFA` as a `PartialDFA` with the exact same state space `σ`. -/
def ofDFA (D : DFA A σ) : PartialDFA A σ where
  step s a := some (D.step s a)
  start := some D.start
  accept := D.accept

theorem accepts_ofDFA (D : DFA A σ) : (ofDFA D).accepts = (D.accepts : Set (List A)) := by
  ext w
  have heval : ∀ (u : List A) (s : σ), (ofDFA D).evalOpt (some s) u = some (D.evalFrom s u) := by
    intro u
    induction u with
    | nil => intro s; rfl
    | cons a u ih =>
      intro s
      change (ofDFA D).evalOpt (some (D.step s a)) u = some (D.evalFrom (D.step s a) u)
      exact ih (D.step s a)
  simp only [accepts, Set.mem_ofPred_eq]
  change (∃ s, (ofDFA D).evalOpt (some D.start) w = some s ∧ s ∈ D.accept) ↔
    D.evalFrom D.start w ∈ D.accept
  rw [heval w D.start]
  simp

/-- Complete a `PartialDFA` into a total `DFA` on `Option σ` accepting the same language. -/
def toDFA : DFA A (Option σ) where
  step q a := match q with
    | none => none
    | some s => M.step s a
  start := M.start
  accept := {q | ∃ s, q = some s ∧ s ∈ M.accept}

theorem accepts_toDFA : (M.toDFA.accepts : Set (List A)) = M.accepts := by
  ext w
  have heval : ∀ (u : List A) (q : Option σ), M.toDFA.evalFrom q u = M.evalOpt q u := by
    intro u
    induction u with
    | nil => intro q; cases q <;> rfl
    | cons a u ih =>
      intro q
      cases q with
      | none =>
        rw [DFA.evalFrom_cons]
        have hstep : M.toDFA.step none a = none := rfl
        rw [hstep, ih none, evalOpt_none, evalOpt_none]
      | some s =>
        rw [DFA.evalFrom_cons]
        have hstep : M.toDFA.step (some s) a = M.step s a := rfl
        rw [hstep, ih (M.step s a)]
        rfl
  simp only [DFA.mem_accepts, DFA.eval, heval, accepts]
  change (∃ s, M.evalOpt M.start w = some s ∧ s ∈ M.accept) ↔
    ∃ s, M.evalOpt M.start w = some s ∧ s ∈ M.accept
  rfl

end PartialDFA

end PartialDFA

section SuffixConstruction

variable {A : Type*}

/-- `Y = Suff (C*)`: suffixes of words in `C*`. -/
def suffStar (C : Set (List A)) : Set (List A) :=
  Suff (WordMonoid C)

/-- `H` consists of nonempty words `w ∉ Y` whose tail `w.tail` belongs to `Y`. -/
def suffBoundary (C : Set (List A)) : Set (List A) :=
  {w | w ≠ [] ∧ w ∉ suffStar C ∧ w.tail ∈ suffStar C}

theorem nil_mem_suffStar (C : Set (List A)) : [] ∈ suffStar C :=
  ⟨[], by simp⟩

theorem suffStar_suffix_closed {C : Set (List A)} {u v : List A}
    (h : u ++ v ∈ suffStar C) : v ∈ suffStar C := by
  rcases h with ⟨t, ht⟩
  exact ⟨t ++ u, by simpa [List.append_assoc] using ht⟩

theorem suffStar_isRegular {C : Set (List A)} (hreg : Language.IsRegular C) :
    Language.IsRegular (suffStar C) :=
  isRegular_suff_of_isRegular (isRegular_wordMonoid hreg)

theorem suffBoundary_isRegular {C : Set (List A)} (hreg : Language.IsRegular C) :
    Language.IsRegular (suffBoundary C) := by
  let Y := suffStar C
  have hY : Language.IsRegular Y := suffStar_isRegular hreg
  let oneLen : Set (List A) := {u | u.length = 1}
  have hOneLen : Language.IsRegular oneLen := by
    let D : DFA A (Fin 3) :=
      { step := fun s _ => if s = 0 then 1 else 2
        start := 0
        accept := {1} }
    refine ⟨Fin 3, inferInstance, D, ?_⟩
    ext u
    change (D.eval u = 1) ↔ u.length = 1
    cases u with
    | nil =>
      simp [D, DFA.eval]
    | cons a v =>
      cases v with
      | nil =>
        simp [D, DFA.eval]
      | cons b w =>
        have h2 : ∀ z : List A, D.evalFrom 2 z = 2 := by
          intro z
          induction z with
          | nil => rfl
          | cons c z ih =>
            rw [DFA.evalFrom_cons]
            exact ih
        have hstep : D.eval (a :: b :: w) = 2 := by
          simp [D, DFA.eval, DFA.evalFrom_cons, h2 w]
        rw [hstep]
        simp
  have hEq : suffBoundary C = langMul oneLen Y \ Y := by
    ext w
    simp only [suffBoundary, Set.mem_sdiff, mem_langMul, oneLen, Set.mem_ofPred_eq, Y]
    constructor
    · rintro ⟨hne, hwY, htail⟩
      cases w with
      | nil => exact absurd rfl hne
      | cons a u =>
        refine ⟨⟨[a], rfl, u, htail, rfl⟩, hwY⟩
    · rintro ⟨⟨p, hp, u, hu, rfl⟩, hwY⟩
      cases p with
      | nil => simp at hp
      | cons a t =>
        cases t with
        | nil => exact ⟨by simp, hwY, hu⟩
        | cons b s => simp at hp
  rw [hEq]
  exact isRegular_sdiff (isRegular_langMul hOneLen hY) hY

theorem suffBoundary_isSuffixCode (C : Set (List A)) :
    IsSuffixCode (suffBoundary C) := by
  refine ⟨fun x hx => hx.1, ?_⟩
  intro x hx y hy hsuf
  rcases hx with ⟨hx_ne, hx_notY, _⟩
  rcases hy with ⟨hy_ne, _, hy_tail⟩
  rcases hsuf with ⟨p, hp⟩
  cases p with
  | nil => simpa using hp
  | cons a t =>
    cases y with
    | nil => exact absurd rfl hy_ne
    | cons b u =>
      have hp' : t ++ x = u := by
        have := congrArg List.tail hp
        simpa using this
      have hxY : x ∈ suffStar C := suffStar_suffix_closed (hp' ▸ hy_tail)
      exact absurd hxY hx_notY

/-- Algebraic identity `(1 - A) * Y = 1 - H` as formal series over `ℤ` (Section 3.1). -/
theorem one_sub_alpha_wsMul_suffStar (C : Set (List A)) :
    wsMul (wsSub wsOne (wsAlpha A)) (wsChar (suffStar C) : WordSeries A ℤ) =
      wsSub wsOne (wsChar (suffBoundary C)) := by
  classical
  rw [sub_wsMul, one_wsMul]
  funext w
  simp only [wsSub_apply, wsAlpha_wsMul_apply]
  cases w with
  | nil =>
    have hnilH : ([] : List A) ∉ suffBoundary C := fun h => h.1 rfl
    simp [nil_mem_suffStar, hnilH]
  | cons a u =>
    have hne : a :: u ≠ [] := List.cons_ne_nil a u
    simp only [hne, ↓reduceIte, List.tail_cons, wsOne_cons, zero_sub]
    by_cases h1 : a :: u ∈ suffStar C
    · have h2 : u ∈ suffStar C := suffStar_suffix_closed (u := [a]) (v := u) h1
      have hH : a :: u ∉ suffBoundary C := fun h => h.2.1 h1
      rw [wsChar_mem h1, wsChar_mem h2, wsChar_not_mem hH]
      ring
    · by_cases h2 : u ∈ suffStar C
      · have hH : a :: u ∈ suffBoundary C := ⟨by simp, h1, h2⟩
        rw [wsChar_not_mem h1, wsChar_mem h2, wsChar_mem hH]
        ring
      · have hH : a :: u ∉ suffBoundary C := fun h => h2 h.2.2
        rw [wsChar_not_mem h1, wsChar_not_mem h2, wsChar_not_mem hH]
        ring

/-- `P = H*`, `Q = Y * (1 - C)` satisfies `P * (A - 1) * Q = C - 1`. -/
theorem suffix_factorization_identity {C : Set (List A)} (hC : IsCode C) :
    let P : WordSeries A ℤ := wsChar (WordMonoid (suffBoundary C))
    let Q : WordSeries A ℤ := wsMul (wsChar (suffStar C)) (wsSub wsOne (wsChar C))
    wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q = wsSub (wsChar C) wsOne := by
  let _ := hC
  dsimp only
  have hsub_neg : (wsSub (wsAlpha A) wsOne : WordSeries A ℤ) =
      wsNeg (wsSub wsOne (wsAlpha A)) := by
    funext w
    simp only [wsSub_apply, wsNeg_apply]
    ring
  have hC_neg : (wsSub (wsChar C) wsOne : WordSeries A ℤ) =
      wsNeg (wsSub wsOne (wsChar C)) := by
    funext w
    simp only [wsSub_apply, wsNeg_apply]
    ring
  have hPH : wsMul (wsChar (WordMonoid (suffBoundary C)) : WordSeries A ℤ)
      (wsSub wsOne (wsChar (suffBoundary C))) = wsOne :=
    wsChar_wordMonoid_wsMul_wsOne_sub (suffBoundary_isSuffixCode C).isCode
  rw [hsub_neg, hC_neg, wsMul_neg, neg_wsMul, wsMul_assoc,
    ← wsMul_assoc (wsSub wsOne (wsAlpha A)) (wsChar (suffStar C)) (wsSub wsOne (wsChar C)),
    one_sub_alpha_wsMul_suffStar,
    ← wsMul_assoc (wsChar (WordMonoid (suffBoundary C)))
      (wsSub wsOne (wsChar (suffBoundary C))) (wsSub wsOne (wsChar C)),
    hPH, one_wsMul]

/-- Coefficient bound for `Q = Y * (1 - C)`: if `M` is any finite `PartialDFA` recognizing `C*`,
then `1 - Fintype.card σ ≤ Q w ≤ 1` for every word `w`. -/
theorem suffix_Q_coeff_bounds {C : Set (List A)} (hC : IsCode C)
    {σ : Type*} [Fintype σ] (M : PartialDFA A σ) (hM : M.accepts = WordMonoid C)
    (w : List A) :
    let Q : WordSeries A ℤ := wsMul (wsChar (suffStar C)) (wsSub wsOne (wsChar C))
    (1 - (Fintype.card σ : ℤ)) ≤ Q w ∧ Q w ≤ 1 := by
  classical
  dsimp only
  have hQ : wsMul (wsChar (suffStar C) : WordSeries A ℤ) (wsSub wsOne (wsChar C)) w =
      (wsChar (suffStar C) : WordSeries A ℤ) w -
        wsMul (wsChar (suffStar C) : WordSeries A ℤ) (wsChar C) w := by
    rw [wsMul_sub, wsMul_one, wsSub_apply]
  let cuts : Finset (Fin (w.length + 1)) :=
    Finset.univ.filter (fun i : Fin (w.length + 1) =>
      w.take i.1 ∈ suffStar C ∧ w.drop i.1 ∈ C)
  have hmul : wsMul (wsChar (suffStar C) : WordSeries A ℤ) (wsChar C) w = (cuts.card : ℤ) :=
    wsMul_wsChar_apply_eq_card (suffStar C) C w
  rw [hQ, hmul]
  have hcard_le : cuts.card ≤ Fintype.card σ := by
    have hex_state : ∀ i ∈ cuts, ∃ t : List A, ∃ s : σ,
        t ++ w.take i.1 ∈ WordMonoid C ∧ M.evalOpt M.start t = some s := by
      intro i hi
      have hi_mem := (Finset.mem_filter.mp hi).2
      rcases hi_mem.1 with ⟨t, ht⟩
      have ht_acc : t ++ w.take i.1 ∈ M.accepts := hM.symm ▸ ht
      rcases ht_acc with ⟨sacc, hsacc, _⟩
      rw [PartialDFA.evalOpt_append] at hsacc
      cases hst : M.evalOpt M.start t with
      | none =>
        rw [hst, PartialDFA.evalOpt_none] at hsacc
        cases hsacc
      | some s =>
        exact ⟨t, s, ht, hst⟩
    let pickT : cuts → List A := fun i => Classical.choose (hex_state i.1 i.2)
    let pickS : cuts → σ := fun i => Classical.choose (Classical.choose_spec (hex_state i.1 i.2))
    have hpick : ∀ i : cuts,
        pickT i ++ w.take i.1.1 ∈ WordMonoid C ∧ M.evalOpt M.start (pickT i) = some (pickS i) :=
      fun i => Classical.choose_spec (Classical.choose_spec (hex_state i.1 i.2))
    have hinj : Function.Injective pickS := by
      intro i₁ i₂ hs_eq
      have hi₁_mem := (Finset.mem_filter.mp i₁.2).2
      have hi₂_mem := (Finset.mem_filter.mp i₂.2).2
      have h1 := hpick i₁
      have h2 := hpick i₂
      have ht₁u₂ : pickT i₁ ++ w.take i₂.1.1 ∈ WordMonoid C := by
        have h2_acc : pickT i₂ ++ w.take i₂.1.1 ∈ M.accepts := hM.symm ▸ h2.1
        rcases h2_acc with ⟨sacc, hsacc, hsacc_mem⟩
        rw [PartialDFA.evalOpt_append, h2.2] at hsacc
        have h1_acc : pickT i₁ ++ w.take i₂.1.1 ∈ M.accepts := by
          refine ⟨sacc, ?_, hsacc_mem⟩
          rw [PartialDFA.evalOpt_append, h1.2, hs_eq]
          exact hsacc
        exact hM ▸ h1_acc
      rcases h1.1 with ⟨ws₁, hws₁, hflat₁⟩
      rcases ht₁u₂ with ⟨ws₂, hws₂, hflat₂⟩
      have heq_flat : (ws₁ ++ [w.drop i₁.1.1]).flatten = (ws₂ ++ [w.drop i₂.1.1]).flatten := by
        rw [List.flatten_append, List.flatten_singleton, hflat₁, List.append_assoc,
          List.take_append_drop, List.flatten_append, List.flatten_singleton, hflat₂,
          List.append_assoc, List.take_append_drop]
      have hws_eq := hC.unique (ws₁ := ws₁ ++ [w.drop i₁.1.1]) (ws₂ := ws₂ ++ [w.drop i₂.1.1])
        (fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact hws₁ z hz
          · simp only [List.mem_singleton] at hz; exact hz ▸ hi₁_mem.2)
        (fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact hws₂ z hz
          · simp only [List.mem_singleton] at hz; exact hz ▸ hi₂_mem.2)
        heq_flat
      have hrev := congrArg List.reverse hws_eq
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq] at hrev
      have hdrop_len := congrArg List.length hrev.1
      simp only [List.length_drop] at hdrop_len
      have hi1_le : i₁.1.1 ≤ w.length := Nat.lt_succ_iff.mp i₁.1.2
      have hi2_le : i₂.1.1 ≤ w.length := Nat.lt_succ_iff.mp i₂.1.2
      ext1
      ext
      omega
    have hcard := Fintype.card_le_of_injective pickS hinj
    rwa [Fintype.card_coe] at hcard
  have hnil_acc : ([] : List A) ∈ M.accepts := by
    rw [hM]
    exact nil_mem_wordMonoid C
  rcases hnil_acc with ⟨s₀, hs₀, _⟩
  have hstart_some : ∃ s₁ : σ, M.start = some s₁ := by
    cases hst : M.start with
    | none =>
      rw [hst, PartialDFA.evalOpt_none] at hs₀
      cases hs₀
    | some s₁ => exact ⟨s₁, rfl⟩
  have hσ_pos : 1 ≤ Fintype.card σ := by
    rcases hstart_some with ⟨s₁, _⟩
    exact Fintype.card_pos_iff.mpr ⟨s₁⟩
  constructor
  · by_cases hne : cuts.Nonempty
    · rcases hne with ⟨i, hi⟩
      have hi_mem := (Finset.mem_filter.mp hi).2
      rcases hi_mem.1 with ⟨t, ht⟩
      have hwY : w ∈ suffStar C := by
        refine ⟨t, ?_⟩
        rw [← List.take_append_drop i.1 w, ← List.append_assoc]
        exact append_mem_wordMonoid ht (mem_wordMonoid_of_mem hi_mem.2)
      rw [wsChar_mem hwY]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      by_cases hwY : w ∈ suffStar C
      · rw [wsChar_mem hwY]
        omega
      · rw [wsChar_not_mem hwY]
        omega
  · by_cases hwY : w ∈ suffStar C
    · rw [wsChar_mem hwY]
      omega
    · rw [wsChar_not_mem hwY]
      omega

theorem suffix_Q_bounded {C : Set (List A)} (hC : IsCode C)
    {σ : Type*} [Fintype σ] (M : PartialDFA A σ) (hM : M.accepts = WordMonoid C) :
    IsBoundedInt (wsMul (wsChar (suffStar C)) (wsSub wsOne (wsChar C))) := by
  refine ⟨max 1 (Fintype.card σ), fun w => ?_⟩
  have h := suffix_Q_coeff_bounds hC M hM w
  omega

/-- For a regular maximal code `C`, `P = H*` has thin support (`H*` is thin). -/
theorem suffix_P_isThin [Fintype A] [Nonempty A]
    {C : Set (List A)} (hC : IsMaximalCode C) (hreg : Language.IsRegular C) :
    IsThin (wsSupport (wsChar (WordMonoid (suffBoundary C)) : WordSeries A ℤ)) := by
  classical
  open scoped ENNReal in
  rw [wsSupport_wsChar]
  let Y := suffStar C
  let H := suffBoundary C
  have hY_reg : Language.IsRegular Y := suffStar_isRegular hreg
  have hH_reg : Language.IsRegular H := suffBoundary_isRegular hreg
  have hH_code : IsCode H := (suffBoundary_isSuffixCode C).isCode
  have hfin_len : ∀ k : ℕ, Fintype {w : List A // w.length = k} := fun k =>
    Fintype.ofEquiv (Fin k → A)
      { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        invFun := fun w i => w.1[i.1]'(by rw [w.2]; exact i.2)
        left_inv := fun f => by ext i; simp
        right_inv := fun ⟨w, hw⟩ => by ext1; subst hw; simp }
  let s_nat : ℕ := Fintype.card A
  have hs_nat_pos : 0 < s_nat := Fintype.card_pos (α := A)
  let s : ℝ≥0∞ := (s_nat : ℝ≥0∞)
  have hs_pos : (0 : ℝ≥0∞) < s := Nat.cast_pos.mpr hs_nat_pos
  have hs_ne_top : s ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcard_len : ∀ k : ℕ, @Fintype.card {w : List A // w.length = k} (hfin_len k) = s_nat ^ k := by
    intro k
    let _ : Fintype {w : List A // w.length = k} := hfin_len k
    let e : {w : List A // w.length = k} ≃ (Fin k → A) :=
      { toFun := fun w i => w.1[i.1]'(by rw [w.2]; exact i.2)
        invFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        left_inv := fun ⟨w, hw⟩ => by ext1; subst hw; simp
        right_inv := fun f => by ext i; simp }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hy0 : langMassLen Y 0 = 1 := by
    let _ : Fintype {w : List A // w.length = 0} := hfin_len 0
    have h_univ : (Finset.univ : Finset {w : List A // w.length = 0}) = {⟨[], rfl⟩} := by
      ext ⟨w, hw⟩
      simp [List.length_eq_zero_iff.mp hw]
    rw [langMassLen, tsum_fintype, h_univ, Finset.sum_singleton]
    simp [Y, nil_mem_suffStar, wordMass_nil]
  have hh0 : langMassLen H 0 = 0 := by
    let _ : Fintype {w : List A // w.length = 0} := hfin_len 0
    have h_univ : (Finset.univ : Finset {w : List A // w.length = 0}) = {⟨[], rfl⟩} := by
      ext ⟨w, hw⟩
      simp [List.length_eq_zero_iff.mp hw]
    rw [langMassLen, tsum_fintype, h_univ, Finset.sum_singleton]
    have hnilH : ([] : List A) ∉ H := fun h => h.1 rfl
    simp [hnilH]
  have hstep : ∀ m : ℕ, langMassLen Y (m + 1) + langMassLen H (m + 1) = langMassLen Y m := by
    intro m
    let _ : Fintype {w : List A // w.length = m + 1} := hfin_len (m + 1)
    let _ : Fintype {u : List A // u.length = m} := hfin_len m
    have hpt : ∀ w : {w : List A // w.length = m + 1},
        (if w.1 ∈ Y then wordMass w.1 else 0) + (if w.1 ∈ H then wordMass w.1 else 0) =
          (if w.1.tail ∈ Y then wordMass w.1 else 0) := by
      intro ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | cons a u =>
        simp only [List.tail_cons]
        by_cases h1 : a :: u ∈ Y
        · have h2 : u ∈ Y := suffStar_suffix_closed (u := [a]) (v := u) h1
          have hH : a :: u ∉ H := fun h => h.2.1 h1
          simp [h1, h2, hH]
        · by_cases h2 : u ∈ Y
          · have hH : a :: u ∈ H := ⟨by simp, h1, h2⟩
            simp [h1, h2, hH]
          · have hH : a :: u ∉ H := fun h => h2 h.2.2
            simp [h1, h2, hH]
    rw [langMassLen, langMassLen, ← ENNReal.tsum_add]
    have heq1 : (∑' w : {w : List A // w.length = m + 1},
        ((if w.1 ∈ Y then wordMass w.1 else 0) + (if w.1 ∈ H then wordMass w.1 else 0))) =
        ∑' w : {w : List A // w.length = m + 1},
          (if w.1.tail ∈ Y then wordMass w.1 else 0) :=
      tsum_congr hpt
    rw [heq1]
    let e : {w : List A // w.length = m + 1} ≃ A × {u : List A // u.length = m} :=
      { toFun := fun ⟨w, hw⟩ => match w, hw with
          | [], hw => False.elim (by simp at hw)
          | a :: u, hw => (a, ⟨u, by simpa using hw⟩)
        invFun := fun p => ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
        left_inv := fun ⟨w, hw⟩ => by
          cases w with
          | nil => simp at hw
          | cons a u => rfl
        right_inv := fun ⟨a, ⟨u, hu⟩⟩ => rfl }
    rw [← e.symm.tsum_eq]
    have heq2 : (∑' p : A × {u : List A // u.length = m},
        if (e.symm p).1.tail ∈ Y then wordMass (e.symm p).1 else 0) =
        ∑' p : A × {u : List A // u.length = m},
          s⁻¹ * (if p.2.1 ∈ Y then wordMass p.2.1 else 0) := by
      refine tsum_congr fun ⟨a, ⟨u, hu⟩⟩ => ?_
      change (if u ∈ Y then wordMass (a :: u) else 0) = _
      have hwm : wordMass (a :: u) = s⁻¹ * wordMass u := by
        simpa [wordMass, s, s_nat] using wordMass_append [a] u
      by_cases huY : u ∈ Y <;> simp [huY, hwm]
    rw [heq2, ENNReal.tsum_prod', tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.tsum_mul_left,
      ← mul_assoc]
    rw [show (Fintype.card A : ℝ≥0∞) = s from rfl,
      ENNReal.mul_inv_cancel hs_pos.ne' hs_ne_top, one_mul]
    rfl
  have hy_anti : Antitone (langMassLen Y) := by
    refine antitone_nat_of_succ_le fun m => ?_
    rw [← hstep m]
    exact le_self_add
  have hsum_eq : ∀ N : ℕ,
      langMassLen Y N + ∑ m ∈ Finset.range (N + 1), langMassLen H m = 1 := by
    intro N
    induction N with
    | zero => simp [hy0, hh0]
    | succ N ih =>
      calc
        langMassLen Y (N + 1) + ∑ m ∈ Finset.range (N + 2), langMassLen H m
            = langMassLen Y (N + 1) +
                (∑ m ∈ Finset.range (N + 1), langMassLen H m + langMassLen H (N + 1)) := by
              rw [Finset.sum_range_succ]
        _ = (langMassLen Y (N + 1) + langMassLen H (N + 1)) +
              ∑ m ∈ Finset.range (N + 1), langMassLen H m := by ac_rfl
        _ = langMassLen Y N + ∑ m ∈ Finset.range (N + 1), langMassLen H m := by rw [hstep N]
        _ = 1 := ih
  rcases hY_reg with ⟨σ, hfin, D, hD⟩
  have hbound_path : ∀ s₀ t₀ : σ, (∃ w : List A, D.evalFrom s₀ w = t₀) →
      ∃ w : List A, w.length ≤ Fintype.card σ ∧ D.evalFrom s₀ w = t₀ := by
    intro s₀ t₀ ⟨w, hw⟩
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      subst hn
      by_cases hle : w.length ≤ Fintype.card σ
      · exact ⟨w, hle, hw⟩
      · have hgt : Fintype.card σ < w.length + 1 := by omega
        let f : Fin (w.length + 1) → σ := fun i => D.evalFrom s₀ (w.take i.1)
        have hnot_inj : ¬ Function.Injective f := by
          intro hinj
          have hcard := Fintype.card_le_of_injective f hinj
          rw [Fintype.card_fin] at hcard
          omega
        obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnot_inj
        wlog hlt : i < j generalizing i j
        · exact this j i hij.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
        let w' : List A := w.take i.1 ++ w.drop j.1
        have hw'_len : w'.length < w.length := by
          simp only [w', List.length_append, List.length_take, List.length_drop]
          have hi_lt : i.1 < j.1 := hlt
          have hj_le : j.1 ≤ w.length := by omega
          omega
        have hw'_eval : D.evalFrom s₀ w' = t₀ := by
          have hj_take : D.evalFrom s₀ (w.take j.1) = D.evalFrom s₀ (w.take i.1) := hij.symm
          have hsplit : w.take j.1 ++ w.drop j.1 = w := List.take_append_drop j.1 w
          calc
            D.evalFrom s₀ w' = D.evalFrom (D.evalFrom s₀ (w.take i.1)) (w.drop j.1) :=
              DFA.evalFrom_of_append D s₀ (w.take i.1) (w.drop j.1)
            _ = D.evalFrom (D.evalFrom s₀ (w.take j.1)) (w.drop j.1) := by rw [hj_take]
            _ = D.evalFrom s₀ (w.take j.1 ++ w.drop j.1) :=
              (DFA.evalFrom_of_append D s₀ (w.take j.1) (w.drop j.1)).symm
            _ = D.evalFrom s₀ w := by rw [hsplit]
            _ = t₀ := hw
        exact ih w'.length hw'_len w' hw'_eval rfl
  let L : ℕ := Fintype.card σ
  have hext : ∀ u : List A, ∃ v : List A, v.length ≤ L ∧ u ++ v ∈ Y := by
    intro u
    obtain ⟨w, hwM, p, s', hps⟩ := IsMaximalCode.factor_complete hC u
    have husY : u ++ s' ∈ Y := ⟨p, by
      rw [← List.append_assoc, hps]
      exact hwM⟩
    have hus_acc : u ++ s' ∈ (D.accepts : Set (List A)) := hD.symm ▸ husY
    change D.eval (u ++ s') ∈ D.accept at hus_acc
    rw [DFA.eval, DFA.evalFrom_of_append] at hus_acc
    obtain ⟨v, hv_len, hv_eval⟩ := hbound_path (D.evalFrom D.start u)
      (D.evalFrom (D.evalFrom D.start u) s') ⟨s', rfl⟩
    refine ⟨v, hv_len, ?_⟩
    rw [← hD]
    change D.eval (u ++ v) ∈ D.accept
    rw [DFA.eval, DFA.evalFrom_of_append, hv_eval]
    exact hus_acc
  have hy_lb : ∀ m : ℕ, s⁻¹ ^ L ≤ ((L + 1 : ℕ) : ℝ≥0∞) * langMassLen Y m := by
    intro m
    let _ : Fintype {u : List A // u.length = m} := hfin_len m
    let _ : ∀ j : Finset.Icc m (m + L), Fintype {z : List A // z.length = j.1} :=
      fun j => hfin_len j.1
    let SubT := Σ j : Finset.Icc m (m + L), {z : {z : List A // z.length = j.1} // z.1 ∈ Y}
    let _ : Fintype SubT := inferInstance
    let extV : {u : List A // u.length = m} → List A := fun u => Classical.choose (hext u.1)
    have hextV : ∀ u : {u : List A // u.length = m},
        (extV u).length ≤ L ∧ u.1 ++ extV u ∈ Y := fun u => Classical.choose_spec (hext u.1)
    have hlen_ext : ∀ u : {u : List A // u.length = m},
        m ≤ (u.1 ++ extV u).length ∧ (u.1 ++ extV u).length ≤ m + L := by
      intro u
      have h1 := (hextV u).1
      rw [List.length_append, u.2]
      omega
    let φ : {u : List A // u.length = m} → SubT := fun u =>
      ⟨⟨(u.1 ++ extV u).length, Finset.mem_Icc.mpr (hlen_ext u)⟩,
        ⟨⟨u.1 ++ extV u, rfl⟩, (hextV u).2⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro u₁ u₂ heq
      have hval : u₁.1 ++ extV u₁ = u₂.1 ++ extV u₂ := congrArg (fun x : SubT => x.2.1.1) heq
      have htake := congrArg (List.take m) hval
      rw [List.take_left' u₁.2, List.take_left' u₂.2] at htake
      exact Subtype.ext htake
    let cardLenY : ℕ → ℕ := fun j =>
      let _ : Fintype {z : List A // z.length = j} := hfin_len j
      (Finset.univ.filter (fun z : {z : List A // z.length = j} => z.1 ∈ Y)).card
    have hcard_le : s_nat ^ m ≤ ∑ j ∈ Finset.Icc m (m + L), cardLenY j := by
      have h1 := Fintype.card_le_of_injective φ hφ_inj
      rw [hcard_len m, Fintype.card_sigma] at h1
      have hcongr : ∀ j : Finset.Icc m (m + L),
          Fintype.card {z : {z : List A // z.length = j.1} // z.1 ∈ Y} = cardLenY j.1 := by
        intro j
        dsimp [cardLenY]
        let _ : Fintype {z : List A // z.length = j.1} := hfin_len j.1
        rw [Fintype.card_subtype]
      simp_rw [hcongr] at h1
      rwa [Finset.sum_coe_sort (Finset.Icc m (m + L)) cardLenY] at h1
    have hcard_enn : (s ^ m : ℝ≥0∞) ≤ ∑ j ∈ Finset.Icc m (m + L), (cardLenY j : ℝ≥0∞) := by
      have h1 : (s_nat ^ m : ℝ≥0∞) ≤ ((∑ j ∈ Finset.Icc m (m + L), cardLenY j : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hcard_le
      simpa [s, Nat.cast_pow, Nat.cast_sum] using h1
    have hmass_j : ∀ j ∈ Finset.Icc m (m + L),
        (cardLenY j : ℝ≥0∞) * s⁻¹ ^ (m + L) ≤ langMassLen Y j := by
      intro j hj
      have hj_le : j ≤ m + L := (Finset.mem_Icc.mp hj).2
      let _ : Fintype {z : List A // z.length = j} := hfin_len j
      let S_j : Finset {z : List A // z.length = j} :=
        Finset.univ.filter (fun z => z.1 ∈ Y)
      have hlen_eq : langMassLen Y j = (S_j.card : ℝ≥0∞) * s⁻¹ ^ j := by
        rw [langMassLen, tsum_fintype, ← Finset.sum_filter]
        have hconst : ∀ z ∈ S_j, wordMass z.1 = s⁻¹ ^ j := by
          intro z _
          simp [wordMass, s, s_nat, z.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hlen_eq]
      have hpow_le : s⁻¹ ^ (m + L) ≤ s⁻¹ ^ j := by
        have hinv_le : s⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr hs_nat_pos)
        exact pow_le_pow_of_le_one (by simp) hinv_le hj_le
      exact mul_le_mul_of_nonneg_left hpow_le (by simp)
    have hm_ne0 : s ^ m ≠ 0 := pow_ne_zero m hs_pos.ne'
    have hm_ne_top : s ^ m ≠ ⊤ := ENNReal.pow_ne_top hs_ne_top
    calc
      s⁻¹ ^ L = (s ^ m * (s ^ m)⁻¹) * s⁻¹ ^ L := by
        rw [ENNReal.mul_inv_cancel hm_ne0 hm_ne_top, one_mul]
      _ = s ^ m * s⁻¹ ^ (m + L) := by
        rw [ENNReal.inv_pow, mul_assoc, ← pow_add]
      _ ≤ (∑ j ∈ Finset.Icc m (m + L), (cardLenY j : ℝ≥0∞)) * s⁻¹ ^ (m + L) :=
        mul_le_mul_of_nonneg_right hcard_enn (by simp)
      _ = ∑ j ∈ Finset.Icc m (m + L), (cardLenY j : ℝ≥0∞) * s⁻¹ ^ (m + L) := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.Icc m (m + L), langMassLen Y j := Finset.sum_le_sum hmass_j
      _ ≤ ∑ _j ∈ Finset.Icc m (m + L), langMassLen Y m := by
        refine Finset.sum_le_sum fun j hj => hy_anti (Finset.mem_Icc.mp hj).1
      _ = ((L + 1 : ℕ) : ℝ≥0∞) * langMassLen Y m := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hsub : m + L + 1 - m = L + 1 := by omega
        rw [hsub]
  let δ : ℝ≥0∞ := s⁻¹ ^ L / ((L + 1 : ℕ) : ℝ≥0∞)
  have hL1_pos : (0 : ℝ≥0∞) < ((L + 1 : ℕ) : ℝ≥0∞) := Nat.cast_pos.mpr (Nat.succ_pos L)
  have hL1_ne_top : ((L + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hδ_pos : 0 < δ := by
    have hnum_pos : (0 : ℝ≥0∞) < s⁻¹ ^ L :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr hs_ne_top) L
    exact ENNReal.div_pos hnum_pos.ne' hL1_ne_top
  have hδ_ne_top : δ ≠ ⊤ := by
    have hnum_ne_top : s⁻¹ ^ L ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hs_pos.ne')
    exact ENNReal.div_ne_top hnum_ne_top hL1_pos.ne'
  have hδ_le_y : ∀ m : ℕ, δ ≤ langMassLen Y m := by
    intro m
    rw [ENNReal.div_le_iff hL1_pos.ne' hL1_ne_top, mul_comm]
    exact hy_lb m
  have hH_mass_lt : langMass H < 1 := by
    have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range N, langMassLen H m ≤ 1 - δ := by
      intro N
      have h1 : ∑ m ∈ Finset.range N, langMassLen H m ≤
          ∑ m ∈ Finset.range (N + 1), langMassLen H m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N)) (fun _ _ _ => by simp)
      have h2 : δ + ∑ m ∈ Finset.range (N + 1), langMassLen H m ≤ 1 := by
        calc
          δ + ∑ m ∈ Finset.range (N + 1), langMassLen H m
              ≤ langMassLen Y N + ∑ m ∈ Finset.range (N + 1), langMassLen H m :=
            add_le_add (hδ_le_y N) le_rfl
          _ = 1 := hsum_eq N
      have h3 : ∑ m ∈ Finset.range (N + 1), langMassLen H m ≤ 1 - δ := by
        rw [add_comm] at h2
        exact ENNReal.le_sub_of_add_le_right hδ_ne_top h2
      exact h1.trans h3
    have hle_sub : langMass H ≤ 1 - δ := by
      rw [langMass_eq_tsum_len, ENNReal.tsum_eq_iSup_nat]
      exact iSup_le hpartial
    have hsub_lt : 1 - δ < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ_pos.ne'
    exact lt_of_le_of_lt hle_sub hsub_lt
  have hfin_mass : HasFiniteMass (WordMonoid H) := by
    rw [HasFiniteMass, langMass_wordMonoid_eq_tsum_pow hH_code, ENNReal.tsum_geometric,
      ENNReal.inv_lt_top, tsub_pos_iff_lt]
    exact hH_mass_lt
  exact isThin_of_isRegular_hasFiniteMass (isRegular_wordMonoid hH_reg) hfin_mass

/-- For a regular maximal code `C`, `Q = Y * (1 - C)` has regular thin support. -/
theorem suffix_Q_isThin_and_isRegular [Fintype A] [Nonempty A]
    {C : Set (List A)} (hC : IsMaximalCode C) (hreg : Language.IsRegular C) :
    let Q : WordSeries A ℤ := wsMul (wsChar (suffStar C)) (wsSub wsOne (wsChar C))
    IsThin (wsSupport Q) ∧ Language.IsRegular (wsSupport Q) := by
  classical
  open scoped ENNReal in
  dsimp only
  let Y : Set (List A) := suffStar C
  let Q : WordSeries A ℤ := wsMul (wsChar Y) (wsSub wsOne (wsChar C))
  have hY_reg : Language.IsRegular Y := suffStar_isRegular hreg
  let posSet : Set (List A) := {w | 0 < Q w}
  let negSet : Set (List A) := {w | Q w < 0}
  have hQ_eq : ∀ w : List A,
      Q w = (wsChar Y : WordSeries A ℤ) w - wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w := by
    intro w
    change wsMul (wsChar Y : WordSeries A ℤ) (wsSub wsOne (wsChar C)) w = _
    rw [wsMul_sub, wsMul_one, wsSub_apply]
  have hQ_pos_iff : ∀ w : List A, w ∈ posSet ↔ w ∈ Y \ langMul Y C := by
    intro w
    change (0 < Q w) ↔ (w ∈ Y ∧ w ∉ langMul Y C)
    rw [hQ_eq w, wsMul_wsChar_apply_eq_card]
    let cuts : Finset (Fin (w.length + 1)) :=
      Finset.univ.filter (fun i : Fin (w.length + 1) => w.take i.1 ∈ Y ∧ w.drop i.1 ∈ C)
    change (0 < (wsChar Y : WordSeries A ℤ) w - (cuts.card : ℤ)) ↔ (w ∈ Y ∧ w ∉ langMul Y C)
    have hcuts_empty : cuts = ∅ ↔ w ∉ langMul Y C := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and, mem_langMul, not_exists,
        not_and]
      constructor
      · intro h u hu v hv huv
        have hlen : u.length < w.length + 1 := by
          have := congrArg List.length huv
          rw [List.length_append] at this
          omega
        refine h ⟨u.length, hlen⟩ ?_ ?_
        · simpa [← huv] using hu
        · simpa [← huv] using hv
      · intro h i hi1 hi2
        exact h (w.take i.1) hi1 (w.drop i.1) hi2 (List.take_append_drop i.1 w)
    constructor
    · intro hpos
      have hwY : w ∈ Y := by
        by_contra hwY
        rw [wsChar_not_mem hwY] at hpos
        omega
      refine ⟨hwY, hcuts_empty.mp ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [wsChar_mem hwY] at hpos
      have hcard : 0 < cuts.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    · rintro ⟨hwY, hnot⟩
      rw [wsChar_mem hwY, hcuts_empty.mpr hnot, Finset.card_empty]
      norm_num
  have hpos_reg : Language.IsRegular posSet := by
    have hset : posSet = Y \ langMul Y C := Set.ext hQ_pos_iff
    rw [hset]
    exact isRegular_sdiff hY_reg (isRegular_langMul hY_reg hreg)
  have hQ_neg_iff : ∀ w : List A, w ∈ negSet ↔
      ∃ i j : ℕ, i < j ∧ j ≤ w.length ∧
        w.take i ∈ Y ∧ w.drop i ∈ C ∧ w.take j ∈ Y ∧ w.drop j ∈ C := by
    intro w
    change (Q w < 0) ↔ _
    rw [hQ_eq w, wsMul_wsChar_apply_eq_card]
    let cuts : Finset (Fin (w.length + 1)) :=
      Finset.univ.filter (fun i : Fin (w.length + 1) => w.take i.1 ∈ Y ∧ w.drop i.1 ∈ C)
    change ((wsChar Y : WordSeries A ℤ) w - (cuts.card : ℤ) < 0) ↔ _
    constructor
    · intro hneg
      have hcard2 : 2 ≤ cuts.card := by
        by_cases hwY : w ∈ Y
        · rw [wsChar_mem hwY] at hneg
          omega
        · have h0 : cuts.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have himem := (Finset.mem_filter.mp hi).2
            rcases himem.1 with ⟨t, ht⟩
            apply hwY
            refine ⟨t, ?_⟩
            rw [← List.take_append_drop i.1 w, ← List.append_assoc]
            exact append_mem_wordMonoid ht (mem_wordMonoid_of_mem himem.2)
          rw [wsChar_not_mem hwY, h0] at hneg
          omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
      have ha_mem := (Finset.mem_filter.mp ha).2
      have hb_mem := (Finset.mem_filter.mp hb).2
      have hab_val : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hab_val with hlt | hlt
      · exact ⟨a.1, b.1, hlt, Nat.lt_succ_iff.mp b.2, ha_mem.1, ha_mem.2, hb_mem.1, hb_mem.2⟩
      · exact ⟨b.1, a.1, hlt, Nat.lt_succ_iff.mp a.2, hb_mem.1, hb_mem.2, ha_mem.1, ha_mem.2⟩
    · rintro ⟨i, j, hij, hj_le, hi1, hi2, hj1, hj2⟩
      let i' : Fin (w.length + 1) := ⟨i, by omega⟩
      let j' : Fin (w.length + 1) := ⟨j, by omega⟩
      have hi'_mem : i' ∈ cuts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩
      have hj'_mem : j' ∈ cuts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩
      have hne : i' ≠ j' := fun h => by
        have hval := congrArg Fin.val h
        change i = j at hval
        omega
      have hcard2 : 2 ≤ cuts.card := Finset.one_lt_card.mpr ⟨i', hi'_mem, j', hj'_mem, hne⟩
      by_cases hwY : w ∈ Y
      · rw [wsChar_mem hwY]
        omega
      · rw [wsChar_not_mem hwY]
        omega
  have hneg_reg : Language.IsRegular negSet := by
    rcases hY_reg with ⟨σY, hfinY, DY, hDY⟩
    rcases hreg with ⟨σC, hfinC, DC, hDC⟩
    let σN := σY × (Fin 3 × (Option σC × Option σC))
    let N : NFA A σN :=
      { step := fun s a =>
          match s.2.1 with
          | ⟨0, _⟩ =>
            let y' := DY.step s.1 a
            ({(y', (0, (none, none)))} : Set σN) ∪
              (if s.1 ∈ DY.accept then
                {(y', (1, (some (DC.step DC.start a), none)))} else ∅)
          | ⟨1, _⟩ =>
            let y' := DY.step s.1 a
            match s.2.2.1 with
            | none => ∅
            | some c1 =>
              ({(y', (1, (some (DC.step c1 a), none)))} : Set σN) ∪
                (if s.1 ∈ DY.accept then
                  {(y', (2, (some (DC.step c1 a), some (DC.step DC.start a))))} else ∅)
          | ⟨2, _⟩ =>
            let y' := DY.step s.1 a
            match s.2.2.1, s.2.2.2 with
            | some c1, some c2 => {(y', (2, (some (DC.step c1 a), some (DC.step c2 a))))}
            | _, _ => ∅
        start := {(DY.start, (0, (none, none)))}
        accept := {s | s.2.1 = 2 ∧
          (∃ c1 ∈ DC.accept, s.2.2.1 = some c1) ∧
          (∃ c2 ∈ DC.accept, s.2.2.2 = some c2)} }
    have heval0 : ∀ (u : List A),
        (DY.eval u, (0, (none, none))) ∈ N.evalFrom N.start u := by
      intro u
      induction u using List.reverseRecOn with
      | nil => simp [N, NFA.evalFrom_nil, DFA.eval]
      | append_singleton u a ih =>
        rw [NFA.evalFrom_append, NFA.evalFrom_singleton]
        refine NFA.mem_stepSet.mpr ⟨(DY.eval u, (0, (none, none))), ih, ?_⟩
        change (DY.eval (u ++ [a]), (0, (none, none))) ∈ N.step (DY.eval u, (0, (none, none))) a
        simp only [N, Set.mem_union, Set.mem_singleton_iff]
        left
        simp [DFA.eval, DFA.evalFrom_of_append]
    have heval1 : ∀ (u v : List A), u ∈ Y → v ≠ [] →
        (DY.eval (u ++ v), (1, (some (DC.eval v), none))) ∈ N.evalFrom N.start (u ++ v) := by
      intro u v huY hv_ne
      induction v using List.reverseRecOn with
      | nil => exact absurd rfl hv_ne
      | append_singleton v a ih =>
        cases v with
        | nil =>
          simp only [List.nil_append]
          rw [NFA.evalFrom_append, NFA.evalFrom_singleton]
          refine NFA.mem_stepSet.mpr ⟨(DY.eval u, (0, (none, none))), heval0 u, ?_⟩
          have hu_acc : DY.eval u ∈ DY.accept := by
            have : u ∈ (DY.accepts : Set (List A)) := hDY.symm ▸ huY
            exact this
          change (DY.eval (u ++ [a]), (1, (some (DC.eval [a]), none))) ∈
            N.step (DY.eval u, (0, (none, none))) a
          simp only [N, Set.mem_union, Set.mem_singleton_iff, if_pos hu_acc]
          right
          simp [DFA.eval, DFA.evalFrom_of_append]
        | cons b v' =>
          have hne' : b :: v' ≠ [] := List.cons_ne_nil b v'
          have ih' := ih hne'
          have happ : u ++ (b :: v' ++ [a]) = (u ++ b :: v') ++ [a] :=
            (List.append_assoc u (b :: v') [a]).symm
          rw [happ, NFA.evalFrom_append, NFA.evalFrom_singleton]
          refine NFA.mem_stepSet.mpr ⟨(DY.eval (u ++ b :: v'), (1, (some (DC.eval (b :: v')), none))),
            ih', ?_⟩
          change (DY.eval ((u ++ b :: v') ++ [a]), (1, (some (DC.eval (b :: v' ++ [a])), none))) ∈
            N.step (DY.eval (u ++ b :: v'), (1, (some (DC.eval (b :: v')), none))) a
          simp only [N, Set.mem_union, Set.mem_singleton_iff]
          left
          simp [DFA.eval, DFA.evalFrom_of_append]
    have heval2 : ∀ (p q r : List A), p ∈ Y → q ≠ [] → (p ++ q) ∈ Y → r ≠ [] →
        (DY.eval (p ++ q ++ r),
          (2, (some (DC.eval (q ++ r)), some (DC.eval r)))) ∈
            N.evalFrom N.start (p ++ q ++ r) := by
      intro p q r hpY hq_ne hpqY hr_ne
      induction r using List.reverseRecOn with
      | nil => exact absurd rfl hr_ne
      | append_singleton r a ih =>
        cases r with
        | nil =>
          simp only [List.nil_append]
          rw [NFA.evalFrom_append, NFA.evalFrom_singleton]
          refine NFA.mem_stepSet.mpr
            ⟨(DY.eval (p ++ q), (1, (some (DC.eval q), none))), heval1 p q hpY hq_ne, ?_⟩
          have hpq_acc : DY.eval (p ++ q) ∈ DY.accept := by
            have : p ++ q ∈ (DY.accepts : Set (List A)) := hDY.symm ▸ hpqY
            exact this
          change (DY.eval (p ++ q ++ [a]), (2, (some (DC.eval (q ++ [a])), some (DC.eval [a])))) ∈
            N.step (DY.eval (p ++ q), (1, (some (DC.eval q), none))) a
          simp only [N, Set.mem_union, Set.mem_singleton_iff, if_pos hpq_acc]
          right
          simp [DFA.eval, DFA.evalFrom_of_append]
        | cons b r' =>
          have hne' : b :: r' ≠ [] := List.cons_ne_nil b r'
          have ih' := ih hne'
          have happ : p ++ q ++ (b :: r' ++ [a]) = (p ++ q ++ b :: r') ++ [a] :=
            (List.append_assoc (p ++ q) (b :: r') [a]).symm
          rw [happ, NFA.evalFrom_append, NFA.evalFrom_singleton]
          refine NFA.mem_stepSet.mpr
            ⟨(DY.eval (p ++ q ++ b :: r'),
              (2, (some (DC.eval (q ++ b :: r')), some (DC.eval (b :: r'))))),
              ih', ?_⟩
          change (DY.eval ((p ++ q ++ b :: r') ++ [a]),
            (2, (some (DC.eval (q ++ (b :: r' ++ [a]))), some (DC.eval (b :: r' ++ [a]))))) ∈
            N.step (DY.eval (p ++ q ++ b :: r'),
              (2, (some (DC.eval (q ++ b :: r')), some (DC.eval (b :: r'))))) a
          simp only [N, Set.mem_singleton_iff]
          simp [DFA.eval, DFA.evalFrom_of_append, List.append_assoc]
    have hsound : ∀ (w : List A) (s : σN), s ∈ N.evalFrom N.start w →
        (s.2.1 = 0 ∧ s = (DY.eval w, (0, (none, none)))) ∨
        (s.2.1 = 1 ∧ ∃ u v : List A, w = u ++ v ∧ u ∈ Y ∧ v ≠ [] ∧
          s = (DY.eval w, (1, (some (DC.eval v), none)))) ∨
        (s.2.1 = 2 ∧ ∃ p q r : List A, w = p ++ q ++ r ∧ p ∈ Y ∧ q ≠ [] ∧ p ++ q ∈ Y ∧ r ≠ [] ∧
          s = (DY.eval w, (2, (some (DC.eval (q ++ r)), some (DC.eval r))))) := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        intro s hs
        rw [NFA.evalFrom_nil] at hs
        change s ∈ ({(DY.start, (0, (none, none)))} : Set σN) at hs
        rw [Set.mem_singleton_iff] at hs
        subst hs
        left
        exact ⟨rfl, rfl⟩
      | append_singleton w a ih =>
        intro s hs
        rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet] at hs
        rcases hs with ⟨s0, hs0, hs_step⟩
        rcases ih s0 hs0 with ⟨h0, rfl⟩ | ⟨h1, u, v, rfl, huY, hv_ne, rfl⟩ |
          ⟨h2, p, q, r, rfl, hpY, hq_ne, hpqY, hr_ne, rfl⟩
        · change s ∈ N.step (DY.eval w, (0, (none, none))) a at hs_step
          simp only [N, Set.mem_union, Set.mem_singleton_iff] at hs_step
          rcases hs_step with rfl | hs_step
          · left
            exact ⟨rfl, by simp [DFA.eval, DFA.evalFrom_of_append]⟩
          · split_ifs at hs_step with hacc
            · rw [Set.mem_singleton_iff] at hs_step
              subst hs_step
              right; left
              refine ⟨rfl, w, [a], rfl, ?_, by simp, ?_⟩
              · rw [← hDY]
                exact hacc
              · simp [DFA.eval, DFA.evalFrom_of_append]
            · cases hs_step
        · change s ∈ N.step (DY.eval (u ++ v), (1, (some (DC.eval v), none))) a at hs_step
          simp only [N, Set.mem_union, Set.mem_singleton_iff] at hs_step
          rcases hs_step with rfl | hs_step
          · right; left
            refine ⟨rfl, u, v ++ [a], by simp [List.append_assoc], huY, by simp, ?_⟩
            simp [DFA.eval, DFA.evalFrom_of_append]
          · split_ifs at hs_step with hacc
            · rw [Set.mem_singleton_iff] at hs_step
              subst hs_step
              right; right
              refine ⟨rfl, u, v, [a], by simp [List.append_assoc], huY, hv_ne, ?_, by simp, ?_⟩
              · rw [← hDY]
                exact hacc
              · simp [DFA.eval, DFA.evalFrom_of_append]
            · cases hs_step
        · change s ∈ N.step (DY.eval (p ++ q ++ r),
            (2, (some (DC.eval (q ++ r)), some (DC.eval r)))) a at hs_step
          simp only [N, Set.mem_singleton_iff] at hs_step
          subst hs_step
          right; right
          refine ⟨rfl, p, q, r ++ [a], by simp [List.append_assoc], hpY, hq_ne, hpqY, by simp, ?_⟩
          simp [DFA.eval, DFA.evalFrom_of_append, List.append_assoc]
    refine ⟨Set σN, inferInstance, N.toDFA, ?_⟩
    rw [NFA.toDFA_correct]
    ext w
    change w ∈ N.accepts ↔ w ∈ negSet
    rw [NFA.mem_accepts, hQ_neg_iff]
    constructor
    · rintro ⟨s, hs_acc, hs_eval⟩
      rcases hs_acc with ⟨hs2, ⟨c1, hc1, hsc1⟩, ⟨c2, hc2, hsc2⟩⟩
      rcases hsound w s hs_eval with ⟨h0, _⟩ | ⟨h1, _⟩ |
        ⟨_, p, q, r, rfl, hpY, hq_ne, hpqY, hr_ne, rfl⟩
      · simp [h0] at hs2
      · simp [h1] at hs2
      · simp only [Option.some.injEq] at hsc1 hsc2
        refine ⟨p.length, (p ++ q).length, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hq_pos : 0 < q.length := List.length_pos_iff.mpr hq_ne
          rw [List.length_append]
          omega
        · simp only [List.length_append]
          omega
        · simpa [List.append_assoc] using hpY
        · have hqrC : q ++ r ∈ C := by
            rw [← hDC]
            change DC.eval (q ++ r) ∈ DC.accept
            rw [hsc1]
            exact hc1
          simpa [List.append_assoc] using hqrC
        · rw [List.take_left]
          exact hpqY
        · have hrC : r ∈ C := by
            rw [← hDC]
            change DC.eval r ∈ DC.accept
            rw [hsc2]
            exact hc2
          simpa [List.append_assoc, List.drop_left] using hrC
    · rintro ⟨i, j, hij, hj_le, hi1, hi2, hj1, hj2⟩
      let p := w.take i
      let q := (w.drop i).take (j - i)
      let r := w.drop j
      have hpq : p ++ q = w.take j := by
        have hij_le : i ≤ j := le_of_lt hij
        calc
          w.take i ++ (w.drop i).take (j - i)
              = (w.take j).take i ++ (w.take j).drop i := by
                rw [List.take_take, min_eq_left hij_le, List.drop_take]
          _ = w.take j := List.take_append_drop i (w.take j)
      have hpqr : p ++ q ++ r = w := by
        rw [hpq, List.take_append_drop]
      have hqr : q ++ r = w.drop i := by
        have hij_le : i ≤ j := le_of_lt hij
        have hj_eq : i + (j - i) = j := by omega
        calc
          (w.drop i).take (j - i) ++ w.drop j
              = (w.drop i).take (j - i) ++ (w.drop i).drop (j - i) := by
                rw [List.drop_drop, hj_eq]
          _ = w.drop i := List.take_append_drop (j - i) (w.drop i)
      have hq_ne : q ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [q, List.length_take, List.length_drop, List.length_nil] at hlen
        omega
      have hr_ne : r ≠ [] := hC.isCode.ne_nil hj2
      have hmem := heval2 p q r hi1 hq_ne (hpq ▸ hj1) hr_ne
      rw [hpqr, hqr] at hmem
      refine ⟨(DY.eval w, (2, (some (DC.eval (w.drop i)), some (DC.eval (w.drop j))))), ?_, hmem⟩
      refine ⟨rfl, ⟨DC.eval (w.drop i), ?_, rfl⟩, ⟨DC.eval (w.drop j), ?_, rfl⟩⟩
      · change w.drop i ∈ (DC.accepts : Set (List A))
        rw [hDC]
        exact hi2
      · change w.drop j ∈ (DC.accepts : Set (List A))
        rw [hDC]
        exact hj2
  have hsupp_eq : wsSupport Q = posSet ∪ negSet := by
    ext w
    simp only [mem_wsSupport, Set.mem_union, posSet, negSet, Set.mem_ofPred_eq]
    omega
  have hsupp_reg : Language.IsRegular (wsSupport Q) := by
    rw [hsupp_eq]
    exact isRegular_union hpos_reg hneg_reg
  have hpos_sub : posSet ⊆ Suff C := by
    intro w hw
    rw [hQ_pos_iff] at hw
    rcases hw with ⟨⟨t, ht⟩, hnot⟩
    rcases ht with ⟨ws, hws, hflat⟩
    cases ws using List.reverseRecOn with
    | nil =>
      simp only [List.flatten_nil] at hflat
      have hw_nil : w = [] := by
        have := congrArg List.length hflat
        simp only [List.length_append, List.length_nil] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst hw_nil
      have hC_ne : C.Nonempty := by
        obtain ⟨a⟩ := ‹Nonempty A›
        obtain ⟨z, hzM, p, s', hps⟩ := IsMaximalCode.factor_complete hC [a]
        rcases hzM with ⟨ws0, hws0, hflat0⟩
        cases ws0 with
        | nil =>
          simp only [List.flatten_nil] at hflat0
          rw [← hflat0] at hps
          have hlen := congrArg List.length hps
          simp at hlen
        | cons c cs => exact ⟨c, hws0 c (by simp)⟩
      rcases hC_ne with ⟨c, hc⟩
      exact ⟨c, by simpa using hc⟩
    | append_singleton ws c =>
      simp only [List.flatten_append, List.flatten_singleton] at hflat
      have hcC : c ∈ C := hws c (by simp)
      have hwsM : ws.flatten ∈ WordMonoid C := ⟨ws, fun x hx => hws x (by simp [hx]), rfl⟩
      have hlen_le : w.length ≤ c.length := by
        by_contra hlt
        have hc_le : c.length < w.length := Nat.lt_of_not_ge hlt
        let u := w.take (w.length - c.length)
        let v := w.drop (w.length - c.length)
        have huv : u ++ v = w := List.take_append_drop _ _
        have heq_app : (t ++ u) ++ v = ws.flatten ++ c := by
          rw [List.append_assoc, huv, hflat]
        have hlen_len : (t ++ u).length = ws.flatten.length := by
          have h1 := congrArg List.length heq_app
          have h2 := congrArg List.length hflat
          simp only [List.length_append] at h1 h2
          have hu_len : u.length = w.length - c.length := by
            simp only [u, List.length_take]
            omega
          rw [List.length_append, hu_len]
          omega
        obtain ⟨htu_eq, hvc_eq⟩ := List.append_inj heq_app hlen_len
        apply hnot
        refine ⟨u, ⟨t, htu_eq ▸ hwsM⟩, c, hcC, ?_⟩
        change u ++ c = w
        rw [← hvc_eq, huv]
      let p := c.take (c.length - w.length)
      let q := c.drop (c.length - w.length)
      have hpq : p ++ q = c := List.take_append_drop _ _
      have heq_app : t ++ w = (ws.flatten ++ p) ++ q := by
        rw [List.append_assoc, hpq, hflat]
      have hlen_len : t.length = (ws.flatten ++ p).length := by
        have h1 := congrArg List.length hflat
        simp only [List.length_append] at h1
        have hp_len : p.length = c.length - w.length := by
          simp only [p, List.length_take]
          omega
        rw [List.length_append, hp_len]
        omega
      obtain ⟨_, hwq_eq⟩ := List.append_inj heq_app hlen_len
      refine ⟨p, ?_⟩
      rw [hwq_eq, hpq]
      exact hcC
  have hpos_thin : IsThin posSet :=
    isThin_mono hpos_sub (isThin_suff_of_isCode_isRegular hC.isCode hreg).1
  have hpos_mass : HasFiniteMass posSet := hasFiniteMass_of_isThin hpos_thin
  have hneg_mass : HasFiniteMass negSet := by
    have hr_bound : ∀ r : ℝ≥0∞, r < 1 → langMassR r negSet ≤ langMass posSet := by
      intro r hr_lt
      have hY_fin : langMassR r Y < ⊤ := by
        have hle_univ : langMassR r Y ≤ langMassR r (Set.univ : Set (List A)) := by
          rw [langMassR, langMassR]
          refine ENNReal.tsum_le_tsum fun w => ?_
          by_cases hw : w ∈ Y <;> simp [hw]
        have huniv : langMassR r (Set.univ : Set (List A)) = (1 - r)⁻¹ := by
          let e : (Σ m : ℕ, {w : List A // w.length = m}) ≃ List A :=
            { toFun := fun p => p.2.1
              invFun := fun w => ⟨w.length, ⟨w, rfl⟩⟩
              left_inv := fun ⟨m, w, hw⟩ => by subst hw; rfl
              right_inv := fun _ => rfl }
          rw [langMassR]
          simp only [Set.mem_univ, ↓reduceIte]
          rw [← e.tsum_eq (fun w => wordMassR r w), ENNReal.tsum_sigma']
          have hlen : ∀ m : ℕ,
              (∑' w : {w : List A // w.length = m}, wordMassR r w.1) = r ^ m := by
            intro m
            have hpt : ∀ w : {w : List A // w.length = m},
                wordMassR r w.1 = r ^ m * (if w.1 ∈ (Set.univ : Set (List A)) then wordMass w.1 else 0) := by
              intro w
              simp [wordMassR, w.2]
            rw [tsum_congr hpt, ENNReal.tsum_mul_left]
            have huniv_m : (∑' w : {w : List A // w.length = m},
                if w.1 ∈ (Set.univ : Set (List A)) then wordMass w.1 else 0) =
                langMassLen (Set.univ : Set (List A)) m := by
              rw [langMassLen]
              refine tsum_congr fun w => ?_
              simp
            rw [huniv_m, langMassLen_univ, mul_one]
          change (∑' (m : ℕ), ∑' (w : {w : List A // w.length = m}), wordMassR r w.1) = (1 - r)⁻¹
          rw [tsum_congr hlen]
          exact ENNReal.tsum_geometric r
        refine lt_of_le_of_lt (hle_univ.trans_eq huniv) ?_
        rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
        exact hr_lt
      have hC_le : langMassR r C ≤ 1 := by
        have hr_le : r ≤ 1 := le_of_lt hr_lt
        have hle : langMassR r C ≤ langMass C := by
          refine ENNReal.tsum_le_tsum fun w => ?_
          by_cases hw : w ∈ C
          · simp only [hw, ↓reduceIte, wordMassR]
            exact mul_le_of_le_one_left (by simp) (pow_le_one' hr_le w.length)
          · simp [hw]
        exact hle.trans (kraft_mcmillan hC.isCode)
      have hmul_eq : (∑' w : List A,
          wordMassR r w * (wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs) =
          langMassR r Y * langMassR r C := by
        have hnat : ∀ w : List A,
            ((wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs : ℝ≥0∞) =
              ∑' p : {p : List A × List A // p.1 ++ p.2 = w},
                (if p.1.1 ∈ Y then (1 : ℝ≥0∞) else 0) * (if p.1.2 ∈ C then (1 : ℝ≥0∞) else 0) := by
          intro w
          rw [wsMul_wsChar_apply_eq_card]
          rw [Int.natAbs_natCast]
          let e : {p : List A × List A // p.1 ++ p.2 = w} ≃ Fin (w.length + 1) :=
            { toFun := fun p => ⟨p.1.1.length, by
                have := congrArg List.length p.2
                rw [List.length_append] at this
                omega⟩
              invFun := fun i => ⟨(w.take i.1, w.drop i.1), List.take_append_drop i.1 w⟩
              left_inv := fun ⟨⟨u, v⟩, huv⟩ => by
                ext1
                simp only [Prod.mk.injEq]
                subst huv
                exact ⟨List.take_left, List.drop_left⟩
              right_inv := fun i => by
                ext
                simp only [List.length_take]
                exact Nat.min_eq_left (Nat.lt_succ_iff.mp i.2) }
          rw [← e.symm.tsum_eq]
          rw [tsum_fintype, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : w.take i.1 ∈ Y <;> by_cases h2 : w.drop i.1 ∈ C <;> simp [e, h1, h2]
        have hLHS : (∑' w : List A,
            wordMassR r w * (wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs) =
            ∑' p : List A × List A,
              (if p.1 ∈ Y then wordMassR r p.1 else 0) * (if p.2 ∈ C then wordMassR r p.2 else 0) := by
          let e : (Σ w : List A, {p : List A × List A // p.1 ++ p.2 = w}) ≃ List A × List A :=
            { toFun := fun x => x.2.1
              invFun := fun p => ⟨p.1 ++ p.2, ⟨p, rfl⟩⟩
              left_inv := fun ⟨w, ⟨p, hp⟩⟩ => by subst hp; rfl
              right_inv := fun _ => rfl }
          rw [← e.tsum_eq (fun p =>
            (if p.1 ∈ Y then wordMassR r p.1 else 0) * (if p.2 ∈ C then wordMassR r p.2 else 0)),
            ENNReal.tsum_sigma']
          refine tsum_congr fun w => ?_
          rw [hnat w, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ⟨⟨u, v⟩, huv⟩ => ?_
          have hwm : wordMassR r w = wordMassR r u * wordMassR r v := by
            rw [← huv]
            simp only [wordMassR, List.length_append, pow_add, wordMass_append]
            ring
          dsimp only [e]
          rw [hwm]
          by_cases hu : u ∈ Y <;> by_cases hv : v ∈ C <;> simp [hu, hv]
        rw [hLHS, ENNReal.tsum_prod', langMassR, langMassR]
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun u => ?_
        have hu_eq : (∑' b : List A,
            (if u ∈ Y then wordMassR r u else 0) * (if b ∈ C then wordMassR r b else 0)) =
            (if u ∈ Y then wordMassR r u else 0) * (∑' b : List A, if b ∈ C then wordMassR r b else 0) :=
          ENNReal.tsum_mul_left
        exact hu_eq
      have hmul_le : (∑' w : List A,
          wordMassR r w * (wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs) ≤
          langMassR r Y := by
        rw [hmul_eq]
        exact mul_le_of_le_one_right (by simp) hC_le
      have hsplit_Y : langMassR r Y =
          (∑' w : List A, if w ∈ Y \ posSet then wordMassR r w else 0) +
            ∑' w : List A, if w ∈ posSet then wordMassR r w else 0 := by
        rw [langMassR, ← ENNReal.tsum_add]
        refine tsum_congr fun w => ?_
        by_cases hwY : w ∈ Y
        · by_cases hwp : w ∈ posSet
          · simp [hwY, hwp]
          · simp [hwY, hwp]
        · have hwp : w ∉ posSet := fun h => hwY (hQ_pos_iff w |>.mp h).1
          simp [hwY, hwp]
      have hsplit_YC : (∑' w : List A,
          wordMassR r w * (wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs) =
          (∑' w : List A, if w ∈ Y \ posSet then wordMassR r w else 0) +
            ∑' w : List A, if w ∈ negSet then wordMassR r w * ((-Q w).natAbs : ℝ≥0∞) else 0 := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun w => ?_
        have hYC_nonneg : 0 ≤ wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w := by
          rw [wsMul_wsChar_apply_eq_card]
          exact Int.natCast_nonneg _
        have hQ_w := hQ_eq w
        by_cases hwY : w ∈ Y
        · by_cases hwp : w ∈ posSet
          · have hnot_neg : w ∉ negSet := by
              change ¬ Q w < 0
              have : 0 < Q w := hwp
              omega
            have hYC0 : wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w = 0 := by
              have h1 : 0 < Q w := hwp
              rw [hQ_w, wsChar_mem hwY] at h1
              omega
            simp [hwY, hwp, hnot_neg, hYC0]
          · have hnot_pos : ¬ 0 < Q w := hwp
            rw [hQ_w, wsChar_mem hwY] at hnot_pos
            by_cases hwn : w ∈ negSet
            · have hneg : Q w < 0 := hwn
              rw [hQ_w, wsChar_mem hwY] at hneg
              have hval : (wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs =
                  1 + (-Q w).natAbs := by
                have h1 : Q w = 1 - wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w := by
                  rw [hQ_w, wsChar_mem hwY]
                have h2 : ((-Q w).natAbs : ℤ) = -Q w := Int.natAbs_of_nonneg (by omega)
                have h3 : ((wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs : ℤ) =
                    wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w :=
                  Int.natAbs_of_nonneg hYC_nonneg
                omega
              simp [hwY, hwp, hwn, hval, mul_add]
            · have hge0 : 0 ≤ Q w := not_lt.mp hwn
              rw [hQ_w, wsChar_mem hwY] at hge0
              have hYC1 : (wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs = 1 := by
                have h1 : Q w = 1 - wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w := by
                  rw [hQ_w, wsChar_mem hwY]
                have h3 : ((wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w).natAbs : ℤ) =
                    wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w :=
                  Int.natAbs_of_nonneg hYC_nonneg
                omega
              simp [hwY, hwp, hwn, hYC1]
        · have hwp : w ∉ posSet := fun h => hwY (hQ_pos_iff w |>.mp h).1
          have hYC0 : wsMul (wsChar Y : WordSeries A ℤ) (wsChar C) w = 0 := by
            rw [wsMul_wsChar_apply_eq_card]
            have h0 : Finset.univ.filter
                (fun i : Fin (w.length + 1) => w.take i.1 ∈ Y ∧ w.drop i.1 ∈ C) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi
              have himem := (Finset.mem_filter.mp hi).2
              rcases himem.1 with ⟨t, ht⟩
              apply hwY
              refine ⟨t, ?_⟩
              rw [← List.take_append_drop i.1 w, ← List.append_assoc]
              exact append_mem_wordMonoid ht (mem_wordMonoid_of_mem himem.2)
            rw [h0, Finset.card_empty, Int.ofNat_zero]
          have hwn : w ∉ negSet := by
            change ¬ Q w < 0
            rw [hQ_w, wsChar_not_mem hwY, hYC0]
            omega
          simp [hwY, hwp, hwn, hYC0]
      have hcomm_fin : (∑' w : List A, if w ∈ Y \ posSet then wordMassR r w else 0) ≠ ⊤ := by
        have hle : (∑' w : List A, if w ∈ Y \ posSet then wordMassR r w else 0) ≤ langMassR r Y := by
          rw [hsplit_Y]
          exact le_self_add
        exact (lt_of_le_of_lt hle hY_fin).ne
      rw [hsplit_Y, hsplit_YC] at hmul_le
      have hneg_le_pos : (∑' w : List A, if w ∈ negSet then wordMassR r w * ((-Q w).natAbs : ℝ≥0∞) else 0) ≤
          ∑' w : List A, if w ∈ posSet then wordMassR r w else 0 :=
        ENNReal.le_of_add_le_add_left hcomm_fin hmul_le
      have hneg_le1 : langMassR r negSet ≤
          ∑' w : List A, if w ∈ negSet then wordMassR r w * ((-Q w).natAbs : ℝ≥0∞) else 0 := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        by_cases hwn : w ∈ negSet
        · simp only [hwn, ↓reduceIte]
          have h1 : (1 : ℝ≥0∞) ≤ ((-Q w).natAbs : ℝ≥0∞) := by
            have hq : Q w < 0 := hwn
            exact_mod_cast Int.natAbs_pos.mpr (by omega : -Q w ≠ 0)
          exact le_mul_of_one_le_right (by simp) h1
        · simp [hwn]
      have hpos_le : (∑' w : List A, if w ∈ posSet then wordMassR r w else 0) ≤ langMass posSet := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        by_cases hwp : w ∈ posSet
        · simp only [hwp, ↓reduceIte, wordMassR]
          exact mul_le_of_le_one_left (by simp) (pow_le_one' (le_of_lt hr_lt) w.length)
        · simp [hwp]
      exact hneg_le1.trans (hneg_le_pos.trans hpos_le)
    have hfin_sum : ∀ s : Finset (List A),
        (∑ w ∈ s, if w ∈ negSet then wordMass w else 0) ≤ langMass posSet := by
      intro s
      let M : ℕ := s.sup List.length
      let S_enn : ℝ≥0∞ := ∑ w ∈ s, if w ∈ negSet then wordMass w else 0
      have hS_ne_top : S_enn ≠ ⊤ := by
        refine ne_of_lt (ENNReal.sum_lt_top.mpr fun w _ => ?_)
        by_cases hwn : w ∈ negSet
        · simp [hwn, (wordMass_ne_top w).lt_top]
        · simp [hwn]
      have hbound_n : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 1)) ^ M * S_enn.toReal ≤ (langMass posSet).toReal := by
        intro n
        let r_real : ℝ := 1 - 1 / ((n : ℝ) + 1)
        have hr_nonneg : 0 ≤ r_real := by
          dsimp [r_real]
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        have hr_lt_real : r_real < 1 := by
          dsimp [r_real]
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        let r : ℝ≥0∞ := ENNReal.ofReal r_real
        have hr_lt_enn : r < 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hr_lt_real
        have hr_le_one : r ≤ 1 := le_of_lt hr_lt_enn
        have hsum_le : r ^ M * S_enn ≤ langMass posSet := by
          calc
            r ^ M * S_enn
                = ∑ w ∈ s, r ^ M * (if w ∈ negSet then wordMass w else 0) := Finset.mul_sum _ _ _
            _ ≤ ∑ w ∈ s, if w ∈ negSet then wordMassR r w else 0 := by
              refine Finset.sum_le_sum fun w hw => ?_
              by_cases hwn : w ∈ negSet
              · simp only [hwn, ↓reduceIte, wordMassR]
                have hlen : w.length ≤ M := Finset.le_sup hw
                have hpow : r ^ M ≤ r ^ w.length := pow_le_pow_of_le_one (by simp) hr_le_one hlen
                exact mul_le_mul_of_nonneg_right hpow (by simp)
              · simp [hwn]
            _ ≤ langMassR r negSet := by
              rw [langMassR]
              convert ENNReal.sum_le_tsum s
            _ ≤ langMass posSet := hr_bound r hr_lt_enn
        have h_toReal := ENNReal.toReal_mono hpos_mass.ne hsum_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_nonneg] at h_toReal
        exact h_toReal
      have htend : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) ^ M * S_enn.toReal)
          Filter.atTop (nhds ((1 - (0 : ℝ)) ^ M * S_enn.toReal)) := by
        refine Filter.Tendsto.mul ?_ tendsto_const_nhds
        exact (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).pow M
      have hle_real : S_enn.toReal ≤ (langMass posSet).toReal := by
        have h := le_of_tendsto htend (Filter.Eventually.of_forall hbound_n)
        simpa using h
      exact (ENNReal.toReal_le_toReal hS_ne_top hpos_mass.ne).mp hle_real
    rw [HasFiniteMass, langMass, ENNReal.tsum_eq_iSup_sum]
    refine lt_of_le_of_lt (iSup_le fun s => ?_) hpos_mass
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (hfin_sum s)
    by_cases hw : w ∈ negSet <;> simp [hw]
  have hsupp_mass : HasFiniteMass (wsSupport Q) := by
    rw [HasFiniteMass, hsupp_eq]
    have hle : langMass (posSet ∪ negSet) ≤ langMass posSet + langMass negSet := by
      rw [langMass, langMass, langMass, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun w => ?_
      by_cases hp : w ∈ posSet <;> by_cases hn : w ∈ negSet <;> simp [hp, hn]
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hpos_mass, hneg_mass⟩)
  exact ⟨isThin_of_isRegular_hasFiniteMass hsupp_reg hsupp_mass, hsupp_reg⟩

end SuffixConstruction

section Theorem2

/-- **Theorem 2 (The regular-input question)**:
For every regular maximal code `C` over a finite nonempty alphabet `A` and any finite
(possibly partial) deterministic automaton `M` recognizing `C*` with `d = Fintype.card σ` states,
there exist integral rational series `P, Q : WordSeries A ℤ` with bounded coefficients and
nondense (thin) supports such that `C - 1 = P * (A - 1) * Q`, with `P` characteristic
(`P = wsChar (WordMonoid H)`) and `1 - d ≤ Q w ≤ 1` for every word `w`. -/
theorem theorem_2_regular_maximal_code_factorization
    {A : Type*} [Fintype A] [Nonempty A]
    {C : Set (List A)} (hC : IsMaximalCode C) (hreg : Language.IsRegular C)
    {σ : Type*} [Fintype σ] (M : PartialDFA A σ) (hM : M.accepts = WordMonoid C) :
    ∃ P Q : WordSeries A ℤ,
      IsRationalSeries P ∧
      IsRationalSeries Q ∧
      IsBoundedInt P ∧
      IsBoundedInt Q ∧
      IsThin (wsSupport P) ∧
      IsThin (wsSupport Q) ∧
      (∀ w : List A, P w = 0 ∨ P w = 1) ∧
      (∀ w : List A, 1 - (Fintype.card σ : ℤ) ≤ Q w ∧ Q w ≤ 1) ∧
      wsSub (wsChar C) wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q := by
  let P : WordSeries A ℤ := wsChar (WordMonoid (suffBoundary C))
  let Q : WordSeries A ℤ := wsMul (wsChar (suffStar C)) (wsSub wsOne (wsChar C))
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isRationalSeries_wsChar_of_isRegular (isRegular_wordMonoid (suffBoundary_isRegular hreg))
  · exact isRationalSeries_wsMul
      (isRationalSeries_wsChar_of_isRegular (suffStar_isRegular hreg))
      (isRationalSeries_sub isRationalSeries_wsOne (isRationalSeries_wsChar_of_isRegular hreg))
  · exact isBoundedInt_wsChar _
  · exact suffix_Q_bounded hC.isCode M hM
  · exact suffix_P_isThin hC hreg
  · exact (suffix_Q_isThin_and_isRegular hC hreg).1
  · intro w
    classical
    by_cases hw : w ∈ WordMonoid (suffBoundary C) <;> simp [P, hw]
  · exact suffix_Q_coeff_bounds hC.isCode M hM
  · exact (suffix_factorization_identity hC.isCode).symm

/-- Corollary of Theorem 2 existential form (instantiating `M` from `Language.IsRegular (WordMonoid C)`):
every regular maximal code has a bounded thin integral rational factorization with characteristic `P`. -/
theorem theorem_2_exists
    {A : Type*} [Fintype A] [Nonempty A]
    {C : Set (List A)} (hC : IsMaximalCode C) (hreg : Language.IsRegular C) :
    ∃ P Q : WordSeries A ℤ,
      IsRationalSeries P ∧
      IsRationalSeries Q ∧
      IsBoundedInt P ∧
      IsBoundedInt Q ∧
      IsThin (wsSupport P) ∧
      IsThin (wsSupport Q) ∧
      (∀ w : List A, P w = 0 ∨ P w = 1) ∧
      wsSub (wsChar C) wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q := by
  obtain ⟨σ, _, D, hD⟩ := isRegular_wordMonoid hreg
  have hM : (PartialDFA.ofDFA D).accepts = WordMonoid C := by
    rw [PartialDFA.accepts_ofDFA, hD]
  obtain ⟨P, Q, hPr, hQr, hPb, hQb, hPt, hQt, hP01, _, heq⟩ :=
    theorem_2_regular_maximal_code_factorization hC hreg (PartialDFA.ofDFA D) hM
  exact ⟨P, Q, hPr, hQr, hPb, hQb, hPt, hQt, hP01, heq⟩

end Theorem2

end BoundedCodeFactors
