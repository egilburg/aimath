module

public import GroupsOfCodesQuestion5.CycleAlignment
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Theorem B (Question 5c): Frobenius Exclusion for Degree `d ≥ 4` and Degree-3 Sharpness

Formalizes Sections 7.2, 8, and 9 of the report:
- First nontranslation tuples `(L, w, A, B)` (Section 7.2), off-zero trajectories during `w`,
  and bounded length `|w| ≤ |Q|`.
- Descent counting forcing `d = 5` and a unique exceptional input `e` with `0 < f(e) < e`
  (Section 8).
- Two ways out of the root visit (`u = w a^j`, `h_L(R_x) = x - e`, offset `δ = 1` or
  `(δ, e) = (2, 4)`), predecessor tuple `(C, z, L, A)` with `z` not starting with `c`,
  and periodic chain of runs `J_{i - ℓ} = j_i` (Sections 8.1–8.3).
- Summing first-entry times `e_i + δ_i = p_{i - 1} + y_{i - 1}` over the period to reach a
  contradiction, proving Theorem B (both decoder and flower forms, plus `D_5` exclusion)
  (Sections 9.1–9.2).
- Sharpness at degree 3 via the explicit 9-word binary maximal bifix code realizing `S_3`
  (Section 9.3).
-/

namespace GroupsOfCodesQuestion5

namespace DetAuto

namespace MinFrobCtx

/-! ### Section 7.2: First nontranslation tuples `(L, w, A, B)` -/

/-- A first-nontranslation tuple `(l, w, a, b)` with slope `m ≠ 1` satisfying eq. (2). -/
structure NontransTuple (C : MinFrobCtx) where
  l : C.D.Alph
  w : List C.D.Alph
  a : C.D.Alph
  b : C.D.Alph
  m : (ZMod C.d)ˣ
  hw_ne : w ≠ []
  hm_ne1 : (m : ZMod C.d) ≠ 1
  hA : ∀ x : ZMod C.d, C.coord a (C.D.eval (C.letterPt l x) w) =
    (m : ZMod C.d) * x + (w.length : ZMod C.d)
  hB : ∀ x : ZMod C.d, C.coord b (C.D.eval (C.letterPt l x) w) =
    x + (w.length : ZMod C.d)
  hsuf : ∀ k, 1 ≤ k → k ≤ w.length →
    C.coord a (C.D.eval C.D.root (w.drop k)) = ((w.length - k : ℕ) : ZMod C.d) ∧
    C.coord b (C.D.eval C.D.root (w.drop k)) = ((w.length - k : ℕ) : ZMod C.d)

/-- Existence of a first-nontranslation tuple (from a shortest word with slope `≠ 1`). -/
theorem exists_nontransTuple (C : MinFrobCtx) : Nonempty (NontransTuple C) := by
  classical
  -- First show some word has slope ≠ 1 between some letter cycles (from nontrivial stabilizer)
  have hex_nt : ∃ n : ℕ, ∃ (l a : C.D.Alph) (w : List C.D.Alph), w.length = n ∧
      ¬ ∀ x : ZMod C.d, C.coord a (C.D.eval (C.letterPt l x) w) =
        x + C.coord a (C.D.eval C.D.root w) := by
    obtain ⟨a₀⟩ := C.D.instNonemptyAlph
    have hfrob := C.hmin.1.all_lines (C.letterCycle_isLine a₀)
    rcases hfrob.2.1 with ⟨p, σ, ⟨w, hw⟩, hσ_ne1, hσ_fix⟩
    refine ⟨w.length, a₀, a₀, w, rfl, fun htrans => ?_⟩
    -- If w acts as a translation on letterCycle a₀, σ is a translation fixing p, hence σ = 1!
    let r := C.coord a₀ (C.D.eval C.D.root w)
    have hσ_tr : ∀ x : ZMod C.d, (σ (C.cycleEquiv a₀ x)).1 = C.letterPt a₀ (x + r) := by
      intro x
      have h1 : C.D.eval (C.letterPt a₀ x) w = (σ (C.cycleEquiv a₀ x)).1 := hw (C.cycleEquiv a₀ x)
      have h2 := htrans x
      rw [h1] at h2
      have hmem : (σ (C.cycleEquiv a₀ x)).1 ∈ C.letterCycle a₀ := (σ (C.cycleEquiv a₀ x)).2
      rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
      rw [← hy, C.coord_letterPt] at h2
      rw [← hy, h2]
    let xp := (C.cycleEquiv a₀).symm p
    have hxp : C.cycleEquiv a₀ xp = p := (C.cycleEquiv a₀).apply_symm_apply p
    have hfix := hσ_tr xp
    rw [hxp, hσ_fix, ← hxp] at hfix
    have hr0 : r = 0 := by
      have h := C.letterPt_inj a₀ hfix
      have := sub_eq_zero.mpr h.symm; simpa using this
    apply hσ_ne1
    apply Equiv.ext; intro q
    let xq := (C.cycleEquiv a₀).symm q
    have hxq : C.cycleEquiv a₀ xq = q := (C.cycleEquiv a₀).apply_symm_apply q
    rw [← hxq]; apply Subtype.ext; rw [hσ_tr xq, hr0, add_zero]; rfl
  let n₀ := Nat.find hex_nt
  rcases Nat.find_spec hex_nt with ⟨l, a, w, hw_len, hnt⟩
  have hshorter_slope1 : ∀ (v : List C.D.Alph), v.length < n₀ → ∀ (l' a' : C.D.Alph) (x : ZMod C.d),
      C.coord a' (C.D.eval (C.letterPt l' x) v) = x + C.coord a' (C.D.eval C.D.root v) := by
    intro v hv l' a'
    by_contra hnot
    exact Nat.find_min hex_nt hv ⟨l', a', v, rfl, hnot⟩
  have hshorter_root : ∀ (k : ℕ) (v : List C.D.Alph), v.length = k → k < n₀ → ∀ a' : C.D.Alph,
      C.coord a' (C.D.eval C.D.root v) = (k : ZMod C.d) := by
    intro k
    induction k with
    | zero =>
      intro v hv _ a'
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero hv
      subst hv0; simp [C.coord_root]
    | succ k ih =>
      intro v hv hlt a'
      cases v with
      | nil => simp at hv
      | cons c v' =>
        have hv'_len : v'.length = k := by simpa using hv
        have hstep : C.D.eval C.D.root (c :: v') = C.D.eval (C.letterPt c 1) v' := by
          rw [eval_cons]; congr 1
          rw [← C.letterPt_zero c, C.letterPt_step, zero_add]
        rw [hstep, hshorter_slope1 v' (by omega) c a' 1, ih v' hv'_len (by omega) a']
        push_cast; ring
  have hw_ne : w ≠ [] := by
    rintro rfl
    apply hnt; intro x
    rw [eval_nil, eval_nil, (C.cycle_alignment l a).1, C.coord_root, add_zero]
  have hw_len' : w.length = n₀ := hw_len
  have hw_pos : 1 ≤ n₀ := by rw [← hw_len']; exact Nat.succ_le_of_lt (List.length_pos_of_ne_nil hw_ne)
  -- Intercept of w at root is n₀ (write w = c :: w' with |w'| < n₀!)
  have hw_root : ∀ a' : C.D.Alph, C.coord a' (C.D.eval C.D.root w) = (w.length : ZMod C.d) := by
    intro a'
    cases w with
    | nil => exact (hw_ne rfl).elim
    | cons c w' =>
      have hstep : C.D.eval C.D.root (c :: w') = C.D.eval (C.letterPt c 1) w' := by
        rw [eval_cons]; congr 1
        rw [← C.letterPt_zero c, C.letterPt_step, zero_add]
      have hw'_lt : w'.length < n₀ := by simp at hw_len'; omega
      rw [hstep, hshorter_slope1 w' hw'_lt c a' 1,
          hshorter_root w'.length w' rfl hw'_lt a']
      simp; ring
  -- Write w = w_pre ++ [b_last]
  let b := w.getLast hw_ne
  let w_pre := w.dropLast
  have hw_split : w = w_pre ++ [b] := (List.dropLast_append_getLast hw_ne).symm
  have hw_pre_len : w_pre.length < n₀ := by
    have := congrArg List.length hw_split; simp at this; omega
  rcases C.word_coord_affine_unit l a w with ⟨m, r, hact, _⟩
  have hr_eq : r = (w.length : ZMod C.d) := by
    have h0 := hact 0
    rw [C.letterPt_zero, hw_root a, mul_zero, zero_add] at h0
    exact h0.symm
  have hm_ne1 : (m : ZMod C.d) ≠ 1 := by
    intro hm1
    apply hnt; intro x
    rw [hact x, hm1, one_mul, hr_eq, hw_root a]
  have hB : ∀ x : ZMod C.d, C.coord b (C.D.eval (C.letterPt l x) w) = x + (w.length : ZMod C.d) := by
    intro x
    conv_lhs => rw [hw_split, eval_append]
    change C.coord b (C.D.step (C.D.eval (C.letterPt l x) w_pre) b) = _
    rw [C.coord_step, hshorter_slope1 w_pre hw_pre_len l b x,
        hshorter_root w_pre.length w_pre rfl hw_pre_len b]
    have hlen : w.length = w_pre.length + 1 := by
      have := congrArg List.length hw_split; simpa using this
    rw [hlen]; push_cast; ring
  refine ⟨⟨l, w, a, b, m, hw_ne, hm_ne1, fun x => by rw [hact x, hr_eq], hB, fun k hk1 hkle => ?_⟩⟩
  have hdrop_len : (w.drop k).length = w.length - k := List.length_drop
  exact ⟨hshorter_root _ (w.drop k) hdrop_len (by omega) a,
         hshorter_root _ (w.drop k) hdrop_len (by omega) b⟩

/-- No positive input `x ≠ 0` can reach `D.root` during `T.w`. -/
theorem NontransTuple.offZero_w {C : MinFrobCtx} (T : NontransTuple C) {x : ZMod C.d} (hx : x ≠ 0) :
    C.OffZeroPath (C.letterPt T.l x) T.w (C.D.eval (C.letterPt T.l x) T.w) := by
  refine ⟨rfl, fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp [C.letterPt_eq_root_iff, hx]
  · intro hhit
    have heval : C.D.eval (C.letterPt T.l x) T.w = C.D.eval C.D.root (T.w.drop k) := by
      conv_lhs => rw [← List.take_append_drop k T.w, eval_append, hhit]
    have h1 := T.hA x
    have h2 := T.hB x
    rw [heval, (T.hsuf k (by omega) hk).1] at h1
    rw [heval, (T.hsuf k (by omega) hk).2] at h2
    have hEq : (T.m : ZMod C.d) * x + (T.w.length : ZMod C.d) = x + (T.w.length : ZMod C.d) :=
      h1.symm.trans h2
    have hmul0 : ((T.m : ZMod C.d) - 1) * x = 0 := by
      rw [sub_mul, one_mul]
      exact sub_eq_zero.mpr (add_right_cancel hEq)
    have hunit : IsUnit ((T.m : ZMod C.d) - 1) := by
      rcases C.word_coord_affine_unit T.l T.a T.w with ⟨m', r', hact', hm'u⟩
      have hm'_eq : (m' : ZMod C.d) = (T.m : ZMod C.d) := by
        have h0 := (T.hA 0).symm.trans (hact' 0)
        have h1' := (T.hA 1).symm.trans (hact' 1)
        simp only [mul_zero, zero_add, mul_one] at h0 h1'
        rw [h0] at h1'
        exact (add_right_cancel h1').symm
      rw [← hm'_eq]
      exact hm'u (hm'_eq.symm ▸ T.hm_ne1)
    exact hx (hunit.mul_right_eq_zero.mp hmul0)

/-- Length of `T.w` is strictly less than `Fintype.card C.D.Q`. -/
theorem NontransTuple.length_lt (C : MinFrobCtx) (T : NontransTuple C) :
    T.w.length < Fintype.card C.D.Q := by
  by_contra hge
  have hle : Fintype.card C.D.Q ≤ T.w.length := Nat.le_of_not_lt hge
  have h1ne : (1 : ZMod C.d) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [C.val_one_eq, ZMod.val_zero] at hv; omega
  have hoff := T.offZero_w h1ne
  let f : Fin (Fintype.card C.D.Q) → {q : C.D.Q // q ≠ C.D.root} := fun i =>
    ⟨C.D.eval (C.letterPt T.l 1) (T.w.take i.1), hoff.2 i.1 (by omega)⟩
  have hlt_card : Fintype.card {q : C.D.Q // q ≠ C.D.root} < Fintype.card (Fin (Fintype.card C.D.Q)) := by
    have h1 : Fintype.card {q : C.D.Q // q ≠ C.D.root} + 1 = Fintype.card C.D.Q := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have : 1 ≤ Fintype.card C.D.Q := Fintype.card_pos_iff.mpr ⟨C.D.root⟩
      omega
    simp; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt f hlt_card with ⟨i, j, hij_ne, hfij⟩
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  let mid := (T.w.drop i.1).take (j.1 - i.1)
  have htake_j : T.w.take j.1 = T.w.take i.1 ++ mid := by
    have h1 : j.1 = i.1 + (j.1 - i.1) := by omega
    rw [h1, List.take_add]
  have hmid_ne : mid ≠ [] := by
    intro h0; have := congrArg List.length h0; simp [mid] at this; omega
  have hloop : C.D.eval (f i).1 mid = (f i).1 := by
    have hval : (f i).1 = (f j).1 := congrArg Subtype.val hfij
    dsimp [f] at hval ⊢
    rw [← eval_append, ← htake_j]; exact hval.symm
  rcases C.D.acyclic_off_root (f i).1 mid (f i).2 hmid_ne hloop with ⟨k, hk, hhit⟩
  have hmid_len : mid.length = j.1 - i.1 := by simp [mid]; omega
  have htake_hit : T.w.take (i.1 + (k + 1)) = T.w.take i.1 ++ mid.take (k + 1) := by
    rw [List.take_add]; congr 1; dsimp [mid]; rw [List.take_take, Nat.min_eq_left (by omega)]
  have hhit_full : C.D.eval (C.letterPt T.l 1) (T.w.take (i.1 + (k + 1))) = C.D.root := by
    rw [htake_hit, eval_append]; exact hhit
  exact hoff.2 (i.1 + (k + 1)) (by omega) hhit_full

/-! ### Section 8: Descent counting (`d = 5`), joint closure, and two ways out -/

/-- Exact descent count for an affine map `f(x) = m * x + r` (`m, m - 1` units) on `ZMod d` (`Odd d`):
the number of `x : ZMod d` with `(f x).val < x.val` is `(d - 1) / 2`. -/
theorem affine_descent_count {d : ℕ} [NeZero d] (hodd : Odd d)
    (m : (ZMod d)ˣ) (r : ZMod d) (hm1 : IsUnit ((m : ZMod d) - 1)) :
    (Finset.univ.filter (fun x : ZMod d => ((m : ZMod d) * x + r).val < x.val)).card =
      (d - 1) / 2 := by
  let f : ZMod d → ZMod d := fun x => (m : ZMod d) * x + r
  let g : ZMod d → ZMod d := fun x => f x - x
  have hf_bi : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun y => ⟨((m⁻¹ : (ZMod d)ˣ) : ZMod d) * (y - r), by simp [f, ← mul_assoc]⟩⟩
    have h1 : (m : ZMod d) * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr (add_right_cancel h)
    exact sub_eq_zero.mp (m.isUnit.mul_right_eq_zero.mp h1)
  have hg_bi : Function.Bijective g := by
    have hg_eq : g = fun x => ((m : ZMod d) - 1) * x + r := by funext x; simp [g, f]; ring
    rw [hg_eq]
    refine ⟨fun x y h => ?_, fun y => ⟨((hm1.unit⁻¹ : (ZMod d)ˣ) : ZMod d) * (y - r), by
      have : ((m : ZMod d) - 1) * ((hm1.unit⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
        simp
      calc ((m : ZMod d) - 1) * (((hm1.unit⁻¹ : (ZMod d)ˣ) : ZMod d) * (y - r)) + r
          = (((m : ZMod d) - 1) * ((hm1.unit⁻¹ : (ZMod d)ˣ) : ZMod d)) * (y - r) + r := by ring
        _ = 1 * (y - r) + r := by rw [this]
        _ = y := by ring⟩⟩
    have h1 : ((m : ZMod d) - 1) * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr (add_right_cancel h)
    exact sub_eq_zero.mp (hm1.mul_right_eq_zero.mp h1)
  -- For each x : ZMod d, in ℤ: (g x).val = (f x).val - x.val + if (f x).val < x.val then d else 0!
  have hpoint : ∀ x : ZMod d,
      ((g x).val : ℤ) = ((f x).val : ℤ) - (x.val : ℤ) + if (f x).val < x.val then (d : ℤ) else 0 := by
    intro x
    have hxd : x.val < d := x.val_lt
    by_cases hlt : (f x).val < x.val
    · simp only [hlt, ↓reduceIte]
      have hcast : g x = ((d + (f x).val - x.val : ℕ) : ZMod d) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]; simp [g]
      have hlt_d : d + (f x).val - x.val < d := by omega
      rw [hcast, ZMod.val_natCast_of_lt hlt_d]
      omega
    · simp only [hlt, ↓reduceIte, add_zero]
      have hle : x.val ≤ (f x).val := Nat.le_of_not_lt hlt
      have hcast : g x = (((f x).val - x.val : ℕ) : ZMod d) := by
        rw [Nat.cast_sub hle]; simp [g]
      have hlt_d : (f x).val - x.val < d := by have := (f x).val_lt; omega
      rw [hcast, ZMod.val_natCast_of_lt hlt_d]
      omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod d))) rfl (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hsum_f : ∑ x : ZMod d, ((f x).val : ℤ) = ∑ x : ZMod d, (x.val : ℤ) :=
    Fintype.sum_bijective f hf_bi _ _ (fun _ => rfl)
  have hsum_g : ∑ x : ZMod d, ((g x).val : ℤ) = ∑ x : ZMod d, (x.val : ℤ) :=
    Fintype.sum_bijective g hg_bi _ _ (fun _ => rfl)
  rw [hsum_f, hsum_g, sub_self, zero_add] at hsum
  have hsum_ite : (∑ x : ZMod d, if (f x).val < x.val then (d : ℤ) else 0) =
      ((Finset.univ.filter (fun x : ZMod d => (f x).val < x.val)).card : ℤ) * (d : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ite] at hsum
  -- Compute 2 * ∑ x : ZMod d, x.val = d * (d - 1) in ℤ!
  have hsum_val : 2 * (∑ x : ZMod d, (x.val : ℤ)) = (d : ℤ) * ((d : ℤ) - 1) := by
    have hnat : 2 * (∑ x : ZMod d, x.val) = d * (d - 1) := by
      have h1 : ∑ x : ZMod d, x.val = ∑ i ∈ Finset.range d, i := by
        have himg : (Finset.range d).image (fun n : ℕ => (n : ZMod d)) = Finset.univ := by
          ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
          exact ⟨x.val, x.val_lt, ZMod.natCast_zmod_val x⟩
        rw [← himg, Finset.sum_image]
        · apply Finset.sum_congr rfl; intro i hi; rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
        · intro i hi j hj hEq
          have h := congrArg ZMod.val hEq
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
               ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at h
      rw [h1]
      have hsum_range : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Nat.mul_add, ih]
          cases n with
          | zero => simp
          | succ m =>
            change (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1)
            ring
      exact hsum_range d
    have hcast : (2 : ℤ) * (∑ x : ZMod d, (x.val : ℤ)) = ((2 * ∑ x : ZMod d, x.val : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, hnat]
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
    rw [Nat.cast_mul, Nat.cast_sub hd_pos, Nat.cast_one]
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rcases hodd with ⟨k, hk⟩
  have hdiv : ((d - 1) / 2 : ℕ) = k := by omega
  rw [hdiv]
  have : (2 : ℤ) * ((Finset.univ.filter (fun x : ZMod d => (f x).val < x.val)).card : ℤ) * (d : ℤ) =
      (2 * k : ℤ) * (d : ℤ) := by
    have hdZ : (d : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    nlinarith
  have h2eq : (2 : ℤ) * ((Finset.univ.filter (fun x : ZMod d => (f x).val < x.val)).card : ℤ) = 2 * (k : ℤ) :=
    mul_right_cancel₀ (ne_of_gt hd_pos) this
  change (Finset.univ.filter (fun x : ZMod d => (f x).val < x.val)).card = k
  omega

/-- Concrete `ZMod 5` check for Section 8.1: every nontranslation `m' * x + r'` (`m' ≠ 0, 1`)
on `ZMod 5` has at least two distinct positive inputs `x₁ ≠ x₂` with `0 < (m' * x + r').val ≤ x.val`. -/
private theorem zmod5_nontrans_two_weak_descents :
    ∀ (m' r' : ZMod 5), m' ≠ 0 → m' ≠ 1 →
      ∃ x₁ x₂ : ZMod 5, x₁ ≠ x₂ ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
        0 < (m' * x₁ + r').val ∧ (m' * x₁ + r').val ≤ x₁.val ∧
        0 < (m' * x₂ + r').val ∧ (m' * x₂ + r').val ≤ x₂.val := by
  decide

/-- Concrete `ZMod 5` check for eq. (4): if a translation `x ↦ x + δ` has no nonzero `x ≠ e`
with `0 < (x + δ).val ≤ x.val`, then `δ.val = 1` or `(δ.val = 2 ∧ e.val = 4)`. -/
private theorem zmod5_return_offset_cases :
    ∀ (δ e : ZMod 5),
      (∀ x : ZMod 5, x ≠ 0 → x ≠ e → (x + δ).val = 0 ∨ x.val < (x + δ).val) →
      δ.val = 1 ∨ (δ.val = 2 ∧ e.val = 4) := by
  decide

set_option maxHeartbeats 400000 in
/-- Joint closure data for a `NontransTuple`: proves `C.d = 5`, unique exceptional input `e`,
first zero-visit time `j` (`1 ≤ j < t`), return closure time `s` (`1 ≤ s`), offset `δ`,
and the predecessor tuple `(c, z, T.l, T.a)`! -/
theorem NontransTuple.closure_and_predecessor (C : MinFrobCtx) (T : NontransTuple C) :
    C.d = 5 ∧
    ∃ (t j s : ℕ) (e : ZMod C.d) (y : ZMod C.d),
      -- Joint closure time t of T.l --(T.w ++ T.a^t)--> T.a
      (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate t T.a)) = C.letterCycle T.a ∧
      (∀ r < t, (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate r T.a)) ≠ C.letterCycle T.a) ∧
      -- Exceptional input e and its closure output y = f(e)
      1 ≤ j ∧ j < t ∧
      0 < y.val ∧ y.val < e.val ∧
      y = (T.m : ZMod C.d) * e + ((T.w.length + t : ℕ) : ZMod C.d) ∧
      C.D.eval (C.letterPt T.l e) (T.w ++ List.replicate j T.a) = C.D.root ∧
      (∀ r < j, C.D.eval (C.letterPt T.l e) (T.w ++ List.replicate r T.a) ≠ C.D.root) ∧
      -- For all x ≠ e, trajectory x avoids letterCycle T.a at all r < t
      (∀ x : ZMod C.d, x ≠ e → ∀ r < t,
        C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate r T.a) ∉ C.letterCycle T.a) ∧
      -- Return closure u = T.w ++ T.a^j, R_x = L_x u, return time s > 0 to letterCycle T.l
      1 ≤ s ∧
      (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate j T.a ++ List.replicate s T.l)) =
        C.letterCycle T.l ∧
      (∀ r < s, (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate j T.a ++ List.replicate r T.l)) ≠
        C.letterCycle T.l) ∧
      (∀ x : ZMod C.d, C.coord T.a (C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate j T.a)) =
        (T.m : ZMod C.d) * (x - e)) ∧
      (∀ x : ZMod C.d, C.coord T.l (C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate j T.a)) =
        x - e) ∧
      (((s : ZMod C.d) - e).val = 1 ∨ (((s : ZMod C.d) - e).val = 2 ∧ e.val = 4)) ∧
      -- Predecessor tuple T_pred with T.w ++ T.a^j = pre ++ T_pred.w, pre ≠ [], pre.getLast = T_pred.l ≠ T_pred.w.head
      ∃ (T_pred : NontransTuple C) (k : ℕ),
        k < (T.w ++ List.replicate j T.a).length ∧
        T_pred.a = T.l ∧
        T_pred.b = T.a ∧
        (T.w ++ List.replicate j T.a)[k]? = some T_pred.l ∧
        T_pred.w = (T.w ++ List.replicate j T.a).drop (k + 1) ∧
        T_pred.w[0]'(List.length_pos_of_ne_nil T_pred.hw_ne) ≠ T_pred.l := by
  classical
  have ⟨hodd, hd5⟩ := C.odd_and_five_le
  -- Step 1: Joint closure time t ≥ 0 of L --(w a^t)--> A
  have hex_t : ∃ t : ℕ, (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate t T.a)) =
      C.letterCycle T.a := by
    refine ⟨C.d * Fintype.card C.D.Q, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro q hq; rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      rw [eval_append]; exact C.eval_projWord_mem T.a _
    · rw [((C.letterCycle_isLine T.l).image_isLine _).2, (C.letterCycle_isLine T.a).2]
  let t := Nat.find hex_t
  have ht_eq : (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate t T.a)) = C.letterCycle T.a :=
    Nat.find_spec hex_t
  have ht_min : ∀ r < t, (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate r T.a)) ≠
      C.letterCycle T.a := fun r hr => Nat.find_min hex_t hr
  -- At most one x : ZMod d can enter letterCycle T.a at any r < t!
  have hat_most_one : ∀ (x₁ x₂ : ZMod C.d) (r₁ r₂ : ℕ), r₁ < t → r₂ < t →
      C.D.eval (C.letterPt T.l x₁) (T.w ++ List.replicate r₁ T.a) ∈ C.letterCycle T.a →
      C.D.eval (C.letterPt T.l x₂) (T.w ++ List.replicate r₂ T.a) ∈ C.letterCycle T.a →
      x₁ = x₂ := by
    intro x₁ x₂ r₁ r₂ hr₁ hr₂ hmem₁ hmem₂
    by_contra hne
    let r := max r₁ r₂
    have hr_lt : r < t := max_lt hr₁ hr₂
    have hstay : ∀ (x : ZMod C.d) (r₀ : ℕ), r₀ ≤ r →
        C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate r₀ T.a) ∈ C.letterCycle T.a →
        C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate r T.a) ∈ C.letterCycle T.a := by
      intro x r₀ hr₀ hm
      rcases Finset.mem_image.mp hm with ⟨y, _, hy⟩
      have hsplit : T.w ++ List.replicate r T.a = (T.w ++ List.replicate r₀ T.a) ++ List.replicate (r - r₀) T.a := by
        rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hr₀]
      rw [hsplit, eval_append, ← hy, C.letterPt_rep]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let J := (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate r T.a))
    have hJ_line : C.D.IsLine J := (C.letterCycle_isLine T.l).image_isLine _
    have hp₁J : C.D.eval (C.letterPt T.l x₁) (T.w ++ List.replicate r T.a) ∈ J :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₁))
    have hp₂J : C.D.eval (C.letterPt T.l x₂) (T.w ++ List.replicate r T.a) ∈ J :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₂))
    have hp₁A := hstay x₁ r₁ (le_max_left _ _) hmem₁
    have hp₂A := hstay x₂ r₂ (le_max_right _ _) hmem₂
    have hp_ne : C.D.eval (C.letterPt T.l x₁) (T.w ++ List.replicate r T.a) ≠
        C.D.eval (C.letterPt T.l x₂) (T.w ++ List.replicate r T.a) := by
      intro hEq
      have hinj := (C.letterCycle_isLine T.l).injOn (T.w ++ List.replicate r T.a)
        (Finset.mem_image_of_mem _ (Finset.mem_univ x₁))
        (Finset.mem_image_of_mem _ (Finset.mem_univ x₂)) hEq
      exact hne (C.letterPt_inj T.l hinj)
    exact ht_min r hr_lt (C.lines_inter_le_one hJ_line (C.letterCycle_isLine T.a) hp₁J hp₁A hp₂J hp₂A hp_ne)
  -- Closure map f(x) = T.m * x + (T.w.length + t)
  let f : ZMod C.d → ZMod C.d := fun x => (T.m : ZMod C.d) * x + ((T.w.length + t : ℕ) : ZMod C.d)
  have heval_t : ∀ x : ZMod C.d, C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate t T.a) = C.letterPt T.a (f x) := by
    intro x
    have hmem : C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate t T.a) ∈ C.letterCycle T.a := by
      rw [← ht_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
    rw [← hz]; congr 1
    have hc : C.coord T.a (C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate t T.a)) = f x := by
      rw [eval_append, C.coord_rep, T.hA x]; simp [f, add_assoc]
    rw [← hz, C.coord_letterPt] at hc; exact hc
  -- Any x with 0 < (f x).val < x.val MUST hit D.root at some 1 ≤ r < t!
  have hdesc_hits : ∀ x : ZMod C.d, 0 < (f x).val → (f x).val < x.val →
      ∃ r, 1 ≤ r ∧ r < t ∧ C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate r T.a) = C.D.root := by
    intro x hfx_pos hfx_lt
    have hx_ne : x ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hfx_lt; omega
    have hfx_ne : f x ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hfx_pos; omega
    by_contra hno
    push Not at hno
    -- Then T.w ++ replicate t T.a is an OffZeroPath from L_x to A_{f x}, contradicting no_offZero_strict_descent!
    have hoff : C.OffZeroPath (C.letterPt T.l x) (T.w ++ List.replicate t T.a) (C.letterPt T.a (f x)) := by
      refine ⟨heval_t x, fun k hk => ?_⟩
      by_cases hkw : k ≤ T.w.length
      · rw [List.take_append_of_le_length hkw]
        exact (T.offZero_w hx_ne).2 k hkw
      · have hgt : T.w.length < k := Nat.lt_of_not_le hkw
        rw [List.take_append, List.take_of_length_le (le_of_lt hgt), List.take_replicate]
        have hr_le : k - T.w.length ≤ t := by rw [List.length_append, List.length_replicate] at hk; omega
        rw [Nat.min_eq_left hr_le]
        by_cases hrt : k - T.w.length < t
        · exact hno (k - T.w.length) (by omega) hrt
        · have hreq : k - T.w.length = t := by omega
          rw [hreq, heval_t x]
          intro h0; rw [C.letterPt_eq_root_iff] at h0; exact hfx_ne h0
    exact C.no_offZero_strict_descent T.l T.a hfx_pos hfx_lt hoff
  -- Count descents!
  have hm1_unit : IsUnit ((T.m : ZMod C.d) - 1) := by
    rcases C.word_coord_affine_unit T.l T.a T.w with ⟨m', r', hact', hm'u⟩
    have hm'_eq : (m' : ZMod C.d) = (T.m : ZMod C.d) := by
      have h0 := (T.hA 0).symm.trans (hact' 0)
      have h1' := (T.hA 1).symm.trans (hact' 1)
      simp only [mul_zero, zero_add, mul_one] at h0 h1'
      rw [h0] at h1'; exact (add_right_cancel h1').symm
    rw [← hm'_eq]; exact hm'u (hm'_eq.symm ▸ T.hm_ne1)
  let Descs := Finset.univ.filter (fun x : ZMod C.d => (f x).val < x.val)
  let PosDescs := Finset.univ.filter (fun x : ZMod C.d => 0 < (f x).val ∧ (f x).val < x.val)
  let ZeroDescs := Finset.univ.filter (fun x : ZMod C.d => (f x).val = 0 ∧ (f x).val < x.val)
  have hDescs_card : Descs.card = (C.d - 1) / 2 :=
    affine_descent_count hodd T.m ((T.w.length + t : ℕ) : ZMod C.d) hm1_unit
  have hPosDescs_le1 : PosDescs.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    rcases Finset.mem_filter.mp hx₁ with ⟨_, h1p, h1lt⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, h2p, h2lt⟩
    rcases hdesc_hits x₁ h1p h1lt with ⟨r₁, _, hr₁, hhit₁⟩
    rcases hdesc_hits x₂ h2p h2lt with ⟨r₂, _, hr₂, hhit₂⟩
    exact hat_most_one x₁ x₂ r₁ r₂ hr₁ hr₂
      (hhit₁ ▸ C.letterPt_zero T.a ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      (hhit₂ ▸ C.letterPt_zero T.a ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  have hZeroDescs_le1 : ZeroDescs.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    have h1 : f x₁ = 0 := (ZMod.val_eq_zero _).mp (Finset.mem_filter.mp hx₁).2.1
    have h2 : f x₂ = 0 := (ZMod.val_eq_zero _).mp (Finset.mem_filter.mp hx₂).2.1
    have hEq : (T.m : ZMod C.d) * (x₁ - x₂) = 0 := by
      rw [mul_sub]; exact sub_eq_zero.mpr (add_right_cancel (h1.trans h2.symm))
    exact sub_eq_zero.mp (T.m.isUnit.mul_right_eq_zero.mp hEq)
  have hDescs_sub : Descs ⊆ PosDescs ∪ ZeroDescs := by
    intro x hx
    have hlt := (Finset.mem_filter.mp hx).2
    by_cases h0 : (f x).val = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hlt⟩)
  have hDescs_le2 : Descs.card ≤ 2 :=
    le_trans (Finset.card_le_card hDescs_sub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hd_eq5 : C.d = 5 := by
    rcases hodd with ⟨k, hk⟩; omega
  have hPosDescs_eq1 : PosDescs.card = 1 := by
    have : Descs.card = 2 := by omega
    have h1 : Descs.card ≤ PosDescs.card + ZeroDescs.card :=
      le_trans (Finset.card_le_card hDescs_sub) (Finset.card_union_le _ _)
    omega
  rcases Finset.card_eq_one.mp hPosDescs_eq1 with ⟨e, he_eq⟩
  have he_mem : e ∈ PosDescs := he_eq.symm ▸ Finset.mem_singleton_self e
  rcases Finset.mem_filter.mp he_mem with ⟨_, hfe_pos, hfe_lt⟩
  have he_ne0 : e ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hfe_lt; omega
  -- First hit time j (1 ≤ j < t) of trajectory e at D.root!
  have hex_j : ∃ r : ℕ, 1 ≤ r ∧ r < t ∧ C.D.eval (C.letterPt T.l e) (T.w ++ List.replicate r T.a) = C.D.root :=
    hdesc_hits e hfe_pos hfe_lt
  let j := Nat.find hex_j
  rcases Nat.find_spec hex_j with ⟨hj1, hjt, hj_hit⟩
  have hj_min : ∀ r < j, C.D.eval (C.letterPt T.l e) (T.w ++ List.replicate r T.a) ≠ C.D.root := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simpa using (T.offZero_w he_ne0).2 T.w.length (le_refl _)
    · intro hhit; exact Nat.find_min hex_j hr ⟨by omega, lt_trans hr hjt, hhit⟩
  -- For EVERY x ≠ e and EVERY r < t, trajectory x avoids letterCycle T.a!
  have hother_no_A : ∀ x : ZMod C.d, x ≠ e → ∀ r < t,
      C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate r T.a) ∉ C.letterCycle T.a := by
    intro x hxe r hr hmem
    exact hxe (hat_most_one x e r j hr hjt hmem
      (hj_hit ▸ C.letterPt_zero T.a ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
  -- Step 2: Two ways out of root visit (Section 8.1)!
  let u := T.w ++ List.replicate j T.a
  have hu_len : u.length = T.w.length + j := by simp [u]
  have hcoordA_u : ∀ x : ZMod C.d, C.coord T.a (C.D.eval (C.letterPt T.l x) u) = (T.m : ZMod C.d) * (x - e) := by
    have h_all : ∀ x : ZMod C.d, C.coord T.a (C.D.eval (C.letterPt T.l x) u) =
        (T.m : ZMod C.d) * x + (u.length : ZMod C.d) := fun x => by
      simp only [u, eval_append, C.coord_rep, T.hA x, hu_len]; push_cast; ring
    have he0 := h_all e
    rw [hj_hit, C.coord_root] at he0
    intro x
    rw [h_all x]
    calc (T.m : ZMod C.d) * x + (u.length : ZMod C.d)
        = (T.m : ZMod C.d) * (x - e) + ((T.m : ZMod C.d) * e + (u.length : ZMod C.d)) := by ring
      _ = (T.m : ZMod C.d) * (x - e) + 0 := by rw [← he0]
      _ = (T.m : ZMod C.d) * (x - e) := add_zero _
  -- Return closure time s of R = L u into letterCycle T.l!
  have hex_s : ∃ s : ℕ, (C.letterCycle T.l).image (fun q => C.D.eval q (u ++ List.replicate s T.l)) =
      C.letterCycle T.l := by
    refine ⟨C.d * Fintype.card C.D.Q, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro q hq; rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      rw [eval_append]; exact C.eval_projWord_mem T.l _
    · rw [((C.letterCycle_isLine T.l).image_isLine _).2, (C.letterCycle_isLine T.l).2]
  let s := Nat.find hex_s
  have hs_eq : (C.letterCycle T.l).image (fun q => C.D.eval q (u ++ List.replicate s T.l)) = C.letterCycle T.l :=
    Nat.find_spec hex_s
  have hs_min : ∀ r < s, (C.letterCycle T.l).image (fun q => C.D.eval q (u ++ List.replicate r T.l)) ≠
      C.letterCycle T.l := fun r hr => Nat.find_min hex_s hr
  -- For x ≠ e and r < s, trajectory x avoids letterCycle T.l (since e is already on letterCycle T.l at r = 0)!
  have hother_no_L : ∀ x : ZMod C.d, x ≠ e → ∀ r < s,
      C.D.eval (C.letterPt T.l x) (u ++ List.replicate r T.l) ∉ C.letterCycle T.l := by
    intro x hxe r hr hmem
    let J := (C.letterCycle T.l).image (fun q => C.D.eval q (u ++ List.replicate r T.l))
    have hJ_line : C.D.IsLine J := (C.letterCycle_isLine T.l).image_isLine _
    have hp₁J : C.D.eval (C.letterPt T.l e) (u ++ List.replicate r T.l) ∈ J :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    have hp₁L : C.D.eval (C.letterPt T.l e) (u ++ List.replicate r T.l) ∈ C.letterCycle T.l := by
      rw [eval_append, hj_hit, C.eval_root_rep_mod]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hp₂J : C.D.eval (C.letterPt T.l x) (u ++ List.replicate r T.l) ∈ J :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hp_ne : C.D.eval (C.letterPt T.l e) (u ++ List.replicate r T.l) ≠
        C.D.eval (C.letterPt T.l x) (u ++ List.replicate r T.l) := by
      intro hEq
      have hinj := (C.letterCycle_isLine T.l).injOn (u ++ List.replicate r T.l)
        (Finset.mem_image_of_mem _ (Finset.mem_univ e))
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)) hEq
      exact hxe (C.letterPt_inj T.l hinj).symm
    exact hs_min r hr (C.lines_inter_le_one hJ_line (C.letterCycle_isLine T.l) hp₁J hp₁L hp₂J hmem hp_ne)
  -- Affine return map g(x) = m' * x + r' on letterCycle T.l under u ++ l^s
  rcases C.word_coord_affine_unit T.l T.l (u ++ List.replicate s T.l) with ⟨m', r', hg_act, _⟩
  let g : ZMod C.d → ZMod C.d := fun x => (m' : ZMod C.d) * x + r'
  have heval_s : ∀ x : ZMod C.d, C.D.eval (C.letterPt T.l x) (u ++ List.replicate s T.l) = C.letterPt T.l (g x) := by
    intro x
    have hmem : C.D.eval (C.letterPt T.l x) (u ++ List.replicate s T.l) ∈ C.letterCycle T.l := by
      rw [← hs_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
    rw [← hz]; congr 1
    have hc := hg_act x; rw [← hz, C.coord_letterPt] at hc; exact hc
  -- For every nonzero x ≠ e, either g(x) = 0 or x.val < (g x).val!
  have hg_no_weak_desc : ∀ x : ZMod C.d, x ≠ 0 → x ≠ e → (g x).val = 0 ∨ x.val < (g x).val := by
    intro x hx0 hxe
    by_contra hnot
    push Not at hnot
    have hgx_pos : 0 < (g x).val := Nat.pos_of_ne_zero hnot.1
    have hgx_le : (g x).val ≤ x.val := hnot.2
    have hgx_ne : g x ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hgx_pos; omega
    -- Show u ++ replicate s T.l is a nonempty OffZeroPath from L_x to L_{g x}!
    have hoff : C.OffZeroPath (C.letterPt T.l x) (u ++ List.replicate s T.l) (C.letterPt T.l (g x)) := by
      refine ⟨heval_s x, fun k hk => ?_⟩
      by_cases hkw : k ≤ T.w.length
      · rw [List.take_append_of_le_length (by rw [hu_len]; omega),
            List.take_append_of_le_length hkw]
        exact (T.offZero_w hx0).2 k hkw
      · by_cases hku : k ≤ u.length
        · rw [List.take_append_of_le_length hku]
          have hgt : T.w.length < k := Nat.lt_of_not_le hkw
          rw [List.take_append, List.take_of_length_le (le_of_lt hgt), List.take_replicate,
              Nat.min_eq_left (by rw [hu_len] at hku; omega)]
          intro hhit
          have hr_lt : k - T.w.length < t := by rw [hu_len] at hku; omega
          exact hother_no_A x hxe (k - T.w.length) hr_lt
            (hhit ▸ C.letterPt_zero T.a ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
        · have hgt : u.length < k := Nat.lt_of_not_le hku
          rw [List.take_append, List.take_of_length_le (le_of_lt hgt), List.take_replicate]
          have hr_le : k - u.length ≤ s := by rw [List.length_append, List.length_replicate] at hk; omega
          rw [Nat.min_eq_left hr_le]
          by_cases hrs : k - u.length < s
          · intro hhit
            exact hother_no_L x hxe (k - u.length) hrs
              (hhit ▸ C.letterPt_zero T.l ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
          · have hreq : k - u.length = s := by omega
            rw [hreq, heval_s x]
            intro h0; rw [C.letterPt_eq_root_iff] at h0; exact hgx_ne h0
    have hne_w : u ++ List.replicate s T.l ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [hu_len] at this; omega
    exact C.no_offZero_weak_descent_same T.l hgx_pos hgx_le hne_w hoff
  -- Transport to ZMod 5 using hd_eq5 to invoke our concrete decide lemmas!
  let e5 : ZMod C.d ≃+* ZMod 5 := ZMod.ringEquivCongr hd_eq5
  have he5_val : ∀ z : ZMod C.d, (e5 z).val = z.val := fun z => by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.val_natCast_of_lt (hd_eq5 ▸ z.val_lt)]
  have hm'_eq1 : (m' : ZMod C.d) = 1 := by
    by_contra hm'_ne1
    have h1 : e5 (m' : ZMod C.d) ≠ 0 := by intro h; exact C.unit_ne_zero m' (e5.injective (by simpa using h))
    have h2 : e5 (m' : ZMod C.d) ≠ 1 := by intro h; exact hm'_ne1 (e5.injective (by simpa using h))
    rcases zmod5_nontrans_two_weak_descents (e5 (m' : ZMod C.d)) (e5 r') h1 h2 with
      ⟨x₁, x₂, hx₁₂, hx₁0, hx₂0, h1p, h1le, h2p, h2le⟩
    -- At least one of e5.symm x₁, e5.symm x₂ is ≠ e!
    have hcheck : ∀ z5 : ZMod 5, z5 ≠ 0 → e5.symm z5 ≠ e →
        0 < (e5 (m' : ZMod C.d) * z5 + e5 r').val → (e5 (m' : ZMod C.d) * z5 + e5 r').val ≤ z5.val → False := by
      intro z5 hz0 hze hp hle
      have hz_ne0 : e5.symm z5 ≠ 0 := fun h => hz0 (by simpa using congrArg e5 h)
      have hres := hg_no_weak_desc (e5.symm z5) hz_ne0 hze
      have hval_g : (g (e5.symm z5)).val = (e5 (m' : ZMod C.d) * z5 + e5 r').val := by
        rw [← he5_val]; congr 1; simp [g]
      have hval_z : (e5.symm z5).val = z5.val := by rw [← he5_val, e5.apply_symm_apply]
      rw [hval_g, hval_z] at hres
      omega
    by_cases h1e : e5.symm x₁ = e
    · have h2e : e5.symm x₂ ≠ e := fun h => hx₁₂ (e5.symm.injective (h1e.trans h.symm))
      exact hcheck x₂ hx₂0 h2e h2p h2le
    · exact hcheck x₁ hx₁0 h1e h1p h1le
  -- Therefore g(x) = x + (s - e) and coord T.l (R_x) = x - e!
  have hr'_eq : r' = (s : ZMod C.d) - e := by
    have he_val := hg_act e
    rw [eval_append, hj_hit, C.eval_root_rep_mod, C.coord_letterPt, hm'_eq1, one_mul] at he_val
    exact eq_sub_of_add_eq' he_val.symm
  have hcoordL_u : ∀ x : ZMod C.d, C.coord T.l (C.D.eval (C.letterPt T.l x) u) = x - e := by
    intro x
    have h1 := hg_act x
    rw [eval_append, C.coord_rep, hm'_eq1, one_mul, hr'_eq] at h1
    calc C.coord T.l (C.D.eval (C.letterPt T.l x) u)
        = (C.coord T.l (C.D.eval (C.letterPt T.l x) u) + (s : ZMod C.d)) - (s : ZMod C.d) := by ring
      _ = (x + ((s : ZMod C.d) - e)) - (s : ZMod C.d) := by rw [h1]
      _ = x - e := by ring
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    -- If s = 0, then R_x ∈ letterCycle T.l for all x, so coord T.a (R_x) = coord T.l (R_x) by alignment!
    have hall : ∀ x : ZMod C.d, (T.m : ZMod C.d) * (x - e) = x - e := by
      intro x
      have hmem : C.D.eval (C.letterPt T.l x) u ∈ C.letterCycle T.l := by
        have h1 : C.D.eval (C.letterPt T.l x) u = C.D.eval (C.letterPt T.l x) (u ++ List.replicate 0 T.l) := by simp
        rw [h1, ← hs0, ← hs_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
      rw [← hcoordA_u x, ← hcoordL_u x, ← hz, (C.cycle_alignment T.l T.a).1, C.coord_letterPt]
    have h1 := hall (e + 1)
    simp only [add_sub_cancel_left, mul_one] at h1
    exact T.hm_ne1 h1
  -- Offset cases eq. (4): δ = (s - e).val is 1, or (δ = 2 ∧ e.val = 4)!
  have hoffset : ((s : ZMod C.d) - e).val = 1 ∨ (((s : ZMod C.d) - e).val = 2 ∧ e.val = 4) := by
    have h5 := zmod5_return_offset_cases (e5 ((s : ZMod C.d) - e)) (e5 e) (fun x5 hx0 hxe => by
      have hx_ne0 : e5.symm x5 ≠ 0 := fun h => hx0 (by simpa using congrArg e5 h)
      have hx_nee : e5.symm x5 ≠ e := fun h => hxe (by simpa using congrArg e5 h)
      have hres := hg_no_weak_desc (e5.symm x5) hx_ne0 hx_nee
      have hg_val : (g (e5.symm x5)).val = (x5 + e5 ((s : ZMod C.d) - e)).val := by
        rw [← he5_val]; congr 1; simp [g, hm'_eq1, hr'_eq]
      have hx_val : (e5.symm x5).val = x5.val := by rw [← he5_val, e5.apply_symm_apply]
      rwa [hg_val, hx_val] at hres)
    rw [he5_val ((s : ZMod C.d) - e), he5_val e] at h5
    exact h5
  -- Step 3: Predecessor tuple T_pred (Section 8.2)!
  -- Notice coord T.l (eval D.root u) = -e ≠ -T.m * e = u.length!
  have hu_root_L_ne : C.coord T.l (C.D.eval C.D.root u) ≠ (u.length : ZMod C.d) := by
    have hL : C.coord T.l (C.D.eval C.D.root u) = -e := by
      simpa [C.letterPt_zero] using hcoordL_u 0
    have hA : (u.length : ZMod C.d) = -(T.m : ZMod C.d) * e := by
      have h1 : C.coord T.a (C.D.eval C.D.root u) = (u.length : ZMod C.d) := by
        simp only [u, eval_append, C.coord_rep, ← C.letterPt_zero T.l, T.hA 0, mul_zero, zero_add, hu_len]
        push_cast; ring
      have h2 : C.coord T.a (C.D.eval C.D.root u) = -(T.m : ZMod C.d) * e := by
        simpa [C.letterPt_zero] using hcoordA_u 0
      exact h1.symm.trans h2
    rw [hL, hA]
    intro hEq
    have hmul0 : ((T.m : ZMod C.d) - 1) * e = 0 := by
      calc ((T.m : ZMod C.d) - 1) * e = (-e) - (-(T.m : ZMod C.d) * e) := by ring
        _ = (-(T.m : ZMod C.d) * e) - (-(T.m : ZMod C.d) * e) := by rw [hEq]
        _ = 0 := sub_self _
    exact he_ne0 (hm1_unit.mul_right_eq_zero.mp hmul0)
  -- Every suffix u.drop r (0 ≤ r ≤ u.length) has coord T.a (eval D.root (u.drop r)) = u.length - r!
  have hu_suf_A : ∀ r ≤ u.length,
      C.coord T.a (C.D.eval C.D.root (u.drop r)) = ((u.length - r : ℕ) : ZMod C.d) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [List.drop_zero, Nat.sub_zero, u, eval_append, C.coord_rep,
        ← C.letterPt_zero T.l, T.hA 0, mul_zero, zero_add, hu_len]
      push_cast; ring
    · by_cases hrw : r ≤ T.w.length
      · have hdrop : u.drop r = T.w.drop r ++ List.replicate j T.a := by
          simp only [u, List.drop_append]
          have : r - T.w.length = 0 := by omega
          rw [this, List.drop_zero]
        rw [hdrop, eval_append, C.coord_rep, (T.hsuf r (by omega) hrw).1]
        have : u.length - r = T.w.length - r + j := by rw [hu_len]; omega
        rw [this]; push_cast; ring
      · have hdrop : u.drop r = List.replicate (u.length - r) T.a := by
          simp only [u, List.drop_append]
          have h1 : T.w.drop r = [] := List.drop_eq_nil_of_le (by omega)
          rw [h1, List.nil_append, List.drop_replicate]
          congr 1; rw [hu_len]; omega
        rw [hdrop, C.eval_root_rep_mod, C.coord_letterPt]
  -- Pick the LARGEST k < u.length with coord T.l (eval D.root (u.drop k)) ≠ u.length - k!
  let badK := (Finset.range u.length).filter (fun k =>
    C.coord T.l (C.D.eval C.D.root (u.drop k)) ≠ ((u.length - k : ℕ) : ZMod C.d))
  have h0_bad : 0 ∈ badK :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hu_len]; omega), by simpa using hu_root_L_ne⟩
  let k := badK.max' ⟨0, h0_bad⟩
  have hk_mem : k ∈ badK := Finset.max'_mem badK ⟨0, h0_bad⟩
  have hk_lt : k < u.length := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_bad : C.coord T.l (C.D.eval C.D.root (u.drop k)) ≠ ((u.length - k : ℕ) : ZMod C.d) :=
    (Finset.mem_filter.mp hk_mem).2
  have hk_after : ∀ r, k < r → r ≤ u.length →
      C.coord T.l (C.D.eval C.D.root (u.drop r)) = ((u.length - r : ℕ) : ZMod C.d) := by
    intro r hkr hru
    by_cases hreq : r = u.length
    · subst hreq; simp [List.drop_length, C.coord_root]
    · by_contra hne
      have hr_bad : r ∈ badK := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have := Finset.le_max' badK r hr_bad
      omega
  let c := u[k]'hk_lt
  let z := u.drop (k + 1)
  have hcz : u.drop k = c :: z := List.drop_eq_getElem_cons hk_lt
  have hz_len : z.length = u.length - (k + 1) := List.length_drop
  have hz_ne : z ≠ [] := by
    intro hz0
    apply hk_bad
    rw [hcz, hz0]
    have hstep : C.D.eval C.D.root [c] = C.letterPt c 1 := by
      rw [eval_cons, eval_nil, ← C.letterPt_zero c, C.letterPt_step, zero_add]
    rw [hstep, (C.cycle_alignment c T.l).1]
    have hlen1 : u.length - k = 1 := by
      have := congrArg List.length hz0; rw [hz_len] at this; simp at this; omega
    rw [hlen1]; simp
  rcases C.word_coord_affine_unit c T.l z with ⟨M, rL, hML, _⟩
  have hrL_eq : rL = (z.length : ZMod C.d) := by
    have h0 := hML 0
    rw [C.letterPt_zero, mul_zero, zero_add] at h0
    have hgood := hk_after (k + 1) (by omega) (by omega)
    rw [← hz_len] at hgood
    exact h0.symm.trans hgood
  have hM_ne1 : (M : ZMod C.d) ≠ 1 := by
    intro hM1
    apply hk_bad
    have h1 := hML 1
    rw [hM1, one_mul, hrL_eq] at h1
    have hev : C.D.eval (C.letterPt c 1) z = C.D.eval C.D.root (u.drop k) := by
      rw [hcz, eval_cons]
      congr 1
      rw [← C.letterPt_zero c, C.letterPt_step, zero_add]
    rw [← hev, h1, hz_len]
    have hsub : u.length - k = 1 + (u.length - (k + 1)) := by omega
    rw [hsub]; push_cast; rfl
  have hpred_A : ∀ x : ZMod C.d, C.coord T.a (C.D.eval (C.letterPt c x) z) = x + (z.length : ZMod C.d) := by
    rcases C.word_coord_affine_unit c T.a z with ⟨MA, rA, hMA, _⟩
    have h0 := hMA 0
    rw [C.letterPt_zero, mul_zero, zero_add] at h0
    have hrA_eq : rA = (z.length : ZMod C.d) := by
      have hg := hu_suf_A (k + 1) (by omega); rw [← hz_len] at hg; exact h0.symm.trans hg
    have h1 := hMA 1
    have hev : C.D.eval (C.letterPt c 1) z = C.D.eval C.D.root (u.drop k) := by
      rw [hcz, eval_cons]; congr 1
      rw [← C.letterPt_zero c, C.letterPt_step, zero_add]
    rw [hev, hu_suf_A k (le_of_lt hk_lt), mul_one, hrA_eq, hz_len] at h1
    have hsub : u.length - k = 1 + (u.length - (k + 1)) := by omega
    rw [hsub] at h1; push_cast at h1
    have hMA1 : (MA : ZMod C.d) = 1 := add_right_cancel h1.symm
    intro x; rw [hMA x, hMA1, one_mul, hrA_eq]
  have hpred_suf : ∀ r, 1 ≤ r → r ≤ z.length →
      C.coord T.l (C.D.eval C.D.root (z.drop r)) = ((z.length - r : ℕ) : ZMod C.d) ∧
      C.coord T.a (C.D.eval C.D.root (z.drop r)) = ((z.length - r : ℕ) : ZMod C.d) := by
    intro r hr1 hrz
    have hdrop : z.drop r = u.drop (k + 1 + r) := by
      dsimp only [z]; rw [List.drop_drop, Nat.add_comm]
    have hsub : u.length - (k + 1 + r) = z.length - r := by rw [hz_len]; omega
    rw [hdrop]
    exact ⟨by rw [hk_after (k + 1 + r) (by omega) (by omega), hsub],
           by rw [hu_suf_A (k + 1 + r) (by omega), hsub]⟩
  let T_pred : NontransTuple C :=
    ⟨c, z, T.l, T.a, M, hz_ne, hM_ne1, fun x => by rw [hML x, hrL_eq], hpred_A, hpred_suf⟩
  -- Prove z[0] ≠ c!
  have hz_head_ne : z[0]'(List.length_pos_of_ne_nil hz_ne) ≠ c := by
    intro hhead
    cases hz_cons : z with
    | nil => exact hz_ne hz_cons
    | cons c' z' =>
      have hcc' : c' = c := by simpa [hz_cons] using hhead
      subst hcc'
      -- Look at x ↦ coord T.l (eval (letterPt c x) z'): at x=0 it is |z'|, at x=1 it is coord T.l (eval root z) = |z| = |z'| + 1!
      rcases C.word_coord_affine_unit c T.l z' with ⟨M', r', hM', _⟩
      have hz'_drop : z' = u.drop (k + 2) := by
        have : z.drop 1 = z' := by simp [hz_cons]
        rw [← this]; simp [z, List.drop_drop]
      have hz'_len : z'.length = u.length - (k + 2) := by rw [hz'_drop, List.length_drop]
      have h0 := hM' 0
      rw [C.letterPt_zero, mul_zero, zero_add, hz'_drop, hk_after (k + 2) (by omega) (by
        have := congrArg List.length hz_cons; rw [hz_len] at this; simp at this; omega), ← hz'_len] at h0
      have h1 := hM' 1
      have hev1 : C.D.eval (C.letterPt c 1) z' = C.D.eval C.D.root z := by
        rw [hz_cons, eval_cons]; congr 1
        rw [← C.letterPt_zero c, C.letterPt_step, zero_add]
      rw [hev1, mul_one, ← h0] at h1
      have hz_good := hk_after (k + 1) (by omega) (by omega)
      rw [← hz_len] at hz_good
      rw [hz_good] at h1
      have hlen_z : z.length = z'.length + 1 := by rw [hz_cons]; simp
      rw [hlen_z] at h1; push_cast at h1
      have hM'1 : (M' : ZMod C.d) = 1 := by
        have hadd : (M' : ZMod C.d) + (z'.length : ZMod C.d) = 1 + (z'.length : ZMod C.d) := by
          calc (M' : ZMod C.d) + (z'.length : ZMod C.d) = (z'.length : ZMod C.d) + 1 := h1.symm
            _ = 1 + (z'.length : ZMod C.d) := add_comm _ _
        exact add_right_cancel hadd
      -- Now evaluate coord T.l (eval (letterPt c 1) z) = coord T.l (eval (letterPt c 2) z') = 2 + |z'| = 1 + |z|!
      have h2 := hM' 2
      rw [hM'1, one_mul, ← h0] at h2
      have hev2 : C.D.eval (C.letterPt c 2) z' = C.D.eval (C.letterPt c 1) z := by
        rw [hz_cons, eval_cons]; congr 1
        rw [C.letterPt_step]; ring_nf
      rw [hev2, hML 1, mul_one, hrL_eq, hlen_z] at h2
      push_cast at h2
      apply hM_ne1
      have hadd : (M : ZMod C.d) + ((z'.length : ZMod C.d) + 1) = 1 + ((z'.length : ZMod C.d) + 1) := by
        calc (M : ZMod C.d) + ((z'.length : ZMod C.d) + 1) = 2 + (z'.length : ZMod C.d) := h2
          _ = 1 + ((z'.length : ZMod C.d) + 1) := by ring
      exact add_right_cancel hadd
  exact ⟨hd_eq5, t, j, s, e, f e, ht_eq, ht_min, hj1, hjt, hfe_pos, hfe_lt, rfl,
    hj_hit, hj_min, hother_no_A, hs_pos, hs_eq, hs_min, hcoordA_u, hcoordL_u, hoffset,
    T_pred, k, hk_lt, rfl, rfl, List.getElem?_eq_getElem hk_lt, rfl, hz_head_ne⟩

/-! ### Section 8.3 & Section 9: Maximal runs, periodic chain, and summing first-entry times -/

/-- The list of lengths of maximal constant runs of identical letters in a word `w`. -/
def runLens {α : Type*} [DecidableEq α] : List α → List ℕ
  | [] => []
  | [_a] => [1]
  | a :: b :: t =>
    if a = b then
      match runLens (b :: t) with
      | [] => [1]
      | n :: ns => (n + 1) :: ns
    else 1 :: runLens (b :: t)

theorem runLens_ne_nil {α : Type*} [DecidableEq α] {w : List α} (hw : w ≠ []) :
    runLens w ≠ [] := by
  match w with
  | [] => exact (hw rfl).elim
  | [_] => simp [runLens]
  | a :: b :: t =>
    simp only [runLens]
    split_ifs
    · cases h : runLens (b :: t) <;> simp
    · simp

theorem runLens_replicate {α : Type*} [DecidableEq α] (a : α) (n : ℕ) (hn : 1 ≤ n) :
    runLens (List.replicate n a) = [n] := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [runLens]
    | succ n' =>
      have hrep : List.replicate (n' + 2) a = a :: a :: List.replicate n' a := rfl
      rw [hrep]
      simp only [runLens, ↓reduceIte]
      have hsub : a :: List.replicate n' a = List.replicate (n' + 1) a := rfl
      rw [hsub, ih (by omega)]

theorem runLens_cons_ne {α : Type*} [DecidableEq α] {a : α} {w : List α} (hw : w ≠ [])
    (hne : w[0]'(List.length_pos_of_ne_nil hw) ≠ a) :
    runLens (a :: w) = 1 :: runLens w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons b t =>
    have hab : a ≠ b := fun h => hne (by simpa using h.symm)
    simp [runLens, hab]

theorem runLens_replicate_append_ne {α : Type*} [DecidableEq α] (a : α) (n : ℕ) (hn : 1 ≤ n)
    {w : List α} (hw : w ≠ []) (hne : w[0]'(List.length_pos_of_ne_nil hw) ≠ a) :
    runLens (List.replicate n a ++ w) = n :: runLens w := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using runLens_cons_ne hw hne
    | succ n' =>
      have h1 : List.replicate (n' + 2) a ++ w = a :: (a :: (List.replicate n' a ++ w)) := rfl
      rw [h1]
      simp only [runLens, ↓reduceIte]
      have h2 : a :: (List.replicate n' a ++ w) = List.replicate (n' + 1) a ++ w := rfl
      rw [h2, ih (by omega)]

theorem runLens_append_ne {α : Type*} [DecidableEq α] {u v : List α}
    (hu : u ≠ []) (hv : v ≠ [])
    (hne : u.getLast hu ≠ v[0]'(List.length_pos_of_ne_nil hv)) :
    runLens (u ++ v) = runLens u ++ runLens v := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a u' ih =>
    cases u' with
    | nil =>
      simp only [List.singleton_append]
      have hab : v[0]'(List.length_pos_of_ne_nil hv) ≠ a := by simpa using hne.symm
      rw [runLens_cons_ne hv hab]
      simp [runLens]
    | cons b u'' =>
      have hu'_ne : b :: u'' ≠ [] := List.cons_ne_nil b u''
      have hlast : (b :: u'').getLast hu'_ne ≠ v[0]'(List.length_pos_of_ne_nil hv) := by
        simpa using hne
      have ih' := ih hu'_ne hlast
      simp only [List.cons_append]
      by_cases hab : a = b
      · subst hab
        simp only [runLens, ↓reduceIte] at ih' ⊢
        rw [← List.cons_append, ih']
        cases h : runLens (a :: u'') with
        | nil => exact (runLens_ne_nil hu'_ne h).elim
        | cons n ns => simp
      · simp only [runLens, hab, ↓reduceIte]
        rw [← List.cons_append, ih']
        rfl

theorem runLens_length_append_replicate_le {α : Type*} [DecidableEq α]
    (w : List α) (a : α) (n : ℕ) :
    (runLens (w ++ List.replicate n a)).length ≤ (runLens w).length + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hw : w = []
    · subst hw; simp [runLens_replicate a n (by omega)]
    · by_cases hlast : w.getLast hw = a
      · -- Merging into the last run of w does NOT increase the number of runs!
        have hmerge : ∀ (u : List α) (hu : u ≠ []), u.getLast hu = a →
            (runLens (u ++ List.replicate n a)).length = (runLens u).length := by
          intro u
          induction u with
          | nil => intro hu; exact (hu rfl).elim
          | cons x u' ih =>
            intro hu hgl
            cases u' with
            | nil =>
              have hxa : x = a := by simpa using hgl
              subst hxa
              have hrep : [x] ++ List.replicate n x = List.replicate (n + 1) x := rfl
              rw [hrep, runLens_replicate x (n + 1) (by omega)]
              simp [runLens]
            | cons y u'' =>
              have hu'_ne : y :: u'' ≠ [] := List.cons_ne_nil y u''
              have hgl' : (y :: u'').getLast hu'_ne = a := by simpa using hgl
              have ih' := ih hu'_ne hgl'
              simp only [List.cons_append, runLens]
              split_ifs
              · cases h1 : runLens (y :: (u'' ++ List.replicate n a)) with
                | nil => exact (runLens_ne_nil (List.cons_ne_nil _ _) h1).elim
                | cons m₁ ms₁ =>
                  cases h2 : runLens (y :: u'') with
                  | nil => exact (runLens_ne_nil hu'_ne h2).elim
                  | cons m₂ ms₂ =>
                    simp only [List.length_cons] at ih' ⊢
                    rw [List.cons_append, h1, h2] at ih'
                    simpa using ih'
              · simp only [List.length_cons]
                exact congrArg Nat.succ ih'
        rw [hmerge w hw hlast]; omega
      · have hrep_ne : List.replicate n a ≠ [] := by intro h0; simp at h0; omega
        have hrep_head : (List.replicate n a)[0]'(List.length_pos_of_ne_nil hrep_ne) = a := by
          simp
        rw [runLens_append_ne hw hrep_ne (by rwa [hrep_head]), runLens_replicate a n (by omega)]
        simp

theorem runLens_eq_singleton_iff {α : Type*} [DecidableEq α] {u : List α} (hu : u ≠ []) :
    (runLens u).length = 1 ↔ u = List.replicate u.length (u.getLast hu) := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a u' ih =>
    cases u' with
    | nil => simp [runLens]
    | cons b u'' =>
      have hu'_ne : b :: u'' ≠ [] := List.cons_ne_nil b u''
      constructor
      · intro hlen
        by_cases hab : a = b
        · subst hab
          have hlen' : (runLens (a :: u'')).length = 1 := by
            simp only [runLens, ↓reduceIte] at hlen
            cases h : runLens (a :: u'') with
            | nil => exact (runLens_ne_nil hu'_ne h).elim
            | cons m ms => rw [h] at hlen; simpa using hlen
          have hrep' := (ih hu'_ne).mp hlen'
          have hgl : (a :: a :: u'').getLast (List.cons_ne_nil _ _) = (a :: u'').getLast hu'_ne := rfl
          have hhead : a = (a :: u'').getLast hu'_ne := by
            have := congrArg (fun l => l[0]?) hrep'
            simp at this
            exact this
          rw [hgl, List.length_cons, List.replicate_succ]
          calc a :: a :: u'' = (a :: u'').getLast hu'_ne :: (a :: u'') := by rw [← hhead]
            _ = (a :: u'').getLast hu'_ne :: List.replicate (a :: u'').length ((a :: u'').getLast hu'_ne) :=
              congrArg (List.cons _) hrep'
        · simp only [runLens, hab, ↓reduceIte, List.length_cons] at hlen
          have hne := runLens_ne_nil hu'_ne
          have hpos : 0 < (runLens (b :: u'')).length := List.length_pos_of_ne_nil hne
          omega
      · intro hrep
        rw [hrep, runLens_replicate _ _ (by simp)]
        simp

theorem runLens_append_replicate_eq {α : Type*} [DecidableEq α] {w : List α} (hw : w ≠ [])
    {a : α} {n : ℕ} (hn : 1 ≤ n)
    (hlen : (runLens (w ++ List.replicate n a)).length = (runLens w).length + 1) :
    runLens (w ++ List.replicate n a) = runLens w ++ [n] := by
  have hrep_ne : List.replicate n a ≠ [] := by intro h0; simp at h0; omega
  have hrep_head : (List.replicate n a)[0]'(List.length_pos_of_ne_nil hrep_ne) = a := by simp
  by_cases hlast : w.getLast hw = a
  · exfalso
    -- Same merging lemma as above shows length = (runLens w).length!
    have hmerge : ∀ (u : List α) (hu : u ≠ []), u.getLast hu = a →
        (runLens (u ++ List.replicate n a)).length = (runLens u).length := by
      intro u
      induction u with
      | nil => intro hu; exact (hu rfl).elim
      | cons x u' ih =>
        intro hu hgl
        cases u' with
        | nil =>
          have hxa : x = a := by simpa using hgl
          subst hxa
          have hrep : [x] ++ List.replicate n x = List.replicate (n + 1) x := rfl
          rw [hrep, runLens_replicate x (n + 1) (by omega)]; simp [runLens]
        | cons y u'' =>
          have hu'_ne : y :: u'' ≠ [] := List.cons_ne_nil y u''
          have ih' := ih hu'_ne (by simpa using hgl)
          simp only [List.cons_append, runLens]
          split_ifs
          · cases h1 : runLens (y :: (u'' ++ List.replicate n a)) with
            | nil => exact (runLens_ne_nil (List.cons_ne_nil _ _) h1).elim
            | cons m₁ ms₁ =>
              cases h2 : runLens (y :: u'') with
              | nil => exact (runLens_ne_nil hu'_ne h2).elim
              | cons m₂ ms₂ => rw [List.cons_append, h1, h2] at ih'; simpa using ih'
          · simp only [List.length_cons]; exact congrArg Nat.succ ih'
    rw [hmerge w hw hlast] at hlen; omega
  · rw [runLens_append_ne hw hrep_ne (by rwa [hrep_head]), runLens_replicate a n hn]

/-- **Main impossibility theorem (Sections 8 & 9)**: No `MinFrobCtx` can exist! -/
theorem not_exists_minFrobCtx (C : MinFrobCtx) : False := by
  classical
  -- Step 1: Canonical key (l, w, a, b) of a NontransTuple lives in a finite type!
  let Key := C.D.Alph × {w : List C.D.Alph // w.length < Fintype.card C.D.Q} × C.D.Alph × C.D.Alph
  have hKey_fin : Finite Key := by
    have hW_fin : Finite {w : List C.D.Alph // w.length < Fintype.card C.D.Q} := by
      let toFin : {w : List C.D.Alph // w.length < Fintype.card C.D.Q} →
          (Fin (Fintype.card C.D.Q) → Option C.D.Alph) := fun w i => w.1[i.1]?
      have hinj : Function.Injective toFin := by
        intro w₁ w₂ heq
        apply Subtype.ext
        apply List.ext_getElem?
        intro i
        by_cases hi : i < Fintype.card C.D.Q
        · exact congrFun heq ⟨i, hi⟩
        · have h1 : w₁.1.length ≤ i := le_trans (le_of_lt w₁.2) (Nat.le_of_not_lt hi)
          have h2 : w₂.1.length ≤ i := le_trans (le_of_lt w₂.2) (Nat.le_of_not_lt hi)
          rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
      exact Finite.of_injective toFin hinj
    exact inferInstance
  -- Define canonical predecessor function on NontransTuple C using closure_and_predecessor!
  have hstep : ∀ T : NontransTuple C,
      ∃ (t j s : ℕ) (e y : ZMod C.d) (T' : NontransTuple C) (k : ℕ),
        (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate t T.a)) = C.letterCycle T.a ∧
        (∀ r < t, (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate r T.a)) ≠ C.letterCycle T.a) ∧
        1 ≤ j ∧ j < t ∧
        0 < y.val ∧ y.val < e.val ∧
        y = (T.m : ZMod C.d) * e + ((T.w.length + t : ℕ) : ZMod C.d) ∧
        C.D.eval (C.letterPt T.l e) (T.w ++ List.replicate j T.a) = C.D.root ∧
        (∀ r < j, C.D.eval (C.letterPt T.l e) (T.w ++ List.replicate r T.a) ≠ C.D.root) ∧
        (∀ x : ZMod C.d, x ≠ e → ∀ r < t,
          C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate r T.a) ∉ C.letterCycle T.a) ∧
        1 ≤ s ∧
        (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate j T.a ++ List.replicate s T.l)) =
          C.letterCycle T.l ∧
        (∀ r < s, (C.letterCycle T.l).image (fun q => C.D.eval q (T.w ++ List.replicate j T.a ++ List.replicate r T.l)) ≠
          C.letterCycle T.l) ∧
        (∀ x : ZMod C.d, C.coord T.a (C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate j T.a)) =
          (T.m : ZMod C.d) * (x - e)) ∧
        (∀ x : ZMod C.d, C.coord T.l (C.D.eval (C.letterPt T.l x) (T.w ++ List.replicate j T.a)) =
          x - e) ∧
        (((s : ZMod C.d) - e).val = 1 ∨ (((s : ZMod C.d) - e).val = 2 ∧ e.val = 4)) ∧
        k < (T.w ++ List.replicate j T.a).length ∧
        T'.a = T.l ∧ T'.b = T.a ∧
        (T.w ++ List.replicate j T.a)[k]? = some T'.l ∧
        T'.w = (T.w ++ List.replicate j T.a).drop (k + 1) ∧
        T'.w[0]'(List.length_pos_of_ne_nil T'.hw_ne) ≠ T'.l := by
    intro T
    rcases NontransTuple.closure_and_predecessor C T with ⟨_, t, j, s, e, y, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, h14, h15, h16, T', k, h17, h18, h19, h20, h21, h22⟩
    exact ⟨t, j, s, e, y, T', k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22⟩
  obtain ⟨T₀⟩ := C.exists_nontransTuple
  have hd5 : C.d = 5 := (NontransTuple.closure_and_predecessor C T₀).1
  have hmod5 : ∀ a : ℕ, a % C.d = a % 5 := fun a => congrArg (a % ·) hd5
  -- Extract canonical functions on NontransTuple C (note: key uniquely determines the tuple's m too!)
  let toKey : NontransTuple C → Key := fun T => (T.l, ⟨T.w, T.length_lt C⟩, T.a, T.b)
  have hkey_eq_m : ∀ T₁ T₂ : NontransTuple C, toKey T₁ = toKey T₂ → T₁.m = T₂.m := by
    intro T₁ T₂ heq
    have hl : T₁.l = T₂.l := congrArg Prod.fst heq
    have hw : T₁.w = T₂.w := congrArg (fun x : Key => x.2.1.1) heq
    have ha : T₁.a = T₂.a := congrArg (fun x : Key => x.2.2.1) heq
    apply Units.ext
    have h1 := T₁.hA 1
    have h2 := T₂.hA 1
    rw [hl, hw, ha] at h1
    simp only [mul_one] at h1 h2
    exact add_right_cancel (h1.symm.trans h2)
  -- Since Key is finite, define a canonical predecessor map on the finite subset of valid Keys!
  let ValidKey := {K : Key // ∃ T : NontransTuple C, toKey T = K}
  have hVK_fin : Finite ValidKey := inferInstance
  choose tF jF sF eF yF predF kF hstep_spec using hstep
  let pickT : ValidKey → NontransTuple C := fun K => K.2.choose
  have hpickT : ∀ K : ValidKey, toKey (pickT K) = K.1 := fun K => K.2.choose_spec
  let nextVK : ValidKey → ValidKey := fun K => ⟨toKey (predF (pickT K)), ⟨predF (pickT K), rfl⟩⟩
  let startVK : ValidKey := ⟨toKey T₀, ⟨T₀, rfl⟩⟩
  let seqVK : ℕ → ValidKey := fun n => nextVK^[n] startVK
  rcases Finite.exists_ne_map_eq_of_infinite seqVK with ⟨n₁, n₂, hn_ne, hseq_eq⟩
  wlog hn_lt : n₁ < n₂ generalizing n₁ n₂
  · exact this n₂ n₁ hn_ne.symm hseq_eq.symm (lt_of_le_of_ne (not_lt.mp hn_lt) hn_ne.symm)
  let P := n₂ - n₁
  have hP_pos : 0 < P := by omega
  have : NeZero P := ⟨Nat.ne_of_gt hP_pos⟩
  -- Periodic chain indexed by ZMod P where index (i - 1) is the predecessor of index i!
  have hseq_per : ∀ m : ℕ, seqVK (n₁ + m + P) = seqVK (n₁ + m) := by
    intro m
    induction m with
    | zero =>
      have hadd : n₁ + 0 + P = n₂ := by omega
      rw [hadd]; exact hseq_eq.symm
    | succ m ih =>
      have h1 : n₁ + (m + 1) + P = (n₁ + m + P) + 1 := by omega
      have h2 : n₁ + (m + 1) = (n₁ + m) + 1 := by omega
      rw [h1, h2]
      dsimp only [seqVK]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg nextVK ih
  have hseq_mod : ∀ a b : ℕ, a % P = b % P → seqVK (n₁ + a) = seqVK (n₁ + b) := by
    have hmul : ∀ q r : ℕ, seqVK (n₁ + (r + q * P)) = seqVK (n₁ + r) := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have h1 : n₁ + (r + (q + 1) * P) = n₁ + (r + q * P) + P := by ring
        rw [h1, hseq_per, ih r]
    intro a b hab
    have ha : a = a % P + (a / P) * P := by have := Nat.div_add_mod a P; rw [Nat.mul_comm] at this; omega
    have hb : b = b % P + (b / P) * P := by have := Nat.div_add_mod b P; rw [Nat.mul_comm] at this; omega
    conv_lhs => rw [ha]
    conv_rhs => rw [hb]
    rw [hmul, hmul, hab]
  let chainVK : ZMod P → ValidKey := fun i => seqVK (n₁ + (-i).val)
  let T : ZMod P → NontransTuple C := fun i => pickT (chainVK i)
  have hpred_key : ∀ i : ZMod P, toKey (predF (T i)) = toKey (T (i - 1)) := by
    intro i
    have h1 : nextVK (chainVK i) = chainVK (i - 1) := by
      dsimp [chainVK]
      have hstep1 : nextVK (seqVK (n₁ + (-i).val)) = seqVK (n₁ + ((-i).val + 1)) := by
        dsimp [seqVK]
        rw [← Function.iterate_succ_apply' nextVK]
        rfl
      rw [hstep1]
      apply hseq_mod
      have hneg : -(i - 1) = -i + 1 := by ring
      have hmod : ((-i).val + 1) % P = (-(i - 1)).val := by
        rw [hneg, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    rw [hpickT (chainVK (i - 1)), ← h1]
  have hpred_l : ∀ i, (predF (T i)).l = (T (i - 1)).l := fun i => congrArg Prod.fst (hpred_key i)
  have hpred_w : ∀ i, (predF (T i)).w = (T (i - 1)).w := fun i => congrArg (fun x : Key => x.2.1.1) (hpred_key i)
  have hpred_a : ∀ i, (predF (T i)).a = (T (i - 1)).a := fun i => congrArg (fun x : Key => x.2.2.1) (hpred_key i)
  have hpred_b : ∀ i, (predF (T i)).b = (T (i - 1)).b := fun i => congrArg (fun x : Key => x.2.2.2) (hpred_key i)
  -- Step 2: Run count constancy around the period (Section 8.3)!
  let jI : ZMod P → ℕ := fun i => jF (T i)
  let tI : ZMod P → ℕ := fun i => tF (T i)
  let sI : ZMod P → ℕ := fun i => sF (T i)
  let eI : ZMod P → ZMod C.d := fun i => eF (T i)
  let yI : ZMod P → ZMod C.d := fun i => yF (T i)
  let kI : ZMod P → ℕ := fun i => kF (T i)
  let JI : ZMod P → ℕ := fun i => kI i + 1
  have hu_eq_split : ∀ i : ZMod P,
      (T i).w ++ List.replicate (jI i) (T i).a =
      ((T i).w ++ List.replicate (jI i) (T i).a).take (JI i) ++ (T (i - 1)).w := by
    intro i
    rcases hstep_spec (T i) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hw_eq, _⟩
    rw [← hpred_w i, hw_eq]
    exact (List.take_append_drop (JI i) _).symm
  have hruns_le : ∀ i : ZMod P, (runLens (T (i - 1)).w).length ≤ (runLens (T i).w).length := by
    intro i
    rcases hstep_spec (T i) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hk_lt, _, _, hl_get, _, hhead_eq⟩
    let u := (T i).w ++ List.replicate (jI i) (T i).a
    let pre := u.take (JI i)
    have hk_lt' : kI i < u.length := hk_lt
    have hpre_len : pre.length = kI i + 1 := List.length_take_of_le (by dsimp only [JI]; omega)
    have hpre_ne : pre ≠ [] := by
      intro h0; have := congrArg List.length h0
      rw [hpre_len] at this; simp at this
    have hpre_last : pre.getLast hpre_ne = (T (i - 1)).l := by
      rw [List.getLast_eq_getElem, List.getElem_take]
      have hidx : pre.length - 1 = kI i := by omega
      have hget : u[kI i]'hk_lt' = (predF (T i)).l :=
        Option.some.inj ((List.getElem?_eq_getElem hk_lt').symm.trans hl_get)
      simp only [hidx, ← hpred_l i]
      exact hget
    have hhead_ne : (T (i - 1)).w[0]'(List.length_pos_of_ne_nil (T (i - 1)).hw_ne) ≠ (T (i - 1)).l := by
      have hpw := hpred_w i
      have hpl := hpred_l i
      simp only [← hpw, ← hpl]
      exact hhead_eq
    have hrun_u : runLens u = runLens pre ++ runLens (T (i - 1)).w := by
      have hsplit : u = pre ++ (T (i - 1)).w := hu_eq_split i
      rw [hsplit]
      exact runLens_append_ne hpre_ne (T (i - 1)).hw_ne (by rw [hpre_last]; exact Ne.symm hhead_ne)
    have hpre_pos : 1 ≤ (runLens pre).length :=
      Nat.succ_le_of_lt (List.length_pos_of_ne_nil (runLens_ne_nil hpre_ne))
    have hlen_u : (runLens u).length ≤ (runLens (T i).w).length + 1 :=
      runLens_length_append_replicate_le (T i).w (T i).a (jI i)
    have hlen_split : (runLens u).length = (runLens pre).length + (runLens (T (i - 1)).w).length := by
      rw [hrun_u, List.length_append]
    omega
  -- Hence (runLens (T i).w).length is constant = ℓ ≥ 1 across all i : ZMod P!
  have hruns_const : ∀ i : ZMod P, (runLens (T i).w).length = (runLens (T 0).w).length := by
    have hstep_eq : ∀ i : ZMod P, (runLens (T (i - 1)).w).length = (runLens (T i).w).length := by
      -- Walk around the cycle of length P: (runLens (T i).w).length ≤ (runLens (T (i + n)).w).length for all n!
      have hwalk : ∀ (n : ℕ) (i : ZMod P), (runLens (T (i - (n : ZMod P))).w).length ≤ (runLens (T i).w).length := by
        intro n
        induction n with
        | zero => intro i; simp
        | succ n ih =>
          intro i
          have h1 : i - ((n + 1 : ℕ) : ZMod P) = (i - (n : ZMod P)) - 1 := by push_cast; ring
          rw [h1]
          exact le_trans (hruns_le _) (ih i)
      intro i
      apply le_antisymm (hruns_le i)
      have h1 := hwalk (P - 1) (i - 1)
      have h2 : (i - 1) - ((P - 1 : ℕ) : ZMod P) = i := by
        have hP1 : ((P - 1 : ℕ) : ZMod P) + ((1 : ℕ) : ZMod P) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ P), ZMod.natCast_self]
        simp only [Nat.cast_one] at hP1
        calc (i - 1) - ((P - 1 : ℕ) : ZMod P) = i - (((P - 1 : ℕ) : ZMod P) + 1) := by ring
          _ = i - 0 := by rw [hP1]
          _ = i := sub_zero i
      rwa [h2] at h1
    intro i
    have hnat : ∀ n : ℕ, (runLens (T (-(n : ZMod P))).w).length = (runLens (T 0).w).length := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : -((n + 1 : ℕ) : ZMod P) = -(n : ZMod P) - 1 := by push_cast; ring
        rw [h1, hstep_eq, ih]
    have hi := hnat (-i).val
    simpa [ZMod.natCast_zmod_val] using hi
  let ℓ := (runLens (T 0).w).length
  have hℓ_pos : 1 ≤ ℓ := Nat.succ_le_of_lt (List.length_pos_of_ne_nil (runLens_ne_nil (T 0).hw_ne))
  -- Exact shift equation (5) and runLens shift at EVERY step i : ZMod P!
  have hshift_eq : ∀ i : ZMod P,
      (T i).w ++ List.replicate (jI i) (T i).a = List.replicate (JI i) (T (i - 1)).l ++ (T (i - 1)).w ∧
      runLens (T i).w ++ [jI i] = JI i :: runLens (T (i - 1)).w := by
    intro i
    rcases hstep_spec (T i) with ⟨_, _, hj1, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hk_lt, _, _, hl_get, _, hhead_eq⟩
    let u := (T i).w ++ List.replicate (jI i) (T i).a
    let pre := u.take (JI i)
    have hk_lt' : kI i < u.length := hk_lt
    have hpre_len : pre.length = JI i := List.length_take_of_le (by dsimp only [JI]; omega)
    have hpre_ne : pre ≠ [] := by intro h0; have := congrArg List.length h0; rw [hpre_len] at this; simp [JI] at this
    have hpre_last : pre.getLast hpre_ne = (T (i - 1)).l := by
      rw [List.getLast_eq_getElem, List.getElem_take]
      have hidx : pre.length - 1 = kI i := by rw [hpre_len]; simp [JI]
      have hget : u[kI i]'hk_lt' = (predF (T i)).l :=
        Option.some.inj ((List.getElem?_eq_getElem hk_lt').symm.trans hl_get)
      simp only [hidx, ← hpred_l i]
      exact hget
    have hhead_ne : (T (i - 1)).w[0]'(List.length_pos_of_ne_nil (T (i - 1)).hw_ne) ≠ (T (i - 1)).l := by
      have hpw := hpred_w i
      have hpl := hpred_l i
      simp only [← hpw, ← hpl]
      exact hhead_eq
    have hrun_u : runLens u = runLens pre ++ runLens (T (i - 1)).w := by
      have hsplit : u = pre ++ (T (i - 1)).w := hu_eq_split i
      rw [hsplit]
      exact runLens_append_ne hpre_ne (T (i - 1)).hw_ne (by rw [hpre_last]; exact Ne.symm hhead_ne)
    have hpre_pos : 1 ≤ (runLens pre).length :=
      Nat.succ_le_of_lt (List.length_pos_of_ne_nil (runLens_ne_nil hpre_ne))
    have hlen_le : (runLens u).length ≤ (runLens (T i).w).length + 1 :=
      runLens_length_append_replicate_le (T i).w (T i).a (jI i)
    have hlen_eq_const : (runLens (T (i - 1)).w).length = (runLens (T i).w).length := by
      rw [hruns_const (i - 1), hruns_const i]
    have hlen_u_split : (runLens u).length = (runLens pre).length + (runLens (T (i - 1)).w).length := by
      rw [hrun_u, List.length_append]
    have hpre_runs1 : (runLens pre).length = 1 := by omega
    have hu_runs : (runLens u).length = (runLens (T i).w).length + 1 := by omega
    have hpre_rep : pre = List.replicate (JI i) (T (i - 1)).l := by
      rw [← hpre_len, ← hpre_last]
      exact (runLens_eq_singleton_iff hpre_ne).mp hpre_runs1
    have hword_eq : u = List.replicate (JI i) (T (i - 1)).l ++ (T (i - 1)).w := by
      rw [← hpre_rep]; exact hu_eq_split i
    have hrun_lhs : runLens u = runLens (T i).w ++ [jI i] :=
      runLens_append_replicate_eq (T i).hw_ne hj1 hu_runs
    have hrun_rhs : runLens u = JI i :: runLens (T (i - 1)).w := by
      rw [hword_eq]
      exact runLens_replicate_append_ne (T (i - 1)).l (JI i) (by simp [JI]) (T (i - 1)).hw_ne hhead_ne
    exact ⟨hword_eq, hrun_lhs.symm.trans hrun_rhs⟩
  -- Deduce J_{i - ℓ} = j_i as exact integers!
  have hJ_shift_eq_j : ∀ i : ZMod P, JI (i - (ℓ : ZMod P)) = jI i := by
    -- By induction on r < ℓ, (runLens (T (i - (r + 1))).w)[ℓ - 1 - r] = jI i!
    have htrack : ∀ (r : ℕ), r < ℓ → ∀ i : ZMod P,
        (runLens (T (i - ((r + 1 : ℕ) : ZMod P))).w)[ℓ - 1 - r]'(by rw [hruns_const]; omega) = jI i := by
      intro r
      induction r with
      | zero =>
        intro _ i
        have h := (hshift_eq i).2
        have hidx := congrArg (fun l : List ℕ => l[ℓ]?) h
        have hlen_i : (runLens (T i).w).length = ℓ := hruns_const i
        rw [List.getElem?_append_right (by omega), hlen_i, Nat.sub_self, List.getElem?_cons_zero] at hidx
        have hℓ_sub : ℓ = (ℓ - 1) + 1 := by omega
        rw [hℓ_sub, List.getElem?_cons_succ] at hidx
        have hlt : ℓ - 1 < (runLens (T (i - 1)).w).length := by rw [hruns_const]; omega
        rw [List.getElem?_eq_getElem hlt] at hidx
        injection hidx with hidx
        simpa using hidx.symm
      | succ r ih =>
        intro hr i
        have hprev := ih (by omega) i
        let i' := i - ((r + 1 : ℕ) : ZMod P)
        have h := (hshift_eq i').2
        have hlen_i' : (runLens (T i').w).length = ℓ := hruns_const i'
        have hidx := congrArg (fun l : List ℕ => l[ℓ - 1 - r]?) h
        rw [List.getElem?_append_left (by omega)] at hidx
        have hsub : ℓ - 1 - r = (ℓ - 1 - (r + 1)) + 1 := by omega
        conv_rhs at hidx => rw [hsub, List.getElem?_cons_succ]
        have hlt1 : ℓ - 1 - r < (runLens (T i').w).length := by omega
        have hlt2 : ℓ - 1 - (r + 1) < (runLens (T (i' - 1)).w).length := by rw [hruns_const]; omega
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hidx
        injection hidx with hidx
        have hi'_sub : i' - 1 = i - ((r + 1 + 1 : ℕ) : ZMod P) := by simp [i']; ring
        have heq_w : (runLens (T (i - ((r + 1 + 1 : ℕ) : ZMod P))).w)[ℓ - 1 - (r + 1)]'(by rw [hruns_const]; omega) =
            (runLens (T (i' - 1)).w)[ℓ - 1 - (r + 1)]'hlt2 := by
          congr 1; rw [hi'_sub]
        rw [heq_w, ← hidx]
        exact hprev
    intro i
    have h0 := htrack (ℓ - 1) (by omega) i
    have hsub0 : ℓ - 1 - (ℓ - 1) = 0 := by omega
    have hadd0 : ℓ - 1 + 1 = ℓ := by omega
    let iL := i - (ℓ : ZMod P)
    have h := (hshift_eq iL).2
    have hhead := congrArg (fun l : List ℕ => l[0]?) h
    have hlen_iL : (runLens (T iL).w).length = ℓ := hruns_const iL
    rw [List.getElem?_append_left (by omega), List.getElem?_cons_zero,
        List.getElem?_eq_getElem (by omega : 0 < (runLens (T iL).w).length)] at hhead
    injection hhead with hhead
    rw [← hhead]
    simpa [hsub0, hadd0, iL] using h0
  -- Step 3: Section 9 inequalities and exact integer identity e_i + δ_i = p_{i - 1} + y_{i - 1}!
  let xI : ZMod P → ℕ := fun i => JI i % 5
  let pI : ZMod P → ℕ := fun i => jI i % 5
  let δI : ZMod P → ℕ := fun i => ((sI i : ZMod C.d) - eI i).val
  have hp_eq_x : ∀ i : ZMod P, pI i = xI (i - (ℓ : ZMod P)) := fun i => by
    simp only [pI, xI, hJ_shift_eq_j i]
  -- 1 ≤ x_i ≤ δ_i ≤ 2 for every i : ZMod P!
  have hx_bounds : ∀ i : ZMod P, 1 ≤ xI i ∧ xI i ≤ δI i ∧ δI i ≤ 2 := by
    intro i
    rcases hstep_spec (T i) with ⟨_, _, _, _, hy_pos, hy_lt, _, hj_hit, _, _, _, hs_eq, hs_min,
      hcoordA, hcoordL, hoffset, _, ha_pred, hb_pred, _, _, _⟩
    change 0 < (yI i).val at hy_pos
    change (yI i).val < (eI i).val at hy_lt
    change δI i = 1 ∨ (δI i = 2 ∧ (eI i).val = 4) at hoffset
    have hδ_le2 : δI i ≤ 2 := by rcases hoffset with h1 | ⟨h2, _⟩ <;> omega
    have hδ_pos : 1 ≤ δI i := by rcases hoffset with h1 | ⟨h2, _⟩ <;> omega
    have hR0_eq : C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a) =
        C.D.eval (C.letterPt (T (i - 1)).l (JI i : ZMod C.d)) (T (i - 1)).w := by
      rw [(hshift_eq i).1, eval_append, C.eval_root_rep_mod]
    have hx_ne0 : (JI i : ZMod C.d) ≠ 0 := by
      intro h0
      rw [h0, C.letterPt_zero] at hR0_eq
      -- Then R_0 = eval D.root w_{i-1} has equal coord l_i and coord a_i!
      have ha_eq : (T (i - 1)).a = (T i).l := (hpred_a i).symm.trans ha_pred
      have hb_eq : (T (i - 1)).b = (T i).a := (hpred_b i).symm.trans hb_pred
      have hcL : C.coord (T i).l (C.D.eval C.D.root (T (i - 1)).w) = ((T (i - 1)).w.length : ZMod C.d) := by
        rw [← ha_eq, ← C.letterPt_zero (T (i - 1)).l, (T (i - 1)).hA 0, mul_zero, zero_add]
      have hcA : C.coord (T i).a (C.D.eval C.D.root (T (i - 1)).w) = ((T (i - 1)).w.length : ZMod C.d) := by
        rw [← hb_eq, ← C.letterPt_zero (T (i - 1)).l, (T (i - 1)).hB 0, zero_add]
      have hcL' : C.coord (T i).l (C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a)) = -eI i := by
        simpa [C.letterPt_zero] using hcoordL 0
      have hcA' : C.coord (T i).a (C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a)) =
          -(T i).m * eI i := by
        simpa [C.letterPt_zero] using hcoordA 0
      rw [hR0_eq, hcL] at hcL'
      rw [hR0_eq, hcA] at hcA'
      have hEq : -eI i = -((T i).m : ZMod C.d) * eI i := hcL'.symm.trans hcA'
      have hmul0 : (((T i).m : ZMod C.d) - 1) * eI i = 0 := by
        calc (((T i).m : ZMod C.d) - 1) * eI i = (-eI i) - (-((T i).m : ZMod C.d) * eI i) := by ring
          _ = (-((T i).m : ZMod C.d) * eI i) - (-((T i).m : ZMod C.d) * eI i) := by rw [hEq]
          _ = 0 := sub_self _
      have hm1_u : IsUnit (((T i).m : ZMod C.d) - 1) := by
        rcases C.word_coord_affine_unit (T i).l (T i).a (T i).w with ⟨m', _, hact', hmu⟩
        have hm'_eq : (m' : ZMod C.d) = ((T i).m : ZMod C.d) := by
          have h0 := ((T i).hA 0).symm.trans (hact' 0)
          have h1 := ((T i).hA 1).symm.trans (hact' 1)
          simp only [mul_zero, zero_add, mul_one] at h0 h1
          rw [h0] at h1; exact (add_right_cancel h1).symm
        rw [← hm'_eq]; exact hmu (hm'_eq.symm ▸ (T i).hm_ne1)
      have he0 : eI i = 0 := hm1_u.mul_right_eq_zero.mp hmul0
      rw [he0, ZMod.val_zero] at hy_lt; omega
    have hx_val : (JI i : ZMod C.d).val = xI i := by
      rw [ZMod.val_natCast, hmod5]
    have hx_pos : 1 ≤ xI i := by
      have : (JI i : ZMod C.d).val ≠ 0 := fun h => hx_ne0 ((ZMod.val_eq_zero _).mp h)
      omega
    -- Build OffZeroPath from letterPt c_{i-1} (JI i) along w_{i-1} ++ l_i^{s_i} to letterPt l_i (s_i - e_i)!
    have he_ne0 : eI i ≠ 0 := by
      intro h0; rw [h0, ZMod.val_zero] at hy_lt; omega
    have hδ_ne0 : (sI i : ZMod C.d) - eI i ≠ 0 := by
      intro h0; have : δI i = 0 := by simp [δI, h0]
      omega
    have hend : C.D.eval (C.letterPt (T (i - 1)).l (JI i : ZMod C.d))
        ((T (i - 1)).w ++ List.replicate (sI i) (T i).l) =
        C.letterPt (T i).l ((sI i : ZMod C.d) - eI i) := by
      rw [eval_append, ← hR0_eq, ← eval_append]
      have hmem : C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate (sI i) (T i).l) ∈
          C.letterCycle (T i).l := by
        rw [← hs_eq]
        exact Finset.mem_image_of_mem _ (C.letterPt_zero (T i).l ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
      rw [← hz]; congr 1
      have hc : C.coord (T i).l (C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate (sI i) (T i).l)) =
          (sI i : ZMod C.d) - eI i := by
        rw [eval_append, C.coord_rep, ← C.letterPt_zero (T i).l, hcoordL 0]
        ring
      rw [← hz, C.coord_letterPt] at hc; exact hc
    have hoff : C.OffZeroPath (C.letterPt (T (i - 1)).l (JI i : ZMod C.d))
        ((T (i - 1)).w ++ List.replicate (sI i) (T i).l)
        (C.letterPt (T i).l ((sI i : ZMod C.d) - eI i)) := by
      refine ⟨hend, fun r hr => ?_⟩
      by_cases hrw : r ≤ (T (i - 1)).w.length
      · rw [List.take_append_of_le_length hrw]
        exact ((T (i - 1)).offZero_w hx_ne0).2 r hrw
      · have hgt : (T (i - 1)).w.length < r := Nat.lt_of_not_le hrw
        rw [List.take_append, List.take_of_length_le (le_of_lt hgt), List.take_replicate]
        have hr_le : r - (T (i - 1)).w.length ≤ sI i := by
          rw [List.length_append, List.length_replicate] at hr; omega
        rw [Nat.min_eq_left hr_le, eval_append, ← hR0_eq, ← eval_append]
        by_cases hrs : r - (T (i - 1)).w.length < sI i
        · -- R_0 cannot hit letterCycle l_i before s_i, since R_{e_i} = root is already on letterCycle l_i!
          intro hhit
          let r' := r - (T (i - 1)).w.length
          let J := (C.letterCycle (T i).l).image (fun q => C.D.eval q ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r' (T i).l))
          have hJ_line : C.D.IsLine J := (C.letterCycle_isLine (T i).l).image_isLine _
          have hp₁J : C.D.eval (C.letterPt (T i).l (eI i)) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r' (T i).l) ∈ J :=
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hp₁L : C.D.eval (C.letterPt (T i).l (eI i)) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r' (T i).l) ∈ C.letterCycle (T i).l := by
            rw [eval_append, hj_hit, C.eval_root_rep_mod]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hp₂J : C.D.eval (C.letterPt (T i).l 0) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r' (T i).l) ∈ J :=
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
          have hp₂L : C.D.eval (C.letterPt (T i).l 0) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r' (T i).l) ∈ C.letterCycle (T i).l := by
            rw [C.letterPt_zero, hhit, ← C.letterPt_zero (T i).l]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
          have hp_ne : C.D.eval (C.letterPt (T i).l (eI i)) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r' (T i).l) ≠
              C.D.eval (C.letterPt (T i).l 0) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r' (T i).l) := by
            intro hEq
            have hinj := (C.letterCycle_isLine (T i).l).injOn _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) hEq
            exact he_ne0 (C.letterPt_inj (T i).l hinj)
          exact hs_min r' hrs
            (C.lines_inter_le_one hJ_line (C.letterCycle_isLine (T i).l) hp₁J hp₁L hp₂J hp₂L hp_ne)
        · have hreq : r - (T (i - 1)).w.length = sI i := by omega
          rw [hreq, eval_append, hR0_eq, ← eval_append, hend]
          intro h0; rw [C.letterPt_eq_root_iff] at h0; exact hδ_ne0 h0
    have hx_le_δ : xI i ≤ δI i := by
      by_contra hgt
      have hδ_val_pos : 0 < ((sI i : ZMod C.d) - eI i).val := hδ_pos
      have hδ_lt_x : ((sI i : ZMod C.d) - eI i).val < (JI i : ZMod C.d).val := by
        rw [hx_val]; change δI i < xI i; omega
      exact C.no_offZero_strict_descent (T (i - 1)).l (T i).l hδ_val_pos hδ_lt_x hoff
    exact ⟨hx_pos, hx_le_δ, hδ_le2⟩
  have hp_bounds : ∀ i : ZMod P, 1 ≤ pI i ∧ pI i ≤ 2 := fun i => by
    rw [hp_eq_x i]
    have := hx_bounds (i - (ℓ : ZMod P))
    omega
  -- Section 9.2: x_i ≠ e_{i-1} and exact first-entry identity s_i = t_{i-1}!
  have hmain_eq : ∀ i : ZMod P, (eI i).val + δI i = pI (i - 1) + (yI (i - 1)).val := by
    intro i
    rcases hstep_spec (T i) with ⟨_, _, _, _, he_pos, he_gt, _, hj_hit, _, _, _, hs_eq, hs_min,
      _, hcoordL, hoffset, _, ha_pred, _, _, _, _⟩
    rcases hstep_spec (T (i - 1)) with ⟨ht_eq_prev, _, _, hjlt, hy_pos, hy_lt, hy_formula,
      hj_hit_prev, _, hother_no_A_prev, _, _, _, _, _, _, _, _, _, _, _, _⟩
    change 0 < (yI i).val at he_pos
    change (yI i).val < (eI i).val at he_gt
    change δI i = 1 ∨ (δI i = 2 ∧ (eI i).val = 4) at hoffset
    change jI (i - 1) < tI (i - 1) at hjlt
    change 0 < (yI (i - 1)).val at hy_pos
    change (yI (i - 1)).val < (eI (i - 1)).val at hy_lt
    change yI (i - 1) = ((T (i - 1)).m : ZMod C.d) * eI (i - 1) + (((T (i - 1)).w.length + tI (i - 1) : ℕ) : ZMod C.d) at hy_formula
    have ha_prev : (T (i - 1)).a = (T i).l := (hpred_a i).symm.trans ha_pred
    have hR0_eq : C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a) =
        C.D.eval (C.letterPt (T (i - 1)).l (JI i : ZMod C.d)) (T (i - 1)).w := by
      rw [(hshift_eq i).1, eval_append, C.eval_root_rep_mod]
    have hx_ne_E : (JI i : ZMod C.d) ≠ eI (i - 1) := by
      intro hEq
      have hhit : C.D.eval (C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a))
          (List.replicate (jI (i - 1)) (T i).l) = C.D.root := by
        rw [hR0_eq, hEq, ← eval_append, ← ha_prev]
        exact hj_hit_prev
      have hcoord := congrArg (C.coord (T i).l) hhit
      rw [C.coord_rep, C.coord_root, ← C.letterPt_zero (T i).l, hcoordL 0, zero_sub] at hcoord
      have hp_eq_e : (jI (i - 1) : ZMod C.d) = eI i := by
        calc (jI (i - 1) : ZMod C.d) = (-eI i + (jI (i - 1) : ZMod C.d)) + eI i := by ring
          _ = 0 + eI i := by rw [hcoord]
          _ = eI i := zero_add _
      have he_eq_4 : (eI i).val = 4 := by
        have hE_ge2 : 2 ≤ (eI (i - 1)).val := by omega
        have hx_eq_E : xI i = (eI (i - 1)).val := by
          have := congrArg ZMod.val hEq
          rw [ZMod.val_natCast, hmod5] at this
          exact this
        have hx_b := hx_bounds i
        have hδ_eq2 : δI i = 2 := by omega
        rcases hoffset with h1 | ⟨_, he4⟩
        · omega
        · exact he4
      have hp_val : pI (i - 1) = 4 := by
        have := congrArg ZMod.val hp_eq_e
        rw [ZMod.val_natCast, hmod5, he_eq_4] at this
        exact this
      have := hp_bounds (i - 1)
      omega
    -- First entry time of R_0 into letterCycle (T i).l is BOTH sI i AND tI (i - 1)!
    have hR0_not_before_s : ∀ r < sI i,
        C.D.eval (C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a))
          (List.replicate r (T i).l) ∉ C.letterCycle (T i).l := by
      intro r hr hmem
      have he_ne0 : eI i ≠ 0 := by
        intro h0; rw [h0, ZMod.val_zero] at he_gt; omega
      let J := (C.letterCycle (T i).l).image (fun q => C.D.eval q ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r (T i).l))
      have hJ_line : C.D.IsLine J := (C.letterCycle_isLine (T i).l).image_isLine _
      have hp₁J : C.D.eval (C.letterPt (T i).l (eI i)) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r (T i).l) ∈ J :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hp₁L : C.D.eval (C.letterPt (T i).l (eI i)) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r (T i).l) ∈ C.letterCycle (T i).l := by
        rw [eval_append, hj_hit, C.eval_root_rep_mod]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hp₂J : C.D.eval (C.letterPt (T i).l 0) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r (T i).l) ∈ J :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      have hp₂L : C.D.eval (C.letterPt (T i).l 0) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r (T i).l) ∈ C.letterCycle (T i).l := by
        rwa [C.letterPt_zero, eval_append]
      have hp_ne : C.D.eval (C.letterPt (T i).l (eI i)) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r (T i).l) ≠
          C.D.eval (C.letterPt (T i).l 0) ((T i).w ++ List.replicate (jI i) (T i).a ++ List.replicate r (T i).l) := by
        intro hEq
        have hinj := (C.letterCycle_isLine (T i).l).injOn _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) hEq
        exact he_ne0 (C.letterPt_inj (T i).l hinj)
      exact hs_min r hr
        (C.lines_inter_le_one hJ_line (C.letterCycle_isLine (T i).l) hp₁J hp₁L hp₂J hp₂L hp_ne)
    have hR0_in_at_s : C.D.eval (C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a))
        (List.replicate (sI i) (T i).l) ∈ C.letterCycle (T i).l := by
      rw [← eval_append, ← hs_eq]
      exact Finset.mem_image_of_mem _ (C.letterPt_zero (T i).l ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    have hR0_not_before_t : ∀ r < tI (i - 1),
        C.D.eval (C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a))
          (List.replicate r (T i).l) ∉ C.letterCycle (T i).l := by
      intro r hr
      rw [hR0_eq, ← eval_append, ← ha_prev]
      exact hother_no_A_prev (JI i : ZMod C.d) hx_ne_E r hr
    have hR0_in_at_t : C.D.eval (C.D.eval C.D.root ((T i).w ++ List.replicate (jI i) (T i).a))
        (List.replicate (tI (i - 1)) (T i).l) ∈ C.letterCycle (T i).l := by
      rw [hR0_eq, ← eval_append, ← ha_prev, ← ht_eq_prev]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hs_eq_t : sI i = tI (i - 1) := by
      apply le_antisymm
      · by_contra hgt; exact hR0_not_before_s (tI (i - 1)) (Nat.lt_of_not_le hgt) hR0_in_at_t
      · by_contra hgt; exact hR0_not_before_t (sI i) (Nat.lt_of_not_le hgt) hR0_in_at_s
    -- Congruence mod 5: e_i + δ_i ≡ s_i = t_{i - 1} ≡ p_{i - 1} + y_{i - 1} (mod 5)!
    have hmod_lhs : ((eI i).val + δI i : ℕ) % 5 = sI i % 5 := by
      have h1 : (((eI i).val + δI i : ℕ) : ZMod C.d) = (sI i : ZMod C.d) := by
        push_cast; simp only [δI, ZMod.natCast_zmod_val]; ring
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast, hmod5, hmod5] at h2
      exact h2
    have hmod_rhs : (pI (i - 1) + (yI (i - 1)).val) % 5 = tI (i - 1) % 5 := by
      -- At time j_{i - 1}, trajectory e_{i - 1} of T(i - 1) is at D.root; t_{i - 1} - j_{i - 1} more steps give y_{i - 1}!
      have hstep_y : C.coord (T (i - 1)).a
          (C.D.eval (C.letterPt (T (i - 1)).l (eI (i - 1)))
            ((T (i - 1)).w ++ List.replicate (tI (i - 1)) (T (i - 1)).a)) = yI (i - 1) := by
        rw [eval_append, C.coord_rep, (T (i - 1)).hA (eI (i - 1)), hy_formula]
        push_cast; ring
      have hsplit : (T (i - 1)).w ++ List.replicate (tI (i - 1)) (T (i - 1)).a =
          ((T (i - 1)).w ++ List.replicate (jI (i - 1)) (T (i - 1)).a) ++
            List.replicate (tI (i - 1) - jI (i - 1)) (T (i - 1)).a := by
        rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le (le_of_lt hjlt)]
      rw [hsplit, eval_append, hj_hit_prev, C.eval_root_rep_mod, C.coord_letterPt] at hstep_y
      have ht_mod : (tI (i - 1) : ZMod C.d) = (jI (i - 1) : ZMod C.d) + yI (i - 1) := by
        rw [← hstep_y, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hjlt)]
      have h2 := congrArg ZMod.val ht_mod
      rw [ZMod.val_natCast, ZMod.val_add, ZMod.val_natCast, hmod5, hmod5, hmod5] at h2
      simpa [pI, Nat.add_mod] using h2.symm
    have hcongr : ((eI i).val + δI i) % 5 = (pI (i - 1) + (yI (i - 1)).val) % 5 := by
      rw [hmod_lhs, hs_eq_t, hmod_rhs]
    -- Range bounds: 3 ≤ e_i + δ_i ≤ 6 and 2 ≤ p_{i - 1} + y_{i - 1} ≤ 5 → exact integer equality!
    have he_lt5 : (eI i).val < 5 := hd5 ▸ (eI i).val_lt
    have hδ_b := hx_bounds i
    have hp_b := hp_bounds (i - 1)
    have he_prev_lt5 : (eI (i - 1)).val < 5 := hd5 ▸ (eI (i - 1)).val_lt
    omega
  -- Final sum contradiction over ZMod P!
  have hsum_eq : ∑ i : ZMod P, ((eI i).val + δI i) = ∑ i : ZMod P, (xI i + (yI i).val) := by
    calc ∑ i : ZMod P, ((eI i).val + δI i)
        = ∑ i : ZMod P, (pI (i - 1) + (yI (i - 1)).val) := Finset.sum_congr rfl (fun i _ => hmain_eq i)
      _ = ∑ i : ZMod P, (pI i + (yI i).val) :=
          Fintype.sum_equiv (Equiv.subRight (1 : ZMod P)) _ _ (fun _ => rfl)
      _ = (∑ i : ZMod P, pI i) + ∑ i : ZMod P, (yI i).val := Finset.sum_add_distrib
      _ = (∑ i : ZMod P, xI (i - (ℓ : ZMod P))) + ∑ i : ZMod P, (yI i).val := by
          congr 1; exact Finset.sum_congr rfl (fun i _ => hp_eq_x i)
      _ = (∑ i : ZMod P, xI i) + ∑ i : ZMod P, (yI i).val := by
          congr 1; exact Fintype.sum_equiv (Equiv.subRight (ℓ : ZMod P)) _ _ (fun _ => rfl)
      _ = ∑ i : ZMod P, (xI i + (yI i).val) := Finset.sum_add_distrib.symm
  have hsum_lt : ∑ i : ZMod P, (xI i + (yI i).val) < ∑ i : ZMod P, ((eI i).val + δI i) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have h1 := (hx_bounds i).2.1
    have h2 : (yI i).val < (eI i).val := (hstep_spec (T i)).2.2.2.2.2.1
    omega
  omega

end MinFrobCtx

end DetAuto

/-! ### Theorem B (Question 5c) and `D_5` corollary -/

theorem dihedral5_isFrobeniusAction : IsFrobeniusAction dihedral5Action := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    let σ : Equiv.Perm (ZMod 5) := Equiv.addRight (y - x)
    refine ⟨σ, ⟨false, y - x, fun z => by simp [σ]⟩, by simp [σ]⟩
  · let σ : Equiv.Perm (ZMod 5) := Equiv.neg (ZMod 5)
    refine ⟨0, σ, ⟨true, 0, fun z => by simp [σ]⟩, ?_, by simp [σ]⟩
    intro h1
    have h := congrArg (fun g : Equiv.Perm (ZMod 5) => g 1) h1
    exact (by decide : (-1 : ZMod 5) ≠ 1) h
  · rintro σ ⟨s, t, hσ⟩ hne x y hx hy
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hσ
      have hx' := hσ x; rw [hx] at hx'
      have ht0 : t = 0 := by
        calc t = (x + t) - x := by ring
          _ = x - x := by rw [← hx']
          _ = 0 := sub_self _
      exfalso; apply hne; ext z; rw [hσ z, ht0, add_zero]; rfl
    | true =>
      simp only [↓reduceIte] at hσ
      have hx' := hσ x; rw [hx] at hx'
      have hy' := hσ y; rw [hy] at hy'
      have h2 : (2 : ZMod 5) * (x - y) = 0 := by
        calc (2 : ZMod 5) * (x - y) = (x - (-x + t)) - (y - (-y + t)) := by ring
          _ = (x - x) - (y - y) := by rw [← hx', ← hy']
          _ = 0 := by ring
      have h2u : IsUnit (2 : ZMod 5) := by decide
      exact sub_eq_zero.mp (h2u.mul_right_eq_zero.mp h2)

/-- **Theorem B (Question 5c — Frobenius exclusion for degree `d ≥ 4`)**. -/
theorem theorem_B_no_frobenius_group_ge_four_thm {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (X : Finset (List α)) (hmax : IsMaximalPrefixCode (X : Set (List α))) :
    (∀ I, IsMinImage X I → 4 ≤ I.card →
      ¬ IsFrobeniusAction {σ : Equiv.Perm I | IsDecoderPerm X I σ}) ∧
    (∀ e, IsMinRankIdempotent (flowerAutomaton (X : Set (List α))) e → 4 ≤ (fixSet e).ncard →
      ¬ IsFrobeniusAction
        {σ : Equiv.Perm (fixSet e) | IsLocalPerm (flowerAutomaton (X : Set (List α))) e σ}) ∧
    (∀ I, IsMinImage X I →
      ¬ IsPermIso {σ : Equiv.Perm I | IsDecoderPerm X I σ} dihedral5Action) := by
  classical
  have hdec_no : ∀ I, IsMinImage X I → 4 ≤ I.card →
      ¬ IsFrobeniusAction {σ : Equiv.Perm I | IsDecoderPerm X I σ} := by
    intro I hI hd hfrob
    rcases DetAuto.exists_detAuto_of_maxPrefix X hmax hI hfrob with ⟨D₀, hD₀⟩
    have hex : ∃ n : ℕ, ∃ D : DetAuto, Fintype.card D.Q = n ∧ D.HasFrobAction I.card :=
      ⟨Fintype.card D₀.Q, D₀, rfl, hD₀⟩
    let nMin := Nat.find hex
    rcases Nat.find_spec hex with ⟨D, hD_card, hD_frob⟩
    have hmin : D.IsMinimalFrob I.card := ⟨hD_frob, fun D' hD' => by
      rw [hD_card]; exact Nat.find_min' hex ⟨D', rfl, hD'⟩⟩
    exact DetAuto.MinFrobCtx.not_exists_minFrobCtx ⟨D, I.card, hd, hmin⟩
  have hid := section_5_flower_decoder_identification_thm X hmax
  refine ⟨hdec_no, ?_, ?_⟩
  · intro e he hd hfrob
    rcases hid.2.2.2.2.1 with ⟨I, hI⟩
    have hiso := hid.2.2.2.2.2 e I he hI
    rcases hiso with ⟨ψ, hψ⟩
    have hcard_eq : (fixSet e).ncard = I.card := by
      have : Finite (FlowerState (X : Set (List α))) := hid.1.finite_states X hmax.1.isCode
      have hfin : (fixSet e).Finite := Set.toFinite _
      let _ : Fintype (fixSet e) := hfin.fintype
      rw [Set.ncard_eq_toFinset_card _ hfin, Set.Finite.card_toFinset, Fintype.card_congr ψ,
          Fintype.card_coe]
    exact hdec_no I hI (hcard_eq ▸ hd) (DetAuto.isFrobeniusAction_of_isPermIso ⟨ψ, hψ⟩ hfrob)
  · intro I hI hiso
    rcases hiso with ⟨ψ, hψ⟩
    have hcard : I.card = 5 := by
      have := Fintype.card_congr ψ
      simpa using this
    have hiso_symm : IsPermIso dihedral5Action {σ : Equiv.Perm I | IsDecoderPerm X I σ} :=
      ⟨ψ.symm, fun τ => by
        have h := (hψ (ψ.symm.permCongr τ)).symm
        have hcomp : ψ.permCongr (ψ.symm.permCongr τ) = τ := by
          ext x; simp [Equiv.permCongr_apply]
        rwa [hcomp] at h⟩
    exact hdec_no I hI (by omega)
      (DetAuto.isFrobeniusAction_of_isPermIso hiso_symm dihedral5_isFrobeniusAction)

/-! ### Section 9.3: Sharpness at degree three (`S_3` bifix code) -/

/-- The 5-state quotient map `φ` of the 9-word bifix decoder (`0 = 0, A₁ = 1, A₂ = 2, B₁ = 3, B₂ = 4`). -/
private def deg3Quot : List (Fin 2) → Fin 5
  | [] => 0
  | [0] => 1
  | [0, 0] => 2
  | [1, 0] => 2
  | [1] => 3
  | _ => 4

private def deg3Step5 : Fin 5 → Fin 2 → Fin 5
  | 0, 0 => 1
  | 1, 0 => 2
  | 2, 0 => 0
  | 3, 0 => 2
  | 4, 0 => 0
  | 0, 1 => 3
  | 1, 1 => 0
  | 2, 1 => 4
  | 3, 1 => 4
  | 4, 1 => 0

private def deg3Props : Finset (List (Fin 2)) :=
  {[], [0], [0, 0], [0, 0, 1], [1], [1, 0], [1, 0, 1], [1, 1]}

private theorem deg3_properPrefixes_eq :
    properPrefixesFinset degreeThreeBifixCode = deg3Props := by
  decide

private theorem deg3_quot_step :
    ∀ p ∈ deg3Props, ∀ a : Fin 2,
      deg3Quot (decoderStep degreeThreeBifixCode p a) = deg3Step5 (deg3Quot p) a := by
  decide

private theorem deg3_step_mem :
    ∀ p ∈ deg3Props, ∀ a : Fin 2,
      decoderStep degreeThreeBifixCode p a ∈ deg3Props := by
  decide

private theorem deg3_eval_mem (p : List (Fin 2)) (hp : p ∈ deg3Props) (w : List (Fin 2)) :
    decoderEval degreeThreeBifixCode p w ∈ deg3Props := by
  induction w generalizing p with
  | nil => exact hp
  | cons a w ih => exact ih _ (deg3_step_mem p hp a)

private theorem deg3_quot_eval (p : List (Fin 2)) (hp : p ∈ deg3Props) (w : List (Fin 2)) :
    deg3Quot (decoderEval degreeThreeBifixCode p w) = List.foldl deg3Step5 (deg3Quot p) w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [decoderEval_cons, List.foldl_cons, ← deg3_quot_step p hp a]
    exact ih _ (deg3_step_mem p hp a)

private theorem deg3_step5_preserves_lines :
    ∀ w : List (Fin 2),
      (({0, 1, 2} : Finset (Fin 5)) ⊆ (Finset.univ : Finset (Fin 5)).image (fun q => List.foldl deg3Step5 q w)) ∨
      (({0, 3, 4} : Finset (Fin 5)) ⊆ (Finset.univ : Finset (Fin 5)).image (fun q => List.foldl deg3Step5 q w)) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => left; decide
  | append_singleton w a ih =>
    have hstep_A0 : ({0, 1, 2} : Finset (Fin 5)).image (fun q => deg3Step5 q 0) = {0, 1, 2} := by decide
    have hstep_B0 : ({0, 3, 4} : Finset (Fin 5)).image (fun q => deg3Step5 q 0) = {0, 1, 2} := by decide
    have hstep_A1 : ({0, 1, 2} : Finset (Fin 5)).image (fun q => deg3Step5 q 1) = {0, 3, 4} := by decide
    have hstep_B1 : ({0, 3, 4} : Finset (Fin 5)).image (fun q => deg3Step5 q 1) = {0, 3, 4} := by decide
    have himg : (Finset.univ : Finset (Fin 5)).image (fun q => List.foldl deg3Step5 q (w ++ [a])) =
        ((Finset.univ : Finset (Fin 5)).image (fun q => List.foldl deg3Step5 q w)).image (fun q => deg3Step5 q a) := by
      ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨fun ⟨q, h⟩ => ⟨List.foldl deg3Step5 q w, ⟨q, rfl⟩, h⟩, fun ⟨s, ⟨q, hq⟩, h⟩ => ⟨q, hq.symm ▸ h⟩⟩
    rw [himg]
    fin_cases a
    · left
      rcases ih with hA | hB
      · rw [← hstep_A0]; exact Finset.image_subset_image hA
      · rw [← hstep_B0]; exact Finset.image_subset_image hB
    · right
      rcases ih with hA | hB
      · rw [← hstep_A1]; exact Finset.image_subset_image hA
      · rw [← hstep_B1]; exact Finset.image_subset_image hB

/-- **Section 9 (Sharpness at degree three)**: The explicit 9-word binary bifix code realizes
the Frobenius action of `S_3` on three points. -/
theorem section_9_degree_three_sharpness_thm :
    degreeThreeBifixCode.card = 9 ∧
    IsBifixCode (degreeThreeBifixCode : Set (List (Fin 2))) ∧
    IsMaximalCode (degreeThreeBifixCode : Set (List (Fin 2))) ∧
    IsMaximalPrefixCode (degreeThreeBifixCode : Set (List (Fin 2))) ∧
    IsMaximalBifixCode (degreeThreeBifixCode : Set (List (Fin 2))) ∧
    ∃ I : Finset (List (Fin 2)),
      IsMinImage degreeThreeBifixCode I ∧
      I.card = 3 ∧
      (∀ σ : Equiv.Perm I, IsDecoderPerm degreeThreeBifixCode I σ) ∧
      IsFrobeniusAction {σ : Equiv.Perm I | IsDecoderPerm degreeThreeBifixCode I σ} := by
  have hcard : degreeThreeBifixCode.card = 9 := by decide
  have hpref : IsPrefixCode (degreeThreeBifixCode : Set (List (Fin 2))) := by
    constructor
    · intro w hw
      have hw' : w ∈ degreeThreeBifixCode := Finset.mem_coe.mp hw
      revert w hw'; decide
    · intro u hu v hv hpre
      have hu' : u ∈ degreeThreeBifixCode := Finset.mem_coe.mp hu
      have hv' : v ∈ degreeThreeBifixCode := Finset.mem_coe.mp hv
      revert u hu' v hv' hpre; decide
  have hsuf : IsSuffixCode (degreeThreeBifixCode : Set (List (Fin 2))) := by
    constructor
    · intro w hw
      have hw' : w ∈ degreeThreeBifixCode := Finset.mem_coe.mp hw
      revert w hw'; decide
    · intro u hu v hv hsu
      have hu' : u ∈ degreeThreeBifixCode := Finset.mem_coe.mp hu
      have hv' : v ∈ degreeThreeBifixCode := Finset.mem_coe.mp hv
      revert u hu' v hv' hsu; decide
  have hbifix : IsBifixCode (degreeThreeBifixCode : Set (List (Fin 2))) := ⟨hpref, hsuf⟩
  have hcode : IsCode (degreeThreeBifixCode : Set (List (Fin 2))) := hpref.isCode
  have hkraft_eq : (∑ x ∈ degreeThreeBifixCode, ((Fintype.card (Fin 2) : ℚ)⁻¹) ^ x.length) = 1 := by
    rw [Fintype.card_fin]
    norm_num [degreeThreeBifixCode]
  have hmaxCode : IsMaximalCode (degreeThreeBifixCode : Set (List (Fin 2))) :=
    (section_6_kraft_mcmillan_maximality_thm degreeThreeBifixCode hcode).2 hkraft_eq
  have hmaxPref : IsMaximalPrefixCode (degreeThreeBifixCode : Set (List (Fin 2))) :=
    ⟨hpref, fun Y hY hsub => hmaxCode.2 Y hY.isCode hsub⟩
  have hmaxBifix : IsMaximalBifixCode (degreeThreeBifixCode : Set (List (Fin 2))) :=
    ⟨hbifix, fun Y hY hsub => hmaxCode.2 Y hY.1.isCode hsub⟩
  let I : Finset (List (Fin 2)) := {[], [0], [0, 0]}
  have hI_card : I.card = 3 := by decide
  have hI_img : decoderImage degreeThreeBifixCode [0, 0] = I := by decide
  have hI_min : IsMinImage degreeThreeBifixCode I := by
    refine ⟨⟨[0, 0], hI_img⟩, fun w => ?_⟩
    rw [hI_card]
    -- Show (decoderImage degreeThreeBifixCode w).image deg3Quot = Finset.univ.image (foldl deg3Step5 · w)!
    have hsurj : deg3Props.image deg3Quot = Finset.univ := by decide
    have hq_img : (decoderImage degreeThreeBifixCode w).image deg3Quot =
        (Finset.univ : Finset (Fin 5)).image (fun q => List.foldl deg3Step5 q w) := by
      ext r
      simp only [decoderImage, deg3_properPrefixes_eq, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨deg3Quot p, (deg3_quot_eval p hp w).symm⟩
      · rintro ⟨q, rfl⟩
        have hq : q ∈ deg3Props.image deg3Quot := hsurj ▸ Finset.mem_univ q
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact ⟨decoderEval degreeThreeBifixCode p w, ⟨p, hp, rfl⟩, deg3_quot_eval p hp w⟩
    have hcard_ge3 : 3 ≤ ((Finset.univ : Finset (Fin 5)).image (fun q => List.foldl deg3Step5 q w)).card := by
      rcases deg3_step5_preserves_lines w with hA | hB
      · exact le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 5)).card) (Finset.card_le_card hA)
      · exact le_trans (by decide : 3 ≤ ({0, 3, 4} : Finset (Fin 5)).card) (Finset.card_le_card hB)
    calc 3 ≤ ((Finset.univ : Finset (Fin 5)).image (fun q => List.foldl deg3Step5 q w)).card := hcard_ge3
      _ = ((decoderImage degreeThreeBifixCode w).image deg3Quot).card := by rw [hq_img]
      _ ≤ (decoderImage degreeThreeBifixCode w).card := Finset.card_image_le
  -- All 6 permutations of I are realized by the 6 explicit words in {[],[0],[0,0],[1,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0,0]}!
  have hall_perm : ∀ σ : Equiv.Perm I, IsDecoderPerm degreeThreeBifixCode I σ := by
    let genWords : List (List (Fin 2)) :=
      [[], [0], [0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]]
    have hcov : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, a ≠ b → a ≠ c → b ≠ c →
        ∃ w ∈ genWords,
          decoderEval degreeThreeBifixCode [] w = a ∧
          decoderEval degreeThreeBifixCode [0] w = b ∧
          decoderEval degreeThreeBifixCode [0, 0] w = c := by
      decide
    intro σ
    let p0 : I := ⟨[], by decide⟩
    let p1 : I := ⟨[0], by decide⟩
    let p2 : I := ⟨[0, 0], by decide⟩
    have h01 : (σ p0).1 ≠ (σ p1).1 := fun h => (by decide : p0 ≠ p1) (σ.injective (Subtype.ext h))
    have h02 : (σ p0).1 ≠ (σ p2).1 := fun h => (by decide : p0 ≠ p2) (σ.injective (Subtype.ext h))
    have h12 : (σ p1).1 ≠ (σ p2).1 := fun h => (by decide : p1 ≠ p2) (σ.injective (Subtype.ext h))
    rcases hcov (σ p0).1 (σ p0).2 (σ p1).1 (σ p1).2 (σ p2).1 (σ p2).2 h01 h02 h12 with
      ⟨w, _, hw0, hw1, hw2⟩
    refine ⟨w, fun p => ?_⟩
    rcases p with ⟨p, hp⟩
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hw0
    · exact hw1
    · exact hw2
  have hfrob_I : IsFrobeniusAction {σ : Equiv.Perm I | IsDecoderPerm degreeThreeBifixCode I σ} := by
    have hfull : {σ : Equiv.Perm I | IsDecoderPerm degreeThreeBifixCode I σ} = Set.univ := by
      ext σ; simp [hall_perm σ]
    rw [hfull]
    -- Full symmetric group S_3 on 3 points is Frobenius!
    refine ⟨?_, ?_, ?_⟩
    · intro x y; exact ⟨Equiv.swap x y, trivial, Equiv.swap_apply_left x y⟩
    · let p0 : I := ⟨[], by decide⟩
      let p1 : I := ⟨[0], by decide⟩
      let p2 : I := ⟨[0, 0], by decide⟩
      refine ⟨p0, Equiv.swap p1 p2, trivial, ?_, ?_⟩
      · intro h1
        have h := congrArg (fun g : Equiv.Perm I => g p1) h1
        have hne : p2 ≠ p1 := by decide
        exact hne (by simpa [Equiv.swap_apply_left] using h)
      · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    · intro σ _ hne x y hx hy
      by_contra hxy
      apply hne
      apply Equiv.ext
      intro z
      by_cases hzx : z = x
      · subst hzx; exact hx
      · by_cases hzy : z = y
        · subst hzy; exact hy
        · -- Since |I| = 3 and x, y, z are all 3 distinct elements, σ(z) ∉ {x, y} forces σ(z) = z!
          have hσz_ne_x : σ z ≠ x := fun h => hzx (σ.injective (h.trans hx.symm))
          have hσz_ne_y : σ z ≠ y := fun h => hzy (σ.injective (h.trans hy.symm))
          have h3 : ∀ a b c d : I, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide
          exact h3 x y (σ z) z hxy hσz_ne_x hσz_ne_y hzx hzy
  exact ⟨hcard, hbifix, hmaxCode, hmaxPref, hmaxBifix, I, hI_min, hI_card, hall_perm, hfrob_I⟩

end GroupsOfCodesQuestion5
