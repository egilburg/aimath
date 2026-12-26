module

public import GroupsOfCodesQuestion5.ReducedDecoder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Letter Cycles, Affine Actions, Intersection Property, and Alignment

Formalizes Section 7 (opening & Section 7.1) of the report:
- Canonical cyclic coordinates `letterPt a x = 0 a^x` and projections `coord a q = h_A(q)`
  in `ZMod d` for every letter `a` in a minimal Frobenius `DetAuto` of degree `d ≥ 4`.
- Every word induces an affine map `x ↦ m x + r` (`m ∈ (ZMod d)ˣ`) between letter cycles,
  with `m - 1` a unit whenever `m ≠ 1`.
- Degree `d` is odd and `d ≥ 5`.
- Two distinct lines share at most one point.
- Alignment (eq. (1)): `h_A(L_x) = x` and off-zero paths `L_y → A_x` exist for `0 < y < x`.
-/

namespace GroupsOfCodesQuestion5

namespace DetAuto

/-- A minimal Frobenius `DetAuto` context with degree `d ≥ 4`. -/
structure MinFrobCtx where
  D : DetAuto
  d : ℕ
  hd : 4 ≤ d
  hmin : D.IsMinimalFrob d

namespace MinFrobCtx

instance (C : MinFrobCtx) : NeZero C.d := ⟨by have := C.hd; omega⟩

theorem val_one_eq (C : MinFrobCtx) : (1 : ZMod C.d).val = 1 := by
  have h : (1 : ZMod C.d) = ((1 : ℕ) : ZMod C.d) := by simp
  rw [h, ZMod.val_natCast_of_lt (by have := C.hd; omega)]

theorem unit_ne_zero (C : MinFrobCtx) (u : (ZMod C.d)ˣ) : (u : ZMod C.d) ≠ 0 := by
  intro h0
  have h1 : (1 : ZMod C.d) = 0 := by
    calc (1 : ZMod C.d) = (u : ZMod C.d) * ((u⁻¹ : (ZMod C.d)ˣ) : ZMod C.d) := by simp
      _ = 0 * ((u⁻¹ : (ZMod C.d)ˣ) : ZMod C.d) := by rw [h0]
      _ = 0 := zero_mul _
  have hv := congrArg ZMod.val h1
  rw [C.val_one_eq, ZMod.val_zero] at hv
  omega

/-- Point `A_x = 0 a^x` on the cycle of letter `a`. -/
def letterPt (C : MinFrobCtx) (a : C.D.Alph) (x : ZMod C.d) : C.D.Q :=
  C.D.eval C.D.root (List.replicate x.val a)

/-- The `d`-element cycle `C_a` of letter `a`. -/
def letterCycle (C : MinFrobCtx) (a : C.D.Alph) : Finset C.D.Q :=
  Finset.univ.image (C.letterPt a)

theorem letter_cycle_spec (C : MinFrobCtx) (a : C.D.Alph) :
    C.D.eval C.D.root (List.replicate C.d a) = C.D.root ∧
    (∀ i j, i < C.d → j < C.d →
      C.D.eval C.D.root (List.replicate i a) = C.D.eval C.D.root (List.replicate j a) → i = j) ∧
    (∀ q : C.D.Q, ∃ t < C.d, C.D.eval q (List.replicate (Fintype.card C.D.Q) a) =
      C.D.eval C.D.root (List.replicate t a)) := by
  rcases letter_cycle_len_eq_d C.hmin C.hd a with ⟨k, rfl, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

theorem letterPt_zero (C : MinFrobCtx) (a : C.D.Alph) : C.letterPt a 0 = C.D.root := by
  simp [letterPt]

theorem letterPt_inj (C : MinFrobCtx) (a : C.D.Alph) : Function.Injective (C.letterPt a) := by
  intro x y h
  exact ZMod.val_injective C.d ((C.letter_cycle_spec a).2.1 x.val y.val x.val_lt y.val_lt h)

theorem letterPt_eq_root_iff (C : MinFrobCtx) (a : C.D.Alph) (x : ZMod C.d) :
    C.letterPt a x = C.D.root ↔ x = 0 := by
  rw [← C.letterPt_zero a]
  exact (C.letterPt_inj a).eq_iff

theorem eval_root_rep_mod (C : MinFrobCtx) (a : C.D.Alph) (n : ℕ) :
    C.D.eval C.D.root (List.replicate n a) = C.letterPt a (n : ZMod C.d) := by
  have hd_pos : 0 < C.d := by have := C.hd; omega
  have hret := (C.letter_cycle_spec a).1
  have hmul : ∀ q : ℕ, C.D.eval C.D.root (List.replicate (q * C.d) a) = C.D.root := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, List.replicate_add, eval_append, ih, hret]
  have hdiv : n = (n / C.d) * C.d + n % C.d := by
    have := Nat.div_add_mod n C.d; rw [Nat.mul_comm] at this; exact this.symm
  conv_lhs => rw [hdiv, List.replicate_add, eval_append, hmul (n / C.d)]
  simp [letterPt, ZMod.val_natCast]

theorem letterPt_step (C : MinFrobCtx) (a : C.D.Alph) (x : ZMod C.d) :
    C.D.step (C.letterPt a x) a = C.letterPt a (x + 1) := by
  change C.D.eval (C.D.eval C.D.root (List.replicate x.val a)) (List.replicate 1 a) = C.letterPt a (x + 1)
  rw [← eval_append, ← List.replicate_add, C.eval_root_rep_mod]
  simp

theorem letterPt_rep (C : MinFrobCtx) (a : C.D.Alph) (x : ZMod C.d) (n : ℕ) :
    C.D.eval (C.letterPt a x) (List.replicate n a) = C.letterPt a (x + (n : ZMod C.d)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, eval_cons, C.letterPt_step, ih]
    push_cast; ring_nf

theorem letterCycle_card (C : MinFrobCtx) (a : C.D.Alph) : (C.letterCycle a).card = C.d := by
  rw [letterCycle, Finset.card_image_of_injective _ (C.letterPt_inj a), Finset.card_univ, ZMod.card]

theorem letterCycle_isLine (C : MinFrobCtx) (a : C.D.Alph) : C.D.IsLine (C.letterCycle a) := by
  rcases C.hmin.1.2 with ⟨I₀, hI₀, _⟩
  let J := I₀.image (fun q => C.D.eval q (List.replicate (Fintype.card C.D.Q) a))
  have hJ_line : C.D.IsLine J := hI₀.image_isLine _
  have hJ_sub : J ⊆ C.letterCycle a := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    rcases (C.letter_cycle_spec a).2.2 p with ⟨t, ht, hpt⟩
    rw [hpt]
    exact Finset.mem_image.mpr ⟨(t : ZMod C.d), Finset.mem_univ _,
      by simp [letterPt, ZMod.val_natCast_of_lt ht]⟩
  have hJ_eq : J = C.letterCycle a :=
    Finset.eq_of_subset_of_card_le hJ_sub (by rw [C.letterCycle_card, hJ_line.2, C.hmin.1.1])
  rwa [← hJ_eq]

/-- High power `a^{d * |Q|}` projecting the entire state space onto `letterCycle a`,
fixing `letterCycle a` pointwise. -/
def projWord (C : MinFrobCtx) (a : C.D.Alph) : List C.D.Alph :=
  List.replicate (C.d * Fintype.card C.D.Q) a

theorem eval_projWord_mem (C : MinFrobCtx) (a : C.D.Alph) (q : C.D.Q) :
    C.D.eval q (C.projWord a) ∈ C.letterCycle a := by
  have hd_pos : 1 ≤ C.d := by have := C.hd; omega
  have hsplit : C.d * Fintype.card C.D.Q = Fintype.card C.D.Q + (C.d - 1) * Fintype.card C.D.Q := by
    have : C.d = 1 + (C.d - 1) := by omega
    conv_lhs => rw [this, Nat.add_mul, one_mul]
  rw [projWord, hsplit, List.replicate_add, eval_append]
  rcases (C.letter_cycle_spec a).2.2 q with ⟨t, ht, hqt⟩
  rw [hqt]
  have ht_pt : C.D.eval C.D.root (List.replicate t a) = C.letterPt a (t : ZMod C.d) := by
    simp [letterPt, ZMod.val_natCast_of_lt ht]
  rw [ht_pt, C.letterPt_rep]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem eval_projWord_letterPt (C : MinFrobCtx) (a : C.D.Alph) (x : ZMod C.d) :
    C.D.eval (C.letterPt a x) (C.projWord a) = C.letterPt a x := by
  rw [projWord, C.letterPt_rep]
  simp

theorem img_projWord (C : MinFrobCtx) (a : C.D.Alph) : C.D.img (C.projWord a) = C.letterCycle a := by
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    exact C.eval_projWord_mem a p
  · rw [C.letterCycle_card, ← C.hmin.1.1]; exact C.D.minRank_le _

/-- The coordinate `h_A(q) ∈ ZMod d` after applying `a^{d * |Q|}`. -/
noncomputable def coord (C : MinFrobCtx) (a : C.D.Alph) (q : C.D.Q) : ZMod C.d :=
  (Finset.mem_image.mp (C.eval_projWord_mem a q)).choose

theorem letterPt_coord (C : MinFrobCtx) (a : C.D.Alph) (q : C.D.Q) :
    C.letterPt a (C.coord a q) = C.D.eval q (C.projWord a) :=
  (Finset.mem_image.mp (C.eval_projWord_mem a q)).choose_spec.2

theorem coord_eq_iff (C : MinFrobCtx) (a : C.D.Alph) (q : C.D.Q) (x : ZMod C.d) :
    C.coord a q = x ↔ C.D.eval q (C.projWord a) = C.letterPt a x := by
  rw [← C.letterPt_coord a q, (C.letterPt_inj a).eq_iff, eq_comm]

theorem coord_letterPt (C : MinFrobCtx) (a : C.D.Alph) (x : ZMod C.d) :
    C.coord a (C.letterPt a x) = x :=
  (C.coord_eq_iff a _ x).mpr (C.eval_projWord_letterPt a x)

theorem coord_root (C : MinFrobCtx) (a : C.D.Alph) : C.coord a C.D.root = 0 := by
  rw [← C.letterPt_zero a, C.coord_letterPt]

theorem coord_step (C : MinFrobCtx) (a : C.D.Alph) (q : C.D.Q) :
    C.coord a (C.D.step q a) = C.coord a q + 1 := by
  rw [C.coord_eq_iff]
  change C.D.eval (C.D.eval q [a]) (C.projWord a) = _
  rw [← eval_append]
  have hcomm : [a] ++ C.projWord a = C.projWord a ++ [a] := by
    change List.replicate 1 a ++ List.replicate (C.d * Fintype.card C.D.Q) a =
      List.replicate (C.d * Fintype.card C.D.Q) a ++ List.replicate 1 a
    rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm]
  rw [hcomm, eval_append, ← C.letterPt_coord a q]
  exact C.letterPt_step a (C.coord a q)

theorem coord_rep (C : MinFrobCtx) (a : C.D.Alph) (q : C.D.Q) (n : ℕ) :
    C.coord a (C.D.eval q (List.replicate n a)) = C.coord a q + (n : ZMod C.d) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, eval_cons, ih, C.coord_step]
    push_cast; ring

theorem coord_projWord (C : MinFrobCtx) (a : C.D.Alph) (q : C.D.Q) :
    C.coord a (C.D.eval q (C.projWord a)) = C.coord a q := by
  rw [← C.letterPt_coord a q, C.coord_letterPt]

/-! ### Frobenius kernel on `letterCycle a` and affine word bijections -/

/-- Canonical equivalence `ZMod d ≃ letterCycle a`. -/
noncomputable def cycleEquiv (C : MinFrobCtx) (a : C.D.Alph) : ZMod C.d ≃ C.letterCycle a :=
  Equiv.ofBijective
    (fun x => ⟨C.letterPt a x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => C.letterPt_inj a (congrArg Subtype.val h),
       by rw [ZMod.card, Fintype.card_coe, C.letterCycle_card]⟩)

/-- Translation `x ↦ x + t` on `ZMod d` as a permutation of `letterCycle a`. -/
noncomputable def cycleShift (C : MinFrobCtx) (a : C.D.Alph) (t : ZMod C.d) : Equiv.Perm (C.letterCycle a) :=
  (C.cycleEquiv a).permCongr (Equiv.addRight t)

theorem cycleShift_mem_group (C : MinFrobCtx) (a : C.D.Alph) (t : ZMod C.d) :
    C.D.IsGroupPerm (C.letterCycle a) (C.cycleShift a t) := by
  refine ⟨List.replicate t.val a, fun p => ?_⟩
  let x := (C.cycleEquiv a).symm p
  have hp : p.1 = C.letterPt a x := (congrArg Subtype.val ((C.cycleEquiv a).apply_symm_apply p)).symm
  rw [hp, C.letterPt_rep, ZMod.natCast_zmod_val]
  have hact : C.cycleShift a t p = C.cycleEquiv a (x + t) := by
    simp [cycleShift, Equiv.permCongr_apply, x]
  rw [hact]; rfl

/-- On `letterCycle a`, the fixed-point-free elements of `G(D, letterCycle a)` are precisely
the nonzero translations `cycleShift a t` (`t ≠ 0`). -/
theorem fpf_eq_cycleShift (C : MinFrobCtx) (a : C.D.Alph) (σ : Equiv.Perm (C.letterCycle a))
    (hσ : C.D.IsGroupPerm (C.letterCycle a) σ) (hfpf : ∀ p, σ p ≠ p) :
    ∃ t : ZMod C.d, t ≠ 0 ∧ σ = C.cycleShift a t := by
  classical
  let G := C.D.lineSubgroup (C.letterCycle a)
  let _ : Fintype G := Fintype.ofFinite G
  let FPF := Finset.univ.filter (fun g : G => ∀ p : C.letterCycle a, g.1 p ≠ p)
  have hFPF_card : FPF.card = C.d - 1 := by
    have := frobenius_fpf_card G (C.hmin.1.all_lines (C.letterCycle_isLine a))
    simpa [FPF, Fintype.card_coe, C.letterCycle_card] using this
  let mkShift : ZMod C.d → G := fun t => ⟨C.cycleShift a t, C.cycleShift_mem_group a t⟩
  have hmk_inj : Function.Injective mkShift := by
    intro t₁ t₂ h
    have h0 := congrArg (fun g : G => g.1 (C.cycleEquiv a 0)) h
    have h1 : (mkShift t₁).1 (C.cycleEquiv a 0) = C.cycleEquiv a t₁ := by
      simp [mkShift, cycleShift, Equiv.permCongr_apply]
    have h2 : (mkShift t₂).1 (C.cycleEquiv a 0) = C.cycleEquiv a t₂ := by
      simp [mkShift, cycleShift, Equiv.permCongr_apply]
    rw [h1, h2] at h0
    exact (C.cycleEquiv a).injective h0
  have hsub : (Finset.univ.erase (0 : ZMod C.d)).image mkShift ⊆ FPF := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨t, ht, rfl⟩
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩
    let x := (C.cycleEquiv a).symm p
    have hpx : p = C.cycleEquiv a x := ((C.cycleEquiv a).apply_symm_apply p).symm
    rw [hpx] at hp
    have hact : C.cycleShift a t (C.cycleEquiv a x) = C.cycleEquiv a (x + t) := by
      simp [cycleShift, Equiv.permCongr_apply]
    change C.cycleShift a t (C.cycleEquiv a x) = C.cycleEquiv a x at hp
    rw [hact] at hp
    have hx := (C.cycleEquiv a).injective hp
    exact ht0 (by simpa using hx)
  have heq : (Finset.univ.erase (0 : ZMod C.d)).image mkShift = FPF := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, hFPF_card]
  have hmem : (⟨σ, hσ⟩ : G) ∈ FPF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfpf⟩
  rw [← heq] at hmem
  rcases Finset.mem_image.mp hmem with ⟨t, ht, hEq⟩
  exact ⟨t, (Finset.mem_erase.mp ht).1, (congrArg Subtype.val hEq).symm⟩

/-- Every word `w` acts affinely `x ↦ m * x + r` (`m ∈ (ZMod d)ˣ`) in `coord b` on `letterCycle a`. -/
theorem word_coord_affine_general (C : MinFrobCtx) (a b : C.D.Alph) (w : List C.D.Alph) :
    ∃ (m : (ZMod C.d)ˣ) (r : ZMod C.d),
      ∀ x : ZMod C.d, C.coord b (C.D.eval (C.letterPt a x) w) = (m : ZMod C.d) * x + r := by
  let w' := w ++ C.projWord b
  have himg : (C.letterCycle a).image (fun q => C.D.eval q w') = C.letterCycle b := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      rw [eval_append]
      exact C.eval_projWord_mem b _
    · rw [((C.letterCycle_isLine a).image_isLine w').2, (C.letterCycle_isLine b).2]
  rcases (C.letterCycle_isLine a).word_bijection (C.letterCycle_isLine b) himg with
    ⟨ψ, _, hψ_act, _, hψ_iso⟩
  let rotA := C.cycleShift a 1
  let τ := ψ.permCongr rotA
  have hτ_mem : C.D.IsGroupPerm (C.letterCycle b) τ :=
    (hψ_iso rotA).mp (C.cycleShift_mem_group a 1)
  have hτ_fpf : ∀ p : C.letterCycle b, τ p ≠ p := by
    intro p hp
    have hfix : rotA (ψ.symm p) = ψ.symm p := by
      apply ψ.injective; simpa [τ, Equiv.permCongr_apply] using hp
    let x := (C.cycleEquiv a).symm (ψ.symm p)
    have hpx : ψ.symm p = C.cycleEquiv a x := ((C.cycleEquiv a).apply_symm_apply _).symm
    rw [hpx] at hfix
    have h1 : rotA (C.cycleEquiv a x) = C.cycleEquiv a (x + 1) := by
      simp [rotA, cycleShift, Equiv.permCongr_apply]
    rw [h1] at hfix
    have h2 : x + 1 = x := (C.cycleEquiv a).injective hfix
    have h10 : (1 : ZMod C.d) = 0 := by have := sub_eq_zero.mpr h2; simpa using this
    have hv := congrArg ZMod.val h10
    rw [C.val_one_eq, ZMod.val_zero] at hv
    omega
  rcases C.fpf_eq_cycleShift b τ hτ_mem hτ_fpf with ⟨m, _, hτ_eq⟩
  let f : ZMod C.d → ZMod C.d := fun x => C.coord b (C.D.eval (C.letterPt a x) w)
  have hf_eq_ψ : ∀ x : ZMod C.d, ψ (C.cycleEquiv a x) = C.cycleEquiv b (f x) := by
    intro x
    apply Subtype.ext
    change (ψ (C.cycleEquiv a x)).1 = C.letterPt b (C.coord b (C.D.eval (C.letterPt a x) w))
    rw [C.letterPt_coord, ← eval_append]
    exact (hψ_act (C.cycleEquiv a x)).symm
  have hf_step : ∀ x : ZMod C.d, f (x + 1) = f x + m := by
    intro x
    have h1 : τ (ψ (C.cycleEquiv a x)) = ψ (C.cycleEquiv a (x + 1)) := by
      simp [τ, Equiv.permCongr_apply, rotA, cycleShift]
    rw [hf_eq_ψ x, hf_eq_ψ (x + 1), hτ_eq] at h1
    have h2 : C.cycleShift b m (C.cycleEquiv b (f x)) = C.cycleEquiv b (f x + m) := by
      simp [cycleShift, Equiv.permCongr_apply]
    rw [h2] at h1
    exact (C.cycleEquiv b).injective h1.symm
  have hf_nat : ∀ n : ℕ, f (n : ZMod C.d) = m * (n : ZMod C.d) + f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [hf_step, ih]; ring
  have hf_all : ∀ x : ZMod C.d, f x = m * x + f 0 := by
    intro x; have := hf_nat x.val; simpa [ZMod.natCast_zmod_val] using this
  have hf_bi : Function.Bijective f := by
    have hcomp : f = (C.cycleEquiv b).symm ∘ ψ ∘ C.cycleEquiv a := by
      funext x; simp only [Function.comp_apply, hf_eq_ψ, Equiv.symm_apply_apply]
    rw [hcomp]
    exact (C.cycleEquiv b).symm.bijective.comp (ψ.bijective.comp (C.cycleEquiv a).bijective)
  have hm_unit : IsUnit m := by
    rcases hf_bi.2 (f 0 + 1) with ⟨x, hx⟩
    rw [hf_all x] at hx
    exact isUnit_iff_exists_inv.mpr ⟨x, by have := congrArg (· - f 0) hx; simpa using this⟩
  exact ⟨hm_unit.unit, f 0, fun x => by simpa using hf_all x⟩

/-- For a group element on a single letter cycle `letterCycle a`, its slope `m ≠ 1` has `m - 1` a unit. -/
theorem same_cycle_slope_sub_one_unit (C : MinFrobCtx) (a : C.D.Alph) (w : List C.D.Alph)
    (m : (ZMod C.d)ˣ) (r : ZMod C.d)
    (hact : ∀ x : ZMod C.d, C.coord a (C.D.eval (C.letterPt a x) w) = (m : ZMod C.d) * x + r)
    (hm_ne1 : (m : ZMod C.d) ≠ 1) : IsUnit ((m : ZMod C.d) - 1) := by
  -- Word w ++ projWord a ++ a^{(-r).val} acts on letterCycle a as x ↦ m * x!
  let w0 := w ++ C.projWord a ++ List.replicate (-r).val a
  have hact0 : ∀ x : ZMod C.d, C.D.eval (C.letterPt a x) w0 = C.letterPt a ((m : ZMod C.d) * x) := by
    intro x
    simp only [w0, eval_append]
    rw [← C.letterPt_coord a (C.D.eval (C.letterPt a x) w), hact x, C.letterPt_rep,
        ZMod.natCast_zmod_val]
    congr 1; ring
  let mulPerm : Equiv.Perm (ZMod C.d) :=
    { toFun := fun x => (m : ZMod C.d) * x
      invFun := fun x => ((m⁻¹ : (ZMod C.d)ˣ) : ZMod C.d) * x
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc] }
  let σ : Equiv.Perm (C.letterCycle a) := (C.cycleEquiv a).permCongr mulPerm
  have hσ_mem : C.D.IsGroupPerm (C.letterCycle a) σ := by
    refine ⟨w0, fun p => ?_⟩
    let x := (C.cycleEquiv a).symm p
    have hp : p = C.cycleEquiv a x := ((C.cycleEquiv a).apply_symm_apply p).symm
    rw [hp]
    change C.D.eval (C.letterPt a x) w0 = _
    rw [hact0 x]
    simp [σ, Equiv.permCongr_apply, mulPerm, cycleEquiv]
  have hσ_ne1 : σ ≠ 1 := by
    intro h1
    have h := congrArg (fun g : Equiv.Perm (C.letterCycle a) => g (C.cycleEquiv a 1)) h1
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply, mulPerm,
      Equiv.coe_fn_mk, mul_one] at h
    exact hm_ne1 ((C.cycleEquiv a).injective h)
  have hσ_fix0 : σ (C.cycleEquiv a 0) = C.cycleEquiv a 0 := by
    simp [σ, Equiv.permCongr_apply, mulPerm]
  have hfrob := C.hmin.1.all_lines (C.letterCycle_isLine a)
  -- No nonzero x satisfies (m - 1) * x = 0!
  have hker : ∀ x : ZMod C.d, ((m : ZMod C.d) - 1) * x = 0 → x = 0 := by
    intro x hx
    have hmx : (m : ZMod C.d) * x = x := by
      have : (m : ZMod C.d) * x - x = 0 := by simpa [sub_mul] using hx
      exact sub_eq_zero.mp this
    have hσ_fixx : σ (C.cycleEquiv a x) = C.cycleEquiv a x := by
      simp [σ, Equiv.permCongr_apply, mulPerm, hmx]
    have hEq := hfrob.2.2 σ hσ_mem hσ_ne1 (C.cycleEquiv a x) (C.cycleEquiv a 0) hσ_fixx hσ_fix0
    exact (C.cycleEquiv a).injective hEq
  -- An injective linear map x ↦ (m - 1) * x on finite ZMod d is surjective, so (m - 1) is a unit!
  have hinj : Function.Injective (fun x : ZMod C.d => ((m : ZMod C.d) - 1) * x) := by
    intro x y hxy
    dsimp only at hxy
    have h0 : ((m : ZMod C.d) - 1) * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x - y) h0)
  have hsurj : Function.Surjective (fun x : ZMod C.d => ((m : ZMod C.d) - 1) * x) :=
    Finite.injective_iff_surjective.mp hinj
  rcases hsurj 1 with ⟨inv, hinv⟩
  exact isUnit_iff_exists_inv.mpr ⟨inv, hinv⟩

/-- Existence of a nonidentity stabilizer on `letterCycle a` forces `d` to be odd and `d ≥ 5`. -/
theorem odd_and_five_le (C : MinFrobCtx) : Odd C.d ∧ 5 ≤ C.d := by
  obtain ⟨a⟩ := C.D.instNonemptyAlph
  have hfrob := C.hmin.1.all_lines (C.letterCycle_isLine a)
  rcases hfrob.2.1 with ⟨p, σ, ⟨w, hw⟩, hσ_ne1, hσ_fix⟩
  rcases C.word_coord_affine_general a a w with ⟨m, r, hact⟩
  have hσ_coord : ∀ x : ZMod C.d, (σ (C.cycleEquiv a x)).1 = C.letterPt a ((m : ZMod C.d) * x + r) := by
    intro x
    have h1 := hw (C.cycleEquiv a x)
    have h2 : C.D.eval (C.letterPt a x) w = (σ (C.cycleEquiv a x)).1 := h1
    have h3 : C.coord a (C.D.eval (C.letterPt a x) w) = (m : ZMod C.d) * x + r := hact x
    rw [h2] at h3
    have h4 := C.letterPt_coord a (σ (C.cycleEquiv a x)).1
    rw [h3] at h4
    -- Since σ (cycleEquiv a x) ∈ letterCycle a, projWord a fixes it!
    have hmem : (σ (C.cycleEquiv a x)).1 ∈ C.letterCycle a := (σ (C.cycleEquiv a x)).2
    rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
    rw [← hy, C.eval_projWord_letterPt] at h4
    rw [← hy, h4]
  have hm_ne1 : (m : ZMod C.d) ≠ 1 := by
    intro hm1
    -- If m = 1, σ is a translation x ↦ x + r fixing p, so r = 0, so σ = 1!
    let xp := (C.cycleEquiv a).symm p
    have hxp : C.cycleEquiv a xp = p := (C.cycleEquiv a).apply_symm_apply p
    have hfix_val := hσ_coord xp
    rw [hxp, hσ_fix, ← hxp, hm1, one_mul] at hfix_val
    have hrx : xp = xp + r := C.letterPt_inj a hfix_val
    have hr0 : r = 0 := by have := sub_eq_zero.mpr hrx.symm; simpa using this
    apply hσ_ne1
    apply Equiv.ext
    intro q
    let xq := (C.cycleEquiv a).symm q
    have hxq : C.cycleEquiv a xq = q := (C.cycleEquiv a).apply_symm_apply q
    rw [← hxq]
    apply Subtype.ext
    rw [hσ_coord xq, hm1, hr0, one_mul, add_zero]
    rfl
  have hm1_unit : IsUnit ((m : ZMod C.d) - 1) :=
    C.same_cycle_slope_sub_one_unit a w m r hact hm_ne1
  have hm_unit : IsUnit (m : ZMod C.d) := m.isUnit
  have hodd : Odd C.d := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ C.d := by omega
    -- Reduction mod 2: ZMod.castHom h2dvd (ZMod 2) maps both m and m - 1 to units of ZMod 2!
    let φ := ZMod.castHom h2dvd (ZMod 2)
    have h1 : IsUnit (φ m) := hm_unit.map φ
    have h2 : IsUnit (φ ((m : ZMod C.d) - 1)) := hm1_unit.map φ
    rw [map_sub, map_one] at h2
    -- In ZMod 2, the ONLY unit is 1, so φ m = 1 and φ m - 1 = 1, impossible!
    have h1_eq : φ m = 1 := by
      have hlt : (φ m).val < 2 := (φ m).val_lt
      match hv : (φ m).val with
      | 0 =>
        have h0 : φ m = 0 := ZMod.val_injective 2 hv
        rw [h0] at h1; exact (not_isUnit_zero h1).elim
      | 1 =>
        exact ZMod.val_injective 2 (by rw [hv]; rfl)
      | _ + 2 => omega
    rw [h1_eq, sub_self] at h2
    exact not_isUnit_zero h2
  have hd := C.hd
  have h5 : 5 ≤ C.d := by
    rcases hodd with ⟨k, hk⟩; omega
  exact ⟨hodd, h5⟩

/-! ### Intersection property (`|I ∩ J| ≤ 1` for distinct lines `I ≠ J`) -/

theorem lines_inter_le_one (C : MinFrobCtx) {I J : Finset C.D.Q}
    (hI : C.D.IsLine I) (hJ : C.D.IsLine J) {p q : C.D.Q}
    (hpI : p ∈ I) (hpJ : p ∈ J) (hqI : q ∈ I) (hqJ : q ∈ J) (hne : p ≠ q) :
    I = J := by
  have hsep : C.D.IsSeparated := C.hmin.separated
  -- For EVERY min-rank word w, build bijection π_w : I ≃ J with ∀ x : I, eval x w = eval (π_w x) w!
  have hpair : ∀ (w : List C.D.Alph), C.D.IsMinWord w →
      ∃ π : I ≃ J, ∀ x : I, C.D.eval x.1 w = C.D.eval (π x).1 w := by
    intro w hw
    have hKw : C.D.IsLine (C.D.img w) := ⟨⟨w, rfl⟩, hw⟩
    have himgI : I.image (fun x => C.D.eval x w) = C.D.img w := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      · rw [(hI.image_isLine w).2, hw]
    have himgJ : J.image (fun y => C.D.eval y w) = C.D.img w := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      · rw [(hJ.image_isLine w).2, hw]
    rcases hI.word_bijection hKw himgI with ⟨ψI, _, hψI, _, _⟩
    rcases hJ.word_bijection hKw himgJ with ⟨ψJ, _, hψJ, _, _⟩
    refine ⟨ψI.trans ψJ.symm, fun x => ?_⟩
    change C.D.eval x.1 w = C.D.eval (ψJ.symm (ψI x)).1 w
    rw [hψI x, hψJ (ψJ.symm (ψI x)), Equiv.apply_symm_apply]
  -- Notice π_w is ALWAYS induced by a word `w ++ wJInv`!
  have hpair_word : ∀ (w : List C.D.Alph), C.D.IsMinWord w →
      ∃ (π : I ≃ J) (u : List C.D.Alph),
        (∀ x : I, C.D.eval x.1 w = C.D.eval (π x).1 w) ∧
        (∀ x : I, C.D.eval x.1 u = (π x).1) ∧
        (∀ y : J, C.D.eval y.1 u = y.1) := by
    intro w hw
    have hKw : C.D.IsLine (C.D.img w) := ⟨⟨w, rfl⟩, hw⟩
    have himgI : I.image (fun x => C.D.eval x w) = C.D.img w := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr; rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      · rw [(hI.image_isLine w).2, hw]
    have himgJ : J.image (fun y => C.D.eval y w) = C.D.img w := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr; rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      · rw [(hJ.image_isLine w).2, hw]
    rcases hI.word_bijection hKw himgI with ⟨ψI, _, hψI, _, _⟩
    rcases hJ.word_bijection hKw himgJ with ⟨ψJ, wJInv, hψJ, hψJInv, _⟩
    refine ⟨ψI.trans ψJ.symm, w ++ wJInv, fun x => ?_, fun x => ?_, fun y => ?_⟩
    · change C.D.eval x.1 w = C.D.eval (ψJ.symm (ψI x)).1 w
      rw [hψI x, hψJ (ψJ.symm (ψI x)), Equiv.apply_symm_apply]
    · rw [eval_append, hψI x, hψJInv (ψI x)]; rfl
    · rw [eval_append, hψJ y, hψJInv (ψJ y), Equiv.symm_apply_apply]
  -- Pick a fixed reference min-rank word eJ (projection onto J)
  rcases hJ.exists_proj with ⟨eJ, heJ_img, heJ_fix⟩
  have heJ_min : C.D.IsMinWord eJ := by rw [IsMinWord, heJ_img, hJ.2]
  rcases hpair_word eJ heJ_min with ⟨π₀, u₀, hπ₀_w, hπ₀_u, _⟩
  have hπ₀_inv : ∃ v₀ : List C.D.Alph, ∀ y : J, C.D.eval y.1 v₀ = (π₀.symm y).1 := by
    have himg : I.image (fun x => C.D.eval x u₀) = J := by
      ext y; simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hπ₀_u ⟨x, hx⟩]; exact (π₀ ⟨x, hx⟩).2
      · intro hy; exact ⟨(π₀.symm ⟨y, hy⟩).1, (π₀.symm ⟨y, hy⟩).2, by rw [hπ₀_u, Equiv.apply_symm_apply]⟩
    rcases hI.word_bijection hJ himg with ⟨ψ, v₀, hψ, hv₀, _⟩
    have hψ_eq : ψ = π₀ := by
      ext x; exact (hψ x).symm.trans (hπ₀_u x)
    subst hψ_eq
    exact ⟨v₀, hv₀⟩
  rcases hπ₀_inv with ⟨v₀, hv₀⟩
  -- For EVERY min-rank word w, π_w = π₀!
  have hall_eq : ∀ (w : List C.D.Alph) (hw : C.D.IsMinWord w) (x : I),
      C.D.eval x.1 w = C.D.eval (π₀ x).1 w := by
    intro w hw x
    rcases hpair_word w hw with ⟨π, u, hπ_w, hπ_u, hπ_J⟩
    -- σ := π.trans π₀.symm ∈ G(D, I) is induced by u ++ v₀!
    let σ : Equiv.Perm I := π.trans π₀.symm
    have hσ_mem : C.D.IsGroupPerm I σ :=
      ⟨u ++ v₀, fun z => by rw [eval_append, hπ_u z, hv₀ (π z)]; rfl⟩
    -- Notice π fixes p and q, and π₀ fixes p and q!
    have hπ_fix : ∀ (r : C.D.Q) (hrI : r ∈ I) (hrJ : r ∈ J), π ⟨r, hrI⟩ = ⟨r, hrJ⟩ := by
      intro r hrI hrJ
      apply Subtype.ext
      exact hJ.injOn w (π ⟨r, hrI⟩).2 hrJ (hπ_w ⟨r, hrI⟩).symm
    have hπ₀_fix : ∀ (r : C.D.Q) (hrI : r ∈ I) (hrJ : r ∈ J), π₀ ⟨r, hrI⟩ = ⟨r, hrJ⟩ := by
      intro r hrI hrJ
      apply Subtype.ext
      exact hJ.injOn eJ (π₀ ⟨r, hrI⟩).2 hrJ (hπ₀_w ⟨r, hrI⟩).symm
    have hσ_p : σ ⟨p, hpI⟩ = ⟨p, hpI⟩ := by
      change π₀.symm (π ⟨p, hpI⟩) = ⟨p, hpI⟩
      rw [hπ_fix p hpI hpJ, ← hπ₀_fix p hpI hpJ, Equiv.symm_apply_apply]
    have hσ_q : σ ⟨q, hqI⟩ = ⟨q, hqI⟩ := by
      change π₀.symm (π ⟨q, hqI⟩) = ⟨q, hqI⟩
      rw [hπ_fix q hqI hqJ, ← hπ₀_fix q hqI hqJ, Equiv.symm_apply_apply]
    have hσ_1 : σ = 1 := by
      by_contra hne1
      have hsub_eq := (C.hmin.1.all_lines hI).2.2 σ hσ_mem hne1 ⟨p, hpI⟩ ⟨q, hqI⟩ hσ_p hσ_q
      exact hne (congrArg Subtype.val hsub_eq)
    have hπ_eq : π x = π₀ x := by
      have h1 : π₀.symm (π x) = x := by
        have := congrArg (fun g : Equiv.Perm I => g x) hσ_1; exact this
      exact (Equiv.symm_apply_eq π₀).mp h1
    rw [hπ_w x, hπ_eq]
  -- By separation, x.1 = (π₀ x).1 for ALL x : I, so I ⊆ J, hence I = J!
  have hsub : I ⊆ J := by
    intro x hx
    have hmeq : C.D.MinEquiv x (π₀ ⟨x, hx⟩).1 := fun w hw => hall_eq w hw ⟨x, hx⟩
    rw [hsep x _ hmeq]
    exact (π₀ ⟨x, hx⟩).2
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hI.2, hJ.2])

/-! ### Section 7.1: Alignment (`h_A(L_x) = x` and off-zero paths `L_y → A_x`) -/

/-- An off-zero path predicate: `OffZeroPath p w q` holds when `eval p w = q` and
every state visited along `w` (including start and end) is nonzero (`≠ D.root`). -/
def OffZeroPath (C : MinFrobCtx) (p : C.D.Q) (w : List C.D.Alph) (q : C.D.Q) : Prop :=
  C.D.eval p w = q ∧ ∀ k ≤ w.length, C.D.eval p (w.take k) ≠ C.D.root

theorem OffZeroPath.append {C : MinFrobCtx} {p r q : C.D.Q} {w₁ w₂ : List C.D.Alph}
    (h₁ : C.OffZeroPath p w₁ r) (h₂ : C.OffZeroPath r w₂ q) :
    C.OffZeroPath p (w₁ ++ w₂) q := by
  refine ⟨by rw [eval_append, h₁.1, h₂.1], fun k hk => ?_⟩
  by_cases hk1 : k ≤ w₁.length
  · rw [List.take_append_of_le_length hk1]; exact h₁.2 k hk1
  · rw [List.take_append, List.take_of_length_le (by omega), eval_append, h₁.1]
    exact h₂.2 (k - w₁.length) (by rw [List.length_append] at hk; omega)

theorem OffZeroPath.no_cycle {C : MinFrobCtx} {p : C.D.Q} {w : List C.D.Alph}
    (hw : w ≠ []) (h : C.OffZeroPath p w p) : False := by
  have hp_ne : p ≠ C.D.root := by simpa using h.2 0 (Nat.zero_le _)
  rcases C.D.acyclic_off_root p w hp_ne hw h.1 with ⟨k, hk, hhit⟩
  exact h.2 (k + 1) (by omega) hhit

/-- Forward arc along a single letter cycle `A_y → A_x` avoids `D.root` whenever `0 < y.val ≤ x.val`. -/
theorem OffZeroPath.along_cycle (C : MinFrobCtx) (a : C.D.Alph) {y x : ZMod C.d}
    (hy : 0 < y.val) (hyx : y.val ≤ x.val) :
    C.OffZeroPath (C.letterPt a y) (List.replicate (x.val - y.val) a) (C.letterPt a x) := by
  refine ⟨?_, ?_⟩
  · rw [C.letterPt_rep]
    congr 1
    apply ZMod.val_injective C.d
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by have := x.val_lt; omega),
        Nat.mod_eq_of_lt (by have := x.val_lt; omega)]
    omega
  · intro k hk
    rw [List.length_replicate] at hk
    rw [List.take_replicate, Nat.min_eq_left hk, C.letterPt_rep]
    intro h0
    rw [C.letterPt_eq_root_iff] at h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by have := x.val_lt; omega),
        Nat.mod_eq_of_lt (by have := x.val_lt; omega), ZMod.val_zero] at hval
    omega

/-- Closure step `L a^t = A` avoids `D.root` for every positive input `x` with positive output `f(x)`. -/
theorem closure_off_zero (C : MinFrobCtx) (l a : C.D.Alph) (hne : C.letterCycle l ≠ C.letterCycle a) :
    ∃ t : ℕ, 1 ≤ t ∧
      (C.letterCycle l).image (fun q => C.D.eval q (List.replicate t a)) = C.letterCycle a ∧
      (∀ j < t, (C.letterCycle l).image (fun q => C.D.eval q (List.replicate j a)) ≠ C.letterCycle a) ∧
      (∀ x : ZMod C.d, x ≠ 0 →
        (∀ j < t, C.D.eval (C.letterPt l x) (List.replicate j a) ≠ C.D.root) ∧
        (C.coord a (C.letterPt l x) + (t : ZMod C.d) ≠ 0 →
          C.OffZeroPath (C.letterPt l x) (List.replicate t a)
            (C.letterPt a (C.coord a (C.letterPt l x) + (t : ZMod C.d))))) := by
  classical
  have hex : ∃ t : ℕ, (C.letterCycle l).image (fun q => C.D.eval q (List.replicate t a)) = C.letterCycle a := by
    refine ⟨C.d * Fintype.card C.D.Q, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      exact C.eval_projWord_mem a p
    · rw [((C.letterCycle_isLine l).image_isLine _).2, (C.letterCycle_isLine a).2]
  let t := Nat.find hex
  have ht_eq : (C.letterCycle l).image (fun q => C.D.eval q (List.replicate t a)) = C.letterCycle a :=
    Nat.find_spec hex
  have ht_min : ∀ j < t, (C.letterCycle l).image (fun q => C.D.eval q (List.replicate j a)) ≠ C.letterCycle a :=
    fun j hj => Nat.find_min hex hj
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at ht_eq
    exact hne (by simpa using ht_eq)
  -- At time t, every q ∈ letterCycle l lands in letterCycle a, so equals letterPt a (coord a q + t)!
  have heval_t : ∀ x : ZMod C.d,
      C.D.eval (C.letterPt l x) (List.replicate t a) = C.letterPt a (C.coord a (C.letterPt l x) + (t : ZMod C.d)) := by
    intro x
    have hmem : C.D.eval (C.letterPt l x) (List.replicate t a) ∈ C.letterCycle a := by
      rw [← ht_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
    rw [← hy]
    congr 1
    have hc := C.coord_rep a (C.letterPt l x) t
    rw [← hy, C.coord_letterPt] at hc
    exact hc
  refine ⟨t, ht_pos, ht_eq, ht_min, fun x hx => ?_⟩
  have hno_before : ∀ j < t, C.D.eval (C.letterPt l x) (List.replicate j a) ≠ C.D.root := by
    intro j hj hhit
    let J := (C.letterCycle l).image (fun q => C.D.eval q (List.replicate j a))
    have hJ_line : C.D.IsLine J := (C.letterCycle_isLine l).image_isLine _
    have hJ_ne : J ≠ C.letterCycle a := ht_min j hj
    -- Two points in J ∩ letterCycle a:
    -- 1. p₁ = eval (letterPt l 0) (a^j) = letterPt a j
    -- 2. p₂ = eval (letterPt l x) (a^j) = D.root = letterPt a 0
    have hp₁J : C.D.eval (C.letterPt l 0) (List.replicate j a) ∈ J :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    have hp₁A : C.D.eval (C.letterPt l 0) (List.replicate j a) ∈ C.letterCycle a := by
      rw [C.letterPt_zero, C.eval_root_rep_mod]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hp₂J : C.D.eval (C.letterPt l x) (List.replicate j a) ∈ J :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hp₂A : C.D.eval (C.letterPt l x) (List.replicate j a) ∈ C.letterCycle a := by
      rw [hhit, ← C.letterPt_zero a]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    have hne_pts : C.D.eval (C.letterPt l 0) (List.replicate j a) ≠
        C.D.eval (C.letterPt l x) (List.replicate j a) := by
      intro hEq
      have hinj := (C.letterCycle_isLine l).injOn (List.replicate j a)
        (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)) hEq
      exact hx (C.letterPt_inj l hinj).symm
    exact hJ_ne (C.lines_inter_le_one hJ_line (C.letterCycle_isLine a) hp₁J hp₁A hp₂J hp₂A hne_pts)
  refine ⟨hno_before, fun hout => ?_⟩
  refine ⟨heval_t x, fun k hk => ?_⟩
  rw [List.length_replicate] at hk
  rw [List.take_replicate, Nat.min_eq_left hk]
  by_cases hkt : k < t
  · exact hno_before k hkt
  · have hkeq : k = t := by omega
    rw [hkeq, heval_t x]
    intro h0
    rw [C.letterPt_eq_root_iff] at h0
    exact hout h0

/-- **Section 7.1 (Alignment, eq. (1))**: For any two letters `l, a`, `coord a (letterPt l x) = x`,
and for `0 < y.val < x.val` there is an off-zero path from `letterPt l y` to `letterPt a x`. -/
theorem cycle_alignment (C : MinFrobCtx) (l a : C.D.Alph) :
    (∀ x : ZMod C.d, C.coord a (C.letterPt l x) = x) ∧
    (∀ x y : ZMod C.d, 0 < y.val → y.val < x.val →
      ∃ w : List C.D.Alph, C.OffZeroPath (C.letterPt l y) w (C.letterPt a x)) := by
  have ⟨hodd, hd5⟩ := C.odd_and_five_le
  by_cases hsame : C.letterCycle l = C.letterCycle a
  · -- Same cycle set: L_x = A_{m x} for unit m; acyclicity off zero forces m = 1!
    rcases C.word_coord_affine_general l a [] with ⟨m, r, hact⟩
    have hr0 : r = 0 := by
      have h0 := hact 0
      simp [C.letterPt_zero, C.coord_root] at h0
      exact h0.symm
    have hLA : ∀ x : ZMod C.d, C.letterPt l x = C.letterPt a ((m : ZMod C.d) * x) := by
      intro x
      have hmem : C.letterPt l x ∈ C.letterCycle a := by
        rw [← hsame]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
      rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
      have h1 := hact x
      rw [eval_nil, hr0, add_zero, ← hy, C.coord_letterPt] at h1
      rw [← hy, h1]
    have hm1 : (m : ZMod C.d) = 1 := by
      by_contra hne
      have hm_val_ge2 : 2 ≤ (m : ZMod C.d).val := by
        have hne0 : (m : ZMod C.d) ≠ 0 := C.unit_ne_zero m
        have h0 : (m : ZMod C.d).val ≠ 0 := fun h => hne0 ((ZMod.val_eq_zero _).mp h)
        have h1 : (m : ZMod C.d).val ≠ 1 := fun h => hne (ZMod.val_injective C.d (by rw [h, C.val_one_eq]))
        omega
      let invm : ZMod C.d := ((m⁻¹ : (ZMod C.d)ˣ) : ZMod C.d)
      have hinvm_ne1 : invm ≠ 1 := by
        intro h1; apply hne
        have : (m : ZMod C.d) * invm = 1 := by simp [invm]
        rwa [h1, mul_one] at this
      have hinvm_val_ge2 : 2 ≤ invm.val := by
        have hne0 : invm ≠ 0 := C.unit_ne_zero m⁻¹
        have h0 : invm.val ≠ 0 := fun h => hne0 ((ZMod.val_eq_zero _).mp h)
        have h1 : invm.val ≠ 1 := fun h => hinvm_ne1 (ZMod.val_injective C.d (by rw [h, C.val_one_eq]))
        omega
      -- Path A_1 → A_m (= L_1) along a, then L_1 → L_{m⁻¹} (= A_1) along l, avoids root!
      have h1val : (1 : ZMod C.d).val = 1 := C.val_one_eq
      have hp1 : C.OffZeroPath (C.letterPt a 1) (List.replicate ((m : ZMod C.d).val - 1) a)
          (C.letterPt a (m : ZMod C.d)) := by
        simpa [h1val] using OffZeroPath.along_cycle C a (y := 1) (x := (m : ZMod C.d)) (by omega) (by omega)
      have hp2 : C.OffZeroPath (C.letterPt l 1) (List.replicate (invm.val - 1) l)
          (C.letterPt l invm) := by
        simpa [h1val] using OffZeroPath.along_cycle C l (y := 1) (x := invm) (by omega) (by omega)
      have hL1 : C.letterPt l 1 = C.letterPt a (m : ZMod C.d) := by rw [hLA 1, mul_one]
      have hLinv : C.letterPt l invm = C.letterPt a 1 := by rw [hLA invm]; simp [invm]
      rw [hL1, hLinv] at hp2
      have hcyc := hp1.append hp2
      have hne_w : List.replicate ((m : ZMod C.d).val - 1) a ++ List.replicate (invm.val - 1) l ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp at this
        omega
      exact hcyc.no_cycle hne_w
    refine ⟨fun x => by rw [hLA x, hm1, one_mul, C.coord_letterPt], fun x y hy hyx => ?_⟩
    rw [hLA y, hm1, one_mul]
    exact ⟨List.replicate (x.val - y.val) a, OffZeroPath.along_cycle C a hy (le_of_lt hyx)⟩
  · -- Distinct cycle sets: use closure_off_zero in BOTH directions!
    rcases C.closure_off_zero l a hsame with ⟨t, ht_pos, _, _, ht_off⟩
    rcases C.closure_off_zero a l (Ne.symm hsame) with ⟨s, hs_pos, _, _, hs_off⟩
    rcases C.word_coord_affine_general l a (List.replicate t a) with ⟨m, r, hf_aff⟩
    rcases C.word_coord_affine_general a l (List.replicate s l) with ⟨m', r', hg_aff⟩
    let f : ZMod C.d → ZMod C.d := fun x => C.coord a (C.letterPt l x) + (t : ZMod C.d)
    let g : ZMod C.d → ZMod C.d := fun z => C.coord l (C.letterPt a z) + (s : ZMod C.d)
    have hf_eq : ∀ x, f x = (m : ZMod C.d) * x + r := fun x => by
      have := hf_aff x; rw [C.coord_rep] at this; exact this
    have hg_eq : ∀ z, g z = (m' : ZMod C.d) * z + r' := fun z => by
      have := hg_aff z; rw [C.coord_rep] at this; exact this
    have hg_bi : Function.Bijective g := by
      have : g = fun z => (m' : ZMod C.d) * z + r' := funext hg_eq
      rw [this]
      refine ⟨fun z₁ z₂ h => ?_, fun y => ⟨((m'⁻¹ : (ZMod C.d)ˣ) : ZMod C.d) * (y - r'), by simp [← mul_assoc]⟩⟩
      have h1 : (m' : ZMod C.d) * (z₁ - z₂) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr (add_right_cancel h)
      have h2 := congrArg (fun u => ((m'⁻¹ : (ZMod C.d)ˣ) : ZMod C.d) * u) h1
      simp [← mul_assoc] at h2
      exact sub_eq_zero.mp h2
    -- No positive x, z can have 0 < f(x) ≤ z and 0 < g(z) ≤ x!
    have hno_cross : ∀ x z : ZMod C.d, 0 < x.val → 0 < z.val →
        0 < (f x).val → (f x).val ≤ z.val → 0 < (g z).val → (g z).val ≤ x.val → False := by
      intro x z hx hz hfx hfxz hgz hgzx
      have hx_ne : x ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hx; omega
      have hz_ne : z ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hz; omega
      have hfx_ne : f x ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hfx; omega
      have hgz_ne : g z ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hgz; omega
      have p1 : C.OffZeroPath (C.letterPt l x) (List.replicate t a) (C.letterPt a (f x)) :=
        (ht_off x hx_ne).2 hfx_ne
      have p2 : C.OffZeroPath (C.letterPt a (f x)) (List.replicate (z.val - (f x).val) a) (C.letterPt a z) :=
        OffZeroPath.along_cycle C a hfx hfxz
      have p3 : C.OffZeroPath (C.letterPt a z) (List.replicate s l) (C.letterPt l (g z)) :=
        (hs_off z hz_ne).2 hgz_ne
      have p4 : C.OffZeroPath (C.letterPt l (g z)) (List.replicate (x.val - (g z).val) l) (C.letterPt l x) :=
        OffZeroPath.along_cycle C l hgz hgzx
      have hcyc := ((p1.append p2).append p3).append p4
      have hne_w : ((List.replicate t a ++ List.replicate (z.val - (f x).val) a) ++ List.replicate s l) ++
          List.replicate (x.val - (g z).val) l ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this; omega
      exact hcyc.no_cycle hne_w
    -- Counting: for every x ≠ 0, f(x) = 0 ∨ x.val ≤ (f x).val!
    have hf_ge : ∀ x : ZMod C.d, 0 < x.val → (f x).val = 0 ∨ x.val ≤ (f x).val := by
      intro x hx
      by_cases hfx0 : (f x).val = 0
      · exact Or.inl hfx0
      · right
        have hfx_pos : 0 < (f x).val := by omega
        -- S = {z : ZMod d | 0 < z.val ∧ 0 < (g z).val ∧ (g z).val ≤ x.val} has size ≥ x.val - 1!
        let T := Finset.univ.filter (fun y : ZMod C.d => 0 < y.val ∧ y.val ≤ x.val)
        let S := Finset.univ.filter (fun z : ZMod C.d => 0 < z.val ∧ g z ∈ T)
        have hT_card : T.card = x.val := by
          have himg : (Finset.Icc 1 x.val).image (fun n : ℕ => (n : ZMod C.d)) = T := by
            ext y
            simp only [T, Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨n, ⟨hn1, hnx⟩, rfl⟩
              have hnlt : n < C.d := lt_of_le_of_lt hnx x.val_lt
              rw [ZMod.val_natCast_of_lt hnlt]; omega
            · rintro ⟨hy1, hyx⟩
              exact ⟨y.val, ⟨by omega, hyx⟩, ZMod.natCast_zmod_val y⟩
          rw [← himg, Finset.card_image_of_injOn]
          · simp
          · intro n₁ hn₁ n₂ hn₂ hEq
            simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
            have h1 := congrArg ZMod.val hEq
            rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt hn₁.2 x.val_lt),
                ZMod.val_natCast_of_lt (lt_of_le_of_lt hn₂.2 x.val_lt)] at h1
            exact h1
        have hS_card : x.val - 1 ≤ S.card := by
          let preT := Finset.univ.filter (fun z : ZMod C.d => g z ∈ T)
          have hpre_card : preT.card = T.card := by
            have himg : preT.image g = T := by
              ext y; simp only [preT, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨z, hz, rfl⟩; exact hz
              · intro hy; rcases hg_bi.2 y with ⟨z, rfl⟩; exact ⟨z, hy, rfl⟩
            rw [← himg, Finset.card_image_of_injective _ hg_bi.1]
          have hsub : preT.erase 0 ⊆ S := by
            intro z hz
            rcases Finset.mem_erase.mp hz with ⟨hz0, hzg⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hzg).2⟩
            have : z.val ≠ 0 := fun h => hz0 ((ZMod.val_eq_zero _).mp h)
            omega
          have h1 : preT.card - 1 ≤ (preT.erase 0).card := Finset.pred_card_le_card_erase
          have h2 := Finset.card_le_card hsub
          omega
        -- Every z ∈ S must have z.val < (f x).val (otherwise hno_cross gives contradiction!)
        let Lset := Finset.univ.filter (fun z : ZMod C.d => 0 < z.val ∧ z.val < (f x).val)
        have hS_sub_L : S ⊆ Lset := by
          intro z hz
          rcases Finset.mem_filter.mp hz with ⟨_, hz_pos, hgzT⟩
          rcases Finset.mem_filter.mp hgzT with ⟨_, hgz_pos, hgz_le⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_pos, ?_⟩
          by_contra hge
          exact hno_cross x z hx hz_pos hfx_pos (Nat.le_of_not_lt hge) hgz_pos hgz_le
        have hL_card : Lset.card = (f x).val - 1 := by
          have himg : (Finset.Ico 1 (f x).val).image (fun n : ℕ => (n : ZMod C.d)) = Lset := by
            ext z
            simp only [Lset, Finset.mem_image, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨n, ⟨hn1, hnf⟩, rfl⟩
              have hnlt : n < C.d := lt_trans hnf (f x).val_lt
              rw [ZMod.val_natCast_of_lt hnlt]; omega
            · rintro ⟨hz1, hzf⟩
              exact ⟨z.val, ⟨by omega, hzf⟩, ZMod.natCast_zmod_val z⟩
          rw [← himg, Finset.card_image_of_injOn]
          · simp
          · intro n₁ hn₁ n₂ hn₂ hEq
            simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
            have h1 := congrArg ZMod.val hEq
            rw [ZMod.val_natCast_of_lt (lt_trans hn₁.2 (f x).val_lt),
                ZMod.val_natCast_of_lt (lt_trans hn₂.2 (f x).val_lt)] at h1
            exact h1
        have hle := Finset.card_le_card hS_sub_L
        omega
    -- Deduce m = 1 and r ∈ {0, 1} from x = d - 1, d - 2, d - 3!
    have hm_val_pos : 0 < (m : ZMod C.d).val := by
      have hne0 : (m : ZMod C.d) ≠ 0 := C.unit_ne_zero m
      have : (m : ZMod C.d).val ≠ 0 := fun h => hne0 ((ZMod.val_eq_zero _).mp h)
      omega
    have hm_val_lt : (m : ZMod C.d).val < C.d := (m : ZMod C.d).val_lt
    -- Evaluate at x = -1 (val = d - 1)
    have hval_m1 : ((-1 : ZMod C.d)).val = C.d - 1 := by
      have h1 : (-1 : ZMod C.d) = ((C.d - 1 : ℕ) : ZMod C.d) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    have hval_m2 : ((-2 : ZMod C.d)).val = C.d - 2 := by
      have h2 : (-2 : ZMod C.d) = ((C.d - 2 : ℕ) : ZMod C.d) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [h2, ZMod.val_natCast_of_lt (by omega)]
    have hval_m3 : ((-3 : ZMod C.d)).val = C.d - 3 := by
      have h3 : (-3 : ZMod C.d) = ((C.d - 3 : ℕ) : ZMod C.d) := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [h3, ZMod.val_natCast_of_lt (by omega)]
    have hf_m1 := hf_ge (-1) (by rw [hval_m1]; omega)
    have hf_m2 := hf_ge (-2) (by rw [hval_m2]; omega)
    have hf_m3 := hf_ge (-3) (by rw [hval_m3]; omega)
    rw [hval_m1] at hf_m1
    rw [hval_m2] at hf_m2
    rw [hval_m3] at hf_m3
    have hm_eq_1_and_r : (m : ZMod C.d) = 1 ∧ (r = 0 ∨ r = 1) := by
      rcases hf_m1 with h0 | hge
      · -- f(-1) = 0, so r = m, f(-2) = -m, f(-3) = -2m!
        have hfm1_0 : f (-1) = 0 := (ZMod.val_eq_zero _).mp h0
        have hr_eq_m : r = m := by
          rw [hf_eq] at hfm1_0
          have : -(m : ZMod C.d) + r = 0 := by simpa using hfm1_0
          exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact this)
        have hfm2_eq : f (-2) = -(m : ZMod C.d) := by rw [hf_eq, hr_eq_m]; ring
        have hfm3_eq : f (-3) = -2 * (m : ZMod C.d) := by rw [hf_eq, hr_eq_m]; ring
        have hval_neg_m : (-(m : ZMod C.d)).val = C.d - (m : ZMod C.d).val := by
          have : -(m : ZMod C.d) = ((C.d - (m : ZMod C.d).val : ℕ) : ZMod C.d) := by
            rw [Nat.cast_sub (le_of_lt hm_val_lt)]; simp
          rw [this, ZMod.val_natCast_of_lt (by omega)]
        rw [hfm2_eq, hval_neg_m] at hf_m2
        have hm_1_or_2 : (m : ZMod C.d).val = 1 ∨ (m : ZMod C.d).val = 2 := by omega
        rcases hm_1_or_2 with h1 | h2
        · have hm1 : (m : ZMod C.d) = 1 := ZMod.val_injective C.d (by rw [h1, C.val_one_eq])
          exact ⟨hm1, Or.inr (hr_eq_m.trans hm1)⟩
        · exfalso
          have h2_eq : (2 : ZMod C.d) = ((2 : ℕ) : ZMod C.d) := by simp
          have hm2 : (m : ZMod C.d) = 2 := ZMod.val_injective C.d (by rw [h2, h2_eq, ZMod.val_natCast_of_lt (by omega)])
          have hfm3_val : (f (-3)).val = C.d - 4 := by
            rw [hfm3_eq, hm2]
            have : (-2 * (2 : ZMod C.d)) = ((C.d - 4 : ℕ) : ZMod C.d) := by
              rw [Nat.cast_sub (by omega)]; simp; ring
            rw [this, ZMod.val_natCast_of_lt (by omega)]
          rw [hfm3_val] at hf_m3
          omega
      · -- f(-1) = -1, so r = m - 1, f(-2) = -m - 1, f(-3) = -2m - 1!
        have hfm1_val : (f (-1)).val = C.d - 1 := by have := (f (-1)).val_lt; omega
        have hfm1_eq : f (-1) = -1 := ZMod.val_injective C.d (hfm1_val.trans hval_m1.symm)
        have hr_eq : r = (m : ZMod C.d) - 1 := by
          rw [hf_eq] at hfm1_eq
          have : -(m : ZMod C.d) + r = -1 := by simpa using hfm1_eq
          calc r = (m : ZMod C.d) + (-(m : ZMod C.d) + r) := by ring
            _ = (m : ZMod C.d) + (-1) := by rw [this]
            _ = (m : ZMod C.d) - 1 := by ring
        have hfm2_eq : f (-2) = -(m : ZMod C.d) - 1 := by rw [hf_eq, hr_eq]; ring
        have hfm3_eq : f (-3) = -2 * (m : ZMod C.d) - 1 := by rw [hf_eq, hr_eq]; ring
        rcases hf_m2 with h0 | hge2
        · -- f(-2) = 0, so m = -1 (d - 1), then f(-3) = 2 - 1 = 1!
          exfalso
          have hfm2_0 : -(m : ZMod C.d) - 1 = 0 := by rw [← hfm2_eq]; exact (ZMod.val_eq_zero _).mp h0
          have hm_neg1 : (m : ZMod C.d) = -1 := by
            have hadd : (m : ZMod C.d) + 1 = 0 := by
              calc (m : ZMod C.d) + 1 = -(-(m : ZMod C.d) - 1) := by ring
                _ = -0 := by rw [hfm2_0]
                _ = 0 := neg_zero
            exact eq_neg_of_add_eq_zero_left hadd
          have hfm3_1 : f (-3) = 1 := by rw [hfm3_eq, hm_neg1]; ring
          rw [hfm3_1, C.val_one_eq] at hf_m3
          omega
        · -- f(-2).val ≥ d - 2; note (-m - 1).val = d - 1 - m.val (since 1 ≤ m.val ≤ d - 2)!
          have hm_lt_d1 : (m : ZMod C.d).val < C.d - 1 := by
            by_contra hge1
            have hm_eq : (m : ZMod C.d).val = C.d - 1 := by omega
            have hm_neg1 : (m : ZMod C.d) = -1 := ZMod.val_injective C.d (hm_eq.trans hval_m1.symm)
            rw [hfm2_eq, hm_neg1] at hge2
            have : (-(-1 : ZMod C.d) - 1) = 0 := by ring
            rw [this, ZMod.val_zero] at hge2
            omega
          have hval_fm2 : (f (-2)).val = C.d - 1 - (m : ZMod C.d).val := by
            rw [hfm2_eq]
            have : -(m : ZMod C.d) - 1 = ((C.d - 1 - (m : ZMod C.d).val : ℕ) : ZMod C.d) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp; ring
            rw [this, ZMod.val_natCast_of_lt (by omega)]
          rw [hval_fm2] at hge2
          have hm1_val : (m : ZMod C.d).val = 1 := by omega
          have hm1 : (m : ZMod C.d) = 1 := ZMod.val_injective C.d (by rw [hm1_val, C.val_one_eq])
          exact ⟨hm1, Or.inl (by rw [hr_eq, hm1, sub_self])⟩
    rcases hm_eq_1_and_r with ⟨hm1, hr01⟩
    -- Notice f(0) = coord a (letterPt l 0) + t = 0 + t = t, AND f(0) = r! So r = (t : ZMod d)!
    have hr_eq_t : r = (t : ZMod C.d) := by
      have h0 := hf_eq 0
      simp only [f, C.letterPt_zero, C.coord_root, zero_add, mul_zero] at h0
      exact h0.symm
    have hcoord_eq : ∀ x : ZMod C.d, C.coord a (C.letterPt l x) = x := by
      intro x
      have hx := hf_eq x
      simp only [f, hm1, one_mul, hr_eq_t] at hx
      exact add_right_cancel hx
    refine ⟨hcoord_eq, fun x y hy hyx => ?_⟩
    have hy_ne : y ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hy; omega
    have hfy_eq : f y = y + r := by rw [hf_eq y, hm1, one_mul]
    have hfy_val_pos : 0 < (f y).val := by
      rw [hfy_eq]
      rcases hr01 with rfl | rfl
      · simpa using hy
      · rw [ZMod.val_add, C.val_one_eq, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]; omega
    have hfy_val_le : (f y).val ≤ x.val := by
      rw [hfy_eq]
      rcases hr01 with rfl | rfl
      · simpa using le_of_lt hyx
      · rw [ZMod.val_add, C.val_one_eq, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]; omega
    have hfy_ne : f y ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hfy_val_pos; omega
    have p1 : C.OffZeroPath (C.letterPt l y) (List.replicate t a) (C.letterPt a (f y)) :=
      (ht_off y hy_ne).2 hfy_ne
    have p2 : C.OffZeroPath (C.letterPt a (f y)) (List.replicate (x.val - (f y).val) a) (C.letterPt a x) :=
      OffZeroPath.along_cycle C a hfy_val_pos hfy_val_le
    exact ⟨List.replicate t a ++ List.replicate (x.val - (f y).val) a, p1.append p2⟩

/-- Corollary of alignment: EVERY word `w` between ANY two letter cycles `l, a` acts affinely
`x ↦ m * x + r` (`m ∈ (ZMod d)ˣ`), and whenever `m ≠ 1`, `m - 1` is ALSO a unit in `ZMod d`! -/
theorem word_coord_affine_unit (C : MinFrobCtx) (l a : C.D.Alph) (w : List C.D.Alph) :
    ∃ (m : (ZMod C.d)ˣ) (r : ZMod C.d),
      (∀ x : ZMod C.d, C.coord a (C.D.eval (C.letterPt l x) w) = (m : ZMod C.d) * x + r) ∧
      ((m : ZMod C.d) ≠ 1 → IsUnit ((m : ZMod C.d) - 1)) := by
  rcases C.word_coord_affine_general l a w with ⟨m, r, hact⟩
  refine ⟨m, r, hact, fun hm_ne1 => ?_⟩
  -- Project back from letterCycle a to letterCycle l using projWord l!
  -- By alignment, coord l (letterPt a z) = z, so coord l (eval (letterPt l x) (w ++ projWord a)) = m * x + r!
  have hact_l : ∀ x : ZMod C.d,
      C.coord l (C.D.eval (C.letterPt l x) (w ++ C.projWord a)) = (m : ZMod C.d) * x + r := by
    intro x
    rw [eval_append, ← C.letterPt_coord a (C.D.eval (C.letterPt l x) w),
        (C.cycle_alignment a l).1, hact x]
  exact C.same_cycle_slope_sub_one_unit l (w ++ C.projWord a) m r hact_l hm_ne1

/-- No off-zero path from `L_x` to `A_y` can exist when `0 < y.val < x.val`. -/
theorem no_offZero_strict_descent (C : MinFrobCtx) (l a : C.D.Alph) {x y : ZMod C.d} {w : List C.D.Alph}
    (hy : 0 < y.val) (hlt : y.val < x.val) (h : C.OffZeroPath (C.letterPt l x) w (C.letterPt a y)) :
    False := by
  rcases (C.cycle_alignment a l).2 x y hy hlt with ⟨u, hu⟩
  have hcyc := h.append hu
  have hwu_ne : w ++ u ≠ [] := by
    intro h0
    rcases List.append_eq_nil_iff.mp h0 with ⟨rfl, rfl⟩
    have h1 := congrArg (C.coord a) h.1
    rw [eval_nil, (C.cycle_alignment l a).1, C.coord_letterPt] at h1
    have := congrArg ZMod.val h1
    omega
  exact hcyc.no_cycle hwu_ne

theorem no_offZero_weak_descent_same (C : MinFrobCtx) (l : C.D.Alph) {x y : ZMod C.d} {w : List C.D.Alph}
    (hy : 0 < y.val) (hle : y.val ≤ x.val) (hne : w ≠ [])
    (h : C.OffZeroPath (C.letterPt l x) w (C.letterPt l y)) : False := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hxy : y = x := ZMod.val_injective C.d heq
    subst hxy
    exact h.no_cycle hne
  · exact C.no_offZero_strict_descent l l hy hlt h

end MinFrobCtx

end DetAuto

end GroupsOfCodesQuestion5
