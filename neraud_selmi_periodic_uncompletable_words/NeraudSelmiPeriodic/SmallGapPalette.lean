module

public import Mathlib.Tactic.Ring
public import NeraudSelmiPeriodic.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Small Gap Palette for Finite-Delay Codes (Theorem 8)

This module formalizes Section 6 (`\label{sec:palette}`) of
*A counterexample to the Néraud–Selmi conjecture on periodic uncompletable words* (revision r4):
- Exact Néraud–Selmi deciphering-delay condition (`HasDecipheringDelay X e` requiring
  `x X^e A* ∩ x' X* = ∅` for distinct `x, x' ∈ X`, plus `HasFiniteDecipheringDelay`,
  `leastDecipheringDelay`, and `IsRightUncompletable` for `X^d A^+ \ Pref(X*)`).
- Equivalence of delay `0` with `IsPrefixCode` (`hasDecipheringDelay_zero_iff_isPrefixCode`),
  monotonicity in `e` (`hasDecipheringDelay_mono`), and unique decipherability
  (`hasDecipheringDelay_isCode`).
- Pure-cycle transition map `pureWordFunc` on phases `Fin r` of the unique pure codeword `a^r`,
  its uniqueness via finite deciphering delay (`pureTransition_unique_target`), forced hole at
  `(i + k - 1) % r = 0` (`pureWordFunc_hole_of_add_b_dvd`), and injectivity under finite
  reversal delay (`pureWordFunc_injective_of_rev_delay`).
- Cyclic-shift averaging identity (`cyclic_shift_averaging`), logarithmic shift-palette bound
  (`exists_shift_palette_log`), and two-shift palette under injectivity
  (`exists_shift_palette_injective`).
- Realization and shortening of long pure-letter gaps to lengths `≤ 2 * k - 2`
  (`missing_interleaveSep_of_killing_shifts`).
- **Theorem 8** (`theorem_8_small_gap_palette`, `theorem_8_small_gap_palette_general`,
  `theorem_8_small_gap_palette_bidirectional`, `theorem_8_small_gap_palette_least_delay`).
-/

set_option autoImplicit false

namespace NeraudSelmiPeriodic

open NeraudSelmiPeriodic.Foundation

section DecipheringDelay

variable {A : Type*}

/-- The `e`-fold concatenation language `X^e`. -/
def wordPowLang (X : Set (List A)) (e : ℕ) : Set (List A) :=
  {w | ∃ xs : List (List A), xs.length = e ∧ (∀ x ∈ xs, x ∈ X) ∧ xs.flatten = w}

/-- The Néraud–Selmi deciphering delay condition at parameter `e` (Definition 2.4):
all words in `X` are nonempty, and for distinct `x, x' ∈ X`,
`x X^e A* ∩ x' X* = ∅`. -/
def HasDecipheringDelay (X : Set (List A)) (e : ℕ) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧
  ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
    ∀ xs : List (List A), xs.length = e → (∀ y ∈ xs, y ∈ X) →
      ∀ z : List A, ∀ ys : List (List A), (∀ y ∈ ys, y ∈ X) →
        x ++ xs.flatten ++ z ≠ x' ++ ys.flatten

/-- A set `X` has finite deciphering delay if `HasDecipheringDelay X e` holds for some `e`. -/
def HasFiniteDecipheringDelay (X : Set (List A)) : Prop :=
  ∃ e : ℕ, HasDecipheringDelay X e

/-- The least deciphering delay `d` of `X` (when `HasFiniteDecipheringDelay X` holds). -/
noncomputable def leastDecipheringDelay (X : Set (List A)) : ℕ :=
  sInf {e : ℕ | HasDecipheringDelay X e}

/-- The set `B_X^d = X^d A^+ \ Pref(X*)` of `d`-right-uncompletable words. -/
def IsRightUncompletable (X : Set (List A)) (d : ℕ) (t : List A) : Prop :=
  (∃ p ∈ wordPowLang X d, ∃ r : List A, r ≠ [] ∧ t = p ++ r) ∧
    t ∉ Pref (WordMonoid X)

/-- Interleave gaps `s₀, s₁, ..., s_q` between copies of `t` to form
`t ++ s₀ ++ t ++ s₁ ++ ... ++ s_q ++ t` (when `gaps ≠ []`). -/
def interleaveSep (t : List A) : List (List A) → List A
  | [] => t
  | s :: gs => t ++ s ++ interleaveSep t gs

theorem hasDecipheringDelay_zero_iff_isPrefixCode {X : Set (List A)} :
    HasDecipheringDelay X 0 ↔ IsPrefixCode X := by
  constructor
  · rintro ⟨hne, hdel⟩
    refine ⟨hne, ?_⟩
    intro x hx y hy hpref
    by_contra hxy
    rcases hpref with ⟨c, hc⟩
    exact hdel x hx y hy hxy [] rfl (by simp) c [] (by simp) (by simp [hc])
  · rintro ⟨hne, hpref⟩
    refine ⟨hne, ?_⟩
    intro x hx x' hx' hne_xx' xs hlen hxs z ys hys heq
    have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hxs0
    simp only [List.flatten_nil, List.append_nil] at heq
    rcases List.append_eq_append_iff.mp heq with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
    · exact hne_xx' (hpref x hx x' hx' ⟨c, hc1.symm⟩)
    · exact hne_xx' (hpref x' hx' x hx ⟨c, hc1.symm⟩).symm

theorem hasDecipheringDelay_mono {X : Set (List A)} {e₁ e₂ : ℕ} (h12 : e₁ ≤ e₂)
    (h : HasDecipheringDelay X e₁) : HasDecipheringDelay X e₂ := by
  refine ⟨h.1, ?_⟩
  intro x hx x' hx' hne xs hlen hxs z ys hys heq
  have htake_len : (xs.take e₁).length = e₁ := by simp [hlen, h12]
  have htake_mem : ∀ y ∈ xs.take e₁, y ∈ X := fun y hy => hxs y (List.mem_of_mem_take hy)
  have hsplit : xs.flatten = (xs.take e₁).flatten ++ (xs.drop e₁).flatten := by
    conv_lhs => rw [← List.take_append_drop e₁ xs, List.flatten_append]
  rw [hsplit, List.append_assoc, List.append_assoc] at heq
  exact h.2 x hx x' hx' hne (xs.take e₁) htake_len htake_mem ((xs.drop e₁).flatten ++ z) ys hys
    (by simpa [List.append_assoc] using heq)

theorem hasDecipheringDelay_isCode {X : Set (List A)} (hX : X.Nonempty) {e : ℕ}
    (h : HasDecipheringDelay X e) : IsCode X := by
  refine ⟨h.1, ?_⟩
  intro ws₁ ws₂ h₁ h₂ hflat
  induction ws₁ generalizing ws₂ with
  | nil =>
    cases ws₂ with
    | nil => rfl
    | cons y ys =>
      simp only [List.flatten_nil, List.flatten_cons] at hflat
      have hy := h.1 y (h₂ y (by simp))
      have : y = [] := (List.append_eq_nil_iff.mp hflat.symm).1
      exact absurd this hy
  | cons x xs ih =>
    cases ws₂ with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil] at hflat
      have hx := h.1 x (h₁ x (by simp))
      have : x = [] := (List.append_eq_nil_iff.mp hflat).1
      exact absurd this hx
    | cons x' xs' =>
      simp only [List.flatten_cons] at hflat
      have hxX : x ∈ X := h₁ x (by simp)
      have hx'X : x' ∈ X := h₂ x' (by simp)
      by_cases hxx' : x = x'
      · subst hxx'
        congr 1
        exact ih xs' (fun z hz => h₁ z (by simp [hz])) (fun z hz => h₂ z (by simp [hz]))
          (List.append_cancel_left hflat)
      · exfalso
        obtain ⟨c, hcX⟩ := hX
        let pad := List.replicate e c
        have hxs_pad : (xs ++ pad).length ≥ e := by simp [pad]
        have hflat_pad : x ++ (xs ++ pad).flatten = x' ++ (xs' ++ pad).flatten := by
          simp only [List.flatten_append, ← List.append_assoc, hflat]
        have h1_pad : ∀ y ∈ xs ++ pad, y ∈ X := by
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact h₁ y (by simp [hy])
          · exact (List.mem_replicate.mp hy).2 ▸ hcX
        have h2_pad : ∀ y ∈ xs' ++ pad, y ∈ X := by
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact h₂ y (by simp [hy])
          · exact (List.mem_replicate.mp hy).2 ▸ hcX
        let xs_e := (xs ++ pad).take e
        have hxs_e_len : xs_e.length = e := by
          dsimp [xs_e]
          rw [List.length_take, Nat.min_eq_left hxs_pad]
        have hxs_e_mem : ∀ y ∈ xs_e, y ∈ X := fun y hy => h1_pad y (List.mem_of_mem_take hy)
        have hsplit : (xs ++ pad).flatten = xs_e.flatten ++ ((xs ++ pad).drop e).flatten := by
          conv_lhs => rw [← List.take_append_drop e (xs ++ pad), List.flatten_append]
        rw [hsplit] at hflat_pad
        exact h.2 x hxX x' hx'X hxx' xs_e hxs_e_len hxs_e_mem
          ((xs ++ pad).drop e).flatten (xs' ++ pad) h2_pad
          (by simpa [List.append_assoc] using hflat_pad)

theorem leastDecipheringDelay_spec {X : Set (List A)} (hfin : HasFiniteDecipheringDelay X) :
    HasDecipheringDelay X (leastDecipheringDelay X) ∧
      ∀ e : ℕ, HasDecipheringDelay X e → leastDecipheringDelay X ≤ e := by
  have hne : {e : ℕ | HasDecipheringDelay X e}.Nonempty := hfin
  exact ⟨Nat.sInf_mem hne, fun e he => Nat.sInf_le he⟩

end DecipheringDelay

section PaletteConstruction

/-- **Case 1** (`\label{sec:palette}`, lines 514–517):
If a letter `a` has no pure codeword `a^r ∈ X` (`1 ≤ r`), then `a^(2k-1)` is missing from
`Fact (WordMonoid X)`. -/
theorem missing_pure_power_of_no_pure_codeword {A : Type*} (X : Finset (List A))
    (hX : X.Nonempty) (hne : ∀ x ∈ X, x ≠ []) {k : ℕ} (hheight : HasMaxHeight (X : Set (List A)) k)
    (a : A) (hnopure : ∀ r : ℕ, 1 ≤ r → List.replicate r a ∉ X) :
    List.replicate (2 * k - 1) a ∉ Fact (WordMonoid (X : Set (List A))) := by
  have hk_pos : 1 ≤ k := by
    obtain ⟨x₀, hx₀⟩ := hX
    have hx₀_pos : 1 ≤ x₀.length := List.length_pos_iff.mpr (hne x₀ hx₀)
    exact le_trans hx₀_pos (hheight x₀ hx₀)
  rintro ⟨p, s, ws, hws, hflat⟩
  have hmain : ∀ (zs : List (List A)) (p' : List A),
      (∀ x ∈ zs, x ∈ X) → zs.flatten = p' ++ List.replicate (2 * k - 1) a ++ s → False := by
    intro zs
    induction zs with
    | nil =>
      intro p' _ hnil
      have hlen := congrArg List.length hnil
      simp only [List.flatten_nil, List.length_nil, List.length_append, List.length_replicate] at hlen
      omega
    | cons x xs ih =>
      intro p' hzs hcons
      have hxX : x ∈ X := hzs x (by simp)
      have hxne : x ≠ [] := hne x hxX
      have hxk : x.length ≤ k := hheight x hxX
      simp only [List.flatten_cons, List.append_assoc] at hcons
      by_cases hpx : x.length ≤ p'.length
      · obtain ⟨p'', hp''⟩ : ∃ p'', p' = x ++ p'' := by
          rcases List.append_eq_append_iff.mp hcons with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
          · exact ⟨c, hc1⟩
          · have hlen := congrArg List.length hc1
            simp only [List.length_append] at hlen
            have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hc0
            exact ⟨[], by simpa using hc1.symm⟩
        have hcons' : xs.flatten = p'' ++ List.replicate (2 * k - 1) a ++ s := by
          rw [hp'', List.append_assoc] at hcons
          simpa [List.append_assoc] using List.append_cancel_left hcons
        exact ih p'' (fun y hy => hzs y (by simp [hy])) hcons'
      · have hpx_lt : p'.length < x.length := Nat.lt_of_not_le hpx
        obtain ⟨x_rem, hx_rem⟩ : ∃ x_rem, x = p' ++ x_rem := by
          rcases List.append_eq_append_iff.mp hcons with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
          · have hlen := congrArg List.length hc1
            simp only [List.length_append] at hlen
            omega
          · exact ⟨c, hc1⟩
        have hcons' : x_rem ++ xs.flatten = List.replicate (2 * k - 1) a ++ s := by
          rw [hx_rem, List.append_assoc] at hcons
          exact List.append_cancel_left hcons
        have hxrem_le : x_rem.length ≤ 2 * k - 1 := by
          have := congrArg List.length hx_rem
          simp only [List.length_append] at this
          omega
        obtain ⟨u_rem, hu_rem⟩ : ∃ u_rem, List.replicate (2 * k - 1) a = x_rem ++ u_rem := by
          rcases List.append_eq_append_iff.mp hcons' with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
          · exact ⟨c, hc1⟩
          · have hlen := congrArg List.length hc1
            simp only [List.length_append, List.length_replicate] at hlen
            have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hc0
            exact ⟨[], by simpa using hc1.symm⟩
        by_cases hp0 : p' = []
        · subst hp0
          simp only [List.nil_append] at hx_rem
          subst hx_rem
          have hxrep : x = List.replicate x.length a := by
            have := congrArg (List.take x.length) hu_rem
            simpa [List.take_left, List.take_replicate, Nat.min_eq_left hxrem_le] using this.symm
          have hxpos : 1 ≤ x.length := List.length_pos_iff.mpr hxne
          exact hnopure x.length hxpos (hxrep ▸ hxX)
        · have hp_pos : 1 ≤ p'.length := List.length_pos_iff.mpr hp0
          have hxrem_le_k1 : x_rem.length ≤ k - 1 := by
            have := congrArg List.length hx_rem
            simp only [List.length_append] at this
            omega
          have hurem_eq : u_rem = List.replicate (2 * k - 1 - x_rem.length) a := by
            have := congrArg (List.drop x_rem.length) hu_rem
            simpa [List.drop_left, List.drop_replicate] using this.symm
          have hxs_eq : xs.flatten = u_rem ++ s := by
            rw [hu_rem, List.append_assoc] at hcons'
            exact List.append_cancel_left hcons'
          cases xs with
          | nil =>
            have hlen := congrArg List.length hxs_eq
            simp only [List.flatten_nil, List.length_nil, List.length_append,
              hurem_eq, List.length_replicate] at hlen
            omega
          | cons y ys =>
            have hyX : y ∈ X := hzs y (by simp)
            have hyne : y ≠ [] := hne y hyX
            have hyk : y.length ≤ k := hheight y hyX
            have hy_le_urem : y.length ≤ u_rem.length := by
              rw [hurem_eq, List.length_replicate]
              omega
            simp only [List.flatten_cons] at hxs_eq
            obtain ⟨u', hu'⟩ : ∃ u', u_rem = y ++ u' := by
              rcases List.append_eq_append_iff.mp hxs_eq with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
              · exact ⟨c, hc1⟩
              · have hlen := congrArg List.length hc1
                simp only [List.length_append] at hlen
                have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hc0
                exact ⟨[], by simpa using hc1.symm⟩
            have hyrep : y = List.replicate y.length a := by
              have htake := congrArg (List.take y.length) hu'
              rw [hurem_eq, List.take_replicate, List.take_left] at htake
              have hmin : min y.length (2 * k - 1 - x_rem.length) = y.length :=
                Nat.min_eq_left (by rw [hurem_eq, List.length_replicate] at hy_le_urem; exact hy_le_urem)
              rw [hmin] at htake
              exact htake.symm
            exact hnopure y.length (List.length_pos_iff.mpr hyne) (hyrep ▸ hyX)
  exact hmain ws p (fun x hx => Finset.mem_coe.mp (hws x hx)) hflat

theorem exists_unique_pure_codeword {A : Type*} (X : Finset (List A))
    (hcode : IsCode (X : Set (List A))) (a : A)
    (hex : ∃ r : ℕ, 1 ≤ r ∧ List.replicate r a ∈ X) :
    ∃ r : ℕ, 1 ≤ r ∧ List.replicate r a ∈ X ∧
      ∀ r' : ℕ, 1 ≤ r' → List.replicate r' a ∈ X → r' = r := by
  obtain ⟨r, hr, ha⟩ := hex
  refine ⟨r, hr, ha, ?_⟩
  intro r' hr' ha'
  have hflat_rep : ∀ m n : ℕ,
      (List.replicate m (List.replicate n a)).flatten = List.replicate (m * n) a := by
    intro m n
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
  have h1 : ∀ x ∈ List.replicate r' (List.replicate r a), x ∈ (X : Set (List A)) := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact Finset.mem_coe.mpr ha
  have h2 : ∀ x ∈ List.replicate r (List.replicate r' a), x ∈ (X : Set (List A)) := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact Finset.mem_coe.mpr ha'
  have heq_flat : (List.replicate r' (List.replicate r a)).flatten =
      (List.replicate r (List.replicate r' a)).flatten := by
    rw [hflat_rep r' r, hflat_rep r r', Nat.mul_comm]
  have hlist := hcode.unique h1 h2 heq_flat
  have hlen := congrArg List.length hlist
  simpa using hlen

/-- A transition from phase `p` to phase `q` on the `a^r` cycle while reading `w`:
`ws.flatten = a^p ++ w ++ a^((r - q) % r)`, starting inside `a^r` if `p ≠ 0` and ending
inside `a^r` if `q ≠ 0`. -/
def PureTransition {A : Type*} (X : Set (List A)) (a : A) (r : ℕ)
    (w : List A) (p q : Fin r) : Prop :=
  ∃ ws : List (List A),
    (∀ x ∈ ws, x ∈ X) ∧
    ws.flatten = List.replicate p.val a ++ w ++ List.replicate ((r - q.val) % r) a ∧
    (p.val ≠ 0 → ws.head? = some (List.replicate r a)) ∧
    (q.val ≠ 0 → ws.getLast? = some (List.replicate r a))

/-- Any cut in `ws.flatten` flanked on both sides by `a^(k-1)` (`HasMaxHeight ↑X k`) lies on
the pure `a^r` cycle (phase `0` at a codeword boundary, or `0 < p < r` inside `a^r ∈ ws`), and
the slice between any two such cuts realizes `PureTransition`. -/
theorem pureCut_on_cycle {A : Type*} (X : Finset (List A))
    {k : ℕ} (hheight : HasMaxHeight (X : Set (List A)) k)
    (hcode : IsCode (X : Set (List A)))
    (a : A) {r : ℕ} (hr : 1 ≤ r) (ha : List.replicate r a ∈ X)
    (ws : List (List A)) (hws : ∀ x ∈ ws, x ∈ (X : Set (List A)))
    (w : List A) (p_ctx s_ctx : List A)
    (hleft : List.replicate (k - 1) a <:+ p_ctx)
    (hmid_suf : List.replicate (k - 1) a <:+ w)
    (hmid_pref : List.replicate (k - 1) a <+: w)
    (hright : List.replicate (k - 1) a <+: s_ctx)
    (heq : ws.flatten = p_ctx ++ w ++ s_ctx) :
    ∃ p q : Fin r, PureTransition (X : Set (List A)) a r w p q := by
  have huniq := exists_unique_pure_codeword X hcode a ⟨r, hr, Finset.mem_coe.mpr ha⟩
  rcases huniq with ⟨r₀, _, _, hr₀_uniq⟩
  have hr_eq : r = r₀ := hr₀_uniq r hr (Finset.mem_coe.mpr ha)
  have hsplit : ∀ (zs : List (List A)) (U V : List A),
      (∀ x ∈ zs, x ∈ (X : Set (List A))) → zs.flatten = U ++ V →
      (∃ pref suf : List (List A), zs = pref ++ suf ∧ pref.flatten = U ∧ suf.flatten = V) ∨
      (∃ (pref suf : List (List A)) (x x_l x_r : List A),
        zs = pref ++ [x] ++ suf ∧ x = x_l ++ x_r ∧ x_l ≠ [] ∧ x_r ≠ [] ∧
        pref.flatten ++ x_l = U ∧ x_r ++ suf.flatten = V) := by
    intro zs
    induction zs with
    | nil =>
      intro U V _ hnil
      simp only [List.flatten_nil] at hnil
      have hU : U = [] := (List.append_eq_nil_iff.mp hnil.symm).1
      have hV : V = [] := (List.append_eq_nil_iff.mp hnil.symm).2
      left
      exact ⟨[], [], rfl, by simp [hU], by simp [hV]⟩
    | cons x xs ih =>
      intro U V hzs hcons
      simp only [List.flatten_cons] at hcons
      by_cases hxU : x.length ≤ U.length
      · obtain ⟨U', hU'⟩ : ∃ U', U = x ++ U' := by
          rcases List.append_eq_append_iff.mp hcons with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
          · exact ⟨c, hc1⟩
          · have hlen := congrArg List.length hc1
            simp only [List.length_append] at hlen
            have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hc0
            exact ⟨[], by simpa using hc1.symm⟩
        have hcons' : xs.flatten = U' ++ V := by
          rw [hU', List.append_assoc] at hcons
          exact List.append_cancel_left hcons
        rcases ih U' V (fun y hy => hzs y (by simp [hy])) hcons' with
          ⟨pref, suf, rfl, hpref, hsuf⟩ | ⟨pref, suf, y, y_l, y_r, rfl, hy, hyl, hyr, hpref, hsuf⟩
        · left
          exact ⟨x :: pref, suf, rfl, by simp [hU', hpref], hsuf⟩
        · right
          exact ⟨x :: pref, suf, y, y_l, y_r, rfl, hy, hyl, hyr,
            by simp [hU', hpref, List.append_assoc], hsuf⟩
      · have hUx : U.length < x.length := Nat.lt_of_not_le hxU
        obtain ⟨x_r, hx_r⟩ : ∃ x_r, x = U ++ x_r := by
          rcases List.append_eq_append_iff.mp hcons with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
          · have hlen := congrArg List.length hc1
            simp only [List.length_append] at hlen
            omega
          · exact ⟨c, hc1⟩
        have hxsV : x_r ++ xs.flatten = V := by
          rw [hx_r, List.append_assoc] at hcons
          exact List.append_cancel_left hcons
        by_cases hU0 : U = []
        · subst hU0
          left
          exact ⟨[], x :: xs, rfl, rfl, by simpa using hcons⟩
        · right
          have hxr0 : x_r ≠ [] := by
            intro hnil
            rw [hnil, List.append_nil] at hx_r
            rw [hx_r] at hUx
            omega
          exact ⟨[], xs, x, U, x_r, rfl, hx_r, hU0, hxr0, by simp, hxsV⟩
  have hpure_of_cross : ∀ {x x_l x_r U V : List A},
      x ∈ (X : Set (List A)) → x = x_l ++ x_r → x_l ≠ [] → x_r ≠ [] →
      x_l <:+ U → x_r <+: V →
      List.replicate (k - 1) a <:+ U → List.replicate (k - 1) a <+: V →
      x = List.replicate r a ∧ x_l = List.replicate x_l.length a ∧
        x_r = List.replicate x_r.length a ∧ 1 ≤ x_l.length ∧ x_l.length < r := by
    intro x x_l x_r U V hxX hx hxlnil hxrnil hxl_suf hxr_pref hU_suf hV_pref
    have hxk : x.length ≤ k := hheight x hxX
    have hxl_pos : 1 ≤ x_l.length := List.length_pos_iff.mpr hxlnil
    have hxr_pos : 1 ≤ x_r.length := List.length_pos_iff.mpr hxrnil
    have hlen_x : x.length = x_l.length + x_r.length := by rw [hx, List.length_append]
    have hxl_le : x_l.length ≤ k - 1 := by omega
    have hxr_le : x_r.length ≤ k - 1 := by omega
    have hxl_rep : x_l = List.replicate x_l.length a := by
      rcases hxl_suf with ⟨u₁, hu₁⟩
      rcases hU_suf with ⟨u₂, hu₂⟩
      have heq_U : u₁ ++ x_l = u₂ ++ List.replicate (k - 1) a := hu₁.trans hu₂.symm
      have hlen_U := congrArg List.length heq_U
      simp only [List.length_append, List.length_replicate] at hlen_U
      have hdrop := congrArg (List.drop u₁.length) heq_U
      rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append, List.drop_replicate] at hdrop
      have hsub : k - 1 - (u₁.length - u₂.length) = x_l.length := by omega
      rw [hsub] at hdrop
      exact hdrop
    have hxr_rep : x_r = List.replicate x_r.length a := by
      rcases hxr_pref with ⟨v₁, hv₁⟩
      rcases hV_pref with ⟨v₂, hv₂⟩
      have heq_V : x_r ++ v₁ = List.replicate (k - 1) a ++ v₂ := hv₁.trans hv₂.symm
      have htake := congrArg (List.take x_r.length) heq_V
      rw [List.take_left, List.take_append_of_le_length (by simp [hxr_le]), List.take_replicate,
        Nat.min_eq_left hxr_le] at htake
      exact htake
    have hx_rep : x = List.replicate x.length a := by
      conv_lhs => rw [hx, hxl_rep, hxr_rep, ← List.replicate_add, ← hlen_x]
    have hx_r : x.length = r := by
      have hxX' : List.replicate x.length a ∈ X := by
        rw [← hx_rep]
        exact Finset.mem_coe.mp hxX
      have := hr₀_uniq x.length (by omega) hxX'
      omega
    refine ⟨by rw [hx_rep, hx_r], hxl_rep, hxr_rep, hxl_pos, by omega⟩
  have hV1 : List.replicate (k - 1) a <+: w ++ s_ctx := by
    rcases hmid_pref with ⟨u, hu⟩
    exact ⟨u ++ s_ctx, by rw [← List.append_assoc, hu]⟩
  have heq1 : ws.flatten = p_ctx ++ (w ++ s_ctx) := by simpa [List.append_assoc] using heq
  -- Extract `p : Fin r` and `rem₁ : List (List A)`
  have hcut1 : ∃ (p : Fin r) (rem₁ : List (List A)),
      (∀ x ∈ rem₁, x ∈ (X : Set (List A))) ∧
      rem₁.flatten = List.replicate p.val a ++ w ++ s_ctx ∧
      (p.val ≠ 0 → rem₁.head? = some (List.replicate r a)) := by
    rcases hsplit ws p_ctx (w ++ s_ctx) hws heq1 with
      ⟨pref, suf, rfl, _, hsuf⟩ | ⟨pref, suf, x, x_l, x_r, rfl, hx, hxl, hxr, hpref, hsuf⟩
    · refine ⟨⟨0, hr⟩, suf, fun y hy => hws y (by simp [hy]), ?_, fun h => absurd rfl h⟩
      simpa [List.append_assoc] using hsuf
    · have hxX : x ∈ (X : Set (List A)) := hws x (by simp)
      have hxl_suf : x_l <:+ p_ctx := ⟨pref.flatten, hpref⟩
      have hxr_pref : x_r <+: w ++ s_ctx := ⟨suf.flatten, hsuf⟩
      obtain ⟨hx_eq, hxl_rep, _, hxl_pos, hxl_lt⟩ :=
        hpure_of_cross hxX hx hxl hxr hxl_suf hxr_pref hleft hV1
      refine ⟨⟨x_l.length, hxl_lt⟩, x :: suf, fun y hy => hws y (by simp [hy]), ?_, ?_⟩
      · simp only [List.flatten_cons]
        conv_lhs => rw [hx, List.append_assoc, hsuf]
        simp [List.append_assoc, ← hxl_rep]
      · intro _
        simp [hx_eq]
  rcases hcut1 with ⟨p, rem₁, hrem₁, hrem₁_flat, hrem₁_head⟩
  have hU2 : List.replicate (k - 1) a <:+ List.replicate p.val a ++ w := by
    rcases hmid_suf with ⟨u, hu⟩
    exact ⟨List.replicate p.val a ++ u, by rw [List.append_assoc, hu]⟩
  have hrem₁_flat' : rem₁.flatten = (List.replicate p.val a ++ w) ++ s_ctx := by
    simpa [List.append_assoc] using hrem₁_flat
  rcases hsplit rem₁ (List.replicate p.val a ++ w) s_ctx hrem₁ hrem₁_flat' with
    ⟨mid, suf, hrem_eq, hmid_flat, _⟩ |
    ⟨mid, suf, y, y_l, y_r, hrem_eq, hy, hyl, hyr, hmid_flat, hsuf_flat⟩
  · refine ⟨p, ⟨0, hr⟩, mid, fun z hz => hrem₁ z (by rw [hrem_eq]; simp [hz]), ?_, ?_, ?_⟩
    · simp [hmid_flat]
    · intro hp0
      have hmid_ne : mid ≠ [] := by
        intro hnil
        rw [hnil, List.flatten_nil] at hmid_flat
        have := congrArg List.length hmid_flat
        simp only [List.length_nil, List.length_append, List.length_replicate] at this
        omega
      have hhead := hrem₁_head hp0
      rw [hrem_eq] at hhead
      cases mid with
      | nil => exact absurd rfl hmid_ne
      | cons m ms => simpa using hhead
    · intro h0
      exact absurd rfl h0
  · have hyX : y ∈ (X : Set (List A)) := hrem₁ y (by rw [hrem_eq]; simp)
    have hyl_suf : y_l <:+ List.replicate p.val a ++ w := ⟨mid.flatten, hmid_flat⟩
    have hyr_pref : y_r <+: s_ctx := ⟨suf.flatten, hsuf_flat⟩
    obtain ⟨hy_eq, _, hyr_rep, hyl_pos, hyl_lt⟩ :=
      hpure_of_cross hyX hy hyl hyr hyl_suf hyr_pref hU2 hright
    have hyr_len : y_r.length = (r - y_l.length) % r := by
      have h1 : y.length = y_l.length + y_r.length := by rw [hy, List.length_append]
      have h2 : y.length = r := by rw [hy_eq, List.length_replicate]
      have h3 : y_r.length = r - y_l.length := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]
    refine ⟨p, ⟨y_l.length, hyl_lt⟩, mid ++ [y],
      fun z hz => hrem₁ z (by rw [hrem_eq]; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto),
      ?_, ?_, ?_⟩
    · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      calc
        mid.flatten ++ y = mid.flatten ++ (y_l ++ y_r) := by rw [hy]
        _ = (mid.flatten ++ y_l) ++ y_r := (List.append_assoc _ _ _).symm
        _ = List.replicate p.val a ++ w ++ y_r := by rw [hmid_flat]
        _ = List.replicate p.val a ++ w ++ List.replicate ((r - y_l.length) % r) a := by
          rw [hyr_rep, hyr_len]
    · intro hp0
      have hhead := hrem₁_head hp0
      rw [hrem_eq, List.append_assoc] at hhead
      cases mid with
      | nil => simpa using hhead
      | cons m ms => simpa using hhead
    · intro _
      simp [hy_eq]

/-- **Uniqueness of `PureTransition` targets** (`\label{sec:palette}`, lines 529–538):
Under finite deciphering delay `d`, from each phase `p : Fin r` and word `w : List A`,
there is at most one `q : Fin r` with `PureTransition ↑X a r w p q`. -/
theorem pureTransition_unique_target {A : Type*} (X : Finset (List A))
    {d : ℕ} (hdelay : HasDecipheringDelay (X : Set (List A)) d)
    (hX : X.Nonempty)
    (a : A) {r : ℕ} (hr : 1 ≤ r) (ha : List.replicate r a ∈ X)
    (w : List A) (p q₁ q₂ : Fin r)
    (h₁ : PureTransition (X : Set (List A)) a r w p q₁)
    (h₂ : PureTransition (X : Set (List A)) a r w p q₂) : q₁ = q₂ := by
  rcases h₁ with ⟨ws₁, hws₁, hflat₁, _, _⟩
  rcases h₂ with ⟨ws₂, hws₂, hflat₂, _, _⟩
  have hcode : IsCode (X : Set (List A)) := hasDecipheringDelay_isCode hX hdelay
  have huniq := exists_unique_pure_codeword X hcode a ⟨r, hr, Finset.mem_coe.mpr ha⟩
  rcases huniq with ⟨r₀, _, _, hr₀_uniq⟩
  have hr_eq : r = r₀ := hr₀_uniq r hr (Finset.mem_coe.mpr ha)
  let c := List.replicate r a
  let N := ws₁.length + ws₂.length + d + 2
  let pad := List.replicate N c
  let zs₁ := ws₁ ++ pad
  let zs₂ := ws₂ ++ pad
  have hzs₁_mem : ∀ x ∈ zs₁, x ∈ (X : Set (List A)) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hws₁ x hx
    · rw [(List.mem_replicate.mp hx).2]
      exact Finset.mem_coe.mpr ha
  have hzs₂_mem : ∀ x ∈ zs₂, x ∈ (X : Set (List A)) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hws₂ x hx
    · rw [(List.mem_replicate.mp hx).2]
      exact Finset.mem_coe.mpr ha
  have hpad_flat : pad.flatten = List.replicate (N * r) a := by
    dsimp [pad, c]
    induction N with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
  have hzs₁_flat : zs₁.flatten =
      List.replicate p.val a ++ w ++ List.replicate ((r - q₁.val) % r + N * r) a := by
    simp only [zs₁, List.flatten_append, hflat₁, hpad_flat, List.append_assoc, List.replicate_add]
  have hzs₂_flat : zs₂.flatten =
      List.replicate p.val a ++ w ++ List.replicate ((r - q₂.val) % r + N * r) a := by
    simp only [zs₂, List.flatten_append, hflat₂, hpad_flat, List.append_assoc, List.replicate_add]
  have hmod_lt₁ : (r - q₁.val) % r < r := Nat.mod_lt _ hr
  have hmod_lt₂ : (r - q₂.val) % r < r := Nat.mod_lt _ hr
  have hzs_eq : zs₁ = zs₂ := by
    by_contra hne
    -- Peel common prefix of `zs₁` and `zs₂`
    have hpeel : ∀ (u₁ u₂ : List (List A)),
        (∀ x ∈ u₁, x ∈ (X : Set (List A))) → (∀ x ∈ u₂, x ∈ (X : Set (List A))) →
        u₁ ≠ u₂ →
        (∃ m < r, u₁.flatten ++ List.replicate m a = u₂.flatten ∨
                 u₂.flatten ++ List.replicate m a = u₁.flatten) →
        (∃ (common rem₁ rem₂ : List (List A)) (x₁ x₂ : List A),
          u₁ = common ++ x₁ :: rem₁ ∧ u₂ = common ++ x₂ :: rem₂ ∧ x₁ ≠ x₂) ∨
        (∃ (y : List A) (rem : List (List A)),
          (u₂ = u₁ ++ y :: rem ∨ u₁ = u₂ ++ y :: rem) ∧ y ∈ (X : Set (List A)) ∧
          ∃ m < r, (y :: rem).flatten = List.replicate m a) := by
      intro u₁
      induction u₁ with
      | nil =>
        intro u₂ hu₁ hu₂ hne_u hflat_u
        cases u₂ with
        | nil => exact absurd rfl hne_u
        | cons y rem =>
          right
          refine ⟨y, rem, Or.inl rfl, hu₂ y (by simp), ?_⟩
          rcases hflat_u with ⟨m, hm, h1 | h2⟩
          · exact ⟨m, hm, by simpa using h1.symm⟩
          · have hlen := congrArg List.length h2
            rw [List.length_append, List.flatten_cons, List.length_append, List.flatten_nil,
              List.length_nil] at hlen
            have hy_ne : y ≠ [] := hdelay.1 y (hu₂ y (by simp))
            have hy_pos : 1 ≤ y.length := List.length_pos_iff.mpr hy_ne
            omega
      | cons x₁ u₁' ih =>
        intro u₂ hu₁ hu₂ hne_u hflat_u
        cases u₂ with
        | nil =>
          right
          refine ⟨x₁, u₁', Or.inr rfl, hu₁ x₁ (by simp), ?_⟩
          rcases hflat_u with ⟨m, hm, h1 | h2⟩
          · have hlen := congrArg List.length h1
            rw [List.length_append, List.flatten_cons, List.length_append, List.flatten_nil,
              List.length_nil] at hlen
            have hx_ne : x₁ ≠ [] := hdelay.1 x₁ (hu₁ x₁ (by simp))
            have hx_pos : 1 ≤ x₁.length := List.length_pos_iff.mpr hx_ne
            omega
          · exact ⟨m, hm, by simpa using h2.symm⟩
        | cons x₂ u₂' =>
          by_cases hx : x₁ = x₂
          · subst hx
            have hne' : u₁' ≠ u₂' := fun h => hne_u (congrArg (x₁ :: ·) h)
            have hflat' : ∃ m < r, u₁'.flatten ++ List.replicate m a = u₂'.flatten ∨
                u₂'.flatten ++ List.replicate m a = u₁'.flatten := by
              rcases hflat_u with ⟨m, hm, h1 | h2⟩
              · refine ⟨m, hm, Or.inl ?_⟩
                simp only [List.flatten_cons, List.append_assoc] at h1
                exact List.append_cancel_left h1
              · refine ⟨m, hm, Or.inr ?_⟩
                simp only [List.flatten_cons, List.append_assoc] at h2
                exact List.append_cancel_left h2
            rcases ih u₂' (fun y hy => hu₁ y (by simp [hy])) (fun y hy => hu₂ y (by simp [hy]))
                hne' hflat' with
              ⟨common, rem₁, rem₂, y₁, y₂, h1, h2, hy⟩ |
              ⟨y, rem, hord, hyX, hm⟩
            · left
              exact ⟨x₁ :: common, rem₁, rem₂, y₁, y₂, by simp [h1], by simp [h2], hy⟩
            · right
              refine ⟨y, rem, ?_, hyX, hm⟩
              rcases hord with hord | hord
              · exact Or.inl (by simp [hord])
              · exact Or.inr (by simp [hord])
          · left
            exact ⟨[], u₁', u₂', x₁, x₂, rfl, rfl, hx⟩
    have hflat_rel : ∃ m < r, zs₁.flatten ++ List.replicate m a = zs₂.flatten ∨
        zs₂.flatten ++ List.replicate m a = zs₁.flatten := by
      rcases le_total ((r - q₁.val) % r) ((r - q₂.val) % r) with hle | hle
      · refine ⟨(r - q₂.val) % r - (r - q₁.val) % r, by omega, Or.inl ?_⟩
        rw [hzs₁_flat, hzs₂_flat, List.append_assoc, ← List.replicate_add]
        congr 2
        omega
      · refine ⟨(r - q₁.val) % r - (r - q₂.val) % r, by omega, Or.inr ?_⟩
        rw [hzs₁_flat, hzs₂_flat, List.append_assoc, ← List.replicate_add]
        congr 2
        omega
    rcases hpeel zs₁ zs₂ hzs₁_mem hzs₂_mem hne hflat_rel with
      ⟨common, rem₁, rem₂, x₁, x₂, hzs₁_eq, hzs₂_eq, hx₁₂⟩ |
      ⟨y, rem, _, hyX, m, hm_lt, hflat_rem⟩
    · have hcommon_lt : common.length < ws₁.length + ws₂.length := by
        by_contra hge
        have hge1 : ws₁.length ≤ common.length := by omega
        have hge2 : ws₂.length ≤ common.length := by omega
        have hx1_c : x₁ = c := by
          have h1 : zs₁[common.length]'(by rw [hzs₁_eq]; simp) = x₁ := by
            simp [hzs₁_eq]
          have h2 : zs₁[common.length]'(by rw [hzs₁_eq]; simp) =
              pad[common.length - ws₁.length]'(by
                have : common.length < zs₁.length := by rw [hzs₁_eq]; simp
                dsimp [zs₁] at this
                rw [List.length_append] at this
                omega) := by
            dsimp [zs₁]
            exact List.getElem_append_right hge1
          rw [← h1, h2]
          simp [pad]
        have hx2_c : x₂ = c := by
          have h1 : zs₂[common.length]'(by rw [hzs₂_eq]; simp) = x₂ := by
            simp [hzs₂_eq]
          have h2 : zs₂[common.length]'(by rw [hzs₂_eq]; simp) =
              pad[common.length - ws₂.length]'(by
                have : common.length < zs₂.length := by rw [hzs₂_eq]; simp
                dsimp [zs₂] at this
                rw [List.length_append] at this
                omega) := by
            dsimp [zs₂]
            exact List.getElem_append_right hge2
          rw [← h1, h2]
          simp [pad]
        exact hx₁₂ (hx1_c.trans hx2_c.symm)
      have hrem₁_ge : d ≤ rem₁.length := by
        have hlen1 : zs₁.length = common.length + 1 + rem₁.length := by
          rw [hzs₁_eq]; simp; omega
        have hlen1' : zs₁.length = ws₁.length + N := by simp [zs₁, pad]
        omega
      have hrem₂_ge : d ≤ rem₂.length := by
        have hlen2 : zs₂.length = common.length + 1 + rem₂.length := by
          rw [hzs₂_eq]; simp; omega
        have hlen2' : zs₂.length = ws₂.length + N := by simp [zs₂, pad]
        omega
      have hx₁_mem : x₁ ∈ (X : Set (List A)) := hzs₁_mem x₁ (by rw [hzs₁_eq]; simp)
      have hx₂_mem : x₂ ∈ (X : Set (List A)) := hzs₂_mem x₂ (by rw [hzs₂_eq]; simp)
      have hrem₁_mem : ∀ z ∈ rem₁, z ∈ (X : Set (List A)) :=
        fun z hz => hzs₁_mem z (by rw [hzs₁_eq]; simp [hz])
      have hrem₂_mem : ∀ z ∈ rem₂, z ∈ (X : Set (List A)) :=
        fun z hz => hzs₂_mem z (by rw [hzs₂_eq]; simp [hz])
      rcases hflat_rel with ⟨m, hm_lt, h1 | h2⟩
      · rw [hzs₁_eq, hzs₂_eq] at h1
        simp only [List.flatten_append, List.flatten_cons, List.append_assoc] at h1
        have h1' := List.append_cancel_left h1
        have htake_len : (rem₁.take d).length = d := by simp [hrem₁_ge]
        have htake_mem : ∀ z ∈ rem₁.take d, z ∈ (X : Set (List A)) :=
          fun z hz => hrem₁_mem z (List.mem_of_mem_take hz)
        have hsplit1 : rem₁.flatten = (rem₁.take d).flatten ++ (rem₁.drop d).flatten := by
          conv_lhs => rw [← List.take_append_drop d rem₁, List.flatten_append]
        rw [hsplit1] at h1'
        exact hdelay.2 x₁ hx₁_mem x₂ hx₂_mem hx₁₂ (rem₁.take d) htake_len htake_mem
          ((rem₁.drop d).flatten ++ List.replicate m a) rem₂ hrem₂_mem
          (by simpa [List.append_assoc] using h1')
      · rw [hzs₁_eq, hzs₂_eq] at h2
        simp only [List.flatten_append, List.flatten_cons, List.append_assoc] at h2
        have h2' := List.append_cancel_left h2
        have htake_len : (rem₂.take d).length = d := by simp [hrem₂_ge]
        have htake_mem : ∀ z ∈ rem₂.take d, z ∈ (X : Set (List A)) :=
          fun z hz => hrem₂_mem z (List.mem_of_mem_take hz)
        have hsplit2 : rem₂.flatten = (rem₂.take d).flatten ++ (rem₂.drop d).flatten := by
          conv_lhs => rw [← List.take_append_drop d rem₂, List.flatten_append]
        rw [hsplit2] at h2'
        exact hdelay.2 x₂ hx₂_mem x₁ hx₁_mem hx₁₂.symm (rem₂.take d) htake_len htake_mem
          ((rem₂.drop d).flatten ++ List.replicate m a) rem₁ hrem₁_mem
          (by simpa [List.append_assoc] using h2')
    · have hy_ne : y ≠ [] := hdelay.1 y hyX
      have hy_pos : 1 ≤ y.length := List.length_pos_iff.mpr hy_ne
      have hy_pref : ∃ s, y ++ s = List.replicate m a := ⟨rem.flatten, by simpa using hflat_rem⟩
      rcases hy_pref with ⟨s, hs⟩
      have hy_le : y.length ≤ m := by
        have := congrArg List.length hs
        simp only [List.length_append, List.length_replicate] at this
        omega
      have hy_rep : y = List.replicate y.length a := by
        have htake := congrArg (List.take y.length) hs
        rw [List.take_left, List.take_replicate, Nat.min_eq_left hy_le] at htake
        exact htake
      have hy_r := hr₀_uniq y.length hy_pos (by rw [← hy_rep]; exact Finset.mem_coe.mp hyX)
      omega
  have hws_eq : ws₁ = ws₂ := List.append_cancel_right hzs_eq
  rw [hws_eq] at hflat₁
  have heq_rem : List.replicate ((r - q₁.val) % r) a = List.replicate ((r - q₂.val) % r) a := by
    have := hflat₁.symm.trans hflat₂
    rw [List.append_assoc, List.append_assoc] at this
    exact List.append_cancel_left (List.append_cancel_left this)
  have hlen_rem : (r - q₁.val) % r = (r - q₂.val) % r := by
    have := congrArg List.length heq_rem
    simpa using this
  ext
  by_cases hq₁ : q₁.val = 0 <;> by_cases hq₂ : q₂.val = 0
  · omega
  · have : (r - q₁.val) % r = 0 := by simp [hq₁]
    have : (r - q₂.val) % r = r - q₂.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have : (r - q₂.val) % r = 0 := by simp [hq₂]
    have : (r - q₁.val) % r = r - q₁.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (r - q₁.val) % r = r - q₁.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (r - q₂.val) % r = r - q₂.val := Nat.mod_eq_of_lt (by omega)
    omega

/-- The partial phase-transition function `f : Fin r → Option (Fin r)` induced by `w`. -/
noncomputable def pureWordFunc {A : Type*} (X : Set (List A)) (a : A) (r : ℕ)
    (w : List A) (p : Fin r) : Option (Fin r) :=
  letI := Classical.propDecidable
  if h : ∃ q : Fin r, PureTransition X a r w p q then some (Classical.choose h) else none

theorem pureWordFunc_eq_some_iff {A : Type*} (X : Finset (List A))
    {d : ℕ} (hdelay : HasDecipheringDelay (X : Set (List A)) d) (hX : X.Nonempty)
    (a : A) {r : ℕ} (hr : 1 ≤ r) (ha : List.replicate r a ∈ X)
    (w : List A) (p q : Fin r) :
    pureWordFunc (X : Set (List A)) a r w p = some q ↔
      PureTransition (X : Set (List A)) a r w p q := by
  classical
  dsimp [pureWordFunc]
  split_ifs with h
  · constructor
    · intro hsome
      injection hsome with hchoose
      rw [← hchoose]
      exact Classical.choose_spec h
    · intro hpq
      congr 1
      exact pureTransition_unique_target X hdelay hX a hr ha w p (Classical.choose h) q
        (Classical.choose_spec h) hpq
  · constructor
    · intro hnone
      simp at hnone
    · intro hpq
      exact absurd ⟨q, hpq⟩ h

/-- **Forced hole** (`\label{sec:palette}`, lines 540–552):
For `U = a^(k-1) ++ t ++ a^(k-1)` with `t ∈ X^d A^+ \ Pref(X*)`, every phase `p : Fin r`
satisfying `(p.val + (k - 1)) % r = 0` is outside the domain of `f = pureWordFunc ↑X a r U`. -/
theorem pureWordFunc_hole_of_add_b_dvd {A : Type*} (X : Finset (List A))
    {d : ℕ} (hdelay : HasDecipheringDelay (X : Set (List A)) d)
    (a : A) {k r : ℕ} (hr : 1 ≤ r) (ha : List.replicate r a ∈ X)
    (t : List A) (ht : IsRightUncompletable (X : Set (List A)) d t)
    (p : Fin r) (hp : (p.val + (k - 1)) % r = 0) :
    pureWordFunc (X : Set (List A)) a r
      (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a) p = none := by
  have hX : X.Nonempty := ⟨List.replicate r a, ha⟩
  rcases ht with ⟨⟨_, ⟨xs_t, hxs_len, hxs_mem, rfl⟩, r_t, _, ht_eq⟩, ht_notpref⟩
  by_contra hne
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
  have htrans : PureTransition (X : Set (List A)) a r
      (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a) p q :=
    (pureWordFunc_eq_some_iff X hdelay hX a hr ha _ p q).mp hq
  rcases htrans with ⟨ws, hws, hflat, _, _⟩
  let m := (p.val + (k - 1)) / r
  have hm_eq : p.val + (k - 1) = m * r := by
    have := Nat.div_add_mod (p.val + (k - 1)) r
    rw [hp, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  let c := List.replicate r a
  have hc_mem : c ∈ (X : Set (List A)) := Finset.mem_coe.mpr ha
  have hflat_m : ∀ n : ℕ, (List.replicate n c).flatten = List.replicate (n * r) a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
  have hws_flat : ws.flatten =
      (List.replicate m c).flatten ++ xs_t.flatten ++ (r_t ++ List.replicate (k - 1 + (r - q.val) % r) a) := by
    rw [hflat, hflat_m, ← hm_eq, ht_eq]
    simp only [List.append_assoc, List.replicate_add]
  have hpeel_m : ∀ (n : ℕ) (zs : List (List A)) (S : List A),
      (∀ x ∈ zs, x ∈ (X : Set (List A))) →
      zs.flatten = (List.replicate n c).flatten ++ xs_t.flatten ++ S →
      ∃ rem : List (List A), zs = List.replicate n c ++ rem := by
    intro n
    induction n with
    | zero =>
      intro zs S _ _
      exact ⟨zs, rfl⟩
    | succ n ih =>
      intro zs S hzs hzs_flat
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.append_assoc] at hzs_flat
      cases zs with
      | nil =>
        have hlen := congrArg List.length hzs_flat
        simp only [List.flatten_nil, List.length_nil, List.length_append, c, List.length_replicate] at hlen
        omega
      | cons x zs' =>
        simp only [List.flatten_cons] at hzs_flat
        have hx_mem : x ∈ (X : Set (List A)) := hzs x (by simp)
        by_cases hxc : x = c
        · subst hxc
          have hzs'_flat : zs'.flatten = (List.replicate n c).flatten ++ xs_t.flatten ++ S := by
            simpa [List.append_assoc] using List.append_cancel_left hzs_flat
          obtain ⟨rem, rfl⟩ := ih zs' S (fun y hy => hzs y (by simp [hy])) hzs'_flat
          exact ⟨rem, by simp [List.replicate_succ]⟩
        · exfalso
          let ys := List.replicate n c ++ xs_t
          have hys_len : d ≤ ys.length := by simp [ys, hxs_len]
          have hys_mem : ∀ y ∈ ys, y ∈ (X : Set (List A)) := by
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · rw [(List.mem_replicate.mp hy).2]; exact hc_mem
            · exact hxs_mem y hy
          have hys_flat : ys.flatten = (List.replicate n c).flatten ++ xs_t.flatten := by
            simp [ys]
          have hsplit : ys.flatten = (ys.take d).flatten ++ (ys.drop d).flatten := by
            conv_lhs => rw [← List.take_append_drop d ys, List.flatten_append]
          have heq_del : c ++ (ys.take d).flatten ++ ((ys.drop d).flatten ++ S) =
              x ++ zs'.flatten := by
            calc
              c ++ (ys.take d).flatten ++ ((ys.drop d).flatten ++ S)
                = c ++ ((ys.take d).flatten ++ (ys.drop d).flatten ++ S) := by
                  simp only [List.append_assoc]
              _ = c ++ (ys.flatten ++ S) := by rw [← hsplit]
              _ = c ++ ((List.replicate n c).flatten ++ (xs_t.flatten ++ S)) := by
                  rw [hys_flat, List.append_assoc]
              _ = x ++ zs'.flatten := hzs_flat.symm
          exact hdelay.2 c hc_mem x hx_mem (Ne.symm hxc) (ys.take d)
            (by simp [hys_len]) (fun y hy => hys_mem y (List.mem_of_mem_take hy))
            ((ys.drop d).flatten ++ S) zs' (fun y hy => hzs y (by simp [hy])) heq_del
  obtain ⟨rem, rfl⟩ := hpeel_m m ws (r_t ++ List.replicate (k - 1 + (r - q.val) % r) a) hws hws_flat
  have hrem_flat : rem.flatten = t ++ List.replicate (k - 1 + (r - q.val) % r) a := by
    have hws_flat' : (List.replicate m c).flatten ++ rem.flatten =
        (List.replicate m c).flatten ++ (t ++ List.replicate (k - 1 + (r - q.val) % r) a) := by
      rw [← List.flatten_append, hflat, hflat_m, ← hm_eq]
      simp only [List.append_assoc, List.replicate_add]
    exact List.append_cancel_left hws_flat'
  have hrem_mem : rem.flatten ∈ WordMonoid (X : Set (List A)) :=
    ⟨rem, fun y hy => hws y (by simp [hy]), rfl⟩
  rw [hrem_flat] at hrem_mem
  exact ht_notpref ⟨List.replicate (k - 1 + (r - q.val) % r) a, hrem_mem⟩

/-- Reading `a^j` between pure phases moves along the `a^r` cycle by `+ j` modulo `r`. -/
theorem pureTransition_replicate_a_iff {A : Type*} (X : Finset (List A))
    (hcode : IsCode (X : Set (List A)))
    (a : A) {r : ℕ} (hr : 1 ≤ r) (ha : List.replicate r a ∈ X)
    (j : ℕ) (p q : Fin r) :
    PureTransition (X : Set (List A)) a r (List.replicate j a) p q ↔
      q = ⟨(p.val + j) % r, Nat.mod_lt _ hr⟩ := by
  have hflat_rep : ∀ m n : ℕ,
      (List.replicate m (List.replicate n a)).flatten = List.replicate (m * n) a := by
    intro m n
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
  constructor
  · rintro ⟨ws, hws, hflat, _, _⟩
    let L := p.val + j + (r - q.val) % r
    have hws_flat : ws.flatten = List.replicate L a := by
      rw [hflat, ← List.replicate_add, ← List.replicate_add]
    have hrep_ws_flat : ∀ m : ℕ,
        (List.replicate m ws).flatten.flatten = List.replicate (m * L) a := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, List.flatten_append, ih, hws_flat,
          ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
    have h1 : ∀ x ∈ (List.replicate r ws).flatten, x ∈ (X : Set (List A)) := by
      intro x hx
      rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
      rw [(List.mem_replicate.mp hl).2] at hxl
      exact hws x hxl
    have h2 : ∀ x ∈ List.replicate L (List.replicate r a), x ∈ (X : Set (List A)) := by
      intro x hx
      rw [(List.mem_replicate.mp hx).2]
      exact Finset.mem_coe.mpr ha
    have heq_list := hcode.unique h1 h2 (by rw [hrep_ws_flat r, hflat_rep, Nat.mul_comm])
    have hlen_rep : ∀ m : ℕ, (List.replicate m ws).flatten.length = m * ws.length := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    have hlen_list := congrArg List.length heq_list
    rw [hlen_rep r, List.length_replicate] at hlen_list
    have hmod0 : L % r = 0 := by
      rw [← hlen_list]
      exact Nat.mul_mod_right r ws.length
    have hq_val : q.val = (p.val + j) % r := by
      by_cases hq0 : q.val = 0
      · have hmod' : (p.val + j) % r = 0 := by
          simpa [L, hq0] using hmod0
        omega
      · have hsub : (r - q.val) % r = r - q.val := Nat.mod_eq_of_lt (by omega)
        have h1 : (p.val + j + (r - q.val)) % r = 0 := by
          simpa [L, hsub] using hmod0
        have h2 : (p.val + j + (r - q.val) + q.val) % r = q.val := by
          rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt q.isLt]
        have h3 : p.val + j + (r - q.val) + q.val = p.val + j + r := by omega
        rw [h3, Nat.add_mod_right] at h2
        exact h2.symm
    exact Fin.ext hq_val
  · rintro rfl
    have hmod_add : (p.val + j + (r - (p.val + j) % r) % r) % r = 0 := by
      by_cases h0 : (p.val + j) % r = 0
      · simp [h0]
      · have hsub : (r - (p.val + j) % r) % r = r - (p.val + j) % r :=
          Nat.mod_eq_of_lt (by omega)
        rw [hsub, Nat.add_mod]
        have hlt : (p.val + j) % r < r := Nat.mod_lt _ hr
        rw [Nat.mod_eq_of_lt (by omega : r - (p.val + j) % r < r)]
        have : (p.val + j) % r + (r - (p.val + j) % r) = r := by omega
        rw [this, Nat.mod_self]
    let m := (p.val + j + (r - (p.val + j) % r) % r) / r
    have hm_eq : p.val + j + (r - (p.val + j) % r) % r = m * r := by
      have := Nat.div_add_mod (p.val + j + (r - (p.val + j) % r) % r) r
      rw [hmod_add, Nat.add_zero, Nat.mul_comm] at this
      exact this.symm
    refine ⟨List.replicate m (List.replicate r a), ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [(List.mem_replicate.mp hx).2]
      exact Finset.mem_coe.mpr ha
    · rw [hflat_rep, ← hm_eq, List.replicate_add, List.replicate_add, List.append_assoc]
    · intro hp0
      have hm_pos : 0 < m := by
        have hmul_pos : 0 < m * r := by rw [← hm_eq]; omega
        exact Nat.pos_of_mul_pos_right hmul_pos
      cases hm_eq' : m with
      | zero => omega
      | succ m' => simp [List.replicate_succ]
    · intro hq0
      have hm_pos : 0 < m := by
        have hlt : (p.val + j) % r < r := Nat.mod_lt _ hr
        have hpos1 : 0 < (r - (p.val + j) % r) % r := by
          have hne0 : (p.val + j) % r ≠ 0 := by
            intro h0
            exact hq0 (by simp [h0])
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hmul_pos : 0 < m * r := by rw [← hm_eq]; omega
        exact Nat.pos_of_mul_pos_right hmul_pos
      simp [List.getLast?_replicate, Nat.ne_of_gt hm_pos]

/-- A `PureTransition` across `U ++ a^j` decomposes via an intermediate pure cut after `U`,
computing `F_j(p) = (pureWordFunc ↑X a r U p).map (· + j)`. -/
theorem pureTransition_append_shift {A : Type*} (X : Finset (List A))
    {k d : ℕ} (hheight : HasMaxHeight (X : Set (List A)) k)
    (hdelay : HasDecipheringDelay (X : Set (List A)) d) (hX : X.Nonempty)
    (a : A) {r : ℕ} (hr : 1 ≤ r) (ha : List.replicate r a ∈ X)
    (t : List A) (j : Fin r) (p q : Fin r)
    (hstep : PureTransition (X : Set (List A)) a r
      (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a ++ List.replicate j.val a) p q) :
    (pureWordFunc (X : Set (List A)) a r
      (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a) p).map (· + j) = some q := by
  have hcode : IsCode (X : Set (List A)) := hasDecipheringDelay_isCode hX hdelay
  have huniq := exists_unique_pure_codeword X hcode a ⟨r, hr, Finset.mem_coe.mpr ha⟩
  rcases huniq with ⟨r₀, _, _, hr₀_uniq⟩
  rcases hstep with ⟨ws, hws, hflat, hhead, hlast⟩
  let U := List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a
  have hflat_split : ws.flatten = (List.replicate p.val a ++ U) ++
      List.replicate (j.val + (r - q.val) % r) a := by
    rw [hflat, List.replicate_add]
    simp only [U, List.append_assoc]
  have hsplit : ∀ (zs : List (List A)) (A₁ A₂ : List A),
      zs.flatten = A₁ ++ A₂ →
      (∃ pref suf : List (List A), zs = pref ++ suf ∧ pref.flatten = A₁ ∧ suf.flatten = A₂) ∨
      (∃ (pref suf : List (List A)) (y y_l y_r : List A),
        zs = pref ++ [y] ++ suf ∧ y = y_l ++ y_r ∧ y_l ≠ [] ∧ y_r ≠ [] ∧
        pref.flatten ++ y_l = A₁ ∧ y_r ++ suf.flatten = A₂) := by
    intro zs
    induction zs with
    | nil =>
      intro A₁ A₂ hnil
      simp only [List.flatten_nil] at hnil
      left
      exact ⟨[], [], rfl, (List.append_eq_nil_iff.mp hnil.symm).1.symm,
        (List.append_eq_nil_iff.mp hnil.symm).2.symm⟩
    | cons x xs ih =>
      intro A₁ A₂ hcons
      simp only [List.flatten_cons] at hcons
      by_cases hxA : x.length ≤ A₁.length
      · obtain ⟨A₁', hA₁'⟩ : ∃ A₁', A₁ = x ++ A₁' := by
          rcases List.append_eq_append_iff.mp hcons with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
          · exact ⟨c, hc1⟩
          · have hlen := congrArg List.length hc1
            simp only [List.length_append] at hlen
            have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hc0
            exact ⟨[], by simpa using hc1.symm⟩
        have hcons' : xs.flatten = A₁' ++ A₂ := by
          rw [hA₁', List.append_assoc] at hcons
          exact List.append_cancel_left hcons
        rcases ih A₁' A₂ hcons' with
          ⟨pref, suf, rfl, hpref, hsuf⟩ | ⟨pref, suf, y, y_l, y_r, rfl, hy, hyl, hyr, hpref, hsuf⟩
        · left
          exact ⟨x :: pref, suf, rfl, by simp [hA₁', hpref], hsuf⟩
        · right
          exact ⟨x :: pref, suf, y, y_l, y_r, rfl, hy, hyl, hyr,
            by simp [hA₁', hpref, List.append_assoc], hsuf⟩
      · have hAx : A₁.length < x.length := Nat.lt_of_not_le hxA
        obtain ⟨x_r, hx_r⟩ : ∃ x_r, x = A₁ ++ x_r := by
          rcases List.append_eq_append_iff.mp hcons with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
          · have hlen := congrArg List.length hc1
            simp only [List.length_append] at hlen
            omega
          · exact ⟨c, hc1⟩
        have hxsA : x_r ++ xs.flatten = A₂ := by
          rw [hx_r, List.append_assoc] at hcons
          exact List.append_cancel_left hcons
        by_cases hA0 : A₁ = []
        · subst hA0
          left
          exact ⟨[], x :: xs, rfl, rfl, by simpa using hcons⟩
        · right
          have hxr0 : x_r ≠ [] := by
            intro hnil
            rw [hnil, List.append_nil] at hx_r
            rw [hx_r] at hAx
            omega
          exact ⟨[], xs, x, A₁, x_r, rfl, hx_r, hA0, hxr0, by simp, hxsA⟩
  have hmid : ∃ q₀ : Fin r,
      PureTransition (X : Set (List A)) a r U p q₀ ∧
      PureTransition (X : Set (List A)) a r (List.replicate j.val a) q₀ q := by
    rcases hsplit ws (List.replicate p.val a ++ U)
        (List.replicate (j.val + (r - q.val) % r) a) hflat_split with
      ⟨pref, suf, rfl, hpref, hsuf⟩ |
      ⟨pref, suf, y, y_l, y_r, rfl, hy, hyl, hyr, hpref, hsuf⟩
    · refine ⟨⟨0, hr⟩, ?_, ?_⟩
      · refine ⟨pref, fun z hz => hws z (by simp [hz]), ?_, ?_, fun h0 => absurd rfl h0⟩
        · simp [hpref]
        · intro hp0
          have hpref_ne : pref ≠ [] := by
            intro hnil
            rw [hnil, List.flatten_nil] at hpref
            have := congrArg List.length hpref
            simp only [List.length_nil, List.length_append, List.length_replicate] at this
            omega
          have hh := hhead hp0
          cases pref with
          | nil => exact absurd rfl hpref_ne
          | cons m ms => simpa using hh
      · refine ⟨suf, fun z hz => hws z (by simp [hz]), ?_, fun h0 => absurd rfl h0, ?_⟩
        · rw [hsuf, List.replicate_add]
          simp
        · intro hq0
          have hsuf_ne : suf ≠ [] := by
            intro hnil
            rw [hnil, List.flatten_nil] at hsuf
            have hlen := congrArg List.length hsuf
            simp only [List.length_nil, List.length_replicate] at hlen
            have hlt : (r - q.val) % r = r - q.val := Nat.mod_eq_of_lt (by omega)
            omega
          have hl := hlast hq0
          rw [List.getLast?_append_of_ne_nil _ hsuf_ne] at hl
          exact hl
    · have hyX : y ∈ (X : Set (List A)) := hws y (by simp)
      have hyk : y.length ≤ k := hheight y hyX
      have hyl_pos : 1 ≤ y_l.length := List.length_pos_iff.mpr hyl
      have hyr_pos : 1 ≤ y_r.length := List.length_pos_iff.mpr hyr
      have hy_len : y.length = y_l.length + y_r.length := by rw [hy, List.length_append]
      have hyl_le : y_l.length ≤ k - 1 := by omega
      have hU_suf : List.replicate (k - 1) a <:+ List.replicate p.val a ++ U := by
        refine ⟨List.replicate p.val a ++ List.replicate (k - 1) a ++ t, ?_⟩
        dsimp [U]
        simp only [List.append_assoc]
      have hyl_rep : y_l = List.replicate y_l.length a := by
        rcases hU_suf with ⟨u₂, hu₂⟩
        have heq_U : pref.flatten ++ y_l = u₂ ++ List.replicate (k - 1) a := hpref.trans hu₂.symm
        have hlen_U := congrArg List.length heq_U
        simp only [List.length_append, List.length_replicate] at hlen_U
        have hdrop := congrArg (List.drop pref.flatten.length) heq_U
        rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, List.drop_replicate] at hdrop
        have hsub : k - 1 - (pref.flatten.length - u₂.length) = y_l.length := by omega
        rw [hsub] at hdrop
        exact hdrop
      have hyr_le : y_r.length ≤ j.val + (r - q.val) % r := by
        have hlen := congrArg List.length hsuf
        simp only [List.length_append, List.length_replicate] at hlen
        omega
      have hyr_rep : y_r = List.replicate y_r.length a := by
        have htake := congrArg (List.take y_r.length) hsuf
        rw [List.take_left, List.take_replicate, Nat.min_eq_left hyr_le] at htake
        exact htake
      have hy_rep : y = List.replicate y.length a := by
        conv_lhs => rw [hy, hyl_rep, hyr_rep, ← List.replicate_add, ← hy_len]
      have hy_r_val : y.length = r := by
        have := hr₀_uniq y.length (by omega) (by rw [← hy_rep]; exact Finset.mem_coe.mpr hyX)
        have hrr := hr₀_uniq r hr ha
        omega
      have hy_eq : y = List.replicate r a := by rw [hy_rep, hy_r_val]
      have hyl_lt : y_l.length < r := by omega
      have hyr_len : y_r.length = (r - y_l.length) % r := by
        have : y_r.length = r - y_l.length := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      let q₀ : Fin r := ⟨y_l.length, hyl_lt⟩
      refine ⟨q₀, ?_, ?_⟩
      · refine ⟨pref ++ [y], fun z hz => hws z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto),
          ?_, ?_, ?_⟩
        · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          calc
            pref.flatten ++ y = pref.flatten ++ (y_l ++ y_r) := by rw [hy]
            _ = (pref.flatten ++ y_l) ++ y_r := (List.append_assoc _ _ _).symm
            _ = List.replicate p.val a ++ U ++ y_r := by rw [hpref]
            _ = List.replicate p.val a ++ U ++ List.replicate ((r - q₀.val) % r) a := by
              rw [hyr_rep, hyr_len]
        · intro hp0
          have hh := hhead hp0
          rw [List.append_assoc] at hh
          cases pref with
          | nil => simpa using hh
          | cons m ms => simpa using hh
        · intro _
          simp [hy_eq]
      · refine ⟨y :: suf, fun z hz => hws z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto),
          ?_, ?_, ?_⟩
        · simp only [List.flatten_cons]
          calc
            y ++ suf.flatten = (y_l ++ y_r) ++ suf.flatten := by rw [hy]
            _ = y_l ++ (y_r ++ suf.flatten) := List.append_assoc _ _ _
            _ = List.replicate q₀.val a ++ List.replicate (j.val + (r - q.val) % r) a := by
              rw [hyl_rep, hsuf]
            _ = List.replicate q₀.val a ++ List.replicate j.val a ++ List.replicate ((r - q.val) % r) a := by
              rw [List.replicate_add, List.append_assoc]
        · intro _
          simp [hy_eq]
        · intro hq0
          have hl := hlast hq0
          rw [List.append_assoc] at hl
          simpa using hl
  rcases hmid with ⟨q₀, hU, hshift⟩
  have hfunc : pureWordFunc (X : Set (List A)) a r U p = some q₀ :=
    (pureWordFunc_eq_some_iff X hdelay hX a hr ha U p q₀).mpr hU
  have hq_eq : q = ⟨(q₀.val + j.val) % r, Nat.mod_lt _ hr⟩ :=
    (pureTransition_replicate_a_iff X hcode a hr ha j.val q₀ q).mp hshift
  rw [hfunc]
  simp only [Option.map_some, Option.some.injEq]
  exact hq_eq.symm

/-- Apply shift `j` after `f`: `F_j(p) = (f p).map (· + j)`. -/
def applyShift {r : ℕ} (f : Fin r → Option (Fin r)) (j p : Fin r) : Option (Fin r) :=
  (f p).map (· + j)

/-- Compose a sequence of shifts `[j₁, ..., j_q]`. -/
def applyShifts {r : ℕ} (f : Fin r → Option (Fin r)) : List (Fin r) → Fin r → Option (Fin r)
  | [], p => some p
  | j :: js, p => (applyShift f j p).bind (applyShifts f js)

/-- **Cyclic-shift averaging identity** (`\label{sec:palette}`, lines 557–562; [CC, Lemma 2.5]):
For `B ⊆ Fin r` and `U = univ \ B ⊆ dom(f)`, summing the number of phases left outside
`B ∪ F_j⁻¹(B)` over all shifts `j : Fin r` equals `U.card ^ 2`. -/
theorem cyclic_shift_averaging {r : ℕ} (hr : 0 < r)
    (f : Fin r → Option (Fin r)) (B : Finset (Fin r))
    (hdom : ∀ i ∈ Finset.univ \ B, (f i).isSome) :
    let U := Finset.univ \ B
    (∑ j : Fin r, (U.filter fun i => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card) =
      U.card ^ 2 := by
  intro U
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hsum_comm : ∀ (S : Finset (Fin r)) (g : Fin r → Fin r → ℕ),
      (∑ j ∈ S, ∑ i ∈ U, g j i) = ∑ i ∈ U, ∑ j ∈ S, g j i := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, ih]
      simp only [Finset.sum_insert hj]
      rw [Finset.sum_add_distrib]
  have hstep1 : (∑ j : Fin r, (U.filter fun i => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card) =
      ∑ i ∈ U, (Finset.univ.filter fun j : Fin r => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum_comm Finset.univ]
  rw [hstep1]
  have hinner : ∀ i ∈ U,
      (Finset.univ.filter fun j : Fin r => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card = U.card := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hdom i hi)
    have hfilt : (Finset.univ.filter fun j : Fin r => ∃ y' : Fin r, f i = some y' ∧ y' + j ∉ B) =
        Finset.univ.filter fun j : Fin r => y + j ∉ B := by
      ext j
      simp [hy]
    rw [hfilt]
    refine Finset.card_bij (fun j _ => y + j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
    · intro j₁ _ j₂ _ h
      have hv := congrArg Fin.val h
      change (y.val + j₁.val) % r = (y.val + j₂.val) % r at hv
      ext
      by_cases h1 : y.val + j₁.val < r <;> by_cases h2 : y.val + j₂.val < r
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · have hmod1 : (y.val + j₁.val) % r = y.val + j₁.val := Nat.mod_eq_of_lt h1
        have hmod2 : (y.val + j₂.val) % r = y.val + j₂.val - r := by
          rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h2), Nat.mod_eq_of_lt (by omega)]
        omega
      · have hmod1 : (y.val + j₁.val) % r = y.val + j₁.val - r := by
          rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h1), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (y.val + j₂.val) % r = y.val + j₂.val := Nat.mod_eq_of_lt h2
        omega
      · have hmod1 : (y.val + j₁.val) % r = y.val + j₁.val - r := by
          rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h1), Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (y.val + j₂.val) % r = y.val + j₂.val - r := by
          rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h2), Nat.mod_eq_of_lt (by omega)]
        omega
    · intro z hz
      let j : Fin r := ⟨(z.val + (r - y.val)) % r, Nat.mod_lt _ hr⟩
      have hj_add : y + j = z := by
        ext
        change (y.val + (z.val + (r - y.val)) % r) % r = z.val
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : y.val + (z.val + (r - y.val)) = z.val + r := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
      refine ⟨j, ?_, hj_add⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hj_add]
      exact (Finset.mem_sdiff.mp hz).2
  calc
    (∑ i ∈ U, (Finset.univ.filter fun j : Fin r => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card)
      = ∑ _i ∈ U, U.card := Finset.sum_congr rfl hinner
    _ = U.card * U.card := Finset.sum_const_nat fun _ _ => rfl
    _ = U.card ^ 2 := (sq U.card).symm

/-- **Logarithmic shift palette** (`\label{sec:palette}`, lines 562–575):
If `f : Fin r → Option (Fin r)` (`0 < r`) has at least one hole (`∃ p₀, f p₀ = none`), then
there exists a nonempty shift palette `J : Finset (Fin r)` of size
`J.card ≤ 2 * (Nat.log 2 (r + 1) + 1)` and a nonempty shift sequence `seq` over `J` such that
`applyShifts f seq p = none` for every `p : Fin r`. -/
theorem exists_shift_palette_log {r : ℕ} (hr : 0 < r)
    (f : Fin r → Option (Fin r)) (hhole : ∃ p₀ : Fin r, f p₀ = none) :
    ∃ (J : Finset (Fin r)) (seq : List (Fin r)),
      J.Nonempty ∧
      J.card ≤ 2 * (Nat.log 2 (r + 1) + 1) ∧
      seq ≠ [] ∧
      (∀ j ∈ seq, j ∈ J) ∧
      (∀ p : Fin r, applyShifts f seq p = none) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hhole
  let j0 : Fin r := ⟨0, hr⟩
  by_cases hr1 : r = 1
  · refine ⟨{j0}, [j0], ⟨j0, by simp⟩, ?_, by simp, by simp, ?_⟩
    · exact le_trans (by omega : 1 ≤ 2 * (0 + 1)) (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.zero_le _) 1))
    · intro p
      have hpp₀ : p = p₀ := by ext; omega
      subst hpp₀
      simp [applyShifts, applyShift, hp₀]
  · have hr2 : 2 ≤ r := by omega
    have happlyShifts_append : ∀ (s₁ s₂ : List (Fin r)) (p : Fin r),
        applyShifts f (s₁ ++ s₂) p = (applyShifts f s₁ p).bind (applyShifts f s₂) := by
      intro s₁ s₂
      induction s₁ with
      | nil => intro p; simp [applyShifts]
      | cons j s₁ ih =>
        intro p
        simp only [List.cons_append, applyShifts]
        cases applyShift f j p with
        | none => rfl
        | some q => exact ih q
    let CanKill (J : Finset (Fin r)) (p : Fin r) : Prop :=
      ∃ seq : List (Fin r), seq ≠ [] ∧ (∀ j ∈ seq, j ∈ J) ∧ applyShifts f seq p = none
    let B₀ : Finset (Fin r) := Finset.univ.filter fun i : Fin r => f i = none
    have hp₀_B₀ : p₀ ∈ B₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩
    have hB₀_card : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨p₀, hp₀_B₀⟩
    have hstep_build : ∀ n : ℕ, ∃ (J : Finset (Fin r)) (B : Finset (Fin r)),
        J.Nonempty ∧
        J.card ≤ 1 + n ∧
        B₀ ⊆ B ∧
        (∀ p ∈ B, CanKill J p) ∧
        (Finset.univ \ B).card * r ^ (2 ^ n - 1) ≤ (r - 1) ^ (2 ^ n) := by
      intro n
      induction n with
      | zero =>
        refine ⟨{j0}, B₀, ⟨j0, by simp⟩, by simp, Finset.Subset.refl _, ?_, ?_⟩
        · intro p hp
          have hfp : f p = none := (Finset.mem_filter.mp hp).2
          exact ⟨[j0], by simp, by simp, by simp [applyShifts, applyShift, hfp]⟩
        · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
          simp only [pow_zero, Nat.sub_self, mul_one, pow_one]
          omega
      | succ n ih =>
        rcases ih with ⟨J, B, hJ_ne, hJ_card, hB₀, hkill, hbound⟩
        let U := Finset.univ \ B
        by_cases hU0 : U.card = 0
        · refine ⟨J, B, hJ_ne, by omega, hB₀, hkill, ?_⟩
          change U.card * r ^ (2 ^ (n + 1) - 1) ≤ (r - 1) ^ (2 ^ (n + 1))
          rw [hU0, zero_mul]
          exact Nat.zero_le _
        · have hdom : ∀ i ∈ Finset.univ \ B, (f i).isSome := by
            intro i hi
            have hiB : i ∉ B := (Finset.mem_sdiff.mp hi).2
            have hiB₀ : i ∉ B₀ := fun h => hiB (hB₀ h)
            have hne : f i ≠ none := by
              intro hnone
              exact hiB₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩)
            exact Option.isSome_iff_ne_none.mpr hne
          have havg := cyclic_shift_averaging hr f B hdom
          have hpig : ∃ j : Fin r,
              (U.filter fun i => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card * r ≤ U.card ^ 2 := by
            by_contra hnot
            push Not at hnot
            let g : Fin r → ℕ := fun j =>
              (U.filter fun i => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card
            have hsum_gt : ∀ S : Finset (Fin r), S.Nonempty →
                (∀ j ∈ S, U.card ^ 2 < g j * r) → S.card * U.card ^ 2 < (∑ j ∈ S, g j) * r := by
              intro S hS hlt
              induction S using Finset.induction_on with
              | empty => exact absurd hS (by simp)
              | insert a S ha ih =>
                by_cases hS_empty : S = ∅
                · subst hS_empty
                  simpa using hlt a (Finset.mem_insert_self _ _)
                · have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS_empty
                  have h1 := ih hS_ne (fun j hj => hlt j (Finset.mem_insert_of_mem hj))
                  have h2 := hlt a (Finset.mem_insert_self _ _)
                  rw [Finset.card_insert_of_notMem ha, Nat.succ_mul, Finset.sum_insert ha, Nat.add_mul]
                  omega
            have hcontra := hsum_gt Finset.univ ⟨j0, Finset.mem_univ _⟩ (fun j _ => hnot j)
            rw [Finset.card_fin, Nat.mul_comm, havg] at hcontra
            exact Nat.lt_irrefl _ hcontra
          rcases hpig with ⟨j, hj⟩
          let J' := insert j J
          let B' := B ∪ (U.filter fun i => ∃ y : Fin r, f i = some y ∧ y + j ∈ B)
          have hB'_sub : B ⊆ B' := Finset.subset_union_left
          have hU'_eq : Finset.univ \ B' = U.filter fun i => ∃ y : Fin r, f i = some y ∧ y + j ∉ B := by
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, B', Finset.mem_union,
              Finset.mem_filter, U, not_or]
            constructor
            · rintro ⟨hiB, hnot⟩
              have hiU : i ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiB⟩
              obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hdom i hiU)
              refine ⟨hiB, y, hy, ?_⟩
              intro hyB
              exact hnot ⟨hiB, ⟨y, hy, hyB⟩⟩
            · rintro ⟨hiB, y, hy, hyB⟩
              refine ⟨hiB, ?_⟩
              rintro ⟨_, y', hy', hy'B⟩
              rw [hy] at hy'
              injection hy' with hy_eq
              exact hyB (hy_eq ▸ hy'B)
          refine ⟨J', B', ⟨j, Finset.mem_insert_self _ _⟩, ?_, Finset.Subset.trans hB₀ hB'_sub, ?_, ?_⟩
          · exact le_trans (Finset.card_insert_le _ _) (by omega)
          · intro p hp
            rcases Finset.mem_union.mp hp with hpB | hpF
            · obtain ⟨seq, hne, hmem, hseq⟩ := hkill p hpB
              exact ⟨seq, hne, fun x hx => Finset.mem_insert_of_mem (hmem x hx), hseq⟩
            · rcases Finset.mem_filter.mp hpF with ⟨_, y, hfp, hyB⟩
              obtain ⟨seq, _, hmem, hseq⟩ := hkill (y + j) hyB
              refine ⟨j :: seq, by simp, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hmem x hx)
              · simp [applyShifts, applyShift, hfp, hseq]
          · rw [hU'_eq]
            have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
            have hpow_succ : 2 ^ (n + 1) - 1 = 1 + 2 * (2 ^ n - 1) := by
              rw [Nat.pow_succ]
              omega
            have hpow_mul : r ^ (2 ^ (n + 1) - 1) = r * (r ^ (2 ^ n - 1)) ^ 2 := by
              rw [hpow_succ, pow_add, pow_one, pow_mul, sq]
              ring
            calc
              (U.filter fun i => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card * r ^ (2 ^ (n + 1) - 1)
                = ((U.filter fun i => ∃ y : Fin r, f i = some y ∧ y + j ∉ B).card * r) *
                    (r ^ (2 ^ n - 1)) ^ 2 := by rw [hpow_mul]; ring
              _ ≤ U.card ^ 2 * (r ^ (2 ^ n - 1)) ^ 2 :=
                  Nat.mul_le_mul_right _ hj
              _ = (U.card * r ^ (2 ^ n - 1)) ^ 2 := by ring
              _ ≤ ((r - 1) ^ (2 ^ n)) ^ 2 := Nat.pow_le_pow_left hbound 2
              _ = (r - 1) ^ (2 ^ (n + 1)) := by rw [← pow_mul, Nat.pow_succ]
    let L := Nat.log 2 r
    let m := 2 * L + 1
    let K := L + 1
    have hpow_lt : r < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
    have hL_le : L + 1 ≤ 2 ^ L := by
      have hgen : ∀ l : ℕ, l + 1 ≤ 2 ^ l := by
        intro l
        induction l with
        | zero => simp
        | succ l ih =>
          rw [Nat.pow_succ]
          omega
      exact hgen L
    have hKm_le : K * r ≤ 2 ^ m := by
      have h1 : K * r ≤ (L + 1) * 2 ^ K := Nat.mul_le_mul_left K (le_of_lt hpow_lt)
      have h2 : (L + 1) * 2 ^ K ≤ 2 ^ L * 2 ^ K := Nat.mul_le_mul_right _ hL_le
      have h3 : 2 ^ L * 2 ^ K = 2 ^ m := by
        rw [← pow_add]
        congr 1
        dsimp [K, m]
        omega
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    have hpow_ineq : ∀ a n : ℕ, 1 ≤ n → (a + 1) ^ n ≥ a ^ n + n * a ^ (n - 1) := by
      intro a n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n' =>
          have h_ih := ih (by omega)
          simp only [Nat.add_sub_cancel] at h_ih ⊢
          change (a + 1) ^ (n' + 2) ≥ a ^ (n' + 2) + (n' + 2) * a ^ (n' + 1)
          have h1 : (a + 1) ^ (n' + 2) = (a + 1) * (a + 1) ^ (n' + 1) := by rw [pow_succ']
          have h2 : (a + 1) * (a + 1) ^ (n' + 1) ≥ (a + 1) * (a ^ (n' + 1) + (n' + 1) * a ^ n') :=
            Nat.mul_le_mul_left _ h_ih
          have h3 : (a + 1) * (a ^ (n' + 1) + (n' + 1) * a ^ n') =
              a ^ (n' + 2) + (n' + 2) * a ^ (n' + 1) + (n' + 1) * a ^ n' := by
            rw [pow_succ' a (n' + 1), pow_succ' a n']
            ring
          omega
    have hbase_lt : 2 * (r - 1) ^ r < r ^ r := by
      have ha1 : (r - 1) + 1 = r := by omega
      have h1 := hpow_ineq (r - 1) r hr
      rw [ha1] at h1
      have h2 : r * (r - 1) ^ (r - 1) = (r - 1) ^ r + (r - 1) ^ (r - 1) := by
        conv_lhs => arg 1; rw [← ha1]
        rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hr]
      have hpos : 0 < (r - 1) ^ (r - 1) := Nat.pow_pos (by omega)
      omega
    have hK_pow_lt : 2 ^ K * (r - 1) ^ (K * r) < r ^ (K * r) := by
      have hpow_strict : ∀ t : ℕ, 1 ≤ t → (2 * (r - 1) ^ r) ^ t < (r ^ r) ^ t := by
        intro t ht
        exact Nat.pow_lt_pow_left hbase_lt (by omega)
      have h1 := hpow_strict K (by omega)
      rw [mul_pow, ← pow_mul, ← pow_mul] at h1
      simpa [Nat.mul_comm r K] using h1
    have hr_pow_lt : r * (r - 1) ^ (K * r) < r ^ (K * r) := by
      have hpos : 0 < (r - 1) ^ (K * r) := Nat.pow_pos (by omega)
      have h1 : r * (r - 1) ^ (K * r) < 2 ^ K * (r - 1) ^ (K * r) :=
        Nat.mul_lt_mul_of_pos_right hpow_lt hpos
      exact lt_trans h1 hK_pow_lt
    have hm_pow_lt : r * (r - 1) ^ (2 ^ m) < r ^ (2 ^ m) := by
      let rem := 2 ^ m - K * r
      have hdecomp : 2 ^ m = K * r + rem := (Nat.add_sub_of_le hKm_le).symm
      rw [hdecomp, pow_add, pow_add, ← mul_assoc]
      have hpos_rem : 0 < (r - 1) ^ rem := Nat.pow_pos (by omega)
      have hle_rem : (r - 1) ^ rem ≤ r ^ rem := Nat.pow_le_pow_left (by omega) rem
      calc
        r * (r - 1) ^ (K * r) * (r - 1) ^ rem
          < r ^ (K * r) * (r - 1) ^ rem := Nat.mul_lt_mul_of_pos_right hr_pow_lt hpos_rem
        _ ≤ r ^ (K * r) * r ^ rem := Nat.mul_le_mul_left _ hle_rem
    obtain ⟨J, B, hJ_ne, hJ_card, _, hkill, hbound⟩ := hstep_build m
    have hU_zero : (Finset.univ \ B).card = 0 := by
      by_contra hne0
      have hpos : 0 < (Finset.univ \ B).card := Nat.pos_of_ne_zero hne0
      have hmul_pos : 0 < r ^ (2 ^ m) := Nat.pow_pos hr
      have h1 : (Finset.univ \ B).card * r ^ (2 ^ m) ≤ r * (r - 1) ^ (2 ^ m) := by
        have hpow1 : r ^ (2 ^ m) = r * r ^ (2 ^ m - 1) := by
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [← pow_succ', Nat.sub_add_cancel this]
        rw [hpow1]
        calc
          (Finset.univ \ B).card * (r * r ^ (2 ^ m - 1))
            = r * ((Finset.univ \ B).card * r ^ (2 ^ m - 1)) := by ring
          _ ≤ r * (r - 1) ^ (2 ^ m) := Nat.mul_le_mul_left r hbound
      have h2 : r ^ (2 ^ m) ≤ (Finset.univ \ B).card * r ^ (2 ^ m) :=
        Nat.le_mul_of_pos_left _ hpos
      exact absurd (lt_of_le_of_lt (le_trans h2 h1) hm_pow_lt) (lt_irrefl _)
    have hB_univ : B = Finset.univ :=
      Finset.Subset.antisymm (Finset.subset_univ B)
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hU_zero))
    have hkill_all : ∀ p : Fin r, CanKill J p := fun p => hkill p (hB_univ ▸ Finset.mem_univ p)
    have hkill_finset : ∀ T : Finset (Fin r),
        ∃ seq : List (Fin r), (∀ j ∈ seq, j ∈ J) ∧ ∀ p ∈ T, applyShifts f seq p = none := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨[], by simp, by simp⟩
      | insert a T ha ih =>
        rcases ih with ⟨seq, hmem, hkills⟩
        cases hres : applyShifts f seq a with
        | none =>
          refine ⟨seq, hmem, fun p hp => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact hres
          · exact hkills p hp
        | some q =>
          obtain ⟨seq_q, _, hmem_q, hkill_q⟩ := hkill_all q
          refine ⟨seq ++ seq_q, ?_, ?_⟩
          · intro j hj
            rcases List.mem_append.mp hj with hj | hj
            · exact hmem j hj
            · exact hmem_q j hj
          · intro p hp
            rw [happlyShifts_append]
            rcases Finset.mem_insert.mp hp with rfl | hp
            · rw [hres]
              exact hkill_q
            · rw [hkills p hp]
              rfl
    obtain ⟨seq, hmem, hkills⟩ := hkill_finset Finset.univ
    have hseq_ne : seq ≠ [] := by
      intro hnil
      subst hnil
      have := hkills p₀ (Finset.mem_univ p₀)
      simp [applyShifts] at this
    have hlog_mono : L ≤ Nat.log 2 (r + 1) := Nat.log_mono_right (Nat.le_succ r)
    have hcard_le : J.card ≤ 2 * (Nat.log 2 (r + 1) + 1) := by
      dsimp [m] at hJ_card
      omega
    exact ⟨J, seq, hJ_ne, hcard_le, hseq_ne, hmem, fun p => hkills p (Finset.mem_univ p)⟩

/-- **Bidirectional reversal injectivity** (`\label{sec:palette}`, lines 595–597):
If the reversed code `X.image List.reverse` also has finite deciphering delay, then
`pureWordFunc ↑X a r U` is injective on its domain. -/
theorem pureWordFunc_injective_of_rev_delay {A : Type*} [DecidableEq A]
    (X : Finset (List A)) (hX : X.Nonempty)
    {d : ℕ} (hdelay : HasDecipheringDelay (X : Set (List A)) d)
    {d_rev : ℕ} (hdelay_rev : HasDecipheringDelay ((X.image List.reverse : Finset (List A)) : Set (List A)) d_rev)
    (a : A) {r : ℕ} (hr : 1 ≤ r) (ha : List.replicate r a ∈ X)
    (w : List A) (p₁ p₂ q : Fin r)
    (h₁ : pureWordFunc (X : Set (List A)) a r w p₁ = some q)
    (h₂ : pureWordFunc (X : Set (List A)) a r w p₂ = some q) : p₁ = p₂ := by
  have ht₁ := (pureWordFunc_eq_some_iff X hdelay hX a hr ha w p₁ q).mp h₁
  have ht₂ := (pureWordFunc_eq_some_iff X hdelay hX a hr ha w p₂ q).mp h₂
  let Xrev := X.image List.reverse
  have ha_rev : List.replicate r a ∈ Xrev := by
    refine Finset.mem_image.mpr ⟨List.replicate r a, ha, ?_⟩
    simp
  have hXrev : Xrev.Nonempty := ⟨List.replicate r a, ha_rev⟩
  let q' : Fin r := ⟨(r - q.val) % r, Nat.mod_lt _ hr⟩
  let p₁' : Fin r := ⟨(r - p₁.val) % r, Nat.mod_lt _ hr⟩
  let p₂' : Fin r := ⟨(r - p₂.val) % r, Nat.mod_lt _ hr⟩
  have hrev_trans : ∀ (p : Fin r),
      PureTransition (X : Set (List A)) a r w p q →
      PureTransition (Xrev : Set (List A)) a r w.reverse q' ⟨(r - p.val) % r, Nat.mod_lt _ hr⟩ := by
    intro p hp
    rcases hp with ⟨ws, hws, hflat, hhead, hlast⟩
    refine ⟨ws.reverse.map List.reverse, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hxX : x ∈ X := Finset.mem_coe.mp (hws x (List.mem_reverse.mp hx))
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxX, rfl⟩)
    · have hrev_flat : (ws.reverse.map List.reverse).flatten = ws.flatten.reverse := by
        simpa using (List.reverse_flatten (L := ws)).symm
      rw [hrev_flat, hflat]
      have hsub_p : (r - ((r - p.val) % r)) % r = p.val := by
        by_cases hp0 : p.val = 0
        · simp [hp0]
        · have h1 : (r - p.val) % r = r - p.val := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : r - (r - p.val) = p.val := by omega
          rw [h2, Nat.mod_eq_of_lt p.isLt]
      simp only [List.reverse_append, List.reverse_replicate, List.append_assoc, q']
      rw [hsub_p]
    · intro hq'0
      have hq0 : q.val ≠ 0 := by
        intro h0
        apply hq'0
        simp [q', h0]
      have hl := hlast hq0
      rw [List.head?_map, List.head?_reverse, hl]
      simp
    · intro hp'0
      have hp0 : p.val ≠ 0 := by
        intro h0
        apply hp'0
        simp [h0]
      have hh := hhead hp0
      rw [List.getLast?_map, List.getLast?_reverse, hh]
      simp
  have hrev₁ := hrev_trans p₁ ht₁
  have hrev₂ := hrev_trans p₂ ht₂
  have hp'_eq : p₁' = p₂' :=
    pureTransition_unique_target Xrev hdelay_rev hXrev a hr ha_rev w.reverse q' p₁' p₂' hrev₁ hrev₂
  have hval := congrArg Fin.val hp'_eq
  dsimp [p₁', p₂'] at hval
  ext
  by_cases h1 : p₁.val = 0 <;> by_cases h2 : p₂.val = 0
  · omega
  · have : (r - p₁.val) % r = 0 := by simp [h1]
    have : (r - p₂.val) % r = r - p₂.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have : (r - p₂.val) % r = 0 := by simp [h2]
    have : (r - p₁.val) % r = r - p₁.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1' : (r - p₁.val) % r = r - p₁.val := Nat.mod_eq_of_lt (by omega)
    have h2' : (r - p₂.val) % r = r - p₂.val := Nat.mod_eq_of_lt (by omega)
    omega

/-- **Two-shift killing palette for injective `f`** (`\label{sec:palette}`, lines 597–605):
If `f : Fin r → Option (Fin r)` (`0 < r`) has a hole and is injective on its domain, then
shifts `{0, 1}` (just `{0}` when `r = 1`) kill all phases. -/
theorem exists_shift_palette_injective {r : ℕ} (hr : 0 < r)
    (f : Fin r → Option (Fin r)) (hhole : ∃ p₀ : Fin r, f p₀ = none)
    (hinj : ∀ p₁ p₂ q : Fin r, f p₁ = some q → f p₂ = some q → p₁ = p₂) :
    ∃ (J : Finset (Fin r)) (seq : List (Fin r)),
      J.Nonempty ∧
      J.card ≤ 2 ∧
      seq ≠ [] ∧
      (∀ j ∈ seq, j ∈ J) ∧
      (∀ p : Fin r, applyShifts f seq p = none) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hhole
  let j0 : Fin r := ⟨0, hr⟩
  by_cases hr1 : r = 1
  · refine ⟨{j0}, [j0], ⟨j0, by simp⟩, by simp, by simp, by simp, ?_⟩
    intro p
    have hpp₀ : p = p₀ := by ext; omega
    subst hpp₀
    simp [applyShifts, applyShift, hp₀]
  · have hr2 : 2 ≤ r := by omega
    let j1 : Fin r := ⟨1, by omega⟩
    let J : Finset (Fin r) := {j0, j1}
    have hJ_ne : J.Nonempty := ⟨j0, by simp [J]⟩
    have hJ_card : J.card ≤ 2 := by
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    have happlyShifts_append : ∀ (s₁ s₂ : List (Fin r)) (p : Fin r),
        applyShifts f (s₁ ++ s₂) p = (applyShifts f s₁ p).bind (applyShifts f s₂) := by
      intro s₁ s₂
      induction s₁ with
      | nil => intro p; simp [applyShifts]
      | cons j s₁ ih =>
        intro p
        simp only [List.cons_append, applyShifts]
        cases applyShift f j p with
        | none => rfl
        | some q => exact ih q
    let CanKill (p : Fin r) : Prop :=
      ∃ seq : List (Fin r), seq ≠ [] ∧ (∀ j ∈ seq, j ∈ J) ∧ applyShifts f seq p = none
    have hkill_all : ∀ p : Fin r, CanKill p := by
      let S : Finset (Fin r) := Finset.univ.filter fun p => ¬ CanKill p
      by_contra hnot
      push Not at hnot
      obtain ⟨s_bad, hs_bad⟩ := hnot
      have hS_ne : S.Nonempty := ⟨s_bad, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_bad⟩⟩
      have hstep_S : ∀ p ∈ S, ∃ q : Fin r, f p = some q ∧ q ∈ S ∧ q + j1 ∈ S := by
        intro p hp
        have hp_not : ¬ CanKill p := (Finset.mem_filter.mp hp).2
        cases hfp : f p with
        | none =>
          exfalso
          apply hp_not
          refine ⟨[j0], by simp, by simp [J], ?_⟩
          simp [applyShifts, applyShift, hfp]
        | some q =>
          refine ⟨q, rfl, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hq_kill
            rcases hq_kill with ⟨seq, _, hmem, hseq⟩
            apply hp_not
            refine ⟨j0 :: seq, by simp, ?_, ?_⟩
            · intro j hj
              rcases List.mem_cons.mp hj with rfl | hj
              · simp [J]
              · exact hmem j hj
            · have hj0q : q + j0 = q := by
                ext
                change (q.val + 0) % r = q.val
                simp [Nat.mod_eq_of_lt q.isLt]
              simp [applyShifts, applyShift, hfp, hj0q, hseq]
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hq1_kill
            rcases hq1_kill with ⟨seq, _, hmem, hseq⟩
            apply hp_not
            refine ⟨j1 :: seq, by simp, ?_, ?_⟩
            · intro j hj
              rcases List.mem_cons.mp hj with rfl | hj
              · simp [J]
              · exact hmem j hj
            · simp [applyShifts, applyShift, hfp, hseq]
      let g : Fin r → Fin r := fun p => (f p).getD j0
      have hg_spec : ∀ p ∈ S, f p = some (g p) ∧ g p ∈ S ∧ g p + j1 ∈ S := by
        intro p hp
        obtain ⟨q, hfq, hqS, hq1S⟩ := hstep_S p hp
        have hg : g p = q := by simp [g, hfq]
        rw [hg]
        exact ⟨hfq, hqS, hq1S⟩
      have hg_sub : S.image g ⊆ S := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact (hg_spec p hp).2.1
      have hg_inj : Set.InjOn g (S : Set (Fin r)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (hg_spec p₁ hp₁).1
        have h2 := (hg_spec p₂ hp₂).1
        rw [heq] at h1
        exact hinj p₁ p₂ (g p₂) h1 h2
      have hg_card : (S.image g).card = S.card := Finset.card_image_of_injOn hg_inj
      have hg_eq : S.image g = S := Finset.eq_of_subset_of_card_le hg_sub (le_of_eq hg_card.symm)
      have hS_closed : ∀ q ∈ S, q + j1 ∈ S := by
        intro q hq
        rw [← hg_eq] at hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact (hg_spec p hp).2.2
      obtain ⟨s₀, hs₀⟩ := hS_ne
      have hwalk : ∀ n : ℕ, (⟨(s₀.val + n) % r, Nat.mod_lt _ hr⟩ : Fin r) ∈ S := by
        intro n
        induction n with
        | zero =>
          simpa [Nat.mod_eq_of_lt s₀.isLt] using hs₀
        | succ n ih =>
          have hadd : (⟨(s₀.val + (n + 1)) % r, Nat.mod_lt _ hr⟩ : Fin r) =
              ⟨(s₀.val + n) % r, Nat.mod_lt _ hr⟩ + j1 := by
            ext
            change (s₀.val + (n + 1)) % r = ((s₀.val + n) % r + 1) % r
            rw [Nat.add_mod ((s₀.val + n) % r) 1 r, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [hadd]
          exact hS_closed _ ih
      let n₀ := (p₀.val + (r - s₀.val)) % r
      have hp₀_eq : (⟨(s₀.val + n₀) % r, Nat.mod_lt _ hr⟩ : Fin r) = p₀ := by
        ext
        dsimp [n₀]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : s₀.val + (p₀.val + (r - s₀.val)) = p₀.val + r := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt p₀.isLt]
      have hp₀_S : p₀ ∈ S := hp₀_eq ▸ hwalk n₀
      exact (Finset.mem_filter.mp hp₀_S).2 ⟨[j0], by simp, by simp [J], by simp [applyShifts, applyShift, hp₀]⟩
    have hkill_finset : ∀ T : Finset (Fin r),
        ∃ seq : List (Fin r), (∀ j ∈ seq, j ∈ J) ∧ ∀ p ∈ T, applyShifts f seq p = none := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨[], by simp, by simp⟩
      | insert a T ha ih =>
        rcases ih with ⟨seq, hmem, hkills⟩
        cases hres : applyShifts f seq a with
        | none =>
          refine ⟨seq, hmem, fun p hp => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact hres
          · exact hkills p hp
        | some q =>
          obtain ⟨seq_q, _, hmem_q, hkill_q⟩ := hkill_all q
          refine ⟨seq ++ seq_q, ?_, ?_⟩
          · intro j hj
            rcases List.mem_append.mp hj with hj | hj
            · exact hmem j hj
            · exact hmem_q j hj
          · intro p hp
            rw [happlyShifts_append]
            rcases Finset.mem_insert.mp hp with rfl | hp
            · rw [hres]
              exact hkill_q
            · rw [hkills p hp]
              rfl
    obtain ⟨seq, hmem, hkills⟩ := hkill_finset Finset.univ
    have hseq_ne : seq ≠ [] := by
      intro hnil
      subst hnil
      have := hkills p₀ (Finset.mem_univ p₀)
      simp [applyShifts] at this
    exact ⟨J, seq, hJ_ne, hJ_card, hseq_ne, hmem, fun p => hkills p (Finset.mem_univ p)⟩

/-- **Realization and shortening** (`\label{sec:palette}`, lines 576–593):
Given a nonempty shift sequence `seq` over `J` killing every phase of `pureWordFunc ↑X a r U`
and any `j₀ ∈ J`, the shortened gaps `g(j) = a^(k - 1 + ((k - 1) + j) % r)` satisfy:
- every gap has length `≤ 2 * k - 2 ≤ 2 * k - 1`,
- the distinct gaps are at most `J.card`,
- `interleaveSep t ((j₀ :: seq).map g) ∉ Fact (WordMonoid ↑X)`. -/
theorem missing_interleaveSep_of_killing_shifts {A : Type*} [DecidableEq A]
    (X : Finset (List A)) (hX : X.Nonempty)
    {k d : ℕ} (hheight : HasMaxHeight (X : Set (List A)) k)
    (hdelay : HasDecipheringDelay (X : Set (List A)) d)
    (a : A) {r : ℕ} (hr : 1 ≤ r) (ha : List.replicate r a ∈ X)
    (t : List A)
    (J : Finset (Fin r)) (j₀ : Fin r) (hj₀ : j₀ ∈ J)
    (seq : List (Fin r)) (hseq_ne : seq ≠ []) (hseq_mem : ∀ j ∈ seq, j ∈ J)
    (hkills : ∀ p : Fin r, applyShifts (pureWordFunc (X : Set (List A)) a r
      (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a)) seq p = none) :
    let gShort : Fin r → List A := fun j =>
      List.replicate ((k - 1) + ((k - 1) + j.val) % r) a
    let gaps := (j₀ :: seq).map gShort
    gaps ≠ [] ∧
    (∀ s ∈ gaps, s.length ≤ 2 * k - 1) ∧
    gaps.toFinset.card ≤ J.card ∧
    interleaveSep t gaps ∉ Fact (WordMonoid (X : Set (List A))) := by
  intro gShort gaps
  have hrk : r ≤ k := by
    simpa using hheight (List.replicate r a) (Finset.mem_coe.mpr ha)
  have hk1 : 1 ≤ k := le_trans hr hrk
  refine ⟨by simp [gaps], ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_map.mp hs with ⟨j, _, rfl⟩
    have hmod : ((k - 1) + j.val) % r < r := Nat.mod_lt _ hr
    simp only [gShort, List.length_replicate]
    omega
  · have hsub : (j₀ :: seq).toFinset ⊆ J := by
      intro j hj
      simp only [List.mem_toFinset, List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact hj₀
      · exact hseq_mem j hj
    have hmap : gaps.toFinset = (j₀ :: seq).toFinset.image gShort := by
      dsimp [gaps]
      ext s
      simp
    rw [hmap]
    exact le_trans Finset.card_image_le (Finset.card_le_card hsub)
  · intro hfact_short
    have hcode : IsCode (X : Set (List A)) := hasDecipheringDelay_isCode hX hdelay
    let U := List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a
    let gLong : Fin r → List A := fun j => List.replicate (2 * (k - 1) + j.val) a
    let shiftBlock : List (Fin r) → List A := fun s =>
      (s.map fun j => U ++ List.replicate j.val a).flatten
    have hshiftBlock_pref : ∀ s : List (Fin r), s ≠ [] →
        List.replicate (k - 1) a <+: shiftBlock s := by
      intro s hs
      cases s with
      | nil => exact absurd rfl hs
      | cons j s' =>
        refine ⟨t ++ List.replicate (k - 1) a ++ List.replicate j.val a ++ shiftBlock s', ?_⟩
        simp [shiftBlock, U, List.append_assoc]
    have hshiftBlock_suf : ∀ s : List (Fin r), s ≠ [] →
        List.replicate (k - 1) a <:+ shiftBlock s := by
      intro s hs
      induction s using List.reverseRecOn with
      | nil => exact absurd rfl hs
      | append_singleton s' j _ =>
        have hrep : List.replicate (k - 1) a ++ List.replicate j.val a =
            List.replicate j.val a ++ List.replicate (k - 1) a := by
          rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm]
        refine ⟨shiftBlock s' ++ List.replicate (k - 1) a ++ t ++ List.replicate j.val a, ?_⟩
        simp only [shiftBlock, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, U, List.append_assoc]
        rw [hrep]
    have hsplit : ∀ (zs : List (List A)) (A₁ A₂ : List A),
        zs.flatten = A₁ ++ A₂ →
        (∃ pref suf : List (List A), zs = pref ++ suf ∧ pref.flatten = A₁ ∧ suf.flatten = A₂) ∨
        (∃ (pref suf : List (List A)) (y y_l y_r : List A),
          zs = pref ++ [y] ++ suf ∧ y = y_l ++ y_r ∧ y_l ≠ [] ∧ y_r ≠ [] ∧
          pref.flatten ++ y_l = A₁ ∧ y_r ++ suf.flatten = A₂) := by
      intro zs
      induction zs with
      | nil =>
        intro A₁ A₂ hnil
        simp only [List.flatten_nil] at hnil
        left
        exact ⟨[], [], rfl, (List.append_eq_nil_iff.mp hnil.symm).1.symm,
          (List.append_eq_nil_iff.mp hnil.symm).2.symm⟩
      | cons x xs ih =>
        intro A₁ A₂ hcons
        simp only [List.flatten_cons] at hcons
        by_cases hxA : x.length ≤ A₁.length
        · obtain ⟨A₁', hA₁'⟩ : ∃ A₁', A₁ = x ++ A₁' := by
            rcases List.append_eq_append_iff.mp hcons with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
            · exact ⟨c, hc1⟩
            · have hlen := congrArg List.length hc1
              simp only [List.length_append] at hlen
              have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hc0
              exact ⟨[], by simpa using hc1.symm⟩
          have hcons' : xs.flatten = A₁' ++ A₂ := by
            rw [hA₁', List.append_assoc] at hcons
            exact List.append_cancel_left hcons
          rcases ih A₁' A₂ hcons' with
            ⟨pref, suf, rfl, hpref, hsuf⟩ | ⟨pref, suf, y, y_l, y_r, rfl, hy, hyl, hyr, hpref, hsuf⟩
          · left
            exact ⟨x :: pref, suf, rfl, by simp [hA₁', hpref], hsuf⟩
          · right
            exact ⟨x :: pref, suf, y, y_l, y_r, rfl, hy, hyl, hyr,
              by simp [hA₁', hpref, List.append_assoc], hsuf⟩
        · have hAx : A₁.length < x.length := Nat.lt_of_not_le hxA
          obtain ⟨x_r, hx_r⟩ : ∃ x_r, x = A₁ ++ x_r := by
            rcases List.append_eq_append_iff.mp hcons with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
            · have hlen := congrArg List.length hc1
              simp only [List.length_append] at hlen
              omega
            · exact ⟨c, hc1⟩
          have hxsA : x_r ++ xs.flatten = A₂ := by
            rw [hx_r, List.append_assoc] at hcons
            exact List.append_cancel_left hcons
          by_cases hA0 : A₁ = []
          · subst hA0
            left
            exact ⟨[], x :: xs, rfl, rfl, by simpa using hcons⟩
          · right
            have hxr0 : x_r ≠ [] := by
              intro hnil
              rw [hnil, List.append_nil] at hx_r
              rw [hx_r] at hAx
              omega
            exact ⟨[], xs, x, A₁, x_r, rfl, hx_r, hA0, hxr0, by simp, hxsA⟩
    -- Helper: insert `c` copies of `a^r` at a pure run of length `m ≥ k - 1`
    have hinsert_pure : ∀ (ws : List (List A)) (P S : List A) (m c : ℕ),
        (∀ x ∈ ws, x ∈ (X : Set (List A))) →
        k - 1 ≤ m →
        ws.flatten = P ++ List.replicate m a ++ S →
        ∃ ws' : List (List A),
          (∀ x ∈ ws', x ∈ (X : Set (List A))) ∧
          ws'.flatten = P ++ List.replicate (m + c * r) a ++ S := by
      intro ws P S m c hws hm hflat
      have hflat' : ws.flatten = P ++ (List.replicate m a ++ S) := by
        simpa [List.append_assoc] using hflat
      have hpad_flat : (List.replicate c (List.replicate r a)).flatten = List.replicate (c * r) a := by
        induction c with
        | zero => simp
        | succ n ih =>
          rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]
      have hpad_mem : ∀ x ∈ List.replicate c (List.replicate r a), x ∈ (X : Set (List A)) := by
        intro x hx
        rw [(List.mem_replicate.mp hx).2]
        exact Finset.mem_coe.mpr ha
      rcases hsplit ws P (List.replicate m a ++ S) hflat' with
        ⟨pref, suf, rfl, hpref, hsuf⟩ |
        ⟨pref, suf, y, y_l, y_r, rfl, hy, _, hyr, hpref, hsuf⟩
      · refine ⟨pref ++ List.replicate c (List.replicate r a) ++ suf, ?_, ?_⟩
        · intro z hz
          simp only [List.mem_append] at hz
          rcases hz with (hz | hz) | hz
          · exact hws z (by simp [hz])
          · exact hpad_mem z hz
          · exact hws z (by simp [hz])
        · simp only [List.flatten_append, hpref, hpad_flat, hsuf, List.append_assoc]
          rw [← List.append_assoc (List.replicate (c * r) a), ← List.replicate_add,
            Nat.add_comm (c * r) m]
      · have hyX : y ∈ (X : Set (List A)) := hws y (by simp)
        have hyk : y.length ≤ k := hheight y hyX
        have hyl_pos : 1 ≤ y_l.length := List.length_pos_iff.mpr ‹y_l ≠ []›
        have hy_len : y.length = y_l.length + y_r.length := by rw [hy, List.length_append]
        have hyr_le : y_r.length ≤ m := by omega
        have hyr_rep : y_r = List.replicate y_r.length a := by
          have htake := congrArg (List.take y_r.length) hsuf
          rw [List.take_left, List.take_append_of_le_length (by simp [hyr_le]),
            List.take_replicate, Nat.min_eq_left hyr_le] at htake
          exact htake
        have hsuf_drop : suf.flatten = List.replicate (m - y_r.length) a ++ S := by
          have hdrop := congrArg (List.drop y_r.length) hsuf
          rw [List.drop_left, List.drop_append, List.drop_replicate] at hdrop
          have hlen_rep : (List.replicate m a).length = m := List.length_replicate
          rw [hlen_rep, Nat.sub_eq_zero_of_le hyr_le, List.drop_zero] at hdrop
          exact hdrop
        refine ⟨pref ++ [y] ++ List.replicate c (List.replicate r a) ++ suf, ?_, ?_⟩
        · intro z hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with ((hz | rfl) | hz) | hz
          · exact hws z (by simp [hz])
          · exact hyX
          · exact hpad_mem z hz
          · exact hws z (by simp [hz])
        · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
            hpad_flat, hsuf_drop]
          calc
            pref.flatten ++ y ++ List.replicate (c * r) a ++ (List.replicate (m - y_r.length) a ++ S)
              = (pref.flatten ++ y_l) ++ y_r ++ List.replicate (c * r) a ++
                  (List.replicate (m - y_r.length) a ++ S) := by
                rw [hy]; simp only [List.append_assoc]
            _ = P ++ y_r ++ List.replicate (c * r) a ++ (List.replicate (m - y_r.length) a ++ S) := by
                rw [hpref]
            _ = P ++ (List.replicate y_r.length a ++ List.replicate (c * r) a ++
                  List.replicate (m - y_r.length) a) ++ S := by
                conv_lhs => rw [hyr_rep]
                simp only [List.length_replicate, List.append_assoc]
            _ = P ++ List.replicate (m + c * r) a ++ S := by
                rw [← List.replicate_add, ← List.replicate_add,
                  show y_r.length + c * r + (m - y_r.length) = m + c * r by omega]
    -- Expand all short gaps to long gaps
    have hexpand : ∀ (gs : List (Fin r)) (P S : List A) (ws : List (List A)),
        gs ≠ [] →
        (∀ x ∈ ws, x ∈ (X : Set (List A))) →
        ws.flatten = P ++ interleaveSep t (gs.map gShort) ++ S →
        ∃ ws' : List (List A),
          (∀ x ∈ ws', x ∈ (X : Set (List A))) ∧
          ws'.flatten = P ++ interleaveSep t (gs.map gLong) ++ S := by
      intro gs
      induction gs with
      | nil => intro P S ws hne; exact absurd rfl hne
      | cons j gs' ih =>
        intro P S ws _ hws hflat
        let m := (k - 1) + ((k - 1) + j.val) % r
        let c := ((k - 1) + j.val) / r
        have hm_ge : k - 1 ≤ m := by omega
        have hm_add : m + c * r = 2 * (k - 1) + j.val := by
          have hdiv := Nat.div_add_mod ((k - 1) + j.val) r
          dsimp [m, c]
          rw [Nat.mul_comm]
          omega
        cases gs' with
        | nil =>
          simp only [List.map_cons, List.map_nil, interleaveSep] at hflat ⊢
          have hflat1 : ws.flatten = (P ++ t) ++ List.replicate m a ++ (t ++ S) := by
            simpa [gShort, m, List.append_assoc] using hflat
          obtain ⟨ws', hws', hflat'⟩ := hinsert_pure ws (P ++ t) (t ++ S) m c hws hm_ge hflat1
          refine ⟨ws', hws', ?_⟩
          rw [hflat', hm_add]
          simp [gLong, List.append_assoc]
        | cons j' gs'' =>
          have hflat1 : ws.flatten = (P ++ t) ++ List.replicate m a ++
              (interleaveSep t ((j' :: gs'').map gShort) ++ S) := by
            simpa [gShort, m, List.map_cons, interleaveSep, List.append_assoc] using hflat
          obtain ⟨ws₁, hws₁, hflat₁⟩ := hinsert_pure ws (P ++ t)
            (interleaveSep t ((j' :: gs'').map gShort) ++ S) m c hws hm_ge hflat1
          have hflat₂ : ws₁.flatten = (P ++ t ++ gLong j) ++
              interleaveSep t ((j' :: gs'').map gShort) ++ S := by
            rw [hflat₁, hm_add]
            simp only [gLong, List.append_assoc]
          obtain ⟨ws₂, hws₂, hflat₂'⟩ := ih (P ++ t ++ gLong j) S ws₁ (by simp) hws₁ hflat₂
          refine ⟨ws₂, hws₂, ?_⟩
          simpa [List.map_cons, interleaveSep, List.append_assoc] using hflat₂'
    rcases hfact_short with ⟨p_ctx, s_ctx, ws₀, hws₀, hflat₀⟩
    obtain ⟨ws, hws, hflat⟩ := hexpand (j₀ :: seq) p_ctx s_ctx ws₀ (by simp)
      (fun x hx => Finset.mem_coe.mp (hws₀ x hx)) hflat₀
    -- Show `interleaveSep t ((j₀ :: seq).map gLong)` decomposes into `shiftBlock seq`
    have hinterleave_eq : ∀ (s : List (Fin r)),
        interleaveSep t ((j₀ :: s).map gLong) =
          t ++ List.replicate (k - 1 + j₀.val) a ++
            shiftBlock s ++ List.replicate (k - 1) a ++ t := by
      intro s
      have hgLong_split : ∀ j : Fin r,
          gLong j = List.replicate (k - 1) a ++ List.replicate j.val a ++ List.replicate (k - 1) a := by
        intro j
        dsimp [gLong]
        rw [← List.replicate_add, ← List.replicate_add]
        congr 1
        omega
      have hgLong_j₀ : gLong j₀ = List.replicate (k - 1 + j₀.val) a ++ List.replicate (k - 1) a := by
        dsimp [gLong]
        rw [← List.replicate_add]
        congr 1
        omega
      have hrest : ∀ s : List (Fin r),
          List.replicate (k - 1) a ++ interleaveSep t (s.map gLong) =
            shiftBlock s ++ List.replicate (k - 1) a ++ t := by
        intro s
        induction s with
        | nil => simp [shiftBlock, interleaveSep]
        | cons j s' ih =>
          simp only [List.map_cons, interleaveSep, shiftBlock, List.flatten_cons]
          rw [hgLong_split j]
          calc
            List.replicate (k - 1) a ++ (t ++ (List.replicate (k - 1) a ++ List.replicate j.val a ++
                List.replicate (k - 1) a) ++ interleaveSep t (s'.map gLong))
              = (U ++ List.replicate j.val a) ++ (List.replicate (k - 1) a ++ interleaveSep t (s'.map gLong)) := by
                simp only [U, List.append_assoc]
            _ = (U ++ List.replicate j.val a) ++ ((s'.map fun j => U ++ List.replicate j.val a).flatten ++
                  List.replicate (k - 1) a ++ t) := by
                rw [ih]
            _ = (U ++ List.replicate j.val a ++ (s'.map fun j => U ++ List.replicate j.val a).flatten) ++
                  List.replicate (k - 1) a ++ t := by
                simp only [List.append_assoc]
      simp only [List.map_cons, interleaveSep]
      rw [hgLong_j₀]
      calc
        t ++ (List.replicate (k - 1 + j₀.val) a ++ List.replicate (k - 1) a) ++
            interleaveSep t (s.map gLong)
          = t ++ List.replicate (k - 1 + j₀.val) a ++
              (List.replicate (k - 1) a ++ interleaveSep t (s.map gLong)) := by
            simp only [List.append_assoc]
        _ = t ++ List.replicate (k - 1 + j₀.val) a ++
              (shiftBlock s ++ List.replicate (k - 1) a ++ t) := by
            rw [hrest s]
        _ = t ++ List.replicate (k - 1 + j₀.val) a ++
              shiftBlock s ++ List.replicate (k - 1) a ++ t := by
            simp only [List.append_assoc]
    have hflat_shift : ws.flatten =
        (p_ctx ++ t ++ List.replicate (k - 1 + j₀.val) a) ++
          shiftBlock seq ++ (List.replicate (k - 1) a ++ t ++ s_ctx) := by
      rw [hflat, hinterleave_eq seq]
      simp only [List.append_assoc]
    have hleft_ctx : List.replicate (k - 1) a <:+
        (p_ctx ++ t ++ List.replicate (k - 1 + j₀.val) a) := by
      refine ⟨p_ctx ++ t ++ List.replicate j₀.val a, ?_⟩
      rw [List.append_assoc (p_ctx ++ t), ← List.replicate_add,
        show j₀.val + (k - 1) = k - 1 + j₀.val by omega]
    have hright_ctx : List.replicate (k - 1) a <+: (List.replicate (k - 1) a ++ t ++ s_ctx) :=
      ⟨t ++ s_ctx, by simp [List.append_assoc]⟩
    obtain ⟨p, q, htrans_seq⟩ := pureCut_on_cycle X hheight hcode a hr ha ws hws
      (shiftBlock seq) (p_ctx ++ t ++ List.replicate (k - 1 + j₀.val) a)
      (List.replicate (k - 1) a ++ t ++ s_ctx)
      hleft_ctx (hshiftBlock_suf seq hseq_ne) (hshiftBlock_pref seq hseq_ne) hright_ctx hflat_shift
    -- Track `PureTransition` across `shiftBlock s` to contradict `hkills p`
    have huniq := exists_unique_pure_codeword X hcode a ⟨r, hr, Finset.mem_coe.mpr ha⟩
    rcases huniq with ⟨r₀, _, _, hr₀_uniq⟩
    have htrack : ∀ (s : List (Fin r)) (p q : Fin r),
        PureTransition (X : Set (List A)) a r (shiftBlock s) p q →
        (applyShifts (pureWordFunc (X : Set (List A)) a r U) s p).isSome := by
      intro s
      induction s with
      | nil =>
        intro p _ _
        simp [applyShifts]
      | cons j s' ih =>
        intro p q hpt
        by_cases hs' : s' = []
        · subst hs'
          have hpt' : PureTransition (X : Set (List A)) a r (U ++ List.replicate j.val a) p q := by
            simpa [shiftBlock] using hpt
          have happ : applyShift (pureWordFunc (X : Set (List A)) a r U) j p = some q :=
            pureTransition_append_shift X hheight hdelay hX a hr ha t j p q hpt'
          simp [applyShifts, happ]
        · rcases hpt with ⟨zs, hzs, hzs_flat, hhead, hlast⟩
          have hzs_split : zs.flatten = (List.replicate p.val a ++ (U ++ List.replicate j.val a)) ++
              (shiftBlock s' ++ List.replicate ((r - q.val) % r) a) := by
            simpa [shiftBlock, List.append_assoc] using hzs_flat
          have hq₁ : ∃ q₁ : Fin r,
              PureTransition (X : Set (List A)) a r (U ++ List.replicate j.val a) p q₁ ∧
              PureTransition (X : Set (List A)) a r (shiftBlock s') q₁ q := by
            rcases hsplit zs (List.replicate p.val a ++ (U ++ List.replicate j.val a))
                (shiftBlock s' ++ List.replicate ((r - q.val) % r) a) hzs_split with
              ⟨pref, suf, rfl, hpref, hsuf⟩ |
              ⟨pref, suf, y, y_l, y_r, rfl, hy, hyl, hyr, hpref, hsuf⟩
            · refine ⟨⟨0, hr⟩, ?_, ?_⟩
              · refine ⟨pref, fun z hz => hzs z (by simp [hz]), ?_, ?_, fun h0 => absurd rfl h0⟩
                · simp [hpref]
                · intro hp0
                  have hpref_ne : pref ≠ [] := by
                    intro hnil
                    rw [hnil, List.flatten_nil] at hpref
                    have := congrArg List.length hpref
                    simp only [List.length_nil, List.length_append, List.length_replicate, U] at this
                    omega
                  have hh := hhead hp0
                  cases pref with
                  | nil => exact absurd rfl hpref_ne
                  | cons m ms => simpa using hh
              · refine ⟨suf, fun z hz => hzs z (by simp [hz]), ?_, fun h0 => absurd rfl h0, ?_⟩
                · simpa using hsuf
                · intro hq0
                  have hsuf_ne : suf ≠ [] := by
                    intro hnil
                    rw [hnil, List.flatten_nil] at hsuf
                    have hlen := congrArg List.length hsuf
                    simp only [List.length_nil, List.length_append, List.length_replicate] at hlen
                    have hlt : (r - q.val) % r = r - q.val := Nat.mod_eq_of_lt (by omega)
                    omega
                  have hl := hlast hq0
                  rw [List.getLast?_append_of_ne_nil _ hsuf_ne] at hl
                  exact hl
            · have hyX : y ∈ (X : Set (List A)) := hzs y (by simp)
              have hyk : y.length ≤ k := hheight y hyX
              have hyl_pos : 1 ≤ y_l.length := List.length_pos_iff.mpr hyl
              have hyr_pos : 1 ≤ y_r.length := List.length_pos_iff.mpr hyr
              have hy_len : y.length = y_l.length + y_r.length := by rw [hy, List.length_append]
              have hyl_le : y_l.length ≤ k - 1 := by omega
              have hyr_le : y_r.length ≤ k - 1 := by omega
              have hU_suf : List.replicate (k - 1) a <:+
                  List.replicate p.val a ++ (U ++ List.replicate j.val a) := by
                refine ⟨List.replicate p.val a ++ List.replicate (k - 1) a ++ t ++ List.replicate j.val a, ?_⟩
                have hrep : List.replicate (k - 1) a ++ List.replicate j.val a =
                    List.replicate j.val a ++ List.replicate (k - 1) a := by
                  rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm]
                simp only [U, List.append_assoc]
                rw [hrep]
              have hV_pref : List.replicate (k - 1) a <+:
                  shiftBlock s' ++ List.replicate ((r - q.val) % r) a := by
                rcases hshiftBlock_pref s' hs' with ⟨u, hu⟩
                exact ⟨u ++ List.replicate ((r - q.val) % r) a, by rw [← List.append_assoc, hu]⟩
              have hyl_rep : y_l = List.replicate y_l.length a := by
                rcases hU_suf with ⟨u₂, hu₂⟩
                have heq_U : pref.flatten ++ y_l = u₂ ++ List.replicate (k - 1) a := hpref.trans hu₂.symm
                have hlen_U := congrArg List.length heq_U
                simp only [List.length_append, List.length_replicate] at hlen_U
                have hdrop := congrArg (List.drop pref.flatten.length) heq_U
                rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (by omega),
                  List.nil_append, List.drop_replicate] at hdrop
                have hsub : k - 1 - (pref.flatten.length - u₂.length) = y_l.length := by omega
                rw [hsub] at hdrop
                exact hdrop
              have hyr_rep : y_r = List.replicate y_r.length a := by
                rcases hV_pref with ⟨v₂, hv₂⟩
                have heq_V : y_r ++ suf.flatten = List.replicate (k - 1) a ++ v₂ := hsuf.trans hv₂.symm
                have htake := congrArg (List.take y_r.length) heq_V
                rw [List.take_left, List.take_append_of_le_length (by simp [hyr_le]),
                  List.take_replicate, Nat.min_eq_left hyr_le] at htake
                exact htake
              have hy_rep : y = List.replicate y.length a := by
                conv_lhs => rw [hy, hyl_rep, hyr_rep, ← List.replicate_add, ← hy_len]
              have hy_r_val : y.length = r := by
                have := hr₀_uniq y.length (by omega) (by rw [← hy_rep]; exact Finset.mem_coe.mpr hyX)
                have hrr := hr₀_uniq r hr ha
                omega
              have hy_eq : y = List.replicate r a := by rw [hy_rep, hy_r_val]
              have hyl_lt : y_l.length < r := by omega
              have hyr_len : y_r.length = (r - y_l.length) % r := by
                have : y_r.length = r - y_l.length := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              let q₁ : Fin r := ⟨y_l.length, hyl_lt⟩
              refine ⟨q₁, ?_, ?_⟩
              · refine ⟨pref ++ [y], fun z hz => hzs z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto),
                  ?_, ?_, ?_⟩
                · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
                  calc
                    pref.flatten ++ y = pref.flatten ++ (y_l ++ y_r) := by rw [hy]
                    _ = (pref.flatten ++ y_l) ++ y_r := (List.append_assoc _ _ _).symm
                    _ = List.replicate p.val a ++ (U ++ List.replicate j.val a) ++ y_r := by rw [hpref]
                    _ = List.replicate p.val a ++ (U ++ List.replicate j.val a) ++
                          List.replicate ((r - q₁.val) % r) a := by
                      rw [hyr_rep, hyr_len]
                · intro hp0
                  have hh := hhead hp0
                  rw [List.append_assoc] at hh
                  cases pref with
                  | nil => simpa using hh
                  | cons m ms => simpa using hh
                · intro _
                  simp [hy_eq]
              · refine ⟨y :: suf, fun z hz => hzs z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto),
                  ?_, ?_, ?_⟩
                · simp only [List.flatten_cons]
                  calc
                    y ++ suf.flatten = (y_l ++ y_r) ++ suf.flatten := by rw [hy]
                    _ = y_l ++ (y_r ++ suf.flatten) := List.append_assoc _ _ _
                    _ = List.replicate q₁.val a ++ shiftBlock s' ++
                          List.replicate ((r - q.val) % r) a := by
                      rw [hyl_rep, hsuf, List.append_assoc]
                · intro _
                  simp [hy_eq]
                · intro hq0
                  have hl := hlast hq0
                  rw [List.append_assoc] at hl
                  simpa using hl
          rcases hq₁ with ⟨q₁, hleft_pt, hright_pt⟩
          have happ := pureTransition_append_shift X hheight hdelay hX a hr ha t j p q₁ hleft_pt
          have hrec := ih q₁ q hright_pt
          change (applyShift (pureWordFunc (X : Set (List A)) a r U) j p).bind
            (applyShifts (pureWordFunc (X : Set (List A)) a r U) s') |>.isSome
          rw [show applyShift (pureWordFunc (X : Set (List A)) a r U) j p = some q₁ from happ]
          exact hrec
    have hsome := htrack seq p q htrans_seq
    rw [hkills p] at hsome
    simp at hsome

end PaletteConstruction

section MainTheorem8

/-- **Theorem 8, Part 1 (General finite deciphering delay)** (`\label{thm:palette}`):
For any finite alphabet `A`, nonempty finite code `X` of height `≤ k` with deciphering delay `d`,
and any `t ∈ X^d A^+ \ Pref(X*)`, there exists a nonempty list of gaps `gaps` such that
`interleaveSep t gaps ∉ Fact (WordMonoid ↑X)`, every gap has length `≤ 2 * k - 1`, and the
number of distinct gaps is at most `2 * (Nat.log 2 (k + 1) + 1)`. -/
theorem theorem_8_small_gap_palette_general {A : Type*} [Fintype A] [DecidableEq A]
    (X : Finset (List A)) (hX : X.Nonempty)
    {k d : ℕ} (hheight : HasMaxHeight (X : Set (List A)) k)
    (hdelay : HasDecipheringDelay (X : Set (List A)) d)
    (t : List A) (ht : IsRightUncompletable (X : Set (List A)) d t) :
    ∃ gaps : List (List A),
      gaps ≠ [] ∧
      (∀ s ∈ gaps, s.length ≤ 2 * k - 1) ∧
      gaps.toFinset.card ≤ 2 * (Nat.log 2 (k + 1) + 1) ∧
      interleaveSep t gaps ∉ Fact (WordMonoid (X : Set (List A))) := by
  have hX' : X.Nonempty := hX
  obtain ⟨x₀, hx₀⟩ := hX'
  have hx₀_ne : x₀ ≠ [] := hdelay.1 x₀ (Finset.mem_coe.mpr hx₀)
  cases x₀ with
  | nil => exact absurd rfl hx₀_ne
  | cons a _ =>
    by_cases hex : ∃ r : ℕ, 1 ≤ r ∧ List.replicate r a ∈ X
    · have hcode : IsCode (X : Set (List A)) := hasDecipheringDelay_isCode hX hdelay
      obtain ⟨r, hr, ha, _⟩ := exists_unique_pure_codeword X hcode a hex
      have hrk : r ≤ k := by simpa using hheight (List.replicate r a) (Finset.mem_coe.mpr ha)
      let p₀ : Fin r := ⟨(r - (k - 1) % r) % r, Nat.mod_lt _ hr⟩
      have hp₀_mod : (p₀.val + (k - 1)) % r = 0 := by
        change ((r - (k - 1) % r) % r + (k - 1)) % r = 0
        rw [Nat.add_mod, Nat.mod_mod]
        have hlt : (k - 1) % r < r := Nat.mod_lt _ hr
        by_cases h0 : (k - 1) % r = 0
        · simp [h0]
        · have hsub_lt : r - (k - 1) % r < r := by omega
          rw [Nat.mod_eq_of_lt hsub_lt,
            show r - (k - 1) % r + (k - 1) % r = r by omega, Nat.mod_self]
      have hhole : pureWordFunc (X : Set (List A)) a r
          (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a) p₀ = none :=
        pureWordFunc_hole_of_add_b_dvd X hdelay a hr ha t ht p₀ hp₀_mod
      obtain ⟨J, seq, ⟨j₀, hj₀⟩, hJ_card, hseq_ne, hseq_mem, hkills⟩ :=
        exists_shift_palette_log hr
          (pureWordFunc (X : Set (List A)) a r
            (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a))
          ⟨p₀, hhole⟩
      obtain ⟨hne, hlen, hcard, hmiss⟩ :=
        missing_interleaveSep_of_killing_shifts X hX hheight hdelay a hr ha t J j₀ hj₀ seq
          hseq_ne hseq_mem hkills
      have hlog : Nat.log 2 (r + 1) ≤ Nat.log 2 (k + 1) :=
        Nat.log_mono_right (by omega)
      exact ⟨_, hne, hlen,
        le_trans hcard (le_trans hJ_card (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hlog 1))),
        hmiss⟩
    · have hnopure : ∀ r : ℕ, 1 ≤ r → List.replicate r a ∉ X := by
        intro r hr hmem
        exact hex ⟨r, hr, hmem⟩
      have hmiss_pow := missing_pure_power_of_no_pure_codeword X hX hdelay.1 hheight a hnopure
      refine ⟨[List.replicate (2 * k - 1) a], by simp, by simp, ?_, ?_⟩
      · simp
        omega
      · intro hfact
        apply hmiss_pow
        refine mem_fact_of_infix ⟨t, t, ?_⟩ hfact
        simp [interleaveSep]

/-- **Theorem 8, Part 2 (Bidirectional finite deciphering delay)** (`\label{thm:palette}`):
Under the hypotheses of `theorem_8_small_gap_palette_general`, if the reversal `X.image List.reverse`
also has finite deciphering delay, then at most **two** distinct gaps suffice (`gaps.toFinset.card ≤ 2`). -/
theorem theorem_8_small_gap_palette_bidirectional {A : Type*} [Fintype A] [DecidableEq A]
    (X : Finset (List A)) (hX : X.Nonempty)
    {k d : ℕ} (hheight : HasMaxHeight (X : Set (List A)) k)
    (hdelay : HasDecipheringDelay (X : Set (List A)) d)
    (hdelay_rev : ∃ d_rev : ℕ,
      HasDecipheringDelay ((X.image List.reverse : Finset (List A)) : Set (List A)) d_rev)
    (t : List A) (ht : IsRightUncompletable (X : Set (List A)) d t) :
    ∃ gaps : List (List A),
      gaps ≠ [] ∧
      (∀ s ∈ gaps, s.length ≤ 2 * k - 1) ∧
      gaps.toFinset.card ≤ 2 ∧
      interleaveSep t gaps ∉ Fact (WordMonoid (X : Set (List A))) := by
  obtain ⟨d_rev, hd_rev⟩ := hdelay_rev
  have hX' : X.Nonempty := hX
  obtain ⟨x₀, hx₀⟩ := hX'
  have hx₀_ne : x₀ ≠ [] := hdelay.1 x₀ (Finset.mem_coe.mpr hx₀)
  cases x₀ with
  | nil => exact absurd rfl hx₀_ne
  | cons a _ =>
    by_cases hex : ∃ r : ℕ, 1 ≤ r ∧ List.replicate r a ∈ X
    · have hcode : IsCode (X : Set (List A)) := hasDecipheringDelay_isCode hX hdelay
      obtain ⟨r, hr, ha, _⟩ := exists_unique_pure_codeword X hcode a hex
      let p₀ : Fin r := ⟨(r - (k - 1) % r) % r, Nat.mod_lt _ hr⟩
      have hp₀_mod : (p₀.val + (k - 1)) % r = 0 := by
        change ((r - (k - 1) % r) % r + (k - 1)) % r = 0
        rw [Nat.add_mod, Nat.mod_mod]
        by_cases h0 : (k - 1) % r = 0
        · simp [h0]
        · have hlt : (k - 1) % r < r := Nat.mod_lt _ hr
          have hsub_lt : r - (k - 1) % r < r := by omega
          rw [Nat.mod_eq_of_lt hsub_lt,
            show r - (k - 1) % r + (k - 1) % r = r by omega, Nat.mod_self]
      have hhole : pureWordFunc (X : Set (List A)) a r
          (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a) p₀ = none :=
        pureWordFunc_hole_of_add_b_dvd X hdelay a hr ha t ht p₀ hp₀_mod
      have hinj : ∀ p₁ p₂ q : Fin r,
          pureWordFunc (X : Set (List A)) a r
            (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a) p₁ = some q →
          pureWordFunc (X : Set (List A)) a r
            (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a) p₂ = some q → p₁ = p₂ :=
        fun p₁ p₂ q h₁ h₂ =>
          pureWordFunc_injective_of_rev_delay X hX hdelay hd_rev a hr ha _ p₁ p₂ q h₁ h₂
      obtain ⟨J, seq, ⟨j₀, hj₀⟩, hJ_card, hseq_ne, hseq_mem, hkills⟩ :=
        exists_shift_palette_injective hr
          (pureWordFunc (X : Set (List A)) a r
            (List.replicate (k - 1) a ++ t ++ List.replicate (k - 1) a))
          ⟨p₀, hhole⟩ hinj
      obtain ⟨hne, hlen, hcard, hmiss⟩ :=
        missing_interleaveSep_of_killing_shifts X hX hheight hdelay a hr ha t J j₀ hj₀ seq
          hseq_ne hseq_mem hkills
      exact ⟨_, hne, hlen, le_trans hcard hJ_card, hmiss⟩
    · have hnopure : ∀ r : ℕ, 1 ≤ r → List.replicate r a ∉ X := by
        intro r hr hmem
        exact hex ⟨r, hr, hmem⟩
      have hmiss_pow := missing_pure_power_of_no_pure_codeword X hX hdelay.1 hheight a hnopure
      refine ⟨[List.replicate (2 * k - 1) a], by simp, by simp, ?_, ?_⟩
      · simp
      · intro hfact
        apply hmiss_pow
        refine mem_fact_of_infix ⟨t, t, ?_⟩ hfact
        simp [interleaveSep]

/-- **Complete Theorem 8** (`\label{thm:palette}`, Section 6):
Bundles both the `O(log(k + 1))` palette bound for finite deciphering delay and the `≤ 2`
palette bound when the reversal also has finite deciphering delay. -/
theorem theorem_8_small_gap_palette {A : Type*} [Fintype A] [DecidableEq A]
    (X : Finset (List A)) (hX : X.Nonempty)
    {k d : ℕ} (hheight : HasMaxHeight (X : Set (List A)) k)
    (hdelay : HasDecipheringDelay (X : Set (List A)) d)
    (t : List A) (ht : IsRightUncompletable (X : Set (List A)) d t) :
    (∃ gaps : List (List A),
      gaps ≠ [] ∧
      (∀ s ∈ gaps, s.length ≤ 2 * k - 1) ∧
      gaps.toFinset.card ≤ 2 * (Nat.log 2 (k + 1) + 1) ∧
      interleaveSep t gaps ∉ Fact (WordMonoid (X : Set (List A)))) ∧
    ((∃ d_rev : ℕ,
      HasDecipheringDelay ((X.image List.reverse : Finset (List A)) : Set (List A)) d_rev) →
      ∃ gaps : List (List A),
        gaps ≠ [] ∧
        (∀ s ∈ gaps, s.length ≤ 2 * k - 1) ∧
        gaps.toFinset.card ≤ 2 ∧
        interleaveSep t gaps ∉ Fact (WordMonoid (X : Set (List A)))) :=
  ⟨theorem_8_small_gap_palette_general X hX hheight hdelay t ht,
   fun hrev => theorem_8_small_gap_palette_bidirectional X hX hheight hdelay hrev t ht⟩

/-- Instantiation of Theorem 8 at the least deciphering delay `d = leastDecipheringDelay ↑X`. -/
theorem theorem_8_small_gap_palette_least_delay {A : Type*} [Fintype A] [DecidableEq A]
    (X : Finset (List A)) (hX : X.Nonempty)
    {k : ℕ} (hheight : HasMaxHeight (X : Set (List A)) k)
    (hfin : HasFiniteDecipheringDelay (X : Set (List A)))
    (t : List A) (ht : IsRightUncompletable (X : Set (List A)) (leastDecipheringDelay (X : Set (List A))) t) :
    (∃ gaps : List (List A),
      gaps ≠ [] ∧
      (∀ s ∈ gaps, s.length ≤ 2 * k - 1) ∧
      gaps.toFinset.card ≤ 2 * (Nat.log 2 (k + 1) + 1) ∧
      interleaveSep t gaps ∉ Fact (WordMonoid (X : Set (List A)))) ∧
    ((∃ d_rev : ℕ,
      HasDecipheringDelay ((X.image List.reverse : Finset (List A)) : Set (List A)) d_rev) →
      ∃ gaps : List (List A),
        gaps ≠ [] ∧
        (∀ s ∈ gaps, s.length ≤ 2 * k - 1) ∧
        gaps.toFinset.card ≤ 2 ∧
        interleaveSep t gaps ∉ Fact (WordMonoid (X : Set (List A)))) :=
  theorem_8_small_gap_palette X hX hheight (leastDecipheringDelay_spec hfin).1 t ht

end MainTheorem8

end NeraudSelmiPeriodic
