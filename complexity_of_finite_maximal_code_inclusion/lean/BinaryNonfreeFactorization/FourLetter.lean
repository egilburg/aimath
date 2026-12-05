import BinaryNonfreeFactorization.Defs

/-!
# Four-Letter Ordered Factorization (Section 3)

This module formalizes Section 3 of the manuscript:
1. The four-letter alphabet `Sigma4 := x | y | z | t`.
2. The boundary-test language `L4`:
   - Left test (`LeftTest4`): no prefix `zt`, and if starting with `y`, starting with `yzt`.
   - Right test (`RightTest4`): no suffix `xy`, and if ending with `z`, ending with `xyz`.
3. `L4` is a nontrivial regular word submonoid (`L4_isWordSubmonoid`, `L4_nontrivial`,
   `L4_isRegular`, via an explicit DFA `dfaL4` tracking prefix status and trailing 2-letter context).
4. **Equation (1)** (`orderedFactorization_fourLetter`):
   `Sigma4* = (zt)* y* L4 z* (xy)*`
   as an `OrderedFactorization` of length 5.
   Rather than constructing formal power series `ℤ⟨⟨Σ⟩⟩`, existence and uniqueness are proved
   via deterministic maximal stripping of `(zt)*`, `y*` on the left and `(xy)*`, `z*` on the right,
   together with boundary-incompatibility lemmas ensuring the split points are unique.
5. Nonfreeness (`L4_not_isFreeSubmonoid`) via the four indecomposables `[x]`, `[t]`, `[x, y, z]`,
   `[y, z, t]` and `(xyz)t = x(yzt)`, and infinite generation (`L4_not_isFinitelyGenerated`)
   via the infinite family of indecomposables `x (zt)^m` (`m : ℕ`).
-/

set_option autoImplicit false

namespace BinaryNonfreeFactorization

open Computability

/-- Four-letter alphabet `Σ = {x, y, z, t}` from Section 3. -/
inductive Sigma4 : Type
  | x
  | y
  | z
  | t
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Sigma4 where
  elems := {.x, .y, .z, .t}
  complete a := by cases a <;> simp

namespace Sigma4

/-- Left boundary test for `L`:
no prefix `[z, t]`, and if `w` starts with `y`, then `w` starts with `[y, z, t]`. -/
def LeftTest4 (w : List Sigma4) : Prop :=
  ¬([z, t] <+: w) ∧ ([y] <+: w → [y, z, t] <+: w)

/-- Right boundary test for `L`:
no suffix `[x, y]`, and if `w` ends with `z`, then `w` ends with `[x, y, z]`. -/
def RightTest4 (w : List Sigma4) : Prop :=
  ¬([x, y] <:+ w) ∧ ([z] <:+ w → [x, y, z] <:+ w)

/-- The four-letter middle submonoid `L ⊆ Σ*` defined by `LeftTest4` and `RightTest4`. -/
def L4 : Set (List Sigma4) :=
  {w | LeftTest4 w ∧ RightTest4 w}

theorem mem_L4_iff {w : List Sigma4} :
    w ∈ L4 ↔ LeftTest4 w ∧ RightTest4 w :=
  Iff.rfl

theorem nil_mem_L4 : [] ∈ L4 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp
  · intro h; simp at h
  · simp
  · intro h; simp at h

/-- Left test of a nonempty word in `L4` survives appending any word `v`:
`[z]` cannot be in `L4` (it fails `RightTest4`), and any `w ∈ L4` starting with `y` already starts with `yzt`. -/
theorem leftTest4_append_of_mem_L4 {u v : List Sigma4} (hu : u ∈ L4) (hne : u ≠ []) :
    LeftTest4 (u ++ v) := by
  rcases List.exists_cons_of_ne_nil hne with ⟨a, u', rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    cases u' with
    | nil =>
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, _⟩
      have hxyz : [x, y, z] <:+ [z] := hu.2.2 ⟨[], rfl⟩
      rcases hxyz with ⟨p, hp⟩
      have hlen := congrArg List.length hp
      simp at hlen
    | cons b u'' =>
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, rfl, _⟩
      exact hu.1.1 ⟨u'', rfl⟩
  · intro hstart
    rcases hstart with ⟨s, hs⟩
    simp only [List.cons_append, List.cons.injEq] at hs
    rcases hs with ⟨rfl, _⟩
    rcases hu.1.2 ⟨u', rfl⟩ with ⟨p, hp⟩
    exact ⟨p ++ v, by rw [← List.append_assoc, hp]⟩

/-- Right test of a nonempty word in `L4` survives prepending any word `u`:
dually, `[y]` cannot be in `L4` (it fails `LeftTest4`), and any `v ∈ L4` ending with `z` already ends with `xyz`. -/
theorem rightTest4_prepend_of_mem_L4 {u v : List Sigma4} (hv : v ∈ L4) (hne : v ≠ []) :
    RightTest4 (u ++ v) := by
  rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨a, vr, hrev⟩
  have hv_eq : v = vr.reverse ++ [a] := by
    have h := congrArg List.reverse hrev
    simpa using h
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    cases vr with
    | nil =>
      simp only [List.reverse_nil, List.nil_append] at hv_eq
      rw [hv_eq] at hp hv
      have hrev2 := congrArg List.reverse hp
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.cons.injEq] at hrev2
      rcases hrev2 with ⟨rfl, _⟩
      have hyzt : [y, z, t] <+: [y] := hv.1.2 ⟨[], rfl⟩
      rcases hyzt with ⟨s, hs⟩
      have hlen := congrArg List.length hs
      simp at hlen
    | cons b vr' =>
      have hrev2 := congrArg List.reverse hp
      simp only [List.reverse_append] at hrev2
      rw [hrev] at hrev2
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.cons.injEq] at hrev2
      rcases hrev2 with ⟨rfl, rfl, _⟩
      apply hv.2.1
      refine ⟨vr'.reverse, ?_⟩
      have h := congrArg List.reverse hrev
      simpa [List.append_assoc] using h.symm
  · intro hend
    rcases hend with ⟨p, hp⟩
    have hrev2 := congrArg List.reverse hp
    simp only [List.reverse_append] at hrev2
    rw [hrev] at hrev2
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq] at hrev2
    rcases hrev2 with ⟨rfl, _⟩
    have hz : [z] <:+ v := ⟨vr.reverse, by simpa using hv_eq.symm⟩
    rcases hv.2.2 hz with ⟨q, hq⟩
    exact ⟨u ++ q, by rw [List.append_assoc, hq]⟩

theorem L4_isWordSubmonoid : IsWordSubmonoid L4 := by
  refine ⟨nil_mem_L4, fun u v hu hv => ?_⟩
  by_cases hnu : u = []
  · subst hnu; simpa using hv
  · by_cases hnv : v = []
    · subst hnv; simpa using hu
    · exact ⟨leftTest4_append_of_mem_L4 hu hnu, rightTest4_prepend_of_mem_L4 hv hnv⟩

theorem x_mem_L4 : [x] ∈ L4 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩; simp at hs
  · rintro ⟨s, hs⟩; simp at hs
  · rintro ⟨p, hp⟩; have h := congrArg List.length hp; simp at h
  · rintro ⟨p, hp⟩; rcases p with _ | ⟨a, p⟩ <;> simp at hp

theorem t_mem_L4 : [t] ∈ L4 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩; simp at hs
  · rintro ⟨s, hs⟩; simp at hs
  · rintro ⟨p, hp⟩; have h := congrArg List.length hp; simp at h
  · rintro ⟨p, hp⟩; rcases p with _ | ⟨a, p⟩ <;> simp at hp

theorem xyz_mem_L4 : [x, y, z] ∈ L4 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩; simp at hs
  · rintro ⟨s, hs⟩; simp at hs
  · rintro ⟨p, hp⟩
    have h := congrArg List.length hp
    simp at h
    rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩ <;> simp at h hp
  · intro _; exact ⟨[], rfl⟩

theorem yzt_mem_L4 : [y, z, t] ∈ L4 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩; simp at hs
  · intro _; exact ⟨[], rfl⟩
  · rintro ⟨p, hp⟩
    have h := congrArg List.length hp
    simp at h
    rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩ <;> simp at h hp
  · rintro ⟨p, hp⟩
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, p⟩⟩⟩ <;> simp at hp

theorem yz_notMem_L4 : [y, z] ∉ L4 := by
  intro h
  have h1 := h.1.2 (by simp)
  simp at h1

theorem L4_nontrivial : NontrivialSubmonoid L4 :=
  ⟨L4_isWordSubmonoid, [x], x_mem_L4, by simp⟩

section Regularity

/-- Left-test DFA state tracking the first up to 3 letters (or settled valid / dead). -/
inductive L4LeftState : Type
  | init
  | sawY
  | sawYZ
  | sawZ
  | valid
  | dead
  deriving DecidableEq, Repr

instance : Fintype L4LeftState where
  elems := {.init, .sawY, .sawYZ, .sawZ, .valid, .dead}
  complete s := by cases s <;> simp

/-- Right-test DFA state tracking the last up to 3 letters relevant to `[x, y]` and `[x, y, z]`. -/
inductive L4RightState : Type
  | clean
  | endX
  | endXY
  | endXYZ
  | endZ
  deriving DecidableEq, Repr

instance : Fintype L4RightState where
  elems := {.clean, .endX, .endXY, .endXYZ, .endZ}
  complete s := by cases s <;> simp

/-- Explicit DFA for `LeftTest4`. -/
def dfaL4Left : DFA Sigma4 L4LeftState where
  step s a := match s, a with
    | .init, .y => .sawY
    | .init, .z => .sawZ
    | .init, _ => .valid
    | .sawY, .z => .sawYZ
    | .sawY, _ => .dead
    | .sawYZ, .t => .valid
    | .sawYZ, _ => .dead
    | .sawZ, .t => .dead
    | .sawZ, _ => .valid
    | .valid, _ => .valid
    | .dead, _ => .dead
  start := .init
  accept := {.init, .sawZ, .valid}

/-- Explicit DFA for `RightTest4`. -/
def dfaL4Right : DFA Sigma4 L4RightState where
  step s a := match s, a with
    | _, .x => .endX
    | .endX, .y => .endXY
    | _, .y => .clean
    | .endXY, .z => .endXYZ
    | _, .z => .endZ
    | _, .t => .clean
  start := .clean
  accept := {.clean, .endX, .endXYZ}

private theorem dfaL4Left_evalFrom_valid (w : List Sigma4) :
    dfaL4Left.evalFrom .valid w = .valid := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    have hstep : dfaL4Left.step .valid a = .valid := rfl
    rw [hstep, ih]

private theorem dfaL4Left_evalFrom_dead (w : List Sigma4) :
    dfaL4Left.evalFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    have hstep : dfaL4Left.step .dead a = .dead := rfl
    rw [hstep, ih]

theorem dfaL4Left_accepts : dfaL4Left.accepts = {w | LeftTest4 w} := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change dfaL4Left.evalFrom .init w ∈ ({.init, .sawZ, .valid} : Set L4LeftState) ↔ LeftTest4 w
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · simp [LeftTest4]
  · cases a <;> simp [DFA.evalFrom_cons, dfaL4Left, LeftTest4]
  · cases a <;> cases b <;> simp [DFA.evalFrom_cons, dfaL4Left, LeftTest4]
  · cases a <;> cases b <;> cases c <;>
      simp only [DFA.evalFrom_cons] <;>
      first
      | (change dfaL4Left.evalFrom .valid u ∈ ({.init, .sawZ, .valid} : Set L4LeftState) ↔ _;
         rw [dfaL4Left_evalFrom_valid]; simp [LeftTest4])
      | (change dfaL4Left.evalFrom .dead u ∈ ({.init, .sawZ, .valid} : Set L4LeftState) ↔ _;
         rw [dfaL4Left_evalFrom_dead]; simp [LeftTest4])

private noncomputable def expectedRightState (w : List Sigma4) : L4RightState :=
  letI := Classical.propDecidable
  if [x, y, z] <:+ w then .endXYZ
  else if [x, y] <:+ w then .endXY
  else if [x] <:+ w then .endX
  else if [z] <:+ w then .endZ
  else .clean

private theorem dfaL4Right_eval_eq (w : List Sigma4) :
    dfaL4Right.evalFrom .clean w = expectedRightState w := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    simp [expectedRightState]
  | append_singleton w a ih =>
    rw [DFA.evalFrom_append_singleton, ih]
    cases a with
    | x =>
      have hstep : ∀ s, dfaL4Right.step s .x = .endX := fun s => by cases s <;> rfl
      have h1 : ¬([x, y, z] <:+ w ++ [x]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h2 : ¬([x, y] <:+ w ++ [x]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h3 : [x] <:+ w ++ [x] := ⟨w, rfl⟩
      rw [hstep]
      simp [expectedRightState, h1, h2, h3]
    | y =>
      have hxy : [x, y] <:+ w ++ [y] ↔ [x] <:+ w := by
        constructor
        · rintro ⟨p, hp⟩
          have hr := congrArg List.reverse hp
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.cons.injEq] at hr
          exact ⟨p, (by simpa using congrArg List.reverse hr.2 : p ++ [x] = w)⟩
        · rintro ⟨p, hp⟩
          exact ⟨p, by simpa [List.append_assoc] using congrArg (· ++ [y]) hp⟩
      have h1 : ¬([x, y, z] <:+ w ++ [y]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h3 : ¬([x] <:+ w ++ [y]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h4 : ¬([z] <:+ w ++ [y]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      change dfaL4Right.step (expectedRightState w) .y = expectedRightState (w ++ [y])
      simp only [expectedRightState, h1, h3, h4, hxy, ↓reduceIte]
      by_cases hx : [x] <:+ w
      · have hxyz_w : ¬([x, y, z] <:+ w) := by
          rintro ⟨p₂, hp₂⟩
          rcases hx with ⟨p₁, hp₁⟩
          have := congrArg List.reverse (hp₁.trans hp₂.symm)
          simp at this
        have hxy_w : ¬([x, y] <:+ w) := by
          rintro ⟨p₂, hp₂⟩
          rcases hx with ⟨p₁, hp₁⟩
          have := congrArg List.reverse (hp₁.trans hp₂.symm)
          simp at this
        simp [hx, hxyz_w, hxy_w, dfaL4Right]
      · simp [hx]
        split_ifs <;> rfl
    | z =>
      have hxyz : [x, y, z] <:+ w ++ [z] ↔ [x, y] <:+ w := by
        constructor
        · rintro ⟨p, hp⟩
          have hr := congrArg List.reverse hp
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.cons.injEq] at hr
          have hr2 := congrArg List.reverse hr.2
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.reverse_reverse] at hr2
          exact ⟨p, by simpa [List.append_assoc] using hr2⟩
        · rintro ⟨p, hp⟩
          exact ⟨p, by simpa [List.append_assoc] using congrArg (· ++ [z]) hp⟩
      have h2 : ¬([x, y] <:+ w ++ [z]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h3 : ¬([x] <:+ w ++ [z]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h4 : [z] <:+ w ++ [z] := ⟨w, rfl⟩
      change dfaL4Right.step (expectedRightState w) .z = expectedRightState (w ++ [z])
      simp only [expectedRightState, hxyz, h2, h3, h4, ↓reduceIte]
      by_cases hxy : [x, y] <:+ w
      · have hxyz_w : ¬([x, y, z] <:+ w) := by
          rintro ⟨p₂, hp₂⟩
          rcases hxy with ⟨p₁, hp₁⟩
          have := congrArg List.reverse (hp₁.trans hp₂.symm)
          simp at this
        simp [hxy, hxyz_w, dfaL4Right]
      · simp [hxy]
        split_ifs <;> rfl
    | t =>
      have hstep : ∀ s, dfaL4Right.step s .t = .clean := fun s => by cases s <;> rfl
      have h1 : ¬([x, y, z] <:+ w ++ [t]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h2 : ¬([x, y] <:+ w ++ [t]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h3 : ¬([x] <:+ w ++ [t]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      have h4 : ¬([z] <:+ w ++ [t]) := by
        rintro ⟨p, hp⟩; have := congrArg List.reverse hp; simp at this
      rw [hstep]
      simp [expectedRightState, h1, h2, h3, h4]

theorem dfaL4Right_accepts : dfaL4Right.accepts = {w | RightTest4 w} := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change dfaL4Right.evalFrom .clean w ∈ ({.clean, .endX, .endXYZ} : Set L4RightState) ↔ RightTest4 w
  rw [dfaL4Right_eval_eq]
  simp only [expectedRightState, Set.mem_insert_iff, Set.mem_singleton_iff, RightTest4]
  split_ifs with hxyz hxy hx hz
  · simp [hxyz]
    rintro ⟨p, hp⟩
    rcases hxyz with ⟨q, hq⟩
    have := congrArg List.reverse (hp.trans hq.symm)
    simp at this
  · simp [hxy]
  · simp
    refine ⟨?_, fun hz' => ?_⟩
    · rintro ⟨p, hp⟩
      rcases hx with ⟨q, hq⟩
      have := congrArg List.reverse (hp.trans hq.symm)
      simp at this
    · exfalso
      rcases hz' with ⟨p, hp⟩
      rcases hx with ⟨q, hq⟩
      have := congrArg List.reverse (hp.trans hq.symm)
      simp at this
  · simp [hxyz, hxy, hz]
  · simp [hxy, hz]

/-- `L4` is regular (`Language.IsRegular`). -/
theorem L4_isRegular : Language.IsRegular L4 := by
  have hL : Language.IsRegular {w : List Sigma4 | LeftTest4 w} :=
    ⟨L4LeftState, inferInstance, dfaL4Left, dfaL4Left_accepts⟩
  have hR : Language.IsRegular {w : List Sigma4 | RightTest4 w} :=
    ⟨L4RightState, inferInstance, dfaL4Right, dfaL4Right_accepts⟩
  exact isRegular_inter hL hR

end Regularity

section Factorization

/-- The five factors in equation (1): `(zt)*`, `y*`, `L4`, `z*`, `(xy)*`. -/
def factor4 : Fin 5 → Set (List Sigma4)
  | 0 => WordMonoid {[z, t]}
  | 1 => WordMonoid {[y]}
  | 2 => L4
  | 3 => WordMonoid {[z]}
  | 4 => WordMonoid {[x, y]}

theorem factor4_isWordSubmonoid (i : Fin 5) : IsWordSubmonoid (factor4 i) := by
  fin_cases i
  · exact isWordSubmonoid_wordMonoid _
  · exact isWordSubmonoid_wordMonoid _
  · exact L4_isWordSubmonoid
  · exact isWordSubmonoid_wordMonoid _
  · exact isWordSubmonoid_wordMonoid _

/-- Left stripping invariant: no nonempty word in `y* L4 z* (xy)*` has prefix `[z, t]`. -/
theorem no_zt_prefix_tail4 {w₁ w₂ w₃ w₄ : List Sigma4}
    (h₁ : w₁ ∈ WordMonoid {[y]}) (h₂ : w₂ ∈ L4)
    (h₃ : w₃ ∈ WordMonoid {[z]}) (h₄ : w₄ ∈ WordMonoid {[x, y]}) :
    ¬([z, t] <+: w₁ ++ w₂ ++ w₃ ++ w₄) := by
  obtain ⟨m₁, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₁
  obtain ⟨m₃, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₃
  obtain ⟨m₄, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₄
  cases m₁ with
  | zero =>
    simp only [wordPower_zero, List.nil_append]
    by_cases hw₂ : w₂ = []
    · subst hw₂
      simp only [List.nil_append]
      cases m₃ with
      | zero =>
        simp only [wordPower_zero, List.nil_append]
        cases m₄ with
        | zero => simp
        | succ m₄ =>
          rw [wordPower_succ]
          rintro ⟨s, hs⟩
          simp at hs
      | succ m₃ =>
        rw [wordPower_succ]
        cases m₃ with
        | zero =>
          simp only [wordPower_zero, List.append_nil, List.cons_append, List.nil_append]
          cases m₄ with
          | zero => simp
          | succ m₄ =>
            rw [wordPower_succ]
            rintro ⟨s, hs⟩
            simp at hs
        | succ m₃ =>
          rw [wordPower_succ]
          rintro ⟨s, hs⟩
          simp at hs
    · have hleft := leftTest4_append_of_mem_L4 h₂ hw₂ (v := wordPower [z] m₃ ++ wordPower [x, y] m₄)
      simpa [List.append_assoc] using hleft.1
  | succ m₁ =>
    rw [wordPower_succ]
    rintro ⟨s, hs⟩
    simp at hs

/-- After stripping `(zt)*`, no nonempty word in `L4 z* (xy)*` starts with `y` unless `[y, z, t]` is a prefix of its `L4` part. -/
theorem not_y_prefix_of_tail4 {w₂ w₃ w₄ : List Sigma4}
    (h₂ : w₂ ∈ L4) (h₃ : w₃ ∈ WordMonoid {[z]}) (h₄ : w₄ ∈ WordMonoid {[x, y]})
    (hstart : [y] <+: w₂ ++ w₃ ++ w₄) :
    w₂ ≠ [] ∧ [y, z, t] <+: w₂ := by
  obtain ⟨m₃, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₃
  obtain ⟨m₄, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₄
  by_cases hw₂ : w₂ = []
  · subst hw₂
    simp only [List.nil_append] at hstart
    exfalso
    cases m₃ with
    | zero =>
      simp only [wordPower_zero, List.nil_append] at hstart
      cases m₄ with
      | zero => simp at hstart
      | succ m₄ =>
        rw [wordPower_succ] at hstart
        rcases hstart with ⟨s, hs⟩
        simp at hs
    | succ m₃ =>
      rw [wordPower_succ] at hstart
      rcases hstart with ⟨s, hs⟩
      simp at hs
  · refine ⟨hw₂, ?_⟩
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hw₂
    have ha : a = y := by
      rcases hstart with ⟨s, hs⟩
      simp at hs
      exact hs.1.symm
    subst ha
    exact h₂.1.2 ⟨u, rfl⟩

/-- Right stripping invariant: no nonempty word in `(zt)* y* L4 z*` has suffix `[x, y]`. -/
theorem no_xy_suffix_head4 {w₀ w₁ w₂ w₃ : List Sigma4}
    (h₀ : w₀ ∈ WordMonoid {[z, t]}) (h₁ : w₁ ∈ WordMonoid {[y]})
    (h₂ : w₂ ∈ L4) (h₃ : w₃ ∈ WordMonoid {[z]}) :
    ¬([x, y] <:+ w₀ ++ w₁ ++ w₂ ++ w₃) := by
  obtain ⟨m₀, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₀
  obtain ⟨m₁, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₁
  obtain ⟨m₃, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₃
  cases m₃ with
  | succ m₃ =>
    rw [wordPower_succ_right]
    rintro ⟨p, hp⟩
    have hrev := congrArg List.reverse hp
    simp at hrev
  | zero =>
    simp only [wordPower_zero, List.append_nil]
    by_cases hw₂ : w₂ = []
    · subst hw₂
      simp only [List.append_nil]
      cases m₁ with
      | succ m₁ =>
        rw [wordPower_succ_right]
        rintro ⟨p, hp⟩
        have hrev := congrArg List.reverse hp
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.append_assoc, List.cons_append, List.cons.injEq] at hrev
        rcases hrev with ⟨_, h2⟩
        cases m₁ with
        | succ m₁ =>
          rw [wordPower_succ_right] at h2
          simp at h2
        | zero =>
          simp only [wordPower_zero, List.nil_append, List.reverse_nil, List.append_nil] at h2
          cases m₀ with
          | zero => simp at h2
          | succ m₀ =>
            rw [wordPower_succ_right] at h2
            simp at h2
      | zero =>
        simp only [wordPower_zero, List.append_nil]
        cases m₀ with
        | zero => simp
        | succ m₀ =>
          rw [wordPower_succ_right]
          rintro ⟨p, hp⟩
          have hrev := congrArg List.reverse hp
          simp at hrev
    · have hright := rightTest4_prepend_of_mem_L4 h₂ hw₂
        (u := wordPower [z, t] m₀ ++ wordPower [y] m₁)
      simpa [List.append_assoc] using hright.1

/-- Before stripping `z*`, if `(zt)* y* L4` ends with `z`, its `L4` part is nonempty and ends with `[x, y, z]`. -/
theorem not_z_suffix_of_head4 {w₀ w₁ w₂ : List Sigma4}
    (h₀ : w₀ ∈ WordMonoid {[z, t]}) (h₁ : w₁ ∈ WordMonoid {[y]}) (h₂ : w₂ ∈ L4)
    (hend : [z] <:+ w₀ ++ w₁ ++ w₂) :
    w₂ ≠ [] ∧ [x, y, z] <:+ w₂ := by
  obtain ⟨m₀, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₀
  obtain ⟨m₁, rfl⟩ := mem_wordMonoid_singleton_iff.mp h₁
  by_cases hw₂ : w₂ = []
  · subst hw₂
    simp only [List.append_nil] at hend
    exfalso
    cases m₁ with
    | succ m₁ =>
      rw [wordPower_succ_right] at hend
      rcases hend with ⟨p, hp⟩
      have hrev := congrArg List.reverse hp
      simp at hrev
    | zero =>
      simp only [wordPower_zero, List.append_nil] at hend
      cases m₀ with
      | zero => simp at hend
      | succ m₀ =>
        rw [wordPower_succ_right] at hend
        rcases hend with ⟨p, hp⟩
        have hrev := congrArg List.reverse hp
        simp at hrev
  · refine ⟨hw₂, ?_⟩
    rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hw₂) with ⟨a, u, hu⟩
    have hw₂_eq : w₂ = u.reverse ++ [a] := by
      have := congrArg List.reverse hu
      simpa using this
    have ha : a = z := by
      rw [hw₂_eq] at hend
      rcases hend with ⟨p, hp⟩
      have hrev := congrArg List.reverse hp
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.append_assoc, List.cons_append, List.cons.injEq] at hrev
      exact hrev.1.symm
    subst ha
    exact h₂.2.2 ⟨u.reverse, by simpa using hw₂_eq.symm⟩

private def stripZT : List Sigma4 → ℕ × List Sigma4
  | .z :: .t :: w =>
    let res := stripZT w
    (res.1 + 1, res.2)
  | w => (0, w)

private theorem stripZT_spec (w : List Sigma4) :
    wordPower [z, t] (stripZT w).1 ++ (stripZT w).2 = w ∧ ¬([z, t] <+: (stripZT w).2) := by
  match w with
  | .z :: .t :: w =>
    have ih := stripZT_spec w
    simp only [stripZT, wordPower_succ, List.append_assoc]
    refine ⟨?_, ih.2⟩
    simpa [List.cons_append] using ih.1
  | [] =>
    simp [stripZT]
  | [a] =>
    simp [stripZT]
  | .x :: b :: w =>
    simp [stripZT]
  | .y :: b :: w =>
    simp [stripZT]
  | .t :: b :: w =>
    simp [stripZT]
  | .z :: .x :: w =>
    simp [stripZT]
  | .z :: .y :: w =>
    simp [stripZT]
  | .z :: .z :: w =>
    simp [stripZT]

private def stripYLeft : List Sigma4 → ℕ × List Sigma4
  | .y :: .z :: .t :: w => (0, .y :: .z :: .t :: w)
  | .y :: w =>
    let res := stripYLeft w
    (res.1 + 1, res.2)
  | w => (0, w)

private theorem stripYLeft_spec (w : List Sigma4) (hno : ¬([z, t] <+: w)) :
    wordPower [y] (stripYLeft w).1 ++ (stripYLeft w).2 = w ∧ LeftTest4 (stripYLeft w).2 := by
  match w with
  | .y :: .z :: .t :: w =>
    simp only [stripYLeft, wordPower_zero, List.nil_append, true_and]
    refine ⟨?_, fun _ => ⟨w, rfl⟩⟩
    rintro ⟨s, hs⟩; simp at hs
  | [] =>
    simp [stripYLeft, LeftTest4]
  | [a] =>
    cases a <;> simp [stripYLeft, LeftTest4]
  | [.y, .z] =>
    simp [stripYLeft, LeftTest4]
  | .y :: .x :: w =>
    have hno' : ¬([z, t] <+: .x :: w) := by rintro ⟨s, hs⟩; simp at hs
    have ih := stripYLeft_spec (.x :: w) hno'
    simp only [stripYLeft, wordPower_succ, List.append_assoc]
    exact ⟨by simp [ih.1], ih.2⟩
  | .y :: .y :: w =>
    have hno' : ¬([z, t] <+: .y :: w) := by rintro ⟨s, hs⟩; simp at hs
    have ih := stripYLeft_spec (.y :: w) hno'
    simp only [stripYLeft, wordPower_succ, List.append_assoc]
    exact ⟨by simp [ih.1], ih.2⟩
  | .y :: .t :: w =>
    have hno' : ¬([z, t] <+: .t :: w) := by rintro ⟨s, hs⟩; simp at hs
    have ih := stripYLeft_spec (.t :: w) hno'
    simp only [stripYLeft, wordPower_succ, List.append_assoc]
    exact ⟨by simp [ih.1], ih.2⟩
  | .y :: .z :: .x :: w =>
    have hno' : ¬([z, t] <+: .z :: .x :: w) := by rintro ⟨s, hs⟩; simp at hs
    have ih := stripYLeft_spec (.z :: .x :: w) hno'
    simp only [stripYLeft, wordPower_succ, List.append_assoc]
    exact ⟨by simp [ih.1], ih.2⟩
  | .y :: .z :: .y :: w =>
    have hno' : ¬([z, t] <+: .z :: .y :: w) := by rintro ⟨s, hs⟩; simp at hs
    have ih := stripYLeft_spec (.z :: .y :: w) hno'
    simp only [stripYLeft, wordPower_succ, List.append_assoc]
    exact ⟨by simp [ih.1], ih.2⟩
  | .y :: .z :: .z :: w =>
    have hno' : ¬([z, t] <+: .z :: .z :: w) := by rintro ⟨s, hs⟩; simp at hs
    have ih := stripYLeft_spec (.z :: .z :: w) hno'
    simp only [stripYLeft, wordPower_succ, List.append_assoc]
    exact ⟨by simp [ih.1], ih.2⟩
  | .x :: b :: w =>
    simp [stripYLeft, LeftTest4]
  | .z :: b :: w =>
    simp [stripYLeft, LeftTest4]
    intro htb
    exact hno ⟨w, by simp [htb]⟩
  | .t :: b :: w =>
    simp [stripYLeft, LeftTest4]

private theorem leftTest4_of_append_xy {w : List Sigma4} (h : LeftTest4 (w ++ [x, y])) :
    LeftTest4 w := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    exact h.1 ⟨s ++ [x, y], by rw [← List.append_assoc, hs]⟩
  · rintro ⟨s, hs⟩
    rcases h.2 ⟨s ++ [x, y], by rw [← List.append_assoc, hs]⟩ with ⟨t, ht⟩
    cases w with
    | nil => simp at hs
    | cons a w =>
      simp only [List.singleton_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, _⟩
      cases w with
      | nil => simp at ht
      | cons b w =>
        simp only [List.cons_append, List.cons.injEq] at ht
        rcases ht with ⟨_, rfl, ht2⟩
        cases w with
        | nil => simp at ht2
        | cons c w =>
          simp only [List.cons_append, List.cons.injEq] at ht2
          rcases ht2 with ⟨rfl, _⟩
          exact ⟨w, rfl⟩

private theorem stripXYRight_exists (w : List Sigma4) (hL : LeftTest4 w) :
    ∃ r : List Sigma4, ∃ m : ℕ,
      r ++ wordPower [x, y] m = w ∧ LeftTest4 r ∧ ¬([x, y] <:+ r) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    by_cases hxy : [x, y] <:+ w
    · rcases hxy with ⟨p, rfl⟩
      have hlen : p.length < (p ++ [x, y]).length := by simp
      have hpL : LeftTest4 p := leftTest4_of_append_xy hL
      obtain ⟨r, m, hr, hrL, hrno⟩ := ih p.length hlen p hpL rfl
      refine ⟨r, m + 1, ?_, hrL, hrno⟩
      rw [wordPower_succ_right, ← List.append_assoc, hr]
    · exact ⟨w, 0, by simp, hL, hxy⟩

private theorem leftTest4_of_append_z {w : List Sigma4}
    (hL : LeftTest4 (w ++ [z])) (_hno : ¬([x, y, z] <:+ w ++ [z])) :
    LeftTest4 w := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    exact hL.1 ⟨s ++ [z], by rw [← List.append_assoc, hs]⟩
  · rintro ⟨s, hs⟩
    rcases hL.2 ⟨s ++ [z], by rw [← List.append_assoc, hs]⟩ with ⟨t, ht⟩
    cases w with
    | nil => simp at hs
    | cons a w =>
      simp only [List.singleton_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, _⟩
      cases w with
      | nil => simp at ht
      | cons b w =>
        simp only [List.cons_append, List.cons.injEq] at ht
        rcases ht with ⟨_, rfl, ht2⟩
        cases w with
        | nil => simp at ht2
        | cons c w =>
          simp only [List.cons_append, List.cons.injEq] at ht2
          rcases ht2 with ⟨rfl, _⟩
          exact ⟨w, rfl⟩

private theorem stripZRight_exists (w : List Sigma4) (hL : LeftTest4 w) (hno : ¬([x, y] <:+ w)) :
    ∃ u : List Sigma4, ∃ m : ℕ,
      u ++ wordPower [z] m = w ∧ u ∈ L4 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    by_cases hxyz : [x, y, z] <:+ w
    · exact ⟨w, 0, by simp, hL, hno, fun _ => hxyz⟩
    · by_cases hz : [z] <:+ w
      · rcases hz with ⟨p, rfl⟩
        have hlen : p.length < (p ++ [z]).length := by simp
        have hpL : LeftTest4 p := leftTest4_of_append_z hL hxyz
        have hpno : ¬([x, y] <:+ p) := by
          rintro ⟨q, hq⟩
          apply hxyz
          exact ⟨q, by simpa [List.append_assoc] using congrArg (· ++ [z]) hq⟩
        obtain ⟨u, m, hu, huL4⟩ := ih p.length hlen p hpL hpno rfl
        refine ⟨u, m + 1, ?_, huL4⟩
        rw [wordPower_succ_right, ← List.append_assoc, hu]
      · exact ⟨w, 0, by simp, hL, hno, fun hz' => absurd hz' hz⟩

/-- Existence of a factorization in eq. (1) for every `w : List Sigma4`. -/
theorem exists_factor4 (w : List Sigma4) :
    ∃ t : Fin 5 → List Sigma4,
      (∀ i : Fin 5, t i ∈ factor4 i) ∧ (List.ofFn t).flatten = w := by
  obtain ⟨hzt, hno_zt⟩ := stripZT_spec w
  obtain ⟨hy, hL⟩ := stripYLeft_spec (stripZT w).2 hno_zt
  obtain ⟨r, m₄, hr, hrL, hrno⟩ := stripXYRight_exists (stripYLeft (stripZT w).2).2 hL
  obtain ⟨u, m₃, hu, huL4⟩ := stripZRight_exists r hrL hrno
  refine ⟨![wordPower [z, t] (stripZT w).1, wordPower [y] (stripYLeft (stripZT w).2).1,
    u, wordPower [z] m₃, wordPower [x, y] m₄], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact mem_wordMonoid_singleton_iff.mpr ⟨_, rfl⟩
    · exact mem_wordMonoid_singleton_iff.mpr ⟨_, rfl⟩
    · exact huL4
    · exact mem_wordMonoid_singleton_iff.mpr ⟨_, rfl⟩
    · exact mem_wordMonoid_singleton_iff.mpr ⟨_, rfl⟩
  · rw [flatten_ofFn_five]
    calc
      wordPower [z, t] (stripZT w).1 ++ wordPower [y] (stripYLeft (stripZT w).2).1 ++
          u ++ wordPower [z] m₃ ++ wordPower [x, y] m₄
        = wordPower [z, t] (stripZT w).1 ++ wordPower [y] (stripYLeft (stripZT w).2).1 ++
            (u ++ wordPower [z] m₃) ++ wordPower [x, y] m₄ := by
          simp [List.append_assoc]
      _ = wordPower [z, t] (stripZT w).1 ++ wordPower [y] (stripYLeft (stripZT w).2).1 ++
            r ++ wordPower [x, y] m₄ := by rw [hu]
      _ = wordPower [z, t] (stripZT w).1 ++ wordPower [y] (stripYLeft (stripZT w).2).1 ++
            (r ++ wordPower [x, y] m₄) := by simp [List.append_assoc]
      _ = wordPower [z, t] (stripZT w).1 ++
            (wordPower [y] (stripYLeft (stripZT w).2).1 ++ (stripYLeft (stripZT w).2).2) := by
          rw [hr, List.append_assoc]
      _ = wordPower [z, t] (stripZT w).1 ++ (stripZT w).2 := by rw [hy]
      _ = w := hzt

/-- Uniqueness of the factorization in eq. (1). -/
theorem unique_factor4 {t₁ t₂ : Fin 5 → List Sigma4}
    (h₁ : ∀ i : Fin 5, t₁ i ∈ factor4 i) (h₂ : ∀ i : Fin 5, t₂ i ∈ factor4 i)
    (heq : (List.ofFn t₁).flatten = (List.ofFn t₂).flatten) :
    t₁ = t₂ := by
  have heq_app : t₁ 0 ++ t₁ 1 ++ t₁ 2 ++ t₁ 3 ++ t₁ 4 =
      t₂ 0 ++ t₂ 1 ++ t₂ 2 ++ t₂ 3 ++ t₂ 4 := by
    simpa [List.ofFn_succ, List.append_assoc] using heq
  have h0_eq : t₁ 0 = t₂ 0 := by
    obtain ⟨m, hm⟩ := mem_wordMonoid_singleton_iff.mp (h₁ 0)
    obtain ⟨n, hn⟩ := mem_wordMonoid_singleton_iff.mp (h₂ 0)
    have hlt_absurd : ∀ {a b : ℕ} {ta tb : Fin 5 → List Sigma4},
        (∀ i, ta i ∈ factor4 i) → (∀ i, tb i ∈ factor4 i) →
        ta 0 = wordPower [z, t] a → tb 0 = wordPower [z, t] b → a < b →
        ta 0 ++ ta 1 ++ ta 2 ++ ta 3 ++ ta 4 = tb 0 ++ tb 1 ++ tb 2 ++ tb 3 ++ tb 4 → False := by
      intro a b ta tb ha hb hta htb hlt hflat
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hta, htb, Nat.add_assoc, wordPower_add, wordPower_succ] at hflat
      have hflat' : wordPower [z, t] a ++ (ta 1 ++ ta 2 ++ ta 3 ++ ta 4) =
          wordPower [z, t] a ++ ([z, t] ++ (wordPower [z, t] k ++ (tb 1 ++ tb 2 ++ tb 3 ++ tb 4))) := by
        simpa [List.append_assoc] using hflat
      have hcancel := List.append_cancel_left hflat'
      have hno := no_zt_prefix_tail4 (ha 1) (ha 2) (ha 3) (ha 4)
      apply hno
      refine ⟨wordPower [z, t] k ++ tb 1 ++ tb 2 ++ tb 3 ++ tb 4, ?_⟩
      simpa [List.append_assoc] using hcancel.symm
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd heq_app (hlt_absurd h₁ h₂ hm hn hlt)
    · rw [hm, hn]
    · exact absurd heq_app.symm (hlt_absurd h₂ h₁ hn hm hgt)
  have heq_14 : t₁ 1 ++ t₁ 2 ++ t₁ 3 ++ t₁ 4 = t₂ 1 ++ t₂ 2 ++ t₂ 3 ++ t₂ 4 := by
    have := heq_app
    simp only [List.append_assoc, h0_eq] at this
    simpa [List.append_assoc] using List.append_cancel_left this
  have h1_eq : t₁ 1 = t₂ 1 := by
    obtain ⟨m, hm⟩ := mem_wordMonoid_singleton_iff.mp (h₁ 1)
    obtain ⟨n, hn⟩ := mem_wordMonoid_singleton_iff.mp (h₂ 1)
    have hlt_absurd : ∀ {a b : ℕ} {ta tb : Fin 5 → List Sigma4},
        (∀ i, ta i ∈ factor4 i) → (∀ i, tb i ∈ factor4 i) →
        ta 1 = wordPower [y] a → tb 1 = wordPower [y] b → a < b →
        ta 1 ++ ta 2 ++ ta 3 ++ ta 4 = tb 1 ++ tb 2 ++ tb 3 ++ tb 4 → False := by
      intro a b ta tb ha hb hta htb hlt hflat
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hta, htb, Nat.add_assoc, wordPower_add, wordPower_succ] at hflat
      have hflat' : wordPower [y] a ++ (ta 2 ++ ta 3 ++ ta 4) =
          wordPower [y] a ++ ([y] ++ (wordPower [y] k ++ (tb 2 ++ tb 3 ++ tb 4))) := by
        simpa [List.append_assoc] using hflat
      have hcancel := List.append_cancel_left hflat'
      have hstart : [y] <+: ta 2 ++ ta 3 ++ ta 4 := by
        refine ⟨wordPower [y] k ++ tb 2 ++ tb 3 ++ tb 4, ?_⟩
        simpa [List.append_assoc] using hcancel.symm
      obtain ⟨_, ⟨p, hp⟩⟩ := not_y_prefix_of_tail4 (ha 2) (ha 3) (ha 4) hstart
      have hyzt : [y, z, t] <+: ta 2 ++ ta 3 ++ ta 4 :=
        ⟨p ++ ta 3 ++ ta 4, by simp only [List.append_assoc]; rw [← List.append_assoc [y, z, t] p, hp]⟩
      rw [hcancel] at hyzt
      cases k with
      | zero =>
        simp only [wordPower_zero, List.singleton_append] at hyzt
        rcases hyzt with ⟨s, hs⟩
        simp only [List.cons_append, List.cons.injEq] at hs
        have hno := no_zt_prefix_tail4 (nil_mem_wordMonoid _) (hb 2) (hb 3) (hb 4)
        apply hno
        exact ⟨s, by simpa [List.append_assoc] using hs.2⟩
      | succ k =>
        rw [wordPower_succ] at hyzt
        rcases hyzt with ⟨s, hs⟩
        simp at hs
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd heq_14 (hlt_absurd h₁ h₂ hm hn hlt)
    · rw [hm, hn]
    · exact absurd heq_14.symm (hlt_absurd h₂ h₁ hn hm hgt)
  have h4_eq : t₁ 4 = t₂ 4 := by
    obtain ⟨m, hm⟩ := mem_wordMonoid_singleton_iff.mp (h₁ 4)
    obtain ⟨n, hn⟩ := mem_wordMonoid_singleton_iff.mp (h₂ 4)
    have hlt_absurd : ∀ {a b : ℕ} {ta tb : Fin 5 → List Sigma4},
        (∀ i, ta i ∈ factor4 i) → (∀ i, tb i ∈ factor4 i) →
        ta 4 = wordPower [x, y] a → tb 4 = wordPower [x, y] b → a < b →
        ta 0 ++ ta 1 ++ ta 2 ++ ta 3 ++ ta 4 = tb 0 ++ tb 1 ++ tb 2 ++ tb 3 ++ tb 4 → False := by
      intro a b ta tb ha hb hta htb hlt hflat
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hta, htb, Nat.add_assoc, Nat.add_comm a (k + 1), wordPower_add, wordPower_succ_right] at hflat
      have hflat' : (ta 0 ++ ta 1 ++ ta 2 ++ ta 3) ++ wordPower [x, y] a =
          (tb 0 ++ tb 1 ++ tb 2 ++ tb 3 ++ wordPower [x, y] k ++ [x, y]) ++ wordPower [x, y] a := by
        simpa [List.append_assoc] using hflat
      have hcancel := List.append_cancel_right hflat'
      have hno := no_xy_suffix_head4 (ha 0) (ha 1) (ha 2) (ha 3)
      apply hno
      exact ⟨tb 0 ++ tb 1 ++ tb 2 ++ tb 3 ++ wordPower [x, y] k, by simpa [List.append_assoc] using hcancel.symm⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd heq_app (hlt_absurd h₁ h₂ hm hn hlt)
    · rw [hm, hn]
    · exact absurd heq_app.symm (hlt_absurd h₂ h₁ hn hm hgt)
  have heq_03 : t₁ 0 ++ t₁ 1 ++ t₁ 2 ++ t₁ 3 = t₂ 0 ++ t₂ 1 ++ t₂ 2 ++ t₂ 3 := by
    have := heq_app
    rw [h4_eq] at this
    exact List.append_cancel_right this
  have h3_eq : t₁ 3 = t₂ 3 := by
    obtain ⟨m, hm⟩ := mem_wordMonoid_singleton_iff.mp (h₁ 3)
    obtain ⟨n, hn⟩ := mem_wordMonoid_singleton_iff.mp (h₂ 3)
    have hlt_absurd : ∀ {a b : ℕ} {ta tb : Fin 5 → List Sigma4},
        (∀ i, ta i ∈ factor4 i) → (∀ i, tb i ∈ factor4 i) →
        ta 3 = wordPower [z] a → tb 3 = wordPower [z] b → a < b →
        ta 0 ++ ta 1 ++ ta 2 ++ ta 3 = tb 0 ++ tb 1 ++ tb 2 ++ tb 3 → False := by
      intro a b ta tb ha hb hta htb hlt hflat
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hta, htb, Nat.add_assoc, Nat.add_comm a (k + 1), wordPower_add, wordPower_succ_right] at hflat
      have hflat' : (ta 0 ++ ta 1 ++ ta 2) ++ wordPower [z] a =
          (tb 0 ++ tb 1 ++ tb 2 ++ wordPower [z] k ++ [z]) ++ wordPower [z] a := by
        simpa [List.append_assoc] using hflat
      have hcancel := List.append_cancel_right hflat'
      have hend : [z] <:+ ta 0 ++ ta 1 ++ ta 2 :=
        ⟨tb 0 ++ tb 1 ++ tb 2 ++ wordPower [z] k, by simpa [List.append_assoc] using hcancel.symm⟩
      obtain ⟨_, ⟨p, hp⟩⟩ := not_z_suffix_of_head4 (ha 0) (ha 1) (ha 2) hend
      have hxyz : [x, y, z] <:+ ta 0 ++ ta 1 ++ ta 2 :=
        ⟨ta 0 ++ ta 1 ++ p, by simp only [List.append_assoc]; rw [hp]⟩
      rw [hcancel] at hxyz
      cases k with
      | zero =>
        simp only [wordPower_zero, List.append_nil] at hxyz
        rcases hxyz with ⟨q, hq⟩
        have hrev := congrArg List.reverse hq
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.cons.injEq] at hrev
        have hno := no_xy_suffix_head4 (hb 0) (hb 1) (hb 2) (nil_mem_wordMonoid _)
        apply hno
        refine ⟨q, ?_⟩
        have hq2 := congrArg List.reverse hrev.2
        simpa [List.append_assoc] using hq2
      | succ k =>
        rw [wordPower_succ_right] at hxyz
        rcases hxyz with ⟨q, hq⟩
        have hrev := congrArg List.reverse hq
        simp at hrev
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd heq_03 (hlt_absurd h₁ h₂ hm hn hlt)
    · rw [hm, hn]
    · exact absurd heq_03.symm (hlt_absurd h₂ h₁ hn hm hgt)
  have h2_eq : t₁ 2 = t₂ 2 := by
    have h012 : t₁ 0 ++ t₁ 1 ++ t₁ 2 = t₂ 0 ++ t₂ 1 ++ t₂ 2 := by
      have := heq_03
      rw [h3_eq] at this
      exact List.append_cancel_right this
    rw [h0_eq, h1_eq, List.append_assoc, List.append_assoc] at h012
    exact List.append_cancel_left (List.append_cancel_left h012)
  funext i
  fin_cases i <;> assumption

/-- **Equation (1)**: `Σ* = (zt)* y* L4 z* (xy)*` is an ordered factorization. -/
theorem orderedFactorization_fourLetter : OrderedFactorization factor4 := by
  refine ⟨factor4_isWordSubmonoid, fun w => ?_⟩
  rcases exists_factor4 w with ⟨t, ht, hflat⟩
  exact ⟨t, ⟨ht, hflat⟩, fun t' ⟨ht', hflat'⟩ =>
    unique_factor4 ht' ht (hflat'.trans hflat.symm)⟩

end Factorization

section NonfreenessAndInfiniteGeneration

theorem x_indecomposable_L4 : Indecomposable L4 [x] := by
  refine ⟨x_mem_L4, by simp, fun u v _ _ hne_u hne_v heq => ?_⟩
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at hlen
  have hu : 0 < u.length := List.length_pos_iff.mpr hne_u
  have hv : 0 < v.length := List.length_pos_iff.mpr hne_v
  omega

theorem t_indecomposable_L4 : Indecomposable L4 [t] := by
  refine ⟨t_mem_L4, by simp, fun u v _ _ hne_u hne_v heq => ?_⟩
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at hlen
  have hu : 0 < u.length := List.length_pos_iff.mpr hne_u
  have hv : 0 < v.length := List.length_pos_iff.mpr hne_v
  omega

theorem xyz_indecomposable_L4 : Indecomposable L4 [x, y, z] := by
  refine ⟨xyz_mem_L4, by simp, fun u v hu hv hne_u hne_v heq => ?_⟩
  rcases u with _ | ⟨a, u⟩
  · exact hne_u rfl
  · rcases u with _ | ⟨b, u⟩
    · simp only [List.singleton_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact yz_notMem_L4 hv
    · rcases u with _ | ⟨c, u⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact hu.2.1 ⟨[], rfl⟩
      · have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hv_pos : 0 < v.length := List.length_pos_iff.mpr hne_v
        omega

theorem yzt_indecomposable_L4 : Indecomposable L4 [y, z, t] := by
  refine ⟨yzt_mem_L4, by simp, fun u v hu hv hne_u hne_v heq => ?_⟩
  rcases u with _ | ⟨a, u⟩
  · exact hne_u rfl
  · rcases u with _ | ⟨b, u⟩
    · simp only [List.singleton_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hv.1.1 ⟨[], rfl⟩
    · rcases u with _ | ⟨c, u⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact yz_notMem_L4 hu
      · have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hv_pos : 0 < v.length := List.length_pos_iff.mpr hne_v
        omega

/-- `L4` is not a free submonoid: `([x, y, z] ++ [t]) = ([x] ++ [y, z, t])`. -/
theorem L4_not_isFreeSubmonoid : ¬ IsFreeSubmonoid L4 := by
  refine not_isFreeSubmonoid_of_two_factorizations
    (ws₁ := [[x, y, z], [t]]) (ws₂ := [[x], [y, z, t]]) ?_ ?_ (by simp) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact xyz_indecomposable_L4
    · exact t_indecomposable_L4
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact x_indecomposable_L4
    · exact yzt_indecomposable_L4

private theorem split_wordPower_zt {m : ℕ} {u v : List Sigma4} (hv : v ≠ [])
    (h : u ++ v = wordPower [z, t] m) :
    [z, t] <+: v ∨ [z] <:+ u := by
  induction m generalizing u with
  | zero =>
    simp only [wordPower_zero, List.append_eq_nil_iff] at h
    exact absurd h.2 hv
  | succ m ih =>
    rw [wordPower_succ] at h
    rcases u with _ | ⟨a, u⟩
    · simp only [List.nil_append] at h
      left
      exact ⟨wordPower [z, t] m, h.symm⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h⟩
      rcases u with _ | ⟨b, u⟩
      · simp only [List.nil_append] at h
        right
        exact ⟨[], rfl⟩
      · simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, h⟩
        rcases ih h with hpref | ⟨p, hp⟩
        · exact Or.inl hpref
        · exact Or.inr ⟨z :: t :: p, by simpa [List.append_assoc] using congrArg (fun l => z :: t :: l) hp⟩

private theorem mem_wordPower_zt {m : ℕ} {a : Sigma4} (ha : a ∈ wordPower [z, t] m) :
    a = z ∨ a = t := by
  induction m with
  | zero => simp at ha
  | succ m ih =>
    rw [wordPower_succ] at ha
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at ha
    rcases ha with h | hm
    · exact h
    · exact ih hm

/-- For every `m : ℕ`, `x (zt)^m` belongs to `L4` and is indecomposable in `L4`. -/
theorem x_zt_pow_indecomposable_L4 (m : ℕ) :
    Indecomposable L4 (x :: wordPower [z, t] m) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp, ?_⟩
  · rintro ⟨s, hs⟩; simp at hs
  · rintro ⟨s, hs⟩; simp at hs
  · cases m with
    | zero =>
      simp only [wordPower_zero]
      rintro ⟨p, hp⟩
      have := congrArg List.length hp
      simp at this
    | succ m =>
      rw [wordPower_succ_right]
      rintro ⟨p, hp⟩
      have := congrArg List.reverse hp
      simp at this
  · cases m with
    | zero =>
      simp only [wordPower_zero]
      rintro ⟨p, hp⟩
      have := congrArg List.reverse hp
      simp at this
    | succ m =>
      rw [wordPower_succ_right]
      rintro ⟨p, hp⟩
      have := congrArg List.reverse hp
      simp at this
  · intro u v hu hv hne_u hne_v heq
    rcases List.exists_cons_of_ne_nil hne_u with ⟨a, u', rfl⟩
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, hsplit⟩
    rcases split_wordPower_zt hne_v hsplit with hzt | hz
    · exact hv.1.1 hzt
    · have hxyz : [x, y, z] <:+ x :: u' := hu.2.2 (by
        rcases hz with ⟨p, hp⟩
        exact ⟨x :: p, by simpa [List.append_assoc] using congrArg (x :: ·) hp⟩)
      rcases hxyz with ⟨q, hq⟩
      have hy_mem : y ∈ x :: u' := by rw [← hq]; simp
      simp only [List.mem_cons, reduceCtorEq, false_or] at hy_mem
      have hy_pow : y ∈ wordPower [z, t] m := by
        rw [← hsplit]
        exact List.mem_append_left v hy_mem
      rcases mem_wordPower_zt hy_pow with h | h <;> cases h

/-- `L4` has infinitely many indecomposable elements, hence is not finitely generated. -/
theorem L4_infinite_indecomposables : ({w | Indecomposable L4 w}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => x :: wordPower [z, t] m) ?_ ?_
  · intro m₁ m₂ heq
    have hlen := congrArg List.length heq
    simp only [List.length_cons, length_wordPower, List.length_cons, List.length_nil] at hlen
    omega
  · intro m
    exact x_zt_pow_indecomposable_L4 m

theorem L4_not_isFinitelyGenerated : ¬ IsFinitelyGenerated L4 :=
  not_isFinitelyGenerated_of_infinite_indecomposables L4_isWordSubmonoid L4_infinite_indecomposables

end NonfreenessAndInfiniteGeneration

end Sigma4

end BinaryNonfreeFactorization
