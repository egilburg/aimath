module

public import ShorAndStrongTriangle.BayonetCBC
public import ShorAndStrongTriangle.CyclicTiling
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Common Borders (Lemma 2) and Multiplier Closure (Cordero Theorem 7.2)

This module formalizes:
1. `ZMod n` table bridges (`toZModTable`, `listOfZModTable`, `IsZModCBC`), gap joins
   (`gapJoin`), visible sets (`rightVisible`, `leftVisible`), rectangle partitions
   (`IsRectPartition`), and `JoinClosure`.
2. **Lemma 2 (`l:border`, `lemma_2_common_border`)**: the closure of an `n`-CBC `T₀` under
   all gap joins is a family of `n`-CBCs with unique join representations, and there exist
   `P, Q : Finset (ZMod n)` containing `0` with `ZModTiling n P Q` such that every table
   `T` in the closure partitions `ZMod n × ZMod n` via `{(i + P) × (j + Q) | (i, j) ∈ T}`
   and all visible sets cross-tile: `ZModTiling n (rightVisible P T c) (leftVisible Q U e)`
   with `(rightVisible P T c).card = P.card` and `(leftVisible Q U e).card = Q.card`.
3. **Cordero's Common-Border Multiplier Closure (`cordero_multiplier_closure`)**:
   closing `JoinClosure T₀` under `gapJoin`, `dilateRight u` (`Nat.Coprime u P.card`), and
   `dilateLeft v` (`Nat.Coprime v Q.card`) preserves `(P, Q)`-partitions, mutual cross-tilings,
   unique join representations, and `IsZModCBC`.
-/

set_option autoImplicit false


@[expose] public section

namespace ShorAndStrongTriangle

section DefinitionsAndBridges

/-- Convert a `List Bayonet.Cell` to `Finset (ZMod n × ZMod n)`. -/
def toZModTable (n : ℕ) (T : List Bayonet.Cell) : Finset (ZMod n × ZMod n) :=
  (T.map fun p => ((p.1 : ZMod n), (p.2 : ZMod n))).toFinset

/-- Convert a `Finset (ZMod n × ZMod n)` to a normalized `List Bayonet.Cell`. -/
noncomputable def listOfZModTable (n : ℕ) (T : Finset (ZMod n × ZMod n)) : List Bayonet.Cell :=
  T.toList.map (fun p => (p.1.val, p.2.val))

/-- A `Finset (ZMod n × ZMod n)` is an `n`-CBC when its canonical cell list is a `Bayonet.IsCBC`. -/
def IsZModCBC (n : ℕ) (T : Finset (ZMod n × ZMod n)) : Prop :=
  Bayonet.IsCBC n (listOfZModTable n T)

/-- Gap join `S *_g T := {(i, j') | ∃ j i', (i, j) ∈ S ∧ (i', j') ∈ T ∧ j + i' = g}`. -/
def gapJoin {n : ℕ} (S T : Finset (ZMod n × ZMod n)) (g : ZMod n) :
    Finset (ZMod n × ZMod n) :=
  ((S ×ˢ T).filter (fun p => p.1.2 + p.2.1 = g)).image (fun p => (p.1.1, p.2.2))

/-- Right-visible tail set `R_c(T) := {j | ∃ i, (i, j) ∈ T ∧ c - i ∈ P}`. -/
def rightVisible {n : ℕ} (P : Finset (ZMod n)) (T : Finset (ZMod n × ZMod n)) (c : ZMod n) :
    Finset (ZMod n) :=
  (T.filter (fun p => c - p.1 ∈ P)).image Prod.snd

/-- Left-visible lead set `L_e(U) := {i | ∃ j, (i, j) ∈ U ∧ e - j ∈ Q}`. -/
def leftVisible {n : ℕ} (Q : Finset (ZMod n)) (U : Finset (ZMod n × ZMod n)) (e : ZMod n) :
    Finset (ZMod n) :=
  (U.filter (fun p => e - p.2 ∈ Q)).image Prod.fst

/-- Rectangle partition: `{(i + P) × (j + Q) | (i, j) ∈ T}` partitions `ZMod n × ZMod n`. -/
def IsRectPartition {n : ℕ} (P Q : Finset (ZMod n)) (T : Finset (ZMod n × ZMod n)) : Prop :=
  ∀ x y : ZMod n, ∃! t : ZMod n × ZMod n, t ∈ T ∧ x - t.1 ∈ P ∧ y - t.2 ∈ Q

/-- Unique representation property for a gap join `gapJoin S U g`. -/
def HasUniqueJoin {n : ℕ} (S U : Finset (ZMod n × ZMod n)) (g : ZMod n) : Prop :=
  ∀ i j₁ j₂ i'₁ i'₂ j' : ZMod n,
    (i, j₁) ∈ S → (i'₁, j') ∈ U → j₁ + i'₁ = g →
    (i, j₂) ∈ S → (i'₂, j') ∈ U → j₂ + i'₂ = g →
    j₁ = j₂ ∧ i'₁ = i'₂

/-- Inductive closure of `toZModTable n T₀` under all gap joins. -/
inductive JoinClosure {n : ℕ} (T₀ : List Bayonet.Cell) : Finset (ZMod n × ZMod n) → Prop where
  | base : JoinClosure T₀ (toZModTable n T₀)
  | join {S U : Finset (ZMod n × ZMod n)} :
      JoinClosure T₀ S → JoinClosure T₀ U → ∀ g : ZMod n, JoinClosure T₀ (gapJoin S U g)

/-- Dilate the trailing (right) coordinate by `u : ℕ`. -/
def dilateRight {n : ℕ} (u : ℕ) (T : Finset (ZMod n × ZMod n)) : Finset (ZMod n × ZMod n) :=
  T.image (fun p => (p.1, (u : ZMod n) * p.2))

/-- Dilate the leading (left) coordinate by `v : ℕ`. -/
def dilateLeft {n : ℕ} (v : ℕ) (T : Finset (ZMod n × ZMod n)) : Finset (ZMod n × ZMod n) :=
  T.image (fun p => ((v : ZMod n) * p.1, p.2))

/-- Closure of `JoinClosure T₀` under gap joins, `dilateRight u` (`Nat.Coprime u P.card`),
    and `dilateLeft v` (`Nat.Coprime v Q.card`). -/
inductive FullClosure {n : ℕ} (T₀ : List Bayonet.Cell) (P Q : Finset (ZMod n)) :
    Finset (ZMod n × ZMod n) → Prop where
  | ofJoin {T : Finset (ZMod n × ZMod n)} : JoinClosure T₀ T → FullClosure T₀ P Q T
  | join {S U : Finset (ZMod n × ZMod n)} :
      FullClosure T₀ P Q S → FullClosure T₀ P Q U → ∀ g : ZMod n,
        FullClosure T₀ P Q (gapJoin S U g)
  | dilateR {T : Finset (ZMod n × ZMod n)} {u : ℕ} :
      FullClosure T₀ P Q T → Nat.Coprime u P.card → FullClosure T₀ P Q (dilateRight u T)
  | dilateL {T : Finset (ZMod n × ZMod n)} {v : ℕ} :
      FullClosure T₀ P Q T → Nat.Coprime v Q.card → FullClosure T₀ P Q (dilateLeft v T)

theorem mem_toZModTable {n : ℕ} {T : List Bayonet.Cell} {p : ZMod n × ZMod n} :
    p ∈ toZModTable n T ↔ ∃ q ∈ T, ((q.1 : ZMod n), (q.2 : ZMod n)) = p := by
  simp [toZModTable]

theorem mem_listOfZModTable {n : ℕ} {T : Finset (ZMod n × ZMod n)} {p : Bayonet.Cell} :
    p ∈ listOfZModTable n T ↔ ∃ q ∈ T, (q.1.val, q.2.val) = p := by
  simp [listOfZModTable]

theorem toZModTable_listOfZModTable {n : ℕ} [NeZero n] (T : Finset (ZMod n × ZMod n)) :
    toZModTable n (listOfZModTable n T) = T := by
  ext ⟨a, b⟩
  simp only [mem_toZModTable, mem_listOfZModTable]
  constructor
  · rintro ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, h⟩
    simp only [ZMod.natCast_zmod_val] at h
    rwa [← h]
  · intro h
    refine ⟨(a.val, b.val), ⟨(a, b), h, rfl⟩, ?_⟩
    simp

theorem listOfZModTable_normalized {n : ℕ} (hn : 0 < n) (T : Finset (ZMod n × ZMod n)) :
    ∀ p ∈ listOfZModTable n T, p.1 < n ∧ p.2 < n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  intro p hp
  rcases mem_listOfZModTable.mp hp with ⟨q, _, rfl⟩
  exact ⟨ZMod.val_lt q.1, ZMod.val_lt q.2⟩

theorem listOfZModTable_nodup {n : ℕ} [NeZero n] (T : Finset (ZMod n × ZMod n)) :
    (listOfZModTable n T).Nodup := by
  refine T.nodup_toList.map_on ?_
  intro p _ q _ heq
  exact Prod.ext (ZMod.val_injective n (congrArg Prod.fst heq))
    (ZMod.val_injective n (congrArg Prod.snd heq))

theorem listOfZModTable_length {n : ℕ} (T : Finset (ZMod n × ZMod n)) :
    (listOfZModTable n T).length = T.card := by
  simp [listOfZModTable, Finset.length_toList]

theorem mem_listOfZModTable_iff {n : ℕ} [NeZero n] {T : Finset (ZMod n × ZMod n)}
    {p : Bayonet.Cell} :
    p ∈ listOfZModTable n T ↔ p.1 < n ∧ p.2 < n ∧ ((p.1 : ZMod n), (p.2 : ZMod n)) ∈ T := by
  rw [mem_listOfZModTable]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨ZMod.val_lt a, ZMod.val_lt b, by simpa [ZMod.natCast_zmod_val] using hab⟩
  · rintro ⟨h1, h2, hmem⟩
    refine ⟨((p.1 : ZMod n), (p.2 : ZMod n)), hmem, ?_⟩
    exact Prod.ext (ZMod.val_natCast_of_lt h1) (ZMod.val_natCast_of_lt h2)

theorem mem_gapJoin {n : ℕ} {S T : Finset (ZMod n × ZMod n)} {g : ZMod n}
    {p : ZMod n × ZMod n} :
    p ∈ gapJoin S T g ↔ ∃ j i' : ZMod n, (p.1, j) ∈ S ∧ (i', p.2) ∈ T ∧ j + i' = g := by
  simp only [gapJoin, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨i, j⟩, ⟨i', j'⟩⟩, ⟨⟨hS, hT⟩, hgap⟩, rfl⟩
    exact ⟨j, i', hS, hT, hgap⟩
  · rintro ⟨j, i', hS, hT, hgap⟩
    exact ⟨((p.1, j), (i', p.2)), ⟨⟨hS, hT⟩, hgap⟩, rfl⟩

theorem mem_rightVisible {n : ℕ} {P : Finset (ZMod n)} {T : Finset (ZMod n × ZMod n)}
    {c j : ZMod n} :
    j ∈ rightVisible P T c ↔ ∃ i : ZMod n, (i, j) ∈ T ∧ c - i ∈ P := by
  simp [rightVisible]

theorem mem_leftVisible {n : ℕ} {Q : Finset (ZMod n)} {U : Finset (ZMod n × ZMod n)}
    {e i : ZMod n} :
    i ∈ leftVisible Q U e ↔ ∃ j : ZMod n, (i, j) ∈ U ∧ e - j ∈ Q := by
  simp [leftVisible]

theorem isZModCBC_iff_literalUD {n : ℕ} (hn : 0 < n) {T : Finset (ZMod n × ZMod n)} :
    IsZModCBC n T ↔ T.card = n ∧ Bayonet.LiteralUD (Bayonet.dictionary n (listOfZModTable n T)) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  constructor
  · intro h
    exact ⟨by simpa [listOfZModTable_length] using isCBC_length h, isCBC_literalUD h⟩
  · rintro ⟨hcard, hud⟩
    refine ⟨hn, listOfZModTable_normalized hn T,
      Bayonet.mixed_words_nodup n _ (listOfZModTable_nodup T), ?_, hud⟩
    simpa [Bayonet.mixedWords, listOfZModTable_length] using hcard

theorem isZModCBC_iff_no_return {n : ℕ} (hn : 0 < n) {T : Finset (ZMod n × ZMod n)} :
    IsZModCBC n T ↔ T.card = n ∧ ¬ Bayonet.Path n (listOfZModTable n T) 0 0 := by
  rw [isZModCBC_iff_literalUD hn]
  constructor
  · rintro ⟨hcard, hud⟩
    exact ⟨hcard, no_return_of_literalUD hn (listOfZModTable_normalized hn T) hud⟩
  · rintro ⟨hcard, hnr⟩
    exact ⟨hcard, Bayonet.literal_ud n (listOfZModTable n T) hn (listOfZModTable_normalized hn T) hnr⟩

theorem isZModCBC_toZModTable {n : ℕ} {T₀ : List Bayonet.Cell} (h : Bayonet.IsCBC n T₀) :
    IsZModCBC n (toZModTable n T₀) := by
  have hn : 0 < n := isCBC_pos h
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnorm := isCBC_normalized h
  have hnodup := isCBC_nodup h
  have hlen := isCBC_length h
  have hmem_iff : ∀ p : Bayonet.Cell, p ∈ listOfZModTable n (toZModTable n T₀) ↔ p ∈ T₀ := by
    intro p
    rw [mem_listOfZModTable_iff, mem_toZModTable]
    constructor
    · rintro ⟨_, _, q, hq, hqeq⟩
      have hqn := hnorm q hq
      have h1 : q.1 = p.1 := by
        have := congrArg ZMod.val (congrArg Prod.fst hqeq)
        simpa [ZMod.val_natCast_of_lt hqn.1, ZMod.val_natCast_of_lt (by omega : p.1 < n)] using this
      have h2 : q.2 = p.2 := by
        have := congrArg ZMod.val (congrArg Prod.snd hqeq)
        simpa [ZMod.val_natCast_of_lt hqn.2, ZMod.val_natCast_of_lt (by omega : p.2 < n)] using this
      rcases p with ⟨p1, p2⟩
      rcases q with ⟨q1, q2⟩
      simp only at h1 h2
      subst h1; subst h2
      exact hq
    · intro hp
      exact ⟨(hnorm p hp).1, (hnorm p hp).2, p, hp, rfl⟩
  have hcard : (toZModTable n T₀).card = n := by
    rw [← listOfZModTable_length]
    have hperm : (listOfZModTable n (toZModTable n T₀)).Perm T₀ :=
      (List.perm_ext_iff_of_nodup (listOfZModTable_nodup _) hnodup).mpr hmem_iff
    rw [hperm.length_eq, hlen]
  have hud : Bayonet.LiteralUD (Bayonet.dictionary n (listOfZModTable n (toZModTable n T₀))) := by
    intro xs ys hx hy hflat
    have hdict_eq : ∀ w, w ∈ Bayonet.dictionary n (listOfZModTable n (toZModTable n T₀)) ↔
        w ∈ Bayonet.dictionary n T₀ := by
      intro w
      simp [Bayonet.dictionary, Bayonet.mixedWords, hmem_iff]
    exact isCBC_literalUD h xs ys (fun x hxw => (hdict_eq x).mp (hx x hxw))
      (fun y hyw => (hdict_eq y).mp (hy y hyw)) hflat
  exact (isZModCBC_iff_literalUD hn).mpr ⟨hcard, hud⟩

end DefinitionsAndBridges

section Lemma2CommonBorder

private def tokenCellsCB : List Bayonet.Token → List Bayonet.Cell :=
  List.filterMap (fun | .unary => none | .mixed p => some p)

private theorem tokenCellsCB_replicate_unary (k : ℕ) (xs : List Bayonet.Token) :
    tokenCellsCB (List.replicate k Bayonet.Token.unary ++ xs) = tokenCellsCB xs := by
  induction k with
  | zero => rfl
  | succ k _ => simp [List.replicate_succ, tokenCellsCB]

private def gapRunsCB (n : ℕ) (acc : ℕ) : List Bayonet.Token → List ℕ
  | [] => [acc]
  | .unary :: xs => gapRunsCB n (acc + n) xs
  | .mixed p :: xs => (acc + p.1) :: gapRunsCB n p.2 xs

private theorem gapRunsCB_ne_nil (n acc : ℕ) (xs : List Bayonet.Token) :
    gapRunsCB n acc xs ≠ [] := by
  cases xs with
  | nil => simp [gapRunsCB]
  | cons x xs => cases x <;> simp [gapRunsCB, gapRunsCB_ne_nil]

private def renderRunsCB : List ℕ → Bayonet.Word
  | [] => []
  | [x] => Bayonet.run x
  | x :: y :: rest => Bayonet.run x ++ true :: renderRunsCB (y :: rest)

private theorem renderRunsCB_cons_ne_nil (x : ℕ) {rs : List ℕ} (hrs : rs ≠ []) :
    renderRunsCB (x :: rs) = Bayonet.run x ++ true :: renderRunsCB rs := by
  cases rs with
  | nil => contradiction
  | cons y rest => rfl

private theorem render_eq_renderRunsCB_gapRunsCB (n acc : ℕ) (xs : List Bayonet.Token) :
    Bayonet.run acc ++ Bayonet.render n xs = renderRunsCB (gapRunsCB n acc xs) := by
  induction xs generalizing acc with
  | nil => simp [Bayonet.render, gapRunsCB, renderRunsCB]
  | cons x xs ih =>
    cases x with
    | unary =>
      simp only [Bayonet.render, Bayonet.renderToken, gapRunsCB]
      rw [← List.append_assoc, ← Bayonet.run_add, ih]
    | mixed p =>
      simp only [Bayonet.render, Bayonet.renderToken, gapRunsCB]
      rw [renderRunsCB_cons_ne_nil _ (gapRunsCB_ne_nil n p.2 xs), ← ih]
      rw [← List.append_assoc, ← List.append_assoc, ← Bayonet.run_add,
        List.append_assoc, List.cons_append]

private theorem renderRunsCB_injective {rs₁ rs₂ : List ℕ} (h₁ : rs₁ ≠ []) (h₂ : rs₂ ≠ [])
    (h : renderRunsCB rs₁ = renderRunsCB rs₂) : rs₁ = rs₂ := by
  induction rs₁ generalizing rs₂ with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases rs₂ with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [renderRunsCB] at h
          have hlen := congrArg List.length h
          simp [Bayonet.run] at hlen
          rw [hlen]
        | cons z zs =>
          simp only [renderRunsCB] at h
          exact False.elim (Bayonet.first_b_ne_run h.symm)
    | cons x' xs' =>
      cases rs₂ with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [renderRunsCB] at h
          exact False.elim (Bayonet.first_b_ne_run h)
        | cons y' ys' =>
          simp only [renderRunsCB] at h
          obtain ⟨hxy, htail⟩ := Bayonet.first_b_eq h
          rw [hxy, ih (by simp) (by simp) htail]

private theorem gapRunsCB_eq_of_render_eq {n : ℕ} {xs ys : List Bayonet.Token}
    (h : Bayonet.render n xs = Bayonet.render n ys) :
    gapRunsCB n 0 xs = gapRunsCB n 0 ys := by
  apply renderRunsCB_injective (gapRunsCB_ne_nil n 0 xs) (gapRunsCB_ne_nil n 0 ys)
  rw [← render_eq_renderRunsCB_gapRunsCB, ← render_eq_renderRunsCB_gapRunsCB]
  simpa [Bayonet.run] using h

private theorem gapRunsCB_replicate_unary (n acc k : ℕ) (xs : List Bayonet.Token) :
    gapRunsCB n acc (List.replicate k .unary ++ xs) = gapRunsCB n (acc + k * n) xs := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, gapRunsCB, ih]
    congr 1
    ring

private theorem gapRunsCB_length_eq (n acc : ℕ) (xs : List Bayonet.Token) :
    (gapRunsCB n acc xs).length = (tokenCellsCB xs).length + 1 := by
  induction xs generalizing acc with
  | nil => simp [gapRunsCB, tokenCellsCB]
  | cons x xs ih =>
    cases x with
    | unary => simp [gapRunsCB, tokenCellsCB, ih]
    | mixed p => simp [gapRunsCB, tokenCellsCB, ih]

private theorem eq_of_tokenCellsCB_eq_gapRunsCB_eq {n : ℕ} (hn : 0 < n) :
    ∀ (xs ys : List Bayonet.Token) (acc : ℕ),
      tokenCellsCB xs = tokenCellsCB ys →
      gapRunsCB n acc xs = gapRunsCB n acc ys →
      xs = ys := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | _ N ih =>
    intro ys acc hcells hruns
    have htc_rep : ∀ j : ℕ, tokenCellsCB (List.replicate j Bayonet.Token.unary) = [] := fun j => by
      rw [← List.append_nil (List.replicate j Bayonet.Token.unary)]
      exact tokenCellsCB_replicate_unary j []
    rcases Bayonet.split_tokens xs with ⟨k, rfl⟩ | ⟨k, p, xs', rfl⟩
    · rcases Bayonet.split_tokens ys with ⟨m, rfl⟩ | ⟨m, q, ys', rfl⟩
      · rw [← List.append_nil (List.replicate k Bayonet.Token.unary),
          ← List.append_nil (List.replicate m Bayonet.Token.unary),
          gapRunsCB_replicate_unary, gapRunsCB_replicate_unary] at hruns
        simp only [gapRunsCB, List.cons.injEq, and_true] at hruns
        have hkm : k = m := Nat.mul_right_cancel hn (Nat.add_left_cancel hruns)
        rw [hkm]
      · rw [htc_rep k, tokenCellsCB_replicate_unary] at hcells
        simp [tokenCellsCB] at hcells
    · rcases Bayonet.split_tokens ys with ⟨m, rfl⟩ | ⟨m, q, ys', rfl⟩
      · rw [tokenCellsCB_replicate_unary, htc_rep m] at hcells
        simp [tokenCellsCB] at hcells
      · rw [tokenCellsCB_replicate_unary, tokenCellsCB_replicate_unary] at hcells
        simp only [tokenCellsCB, List.filterMap_cons, List.cons.injEq] at hcells
        obtain ⟨rfl, hcells'⟩ := hcells
        rw [gapRunsCB_replicate_unary, gapRunsCB_replicate_unary] at hruns
        simp only [gapRunsCB, List.cons.injEq] at hruns
        obtain ⟨hhead, htail⟩ := hruns
        have hkm : k = m := Nat.mul_right_cancel hn (Nat.add_left_cancel (Nat.add_right_cancel hhead))
        have hxs_len : xs'.length < N := by
          rw [← hlen]
          simp [List.length_append, List.length_replicate]
          omega
        have hrest := ih xs'.length hxs_len xs' rfl ys' p.2 hcells' htail
        rw [hkm, hrest]

private theorem gapRunsCB_mod_residues (n : ℕ) :
    ∀ (xs : List Bayonet.Token) (acc : ℕ),
      (hne : tokenCellsCB xs ≠ []) →
      let cells := tokenCellsCB xs
      let runs := gapRunsCB n acc xs
      (runs[0]'(List.length_pos_iff.mpr (gapRunsCB_ne_nil n acc xs))) % n =
        (acc + (cells[0]'(List.length_pos_iff.mpr hne)).1) % n ∧
      (∀ k (hk : k + 1 < (tokenCellsCB xs).length),
        (runs[k + 1]'(by change k + 1 < (gapRunsCB n acc xs).length; rw [gapRunsCB_length_eq]; omega)) % n =
          ((cells[k]'(by change k < (tokenCellsCB xs).length; omega)).2 + (cells[k + 1]'(hk)).1) % n) ∧
      (runs[cells.length]'(by change (tokenCellsCB xs).length < (gapRunsCB n acc xs).length; rw [gapRunsCB_length_eq]; omega)) % n =
        (cells[cells.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one)).2 % n := by
  intro xs
  induction xs with
  | nil =>
    intro acc hne
    exact False.elim (hne rfl)
  | cons x xs ih =>
    intro acc hne
    cases x with
    | unary =>
      have hne' : tokenCellsCB xs ≠ [] := by simpa [tokenCellsCB] using hne
      have hlen_xs : 0 < (tokenCellsCB xs).length := List.length_pos_iff.mpr hne'
      have hlen_gr : 0 < (gapRunsCB n (acc + n) xs).length :=
        List.length_pos_iff.mpr (gapRunsCB_ne_nil n (acc + n) xs)
      obtain ⟨h0, hmid, hlast⟩ := ih (acc + n) hne'
      refine ⟨?_, ?_, ?_⟩
      · have hmod : (acc + n + ((tokenCellsCB xs)[0]'hlen_xs).1) % n =
            (acc + ((tokenCellsCB xs)[0]'hlen_xs).1) % n := by
          rw [Nat.add_right_comm]
          exact Nat.add_mod_right _ _
        have h0' : ((gapRunsCB n (acc + n) xs)[0]'hlen_gr) % n =
            (acc + ((tokenCellsCB xs)[0]'hlen_xs).1) % n := h0.trans hmod
        simpa [gapRunsCB, tokenCellsCB] using h0'
      · simpa [gapRunsCB, tokenCellsCB] using hmid
      · simpa [gapRunsCB, tokenCellsCB] using hlast
    | mixed p =>
      by_cases hxs : tokenCellsCB xs = []
      · have hxs_un : ∃ k, xs = List.replicate k .unary := by
          rcases Bayonet.split_tokens xs with ⟨k, hk⟩ | ⟨k, q, xs', hk⟩
          · exact ⟨k, hk⟩
          · exfalso
            rw [hk, tokenCellsCB_replicate_unary] at hxs
            simp [tokenCellsCB] at hxs
        rcases hxs_un with ⟨k, rfl⟩
        refine ⟨by simp [gapRunsCB, tokenCellsCB], ?_, ?_⟩
        · intro r hr
          have htc : tokenCellsCB (List.replicate k Bayonet.Token.unary) = [] := by
            rw [← List.append_nil (List.replicate k Bayonet.Token.unary)]
            exact tokenCellsCB_replicate_unary k []
          simp only [tokenCellsCB, List.filterMap_cons, List.length_cons] at hr
          rw [show (List.filterMap (fun | Bayonet.Token.unary => none | Bayonet.Token.mixed p => some p)
              (List.replicate k Bayonet.Token.unary)) = tokenCellsCB (List.replicate k Bayonet.Token.unary)
              from rfl, htc] at hr
          simp at hr
        · have hgr : gapRunsCB n p.2 (List.replicate k Bayonet.Token.unary) = [p.2 + k * n] := by
            rw [← List.append_nil (List.replicate k Bayonet.Token.unary),
              gapRunsCB_replicate_unary]
            rfl
          simp [gapRunsCB, tokenCellsCB, hgr]
      · obtain ⟨h0, hmid, hlast⟩ := ih p.2 hxs
        refine ⟨by simp [gapRunsCB, tokenCellsCB], ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa [gapRunsCB, tokenCellsCB] using h0
          | succ k =>
            have hk' : k + 1 < (tokenCellsCB xs).length := by simpa [tokenCellsCB] using hk
            simpa [gapRunsCB, tokenCellsCB] using hmid k hk'
        · have hlen_pos : 0 < (tokenCellsCB xs).length := List.length_pos_iff.mpr hxs
          have hget : (p :: tokenCellsCB xs)[(tokenCellsCB xs).length]'(by simp) =
              (tokenCellsCB xs)[(tokenCellsCB xs).length - 1]'(Nat.sub_lt hlen_pos Nat.zero_lt_one) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos.ne'
            simp [hm]
          have hlast'' : (gapRunsCB n p.2 xs)[(tokenCellsCB xs).length]'(by
                rw [gapRunsCB_length_eq]; exact Nat.lt_succ_self _) % n =
              ((p :: tokenCellsCB xs)[(tokenCellsCB xs).length]'(by simp)).2 % n := by
            rw [hget]
            exact hlast
          simpa [gapRunsCB, tokenCellsCB] using hlast''

/-- Pad a chain of normalized `Bayonet.Cell`s with `2*n`-corridor unary blocks so its
    rendered binary word depends only on the initial left, gap residues, and final right. -/
private def padGapTokens (n : ℕ) : List Bayonet.Cell → List Bayonet.Token
  | [] => []
  | [p] => [.mixed p]
  | p :: q :: rest =>
    let k := (2 * n + (p.2 + q.1) % n - (p.2 + q.1)) / n
    .mixed p :: List.replicate k .unary ++ padGapTokens n (q :: rest)

private theorem valid_padGapTokens {n : ℕ} {T₀ : List Bayonet.Cell} :
    ∀ ps : List Bayonet.Cell, (∀ p ∈ ps, p ∈ T₀) → Bayonet.Valid T₀ (padGapTokens n ps)
  | [], _ => by simp [padGapTokens, Bayonet.Valid]
  | [p], hp => by
    intro q hq
    simp only [padGapTokens, List.mem_singleton, Bayonet.Token.mixed.injEq] at hq
    subst hq
    exact hp q (by simp)
  | p :: q :: rest, hp => by
    intro r hr
    simp only [padGapTokens, List.cons_append, List.mem_cons, List.mem_append,
      Bayonet.Token.mixed.injEq] at hr
    rcases hr with rfl | h1 | h2
    · exact hp r (by simp)
    · simp at h1
    · exact valid_padGapTokens (q :: rest) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) r h2

private theorem tokenCellsCB_padGapTokens (n : ℕ) :
    ∀ ps : List Bayonet.Cell, tokenCellsCB (padGapTokens n ps) = ps
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    simp only [padGapTokens, List.cons_append, tokenCellsCB, List.filterMap_cons]
    have h1 := tokenCellsCB_replicate_unary
      ((2 * n + (p.2 + q.1) % n - (p.2 + q.1)) / n) (padGapTokens n (q :: rest))
    change p :: tokenCellsCB (List.replicate ((2 * n + (p.2 + q.1) % n - (p.2 + q.1)) / n)
      Bayonet.Token.unary ++ padGapTokens n (q :: rest)) = p :: q :: rest
    rw [h1, tokenCellsCB_padGapTokens n (q :: rest)]

private def padChainTailRender (n prev : ℕ) : List Bayonet.Cell → Bayonet.Word
  | [] => Bayonet.run prev
  | q :: rest => Bayonet.run (2 * n + (prev + q.1) % n) ++ true :: padChainTailRender n q.2 rest

private def padChainRender (n : ℕ) : List Bayonet.Cell → Bayonet.Word
  | [] => []
  | p :: rest => Bayonet.run p.1 ++ true :: padChainTailRender n p.2 rest

private theorem pad_gap_arith {n a b : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) :
    a + ((2 * n + (a + b) % n - (a + b)) / n) * n + b = 2 * n + (a + b) % n := by
  have hlt : a + b < 2 * n := by omega
  have hdiv_lt : (a + b) / n < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hdm : (a + b) / n * n + (a + b) % n = a + b := by
    rw [mul_comm]
    exact Nat.div_add_mod (a + b) n
  have hdiff : 2 * n + (a + b) % n - (a + b) = (2 - (a + b) / n) * n := by
    rw [Nat.sub_mul]
    omega
  rw [hdiff, Nat.mul_div_cancel _ hn]
  omega

private theorem render_padGapTokens_aux {n : ℕ} (hn : 0 < n) :
    ∀ (ps : List Bayonet.Cell), (∀ p ∈ ps, p.1 < n ∧ p.2 < n) →
      ps ≠ [] →
      Bayonet.render n (padGapTokens n ps) = padChainRender n ps
  | [], _, hne => False.elim (hne rfl)
  | [p], _, _ => by
    simp [padGapTokens, padChainRender, padChainTailRender, Bayonet.render, Bayonet.renderToken]
  | p :: q :: rest, hnorm, _ => by
    have hp := hnorm p (by simp)
    have hq := hnorm q (by simp)
    have hrest : ∀ r ∈ q :: rest, r.1 < n ∧ r.2 < n := fun r hr => hnorm r (List.mem_cons_of_mem _ hr)
    have ih := render_padGapTokens_aux hn (q :: rest) hrest (by simp)
    set k := (2 * n + (p.2 + q.1) % n - (p.2 + q.1)) / n
    have hk_arith : p.2 + k * n + q.1 = 2 * n + (p.2 + q.1) % n :=
      pad_gap_arith hn hp.2 hq.1
    change Bayonet.render n (.mixed p :: List.replicate k .unary ++ padGapTokens n (q :: rest)) =
      padChainRender n (p :: q :: rest)
    rw [List.cons_append, Bayonet.render, Bayonet.renderToken, Bayonet.render_append,
      Bayonet.render_unaries, ih]
    simp only [padChainRender, padChainTailRender, List.append_assoc, List.cons_append]
    congr 1
    rw [List.cons.injEq]
    refine ⟨rfl, ?_⟩
    rw [← List.append_assoc, ← Bayonet.run_add, ← List.append_assoc, ← Bayonet.run_add, hk_arith]

private def chainGapResidues (n : ℕ) : List Bayonet.Cell → List (ZMod n)
  | [] => []
  | [_] => []
  | p :: q :: rest => ((p.2 : ZMod n) + (q.1 : ZMod n)) :: chainGapResidues n (q :: rest)

private theorem nat_eq_of_zmod_eq {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hval := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using hval

private theorem padChainTailRender_congr (n : ℕ) :
    ∀ (ps₁ ps₂ : List Bayonet.Cell) (prev₁ prev₂ : ℕ),
      (∀ p ∈ ps₁, p.1 < n ∧ p.2 < n) →
      (∀ q ∈ ps₂, q.1 < n ∧ q.2 < n) →
      ps₁.length = ps₂.length →
      prev₁ < n → prev₂ < n →
      (ps₁ = [] → (prev₁ : ZMod n) = (prev₂ : ZMod n)) →
      (∀ hne₁ : ps₁ ≠ [], ∀ hne₂ : ps₂ ≠ [],
        ((prev₁ : ZMod n) + ((ps₁.head hne₁).1 : ZMod n)) =
          ((prev₂ : ZMod n) + ((ps₂.head hne₂).1 : ZMod n))) →
      chainGapResidues n ps₁ = chainGapResidues n ps₂ →
      (∀ hne₁ : ps₁ ≠ [], ∀ hne₂ : ps₂ ≠ [],
        ((ps₁.getLast hne₁).2 : ZMod n) = ((ps₂.getLast hne₂).2 : ZMod n)) →
      padChainTailRender n prev₁ ps₁ = padChainTailRender n prev₂ ps₂ := by
  intro ps₁
  induction ps₁ with
  | nil =>
    intro ps₂ prev₁ prev₂ _ _ hlen hp1 hp2 hnil _ _ _
    cases ps₂ with
    | nil =>
      simp only [padChainTailRender, nat_eq_of_zmod_eq hp1 hp2 (hnil rfl)]
    | cons _ _ => simp at hlen
  | cons p₁ rest₁ ih =>
    intro ps₂ prev₁ prev₂ hnorm₁ hnorm₂ hlen hp1 _ _ hhead hgaps hlast
    cases ps₂ with
    | nil => simp at hlen
    | cons p₂ rest₂ =>
      have hp₁ := hnorm₁ p₁ (by simp)
      have hp₂ := hnorm₂ p₂ (by simp)
      have hhead0 := hhead (by simp) (by simp)
      simp only [List.head_cons] at hhead0
      have hsum : ((prev₁ + p₁.1 : ℕ) : ZMod n) = ((prev₂ + p₂.1 : ℕ) : ZMod n) := by
        push_cast; exact hhead0
      have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hp1
      have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
      have hmod : (prev₁ + p₁.1) % n = (prev₂ + p₂.1) % n := by
        have hval := congrArg ZMod.val hsum
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
      simp only [padChainTailRender, hmod]
      congr 2
      have hrest₁ : ∀ r ∈ rest₁, r.1 < n ∧ r.2 < n := fun r hr => hnorm₁ r (List.mem_cons_of_mem _ hr)
      have hrest₂ : ∀ r ∈ rest₂, r.1 < n ∧ r.2 < n := fun r hr => hnorm₂ r (List.mem_cons_of_mem _ hr)
      have hlen' : rest₁.length = rest₂.length := by simpa using hlen
      apply ih rest₂ p₁.2 p₂.2 hrest₁ hrest₂ hlen' hp₁.2 hp₂.2
      · intro hnil₁
        have hnil₂ : rest₂ = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen', hnil₁]; rfl)
        subst hnil₁; subst hnil₂
        exact hlast (by simp) (by simp)
      · intro hr₁ hr₂
        cases rest₁ with
        | nil => contradiction
        | cons q₁ qs₁ =>
          cases rest₂ with
          | nil => contradiction
          | cons q₂ qs₂ =>
            have hg := hgaps
            simp only [chainGapResidues, List.cons.injEq] at hg
            simpa using hg.1
      · cases rest₁ with
        | nil =>
          cases rest₂ with
          | nil => rfl
          | cons _ _ => simp at hlen'
        | cons q₁ qs₁ =>
          cases rest₂ with
          | nil => simp at hlen'
          | cons q₂ qs₂ =>
            have hg := hgaps
            simp only [chainGapResidues, List.cons.injEq] at hg
            exact hg.2
      · intro hr₁ hr₂
        have hl := hlast (by simp) (by simp)
        simpa [List.getLast_cons hr₁, List.getLast_cons hr₂] using hl

private theorem padChainRender_congr (n : ℕ) :
    ∀ (ps₁ ps₂ : List Bayonet.Cell),
      (∀ p ∈ ps₁, p.1 < n ∧ p.2 < n) →
      (∀ q ∈ ps₂, q.1 < n ∧ q.2 < n) →
      ps₁.length = ps₂.length →
      (∀ hne₁ : ps₁ ≠ [], ∀ hne₂ : ps₂ ≠ [],
        ((ps₁.head hne₁).1 : ZMod n) = ((ps₂.head hne₂).1 : ZMod n)) →
      chainGapResidues n ps₁ = chainGapResidues n ps₂ →
      (∀ hne₁ : ps₁ ≠ [], ∀ hne₂ : ps₂ ≠ [],
        ((ps₁.getLast hne₁).2 : ZMod n) = ((ps₂.getLast hne₂).2 : ZMod n)) →
      padChainRender n ps₁ = padChainRender n ps₂ := by
  intro ps₁ ps₂ hnorm₁ hnorm₂ hlen hhead hgaps hlast
  cases ps₁ with
  | nil =>
    cases ps₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p₁ rest₁ =>
    cases ps₂ with
    | nil => simp at hlen
    | cons p₂ rest₂ =>
      have hp₁ := hnorm₁ p₁ (by simp)
      have hp₂ := hnorm₂ p₂ (by simp)
      have hh := nat_eq_of_zmod_eq hp₁.1 hp₂.1 (by simpa using hhead (by simp) (by simp))
      simp only [padChainRender, hh]
      congr 2
      have hrest₁ : ∀ r ∈ rest₁, r.1 < n ∧ r.2 < n := fun r hr => hnorm₁ r (List.mem_cons_of_mem _ hr)
      have hrest₂ : ∀ r ∈ rest₂, r.1 < n ∧ r.2 < n := fun r hr => hnorm₂ r (List.mem_cons_of_mem _ hr)
      have hlen' : rest₁.length = rest₂.length := by simpa using hlen
      apply padChainTailRender_congr n rest₁ rest₂ p₁.2 p₂.2 hrest₁ hrest₂ hlen' hp₁.2 hp₂.2
      · intro hr₁
        have hr₂ : rest₂ = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen', hr₁]; rfl)
        subst hr₁; subst hr₂
        exact hlast (by simp) (by simp)
      · intro hr₁ hr₂
        cases rest₁ with
        | nil => contradiction
        | cons q₁ qs₁ =>
          cases rest₂ with
          | nil => contradiction
          | cons q₂ qs₂ =>
            have hg := hgaps
            simp only [chainGapResidues, List.cons.injEq] at hg
            simpa using hg.1
      · cases rest₁ with
        | nil =>
          cases rest₂ with
          | nil => rfl
          | cons _ _ => simp at hlen'
        | cons q₁ qs₁ =>
          cases rest₂ with
          | nil => simp at hlen'
          | cons q₂ qs₂ =>
            have hg := hgaps
            simp only [chainGapResidues, List.cons.injEq] at hg
            exact hg.2
      · intro hr₁ hr₂
        have hl := hlast (by simp) (by simp)
        simpa [List.getLast_cons hr₁, List.getLast_cons hr₂] using hl

private theorem chainGapResidues_append {n : ℕ} :
    ∀ (ps₁ ps₂ : List Bayonet.Cell) (hne₁ : ps₁ ≠ []) (hne₂ : ps₂ ≠ []),
      chainGapResidues n (ps₁ ++ ps₂) =
        chainGapResidues n ps₁ ++
          [((ps₁.getLast hne₁).2 : ZMod n) + ((ps₂.head hne₂).1 : ZMod n)] ++
          chainGapResidues n ps₂ := by
  intro ps₁
  induction ps₁ with
  | nil => intro _ hne₁ _; contradiction
  | cons p₁ rest₁ ih =>
    intro ps₂ _ hne₂
    cases rest₁ with
    | nil =>
      cases ps₂ with
      | nil => contradiction
      | cons q₂ qs₂ => simp [chainGapResidues]
    | cons q₁ qs₁ =>
      have hne₁' : q₁ :: qs₁ ≠ [] := by simp
      have ih' := ih ps₂ hne₁' hne₂
      simp only [List.cons_append, chainGapResidues, List.getLast_cons hne₁'] at ih' ⊢
      rw [ih']

/-- `T` is chain-represented over `T₀` with fixed internal gap list `gs`:
    every `(i, j) ∈ T` lifts to a `T₀`-chain of length `gs.length + 1`. -/
private def ChainRepresented {n : ℕ} (T₀ : List Bayonet.Cell) (T : Finset (ZMod n × ZMod n)) : Prop :=
  ∃ gs : List (ZMod n), ∀ i j : ZMod n, (i, j) ∈ T →
    ∃ ps : List Bayonet.Cell, ps.length = gs.length + 1 ∧
      (∀ p ∈ ps, p ∈ T₀) ∧
      (∀ hne : ps ≠ [], ((ps.head hne).1 : ZMod n) = i) ∧
      chainGapResidues n ps = gs ∧
      (∀ hne : ps ≠ [], ((ps.getLast hne).2 : ZMod n) = j)

private theorem chainRepresented_base {n : ℕ} {T₀ : List Bayonet.Cell} :
    ChainRepresented T₀ (toZModTable n T₀) := by
  refine ⟨[], fun i j hij => ?_⟩
  rcases mem_toZModTable.mp hij with ⟨p, hp, hp_eq⟩
  refine ⟨[p], rfl, fun q hq => ?_, ?_, rfl, ?_⟩
  · simp only [List.mem_singleton] at hq
    rwa [hq]
  · intro _
    exact congrArg Prod.fst hp_eq
  · intro _
    exact congrArg Prod.snd hp_eq

private theorem chainRepresented_join {n : ℕ} {T₀ : List Bayonet.Cell}
    {S U : Finset (ZMod n × ZMod n)} (hS : ChainRepresented T₀ S) (hU : ChainRepresented T₀ U)
    (g : ZMod n) :
    ChainRepresented T₀ (gapJoin S U g) := by
  obtain ⟨gs₁, hS'⟩ := hS
  obtain ⟨gs₂, hU'⟩ := hU
  refine ⟨gs₁ ++ [g] ++ gs₂, fun i j' hij' => ?_⟩
  rcases mem_gapJoin.mp hij' with ⟨j, i', hSmem, hUmem, hgap⟩
  obtain ⟨ps₁, hlen₁, hp₁, hhead₁, hgaps₁, hlast₁⟩ := hS' i j hSmem
  obtain ⟨ps₂, hlen₂, hp₂, hhead₂, hgaps₂, hlast₂⟩ := hU' i' j' hUmem
  have hne₁ : ps₁ ≠ [] := List.ne_nil_of_length_eq_add_one hlen₁
  have hne₂ : ps₂ ≠ [] := List.ne_nil_of_length_eq_add_one hlen₂
  refine ⟨ps₁ ++ ps₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hlen₁, hlen₂]; omega
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hp₁ p hp
    · exact hp₂ p hp
  · intro hne
    rw [List.head_append_of_ne_nil hne₁]
    exact hhead₁ hne₁
  · rw [chainGapResidues_append ps₁ ps₂ hne₁ hne₂, hgaps₁, hgaps₂, hlast₁ hne₁, hhead₂ hne₂, hgap]
  · intro hne
    rw [List.getLast_append_of_ne_nil _ hne₂]
    exact hlast₂ hne₂

private theorem chain_eq_of_residues {n : ℕ} {T₀ : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T₀)
    {ps₁ ps₂ : List Bayonet.Cell}
    (hps₁ : ∀ p ∈ ps₁, p ∈ T₀) (hps₂ : ∀ q ∈ ps₂, q ∈ T₀)
    (hne₁ : ps₁ ≠ []) (hne₂ : ps₂ ≠ [])
    (hlen : ps₁.length = ps₂.length)
    (hhead : ((ps₁.head hne₁).1 : ZMod n) = ((ps₂.head hne₂).1 : ZMod n))
    (hgaps : chainGapResidues n ps₁ = chainGapResidues n ps₂)
    (hlast : ((ps₁.getLast hne₁).2 : ZMod n) = ((ps₂.getLast hne₂).2 : ZMod n)) :
    ps₁ = ps₂ := by
  have hn := isCBC_pos hCBC
  have hnorm := isCBC_normalized hCBC
  have hnorm₁ : ∀ p ∈ ps₁, p.1 < n ∧ p.2 < n := fun p hp => hnorm p (hps₁ p hp)
  have hnorm₂ : ∀ q ∈ ps₂, q.1 < n ∧ q.2 < n := fun q hq => hnorm q (hps₂ q hq)
  have hrender : Bayonet.render n (padGapTokens n ps₁) = Bayonet.render n (padGapTokens n ps₂) := by
    rw [render_padGapTokens_aux hn ps₁ hnorm₁ hne₁, render_padGapTokens_aux hn ps₂ hnorm₂ hne₂]
    exact padChainRender_congr n ps₁ ps₂ hnorm₁ hnorm₂ hlen (fun _ _ => hhead) hgaps (fun _ _ => hlast)
  have hud := Bayonet.render_ud n T₀ hn hnorm (isCBC_no_return hCBC)
    (valid_padGapTokens ps₁ hps₁) (valid_padGapTokens ps₂ hps₂) hrender
  have hcells := congrArg tokenCellsCB hud
  rwa [tokenCellsCB_padGapTokens, tokenCellsCB_padGapTokens] at hcells

private theorem hasUniqueJoin_of_chainRepresented {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀) {S U : Finset (ZMod n × ZMod n)}
    (hS : ChainRepresented T₀ S) (hU : ChainRepresented T₀ U) (g : ZMod n) :
    HasUniqueJoin S U g := by
  obtain ⟨gs₁, hS'⟩ := hS
  obtain ⟨gs₂, hU'⟩ := hU
  intro i j₁ j₂ i'₁ i'₂ j' hS1 hU1 hgap1 hS2 hU2 hgap2
  obtain ⟨ps₁, hlen₁, hp₁, hhead₁, hgaps₁, hlast₁⟩ := hS' i j₁ hS1
  obtain ⟨qs₁, hlenq₁, hq₁, hheadq₁, hgapsq₁, hlastq₁⟩ := hU' i'₁ j' hU1
  obtain ⟨ps₂, hlen₂, hp₂, hhead₂, hgaps₂, hlast₂⟩ := hS' i j₂ hS2
  obtain ⟨qs₂, hlenq₂, hq₂, hheadq₂, hgapsq₂, hlastq₂⟩ := hU' i'₂ j' hU2
  have hne_p₁ : ps₁ ≠ [] := List.ne_nil_of_length_eq_add_one hlen₁
  have hne_q₁ : qs₁ ≠ [] := List.ne_nil_of_length_eq_add_one hlenq₁
  have hne_p₂ : ps₂ ≠ [] := List.ne_nil_of_length_eq_add_one hlen₂
  have hne_q₂ : qs₂ ≠ [] := List.ne_nil_of_length_eq_add_one hlenq₂
  have hcat_eq : ps₁ ++ qs₁ = ps₂ ++ qs₂ := by
    refine chain_eq_of_residues hCBC ?_ ?_ (List.append_ne_nil_of_left_ne_nil hne_p₁ _)
      (List.append_ne_nil_of_left_ne_nil hne_p₂ _) ?_ ?_ ?_ ?_
    · intro p hp; rcases List.mem_append.mp hp with hp | hp; exact hp₁ p hp; exact hq₁ p hp
    · intro p hp; rcases List.mem_append.mp hp with hp | hp; exact hp₂ p hp; exact hq₂ p hp
    · simp only [List.length_append, hlen₁, hlenq₁, hlen₂, hlenq₂]
    · rw [List.head_append_of_ne_nil hne_p₁, List.head_append_of_ne_nil hne_p₂,
        hhead₁ hne_p₁, hhead₂ hne_p₂]
    · rw [chainGapResidues_append ps₁ qs₁ hne_p₁ hne_q₁,
        chainGapResidues_append ps₂ qs₂ hne_p₂ hne_q₂,
        hgaps₁, hgapsq₁, hgaps₂, hgapsq₂, hlast₁ hne_p₁, hheadq₁ hne_q₁,
        hlast₂ hne_p₂, hheadq₂ hne_q₂, hgap1, hgap2]
    · rw [List.getLast_append_of_ne_nil _ hne_q₁, List.getLast_append_of_ne_nil _ hne_q₂,
        hlastq₁ hne_q₁, hlastq₂ hne_q₂]
  have hp_eq : ps₁ = ps₂ := List.append_inj_left hcat_eq (by omega)
  have hq_eq : qs₁ = qs₂ := List.append_inj_right hcat_eq (by omega)
  constructor
  · have hl1 := hlast₁ hne_p₁
    have hl2 := hlast₂ hne_p₂
    have hgl := congrArg List.getLast? hp_eq
    rw [List.getLast?_eq_some_getLast hne_p₁, List.getLast?_eq_some_getLast hne_p₂] at hgl
    rw [← hl1, ← hl2, Option.some.inj hgl]
  · have hh1 := hheadq₁ hne_q₁
    have hh2 := hheadq₂ hne_q₂
    have hhd := congrArg List.head? hq_eq
    rw [List.head?_eq_some_head hne_q₁, List.head?_eq_some_head hne_q₂] at hhd
    rw [← hh1, ← hh2, Option.some.inj hhd]

private noncomputable def expandCells {n : ℕ} {T₀ : List Bayonet.Cell}
    {T : Finset (ZMod n × ZMod n)} (hT : ChainRepresented T₀ T) :
    List Bayonet.Cell → List Bayonet.Cell :=
  List.flatMap fun p =>
    if h : ((p.1 : ZMod n), (p.2 : ZMod n)) ∈ T then
      Classical.choose (hT.choose_spec (p.1 : ZMod n) (p.2 : ZMod n) h)
    else []

private theorem literalUD_of_chainRepresented {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀) {T : Finset (ZMod n × ZMod n)}
    (hT : ChainRepresented T₀ T) :
    Bayonet.LiteralUD (Bayonet.dictionary n (listOfZModTable n T)) := by
  have hn := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨gs, hspec⟩ := hT
  let lift : Bayonet.Cell → List Bayonet.Cell := fun p =>
    if h : ((p.1 : ZMod n), (p.2 : ZMod n)) ∈ T then
      Classical.choose (hspec (p.1 : ZMod n) (p.2 : ZMod n) h)
    else []
  have hlift_spec : ∀ p ∈ listOfZModTable n T,
      let ps := lift p
      ps.length = gs.length + 1 ∧ (∀ q ∈ ps, q ∈ T₀) ∧
      (∀ hne : ps ≠ [], ((ps.head hne).1 : ZMod n) = (p.1 : ZMod n)) ∧
      chainGapResidues n ps = gs ∧
      (∀ hne : ps ≠ [], ((ps.getLast hne).2 : ZMod n) = (p.2 : ZMod n)) := by
    intro p hp
    have hmem : ((p.1 : ZMod n), (p.2 : ZMod n)) ∈ T := (mem_listOfZModTable_iff.mp hp).2.2
    dsimp only [lift]
    rw [dite_eq_left hmem]
    exact Classical.choose_spec (hspec (p.1 : ZMod n) (p.2 : ZMod n) hmem)
  have hflat_props : ∀ (cs : List Bayonet.Cell),
      (∀ p ∈ cs, p ∈ listOfZModTable n T) →
      cs ≠ [] →
      (cs.flatMap lift).length = cs.length * (gs.length + 1) ∧
      (∀ q ∈ cs.flatMap lift, q ∈ T₀) ∧
      (∀ hne : cs.flatMap lift ≠ [], ∀ hcs : cs ≠ [],
        (((cs.flatMap lift).head hne).1 : ZMod n) = ((cs.head hcs).1 : ZMod n)) ∧
      (∀ hne : cs.flatMap lift ≠ [], ∀ hcs : cs ≠ [],
        (((cs.flatMap lift).getLast hne).2 : ZMod n) = ((cs.getLast hcs).2 : ZMod n)) := by
    intro cs
    induction cs with
    | nil => intro _ hne; contradiction
    | cons c cs' ih =>
      intro hcs _
      have hc := hlift_spec c (hcs c (by simp))
      have hc_ne : lift c ≠ [] := List.ne_nil_of_length_eq_add_one hc.1
      cases cs' with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton,
          one_mul, List.head_cons, List.getLast_singleton]
        exact ⟨hc.1, hc.2.1, fun h _ => hc.2.2.1 h, fun h _ => hc.2.2.2.2 h⟩
      | cons c₂ cs'' =>
        have hcs' : ∀ p ∈ c₂ :: cs'', p ∈ listOfZModTable n T :=
          fun p hp => hcs p (List.mem_cons_of_mem _ hp)
        obtain ⟨ih_len, ih_mem, ih_head, ih_last⟩ := ih hcs' (by simp)
        have htail_ne : (c₂ :: cs'').flatMap lift ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [ih_len] at this
          simp at this
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_cons, List.length_append, hc.1, ih_len]
          simp only [List.length_cons]
          ring
        · intro q hq
          rw [List.flatMap_cons] at hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hc.2.1 q hq
          · exact ih_mem q hq
        · intro hne _
          change (((lift c ++ (c₂ :: cs'').flatMap lift).head (by simpa [List.flatMap_cons] using hne)).1 : ZMod n) =
            (c.1 : ZMod n)
          rw [List.head_append_of_ne_nil hc_ne]
          exact hc.2.2.1 hc_ne
        · intro hne hcs_ne
          change (((lift c ++ (c₂ :: cs'').flatMap lift).getLast (by simpa [List.flatMap_cons] using hne)).2 : ZMod n) =
            (((c :: c₂ :: cs'').getLast hcs_ne).2 : ZMod n)
          rw [List.getLast_append_of_ne_nil _ htail_ne]
          have := ih_last htail_ne (by simp)
          simpa [List.getLast_cons (by simp : c₂ :: cs'' ≠ [])] using this
  have hflat_gaps : ∀ (cs₁ cs₂ : List Bayonet.Cell),
      (∀ p ∈ cs₁, p ∈ listOfZModTable n T) →
      (∀ p ∈ cs₂, p ∈ listOfZModTable n T) →
      cs₁.length = cs₂.length →
      chainGapResidues n cs₁ = chainGapResidues n cs₂ →
      chainGapResidues n (cs₁.flatMap lift) = chainGapResidues n (cs₂.flatMap lift) := by
    intro cs₁
    induction cs₁ with
    | nil =>
      intro cs₂ _ _ hlen _
      cases cs₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons c₁ rest₁ ih =>
      intro cs₂ hcs₁ hcs₂ hlen hgaps
      cases cs₂ with
      | nil => simp at hlen
      | cons c₂ rest₂ =>
        have hc₁ := hlift_spec c₁ (hcs₁ c₁ (by simp))
        have hc₂ := hlift_spec c₂ (hcs₂ c₂ (by simp))
        have hc₁_ne : lift c₁ ≠ [] := List.ne_nil_of_length_eq_add_one hc₁.1
        have hc₂_ne : lift c₂ ≠ [] := List.ne_nil_of_length_eq_add_one hc₂.1
        cases rest₁ with
        | nil =>
          cases rest₂ with
          | nil =>
            simp [hc₁.2.2.2.1, hc₂.2.2.2.1]
          | cons _ _ => simp at hlen
        | cons d₁ ds₁ =>
          cases rest₂ with
          | nil => simp at hlen
          | cons d₂ ds₂ =>
            have hrest₁ : ∀ p ∈ d₁ :: ds₁, p ∈ listOfZModTable n T :=
              fun p hp => hcs₁ p (List.mem_cons_of_mem _ hp)
            have hrest₂ : ∀ p ∈ d₂ :: ds₂, p ∈ listOfZModTable n T :=
              fun p hp => hcs₂ p (List.mem_cons_of_mem _ hp)
            have h1 := hflat_props (d₁ :: ds₁) hrest₁ (by simp)
            have h2 := hflat_props (d₂ :: ds₂) hrest₂ (by simp)
            have hne₁ : (d₁ :: ds₁).flatMap lift ≠ [] := by
              intro h0; have := congrArg List.length h0; rw [h1.1] at this; simp at this
            have hne₂ : (d₂ :: ds₂).flatMap lift ≠ [] := by
              intro h0; have := congrArg List.length h0; rw [h2.1] at this; simp at this
            change chainGapResidues n (lift c₁ ++ (d₁ :: ds₁).flatMap lift) =
              chainGapResidues n (lift c₂ ++ (d₂ :: ds₂).flatMap lift)
            rw [chainGapResidues_append (lift c₁) ((d₁ :: ds₁).flatMap lift) hc₁_ne hne₁,
              chainGapResidues_append (lift c₂) ((d₂ :: ds₂).flatMap lift) hc₂_ne hne₂]
            rw [hc₁.2.2.2.1, hc₂.2.2.2.1, hc₁.2.2.2.2 hc₁_ne, hc₂.2.2.2.2 hc₂_ne]
            rw [h1.2.2.1 hne₁ (by simp), h2.2.2.1 hne₂ (by simp)]
            have hg := hgaps
            simp only [chainGapResidues, List.cons.injEq, List.head_cons] at hg ⊢
            rw [hg.1, ih (d₂ :: ds₂) hrest₁ hrest₂ (by simpa using hlen) hg.2]
  intro xs ys hxs hys hflat
  obtain ⟨ts, hts, rfl⟩ := Bayonet.parse_as_tokens n (listOfZModTable n T) xs hxs
  obtain ⟨us, hus, rfl⟩ := Bayonet.parse_as_tokens n (listOfZModTable n T) ys hys
  rw [← Bayonet.render_eq_flatten, ← Bayonet.render_eq_flatten] at hflat
  have hruns : gapRunsCB n 0 ts = gapRunsCB n 0 us := gapRunsCB_eq_of_render_eq hflat
  let cs₁ := tokenCellsCB ts
  let cs₂ := tokenCellsCB us
  have hlen_cs : cs₁.length = cs₂.length := by
    have h1 := congrArg List.length hruns
    rw [gapRunsCB_length_eq, gapRunsCB_length_eq] at h1
    change cs₁.length + 1 = cs₂.length + 1 at h1
    omega
  have hcs_eq : cs₁ = cs₂ := by
    by_cases hcs0 : cs₁ = []
    · have hcs20 : cs₂ = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen_cs, hcs0]; rfl)
      rw [hcs0, hcs20]
    · have hcs20 : cs₂ ≠ [] := fun h => hcs0 (List.eq_nil_of_length_eq_zero (by rw [hlen_cs, h]; rfl))
      have hcs₁T : ∀ p ∈ cs₁, p ∈ listOfZModTable n T := by
        intro p hp
        rcases List.mem_filterMap.mp hp with ⟨t, ht, hpt⟩
        cases t with
        | unary => simp at hpt
        | mixed c => simp only [Option.some.injEq] at hpt; exact hts p (by rwa [← hpt])
      have hcs₂T : ∀ p ∈ cs₂, p ∈ listOfZModTable n T := by
        intro p hp
        rcases List.mem_filterMap.mp hp with ⟨t, ht, hpt⟩
        cases t with
        | unary => simp at hpt
        | mixed c => simp only [Option.some.injEq] at hpt; exact hus p (by rwa [← hpt])
      obtain ⟨hp0, hpmid, hplast⟩ := gapRunsCB_mod_residues n ts 0 hcs0
      obtain ⟨hq0, hqmid, hqlast⟩ := gapRunsCB_mod_residues n us 0 hcs20
      have hhead_cs : ((cs₁.head hcs0).1 : ZMod n) = ((cs₂.head hcs20).1 : ZMod n) := by
        have hpos₁ : 0 < cs₁.length := List.length_pos_iff.mpr hcs0
        have hpos₂ : 0 < cs₂.length := List.length_pos_iff.mpr hcs20
        have hr0 : (gapRunsCB n 0 ts)[0]'(List.length_pos_iff.mpr (gapRunsCB_ne_nil n 0 ts)) =
            (gapRunsCB n 0 us)[0]'(List.length_pos_iff.mpr (gapRunsCB_ne_nil n 0 us)) := by
          simp_rw [hruns]
        have hmod := hp0.symm.trans ((congrArg (· % n) hr0).trans hq0)
        simp only [Nat.zero_add] at hmod
        rw [← List.head_eq_getElem hcs0, ← List.head_eq_getElem hcs20] at hmod
        have hlt₁ := (listOfZModTable_normalized hn T _ (hcs₁T _ (List.head_mem hcs0))).1
        have hlt₂ := (listOfZModTable_normalized hn T _ (hcs₂T _ (List.head_mem hcs20))).1
        rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
        rw [hmod]
      have hlast_cs : ((cs₁.getLast hcs0).2 : ZMod n) = ((cs₂.getLast hcs20).2 : ZMod n) := by
        have hpos₁ : 0 < cs₁.length := List.length_pos_iff.mpr hcs0
        have hpos₂ : 0 < cs₂.length := List.length_pos_iff.mpr hcs20
        have hrl : (gapRunsCB n 0 ts)[cs₁.length]'(by rw [gapRunsCB_length_eq]; exact Nat.lt_succ_self _) =
            (gapRunsCB n 0 us)[cs₂.length]'(by rw [gapRunsCB_length_eq]; exact Nat.lt_succ_self _) := by
          simp_rw [hruns, hlen_cs]
        have hmod := hplast.symm.trans ((congrArg (· % n) hrl).trans hqlast)
        rw [← List.getLast_eq_getElem hcs0, ← List.getLast_eq_getElem hcs20] at hmod
        have hlt₁ := (listOfZModTable_normalized hn T _ (hcs₁T _ (List.getLast_mem hcs0))).2
        have hlt₂ := (listOfZModTable_normalized hn T _ (hcs₂T _ (List.getLast_mem hcs20))).2
        rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
        rw [hmod]
      have hmid_cs : ∀ k (hk : k + 1 < cs₁.length),
          ((cs₁[k]'(by omega)).2 : ZMod n) + ((cs₁[k + 1]'hk).1 : ZMod n) =
            ((cs₂[k]'(by omega)).2 : ZMod n) + ((cs₂[k + 1]'(by omega)).1 : ZMod n) := by
        intro k hk
        have hk2 : k + 1 < cs₂.length := by omega
        have hrk : (gapRunsCB n 0 ts)[k + 1]'(by rw [gapRunsCB_length_eq]; exact Nat.lt_succ_of_lt hk) =
            (gapRunsCB n 0 us)[k + 1]'(by rw [gapRunsCB_length_eq]; exact Nat.lt_succ_of_lt hk2) := by
          simp_rw [hruns]
        have hmod := (hpmid k hk).symm.trans ((congrArg (· % n) hrk).trans (hqmid k hk2))
        have hsum : ((cs₁[k].2 + cs₁[k + 1].1 : ℕ) : ZMod n) = ((cs₂[k].2 + cs₂[k + 1].1 : ℕ) : ZMod n) := by
          apply ZMod.val_injective n
          rw [ZMod.val_natCast, ZMod.val_natCast]
          exact hmod
        push_cast at hsum
        exact hsum
      have hgaps_cs : chainGapResidues n cs₁ = chainGapResidues n cs₂ := by
        have aux : ∀ (l₁ l₂ : List Bayonet.Cell) (hl : l₁.length = l₂.length),
            (∀ k (hk : k + 1 < l₁.length),
              ((l₁[k]'(by omega)).2 : ZMod n) + ((l₁[k + 1]'hk).1 : ZMod n) =
                ((l₂[k]'(by omega)).2 : ZMod n) + ((l₂[k + 1]'(by omega)).1 : ZMod n)) →
            chainGapResidues n l₁ = chainGapResidues n l₂ := by
          intro l₁
          induction l₁ with
          | nil =>
            intro l₂ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
          | cons a₁ rest₁ ih_l =>
            intro l₂ hl hm
            cases l₂ with
            | nil => simp at hl
            | cons a₂ rest₂ =>
              cases rest₁ with
              | nil =>
                cases rest₂ with
                | nil => rfl
                | cons _ _ => simp at hl
              | cons b₁ bs₁ =>
                cases rest₂ with
                | nil => simp at hl
                | cons b₂ bs₂ =>
                  simp only [chainGapResidues, List.cons.injEq]
                  refine ⟨by simpa using hm 0 (by simp), ih_l (b₂ :: bs₂) (by simpa using hl) ?_⟩
                  intro k hk
                  exact hm (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
        exact aux cs₁ cs₂ hlen_cs (fun k hk => hmid_cs k hk)
      have h1 := hflat_props cs₁ hcs₁T hcs0
      have h2 := hflat_props cs₂ hcs₂T hcs20
      have hne₁ : cs₁.flatMap lift ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [h1.1] at this; simp [hcs0] at this
      have hne₂ : cs₂.flatMap lift ≠ [] := by
        intro h0; have := congrArg List.length h0; rw [h2.1] at this; simp [hcs20] at this
      have hflat_eq : cs₁.flatMap lift = cs₂.flatMap lift := by
        apply chain_eq_of_residues hCBC h1.2.1 h2.2.1 hne₁ hne₂
        · rw [h1.1, h2.1, hlen_cs]
        · rw [h1.2.2.1 hne₁ hcs0, h2.2.2.1 hne₂ hcs20]; exact hhead_cs
        · exact hflat_gaps cs₁ cs₂ hcs₁T hcs₂T hlen_cs hgaps_cs
        · rw [h1.2.2.2 hne₁ hcs0, h2.2.2.2 hne₂ hcs20]; exact hlast_cs
      have hinj_cells : ∀ (l₁ l₂ : List Bayonet.Cell),
          (∀ p ∈ l₁, p ∈ listOfZModTable n T) →
          (∀ p ∈ l₂, p ∈ listOfZModTable n T) →
          l₁.length = l₂.length →
          l₁.flatMap lift = l₂.flatMap lift →
          l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ _ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
        | cons x₁ xs₁ ih_r =>
          intro l₂ hl₁ hl₂ hl hfm
          cases l₂ with
          | nil => simp at hl
          | cons x₂ xs₂ =>
            have hx₁ := hlift_spec x₁ (hl₁ x₁ (by simp))
            have hx₂ := hlift_spec x₂ (hl₂ x₂ (by simp))
            simp only [List.flatMap_cons] at hfm
            have hlift_eq : lift x₁ = lift x₂ := List.append_inj_left hfm (by omega)
            have htail_eq : xs₁.flatMap lift = xs₂.flatMap lift := List.append_inj_right hfm (by omega)
            have hx₁_ne : lift x₁ ≠ [] := List.ne_nil_of_length_eq_add_one hx₁.1
            have hx₂_ne : lift x₂ ≠ [] := List.ne_nil_of_length_eq_add_one hx₂.1
            have hfst : (x₁.1 : ZMod n) = (x₂.1 : ZMod n) := by
              have hhd := congrArg List.head? hlift_eq
              rw [List.head?_eq_some_head hx₁_ne, List.head?_eq_some_head hx₂_ne] at hhd
              rw [← hx₁.2.2.1 hx₁_ne, ← hx₂.2.2.1 hx₂_ne, Option.some.inj hhd]
            have hsnd : (x₁.2 : ZMod n) = (x₂.2 : ZMod n) := by
              have hgl := congrArg List.getLast? hlift_eq
              rw [List.getLast?_eq_some_getLast hx₁_ne, List.getLast?_eq_some_getLast hx₂_ne] at hgl
              rw [← hx₁.2.2.2.2 hx₁_ne, ← hx₂.2.2.2.2 hx₂_ne, Option.some.inj hgl]
            have hn₁ := listOfZModTable_normalized hn T x₁ (hl₁ x₁ (by simp))
            have hn₂ := listOfZModTable_normalized hn T x₂ (hl₂ x₂ (by simp))
            have hx_eq : x₁ = x₂ := Prod.ext (nat_eq_of_zmod_eq hn₁.1 hn₂.1 hfst)
              (nat_eq_of_zmod_eq hn₁.2 hn₂.2 hsnd)
            rw [hx_eq, ih_r xs₂ (fun p hp => hl₁ p (List.mem_cons_of_mem _ hp))
              (fun p hp => hl₂ p (List.mem_cons_of_mem _ hp)) (by simpa using hl) htail_eq]
      exact hinj_cells cs₁ cs₂ hcs₁T hcs₂T hlen_cs hflat_eq
  rw [eq_of_tokenCellsCB_eq_gapRunsCB_eq hn ts us 0 hcs_eq hruns]

private theorem pow_succ_ge_lin_mulCB (a t : ℕ) :
    (a + t + 1) * a ^ t ≤ (a + 1) ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      (a + (t + 1) + 1) * a ^ (t + 1)
          = ((a + t + 2) * a) * a ^ t := by ring
      _ ≤ ((a + 1) * (a + t + 1)) * a ^ t := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (a + 1) * ((a + t + 1) * a ^ t) := by ring
      _ ≤ (a + 1) * (a + 1) ^ (t + 1) := Nat.mul_le_mul_left (a + 1) ih
      _ = (a + 1) ^ (t + 2) := (pow_succ' (a + 1) (t + 1)).symm

private theorem card_le_of_literalUD {n : ℕ} (hn : 0 < n) {T : Finset (ZMod n × ZMod n)}
    (hud : Bayonet.LiteralUD (Bayonet.dictionary n (listOfZModTable n T))) :
    T.card ≤ n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hupper : ∀ t : ℕ, 1 ≤ t → T.card ^ t ≤ n ^ (t + 1) := by
    intro t ht
    let f : (Fin t → T) → (Fin (t + 1) → ZMod n) := fun u k =>
      if hk0 : k.1 = 0 then (u ⟨0, ht⟩).1.1
      else if hkt : k.1 = t then (u ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩).1.2
      else (u ⟨k.1 - 1, by omega⟩).1.2 + (u ⟨k.1, by omega⟩).1.1
    have hf_inj : Function.Injective f := by
      intro u v huv
      let lu : List Bayonet.Cell := List.ofFn (fun k => ((u k).1.1.val, (u k).1.2.val))
      let lv : List Bayonet.Cell := List.ofFn (fun k => ((v k).1.1.val, (v k).1.2.val))
      have hlu_len : lu.length = t := List.length_ofFn
      have hlv_len : lv.length = t := List.length_ofFn
      have hlu_ne : lu ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlv_ne : lv ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlu_mem : ∀ p ∈ lu, p ∈ listOfZModTable n T := by
        intro p hp
        rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
        exact mem_listOfZModTable.mpr ⟨(u k).1, (u k).2, rfl⟩
      have hlv_mem : ∀ p ∈ lv, p ∈ listOfZModTable n T := by
        intro p hp
        rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
        exact mem_listOfZModTable.mpr ⟨(v k).1, (v k).2, rfl⟩
      have hnorm_u : ∀ p ∈ lu, p.1 < n ∧ p.2 < n :=
        fun p hp => listOfZModTable_normalized hn T p (hlu_mem p hp)
      have hnorm_v : ∀ p ∈ lv, p.1 < n ∧ p.2 < n :=
        fun p hp => listOfZModTable_normalized hn T p (hlv_mem p hp)
      have hhead : ((lu.head hlu_ne).1 : ZMod n) = ((lv.head hlv_ne).1 : ZMod n) := by
        rw [List.head_eq_getElem hlu_ne, List.head_eq_getElem hlv_ne]
        simp only [lu, lv, List.getElem_ofFn, ZMod.natCast_zmod_val]
        have := congrFun huv ⟨0, Nat.zero_lt_succ t⟩
        simpa [f] using this
      have hlast : ((lu.getLast hlu_ne).2 : ZMod n) = ((lv.getLast hlv_ne).2 : ZMod n) := by
        rw [List.getLast_eq_getElem hlu_ne, List.getLast_eq_getElem hlv_ne]
        simp only [lu, lv, hlu_len, hlv_len, List.getElem_ofFn, ZMod.natCast_zmod_val]
        have := congrFun huv ⟨t, Nat.lt_succ_self t⟩
        have hne0 : t ≠ 0 := by omega
        simpa [f, hne0] using this
      have hgaps : chainGapResidues n lu = chainGapResidues n lv := by
        have hmid : ∀ k (hk : k + 1 < lu.length),
            ((lu[k]'(by omega)).2 : ZMod n) + ((lu[k + 1]'hk).1 : ZMod n) =
              ((lv[k]'(by omega)).2 : ZMod n) + ((lv[k + 1]'(by omega)).1 : ZMod n) := by
          intro k hk
          have hkt : k + 1 < t := by omega
          have := congrFun huv ⟨k + 1, by omega⟩
          have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          have hnet : k + 1 ≠ t := by omega
          simpa [f, lu, lv, hne0, hnet, ZMod.natCast_zmod_val] using this
        have aux : ∀ (l₁ l₂ : List Bayonet.Cell) (hl : l₁.length = l₂.length),
            (∀ k (hk : k + 1 < l₁.length),
              ((l₁[k]'(by omega)).2 : ZMod n) + ((l₁[k + 1]'hk).1 : ZMod n) =
                ((l₂[k]'(by omega)).2 : ZMod n) + ((l₂[k + 1]'(by omega)).1 : ZMod n)) →
            chainGapResidues n l₁ = chainGapResidues n l₂ := by
          intro l₁
          induction l₁ with
          | nil => intro l₂ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
          | cons a₁ rest₁ ih_l =>
            intro l₂ hl hm
            cases l₂ with
            | nil => simp at hl
            | cons a₂ rest₂ =>
              cases rest₁ with
              | nil => cases rest₂ with | nil => rfl | cons _ _ => simp at hl
              | cons b₁ bs₁ =>
                cases rest₂ with
                | nil => simp at hl
                | cons b₂ bs₂ =>
                  simp only [chainGapResidues, List.cons.injEq]
                  refine ⟨by simpa using hm 0 (by simp), ih_l (b₂ :: bs₂) (by simpa using hl) ?_⟩
                  intro k hk
                  exact hm (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
        exact aux lu lv (by rw [hlu_len, hlv_len]) (fun k hk => hmid k hk)
      have hrender : Bayonet.render n (padGapTokens n lu) = Bayonet.render n (padGapTokens n lv) := by
        rw [render_padGapTokens_aux hn lu hnorm_u hlu_ne, render_padGapTokens_aux hn lv hnorm_v hlv_ne]
        exact padChainRender_congr n lu lv hnorm_u hnorm_v (by rw [hlu_len, hlv_len])
          (fun _ _ => hhead) hgaps (fun _ _ => hlast)
      have hvalid : ∀ {xs : List Bayonet.Cell}, (∀ p ∈ xs, p ∈ listOfZModTable n T) →
          ∀ w ∈ (padGapTokens n xs).map (Bayonet.renderToken n),
            w ∈ Bayonet.dictionary n (listOfZModTable n T) := by
        intro xs hxs w hw
        rcases List.mem_map.mp hw with ⟨tok, htok, rfl⟩
        cases tok with
        | unary => exact List.mem_cons_self
        | mixed p =>
          have hp := valid_padGapTokens xs hxs p htok
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hflat : ((padGapTokens n lu).map (Bayonet.renderToken n)).flatten =
          ((padGapTokens n lv).map (Bayonet.renderToken n)).flatten := by
        rw [← Bayonet.render_eq_flatten, ← Bayonet.render_eq_flatten]
        exact hrender
      have htok_map := hud _ _ (hvalid hlu_mem) (hvalid hlv_mem) hflat
      have htok_inj : Function.Injective (Bayonet.renderToken n) := by
        intro t₁ t₂ h
        cases t₁ with
        | unary => cases t₂ with
          | unary => rfl
          | mixed q => exact False.elim (Bayonet.first_b_ne_run h.symm)
        | mixed p => cases t₂ with
          | unary => exact False.elim (Bayonet.first_b_ne_run h)
          | mixed q => exact congrArg Bayonet.Token.mixed (Bayonet.mixed_word_injective n h)
      have htok_eq : padGapTokens n lu = padGapTokens n lv :=
        List.map_injective_iff.mpr htok_inj htok_map
      have hlu_lv : lu = lv := by
        have := congrArg tokenCellsCB htok_eq
        rwa [tokenCellsCB_padGapTokens, tokenCellsCB_padGapTokens] at this
      funext k
      have hk_eq := congrArg (fun l : List Bayonet.Cell => l[k.1]?) hlu_lv
      simp only [lu, lv, List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] at hk_eq
      exact Subtype.ext (Prod.ext
        (ZMod.val_injective n (congrArg Prod.fst hk_eq))
        (ZMod.val_injective n (congrArg Prod.snd hk_eq)))
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card] using hcard
  by_contra hgt
  push Not at hgt
  set t := n * n
  have h1 : T.card ^ (t + 1) ≤ n ^ (t + 2) := hupper (t + 1) (by omega)
  have h2 : (n + 1) ^ (t + 1) ≤ T.card ^ (t + 1) := Nat.pow_le_pow_left hgt (t + 1)
  have h3 : (n + t + 1) * n ^ t ≤ (n + 1) ^ (t + 1) := pow_succ_ge_lin_mulCB n t
  have h4 : (n + t + 1) * n ^ t ≤ t * n ^ t := by
    calc
      (n + t + 1) * n ^ t ≤ (n + 1) ^ (t + 1) := h3
      _ ≤ T.card ^ (t + 1) := h2
      _ ≤ n ^ (t + 2) := h1
      _ = t * n ^ t := by simp only [t, pow_succ']; ring
  have hpow_pos : 0 < n ^ t := pow_pos hn t
  have hle : n + t + 1 ≤ t := Nat.le_of_mul_le_mul_right h4 hpow_pos
  omega

private theorem joinClosure_chainRepresented {n : ℕ} {T₀ : List Bayonet.Cell}
    {T : Finset (ZMod n × ZMod n)} (hT : JoinClosure T₀ T) :
    ChainRepresented T₀ T := by
  induction hT with
  | base => exact chainRepresented_base
  | join _ _ g ihS ihU => exact chainRepresented_join ihS ihU g

theorem joinClosure_hasUniqueJoin {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀) {S U : Finset (ZMod n × ZMod n)}
    (hS : JoinClosure T₀ S) (hU : JoinClosure T₀ U) (g : ZMod n) :
    HasUniqueJoin S U g :=
  hasUniqueJoin_of_chainRepresented hCBC (joinClosure_chainRepresented hS)
    (joinClosure_chainRepresented hU) g

private theorem gapJoin_card_eq_sum {n : ℕ} [NeZero n] {S U : Finset (ZMod n × ZMod n)}
    (huniq : ∀ g : ZMod n, HasUniqueJoin S U g) :
    ∑ g : ZMod n, (gapJoin S U g).card = S.card * U.card := by
  have hcard_g : ∀ g : ZMod n, (gapJoin S U g).card =
      ((S ×ˢ U).filter (fun p => p.1.2 + p.2.1 = g)).card := by
    intro g
    rw [gapJoin, Finset.card_image_of_injOn]
    rintro ⟨⟨i₁, j₁⟩, ⟨i'₁, j'₁⟩⟩ h1 ⟨⟨i₂, j₂⟩, ⟨i'₂, j'₂⟩⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hi : i₁ = i₂ := congrArg Prod.fst heq
    have hj' : j'₁ = j'₂ := congrArg Prod.snd heq
    subst hi; subst hj'
    obtain ⟨hj, hi'⟩ := huniq g i₁ j₁ j₂ i'₁ i'₂ j'₁ h1.1.1 h1.1.2 h1.2 h2.1.1 h2.1.2 h2.2
    subst hj; subst hi'
    rfl
  simp_rw [hcard_g]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : (ZMod n × ZMod n) × (ZMod n × ZMod n) =>
    p.1.2 + p.2.1) (s := S ×ˢ U) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Finset.card_product]

theorem joinClosure_isZModCBC {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀) {T : Finset (ZMod n × ZMod n)}
    (hT : JoinClosure T₀ T) :
    IsZModCBC n T ∧ T.card = n := by
  have hn := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  induction hT with
  | base =>
    have hcbc := isZModCBC_toZModTable hCBC
    exact ⟨hcbc, ((isZModCBC_iff_literalUD hn).mp hcbc).1⟩
  | @join S U hS hU g ihS ihU =>
    have hS_repr := joinClosure_chainRepresented hS
    have hU_repr := joinClosure_chainRepresented hU
    have hle : ∀ h : ZMod n, (gapJoin S U h).card ≤ n := fun h =>
      card_le_of_literalUD hn
        (literalUD_of_chainRepresented hCBC (chainRepresented_join hS_repr hU_repr h))
    have hsum : ∑ h : ZMod n, (gapJoin S U h).card = n * n := by
      rw [gapJoin_card_eq_sum (fun h => hasUniqueJoin_of_chainRepresented hCBC hS_repr hU_repr h),
        ihS.2, ihU.2]
    have hsum_eq : ∑ h ∈ (Finset.univ : Finset (ZMod n)), (gapJoin S U h).card =
        ∑ _h ∈ (Finset.univ : Finset (ZMod n)), n := by
      rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    have hcard_g : (gapJoin S U g).card = n :=
      (Finset.sum_eq_sum_iff_of_le (fun h _ => hle h)).mp hsum_eq g (Finset.mem_univ g)
    have hud_g : Bayonet.LiteralUD (Bayonet.dictionary n (listOfZModTable n (gapJoin S U g))) :=
      literalUD_of_chainRepresented hCBC (chainRepresented_join hS_repr hU_repr g)
    exact ⟨(isZModCBC_iff_literalUD hn).mpr ⟨hcard_g, hud_g⟩, hcard_g⟩

theorem isRectPartition_of_card_and_cover {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {T : Finset (ZMod n × ZMod n)}
    (hT : T.card = n) (hPQ : P.card * Q.card = n)
    (hcov : ∀ c e : ZMod n, ∃ t ∈ T, c - t.1 ∈ P ∧ e - t.2 ∈ Q) :
    IsRectPartition P Q T := by
  let S := T ×ˢ (P ×ˢ Q)
  let φ : (ZMod n × ZMod n) × (ZMod n × ZMod n) → ZMod n × ZMod n :=
    fun x => (x.1.1 + x.2.1, x.1.2 + x.2.2)
  have himg : S.image φ = Finset.univ := by
    ext ⟨c, e⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, iff_true, S, φ]
    obtain ⟨t, ht, hp, hq⟩ := hcov c e
    exact ⟨(t, (c - t.1, e - t.2)), ⟨ht, hp, hq⟩,
      Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)⟩
  have hcard : (S.image φ).card = S.card := by
    rw [himg, Finset.card_univ, Fintype.card_prod, ZMod.card]
    simp only [S, Finset.card_product, hT]
    rw [hPQ]
  have hinj := Finset.card_image_iff.mp hcard
  intro c e
  obtain ⟨t, ht, hp, hq⟩ := hcov c e
  refine ⟨t, ⟨ht, hp, hq⟩, ?_⟩
  rintro t' ⟨ht', hp', hq'⟩
  have heq : φ (t', (c - t'.1, e - t'.2)) = φ (t, (c - t.1, e - t.2)) := by
    simp [φ, add_sub_cancel]
  have hpair := hinj (Finset.mem_product.mpr ⟨ht', Finset.mem_product.mpr ⟨hp', hq'⟩⟩)
    (Finset.mem_product.mpr ⟨ht, Finset.mem_product.mpr ⟨hp, hq⟩⟩) heq
  exact congrArg Prod.fst hpair

theorem isRectPartition_card {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {T : Finset (ZMod n × ZMod n)}
    (hpart : IsRectPartition P Q T) :
    T.card * (P.card * Q.card) = n * n := by
  let S := T ×ˢ (P ×ˢ Q)
  let φ : (ZMod n × ZMod n) × (ZMod n × ZMod n) → ZMod n × ZMod n :=
    fun x => (x.1.1 + x.2.1, x.1.2 + x.2.2)
  have himg : S.image φ = Finset.univ := by
    ext ⟨c, e⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, iff_true, S, φ]
    obtain ⟨t, ⟨ht, hp, hq⟩, _⟩ := hpart c e
    exact ⟨(t, (c - t.1, e - t.2)), ⟨ht, hp, hq⟩,
      Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)⟩
  have hinj : Set.InjOn φ S := by
    rintro ⟨t₁, ⟨p₁, q₁⟩⟩ h1 ⟨t₂, ⟨p₂, q₂⟩⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at h1 h2
    have hc : t₁.1 + p₁ = t₂.1 + p₂ := congrArg Prod.fst heq
    have he : t₁.2 + q₁ = t₂.2 + q₂ := congrArg Prod.snd heq
    obtain ⟨_, _, huniq⟩ := hpart (t₂.1 + p₂) (t₂.2 + q₂)
    have ht₁ : t₁ = t₂ := by
      have a1 := huniq t₁ ⟨h1.1, by rw [← hc, add_sub_cancel_left]; exact h1.2.1,
        by rw [← he, add_sub_cancel_left]; exact h1.2.2⟩
      have a2 := huniq t₂ ⟨h2.1, by rw [add_sub_cancel_left]; exact h2.2.1,
        by rw [add_sub_cancel_left]; exact h2.2.2⟩
      exact a1.trans a2.symm
    subst ht₁
    have hp : p₁ = p₂ := add_left_cancel hc
    have hq : q₁ = q₂ := add_left_cancel he
    subst hp; subst hq; rfl
  have h1 : S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
  rw [himg, Finset.card_univ, Fintype.card_prod, ZMod.card] at h1
  simpa [S, Finset.card_product] using h1

theorem isRectPartition_translate {n : ℕ} {P Q : Finset (ZMod n)}
    {T : Finset (ZMod n × ZMod n)} (hpart : IsRectPartition P Q T) (p₀ q₀ : ZMod n) :
    IsRectPartition (P.image (· - p₀)) (Q.image (· - q₀)) T := by
  intro x y
  obtain ⟨t, ⟨ht, hp, hq⟩, huniq⟩ := hpart (x + p₀) (y + q₀)
  refine ⟨t, ⟨ht, ?_, ?_⟩, ?_⟩
  · rw [Finset.mem_image]
    exact ⟨x + p₀ - t.1, hp, by ring⟩
  · rw [Finset.mem_image]
    exact ⟨y + q₀ - t.2, hq, by ring⟩
  · rintro t' ⟨ht', hp', hq'⟩
    rw [Finset.mem_image] at hp' hq'
    obtain ⟨u, hu, hu_eq⟩ := hp'
    obtain ⟨v, hv, hv_eq⟩ := hq'
    have h1 : x + p₀ - t'.1 ∈ P := by
      have : x + p₀ - t'.1 = u := by
        calc x + p₀ - t'.1 = (x - t'.1) + p₀ := by ring
        _ = (u - p₀) + p₀ := by rw [hu_eq]
        _ = u := by ring
      rwa [this]
    have h2 : y + q₀ - t'.2 ∈ Q := by
      have : y + q₀ - t'.2 = v := by
        calc y + q₀ - t'.2 = (y - t'.2) + q₀ := by ring
        _ = (v - q₀) + q₀ := by rw [hv_eq]
        _ = v := by ring
      rwa [this]
    exact huniq t' ⟨ht', h1, h2⟩

theorem zmodTiling_rightVisible_of_partition {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {T : Finset (ZMod n × ZMod n)}
    (hpart : IsRectPartition P Q T) (hPQ : P.card * Q.card = n) (c : ZMod n) :
    ZModTiling n (rightVisible P T c) Q ∧ (rightVisible P T c).card = P.card := by
  have htile : ZModTiling n (rightVisible P T c) Q := by
    intro y
    obtain ⟨t, ⟨ht, hp, hq⟩, huniq⟩ := hpart c y
    refine ⟨(t.2, y - t.2), ⟨mem_rightVisible.mpr ⟨t.1, ht, hp⟩, hq, add_sub_cancel _ _⟩, ?_⟩
    rintro ⟨j', q'⟩ ⟨hj', hq', hjq'⟩
    rcases mem_rightVisible.mp hj' with ⟨i', ht', hp'⟩
    have hqy : y - j' ∈ Q := by
      have : y - j' = q' := by rw [← hjq', add_sub_cancel_left]
      rwa [this]
    have ht_eq : (i', j') = t := huniq (i', j') ⟨ht', hp', hqy⟩
    have hj_eq : j' = t.2 := congrArg Prod.snd ht_eq
    subst hj_eq
    have hq_eq : q' = y - t.2 := by rw [← hjq', add_sub_cancel_left]
    subst hq_eq
    rfl
  have hcard : (rightVisible P T c).card * Q.card = n := htile.card_mul
  have hQ_pos : 0 < Q.card := htile.card_pos_right
  exact ⟨htile, Nat.eq_of_mul_eq_mul_right hQ_pos (hcard.trans hPQ.symm)⟩

theorem zmodTiling_leftVisible_of_partition {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {U : Finset (ZMod n × ZMod n)}
    (hpart : IsRectPartition P Q U) (hPQ : P.card * Q.card = n) (e : ZMod n) :
    ZModTiling n P (leftVisible Q U e) ∧ (leftVisible Q U e).card = Q.card := by
  have htile : ZModTiling n P (leftVisible Q U e) := by
    intro x
    obtain ⟨t, ⟨ht, hp, hq⟩, huniq⟩ := hpart x e
    refine ⟨(x - t.1, t.1), ⟨hp, mem_leftVisible.mpr ⟨t.2, ht, hq⟩, sub_add_cancel _ _⟩, ?_⟩
    rintro ⟨p', i'⟩ ⟨hp', hi', hpi'⟩
    rcases mem_leftVisible.mp hi' with ⟨j', ht', hq'⟩
    have hpx : x - i' ∈ P := by
      have : x - i' = p' := by rw [← hpi', add_sub_cancel_right]
      rwa [this]
    have ht_eq : (i', j') = t := huniq (i', j') ⟨ht', hpx, hq'⟩
    have hi_eq : i' = t.1 := congrArg Prod.fst ht_eq
    subst hi_eq
    have hp_eq : p' = x - t.1 := by rw [← hpi', add_sub_cancel_right]
    subst hp_eq
    rfl
  have hcard : P.card * (leftVisible Q U e).card = n := htile.card_mul
  have hP_pos : 0 < P.card := htile.card_pos_left
  exact ⟨htile, Nat.eq_of_mul_eq_mul_left hP_pos (hcard.trans hPQ.symm)⟩

theorem zmodTiling_visible_of_partition_join {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {T U : Finset (ZMod n × ZMod n)}
    (hPQ : P.card * Q.card = n)
    (hT : IsRectPartition P Q T) (hU : IsRectPartition P Q U)
    (hjoin : ∀ g : ZMod n, IsRectPartition P Q (gapJoin T U g))
    (c e : ZMod n) :
    ZModTiling n (rightVisible P T c) (leftVisible Q U e) := by
  have hRc := (zmodTiling_rightVisible_of_partition hT hPQ c).2
  have hLe := (zmodTiling_leftVisible_of_partition hU hPQ e).2
  rw [zmodTiling_iff_card_and_surj]
  refine ⟨by rw [hRc, hLe, hPQ], fun g => ?_⟩
  obtain ⟨⟨i, j'⟩, ⟨hij', hp, hq⟩, _⟩ := hjoin g c e
  rcases mem_gapJoin.mp hij' with ⟨j, i', hTmem, hUmem, hgap⟩
  exact ⟨j, mem_rightVisible.mpr ⟨i, hTmem, hp⟩, i', mem_leftVisible.mpr ⟨j', hUmem, hq⟩, hgap⟩

private def leadSupport {n : ℕ} (T : Finset (ZMod n × ZMod n)) : Finset (ZMod n) :=
  T.image Prod.fst

private theorem leadSupport_gapJoin_subset {n : ℕ}
    (S U : Finset (ZMod n × ZMod n)) (g : ZMod n) :
    leadSupport (gapJoin S U g) ⊆ leadSupport S := by
  intro i hi
  rw [leadSupport, Finset.mem_image] at hi ⊢
  obtain ⟨⟨i', j'⟩, hij', rfl⟩ := hi
  rcases mem_gapJoin.mp hij' with ⟨j, _, hS, _, _⟩
  exact ⟨(i', j), hS, rfl⟩

private theorem gapJoin_assoc {n : ℕ}
    (A B C : Finset (ZMod n × ZMod n)) (c e : ZMod n) :
    gapJoin (gapJoin A B c) C e = gapJoin A (gapJoin B C e) c := by
  ext ⟨i, j''⟩
  simp only [mem_gapJoin]
  constructor
  · rintro ⟨j, i'', ⟨j₀, i', hA, hB, hc⟩, hC, he⟩
    exact ⟨j₀, i', hA, ⟨j, i'', hB, hC, he⟩, hc⟩
  · rintro ⟨j₀, i', hA, ⟨j, i'', hB, hC, he⟩, hc⟩
    exact ⟨j, i'', ⟨j₀, i', hA, hB, hc⟩, hC, he⟩

/-- **Lemma 2 (`l:border`)**: The closure of an `n`-CBC `T₀` under all gap joins is a family
    of `n`-CBCs with unique join representations. Moreover, there exist `P, Q : Finset (ZMod n)`
    with `0 ∈ P`, `0 ∈ Q`, `ZModTiling n P Q`, such that for every `T` in `JoinClosure T₀`,
    `{(i + P) × (j + Q) | (i, j) ∈ T}` partitions `ZMod n × ZMod n`, and for every `T, U` in
    `JoinClosure T₀` and `c, e : ZMod n`, `ZModTiling n (rightVisible P T c) (leftVisible Q U e)`
    with `(rightVisible P T c).card = P.card` and `(leftVisible Q U e).card = Q.card`. -/
theorem lemma_2_common_border {n : ℕ} {T₀ : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T₀) :
    (∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsZModCBC n T ∧ T.card = n) ∧
    (∀ {S U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ g : ZMod n, HasUniqueJoin S U g) ∧
    ∃ P Q : Finset (ZMod n), 0 ∈ P ∧ 0 ∈ Q ∧ ZModTiling n P Q ∧
      (∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T) ∧
      (∀ {T U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → JoinClosure T₀ U →
        ∀ c e : ZMod n,
          ZModTiling n (rightVisible P T c) (leftVisible Q U e) ∧
          (rightVisible P T c).card = P.card ∧
          (leftVisible Q U e).card = Q.card) := by
  classical
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hall_cbc : ∀ {T}, JoinClosure T₀ T → IsZModCBC n T ∧ T.card = n :=
    fun hT => joinClosure_isZModCBC hCBC hT
  have hall_uniq : ∀ {S U}, JoinClosure T₀ S → JoinClosure T₀ U → ∀ g, HasUniqueJoin S U g :=
    fun hS hU g => joinClosure_hasUniqueJoin hCBC hS hU g
  let S_sizes : Set ℕ := {k | ∃ T : Finset (ZMod n × ZMod n), JoinClosure T₀ T ∧ (leadSupport T).card = k}
  have hS_ne : S_sizes.Nonempty := ⟨(leadSupport (toZModTable n T₀)).card, toZModTable n T₀,
    JoinClosure.base, rfl⟩
  let m := Nat.find hS_ne
  obtain ⟨Y, hY_jc, hY_card⟩ := Nat.find_spec hS_ne
  have hm_min : ∀ {T}, JoinClosure T₀ T → m ≤ (leadSupport T).card :=
    fun {T} hT => Nat.find_min' hS_ne ⟨T, hT, rfl⟩
  let Q₀ : Finset (ZMod n) := leadSupport Y
  have hY_n : Y.card = n := (hall_cbc hY_jc).2
  have hQ₀_pos : 0 < Q₀.card := by
    have hY_ne : Y.Nonempty := Finset.card_pos.mp (by rw [hY_n]; exact hn)
    obtain ⟨p, hp⟩ := hY_ne
    exact Finset.card_pos.mpr ⟨p.1, Finset.mem_image_of_mem _ hp⟩
  have hlead_join : ∀ {U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ U → ∀ g : ZMod n,
      leadSupport (gapJoin Y U g) = Q₀ := by
    intro U hU g
    apply Finset.eq_of_subset_of_card_le (leadSupport_gapJoin_subset Y U g)
    rw [hY_card]
    exact hm_min (JoinClosure.join hY_jc hU g)
  let rowY : ZMod n → Finset (ZMod n) := fun i => (Y.filter (·.1 = i)).image Prod.snd
  have hrowY_surj : ∀ i ∈ Q₀, ∀ g : ZMod n, ∃ j ∈ rowY i, ∃ i' ∈ Q₀, j + i' = g := by
    intro i hi g
    have hi' : i ∈ leadSupport (gapJoin Y Y g) := by rwa [hlead_join hY_jc g]
    rw [leadSupport, Finset.mem_image] at hi'
    obtain ⟨⟨i₁, j'⟩, hij', rfl⟩ := hi'
    rcases mem_gapJoin.mp hij' with ⟨j, i', hY1, hY2, hgap⟩
    refine ⟨j, Finset.mem_image.mpr ⟨(i₁, j), Finset.mem_filter.mpr ⟨hY1, rfl⟩, rfl⟩,
      i', Finset.mem_image_of_mem _ hY2, hgap⟩
  have hrowY_ge : ∀ i ∈ Q₀, n ≤ (rowY i).card * Q₀.card := by
    intro i hi
    have himg : (rowY i ×ˢ Q₀).image (fun p : ZMod n × ZMod n => p.1 + p.2) = Finset.univ := by
      ext g
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, iff_true]
      obtain ⟨j, hj, i', hi', hgap⟩ := hrowY_surj i hi g
      exact ⟨(j, i'), ⟨hj, hi'⟩, hgap⟩
    calc
      n = (Finset.univ : Finset (ZMod n)).card := (ZMod.card n).symm
      _ = ((rowY i ×ˢ Q₀).image (fun p : ZMod n × ZMod n => p.1 + p.2)).card := by rw [himg]
      _ ≤ (rowY i ×ˢ Q₀).card := Finset.card_image_le
      _ = (rowY i).card * Q₀.card := Finset.card_product _ _
  have hrowY_sum : ∑ i ∈ Q₀, (rowY i).card = Y.card := by
    have hcard_i : ∀ i ∈ Q₀, (rowY i).card = (Y.filter (·.1 = i)).card := by
      intro i _
      rw [Finset.card_image_of_injOn]
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      dsimp only at heq
      exact Prod.ext (h1.2.trans h2.2.symm) heq
    rw [Finset.sum_congr rfl hcard_i]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Y) (t := Q₀)
      (fun p hp => Finset.mem_image_of_mem _ hp)).symm
  have hrowY_eq : ∀ i ∈ Q₀, (rowY i).card * Q₀.card = n := by
    have hsum_le : ∑ i ∈ Q₀, n ≤ ∑ i ∈ Q₀, (rowY i).card * Q₀.card :=
      Finset.sum_le_sum (fun i hi => hrowY_ge i hi)
    have hsum_eq : ∑ i ∈ Q₀, (rowY i).card * Q₀.card = ∑ _i ∈ Q₀, n := by
      rw [← Finset.sum_mul, hrowY_sum, hY_n, Finset.sum_const, smul_eq_mul, mul_comm]
    intro i hi
    exact ((Finset.sum_eq_sum_iff_of_le (fun j hj => hrowY_ge j hj)).mp hsum_eq.symm i hi).symm
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hQ₀_pos
  let P₀ : Finset (ZMod n) := rowY i₀
  have hP₀Q₀_tile : ZModTiling n P₀ Q₀ := by
    rw [zmodTiling_iff_card_and_surj]
    exact ⟨hrowY_eq i₀ hi₀, hrowY_surj i₀ hi₀⟩
  have hP₀Q₀_card : P₀.card * Q₀.card = n := hP₀Q₀_tile.card_mul
  have hpart₀ : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P₀ Q₀ T := by
    intro T hT
    apply isRectPartition_of_card_and_cover (hall_cbc hT).2 hP₀Q₀_card
    intro c e
    have hi₀_mem : i₀ ∈ leadSupport (gapJoin (gapJoin Y T c) Y e) := by
      rw [gapJoin_assoc Y T Y c e, hlead_join (JoinClosure.join hT hY_jc e) c]
      exact hi₀
    rw [leadSupport, Finset.mem_image] at hi₀_mem
    obtain ⟨⟨i₁, j''⟩, hmem, hi₁_eq⟩ := hi₀_mem
    dsimp only at hi₁_eq
    subst hi₁_eq
    rcases mem_gapJoin.mp hmem with ⟨j, i'', hYT, hY2, hgap2⟩
    rcases mem_gapJoin.mp hYT with ⟨j₀, i', hY1, hTmem, hgap1⟩
    have hj₀ : j₀ ∈ P₀ := Finset.mem_image.mpr ⟨(i₁, j₀), Finset.mem_filter.mpr ⟨hY1, rfl⟩, rfl⟩
    have hi'' : i'' ∈ Q₀ := Finset.mem_image_of_mem _ hY2
    refine ⟨(i', j), hTmem, ?_, ?_⟩
    · have : c - i' = j₀ := by rw [← hgap1, add_sub_cancel_right]
      rwa [this]
    · have : e - j = i'' := by rw [← hgap2, add_sub_cancel_left]
      rwa [this]
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hP₀Q₀_tile.card_pos_left
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hP₀Q₀_tile.card_pos_right
  let P : Finset (ZMod n) := P₀.image (· - p₀)
  let Q : Finset (ZMod n) := Q₀.image (· - q₀)
  have h0P : (0 : ZMod n) ∈ P := Finset.mem_image.mpr ⟨p₀, hp₀, sub_self p₀⟩
  have h0Q : (0 : ZMod n) ∈ Q := Finset.mem_image.mpr ⟨q₀, hq₀, sub_self q₀⟩
  have hPQ_tile : ZModTiling n P Q := by
    have h1 : P = P₀.image (· + (-p₀)) := by
      ext x; simp [P, sub_eq_add_neg]
    have h2 : Q = Q₀.image (· + (-q₀)) := by
      ext x; simp [Q, sub_eq_add_neg]
    rw [h1, h2]
    exact (hP₀Q₀_tile.translate_left (-p₀)).translate_right (-q₀)
  have hPQ_card : P.card * Q.card = n := hPQ_tile.card_mul
  have hpart : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T :=
    fun hT => isRectPartition_translate (hpart₀ hT) p₀ q₀
  refine ⟨hall_cbc, hall_uniq, P, Q, h0P, h0Q, hPQ_tile, hpart, ?_⟩
  intro T U hT hU c e
  refine ⟨zmodTiling_visible_of_partition_join hPQ_card (hpart hT) (hpart hU)
    (fun g => hpart (JoinClosure.join hT hU g)) c e,
    (zmodTiling_rightVisible_of_partition (hpart hT) hPQ_card c).2,
    (zmodTiling_leftVisible_of_partition (hpart hU) hPQ_card e).2⟩

end Lemma2CommonBorder

section TwoDimDFTAndCordero

/-- Primitive `n`-th root of unity `ζ = exp(2πi / n)` in `ℂ`. -/
noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

theorem zeta_pow_nat_eq_one (n : ℕ) [NeZero n] : (zeta n) ^ n = 1 := by
  rw [zeta, ← Complex.exp_natCast_mul]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h : (n : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I := by
    field_simp [hn]
  rw [h]
  exact Complex.exp_two_pi_mul_I

theorem zeta_pow_eq_one_iff (n : ℕ) [NeZero n] (k : ℕ) : (zeta n) ^ k = 1 ↔ n ∣ k := by
  rw [zeta, ← Complex.exp_natCast_mul]
  have h : (k : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I * (k : ℂ) / n := by
    ring
  rw [h]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne n)

theorem zeta_pow_mod (n : ℕ) [NeZero n] (k : ℕ) : (zeta n) ^ k = (zeta n) ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, zeta_pow_nat_eq_one, one_pow, one_mul]

theorem zeta_pow_val_add (n : ℕ) [NeZero n] (a b : ZMod n) :
    (zeta n) ^ (a + b).val = (zeta n) ^ a.val * (zeta n) ^ b.val := by
  rw [ZMod.val_add, ← zeta_pow_mod, pow_add]

/-- 1D character sum `∑ k : ZMod n, ζ^(k.val * x.val)`. -/
noncomputable def charSum (n : ℕ) [NeZero n] (x : ZMod n) : ℂ :=
  ∑ k : ZMod n, (zeta n) ^ (k.val * x.val)

theorem charSum_eq (n : ℕ) [NeZero n] (x : ZMod n) :
    charSum n x = if x = 0 then (n : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [charSum]
  · simp only [hx, ↓reduceIte, charSum]
    have hx_pos : 0 < x.val := by
      refine Nat.pos_of_ne_zero fun h => hx ?_
      rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]
    have hx_lt : x.val < n := ZMod.val_lt x
    have hnotdvd : ¬ n ∣ x.val := Nat.not_dvd_of_pos_of_lt hx_pos hx_lt
    have hne1 : (zeta n) ^ x.val ≠ 1 := by
      intro h1
      exact hnotdvd ((zeta_pow_eq_one_iff n x.val).mp h1)
    have hsum_range : ∑ k : ZMod n, (zeta n) ^ (k.val * x.val) =
        ∑ k ∈ Finset.range n, ((zeta n) ^ x.val) ^ k := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
      · intro k₁ _ k₂ _ heq; exact ZMod.val_injective n heq
      · intro k hk; exact ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
      · intro k _; rw [← pow_mul, mul_comm k.val x.val]
    rw [hsum_range]
    have hgeom := geom_sum_mul ((zeta n) ^ x.val) n
    have hpow_n : ((zeta n) ^ x.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow_nat_eq_one, one_pow]
    rw [hpow_n, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hne1)

/-- 2D Discrete Fourier Transform on `ZMod n × ZMod n`. -/
noncomputable def dft2 {n : ℕ} [NeZero n] (F : ZMod n × ZMod n → ℂ) (a b : ZMod n) : ℂ :=
  ∑ x : ZMod n, ∑ y : ZMod n, F (x, y) * (zeta n) ^ (a.val * x.val + b.val * y.val)

private theorem zeta_pow_mul_val (n : ℕ) [NeZero n] (a x : ZMod n) :
    (zeta n) ^ (a * x).val = (zeta n) ^ (a.val * x.val) := by
  rw [ZMod.val_mul, ← zeta_pow_mod]

private theorem zeta_pow_neg_mul_add (n : ℕ) [NeZero n] (a x x₀ : ZMod n) :
    (zeta n) ^ (a.val * x.val) * (zeta n) ^ ((-a).val * x₀.val) =
      (zeta n) ^ (a.val * (x - x₀).val) := by
  rw [← pow_add, zeta_pow_mod]
  have h1 : ((a.val * x.val + (-a).val * x₀.val : ℕ) : ZMod n) = a * (x - x₀) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  have h2 : (a.val * x.val + (-a).val * x₀.val) % n = (a * (x - x₀)).val := by
    have := congrArg ZMod.val h1
    rw [ZMod.val_natCast] at this
    exact this
  rw [h2, zeta_pow_mul_val]

theorem dft2_inversion {n : ℕ} [NeZero n] (F : ZMod n × ZMod n → ℂ) (x₀ y₀ : ZMod n) :
    ∑ a : ZMod n, ∑ b : ZMod n,
      dft2 F a b * (zeta n) ^ ((-a).val * x₀.val + (-b).val * y₀.val) =
      ((n : ℂ) ^ 2) * F (x₀, y₀) := by
  have hterm : ∀ a b x y : ZMod n,
      F (x, y) * (zeta n) ^ (a.val * x.val + b.val * y.val) *
        (zeta n) ^ ((-a).val * x₀.val + (-b).val * y₀.val) =
      F (x, y) * (zeta n) ^ (a.val * (x - x₀).val) * (zeta n) ^ (b.val * (y - y₀).val) := by
    intro a b x y
    rw [pow_add, pow_add]
    calc
      F (x, y) * ((zeta n) ^ (a.val * x.val) * (zeta n) ^ (b.val * y.val)) *
          ((zeta n) ^ ((-a).val * x₀.val) * (zeta n) ^ ((-b).val * y₀.val))
          = F (x, y) *
              ((zeta n) ^ (a.val * x.val) * (zeta n) ^ ((-a).val * x₀.val)) *
              ((zeta n) ^ (b.val * y.val) * (zeta n) ^ ((-b).val * y₀.val)) := by ring
      _ = F (x, y) * (zeta n) ^ (a.val * (x - x₀).val) * (zeta n) ^ (b.val * (y - y₀).val) := by
          rw [zeta_pow_neg_mul_add, zeta_pow_neg_mul_add]
  have h_inner : ∀ a : ZMod n,
      (∑ b : ZMod n, dft2 F a b * (zeta n) ^ ((-a).val * x₀.val + (-b).val * y₀.val)) =
      ∑ x : ZMod n, ∑ y : ZMod n, F (x, y) * (zeta n) ^ (a.val * (x - x₀).val) *
        charSum n (y - y₀) := by
    intro a
    simp only [dft2, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [hterm a _ x y, ← Finset.mul_sum]
    rfl
  simp_rw [h_inner]
  rw [Finset.sum_comm]
  have h_swap : (∑ x : ZMod n, ∑ a : ZMod n, ∑ y : ZMod n,
      F (x, y) * (zeta n) ^ (a.val * (x - x₀).val) * charSum n (y - y₀)) =
      ∑ x : ZMod n, ∑ y : ZMod n, F (x, y) * charSum n (x - x₀) * charSum n (y - y₀) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  rw [h_swap]
  have h_eval : (∑ x : ZMod n, ∑ y : ZMod n,
      F (x, y) * charSum n (x - x₀) * charSum n (y - y₀)) =
      ∑ x : ZMod n, ∑ y : ZMod n,
        (if x = x₀ then (if y = y₀ then ((n : ℂ) ^ 2) * F (x₀, y₀) else 0) else 0) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [charSum_eq n (x - x₀), charSum_eq n (y - y₀)]
    by_cases hx : x = x₀ <;> by_cases hy : y = y₀
    · simp [hx, hy, sq]; ring
    · simp [hx, hy, sub_eq_zero]
    · simp [hx, hy, sub_eq_zero]
    · simp [hx, hy, sub_eq_zero]
  rw [h_eval]
  simp

theorem dft2_injective {n : ℕ} [NeZero n] : Function.Injective (@dft2 n _) := by
  intro F G hFG
  ext ⟨x₀, y₀⟩
  have h1 := dft2_inversion F x₀ y₀
  have h2 := dft2_inversion G x₀ y₀
  have hsum : (∑ a : ZMod n, ∑ b : ZMod n,
      dft2 F a b * (zeta n) ^ ((-a).val * x₀.val + (-b).val * y₀.val)) =
      ∑ a : ZMod n, ∑ b : ZMod n,
      dft2 G a b * (zeta n) ^ ((-a).val * x₀.val + (-b).val * y₀.val) := by
    simp_rw [hFG]
  rw [h1, h2] at hsum
  have hn2 : ((n : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  exact mul_left_cancel₀ hn2 hsum

/-- 2D cyclic convolution on `ZMod n × ZMod n`. -/
noncomputable def conv2 {n : ℕ} [NeZero n] (F G : ZMod n × ZMod n → ℂ) (x y : ZMod n) : ℂ :=
  ∑ u : ZMod n, ∑ v : ZMod n, F (u, v) * G (x - u, y - v)

theorem dft2_conv2 {n : ℕ} [NeZero n] (F G : ZMod n × ZMod n → ℂ) (a b : ZMod n) :
    dft2 (fun p => conv2 F G p.1 p.2) a b = dft2 F a b * dft2 G a b := by
  have hz : ∀ x y u v : ZMod n,
      (zeta n) ^ (a.val * x.val + b.val * y.val) =
        (zeta n) ^ (a.val * u.val + b.val * v.val) *
          (zeta n) ^ (a.val * (x - u).val + b.val * (y - v).val) := by
    intro x y u v
    rw [← pow_add, zeta_pow_mod]
    have hcast : ((a.val * x.val + b.val * y.val : ℕ) : ZMod n) =
        ((a.val * u.val + b.val * v.val + (a.val * (x - u).val + b.val * (y - v).val) : ℕ) : ZMod n) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    have hmod : (a.val * x.val + b.val * y.val) % n =
        (a.val * u.val + b.val * v.val + (a.val * (x - u).val + b.val * (y - v).val)) % n := by
      have := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast] at this
      exact this
    rw [hmod, ← zeta_pow_mod]
  have hshift : ∀ u v : ZMod n,
      (∑ x : ZMod n, ∑ y : ZMod n,
        G (x - u, y - v) * (zeta n) ^ (a.val * (x - u).val + b.val * (y - v).val)) =
      dft2 G a b := by
    intro u v
    refine Finset.sum_bij (fun x _ => x - u) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => sub_left_inj.mp h)
      (fun x _ => ⟨x + u, Finset.mem_univ _, by ring⟩) fun x _ => ?_
    refine Finset.sum_bij (fun y _ => y - v) (fun _ _ => Finset.mem_univ _)
      (fun y₁ _ y₂ _ h => sub_left_inj.mp h)
      (fun y _ => ⟨y + v, Finset.mem_univ _, by ring⟩) fun y _ => rfl
  have hswap : ∀ (H : ZMod n → ZMod n → ZMod n → ZMod n → ℂ),
      (∑ x : ZMod n, ∑ y : ZMod n, ∑ u : ZMod n, ∑ v : ZMod n, H x y u v) =
      ∑ u : ZMod n, ∑ v : ZMod n, ∑ x : ZMod n, ∑ y : ZMod n, H x y u v := by
    intro H
    calc
      (∑ x : ZMod n, ∑ y : ZMod n, ∑ u : ZMod n, ∑ v : ZMod n, H x y u v)
          = ∑ x : ZMod n, ∑ u : ZMod n, ∑ y : ZMod n, ∑ v : ZMod n, H x y u v := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ u : ZMod n, ∑ x : ZMod n, ∑ y : ZMod n, ∑ v : ZMod n, H x y u v :=
            Finset.sum_comm
      _ = ∑ u : ZMod n, ∑ x : ZMod n, ∑ v : ZMod n, ∑ y : ZMod n, H x y u v := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_comm
      _ = ∑ u : ZMod n, ∑ v : ZMod n, ∑ x : ZMod n, ∑ y : ZMod n, H x y u v := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  calc
    dft2 (fun p => conv2 F G p.1 p.2) a b
        = ∑ x : ZMod n, ∑ y : ZMod n, ∑ u : ZMod n, ∑ v : ZMod n,
            F (u, v) * G (x - u, y - v) * (zeta n) ^ (a.val * x.val + b.val * y.val) := by
            simp only [dft2, conv2, Finset.sum_mul]
    _ = ∑ u : ZMod n, ∑ v : ZMod n, ∑ x : ZMod n, ∑ y : ZMod n,
            F (u, v) * (zeta n) ^ (a.val * u.val + b.val * v.val) *
              (G (x - u, y - v) * (zeta n) ^ (a.val * (x - u).val + b.val * (y - v).val)) := by
            rw [hswap (fun x y u v =>
              F (u, v) * G (x - u, y - v) * (zeta n) ^ (a.val * x.val + b.val * y.val))]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [hz x y u v]
            ring
    _ = ∑ u : ZMod n, ∑ v : ZMod n,
          F (u, v) * (zeta n) ^ (a.val * u.val + b.val * v.val) * dft2 G a b := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [← hshift u v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
    _ = dft2 F a b * dft2 G a b := by
          simp only [dft2]
          simp_rw [← Finset.sum_mul]

theorem rightVisible_dilateRight {n : ℕ} (P : Finset (ZMod n))
    (T : Finset (ZMod n × ZMod n)) (u : ℕ) (c : ZMod n) :
    rightVisible P (dilateRight u T) c =
      (rightVisible P T c).image (fun x => (u : ZMod n) * x) := by
  ext j'
  simp only [mem_rightVisible, Finset.mem_image, dilateRight]
  constructor
  · rintro ⟨i, ⟨⟨a, b⟩, hab, heq⟩, hp⟩
    have hi : a = i := congrArg Prod.fst heq
    have hj : (u : ZMod n) * b = j' := congrArg Prod.snd heq
    subst hi
    exact ⟨b, ⟨a, hab, hp⟩, hj⟩
  · rintro ⟨b, ⟨i, hib, hp⟩, rfl⟩
    exact ⟨i, ⟨(i, b), hib, rfl⟩, hp⟩

theorem leftVisible_dilateLeft {n : ℕ} (Q : Finset (ZMod n))
    (U : Finset (ZMod n × ZMod n)) (v : ℕ) (e : ZMod n) :
    leftVisible Q (dilateLeft v U) e =
      (leftVisible Q U e).image (fun x => (v : ZMod n) * x) := by
  ext i'
  simp only [mem_leftVisible, Finset.mem_image, dilateLeft]
  constructor
  · rintro ⟨j, ⟨⟨a, b⟩, hab, heq⟩, hq⟩
    have hi : (v : ZMod n) * a = i' := congrArg Prod.fst heq
    have hj : b = j := congrArg Prod.snd heq
    subst hj
    exact ⟨a, ⟨b, hab, hq⟩, hi⟩
  · rintro ⟨a, ⟨j, haj, hq⟩, rfl⟩
    exact ⟨j, ⟨(a, j), haj, rfl⟩, hq⟩

theorem isRectPartition_dilateRight {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {T : Finset (ZMod n × ZMod n)}
    (h0P : (0 : ZMod n) ∈ P) (hPQ : P.card * Q.card = n)
    (hT : IsRectPartition P Q T) {u : ℕ} (hcop : Nat.Coprime u P.card) :
    IsRectPartition P Q (dilateRight u T) ∧ (dilateRight u T).card = n := by
  have hT_card : T.card = n := by
    have h := isRectPartition_card hT
    rw [hPQ] at h
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) h
  have hinj : Set.InjOn (fun p : ZMod n × ZMod n => (p.1, (u : ZMod n) * p.2)) T := by
    rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
    have hi : i₁ = i₂ := congrArg Prod.fst heq
    have hj : (u : ZMod n) * j₁ = (u : ZMod n) * j₂ := congrArg Prod.snd heq
    subst hi
    obtain ⟨hRcQ, hRc_card⟩ := zmodTiling_rightVisible_of_partition hT hPQ i₁
    have hj₁ : j₁ ∈ rightVisible P T i₁ := mem_rightVisible.mpr ⟨i₁, h1, by simpa using h0P⟩
    have hj₂ : j₂ ∈ rightVisible P T i₁ := mem_rightVisible.mpr ⟨i₁, h2, by simpa using h0P⟩
    have hmul := (hRcQ.mul_coprime_left (by rwa [hRc_card])).2
    have hinj_Rc := Finset.card_image_iff.mp hmul
    have hj_eq : j₁ = j₂ := hinj_Rc hj₁ hj₂ hj
    subst hj_eq
    rfl
  have hcard : (dilateRight u T).card = n := by
    rw [dilateRight, Finset.card_image_of_injOn hinj, hT_card]
  refine ⟨isRectPartition_of_card_and_cover hcard hPQ ?_, hcard⟩
  intro c e
  obtain ⟨hRcQ, hRc_card⟩ := zmodTiling_rightVisible_of_partition hT hPQ c
  have htile := (hRcQ.mul_coprime_left (by rwa [hRc_card])).1
  rw [← rightVisible_dilateRight] at htile
  obtain ⟨⟨j', q⟩, ⟨hj', hq, hsum⟩, _⟩ := htile e
  rcases mem_rightVisible.mp hj' with ⟨i, hmem, hp⟩
  refine ⟨(i, j'), hmem, hp, ?_⟩
  have : e - j' = q := by rw [← hsum, add_sub_cancel_left]
  rwa [this]

theorem isRectPartition_dilateLeft {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {U : Finset (ZMod n × ZMod n)}
    (h0Q : (0 : ZMod n) ∈ Q) (hPQ : P.card * Q.card = n)
    (hU : IsRectPartition P Q U) {v : ℕ} (hcop : Nat.Coprime v Q.card) :
    IsRectPartition P Q (dilateLeft v U) ∧ (dilateLeft v U).card = n := by
  have hU_card : U.card = n := by
    have h := isRectPartition_card hU
    rw [hPQ] at h
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) h
  have hinj : Set.InjOn (fun p : ZMod n × ZMod n => ((v : ZMod n) * p.1, p.2)) U := by
    rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
    have hi : (v : ZMod n) * i₁ = (v : ZMod n) * i₂ := congrArg Prod.fst heq
    have hj : j₁ = j₂ := congrArg Prod.snd heq
    subst hj
    obtain ⟨hPLe, hLe_card⟩ := zmodTiling_leftVisible_of_partition hU hPQ j₁
    have hi₁ : i₁ ∈ leftVisible Q U j₁ := mem_leftVisible.mpr ⟨j₁, h1, by simpa using h0Q⟩
    have hi₂ : i₂ ∈ leftVisible Q U j₁ := mem_leftVisible.mpr ⟨j₁, h2, by simpa using h0Q⟩
    have hmul := (hPLe.mul_coprime_right (by rwa [hLe_card])).2
    have hinj_Le := Finset.card_image_iff.mp hmul
    have hi_eq : i₁ = i₂ := hinj_Le hi₁ hi₂ hi
    subst hi_eq
    rfl
  have hcard : (dilateLeft v U).card = n := by
    rw [dilateLeft, Finset.card_image_of_injOn hinj, hU_card]
  refine ⟨isRectPartition_of_card_and_cover hcard hPQ ?_, hcard⟩
  intro c e
  obtain ⟨hPLe, hLe_card⟩ := zmodTiling_leftVisible_of_partition hU hPQ e
  have htile := (hPLe.mul_coprime_right (by rwa [hLe_card])).1
  rw [← leftVisible_dilateLeft] at htile
  obtain ⟨⟨p, i'⟩, ⟨hp, hi', hsum⟩, _⟩ := htile c
  rcases mem_leftVisible.mp hi' with ⟨j, hmem, hq⟩
  refine ⟨(i', j), hmem, ?_, hq⟩
  have : c - i' = p := by rw [← hsum, add_sub_cancel_right]
  rwa [this]

theorem hasUniqueJoin_of_crossTiling {n : ℕ}
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    {S U : Finset (ZMod n × ZMod n)}
    (hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    (g : ZMod n) :
    HasUniqueJoin S U g := by
  intro i j₁ j₂ i'₁ i'₂ j' hS1 hU1 hg1 hS2 hU2 hg2
  have hj₁ : j₁ ∈ rightVisible P S i := mem_rightVisible.mpr ⟨i, hS1, by simpa using h0P⟩
  have hj₂ : j₂ ∈ rightVisible P S i := mem_rightVisible.mpr ⟨i, hS2, by simpa using h0P⟩
  have hi'₁ : i'₁ ∈ leftVisible Q U j' := mem_leftVisible.mpr ⟨j', hU1, by simpa using h0Q⟩
  have hi'₂ : i'₂ ∈ leftVisible Q U j' := mem_leftVisible.mpr ⟨j', hU2, by simpa using h0Q⟩
  exact (hcross i j').inj hj₁ hj₂ hi'₁ hi'₂ (hg1.trans hg2.symm)

theorem isRectPartition_gapJoin_of_crossTiling {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ : P.card * Q.card = n) {S U : Finset (ZMod n × ZMod n)}
    (hS : IsRectPartition P Q S) (hU : IsRectPartition P Q U)
    (hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    (g : ZMod n) :
    IsRectPartition P Q (gapJoin S U g) ∧ (gapJoin S U g).card = n := by
  have hpart : IsRectPartition P Q (gapJoin S U g) := by
    intro c e
    obtain ⟨⟨j, i'⟩, ⟨hj, hi', hgap⟩, huniq⟩ := hcross c e g
    rcases mem_rightVisible.mp hj with ⟨i, hSmem, hp⟩
    rcases mem_leftVisible.mp hi' with ⟨j', hUmem, hq⟩
    refine ⟨(i, j'), ⟨mem_gapJoin.mpr ⟨j, i', hSmem, hUmem, hgap⟩, hp, hq⟩, ?_⟩
    rintro ⟨i₂, j'₂⟩ ⟨hjoin₂, hp₂, hq₂⟩
    rcases mem_gapJoin.mp hjoin₂ with ⟨j₂, i'₂, hS₂, hU₂, hgap₂⟩
    have hj₂ : j₂ ∈ rightVisible P S c := mem_rightVisible.mpr ⟨i₂, hS₂, hp₂⟩
    have hi'₂ : i'₂ ∈ leftVisible Q U e := mem_leftVisible.mpr ⟨j'₂, hU₂, hq₂⟩
    have hpair := huniq (j₂, i'₂) ⟨hj₂, hi'₂, hgap₂⟩
    have hj_eq : j₂ = j := congrArg Prod.fst hpair
    have hi'_eq : i'₂ = i' := congrArg Prod.snd hpair
    have hi_eq : i₂ = i := by
      obtain ⟨_, _, huniqS⟩ := hS c j
      have a1 := huniqS (i₂, j) ⟨hj_eq ▸ hS₂, hp₂, by simpa using h0Q⟩
      have a2 := huniqS (i, j) ⟨hSmem, hp, by simpa using h0Q⟩
      exact congrArg Prod.fst (a1.trans a2.symm)
    have hj'_eq : j'₂ = j' := by
      obtain ⟨_, _, huniqU⟩ := hU i' e
      have a1 := huniqU (i', j'₂) ⟨hi'_eq ▸ hU₂, by simpa using h0P, hq₂⟩
      have a2 := huniqU (i', j') ⟨hUmem, by simpa using h0P, hq⟩
      exact congrArg Prod.snd (a1.trans a2.symm)
    exact Prod.ext hi_eq hj'_eq
  have hcard : (gapJoin S U g).card = n := by
    have h := isRectPartition_card hpart
    rw [hPQ] at h
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) h
  exact ⟨hpart, hcard⟩

private theorem phase_zmod_eq (n a b : ℕ) :
    ((Bayonet.phase n a b : ℤ) : ZMod n) = (a : ZMod n) - (b : ZMod n) := by
  rw [Bayonet.phase, ZMod.intCast_mod, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

private theorem path_to_chain {n : ℕ} [NeZero n] {T : Finset (ZMod n × ZMod n)}
    {x y : ℤ} (hpath : Bayonet.Path n (listOfZModTable n T) x y) :
    ∃ (pairs : List ((ZMod n × ZMod n) × (ZMod n × ZMod n))),
      pairs ≠ [] ∧
      (∀ pq ∈ pairs, pq.1 ∈ T ∧ pq.2 ∈ T ∧ pq.1 ≠ pq.2) ∧
      (∀ hne : pairs ≠ [], (pairs.head hne).1.1 - (pairs.head hne).2.1 = (x : ZMod n)) ∧
      (∀ k (hk : k + 1 < pairs.length),
        (pairs[k]'(by omega)).1.2 + (pairs[k + 1]'hk).1.1 =
          (pairs[k]'(by omega)).2.2 + (pairs[k + 1]'hk).2.1) ∧
      (∀ hne : pairs ≠ [], (pairs.getLast hne).2.2 - (pairs.getLast hne).1.2 = (y : ZMod n)) := by
  induction hpath with
  | single e =>
    cases e with
    | @cells p q hp hq hne =>
      have hp' := mem_listOfZModTable_iff.mp hp
      have hq' := mem_listOfZModTable_iff.mp hq
      let pz : ZMod n × ZMod n := ((p.1 : ZMod n), (p.2 : ZMod n))
      let qz : ZMod n × ZMod n := ((q.1 : ZMod n), (q.2 : ZMod n))
      have hpqz : pz ≠ qz := by
        intro h
        apply hne
        exact Prod.ext (nat_eq_of_zmod_eq hp'.1 hq'.1 (congrArg Prod.fst h))
          (nat_eq_of_zmod_eq hp'.2.1 hq'.2.1 (congrArg Prod.snd h))
      refine ⟨[(pz, qz)], by simp, ?_, ?_, ?_, ?_⟩
      · intro pq hpq
        simp only [List.mem_singleton] at hpq
        rw [hpq]
        exact ⟨hp'.2.2, hq'.2.2, hpqz⟩
      · intro _
        simpa [pz, qz, Bayonet.source] using (phase_zmod_eq n p.1 q.1).symm
      · intro k hk; simp at hk
      · intro _
        simpa [pz, qz, Bayonet.target] using (phase_zmod_eq n q.2 p.2).symm
  | cons e hrest ih =>
    cases e with
    | @cells p q hp hq hne =>
      obtain ⟨pairs, hp_ne, hp_mem, hp_head, hp_mid, hp_last⟩ := ih
      have hp' := mem_listOfZModTable_iff.mp hp
      have hq' := mem_listOfZModTable_iff.mp hq
      let pz : ZMod n × ZMod n := ((p.1 : ZMod n), (p.2 : ZMod n))
      let qz : ZMod n × ZMod n := ((q.1 : ZMod n), (q.2 : ZMod n))
      have hpqz : pz ≠ qz := by
        intro h
        apply hne
        exact Prod.ext (nat_eq_of_zmod_eq hp'.1 hq'.1 (congrArg Prod.fst h))
          (nat_eq_of_zmod_eq hp'.2.1 hq'.2.1 (congrArg Prod.snd h))
      refine ⟨(pz, qz) :: pairs, by simp, ?_, ?_, ?_, ?_⟩
      · intro pq hpq
        rcases List.mem_cons.mp hpq with rfl | hpq
        · exact ⟨hp'.2.2, hq'.2.2, hpqz⟩
        · exact hp_mem pq hpq
      · intro _
        simpa [pz, qz, Bayonet.source] using (phase_zmod_eq n p.1 q.1).symm
      · intro k hk
        cases k with
        | zero =>
          have hpos : 0 < pairs.length := List.length_pos_iff.mpr hp_ne
          have h1 : (q.2 : ZMod n) - (p.2 : ZMod n) = (Bayonet.target n p q : ZMod n) :=
            (phase_zmod_eq n q.2 p.2).symm
          have h2 : (pairs.head hp_ne).1.1 - (pairs.head hp_ne).2.1 =
              (Bayonet.target n p q : ZMod n) :=
            hp_head hp_ne
          rw [List.head_eq_getElem hp_ne] at h2
          have h12 : (q.2 : ZMod n) - (p.2 : ZMod n) = pairs[0].1.1 - pairs[0].2.1 := h1.trans h2.symm
          change pz.2 + pairs[0].1.1 = qz.2 + pairs[0].2.1
          dsimp only [pz, qz]
          rw [sub_eq_sub_iff_add_eq_add] at h12
          calc (p.2 : ZMod n) + pairs[0].1.1 = pairs[0].1.1 + p.2 := add_comm _ _
          _ = q.2 + pairs[0].2.1 := h12.symm
        | succ k =>
          exact hp_mid k (by simp only [List.length_cons] at hk; omega)
      · intro _
        rw [List.getLast_cons hp_ne]
        exact hp_last hp_ne

theorem isZModCBC_of_crossTiling_family {n : ℕ} (hn : 0 < n)
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (F : Finset (ZMod n × ZMod n) → Prop)
    (hF_join : ∀ {S U}, F S → F U → ∀ g : ZMod n, F (gapJoin S U g))
    (hF_card : ∀ {T}, F T → T.card = n)
    (hF_cross : ∀ {S U}, F S → F U → ∀ c e : ZMod n,
      ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {T : Finset (ZMod n × ZMod n)} (hT : F T) :
    IsZModCBC n T := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [isZModCBC_iff_no_return hn]
  refine ⟨hF_card hT, fun hpath => ?_⟩
  obtain ⟨pairs, hp_ne, hp_mem, hp_head, hp_mid, hp_last⟩ := path_to_chain hpath
  have hprefix : ∀ m (hm : m < pairs.length),
      ∃ W : Finset (ZMod n × ZMod n), F W ∧
        ((pairs.head hp_ne).1.1, pairs[m].1.2) ∈ W ∧
        ((pairs.head hp_ne).2.1, pairs[m].2.2) ∈ W := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨T, hT, ?_, ?_⟩
      · rw [List.head_eq_getElem hp_ne]; exact (hp_mem pairs[0] (List.getElem_mem hm)).1
      · rw [List.head_eq_getElem hp_ne]; exact (hp_mem pairs[0] (List.getElem_mem hm)).2.1
    | succ m ih =>
      intro hm
      obtain ⟨W, hW, hW1, hW2⟩ := ih (by omega)
      let g := pairs[m].1.2 + pairs[m + 1].1.1
      refine ⟨gapJoin W T g, hF_join hW hT g, ?_, ?_⟩
      · rw [mem_gapJoin]
        exact ⟨pairs[m].1.2, pairs[m + 1].1.1, hW1,
          (hp_mem pairs[m + 1] (List.getElem_mem hm)).1, rfl⟩
      · rw [mem_gapJoin]
        exact ⟨pairs[m].2.2, pairs[m + 1].2.1, hW2,
          (hp_mem pairs[m + 1] (List.getElem_mem hm)).2.1, (hp_mid m hm).symm⟩
  cases hlen : pairs.length with
  | zero => exact hp_ne (List.eq_nil_of_length_eq_zero hlen)
  | succ k =>
    cases k with
    | zero =>
      have h0 : 0 < pairs.length := by omega
      have hhead_eq : pairs.head hp_ne = pairs[0] := List.head_eq_getElem hp_ne
      have hlast_eq : pairs.getLast hp_ne = pairs[0] := by
        rw [List.getLast_eq_getElem hp_ne]; simp [hlen]
      have hp_head0 := hp_head hp_ne
      have hp_last0 := hp_last hp_ne
      rw [hhead_eq] at hp_head0
      rw [hlast_eq] at hp_last0
      have h1 : pairs[0].1.1 = pairs[0].2.1 := sub_eq_zero.mp (by simpa using hp_head0)
      have h2 : pairs[0].1.2 = pairs[0].2.2 := (sub_eq_zero.mp (by simpa using hp_last0)).symm
      exact (hp_mem pairs[0] (List.getElem_mem h0)).2.2 (Prod.ext h1 h2)
    | succ k' =>
      have hk : k' < pairs.length := by omega
      have hlast_idx : k' + 1 < pairs.length := by omega
      obtain ⟨W, hW, hW1, hW2⟩ := hprefix k' hk
      have hc : (pairs.head hp_ne).1.1 = (pairs.head hp_ne).2.1 :=
        sub_eq_zero.mp (by simpa using hp_head hp_ne)
      have he_last : pairs[k' + 1].2.2 = pairs[k' + 1].1.2 := by
        have hgl : pairs.getLast hp_ne = pairs[k' + 1] := by
          rw [List.getLast_eq_getElem hp_ne]; simp [hlen]
        have hp_last0 := hp_last hp_ne
        rw [hgl] at hp_last0
        exact sub_eq_zero.mp (by simpa using hp_last0)
      let c := (pairs.head hp_ne).1.1
      let e := pairs[k' + 1].1.2
      have hr1 : pairs[k'].1.2 ∈ rightVisible P W c :=
        mem_rightVisible.mpr ⟨(pairs.head hp_ne).1.1, hW1, by simp [c, h0P]⟩
      have hr2 : pairs[k'].2.2 ∈ rightVisible P W c :=
        mem_rightVisible.mpr ⟨(pairs.head hp_ne).2.1, hW2, by simp [c, hc, h0P]⟩
      have hl1 : pairs[k' + 1].1.1 ∈ leftVisible Q T e :=
        mem_leftVisible.mpr ⟨pairs[k' + 1].1.2,
          (hp_mem pairs[k' + 1] (List.getElem_mem hlast_idx)).1, by simp [e, h0Q]⟩
      have hl2 : pairs[k' + 1].2.1 ∈ leftVisible Q T e :=
        mem_leftVisible.mpr ⟨pairs[k' + 1].2.2,
          (hp_mem pairs[k' + 1] (List.getElem_mem hlast_idx)).2.1, by simp [e, he_last, h0Q]⟩
      have hinj := (hF_cross hW hT c e).inj hr1 hr2 hl1 hl2 (hp_mid k' hlast_idx)
      exact (hp_mem pairs[k' + 1] (List.getElem_mem hlast_idx)).2.2
        (Prod.ext hinj.2 he_last.symm)

private lemma dilateRight_one {n : ℕ} (T : Finset (ZMod n × ZMod n)) :
    dilateRight 1 T = T := by
  ext ⟨i, j⟩
  simp [dilateRight]

private lemma dilateLeft_one {n : ℕ} (T : Finset (ZMod n × ZMod n)) :
    dilateLeft 1 T = T := by
  ext ⟨i, j⟩
  simp [dilateLeft]

private lemma dilateRight_mul {n : ℕ} (u₁ u₂ : ℕ) (T : Finset (ZMod n × ZMod n)) :
    dilateRight u₁ (dilateRight u₂ T) = dilateRight (u₁ * u₂) T := by
  ext ⟨i, j⟩
  simp only [dilateRight, Finset.mem_image, Nat.cast_mul, Prod.exists, Prod.ext_iff]
  constructor
  · rintro ⟨a, b, ⟨a', b', hmem, ha', hb'⟩, ha, hb⟩
    refine ⟨a', b', hmem, ?_, ?_⟩
    · rw [← ha, ha']
    · rw [← hb, ← hb', mul_assoc]
  · rintro ⟨a, b, hmem, ha, hb⟩
    exact ⟨a, (u₂ : ZMod n) * b, ⟨a, b, hmem, rfl, rfl⟩, ha, by rw [← hb, mul_assoc]⟩

private lemma dilateLeft_mul {n : ℕ} (v₁ v₂ : ℕ) (T : Finset (ZMod n × ZMod n)) :
    dilateLeft v₁ (dilateLeft v₂ T) = dilateLeft (v₁ * v₂) T := by
  ext ⟨i, j⟩
  simp only [dilateLeft, Finset.mem_image, Nat.cast_mul, Prod.exists, Prod.ext_iff]
  constructor
  · rintro ⟨a, b, ⟨a', b', hmem, ha', hb'⟩, ha, hb⟩
    refine ⟨a', b', hmem, ?_, ?_⟩
    · rw [← ha, ← ha', mul_assoc]
    · rw [← hb, hb']
  · rintro ⟨a, b, hmem, ha, hb⟩
    exact ⟨(v₂ : ZMod n) * a, b, ⟨a, b, hmem, rfl, rfl⟩, by rw [← ha, mul_assoc], hb⟩

private lemma dilateRight_dilateLeft {n : ℕ} (u v : ℕ) (T : Finset (ZMod n × ZMod n)) :
    dilateRight u (dilateLeft v T) = dilateLeft v (dilateRight u T) := by
  ext ⟨i, j⟩
  simp only [dilateRight, dilateLeft, Finset.mem_image, Prod.exists, Prod.ext_iff]
  constructor
  · rintro ⟨a, b, ⟨a', b', hmem, ha', hb'⟩, ha, hb⟩
    refine ⟨a', (u : ZMod n) * b', ⟨a', b', hmem, rfl, rfl⟩, ?_, ?_⟩
    · rw [← ha, ← ha']
    · rw [← hb, ← hb']
  · rintro ⟨a, b, ⟨a', b', hmem, ha', hb'⟩, ha, hb⟩
    refine ⟨(v : ZMod n) * a', b', ⟨a', b', hmem, rfl, rfl⟩, ?_, ?_⟩
    · rw [← ha, ← ha']
    · rw [← hb, ← hb']

private lemma mem_gapJoin' {n : ℕ} {S T : Finset (ZMod n × ZMod n)} {g : ZMod n}
    {p : ZMod n × ZMod n} :
    p ∈ gapJoin S T g ↔ ∃ k l : ZMod n, (p.1, k) ∈ S ∧ (l, p.2) ∈ T ∧ k + l = g := by
  simp only [gapJoin, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨i, k⟩, ⟨l, j⟩⟩, ⟨⟨hS, hT⟩, hgap⟩, rfl⟩
    exact ⟨k, l, hS, hT, hgap⟩
  · rintro ⟨k, l, hS, hT, hgap⟩
    exact ⟨⟨(p.1, k), (l, p.2)⟩, ⟨⟨hS, hT⟩, hgap⟩, rfl⟩

private lemma mem_dilateRight {n : ℕ} {T : Finset (ZMod n × ZMod n)} {u : ℕ}
    {p : ZMod n × ZMod n} :
    p ∈ dilateRight u T ↔ ∃ j' : ZMod n, (p.1, j') ∈ T ∧ (u : ZMod n) * j' = p.2 := by
  simp only [dilateRight, Finset.mem_image]
  constructor
  · rintro ⟨⟨i', j'⟩, hT, hpeq⟩
    rcases Prod.ext_iff.mp hpeq with ⟨hi, hj⟩
    dsimp only at hi hj
    subst hi; exact ⟨j', hT, hj⟩
  · rintro ⟨j', hT, hj⟩
    exact ⟨(p.1, j'), hT, Prod.ext rfl hj⟩

private lemma mem_dilateLeft {n : ℕ} {T : Finset (ZMod n × ZMod n)} {v : ℕ}
    {p : ZMod n × ZMod n} :
    p ∈ dilateLeft v T ↔ ∃ i' : ZMod n, (i', p.2) ∈ T ∧ (v : ZMod n) * i' = p.1 := by
  simp only [dilateLeft, Finset.mem_image]
  constructor
  · rintro ⟨⟨i', j'⟩, hT, hpeq⟩
    rcases Prod.ext_iff.mp hpeq with ⟨hi, hj⟩
    dsimp only at hi hj
    subst hj; exact ⟨i', hT, hi⟩
  · rintro ⟨i', hT, hi⟩
    exact ⟨(i', p.2), hT, Prod.ext hi rfl⟩

private lemma gapJoin_dilateRight {n : ℕ} (S T : Finset (ZMod n × ZMod n)) (u : ℕ) (g : ZMod n) :
    gapJoin S (dilateRight u T) g = dilateRight u (gapJoin S T g) := by
  ext ⟨i, j⟩
  simp only [mem_gapJoin', mem_dilateRight]
  constructor
  · rintro ⟨k, l, hS, ⟨j', hT, hj'⟩, hgap⟩
    exact ⟨j', ⟨k, l, hS, hT, hgap⟩, hj'⟩
  · rintro ⟨j', ⟨k, l, hS, hT, hgap⟩, hj'⟩
    exact ⟨k, l, hS, ⟨j', hT, hj'⟩, hgap⟩

private lemma gapJoin_dilateLeft {n : ℕ} (S T : Finset (ZMod n × ZMod n)) (v : ℕ) (g : ZMod n) :
    gapJoin (dilateLeft v S) T g = dilateLeft v (gapJoin S T g) := by
  ext ⟨i, j⟩
  simp only [mem_gapJoin', mem_dilateLeft]
  constructor
  · rintro ⟨k, l, ⟨i', hS, hi'⟩, hT, hgap⟩
    exact ⟨i', ⟨k, l, hS, hT, hgap⟩, hi'⟩
  · rintro ⟨i', ⟨k, l, hS, hT, hgap⟩, hi'⟩
    exact ⟨k, l, ⟨i', hS, hi'⟩, hT, hgap⟩

private lemma crossTiling_dilateRight_left {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {S U : Finset (ZMod n × ZMod n)}
    (hS : IsRectPartition P Q S) (hPQ : P.card * Q.card = n)
    (hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {u : ℕ} (hu : Nat.Coprime u P.card) :
    ∀ c e : ZMod n, ZModTiling n (rightVisible P (dilateRight u S) c) (leftVisible Q U e) := by
  intro c e
  rw [rightVisible_dilateRight]
  have hcard := (zmodTiling_rightVisible_of_partition hS hPQ c).2
  exact (ZModTiling.mul_coprime_left (hcross c e) (hcard ▸ hu)).1

private lemma crossTiling_dilateLeft_right {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} {S U : Finset (ZMod n × ZMod n)}
    (hU : IsRectPartition P Q U) (hPQ : P.card * Q.card = n)
    (hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {v : ℕ} (hv : Nat.Coprime v Q.card) :
    ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q (dilateLeft v U) e) := by
  intro c e
  rw [leftVisible_dilateLeft]
  have hcard := (zmodTiling_leftVisible_of_partition hU hPQ e).2
  exact (ZModTiling.mul_coprime_right (hcross c e) (hcard ▸ hv)).1

private lemma crossTiling_dilateLeft_left {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ : P.card * Q.card = n) {S U : Finset (ZMod n × ZMod n)}
    (hS : IsRectPartition P Q S) (hU : IsRectPartition P Q U)
    (hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {v : ℕ} (hv : Nat.Coprime v Q.card) :
    ∀ c e : ZMod n, ZModTiling n (rightVisible P (dilateLeft v S) c) (leftVisible Q U e) := by
  have hSv := (isRectPartition_dilateLeft h0Q hPQ hS hv).1
  refine zmodTiling_visible_of_partition_join hPQ hSv hU (fun g => ?_)
  rw [gapJoin_dilateLeft]
  exact (isRectPartition_dilateLeft h0Q hPQ
    (isRectPartition_gapJoin_of_crossTiling h0P h0Q hPQ hS hU hcross g).1 hv).1

private lemma crossTiling_dilateRight_right {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ : P.card * Q.card = n) {S U : Finset (ZMod n × ZMod n)}
    (hS : IsRectPartition P Q S) (hU : IsRectPartition P Q U)
    (hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {u : ℕ} (hu : Nat.Coprime u P.card) :
    ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q (dilateRight u U) e) := by
  have hUu := (isRectPartition_dilateRight h0P hPQ hU hu).1
  refine zmodTiling_visible_of_partition_join hPQ hS hUu (fun g => ?_)
  rw [gapJoin_dilateRight]
  exact (isRectPartition_dilateRight h0P hPQ
    (isRectPartition_gapJoin_of_crossTiling h0P h0Q hPQ hS hU hcross g).1 hu).1

private lemma crossTiling_outerWrap {n : ℕ} [NeZero n]
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ : P.card * Q.card = n) {S U : Finset (ZMod n × ZMod n)}
    (hS : IsRectPartition P Q S) (hU : IsRectPartition P Q U)
    (hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : Nat.Coprime u₁ P.card) (hv₁ : Nat.Coprime v₁ Q.card)
    (hu₂ : Nat.Coprime u₂ P.card) (hv₂ : Nat.Coprime v₂ Q.card) :
    ∀ c e : ZMod n, ZModTiling n
      (rightVisible P (dilateLeft v₁ (dilateRight u₁ S)) c)
      (leftVisible Q (dilateLeft v₂ (dilateRight u₂ U)) e) := by
  have hSu₁ := (isRectPartition_dilateRight h0P hPQ hS hu₁).1
  have hSv₁ := (isRectPartition_dilateLeft h0Q hPQ hSu₁ hv₁).1
  have hUu₂ := (isRectPartition_dilateRight h0P hPQ hU hu₂).1
  have h1 := crossTiling_dilateRight_left hS hPQ hcross hu₁
  have h2 := crossTiling_dilateLeft_left h0P h0Q hPQ hSu₁ hU h1 hv₁
  have h3 := crossTiling_dilateRight_right h0P h0Q hPQ hSv₁ hU h2 hu₂
  exact crossTiling_dilateLeft_right hUu₂ hPQ h3 hv₂

private inductive DilChain {n : ℕ} (T₀ : List Bayonet.Cell) (P Q : Finset (ZMod n)) :
    ℕ → Finset (ZMod n × ZMod n) → Prop where
  | single {T : Finset (ZMod n × ZMod n)} : JoinClosure T₀ T → DilChain T₀ P Q 1 T
  | link {X S : Finset (ZMod n × ZMod n)} {u v k : ℕ} (g : ZMod n) :
      JoinClosure T₀ X → Nat.Coprime u P.card → Nat.Coprime v Q.card →
      DilChain T₀ P Q k S →
      DilChain T₀ P Q (k + 1) (gapJoin (dilateRight u X) (dilateLeft v S) g)

private lemma dilChain_pos {n : ℕ} {T₀ : List Bayonet.Cell} {P Q : Finset (ZMod n)}
    {k : ℕ} {S : Finset (ZMod n × ZMod n)} (hS : DilChain T₀ P Q k S) : 1 ≤ k := by
  cases hS with
  | single _ => exact le_rfl
  | link _ _ _ _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

private lemma dilChain_append {n : ℕ} {T₀ : List Bayonet.Cell} {P Q : Finset (ZMod n)}
    {m₁ m₂ : ℕ} {S U : Finset (ZMod n × ZMod n)}
    (hS : DilChain T₀ P Q m₁ S) (hU : DilChain T₀ P Q m₂ U)
    {u v : ℕ} (hu : Nat.Coprime u P.card) (hv : Nat.Coprime v Q.card) (g : ZMod n) :
    DilChain T₀ P Q (m₁ + m₂) (gapJoin (dilateRight u S) (dilateLeft v U) g) := by
  induction hS generalizing u with
  | single hX =>
    rw [Nat.add_comm 1 m₂]
    exact DilChain.link g hX hu hv hU
  | @link X S' u' v' k g' hX hu' hv' hS' ih =>
    rw [← gapJoin_dilateRight, dilateRight_dilateLeft, gapJoin_assoc, gapJoin_dilateLeft]
    rw [Nat.add_right_comm k 1 m₂]
    exact DilChain.link g' hX hu' hv' (ih hu)

private lemma fullClosure_eq_wrapped_dilChain {n : ℕ} {T₀ : List Bayonet.Cell}
    {P Q : Finset (ZMod n)} {T : Finset (ZMod n × ZMod n)}
    (hT : FullClosure T₀ P Q T) :
    ∃ u v k S₀, Nat.Coprime u P.card ∧ Nat.Coprime v Q.card ∧
      DilChain T₀ P Q k S₀ ∧ T = dilateLeft v (dilateRight u S₀) := by
  induction hT with
  | ofJoin hTJ =>
    exact ⟨1, 1, 1, _, Nat.coprime_one_left _, Nat.coprime_one_left _,
      DilChain.single hTJ, by rw [dilateRight_one, dilateLeft_one]⟩
  | @join S U hS hU g ihS ihU =>
    rcases ihS with ⟨u₁, v₁, m₁, S₀, hu₁, hv₁, hS₀, rfl⟩
    rcases ihU with ⟨u₂, v₂, m₂, U₀, hu₂, hv₂, hU₀, rfl⟩
    refine ⟨u₂, v₁, m₁ + m₂, gapJoin (dilateRight u₁ S₀) (dilateLeft v₂ U₀) g,
      hu₂, hv₁, dilChain_append hS₀ hU₀ hu₁ hv₂ g, ?_⟩
    rw [← dilateRight_dilateLeft u₂ v₂ U₀, gapJoin_dilateRight, gapJoin_dilateLeft,
      dilateRight_dilateLeft]
  | @dilateR T' u' hT' hu' ih =>
    rcases ih with ⟨u, v, k, S₀, hu, hv, hS₀, rfl⟩
    exact ⟨u' * u, v, k, S₀, hu'.mul_left hu, hv, hS₀,
      by rw [← dilateRight_dilateLeft, dilateRight_mul, dilateRight_dilateLeft]⟩
  | @dilateL T' v' hT' hv' ih =>
    rcases ih with ⟨u, v, k, S₀, hu, hv, hS₀, rfl⟩
    exact ⟨u, v' * v, k, S₀, hu, hv'.mul_left hv, hS₀, by rw [dilateLeft_mul]⟩

private theorem dilChain_rect_and_join {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀)
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ_tile : ZModTiling n P Q)
    (hJC_part : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T)
    (hJC_cross : ∀ {S U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e)) :
    ∀ (N m₁ m₂ : ℕ) (S U : Finset (ZMod n × ZMod n)),
      m₁ + m₂ ≤ N → DilChain T₀ P Q m₁ S → DilChain T₀ P Q m₂ U →
      IsRectPartition P Q S ∧ IsRectPartition P Q U ∧
        ∀ g : ZMod n, IsRectPartition P Q (gapJoin S U g) := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hPQ : P.card * Q.card = n := hPQ_tile.card_mul
  intro N
  induction N with
  | zero =>
    intro m₁ m₂ S U hm hS _
    have := dilChain_pos hS
    omega
  | succ N ih =>
    intro m₁ m₂ S U hm hS hU
    have hChain_part : ∀ (k : ℕ) (T : Finset (ZMod n × ZMod n)),
        k ≤ N → DilChain T₀ P Q k T → IsRectPartition P Q T := by
      intro k T hkN hT
      cases hT with
      | single hTJ => exact hJC_part hTJ
      | @link X T' u v r g hX hu hv hT' =>
        have ih1 := ih 1 r X T' (by omega) (.single hX) hT'
        have hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P X c) (leftVisible Q T' e) :=
          zmodTiling_visible_of_partition_join hPQ ih1.1 ih1.2.1 ih1.2.2
        have hXu := (isRectPartition_dilateRight h0P hPQ ih1.1 hu).1
        have hT'v := (isRectPartition_dilateLeft h0Q hPQ ih1.2.1 hv).1
        have hcross_uv := crossTiling_dilateLeft_right ih1.2.1 hPQ
          (crossTiling_dilateRight_left ih1.1 hPQ hcross hu) hv
        exact (isRectPartition_gapJoin_of_crossTiling h0P h0Q hPQ hXu hT'v hcross_uv g).1
    have hm1_pos := dilChain_pos hS
    have hm2_pos := dilChain_pos hU
    have hS_p : IsRectPartition P Q S := hChain_part m₁ S (by omega) hS
    have hU_p : IsRectPartition P Q U := hChain_part m₂ U (by omega) hU
    refine ⟨hS_p, hU_p, fun g => ?_⟩
    cases hS with
    | single hX =>
      cases hU with
      | single hY =>
        exact (isRectPartition_gapJoin_of_crossTiling h0P h0Q hPQ
          (hJC_part hX) (hJC_part hY) (fun c e => hJC_cross hX hY c e) g).1
      | @link Y U' u v r' h hY hu hv hU' =>
        rw [← gapJoin_assoc, gapJoin_dilateRight]
        let Z := gapJoin S Y g
        have hZ : JoinClosure T₀ Z := JoinClosure.join hX hY g
        have ihZ := ih 1 r' Z U' (by omega) (.single hZ) hU'
        have hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P Z c) (leftVisible Q U' e) :=
          zmodTiling_visible_of_partition_join hPQ ihZ.1 ihZ.2.1 ihZ.2.2
        have hZu := (isRectPartition_dilateRight h0P hPQ ihZ.1 hu).1
        have hU'v := (isRectPartition_dilateLeft h0Q hPQ ihZ.2.1 hv).1
        have hcross_uv := crossTiling_dilateLeft_right ihZ.2.1 hPQ
          (crossTiling_dilateRight_left ihZ.1 hPQ hcross hu) hv
        exact (isRectPartition_gapJoin_of_crossTiling h0P h0Q hPQ hZu hU'v hcross_uv h).1
    | @link X₁ S₁ u₁ v₁ r₁ g₁ hX₁ hu₁ hv₁ hS₁ =>
      rw [gapJoin_assoc, gapJoin_dilateLeft]
      let W := gapJoin S₁ U g
      have hr₁_pos := dilChain_pos hS₁
      have ihW := ih r₁ m₂ S₁ U (by omega) hS₁ hU
      have hW_p : IsRectPartition P Q W := ihW.2.2 g
      have hX₁_p : IsRectPartition P Q X₁ := hJC_part hX₁
      have hX₁W_join : ∀ k : ZMod n, IsRectPartition P Q (gapJoin X₁ W k) := by
        intro k
        dsimp only [W]
        cases hS₁ with
        | single hX₂ =>
          rw [← gapJoin_assoc]
          exact (ih 1 m₂ (gapJoin X₁ S₁ k) U (by omega)
            (.single (JoinClosure.join hX₁ hX₂ k)) hU).2.2 g
        | @link X₂ S₂ u₂ v₂ r₂ g₂ hX₂ hu₂ hv₂ hS₂ =>
          rw [gapJoin_assoc (dilateRight u₂ X₂) (dilateLeft v₂ S₂) U g₂ g,
            gapJoin_dilateLeft,
            ← gapJoin_assoc X₁ (dilateRight u₂ X₂) (dilateLeft v₂ (gapJoin S₂ U g)) k g₂,
            gapJoin_dilateRight,
            ← gapJoin_dilateLeft S₂ U v₂ g,
            ← gapJoin_assoc (dilateRight u₂ (gapJoin X₁ X₂ k)) (dilateLeft v₂ S₂) U g₂ g]
          exact (ih (r₂ + 1) m₂ _ U (by omega)
            (.link g₂ (JoinClosure.join hX₁ hX₂ k) hu₂ hv₂ hS₂) hU).2.2 g
      have hcross : ∀ c e : ZMod n, ZModTiling n (rightVisible P X₁ c) (leftVisible Q W e) :=
        zmodTiling_visible_of_partition_join hPQ hX₁_p hW_p hX₁W_join
      have hX₁u := (isRectPartition_dilateRight h0P hPQ hX₁_p hu₁).1
      have hWv := (isRectPartition_dilateLeft h0Q hPQ hW_p hv₁).1
      have hcross_uv := crossTiling_dilateLeft_right hW_p hPQ
        (crossTiling_dilateRight_left hX₁_p hPQ hcross hu₁) hv₁
      exact (isRectPartition_gapJoin_of_crossTiling h0P h0Q hPQ hX₁u hWv hcross_uv g₁).1

/-- **Cordero [Cor24, Thm 7.2] — Mutual Cross-Tiling Closure** (core multiplier step).
    Every pair `S, U ∈ FullClosure T₀ P Q` satisfies mutual cross-tilings under
    `gapJoin`, `dilateRight u` (`Nat.Coprime u P.card`), and `dilateLeft v` (`Nat.Coprime v Q.card`). -/
theorem fullClosure_cross_tiling {n : ℕ} {T₀ : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T₀)
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ_tile : ZModTiling n P Q)
    (hJC_part : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T)
    (hJC_cross : ∀ {S U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {S U : Finset (ZMod n × ZMod n)} (hS : FullClosure T₀ P Q S) (hU : FullClosure T₀ P Q U)
    (c e : ZMod n) :
    ZModTiling n (rightVisible P S c) (leftVisible Q U e) := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hPQ : P.card * Q.card = n := hPQ_tile.card_mul
  rcases fullClosure_eq_wrapped_dilChain hS with ⟨u₁, v₁, m₁, S₀, hu₁, hv₁, hS₀, rfl⟩
  rcases fullClosure_eq_wrapped_dilChain hU with ⟨u₂, v₂, m₂, U₀, hu₂, hv₂, hU₀, rfl⟩
  have hmain := dilChain_rect_and_join hCBC h0P h0Q hPQ_tile hJC_part hJC_cross
    (m₁ + m₂) m₁ m₂ S₀ U₀ le_rfl hS₀ hU₀
  have hcross := zmodTiling_visible_of_partition_join hPQ hmain.1 hmain.2.1 hmain.2.2
  exact crossTiling_outerWrap h0P h0Q hPQ hmain.1 hmain.2.1 hcross hu₁ hv₁ hu₂ hv₂ c e

theorem fullClosure_isRectPartition {n : ℕ} {T₀ : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T₀)
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ_tile : ZModTiling n P Q)
    (hJC_part : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T)
    (hJC_cross : ∀ {S U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {T : Finset (ZMod n × ZMod n)} (hT : FullClosure T₀ P Q T) :
    IsRectPartition P Q T ∧ T.card = n := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hPQ : P.card * Q.card = n := hPQ_tile.card_mul
  induction hT with
  | ofJoin hTJ =>
    exact ⟨hJC_part hTJ, (joinClosure_isZModCBC hCBC hTJ).2⟩
  | @join S U hS hU g ihS ihU =>
    exact isRectPartition_gapJoin_of_crossTiling h0P h0Q hPQ ihS.1 ihU.1
      (fun c e => fullClosure_cross_tiling hCBC h0P h0Q hPQ_tile hJC_part hJC_cross hS hU c e) g
  | dilateR hT' hcop ih =>
    exact isRectPartition_dilateRight h0P hPQ ih.1 hcop
  | dilateL hT' hcop ih =>
    exact isRectPartition_dilateLeft h0Q hPQ ih.1 hcop

/-- **Cordero [Cor24, Thm 7.2] — Common-Border Multiplier Closure**:
    Every table `T ∈ FullClosure T₀ P Q` preserves the `(P, Q)`-partition of `ZMod n × ZMod n`
    (with `T.card = n`), mutual cross-tilings `ZModTiling n (rightVisible P S c) (leftVisible Q U e)`,
    unique join representations `HasUniqueJoin S U g`, and `IsZModCBC n T`. -/
theorem cordero_multiplier_closure {n : ℕ} {T₀ : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T₀)
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ_tile : ZModTiling n P Q)
    (hJC_part : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T)
    (hJC_cross : ∀ {S U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e)) :
    (∀ {T : Finset (ZMod n × ZMod n)}, FullClosure T₀ P Q T → IsRectPartition P Q T ∧ T.card = n) ∧
    (∀ {S U : Finset (ZMod n × ZMod n)}, FullClosure T₀ P Q S → FullClosure T₀ P Q U →
      ∀ c e : ZMod n,
        ZModTiling n (rightVisible P S c) (leftVisible Q U e) ∧
        (rightVisible P S c).card = P.card ∧
        (leftVisible Q U e).card = Q.card) ∧
    (∀ {S U : Finset (ZMod n × ZMod n)}, FullClosure T₀ P Q S → FullClosure T₀ P Q U →
      ∀ g : ZMod n, HasUniqueJoin S U g) ∧
    (∀ {T : Finset (ZMod n × ZMod n)}, FullClosure T₀ P Q T → IsZModCBC n T) := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hPQ : P.card * Q.card = n := hPQ_tile.card_mul
  have hpart : ∀ {T}, FullClosure T₀ P Q T → IsRectPartition P Q T ∧ T.card = n :=
    fun hT => fullClosure_isRectPartition hCBC h0P h0Q hPQ_tile hJC_part hJC_cross hT
  have hcross : ∀ {S U}, FullClosure T₀ P Q S → FullClosure T₀ P Q U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e) :=
    fun hS hU c e => fullClosure_cross_tiling hCBC h0P h0Q hPQ_tile hJC_part hJC_cross hS hU c e
  refine ⟨hpart, ?_, ?_, ?_⟩
  · intro S U hS hU c e
    exact ⟨hcross hS hU c e,
      (zmodTiling_rightVisible_of_partition (hpart hS).1 hPQ c).2,
      (zmodTiling_leftVisible_of_partition (hpart hU).1 hPQ e).2⟩
  · intro S U hS hU g
    exact hasUniqueJoin_of_crossTiling h0P h0Q (hcross hS hU) g
  · intro T hT
    exact isZModCBC_of_crossTiling_family hn h0P h0Q (FullClosure T₀ P Q)
      (fun hS hU g => FullClosure.join hS hU g)
      (fun hX => (hpart hX).2)
      (fun hS hU c e => hcross hS hU c e)
      hT

end TwoDimDFTAndCordero

end ShorAndStrongTriangle


