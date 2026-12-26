module

public import GroupsOfCodesQuestion5.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

set_option autoImplicit false

/-!
# Automaton Basics, Unambiguity, Faithful Local Action, and Flower Automaton

Formalizes Section 1 (common setup: unambiguity between fixed endpoints, first-return
characterization of `X`, acyclicity off the root, finiteness of the state space),
Section 2 (faithful permutation action of `H_e` on `Fix(e)`, unambiguous factorization
rank `|Fix(e)|`), and the flower automaton of a code `X`.
-/

namespace GroupsOfCodesQuestion5

/-! ### Basic lemmas on `wordPow`, `starSet`, and codes -/

theorem wordPow_zero {α : Type*} (w : List α) : wordPow w 0 = [] := rfl

theorem wordPow_succ {α : Type*} (w : List α) (k : ℕ) :
    wordPow w (k + 1) = w ++ wordPow w k := rfl

theorem wordPow_one {α : Type*} (w : List α) : wordPow w 1 = w := by
  simp [wordPow]

theorem wordPow_add {α : Type*} (w : List α) (m n : ℕ) :
    wordPow w (m + n) = wordPow w m ++ wordPow w n := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih => simp [wordPow, Nat.succ_add, ih, List.append_assoc]

theorem wordPow_succ_right {α : Type*} (w : List α) (k : ℕ) :
    wordPow w (k + 1) = wordPow w k ++ w := by
  rw [wordPow_add, wordPow_one]

theorem wordPow_length {α : Type*} (w : List α) (k : ℕ) :
    (wordPow w k).length = k * w.length := by
  induction k with
  | zero => simp [wordPow]
  | succ k ih => simp [wordPow, ih, Nat.succ_mul, Nat.add_comm]

theorem wordPow_mul {α : Type*} (w : List α) (m n : ℕ) :
    wordPow w (m * n) = wordPow (wordPow w m) n := by
  induction n with
  | zero => simp [wordPow]
  | succ n ih =>
    rw [Nat.mul_succ, wordPow_add, ih, wordPow_succ_right]

theorem wordPow_nil {α : Type*} (k : ℕ) : wordPow ([] : List α) k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [wordPow] using ih

theorem wordPow_comm_self {α : Type*} (w : List α) (m n : ℕ) :
    wordPow w m ++ wordPow w n = wordPow w n ++ wordPow w m := by
  rw [← wordPow_add, ← wordPow_add, Nat.add_comm]

theorem nil_mem_starSet {α : Type*} (X : Set (List α)) : [] ∈ starSet X :=
  ⟨[], by simp, rfl⟩

theorem mem_starSet_of_mem {α : Type*} {X : Set (List α)} {x : List α} (hx : x ∈ X) :
    x ∈ starSet X :=
  ⟨[x], by simpa using hx, by simp⟩

theorem append_mem_starSet {α : Type*} {X : Set (List α)} {u v : List α}
    (hu : u ∈ starSet X) (hv : v ∈ starSet X) : u ++ v ∈ starSet X := by
  rcases hu with ⟨l₁, hl₁, rfl⟩
  rcases hv with ⟨l₂, hl₂, rfl⟩
  refine ⟨l₁ ++ l₂, ?_, by simp⟩
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact hl₁ w h
  · exact hl₂ w h

theorem wordPow_mem_starSet {α : Type*} {X : Set (List α)} {w : List α}
    (hw : w ∈ starSet X) (k : ℕ) : wordPow w k ∈ starSet X := by
  induction k with
  | zero => exact nil_mem_starSet X
  | succ k ih => exact append_mem_starSet hw ih

theorem IsPrefixCode.isCode {α : Type*} {X : Set (List α)} (hp : IsPrefixCode X) :
    IsCode X := by
  refine ⟨hp.1, ?_⟩
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ hl₂ hflat
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      simp only [List.flatten_nil, List.flatten_cons] at hflat
      have hy : y = [] := (List.append_eq_nil_iff.mp hflat.symm).1
      exact (hp.1 y (hl₂ y (by simp)) hy).elim
  | cons x xs ih =>
    intro l₂ hl₁ hl₂ hflat
    cases l₂ with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil] at hflat
      have hx : x = [] := (List.append_eq_nil_iff.mp hflat).1
      exact (hp.1 x (hl₁ x (by simp)) hx).elim
    | cons y ys =>
      simp only [List.flatten_cons] at hflat
      have hxX : x ∈ X := hl₁ x (by simp)
      have hyX : y ∈ X := hl₂ y (by simp)
      have hxy : x = y := by
        rcases List.append_eq_append_iff.mp hflat with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
        · exact hp.2 x hxX (x ++ s) hyX ⟨s, rfl⟩
        · exact (hp.2 y hyX (y ++ s) hxX ⟨s, rfl⟩).symm
      subst hxy
      have htail : xs.flatten = ys.flatten := List.append_cancel_left hflat
      congr 1
      exact ih ys (fun w hw => hl₁ w (by simp [hw])) (fun w hw => hl₂ w (by simp [hw])) htail

/-! ### Basic lemmas on `IsPath`, `HasPath`, `pathRel`, and `relComp` -/

theorem relComp_assoc {Q : Type*} (R₁ R₂ R₃ : Q → Q → Prop) :
    relComp (relComp R₁ R₂) R₃ = relComp R₁ (relComp R₂ R₃) := by
  funext p q
  exact propext ⟨fun ⟨r, ⟨s, h₁, h₂⟩, h₃⟩ => ⟨s, h₁, r, h₂, h₃⟩,
    fun ⟨s, h₁, r, h₂, h₃⟩ => ⟨r, ⟨s, h₁, h₂⟩, h₃⟩⟩

theorem relEq_apply {Q : Type*} {R₁ R₂ : Q → Q → Prop} (h : R₁ = R₂) {p q : Q} :
    R₁ p q ↔ R₂ p q := by
  rw [h]

theorem IsPath.length {α Q : Type*} {A : LetterAutomaton α Q} {p q : Q} {w : List α} {ps : List Q}
    (h : IsPath A p w q ps) : ps.length = w.length := by
  induction w generalizing p ps with
  | nil =>
    rcases h with ⟨_, rfl⟩
    rfl
  | cons a w ih =>
    rcases h with ⟨r, ps', rfl, _, h'⟩
    simp [ih h']

theorem IsPath.append {α Q : Type*} {A : LetterAutomaton α Q}
    {p r q : Q} {w₁ w₂ : List α} {ps₁ ps₂ : List Q}
    (h₁ : IsPath A p w₁ r ps₁) (h₂ : IsPath A r w₂ q ps₂) :
    IsPath A p (w₁ ++ w₂) q (ps₁ ++ ps₂) := by
  induction w₁ generalizing p ps₁ with
  | nil =>
    rcases h₁ with ⟨rfl, rfl⟩
    simpa using h₂
  | cons a w₁ ih =>
    rcases h₁ with ⟨s, ps₁', rfl, hedge, h₁'⟩
    exact ⟨s, ps₁' ++ ps₂, rfl, hedge, ih h₁'⟩

theorem IsPath.split {α Q : Type*} {A : LetterAutomaton α Q}
    {p q : Q} {w₁ w₂ : List α} {ps : List Q}
    (h : IsPath A p (w₁ ++ w₂) q ps) :
    ∃ r ps₁ ps₂, ps = ps₁ ++ ps₂ ∧ IsPath A p w₁ r ps₁ ∧ IsPath A r w₂ q ps₂ := by
  induction w₁ generalizing p ps with
  | nil => exact ⟨p, [], ps, rfl, ⟨rfl, rfl⟩, h⟩
  | cons a w₁ ih =>
    rcases h with ⟨s, ps', rfl, hedge, h'⟩
    rcases ih h' with ⟨r, ps₁, ps₂, rfl, h₁, h₂⟩
    exact ⟨r, s :: ps₁, ps₂, rfl, ⟨s, ps₁, rfl, hedge, h₁⟩, h₂⟩

theorem IsPath.getLast_eq {α Q : Type*} {A : LetterAutomaton α Q}
    {p q : Q} {w : List α} {ps : List Q}
    (h : IsPath A p w q ps) (hne : ps ≠ []) :
    ps.getLast hne = q := by
  induction w generalizing p ps with
  | nil =>
    rcases h with ⟨_, rfl⟩
    exact (hne rfl).elim
  | cons a w ih =>
    rcases h with ⟨r, ps', rfl, _, h'⟩
    cases ps' with
    | nil =>
      cases w with
      | nil =>
        rcases h' with ⟨rfl, _⟩
        rfl
      | cons b w' =>
        rcases h' with ⟨_, _, hcons, _, _⟩
        exact (List.cons_ne_nil _ _ hcons.symm).elim
    | cons s ps'' =>
      simpa using ih h' (List.cons_ne_nil s ps'')

theorem IsPath.mem_end {α Q : Type*} {A : LetterAutomaton α Q}
    {p q : Q} {w : List α} {ps : List Q}
    (h : IsPath A p w q ps) (hw : w ≠ []) : q ∈ ps := by
  have hne : ps ≠ [] := by
    intro hnil
    have := h.length
    rw [hnil] at this
    exact hw (List.eq_nil_of_length_eq_zero this.symm)
  rw [← h.getLast_eq hne]
  exact List.getLast_mem hne

theorem IsPath.split_at_mem {α Q : Type*} {A : LetterAutomaton α Q}
    {p q x : Q} {w : List α} {ps : List Q}
    (h : IsPath A p w q ps) (hx : x ∈ ps) :
    ∃ w₁ w₂ ps₁ ps₂, w = w₁ ++ w₂ ∧ ps = ps₁ ++ ps₂ ∧ w₁ ≠ [] ∧
      IsPath A p w₁ x ps₁ ∧ IsPath A x w₂ q ps₂ := by
  induction w generalizing p ps with
  | nil =>
    rcases h with ⟨_, rfl⟩
    simp at hx
  | cons a w ih =>
    rcases h with ⟨r, ps', rfl, hedge, h'⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨[a], w, [x], ps', rfl, rfl, List.cons_ne_nil _ _,
        ⟨x, [], rfl, hedge, ⟨rfl, rfl⟩⟩, h'⟩
    · rcases ih h' hx' with ⟨w₁, w₂, ps₁, ps₂, rfl, rfl, _, h₁, h₂⟩
      exact ⟨a :: w₁, w₂, r :: ps₁, ps₂, rfl, rfl, List.cons_ne_nil _ _,
        ⟨r, ps₁, rfl, hedge, h₁⟩, h₂⟩

theorem HasPath.nil {α Q : Type*} (A : LetterAutomaton α Q) (p : Q) : HasPath A p [] p :=
  ⟨[], rfl, rfl⟩

theorem HasPath.nil_iff {α Q : Type*} (A : LetterAutomaton α Q) (p q : Q) :
    HasPath A p [] q ↔ p = q := by
  constructor
  · rintro ⟨_, rfl, _⟩; rfl
  · rintro rfl; exact HasPath.nil A p

theorem HasPath.append {α Q : Type*} {A : LetterAutomaton α Q}
    {p r q : Q} {w₁ w₂ : List α}
    (h₁ : HasPath A p w₁ r) (h₂ : HasPath A r w₂ q) : HasPath A p (w₁ ++ w₂) q := by
  rcases h₁ with ⟨ps₁, h₁⟩
  rcases h₂ with ⟨ps₂, h₂⟩
  exact ⟨ps₁ ++ ps₂, h₁.append h₂⟩

theorem HasPath.split {α Q : Type*} {A : LetterAutomaton α Q}
    {p q : Q} {w₁ w₂ : List α}
    (h : HasPath A p (w₁ ++ w₂) q) : ∃ r, HasPath A p w₁ r ∧ HasPath A r w₂ q := by
  rcases h with ⟨ps, h⟩
  rcases h.split with ⟨r, ps₁, ps₂, _, h₁, h₂⟩
  exact ⟨r, ⟨ps₁, h₁⟩, ⟨ps₂, h₂⟩⟩

theorem pathRel_nil {α Q : Type*} (A : LetterAutomaton α Q) :
    pathRel A [] = Eq := by
  funext p q
  exact propext (HasPath.nil_iff A p q)

theorem pathRel_append {α Q : Type*} (A : LetterAutomaton α Q) (w₁ w₂ : List α) :
    pathRel A (w₁ ++ w₂) = relComp (pathRel A w₁) (pathRel A w₂) := by
  funext p q
  exact propext ⟨HasPath.split, fun ⟨_, h₁, h₂⟩ => h₁.append h₂⟩

theorem relComp_eq_left {Q : Type*} (R : Q → Q → Prop) : relComp Eq R = R := by
  funext p q
  exact propext ⟨fun ⟨_, h, hR⟩ => h ▸ hR, fun hR => ⟨p, rfl, hR⟩⟩

theorem relComp_eq_right {Q : Type*} (R : Q → Q → Prop) : relComp R Eq = R := by
  funext p q
  exact propext ⟨fun ⟨_, hR, h⟩ => h ▸ hR, fun hR => ⟨q, hR, rfl⟩⟩

theorem pathRel_wordPow_idem {α Q : Type*} {A : LetterAutomaton α Q} {w : List α}
    {e : Q → Q → Prop} (hw : pathRel A w = e) (hid : relComp e e = e) :
    ∀ k : ℕ, 1 ≤ k → pathRel A (wordPow w k) = e
  | 0, hk => by omega
  | 1, _ => by simpa [wordPow_one] using hw
  | k + 2, _ => by
    rw [wordPow_succ, pathRel_append, hw, pathRel_wordPow_idem hw hid (k + 1) (by omega), hid]

theorem InTransitionMonoid.comp {α Q : Type*} {A : LetterAutomaton α Q}
    {R₁ R₂ : Q → Q → Prop} (h₁ : InTransitionMonoid A R₁) (h₂ : InTransitionMonoid A R₂) :
    InTransitionMonoid A (relComp R₁ R₂) := by
  rcases h₁ with ⟨w₁, rfl⟩
  rcases h₂ with ⟨w₂, rfl⟩
  exact ⟨w₁ ++ w₂, pathRel_append A w₁ w₂⟩

/-! ### Unambiguity between fixed endpoints -/

theorem IsTrimUnambiguousFor.unambig {α Q : Type*} {A : LetterAutomaton α Q} {X : Set (List α)}
    (htrim : IsTrimUnambiguousFor A X) {p q : Q} {w : List α} {ps₁ ps₂ : List Q}
    (h₁ : IsPath A p w q ps₁) (h₂ : IsPath A p w q ps₂) : ps₁ = ps₂ := by
  rcases htrim.1 p with ⟨w₁, _, ⟨ps_in, h_in⟩, _⟩
  rcases htrim.1 q with ⟨_, w₂, _, ⟨ps_out, h_out⟩⟩
  have hp₁ := (h_in.append h₁).append h_out
  have hp₂ := (h_in.append h₂).append h_out
  have heq := htrim.2.2 (w₁ ++ w ++ w₂) _ _ hp₁ hp₂
  have heq' : ps_in ++ (ps₁ ++ ps_out) = ps_in ++ (ps₂ ++ ps_out) := by
    simpa [List.append_assoc] using heq
  exact List.append_cancel_right (List.append_cancel_left heq')

theorem IsTrimUnambiguousFor.split_unique {α Q : Type*} {A : LetterAutomaton α Q}
    {X : Set (List α)} (htrim : IsTrimUnambiguousFor A X)
    {p r₁ r₂ q : Q} {w₁ w₂ : List α}
    (h₁a : HasPath A p w₁ r₁) (h₁b : HasPath A r₁ w₂ q)
    (h₂a : HasPath A p w₁ r₂) (h₂b : HasPath A r₂ w₂ q) : r₁ = r₂ := by
  rcases h₁a with ⟨ps₁a, h₁a⟩
  rcases h₁b with ⟨ps₁b, h₁b⟩
  rcases h₂a with ⟨ps₂a, h₂a⟩
  rcases h₂b with ⟨ps₂b, h₂b⟩
  have heq := htrim.unambig (h₁a.append h₁b) (h₂a.append h₂b)
  have hlen : ps₁a.length = ps₂a.length := by rw [h₁a.length, h₂a.length]
  have hps : ps₁a = ps₂a := (List.append_inj heq hlen).1
  cases w₁ with
  | nil =>
    rcases h₁a with ⟨rfl, _⟩
    rcases h₂a with ⟨rfl, _⟩
    rfl
  | cons a w₁' =>
    have hne₁ : ps₁a ≠ [] := by
      intro hnil
      have := h₁a.length
      simp [hnil] at this
    have hne₂ : ps₂a ≠ [] := hps ▸ hne₁
    rw [← h₁a.getLast_eq hne₁, ← h₂a.getLast_eq hne₂]
    congr 1

/-! ### First returns, acyclicity off root, and finiteness of `Q` -/

/-- `IsFirstReturn A w ps` holds when `ps` is a nonempty path from `root` to `root`
that does not visit `root` at any interior step. -/
def IsFirstReturn {α Q : Type*} (A : LetterAutomaton α Q) (w : List α) (ps : List Q) : Prop :=
  w ≠ [] ∧ IsPath A A.root w A.root ps ∧ A.root ∉ ps.dropLast

theorem IsPath.exists_suffix_avoiding_root {α Q : Type*} {A : LetterAutomaton α Q}
    {p q : Q} {w : List α} {ps : List Q}
    (h : IsPath A p w q ps) (hp : p = A.root) (_hq : q ≠ A.root) :
    ∃ w' ps', IsPath A A.root w' q ps' ∧ A.root ∉ ps' := by
  classical
  induction hlen : w.length using Nat.strong_induction_on generalizing p w ps with
  | ind n ih =>
    subst hp
    by_cases hmem : A.root ∈ ps
    · rcases h.split_at_mem hmem with ⟨w₁, w₂, ps₁, ps₂, rfl, rfl, hw₁, _, h₂⟩
      have hw₂_lt : w₂.length < n := by
        rw [← hlen, List.length_append]
        have : 0 < w₁.length := List.length_pos_of_ne_nil hw₁
        omega
      exact ih w₂.length hw₂_lt h₂ rfl rfl
    · exact ⟨w, ps, h, hmem⟩

theorem IsPath.exists_prefix_first_hit_root {α Q : Type*} {A : LetterAutomaton α Q}
    {p q : Q} {w : List α} {ps : List Q}
    (h : IsPath A p w q ps) (hp : p ≠ A.root) (hq : q = A.root) :
    ∃ w' ps', w' ≠ [] ∧ IsPath A p w' A.root ps' ∧ A.root ∉ ps'.dropLast := by
  classical
  induction hlen : w.length using Nat.strong_induction_on generalizing q w ps with
  | ind n ih =>
    subst hq
    have hw_ne : w ≠ [] := by
      rintro rfl
      rcases h with ⟨hEq, _⟩
      exact hp hEq
    by_cases hmem : A.root ∈ ps.dropLast
    · have hmem' : A.root ∈ ps := List.dropLast_subset ps hmem
      -- Split at an earlier occurrence of root: specifically, take the dropLast prefix
      have hps_ne : ps ≠ [] := by
        intro hnil
        have := h.length
        rw [hnil] at this
        exact hw_ne (List.eq_nil_of_length_eq_zero this.symm)
      have hw_split : w = w.dropLast ++ [w.getLast hw_ne] := (List.dropLast_append_getLast hw_ne).symm
      rw [hw_split] at h
      rcases h.split with ⟨r, ps₁, ps₂, hps_eq, h₁, h₂⟩
      have hps₁_eq : ps₁ = ps.dropLast := by
        have hlen₁ : ps₁.length = w.dropLast.length := h₁.length
        have hlen₂ : ps₂.length = 1 := by simpa using h₂.length
        rw [hps_eq, List.dropLast_append_of_ne_nil (by intro h0; simp [h0] at hlen₂)]
        have : ps₂.dropLast = [] := by
          cases ps₂ with
          | nil => simp at hlen₂
          | cons a t =>
            cases t with
            | nil => rfl
            | cons b t' => simp at hlen₂
        simp [this]
      rw [← hps₁_eq] at hmem
      rcases h₁.split_at_mem hmem with ⟨u₁, u₂, qs₁, qs₂, hu, _, hu₁, h_u₁, _⟩
      have hu₁_lt : u₁.length < n := by
        rw [← hlen, hw_split, hu]
        simp
      exact ih u₁.length hu₁_lt h_u₁ rfl rfl
    · exact ⟨w, ps, hw_ne, h, hmem⟩

theorem IsTrimUnambiguousFor.firstReturn_mem {α Q : Type*} {A : LetterAutomaton α Q}
    {X : Set (List α)} (htrim : IsTrimUnambiguousFor A X) (hcode : IsCode X)
    {w : List α} {ps : List Q} (hfr : IsFirstReturn A w ps) : w ∈ X := by
  rcases hfr with ⟨hw_ne, hpath, hno⟩
  have hw_star : w ∈ starSet X := (htrim.2.1 w).mp ⟨ps, hpath⟩
  rcases hw_star with ⟨l, hl, rfl⟩
  cases l with
  | nil => exact (hw_ne rfl).elim
  | cons x xs =>
    cases xs with
    | nil =>
      simpa using hl x (by simp)
    | cons y ys =>
      have hxX : x ∈ X := hl x (by simp)
      have hx_ne : x ≠ [] := hcode.1 x hxX
      have hyX : y ∈ X := hl y (by simp)
      have hy_ne : y ≠ [] := hcode.1 y hyX
      have hxs_ne : (y :: ys).flatten ≠ [] := by
        intro h0
        simp only [List.flatten_cons, List.append_eq_nil_iff] at h0
        exact hy_ne h0.1
      have ⟨ps₁, hps₁⟩ : HasPath A A.root x A.root :=
        (htrim.2.1 x).mpr (mem_starSet_of_mem hxX)
      have ⟨ps₂, hps₂⟩ : HasPath A A.root (y :: ys).flatten A.root :=
        (htrim.2.1 _).mpr ⟨y :: ys, fun u hu => hl u (by simp [hu]), rfl⟩
      have hcat : IsPath A A.root (x :: y :: ys).flatten A.root (ps₁ ++ ps₂) := by
        simpa [List.flatten_cons] using hps₁.append hps₂
      have heq : ps = ps₁ ++ ps₂ := htrim.2.2 _ _ _ hpath hcat
      have hps₂_ne : ps₂ ≠ [] := by
        intro h0
        have := hps₂.length
        rw [h0] at this
        exact hxs_ne (List.eq_nil_of_length_eq_zero this.symm)
      have hroot_mem : A.root ∈ ps₁ := hps₁.mem_end hx_ne
      have hroot_drop : A.root ∈ (ps₁ ++ ps₂).dropLast := by
        rw [List.dropLast_append_of_ne_nil hps₂_ne]
        exact List.mem_append_left _ hroot_mem
      rw [← heq] at hroot_drop
      exact (hno hroot_drop).elim

theorem IsTrimUnambiguousFor.mem_firstReturn {α Q : Type*} {A : LetterAutomaton α Q}
    {X : Set (List α)} (htrim : IsTrimUnambiguousFor A X) (hcode : IsCode X)
    {x : List α} (hx : x ∈ X) :
    ∃ ps, IsFirstReturn A x ps := by
  have hx_ne : x ≠ [] := hcode.1 x hx
  rcases (htrim.2.1 x).mpr (mem_starSet_of_mem hx) with ⟨ps, hpath⟩
  refine ⟨ps, hx_ne, hpath, ?_⟩
  intro hmem
  have hps_ne : ps ≠ [] := by
    intro h0
    have := hpath.length
    rw [h0] at this
    exact hx_ne (List.eq_nil_of_length_eq_zero this.symm)
  have hx_split : x = x.dropLast ++ [x.getLast hx_ne] := (List.dropLast_append_getLast hx_ne).symm
  rw [hx_split] at hpath
  rcases hpath.split with ⟨r, ps₁, ps₂, hps_eq, h₁, h₂⟩
  have hps₁_eq : ps₁ = ps.dropLast := by
    have hlen₂ : ps₂.length = 1 := by simpa using h₂.length
    rw [hps_eq, List.dropLast_append_of_ne_nil (by intro h0; simp [h0] at hlen₂)]
    have : ps₂.dropLast = [] := by
      cases ps₂ with
      | nil => simp at hlen₂
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b t' => simp at hlen₂
    simp [this]
  rw [← hps₁_eq] at hmem
  rcases h₁.split_at_mem hmem with ⟨u₁, u₂, qs₁, qs₂, hu, _, hu₁, h_u₁, h_u₂⟩
  have h_u₂_end : IsPath A A.root (u₂ ++ [x.getLast hx_ne]) A.root (qs₂ ++ ps₂) := h_u₂.append h₂
  have hw₁_star : u₁ ∈ starSet X := (htrim.2.1 u₁).mp ⟨qs₁, h_u₁⟩
  have hw₂_star : u₂ ++ [x.getLast hx_ne] ∈ starSet X :=
    (htrim.2.1 _).mp ⟨qs₂ ++ ps₂, h_u₂_end⟩
  rcases hw₁_star with ⟨l₁, hl₁, hflat₁⟩
  rcases hw₂_star with ⟨l₂, hl₂, hflat₂⟩
  have hflat : (l₁ ++ l₂).flatten = [x].flatten := by
    simp only [List.flatten_append, hflat₁, hflat₂, List.flatten_singleton, ← List.append_assoc,
      ← hu, ← hx_split]
  have hl_eq : l₁ ++ l₂ = [x] :=
    hcode.2 (l₁ ++ l₂) [x]
      (fun w hw => (List.mem_append.mp hw).elim (hl₁ w) (hl₂ w))
      (fun w hw => by simpa [List.mem_singleton.mp hw] using hx) hflat
  have hl₁_ne : l₁ ≠ [] := by
    rintro rfl
    exact hu₁ hflat₁.symm
  have hl₂_ne : l₂ ≠ [] := by
    rintro rfl
    simp at hflat₂
  have hlen_ge : 2 ≤ (l₁ ++ l₂).length := by
    rw [List.length_append]
    have h1 : 1 ≤ l₁.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hl₁_ne)
    have h2 : 1 ≤ l₂.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hl₂_ne)
    omega
  rw [hl_eq] at hlen_ge
  simp at hlen_ge

theorem IsTrimUnambiguousFor.finite_states {α Q : Type*} {A : LetterAutomaton α Q}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (htrim : IsTrimUnambiguousFor A (X : Set (List α))) : Finite Q := by
  classical
  have hcover : (Set.univ : Set Q) ⊆
      insert A.root (⋃ x ∈ (X : Set (List α)),
        {q : Q | ∃ ps, IsPath A A.root x A.root ps ∧ q ∈ ps}) := by
    intro q _
    by_cases hq : q = A.root
    · exact Or.inl hq
    · right
      rcases htrim.1 q with ⟨w₁, w₂, ⟨ps₁, h₁⟩, ⟨ps₂, h₂⟩⟩
      rcases h₁.exists_suffix_avoiding_root rfl hq with ⟨u₁, qs₁, hu₁, hno₁⟩
      rcases h₂.exists_prefix_first_hit_root hq rfl with ⟨u₂, qs₂, hu₂_ne, hu₂, hno₂⟩
      have hcat : IsPath A A.root (u₁ ++ u₂) A.root (qs₁ ++ qs₂) := hu₁.append hu₂
      have hu₁_ne : u₁ ≠ [] := by
        rintro rfl
        rcases hu₁ with ⟨hEq, _⟩
        exact hq hEq.symm
      have hqs₂_ne : qs₂ ≠ [] := by
        intro h0
        have := hu₂.length
        rw [h0] at this
        exact hu₂_ne (List.eq_nil_of_length_eq_zero this.symm)
      have hno_root : A.root ∉ (qs₁ ++ qs₂).dropLast := by
        rw [List.dropLast_append_of_ne_nil hqs₂_ne, List.mem_append]
        rintro (h | h)
        · exact hno₁ h
        · exact hno₂ h
      have hfr : IsFirstReturn A (u₁ ++ u₂) (qs₁ ++ qs₂) :=
        ⟨by simp [hu₁_ne], hcat, hno_root⟩
      have hmemX : u₁ ++ u₂ ∈ (X : Set (List α)) := htrim.firstReturn_mem hcode hfr
      exact Set.mem_iUnion₂.mpr ⟨u₁ ++ u₂, hmemX, qs₁ ++ qs₂, hcat,
        List.mem_append_left _ (hu₁.mem_end hu₁_ne)⟩
  have hfin_each : ∀ x ∈ (X : Set (List α)),
      {q : Q | ∃ ps, IsPath A A.root x A.root ps ∧ q ∈ ps}.Finite := by
    intro x hx
    rcases (htrim.2.1 x).mpr (mem_starSet_of_mem hx) with ⟨ps₀, hps₀⟩
    have hsub : {q : Q | ∃ ps, IsPath A A.root x A.root ps ∧ q ∈ ps} ⊆ {q | q ∈ ps₀} := by
      rintro q ⟨ps, hps, hq⟩
      rw [htrim.2.2 x ps ps₀ hps hps₀] at hq
      exact hq
    exact (List.finite_toSet ps₀).subset hsub
  have hfin_union : (insert A.root (⋃ x ∈ (X : Set (List α)),
      {q : Q | ∃ ps, IsPath A A.root x A.root ps ∧ q ∈ ps})).Finite :=
    Set.Finite.insert A.root (X.finite_toSet.biUnion hfin_each)
  exact Set.finite_univ_iff.mp (hfin_union.subset hcover)

theorem IsTrimUnambiguousFor.acyclic_off_root {α Q : Type*} {A : LetterAutomaton α Q}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    {q : Q} {w : List α} {ps : List Q}
    (hq : q ≠ A.root) (hw : w ≠ []) (hpath : IsPath A q w q ps) :
    A.root ∈ ps := by
  by_contra hno
  rcases htrim.1 q with ⟨w₁, w₂, ⟨ps₁, h₁⟩, ⟨ps₂, h₂⟩⟩
  rcases h₁.exists_suffix_avoiding_root rfl hq with ⟨u₁, qs₁, hu₁, hno₁⟩
  rcases h₂.exists_prefix_first_hit_root hq rfl with ⟨u₂, qs₂, hu₂_ne, hu₂, hno₂⟩
  have hpow : ∀ k : ℕ, ∃ ps_k, IsPath A q (wordPow w k) q ps_k ∧ A.root ∉ ps_k := by
    intro k
    induction k with
    | zero => exact ⟨[], ⟨rfl, rfl⟩, by simp⟩
    | succ k ih =>
      rcases ih with ⟨ps_k, hpk, hnok⟩
      refine ⟨ps ++ ps_k, hpath.append hpk, ?_⟩
      rw [List.mem_append]
      rintro (h | h)
      · exact hno h
      · exact hnok h
  have hqs₂_ne : qs₂ ≠ [] := by
    intro h0
    have := hu₂.length
    rw [h0] at this
    exact hu₂_ne (List.eq_nil_of_length_eq_zero this.symm)
  have hmem : ∀ k : ℕ, u₁ ++ wordPow w k ++ u₂ ∈ X := by
    intro k
    rcases hpow k with ⟨ps_k, hpk, hnok⟩
    have hcat : IsPath A A.root (u₁ ++ wordPow w k ++ u₂) A.root ((qs₁ ++ ps_k) ++ qs₂) :=
      (hu₁.append hpk).append hu₂
    have hne : u₁ ++ wordPow w k ++ u₂ ≠ [] := by
      intro h0
      simp only [List.append_eq_nil_iff] at h0
      exact hu₂_ne h0.2
    have hnodrop : A.root ∉ ((qs₁ ++ ps_k) ++ qs₂).dropLast := by
      rw [List.dropLast_append_of_ne_nil hqs₂_ne, List.mem_append, List.mem_append]
      rintro ((h | h) | h)
      · exact hno₁ h
      · exact hnok h
      · exact hno₂ h
    exact Finset.mem_coe.mp (htrim.firstReturn_mem hcode ⟨hne, hcat, hnodrop⟩)
  -- Pick k larger than max length in X
  let M := X.sup List.length
  have hle : (u₁ ++ wordPow w (M + 1) ++ u₂).length ≤ M :=
    Finset.le_sup (f := List.length) (hmem (M + 1))
  have hw_pos : 1 ≤ w.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hw)
  have hlen : (u₁ ++ wordPow w (M + 1) ++ u₂).length =
      u₁.length + (M + 1) * w.length + u₂.length := by
    simp [wordPow_length, Nat.add_assoc]
  have : M + 1 ≤ (M + 1) * w.length := Nat.le_mul_of_pos_right _ hw_pos
  omega

/-! ### Idempotents, `Fix(e)`, unambiguous rank, and faithful local action -/

theorem IsIdempotent.pow_rel {Q : Type*} {e : Q → Q → Prop} (hid : relComp e e = e) :
    ∀ n : ℕ, ∀ f : Fin (n + 1) → Q, (∀ i : Fin n, e (f i.castSucc) (f i.succ)) →
      ∀ i j : Fin (n + 1), i < j → e (f i) (f j) := by
  intro n f hf i j hij
  have hstep : ∀ d : ℕ, ∀ a b : Fin (n + 1), a.1 + d + 1 = b.1 → e (f a) (f b) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have ha : a.1 < n := by omega
      have h1 : a = Fin.castSucc ⟨a.1, ha⟩ := Fin.ext rfl
      have h2 : b = Fin.succ ⟨a.1, ha⟩ := Fin.ext (by simp; omega)
      rw [h1, h2]
      exact hf ⟨a.1, ha⟩
    | succ d ih =>
      intro a b hab
      have hmid_lt : a.1 + d + 1 < n + 1 := by omega
      let c : Fin (n + 1) := ⟨a.1 + d + 1, hmid_lt⟩
      have h1 : e (f a) (f c) := ih a c rfl
      have hc_lt : c.1 < n := by dsimp [c]; omega
      have h2 : e (f c) (f b) := by
        have hc1 : c = Fin.castSucc ⟨c.1, hc_lt⟩ := Fin.ext rfl
        have hb1 : b = Fin.succ ⟨c.1, hc_lt⟩ := Fin.ext (by simp [c]; omega)
        rw [hc1, hb1]
        exact hf ⟨c.1, hc_lt⟩
      have hcomp : relComp e e (f a) (f b) := ⟨f c, h1, h2⟩
      rwa [hid] at hcomp
  exact hstep (j.1 - i.1 - 1) i j (by omega)

/-- Generalized chain expansion for an idempotent relation. -/
theorem exists_idem_chain {Q : Type*} {e : Q → Q → Prop} (hid : relComp e e = e) :
    ∀ n : ℕ, 1 ≤ n → ∀ p q : Q, e p q →
      ∃ f : Fin (n + 1) → Q,
        f 0 = p ∧ f (Fin.last n) = q ∧ ∀ i : Fin n, e (f i.castSucc) (f i.succ) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _ p q hpq
    cases n with
    | zero =>
      refine ⟨fun i => if i.1 = 0 then p else q, rfl, rfl, fun i => ?_⟩
      simp [hpq]
    | succ m =>
      have hcomp : relComp e e p q := hid.symm ▸ hpq
      rcases hcomp with ⟨r, hpr, hrq⟩
      rcases ih (by omega) r q hrq with ⟨g, hg0, hglast, hgstep⟩
      refine ⟨Fin.cons p g, rfl, ?_, fun i => ?_⟩
      · have hlast : Fin.last (m + 1 + 1) = (Fin.last (m + 1)).succ := rfl
        rw [hlast, Fin.cons_succ]
        exact hglast
      · refine Fin.cases ?_ ?_ i
        · simpa [hg0] using hpr
        · intro j
          simpa using hgstep j

theorem IsIdempotent.exists_fix_factor {Q : Type*} [Finite Q]
    {e : Q → Q → Prop} (hid : relComp e e = e) {p q : Q} (hpq : e p q) :
    ∃ s ∈ fixSet e, e p s ∧ e s q := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let N := Fintype.card Q + 1
  rcases exists_idem_chain hid N (by omega) p q hpq with ⟨f, hf0, hflast, hstep⟩
  have hlt : Fintype.card Q < Fintype.card (Fin (N + 1)) := by
    simp [N]
  rcases Fintype.exists_ne_map_eq_of_card_lt f hlt with ⟨i, j, hij_ne, hfij⟩
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  have hs_fix : f i ∈ fixSet e := by
    change e (f i) (f i)
    have hpow := IsIdempotent.pow_rel hid N f hstep i j hij
    rwa [← hfij] at hpow
  refine ⟨f i, hs_fix, ?_, ?_⟩
  · by_cases hi0 : i = 0
    · rw [hi0, hf0] at hs_fix ⊢
      exact hs_fix
    · rw [← hf0]
      exact IsIdempotent.pow_rel hid N f hstep 0 i (Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)))
  · by_cases hjN : j = Fin.last N
    · rw [hfij, hjN, hflast]
      rw [hfij, hjN, hflast] at hs_fix
      exact hs_fix
    · rw [hfij, ← hflast]
      exact IsIdempotent.pow_rel hid N f hstep j (Fin.last N)
        (lt_of_le_of_ne (Fin.le_last j) hjN)

theorem IsIdempotent.fix_eq_of_rel {α Q : Type*} {A : LetterAutomaton α Q} {X : Set (List α)}
    (htrim : IsTrimUnambiguousFor A X) {e : Q → Q → Prop} (he : IsIdempotent A e)
    {s₁ s₂ : Q} (hs₁ : s₁ ∈ fixSet e) (hs₂ : s₂ ∈ fixSet e) (hrel : e s₁ s₂) :
    s₁ = s₂ := by
  rcases he.1 with ⟨w, rfl⟩
  exact htrim.split_unique hs₁ hrel hrel hs₂

theorem IsIdempotent.unambig_factorization {α Q : Type*} {A : LetterAutomaton α Q}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    {e : Q → Q → Prop} (he : IsIdempotent A e) :
    HasUnambigFactorization e (fixSet e).ncard ∧
      ∀ r : ℕ, HasUnambigFactorization e r → (fixSet e).ncard ≤ r := by
  have : Finite Q := htrim.finite_states X hcode
  have hfin : (fixSet e).Finite := Set.toFinite (fixSet e)
  let _ : Fintype (fixSet e) := hfin.fintype
  have hcard : Fintype.card (fixSet e) = (fixSet e).ncard := by
    rw [Set.ncard_eq_toFinset_card (fixSet e) hfin, Set.Finite.card_toFinset]
  let equiv : fixSet e ≃ Fin (fixSet e).ncard :=
    (Fintype.equivFin (fixSet e)).trans (finCongr hcard)
  constructor
  · refine ⟨fun p i => e p (equiv.symm i).1, fun i q => e (equiv.symm i).1 q, ?_⟩
    intro p q
    constructor
    · constructor
      · intro hpq
        rcases IsIdempotent.exists_fix_factor he.2 hpq with ⟨s, hs, hps, hsq⟩
        refine ⟨equiv ⟨s, hs⟩, ?_, ?_⟩
        · simpa using hps
        · simpa using hsq
      · rintro ⟨i, hpi, hiq⟩
        have hcomp : relComp e e p q := ⟨(equiv.symm i).1, hpi, hiq⟩
        rwa [he.2] at hcomp
    · intro i j hpi hiq hpj hjq
      rcases he.1 with ⟨w, rfl⟩
      have heq_val : (equiv.symm i).1 = (equiv.symm j).1 :=
        htrim.split_unique hpi hiq hpj hjq
      exact equiv.symm.injective (Subtype.ext heq_val)
  · intro r ⟨P, S, hPS⟩
    have hex : ∀ s : fixSet e, ∃ i : Fin r, P s.1 i ∧ S i s.1 := fun s =>
      (hPS s.1 s.1).1.mp s.2
    choose idx hP hS using hex
    have hinj : Function.Injective idx := by
      intro s₁ s₂ hidx
      have hrel : e s₁.1 s₂.1 := (hPS s₁.1 s₂.1).1.mpr ⟨idx s₁, hP s₁, hidx ▸ hS s₂⟩
      exact Subtype.ext (he.fix_eq_of_rel htrim s₁.2 s₂.2 hrel)
    rw [← hcard]
    simpa using Fintype.card_le_of_injective idx hinj

/-- Faithful restriction of `H_e` to `Equiv.Perm (fixSet e)` (Section 2). -/
theorem local_group_faithful_action_thm {α Q : Type*}
    (X : Finset (List α)) (hcode : IsCode (X : Set (List α)))
    (A : LetterAutomaton α Q) (htrim : IsTrimUnambiguousFor A (X : Set (List α)))
    (e : Q → Q → Prop) (he : IsIdempotent A e) :
    Finite Q ∧
    (fixSet e).Finite ∧
    (∀ h : Q → Q → Prop, InHClass A e h →
      ∃! σ : Equiv.Perm (fixSet e), ∀ p q : fixSet e, h p.1 q.1 ↔ q = σ p) ∧
    (∀ h₁ h₂ : Q → Q → Prop, InHClass A e h₁ → InHClass A e h₂ →
      (∀ p q : fixSet e, h₁ p.1 q.1 ↔ h₂ p.1 q.1) → h₁ = h₂) ∧
    IsLocalPerm A e 1 ∧
    (∀ σ τ, IsLocalPerm A e σ → IsLocalPerm A e τ → IsLocalPerm A e (σ * τ)) ∧
    (∀ σ, IsLocalPerm A e σ → IsLocalPerm A e σ⁻¹) := by
  have : Finite Q := htrim.finite_states X hcode
  have hfin : (fixSet e).Finite := Set.toFinite (fixSet e)
  -- Helper: any h with e h = h, h e = h factors through Fix(e)
  have hfactor : ∀ h : Q → Q → Prop, relComp e h = h → relComp h e = h →
      ∀ p q : Q, h p q ↔ ∃ s ∈ fixSet e, ∃ t ∈ fixSet e, e p s ∧ h s t ∧ e t q := by
    intro h heh hhe p q
    constructor
    · intro hpq
      have h1 : relComp e h p q := by rw [heh]; exact hpq
      rcases h1 with ⟨r₁, hpr₁, hr₁q⟩
      rcases IsIdempotent.exists_fix_factor he.2 hpr₁ with ⟨s, hs, hps, hsr₁⟩
      have hsq : h s q := by rw [← heh]; exact ⟨r₁, hsr₁, hr₁q⟩
      have h2 : relComp h e s q := by rw [hhe]; exact hsq
      rcases h2 with ⟨r₂, hsr₂, hr₂q⟩
      rcases IsIdempotent.exists_fix_factor he.2 hr₂q with ⟨t, ht, hr₂t, htq⟩
      have hst : h s t := by rw [← hhe]; exact ⟨r₂, hsr₂, hr₂t⟩
      exact ⟨s, hs, t, ht, hps, hst, htq⟩
    · rintro ⟨s, _, t, _, hps, hst, htq⟩
      have hpt : h p t := by rw [← heh]; exact ⟨s, hps, hst⟩
      rw [← hhe]; exact ⟨t, hpt, htq⟩
  have hperm : ∀ h : Q → Q → Prop, InHClass A e h →
      ∃! σ : Equiv.Perm (fixSet e), ∀ p q : fixSet e, h p.1 q.1 ↔ q = σ p := by
    intro h hh
    rcases hh with ⟨_, heh, hhe, h', _, heh', hhe', hhh', hh'h⟩
    have hex_right : ∀ p : fixSet e, ∃ q : fixSet e, h p.1 q.1 := by
      intro p
      have hcomp : relComp h h' p.1 p.1 := (relEq_apply hhh').mpr p.2
      rcases hcomp with ⟨r, hpr, _⟩
      have h1 : relComp h e p.1 r := (relEq_apply hhe).mpr hpr
      rcases h1 with ⟨u, hpu, hur⟩
      rcases IsIdempotent.exists_fix_factor he.2 hur with ⟨q, hq, huq, _⟩
      exact ⟨⟨q, hq⟩, (relEq_apply hhe).mp ⟨u, hpu, huq⟩⟩
    have hex_left : ∀ q : fixSet e, ∃ p : fixSet e, h' q.1 p.1 := by
      intro q
      have hcomp : relComp h' h q.1 q.1 := (relEq_apply hh'h).mpr q.2
      rcases hcomp with ⟨r, hqr, _⟩
      have h1 : relComp h' e q.1 r := (relEq_apply hhe').mpr hqr
      rcases h1 with ⟨u, hqu, hur⟩
      rcases IsIdempotent.exists_fix_factor he.2 hur with ⟨p, hp, hup, _⟩
      exact ⟨⟨p, hp⟩, (relEq_apply hhe').mp ⟨u, hqu, hup⟩⟩
    have huniq_right : ∀ p q₁ q₂ : fixSet e, h p.1 q₁.1 → h p.1 q₂.1 → q₁ = q₂ := by
      intro p q₁ q₂ h1 h2
      rcases hex_left q₁ with ⟨s, hq₁s⟩
      have heps : e p.1 s.1 := (relEq_apply hhh').mp ⟨q₁.1, h1, hq₁s⟩
      have hsp : p = s := Subtype.ext (he.fix_eq_of_rel htrim p.2 s.2 heps)
      subst hsp
      have heq₁q₂ : e q₁.1 q₂.1 := (relEq_apply hh'h).mp ⟨p.1, hq₁s, h2⟩
      exact Subtype.ext (he.fix_eq_of_rel htrim q₁.2 q₂.2 heq₁q₂)
    choose f hf using hex_right
    choose g hg using hex_left
    have hgf : ∀ p : fixSet e, g (f p) = p := by
      intro p
      have he1 : e p.1 (g (f p)).1 := (relEq_apply hhh').mp ⟨(f p).1, hf p, hg (f p)⟩
      exact (Subtype.ext (he.fix_eq_of_rel htrim p.2 (g (f p)).2 he1)).symm
    have hfg : ∀ q : fixSet e, f (g q) = q := by
      intro q
      have he1 : e q.1 (f (g q)).1 := (relEq_apply hh'h).mp ⟨(g q).1, hg q, hf (g q)⟩
      exact (Subtype.ext (he.fix_eq_of_rel htrim q.2 (f (g q)).2 he1)).symm
    let σ : Equiv.Perm (fixSet e) := ⟨f, g, hgf, hfg⟩
    refine ⟨σ, ?_, ?_⟩
    · intro p q
      constructor
      · intro hpq
        exact huniq_right p q (f p) hpq (hf p)
      · rintro rfl
        exact hf p
    · intro τ hτ
      apply Equiv.ext
      intro p
      exact ((hτ p (f p)).mp (hf p)).symm
  have hfaith : ∀ h₁ h₂ : Q → Q → Prop, InHClass A e h₁ → InHClass A e h₂ →
      (∀ p q : fixSet e, h₁ p.1 q.1 ↔ h₂ p.1 q.1) → h₁ = h₂ := by
    intro h₁ h₂ hh₁ hh₂ heq
    funext p q
    rw [hfactor h₁ hh₁.2.1 hh₁.2.2.1, hfactor h₂ hh₂.2.1 hh₂.2.2.1]
    exact propext ⟨fun ⟨s, hs, t, ht, hps, hst, htq⟩ =>
        ⟨s, hs, t, ht, hps, (heq ⟨s, hs⟩ ⟨t, ht⟩).mp hst, htq⟩,
      fun ⟨s, hs, t, ht, hps, hst, htq⟩ =>
        ⟨s, hs, t, ht, hps, (heq ⟨s, hs⟩ ⟨t, ht⟩).mpr hst, htq⟩⟩
  have he_inH : InHClass A e e :=
    ⟨he.1, he.2, he.2, e, he.1, he.2, he.2, he.2, he.2⟩
  refine ⟨‹Finite Q›, hfin, hperm, hfaith, ?_, ?_, ?_⟩
  · refine ⟨e, he_inH, fun p q => ?_⟩
    constructor
    · intro hpq
      exact (Subtype.ext (he.fix_eq_of_rel htrim p.2 q.2 hpq)).symm
    · intro hEq
      have hqp : q = p := hEq
      subst hqp
      exact q.2
  · rintro σ τ ⟨h₁, hh₁, hσ⟩ ⟨h₂, hh₂, hτ⟩
    -- Note: (σ * τ) p = σ (τ p), which corresponds to relComp h₂ h₁
    rcases hh₁ with ⟨hm₁, heh₁, hhe₁, h₁', hm₁', heh₁', hhe₁', h₁h₁', h₁'h₁⟩
    rcases hh₂ with ⟨hm₂, heh₂, hhe₂, h₂', hm₂', heh₂', hhe₂', h₂h₂', h₂'h₂⟩
    have hcomp_inH : InHClass A e (relComp h₂ h₁) := by
      refine ⟨hm₂.comp hm₁, ?_, ?_, relComp h₁' h₂', hm₁'.comp hm₂', ?_, ?_, ?_, ?_⟩
      · rw [← relComp_assoc, heh₂]
      · rw [relComp_assoc, hhe₁]
      · rw [← relComp_assoc, heh₁']
      · rw [relComp_assoc, hhe₂']
      · rw [relComp_assoc, ← relComp_assoc h₁ h₁' h₂', h₁h₁', heh₂', h₂h₂']
      · rw [relComp_assoc, ← relComp_assoc h₂' h₂ h₁, h₂'h₂, heh₁, h₁'h₁]
    refine ⟨relComp h₂ h₁, hcomp_inH, fun p q => ?_⟩
    constructor
    · rintro ⟨r, hpr, hrq⟩
      have h1 : relComp h₂ e p.1 r := (relEq_apply hhe₂).mpr hpr
      rcases h1 with ⟨u, hpu, hur⟩
      rcases IsIdempotent.exists_fix_factor he.2 hur with ⟨s, hs, hus, hsr⟩
      have hps : h₂ p.1 s := (relEq_apply hhe₂).mp ⟨u, hpu, hus⟩
      have hsq : h₁ s q.1 := (relEq_apply heh₁).mp ⟨r, hsr, hrq⟩
      have hs_eq : (⟨s, hs⟩ : fixSet e) = τ p := (hτ p ⟨s, hs⟩).mp hps
      have hq_eq : q = σ ⟨s, hs⟩ := (hσ ⟨s, hs⟩ q).mp hsq
      rw [hq_eq, hs_eq]
      rfl
    · rintro rfl
      exact ⟨(τ p).1, (hτ p (τ p)).mpr rfl, (hσ (τ p) (σ (τ p))).mpr rfl⟩
  · rintro σ ⟨h, hh, hσ⟩
    rcases hh with ⟨hm, heh, hhe, h', hm', heh', hhe', hhh', hh'h⟩
    have hh'_inH : InHClass A e h' :=
      ⟨hm', heh', hhe', h, hm, heh, hhe, hh'h, hhh'⟩
    refine ⟨h', hh'_inH, fun p q => ?_⟩
    rcases (hperm h' hh'_inH).exists with ⟨τ, hτ⟩
    have hτ_inv : τ = σ⁻¹ := by
      apply Equiv.ext
      intro x
      have h1 : h' x.1 (τ x).1 := (hτ x (τ x)).mpr rfl
      have h2 : h (τ x).1 (σ (τ x)).1 := (hσ (τ x) (σ (τ x))).mpr rfl
      have he1 : e x.1 (σ (τ x)).1 := (relEq_apply hh'h).mp ⟨(τ x).1, h1, h2⟩
      have hxeq : x = σ (τ x) := Subtype.ext (he.fix_eq_of_rel htrim x.2 (σ (τ x)).2 he1)
      exact (Equiv.eq_symm_apply σ).mpr hxeq.symm
    rw [← hτ_inv]
    exact hτ p q

/-! ### Flower automaton of a code `X` is trim and unambiguous -/

/-- The unique interior path along a single petal `x ∈ X` from index `k` to the end. -/
theorem flowerAutomaton_petal_suffix_path {α : Type*} {X : Set (List α)}
    (x : X) : ∀ (k : ℕ) (hk : k < x.1.length - 1),
    HasPath (flowerAutomaton X) (some ⟨x, ⟨k, hk⟩⟩) (x.1.drop (k + 1)) none := by
  intro k
  induction hn : (x.1.length - 1 - k) generalizing k with
  | zero =>
    intro hk
    omega
  | succ m ih =>
    intro hk
    have hk1 : k + 1 < x.1.length := by omega
    have hdrop : x.1.drop (k + 1) = x.1[k + 1] :: x.1.drop (k + 2) :=
      List.drop_eq_getElem_cons hk1
    rw [hdrop]
    by_cases hm : m = 0
    · have hk2 : k + 2 = x.1.length := by omega
      have hdrop2 : x.1.drop (k + 2) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop2]
      refine ⟨[none], none, [], rfl, ?_, ⟨rfl, rfl⟩⟩
      change flowerEdge X (some ⟨x, ⟨k, hk⟩⟩) x.1[k + 1] none
      exact ⟨hk2, List.getElem?_eq_getElem hk1⟩
    · have hk' : k + 1 < x.1.length - 1 := by omega
      rcases ih (k + 1) (by omega) hk' with ⟨ps, hps⟩
      refine ⟨some ⟨x, ⟨k + 1, hk'⟩⟩ :: ps, some ⟨x, ⟨k + 1, hk'⟩⟩, ps, rfl, ?_, hps⟩
      change flowerEdge X (some ⟨x, ⟨k, hk⟩⟩) x.1[k + 1] (some ⟨x, ⟨k + 1, hk'⟩⟩)
      exact ⟨rfl, rfl, List.getElem?_eq_getElem hk1⟩

/-- The unique interior path along a single petal `x ∈ X` from `none` to index `k`. -/
theorem flowerAutomaton_petal_prefix_path {α : Type*} {X : Set (List α)}
    (x : X) : ∀ (k : ℕ) (hk : k < x.1.length - 1),
    HasPath (flowerAutomaton X) none (x.1.take (k + 1)) (some ⟨x, ⟨k, hk⟩⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : 0 < x.1.length := by omega
    have htake : x.1.take 1 = [x.1[0]] := by
      simpa using List.take_succ_eq_append_getElem h0
    rw [htake]
    refine ⟨[some ⟨x, ⟨0, hk⟩⟩], some ⟨x, ⟨0, hk⟩⟩, [], rfl, ?_, ⟨rfl, rfl⟩⟩
    change flowerEdge X none x.1[0] (some ⟨x, ⟨0, hk⟩⟩)
    exact ⟨rfl, List.getElem?_eq_getElem h0⟩
  | succ k ih =>
    intro hk
    have hk' : k < x.1.length - 1 := by omega
    have hk1 : k + 1 < x.1.length := by omega
    have htake : x.1.take (k + 2) = x.1.take (k + 1) ++ [x.1[k + 1]] :=
      List.take_succ_eq_append_getElem hk1
    rw [htake]
    apply (ih hk').append
    refine ⟨[some ⟨x, ⟨k + 1, hk⟩⟩], some ⟨x, ⟨k + 1, hk⟩⟩, [], rfl, ?_, ⟨rfl, rfl⟩⟩
    change flowerEdge X (some ⟨x, ⟨k, hk'⟩⟩) x.1[k + 1] (some ⟨x, ⟨k + 1, hk⟩⟩)
    exact ⟨rfl, rfl, List.getElem?_eq_getElem hk1⟩

/-- Any path from an interior petal state `(x, k)` to `none` without hitting `none` earlier
reads `x.1.drop (k + 1)` along the unique interior sequence. -/
theorem flowerAutomaton_interior_to_root_unique {α : Type*} {X : Set (List α)}
    {x : X} : ∀ (m : ℕ) (k : Fin (x.1.length - 1)), x.1.length - 1 - k.1 = m →
    ∀ (w : List α) (ps : List (FlowerState X)),
    IsPath (flowerAutomaton X) (some ⟨x, k⟩) w none ps →
    none ∉ ps.dropLast →
    w = x.1.drop (k.1 + 1) ∧
    ∀ ps', IsPath (flowerAutomaton X) (some ⟨x, k⟩) w none ps' → none ∉ ps'.dropLast → ps = ps' := by
  intro m
  induction m with
  | zero =>
    intro k hk
    omega
  | succ m ih =>
    intro k hk w ps hpath hno
    cases w with
    | nil =>
      rcases hpath with ⟨heq, _⟩
      exact (Option.some_ne_none _ heq).elim
    | cons a w' =>
      rcases hpath with ⟨r, ps', rfl, hedge, hpath'⟩
      cases r with
      | none =>
        have hps'_nil : ps' = [] := by
          cases ps' with
          | nil => rfl
          | cons s t =>
            exfalso
            apply hno
            simp
        subst hps'_nil
        have hw'_nil : w' = [] := List.eq_nil_of_length_eq_zero hpath'.length.symm
        subst hw'_nil
        rcases hedge with ⟨hk2, ha⟩
        have hk1 : k.1 + 1 < x.1.length := by omega
        rw [List.getElem?_eq_getElem hk1] at ha
        injection ha with ha
        subst ha
        have hdrop : x.1.drop (k.1 + 1) = [x.1[k.1 + 1]] := by
          rw [List.drop_eq_getElem_cons hk1, List.drop_eq_nil_of_le (by omega)]
        refine ⟨hdrop.symm, ?_⟩
        intro ps₂ hpath₂ _
        rcases hpath₂ with ⟨r₂, ps₂', rfl, _, hpath₂'⟩
        rcases hpath₂' with ⟨rfl, rfl⟩
        rfl
      | some y =>
        rcases y with ⟨x', k'⟩
        rcases hedge with ⟨rfl, hk'eq, ha⟩
        have hk1 : k.1 + 1 < x.1.length := by omega
        rw [List.getElem?_eq_getElem hk1] at ha
        injection ha with ha
        subst ha
        have hno' : none ∉ ps'.dropLast := by
          intro hmem
          apply hno
          cases ps' with
          | nil => simp at hmem
          | cons s t =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil s t)]
            exact List.mem_cons_of_mem _ hmem
        have ⟨hw', huniq'⟩ := ih k' (by omega) w' ps' hpath' hno'
        have hdrop : x.1.drop (k.1 + 1) = x.1[k.1 + 1] :: x.1.drop (k'.1 + 1) := by
          rw [hk'eq]
          exact List.drop_eq_getElem_cons hk1
        refine ⟨by rw [hw', hdrop], ?_⟩
        intro ps₂ hpath₂ hno₂
        rcases hpath₂ with ⟨r₂, ps₂', rfl, hedge₂, hpath₂'⟩
        cases r₂ with
        | none =>
          have := hedge₂.1
          omega
        | some y₂ =>
          rcases y₂ with ⟨x₂, k₂⟩
          rcases hedge₂ with ⟨rfl, hk₂eq, _⟩
          have hk₂_eq : k₂ = k' := Fin.ext (by omega)
          subst hk₂_eq
          have hno₂' : none ∉ ps₂'.dropLast := by
            intro hmem
            apply hno₂
            cases ps₂' with
            | nil => simp at hmem
            | cons s t =>
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil s t)]
              exact List.mem_cons_of_mem _ hmem
          congr 1
          exact huniq' ps₂' hpath₂' hno₂'

/-- A single petal loop from `none` to `none` with no interior `none` spells a codeword `x ∈ X`. -/
theorem flowerAutomaton_firstReturn_iff {α : Type*} {X : Set (List α)}
    (_hcode : IsCode X) (w : List α) (ps : List (FlowerState X)) :
    IsFirstReturn (flowerAutomaton X) w ps → w ∈ X := by
  rintro ⟨hw_ne, hpath, hno⟩
  cases w with
  | nil => exact (hw_ne rfl).elim
  | cons a w' =>
    rcases hpath with ⟨r, ps', rfl, hedge, hpath'⟩
    cases r with
    | none =>
      have hps'_nil : ps' = [] := by
        cases ps' with
        | nil => rfl
        | cons s t =>
          exfalso
          apply hno
          simp [flowerAutomaton]
      subst hps'_nil
      have hw'_nil : w' = [] := List.eq_nil_of_length_eq_zero hpath'.length.symm
      subst hw'_nil
      rcases hedge with ⟨x, hx⟩
      rw [← hx]
      exact x.2
    | some y =>
      rcases y with ⟨x, k⟩
      rcases hedge with ⟨hk0, ha⟩
      have hno' : none ∉ ps'.dropLast := by
        intro hmem
        apply hno
        cases ps' with
        | nil => simp at hmem
        | cons s t =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil s t), flowerAutomaton]
          exact List.mem_cons_of_mem _ hmem
      have ⟨hw', _⟩ := flowerAutomaton_interior_to_root_unique
        (x.1.length - 1 - k.1) k rfl w' ps' hpath' hno'
      have h0 : 0 < x.1.length := by omega
      rw [List.getElem?_eq_getElem h0] at ha
      injection ha with ha
      subst ha
      have hwx : x.1[0] :: w' = x.1 := by
        rw [hw', hk0]
        exact (List.drop_eq_getElem_cons h0).symm
      rw [hwx]
      exact x.2

theorem flowerAutomaton_firstReturn_unique {α : Type*} {X : Set (List α)}
    (w : List α) (ps₁ ps₂ : List (FlowerState X))
    (h₁ : IsFirstReturn (flowerAutomaton X) w ps₁)
    (h₂ : IsFirstReturn (flowerAutomaton X) w ps₂) : ps₁ = ps₂ := by
  rcases h₁ with ⟨hw_ne, hp₁, hno₁⟩
  rcases h₂ with ⟨_, hp₂, hno₂⟩
  cases w with
  | nil => exact (hw_ne rfl).elim
  | cons a w' =>
    rcases hp₁ with ⟨r₁, ps₁', rfl, he₁, hp₁'⟩
    rcases hp₂ with ⟨r₂, ps₂', rfl, he₂, hp₂'⟩
    cases r₁ with
    | none =>
      have hnil₁ : ps₁' = [] := by
        cases ps₁' with
        | nil => rfl
        | cons _ _ => exact (hno₁ (by simp [flowerAutomaton])).elim
      subst hnil₁
      have hw'_nil : w' = [] := List.eq_nil_of_length_eq_zero hp₁'.length.symm
      subst hw'_nil
      cases r₂ with
      | none =>
        rcases hp₂' with ⟨_, rfl⟩
        rfl
      | some y₂ =>
        rcases hp₂' with ⟨heq, _⟩
        exact (Option.some_ne_none _ heq).elim
    | some y₁ =>
      rcases y₁ with ⟨x₁, k₁⟩
      rcases he₁ with ⟨hk₁0, ha₁⟩
      have hno₁' : none ∉ ps₁'.dropLast := by
        intro hmem; apply hno₁
        cases ps₁' with
        | nil => simp at hmem
        | cons _ _ =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), flowerAutomaton]
          exact List.mem_cons_of_mem _ hmem
      have ⟨hw'₁, huniq₁⟩ := flowerAutomaton_interior_to_root_unique
        (x₁.1.length - 1 - k₁.1) k₁ rfl w' ps₁' hp₁' hno₁'
      have hx₁ : a :: w' = x₁.1 := by
        have h0 : 0 < x₁.1.length := by omega
        rw [List.getElem?_eq_getElem h0] at ha₁
        injection ha₁ with ha₁
        rw [← ha₁, hw'₁, hk₁0]
        exact (List.drop_eq_getElem_cons h0).symm
      cases r₂ with
      | none =>
        have hnil₂ : ps₂' = [] := by
          cases ps₂' with
          | nil => rfl
          | cons _ _ => exact (hno₂ (by simp [flowerAutomaton])).elim
        subst hnil₂
        have hw'_nil : w' = [] := List.eq_nil_of_length_eq_zero hp₂'.length.symm
        subst hw'_nil
        have := congrArg List.length hx₁
        simp at this
        omega
      | some y₂ =>
        rcases y₂ with ⟨x₂, k₂⟩
        rcases he₂ with ⟨hk₂0, ha₂⟩
        have hno₂' : none ∉ ps₂'.dropLast := by
          intro hmem; apply hno₂
          cases ps₂' with
          | nil => simp at hmem
          | cons _ _ =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), flowerAutomaton]
            exact List.mem_cons_of_mem _ hmem
        have ⟨hw'₂, _⟩ := flowerAutomaton_interior_to_root_unique
          (x₂.1.length - 1 - k₂.1) k₂ rfl w' ps₂' hp₂' hno₂'
        have hx₂ : a :: w' = x₂.1 := by
          have h0 : 0 < x₂.1.length := by omega
          rw [List.getElem?_eq_getElem h0] at ha₂
          injection ha₂ with ha₂
          rw [← ha₂, hw'₂, hk₂0]
          exact (List.drop_eq_getElem_cons h0).symm
        have hx_eq : x₁ = x₂ := Subtype.ext (hx₁.symm.trans hx₂)
        subst hx_eq
        have hk_eq : k₁ = k₂ := Fin.ext (by omega)
        subst hk_eq
        congr 1
        exact huniq₁ ps₂' hp₂' hno₂'

/-- Decompose any root-to-root path in any automaton into first-return factors. -/
theorem IsPath.decomp_firstReturns {α Q : Type*} {A : LetterAutomaton α Q} :
    ∀ (n : ℕ) (w : List α) (ps : List Q), w.length = n →
    IsPath A A.root w A.root ps →
    ∃ fs : List (List α × List Q),
      (∀ p ∈ fs, IsFirstReturn A p.1 p.2) ∧
      (fs.map Prod.fst).flatten = w ∧
      (fs.map Prod.snd).flatten = ps := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w ps hlen hpath
    cases w with
    | nil =>
      rcases hpath with ⟨_, rfl⟩
      exact ⟨[], by simp, rfl, rfl⟩
    | cons a w' =>
      by_cases hmem : A.root ∈ ps.dropLast
      · have hw_ne : a :: w' ≠ [] := List.cons_ne_nil a w'
        have hps_ne : ps ≠ [] := by
          intro h0
          have := hpath.length
          rw [h0] at this
          exact hw_ne (List.eq_nil_of_length_eq_zero this.symm)
        have hsplit_w : (a :: w') = (a :: w').dropLast ++ [(a :: w').getLast hw_ne] :=
          (List.dropLast_append_getLast hw_ne).symm
        have hpath_s := hpath
        rw [hsplit_w] at hpath_s
        rcases hpath_s.split with ⟨r, ps₁, ps₂, hps_eq, h₁, h₂⟩
        have hps₁_eq : ps₁ = ps.dropLast := by
          have hlen₂ : ps₂.length = 1 := by simpa using h₂.length
          rw [hps_eq, List.dropLast_append_of_ne_nil (by intro h0; simp [h0] at hlen₂)]
          have : ps₂.dropLast = [] := by
            cases ps₂ with
            | nil => simp at hlen₂
            | cons x t =>
              cases t with
              | nil => rfl
              | cons y t' => simp at hlen₂
          simp [this]
        rw [← hps₁_eq] at hmem
        rcases h₁.split_at_mem hmem with ⟨u₁, u₂, qs₁, qs₂, hu, hqs, hu₁, h_u₁, h_u₂⟩
        let v₂ := u₂ ++ [(a :: w').getLast hw_ne]
        let rs₂ := qs₂ ++ ps₂
        have h_v₂ : IsPath A A.root v₂ A.root rs₂ := h_u₂.append h₂
        have hv_eq : u₁ ++ v₂ = a :: w' := by
          simp [v₂, ← List.append_assoc, ← hu, ← hsplit_w]
        have hrs_eq : qs₁ ++ rs₂ = ps := by
          simp [rs₂, ← List.append_assoc, ← hqs, ← hps_eq]
        have hu₁_lt : u₁.length < n := by
          have := congrArg List.length hv_eq
          rw [List.length_append, hlen] at this
          have hv₂_pos : 0 < v₂.length := by simp [v₂]
          omega
        have hv₂_lt : v₂.length < n := by
          have := congrArg List.length hv_eq
          rw [List.length_append, hlen] at this
          have hu₁_pos : 0 < u₁.length := List.length_pos_of_ne_nil hu₁
          omega
        rcases ih u₁.length hu₁_lt u₁ qs₁ rfl h_u₁ with ⟨fs₁, hfs₁, hf₁w, hf₁p⟩
        rcases ih v₂.length hv₂_lt v₂ rs₂ rfl h_v₂ with ⟨fs₂, hfs₂, hf₂w, hf₂p⟩
        refine ⟨fs₁ ++ fs₂, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact hfs₁ p h
          · exact hfs₂ p h
        · simp [hf₁w, hf₂w, hv_eq]
        · simp [hf₁p, hf₂p, hrs_eq]
      · exact ⟨[(a :: w', ps)], by simpa using ⟨List.cons_ne_nil a w', hpath, hmem⟩,
          by simp, by simp⟩

/-- The flower automaton of any code `X` is trim and unambiguous for `X*`. -/
theorem flowerAutomaton_isTrimUnambiguousFor {α : Type*} {X : Set (List α)}
    (hcode : IsCode X) :
    IsTrimUnambiguousFor (flowerAutomaton X) X := by
  refine ⟨?_, ?_, ?_⟩
  · -- Trim
    intro q
    cases q with
    | none => exact ⟨[], [], HasPath.nil _ _, HasPath.nil _ _⟩
    | some y =>
      rcases y with ⟨x, k⟩
      exact ⟨x.1.take (k.1 + 1), x.1.drop (k.1 + 1),
        flowerAutomaton_petal_prefix_path x k.1 k.2,
        flowerAutomaton_petal_suffix_path x k.1 k.2⟩
  · -- Recognizes X*
    intro w
    constructor
    · rintro ⟨ps, hpath⟩
      rcases hpath.decomp_firstReturns w.length w ps rfl with ⟨fs, hfs, hfw, _⟩
      exact ⟨fs.map Prod.fst, fun u hu => by
        rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
        exact flowerAutomaton_firstReturn_iff hcode p.1 p.2 (hfs p hp), hfw⟩
    · rintro ⟨l, hl, rfl⟩
      induction l with
      | nil => exact HasPath.nil _ _
      | cons x xs ih =>
        have hxX : x ∈ X := hl x (by simp)
        have hx_ne : x ≠ [] := hcode.1 x hxX
        have hstep : HasPath (flowerAutomaton X) none x none := by
          cases hlen : x.length with
          | zero => exact (hx_ne (List.eq_nil_of_length_eq_zero hlen)).elim
          | succ m =>
            cases m with
            | zero =>
              cases x with
              | nil => simp at hlen
              | cons a t =>
                cases t with
                | nil =>
                  refine ⟨[none], none, [], rfl, ?_, ⟨rfl, rfl⟩⟩
                  exact ⟨⟨[a], hxX⟩, rfl⟩
                | cons _ _ => simp at hlen
            | succ m' =>
              have h0 : 0 < x.length - 1 := by omega
              have hx_split : x = x.take 1 ++ x.drop 1 := (List.take_append_drop 1 x).symm
              rw [hx_split]
              exact (flowerAutomaton_petal_prefix_path ⟨x, hxX⟩ 0 h0).append
                (flowerAutomaton_petal_suffix_path ⟨x, hxX⟩ 0 h0)
        exact hstep.append (ih (fun u hu => hl u (by simp [hu])))
  · -- Unambiguous
    intro w ps₁ ps₂ hp₁ hp₂
    rcases hp₁.decomp_firstReturns w.length w ps₁ rfl with ⟨fs₁, hfs₁, hfw₁, hfp₁⟩
    rcases hp₂.decomp_firstReturns w.length w ps₂ rfl with ⟨fs₂, hfs₂, hfw₂, hfp₂⟩
    have hwords_eq : fs₁.map Prod.fst = fs₂.map Prod.fst :=
      hcode.2 _ _
        (fun u hu => by
          rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
          exact flowerAutomaton_firstReturn_iff hcode p.1 p.2 (hfs₁ p hp))
        (fun u hu => by
          rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
          exact flowerAutomaton_firstReturn_iff hcode p.1 p.2 (hfs₂ p hp))
        (hfw₁.trans hfw₂.symm)
    have hfs_eq : fs₁ = fs₂ := by
      have : ∀ (l₁ l₂ : List (List α × List (FlowerState X))),
          (∀ p ∈ l₁, IsFirstReturn (flowerAutomaton X) p.1 p.2) →
          (∀ p ∈ l₂, IsFirstReturn (flowerAutomaton X) p.1 p.2) →
          l₁.map Prod.fst = l₂.map Prod.fst → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ _ hmap
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp at hmap
        | cons a l₁ ih =>
          intro l₂ hl₁ hl₂ hmap
          cases l₂ with
          | nil => simp at hmap
          | cons b l₂ =>
            simp only [List.map_cons, List.cons.injEq] at hmap
            rcases a with ⟨w₁, q₁⟩
            rcases b with ⟨w₂, q₂⟩
            dsimp at hmap
            rcases hmap with ⟨rfl, hmap'⟩
            have hq : q₁ = q₂ :=
              flowerAutomaton_firstReturn_unique w₁ q₁ q₂
                (hl₁ (w₁, q₁) (by simp)) (hl₂ (w₁, q₂) (by simp))
            subst hq
            congr 1
            exact ih l₂ (fun p hp => hl₁ p (by simp [hp])) (fun p hp => hl₂ p (by simp [hp])) hmap'
      exact this fs₁ fs₂ hfs₁ hfs₂ hwords_eq
    rw [← hfp₁, ← hfp₂, hfs_eq]

end GroupsOfCodesQuestion5
