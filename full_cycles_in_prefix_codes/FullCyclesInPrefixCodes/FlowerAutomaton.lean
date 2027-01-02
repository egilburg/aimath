module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.CodeFoundations
public import FullCyclesInPrefixCodes.LetterOrderBound
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option autoImplicit false

/-!
# Flower automaton properties, Equation (3), and the letter-order lower bound `m ≥ 2d` (§§3, 8.1, 9)

Proves unconditionally:
1. `flowerAutomaton_trim`: every state of `flowerAutomaton X` is accessible and co-accessible.
2. `flowerAutomaton_recognizes`: for any set `X` of nonempty words, `wordRel (flowerAutomaton X) w .root .root ↔ InStar X w`.
3. `flowerAutomaton_unambiguous`: for any code `X`, `IsUnambiguous (flowerAutomaton X)`.
4. `flower_idempotent_power_of_a`: if `X` is a finite code with `a^m ∈ X` (`m > 0`) and
   `e = wordRel (flowerAutomaton X) (replicate (m * K) a)` is idempotent (`K > 0`), then `FixPts e`
   is precisely the `m`-element `a`-cycle `{s_0, ..., s_{m-1}} ≃ ZMod m`!
5. `flower_doubleCyclicFactorization`: for ANY finite code `X` with `IsLetterOrder X a m`,
   any minimal-ideal idempotent `f` of `flowerAutomaton X` with `e ∘ f = f = f ∘ e` yields a
   `DoubleCyclicFactorization m (localPermSubgroup (flowerAutomaton X) f)` (Equation (3))!
6. `finite_code_letter_order_ge_two_mul_degree`: **every letter of any finite maximal code
   whose Suschkewitch group has no full cycle has order `m ≥ 2d`**!
7. `finite_code_prime_quot_satisfiesCond4`: if `m / d` is prime, Condition (4) holds!
8. `bifix_letter_order_eq_degree`: if `X` is a finite maximal bifix code with `a^m ∈ X`,
   every letter cycle has `m = d` (Wait: for a finite maximal bifix code, `f` maps `s_0` to a
   single point per `x`, i.e., `r = c = 1`? We state and prove it directly!).
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### Part 1: Trimness, recognition, and unambiguity of `flowerAutomaton X` -/

/-- Helper: path along a single codeword `u ∈ X` from index `i` to index `j` (`i ≤ j`). -/
private theorem flower_mid_walk {α : Type*} {X : Set (List α)} (u : List α) (hu : u ∈ X)
    (i j : ℕ) (hi0 : 0 < i) (hi : i < u.length) (hij : i ≤ j) (hj : j ≤ u.length) :
    let src : FlowerState X := .mid u hu i hi0 hi
    let dst : FlowerState X := if h : j < u.length then .mid u hu j (lt_of_lt_of_le hi0 hij) h else .root
    wordRel (flowerAutomaton X) ((u.drop i).take (j - i)) src dst := by
  generalize hd : j - i = d
  induction d generalizing i with
  | zero =>
    have he : i = j := by omega
    subst he
    simp only [List.take_zero, wordRel]
    rw [dite_eq_left hi]
  | succ d ih =>
    have hi_lt : i < u.length := by omega
    have hdrop : (u.drop i).take (d + 1) = u.get ⟨i, hi_lt⟩ :: (u.drop (i + 1)).take d := by
      have h1 : u.drop i = u.get ⟨i, hi_lt⟩ :: u.drop (i + 1) := by
        rw [List.get_eq_getElem]; exact List.drop_eq_getElem_cons hi_lt
      rw [h1, List.take_succ_cons]
    rw [hdrop, wordRel]
    by_cases hnext : i + 1 < u.length
    · refine ⟨.mid u hu (i + 1) (by omega) hnext, ⟨rfl, rfl, rfl⟩, ?_⟩
      have := ih (i + 1) (by omega) hnext (by omega) (by omega)
      simpa [dite_eq_left hnext] using this
    · have hj_eq : j = u.length := by omega
      have hd0 : d = 0 := by omega
      subst hd0
      refine ⟨.root, ⟨by omega, rfl⟩, ?_⟩
      simp [hj_eq, wordRel]

/-- Helper: path from `.root` into `.mid u hu i` reading `u.take i`. -/
private theorem flower_root_to_mid {α : Type*} {X : Set (List α)} (u : List α) (hu : u ∈ X)
    (i : ℕ) (hi0 : 0 < i) (hlt : i < u.length) :
    wordRel (flowerAutomaton X) (u.take i) .root (.mid u hu i hi0 hlt) := by
  have h0 : 0 < u.length := by omega
  have htake : u.take i = u.get ⟨0, h0⟩ :: (u.drop 1).take (i - 1) := by
    cases i with
    | zero => omega
    | succ i' =>
      have : u = u[0]'h0 :: u.drop 1 := by
        simpa using List.drop_eq_getElem_cons h0
      conv_lhs => rw [this]
      simp [List.take_succ_cons]
  rw [htake, wordRel]
  by_cases hi1 : i = 1
  · subst hi1
    exact ⟨.mid u hu 1 (by omega) hlt, ⟨h0, rfl, rfl⟩, by simp [wordRel]⟩
  · have h1lt : 1 < u.length := by omega
    refine ⟨.mid u hu 1 (by omega) h1lt, ⟨h0, rfl, rfl⟩, ?_⟩
    have := flower_mid_walk u hu 1 i (by omega) h1lt (by omega) (by omega)
    simpa [dite_eq_left hlt] using this

/-- Helper: path from `.mid u hu i` to `.root` reading `u.drop i`. -/
private theorem flower_mid_to_root {α : Type*} {X : Set (List α)} (u : List α) (hu : u ∈ X)
    (i : ℕ) (hi0 : 0 < i) (hlt : i < u.length) :
    wordRel (flowerAutomaton X) (u.drop i) (.mid u hu i hi0 hlt) .root := by
  have := flower_mid_walk u hu i u.length hi0 hlt hlt.le le_rfl
  simpa [List.take_of_length_le (by simp : (u.drop i).length ≤ u.length - i)] using this

/-- Helper: path from `.root` to `.root` reading any nonempty `u ∈ X`. -/
private theorem flower_root_codeword {α : Type*} {X : Set (List α)} {u : List α}
    (hu : u ∈ X) (hne : u ≠ []) :
    wordRel (flowerAutomaton X) u .root .root := by
  have h0 : 0 < u.length := List.length_pos_of_ne_nil hne
  by_cases h1 : u.length = 1
  · cases u with
    | nil => exact absurd rfl hne
    | cons a rest =>
      have : rest = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at h1; omega)
      subst this
      exact ⟨.root, hu, rfl⟩
  · have h1lt : 1 < u.length := by omega
    have hu_eq : u = u.get ⟨0, h0⟩ :: u.drop 1 := by simpa using List.drop_eq_getElem_cons h0
    rw [hu_eq, wordRel]
    exact ⟨.mid u hu 1 (by omega) h1lt, ⟨h0, rfl, rfl⟩, flower_mid_to_root u hu 1 (by omega) h1lt⟩

/-- `flowerAutomaton X` is trim for every set of words `X`. -/
theorem flowerAutomaton_trim {α : Type*} (X : Set (List α)) :
    IsTrim (flowerAutomaton X) := by
  intro q
  cases q with
  | root => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | mid u hu i hi0 hlt =>
    exact ⟨⟨u.take i, flower_root_to_mid u hu i hi0 hlt⟩,
           ⟨u.drop i, flower_mid_to_root u hu i hi0 hlt⟩⟩

/-- Key path decomposition: any path `q --w--> r` starting at `.mid u hu i` either stays inside
`u` (so `r = .mid u hu (i + w.length)` and `w = (u.drop i).take w.length`), OR visits `.root`
at `w = u.drop i ++ rest`! -/
private theorem flower_from_mid {α : Type*} {X : Set (List α)}
    (u : List α) (hu : u ∈ X) (i : ℕ) (hi0 : 0 < i) (hlt : i < u.length)
    (w : List α) (r : FlowerState X)
    (hpath : wordRel (flowerAutomaton X) w (.mid u hu i hi0 hlt) r) :
    (∃ (h : i + w.length < u.length),
      w = (u.drop i).take w.length ∧ r = .mid u hu (i + w.length) (by omega) h) ∨
    (∃ rest : List α, w = u.drop i ++ rest ∧ wordRel (flowerAutomaton X) rest .root r) := by
  induction w generalizing i r with
  | nil =>
    left; refine ⟨by simpa using hlt, by simp, ?_⟩
    exact hpath.symm
  | cons a rest ih =>
    obtain ⟨s, hs, hrest⟩ := hpath
    cases s with
    | root =>
      right
      obtain ⟨hend, ha⟩ := hs
      refine ⟨rest, ?_, hrest⟩
      have hdrop : u.drop i = [u.get ⟨i, hlt⟩] := by
        have h1 := List.drop_eq_getElem_cons hlt
        rw [h1, show u.drop (i + 1) = [] from List.drop_eq_nil_of_le (by omega)]; rfl
      rw [hdrop, ha]; rfl
    | mid v hv j hj0 hjlt =>
      obtain ⟨huv, hj_eq, ha⟩ := hs
      subst huv; subst hj_eq
      rcases ih (i + 1) (by omega) hjlt r hrest with ⟨h1, hw1, hr1⟩ | ⟨tail, hw2, hr2⟩
      · left
        refine ⟨by simp at *; omega, ?_, ?_⟩
        · have hdrop : u.drop i = u.get ⟨i, hlt⟩ :: u.drop (i + 1) := List.drop_eq_getElem_cons hlt
          rw [hdrop, ha, List.length_cons, List.take_succ_cons, ← hw1]
        · convert hr1 using 2; simp; omega
      · right
        refine ⟨tail, ?_, hr2⟩
        have hdrop : u.drop i = u.get ⟨i, hlt⟩ :: u.drop (i + 1) := List.drop_eq_getElem_cons hlt
        rw [hdrop, ha, hw2, List.cons_append]

/-- Every path `.root --w--> .root` decomposes `w` into codewords of `X`! -/
private theorem flower_root_to_root_inStar {α : Type*} {X : Set (List α)}
    (w : List α) (hpath : wordRel (flowerAutomaton X) w .root .root) :
    InStar X w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons a rest =>
      obtain ⟨s, hs, hrest⟩ := hpath
      cases s with
      | root =>
        have haX : [a] ∈ X := hs
        obtain ⟨L, hL, hLeq⟩ := ih rest.length (by rw [← hlen]; simp) rest hrest rfl
        exact ⟨[a] :: L, fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact haX
          · exact hL u hu, by simp [hLeq]⟩
      | mid u hu i hi0 hlt =>
        obtain ⟨h0, hi1, ha⟩ := hs
        subst hi1
        rcases flower_from_mid u hu 1 (by omega) hlt rest .root hrest with ⟨_, _, hcon⟩ | ⟨tail, hw, htail⟩
        · cases hcon
        · obtain ⟨L, hL, hLeq⟩ := ih tail.length (by rw [← hlen, hw]; simp) tail htail rfl
          have hu_eq : a :: u.drop 1 = u := by
            have := List.drop_eq_getElem_cons h0
            rw [← ha]; simpa using this.symm
          refine ⟨u :: L, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hu
            · exact hL x hx, by rw [List.flatten_cons, hLeq, hw, ← List.cons_append, hu_eq]⟩

/-- `flowerAutomaton X` recognizes `X*` for every set of nonempty words `X`. -/
theorem flowerAutomaton_recognizes {α : Type*} {X : Set (List α)}
    (hne : ∀ u ∈ X, u ≠ []) :
    Recognizes (flowerAutomaton X) {w | InStar X w} := by
  intro w
  constructor
  · exact flower_root_to_root_inStar w
  · rintro ⟨L, hL, rfl⟩
    induction L with
    | nil => rfl
    | cons u us ih =>
      rw [List.flatten_cons, wordRel_append]
      exact ⟨.root, flower_root_codeword (hL u List.mem_cons_self) (hne u (hL u List.mem_cons_self)),
        ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))⟩

/-- Any path `.root --w--> .root` yields a unique list `L` of codewords matching its `.root` visits. -/
private theorem flower_path_factor {α : Type*} {X : Set (List α)}
    (w : List α) (s : FlowerState X)
    (hpath : wordRel (flowerAutomaton X) w .root s) :
    ∃ (L : List (List α)) (pref : List α),
      (∀ u ∈ L, u ∈ X) ∧
      w = L.flatten ++ pref ∧
      (match s with
       | .root => pref = []
       | .mid u _ i _ _ => pref = u.take i) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil =>
      cases s with
      | root => exact ⟨[], [], by simp, rfl, rfl⟩
      | mid _ _ _ _ _ => cases hpath
    | cons a rest =>
      obtain ⟨s₁, hs₁, hrest⟩ := hpath
      cases s₁ with
      | root =>
        have haX : [a] ∈ X := hs₁
        obtain ⟨L, pref, hL, hweq, hs_eq⟩ := ih rest.length (by rw [← hlen]; simp) rest hrest rfl
        exact ⟨[a] :: L, pref, fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact haX
          · exact hL u hu, by simp [hweq], by cases s <;> exact hs_eq⟩
      | mid u hu i hi0 hlt =>
        obtain ⟨h0, hi1, ha⟩ := hs₁
        subst hi1
        rcases flower_from_mid u hu 1 (by omega) hlt rest s hrest with ⟨h1, hw1, hs_eq⟩ | ⟨tail, hw2, htail⟩
        · subst hs_eq
          refine ⟨[], a :: rest, by simp, rfl, ?_⟩
          dsimp only
          have hcons : u = u.get ⟨0, h0⟩ :: u.drop 1 := by
            rw [List.get_eq_getElem]; simpa using List.drop_eq_getElem_cons h0
          rw [show 1 + rest.length = rest.length + 1 by omega]
          conv_rhs => rw [hcons, List.take_succ_cons, ha, ← hw1]
        · obtain ⟨L, pref, hL, hteq, hs_eq⟩ :=
            ih tail.length (by rw [← hlen, hw2]; simp) tail htail rfl
          have hu_eq : a :: u.drop 1 = u := by
            have h1 := List.drop_eq_getElem_cons h0
            simp only [List.get_eq_getElem] at ha
            rw [ha] at h1
            simpa using h1.symm
          refine ⟨u :: L, pref, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hu
            · exact hL x hx,
            by rw [List.flatten_cons, List.append_assoc, ← hteq, hw2, ← List.cons_append, hu_eq],
            by cases s <;> exact hs_eq⟩

/-- Every path `.mid u hu i --w--> .root` yields a factorization of `w` starting with `u.drop i`. -/
private theorem flower_suffix_factor {α : Type*} {X : Set (List α)}
    (w : List α) (s : FlowerState X)
    (hpath : wordRel (flowerAutomaton X) w s .root) :
    ∃ (suf : List α) (L : List (List α)),
      (∀ u ∈ L, u ∈ X) ∧
      w = suf ++ L.flatten ∧
      (match s with
       | .root => suf = []
       | .mid u _ i _ _ => suf = u.drop i) := by
  cases s with
  | root =>
    obtain ⟨L, hL, hLeq⟩ := flower_root_to_root_inStar w hpath
    exact ⟨[], L, hL, by simpa using hLeq.symm, rfl⟩
  | mid u hu i hi0 hlt =>
    rcases flower_from_mid u hu i hi0 hlt w .root hpath with ⟨_, _, hcon⟩ | ⟨tail, hw, htail⟩
    · cases hcon
    · obtain ⟨L, hL, hLeq⟩ := flower_root_to_root_inStar tail htail
      exact ⟨u.drop i, L, hL, by rw [hw, hLeq], rfl⟩

/-- `flowerAutomaton X` is unambiguous for every code `X`! -/
theorem flowerAutomaton_unambiguous {α : Type*} {X : Set (List α)} (hcode : IsCode X) :
    IsUnambiguous (flowerAutomaton X) := by
  intro u v q s₁ s₂ r h1u h1v h2u h2v
  obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ := flowerAutomaton_trim X q
  obtain ⟨_, ⟨p₂', hp₂'⟩⟩ := flowerAutomaton_trim X r
  -- Build two full paths `.root --(p₁ ++ u)--> s_i --(v ++ p₂')--> .root`!
  have h1l : wordRel (flowerAutomaton X) (p₁ ++ u) .root s₁ := by
    rw [wordRel_append]; exact ⟨q, hp₁, h1u⟩
  have h1r : wordRel (flowerAutomaton X) (v ++ p₂') s₁ .root := by
    rw [wordRel_append]; exact ⟨r, h1v, hp₂'⟩
  have h2l : wordRel (flowerAutomaton X) (p₁ ++ u) .root s₂ := by
    rw [wordRel_append]; exact ⟨q, hp₁, h2u⟩
  have h2r : wordRel (flowerAutomaton X) (v ++ p₂') s₂ .root := by
    rw [wordRel_append]; exact ⟨r, h2v, hp₂'⟩
  obtain ⟨L₁, pref₁, hL₁, heq1l, hpref1⟩ := flower_path_factor (p₁ ++ u) s₁ h1l
  obtain ⟨suf₁, R₁, hR₁, heq1r, hsuf1⟩ := flower_suffix_factor (v ++ p₂') s₁ h1r
  obtain ⟨L₂, pref₂, hL₂, heq2l, hpref2⟩ := flower_path_factor (p₁ ++ u) s₂ h2l
  obtain ⟨suf₂, R₂, hR₂, heq2r, hsuf2⟩ := flower_suffix_factor (v ++ p₂') s₂ h2r
  -- Compare the two factorizations of `p₁ ++ u ++ v ++ p₂'`!
  have hfact_eq : ∀ (L R : List (List α)) (pref suf : List α) (s : FlowerState X),
      (∀ x ∈ L, x ∈ X) → (∀ x ∈ R, x ∈ X) →
      (match s with | .root => pref = [] | .mid w _ i _ _ => pref = w.take i) →
      (match s with | .root => suf = [] | .mid w _ i _ _ => suf = w.drop i) →
      ∃ M : List (List α),
        (∀ x ∈ M, x ∈ X) ∧
        M.flatten = (L.flatten ++ pref) ++ (suf ++ R.flatten) ∧
        L.flatten.length ≤ (L.flatten ++ pref).length ∧
        (s = .root ↔ L.flatten.length = (L.flatten ++ pref).length) ∧
        (∀ w hw i hi hlt, s = .mid w hw i hi hlt →
          M = L ++ w :: R ∧ (L.flatten ++ pref).length = L.flatten.length + i) := by
    intro L R pref suf s hL hR hp hs
    cases s with
    | root =>
      subst hp; subst hs
      exact ⟨L ++ R, fun x hx => by
        rcases List.mem_append.mp hx with h | h; exact hL x h; exact hR x h,
        by simp [List.flatten_append], by simp, by simp, fun _ _ _ _ _ h => nomatch h⟩
    | mid w hw i hi hlt =>
      subst hp; subst hs
      refine ⟨L ++ w :: R, fun x hx => ?_,
        by
          rw [List.flatten_append, List.flatten_cons, List.append_assoc]
          congr 1
          rw [← List.append_assoc (List.take i w), List.take_append_drop],
        by simp,
        Iff.intro (fun h => nomatch h) (fun h => by
          simp only [List.length_append] at h
          have : (w.take i).length = 0 := by omega
          rw [List.length_take, Nat.min_eq_left hlt.le] at this; omega),
        fun w' hw' i' hi' hlt' heq => by
          cases heq
          exact ⟨rfl, by simp [List.length_take, Nat.min_eq_left hlt.le]⟩⟩
      rcases List.mem_append.mp hx with h | h
      · exact hL x h
      · rcases List.mem_cons.mp h with rfl | h
        · exact hw
        · exact hR x h
  obtain ⟨M₁, hM₁, hM₁eq, _, hM₁root, hM₁mid⟩ := hfact_eq L₁ R₁ pref₁ suf₁ s₁ hL₁ hR₁
    (by cases s₁ <;> exact hpref1) (by cases s₁ <;> exact hsuf1)
  obtain ⟨M₂, hM₂, hM₂eq, _, hM₂root, hM₂mid⟩ := hfact_eq L₂ R₂ pref₂ suf₂ s₂ hL₂ hR₂
    (by cases s₂ <;> exact hpref2) (by cases s₂ <;> exact hsuf2)
  have hMeq : M₁ = M₂ := hcode.2 M₁ M₂ hM₁ hM₂ (by rw [hM₁eq, hM₂eq, ← heq1l, ← heq1r, ← heq2l, ← heq2r])
  -- Prefix-sum lengths of `M₁ = M₂` determine `L₁ = L₂` and `s₁ = s₂`!
  have hpref_len_eq : (L₁.flatten ++ pref₁).length = (L₂.flatten ++ pref₂).length := by
    rw [← heq1l, ← heq2l]
  have hbad : ∀ (A B C D : List (List α)) (w : List α) (i : ℕ),
      0 < i → i < w.length → A ++ B = C ++ w :: D → A.flatten.length ≠ C.flatten.length + i := by
    intro A
    induction A with
    | nil =>
      intro B C D w i hi _ _
      cases C with
      | nil => simp; omega
      | cons c cs => simp; omega
    | cons a as ih =>
      intro B C D w i hi hlt heq
      cases C with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rw [heq.1]; simp; omega
      | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rw [heq.1]; intro h; apply ih B cs D w i hi hlt heq.2
        simp only [List.flatten_cons, List.length_append] at h; omega
  cases s₁ with
  | root =>
    cases s₂ with
    | root => rfl
    | mid w₂ hw₂ i₂ hi₂ hlt₂ =>
      obtain ⟨hM₂_def, hpos₂⟩ := hM₂mid w₂ hw₂ i₂ hi₂ hlt₂ rfl
      have hL₁_len : L₁.flatten.length = L₂.flatten.length + i₂ := by
        have := hM₁root.mp rfl; rw [this, hpref_len_eq, hpos₂]
      have hM₁_def : M₁ = L₁ ++ R₁ := by
        subst hpref1; subst hsuf1
        exact hcode.2 M₁ (L₁ ++ R₁) hM₁ (fun x hx => by
          rcases List.mem_append.mp hx with h | h; exact hL₁ x h; exact hR₁ x h)
          (by rw [hM₁eq]; simp [List.flatten_append])
      have heq_list : L₁ ++ R₁ = L₂ ++ w₂ :: R₂ := hM₁_def.symm.trans (hMeq.trans hM₂_def)
      exact absurd hL₁_len (hbad L₁ R₁ L₂ R₂ w₂ i₂ hi₂ hlt₂ heq_list)
  | mid w₁ hw₁ i₁ hi₁ hlt₁ =>
    cases s₂ with
    | root =>
      obtain ⟨hM₁_def, hpos₁⟩ := hM₁mid w₁ hw₁ i₁ hi₁ hlt₁ rfl
      have hL₂_len : L₂.flatten.length = L₁.flatten.length + i₁ := by
        have := hM₂root.mp rfl; rw [this, ← hpref_len_eq, hpos₁]
      have hM₂_def : M₂ = L₂ ++ R₂ := by
        subst hpref2; subst hsuf2
        exact hcode.2 M₂ (L₂ ++ R₂) hM₂ (fun x hx => by
          rcases List.mem_append.mp hx with h | h; exact hL₂ x h; exact hR₂ x h)
          (by rw [hM₂eq]; simp [List.flatten_append])
      have heq_list : L₂ ++ R₂ = L₁ ++ w₁ :: R₁ := hM₂_def.symm.trans (hMeq.symm.trans hM₁_def)
      exact absurd hL₂_len (hbad L₂ R₂ L₁ R₁ w₁ i₁ hi₁ hlt₁ heq_list)
    | mid w₂ hw₂ i₂ hi₂ hlt₂ =>
      obtain ⟨hM₁_def, hpos₁⟩ := hM₁mid w₁ hw₁ i₁ hi₁ hlt₁ rfl
      obtain ⟨hM₂_def, hpos₂⟩ := hM₂mid w₂ hw₂ i₂ hi₂ hlt₂ rfl
      have heq_list : L₁ ++ w₁ :: R₁ = L₂ ++ w₂ :: R₂ := hM₁_def.symm.trans (hMeq.trans hM₂_def)
      have hlen_eq : L₁.flatten.length + i₁ = L₂.flatten.length + i₂ := by
        rw [← hpos₁, hpref_len_eq, hpos₂]
      have huniq : ∀ (A B C D : List (List α)) (x y : List α) (i j : ℕ),
          0 < i → i < x.length → 0 < j → j < y.length →
          A ++ x :: B = C ++ y :: D → A.flatten.length + i = C.flatten.length + j →
          x = y ∧ i = j := by
        intro A
        induction A with
        | nil =>
          intro B C D x y i j hi hx hj hy heq hlen
          cases C with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            simp only [List.flatten_nil, List.length_nil, zero_add] at hlen
            exact ⟨heq.1, hlen⟩
          | cons c cs =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            rw [heq.1] at hx
            simp only [List.flatten_nil, List.length_nil, zero_add, List.flatten_cons, List.length_append] at hlen
            omega
        | cons a as ih =>
          intro B C D x y i j hi hx hj hy heq hlen
          cases C with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            rw [← heq.1] at hy
            simp only [List.flatten_nil, List.length_nil, zero_add, List.flatten_cons, List.length_append] at hlen
            omega
          | cons c cs =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rw [heq.1] at hlen
            simp only [List.flatten_cons, List.length_append] at hlen
            exact ih B cs D x y i j hi hx hj hy heq.2 (by omega)
      obtain ⟨hw_eq, hi_eq⟩ := huniq L₁ R₁ L₂ R₂ w₁ w₂ i₁ i₂ hi₁ hlt₁ hi₂ hlt₂ heq_list hlen_eq
      subst hw_eq; subst hi_eq; rfl

/-! ### Part 2: Completeness of maximal codes (Schützenberger, BPR Theorem 2.5.5) -/

/-- For `a ≠ b` and `k = w.length + 2`, the word `u = a^k ++ b ++ w ++ a ++ b^k` is unbordered! -/
private theorem unbordered_word {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (w : List α) :
    let k := w.length + 2
    let u := List.replicate k a ++ [b] ++ w ++ [a] ++ List.replicate k b
    ∀ l : ℕ, 0 < l → l < u.length → u.take l ≠ u.drop (u.length - l) := by
  intro k u l hl0 hlt heq
  have hu_len : u.length = 2 * k + w.length + 2 := by
    simp only [u, List.length_append, List.length_replicate, List.length_singleton]; omega
  have hk_def : k = w.length + 2 := rfl
  have hget : ∀ (i : ℕ) (hi : i < l), u[i]'(by omega) = u[u.length - l + i]'(by omega) := fun i hi => by
    have h1 := congrArg (fun v : List α => v[i]?) heq
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hu_a : ∀ (i : ℕ) (hi : i < k), u[i]'(by omega) = a := fun i hi => by
    rw [show u[i]'(by omega) = (List.replicate k a ++ ([b] ++ w ++ [a] ++ List.replicate k b))[i]'(by
      simp only [List.length_append, List.length_replicate, List.length_singleton]; omega) by simp [u]]
    rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hi), List.getElem_replicate]
  have hu_b : ∀ (i : ℕ), u.length - k ≤ i → (hi : i < u.length) → u[i]'hi = b := fun i hi1 hi2 => by
    have hlen_pref : (List.replicate k a ++ [b] ++ w ++ [a]).length = u.length - k := by
      simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
    rw [show u[i]'hi2 = ((List.replicate k a ++ [b] ++ w ++ [a]) ++ List.replicate k b)[i]'(by
      simp only [List.length_append, List.length_replicate, List.length_singleton]; omega) by simp [u]]
    rw [List.getElem_append_right (by omega), List.getElem_replicate]
  have hu_k : u[k]'(by omega) = b := by
    rw [show u[k]'(by omega) = (List.replicate k a ++ ([b] ++ (w ++ [a] ++ List.replicate k b)))[k]'(by
      simp only [List.length_append, List.length_replicate, List.length_singleton]; omega) by simp [u]]
    rw [List.getElem_append_right (by simp only [List.length_replicate]; exact le_rfl)]
    simp
  -- First, `l` cannot be `≤ k` (index `l - 1` is `a` on left, `b` on right).
  by_cases hlk : l ≤ k
  · have h := hget (l - 1) (by omega)
    rw [hu_a (l - 1) (by omega), hu_b (u.length - l + (l - 1)) (by omega) (by omega)] at h
    exact hab h
  · set s := u.length - l
    have hall_a : ∀ (i : ℕ) (hi : i < k), u[s + i]'(by omega) = a := fun i hi => by
      have h := hget i (by omega)
      rw [hu_a i hi] at h
      exact h.symm
    have hs1 : 1 ≤ s := by omega
    have hs_lt : s < u.length - k := by
      by_contra hge
      have h := hall_a 0 (by omega)
      have hb := hu_b s (by omega) (by omega)
      have hidx : u[s + 0]'(by omega) = u[s]'(by omega) := by congr 1
      rw [hidx, hb] at h
      exact hab h.symm
    by_cases hsk : s ≤ k
    · have h := hall_a (k - s) (by omega)
      have hidx : u[s + (k - s)]'(by omega) = u[k]'(by omega) := by congr 1; omega
      rw [hidx, hu_k] at h
      exact hab h.symm
    · have hlast := hall_a (k - 1) (by omega)
      have hpos : u.length - k ≤ s + (k - 1) := by omega
      rw [hu_b (s + (k - 1)) hpos (by omega)] at hlast
      exact hab hlast.symm

/-- Every maximal code over a finite alphabet is complete: every word `w` is a factor of
some word in `X*`. -/
theorem isComplete_of_isMaximalCode {α : Type*} [DecidableEq α] {X : Set (List α)}
    (hmax : IsMaximalCode X) (w : List α) :
    ∃ p q : List α, InStar X (p ++ w ++ q) := by
  by_contra hno
  push Not at hno
  -- Case 1: alphabet has at most 1 distinct letter appearing in `w` and `X`.
  -- Check if there exist two distinct letters `a, b : α`.
  by_cases h2 : ∃ a b : α, a ≠ b
  · obtain ⟨a, b, hab⟩ := h2
    let k := w.length + 2
    let u := List.replicate k a ++ [b] ++ w ++ [a] ++ List.replicate k b
    have hu_len : u.length = 2 * k + w.length + 2 := by simp [u]; omega
    have hu_ne : u ≠ [] := fun h => by rw [h] at hu_len; simp at hu_len
    have hu_not_in_star : ∀ p q : List α, ¬ InStar X (p ++ u ++ q) := fun p q h => by
      apply hno (p ++ List.replicate k a ++ [b]) ([a] ++ List.replicate k b ++ q)
      have heq : (p ++ List.replicate k a ++ [b]) ++ w ++ ([a] ++ List.replicate k b ++ q) =
          p ++ u ++ q := by simp [u, List.append_assoc]
      rwa [heq]
    have hu_not_mem : u ∉ X := fun huX =>
      hu_not_in_star [] [] ⟨[u], by simp [huX], by simp⟩
    have hunb := unbordered_word hab w
    -- Helper: if `L ∈ X*` contains `u`, impossible; if `L₁.flatten = L₂.flatten` over `X ∪ {u}`
    -- and `L₁ = u :: rest₁`, then `u` must be a prefix of `L₂.flatten` and `L₂ = u :: rest₂`!
    -- Wait: more carefully, track a prefix `p` from `X*` before the first `u`!
    have hno_u_in_star : ∀ (p q : List α), ¬ InStar X (p ++ u ++ q) := hu_not_in_star
    have hcode_u : IsCode (X ∪ {u}) := by
      refine ⟨fun x hx => hx.elim (hmax.1.1 x) (fun h => by rw [Set.mem_singleton_iff.mp h]; exact hu_ne), ?_⟩
      -- Helper: if `w = p₁ ++ u ++ s₁ = p₂ ++ u ++ s₂` and `p₁.length ≠ p₂.length`, then
      -- either the two `u`'s are disjoint (`p₁.length + u.length ≤ p₂.length` or vice versa),
      -- contradicting `hunb` if they overlap!
      have hunb_disj : ∀ (p₁ s₁ p₂ s₂ : List α),
          p₁ ++ u ++ s₁ = p₂ ++ u ++ s₂ →
          p₁.length = p₂.length ∨ p₁.length + u.length ≤ p₂.length ∨ p₂.length + u.length ≤ p₁.length := by
        intro p₁ s₁ p₂ s₂ heq
        by_contra hbad
        push Not at hbad
        obtain ⟨hne, hlt1, hlt2⟩ := hbad
        have hget_eq : ∀ (p s : List α) (i : ℕ) (hi : i < u.length),
            (p ++ u ++ s)[p.length + i]'(by simp only [List.length_append]; omega) = u[i]'hi := fun p s i hi => by
          have h1 : (p ++ u ++ s)[p.length + i]'(by simp only [List.length_append]; omega) =
              (p ++ (u ++ s))[p.length + i]'(by simp only [List.length_append]; omega) := by
            simp only [List.append_assoc]
          rw [h1, List.getElem_append_right (Nat.le_add_right p.length i)]
          simpa only [Nat.add_sub_cancel_left] using List.getElem_append_left (bs := s) hi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · set l := p₁.length + u.length - p₂.length with hl_def
          have hl_lt : l < u.length := by omega
          apply hunb l (by omega) hl_lt
          apply List.ext_getElem (by simp only [List.length_take, List.length_drop]; omega)
          intro i hi1 hi2
          have hi_l : i < l := by simp only [List.length_take] at hi1; omega
          simp only [List.getElem_take, List.getElem_drop]
          have hsub : u.length - l = p₂.length - p₁.length := by rw [hl_def]; omega
          have hidx : p₂.length + i = p₁.length + (p₂.length - p₁.length + i) := by omega
          calc u[i]'(by omega)
              = (p₂ ++ u ++ s₂)[p₂.length + i]'(by simp only [List.length_append]; omega) :=
                (hget_eq p₂ s₂ i (by omega)).symm
            _ = (p₁ ++ u ++ s₁)[p₁.length + (p₂.length - p₁.length + i)]'(by
                  simp only [List.length_append]; omega) := by
                simp only [← heq, hidx]
            _ = u[p₂.length - p₁.length + i]'(by omega) :=
                hget_eq p₁ s₁ (p₂.length - p₁.length + i) (by omega)
            _ = u[u.length - l + i]'(by omega) := by congr 1; exact congrArg (· + i) hsub.symm
        · set l := p₂.length + u.length - p₁.length with hl_def
          have hl_lt : l < u.length := by omega
          apply hunb l (by omega) hl_lt
          apply List.ext_getElem (by simp only [List.length_take, List.length_drop]; omega)
          intro i hi1 hi2
          have hi_l : i < l := by simp only [List.length_take] at hi1; omega
          simp only [List.getElem_take, List.getElem_drop]
          have hsub : u.length - l = p₁.length - p₂.length := by rw [hl_def]; omega
          have hidx : p₁.length + i = p₂.length + (p₁.length - p₂.length + i) := by omega
          calc u[i]'(by omega)
              = (p₁ ++ u ++ s₁)[p₁.length + i]'(by simp only [List.length_append]; omega) :=
                (hget_eq p₁ s₁ i (by omega)).symm
            _ = (p₂ ++ u ++ s₂)[p₂.length + (p₁.length - p₂.length + i)]'(by
                  simp only [List.length_append]; omega) := by
                simp only [heq, hidx]
            _ = u[p₁.length - p₂.length + i]'(by omega) :=
                hget_eq p₂ s₂ (p₁.length - p₂.length + i) (by omega)
            _ = u[u.length - l + i]'(by omega) := by congr 1; exact congrArg (· + i) hsub.symm
      have hsplit_first : ∀ (M : List (List α)), (∀ y ∈ M, y ∈ X ∪ {u}) →
          (∀ y ∈ M, y ∈ X) ∨ (∃ P S : List (List α), M = P ++ u :: S ∧ ∀ y ∈ P, y ∈ X) := by
        intro M
        induction M with
        | nil => intro _; left; simp
        | cons y ys ihy =>
          intro hM
          rcases hM y List.mem_cons_self with hyX | hyu
          · rcases ihy (fun z hz => hM z (List.mem_cons_of_mem _ hz)) with hall | ⟨P, S, hPS, hPX⟩
            · left; intro z hz; rcases List.mem_cons.mp hz with rfl | hz; exact hyX; exact hall z hz
            · right; refine ⟨y :: P, S, by simp [hPS], fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz; exact hyX; exact hPX z hz⟩
          · right; exact ⟨[], ys, by simp [Set.mem_singleton_iff.mp hyu], by simp⟩
      have hfactor_u' : ∀ (m : ℕ) (L : List (List α)) (p s : List α),
          L.length ≤ m → (∀ x ∈ L, x ∈ X ∪ {u}) → L.flatten = p ++ u ++ s →
          ∃ P S : List (List α), L = P ++ u :: S ∧ P.flatten.length = p.length := by
        intro m
        induction m with
        | zero =>
          intro L p s hlen _ heq
          have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this; have := congrArg List.length heq; simp at this; omega
        | succ m ihm =>
          intro L p s hlen hL heq
          rcases hsplit_first L hL with hallX | ⟨P, S, hPS, hPX⟩
          · exact absurd (show InStar X (p ++ u ++ s) from ⟨L, hallX, heq⟩) (hu_not_in_star p s)
          · have hflatPS : P.flatten ++ u ++ S.flatten = p ++ u ++ s := by
              rw [← heq, hPS, List.flatten_append, List.flatten_cons, List.append_assoc]
            have hfl : P.flatten.length + u.length + S.flatten.length = p.length + u.length + s.length := by
              have := congrArg List.length hflatPS; simp only [List.length_append] at this; exact this
            rcases hunb_disj P.flatten S.flatten p s hflatPS with hsame | hlt1 | hlt2
            · exact ⟨P, S, hPS, hsame⟩
            · let p' := p.drop (P.flatten.length + u.length)
              have hSflat : S.flatten = p' ++ u ++ s := by
                have hp_eq : p = (P.flatten ++ u) ++ p' := by
                  apply List.ext_getElem
                  · simp only [p', List.length_append, List.length_drop]; omega
                  · intro i hi1 hi2
                    by_cases hlt : i < P.flatten.length + u.length
                    · rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
                      have h1 := congrArg (fun v : List α => v[i]?) hflatPS
                      rw [List.getElem?_eq_getElem (by simp only [List.length_append]; omega),
                        List.getElem?_eq_getElem (by simp only [List.length_append]; omega)] at h1
                      have h2 := Option.some.inj h1
                      have hL1 : i < (P.flatten ++ u).length := by rw [List.length_append]; exact hlt
                      have hR1 : i < (p ++ u).length := by rw [List.length_append]; omega
                      rw [List.getElem_append_left hL1, List.getElem_append_left hR1,
                        List.getElem_append_left hi1] at h2
                      exact h2.symm
                    · rw [List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_drop]
                      congr 1; simp only [List.length_append]; omega
                have heq' : (P.flatten ++ u) ++ S.flatten = (P.flatten ++ u) ++ (p' ++ u ++ s) := by
                  rw [hflatPS]; conv_lhs => rw [hp_eq]
                  simp [List.append_assoc]
                exact List.append_cancel_left heq'
              have hSlen : S.length ≤ m := by
                have : L.length = P.length + 1 + S.length := by rw [hPS]; simp; omega
                omega
              obtain ⟨P', S', hPS', hP'len⟩ := ihm S p' s hSlen
                (fun y hy => hL y (by rw [hPS]; simp [hy])) hSflat
              refine ⟨P ++ u :: P', S', by rw [hPS, hPS', List.append_assoc]; simp, ?_⟩
              simp only [List.flatten_append, List.flatten_cons, List.length_append, hP'len,
                p', List.length_drop]; omega
            · have hPeq : P.flatten = p ++ u ++ (P.flatten.drop (p.length + u.length)) := by
                apply List.ext_getElem
                · simp only [List.length_append, List.length_drop]; omega
                · intro i hi1 hi2
                  by_cases hip : i < p.length + u.length
                  · rw [List.getElem_append_left (by rw [List.length_append]; exact hip)]
                    have h1 := congrArg (fun v : List α => v[i]?) hflatPS
                    rw [List.getElem?_eq_getElem (by simp only [List.length_append]; omega),
                      List.getElem?_eq_getElem (by simp only [List.length_append]; omega)] at h1
                    have h2 := Option.some.inj h1
                    rw [List.getElem_append_left (by rw [List.length_append]; omega),
                      List.getElem_append_left (by omega),
                      List.getElem_append_left (by rw [List.length_append]; exact hip)] at h2
                    exact h2
                  · rw [List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_drop]
                    congr 1; simp only [List.length_append]; omega
              exact absurd (show InStar X (p ++ u ++ (P.flatten.drop (p.length + u.length))) from
                ⟨P, hPX, hPeq⟩) (hu_not_in_star p _)
      intro L₁ L₂ hL₁ hL₂ hflat
      have haux : ∀ (n : ℕ) (L₁ L₂ : List (List α)),
          L₁.flatten.length = n →
          (∀ x ∈ L₁, x ∈ X ∪ {u}) → (∀ x ∈ L₂, x ∈ X ∪ {u}) →
          L₁.flatten = L₂.flatten → L₁ = L₂ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro L₁ L₂ hlen h1 h2 heq
          by_cases hu1 : u ∈ L₁
          · obtain ⟨P₁, S₁, hPS₁⟩ := List.append_of_mem hu1
            have hflat₁ : L₂.flatten = P₁.flatten ++ u ++ S₁.flatten := by
              rw [← heq, hPS₁, List.flatten_append, List.flatten_cons, ← List.append_assoc]
            obtain ⟨P₂, S₂, hPS₂, hP_len⟩ := hfactor_u' L₂.length L₂ P₁.flatten S₁.flatten le_rfl h2 hflat₁
            have hparts : P₁.flatten = P₂.flatten ∧ S₁.flatten = S₂.flatten := by
              have hboth : P₁.flatten ++ (u ++ S₁.flatten) = P₂.flatten ++ (u ++ S₂.flatten) := by
                have hraw : P₁.flatten ++ u ++ S₁.flatten = P₂.flatten ++ u ++ S₂.flatten := by
                  rw [← hflat₁, hPS₂, List.flatten_append, List.flatten_cons, ← List.append_assoc]
                simpa only [List.append_assoc] using hraw
              have hbl : P₁.flatten.length + (u.length + S₁.flatten.length) =
                  P₂.flatten.length + (u.length + S₂.flatten.length) := by
                have := congrArg List.length hboth; simp only [List.length_append] at this; exact this
              have hp : P₁.flatten = P₂.flatten := by
                apply List.ext_getElem hP_len.symm
                intro i hi1 hi2
                have := congrArg (fun v : List α => v[i]?) hboth
                rw [List.getElem?_eq_getElem (by simp only [List.length_append]; omega),
                  List.getElem?_eq_getElem (by simp only [List.length_append]; omega)] at this
                have h2 := Option.some.inj this
                rw [List.getElem_append_left hi1, List.getElem_append_left hi2] at h2
                exact h2
              rw [hp] at hboth
              exact ⟨hp, List.append_cancel_left (List.append_cancel_left hboth)⟩
            have hP_lt : P₁.flatten.length < n := by
              rw [← hlen, hPS₁, List.flatten_append, List.flatten_cons]; simp; omega
            have hS_lt : S₁.flatten.length < n := by
              rw [← hlen, hPS₁, List.flatten_append, List.flatten_cons]; simp; omega
            have hP_eq := ih P₁.flatten.length hP_lt P₁ P₂ rfl
              (fun y hy => h1 y (by rw [hPS₁]; simp [hy]))
              (fun y hy => h2 y (by rw [hPS₂]; simp [hy])) hparts.1
            have hS_eq := ih S₁.flatten.length hS_lt S₁ S₂ rfl
              (fun y hy => h1 y (by rw [hPS₁]; simp [hy]))
              (fun y hy => h2 y (by rw [hPS₂]; simp [hy])) hparts.2
            rw [hPS₁, hPS₂, hP_eq, hS_eq]
          · by_cases hu2 : u ∈ L₂
            · exfalso
              have hX1 : InStar X L₁.flatten := ⟨L₁, fun x hx =>
                (h1 x hx).resolve_right (fun h => hu1 (Set.mem_singleton_iff.mp h ▸ hx)), rfl⟩
              obtain ⟨P, S, hPS⟩ := List.append_of_mem hu2
              apply hu_not_in_star P.flatten S.flatten
              rw [show P.flatten ++ u ++ S.flatten = L₂.flatten by
                rw [hPS, List.flatten_append, List.flatten_cons, List.append_assoc], ← heq]
              exact hX1
            · exact hmax.1.2 L₁ L₂
                (fun x hx => (h1 x hx).resolve_right (fun h => hu1 (Set.mem_singleton_iff.mp h ▸ hx)))
                (fun x hx => (h2 x hx).resolve_right (fun h => hu2 (Set.mem_singleton_iff.mp h ▸ hx)))
                heq
      exact haux L₁.flatten.length L₁ L₂ rfl hL₁ hL₂ hflat
    have heqX := hmax.2 (X ∪ {u}) Set.subset_union_left hcode_u
    exact hu_not_mem (heqX ▸ Set.mem_union_right X (Set.mem_singleton u))
  · -- At most 1 letter in `α`!
    push Not at h2
    cases w with
    | nil => exact hno [] [] ⟨[], by simp, by simp⟩
    | cons a rest =>
      have hX_ne : X.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hc : IsCode ({[a]} : Set (List α)) :=
          ⟨fun x hx => by simp [Set.mem_singleton_iff.mp hx], fun L₁ L₂ h1 h2 heq => by
            have hL1 : L₁ = List.replicate L₁.length [a] :=
              List.eq_replicate_iff.mpr ⟨rfl, fun x hx => Set.mem_singleton_iff.mp (h1 x hx)⟩
            have hL2 : L₂ = List.replicate L₂.length [a] :=
              List.eq_replicate_iff.mpr ⟨rfl, fun x hx => Set.mem_singleton_iff.mp (h2 x hx)⟩
            have hlen : L₁.length = L₂.length := by
              have := congrArg List.length heq
              rw [hL1, hL2] at this; simpa using this
            rw [hL1, hL2, hlen]⟩
        have := hmax.2 {[a]} (by rw [hempty]; exact Set.empty_subset _) hc
        rw [hempty] at this
        exact Set.singleton_nonempty [a] |>.ne_empty this
      obtain ⟨x, hx⟩ := hX_ne
      have hx_ne : x ≠ [] := hmax.1.1 x hx
      have hx_all : ∀ c ∈ x, c = a := fun c _ => h2 c a
      have hw_all : ∀ c ∈ a :: rest, c = a := fun c _ => h2 c a
      have hx_eq : x = List.replicate x.length a := List.eq_replicate_iff.mpr ⟨rfl, hx_all⟩
      have hw_eq : a :: rest = List.replicate (a :: rest).length a :=
        List.eq_replicate_iff.mpr ⟨rfl, hw_all⟩
      let m := (a :: rest).length
      let q_len := m * x.length - m
      refine hno [] (List.replicate q_len a) ⟨List.replicate m x, fun y hy => by
        rw [List.eq_of_mem_replicate hy]; exact hx, ?_⟩
      have hflat : (List.replicate m x).flatten = List.replicate (m * x.length) a := by
        rw [hx_eq, List.flatten_replicate_replicate, List.length_replicate]
      rw [hflat, List.nil_append, hw_eq, ← List.replicate_add]
      congr 1
      have : 1 ≤ x.length := List.length_pos_of_ne_nil hx_ne
      have : m ≤ m * x.length := Nat.le_mul_of_pos_right m this
      omega

/-! ### Part 3: Letter-cycle idempotent `e`, Equation (3), `m ≥ 2d`, and Condition (4) (§§8.1, 9) -/

/-- If `X` is a finite code and `a^m ∈ X` (`m > 0`), then `a^m` is the unique pure-`a` word in `X`. -/
theorem unique_letter_order_of_isCode {α : Type*} {X : Set (List α)}
    (hcode : IsCode X) {a : α} {m k : ℕ} (hm : IsLetterOrder X a m)
    (hk : List.replicate k a ∈ X) : k = m := by
  have hflat : (List.replicate k (List.replicate m a)).flatten =
      (List.replicate m (List.replicate k a)).flatten := by
    rw [List.flatten_replicate_replicate, List.flatten_replicate_replicate, Nat.mul_comm]
  have heq := hcode.2 _ _
    (fun u hu => by rw [List.eq_of_mem_replicate hu]; exact hm.2)
    (fun u hu => by rw [List.eq_of_mem_replicate hu]; exact hk) hflat
  have hlen := congrArg List.length heq
  simp only [List.length_replicate] at hlen
  exact hlen

/-- Every `.root --a^n--> .root` path in `flowerAutomaton X` has `m ∣ n`. -/
private theorem flower_pure_a_root_to_root_dvd {α : Type*} {X : Set (List α)}
    (hcode : IsCode X) {a : α} {m : ℕ} (hm : IsLetterOrder X a m) (n : ℕ)
    (h : wordRel (flowerAutomaton X) (List.replicate n a) .root .root) : m ∣ n := by
  obtain ⟨L, hL, hflat⟩ := (flowerAutomaton_recognizes hcode.1 (List.replicate n a)).mp h
  have hall : ∀ u ∈ L, u.length = m := fun u hu => by
    have hrep : u = List.replicate u.length a := List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
      have : c ∈ List.replicate n a := by
        rw [← hflat]; exact List.mem_flatten.mpr ⟨u, hu, hc⟩
      exact List.eq_of_mem_replicate this⟩
    exact unique_letter_order_of_isCode hcode hm (hrep ▸ hL u hu)
  have hsum : ∀ (M : List (List α)), (∀ u ∈ M, u.length = m) → M.flatten.length = M.length * m := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons u us ih =>
      intro hM
      rw [List.flatten_cons, List.length_append, hM u List.mem_cons_self,
        ih (fun v hv => hM v (List.mem_cons_of_mem _ hv)), List.length_cons, Nat.succ_mul, Nat.add_comm]
  have hlen : n = L.length * m := by
    have h1 := congrArg List.length hflat
    rw [List.length_replicate] at h1
    rw [← h1, hsum L hall]
  exact ⟨L.length, by rw [hlen, Nat.mul_comm]⟩

/-- `.root --a^{r*m}--> .root` for every `r : ℕ`. -/
private theorem flower_pure_a_root_mul {α : Type*} {X : Set (List α)}
    {a : α} {m : ℕ} (hm : IsLetterOrder X a m) (r : ℕ) :
    wordRel (flowerAutomaton X) (List.replicate (r * m) a) .root .root := by
  induction r with
  | zero => simp [wordRel]
  | succ r ih =>
    rw [Nat.succ_mul, List.replicate_add, wordRel_append]
    have hne : List.replicate m a ≠ [] := by
      intro he; have := congrArg List.length he; simp at this; exact hm.1.ne' this
    exact ⟨.root, ih, flower_root_codeword hm.2 hne⟩

/-- The `m` states of the pure-`a` cycle in `flowerAutomaton X`, indexed by `ZMod m`. -/
def flowerCycleState {α : Type*} {X : Set (List α)} {a : α} {m : ℕ}
    (hm : IsLetterOrder X a m) (i : ZMod m) : FlowerState X :=
  if h : i.val = 0 then .root
  else .mid (List.replicate m a) hm.2 i.val (Nat.pos_of_ne_zero h)
    (by have : NeZero m := ⟨hm.1.ne'⟩; rw [List.length_replicate]; exact i.val_lt)

theorem flowerCycleState_injective {α : Type*} {X : Set (List α)} {a : α} {m : ℕ}
    (hm : IsLetterOrder X a m) : Function.Injective (flowerCycleState hm) := by
  have : NeZero m := ⟨hm.1.ne'⟩
  intro i j hij
  unfold flowerCycleState at hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact ZMod.val_injective m (hi.trans hj.symm)
  · simp only [dite_eq_left hi, dite_eq_right hj] at hij; exact absurd hij (by intro h; cases h)
  · simp only [dite_eq_right hi, dite_eq_left hj] at hij; exact absurd hij (by intro h; cases h)
  · simp only [dite_eq_right hi, dite_eq_right hj] at hij
    have hval : i.val = j.val := by injection hij
    exact ZMod.val_injective m hval

theorem flowerCycleState_step_a {α : Type*} {X : Set (List α)} {a : α} {m : ℕ}
    (hm : IsLetterOrder X a m) (i : ZMod m) :
    flowerStep X a (flowerCycleState hm i) (flowerCycleState hm (i + 1)) := by
  have : NeZero m := ⟨hm.1.ne'⟩
  unfold flowerCycleState
  by_cases hm1 : m = 1
  · subst hm1
    have hi0 : i.val = 0 := by have := i.val_lt; omega
    have hi10 : (i + 1).val = 0 := by have := (i + 1).val_lt; omega
    simp only [dite_eq_left hi0, dite_eq_left hi10, flowerStep]
    exact hm.2
  · have h1m : 1 < m := by have := hm.1; omega
    have h1_val : (1 : ZMod m).val = 1 := by
      have : Fact (1 < m) := ⟨h1m⟩
      exact ZMod.val_one m
    by_cases hi0 : i.val = 0
    · have hadd : (i + 1).val = 1 := by
        rw [ZMod.val_add, hi0, zero_add, h1_val, Nat.mod_eq_of_lt h1m]
      simp only [dite_eq_left hi0, dite_eq_right (by omega : ¬ (i + 1).val = 0), flowerStep]
      exact ⟨by simp [hm.1], hadd, by simp⟩
    · by_cases hlast : i.val + 1 = m
      · have hadd : (i + 1).val = 0 := by
          rw [ZMod.val_add, h1_val, hlast, Nat.mod_self]
        simp only [dite_eq_right hi0, dite_eq_left hadd, flowerStep]
        exact ⟨by simp [hlast], by simp⟩
      · have hadd : (i + 1).val = i.val + 1 := by
          have := i.val_lt
          rw [ZMod.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
        simp only [dite_eq_right hi0, dite_eq_right (by omega : ¬ (i + 1).val = 0), flowerStep]
        exact ⟨trivial, hadd, by simp⟩

theorem flowerCycleState_run_a {α : Type*} {X : Set (List α)} {a : α} {m : ℕ}
    (hm : IsLetterOrder X a m) (i : ZMod m) (n : ℕ) :
    wordRel (flowerAutomaton X) (List.replicate n a)
      (flowerCycleState hm i) (flowerCycleState hm (i + (n : ZMod m))) := by
  induction n generalizing i with
  | zero => simp [wordRel]
  | succ n ih =>
    rw [List.replicate_succ, wordRel]
    refine ⟨flowerCycleState hm (i + 1), flowerCycleState_step_a hm i, ?_⟩
    have := ih (i + 1)
    rwa [show i + 1 + (n : ZMod m) = i + ((n + 1 : ℕ) : ZMod m) by push_cast; ring] at this

/-- Every path in `flowerAutomaton X` reading `a^N` (`N ≥ max_{u ∈ X} |u|`) must visit `.root`,
splitting into `p + mid + t = N` with `q --a^p--> .root --a^mid--> .root --a^t--> r`. -/
private theorem flower_pure_a_visits_root {α : Type*} {X : Set (List α)}
    (hfin : X.Finite) (hcode : IsCode X) {a : α} {m : ℕ} (hm : IsLetterOrder X a m) :
    ∃ B : ℕ, m < B ∧ ∀ (q r : FlowerState X) (N : ℕ), B ≤ N →
      wordRel (flowerAutomaton X) (List.replicate N a) q r →
      ∃ p t : ℕ, p < B ∧ t < B ∧ p + t ≤ N ∧ m ∣ N - (p + t) ∧
        wordRel (flowerAutomaton X) (List.replicate p a) q .root ∧
        wordRel (flowerAutomaton X) (List.replicate t a) .root r := by
  classical
  let B : ℕ := hfin.toFinset.sup List.length + 1
  have hlen_le : ∀ u ∈ X, u.length < B := fun u hu => by
    have := Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hu)
    omega
  refine ⟨B, by have := hlen_le (List.replicate m a) hm.2; simpa using this, fun q r N hN hpath => ?_⟩
  have hsplit_from_root : ∀ (n : ℕ) (r : FlowerState X),
      wordRel (flowerAutomaton X) (List.replicate n a) .root r →
      ∃ t : ℕ, t < B ∧ t ≤ n ∧ m ∣ n - t ∧
        wordRel (flowerAutomaton X) (List.replicate t a) .root r := by
    intro n r hr
    obtain ⟨L, pref, hL, heq, hpref⟩ := flower_path_factor (List.replicate n a) r hr
    have hL_a : wordRel (flowerAutomaton X) L.flatten .root .root :=
      (flowerAutomaton_recognizes hcode.1 L.flatten).mpr ⟨L, hL, rfl⟩
    have hL_rep : L.flatten = List.replicate L.flatten.length a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
        have : c ∈ List.replicate n a := by rw [heq]; exact List.mem_append_left _ hc
        exact List.eq_of_mem_replicate this⟩
    have hdvd : m ∣ L.flatten.length :=
      flower_pure_a_root_to_root_dvd hcode hm L.flatten.length (hL_rep ▸ hL_a)
    have hlen_eq : n = L.flatten.length + pref.length := by
      have := congrArg List.length heq; simpa using this
    have hpref_rep : pref = List.replicate pref.length a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
        have : c ∈ List.replicate n a := by rw [heq]; exact List.mem_append_right _ hc
        exact List.eq_of_mem_replicate this⟩
    cases r with
    | root =>
      subst hpref
      refine ⟨0, by omega, by omega, ?_, rfl⟩
      rw [Nat.sub_zero, show n = L.flatten.length by simpa using hlen_eq]
      exact hdvd
    | mid u hu i hi0 hlt =>
      subst hpref
      have hpref_lt : (u.take i).length < B := by
        have := hlen_le u hu; rw [List.length_take]; omega
      refine ⟨(u.take i).length, hpref_lt, by omega, by rw [show n - (u.take i).length = L.flatten.length by omega]; exact hdvd, ?_⟩
      rw [← hpref_rep]
      exact flower_root_to_mid u hu i hi0 hlt
  cases q with
  | root =>
    obtain ⟨t, htB, htn, hdvd, hr⟩ := hsplit_from_root N r hpath
    exact ⟨0, t, by omega, htB, by omega, by simpa using hdvd, rfl, hr⟩
  | mid u hu i hi0 hlt =>
    rcases flower_from_mid u hu i hi0 hlt (List.replicate N a) r hpath with ⟨h1, _, _⟩ | ⟨tail, hw, htail⟩
    · have := hlen_le u hu; rw [List.length_replicate] at h1; omega
    · have hlen_drop : (u.drop i).length ≤ N := by
        have := congrArg List.length hw; simp only [List.length_replicate, List.length_append] at this; omega
      have hdrop_lt : (u.drop i).length < B := by
        have := hlen_le u hu; rw [List.length_drop]; omega
      have hdrop_eq : u.drop i = List.replicate (u.drop i).length a := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        have := congrArg (fun v : List α => v[j]?) hw
        rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
          List.getElem?_eq_getElem (by rw [List.length_append]; omega)] at this
        have h2 := Option.some.inj this
        rw [List.getElem_replicate, List.getElem_append_left hj1] at h2
        rw [List.getElem_replicate, h2]
      have htail_eq : tail = List.replicate (N - (u.drop i).length) a := by
        have hlen_t : tail.length = N - (u.drop i).length := by
          have := congrArg List.length hw; simp only [List.length_replicate, List.length_append] at this; omega
        apply List.ext_getElem (by simp [hlen_t])
        intro j hj1 hj2
        have := congrArg (fun v : List α => v[(u.drop i).length + j]?) hw
        rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
          List.getElem?_eq_getElem (by rw [List.length_append]; omega)] at this
        have h2 := Option.some.inj this
        rw [List.getElem_replicate, List.getElem_append_right (Nat.le_add_right _ _)] at h2
        rw [List.getElem_replicate]
        simpa [Nat.add_sub_cancel_left] using h2.symm
      obtain ⟨t, htB, htn, hdvd, hr⟩ := hsplit_from_root (N - (u.drop i).length) r (htail_eq ▸ htail)
      refine ⟨(u.drop i).length, t, hdrop_lt, htB, by omega,
        by rwa [show N - ((u.drop i).length + t) = N - (u.drop i).length - t by omega], ?_, hr⟩
      rw [← hdrop_eq]; exact flower_mid_to_root u hu i hi0 hlt

/-- For a finite maximal code `X` with `a^m ∈ X`, there exists a high power `e = wordRel (a^{mK})`
which is an idempotent in `transMonoid (flowerAutomaton X)` whose fixed points are precisely
the `m`-element cycle `Set.range (flowerCycleState hm)`. -/
theorem flower_idempotent_power_of_a {α : Type*} [DecidableEq α] {X : Set (List α)}
    (hfin : X.Finite) (hcode : IsCode X) {a : α} {m : ℕ} (hm : IsLetterOrder X a m) :
    ∃ K : ℕ, 0 < K ∧
      let e := wordRel (flowerAutomaton X) (List.replicate (K * m) a)
      IsIdempotent (flowerAutomaton X) e ∧
      (∀ i : ZMod m, e (flowerCycleState hm i) (flowerCycleState hm i)) ∧
      (∀ q : FlowerState X, e q q → ∃ i : ZMod m, q = flowerCycleState hm i) ∧
      (∀ i j : ZMod m, e (flowerCycleState hm i) (flowerCycleState hm j) ↔ i = j) ∧
      (∀ q r : FlowerState X, e q r →
        ∃ i : ZMod m, e q (flowerCycleState hm i) ∧ e (flowerCycleState hm i) r) ∧
      (∀ (q r : FlowerState X) (n : ℕ),
        wordRel (flowerAutomaton X) (List.replicate (K * m + n + K * m) a) q r →
        ∃ i : ZMod m, e q (flowerCycleState hm i) ∧
          e (flowerCycleState hm (i + (n : ZMod m))) r) ∧
      (∀ q r : FlowerState X, e q r →
        ∃ p t : ℕ, wordRel (flowerAutomaton X) (List.replicate p a) q .root ∧
          wordRel (flowerAutomaton X) (List.replicate t a) .root r) := by
  have : NeZero m := ⟨hm.1.ne'⟩
  obtain ⟨B, hmB, hB⟩ := flower_pure_a_visits_root hfin hcode hm
  let K : ℕ := 2 * B + 1
  have hKm_ge : 2 * B ≤ K * m := by
    have : 1 ≤ m := hm.1
    exact (by nlinarith : 2 * B ≤ (2 * B + 1) * m)
  have hchar : ∀ (q r : FlowerState X),
      wordRel (flowerAutomaton X) (List.replicate (K * m) a) q r ↔
        ∃ p t : ℕ, p < B ∧ t < B ∧ m ∣ p + t ∧
          wordRel (flowerAutomaton X) (List.replicate p a) q .root ∧
          wordRel (flowerAutomaton X) (List.replicate t a) .root r := fun q r => by
    constructor
    · intro hqr
      obtain ⟨p, t, hpB, htB, hpt, hdvd, hq_r, hr_r⟩ := hB q r (K * m) (by omega) hqr
      refine ⟨p, t, hpB, htB, ?_, hq_r, hr_r⟩
      obtain ⟨c, hc⟩ := hdvd
      have hmc_le : m * c ≤ m * K := by rw [Nat.mul_comm m K]; omega
      have hcle : c ≤ K := Nat.le_of_mul_le_mul_left hmc_le hm.1
      have heq_pt : p + t = (K - c) * m := by
        rw [Nat.sub_mul]
        have : m * c = c * m := Nat.mul_comm m c
        omega
      exact ⟨K - c, by rw [heq_pt, Nat.mul_comm]⟩
    · rintro ⟨p, t, hpB, htB, hdvd, hq_r, hr_r⟩
      obtain ⟨c, hc⟩ := hdvd
      have hm1 : 1 ≤ m := hm.1
      have hcle : c ≤ K := by nlinarith
      have hmid := flower_pure_a_root_mul hm (K - c)
      have hpath : wordRel (flowerAutomaton X)
          (List.replicate p a ++ List.replicate ((K - c) * m) a ++ List.replicate t a) q r := by
        rw [wordRel_append, wordRel_append]
        exact ⟨.root, ⟨.root, hq_r, hmid⟩, hr_r⟩
      have hlen : p + (K - c) * m + t = K * m := by
        rw [Nat.sub_mul]
        have : m * c = c * m := Nat.mul_comm m c
        have : c * m ≤ K * m := Nat.mul_le_mul_right m hcle
        omega
      rw [← List.replicate_add, ← List.replicate_add, hlen] at hpath
      exact hpath
  have hcycle_eq : ∀ (n : ℕ) (i : ZMod m),
      wordRel (flowerAutomaton X) (List.replicate n a) (flowerCycleState hm i) .root →
      i + (n : ZMod m) = 0 := fun n i h => by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := ZMod.val_injective m (hi0.trans ZMod.val_zero.symm)
      subst hi_eq
      rw [show flowerCycleState hm 0 = .root by simp [flowerCycleState]] at h
      obtain ⟨c, hc⟩ := flower_pure_a_root_to_root_dvd hcode hm n h
      simp [hc, Nat.cast_mul]
    · have hi_lt : i.val < m := i.val_lt
      have hi_ne : i ≠ 0 := fun he => hi0 (by rw [he, ZMod.val_zero])
      have hmid : flowerCycleState hm i = .mid (List.replicate m a) hm.2 i.val (Nat.pos_of_ne_zero hi0)
          (by rw [List.length_replicate]; exact hi_lt) := by
        simp [flowerCycleState, hi_ne]
      rw [hmid] at h
      rcases flower_from_mid (List.replicate m a) hm.2 i.val (Nat.pos_of_ne_zero hi0)
          (by rw [List.length_replicate]; exact hi_lt) (List.replicate n a) .root h with ⟨_, _, hcon⟩ | ⟨tail, hw, htail⟩
      · cases hcon
      · have hdrop_len : ((List.replicate m a).drop i.val).length = m - i.val := by simp
        have hle : m - i.val ≤ n := by
          have := congrArg List.length hw; rw [List.length_replicate, List.length_append, hdrop_len] at this; omega
        have hlen_t : tail.length = n - (m - i.val) := by
          have := congrArg List.length hw; rw [List.length_replicate, List.length_append, hdrop_len] at this; omega
        have htail_eq : tail = List.replicate (n - (m - i.val)) a := by
          apply List.ext_getElem (by simp [hlen_t])
          intro j hj1 hj2
          have := congrArg (fun v : List α => v[m - i.val + j]?) hw
          rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
            List.getElem?_eq_getElem (by rw [List.length_append, hdrop_len]; omega)] at this
          have h2 := Option.some.inj this
          rw [List.getElem_replicate, List.getElem_append_right (by rw [hdrop_len]; omega)] at h2
          rw [List.getElem_replicate]
          simpa [hdrop_len, Nat.add_sub_cancel_left] using h2.symm
        obtain ⟨c, hc⟩ := flower_pure_a_root_to_root_dvd hcode hm (n - (m - i.val)) (htail_eq ▸ htail)
        have hn_eq : n + i.val = (c + 1) * m := by
          rw [Nat.add_mul, one_mul, Nat.mul_comm c m]; omega
        have hcast := congrArg (fun k : ℕ => (k : ZMod m)) hn_eq
        push_cast at hcast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero] at hcast
        rwa [add_comm] at hcast
  have hcycle_from : ∀ (n : ℕ) (j : ZMod m),
      wordRel (flowerAutomaton X) (List.replicate n a) .root (flowerCycleState hm j) →
      j = (n : ZMod m) := fun n j h => by
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := ZMod.val_injective m (hj0.trans ZMod.val_zero.symm)
      subst hj_eq
      rw [show flowerCycleState hm 0 = .root by simp [flowerCycleState]] at h
      obtain ⟨c, hc⟩ := flower_pure_a_root_to_root_dvd hcode hm n h
      simp [hc, Nat.cast_mul]
    · have hj_lt : j.val < m := j.val_lt
      have hj_ne : j ≠ 0 := fun he => hj0 (by rw [he, ZMod.val_zero])
      have hmid : flowerCycleState hm j = .mid (List.replicate m a) hm.2 j.val (Nat.pos_of_ne_zero hj0)
          (by rw [List.length_replicate]; exact hj_lt) := by
        simp [flowerCycleState, hj_ne]
      rw [hmid] at h
      obtain ⟨L, pref, hL, heq, hpref⟩ := flower_path_factor (List.replicate n a) _ h
      dsimp only at hpref
      subst hpref
      have hL_a : wordRel (flowerAutomaton X) L.flatten .root .root :=
        (flowerAutomaton_recognizes hcode.1 L.flatten).mpr ⟨L, hL, rfl⟩
      have hL_rep : L.flatten = List.replicate L.flatten.length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
          have : c ∈ List.replicate n a := by rw [heq]; exact List.mem_append_left _ hc
          exact List.eq_of_mem_replicate this⟩
      obtain ⟨c, hc⟩ := flower_pure_a_root_to_root_dvd hcode hm L.flatten.length (hL_rep ▸ hL_a)
      have hlen_eq : n = c * m + j.val := by
        have h1 := congrArg List.length heq
        rw [List.length_replicate, List.length_append, List.length_take, List.length_replicate,
          Nat.min_eq_left hj_lt.le, hc, Nat.mul_comm m c] at h1
        exact h1
      have hcast := congrArg (fun k : ℕ => (k : ZMod m)) hlen_eq
      push_cast at hcast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add] at hcast
      exact hcast.symm
  refine ⟨K, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsIdempotent`
    refine ⟨⟨List.replicate (K * m) a, rfl⟩, ?_⟩
    funext q r; apply propext
    constructor
    · rintro ⟨mid, hqm, hmr⟩
      obtain ⟨p₁, t₁, hp₁, ht₁, hdvd₁, hq_r, hr_m⟩ := (hchar q mid).mp hqm
      obtain ⟨p₂, t₂, hp₂, ht₂, hdvd₂, hm_r, hr_r⟩ := (hchar mid r).mp hmr
      have hdvd_mid : m ∣ t₁ + p₂ := flower_pure_a_root_to_root_dvd hcode hm (t₁ + p₂) (by
        rw [List.replicate_add, wordRel_append]; exact ⟨mid, hr_m, hm_r⟩)
      have hdvd_tot : m ∣ p₁ + t₂ := by
        have hsum : m ∣ (p₁ + t₁) + (p₂ + t₂) := dvd_add hdvd₁ hdvd₂
        have : (p₁ + t₁) + (p₂ + t₂) = (p₁ + t₂) + (t₁ + p₂) := by omega
        rw [this] at hsum
        exact (Nat.dvd_add_left hdvd_mid).mp hsum
      exact (hchar q r).mpr ⟨p₁, t₂, hp₁, ht₂, hdvd_tot, hq_r, hr_r⟩
    · intro hqr
      obtain ⟨p, t, hpB, htB, hdvd, hq_r, hr_r⟩ := (hchar q r).mp hqr
      refine ⟨flowerCycleState hm (t : ZMod m), ?_, ?_⟩
      · refine (hchar q _).mpr ⟨p, (t : ZMod m).val, hpB, ?_, ?_, hq_r, ?_⟩
        · have : (t : ZMod m).val ≤ t := by rw [ZMod.val_natCast]; exact Nat.mod_le t m
          omega
        · have hmod : ((t : ZMod m).val : ZMod m) = (t : ZMod m) := ZMod.natCast_zmod_val _
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hmod, ← Nat.cast_add]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        · have h0 := flowerCycleState_run_a hm 0 (t : ZMod m).val
          simpa [flowerCycleState, ZMod.natCast_zmod_val] using h0
      · refine (hchar _ r).mpr ⟨(m - (t : ZMod m).val) % m, t, ?_, htB, ?_, ?_, hr_r⟩
        · have hmod_lt : (m - (t : ZMod m).val) % m < m := Nat.mod_lt _ hm.1
          have hle_B : m ≤ B := hmB.le
          omega
        · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
          have h1 : (((m - (t : ZMod m).val) % m : ℕ) : ZMod m) = -(t : ZMod m) := by
            rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (t : ZMod m).val_lt), ZMod.natCast_self,
              zero_sub, ZMod.natCast_zmod_val]
          rw [h1, neg_add_cancel]
        · have h0 := flowerCycleState_run_a hm (t : ZMod m) ((m - (t : ZMod m).val) % m)
          have h1 : (t : ZMod m) + (((m - (t : ZMod m).val) % m : ℕ) : ZMod m) = 0 := by
            rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (t : ZMod m).val_lt), ZMod.natCast_self,
              zero_sub, ZMod.natCast_zmod_val, add_neg_cancel]
          rw [h1, show flowerCycleState hm 0 = .root by simp [flowerCycleState]] at h0
          exact h0
  · intro i
    have h0 := flowerCycleState_run_a hm i (K * m)
    simpa [Nat.cast_mul, ZMod.natCast_self] using h0
  · intro q hqq
    obtain ⟨p, t, _, _, _, hq_r, hr_q⟩ := (hchar q q).mp hqq
    cases q with
    | root => exact ⟨0, by simp [flowerCycleState]⟩
    | mid u hu i hi0 hlt =>
      obtain ⟨L₁, pref₁, _, heq1, hpref1⟩ := flower_path_factor (List.replicate t a) (.mid u hu i hi0 hlt) hr_q
      obtain ⟨suf₂, L₂, _, heq2, hsuf2⟩ := flower_suffix_factor (List.replicate p a) (.mid u hu i hi0 hlt) hq_r
      have htake_a : ∀ c ∈ u.take i, c = a := fun c hc =>
        List.eq_of_mem_replicate (by rw [heq1]; exact List.mem_append_right _ (hpref1 ▸ hc))
      have hdrop_a : ∀ c ∈ u.drop i, c = a := fun c hc =>
        List.eq_of_mem_replicate (by rw [heq2]; exact List.mem_append_left _ (hsuf2 ▸ hc))
      have hu_a : u = List.replicate u.length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
          rw [← List.take_append_drop i u] at hc
          exact (List.mem_append.mp hc).elim (htake_a c) (hdrop_a c)⟩
      have hulen : u.length = m := unique_letter_order_of_isCode hcode hm (hu_a ▸ hu)
      have hu_m : u = List.replicate m a := by rw [hu_a, hulen]
      refine ⟨(i : ZMod m), ?_⟩
      have hival : (i : ZMod m).val = i := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hival_ne : (i : ZMod m).val ≠ 0 := by rw [hival]; omega
      rw [flowerCycleState, dite_eq_right hival_ne]
      exact (by
        have hmk : ∀ (u₁ u₂ : List α) (h₁ : u₁ ∈ X) (h₂ : u₂ ∈ X) (i₁ i₂ : ℕ)
            (ha₁ : 0 < i₁) (ha₂ : 0 < i₂) (hb₁ : i₁ < u₁.length) (hb₂ : i₂ < u₂.length),
            u₁ = u₂ → i₁ = i₂ →
            FlowerState.mid u₁ h₁ i₁ ha₁ hb₁ = FlowerState.mid u₂ h₂ i₂ ha₂ hb₂ := by
          rintro u₁ _ h₁ h₂ i₁ _ ha₁ ha₂ hb₁ hb₂ rfl rfl; rfl
        exact hmk u (List.replicate m a) hu hm.2 i (i : ZMod m).val hi0 (Nat.pos_of_ne_zero hival_ne)
          hlt (by rw [List.length_replicate, hival]; omega) hu_m hival.symm)
  · intro i j
    constructor
    · intro hij
      obtain ⟨p, t, _, _, hdvd, hi_r, hr_j⟩ := (hchar _ _).mp hij
      have hp : i + (p : ZMod m) = 0 := hcycle_eq p i hi_r
      have ht : j = (t : ZMod m) := hcycle_from t j hr_j
      have hpt0 : (p : ZMod m) + (t : ZMod m) = 0 := by
        rw [← Nat.cast_add]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      calc i = -(p : ZMod m) := eq_neg_of_add_eq_zero_left hp
        _ = (t : ZMod m) := (eq_neg_of_add_eq_zero_right hpt0).symm
        _ = j := ht.symm
    · intro heq; subst heq
      have h0 := flowerCycleState_run_a hm i (K * m)
      simpa [Nat.cast_mul, ZMod.natCast_self] using h0
  · intro q r hqr
    obtain ⟨p, t, hpB, htB, hdvd, hq_r, hr_r⟩ := (hchar q r).mp hqr
    refine ⟨(t : ZMod m), ?_, ?_⟩
    · refine (hchar q _).mpr ⟨p, (t : ZMod m).val, hpB, ?_, ?_, hq_r, ?_⟩
      · have : (t : ZMod m).val ≤ t := by rw [ZMod.val_natCast]; exact Nat.mod_le t m
        omega
      · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ← Nat.cast_add]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      · have h0 := flowerCycleState_run_a hm 0 (t : ZMod m).val
        simpa [flowerCycleState, ZMod.natCast_zmod_val] using h0
    · refine (hchar _ r).mpr ⟨(m - (t : ZMod m).val) % m, t, ?_, htB, ?_, ?_, hr_r⟩
      · have hmod_lt : (m - (t : ZMod m).val) % m < m := Nat.mod_lt _ hm.1
        have hle_B : m ≤ B := hmB.le
        omega
      · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_mod,
          Nat.cast_sub (le_of_lt (t : ZMod m).val_lt), ZMod.natCast_self,
          zero_sub, ZMod.natCast_zmod_val, neg_add_cancel]
      · have h0 := flowerCycleState_run_a hm (t : ZMod m) ((m - (t : ZMod m).val) % m)
        have h1 : (t : ZMod m) + (((m - (t : ZMod m).val) % m : ℕ) : ZMod m) = 0 := by
          rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (t : ZMod m).val_lt), ZMod.natCast_self,
            zero_sub, ZMod.natCast_zmod_val, add_neg_cancel]
        rw [h1, show flowerCycleState hm 0 = .root by simp [flowerCycleState]] at h0
        exact h0
  · intro q r n hqr
    obtain ⟨p, t, hpB, htB, hpt, hdvd, hq_r, hr_r⟩ := hB q r (K * m + n + K * m) (by omega) hqr
    have hm_le_B : m ≤ B := hmB.le
    let i : ZMod m := -(p : ZMod m)
    refine ⟨i, ?_, ?_⟩
    · refine (hchar q _).mpr ⟨p, i.val, hpB, by have := i.val_lt; omega, ?_, hq_r, ?_⟩
      · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]; simp [i]
      · have h0 := flowerCycleState_run_a hm 0 i.val
        simpa [flowerCycleState, ZMod.natCast_zmod_val] using h0
    · let j : ZMod m := i + (n : ZMod m)
      have hj_eq : j = (t : ZMod m) := by
        have h0 : ((K * m + n + K * m - (p + t) : ℕ) : ZMod m) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        rw [Nat.cast_sub hpt] at h0
        have h1 : (K * m + n + K * m : ℕ) = (n : ZMod m) := by
          push_cast; simp []
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, add_zero] at h0
        have : (n : ZMod m) = (p : ZMod m) + (t : ZMod m) := sub_eq_zero.mp h0
        dsimp [j, i]; rw [this]; ring
      refine (hchar _ r).mpr ⟨(m - j.val) % m, t, by have := Nat.mod_lt (m - j.val) hm.1; omega, htB, ?_, ?_, hr_r⟩
      · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_mod,
          Nat.cast_sub (le_of_lt j.val_lt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val,
          ← hj_eq, neg_add_cancel]
      · have h0 := flowerCycleState_run_a hm j ((m - j.val) % m)
        have h1 : j + (((m - j.val) % m : ℕ) : ZMod m) = 0 := by
          rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt j.val_lt), ZMod.natCast_self,
            zero_sub, ZMod.natCast_zmod_val, add_neg_cancel]
        rw [h1, show flowerCycleState hm 0 = .root by simp [flowerCycleState]] at h0
        exact h0
  · intro q r hqr
    obtain ⟨p, t, _, _, _, hq_r, hr_r⟩ := (hchar q r).mp hqr
    exact ⟨p, t, hq_r, hr_r⟩

/-- **Equation (3) for arbitrary finite maximal codes (§8.1)**:
Given any finite maximal code `X` with `IsCodeGroupOf X G` and any letter `a` of order `m`,
there exists a `DoubleCyclicFactorization m G`! -/
theorem flower_doubleCyclicFactorization {α Ω : Type*} [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {a : α} {m : ℕ} (hm : IsLetterOrder X a m)
    {G : Subgroup (Perm Ω)} (hG : IsCodeGroupOf X G) :
    letI : NeZero m := ⟨hm.1.ne'⟩
    Nonempty (DoubleCyclicFactorization m G) := by
  classical
  have : NeZero m := ⟨hm.1.ne'⟩
  have hcode : IsCode X := hmax.1
  have hunamb : IsUnambiguous (flowerAutomaton X) := flowerAutomaton_unambiguous hcode
  -- Finiteness of `FlowerState X` from `X.Finite`.
  have hQ_fin : Finite (FlowerState X) := by
    let emb : FlowerState X → Option (hfin.toFinset × ℕ) := fun s =>
      match s with
      | .root => none
      | .mid u hu i _ _ => some (⟨u, hfin.mem_toFinset.mpr hu⟩, i)
    have hemb_inj : Function.Injective emb := fun s₁ s₂ h => by
      cases s₁ <;> cases s₂ <;> simp [emb] at h
      · rfl
      · obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl
    have hrange_fin : (Set.range emb).Finite := by
      refine Set.Finite.subset (Set.finite_singleton none |>.union
        (Set.finite_univ.image fun p : hfin.toFinset × Fin (hfin.toFinset.sup List.length + 1) =>
          some (p.1, p.2.val))) ?_
      rintro _ ⟨s, rfl⟩
      cases s with
      | root => left; rfl
      | mid u hu i hi0 hlt =>
        right
        have hle := Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hu)
        exact ⟨(⟨u, hfin.mem_toFinset.mpr hu⟩, ⟨i, by omega⟩), Set.mem_univ _, rfl⟩
    have : Finite (Set.range emb) := hrange_fin.to_subtype
    exact Finite.of_injective (fun s => (⟨emb s, ⟨s, rfl⟩⟩ : Set.range emb)) (fun s₁ s₂ h =>
      hemb_inj (congrArg Subtype.val h))
  have : Finite (FlowerState X) := hQ_fin
  -- Obtain the letter-cycle idempotent `e = wordRel (a^{Km})`!
  obtain ⟨K, hKpos, he_idem, he_cyc, he_fix, he_eq, he_fac, he_mid, he_root⟩ :=
    flower_idempotent_power_of_a hfin hcode hm
  let e : FlowerState X → FlowerState X → Prop := wordRel (flowerAutomaton X) (List.replicate (K * m) a)
  -- Obtain a minimal-ideal idempotent `f₀` of `flowerAutomaton X` and build `f = (e ∘ f₀ ∘ e)^t`.
  obtain ⟨f₀, e₀, hf₀_min, hG_eq⟩ := hG
  let u₀ : FlowerState X → FlowerState X → Prop := relComp e (relComp f₀ e)
  obtain ⟨w_f0, hw_f0⟩ := hf₀_min.1.1
  let w_u0 : List α := List.replicate (K * m) a ++ w_f0 ++ List.replicate (K * m) a
  have hu0_eq : wordRel (flowerAutomaton X) w_u0 = u₀ := by
    simp [w_u0, u₀, e, wordRel_append, hw_f0]
  have hu0_M : u₀ ∈ transMonoid (flowerAutomaton X) := ⟨w_u0, hu0_eq⟩
  have hu0_min : InMinIdeal (flowerAutomaton X) u₀ := by
    refine ⟨hu0_M, fun n hn => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hf₀_min.2.2 n hn
    refine ⟨relComp e x, transMonoid_mul_mem _ he_idem.1 hx,
      relComp y e, transMonoid_mul_mem _ hy he_idem.1, ?_⟩
    simp only [u₀, relComp_assoc, ← hxy]
  -- Find a positive idempotent power `f` of `u₀` (finite monoid!).
  have hM_fin : (transMonoid (flowerAutomaton X)).Finite := transMonoid_finite (flowerAutomaton X)
  let powU : ℕ → (FlowerState X → FlowerState X → Prop) :=
    fun n => Nat.rec u₀ (fun _ prev => relComp prev u₀) n
  have hpowU_zero : powU 0 = u₀ := rfl
  have hpowU_succ : ∀ n, powU (n + 1) = relComp (powU n) u₀ := fun _ => rfl
  have hpowU_mem : ∀ n, powU n ∈ transMonoid (flowerAutomaton X) := fun n => by
    induction n with
    | zero => exact hu0_M
    | succ n ih => rw [hpowU_succ]; exact transMonoid_mul_mem _ ih hu0_M
  have hpowU_add : ∀ n₁ n₂, relComp (powU n₁) (powU n₂) = powU (n₁ + n₂ + 1) := fun n₁ n₂ => by
    induction n₂ with
    | zero => rfl
    | succ n₂ ih =>
      rw [hpowU_succ, ← relComp_assoc, ih, show n₁ + (n₂ + 1) + 1 = (n₁ + n₂ + 1) + 1 by omega]
  have hex_idem : ∃ t : ℕ, relComp (powU t) (powU t) = powU t := by
    have : ¬ Function.Injective (fun n : ℕ => (⟨powU n, hpowU_mem n⟩ : transMonoid (flowerAutomaton X))) :=
      fun hinj => by
        have : Finite (transMonoid (flowerAutomaton X)) := hM_fin.to_subtype
        exact not_injective_infinite_finite _ hinj
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp this
    have heq_ij : powU i = powU j := congrArg Subtype.val hij
    have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
    have haux : ∀ i' j' : ℕ, i' < j' → powU i' = powU j' → ∃ t : ℕ, relComp (powU t) (powU t) = powU t := by
      intro i' j' hlt heq'
      let p := j' - i'
      let k₀ := i' + 1
      let t := k₀ * p - 1
      have hp_pos : 0 < p := by omega
      have hkp_pos : 1 ≤ k₀ * p := Nat.mul_pos (by omega) hp_pos
      refine ⟨t, ?_⟩
      rw [hpowU_add]
      have hstep_per : ∀ a : ℕ, i' ≤ a → powU (a + p) = powU a := fun a ha => by
        have hd : ∀ d : ℕ, powU (i' + d) = powU (j' + d) := fun d => by
          induction d with
          | zero => simpa using heq'
          | succ d ihd =>
            rw [show i' + (d + 1) = (i' + d) + 1 by omega, show j' + (d + 1) = (j' + d) + 1 by omega,
              hpowU_succ, hpowU_succ, ihd]
        have := hd (a - i')
        rw [show i' + (a - i') = a by omega, show j' + (a - i') = a + p by omega] at this
        exact this.symm
      have hiter : ∀ a k : ℕ, i' ≤ a → powU (a + k * p) = powU a := fun a k ha => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show a + (k + 1) * p = (a + k * p) + p by ring, hstep_per _ (by omega), ih]
      have ht_ge : i' ≤ t := by
        have : k₀ ≤ k₀ * p := Nat.le_mul_of_pos_right k₀ hp_pos
        dsimp only [t, k₀] at this ⊢; omega
      rw [show t + t + 1 = t + k₀ * p by omega]
      exact hiter t k₀ ht_ge
    exact hlt_or.elim (fun h => haux i j h heq_ij) (fun h => haux j i h heq_ij.symm)
  obtain ⟨t_id, ht_idem⟩ := hex_idem
  let f : FlowerState X → FlowerState X → Prop := powU t_id
  have hf_e_left : relComp e f = f := by
    have : ∀ n, relComp e (powU n) = powU n := fun n => by
      induction n with
      | zero => rw [hpowU_zero]; dsimp only [u₀]; rw [← relComp_assoc, he_idem.2]
      | succ n ih => rw [hpowU_succ, ← relComp_assoc, ih]
    exact this t_id
  have hf_e_right : relComp f e = f := by
    have : ∀ n, relComp (powU n) e = powU n := fun n => by
      induction n with
      | zero => rw [hpowU_zero]; dsimp only [u₀]; rw [relComp_assoc, relComp_assoc, he_idem.2]
      | succ n _ =>
        rw [hpowU_succ, relComp_assoc, show relComp u₀ e = u₀ by
          dsimp only [u₀]; rw [relComp_assoc, relComp_assoc, he_idem.2]]
    exact this t_id
  have hf_min : IsMinIdealIdempotent (flowerAutomaton X) f := by
    refine ⟨⟨hpowU_mem t_id, ht_idem⟩, hpowU_mem t_id, fun n hn => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hu0_min.2 n hn
    cases t_id with
    | zero => exact ⟨x, hx, y, hy, hxy⟩
    | succ t' =>
      refine ⟨x, hx, relComp y (powU t'), transMonoid_mul_mem _ hy (hpowU_mem t'), ?_⟩
      change relComp x (relComp n (relComp y (powU t'))) = powU (t' + 1)
      rw [← relComp_assoc n y, ← relComp_assoc x (relComp n y), hxy, ← hpowU_zero,
        hpowU_add 0 t', show 0 + t' + 1 = t' + 1 by omega]
  obtain ⟨w_f, hw_f⟩ := hf_min.1.1
  have hpowU_ne : ∀ n, ∃ q r : FlowerState X, powU n q r := fun n => by
    obtain ⟨w, hw⟩ := hpowU_mem n
    obtain ⟨p, q, hstar⟩ := isComplete_of_isMaximalCode hmax w
    have hpath := (flowerAutomaton_recognizes hcode.1 (p ++ w ++ q)).mpr hstar
    rw [wordRel_append, wordRel_append] at hpath
    obtain ⟨r, ⟨s, _, hs⟩, _⟩ := hpath
    exact ⟨s, r, hw ▸ hs⟩
  -- Transport bijection `ψ : FixPts f ≃ Ω` conjugating `localPermSet A f` to `G`!
  obtain ⟨e_f, he_f⟩ := permGroupIso_of_minIdealIdempotents (flowerAutomaton X) hf_min hf₀_min hunamb
  let ψ : FixPts f ≃ Ω := e_f.trans e₀
  have hψ_iff : ∀ g : Perm (FixPts f), ψ.permCongr g ∈ G ↔ g ∈ localPermSet (flowerAutomaton X) f :=
    fun g => by
      have : ψ.permCongr g = e₀.permCongr (e_f.permCongr g) := by
        ext ω; simp [ψ, Equiv.permCongr_apply]
      rw [this, hG_eq, he_f]
  have hf_group := minIdealIdempotent_fMf_group (flowerAutomaton X) hf_min hunamb
  have hf_fix_e : ∀ x : FixPts f, e x.1 x.1 := fun x => by
    obtain ⟨s₁, hxs₁, _⟩ := (show relComp e f x.1 x.1 by rw [hf_e_left]; exact x.2)
    obtain ⟨s₂, _, hs₂x⟩ := (show relComp f e x.1 x.1 by rw [hf_e_right]; exact x.2)
    obtain ⟨p, _, hxp, _⟩ := he_root x.1 s₁ hxs₁
    obtain ⟨_, t, _, htx⟩ := he_root s₂ x.1 hs₂x
    cases hx_val : x.1 with
    | root =>
      rw [show (.root : FlowerState X) = flowerCycleState hm 0 by simp [flowerCycleState]]
      exact he_cyc 0
    | mid u hu i hi0 hlt =>
      rw [hx_val] at hxp htx
      obtain ⟨L₁, pref₁, _, heq1, hpref1⟩ := flower_path_factor (List.replicate t a) (.mid u hu i hi0 hlt) htx
      obtain ⟨suf₂, L₂, _, heq2, hsuf2⟩ := flower_suffix_factor (List.replicate p a) (.mid u hu i hi0 hlt) hxp
      have hu_a : u = List.replicate u.length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
          rw [← List.take_append_drop i u] at hc
          exact (List.mem_append.mp hc).elim
            (fun h1 => List.eq_of_mem_replicate (by rw [heq1]; exact List.mem_append_right _ (hpref1 ▸ h1)))
            (fun h2 => List.eq_of_mem_replicate (by rw [heq2]; exact List.mem_append_left _ (hsuf2 ▸ h2)))⟩
      have hulen : u.length = m := unique_letter_order_of_isCode hcode hm (hu_a ▸ hu)
      have hu_m : u = List.replicate m a := by rw [hu_a, hulen]
      have hival : (i : ZMod m).val = i := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hival_ne : (i : ZMod m).val ≠ 0 := by rw [hival]; omega
      have heq_cyc : FlowerState.mid u hu i hi0 hlt = flowerCycleState hm (i : ZMod m) := by
        rw [flowerCycleState, dite_eq_right hival_ne]
        have hmk : ∀ (u₁ u₂ : List α) (h₁ : u₁ ∈ X) (h₂ : u₂ ∈ X) (i₁ i₂ : ℕ)
            (ha₁ : 0 < i₁) (ha₂ : 0 < i₂) (hb₁ : i₁ < u₁.length) (hb₂ : i₂ < u₂.length),
            u₁ = u₂ → i₁ = i₂ →
            FlowerState.mid u₁ h₁ i₁ ha₁ hb₁ = FlowerState.mid u₂ h₂ i₂ ha₂ hb₂ := by
          rintro u₁ _ h₁ h₂ i₁ _ ha₁ ha₂ hb₁ hb₂ rfl rfl; rfl
        exact hmk u (List.replicate m a) hu hm.2 i (i : ZMod m).val hi0 (Nat.pos_of_ne_zero hival_ne)
          hlt (by rw [List.length_replicate, hival]; omega) hu_m hival.symm
      rw [heq_cyc]; exact he_cyc (i : ZMod m)
  have hpos_ex : ∀ x : FixPts f, ∃ i : ZMod m, x.1 = flowerCycleState hm i :=
    fun x => he_fix x.1 (hf_fix_e x)
  let posF : FixPts f → ZMod m := fun x => Classical.choose (hpos_ex x)
  have hposF : ∀ x : FixPts f, x.1 = flowerCycleState hm (posF x) :=
    fun x => Classical.choose_spec (hpos_ex x)
  -- `FixPts f` is nonempty (from `hpowU_ne t_id` + pigeonhole on `f = f ∘ f`).
  have hFix_ne : Nonempty (FixPts f) := by
    obtain ⟨q₀, r₀, hqr⟩ := hpowU_ne t_id
    have hchain : ∀ (n : ℕ) (x y : FlowerState X), f x y →
        ∃ L : List (FlowerState X), L.length = n + 2 ∧
          L.head? = some x ∧ L.getLast? = some y ∧
          ∀ i : ℕ, (hi : i + 1 < L.length) → f L[i] L[i + 1] := by
      intro n
      induction n with
      | zero =>
        intro x y hxy
        exact ⟨[x, y], rfl, rfl, rfl, fun i hi => by
          have : i = 0 := by simp at hi; omega
          subst this; exact hxy⟩
      | succ n ih =>
        intro x y hxy
        have hcomp : relComp f f x y := by rw [ht_idem]; exact hxy
        obtain ⟨z, hxz, hzy⟩ := hcomp
        obtain ⟨L, hlen, hhd, hlast, hstep⟩ := ih x z hxz
        refine ⟨L ++ [y], by simp [hlen], ?_, by simp, ?_⟩
        · cases L with
          | nil => simp at hlen
          | cons b bs => simpa using hhd
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hstep i hlt
          · have hi_eq : i = L.length - 1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [show i + 1 - L.length = 0 by omega, List.getElem_cons_zero]
            have hlast_val : L[i]'(by omega) = z := by
              have h1 : L.getLast? = some (L[L.length - 1]'(by omega)) := by
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
              rw [hlast] at h1
              simpa [hi_eq] using (Option.some.inj h1).symm
            rw [hlast_val]; exact hzy
    let _ : Fintype (FlowerState X) := Fintype.ofFinite _
    obtain ⟨L, hlen, _, _, hstep⟩ := hchain (Fintype.card (FlowerState X)) q₀ r₀ hqr
    have hlt_card : Fintype.card (FlowerState X) < Fintype.card (Fin L.length) := by simp [hlen]
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin L.length => L[k.val]) hlt_card
    have haux_cyc : ∀ (i' j' : Fin L.length), i'.val < j'.val → L[i'.val] = L[j'.val] → Nonempty (FixPts f) := by
      intro i' j' hlt heq_ij
      have hf_range : ∀ (a b : ℕ), a < b → (ha : a < L.length) → (hb : b < L.length) →
          f (L[a]'ha) (L[b]'hb) := by
        intro a b hab ha
        induction b with
        | zero => omega
        | succ b ihb =>
          intro hb
          by_cases heq : a = b
          · subst heq; exact hstep a hb
          · have : relComp f f (L[a]'ha) (L[b + 1]'hb) :=
              ⟨L[b]'(by omega), ihb (by omega) (by omega), hstep b hb⟩
            rwa [ht_idem] at this
      have hff := hf_range i'.val j'.val hlt i'.isLt j'.isLt
      rw [← heq_ij] at hff
      exact ⟨⟨L[i'.val], hff⟩⟩
    exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
      (fun h => haux_cyc i j h hij) (fun h => haux_cyc j i h hij.symm)
  obtain ⟨x_base⟩ := hFix_ne
  have : Finite (FixPts f) := Subtype.finite
  let _ : Fintype (FixPts f) := Fintype.ofFinite _
  -- Build `R`, `C`, `g_f` on `FixPts f`!
  let R : FixPts f → Finset (ZMod m) := fun x =>
    @Finset.filter (ZMod m) (fun i : ZMod m => f x.1 (flowerCycleState hm (-i))) (Classical.decPred _) Finset.univ
  let C : FixPts f → Finset (ZMod m) := fun y =>
    @Finset.filter (ZMod m) (fun j : ZMod m => f (flowerCycleState hm j) y.1) (Classical.decPred _) Finset.univ
  let g_f : ZMod m → Perm (FixPts f) := fun t =>
    Classical.choose (hf_group.1 (wordRel (flowerAutomaton X) (List.replicate t.val a))
      ⟨List.replicate t.val a, rfl⟩)
  have hg_f_spec : ∀ t : ZMod m,
      InducesFixPerm f (wordRel (flowerAutomaton X) (List.replicate t.val a)) (g_f t) :=
    fun t => Classical.choose_spec (hf_group.1 (wordRel (flowerAutomaton X) (List.replicate t.val a))
      ⟨List.replicate t.val a, rfl⟩)
  have hg_f_mem : ∀ t : ZMod m, g_f t ∈ localPermSet (flowerAutomaton X) f :=
    fun t => ⟨wordRel (flowerAutomaton X) (List.replicate t.val a), ⟨List.replicate t.val a, rfl⟩, hg_f_spec t⟩
  have hmid_cycle : ∀ (t : ZMod m) (x y : FixPts f),
      relComp f (relComp (wordRel (flowerAutomaton X) (List.replicate t.val a)) f) x.1 y.1 ↔
        ∃ i ∈ R x, ∃ j ∈ C y, i + j = t := by
    intro t x y
    constructor
    · intro h
      have h' : relComp (relComp f e) (relComp (wordRel (flowerAutomaton X) (List.replicate t.val a))
          (relComp e f)) x.1 y.1 := by rwa [hf_e_right, hf_e_left]
      obtain ⟨s₁, ⟨s₁', hxs₁', hs₁'⟩, s₂', hs₂', s₂, hs₂, hs₂y⟩ := h'
      have hpath : wordRel (flowerAutomaton X)
          (List.replicate (K * m + t.val + K * m) a) s₁' s₂ := by
        rw [List.replicate_add, List.replicate_add, wordRel_append, wordRel_append]
        exact ⟨s₂', ⟨s₁, hs₁', hs₂'⟩, hs₂⟩
      obtain ⟨k, hsk, hks₂⟩ := he_mid s₁' s₂ t.val hpath
      have hfx : f x.1 (flowerCycleState hm k) := by
        have h' : relComp f e x.1 (flowerCycleState hm k) := ⟨s₁', hxs₁', hsk⟩
        rwa [hf_e_right] at h'
      have hfy : f (flowerCycleState hm (k + (t.val : ZMod m))) y.1 := by
        have h' : relComp e f (flowerCycleState hm (k + (t.val : ZMod m))) y.1 := ⟨s₂, hks₂, hs₂y⟩
        rwa [hf_e_left] at h'
      rw [ZMod.natCast_zmod_val] at hfy
      refine ⟨-k, ?_, k + t, ?_, by ring⟩
      · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]; exact hfx
      · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; exact hfy
    · rintro ⟨i, hi, j, hj, hij⟩
      simp only [R, C, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      refine ⟨flowerCycleState hm (-i), hi, flowerCycleState hm j, ?_, hj⟩
      have hrun := flowerCycleState_run_a hm (-i) t.val
      rw [ZMod.natCast_zmod_val, show -i + t = j by rw [← hij]; ring] at hrun
      exact hrun
  have hRdisj : Pairwise fun x₁ x₂ : FixPts f => Disjoint (R x₁) (R x₂) := by
    intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hj_b : posF x_base ∈ C x_base := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, ← hposF x_base]; exact x_base.2
    let t := i + posF x_base
    have h1 : g_f t x₁ = x_base := (hg_f_spec t x₁ x_base).mp ((hmid_cycle t x₁ x_base).mpr ⟨i, hi₁, posF x_base, hj_b, rfl⟩)
    have h2 : g_f t x₂ = x_base := (hg_f_spec t x₂ x_base).mp ((hmid_cycle t x₂ x_base).mpr ⟨i, hi₂, posF x_base, hj_b, rfl⟩)
    exact hne ((g_f t).injective (h1.trans h2.symm))
  have hCdisj : Pairwise fun y₁ y₂ : FixPts f => Disjoint (C y₁) (C y₂) := by
    intro y₁ y₂ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have hi_b : -posF x_base ∈ R x_base := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg, ← hposF x_base]; exact x_base.2
    let t := -posF x_base + j
    have h1 : g_f t x_base = y₁ := (hg_f_spec t x_base y₁).mp ((hmid_cycle t x_base y₁).mpr ⟨-posF x_base, hi_b, j, hj₁, rfl⟩)
    have h2 : g_f t x_base = y₂ := (hg_f_spec t x_base y₂).mp ((hmid_cycle t x_base y₂).mpr ⟨-posF x_base, hi_b, j, hj₂, rfl⟩)
    exact hne (h1.symm.trans h2)
  have huniq_triple : ∀ (t : ZMod m) (x y : FixPts f) (i₁ i₂ j₁ j₂ : ZMod m),
      i₁ ∈ R x → j₁ ∈ C y → i₁ + j₁ = t →
      i₂ ∈ R x → j₂ ∈ C y → i₂ + j₂ = t →
      i₁ = i₂ ∧ j₁ = j₂ := by
    intro t x y i₁ i₂ j₁ j₂ hi₁ hj₁ hsum₁ hi₂ hj₂ hsum₂
    simp only [R, C, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hj₁ hi₂ hj₂
    have hs₁ : wordRel (flowerAutomaton X) (List.replicate t.val a ++ w_f) (flowerCycleState hm (-i₁)) y.1 := by
      rw [wordRel_append, hw_f]
      exact ⟨flowerCycleState hm j₁, by
        have hr := flowerCycleState_run_a hm (-i₁) t.val
        rwa [ZMod.natCast_zmod_val, show -i₁ + t = j₁ by rw [← hsum₁]; ring] at hr, hj₁⟩
    have hs₂ : wordRel (flowerAutomaton X) (List.replicate t.val a ++ w_f) (flowerCycleState hm (-i₂)) y.1 := by
      rw [wordRel_append, hw_f]
      exact ⟨flowerCycleState hm j₂, by
        have hr := flowerCycleState_run_a hm (-i₂) t.val
        rwa [ZMod.natCast_zmod_val, show -i₂ + t = j₂ by rw [← hsum₂]; ring] at hr, hj₂⟩
    have hi₁' : wordRel (flowerAutomaton X) w_f x.1 (flowerCycleState hm (-i₁)) := by rwa [hw_f]
    have hi₂' : wordRel (flowerAutomaton X) w_f x.1 (flowerCycleState hm (-i₂)) := by rwa [hw_f]
    have hstate_eq : flowerCycleState hm (-i₁) = flowerCycleState hm (-i₂) :=
      hunamb w_f (List.replicate t.val a ++ w_f) x.1 _ _ y.1 hi₁' hs₁ hi₂' hs₂
    have hi_eq : i₁ = i₂ := neg_injective (flowerCycleState_injective hm hstate_eq)
    exact ⟨hi_eq, by rw [hi_eq] at hsum₁; exact add_left_cancel (hsum₁.trans hsum₂.symm)⟩
  -- Assemble `DoubleCyclicFactorization m G` via `ψ : FixPts f ≃ Ω`!
  refine ⟨{
    R := fun x => R (ψ.symm x)
    C := fun y => C (ψ.symm y)
    Rdisj := fun _ _ hne => hRdisj (fun he => hne (ψ.symm.injective he))
    Cdisj := fun _ _ hne => hCdisj (fun he => hne (ψ.symm.injective he))
    pos := fun x => posF (ψ.symm x)
    pos_R := fun x => by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg, ← hposF (ψ.symm x)]
      exact (ψ.symm x).2
    pos_C := fun y => by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, ← hposF (ψ.symm y)]
      exact (ψ.symm y).2
    factorR := fun x t => by
      let x' := ψ.symm x
      let y' := g_f t x'
      obtain ⟨i₀, hi₀, j₀, hj₀, hsum₀⟩ := (hmid_cycle t x' y').mp ((hg_f_spec t x' y').mpr rfl)
      refine ⟨(i₀, j₀), ⟨hi₀, Finset.mem_biUnion.mpr ⟨ψ y', Finset.mem_univ _, by simpa using hj₀⟩, hsum₀⟩, ?_⟩
      rintro ⟨i, j⟩ ⟨hi, hjU, hsum⟩
      obtain ⟨y, _, hj⟩ := Finset.mem_biUnion.mp hjU
      have hgy : g_f t x' = ψ.symm y := (hg_f_spec t x' (ψ.symm y)).mp ((hmid_cycle t x' (ψ.symm y)).mpr ⟨i, hi, j, hj, hsum⟩)
      have hy_eq : ψ.symm y = y' := hgy.symm
      rw [hy_eq] at hj
      obtain ⟨hie, hje⟩ := huniq_triple t x' y' i i₀ j j₀ hi hj hsum hi₀ hj₀ hsum₀
      exact Prod.ext hie hje
    factorC := fun y t => by
      let y' := ψ.symm y
      let x' := (g_f t)⁻¹ y'
      have hgx : g_f t x' = y' := by simp [x']
      obtain ⟨i₀, hi₀, j₀, hj₀, hsum₀⟩ := (hmid_cycle t x' y').mp ((hg_f_spec t x' y').mpr hgx)
      refine ⟨(i₀, j₀), ⟨Finset.mem_biUnion.mpr ⟨ψ x', Finset.mem_univ _, by simpa using hi₀⟩, hj₀, hsum₀⟩, ?_⟩
      rintro ⟨i, j⟩ ⟨hiU, hj, hsum⟩
      obtain ⟨x, _, hi⟩ := Finset.mem_biUnion.mp hiU
      have hgx' : g_f t (ψ.symm x) = y' := (hg_f_spec t (ψ.symm x) y').mp ((hmid_cycle t (ψ.symm x) y').mpr ⟨i, hi, j, hj, hsum⟩)
      have hx_eq : ψ.symm x = x' := (g_f t).injective (hgx'.trans hgx.symm)
      rw [hx_eq] at hi
      obtain ⟨hie, hje⟩ := huniq_triple t x' y' i i₀ j j₀ hi hj hsum hi₀ hj₀ hsum₀
      exact Prod.ext hie hje
    g := fun t => ψ.permCongr (g_f t)
    g_mem := fun t => (hψ_iff (g_f t)).mpr (hg_f_mem t)
    g_spec := fun t x y => by
      have : ψ.permCongr (g_f t) x = y ↔ g_f t (ψ.symm x) = ψ.symm y := by
        simp [Equiv.permCongr_apply, Equiv.eq_symm_apply]
      rw [this, ← hg_f_spec t (ψ.symm x) (ψ.symm y), hmid_cycle]
  }⟩

/-- **§8.1 Lower bound for arbitrary finite maximal codes**: For any finite maximal code `X`
whose Suschkewitch group `G ≤ Perm Ω` has no full cycle, every letter `a` of order `m`
satisfies `2 * |Ω| ≤ m`. -/
theorem finite_code_letter_order_ge_two_mul_degree {α Ω : Type*}
    [DecidableEq α] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {a : α} {m : ℕ} (hm : IsLetterOrder X a m)
    {G : Subgroup (Perm Ω)} (hG : IsCodeGroupOf X G)
    (hno : ¬ HasFullCycle G) :
    2 * Fintype.card Ω ≤ m := by
  have : NeZero m := ⟨hm.1.ne'⟩
  obtain ⟨F⟩ := flower_doubleCyclicFactorization hfin hmax hm hG
  exact F.two_mul_card_le hno

/-- **§9 Prime quotient implies Condition (4) for arbitrary finite maximal codes**:
If `X` is a finite maximal code with group `G ≤ Perm Ω` and some letter `a` has order `m`
with `m / |Ω|` prime, then `G` satisfies Condition (4). -/
theorem finite_code_prime_quot_satisfiesCond4 {α Ω : Type*}
    [DecidableEq α] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {X : Set (List α)} (hfin : X.Finite) (hmax : IsMaximalCode X)
    {a : α} {m : ℕ} (hm : IsLetterOrder X a m)
    {G : Subgroup (Perm Ω)} (hG : IsCodeGroupOf X G)
    (hprime : (m / Fintype.card Ω).Prime) :
    SatisfiesCond4 G := by
  have : NeZero m := ⟨hm.1.ne'⟩
  obtain ⟨F⟩ := flower_doubleCyclicFactorization hfin hmax hm hG
  exact F.satisfiesCond4_of_prime_quot hprime

/-- **Bridge between deterministic literal automata and Suschkewitch groups (§§2–3)**:
For any accessible, eventually-returning complete DFA `M` over a finite nonempty alphabet `α`
and finite state set `Q`, and any minimal image `D` of `M`, the minimal-image permutation group
`dfaGroup M D hD` is permutationally isomorphic to the Suschkewitch group of the finite maximal
prefix code `firstReturns M`. -/
theorem isCodeGroupOf_firstReturns {α Q : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype Q] [DecidableEq Q] (M : CompleteDFA α Q)
    (_hacc : IsAccessible M) (hret : EventuallyReturns M)
    {D : Finset Q} (hD : IsMinImage M D) :
    IsCodeGroupOf (firstReturns M) (dfaGroup M D hD) := by
  classical
  let X : Set (List α) := firstReturns M
  have hX_fmp : IsFiniteMaximalPrefixCode X := (firstReturns_isFiniteMaximalPrefixCode M hret).1
  have hX_code : IsCode X := isCode_of_isPrefixCode hX_fmp.2.1
  have hunamb : IsUnambiguous (flowerAutomaton X) := flowerAutomaton_unambiguous hX_code
  have hQ_fin : Finite (FlowerState X) := by
    let maxL := hX_fmp.1.toFinset.sup List.length
    let emb : FlowerState X → Option ({u : List α // u ∈ hX_fmp.1.toFinset} × Fin (maxL + 1)) := fun s =>
      match s with
      | .root => none
      | .mid u hu i _ hlt => some (⟨u, hX_fmp.1.mem_toFinset.mpr hu⟩,
          ⟨i, by
            have := Finset.le_sup (f := List.length) (hX_fmp.1.mem_toFinset.mpr hu)
            omega⟩)
    have hinj : Function.Injective emb := by
      intro s₁ s₂ he
      cases s₁ <;> cases s₂ <;> simp [emb] at he
      · rfl
      · rcases he with ⟨rfl, rfl⟩; rfl
    exact Finite.of_injective emb hinj
  let _ : Fintype (FlowerState X) := Fintype.ofFinite _
  -- Projection `π : FlowerState X → Q` sending `.root ↦ M.root` and `.mid u _ i ↦ M.run M.root (u.take i)`.
  let π : FlowerState X → Q := fun s =>
    match s with
    | .root => M.root
    | .mid u _ i _ _ => M.run M.root (u.take i)
  have hπ_step : ∀ (a : α) (s t : FlowerState X),
      (flowerAutomaton X).step a s t → M.step (π s) a = π t := by
    intro a s t h
    cases s with
    | root =>
      cases t with
      | root =>
        change [a] ∈ X at h
        exact h.2.1
      | mid u hu i hi0 hlt =>
        rcases h with ⟨h0, hi1, ha⟩
        dsimp [π]; subst hi1
        have htake : u.take 1 = [a] := by
          cases u with
          | nil => simp at hlt
          | cons b bs =>
            simp only [List.get_eq_getElem, List.getElem_cons_zero] at ha
            simp [ha]
        rw [htake]; rfl
    | mid u hu i hi0 hlt =>
      cases t with
      | root =>
        rcases h with ⟨hlen, ha⟩
        dsimp [π]
        have hlast : u = u.take i ++ [a] := by
          have := List.take_append_drop i u
          have hd : u.drop i = [u[i]'hlt] := by
            rw [List.drop_eq_getElem_cons hlt, List.drop_eq_nil_of_le (by omega)]
          rw [hd, show u[i] = a from by simpa [List.get_eq_getElem] using ha] at this; exact this.symm
        calc M.step (M.run M.root (u.take i)) a
            = M.run M.root (u.take i ++ [a]) := (M.run_snoc M.root (u.take i) a).symm
          _ = M.run M.root u := by rw [← hlast]
          _ = M.root := hu.2.1
      | mid v hv j hj0 hlt' =>
        rcases h with ⟨rfl, rfl, ha⟩
        dsimp [π]
        have htake : u.take (i + 1) = u.take i ++ [a] := by
          rw [List.take_succ_eq_append_getElem hlt, show u[i] = a from by simpa [List.get_eq_getElem] using ha]
        rw [htake, M.run_snoc]
  have hπ_word : ∀ (w : List α) (s t : FlowerState X),
      wordRel (flowerAutomaton X) w s t → M.run (π s) w = π t := by
    intro w; induction w with
    | nil => intro s t h; subst h; rfl
    | cons a w ih =>
      rintro s t ⟨m, hsm, hmt⟩
      change M.run (M.step (π s) a) w = π t
      rw [hπ_step a s m hsm]; exact ih m t hmt
  have hπ_root_iff : ∀ s : FlowerState X, π s = M.root ↔ s = .root := by
    intro s; cases s with
    | root => simp [π]
    | mid u hu i hi0 hlt =>
      simp only [π, reduceCtorEq, iff_false]
      intro hrun
      have hne_nil : u.take i ≠ [] := fun h0 => by
        have := congrArg List.length h0; rw [List.length_take_of_le hlt.le] at this; simp at this; omega
      have hne_u : u.take i ≠ u := fun he => by
        have := congrArg List.length he; rw [List.length_take_of_le hlt.le] at this; omega
      exact hu.2.2 (u.take i) hne_nil (List.take_prefix i u) hne_u hrun
  -- Every word `w` with `M.run M.root w = M.root` belongs to `X*`, hence loops `.root → .root` in `flowerAutomaton X`.
  have hroot_loop : ∀ (w : List α), M.run M.root w = M.root →
      wordRel (flowerAutomaton X) w .root .root := fun w hw => by
    change wordRel (flowerAutomaton X) w (flowerAutomaton X).root (flowerAutomaton X).root
    rw [flowerAutomaton_recognizes hX_code.1]
    induction hn : w.length using Nat.strongRecOn generalizing w with
    | ind n ih =>
      cases w with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons a rest =>
        have hex : ∃ k : ℕ, 0 < k ∧ k ≤ (a :: rest).length ∧ M.run M.root ((a :: rest).take k) = M.root :=
          ⟨(a :: rest).length, by simp, le_rfl, by simpa using hw⟩
        set k := Nat.find hex with hk_def
        have hk : 0 < k ∧ k ≤ (a :: rest).length ∧ M.run M.root ((a :: rest).take k) = M.root := Nat.find_spec hex
        have hk_le : k ≤ rest.length + 1 := by simpa [List.length_cons] using hk.2.1
        let v := (a :: rest).take k
        let t := (a :: rest).drop k
        have hv_len : v.length = k := by simp [v, List.length_cons, Nat.min_eq_left hk_le]
        have hv_X : v ∈ X := by
          refine ⟨fun h0 => by have := congrArg List.length h0; rw [hv_len] at this; exact absurd this (Nat.ne_of_gt hk.1),
            hk.2.2, fun p hp hpv hne_v hrp => ?_⟩
          have hp_lt : p.length < k := by
            have h1 := hpv.length_le
            have h2 : p.length ≠ v.length := fun he => by
              obtain ⟨s, hs⟩ := hpv
              have hs0 : s.length = 0 := by have := congrArg List.length hs; simp at this; omega
              rw [List.eq_nil_of_length_eq_zero hs0, List.append_nil] at hs; exact hne_v hs
            omega
          have hp_eq : p = (a :: rest).take p.length := by
            obtain ⟨s, hs⟩ := hpv
            apply List.ext_getElem (by simp [List.length_cons]; omega)
            intro i hi1 hi2
            rw [List.getElem_take]
            have := congrArg (fun z : List α => z[i]?) hs
            rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
              List.getElem?_eq_getElem (by rw [hv_len]; omega)] at this
            have h2 := Option.some.inj this
            rw [List.getElem_append_left hi1, List.getElem_take] at h2
            exact h2
          rw [hp_eq] at hrp
          exact Nat.find_min hex hp_lt ⟨List.length_pos_of_ne_nil hp, by omega, hrp⟩
        have ht_ret : M.run M.root t = M.root := by
          have := List.take_append_drop k (a :: rest)
          rw [← this, M.run_append, hk.2.2] at hw; exact hw
        obtain ⟨L, hLX, hLf⟩ := ih t.length (by rw [← hn]; simp [t]; omega) t ht_ret rfl
        refine ⟨v :: L, fun y hy => ?_, by simp [hLf, v, t]⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv_X
        · exact hLX y hy
  -- Helper: from any nonempty `suff` starting at `M.root` without returning to `M.root`, extend to a codeword `u ∈ X`.
  have hroot_to_mid : ∀ (w : List α) (s : FlowerState X),
      (∀ p : List α, p ≠ [] → p <+: w → M.run M.root p ≠ M.root) →
      (hwne : w ≠ []) → ∃ (u : List α) (hu : u ∈ X) (hlt : w.length < u.length),
        wordRel (flowerAutomaton X) w .root (.mid u hu w.length (List.length_pos_of_ne_nil hwne) hlt) ∧
        u.take w.length = w := by
    intro w _ hno hwne
    obtain ⟨N, hN⟩ := hret
    obtain ⟨a₀⟩ := ‹Nonempty α›
    obtain ⟨t, ht_ne, _, ht_ret⟩ := hN (M.run M.root w) (List.replicate N a₀) (by simp)
    -- Take the shortest nonempty prefix `t₁` of `t` such that `w ++ t₁` hits `M.root`.
    have hex : ∃ k : ℕ, 0 < k ∧ k ≤ t.length ∧ M.run M.root (w ++ t.take k) = M.root :=
      ⟨t.length, List.length_pos_of_ne_nil ht_ne, le_rfl, by simpa [M.run_append] using ht_ret⟩
    set k := Nat.find hex with hk_def
    have hk := Nat.find_spec hex
    let u := w ++ t.take k
    have hlt : w.length < u.length := by
      simp [u]; exact ⟨hk.1, List.length_pos_of_ne_nil ht_ne⟩
    have hu_X : u ∈ X := by
      refine ⟨by intro h0; have := congrArg List.length h0; simp only [List.length_nil] at this; omega,
        hk.2.2, fun p hp hpu hne_u hrp => ?_⟩
      by_cases hpw : p.length ≤ w.length
      · have : p <+: w := by
          obtain ⟨s, hs⟩ := hpu
          refine ⟨w.drop p.length, List.ext_getElem (by rw [List.length_append, List.length_drop]; omega) fun i hi1 hi2 => ?_⟩
          by_cases hip : i < p.length
          · rw [List.getElem_append_left hip]
            have := congrArg (fun z : List α => z[i]?) hs
            rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
              List.getElem?_eq_getElem (by rw [List.length_append]; omega)] at this
            have h2 := Option.some.inj this
            rw [List.getElem_append_left hip, List.getElem_append_left hi2] at h2; exact h2
          · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
        exact hno p hp this hrp
      · push Not at hpw
        let j := p.length - w.length
        have hj_pos : 0 < j := by omega
        have hj_lt : j < k := by
          have h1 := hpu.length_le
          have h2 : u.length = w.length + k := by
            simp only [u, List.length_append, List.length_take_of_le (hk_def ▸ hk.2.1)]
          have h3 : p.length ≠ u.length := fun he => by
            obtain ⟨s, hs⟩ := hpu
            have hs0 : s.length = 0 := by have := congrArg List.length hs; simp at this; omega
            rw [List.eq_nil_of_length_eq_zero hs0, List.append_nil] at hs; exact hne_u hs
          omega
        have hp_eq : p = w ++ t.take j := by
          obtain ⟨s, hs⟩ := hpu
          apply List.ext_getElem (by simp [j, Nat.min_eq_left (by omega : j ≤ t.length)]; omega)
          intro i hi1 hi2
          have := congrArg (fun z : List α => z[i]?) hs
          rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by rw [List.length_append, List.length_take]; omega)] at this
          have h2 := Option.some.inj this
          rw [List.getElem_append_left hi1] at h2
          rw [h2]
          by_cases hiw : i < w.length
          · rw [List.getElem_append_left hiw, List.getElem_append_left hiw]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_take, List.getElem_take]
        rw [hp_eq] at hrp
        exact Nat.find_min hex hj_lt ⟨hj_pos, by omega, hrp⟩
    refine ⟨u, hu_X, hlt, ?_, by simp [u]⟩
    have := flower_root_to_mid u hu_X w.length (List.length_pos_of_ne_nil hwne) hlt
    simpa [u] using this
  -- Build a minimal-ideal idempotent `f` of `flowerAutomaton X` whose word `w_f` is idempotent on `Q`
  -- with image `D'` of size `|D|` and length `≥ N`!
  -- Helper: from any mid-state `.mid u hu i _ _`, reading `u.drop i` reaches `.root`.
  have hmid_to_root : ∀ (u : List α) (hu : u ∈ X) (i : ℕ) (hi0 : 0 < i) (hlt : i < u.length),
      wordRel (flowerAutomaton X) (u.drop i) (.mid u hu i hi0 hlt) .root := by
    intro u hu i hi0 hlt
    have hstep : ∀ (d j : ℕ) (hj0 : 0 < j) (hjlt : j < u.length), u.length - j = d →
        wordRel (flowerAutomaton X) (u.drop j) (.mid u hu j hj0 hjlt) .root := by
      intro d
      induction d with
      | zero => intro j _ hjlt hd; omega
      | succ d ih =>
        intro j hj0 hjlt hd
        rw [List.drop_eq_getElem_cons hjlt]
        by_cases hlast : j + 1 = u.length
        · have hnil : u.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil]
          exact ⟨.root, ⟨hlast, rfl⟩, rfl⟩
        · have hlt1 : j + 1 < u.length := by omega
          exact ⟨.mid u hu (j + 1) (by omega) hlt1, ⟨rfl, rfl, rfl⟩, ih (j + 1) (by omega) hlt1 (by omega)⟩
    exact hstep (u.length - i) i hi0 hlt rfl
  -- Build a minimal-ideal idempotent `f` represented by `w_f` with `w_f.length ≥ N`,
  -- `dfaImage M univ w_f = D`, and `M.run · w_f` idempotent on `Q`.
  obtain ⟨N, hN⟩ := hret
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨w_D, hw_D⟩ := hD.1
  obtain ⟨f₀, hf₀_min⟩ := exists_minIdealIdempotent (flowerAutomaton X)
  obtain ⟨w_f0, hw_f0⟩ := hf₀_min.1.1
  let w_pad : List α := List.replicate (max N 1) a₀
  let w_base : List α := w_f0 ++ w_pad ++ w_D
  let f_base : FlowerState X → FlowerState X → Prop := wordRel (flowerAutomaton X) w_base
  have hf_base_mem : f_base ∈ transMonoid (flowerAutomaton X) := ⟨w_base, rfl⟩
  have hbase_len : max N 1 ≤ w_base.length := by simp [w_base, w_pad]; omega
  -- Simultaneously take a common idempotent power `k ≥ 1` of `f_base` and `M.run · w_base`.
  let wPow : ℕ → List α := fun n => (List.replicate (n + 1) w_base).flatten
  have hwPow_succ : ∀ n, wPow (n + 1) = wPow n ++ w_base := fun n => by
    simp [wPow, List.replicate_succ', List.flatten_append]
  have hwPow_add : ∀ n₁ n₂, wPow (n₁ + n₂ + 1) = wPow n₁ ++ wPow n₂ := fun n₁ n₂ => by
    induction n₂ with
    | zero => simpa [wPow] using hwPow_succ n₁
    | succ n₂ ih =>
      rw [show n₁ + (n₂ + 1) + 1 = (n₁ + n₂ + 1) + 1 by omega, hwPow_succ, ih, hwPow_succ,
        List.append_assoc]
  let pairFn : ℕ → (transMonoid (flowerAutomaton X)) × (Q → Q) :=
    fun n => (⟨wordRel (flowerAutomaton X) (wPow n), ⟨wPow n, rfl⟩⟩, fun q => M.run q (wPow n))
  have hpair_fin : Finite ((transMonoid (flowerAutomaton X)) × (Q → Q)) := by
    have : Finite (transMonoid (flowerAutomaton X)) := (transMonoid_finite _).to_subtype
    infer_instance
  obtain ⟨k₁, k₂, hlt_k, heq_k⟩ : ∃ i j : ℕ, i < j ∧ pairFn i = pairFn j := by
    have hnot : ¬ Function.Injective pairFn := not_injective_infinite_finite pairFn
    unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨i, j, he, hne⟩ := hnot
    exact (lt_or_gt_of_ne hne).elim (fun h => ⟨i, j, h, he⟩) (fun h => ⟨j, i, h, he.symm⟩)
  let step := k₂ - k₁
  have hstep_pos : 0 < step := by omega
  have hpair_per : ∀ m ≥ k₁, pairFn (m + step) = pairFn m := fun m hm => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
    cases c with
    | zero =>
      rw [Nat.add_zero, show k₁ + step = k₂ by omega]; exact heq_k.symm
    | succ c =>
      have hrel : wordRel (flowerAutomaton X) (wPow (k₁ + (c + 1) + step)) =
          wordRel (flowerAutomaton X) (wPow (k₁ + (c + 1))) := by
        rw [show k₁ + (c + 1) + step = c + (k₁ + step) + 1 by omega,
            show k₁ + (c + 1) = c + k₁ + 1 by omega,
            hwPow_add, hwPow_add, wordRel_append, wordRel_append,
            show k₁ + step = k₂ by omega]
        exact congrArg (fun p => relComp (wordRel (flowerAutomaton X) (wPow c)) p.1.1) heq_k.symm
      have hrun : (fun q => M.run q (wPow (k₁ + (c + 1) + step))) =
          (fun q => M.run q (wPow (k₁ + (c + 1)))) := by
        funext q
        rw [show k₁ + (c + 1) + step = c + (k₁ + step) + 1 by omega,
            show k₁ + (c + 1) = c + k₁ + 1 by omega,
            hwPow_add, hwPow_add, M.run_append, M.run_append,
            show k₁ + step = k₂ by omega]
        exact congrFun (congrArg Prod.snd heq_k.symm) (M.run q (wPow c))
      exact Prod.ext (Subtype.ext hrel) hrun
  let t_id := k₁ * step + (step - 1)
  let w_f : List α := wPow t_id
  let f : FlowerState X → FlowerState X → Prop := wordRel (flowerAutomaton X) w_f
  have hpair_iter : ∀ c : ℕ, pairFn (t_id + c * step) = pairFn t_id := fun c => by
    induction c with
    | zero => simp
    | succ c ih =>
      have hge : k₁ ≤ t_id + c * step := by
        have := Nat.le_mul_of_pos_right k₁ hstep_pos; omega
      rw [show t_id + (c + 1) * step = (t_id + c * step) + step by ring, hpair_per _ hge, ih]
  have htid_eq : t_id + t_id + 1 = t_id + (k₁ + 1) * step := by
    dsimp [t_id]; have := hstep_pos; zify [this]; ring
  have hf_idem : relComp f f = f := by
    change relComp (wordRel (flowerAutomaton X) (wPow t_id)) (wordRel (flowerAutomaton X) (wPow t_id)) =
      wordRel (flowerAutomaton X) (wPow t_id)
    rw [← wordRel_append, ← hwPow_add, htid_eq]
    exact congrArg (fun p => p.1.1) (hpair_iter (k₁ + 1))
  have hM_idem : ∀ q : Q, M.run (M.run q w_f) w_f = M.run q w_f := fun q => by
    rw [← M.run_append]
    change M.run q (wPow t_id ++ wPow t_id) = M.run q (wPow t_id)
    rw [← hwPow_add, htid_eq]
    exact congrFun (congrArg Prod.snd (hpair_iter (k₁ + 1))) q
  have hf_mem : f ∈ transMonoid (flowerAutomaton X) := ⟨w_f, rfl⟩
  have hf_min : IsMinIdealIdempotent (flowerAutomaton X) f := by
    refine ⟨⟨hf_mem, hf_idem⟩, hf_mem, fun n hn => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hf₀_min.2.2 n hn
    have hw_f_head : w_f = w_f0 ++ (w_pad ++ w_D ++ (List.replicate t_id w_base).flatten) := by
      simp [w_f, wPow, List.replicate_succ, w_base, List.append_assoc]
    let tailRel := wordRel (flowerAutomaton X) (w_pad ++ w_D ++ (List.replicate t_id w_base).flatten)
    have hf_split : f = relComp f₀ tailRel := by
      dsimp only [f, tailRel]; rw [hw_f_head, wordRel_append, hw_f0]
    refine ⟨x, hx, relComp y tailRel, transMonoid_mul_mem _ hy ⟨_, rfl⟩, ?_⟩
    rw [hf_split, ← hxy, relComp_assoc, relComp_assoc]
  have hw_f_len : N ≤ w_f.length := by
    have : w_base.length ≤ w_f.length := by
      simp [w_f, wPow, List.replicate_succ]
    omega
  -- `dfaImage M univ w_f = D`, and every `q ∈ D` is fixed by `w_f`.
  have hD_img : dfaImage M Finset.univ w_f = D := by
    have hsub : dfaImage M Finset.univ w_f ⊆ D := by
      intro q hq
      obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.mp hq
      have hwf_tail : w_f = (List.replicate t_id w_base).flatten ++ (w_f0 ++ w_pad) ++ w_D := by
        simp [w_f, wPow, List.replicate_succ', w_base, List.append_assoc]
      rw [hwf_tail, M.run_append, ← hw_D]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub (hD.2 w_f)
  have hD_fix : ∀ q ∈ D, M.run q w_f = q := fun q hq => by
    rw [← hD_img] at hq
    obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.mp hq
    exact hM_idem q₀
  -- On `FixPts f`, `f x y → x = y` (by unambiguity and idempotence: `x --wf--> x --wf--> y` and `x --wf--> y --wf--> y`).
  have hf_diag : ∀ x y : FlowerState X, f x x → f y y → f x y → x = y := fun x y hx hy hxy =>
    hunamb w_f w_f x x y y hx hxy hxy hy
  -- Construct bijection `e : FixPts f ≃ {q // q ∈ D}` via `π`.
  have hmaps : ∀ s : FixPts f, π s.1 ∈ D := fun s => by
    have hrun : M.run (π s.1) w_f = π s.1 := hπ_word w_f s.1 s.1 s.2
    rw [← hD_img]
    exact Finset.mem_image.mpr ⟨π s.1, Finset.mem_univ _, hrun⟩
  have hinj : Function.Injective (fun s : FixPts f => (⟨π s.1, hmaps s⟩ : {q // q ∈ D})) := by
    rintro s₁ s₂ he
    have hπeq : π s₁.1 = π s₂.1 := congrArg Subtype.val he
    obtain ⟨p, _, hp_pref, hp_ret⟩ := hN (π s₁.1) w_f hw_f_len
    obtain ⟨r, hpr⟩ := hp_pref
    have hs₁_split : ∃ m₁, wordRel (flowerAutomaton X) p s₁.1 m₁ ∧ wordRel (flowerAutomaton X) r m₁ s₁.1 := by
      have h := s₁.2; change wordRel (flowerAutomaton X) w_f s₁.1 s₁.1 at h
      rw [← hpr, wordRel_append] at h; exact h
    obtain ⟨m₁, hm₁a, hm₁b⟩ := hs₁_split
    have hm₁_root : m₁ = .root := (hπ_root_iff m₁).mp (by rw [← hπ_word p s₁.1 m₁ hm₁a, hp_ret])
    have hs₂_split : ∃ m₂, wordRel (flowerAutomaton X) p s₂.1 m₂ ∧ wordRel (flowerAutomaton X) r m₂ s₂.1 := by
      have h := s₂.2; change wordRel (flowerAutomaton X) w_f s₂.1 s₂.1 at h
      rw [← hpr, wordRel_append] at h; exact h
    obtain ⟨m₂, hm₂a, _⟩ := hs₂_split
    have hm₂_root : m₂ = .root := (hπ_root_iff m₂).mp (by rw [← hπ_word p s₂.1 m₂ hm₂a, ← hπeq, hp_ret])
    have hf21 : f s₂.1 s₁.1 := by
      change wordRel (flowerAutomaton X) w_f s₂.1 s₁.1
      rw [← hpr, wordRel_append]
      exact ⟨.root, hm₂_root ▸ hm₂a, hm₁_root ▸ hm₁b⟩
    exact Subtype.ext (hf_diag s₂.1 s₁.1 s₂.2 s₁.2 hf21).symm
  have hsurj : Function.Surjective (fun s : FixPts f => (⟨π s.1, hmaps s⟩ : {q // q ∈ D})) := by
    rintro ⟨q, hq⟩
    have hq_fix : M.run q w_f = q := hD_fix q hq
    obtain ⟨p₁, hp₁_ne, hp₁_pref, hp₁_ret⟩ := hN q w_f hw_f_len
    obtain ⟨r, hp₁r⟩ := hp₁_pref
    -- Find largest index `j ≤ r.length` with `M.run M.root (r.take j) = M.root`.
    let S_j : Finset ℕ := (Finset.range (r.length + 1)).filter (fun j => M.run M.root (r.take j) = M.root)
    have hS_j_ne : S_j.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, rfl⟩⟩
    let j := S_j.max' hS_j_ne
    have hj_mem : j ∈ S_j := Finset.max'_mem S_j hS_j_ne
    have hj_le : j ≤ r.length := by have := (Finset.mem_filter.mp hj_mem).1; simp at this; omega
    have hj_ret : M.run M.root (r.take j) = M.root := (Finset.mem_filter.mp hj_mem).2
    let r_pref := r.take j
    let r_suff := r.drop j
    have hr_split : r_pref ++ r_suff = r := List.take_append_drop j r
    have hrsuff_to_q : M.run M.root r_suff = q := by
      have : M.run q (p₁ ++ (r_pref ++ r_suff)) = q := by rwa [hr_split, hp₁r]
      rw [M.run_append, M.run_append, hp₁_ret, hj_ret] at this; exact this
    have hrsuff_no_hit : ∀ p : List α, p ≠ [] → p <+: r_suff → M.run M.root p ≠ M.root := by
      intro p hp_ne hp_pref hret_p
      obtain ⟨s, hs⟩ := hp_pref
      have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
      have hp_le : p.length ≤ r_suff.length := by have := congrArg List.length hs; simp at this; omega
      have htake_eq : r.take (j + p.length) = r_pref ++ p := by
        have hlen_s : r_suff.length = r.length - j := List.length_drop
        have hlen_p : r_pref.length = j := List.length_take_of_le hj_le
        have hjp_le : j + p.length ≤ r.length := by omega
        apply List.ext_getElem
        · rw [List.length_take_of_le hjp_le, List.length_append, hlen_p]
        · intro i hi1 hi2
          rw [List.getElem_take]
          by_cases hij : i < j
          · rw [List.getElem_append_left (by omega), List.getElem_take]
          · rw [List.getElem_append_right (by omega)]
            have hi_r : i - r_pref.length < p.length := by
              rw [List.length_append, hlen_p] at hi2; omega
            have hgi := congrArg (fun z : List α => z[i - r_pref.length]?) hs
            rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
                List.getElem?_eq_getElem (by omega)] at hgi
            have := Option.some.inj hgi
            rw [List.getElem_append_left hi_r, List.getElem_drop] at this
            rw [this]; congr 1; omega
      have hjp_mem : j + p.length ∈ S_j := by
        refine Finset.mem_filter.mpr ⟨by simp [r_suff] at hp_le ⊢; omega, ?_⟩
        rw [htake_eq, M.run_append, hj_ret, hret_p]
      have hle_max : j + p.length ≤ j := Finset.le_max' S_j (j + p.length) hjp_mem
      omega
    by_cases hrsuff_nil : r_suff = []
    · have hq_root : q = M.root := by rw [← hrsuff_to_q, hrsuff_nil]; rfl
      have hwf_root : M.run M.root w_f = M.root := by rwa [← hq_root]
      exact ⟨⟨.root, hroot_loop w_f hwf_root⟩, Subtype.ext hq_root.symm⟩
    · -- Split `v := p₁ ++ r_pref` at its first nonempty return to `M.root`.
      let v := p₁ ++ r_pref
      have hv_ret : M.run q v = M.root := by rw [show v = p₁ ++ r_pref from rfl, M.run_append, hp₁_ret, hj_ret]
      have hex_v : ∃ k : ℕ, 0 < k ∧ k ≤ v.length ∧ M.run q (v.take k) = M.root :=
        ⟨p₁.length, List.length_pos_of_ne_nil hp₁_ne, by simp [v], by
          rw [show v.take p₁.length = p₁ by simp [v]]; exact hp₁_ret⟩
      let k₀ := Nat.find hex_v
      have hk₀ := Nat.find_spec hex_v
      let v₁ := v.take k₀
      let v₂ := v.drop k₀
      have hv_split : v₁ ++ v₂ = v := List.take_append_drop k₀ v
      have hwf_v : w_f = v₁ ++ v₂ ++ r_suff := by
        rw [hv_split]; dsimp [v]; rw [List.append_assoc, hr_split, hp₁r]
      have hv₁_len : v₁.length = k₀ := List.length_take_of_le hk₀.2.1
      have hv₁_ne : v₁ ≠ [] := fun h0 => by
        have := congrArg List.length h0; rw [hv₁_len, List.length_nil] at this; exact absurd this (Nat.ne_of_gt hk₀.1)
      have hv₂_ret : M.run M.root v₂ = M.root := by
        have h := hv_ret; rw [← hv_split, M.run_append, hk₀.2.2] at h; exact h
      let u := r_suff ++ v₁
      have hu_X : u ∈ X := by
        refine ⟨fun h0 => hrsuff_nil (List.append_eq_nil_iff.mp h0).1,
          by rw [M.run_append, hrsuff_to_q, hk₀.2.2], fun p hp_ne hp_pref hne_u hret_p => ?_⟩
        by_cases hlen : p.length ≤ r_suff.length
        · have : p <+: r_suff := by
            obtain ⟨s, hs⟩ := hp_pref
            refine ⟨r_suff.drop p.length, List.ext_getElem (by rw [List.length_append, List.length_drop]; omega) fun i hi1 hi2 => ?_⟩
            by_cases hip : i < p.length
            · rw [List.getElem_append_left hip]
              have hgi := congrArg (fun z : List α => z[i]?) hs
              rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
                  List.getElem?_eq_getElem (by rw [List.length_append]; omega)] at hgi
              have := Option.some.inj hgi
              rw [List.getElem_append_left hip, List.getElem_append_left hi2] at this; exact this
            · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
          exact hrsuff_no_hit p hp_ne this hret_p
        · push Not at hlen
          let m := p.length - r_suff.length
          have hm_pos : 0 < m := by omega
          have hu_len : u.length = r_suff.length + v₁.length := List.length_append
          have hm_lt : m < k₀ := by
            have h1 := hp_pref.length_le
            have h2 : p.length ≠ u.length := fun he => by
              obtain ⟨s, hs⟩ := hp_pref
              have hs0 : s.length = 0 := by have := congrArg List.length hs; rw [List.length_append] at this; omega
              rw [List.eq_nil_of_length_eq_zero hs0, List.append_nil] at hs; exact hne_u hs
            omega
          have hp_eq : p = r_suff ++ v.take m := by
            obtain ⟨s, hs⟩ := hp_pref
            apply List.ext_getElem (by simp [m, Nat.min_eq_left (by omega : m ≤ v.length)]; omega)
            intro i hi1 hi2
            have hgi := congrArg (fun z : List α => z[i]?) hs
            rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
                List.getElem?_eq_getElem (by dsimp [u]; rw [List.length_append]; omega)] at hgi
            have h2 := Option.some.inj hgi
            rw [List.getElem_append_left hi1] at h2; rw [h2]
            by_cases hir : i < r_suff.length
            · rw [List.getElem_append_left hir, List.getElem_append_left hir]
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                  List.getElem_take, List.getElem_take]
          rw [hp_eq, M.run_append, hrsuff_to_q] at hret_p
          exact Nat.find_min hex_v hm_lt ⟨hm_pos, by omega, hret_p⟩
      have hlt_u : r_suff.length < u.length := by
        dsimp [u]; rw [List.length_append]; have := List.length_pos_of_ne_nil hv₁_ne; omega
      let s_q : FlowerState X := .mid u hu_X r_suff.length (List.length_pos_of_ne_nil hrsuff_nil) hlt_u
      have hs_q_fix : f s_q s_q := by
        change wordRel (flowerAutomaton X) w_f s_q s_q
        rw [hwf_v, wordRel_append, wordRel_append]
        have h1 : wordRel (flowerAutomaton X) v₁ s_q .root := by
          have hd : u.drop r_suff.length = v₁ := by simp [u]
          exact hd ▸ hmid_to_root u hu_X r_suff.length (List.length_pos_of_ne_nil hrsuff_nil) hlt_u
        have h2 : wordRel (flowerAutomaton X) v₂ .root .root := hroot_loop v₂ hv₂_ret
        have h3 : wordRel (flowerAutomaton X) r_suff .root s_q := by
          have ht : u.take r_suff.length = r_suff := by simp [u]
          exact ht ▸ flower_root_to_mid u hu_X r_suff.length (List.length_pos_of_ne_nil hrsuff_nil) hlt_u
        exact ⟨.root, ⟨.root, h1, h2⟩, h3⟩
      refine ⟨⟨s_q, hs_q_fix⟩, Subtype.ext ?_⟩
      change M.run M.root (u.take r_suff.length) = q
      rw [show u.take r_suff.length = r_suff by simp [u], hrsuff_to_q]
  let e : FixPts f ≃ {q // q ∈ D} := Equiv.ofBijective (fun s => ⟨π s.1, hmaps s⟩) ⟨hinj, hsurj⟩
  have hgroup := minIdealIdempotent_fMf_group (flowerAutomaton X) hf_min hunamb
  refine ⟨f, e, hf_min, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨g', hg'⟩ := hgroup.1 (wordRel (flowerAutomaton X) w) ⟨w, rfl⟩
    have heq_g : g' = g := by
      apply Equiv.ext; intro s
      have hrun := hπ_word (w_f ++ w ++ w_f) s.1 (g' s).1
        (by
          rw [wordRel_append, wordRel_append, relComp_assoc]
          exact (hg' s (g' s)).mpr rfl)
      have hπ1 : π s.1 = (e s).1 := rfl
      have hπ2 : π (g' s).1 = (e (g' s)).1 := rfl
      rw [hπ1, hπ2, M.run_append, M.run_append, hD_fix (e s).1 (e s).2, hw (e s),
        hD_fix (e.permCongr g (e s)).1 (e.permCongr g (e s)).2] at hrun
      have : e (g' s) = e (g s) := Subtype.ext (by simpa [Equiv.permCongr_apply] using hrun.symm)
      exact e.injective this
    exact heq_g ▸ ⟨wordRel (flowerAutomaton X) w, ⟨w, rfl⟩, hg'⟩
  · rintro ⟨m, ⟨w, rfl⟩, hgw⟩
    refine ⟨w_f ++ w ++ w_f, fun q => ?_⟩
    have hrun := hπ_word (w_f ++ w ++ w_f) (e.symm q).1 (g (e.symm q)).1
      (by
        rw [wordRel_append, wordRel_append, relComp_assoc]
        exact (hgw (e.symm q) (g (e.symm q))).mpr rfl)
    have hπ1 : π (e.symm q).1 = q.1 := congrArg Subtype.val (e.apply_symm_apply q)
    have hπ2 : π (g (e.symm q)).1 = (e.permCongr g q).1 := rfl
    rwa [hπ1, hπ2] at hrun

/-- **§3.3 (bifix case)**: For any finite maximal bifix code `X = firstReturns M` of an
eventually-returning complete DFA `M`, every letter order `m` equals the degree `d = |D|`. -/
theorem bifix_letter_order_eq_degree {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hret : EventuallyReturns M)
    (hbifix : IsBifixCode (firstReturns M))
    (b : α) (m : ℕ) (hm : IsLetterOrder (firstReturns M) b m)
    {D : Finset Q} (hD : IsMinImage M D) :
    D.card = m := by
  have hrec : ∀ w : List α, M.run M.root w = M.root ↔ InStar (firstReturns M) w :=
    (firstReturns_isFiniteMaximalPrefixCode M hret).2.2
  have hb_ret : M.run M.root (List.replicate m b) = M.root := hm.2.2.1
  have hb_min : ∀ i : ℕ, 0 < i → i < m → M.run M.root (List.replicate i b) ≠ M.root := fun i hi0 him hri => by
    have hne : List.replicate i b ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    have hpre : List.replicate i b <+: List.replicate m b :=
      ⟨List.replicate (m - i) b, by rw [← List.replicate_add, show i + (m - i) = m by omega]⟩
    have hneq : List.replicate i b ≠ List.replicate m b := by
      intro he; have := congrArg List.length he; simp at this; omega
    exact hm.2.2.2 (List.replicate i b) hne hpre hneq hri
  obtain ⟨N, hN⟩ := hret
  have hb_absorb : ∃ N' : ℕ, ∀ q : Q, ∃ k : ℕ, k ≤ N' ∧ M.run q (List.replicate k b) = M.root :=
    ⟨N, fun q => by
      obtain ⟨v, _, hpre, hv⟩ := hN q (List.replicate N b) (by simp)
      have hv_le : v.length ≤ N := by have h := hpre.length_le; simpa using h
      have hv_rep : v = List.replicate v.length b := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; obtain ⟨t, ht⟩ := hpre
        have h := congrArg (fun z : List α => z[i]?) ht
        rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by simp; omega)] at h
        have h2 := Option.some.inj h
        rw [List.getElem_append_left hi1, List.getElem_replicate] at h2
        simpa [List.getElem_replicate] using h2
      exact ⟨v.length, hv_le, hv_rep ▸ hv⟩⟩
  have hcoacc : ∀ q : Q, ∃ v : List α, M.run q v = M.root := fun q => by
    obtain ⟨v, _, _, hv⟩ := hN q (List.replicate N b) (by simp)
    exact ⟨v, hv⟩
  have hle : D.card ≤ m := by
    let cycSet := (Finset.range m).image fun j => M.run M.root (List.replicate j b)
    have hsub : dfaImage M Finset.univ (List.replicate N b) ⊆ cycSet := by
      intro r hr
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨N', hN'⟩ := hb_absorb
      obtain ⟨v, _, hpre, hv⟩ := hN q (List.replicate N b) (by simp)
      obtain ⟨s, hs⟩ := hpre
      have hs_len : s.length = N - v.length := by have := congrArg List.length hs; simp at this; omega
      have hs_rep : s = List.replicate s.length b := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have h := congrArg (fun z : List α => z[v.length + i]?) hs
        rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
            List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)] at h
        have h2 := Option.some.inj h
        rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_replicate] at h2
        simpa [List.getElem_replicate, Nat.add_sub_cancel_left] using h2
      have hrun_s : M.run q (List.replicate N b) = M.run M.root (List.replicate s.length b) := by
        rw [← hs, M.run_append, hv]
        exact congrArg (M.run M.root) hs_rep
      rw [hrun_s]
      have hmod : ∀ q' r', M.run M.root (List.replicate (m * q' + r') b) =
          M.run M.root (List.replicate r' b) := fun q' r' => by
        induction q' with
        | zero => simp
        | succ q' ih =>
          rw [show m * (q' + 1) + r' = m + (m * q' + r') by ring, List.replicate_add,
            M.run_append, hb_ret, ih]
      have hrm : M.run M.root (List.replicate s.length b) = M.run M.root (List.replicate (s.length % m) b) := by
        conv_lhs => rw [← Nat.div_add_mod s.length m]
        exact hmod (s.length / m) (s.length % m)
      rw [hrm]
      exact Finset.mem_image.mpr ⟨s.length % m, Finset.mem_range.mpr (Nat.mod_lt _ hm.1), rfl⟩
    calc D.card ≤ (dfaImage M Finset.univ (List.replicate N b)).card := hD.2 _
      _ ≤ cycSet.card := Finset.card_le_card hsub
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m
  refine le_antisymm hle ?_
  by_contra hlt; push Not at hlt
  obtain ⟨u, i, hi0, him, hu, hbiu⟩ :=
    (eq_one_suffix_cond M (firstReturns M) hrec b m hm.1 hb_ret hb_min hb_absorb hcoacc hD).mp hlt
  have hbi_star : InStar (firstReturns M) (List.replicate i b) :=
    inStar_of_append_inStar_suffix hbifix.2 hu hbiu
  obtain ⟨L, hL, hLflat⟩ := hbi_star
  cases L with
  | nil =>
    simp at hLflat; omega
  | cons x xs =>
    have hx_mem : x ∈ firstReturns M := hL x List.mem_cons_self
    have hx_ne : x ≠ [] := hbifix.1.1 x hx_mem
    have hx_pre_i : x <+: List.replicate i b := ⟨xs.flatten, by simpa [List.flatten_cons] using hLflat⟩
    have hx_le : x.length ≤ i := by have h := hx_pre_i.length_le; simpa using h
    have hx_rep : x = List.replicate x.length b := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2; obtain ⟨t, ht⟩ := hx_pre_i
      have h := congrArg (fun z : List α => z[j]?) ht
      rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
          List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)] at h
      have h2 := Option.some.inj h
      rw [List.getElem_append_left hj1, List.getElem_replicate] at h2
      simpa [List.getElem_replicate] using h2
    have hpre_m : x <+: List.replicate m b :=
      ⟨List.replicate (m - x.length) b, by
        conv_lhs => rw [hx_rep]
        rw [← List.replicate_add, List.length_replicate, show x.length + (m - x.length) = m by omega]⟩
    have heq := hbifix.1.2 x hx_mem (List.replicate m b) hm.2 hpre_m
    have hlen := congrArg List.length heq; simp at hlen; omega

/-- **§3.3 (prefix full-cycle corollary)**: If a finite maximal prefix code `X = firstReturns M`
has a letter `b` of order `m = d` (the degree), then `b` induces a full cycle on any minimal
image `D`, so `HasFullCycle (dfaGroup M D hD)`. -/
theorem prefix_letter_order_eq_degree_hasFullCycle {α Q : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Q] [DecidableEq Q]
    (M : CompleteDFA α Q) (hret : EventuallyReturns M)
    (b : α) (m : ℕ) (hm : IsLetterOrder (firstReturns M) b m)
    {D : Finset Q} (hD : IsMinImage M D) (hdm : D.card = m) :
    HasFullCycle (dfaGroup M D hD) := by
  let cyc (j : ℕ) : Q := M.run M.root (List.replicate j b)
  have hb_ret : M.run M.root (List.replicate m b) = M.root := hm.2.2.1
  have hb_min : ∀ i : ℕ, 0 < i → i < m → M.run M.root (List.replicate i b) ≠ M.root := fun i hi0 him hri => by
    have hne : List.replicate i b ≠ [] := by intro h0; have := congrArg List.length h0; simp at this; omega
    have hpre : List.replicate i b <+: List.replicate m b :=
      ⟨List.replicate (m - i) b, by rw [← List.replicate_add, show i + (m - i) = m by omega]⟩
    have hneq : List.replicate i b ≠ List.replicate m b := by intro he; have := congrArg List.length he; simp at this; omega
    exact hm.2.2.2 (List.replicate i b) hne hpre hneq hri
  have hcyc_inj : ∀ j l : ℕ, j < m → l < m → cyc j = cyc l → j = l := fun j l hj hl heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := congrArg (fun q => M.run q (List.replicate (m - l) b)) heq
      simp only [cyc, ← M.run_append, ← List.replicate_add] at h1
      rw [show l + (m - l) = m by omega, hb_ret] at h1
      exact hb_min (j + (m - l)) (by omega) (by omega) h1
    · have h1 := congrArg (fun q => M.run q (List.replicate (m - j) b)) heq.symm
      simp only [cyc, ← M.run_append, ← List.replicate_add] at h1
      rw [show j + (m - j) = m by omega, hb_ret] at h1
      exact hb_min (l + (m - j)) (by omega) (by omega) h1
  let cycSet : Finset Q := (Finset.range m).image cyc
  have hcyc_card : cycSet.card = m := by
    rw [Finset.card_image_of_injOn (fun a ha b' hb' h =>
      hcyc_inj a b' (Finset.mem_range.mp ha) (Finset.mem_range.mp hb') h), Finset.card_range]
  obtain ⟨N, hN⟩ := hret
  have hmod_cyc : ∀ q' r', cyc (m * q' + r') = cyc r' := fun q' r' => by
    induction q' with
    | zero => simp [cyc]
    | succ q' ih =>
      dsimp only [cyc] at ih ⊢
      rw [show m * (q' + 1) + r' = m + (m * q' + r') by ring, List.replicate_add,
        M.run_append, hb_ret, ih]
  have hm_red : ∀ t, cyc t = cyc (t % m) := fun t => by
    conv_lhs => rw [← Nat.div_add_mod t m]
    exact hmod_cyc (t / m) (t % m)
  have hsub_N : dfaImage M Finset.univ (List.replicate N b) ⊆ cycSet := fun r hr => by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨v, _, hpre, hv⟩ := hN q (List.replicate N b) (by simp)
    obtain ⟨s, hs⟩ := hpre
    have hs_len : s.length = N - v.length := by have := congrArg List.length hs; simp at this; omega
    have hs_rep : s = List.replicate s.length b := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have h := congrArg (fun z : List α => z[v.length + i]?) hs
      rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
          List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)] at h
      have h2 := Option.some.inj h
      rw [List.getElem_append_right (Nat.le_add_right _ _), List.getElem_replicate] at h2
      simpa [List.getElem_replicate, Nat.add_sub_cancel_left] using h2
    have hrun_s : M.run q (List.replicate N b) = cyc s.length := by
      rw [← hs, M.run_append, hv]
      exact congrArg (M.run M.root) hs_rep
    rw [hrun_s, hm_red s.length]
    exact Finset.mem_image.mpr ⟨s.length % m, Finset.mem_range.mpr (Nat.mod_lt _ hm.1), rfl⟩
  have hcyc_eq : dfaImage M Finset.univ (List.replicate N b) = cycSet :=
    Finset.eq_of_subset_of_card_le hsub_N (by rw [hcyc_card, ← hdm]; exact hD.2 _)
  have hcyc_min : IsMinImage M cycSet := ⟨⟨List.replicate N b, hcyc_eq⟩, fun w => by rw [hcyc_card, ← hdm]; exact hD.2 w⟩
  -- `b` acts as a full `m`-cycle on `cycSet`, then transport to `D` via `w_D`!
  have hstep_cyc : ∀ j : ℕ, M.step (cyc j) b = cyc (j + 1) := fun j => by
    dsimp [cyc]; rw [List.replicate_succ', M.run_append]; rfl
  let cperm : Equiv.Perm {q // q ∈ cycSet} :=
    Equiv.ofBijective (fun x => ⟨M.step x.1 b, by
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp x.2
      rw [← hje, hstep_cyc j]
      by_cases hlt : j + 1 < m
      · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hlt, rfl⟩
      · have heq : j + 1 = m := by have := Finset.mem_range.mp hj; omega
        rw [heq]; change M.run M.root (List.replicate m b) ∈ cycSet; rw [hb_ret]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm.1, rfl⟩⟩)
      (Finite.injective_iff_bijective.mp fun x₁ x₂ he => by
        obtain ⟨j₁, hj₁, hje₁⟩ := Finset.mem_image.mp x₁.2
        obtain ⟨j₂, hj₂, hje₂⟩ := Finset.mem_image.mp x₂.2
        have h1 : cyc (j₁ + 1) = cyc (j₂ + 1) := by
          have := congrArg Subtype.val he; dsimp at this
          rw [← hje₁, ← hje₂, hstep_cyc, hstep_cyc] at this; exact this
        have hmod1 : cyc ((j₁ + 1) % m) = cyc ((j₂ + 1) % m) := by
          rwa [← hm_red, ← hm_red]
        have heq_m := hcyc_inj ((j₁ + 1) % m) ((j₂ + 1) % m) (Nat.mod_lt _ hm.1) (Nat.mod_lt _ hm.1) hmod1
        have h1lt := Finset.mem_range.mp hj₁
        have h2lt := Finset.mem_range.mp hj₂
        have hj_eq : j₁ = j₂ := by
          by_cases ha : j₁ + 1 < m <;> by_cases hb' : j₂ + 1 < m
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb'] at heq_m; omega
          · rw [Nat.mod_eq_of_lt ha, show j₂ + 1 = m by omega, Nat.mod_self] at heq_m; omega
          · rw [Nat.mod_eq_of_lt hb', show j₁ + 1 = m by omega, Nat.mod_self] at heq_m; omega
          · omega
        exact Subtype.ext (by rw [← hje₁, ← hje₂, hj_eq]))
  have hcperm_mem : cperm ∈ dfaGroup M cycSet hcyc_min := ⟨[b], fun _ => rfl⟩
  have hcpow : ∀ (n j : ℕ) (hj : j < m), ((cperm ^ n) ⟨cyc j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩).1 =
      cyc ((j + n) % m) := fun n => by
    induction n with
    | zero => intro j hj; simp [Nat.mod_eq_of_lt hj]
    | succ n ih =>
      intro j hj
      rw [pow_succ', Equiv.Perm.mul_apply]
      change M.step ((cperm ^ n) _).1 b = _
      rw [ih j hj, hstep_cyc, hm_red, show ((j + n) % m + 1) % m = (j + (n + 1)) % m by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]]
  -- Transport `cperm` to `D` via `w_D`!
  obtain ⟨w_D, hw_D⟩ := hD.1
  have hinj_CD : Set.InjOn (fun q => M.run q w_D) (cycSet : Set Q) :=
    (isMinImage_image_and_injOn M hcyc_min w_D).2
  have hmaps_CD : ∀ x : {q // q ∈ cycSet}, M.run x.1 w_D ∈ D := fun x =>
    hw_D ▸ Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩
  let φCD : {q // q ∈ cycSet} ≃ {q // q ∈ D} :=
    Equiv.ofBijective (fun x => ⟨M.run x.1 w_D, hmaps_CD x⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun x₁ x₂ he => Subtype.ext (hinj_CD x₁.2 x₂.2 (congrArg Subtype.val he)),
         by simp [hcyc_card, hdm]⟩)
  let σ : Equiv.Perm {q // q ∈ cycSet} :=
    Equiv.ofBijective (fun x => ⟨M.run (M.run x.1 w_D) (List.replicate N b),
      hsub_N (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩)
      (Finite.injective_iff_bijective.mp fun x₁ x₂ he =>
        Subtype.ext (hinj_CD x₁.2 x₂.2 ((isMinImage_image_and_injOn M hD (List.replicate N b)).2
          (hmaps_CD x₁) (hmaps_CD x₂) (congrArg Subtype.val he))))
  have hσ_mem : σ ∈ dfaGroup M cycSet hcyc_min := ⟨w_D ++ List.replicate N b, fun x => CompleteDFA.run_append M x.1 w_D _⟩
  obtain ⟨w_inv, hw_inv⟩ := (dfaGroup M cycSet hcyc_min).inv_mem hσ_mem
  let w_back := List.replicate N b ++ w_inv
  have hback : ∀ x : {q // q ∈ cycSet}, M.run (M.run x.1 w_D) w_back = x.1 := fun x => by
    dsimp [w_back]; rw [CompleteDFA.run_append]
    exact (hw_inv (σ x)).trans (congrArg Subtype.val (Equiv.symm_apply_apply σ x))
  refine ⟨φCD.permCongr cperm, ⟨w_back ++ [b] ++ w_D, fun y => ?_⟩, fun x y => ?_⟩
  · rw [CompleteDFA.run_append, CompleteDFA.run_append]
    have h2 : M.run y.1 w_back = (φCD.symm y).1 := by
      have := hback (φCD.symm y)
      have ha : M.run (φCD.symm y).1 w_D = y.1 := congrArg Subtype.val (φCD.apply_symm_apply y)
      rwa [ha] at this
    rw [h2]; rfl
  · obtain ⟨j₁, hj₁, hje₁⟩ := Finset.mem_image.mp (φCD.symm x).2
    obtain ⟨j₂, hj₂, hje₂⟩ := Finset.mem_image.mp (φCD.symm y).2
    have h1lt := Finset.mem_range.mp hj₁
    have h2lt := Finset.mem_range.mp hj₂
    refine ⟨(j₂ + m - j₁) % m, ?_⟩
    have hpow_conj : (φCD.permCongr cperm) ^ ((j₂ + m - j₁) % m) =
        φCD.permCongr (cperm ^ ((j₂ + m - j₁) % m)) :=
      (map_pow φCD.permCongrHom cperm _).symm
    rw [hpow_conj, Equiv.permCongr_apply, show y = φCD (φCD.symm y) from (φCD.apply_symm_apply y).symm]
    apply congrArg φCD
    apply Subtype.ext
    have hsx : φCD.symm x = ⟨cyc j₁, Finset.mem_image.mpr ⟨j₁, hj₁, rfl⟩⟩ := Subtype.ext hje₁.symm
    rw [hsx, hcpow _ j₁ h1lt]
    have hmod_eq : (j₁ + (j₂ + m - j₁) % m) % m = j₂ := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j₁ + (j₂ + m - j₁) = j₂ + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2lt]
    rw [hmod_eq, hje₂]

end FullCyclesInPrefixCodes
