module

public import FiniteGroupRankConjecture.LowerBound
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Section 3: Binary bifix construction template, rank-2 sharpness, and even-`N` omission graph

Covers:
1. `binaryCode N D A = {b^N} ∪ {b^j a b^{N - 1 - A(j)} : j ∈ D}` (`0 = a`, `1 = b`):
   exact cardinality `1 + D.card`, bifixness, trim minimal decoder, and the two-move lemma.
2. Rank-2 sharpness family (`D = univ`, `N ≥ 3`, `A = (0 1)`): `n = N + 1`, `d = N`, `H = S_N`, `k = 2`.
3. One-word cyclic code `{b^d}` (`d ≥ 1`): `n = 1`, `d = d`, `k = 0` for `d = 1` and `k = 1` for `d ≥ 2`.
4. Even-`N` omission-graph reduction and tree-access generation lemma (used in both §4 and §§5–7).
-/

namespace FiniteGroupRankConjecture

/-! ### Helper lemmas on binary words `List (Fin 2)` -/

lemma replicate_one_eq_iff (a b : ℕ) :
    List.replicate a (1 : Fin 2) = List.replicate b (1 : Fin 2) ↔ a = b := by
  constructor
  · intro h; simpa using congrArg List.length h
  · rintro rfl; rfl

lemma not_mem_zero_replicate_one (m : ℕ) : (0 : Fin 2) ∉ List.replicate m (1 : Fin 2) := by
  simp

lemma split_zero_eq {j₁ k₁ j₂ k₂ : ℕ}
    (h : List.replicate j₁ (1 : Fin 2) ++ [0] ++ List.replicate k₁ (1 : Fin 2) =
         List.replicate j₂ (1 : Fin 2) ++ [0] ++ List.replicate k₂ (1 : Fin 2)) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := congrArg (fun l => l[j₁]?) h
      have hL : (List.replicate j₁ (1 : Fin 2) ++ [0] ++ List.replicate k₁ (1 : Fin 2))[j₁]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      have hR : (List.replicate j₂ (1 : Fin 2) ++ [0] ++ List.replicate k₂ (1 : Fin 2))[j₁]? = some 1 := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt])]; simp [hlt]
      rw [hL, hR] at this; simp at this
    · have := congrArg (fun l => l[j₂]?) h
      have hL : (List.replicate j₁ (1 : Fin 2) ++ [0] ++ List.replicate k₁ (1 : Fin 2))[j₂]? = some 1 := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hgt])]; simp [hgt]
      have hR : (List.replicate j₂ (1 : Fin 2) ++ [0] ++ List.replicate k₂ (1 : Fin 2))[j₂]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      rw [hL, hR] at this; simp at this
  subst hj
  have hlen := congrArg List.length h
  simp at hlen
  exact ⟨rfl, hlen⟩

lemma split_zero_prefix {j₁ k₁ j₂ k₂ : ℕ}
    (h : List.replicate j₁ (1 : Fin 2) ++ [0] ++ List.replicate k₁ (1 : Fin 2) <+:
         List.replicate j₂ (1 : Fin 2) ++ [0] ++ List.replicate k₂ (1 : Fin 2)) :
    j₁ = j₂ ∧ k₁ ≤ k₂ := by
  obtain ⟨t, ht⟩ := h
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := congrArg (fun l => l[j₁]?) ht
      have hL : (List.replicate j₁ (1 : Fin 2) ++ [0] ++ List.replicate k₁ (1 : Fin 2) ++ t)[j₁]? = some 0 := by
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)]; simp
      have hR : (List.replicate j₂ (1 : Fin 2) ++ [0] ++ List.replicate k₂ (1 : Fin 2))[j₁]? = some 1 := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt])]; simp [hlt]
      rw [hL, hR] at this; simp at this
    · have := congrArg (fun l => l[j₂]?) ht
      have hL : (List.replicate j₁ (1 : Fin 2) ++ [0] ++ List.replicate k₁ (1 : Fin 2) ++ t)[j₂]? = some 1 := by
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by simp [hgt])]; simp [hgt]
      have hR : (List.replicate j₂ (1 : Fin 2) ++ [0] ++ List.replicate k₂ (1 : Fin 2))[j₂]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      rw [hL, hR] at this; simp at this
  subst hj
  have hlen := congrArg List.length ht
  simp at hlen
  exact ⟨rfl, by omega⟩

/-! ### Exact cardinality and bifixness of `binaryCode N D A` -/

theorem binaryCode_card (N : ℕ) [NeZero N] (D : Finset (ZMod N)) (A : Equiv.Perm (ZMod N)) :
    (binaryCode N D A).card = 1 + D.card := by
  unfold binaryCode
  have hnotmem : List.replicate N (1 : Fin 2) ∉
      D.image fun j => List.replicate j.val 1 ++ [0] ++ List.replicate (N - 1 - (A j).val) 1 := by
    simp only [Finset.mem_image]
    rintro ⟨j, _, heq⟩
    have hmem : (0 : Fin 2) ∈ List.replicate N (1 : Fin 2) := by rw [← heq]; simp
    exact not_mem_zero_replicate_one N hmem
  rw [Finset.card_insert_of_notMem hnotmem]
  have hinj : Function.Injective (fun j : ZMod N =>
      List.replicate j.val (1 : Fin 2) ++ [0] ++ List.replicate (N - 1 - (A j).val) 1) := by
    intro j₁ j₂ heq
    have hj := (split_zero_eq heq).1
    exact ZMod.val_injective N hj
  rw [Finset.card_image_of_injective _ hinj]
  omega

theorem binaryCode_isBifixCode (N : ℕ) [NeZero N] (D : Finset (ZMod N)) (A : Equiv.Perm (ZMod N)) :
    IsBifixCode (binaryCode N D A : Set (List (Fin 2))) := by
  have hNpos : 0 < N := NeZero.pos N
  have hne : ∀ w ∈ (binaryCode N D A : Set (List (Fin 2))), w ≠ [] := by
    intro w hw
    simp only [binaryCode, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | ⟨j, _, rfl⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · simp
  refine ⟨⟨hne, ?_⟩, ⟨hne, ?_⟩⟩
  · -- Prefix-free
    intro u hu v hv hpre
    simp only [binaryCode, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hu hv
    rcases hu with rfl | ⟨j₁, _, rfl⟩ <;> rcases hv with rfl | ⟨j₂, _, rfl⟩
    · rfl
    · obtain ⟨t, ht⟩ := hpre
      have hj : j₂.val < N := ZMod.val_lt j₂
      have := congrArg (fun l => l[j₂.val]?) ht
      have hL : (List.replicate N (1 : Fin 2) ++ t)[j₂.val]? = some 1 := by
        rw [List.getElem?_append_left (by simp [hj])]; simp [hj]
      have hR : (List.replicate j₂.val (1 : Fin 2) ++ [0] ++
          List.replicate (N - 1 - (A j₂).val) 1)[j₂.val]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      rw [hL, hR] at this; simp at this
    · obtain ⟨t, ht⟩ := hpre
      have hmem : (0 : Fin 2) ∈ List.replicate N (1 : Fin 2) := by rw [← ht]; simp
      exact (not_mem_zero_replicate_one N hmem).elim
    · have hj : j₁.val = j₂.val := (split_zero_prefix hpre).1
      have : j₁ = j₂ := ZMod.val_injective N hj
      subst this; rfl
  · -- Suffix-free (via reverse!)
    intro u hu v hv ⟨t, ht⟩
    have hrev : v.reverse = u.reverse ++ t.reverse := by
      have := congrArg List.reverse ht; simpa [List.reverse_append] using this.symm
    have hpre_rev : u.reverse <+: v.reverse := ⟨t.reverse, hrev.symm⟩
    have hform : ∀ w ∈ (binaryCode N D A : Set (List (Fin 2))),
        w.reverse = List.replicate N 1 ∨
        ∃ j ∈ D, w.reverse = List.replicate (N - 1 - (A j).val) 1 ++ [0] ++ List.replicate j.val 1 := by
      intro w hw
      simp only [binaryCode, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | ⟨j, hj, rfl⟩
      · left; simp
      · right; exact ⟨j, hj, by simp [List.reverse_append, List.append_assoc]⟩
    have hreq : u.reverse = v.reverse := by
      rcases hform u hu with hu1 | ⟨j₁, hj₁, hu2⟩ <;> rcases hform v hv with hv1 | ⟨j₂, hj₂, hv2⟩
      · rw [hu1, hv1]
      · rw [hu1, hv2] at hpre_rev
        obtain ⟨s, hs⟩ := hpre_rev
        have hk : N - 1 - (A j₂).val < N := by omega
        have := congrArg (fun l => l[N - 1 - (A j₂).val]?) hs
        have hL : (List.replicate N (1 : Fin 2) ++ s)[N - 1 - (A j₂).val]? = some 1 := by
          rw [List.getElem?_append_left (by simp [hk])]; simp [hk]
        have hR : (List.replicate (N - 1 - (A j₂).val) (1 : Fin 2) ++ [0] ++
            List.replicate j₂.val 1)[N - 1 - (A j₂).val]? = some 0 := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        rw [hL, hR] at this; simp at this
      · rw [hu2, hv1] at hpre_rev
        obtain ⟨s, hs⟩ := hpre_rev
        have hmem : (0 : Fin 2) ∈ List.replicate N (1 : Fin 2) := by rw [← hs]; simp
        exact (not_mem_zero_replicate_one N hmem).elim
      · rw [hu2, hv2] at hpre_rev
        have hk : N - 1 - (A j₁).val = N - 1 - (A j₂).val := (split_zero_prefix hpre_rev).1
        have h1 : (A j₁).val < N := ZMod.val_lt (A j₁)
        have h2 : (A j₂).val < N := ZMod.val_lt (A j₂)
        have hAval : (A j₁).val = (A j₂).val := by omega
        have hAeq : A j₁ = A j₂ := ZMod.val_injective N hAval
        have hj : j₁ = j₂ := A.injective hAeq
        subst hj; rw [hu2, hv2]
    exact List.reverse_injective hreq

/-! ### Decoder evaluation helpers for `binaryDecoder N M D A` -/

lemma evalWord_binary_inl_rep_one (N M : ℕ) [NeZero N] (D : Finset (ZMod N))
    (A : Equiv.Perm (ZMod N)) (i : ZMod N) :
    ∀ k : ℕ, evalWord (binaryDecoder N M D A) (Sum.inl i) (List.replicate k 1) =
      some (Sum.inl (i + (k : ZMod N)))
  | 0 => by simp [evalWord_nil]
  | k + 1 => by
    rw [List.replicate_succ, evalWord_cons]
    change (some (Sum.inl (i + 1))).bind (fun q' => evalWord (binaryDecoder N M D A) q' (List.replicate k 1)) = _
    rw [Option.bind_some, evalWord_binary_inl_rep_one N M D A (i + 1) k]
    push_cast; ring_nf

lemma evalWord_binary_inr_rep_one (N M : ℕ) [NeZero N] (D : Finset (ZMod N))
    (A : Equiv.Perm (ZMod N)) :
    ∀ (k : ℕ) (l : Fin M),
      evalWord (binaryDecoder N M D A) (Sum.inr l) (List.replicate k 1) =
        if h : k ≤ l.val then some (Sum.inr ⟨l.val - k, by omega⟩)
        else some (Sum.inl (((k - (l.val + 1) : ℕ) : ZMod N)))
  | 0, l => by simp [evalWord_nil]
  | k + 1, ⟨0, h0⟩ => by
    rw [List.replicate_succ, evalWord_cons]
    change (some (Sum.inl 0)).bind (fun q' => evalWord (binaryDecoder N M D A) q' (List.replicate k 1)) = _
    rw [Option.bind_some, evalWord_binary_inl_rep_one]
    simp
  | k + 1, ⟨l + 1, hl⟩ => by
    rw [List.replicate_succ, evalWord_cons]
    change (some (Sum.inr ⟨l, Nat.lt_of_succ_lt hl⟩)).bind (fun q' => evalWord (binaryDecoder N M D A) q' (List.replicate k 1)) = _
    rw [Option.bind_some, evalWord_binary_inr_rep_one N M D A k ⟨l, Nat.lt_of_succ_lt hl⟩]
    by_cases hk : k ≤ l
    · have hk' : k + 1 ≤ l + 1 := by omega
      simp [hk, hk', show l + 1 - (k + 1) = l - k by omega]
    · have hk' : ¬ (k + 1 ≤ l + 1) := by omega
      simp [hk, hk', show k + 1 - (l + 1 + 1) = k - (l + 1) by omega]

lemma evalWord_binary_inl_zero (N M : ℕ) [NeZero N] (D : Finset (ZMod N))
    (A : Equiv.Perm (ZMod N)) (hrem : ∀ j ∈ D, N - 1 - (A j).val ≤ M) (j : ZMod N) :
    evalWord (binaryDecoder N M D A) (Sum.inl j) [0] =
      if hj : j ∈ D then
        if h0 : N - 1 - (A j).val = 0 then some (Sum.inl 0)
        else some (Sum.inr ⟨N - 1 - (A j).val - 1, by
          have := hrem j hj; omega⟩)
      else none := by
  rw [evalWord_singleton]
  simp only [binaryDecoder, binaryStep]
  by_cases hj : j ∈ D
  · rw [dite_eq_left hj, ite_eq_left hj]
    by_cases hr : N - 1 - (A j).val = 0
    · simp [hr]
    · have hlt : N - 1 - (A j).val - 1 < M := by have := hrem j hj; omega
      simp [hr, hlt]
  · simp [hj]

/-- Trimness and minimality of `binaryDecoder N M D A` for `(binaryCode N D A)*`. -/
theorem binaryDecoder_isTrimMinimalFor (N M : ℕ) [NeZero N] (D : Finset (ZMod N))
    (A : Equiv.Perm (ZMod N)) (hM : M ≤ N - 1)
    (hrem : ∀ j ∈ D, N - 1 - (A j).val ≤ M)
    (hreach_tail : ∀ l : ℕ, 1 ≤ l → l ≤ M → ∃ j ∈ D, l ≤ N - 1 - (A j).val)
    (htail_mark : ∀ l : Fin M, (-(l.val + 1 : ℕ) : ZMod N) ∈ D) :
    IsTrimMinimalFor (binaryDecoder N M D A) (binaryCode N D A : Set (List (Fin 2))) := by
  classical
  have hNpos : 0 < N := NeZero.pos N
  set B := binaryDecoder N M D A
  set X : Set (List (Fin 2)) := (binaryCode N D A : Set (List (Fin 2)))
  have hfirst_return : ∀ (w : List (Fin 2)), w ≠ [] →
      ((acceptsFrom B B.start w ∧ ∀ u : List (Fin 2), u ≠ [] → u <+: w → u ≠ w →
        ¬ acceptsFrom B B.start u) ↔ w ∈ X) := by
    have hacc_b_inl : ∀ (i : ZMod N) (k : ℕ), evalWord B (Sum.inl i) (List.replicate k 1) = some (Sum.inl 0) ↔
        i + (k : ZMod N) = 0 := by
      intro i k; simp [B, evalWord_binary_inl_rep_one]
    have hno_ret_tail : ∀ (l : Fin M) (w : List (Fin 2)),
        evalWord B (Sum.inr l) w = some (Sum.inl 0) →
        (∀ u, u ≠ [] → u <+: w → u ≠ w → evalWord B (Sum.inr l) u ≠ some (Sum.inl 0)) →
        w = List.replicate (l.val + 1) 1 := by
      intro l w
      induction hn : w.length using Nat.strong_induction_on generalizing l w with
      | _ n ih =>
        intro hw hmin
        cases w with
        | nil => simp [evalWord_nil] at hw
        | cons c rest =>
          fin_cases c
          · have hs0 : B.step (Sum.inr l) (⟨0, by decide⟩ : Fin 2) = none := by
              cases l with | mk lv _ => cases lv <;> rfl
            rw [evalWord_cons] at hw
            change (B.step (Sum.inr l) (⟨0, by decide⟩ : Fin 2)).bind _ = _ at hw
            rw [hs0] at hw; simp at hw
          · cases l with
            | mk lv hlv =>
              cases lv with
              | zero =>
                simp only [evalWord_cons, B, binaryDecoder, binaryStep, Option.bind_some] at hw
                cases rest with
                | nil => rfl
                | cons c' rest' =>
                  have := hmin [1] (by simp) ⟨c' :: rest', rfl⟩ (by simp)
                  simp [evalWord_cons, evalWord_nil, B, binaryDecoder, binaryStep] at this
              | succ lv' =>
                simp only [evalWord_cons, B, binaryDecoder, binaryStep, Option.bind_some] at hw
                have hmin' : ∀ u, u ≠ [] → u <+: rest → u ≠ rest →
                    evalWord B (Sum.inr ⟨lv', Nat.lt_of_succ_lt hlv⟩) u ≠ some (Sum.inl 0) := by
                  intro u hu_ne ⟨t, ht⟩ hu_neq hacc
                  have := hmin (1 :: u) (by simp) ⟨t, by simpa using ht⟩
                    (by intro h; simp at h; exact hu_neq h)
                  have h1' : evalWord B (Sum.inr ⟨lv' + 1, hlv⟩) (1 :: u) = evalWord B (Sum.inr ⟨lv', Nat.lt_of_succ_lt hlv⟩) u := rfl
                  exact this (h1'.trans hacc)
                have hlen : rest.length < n := by simp at hn; omega
                have hr := ih rest.length hlen ⟨lv', Nat.lt_of_succ_lt hlv⟩ rest rfl hw hmin'
                simp [hr, List.replicate_succ]
    have hno_ret_inl : ∀ (i : ZMod N) (w : List (Fin 2)), w ≠ [] →
        evalWord B (Sum.inl i) w = some (Sum.inl 0) →
        (∀ u, u ≠ [] → u <+: w → u ≠ w → evalWord B (Sum.inl i) u ≠ some (Sum.inl 0)) →
        w = List.replicate (N - i.val) 1 ∨
        (∃ j ∈ D, i.val ≤ j.val ∧
          w = List.replicate (j.val - i.val) 1 ++ [0] ++ List.replicate (N - 1 - (A j).val) 1) := by
      intro i w
      induction hm : (N - i.val) using Nat.strong_induction_on generalizing i w with
      | _ m ih =>
        intro hw_ne hw hmin
        cases w with
        | nil => exact (hw_ne rfl).elim
        | cons c rest =>
          fin_cases c
          · -- Read `0` (`a`) from `inl i`
            rw [evalWord_cons] at hw
            change (B.step (Sum.inl i) 0).bind (fun q' => evalWord B q' rest) = some (Sum.inl 0) at hw
            have hiD : i ∈ D := by
              by_contra hnot
              have : B.step (Sum.inl i) 0 = none := by simp [B, binaryDecoder, binaryStep, hnot]
              rw [this] at hw; simp at hw
            have hstep0 := evalWord_binary_inl_zero N M D A hrem i
            change B.step (Sum.inl i) 0 = _ at hstep0
            rw [dite_eq_left hiD] at hstep0
            rw [hstep0] at hw
            by_cases hr : N - 1 - (A i).val = 0
            · simp only [dite_eq_left hr, Option.bind_some] at hw
              cases rest with
              | nil => right; refine ⟨i, hiD, le_rfl, by simp [hr]⟩
              | cons c' r' =>
                have := hmin [0] (by simp) ⟨c' :: r', rfl⟩ (by simp)
                rw [evalWord_singleton, show (binaryDecoder N M D A).step (Sum.inl i) 0 = _ from hstep0, dite_eq_left hr] at this
                exact (this rfl).elim
            · simp only [dite_eq_right hr, Option.bind_some] at hw
              have hmin_r : ∀ u, u ≠ [] → u <+: rest → u ≠ rest →
                  evalWord B (Sum.inr ⟨N - 1 - (A i).val - 1, by have := hrem i hiD; omega⟩) u ≠
                    some (Sum.inl 0) := by
                intro u _ ⟨t, ht⟩ hu_neq hacc
                have := hmin (0 :: u) (by simp) ⟨t, by simpa using ht⟩
                  (by intro h; simp at h; exact hu_neq h)
                rw [evalWord_cons, show (binaryDecoder N M D A).step (Sum.inl i) 0 = _ from hstep0, dite_eq_right hr] at this
                exact this hacc
              have hrest := hno_ret_tail _ rest hw hmin_r
              have hrest' : rest = List.replicate (N - 1 - (A i).val) 1 := by
                have : N - 1 - (A i).val - 1 + 1 = N - 1 - (A i).val := by omega
                simpa [this] using hrest
              right; exact ⟨i, hiD, le_rfl, by simp [hrest']⟩
          · -- Read `1` (`b`) from `inl i`
            simp only [evalWord_cons, B, binaryDecoder, binaryStep, Option.bind_some] at hw
            by_cases hi1 : i + 1 = 0
            · rw [hi1] at hw
              cases rest with
              | nil =>
                have hival : i.val = N - 1 := by
                  have hlt : i.val < N := ZMod.val_lt i
                  have h0 : (i.val + 1) % N = 0 := by
                    have := congrArg ZMod.val hi1
                    simp only [ZMod.val_add, ZMod.val_zero] at this
                    by_cases hN1 : N = 1
                    · subst hN1; omega
                    · have h1val : (1 : ZMod N).val = 1 := by
                        rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
                      rwa [h1val] at this
                  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
                  have hq1 : q = 1 := by nlinarith
                  have : i.val + 1 = N := by rw [hq, hq1, mul_one]
                  omega
                left; rw [← hm, hival, show N - (N - 1) = 1 by omega]; rfl
              | cons c' r' =>
                have := hmin [1] (by simp) ⟨c' :: r', rfl⟩ (by simp)
                simp [evalWord_cons, evalWord_nil, B, binaryDecoder, binaryStep, hi1] at this
            · have hi_lt : i.val < N - 1 := by
                have hlt : i.val < N := ZMod.val_lt i
                by_contra hge
                have hival : i.val = N - 1 := by omega
                apply hi1
                have hsum : (i + 1).val = 0 := by
                  rw [show i + 1 = ((i.val + 1 : ℕ) : ZMod N) by push_cast; simp,
                    hival, Nat.sub_add_cancel hNpos]
                  simp
                exact ZMod.val_injective N (by simp [hsum])
              have hval_succ : (i + 1).val = i.val + 1 := by
                have h1 : (1 : ZMod N).val = 1 := by
                  rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
                rw [ZMod.val_add, h1, Nat.mod_eq_of_lt (by omega)]
              have hm_lt : N - (i + 1).val < m := by omega
              have hmin' : ∀ u, u ≠ [] → u <+: rest → u ≠ rest →
                  evalWord B (Sum.inl (i + 1)) u ≠ some (Sum.inl 0) := by
                intro u _ ⟨t, ht⟩ hu_neq hacc
                have := hmin (1 :: u) (by simp) ⟨t, by simpa using ht⟩
                  (by intro h; simp at h; exact hu_neq h)
                have h1' : evalWord B (Sum.inl i) (1 :: u) = evalWord B (Sum.inl (i + 1)) u := rfl
                exact this (h1'.trans hacc)
              have hrest_ne : rest ≠ [] := by
                intro hr; subst hr; simp [evalWord_nil] at hw; exact hi1 hw
              rcases ih (N - (i + 1).val) hm_lt (i + 1) rest rfl hrest_ne hw hmin' with
                hrep | ⟨j, hjD, hle, hreq⟩
              · left
                rw [hrep, hval_succ, ← hm]
                have hsub : N - i.val = (N - (i.val + 1)) + 1 := by omega
                rw [hsub, List.replicate_succ]; rfl
              · right; refine ⟨j, hjD, by omega, ?_⟩
                rw [hreq, hval_succ]
                have hsub : j.val - i.val = (j.val - (i.val + 1)) + 1 := by omega
                rw [hsub, List.replicate_succ]
                simp [List.append_assoc]
    intro w hw_ne
    constructor
    · rintro ⟨⟨qf, hqf, hacc⟩, hmin⟩
      have hqf_eq : qf = Sum.inl 0 := hacc
      subst hqf_eq
      rcases hno_ret_inl 0 w hw_ne hqf (fun u hu hpre hneq hu_acc =>
        hmin u hu hpre hneq ⟨Sum.inl 0, hu_acc, rfl⟩) with hw | ⟨j, hjD, _, hw⟩
      · simp [X, binaryCode, hw]
      · simp only [X, binaryCode, Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
        right; exact ⟨j, hjD, by simpa using hw.symm⟩
    · intro hwX
      simp only [X, binaryCode, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hwX
      rcases hwX with rfl | ⟨j, hjD, rfl⟩
      · refine ⟨⟨Sum.inl 0, by
          change evalWord (binaryDecoder N M D A) (Sum.inl 0) (List.replicate N 1) = some (Sum.inl 0)
          rw [evalWord_binary_inl_rep_one]; simp, rfl⟩, ?_⟩
        intro u hu_ne ⟨t, ht⟩ hu_neq ⟨qf, hqf, hacc⟩
        have hqfeq : qf = Sum.inl 0 := hacc
        subst hqfeq
        have hlen_lt : u.length < N := by
          have h1 := congrArg List.length ht
          have htne : t ≠ [] := by intro h; subst h; simp only [List.append_nil] at ht; exact hu_neq ht
          have : 0 < t.length := List.length_pos_of_ne_nil htne
          simp at h1; omega
        have hu_rep : u = List.replicate u.length 1 := by
          apply List.ext_getElem (by simp)
          intro k hk1 _
          have := congrArg (fun l => l[k]?) ht
          rw [List.getElem?_append_left hk1] at this
          simp only [List.getElem?_eq_getElem hk1, List.getElem?_replicate] at this
          have hkN : k < N := lt_trans hk1 hlen_lt
          simp [hkN] at this
          simp [this]
        rw [hu_rep] at hqf
        change evalWord (binaryDecoder N M D A) (Sum.inl 0) (List.replicate u.length 1) = some (Sum.inl 0) at hqf
        rw [evalWord_binary_inl_rep_one] at hqf
        have h0 : (u.length : ZMod N) = 0 := by simpa using hqf
        have hval0 := congrArg ZMod.val h0
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt hlen_lt] at hval0
        exact hu_ne hval0
      · refine ⟨⟨Sum.inl 0, ?_, rfl⟩, ?_⟩
        · change evalWord (binaryDecoder N M D A) (Sum.inl 0) _ = some (Sum.inl 0)
          rw [evalWord_append, evalWord_append, evalWord_binary_inl_rep_one]
          simp only [zero_add, ZMod.natCast_zmod_val, Option.bind_some]
          rw [evalWord_binary_inl_zero N M D A hrem j, dite_eq_left hjD]
          by_cases hr : N - 1 - (A j).val = 0
          · simp [hr, evalWord_nil]
          · simp only [dite_eq_right hr, Option.bind_some]
            rw [evalWord_binary_inr_rep_one, dite_eq_right (by dsimp; omega)]
            simp [show N - 1 - (A j).val - (N - 1 - (A j).val - 1 + 1) = 0 by omega]
        · intro u hu_ne ⟨t, ht⟩ hu_neq ⟨qf, hqf, hacc⟩
          have hqfeq : qf = Sum.inl 0 := hacc
          subst hqfeq
          have hj_lt : j.val < N := ZMod.val_lt j
          have hrem_lt : N - 1 - (A j).val < N := by omega
          by_cases hule : u.length ≤ j.val
          · have hu_rep : u = List.replicate u.length 1 := by
              apply List.ext_getElem (by simp)
              intro k hk1 _
              have := congrArg (fun l => l[k]?) ht
              rw [List.getElem?_append_left hk1, List.append_assoc,
                List.getElem?_append_left (by simp; omega)] at this
              simp only [List.getElem?_eq_getElem hk1, List.getElem?_replicate,
                show k < j.val by omega, ↓reduceIte, Option.some.injEq] at this
              simp [this]
            rw [hu_rep] at hqf
            change evalWord (binaryDecoder N M D A) (Sum.inl 0) (List.replicate u.length 1) = some (Sum.inl 0) at hqf
            rw [evalWord_binary_inl_rep_one] at hqf
            have h0 : (u.length : ZMod N) = 0 := by simpa using hqf
            have hval0 := congrArg ZMod.val h0
            simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : u.length < N)] at hval0
            exact hu_ne hval0
          · have hu_split : u = List.replicate j.val 1 ++ [0] ++ List.replicate (u.length - j.val - 1) 1 := by
              apply List.ext_getElem (by simp; omega)
              intro k hk1 hk2
              have := congrArg (fun l => l[k]?) ht
              rw [List.getElem?_append_left hk1] at this
              have hk_lt_full : k < (List.replicate j.val (1 : Fin 2) ++ [0] ++
                  List.replicate (N - 1 - (A j).val) 1).length := by
                have := congrArg List.length ht; simp at this ⊢; omega
              rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk_lt_full] at this
              have hget := Option.some.inj this
              rw [hget]
              by_cases h1 : k < j.val
              · simp [List.append_assoc, List.getElem_append_left, h1]
              · by_cases h2 : k = j.val
                · subst h2; simp [List.append_assoc]
                · have hkj : k - j.val = (k - j.val - 1) + 1 := by omega
                  have hge : j.val ≤ k := by omega
                  apply Option.some.inj
                  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
                  simp only [List.append_assoc, List.singleton_append]
                  rw [List.getElem?_append_right (by simpa using hge),
                    List.getElem?_append_right (by simpa using hge)]
                  simp only [List.length_replicate]
                  rw [hkj, List.getElem?_cons_succ, List.getElem?_cons_succ,
                    List.getElem?_replicate, List.getElem?_replicate]
                  have hlt_u : k - j.val - 1 < u.length - j.val - 1 := by simp at hk2; omega
                  have hlt_r : k - j.val - 1 < N - 1 - (A j).val := by simp at hk_lt_full; omega
                  rw [ite_eq_left hlt_r, ite_eq_left hlt_u]
            have hlt_rem : u.length - j.val - 1 < N - 1 - (A j).val := by
              have h1 := congrArg List.length ht
              have htne : t ≠ [] := by intro h; subst h; simp only [List.append_nil] at ht; exact hu_neq ht
              have : 0 < t.length := List.length_pos_of_ne_nil htne
              simp at h1; omega
            rw [hu_split] at hqf
            change evalWord (binaryDecoder N M D A) (Sum.inl 0) _ = some (Sum.inl 0) at hqf
            rw [evalWord_append, evalWord_append, evalWord_binary_inl_rep_one] at hqf
            simp only [zero_add, ZMod.natCast_zmod_val, Option.bind_some] at hqf
            rw [evalWord_binary_inl_zero N M D A hrem j, dite_eq_left hjD] at hqf
            by_cases hr : N - 1 - (A j).val = 0
            · omega
            · simp only [dite_eq_right hr, Option.bind_some] at hqf
              rw [evalWord_binary_inr_rep_one] at hqf
              have hle : u.length - j.val - 1 ≤ N - 1 - (A j).val - 1 := by omega
              simp [hle] at hqf
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Reachable
    intro q
    cases q with
    | inl i =>
      refine ⟨List.replicate i.val 1, ?_⟩
      change evalWord (binaryDecoder N M D A) (Sum.inl 0) (List.replicate i.val 1) = some (Sum.inl i); simpa using evalWord_binary_inl_rep_one N M D A 0 i.val
    | inr l =>
      obtain ⟨j, hj, hle⟩ := hreach_tail (l.val + 1) (by omega) (by omega)
      let d := N - 1 - (A j).val - (l.val + 1)
      refine ⟨List.replicate j.val 1 ++ [0] ++ List.replicate d 1, ?_⟩
      change evalWord (binaryDecoder N M D A) (Sum.inl 0) (List.replicate j.val 1 ++ [0] ++ List.replicate d 1) = _
      rw [evalWord_append, evalWord_append, evalWord_binary_inl_rep_one]
      simp only [zero_add, ZMod.natCast_zmod_val, Option.bind_some]
      rw [evalWord_binary_inl_zero N M D A hrem j, dite_eq_left hj]
      have hne0 : N - 1 - (A j).val ≠ 0 := by omega
      simp only [dite_eq_right hne0, Option.bind_some]
      rw [evalWord_binary_inr_rep_one]
      have hd_le : d ≤ N - 1 - (A j).val - 1 := by omega
      simp only [dite_eq_left hd_le]
      congr 2; ext; simp [d]; omega
  · -- Co-reachable
    intro q
    cases q with
    | inl i =>
      refine ⟨List.replicate (N - i.val) 1, Sum.inl 0, ?_, rfl⟩
      rw [evalWord_binary_inl_rep_one]
      congr 2
      have hval : i.val < N := ZMod.val_lt i
      rw [show (i + ((N - i.val : ℕ) : ZMod N)) = ((i.val + (N - i.val) : ℕ) : ZMod N) by
        push_cast; simp, Nat.add_sub_of_le (le_of_lt hval)]
      simp
    | inr l =>
      refine ⟨List.replicate (l.val + 1) 1, Sum.inl 0, ?_, rfl⟩
      rw [evalWord_binary_inr_rep_one]
      simp
  · -- Exact language `starSet X`
    intro w
    constructor
    · intro hacc
      induction hn : w.length using Nat.strong_induction_on generalizing w with
      | _ n ih =>
        by_cases hw0 : w = []
        · subst hw0; exact nil_mem_starSet X
        · have hex_p : ∃ k : ℕ, 1 ≤ k ∧ k ≤ w.length ∧ acceptsFrom B B.start (w.take k) :=
            ⟨w.length, List.length_pos_of_ne_nil hw0, le_rfl, by simpa using hacc⟩
          let k := Nat.find hex_p
          obtain ⟨hk1, hkle, hkacc⟩ := Nat.find_spec hex_p
          let u := w.take k
          let v := w.drop k
          have huv : u ++ v = w := List.take_append_drop k w
          have hu_ne : u ≠ [] := by
            intro h; have h0 : u.length = 0 := congrArg List.length h; simp only [u, List.length_take] at h0; omega
          have hu_min : ∀ p, p ≠ [] → p <+: u → p ≠ u → ¬ acceptsFrom B B.start p := by
            intro p hp_ne ⟨t, ht⟩ hp_neq hp_acc
            have hpl : p.length < k := by
              have h1 := congrArg List.length ht
              have hulen : u.length = k := by simp [u]; exact hkle
              have htne : t ≠ [] := by intro h; subst h; simp at ht; exact hp_neq ht
              have : 0 < t.length := List.length_pos_of_ne_nil htne
              rw [hulen] at h1; simp at h1; omega
            have hp_take : w.take p.length = p := by
              obtain ⟨s, hs⟩ : p <+: w := ⟨t ++ v, by rw [← huv, ← ht, List.append_assoc]⟩
              rw [← hs, List.take_left]
            exact Nat.find_min hex_p hpl ⟨List.length_pos_of_ne_nil hp_ne, by omega, by rwa [hp_take]⟩
          have hu_in_X : u ∈ X := (hfirst_return u hu_ne).mp ⟨hkacc, hu_min⟩
          obtain ⟨qf, hqf, haccf⟩ := hkacc
          have hqfeq : qf = B.start := haccf
          subst hqfeq
          have hv_acc : acceptsFrom B B.start v := by
            rw [← huv, acceptsFrom_append] at hacc
            obtain ⟨q', hq', hv'⟩ := hacc
            have := Option.some.inj (hq'.symm.trans hqf)
            rwa [← this]
          have hv_len : v.length < n := by
            have := congrArg List.length huv; simp at this; simp [v]; omega
          have hv_star : v ∈ starSet X := ih v.length hv_len v hv_acc rfl
          rw [← huv]
          exact append_mem_starSet (mem_starSet_of_mem hu_in_X) hv_star
    · rintro ⟨l, hl, rfl⟩
      induction l with
      | nil => exact ⟨Sum.inl 0, rfl, rfl⟩
      | cons u rest ih =>
        have hu : u ∈ X := hl u (List.mem_cons_self ..)
        have hu_ev : evalWord B (Sum.inl 0) u = some (Sum.inl 0) := by
          simp only [X, binaryCode, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hu
          rcases hu with rfl | ⟨j, hj, rfl⟩
          · rw [evalWord_binary_inl_rep_one]; simp
          · rw [evalWord_append, evalWord_append, evalWord_binary_inl_rep_one]
            simp only [zero_add, ZMod.natCast_zmod_val, Option.bind_some]
            rw [evalWord_binary_inl_zero N M D A hrem j, dite_eq_left hj]
            by_cases hr : N - 1 - (A j).val = 0
            · simp [hr, evalWord_nil]
            · simp only [dite_eq_right hr, Option.bind_some]
              rw [evalWord_binary_inr_rep_one]
              have hnotle : ¬ (N - 1 - (A j).val ≤ N - 1 - (A j).val - 1) := by omega
              rw [dite_eq_right hnotle]
              congr 2; simp [show N - 1 - (A j).val - (N - 1 - (A j).val - 1 + 1) = 0 by omega]
        obtain ⟨qf, hqf, haccf⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        exact ⟨qf, by rw [List.flatten_cons, evalWord_append, show evalWord B B.start u = some B.start from hu_ev, Option.bind_some]; exact hqf, haccf⟩
  · -- Minimal: accepting powers of `b` distinguish marks, tails, and mark `N - l` enables `a`
    intro p q hiff
    have hacc_b_inl : ∀ (i : ZMod N) (k : ℕ),
        acceptsFrom B (Sum.inl i) (List.replicate k 1) ↔ i + (k : ZMod N) = 0 := fun i k => by
      constructor
      · rintro ⟨qf, hqf, hacc⟩
        change evalWord (binaryDecoder N M D A) (Sum.inl i) (List.replicate k 1) = some qf at hqf
        rw [evalWord_binary_inl_rep_one] at hqf
        have h1 := Option.some.inj hqf
        exact Sum.inl.inj (h1.trans hacc)
      · intro h
        exact ⟨Sum.inl 0, by rw [show evalWord B (Sum.inl i) (List.replicate k 1) = evalWord (binaryDecoder N M D A) (Sum.inl i) (List.replicate k 1) from rfl, evalWord_binary_inl_rep_one, h], rfl⟩
    have hacc_b_inr : ∀ (l : Fin M) (k : ℕ),
        acceptsFrom B (Sum.inr l) (List.replicate k 1) ↔
          l.val + 1 ≤ k ∧ (((k - (l.val + 1) : ℕ) : ZMod N) = 0) := fun l k => by
      simp only [acceptsFrom, B, evalWord_binary_inr_rep_one]
      by_cases hk : k ≤ l.val
      · simp only [dite_eq_left hk, Option.some.injEq]
        constructor
        · rintro ⟨qf, hqf, hacc⟩; subst hqf; exact absurd hacc (by simp [binaryDecoder])
        · rintro ⟨h, _⟩; omega
      · simp only [dite_eq_right hk, Option.some.injEq, exists_eq_left', binaryDecoder, Sum.inl.injEq]
        exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    have hmark_enables_a : ∀ i ∈ D, ∃ k : ℕ, acceptsFrom B (Sum.inl i) ([0] ++ List.replicate k 1) := by
      intro i hiD
      refine ⟨N - 1 - (A i).val, Sum.inl 0, ?_, rfl⟩
      rw [evalWord_append, evalWord_binary_inl_zero N M D A hrem i, dite_eq_left hiD]
      by_cases hr : N - 1 - (A i).val = 0
      · simp [hr, evalWord_nil]
      · simp only [dite_eq_right hr, Option.bind_some]
        rw [evalWord_binary_inr_rep_one]
        have hnotle : ¬ (N - 1 - (A i).val ≤ N - 1 - (A i).val - 1) := by omega
        rw [dite_eq_right hnotle]
        congr 2; simp [show N - 1 - (A i).val - (N - 1 - (A i).val - 1 + 1) = 0 by omega]
    have htail_rejects_a : ∀ (l : Fin M) (v : List (Fin 2)),
        ¬ acceptsFrom B (Sum.inr l) (0 :: v) := by
      rintro l v ⟨qf, hqf, _⟩
      have hs0 : B.step (Sum.inr l) (⟨0, by decide⟩ : Fin 2) = none := by
        cases l with | mk lv _ => cases lv <;> rfl
      rw [evalWord_cons] at hqf
      change (B.step (Sum.inr l) (⟨0, by decide⟩ : Fin 2)).bind _ = _ at hqf
      rw [hs0] at hqf; simp at hqf
    have hmark_tail_ne : ∀ (i : ZMod N) (l : Fin M),
        (∀ v, acceptsFrom B (Sum.inl i) v ↔ acceptsFrom B (Sum.inr l) v) → False := by
      intro i l h
      have hl_acc : acceptsFrom B (Sum.inr l) (List.replicate (l.val + 1) 1) :=
        (hacc_b_inr l (l.val + 1)).mpr ⟨le_rfl, by simp⟩
      have hi_acc : i + ((l.val + 1 : ℕ) : ZMod N) = 0 :=
        (hacc_b_inl i (l.val + 1)).mp ((h _).mpr hl_acc)
      have hi_eq : i = -((l.val + 1 : ℕ) : ZMod N) := eq_neg_of_add_eq_zero_left hi_acc
      have hiD : i ∈ D := hi_eq ▸ htail_mark l
      obtain ⟨k, hk⟩ := hmark_enables_a i hiD
      exact htail_rejects_a l (List.replicate k 1) ((h _).mp hk)
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        have hi : acceptsFrom B (Sum.inl i) (List.replicate (N - i.val) 1) := by
          rw [hacc_b_inl]
          have hval := ZMod.val_lt i
          rw [show (i + ((N - i.val : ℕ) : ZMod N)) = ((i.val + (N - i.val) : ℕ) : ZMod N) by
            push_cast; simp, Nat.add_sub_of_le (le_of_lt hval)]
          simp
        have hj := (hacc_b_inl j (N - i.val)).mp ((hiff _).mp hi)
        have hi' := (hacc_b_inl i (N - i.val)).mp hi
        exact congrArg Sum.inl (add_right_cancel (hi'.trans hj.symm))
      | inr l => exact (hmark_tail_ne i l hiff).elim
    | inr l =>
      cases q with
      | inl i => exact (hmark_tail_ne i l (fun v => (hiff v).symm)).elim
      | inr l' =>
        have h1 : l'.val + 1 ≤ l.val + 1 :=
          ((hacc_b_inr l' (l.val + 1)).mp ((hiff _).mp ((hacc_b_inr l _).mpr ⟨le_rfl, by simp⟩))).1
        have h2 : l.val + 1 ≤ l'.val + 1 :=
          ((hacc_b_inr l (l'.val + 1)).mp ((hiff _).mpr ((hacc_b_inr l' _).mpr ⟨le_rfl, by simp⟩))).1
        exact congrArg Sum.inr (Fin.ext (by omega))

/-! ### Section 3: Two Moves Lemma -/

/-- `a b^{N - 1}` acts as `A` on `D` and is undefined everywhere else. -/
theorem binaryMoveWord_eval (N M : ℕ) [NeZero N] (D : Finset (ZMod N))
    (A : Equiv.Perm (ZMod N)) (hrem : ∀ j ∈ D, N - 1 - (A j).val ≤ M)
    (q : ZMod N ⊕ Fin M) :
    evalWord (binaryDecoder N M D A) q (binaryMoveWord N) =
      match q with
      | Sum.inl j => if j ∈ D then some (Sum.inl (A j)) else none
      | Sum.inr _ => none := by
  have hNpos : 0 < N := NeZero.pos N
  cases q with
  | inr l =>
    have hs0 : (binaryDecoder N M D A).step (Sum.inr l) 0 = none := by
      cases l with | mk lv _ => cases lv <;> rfl
    rw [binaryMoveWord, List.singleton_append, evalWord_cons, hs0]; rfl
  | inl j =>
    rw [binaryMoveWord, evalWord_append, evalWord_binary_inl_zero N M D A hrem j]
    by_cases hj : j ∈ D
    · simp only [dite_eq_left hj, ite_eq_left hj]
      have hAval : (A j).val < N := ZMod.val_lt (A j)
      by_cases hr : N - 1 - (A j).val = 0
      · simp only [dite_eq_left hr, Option.bind_some]
        rw [evalWord_binary_inl_rep_one]
        congr 2; simp only [zero_add]
        have : (A j).val = N - 1 := by omega
        rw [← this, ZMod.natCast_zmod_val]
      · simp only [dite_eq_right hr, Option.bind_some]
        rw [evalWord_binary_inr_rep_one]
        have hnotle : ¬ (N - 1 ≤ N - 1 - (A j).val - 1) := by omega
        simp only [dite_eq_right hnotle]
        congr 2
        have hsub : N - 1 - (N - 1 - (A j).val - 1 + 1) = (A j).val := by omega
        rw [hsub, ZMod.natCast_zmod_val]
    · simp [hj]

/-- Raising `binaryMoveWord N` to any power `k` acts as `A^k` on `D` (when `A` preserves `D`). -/
theorem binaryMoveWord_pow_eval (N M : ℕ) [NeZero N] (D : Finset (ZMod N))
    (A : Equiv.Perm (ZMod N)) (hrem : ∀ j ∈ D, N - 1 - (A j).val ≤ M)
    (hAD : ∀ j, j ∈ D ↔ A j ∈ D) :
    ∀ (k : ℕ) (q : ZMod N ⊕ Fin M),
      evalWord (binaryDecoder N M D A) q (wordPow (binaryMoveWord N) k) =
        match q with
        | Sum.inl j => if k = 0 ∨ j ∈ D then some (Sum.inl ((A ^ k) j)) else none
        | Sum.inr _ => if k = 0 then some q else none
  | 0, q => by cases q <;> simp [wordPow, evalWord_nil]
  | k + 1, q => by
    rw [show wordPow (binaryMoveWord N) (k + 1) = binaryMoveWord N ++ wordPow (binaryMoveWord N) k from rfl,
      evalWord_append, binaryMoveWord_eval N M D A hrem q]
    cases q with
    | inr l => simp
    | inl j =>
      by_cases hj : j ∈ D
      · simp only [ite_eq_left hj, Option.bind_some]
        rw [binaryMoveWord_pow_eval N M D A hrem hAD k (Sum.inl (A j))]
        have hAj : A j ∈ D := (hAD j).mp hj
        simp [hj, hAj, pow_succ]
      · simp [hj]

/-- Projection from decoder states to marks: `inl i ↦ i`, `inr l ↦ -(l.val + 1)`. -/
def binaryProj (N M : ℕ) [NeZero N] : ZMod N ⊕ Fin M → ZMod N
  | Sum.inl i => i
  | Sum.inr l => -((l.val + 1 : ℕ) : ZMod N)

/-- On every defined step, `b` projects to `ρ = +1` and `a` projects to `A` (on `D`) followed by `ρ`. -/
theorem binaryProj_step (N M : ℕ) [NeZero N] (D : Finset (ZMod N))
    (A : Equiv.Perm (ZMod N)) (hrem : ∀ j ∈ D, N - 1 - (A j).val ≤ M)
    (q q' : ZMod N ⊕ Fin M) (c : Fin 2)
    (hstep : binaryStep N M D A q c = some q') :
    match c with
    | ⟨1, _⟩ => binaryProj N M q' = binaryProj N M q + 1
    | ⟨0, _⟩ => ∃ j ∈ D, q = Sum.inl j ∧ binaryProj N M q' = A j + 1 := by
  fin_cases c
  · cases q with
    | inr _ => simp only [binaryStep, reduceCtorEq] at hstep
    | inl j =>
      have hj : j ∈ D := by
        by_contra hn; simp [binaryStep, hn] at hstep
      refine ⟨j, hj, rfl, ?_⟩
      simp only [binaryStep, ite_eq_left hj] at hstep
      by_cases hr : N - 1 - (A j).val = 0
      · simp only [ite_eq_left hr, Option.some.injEq] at hstep
        subst hstep
        have hAval : (A j).val = N - 1 := by have := ZMod.val_lt (A j); omega
        simp only [binaryProj]
        rw [← ZMod.natCast_zmod_val (A j), hAval]
        have : ((N - 1 : ℕ) : ZMod N) + 1 = (N : ZMod N) := by
          rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp, ← Nat.cast_add,
            Nat.sub_add_cancel (NeZero.pos N)]
        rw [this]; simp
      · have hlt : N - 1 - (A j).val - 1 < M := by have := hrem j hj; omega
        simp only [ite_eq_right hr, dite_eq_left hlt, Option.some.injEq] at hstep
        subst hstep
        simp only [binaryProj]
        have hsub : N - 1 - (A j).val - 1 + 1 = N - 1 - (A j).val := by omega
        rw [hsub]
        have hAval : (A j).val < N := ZMod.val_lt (A j)
        have : ((N - 1 - (A j).val : ℕ) : ZMod N) + ((A j).val : ZMod N) + 1 = (N : ZMod N) := by
          rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp, ← Nat.cast_add, ← Nat.cast_add]
          congr 1; omega
        rw [ZMod.natCast_zmod_val] at this
        have hN0 : (N : ZMod N) = 0 := by simp
        rw [hN0] at this
        linear_combination -this
  · cases q with
    | inl i =>
      simp only [binaryStep, Option.some.injEq] at hstep
      subst hstep; rfl
    | inr l =>
      cases l with
      | mk lv hlv =>
        cases lv with
        | zero =>
          simp only [binaryStep, Option.some.injEq] at hstep
          subst hstep; simp [binaryProj]
        | succ lv' =>
          simp only [binaryStep, Option.some.injEq] at hstep
          subst hstep
          simp only [binaryProj]
          push_cast; ring

/-! ### Section 3: Rank-2 sharpness family (`D = univ`, `N ≥ 3`, `A = (0 1)`) -/

/-- `Equiv.addRight 1` and `Equiv.swap 0 1` generate all of `Equiv.Perm (ZMod N)` for `N ≥ 2`. -/
theorem perm_closure_addRight_swap (N : ℕ) [NeZero N] (_hN : 2 ≤ N) :
    Subgroup.closure ({Equiv.addRight (1 : ZMod N), Equiv.swap (0 : ZMod N) 1} :
      Set (Equiv.Perm (ZMod N))) = ⊤ := by
  set ρ : Equiv.Perm (ZMod N) := Equiv.addRight (1 : ZMod N)
  set τ : Equiv.Perm (ZMod N) := Equiv.swap (0 : ZMod N) 1
  set G := Subgroup.closure ({ρ, τ} : Set (Equiv.Perm (ZMod N)))
  have hρ : ρ ∈ G := Subgroup.subset_closure (by simp)
  have hτ : τ ∈ G := Subgroup.subset_closure (by simp)
  have hadj : ∀ k : ℕ, Equiv.swap (k : ZMod N) ((k : ZMod N) + 1) ∈ G := by
    intro k
    have hconj : ρ ^ k * τ * (ρ ^ k)⁻¹ = Equiv.swap (k : ZMod N) ((k : ZMod N) + 1) := by
      have hpow : ∀ m : ℕ, ∀ x : ZMod N, (ρ ^ m) x = x + (m : ZMod N) := by
        intro m; induction m with
        | zero => intro x; simp
        | succ m ih => intro x; simp [pow_succ', ρ]; ring
      have hpow_inv : ∀ x : ZMod N, ((ρ ^ k)⁻¹) x = x - (k : ZMod N) := by
        intro x
        have := hpow k (x - (k : ZMod N))
        simpa [Equiv.Perm.inv_def] using (ρ ^ k).injective (by simpa using this.symm)
      ext x
      simp only [Equiv.Perm.mul_apply, hpow, hpow_inv, τ]
      by_cases h1 : x = (k : ZMod N)
      · subst h1; simp [Equiv.swap_apply_left]; ring
      · by_cases h2 : x = (k : ZMod N) + 1
        · subst h2; simp [Equiv.swap_apply_right]
        · have hx0 : x - (k : ZMod N) ≠ 0 := sub_ne_zero.mpr h1
          have hx1 : x - (k : ZMod N) ≠ 1 := by intro h; apply h2; linear_combination h
          rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1,
            Equiv.swap_apply_of_ne_of_ne h1 h2]
          ring
    rw [← hconj]
    exact G.mul_mem (G.mul_mem (G.pow_mem hρ k) hτ) (G.inv_mem (G.pow_mem hρ k))
  have hswap_nat : ∀ d : ℕ, ∀ a : ℕ, Equiv.swap (a : ZMod N) ((a + d + 1 : ℕ) : ZMod N) ∈ G := by
    intro d
    induction d with
    | zero =>
      intro a; simpa [Nat.cast_add] using hadj a
    | succ d ih =>
      intro a
      set x : ZMod N := (a : ZMod N)
      set y : ZMod N := ((a + d + 1 : ℕ) : ZMod N)
      set z : ZMod N := ((a + d + 2 : ℕ) : ZMod N)
      by_cases hxy_eq : x = y
      · have h := hadj (a + d + 1)
        have h1 : ((a + d + 1 : ℕ) : ZMod N) + 1 = z := by simp only [z]; push_cast; ring
        rw [h1] at h; simpa only [← hxy_eq, x, y, z, show a + (d + 1) + 1 = a + d + 2 by omega] using h
      · by_cases hyz_eq : y = z
        · have h := ih a
          simpa only [← hyz_eq, x, y, z, show a + (d + 1) + 1 = a + d + 2 by omega] using h
        · by_cases hxz_eq : x = z
          · simp only [x, z, show a + (d + 1) + 1 = a + d + 2 by omega] at hxz_eq ⊢
            rw [hxz_eq, Equiv.swap_self]; exact G.one_mem
          · have hxy : Equiv.swap x y ∈ G := ih a
            have hyz : Equiv.swap y z ∈ G := by
              have h := hadj (a + d + 1)
              have h1 : ((a + d + 1 : ℕ) : ZMod N) + 1 = z := by simp only [z]; push_cast; ring
              rwa [h1] at h
            have hcomp : Equiv.swap y z * Equiv.swap x y * Equiv.swap y z = Equiv.swap x z := by
              ext w
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
              split_ifs <;> simp_all
            have hmem : Equiv.swap x z ∈ G := by
              rw [← hcomp]; exact G.mul_mem (G.mul_mem hyz hxy) hyz
            simpa [x, z, show a + (d + 1) + 1 = a + d + 2 by omega] using hmem
  have hswap : ∀ a b : ZMod N, Equiv.swap a b ∈ G := by
    intro a b
    by_cases hab : a = b
    · rw [hab, Equiv.swap_self]; exact G.one_mem
    · rcases lt_or_gt_of_ne (fun h => hab (ZMod.val_injective N h)) with hlt | hgt
      · have h := hswap_nat (b.val - a.val - 1) a.val
        have heq : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
        rw [heq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
        exact h
      · have h := hswap_nat (a.val - b.val - 1) b.val
        have heq : b.val + (a.val - b.val - 1) + 1 = a.val := by omega
        rw [heq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
        rwa [Equiv.swap_comm]
  rw [eq_top_iff]
  intro σ _
  have hcl_swap : Subgroup.closure {p : Equiv.Perm (ZMod N) | p.IsSwap} ≤ G := by
    apply (Subgroup.closure_le _).mpr
    rintro p ⟨a, b, _, rfl⟩
    exact hswap a b
  have hcl_top : Subgroup.closure {p : Equiv.Perm (ZMod N) | p.IsSwap} = ⊤ :=
    Equiv.Perm.closure_isSwap
  rw [hcl_top] at hcl_swap
  exact hcl_swap (Subgroup.mem_top σ)

/-- Rank-2 sharpness family (§3): for every `N ≥ 3`, `rank2Code N` is a binary bifix code of
size `N + 1`, degree `N`, transitive syntactic group `S_N`, and exact rank `k = 2`. -/
theorem rank2_sharpness (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    (rank2Code N).card = N + 1 ∧
    IsBifixCode (rank2Code N : Set (List (Fin 2))) ∧
    HasSyntacticGroupRank (rank2Code N : Set (List (Fin 2))) N 2 ∧
    (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto (Fin 2) Q) (e : Q → Option Q)
      (H : Subgroup (Equiv.Perm (pIm e))),
        IsTrimMinimalFor A (rank2Code N : Set (List (Fin 2))) ∧
        IsIdempotent A e ∧
        (pIm e).ncard = N ∧
        (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
        IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
        HasMinGenCount H 2 ∧
        Nonempty (H ≃* Equiv.Perm (ZMod N))) := by
  have hcard : (rank2Code N).card = N + 1 := by
    rw [rank2Code, binaryCode_card, Finset.card_univ, ZMod.card]; omega
  have hbifix : IsBifixCode (rank2Code N : Set (List (Fin 2))) :=
    binaryCode_isBifixCode N Finset.univ (Equiv.swap 0 1)
  have : Fact (1 < N) := ⟨by omega⟩
  let A := Equiv.swap (0 : ZMod N) 1
  let B := binaryDecoder N (N - 1) Finset.univ A
  have htrim : IsTrimMinimalFor B (rank2Code N : Set (List (Fin 2))) :=
    binaryDecoder_isTrimMinimalFor N (N - 1) Finset.univ A le_rfl
      (fun _ _ => by omega)
      (fun l hl1 hlM => ⟨A⁻¹ 0, Finset.mem_univ _, by simp; omega⟩)
      (fun _ => Finset.mem_univ _)
  let fw := wordPow (binaryMoveWord N) 2
  let e := syntaxMorph B fw
  have hA2 : A ^ 2 = 1 := by simp [A, sq, Equiv.swap_mul_self]
  have he_eval : ∀ q : ZMod N ⊕ Fin (N - 1), e q =
      match q with
      | Sum.inl i => some (Sum.inl i)
      | Sum.inr _ => none := by
    intro q
    change evalWord B q (wordPow (binaryMoveWord N) 2) = _
    rw [binaryMoveWord_pow_eval N (N - 1) Finset.univ A (fun _ _ => by omega) (fun _ => by simp) 2 q]
    cases q with
    | inl i => simp [hA2]
    | inr l => simp
  have he : IsIdempotent B e := ⟨⟨fw, rfl⟩, funext fun q => by
    cases q with
    | inl i => simp [pMul, he_eval]
    | inr l => simp [pMul, he_eval]⟩
  have hpIm : pIm e = {q | ∃ i : ZMod N, q = Sum.inl i} := by
    ext q; constructor
    · rintro ⟨p, hp⟩
      cases p with
      | inl i => rw [he_eval] at hp; exact ⟨i, (Option.some.inj hp).symm⟩
      | inr l => rw [he_eval] at hp; simp at hp
    · rintro ⟨i, rfl⟩; exact ⟨Sum.inl i, he_eval (Sum.inl i)⟩
  let eqI : ZMod N ≃ pIm e :=
    { toFun := fun i => ⟨Sum.inl i, hpIm ▸ ⟨i, rfl⟩⟩
      invFun := fun q => match q with | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, hq⟩ => by rw [hpIm] at hq; simp at hq
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨q, hq⟩; rw [hpIm] at hq; obtain ⟨i, rfl⟩ := hq; rfl }
  have hd : (pIm e).ncard = N := by
    have : Fintype (pIm e) := Fintype.ofEquiv (ZMod N) eqI
    rw [Set.ncard_eq_toFinset_card']
    simp [Fintype.card_congr eqI.symm, ZMod.card]
  have hfinI : (pIm e).Finite := Set.toFinite _
  let H : Subgroup (Equiv.Perm (pIm e)) := ⊤
  let hlift : Equiv.Perm (ZMod N) ≃* Equiv.Perm (pIm e) :=
    { toEquiv := eqI.permCongr
      map_mul' := fun f g => by ext x; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }
  have hH_eq : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet B e := by
    ext σ; simp only [H, Subgroup.coe_top, Set.mem_univ, true_iff]
    let G := maxSubgroup B e he hfinI
    have hρ_mem : hlift (Equiv.addRight (1 : ZMod N)) ∈ G := by
      change _ ∈ maxSubgroupPermSet B e
      rw [maxSubgroupPermSet_iff_words he hfinI]
      refine ⟨[1], fun q => ?_⟩
      obtain ⟨i, rfl⟩ := eqI.surjective q
      simp [hlift, eqI, syntaxMorph, evalWord_singleton, B, binaryDecoder, binaryStep]
    have hτ_mem : hlift (Equiv.swap (0 : ZMod N) 1) ∈ G := by
      change _ ∈ maxSubgroupPermSet B e
      rw [maxSubgroupPermSet_iff_words he hfinI]
      refine ⟨binaryMoveWord N, fun q => ?_⟩
      obtain ⟨i, rfl⟩ := eqI.surjective q
      simpa [hlift, eqI, syntaxMorph, A] using binaryMoveWord_eval N (N - 1) Finset.univ A
        (fun _ _ => by omega) (Sum.inl i)
    have htop : Subgroup.closure ({hlift (Equiv.addRight 1), hlift (Equiv.swap 0 1)} :
        Set (Equiv.Perm (pIm e))) = ⊤ := by
      have := congrArg (Subgroup.map hlift.toMonoidHom) (perm_closure_addRight_swap N (by omega))
      simpa [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top] using this
    have hle : (⊤ : Subgroup (Equiv.Perm (pIm e))) ≤ G := by
      rw [← htop]; apply (Subgroup.closure_le _).mpr
      rintro g (rfl | rfl) <;> assumption
    exact hle (Subgroup.mem_top σ)
  have htrans : IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) := by
    intro x y; exact ⟨Equiv.swap x y, Subgroup.mem_top _, Equiv.swap_apply_left x y⟩
  have hrank_top : HasMinGenCount (⊤ : Subgroup (Equiv.Perm (ZMod N))) 2 := by
    refine ⟨?_, ?_⟩
    · let ρ : Equiv.Perm (ZMod N) := Equiv.addRight 1
      let τ : Equiv.Perm (ZMod N) := Equiv.swap 0 1
      have hne : ρ ≠ τ := by
        intro h
        have := congrArg (fun p => p 2) h
        have h20 : (2 : ZMod N) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0
          rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this; omega
        have h21 : (2 : ZMod N) ≠ 1 := by
          intro h1; have := congrArg ZMod.val h1
          have hv1 : (1 : ZMod N).val = 1 := by rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hv1] at this; omega
        have h32 : (2 : ZMod N) + 1 ≠ 2 := by
          intro heq; have h10 : (1 : ZMod N) = 0 := by linear_combination heq
          have := congrArg ZMod.val h10; have hv1 : (1 : ZMod N).val = 1 := by rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [hv1, ZMod.val_zero] at this; omega
        simp [ρ, τ, Equiv.swap_apply_of_ne_of_ne h20 h21] at this
        -- closed by simp above
      refine ⟨{ρ, τ}, by rw [Finset.card_pair hne], ?_⟩
      simpa [Finset.coe_insert, Finset.coe_singleton, ρ, τ] using perm_closure_addRight_swap N (by omega)
    · intro S hS
      by_contra hlt; push Not at hlt
      have hcomm : ∀ x y : Equiv.Perm (ZMod N), x * y = y * x := by
        have hle_one_gen : S.card = 0 ∨ ∃ g, S = {g} := by
          by_cases h0 : S.card = 0
          · exact Or.inl h0
          · obtain ⟨g, hg⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
            right; refine ⟨g, Finset.eq_singleton_iff_unique_mem.mpr
              ⟨hg, fun h hh => Finset.card_le_one.mp (by omega) h hh g hg⟩⟩
        rcases hle_one_gen with h0 | ⟨g, rfl⟩
        · have hempty : S = ∅ := Finset.card_eq_zero.mp h0
          rw [hempty, Finset.coe_empty, Subgroup.closure_empty] at hS
          intro x y
          have hx : x = 1 := Subgroup.mem_bot.mp (hS ▸ Subgroup.mem_top x)
          have hy : y = 1 := Subgroup.mem_bot.mp (hS ▸ Subgroup.mem_top y)
          simp [hx, hy]
        · intro x y
          have hcl_g : Subgroup.closure ({g} : Set (Equiv.Perm (ZMod N))) = ⊤ := by
            rw [← Finset.coe_singleton]; exact hS
          have hx : x ∈ Subgroup.zpowers g := by rw [Subgroup.zpowers_eq_closure, hcl_g]; exact Subgroup.mem_top x
          have hy : y ∈ Subgroup.zpowers g := by rw [Subgroup.zpowers_eq_closure, hcl_g]; exact Subgroup.mem_top y
          obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
          rw [← zpow_add, add_comm, zpow_add]
      have hv1 : (1 : ZMod N).val = 1 := by rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have h01 : (0 : ZMod N) ≠ 1 := by
        intro h0; have := congrArg ZMod.val h0; rw [ZMod.val_zero, hv1] at this; omega
      have h12 : (1 : ZMod N) ≠ 2 := by
        intro h0; have := congrArg ZMod.val h0
        have hv2 : (2 : ZMod N).val = 2 := by rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [hv1, hv2] at this; omega
      have h02 : (0 : ZMod N) ≠ 2 := by
        intro h0; have := congrArg ZMod.val h0
        have hv2 : (2 : ZMod N).val = 2 := by rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [ZMod.val_zero, hv2] at this; omega
      have hc := congrArg (fun p => p 0) (hcomm (Equiv.swap (0 : ZMod N) 1) (Equiv.swap 1 2))
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h01 h02] at hc
      exact h12 hc
  have hrank_H : HasMinGenCount H 2 := hasMinGenCount_top_of_mulEquiv hlift hrank_top
  let isoSN : H ≃* Equiv.Perm (ZMod N) := Subgroup.topEquiv.trans hlift.symm
  exact ⟨hcard, hbifix,
    ⟨ZMod N ⊕ Fin (N - 1), inferInstance, B, e, H, htrim, he, hd, by omega, hH_eq, htrans, hrank_H⟩,
    ⟨ZMod N ⊕ Fin (N - 1), inferInstance, B, e, H, htrim, he, hd, hH_eq, htrans, hrank_H, ⟨isoSN⟩⟩⟩

/-! ### Section 3: One-word cyclic code `{b^d}` -/

theorem cyclicCode_rank (d : ℕ) [NeZero d] :
    (cyclicCode d).card = 1 ∧
    IsBifixCode (cyclicCode d : Set (List (Fin 2))) ∧
    HasSyntacticGroupRank (cyclicCode d : Set (List (Fin 2))) d (if d = 1 then 0 else 1) ∧
    (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto (Fin 2) Q) (e : Q → Option Q)
      (H : Subgroup (Equiv.Perm (pIm e))),
        IsTrimMinimalFor A (cyclicCode d : Set (List (Fin 2))) ∧
        IsIdempotent A e ∧
        (pIm e).ncard = d ∧
        (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
        IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
        HasMinGenCount H (if d = 1 then 0 else 1) ∧
        Nonempty (H ≃* Multiplicative (ZMod d))) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hcard : (cyclicCode d).card = 1 := by simp [cyclicCode]
  have hbifix : IsBifixCode (cyclicCode d : Set (List (Fin 2))) := by
    have hne : ∀ w ∈ (cyclicCode d : Set (List (Fin 2))), w ≠ [] := by
      intro w hw; simp [cyclicCode] at hw; subst hw
      intro h; have := congrArg List.length h; simp at this; omega
    refine ⟨⟨hne, fun u hu v hv _ => by simp [cyclicCode] at hu hv; rw [hu, hv]⟩,
            ⟨hne, fun u hu v hv _ => by simp [cyclicCode] at hu hv; rw [hu, hv]⟩⟩
  let A : PartialDetAuto (Fin 2) (ZMod d) :=
    ⟨fun i c => if c = 1 then some (i + 1) else none, 0, fun i => i = 0⟩
  have heval_b : ∀ (i : ZMod d) (k : ℕ),
      evalWord A i (List.replicate k 1) = some (i + (k : ZMod d)) := by
    intro i k; induction k generalizing i with
    | zero => simp [evalWord_nil]
    | succ k ih =>
      rw [List.replicate_succ, evalWord_cons]
      change (some (i + 1)).bind (fun q' => evalWord A q' (List.replicate k 1)) = _
      rw [Option.bind_some, ih (i + 1)]
      exact congrArg some (by push_cast; ring)
  have htrim : IsTrimMinimalFor A (cyclicCode d : Set (List (Fin 2))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; exact ⟨List.replicate i.val 1, by simpa using heval_b 0 i.val⟩
    · intro i
      refine ⟨List.replicate (d - i.val) 1, 0, ?_, rfl⟩
      rw [heval_b]
      have hlt := ZMod.val_lt i
      rw [show (i + ((d - i.val : ℕ) : ZMod d)) = ((i.val + (d - i.val) : ℕ) : ZMod d) by
        push_cast; simp, Nat.add_sub_of_le (le_of_lt hlt)]
      simp
    · intro w; constructor
      · rintro ⟨qf, hqf, hacc⟩
        subst hacc
        have hall : ∀ u : List (Fin 2), ∀ i : ZMod d,
            evalWord A i u = some 0 → u = List.replicate u.length 1 := by
          intro u; induction u with
          | nil => intro _ _; rfl
          | cons c r ih =>
            intro i h; fin_cases c
            · simp [evalWord_cons, A] at h
            · simp only [Fin.mk_one, evalWord_cons, A] at h
              rw [List.length_cons, List.replicate_succ]; congr 1; exact ih (i + 1) h
        have hw_rep := hall w 0 hqf
        rw [hw_rep, heval_b] at hqf
        have h0 : (w.length : ZMod d) = 0 := by simpa [A] using hqf
        have hdvd : d ∣ w.length := (ZMod.natCast_eq_zero_iff w.length d).mp h0
        obtain ⟨m, hm⟩ := hdvd
        refine ⟨List.replicate m (List.replicate d 1), by simp [cyclicCode], ?_⟩
        rw [hw_rep, hm]
        clear hw_rep hqf h0 hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.replicate_succ, List.flatten_cons, show d * (m + 1) = d + d * m by ring, List.replicate_add]
          congr 1
      · rintro ⟨l, hl, rfl⟩
        refine ⟨0, ?_, rfl⟩
        induction l with
        | nil => rfl
        | cons u r ih =>
          have hu : u = List.replicate d 1 := by simpa [cyclicCode] using hl u (List.mem_cons_self ..)
          subst hu
          rw [List.flatten_cons, evalWord_append, heval_b]
          simp [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    · intro i j hiff
      have hi : acceptsFrom A i (List.replicate (d - i.val) 1) := by
        refine ⟨0, ?_, rfl⟩; rw [heval_b]
        have hlt := ZMod.val_lt i
        rw [show (i + ((d - i.val : ℕ) : ZMod d)) = ((i.val + (d - i.val) : ℕ) : ZMod d) by
          push_cast; simp, Nat.add_sub_of_le (le_of_lt hlt)]
        simp
      obtain ⟨qf, hj, hacc⟩ := (hiff _).mp hi
      subst hacc; rw [heval_b] at hj
      have h1 : i + ((d - i.val : ℕ) : ZMod d) = 0 := by
        have hlt := ZMod.val_lt i
        rw [show (i + ((d - i.val : ℕ) : ZMod d)) = ((i.val + (d - i.val) : ℕ) : ZMod d) by
          push_cast; simp, Nat.add_sub_of_le (le_of_lt hlt)]
        simp
      exact add_right_cancel (h1.trans (Option.some.inj hj).symm)
  let e : ZMod d → Option (ZMod d) := pOne
  have he : IsIdempotent A e := ⟨⟨[], rfl⟩, rfl⟩
  have hfinI : (pIm e).Finite := Set.toFinite _
  have hpIm : pIm e = Set.univ := by ext i; exact ⟨fun _ => trivial, fun _ => ⟨i, rfl⟩⟩
  have hd_eq : (pIm e).ncard = d := by rw [hpIm, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  let ρ : Equiv.Perm (pIm e) :=
    { toFun := fun q => ⟨q.1 + 1, ⟨q.1 + 1, rfl⟩⟩
      invFun := fun q => ⟨q.1 - 1, ⟨q.1 - 1, rfl⟩⟩
      left_inv := fun q => Subtype.ext (by simp)
      right_inv := fun q => Subtype.ext (by simp) }
  let H : Subgroup (Equiv.Perm (pIm e)) := Subgroup.zpowers ρ
  have hρ_pow : ∀ (m : ℕ) (q : pIm e), ((ρ ^ m) q).1 = q.1 + (m : ZMod d) := by
    intro m; induction m with
    | zero => intro q; simp
    | succ m ih => intro q; simp [pow_succ', ih, ρ]; ring
  have hH_eq : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e := by
    ext σ; rw [maxSubgroupPermSet_iff_words he hfinI]
    constructor
    · rintro ⟨m, rfl⟩
      have hnn : 0 ≤ m % (orderOf ρ : ℤ) := Int.emod_nonneg m (by have := orderOf_pos ρ; omega)
      let n := (m % (orderOf ρ : ℤ)).toNat
      have hn : ρ ^ n = ρ ^ m := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]; exact zpow_mod_orderOf ρ m
      refine ⟨List.replicate n 1, fun q => ?_⟩
      change evalWord A q.1 (List.replicate n 1) = some (((ρ ^ m) q).1)
      rw [← hn, heval_b, hρ_pow]
    · rintro ⟨w, hw⟩
      have hall : ∀ u : List (Fin 2), ∀ i : ZMod d,
          (evalWord A i u).isSome → u = List.replicate u.length 1 := by
        intro u; induction u with
        | nil => intro _ _; rfl
        | cons c r ih =>
          intro i h; fin_cases c
          · simp [evalWord_cons, A] at h
          · simp only [Fin.mk_one, evalWord_cons, A] at h
            rw [List.length_cons, List.replicate_succ]; congr 1; exact ih (i + 1) h
      have hw_rep := hall w 0 (by have h := hw ⟨0, hpIm ▸ Set.mem_univ _⟩; rw [show evalWord A 0 w = syntaxMorph A w 0 from rfl, h]; rfl)
      refine ⟨(w.length : ℤ), ?_⟩
      ext q
      have h1 := hw q
      rw [hw_rep, syntaxMorph, heval_b] at h1
      change ((ρ ^ (w.length : ℤ)) q).1 = (σ q).1; rw [zpow_natCast, hρ_pow]; exact Option.some.inj h1
  have htrans : IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) := by
    intro x y
    refine ⟨ρ ^ (y.1 - x.1).val, ⟨((y.1 - x.1).val : ℤ), rfl⟩, Subtype.ext ?_⟩
    rw [hρ_pow, ZMod.natCast_zmod_val]; ring
  have hrank : HasMinGenCount H (if d = 1 then 0 else 1) := by
    by_cases hd1 : d = 1
    · subst hd1
      have hρ1 : ρ = 1 := by ext q; apply Subsingleton.elim
      have hHbot : H = ⊥ := by simp [H, hρ1]
      simp only
      exact ⟨⟨∅, rfl, by simp [hHbot]⟩, fun _ _ => Nat.zero_le _⟩
    · simp only [ite_eq_right hd1]
      have hρ_ne : ρ ≠ 1 := by
        intro h
        have := congrArg (fun p => (p ⟨0, hpIm ▸ Set.mem_univ _⟩).1) h
        simp [ρ] at this
        have hv1 : (1 : ZMod d).val = 1 := by rw [show (1 : ZMod d) = ((1 : ℕ) : ZMod d) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have := congrArg ZMod.val this; rw [hv1, ZMod.val_zero] at this; omega
      refine ⟨⟨{ρ}, rfl, by simpa [H] using (Subgroup.zpowers_eq_closure ρ).symm⟩, ?_⟩
      intro S hS
      by_contra hlt; push Not at hlt
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hS0, Finset.coe_empty, Subgroup.closure_empty] at hS
      exact hρ_ne (Subgroup.mem_bot.mp (hS ▸ Subgroup.mem_zpowers ρ))
  have hρ_d : ρ ^ d = 1 := by
    ext q; change ((ρ ^ d) q).1 = q.1; rw [hρ_pow]; simp
  let fCd : Multiplicative (ZMod d) →* H :=
    { toFun := fun x => ⟨ρ ^ (Multiplicative.toAdd x).val, ⟨((Multiplicative.toAdd x).val : ℤ), zpow_natCast ρ _⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        ext q
        change ((ρ ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val)) q).1 =
          (((ρ ^ (Multiplicative.toAdd x).val) * (ρ ^ (Multiplicative.toAdd y).val)) q).1
        rw [Equiv.Perm.mul_apply, hρ_pow, hρ_pow, hρ_pow,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring) }
  have hfCd_inj : Function.Injective fCd := by
    intro x y h
    have h1 := congrArg (fun g : H => (g.1 ⟨0, hpIm ▸ Set.mem_univ _⟩).1) h
    simp only [fCd, MonoidHom.coe_mk, OneHom.coe_mk, hρ_pow, zero_add, ZMod.natCast_zmod_val] at h1
    exact Multiplicative.toAdd.injective h1
  have hfCd_surj : Function.Surjective fCd := by
    rintro ⟨σ, ⟨m, rfl⟩⟩
    have hnn : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m (by omega)
    let a : ZMod d := ((m % (d : ℤ)).toNat : ZMod d)
    refine ⟨Multiplicative.ofAdd a, Subtype.ext ?_⟩
    change ρ ^ a.val = ρ ^ m
    have haval : a.val = (m % (d : ℤ)).toNat := by
      simp only [a, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (by
        have := Int.emod_lt_of_pos m (show (0 : ℤ) < d by omega); omega)
    rw [haval, ← zpow_natCast, Int.toNat_of_nonneg hnn]
    exact (by
      have hdiv : m = (d : ℤ) * (m / (d : ℤ)) + m % (d : ℤ) := (Int.mul_ediv_add_emod m d).symm
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hρ_d, one_zpow, one_mul])
  let isoCd : H ≃* Multiplicative (ZMod d) := (MulEquiv.ofBijective fCd ⟨hfCd_inj, hfCd_surj⟩).symm
  exact ⟨hcard, hbifix,
    ⟨ZMod d, inferInstance, A, e, H, htrim, he, hd_eq, by omega, hH_eq, htrans, hrank⟩,
    ⟨ZMod d, inferInstance, A, e, H, htrim, he, hd_eq, hH_eq, htrans, hrank, ⟨isoCd⟩⟩⟩

/-! ### Sections 4–5: Even-`N` omission graph and tree-access generation -/

open scoped Classical in
/-- For even `N = 2m` (`m ≥ 2`), `D = nonzeroMarks N`, and `A` fixing `0` with `A^ord = 1`,
`f b^m f b^m` is an idempotent whose image is `Sum.inl '' evenActiveSet m` (size `2m - 2`). -/
theorem even_idempotent_props (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A : Equiv.Perm (ZMod (2 * m))) (hA0 : A 0 = 0)
    (ord : ℕ) (hord_pos : 0 < ord) (hAord : A ^ ord = 1) :
    let N := 2 * m
    let D := nonzeroMarks N
    let B := binaryDecoder N (N - 2) D A
    let f := wordPow (binaryMoveWord N) ord
    let ew := f ++ List.replicate m 1 ++ f ++ List.replicate m 1
    let e := syntaxMorph B ew
    IsTrimMinimalFor B (binaryCode N D A : Set (List (Fin 2))) ∧
    IsIdempotent B e ∧
    (∀ q : ZMod N ⊕ Fin (N - 2), e q =
      match q with
      | Sum.inl x => if x ∈ evenActiveSet m then some (Sum.inl x) else none
      | Sum.inr _ => none) ∧
    pIm e = Sum.inl '' evenActiveSet m ∧
    (pIm e).ncard = 2 * m - 2 := by
  classical
  intro N D B f ew e
  have hAD : ∀ j, j ∈ D ↔ A j ∈ D := by
    intro j; simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hj h => hj (A.injective (h.trans hA0.symm)), fun hAj h => hAj (h ▸ hA0)⟩
  have hrem : ∀ j ∈ D, N - 1 - (A j).val ≤ N - 2 := by
    intro j hj
    have hAj_ne : A j ≠ 0 := (Finset.mem_erase.mp ((hAD j).mp hj)).1
    have hpos : 0 < (A j).val := Nat.pos_of_ne_zero fun h => hAj_ne (ZMod.val_injective N (by simp [h]))
    omega
  have : Fact (1 < N) := ⟨by omega⟩
  have hreach_tail : ∀ l : ℕ, 1 ≤ l → l ≤ N - 2 → ∃ j ∈ D, l ≤ N - 1 - (A j).val := by
    intro l _ hl
    refine ⟨A⁻¹ 1, ?_, ?_⟩
    · simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
      intro h0
      have h10 : (1 : ZMod N) = 0 := by simpa [hA0] using congrArg A h0
      have := congrArg ZMod.val h10
      have hv1 : (1 : ZMod N).val = 1 := by rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hv1, ZMod.val_zero] at this; omega
    · have hv1 : (1 : ZMod N).val = 1 := by rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [show A (A⁻¹ 1) = 1 from A.apply_symm_apply 1, hv1]; omega
  have htail_mark : ∀ l : Fin (N - 2), (-((l.val + 1 : ℕ) : ZMod N)) ∈ D := by
    intro l
    simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h0
    have hpos : ((l.val + 1 : ℕ) : ZMod N) = 0 := neg_eq_zero.mp h0
    have hval := congrArg ZMod.val hpos
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : l.val + 1 < N), ZMod.val_zero] at hval
    omega
  have htrim : IsTrimMinimalFor B (binaryCode N D A : Set (List (Fin 2))) :=
    binaryDecoder_isTrimMinimalFor N (N - 2) D A (by omega) hrem hreach_tail htail_mark
  have he_eval : ∀ q : ZMod N ⊕ Fin (N - 2), e q =
      match q with
      | Sum.inl x => if x ∈ evenActiveSet m then some (Sum.inl x) else none
      | Sum.inr _ => none := by
    intro q
    change evalWord B q (f ++ List.replicate m 1 ++ f ++ List.replicate m 1) = _
    rw [evalWord_append, evalWord_append, evalWord_append]
    rw [binaryMoveWord_pow_eval N (N - 2) D A hrem hAD ord q]
    cases q with
    | inr l => simp [show ord ≠ 0 by omega]
    | inl x =>
      simp only [hAord, Equiv.Perm.coe_one, id_eq, show ord ≠ 0 by omega, false_or]
      by_cases hx0 : x = 0
      · subst hx0; rw [ite_eq_right (by simp [D, nonzeroMarks]), ite_eq_right (fun h => h.1 rfl)]; rfl
      · have hxD : x ∈ D := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
        simp only [ite_eq_left hxD, Option.bind_some]
        rw [evalWord_binary_inl_rep_one, Option.bind_some]
        rw [binaryMoveWord_pow_eval N (N - 2) D A hrem hAD ord (Sum.inl (x + (m : ZMod N)))]
        simp only [hAord, Equiv.Perm.coe_one, id_eq, show ord ≠ 0 by omega, false_or]
        have hm2 : (m : ZMod N) + (m : ZMod N) = 0 := by
          rw [← Nat.cast_add, show m + m = 2 * m by omega]; simp [N]
        have hxm_iff : x + (m : ZMod N) = 0 ↔ x = (m : ZMod N) := by
          constructor
          · intro h; linear_combination h - hm2
          · rintro rfl; exact hm2
        by_cases hxm : x = (m : ZMod N)
        · have hnotD : x + (m : ZMod N) ∉ D := by simp [D, nonzeroMarks, hxm_iff.mpr hxm]
          rw [ite_eq_right hnotD, ite_eq_right (fun h => h.2 hxm)]; rfl
        · have hmem : x + (m : ZMod N) ∈ D := Finset.mem_erase.mpr ⟨fun h => hxm (hxm_iff.mp h), Finset.mem_univ _⟩
          simp only [ite_eq_left hmem, Option.bind_some]
          rw [evalWord_binary_inl_rep_one]
          have hsum : x + (m : ZMod N) + (m : ZMod N) = x := by linear_combination hm2
          rw [hsum, ite_eq_left ⟨hx0, hxm⟩]
  have he : IsIdempotent B e := ⟨⟨ew, rfl⟩, funext fun q => by
    cases q with
    | inr _ => simp [pMul, he_eval]
    | inl x =>
      by_cases hx : x ∈ evenActiveSet m
      · simp [pMul, he_eval, hx]
      · simp [pMul, he_eval, hx]⟩
  have hpIm : pIm e = Sum.inl '' evenActiveSet m := by
    ext q; constructor
    · rintro ⟨p, hp⟩
      cases p with
      | inr _ => rw [he_eval] at hp; simp at hp
      | inl x =>
        rw [he_eval] at hp
        by_cases hx : x ∈ evenActiveSet m
        · simp [hx] at hp; exact ⟨x, hx, hp⟩
        · simp [hx] at hp
    · rintro ⟨x, hx, rfl⟩; exact ⟨Sum.inl x, by simp [he_eval, hx]⟩
  have hcard : (pIm e).ncard = 2 * m - 2 := by
    rw [hpIm, Set.ncard_image_of_injective _ Sum.inl_injective]
    have hfin : (evenActiveSet m : Set (ZMod N)) =
        ((Finset.univ.erase (0 : ZMod N)).erase (m : ZMod N) : Set (ZMod N)) := by
      ext x; simp [evenActiveSet, and_comm]
    have hm_ne : (m : ZMod N) ≠ 0 := by
      intro h; have := congrArg ZMod.val h
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m < N)] at this; omega
    rw [hfin, Set.ncard_coe_finset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  exact ⟨htrim, he, he_eval, hpIm, hcard⟩

/-- Restrict a permutation of `ZMod (2m)` preserving `evenActiveSet m` to `Equiv.Perm (evenActiveSet m)`. -/
def restrictActive {m : ℕ} [NeZero m] (π : Equiv.Perm (ZMod (2 * m)))
    (h : ∀ x : ZMod (2 * m), x ∈ evenActiveSet m ↔ π x ∈ evenActiveSet m) :
    Equiv.Perm (evenActiveSet m) where
  toFun x := ⟨π x.1, (h x.1).mp x.2⟩
  invFun x := ⟨π⁻¹ x.1, (h (π⁻¹ x.1)).mpr (by simp)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

/-- Even-`N` omission-graph reduction and tree-access generation lemma (§§4–5). -/
theorem even_omission_tree_gen (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A : Equiv.Perm (ZMod (2 * m))) (hA0 : A 0 = 0)
    (ord : ℕ) (_hord_pos : 0 < ord) (_hAord : A ^ ord = 1)
    (P : ZMod (2 * m) → Prop)
    (hP_base : P (m : ZMod (2 * m)))
    (hP_A : ∀ j ∈ nonzeroMarks (2 * m), P j → P (A j))
    (hP_B : ∀ j ∈ nonzeroMarks (2 * m), P j → P (-j))
    (t : ZMod (2 * m) → Equiv.Perm (ZMod (2 * m)))
    (ht_base : t (m : ZMod (2 * m)) = 1)
    (ht_map : ∀ j ∈ nonzeroMarks (2 * m), P j → ∀ x : ZMod (2 * m),
      x ∈ evenActiveSet m ↔ t j x ≠ 0 ∧ t j x ≠ j)
    (G : Subgroup (Equiv.Perm (evenActiveSet m)))
    (hG_A : ∀ j ∈ nonzeroMarks (2 * m), P j → ∀ (h : ∀ x, x ∈ evenActiveSet m ↔
        ((t (A j))⁻¹ * A * t j) x ∈ evenActiveSet m),
      restrictActive ((t (A j))⁻¹ * A * t j) h ∈ G)
    (hG_B : ∀ j ∈ nonzeroMarks (2 * m), P j → ∀ (h : ∀ x, x ∈ evenActiveSet m ↔
        ((t (-j))⁻¹ * Equiv.addRight (-j) * t j) x ∈ evenActiveSet m),
      restrictActive ((t (-j))⁻¹ * Equiv.addRight (-j) * t j) h ∈ G) :
    let N := 2 * m
    let D := nonzeroMarks N
    let B := binaryDecoder N (N - 2) D A
    ∀ (π : Equiv.Perm (ZMod N)) (hπ : ∀ x, x ∈ evenActiveSet m ↔ π x ∈ evenActiveSet m),
      (∃ w : List (Fin 2), ∀ x ∈ evenActiveSet m, evalWord B (Sum.inl x) w = some (Sum.inl (π x))) →
      restrictActive π hπ ∈ G := by
  classical
  intro N D B π hπ ⟨w, hw⟩
  have hAD : ∀ j, j ∈ D ↔ A j ∈ D := by
    intro j; simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hj h => hj (A.injective (h.trans hA0.symm)), fun hAj h => hAj (h ▸ hA0)⟩
  have hrem : ∀ j ∈ D, N - 1 - (A j).val ≤ N - 2 := by
    intro j hj
    have hAj_ne : A j ≠ 0 := (Finset.mem_erase.mp ((hAD j).mp hj)).1
    have hpos : 0 < (A j).val := Nat.pos_of_ne_zero fun h => hAj_ne (ZMod.val_injective N (by simp [h]))
    omega
  have hinv : ∀ (u : List (Fin 2)) (r j : ZMod N) (hj : j ∈ D) (hPj : P j) (g : G)
      (state : ZMod N → ZMod N ⊕ Fin (N - 2)),
      (∀ x : evenActiveSet m, binaryProj N (N - 2) (state x.1) = t j (g.1 x).1 + r) →
      (∀ x ∈ evenActiveSet m, ∃ q', evalWord B (state x) u = some q') →
      ∃ (r' j' : ZMod N) (hj' : j' ∈ D) (_ : P j') (g' : G),
        ∀ x : evenActiveSet m,
          ∃ q', evalWord B (state x.1) u = some q' ∧
            binaryProj N (N - 2) q' = t j' (g'.1 x).1 + r' := by
    intro u
    induction u with
    | nil =>
      intro r j hj hPj g state hproj _
      exact ⟨r, j, hj, hPj, g, fun x => ⟨state x.1, rfl, hproj x⟩⟩
    | cons c rest ih =>
      intro r j hj hPj g state hproj hdef
      have hstep_ex : ∀ x ∈ evenActiveSet m, ∃ q₁, binaryStep N (N - 2) D A (state x) c = some q₁ := by
        intro x hx
        obtain ⟨q', hq'⟩ := hdef x hx
        rw [evalWord_cons] at hq'
        cases hs : binaryStep N (N - 2) D A (state x) c with
        | none => change (B.step (state x) c).bind _ = some q' at hq'; rw [show B.step (state x) c = none from hs] at hq'; simp at hq'
        | some q₁ => exact ⟨q₁, rfl⟩
      let state₁ : ZMod N → ZMod N ⊕ Fin (N - 2) := fun x =>
        if hx : x ∈ evenActiveSet m then (hstep_ex x hx).choose else Sum.inl 0
      have hstep₁ : ∀ x ∈ evenActiveSet m, binaryStep N (N - 2) D A (state x) c = some (state₁ x) := by
        intro x hx; simp only [state₁, dite_eq_left hx]; exact (hstep_ex x hx).choose_spec
      have hdef₁ : ∀ x ∈ evenActiveSet m, ∃ q', evalWord B (state₁ x) rest = some q' := by
        intro x hx
        obtain ⟨q', hq'⟩ := hdef x hx
        rw [evalWord_cons, show B.step (state x) c = some (state₁ x) from hstep₁ x hx] at hq'
        exact ⟨q', hq'⟩
      fin_cases c
      · have h0_om : r = 0 ∨ r + j = 0 := by
          by_contra hboth; push Not at hboth
          have h0_mem : 0 - r ≠ 0 ∧ 0 - r ≠ j := ⟨sub_ne_zero.mpr hboth.1.symm, fun h => hboth.2 (by linear_combination -h)⟩
          have hpre := (ht_map j hj hPj ((t j)⁻¹ (0 - r))).mpr (by simpa using h0_mem)
          let x : evenActiveSet m := g.1⁻¹ ⟨(t j)⁻¹ (0 - r), hpre⟩
          have hx_proj := hproj x
          have h0_eq : t j (g.1 x).1 + r = 0 := by simp [x]
          rw [h0_eq] at hx_proj
          obtain ⟨y, hyD, hsy, _⟩ := binaryProj_step N (N - 2) D A hrem (state x.1) (state₁ x.1) 0 (hstep₁ x.1 x.2)
          rw [hsy] at hx_proj
          simp only [binaryProj] at hx_proj
          exact (Finset.mem_erase.mp hyD).1 hx_proj
        rcases h0_om with rfl | hneg
        · have hmem_pres : ∀ x, x ∈ evenActiveSet m ↔ ((t (A j))⁻¹ * A * t j) x ∈ evenActiveSet m := by
            intro x
            rw [ht_map j hj hPj x]
            have h1 := ht_map (A j) ((hAD j).mp hj) (hP_A j hj hPj) (((t (A j))⁻¹ * A * t j) x)
            change _ ↔ (t (A j)) ((t (A j))⁻¹ (A (t j x))) ≠ 0 ∧ (t (A j)) ((t (A j))⁻¹ (A (t j x))) ≠ A j at h1
            have heqA : (t (A j)) ((t (A j))⁻¹ (A (t j x))) = A (t j x) := (t (A j)).apply_symm_apply _
            rw [heqA] at h1
            rw [h1]
            exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (A.injective (h.trans hA0.symm)), fun h => h2 (A.injective h)⟩,
                   fun ⟨h1, h2⟩ => ⟨fun h => h1 (h ▸ hA0), fun h => h2 (congrArg A h)⟩⟩
          let gA : G := ⟨restrictActive _ hmem_pres, hG_A j hj hPj hmem_pres⟩
          obtain ⟨r', j', hj', hPj', g', hg'⟩ := ih 1 (A j) ((hAD j).mp hj) (hP_A j hj hPj) (gA * g) state₁ (fun x => by
            obtain ⟨y, _, hsy, hpy⟩ := binaryProj_step N (N - 2) D A hrem (state x.1) (state₁ x.1) 0 (hstep₁ x.1 x.2)
            have hpx := hproj x
            rw [hsy] at hpx; simp only [binaryProj, add_zero] at hpx
            rw [hpy, hpx]
            simp [gA, restrictActive, Equiv.Perm.mul_apply]) hdef₁
          exact ⟨r', j', hj', hPj', g', fun x => let ⟨q', hq', hp'⟩ := hg' x;
            ⟨q', by
              have hs : B.step (state x.1) 0 = some (state₁ x.1) := hstep₁ x.1 x.2
              rw [evalWord_cons]; change (B.step (state x.1) 0).bind _ = _; rw [hs, Option.bind_some]; exact hq', hp'⟩⟩
        · have hr_eq : r = -j := eq_neg_of_add_eq_zero_left hneg
          subst hr_eq
          have hnjD : -j ∈ D := by
            simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
            exact neg_ne_zero.mpr hj
          have hPnj : P (-j) := hP_B j hj hPj
          have hmem_B : ∀ x, x ∈ evenActiveSet m ↔ ((t (-j))⁻¹ * Equiv.addRight (-j) * t j) x ∈ evenActiveSet m := by
            intro x
            rw [ht_map j hj hPj x]
            have h1 := ht_map (-j) hnjD hPnj (((t (-j))⁻¹ * Equiv.addRight (-j) * t j) x)
            change _ ↔ (t (-j)) ((t (-j))⁻¹ (t j x + (-j))) ≠ 0 ∧ (t (-j)) ((t (-j))⁻¹ (t j x + (-j))) ≠ -j at h1
            have heqB : (t (-j)) ((t (-j))⁻¹ (t j x + (-j))) = t j x + (-j) := (t (-j)).apply_symm_apply _
            rw [heqB] at h1
            rw [h1]
            exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (by linear_combination h), fun h => h1 (by linear_combination h)⟩,
                   fun ⟨h1, h2⟩ => ⟨fun h => h2 (by linear_combination h), fun h => h1 (by linear_combination h)⟩⟩
          have hmem_A : ∀ x, x ∈ evenActiveSet m ↔ ((t (A (-j)))⁻¹ * A * t (-j)) x ∈ evenActiveSet m := by
            intro x
            rw [ht_map (-j) hnjD hPnj x]
            have h1 := ht_map (A (-j)) ((hAD (-j)).mp hnjD) (hP_A (-j) hnjD hPnj) (((t (A (-j)))⁻¹ * A * t (-j)) x)
            change _ ↔ (t (A (-j))) ((t (A (-j)))⁻¹ (A (t (-j) x))) ≠ 0 ∧ (t (A (-j))) ((t (A (-j)))⁻¹ (A (t (-j) x))) ≠ A (-j) at h1
            have heqA2 : (t (A (-j))) ((t (A (-j)))⁻¹ (A (t (-j) x))) = A (t (-j) x) := (t (A (-j))).apply_symm_apply _
            rw [heqA2] at h1
            rw [h1]
            exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (A.injective (h.trans hA0.symm)), fun h => h2 (A.injective h)⟩,
                   fun ⟨h1, h2⟩ => ⟨fun h => h1 (h ▸ hA0), fun h => h2 (congrArg A h)⟩⟩
          let gB : G := ⟨restrictActive _ hmem_B, hG_B j hj hPj hmem_B⟩
          let gA : G := ⟨restrictActive _ hmem_A, hG_A (-j) hnjD hPnj hmem_A⟩
          obtain ⟨r', j', hj', hPj', g', hg'⟩ := ih 1 (A (-j)) ((hAD (-j)).mp hnjD) (hP_A (-j) hnjD hPnj) (gA * gB * g) state₁ (fun x => by
            obtain ⟨y, _, hsy, hpy⟩ := binaryProj_step N (N - 2) D A hrem (state x.1) (state₁ x.1) 0 (hstep₁ x.1 x.2)
            have hpx := hproj x
            rw [hsy] at hpx; simp only [binaryProj] at hpx
            rw [hpy, hpx]
            simp [gA, gB, restrictActive, Equiv.Perm.mul_apply]) hdef₁
          exact ⟨r', j', hj', hPj', g', fun x => let ⟨q', hq', hp'⟩ := hg' x;
            ⟨q', by
              have hs : B.step (state x.1) 0 = some (state₁ x.1) := hstep₁ x.1 x.2
              rw [evalWord_cons]; change (B.step (state x.1) 0).bind _ = _; rw [hs, Option.bind_some]; exact hq', hp'⟩⟩
      · obtain ⟨r', j', hj', hPj', g', hg'⟩ := ih (r + 1) j hj hPj g state₁ (fun x => by
          have hp1 := binaryProj_step N (N - 2) D A hrem (state x.1) (state₁ x.1) 1 (hstep₁ x.1 x.2)
          rw [hp1, hproj x]; ring) hdef₁
        exact ⟨r', j', hj', hPj', g', fun x => let ⟨q', hq', hp'⟩ := hg' x;
          ⟨q', by
            have hs : B.step (state x.1) 1 = some (state₁ x.1) := hstep₁ x.1 x.2
            rw [evalWord_cons]; change (B.step (state x.1) 1).bind _ = _; rw [hs, Option.bind_some]; exact hq', hp'⟩⟩
  have hmD : (m : ZMod N) ∈ D := by
    simp only [D, nonzeroMarks, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h; have := congrArg ZMod.val h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m < N)] at this; omega
  obtain ⟨r', j', hj', hPj', g', hg'⟩ := hinv w 0 (m : ZMod N) hmD hP_base 1 Sum.inl
    (fun x => by simp [binaryProj, ht_base])
    (fun x hx => ⟨Sum.inl (π x), hw x hx⟩)
  have hpair : (r' = 0 ∧ j' = (m : ZMod N)) ∨ (r' = (m : ZMod N) ∧ j' = -(m : ZMod N)) := by
    have hm_ne : (m : ZMod N) ≠ 0 := by
      intro h; have := congrArg ZMod.val h
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m < N)] at this; omega
    have h0_om : 0 = r' ∨ 0 = r' + j' := by
      by_contra h; push Not at h
      have hsub : 0 - r' ≠ 0 ∧ 0 - r' ≠ j' :=
        ⟨fun h1 => h.1 (by linear_combination h1), fun h2 => h.2 (by linear_combination h2)⟩
      have hpre := (ht_map j' hj' hPj' ((t j')⁻¹ (0 - r'))).mpr (by simpa using hsub)
      let y : evenActiveSet m := g'.1⁻¹ ⟨(t j')⁻¹ (0 - r'), hpre⟩
      obtain ⟨q', hq', hproj'⟩ := hg' y
      have h1 := Option.some.inj ((hw y.1 y.2).symm.trans hq')
      subst h1
      have h0eq : π y.1 = 0 := by simpa [y, binaryProj] using hproj'
      exact ((hπ y.1).mp y.2).1 h0eq
    have hm_om : (m : ZMod N) = r' ∨ (m : ZMod N) = r' + j' := by
      by_contra h; push Not at h
      have hsub : (m : ZMod N) - r' ≠ 0 ∧ (m : ZMod N) - r' ≠ j' :=
        ⟨fun h1 => h.1 (by linear_combination h1), fun h2 => h.2 (by linear_combination h2)⟩
      have hpre := (ht_map j' hj' hPj' ((t j')⁻¹ ((m : ZMod N) - r'))).mpr (by simpa using hsub)
      let y : evenActiveSet m := g'.1⁻¹ ⟨(t j')⁻¹ ((m : ZMod N) - r'), hpre⟩
      obtain ⟨q', hq', hproj'⟩ := hg' y
      have h1 := Option.some.inj ((hw y.1 y.2).symm.trans hq')
      subst h1
      have hmeq : π y.1 = (m : ZMod N) := by simpa [y, binaryProj] using hproj'
      exact ((hπ y.1).mp y.2).2 hmeq
    rcases h0_om with h0 | h0 <;> rcases hm_om with h1 | h1
    · exact (hm_ne (h1.trans h0.symm)).elim
    · left; exact ⟨h0.symm, by linear_combination -h1 + h0⟩
    · right; exact ⟨h1.symm, by linear_combination -h0 + h1⟩
    · exact (hm_ne (h1.trans h0.symm)).elim
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have heq : restrictActive π hπ = g'.1 := by
      ext x
      obtain ⟨q', hq', hproj'⟩ := hg' x
      have h1 := Option.some.inj ((hw x.1 x.2).symm.trans hq')
      subst h1
      simpa [restrictActive, binaryProj, ht_base] using hproj'
    rw [heq]; exact g'.2
  · have hm2 : (m : ZMod N) + (m : ZMod N) = 0 := by
      rw [← Nat.cast_add, show m + m = 2 * m by omega]; simp [N]
    have hneg_m : -(m : ZMod N) = (m : ZMod N) := by linear_combination -hm2
    have hmem_B : ∀ x, x ∈ evenActiveSet m ↔
        ((t (-(m : ZMod N)))⁻¹ * Equiv.addRight (-(m : ZMod N)) * t (m : ZMod N)) x ∈ evenActiveSet m := by
      intro x; simp only [hneg_m, ht_base, Equiv.Perm.mul_apply, inv_one,
        Equiv.Perm.coe_one, id_eq, Equiv.coe_addRight, evenActiveSet, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (by linear_combination h - hm2), fun h => h1 (by linear_combination h)⟩,
             fun ⟨h1, h2⟩ => ⟨fun h => h2 (by rw [h, zero_add]), fun h => h1 (by rw [h]; exact hm2)⟩⟩
    have hB_mem : restrictActive _ hmem_B ∈ G := hG_B (m : ZMod N) hmD hP_base hmem_B
    have heq : restrictActive π hπ = restrictActive _ hmem_B * g'.1 := by
      ext x
      obtain ⟨q', hq', hproj'⟩ := hg' x
      have h1 := Option.some.inj ((hw x.1 x.2).symm.trans hq')
      subst h1
      simpa [restrictActive, binaryProj, hneg_m, ht_base, Equiv.Perm.mul_apply, add_comm] using hproj'
    rw [heq]; exact G.mul_mem hB_mem g'.2

end FiniteGroupRankConjecture
