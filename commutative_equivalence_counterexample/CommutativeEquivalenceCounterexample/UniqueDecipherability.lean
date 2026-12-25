module

public import CommutativeEquivalenceCounterexample.Construction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Unique Decipherability, Maximality, and Synchronization of `codeC`

This module formalizes:
1. **Section 4 (`codeC_isCode`, `codeC_isMaximalCode`)**: Direct proof of unique
   decipherability via word convolution `conv (f g : Word → ℤ)`:
   - `cStarFn w` counts parses of `w` into words of `codeC`, satisfying
     `(δ_ε - C) ⋆ cStarFn = δ_ε`.
   - Setting `gFn = cStarFn ⋆ P` and inverting `1 - C = P(1 - A)Q` by strong
     induction on word length gives `Q ⋆ gFn = 1`.
   - Since `aaa ∈ codeC` and `X = abbb` is never a prefix of `aaa ++ w`,
     `0 ≤ cStarFn w ≤ gFn w ≤ gFn (aaa ++ w) ≤ (Q ⋆ gFn)(aaa ++ w) = 1`.
   - Combining `codeC_isCode` with `codeC_kraftSum : kraftSum codeC = 1` and
     `isMaximalCode_of_kraft_eq_one` yields `IsMaximalCode (codeC : Set Word)`.
2. **Section 6 (`codeC_isSynchronized`)**: Direct proof that `codeC` is
   synchronized via the explicit zero-straddle synchronizing pair
   `(u, v) = (aabaaa, baba) ∈ codeC × codeC`.
-/

namespace CommutativeEquivalenceCounterexample

/-- Word convolution `(f ⋆ g) w = ∑_{k=0}^{|w|} f (w.take k) * g (w.drop k)`. -/
def conv (f g : Word → ℤ) (w : Word) : ℤ :=
  ∑ k ∈ Finset.range (w.length + 1), f (w.take k) * g (w.drop k)

/-- Indicator of the empty word `δ_ε`. -/
def unitFn (w : Word) : ℤ :=
  if w = [] then 1 else 0

lemma conv_congr_left {f₁ f₂ g : Word → ℤ} (h : ∀ u, f₁ u = f₂ u) (w : Word) :
    conv f₁ g w = conv f₂ g w := by
  unfold conv
  refine Finset.sum_congr rfl fun k _ => by rw [h]

lemma conv_congr_right {f g₁ g₂ : Word → ℤ} (h : ∀ u, g₁ u = g₂ u) (w : Word) :
    conv f g₁ w = conv f g₂ w := by
  unfold conv
  refine Finset.sum_congr rfl fun k _ => by rw [h]

lemma conv_unitFn_left (f : Word → ℤ) (w : Word) : conv unitFn f w = f w := by
  unfold conv
  rw [Finset.sum_eq_single 0]
  · simp [unitFn]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    have htake : w.take k ≠ [] := by
      intro hnil
      have hlen : (w.take k).length = 0 := by rw [hnil]; rfl
      rw [List.length_take] at hlen
      omega
    simp [unitFn, htake]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

lemma conv_unitFn_right (f : Word → ℤ) (w : Word) : conv f unitFn w = f w := by
  unfold conv
  rw [Finset.sum_eq_single w.length]
  · simp [unitFn]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    have hdrop : w.drop k ≠ [] := by
      intro hnil
      have hlen : (w.drop k).length = 0 := by rw [hnil]; rfl
      rw [List.length_drop] at hlen
      omega
    simp [unitFn, hdrop]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem

lemma conv_add_left (f₁ f₂ g : Word → ℤ) (w : Word) :
    conv (fun u => f₁ u + f₂ u) g w = conv f₁ g w + conv f₂ g w := by
  unfold conv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma conv_sub_left (f₁ f₂ g : Word → ℤ) (w : Word) :
    conv (fun u => f₁ u - f₂ u) g w = conv f₁ g w - conv f₂ g w := by
  unfold conv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma conv_add_right (f g₁ g₂ : Word → ℤ) (w : Word) :
    conv f (fun u => g₁ u + g₂ u) w = conv f g₁ w + conv f g₂ w := by
  unfold conv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma conv_sub_right (f g₁ g₂ : Word → ℤ) (w : Word) :
    conv f (fun u => g₁ u - g₂ u) w = conv f g₁ w - conv f g₂ w := by
  unfold conv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma conv_assoc (f g h : Word → ℤ) (w : Word) :
    conv (conv f g) h w = conv f (conv g h) w := by
  unfold conv
  have hL :
      ∑ k ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range ((w.take k).length + 1), f ((w.take k).take i) * g ((w.take k).drop i)) *
          h (w.drop k) =
      ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun k => Finset.range (k + 1)),
        f (w.take p.2) * g ((w.drop p.2).take (p.1 - p.2)) * h (w.drop p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [List.length_take_of_le hkle, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [List.take_take, Nat.min_eq_left hik, List.drop_take]
  have hR :
      ∑ i ∈ Finset.range (w.length + 1),
        f (w.take i) *
          (∑ j ∈ Finset.range ((w.drop i).length + 1),
            g ((w.drop i).take j) * h ((w.drop i).drop j)) =
      ∑ q ∈ (Finset.range (w.length + 1)).sigma (fun i => Finset.range (w.length - i + 1)),
        f (w.take q.1) * g ((w.drop q.1).take q.2) * h (w.drop (q.1 + q.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.length_drop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.drop_drop, mul_assoc]
  rw [hL, hR]
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨k₁, i₁⟩
    rcases p₂ with ⟨k₂, i₂⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hd⟩
    have hk : k₁ = k₂ := by omega
    subst hk
    rfl
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      omega
    · simp
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
    rw [hadd]

/-- Left cancellation in the word convolution algebra: if `f [] = 1` and `f ⋆ h = 0`,
then `h = 0`. -/
lemma conv_left_cancel {f h : Word → ℤ} (hf0 : f [] = 1) (hzero : ∀ w, conv f h w = 0) :
    ∀ w, h w = 0 := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have hw := hzero w
    unfold conv at hw
    rw [Finset.sum_range_succ'] at hw
    have hrest : ∑ k ∈ Finset.range w.length, f (w.take (k + 1)) * h (w.drop (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hlt : (w.drop (k + 1)).length < n := by
        rw [List.length_drop, hn]
        omega
      rw [ih (w.drop (k + 1)).length hlt (w.drop (k + 1)) rfl, mul_zero]
    rw [hrest, zero_add, List.take_zero, List.drop_zero, hf0, one_mul] at hw
    exact hw

lemma freeMonoid_ofList_inj {u v : Word} :
    FreeMonoid.ofList u = FreeMonoid.ofList v ↔ u = v := by
  constructor
  · intro h
    have := congrArg FreeMonoid.toList h
    simpa using this
  · rintro rfl; rfl

/-- Compatibility of word convolution with multiplication in `MonoidAlgebra ℤ (FreeMonoid Letter)`. -/
lemma monoidAlgebra_mul_coeff_eq_conv (F G : MonoidAlgebra ℤ (FreeMonoid Letter)) (w : Word) :
    (F * G).coeff (FreeMonoid.ofList w) =
      conv (fun u => F.coeff (FreeMonoid.ofList u)) (fun v => G.coeff (FreeMonoid.ofList v)) w := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  change ∑ a ∈ F.coeff.support, ∑ b ∈ G.coeff.support,
      (if a * b = FreeMonoid.ofList w then F.coeff a * G.coeff b else 0) =
      ∑ k ∈ Finset.range (w.length + 1),
        F.coeff (FreeMonoid.ofList (w.take k)) * G.coeff (FreeMonoid.ofList (w.drop k))
  rw [← Finset.sum_product', ← Finset.sum_filter]
  have hR :
      ∑ k ∈ Finset.range (w.length + 1),
        F.coeff (FreeMonoid.ofList (w.take k)) * G.coeff (FreeMonoid.ofList (w.drop k)) =
      ∑ k ∈ (Finset.range (w.length + 1)).filter
        (fun k => FreeMonoid.ofList (w.take k) ∈ F.coeff.support ∧
                  FreeMonoid.ofList (w.drop k) ∈ G.coeff.support),
        F.coeff (FreeMonoid.ofList (w.take k)) * G.coeff (FreeMonoid.ofList (w.drop k)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : FreeMonoid.ofList (w.take k) ∈ F.coeff.support
    · by_cases h2 : FreeMonoid.ofList (w.drop k) ∈ G.coeff.support
      · simp [h1, h2]
      · have h0 : G.coeff (FreeMonoid.ofList (w.drop k)) = 0 :=
          Finsupp.notMem_support_iff.mp h2
        simp [h1, h2, h0]
    · have h0 : F.coeff (FreeMonoid.ofList (w.take k)) = 0 :=
        Finsupp.notMem_support_iff.mp h1
      simp [h1, h0]
  rw [hR]
  refine Finset.sum_nbij (fun p => (FreeMonoid.toList p.1).length) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨hp1, hp2⟩, hmul⟩
    have hcat : FreeMonoid.toList p.1 ++ FreeMonoid.toList p.2 = w := by
      have := congrArg FreeMonoid.toList hmul
      simpa [FreeMonoid.toList_mul] using this
    have htake : w.take (FreeMonoid.toList p.1).length = FreeMonoid.toList p.1 := by
      rw [← hcat, List.take_left]
    have hdrop : w.drop (FreeMonoid.toList p.1).length = FreeMonoid.toList p.2 := by
      rw [← hcat, List.drop_left]
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg List.length hcat
      rw [List.length_append] at this
      omega
    · rwa [htake, FreeMonoid.ofList_toList]
    · rwa [hdrop, FreeMonoid.ofList_toList]
  · intro p₁ hp₁ p₂ hp₂ hlen
    dsimp only at hlen
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hcat₁ : FreeMonoid.toList p₁.1 ++ FreeMonoid.toList p₁.2 = w := by
      have := congrArg FreeMonoid.toList hp₁.2
      simpa [FreeMonoid.toList_mul] using this
    have hcat₂ : FreeMonoid.toList p₂.1 ++ FreeMonoid.toList p₂.2 = w := by
      have := congrArg FreeMonoid.toList hp₂.2
      simpa [FreeMonoid.toList_mul] using this
    have h1 : FreeMonoid.toList p₁.1 = FreeMonoid.toList p₂.1 := by
      calc FreeMonoid.toList p₁.1
          = (FreeMonoid.toList p₁.1 ++ FreeMonoid.toList p₁.2).take (FreeMonoid.toList p₁.1).length :=
            (List.take_left).symm
        _ = (FreeMonoid.toList p₂.1 ++ FreeMonoid.toList p₂.2).take (FreeMonoid.toList p₂.1).length := by
            rw [hcat₁, ← hcat₂, hlen]
        _ = FreeMonoid.toList p₂.1 := List.take_left
    have h2 : FreeMonoid.toList p₁.2 = FreeMonoid.toList p₂.2 := by
      calc FreeMonoid.toList p₁.2
          = (FreeMonoid.toList p₁.1 ++ FreeMonoid.toList p₁.2).drop (FreeMonoid.toList p₁.1).length :=
            (List.drop_left).symm
        _ = (FreeMonoid.toList p₂.1 ++ FreeMonoid.toList p₂.2).drop (FreeMonoid.toList p₂.1).length := by
            rw [hcat₁, ← hcat₂, hlen]
        _ = FreeMonoid.toList p₂.2 := List.drop_left
    ext
    · rw [← FreeMonoid.ofList_toList p₁.1, ← FreeMonoid.ofList_toList p₂.1, h1]
    · rw [← FreeMonoid.ofList_toList p₁.2, ← FreeMonoid.ofList_toList p₂.2, h2]
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkr, h1, h2⟩
    refine ⟨(FreeMonoid.ofList (w.take k), FreeMonoid.ofList (w.drop k)), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [← FreeMonoid.ofList_toList (FreeMonoid.ofList (w.take k) * FreeMonoid.ofList (w.drop k))]
      simp [FreeMonoid.toList_mul]
    · simp [List.length_take_of_le (Nat.lt_succ_iff.mp hkr)]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    have hcat : FreeMonoid.toList p.1 ++ FreeMonoid.toList p.2 = w := by
      have := congrArg FreeMonoid.toList hp.2
      simpa [FreeMonoid.toList_mul] using this
    have htake : w.take (FreeMonoid.toList p.1).length = FreeMonoid.toList p.1 := by
      rw [← hcat, List.take_left]
    have hdrop : w.drop (FreeMonoid.toList p.1).length = FreeMonoid.toList p.2 := by
      rw [← hcat, List.drop_left]
    rw [htake, hdrop, FreeMonoid.ofList_toList, FreeMonoid.ofList_toList]

/-- All parses of `w` into words of `codeC`, defined by well-founded recursion on `w.length`. -/
noncomputable def parses : Word → Finset (List Word)
  | [] => {[]}
  | x :: xs =>
      let w := x :: xs
      (Finset.Icc 1 w.length).biUnion fun k =>
        if _hk : 1 ≤ k ∧ k ≤ w.length then
          if w.take k ∈ codeC then
            (parses (w.drop k)).image (w.take k :: ·)
          else ∅
        else ∅
termination_by w => w.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

lemma mem_parses_iff (w : Word) (L : List Word) :
    L ∈ parses w ↔ (∀ c ∈ L, c ∈ codeC) ∧ L.flatten = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w L with
  | ind n ih =>
    cases w with
    | nil =>
      rw [parses]
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hmem, hflat⟩
        cases L with
        | nil => rfl
        | cons c cs =>
          simp only [List.flatten_cons, List.append_eq_nil_iff] at hflat
          exact absurd hflat.1 (codeC_nonempty c (hmem c (by simp)))
    | cons x xs =>
      rw [parses]
      simp only [Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨k, hk, hmem⟩
        simp only [hk, and_self, dite_true] at hmem
        split_ifs at hmem with htake
        · rcases Finset.mem_image.mp hmem with ⟨rest, hrest, rfl⟩
          have hlt : ((x :: xs).drop k).length < n := by
            rw [List.length_drop, ← hn]
            omega
          rcases (ih _ hlt ((x :: xs).drop k) rest rfl).mp hrest with ⟨hrest_mem, hrest_flat⟩
          refine ⟨fun c hc => ?_, ?_⟩
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact htake
            · exact hrest_mem c hc
          · simp [hrest_flat]
        · simp at hmem
      · rintro ⟨hmem, hflat⟩
        cases L with
        | nil => simp at hflat
        | cons c cs =>
          have hcC : c ∈ codeC := hmem c (by simp)
          have hcne : c ≠ [] := codeC_nonempty c hcC
          have hcpos : 1 ≤ c.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hcne |>.ne')
          have hclen : c.length ≤ (x :: xs).length := by
            have := congrArg List.length hflat
            simp only [List.flatten_cons, List.length_append] at this
            omega
          have htake : (x :: xs).take c.length = c := by
            rw [← hflat, List.flatten_cons, List.take_left]
          have hdrop : (x :: xs).drop c.length = cs.flatten := by
            rw [← hflat, List.flatten_cons, List.drop_left]
          have hk : 1 ≤ c.length ∧ c.length ≤ (x :: xs).length := ⟨hcpos, hclen⟩
          refine ⟨c.length, hk, ?_⟩
          simp only [hk, and_self, dite_true, htake, hcC, ite_true]
          refine Finset.mem_image.mpr ⟨cs, ?_, rfl⟩
          have hlt : ((x :: xs).drop c.length).length < n := by
            rw [List.length_drop, ← hn]
            omega
          exact (ih _ hlt _ cs rfl).mpr ⟨fun d hd => hmem d (by simp [hd]), hdrop.symm⟩

/-- Coefficient function `C^*[w] = (parses w).card`. -/
noncomputable def cStarFn (w : Word) : ℤ := ((parses w).card : ℤ)

/-- Coefficient functions for `C`, `P`, `A`, `Q`. -/
noncomputable def cFn (w : Word) : ℤ := ncC.coeff (FreeMonoid.ofList w)
noncomputable def pFn (w : Word) : ℤ := (ncPoly setP).coeff (FreeMonoid.ofList w)
noncomputable def aFn (w : Word) : ℤ := ncA.coeff (FreeMonoid.ofList w)
noncomputable def qFn (w : Word) : ℤ := ncQ.coeff (FreeMonoid.ofList w)

/-- `G = C^* ⋆ P` from Section 4. -/
noncomputable def gFn (w : Word) : ℤ := conv cStarFn pFn w

lemma cFn_eq_ite (w : Word) : cFn w = if w ∈ codeC then 1 else 0 := by
  unfold cFn
  rw [ncC_coeff_eq_lookup]
  rcases Trie.lookup_zero_or_one_of_allZeroOrOne trieC_allZeroOrOne w with h0 | h1
  · have hnot : w ∉ codeC := by
      rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; simp [h0]
    simp [h0, hnot]
  · have hmem : w ∈ codeC := by
      rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff]; simp [h1]
    simp [h1, hmem]

lemma cStar_eq_unit_add_conv (w : Word) :
    cStarFn w = unitFn w + conv cFn cStarFn w := by
  cases w with
  | nil =>
    have hc0 : cFn [] = 0 := by
      rw [cFn_eq_ite]
      have hnot : ([] : Word) ∉ codeC := fun h => codeC_nonempty [] h rfl
      simp [hnot]
    simp [cStarFn, parses, unitFn, conv, hc0]
  | cons x xs =>
    set w := x :: xs
    have hunit : unitFn w = 0 := by simp [unitFn, w]
    rw [hunit, zero_add]
    unfold cStarFn conv
    rw [Finset.sum_range_succ']
    have hc0 : cFn [] = 0 := by
      rw [cFn_eq_ite]
      have hnot : ([] : Word) ∉ codeC := fun h => codeC_nonempty [] h rfl
      simp [hnot]
    rw [List.take_zero, hc0, zero_mul, add_zero]
    rw [parses]
    have hdisj : (Finset.Icc 1 w.length : Set ℕ).PairwiseDisjoint
        (fun k =>
          if _hk : 1 ≤ k ∧ k ≤ w.length then
            if w.take k ∈ codeC then (parses (w.drop k)).image (w.take k :: ·) else ∅
          else ∅) := by
      intro k₁ hk₁ k₂ hk₂ hne
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro L hL₁ hL₂
      simp only [hk₁, and_self, dite_true] at hL₁
      simp only [hk₂, and_self, dite_true] at hL₂
      split_ifs at hL₁ with ht₁
      · split_ifs at hL₂ with ht₂
        · rcases Finset.mem_image.mp hL₁ with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp hL₂ with ⟨r₂, _, hEq⟩
          have hhead := (List.cons.inj hEq).1
          have hlen := congrArg List.length hhead
          rw [List.length_take_of_le hk₁.2, List.length_take_of_le hk₂.2] at hlen
          exact hne hlen.symm
        · simp at hL₂
      · simp at hL₁
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      rcases hk₁ with ⟨h1, _⟩
      rcases hk₂ with ⟨h2, _⟩
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk1 : k - 1 + 1 = k := by omega
      simp only [hk1, hk, and_self, dite_true, cFn_eq_ite]
      split_ifs with htake
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), one_mul]
      · simp

lemma conv_one_sub_c_cStar (w : Word) :
    conv (fun u => unitFn u - cFn u) cStarFn w = unitFn w := by
  rw [conv_sub_left, conv_unitFn_left]
  linarith [cStar_eq_unit_add_conv w]

lemma one_coeff_eq_unitFn (w : Word) :
    (1 : MonoidAlgebra ℤ (FreeMonoid Letter)).coeff (FreeMonoid.ofList w) = unitFn w := by
  classical
  change (MonoidAlgebra.single (FreeMonoid.ofList ([] : Word)) (1 : ℤ)).coeff (FreeMonoid.ofList w) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, freeMonoid_ofList_inj]
  by_cases hw : w = []
  · subst hw; simp [unitFn]
  · simp [unitFn, hw]

lemma one_sub_c_eq_factor (w : Word) :
    unitFn w - cFn w = conv (conv pFn (fun u => unitFn u - aFn u)) qFn w := by
  have h1 : (1 : MonoidAlgebra ℤ (FreeMonoid Letter)) - ncC =
      ncPoly setP * (1 - ncA) * ncQ := by
    unfold ncC
    rw [sub_add_cancel_left]
    have hneg : -(ncPoly setP * (ncA - 1) * ncQ) = ncPoly setP * (-(ncA - 1)) * ncQ := by
      rw [← neg_mul, ← mul_neg]
    rw [hneg, neg_sub]
  have h2 := congrArg (fun F => F.coeff (FreeMonoid.ofList w)) h1
  have hL : ((1 : MonoidAlgebra ℤ (FreeMonoid Letter)) - ncC).coeff (FreeMonoid.ofList w) =
      unitFn w - cFn w := by
    rw [MonoidAlgebra.coeff_sub, sub_apply, one_coeff_eq_unitFn]; rfl
  have hinner : ∀ u, (ncPoly setP * (1 - ncA)).coeff (FreeMonoid.ofList u) =
      conv pFn (fun v => unitFn v - aFn v) u := by
    intro u
    rw [monoidAlgebra_mul_coeff_eq_conv]
    refine conv_congr_right (fun v => ?_) u
    rw [MonoidAlgebra.coeff_sub, sub_apply, one_coeff_eq_unitFn]
    rfl
  have hR : (ncPoly setP * (1 - ncA) * ncQ).coeff (FreeMonoid.ofList w) =
      conv (conv pFn (fun u => unitFn u - aFn u)) qFn w := by
    rw [monoidAlgebra_mul_coeff_eq_conv]
    exact conv_congr_left hinner w
  rw [← hL, ← hR, h2]

lemma pFn_eq_lookup (w : Word) : pFn w = trieP.lookup w := by
  unfold pFn
  rw [← trieP_toNc, Trie.toNc_coeff]

lemma qFn_eq_lookup (w : Word) : qFn w = trieQ.lookup w := by
  unfold qFn
  rw [← trieQ_toNc, Trie.toNc_coeff]

lemma aFn_eq (w : Word) : aFn w = if w = [.a] ∨ w = [.b] then 1 else 0 := by
  classical
  unfold aFn ncA
  rw [MonoidAlgebra.coeff_add, add_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
  change (Finsupp.single (FreeMonoid.ofList [Letter.a]) (1 : ℤ)) (FreeMonoid.ofList w) +
      (Finsupp.single (FreeMonoid.ofList [Letter.b]) (1 : ℤ)) (FreeMonoid.ofList w) = _
  rw [Finsupp.single_apply, Finsupp.single_apply, freeMonoid_ofList_inj, freeMonoid_ofList_inj]
  by_cases h1 : w = [.a]
  · subst h1; simp
  · by_cases h2 : w = [.b]
    · subst h2; simp
    · simp [h1, h2]

lemma conv_one_sub_a_const_one (w : Word) :
    conv (fun u => unitFn u - aFn u) (fun _ => 1) w = unitFn w := by
  rw [conv_sub_left, conv_unitFn_left]
  cases w with
  | nil =>
    simp [conv, unitFn, aFn_eq]
  | cons x xs =>
    have hunit : unitFn (x :: xs) = 0 := by simp [unitFn]
    rw [hunit]
    have ha_sum : conv aFn (fun _ => 1) (x :: xs) = 1 := by
      unfold conv
      rw [Finset.sum_eq_single 1]
      · cases x <;> simp [aFn_eq]
      · intro k hk hne
        have hlen : ((x :: xs).take k).length ≠ 1 := by
          rw [List.length_take, List.length_cons]
          have : k ≤ xs.length + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          omega
        have ha0 : aFn ((x :: xs).take k) = 0 := by
          rw [aFn_eq]
          split_ifs with h
          · exfalso; rcases h with h | h <;> rw [h] at hlen <;> simp at hlen
          · rfl
        simp [ha0]
      · intro h1
        exact absurd (Finset.mem_range.mpr (by simp)) h1
    linarith

/-- Key identity of Section 4: `Q ⋆ G = A^*` (every coefficient is `1`). -/
theorem conv_q_g_eq_one (w : Word) : conv qFn gFn w = 1 := by
  have hP_cancel : ∀ u, conv pFn (fun v => conv (fun t => unitFn t - aFn t) (conv qFn gFn) v - unitFn v) u = 0 := by
    intro u
    rw [conv_sub_right, conv_unitFn_right]
    have h1 : conv pFn (conv (fun t => unitFn t - aFn t) (conv qFn gFn)) u =
        conv (conv (conv pFn (fun t => unitFn t - aFn t)) qFn) gFn u := by
      rw [conv_assoc, conv_assoc]
    rw [h1]
    have h2 : conv (conv (conv pFn (fun t => unitFn t - aFn t)) qFn) gFn u =
        conv (fun t => unitFn t - cFn t) gFn u :=
      conv_congr_left (fun t => (one_sub_c_eq_factor t).symm) u
    rw [h2]
    have h3 : conv (fun t => unitFn t - cFn t) gFn u =
        conv (conv (fun t => unitFn t - cFn t) cStarFn) pFn u := by
      unfold gFn
      rw [conv_assoc]
    rw [h3]
    have h4 : conv (conv (fun t => unitFn t - cFn t) cStarFn) pFn u = conv unitFn pFn u :=
      conv_congr_left conv_one_sub_c_cStar u
    rw [h4, conv_unitFn_left, sub_self]
  have hp0 : pFn [] = 1 := by rw [pFn_eq_lookup]; decide
  have h1A_QG : ∀ u, conv (fun t => unitFn t - aFn t) (conv qFn gFn) u = unitFn u := by
    intro u
    have h := conv_left_cancel hp0 hP_cancel u
    linarith
  have hA_cancel : ∀ u, conv (fun t => unitFn t - aFn t) (fun v => conv qFn gFn v - 1) u = 0 := by
    intro u
    rw [conv_sub_right, h1A_QG u, conv_one_sub_a_const_one u, sub_self]
  have h1A0 : unitFn [] - aFn [] = 1 := by simp [unitFn, aFn_eq]
  have hfinal := conv_left_cancel h1A0 hA_cancel w
  linarith

lemma pFn_nonneg (w : Word) : 0 ≤ pFn w := by
  rw [pFn_eq_lookup]
  have h : trieP.allZeroOrOne = true := by decide
  rcases Trie.lookup_zero_or_one_of_allZeroOrOne h w with h0 | h1 <;> omega

lemma cFn_nonneg (w : Word) : 0 ≤ cFn w := by
  rw [cFn_eq_ite]; split_ifs <;> omega

lemma cStarFn_nonneg (w : Word) : 0 ≤ cStarFn w := by
  unfold cStarFn; exact Nat.cast_nonneg _

lemma gFn_nonneg (w : Word) : 0 ≤ gFn w := by
  unfold gFn conv
  refine Finset.sum_nonneg fun k _ => mul_nonneg (cStarFn_nonneg _) (pFn_nonneg _)

lemma cStar_le_g (w : Word) : cStarFn w ≤ gFn w := by
  unfold gFn conv
  have hterm : cStarFn w * pFn [] ≤
      ∑ k ∈ Finset.range (w.length + 1), cStarFn (w.take k) * pFn (w.drop k) := by
    have hmem : w.length ∈ Finset.range (w.length + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hle := Finset.single_le_sum (f := fun k => cStarFn (w.take k) * pFn (w.drop k))
      (fun k _ => mul_nonneg (cStarFn_nonneg _) (pFn_nonneg _)) hmem
    simpa using hle
  have hp0 : pFn [] = 1 := by rw [pFn_eq_lookup]; decide
  rw [hp0, mul_one] at hterm
  exact hterm

lemma gFn_eq_p_add_c_g (w : Word) : gFn w = pFn w + conv cFn gFn w := by
  have h1 : gFn w = conv (fun u => unitFn u + conv cFn cStarFn u) pFn w :=
    conv_congr_left cStar_eq_unit_add_conv w
  rw [h1, conv_add_left, conv_unitFn_left, conv_assoc]
  rfl

lemma gFn_le_prepend_aaa (w : Word) : gFn w ≤ gFn ([Letter.a, Letter.a, Letter.a] ++ w) := by
  rw [gFn_eq_p_add_c_g ([Letter.a, Letter.a, Letter.a] ++ w)]
  have hp : 0 ≤ pFn ([Letter.a, Letter.a, Letter.a] ++ w) := pFn_nonneg _
  have hterm : gFn w ≤ conv cFn gFn ([Letter.a, Letter.a, Letter.a] ++ w) := by
    unfold conv
    have hmem : 3 ∈ Finset.range (([Letter.a, Letter.a, Letter.a] ++ w).length + 1) := by
      simp [Finset.mem_range]
    have hle := Finset.single_le_sum
      (f := fun k => cFn (([Letter.a, Letter.a, Letter.a] ++ w).take k) *
                     gFn (([Letter.a, Letter.a, Letter.a] ++ w).drop k))
      (fun k _ => mul_nonneg (cFn_nonneg _) (gFn_nonneg _)) hmem
    have htake : ([Letter.a, Letter.a, Letter.a] ++ w).take 3 = [Letter.a, Letter.a, Letter.a] := rfl
    have hdrop : ([Letter.a, Letter.a, Letter.a] ++ w).drop 3 = w := rfl
    have hcaaa : cFn [Letter.a, Letter.a, Letter.a] = 1 := by
      rw [cFn_eq_ite]; simp [mem_codeC_aaa]
    rw [htake, hdrop, hcaaa, one_mul] at hle
    exact hle
  linarith

/-- Check that `trieQ` has nonnegative coefficients everywhere except `wordX = abbb`. -/
def Trie.nonnegExcept (ex : Word) : Trie → Bool
  | t => go [] t
where
  go (revPref : Word) : Trie → Bool
    | .leaf => true
    | .node v l r =>
        (decide (0 ≤ v) || decide (revPref.reverse = ex)) &&
        go (.a :: revPref) l &&
        go (.b :: revPref) r

lemma Trie.lookup_nonneg_of_nonnegExcept {ex : Word} {t : Trie}
    (h : t.nonnegExcept ex = true) {w : Word} (hne : w ≠ ex) :
    0 ≤ t.lookup w := by
  have hgo : ∀ (revPref : Word) (tr : Trie),
      Trie.nonnegExcept.go ex revPref tr = true →
      ∀ u : Word, revPref.reverse ++ u ≠ ex → 0 ≤ tr.lookup u := by
    intro revPref tr htr
    induction tr generalizing revPref with
    | leaf => intro u _; simp [Trie.lookup]
    | node v l r ihl ihr =>
      simp only [Trie.nonnegExcept.go, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at htr
      rcases htr with ⟨⟨hv, hl⟩, hr⟩
      intro u hu
      cases u with
      | nil =>
        simp only [List.append_nil] at hu
        rcases hv with hv | heq
        · exact hv
        · exact absurd heq hu
      | cons x xs =>
        cases x
        · refine ihl (.a :: revPref) hl xs ?_
          simpa [List.reverse_cons] using hu
        · refine ihr (.b :: revPref) hr xs ?_
          simpa [List.reverse_cons] using hu
  exact hgo [] t h w (by simpa using hne)

lemma qFn_nonneg_of_ne_wordX {u : Word} (hne : u ≠ wordX) : 0 ≤ qFn u := by
  rw [qFn_eq_lookup]
  have hcheck : trieQ.nonnegExcept wordX = true := by decide
  exact Trie.lookup_nonneg_of_nonnegExcept hcheck hne

lemma take_aaa_append_ne_wordX (w : Word) (k : ℕ) :
    ([Letter.a, Letter.a, Letter.a] ++ w).take k ≠ wordX := by
  intro h
  rcases k with _ | _ | _ | k
  · simp [wordX] at h
  · simp [wordX] at h
  · simp [wordX] at h
  · simp [wordX] at h

/-- **Section 4**: `codeC` is uniquely decipherable (`IsCode (codeC : Set Word)`). -/
theorem codeC_isCode : IsCode (codeC : Set Word) := by
  refine ⟨codeC_nonempty, fun u v hu hv hflat => ?_⟩
  set w := u.flatten
  have hu_mem : u ∈ parses w := (mem_parses_iff w u).mpr ⟨hu, rfl⟩
  have hv_mem : v ∈ parses w := (mem_parses_iff w v).mpr ⟨hv, hflat.symm⟩
  have hg_le_one : gFn ([Letter.a, Letter.a, Letter.a] ++ w) ≤ 1 := by
    have hQG := conv_q_g_eq_one ([Letter.a, Letter.a, Letter.a] ++ w)
    unfold conv at hQG
    have hmem : 0 ∈ Finset.range (([Letter.a, Letter.a, Letter.a] ++ w).length + 1) :=
      Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have hle := Finset.single_le_sum
      (f := fun k => qFn (([Letter.a, Letter.a, Letter.a] ++ w).take k) *
                     gFn (([Letter.a, Letter.a, Letter.a] ++ w).drop k))
      (fun k _ => mul_nonneg (qFn_nonneg_of_ne_wordX (take_aaa_append_ne_wordX w k)) (gFn_nonneg _))
      hmem
    have hq0 : qFn [] = 1 := by rw [qFn_eq_lookup]; decide
    simp only [List.take_zero, List.drop_zero, hq0, one_mul] at hle
    linarith
  have hcStar_le_one : cStarFn w ≤ 1 :=
    le_trans (cStar_le_g w) (le_trans (gFn_le_prepend_aaa w) hg_le_one)
  have hcard : (parses w).card ≤ 1 := by
    unfold cStarFn at hcStar_le_one
    exact_mod_cast hcStar_le_one
  exact Finset.card_le_one.mp hcard u hu_mem v hv_mem

/-- **Theorem 1 / Section 4**: `codeC` is a maximal binary code. -/
theorem codeC_isMaximalCode : IsMaximalCode (codeC : Set Word) :=
  isMaximalCode_of_kraft_eq_one codeC_isCode codeC_kraftSum

/-! ## Synchronization of `codeC` via the zero-straddle pair `(aabaaa, baba)` -/

/-- Decidable check whether a single word `c` can straddle the boundary between `u` and `v`:
`∃ s t, s ≠ [] ∧ t ≠ [] ∧ s ++ t = c ∧ (s <:+ u ∨ u <:+ s) ∧ (t <+: v ∨ v <+: t)`. -/
def wordCanStraddle (u v c : Word) : Bool :=
  (List.range c.length).any fun k =>
    if 0 < k then
      let s := c.take k
      let t := c.drop k
      (s.isSuffixOf u || u.isSuffixOf s) && (t.isPrefixOf v || v.isPrefixOf t)
    else false

/-- Tree-recursive check that no word in trie `t` can straddle `(u, v)`. -/
def Trie.noStraddle (u v : Word) (t : Trie) : Bool :=
  go [] t
where
  go (revPref : Word) : Trie → Bool
    | .leaf => true
    | .node val l r =>
        (val == 0 || !wordCanStraddle u v revPref.reverse) &&
        go (.a :: revPref) l &&
        go (.b :: revPref) r

lemma Trie.not_wordCanStraddle_of_noStraddle {u v : Word} {t : Trie}
    (h : t.noStraddle u v = true) {c : Word} (hc : t.lookup c ≠ 0) :
    wordCanStraddle u v c = false := by
  have hgo : ∀ (revPref : Word) (tr : Trie),
      Trie.noStraddle.go u v revPref tr = true →
      ∀ w : Word, tr.lookup w ≠ 0 → wordCanStraddle u v (revPref.reverse ++ w) = false := by
    intro revPref tr htr
    induction tr generalizing revPref with
    | leaf => intro w hw; simp [Trie.lookup] at hw
    | node val l r ihl ihr =>
      simp only [Trie.noStraddle.go, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, Bool.not_eq_true'] at htr
      rcases htr with ⟨⟨hval, hl⟩, hr⟩
      intro w hw
      cases w with
      | nil =>
        simp only [List.append_nil]
        rcases hval with hv0 | hno
        · exact absurd hv0 hw
        · exact hno
      | cons x xs =>
        cases x
        · simpa [List.reverse_cons] using ihl (.a :: revPref) hl xs hw
        · simpa [List.reverse_cons] using ihr (.b :: revPref) hr xs hw
  simpa using hgo [] t h c hc

/-- Explicit synchronizing pair `(u, v) = (aabaaa, baba)` for `codeC`. -/
def syncU : Word := [.a, .a, .b, .a, .a, .a]
def syncV : Word := [.b, .a, .b, .a]

lemma trieC_noStraddle_sync : trieC.noStraddle syncU syncV = true := by decide

/-- Splitting lemma for a list of words whose concatenation equals `p ++ q`:
either the list splits cleanly into `L₁ ++ L₂` with `L₁.flatten = p` and `L₂.flatten = q`,
or some word `c ∈ L` strictly straddles the boundary between `p` and `q`. -/
lemma list_flatten_split {α : Type*} (L : List (List α)) (p q : List α)
    (hflat : L.flatten = p ++ q) :
    (∃ L₁ L₂ : List (List α), L = L₁ ++ L₂ ∧ L₁.flatten = p ∧ L₂.flatten = q) ∨
    (∃ L₁ L₂ : List (List α), ∃ c s t : List α,
      L = L₁ ++ c :: L₂ ∧ s ≠ [] ∧ t ≠ [] ∧ c = s ++ t ∧
      L₁.flatten ++ s = p ∧ t ++ L₂.flatten = q) := by
  induction L generalizing p with
  | nil =>
    simp only [List.flatten_nil] at hflat
    rcases List.append_eq_nil_iff.mp hflat.symm with ⟨rfl, rfl⟩
    exact Or.inl ⟨[], [], rfl, rfl, rfl⟩
  | cons c cs ih =>
    simp only [List.flatten_cons] at hflat
    by_cases hlen : c.length ≤ p.length
    · rcases List.append_eq_append_iff.mp hflat with ⟨p', hp, hcs⟩ | ⟨r, hr, hcs⟩
      · rcases ih p' hcs with ⟨L₁, L₂, rfl, h1, h2⟩ | ⟨L₁, L₂, c', s, t, rfl, hs, ht, hc', h1, h2⟩
        · exact Or.inl ⟨c :: L₁, L₂, rfl, by simp [hp, h1], h2⟩
        · exact Or.inr ⟨c :: L₁, L₂, c', s, t, rfl, hs, ht, hc', by simp [hp, h1], h2⟩
      · have hrlen : r.length = 0 := by
          have := congrArg List.length hr
          rw [List.length_append] at this
          omega
        have hr0 : r = [] := List.eq_nil_of_length_eq_zero hrlen
        subst hr0
        simp only [List.append_nil, List.nil_append] at hr hcs
        exact Or.inl ⟨[c], cs, rfl, by simp [hr], hcs.symm⟩
    · cases p with
      | nil =>
        simp only [List.nil_append] at hflat
        exact Or.inl ⟨[], c :: cs, rfl, rfl, hflat⟩
      | cons px pxs =>
        set p := px :: pxs
        have hppos : 0 < p.length := by simp [p]
        have hlt : p.length < c.length := by omega
        have htake : c.take p.length = p := by
          have := congrArg (List.take p.length) hflat
          rw [List.take_append_of_le_length (le_of_lt hlt), List.take_left] at this
          exact this
        have hdrop_eq : c.drop p.length ++ cs.flatten = q := by
          have := congrArg (List.drop p.length) hflat
          rw [List.drop_append_of_le_length (le_of_lt hlt), List.drop_left] at this
          exact this
        refine Or.inr ⟨[], cs, c, p, c.drop p.length, rfl, ?_, ?_, ?_, by simp, hdrop_eq⟩
        · exact List.ne_nil_of_length_pos hppos
        · intro hnil
          have := congrArg List.length hnil
          rw [List.length_drop] at this
          simp at this
          omega
        · conv_lhs => rw [← List.take_append_drop p.length c]
          rw [htake]

/-- **Section 6**: `codeC` is synchronized (witnessed by `(aabaaa, baba)`). -/
theorem codeC_isSynchronized : IsSynchronized (codeC : Set Word) := by
  refine ⟨syncU, syncV,
    ⟨[syncU], by simp [syncU, mem_codeC_sync_u], by simp⟩,
    ⟨[syncV], by simp [syncV, mem_codeC_baba], by simp⟩, ?_⟩
  intro x y hmem
  rcases hmem with ⟨L, hLmem, hLflat⟩
  have hflat : L.flatten = (x ++ syncU) ++ (syncV ++ y) := by
    simpa [List.append_assoc] using hLflat
  rcases list_flatten_split L (x ++ syncU) (syncV ++ y) hflat with
    ⟨L₁, L₂, rfl, h1, h2⟩ | ⟨L₁, L₂, c, s, t, rfl, hsne, htne, rfl, h1, h2⟩
  · refine ⟨⟨L₁, fun w hw => hLmem w (by simp [hw]), h1⟩,
            ⟨L₂, fun w hw => hLmem w (by simp [hw]), h2⟩⟩
  · exfalso
    have hcC : s ++ t ∈ codeC := hLmem (s ++ t) (by simp)
    have hclookup : trieC.lookup (s ++ t) ≠ 0 := by
      rw [mem_codeC_iff, codeCWords, Trie.mem_words_iff] at hcC
      exact hcC
    have hno := Trie.not_wordCanStraddle_of_noStraddle trieC_noStraddle_sync hclookup
    have hsuf : s <:+ syncU ∨ syncU <:+ s := by
      rcases List.append_eq_append_iff.mp h1 with ⟨r, _, hr2⟩ | ⟨r, _, hr2⟩
      · exact Or.inr ⟨r, hr2.symm⟩
      · exact Or.inl ⟨r, hr2.symm⟩
    have hpref : t <+: syncV ∨ syncV <+: t := by
      rcases List.append_eq_append_iff.mp h2 with ⟨r, hr1, _⟩ | ⟨r, hr1, _⟩
      · exact Or.inl ⟨r, hr1.symm⟩
      · exact Or.inr ⟨r, hr1.symm⟩
    have htrue : wordCanStraddle syncU syncV (s ++ t) = true := by
      unfold wordCanStraddle
      rw [List.any_eq_true]
      refine ⟨s.length, ?_, ?_⟩
      · rw [List.mem_range, List.length_append]
        have : 0 < t.length := List.length_pos_iff.mpr htne
        omega
      · have hspos : 0 < s.length := List.length_pos_iff.mpr hsne
        simp only [hspos, ite_true, List.take_left, List.drop_left, Bool.and_eq_true,
          Bool.or_eq_true, List.isSuffixOf_iff_suffix, List.isPrefixOf_iff_prefix]
        exact ⟨hsuf, hpref⟩
    rw [htrue] at hno
    cases hno

end CommutativeEquivalenceCounterexample
