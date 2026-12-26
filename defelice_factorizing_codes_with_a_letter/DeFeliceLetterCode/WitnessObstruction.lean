module

public import DeFeliceLetterCode.Defs
public import DeFeliceLetterCode.Witness

@[expose] public section

/-!
# Obstruction Proof for the 13-Word Witness (`DeFeliceLetterCode.WitnessObstruction`)

This module formalizes Sections 3.2 and 3.3 of the report, proving that the 13-word
positively factorizing binary maximal code `C₁₃` does not belong to `GeneratedSigned C₁₃`
(and hence not to `GeneratedPos C₁₃`):
1. `letterCount` / `letterLayer` / `letterDeg` graded-layer machinery over `BinLet`.
2. Irreducibility of `P₁₃` (`P₁₃_irreducible`) and `S₁₃` (`S₁₃_irreducible`) over `ℤ⟨a, b⟩`.
3. Exclusion of a final composition step (`C₁₃_not_comp_step`).
4. Exclusion of a final right-shared or left-shared substitution step
   (`C₁₃_not_substRight_step`, `C₁₃_not_substLeft_step`).
5. Structural induction over `GeneratedSigned` yielding `C₁₃_not_generatedSigned_equiv`,
   `C₁₃_not_generatedSigned`, and `C₁₃_not_generatedPos`.
-/

set_option autoImplicit false

namespace DeFeliceLetterCode

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section LetterLayers

/-- Number of occurrences of letter `x` in a binary word `w`. -/
def letterCount (x : BinLet) (w : List BinLet) : ℕ := w.count x

@[simp] theorem letterCount_nil (x : BinLet) : letterCount x [] = 0 := rfl

@[simp] theorem letterCount_cons_self (x : BinLet) (w : List BinLet) :
    letterCount x (x :: w) = letterCount x w + 1 := by
  simp [letterCount]

@[simp] theorem letterCount_cons_other (x : BinLet) (w : List BinLet) :
    letterCount x (x.other :: w) = letterCount x w := by
  simp [letterCount, BinLet.other_ne x]

@[simp] theorem letterCount_append (x : BinLet) (u v : List BinLet) :
    letterCount x (u ++ v) = letterCount x u + letterCount x v := by
  simp [letterCount, List.count_append]

@[simp] theorem letterCount_singleton_self (x : BinLet) : letterCount x [x] = 1 := by
  simp [letterCount]

@[simp] theorem letterCount_singleton_other (x : BinLet) : letterCount x [x.other] = 0 := by
  simp [letterCount, BinLet.other_ne x]

/-- Homogeneous `x`-layer `k` of `F : FPS BinLet ℤ`. -/
def letterLayer (x : BinLet) (k : ℕ) (F : FPS BinLet ℤ) : FPS BinLet ℤ :=
  ⟨fun w => if letterCount x w = k then F.coeff w else 0⟩

@[simp]
theorem letterLayer_coeff (x : BinLet) (k : ℕ) (F : FPS BinLet ℤ) (w : List BinLet) :
    (letterLayer x k F).coeff w = if letterCount x w = k then F.coeff w else 0 := rfl

theorem letterLayer_isPoly (x : BinLet) (k : ℕ) {F : FPS BinLet ℤ} (hF : F.IsPoly) :
    (letterLayer x k F).IsPoly := by
  refine hF.subset fun w hw => ?_
  simp only [mem_wsSupport, letterLayer_coeff] at hw ⊢
  split_ifs at hw <;> simp_all

@[simp]
theorem letterLayer_zero (x : BinLet) (k : ℕ) :
    letterLayer x k (0 : FPS BinLet ℤ) = 0 := by
  ext w; simp

@[simp]
theorem letterLayer_add (x : BinLet) (k : ℕ) (F G : FPS BinLet ℤ) :
    letterLayer x k (F + G) = letterLayer x k F + letterLayer x k G := by
  ext w; by_cases h : letterCount x w = k <;> simp [h]

@[simp]
theorem letterLayer_neg (x : BinLet) (k : ℕ) (F : FPS BinLet ℤ) :
    letterLayer x k (-F) = -letterLayer x k F := by
  ext w; by_cases h : letterCount x w = k <;> simp [h]

@[simp]
theorem letterLayer_sub (x : BinLet) (k : ℕ) (F G : FPS BinLet ℤ) :
    letterLayer x k (F - G) = letterLayer x k F - letterLayer x k G := by
  ext w; by_cases h : letterCount x w = k <;> simp [h]

theorem letterLayer_single_eq (x : BinLet) {k : ℕ} {w : List BinLet}
    (hw : letterCount x w = k) (c : ℤ) :
    letterLayer x k (FPS.single w c) = FPS.single w c := by
  classical
  ext u
  by_cases hu : u = w
  · subst hu; simp [hw]
  · simp [hu]

theorem letterLayer_single_ne (x : BinLet) {k : ℕ} {w : List BinLet}
    (hw : letterCount x w ≠ k) (c : ℤ) :
    letterLayer x k (FPS.single w c) = 0 := by
  classical
  ext u
  by_cases hu : u = w
  · subst hu; simp [hw]
  · simp [hu]

theorem letterLayer_one_zero (x : BinLet) :
    letterLayer x 0 (1 : FPS BinLet ℤ) = 1 := by
  rw [← FPS.single_nil_one, letterLayer_single_eq x (letterCount_nil x) 1]

theorem letterLayer_one_pos (x : BinLet) {k : ℕ} (hk : 0 < k) :
    letterLayer x k (1 : FPS BinLet ℤ) = 0 := by
  rw [← FPS.single_nil_one, letterLayer_single_ne x (by simp; omega) 1]

theorem letterLayer_mul (x : BinLet) (F G : FPS BinLet ℤ) (k : ℕ) :
    letterLayer x k (F * G) =
      ∑ i ∈ Finset.range (k + 1), letterLayer x i F * letterLayer x (k - i) G := by
  ext w
  rw [letterLayer_coeff, sum_coeff]
  by_cases hwk : letterCount x w = k
  · rw [ite_eq_left hwk, mul_coeff, Finset.sum_congr rfl (fun i _ => mul_coeff _ _ w), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : letterCount x (w.take j) + letterCount x (w.drop j) = k := by
      rw [← letterCount_append, List.take_append_drop, hwk]
    have hmem : letterCount x (w.take j) ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (letterCount x (w.take j))]
    · have hd : letterCount x (w.drop j) = k - letterCount x (w.take j) := by omega
      simp [hd]
    · intro i _ hne
      have hi1 : letterCount x (w.take j) ≠ i := Ne.symm hne
      simp [hi1]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hwk]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit : letterCount x (w.take j) + letterCount x (w.drop j) = letterCount x w := by
      rw [← letterCount_append, List.take_append_drop]
    by_cases h1 : letterCount x (w.take j) = i
    · have h2 : letterCount x (w.drop j) ≠ k - i := by omega
      simp [h1, h2]
    · simp [h1]

theorem letterLayer_mul_zero (x : BinLet) (F G : FPS BinLet ℤ) :
    letterLayer x 0 (F * G) = letterLayer x 0 F * letterLayer x 0 G := by
  simp [letterLayer_mul]

/-- Maximum `x`-degree of a polynomial `F : FPS BinLet ℤ` (`0` if not `IsPoly`). -/
noncomputable def letterDeg (x : BinLet) (F : FPS BinLet ℤ) : ℕ :=
  open Classical in if hF : F.IsPoly then (FPS.suppFinset hF).sup (letterCount x) else 0

theorem letterLayer_eq_zero_of_letterDeg_lt (x : BinLet) {F : FPS BinLet ℤ} (hF : F.IsPoly)
    {k : ℕ} (hk : letterDeg x F < k) : letterLayer x k F = 0 := by
  ext w
  rw [letterLayer_coeff, zero_coeff]
  split_ifs with hwk
  · by_contra hne
    have hmem : w ∈ FPS.suppFinset hF := (FPS.mem_suppFinset hF).mpr hne
    have hle : letterCount x w ≤ (FPS.suppFinset hF).sup (letterCount x) := Finset.le_sup hmem
    have hdeg : letterDeg x F = (FPS.suppFinset hF).sup (letterCount x) := dite_eq_left hF
    omega
  · rfl

theorem coeff_eq_zero_of_letterDeg_lt (x : BinLet) {F : FPS BinLet ℤ} (hF : F.IsPoly)
    {w : List BinLet} (hw : letterDeg x F < letterCount x w) : F.coeff w = 0 := by
  have h := congrArg (fun H : FPS BinLet ℤ => H.coeff w)
    (letterLayer_eq_zero_of_letterDeg_lt x hF hw)
  simpa using h

theorem letterLayer_letterDeg_ne_zero (x : BinLet) {F : FPS BinLet ℤ} (hF : F.IsPoly)
    (hne : F ≠ 0) : letterLayer x (letterDeg x F) F ≠ 0 := by
  have hnonempty : (FPS.suppFinset hF).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext w
    by_contra hw
    have hmem : w ∈ FPS.suppFinset hF := (FPS.mem_suppFinset hF).mpr hw
    rw [hempty] at hmem
    simp at hmem
  obtain ⟨w, hw_mem, hw_sup⟩ := (FPS.suppFinset hF).exists_mem_eq_sup hnonempty (letterCount x)
  have hwt : letterCount x w = letterDeg x F := by rw [letterDeg, dite_eq_left hF, hw_sup]
  intro h0
  have hc := congrArg (fun H : FPS BinLet ℤ => H.coeff w) h0
  simp [hwt, (FPS.mem_suppFinset hF).mp hw_mem] at hc

theorem eq_sum_letterLayer (x : BinLet) {F : FPS BinLet ℤ} (hF : F.IsPoly) :
    F = ∑ k ∈ Finset.range (letterDeg x F + 1), letterLayer x k F := by
  ext w
  rw [sum_coeff]
  by_cases hw0 : F.coeff w = 0
  · rw [hw0, Finset.sum_eq_zero]
    intro k _
    rw [letterLayer_coeff, hw0, ite_self]
  · have hmem_supp : w ∈ FPS.suppFinset hF := (FPS.mem_suppFinset hF).mpr hw0
    have hle : letterCount x w ≤ letterDeg x F := by
      rw [letterDeg, dite_eq_left hF]
      exact Finset.le_sup hmem_supp
    have hmem : letterCount x w ∈ Finset.range (letterDeg x F + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (letterCount x w)]
    · simp
    · intro k _ hne
      simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot

theorem letterDeg_le_of_forall_letterLayer_eq_zero (x : BinLet) {F : FPS BinLet ℤ}
    (hF : F.IsPoly) (N : ℕ) (h : ∀ k, N < k → letterLayer x k F = 0) :
    letterDeg x F ≤ N := by
  classical
  rw [letterDeg, dite_eq_left hF]
  refine Finset.sup_le fun w hw => ?_
  by_contra hlt
  have hk : N < letterCount x w := Nat.lt_of_not_ge hlt
  have h0 := congrArg (fun H : FPS BinLet ℤ => H.coeff w) (h (letterCount x w) hk)
  simp only [letterLayer_coeff, ↓reduceIte, zero_coeff] at h0
  exact (FPS.mem_suppFinset hF).mp hw h0

theorem letterDeg_mul (x : BinLet) {F G : FPS BinLet ℤ} (hFp : F.IsPoly) (hGp : G.IsPoly)
    (hF : F ≠ 0) (hG : G ≠ 0) :
    letterDeg x (F * G) = letterDeg x F + letterDeg x G ∧
    letterLayer x (letterDeg x F + letterDeg x G) (F * G) =
      letterLayer x (letterDeg x F) F * letterLayer x (letterDeg x G) G := by
  have htop : letterLayer x (letterDeg x F + letterDeg x G) (F * G) =
      letterLayer x (letterDeg x F) F * letterLayer x (letterDeg x G) G := by
    rw [letterLayer_mul]
    have hmem : letterDeg x F ∈ Finset.range (letterDeg x F + letterDeg x G + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (letterDeg x F)]
    · simp
    · intro i _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hGlt : letterDeg x G < letterDeg x F + letterDeg x G - i := by omega
        rw [letterLayer_eq_zero_of_letterDeg_lt x hGp hGlt, mul_zero]
      · rw [letterLayer_eq_zero_of_letterDeg_lt x hFp hgt, zero_mul]
    · intro hnot; exact absurd hmem hnot
  have htop_ne : letterLayer x (letterDeg x F + letterDeg x G) (F * G) ≠ 0 := by
    rw [htop]
    exact mul_ne_zero_of_isPoly (letterLayer_isPoly x _ hFp) (letterLayer_isPoly x _ hGp)
      (letterLayer_letterDeg_ne_zero x hFp hF) (letterLayer_letterDeg_ne_zero x hGp hG)
  have hFGp : (F * G).IsPoly := hFp.mul hGp
  have hle : letterDeg x (F * G) ≤ letterDeg x F + letterDeg x G := by
    refine letterDeg_le_of_forall_letterLayer_eq_zero x hFGp (letterDeg x F + letterDeg x G)
      fun k hk => ?_
    rw [letterLayer_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hiF : letterDeg x F < i
    · rw [letterLayer_eq_zero_of_letterDeg_lt x hFp hiF, zero_mul]
    · have hkG : letterDeg x G < k - i := by omega
      rw [letterLayer_eq_zero_of_letterDeg_lt x hGp hkG, mul_zero]
  have hge : letterDeg x F + letterDeg x G ≤ letterDeg x (F * G) := by
    by_contra hlt
    exact htop_ne (letterLayer_eq_zero_of_letterDeg_lt x hFGp (Nat.lt_of_not_ge hlt))
  exact ⟨le_antisymm hle hge, htop⟩

theorem eq_one_of_letterDeg_zero {F : FPS BinLet ℤ} (hFp : F.IsPoly)
    (hF0 : F.coeff [] = 1) (ha : letterDeg .a F = 0) (hb : letterDeg .b F = 0) : F = 1 := by
  ext w
  cases w with
  | nil => simp [hF0]
  | cons c cs =>
    rw [one_coeff_cons]
    cases c with
    | a =>
      have hgt : letterDeg .a F < letterCount .a (.a :: cs) := by simp [ha]
      exact coeff_eq_zero_of_letterDeg_lt .a hFp hgt
    | b =>
      have hgt : letterDeg .b F < letterCount .b (.b :: cs) := by simp [hb]
      exact coeff_eq_zero_of_letterDeg_lt .b hFp hgt

theorem ne_zero_of_coeff_nil_one {F : FPS BinLet ℤ} (hF0 : F.coeff [] = 1) : F ≠ 0 := by
  intro h0
  rw [h0, zero_coeff] at hF0
  omega

theorem eq_replicate_of_letterCount_other_zero (x : BinLet) {w : List BinLet}
    (hx : letterCount x.other w = 0) : w = List.replicate w.length x := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun c hc => ?_⟩
  by_contra hne
  have hc_eq : c = x.other := by cases x <;> cases c <;> simp_all
  subst hc_eq
  have hpos : 0 < w.count x.other := List.count_pos_iff.mpr hc
  change 0 < letterCount x.other w at hpos
  omega

end LetterLayers

section WitnessIrreducibility

private theorem P₁₃_aLayer_0 :
    letterLayer .a 0 P₁₃ = 1 + FPS.single [.b] 1 := by
  rw [P₁₃, letterLayer_add, letterLayer_add, letterLayer_one_zero,
    letterLayer_single_eq .a (by decide : letterCount .a [.b] = 0),
    letterLayer_single_ne .a (by decide : letterCount .a [.b, .b, .b, .a] ≠ 0), add_zero]

private theorem P₁₃_aLayer_1 :
    letterLayer .a 1 P₁₃ = FPS.single [.b, .b, .b, .a] 1 := by
  rw [P₁₃, letterLayer_add, letterLayer_add, letterLayer_one_pos .a (by decide),
    letterLayer_single_ne .a (by decide : letterCount .a [.b] ≠ 1),
    letterLayer_single_eq .a (by decide : letterCount .a [.b, .b, .b, .a] = 1),
    zero_add, zero_add]

private theorem P₁₃_aDeg : letterDeg .a P₁₃ = 1 := by
  apply le_antisymm
  · refine letterDeg_le_of_forall_letterLayer_eq_zero .a P₁₃_isPoly 1 fun k hk => ?_
    rw [P₁₃, letterLayer_add, letterLayer_add, letterLayer_one_pos .a (by omega),
      letterLayer_single_ne .a (by simp [letterCount]; omega),
      letterLayer_single_ne .a (by simp [letterCount]; omega), add_zero, add_zero]
  · by_contra hlt
    have h := P₁₃_aLayer_1
    rw [letterLayer_eq_zero_of_letterDeg_lt .a P₁₃_isPoly (by omega)] at h
    have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .b, .b, .a]) h
    simp at hc

private theorem P₁₃_bLayer_3 :
    letterLayer .b 3 P₁₃ = FPS.single [.b, .b, .b, .a] 1 := by
  rw [P₁₃, letterLayer_add, letterLayer_add, letterLayer_one_pos .b (by decide),
    letterLayer_single_ne .b (by decide : letterCount .b [.b] ≠ 3),
    letterLayer_single_eq .b (by decide : letterCount .b [.b, .b, .b, .a] = 3),
    zero_add, zero_add]

private theorem P₁₃_bDeg : letterDeg .b P₁₃ = 3 := by
  apply le_antisymm
  · refine letterDeg_le_of_forall_letterLayer_eq_zero .b P₁₃_isPoly 3 fun k hk => ?_
    rw [P₁₃, letterLayer_add, letterLayer_add, letterLayer_one_pos .b (by omega),
      letterLayer_single_ne .b (by simp [letterCount]; omega),
      letterLayer_single_ne .b (by simp [letterCount]; omega), add_zero, add_zero]
  · by_contra hlt
    have h := P₁₃_bLayer_3
    rw [letterLayer_eq_zero_of_letterDeg_lt .b P₁₃_isPoly (by omega)] at h
    have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .b, .b, .a]) h
    simp at hc

private theorem S₁₃_bLayer_0 : letterLayer .b 0 S₁₃ = 1 := by
  rw [S₁₃, letterLayer_add, letterLayer_add, letterLayer_add, letterLayer_one_zero,
    letterLayer_single_ne .b (by decide : letterCount .b [.b, .a] ≠ 0),
    letterLayer_single_ne .b (by decide : letterCount .b [.a, .b, .a] ≠ 0),
    letterLayer_single_ne .b (by decide : letterCount .b [.b, .a, .b, .a] ≠ 0),
    add_zero, add_zero, add_zero]

private theorem S₁₃_bLayer_1 :
    letterLayer .b 1 S₁₃ = FPS.single [.b, .a] 1 + FPS.single [.a, .b, .a] 1 := by
  rw [S₁₃, letterLayer_add, letterLayer_add, letterLayer_add,
    letterLayer_one_pos .b (by decide),
    letterLayer_single_eq .b (by decide : letterCount .b [.b, .a] = 1),
    letterLayer_single_eq .b (by decide : letterCount .b [.a, .b, .a] = 1),
    letterLayer_single_ne .b (by decide : letterCount .b [.b, .a, .b, .a] ≠ 1),
    zero_add, add_zero]

private theorem S₁₃_bLayer_2 :
    letterLayer .b 2 S₁₃ = FPS.single [.b, .a, .b, .a] 1 := by
  rw [S₁₃, letterLayer_add, letterLayer_add, letterLayer_add,
    letterLayer_one_pos .b (by decide),
    letterLayer_single_ne .b (by decide : letterCount .b [.b, .a] ≠ 2),
    letterLayer_single_ne .b (by decide : letterCount .b [.a, .b, .a] ≠ 2),
    letterLayer_single_eq .b (by decide : letterCount .b [.b, .a, .b, .a] = 2),
    zero_add, zero_add, zero_add]

private theorem S₁₃_bDeg : letterDeg .b S₁₃ = 2 := by
  apply le_antisymm
  · refine letterDeg_le_of_forall_letterLayer_eq_zero .b S₁₃_isPoly 2 fun k hk => ?_
    rw [S₁₃, letterLayer_add, letterLayer_add, letterLayer_add, letterLayer_one_pos .b (by omega),
      letterLayer_single_ne .b (by simp [letterCount]; omega),
      letterLayer_single_ne .b (by simp [letterCount]; omega),
      letterLayer_single_ne .b (by simp [letterCount]; omega),
      add_zero, add_zero, add_zero]
  · by_contra hlt
    have h := S₁₃_bLayer_2
    rw [letterLayer_eq_zero_of_letterDeg_lt .b S₁₃_isPoly (by omega)] at h
    have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .a, .b, .a]) h
    simp at hc

/-- Irreducibility of `P₁₃` as a product of polynomials of constant term `1` (Section 3.2). -/
theorem P₁₃_irreducible {F G : FPS BinLet ℤ}
    (hFp : F.IsPoly) (hGp : G.IsPoly) (hF0 : F.coeff [] = 1) (hG0 : G.coeff [] = 1)
    (hFG : P₁₃ = F * G) : F = 1 ∨ G = 1 := by
  have hFne : F ≠ 0 := ne_zero_of_coeff_nil_one hF0
  have hGne : G ≠ 0 := ne_zero_of_coeff_nil_one hG0
  obtain ⟨hdeg, htop⟩ := letterDeg_mul .a hFp hGp hFne hGne
  rw [← hFG, P₁₃_aDeg] at hdeg
  have hcases : (letterDeg .a F = 0 ∧ letterDeg .a G = 1) ∨
      (letterDeg .a F = 1 ∧ letterDeg .a G = 0) := by omega
  rcases hcases with ⟨haF, haG⟩ | ⟨haF, haG⟩
  · have hF_eq : F = letterLayer .a 0 F := by
      conv_lhs => rw [eq_sum_letterLayer .a hFp, haF, Finset.sum_range_one]
    have hlayer0 : 1 + FPS.single [.b] 1 = F * letterLayer .a 0 G := by
      rw [← P₁₃_aLayer_0, hFG, letterLayer_mul_zero, ← hF_eq]
    set G₀ : FPS BinLet ℤ := letterLayer .a 0 G
    have hG0p : G₀.IsPoly := letterLayer_isPoly .a 0 hGp
    have hG0_nil : G₀.coeff [] = 1 := by simp [G₀, hG0]
    have hG0ne : G₀ ≠ 0 := ne_zero_of_coeff_nil_one hG0_nil
    obtain ⟨hbdeg, _⟩ := letterDeg_mul .b hFp hG0p hFne hG0ne
    rw [← hlayer0] at hbdeg
    let Q₀ : FPS BinLet ℤ := 1 + FPS.single [.b] 1
    have hQ0p : Q₀.IsPoly := FPS.isPoly_one.add (FPS.isPoly_single _ _)
    have hb1 : letterDeg .b Q₀ = 1 := by
      apply le_antisymm
      · refine letterDeg_le_of_forall_letterLayer_eq_zero .b hQ0p 1 fun k hk => ?_
        dsimp [Q₀]
        rw [letterLayer_add, letterLayer_one_pos .b (by omega),
          letterLayer_single_ne .b (by simp [letterCount]; omega), add_zero]
      · by_contra hlt
        have h := letterLayer_eq_zero_of_letterDeg_lt .b hQ0p (by omega : letterDeg .b Q₀ < 1)
        have hc := congrArg (fun H : FPS BinLet ℤ => H.coeff [.b]) h
        simp [Q₀] at hc
    change letterDeg .b Q₀ = letterDeg .b F + letterDeg .b G₀ at hbdeg
    rw [hb1] at hbdeg
    have hbcases : letterDeg .b F = 0 ∨ (letterDeg .b F = 1 ∧ letterDeg .b G₀ = 0) := by omega
    rcases hbcases with hbF | ⟨_, hbG0⟩
    · exact Or.inl (eq_one_of_letterDeg_zero hFp hF0 haF hbF)
    · exfalso
      have haG0 : letterDeg .a G₀ = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine letterDeg_le_of_forall_letterLayer_eq_zero .a hG0p 0 fun k hk => ?_
        ext w
        by_cases hwk : letterCount .a w = k
        · rw [letterLayer_coeff, ite_eq_left hwk, zero_coeff]
          simp [G₀, show letterCount .a w ≠ 0 by omega]
        · simp [hwk]
      have hG0_one : G₀ = 1 := eq_one_of_letterDeg_zero hG0p hG0_nil haG0 hbG0
      rw [hG0_one, mul_one] at hlayer0
      have htop' : FPS.single [.b, .b, .b, .a] (1 : ℤ) = F * letterLayer .a 1 G := by
        rw [← P₁₃_aLayer_1, hFG]
        have htop_eq : letterLayer .a (letterDeg .a F + letterDeg .a G) (F * G) =
            letterLayer .a 1 (F * G) := by rw [haF, haG]
        rw [← htop_eq, htop, haF, haG, ← hF_eq]
      obtain ⟨u, _, _, _, _, _, hu_single, _⟩ :=
        singleton_of_mul_eq_single hFp (letterLayer_isPoly .a 1 hGp)
          (by decide : (1 : ℤ) ≠ 0) htop'.symm
      rw [← hlayer0] at hu_single
      have hc0 := congrArg (fun H : FPS BinLet ℤ => H.coeff []) hu_single
      have hc1 := congrArg (fun H : FPS BinLet ℤ => H.coeff [.b]) hu_single
      classical
      by_cases hu : u = []
      · subst hu
        simp at hc1
      · simp [Ne.symm hu] at hc0
  · have hG_eq : G = letterLayer .a 0 G := by
      conv_lhs => rw [eq_sum_letterLayer .a hGp, haG, Finset.sum_range_one]
    have htop' : FPS.single [.b, .b, .b, .a] (1 : ℤ) = letterLayer .a 1 F * G := by
      rw [← P₁₃_aLayer_1, hFG]
      have htop_eq : letterLayer .a (letterDeg .a F + letterDeg .a G) (F * G) =
          letterLayer .a 1 (F * G) := by rw [haF, haG]
      rw [← htop_eq, htop, haF, haG, ← hG_eq]
    obtain ⟨_, v, _, cv, _, _, _, hv_single⟩ :=
      singleton_of_mul_eq_single (letterLayer_isPoly .a 1 hFp) hGp
        (by decide : (1 : ℤ) ≠ 0) htop'.symm
    have hvnil : v = [] := by
      by_contra hne
      have hc := congrArg (fun H : FPS BinLet ℤ => H.coeff []) hv_single
      rw [hG0, FPS.single_coeff_of_ne (Ne.symm hne)] at hc
      omega
    subst hvnil
    have hcv : cv = 1 := by
      have hc := congrArg (fun H : FPS BinLet ℤ => H.coeff []) hv_single
      simpa [hG0] using hc.symm
    subst hcv
    rw [FPS.single_nil_one] at hv_single
    exact Or.inr hv_single

/-- Irreducibility of `S₁₃` as a product of polynomials of constant term `1` (Section 3.2). -/
theorem S₁₃_irreducible {F G : FPS BinLet ℤ}
    (hFp : F.IsPoly) (hGp : G.IsPoly) (hF0 : F.coeff [] = 1) (hG0 : G.coeff [] = 1)
    (hFG : S₁₃ = F * G) : F = 1 ∨ G = 1 := by
  have hFne : F ≠ 0 := ne_zero_of_coeff_nil_one hF0
  have hGne : G ≠ 0 := ne_zero_of_coeff_nil_one hG0
  have h0 : (1 : FPS BinLet ℤ) = letterLayer .b 0 F * letterLayer .b 0 G := by
    rw [← S₁₃_bLayer_0, hFG, letterLayer_mul_zero]
  have h0_cases := isUnit_of_mul_eq_one (letterLayer_isPoly .b 0 hFp)
    (letterLayer_isPoly .b 0 hGp) h0.symm
  have hF0_layer : letterLayer .b 0 F = 1 := by
    rcases h0_cases with ⟨hF1, _⟩ | ⟨hF1, _⟩
    · exact hF1
    · have hc := congrArg (fun H : FPS BinLet ℤ => H.coeff []) hF1
      simp [hF0] at hc
  have hG0_layer : letterLayer .b 0 G = 1 := by
    rcases h0_cases with ⟨_, hG1⟩ | ⟨_, hG1⟩
    · exact hG1
    · have hc := congrArg (fun H : FPS BinLet ℤ => H.coeff []) hG1
      simp [hG0] at hc
  obtain ⟨hdeg, htop⟩ := letterDeg_mul .b hFp hGp hFne hGne
  rw [← hFG, S₁₃_bDeg] at hdeg
  by_cases hFdeg0 : letterDeg .b F = 0
  · left
    rw [eq_sum_letterLayer .b hFp, hFdeg0, Finset.sum_range_one, hF0_layer]
  · by_cases hGdeg0 : letterDeg .b G = 0
    · right
      rw [eq_sum_letterLayer .b hGp, hGdeg0, Finset.sum_range_one, hG0_layer]
    · exfalso
      have hFdeg1 : letterDeg .b F = 1 := by omega
      have hGdeg1 : letterDeg .b G = 1 := by omega
      set F₁ : FPS BinLet ℤ := letterLayer .b 1 F
      set G₁ : FPS BinLet ℤ := letterLayer .b 1 G
      have htop' : F₁ * G₁ = FPS.single [.b, .a, .b, .a] 1 := by
        have h := htop
        rw [hFdeg1, hGdeg1, ← hFG, S₁₃_bLayer_2] at h
        exact h.symm
      obtain ⟨u, v, cu, cv, huv, hmul_c, hu_single, hv_single⟩ :=
        singleton_of_mul_eq_single (letterLayer_isPoly .b 1 hFp) (letterLayer_isPoly .b 1 hGp)
          (by decide : (1 : ℤ) ≠ 0) htop'
      have hcu_ne : cu ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul_c; omega
      have hu_b : letterCount .b u = 1 := by
        have hc : (letterLayer .b 1 F).coeff u ≠ 0 := by
          rw [hu_single, FPS.single_coeff_self]
          exact hcu_ne
        by_contra hne
        simp [hne] at hc
      have hlayer1 : FPS.single [.b, .a] 1 + FPS.single [.a, .b, .a] 1 =
          FPS.single u cu + FPS.single v cv := by
        have h := congrArg (letterLayer .b 1) hFG
        rw [S₁₃_bLayer_1, letterLayer_mul, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, hF0_layer, hG0_layer,
          one_mul, mul_one, hu_single, hv_single, add_comm (FPS.single v cv)] at h
        exact h
      have hu_take : u = ([.b, .a, .b, .a] : List BinLet).take u.length := by
        have h := congrArg (List.take u.length) huv
        simpa using h
      have hv_drop : v = ([.b, .a, .b, .a] : List BinLet).drop u.length := by
        have h := congrArg (List.drop u.length) huv
        simpa using h
      have hulen : u.length ≤ 4 := by
        have h := congrArg List.length huv
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      rcases hlen : u.length with _ | _ | _ | _ | _ | n
      · rw [hlen] at hu_take; simp at hu_take; subst hu_take; simp at hu_b
      · rw [hlen] at hu_take hv_drop
        simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hu_take hv_drop
        rw [hu_take, hv_drop] at hlayer1
        have hc := congrArg (fun H : FPS BinLet ℤ => H.coeff [.b]) hlayer1
        simp only [add_coeff, FPS.single_coeff] at hc
        exact hcu_ne (by simpa using hc.symm)
      · rw [hlen] at hu_take hv_drop
        simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hu_take hv_drop
        rw [hu_take, hv_drop] at hlayer1
        have hc := congrArg (fun H : FPS BinLet ℤ => H.coeff [.a, .b, .a]) hlayer1
        simp only [add_coeff, FPS.single_coeff] at hc
        simp at hc
      · rw [hlen] at hu_take; simp at hu_take; rw [hu_take] at hu_b; simp [letterCount] at hu_b
      · rw [hlen] at hu_take; simp at hu_take; rw [hu_take] at hu_b; simp [letterCount] at hu_b
      · omega

end WitnessIrreducibility

section StepExclusions

private def alphaSubOne_bin : SparsePoly BinLet :=
  [([.a], 1), ([.b], 1), ([], -1)]

private def P₁₃_bin : SparsePoly BinLet :=
  [([], 1), ([.b], 1), ([.b, .b, .b, .a], 1)]

private def PA₁₃_bin : SparsePoly BinLet :=
  [ ([], -1), ([.a], 1), ([.b, .a], 1), ([.b, .b], 1)
  , ([.b, .b, .b, .a], -1), ([.b, .b, .b, .a, .a], 1), ([.b, .b, .b, .a, .b], 1)
  ]

private def S₁₃_bin : SparsePoly BinLet :=
  [([], 1), ([.b, .a], 1), ([.a, .b, .a], 1), ([.b, .a, .b, .a], 1)]

private theorem sparseToFPS_alphaSubOne :
    sparseToFPS alphaSubOne_bin = FPS.alpha BinLet - 1 := by
  have hmem : ∀ c : BinLet, c ∈ ([.a, .b] : List BinLet) := fun c => by cases c <;> simp
  have hnd : ([.a, .b] : List BinLet).Nodup := by decide
  have h1 : alphaSubOne_bin = ([BinLet.a, .b].map (fun c => ([c], (1 : ℤ))) ++ [([], -1)]) := rfl
  rw [h1, sparseToFPS_append, sparseToFPS_alpha_eq hmem hnd,
    sparseToFPS_cons, sparseToFPS_nil, add_zero]
  ext w
  by_cases hw : w = [] <;> simp [hw]

private theorem sparseToFPS_P₁₃_bin : sparseToFPS P₁₃_bin = P₁₃ := by
  simp [P₁₃_bin, P₁₃, sparseToFPS_cons, FPS.single_nil_one, add_assoc]

private theorem sparseToFPS_S₁₃_bin : sparseToFPS S₁₃_bin = S₁₃ := by
  simp [S₁₃_bin, S₁₃, sparseToFPS_cons, FPS.single_nil_one, add_assoc]

private theorem PA₁₃_bin_verify :
    verifySparseEq cmpBinLet (sparseMul P₁₃_bin alphaSubOne_bin) PA₁₃_bin = true := by
  decide

private theorem PA₁₃_eq : P₁₃ * (FPS.alpha BinLet - 1) = sparseToFPS PA₁₃_bin := by
  have hs := verifySparseEq_sound cmpBinLet cmpBinLet_eq _ _ PA₁₃_bin_verify
  rw [sparseToFPS_mul, sparseToFPS_P₁₃_bin, sparseToFPS_alphaSubOne] at hs
  exact hs

private theorem mul_coeff_b (F G : FPS BinLet ℤ) :
    (F * G).coeff [.b] = F.coeff [] * G.coeff [.b] + F.coeff [.b] * G.coeff [] := by
  rw [mul_coeff]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two]
  rfl

private theorem mul_coeff_ba (F G : FPS BinLet ℤ) :
    (F * G).coeff [.b, .a] =
      F.coeff [] * G.coeff [.b, .a] + F.coeff [.b] * G.coeff [.a] +
      F.coeff [.b, .a] * G.coeff [] := by
  rw [mul_coeff]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three]
  rfl

private theorem mul_coeff_bbba (F G : FPS BinLet ℤ) :
    (F * G).coeff [.b, .b, .b, .a] =
      F.coeff [] * G.coeff [.b, .b, .b, .a] +
      F.coeff [.b] * G.coeff [.b, .b, .a] +
      F.coeff [.b, .b] * G.coeff [.b, .a] +
      F.coeff [.b, .b, .b] * G.coeff [.a] +
      F.coeff [.b, .b, .b, .a] * G.coeff [] := by
  rw [mul_coeff]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_five]
  rfl

private theorem AS₁₃_coeff_ba :
    ((FPS.alpha BinLet - 1) * S₁₃).coeff [.b, .a] = -1 := by
  have hS_a : S₁₃.coeff [.a] = 0 := by rw [← sparseToFPS_S₁₃_bin, sparseToFPS_coeff]; decide
  have hS_ba : S₁₃.coeff [.b, .a] = 1 := by rw [← sparseToFPS_S₁₃_bin, sparseToFPS_coeff]; decide
  rw [sub_mul, one_mul, sub_coeff, mul_coeff_ba]
  simp [FPS.alpha_coeff, hS_a, hS_ba]

private theorem PA₁₃_coeff_bbba :
    (P₁₃ * (FPS.alpha BinLet - 1)).coeff [.b, .b, .b, .a] = -1 := by
  rw [PA₁₃_eq, sparseToFPS_coeff]; decide

private theorem PA₁₃_coeff_nil :
    (P₁₃ * (FPS.alpha BinLet - 1)).coeff [] = -1 := by
  rw [PA₁₃_eq, sparseToFPS_coeff]; decide

private theorem PA₁₃_coeff_b :
    (P₁₃ * (FPS.alpha BinLet - 1)).coeff [.b] = 0 := by
  rw [PA₁₃_eq, sparseToFPS_coeff]; decide

private theorem PA₁₃_coeff_bbb :
    (P₁₃ * (FPS.alpha BinLet - 1)).coeff [.b, .b, .b] = 0 := by
  rw [PA₁₃_eq, sparseToFPS_coeff]; decide

private theorem char_coeff_nonneg {A : Type*} (C : Set (List A)) (w : List A) :
    0 ≤ (FPS.char C : FPS A ℤ).coeff w := by
  classical
  rw [FPS.char_coeff]
  split_ifs <;> decide

private theorem evalSparse_eq_zero_of_all_ne {A : Type*} [DecidableEq A]
    (sp : SparsePoly A) (u : List A) (hnot : ∀ p ∈ sp, p.1 ≠ u) :
    evalSparse sp u = 0 := by
  induction sp with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨v, c⟩
    simp only [evalSparse_cons, ite_eq_right (hnot (v, c) (by simp)), zero_add]
    exact ih fun p hp => hnot p (by simp [hp])

/-- Excluding a final composition step (Section 3.2). -/
theorem C₁₃_not_comp_step {T : Type*} [Fintype T] (φ : T → List BinLet)
    (hφ : Function.Injective φ) {X : Set (List T)}
    (hXfin : X.Finite) (hXmax : IsMaximalCode X)
    (hYmax : IsMaximalCode (Set.range φ))
    {P_X Q_X : FPS T ℤ} {P_Y Q_Y : FPS BinLet ℤ}
    (hXfact : IsFactorization X P_X Q_X)
    (hYfact : IsFactorization (Set.range φ) P_Y Q_Y)
    (hcomp : wordLift φ '' X = C₁₃) :
    (∃ e' : BinLet ≃ T, X = List.map e' '' C₁₃) ∨ Set.range φ = C₁₃ := by
  have hYfin : (Set.range φ).Finite := Set.finite_range φ
  have hφ_ne : ∀ t, φ t ≠ [] := fun t => hYmax.isCode.ne_nil (Set.mem_range_self t)
  obtain ⟨_, _, hCfact⟩ := comp_factorizes (posOnly := false) φ hφ hXfin hXmax hYfin hYmax
    ⟨hXfact, fun hc => by cases hc⟩ ⟨hYfact, fun hc => by cases hc⟩
  rw [hcomp] at hCfact
  obtain ⟨hP, hS⟩ := C₁₃_unique_factorization hCfact.1
  have hLP_nil : (liftPoly φ P_X).coeff [] = 1 := by
    rw [liftPoly_nil hφ_ne hXfact.polyP, hXfact.nilP]
  have hLQ_nil : (liftPoly φ Q_X).coeff [] = 1 := by
    rw [liftPoly_nil hφ_ne hXfact.polyQ, hXfact.nilQ]
  have hP_split := P₁₃_irreducible (liftPoly_isPoly φ P_X) hYfact.polyP
    hLP_nil hYfact.nilP hP.symm
  have hS_split := S₁₃_irreducible hYfact.polyQ (liftPoly_isPoly φ Q_X)
    hYfact.nilQ hLQ_nil hS.symm
  have hPY_cases : P_Y = 1 ∨ P_Y = P₁₃ := by
    rcases hP_split with h1 | h1
    · right; rw [← hP, h1, one_mul]
    · exact Or.inl h1
  have hQY_cases : Q_Y = 1 ∨ Q_Y = S₁₃ := by
    rcases hS_split with h1 | h1
    · exact Or.inl h1
    · right; rw [← hS, h1, mul_one]
  rcases hPY_cases with rfl | rfl <;> rcases hQY_cases with rfl | rfl
  · -- (P_Y, Q_Y) = (1, 1): Y = {[a], [b]}, trivial inner code
    left
    have hY_char : (FPS.char (Set.range φ) : FPS BinLet ℤ) = FPS.alpha BinLet := by
      have h1 := hYfact.eq
      rw [one_mul, mul_one] at h1
      ext w
      have hw := congrArg (fun F : FPS BinLet ℤ => F.coeff w) h1
      simp only [sub_coeff, one_coeff] at hw ⊢
      linarith
    have hrange_ab : Set.range φ = {[.a], [.b]} := by
      ext w
      have hw := congrArg (fun F : FPS BinLet ℤ => F.coeff w) hY_char
      classical
      rw [FPS.char_coeff, FPS.alpha_coeff] at hw
      constructor
      · intro hmem
        rw [ite_eq_left hmem] at hw
        rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
        · simp at hw
        · cases c <;> simp
        · simp at hw
      · intro hmem
        have hlen : w.length = 1 := by
          rcases hmem with rfl | rfl <;> rfl
        rw [ite_eq_left hlen] at hw
        by_contra hnot
        rw [ite_eq_right hnot] at hw
        omega
    have hex_t : ∀ c : BinLet, ∃ t : T, φ t = [c] := fun c => by
      have hmem : [c] ∈ Set.range φ := by rw [hrange_ab]; cases c <;> simp
      exact hmem
    choose f hf using hex_t
    have hf_bij : Function.Bijective f := by
      refine ⟨fun c₁ c₂ h => ?_, fun t => ?_⟩
      · have heq : ([c₁] : List BinLet) = [c₂] := by rw [← hf c₁, ← hf c₂, h]
        exact (List.singleton_inj).mp heq
      · have hmem : φ t ∈ ({[.a], [.b]} : Set (List BinLet)) := by
          rw [← hrange_ab]; exact Set.mem_range_self t
        have hc : ∃ c : BinLet, φ t = [c] := by
          rcases hmem with h | h
          · exact ⟨.a, h⟩
          · exact ⟨.b, h⟩
        rcases hc with ⟨c, hc⟩
        exact ⟨c, hφ (by rw [hf c, hc])⟩
    let e' : BinLet ≃ T := Equiv.ofBijective f hf_bij
    have he'_spec : ∀ t : T, φ t = [e'.symm t] := fun t => by
      have h1 : φ (e' (e'.symm t)) = [e'.symm t] := hf (e'.symm t)
      simpa using h1
    have hwl_eq : ∀ xs : List T, wordLift φ xs = xs.map e'.symm := fun xs => by
      induction xs with
      | nil => simp
      | cons t ts ih => simp [wordLift_cons, he'_spec t, ih]
    refine ⟨e', ?_⟩
    ext xs
    constructor
    · intro hxs
      have hmem : xs.map e'.symm ∈ C₁₃ := by
        rw [← hcomp, ← hwl_eq xs]
        exact ⟨xs, hxs, rfl⟩
      exact ⟨xs.map e'.symm, hmem, by simp [List.map_map]⟩
    · rintro ⟨w, hw, rfl⟩
      have hmem : wordLift φ (w.map e') ∈ wordLift φ '' X := by
        rw [hcomp, hwl_eq, List.map_map]
        simpa [Function.comp_def] using hw
      rcases hmem with ⟨xs, hxs, heq⟩
      have hinj := wordLift_injective hφ hYmax.isCode
      exact (hinj heq) ▸ hxs
  · -- (P_Y, Q_Y) = (1, S₁₃): coefficient of [b, a] is -1
    exfalso
    have hev := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .a]) hYfact.eq
    rw [one_mul, sub_coeff, one_coeff_cons, sub_zero, AS₁₃_coeff_ba] at hev
    have hnn := char_coeff_nonneg (Set.range φ) [.b, .a]
    omega
  · -- (P_Y, Q_Y) = (P₁₃, 1): coefficient of [b, b, b, a] is -1
    exfalso
    have hev := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .b, .b, .a]) hYfact.eq
    rw [mul_one, sub_coeff, one_coeff_cons, sub_zero, PA₁₃_coeff_bbba] at hev
    have hnn := char_coeff_nonneg (Set.range φ) [.b, .b, .b, .a]
    omega
  · -- (P_Y, Q_Y) = (P₁₃, S₁₃): Y = C₁₃
    right
    have hY_char : (FPS.char (Set.range φ) : FPS BinLet ℤ) = FPS.char C₁₃ := by
      have h1 := hYfact.eq
      rw [← C₁₃_isPosFactorization.eq] at h1
      ext w
      have hw := congrArg (fun F : FPS BinLet ℤ => F.coeff w) h1
      simp only [sub_coeff] at hw ⊢
      linarith
    ext w
    have hw := congrArg (fun F : FPS BinLet ℤ => F.coeff w) hY_char
    classical
    rw [FPS.char_coeff, FPS.char_coeff] at hw
    by_cases h1 : w ∈ Set.range φ <;> by_cases h2 : w ∈ C₁₃ <;> simp [h1, h2] at hw ⊢

private theorem C₁₃_pure_a_eq_a {k : ℕ} (hk : List.replicate k .a ∈ C₁₃) : k = 1 := by
  rw [C₁₃_eq_words] at hk
  have hall : ∀ u ∈ C₁₃_words, letterCount .b u = 0 → u = [.a] := by decide
  have hb0 : letterCount .b (List.replicate k .a) = 0 := by simp [letterCount, List.count_replicate]
  have heq := hall (List.replicate k .a) hk hb0
  have hlen := congrArg List.length heq
  simpa using hlen

private theorem C₁₃_bCount_le_six {u : List BinLet} (hu : u ∈ C₁₃) : letterCount .b u ≤ 6 := by
  rw [C₁₃_eq_words] at hu
  have hall : ∀ x ∈ C₁₃_words, letterCount .b x ≤ 6 := by decide
  exact hall u hu

private theorem C₁₃_bCount_six_eq {u : List BinLet} (hu : u ∈ C₁₃) (hb : letterCount .b u = 6) :
    u = [.b, .b, .b, .a, .b, .b, .a, .b, .a] := by
  rw [C₁₃_eq_words] at hu
  have hall : ∀ x ∈ C₁₃_words, letterCount .b x = 6 →
      x = [.b, .b, .b, .a, .b, .b, .a, .b, .a] := by decide
  exact hall u hu hb

private theorem C₁₃_bCount_one_eq {u : List BinLet} (hu : u ∈ C₁₃) (hb : letterCount .b u = 1) :
    u = [.a, .a, .b, .a] := by
  rw [C₁₃_eq_words] at hu
  have hall : ∀ x ∈ C₁₃_words, letterCount .b x = 1 → x = [.a, .a, .b, .a] := by decide
  exact hall u hu hb

private theorem C₁₃_bCount_two_take2_bb_eq {u : List BinLet} (hu : u ∈ C₁₃)
    (hb : letterCount .b u = 2) (ht : u.take 2 = [.b, .b]) : u = [.b, .b] := by
  rw [C₁₃_eq_words] at hu
  have hall : ∀ x ∈ C₁₃_words, letterCount .b x = 2 → x.take 2 = [.b, .b] → x = [.b, .b] := by
    decide
  exact hall u hu hb ht

private theorem C₁₃_bCount_ge_five_suffix_bbaba {u : List BinLet} (hu : u ∈ C₁₃)
    (hb : 5 ≤ letterCount .b u) (hsuf : [.b, .b, .a, .b, .a] <:+ u) :
    u = [.b, .b, .b, .a, .b, .b, .a, .b, .a] := by
  rw [C₁₃_eq_words] at hu
  have hcheck : u.reverse.take 5 = [.a, .b, .a, .b, .b] := by
    rcases hsuf with ⟨p, rfl⟩
    simp
  have hall : ∀ x ∈ C₁₃_words, 5 ≤ letterCount .b x →
      x.reverse.take 5 = [.a, .b, .a, .b, .b] →
      x = [.b, .b, .b, .a, .b, .b, .a, .b, .a] := by decide
  exact hall u hu hb hcheck

/-- Excluding a final right-shared substitution step (Section 3.3). -/
theorem C₁₃_not_substRight_step {C' D : Set (List BinLet)} {w : List BinLet}
    (hw : w ∈ C') (hC'max : IsMaximalCode C')
    (hDfin : D.Finite) (hDmax : IsMaximalCode D)
    {P' P_D S : FPS BinLet ℤ}
    (hC'fact : IsFactorization C' P' S) (hDfact : IsFactorization D P_D S)
    (heq : (C' \ {w}) ∪ (fun d => w ++ d) '' D = C₁₃) : False := by
  obtain ⟨_, _, _, hCfact⟩ := substRight_disjoint_and_factorizes (posOnly := false)
    hw hC'max hDmax ⟨hC'fact, fun hc => by cases hc⟩ ⟨hDfact, fun hc => by cases hc⟩
  rw [heq] at hCfact
  obtain ⟨_, hS_eq⟩ := C₁₃_unique_factorization hCfact.1
  subst hS_eq
  have hw_ne : w ≠ [] := hC'max.isCode.ne_nil hw
  have hD_sub : ∀ d ∈ D, w ++ d ∈ C₁₃ := fun d hd => by
    rw [← heq]
    exact Or.inr ⟨d, hd, rfl⟩
  obtain ⟨N, ⟨hN1, hND⟩, _⟩ := exists_unique_pure_power hDmax hDfin .a
  have hw_b : 1 ≤ letterCount .b w := by
    by_contra hlt
    have hw0 : letterCount .b w = 0 := by omega
    have hw_rep := eq_replicate_of_letterCount_other_zero .a hw0
    have hmem : List.replicate (w.length + N) .a ∈ C₁₃ := by
      rw [List.replicate_add, ← hw_rep]
      exact hD_sub _ hND
    have heq1 := C₁₃_pure_a_eq_a hmem
    have hw_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
    omega
  by_cases hPD_deg0 : letterDeg .b P_D = 0
  · -- bDeg P_D = 0: coeff of [b, a] in char D = 1 + P_D * (a + b - 1) * S₁₃ is -1
    have hD_ba : (FPS.char D : FPS BinLet ℤ).coeff [.b, .a] = -1 := by
      have hev := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .a]) hDfact.eq
      rw [sub_coeff, one_coeff_cons, sub_zero, mul_assoc, mul_coeff] at hev
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two] at hev
      have h0 : ([.b, .a] : List BinLet).take 0 = [] := rfl
      have h1 : ([.b, .a] : List BinLet).take 1 = [.b] := rfl
      have h2 : ([.b, .a] : List BinLet).take 2 = [.b, .a] := rfl
      have hPD_b : P_D.coeff [.b] = 0 :=
        coeff_eq_zero_of_letterDeg_lt .b hDfact.polyP (by simp [hPD_deg0])
      have hPD_ba : P_D.coeff [.b, .a] = 0 :=
        coeff_eq_zero_of_letterDeg_lt .b hDfact.polyP (by simp [hPD_deg0, letterCount])
      simp only [h0, h1, h2, List.drop_zero, hDfact.nilP, one_mul, hPD_b, hPD_ba,
        zero_mul, add_zero, AS₁₃_coeff_ba] at hev
      exact hev
    have hnn := char_coeff_nonneg D [.b, .a]
    omega
  · -- 1 ≤ bDeg P_D: top b-layer of D forces w = [b] or [b, b], contradicting w ++ a^N ∈ C₁₃
    have hPD_ne : P_D ≠ 0 := ne_zero_of_coeff_nil_one hDfact.nilP
    have hA_ne : (FPS.alpha BinLet - 1 : FPS BinLet ℤ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff []) h0
      simp at hc
    have hA_deg : letterDeg .b (FPS.alpha BinLet - 1) = 1 := by
      apply le_antisymm
      · refine letterDeg_le_of_forall_letterLayer_eq_zero .b
          (FPS.isPoly_alpha.sub FPS.isPoly_one) 1 fun k hk => ?_
        ext u
        by_cases huk : letterCount .b u = k
        · have hlen_gt : 1 < u.length := by
            have hle : u.count .b ≤ u.length := List.count_le_length
            change letterCount .b u ≤ u.length at hle
            omega
          have hlen_ne1 : u.length ≠ 1 := by omega
          have hne_nil : u ≠ [] := by intro hnil; subst hnil; simp at hlen_gt
          simp [huk, FPS.alpha_coeff, hlen_ne1, hne_nil]
        · simp [huk]
      · by_contra hlt
        have h0 := letterLayer_eq_zero_of_letterDeg_lt .b
          (FPS.isPoly_alpha.sub FPS.isPoly_one) (by omega : letterDeg .b _ < 1)
        have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b]) h0
        simp [FPS.alpha_coeff] at hc
    have hA_top : letterLayer .b 1 (FPS.alpha BinLet - 1) = FPS.single [.b] 1 := by
      ext u
      rw [letterLayer_coeff, sub_coeff, FPS.alpha_coeff, one_coeff]
      rcases u with _ | ⟨c, _ | ⟨d, t⟩⟩
      · simp
      · cases c with
        | a =>
          have hcnt : letterCount .b [.a] ≠ 1 := by decide
          simp [hcnt, FPS.single_coeff]
        | b => simp
      · simp [FPS.single_coeff]
    have hS_ne : S₁₃ ≠ 0 := ne_zero_of_coeff_nil_one S₁₃_nil
    have hPA_poly : (P_D * (FPS.alpha BinLet - 1)).IsPoly :=
      hDfact.polyP.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)
    have hPA_ne : P_D * (FPS.alpha BinLet - 1) ≠ 0 :=
      mul_ne_zero_of_isPoly hDfact.polyP (FPS.isPoly_alpha.sub FPS.isPoly_one) hPD_ne hA_ne
    obtain ⟨hdeg1, htop1⟩ := letterDeg_mul .b hDfact.polyP (FPS.isPoly_alpha.sub FPS.isPoly_one)
      hPD_ne hA_ne
    rw [hA_deg] at hdeg1 htop1
    obtain ⟨hdeg2, htop2⟩ := letterDeg_mul .b hPA_poly S₁₃_isPoly hPA_ne hS_ne
    rw [hdeg1, S₁₃_bDeg] at hdeg2 htop2
    rw [htop1, hA_top, S₁₃_bLayer_2] at htop2
    have hPD_top_ne : letterLayer .b (letterDeg .b P_D) P_D ≠ 0 :=
      letterLayer_letterDeg_ne_zero .b hDfact.polyP hPD_ne
    obtain ⟨p, hp⟩ : ∃ p, (letterLayer .b (letterDeg .b P_D) P_D).coeff p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hPD_top_ne (FPS.ext (funext hall))
    have hp_b : letterCount .b p = letterDeg .b P_D := by
      by_contra hne
      simp [hne] at hp
    have hD_top_coeff : (FPS.char D : FPS BinLet ℤ).coeff (p ++ [.b, .b, .a, .b, .a]) =
        (letterLayer .b (letterDeg .b P_D) P_D).coeff p := by
      have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff (p ++ [.b, .b, .a, .b, .a]))
        (congrArg (letterLayer .b (letterDeg .b P_D + 1 + 2)) hDfact.eq)
      have hD_b : letterCount .b (p ++ [.b, .b, .a, .b, .a]) = letterDeg .b P_D + 1 + 2 := by
        rw [letterCount_append, hp_b, show letterCount .b [.b, .b, .a, .b, .a] = 3 by decide]
      rw [letterLayer_sub, letterLayer_one_pos .b (by omega), sub_zero,
        letterLayer_coeff, ite_eq_left hD_b, htop2] at hc
      rw [hc, mul_assoc, FPS.single_mul_single, one_mul, List.singleton_append]
      rw [mul_coeff, Finset.sum_eq_single ⟨p.length, by simp⟩]
      · simp
      · intro i _ hi
        by_cases h1 : (letterLayer .b (letterDeg .b P_D) P_D).coeff
            ((p ++ [BinLet.b, .b, .a, .b, .a]).take i) = 0
        · rw [h1, zero_mul]
        · by_cases h2 : (FPS.single [BinLet.b, .b, .a, .b, .a] (1 : ℤ)).coeff
              ((p ++ [BinLet.b, .b, .a, .b, .a]).drop i) = 0
          · rw [h2, mul_zero]
          · exfalso
            have hdrop : (p ++ [BinLet.b, .b, .a, .b, .a]).drop i = [.b, .b, .a, .b, .a] := by
              rw [FPS.single_coeff] at h2
              split_ifs at h2 with heq
              · exact heq
              · exact absurd rfl h2
            have hlen_drop := congrArg List.length hdrop
            simp only [List.length_drop, List.length_append, List.length_cons,
              List.length_nil] at hlen_drop
            have hi_lt : i.val ≤ (p ++ [BinLet.b, .b, .a, .b, .a]).length :=
              Nat.lt_succ_iff.mp i.isLt
            simp only [List.length_append, List.length_cons, List.length_nil] at hi_lt
            apply hi
            ext
            dsimp
            omega
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hp_mem_D : p ++ [.b, .b, .a, .b, .a] ∈ D := by
      by_contra hnot
      rw [FPS.char_coeff_not_mem hnot] at hD_top_coeff
      exact hp hD_top_coeff.symm
    have hw_mem_C : w ++ p ++ [.b, .b, .a, .b, .a] ∈ C₁₃ := by
      simpa [List.append_assoc] using hD_sub _ hp_mem_D
    have hb_ge5 : 5 ≤ letterCount .b (w ++ p ++ [.b, .b, .a, .b, .a]) := by
      have hp1 : 1 ≤ letterCount .b p := by omega
      simp only [letterCount_append]
      have h5 : letterCount .b [.b, .b, .a, .b, .a] = 3 := by decide
      omega
    have heq_word := C₁₃_bCount_ge_five_suffix_bbaba hw_mem_C hb_ge5 ⟨w ++ p, rfl⟩
    have hwp : w ++ p = [.b, .b, .b, .a] := by
      have htake := congrArg (List.take (w ++ p).length) heq_word
      have hlen_wp : (w ++ p).length = 4 := by
        have hlen := congrArg List.length heq_word
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      rw [List.take_left, hlen_wp] at htake
      exact htake
    have hwb_le2 : letterCount .b w ≤ 2 := by
      have htot := congrArg (letterCount .b) hwp
      have hp1 : 1 ≤ letterCount .b p := by omega
      have h4 : letterCount .b [.b, .b, .b, .a] = 3 := by decide
      rw [letterCount_append, h4] at htot
      omega
    have hw_cases : w = [.b] ∨ w = [.b, .b] := by
      have htake := congrArg (List.take w.length) hwp
      rw [List.take_left] at htake
      have hwlen_le : w.length ≤ 4 := by
        have hlen := congrArg List.length hwp
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      rcases hwlen : w.length with _ | _ | _ | _ | _ | n
      · exact absurd (List.eq_nil_of_length_eq_zero hwlen) hw_ne
      · left; rw [hwlen] at htake; exact htake
      · right; rw [hwlen] at htake; exact htake
      · rw [hwlen] at htake; rw [htake] at hwb_le2; simp [letterCount] at hwb_le2
      · rw [hwlen] at htake; rw [htake] at hwb_le2; simp [letterCount] at hwb_le2
      · omega
    have hwN_mem : w ++ List.replicate N .a ∈ C₁₃ := hD_sub _ hND
    rcases hw_cases with rfl | rfl
    · have hwN_b1 : letterCount .b ([.b] ++ List.replicate N .a) = 1 := by
        simp [letterCount, List.count_replicate]
      have heq_aaba := C₁₃_bCount_one_eq hwN_mem hwN_b1
      have hhead := congrArg List.head? heq_aaba
      simp at hhead
    · have hwN_b2 : letterCount .b ([.b, .b] ++ List.replicate N .a) = 2 := by
        simp [letterCount, List.count_replicate]
      have hwN_take2 : ([BinLet.b, .b] ++ List.replicate N BinLet.a).take 2 = [.b, .b] := by simp
      have heq_bb := C₁₃_bCount_two_take2_bb_eq hwN_mem hwN_b2 hwN_take2
      have hlen := congrArg List.length heq_bb
      simp at hlen
      omega

/-- Excluding a final left-shared substitution step (Section 3.3). -/
theorem C₁₃_not_substLeft_step {C' D : Set (List BinLet)} {w : List BinLet}
    (hw : w ∈ C') (hC'max : IsMaximalCode C')
    (hDfin : D.Finite) (hDmax : IsMaximalCode D)
    {P S' S_D : FPS BinLet ℤ}
    (hC'fact : IsFactorization C' P S') (hDfact : IsFactorization D P S_D)
    (heq : (C' \ {w}) ∪ (fun d => d ++ w) '' D = C₁₃) : False := by
  obtain ⟨_, _, _, hCfact⟩ := substLeft_disjoint_and_factorizes (posOnly := false)
    hw hC'max hDmax ⟨hC'fact, fun hc => by cases hc⟩ ⟨hDfact, fun hc => by cases hc⟩
  rw [heq] at hCfact
  obtain ⟨hP_eq, hS_eq⟩ := C₁₃_unique_factorization hCfact.1
  subst hP_eq
  have hw_ne : w ≠ [] := hC'max.isCode.ne_nil hw
  have hD_sub : ∀ d ∈ D, d ++ w ∈ C₁₃ := fun d hd => by
    rw [← heq]
    exact Or.inr ⟨d, hd, rfl⟩
  obtain ⟨N, ⟨hN1, hND⟩, _⟩ := exists_unique_pure_power hDmax hDfin .a
  have hw_b : 1 ≤ letterCount .b w := by
    by_contra hlt
    have hw0 : letterCount .b w = 0 := by omega
    have hw_rep := eq_replicate_of_letterCount_other_zero .a hw0
    have hmem : List.replicate (N + w.length) .a ∈ C₁₃ := by
      rw [List.replicate_add, ← hw_rep]
      exact hD_sub _ hND
    have heq1 := C₁₃_pure_a_eq_a hmem
    have hw_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
    omega
  have hSD_ne : S_D ≠ 0 := ne_zero_of_coeff_nil_one hDfact.nilQ
  have hPA_ne : P₁₃ * (FPS.alpha BinLet - 1) ≠ 0 := by
    intro h0
    have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff []) h0
    rw [PA₁₃_coeff_nil] at hc
    simp at hc
  have hPA_poly : (P₁₃ * (FPS.alpha BinLet - 1)).IsPoly :=
    P₁₃_isPoly.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)
  have hPA_deg : letterDeg .b (P₁₃ * (FPS.alpha BinLet - 1)) = 4 := by
    rw [PA₁₃_eq]
    apply le_antisymm
    · refine letterDeg_le_of_forall_letterLayer_eq_zero .b (sparseToFPS_isPoly PA₁₃_bin) 4
        fun k hk => ?_
      ext u
      by_cases huk : letterCount .b u = k
      · rw [letterLayer_coeff, ite_eq_left huk, zero_coeff, sparseToFPS_coeff]
        have hall : PA₁₃_bin.all (fun p => letterCount .b p.1 <= 4) = true := by decide
        refine evalSparse_eq_zero_of_all_ne PA₁₃_bin u fun p hp heqp => ?_
        have hb := List.all_eq_true.mp hall p hp
        simp only [decide_eq_true_eq] at hb
        subst heqp
        omega
      · simp [huk]
    · by_contra hlt
      have h0 := letterLayer_eq_zero_of_letterDeg_lt .b (sparseToFPS_isPoly PA₁₃_bin)
        (by omega : letterDeg .b _ < 4)
      have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .b, .b, .a, .b]) h0
      rw [zero_coeff, letterLayer_coeff,
        ite_eq_left (by decide : letterCount .b [.b, .b, .b, .a, .b] = 4),
        sparseToFPS_coeff] at hc
      have hev : evalSparse PA₁₃_bin [.b, .b, .b, .a, .b] = 1 := by decide
      omega
  have hPA_top : letterLayer .b 4 (P₁₃ * (FPS.alpha BinLet - 1)) =
      FPS.single [.b, .b, .b, .a, .b] 1 := by
    rw [PA₁₃_eq]
    ext u
    rw [letterLayer_coeff, sparseToFPS_coeff]
    by_cases hub : letterCount .b u = 4
    · rw [ite_eq_left hub]
      by_cases hu : u = [.b, .b, .b, .a, .b]
      · subst hu; simp [evalSparse, PA₁₃_bin]
      · have hne : ([.b, .b, .b, .a, .b] : List BinLet) ≠ u := Ne.symm hu
        simp only [FPS.single_coeff, hu, ↓reduceIte]
        have hall : PA₁₃_bin.all (fun p => !(letterCount .b p.1 == 4) ||
            p.1 == [.b, .b, .b, .a, .b]) = true := by decide
        refine evalSparse_eq_zero_of_all_ne PA₁₃_bin u fun p hp heqp => ?_
        have hb := List.all_eq_true.mp hall p hp
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at hb
        subst heqp
        rcases hb with hne4 | heq5
        · exact hne4 hub
        · exact hne heq5.symm
    · have hu : u ≠ [.b, .b, .b, .a, .b] := fun h => hub (by subst h; decide)
      rw [ite_eq_right hub]
      simp [FPS.single_coeff, hu]
  obtain ⟨hdeg_D, htop_D⟩ := letterDeg_mul .b hPA_poly hDfact.polyQ hPA_ne hSD_ne
  rw [hPA_deg] at hdeg_D htop_D
  rw [hPA_top] at htop_D
  have hSD_top_ne : letterLayer .b (letterDeg .b S_D) S_D ≠ 0 :=
    letterLayer_letterDeg_ne_zero .b hDfact.polyQ hSD_ne
  obtain ⟨s, hs⟩ : ∃ s, (letterLayer .b (letterDeg .b S_D) S_D).coeff s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hSD_top_ne (FPS.ext (funext hall))
  have hs_b : letterCount .b s = letterDeg .b S_D := by
    by_contra hne
    simp [hne] at hs
  have hD_top_coeff : (FPS.char D : FPS BinLet ℤ).coeff ([.b, .b, .b, .a, .b] ++ s) =
      (letterLayer .b (letterDeg .b S_D) S_D).coeff s := by
    have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff ([.b, .b, .b, .a, .b] ++ s))
      (congrArg (letterLayer .b (4 + letterDeg .b S_D)) hDfact.eq)
    have hD_b : letterCount .b ([.b, .b, .b, .a, .b] ++ s) = 4 + letterDeg .b S_D := by
      rw [letterCount_append, hs_b, show letterCount .b [.b, .b, .b, .a, .b] = 4 by decide]
    rw [letterLayer_sub, letterLayer_one_pos .b (by omega), sub_zero,
      letterLayer_coeff, ite_eq_left hD_b, htop_D] at hc
    rw [hc, FPS.single_mul_coeff, ite_eq_left (List.prefix_append _ _), List.drop_left, one_mul]
  have hs_mem_D : [.b, .b, .b, .a, .b] ++ s ∈ D := by
    by_contra hnot
    rw [FPS.char_coeff_not_mem hnot] at hD_top_coeff
    exact hs hD_top_coeff.symm
  have hs_mem_C : [.b, .b, .b, .a, .b] ++ s ++ w ∈ C₁₃ := by
    simpa [List.append_assoc] using hD_sub _ hs_mem_D
  have hC_b_le : letterCount .b ([.b, .b, .b, .a, .b] ++ s ++ w) ≤ 6 :=
    C₁₃_bCount_le_six hs_mem_C
  have h4 : letterCount .b [.b, .b, .b, .a, .b] = 4 := by decide
  have hdeg_le : letterDeg .b S_D ≤ 1 := by
    simp only [letterCount_append, h4, hs_b] at hC_b_le
    omega
  by_cases hSD_deg0 : letterDeg .b S_D = 0
  · -- bDeg S_D = 0: coeff of [b, b, b, a] in char D is -1
    have hD_bbba : (FPS.char D : FPS BinLet ℤ).coeff [.b, .b, .b, .a] = -1 := by
      have hev := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .b, .b, .a]) hDfact.eq
      rw [sub_coeff, one_coeff_cons, sub_zero, mul_coeff_bbba] at hev
      have hSD_0 : S_D.coeff [.b, .b, .b, .a] = 0 :=
        coeff_eq_zero_of_letterDeg_lt .b hDfact.polyQ (by simp [hSD_deg0, letterCount])
      have hSD_1 : S_D.coeff [.b, .b, .a] = 0 :=
        coeff_eq_zero_of_letterDeg_lt .b hDfact.polyQ (by simp [hSD_deg0, letterCount])
      have hSD_2 : S_D.coeff [.b, .a] = 0 :=
        coeff_eq_zero_of_letterDeg_lt .b hDfact.polyQ (by simp [hSD_deg0, letterCount])
      rw [hSD_0, hSD_1, hSD_2, PA₁₃_coeff_bbb, hDfact.nilQ, PA₁₃_coeff_bbba] at hev
      linarith
    have hnn := char_coeff_nonneg D [.b, .b, .b, .a]
    omega
  · -- bDeg S_D = 1 and bCount w = 1
    have hSD_deg1 : letterDeg .b S_D = 1 := by omega
    have hw_b1 : letterCount .b w = 1 := by
      simp only [letterCount_append, h4, hs_b, hSD_deg1] at hC_b_le
      omega
    have hb_six : letterCount .b ([.b, .b, .b, .a, .b] ++ s ++ w) = 6 := by
      rw [letterCount_append, letterCount_append, h4, hs_b, hSD_deg1, hw_b1]
    have hC_six := C₁₃_bCount_six_eq hs_mem_C hb_six
    have hsw : s ++ w = [.b, .a, .b, .a] := by
      have hdrop := congrArg (List.drop 5) hC_six
      have hlen5 : ([.b, .b, .b, .a, .b] : List BinLet).length = 5 := rfl
      rw [List.append_assoc, ← hlen5, List.drop_left] at hdrop
      exact hdrop
    have hw_cases : (w = [.a, .b, .a] ∧ s = [.b]) ∨ (w = [.b, .a] ∧ s = [.b, .a]) := by
      have hw_drop : w = ([.b, .a, .b, .a] : List BinLet).drop s.length := by
        have h := congrArg (List.drop s.length) hsw
        simpa using h
      have hs_take : s = ([.b, .a, .b, .a] : List BinLet).take s.length := by
        have h := congrArg (List.take s.length) hsw
        simpa using h
      have hslen_le : s.length ≤ 4 := by
        have hlen := congrArg List.length hsw
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      rcases hslen : s.length with _ | _ | _ | _ | _ | n
      · rw [hslen] at hs_take; simp at hs_take; rw [hs_take] at hs_b; simp [hSD_deg1] at hs_b
      · left
        rw [hslen] at hw_drop hs_take
        exact ⟨by simpa using hw_drop, by simpa using hs_take⟩
      · right
        rw [hslen] at hw_drop hs_take
        exact ⟨by simpa using hw_drop, by simpa using hs_take⟩
      · rw [hslen] at hs_take; simp at hs_take; rw [hs_take] at hs_b
        simp [letterCount, hSD_deg1] at hs_b
      · rw [hslen] at hs_take; simp at hs_take; rw [hs_take] at hs_b
        simp [letterCount, hSD_deg1] at hs_b
      · omega
    rcases hw_cases with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · -- w = [a, b, a], s = [b]: coeff of [b] in char D is -1
      have hSD_b : S_D.coeff [.b] = 1 := by
        have hchar1 : (FPS.char D : FPS BinLet ℤ).coeff [.b, .b, .b, .a, .b, .b] = 1 :=
          FPS.char_coeff_mem hs_mem_D
        have hc : (FPS.char D : FPS BinLet ℤ).coeff ([.b, .b, .b, .a, .b] ++ [.b]) =
            (letterLayer .b (letterDeg .b S_D) S_D).coeff [.b] := hD_top_coeff
        rw [show ([.b, .b, .b, .a, .b] : List BinLet) ++ [.b] =
          ([BinLet.b, .b, .b, .a, .b, .b] : List BinLet) by rfl, hchar1, hSD_deg1,
          letterLayer_coeff, ite_eq_left (by decide : letterCount .b [.b] = 1)] at hc
        exact hc.symm
      have hD_b : (FPS.char D : FPS BinLet ℤ).coeff [.b] = -1 := by
        have hev := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b]) hDfact.eq
        rw [sub_coeff, one_coeff_cons, sub_zero, mul_coeff_b] at hev
        rw [PA₁₃_coeff_nil, hSD_b, PA₁₃_coeff_b, hDfact.nilQ] at hev
        linarith
      have hnn := char_coeff_nonneg D [.b]
      omega
    · -- w = [b, a]: coeff of [b, b, b, a] in char C' = 1 + P₁₃ * (a + b - 1) * S' is -1
      have hS'_ba : S'.coeff [.b, .a] = 0 := by
        have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .a]) hS_eq
        rw [add_coeff, mul_coeff_ba] at hc
        have hs1 : (FPS.single [BinLet.b, .a] (1 : ℤ)).coeff [.b, .a] = 1 := by simp
        have hs2 : (FPS.single [BinLet.b, .a] (1 : ℤ)).coeff [.a] = 0 := by
          simp [FPS.single_coeff]
        have hs3 : (FPS.single [BinLet.b, .a] (1 : ℤ)).coeff [] = 0 := by
          simp [FPS.single_coeff]
        have hS13_ba : S₁₃.coeff [.b, .a] = 1 := by
          rw [← sparseToFPS_S₁₃_bin, sparseToFPS_coeff]; decide
        rw [hs1, hs2, hs3, hDfact.nilQ, hS13_ba] at hc
        linarith
      have hS'_bbba : S'.coeff [.b, .b, .b, .a] = 0 := by
        have hc := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .b, .b, .a]) hS_eq
        rw [add_coeff, mul_coeff_bbba] at hc
        have hs1 : (FPS.single [BinLet.b, .a] (1 : ℤ)).coeff [.b, .b, .b, .a] = 0 := by
          simp [FPS.single_coeff]
        have hs2 : (FPS.single [BinLet.b, .a] (1 : ℤ)).coeff [.b, .b, .a] = 0 := by
          simp [FPS.single_coeff]
        have hs3 : (FPS.single [BinLet.b, .a] (1 : ℤ)).coeff [.b, .a] = 1 := by simp
        have hs4 : (FPS.single [BinLet.b, .a] (1 : ℤ)).coeff [.a] = 0 := by
          simp [FPS.single_coeff]
        have hs5 : (FPS.single [BinLet.b, .a] (1 : ℤ)).coeff [] = 0 := by
          simp [FPS.single_coeff]
        have hSD_bb : S_D.coeff [.b, .b] = 0 :=
          coeff_eq_zero_of_letterDeg_lt .b hDfact.polyQ (by simp [hSD_deg1, letterCount])
        have hS13_bbba : S₁₃.coeff [.b, .b, .b, .a] = 0 := by
          rw [← sparseToFPS_S₁₃_bin, sparseToFPS_coeff]; decide
        rw [hs1, hs2, hs3, hs4, hs5, hSD_bb, hS13_bbba] at hc
        linarith
      have hC'_bbba : (FPS.char C' : FPS BinLet ℤ).coeff [.b, .b, .b, .a] = -1 := by
        have hev := congrArg (fun F : FPS BinLet ℤ => F.coeff [.b, .b, .b, .a]) hC'fact.eq
        rw [sub_coeff, one_coeff_cons, sub_zero, mul_coeff_bbba] at hev
        rw [hS'_bbba, PA₁₃_coeff_b, hS'_ba, PA₁₃_coeff_bbb, hC'fact.nilQ, PA₁₃_coeff_bbba] at hev
        linarith
      have hnn := char_coeff_nonneg C' [.b, .b, .b, .a]
      omega

end StepExclusions

section MainObstruction

private theorem isPrefixCode_map_equiv_symm {A : Type*} (e : BinLet ≃ A) {C : Set (List A)}
    (hC : IsPrefixCode C) : IsPrefixCode (List.map e.symm '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; simpa using hC.1 x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨s, hs⟩
    have hpref : x <+: y := by
      refine ⟨s.map e, ?_⟩
      have h1 := congrArg (List.map e) hs
      simpa [List.map_map] using h1
    rw [hC.2 x hx y hy hpref]

private theorem isSuffixCode_map_equiv_symm {A : Type*} (e : BinLet ≃ A) {C : Set (List A)}
    (hC : IsSuffixCode C) : IsSuffixCode (List.map e.symm '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; simpa using hC.1 x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨p, hp⟩
    have hsuf : x <:+ y := by
      refine ⟨p.map e, ?_⟩
      have h1 := congrArg (List.map e) hp
      simpa [List.map_map] using h1
    rw [hC.2 x hx y hy hsuf]

private theorem map_image_symm_eq {A B : Type*} (e : A ≃ B) {C₁ : Set (List B)} {C₂ : Set (List A)}
    (h : C₁ = List.map e '' C₂) : List.map e.symm '' C₁ = C₂ := by
  rw [h]
  ext w
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    simpa [List.map_map] using hu
  · intro hw
    exact ⟨w.map e, ⟨w, hw, rfl⟩, by simp [List.map_map]⟩

private theorem liftPoly_equiv_isFactorization {A : Type*} [Fintype A] (e : BinLet ≃ A)
    {C : Set (List A)} {P Q : FPS A ℤ} (h : IsFactorization C P Q) :
    IsFactorization (List.map e.symm '' C)
      (liftPoly (fun a => [e.symm a]) P) (liftPoly (fun a => [e.symm a]) Q) := by
  let ι : A → List BinLet := fun a => [e.symm a]
  have hι : Function.Injective ι := fun a₁ a₂ h => e.symm.injective (List.singleton_inj.mp h)
  have hι_ne : ∀ a : A, ι a ≠ [] := fun a => List.cons_ne_nil _ _
  have hwl : ∀ w : List A, wordLift ι w = w.map e.symm := fun w => by
    induction w with
    | nil => simp
    | cons a as ih => simp [wordLift_cons, ι, ih]
  have halpha : liftPoly ι (FPS.alpha A : FPS A ℤ) = FPS.alpha BinLet := by
    rw [liftPoly_alpha hι]
    ext w
    classical
    rw [FPS.char_coeff, FPS.alpha_coeff]
    have hmem : w ∈ Set.range ι ↔ w.length = 1 := by
      constructor
      · rintro ⟨a, rfl⟩; rfl
      · intro hlen
        rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
        · simp at hlen
        · exact ⟨e x, by simp [ι]⟩
        · simp at hlen
    by_cases h1 : w ∈ Set.range ι
    · rw [ite_eq_left h1, ite_eq_left (hmem.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun hl => h1 (hmem.mpr hl))]
  refine ⟨liftPoly_isPoly ι P, liftPoly_isPoly ι Q,
    by rw [liftPoly_nil hι_ne h.polyP, h.nilP],
    by rw [liftPoly_nil hι_ne h.polyQ, h.nilQ], ?_⟩
  have h1 := congrArg (liftPoly ι) h.eq
  have hwl_inj : Function.Injective (wordLift ι) := fun u v huv => by
    rw [hwl, hwl] at huv
    exact List.map_injective_iff.mpr e.symm.injective huv
  have hCfin : C.Finite := by
    have h0 : ([] : List A) ∉ C := by
      intro hmem
      have h0 := congrArg (fun F : FPS A ℤ => F.coeff []) h.eq
      simp [FPS.char_coeff_mem hmem, h.nilP, h.nilQ] at h0
    exact (char_maximalCode_of_factorization h0 h.polyP h.polyQ h.eq).1
  rw [liftPoly_sub ι (FPS.isPoly_char_of_finite hCfin) FPS.isPoly_one,
    liftPoly_char ι hCfin hwl_inj, liftPoly_one,
    liftPoly_mul ι (h.polyP.mul (FPS.isPoly_alpha.sub FPS.isPoly_one)) h.polyQ,
    liftPoly_mul ι h.polyP (FPS.isPoly_alpha.sub FPS.isPoly_one),
    liftPoly_sub ι FPS.isPoly_alpha FPS.isPoly_one, halpha, liftPoly_one] at h1
  have himg : wordLift ι '' C = List.map e.symm '' C := by
    ext w; simp [hwl]
  rwa [himg] at h1

private theorem C₁₃_not_generatedSigned_type0 :
    ∀ {A : Type} (e : BinLet ≃ A) {D : Set (List A)},
      GeneratedSigned D → D ≠ List.map e '' C₁₃ := by
  intro A e D hD
  induction hD with
  | basePrefix _ _ hpref =>
    intro hEq
    have hCpref : IsPrefixCode C₁₃ := by
      rw [← map_image_symm_eq e hEq]
      exact isPrefixCode_map_equiv_symm e hpref
    exact C₁₃_not_prefix hCpref
  | baseSuffix _ _ hsuf =>
    intro hEq
    have hCsuf : IsSuffixCode C₁₃ := by
      rw [← map_image_symm_eq e hEq]
      exact isSuffixCode_map_equiv_symm e hsuf
    exact C₁₃_not_suffix hCsuf
  | @comp A T φ hφ X hX hY ihX ihY =>
    intro hEq
    have : Finite T := hX.finite_alphabet
    have : Fintype T := Fintype.ofFinite T
    have : Finite A := hY.finite_alphabet
    have : Fintype A := Fintype.ofFinite A
    let φ' : T → List BinLet := fun t => (φ t).map e.symm
    have hφ' : Function.Injective φ' := fun t₁ t₂ h =>
      hφ (List.map_injective_iff.mpr e.symm.injective h)
    have hrange' : Set.range φ' = List.map e.symm '' Set.range φ := by
      ext u
      simp only [Set.mem_range, Set.mem_image, φ']
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨φ t, ⟨t, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
    have hY' : GeneratedSigned (Set.range φ') := by
      rw [hrange']
      exact (Generated.map_equiv e.symm).mpr hY
    have hcomp' : wordLift φ' '' X = C₁₃ := by
      have himg : wordLift φ' '' X = List.map e.symm '' (wordLift φ '' X) := by
        ext u
        simp only [Set.mem_image]
        constructor
        · rintro ⟨xs, hxs, rfl⟩
          refine ⟨wordLift φ xs, ⟨xs, hxs, rfl⟩, ?_⟩
          simp [wordLift, List.map_flatten, List.map_map, Function.comp_def, φ']
        · rintro ⟨w, ⟨xs, hxs, rfl⟩, rfl⟩
          refine ⟨xs, hxs, ?_⟩
          simp [wordLift, List.map_flatten, List.map_map, Function.comp_def, φ']
      rw [himg]
      exact map_image_symm_eq e hEq
    obtain ⟨P_X, Q_X, hXfact⟩ := hX.factorizes
    obtain ⟨P_Y, Q_Y, hYfact⟩ := hY'.factorizes
    rcases C₁₃_not_comp_step φ' hφ' hX.finite hX.isMaximalCode hY'.isMaximalCode
        hXfact.1 hYfact.1 hcomp' with ⟨e', hXeq⟩ | hYeq
    · exact ihX e' hXeq
    · have hYeq' : Set.range φ = List.map e '' C₁₃ := by
        rw [← hYeq, hrange']
        ext w
        simp [Set.mem_image, List.map_map]
      exact ihY e hYeq'
  | @substRight A C' D w hw hC' hD hfact _ _ =>
    intro hEq
    have : Finite A := hC'.finite_alphabet
    have : Fintype A := Fintype.ofFinite A
    rcases hfact with ⟨P', P_D, S, hC'fact, hDfact⟩
    have hC's : GeneratedSigned (List.map e.symm '' C') := (Generated.map_equiv e.symm).mpr hC'
    have hDs : GeneratedSigned (List.map e.symm '' D) := (Generated.map_equiv e.symm).mpr hD
    have heq_img : (List.map e.symm '' C' \ {w.map e.symm}) ∪
        (fun d => w.map e.symm ++ d) '' (List.map e.symm '' D) = C₁₃ := by
      have himg : List.map e.symm '' ((C' \ {w}) ∪ (fun d => w ++ d) '' D) =
          (List.map e.symm '' C' \ {w.map e.symm}) ∪
            (fun d => w.map e.symm ++ d) '' (List.map e.symm '' D) := by
        ext u
        simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, (⟨hx, hne⟩ | ⟨d, hd, rfl⟩), rfl⟩
          · exact Or.inl ⟨⟨x, hx, rfl⟩, fun h => hne (List.map_injective_iff.mpr e.symm.injective h)⟩
          · exact Or.inr ⟨d.map e.symm, ⟨d, hd, rfl⟩, by simp⟩
        · rintro (⟨⟨x, hx, rfl⟩, hne⟩ | ⟨d, ⟨y, hy, rfl⟩, rfl⟩)
          · exact ⟨x, Or.inl ⟨hx, fun h => hne (by rw [h])⟩, rfl⟩
          · exact ⟨w ++ y, Or.inr ⟨y, hy, rfl⟩, by simp⟩
      rw [← himg]
      exact map_image_symm_eq e hEq
    exact C₁₃_not_substRight_step (Set.mem_image_of_mem _ hw) hC's.isMaximalCode hDs.finite
      hDs.isMaximalCode (liftPoly_equiv_isFactorization e hC'fact.1)
      (liftPoly_equiv_isFactorization e hDfact.1) heq_img
  | @substLeft A C' D w hw hC' hD hfact _ _ =>
    intro hEq
    have : Finite A := hC'.finite_alphabet
    have : Fintype A := Fintype.ofFinite A
    rcases hfact with ⟨P, S', S_D, hC'fact, hDfact⟩
    have hC's : GeneratedSigned (List.map e.symm '' C') := (Generated.map_equiv e.symm).mpr hC'
    have hDs : GeneratedSigned (List.map e.symm '' D) := (Generated.map_equiv e.symm).mpr hD
    have heq_img : (List.map e.symm '' C' \ {w.map e.symm}) ∪
        (fun d => d ++ w.map e.symm) '' (List.map e.symm '' D) = C₁₃ := by
      have himg : List.map e.symm '' ((C' \ {w}) ∪ (fun d => d ++ w) '' D) =
          (List.map e.symm '' C' \ {w.map e.symm}) ∪
            (fun d => d ++ w.map e.symm) '' (List.map e.symm '' D) := by
        ext u
        simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, (⟨hx, hne⟩ | ⟨d, hd, rfl⟩), rfl⟩
          · exact Or.inl ⟨⟨x, hx, rfl⟩, fun h => hne (List.map_injective_iff.mpr e.symm.injective h)⟩
          · exact Or.inr ⟨d.map e.symm, ⟨d, hd, rfl⟩, by simp⟩
        · rintro (⟨⟨x, hx, rfl⟩, hne⟩ | ⟨d, ⟨y, hy, rfl⟩, rfl⟩)
          · exact ⟨x, Or.inl ⟨hx, fun h => hne (by rw [h])⟩, rfl⟩
          · exact ⟨y ++ w, Or.inr ⟨y, hy, rfl⟩, by simp⟩
      rw [← himg]
      exact map_image_symm_eq e hEq
    exact C₁₃_not_substLeft_step (Set.mem_image_of_mem _ hw) hC's.isMaximalCode hDs.finite
      hDs.isMaximalCode (liftPoly_equiv_isFactorization e hC'fact.1)
      (liftPoly_equiv_isFactorization e hDfact.1) heq_img

/-- `C₁₃` does not lie in `GeneratedSigned` (Section 3.3). -/
theorem C₁₃_not_generatedSigned : ¬ GeneratedSigned C₁₃ := by
  intro hC
  have hne := C₁₃_not_generatedSigned_type0 (Equiv.refl BinLet) hC
  apply hne
  ext w
  simp

/-- Alphabet-equivariant form of `C₁₃_not_generatedSigned` across arbitrary universes. -/
theorem C₁₃_not_generatedSigned_equiv {A : Type*} (e : BinLet ≃ A) {C : Set (List A)}
    (hC : GeneratedSigned C) : C ≠ List.map e '' C₁₃ := by
  intro hEq
  rw [hEq] at hC
  exact C₁₃_not_generatedSigned ((Generated.map_equiv e).mp hC)

/-- `C₁₃` does not lie in `GeneratedPos`. -/
theorem C₁₃_not_generatedPos : ¬ GeneratedPos C₁₃ :=
  fun h => C₁₃_not_generatedSigned (Generated.pos_to_signed h)

end MainObstruction

end DeFeliceLetterCode
