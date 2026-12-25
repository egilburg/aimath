module

public import CommutativeEquivalenceCounterexample.Irreducibility
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Amplification Family and Corollary 3 (Unbounded Negative Coefficients)

This module formalizes Section 7, Corollary 3 of *A counterexample to the
commutative equivalence conjecture* (r2):
- Recursive identity `codeCr (r + 1) = (codeC \ setT) ∪ wordMulFinset setT (codeCr r)`.
- Canonical block decomposition `IsBlock r B` proving:
  - `codeCr_isCode`: `codeCr r` is uniquely decipherable for every `r : ℕ`.
  - `codeCr_kraftSum`: `kraftSum (codeCr r) = 1`, hence `IsMaximalCode (codeCr r : Set Word)`.
  - `one_sub_commPoly_codeCr`: telescoping identity
    `1 - commPoly (codeCr r) = (∑ i ∈ Finset.range (r + 1), commPoly setT ^ i) * (1 - commPoly codeC)`.
- Exact negative coefficients of `Qr`:
  - `Qr.coeff (abDeg (5 + 6 * i) (4 + 9 * i)) = -(12 ^ i)` for all `0 ≤ i ≤ r`.
  - `Qr.coeff m < 0 ↔ ∃ i ≤ r, m = abDeg (5 + 6 * i) (4 + 9 * i)`.
- **Corollary 3 (`corollary_3_unbounded_negatives`)**: both the number of negative
  coefficients and their absolute values are unbounded over finite maximal binary codes.
-/

namespace CommutativeEquivalenceCounterexample

/-! ## Word-finset product and power identities -/

lemma mem_wordMulFinset {S T : Finset Word} {w : Word} :
    w ∈ wordMulFinset S T ↔ ∃ u ∈ S, ∃ v ∈ T, u ++ v = w := by
  unfold wordMulFinset
  simp only [Finset.mem_biUnion, Finset.mem_image]

lemma wordMulFinset_singleton_nil_left (S : Finset Word) :
    wordMulFinset {[]} S = S := by
  ext w
  simp [mem_wordMulFinset]

lemma wordMulFinset_assoc (R S T : Finset Word) :
    wordMulFinset (wordMulFinset R S) T = wordMulFinset R (wordMulFinset S T) := by
  ext w
  simp only [mem_wordMulFinset]
  constructor
  · rintro ⟨uv, ⟨u, hu, v, hv, rfl⟩, x, hx, rfl⟩
    exact ⟨u, hu, v ++ x, ⟨v, hv, x, hx, rfl⟩, (List.append_assoc u v x).symm⟩
  · rintro ⟨u, hu, vx, ⟨v, hv, x, hx, rfl⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, x, hx, List.append_assoc u v x⟩

lemma wordPowFinset_succ_left (S : Finset Word) (n : ℕ) :
    wordPowFinset S (n + 1) = wordMulFinset S (wordPowFinset S n) := by
  induction n with
  | zero =>
    simp only [wordPowFinset, wordMulFinset_singleton_nil_left]
    ext w
    simp [mem_wordMulFinset]
  | succ n ih =>
    calc wordPowFinset S (n + 2)
        = wordMulFinset (wordPowFinset S (n + 1)) S := rfl
      _ = wordMulFinset (wordMulFinset S (wordPowFinset S n)) S := by rw [ih]
      _ = wordMulFinset S (wordMulFinset (wordPowFinset S n) S) := wordMulFinset_assoc _ _ _
      _ = wordMulFinset S (wordPowFinset S (n + 1)) := rfl

lemma wordMulFinset_union_right (S T₁ T₂ : Finset Word) :
    wordMulFinset S (T₁ ∪ T₂) = wordMulFinset S T₁ ∪ wordMulFinset S T₂ := by
  ext w
  simp only [mem_wordMulFinset, Finset.mem_union]
  constructor
  · rintro ⟨u, hu, v, hv | hv, rfl⟩
    · exact Or.inl ⟨u, hu, v, hv, rfl⟩
    · exact Or.inr ⟨u, hu, v, hv, rfl⟩
  · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
    · exact ⟨u, hu, v, Or.inl hv, rfl⟩
    · exact ⟨u, hu, v, Or.inr hv, rfl⟩

lemma wordMulFinset_biUnion_right {ι : Type*} (S : Finset Word) (I : Finset ι)
    (F : ι → Finset Word) :
    wordMulFinset S (I.biUnion F) = I.biUnion fun i => wordMulFinset S (F i) := by
  ext w
  simp only [mem_wordMulFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, v, ⟨i, hi, hv⟩, rfl⟩
    exact ⟨i, hi, u, hu, v, hv, rfl⟩
  · rintro ⟨i, hi, u, hu, v, hv, rfl⟩
    exact ⟨u, hu, v, ⟨i, hi, hv⟩, rfl⟩

lemma codeCr_zero : codeCr 0 = codeC := by
  unfold codeCr
  simp [wordPowFinset, wordMulFinset_singleton_nil_left]

/-- Key recursive identity: `C_{r+1} = (C \ T) ∪ T · C_r`. -/
lemma codeCr_succ (r : ℕ) :
    codeCr (r + 1) = (codeC \ setT) ∪ wordMulFinset setT (codeCr r) := by
  have hrange : Finset.range (r + 1) = insert 0 ((Finset.range r).image Nat.succ) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    cases k with
    | zero => simp
    | succ k => simp
  have himg : ((Finset.range r).image Nat.succ).biUnion
      (fun i => wordMulFinset (wordPowFinset setT i) (codeC \ setT)) =
      (Finset.range r).biUnion
        (fun i => wordMulFinset (wordPowFinset setT (i + 1)) (codeC \ setT)) := by
    ext w
    simp
  unfold codeCr
  rw [wordMulFinset_union_right, wordMulFinset_biUnion_right, hrange, Finset.biUnion_insert, himg]
  have h0 : wordMulFinset (wordPowFinset setT 0) (codeC \ setT) = codeC \ setT := by
    simp [wordPowFinset, wordMulFinset_singleton_nil_left]
  rw [h0, Finset.union_assoc]
  congr 1
  congr 1
  · refine Finset.biUnion_congr rfl fun i _ => ?_
    rw [wordPowFinset_succ_left, wordMulFinset_assoc]
  · rw [wordPowFinset_succ_left, wordMulFinset_assoc]

/-! ## Canonical block decomposition for `codeCr r` -/

/-- A list `B` of codewords of `codeC` is a canonical `r`-block if either `r = 0` and
`B = [c]` (`c ∈ codeC`), or `r = r' + 1` and either `B = [c]` (`c ∈ codeC \ setT`) or
`B = t :: rest` with `t ∈ setT` and `rest` an `r'`-block. -/
def IsBlock : ℕ → List Word → Prop
  | 0, B => ∃ c ∈ codeC, B = [c]
  | r + 1, B =>
      (∃ c ∈ codeC \ setT, B = [c]) ∨
      (∃ t ∈ setT, ∃ rest, IsBlock r rest ∧ B = t :: rest)

lemma IsBlock.nonempty {r : ℕ} {B : List Word} (hB : IsBlock r B) : B ≠ [] := by
  cases r with
  | zero => rcases hB with ⟨c, _, rfl⟩; simp
  | succ r =>
    rcases hB with ⟨c, _, rfl⟩ | ⟨t, _, rest, _, rfl⟩ <;> simp

lemma IsBlock.mem_codeC {r : ℕ} {B : List Word} (hB : IsBlock r B) :
    ∀ c ∈ B, c ∈ codeC := by
  induction r generalizing B with
  | zero =>
    rcases hB with ⟨c, hc, rfl⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ hc
  | succ r ih =>
    rcases hB with ⟨c, hc, rfl⟩ | ⟨t, ht, rest, hrest, rfl⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      exact hx ▸ (Finset.mem_sdiff.mp hc).1
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Finset.mem_filter.mp ht).1
      · exact ih hrest x hx

lemma mem_codeCr_iff_exists_block (r : ℕ) (w : Word) :
    w ∈ codeCr r ↔ ∃ B : List Word, IsBlock r B ∧ B.flatten = w := by
  induction r generalizing w with
  | zero =>
    rw [codeCr_zero]
    constructor
    · intro hw; exact ⟨[w], ⟨w, hw, rfl⟩, by simp⟩
    · rintro ⟨B, ⟨c, hc, rfl⟩, rfl⟩; simpa using hc
  | succ r ih =>
    rw [codeCr_succ, Finset.mem_union, mem_wordMulFinset]
    constructor
    · rintro (hw | ⟨t, ht, u, hu, rfl⟩)
      · exact ⟨[w], Or.inl ⟨w, hw, rfl⟩, by simp⟩
      · rcases (ih u).mp hu with ⟨rest, hrest, rfl⟩
        exact ⟨t :: rest, Or.inr ⟨t, ht, rest, hrest, rfl⟩, rfl⟩
    · rintro ⟨B, (⟨c, hc, rfl⟩ | ⟨t, ht, rest, hrest, rfl⟩), rfl⟩
      · left; simpa using hc
      · right
        exact ⟨t, ht, rest.flatten, (ih rest.flatten).mpr ⟨rest, hrest, rfl⟩, rfl⟩

/-- Canonical `r`-blocks form a prefix code over `codeC`-sequences! -/
lemma isBlock_prefix_eq {r : ℕ} {B₁ B₂ rest₁ rest₂ : List Word}
    (h1 : IsBlock r B₁) (h2 : IsBlock r B₂)
    (heq : B₁ ++ rest₁ = B₂ ++ rest₂) :
    B₁ = B₂ ∧ rest₁ = rest₂ := by
  induction r generalizing B₁ B₂ rest₁ rest₂ with
  | zero =>
    rcases h1 with ⟨c₁, _, rfl⟩
    rcases h2 with ⟨c₂, _, rfl⟩
    simp only [List.singleton_append, List.cons.injEq] at heq
    exact ⟨by rw [heq.1], heq.2⟩
  | succ r ih =>
    rcases h1 with ⟨c₁, hc₁, rfl⟩ | ⟨t₁, ht₁, b₁, hb₁, rfl⟩
    · rcases h2 with ⟨c₂, _, rfl⟩ | ⟨t₂, ht₂, b₂, _, rfl⟩
      · simp only [List.singleton_append, List.cons.injEq] at heq
        exact ⟨by rw [heq.1], heq.2⟩
      · simp only [List.cons_append, List.cons.injEq] at heq
        exact absurd (heq.1 ▸ ht₂) (Finset.mem_sdiff.mp hc₁).2
    · rcases h2 with ⟨c₂, hc₂, rfl⟩ | ⟨t₂, ht₂, b₂, hb₂, rfl⟩
      · simp only [List.cons_append, List.cons.injEq] at heq
        exact absurd (heq.1.symm ▸ ht₁) (Finset.mem_sdiff.mp hc₂).2
      · simp only [List.cons_append, List.cons.injEq] at heq
        rcases ih hb₁ hb₂ heq.2 with ⟨rfl, rfl⟩
        exact ⟨by rw [heq.1], rfl⟩

/-- Every `codeCr r` is a code (`IsCode (codeCr r : Set Word)`). -/
theorem codeCr_isCode (r : ℕ) : IsCode (codeCr r : Set Word) := by
  constructor
  · intro w hw
    rcases (mem_codeCr_iff_exists_block r w).mp hw with ⟨B, hB, rfl⟩
    cases B with
    | nil => exact absurd rfl hB.nonempty
    | cons c cs =>
      simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro hc0
      exact absurd hc0 (codeC_nonempty c (hB.mem_codeC c (by simp)))
  · intro u v hu hv hflat
    -- Lift each codeword in `u` and `v` to its canonical `r`-block.
    have hex : ∀ L : List Word, (∀ w ∈ L, w ∈ codeCr r) →
        ∃ Bs : List (List Word),
          (∀ B ∈ Bs, IsBlock r B) ∧ Bs.map List.flatten = L := by
      intro L hL
      induction L with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons w ws ih =>
        rcases (mem_codeCr_iff_exists_block r w).mp (hL w (by simp)) with ⟨B, hB, hBf⟩
        rcases ih (fun x hx => hL x (by simp [hx])) with ⟨Bs, hBs, hBsm⟩
        refine ⟨B :: Bs, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hB
          · exact hBs x hx
        · simp [hBf, hBsm]
    rcases hex u hu with ⟨Bu, hBu, hBu_map⟩
    rcases hex v hv with ⟨Bv, hBv, hBv_map⟩
    -- Flatten `Bu` and `Bv` to lists of `codeC`-words with identical word concatenation.
    have hflat_eq : Bu.flatten.flatten = Bv.flatten.flatten := by
      have h1 : ∀ Bs : List (List Word), Bs.flatten.flatten = (Bs.map List.flatten).flatten := by
        intro Bs
        induction Bs with
        | nil => rfl
        | cons B rest ih => simp [List.flatten_append, ih]
      rw [h1 Bu, h1 Bv, hBu_map, hBv_map, hflat]
    have hBu_C : ∀ c ∈ Bu.flatten, c ∈ codeC := by
      intro c hc
      rcases List.mem_flatten.mp hc with ⟨B, hB, hcB⟩
      exact (hBu B hB).mem_codeC c hcB
    have hBv_C : ∀ c ∈ Bv.flatten, c ∈ codeC := by
      intro c hc
      rcases List.mem_flatten.mp hc with ⟨B, hB, hcB⟩
      exact (hBv B hB).mem_codeC c hcB
    have hseq_eq : Bu.flatten = Bv.flatten := codeC_isCode.2 _ _ hBu_C hBv_C hflat_eq
    -- Recover `Bu = Bv` from `Bu.flatten = Bv.flatten` using `isBlock_prefix_eq`.
    have hB_eq : ∀ (As Bs : List (List Word)),
        (∀ A ∈ As, IsBlock r A) → (∀ B ∈ Bs, IsBlock r B) →
        As.flatten = Bs.flatten → As = Bs := by
      intro As
      induction As with
      | nil =>
        intro Bs _ hBs hfl
        cases Bs with
        | nil => rfl
        | cons B rest =>
          simp only [List.flatten_nil, List.flatten_cons] at hfl
          have hB0 : B = [] := (List.append_eq_nil_iff.mp hfl.symm).1
          exact absurd hB0 (hBs B (by simp)).nonempty
      | cons A restA ih =>
        intro Bs hAs hBs hfl
        cases Bs with
        | nil =>
          simp only [List.flatten_cons, List.flatten_nil] at hfl
          have hA0 : A = [] := (List.append_eq_nil_iff.mp hfl).1
          exact absurd hA0 (hAs A (by simp)).nonempty
        | cons B restB =>
          simp only [List.flatten_cons] at hfl
          rcases isBlock_prefix_eq (hAs A (by simp)) (hBs B (by simp)) hfl with ⟨rfl, hrest⟩
          rw [ih restB (fun x hx => hAs x (by simp [hx])) (fun x hx => hBs x (by simp [hx])) hrest]
    have hBuBv := hB_eq Bu Bv hBu hBv hseq_eq
    rw [← hBu_map, ← hBv_map, hBuBv]

/-! ## Disjointness, injectivity, Kraft sum, maximality, and telescoping -/

lemma codeCr_succ_disjoint (r : ℕ) :
    Disjoint (codeC \ setT) (wordMulFinset setT (codeCr r)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rcases Finset.mem_sdiff.mp hw1 with ⟨hwC, hwNotT⟩
  rcases mem_wordMulFinset.mp hw2 with ⟨t, ht, u, hu, rfl⟩
  rcases (mem_codeCr_iff_exists_block r u).mp hu with ⟨B, hB, rfl⟩
  have h1 : ∀ c ∈ ([t ++ B.flatten] : List Word), c ∈ codeC := by
    intro c hc; simp only [List.mem_singleton] at hc; exact hc ▸ hwC
  have h2 : ∀ c ∈ (t :: B), c ∈ codeC := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (Finset.mem_filter.mp ht).1
    · exact hB.mem_codeC c hc
  have hflat : ([t ++ B.flatten] : List Word).flatten = (t :: B).flatten := by simp
  have heq := codeC_isCode.2 _ _ h1 h2 hflat
  cases B with
  | nil => exact absurd rfl hB.nonempty
  | cons b bs =>
    have hlen := congrArg List.length heq
    simp at hlen

lemma wordMulFinset_setT_codeCr_inj (r : ℕ) :
    ∀ t₁ ∈ setT, ∀ u₁ ∈ codeCr r, ∀ t₂ ∈ setT, ∀ u₂ ∈ codeCr r,
      t₁ ++ u₁ = t₂ ++ u₂ → t₁ = t₂ ∧ u₁ = u₂ := by
  intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ hcat
  rcases (mem_codeCr_iff_exists_block r u₁).mp hu₁ with ⟨B₁, hB₁, rfl⟩
  rcases (mem_codeCr_iff_exists_block r u₂).mp hu₂ with ⟨B₂, hB₂, rfl⟩
  have h1 : ∀ c ∈ (t₁ :: B₁), c ∈ codeC := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (Finset.mem_filter.mp ht₁).1
    · exact hB₁.mem_codeC c hc
  have h2 : ∀ c ∈ (t₂ :: B₂), c ∈ codeC := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (Finset.mem_filter.mp ht₂).1
    · exact hB₂.mem_codeC c hc
  have hflat : (t₁ :: B₁).flatten = (t₂ :: B₂).flatten := by simpa using hcat
  have heq := codeC_isCode.2 _ _ h1 h2 hflat
  rcases List.cons.inj heq with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

lemma sum_wordMulFinset_setT_codeCr {M : Type*} [AddCommMonoid M] (r : ℕ) (f : Word → M) :
    ∑ w ∈ wordMulFinset setT (codeCr r), f w =
      ∑ t ∈ setT, ∑ u ∈ codeCr r, f (t ++ u) := by
  unfold wordMulFinset
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_image]
    intro u₁ _ u₂ _ h
    exact List.append_cancel_left h
  · intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, h2⟩
    exact hne (wordMulFinset_setT_codeCr_inj r t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ h2.symm).1

lemma kraftSum_codeCr (r : ℕ) : kraftSum (codeCr r) = 1 := by
  induction r with
  | zero => rw [codeCr_zero, codeC_kraftSum]
  | succ r ih =>
    unfold kraftSum
    rw [codeCr_succ, Finset.sum_union (codeCr_succ_disjoint r),
      sum_wordMulFinset_setT_codeCr r]
    have hmul :
        ∑ t ∈ setT, ∑ u ∈ codeCr r, ((1 : ℚ) / 2) ^ (t ++ u).length =
        kraftSum setT * kraftSum (codeCr r) := by
      unfold kraftSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [List.length_append, pow_add]
    have hsdiff :
        ∑ w ∈ codeC \ setT, ((1 : ℚ) / 2) ^ w.length + kraftSum setT = kraftSum codeC := by
      unfold kraftSum
      exact Finset.sum_sdiff (Finset.filter_subset _ codeC)
    rw [hmul, ih, mul_one, hsdiff, codeC_kraftSum]

/-- Every `codeCr r` is a maximal binary code. -/
theorem codeCr_isMaximalCode (r : ℕ) : IsMaximalCode (codeCr r : Set Word) :=
  isMaximalCode_of_kraft_eq_one (codeCr_isCode r) (kraftSum_codeCr r)

/-- Telescoping commutative identity:
`1 - \overline{C_r} = (∑_{i=0}^{r} \overline{T}^i) * (1 - \overline{C})`. -/
lemma one_sub_commPoly_codeCr (r : ℕ) :
    1 - commPoly (codeCr r) =
      (∑ i ∈ Finset.range (r + 1), commPoly setT ^ i) * (1 - commPoly codeC) := by
  induction r with
  | zero =>
    rw [codeCr_zero]
    simp
  | succ r ih =>
    have hcomm_succ : commPoly (codeCr (r + 1)) =
        commPoly (codeC \ setT) + commPoly setT * commPoly (codeCr r) := by
      unfold commPoly
      rw [codeCr_succ, Finset.sum_union (codeCr_succ_disjoint r),
        sum_wordMulFinset_setT_codeCr r]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [List.count_append, List.count_append, pow_add, pow_add]
      ring
    have hsdiff : commPoly (codeC \ setT) + commPoly setT = commPoly codeC := by
      unfold commPoly
      exact Finset.sum_sdiff (Finset.filter_subset _ codeC)
    have h1 : 1 - commPoly (codeCr (r + 1)) =
        (1 - commPoly codeC) + commPoly setT * (1 - commPoly (codeCr r)) := by
      linear_combination -hcomm_succ - hsdiff
    rw [h1, ih]
    have hsum : ∑ i ∈ Finset.range (r + 2), commPoly setT ^ i =
        1 + commPoly setT * ∑ i ∈ Finset.range (r + 1), commPoly setT ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
    rw [hsum]
    ring

/-! ## Exact negative coefficients of `Q_r` and Corollary 3 -/

lemma commPoly_setT_eq : commPoly setT = MvPolynomial.monomial (abDeg 6 9) (12 : ℤ) := by
  unfold commPoly
  have hterm : ∀ w ∈ setT,
      MvPolynomial.X Letter.a ^ w.count Letter.a * MvPolynomial.X Letter.b ^ w.count Letter.b =
      MvPolynomial.monomial (abDeg 6 9) (1 : ℤ) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨ha, hb⟩
    rw [ha, hb, monomial_abDeg_eq, map_one, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, setT_card]
  rw [nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial, mul_one]
  rfl

lemma commPoly_setT_pow (j : ℕ) :
    commPoly setT ^ j = MvPolynomial.monomial (abDeg (6 * j) (9 * j)) ((12 : ℤ) ^ j) := by
  rw [commPoly_setT_eq, MvPolynomial.monomial_pow]
  have hdeg : j • abDeg 6 9 = abDeg (6 * j) (9 * j) := by
    ext x
    cases x
    · simp [abDeg_apply_a, mul_comm]
    · simp [abDeg_apply_b, mul_comm]
  rw [hdeg]

lemma coeff_monomial_mul_pq (j : ℕ) (m : Letter →₀ ℕ) :
    (MvPolynomial.monomial (abDeg (6 * j) (9 * j)) ((12 : ℤ) ^ j) * (polyP * polyQ)).coeff m =
      if 6 * j ≤ m Letter.a ∧ 9 * j ≤ m Letter.b then
        (12 : ℤ) ^ j * (polyP * polyQ).coeff (abDeg (m Letter.a - 6 * j) (m Letter.b - 9 * j))
      else 0 := by
  rw [MvPolynomial.coeff_monomial_mul']
  have hle : abDeg (6 * j) (9 * j) ≤ m ↔ 6 * j ≤ m Letter.a ∧ 9 * j ≤ m Letter.b := by
    rw [Finsupp.le_def]
    constructor
    · intro h
      have ha := h Letter.a
      have hb := h Letter.b
      rw [abDeg_apply_a] at ha
      rw [abDeg_apply_b] at hb
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩ x
      cases x
      · rwa [abDeg_apply_a]
      · rwa [abDeg_apply_b]
  by_cases h : 6 * j ≤ m Letter.a ∧ 9 * j ≤ m Letter.b
  · have hm : abDeg (6 * j) (9 * j) ≤ m := hle.mpr h
    simp only [hm, h, ite_true]
    congr 2
    ext x
    cases x
    · simp [abDeg_apply_a]
    · simp [abDeg_apply_b]
  · have hm : ¬ abDeg (6 * j) (9 * j) ≤ m := fun h' => h (hle.mp h')
    simp only [hm, h, ite_false]

/-- The explicit commutative quotient `Q_r = (∑_{j=0}^r (12 a^6 b^9)^j) * (p * q)`. -/
noncomputable def polyQr (r : ℕ) : MvPolynomial Letter ℤ :=
  (∑ j ∈ Finset.range (r + 1), commPoly setT ^ j) * (polyP * polyQ)

lemma oneSubAB_mul_polyQr (r : ℕ) :
    oneSubAB * polyQr r = 1 - commPoly (codeCr r) := by
  unfold polyQr
  rw [one_sub_commPoly_codeCr r, ← oneSubAB_mul_polyP_polyQ]
  ring

lemma polyQr_coeff (r : ℕ) (m : Letter →₀ ℕ) :
    (polyQr r).coeff m =
      ∑ j ∈ Finset.range (r + 1),
        if 6 * j ≤ m Letter.a ∧ 9 * j ≤ m Letter.b then
          (12 : ℤ) ^ j * (polyP * polyQ).coeff (abDeg (m Letter.a - 6 * j) (m Letter.b - 9 * j))
        else 0 := by
  unfold polyQr
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [commPoly_setT_pow j, coeff_monomial_mul_pq]

lemma polyQr_coeff_exact (r i : ℕ) (hi : i ≤ r) :
    (polyQr r).coeff (abDeg (5 + 6 * i) (4 + 9 * i)) = -((12 : ℤ) ^ i) := by
  rw [polyQr_coeff]
  rw [Finset.sum_eq_single i]
  · simp only [abDeg_apply_a, abDeg_apply_b]
    split_ifs with hle
    · simp only [Nat.add_sub_cancel, pq_coeff_5_4]
      ring
    · omega
  · intro j hj hji
    rw [Finset.mem_range] at hj
    simp only [abDeg_apply_a, abDeg_apply_b]
    split_ifs with hle
    · -- `j ≤ i` because `9 * j ≤ 4 + 9 * i`, and `j ≠ i` gives `j < i`.
      have hjlt : j < i := by omega
      -- Total degree of `(5 + 6*i - 6*j, 4 + 9*i - 9*j)` is `9 + 15 * (i - j) ≥ 24 > 20`.
      have hdeg_gt : (polyP * polyQ).totalDegree <
          (abDeg (5 + 6 * i - 6 * j) (4 + 9 * i - 9 * j)).sum (fun _ k => k) := by
        rw [abDeg_sum]
        have h20 := pq_totalDegree_le_20
        omega
      have hzero : (polyP * polyQ).coeff (abDeg (5 + 6 * i - 6 * j) (4 + 9 * i - 9 * j)) = 0 :=
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt hdeg_gt
      rw [hzero, mul_zero]
    · rfl
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot

lemma polyQr_coeff_neg_iff (r : ℕ) (m : Letter →₀ ℕ) :
    (polyQr r).coeff m < 0 ↔ ∃ i ≤ r, m = abDeg (5 + 6 * i) (4 + 9 * i) := by
  constructor
  · intro hneg
    by_contra hnot
    push Not at hnot
    have hnn : 0 ≤ (polyQr r).coeff m := by
      rw [polyQr_coeff]
      refine Finset.sum_nonneg fun j hj => ?_
      have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      split_ifs with hle
      · refine mul_nonneg (by positivity) (pq_coeff_nonneg_of_ne _ ?_)
        intro heq
        apply hnot j hjle
        rcases abDeg_inj.mp heq with ⟨ha, hb⟩
        rw [finsupp_eq_abDeg m, abDeg_inj]
        omega
      · exact le_refl 0
    linarith
  · rintro ⟨i, hi, rfl⟩
    rw [polyQr_coeff_exact r i hi]
    have hpos : (0 : ℤ) < (12 : ℤ) ^ i := by positivity
    linarith

/-- **Corollary 3 (exact amplified family)**: for every `r : ℕ`, `codeCr r` is a
finite maximal binary code with exact negative quotient coefficients `-(12 ^ i)`
at `(5 + 6i, 4 + 9i)` for `0 ≤ i ≤ r`. -/
theorem corollary_3_exact_family_proof (r : ℕ) :
    IsMaximalCode (codeCr r : Set Word) ∧
    ∃ Qr : MvPolynomial Letter ℤ,
      oneSubAB * Qr = 1 - commPoly (codeCr r) ∧
      (∀ i ≤ r, Qr.coeff (abDeg (5 + 6 * i) (4 + 9 * i)) = -((12 : ℤ) ^ i)) ∧
      (∀ m : Letter →₀ ℕ, Qr.coeff m < 0 ↔ ∃ i ≤ r, m = abDeg (5 + 6 * i) (4 + 9 * i)) :=
  ⟨codeCr_isMaximalCode r, polyQr r, oneSubAB_mul_polyQr r,
   fun i hi => polyQr_coeff_exact r i hi, polyQr_coeff_neg_iff r⟩

lemma nat_lt_twelve_pow (N : ℕ) : N < 12 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    omega

/-- **Corollary 3 (unboundedness)**: for every `N : ℕ`, there is a finite maximal
binary code whose commutative quotient has more than `N` negative coefficients
and a negative coefficient strictly less than `-N`. -/
theorem corollary_3_unbounded_negatives_proof (N : ℕ) :
    ∃ (C : Finset Word) (Q : MvPolynomial Letter ℤ),
      IsMaximalCode (C : Set Word) ∧
      oneSubAB * Q = 1 - commPoly C ∧
      N < (Q.support.filter fun m => Q.coeff m < 0).card ∧
      ∃ m : Letter →₀ ℕ, Q.coeff m < -(N : ℤ) := by
  refine ⟨codeCr N, polyQr N, codeCr_isMaximalCode N, oneSubAB_mul_polyQr N, ?_, ?_⟩
  · have hset :
        ((polyQr N).support.filter fun m => (polyQr N).coeff m < 0) =
        (Finset.range (N + 1)).image (fun i => abDeg (5 + 6 * i) (4 + 9 * i)) := by
      ext m
      simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨_, hneg⟩
        rcases (polyQr_coeff_neg_iff N m).mp hneg with ⟨i, hi, rfl⟩
        exact ⟨i, Nat.lt_succ_of_le hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hle : i ≤ N := Nat.lt_succ_iff.mp hi
        have hneg : (polyQr N).coeff (abDeg (5 + 6 * i) (4 + 9 * i)) < 0 :=
          (polyQr_coeff_neg_iff N _).mpr ⟨i, hle, rfl⟩
        exact ⟨ne_of_lt hneg, hneg⟩
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      rcases abDeg_inj.mp h with ⟨ha, _⟩
      omega
  · refine ⟨abDeg (5 + 6 * N) (4 + 9 * N), ?_⟩
    rw [polyQr_coeff_exact N N (le_refl N)]
    have hlt : (N : ℤ) < (12 : ℤ) ^ N := by exact_mod_cast nat_lt_twelve_pow N
    linarith

end CommutativeEquivalenceCounterexample
